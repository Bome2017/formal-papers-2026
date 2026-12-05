module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Berman, Tobias Blickhan, Benjamin
   Peherstorfer, "Stochastic Lifting for Generating Trajectories of Stochastic Physical
   Systems", arXiv:2605.29194 (v1), https://arxiv.org/abs/2605.29194. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2605_29194.Defs
public import Papers.arxiv_2605_29194.StructuredTransitions
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Papers.arxiv_2605_29194.LabelingAndRegression
import Papers.arxiv_2605_29194.LipschitzConcentration
import Papers.arxiv_2605_29194.WassersteinGluing
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Wasserstein-2 Generalization Bounds for Smooth Stochastic-Lifting Interpolators

Non-vacuous repaired formalization of Section 3.2 and Appendix A.2
(`\label{appdx:ProofInterSmoothGen}`, discretized-SDE bound, and high-probability union-bound
remark) for
`arXiv:2605.29194v1`.

Because `(A1)+(A3)` over all realizations collapses any `M ≥ 2` transition `π` to a deterministic
map (`ErrataCounterexamples.lean`), all generalization theorems here condition `(A3)` on a good
event `E` (plus full-expectation `[0, 1]ⁿ` versions with failure-event penalty `n * P.real Eᶜ`)
and use the genuine Hilbert-space gluing and `\label{eq:appdx:triangle}` arithmetic.

## Main declarations

* `Papers.arxiv_2605_29194.expectedOn_wasserstein2Sq_interpolator_le`,
  `Papers.arxiv_2605_29194.expected_wasserstein2Sq_interpolator_unitCube_le`: repaired
  Proposition 3.1 with constant `8 max(C_in, C_out)`.
* `Papers.arxiv_2605_29194.expectedOn_wasserstein2Sq_residualTransition_le_weighted`,
  `Papers.arxiv_2605_29194.expectedOn_wasserstein2Sq_residualTransition_le`,
  `Papers.arxiv_2605_29194.expected_wasserstein2Sq_residualTransition_unitCube_le`: repaired
  Corollary 3.2 with weighted prefactor `8 C_in (1 + dt² L_R²) + 4 C_out`
  and factorized bound `12 max(C_in, C_out) (1 + dt² L_R²)`.
* `Papers.arxiv_2605_29194.expectedOn_wasserstein2Sq_sdeTransition_le_weighted`,
  `Papers.arxiv_2605_29194.expectedOn_wasserstein2Sq_sdeTransition_le`,
  `Papers.arxiv_2605_29194.expected_wasserstein2Sq_sdeTransition_unitCube_le`: repaired
  discretized-SDE bounds with weighted prefactor `8 C_in (1 + dt² L_b² + ε² L_σ²) + 4 C_out` and
  factorized bound `12 max(C_in, C_out)`.
* `Papers.arxiv_2605_29194.measureReal_wasserstein2Sq_interpolator_le_of_tail_on`,
  `Papers.arxiv_2605_29194.measureReal_wasserstein2Sq_residualTransition_le_of_tail_on`,
  `Papers.arxiv_2605_29194.measureReal_wasserstein2Sq_sdeTransition_le_of_tail_on`,
  `Papers.arxiv_2605_29194.measureReal_exists_wasserstein2Sq_interpolator_le_of_tail`,
  `Papers.arxiv_2605_29194.measureReal_exists_kirszbraun_wasserstein2Sq_le`: high-probability
  union-bound analogues and end-to-end spherical concentration + Kirszbraun generalization theorem.

## Source correspondence

* `main.tex` (`arXiv:2605.29194v1`):
  lines 259–288 and
  lines 674–780.

## Formalization notes

Two mathematical discrepancies in `main.tex` (`arXiv:2605.29194v1`) are documented in
`Papers/arxiv_2605_29194/README.md` (`## Formalization Notes`) with compiling counterexamples in
`ErrataCounterexamples.lean`: (1) `(A1)+(A3)` for `M ≥ 2` across all realizations forces
deterministic transitions; (2) the intermediate proofs of Corollary 3.2 and the SDE bound
(`main.tex:751–778`) yield `12 max(C_in, C_out)` under Hilbert gluing (or `24 max` / `32 max` under
`main.tex:733, 738`) rather than `8 max(C_in, C_out)`.
-/

public section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_29194

/-! ### Empirical i.i.d. split setup and Hilbert-space gluing (`main.tex:711–749`) -/

private theorem min_rpow_le_min_exp {M tildeM : ℕ} [NeZero M] [NeZero tildeM]
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (_hα₂ : 0 < α₂) :
    (min M tildeM : ℝ) ^ (-2 / α₁) ≤ (min M tildeM : ℝ) ^ (-2 / max α₁ α₂) := by
  have hmin1 : (1 : ℝ) ≤ (min M tildeM : ℝ) := by
    simp only [le_min_iff, Nat.one_le_cast]
    exact ⟨NeZero.pos M, NeZero.pos tildeM⟩
  have hexp_le : -2 / α₁ ≤ -2 / max α₁ α₂ := by
    have hinv : (max α₁ α₂)⁻¹ ≤ α₁⁻¹ := inv_anti₀ hα₁ (le_max_left α₁ α₂)
    calc -2 / α₁ = -(2 * α₁⁻¹) := by ring
      _ ≤ -(2 * (max α₁ α₂)⁻¹) := neg_le_neg (mul_le_mul_of_nonneg_left hinv zero_le_two)
      _ = -2 / max α₁ α₂ := by ring
  exact Real.rpow_le_rpow_of_exponent_le hmin1 hexp_le

private theorem hasLaw_paired_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K n d : ℕ} {X : Fin K → Ω → StateSpace n}
    {Y : Fin K → Ω → StateSpace n} {Xi : Fin K → Ω → LabelSpace d}
    {π : Measure (StateSpace n × StateSpace n)} [IsProbabilityMeasure π]
    {ν : Measure (LabelSpace d)} [IsProbabilityMeasure ν]
    (hPair : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) π P) (hXi : ∀ i, HasLaw (Xi i) ν P)
    (hPair_indep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P) (hXi_indep : iIndepFun Xi P)
    (hIndep : IndepFun (fun ω i ↦ (X i ω, Y i ω)) (fun ω i ↦ Xi i ω) P) :
    iIndepFun (fun i ω ↦ mkLifted (X i ω) (Xi i ω)) P ∧
      ∀ i, HasLaw (fun ω ↦ mkLifted (X i ω) (Xi i ω))
        (pairedInputLaw (π.map Prod.fst) ν) P := by
  let ρ := π.map Prod.fst
  have hPair_pi : HasLaw (fun ω i ↦ (X i ω, Y i ω)) (Measure.pi fun _ : Fin K ↦ π) P :=
    hPair_indep.hasLaw_pi hPair
  have hXi_pi : HasLaw (fun ω i ↦ Xi i ω) (Measure.pi fun _ : Fin K ↦ ν) P :=
    hXi_indep.hasLaw_pi hXi
  have hJoint : HasLaw (fun ω ↦ ((fun i ↦ (X i ω, Y i ω)), (fun i ↦ Xi i ω)))
      ((Measure.pi fun _ : Fin K ↦ π).prod (Measure.pi fun _ : Fin K ↦ ν)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hPair_pi hXi_pi).mp hIndep
  have hmp1 : MeasurePreserving (fun q : (Fin K → StateSpace n × StateSpace n) ×
      (Fin K → LabelSpace d) ↦ (fun i ↦ (q.1 i).1, q.2))
      ((Measure.pi fun _ : Fin K ↦ π).prod (Measure.pi fun _ : Fin K ↦ ν))
      ((Measure.pi fun _ : Fin K ↦ ρ).prod (Measure.pi fun _ : Fin K ↦ ν)) := by
    have hfst_pi : MeasurePreserving
        (fun x : Fin K → StateSpace n × StateSpace n ↦ fun i : Fin K ↦ (x i).1)
        (Measure.pi fun _ : Fin K ↦ π) (Measure.pi fun _ : Fin K ↦ ρ) :=
      ⟨Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i), by
        rw [Measure.pi_map_pi fun _ ↦ measurable_fst.aemeasurable]⟩
    exact hfst_pi.prod (MeasurePreserving.id (Measure.pi fun _ : Fin K ↦ ν))
  have hmp2 : MeasurePreserving
      (fun q : (Fin K → StateSpace n) × (Fin K → LabelSpace d) ↦ fun i ↦ mkLifted (q.1 i) (q.2 i))
      ((Measure.pi fun _ : Fin K ↦ ρ).prod (Measure.pi fun _ : Fin K ↦ ν))
      (Measure.pi fun _ : Fin K ↦ pairedInputLaw ρ ν) := by
    have hmp_e1 : MeasurePreserving
        (fun q : (Fin K → StateSpace n) × (Fin K → LabelSpace d) ↦
          fun i : Fin K ↦ (q.1 i, q.2 i))
        ((Measure.pi fun _ : Fin K ↦ ρ).prod (Measure.pi fun _ : Fin K ↦ ν))
        (Measure.pi fun _ : Fin K ↦ ρ.prod ν) :=
      (MeasureTheory.measurePreserving_arrowProdEquivProdArrow (StateSpace n) (LabelSpace d)
        (Fin K) (fun _ ↦ ρ) (fun _ ↦ ν)).symm
    have hmp_pi : MeasurePreserving
        (fun z : Fin K → StateSpace n × LabelSpace d ↦ fun i ↦ mkLifted (z i).1 (z i).2)
        (Measure.pi fun _ : Fin K ↦ ρ.prod ν) (Measure.pi fun _ : Fin K ↦ pairedInputLaw ρ ν) :=
      ⟨Measurable.of_eval fun i ↦ measurable_uncurry_mkLifted.comp (measurable_pi_apply i), by
        rw [Measure.pi_map_pi fun _ ↦ measurable_uncurry_mkLifted.aemeasurable,
          pairedInputLaw_def]⟩
    exact hmp_pi.comp hmp_e1
  have hZ_pi : HasLaw (fun ω i ↦ mkLifted (X i ω) (Xi i ω))
      (Measure.pi fun _ : Fin K ↦ pairedInputLaw ρ ν) P := by
    simpa [Function.comp_def] using (hmp2.comp hmp1).comp_hasLaw hJoint
  have hZ_law : ∀ i, HasLaw (fun ω ↦ mkLifted (X i ω) (Xi i ω)) (pairedInputLaw ρ ν) P :=
    fun i ↦ by
      simpa [Function.comp_def] using (MeasureTheory.measurePreserving_eval _ i).comp_hasLaw hZ_pi
  exact ⟨(iIndepFun_iff_hasLaw_pi_pi hZ_law).mpr hZ_pi, hZ_law⟩

private theorem hasLaw_empirical_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M tildeM : ℕ}
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {X : Fin M → Ω → α} {Y : Fin tildeM → Ω → α}
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) μ P)
    (hY_indep : iIndepFun Y P) (hY_law : ∀ i, HasLaw (Y i) μ P)
    (hIndep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P) :
    HasLaw (fun ω ↦ ((fun i ↦ X i ω), (fun i ↦ Y i ω)))
      ((Measure.pi fun _ : Fin M ↦ μ).prod (Measure.pi fun _ : Fin tildeM ↦ μ)) P :=
  (indepFun_iff_hasLaw_prodMk_prod (hX_indep.hasLaw_pi hX_law) (hY_indep.hasLaw_pi hY_law)).mp
    hIndep

private theorem split_empirical_setup_glued {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M tildeM n d : ℕ} [NeZero M] [NeZero tildeM]
    {hatXCurr hatXNext : Fin M → Ω → StateSpace n} {hatXi : Fin M → Ω → LabelSpace d}
    {tildeXCurr tildeXNext : Fin tildeM → Ω → StateSpace n}
    {tildeXi : Fin tildeM → Ω → LabelSpace d}
    {π : Measure (StateSpace n × StateSpace n)} [IsProbabilityMeasure π]
    {ν : Measure (LabelSpace d)} [IsProbabilityMeasure ν]
    (hπ₁ : TauCeti.HasFiniteMoment 2 (π.map Prod.fst))
    (hπ₂ : TauCeti.HasFiniteMoment 2 (π.map Prod.snd))
    (hν : TauCeti.HasFiniteMoment 2 ν)
    (hHatPair_law : ∀ i, HasLaw (fun ω ↦ (hatXCurr i ω, hatXNext i ω)) π P)
    (hHatPair_indep : iIndepFun (fun i ω ↦ (hatXCurr i ω, hatXNext i ω)) P)
    (hHatXi_law : ∀ i, HasLaw (hatXi i) ν P) (hHatXi_indep : iIndepFun hatXi P)
    (hTildePair_law : ∀ i, HasLaw (fun ω ↦ (tildeXCurr i ω, tildeXNext i ω)) π P)
    (hTildePair_indep : iIndepFun (fun i ω ↦ (tildeXCurr i ω, tildeXNext i ω)) P)
    (hTildeXi_law : ∀ i, HasLaw (tildeXi i) ν P) (hTildeXi_indep : iIndepFun tildeXi P)
    (hTrain_indep : IndepFun (fun ω i ↦ (hatXCurr i ω, hatXNext i ω)) (fun ω i ↦ hatXi i ω) P)
    (hTest_indep : IndepFun (fun ω i ↦ (tildeXCurr i ω, tildeXNext i ω)) (fun ω i ↦ tildeXi i ω) P)
    (hSplit_indep : IndepFun
      (fun ω ↦ ((fun i ↦ (hatXCurr i ω, hatXNext i ω)), (fun i ↦ hatXi i ω)))
      (fun ω ↦ ((fun i ↦ (tildeXCurr i ω, tildeXNext i ω)), (fun i ↦ tildeXi i ω))) P) :
    let η := pairedInputLaw (π.map Prod.fst) ν
    let ρ₂ := π.map Prod.snd
    (Integrable (fun ω ↦ wasserstein2Sq
        (sampleEmpiricalMeasure (fun i ↦ mkLifted (hatXCurr i ω) (hatXi i ω)))
        (sampleEmpiricalMeasure (fun i ↦ mkLifted (tildeXCurr i ω) (tildeXi i ω)))) P) ∧
      (Integrable (fun ω ↦ wasserstein2Sq
        (sampleEmpiricalMeasure (fun i ↦ hatXNext i ω))
        (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω))) P) ∧
      (∀ {cIn cOut αIn αOut : ℝ},
        HasEmpiricalW2Rate η cIn αIn → HasEmpiricalW2Rate ρ₂ cOut αOut →
        (∫ ω, wasserstein2Sq
            (sampleEmpiricalMeasure (fun i ↦ mkLifted (hatXCurr i ω) (hatXi i ω)))
            (sampleEmpiricalMeasure (fun i ↦ mkLifted (tildeXCurr i ω) (tildeXi i ω))) ∂P ≤
          2 * cIn * (min M tildeM : ℝ) ^ (-2 / mainWassersteinExp αIn αOut)) ∧
        (∫ ω, wasserstein2Sq
            (sampleEmpiricalMeasure (fun i ↦ hatXNext i ω))
            (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ∂P ≤
          2 * cOut * (min M tildeM : ℝ) ^ (-2 / mainWassersteinExp αIn αOut))) := by
  intro η ρ₂
  have hη_mom : TauCeti.HasFiniteMoment 2 η := hasFiniteMoment_pairedInputLaw hπ₁ hν
  have ⟨hHatZ_indep, hHatZ_law⟩ :=
    hasLaw_paired_eval hHatPair_law hHatXi_law hHatPair_indep hHatXi_indep hTrain_indep
  have ⟨hTildeZ_indep, hTildeZ_law⟩ :=
    hasLaw_paired_eval hTildePair_law hTildeXi_law hTildePair_indep hTildeXi_indep hTest_indep
  have hZ_indep : IndepFun (fun ω i ↦ mkLifted (hatXCurr i ω) (hatXi i ω))
      (fun ω i ↦ mkLifted (tildeXCurr i ω) (tildeXi i ω)) P := by
    let ψM : ((Fin M → StateSpace n × StateSpace n) × (Fin M → LabelSpace d)) →
        (Fin M → LiftedSpace n d) := fun q i ↦ mkLifted (q.1 i).1 (q.2 i)
    let ψT : ((Fin tildeM → StateSpace n × StateSpace n) × (Fin tildeM → LabelSpace d)) →
        (Fin tildeM → LiftedSpace n d) := fun q i ↦ mkLifted (q.1 i).1 (q.2 i)
    have hψM : Measurable ψM := Measurable.of_eval fun i ↦ measurable_uncurry_mkLifted.comp
      ((measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
    have hψT : Measurable ψT := Measurable.of_eval fun i ↦ measurable_uncurry_mkLifted.comp
      ((measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
    exact hSplit_indep.comp hψM hψT
  have hNext_indep : IndepFun (fun ω i ↦ hatXNext i ω) (fun ω i ↦ tildeXNext i ω) P := by
    let φM : ((Fin M → StateSpace n × StateSpace n) × (Fin M → LabelSpace d)) →
        (Fin M → StateSpace n) := fun q i ↦ (q.1 i).2
    let φT : ((Fin tildeM → StateSpace n × StateSpace n) × (Fin tildeM → LabelSpace d)) →
        (Fin tildeM → StateSpace n) := fun q i ↦ (q.1 i).2
    have hφM : Measurable φM := Measurable.of_eval fun i ↦
      measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)
    have hφT : Measurable φT := Measurable.of_eval fun i ↦
      measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)
    exact hSplit_indep.comp hφM hφT
  have hHatNext_indep : iIndepFun hatXNext P :=
    hHatPair_indep.comp (fun _ p ↦ p.2) (fun _ ↦ measurable_snd)
  have hTildeNext_indep : iIndepFun tildeXNext P :=
    hTildePair_indep.comp (fun _ p ↦ p.2) (fun _ ↦ measurable_snd)
  have hmp_snd : MeasurePreserving (Prod.snd : StateSpace n × StateSpace n → StateSpace n) π ρ₂ :=
    ⟨measurable_snd, rfl⟩
  have hHatNext_law : ∀ i, HasLaw (hatXNext i) ρ₂ P :=
    fun i ↦ hmp_snd.fun_comp_hasLaw (hHatPair_law i)
  have hTildeNext_law : ∀ i, HasLaw (tildeXNext i) ρ₂ P :=
    fun i ↦ hmp_snd.fun_comp_hasLaw (hTildePair_law i)
  have hZ_joint := hasLaw_empirical_pair hHatZ_indep hHatZ_law hTildeZ_indep hTildeZ_law hZ_indep
  have hNext_joint :=
    hasLaw_empirical_pair hHatNext_indep hHatNext_law hTildeNext_indep hTildeNext_law hNext_indep
  refine ⟨hZ_joint.integrable_comp (integrable_wasserstein2Sq_sampleEmpiricalMeasure_pi_prod
      hη_mom M tildeM),
    hNext_joint.integrable_comp (integrable_wasserstein2Sq_sampleEmpiricalMeasure_pi_prod
      hπ₂ M tildeM),
    fun {cIn cOut αIn αOut} hRateIn hRateOut ↦ ?_⟩
  have hmin_ne : NeZero (min M tildeM) :=
    ⟨Nat.ne_of_gt (lt_min (NeZero.pos M) (NeZero.pos tildeM))⟩
  have hZ_eq := hZ_joint.integral_comp
    (continuous_wasserstein2Sq_sampleEmpiricalMeasure_prod M tildeM).aestronglyMeasurable
  have hNext_eq := hNext_joint.integral_comp
    (continuous_wasserstein2Sq_sampleEmpiricalMeasure_prod M tildeM).aestronglyMeasurable
  dsimp [Function.comp_def] at hZ_eq hNext_eq
  rw [mainWassersteinExp_def]
  have hZ_glued : ∫ ω, wasserstein2Sq
      (sampleEmpiricalMeasure (fun i ↦ mkLifted (hatXCurr i ω) (hatXi i ω)))
      (sampleEmpiricalMeasure (fun i ↦ mkLifted (tildeXCurr i ω) (tildeXi i ω))) ∂P ≤
      2 * cIn * (min M tildeM : ℝ) ^ (-2 / max αIn αOut) := by
    have h1 := integral_wasserstein2Sq_empirical_prod_le hη_mom (M := M) (N := tildeM)
    have h2 : ∫ z : Fin (min M tildeM) → LiftedSpace n d,
        wasserstein2Sq η (sampleEmpiricalMeasure z)
          ∂(Measure.pi fun _ : Fin (min M tildeM) ↦ η) ≤
        cIn * (min M tildeM : ℝ) ^ (-2 / αIn) := by
      simpa [η] using hRateIn.bound (min M tildeM)
    have h3 : (min M tildeM : ℝ) ^ (-2 / αIn) ≤ (min M tildeM : ℝ) ^ (-2 / max αIn αOut) :=
      min_rpow_le_min_exp hRateIn.pos_exp hRateOut.pos_exp
    have hcIn_nn : 0 ≤ cIn := hRateIn.pos_const.le
    calc ∫ ω, wasserstein2Sq
          (sampleEmpiricalMeasure (fun i ↦ mkLifted (hatXCurr i ω) (hatXi i ω)))
          (sampleEmpiricalMeasure (fun i ↦ mkLifted (tildeXCurr i ω) (tildeXi i ω))) ∂P
        = _ := hZ_eq
      _ ≤ 2 * ∫ z : Fin (min M tildeM) → LiftedSpace n d,
            wasserstein2Sq η (sampleEmpiricalMeasure z)
              ∂(Measure.pi fun _ : Fin (min M tildeM) ↦ η) := h1
      _ ≤ 2 * (cIn * (min M tildeM : ℝ) ^ (-2 / αIn)) := by gcongr
      _ ≤ 2 * (cIn * (min M tildeM : ℝ) ^ (-2 / max αIn αOut)) := by gcongr
      _ = 2 * cIn * (min M tildeM : ℝ) ^ (-2 / max αIn αOut) := by ring
  have hNext_glued : ∫ ω, wasserstein2Sq
      (sampleEmpiricalMeasure (fun i ↦ hatXNext i ω))
      (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ∂P ≤
      2 * cOut * (min M tildeM : ℝ) ^ (-2 / max αIn αOut) := by
    have h1 := integral_wasserstein2Sq_empirical_prod_le hπ₂ (M := M) (N := tildeM)
    have h2 : ∫ z : Fin (min M tildeM) → StateSpace n,
        wasserstein2Sq ρ₂ (sampleEmpiricalMeasure z)
          ∂(Measure.pi fun _ : Fin (min M tildeM) ↦ ρ₂) ≤
        cOut * (min M tildeM : ℝ) ^ (-2 / αOut) := by
      simpa [ρ₂] using hRateOut.bound (min M tildeM)
    have h3 : (min M tildeM : ℝ) ^ (-2 / αOut) ≤ (min M tildeM : ℝ) ^ (-2 / max αIn αOut) := by
      rw [max_comm]
      exact min_rpow_le_min_exp hRateOut.pos_exp hRateIn.pos_exp
    have hcOut_nn : 0 ≤ cOut := hRateOut.pos_const.le
    calc ∫ ω, wasserstein2Sq
          (sampleEmpiricalMeasure (fun i ↦ hatXNext i ω))
          (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ∂P
        = _ := hNext_eq
      _ ≤ 2 * ∫ z : Fin (min M tildeM) → StateSpace n,
            wasserstein2Sq ρ₂ (sampleEmpiricalMeasure z)
              ∂(Measure.pi fun _ : Fin (min M tildeM) ↦ ρ₂) := h1
      _ ≤ 2 * (cOut * (min M tildeM : ℝ) ^ (-2 / αOut)) := by gcongr
      _ ≤ 2 * (cOut * (min M tildeM : ℝ) ^ (-2 / max αIn αOut)) := by gcongr
      _ = 2 * cOut * (min M tildeM : ℝ) ^ (-2 / max αIn αOut) := by ring
  exact ⟨hZ_glued, hNext_glued⟩

private theorem expectedOn_wasserstein2Sq_of_pointwise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M tildeM n d : ℕ} [NeZero M] [NeZero tildeM]
    {hatXCurr hatXNext : Fin M → Ω → StateSpace n} {hatXi : Fin M → Ω → LabelSpace d}
    {tildeXCurr tildeXNext : Fin tildeM → Ω → StateSpace n}
    {tildeXi : Fin tildeM → Ω → LabelSpace d}
    {π : Measure (StateSpace n × StateSpace n)} [IsProbabilityMeasure π]
    {ν : Measure (LabelSpace d)} [IsProbabilityMeasure ν]
    (hπ₁ : TauCeti.HasFiniteMoment 2 (π.map Prod.fst))
    (hπ₂ : TauCeti.HasFiniteMoment 2 (π.map Prod.snd))
    (hν : TauCeti.HasFiniteMoment 2 ν)
    (hHatPair_law : ∀ i, HasLaw (fun ω ↦ (hatXCurr i ω, hatXNext i ω)) π P)
    (hHatPair_indep : iIndepFun (fun i ω ↦ (hatXCurr i ω, hatXNext i ω)) P)
    (hHatXi_law : ∀ i, HasLaw (hatXi i) ν P) (hHatXi_indep : iIndepFun hatXi P)
    (hTildePair_law : ∀ i, HasLaw (fun ω ↦ (tildeXCurr i ω, tildeXNext i ω)) π P)
    (hTildePair_indep : iIndepFun (fun i ω ↦ (tildeXCurr i ω, tildeXNext i ω)) P)
    (hTildeXi_law : ∀ i, HasLaw (tildeXi i) ν P) (hTildeXi_indep : iIndepFun tildeXi P)
    (hTrain_indep : IndepFun (fun ω i ↦ (hatXCurr i ω, hatXNext i ω)) (fun ω i ↦ hatXi i ω) P)
    (hTest_indep : IndepFun (fun ω i ↦ (tildeXCurr i ω, tildeXNext i ω)) (fun ω i ↦ tildeXi i ω) P)
    (hSplit_indep : IndepFun
      (fun ω ↦ ((fun i ↦ (hatXCurr i ω, hatXNext i ω)), (fun i ↦ hatXi i ω)))
      (fun ω ↦ ((fun i ↦ (tildeXCurr i ω, tildeXNext i ω)), (fun i ↦ tildeXi i ω))) P)
    {cIn cOut αIn αOut : ℝ}
    (hRateIn : HasEmpiricalW2Rate (pairedInputLaw (π.map Prod.fst) ν) cIn αIn)
    (hRateOut : HasEmpiricalW2Rate (π.map Prod.snd) cOut αOut)
    {E : Set Ω} (hE : MeasurableSet E) {lhs : Ω → ℝ} (hLHS_int : IntegrableOn lhs E P)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpt : ∀ ω ∈ E, lhs ω ≤
      a * wasserstein2Sq
        (sampleEmpiricalMeasure (fun i ↦ mkLifted (hatXCurr i ω) (hatXi i ω)))
        (sampleEmpiricalMeasure (fun i ↦ mkLifted (tildeXCurr i ω) (tildeXi i ω))) +
      b * wasserstein2Sq
        (sampleEmpiricalMeasure (fun i ↦ hatXNext i ω))
        (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω))) :
    ∫ ω in E, lhs ω ∂P ≤
      (2 * a * cIn + 2 * b * cOut) * (min M tildeM : ℝ) ^ (-2 / mainWassersteinExp αIn αOut) := by
  have ⟨hZ_int, hNext_int, hRates⟩ := split_empirical_setup_glued hπ₁ hπ₂ hν
    hHatPair_law hHatPair_indep hHatXi_law hHatXi_indep hTildePair_law hTildePair_indep
    hTildeXi_law hTildeXi_indep hTrain_indep hTest_indep hSplit_indep
  have ⟨hZ_exp, hNext_exp⟩ := hRates hRateIn hRateOut
  let rhs : Ω → ℝ := fun ω ↦
    a * wasserstein2Sq
      (sampleEmpiricalMeasure (fun i ↦ mkLifted (hatXCurr i ω) (hatXi i ω)))
      (sampleEmpiricalMeasure (fun i ↦ mkLifted (tildeXCurr i ω) (tildeXi i ω))) +
    b * wasserstein2Sq
      (sampleEmpiricalMeasure (fun i ↦ hatXNext i ω))
      (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω))
  have hRHS_int : Integrable rhs P := (hZ_int.const_mul a).add (hNext_int.const_mul b)
  have hE_mono : ∫ ω in E, lhs ω ∂P ≤ ∫ ω in E, rhs ω ∂P :=
    setIntegral_mono_on hLHS_int hRHS_int.integrableOn hE hpt
  have hE_le_full : ∫ ω in E, rhs ω ∂P ≤ ∫ ω, rhs ω ∂P :=
    setIntegral_le_integral hRHS_int (.of_forall fun ω ↦ by
      dsimp only [rhs]
      exact add_nonneg (mul_nonneg ha (wasserstein2Sq_nonneg _ _))
        (mul_nonneg hb (wasserstein2Sq_nonneg _ _)))
  have hfull_eq : ∫ ω, rhs ω ∂P =
      a * ∫ ω, wasserstein2Sq
        (sampleEmpiricalMeasure (fun i ↦ mkLifted (hatXCurr i ω) (hatXi i ω)))
        (sampleEmpiricalMeasure (fun i ↦ mkLifted (tildeXCurr i ω) (tildeXi i ω))) ∂P +
      b * ∫ ω, wasserstein2Sq
        (sampleEmpiricalMeasure (fun i ↦ hatXNext i ω))
        (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ∂P := by
    dsimp only [rhs]
    rw [integral_add (hZ_int.const_mul a) (hNext_int.const_mul b),
      integral_const_mul, integral_const_mul]
  calc ∫ ω in E, lhs ω ∂P ≤ ∫ ω, rhs ω ∂P := hE_mono.trans hE_le_full
    _ = a * _ + b * _ := hfull_eq
    _ ≤ a * (2 * cIn * (min M tildeM : ℝ) ^ (-2 / mainWassersteinExp αIn αOut)) +
          b * (2 * cOut * (min M tildeM : ℝ) ^ (-2 / mainWassersteinExp αIn αOut)) := by
        gcongr
    _ = (2 * a * cIn + 2 * b * cOut) *
          (min M tildeM : ℝ) ^ (-2 / mainWassersteinExp αIn αOut) := by ring

private theorem expected_wasserstein2Sq_unitCube_of_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {tildeM n d : ℕ} [NeZero tildeM]
    {tildeXCurr tildeXNext : Fin tildeM → Ω → StateSpace n}
    {tildeXi : Fin tildeM → Ω → LabelSpace d}
    {π : Measure (StateSpace n × StateSpace n)}
    {ν : Measure (LabelSpace d)}
    (hTildePair_law : ∀ i, HasLaw (fun ω ↦ (tildeXCurr i ω, tildeXNext i ω)) π P)
    (hTildeXi_law : ∀ i, HasLaw (tildeXi i) ν P)
    {E : Set Ω} (hE : MeasurableSet E)
    {F : Ω → LiftedSpace n d → StateSpace n}
    (hF_meas : ∀ z : LiftedSpace n d, Measurable fun ω ↦ F ω z)
    (hF_cont : ∀ ω, Continuous (F ω))
    (hF_cube : ∀ ω z, F ω z ∈ unitCube n)
    (hπ_cube : ∀ᵐ p ∂π, p.2 ∈ unitCube n)
    {B : ℝ}
    (hOn : ∫ ω in E, wasserstein2Sq
        (sampleEmpiricalMeasure (fun i ↦ F ω (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
        (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ∂P ≤ B) :
    ∫ ω, wasserstein2Sq
        (sampleEmpiricalMeasure (fun i ↦ F ω (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
        (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ∂P ≤
      B + (n : ℝ) * P.real Eᶜ := by
  have hNext_cube : ∀ᵐ ω ∂P, ∀ i : Fin tildeM, tildeXNext i ω ∈ unitCube n := by
    rw [ae_all_iff]
    intro i
    exact ((hTildePair_law i).ae_iff
      ((isClosed_unitCube n).preimage continuous_snd).measurableSet.mem).mpr hπ_cube
  have hTildeCurr : ∀ i, AEMeasurable (tildeXCurr i) P := fun i ↦
    measurable_fst.comp_aemeasurable (hTildePair_law i).aemeasurable
  have hTildeNext : ∀ i, AEMeasurable (tildeXNext i) P := fun i ↦
    measurable_snd.comp_aemeasurable (hTildePair_law i).aemeasurable
  have hTildeXi : ∀ i, AEMeasurable (tildeXi i) P := fun i ↦ (hTildeXi_law i).aemeasurable
  have hFull_int := integrable_wasserstein2Sq_interpolator_of_unitCube
    hTildeCurr hTildeNext hTildeXi hF_meas hF_cont hF_cube hNext_cube
  have hsplit := integral_add_compl hE hFull_int
  have hCompl_le : ∫ ω in Eᶜ, wasserstein2Sq
      (sampleEmpiricalMeasure (fun i ↦ F ω (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
      (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ∂P ≤ (n : ℝ) * P.real Eᶜ := by
    have hmono : ∫ ω in Eᶜ, wasserstein2Sq
          (sampleEmpiricalMeasure (fun i ↦ F ω (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
          (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ∂P ≤
        ∫ _ω in Eᶜ, (n : ℝ) ∂P := by
      refine integral_mono_ae hFull_int.integrableOn (integrable_const (n : ℝ)).integrableOn ?_
      refine ae_restrict_of_ae ?_
      filter_upwards [hNext_cube] with ω hω
      exact wasserstein2Sq_le_dim_of_mem_unitCube (fun i ↦ hF_cube ω _) hω
    calc ∫ ω in Eᶜ, _ ∂P ≤ ∫ _ω in Eᶜ, (n : ℝ) ∂P := hmono
      _ = P.real Eᶜ • (n : ℝ) := setIntegral_const (n : ℝ)
      _ = (n : ℝ) * P.real Eᶜ := by rw [smul_eq_mul, mul_comm]
  linarith

/-! ### Repaired Proposition 3.1, Corollary 3.2, and Discretized SDE Generalization Bounds -/

/-- Good-event expected 2-Wasserstein generalization bound for general lifted interpolators:
conditioning `LipschitzWith L_F (F ω)` and training interpolation on a measurable event `E`,
`∫ ω in E, W₂(ρ̂_{t+1}, ρ̃_{t+1})² ∂P ≤ 8 max(C_in, C_out) (1 + L_F²) min(M, M̃)^{-2/α}`. -/
theorem expectedOn_wasserstein2Sq_interpolator_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M tildeM n d : ℕ} [NeZero M] [NeZero tildeM]
    {hatXCurr hatXNext : Fin M → Ω → StateSpace n} {hatXi : Fin M → Ω → LabelSpace d}
    {tildeXCurr tildeXNext : Fin tildeM → Ω → StateSpace n}
    {tildeXi : Fin tildeM → Ω → LabelSpace d}
    {π : Measure (StateSpace n × StateSpace n)} [IsProbabilityMeasure π]
    {ν : Measure (LabelSpace d)} [IsProbabilityMeasure ν]
    (hπ₁ : TauCeti.HasFiniteMoment 2 (π.map Prod.fst))
    (hπ₂ : TauCeti.HasFiniteMoment 2 (π.map Prod.snd))
    (hν : TauCeti.HasFiniteMoment 2 ν)
    (hHatPair_law : ∀ i, HasLaw (fun ω ↦ (hatXCurr i ω, hatXNext i ω)) π P)
    (hHatPair_indep : iIndepFun (fun i ω ↦ (hatXCurr i ω, hatXNext i ω)) P)
    (hHatXi_law : ∀ i, HasLaw (hatXi i) ν P)
    (hHatXi_indep : iIndepFun hatXi P)
    (hTildePair_law : ∀ i, HasLaw (fun ω ↦ (tildeXCurr i ω, tildeXNext i ω)) π P)
    (hTildePair_indep : iIndepFun (fun i ω ↦ (tildeXCurr i ω, tildeXNext i ω)) P)
    (hTildeXi_law : ∀ i, HasLaw (tildeXi i) ν P)
    (hTildeXi_indep : iIndepFun tildeXi P)
    (hTrain_indep : IndepFun (fun ω i ↦ (hatXCurr i ω, hatXNext i ω)) (fun ω i ↦ hatXi i ω) P)
    (hTest_indep : IndepFun (fun ω i ↦ (tildeXCurr i ω, tildeXNext i ω)) (fun ω i ↦ tildeXi i ω) P)
    (hSplit_indep : IndepFun
      (fun ω ↦ ((fun i ↦ (hatXCurr i ω, hatXNext i ω)), (fun i ↦ hatXi i ω)))
      (fun ω ↦ ((fun i ↦ (tildeXCurr i ω, tildeXNext i ω)), (fun i ↦ tildeXi i ω))) P)
    {cIn cOut αIn αOut : ℝ}
    (hRateIn : HasEmpiricalW2Rate (pairedInputLaw (π.map Prod.fst) ν) cIn αIn)
    (hRateOut : HasEmpiricalW2Rate (π.map Prod.snd) cOut αOut)
    {E : Set Ω} (hE : MeasurableSet E)
    {F : Ω → LiftedSpace n d → StateSpace n} {L_F : ℝ≥0}
    (hF_meas : ∀ z : LiftedSpace n d, Measurable fun ω ↦ F ω z)
    (hF_lip : ∀ ω ∈ E, LipschitzWith L_F (F ω))
    (hF_int : ∀ ω ∈ E, InterpolatesStep (F ω) (fun i ↦ hatXCurr i ω) (fun i ↦ hatXNext i ω)
      (fun i ↦ hatXi i ω)) :
    ∫ ω in E, wasserstein2Sq
        (sampleEmpiricalMeasure (fun i ↦ F ω (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
        (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ∂P ≤
      mainWassersteinConst cIn cOut * (1 + (L_F : ℝ) ^ 2) *
        (min M tildeM : ℝ) ^ (-2 / mainWassersteinExp αIn αOut) := by
  have hLHS_int := integrableOn_wasserstein2Sq_interpolator hπ₁ hπ₂ hν hHatPair_law hHatXi_law
    hTildePair_law hTildeXi_law hE hF_meas hF_lip hF_int
  have hglued := expectedOn_wasserstein2Sq_of_pointwise hπ₁ hπ₂ hν
    hHatPair_law hHatPair_indep hHatXi_law hHatXi_indep hTildePair_law hTildePair_indep
    hTildeXi_law hTildeXi_indep hTrain_indep hTest_indep hSplit_indep hRateIn hRateOut
    hE hLHS_int (a := 2 * (L_F : ℝ) ^ 2) (b := 2) (by positivity) zero_le_two
    fun ω hω ↦ wasserstein2Sq_generated_le_two_mul_lip_sq_add (hF_lip ω hω) (hF_int ω hω)
  have hpow_nn : 0 ≤ (min M tildeM : ℝ) ^ (-2 / mainWassersteinExp αIn αOut) :=
    Real.rpow_nonneg (by positivity) _
  have hcIn_le : cIn ≤ max cIn cOut := le_max_left _ _
  have hcOut_le : cOut ≤ max cIn cOut := le_max_right _ _
  have hmax_nn : 0 ≤ max cIn cOut := hRateIn.pos_const.le.trans hcIn_le
  have hL_le : (L_F : ℝ) ^ 2 * cIn ≤ (L_F : ℝ) ^ 2 * max cIn cOut :=
    mul_le_mul_of_nonneg_left hcIn_le (sq_nonneg _)
  have hmax_L_nn : 0 ≤ max cIn cOut * (L_F : ℝ) ^ 2 := mul_nonneg hmax_nn (sq_nonneg _)
  have hcoeff : 2 * (2 * (L_F : ℝ) ^ 2) * cIn + 2 * 2 * cOut ≤
      mainWassersteinConst cIn cOut * (1 + (L_F : ℝ) ^ 2) := by
    rw [mainWassersteinConst_def]
    linarith
  exact hglued.trans (mul_le_mul_of_nonneg_right hcoeff hpow_nn)

/-- Full-expectation `[0, 1]ⁿ` 2-Wasserstein bound for continuous lifted interpolators: when
`F ω` maps continuously into `unitCube n` and `π` is target-supported a.s. in `unitCube n`,
`𝔼[W₂(ρ̂_{t+1}, ρ̃_{t+1})²] ≤ 8 max(C_in, C_out) (1 + L_F²) min(M, M̃)^{-2/α} + n · P(Eᶜ)`. -/
theorem expected_wasserstein2Sq_interpolator_unitCube_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M tildeM n d : ℕ} [NeZero M] [NeZero tildeM]
    {hatXCurr hatXNext : Fin M → Ω → StateSpace n} {hatXi : Fin M → Ω → LabelSpace d}
    {tildeXCurr tildeXNext : Fin tildeM → Ω → StateSpace n}
    {tildeXi : Fin tildeM → Ω → LabelSpace d}
    {π : Measure (StateSpace n × StateSpace n)} [IsProbabilityMeasure π]
    {ν : Measure (LabelSpace d)} [IsProbabilityMeasure ν]
    (hπ₁ : TauCeti.HasFiniteMoment 2 (π.map Prod.fst))
    (hπ₂ : TauCeti.HasFiniteMoment 2 (π.map Prod.snd))
    (hν : TauCeti.HasFiniteMoment 2 ν)
    (hHatPair_law : ∀ i, HasLaw (fun ω ↦ (hatXCurr i ω, hatXNext i ω)) π P)
    (hHatPair_indep : iIndepFun (fun i ω ↦ (hatXCurr i ω, hatXNext i ω)) P)
    (hHatXi_law : ∀ i, HasLaw (hatXi i) ν P)
    (hHatXi_indep : iIndepFun hatXi P)
    (hTildePair_law : ∀ i, HasLaw (fun ω ↦ (tildeXCurr i ω, tildeXNext i ω)) π P)
    (hTildePair_indep : iIndepFun (fun i ω ↦ (tildeXCurr i ω, tildeXNext i ω)) P)
    (hTildeXi_law : ∀ i, HasLaw (tildeXi i) ν P)
    (hTildeXi_indep : iIndepFun tildeXi P)
    (hTrain_indep : IndepFun (fun ω i ↦ (hatXCurr i ω, hatXNext i ω)) (fun ω i ↦ hatXi i ω) P)
    (hTest_indep : IndepFun (fun ω i ↦ (tildeXCurr i ω, tildeXNext i ω)) (fun ω i ↦ tildeXi i ω) P)
    (hSplit_indep : IndepFun
      (fun ω ↦ ((fun i ↦ (hatXCurr i ω, hatXNext i ω)), (fun i ↦ hatXi i ω)))
      (fun ω ↦ ((fun i ↦ (tildeXCurr i ω, tildeXNext i ω)), (fun i ↦ tildeXi i ω))) P)
    {cIn cOut αIn αOut : ℝ}
    (hRateIn : HasEmpiricalW2Rate (pairedInputLaw (π.map Prod.fst) ν) cIn αIn)
    (hRateOut : HasEmpiricalW2Rate (π.map Prod.snd) cOut αOut)
    {E : Set Ω} (hE : MeasurableSet E)
    {F : Ω → LiftedSpace n d → StateSpace n} {L_F : ℝ≥0}
    (hF_meas : ∀ z : LiftedSpace n d, Measurable fun ω ↦ F ω z)
    (hF_cont : ∀ ω, Continuous (F ω))
    (hF_lip : ∀ ω ∈ E, LipschitzWith L_F (F ω))
    (hF_int : ∀ ω ∈ E, InterpolatesStep (F ω) (fun i ↦ hatXCurr i ω) (fun i ↦ hatXNext i ω)
      (fun i ↦ hatXi i ω))
    (hF_cube : ∀ ω z, F ω z ∈ unitCube n)
    (hπ_cube : ∀ᵐ p ∂π, p.2 ∈ unitCube n) :
    ∫ ω, wasserstein2Sq
        (sampleEmpiricalMeasure (fun i ↦ F ω (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
        (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ∂P ≤
      mainWassersteinConst cIn cOut * (1 + (L_F : ℝ) ^ 2) *
        (min M tildeM : ℝ) ^ (-2 / mainWassersteinExp αIn αOut) + (n : ℝ) * P.real Eᶜ :=
  expected_wasserstein2Sq_unitCube_of_bound hTildePair_law hTildeXi_law hE hF_meas hF_cont
    hF_cube hπ_cube (expectedOn_wasserstein2Sq_interpolator_le hπ₁ hπ₂ hν hHatPair_law
      hHatPair_indep hHatXi_law hHatXi_indep hTildePair_law hTildePair_indep hTildeXi_law
      hTildeXi_indep hTrain_indep hTest_indep hSplit_indep hRateIn hRateOut hE hF_meas hF_lip
      hF_int)

/-- Good-event expected 2-Wasserstein generalization bound for residual maps
`F(x, ξ) = x + dt • R(x, ξ)` (weighted Hilbert-gluing form): under `L_R`-Lipschitz regularity of
`R ω` and training interpolation on a measurable event `E`, combining the `2(1 + dt² L_R²)`
pushforward contraction with squared triangle splitting and Hilbert empirical gluing yields
`(8 C_in (1 + dt² L_R²) + 4 C_out) min(M, M̃)^{-2/α}`. -/
theorem expectedOn_wasserstein2Sq_residualTransition_le_weighted {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M tildeM n d : ℕ} [NeZero M] [NeZero tildeM]
    {hatXCurr hatXNext : Fin M → Ω → StateSpace n} {hatXi : Fin M → Ω → LabelSpace d}
    {tildeXCurr tildeXNext : Fin tildeM → Ω → StateSpace n}
    {tildeXi : Fin tildeM → Ω → LabelSpace d}
    {π : Measure (StateSpace n × StateSpace n)} [IsProbabilityMeasure π]
    {ν : Measure (LabelSpace d)} [IsProbabilityMeasure ν]
    (hπ₁ : TauCeti.HasFiniteMoment 2 (π.map Prod.fst))
    (hπ₂ : TauCeti.HasFiniteMoment 2 (π.map Prod.snd))
    (hν : TauCeti.HasFiniteMoment 2 ν)
    (hHatPair_law : ∀ i, HasLaw (fun ω ↦ (hatXCurr i ω, hatXNext i ω)) π P)
    (hHatPair_indep : iIndepFun (fun i ω ↦ (hatXCurr i ω, hatXNext i ω)) P)
    (hHatXi_law : ∀ i, HasLaw (hatXi i) ν P)
    (hHatXi_indep : iIndepFun hatXi P)
    (hTildePair_law : ∀ i, HasLaw (fun ω ↦ (tildeXCurr i ω, tildeXNext i ω)) π P)
    (hTildePair_indep : iIndepFun (fun i ω ↦ (tildeXCurr i ω, tildeXNext i ω)) P)
    (hTildeXi_law : ∀ i, HasLaw (tildeXi i) ν P)
    (hTildeXi_indep : iIndepFun tildeXi P)
    (hTrain_indep : IndepFun (fun ω i ↦ (hatXCurr i ω, hatXNext i ω)) (fun ω i ↦ hatXi i ω) P)
    (hTest_indep : IndepFun (fun ω i ↦ (tildeXCurr i ω, tildeXNext i ω)) (fun ω i ↦ tildeXi i ω) P)
    (hSplit_indep : IndepFun
      (fun ω ↦ ((fun i ↦ (hatXCurr i ω, hatXNext i ω)), (fun i ↦ hatXi i ω)))
      (fun ω ↦ ((fun i ↦ (tildeXCurr i ω, tildeXNext i ω)), (fun i ↦ tildeXi i ω))) P)
    {cIn cOut αIn αOut : ℝ}
    (hRateIn : HasEmpiricalW2Rate (pairedInputLaw (π.map Prod.fst) ν) cIn αIn)
    (hRateOut : HasEmpiricalW2Rate (π.map Prod.snd) cOut αOut)
    {E : Set Ω} (hE : MeasurableSet E)
    {dt : ℝ} {R : Ω → LiftedSpace n d → StateSpace n} {L_R : ℝ≥0}
    (hR_meas : ∀ z : LiftedSpace n d, Measurable fun ω ↦ R ω z)
    (hR_lip : ∀ ω ∈ E, LipschitzWith L_R (R ω))
    (hR_int : ∀ ω ∈ E, InterpolatesStep (residualTransition dt (R ω))
      (fun i ↦ hatXCurr i ω) (fun i ↦ hatXNext i ω) (fun i ↦ hatXi i ω)) :
    ∫ ω in E, wasserstein2Sq
        (sampleEmpiricalMeasure
          (fun i ↦ residualTransition dt (R ω) (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
        (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ∂P ≤
      (8 * cIn * (1 + dt ^ 2 * (L_R : ℝ) ^ 2) + 4 * cOut) *
        (min M tildeM : ℝ) ^ (-2 / mainWassersteinExp αIn αOut) := by
  let F : Ω → LiftedSpace n d → StateSpace n := fun ω ↦ residualTransition dt (R ω)
  let L_F : ℝ≥0 := ⟨√(2 * (1 + dt ^ 2 * (L_R : ℝ) ^ 2)), Real.sqrt_nonneg _⟩
  have hF_meas : ∀ z : LiftedSpace n d, Measurable fun ω ↦ F ω z := fun z ↦ by
    simp only [F, residualTransition_apply]
    exact measurable_const.add ((hR_meas z).const_smul dt)
  have hF_lip : ∀ ω ∈ E, LipschitzWith L_F (F ω) := fun ω hω ↦
    lipschitzWith_residualTransition (dt := dt) (hR_lip ω hω)
  have hLHS_int := integrableOn_wasserstein2Sq_interpolator hπ₁ hπ₂ hν hHatPair_law hHatXi_law
    hTildePair_law hTildeXi_law hE hF_meas hF_lip hR_int
  have hglued := expectedOn_wasserstein2Sq_of_pointwise hπ₁ hπ₂ hν
    hHatPair_law hHatPair_indep hHatXi_law hHatXi_indep hTildePair_law hTildePair_indep
    hTildeXi_law hTildeXi_indep hTrain_indep hTest_indep hSplit_indep hRateIn hRateOut
    hE hLHS_int (a := 4 * (1 + dt ^ 2 * (L_R : ℝ) ^ 2)) (b := 2) (by positivity) zero_le_two
    fun ω hω ↦ wasserstein2Sq_generated_residualTransition_le (hR_lip ω hω) (hR_int ω hω)
  calc ∫ ω in E, wasserstein2Sq
        (sampleEmpiricalMeasure
          (fun i ↦ residualTransition dt (R ω) (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
        (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ∂P
      ≤ (2 * (4 * (1 + dt ^ 2 * (L_R : ℝ) ^ 2)) * cIn + 2 * 2 * cOut) *
          (min M tildeM : ℝ) ^ (-2 / mainWassersteinExp αIn αOut) := hglued
    _ = (8 * cIn * (1 + dt ^ 2 * (L_R : ℝ) ^ 2) + 4 * cOut) *
          (min M tildeM : ℝ) ^ (-2 / mainWassersteinExp αIn αOut) := by ring

/-- Factorized `12 max(C_in, C_out)` good-event 2-Wasserstein bound for residual transitions
`F(x, ξ) = x + dt • R(x, ξ)`, derived directly from the weighted Hilbert-gluing bound. -/
theorem expectedOn_wasserstein2Sq_residualTransition_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M tildeM n d : ℕ} [NeZero M] [NeZero tildeM]
    {hatXCurr hatXNext : Fin M → Ω → StateSpace n} {hatXi : Fin M → Ω → LabelSpace d}
    {tildeXCurr tildeXNext : Fin tildeM → Ω → StateSpace n}
    {tildeXi : Fin tildeM → Ω → LabelSpace d}
    {π : Measure (StateSpace n × StateSpace n)} [IsProbabilityMeasure π]
    {ν : Measure (LabelSpace d)} [IsProbabilityMeasure ν]
    (hπ₁ : TauCeti.HasFiniteMoment 2 (π.map Prod.fst))
    (hπ₂ : TauCeti.HasFiniteMoment 2 (π.map Prod.snd))
    (hν : TauCeti.HasFiniteMoment 2 ν)
    (hHatPair_law : ∀ i, HasLaw (fun ω ↦ (hatXCurr i ω, hatXNext i ω)) π P)
    (hHatPair_indep : iIndepFun (fun i ω ↦ (hatXCurr i ω, hatXNext i ω)) P)
    (hHatXi_law : ∀ i, HasLaw (hatXi i) ν P)
    (hHatXi_indep : iIndepFun hatXi P)
    (hTildePair_law : ∀ i, HasLaw (fun ω ↦ (tildeXCurr i ω, tildeXNext i ω)) π P)
    (hTildePair_indep : iIndepFun (fun i ω ↦ (tildeXCurr i ω, tildeXNext i ω)) P)
    (hTildeXi_law : ∀ i, HasLaw (tildeXi i) ν P)
    (hTildeXi_indep : iIndepFun tildeXi P)
    (hTrain_indep : IndepFun (fun ω i ↦ (hatXCurr i ω, hatXNext i ω)) (fun ω i ↦ hatXi i ω) P)
    (hTest_indep : IndepFun (fun ω i ↦ (tildeXCurr i ω, tildeXNext i ω)) (fun ω i ↦ tildeXi i ω) P)
    (hSplit_indep : IndepFun
      (fun ω ↦ ((fun i ↦ (hatXCurr i ω, hatXNext i ω)), (fun i ↦ hatXi i ω)))
      (fun ω ↦ ((fun i ↦ (tildeXCurr i ω, tildeXNext i ω)), (fun i ↦ tildeXi i ω))) P)
    {cIn cOut αIn αOut : ℝ}
    (hRateIn : HasEmpiricalW2Rate (pairedInputLaw (π.map Prod.fst) ν) cIn αIn)
    (hRateOut : HasEmpiricalW2Rate (π.map Prod.snd) cOut αOut)
    {E : Set Ω} (hE : MeasurableSet E)
    {dt : ℝ} {R : Ω → LiftedSpace n d → StateSpace n} {L_R : ℝ≥0}
    (hR_meas : ∀ z : LiftedSpace n d, Measurable fun ω ↦ R ω z)
    (hR_lip : ∀ ω ∈ E, LipschitzWith L_R (R ω))
    (hR_int : ∀ ω ∈ E, InterpolatesStep (residualTransition dt (R ω))
      (fun i ↦ hatXCurr i ω) (fun i ↦ hatXNext i ω) (fun i ↦ hatXi i ω)) :
    ∫ ω in E, wasserstein2Sq
        (sampleEmpiricalMeasure
          (fun i ↦ residualTransition dt (R ω) (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
        (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ∂P ≤
      12 * max cIn cOut * (1 + dt ^ 2 * (L_R : ℝ) ^ 2) *
        (min M tildeM : ℝ) ^ (-2 / mainWassersteinExp αIn αOut) := by
  have hwt := expectedOn_wasserstein2Sq_residualTransition_le_weighted hπ₁ hπ₂ hν hHatPair_law
    hHatPair_indep hHatXi_law hHatXi_indep hTildePair_law hTildePair_indep hTildeXi_law
    hTildeXi_indep hTrain_indep hTest_indep hSplit_indep hRateIn hRateOut hE hR_meas hR_lip hR_int
  have hpow_nn : 0 ≤ (min M tildeM : ℝ) ^ (-2 / mainWassersteinExp αIn αOut) :=
    Real.rpow_nonneg (by positivity) _
  have hcIn_le : cIn ≤ max cIn cOut := le_max_left _ _
  have hcOut_le : cOut ≤ max cIn cOut := le_max_right _ _
  have hcoeff : 8 * cIn * (1 + dt ^ 2 * (L_R : ℝ) ^ 2) + 4 * cOut ≤
      12 * max cIn cOut * (1 + dt ^ 2 * (L_R : ℝ) ^ 2) := by
    have hdt_nn : 0 ≤ dt ^ 2 * (L_R : ℝ) ^ 2 := by positivity
    nlinarith [hRateOut.pos_const]
  exact hwt.trans (mul_le_mul_of_nonneg_right hcoeff hpow_nn)

/-- Full-expectation `[0, 1]ⁿ` 2-Wasserstein bound for residual transitions: when `R ω` is
continuous everywhere and `residualTransition dt (R ω)` takes values in `unitCube n`,
`𝔼[W₂²] ≤ 12 max(C_in, C_out) (1 + dt² L_R²) min(M, M̃)^{-2/α} + n · P(Eᶜ)`. -/
theorem expected_wasserstein2Sq_residualTransition_unitCube_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M tildeM n d : ℕ} [NeZero M] [NeZero tildeM]
    {hatXCurr hatXNext : Fin M → Ω → StateSpace n} {hatXi : Fin M → Ω → LabelSpace d}
    {tildeXCurr tildeXNext : Fin tildeM → Ω → StateSpace n}
    {tildeXi : Fin tildeM → Ω → LabelSpace d}
    {π : Measure (StateSpace n × StateSpace n)} [IsProbabilityMeasure π]
    {ν : Measure (LabelSpace d)} [IsProbabilityMeasure ν]
    (hπ₁ : TauCeti.HasFiniteMoment 2 (π.map Prod.fst))
    (hπ₂ : TauCeti.HasFiniteMoment 2 (π.map Prod.snd))
    (hν : TauCeti.HasFiniteMoment 2 ν)
    (hHatPair_law : ∀ i, HasLaw (fun ω ↦ (hatXCurr i ω, hatXNext i ω)) π P)
    (hHatPair_indep : iIndepFun (fun i ω ↦ (hatXCurr i ω, hatXNext i ω)) P)
    (hHatXi_law : ∀ i, HasLaw (hatXi i) ν P)
    (hHatXi_indep : iIndepFun hatXi P)
    (hTildePair_law : ∀ i, HasLaw (fun ω ↦ (tildeXCurr i ω, tildeXNext i ω)) π P)
    (hTildePair_indep : iIndepFun (fun i ω ↦ (tildeXCurr i ω, tildeXNext i ω)) P)
    (hTildeXi_law : ∀ i, HasLaw (tildeXi i) ν P)
    (hTildeXi_indep : iIndepFun tildeXi P)
    (hTrain_indep : IndepFun (fun ω i ↦ (hatXCurr i ω, hatXNext i ω)) (fun ω i ↦ hatXi i ω) P)
    (hTest_indep : IndepFun (fun ω i ↦ (tildeXCurr i ω, tildeXNext i ω)) (fun ω i ↦ tildeXi i ω) P)
    (hSplit_indep : IndepFun
      (fun ω ↦ ((fun i ↦ (hatXCurr i ω, hatXNext i ω)), (fun i ↦ hatXi i ω)))
      (fun ω ↦ ((fun i ↦ (tildeXCurr i ω, tildeXNext i ω)), (fun i ↦ tildeXi i ω))) P)
    {cIn cOut αIn αOut : ℝ}
    (hRateIn : HasEmpiricalW2Rate (pairedInputLaw (π.map Prod.fst) ν) cIn αIn)
    (hRateOut : HasEmpiricalW2Rate (π.map Prod.snd) cOut αOut)
    {E : Set Ω} (hE : MeasurableSet E)
    {dt : ℝ} {R : Ω → LiftedSpace n d → StateSpace n} {L_R : ℝ≥0}
    (hR_meas : ∀ z : LiftedSpace n d, Measurable fun ω ↦ R ω z)
    (hR_cont : ∀ ω, Continuous (R ω))
    (hR_lip : ∀ ω ∈ E, LipschitzWith L_R (R ω))
    (hR_int : ∀ ω ∈ E, InterpolatesStep (residualTransition dt (R ω))
      (fun i ↦ hatXCurr i ω) (fun i ↦ hatXNext i ω) (fun i ↦ hatXi i ω))
    (hR_cube : ∀ ω z, residualTransition dt (R ω) z ∈ unitCube n)
    (hπ_cube : ∀ᵐ p ∂π, p.2 ∈ unitCube n) :
    ∫ ω, wasserstein2Sq
        (sampleEmpiricalMeasure
          (fun i ↦ residualTransition dt (R ω) (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
        (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ∂P ≤
      12 * max cIn cOut * (1 + dt ^ 2 * (L_R : ℝ) ^ 2) *
        (min M tildeM : ℝ) ^ (-2 / mainWassersteinExp αIn αOut) + (n : ℝ) * P.real Eᶜ :=
  expected_wasserstein2Sq_unitCube_of_bound hTildePair_law hTildeXi_law hE
    (F := fun ω ↦ residualTransition dt (R ω))
    (fun z ↦ by
      simp only [residualTransition_apply]
      exact measurable_const.add ((hR_meas z).const_smul dt))
    (fun ω ↦ by
      rw [residualTransition_def]
      exact continuous_fstLifted.add
        ((continuous_const : Continuous fun _ : LiftedSpace n d ↦ dt).smul (hR_cont ω)))
    hR_cube hπ_cube
    (expectedOn_wasserstein2Sq_residualTransition_le hπ₁ hπ₂ hν hHatPair_law hHatPair_indep
      hHatXi_law hHatXi_indep hTildePair_law hTildePair_indep hTildeXi_law hTildeXi_indep
      hTrain_indep hTest_indep hSplit_indep hRateIn hRateOut hE hR_meas hR_lip hR_int)

/-- Good-event expected 2-Wasserstein generalization bound for discretized SDE maps
`F(x, ξ) = x + dt • b(x) + ε • σ(ξ)` (weighted Hilbert-gluing form): under `L_b, L_σ`
Lipschitz regularity and training interpolation on a measurable event `E`, the conditional
expectation is bounded by `(8 C_in (1 + dt² L_b² + ε² L_σ²) + 4 C_out) min(M, M̃)^{-2/α}`. -/
theorem expectedOn_wasserstein2Sq_sdeTransition_le_weighted {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M tildeM n d : ℕ} [NeZero M] [NeZero tildeM]
    {hatXCurr hatXNext : Fin M → Ω → StateSpace n} {hatXi : Fin M → Ω → LabelSpace d}
    {tildeXCurr tildeXNext : Fin tildeM → Ω → StateSpace n}
    {tildeXi : Fin tildeM → Ω → LabelSpace d}
    {π : Measure (StateSpace n × StateSpace n)} [IsProbabilityMeasure π]
    {ν : Measure (LabelSpace d)} [IsProbabilityMeasure ν]
    (hπ₁ : TauCeti.HasFiniteMoment 2 (π.map Prod.fst))
    (hπ₂ : TauCeti.HasFiniteMoment 2 (π.map Prod.snd))
    (hν : TauCeti.HasFiniteMoment 2 ν)
    (hHatPair_law : ∀ i, HasLaw (fun ω ↦ (hatXCurr i ω, hatXNext i ω)) π P)
    (hHatPair_indep : iIndepFun (fun i ω ↦ (hatXCurr i ω, hatXNext i ω)) P)
    (hHatXi_law : ∀ i, HasLaw (hatXi i) ν P)
    (hHatXi_indep : iIndepFun hatXi P)
    (hTildePair_law : ∀ i, HasLaw (fun ω ↦ (tildeXCurr i ω, tildeXNext i ω)) π P)
    (hTildePair_indep : iIndepFun (fun i ω ↦ (tildeXCurr i ω, tildeXNext i ω)) P)
    (hTildeXi_law : ∀ i, HasLaw (tildeXi i) ν P)
    (hTildeXi_indep : iIndepFun tildeXi P)
    (hTrain_indep : IndepFun (fun ω i ↦ (hatXCurr i ω, hatXNext i ω)) (fun ω i ↦ hatXi i ω) P)
    (hTest_indep : IndepFun (fun ω i ↦ (tildeXCurr i ω, tildeXNext i ω)) (fun ω i ↦ tildeXi i ω) P)
    (hSplit_indep : IndepFun
      (fun ω ↦ ((fun i ↦ (hatXCurr i ω, hatXNext i ω)), (fun i ↦ hatXi i ω)))
      (fun ω ↦ ((fun i ↦ (tildeXCurr i ω, tildeXNext i ω)), (fun i ↦ tildeXi i ω))) P)
    {cIn cOut αIn αOut : ℝ}
    (hRateIn : HasEmpiricalW2Rate (pairedInputLaw (π.map Prod.fst) ν) cIn αIn)
    (hRateOut : HasEmpiricalW2Rate (π.map Prod.snd) cOut αOut)
    {E : Set Ω} (hE : MeasurableSet E)
    {dt ε : ℝ} {b : Ω → StateSpace n → StateSpace n} {L_b : ℝ≥0}
    {σ : Ω → LabelSpace d → StateSpace n} {L_σ : ℝ≥0}
    (hb_meas : ∀ x : StateSpace n, Measurable fun ω ↦ b ω x)
    (hσ_meas : ∀ ξ : LabelSpace d, Measurable fun ω ↦ σ ω ξ)
    (hb_lip : ∀ ω ∈ E, LipschitzWith L_b (b ω))
    (hσ_lip : ∀ ω ∈ E, LipschitzWith L_σ (σ ω))
    (hsde_int : ∀ ω ∈ E, InterpolatesStep (sdeTransition dt (b ω) ε (σ ω))
      (fun i ↦ hatXCurr i ω) (fun i ↦ hatXNext i ω) (fun i ↦ hatXi i ω)) :
    ∫ ω in E, wasserstein2Sq
        (sampleEmpiricalMeasure
          (fun i ↦ sdeTransition dt (b ω) ε (σ ω) (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
        (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ∂P ≤
      (8 * cIn * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2) + 4 * cOut) *
        (min M tildeM : ℝ) ^ (-2 / mainWassersteinExp αIn αOut) := by
  let F : Ω → LiftedSpace n d → StateSpace n := fun ω ↦ sdeTransition dt (b ω) ε (σ ω)
  let L_F : ℝ≥0 :=
    ⟨√(2 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2)), Real.sqrt_nonneg _⟩
  have hF_meas : ∀ z : LiftedSpace n d, Measurable fun ω ↦ F ω z := fun z ↦ by
    simp only [F, sdeTransition_apply]
    exact (measurable_const.add ((hb_meas (fstLifted z)).const_smul dt)).add
      ((hσ_meas (sndLifted z)).const_smul ε)
  have hF_lip : ∀ ω ∈ E, LipschitzWith L_F (F ω) := fun ω hω ↦
    lipschitzWith_sdeTransition (dt := dt) (ε := ε) (hb_lip ω hω) (hσ_lip ω hω)
  have hLHS_int := integrableOn_wasserstein2Sq_interpolator hπ₁ hπ₂ hν hHatPair_law hHatXi_law
    hTildePair_law hTildeXi_law hE hF_meas hF_lip hsde_int
  have hglued := expectedOn_wasserstein2Sq_of_pointwise hπ₁ hπ₂ hν
    hHatPair_law hHatPair_indep hHatXi_law hHatXi_indep hTildePair_law hTildePair_indep
    hTildeXi_law hTildeXi_indep hTrain_indep hTest_indep hSplit_indep hRateIn hRateOut
    hE hLHS_int (a := 4 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2)) (b := 2)
    (by positivity) zero_le_two
    fun ω hω ↦ wasserstein2Sq_generated_sdeTransition_le (hb_lip ω hω) (hσ_lip ω hω)
      (hsde_int ω hω)
  calc ∫ ω in E, wasserstein2Sq
        (sampleEmpiricalMeasure
          (fun i ↦ sdeTransition dt (b ω) ε (σ ω) (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
        (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ∂P
      ≤ (2 * (4 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2)) * cIn + 2 * 2 * cOut) *
          (min M tildeM : ℝ) ^ (-2 / mainWassersteinExp αIn αOut) := hglued
    _ = (8 * cIn * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2) + 4 * cOut) *
          (min M tildeM : ℝ) ^ (-2 / mainWassersteinExp αIn αOut) := by ring

/-- **Repaired Discretized SDE bound (factorized constant `12 max(C_in, C_out)`).**
Follows from `expectedOn_wasserstein2Sq_sdeTransition_le_weighted` and sharp Euclidean
Cauchy–Schwarz pushforward contraction (`ErrataCounterexamples.lean`). -/
theorem expectedOn_wasserstein2Sq_sdeTransition_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M tildeM n d : ℕ} [NeZero M] [NeZero tildeM]
    {hatXCurr hatXNext : Fin M → Ω → StateSpace n} {hatXi : Fin M → Ω → LabelSpace d}
    {tildeXCurr tildeXNext : Fin tildeM → Ω → StateSpace n}
    {tildeXi : Fin tildeM → Ω → LabelSpace d}
    {π : Measure (StateSpace n × StateSpace n)} [IsProbabilityMeasure π]
    {ν : Measure (LabelSpace d)} [IsProbabilityMeasure ν]
    (hπ₁ : TauCeti.HasFiniteMoment 2 (π.map Prod.fst))
    (hπ₂ : TauCeti.HasFiniteMoment 2 (π.map Prod.snd))
    (hν : TauCeti.HasFiniteMoment 2 ν)
    (hHatPair_law : ∀ i, HasLaw (fun ω ↦ (hatXCurr i ω, hatXNext i ω)) π P)
    (hHatPair_indep : iIndepFun (fun i ω ↦ (hatXCurr i ω, hatXNext i ω)) P)
    (hHatXi_law : ∀ i, HasLaw (hatXi i) ν P)
    (hHatXi_indep : iIndepFun hatXi P)
    (hTildePair_law : ∀ i, HasLaw (fun ω ↦ (tildeXCurr i ω, tildeXNext i ω)) π P)
    (hTildePair_indep : iIndepFun (fun i ω ↦ (tildeXCurr i ω, tildeXNext i ω)) P)
    (hTildeXi_law : ∀ i, HasLaw (tildeXi i) ν P)
    (hTildeXi_indep : iIndepFun tildeXi P)
    (hTrain_indep : IndepFun (fun ω i ↦ (hatXCurr i ω, hatXNext i ω)) (fun ω i ↦ hatXi i ω) P)
    (hTest_indep : IndepFun (fun ω i ↦ (tildeXCurr i ω, tildeXNext i ω)) (fun ω i ↦ tildeXi i ω) P)
    (hSplit_indep : IndepFun
      (fun ω ↦ ((fun i ↦ (hatXCurr i ω, hatXNext i ω)), (fun i ↦ hatXi i ω)))
      (fun ω ↦ ((fun i ↦ (tildeXCurr i ω, tildeXNext i ω)), (fun i ↦ tildeXi i ω))) P)
    {cIn cOut αIn αOut : ℝ}
    (hRateIn : HasEmpiricalW2Rate (pairedInputLaw (π.map Prod.fst) ν) cIn αIn)
    (hRateOut : HasEmpiricalW2Rate (π.map Prod.snd) cOut αOut)
    {E : Set Ω} (hE : MeasurableSet E)
    {dt ε : ℝ} {b : Ω → StateSpace n → StateSpace n} {L_b : ℝ≥0}
    {σ : Ω → LabelSpace d → StateSpace n} {L_σ : ℝ≥0}
    (hb_meas : ∀ x : StateSpace n, Measurable fun ω ↦ b ω x)
    (hσ_meas : ∀ ξ : LabelSpace d, Measurable fun ω ↦ σ ω ξ)
    (hb_lip : ∀ ω ∈ E, LipschitzWith L_b (b ω))
    (hσ_lip : ∀ ω ∈ E, LipschitzWith L_σ (σ ω))
    (hsde_int : ∀ ω ∈ E, InterpolatesStep (sdeTransition dt (b ω) ε (σ ω))
      (fun i ↦ hatXCurr i ω) (fun i ↦ hatXNext i ω) (fun i ↦ hatXi i ω)) :
    ∫ ω in E, wasserstein2Sq
        (sampleEmpiricalMeasure
          (fun i ↦ sdeTransition dt (b ω) ε (σ ω) (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
        (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ∂P ≤
      12 * max cIn cOut * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2) *
        (min M tildeM : ℝ) ^ (-2 / mainWassersteinExp αIn αOut) := by
  have hwt := expectedOn_wasserstein2Sq_sdeTransition_le_weighted hπ₁ hπ₂ hν hHatPair_law
    hHatPair_indep hHatXi_law hHatXi_indep hTildePair_law hTildePair_indep hTildeXi_law
    hTildeXi_indep hTrain_indep hTest_indep hSplit_indep hRateIn hRateOut hE hb_meas hσ_meas
    hb_lip hσ_lip hsde_int
  have hpow_nn : 0 ≤ (min M tildeM : ℝ) ^ (-2 / mainWassersteinExp αIn αOut) :=
    Real.rpow_nonneg (by positivity) _
  have hcIn_le : cIn ≤ max cIn cOut := le_max_left _ _
  have hcOut_le : cOut ≤ max cIn cOut := le_max_right _ _
  have hcoeff : 8 * cIn * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2) + 4 * cOut ≤
      12 * max cIn cOut * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2) := by
    have h_nn : 0 ≤ dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2 := by positivity
    nlinarith [hRateOut.pos_const]
  exact hwt.trans (mul_le_mul_of_nonneg_right hcoeff hpow_nn)

/-- **Full-expectation `[0, 1]ⁿ` Discretized SDE bound**: when `b ω` and `σ ω` are continuous and
`sdeTransition dt (b ω) ε (σ ω)` takes values in `unitCube n`,
`𝔼[W₂²] ≤ 12 max(C_in, C_out) (1 + dt² L_b² + ε² L_σ²) min(M, M̃)^{-2/α} + n · P(Eᶜ)`. -/
theorem expected_wasserstein2Sq_sdeTransition_unitCube_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M tildeM n d : ℕ} [NeZero M] [NeZero tildeM]
    {hatXCurr hatXNext : Fin M → Ω → StateSpace n} {hatXi : Fin M → Ω → LabelSpace d}
    {tildeXCurr tildeXNext : Fin tildeM → Ω → StateSpace n}
    {tildeXi : Fin tildeM → Ω → LabelSpace d}
    {π : Measure (StateSpace n × StateSpace n)} [IsProbabilityMeasure π]
    {ν : Measure (LabelSpace d)} [IsProbabilityMeasure ν]
    (hπ₁ : TauCeti.HasFiniteMoment 2 (π.map Prod.fst))
    (hπ₂ : TauCeti.HasFiniteMoment 2 (π.map Prod.snd))
    (hν : TauCeti.HasFiniteMoment 2 ν)
    (hHatPair_law : ∀ i, HasLaw (fun ω ↦ (hatXCurr i ω, hatXNext i ω)) π P)
    (hHatPair_indep : iIndepFun (fun i ω ↦ (hatXCurr i ω, hatXNext i ω)) P)
    (hHatXi_law : ∀ i, HasLaw (hatXi i) ν P)
    (hHatXi_indep : iIndepFun hatXi P)
    (hTildePair_law : ∀ i, HasLaw (fun ω ↦ (tildeXCurr i ω, tildeXNext i ω)) π P)
    (hTildePair_indep : iIndepFun (fun i ω ↦ (tildeXCurr i ω, tildeXNext i ω)) P)
    (hTildeXi_law : ∀ i, HasLaw (tildeXi i) ν P)
    (hTildeXi_indep : iIndepFun tildeXi P)
    (hTrain_indep : IndepFun (fun ω i ↦ (hatXCurr i ω, hatXNext i ω)) (fun ω i ↦ hatXi i ω) P)
    (hTest_indep : IndepFun (fun ω i ↦ (tildeXCurr i ω, tildeXNext i ω)) (fun ω i ↦ tildeXi i ω) P)
    (hSplit_indep : IndepFun
      (fun ω ↦ ((fun i ↦ (hatXCurr i ω, hatXNext i ω)), (fun i ↦ hatXi i ω)))
      (fun ω ↦ ((fun i ↦ (tildeXCurr i ω, tildeXNext i ω)), (fun i ↦ tildeXi i ω))) P)
    {cIn cOut αIn αOut : ℝ}
    (hRateIn : HasEmpiricalW2Rate (pairedInputLaw (π.map Prod.fst) ν) cIn αIn)
    (hRateOut : HasEmpiricalW2Rate (π.map Prod.snd) cOut αOut)
    {E : Set Ω} (hE : MeasurableSet E)
    {dt ε : ℝ} {b : Ω → StateSpace n → StateSpace n} {L_b : ℝ≥0}
    {σ : Ω → LabelSpace d → StateSpace n} {L_σ : ℝ≥0}
    (hb_meas : ∀ x : StateSpace n, Measurable fun ω ↦ b ω x)
    (hσ_meas : ∀ ξ : LabelSpace d, Measurable fun ω ↦ σ ω ξ)
    (hb_cont : ∀ ω, Continuous (b ω))
    (hσ_cont : ∀ ω, Continuous (σ ω))
    (hb_lip : ∀ ω ∈ E, LipschitzWith L_b (b ω))
    (hσ_lip : ∀ ω ∈ E, LipschitzWith L_σ (σ ω))
    (hsde_int : ∀ ω ∈ E, InterpolatesStep (sdeTransition dt (b ω) ε (σ ω))
      (fun i ↦ hatXCurr i ω) (fun i ↦ hatXNext i ω) (fun i ↦ hatXi i ω))
    (hsde_cube : ∀ ω z, sdeTransition dt (b ω) ε (σ ω) z ∈ unitCube n)
    (hπ_cube : ∀ᵐ p ∂π, p.2 ∈ unitCube n) :
    ∫ ω, wasserstein2Sq
        (sampleEmpiricalMeasure
          (fun i ↦ sdeTransition dt (b ω) ε (σ ω) (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
        (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ∂P ≤
      12 * max cIn cOut * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2) *
        (min M tildeM : ℝ) ^ (-2 / mainWassersteinExp αIn αOut) + (n : ℝ) * P.real Eᶜ :=
  expected_wasserstein2Sq_unitCube_of_bound hTildePair_law hTildeXi_law hE
    (F := fun ω ↦ sdeTransition dt (b ω) ε (σ ω))
    (fun z ↦ by
      simp only [sdeTransition_apply]
      exact (measurable_const.add ((hb_meas (fstLifted z)).const_smul dt)).add
        ((hσ_meas (sndLifted z)).const_smul ε))
    (fun ω ↦ by
      rw [sdeTransition_def]
      exact (continuous_fstLifted.add
        ((continuous_const : Continuous fun _ : LiftedSpace n d ↦ dt).smul
          ((hb_cont ω).comp continuous_fstLifted))).add
        ((continuous_const : Continuous fun _ : LiftedSpace n d ↦ ε).smul
          ((hσ_cont ω).comp continuous_sndLifted)))
    hsde_cube hπ_cube
    (expectedOn_wasserstein2Sq_sdeTransition_le hπ₁ hπ₂ hν hHatPair_law hHatPair_indep
      hHatXi_law hHatXi_indep hTildePair_law hTildePair_indep hTildeXi_law hTildeXi_indep
      hTrain_indep hTest_indep hSplit_indep hRateIn hRateOut hE hb_meas hσ_meas hb_lip hσ_lip
      hsde_int)

/-! ### High-probability union-bound analogues and Kirszbraun composition (`main.tex:706–708`) -/

private theorem measureReal_of_tail_subset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E E₁ E₂ E₃ E₄ G : Set Ω} {δ δ₀ : ℝ}
    (hE_null : NullMeasurableSet E P) (hE_prob : 1 - δ₀ ≤ P.real E)
    (h1 : P.real E₁ ≤ δ / 4) (h2 : P.real E₂ ≤ δ / 4)
    (h3 : P.real E₃ ≤ δ / 4) (h4 : P.real E₄ ≤ δ / 4)
    (hgood : ∀ ω ∈ E, ω ∉ E₁ → ω ∉ E₂ → ω ∉ E₃ → ω ∉ E₄ → ω ∈ G) :
    1 - (δ + δ₀) ≤ P.real G := by
  have hsub : Gᶜ ⊆ Eᶜ ∪ E₁ ∪ E₂ ∪ E₃ ∪ E₄ := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, not_or, mem_compl_iff, not_not] at hnot
    rcases hnot with ⟨⟨⟨⟨hE_mem, h1n⟩, h2n⟩, h3n⟩, h4n⟩
    exact hω (hgood ω hE_mem h1n h2n h3n h4n)
  have hEc_le : P.real Eᶜ ≤ δ₀ := by
    rw [probReal_compl_eq_one_sub₀ hE_null]
    linarith
  have hcompl_le : P.real Gᶜ ≤ δ + δ₀ := by
    calc P.real Gᶜ ≤ P.real (Eᶜ ∪ E₁ ∪ E₂ ∪ E₃ ∪ E₄) := measureReal_mono hsub
      _ ≤ P.real (Eᶜ ∪ E₁ ∪ E₂ ∪ E₃) + P.real E₄ := measureReal_union_le _ _
      _ ≤ P.real (Eᶜ ∪ E₁ ∪ E₂) + P.real E₃ + P.real E₄ := by
          gcongr; exact measureReal_union_le _ _
      _ ≤ P.real (Eᶜ ∪ E₁) + P.real E₂ + P.real E₃ + P.real E₄ := by
          gcongr; exact measureReal_union_le _ _
      _ ≤ P.real Eᶜ + P.real E₁ + P.real E₂ + P.real E₃ + P.real E₄ := by
          gcongr; exact measureReal_union_le _ _
      _ ≤ δ₀ + δ / 4 + δ / 4 + δ / 4 + δ / 4 := by gcongr
      _ = δ + δ₀ := by ring
  have houter : 1 ≤ P.real Gᶜ + P.real G := by
    have hsub_u : (Set.univ : Set Ω) ⊆ Gᶜ ∪ G := fun ω _ ↦ (em (ω ∈ G)).symm
    have h1_le : 1 ≤ P.real (Gᶜ ∪ G) := by
      rw [← probReal_univ (μ := P)]; exact measureReal_mono hsub_u
    linarith [measureReal_union_le (μ := P) Gᶜ G]
  linarith

private theorem wasserstein2Sq_generated_le_of_emp_bounds {M tildeM n d : ℕ} [NeZero M]
    [NeZero tildeM] {η : Measure (LiftedSpace n d)} [IsProbabilityMeasure η]
    {ρ₂ : Measure (StateSpace n)} [IsProbabilityMeasure ρ₂]
    (hη : TauCeti.HasFiniteMoment 2 η) (hρ₂ : TauCeti.HasFiniteMoment 2 ρ₂)
    {F : LiftedSpace n d → StateSpace n} {L_F : ℝ≥0} (hF_lip : LipschitzWith L_F F)
    {hatXCurr hatXNext : Fin M → StateSpace n} {hatXi : Fin M → LabelSpace d}
    (hF_int : InterpolatesStep F hatXCurr hatXNext hatXi)
    {tildeXCurr tildeXNext : Fin tildeM → StateSpace n} {tildeXi : Fin tildeM → LabelSpace d}
    {B_in B_out : ℝ}
    (hle1 : wasserstein2Sq η
      (sampleEmpiricalMeasure (fun i ↦ mkLifted (hatXCurr i) (hatXi i))) ≤ B_in)
    (hle2 : wasserstein2Sq η
      (sampleEmpiricalMeasure (fun i ↦ mkLifted (tildeXCurr i) (tildeXi i))) ≤ B_in)
    (hle3 : wasserstein2Sq ρ₂ (sampleEmpiricalMeasure hatXNext) ≤ B_out)
    (hle4 : wasserstein2Sq ρ₂ (sampleEmpiricalMeasure tildeXNext) ≤ B_out) :
    wasserstein2Sq
      (sampleEmpiricalMeasure (fun i ↦ F (mkLifted (tildeXCurr i) (tildeXi i))))
      (sampleEmpiricalMeasure tildeXNext) ≤ 8 * (L_F : ℝ) ^ 2 * B_in + 8 * B_out := by
  have htri := wasserstein2Sq_generated_le_two_mul_lip_sq_add hF_lip hF_int
    (tildeXCurr := tildeXCurr) (tildeXNext := tildeXNext) (tildeXi := tildeXi)
  have hZ_tri := wasserstein2Sq_le_two_mul_add
    (hasFiniteMoment_sampleEmpiricalMeasure (fun i ↦ mkLifted (hatXCurr i) (hatXi i)))
    hη (hasFiniteMoment_sampleEmpiricalMeasure (fun i ↦ mkLifted (tildeXCurr i) (tildeXi i)))
  rw [wasserstein2Sq_symm (sampleEmpiricalMeasure (fun i ↦ mkLifted (hatXCurr i) (hatXi i)))
    η] at hZ_tri
  have hN_tri := wasserstein2Sq_le_two_mul_add
    (hasFiniteMoment_sampleEmpiricalMeasure hatXNext)
    hρ₂ (hasFiniteMoment_sampleEmpiricalMeasure tildeXNext)
  rw [wasserstein2Sq_symm (sampleEmpiricalMeasure hatXNext) ρ₂] at hN_tri
  have hZ_le : wasserstein2Sq
      (sampleEmpiricalMeasure (fun i ↦ mkLifted (hatXCurr i) (hatXi i)))
      (sampleEmpiricalMeasure (fun i ↦ mkLifted (tildeXCurr i) (tildeXi i))) ≤ 4 * B_in := by
    linarith
  have hN_le : wasserstein2Sq (sampleEmpiricalMeasure hatXNext)
      (sampleEmpiricalMeasure tildeXNext) ≤ 4 * B_out := by
    linarith
  have hL_le : (L_F : ℝ) ^ 2 * wasserstein2Sq
      (sampleEmpiricalMeasure (fun i ↦ mkLifted (hatXCurr i) (hatXi i)))
      (sampleEmpiricalMeasure (fun i ↦ mkLifted (tildeXCurr i) (tildeXi i))) ≤
      (L_F : ℝ) ^ 2 * (4 * B_in) :=
    mul_le_mul_of_nonneg_left hZ_le (sq_nonneg _)
  linarith

/-- High-probability 2-Wasserstein bound for general lifted interpolators: assuming
`LipschitzWith L_F (F ω)` and training interpolation on a null-measurable event `E` of probability
at least `1 - δ₀` and four empirical tail bounds of failure probability at most `δ / 4`, with
probability at least `1 - (δ + δ₀)` we have `W₂(ρ̂_{t+1}, ρ̃_{t+1})² ≤ 8 L_F² B_in + 8 B_out`.
-/
theorem measureReal_wasserstein2Sq_interpolator_le_of_tail_on {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M tildeM n d : ℕ} [NeZero M] [NeZero tildeM]
    {hatXCurr hatXNext : Fin M → Ω → StateSpace n} {hatXi : Fin M → Ω → LabelSpace d}
    {tildeXCurr tildeXNext : Fin tildeM → Ω → StateSpace n}
    {tildeXi : Fin tildeM → Ω → LabelSpace d}
    {η : Measure (LiftedSpace n d)} [IsProbabilityMeasure η]
    {ρ₂ : Measure (StateSpace n)} [IsProbabilityMeasure ρ₂]
    (hη : TauCeti.HasFiniteMoment 2 η) (hρ₂ : TauCeti.HasFiniteMoment 2 ρ₂)
    {E : Set Ω} (hE_null : NullMeasurableSet E P) {δ₀ : ℝ} (hE_prob : 1 - δ₀ ≤ P.real E)
    {F : Ω → LiftedSpace n d → StateSpace n} {L_F : ℝ≥0}
    (hF_lip : ∀ ω ∈ E, LipschitzWith L_F (F ω))
    (hF_int : ∀ ω ∈ E, InterpolatesStep (F ω) (fun i ↦ hatXCurr i ω) (fun i ↦ hatXNext i ω)
      (fun i ↦ hatXi i ω))
    {B_in B_out δ : ℝ}
    (h1 : P.real {ω | B_in < wasserstein2Sq η
      (sampleEmpiricalMeasure (fun i ↦ mkLifted (hatXCurr i ω) (hatXi i ω)))} ≤ δ / 4)
    (h2 : P.real {ω | B_in < wasserstein2Sq η
      (sampleEmpiricalMeasure (fun i ↦ mkLifted (tildeXCurr i ω) (tildeXi i ω)))} ≤ δ / 4)
    (h3 : P.real {ω | B_out < wasserstein2Sq ρ₂
      (sampleEmpiricalMeasure (fun i ↦ hatXNext i ω))} ≤ δ / 4)
    (h4 : P.real {ω | B_out < wasserstein2Sq ρ₂
      (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω))} ≤ δ / 4) :
    1 - (δ + δ₀) ≤ P.real {ω | wasserstein2Sq
      (sampleEmpiricalMeasure (fun i ↦ F ω (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
      (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ≤ 8 * (L_F : ℝ) ^ 2 * B_in + 8 * B_out} :=
  by
  refine measureReal_of_tail_subset hE_null hE_prob h1 h2 h3 h4 fun ω hω h1n h2n h3n h4n ↦ ?_
  exact wasserstein2Sq_generated_le_of_emp_bounds hη hρ₂ (hF_lip ω hω) (hF_int ω hω)
    (not_lt.mp h1n) (not_lt.mp h2n) (not_lt.mp h3n) (not_lt.mp h4n)

/-- High-probability 2-Wasserstein bound for residual transitions `F(x, ξ) = x + dt • R(x, ξ)`:
with residual Lipschitz bound `L_R` and interpolation on `E` (`P.real E ≥ 1 - δ₀`), with
probability at least `1 - (δ + δ₀)` we have
`W₂(ρ̂_{t+1}, ρ̃_{t+1})² ≤ 16 (1 + dt² L_R²) B_in + 8 B_out`. -/
theorem measureReal_wasserstein2Sq_residualTransition_le_of_tail_on {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M tildeM n d : ℕ} [NeZero M] [NeZero tildeM]
    {hatXCurr hatXNext : Fin M → Ω → StateSpace n} {hatXi : Fin M → Ω → LabelSpace d}
    {tildeXCurr tildeXNext : Fin tildeM → Ω → StateSpace n}
    {tildeXi : Fin tildeM → Ω → LabelSpace d}
    {η : Measure (LiftedSpace n d)} [IsProbabilityMeasure η]
    {ρ₂ : Measure (StateSpace n)} [IsProbabilityMeasure ρ₂]
    (hη : TauCeti.HasFiniteMoment 2 η) (hρ₂ : TauCeti.HasFiniteMoment 2 ρ₂)
    {E : Set Ω} (hE_null : NullMeasurableSet E P) {δ₀ : ℝ} (hE_prob : 1 - δ₀ ≤ P.real E)
    {dt : ℝ} {R : Ω → LiftedSpace n d → StateSpace n} {L_R : ℝ≥0}
    (hR_lip : ∀ ω ∈ E, LipschitzWith L_R (R ω))
    (hR_int : ∀ ω ∈ E, InterpolatesStep (residualTransition dt (R ω))
      (fun i ↦ hatXCurr i ω) (fun i ↦ hatXNext i ω) (fun i ↦ hatXi i ω))
    {B_in B_out δ : ℝ}
    (h1 : P.real {ω | B_in < wasserstein2Sq η
      (sampleEmpiricalMeasure (fun i ↦ mkLifted (hatXCurr i ω) (hatXi i ω)))} ≤ δ / 4)
    (h2 : P.real {ω | B_in < wasserstein2Sq η
      (sampleEmpiricalMeasure (fun i ↦ mkLifted (tildeXCurr i ω) (tildeXi i ω)))} ≤ δ / 4)
    (h3 : P.real {ω | B_out < wasserstein2Sq ρ₂
      (sampleEmpiricalMeasure (fun i ↦ hatXNext i ω))} ≤ δ / 4)
    (h4 : P.real {ω | B_out < wasserstein2Sq ρ₂
      (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω))} ≤ δ / 4) :
    1 - (δ + δ₀) ≤ P.real {ω | wasserstein2Sq
      (sampleEmpiricalMeasure
        (fun i ↦ residualTransition dt (R ω) (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
      (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ≤
      16 * (1 + dt ^ 2 * (L_R : ℝ) ^ 2) * B_in + 8 * B_out} := by
  have h := measureReal_wasserstein2Sq_interpolator_le_of_tail_on hη hρ₂ hE_null hE_prob
    (F := fun ω ↦ residualTransition dt (R ω))
    (L_F := ⟨√(2 * (1 + dt ^ 2 * (L_R : ℝ) ^ 2)), Real.sqrt_nonneg _⟩)
    (fun ω hω ↦ lipschitzWith_residualTransition (dt := dt) (hR_lip ω hω)) hR_int h1 h2 h3 h4
  have hsq : (√(2 * (1 + dt ^ 2 * (L_R : ℝ) ^ 2))) ^ 2 = 2 * (1 + dt ^ 2 * (L_R : ℝ) ^ 2) :=
    Real.sq_sqrt (by positivity)
  refine h.trans_eq (congrArg P.real ?_)
  ext ω
  simp only [mem_ofPred_eq]
  change (wasserstein2Sq _ _ ≤ 8 * (√(2 * (1 + dt ^ 2 * (L_R : ℝ) ^ 2))) ^ 2 * B_in + 8 * B_out) ↔
    (wasserstein2Sq _ _ ≤ 16 * (1 + dt ^ 2 * (L_R : ℝ) ^ 2) * B_in + 8 * B_out)
  rw [hsq, show 8 * (2 * (1 + dt ^ 2 * (L_R : ℝ) ^ 2)) * B_in =
    16 * (1 + dt ^ 2 * (L_R : ℝ) ^ 2) * B_in by ring]

/-- High-probability 2-Wasserstein bound for discretized SDE transitions
`F(x, ξ) = x + dt • b(x) + ε • σ(ξ)`: with `L_b, L_σ` Lipschitz bounds and interpolation on `E`
(`P.real E ≥ 1 - δ₀`), with probability at least `1 - (δ + δ₀)` we have
`W₂(ρ̂_{t+1}, ρ̃_{t+1})² ≤ 16 (1 + dt² L_b² + ε² L_σ²) B_in + 8 B_out`. -/
theorem measureReal_wasserstein2Sq_sdeTransition_le_of_tail_on {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M tildeM n d : ℕ} [NeZero M] [NeZero tildeM]
    {hatXCurr hatXNext : Fin M → Ω → StateSpace n} {hatXi : Fin M → Ω → LabelSpace d}
    {tildeXCurr tildeXNext : Fin tildeM → Ω → StateSpace n}
    {tildeXi : Fin tildeM → Ω → LabelSpace d}
    {η : Measure (LiftedSpace n d)} [IsProbabilityMeasure η]
    {ρ₂ : Measure (StateSpace n)} [IsProbabilityMeasure ρ₂]
    (hη : TauCeti.HasFiniteMoment 2 η) (hρ₂ : TauCeti.HasFiniteMoment 2 ρ₂)
    {E : Set Ω} (hE_null : NullMeasurableSet E P) {δ₀ : ℝ} (hE_prob : 1 - δ₀ ≤ P.real E)
    {dt ε : ℝ} {b : Ω → StateSpace n → StateSpace n} {L_b : ℝ≥0}
    {σ : Ω → LabelSpace d → StateSpace n} {L_σ : ℝ≥0}
    (hb_lip : ∀ ω ∈ E, LipschitzWith L_b (b ω))
    (hσ_lip : ∀ ω ∈ E, LipschitzWith L_σ (σ ω))
    (hsde_int : ∀ ω ∈ E, InterpolatesStep (sdeTransition dt (b ω) ε (σ ω))
      (fun i ↦ hatXCurr i ω) (fun i ↦ hatXNext i ω) (fun i ↦ hatXi i ω))
    {B_in B_out δ : ℝ}
    (h1 : P.real {ω | B_in < wasserstein2Sq η
      (sampleEmpiricalMeasure (fun i ↦ mkLifted (hatXCurr i ω) (hatXi i ω)))} ≤ δ / 4)
    (h2 : P.real {ω | B_in < wasserstein2Sq η
      (sampleEmpiricalMeasure (fun i ↦ mkLifted (tildeXCurr i ω) (tildeXi i ω)))} ≤ δ / 4)
    (h3 : P.real {ω | B_out < wasserstein2Sq ρ₂
      (sampleEmpiricalMeasure (fun i ↦ hatXNext i ω))} ≤ δ / 4)
    (h4 : P.real {ω | B_out < wasserstein2Sq ρ₂
      (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω))} ≤ δ / 4) :
    1 - (δ + δ₀) ≤ P.real {ω | wasserstein2Sq
      (sampleEmpiricalMeasure
        (fun i ↦ sdeTransition dt (b ω) ε (σ ω) (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
      (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ≤
      16 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2) * B_in + 8 * B_out} := by
  have h := measureReal_wasserstein2Sq_interpolator_le_of_tail_on hη hρ₂ hE_null hE_prob
    (F := fun ω ↦ sdeTransition dt (b ω) ε (σ ω))
    (L_F := ⟨√(2 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2)), Real.sqrt_nonneg _⟩)
    (fun ω hω ↦ lipschitzWith_sdeTransition (dt := dt) (ε := ε) (hb_lip ω hω) (hσ_lip ω hω))
    hsde_int h1 h2 h3 h4
  have hsq : (√(2 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2))) ^ 2 =
      2 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2) :=
    Real.sq_sqrt (by positivity)
  refine h.trans_eq (congrArg P.real ?_)
  ext ω
  simp only [mem_ofPred_eq]
  change (wasserstein2Sq _ _ ≤
    8 * (√(2 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2))) ^ 2 * B_in + 8 * B_out) ↔
    (wasserstein2Sq _ _ ≤
      16 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2) * B_in + 8 * B_out)
  rw [hsq, show 8 * (2 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2)) * B_in =
    16 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2) * B_in by ring]

/-- Existential high-probability 2-Wasserstein bound: whenever on a null-measurable event `E` of
probability at least `1 - δ₀` there exists an `L_F`-Lipschitz interpolant `F`, and the four
empirical tail probabilities are each at most `δ / 4`, then with probability at least
`1 - (δ + δ₀)` there exists an `L_F`-Lipschitz interpolant satisfying
`W₂(ρ̂_{t+1}, ρ̃_{t+1})² ≤ 8 L_F² B_in + 8 B_out`. -/
theorem measureReal_exists_wasserstein2Sq_interpolator_le_of_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M tildeM n d : ℕ} [NeZero M] [NeZero tildeM]
    {hatXCurr hatXNext : Fin M → Ω → StateSpace n} {hatXi : Fin M → Ω → LabelSpace d}
    {tildeXCurr tildeXNext : Fin tildeM → Ω → StateSpace n}
    {tildeXi : Fin tildeM → Ω → LabelSpace d}
    {η : Measure (LiftedSpace n d)} [IsProbabilityMeasure η]
    {ρ₂ : Measure (StateSpace n)} [IsProbabilityMeasure ρ₂]
    (hη : TauCeti.HasFiniteMoment 2 η) (hρ₂ : TauCeti.HasFiniteMoment 2 ρ₂)
    {E : Set Ω} (hE_null : NullMeasurableSet E P) {δ₀ : ℝ} (hE_prob : 1 - δ₀ ≤ P.real E)
    {L_F : ℝ≥0}
    (hE_exists : ∀ ω ∈ E, ∃ F : LiftedSpace n d → StateSpace n,
      InterpolatesStep F (fun i ↦ hatXCurr i ω) (fun i ↦ hatXNext i ω) (fun i ↦ hatXi i ω) ∧
      LipschitzWith L_F F)
    {B_in B_out δ : ℝ}
    (h1 : P.real {ω | B_in < wasserstein2Sq η
      (sampleEmpiricalMeasure (fun i ↦ mkLifted (hatXCurr i ω) (hatXi i ω)))} ≤ δ / 4)
    (h2 : P.real {ω | B_in < wasserstein2Sq η
      (sampleEmpiricalMeasure (fun i ↦ mkLifted (tildeXCurr i ω) (tildeXi i ω)))} ≤ δ / 4)
    (h3 : P.real {ω | B_out < wasserstein2Sq ρ₂
      (sampleEmpiricalMeasure (fun i ↦ hatXNext i ω))} ≤ δ / 4)
    (h4 : P.real {ω | B_out < wasserstein2Sq ρ₂
      (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω))} ≤ δ / 4) :
    1 - (δ + δ₀) ≤ P.real {ω | ∃ F : LiftedSpace n d → StateSpace n,
      InterpolatesStep F (fun i ↦ hatXCurr i ω) (fun i ↦ hatXNext i ω) (fun i ↦ hatXi i ω) ∧
      LipschitzWith L_F F ∧
      wasserstein2Sq
        (sampleEmpiricalMeasure (fun i ↦ F (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
        (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ≤
        8 * (L_F : ℝ) ^ 2 * B_in + 8 * B_out} := by
  refine measureReal_of_tail_subset hE_null hE_prob h1 h2 h3 h4 fun ω hω h1n h2n h3n h4n ↦ ?_
  obtain ⟨F, hF_int, hF_lip⟩ := hE_exists ω hω
  exact ⟨F, hF_int, hF_lip, wasserstein2Sq_generated_le_of_emp_bounds hη hρ₂ hF_lip hF_int
    (not_lt.mp h1n) (not_lt.mp h2n) (not_lt.mp h3n) (not_lt.mp h4n)⟩

/-- End-to-end spherical concentration and Kirszbraun generalization bound: combining spherical
label separation concentration, range-preserving Kirszbraun interpolation, and the four-event
empirical tail union bound for random datasets with uniform spherical labels `hatXi` and a.s.
`[0, 1]ⁿ` target states `hatXNext`. -/
theorem measureReal_exists_kirszbraun_wasserstein2Sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M tildeM n d : ℕ} [NeZero M] [NeZero tildeM]
    {hatXCurr hatXNext : Fin M → Ω → StateSpace n}
    {hatXi : Fin M → Ω → Metric.sphere (0 : LabelSpace d) 1}
    {tildeXCurr tildeXNext : Fin tildeM → Ω → StateSpace n}
    {tildeXi : Fin tildeM → Ω → LabelSpace d}
    {η : Measure (LiftedSpace n d)} [IsProbabilityMeasure η]
    {ρ₂ : Measure (StateSpace n)} [IsProbabilityMeasure ρ₂]
    (hη : TauCeti.HasFiniteMoment 2 η) (hρ₂ : TauCeti.HasFiniteMoment 2 ρ₂)
    (hHatXi_indep : iIndepFun hatXi P)
    (hHatXi_law : ∀ i, HasLaw (hatXi i) (TauCeti.Probability.uniformSphereMeasure (LabelSpace d)) P)
    (hHatNext_cube : ∀ᵐ ω ∂P, ∀ i : Fin M, hatXNext i ω ∈ unitCube n)
    {δ δ₀ B_in B_out : ℝ} (hM : 2 ≤ M) (hδ₀0 : 0 < δ₀) (hδ₀1 : δ₀ < 1)
    (hd : max (lipschitzSlackConst (1 / 32) δ₀ ^ 2 * Real.log (((1 + 1) * M : ℕ) : ℝ)) 2 ≤
      (d : ℝ))
    (h1 : P.real {ω | B_in < wasserstein2Sq η
      (sampleEmpiricalMeasure (fun i ↦ mkLifted (hatXCurr i ω) (hatXi i ω : LabelSpace d)))} ≤
      δ / 4)
    (h2 : P.real {ω | B_in < wasserstein2Sq η
      (sampleEmpiricalMeasure (fun i ↦ mkLifted (tildeXCurr i ω) (tildeXi i ω)))} ≤ δ / 4)
    (h3 : P.real {ω | B_out < wasserstein2Sq ρ₂
      (sampleEmpiricalMeasure (fun i ↦ hatXNext i ω))} ≤ δ / 4)
    (h4 : P.real {ω | B_out < wasserstein2Sq ρ₂
      (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω))} ≤ δ / 4) :
    let B := (√(n : ℝ) / √2) *
      (1 + lipschitzSlackConst (1 / 32) δ₀ * √(Real.log (((1 + 1) * M : ℕ) : ℝ) / (d : ℝ)))
    1 - (δ + δ₀) ≤ P.real {ω | ∃ F : LiftedSpace n d → StateSpace n,
      InterpolatesStep F (fun i ↦ hatXCurr i ω) (fun i ↦ hatXNext i ω)
        (fun i ↦ (hatXi i ω : LabelSpace d)) ∧
      Set.range F ⊆ unitCube n ∧
      LipschitzWith (Real.toNNReal B) F ∧
      wasserstein2Sq
        (sampleEmpiricalMeasure (fun i ↦ F (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
        (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ≤
        8 * B ^ 2 * B_in + 8 * B_out} := by
  intro B
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := (le_max_right _ _).trans hd
  have hd_pos : 0 < d := Nat.cast_pos.mp (by linarith : (0 : ℝ) < (d : ℝ))
  have _ : NeZero d := ⟨hd_pos.ne'⟩
  let e : Fin M × Fin 1 ≃ Fin M := Equiv.prodUnique (Fin M) (Fin 1)
  let xi1 : Fin M → Fin 1 → Ω → Metric.sphere (0 : LabelSpace d) 1 := fun i _ ω ↦ hatXi i ω
  have hxi1_indep : iIndepFun (fun u : Fin M × Fin 1 ↦ xi1 u.1 u.2) P := by
    have hcomp : (fun u : Fin M × Fin 1 ↦ xi1 u.1 u.2) = fun u ↦ hatXi (e u) := by
      funext u; rfl
    rw [hcomp]
    exact hHatXi_indep.precomp e.injective
  have hxi1_law : ∀ i t, HasLaw (xi1 i t)
      (TauCeti.Probability.uniformSphereMeasure (LabelSpace d)) P := fun i _ ↦ hHatXi_law i
  set ε : ℝ := sphereSeparationThreshold (1 / 32) M 1 d δ₀
  let E_sep : Set Ω := {ω | ∀ u v : Fin M × Fin 1, u ≠ v →
    √(2 * (1 - ε)) ≤ ‖(xi1 u.1 u.2 ω : LabelSpace d) - (xi1 v.1 v.2 ω : LabelSpace d)‖}
  have hE_sep_prob : 1 - δ₀ ≤ P.real E_sep := by
    refine measureReal_forall_norm_sub_ge_sphereSeparationThreshold hxi1_law hM le_rfl hδ₀0 hδ₀1
      (by norm_num : (0 : ℝ) < 1 / 32) hd fun u v huv r hr ↦ ?_
    have hfst : u.1 ≠ v.1 := fun heq ↦ huv (Prod.ext heq (Subsingleton.elim u.2 v.2))
    simpa [xi1] using measureReal_abs_inner_ge_uniformSphere (hHatXi_indep.indepFun hfst)
      (hHatXi_law u.1) (hHatXi_law v.1) hr.1
  have hE_sep_null : NullMeasurableSet E_sep P := by
    have hE_eq : E_sep = ⋂ u : Fin M × Fin 1, ⋂ v : Fin M × Fin 1, ⋂ (_ : u ≠ v),
        (fun ω ↦ (xi1 u.1 u.2 ω, xi1 v.1 v.2 ω)) ⁻¹'
          {q : Metric.sphere (0 : LabelSpace d) 1 × Metric.sphere (0 : LabelSpace d) 1 |
            √(2 * (1 - ε)) ≤ ‖(q.1 : LabelSpace d) - (q.2 : LabelSpace d)‖} := by
      ext ω; simp [E_sep]
    rw [hE_eq]
    refine NullMeasurableSet.iInter fun u ↦ NullMeasurableSet.iInter fun v ↦
      NullMeasurableSet.iInter fun _ ↦ ?_
    have hclosed : IsClosed
        {q : Metric.sphere (0 : LabelSpace d) 1 × Metric.sphere (0 : LabelSpace d) 1 |
          √(2 * (1 - ε)) ≤ ‖(q.1 : LabelSpace d) - (q.2 : LabelSpace d)‖} :=
      isClosed_le continuous_const
        ((continuous_subtype_val.comp continuous_fst).sub
          (continuous_subtype_val.comp continuous_snd)).norm
    exact ((hxi1_law u.1 u.2).aemeasurable.prodMk (hxi1_law v.1 v.2).aemeasurable).nullMeasurable
      hclosed.measurableSet
  let S : Set Ω := {ω | ∀ i : Fin M, hatXNext i ω ∈ unitCube n}
  let E : Set Ω := E_sep ∩ S
  have hSc_null : P Sᶜ = 0 := ae_iff.mp hHatNext_cube
  have hDiff_null : P (E_sep \ S) = 0 :=
    measure_mono_null (Set.sdiff_subset_compl E_sep S) hSc_null
  have hE_eq_diff : E = E_sep \ (E_sep \ S) := by
    ext ω; simp [E]
  have hE_null : NullMeasurableSet E P := by
    rw [hE_eq_diff]
    exact hE_sep_null.diff (NullMeasurableSet.of_null hDiff_null)
  have hE_prob : 1 - δ₀ ≤ P.real E := by
    have hDiff_real : P.real (E_sep \ S) = 0 := by simp [measureReal_def, hDiff_null]
    rw [hE_eq_diff, measureReal_sdiff_null hDiff_real]
    exact hE_sep_prob
  have hcδ_pos : 0 < lipschitzSlackConst (1 / 32) δ₀ :=
    lipschitzSlackConst_pos (by norm_num) hδ₀0 hδ₀1
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hr_pos : 0 < √2 / (1 + lipschitzSlackConst (1 / 32) δ₀ *
      √(Real.log (((1 + 1) * M : ℕ) : ℝ) / (d : ℝ))) := by
    have : 0 ≤ lipschitzSlackConst (1 / 32) δ₀ *
        √(Real.log (((1 + 1) * M : ℕ) : ℝ) / (d : ℝ)) := by positivity
    positivity
  have hr_le : √2 / (1 + lipschitzSlackConst (1 / 32) δ₀ *
      √(Real.log (((1 + 1) * M : ℕ) : ℝ) / (d : ℝ))) ≤ √(2 * (1 - ε)) :=
    sqrt_two_div_one_add_le_sqrt_two_mul_one_sub hM le_rfl hδ₀0 hδ₀1 (by norm_num) hd
  have hε_half : ε ≤ 1 / 2 :=
    (sphereSeparationThreshold_le_one_half hM le_rfl hδ₀0 hδ₀1 (by norm_num) hd).2
  have hone_le : (1 : ℝ) ≤ √(2 * (1 - ε)) := Real.le_sqrt_of_sq_le (by linarith)
  refine measureReal_of_tail_subset hE_null hE_prob h1 h2 h3 h4 fun ω hω h1n h2n h3n h4n ↦ ?_
  rcases hω with ⟨hω_sep, hω_cube⟩
  let xCurr1 : Fin M → Fin 1 → StateSpace n := fun i _ ↦ hatXCurr i ω
  let xNext1 : Fin M → Fin 1 → StateSpace n := fun i _ ↦ hatXNext i ω
  let xi1_ω : Fin M → Fin 1 → LabelSpace d := fun i _ ↦ (hatXi i ω : LabelSpace d)
  have hDistinct : Pairwise fun u v : Fin M × Fin 1 ↦
      mkLifted (xCurr1 u.1 u.2) (xi1_ω u.1 u.2) ≠ mkLifted (xCurr1 v.1 v.2) (xi1_ω v.1 v.2) := by
    intro u v huv heq
    have hxi_eq : xi1_ω u.1 u.2 = xi1_ω v.1 v.2 := by simpa using congrArg sndLifted heq
    have hnorm := hone_le.trans (hω_sep u v huv)
    rw [show (xi1 u.1 u.2 ω : LabelSpace d) = xi1_ω u.1 u.2 from rfl,
      show (xi1 v.1 v.2 ω : LabelSpace d) = xi1_ω v.1 v.2 from rfl, hxi_eq, sub_self, norm_zero]
      at hnorm
    linarith
  have hLipConst : discreteLipschitzConst xCurr1 xNext1 xi1_ω ≤ B := by
    have hsub_ge : ∀ u v : Fin M × Fin 1, u ≠ v →
        √(2 * (1 - ε)) ≤ ‖xi1_ω u.1 u.2 - xi1_ω v.1 v.2‖ := fun u v huv ↦ hω_sep u v huv
    have hbase := discreteLipschitzConst_le_of_forall_norm_sub_ge xCurr1 (xi := xi1_ω)
      (r := √(2 * (1 - ε))) (fun i _ ↦ hω_cube i) (lt_of_lt_of_le hr_pos hr_le) hsub_ge
    calc discreteLipschitzConst xCurr1 xNext1 xi1_ω
        ≤ √(n : ℝ) / √(2 * (1 - ε)) := hbase
      _ ≤ √(n : ℝ) / (√2 / (1 + lipschitzSlackConst (1 / 32) δ₀ *
            √(Real.log (((1 + 1) * M : ℕ) : ℝ) / (d : ℝ)))) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hr_pos hr_le
      _ = B := by dsimp [B]; rw [div_div_eq_mul_div, mul_div_right_comm]
  obtain ⟨F, hF_ds, hF_range, hF_lip_min⟩ := exists_kirszbraun_interpolant_unitCube
    (NeZero.pos M) Nat.one_pos hDistinct (fun i _ ↦ hω_cube i)
  have hF_step : InterpolatesStep F (fun i ↦ hatXCurr i ω) (fun i ↦ hatXNext i ω)
      (fun i ↦ (hatXi i ω : LabelSpace d)) :=
    interpolatesStep_iff.mpr fun i ↦ (interpolatesDataset_iff.mp hF_ds) i 0
  have hF_lip_B : LipschitzWith (Real.toNNReal B) F :=
    hF_lip_min.weaken (by
      change discreteLipschitzConst xCurr1 xNext1 xi1_ω ≤ (Real.toNNReal B : ℝ)
      rwa [Real.coe_toNNReal B hB_nn])
  have hbd := wasserstein2Sq_generated_le_of_emp_bounds hη hρ₂ hF_lip_B hF_step
    (not_lt.mp h1n) (not_lt.mp h2n) (not_lt.mp h3n) (not_lt.mp h4n)
  rw [Real.coe_toNNReal B hB_nn] at hbd
  exact ⟨F, hF_step, hF_range, hF_lip_B, hbd⟩

end Papers.arxiv_2605_29194
