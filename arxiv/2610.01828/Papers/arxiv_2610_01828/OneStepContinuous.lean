module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, V. Arvind
   Rameshwar, "The Asymptotics of Language Model Alignment with Memory", arXiv:2610.01828 (v1),
   https://arxiv.org/abs/2610.01828v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01828.ProblemSetup
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Cdf

/-!
# Continuous One-Step ($m = 1$) KL-Constrained RL and Best-of-$n$ Alignment

Formalizes Section 2.4 (`Example 2.1`, `Theorem 2.6`) and Section 6 (`Lemma 6.1`, `Corollary 6.2`,
`Lemma 6.3`, `Remark 6.1`, Appendices J–L) of Haricharan Balasundaram and V. Arvind Rameshwar,
*"The Asymptotics of Language Model Alignment with Memory"* (`arXiv:2610.01828v1`), under
standard Lean axioms:

* **Continuous tilted & Best-of-$n$ measures**: `contTiltedNorm`, `contTiltedMeasure`,
  `isProbabilityMeasure_contTiltedMeasure`, `contBestOfNMeasure`, `measurable_bestOfNSample`,
  `isProbabilityMeasure_contBestOfNMeasure`.
* **Conditional invariance & reward KL identity** (`Lemma 6.1`, `Corollary 6.2`):
  `map_contTiltedMeasure_eq_withDensity`, `condDistrib_contTiltedMeasure_ae_eq`,
  `condDistrib_contTiltedMeasure_apply_ae_eq`, `setLIntegral_condDistrib_contTiltedMeasure`,
  `setIntegral_condDistrib_contTiltedMeasure`, `klDiv_map_contTiltedMeasure_eq`.
* **Continuous Best-of-$n$ Radon–Nikodym derivative** (`Lemma 6.3`):
  `rewardCDF`, `rewardCDF_eq_cdf_map`, `contBestOfNMeasure_eq_withDensity`.
* **KL separation characterization & Uniform-Log example** (`Theorem 2.6`, `Remark 6.1`,
  `Example 2.1`): `contBestOfNMeasure_eq_contTiltedMeasure_iff`,
  `toReal_klDiv_contTiltedMeasure_of_eq_contBestOfNMeasure`, `example2_1_contTiltedNorm`,
  `example2_1_contTiltedMeasure`, `example2_1_contBestOfNMeasure_eq`,
  `example2_1_klDiv_bestOfN_eq_zero`, `example2_1_toReal_klDiv_prior`.

## Source correspondence

* `main_content.tex` (Section 2.4, lines 155–210; Section 6,
  lines 422–460) and `appendices_content.tex` (Appendices J–L,
  lines 297–395).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory InformationTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_01828

/-! ### 1. Continuous tilted distribution and Best-of-$n$ measure -/

section ContinuousDefinitions

variable {Y : Type*} [MeasurableSpace Y]

/-- Normalization constant `A_β = ∫ y, exp (β * r y) ∂Q` (Eq. `eqn:rn_tilted`). -/
@[expose] noncomputable def contTiltedNorm (Q : Measure Y) (r : Y → ℝ) (β : ℝ) : ℝ :=
  ∫ y, Real.exp (β * r y) ∂Q

/-- Definitional expansion of `contTiltedNorm`. -/
theorem contTiltedNorm_def (Q : Measure Y) (r : Y → ℝ) (β : ℝ) :
    contTiltedNorm Q r β = ∫ y, Real.exp (β * r y) ∂Q := rfl

/-- Positivity of `contTiltedNorm Q r β` when `exp (β * r ·)` is `Q`-integrable. -/
theorem contTiltedNorm_pos {Q : Measure Y} [IsProbabilityMeasure Q] {r : Y → ℝ} {β : ℝ}
    (hint : Integrable (fun y ↦ Real.exp (β * r y)) Q) : 0 < contTiltedNorm Q r β :=
  integral_exp_pos hint

/-- Continuous exponentially tilted measure `q_β` with density `exp (β * r y) / A_β` with respect
to `Q` (Eq. `eqn:rn_tilted`). -/
@[expose] noncomputable def contTiltedMeasure (Q : Measure Y) (r : Y → ℝ) (β : ℝ) : Measure Y :=
  Q.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (β * r y) / contTiltedNorm Q r β))

/-- Definitional expansion of `contTiltedMeasure`. -/
theorem contTiltedMeasure_def (Q : Measure Y) (r : Y → ℝ) (β : ℝ) :
    contTiltedMeasure Q r β =
      Q.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (β * r y) / contTiltedNorm Q r β)) := rfl

@[simp]
theorem contTiltedMeasure_apply (Q : Measure Y) (r : Y → ℝ) (β : ℝ) {s : Set Y}
    (hs : MeasurableSet s) :
    contTiltedMeasure Q r β s =
      ∫⁻ y in s, ENNReal.ofReal (Real.exp (β * r y) / contTiltedNorm Q r β) ∂Q := by
  rw [contTiltedMeasure_def, withDensity_apply _ hs]

/-- Under integrability of `exp (β * r ·)` and `0 < contTiltedNorm Q r β`, `contTiltedMeasure Q r β`
is a probability measure. -/
theorem isProbabilityMeasure_contTiltedMeasure {Q : Measure Y}
    {r : Y → ℝ} {β : ℝ} (hint : Integrable (fun y ↦ Real.exp (β * r y)) Q)
    (hA : 0 < contTiltedNorm Q r β) :
    IsProbabilityMeasure (contTiltedMeasure Q r β) := by
  refine ⟨?_⟩
  rw [contTiltedMeasure_apply Q r β MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
      (ae_of_all _ fun y ↦ div_nonneg (Real.exp_pos _).le hA.le),
    integral_div, ← contTiltedNorm_def, div_self hA.ne', ENNReal.ofReal_one]

/-- Continuous Best-of-`(n + 1)` distribution `q^{best}_{n+1}` obtained by pushing forward the
`(n + 1)`-fold product measure `Measure.pi (fun _ : Fin (n + 1) ↦ Q)` along `bestOfNSample r`. -/
@[expose] noncomputable def contBestOfNMeasure (Q : Measure Y) (r : Y → ℝ) (n : ℕ) : Measure Y :=
  (Measure.pi (fun _ : Fin (n + 1) ↦ Q)).map (bestOfNSample r)

/-- Definitional expansion of `contBestOfNMeasure`. -/
theorem contBestOfNMeasure_def (Q : Measure Y) (r : Y → ℝ) (n : ℕ) :
    contBestOfNMeasure Q r n = (Measure.pi (fun _ : Fin (n + 1) ↦ Q)).map (bestOfNSample r) := rfl

/-- Measurability of `bestOfNSample r` on `Fin (n + 1) → Y` when `r : Y → ℝ` is measurable. -/
theorem measurable_bestOfNSample {r : Y → ℝ} (hr : Measurable r) (n : ℕ) :
    Measurable (bestOfNSample r (n := n)) := by
  classical
  have hidx : ∀ i : Fin (n + 1), MeasurableSet {ω : Fin (n + 1) → Y | bestOfNIndex r ω = i} := by
    intro i
    have heq : {ω : Fin (n + 1) → Y | bestOfNIndex r ω = i} =
        (⋂ k : Fin (n + 1), {ω | r (ω k) ≤ r (ω i)}) ∩
          ⋂ j : Fin (n + 1), ⋂ (_ : j < i), {ω | r (ω j) < r (ω i)} := by
      ext ω; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
      refine ⟨?_, ?_⟩
      · rintro rfl; exact ⟨fun k ↦ le_bestOfNIndex r ω k, fun j hj ↦ lt_of_lt_bestOfNIndex r ω hj⟩
      · rintro ⟨hle, hlt⟩; refine le_antisymm ?_ ?_
        · by_contra hnot
          push Not at hnot
          exact not_le_of_gt (lt_of_lt_bestOfNIndex r ω hnot) (hle _)
        · by_contra hnot; push Not at hnot; exact not_le_of_gt (hlt _ hnot) (le_bestOfNIndex r ω i)
    rw [heq]
    exact (MeasurableSet.iInter fun k ↦ measurableSet_le (hr.comp (measurable_pi_apply k))
        (hr.comp (measurable_pi_apply i))).inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt (hr.comp (measurable_pi_apply j)) (hr.comp (measurable_pi_apply i)))
  have hfold : ∀ s : Finset (Fin (n + 1)),
      Measurable fun ω : Fin (n + 1) → Y ↦
        if bestOfNIndex r ω ∈ s then ω (bestOfNIndex r ω) else ω 0 := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using measurable_pi_apply (0 : Fin (n + 1))
    | @insert i s _ ih =>
      have heq : (fun ω : Fin (n + 1) → Y ↦
          if bestOfNIndex r ω ∈ insert i s then ω (bestOfNIndex r ω) else ω 0) =
          (fun ω : Fin (n + 1) → Y ↦ if bestOfNIndex r ω = i then ω i else
            if bestOfNIndex r ω ∈ s then ω (bestOfNIndex r ω) else ω 0) := by
        ext ω; simp only [Finset.mem_insert]; by_cases hω : bestOfNIndex r ω = i <;> simp [hω]
      rw [heq]; exact (measurable_pi_apply i).piecewise (hidx i) ih
  rw [show (bestOfNSample r (n := n)) = fun ω : Fin (n + 1) → Y ↦
      if bestOfNIndex r ω ∈ (Finset.univ : Finset (Fin (n + 1))) then
        ω (bestOfNIndex r ω) else ω 0 by ext ω; simp [bestOfNSample_def]]
  exact hfold Finset.univ

/-- `contBestOfNMeasure Q r n` is a probability measure whenever `Q` is a probability measure and
`r` is measurable. -/
theorem isProbabilityMeasure_contBestOfNMeasure {Q : Measure Y} [IsProbabilityMeasure Q]
    {r : Y → ℝ} (hr : Measurable r) (n : ℕ) :
    IsProbabilityMeasure (contBestOfNMeasure Q r n) :=
  ⟨by rw [contBestOfNMeasure_def, Measure.map_apply (measurable_bestOfNSample hr n)
        MeasurableSet.univ, preimage_univ, measure_univ]⟩

end ContinuousDefinitions

/-! ### 2. Lemma 6.1 and Corollary 6.2: Conditional invariance and reward KL identity -/

section ConditionalInvarianceAndKL

variable {Y : Type*} [MeasurableSpace Y]

private lemma isFiniteMeasure_contTiltedMeasure {Q : Measure Y}
    {r : Y → ℝ} {β : ℝ} (hint : Integrable (fun y ↦ Real.exp (β * r y)) Q)
    (hA : 0 < contTiltedNorm Q r β) :
    IsFiniteMeasure (contTiltedMeasure Q r β) :=
  ⟨by rw [(isProbabilityMeasure_contTiltedMeasure hint hA).measure_univ]; exact ENNReal.one_lt_top⟩

/-- Pushforward of `contTiltedMeasure Q r β` along `r` equals `(Q.map r).withDensity g` with
density `g(l) = exp (β * l) / A_β` (Appendix J, Eq. (319)). -/
theorem map_contTiltedMeasure_eq_withDensity (Q : Measure Y) {r : Y → ℝ} (hr : Measurable r)
    (β : ℝ) :
    (contTiltedMeasure Q r β).map r =
      (Q.map r).withDensity
        (fun l ↦ ENNReal.ofReal (Real.exp (β * l) / contTiltedNorm Q r β)) := by
  ext C hC
  rw [Measure.map_apply hr hC, contTiltedMeasure_apply Q r β (hr hC),
    withDensity_apply _ hC, ← lintegral_indicator (hr hC), ← lintegral_indicator hC,
    lintegral_map (Measurable.indicator (by fun_prop) hC) hr]
  rfl

/-- Regular conditional distribution of `Y` given `L = r(Y)` is invariant under exponential tilting
(`Lemma 6.1`, kernel form). -/
theorem condDistrib_contTiltedMeasure_ae_eq {Q : Measure Y} [IsProbabilityMeasure Q]
    [StandardBorelSpace Y] [Nonempty Y] {r : Y → ℝ} (hr : Measurable r) (β : ℝ)
    [IsFiniteMeasure (contTiltedMeasure Q r β)] :
    condDistrib id r (contTiltedMeasure Q r β) =ᵐ[(contTiltedMeasure Q r β).map r]
      condDistrib id r Q := by
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hr measurable_id ?_
  ext S hS
  let g : ℝ → ℝ≥0∞ := fun l ↦ ENNReal.ofReal (Real.exp (β * l) / contTiltedNorm Q r β)
  have hg : Measurable g := by fun_prop
  have hpair : Measurable fun y : Y ↦ (r y, id y) := hr.prodMk measurable_id
  rw [Measure.map_apply hpair hS, contTiltedMeasure_apply Q r β (hpair hS),
    ← lintegral_indicator (hpair hS), map_contTiltedMeasure_eq_withDensity Q hr β,
    Measure.compProd_apply hS,
    lintegral_withDensity_eq_lintegral_mul (Q.map r) hg
      ((condDistrib id r Q).measurable_kernel_prodMk_left hS)]
  have hinner : ∀ l : ℝ,
      g l * (condDistrib id r Q l) (Prod.mk l ⁻¹' S) =
        ∫⁻ y, (S.indicator (fun p : ℝ × Y ↦ g p.1)) (l, y) ∂(condDistrib id r Q l) := by
    intro l; rw [← lintegral_indicator_const (measurable_prodMk_left hS) (g l)]
    refine lintegral_congr fun y ↦ ?_
    by_cases hp : (l, y) ∈ S
    · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hp), Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem (Set.mem_preimage.not.mpr hp), Set.indicator_of_notMem hp]
  have hlint :
      (∫⁻ l : ℝ, g l * (condDistrib id r Q l) (Prod.mk l ⁻¹' S) ∂(Q.map r)) =
        ∫⁻ l : ℝ, ∫⁻ y, (S.indicator (g ∘ Prod.fst)) (l, y) ∂(condDistrib id r Q l)
          ∂(Q.map r) :=
    lintegral_congr fun l ↦ hinner l
  simp only [Pi.mul_apply]
  rw [hlint, ← Measure.lintegral_compProd ((hg.comp measurable_fst).indicator hS),
    compProd_map_condDistrib hr.aemeasurable measurable_id.aemeasurable,
    lintegral_map ((hg.comp measurable_fst).indicator hS) hpair]
  rfl

/-- **Lemma 6.1 (`lem:borel_change`)**: on a standard Borel space `Y`, for every measurable
`B : Set Y`, `(condDistrib id r (contTiltedMeasure Q r β)) l B = (condDistrib id r Q) l B` for
`(contTiltedMeasure Q r β).map r`-almost every `l : ℝ`. -/
theorem condDistrib_contTiltedMeasure_apply_ae_eq {Q : Measure Y} [IsProbabilityMeasure Q]
    [StandardBorelSpace Y] [Nonempty Y] {r : Y → ℝ} (hr : Measurable r) (β : ℝ)
    [IsFiniteMeasure (contTiltedMeasure Q r β)] (B : Set Y) :
    ∀ᵐ l ∂(contTiltedMeasure Q r β).map r,
      condDistrib id r (contTiltedMeasure Q r β) l B = condDistrib id r Q l B := by
  filter_upwards [condDistrib_contTiltedMeasure_ae_eq hr β] with l hl; rw [hl]

/-- Disintegration identity for `contTiltedMeasure Q r β` along `r` (`Lemma 6.1`). -/
theorem setLIntegral_condDistrib_contTiltedMeasure {Q : Measure Y}
    [StandardBorelSpace Y] [Nonempty Y] {r : Y → ℝ} (hr : Measurable r) (β : ℝ)
    [IsFiniteMeasure (contTiltedMeasure Q r β)] {B : Set Y} (hB : MeasurableSet B)
    {C : Set ℝ} (hC : MeasurableSet C) :
    ∫⁻ l in C, condDistrib id r (contTiltedMeasure Q r β) l B ∂((contTiltedMeasure Q r β).map r) =
      (contTiltedMeasure Q r β) (B ∩ r ⁻¹' C) := by
  have hprod := congr_arg (fun μ : Measure (ℝ × Y) ↦ μ (C ×ˢ B))
    (compProd_map_condDistrib (μ := contTiltedMeasure Q r β)
      hr.aemeasurable measurable_id.aemeasurable)
  rw [Measure.compProd_apply_prod hC hB,
    Measure.map_apply (hr.prodMk measurable_id) (hC.prod hB)] at hprod
  rwa [show (fun a : Y ↦ (r a, id a)) ⁻¹' (C ×ˢ B) = B ∩ r ⁻¹' C by ext y; simp [and_comm]] at hprod

/-- Real-valued disintegration identity for `contTiltedMeasure Q r β` along `r` (`Lemma 6.1`). -/
theorem setIntegral_condDistrib_contTiltedMeasure {Q : Measure Y}
    [StandardBorelSpace Y] [Nonempty Y] {r : Y → ℝ} (hr : Measurable r) (β : ℝ)
    [IsFiniteMeasure (contTiltedMeasure Q r β)] {B : Set Y} (hB : MeasurableSet B)
    {C : Set ℝ} (hC : MeasurableSet C) :
    ∫ l in C, (condDistrib id r (contTiltedMeasure Q r β) l).real B
      ∂((contTiltedMeasure Q r β).map r) =
      (contTiltedMeasure Q r β).real (B ∩ r ⁻¹' C) := by
  simp_rw [measureReal_def]
  rw [integral_toReal (Kernel.measurable_coe _ hB).aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _),
    setLIntegral_condDistrib_contTiltedMeasure hr β hB hC]

private lemma klDiv_map_of_isFinite {Q : Measure Y} [IsProbabilityMeasure Q]
    [StandardBorelSpace Y] [Nonempty Y] {r : Y → ℝ} (hr : Measurable r) (β : ℝ)
    [IsFiniteMeasure (contTiltedMeasure Q r β)] :
    klDiv ((contTiltedMeasure Q r β).map r) (Q.map r) = klDiv (contTiltedMeasure Q r β) Q := by
  let Q' := contTiltedMeasure Q r β
  let φ : Y → ℝ × Y := fun y ↦ (r y, id y)
  have hφ : Measurable φ := hr.prodMk measurable_id
  have hpair_kl : klDiv (Q'.map φ) (Q.map φ) = klDiv Q' Q := by
    refine le_antisymm (klDiv_map_le Q' Q hφ) ?_
    have h1 : (Q'.map φ).map Prod.snd = Q' := by
      rw [Measure.map_map measurable_snd hφ]; exact Measure.map_id
    have h2 : (Q.map φ).map Prod.snd = Q := by
      rw [Measure.map_map measurable_snd hφ]; exact Measure.map_id
    calc klDiv Q' Q = klDiv ((Q'.map φ).map Prod.snd) ((Q.map φ).map Prod.snd) := by rw [h1, h2]
      _ ≤ klDiv (Q'.map φ) (Q.map φ) := klDiv_map_le _ _ measurable_snd
  change klDiv (Q'.map r) (Q.map r) = klDiv Q' Q
  rw [← hpair_kl,
    ← compProd_map_condDistrib (μ := Q') hr.aemeasurable measurable_id.aemeasurable,
    ← compProd_map_condDistrib (μ := Q) hr.aemeasurable measurable_id.aemeasurable,
    Measure.compProd_congr (condDistrib_contTiltedMeasure_ae_eq hr β), klDiv_compProd_left]

/-- **Corollary 6.2 (`corollary:KL_divergence`)**: the KL divergence between the induced reward
laws `p_L'` and `p_L` equals the KL divergence between `q_β` and `Q`:
`klDiv ((contTiltedMeasure Q r β).map r) (Q.map r) = klDiv (contTiltedMeasure Q r β) Q`. -/
theorem klDiv_map_contTiltedMeasure_eq {Q : Measure Y} [IsProbabilityMeasure Q]
    [StandardBorelSpace Y] [Nonempty Y] {r : Y → ℝ} (hr : Measurable r) {β : ℝ}
    (hint : Integrable (fun y ↦ Real.exp (β * r y)) Q) (hA : 0 < contTiltedNorm Q r β) :
    klDiv ((contTiltedMeasure Q r β).map r) (Q.map r) = klDiv (contTiltedMeasure Q r β) Q :=
  @klDiv_map_of_isFinite Y _ Q _ _ _ r hr β (isFiniteMeasure_contTiltedMeasure hint hA)

end ConditionalInvarianceAndKL

/-! ### 3. Lemma 6.3: Radon–Nikodym derivative of continuous Best-of-$n$ -/

section ContinuousBestOfNRNDeriv

variable {Y : Type*} [MeasurableSpace Y]

/-- Cumulative distribution function `P_L(l) = Q {y | r y ≤ l}` of `L = r(Y)` under `Q`
(Eq. `eqn:F_definition`). -/
@[expose] noncomputable def rewardCDF (Q : Measure Y) (r : Y → ℝ) (l : ℝ) : ℝ :=
  (Q {y | r y ≤ l}).toReal

/-- Definitional expansion of `rewardCDF`. -/
theorem rewardCDF_def (Q : Measure Y) (r : Y → ℝ) (l : ℝ) :
    rewardCDF Q r l = (Q {y | r y ≤ l}).toReal := rfl

/-- Identification of `rewardCDF Q r l` with `ProbabilityTheory.cdf (Q.map r) l`. -/
theorem rewardCDF_eq_cdf_map {Q : Measure Y} [IsProbabilityMeasure Q] {r : Y → ℝ}
    (hr : Measurable r) (l : ℝ) :
    rewardCDF Q r l = cdf (Q.map r) l := by
  rw [rewardCDF_def, cdf_eq_real, measureReal_def, Measure.map_apply hr measurableSet_Iic]; rfl

private theorem ae_pairwise_ne_of_nullSingletonClass {Q : Measure Y} [IsProbabilityMeasure Q]
    {r : Y → ℝ} (hr : Measurable r) [NullSingletonClass (Q.map r)] (n : ℕ) :
    ∀ᵐ ω ∂Measure.pi (fun _ : Fin (n + 1) ↦ Q),
      ∀ i j : Fin (n + 1), i ≠ j → r (ω i) ≠ r (ω j) := by
  have hij : ∀ i j : Fin (n + 1), i ≠ j →
      ∀ᵐ ω ∂Measure.pi (fun _ : Fin (n + 1) ↦ Q), r (ω i) ≠ r (ω j) := by
    intro i j hne; rw [ae_iff]; simp only [ne_eq, Classical.not_not]
    let π := Measure.pi (fun _ : Fin (n + 1) ↦ Q)
    have hdiag : MeasurableSet {p : Y × Y | r p.1 = r p.2} :=
      measurableSet_eq_fun (hr.comp measurable_fst) (hr.comp measurable_snd)
    have hmp : MeasurePreserving (fun ω : Fin (n + 1) → Y ↦ (ω i, ω j)) π (Q.prod Q) := by
      have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ Q) i
      obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hne.symm
      have h2 : MeasurePreserving (fun p : Y × (Fin n → Y) ↦ (p.1, p.2 j'))
          (Q.prod (Measure.pi (fun _ : Fin n ↦ Q))) (Q.prod Q) :=
        (MeasurePreserving.id Q).prod (measurePreserving_eval (fun _ : Fin n ↦ Q) j')
      have hcomp : (fun p : Y × (Fin n → Y) ↦ (p.1, p.2 j')) ∘
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Y) i) =
          fun ω : Fin (n + 1) → Y ↦ (ω i, ω j) := by
        ext ω; · rfl
        · change Fin.removeNth i ω j' = ω j; rw [Fin.removeNth_apply, hj']
      simpa only [hcomp] using h2.comp h1
    rw [show {ω : Fin (n + 1) → Y | r (ω i) = r (ω j)} =
          (fun ω : Fin (n + 1) → Y ↦ (ω i, ω j)) ⁻¹' {p : Y × Y | r p.1 = r p.2} from rfl,
      hmp.measure_preimage hdiag.nullMeasurableSet, Measure.prod_apply hdiag]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y₁ ↦ ?_)
    dsimp only
    have hsec : Prod.mk y₁ ⁻¹' {p : Y × Y | r p.1 = r p.2} = r ⁻¹' {r y₁} := by
      ext y₂; simp [eq_comm]
    rw [hsec, ← Measure.map_apply hr (measurableSet_singleton (r y₁)), measure_singleton]; rfl
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
  by_cases h : i = j
  · exact ae_of_all _ fun _ hne ↦ absurd h hne
  · exact (hij i j h).mono fun _ hω _ ↦ hω

/-- **Lemma 6.3 (`lem:rn_best_of_n`)**: when `Q` is a probability measure, `r` is measurable, and
the reward law `Q.map r` is atomless (`NullSingletonClass (Q.map r)`), `contBestOfNMeasure Q r n`
has Radon–Nikodym derivative `(n + 1) * P_L(r y) ^ n` with respect to `Q`. -/
theorem contBestOfNMeasure_eq_withDensity {Q : Measure Y} [IsProbabilityMeasure Q]
    {r : Y → ℝ} (hr : Measurable r) [NullSingletonClass (Q.map r)] (n : ℕ) :
    contBestOfNMeasure Q r n =
      Q.withDensity (fun y ↦ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (rewardCDF Q r (r y)) ^ n)) := by
  ext B hB
  let π := Measure.pi (fun _ : Fin (n + 1) ↦ Q)
  rw [contBestOfNMeasure_def, Measure.map_apply (measurable_bestOfNSample hr n) hB,
    withDensity_apply _ hB]
  let E : Fin (n + 1) → Set (Fin (n + 1) → Y) := fun i ↦
    (fun ω ↦ ω i) ⁻¹' B ∩ ⋂ j : Fin (n + 1), ⋂ (_ : j ≠ i), {ω | r (ω j) < r (ω i)}
  have hE_meas : ∀ i : Fin (n + 1), MeasurableSet (E i) := fun i ↦
    (measurable_pi_apply i hB).inter (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (hr.comp (measurable_pi_apply j)) (hr.comp (measurable_pi_apply i)))
  have hE_disj : Pairwise fun i₁ i₂ ↦ Disjoint (E i₁) (E i₂) := by
    intro i₁ i₂ hne; rw [Set.disjoint_left]; intro ω h1 h2
    have hlt1 : r (ω i₂) < r (ω i₁) := by
      have := h1.2; simp only [mem_iInter, mem_ofPred_eq] at this; exact this i₂ hne.symm
    have hlt2 : r (ω i₁) < r (ω i₂) := by
      have := h2.2; simp only [mem_iInter, mem_ofPred_eq] at this; exact this i₁ hne
    exact lt_asymm hlt1 hlt2
  have hae_set : (bestOfNSample r (n := n) ⁻¹' B : Set (Fin (n + 1) → Y)) =ᵐ[π]
      ⋃ i : Fin (n + 1), E i := by
    filter_upwards [ae_pairwise_ne_of_nullSingletonClass hr n] with ω hdist
    simp only [Set.mem_preimage, bestOfNSample_def, mem_iUnion, E, mem_inter_iff, mem_iInter,
      mem_ofPred_eq]
    refine ⟨fun hm ↦ ⟨bestOfNIndex r ω, hm, fun j hj ↦ ?_⟩, ?_⟩
    · exact ((bestOfNIndex_eq_iff_of_pairwise_ne r ω hdist (bestOfNIndex r ω)).mp rfl) j hj
    · rintro ⟨i, hiB, hstrict⟩
      rwa [(bestOfNIndex_eq_iff_of_pairwise_ne r ω hdist i).mpr hstrict]
  rw [measure_congr hae_set, measure_iUnion hE_disj hE_meas]
  have hterm : ∀ i : Fin (n + 1),
      π (E i) = ∫⁻ y in B, ENNReal.ofReal ((rewardCDF Q r (r y)) ^ n) ∂Q := by
    intro i
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Y) i
    let F_i : Set (Y × (Fin n → Y)) := Prod.fst ⁻¹' B ∩ ⋂ k : Fin n, {p | r (p.2 k) < r p.1}
    have hF_meas : MeasurableSet F_i :=
      (measurable_fst hB).inter (MeasurableSet.iInter fun k ↦
        measurableSet_lt (hr.comp ((measurable_pi_apply k).comp measurable_snd))
          (hr.comp measurable_fst))
    have hpre_e : e ⁻¹' F_i = E i := by
      ext ω; simp only [Set.mem_preimage, F_i, E, mem_inter_iff, mem_iInter, mem_ofPred_eq]
      refine and_congr_right fun _ ↦
        ⟨fun h j hj ↦ ?_, fun h k ↦ h (i.succAbove k) (Fin.succAbove_ne i k)⟩
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; exact h k
    rw [← hpre_e,
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ Q) i).measure_preimage
        hF_meas.nullMeasurableSet,
      Measure.prod_apply hF_meas]
    have hsec : ∀ y : Y,
        (Measure.pi (fun _ : Fin n ↦ Q)) (Prod.mk y ⁻¹' F_i) =
          B.indicator (fun y ↦ ENNReal.ofReal ((rewardCDF Q r (r y)) ^ n)) y := by
      intro y; by_cases hy : y ∈ B
      · have hpi_set : Prod.mk y ⁻¹' F_i =
            Set.pi Set.univ (fun _ : Fin n ↦ {z : Y | r z < r y}) := by ext η; simp [F_i, hy]
        have hlt_eq_le : Q {z : Y | r z < r y} = Q {z : Y | r z ≤ r y} := by
          have hunion : {z : Y | r z < r y} ∪ r ⁻¹' {r y} = {z : Y | r z ≤ r y} := by
            ext z; simp [le_iff_lt_or_eq]
          have hdisj : Disjoint {z : Y | r z < r y} (r ⁻¹' {r y}) := by
            rw [Set.disjoint_left]; intro z h1 h2; exact ne_of_lt h1 h2
          rw [← hunion, measure_union hdisj (hr (measurableSet_singleton (r y))),
            ← Measure.map_apply hr (measurableSet_singleton (r y)), measure_singleton, add_zero]
        have hcdf_eq : Q {z : Y | r z ≤ r y} = ENNReal.ofReal (rewardCDF Q r (r y)) := by
          rw [rewardCDF_def, ENNReal.ofReal_toReal (measure_ne_top Q _)]
        rw [hpi_set, Measure.pi_pi, Finset.prod_const, Finset.card_fin, hlt_eq_le, hcdf_eq,
          ← ENNReal.ofReal_pow (by rw [rewardCDF_def]; exact ENNReal.toReal_nonneg),
          Set.indicator_of_mem hy]
      · have hemp : Prod.mk y ⁻¹' F_i = ∅ := by ext η; simp [F_i, hy]
        rw [hemp, measure_empty, Set.indicator_of_notMem hy]
    simp_rw [hsec]
    rw [lintegral_indicator hB]
  simp only [hterm, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top (n + 1))]
  refine setLIntegral_congr_fun hB fun y _ ↦ ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end ContinuousBestOfNRNDeriv

/-! ### 4. Theorem 2.6: Characterization of zero KL separation in continuous $m = 1$ -/

section ContinuousKLSeparation

variable {Y : Type*} [MeasurableSpace Y]

private lemma tendsto_exp_sub_mul_atBot {c : ℝ} (hc : 0 < c) (b : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.exp (c * (x - b))) atBot (𝓝 0) := by
  have hsub : Tendsto (fun x : ℝ ↦ x - b) atBot atBot := by
    simpa [sub_eq_add_neg] using tendsto_id.atBot_add (tendsto_const_nhds (x := -b))
  exact Real.tendsto_exp_comp_nhds_zero.mpr (hsub.const_mul_atBot hc)

private lemma hasDerivAt_exp_sub_mul (c b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (c * (t - b))) (c * Real.exp (c * (x - b))) x := by
  simpa [mul_comm] using (((hasDerivAt_id x).sub_const b).const_mul c).exp

private lemma integrableOn_Iic_exp_mul {c b : ℝ} (hc : 0 < c) :
    IntegrableOn (fun l : ℝ ↦ c * Real.exp (c * (l - b))) (Set.Iic b) := by
  refine integrableOn_Iic_of_intervalIntegral_norm_tendsto (a := id) 1 b
    (fun i ↦ (by fun_prop : Continuous fun x : ℝ ↦ c * Real.exp (c * (x - b))).integrableOn_Ioc
      (a := id i) (b := b))
    tendsto_id ?_
  have h_eval : ∀ a : ℝ, a ≤ b →
      ∫ x in a..b, ‖c * Real.exp (c * (x - b))‖ = 1 - Real.exp (c * (a - b)) := by
    intro a hab; simp_rw [Real.norm_of_nonneg (mul_nonneg hc.le (Real.exp_pos _).le)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_exp_sub_mul c b x)
      ((by fun_prop : Continuous fun x : ℝ ↦ c * Real.exp (c * (x - b))).intervalIntegrable
        a b)]
    simp
  refine Tendsto.congr' ?_ (by simpa using tendsto_const_nhds.sub (tendsto_exp_sub_mul_atBot hc b))
  filter_upwards [eventually_le_atBot b] with a ha; exact (h_eval a ha).symm

private lemma integral_Iic_exp_mul {c b : ℝ} (hc : 0 < c) :
    ∫ l in Set.Iic b, c * Real.exp (c * (l - b)) = 1 := by
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ ↦ hasDerivAt_exp_sub_mul c b x)
    (integrableOn_Iic_exp_mul hc) (tendsto_exp_sub_mul_atBot hc b)]
  simp

private lemma tendsto_shifted_lin_mul_exp_atBot {c b : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ (x - 1 / c) * Real.exp (c * (x - b))) atBot (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    ((tendsto_id.const_mul_atTop hc).comp Filter.tendsto_neg_atBot_atTop)
  have h0 : Tendsto (fun x : ℝ ↦ -(1 / c) * ((c * -x) ^ 1 * Real.exp (-(c * -x)))) atBot (𝓝 0) := by
    simpa using h1.const_mul (-(1 / c))
  have hid : Tendsto (fun x : ℝ ↦ x * Real.exp (c * x)) atBot (𝓝 0) := by
    refine h0.congr fun x ↦ ?_
    simp only [pow_one]; rw [show -(c * -x) = c * x by ring]; field_simp [hc.ne']
  have hsub : Tendsto (fun x : ℝ ↦ x - b) atBot atBot := by
    simpa [sub_eq_add_neg] using tendsto_id.atBot_add (tendsto_const_nhds (x := -b))
  have hsum : Tendsto (fun x : ℝ ↦
      (x - b) * Real.exp (c * (x - b)) + (b - 1 / c) * Real.exp (c * (x - b))) atBot (𝓝 0) := by
    simpa using (hid.comp hsub).add ((tendsto_exp_sub_mul_atBot hc b).const_mul (b - 1 / c))
  exact hsum.congr fun x ↦ by ring

private lemma hasDerivAt_shifted_lin_mul_exp {c b x : ℝ} (hc : 0 < c) :
    HasDerivAt (fun t : ℝ ↦ (t - 1 / c) * Real.exp (c * (t - b)))
      (x * (c * Real.exp (c * (x - b)))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t - 1 / c) 1 x := (hasDerivAt_id x).sub_const _
  convert h1.mul (hasDerivAt_exp_sub_mul c b x) using 1; field_simp [hc.ne']; ring

private lemma integrableOn_Iic_mul_exp_mul {c b : ℝ} (hc : 0 < c) :
    IntegrableOn (fun l : ℝ ↦ l * (c * Real.exp (c * (l - b)))) (Set.Iic b) := by
  let F : ℝ → ℝ := fun x ↦ (x - 1 / c) * Real.exp (c * (x - b))
  let b₀ : ℝ := min 0 b
  have hint_neg : IntegrableOn (fun l : ℝ ↦ l * (c * Real.exp (c * (l - b)))) (Set.Iic b₀) := by
    refine integrableOn_Iic_of_intervalIntegral_norm_tendsto (a := id) (-F b₀) b₀
      (fun i ↦
        (by fun_prop : Continuous fun x : ℝ ↦ x * (c * Real.exp (c * (x - b)))).integrableOn_Ioc
          (a := id i) (b := b₀))
      tendsto_id ?_
    have h_eval : ∀ a : ℝ, a ≤ b₀ →
        ∫ x in a..b₀, ‖x * (c * Real.exp (c * (x - b)))‖ = F a - F b₀ := by
      intro a hab₀
      have hnorm : EqOn (fun x : ℝ ↦ ‖x * (c * Real.exp (c * (x - b)))‖)
          (fun x : ℝ ↦ -(x * (c * Real.exp (c * (x - b))))) (Set.uIcc a b₀) := by
        intro x hx; rw [Set.uIcc_of_le hab₀] at hx
        exact Real.norm_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (hx.2.trans (min_le_left 0 b))
          (mul_nonneg hc.le (Real.exp_pos _).le))
      rw [intervalIntegral.integral_congr hnorm, intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ ↦ hasDerivAt_shifted_lin_mul_exp hc)
          ((by fun_prop : Continuous fun x : ℝ ↦
            x * (c * Real.exp (c * (x - b)))).intervalIntegrable a b₀)]
      ring
    have hlim : Tendsto (fun a : ℝ ↦ F a - F b₀) atBot (𝓝 (-F b₀)) := by
      convert (tendsto_shifted_lin_mul_exp_atBot (b := b) hc).sub_const (F b₀) using 2; simp [F]
    refine Tendsto.congr' ?_ hlim
    filter_upwards [eventually_le_atBot b₀] with a ha; exact (h_eval a ha).symm
  rw [(Set.Iic_union_Ioc_eq_Iic (min_le_right 0 b)).symm]
  exact hint_neg.union
    ((by fun_prop : Continuous fun x : ℝ ↦ x * (c * Real.exp (c * (x - b)))).integrableOn_Ioc
      (a := b₀) (b := b))

private lemma integral_Iic_mul_exp_mul {c b : ℝ} (hc : 0 < c) :
    ∫ l in Set.Iic b, l * (c * Real.exp (c * (l - b))) = b - 1 / c := by
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun _ _ ↦ hasDerivAt_shifted_lin_mul_exp hc)
    (integrableOn_Iic_mul_exp_mul hc) (tendsto_shifted_lin_mul_exp_atBot hc)]
  simp

private lemma law_eq_shiftedExp_of_cdf_eq {Q : Measure Y} [IsProbabilityMeasure Q]
    {r : Y → ℝ} (hr : Measurable r) {c b : ℝ} (hc : 0 < c)
    (hcdf : ∀ l : ℝ, rewardCDF Q r l = if l ≤ b then Real.exp (c * (l - b)) else 1) :
    Q.map r = (volume.restrict (Set.Iic b)).withDensity
      (fun l ↦ ENNReal.ofReal (c * Real.exp (c * (l - b)))) := by
  let ν : Measure ℝ := (volume.restrict (Set.Iic b)).withDensity
    (fun l ↦ ENNReal.ofReal (c * Real.exp (c * (l - b))))
  have hν_Iic : ∀ l : ℝ, ν (Set.Iic l) =
      ENNReal.ofReal (if l ≤ b then Real.exp (c * (l - b)) else 1) := by
    intro l; rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    split_ifs with hlb
    · have heq : (fun x : ℝ ↦ c * Real.exp (c * (x - b))) =
          fun x : ℝ ↦ Real.exp (c * (l - b)) * (c * Real.exp (c * (x - l))) := by
        ext x; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      have hint_l : IntegrableOn (fun x : ℝ ↦ c * Real.exp (c * (x - b))) (Set.Iic l) := by
        rw [heq]; exact (integrableOn_Iic_exp_mul (b := l) hc).const_mul _
      rw [Set.inter_eq_left.mpr (Set.Iic_subset_Iic.mpr hlb),
        ← ofReal_integral_eq_lintegral_ofReal hint_l
          (ae_of_all _ fun x ↦ mul_nonneg hc.le (Real.exp_pos _).le),
        heq, integral_const_mul, integral_Iic_exp_mul hc, mul_one]
    · rw [Set.inter_eq_right.mpr (Set.Iic_subset_Iic.mpr (le_of_not_ge hlb)),
        ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Iic_exp_mul hc)
          (ae_of_all _ fun x ↦ mul_nonneg hc.le (Real.exp_pos _).le),
        integral_Iic_exp_mul hc, ENNReal.ofReal_one]
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    have huniv : (Set.univ : Set ℝ) = ⋃ k : ℕ, Set.Iic (b + k) := by
      ext x; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Iic, true_iff]
      obtain ⟨k, hk⟩ := exists_nat_ge (x - b); exact ⟨k, by linarith⟩
    have hmono : Monotone fun k : ℕ ↦ Set.Iic (b + (k : ℝ)) :=
      fun _ _ hle ↦ Set.Iic_subset_Iic.mpr (by gcongr)
    rw [huniv, hmono.measure_iUnion]
    have hk : ∀ k : ℕ, ν (Set.Iic (b + k)) = 1 := fun k ↦ by
      rw [hν_Iic, ite_eq_right_iff.mpr fun h ↦ ?_, ENNReal.ofReal_one]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg (α := ℝ) k
      have hzero : b + (k : ℝ) - b = 0 := by linarith
      rw [hzero, mul_zero, Real.exp_zero]
    simp [hk]
  refine Measure.ext_of_Iic (Q.map r) ν fun l ↦ ?_
  have hmap_l : (Q.map r) (Set.Iic l) = ENNReal.ofReal (rewardCDF Q r l) := by
    rw [Measure.map_apply hr measurableSet_Iic, rewardCDF_def,
      ENNReal.ofReal_toReal (measure_ne_top Q _)]; rfl
  rw [hmap_l, hcdf l, hν_Iic l]

private lemma shiftedExp_contTiltedNorm {Q : Measure Y} [IsProbabilityMeasure Q]
    {r : Y → ℝ} (hr : Measurable r) {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 2 ≤ n + 1)
    {b : ℝ} (hcdf : ∀ l : ℝ, rewardCDF Q r l =
      if l ≤ b then Real.exp ((β / (n : ℝ)) * (l - b)) else 1) :
    contTiltedNorm Q r β = Real.exp (β * b) / ((n + 1 : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_succ_iff.mp hn)
  have hN_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  let c : ℝ := β / (n : ℝ)
  have hc : 0 < c := div_pos hβ hn_pos
  have hc_add : c + β = β * ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
    dsimp [c]; push_cast; field_simp [hn_pos.ne']; ring
  have hc_add_pos : 0 < c + β := by positivity
  rw [contTiltedNorm_def,
    ← integral_map hr.aemeasurable
      (by fun_prop : Continuous (fun l : ℝ ↦ Real.exp (β * l))).aestronglyMeasurable,
    law_eq_shiftedExp_of_cdf_eq hr hc hcdf,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hinteg : (fun l : ℝ ↦ (ENNReal.ofReal (c * Real.exp (c * (l - b)))).toReal •
      Real.exp (β * l)) =
      fun l : ℝ ↦ (c / (c + β)) * Real.exp (β * b) * ((c + β) * Real.exp ((c + β) * (l - b))) := by
    ext l; rw [ENNReal.toReal_ofReal (mul_nonneg hc.le (Real.exp_pos _).le), smul_eq_mul]
    have hexp : Real.exp (c * (l - b)) * Real.exp (β * l) =
        Real.exp (β * b) * Real.exp ((c + β) * (l - b)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc c * Real.exp (c * (l - b)) * Real.exp (β * l)
        = c * (Real.exp (c * (l - b)) * Real.exp (β * l)) := by ring
      _ = c * (Real.exp (β * b) * Real.exp ((c + β) * (l - b))) := by rw [hexp]
      _ = (c / (c + β)) * Real.exp (β * b) * ((c + β) * Real.exp ((c + β) * (l - b))) := by
          field_simp [hc_add_pos.ne']
  rw [hinteg, integral_const_mul, integral_Iic_exp_mul hc_add_pos, mul_one]
  dsimp [c]; rw [hc_add]; field_simp [hn_pos.ne', hβ.ne', hN_pos.ne']

/-- **Theorem 2.6 (`thm:continuous_KL_separation`, Eq. `eqn:continuous_exponential_form`)**:
For `N = n + 1 ≥ 2`, an atomless reward law `Q.map r`, and `β > 0`, the continuous Best-of-`N`
distribution equals `contTiltedMeasure Q r β` iff `P_L(l) = exp ((β / (N - 1)) * (l - b))` for
`l ≤ b` and `1` for `l > b`. -/
theorem contBestOfNMeasure_eq_contTiltedMeasure_iff {Q : Measure Y} [IsProbabilityMeasure Q]
    {r : Y → ℝ} (hr : Measurable r) [NullSingletonClass (Q.map r)] {β : ℝ} (hβ : 0 < β)
    (hint : Integrable (fun y ↦ Real.exp (β * r y)) Q) {n : ℕ} (hn : 2 ≤ n + 1) :
    contBestOfNMeasure Q r n = contTiltedMeasure Q r β ↔
      ∃ b : ℝ, ∀ l : ℝ, rewardCDF Q r l =
        if l ≤ b then Real.exp ((β / (((n + 1 : ℕ) : ℝ) - 1)) * (l - b)) else 1 := by
  have hn1 : 1 ≤ n := Nat.succ_le_succ_iff.mp hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hN_sub : (((n + 1 : ℕ) : ℝ) - 1) = (n : ℝ) := by push_cast; ring
  have hA : 0 < contTiltedNorm Q r β := contTiltedNorm_pos hint
  have hN_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  let P_L : Measure ℝ := Q.map r
  have hPL_prob : IsProbabilityMeasure P_L :=
    ⟨by rw [Measure.map_apply hr MeasurableSet.univ]; simp⟩
  have hF_eq : ∀ l : ℝ, rewardCDF Q r l = cdf P_L l := rewardCDF_eq_cdf_map hr
  have hF_cont : Continuous (rewardCDF Q r) := by
    rw [funext hF_eq]; exact Measure.continuous_cdf_of_noAtoms P_L
  constructor
  · intro heq
    rw [contBestOfNMeasure_eq_withDensity hr n, contTiltedMeasure_def] at heq
    have hrn := Measure.rnDeriv_withDensity Q (by fun_prop : Measurable fun y ↦
      ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (rewardCDF Q r (r y)) ^ n))
    have hrn' := Measure.rnDeriv_withDensity Q (by fun_prop : Measurable fun y ↦
      ENNReal.ofReal (Real.exp (β * r y) / contTiltedNorm Q r β))
    rw [heq] at hrn
    have hae_y : ∀ᵐ y ∂Q,
        ((n + 1 : ℕ) : ℝ) * (rewardCDF Q r (r y)) ^ n =
          Real.exp (β * r y) / contTiltedNorm Q r β := by
      filter_upwards [hrn, hrn'] with y hy1 hy2
      have hnn1 : 0 ≤ ((n + 1 : ℕ) : ℝ) * (rewardCDF Q r (r y)) ^ n := by
        rw [hF_eq]; exact mul_nonneg hN_pos.le (pow_nonneg (cdf_nonneg P_L _) _)
      exact (ENNReal.ofReal_eq_ofReal_iff hnn1 (div_nonneg (Real.exp_pos _).le hA.le)).mp
        (hy1.symm.trans hy2)
    have hae_l : ∀ᵐ l ∂P_L,
        ((n + 1 : ℕ) : ℝ) * (rewardCDF Q r l) ^ n = Real.exp (β * l) / contTiltedNorm Q r β :=
      (ae_map_iff hr.aemeasurable (measurableSet_eq_fun (by fun_prop) (by fun_prop))).mpr hae_y
    have hsupp_eq : ∀ l ∈ P_L.support,
        ((n + 1 : ℕ) : ℝ) * (rewardCDF Q r l) ^ n = Real.exp (β * l) / contTiltedNorm Q r β := by
      intro l hl; by_contra hne
      let S : Set ℝ := {x : ℝ | ((n + 1 : ℕ) : ℝ) * (rewardCDF Q r x) ^ n ≠
        Real.exp (β * x) / contTiltedNorm Q r β}
      have hS_open : IsOpen S := isOpen_ne_fun (by fun_prop) (by fun_prop)
      exact absurd (ae_iff.mp hae_l)
        ((Measure.mem_support_iff_forall l).mp hl S (hS_open.mem_nhds hne)).ne'
    let b : ℝ := Real.log (((n + 1 : ℕ) : ℝ) * contTiltedNorm Q r β) / β
    have hb_exp : Real.exp (β * b) = ((n + 1 : ℕ) : ℝ) * contTiltedNorm Q r β := by
      dsimp [b]; rw [mul_div_cancel₀ _ hβ.ne', Real.exp_log (mul_pos hN_pos hA)]
    have hsupp_cdf : ∀ l ∈ P_L.support,
        rewardCDF Q r l = Real.exp ((β / (n : ℝ)) * (l - b)) := by
      intro l hl
      have hpow : (rewardCDF Q r l) ^ n = (Real.exp ((β / (n : ℝ)) * (l - b))) ^ n := by
        rw [← Real.exp_nat_mul, show (n : ℝ) * ((β / (n : ℝ)) * (l - b)) = β * l - β * b by
            field_simp [hn_pos.ne'], Real.exp_sub, hb_exp]
        calc (rewardCDF Q r l) ^ n
            = (((n + 1 : ℕ) : ℝ) * (rewardCDF Q r l) ^ n) / ((n + 1 : ℕ) : ℝ) := by
              rw [mul_div_cancel_left₀ _ hN_pos.ne']
          _ = (Real.exp (β * l) / contTiltedNorm Q r β) / ((n + 1 : ℕ) : ℝ) := by rw [hsupp_eq l hl]
          _ = Real.exp (β * l) / (((n + 1 : ℕ) : ℝ) * contTiltedNorm Q r β) := by
              rw [div_div, mul_comm (contTiltedNorm Q r β)]
      exact (pow_left_inj₀ (by rw [hF_eq]; exact cdf_nonneg P_L l) (Real.exp_pos _).le
        (Nat.one_le_iff_ne_zero.mp hn1)).mp hpow
    have hsupp_le_b : ∀ l ∈ P_L.support, l ≤ b := by
      intro l hl
      have hle1 : Real.exp ((β / (n : ℝ)) * (l - b)) ≤ 1 := by
        rw [← hsupp_cdf l hl, hF_eq]; exact cdf_le_one P_L l
      rw [Real.exp_le_one_iff] at hle1
      linarith [nonpos_of_mul_nonpos_right hle1 (div_pos hβ hn_pos)]
    have hFb_one : rewardCDF Q r b = 1 := by
      rw [hF_eq]; refine Measure.cdf_eq_one_of_ae_le P_L ?_
      filter_upwards [Measure.support_mem_ae (μ := P_L)] with x hx; exact hsupp_le_b x hx
    have hge_b : ∀ l : ℝ, b ≤ l → rewardCDF Q r l = 1 := by
      intro l hbl; rw [hF_eq] at hFb_one ⊢
      exact le_antisymm (cdf_le_one P_L l) (hFb_one ▸ (monotone_cdf P_L) hbl)
    have hsupp_ne : P_L.support.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hzero : P_L Set.univ = 0 := by
        rw [← Set.compl_empty, ← hemp]; exact Measure.measure_compl_support
      simp at hzero
    have hIic_sub_supp : ∀ l : ℝ, l < b → l ∈ P_L.support := by
      intro l hlb; by_contra hnot_supp
      by_cases hleft : (P_L.support ∩ Set.Iic l).Nonempty
      · by_cases hright : (P_L.support ∩ Set.Ici l).Nonempty
        · let u : ℝ := sSup (P_L.support ∩ Set.Iic l)
          let v : ℝ := sInf (P_L.support ∩ Set.Ici l)
          have hu_mem : u ∈ P_L.support ∩ Set.Iic l :=
            (Measure.isClosed_support.inter isClosed_Iic).csSup_mem hleft ⟨l, fun _ h ↦ h.2⟩
          have hv_mem : v ∈ P_L.support ∩ Set.Ici l :=
            (Measure.isClosed_support.inter isClosed_Ici).csInf_mem hright ⟨l, fun _ h ↦ h.2⟩
          have huv : u < v :=
            (lt_of_le_of_ne hu_mem.2 fun h ↦ hnot_supp (h ▸ hu_mem.1)).trans
              (lt_of_le_of_ne hv_mem.2 fun h ↦ hnot_supp (h.symm ▸ hv_mem.1))
          have hIoo_disj : Disjoint (Set.Ioo u v) P_L.support := by
            rw [Set.disjoint_left]; intro z hz hz_supp
            rcases le_or_gt z l with hzl | hlz
            · exact not_le_of_gt hz.1 (le_csSup ⟨l, fun _ h ↦ h.2⟩ ⟨hz_supp, hzl⟩)
            · exact not_le_of_gt hz.2 (csInf_le ⟨l, fun _ h ↦ h.2⟩ ⟨hz_supp, hlz.le⟩)
          have hIoc_zero : P_L (Set.Ioc u v) = 0 := by
            rw [← Set.Ioo_union_right huv, measure_union_null
              (measure_mono_null (Set.subset_compl_iff_disjoint_right.mpr hIoo_disj)
                Measure.measure_compl_support)
              (measure_singleton v)]
          have hFu_eq_Fv : rewardCDF Q r u = rewardCDF Q r v := by
            rw [hF_eq, hF_eq]
            have hsub := Measure.measureReal_Ioc_eq_cdf_sub P_L huv.le
            rw [measureReal_def, hIoc_zero, ENNReal.toReal_zero] at hsub; linarith
          rw [hsupp_cdf u hu_mem.1, hsupp_cdf v hv_mem.1, Real.exp_eq_exp] at hFu_eq_Fv
          linarith [mul_left_cancel₀ (div_pos hβ hn_pos).ne' hFu_eq_Fv]
        · have hsub_Iio : P_L.support ⊆ Set.Iio l := fun x hx ↦
            lt_of_not_ge fun hxl ↦ hright ⟨x, hx, hxl⟩
          let x₁ : ℝ := sSup P_L.support
          have hx₁_mem : x₁ ∈ P_L.support :=
            Measure.isClosed_support.csSup_mem hsupp_ne ⟨l, fun _ hx ↦ le_of_lt (hsub_Iio hx)⟩
          have hx₁_le : x₁ ≤ l := csSup_le hsupp_ne fun _ hx ↦ le_of_lt (hsub_Iio hx)
          have hFx₁_one : rewardCDF Q r x₁ = 1 := by
            rw [hF_eq]; refine Measure.cdf_eq_one_of_ae_le P_L ?_
            filter_upwards [Measure.support_mem_ae (μ := P_L)] with z hz
            exact le_csSup ⟨l, fun _ hx ↦ le_of_lt (hsub_Iio hx)⟩ hz
          rw [hsupp_cdf x₁ hx₁_mem, Real.exp_eq_one_iff] at hFx₁_one
          linarith [(mul_eq_zero.mp hFx₁_one).resolve_left (div_pos hβ hn_pos).ne']
      · have hsub_Ioi : P_L.support ⊆ Set.Ioi l := fun x hx ↦
          lt_of_not_ge fun hxl ↦ hleft ⟨x, hx, hxl⟩
        let x₀ : ℝ := sInf P_L.support
        have hx₀_mem : x₀ ∈ P_L.support :=
          Measure.isClosed_support.csInf_mem hsupp_ne ⟨l, fun _ hx ↦ le_of_lt (hsub_Ioi hx)⟩
        have hIio_zero : P_L (Set.Iio x₀) = 0 := by
          have hdisj : Disjoint (Set.Iio x₀) P_L.support := by
            rw [Set.disjoint_left]; intro z hz hz_supp
            exact not_le_of_gt hz (csInf_le ⟨l, fun _ hx ↦ le_of_lt (hsub_Ioi hx)⟩ hz_supp)
          exact measure_mono_null (Set.subset_compl_iff_disjoint_right.mpr hdisj)
            Measure.measure_compl_support
        have hFx₀_zero : rewardCDF Q r x₀ = 0 := by
          rw [hF_eq]; exact Measure.cdf_eq_zero_of_measure_Iio_eq_zero P_L hIio_zero
        rw [hsupp_cdf x₀ hx₀_mem] at hFx₀_zero; exact (Real.exp_pos _).ne' hFx₀_zero
    refine ⟨b, fun l ↦ ?_⟩
    rw [hN_sub]
    split_ifs with hlb
    · rcases hlb.eq_or_lt with rfl | hlt
      · exact hsupp_cdf b (Measure.isClosed_support.mem_of_tendsto
          (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT (sub_lt_self b zero_lt_one))
            fun x hx ↦ hIic_sub_supp x hx.2))
      · exact hsupp_cdf l (hIic_sub_supp l hlt)
    · exact hge_b l (le_of_not_ge hlb)
  · rintro ⟨b, hcdf⟩
    simp_rw [hN_sub] at hcdf
    have hA_val := shiftedExp_contTiltedNorm hr hβ hn hcdf
    have hae_le_b : ∀ᵐ y ∂Q, r y ≤ b := by
      rw [ae_iff]
      have hmeas_b : Q {y : Y | r y ≤ b} = 1 := by
        have h1 := rewardCDF_def Q r b
        rw [hcdf b, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), sub_self, mul_zero,
          Real.exp_zero] at h1
        exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top Q _) ENNReal.one_ne_top).mp
          (by simpa using h1.symm)
      have hsum := measure_union (μ := Q) (s₁ := {y : Y | r y ≤ b})
        disjoint_compl_right (measurableSet_le hr measurable_const).compl
      rw [Set.union_compl_self, measure_univ, hmeas_b] at hsum
      simpa [Set.compl_ofPred, not_le] using hsum.symm
    rw [contBestOfNMeasure_eq_withDensity hr n, contTiltedMeasure_def]
    refine withDensity_congr_ae ?_
    filter_upwards [hae_le_b] with y hy
    rw [hcdf (r y), ite_eq_left_iff.mpr (fun h ↦ absurd hy h), hA_val, ← Real.exp_nat_mul,
      show (n : ℝ) * ((β / (n : ℝ)) * (r y - b)) = β * (r y - b) by field_simp [hn_pos.ne']]
    congr 1; rw [mul_sub, Real.exp_sub]; field_simp [hN_pos.ne']

/-- **Theorem 2.6 (`thm:continuous_KL_separation`, KL divergence identity)** and **Remark 6.1 /
Appendix L sign correction**: whenever `contBestOfNMeasure Q r n = contTiltedMeasure Q r β` for
`N = n + 1 ≥ 2`, `(klDiv (contTiltedMeasure Q r β) Q).toReal = Real.log N - (N - 1) / N`. -/
theorem toReal_klDiv_contTiltedMeasure_of_eq_contBestOfNMeasure {Q : Measure Y}
    [IsProbabilityMeasure Q] {r : Y → ℝ} (hr : Measurable r) [NullSingletonClass (Q.map r)]
    {β : ℝ} (hβ : 0 < β) (hint : Integrable (fun y ↦ Real.exp (β * r y)) Q)
    {n : ℕ} (hn : 2 ≤ n + 1) (heq : contBestOfNMeasure Q r n = contTiltedMeasure Q r β) :
    (klDiv (contTiltedMeasure Q r β) Q).toReal =
      Real.log ((n + 1 : ℕ) : ℝ) - (((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) := by
  obtain ⟨b, hcdf⟩ := (contBestOfNMeasure_eq_contTiltedMeasure_iff hr hβ hint hn).mp heq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_succ_iff.mp hn)
  have hN_sub : (((n + 1 : ℕ) : ℝ) - 1) = (n : ℝ) := by push_cast; ring
  have hN_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  simp_rw [hN_sub] at hcdf ⊢
  let c : ℝ := β / (n : ℝ)
  have hc : 0 < c := div_pos hβ hn_pos
  have hc_add : c + β = β * ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
    dsimp [c]; push_cast; field_simp [hn_pos.ne']; ring
  have hc_add_pos : 0 < c + β := by positivity
  have hA : 0 < contTiltedNorm Q r β := contTiltedNorm_pos hint
  have hA_val := shiftedExp_contTiltedNorm hr hβ hn hcdf
  have hPL_law := law_eq_shiftedExp_of_cdf_eq hr hc hcdf
  have hprob : IsProbabilityMeasure (contTiltedMeasure Q r β) :=
    isProbabilityMeasure_contTiltedMeasure hint hA
  have hac : contTiltedMeasure Q r β ≪ Q := withDensity_absolutelyContinuous _ _
  have hrn : ∂contTiltedMeasure Q r β/∂Q =ᵐ[Q] fun y ↦
      ENNReal.ofReal (Real.exp (β * r y) / contTiltedNorm Q r β) :=
    Measure.rnDeriv_withDensity Q (by fun_prop)
  have hllr_ae : llr (contTiltedMeasure Q r β) Q =ᵐ[contTiltedMeasure Q r β]
      fun y ↦ β * r y - Real.log (contTiltedNorm Q r β) := by
    filter_upwards [hac hrn] with y hy; rw [llr_def]
    simp only [hy, ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hA.le),
      Real.log_div (Real.exp_pos _).ne' hA.ne', Real.log_exp]
  let f₁ : ℝ → ℝ≥0∞ := fun l ↦ ENNReal.ofReal (c * Real.exp (c * (l - b)))
  let f₂ : ℝ → ℝ≥0∞ := fun l ↦ ENNReal.ofReal (Real.exp (β * l) / contTiltedNorm Q r β)
  have hf₁ : Measurable f₁ := by fun_prop
  have hf₂ : Measurable f₂ := by fun_prop
  have hinteg_prod : (fun l : ℝ ↦ ((f₁ * f₂) l).toReal • l) =
      fun l : ℝ ↦ l * ((c + β) * Real.exp ((c + β) * (l - b))) := by
    ext l; simp only [Pi.mul_apply, f₁, f₂]
    rw [← ENNReal.ofReal_mul (mul_nonneg hc.le (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hc.le (Real.exp_pos _).le)
        (div_nonneg (Real.exp_pos _).le hA.le)), smul_eq_mul, hA_val]
    have hexp : Real.exp (c * (l - b)) * Real.exp (β * l) =
        Real.exp (β * b) * Real.exp ((c + β) * (l - b)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (c * Real.exp (c * (l - b)) *
            (Real.exp (β * l) / (Real.exp (β * b) / ((n + 1 : ℕ) : ℝ)))) * l
        = ((n + 1 : ℕ) : ℝ) * c * (Real.exp (c * (l - b)) * Real.exp (β * l)) /
            Real.exp (β * b) * l := by field_simp [(Real.exp_pos (β * b)).ne', hN_pos.ne']
      _ = ((n + 1 : ℕ) : ℝ) * c * (Real.exp (β * b) * Real.exp ((c + β) * (l - b))) /
            Real.exp (β * b) * l := by rw [hexp]
      _ = l * ((c + β) * Real.exp ((c + β) * (l - b))) := by
          dsimp [c]; rw [hc_add]
          field_simp [(Real.exp_pos (β * b)).ne', hn_pos.ne', hβ.ne', hN_pos.ne']
  have hfin_prod : ∀ᵐ l ∂volume.restrict (Set.Iic b), (f₁ * f₂) l < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hmean_r : ∫ y, r y ∂(contTiltedMeasure Q r β) =
      b - (n : ℝ) / (β * ((n + 1 : ℕ) : ℝ)) := by
    change ∫ y, id (r y) ∂(contTiltedMeasure Q r β) = _
    rw [← integral_map hr.aemeasurable aestronglyMeasurable_id,
      map_contTiltedMeasure_eq_withDensity Q hr β, hPL_law,
      ← withDensity_mul (volume.restrict (Set.Iic b)) hf₁ hf₂,
      integral_withDensity_eq_integral_toReal_smul (hf₁.mul hf₂) hfin_prod]
    simp only [id_eq]
    rw [hinteg_prod, integral_Iic_mul_exp_mul hc_add_pos, hc_add]
    field_simp [hn_pos.ne', hβ.ne', hN_pos.ne']
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hllr_ae,
    integral_sub _ (integrable_const _), integral_const_mul, hmean_r, integral_const,
    probReal_univ, smul_eq_mul, one_mul, hA_val,
    Real.log_div (Real.exp_pos _).ne' hN_pos.ne', Real.log_exp]
  · field_simp [hβ.ne', hN_pos.ne']; ring
  · refine Integrable.const_mul ?_ β
    have hmap_int := integrable_map_measure (μ := contTiltedMeasure Q r β)
      aestronglyMeasurable_id hr.aemeasurable
    change Integrable (id ∘ r) (contTiltedMeasure Q r β)
    rw [← hmap_int, map_contTiltedMeasure_eq_withDensity Q hr β, hPL_law,
      ← withDensity_mul (volume.restrict (Set.Iic b)) hf₁ hf₂,
      integrable_withDensity_iff (hf₁.mul hf₂) hfin_prod]
    have hcongr : (fun x : ℝ ↦ id x * ((f₁ * f₂) x).toReal) =
        fun l : ℝ ↦ l * ((c + β) * Real.exp ((c + β) * (l - b))) :=
      funext fun l ↦ by
        have h := congr_fun hinteg_prod l
        dsimp only [id_eq, smul_eq_mul] at h ⊢
        linarith
    rw [hcongr]
    exact integrableOn_Iic_mul_exp_mul hc_add_pos

end ContinuousKLSeparation

/-! ### 5. Example 2.1: Uniform base distribution with logarithmic reward -/

section Example2_1

/-- Uniform probability measure `Q = volume.restrict (Set.Ioc 0 1)` on `(0, 1]`
(`Example 2.1`). -/
@[expose] noncomputable def uniformUnitMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc 0 1)

/-- Definitional expansion of `uniformUnitMeasure`. -/
theorem uniformUnitMeasure_def : uniformUnitMeasure = volume.restrict (Set.Ioc 0 1) := rfl

instance : IsProbabilityMeasure uniformUnitMeasure := by
  refine ⟨?_⟩
  rw [uniformUnitMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num

/-- Logarithmic reward `r(y) = b + (n / β) * log y` in `Example 2.1` (for `n + 1` Best-of-`N`
draws, where `N - 1 = n`). -/
@[expose] noncomputable def logReward (n : ℕ) (β b y : ℝ) : ℝ :=
  b + ((n : ℝ) / β) * Real.log y

/-- Definitional expansion of `logReward`. -/
theorem logReward_def (n : ℕ) (β b y : ℝ) :
    logReward n β b y = b + ((n : ℝ) / β) * Real.log y := rfl

private lemma measurable_logReward (n : ℕ) (β b : ℝ) : Measurable (logReward n β b) := by
  unfold logReward; fun_prop

private lemma strictMonoOn_logReward {n : ℕ} (hn : 2 ≤ n + 1) {β : ℝ} (hβ : 0 < β) (b : ℝ) :
    StrictMonoOn (logReward n β b) (Set.Ioi 0) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_succ_iff.mp hn)
  intro x hx y _ hxy; rw [logReward_def, logReward_def]; gcongr

private lemma nullSingletonClass_map_logReward {n : ℕ} (hn : 2 ≤ n + 1) {β : ℝ} (hβ : 0 < β)
    (b : ℝ) :
    NullSingletonClass (uniformUnitMeasure.map (logReward n β b)) := by
  refine ⟨fun l ↦ ?_⟩
  rw [Measure.map_apply (measurable_logReward n β b) (measurableSet_singleton l),
    uniformUnitMeasure_def,
    Measure.restrict_apply ((measurable_logReward n β b) (measurableSet_singleton l))]
  have hsub : (logReward n β b ⁻¹' {l} ∩ Set.Ioc 0 1).Subsingleton := fun x hx y hy ↦
    (strictMonoOn_logReward hn hβ b).injOn hx.2.1 hy.2.1 (hx.1.trans hy.1.symm)
  exact hsub.measure_zero volume

private lemma exp_mul_logReward_eq_on_Ioc (n : ℕ) {β : ℝ} (hβ : 0 < β) (b : ℝ) :
    EqOn (fun y : ℝ ↦ Real.exp (β * logReward n β b y))
      (fun y : ℝ ↦ Real.exp (β * b) * y ^ n) (Set.Ioc 0 1) := by
  intro y hy; dsimp only
  rw [logReward_def, mul_add, ← mul_assoc, mul_div_cancel₀ _ hβ.ne', Real.exp_add,
    ← Real.rpow_natCast, Real.rpow_def_of_pos hy.1, mul_comm (Real.log y)]

private lemma integrable_exp_logReward (n : ℕ) {β : ℝ} (hβ : 0 < β) (b : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (β * logReward n β b y)) uniformUnitMeasure := by
  rw [uniformUnitMeasure_def]
  exact IntegrableOn.integrable (IntegrableOn.congr_fun
    (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (β * b) * y ^ n).integrableOn_Ioc
    (exp_mul_logReward_eq_on_Ioc n hβ b).symm measurableSet_Ioc)

/-- **Example 2.1 (partition function)**: `contTiltedNorm uniformUnitMeasure (logReward n β b) β =
exp (β * b) / (n + 1)`. -/
theorem example2_1_contTiltedNorm {n : ℕ} {β : ℝ} (hβ : 0 < β) (b : ℝ) :
    contTiltedNorm uniformUnitMeasure (logReward n β b) β =
      Real.exp (β * b) / ((n + 1 : ℕ) : ℝ) := by
  rw [contTiltedNorm_def, uniformUnitMeasure_def,
    setIntegral_congr_fun measurableSet_Ioc (exp_mul_logReward_eq_on_Ioc n hβ b),
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    integral_pow]
  norm_num [div_eq_mul_inv]

/-- **Example 2.1 (tilted density)**: `contTiltedMeasure uniformUnitMeasure (logReward n β b) β`
has density `(n + 1) * y ^ n` with respect to `uniformUnitMeasure`. -/
theorem example2_1_contTiltedMeasure {n : ℕ} {β : ℝ} (hβ : 0 < β) (b : ℝ) :
    contTiltedMeasure uniformUnitMeasure (logReward n β b) β =
      uniformUnitMeasure.withDensity (fun y ↦ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * y ^ n)) := by
  have hN_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [contTiltedMeasure_def, example2_1_contTiltedNorm hβ b]
  refine withDensity_congr_ae ?_; rw [uniformUnitMeasure_def]
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
  dsimp only; have hy_eq := exp_mul_logReward_eq_on_Ioc n hβ b hy; dsimp only at hy_eq
  rw [hy_eq]; congr 1; field_simp [(Real.exp_pos (β * b)).ne', hN_pos.ne']

/-- **Example 2.1 (Best-of-`(n + 1)` equals tilted distribution)**:
`contBestOfNMeasure uniformUnitMeasure (logReward n β b) n =
contTiltedMeasure uniformUnitMeasure (logReward n β b) β`. -/
theorem example2_1_contBestOfNMeasure_eq {n : ℕ} (hn : 2 ≤ n + 1) {β : ℝ} (hβ : 0 < β) (b : ℝ) :
    contBestOfNMeasure uniformUnitMeasure (logReward n β b) n =
      contTiltedMeasure uniformUnitMeasure (logReward n β b) β := by
  have hr := measurable_logReward n β b
  have hstrict := strictMonoOn_logReward hn hβ b
  have := nullSingletonClass_map_logReward hn hβ b
  rw [contBestOfNMeasure_eq_withDensity hr n, example2_1_contTiltedMeasure hβ b]
  refine withDensity_congr_ae ?_; rw [uniformUnitMeasure_def]
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
  dsimp only
  have hcdf_y : rewardCDF uniformUnitMeasure (logReward n β b) (logReward n β b y) = y := by
    rw [rewardCDF_def, uniformUnitMeasure_def,
      Measure.restrict_apply (measurableSet_le hr measurable_const)]
    have hset : {z : ℝ | logReward n β b z ≤ logReward n β b y} ∩ Set.Ioc 0 1 = Set.Ioc 0 y := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc]
      refine ⟨fun ⟨hle, hz0, _⟩ ↦ ⟨hz0, ?_⟩, fun ⟨hz0, hzy⟩ ↦ ⟨?_, hz0, hzy.trans hy.2⟩⟩
      · by_contra hzy; exact not_le_of_gt (hstrict hy.1 hz0 (lt_of_not_ge hzy)) hle
      · exact hstrict.monotoneOn hz0 hy.1 hzy
    rw [hset, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hy.1.le]
  rw [uniformUnitMeasure_def] at hcdf_y; rw [hcdf_y]

/-- **Example 2.1 (zero KL divergence between `q_β` and `q^{best}_{n+1}`)**:
`klDiv (contTiltedMeasure uniformUnitMeasure (logReward n β b) β)
(contBestOfNMeasure uniformUnitMeasure (logReward n β b) n) = 0`. -/
theorem example2_1_klDiv_bestOfN_eq_zero {n : ℕ} (hn : 2 ≤ n + 1) {β : ℝ} (hβ : 0 < β) (b : ℝ) :
    klDiv (contTiltedMeasure uniformUnitMeasure (logReward n β b) β)
      (contBestOfNMeasure uniformUnitMeasure (logReward n β b) n) = 0 := by
  have : IsProbabilityMeasure (contTiltedMeasure uniformUnitMeasure (logReward n β b) β) :=
    isProbabilityMeasure_contTiltedMeasure (integrable_exp_logReward n hβ b)
      (contTiltedNorm_pos (integrable_exp_logReward n hβ b))
  rw [example2_1_contBestOfNMeasure_eq hn hβ b, klDiv_self]

/-- **Example 2.1 (KL divergence from uniform prior)**:
`(klDiv (contTiltedMeasure uniformUnitMeasure (logReward n β b) β) uniformUnitMeasure).toReal =
Real.log (n + 1) - n / (n + 1)`. -/
theorem example2_1_toReal_klDiv_prior {n : ℕ} (hn : 2 ≤ n + 1) {β : ℝ} (hβ : 0 < β) (b : ℝ) :
    (klDiv (contTiltedMeasure uniformUnitMeasure (logReward n β b) β) uniformUnitMeasure).toReal =
      Real.log ((n + 1 : ℕ) : ℝ) - (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  have := nullSingletonClass_map_logReward hn hβ b
  rw [toReal_klDiv_contTiltedMeasure_of_eq_contBestOfNMeasure
    (measurable_logReward n β b) hβ
    (integrable_exp_logReward n hβ b) hn (example2_1_contBestOfNMeasure_eq hn hβ b)]
  push_cast; ring

end Example2_1

end Papers.arxiv_2610_01828
