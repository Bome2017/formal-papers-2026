module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paz Hashash, Arkady Poliakovsky, "Fine
   properties of Besov functions $B^r_{q,\infty}$ in metric spaces", arXiv:2603.12954 (v1),
   https://arxiv.org/abs/2603.12954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12954.CaratheodoryDensity
public import Papers.arxiv_2603_12954.LogHausdorff

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Continuity
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Abstract Double-Average Framework and General Average Lebesgue Points of Besov Functions

This module formalizes the abstract Carathéodory density framework controlling lower and upper
limits of double ball averages on open subsets of metric measure spaces, together with its
application to general average Lebesgue points of metric-valued Besov functions
$u \in B^r_{q,\infty}(X, \mu; Y)$ outside a $\sigma$-finite set with respect to the Hausdorff
measure $\mathcal{H}^{s - rq}$, from *Fine properties of Besov functions $B^r_{q,\infty}$ in
metric spaces* (`arXiv:2603.12954v1`), proved under standard Lean axioms.

## Main declarations

* `IsLocalAhlforsRegularOn`, `IsAhlforsRegular.isLocalAhlforsRegularOn`,
  `IsPaperAhlforsRegular.isLocalAhlforsRegularOn`: local Ahlfors $s$-regularity of a measure on
  closed balls contained in a subset $\Omega \subseteq X$, and global-to-local specialization on
  Ahlfors $s$-regular spaces of positive diameter.
* `IsCenterShiftComparable`, `isCenterShiftComparable_ediam_rpow_of_isAhlforsRegular`,
  `isCenterShiftComparable_logGauge_of_isAhlforsRegular`: center-shift comparability
  $\zeta(\overline{B}(x, R)) \le \lambda' \zeta(\overline{B}(y, R))$ for $y \in
  \overline{B}(x, R/2)$, instantiated for both Hausdorff diameter powers and logarithmic gauges.
* `besovScaleIntegral`, `besov_double_laverage_part1`, `besov_double_laverage_part2`,
  `besov_double_laverage_part3`: the three-part abstract double-average Carathéodory control
  theorem (integral `liminf` estimate, $\sigma$-finiteness of the positive `liminf` locus, and
  $\psi$-negligibility of the positive `limsup` locus under convergent series), proved without
  requiring measurability of $x \mapsto \zeta(\overline{B}(x, R))$ (and in `part3` without
  requiring measurability or local integrability of $W$).
* `besovScaleIntegral_ediam_rpow_le_besovEnergy`,
  `exists_sigmaFinite_hausdorffMeasure_seq_liminf_eq_zero`,
  `exists_sigmaFinite_hausdorffMeasure_isGenAvgLebesguePoint`,
  `memBV_indicator_Ici_zero`, `not_isGenAvgLebesguePoint_indicator_Ici_zero`:
  $\mathcal{H}^{s - rq}$ $\sigma$-finiteness of the set of points where sequential double
  averages or general average Lebesgue oscillation fail to vanish for
  $u \in B^r_{q,\infty}(X, \mu; Y)$, endpoint specializations for `MemBV` and `MemSobolevOne`,
  and a concrete discontinuous `BV(ℝ)` Heaviside step witness demonstrating non-vacuity and
  non-emptiness of the jump-discontinuity exceptional set.

## Source correspondence

* `thm:Besov constant controls double average integral`
  (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:852-1039`)
* `def:Hausdorff measures` (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:1047-1055`,
  bridged to canonical `μH[d]` in `LogHausdorff.lean`)
* `cor:sigma finiteness of limiting average with respect to Hausdorff measure`
  (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:1060-1078`)
* `thm:sigma finiteness of limiting average with respect to Hausdorff measure,intro`
  (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:340-345`)

## Formalization notes

Note that the measurability assumption on $x \mapsto \zeta(\overline{B}(x, R))$ in
`eq:property of zeta5` is unnecessary when defining $\mu_n$ via `MeasureTheory.Measure.withDensity`
and is therefore omitted so that the framework applies on arbitrary metric spaces without
completeness or properness restrictions.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_12954

/-! ### 1. Local Ahlfors Regularity and Center-Shift Comparability -/

section LocalAhlforsAndCenterShift

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

section WithMeasurableSpace

variable [MeasurableSpace X]

/-- Local Ahlfors `s`-regularity of a measure `μ` on a subset `Ω ⊆ X`: `0 < s` and there exist
constants `c, C, R₀ > 0` such that `c * r ^ s ≤ μ (closedBall x r) ≤ C * r ^ s` for every `x ∈ Ω`
and `0 < r < R₀` with `closedBall x r ⊆ Ω`. -/
def IsLocalAhlforsRegularOn (s : ℝ) (μ : Measure X) (Ω : Set X) : Prop :=
  0 < s ∧ ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < R₀ ∧
    ∀ x ∈ Ω, ∀ {r : ℝ}, 0 < r → r < R₀ → closedBall x r ⊆ Ω →
      ENNReal.ofReal (c * r ^ s) ≤ μ (closedBall x r) ∧
        μ (closedBall x r) ≤ ENNReal.ofReal (C * r ^ s)

/-- Definitional unfolding of `IsLocalAhlforsRegularOn`. -/
theorem isLocalAhlforsRegularOn_def (s : ℝ) (μ : Measure X) (Ω : Set X) :
    IsLocalAhlforsRegularOn s μ Ω =
      (0 < s ∧ ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < R₀ ∧
        ∀ x ∈ Ω, ∀ {r : ℝ}, 0 < r → r < R₀ → closedBall x r ⊆ Ω →
          ENNReal.ofReal (c * r ^ s) ≤ μ (closedBall x r) ∧
            μ (closedBall x r) ≤ ENNReal.ofReal (C * r ^ s)) := by
  rfl

/-- Logical characterization of `IsLocalAhlforsRegularOn`. -/
@[simp, grind =]
theorem isLocalAhlforsRegularOn_iff {s : ℝ} {μ : Measure X} {Ω : Set X} :
    IsLocalAhlforsRegularOn s μ Ω ↔
      0 < s ∧ ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < R₀ ∧
        ∀ x ∈ Ω, ∀ {r : ℝ}, 0 < r → r < R₀ → closedBall x r ⊆ Ω →
          ENNReal.ofReal (c * r ^ s) ≤ μ (closedBall x r) ∧
            μ (closedBall x r) ≤ ENNReal.ofReal (C * r ^ s) := by
  rfl

/-- Any measure satisfying `IsPaperAhlforsRegular s μ` on a space of positive extended diameter is
locally Ahlfors `s`-regular on every subset `Ω ⊆ X`. -/
theorem IsPaperAhlforsRegular.isLocalAhlforsRegularOn {s : ℝ} {μ : Measure X}
    (h : IsPaperAhlforsRegular s μ) (hdiam : 0 < ediam (univ : Set X)) (Ω : Set X) :
    IsLocalAhlforsRegularOn s μ Ω := by
  obtain ⟨hs, c, C, hc, hC, hbound⟩ := isPaperAhlforsRegular_iff.mp h
  by_cases htop : ediam (univ : Set X) = ⊤
  · refine ⟨hs, c, C, 1, hc, hC, zero_lt_one, fun x _ {r} hr _ _ ↦ ?_⟩
    exact hbound x hr (htop ▸ ENNReal.ofReal_lt_top)
  · have hR₀ : 0 < (ediam (univ : Set X)).toReal := ENNReal.toReal_pos hdiam.ne' htop
    refine ⟨hs, c, C, (ediam (univ : Set X)).toReal, hc, hC, hR₀, fun x _ {r} hr hr_lt _ ↦ ?_⟩
    have hr_ediam : ENNReal.ofReal r < ediam (univ : Set X) := by
      rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hR₀).mpr hr_lt
    exact hbound x hr hr_ediam

/-- Any Ahlfors `s`-regular measure (`s > 0`) on a space of positive extended diameter satisfies
`IsLocalAhlforsRegularOn s μ Ω` for every subset `Ω ⊆ X`. -/
theorem IsAhlforsRegular.isLocalAhlforsRegularOn {s : ℝ} (hs : 0 < s) (μ : Measure X)
    [IsAhlforsRegular s μ] (hdiam : 0 < ediam (univ : Set X)) (Ω : Set X) :
    IsLocalAhlforsRegularOn s μ Ω :=
  (isPaperAhlforsRegular_of_isAhlforsRegular hs μ).isLocalAhlforsRegularOn hdiam Ω

end WithMeasurableSpace

/-- Center-shift comparability of a set gauge `ζ : Set X → ℝ≥0∞` on small closed balls:
`lam' > 0`, `γ' > 0`, and `ζ (closedBall x R) ≤ lam' * ζ (closedBall y R)` for every `x : X`,
every `0 < R` with `ENNReal.ofReal R < γ'`, and every `y ∈ closedBall x (R / 2)`. -/
def IsCenterShiftComparable (ζ : Set X → ℝ≥0∞) (lam' : ℝ≥0) (γ' : ℝ≥0∞) : Prop :=
  0 < lam' ∧ 0 < γ' ∧ ∀ (x : X) {R : ℝ}, 0 < R → ENNReal.ofReal R < γ' →
    ∀ y ∈ closedBall x (R / 2), ζ (closedBall x R) ≤ (lam' : ℝ≥0∞) * ζ (closedBall y R)

/-- Definitional unfolding of `IsCenterShiftComparable`. -/
theorem isCenterShiftComparable_def (ζ : Set X → ℝ≥0∞) (lam' : ℝ≥0) (γ' : ℝ≥0∞) :
    IsCenterShiftComparable ζ lam' γ' =
      (0 < lam' ∧ 0 < γ' ∧ ∀ (x : X) {R : ℝ}, 0 < R → ENNReal.ofReal R < γ' →
        ∀ y ∈ closedBall x (R / 2),
          ζ (closedBall x R) ≤ (lam' : ℝ≥0∞) * ζ (closedBall y R)) := by
  rfl

/-- Logical characterization of `IsCenterShiftComparable`. -/
@[simp, grind =]
theorem isCenterShiftComparable_iff {ζ : Set X → ℝ≥0∞} {lam' : ℝ≥0} {γ' : ℝ≥0∞} :
    IsCenterShiftComparable ζ lam' γ' ↔
      0 < lam' ∧ 0 < γ' ∧ ∀ (x : X) {R : ℝ}, 0 < R → ENNReal.ofReal R < γ' →
        ∀ y ∈ closedBall x (R / 2),
          ζ (closedBall x R) ≤ (lam' : ℝ≥0∞) * ζ (closedBall y R) := by
  rfl

/-- On any Ahlfors `s`-regular space (`s > 0`) of positive diameter, the Hausdorff diameter power
gauge `S ↦ (ediam S) ^ d` (`0 ≤ d`) satisfies `IsCenterShiftComparable` up to scale
`ediam (univ : Set X)`. -/
theorem isCenterShiftComparable_ediam_rpow_of_isAhlforsRegular [MeasurableSpace X] {s d : ℝ}
    (hs : 0 < s) (hd : 0 ≤ d) (μ : Measure X) [IsAhlforsRegular s μ]
    (hdiam : 0 < ediam (univ : Set X)) :
    ∃ lam' : ℝ≥0, IsCenterShiftComparable (fun S : Set X ↦ (ediam S) ^ d)
      lam' (ediam (univ : Set X)) := by
  obtain ⟨_, lam', hlam', _, hshift⟩ :=
    isCaratheodoryAdmissible_ediam_rpow_of_isAhlforsRegular hs hd μ hdiam
  exact ⟨lam', hlam', hdiam, fun x _ hR hR_lt y _ ↦ hshift x y hR hR_lt⟩

/-- On any Ahlfors `s₀`-regular space (`s₀ > 0`) of positive diameter, the logarithmic gauge set
function `A ↦ logGauge s β (ediam A)` (`0 ≤ s`, `0 < β`) is simultaneously Carathéodory admissible
and center-shift comparable on small closed balls. -/
theorem isCenterShiftComparable_logGauge_of_isAhlforsRegular [MeasurableSpace X] {s₀ s β : ℝ}
    (hs₀ : 0 < s₀) (hs : 0 ≤ s) (hβ : 0 < β) (μ : Measure X) [IsAhlforsRegular s₀ μ]
    (hdiam : 0 < ediam (univ : Set X)) :
    ∃ (I : ℝ≥0∞) (lam : ℝ≥0),
      IsCaratheodoryAdmissible (fun A : Set X ↦ logGauge s β (ediam A)) I lam I ∧
        IsCenterShiftComparable (fun A : Set X ↦ logGauge s β (ediam A)) lam I := by
  obtain ⟨I, lam, hζ, hshift⟩ :=
    isCaratheodoryAdmissible_logGauge_of_isAhlforsRegular hs₀ hs hβ μ hdiam
  obtain ⟨hI, hlam, _, _, _⟩ := isCaratheodoryAdmissible_iff.mp hζ
  exact ⟨I, lam, hζ, hlam, hI, fun x _ hR hRI y _ ↦ hshift x y hR hRI⟩

end PseudoMetric

end LocalAhlforsAndCenterShift

/-! ### 2. Abstract Carathéodory Control of Double Ball Averages -/

section BesovDoubleLAverageFramework

/-- Spatial scale functional associated with a measure `μ`, a set gauge `ζ`, a dimension parameter
`s`, a domain `Ω`, a nonnegative kernel `W : X × X → ℝ≥0∞`, and a radius `ε`:
`∫⁻ x in Ω, (ζ (closedBall x ε) / ε ^ s) * (⨍⁻ z in closedBall x ε, 1_Ω(z) W(z, x) ∂μ) ∂μ`. -/
noncomputable def besovScaleIntegral {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (ζ : Set X → ℝ≥0∞) (s : ℝ) (Ω : Set X) (W : X × X → ℝ≥0∞) (ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ω, (ζ (closedBall x ε) / ENNReal.ofReal ε ^ s) *
    (⨍⁻ z in closedBall x ε, Ω.indicator (fun z' ↦ W (z', x)) z ∂μ) ∂μ

/-- Definitional unfolding of `besovScaleIntegral`. -/
theorem besovScaleIntegral_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (ζ : Set X → ℝ≥0∞) (s : ℝ) (Ω : Set X) (W : X × X → ℝ≥0∞) (ε : ℝ) :
    besovScaleIntegral μ ζ s Ω W ε =
      ∫⁻ x in Ω, (ζ (closedBall x ε) / ENNReal.ofReal ε ^ s) *
        (⨍⁻ z in closedBall x ε, Ω.indicator (fun z' ↦ W (z', x)) z ∂μ) ∂μ := by
  rfl

private lemma measurable_indicator_of_upperSemicontinuousAt {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {U : Set X} (hU : IsOpen U) {f : X → ℝ≥0∞}
    (hf : ∀ x ∈ U, UpperSemicontinuousAt f x) :
    Measurable (U.indicator f) := by
  refine measurable_of_Iio fun a ↦ ?_
  rcases eq_zero_or_pos a with rfl | ha_pos
  · simp
  · have hset_eq : U.indicator f ⁻¹' Iio a = Uᶜ ∪ {x ∈ U | f x < a} := by
      ext x
      by_cases hx : x ∈ U
      · simp [hx]
      · simp [hx, ha_pos]
    rw [hset_eq]
    refine hU.isClosed_compl.measurableSet.union ?_
    have hopen : IsOpen {x ∈ U | f x < a} := by
      rw [isOpen_iff_mem_nhds]
      rintro x ⟨hxU, hfx⟩
      exact Filter.inter_mem (hU.mem_nhds hxU) (hf x hxU a hfx)
    exact hopen.measurableSet

private lemma double_setLAverage_swap_eq_div_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {B : Set X} (hB_fin : μ B ≠ ⊤) {W : X × X → ℝ≥0∞}
    (hW_B : AEMeasurable W ((μ.restrict B).prod (μ.restrict B))) :
    (⨍⁻ y in B, ⨍⁻ z in B, W (z, y) ∂μ ∂μ) =
      (∫⁻ p, W p ∂((μ.restrict B).prod (μ.restrict B))) / (μ B ^ 2) := by
  have : IsFiniteMeasure (μ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hB_fin.lt_top⟩
  rcases eq_or_ne (μ B) 0 with hB0 | hB0
  · have hrest : μ.restrict B = 0 := Measure.restrict_eq_zero.mpr hB0
    simp [hrest]
  rw [setLAverage_eq]
  simp_rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hB0), ← lintegral_prod_symm W hW_B, sq,
    ENNReal.mul_inv (Or.inl hB0) (Or.inr hB0), ← mul_assoc]

private lemma restrict_prod_mono {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {A B : Set X} (hAB : A ⊆ B) (hB_fin : μ B ≠ ⊤) :
    (μ.restrict A).prod (μ.restrict A) ≤ (μ.restrict B).prod (μ.restrict B) := by
  have : IsFiniteMeasure (μ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hB_fin.lt_top⟩
  exact Measure.prod_mono (Measure.restrict_mono hAB le_rfl) (Measure.restrict_mono hAB le_rfl)

private lemma iInter_closedBall_add_inv_nat_shift {X : Type*} [PseudoMetricSpace X]
    (x : X) (r : ℝ) (K : ℕ) :
    (⋂ n : ℕ, closedBall x (r + 1 / (((n : ℝ) + (K : ℝ)) + 1))) = closedBall x r := by
  ext z
  simp only [mem_iInter, mem_closedBall]
  refine ⟨fun h ↦ le_of_forall_pos_le_add fun δ hδ ↦ ?_, fun h n ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    have hle : 1 / (((n : ℝ) + (K : ℝ)) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      linarith [Nat.cast_nonneg (α := ℝ) K]
    linarith [h n]
  · have : (0 : ℝ) ≤ 1 / (((n : ℝ) + (K : ℝ)) + 1) := by positivity
    linarith

private lemma tendsto_monotone_nhdsGT_of_iInf_shift {f : ℝ → ℝ≥0∞} (hmono : Monotone f)
    (r : ℝ) (K : ℕ) (hinf : (⨅ n : ℕ, f (r + 1 / (((n : ℝ) + (K : ℝ)) + 1))) ≤ f r) :
    Tendsto f (𝓝[>] r) (𝓝 (f r)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact ha.trans_le (hmono (mem_Ioi.mp hρ).le)
  · obtain ⟨n, hn⟩ := iInf_lt_iff.mp (hinf.trans_lt hb)
    have hpos : (0 : ℝ) < 1 / (((n : ℝ) + (K : ℝ)) + 1) := by positivity
    filter_upwards [Ioo_mem_nhdsGT (show r < r + 1 / (((n : ℝ) + (K : ℝ)) + 1) by linarith)]
      with ρ hρ
    exact (hmono hρ.2.le).trans_lt hn

private lemma measurable_indicator_double_laverage_on_open {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {Ω U : Set X} (hU : IsOpen U) {s C R₀ r_m : ℝ}
    (hr_m : 0 < r_m)
    (hU_balls : ∀ x ∈ U, closedBall x r_m ⊆ Ω)
    {μ : Measure X}
    (hμ_upp : ∀ x ∈ Ω, ∀ {r : ℝ}, 0 < r → r < R₀ → closedBall x r ⊆ Ω →
      μ (closedBall x r) ≤ ENNReal.ofReal (C * r ^ s))
    {W : X × X → ℝ≥0∞}
    (hW_meas : ∀ x ∈ Ω, ∀ {r : ℝ}, 0 < r → closedBall x r ⊆ Ω →
      AEMeasurable W ((μ.restrict (closedBall x r)).prod (μ.restrict (closedBall x r))))
    (hW_fin : ∀ x ∈ Ω, ∀ {r : ℝ}, 0 < r → closedBall x r ⊆ Ω →
      ∫⁻ p, W p ∂((μ.restrict (closedBall x r)).prod (μ.restrict (closedBall x r))) < ⊤)
    {σ : ℝ} (hσ : 0 < σ) (h2σ_rm : 2 * σ < r_m) (h2σ_R₀ : 2 * σ < R₀) :
    Measurable (U.indicator (fun x : X ↦
      ⨍⁻ y in closedBall x σ, ⨍⁻ z in closedBall x σ, W (z, y) ∂μ ∂μ)) := by
  let F₁ : Set X → ℝ≥0∞ := fun B ↦ ∫⁻ p, W p ∂((μ.restrict B).prod (μ.restrict B))
  let F₂ : Set X → ℝ≥0∞ := fun B ↦ μ B
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hσ
  have hr₀_le : σ + 1 / (((0 : ℕ) : ℝ) + (K : ℝ) + 1) ≤ 2 * σ := by
    rw [Nat.cast_zero, zero_add]
    linarith
  have hU_Ω : U ⊆ Ω := fun x hx ↦ hU_balls x hx (mem_closedBall_self hr_m.le)
  have hF₁_usc : ∀ x₀ ∈ U, UpperSemicontinuousAt (fun x ↦ F₁ (closedBall x σ)) x₀ := by
    intro x₀ hx₀
    have hball_2σ_Ω : closedBall x₀ (2 * σ) ⊆ Ω :=
      (closedBall_subset_closedBall h2σ_rm.le).trans (hU_balls x₀ hx₀)
    let B₀ : Set X := closedBall x₀ (2 * σ)
    have hB₀_fin : μ B₀ ≠ ⊤ :=
      ((hμ_upp x₀ (hU_Ω hx₀) (by positivity) h2σ_R₀ hball_2σ_Ω).trans_lt ENNReal.ofReal_lt_top).ne
    have : IsFiniteMeasure (μ.restrict B₀) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hB₀_fin.lt_top⟩
    have hF₁_sub : ∀ {B : Set X}, B ⊆ B₀ →
        F₁ B = ∫⁻ p in B ×ˢ B, W p ∂((μ.restrict B₀).prod (μ.restrict B₀)) := by
      intro B hB_sub
      have hrest : μ.restrict B = (μ.restrict B₀).restrict B :=
        (Measure.restrict_restrict_of_subset hB_sub).symm
      dsimp only [F₁]
      rw [hrest, Measure.prod_restrict]
    rw [upperSemicontinuousAt_iff]
    intro a ha
    have hmono_local : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ → r₂ ≤ 2 * σ →
        F₁ (closedBall x₀ r₁) ≤ F₁ (closedBall x₀ r₂) := fun {r₁ r₂} _ hr₁₂ hr₂ ↦
      lintegral_mono' (restrict_prod_mono μ (closedBall_subset_closedBall hr₁₂)
        ((measure_mono (closedBall_subset_closedBall hr₂)).trans_lt hB₀_fin.lt_top).ne) le_rfl
    let ν : Measure (X × X) := ((μ.restrict B₀).prod (μ.restrict B₀)).withDensity W
    let t : ℕ → Set (X × X) := fun n ↦
      closedBall x₀ (σ + 1 / (((n : ℝ) + (K : ℝ)) + 1)) ×ˢ
        closedBall x₀ (σ + 1 / (((n : ℝ) + (K : ℝ)) + 1))
    have ht_anti : Antitone t := fun m n hmn ↦ by
      have hle : σ + 1 / (((n : ℝ) + (K : ℝ)) + 1) ≤ σ + 1 / (((m : ℝ) + (K : ℝ)) + 1) := by
        gcongr
      exact Set.prod_mono (closedBall_subset_closedBall hle) (closedBall_subset_closedBall hle)
    have ht_meas : ∀ n, NullMeasurableSet (t n) ν := fun _ ↦
      (isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet).nullMeasurableSet
    have ht_fin : ∃ n, ν (t n) ≠ ⊤ := by
      refine ⟨0, ?_⟩
      dsimp only [ν, t]
      rw [withDensity_apply _ (isClosed_closedBall.measurableSet.prod
        isClosed_closedBall.measurableSet),
        ← hF₁_sub (closedBall_subset_closedBall hr₀_le)]
      exact ((hmono_local (by positivity) hr₀_le le_rfl).trans_lt
        (hW_fin x₀ (hU_Ω hx₀) (by positivity) hball_2σ_Ω)).ne
    have ht_inter : (⋂ n : ℕ, t n) = closedBall x₀ σ ×ˢ closedBall x₀ σ := by
      ext ⟨z, y⟩
      simp only [t, mem_iInter, mem_prod, forall_and]
      rw [← mem_iInter, ← mem_iInter, iInter_closedBall_add_inv_nat_shift]
    have hν_eq : F₁ (closedBall x₀ σ) = ⨅ n : ℕ, ν (t n) := by
      rw [hF₁_sub (closedBall_subset_closedBall (by linarith : σ ≤ 2 * σ)),
        ← withDensity_apply _ (isClosed_closedBall.measurableSet.prod
          isClosed_closedBall.measurableSet),
        ← ht_inter, ht_anti.measure_iInter ht_meas ht_fin]
    rw [hν_eq] at ha
    obtain ⟨n, hn⟩ := iInf_lt_iff.mp ha
    have hn_le_2σ : σ + 1 / (((n : ℝ) + (K : ℝ)) + 1) ≤ 2 * σ := by
      have hle0 : 1 / (((n : ℝ) + (K : ℝ)) + 1) ≤ 1 / (((0 : ℕ) : ℝ) + (K : ℝ) + 1) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        simp only [Nat.cast_zero, zero_add]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    have hFn_lt : F₁ (closedBall x₀ (σ + 1 / (((n : ℝ) + (K : ℝ)) + 1))) < a := by
      rwa [hF₁_sub (closedBall_subset_closedBall hn_le_2σ),
        ← withDensity_apply _ (isClosed_closedBall.measurableSet.prod
          isClosed_closedBall.measurableSet)]
    refine Filter.mem_of_superset
      (ball_mem_nhds x₀ (by positivity : 0 < 1 / (((n : ℝ) + (K : ℝ)) + 1))) fun x hx ↦ ?_
    have hsub_x : closedBall x σ ⊆ closedBall x₀ (σ + 1 / (((n : ℝ) + (K : ℝ)) + 1)) := by
      intro z hz
      rw [mem_closedBall] at hz ⊢
      rw [mem_ball] at hx
      linarith [dist_triangle z x x₀]
    have hfin_n : μ (closedBall x₀ (σ + 1 / (((n : ℝ) + (K : ℝ)) + 1))) ≠ ⊤ :=
      ((measure_mono (closedBall_subset_closedBall hn_le_2σ)).trans_lt hB₀_fin.lt_top).ne
    exact (lintegral_mono' (restrict_prod_mono μ hsub_x hfin_n) le_rfl).trans_lt hFn_lt
  have hF₂_usc : ∀ x₀ ∈ U, UpperSemicontinuousAt (fun x ↦ F₂ (closedBall x σ)) x₀ := by
    intro x₀ hx₀
    refine upperSemicontinuousAt_closedBall
      (fun _ _ _ _ _ _ hsub ↦ measure_mono hsub) hσ ?_
    let b : ℕ → Set X := fun n ↦ closedBall x₀ (σ + 1 / (((n : ℝ) + (K : ℝ)) + 1))
    have hb_anti : Antitone b := fun m n hmn ↦ by
      refine closedBall_subset_closedBall ?_
      gcongr
    have hb_meas : ∀ n, NullMeasurableSet (b n) μ := fun _ ↦
      isClosed_closedBall.measurableSet.nullMeasurableSet
    have hball_2σ_Ω : closedBall x₀ (2 * σ) ⊆ Ω :=
      (closedBall_subset_closedBall h2σ_rm.le).trans (hU_balls x₀ hx₀)
    have hb_fin : ∃ n, μ (b n) ≠ ⊤ := by
      refine ⟨0, ?_⟩
      have hle : μ (b 0) ≤ μ (closedBall x₀ (2 * σ)) :=
        measure_mono (closedBall_subset_closedBall hr₀_le)
      exact (hle.trans_lt ((hμ_upp x₀ (hU_Ω hx₀) (by positivity) h2σ_R₀ hball_2σ_Ω).trans_lt
        ENNReal.ofReal_lt_top)).ne
    refine tendsto_monotone_nhdsGT_of_iInf_shift
      (fun r₁ r₂ hr₁₂ ↦ measure_mono (closedBall_subset_closedBall hr₁₂)) σ K ?_
    change (⨅ n : ℕ, μ (b n)) ≤ μ (closedBall x₀ σ)
    rw [← iInter_closedBall_add_inv_nat_shift x₀ σ K, hb_anti.measure_iInter hb_meas hb_fin]
  have hF₁_meas : Measurable (U.indicator (fun x ↦ F₁ (closedBall x σ))) :=
    measurable_indicator_of_upperSemicontinuousAt hU hF₁_usc
  have hF₂_meas : Measurable (U.indicator (fun x ↦ F₂ (closedBall x σ))) :=
    measurable_indicator_of_upperSemicontinuousAt hU hF₂_usc
  have heq : U.indicator (fun x : X ↦
      ⨍⁻ y in closedBall x σ, ⨍⁻ z in closedBall x σ, W (z, y) ∂μ ∂μ) =
      fun x ↦ (U.indicator (fun x' ↦ F₁ (closedBall x' σ)) x) /
        ((U.indicator (fun x' ↦ F₂ (closedBall x' σ)) x) ^ 2) := by
    ext x
    by_cases hx : x ∈ U
    · simp only [hx, indicator_of_mem]
      have hBΩ : closedBall x σ ⊆ Ω :=
        (closedBall_subset_closedBall (by linarith : σ ≤ r_m)).trans (hU_balls x hx)
      have hB_fin : μ (closedBall x σ) ≠ ⊤ :=
        ((hμ_upp x (hU_Ω hx) hσ (by linarith) hBΩ).trans_lt ENNReal.ofReal_lt_top).ne
      exact double_setLAverage_swap_eq_div_sq hB_fin (hW_meas x (hU_Ω hx) hσ hBΩ)
    · simp [hx]
  rw [heq]
  exact hF₁_meas.div (hF₂_meas.pow_const 2)

private lemma measurable_indicator_liminf_double_laverage {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {Ω : Set X} (hΩ : IsOpen Ω)
    {s : ℝ} {μ : Measure X} (hμ : IsLocalAhlforsRegularOn s μ Ω)
    {ε : ℕ → ℝ} (η : ℕ → ℝ) (hε_pos : ∀ n, 0 < ε n) (hε_tend : Tendsto ε atTop (𝓝 0))
    {W : X × X → ℝ≥0∞}
    (hW_meas : ∀ x ∈ Ω, ∀ {r : ℝ}, 0 < r → closedBall x r ⊆ Ω →
      AEMeasurable W ((μ.restrict (closedBall x r)).prod (μ.restrict (closedBall x r))))
    (hW_fin : ∀ x ∈ Ω, ∀ {r : ℝ}, 0 < r → closedBall x r ⊆ Ω →
      ∫⁻ p, W p ∂((μ.restrict (closedBall x r)).prod (μ.restrict (closedBall x r))) < ⊤) :
    Measurable (Ω.indicator (fun x : X ↦ liminf (fun n ↦
      ENNReal.ofReal (η n) *
        ⨍⁻ y in closedBall x (ε n / 2), ⨍⁻ z in closedBall x (ε n / 2), W (z, y) ∂μ ∂μ)
      atTop)) := by
  obtain ⟨_, _, C, R₀, _, _, hR₀, hμ_reg⟩ := isLocalAhlforsRegularOn_iff.mp hμ
  let f_seq : ℕ → X → ℝ≥0∞ := fun n x ↦
    ENNReal.ofReal (η n) *
      ⨍⁻ y in closedBall x (ε n / 2), ⨍⁻ z in closedBall x (ε n / 2), W (z, y) ∂μ ∂μ
  let F : X → ℝ≥0∞ := fun x ↦ liminf (fun n ↦ f_seq n x) atTop
  let r_m : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  let V : ℕ → Set X := fun m ↦ interior {x : X | closedBall x (r_m m) ⊆ Ω}
  have hr_m_pos : ∀ m, 0 < r_m m := fun m ↦ by dsimp [r_m]; positivity
  have hV_open : ∀ m, IsOpen (V m) := fun _ ↦ isOpen_interior
  have hV_balls : ∀ m, ∀ x ∈ V m, closedBall x (r_m m) ⊆ Ω := fun m x hx ↦ interior_subset hx
  have hV_union : (⋃ m : ℕ, V m) = Ω := by
    ext x
    simp only [mem_iUnion]
    refine ⟨fun ⟨m, hm⟩ ↦ hV_balls m x hm (mem_closedBall_self (hr_m_pos m).le), fun hxΩ ↦ ?_⟩
    obtain ⟨δ, hδ_pos, hball_δ⟩ := Metric.isOpen_iff.mp hΩ x hxΩ
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hδ_pos)
    refine ⟨m, mem_interior.mpr ⟨ball x (r_m m), ?_, isOpen_ball, mem_ball_self (hr_m_pos m)⟩⟩
    intro y hy z hz
    apply hball_δ
    rw [mem_ball] at hy ⊢
    rw [mem_closedBall] at hz
    have h2 : 2 * r_m m < δ := by dsimp [r_m]; linarith
    linarith [dist_triangle z y x]
  have hV_meas_F : ∀ m : ℕ, Measurable ((V m).indicator F) := by
    intro m
    let τ : ℝ := min (r_m m / 2) (R₀ / 2)
    have hτ_pos : 0 < τ := lt_min (half_pos (hr_m_pos m)) (half_pos hR₀)
    have hev : ∀ᶠ n in atTop, ε n < τ := hε_tend.eventually (Iio_mem_nhds hτ_pos)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    have hind_eq : (V m).indicator F =
        fun x ↦ liminf (fun k : ℕ ↦ (V m).indicator (f_seq (k + N)) x) atTop := by
      ext x
      by_cases hx : x ∈ V m
      · simp only [hx, indicator_of_mem, F]
        exact (Filter.liminf_nat_add (fun n ↦ f_seq n x) N).symm
      · simp [hx]
    rw [hind_eq]
    refine Measurable.liminf fun k ↦ ?_
    have hεk_lt : ε (k + N) < τ := hN (k + N) (Nat.le_add_left N k)
    have hσ_pos : 0 < ε (k + N) / 2 := half_pos (hε_pos (k + N))
    have h2σ_rm : 2 * (ε (k + N) / 2) < r_m m := by
      have : ε (k + N) < r_m m / 2 := hεk_lt.trans_le (min_le_left _ _)
      linarith [hr_m_pos m]
    have h2σ_R₀ : 2 * (ε (k + N) / 2) < R₀ := by
      have : ε (k + N) < R₀ / 2 := hεk_lt.trans_le (min_le_right _ _)
      linarith
    have havg_meas : Measurable ((V m).indicator (fun x : X ↦
        ⨍⁻ y in closedBall x (ε (k + N) / 2),
          ⨍⁻ z in closedBall x (ε (k + N) / 2), W (z, y) ∂μ ∂μ)) :=
      measurable_indicator_double_laverage_on_open (hV_open m) (hr_m_pos m) (hV_balls m)
        (fun x hx {r} hr hrR hsub ↦ (hμ_reg x hx hr hrR hsub).2)
        hW_meas hW_fin hσ_pos h2σ_rm h2σ_R₀
    have hmul_eq : (V m).indicator (f_seq (k + N)) = fun x ↦
        ENNReal.ofReal (η (k + N)) * (V m).indicator (fun x' : X ↦
          ⨍⁻ y in closedBall x' (ε (k + N) / 2),
            ⨍⁻ z in closedBall x' (ε (k + N) / 2), W (z, y) ∂μ ∂μ) x := by
      ext x
      by_cases hx : x ∈ V m <;> simp [hx, f_seq]
    rw [hmul_eq]
    exact havg_meas.const_mul _
  have hΩ_eq_iSup : Ω.indicator F = fun x ↦ ⨆ m : ℕ, (V m).indicator F x := by
    ext x
    by_cases hxΩ : x ∈ Ω
    · obtain ⟨m₀, hm₀⟩ := mem_iUnion.mp (hV_union.symm ▸ hxΩ)
      simp only [hxΩ, indicator_of_mem]
      refine le_antisymm ?_ ?_
      · have h_m₀ : F x = (V m₀).indicator F x := (indicator_of_mem hm₀ F).symm
        exact h_m₀ ▸ le_iSup (fun m ↦ (V m).indicator F x) m₀
      · exact iSup_le fun m ↦ indicator_le_self _ _ x
    · have hnot : ∀ m, x ∉ V m := fun m hm ↦ hxΩ (hV_union ▸ mem_iUnion.mpr ⟨m, hm⟩)
      simp [hxΩ, hnot]
  rw [hΩ_eq_iSup]
  exact Measurable.iSup hV_meas_F

private lemma eventually_double_laverage_le_density_ratio {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {Ω : Set X} (hΩ : IsOpen Ω)
    {s c C R₀ : ℝ} (hs : 0 < s) (hc : 0 < c) (hC : 0 < C) (hR₀ : 0 < R₀)
    {μ : Measure X}
    (hμ_reg : ∀ x ∈ Ω, ∀ {r : ℝ}, 0 < r → r < R₀ → closedBall x r ⊆ Ω →
      ENNReal.ofReal (c * r ^ s) ≤ μ (closedBall x r) ∧
        μ (closedBall x r) ≤ ENNReal.ofReal (C * r ^ s))
    {ε η : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hη_pos : ∀ n, 0 < η n)
    (hε_tend : Tendsto ε atTop (𝓝 0)) (W : X × X → ℝ≥0∞)
    {ζ : Set X → ℝ≥0∞} {I : ℝ≥0∞} {lam lam' : ℝ≥0} {γ γ' : ℝ≥0∞}
    (hζ : IsCaratheodoryAdmissible ζ I lam γ) (hζ' : IsCenterShiftComparable ζ lam' γ')
    {x : X} (hxΩ : x ∈ Ω) :
    let H : ℕ → X → ℝ≥0∞ := fun n y ↦
      (ζ (closedBall y (ε n)) / ENNReal.ofReal (ε n) ^ s) *
        (⨍⁻ z in closedBall y (ε n), Ω.indicator (fun z' ↦ W (z', y)) z ∂μ)
    let μ_seq : ℕ → Measure X := fun n ↦ μ.withDensity (fun y ↦ ENNReal.ofReal (η n) * H n y)
    let c'_val : ℝ := c ^ 2 / ((lam' : ℝ) * C * 2 ^ (2 * s))
    ∀ᶠ n in atTop,
      ENNReal.ofReal c'_val *
        (ENNReal.ofReal (η n) *
          ⨍⁻ y in closedBall x (ε n / 2), ⨍⁻ z in closedBall x (ε n / 2), W (z, y) ∂μ ∂μ) ≤
        μ_seq n (closedBall x (ε n)) / ζ (closedBall x (ε n)) := by
  intro H μ_seq c'_val
  obtain ⟨hI, _, _, hζ_pos_fin, _⟩ := isCaratheodoryAdmissible_iff.mp hζ
  obtain ⟨hlam', hγ', hζ_shift⟩ := isCenterShiftComparable_iff.mp hζ'
  obtain ⟨δx, hδx_pos, hball_δx⟩ := Metric.isOpen_iff.mp hΩ x hxΩ
  have hev_δx : ∀ᶠ n in atTop, (3 / 2 : ℝ) * ε n < δx := by
    have ht : Tendsto (fun n ↦ (3 / 2 : ℝ) * ε n) atTop (𝓝 0) := by
      simpa using hε_tend.const_mul (3 / 2 : ℝ)
    exact ht.eventually (Iio_mem_nhds hδx_pos)
  have hev_R₀ : ∀ᶠ n in atTop, ε n < R₀ := hε_tend.eventually (Iio_mem_nhds hR₀)
  have htend_enn : Tendsto (fun n ↦ ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal hε_tend
  have hev_I : ∀ᶠ n in atTop, ENNReal.ofReal (ε n) < I :=
    htend_enn.eventually (Iio_mem_nhds hI)
  have hev_γ' : ∀ᶠ n in atTop, ENNReal.ofReal (ε n) < γ' :=
    htend_enn.eventually (Iio_mem_nhds hγ')
  filter_upwards [hev_δx, hev_R₀, hev_I, hev_γ'] with n hn_δx hn_R₀ hn_I hn_γ'
  have hεn : 0 < ε n := hε_pos n
  have hηn : 0 < η n := hη_pos n
  have hεn_half : 0 < ε n / 2 := half_pos hεn
  have hball_32_Ω : closedBall x ((3 / 2 : ℝ) * ε n) ⊆ Ω :=
    (closedBall_subset_ball hn_δx).trans hball_δx
  have hball_half_Ω : closedBall x (ε n / 2) ⊆ Ω :=
    (closedBall_subset_closedBall (by linarith)).trans hball_32_Ω
  have hBx_reg := hμ_reg x hxΩ hεn_half (by linarith) hball_half_Ω
  have hBx_pos : 0 < μ (closedBall x (ε n / 2)) :=
    (ENNReal.ofReal_pos.mpr (mul_pos hc (Real.rpow_pos_of_pos hεn_half s))).trans_le hBx_reg.1
  have hBx_lt_top : μ (closedBall x (ε n / 2)) < ⊤ :=
    hBx_reg.2.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨hζx_pos, hζx_lt_top⟩ := hζ_pos_fin x hεn hn_I
  have hlam'_pos_real : (0 : ℝ) < (lam' : ℝ) := NNReal.coe_pos.mpr hlam'
  have h2s_pos : (0 : ℝ) < 2 ^ s := Real.rpow_pos_of_pos zero_lt_two s
  have hc'_pos : 0 < c'_val := by
    dsimp [c'_val]
    positivity
  -- Step 1: lower bound on `(ENNReal.ofReal (ε n) ^ s)⁻¹`
  have hinv_eps_s : ENNReal.ofReal (c / 2 ^ s) * (μ (closedBall x (ε n / 2)))⁻¹ ≤
      (ENNReal.ofReal (ε n) ^ s)⁻¹ := by
    have h1 : ENNReal.ofReal (c / 2 ^ s) * ENNReal.ofReal (ε n) ^ s ≤
        μ (closedBall x (ε n / 2)) := by
      rw [ENNReal.ofReal_rpow_of_pos hεn, ← ENNReal.ofReal_mul (by positivity)]
      have heq : c / 2 ^ s * ε n ^ s = c * (ε n / 2) ^ s := by
        rw [Real.div_rpow hεn.le zero_le_two]
        ring
      rw [heq]
      exact hBx_reg.1
    have h_eps_ne0 : ENNReal.ofReal (ε n) ^ s ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hεn) ENNReal.ofReal_ne_top).ne'
    have h_eps_netop : ENNReal.ofReal (ε n) ^ s ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofReal_ne_top
    rw [← ENNReal.mul_le_mul_iff_left h_eps_ne0 h_eps_netop,
      ENNReal.inv_mul_cancel h_eps_ne0 h_eps_netop]
    calc
      ENNReal.ofReal (c / 2 ^ s) * (μ (closedBall x (ε n / 2)))⁻¹ * ENNReal.ofReal (ε n) ^ s
          = (ENNReal.ofReal (c / 2 ^ s) * ENNReal.ofReal (ε n) ^ s) *
              (μ (closedBall x (ε n / 2)))⁻¹ := by ring
      _ ≤ μ (closedBall x (ε n / 2)) * (μ (closedBall x (ε n / 2)))⁻¹ := by gcongr
      _ = 1 := ENNReal.mul_inv_cancel hBx_pos.ne' hBx_lt_top.ne
  -- Step 2: pointwise bound on `H n y` for `y ∈ closedBall x (ε n / 2)`
  have hpt_H : ∀ y ∈ closedBall x (ε n / 2),
      ζ (closedBall x (ε n)) * ENNReal.ofReal c'_val * (μ (closedBall x (ε n / 2)))⁻¹ *
          (⨍⁻ z in closedBall x (ε n / 2), W (z, y) ∂μ) ≤ H n y := by
    intro y hy
    have hyΩ : y ∈ Ω := hball_half_Ω hy
    have hBy_sub_32 : closedBall y (ε n) ⊆ closedBall x ((3 / 2 : ℝ) * ε n) := by
      intro z hz
      rw [mem_closedBall] at hy hz ⊢
      linarith [dist_triangle z y x]
    have hBy_Ω : closedBall y (ε n) ⊆ Ω := hBy_sub_32.trans hball_32_Ω
    have hBx_sub_By : closedBall x (ε n / 2) ⊆ closedBall y (ε n) := by
      intro z hz
      rw [mem_closedBall] at hy hz ⊢
      have hyx : dist x y = dist y x := dist_comm x y
      linarith [dist_triangle z x y]
    have hBy_reg := hμ_reg y hyΩ hεn hn_R₀ hBy_Ω
    have hBy_pos : 0 < μ (closedBall y (ε n)) :=
      (ENNReal.ofReal_pos.mpr (mul_pos hc (Real.rpow_pos_of_pos hεn s))).trans_le hBy_reg.1
    have hBy_lt_top : μ (closedBall y (ε n)) < ⊤ :=
      hBy_reg.2.trans_lt ENNReal.ofReal_lt_top
    have hinv_By : ENNReal.ofReal (c / (C * 2 ^ s)) * (μ (closedBall x (ε n / 2)))⁻¹ ≤
        (μ (closedBall y (ε n)))⁻¹ := by
      have hratio : μ (closedBall y (ε n)) ≤
          ENNReal.ofReal (C * 2 ^ s / c) * μ (closedBall x (ε n / 2)) := by
        calc
          μ (closedBall y (ε n)) ≤ ENNReal.ofReal (C * ε n ^ s) := hBy_reg.2
          _ = ENNReal.ofReal ((C * 2 ^ s / c) * (c * (ε n / 2) ^ s)) := by
              congr 1
              rw [Real.div_rpow hεn.le zero_le_two]
              field_simp [hc.ne', h2s_pos.ne']
          _ = ENNReal.ofReal (C * 2 ^ s / c) * ENNReal.ofReal (c * (ε n / 2) ^ s) :=
              ENNReal.ofReal_mul (by positivity)
          _ ≤ ENNReal.ofReal (C * 2 ^ s / c) * μ (closedBall x (ε n / 2)) :=
              mul_le_mul_right hBx_reg.1 _
      rw [← ENNReal.mul_le_mul_iff_left hBy_pos.ne' hBy_lt_top.ne,
        ENNReal.inv_mul_cancel hBy_pos.ne' hBy_lt_top.ne]
      calc
        ENNReal.ofReal (c / (C * 2 ^ s)) * (μ (closedBall x (ε n / 2)))⁻¹ *
            μ (closedBall y (ε n))
            ≤ ENNReal.ofReal (c / (C * 2 ^ s)) * (μ (closedBall x (ε n / 2)))⁻¹ *
                (ENNReal.ofReal (C * 2 ^ s / c) * μ (closedBall x (ε n / 2))) :=
              mul_le_mul_right hratio _
        _ = (ENNReal.ofReal (c / (C * 2 ^ s)) * ENNReal.ofReal (C * 2 ^ s / c)) *
              ((μ (closedBall x (ε n / 2)))⁻¹ * μ (closedBall x (ε n / 2))) := by ring
        _ = 1 := by
            rw [ENNReal.inv_mul_cancel hBx_pos.ne' hBx_lt_top.ne, mul_one,
              ← ENNReal.ofReal_mul (by positivity)]
            have hcancel : c / (C * 2 ^ s) * (C * 2 ^ s / c) = 1 := by
              field_simp [hc.ne', hC.ne', h2s_pos.ne']
            rw [hcancel, ENNReal.ofReal_one]
    have hζ_lb : ((lam' : ℝ≥0∞)⁻¹ * ζ (closedBall x (ε n))) ≤ ζ (closedBall y (ε n)) := by
      have hsh := hζ_shift x hεn hn_γ' y hy
      have hlam'_ne0 : (lam' : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hlam'.ne'
      rw [← ENNReal.mul_le_mul_iff_right hlam'_ne0 ENNReal.coe_ne_top, ← mul_assoc,
        ENNReal.mul_inv_cancel hlam'_ne0 ENNReal.coe_ne_top, one_mul]
      exact hsh
    have havg_lb : ENNReal.ofReal (c / (C * 2 ^ s)) *
        (⨍⁻ z in closedBall x (ε n / 2), W (z, y) ∂μ) ≤
        ⨍⁻ z in closedBall y (ε n), Ω.indicator (fun z' ↦ W (z', y)) z ∂μ := by
      simp only [setLAverage_eq, ENNReal.div_eq_inv_mul]
      have hind_eq : ∫⁻ z in closedBall y (ε n), Ω.indicator (fun z' ↦ W (z', y)) z ∂μ =
          ∫⁻ z in closedBall y (ε n), W (z, y) ∂μ :=
        setLIntegral_congr_fun isClosed_closedBall.measurableSet fun z hz ↦
          indicator_of_mem (hBy_Ω hz) _
      rw [hind_eq, ← mul_assoc]
      exact mul_le_mul' hinv_By (lintegral_mono_set hBx_sub_By)
    have hconst_eq : (lam' : ℝ≥0∞)⁻¹ * ENNReal.ofReal (c / 2 ^ s) *
        ENNReal.ofReal (c / (C * 2 ^ s)) = ENNReal.ofReal c'_val := by
      have hlam_inv : (lam' : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((lam' : ℝ)⁻¹) := by
        rw [ENNReal.ofReal_inv_of_pos hlam'_pos_real, ENNReal.ofReal_coe_nnreal]
      rw [hlam_inv, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [c'_val]
      have h2pow : (2 : ℝ) ^ (2 * s) = 2 ^ s * 2 ^ s := by
        rw [two_mul, Real.rpow_add zero_lt_two]
      rw [h2pow]
      field_simp [hlam'_pos_real.ne', hC.ne', h2s_pos.ne']
    dsimp only [H]
    rw [ENNReal.div_eq_inv_mul]
    calc
      ζ (closedBall x (ε n)) * ENNReal.ofReal c'_val * (μ (closedBall x (ε n / 2)))⁻¹ *
          (⨍⁻ z in closedBall x (ε n / 2), W (z, y) ∂μ)
          = ((ENNReal.ofReal (c / 2 ^ s) * (μ (closedBall x (ε n / 2)))⁻¹) *
              ((lam' : ℝ≥0∞)⁻¹ * ζ (closedBall x (ε n)))) *
              (ENNReal.ofReal (c / (C * 2 ^ s)) *
                (⨍⁻ z in closedBall x (ε n / 2), W (z, y) ∂μ)) := by
            rw [← hconst_eq]
            ring
      _ ≤ ((ENNReal.ofReal (ε n) ^ s)⁻¹ * ζ (closedBall y (ε n))) *
            (⨍⁻ z in closedBall y (ε n), Ω.indicator (fun z' ↦ W (z', y)) z ∂μ) :=
          mul_le_mul' (mul_le_mul' hinv_eps_s hζ_lb) havg_lb
  -- Step 3: integrate over `y ∈ closedBall x (ε n / 2)` and scale by `ENNReal.ofReal (η n) > 0`
  have hBx_sub_Bε : closedBall x (ε n / 2) ⊆ closedBall x (ε n) :=
    closedBall_subset_closedBall (by linarith)
  have hμ_seq_apply : μ_seq n (closedBall x (ε n)) =
      ∫⁻ y in closedBall x (ε n), ENNReal.ofReal (η n) * H n y ∂μ :=
    withDensity_apply _ isClosed_closedBall.measurableSet
  rw [hμ_seq_apply, ENNReal.le_div_iff_mul_le (Or.inl hζx_pos.ne') (Or.inl hζx_lt_top.ne)]
  have hηn_enn_pos : 0 < ENNReal.ofReal (η n) := ENNReal.ofReal_pos.mpr hηn
  have hcoeff_ne_top : ENNReal.ofReal (η n * c'_val) *
      (ζ (closedBall x (ε n)) * (μ (closedBall x (ε n / 2)))⁻¹) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hζx_lt_top.ne (ENNReal.inv_lt_top.mpr hBx_pos).ne)
  have hη_mul_c' : ENNReal.ofReal (η n) * ENNReal.ofReal c'_val =
      ENNReal.ofReal (η n * c'_val) := (ENNReal.ofReal_mul hηn.le).symm
  calc
    ENNReal.ofReal c'_val *
        (ENNReal.ofReal (η n) *
          ⨍⁻ y in closedBall x (ε n / 2), ⨍⁻ z in closedBall x (ε n / 2), W (z, y) ∂μ ∂μ) *
        ζ (closedBall x (ε n))
        = ((ENNReal.ofReal (η n) * ENNReal.ofReal c'_val) *
            (ζ (closedBall x (ε n)) * (μ (closedBall x (ε n / 2)))⁻¹)) *
            ∫⁻ y in closedBall x (ε n / 2),
              (⨍⁻ z in closedBall x (ε n / 2), W (z, y) ∂μ) ∂μ := by
          simp only [setLAverage_eq, ENNReal.div_eq_inv_mul]
          ring
    _ = (ENNReal.ofReal (η n * c'_val) *
          (ζ (closedBall x (ε n)) * (μ (closedBall x (ε n / 2)))⁻¹)) *
          ∫⁻ y in closedBall x (ε n / 2),
            (⨍⁻ z in closedBall x (ε n / 2), W (z, y) ∂μ) ∂μ := by
          rw [hη_mul_c']
    _ = ∫⁻ y in closedBall x (ε n / 2),
          (ENNReal.ofReal (η n * c'_val) *
            (ζ (closedBall x (ε n)) * (μ (closedBall x (ε n / 2)))⁻¹)) *
            (⨍⁻ z in closedBall x (ε n / 2), W (z, y) ∂μ) ∂μ :=
          (lintegral_const_mul' _ _ hcoeff_ne_top).symm
    _ ≤ ∫⁻ y in closedBall x (ε n / 2), ENNReal.ofReal (η n) * H n y ∂μ := by
          refine setLIntegral_mono' isClosed_closedBall.measurableSet fun y hy ↦ ?_
          rw [← hη_mul_c']
          have hrearr : (ENNReal.ofReal (η n) * ENNReal.ofReal c'_val) *
              (ζ (closedBall x (ε n)) * (μ (closedBall x (ε n / 2)))⁻¹) *
              (⨍⁻ z in closedBall x (ε n / 2), W (z, y) ∂μ) =
              ENNReal.ofReal (η n) * (ζ (closedBall x (ε n)) * ENNReal.ofReal c'_val *
                (μ (closedBall x (ε n / 2)))⁻¹ *
                (⨍⁻ z in closedBall x (ε n / 2), W (z, y) ∂μ)) := by ring
          rw [hrearr, ENNReal.mul_le_mul_iff_right hηn_enn_pos.ne' ENNReal.ofReal_ne_top]
          exact hpt_H y hy
    _ ≤ ∫⁻ y in closedBall x (ε n), ENNReal.ofReal (η n) * H n y ∂μ :=
          lintegral_mono_set hBx_sub_Bε

private lemma tendsto_nhds_zero_of_limsup_eq_zero {u : ℕ → ℝ≥0∞} (h : limsup u atTop = 0) :
    Tendsto u atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ absurd ha (not_lt_of_ge zero_le), fun b hb ↦ ?_⟩
  rw [← h] at hb
  exact Filter.eventually_lt_of_limsup_lt hb

/-- Part 1 of the abstract double-average Carathéodory theorem: if `Ω ⊆ X` is open, `μ` is locally
Ahlfors `s`-regular on `Ω`, and `ζ` is Carathéodory admissible and center-shift comparable, then
there exists `C_const > 0` depending only on `(ζ, μ)` such that for all positive sequences `ε_n → 0`
and `η_n > 0` and all locally integrable `W : X × X → ℝ≥0∞` on `Ω × Ω`, `C_const` times the
`caratheodoryMeasure ζ`-integral over `Ω` of `liminf_{n → ∞} η_n ⨍⁻_{B_{ε_n/2}(x)}
⨍⁻_{B_{ε_n/2}(x)} W(z, y)` is at most `liminf_{n → ∞} η_n * besovScaleIntegral μ ζ s Ω W (ε_n)`.
-/
theorem besov_double_laverage_part1 {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {Ω : Set X} (hΩ : IsOpen Ω) {s : ℝ} {μ : Measure X}
    (hμ : IsLocalAhlforsRegularOn s μ Ω)
    {ζ : Set X → ℝ≥0∞} {I : ℝ≥0∞} {lam lam' : ℝ≥0} {γ γ' : ℝ≥0∞}
    (hζ : IsCaratheodoryAdmissible ζ I lam γ) (hζ' : IsCenterShiftComparable ζ lam' γ') :
    ∃ C_const : ℝ≥0, 0 < C_const ∧
      ∀ {ε η : ℕ → ℝ}, (∀ n, 0 < ε n) → (∀ n, 0 < η n) → Tendsto ε atTop (𝓝 0) →
        ∀ {W : X × X → ℝ≥0∞},
          (∀ x ∈ Ω, ∀ {r : ℝ}, 0 < r → closedBall x r ⊆ Ω →
            AEMeasurable W ((μ.restrict (closedBall x r)).prod (μ.restrict (closedBall x r)))) →
          (∀ x ∈ Ω, ∀ {r : ℝ}, 0 < r → closedBall x r ⊆ Ω →
            ∫⁻ p, W p ∂((μ.restrict (closedBall x r)).prod (μ.restrict (closedBall x r))) < ⊤) →
          (C_const : ℝ≥0∞) * ∫⁻ x in Ω,
            liminf (fun n ↦ ENNReal.ofReal (η n) *
              ⨍⁻ y in closedBall x (ε n / 2),
                ⨍⁻ z in closedBall x (ε n / 2), W (z, y) ∂μ ∂μ) atTop
              ∂(caratheodoryMeasure ζ) ≤
            liminf (fun n ↦ ENNReal.ofReal (η n) * besovScaleIntegral μ ζ s Ω W (ε n)) atTop := by
  obtain ⟨hs, c, C, R₀, hc, hC, hR₀, hμ_reg⟩ := isLocalAhlforsRegularOn_iff.mp hμ
  obtain ⟨_, hlam, _, _, _⟩ := isCaratheodoryAdmissible_iff.mp hζ
  obtain ⟨hlam', _, _⟩ := isCenterShiftComparable_iff.mp hζ'
  let c'_val : ℝ := c ^ 2 / ((lam' : ℝ) * C * 2 ^ (2 * s))
  have hlam'_real : (0 : ℝ) < (lam' : ℝ) := NNReal.coe_pos.mpr hlam'
  have hc'_pos : 0 < c'_val := by
    dsimp [c'_val]
    positivity
  let C' : ℝ≥0 := ⟨c'_val, hc'_pos.le⟩
  have hC'_pos : 0 < C' := hc'_pos
  let C_const : ℝ≥0 := C' / lam
  have hC_const_pos : 0 < C_const := div_pos hC'_pos hlam
  refine ⟨C_const, hC_const_pos, ?_⟩
  intro ε η hε_pos hη_pos hε_tend W hW_meas hW_fin
  let H : ℕ → X → ℝ≥0∞ := fun n y ↦
    (ζ (closedBall y (ε n)) / ENNReal.ofReal (ε n) ^ s) *
      (⨍⁻ z in closedBall y (ε n), Ω.indicator (fun z' ↦ W (z', y)) z ∂μ)
  let μ_seq : ℕ → Measure X := fun n ↦ μ.withDensity (fun y ↦ ENNReal.ofReal (η n) * H n y)
  have hμ_seq_Ω : ∀ n, μ_seq n Ω = ENNReal.ofReal (η n) * besovScaleIntegral μ ζ s Ω W (ε n) := by
    intro n
    dsimp only [μ_seq]
    rw [withDensity_apply _ hΩ.measurableSet,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rfl
  let F : X → ℝ≥0∞ := fun x ↦ liminf (fun n ↦ ENNReal.ofReal (η n) *
    ⨍⁻ y in closedBall x (ε n / 2), ⨍⁻ z in closedBall x (ε n / 2), W (z, y) ∂μ ∂μ) atTop
  let g : X → ℝ≥0∞ := fun x ↦ (C' : ℝ≥0∞) * F x
  have hF_ind_meas : Measurable (Ω.indicator F) :=
    measurable_indicator_liminf_double_laverage hΩ hμ η hε_pos hε_tend hW_meas hW_fin
  have hF_aemeas : AEMeasurable F ((caratheodoryMeasure ζ).restrict Ω) := by
    refine hF_ind_meas.aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    exact indicator_of_mem hx F
  have hg_aemeas : AEMeasurable g ((caratheodoryMeasure ζ).restrict Ω) :=
    hF_aemeas.const_mul _
  have hr_pos : ∀ n, 0 < 2 * ε n := fun n ↦ mul_pos zero_lt_two (hε_pos n)
  have hr_tend : Tendsto (fun n ↦ 2 * ε n) atTop (𝓝 0) := by
    simpa using hε_tend.const_mul 2
  have hbound : ∀ x ∈ Ω \ (∅ : Set X), g x ≤ liminf (fun n ↦
      ⨆ (ρ : ℝ) (_ : 0 < ρ ∧ ρ < 2 * ε n),
        μ_seq n (closedBall x ρ) / ζ (closedBall x ρ)) atTop := by
    rintro x ⟨hxΩ, -⟩
    have hev := eventually_double_laverage_le_density_ratio hΩ hs hc hC hR₀ hμ_reg hε_pos hη_pos
      hε_tend W hζ hζ' hxΩ
    have hC'_coe : ENNReal.ofReal c'_val = (C' : ℝ≥0∞) :=
      ENNReal.ofReal_eq_coe_nnreal hc'_pos.le
    calc
      g x = liminf (fun n ↦ (C' : ℝ≥0∞) * (ENNReal.ofReal (η n) *
              ⨍⁻ y in closedBall x (ε n / 2),
                ⨍⁻ z in closedBall x (ε n / 2), W (z, y) ∂μ ∂μ)) atTop :=
            (ENNReal.liminf_const_mul_of_ne_top ENNReal.coe_ne_top).symm
      _ ≤ liminf (fun n ↦ ⨆ (ρ : ℝ) (_ : 0 < ρ ∧ ρ < 2 * ε n),
            μ_seq n (closedBall x ρ) / ζ (closedBall x ρ)) atTop := by
          refine liminf_le_liminf ?_
          filter_upwards [hev] with n hn
          rw [hC'_coe] at hn
          refine hn.trans ?_
          exact le_iSup₂_of_le (ε n) ⟨hε_pos n, by linarith [hε_pos n]⟩ le_rfl
  have hmain := setLIntegral_caratheodoryMeasure_le_liminf μ_seq hζ hr_pos hr_tend hΩ
    measure_empty hg_aemeas hbound
  simp_rw [hμ_seq_Ω] at hmain
  have hlint_g : ∫⁻ x in Ω, g x ∂(caratheodoryMeasure ζ) =
      (C' : ℝ≥0∞) * ∫⁻ x in Ω, F x ∂(caratheodoryMeasure ζ) :=
    lintegral_const_mul' _ _ ENNReal.coe_ne_top
  rw [hlint_g] at hmain
  have hlam0 : (lam : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hlam.ne'
  rw [← ENNReal.mul_le_mul_iff_right hlam0 ENNReal.coe_ne_top, ← mul_assoc]
  have hmul_cancel : (lam : ℝ≥0∞) * (C_const : ℝ≥0∞) = (C' : ℝ≥0∞) := by
    dsimp [C_const]
    rw [← ENNReal.coe_mul, mul_div_cancel₀ _ hlam.ne']
  rw [hmul_cancel]
  exact hmain

/-- Part 2 of the abstract double-average Carathéodory theorem: if the lower limit of the weighted
scale integrals `η_n * besovScaleIntegral μ ζ s Ω W (ε_n)` is finite, then the set `D ⊆ Ω` where
`liminf_{n → ∞} η_n ⨍⁻_{B_{ε_n/2}(x)} ⨍⁻_{B_{ε_n/2}(x)} W(z, y) > 0` is a countable union of sets
of finite `caratheodoryMeasure ζ`-measure (hence `SigmaFinite`), and the `liminf` vanishes on
`Ω \ D`. -/
theorem besov_double_laverage_part2 {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {Ω : Set X} (hΩ : IsOpen Ω) {s : ℝ} {μ : Measure X}
    (hμ : IsLocalAhlforsRegularOn s μ Ω) {ε η : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n)
    (hη_pos : ∀ n, 0 < η n) (hε_tend : Tendsto ε atTop (𝓝 0)) {W : X × X → ℝ≥0∞}
    (hW_meas : ∀ x ∈ Ω, ∀ {r : ℝ}, 0 < r → closedBall x r ⊆ Ω →
      AEMeasurable W ((μ.restrict (closedBall x r)).prod (μ.restrict (closedBall x r))))
    (hW_fin : ∀ x ∈ Ω, ∀ {r : ℝ}, 0 < r → closedBall x r ⊆ Ω →
      ∫⁻ p, W p ∂((μ.restrict (closedBall x r)).prod (μ.restrict (closedBall x r))) < ⊤)
    {ζ : Set X → ℝ≥0∞} {I : ℝ≥0∞} {lam lam' : ℝ≥0} {γ γ' : ℝ≥0∞}
    (hζ : IsCaratheodoryAdmissible ζ I lam γ) (hζ' : IsCenterShiftComparable ζ lam' γ')
    (hfin : liminf (fun n ↦ ENNReal.ofReal (η n) * besovScaleIntegral μ ζ s Ω W (ε n))
      atTop < ⊤) :
    let D : Set X := {x ∈ Ω | 0 < liminf (fun n ↦ ENNReal.ofReal (η n) *
      ⨍⁻ y in closedBall x (ε n / 2),
        ⨍⁻ z in closedBall x (ε n / 2), W (z, y) ∂μ ∂μ) atTop}
    (∃ E : ℕ → Set X, D = ⋃ l, E l ∧ ∀ l, caratheodoryMeasure ζ (E l) < ⊤) ∧
      SigmaFinite ((caratheodoryMeasure ζ).restrict D) ∧
      ∀ x ∈ Ω \ D, liminf (fun n ↦ ENNReal.ofReal (η n) *
        ⨍⁻ y in closedBall x (ε n / 2),
          ⨍⁻ z in closedBall x (ε n / 2), W (z, y) ∂μ ∂μ) atTop = 0 := by
  intro D
  let ψ : Measure X := caratheodoryMeasure ζ
  let F : X → ℝ≥0∞ := fun x ↦ liminf (fun n ↦ ENNReal.ofReal (η n) *
    ⨍⁻ y in closedBall x (ε n / 2), ⨍⁻ z in closedBall x (ε n / 2), W (z, y) ∂μ ∂μ) atTop
  obtain ⟨C_const, hC_pos, hpart1⟩ := besov_double_laverage_part1 hΩ hμ hζ hζ'
  have hmul_lt : (C_const : ℝ≥0∞) * ∫⁻ x in Ω, F x ∂ψ < ⊤ :=
    (hpart1 hε_pos hη_pos hε_tend hW_meas hW_fin).trans_lt hfin
  have hC0 : (C_const : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hC_pos.ne'
  have hJ_lt_top : ∫⁻ x in Ω, F x ∂ψ < ⊤ := by
    by_contra htop
    rw [eq_top_iff.mpr (not_lt.mp htop), ENNReal.mul_top hC0] at hmul_lt
    exact lt_irrefl ⊤ hmul_lt
  have hF_ind_meas : Measurable (Ω.indicator F) :=
    measurable_indicator_liminf_double_laverage hΩ hμ η hε_pos hε_tend hW_meas hW_fin
  let E : ℕ → Set X := fun l ↦ {x ∈ Ω | ((l : ℝ≥0∞) + 1)⁻¹ < F x}
  have hE_eq_ind : ∀ l : ℕ, E l = {x : X | ((l : ℝ≥0∞) + 1)⁻¹ < Ω.indicator F x} := by
    intro l
    ext x
    by_cases hxΩ : x ∈ Ω <;> simp [E, hxΩ]
  have hE_meas : ∀ l : ℕ, MeasurableSet (E l) := by
    intro l
    rw [hE_eq_ind l]
    exact measurableSet_lt measurable_const hF_ind_meas
  have hD_eq : D = ⋃ l : ℕ, E l := by
    ext x
    simp only [D, E, mem_sep_iff, mem_iUnion]
    constructor
    · rintro ⟨hxΩ, hFx⟩
      obtain ⟨l, hl⟩ := ENNReal.exists_nat_gt (ENNReal.inv_lt_top.mpr hFx).ne
      refine ⟨l, hxΩ, ?_⟩
      have hlt' : (F x)⁻¹ < (l : ℝ≥0∞) + 1 :=
        hl.trans_le (le_add_of_nonneg_right zero_le_one)
      simpa only [inv_inv] using ENNReal.inv_lt_inv.mpr hlt'
    · rintro ⟨l, hxΩ, hl⟩
      have hpos_l : (0 : ℝ≥0∞) < ((l : ℝ≥0∞) + 1)⁻¹ :=
        ENNReal.inv_pos.mpr (ENNReal.add_lt_top.mpr
          ⟨ENNReal.natCast_lt_top l, ENNReal.one_lt_top⟩).ne
      exact ⟨hxΩ, hpos_l.trans hl⟩
  have hE_fin : ∀ l : ℕ, ψ (E l) < ⊤ := by
    intro l
    have hpos_l : (0 : ℝ≥0∞) < ((l : ℝ≥0∞) + 1)⁻¹ :=
      ENNReal.inv_pos.mpr (ENNReal.add_lt_top.mpr
        ⟨ENNReal.natCast_lt_top l, ENNReal.one_lt_top⟩).ne
    have hcheb : ((l : ℝ≥0∞) + 1)⁻¹ * ψ (E l) < ⊤ := by
      calc
        ((l : ℝ≥0∞) + 1)⁻¹ * ψ (E l)
            = ∫⁻ _ in E l, ((l : ℝ≥0∞) + 1)⁻¹ ∂ψ := (setLIntegral_const (E l) _).symm
        _ ≤ ∫⁻ x in E l, F x ∂ψ :=
            setLIntegral_mono' (hE_meas l) fun x hx ↦ hx.2.le
        _ ≤ ∫⁻ x in Ω, F x ∂ψ :=
            lintegral_mono_set fun x hx ↦ hx.1
        _ < ⊤ := hJ_lt_top
    by_contra htop
    rw [eq_top_iff.mpr (not_lt.mp htop), ENNReal.mul_top hpos_l.ne'] at hcheb
    exact lt_irrefl ⊤ hcheb
  have hD_meas : MeasurableSet D := by
    rw [hD_eq]
    exact MeasurableSet.iUnion hE_meas
  have hD_sigma : SigmaFinite (ψ.restrict D) := by
    refine ⟨⟨{
      set := fun l ↦ Dᶜ ∪ E l
      set_mem := fun _ ↦ trivial
      finite := fun l ↦ by
        rw [Measure.restrict_apply (hD_meas.compl.union (hE_meas l))]
        have hinter : (Dᶜ ∪ E l) ∩ D = E l := by
          ext x
          have hEl_D : E l ⊆ D := hD_eq ▸ subset_iUnion E l
          by_cases hxE : x ∈ E l
          · simp [hxE, hEl_D hxE]
          · simp [hxE]
        rw [hinter]
        exact hE_fin l
      spanning := by
        ext x
        simp only [mem_iUnion, mem_union, mem_compl_iff, mem_univ, iff_true]
        by_cases hxD : x ∈ D
        · obtain ⟨l, hl⟩ := mem_iUnion.mp (hD_eq ▸ hxD)
          exact ⟨l, Or.inr hl⟩
        · exact ⟨0, Or.inl hxD⟩
    }⟩⟩
  refine ⟨⟨E, hD_eq, hE_fin⟩, hD_sigma, fun x ⟨hxΩ, hxD⟩ ↦ ?_⟩
  have hnot_pos : ¬ (0 < F x) := fun hpos ↦ hxD ⟨hxΩ, hpos⟩
  exact le_antisymm (not_lt.mp hnot_pos) zero_le

/-- Part 3 of the abstract double-average Carathéodory theorem: if the infinite series
`∑' n, η_n * besovScaleIntegral μ ζ s Ω W (ε_n)` converges (`< ⊤`), then the set `A ⊆ Ω` where
`limsup_{n → ∞} η_n ⨍⁻_{B_{ε_n/2}(x)} ⨍⁻_{B_{ε_n/2}(x)} W(z, y) > 0` has zero
`caratheodoryMeasure ζ`-measure, and the weighted double averages tend to `0` at every `x ∈ Ω \ A`
(in particular, `caratheodoryMeasure ζ`-almost everywhere on `Ω`). -/
theorem besov_double_laverage_part3 {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {Ω : Set X} (hΩ : IsOpen Ω) {s : ℝ} {μ : Measure X}
    (hμ : IsLocalAhlforsRegularOn s μ Ω) {ε η : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n)
    (hη_pos : ∀ n, 0 < η n) (hε_tend : Tendsto ε atTop (𝓝 0)) {W : X × X → ℝ≥0∞}
    {ζ : Set X → ℝ≥0∞} {I : ℝ≥0∞} {lam lam' : ℝ≥0} {γ γ' : ℝ≥0∞}
    (hζ : IsCaratheodoryAdmissible ζ I lam γ) (hζ' : IsCenterShiftComparable ζ lam' γ')
    (hsum : (∑' n : ℕ, ENNReal.ofReal (η n) * besovScaleIntegral μ ζ s Ω W (ε n)) < ⊤) :
    let A : Set X := {x ∈ Ω | 0 < limsup (fun n ↦ ENNReal.ofReal (η n) *
      ⨍⁻ y in closedBall x (ε n / 2),
        ⨍⁻ z in closedBall x (ε n / 2), W (z, y) ∂μ ∂μ) atTop}
    caratheodoryMeasure ζ A = 0 ∧
      (∀ x ∈ Ω \ A, Tendsto (fun n ↦ ENNReal.ofReal (η n) *
        ⨍⁻ y in closedBall x (ε n / 2),
          ⨍⁻ z in closedBall x (ε n / 2), W (z, y) ∂μ ∂μ) atTop (𝓝 0)) ∧
      (∀ᵐ x ∂((caratheodoryMeasure ζ).restrict Ω), Tendsto (fun n ↦ ENNReal.ofReal (η n) *
        ⨍⁻ y in closedBall x (ε n / 2),
          ⨍⁻ z in closedBall x (ε n / 2), W (z, y) ∂μ ∂μ) atTop (𝓝 0)) := by
  intro A
  obtain ⟨hs, c, C, R₀, hc, hC, hR₀, hμ_reg⟩ := isLocalAhlforsRegularOn_iff.mp hμ
  obtain ⟨hlam', _, _⟩ := isCenterShiftComparable_iff.mp hζ'
  let c'_val : ℝ := c ^ 2 / ((lam' : ℝ) * C * 2 ^ (2 * s))
  have hlam'_real : (0 : ℝ) < (lam' : ℝ) := NNReal.coe_pos.mpr hlam'
  have hc'_pos : 0 < c'_val := by
    dsimp [c'_val]
    positivity
  let H : ℕ → X → ℝ≥0∞ := fun n y ↦
    (ζ (closedBall y (ε n)) / ENNReal.ofReal (ε n) ^ s) *
      (⨍⁻ z in closedBall y (ε n), Ω.indicator (fun z' ↦ W (z', y)) z ∂μ)
  let μ_seq : ℕ → Measure X := fun n ↦ μ.withDensity (fun y ↦ ENNReal.ofReal (η n) * H n y)
  have hμ_seq_Ω : ∀ n, μ_seq n Ω = ENNReal.ofReal (η n) * besovScaleIntegral μ ζ s Ω W (ε n) := by
    intro n
    dsimp only [μ_seq]
    rw [withDensity_apply _ hΩ.measurableSet,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rfl
  have hsum_μ : (∑' n : ℕ, μ_seq n Ω) < ⊤ := by
    simp_rw [hμ_seq_Ω]
    exact hsum
  have hA_zero : caratheodoryMeasure ζ A = 0 := by
    refine caratheodoryMeasure_eq_zero_of_tsum_lt_top μ_seq hζ hΩ (fun x hx ↦ hx.1) hsum_μ ?_
    rintro x ⟨hxΩ, hx_ls⟩
    have hev := eventually_double_laverage_le_density_ratio hΩ hs hc hC hR₀ hμ_reg hε_pos hη_pos
      hε_tend W hζ hζ' hxΩ
    have hprod_pos : 0 < ENNReal.ofReal c'_val * limsup (fun n ↦ ENNReal.ofReal (η n) *
        ⨍⁻ y in closedBall x (ε n / 2),
          ⨍⁻ z in closedBall x (ε n / 2), W (z, y) ∂μ ∂μ) atTop :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc'_pos).ne' hx_ls.ne'
    refine hprod_pos.trans_le (le_iInf₂ fun δ hδ ↦ ?_)
    have hev_δ : ∀ᶠ n in atTop, ε n < δ := hε_tend.eventually (Iio_mem_nhds hδ)
    rw [← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    refine limsup_le_limsup ?_
    filter_upwards [hev, hev_δ] with n hn hn_δ
    exact hn.trans (le_iSup₂_of_le (ε n) ⟨hε_pos n, hn_δ⟩ le_rfl)
  have htend_sdiff : ∀ x ∈ Ω \ A, Tendsto (fun n ↦ ENNReal.ofReal (η n) *
      ⨍⁻ y in closedBall x (ε n / 2),
        ⨍⁻ z in closedBall x (ε n / 2), W (z, y) ∂μ ∂μ) atTop (𝓝 0) := by
    rintro x ⟨hxΩ, hxA⟩
    have hnot_pos : ¬ (0 < limsup (fun n ↦ ENNReal.ofReal (η n) *
        ⨍⁻ y in closedBall x (ε n / 2),
          ⨍⁻ z in closedBall x (ε n / 2), W (z, y) ∂μ ∂μ) atTop) :=
      fun hpos ↦ hxA ⟨hxΩ, hpos⟩
    exact tendsto_nhds_zero_of_limsup_eq_zero (le_antisymm (not_lt.mp hnot_pos) zero_le)
  refine ⟨hA_zero, htend_sdiff, ?_⟩
  rw [ae_iff, Measure.restrict_apply' hΩ.measurableSet]
  refine measure_mono_null (fun x ⟨hx_not, hxΩ⟩ ↦ ?_) hA_zero
  by_contra hxA
  exact hx_not (htend_sdiff x ⟨hxΩ, hxA⟩)

end BesovDoubleLAverageFramework

/-! ### 3. General Average Lebesgue Points of Besov Functions -/

section BesovGeneralAvgLebesguePoints

/-- Uniform upper bound of `besovScaleIntegral` on `univ` for the Hausdorff diameter power gauge
`S ↦ (ediam S) ^ (s - r * q)` and distance kernel `(z, y) ↦ (edist (u z) (u y)) ^ q` in terms of
`(2 : ℝ≥0∞) ^ (s - r * q) * besovEnergy μ r q u`. -/
theorem besovScaleIntegral_ediam_rpow_le_besovEnergy {X Y : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [PseudoMetricSpace Y] (μ : Measure X) {s r q t : ℝ} (hrq : r * q ≤ s)
    (ht : 0 < t) (u : X → Y) :
    besovScaleIntegral μ (fun S : Set X ↦ (ediam S) ^ (s - r * q)) s univ
      (fun p : X × X ↦ (edist (u p.1) (u p.2)) ^ q) t ≤
      (2 : ℝ≥0∞) ^ (s - r * q) * besovEnergy μ r q u := by
  have hd : 0 ≤ s - r * q := sub_nonneg.mpr hrq
  let a : ℝ≥0∞ := ENNReal.ofReal t
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  have hatop : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have has_split : a ^ s = a ^ (s - r * q) * a ^ (r * q) := by
    have h_eq : s = (s - r * q) + r * q := by ring
    conv_lhs => rw [h_eq]
    exact ENNReal.rpow_add (s - r * q) (r * q) ha0 hatop
  have had_ne0 : a ^ (s - r * q) ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr ht) hatop).ne'
  have had_netop : a ^ (s - r * q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hd hatop
  have harq_ne0 : a ^ (r * q) ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr ht) hatop).ne'
  have h2d_netop : (2 : ℝ≥0∞) ^ (s - r * q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hd (by simp)
  rw [besovScaleIntegral_def, Measure.restrict_univ]
  calc
    ∫⁻ x, ((ediam (closedBall x t)) ^ (s - r * q) / a ^ s) *
        (⨍⁻ z in closedBall x t,
          (univ : Set X).indicator (fun z' ↦ (edist (u z') (u x)) ^ q) z ∂μ) ∂μ
        ≤ ∫⁻ x, (2 : ℝ≥0∞) ^ (s - r * q) *
            (⨍⁻ z in closedBall x t, (edist (u x) (u z)) ^ q / a ^ (r * q) ∂μ) ∂μ := by
          refine lintegral_mono fun x ↦ ?_
          have h_diam : (ediam (closedBall x t)) ^ (s - r * q) ≤
              (2 : ℝ≥0∞) ^ (s - r * q) * a ^ (s - r * q) := by
            calc
              (ediam (closedBall x t)) ^ (s - r * q)
                  ≤ (ENNReal.ofReal (2 * t)) ^ (s - r * q) :=
                    ENNReal.rpow_le_rpow (Metric.ediam_closedBall_le x t) hd
              _ = (2 * a) ^ (s - r * q) := by
                    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
              _ = (2 : ℝ≥0∞) ^ (s - r * q) * a ^ (s - r * q) :=
                    ENNReal.mul_rpow_of_nonneg 2 a hd
          have hratio : ((2 : ℝ≥0∞) ^ (s - r * q) * a ^ (s - r * q)) / a ^ s =
              (2 : ℝ≥0∞) ^ (s - r * q) * (a ^ (r * q))⁻¹ := by
            rw [has_split, ENNReal.div_eq_inv_mul,
              ENNReal.mul_inv (Or.inl had_ne0) (Or.inl had_netop)]
            calc
              ((a ^ (s - r * q))⁻¹ * (a ^ (r * q))⁻¹) *
                  ((2 : ℝ≥0∞) ^ (s - r * q) * a ^ (s - r * q))
                  = (2 : ℝ≥0∞) ^ (s - r * q) *
                      ((a ^ (s - r * q))⁻¹ * a ^ (s - r * q)) * (a ^ (r * q))⁻¹ := by ring
              _ = (2 : ℝ≥0∞) ^ (s - r * q) * (a ^ (r * q))⁻¹ := by
                    rw [ENNReal.inv_mul_cancel had_ne0 had_netop, mul_one]
          have hdiv_le : (ediam (closedBall x t)) ^ (s - r * q) / a ^ s ≤
              (2 : ℝ≥0∞) ^ (s - r * q) * (a ^ (r * q))⁻¹ :=
            (ENNReal.div_le_div_right h_diam (a ^ s)).trans_eq hratio
          have havg_eq : (a ^ (r * q))⁻¹ *
              (⨍⁻ z in closedBall x t,
                (univ : Set X).indicator (fun z' ↦ (edist (u z') (u x)) ^ q) z ∂μ) =
              ⨍⁻ z in closedBall x t, (edist (u x) (u z)) ^ q / a ^ (r * q) ∂μ := by
            simp only [indicator_univ, setLAverage_eq, ENNReal.div_eq_inv_mul]
            rw [mul_left_comm, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr harq_ne0)]
            congr 1
            refine lintegral_congr fun z ↦ ?_
            rw [edist_comm (u z) (u x)]
          calc
            ((ediam (closedBall x t)) ^ (s - r * q) / a ^ s) *
                (⨍⁻ z in closedBall x t,
                  (univ : Set X).indicator (fun z' ↦ (edist (u z') (u x)) ^ q) z ∂μ)
                ≤ ((2 : ℝ≥0∞) ^ (s - r * q) * (a ^ (r * q))⁻¹) *
                    (⨍⁻ z in closedBall x t,
                      (univ : Set X).indicator (fun z' ↦ (edist (u z') (u x)) ^ q) z ∂μ) := by
                  gcongr
            _ = (2 : ℝ≥0∞) ^ (s - r * q) *
                  (⨍⁻ z in closedBall x t, (edist (u x) (u z)) ^ q / a ^ (r * q) ∂μ) := by
                  rw [mul_assoc, havg_eq]
    _ = (2 : ℝ≥0∞) ^ (s - r * q) *
          ∫⁻ x, (⨍⁻ z in closedBall x t, (edist (u x) (u z)) ^ q / a ^ (r * q) ∂μ) ∂μ :=
        lintegral_const_mul' _ _ h2d_netop
    _ ≤ (2 : ℝ≥0∞) ^ (s - r * q) * besovEnergy μ r q u := by
        gcongr
        exact lintegral_laverage_besov_le μ ht u

/-- Sequential general-average theorem for metric-valued Besov functions: if `μ` is Ahlfors
`s`-regular (`s > 0`), `0 ≤ r ≤ 1`, `0 < q`, `r * q ≤ s`, and `u ∈ B^r_{q,∞}(X, μ; Y)`, then for
every positive sequence `ε_n → 0` there exists an `μH[s - r * q]`-`σ`-finite set `D ⊆ X` outside
which `liminf_{n → ∞} ⨍⁻_{B_{ε_n}(x)} ⨍⁻_{B_{ε_n}(x)} edist(u z, u y)^q = 0`. -/
theorem exists_sigmaFinite_hausdorffMeasure_seq_liminf_eq_zero {X Y : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y]
    {s r q : ℝ} (hs : 0 < s) (hrq : r * q ≤ s) (μ : Measure X) [IsAhlforsRegular s μ]
    {u : X → Y} (hu : MemBesov μ r q u)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_tend : Tendsto ε atTop (𝓝 0)) :
    ∃ D : Set X,
      (∃ E : ℕ → Set X, D = ⋃ n, E n ∧ ∀ n, (μH[s - r * q] : Measure X) (E n) < ⊤) ∧
      SigmaFinite ((μH[s - r * q] : Measure X).restrict D) ∧
      ∀ x ∈ (univ : Set X) \ D,
        liminf (fun n ↦ ⨍⁻ z in closedBall x (ε n),
          ⨍⁻ y in closedBall x (ε n), (edist (u z) (u y)) ^ q ∂μ ∂μ) atTop = 0 := by
  obtain ⟨hpos_balls, hq, _, _, _, hu_loc, hu_energy⟩ := memBesov_iff.mp hu
  obtain ⟨hFu_meas, hFu_fin⟩ := memLocalLqProd_iff.mp hu_loc
  have : SigmaFinite μ := hpos_balls.sigmaFinite
  rcases eq_zero_or_pos (ediam (univ : Set X)) with hdiam0 | hdiam_pos
  · refine ⟨∅, ⟨fun _ ↦ ∅, by simp, by simp⟩, ?_, fun x _ ↦ ?_⟩
    · rw [Measure.restrict_empty]
      infer_instance
    · have hzero : (fun n : ℕ ↦ ⨍⁻ z in closedBall x (ε n),
          ⨍⁻ y in closedBall x (ε n), (edist (u z) (u y)) ^ q ∂μ ∂μ) = fun _ ↦ 0 := by
        ext n
        have hpt : ∀ z y : X, (edist (u z) (u y)) ^ q = 0 := fun z y ↦ by
          have hzy : edist z y = 0 := le_antisymm
            ((edist_le_ediam_of_mem (mem_univ z) (mem_univ y)).trans_eq hdiam0) zero_le
          rw [edist_eq_zero.mp hzy, edist_self, ENNReal.zero_rpow_of_pos hq]
        simp [hpt]
      rw [hzero, liminf_const]
  · have hd : 0 ≤ s - r * q := sub_nonneg.mpr hrq
    let ζ : Set X → ℝ≥0∞ := fun S ↦ (ediam S) ^ (s - r * q)
    have hψ_eq : caratheodoryMeasure ζ = (μH[s - r * q] : Measure X) :=
      caratheodoryMeasure_ediam_rpow_eq_hausdorffMeasure (s - r * q)
    obtain ⟨lam, _, _, hζ, _⟩ :=
      isCaratheodoryAdmissible_ediam_rpow_of_isAhlforsRegular hs hd μ hdiam_pos
    obtain ⟨lam', hζ'⟩ :=
      isCenterShiftComparable_ediam_rpow_of_isAhlforsRegular hs hd μ hdiam_pos
    have hμ_loc : IsLocalAhlforsRegularOn s μ univ :=
      IsAhlforsRegular.isLocalAhlforsRegularOn hs μ hdiam_pos univ
    let ε' : ℕ → ℝ := fun n ↦ 2 * ε n
    let η : ℕ → ℝ := fun _ ↦ 1
    have hε'_pos : ∀ n, 0 < ε' n := fun n ↦ mul_pos zero_lt_two (hε_pos n)
    have hη_pos : ∀ n, 0 < η n := fun _ ↦ zero_lt_one
    have hε'_tend : Tendsto ε' atTop (𝓝 0) := by
      simpa [ε'] using hε_tend.const_mul 2
    let W : X × X → ℝ≥0∞ := fun p ↦ (edist (u p.1) (u p.2)) ^ q
    have hW_meas : ∀ x ∈ (univ : Set X), ∀ {r₀ : ℝ}, 0 < r₀ → closedBall x r₀ ⊆ univ →
        AEMeasurable W ((μ.restrict (closedBall x r₀)).prod (μ.restrict (closedBall x r₀))) :=
      fun x _ {r₀} _ _ ↦ by rw [Measure.prod_restrict]; exact (hFu_meas.pow_const q).restrict
    have hW_fin : ∀ x ∈ (univ : Set X), ∀ {r₀ : ℝ}, 0 < r₀ → closedBall x r₀ ⊆ univ →
        ∫⁻ p, W p ∂((μ.restrict (closedBall x r₀)).prod (μ.restrict (closedBall x r₀))) < ⊤ :=
      fun x _ {r₀} hr₀ _ ↦ by rw [Measure.prod_restrict]; exact hFu_fin x x hr₀
    have hfin_liminf : liminf (fun n ↦ ENNReal.ofReal (η n) *
        besovScaleIntegral μ ζ s univ W (ε' n)) atTop < ⊤ := by
      have hub : (2 : ℝ≥0∞) ^ (s - r * q) * besovEnergy μ r q u < ⊤ :=
        ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hd (by simp)) hu_energy
      have hbound_n : ∀ n : ℕ, ENNReal.ofReal (η n) *
          besovScaleIntegral μ ζ s univ W (ε' n) ≤
          (2 : ℝ≥0∞) ^ (s - r * q) * besovEnergy μ r q u := fun n ↦ by
        simp only [η, ENNReal.ofReal_one, one_mul]
        exact besovScaleIntegral_ediam_rpow_le_besovEnergy μ hrq (hε'_pos n) u
      exact (liminf_le_of_frequently_le' (Eventually.of_forall hbound_n).frequently).trans_lt hub
    have hpart2 := besov_double_laverage_part2 isOpen_univ hμ_loc hε'_pos hη_pos hε'_tend
      hW_meas hW_fin hζ hζ' hfin_liminf
    dsimp only at hpart2
    obtain ⟨⟨E, hD_eq, hE_fin⟩, hD_sigma, hzero_sdiff⟩ := hpart2
    rw [hψ_eq] at hE_fin hD_sigma
    refine ⟨_, ⟨E, hD_eq, hE_fin⟩, hD_sigma, fun x hx ↦ ?_⟩
    have hx0 := hzero_sdiff x hx
    have hseq_eq : (fun n : ℕ ↦ ENNReal.ofReal (η n) *
        ⨍⁻ y in closedBall x (ε' n / 2),
          ⨍⁻ z in closedBall x (ε' n / 2), W (z, y) ∂μ ∂μ) =
        fun n : ℕ ↦ ⨍⁻ z in closedBall x (ε n),
          ⨍⁻ y in closedBall x (ε n), (edist (u z) (u y)) ^ q ∂μ ∂μ := by
      ext n
      have hhalf : ε' n / 2 = ε n := mul_div_cancel_left₀ (ε n) two_ne_zero
      simp only [η, ENNReal.ofReal_one, one_mul, hhalf, W]
      change (⨍⁻ z in closedBall x (ε n), ⨍⁻ y in closedBall x (ε n),
          (edist (u y) (u z)) ^ q ∂μ ∂μ) =
        ⨍⁻ z in closedBall x (ε n), ⨍⁻ y in closedBall x (ε n),
          (edist (u z) (u y)) ^ q ∂μ ∂μ
      simp_rw [edist_comm (u _) (u _)]
    rwa [hseq_eq] at hx0

/-- General average Lebesgue point theorem for metric-valued Besov functions: if `μ` is Ahlfors
`s`-regular (`s > 0`), `r * q ≤ s`, and `u ∈ B^r_{q,∞}(X, μ; Y)`, then there exists an
`μH[s - r * q]`-`σ`-finite set `D ⊆ X` such that every point `x ∈ X \ D` is a general `q`-average
Lebesgue point of `u` (`IsGenAvgLebesguePoint μ q u x`). -/
theorem exists_sigmaFinite_hausdorffMeasure_isGenAvgLebesguePoint {X Y : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y]
    {s r q : ℝ} (hs : 0 < s) (hrq : r * q ≤ s) (μ : Measure X) [IsAhlforsRegular s μ]
    {u : X → Y} (hu : MemBesov μ r q u) :
    ∃ D : Set X,
      (∃ E : ℕ → Set X, D = ⋃ n, E n ∧ ∀ n, (μH[s - r * q] : Measure X) (E n) < ⊤) ∧
      SigmaFinite ((μH[s - r * q] : Measure X).restrict D) ∧
      ∀ x ∈ (univ : Set X) \ D, IsGenAvgLebesguePoint μ q u x := by
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε_tend : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨D, hE, hsigma, hseq⟩ :=
    exists_sigmaFinite_hausdorffMeasure_seq_liminf_eq_zero hs hrq μ hu hε_pos hε_tend
  refine ⟨D, hE, hsigma, fun x hx ↦ isGenAvgLebesguePoint_iff.mpr ?_⟩
  have htend_gt : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_tend, Eventually.of_forall hε_pos⟩
  let G : ℝ → ℝ≥0∞ := fun t ↦
    ⨍⁻ z in closedBall x t, ⨍⁻ v in closedBall x t, (edist (u z) (u v)) ^ q ∂μ ∂μ
  refine le_antisymm ?_ zero_le
  calc
    liminf G (𝓝[>] 0) ≤ liminf (fun n ↦ G (ε n)) atTop := by
      rw [Filter.liminf_eq]
      refine sSup_le fun a ha ↦ ?_
      rw [Filter.liminf_eq]
      exact le_sSup (htend_gt.eventually ha)
    _ = 0 := hseq x hx

/-- Endpoint `BV` specialization (`r = 1`, `q = 1`): for `1 ≤ s` and `u ∈ BV(X, μ; Y)`, every
point outside an `μH[s - 1]`-`σ`-finite set is a general `1`-average Lebesgue point of `u`. -/
theorem MemBV.exists_sigmaFinite_hausdorffMeasure_isGenAvgLebesguePoint {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y]
    {s : ℝ} (hs : 1 ≤ s) (μ : Measure X) [IsAhlforsRegular s μ] {u : X → Y} (hu : MemBV μ u) :
    ∃ D : Set X,
      (∃ E : ℕ → Set X, D = ⋃ n, E n ∧ ∀ n, (μH[s - 1] : Measure X) (E n) < ⊤) ∧
      SigmaFinite ((μH[s - 1] : Measure X).restrict D) ∧
      ∀ x ∈ (univ : Set X) \ D, IsGenAvgLebesguePoint μ 1 u x := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hrq : (1 : ℝ) * 1 ≤ s := by linarith
  have h := Papers.arxiv_2603_12954.exists_sigmaFinite_hausdorffMeasure_isGenAvgLebesguePoint
    hs_pos hrq μ (memBV_iff.mp hu)
  simpa only [mul_one] using h

/-- Endpoint first-order Sobolev specialization (`r = 1`, `1 < q ≤ s`): for
`u ∈ W^{1,q}(X, μ; Y)`, every point outside an `μH[s - q]`-`σ`-finite set is a general
`q`-average Lebesgue point of `u`. -/
theorem MemSobolevOne.exists_sigmaFinite_hausdorffMeasure_isGenAvgLebesguePoint {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y]
    {s q : ℝ} (hq_le_s : q ≤ s) (μ : Measure X) [IsAhlforsRegular s μ] {u : X → Y}
    (hu : MemSobolevOne μ q u) :
    ∃ D : Set X,
      (∃ E : ℕ → Set X, D = ⋃ n, E n ∧ ∀ n, (μH[s - q] : Measure X) (E n) < ⊤) ∧
      SigmaFinite ((μH[s - q] : Measure X).restrict D) ∧
      ∀ x ∈ (univ : Set X) \ D, IsGenAvgLebesguePoint μ q u x := by
  obtain ⟨hq1, hu_besov⟩ := memSobolevOne_iff.mp hu
  have hs_pos : 0 < s := (zero_lt_one.trans hq1).trans_le hq_le_s
  have hrq : (1 : ℝ) * q ≤ s := by linarith
  have h := Papers.arxiv_2603_12954.exists_sigmaFinite_hausdorffMeasure_isGenAvgLebesguePoint
    hs_pos hrq μ hu_besov
  simpa only [one_mul] using h

/-- Concrete non-vacuity witness on `(ℝ, volume)`: the Heaviside step function
`1_{[0, ∞)} : ℝ → ℝ` belongs to `BV(ℝ, volume; ℝ) = B^1_{1,∞}(ℝ, volume; ℝ)`. -/
theorem memBV_indicator_Ici_zero :
    MemBV (volume : Measure ℝ) ((Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))) := by
  let u : ℝ → ℝ := (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
  have hdiam_R : 0 < ediam (univ : Set ℝ) := by simp
  have hu_meas : Measurable u := measurable_const.indicator measurableSet_Ici
  have hedist_le_one : ∀ a b : ℝ, edist (u a) (u b) ≤ 1 := fun a b ↦ by
    by_cases ha : a ∈ Ici (0 : ℝ) <;> by_cases hb : b ∈ Ici (0 : ℝ) <;>
      simp [u, ha, hb, edist_dist]
  rw [memBV_iff, memBesov_iff]
  refine ⟨IsAhlforsRegular.hasPosFiniteBalls (s := 1) (volume : Measure ℝ) hdiam_R,
    zero_lt_one, zero_le_one, le_rfl, hu_meas.aemeasurable, ?_, ?_⟩
  · rw [memLocalLqProd_iff]
    refine ⟨((hu_meas.comp measurable_fst).edist (hu_meas.comp measurable_snd)).aemeasurable,
      fun x₁ x₂ {r} _ ↦ ?_⟩
    have hle : ∫⁻ p in closedBall x₁ r ×ˢ closedBall x₂ r,
        (edist (u p.1) (u p.2)) ^ (1 : ℝ) ∂(volume.prod volume) ≤
        ∫⁻ _ in closedBall x₁ r ×ˢ closedBall x₂ r, (1 : ℝ≥0∞) ∂(volume.prod volume) := by
      refine lintegral_mono fun p ↦ ?_
      rw [ENNReal.rpow_one]
      exact hedist_le_one p.1 p.2
    refine hle.trans_lt ?_
    rw [setLIntegral_const, one_mul, Measure.prod_prod, Real.volume_closedBall,
      Real.volume_closedBall]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · rw [besovEnergy_def]
    have hub : (⨆ (t : ℝ) (_ : 0 < t), ∫⁻ x : ℝ,
        (⨍⁻ z in closedBall x t,
          (edist (u x) (u z)) ^ (1 : ℝ) / ENNReal.ofReal t ^ ((1 : ℝ) * 1) ∂volume) ∂volume) ≤
        2 := by
      refine iSup₂_le fun t ht ↦ ?_
      have ht_ne0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
      have ht_netop : ENNReal.ofReal t ≠ ⊤ := ENNReal.ofReal_ne_top
      have h2t_ne0 : ENNReal.ofReal (2 * t) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have h2t_netop : ENNReal.ofReal (2 * t) ≠ ⊤ := ENNReal.ofReal_ne_top
      simp_rw [mul_one, ENNReal.rpow_one]
      have hdom : ∀ x : ℝ,
          (⨍⁻ z in closedBall x t, edist (u x) (u z) / ENNReal.ofReal t ∂volume) ≤
            (Icc (-t) t).indicator (fun _ ↦ (ENNReal.ofReal t)⁻¹) x := fun x ↦ by
        by_cases hx : x ∈ Icc (-t) t
        · rw [indicator_of_mem hx]
          calc
            (⨍⁻ z in closedBall x t, edist (u x) (u z) / ENNReal.ofReal t ∂volume)
                ≤ ⨍⁻ _ in closedBall x t, (ENNReal.ofReal t)⁻¹ ∂volume := by
                  refine setLAverage_mono_ae _ (.of_forall fun z ↦ ?_)
                  dsimp only
                  rw [ENNReal.div_eq_inv_mul]
                  exact (mul_le_mul_right (hedist_le_one x z) (ENNReal.ofReal t)⁻¹).trans_eq
                    (mul_one _)
            _ = (ENNReal.ofReal t)⁻¹ := by
                  rw [setLAverage_eq, setLIntegral_const, Real.volume_closedBall,
                    ENNReal.mul_div_cancel_right h2t_ne0 h2t_netop]
        · rw [indicator_of_notMem hx, setLAverage_eq]
          have h0 : ∫⁻ z in closedBall x t, edist (u x) (u z) / ENNReal.ofReal t ∂volume = 0 := by
            refine (setLIntegral_congr_fun isClosed_closedBall.measurableSet fun z hz ↦ ?_).trans
              lintegral_zero
            rw [Real.closedBall_eq_Icc] at hz
            rcases lt_or_ge x (-t) with hlt | hge
            · have hx_neg : x ∉ Ici (0 : ℝ) := fun h : 0 ≤ x ↦ by linarith
              have hz_neg : z ∉ Ici (0 : ℝ) := fun h : 0 ≤ z ↦ by linarith [hz.2]
              simp [u, hx_neg, hz_neg]
            · have hxt : t < x := by
                by_contra hle
                exact hx ⟨hge, not_lt.mp hle⟩
              have hx_pos : x ∈ Ici (0 : ℝ) := show 0 ≤ x by linarith
              have hz_pos : z ∈ Ici (0 : ℝ) := show 0 ≤ z by linarith [hz.1]
              simp [u, hx_pos, hz_pos]
          simp [h0]
      calc
        ∫⁻ x : ℝ, (⨍⁻ z in closedBall x t, edist (u x) (u z) / ENNReal.ofReal t ∂volume) ∂volume
            ≤ ∫⁻ x : ℝ, (Icc (-t) t).indicator (fun _ ↦ (ENNReal.ofReal t)⁻¹) x ∂volume :=
              lintegral_mono hdom
        _ = (ENNReal.ofReal t)⁻¹ * volume (Icc (-t) t) := by
              rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
        _ = 2 := by
              rw [Real.volume_Icc, show t - -t = 2 * t by ring,
                ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm (2 : ℝ≥0∞),
                ← mul_assoc, ENNReal.inv_mul_cancel ht_ne0 ht_netop, one_mul]
    exact hub.trans_lt (by norm_num)

/-- Sharpness of the `μH[s - r * q]`-exceptional set in `BV(ℝ, volume; ℝ)`: the jump discontinuity
`0` of `1_{[0, ∞)} : ℝ → ℝ` is not a general `1`-average Lebesgue point. -/
theorem not_isGenAvgLebesguePoint_indicator_Ici_zero :
    ¬ IsGenAvgLebesguePoint (volume : Measure ℝ) 1
      ((Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))) 0 := by
  let u : ℝ → ℝ := (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
  rw [isGenAvgLebesguePoint_iff]
  have hlb : ∀ᶠ ε : ℝ in 𝓝[>] 0, (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ≤
      ⨍⁻ z in closedBall (0 : ℝ) ε,
        ⨍⁻ v in closedBall (0 : ℝ) ε, (edist (u z) (u v)) ^ (1 : ℝ) ∂volume ∂volume := by
    filter_upwards [self_mem_nhdsWithin] with ε hε_mem
    have hε_pos : 0 < ε := mem_Ioi.mp hε_mem
    have hε_ne0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε_pos).ne'
    have hε_netop : ENNReal.ofReal ε ≠ ⊤ := ENNReal.ofReal_ne_top
    have h2ε : ENNReal.ofReal (2 * ε) = 2 * ENNReal.ofReal ε := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    have hratio : ENNReal.ofReal ε / (2 * ENNReal.ofReal ε) = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        mul_assoc, ENNReal.inv_mul_cancel hε_ne0 hε_netop, mul_one]
    have hsub_pos : Icc (0 : ℝ) ε ⊆ closedBall 0 ε := by
      rw [Real.closedBall_eq_Icc]
      exact Icc_subset_Icc (by linarith) (by linarith)
    have hsub_neg : Ico (-ε) (0 : ℝ) ⊆ closedBall 0 ε := by
      rw [Real.closedBall_eq_Icc]
      intro v hv
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hinner : ∀ z ∈ Icc (0 : ℝ) ε, (2 : ℝ≥0∞)⁻¹ ≤
        ⨍⁻ v in closedBall (0 : ℝ) ε, (edist (u z) (u v)) ^ (1 : ℝ) ∂volume := by
      intro z hz
      have huz : u z = 1 := indicator_of_mem hz.1 _
      rw [setLAverage_eq, Real.volume_closedBall, h2ε, ← hratio]
      refine ENNReal.div_le_div_right ?_ _
      calc
        ENNReal.ofReal ε = ∫⁻ _ in Ico (-ε) (0 : ℝ), (1 : ℝ≥0∞) ∂volume := by
              rw [setLIntegral_const, one_mul, Real.volume_Ico, show (0 : ℝ) - -ε = ε by ring]
        _ ≤ ∫⁻ v in Ico (-ε) (0 : ℝ), (edist (u z) (u v)) ^ (1 : ℝ) ∂volume := by
              refine setLIntegral_mono' measurableSet_Ico fun v hv ↦ ?_
              have huv : u v = 0 := indicator_of_notMem (fun h : 0 ≤ v ↦ by linarith [hv.2]) _
              simp [huz, huv, edist_dist]
        _ ≤ ∫⁻ v in closedBall (0 : ℝ) ε, (edist (u z) (u v)) ^ (1 : ℝ) ∂volume :=
              lintegral_mono_set hsub_neg
    rw [setLAverage_eq, Real.volume_closedBall, h2ε]
    have houter_ge : (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ε ≤
        ∫⁻ z in closedBall (0 : ℝ) ε,
          (⨍⁻ v in closedBall (0 : ℝ) ε, (edist (u z) (u v)) ^ (1 : ℝ) ∂volume) ∂volume := by
      calc
        (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ε
            = ∫⁻ _ in Icc (0 : ℝ) ε, (2 : ℝ≥0∞)⁻¹ ∂volume := by
                rw [setLIntegral_const, Real.volume_Icc, sub_zero]
        _ ≤ ∫⁻ z in Icc (0 : ℝ) ε,
              (⨍⁻ v in closedBall (0 : ℝ) ε, (edist (u z) (u v)) ^ (1 : ℝ) ∂volume) ∂volume :=
              setLIntegral_mono' measurableSet_Icc hinner
        _ ≤ ∫⁻ z in closedBall (0 : ℝ) ε,
              (⨍⁻ v in closedBall (0 : ℝ) ε, (edist (u z) (u v)) ^ (1 : ℝ) ∂volume) ∂volume :=
              lintegral_mono_set hsub_pos
    calc
      (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹
          = (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal ε / (2 * ENNReal.ofReal ε)) := by rw [hratio]
      _ = ((2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ε) / (2 * ENNReal.ofReal ε) := by
            simp only [ENNReal.div_eq_inv_mul]
            ring
      _ ≤ (∫⁻ z in closedBall (0 : ℝ) ε,
            (⨍⁻ v in closedBall (0 : ℝ) ε, (edist (u z) (u v)) ^ (1 : ℝ) ∂volume) ∂volume) /
            (2 * ENNReal.ofReal ε) := ENNReal.div_le_div_right houter_ge _
  have hge : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ≤ liminf (fun ε : ℝ ↦
      ⨍⁻ z in closedBall (0 : ℝ) ε,
        ⨍⁻ v in closedBall (0 : ℝ) ε, (edist (u z) (u v)) ^ (1 : ℝ) ∂volume ∂volume)
      (𝓝[>] 0) := by
    rw [Filter.liminf_eq]
    exact le_sSup hlb
  intro hzero
  rw [hzero] at hge
  have hpos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ :=
    ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (by norm_num))
      (ENNReal.inv_ne_zero.mpr (by norm_num))
  exact hpos.not_ge hge

end BesovGeneralAvgLebesguePoints

end Papers.arxiv_2603_12954
