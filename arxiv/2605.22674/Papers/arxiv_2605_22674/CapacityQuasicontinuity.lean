module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anders Björn and Jana Björn,
   "Quasicontinuity of N^{1,\infty} functions and the Vitali-Carathéodory property on general
   metric spaces", arXiv:2605.22674 (v1), https://arxiv.org/abs/2605.22674v1. Original paper
   copyright (c) 2026 Anders Björn and Jana Björn, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/
public import Papers.arxiv_2605_22674.Defs
public import Papers.arxiv_2605_22674.HarmonicComb

/-!
# Sobolev $C_\infty$-Capacity Dichotomy, Quasicontinuity, and Local Connectedness

This module formalizes the foundational capacity and quasicontinuity results for
$N^{1,\infty}(\mathcal{P})$ and their interaction with local connectedness on general metric
measure spaces, following Anders Björn and Jana Björn, *Quasicontinuity of $N^{1,\infty}$
functions and the Vitali--Carathéodory property on general metric spaces* (`arXiv:2605.22674v1`).

## Main declarations

- `Papers.arxiv_2605_22674.IsQuasicontinuous.continuous`,
  `Papers.arxiv_2605_22674.isQuasicontinuous_iff_continuous`: every $C_\infty$-quasicontinuous
  function on a metric measure space with positive measure on nonempty open sets is continuous
  everywhere.
- `Papers.arxiv_2605_22674.sobolevInftyCapacity_eq_zero_or_one`,
  `Papers.arxiv_2605_22674.measure_eq_zero_of_sobolevInftyCapacity_eq_zero`,
  `Papers.arxiv_2605_22674.sobolevInftyCapacity_eq_zero_iff_newtonianInftyNorm_indicator`,
  `Papers.arxiv_2605_22674.memNewtonianInfty_indicator_of_sobolevInftyCapacity_eq_zero`,
  `Papers.arxiv_2605_22674.isOuterInftyCapacity_iff_forall_nonempty`,
  `Papers.arxiv_2605_22674.isOuterInftyCapacity_iff_forall_singleton`: zero-one dichotomy and
  attainment for the Sobolev capacity $C_\infty(E) \in \{0, 1\}$, nullity of zero-capacity sets,
  and equivalent nonempty-set and singleton characterizations of the outer-capacity property.
- `Papers.arxiv_2605_22674.newtonianInftyNorm_eq_of_sobolevInftyCapacity_ne_eq_zero`,
  `Papers.arxiv_2605_22674.memNewtonianInfty_of_sobolevInftyCapacity_ne_eq_zero`,
  `Papers.arxiv_2605_22674.AllNewtonianQuasicontinuous.isOuterInftyCapacity`,
  `Papers.arxiv_2605_22674.AllNewtonianQuasicontinuous.allNewtonianHaveQuasicontinuousRepr`,
  `Papers.arxiv_2605_22674.AllNewtonianHaveQuasicontinuousRepr.allNewtonianWeaklyQuasicontinuous`:
  invariance of $N^{1,\infty}(\mathcal{P})$ and its norm under modifications on sets of
  $C_\infty$-capacity zero, together with the general implications `(A) → (B)`, `(A) → (F)`, and
  `(F) → (G)`.
- `exists_memNewtonianInfty_not_isQuasicontinuous_of_not_isLocallyConnectedMetric`,
  `exists_memNewtonianInfty_not_isQuasicontinuous_of_not_locallyConnectedSpace`:
  construction of a bounded function in $N^{1,\infty}(\mathcal{P})$ that is neither continuous nor
  quasicontinuous whenever $\mathcal{P}$ fails to be locally connected.
- `Papers.arxiv_2605_22674.continuous_iff_forall_continuousOn_connectedComponent`,
  `Papers.arxiv_2605_22674.isQuasicontinuous_iff_forall_continuousOn_connectedComponent`,
  `Papers.arxiv_2605_22674.not_isLocallyConnectedAt_of_mem_closure_compl_connectedComponent`,
  `Papers.arxiv_2605_22674.exists_not_isLocallyConnectedAt_of_exists_mem_closure_compl`,
  `exists_memNewtonianInfty_not_isQuasicontinuous_of_exists_mem_closure_compl`:
  componentwise analysis of continuity and quasicontinuity when global connected components are
  well separated versus existence of non-quasicontinuous $N^{1,\infty}$ functions when a point lies
  in the closure of the complement of its component.
- `Papers.arxiv_2605_22674.harmonicCombMeasure_isFiniteMeasureOnBalls`,
  `Papers.arxiv_2605_22674.harmonicComb_standingAssumptions_and_counterexample`: verification on the
  compact connected harmonic comb of all standing metric-measure assumptions, global openness of
  connected components, failure of local connectedness, and existence of a non-quasicontinuous
  function in $N^{1,\infty}$.

## Source correspondence

- General implications `\label{thm-qcont-char-Linfty}` (`noteLinfty.tex`, Section 2,
  lines 678--691): `Papers.arxiv_2605_22674.AllNewtonianQuasicontinuous.isOuterInftyCapacity`,
  `Papers.arxiv_2605_22674.AllNewtonianQuasicontinuous.allNewtonianHaveQuasicontinuousRepr`,
  `Papers.arxiv_2605_22674.AllNewtonianHaveQuasicontinuousRepr.allNewtonianWeaklyQuasicontinuous`,
  `Papers.arxiv_2605_22674.memNewtonianInfty_of_sobolevInftyCapacity_ne_eq_zero`.
- Basic $C_\infty$-capacity and quasicontinuity properties `\label{prop-Linfty-gen}`, `\label{r2}`,
  `\label{r3}` (`noteLinfty.tex`, Section 2, lines 696--710):
  `Papers.arxiv_2605_22674.IsQuasicontinuous.continuous`,
  `Papers.arxiv_2605_22674.isQuasicontinuous_iff_continuous`,
  `Papers.arxiv_2605_22674.sobolevInftyCapacity_eq_zero_or_one`,
  `Papers.arxiv_2605_22674.measure_eq_zero_of_sobolevInftyCapacity_eq_zero`,
  `Papers.arxiv_2605_22674.sobolevInftyCapacity_eq_zero_iff_newtonianInftyNorm_indicator`,
  `Papers.arxiv_2605_22674.memNewtonianInfty_indicator_of_sobolevInftyCapacity_eq_zero`,
  `Papers.arxiv_2605_22674.isOuterInftyCapacity_iff_forall_nonempty`,
  `Papers.arxiv_2605_22674.isOuterInftyCapacity_iff_forall_singleton`.
- Non-locally-connected spaces `\label{prop-not-loc-conn}` (`noteLinfty.tex`, Section 4,
  lines 838--865):
  `exists_memNewtonianInfty_not_isQuasicontinuous_of_not_isLocallyConnectedMetric`,
  `exists_memNewtonianInfty_not_isQuasicontinuous_of_not_locallyConnectedSpace`.
- Disconnected spaces and component separation (`noteLinfty.tex`, Section 4, Remark 4.3,
  lines 867--889): `Papers.arxiv_2605_22674.continuous_iff_forall_continuousOn_connectedComponent`,
  `Papers.arxiv_2605_22674.isQuasicontinuous_iff_forall_continuousOn_connectedComponent`,
  `Papers.arxiv_2605_22674.not_isLocallyConnectedAt_of_mem_closure_compl_connectedComponent`,
  `Papers.arxiv_2605_22674.exists_not_isLocallyConnectedAt_of_exists_mem_closure_compl`,
  `exists_memNewtonianInfty_not_isQuasicontinuous_of_exists_mem_closure_compl`.
- Global versus relative connected components (`noteLinfty.tex`, Section 4, line 836):
  `Papers.arxiv_2605_22674.harmonicCombMeasure_isFiniteMeasureOnBalls`,
  `Papers.arxiv_2605_22674.harmonicComb_standingAssumptions_and_counterexample`.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_22674

/-! ### Equivalence of $C_\infty$-quasicontinuity and continuity -/

section QuasicontinuityEqContinuity
variable {P : Type*} [MetricSpace P] [MeasurableSpace P]

/-- On a metric measure space whose measure is strictly positive on nonempty open sets, every
$C_\infty$-quasicontinuous function $u : P \to \mathrm{EReal}$ is continuous everywhere. -/
theorem IsQuasicontinuous.continuous {μ : Measure P} [μ.IsOpenPosMeasure] {u : P → EReal}
    (hu : IsQuasicontinuous μ u) : Continuous u := by
  obtain ⟨E, hEo, hEcap, hEcont⟩ :=
    isQuasicontinuous_iff_continuousOn.mp hu (by norm_num : (0 : ℝ) < 1 / 2)
  have hE_empty : E = ∅ := by
    refine not_nonempty_iff_eq_empty.mp fun hne ↦ ?_
    rw [sobolevInftyCapacity_eq_one_of_isOpen_nonempty μ hEo hne] at hEcap
    have hle : ENNReal.ofReal (1 / 2 : ℝ) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    exact (hEcap.trans_le hle).false
  subst hE_empty
  exact continuousOn_univ.mp (by simpa using hEcont)

/-- On a metric measure space with `[μ.IsOpenPosMeasure]`, $C_\infty$-quasicontinuity of
$u : P \to \mathrm{EReal}$ is equivalent to continuity on all of $P$. -/
@[simp high, grind =]
theorem isQuasicontinuous_iff_continuous {μ : Measure P} [μ.IsOpenPosMeasure] {u : P → EReal} :
    IsQuasicontinuous μ u ↔ Continuous u :=
  ⟨IsQuasicontinuous.continuous, fun hu ↦ Continuous.isQuasicontinuous μ hu⟩

end QuasicontinuityEqContinuity

/-! ### Zero-one dichotomy and attainment for Sobolev $C_\infty$-capacity -/

section CapacityDichotomy
variable {P : Type*} [MetricSpace P] [MeasurableSpace P]

private lemma one_le_abs_of_one_le_ereal {z : EReal} (hz : (1 : EReal) ≤ z) :
    (1 : ℝ≥0∞) ≤ z.abs := by
  induction z with
  | bot => exact absurd hz (not_le_of_gt (EReal.bot_lt_coe 1))
  | coe r =>
    rw [EReal.abs_def, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((EReal.coe_le_coe_iff.mp hz).trans (le_abs_self r))
  | top => simp

private lemma exists_real_le_of_abs_le_ofReal {z : EReal} {a : ℝ} (ha : 0 ≤ a)
    (hz : z.abs ≤ ENNReal.ofReal a) : ∃ r : ℝ, z = r ∧ r ≤ a := by
  induction z with
  | bot => exact absurd hz (by simp)
  | top => exact absurd hz (by simp)
  | coe r =>
    refine ⟨r, rfl, ?_⟩
    rw [EReal.abs_def] at hz
    exact (le_abs_self r).trans ((ENNReal.ofReal_le_ofReal_iff ha).mp hz)

private lemma ofReal_one_sub_le_erealAbsSub {z w : EReal} {a : ℝ}
    (hz : (1 : EReal) ≤ z) (hw : ∃ r : ℝ, w = r ∧ r ≤ a) :
    ENNReal.ofReal (1 - a) ≤ erealAbsSub z w := by
  obtain ⟨r, rfl, hra⟩ := hw
  induction z with
  | bot => exact absurd hz (not_le_of_gt (EReal.bot_lt_coe 1))
  | top => simp
  | coe s =>
    have hs1 : 1 ≤ s := EReal.coe_le_coe_iff.mp hz
    rw [erealAbsSub_coe_coe]
    exact ENNReal.ofReal_le_ofReal ((by linarith : 1 - a ≤ s - r).trans (le_abs_self _))

/-- Any set $E \subseteq P$ with $C_\infty(E) < 1$ has $\mu$-measure zero. -/
theorem measure_eq_zero_of_sobolevInftyCapacity_lt_one {μ : Measure P} {E : Set P}
    (h : sobolevInftyCapacity μ E < 1) : μ E = 0 := by
  by_contra hne
  exact h.ne (sobolevInftyCapacity_eq_one_of_measure_pos μ (pos_iff_ne_zero.mpr hne))

/-- Any set $E \subseteq P$ of Sobolev $C_\infty$-capacity zero has $\mu$-measure zero. -/
theorem measure_eq_zero_of_sobolevInftyCapacity_eq_zero {μ : Measure P} {E : Set P}
    (h : sobolevInftyCapacity μ E = 0) : μ E = 0 :=
  measure_eq_zero_of_sobolevInftyCapacity_lt_one (h.trans_lt zero_lt_one)

/-- For an outer-regular measure $\mu$, if $C_\infty(E) < 1$, then $E$ is contained in a
Borel-measurable $\mu$-null set $B$ whose $\infty$-indicator `B.indicator (fun _ ↦ ⊤)` has line
integral $\infty$ along every nonconstant rectifiable curve starting or ending in $E$. -/
theorem exists_borel_null_curveELIntegral_top_of_sobolevInftyCapacity_lt_one {μ : Measure P}
    [μ.OuterRegular] {E : Set P} (hcap : sobolevInftyCapacity μ E < 1) :
    ∃ B : Set P, @MeasurableSet P (borel P) B ∧ E ⊆ B ∧ μ B = 0 ∧
      ∀ ⦃γ : ℝ → P⦄, IsNonconstRectifiableCurve γ → (γ 0 ∈ E ∨ γ 1 ∈ E) →
        curveELIntegral (B.indicator fun _ ↦ (⊤ : ℝ≥0∞)) γ = ⊤ := by
  rw [sobolevInftyCapacity_def] at hcap
  simp only [iInf_lt_iff, exists_prop] at hcap
  obtain ⟨u, _, huE, hunorm⟩ := hcap
  rw [newtonianInftyNorm_def] at hunorm
  have hA_lt : linftyENorm μ u < 1 := (le_self_add.trans_lt hunorm)
  have hA_ne_top : linftyENorm μ u ≠ ⊤ := (hA_lt.trans ENNReal.one_lt_top).ne
  have hinf_lt : (⨅ (g : P → ℝ≥0∞) (_ : IsUpperGradient u g), essSup g μ) <
      1 - linftyENorm μ u := by
    by_contra! hge
    have h1 : (1 : ℝ≥0∞) ≤ linftyENorm μ u +
        ⨅ (g : P → ℝ≥0∞) (_ : IsUpperGradient u g), essSup g μ := by
      calc (1 : ℝ≥0∞)
        _ = linftyENorm μ u + (1 - linftyENorm μ u) := (add_tsub_cancel_of_le hA_lt.le).symm
        _ ≤ linftyENorm μ u + ⨅ (g : P → ℝ≥0∞) (_ : IsUpperGradient u g), essSup g μ :=
          add_le_add le_rfl hge
    exact hunorm.not_ge h1
  simp only [iInf_lt_iff, exists_prop] at hinf_lt
  obtain ⟨g, hg, hg_lt⟩ := hinf_lt
  have hsum_lt : linftyENorm μ u + essSup g μ < 1 := by
    calc linftyENorm μ u + essSup g μ
      _ < linftyENorm μ u + (1 - linftyENorm μ u) := ENNReal.add_lt_add_left hA_ne_top hg_lt
      _ = 1 := add_tsub_cancel_of_le hA_lt.le
  let a : ℝ := (linftyENorm μ u).toReal
  let b : ℝ≥0∞ := essSup g μ
  let bReal : ℝ := b.toReal
  have hb_ne_top : b ≠ ⊤ := ((le_add_self.trans_lt hsum_lt).trans ENNReal.one_lt_top).ne
  have ha_nonneg : 0 ≤ a := ENNReal.toReal_nonneg
  have hb_nonneg : 0 ≤ bReal := ENNReal.toReal_nonneg
  have hofReal_a : ENNReal.ofReal a = linftyENorm μ u := ENNReal.ofReal_toReal hA_ne_top
  have hofReal_b : ENNReal.ofReal bReal = b := ENNReal.ofReal_toReal hb_ne_top
  have hab_lt_one : a + bReal < 1 := by
    by_contra! hge
    have hle : (1 : ℝ≥0∞) ≤ linftyENorm μ u + b := by
      calc (1 : ℝ≥0∞)
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal (a + bReal) := ENNReal.ofReal_le_ofReal hge
        _ = ENNReal.ofReal a + ENNReal.ofReal bReal := ENNReal.ofReal_add ha_nonneg hb_nonneg
        _ = linftyENorm μ u + b := by rw [hofReal_a, hofReal_b]
    exact hsum_lt.not_ge hle
  have h1a_pos : 0 < 1 - a := by linarith
  let Nu : Set P := {x : P | linftyENorm μ u < (u x).abs}
  have hμNu : μ Nu = 0 := meas_essSup_lt
  have hENu : E ⊆ Nu := fun x hx ↦ hA_lt.trans_le (one_le_abs_of_one_le_ereal (huE x hx))
  obtain ⟨Bu, hBu_borel, hNu_sub, hμBu⟩ := exists_borel_measurableSet_superset_measure_zero μ hμNu
  let H : Set P := {x : P | b < g x}
  have hH_borel : @MeasurableSet P (borel P) H := hg.1 measurableSet_Ioi
  have hμH : μ H = 0 := meas_essSup_lt
  let B : Set P := Bu ∪ H
  have hB_borel : @MeasurableSet P (borel P) B := hBu_borel.union hH_borel
  have hEB : E ⊆ B := (hENu.trans hNu_sub).trans subset_union_left
  have hμB : μ B = 0 := measure_union_null hμBu hμH
  have hstart : ∀ ⦃γ : ℝ → P⦄, IsNonconstRectifiableCurve γ → γ 0 ∈ E →
      curveELIntegral (B.indicator fun _ ↦ (⊤ : ℝ≥0∞)) γ = ⊤ := by
    intro γ hγ hγ0
    let l : ℝ := (eVariationOn γ (Icc 0 1)).toReal
    let γ₀ : ℝ → P := naturalParameterization γ (Icc 0 1) 0
    have hl_pos : 0 < l := (isNonconstRectifiableCurve_iff_toReal_eVariationOn_pos.mp hγ).2
    rw [curveELIntegral_indicator_top hB_borel hγ.1]
    suffices hvol_ne : volume (Icc (0 : ℝ) l ∩ γ₀ ⁻¹' B) ≠ 0 by
      exact ENNReal.top_mul hvol_ne
    intro hvol
    let δ : ℝ := min l ((1 - a) / (2 * (bReal + 1)))
    have hδ_pos : 0 < δ := lt_min hl_pos (div_pos h1a_pos (by positivity))
    have hδ_le_l : δ ≤ l := min_le_left _ _
    have hδ_le_frac : δ ≤ (1 - a) / (2 * (bReal + 1)) := min_le_right _ _
    have hnot_sub : ¬ Icc (0 : ℝ) δ ⊆ γ₀ ⁻¹' B := by
      intro hsub
      have hpos : 0 < volume (Icc (0 : ℝ) δ) := by
        rw [Real.volume_Icc, sub_zero]
        exact ENNReal.ofReal_pos.mpr hδ_pos
      exact hpos.ne' (measure_mono_null (subset_inter (Icc_subset_Icc_right hδ_le_l) hsub) hvol)
    obtain ⟨s₀, hs₀, hs₀B⟩ := not_subset.mp hnot_sub
    have hs₀_mem : s₀ ∈ variationOnFromTo γ (Icc 0 1) 0 '' Icc 0 1 := by
      rw [hγ.1.image_variationOnFromTo_Icc]
      exact ⟨hs₀.1, hs₀.2.trans hδ_le_l⟩
    obtain ⟨t₀, ht₀, ht₀_var⟩ := hs₀_mem
    have hγt₀ : γ t₀ = γ₀ s₀ := by
      dsimp only [γ₀]
      rw [← ht₀_var, hγ.1.naturalParameterization_variationOnFromTo ht₀]
    have hγt₀_notB : γ t₀ ∉ B := by
      intro hmem
      apply hs₀B
      change γ₀ s₀ ∈ B
      rwa [← hγt₀]
    have hne : γ t₀ ≠ γ 0 := fun heq ↦ hγt₀_notB (heq ▸ hEB hγ0)
    have hγ_sub : IsNonconstRectifiableCurve (Metric.affineSubcurve γ 0 t₀) :=
      IsRectifiableCurve.isNonconstRectifiableCurve_affineSubcurve hγ.1 ⟨le_rfl, zero_le_one⟩ ht₀
        hne
    have hnot_Nu : γ t₀ ∉ Nu := fun hxNu ↦ hγt₀_notB (subset_union_left (hNu_sub hxNu))
    have hut₀_le : (u (γ t₀)).abs ≤ ENNReal.ofReal a := by
      rw [hofReal_a]
      exact not_lt.mp hnot_Nu
    have hlow : ENNReal.ofReal (1 - a) ≤
        ∫⁻ s in Icc (0 : ℝ) s₀, g (γ₀ s) := by
      calc ENNReal.ofReal (1 - a)
        _ ≤ erealAbsSub (u (γ 0)) (u (γ t₀)) :=
          ofReal_one_sub_le_erealAbsSub (huE _ hγ0)
            (exists_real_le_of_abs_le_ofReal ha_nonneg hut₀_le)
        _ = erealAbsSub (u (Metric.affineSubcurve γ 0 t₀ 0))
              (u (Metric.affineSubcurve γ 0 t₀ 1)) := by simp
        _ ≤ curveELIntegral g (Metric.affineSubcurve γ 0 t₀) := hg.2 hγ_sub
        _ = ∫⁻ s in Icc (0 : ℝ) s₀, g (γ₀ s) := by
          rw [hγ.1.curveELIntegral_affineSubcurve_eq g ⟨le_rfl, zero_le_one⟩ ht₀,
            min_eq_left ht₀.1, max_eq_right ht₀.1, variationOnFromTo.self, ht₀_var]
    have hae_le : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) s₀)), g (γ₀ s) ≤ b := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
      refine measure_mono_null (fun s hs ↦ ?_) hvol
      exact ⟨⟨hs.2.1, hs.2.2.trans (hs₀.2.trans hδ_le_l)⟩, subset_union_right (not_le.mp hs.1)⟩
    have hupp : (∫⁻ s in Icc (0 : ℝ) s₀, g (γ₀ s)) ≤ ENNReal.ofReal (bReal * s₀) := by
      calc ∫⁻ s in Icc (0 : ℝ) s₀, g (γ₀ s)
        _ ≤ ∫⁻ _ in Icc (0 : ℝ) s₀, b := lintegral_mono_ae hae_le
        _ = b * volume (Icc (0 : ℝ) s₀) := setLIntegral_const _ b
        _ = ENNReal.ofReal bReal * ENNReal.ofReal s₀ := by
          rw [hofReal_b, Real.volume_Icc, sub_zero]
        _ = ENNReal.ofReal (bReal * s₀) := (ENNReal.ofReal_mul hb_nonneg).symm
    have hprod_lt : bReal * s₀ < 1 - a := by
      have h1 : bReal * s₀ ≤ (bReal + 1) * ((1 - a) / (2 * (bReal + 1))) := by
        calc bReal * s₀
          _ ≤ bReal * δ := mul_le_mul_of_nonneg_left hs₀.2 hb_nonneg
          _ ≤ (bReal + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
          _ ≤ (bReal + 1) * ((1 - a) / (2 * (bReal + 1))) :=
            mul_le_mul_of_nonneg_left hδ_le_frac (by positivity)
      have h2 : (bReal + 1) * ((1 - a) / (2 * (bReal + 1))) = (1 - a) / 2 := by field_simp
      linarith
    exact ((ENNReal.ofReal_lt_ofReal_iff h1a_pos).mpr hprod_lt).not_ge (hlow.trans hupp)
  refine ⟨B, hB_borel, hEB, hμB, fun γ hγ hγE ↦ ?_⟩
  rcases hγE with hγ0 | hγ1
  · exact hstart hγ hγ0
  · have hrev : curveELIntegral (B.indicator fun _ ↦ (⊤ : ℝ≥0∞))
        (Metric.affineSubcurve γ 1 0) = ⊤ :=
      hstart hγ.affineSubcurve_one_zero (by simpa using hγ1)
    have hle := hγ.1.curveELIntegral_affineSubcurve_le
      (B.indicator fun _ ↦ (⊤ : ℝ≥0∞)) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    rw [hrev] at hle
    exact top_unique hle

/-- Under `[μ.OuterRegular]`, if $C_\infty(E) < 1$, then the Newtonian norm of the indicator
function $\mathbf{1}_E : P \to \mathrm{EReal}$ vanishes. -/
theorem newtonianInftyNorm_indicator_eq_zero_of_sobolevInftyCapacity_lt_one {μ : Measure P}
    [μ.OuterRegular] {E : Set P} (h : sobolevInftyCapacity μ E < 1) :
    newtonianInftyNorm μ (E.indicator fun _ ↦ (1 : EReal)) = 0 := by
  obtain ⟨B, hB_borel, _, hμB, hB_top⟩ :=
    exists_borel_null_curveELIntegral_top_of_sobolevInftyCapacity_lt_one h
  have hμE : μ E = 0 := measure_eq_zero_of_sobolevInftyCapacity_lt_one h
  let w : P → EReal := E.indicator fun _ ↦ (1 : EReal)
  have hw_linfty : linftyENorm μ w = 0 := by
    rw [linftyENorm_def]
    have h_eq : (fun x ↦ (w x).abs) = E.indicator fun _ ↦ (1 : ℝ≥0∞) := by
      ext x
      by_cases hx : x ∈ E <;> simp [w, hx, ← EReal.coe_one, EReal.abs_def]
    rw [h_eq]
    exact essSup_indicator_of_measure_zero μ hμE _
  have hg_ug : IsUpperGradient w (B.indicator fun _ ↦ (⊤ : ℝ≥0∞)) := by
    refine ⟨(@measurable_const ℝ≥0∞ P _ (borel P) ⊤).indicator hB_borel, fun γ hγ ↦ ?_⟩
    by_cases h0 : γ 0 ∈ E <;> by_cases h1 : γ 1 ∈ E
    · simp [w, h0, h1, ← EReal.coe_one]
    · rw [hB_top hγ (Or.inl h0)]; exact le_top
    · rw [hB_top hγ (Or.inr h1)]; exact le_top
    · simp [w, h0, h1, ← EReal.coe_zero]
  refine nonpos_iff_eq_zero.mp ?_
  calc newtonianInftyNorm μ w
    _ ≤ linftyENorm μ w + essSup (B.indicator fun _ ↦ (⊤ : ℝ≥0∞)) μ :=
      newtonianInftyNorm_le_of_isUpperGradient μ hg_ug
    _ = 0 := by rw [hw_linfty, essSup_indicator_of_measure_zero μ hμB, add_zero]

/-- For a complete outer-regular measure $\mu$, any subset $E \subseteq P$ with $C_\infty(E) < 1$
actually has $C_\infty(E) = 0$. -/
theorem sobolevInftyCapacity_eq_zero_of_lt_one {μ : Measure P} [μ.IsComplete] [μ.OuterRegular]
    {E : Set P} (h : sobolevInftyCapacity μ E < 1) : sobolevInftyCapacity μ E = 0 := by
  have hμE : μ E = 0 := measure_eq_zero_of_sobolevInftyCapacity_lt_one h
  have hEm : MeasurableSet E := measurableSet_of_null hμE
  let w : P → EReal := E.indicator fun _ ↦ (1 : EReal)
  have hw_norm : newtonianInftyNorm μ w = 0 :=
    newtonianInftyNorm_indicator_eq_zero_of_sobolevInftyCapacity_lt_one h
  have hw_mem : MemNewtonianInfty μ w :=
    ⟨measurable_const.indicator hEm, hw_norm.trans_lt ENNReal.zero_lt_top⟩
  exact nonpos_iff_eq_zero.mp <|
    (sobolevInftyCapacity_le_of_memNewtonianInfty hw_mem fun x hx ↦ by simp [w, hx]).trans_eq
      hw_norm

/-- Dichotomy for the Sobolev $C_\infty$-capacity: for any complete outer-regular measure $\mu$ on a
metric space $P$ and any subset $E \subseteq P$, either $C_\infty(E) = 0$ or $C_\infty(E) = 1$. -/
theorem sobolevInftyCapacity_eq_zero_or_one (μ : Measure P) [μ.IsComplete] [μ.OuterRegular]
    (E : Set P) : sobolevInftyCapacity μ E = 0 ∨ sobolevInftyCapacity μ E = 1 := by
  rcases lt_or_ge (sobolevInftyCapacity μ E) 1 with hlt | hge
  · exact Or.inl (sobolevInftyCapacity_eq_zero_of_lt_one hlt)
  · exact Or.inr (le_antisymm (sobolevInftyCapacity_le_one μ E) hge)

/-- Attainment characterization of zero $C_\infty$-capacity: for a complete outer-regular measure
$\mu$, $C_\infty(E) = 0$ if and only if $\|\mathbf{1}_E\|_{N^{1,\infty}(\mathcal{P})} = 0$. -/
theorem sobolevInftyCapacity_eq_zero_iff_newtonianInftyNorm_indicator {μ : Measure P}
    [μ.IsComplete] [μ.OuterRegular] {E : Set P} :
    sobolevInftyCapacity μ E = 0 ↔
      newtonianInftyNorm μ (E.indicator fun _ ↦ (1 : EReal)) = 0 := by
  refine ⟨fun h ↦ newtonianInftyNorm_indicator_eq_zero_of_sobolevInftyCapacity_lt_one
    (h.trans_lt zero_lt_one), fun h ↦ ?_⟩
  let w : P → EReal := E.indicator fun _ ↦ (1 : EReal)
  have hw_linfty : linftyENorm μ w = 0 :=
    nonpos_iff_eq_zero.mp ((linftyENorm_le_newtonianInftyNorm μ w).trans_eq h)
  have hw_ae : ∀ᵐ x ∂μ, (w x).abs = 0 := ENNReal.essSup_eq_zero_iff.mp hw_linfty
  have hμE : μ E = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hw_ae)
    simp [w, hx, ← EReal.coe_one]
  have hw_mem : MemNewtonianInfty μ w :=
    ⟨measurable_const.indicator (measurableSet_of_null hμE), h.trans_lt ENNReal.zero_lt_top⟩
  exact nonpos_iff_eq_zero.mp <|
    (sobolevInftyCapacity_le_of_memNewtonianInfty hw_mem fun x hx ↦ by simp [w, hx]).trans_eq h

/-- If $C_\infty(E) = 0$ under `[μ.IsComplete] [μ.OuterRegular]`, then the indicator function
$\mathbf{1}_E : P \to \mathrm{EReal}$ belongs to $N^{1,\infty}(\mathcal{P})$. -/
theorem memNewtonianInfty_indicator_of_sobolevInftyCapacity_eq_zero {μ : Measure P}
    [μ.IsComplete] [μ.OuterRegular] {E : Set P} (h : sobolevInftyCapacity μ E = 0) :
    MemNewtonianInfty μ (E.indicator fun _ ↦ (1 : EReal)) :=
  ⟨measurable_const.indicator
      (measurableSet_of_null (measure_eq_zero_of_sobolevInftyCapacity_eq_zero h)),
    (sobolevInftyCapacity_eq_zero_iff_newtonianInftyNorm_indicator.mp h).trans_lt
      ENNReal.zero_lt_top⟩

/-- On a metric measure space with `[μ.IsOpenPosMeasure]`, $C_\infty$ is an outer capacity if and
only if every nonempty subset $E \subseteq P$ has $C_\infty(E) = 1$. -/
theorem isOuterInftyCapacity_iff_forall_nonempty {μ : Measure P} [μ.IsOpenPosMeasure] :
    IsOuterInftyCapacity μ ↔ ∀ E : Set P, E.Nonempty → sobolevInftyCapacity μ E = 1 := by
  refine ⟨fun h E hne ↦ ?_, fun h E ↦ ?_⟩
  · refine le_antisymm (sobolevInftyCapacity_le_one μ E) ?_
    rw [h E]
    exact le_iInf₂ fun G hGo ↦ le_iInf fun hEG ↦
      (sobolevInftyCapacity_eq_one_of_isOpen_nonempty μ hGo (hne.mono hEG)).ge
  · rcases E.eq_empty_or_nonempty with rfl | hne
    · refine le_antisymm (sobolevInftyCapacity_le_iInf_isOpen μ ∅) ?_
      exact (iInf₂_le ∅ isOpen_empty).trans (iInf_le _ Subset.rfl)
    · refine le_antisymm (sobolevInftyCapacity_le_iInf_isOpen μ E) ?_
      rw [h E hne]
      exact ((iInf₂_le Set.univ isOpen_univ).trans (iInf_le _ (subset_univ E))).trans
        (sobolevInftyCapacity_le_one μ Set.univ)

/-- On a metric measure space with `[μ.IsOpenPosMeasure]`, $C_\infty$ is an outer capacity if and
only if every singleton $\{x\} \subseteq P$ has $C_\infty(\{x\}) = 1$. -/
theorem isOuterInftyCapacity_iff_forall_singleton {μ : Measure P} [μ.IsOpenPosMeasure] :
    IsOuterInftyCapacity μ ↔ ∀ x : P, sobolevInftyCapacity μ {x} = 1 := by
  rw [isOuterInftyCapacity_iff_forall_nonempty]
  refine ⟨fun h x ↦ h {x} (singleton_nonempty x), fun h E ⟨x, hx⟩ ↦ ?_⟩
  refine le_antisymm (sobolevInftyCapacity_le_one μ E) ?_
  rw [← h x]
  exact sobolevInftyCapacity_mono μ (singleton_subset_iff.mpr hx)

end CapacityDichotomy

/-! ### Capacity-zero modifications and general quasicontinuity implications -/

section QuasicontinuityImplications
variable {P : Type*} [MetricSpace P] [MeasurableSpace P]

/-- Under `[μ.OuterRegular]`, modifying a function $u : P \to \mathrm{EReal}$ on a set of
$C_\infty$-capacity zero preserves its Newtonian norm $\|v\|_{N^{1,\infty}(\mathcal{P})} =
\|u\|_{N^{1,\infty}(\mathcal{P})}$. -/
theorem newtonianInftyNorm_eq_of_sobolevInftyCapacity_ne_eq_zero {μ : Measure P} [μ.OuterRegular]
    {u v : P → EReal} (hcap : sobolevInftyCapacity μ {x | v x ≠ u x} = 0) :
    newtonianInftyNorm μ v = newtonianInftyNorm μ u := by
  let E : Set P := {x | v x ≠ u x}
  have hμE : μ E = 0 := measure_eq_zero_of_sobolevInftyCapacity_eq_zero hcap
  have hv_ae_u : v =ᵐ[μ] u := ae_iff.mpr hμE
  obtain ⟨B, hB_borel, _, hμB, hB_top⟩ :=
    exists_borel_null_curveELIntegral_top_of_sobolevInftyCapacity_lt_one
      (show sobolevInftyCapacity μ E < 1 from hcap.trans_lt zero_lt_one)
  let gB : P → ℝ≥0∞ := B.indicator fun _ ↦ (⊤ : ℝ≥0∞)
  have hgB_borel : @Measurable P ℝ≥0∞ (borel P) _ gB :=
    (@measurable_const ℝ≥0∞ P _ (borel P) ⊤).indicator hB_borel
  have hgB_ae_zero : gB =ᵐ[μ] 0 := by
    filter_upwards [compl_mem_ae_iff.mpr hμB] with x hx using indicator_of_notMem hx _
  have htransfer : ∀ {f₁ f₂ : P → EReal}, (∀ x ∉ E, f₁ x = f₂ x) →
      (⨅ (g : P → ℝ≥0∞) (_ : IsUpperGradient f₂ g), essSup g μ) ≤
        ⨅ (g : P → ℝ≥0∞) (_ : IsUpperGradient f₁ g), essSup g μ := by
    intro f₁ f₂ heq
    refine le_iInf₂ fun g hg ↦ ?_
    have hg'_ug : IsUpperGradient f₂ (g + gB) := by
      refine ⟨hg.1.add hgB_borel, fun γ hγ ↦ ?_⟩
      by_cases hE_hit : γ 0 ∈ E ∨ γ 1 ∈ E
      · have htop : curveELIntegral gB γ = ⊤ := hB_top hγ hE_hit
        have hle := curveELIntegral_mono (le_add_left le_rfl : gB ≤ g + gB) γ
        rw [htop, top_le_iff] at hle
        rw [hle]
        exact le_top
      · push Not at hE_hit
        rw [← heq (γ 0) hE_hit.1, ← heq (γ 1) hE_hit.2]
        exact (hg.2 hγ).trans (curveELIntegral_mono (le_self_add : g ≤ g + gB) γ)
    have h_ess : essSup (g + gB) μ = essSup g μ := by
      refine essSup_congr_ae ?_
      filter_upwards [hgB_ae_zero] with x hx
      simp [Pi.add_apply, hx]
    exact (iInf₂_le (g + gB) hg'_ug).trans_eq h_ess
  have hinf_eq : (⨅ (g : P → ℝ≥0∞) (_ : IsUpperGradient v g), essSup g μ) =
      ⨅ (g : P → ℝ≥0∞) (_ : IsUpperGradient u g), essSup g μ :=
    le_antisymm
      (htransfer fun _ hx ↦ (not_not.mp hx).symm)
      (htransfer fun _ hx ↦ not_not.mp hx)
  rw [newtonianInftyNorm_def, newtonianInftyNorm_def, linftyENorm_congr_ae hv_ae_u, hinf_eq]

/-- Under `[μ.OuterRegular]`, if $u \in N^{1,\infty}(\mathcal{P})$, $v$ is measurable, and
$C_\infty(\{x : v(x) \ne u(x)\}) = 0$, then $v \in N^{1,\infty}(\mathcal{P})$ and
$\|v\|_{N^{1,\infty}(\mathcal{P})} = \|u\|_{N^{1,\infty}(\mathcal{P})}$. -/
theorem memNewtonianInfty_of_sobolevInftyCapacity_ne_eq_zero {μ : Measure P} [μ.OuterRegular]
    {u v : P → EReal} (hu : MemNewtonianInfty μ u) (hv : Measurable v)
    (hcap : sobolevInftyCapacity μ {x | v x ≠ u x} = 0) :
    MemNewtonianInfty μ v ∧ newtonianInftyNorm μ v = newtonianInftyNorm μ u := by
  have hnorm := newtonianInftyNorm_eq_of_sobolevInftyCapacity_ne_eq_zero hcap
  exact ⟨⟨hv, hnorm.symm ▸ hu.2⟩, hnorm⟩

/-- Implication `(A) → (B)`: on a metric measure space with complete outer-regular measure positive
on nonempty open sets, if every function in $N^{1,\infty}(\mathcal{P})$ is quasicontinuous, then
$C_\infty$ is an outer capacity. -/
theorem AllNewtonianQuasicontinuous.isOuterInftyCapacity {μ : Measure P} [μ.IsComplete]
    [μ.OuterRegular] [μ.IsOpenPosMeasure] (hA : AllNewtonianQuasicontinuous μ) :
    IsOuterInftyCapacity μ := by
  rw [isOuterInftyCapacity_iff_forall_singleton]
  intro x
  rcases sobolevInftyCapacity_eq_zero_or_one μ {x} with h0 | h1
  · exfalso
    let w : P → EReal := ({x} : Set P).indicator fun _ ↦ (1 : EReal)
    have hw_mem : MemNewtonianInfty μ w :=
      memNewtonianInfty_indicator_of_sobolevInftyCapacity_eq_zero h0
    have hw_cont : Continuous w := (hA hw_mem).continuous
    have hpre : w ⁻¹' Ioi (0 : EReal) = {x} := by
      ext y
      by_cases hy : y = x <;> simp [w, hy]
    have hx_open : IsOpen ({x} : Set P) := hpre ▸ isOpen_Ioi.preimage hw_cont
    have hx_one : sobolevInftyCapacity μ {x} = 1 :=
      sobolevInftyCapacity_eq_one_of_isOpen_nonempty μ hx_open (singleton_nonempty x)
    exact zero_ne_one (h0.symm.trans hx_one)
  · exact h1

/-- Implication `(A) → (F)`: if every function in $N^{1,\infty}(\mathcal{P})$ is quasicontinuous,
then every function in $N^{1,\infty}(\mathcal{P})$ admits itself as a quasicontinuous
representative. -/
theorem AllNewtonianQuasicontinuous.allNewtonianHaveQuasicontinuousRepr {μ : Measure P}
    (hA : AllNewtonianQuasicontinuous μ) : AllNewtonianHaveQuasicontinuousRepr μ :=
  fun u hu ↦ ⟨u, hA hu, by simp⟩

/-- Implication `(F) → (G)`: on a metric measure space with `[μ.IsOpenPosMeasure]`, if every
function in $N^{1,\infty}(\mathcal{P})$ has a quasicontinuous representative, then every function in
$N^{1,\infty}(\mathcal{P})$ is weakly quasicontinuous. -/
theorem AllNewtonianHaveQuasicontinuousRepr.allNewtonianWeaklyQuasicontinuous {μ : Measure P}
    [μ.IsOpenPosMeasure] (hF : AllNewtonianHaveQuasicontinuousRepr μ) :
    AllNewtonianWeaklyQuasicontinuous μ := by
  intro u hu ε hε
  obtain ⟨v, hv_qc, hv_cap⟩ := hF hu
  have hv_cont : Continuous v := hv_qc.continuous
  let E : Set P := {x | v x ≠ u x}
  have hdom : Eᶜ.domRestrict u = v ∘ Subtype.val := by
    ext ⟨x, hx⟩
    exact (not_not.mp hx).symm
  refine ⟨E, hv_cap.trans_lt (ENNReal.ofReal_pos.mpr hε), ?_⟩
  rw [hdom]
  exact hv_cont.comp continuous_subtype_val

end QuasicontinuityImplications

/-! ### Non-quasicontinuous $N^{1,\infty}$ functions on non-locally-connected spaces -/

section NotLocallyConnected
variable {P : Type*} [MetricSpace P] [MeasurableSpace P] [OpensMeasurableSpace P]

/-- If a metric measure space $(P, \mu)$ with `[OpensMeasurableSpace P]` and `[μ.IsOpenPosMeasure]`
fails `TopologicalSpace.IsLocallyConnectedMetric`, then there exists a function
$u \in N^{1,\infty}(\mathcal{P})$ that is neither continuous nor quasicontinuous. -/
theorem exists_memNewtonianInfty_not_isQuasicontinuous_of_not_isLocallyConnectedMetric
    (μ : Measure P) [μ.IsOpenPosMeasure] (hP : ¬ IsLocallyConnectedMetric P) :
    ∃ u : P → EReal, MemNewtonianInfty μ u ∧ ¬ Continuous u ∧ ¬ IsQuasicontinuous μ u := by
  rw [isLocallyConnectedMetric_iff] at hP
  push Not at hP
  obtain ⟨x₀, hx₀⟩ := hP
  rw [isLocallyConnectedAt_iff] at hx₀
  push Not at hx₀
  obtain ⟨r, hr, hno_conn⟩ := hx₀
  let B : Set P := Metric.ball x₀ r
  let E : Set P := connectedComponentIn B x₀
  have hx₀B : x₀ ∈ B := Metric.mem_ball_self hr
  have hx₀E : x₀ ∈ E := mem_connectedComponentIn hx₀B
  have hEB : E ⊆ B := connectedComponentIn_subset B x₀
  have hE_conn : IsConnected E := isConnected_connectedComponentIn_iff.mpr hx₀B
  have hE_eq : E = closure E ∩ B :=
    Subset.antisymm (subset_inter subset_closure hEB) <|
      (isPreconnected_connectedComponentIn.subset_closure (subset_inter subset_closure hEB)
        inter_subset_left).subset_connectedComponentIn ⟨subset_closure hx₀E, hx₀B⟩
        inter_subset_right
  have hE_meas : MeasurableSet E :=
    hE_eq ▸ isClosed_closure.measurableSet.inter Metric.isOpen_ball.measurableSet
  let f : P → ℝ := E.indicator fun x ↦ 1 - dist x x₀ / r
  let u : P → EReal := fun x ↦ (f x : EReal)
  have hf_meas : Measurable f :=
    (continuous_const.sub
      (((continuous_id : Continuous (id : P → P)).dist continuous_const).div_const
        r)).measurable.indicator hE_meas
  have hu_meas : Measurable u := continuous_coe_real_ereal.measurable.comp hf_meas
  have hf_bounds : ∀ x : P, 0 ≤ f x ∧ f x ≤ 1 := by
    intro x
    by_cases hx : x ∈ E
    · have hdist : dist x x₀ < r := Metric.mem_ball.mp (hEB hx)
      have hdiv_nonneg : 0 ≤ dist x x₀ / r := div_nonneg dist_nonneg hr.le
      have hdiv_lt_one : dist x x₀ / r < 1 := (div_lt_one hr).mpr hdist
      simp only [f, indicator_of_mem hx]
      exact ⟨by linarith, by linarith⟩
    · simp [f, hx]
  have hu_linfty : linftyENorm μ u ≤ 1 := by
    refine essSup_le_of_ae_le 1 (Eventually.of_forall fun x ↦ ?_)
    have hb := hf_bounds x
    simp only [u, EReal.abs_def, abs_of_nonneg hb.1]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hb.2
  have hexit_bound : ∀ {γ : ℝ → P}, Metric.IsRectifiableCurve γ →
      ∀ {t₁ t₂ : ℝ}, t₁ ∈ Icc (0 : ℝ) 1 → t₂ ∈ Icc (0 : ℝ) 1 → γ t₁ ∈ E → γ t₂ ∉ E →
        1 - dist (γ t₁) x₀ / r ≤ (eVariationOn γ (Icc 0 1)).toReal / r := by
    intro γ hγ t₁ t₂ ht₁ ht₂ hγt₁ hγt₂
    have hnot_sub : ¬ γ '' Icc (0 : ℝ) 1 ⊆ B := by
      intro hsub
      have hpre : IsPreconnected (γ '' Icc (0 : ℝ) 1) := isPreconnected_Icc.image γ hγ.1
      have hcomp_eq : connectedComponentIn B (γ t₁) = E := (connectedComponentIn_eq hγt₁).symm
      have himg_E : γ '' Icc (0 : ℝ) 1 ⊆ E :=
        hcomp_eq ▸ hpre.subset_connectedComponentIn (mem_image_of_mem γ ht₁) hsub
      exact hγt₂ (himg_E (mem_image_of_mem γ ht₂))
    obtain ⟨_, ⟨t₃, ht₃, rfl⟩, hγt₃_notB⟩ := not_subset.mp hnot_sub
    have hr_le : r ≤ dist (γ t₃) x₀ := not_lt.mp (Metric.mem_ball.not.mp hγt₃_notB)
    have hdist_le_var : dist (γ t₁) (γ t₃) ≤ (eVariationOn γ (Icc 0 1)).toReal := by
      have hed := eVariationOn.edist_le γ ht₁ ht₃
      rw [edist_dist] at hed
      exact (ENNReal.ofReal_le_iff_le_toReal hγ.2).mp hed
    have htri : r - dist (γ t₁) x₀ ≤ dist (γ t₁) (γ t₃) := by
      have := dist_triangle (γ t₃) (γ t₁) x₀
      rw [dist_comm (γ t₃) (γ t₁)] at this
      linarith
    calc 1 - dist (γ t₁) x₀ / r
      _ = (r - dist (γ t₁) x₀) / r := by field_simp [hr.ne']
      _ ≤ (eVariationOn γ (Icc 0 1)).toReal / r :=
        div_le_div_of_nonneg_right (htri.trans hdist_le_var) hr.le
  let g : P → ℝ≥0∞ := fun _ ↦ ENNReal.ofReal (1 / r)
  have hg_ug : IsUpperGradient u g := by
    refine ⟨@measurable_const ℝ≥0∞ P _ (borel P) _, fun γ hγ ↦ ?_⟩
    rw [curveELIntegral_const hγ.1, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / r),
      one_div_mul_eq_div, erealAbsSub_coe_coe]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    by_cases h0 : γ 0 ∈ E <;> by_cases h1 : γ 1 ∈ E
    · simp only [f, indicator_of_mem h0, indicator_of_mem h1]
      have hsub : |(1 - dist (γ 0) x₀ / r) - (1 - dist (γ 1) x₀ / r)| =
          |dist (γ 1) x₀ - dist (γ 0) x₀| / r := by
        have hring : (1 - dist (γ 0) x₀ / r) - (1 - dist (γ 1) x₀ / r) =
            (dist (γ 1) x₀ - dist (γ 0) x₀) / r := by ring
        rw [hring, abs_div, abs_of_pos hr]
      rw [hsub]
      have hdist01 : |dist (γ 1) x₀ - dist (γ 0) x₀| ≤ (eVariationOn γ (Icc 0 1)).toReal := by
        refine (abs_dist_sub_le (γ 1) (γ 0) x₀).trans ?_
        have hed := eVariationOn.edist_le γ h1_mem h0_mem
        rw [edist_dist] at hed
        exact (ENNReal.ofReal_le_iff_le_toReal hγ.1.2).mp hed
      exact div_le_div_of_nonneg_right hdist01 hr.le
    · have hpos : 0 ≤ 1 - dist (γ 0) x₀ / r := by
        simpa [f, h0] using (hf_bounds (γ 0)).1
      rw [show |f (γ 0) - f (γ 1)| = 1 - dist (γ 0) x₀ / r by
        simp only [f, indicator_of_mem h0, indicator_of_notMem h1, sub_zero, abs_of_nonneg hpos]]
      exact hexit_bound hγ.1 h0_mem h1_mem h0 h1
    · have hpos : 0 ≤ 1 - dist (γ 1) x₀ / r := by
        simpa [f, h1] using (hf_bounds (γ 1)).1
      rw [show |f (γ 0) - f (γ 1)| = 1 - dist (γ 1) x₀ / r by
        simp only [f, indicator_of_notMem h0, indicator_of_mem h1, zero_sub, abs_neg,
          abs_of_nonneg hpos]]
      exact hexit_bound hγ.1 h1_mem h0_mem h1 h0
    · simp only [f, indicator_of_notMem h0, indicator_of_notMem h1, sub_self, abs_zero]
      exact div_nonneg ENNReal.toReal_nonneg hr.le
  have hu_mem : MemNewtonianInfty μ u := by
    rw [memNewtonianInfty_iff_exists_isUpperGradient]
    refine ⟨hu_meas, hu_linfty.trans_lt ENNReal.one_lt_top, g, hg_ug, ?_⟩
    exact (essSup_le_of_ae_le _ (Eventually.of_forall fun _ ↦ le_rfl)).trans_lt
      ENNReal.ofReal_lt_top
  have hu_not_cont : ¬ Continuous u := by
    intro hu_cont
    have hpre : u ⁻¹' Ioi (0 : EReal) = E := by
      ext x
      by_cases hx : x ∈ E
      · have hdist : dist x x₀ < r := Metric.mem_ball.mp (hEB hx)
        have hpos : (0 : ℝ) < 1 - dist x x₀ / r := sub_pos.mpr ((div_lt_one hr).mpr hdist)
        simp only [mem_preimage, mem_Ioi, u, f, indicator_of_mem hx, hx, iff_true]
        exact_mod_cast hpos
      · simp [u, f, hx]
    have hE_open : IsOpen E := hpre ▸ isOpen_Ioi.preimage hu_cont
    exact hno_conn E (hE_open.mem_nhds hx₀E) hEB hE_conn
  exact ⟨u, hu_mem, hu_not_cont, mt IsQuasicontinuous.continuous hu_not_cont⟩

/-- If a metric measure space $(P, \mu)$ with `[OpensMeasurableSpace P]` and `[μ.IsOpenPosMeasure]`
is not locally connected (`¬ LocallyConnectedSpace P`), then there exists a function
$u \in N^{1,\infty}(\mathcal{P})$ that is neither continuous nor quasicontinuous. -/
theorem exists_memNewtonianInfty_not_isQuasicontinuous_of_not_locallyConnectedSpace
    (μ : Measure P) [μ.IsOpenPosMeasure] (hP : ¬ LocallyConnectedSpace P) :
    ∃ u : P → EReal, MemNewtonianInfty μ u ∧ ¬ Continuous u ∧ ¬ IsQuasicontinuous μ u :=
  exists_memNewtonianInfty_not_isQuasicontinuous_of_not_isLocallyConnectedMetric μ
    (isLocallyConnectedMetric_iff_locallyConnectedSpace.not.mpr hP)

end NotLocallyConnected

/-! ### Component separation dichotomy and the harmonic comb counterexample -/

section ComponentSeparation

/-- When no point of $P$ belongs to the closure of the complement of its connected component, all
connected components are open and continuity of any map $u : P \to Y$ is equivalent to continuity
on each connected component separately. -/
theorem continuous_iff_forall_continuousOn_connectedComponent {P Y : Type*} [TopologicalSpace P]
    [TopologicalSpace Y] (h : ∀ x : P, x ∉ closure (connectedComponent x)ᶜ) {u : P → Y} :
    Continuous u ↔ ∀ x : P, ContinuousOn u (connectedComponent x) := by
  have hopen := forall_isOpen_connectedComponent_iff_notMem_closure_compl.mpr h
  refine ⟨fun hu _ ↦ hu.continuousOn, fun hu ↦ continuous_iff_continuousAt.mpr fun x ↦ ?_⟩
  exact (hu x).continuousAt ((hopen x).mem_nhds mem_connectedComponent)

/-- If a point $x \in P$ belongs to the closure of the complement of its connected component, then
$P$ is not locally connected at $x$. -/
theorem not_isLocallyConnectedAt_of_mem_closure_compl_connectedComponent {P : Type*}
    [MetricSpace P] {x : P} (hx : x ∈ closure (connectedComponent x)ᶜ) :
    ¬ IsLocallyConnectedAt x := by
  intro hlc
  obtain ⟨G, hG_nhds, _, hG_conn⟩ := hlc zero_lt_one
  exact not_exists_mem_nhds_isConnected_of_mem_closure_compl_connectedComponent hx
    ⟨G, hG_nhds, hG_conn⟩

/-- If some point $x \in P$ lies in the closure of the complement of its connected component, then
$P$ fails local connectedness at some point and `LocallyConnectedSpace P` fails. -/
theorem exists_not_isLocallyConnectedAt_of_exists_mem_closure_compl {P : Type*} [MetricSpace P]
    (h : ∃ x : P, x ∈ closure (connectedComponent x)ᶜ) :
    (∃ x : P, ¬ IsLocallyConnectedAt x) ∧ ¬ LocallyConnectedSpace P := by
  obtain ⟨x, hx⟩ := h
  exact ⟨⟨x, not_isLocallyConnectedAt_of_mem_closure_compl_connectedComponent hx⟩,
    not_locallyConnectedSpace_of_mem_closure_compl_connectedComponent hx⟩

/-- On a metric measure space with `[μ.IsOpenPosMeasure]` whose connected components are well
separated (`∀ x, x ∉ closure (connectedComponent x)ᶜ`), $C_\infty$-quasicontinuity of
$u : P \to \mathrm{EReal}$ is equivalent to continuity on each connected component separately. -/
theorem isQuasicontinuous_iff_forall_continuousOn_connectedComponent {P : Type*} [MetricSpace P]
    [MeasurableSpace P] {μ : Measure P} [μ.IsOpenPosMeasure]
    (h : ∀ x : P, x ∉ closure (connectedComponent x)ᶜ) {u : P → EReal} :
    IsQuasicontinuous μ u ↔ ∀ x : P, ContinuousOn u (connectedComponent x) :=
  isQuasicontinuous_iff_continuous.trans
    (continuous_iff_forall_continuousOn_connectedComponent h)

/-- On a metric measure space with `[OpensMeasurableSpace P]` and `[μ.IsOpenPosMeasure]`, if some
point $x \in P$ lies in the closure of the complement of its connected component, then there exists
$u \in N^{1,\infty}(\mathcal{P})$ that is neither continuous nor quasicontinuous. -/
theorem exists_memNewtonianInfty_not_isQuasicontinuous_of_exists_mem_closure_compl {P : Type*}
    [MetricSpace P] [MeasurableSpace P] [OpensMeasurableSpace P] (μ : Measure P)
    [μ.IsOpenPosMeasure] (h : ∃ x : P, x ∈ closure (connectedComponent x)ᶜ) :
    ∃ u : P → EReal, MemNewtonianInfty μ u ∧ ¬ Continuous u ∧ ¬ IsQuasicontinuous μ u :=
  exists_memNewtonianInfty_not_isQuasicontinuous_of_not_locallyConnectedSpace μ
    (exists_not_isLocallyConnectedAt_of_exists_mem_closure_compl h).2

/-- `harmonicCombMeasure` is finite on all metric balls in `HarmonicComb`. -/
theorem harmonicCombMeasure_isFiniteMeasureOnBalls :
    IsFiniteMeasureOnBalls harmonicCombMeasure :=
  inferInstance

/-- Self-contained verification on `(HarmonicComb, harmonicCombMeasure)` that all standing
metric-measure assumptions hold on a compact connected space whose global connected components are
all open, while local connectedness fails and there exists a function in $N^{1,\infty}$ that is
neither continuous nor quasicontinuous. -/
theorem harmonicComb_standingAssumptions_and_counterexample :
    CompactSpace HarmonicComb ∧
      ConnectedSpace HarmonicComb ∧
      OpensMeasurableSpace HarmonicComb ∧
      harmonicCombMeasure.IsComplete ∧
      harmonicCombMeasure.OuterRegular ∧
      harmonicCombMeasure.IsOpenPosMeasure ∧
      IsFiniteMeasureOnBalls harmonicCombMeasure ∧
      (∀ x : HarmonicComb, IsOpen (connectedComponent x)) ∧
      ¬ LocallyConnectedSpace HarmonicComb ∧
      ∃ u : HarmonicComb → EReal,
        MemNewtonianInfty harmonicCombMeasure u ∧
          ¬ Continuous u ∧
          ¬ IsQuasicontinuous harmonicCombMeasure u :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    harmonicCombMeasure_isFiniteMeasureOnBalls, harmonicComb_isOpen_connectedComponent,
    not_locallyConnectedSpace_harmonicComb,
    exists_memNewtonianInfty_not_isQuasicontinuous_of_not_locallyConnectedSpace
      harmonicCombMeasure not_locallyConnectedSpace_harmonicComb⟩

end ComponentSeparation

end Papers.arxiv_2605_22674
