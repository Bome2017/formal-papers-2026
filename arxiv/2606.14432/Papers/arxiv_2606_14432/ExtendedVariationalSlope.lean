module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Cyril Aubin-Frankowski, Giacomo
   Enrico Sodini, Ulisse Stefanelli, "The Brezis-Ekeland-Nayroles principle in metric spaces:
   time-continuous setting", arXiv:2606.14432, https://arxiv.org/abs/2606.14432v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14432.BENPrinciple

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Section 6: Extension Without Assumption `(2.5)`

This module formalizes the extension of the variational slope characterization and the metric
Brezis-Ekeland-Nayroles principle when the global `μ`-slope representation `localSlope φ =
muSlope q μ₀ φ` may fail (`μ₀ = ∞`), following Section 6 (`\label{sec:beyond}`) of
Aubin-Frankowski, Sodini, and Stefanelli (`arXiv:2606.14432`), proved in Lean with standard axioms.

## Main declarations

* `Papers.«arxiv-2606.14432».minimalSlopeMu`:
  the minimal slope parameter `μ₀ ∈ [0, ∞]` such that `localSlope φ = muSlope q μ₀ φ`, together with
  attainment when `minimalSlopeMu q φ < ⊤`.
* `Papers.«arxiv-2606.14432».antitoneOn_muSlope`,
  `Papers.«arxiv-2606.14432».localSlope_le_muSlope`,
  `Papers.«arxiv-2606.14432».muSlope_le_globalSlope`,
  `Papers.«arxiv-2606.14432».tendsto_muSlope_atTop`,
  `Papers.«arxiv-2606.14432».tendsto_muSlope_nhdsWithin_zero`,
  `Papers.«arxiv-2606.14432».localSlope_eq_muSlope_of_minimalSlopeMu_le`, and
  `Papers.«arxiv-2606.14432».measurable_localSlope_of_isDrivingEnergy`:
  monotonicity, bounds, limits as `μ → ∞` and `μ → 0⁺`, stabilization above `μ₀`, and Borel
  measurability of `localSlope φ` without assuming `minimalSlopeMu q φ < ⊤`.
* `Papers.«arxiv-2606.14432».IsPenaltyGauge`, `Papers.«arxiv-2606.14432».indicatorZeroGauge`,
  `Papers.«arxiv-2606.14432».tildeERaw`, and `Papers.«arxiv-2606.14432».tildeE`:
  admissible penalty gauges `h : [0, ∞] → [0, ∞]`, the literal source formula `tildeERaw` (which
  takes the empty infimum `⊤` when `μ₀ = 0`), the repaired functional `tildeE`, and equivalence
  whenever `0 < minimalSlopeMu q φ`.
* `Papers.«arxiv-2606.14432».localSlope_le_iff_tildeE_eq_zero` and
  `Papers.«arxiv-2606.14432».tildeE_eq_zero_iff`:
  variational characterization of `localSlope` without `μ₀ < ∞` (Proposition 6.2).
* `Papers.«arxiv-2606.14432».tildeFunctionalE`, `Papers.«arxiv-2606.14432».tildeFunctionalG`,
  `Papers.«arxiv-2606.14432».tildeFunctionalH`,
  `Papers.«arxiv-2606.14432».brezisEkelandNayroles_beyond_equiv`, and
  `Papers.«arxiv-2606.14432».tildeE_eq_zero_iff_reducedE_eq_zero_of_minimalSlopeMu_lt_top`:
  time-continuous functionals, null-minimization equivalence under `IsStrongUpperGradient φ
  (localSlope φ)` (Proposition 6.3), and agreement with `reducedE` / `functionalG` when `μ₀ < ∞`
  (Proposition 6.4).
* `Papers.«arxiv-2606.14432».minimalSlopeMu_doubleWell_eq_top` and
  `Papers.«arxiv-2606.14432».brezisEkelandNayroles_beyond_doubleWell_nonvacuous`:
  double-well potential `φ(x) = (x² - 1)²` with `q = 3`, showing `minimalSlopeMu 3 φ = ⊤` while all
  hypotheses of Section 6 hold jointly.

## Source correspondence

* `AFSS26.tex`, Section 6 (`\label{sec:beyond}`, lines 1187–1202):
  `minimalSlopeMu`, `minimalSlopeMu_lt_top_iff`, `minimalSlopeMu_eq_top_iff`,
  `localSlope_eq_muSlope_minimalSlopeMu_toReal`.
* Proposition 6.1 (equations `(6.2)`–`(6.5)`, `\label{eq:mu0,eq:mu1,eq:mu2,eq:mu3}`,
  lines 1209–1273): `antitone_muSlope`, `antitoneOn_muSlope`, `localSlope_le_muSlope`,
  `muSlope_le_globalSlope`, `tendsto_muSlope_atTop`, `tendsto_muSlope_nhdsWithin_zero`,
  `localSlope_eq_muSlope_of_minimalSlopeMu_le`, `measurable_localSlope_of_isDrivingEnergy`,
  `aemeasurable_localSlope_comp`.
* Penalty gauge `h` and equation `(6.7)` (`\label{eq:nuovo}`, lines 1294–1304):
  `IsPenaltyGauge`, `IsPenaltyGauge.pos_of_pos`, `indicatorZeroGauge`,
  `isPenaltyGauge_indicatorZeroGauge`, `tildeERaw`, `tildeERaw_quadratic_zero_eq_top`, `tildeE`,
  `tildeE_eq_tildeERaw_of_minimalSlopeMu_eq_top`,
  `tildeERaw_eq_zero_iff_tildeE_eq_zero_of_minimalSlopeMu_pos`,
  `tildeERaw_indicatorZeroGauge_eq_tildeE_of_minimalSlopeMu_pos`.
* Proposition 6.2 (`\label{prop:char2}`, equation `(6.8)`, lines 1308–1334):
  `localSlope_le_iff_tildeE_eq_zero`, `tildeE_eq_zero_iff`.
* Time-continuous functionals and Proposition 6.3 (`\label{prop:BEN2}`, lines 1339–1377):
  `tildeFunctionalE`, `tildeFunctionalG`, `tildeFunctionalH`, `measurable_tildeE`,
  `tildeFunctionalH_nonneg`, `tildeFunctionalG_nonneg_of_mem_admissibleTrajectories`,
  `brezisEkelandNayroles_beyond_equiv`, `ae_eq_localSlope_of_tildeFunctionalG_eq_zero`.
* Proposition 6.4 (`Case \mu_0 < \infty`, lines 1386–1390):
  `tildeE_eq_zero_iff_reducedE_eq_zero_of_minimalSlopeMu_lt_top`,
  `tildeFunctionalG_eq_of_minimalSlopeMu_lt_top`,
  `tildeFunctionalG_eq_on_admissibleTrajectories_of_minimalSlopeMu_lt_top`.

## Formalization notes

* Equation `(6.7)` (`\label{eq:nuovo}`, line 1302): the infimum is written over `μ₀ ≥ μ ∈ ℚ₊`.
  When `μ₀ = 0` (for example `φ(x) = x² / 2` on `ℝ`), the index set `{μ ∈ ℚ₊ : μ ≤ 0}` is empty,
  so the literal infimum `tildeERaw` equals `+∞` even at `(α, u) = (0, 0)` where
  `localSlope φ 0 = 0`. Removing the redundant upper constraint `μ ≤ μ₀` yields `tildeE`, which
  agrees with `tildeERaw` on `{tildeE = 0}` (and everywhere for the indicator gauge) whenever
  `0 < μ₀ ≤ ∞`, while also validating Proposition 6.2 when `μ₀ = 0`. See
  `## Formalization Notes` in `Papers/arxiv-2606.14432/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14432

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Interval

/-! ### Minimal Slope Parameter `μ₀ ∈ [0, ∞]` and Properties of `muSlope` -/

section MinimalSlopeAndMuSlope

/-- Minimal slope parameter `μ₀ ∈ [0, ∞]` such that `localSlope φ = muSlope q μ₀ φ`, set to `⊤`
when no such finite parameter exists. -/
@[expose] def minimalSlopeMu {U : Type*} [MetricSpace U] (q : ℝ) (φ : U → EReal) : ℝ≥0∞ :=
  sInf {m : ℝ≥0∞ | ∃ μ : ℝ, 0 ≤ μ ∧ ENNReal.ofReal μ = m ∧ localSlope φ = muSlope q μ φ}

/-- Defining formula for `minimalSlopeMu`. -/
theorem minimalSlopeMu_def {U : Type*} [MetricSpace U] (q : ℝ) (φ : U → EReal) :
    minimalSlopeMu q φ =
      sInf {m : ℝ≥0∞ | ∃ μ : ℝ, 0 ≤ μ ∧ ENNReal.ofReal μ = m ∧ localSlope φ = muSlope q μ φ} :=
  rfl

/-- `minimalSlopeMu q φ < ⊤` holds if and only if `localSlope φ = muSlope q μ φ` for some
`0 ≤ μ`. -/
theorem minimalSlopeMu_lt_top_iff {U : Type*} [MetricSpace U] (q : ℝ) (φ : U → EReal) :
    minimalSlopeMu q φ < ⊤ ↔ ∃ μ : ℝ, 0 ≤ μ ∧ localSlope φ = muSlope q μ φ := by
  rw [minimalSlopeMu_def, sInf_lt_iff]
  constructor
  · rintro ⟨m, ⟨μ, hμ, _, heq⟩, _⟩
    exact ⟨μ, hμ, heq⟩
  · rintro ⟨μ, hμ, heq⟩
    exact ⟨ENNReal.ofReal μ, ⟨μ, hμ, rfl, heq⟩, ENNReal.ofReal_lt_top⟩

/-- `minimalSlopeMu q φ = ⊤` holds if and only if no `0 ≤ μ` satisfies
`localSlope φ = muSlope q μ φ`. -/
theorem minimalSlopeMu_eq_top_iff {U : Type*} [MetricSpace U] (q : ℝ) (φ : U → EReal) :
    minimalSlopeMu q φ = ⊤ ↔ ∀ μ : ℝ, 0 ≤ μ → localSlope φ ≠ muSlope q μ φ := by
  rw [← not_lt_top_iff, minimalSlopeMu_lt_top_iff]
  push Not
  rfl

/-- Global antitonicity of `μ ↦ muSlope q μ φ u` on `ℝ`. -/
theorem antitone_muSlope {U : Type*} [MetricSpace U] (q : ℝ) (φ : U → EReal) (u : U) :
    Antitone (fun μ ↦ muSlope q μ φ u) := by
  intro μ₁ μ₂ hμ
  dsimp only
  by_cases hu : φ u = ⊤
  · simp [muSlope_of_eq_top _ _ hu]
  · rw [muSlope_of_ne_top q μ₁ hu, muSlope_of_ne_top q μ₂ hu]
    refine iSup₂_mono fun v _ ↦ ENNReal.ofReal_le_ofReal ?_
    have hpow : 0 ≤ dist u v ^ (q - 1) := Real.rpow_nonneg dist_nonneg (q - 1)
    have hmul : μ₁ * dist u v ^ (q - 1) ≤ μ₂ * dist u v ^ (q - 1) :=
      mul_le_mul_of_nonneg_right hμ hpow
    linarith

/-- Antitonicity of `μ ↦ muSlope q μ φ u` on `[0, ∞)` (equation `(6.2)`). -/
theorem antitoneOn_muSlope {U : Type*} [MetricSpace U] (q : ℝ) (φ : U → EReal) (u : U) :
    AntitoneOn (fun μ ↦ muSlope q μ φ u) (Ici 0) :=
  (antitone_muSlope q φ u).antitoneOn (Ici 0)

/-- When `minimalSlopeMu q φ < ⊤`, the infimum is attained: `localSlope φ` agrees with
`muSlope q (minimalSlopeMu q φ).toReal φ`. -/
theorem localSlope_eq_muSlope_minimalSlopeMu_toReal {U : Type*} [MetricSpace U] {q : ℝ}
    {φ : U → EReal} (hfin : minimalSlopeMu q φ < ⊤) :
    localSlope φ = muSlope q (minimalSlopeMu q φ).toReal φ := by
  obtain ⟨μ₁, hμ₁, heq₁⟩ := (minimalSlopeMu_lt_top_iff q φ).1 hfin
  let μ₀ : ℝ := (minimalSlopeMu q φ).toReal
  have hμ₀_nn : 0 ≤ μ₀ := ENNReal.toReal_nonneg
  have hofReal_μ₀ : ENNReal.ofReal μ₀ = minimalSlopeMu q φ := ENNReal.ofReal_toReal hfin.ne
  have hle_μ₁ : μ₀ ≤ μ₁ := by
    have h1 : minimalSlopeMu q φ ≤ ENNReal.ofReal μ₁ :=
      sInf_le ⟨μ₁, hμ₁, rfl, heq₁⟩
    rw [← hofReal_μ₀, ENNReal.ofReal_le_ofReal_iff hμ₁] at h1
    exact h1
  ext u
  refine le_antisymm ?_ ?_
  · rw [heq₁]
    exact antitone_muSlope q φ u hle_μ₁
  · by_cases hu : φ u = ⊤
    · simp [localSlope_of_eq_top hu]
    · rw [muSlope_of_ne_top q μ₀ hu]
      refine iSup₂_le fun v hvu ↦ ?_
      by_cases hsl_top : localSlope φ u = ⊤
      · rw [hsl_top]; exact le_top
      · let A : ℝ := (if φ v = ⊤ then 0 else max ((φ u).toReal - (φ v).toReal) 0) / dist u v
        let B : ℝ := dist u v ^ (q - 1)
        have hB_nn : 0 ≤ B := Real.rpow_nonneg dist_nonneg (q - 1)
        suffices hreal : A - μ₀ * B ≤ (localSlope φ u).toReal by
          calc ENNReal.ofReal (A - μ₀ * B)
              ≤ ENNReal.ofReal (localSlope φ u).toReal := ENNReal.ofReal_le_ofReal hreal
            _ = localSlope φ u := ENNReal.ofReal_toReal hsl_top
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
        · have h1 : ENNReal.ofReal (A - μ₁ * B) ≤ muSlope q μ₁ φ u := by
            rw [muSlope_of_ne_top q μ₁ hu]
            exact le_iSup₂ (f := fun w (_ : w ≠ u) ↦ ENNReal.ofReal
              ((if φ w = ⊤ then 0 else max ((φ u).toReal - (φ w).toReal) 0) / dist u w -
                μ₁ * dist u w ^ (q - 1))) v hvu
          rw [← heq₁] at h1
          have h2 : A - μ₁ * B ≤ (localSlope φ u).toReal :=
            (ENNReal.ofReal_le_iff_le_toReal hsl_top).1 h1
          rw [← hB0, mul_zero, sub_zero] at h2 ⊢
          linarith
        · let δ : ℝ := ε / B
          have hδ : 0 < δ := div_pos hε hB_pos
          have hμ₀δ_pos : 0 < μ₀ + δ := add_pos_of_nonneg_of_pos hμ₀_nn hδ
          have hlt_inf : minimalSlopeMu q φ < ENNReal.ofReal (μ₀ + δ) := by
            rw [← hofReal_μ₀]
            exact (ENNReal.ofReal_lt_ofReal_iff hμ₀δ_pos).2 (by linarith)
          rw [minimalSlopeMu_def, sInf_lt_iff] at hlt_inf
          obtain ⟨m, ⟨μ, hμ_nn, rfl, heq_μ⟩, hm_lt⟩ := hlt_inf
          have hμ_lt : μ < μ₀ + δ := (ENNReal.ofReal_lt_ofReal_iff hμ₀δ_pos).1 hm_lt
          have h1 : ENNReal.ofReal (A - μ * B) ≤ muSlope q μ φ u := by
            rw [muSlope_of_ne_top q μ hu]
            exact le_iSup₂ (f := fun w (_ : w ≠ u) ↦ ENNReal.ofReal
              ((if φ w = ⊤ then 0 else max ((φ u).toReal - (φ w).toReal) 0) / dist u w -
                μ * dist u w ^ (q - 1))) v hvu
          rw [← heq_μ] at h1
          have h2 : A - μ * B ≤ (localSlope φ u).toReal :=
            (ENNReal.ofReal_le_iff_le_toReal hsl_top).1 h1
          have hmul_lt : μ * B < (μ₀ + δ) * B := mul_lt_mul_of_pos_right hμ_lt hB_pos
          have hδB : δ * B = ε := div_mul_cancel₀ ε hB_pos.ne'
          linarith

/-- Lower bound `localSlope φ u ≤ muSlope q μ φ u` for any `1 < q`, `μ : ℝ`, and `u : U` when `φ`
never takes `⊥` (first inequality in `(6.3)`). -/
theorem localSlope_le_muSlope {U : Type*} [MetricSpace U] {q : ℝ} (hq : 1 < q)
    {φ : U → EReal} (hbot : ∀ w, φ w ≠ ⊥) (μ : ℝ) (u : U) :
    localSlope φ u ≤ muSlope q μ φ u := by
  by_cases hu : φ u = ⊤
  · rw [localSlope_of_eq_top hu, muSlope_of_eq_top q μ hu]
  by_cases hmu_top : muSlope q μ φ u = ⊤
  · rw [hmu_top]; exact le_top
  rw [localSlope_of_ne_top hu]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let M : ℝ := (muSlope q μ φ u).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hmu_eq : muSlope q μ φ u = ENNReal.ofReal M := (ENNReal.ofReal_toReal hmu_top).symm
  rw [hmu_eq, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_add hM_nn (NNReal.coe_nonneg ε)]
  refine TauCeti.descendingSlope_le_of_eventually_le ?_
  have hq1 : 0 < q - 1 := sub_pos.2 hq
  have htend : Tendsto (fun v : U ↦ |μ| * dist u v ^ (q - 1)) (𝓝[≠] u) (𝓝 0) := by
    have hc : Continuous fun v : U ↦ |μ| * dist u v ^ (q - 1) :=
      continuous_const.mul ((continuous_const.dist continuous_id).rpow_const fun _ ↦ Or.inr hq1.le)
    have h0 : |μ| * dist u u ^ (q - 1) = 0 := by
      simp [dist_self, Real.zero_rpow hq1.ne']
    have h1 := (hc.tendsto u).mono_left (nhdsWithin_le_nhds (s := {u}ᶜ))
    rwa [h0] at h1
  have hev_pen : ∀ᶠ v in 𝓝[≠] u, |μ| * dist u v ^ (q - 1) < (ε : ℝ) :=
    htend.eventually (gt_mem_nhds (NNReal.coe_pos.2 hε))
  filter_upwards [hev_pen, self_mem_nhdsWithin] with v hpen hvu
  have hvu' : v ≠ u := hvu
  have hd_pos : 0 < dist u v := dist_pos.2 hvu'.symm
  rw [edist_dist, ← ENNReal.ofReal_mul (add_nonneg hM_nn (NNReal.coe_nonneg ε))]
  by_cases hv : φ v = ⊤
  · rw [hv, EReal.sub_top, EReal.toENNReal_bot]
    exact bot_le
  · have hφu : φ u = ((φ u).toReal : EReal) := (EReal.coe_toReal hu (hbot u)).symm
    have hφv : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv (hbot v)).symm
    have hsub : (φ u - φ v).toENNReal = ENNReal.ofReal ((φ u).toReal - (φ v).toReal) := by
      conv_lhs => rw [hφu, hφv]
      rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
    rw [hsub]
    refine ENNReal.ofReal_le_ofReal ?_
    have hterm_le : ENNReal.ofReal (max ((φ u).toReal - (φ v).toReal) 0 / dist u v -
        μ * dist u v ^ (q - 1)) ≤ muSlope q μ φ u := by
      rw [muSlope_of_ne_top q μ hu]
      exact le_iSup₂_of_le v hvu' (by simp [hv])
    have hreal_le : max ((φ u).toReal - (φ v).toReal) 0 / dist u v -
        μ * dist u v ^ (q - 1) ≤ M :=
      (ENNReal.ofReal_le_iff_le_toReal hmu_top).1 hterm_le
    have hpow_nn : 0 ≤ dist u v ^ (q - 1) := Real.rpow_nonneg dist_nonneg (q - 1)
    have hμ_bound : μ * dist u v ^ (q - 1) ≤ |μ| * dist u v ^ (q - 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self μ) hpow_nn
    have hdiv_le : ((φ u).toReal - (φ v).toReal) / dist u v ≤ M + (ε : ℝ) := by
      have h1 : ((φ u).toReal - (φ v).toReal) / dist u v ≤
          max ((φ u).toReal - (φ v).toReal) 0 / dist u v :=
        div_le_div_of_nonneg_right (le_max_left _ _) hd_pos.le
      linarith
    exact (div_le_iff₀ hd_pos).1 hdiv_le

/-- Upper bound `muSlope q μ φ u ≤ globalSlope φ u` for `0 ≤ μ` when `φ` never takes `⊥`
(second inequality in `(6.3)`). -/
theorem muSlope_le_globalSlope {U : Type*} [MetricSpace U] (q : ℝ) {φ : U → EReal}
    (hbot : ∀ w, φ w ≠ ⊥) {μ : ℝ} (hμ : 0 ≤ μ) (u : U) :
    muSlope q μ φ u ≤ globalSlope φ u := by
  calc muSlope q μ φ u
      ≤ muSlope q 0 φ u := antitone_muSlope q φ u hμ
    _ = globalSlope φ u := muSlope_zero_eq_globalSlope q hbot u

/-- Asymptotic convergence `lim_{μ → ∞} muSlope q μ φ u = localSlope φ u` under `IsDrivingEnergy φ`
and `1 < q` (equation `(6.4)`). -/
theorem tendsto_muSlope_atTop {U : Type*} [MetricSpace U] {q : ℝ} (hq : 1 < q)
    {φ : U → EReal} (hφ : IsDrivingEnergy φ) (u : U) :
    Tendsto (fun μ ↦ muSlope q μ φ u) atTop (𝓝 (localSlope φ u)) := by
  by_cases hsl_top : localSlope φ u = ⊤
  · rw [hsl_top]
    have heq : (fun μ ↦ muSlope q μ φ u) = fun _ ↦ (⊤ : ℝ≥0∞) := funext fun μ ↦
      top_unique (hsl_top ▸ localSlope_le_muSlope hq hφ.ne_bot μ u)
    rw [heq]
    exact tendsto_const_nhds
  · have hu : φ u ≠ ⊤ := fun htop ↦ hsl_top (localSlope_of_eq_top htop)
    rw [tendsto_order]
    refine ⟨fun a ha ↦ Eventually.of_forall fun μ ↦ ha.trans_le
      (localSlope_le_muSlope hq hφ.ne_bot μ u), fun b hb ↦ ?_⟩
    let M : ℝ := (localSlope φ u).toReal
    have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
    have hsl_eq : localSlope φ u = ENNReal.ofReal M := (ENNReal.ofReal_toReal hsl_top).symm
    obtain ⟨ε, hε, hMε_lt_b⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal (M + 2 * ε) < b := by
      rcases eq_or_ne b ⊤ with rfl | hb_top
      · exact ⟨1, zero_lt_one, ENNReal.ofReal_lt_top⟩
      · have hM_lt_b : M < b.toReal := by
          rw [hsl_eq] at hb
          exact (ENNReal.ofReal_lt_iff_lt_toReal hM_nn hb_top).1 hb
        let ε : ℝ := (b.toReal - M) / 3
        refine ⟨ε, by dsimp [ε]; linarith, ?_⟩
        rw [ENNReal.ofReal_lt_iff_lt_toReal (by dsimp [ε]; linarith) hb_top]
        dsimp [ε]; linarith
    have hsl_ev : ∀ᶠ v in 𝓝[≠] u,
        (φ u - φ v).toENNReal / edist u v < ENNReal.ofReal (M + ε) := by
      have hlt : TauCeti.descendingSlope φ u < ENNReal.ofReal (M + ε) := by
        rw [← localSlope_of_ne_top hu, hsl_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos hM_nn hε)).2 (by linarith)
      rw [TauCeti.descendingSlope_def] at hlt
      exact Filter.eventually_lt_of_limsup_lt hlt
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hsl_ev
    obtain ⟨r, hr_pos, hr_ball⟩ := hsl_ev
    have hq1 : 0 < q - 1 := sub_pos.2 hq
    let μ₀ : ℝ := max 1 ((φ u).toReal / r ^ q)
    have hμ₀_pos : 0 < μ₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    filter_upwards [eventually_ge_atTop μ₀] with μ hμ
    have hμ_pos : 0 < μ := hμ₀_pos.trans_le hμ
    have hmu_le : muSlope q μ φ u ≤ ENNReal.ofReal (M + ε) := by
      rw [muSlope_of_ne_top q μ hu]
      refine iSup₂_le fun v hvu ↦ ?_
      by_cases hv : φ v = ⊤
      · simp only [hv, ↓reduceIte, zero_div, zero_sub]
        have hnp : -(μ * dist u v ^ (q - 1)) ≤ 0 :=
          neg_nonpos.2 (mul_nonneg hμ_pos.le (Real.rpow_nonneg dist_nonneg (q - 1)))
        rw [ENNReal.ofReal_of_nonpos hnp]
        exact bot_le
      · simp only [hv, ↓reduceIte]
        have hd_pos : 0 < dist u v := dist_pos.2 hvu.symm
        by_cases hdv_lt : dist u v < r
        · have hv_mem : v ∈ Metric.ball u r := by
            rwa [Metric.mem_ball, dist_comm]
          have hquot := hr_ball hv_mem hvu
          have hφu : φ u = ((φ u).toReal : EReal) := (EReal.coe_toReal hu (hφ.ne_bot u)).symm
          have hφv : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv (hφ.ne_bot v)).symm
          have hsub : (φ u - φ v).toENNReal = ENNReal.ofReal ((φ u).toReal - (φ v).toReal) := by
            conv_lhs => rw [hφu, hφv]
            rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
          rw [hsub, edist_dist, ← ENNReal.ofReal_div_of_pos hd_pos] at hquot
          have hMε_pos : 0 < M + ε := add_pos_of_nonneg_of_pos hM_nn hε
          have hquot_lt := (ENNReal.ofReal_lt_ofReal_iff hMε_pos).1 hquot
          have hreal_q : ((φ u).toReal - (φ v).toReal) / dist u v ≤ M + ε := hquot_lt.le
          have hmax_le : max ((φ u).toReal - (φ v).toReal) 0 / dist u v ≤ M + ε := by
            rcases le_or_gt ((φ u).toReal - (φ v).toReal) 0 with hnp | hp
            · rw [max_eq_right hnp, zero_div]; exact hMε_pos.le
            · rw [max_eq_left hp.le]; exact hreal_q
          have hpen_nn : 0 ≤ μ * dist u v ^ (q - 1) :=
            mul_nonneg hμ_pos.le (Real.rpow_nonneg dist_nonneg (q - 1))
          exact ENNReal.ofReal_le_ofReal (by linarith)
        · have hr_le : r ≤ dist u v := le_of_not_gt hdv_lt
          have hφv_nn : 0 ≤ (φ v).toReal :=
            EReal.coe_le_coe_iff.1 ((EReal.coe_toReal hv (hφ.ne_bot v)).symm ▸ hφ.nonneg v)
          have hφu_nn : 0 ≤ (φ u).toReal :=
            EReal.coe_le_coe_iff.1 ((EReal.coe_toReal hu (hφ.ne_bot u)).symm ▸ hφ.nonneg u)
          have hnum_le : max ((φ u).toReal - (φ v).toReal) 0 ≤ (φ u).toReal :=
            max_le (by linarith) hφu_nn
          have hdiv_le : max ((φ u).toReal - (φ v).toReal) 0 / dist u v ≤ (φ u).toReal / r :=
            div_le_div₀ hφu_nn hnum_le hr_pos hr_le
          have hrpow_le : r ^ (q - 1) ≤ dist u v ^ (q - 1) :=
            Real.rpow_le_rpow hr_pos.le hr_le hq1.le
          have hμ_ge : (φ u).toReal / r ^ q ≤ μ := (le_max_right _ _).trans hμ
          have hrq_pos : 0 < r ^ q := Real.rpow_pos_of_pos hr_pos q
          have hrq_split : r ^ q = r * r ^ (q - 1) := by
            conv_lhs => rw [show q = 1 + (q - 1) by ring, Real.rpow_add hr_pos, Real.rpow_one]
          have hpen_ge : (φ u).toReal / r ≤ μ * dist u v ^ (q - 1) := by
            have h1 : (φ u).toReal ≤ μ * r ^ q := (div_le_iff₀ hrq_pos).1 hμ_ge
            rw [hrq_split] at h1
            have h2 : (φ u).toReal / r ≤ μ * r ^ (q - 1) := by
              rw [div_le_iff₀ hr_pos]; linarith
            exact h2.trans (mul_le_mul_of_nonneg_left hrpow_le hμ_pos.le)
          have hnp : max ((φ u).toReal - (φ v).toReal) 0 / dist u v -
              μ * dist u v ^ (q - 1) ≤ 0 := by linarith
          rw [ENNReal.ofReal_of_nonpos hnp]
          exact bot_le
    have hlt_strict : ENNReal.ofReal (M + ε) < ENNReal.ofReal (M + 2 * ε) :=
      (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos hM_nn (mul_pos zero_lt_two hε))).2
        (by linarith)
    exact hmu_le.trans_lt (hlt_strict.trans hMε_lt_b)

/-- Limit as `μ → 0⁺`: `lim_{μ → 0⁺} muSlope q μ φ u = globalSlope φ u` for any `q : ℝ` and `φ`
taking no value `⊥` (equation `(6.5)`). -/
theorem tendsto_muSlope_nhdsWithin_zero {U : Type*} [MetricSpace U] (q : ℝ) {φ : U → EReal}
    (hbot : ∀ w, φ w ≠ ⊥) (u : U) :
    Tendsto (fun μ ↦ muSlope q μ φ u) (𝓝[>] 0) (𝓝 (globalSlope φ u)) := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · by_cases hu : φ u = ⊤
    · filter_upwards [self_mem_nhdsWithin] with μ _
      rw [muSlope_of_eq_top _ _ hu]
      exact ha.trans_le le_top
    · rw [globalSlope_of_ne_top hu] at ha
      obtain ⟨v, hv⟩ := lt_iSup_iff.1 ha
      obtain ⟨hvu, hv_gt⟩ := lt_iSup_iff.1 hv
      have hvu' : v ≠ u := hvu
      have hd_pos : 0 < dist u v := dist_pos.2 hvu'.symm
      have hv_ne_top : φ v ≠ ⊤ := fun htop ↦ by
        rw [htop, EReal.sub_top, EReal.toENNReal_bot, ENNReal.zero_div] at hv_gt
        exact not_lt_of_ge bot_le hv_gt
      have hφu : φ u = ((φ u).toReal : EReal) := (EReal.coe_toReal hu (hbot u)).symm
      have hφv : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv_ne_top (hbot v)).symm
      have hquot_eq : (φ u - φ v).toENNReal / edist u v =
          ENNReal.ofReal (((φ u).toReal - (φ v).toReal) / dist u v) := by
        conv_lhs => rw [hφu, hφv]
        rw [← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist,
          ← ENNReal.ofReal_div_of_pos hd_pos]
      rw [hquot_eq] at hv_gt
      have ha_top : a ≠ ⊤ := hv_gt.ne_top
      have ha_lt : a.toReal < ((φ u).toReal - (φ v).toReal) / dist u v := by
        rw [← ENNReal.ofReal_toReal ha_top] at hv_gt
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).1 hv_gt
      have hcont : Continuous fun μ : ℝ ↦
          ENNReal.ofReal (max ((φ u).toReal - (φ v).toReal) 0 / dist u v -
            μ * dist u v ^ (q - 1)) :=
        ENNReal.continuous_ofReal.comp (continuous_const.sub (continuous_id.mul continuous_const))
      have h0_gt : a < ENNReal.ofReal (max ((φ u).toReal - (φ v).toReal) 0 / dist u v -
          (0 : ℝ) * dist u v ^ (q - 1)) := by
        rw [zero_mul, sub_zero, ← ENNReal.ofReal_toReal ha_top]
        refine (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg
          (ha_lt.trans_le (div_le_div_of_nonneg_right (le_max_left _ _) hd_pos.le)))).2 ?_
        exact ha_lt.trans_le (div_le_div_of_nonneg_right (le_max_left _ _) hd_pos.le)
      have hev := (hcont.tendsto 0).eventually (lt_mem_nhds h0_gt)
      filter_upwards [nhdsWithin_le_nhds hev] with μ hμ
      refine hμ.trans_le ?_
      rw [muSlope_of_ne_top q μ hu]
      exact le_iSup₂_of_le v hvu' (by simp [hv_ne_top])
  · filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
    exact (muSlope_le_globalSlope q hbot hμ.le u).trans_lt hb

/-- Stabilization above `μ₀`: if `minimalSlopeMu q φ < ⊤` and `(minimalSlopeMu q φ).toReal ≤ μ`,
then `localSlope φ = muSlope q μ φ` (lines 1219–1220). -/
theorem localSlope_eq_muSlope_of_minimalSlopeMu_le {U : Type*} [MetricSpace U] {q : ℝ}
    (hq : 1 < q) {φ : U → EReal} (hbot : ∀ w, φ w ≠ ⊥)
    (hfin : minimalSlopeMu q φ < ⊤) {μ : ℝ} (hμ : (minimalSlopeMu q φ).toReal ≤ μ) :
    localSlope φ = muSlope q μ φ := by
  ext u
  refine le_antisymm (localSlope_le_muSlope hq hbot μ u) ?_
  calc muSlope q μ φ u
      ≤ muSlope q (minimalSlopeMu q φ).toReal φ u := antitone_muSlope q φ u hμ
    _ = localSlope φ u := congrFun (localSlope_eq_muSlope_minimalSlopeMu_toReal hfin).symm u

/-- Without assuming `localSlope φ = muSlope q μ₀ φ`, the local slope of any driving energy `φ`
is Borel measurable on `U` (since `localSlope φ u = ⨅ n : ℕ, muSlope 2 (n : ℝ) φ u` by `(6.4)` and
each `muSlope 2 (n : ℝ) φ` is lower semicontinuous). -/
theorem measurable_localSlope_of_isDrivingEnergy {U : Type*} [MetricSpace U] [MeasurableSpace U]
    [OpensMeasurableSpace U] {φ : U → EReal} (hφ : IsDrivingEnergy φ) :
    Measurable (localSlope φ) := by
  have heq : localSlope φ = fun u ↦ ⨅ n : ℕ, muSlope 2 (n : ℝ) φ u := by
    ext u
    have hlim : Tendsto (fun n : ℕ ↦ muSlope 2 (n : ℝ) φ u) atTop (𝓝 (localSlope φ u)) :=
      (tendsto_muSlope_atTop one_lt_two hφ u).comp tendsto_natCast_atTop_atTop
    have hanti : Antitone (fun n : ℕ ↦ muSlope 2 (n : ℝ) φ u) :=
      fun m n hmn ↦ antitone_muSlope 2 φ u (Nat.cast_le.2 hmn)
    exact tendsto_nhds_unique hlim (tendsto_atTop_iInf hanti)
  rw [heq]
  exact Measurable.iInf fun n ↦ (lowerSemicontinuous_muSlope hφ (Nat.cast_nonneg n)).measurable

/-- Almost-everywhere measurability of `r ↦ localSlope φ (u r)` on `(0, T)` along any curve
continuous on `[0, T]` when `IsDrivingEnergy φ`, without assuming `minimalSlopeMu q φ < ⊤`. -/
theorem aemeasurable_localSlope_comp {U : Type*} [MetricSpace U] {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) {T : ℝ} {u : ℝ → U} (hu : ContinuousOn u (Icc 0 T)) :
    AEMeasurable (fun r ↦ localSlope φ (u r)) (timeMeasure T) := by
  let _ : MeasurableSpace U := borel U
  have _ : BorelSpace U := ⟨rfl⟩
  have _ : OpensMeasurableSpace U := ⟨le_rfl⟩
  have hu_ae : AEMeasurable u (timeMeasure T) :=
    (hu.aemeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  exact (measurable_localSlope_of_isDrivingEnergy hφ).comp_aemeasurable hu_ae

end MinimalSlopeAndMuSlope

/-! ### Penalty Gauges `h`, Literal `tildeERaw`, and Repaired Functional `tildeE` -/

section PenaltyGaugeAndTildeE

/-- Admissible penalty gauge `h : [0, ∞] → [0, ∞]` for the relaxed variational formulation
(lines 1294–1298): lower semicontinuous, monotone, `h(0) = 0`, and `h(0+) > 0`. -/
@[expose] def IsPenaltyGauge (h : ℝ≥0∞ → ℝ≥0∞) : Prop :=
  LowerSemicontinuous h ∧ Monotone h ∧ h 0 = 0 ∧ 0 < liminf (fun r ↦ h r) (𝓝[>] 0)

/-- Defining formula for `IsPenaltyGauge`. -/
theorem isPenaltyGauge_def (h : ℝ≥0∞ → ℝ≥0∞) :
    IsPenaltyGauge h ↔
      LowerSemicontinuous h ∧ Monotone h ∧ h 0 = 0 ∧ 0 < liminf (fun r ↦ h r) (𝓝[>] 0) :=
  Iff.rfl

/-- Simp characterization of `IsPenaltyGauge`. -/
@[simp, grind =]
theorem isPenaltyGauge_iff (h : ℝ≥0∞ → ℝ≥0∞) :
    IsPenaltyGauge h ↔
      LowerSemicontinuous h ∧ Monotone h ∧ h 0 = 0 ∧ 0 < liminf (fun r ↦ h r) (𝓝[>] 0) :=
  Iff.rfl

namespace IsPenaltyGauge

/-- Lower semicontinuity of an admissible penalty gauge. -/
theorem lowerSemicontinuous {h : ℝ≥0∞ → ℝ≥0∞} (hh : IsPenaltyGauge h) :
    LowerSemicontinuous h :=
  hh.1

/-- Monotonicity of an admissible penalty gauge. -/
theorem monotone {h : ℝ≥0∞ → ℝ≥0∞} (hh : IsPenaltyGauge h) : Monotone h :=
  hh.2.1

/-- Normalization `h 0 = 0` of an admissible penalty gauge. -/
theorem map_zero {h : ℝ≥0∞ → ℝ≥0∞} (hh : IsPenaltyGauge h) : h 0 = 0 :=
  hh.2.2.1

/-- Strict positivity `0 < liminf_{r → 0⁺} h r` of an admissible penalty gauge. -/
theorem zero_lt_liminf {h : ℝ≥0∞ → ℝ≥0∞} (hh : IsPenaltyGauge h) :
    0 < liminf (fun r ↦ h r) (𝓝[>] 0) :=
  hh.2.2.2

/-- Every admissible penalty gauge has a uniform positive lower bound `c > 0` on all `r > 0`. -/
theorem exists_pos_le_forall_pos {h : ℝ≥0∞ → ℝ≥0∞} (hh : IsPenaltyGauge h) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ {r : ℝ≥0∞}, 0 < r → c ≤ h r := by
  obtain ⟨c, hc0, hclt⟩ := exists_between hh.zero_lt_liminf
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ≥0∞), c < h r := Filter.eventually_lt_of_lt_liminf hclt
  rw [eventually_nhdsWithin_iff] at hev
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp h1
    have h3 := (ENNReal.continuous_ofReal.tendsto 0).comp h2
    rwa [ENNReal.ofReal_zero] at h3
  obtain ⟨N, hN⟩ := (htend.eventually hev).exists
  let r₁ : ℝ≥0∞ := ENNReal.ofReal (((N + 1 : ℕ) : ℝ)⁻¹)
  have hr₁_pos : 0 < r₁ := ENNReal.ofReal_pos.2 (inv_pos.2 (by positivity))
  have hr₁_gt : c < h r₁ := hN hr₁_pos
  refine ⟨c, hc0, fun {r} hr ↦ ?_⟩
  rcases le_total r r₁ with _ | hge
  · have hev_r : ∀ᶠ s in 𝓝[>] (0 : ℝ≥0∞), s ≤ r := by
      have hopen : Iio r ∈ 𝓝 (0 : ℝ≥0∞) := isOpen_Iio.mem_nhds hr
      filter_upwards [nhdsWithin_le_nhds hopen] with s hs
      exact le_of_lt hs
    obtain ⟨s, hs_le, hs_gt⟩ := (hev_r.and (Filter.eventually_lt_of_lt_liminf hclt)).exists
    exact hs_gt.le.trans (hh.monotone hs_le)
  · exact hr₁_gt.le.trans (hh.monotone hge)

/-- An admissible penalty gauge is strictly positive on every `r > 0`. -/
theorem pos_of_pos {h : ℝ≥0∞ → ℝ≥0∞} (hh : IsPenaltyGauge h) {r : ℝ≥0∞} (hr : 0 < r) :
    0 < h r := by
  obtain ⟨c, hc0, hc⟩ := hh.exists_pos_le_forall_pos
  exact hc0.trans_le (hc hr)

/-- If an infimum of `h ∘ f` over a predicate `P` vanishes, then `f i = 0` for some `i` with
`P i`. -/
theorem exists_eq_zero_of_iInf_eq_zero {h : ℝ≥0∞ → ℝ≥0∞} (hh : IsPenaltyGauge h)
    {ι : Type*} {P : ι → Prop} {f : ι → ℝ≥0∞}
    (hz : (⨅ (i : ι) (_ : P i), h (f i)) = 0) :
    ∃ i : ι, P i ∧ f i = 0 := by
  obtain ⟨c, hc0, hc⟩ := hh.exists_pos_le_forall_pos
  by_contra! hne
  have hle : c ≤ ⨅ (i : ι) (_ : P i), h (f i) :=
    le_iInf fun i ↦ le_iInf fun hi ↦ hc (pos_iff_ne_zero.2 (hne i hi))
  rw [hz] at hle
  exact not_lt_of_ge hle hc0

end IsPenaltyGauge

/-- Indicator penalty gauge of `{0}`: `0` at `0` and `⊤` on `(0, ∞]` (lines 1296–1298). -/
@[expose] def indicatorZeroGauge : ℝ≥0∞ → ℝ≥0∞ :=
  fun r ↦ if r = 0 then 0 else ⊤

/-- Defining formula for `indicatorZeroGauge`. -/
theorem indicatorZeroGauge_def (r : ℝ≥0∞) :
    indicatorZeroGauge r = if r = 0 then 0 else ⊤ :=
  rfl

/-- Value of `indicatorZeroGauge` at `0`. -/
@[simp, grind =]
theorem indicatorZeroGauge_zero : indicatorZeroGauge 0 = 0 := by
  simp [indicatorZeroGauge]

/-- Value of `indicatorZeroGauge` at `r ≠ 0`. -/
@[simp, grind =]
theorem indicatorZeroGauge_of_ne_zero {r : ℝ≥0∞} (hr : r ≠ 0) :
    indicatorZeroGauge r = ⊤ :=
  ite_eq_right_iff.2 fun h ↦ absurd h hr

/-- `indicatorZeroGauge` satisfies `IsPenaltyGauge`. -/
theorem isPenaltyGauge_indicatorZeroGauge : IsPenaltyGauge indicatorZeroGauge := by
  refine (isPenaltyGauge_iff _).2 ⟨?_, ?_, indicatorZeroGauge_zero, ?_⟩
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    change IsClosed {r : ℝ≥0∞ | indicatorZeroGauge r ≤ y}
    rcases eq_or_ne y ∞ with rfl | hy
    · have hset : {r : ℝ≥0∞ | indicatorZeroGauge r ≤ ∞} = univ := by ext r; simp
      rw [hset]; exact isClosed_univ
    · have hset : {r : ℝ≥0∞ | indicatorZeroGauge r ≤ y} = {0} := by
        ext r
        simp only [mem_ofPred_eq, mem_singleton_iff, indicatorZeroGauge_def]
        split_ifs with hr
        · simp [hr]
        · simp [hr, not_le_of_gt hy.lt_top]
      rw [hset]; exact isClosed_singleton
  · intro a b hab
    by_cases ha : a = 0
    · simp [ha]
    · have hb : b ≠ 0 := fun hb0 ↦ ha (le_antisymm (hb0 ▸ hab) bot_le)
      simp [ha, hb]
  · have : (𝓝[>] (0 : ℝ≥0∞)).NeBot := nhdsWithin_Ioi_neBot' ⟨⊤, ENNReal.zero_lt_top⟩ le_rfl
    have heq : liminf (fun r ↦ indicatorZeroGauge r) (𝓝[>] 0) =
        liminf (fun _ : ℝ≥0∞ ↦ (⊤ : ℝ≥0∞)) (𝓝[>] 0) :=
      Filter.liminf_congr (eventually_nhdsWithin_of_forall fun _ hr ↦
        indicatorZeroGauge_of_ne_zero (ne_of_gt hr))
    rw [heq, Filter.liminf_const]
    exact ENNReal.zero_lt_top

/-- Literal source formula `(6.7)` (`\label{eq:nuovo}`, line 1302) with the upper constraint
`μ ≤ minimalSlopeMu q φ`. -/
@[expose] def tildeERaw {U : Type*} [MetricSpace U] (q : ℝ) (φ : U → EReal) (h : ℝ≥0∞ → ℝ≥0∞)
    (α : ℝ) (u : U) : ℝ≥0∞ :=
  ⨆ (ε : ℚ) (_ : (0 : ℚ) < ε),
    ⨅ (μ : ℚ) (_ : (0 : ℚ) < μ) (_ : ENNReal.ofReal (μ : ℝ) ≤ minimalSlopeMu q φ),
      h (reducedE q (μ : ℝ) φ (α + (ε : ℝ)) u)

/-- Defining formula for `tildeERaw`. -/
theorem tildeERaw_def {U : Type*} [MetricSpace U] (q : ℝ) (φ : U → EReal) (h : ℝ≥0∞ → ℝ≥0∞)
    (α : ℝ) (u : U) :
    tildeERaw q φ h α u =
      ⨆ (ε : ℚ) (_ : (0 : ℚ) < ε),
        ⨅ (μ : ℚ) (_ : (0 : ℚ) < μ) (_ : ENNReal.ofReal (μ : ℝ) ≤ minimalSlopeMu q φ),
          h (reducedE q (μ : ℝ) φ (α + (ε : ℝ)) u) :=
  rfl

/-- Whenever `minimalSlopeMu q φ = 0`, the literal source infimum `tildeERaw q φ h α u` is over
an empty index set `{μ ∈ ℚ₊ : μ ≤ 0}` and hence equals `⊤` for every `(α, u)`. -/
theorem tildeERaw_eq_top_of_minimalSlopeMu_eq_zero {U : Type*} [MetricSpace U] {q : ℝ}
    {φ : U → EReal} (h0 : minimalSlopeMu q φ = 0) (h : ℝ≥0∞ → ℝ≥0∞) (α : ℝ) (u : U) :
    tildeERaw q φ h α u = ⊤ := by
  rw [tildeERaw_def]
  refine le_antisymm le_top ?_
  refine le_iSup₂_of_le (1 : ℚ) zero_lt_one ?_
  refine le_iInf fun μ ↦ le_iInf fun hμ ↦ le_iInf fun hle ↦ ?_
  rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
  exact absurd (Rat.cast_pos.2 hμ) (not_lt.2 hle)

/-- Source erratum counterexample for equation `(6.7)`: for `φ(u) = u² / 2` on `ℝ` and `q = 2`,
we have `IsDrivingEnergy φ`, `minimalSlopeMu 2 φ = 0`, `reducedE 2 0 φ 0 0 = 0`, and
`localSlope φ 0 = 0`, yet the literal source formula `tildeERaw 2 φ indicatorZeroGauge 0 0` equals
`⊤` rather than `0`. -/
theorem tildeERaw_quadratic_zero_eq_top :
    let φ : ℝ → EReal := fun u ↦ (((u ^ 2 / 2 : ℝ)) : EReal)
    IsDrivingEnergy φ ∧
      minimalSlopeMu 2 φ = 0 ∧
      reducedE 2 0 φ 0 0 = 0 ∧
      localSlope φ 0 = 0 ∧
      tildeERaw 2 φ indicatorZeroGauge 0 0 = ⊤ := by
  intro φ
  have hφ : IsDrivingEnergy φ := by
    refine (isDrivingEnergy_iff _).2 ⟨fun c ↦ ?_, fun u ↦ ?_, ?_⟩
    · let R : ℝ := Real.sqrt (2 * max c 0)
      have hsub : {u : ℝ | φ u ≤ (c : EReal)} ⊆ Icc (-R) R := by
        intro u hu
        change (((u ^ 2 / 2 : ℝ)) : EReal) ≤ (c : EReal) at hu
        rw [EReal.coe_le_coe_iff] at hu
        have habs : |u| ≤ R := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [le_max_left c 0])
        exact abs_le.1 habs
      have hclosed : IsClosed {u : ℝ | φ u ≤ (c : EReal)} := by
        have hcont : Continuous fun u : ℝ ↦ u ^ 2 / 2 := (continuous_id.pow 2).div_const 2
        have heq : {u : ℝ | φ u ≤ (c : EReal)} = (fun u : ℝ ↦ u ^ 2 / 2) ⁻¹' Iic c := by
          ext u; simp [φ]
        rw [heq]; exact (isClosed_Iic (a := c)).preimage hcont
      exact isCompact_Icc.of_isClosed_subset hclosed hsub
    · exact EReal.coe_nonneg.2 (by positivity)
    · exact ⟨0, by simp [φ]⟩
  have hsl : ∀ x : ℝ, localSlope φ x = ENNReal.ofReal |x| := fun x ↦ by
    rw [localSlope_of_ne_top (φ := φ) (EReal.coe_ne_top _)]
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      convert ((hasDerivAt_id' x).pow 2).div_const 2 using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    rw [hd.descendingSlope_eq, Real.eNorm_eq_ofReal_abs]
  have heq0 : localSlope φ = muSlope 2 0 φ := by
    ext x
    refine le_antisymm (localSlope_le_muSlope one_lt_two (fun _ ↦ EReal.coe_ne_bot _) 0 x) ?_
    rw [hsl x, muSlope_zero_eq_globalSlope 2 (fun _ ↦ EReal.coe_ne_bot _) x,
      globalSlope_of_ne_top (φ := φ) (EReal.coe_ne_top _)]
    refine iSup₂_le fun v hvx ↦ ?_
    have hsub : (φ x - φ v).toENNReal = ENNReal.ofReal (x ^ 2 / 2 - v ^ 2 / 2) := by
      dsimp [φ]; rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
    have hd_pos : 0 < |x - v| := abs_pos.2 (sub_ne_zero.2 hvx.symm)
    rw [hsub, edist_dist, Real.dist_eq, ← ENNReal.ofReal_div_of_pos hd_pos]
    refine ENNReal.ofReal_le_ofReal ?_
    have hid : (x ^ 2 / 2 - v ^ 2 / 2) / |x - v| ≤ (|x| + |v|) / 2 := by
      rw [div_le_div_iff₀ hd_pos zero_lt_two]
      have h2 : x ^ 2 - v ^ 2 ≤ |x - v| * (|x| + |v|) := by
        calc x ^ 2 - v ^ 2 ≤ |x ^ 2 - v ^ 2| := le_abs_self _
          _ = |x - v| * |x + v| := by rw [show x ^ 2 - v ^ 2 = (x - v) * (x + v) by ring, abs_mul]
          _ ≤ |x - v| * (|x| + |v|) :=
            mul_le_mul_of_nonneg_left (abs_add_le x v) (abs_nonneg _)
      linarith
    rcases le_or_gt |v| |x| with hvx' | hxv'
    · linarith
    · have hneg : x ^ 2 / 2 - v ^ 2 / 2 ≤ 0 := by
        have : x ^ 2 ≤ v ^ 2 := sq_le_sq.2 hxv'.le
        linarith
      exact (div_nonpos_of_nonpos_of_nonneg hneg hd_pos.le).trans (abs_nonneg x)
  have hmin0 : minimalSlopeMu 2 φ = 0 :=
    le_antisymm (sInf_le ⟨0, le_rfl, ENNReal.ofReal_zero, heq0⟩) bot_le
  have hred0 : reducedE 2 0 φ 0 0 = 0 := by
    rw [← muSlope_le_iff_reducedE_eq_zero hφ zero_lt_two le_rfl le_rfl 0, ← heq0, hsl 0]
    simp
  exact ⟨hφ, hmin0, hred0, by simp [hsl 0],
    tildeERaw_eq_top_of_minimalSlopeMu_eq_zero hmin0 indicatorZeroGauge 0 0⟩

/-- Repaired relaxed variational functional `tildeE` (equation `(6.7)` without the redundant
`μ ≤ μ₀` constraint). -/
@[expose] def tildeE {U : Type*} [MetricSpace U] (q : ℝ) (φ : U → EReal) (h : ℝ≥0∞ → ℝ≥0∞)
    (α : ℝ) (u : U) : ℝ≥0∞ :=
  ⨆ (ε : ℚ) (_ : (0 : ℚ) < ε),
    ⨅ (μ : ℚ) (_ : (0 : ℚ) < μ), h (reducedE q (μ : ℝ) φ (α + (ε : ℝ)) u)

/-- Defining formula for `tildeE`. -/
theorem tildeE_def {U : Type*} [MetricSpace U] (q : ℝ) (φ : U → EReal) (h : ℝ≥0∞ → ℝ≥0∞)
    (α : ℝ) (u : U) :
    tildeE q φ h α u =
      ⨆ (ε : ℚ) (_ : (0 : ℚ) < ε),
        ⨅ (μ : ℚ) (_ : (0 : ℚ) < μ), h (reducedE q (μ : ℝ) φ (α + (ε : ℝ)) u) :=
  rfl

/-- Pointwise inequality `tildeE q φ h α u ≤ tildeERaw q φ h α u`. -/
theorem tildeE_le_tildeERaw {U : Type*} [MetricSpace U] (q : ℝ) (φ : U → EReal)
    (h : ℝ≥0∞ → ℝ≥0∞) (α : ℝ) (u : U) :
    tildeE q φ h α u ≤ tildeERaw q φ h α u := by
  rw [tildeE_def, tildeERaw_def]
  refine iSup₂_mono fun ε _ ↦ iInf₂_mono fun μ _ ↦ ?_
  exact le_iInf fun _ ↦ le_rfl

/-- When `minimalSlopeMu q φ = ⊤`, `tildeE` and `tildeERaw` coincide identically. -/
theorem tildeE_eq_tildeERaw_of_minimalSlopeMu_eq_top {U : Type*} [MetricSpace U] {q : ℝ}
    {φ : U → EReal} (htop : minimalSlopeMu q φ = ⊤) (h : ℝ≥0∞ → ℝ≥0∞) (α : ℝ) (u : U) :
    tildeE q φ h α u = tildeERaw q φ h α u := by
  simp [tildeE_def, tildeERaw_def, htop]

/-- Uniform boundedness of the nonnegative sublevel `{v ∈ effectiveDomain φ | 0 ≤ barE q μ φ β u v}`
for `μ ≥ μ_min > 0` when `IsDrivingEnergy φ` and `1 < q`. -/
private lemma dist_le_of_zero_le_barE {U : Type*} [MetricSpace U] {q μ_min μ β : ℝ}
    {φ : U → EReal} (hφ : IsDrivingEnergy φ) (hq : 1 < q) (hμ_min : 0 < μ_min)
    (hμ : μ_min ≤ μ) (hβ : 0 ≤ β) {u v : U} (hu : φ u ≠ ⊤) (hv : φ v ≠ ⊤)
    (hbar : (0 : EReal) ≤ barE q μ φ β u v) :
    dist u v ≤ ((φ u).toReal / μ_min) ^ (1 / q) := by
  rw [barE_of_ne_top q μ β hu hv, EReal.coe_nonneg] at hbar
  have hφv_nn : 0 ≤ (φ v).toReal :=
    EReal.coe_le_coe_iff.1 ((EReal.coe_toReal hv (hφ.ne_bot v)).symm ▸ hφ.nonneg v)
  have h1 : μ_min * dist u v ^ q ≤ μ * dist u v ^ q :=
    mul_le_mul_of_nonneg_right hμ (Real.rpow_nonneg dist_nonneg q)
  have h2 : 0 ≤ β * dist u v := mul_nonneg hβ dist_nonneg
  have hpow : dist u v ^ q ≤ (φ u).toReal / μ_min := by
    rw [le_div_iff₀ hμ_min]; linarith
  have hq_pos : 0 < q := zero_lt_one.trans hq
  calc dist u v = (dist u v ^ q) ^ (1 / q) := by
        rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    _ ≤ ((φ u).toReal / μ_min) ^ (1 / q) :=
        Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg q) hpow (one_div_nonneg.2 hq_pos.le)

/-- Key rational-approximation bridge: when `0 < minimalSlopeMu q φ` and
`reducedE q μ₁ φ (α + ε / 2) u = 0` for some `μ₁ > 0`, there exists a rational `μ : ℚ` with
`0 < μ`, `ENNReal.ofReal (μ : ℝ) ≤ minimalSlopeMu q φ`, and `reducedE q (μ : ℝ) φ (α + ε) u = 0`. -/
private lemma exists_rat_mu_reducedE_eq_zero {U : Type*} [MetricSpace U] {q : ℝ} (hq : 1 < q)
    {φ : U → EReal} (hφ : IsDrivingEnergy φ) (hpos : 0 < minimalSlopeMu q φ)
    {α ε μ₁ : ℝ} (hε : 0 < ε) (hμ₁ : 0 < μ₁) {u : U}
    (hz : reducedE q μ₁ φ (α + ε / 2) u = 0) :
    ∃ μ : ℚ, (0 : ℚ) < μ ∧ ENNReal.ofReal (μ : ℝ) ≤ minimalSlopeMu q φ ∧
      reducedE q (μ : ℝ) φ (α + ε) u = 0 := by
  have hαε2_nn : 0 ≤ α + ε / 2 :=
    ((reducedE_eq_zero_iff hφ (zero_lt_one.trans hq) hμ₁.le _ u).1 hz).1
  have hαε_nn : 0 ≤ α + ε := by linarith
  have hu : φ u ≠ ⊤ := fun htop ↦ by
    rw [reducedE_of_eq_top q μ₁ hφ (α + ε / 2) htop] at hz
    exact ENNReal.top_ne_zero hz
  rcases eq_or_ne (minimalSlopeMu q φ) ⊤ with htop | hfin
  · obtain ⟨μ, hμ⟩ := exists_rat_gt μ₁
    refine ⟨μ, Rat.cast_pos.1 (hμ₁.trans hμ), htop ▸ le_top, ?_⟩
    exact le_antisymm ((antitone_reducedE_left q (μ : ℝ) φ u (by linarith)).trans
      ((antitone_reducedE_mu q φ (α + ε / 2) u hμ.le).trans_eq hz)) bot_le
  · let μ₀ : ℝ := (minimalSlopeMu q φ).toReal
    have hμ₀_pos : 0 < μ₀ := ENNReal.toReal_pos hpos.ne' hfin
    have hμ₀_half_pos : 0 < μ₀ / 2 := half_pos hμ₀_pos
    have hofReal_μ₀ : ENNReal.ofReal μ₀ = minimalSlopeMu q φ := ENNReal.ofReal_toReal hfin
    have hA20 : localSlope φ = muSlope q μ₀ φ :=
      localSlope_eq_muSlope_minimalSlopeMu_toReal (lt_top_iff_ne_top.2 hfin)
    have hmu₀_le : muSlope q μ₀ φ u ≤ ENNReal.ofReal (α + ε / 2) := by
      calc muSlope q μ₀ φ u
          = localSlope φ u := congrFun hA20.symm u
        _ ≤ muSlope q μ₁ φ u := localSlope_le_muSlope hq hφ.ne_bot μ₁ u
        _ ≤ ENNReal.ofReal (α + ε / 2) :=
            ((reducedE_eq_zero_iff hφ (zero_lt_one.trans hq) hμ₁.le _ u).1 hz).2
    let R : ℝ := ((φ u).toReal / (μ₀ / 2)) ^ (1 / q) + 1
    have hR_pos : 0 < R := by
      have hφu_nn : 0 ≤ (φ u).toReal := EReal.toReal_nonneg (hφ.nonneg u)
      have hnonneg : 0 ≤ ((φ u).toReal / (μ₀ / 2)) ^ (1 / q) :=
        Real.rpow_nonneg (div_nonneg hφu_nn hμ₀_half_pos.le) _
      dsimp [R]; linarith
    let δ : ℝ := min (μ₀ / 2) ((ε / 2) / R ^ (q - 1))
    have hδ_pos : 0 < δ :=
      lt_min hμ₀_half_pos (div_pos (half_pos hε) (Real.rpow_pos_of_pos hR_pos _))
    obtain ⟨μ, hμ_gt, hμ_lt⟩ := exists_rat_btwn (sub_lt_self μ₀ hδ_pos)
    have hμ_ge_half : μ₀ / 2 ≤ (μ : ℝ) := by linarith [min_le_left (μ₀ / 2) ((ε / 2) / R ^ (q - 1))]
    have hμ_pos_r : 0 < (μ : ℝ) := hμ₀_half_pos.trans_le hμ_ge_half
    refine ⟨μ, Rat.cast_pos.1 hμ_pos_r, ?_, ?_⟩
    · rw [← hofReal_μ₀]; exact ENNReal.ofReal_le_ofReal hμ_lt.le
    · rw [← muSlope_le_iff_reducedE_eq_zero hφ (zero_lt_one.trans hq) hμ_pos_r.le hαε_nn u,
        muSlope_le_iff_forall_barE_le_zero hφ (zero_lt_one.trans hq) hμ_pos_r.le hαε_nn u]
      intro v
      by_cases hv : φ v = ⊤
      · simp [barE_of_right_eq_top q (μ : ℝ) (α + ε) hu hv]
      · by_cases hbar_neg : barE q (μ : ℝ) φ (α + ε) u v ≤ 0
        · exact hbar_neg
        · have hbar_pos : (0 : EReal) ≤ barE q (μ : ℝ) φ (α + ε) u v := (not_le.1 hbar_neg).le
          have hdist_le : dist u v ≤ R := by
            have h1 := dist_le_of_zero_le_barE hφ hq (by linarith) hμ_ge_half hαε_nn hu hv hbar_pos
            dsimp [R]; linarith
          have hbar_μ₀ : barE q μ₀ φ (α + ε / 2) u v ≤ 0 :=
            (muSlope_le_iff_forall_barE_le_zero hφ (zero_lt_one.trans hq) hμ₀_pos.le hαε2_nn u).1
              hmu₀_le v
          rw [barE_of_ne_top q μ₀ (α + ε / 2) hu hv, EReal.coe_nonpos] at hbar_μ₀
          rw [barE_of_ne_top q (μ : ℝ) (α + ε) hu hv, EReal.coe_nonpos]
          have hrpow_le : dist u v ^ (q - 1) ≤ R ^ (q - 1) :=
            Real.rpow_le_rpow dist_nonneg hdist_le (sub_pos.2 hq).le
          have hμ₀_sub : μ₀ - (μ : ℝ) ≤ δ := by linarith
          have hdiff_mul : (μ₀ - (μ : ℝ)) * dist u v ^ (q - 1) ≤ ε / 2 := by
            calc (μ₀ - (μ : ℝ)) * dist u v ^ (q - 1)
                ≤ δ * R ^ (q - 1) :=
                  mul_le_mul hμ₀_sub hrpow_le (Real.rpow_nonneg dist_nonneg _) hδ_pos.le
              _ ≤ ((ε / 2) / R ^ (q - 1)) * R ^ (q - 1) :=
                  mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hR_pos.le _)
              _ = ε / 2 := div_mul_cancel₀ (ε / 2) (Real.rpow_pos_of_pos hR_pos _).ne'
          by_cases hdv0 : dist u v = 0
          · rw [hdv0, Real.zero_rpow (zero_lt_one.trans hq).ne'] at hbar_μ₀ ⊢; linarith
          · have hdv_pos : 0 < dist u v := lt_of_le_of_ne dist_nonneg (Ne.symm hdv0)
            have hrpow_split : dist u v ^ q = dist u v ^ (q - 1) * dist u v := by
              conv_lhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add hdv_pos, Real.rpow_one]
            have hpen_diff : (μ₀ - (μ : ℝ)) * dist u v ^ q ≤ (ε / 2) * dist u v := by
              rw [hrpow_split, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right hdiff_mul hdv_pos.le
            have hid : -(α + ε) * dist u v + (φ u).toReal - (φ v).toReal - (μ : ℝ) * dist u v ^ q =
                (-(α + ε / 2) * dist u v + (φ u).toReal - (φ v).toReal - μ₀ * dist u v ^ q) +
                  ((μ₀ - (μ : ℝ)) * dist u v ^ q - (ε / 2) * dist u v) := by ring
            linarith

/-- Whenever `0 < minimalSlopeMu q φ`, `tildeERaw` and `tildeE` share the exact same zero set. -/
theorem tildeERaw_eq_zero_iff_tildeE_eq_zero_of_minimalSlopeMu_pos {U : Type*} [MetricSpace U]
    {q : ℝ} (hq : 1 < q) {φ : U → EReal} (hφ : IsDrivingEnergy φ)
    (hpos : 0 < minimalSlopeMu q φ) {h : ℝ≥0∞ → ℝ≥0∞} (hh : IsPenaltyGauge h)
    (α : ℝ) (u : U) :
    tildeERaw q φ h α u = 0 ↔ tildeE q φ h α u = 0 := by
  refine ⟨fun hz ↦ le_antisymm ((tildeE_le_tildeERaw q φ h α u).trans_eq hz) bot_le, fun hz ↦ ?_⟩
  rw [tildeERaw_def, ENNReal.iSup_eq_zero]
  intro ε
  rw [ENNReal.iSup_eq_zero]
  intro hε
  rw [tildeE_def, ENNReal.iSup_eq_zero] at hz
  have hz_ε := ENNReal.iSup_eq_zero.1 (hz (ε / 2)) (half_pos hε)
  obtain ⟨μ₁, hμ₁_pos, hred₁⟩ := hh.exists_eq_zero_of_iInf_eq_zero hz_ε
  have hred₁' : reducedE q (μ₁ : ℝ) φ (α + (ε : ℝ) / 2) u = 0 := by
    simpa [Rat.cast_div, Rat.cast_ofNat] using hred₁
  obtain ⟨μ, hμ_pos, hμ_le, hred⟩ := exists_rat_mu_reducedE_eq_zero hq hφ hpos
    (Rat.cast_pos.2 hε) (Rat.cast_pos.2 hμ₁_pos) hred₁'
  exact le_antisymm ((iInf_le _ μ).trans ((iInf_le _ hμ_pos).trans
    ((iInf_le _ hμ_le).trans (by rw [hred, hh.map_zero])))) bot_le

/-- For the indicator gauge `indicatorZeroGauge`, `tildeERaw` and `tildeE` agree identically
pointwise whenever `0 < minimalSlopeMu q φ`. -/
theorem tildeERaw_indicatorZeroGauge_eq_tildeE_of_minimalSlopeMu_pos {U : Type*} [MetricSpace U]
    {q : ℝ} (hq : 1 < q) {φ : U → EReal} (hφ : IsDrivingEnergy φ)
    (hpos : 0 < minimalSlopeMu q φ) (α : ℝ) (u : U) :
    tildeERaw q φ indicatorZeroGauge α u = tildeE q φ indicatorZeroGauge α u := by
  have heq0 := tildeERaw_eq_zero_iff_tildeE_eq_zero_of_minimalSlopeMu_pos hq hφ hpos
    isPenaltyGauge_indicatorZeroGauge α u
  by_cases hz : tildeE q φ indicatorZeroGauge α u = 0
  · rw [heq0.2 hz, hz]
  · have hraw_nz : tildeERaw q φ indicatorZeroGauge α u ≠ 0 := fun h ↦ hz (heq0.1 h)
    have htop1 : tildeERaw q φ indicatorZeroGauge α u = ⊤ := by
      simp only [ne_eq, tildeERaw_def, ENNReal.iSup_eq_zero, not_forall] at hraw_nz
      obtain ⟨ε, hε, hne'⟩ := hraw_nz
      have htop_i : (⨅ (μ : ℚ) (_ : (0 : ℚ) < μ)
          (_ : ENNReal.ofReal (μ : ℝ) ≤ minimalSlopeMu q φ),
          indicatorZeroGauge (reducedE q (μ : ℝ) φ (α + (ε : ℝ)) u)) = ⊤ := by
        refine eq_top_iff.2 (le_iInf fun μ ↦ le_iInf fun hμ ↦ le_iInf fun hle ↦ ?_)
        by_cases hr : reducedE q (μ : ℝ) φ (α + (ε : ℝ)) u = 0
        · exact absurd (le_antisymm ((iInf_le _ μ).trans ((iInf_le _ hμ).trans
            ((iInf_le _ hle).trans (by simp [hr])))) bot_le) hne'
        · simp [indicatorZeroGauge_of_ne_zero hr]
      rw [tildeERaw_def]
      exact top_unique (htop_i ▸ le_iSup₂ (f := fun δ (_ : (0 : ℚ) < δ) ↦
        ⨅ (μ : ℚ) (_ : (0 : ℚ) < μ) (_ : ENNReal.ofReal (μ : ℝ) ≤ minimalSlopeMu q φ),
          indicatorZeroGauge (reducedE q (μ : ℝ) φ (α + (δ : ℝ)) u)) ε hε)
    have htop2 : tildeE q φ indicatorZeroGauge α u = ⊤ := by
      simp only [tildeE_def, ENNReal.iSup_eq_zero, not_forall] at hz
      obtain ⟨ε, hε, hne'⟩ := hz
      have htop_i : (⨅ (μ : ℚ) (_ : (0 : ℚ) < μ),
          indicatorZeroGauge (reducedE q (μ : ℝ) φ (α + (ε : ℝ)) u)) = ⊤ := by
        refine eq_top_iff.2 (le_iInf fun μ ↦ le_iInf fun hμ ↦ ?_)
        by_cases hr : reducedE q (μ : ℝ) φ (α + (ε : ℝ)) u = 0
        · exact absurd (le_antisymm ((iInf_le _ μ).trans ((iInf_le _ hμ).trans
            (by simp [hr]))) bot_le) hne'
        · simp [indicatorZeroGauge_of_ne_zero hr]
      rw [tildeE_def]
      exact top_unique (htop_i ▸ le_iSup₂ (f := fun δ (_ : (0 : ℚ) < δ) ↦
        ⨅ (μ : ℚ) (_ : (0 : ℚ) < μ),
          indicatorZeroGauge (reducedE q (μ : ℝ) φ (α + (δ : ℝ)) u)) ε hε)
    rw [htop1, htop2]

end PenaltyGaugeAndTildeE

/-! ### Proposition 6.2: Variational Characterization of the Local Slope Without `(2.5)` -/

section Characterization2

/-- Proposition 6.2 (`\label{prop:char2}`, equation `(6.8)`): for every driving energy `φ`,
`1 < q`, admissible penalty gauge `h`, `0 ≤ α`, and `u : U`,
`localSlope φ u ≤ ENNReal.ofReal α ↔ tildeE q φ h α u = 0`. -/
theorem localSlope_le_iff_tildeE_eq_zero {U : Type*} [MetricSpace U] {q : ℝ} (hq : 1 < q)
    {φ : U → EReal} (hφ : IsDrivingEnergy φ) {h : ℝ≥0∞ → ℝ≥0∞} (hh : IsPenaltyGauge h)
    {α : ℝ} (hα : 0 ≤ α) (u : U) :
    localSlope φ u ≤ ENNReal.ofReal α ↔ tildeE q φ h α u = 0 := by
  constructor
  · intro hsl
    rw [tildeE_def, ENNReal.iSup_eq_zero]
    intro ε
    rw [ENNReal.iSup_eq_zero]
    intro hε
    have hε_pos : 0 < (ε : ℝ) := Rat.cast_pos.2 hε
    have hαε_nn : 0 ≤ α + (ε : ℝ) := by linarith
    have hlim := tendsto_muSlope_atTop hq hφ u
    have hlt_b : localSlope φ u < ENNReal.ofReal (α + (ε : ℝ)) := by
      refine hsl.trans_lt ?_
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hlt_b))
    obtain ⟨μ, hμ_gt⟩ := exists_rat_gt (max M₀ 1)
    have hμ_pos_real : 0 < (μ : ℝ) :=
      lt_of_lt_of_le zero_lt_one ((le_max_right M₀ 1).trans hμ_gt.le)
    have hμ_pos : (0 : ℚ) < μ := Rat.cast_pos.1 hμ_pos_real
    have hmu_le : muSlope q (μ : ℝ) φ u ≤ ENNReal.ofReal (α + (ε : ℝ)) :=
      (hM₀ (μ : ℝ) ((le_max_left M₀ 1).trans hμ_gt.le)).le
    have hred : reducedE q (μ : ℝ) φ (α + (ε : ℝ)) u = 0 :=
      (muSlope_le_iff_reducedE_eq_zero hφ (zero_lt_one.trans hq) hμ_pos_real.le hαε_nn u).1 hmu_le
    refine le_antisymm ?_ bot_le
    refine (iInf_le _ μ).trans ((iInf_le _ hμ_pos).trans ?_)
    rw [hred, hh.map_zero]
  · intro hz
    rw [tildeE_def, ENNReal.iSup_eq_zero] at hz
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    obtain ⟨ε, hε_pos, hε_lt⟩ := exists_rat_btwn (NNReal.coe_pos.2 hδ)
    have hε : (0 : ℚ) < ε := Rat.cast_pos.1 hε_pos
    have hz_ε : (⨅ (μ : ℚ) (_ : (0 : ℚ) < μ), h (reducedE q (μ : ℝ) φ (α + (ε : ℝ)) u)) = 0 :=
      ENNReal.iSup_eq_zero.1 (hz ε) hε
    obtain ⟨μ, hμ_pos, hred⟩ := hh.exists_eq_zero_of_iInf_eq_zero hz_ε
    have hμ_nn : 0 ≤ (μ : ℝ) := (Rat.cast_pos.2 hμ_pos).le
    obtain ⟨_, hmu_le⟩ :=
      (reducedE_eq_zero_iff hφ (zero_lt_one.trans hq) hμ_nn (α + (ε : ℝ)) u).1 hred
    calc localSlope φ u
        ≤ muSlope q (μ : ℝ) φ u := localSlope_le_muSlope hq hφ.ne_bot (μ : ℝ) u
      _ ≤ ENNReal.ofReal (α + (ε : ℝ)) := hmu_le
      _ ≤ ENNReal.ofReal (α + (δ : ℝ)) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal α + (δ : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add hα (NNReal.coe_nonneg δ), ENNReal.ofReal_coe_nnreal]

/-- Full zero-set characterization of `tildeE` for arbitrary `α : ℝ` (including `α < 0`):
`tildeE q φ h α u = 0 ↔ 0 ≤ α ∧ localSlope φ u ≤ ENNReal.ofReal α`. -/
theorem tildeE_eq_zero_iff {U : Type*} [MetricSpace U] {q : ℝ} (hq : 1 < q)
    {φ : U → EReal} (hφ : IsDrivingEnergy φ) {h : ℝ≥0∞ → ℝ≥0∞} (hh : IsPenaltyGauge h)
    (α : ℝ) (u : U) :
    tildeE q φ h α u = 0 ↔ 0 ≤ α ∧ localSlope φ u ≤ ENNReal.ofReal α := by
  constructor
  · intro hz
    have hα : 0 ≤ α := by
      by_contra! hneg
      obtain ⟨ε, hε_gt, hε_lt⟩ := exists_rat_btwn (show (0 : ℝ) < -α / 2 by linarith)
      have hε : (0 : ℚ) < ε := Rat.cast_pos.1 hε_gt
      rw [tildeE_def, ENNReal.iSup_eq_zero] at hz
      have hz_ε : (⨅ (μ : ℚ) (_ : (0 : ℚ) < μ), h (reducedE q (μ : ℝ) φ (α + (ε : ℝ)) u)) = 0 :=
        ENNReal.iSup_eq_zero.1 (hz ε) hε
      obtain ⟨μ, hμ_pos, hred⟩ := hh.exists_eq_zero_of_iInf_eq_zero hz_ε
      have hμ_nn : 0 ≤ (μ : ℝ) := (Rat.cast_pos.2 hμ_pos).le
      have hαε_nn : 0 ≤ α + (ε : ℝ) :=
        ((reducedE_eq_zero_iff hφ (zero_lt_one.trans hq) hμ_nn (α + (ε : ℝ)) u).1 hred).1
      linarith
    exact ⟨hα, (localSlope_le_iff_tildeE_eq_zero hq hφ hh hα u).2 hz⟩
  · rintro ⟨hα, hsl⟩
    exact (localSlope_le_iff_tildeE_eq_zero hq hφ hh hα u).1 hsl

/-- Outside `effectiveDomain φ`, `tildeE q φ h α u` equals `h ⊤` for every `α : ℝ` when
`IsDrivingEnergy φ`. -/
theorem tildeE_of_eq_top {U : Type*} [MetricSpace U] {q : ℝ}
    {φ : U → EReal} (hφ : IsDrivingEnergy φ) (h : ℝ≥0∞ → ℝ≥0∞)
    (α : ℝ) {u : U} (hu : φ u = ⊤) :
    tildeE q φ h α u = h ⊤ := by
  rw [tildeE_def]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ε ↦ iSup_le fun _ ↦ ?_
    refine (iInf_le _ (1 : ℚ)).trans ((iInf_le _ zero_lt_one).trans ?_)
    rw [reducedE_of_eq_top q ((1 : ℚ) : ℝ) hφ (α + (ε : ℝ)) hu]
  · refine le_iSup₂_of_le (1 : ℚ) zero_lt_one ?_
    refine le_iInf fun μ ↦ le_iInf fun _ ↦ ?_
    rw [reducedE_of_eq_top q (μ : ℝ) hφ (α + (1 : ℚ)) hu]

end Characterization2

end Papers.arxiv_2606_14432
