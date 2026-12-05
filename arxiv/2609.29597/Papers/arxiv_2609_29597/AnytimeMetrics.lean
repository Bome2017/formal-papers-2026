module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Rascoussier, Romain Billot, Lina
   Fahed, Christine Solnon, "KAYROS: An Anytime and Exact Solver for the Time-Dependent Vehicle
   Routing Problem with Time Windows - Extended Version", arXiv:2609.29597,
   https://arxiv.org/abs/2609.29597. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Interval.Subdivision
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Bounded Squeezed Gap, Normalized Signed Primal Integral, and Panel-Equal Pooling

Anytime and end-of-budget evaluation metrics for solver incumbent trajectories against a positive
per-instance reference cost $z^* > 0$ over a wall-clock horizon $\Gamma > 0$:

1. **Raw excess gap and bounded squeezed gap**: the relative excess gap
   $g(z, z^*) = (z - z^*) / z^*$ (`excessGap`), the bounded squeezed gap
   $\varrho(z, z^*) = (z - z^*) / (z + z^*)$ (`squeezedGapReal`) and its
   `WithTop ℝ` extension scoring the pre-first-incumbent state $\top$ as $1$
   (`squeezedGap`), endpoint characterizations at $-1, 0, 1$, strict
   monotonicity on $[0, \infty]$, asymptotic limit $\varrho(z, z^*) \to 1$ as $z \to +\infty$,
   the Möbius bijection $\varrho = g / (2 + g)$ and $g = 2 \varrho / (1 - \varrho)$ with order
   equivalence, and post-fold non-negativity $\varrho \in [0, 1]$ when $z^* \le z$.
2. **Timestamped incumbent envelopes and normalized signed primal integral**: horizon clamping
   (`clampTimestamp`, `clampStream`), equal-time
   minimum-cost coalescing (`coalesceEqualTimestamps`), the right-continuous
   best-so-far step envelope (`incumbentEnvelope`), the final gap $g_\Gamma$
   (`finalGap`), and the normalized signed primal integral
   $\Lambda(\Gamma) = \Gamma^{-1} \int_0^\Gamma \varrho(z(t), z^*)\,\mathrm{d}t$
   (`anytimeScore`), together with interval integrability, exact evaluation as
   a finite sum over incumbent steps, $[-1, 1]$ and post-fold $[0, 1]$ bounds, strict lower bound
   $\Lambda(\Gamma) > -1$ on positive-cost trajectories, trajectory monotonicity, and signed
   negativity $\Lambda(\Gamma) < 0$ when an incumbent beats $z^*$ early enough in the horizon.
3. **Panel-equal pooled estimator**: unweighted seed and instance means
   (`panelMean`, `panelRunMean`) pooled equally across
   `(family × size)` panels (`pooledPanelMean`,
   `pooledEstimator`), establishing equal $1 / |\mathrm{Fam}|$ family share
   ($1 / 5$ for five families) independent of heterogeneous panel instance counts and seed budgets.

## Main declarations

- `excessGap`, `squeezedGapReal`,
  `squeezedGap`: raw excess gap and bounded squeezed gap on `ℝ` and
  `WithTop ℝ`.
- `squeezedGapReal_mem_Ioo`, `squeezedGap_mem_Icc`,
  `squeezedGap_eq_neg_one_iff`, `squeezedGap_eq_zero_iff`,
  `squeezedGap_eq_one_iff`,
  `tendsto_squeezedGapReal_atTop`,
  `strictMonoOn_squeezedGap`,
  `squeezedGapReal_eq_div_two_add_excessGap`,
  `excessGap_eq_two_mul_squeezedGapReal_div`,
  `squeezedGapReal_lt_iff_excessGap_lt`,
  `squeezedGap_mem_Icc_zero_one_of_le`: range, endpoint, limit, monotonicity,
  Möbius-bijection, and post-fold properties of $\varrho$.
- `clampTimestamp`, `clampStream`,
  `coalesceEqualTimestamps`, `incumbentEnvelope`,
  `anytimeScore`, `finalGap`: timestamped step envelopes,
  normalized signed primal integral $\Lambda(\Gamma)$, and final gap $g_\Gamma$.
- `anytimeScore_eq_sum_of_isStrictIntervalSubdivision`,
  `exists_strictSubdivision_anytimeScore_incumbentEnvelope`,
  `intervalIntegrable_squeezedGap_incumbentEnvelope`,
  `anytimeScore_mem_Icc`, `anytimeScore_const_top`,
  `neg_one_lt_anytimeScore`,
  `anytimeScore_mem_Icc_zero_one_of_postFold`,
  `anytimeScore_lt_zero_of_beats_ref`,
  `anytimeScore_mono`: step-sum evaluation, integrability, bounds, signedness,
  and monotonicity of $\Lambda(\Gamma)$.
- `panelMean`, `panelRunMean`,
  `pooledPanelMean`, `pooledEstimator`,
  `pooledPanelMean_update_family`,
  `pooledEstimator_shift_family`,
  `pooledEstimator_shift_family_five`: panel-equal pooled estimator and equal
  family share under heterogeneous panel sizes and seed budgets.

## Source correspondence

- Notation table (`Objectives and anytime evaluation`), `\label{subsec:benchmarks}`
  (`The reference and its zero-gap property`), and
  `\label{app:protocol-metrics}`:
  - Raw excess gap $g(z, z^*)$ and squeezed gap $\varrho(z, z^*)$:
    `excessGap`, `squeezedGapReal`,
    `squeezedGap`, `squeezedGapReal_mem_Icc`,
    `squeezedGapReal_mem_Ioo`, `squeezedGap_mem_Icc`,
    `squeezedGap_eq_neg_one_iff`,
    `squeezedGap_eq_zero_iff`,
    `squeezedGap_eq_one_iff`,
    `tendsto_squeezedGapReal_atTop`,
    `strictMonoOn_squeezedGapReal`,
    `strictMonoOn_squeezedGap`,
    `squeezedGapReal_eq_div_two_add_excessGap`,
    `excessGap_eq_two_mul_squeezedGapReal_div`,
    `squeezedGapReal_lt_iff_excessGap_lt`,
    `squeezedGapReal_le_iff_excessGap_le`,
    `squeezedGap_mem_Icc_zero_one_of_le`.
  - Step trajectories, clamping, coalescing, $\Lambda(\Gamma)$, and $g_\Gamma$:
    `clampTimestamp`, `clampStream`,
    `coalesceEqualTimestamps`, `incumbentEnvelope`,
    `antitone_incumbentEnvelope`,
    `continuousWithinAt_Ici_squeezedGap_incumbentEnvelope`,
    `incumbentEnvelope_clampStream_of_mem_Ico`,
    `incumbentEnvelope_coalesceEqualTimestamps`,
    `anytimeScore`, `finalGap`,
    `anytimeScore_eq_sum_of_isStrictIntervalSubdivision`,
    `exists_strictSubdivision_anytimeScore_incumbentEnvelope`,
    `anytimeScore_mem_Icc`, `anytimeScore_const_top`,
    `neg_one_lt_anytimeScore`,
    `neg_one_lt_anytimeScore_incumbentEnvelope`,
    `anytimeScore_mem_Icc_zero_one_of_postFold`,
    `anytimeScore_singleton_lt_zero_iff`,
    `anytimeScore_lt_zero_of_beats_ref`,
    `anytimeScore_mono`.
  - Panel-equal pooling: `panelMean`, `panelRunMean`,
    `pooledPanelMean`, `pooledEstimator`,
    `pooledPanelMean_update_family`,
    `pooledEstimator_shift_family`,
    `pooledEstimator_shift_family_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29597

/-! ### Raw excess gap and bounded squeezed gap -/

/-- Raw relative excess gap `(z - zRef) / zRef` of a finite cost `z` against reference `zRef`. -/
noncomputable def excessGap (z zRef : ℝ) : ℝ := (z - zRef) / zRef

/-- Definitional expansion of `excessGap`. -/
theorem excessGap_def (z zRef : ℝ) : excessGap z zRef = (z - zRef) / zRef := by rfl

/-- At `z = zRef`, the raw excess gap vanishes. -/
@[simp, grind =]
theorem excessGap_self (zRef : ℝ) : excessGap zRef zRef = 0 := by simp [excessGap]

/-- At `z = 0` against a nonzero reference `zRef`, the raw excess gap equals `-1`. -/
theorem excessGap_zero {zRef : ℝ} (hzRef : zRef ≠ 0) : excessGap 0 zRef = -1 := by
  rw [excessGap, zero_sub, neg_div, div_self hzRef]

/-- Against a nonzero reference `zRef`, the raw excess gap vanishes if and only if `z = zRef`. -/
theorem excessGap_eq_zero_iff {z zRef : ℝ} (hzRef : zRef ≠ 0) :
    excessGap z zRef = 0 ↔ z = zRef := by
  rw [excessGap, div_eq_zero_iff, sub_eq_zero]
  exact or_iff_left hzRef

/-- For `z ≥ 0` and `zRef > 0`, the raw excess gap is bounded below by `-1`. -/
theorem neg_one_le_excessGap {z zRef : ℝ} (hz : 0 ≤ z) (hzRef : 0 < zRef) :
    -1 ≤ excessGap z zRef := by
  rw [excessGap, le_div_iff₀ hzRef]; linarith

/-- For `z > 0` and `zRef > 0`, the raw excess gap is strictly greater than `-1`. -/
theorem neg_one_lt_excessGap {z zRef : ℝ} (hz : 0 < z) (hzRef : 0 < zRef) :
    -1 < excessGap z zRef := by
  rw [excessGap, lt_div_iff₀ hzRef]; linarith

/-- For `zRef > 0`, `z ↦ excessGap z zRef` is strictly increasing on `ℝ`. -/
theorem strictMono_excessGap {zRef : ℝ} (hzRef : 0 < zRef) :
    StrictMono (fun z ↦ excessGap z zRef) := fun _ _ h ↦ by
  dsimp only [excessGap]
  exact div_lt_div_of_pos_right (sub_lt_sub_right h zRef) hzRef

/-- Squeezed gap `(z - zRef) / (z + zRef)` of a finite cost `z` against reference `zRef`. -/
noncomputable def squeezedGapReal (z zRef : ℝ) : ℝ := (z - zRef) / (z + zRef)

/-- Definitional expansion of `squeezedGapReal`. -/
theorem squeezedGapReal_def (z zRef : ℝ) :
    squeezedGapReal z zRef = (z - zRef) / (z + zRef) := by rfl

/-- Extended squeezed gap on `WithTop ℝ`, scoring the pre-first-incumbent value `⊤` as `1` and
any finite cost `x : ℝ` by `squeezedGapReal x zRef`. -/
noncomputable def squeezedGap (z : WithTop ℝ) (zRef : ℝ) : ℝ :=
  match z with
  | ⊤ => 1
  | (x : ℝ) => squeezedGapReal x zRef

/-- Definitional expansion of `squeezedGap`. -/
theorem squeezedGap_def (z : WithTop ℝ) (zRef : ℝ) :
    squeezedGap z zRef = match z with | ⊤ => 1 | (x : ℝ) => squeezedGapReal x zRef := by rfl

/-- Under the no-incumbent convention `z = ⊤`, the squeezed gap equals `1`. -/
@[simp, grind =]
theorem squeezedGap_top (zRef : ℝ) : squeezedGap ⊤ zRef = 1 := by rfl

/-- On a finite cost `(x : WithTop ℝ)`, `squeezedGap` agrees with `squeezedGapReal`. -/
@[simp, grind =]
theorem squeezedGap_coe (x zRef : ℝ) :
    squeezedGap (x : WithTop ℝ) zRef = squeezedGapReal x zRef := by rfl

/-- At `z = 0` against a nonzero reference `zRef`, the finite squeezed gap equals `-1`. -/
theorem squeezedGapReal_zero {zRef : ℝ} (hzRef : zRef ≠ 0) : squeezedGapReal 0 zRef = -1 := by
  rw [squeezedGapReal, zero_sub, zero_add, neg_div, div_self hzRef]

/-- At `z = zRef`, the finite squeezed gap vanishes. -/
@[simp, grind =]
theorem squeezedGapReal_self (zRef : ℝ) : squeezedGapReal zRef zRef = 0 := by
  simp [squeezedGapReal]

/-- On `z ≥ 0` and `zRef > 0`, the finite squeezed gap lies in `[-1, 1]`. -/
theorem squeezedGapReal_mem_Icc {z zRef : ℝ} (hz : 0 ≤ z) (hzRef : 0 < zRef) :
    squeezedGapReal z zRef ∈ Set.Icc (-1) 1 := by
  have hden : 0 < z + zRef := add_pos_of_nonneg_of_pos hz hzRef
  rw [squeezedGapReal, Set.mem_Icc, le_div_iff₀ hden, div_le_iff₀ hden]
  constructor <;> linarith

/-- On strictly positive finite costs `z > 0` (`zRef > 0`), the squeezed gap lies in `(-1, 1)`. -/
theorem squeezedGapReal_mem_Ioo {z zRef : ℝ} (hz : 0 < z) (hzRef : 0 < zRef) :
    squeezedGapReal z zRef ∈ Set.Ioo (-1) 1 := by
  have hden : 0 < z + zRef := add_pos hz hzRef
  rw [squeezedGapReal, Set.mem_Ioo, lt_div_iff₀ hden, div_lt_iff₀ hden]
  constructor <;> linarith

/-- For `z ≥ 0` in `WithTop ℝ` and `zRef > 0`, `squeezedGap z zRef` lies in `[-1, 1]`. -/
theorem squeezedGap_mem_Icc {z : WithTop ℝ} {zRef : ℝ} (hz : 0 ≤ z) (hzRef : 0 < zRef) :
    squeezedGap z zRef ∈ Set.Icc (-1) 1 := by
  cases z with
  | top => simp only [squeezedGap_top, Set.mem_Icc]; norm_num
  | coe x => exact squeezedGapReal_mem_Icc (by exact_mod_cast hz) hzRef

/-- On `z ≥ 0` in `WithTop ℝ` with `zRef > 0`, `-1` is attained if and only if `z = 0`. -/
theorem squeezedGap_eq_neg_one_iff {z : WithTop ℝ} {zRef : ℝ} (hz : 0 ≤ z) (hzRef : 0 < zRef) :
    squeezedGap z zRef = -1 ↔ z = 0 := by
  cases z with
  | top =>
    simp only [squeezedGap_top]
    exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h WithTop.top_ne_zero⟩
  | coe x =>
    have hx : 0 ≤ x := by exact_mod_cast hz
    simp only [squeezedGap_coe]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases hx.eq_or_lt with rfl | hxpos
      · rfl
      · linarith [(squeezedGapReal_mem_Ioo hxpos hzRef).1]
    · have hx0 : x = 0 := by exact_mod_cast h
      subst hx0; exact squeezedGapReal_zero hzRef.ne'

/-- On `z ≥ 0` in `WithTop ℝ` with `zRef > 0`, `0` is attained if and only if `z = zRef`. -/
theorem squeezedGap_eq_zero_iff {z : WithTop ℝ} {zRef : ℝ} (hz : 0 ≤ z) (hzRef : 0 < zRef) :
    squeezedGap z zRef = 0 ↔ z = (zRef : WithTop ℝ) := by
  cases z with
  | top => simp
  | coe x =>
    have hden : x + zRef ≠ 0 := (add_pos_of_nonneg_of_pos (by exact_mod_cast hz) hzRef).ne'
    simp only [squeezedGap_coe, squeezedGapReal, div_eq_zero_iff, sub_eq_zero, WithTop.coe_eq_coe]
    exact or_iff_left hden

/-- On `z ≥ 0` in `WithTop ℝ` with `zRef > 0`, `1` is attained if and only if `z = ⊤`. -/
theorem squeezedGap_eq_one_iff {z : WithTop ℝ} {zRef : ℝ} (hz : 0 ≤ z) (hzRef : 0 < zRef) :
    squeezedGap z zRef = 1 ↔ z = ⊤ := by
  cases z with
  | top => simp
  | coe x =>
    have hden : 0 < x + zRef := add_pos_of_nonneg_of_pos (by exact_mod_cast hz) hzRef
    have hlt : squeezedGapReal x zRef < 1 := by rw [squeezedGapReal, div_lt_one hden]; linarith
    simp only [squeezedGap_coe, WithTop.coe_ne_top, iff_false]
    exact hlt.ne

/-- As the finite cost `z` tends to `+∞`, `squeezedGapReal z zRef` converges to `1`. -/
theorem tendsto_squeezedGapReal_atTop (zRef : ℝ) :
    Filter.Tendsto (fun z ↦ squeezedGapReal z zRef) Filter.atTop (nhds 1) := by
  have hshift : Filter.Tendsto (fun z : ℝ ↦ z + zRef) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop zRef Filter.tendsto_id
  have hinv : Filter.Tendsto (fun z : ℝ ↦ (z + zRef)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hshift
  have hlim : Filter.Tendsto (fun z : ℝ ↦ 1 - (2 * zRef) * (z + zRef)⁻¹) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (hinv.const_mul (2 * zRef))
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (-zRef)] with z hz
  have hne : z + zRef ≠ 0 := by linarith
  dsimp only [squeezedGapReal]
  field_simp [hne]; ring

/-- For `zRef > 0`, `z ↦ squeezedGapReal z zRef` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_squeezedGapReal {zRef : ℝ} (hzRef : 0 < zRef) :
    StrictMonoOn (fun z ↦ squeezedGapReal z zRef) (Set.Ici 0) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  have hden₁ : 0 < z₁ + zRef := add_pos_of_nonneg_of_pos hz₁ hzRef
  have hden₂ : 0 < z₂ + zRef := add_pos_of_nonneg_of_pos hz₂ hzRef
  dsimp only [squeezedGapReal]
  rw [div_lt_div_iff₀ hden₁ hden₂]; nlinarith

/-- For `zRef > 0`, `z ↦ squeezedGap z zRef` is strictly increasing on `[0, ∞]` in `WithTop ℝ`. -/
theorem strictMonoOn_squeezedGap {zRef : ℝ} (hzRef : 0 < zRef) :
    StrictMonoOn (fun z ↦ squeezedGap z zRef) (Set.Ici (0 : WithTop ℝ)) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  cases z₁ with
  | top => exact (not_top_lt hlt).elim
  | coe x₁ =>
    have hx₁ : 0 ≤ x₁ := WithTop.coe_nonneg.mp hz₁
    cases z₂ with
    | top =>
      have hden : 0 < x₁ + zRef := add_pos_of_nonneg_of_pos hx₁ hzRef
      simp only [squeezedGap_coe, squeezedGap_top]
      rw [squeezedGapReal, div_lt_one hden]; linarith
    | coe x₂ =>
      exact strictMonoOn_squeezedGapReal hzRef hx₁ (WithTop.coe_nonneg.mp hz₂)
        (by exact_mod_cast hlt)

/-- For `z ≥ 0` and `zRef > 0`, the Möbius denominator `2 + excessGap z zRef` is positive. -/
theorem two_add_excessGap_pos {z zRef : ℝ} (hz : 0 ≤ z) (hzRef : 0 < zRef) :
    0 < 2 + excessGap z zRef := by
  linarith [neg_one_le_excessGap hz hzRef]

/-- Möbius representation `squeezedGapReal z zRef = excessGap z zRef / (2 + excessGap z zRef)` for
`z ≥ 0` and `zRef > 0`. -/
theorem squeezedGapReal_eq_div_two_add_excessGap {z zRef : ℝ} (hz : 0 ≤ z) (hzRef : 0 < zRef) :
    squeezedGapReal z zRef = excessGap z zRef / (2 + excessGap z zRef) := by
  have hden : 2 + excessGap z zRef ≠ 0 := (two_add_excessGap_pos hz hzRef).ne'
  have hzRef_ne : zRef ≠ 0 := hzRef.ne'
  have hsum_ne : z + zRef ≠ 0 := (add_pos_of_nonneg_of_pos hz hzRef).ne'
  rw [eq_div_iff hden, squeezedGapReal, excessGap]
  field_simp [hzRef_ne, hsum_ne]; ring

/-- Inverse Möbius representation
`excessGap z zRef = 2 * squeezedGapReal z zRef / (1 - squeezedGapReal z zRef)` for `z ≥ 0` and
`zRef > 0`. -/
theorem excessGap_eq_two_mul_squeezedGapReal_div {z zRef : ℝ} (hz : 0 ≤ z) (hzRef : 0 < zRef) :
    excessGap z zRef = 2 * squeezedGapReal z zRef / (1 - squeezedGapReal z zRef) := by
  have hzRef_ne : zRef ≠ 0 := hzRef.ne'
  have hsum_pos : 0 < z + zRef := add_pos_of_nonneg_of_pos hz hzRef
  have hlt_one : squeezedGapReal z zRef < 1 := by
    rw [squeezedGapReal, div_lt_one hsum_pos]; linarith
  rw [eq_div_iff (sub_ne_zero.mpr hlt_one.ne'), excessGap, squeezedGapReal]
  field_simp [hzRef_ne, hsum_pos.ne']; ring

/-- Strict order equivalence between the squeezed gap and raw excess gap on `[0, ∞)` when
`zRef > 0`. -/
theorem squeezedGapReal_lt_iff_excessGap_lt {z₁ z₂ zRef : ℝ} (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (hzRef : 0 < zRef) :
    squeezedGapReal z₁ zRef < squeezedGapReal z₂ zRef ↔
      excessGap z₁ zRef < excessGap z₂ zRef := by
  rw [(strictMonoOn_squeezedGapReal hzRef).lt_iff_lt hz₁ hz₂,
    (strictMono_excessGap hzRef).lt_iff_lt]

/-- Non-strict order equivalence between the squeezed gap and raw excess gap on `[0, ∞)`
(`zRef > 0`). -/
theorem squeezedGapReal_le_iff_excessGap_le {z₁ z₂ zRef : ℝ} (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (hzRef : 0 < zRef) :
    squeezedGapReal z₁ zRef ≤ squeezedGapReal z₂ zRef ↔
      excessGap z₁ zRef ≤ excessGap z₂ zRef := by
  rw [(strictMonoOn_squeezedGapReal hzRef).le_iff_le hz₁ hz₂,
    (strictMono_excessGap hzRef).le_iff_le]

/-- Under a post-fold reference (`zRef ≤ z`), `squeezedGap z zRef` lies in `[0, 1]`. -/
theorem squeezedGap_mem_Icc_zero_one_of_le {z : WithTop ℝ} {zRef : ℝ} (hzRef : 0 < zRef)
    (hpost : (zRef : WithTop ℝ) ≤ z) :
    squeezedGap z zRef ∈ Set.Icc 0 1 := by
  have hzRef0 : (0 : WithTop ℝ) ≤ (zRef : WithTop ℝ) := by exact_mod_cast hzRef.le
  have hz0 : (0 : WithTop ℝ) ≤ z := hzRef0.trans hpost
  refine ⟨?_, (squeezedGap_mem_Icc hz0 hzRef).2⟩
  simpa using (strictMonoOn_squeezedGap hzRef).monotoneOn hzRef0 hz0 hpost

/-! ### Timestamped incumbent streams, step envelopes, and normalized signed primal integral -/

/-- Clamps an elapsed-time timestamp `t` to the budget horizon `[0, Γ]`. -/
noncomputable def clampTimestamp (Γ t : ℝ) : ℝ := min (max 0 t) Γ

/-- Definitional expansion of `clampTimestamp`. -/
theorem clampTimestamp_def (Γ t : ℝ) : clampTimestamp Γ t = min (max 0 t) Γ := by rfl

/-- Clamping timestamps to `[0, Γ]` preserves clock monotonicity. -/
theorem monotone_clampTimestamp (Γ : ℝ) : Monotone (clampTimestamp Γ) := fun _ _ h ↦
  min_le_min_right Γ (max_le_max_left 0 h)

/-- When `0 ≤ Γ`, every clamped timestamp lies in `Set.Icc 0 Γ`. -/
theorem clampTimestamp_mem_Icc {Γ : ℝ} (hΓ : 0 ≤ Γ) (t : ℝ) :
    clampTimestamp Γ t ∈ Set.Icc 0 Γ :=
  ⟨le_min (le_max_left 0 t) hΓ, min_le_right _ Γ⟩

/-- For `t ∈ Set.Ico 0 Γ`, `clampTimestamp Γ τ ≤ t` holds if and only if `τ ≤ t`. -/
@[simp, grind =]
theorem clampTimestamp_le_iff_of_mem_Ico {Γ τ t : ℝ} (ht : t ∈ Set.Ico 0 Γ) :
    clampTimestamp Γ τ ≤ t ↔ τ ≤ t := by
  rw [clampTimestamp, min_le_iff, or_iff_left (not_le.mpr ht.2), max_le_iff]
  exact and_iff_right ht.1

/-- Clamps all timestamps in a recorded `(timestamp, cost)` stream to `[0, Γ]`. -/
noncomputable def clampStream (Γ : ℝ) (stream : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  stream.map fun p ↦ (clampTimestamp Γ p.1, p.2)

/-- Definitional expansion of `clampStream`. -/
theorem clampStream_def (Γ : ℝ) (stream : List (ℝ × ℝ)) :
    clampStream Γ stream = stream.map fun p ↦ (clampTimestamp Γ p.1, p.2) := by rfl

/-- Coalesces consecutive equal-timestamp entries in a `(timestamp, cost)` stream by keeping the
minimum cost at each shared timestamp. -/
noncomputable def coalesceEqualTimestamps : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | [p] => [p]
  | p :: q :: rest =>
    if p.1 = q.1 then coalesceEqualTimestamps ((p.1, min p.2 q.2) :: rest)
    else p :: coalesceEqualTimestamps (q :: rest)
termination_by l => l.length

/-- Best-so-far incumbent cost envelope at elapsed time `t` from a stream of `(timestamp, cost)`
pairs, equal to `⊤` (`+∞`) before the first incumbent arrives and taking the minimum over all
entries with `τ ≤ t`. -/
noncomputable def incumbentEnvelope (stream : List (ℝ × ℝ)) (t : ℝ) : WithTop ℝ :=
  stream.foldr (fun p acc ↦ if p.1 ≤ t then min (p.2 : WithTop ℝ) acc else acc) ⊤

/-- Definitional expansion of `incumbentEnvelope`. -/
theorem incumbentEnvelope_def (stream : List (ℝ × ℝ)) (t : ℝ) :
    incumbentEnvelope stream t =
      stream.foldr (fun p acc ↦ if p.1 ≤ t then min (p.2 : WithTop ℝ) acc else acc) ⊤ := by rfl

/-- An empty stream has incumbent envelope `⊤` at every time `t`. -/
@[simp, grind =]
theorem incumbentEnvelope_nil (t : ℝ) : incumbentEnvelope [] t = ⊤ := by rfl

/-- Cons recurrence for `incumbentEnvelope`. -/
@[simp, grind =]
theorem incumbentEnvelope_cons (p : ℝ × ℝ) (stream : List (ℝ × ℝ)) (t : ℝ) :
    incumbentEnvelope (p :: stream) t =
      if p.1 ≤ t then min (p.2 : WithTop ℝ) (incumbentEnvelope stream t)
      else incumbentEnvelope stream t := by rfl

/-- Lower-bound characterization of `incumbentEnvelope stream t`. -/
@[simp, grind =]
theorem le_incumbentEnvelope_iff {stream : List (ℝ × ℝ)} {t : ℝ} {b : WithTop ℝ} :
    b ≤ incumbentEnvelope stream t ↔ ∀ p ∈ stream, p.1 ≤ t → b ≤ (p.2 : WithTop ℝ) := by
  induction stream with
  | nil => simp
  | cons p rest ih =>
    simp only [incumbentEnvelope_cons, List.mem_cons, forall_eq_or_imp]
    split_ifs with hpt <;> simp [hpt, ih]

/-- Every recorded incumbent `(τ, c) ∈ stream` with `τ ≤ t` bounds `incumbentEnvelope stream t`
from above. -/
theorem incumbentEnvelope_le_of_mem {stream : List (ℝ × ℝ)} {p : ℝ × ℝ} {t : ℝ}
    (hp : p ∈ stream) (hpt : p.1 ≤ t) :
    incumbentEnvelope stream t ≤ (p.2 : WithTop ℝ) :=
  le_incumbentEnvelope_iff.mp le_rfl p hp hpt

/-- `incumbentEnvelope stream t = ⊤` if and only if no entry in `stream` has arrived by time `t`. -/
theorem incumbentEnvelope_eq_top_iff {stream : List (ℝ × ℝ)} {t : ℝ} :
    incumbentEnvelope stream t = ⊤ ↔ ∀ p ∈ stream, t < p.1 := by
  rw [← top_le_iff, le_incumbentEnvelope_iff]
  exact ⟨fun h p hp ↦ lt_of_not_ge fun hpt ↦ WithTop.coe_ne_top (top_le_iff.mp (h p hp hpt)),
    fun h p hp hpt ↦ ((h p hp).not_ge hpt).elim⟩

/-- Every value of `incumbentEnvelope stream t` is either `⊤` or `(p.2 : WithTop ℝ)` for an arrived
entry `p ∈ stream` with `p.1 ≤ t`. -/
theorem incumbentEnvelope_eq_top_or_exists_mem (stream : List (ℝ × ℝ)) (t : ℝ) :
    incumbentEnvelope stream t = ⊤ ∨
      ∃ p ∈ stream, p.1 ≤ t ∧ incumbentEnvelope stream t = (p.2 : WithTop ℝ) := by
  induction stream with
  | nil => exact Or.inl rfl
  | cons p rest ih =>
    simp only [incumbentEnvelope_cons, List.mem_cons]
    split_ifs with hpt
    · rcases ih with htop | ⟨q, hq, hqt, hqeq⟩
      · rw [htop, min_top_right]; exact Or.inr ⟨p, Or.inl rfl, hpt, rfl⟩
      · rw [hqeq]
        rcases min_cases (p.2 : WithTop ℝ) (q.2 : WithTop ℝ) with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact Or.inr ⟨p, Or.inl rfl, hpt, hm⟩
        · exact Or.inr ⟨q, Or.inr hq, hqt, hm⟩
    · exact ih.imp id fun ⟨q, hq, hqt, hqeq⟩ ↦ ⟨q, Or.inr hq, hqt, hqeq⟩

/-- The best-so-far envelope `t ↦ incumbentEnvelope stream t` is antitone in `t`. -/
theorem antitone_incumbentEnvelope (stream : List (ℝ × ℝ)) :
    Antitone (incumbentEnvelope stream) := by
  intro t₁ t₂ hle
  rw [le_incumbentEnvelope_iff]
  intro p hp hpt₁
  exact le_incumbentEnvelope_iff.mp le_rfl p hp (hpt₁.trans hle)

/-- Coalescing equal-timestamp entries by keeping `min` leaves `incumbentEnvelope` unchanged at
every time `t`. -/
@[simp, grind =]
theorem incumbentEnvelope_coalesceEqualTimestamps (stream : List (ℝ × ℝ)) (t : ℝ) :
    incumbentEnvelope (coalesceEqualTimestamps stream) t = incumbentEnvelope stream t := by
  induction hlen : stream.length using Nat.strong_induction_on generalizing stream with
  | ind n ih =>
    match stream with
    | [] => simp [coalesceEqualTimestamps]
    | [p] => simp [coalesceEqualTimestamps]
    | p :: q :: rest =>
      simp only [coalesceEqualTimestamps]
      split_ifs with hpq
      · rw [ih ((p.1, min p.2 q.2) :: rest).length (by simp [← hlen]) _ rfl]
        simp only [incumbentEnvelope_cons, ← hpq]
        split_ifs with hpt
        · rw [WithTop.coe_min, min_assoc]
        · rfl
      · simp only [incumbentEnvelope_cons, ih (q :: rest).length (by simp [← hlen]) _ rfl]

/-- Clamping timestamps to `[0, Γ]` leaves `incumbentEnvelope` unchanged throughout `[0, Γ)`. -/
theorem incumbentEnvelope_clampStream_of_mem_Ico {Γ t : ℝ} (stream : List (ℝ × ℝ))
    (ht : t ∈ Set.Ico 0 Γ) :
    incumbentEnvelope (clampStream Γ stream) t = incumbentEnvelope stream t := by
  induction stream with
  | nil => rfl
  | cons p rest ih =>
    change incumbentEnvelope ((clampTimestamp Γ p.1, p.2) :: clampStream Γ rest) t =
      incumbentEnvelope (p :: rest) t
    simp only [incumbentEnvelope_cons, clampTimestamp_le_iff_of_mem_Ico ht, ih]

/-- On any interval `[a, b)` whose open interior `(a, b)` contains no timestamp of `stream`,
`incumbentEnvelope stream` equals its left-endpoint value at `a`. -/
theorem incumbentEnvelope_eq_of_mem_Ico {stream : List (ℝ × ℝ)} {a b t : ℝ}
    (hdisj : ∀ p ∈ stream, p.1 ∉ Set.Ioo a b) (ht : t ∈ Set.Ico a b) :
    incumbentEnvelope stream t = incumbentEnvelope stream a := by
  induction stream with
  | nil => rfl
  | cons p rest ih =>
    have hp_out : p.1 ∉ Set.Ioo a b := hdisj p List.mem_cons_self
    have hrest := ih fun q hq ↦ hdisj q (List.mem_cons_of_mem p hq)
    have hiff : p.1 ≤ t ↔ p.1 ≤ a :=
      ⟨fun hpt ↦ le_of_not_gt fun hap ↦ hp_out ⟨hap, hpt.trans_lt ht.2⟩, fun hpa ↦ hpa.trans ht.1⟩
    simp only [incumbentEnvelope_cons, hiff, hrest]

/-- Right-local constancy of `incumbentEnvelope stream`: at every time `t`, there exists `δ > 0`
such that `incumbentEnvelope stream` is constant on `Set.Ico t (t + δ)`. -/
theorem exists_Ico_incumbentEnvelope_eq (stream : List (ℝ × ℝ)) (t : ℝ) :
    ∃ δ > 0, ∀ u ∈ Set.Ico t (t + δ), incumbentEnvelope stream u = incumbentEnvelope stream t := by
  let S : Finset ℝ := ((stream.map Prod.fst).toFinset).filter (t < ·)
  by_cases hS : S.Nonempty
  · refine ⟨S.min' hS - t, sub_pos.mpr (Finset.mem_filter.mp (S.min'_mem hS)).2, fun u hu ↦ ?_⟩
    refine incumbentEnvelope_eq_of_mem_Ico (fun p hp hpIoo ↦ ?_) hu
    have hpS : p.1 ∈ S := Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hp), hpIoo.1⟩
    linarith [S.min'_le p.1 hpS, hpIoo.2]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨1, zero_lt_one, fun u hu ↦ incumbentEnvelope_eq_of_mem_Ico (fun p hp hpIoo ↦ ?_) hu⟩
    have hpS : p.1 ∈ S := Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hp), hpIoo.1⟩
    rw [hS] at hpS
    exact Finset.notMem_empty p.1 hpS

/-- Right-continuity of the scored trajectory `u ↦ squeezedGap (incumbentEnvelope stream u) zRef`
at every elapsed time `t`. -/
theorem continuousWithinAt_Ici_squeezedGap_incumbentEnvelope (stream : List (ℝ × ℝ))
    (zRef t : ℝ) :
    ContinuousWithinAt (fun u ↦ squeezedGap (incumbentEnvelope stream u) zRef) (Set.Ici t) t := by
  obtain ⟨δ, hδ, hconst⟩ := exists_Ico_incumbentEnvelope_eq stream t
  exact continuousWithinAt_const.congr_of_eventuallyEq
    (Filter.mem_of_superset (Ico_mem_nhdsGE (by linarith : t < t + δ))
      fun u hu ↦ congrArg (squeezedGap · zRef) (hconst u hu)) rfl

/-- Normalized signed primal integral (anytime score)
`Γ⁻¹ * ∫ t in 0..Γ, squeezedGap (z t) zRef` of an extended cost trajectory `z : ℝ → WithTop ℝ`
against reference `zRef` over horizon `Γ`. -/
noncomputable def anytimeScore (z : ℝ → WithTop ℝ) (zRef Γ : ℝ) : ℝ :=
  Γ⁻¹ * ∫ t in (0 : ℝ)..Γ, squeezedGap (z t) zRef

/-- Definitional expansion of `anytimeScore`. -/
theorem anytimeScore_def (z : ℝ → WithTop ℝ) (zRef Γ : ℝ) :
    anytimeScore z zRef Γ = Γ⁻¹ * ∫ t in (0 : ℝ)..Γ, squeezedGap (z t) zRef := by rfl

/-- End-of-budget raw excess gap `g_Γ = excessGap (z Γ) zRef` of a finite incumbent trajectory
`z : ℝ → ℝ`. -/
noncomputable def finalGap (z : ℝ → ℝ) (zRef Γ : ℝ) : ℝ := excessGap (z Γ) zRef

/-- Definitional expansion of `finalGap`. -/
theorem finalGap_def (z : ℝ → ℝ) (zRef Γ : ℝ) : finalGap z zRef Γ = excessGap (z Γ) zRef := by rfl

/-- Order equivalence between `finalGap` and the end-of-budget squeezed gap when `z₁ Γ ≥ 0`,
`z₂ Γ ≥ 0`, and `zRef > 0`. -/
theorem finalGap_le_iff_squeezedGapReal_le {z₁ z₂ : ℝ → ℝ} {zRef Γ : ℝ}
    (hz₁ : 0 ≤ z₁ Γ) (hz₂ : 0 ≤ z₂ Γ) (hzRef : 0 < zRef) :
    finalGap z₁ zRef Γ ≤ finalGap z₂ zRef Γ ↔
      squeezedGapReal (z₁ Γ) zRef ≤ squeezedGapReal (z₂ Γ) zRef :=
  (squeezedGapReal_le_iff_excessGap_le hz₁ hz₂ hzRef).symm

private lemma eventually_ne_volume (b : ℝ) : ∀ᵐ t ∂MeasureTheory.volume, t ≠ b :=
  MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton b)

private lemma intervalIntegrable_and_integral_of_const_Ioo {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a < b) (hf : ∀ t ∈ Set.Ioo a b, f t = c) :
    IntervalIntegrable f MeasureTheory.volume a b ∧ (∫ t in a..b, f t) = (b - a) * c := by
  have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc a b → c = f t := by
    refine (eventually_ne_volume b).mono fun t htb htIoc ↦ ?_
    rw [Set.uIoc_of_le hab.le] at htIoc
    exact (hf t ⟨htIoc.1, lt_of_le_of_ne htIoc.2 htb⟩).symm
  refine ⟨intervalIntegrable_const.congr_ae
    ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr hae), ?_⟩
  rw [intervalIntegral.integral_congr_ae (hae.mono fun _ h ht ↦ (h ht).symm),
    intervalIntegral.integral_const, smul_eq_mul]

private lemma subdivision_integral_eq_sum {m : ℕ} {s : Fin (m + 1) → ℝ} {a b : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a b) {f : ℝ → ℝ} {w : Fin m → ℝ}
    (hw : ∀ k : Fin m, ∀ t ∈ Set.Ioo (s k.castSucc) (s k.succ), f t = w k) :
    IntervalIntegrable f MeasureTheory.volume a b ∧
      (∫ t in a..b, f t) = ∑ k : Fin m, (s k.succ - s k.castSucc) * w k := by
  induction m generalizing b with
  | zero =>
    have hab : a = b := hs.eq_of_zero rfl
    subst hab; exact ⟨IntervalIntegrable.refl, by simp⟩
  | succ m ih =>
    let s' : Fin (m + 1) → ℝ := fun k ↦ s k.castSucc
    have hs'_strict : StrictMono s' :=
      hs.strictMono.comp fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h
    have hs' : Order.IsStrictIntervalSubdivision s' a (s (Fin.last m).castSucc) :=
      Order.isStrictIntervalSubdivision_iff.mpr
        ⟨hs'_strict, hs.isIntervalSubdivision.apply_zero, rfl⟩
    have hw' : ∀ k : Fin m, ∀ t ∈ Set.Ioo (s' k.castSucc) (s' k.succ), f t = w k.castSucc :=
      fun k t ht ↦ by simp only [s'] at ht; exact hw k.castSucc t ht
    obtain ⟨hint₁, hsum₁⟩ := ih hs' hw'
    have hlast_lt : s (Fin.last m).castSucc < b := by
      simpa [Fin.succ_last, hs.isIntervalSubdivision.apply_last] using
        hs.apply_castSucc_lt_succ (Fin.last m)
    obtain ⟨hint₂, hsum₂⟩ := intervalIntegrable_and_integral_of_const_Ioo hlast_lt fun t ht ↦
      hw (Fin.last m) t (by simpa [Fin.succ_last, hs.isIntervalSubdivision.apply_last] using ht)
    refine ⟨hint₁.trans hint₂, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂, hsum₁, hsum₂,
      Fin.sum_univ_castSucc]
    simp [s', Fin.succ_last, hs.isIntervalSubdivision.apply_last]

/-- Any trajectory `z : ℝ → WithTop ℝ` constant on the open cells of a strict subdivision of
`[0, Γ]` has an interval-integrable squeezed gap on `0..Γ`. -/
theorem intervalIntegrable_squeezedGap_of_isStrictIntervalSubdivision {m : ℕ}
    {s : Fin (m + 1) → ℝ} {Γ zRef : ℝ} {z : ℝ → WithTop ℝ} {v : Fin m → WithTop ℝ}
    (hs : Order.IsStrictIntervalSubdivision s 0 Γ)
    (hv : ∀ k : Fin m, ∀ t ∈ Set.Ioo (s k.castSucc) (s k.succ), z t = v k) :
    IntervalIntegrable (fun t ↦ squeezedGap (z t) zRef) MeasureTheory.volume 0 Γ :=
  (subdivision_integral_eq_sum hs (w := fun k ↦ squeezedGap (v k) zRef)
    fun k t ht ↦ congrArg (squeezedGap · zRef) (hv k t ht)).1

/-- Exact finite step-sum formula for `anytimeScore`: whenever `z` takes a constant value `v k` on
each open cell `(s k.castSucc, s k.succ)` of a strict subdivision `s` of `[0, Γ]`,
`anytimeScore z zRef Γ = Γ⁻¹ * ∑ k, (s k.succ - s k.castSucc) * squeezedGap (v k) zRef`. -/
theorem anytimeScore_eq_sum_of_isStrictIntervalSubdivision {m : ℕ}
    {s : Fin (m + 1) → ℝ} {Γ zRef : ℝ} {z : ℝ → WithTop ℝ} {v : Fin m → WithTop ℝ}
    (hs : Order.IsStrictIntervalSubdivision s 0 Γ)
    (hv : ∀ k : Fin m, ∀ t ∈ Set.Ioo (s k.castSucc) (s k.succ), z t = v k) :
    anytimeScore z zRef Γ =
      Γ⁻¹ * ∑ k : Fin m, (s k.succ - s k.castSucc) * squeezedGap (v k) zRef := by
  rw [anytimeScore, (subdivision_integral_eq_sum hs (w := fun k ↦ squeezedGap (v k) zRef)
    fun k t ht ↦ congrArg (squeezedGap · zRef) (hv k t ht)).2]

/-- For every stream `stream : List (ℝ × ℝ)` and `Γ > 0`, `[0, Γ]` admits a strict subdivision
on whose right-open steps `incumbentEnvelope stream` is constant and whose finite step sum gives
`anytimeScore (incumbentEnvelope stream) zRef Γ` exactly. -/
theorem exists_strictSubdivision_anytimeScore_incumbentEnvelope (stream : List (ℝ × ℝ))
    {zRef Γ : ℝ} (hΓ : 0 < Γ) :
    ∃ (m : ℕ) (s : Fin (m + 1) → ℝ), 0 < m ∧ Order.IsStrictIntervalSubdivision s 0 Γ ∧
      (∀ k : Fin m, ∀ t ∈ Set.Ico (s k.castSucc) (s k.succ),
        incumbentEnvelope stream t = incumbentEnvelope stream (s k.castSucc)) ∧
      anytimeScore (incumbentEnvelope stream) zRef Γ =
        Γ⁻¹ * ∑ k : Fin m, (s k.succ - s k.castSucc) *
          squeezedGap (incumbentEnvelope stream (s k.castSucc)) zRef := by
  let P : Finset ℝ := (stream.map Prod.fst).toFinset
  obtain ⟨m, s, hm, hs, _, hdisj⟩ := Order.exists_strictIntervalSubdivision_disjoint_finset hΓ P
  have hconst : ∀ k : Fin m, ∀ t ∈ Set.Ico (s k.castSucc) (s k.succ),
      incumbentEnvelope stream t = incumbentEnvelope stream (s k.castSucc) := by
    intro k t ht
    refine incumbentEnvelope_eq_of_mem_Ico (fun p hp hpIoo ↦ ?_) ht
    exact Set.disjoint_left.mp (hdisj k)
      (Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map_of_mem hp))) hpIoo
  exact ⟨m, s, hm, hs, hconst, anytimeScore_eq_sum_of_isStrictIntervalSubdivision hs
    fun k t ht ↦ hconst k t (Set.Ioo_subset_Ico_self ht)⟩

/-- For any `(timestamp, cost)` stream `stream`, reference `zRef`, and horizon `Γ`,
`t ↦ squeezedGap (incumbentEnvelope stream t) zRef` is interval integrable on `0..Γ`. -/
theorem intervalIntegrable_squeezedGap_incumbentEnvelope (stream : List (ℝ × ℝ)) (zRef Γ : ℝ) :
    IntervalIntegrable (fun t ↦ squeezedGap (incumbentEnvelope stream t) zRef)
      MeasureTheory.volume 0 Γ := by
  rcases lt_trichotomy 0 Γ with hΓ | rfl | hΓ
  · obtain ⟨m, s, _, hs, hconst, _⟩ :=
      exists_strictSubdivision_anytimeScore_incumbentEnvelope stream (zRef := zRef) hΓ
    exact intervalIntegrable_squeezedGap_of_isStrictIntervalSubdivision hs
      fun k t ht ↦ hconst k t (Set.Ioo_subset_Ico_self ht)
  · exact IntervalIntegrable.refl
  · let P : Finset ℝ := (stream.map Prod.fst).toFinset
    obtain ⟨m, s, _, hs, _, hdisj⟩ := Order.exists_strictIntervalSubdivision_disjoint_finset hΓ P
    have hstep := subdivision_integral_eq_sum hs
      (w := fun k ↦ squeezedGap (incumbentEnvelope stream (s k.castSucc)) zRef) fun k t ht ↦ by
        refine congrArg (squeezedGap · zRef)
          (incumbentEnvelope_eq_of_mem_Ico (fun p hp hpIoo ↦ ?_) (Set.Ioo_subset_Ico_self ht))
        exact Set.disjoint_left.mp (hdisj k)
          (Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map_of_mem hp))) hpIoo
    exact hstep.1.symm

/-- Clamping timestamps to `[0, Γ]` leaves `anytimeScore` unchanged for `Γ > 0`. -/
theorem anytimeScore_clampStream (stream : List (ℝ × ℝ)) {zRef Γ : ℝ} (hΓ : 0 < Γ) :
    anytimeScore (incumbentEnvelope (clampStream Γ stream)) zRef Γ =
      anytimeScore (incumbentEnvelope stream) zRef Γ := by
  rw [anytimeScore, anytimeScore]; congr 1
  refine intervalIntegral.integral_congr_ae ((eventually_ne_volume Γ).mono fun t htΓ htIoc ↦ ?_)
  rw [Set.uIoc_of_le hΓ.le] at htIoc
  rw [incumbentEnvelope_clampStream_of_mem_Ico stream ⟨htIoc.1.le, lt_of_le_of_ne htIoc.2 htΓ⟩]

/-- When `z(t) ≥ 0` on `[0, Γ]`, `zRef > 0`, and `Γ > 0`, `anytimeScore z zRef Γ` lies in
`[-1, 1]`. -/
theorem anytimeScore_mem_Icc {z : ℝ → WithTop ℝ} {zRef Γ : ℝ} (hΓ : 0 < Γ) (hzRef : 0 < zRef)
    (hint : IntervalIntegrable (fun t ↦ squeezedGap (z t) zRef) MeasureTheory.volume 0 Γ)
    (hz : ∀ t ∈ Set.Icc 0 Γ, 0 ≤ z t) :
    anytimeScore z zRef Γ ∈ Set.Icc (-1) 1 := by
  have hlo : (∫ _ in (0 : ℝ)..Γ, (-1 : ℝ)) ≤ ∫ t in (0 : ℝ)..Γ, squeezedGap (z t) zRef :=
    intervalIntegral.integral_mono_on hΓ.le intervalIntegrable_const hint
      fun t ht ↦ (squeezedGap_mem_Icc (hz t ht) hzRef).1
  have hhi : (∫ t in (0 : ℝ)..Γ, squeezedGap (z t) zRef) ≤ ∫ _ in (0 : ℝ)..Γ, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hΓ.le hint intervalIntegrable_const
      fun t ht ↦ (squeezedGap_mem_Icc (hz t ht) hzRef).2
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_neg, mul_one] at hlo hhi
  rw [anytimeScore, Set.mem_Icc]
  have hΓinv : 0 < Γ⁻¹ := inv_pos.mpr hΓ
  constructor
  · have h := mul_le_mul_of_nonneg_left hlo hΓinv.le
    rwa [mul_neg, inv_mul_cancel₀ hΓ.ne'] at h
  · have h := mul_le_mul_of_nonneg_left hhi hΓinv.le
    rwa [inv_mul_cancel₀ hΓ.ne'] at h

/-- If no incumbent arrives strictly before `Γ` (`z t = ⊤` on `(0, Γ)`), then
`anytimeScore z zRef Γ = 1`. -/
theorem anytimeScore_const_top {z : ℝ → WithTop ℝ} {zRef Γ : ℝ} (hΓ : 0 < Γ)
    (htop : ∀ t ∈ Set.Ioo 0 Γ, z t = ⊤) :
    anytimeScore z zRef Γ = 1 := by
  obtain ⟨_, hval⟩ := intervalIntegrable_and_integral_of_const_Ioo hΓ
    (f := fun t ↦ squeezedGap (z t) zRef) (c := 1) fun t ht ↦ by simp [htop t ht]
  rw [anytimeScore, hval, sub_zero, mul_one, inv_mul_cancel₀ hΓ.ne']

/-- Whenever `z(t) > 0` throughout `(0, Γ)` with `zRef > 0` and `Γ > 0`, the lower endpoint `-1`
is strictly unattained: `-1 < anytimeScore z zRef Γ`. -/
theorem neg_one_lt_anytimeScore {z : ℝ → WithTop ℝ} {zRef Γ : ℝ} (hΓ : 0 < Γ) (hzRef : 0 < zRef)
    (hint : IntervalIntegrable (fun t ↦ squeezedGap (z t) zRef) MeasureTheory.volume 0 Γ)
    (hz : ∀ t ∈ Set.Ioo 0 Γ, 0 < z t) :
    -1 < anytimeScore z zRef Γ := by
  let g : ℝ → ℝ := fun t ↦ 1 + squeezedGap (z t) zRef
  have hg_int : MeasureTheory.IntegrableOn g (Set.Ioc 0 Γ) MeasureTheory.volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hΓ.le).mp (intervalIntegrable_const.add hint)
  have hg_nonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 Γ)] g := by
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
      ((eventually_ne_volume Γ).mono fun t htΓ htIoc ↦ ?_)
    have hge := (squeezedGap_mem_Icc (hz t ⟨htIoc.1, lt_of_le_of_ne htIoc.2 htΓ⟩).le hzRef).1
    dsimp only [g, Pi.zero_apply]; linarith
  have hpos_int : 0 < ∫ t in Set.Ioc 0 Γ, g t := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hg_nonneg hg_int]
    have hsub : Set.Ioo 0 Γ ⊆ Function.support g ∩ Set.Ioc 0 Γ := fun t ht ↦ by
      refine ⟨Function.mem_support.mpr ?_, Set.Ioo_subset_Ioc_self ht⟩
      cases hzt : z t with
      | top => dsimp only [g]; rw [hzt, squeezedGap_top]; norm_num
      | coe x =>
        have hx : 0 < x := by have h := hz t ht; rw [hzt] at h; exact_mod_cast h
        dsimp only [g]; rw [hzt, squeezedGap_coe]
        linarith [(squeezedGapReal_mem_Ioo hx hzRef).1]
    refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono hsub)
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hΓ)
  have hsplit : (∫ t in Set.Ioc 0 Γ, g t) = Γ + ∫ t in (0 : ℝ)..Γ, squeezedGap (z t) zRef := by
    rw [← intervalIntegral.integral_of_le hΓ.le,
      intervalIntegral.integral_add intervalIntegrable_const hint,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  rw [hsplit] at hpos_int
  have hmul := mul_lt_mul_of_pos_left hpos_int (inv_pos.mpr hΓ)
  rw [mul_zero, left_distrib, inv_mul_cancel₀ hΓ.ne'] at hmul
  rw [anytimeScore]; linarith

/-- On any incumbent step trajectory generated by a stream of strictly positive costs (`0 < p.2`),
the anytime score strictly exceeds `-1`. -/
theorem neg_one_lt_anytimeScore_incumbentEnvelope {stream : List (ℝ × ℝ)} {zRef Γ : ℝ}
    (hΓ : 0 < Γ) (hzRef : 0 < zRef) (hpos : ∀ p ∈ stream, 0 < p.2) :
    -1 < anytimeScore (incumbentEnvelope stream) zRef Γ := by
  refine neg_one_lt_anytimeScore hΓ hzRef
    (intervalIntegrable_squeezedGap_incumbentEnvelope stream zRef Γ) fun t _ ↦ ?_
  rcases incumbentEnvelope_eq_top_or_exists_mem stream t with htop | ⟨p, hp, _, hpeq⟩
  · rw [htop]; exact WithTop.coe_lt_top (0 : ℝ)
  · rw [hpeq]; exact_mod_cast hpos p hp

/-- Under a post-fold reference (`zRef ≤ z t` on `[0, Γ]`), `anytimeScore` lies in `[0, 1]`. -/
theorem anytimeScore_mem_Icc_zero_one_of_postFold {z : ℝ → WithTop ℝ} {zRef Γ : ℝ}
    (hΓ : 0 < Γ) (hzRef : 0 < zRef)
    (hint : IntervalIntegrable (fun t ↦ squeezedGap (z t) zRef) MeasureTheory.volume 0 Γ)
    (hpost : ∀ t ∈ Set.Icc 0 Γ, (zRef : WithTop ℝ) ≤ z t) :
    anytimeScore z zRef Γ ∈ Set.Icc 0 1 := by
  have hzRef0 : (0 : WithTop ℝ) ≤ (zRef : WithTop ℝ) := by exact_mod_cast hzRef.le
  refine ⟨mul_nonneg (inv_nonneg.mpr hΓ.le) (intervalIntegral.integral_nonneg hΓ.le fun t ht ↦
    (squeezedGap_mem_Icc_zero_one_of_le hzRef (hpost t ht)).1),
    (anytimeScore_mem_Icc hΓ hzRef hint fun t ht ↦ hzRef0.trans (hpost t ht)).2⟩

/-- Closed-form anytime score of a single-incumbent stream `[(τ, c)]` arriving at `τ ∈ [0, Γ]`. -/
theorem anytimeScore_singleton_stream {τ c zRef Γ : ℝ} (hτ : τ ∈ Set.Icc 0 Γ) :
    anytimeScore (incumbentEnvelope [(τ, c)]) zRef Γ =
      Γ⁻¹ * (τ + (Γ - τ) * squeezedGapReal c zRef) := by
  have h1 : IntervalIntegrable (fun t ↦ squeezedGap (incumbentEnvelope [(τ, c)] t) zRef)
      MeasureTheory.volume 0 τ ∧
      (∫ t in (0 : ℝ)..τ, squeezedGap (incumbentEnvelope [(τ, c)] t) zRef) = τ := by
    rcases hτ.1.eq_or_lt with rfl | hτpos
    · exact ⟨IntervalIntegrable.refl, by simp⟩
    · obtain ⟨hi, hv⟩ := intervalIntegrable_and_integral_of_const_Ioo hτpos
        (f := fun t ↦ squeezedGap (incumbentEnvelope [(τ, c)] t) zRef) (c := 1) fun t ht ↦ by
          simp [not_le.mpr ht.2]
      exact ⟨hi, by simpa using hv⟩
  have h2 : IntervalIntegrable (fun t ↦ squeezedGap (incumbentEnvelope [(τ, c)] t) zRef)
      MeasureTheory.volume τ Γ ∧
      (∫ t in τ..Γ, squeezedGap (incumbentEnvelope [(τ, c)] t) zRef) =
        (Γ - τ) * squeezedGapReal c zRef := by
    rcases hτ.2.eq_or_lt with rfl | hτlt
    · exact ⟨IntervalIntegrable.refl, by simp⟩
    · exact intervalIntegrable_and_integral_of_const_Ioo hτlt
        (f := fun t ↦ squeezedGap (incumbentEnvelope [(τ, c)] t) zRef)
        (c := squeezedGapReal c zRef) fun t ht ↦ by simp [ht.1.le]
  rw [anytimeScore, ← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1, h1.2, h2.2]

/-- A single-incumbent run `[(τ, c)]` (`τ ∈ [0, Γ]`, `c ≥ 0`, `zRef > 0`, `Γ > 0`) achieves a
strictly negative anytime score if and only if `2 * zRef * τ < Γ * (zRef - c)`. -/
theorem anytimeScore_singleton_lt_zero_iff {τ c zRef Γ : ℝ} (hΓ : 0 < Γ) (hzRef : 0 < zRef)
    (hc : 0 ≤ c) (hτ : τ ∈ Set.Icc 0 Γ) :
    anytimeScore (incumbentEnvelope [(τ, c)]) zRef Γ < 0 ↔
      2 * zRef * τ < Γ * (zRef - c) := by
  have hden : 0 < c + zRef := add_pos_of_nonneg_of_pos hc hzRef
  rw [anytimeScore_singleton_stream hτ, mul_neg_iff]
  have hnot : ¬ Γ⁻¹ < 0 := not_lt.mpr (inv_nonneg.mpr hΓ.le)
  simp only [inv_pos.mpr hΓ, true_and, hnot, false_and, or_false]
  have hrew : (τ + (Γ - τ) * squeezedGapReal c zRef) * (c + zRef) =
      2 * zRef * τ - Γ * (zRef - c) := by
    rw [squeezedGapReal]; field_simp [hden.ne']; ring
  constructor
  · intro hlt
    linarith [mul_lt_mul_of_pos_right hlt hden, hrew]
  · intro hlt
    by_contra hge
    linarith [mul_nonneg (not_lt.mp hge) hden.le, hrew]

/-- Signed negativity of `anytimeScore`: when an incumbent with cost `0 ≤ c < zRef` arrives at
`τ ∈ [0, Γ]` satisfying `2 * zRef * τ < Γ * (zRef - c)`, `anytimeScore` is strictly negative. -/
theorem anytimeScore_lt_zero_of_beats_ref {τ c zRef Γ : ℝ} (hΓ : 0 < Γ) (hzRef : 0 < zRef)
    (hc : 0 ≤ c) (hτ : τ ∈ Set.Icc 0 Γ) (hbeats : 2 * zRef * τ < Γ * (zRef - c)) :
    anytimeScore (incumbentEnvelope [(τ, c)]) zRef Γ < 0 :=
  (anytimeScore_singleton_lt_zero_iff hΓ hzRef hc hτ).mpr hbeats

/-- Trajectory monotonicity of `anytimeScore`: pointwise lower non-negative trajectories on
`[0, Γ]` achieve lower or equal anytime scores. -/
theorem anytimeScore_mono {z₁ z₂ : ℝ → WithTop ℝ} {zRef Γ : ℝ} (hΓ : 0 < Γ) (hzRef : 0 < zRef)
    (hint₁ : IntervalIntegrable (fun t ↦ squeezedGap (z₁ t) zRef) MeasureTheory.volume 0 Γ)
    (hint₂ : IntervalIntegrable (fun t ↦ squeezedGap (z₂ t) zRef) MeasureTheory.volume 0 Γ)
    (hz₁ : ∀ t ∈ Set.Icc 0 Γ, 0 ≤ z₁ t) (hle : ∀ t ∈ Set.Icc 0 Γ, z₁ t ≤ z₂ t) :
    anytimeScore z₁ zRef Γ ≤ anytimeScore z₂ zRef Γ := by
  rw [anytimeScore, anytimeScore]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hΓ.le)
  exact intervalIntegral.integral_mono_on hΓ.le hint₁ hint₂ fun t ht ↦
    (strictMonoOn_squeezedGap hzRef).monotoneOn (hz₁ t ht) ((hz₁ t ht).trans (hle t ht)) (hle t ht)

/-! ### Panel-equal pooled estimator and equal family share -/

/-- Unweighted arithmetic mean `(Fintype.card ι : ℝ)⁻¹ * ∑ i, x i` over a finite index type `ι`. -/
noncomputable def panelMean {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, x i

/-- Definitional expansion of `panelMean`. -/
theorem panelMean_def {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    panelMean x = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, x i := by rfl

/-- Unweighted panel statistic averaging per-instance seed means across a panel's instances. -/
noncomputable def panelRunMean {Inst Seed : Type*} [Fintype Inst] [Fintype Seed]
    (cellScore : Inst → Seed → ℝ) : ℝ :=
  panelMean fun i ↦ panelMean (cellScore i)

/-- Definitional expansion of `panelRunMean`. -/
theorem panelRunMean_def {Inst Seed : Type*} [Fintype Inst] [Fintype Seed]
    (cellScore : Inst → Seed → ℝ) :
    panelRunMean cellScore = panelMean fun i ↦ panelMean (cellScore i) := by rfl

/-- Unweighted pooled aggregate across `(Fam × Sz)` panels. -/
noncomputable def pooledPanelMean {Fam Sz : Type*} [Fintype Fam] [Fintype Sz]
    (panelScore : Fam → Sz → ℝ) : ℝ :=
  (Fintype.card (Fam × Sz) : ℝ)⁻¹ * ∑ p : Fam × Sz, panelScore p.1 p.2

/-- Definitional expansion of `pooledPanelMean`. -/
theorem pooledPanelMean_def {Fam Sz : Type*} [Fintype Fam] [Fintype Sz]
    (panelScore : Fam → Sz → ℝ) :
    pooledPanelMean panelScore =
      (Fintype.card (Fam × Sz) : ℝ)⁻¹ * ∑ p : Fam × Sz, panelScore p.1 p.2 := by rfl

/-- Two-stage panel-equal pooled estimator across heterogeneous panel instance types `Inst f s`
and heterogeneous seed budgets `Seed f s`. -/
noncomputable def pooledEstimator {Fam Sz : Type*} [Fintype Fam] [Fintype Sz]
    {Inst : Fam → Sz → Type*} {Seed : Fam → Sz → Type*}
    [∀ f s, Fintype (Inst f s)] [∀ f s, Fintype (Seed f s)]
    (cellScore : ∀ f s, Inst f s → Seed f s → ℝ) : ℝ :=
  pooledPanelMean fun f s ↦ panelRunMean (cellScore f s)

/-- Definitional expansion of `pooledEstimator`. -/
theorem pooledEstimator_def {Fam Sz : Type*} [Fintype Fam] [Fintype Sz]
    {Inst : Fam → Sz → Type*} {Seed : Fam → Sz → Type*}
    [∀ f s, Fintype (Inst f s)] [∀ f s, Fintype (Seed f s)]
    (cellScore : ∀ f s, Inst f s → Seed f s → ℝ) :
    pooledEstimator cellScore = pooledPanelMean fun f s ↦ panelRunMean (cellScore f s) := by rfl

/-- Adding a constant `δ` across a nonempty finite index type shifts `panelMean` by `δ`. -/
@[simp]
theorem panelMean_add_const {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (δ : ℝ) :
    panelMean (fun i ↦ x i + δ) = panelMean x + δ := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [panelMean, panelMean, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, left_distrib, inv_mul_cancel_left₀ hcard]

/-- Range preservation of `panelMean`: if every entry lies in `[a, b]`, so does `panelMean x`. -/
theorem panelMean_mem_Icc {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ} {a b : ℝ}
    (hx : ∀ i, x i ∈ Set.Icc a b) :
    panelMean x ∈ Set.Icc a b := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hlo : (Fintype.card ι : ℝ) * a ≤ ∑ i : ι, x i := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hx i).1
  have hhi : (∑ i : ι, x i) ≤ (Fintype.card ι : ℝ) * b := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hx i).2
  rw [panelMean, Set.mem_Icc]
  exact ⟨by have h := mul_le_mul_of_nonneg_left hlo (inv_pos.mpr hpos).le
            rwa [inv_mul_cancel_left₀ hpos.ne'] at h,
         by have h := mul_le_mul_of_nonneg_left hhi (inv_pos.mpr hpos).le
            rwa [inv_mul_cancel_left₀ hpos.ne'] at h⟩

/-- Factorization of `pooledPanelMean` into the unweighted mean across families of each family's
unweighted mean across sizes. -/
theorem pooledPanelMean_eq_family_mean {Fam Sz : Type*} [Fintype Fam] [Fintype Sz]
    (panelScore : Fam → Sz → ℝ) :
    pooledPanelMean panelScore = panelMean fun f ↦ panelMean (panelScore f) := by
  rw [pooledPanelMean, panelMean, Fintype.card_prod, Nat.cast_mul, mul_inv_rev,
    mul_comm (Fintype.card Sz : ℝ)⁻¹, Fintype.sum_prod_type]
  simp only [panelMean, Finset.mul_sum, mul_assoc]

/-- Equal family share of `pooledPanelMean`: shifting a single family `f₀`'s panel scores by `δ`
shifts the pooled aggregate by `(Fintype.card Fam : ℝ)⁻¹ * δ`. -/
theorem pooledPanelMean_update_family {Fam Sz : Type*} [Fintype Fam] [DecidableEq Fam]
    [Fintype Sz] [Nonempty Sz] (panelScore : Fam → Sz → ℝ) (f₀ : Fam) (δ : ℝ) :
    pooledPanelMean (fun f s ↦ panelScore f s + if f = f₀ then δ else 0) =
      pooledPanelMean panelScore + (Fintype.card Fam : ℝ)⁻¹ * δ := by
  rw [pooledPanelMean_eq_family_mean, pooledPanelMean_eq_family_mean, panelMean, panelMean]
  have hinner : ∀ f : Fam,
      panelMean (fun s : Sz ↦ panelScore f s + if f = f₀ then δ else 0) =
        panelMean (panelScore f) + if f = f₀ then δ else 0 := fun f ↦ by
    split_ifs with hf
    · exact panelMean_add_const (panelScore f) δ
    · simp
  simp_rw [hinner]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ f₀ (fun _ ↦ δ)]
  simp only [Finset.mem_univ, ↓reduceIte, left_distrib]

/-- Equal family share of the two-stage `pooledEstimator`: shifting every run score of a single
family `f₀` by `δ` shifts the pooled headline by `(Fintype.card Fam : ℝ)⁻¹ * δ`, independent of
the heterogeneous instance counts `Fintype.card (Inst f s)` and seed counts
`Fintype.card (Seed f s)` across panels. -/
theorem pooledEstimator_shift_family {Fam Sz : Type*} [Fintype Fam] [DecidableEq Fam]
    [Fintype Sz] [Nonempty Sz] {Inst : Fam → Sz → Type*} {Seed : Fam → Sz → Type*}
    [∀ f s, Fintype (Inst f s)] [∀ f s, Fintype (Seed f s)]
    (f₀ : Fam) [∀ s, Nonempty (Inst f₀ s)] [∀ s, Nonempty (Seed f₀ s)]
    (cellScore : ∀ f s, Inst f s → Seed f s → ℝ) (δ : ℝ) :
    pooledEstimator (fun f s i sd ↦ cellScore f s i sd + if f = f₀ then δ else 0) =
      pooledEstimator cellScore + (Fintype.card Fam : ℝ)⁻¹ * δ := by
  rw [pooledEstimator, pooledEstimator, ← pooledPanelMean_update_family _ f₀ δ]
  congr 1; ext f s
  rcases eq_or_ne f f₀ with rfl | hf
  · simp [panelRunMean]
  · simp only [hf, ↓reduceIte, add_zero]

/-- Five-family benchmark specialization: on `Fin 5` families and any nonempty finite size grid,
shifting one family's run scores by `δ` shifts `pooledEstimator` by `(1 / 5 : ℝ) * δ`, regardless
of each panel's instance count or seed count. -/
theorem pooledEstimator_shift_family_five {Sz : Type*} [Fintype Sz] [Nonempty Sz]
    {Inst : Fin 5 → Sz → Type*} {Seed : Fin 5 → Sz → Type*}
    [∀ f s, Fintype (Inst f s)] [∀ f s, Fintype (Seed f s)]
    (f₀ : Fin 5) [∀ s, Nonempty (Inst f₀ s)] [∀ s, Nonempty (Seed f₀ s)]
    (cellScore : ∀ f s, Inst f s → Seed f s → ℝ) (δ : ℝ) :
    pooledEstimator (fun f s i sd ↦ cellScore f s i sd + if f = f₀ then δ else 0) =
      pooledEstimator cellScore + (1 / 5 : ℝ) * δ := by
  rw [pooledEstimator_shift_family f₀ cellScore δ]; norm_num

/-- Range preservation of `pooledEstimator`: if every scheduled run score lies in `[a, b]` (in
particular `[-1, 1]` in general or `[0, 1]` under a post-fold reference), then `pooledEstimator`
also lies in `[a, b]`. -/
theorem pooledEstimator_mem_Icc {Fam Sz : Type*} [Fintype Fam] [Fintype Sz]
    [Nonempty Fam] [Nonempty Sz]
    {Inst : Fam → Sz → Type*} {Seed : Fam → Sz → Type*}
    [∀ f s, Fintype (Inst f s)] [∀ f s, Fintype (Seed f s)]
    [∀ f s, Nonempty (Inst f s)] [∀ f s, Nonempty (Seed f s)]
    {cellScore : ∀ f s, Inst f s → Seed f s → ℝ} {a b : ℝ}
    (hcell : ∀ f s i sd, cellScore f s i sd ∈ Set.Icc a b) :
    pooledEstimator cellScore ∈ Set.Icc a b := by
  rw [pooledEstimator, pooledPanelMean_eq_family_mean]
  refine panelMean_mem_Icc fun f ↦ panelMean_mem_Icc fun s ↦ ?_
  exact panelMean_mem_Icc fun i ↦ panelMean_mem_Icc fun sd ↦ hcell f s i sd

end Papers.arxiv_2609_29597
