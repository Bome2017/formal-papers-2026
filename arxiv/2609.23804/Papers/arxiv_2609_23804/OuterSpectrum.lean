module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Normalized Orbit Frames and
   Essential Spectrum", arXiv:2609.23804, https://arxiv.org/abs/2609.23804. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23804.CircleHarmonic
public import Papers.arxiv_2609_23804.MeasureModel
public import Papers.arxiv_2609_23804.SpectralBridge

import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.UrysohnsLemma

/-!
# The Outer Spectral Set and Operator Consequences

Formalizes Section 3 (`lem:3-1`, `lem:3-2`, `thm:3-3`, `thm:3-4`, `thm:3-5`, `cor:3-6`,
`cor:3-7`) of James Tian, *Normalized Orbit Frames and Essential Spectrum* (`arXiv:2609.23804`):

1. **Outer spectral set** (`eq:c-1`): `outerSpectralSet μ = Measure.support μ ∩ Metric.sphere 0 1`,
   closedness and measurability.
2. **Moment-ratio asymptotics** (`lem:3-1`): `moment μ (n + k) / moment μ n → 1` as `n → ∞`
   when `outerRadius μ = 1` and all moments are positive.
3. **Radial moment probability measures** (`eq:3-1a`, `lem:3-2`): `radialMomentMeasure μ n` and
   `radialMomentMeasureProb`, with every weak subsequential limit supported in
   `outerSpectralSet μ`.
4. **Lower bound, sharpness, and rigidity** (`thm:3-3`, `thm:3-4`, `thm:3-5`): if
   `(normMonomial μ)` is a Bessel family with bound `B`, then `1 ≤ B * haarCircle.real E_μ` and
   `0 < haarCircle.real E_μ`; conversely every closed `F ⊆ Metric.sphere 0 1` with
   `0 < haarCircle.real F` achieves optimal Bessel bound `(haarCircle.real F)⁻¹`; and equality
   `B * haarCircle.real E_μ = 1` forces full weak convergence of `radialMomentMeasureProb μ` to
   normalized Haar measure restricted to `E_μ`.
5. **Operator consequences** (`cor:3-6`, `cor:3-7`): for a bounded normal operator `T` and cyclic
   vector `g` with `(T ^ n) g ≠ 0` for all `n`, any Bessel bound `B` for the normalized orbit
   satisfies `1 ≤ B * haarCircle.real (outerSpectralSet μ_scaled)`, ruling out Besselness when
   `T` is self-adjoint.

## Main declarations

- `outerSpectralSet`, `isClosed_outerSpectralSet`, `measurableSet_outerSpectralSet`
- `tendsto_moment_add_div_moment`
- `radialMomentMeasure`, `isProbabilityMeasure_radialMomentMeasure`,
  `radialMomentMeasure_closedBall_compl`, `radialMomentMeasure_support_compl`,
  `radialMomentMeasureProb`
- `support_subseq_limit_subset_outerSpectralSet`
- `besselBound_mul_haarCircle_outerSpectralSet_ge_one`
- `exists_measure_sharp_besselBound`
- `tendsto_radialMomentMeasure_of_besselBound_mul_eq_one`
- `besselBound_mul_haarCircle_outerSpectralSet_operator_ge_one`
- `not_isBesselFamily_normalizedOrbit_of_isSelfAdjoint`

## Source correspondence

From `orbit.tex` (`arXiv:2609.23804`, Section 3, lines 542–897):

- `\label{eq:c-1}`: `outerSpectralSet`, `isClosed_outerSpectralSet`,
  `measurableSet_outerSpectralSet`.
- `\label{lem:3-1}`: `tendsto_moment_add_div_moment`.
- `\label{eq:3-1a}` & `\label{lem:3-2}`: `radialMomentMeasure`,
  `isProbabilityMeasure_radialMomentMeasure`, `radialMomentMeasure_closedBall_compl`,
  `radialMomentMeasure_support_compl`, `radialMomentMeasureProb`,
  `support_subseq_limit_subset_outerSpectralSet`.
- `\label{thm:3-3}` & `\label{eq:3-1}`: `besselBound_mul_haarCircle_outerSpectralSet_ge_one`.
- `\label{thm:3-4}` & `\label{eq:3-4}`: `exists_measure_sharp_besselBound`.
- `\label{thm:3-5}` & `\label{eq:3-9}`: `tendsto_radialMomentMeasure_of_besselBound_mul_eq_one`.
- `\label{cor:3-6}` & `\label{eq:3-11}`:
  `besselBound_mul_haarCircle_outerSpectralSet_operator_ge_one`.
- `\label{cor:3-7}`: `not_isBesselFamily_normalizedOrbit_of_isSelfAdjoint`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2609_23804

/-! ### Outer spectral set -/

section OuterSpectralSet

/-- Outer spectral set `E_μ = supp(μ) ∩ 𝕋` (`eq:c-1`). -/
noncomputable def outerSpectralSet (μ : Measure ℂ) : Set ℂ :=
  Measure.support μ ∩ Metric.sphere (0 : ℂ) 1

/-- Definitional equation for `outerSpectralSet`. -/
theorem outerSpectralSet_def (μ : Measure ℂ) :
    outerSpectralSet μ = Measure.support μ ∩ Metric.sphere (0 : ℂ) 1 := by
  unfold outerSpectralSet
  rfl

/-- `outerSpectralSet μ` is closed in `ℂ`. -/
theorem isClosed_outerSpectralSet (μ : Measure ℂ) : IsClosed (outerSpectralSet μ) :=
  Measure.isClosed_support.inter Metric.isClosed_sphere

/-- `outerSpectralSet μ` is Borel measurable. -/
theorem measurableSet_outerSpectralSet (μ : Measure ℂ) : MeasurableSet (outerSpectralSet μ) :=
  (isClosed_outerSpectralSet μ).measurableSet

/-- `outerSpectralSet μ` is contained in the unit circle `Metric.sphere (0 : ℂ) 1`. -/
theorem outerSpectralSet_subset_sphere (μ : Measure ℂ) :
    outerSpectralSet μ ⊆ Metric.sphere (0 : ℂ) 1 :=
  Set.inter_subset_right

/-- `outerSpectralSet μ` is contained in `Measure.support μ`. -/
theorem outerSpectralSet_subset_support (μ : Measure ℂ) :
    outerSpectralSet μ ⊆ Measure.support μ :=
  Set.inter_subset_left

/-- `outerSpectralSet μ` is contained in the closed unit disk `Metric.closedBall (0 : ℂ) 1`. -/
theorem outerSpectralSet_subset_closedBall (μ : Measure ℂ) :
    outerSpectralSet μ ⊆ Metric.closedBall (0 : ℂ) 1 :=
  (outerSpectralSet_subset_sphere μ).trans Metric.sphere_subset_closedBall

end OuterSpectralSet

/-! ### Moment-ratio asymptotics (Lemma 3.1) -/

section MomentRatioAsymptotics

private lemma moment_sq_le_mul {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (hm : ∀ n, 0 < moment μ n) (n : ℕ) :
    (moment μ (n + 1)) ^ 2 ≤ moment μ n * moment μ (n + 2) := by
  let t : ℝ := moment μ (n + 1) / moment μ (n + 2)
  have h0 : Integrable (fun z : ℂ ↦ ‖z‖ ^ (2 * n)) μ := integrable_norm_pow_two_mul hμ n
  have h1 : Integrable (fun z : ℂ ↦ (2 * t) * ‖z‖ ^ (2 * (n + 1))) μ :=
    (integrable_norm_pow_two_mul hμ (n + 1)).const_mul (2 * t)
  have h2 : Integrable (fun z : ℂ ↦ t ^ 2 * ‖z‖ ^ (2 * (n + 2))) μ :=
    (integrable_norm_pow_two_mul hμ (n + 2)).const_mul (t ^ 2)
  have hnonneg : 0 ≤ ∫ z : ℂ, (‖z‖ ^ n - t * ‖z‖ ^ (n + 2)) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∀ z : ℂ, (‖z‖ ^ n - t * ‖z‖ ^ (n + 2)) ^ 2 =
      ‖z‖ ^ (2 * n) - (2 * t) * ‖z‖ ^ (2 * (n + 1)) + t ^ 2 * ‖z‖ ^ (2 * (n + 2)) := by
    intro z
    have hp0 : (‖z‖ ^ n) ^ 2 = ‖z‖ ^ (2 * n) := by rw [← pow_mul, mul_comm]
    have hp1 : ‖z‖ ^ n * ‖z‖ ^ (n + 2) = ‖z‖ ^ (2 * (n + 1)) := by
      rw [← pow_add]
      congr 1
      omega
    have hp2 : (‖z‖ ^ (n + 2)) ^ 2 = ‖z‖ ^ (2 * (n + 2)) := by rw [← pow_mul, mul_comm]
    calc (‖z‖ ^ n - t * ‖z‖ ^ (n + 2)) ^ 2
        = (‖z‖ ^ n) ^ 2 - (2 * t) * (‖z‖ ^ n * ‖z‖ ^ (n + 2)) + t ^ 2 * (‖z‖ ^ (n + 2)) ^ 2 := by
          ring
      _ = ‖z‖ ^ (2 * n) - (2 * t) * ‖z‖ ^ (2 * (n + 1)) + t ^ 2 * ‖z‖ ^ (2 * (n + 2)) := by
          rw [hp0, hp1, hp2]
  have h01 : Integrable (fun z : ℂ ↦ ‖z‖ ^ (2 * n) - (2 * t) * ‖z‖ ^ (2 * (n + 1))) μ := h0.sub h1
  simp_rw [hexp] at hnonneg
  rw [integral_add h01 h2, integral_sub h0 h1, integral_const_mul,
    integral_const_mul, ← moment_def μ n, ← moment_def μ (n + 1), ← moment_def μ (n + 2)]
    at hnonneg
  have hne : moment μ (n + 2) ≠ 0 := (hm (n + 2)).ne'
  have hval : moment μ n - (2 * t) * moment μ (n + 1) + t ^ 2 * moment μ (n + 2) =
      moment μ n - (moment μ (n + 1)) ^ 2 / moment μ (n + 2) := by
    dsimp [t]
    field_simp [hne]
    ring
  rw [hval, sub_nonneg, div_le_iff₀ (hm (n + 2))] at hnonneg
  exact hnonneg

private lemma tendsto_finset_prod_rpow_inv_nat {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_mono : Monotone r) {a : ℝ} (ha_pos : 0 < a) (hr_lim : Tendsto r atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ (∏ j ∈ Finset.range n, r j) ^ ((1 : ℝ) / n)) atTop (𝓝 a) := by
  have hr_le_a : ∀ j : ℕ, r j ≤ a := fun j ↦ hr_mono.ge_of_tendsto hr_lim j
  rw [tendsto_order]
  refine ⟨fun c hc ↦ ?_, fun b hb ↦ ?_⟩
  · by_cases hc0 : c ≤ 0
    · filter_upwards [eventually_ge_atTop 1] with n _
      have hprod_pos : 0 < ∏ j ∈ Finset.range n, r j :=
        Finset.prod_pos fun j _ ↦ hr_pos j
      exact lt_of_le_of_lt hc0 (Real.rpow_pos_of_pos hprod_pos _)
    push Not at hc0
    set c' : ℝ := (c + a) / 2
    have hc'0 : 0 < c' := by dsimp [c']; linarith
    have hcc' : c < c' := by dsimp [c']; linarith
    have hc'a : c' < a := by dsimp [c']; linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hr_lim.eventually (lt_mem_nhds hc'a))
    let P₀ : ℝ := ∏ j ∈ Finset.range N, r j
    have hP₀_pos : 0 < P₀ := Finset.prod_pos fun j _ ↦ hr_pos j
    let C : ℝ := P₀ * c' ^ (-(N : ℤ))
    have hC_pos : 0 < C := mul_pos hP₀_pos (zpow_pos hc'0 _)
    have hClim : Tendsto (fun n : ℕ ↦ C ^ ((1 : ℝ) / n) * c') atTop (𝓝 c') := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n : ℕ ↦ C ^ ((1 : ℝ) / n)) atTop (𝓝 (C ^ (0 : ℝ))) :=
        (Real.continuousAt_const_rpow hC_pos.ne').tendsto.comp h1
      simpa using h2.mul tendsto_const_nhds
    filter_upwards [hClim.eventually (lt_mem_nhds hcc'), eventually_ge_atTop (max N 1)] with
      n hlt hn
    have hNn : N ≤ n := le_trans (le_max_left N 1) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsplit : ∏ j ∈ Finset.range n, r j = P₀ * ∏ j ∈ Finset.Ico N n, r j :=
      (Finset.prod_range_mul_prod_Ico r hNn).symm
    have htail : c' ^ (n - N) ≤ ∏ j ∈ Finset.Ico N n, r j := by
      have hsub : ∀ s : Finset ℕ, (∀ j ∈ s, c' ≤ r j) → c' ^ s.card ≤ ∏ j ∈ s, r j := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih =>
          rw [Finset.card_insert_of_notMem hx, pow_succ', Finset.prod_insert hx]
          exact mul_le_mul (hs x (Finset.mem_insert_self x s))
            (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
            (pow_nonneg hc'0.le _) (le_trans hc'0.le (hs x (Finset.mem_insert_self x s)))
      rw [← Nat.card_Ico N n]
      exact hsub (Finset.Ico N n) fun j hj ↦ (hN j (Finset.mem_Ico.mp hj).1).le
    have hlow : C * c' ^ n ≤ ∏ j ∈ Finset.range n, r j := by
      have hpow_eq : c' ^ (-(N : ℤ)) * c' ^ n = c' ^ (n - N) := by
        rw [← zpow_natCast c' n, ← zpow_natCast c' (n - N), ← zpow_add₀ hc'0.ne']
        congr 1
        omega
      calc C * c' ^ n = P₀ * (c' ^ (-(N : ℤ)) * c' ^ n) := by dsimp [C]; ring
        _ = P₀ * c' ^ (n - N) := by rw [hpow_eq]
        _ ≤ P₀ * ∏ j ∈ Finset.Ico N n, r j := mul_le_mul_of_nonneg_left htail hP₀_pos.le
        _ = ∏ j ∈ Finset.range n, r j := hsplit.symm
    have hrpow := Real.rpow_le_rpow (mul_nonneg hC_pos.le (pow_nonneg hc'0.le n)) hlow
      (one_div_nonneg.mpr (Nat.cast_nonneg n))
    rw [Real.mul_rpow hC_pos.le (pow_nonneg hc'0.le n), ← Real.rpow_natCast c' n,
      ← Real.rpow_mul hc'0.le, mul_one_div_cancel hn0, Real.rpow_one] at hrpow
    exact lt_of_lt_of_le hlt hrpow
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hprod_le : ∀ m : ℕ, ∏ j ∈ Finset.range m, r j ≤ a ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, pow_succ]
        exact mul_le_mul ih (hr_le_a m) (hr_pos m).le (pow_nonneg ha_pos.le m)
    have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.range n, r j :=
      Finset.prod_nonneg fun j _ ↦ (hr_pos j).le
    have hrpow := Real.rpow_le_rpow hprod_nonneg (hprod_le n)
      (one_div_nonneg.mpr (Nat.cast_nonneg n))
    rw [← Real.rpow_natCast a n, ← Real.rpow_mul ha_pos.le, mul_one_div_cancel hn0,
      Real.rpow_one] at hrpow
    exact lt_of_le_of_lt hrpow hb

/-- **Lemma 3.1 (`lem:3-1`)**: for a finite measure `μ` on `Metric.closedBall 0 1` with
`outerRadius μ = 1` and `∀ n, 0 < moment μ n`, the consecutive and `k`-step moment ratios satisfy
`moment μ (n + k) / moment μ n → 1` as `n → ∞`. -/
theorem tendsto_moment_add_div_moment {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (hr : outerRadius μ = 1)
    (hm : ∀ n, 0 < moment μ n) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ moment μ (n + k) / moment μ n) atTop (𝓝 1) := by
  let r : ℕ → ℝ := fun n ↦ moment μ (n + 1) / moment μ n
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ div_pos (hm (n + 1)) (hm n)
  have hr_le_one : ∀ n : ℕ, r n ≤ 1 := fun n ↦
    (div_le_one (hm n)).mpr (moment_antitone hμ (Nat.le_succ n))
  have hr_mono : Monotone r := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    dsimp [r]
    rw [div_le_div_iff₀ (hm n) (hm (n + 1))]
    have hcs := moment_sq_le_mul hμ hm n
    nlinarith [sq (moment μ (n + 1))]
  have hbdd : BddAbove (Set.range r) := ⟨1, by rintro _ ⟨n, rfl⟩; exact hr_le_one n⟩
  let a : ℝ := ⨆ n : ℕ, r n
  have ha_pos : 0 < a := lt_of_lt_of_le (hr_pos 0) (le_ciSup hbdd 0)
  have hr_lim_a : Tendsto r atTop (𝓝 a) := tendsto_atTop_ciSup hr_mono hbdd
  have hprod_eq : ∀ n : ℕ, ∏ j ∈ Finset.range n, r j = moment μ n / moment μ 0 := by
    intro n
    induction n with
    | zero => simp [div_self (hm 0).ne']
    | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      dsimp [r]
      rw [mul_comm]
      exact div_mul_div_cancel₀ (hm n).ne'
  have hlim_geom : Tendsto (fun n : ℕ ↦ (∏ j ∈ Finset.range n, r j) ^ ((1 : ℝ) / n)) atTop (𝓝 a) :=
    tendsto_finset_prod_rpow_inv_nat hr_pos hr_mono ha_pos hr_lim_a
  have hlim_one :
      Tendsto (fun n : ℕ ↦ (∏ j ∈ Finset.range n, r j) ^ ((1 : ℝ) / n)) atTop (𝓝 1) := by
    have heq : (fun n : ℕ ↦ (∏ j ∈ Finset.range n, r j) ^ ((1 : ℝ) / n)) =
        fun n : ℕ ↦ (moment μ n) ^ ((1 : ℝ) / n) / (moment μ 0) ^ ((1 : ℝ) / n) := by
      ext n
      rw [hprod_eq n, Real.div_rpow (hm n).le (hm 0).le]
    rw [heq]
    have hnum := tendsto_moment_rpow_inv_nat hμ hr hm
    have hden : Tendsto (fun n : ℕ ↦ (moment μ 0) ^ ((1 : ℝ) / n)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n : ℕ ↦ (moment μ 0) ^ ((1 : ℝ) / n)) atTop
          (𝓝 ((moment μ 0) ^ (0 : ℝ))) :=
        (Real.continuousAt_const_rpow (hm 0).ne').tendsto.comp h1
      simpa using h2
    have hdiv := hnum.div hden one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  have ha_eq_one : a = 1 := tendsto_nhds_unique hlim_geom hlim_one
  have hr_lim : Tendsto r atTop (𝓝 1) := ha_eq_one ▸ hr_lim_a
  have hk_prod : ∀ n : ℕ, moment μ (n + k) / moment μ n = ∏ j ∈ Finset.range k, r (n + j) := by
    intro n
    induction k with
    | zero => simp [div_self (hm n).ne']
    | succ k ih =>
      rw [Finset.prod_range_succ, ← ih, ← Nat.add_assoc]
      dsimp [r]
      rw [mul_comm]
      exact (div_mul_div_cancel₀ (hm (n + k)).ne').symm
  simp_rw [hk_prod]
  clear hk_prod
  have hlim_k : Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range k, r (n + j)) atTop
      (𝓝 (∏ _ ∈ Finset.range k, (1 : ℝ))) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Finset.prod_range_succ]
      exact ih.mul (hr_lim.comp (tendsto_add_atTop_nat k))
  simpa using hlim_k

end MomentRatioAsymptotics

/-! ### Radial moment probability measures and weak limits (Lemma 3.2) -/

section RadialMomentMeasures

/-- Radial moment measure `dη_n(z) = (|z|^(2n) / m_n) dμ(z)` (`eq:3-1a`). -/
noncomputable def radialMomentMeasure (μ : Measure ℂ) (n : ℕ) : Measure ℂ :=
  ENNReal.ofReal ((moment μ n)⁻¹) • μ.withDensity (fun z ↦ ENNReal.ofReal (‖z‖ ^ (2 * n)))

/-- Definitional equation for `radialMomentMeasure`. -/
theorem radialMomentMeasure_def (μ : Measure ℂ) (n : ℕ) :
    radialMomentMeasure μ n =
      ENNReal.ofReal ((moment μ n)⁻¹) •
        μ.withDensity (fun z ↦ ENNReal.ofReal (‖z‖ ^ (2 * n))) := by
  unfold radialMomentMeasure
  rfl

/-- `radialMomentMeasure μ n` is a probability measure whenever `0 < moment μ n`. -/
theorem isProbabilityMeasure_radialMomentMeasure {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) {n : ℕ} (hm : 0 < moment μ n) :
    IsProbabilityMeasure (radialMomentMeasure μ n) := by
  refine ⟨?_⟩
  rw [radialMomentMeasure_def, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_norm_pow_two_mul hμ n)
      (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) _),
    ← moment_def μ n, ← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le),
    inv_mul_cancel₀ hm.ne', ENNReal.ofReal_one]

/-- `radialMomentMeasure μ n` vanishes outside `Metric.closedBall (0 : ℂ) 1`. -/
theorem radialMomentMeasure_closedBall_compl {μ : Measure ℂ}
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (n : ℕ) :
    radialMomentMeasure μ n (Metric.closedBall (0 : ℂ) 1)ᶜ = 0 := by
  rw [radialMomentMeasure_def, smul_apply, smul_eq_mul,
    withDensity_apply _ Metric.isClosed_closedBall.measurableSet.compl,
    setLIntegral_measure_zero _ _ hμ, mul_zero]

/-- `radialMomentMeasure μ n` vanishes outside `Measure.support μ`. -/
theorem radialMomentMeasure_support_compl (μ : Measure ℂ) (n : ℕ) :
    radialMomentMeasure μ n (Measure.support μ)ᶜ = 0 := by
  rw [radialMomentMeasure_def, smul_apply, smul_eq_mul,
    withDensity_apply _ Measure.isClosed_support.measurableSet.compl,
    setLIntegral_measure_zero _ _ Measure.measure_compl_support, mul_zero]

/-- Package `radialMomentMeasure μ n` as a `ProbabilityMeasure (Metric.closedBall (0 : ℂ) 1)`. -/
noncomputable def radialMomentMeasureProb {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (hm : ∀ n, 0 < moment μ n) (n : ℕ) :
    ProbabilityMeasure (Metric.closedBall (0 : ℂ) 1) :=
  have := isProbabilityMeasure_radialMomentMeasure hμ (hm n)
  diskProbabilityMeasure (radialMomentMeasure μ n) (radialMomentMeasure_closedBall_compl hμ n)

private lemma integral_radialMomentMeasure {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) {n : ℕ} (hm : 0 < moment μ n)
    {f : ℂ → ℝ} (hf : Continuous f) :
    ∫ z : ℂ, f z ∂(radialMomentMeasure μ n) =
      (moment μ n)⁻¹ * ∫ z : ℂ, ‖z‖ ^ (2 * n) * f z ∂μ := by
  have hmeas : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ (2 * n))) := by fun_prop
  have hlt : ∀ᵐ z ∂μ, ENNReal.ofReal (‖z‖ ^ (2 * n)) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hint_prod : Integrable (fun z : ℂ ↦ ‖z‖ ^ (2 * n) * f z) μ := by
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf.continuousOn
    refine Integrable.of_bound
      ((by fun_prop : Continuous (fun z : ℂ ↦ ‖z‖ ^ (2 * n) * f z)).aestronglyMeasurable)
      (max |M| 0) ?_
    filter_upwards [compl_mem_ae_iff.mpr hμ] with z hz
    rw [compl_compl] at hz
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    have hz_norm : ‖z‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hpow_le : ‖z‖ ^ (2 * n) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz_norm
    have hf_le : ‖f z‖ ≤ max |M| 0 := (hM z hz).trans ((le_abs_self M).trans (le_max_left |M| 0))
    calc ‖z‖ ^ (2 * n) * ‖f z‖ ≤ 1 * max |M| 0 :=
          mul_le_mul hpow_le hf_le (norm_nonneg _) zero_le_one
      _ = max |M| 0 := one_mul _
  rw [radialMomentMeasure_def, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  have hfn : (fun z : ℂ ↦ (ENNReal.ofReal (‖z‖ ^ (2 * n))).toReal • f z) =
      fun z : ℂ ↦ ‖z‖ ^ (2 * n) * f z := by
    ext z
    rw [ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg _) _), smul_eq_mul]
  rw [hfn, ENNReal.toReal_ofReal (inv_nonneg.mpr hm.le), smul_eq_mul]

private lemma tendsto_integral_of_subseq_radialMomentMeasureProb {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (hm : ∀ n, 0 < moment μ n)
    {φ : ℕ → ℕ} {σ : ProbabilityMeasure (Metric.closedBall (0 : ℂ) 1)}
    (hφ_lim : Tendsto (radialMomentMeasureProb hμ hm ∘ φ) atTop (𝓝 σ))
    (f : C(ℂ, ℝ)) :
    Tendsto (fun k : ℕ ↦ ∫ z : ℂ, f z ∂(radialMomentMeasure μ (φ k))) atTop
      (𝓝 (∫ z : ℂ, f z ∂(Measure.map Subtype.val
        (σ : Measure (Metric.closedBall (0 : ℂ) 1))))) := by
  let fD : C(Metric.closedBall (0 : ℂ) 1, ℝ) := f.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_lim)
    (BoundedContinuousFunction.mkOfCompact fD)
  have hemb : MeasurableEmbedding (Subtype.val : Metric.closedBall (0 : ℂ) 1 → ℂ) :=
    MeasurableEmbedding.subtype_coe Metric.isClosed_closedBall.measurableSet
  have hlhs : (fun k : ℕ ↦ ∫ x : Metric.closedBall (0 : ℂ) 1,
      BoundedContinuousFunction.mkOfCompact fD x
        ∂((radialMomentMeasureProb hμ hm ∘ φ) k : Measure (Metric.closedBall (0 : ℂ) 1))) =
      fun k : ℕ ↦ ∫ z : ℂ, f z ∂(radialMomentMeasure μ (φ k)) := by
    ext k
    have := isProbabilityMeasure_radialMomentMeasure hμ (hm (φ k))
    exact integral_diskProbabilityMeasure (radialMomentMeasure μ (φ k))
      (radialMomentMeasure_closedBall_compl hμ (φ k)) f.continuous.aestronglyMeasurable
  have hrhs : (∫ x : Metric.closedBall (0 : ℂ) 1,
      BoundedContinuousFunction.mkOfCompact fD x ∂(σ : Measure (Metric.closedBall (0 : ℂ) 1))) =
      ∫ z : ℂ, f z ∂(Measure.map Subtype.val (σ : Measure (Metric.closedBall (0 : ℂ) 1))) :=
    (integral_map hemb.measurable.aemeasurable f.continuous.aestronglyMeasurable).symm
  rwa [hlhs, hrhs] at hweak

private lemma measure_pos_of_mem_support {μ : Measure ℂ} {z : ℂ} (hz : z ∈ Measure.support μ)
    {U : Set ℂ} (hU : IsOpen U) (hzU : z ∈ U) : 0 < μ U := by
  by_contra hnot
  have hzero : μ U = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
  have hev : ∀ᶠ u in (𝓝 z).smallSets, ¬ (0 < μ u) := by
    rw [eventually_smallSets]
    exact ⟨U, hU.mem_nhds hzU, fun u hu hpos ↦ hpos.ne' (measure_mono_null hu hzero)⟩
  exact (Measure.mem_support_iff.mp hz) hev

/-- **Lemma 3.2 (`lem:3-2`)**: every weak subsequential limit `σ` of `radialMomentMeasureProb hμ hm`
has pushforward support contained in `outerSpectralSet μ`. -/
theorem support_subseq_limit_subset_outerSpectralSet {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (hr : outerRadius μ = 1)
    (hm : ∀ n, 0 < moment μ n) {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    {σ : ProbabilityMeasure (Metric.closedBall (0 : ℂ) 1)}
    (hφ_lim : Tendsto (radialMomentMeasureProb hμ hm ∘ φ) atTop (𝓝 σ)) :
    Measure.support (Measure.map Subtype.val (σ : Measure (Metric.closedBall (0 : ℂ) 1))) ⊆
      outerSpectralSet μ := by
  let σ₀ : Measure ℂ := Measure.map Subtype.val (σ : Measure (Metric.closedBall (0 : ℂ) 1))
  have hσ₀_prob : IsProbabilityMeasure σ₀ :=
    ⟨by rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hσ₀_cb : σ₀ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0 := by
    rw [Measure.map_apply measurable_subtype_coe Metric.isClosed_closedBall.measurableSet.compl]
    have hemp : (Subtype.val : Metric.closedBall (0 : ℂ) 1 → ℂ) ⁻¹'
        (Metric.closedBall (0 : ℂ) 1)ᶜ = ∅ := by
      ext x
      simp
    rw [hemp, measure_empty]
  refine Set.subset_inter ?_ ?_
  · intro z hz
    by_contra hnot
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (Measure.isClosed_support.isOpen_compl.mem_nhds hnot)
    have hdisj : Disjoint (Metric.closedBall z (δ / 2)) (Metric.ball z δ)ᶜ := by
      rw [Set.disjoint_compl_right_iff_subset]
      exact Metric.closedBall_subset_ball (by linarith)
    obtain ⟨χ, hχK, hχU, hχ_supp, hχ01⟩ := exists_continuous_one_zero_of_isCompact
      (isCompact_closedBall z (δ / 2)) Metric.isOpen_ball.isClosed_compl hdisj
    have hχ_int : Integrable χ σ₀ := χ.continuous.integrable_of_hasCompactSupport hχ_supp
    have hlim := tendsto_integral_of_subseq_radialMomentMeasureProb hμ hm hφ_lim χ
    have hzero_seq : ∀ k : ℕ, ∫ w : ℂ, χ w ∂(radialMomentMeasure μ (φ k)) = 0 := by
      intro k
      refine integral_eq_zero_of_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (radialMomentMeasure_support_compl μ (φ k))] with w hw
      have hw_not_ball : w ∈ (Metric.ball z δ)ᶜ := fun hball ↦
        hw (hδ_sub (Metric.ball_subset_closedBall hball))
      exact hχU hw_not_ball
    simp_rw [hzero_seq] at hlim
    have hint_zero : ∫ w : ℂ, χ w ∂σ₀ = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
    have hpos_ball : 0 < σ₀ (Metric.ball z (δ / 2)) :=
      measure_pos_of_mem_support hz Metric.isOpen_ball
        (Metric.mem_ball_self (half_pos hδ_pos))
    have hle_int : σ₀.real (Metric.ball z (δ / 2)) ≤ ∫ w : ℂ, χ w ∂σ₀ := by
      calc σ₀.real (Metric.ball z (δ / 2))
          = ∫ _ in Metric.ball z (δ / 2), (1 : ℝ) ∂σ₀ := by simp
        _ ≤ ∫ w in Metric.ball z (δ / 2), χ w ∂σ₀ :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top σ₀ _))
              hχ_int.integrableOn Metric.isOpen_ball.measurableSet
              (fun w hw ↦ (hχK (Metric.ball_subset_closedBall hw)).ge)
        _ ≤ ∫ w : ℂ, χ w ∂σ₀ :=
            setIntegral_le_integral hχ_int (Eventually.of_forall fun w ↦ (hχ01 w).1)
    have hpos_real : 0 < σ₀.real (Metric.ball z (δ / 2)) :=
      ENNReal.toReal_pos hpos_ball.ne' (measure_ne_top σ₀ _)
    linarith
  · intro z hz
    have hz_cb : z ∈ Metric.closedBall (0 : ℂ) 1 := by
      by_contra hnot
      exact (measure_pos_of_mem_support hz
        Metric.isClosed_closedBall.isOpen_compl hnot).ne' hσ₀_cb
    rw [← Metric.ball_union_sphere] at hz_cb
    rcases hz_cb with hz_ball | hz_sph
    · exfalso
      rw [Metric.mem_ball, dist_zero_right] at hz_ball
      set r : ℝ := (‖z‖ + 1) / 2
      set r' : ℝ := (r + 1) / 2
      have hr_pos : 0 < r := by positivity
      have hzr : ‖z‖ < r := by dsimp [r]; linarith
      have hr_lt : r < 1 := by dsimp [r]; linarith
      have hrr' : r < r' := by dsimp [r']; linarith
      have hr'_lt : r' < 1 := by dsimp [r']; linarith
      have hdisj : Disjoint (Metric.closedBall (0 : ℂ) r) (Metric.ball (0 : ℂ) r')ᶜ := by
        rw [Set.disjoint_compl_right_iff_subset]
        exact Metric.closedBall_subset_ball hrr'
      obtain ⟨χ, hχK, hχU, hχ_supp, hχ01⟩ := exists_continuous_one_zero_of_isCompact
        (isCompact_closedBall (0 : ℂ) r) Metric.isOpen_ball.isClosed_compl hdisj
      have hχ_int : Integrable χ σ₀ := χ.continuous.integrable_of_hasCompactSupport hχ_supp
      have hsub_lim := tendsto_integral_of_subseq_radialMomentMeasureProb hμ hm hφ_lim χ
      have hbound : ∀ n : ℕ, 0 ≤ ∫ w : ℂ, χ w ∂(radialMomentMeasure μ n) ∧
          ∫ w : ℂ, χ w ∂(radialMomentMeasure μ n) ≤
            μ.real Set.univ * (r' ^ (2 * n) / moment μ n) := by
        intro n
        refine ⟨integral_nonneg fun w ↦ (hχ01 w).1, ?_⟩
        rw [integral_radialMomentMeasure hμ (hm n) χ.continuous]
        have hint_le : ∫ w : ℂ, ‖w‖ ^ (2 * n) * χ w ∂μ ≤
            ∫ _ : ℂ, r' ^ (2 * n) ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun w ↦
            mul_nonneg (pow_nonneg (norm_nonneg _) _) (hχ01 w).1)
            (integrable_const _) (Eventually.of_forall fun w ↦ ?_)
          by_cases hw : w ∈ Metric.ball (0 : ℂ) r'
          · rw [Metric.mem_ball, dist_zero_right] at hw
            calc ‖w‖ ^ (2 * n) * χ w
                ≤ r' ^ (2 * n) * 1 := mul_le_mul
                    (pow_le_pow_left₀ (norm_nonneg _) hw.le _) (hχ01 w).2
                    (hχ01 w).1 (pow_nonneg (by positivity) _)
              _ = r' ^ (2 * n) := mul_one _
          · have hzero : χ w = 0 := hχU hw
            simp [hzero, pow_nonneg (by positivity : 0 ≤ r')]
        have hconst_int : ∫ _ : ℂ, r' ^ (2 * n) ∂μ = μ.real Set.univ * r' ^ (2 * n) := by
          simp [mul_comm]
        rw [hconst_int] at hint_le
        calc (moment μ n)⁻¹ * ∫ w : ℂ, ‖w‖ ^ (2 * n) * χ w ∂μ
            ≤ (moment μ n)⁻¹ * (μ.real Set.univ * r' ^ (2 * n)) :=
              mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (hm n).le)
          _ = μ.real Set.univ * (r' ^ (2 * n) / moment μ n) := by
              rw [div_eq_inv_mul]
              ring
      have hsum_lim : Tendsto (fun n : ℕ ↦ μ.real Set.univ * (r' ^ (2 * n) / moment μ n))
          atTop (𝓝 0) := by
        have hs := (moment_summable_of_outerRadius_eq_one hμ hr hm (by positivity)
          hr'_lt).tendsto_atTop_zero
        simpa using tendsto_const_nhds.mul hs
      have hfull_zero : Tendsto (fun n : ℕ ↦ ∫ w : ℂ, χ w ∂(radialMomentMeasure μ n))
          atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
          (fun n ↦ (hbound n).1) (fun n ↦ (hbound n).2)
      have hint_zero : ∫ w : ℂ, χ w ∂σ₀ = 0 :=
        tendsto_nhds_unique hsub_lim (hfull_zero.comp hφ_mono.tendsto_atTop)
      have hpos_ball : 0 < σ₀ (Metric.ball (0 : ℂ) r) :=
        measure_pos_of_mem_support hz Metric.isOpen_ball
          (by simpa [Metric.mem_ball, dist_zero_right] using hzr)
      have hle_int : σ₀.real (Metric.ball (0 : ℂ) r) ≤ ∫ w : ℂ, χ w ∂σ₀ := by
        calc σ₀.real (Metric.ball (0 : ℂ) r)
            = ∫ _ in Metric.ball (0 : ℂ) r, (1 : ℝ) ∂σ₀ := by simp
          _ ≤ ∫ w in Metric.ball (0 : ℂ) r, χ w ∂σ₀ :=
              setIntegral_mono_on (integrableOn_const (measure_ne_top σ₀ _))
                hχ_int.integrableOn Metric.isOpen_ball.measurableSet
                (fun w hw ↦ (hχK (Metric.ball_subset_closedBall hw)).ge)
          _ ≤ ∫ w : ℂ, χ w ∂σ₀ :=
              setIntegral_le_integral hχ_int (Eventually.of_forall fun w ↦ (hχ01 w).1)
      have hpos_real : 0 < σ₀.real (Metric.ball (0 : ℂ) r) :=
        ENNReal.toReal_pos hpos_ball.ne' (measure_ne_top σ₀ _)
      linarith
    · exact hz_sph

end RadialMomentMeasures

/-! ### Bessel lower bound, sharpness, and rigidity (Theorems 3.3, 3.4, 3.5) -/

section MainTheorems

private lemma lp_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖(u : α → ℂ) x‖ ^ 2 ∂μ := by
  have h1 : ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    exact Complex.ofReal_pow ‖u‖ 2
  rw [L2.inner_def] at h1
  have hae : (fun x ↦ ⟪(u : α → ℂ) x, (u : α → ℂ) x⟫_ℂ) =ᵐ[μ]
      fun x ↦ ((‖(u : α → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards with x
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [integral_congr_ae hae, integral_complex_ofReal] at h1
  exact Complex.ofReal_injective h1

private lemma bessel_subseq_limit_le_haarCircle {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (hr : outerRadius μ = 1)
    (hm : ∀ n, 0 < moment μ n) {B : ℝ}
    (hB : InnerProductSpace.IsBesselFamily ℂ (normMonomial μ) B)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    {σ : ProbabilityMeasure (Metric.closedBall (0 : ℂ) 1)}
    (hφ_lim : Tendsto (radialMomentMeasureProb hμ hm ∘ φ) atTop (𝓝 σ)) :
    Measure.map Subtype.val (σ : Measure (Metric.closedBall (0 : ℂ) 1)) ≤
      ENNReal.ofReal B • haarCircle := by
  let σ₀ : Measure ℂ := Measure.map Subtype.val (σ : Measure (Metric.closedBall (0 : ℂ) 1))
  have hσ₀_fin : IsFiniteMeasure σ₀ := by
    dsimp [σ₀]
    exact Measure.isFiniteMeasure_map (σ : Measure (Metric.closedBall (0 : ℂ) 1)) Subtype.val
  have hsupp_sub : Measure.support σ₀ ⊆ outerSpectralSet μ :=
    support_subseq_limit_subset_outerSpectralSet hμ hr hm hφ_mono hφ_lim
  have hσ₀_sph : σ₀ (Metric.sphere (0 : ℂ) 1)ᶜ = 0 := by
    refine measure_mono_null (Set.compl_subset_compl.mpr
      (hsupp_sub.trans (outerSpectralSet_subset_sphere μ))) ?_
    exact Measure.measure_compl_support
  refine measure_le_of_poly_sq_le hσ₀_sph hB.nonneg fun p ↦ ?_
  have hstep : ∀ n : ℕ,
      ∫ z : ℂ, ‖p.eval z‖ ^ 2 ∂(radialMomentMeasure μ n) ≤
        B * ∑ k ∈ p.support, ‖p.coeff k‖ ^ 2 * (moment μ (n + k) / moment μ n) := by
    intro n
    let c : ℕ → ℂ := fun k ↦ p.coeff k * (Real.sqrt (moment μ (n + k)) : ℂ)
    let g : H0Space μ hm := ∑ k ∈ p.support, c k • basisVec (moment μ) hm (n + k)
    let y : Lp ℂ 2 μ := ∑ k ∈ p.support, c k • normMonomial μ (n + k)
    have hsyn_g : synthesisOp μ hm hB g = y := by
      simp only [g, y, map_sum, map_smul, synthesisOp_basisVec]
    have hy_norm_le : ‖y‖ ^ 2 ≤ B * ‖g‖ ^ 2 := by
      have h1 : ‖y‖ ^ 2 = RCLike.re ⟪synthesisOp μ hm hB g, y⟫_ℂ := by
        rw [hsyn_g, inner_self_eq_norm_sq]
      have h2 : RCLike.re ⟪synthesisOp μ hm hB g, y⟫_ℂ ≤ ‖g‖ * (Real.sqrt B * ‖y‖) := by
        rw [inner_synthesisOp_left]
        calc RCLike.re ⟪g, analysisOp μ hm hB y⟫_ℂ
            ≤ ‖⟪g, analysisOp μ hm hB y⟫_ℂ‖ := RCLike.re_le_norm _
          _ ≤ ‖g‖ * ‖analysisOp μ hm hB y‖ := norm_inner_le_norm _ _
          _ ≤ ‖g‖ * (‖analysisOp μ hm hB‖ * ‖y‖) :=
              mul_le_mul_of_nonneg_left ((analysisOp μ hm hB).le_opNorm y) (norm_nonneg _)
          _ ≤ ‖g‖ * (Real.sqrt B * ‖y‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (norm_analysisOp_le μ hm hB) (norm_nonneg _))
                (norm_nonneg _)
      by_cases hy0 : ‖y‖ = 0
      · simp [hy0, mul_nonneg hB.nonneg (sq_nonneg _)]
      · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
        have hlin : ‖y‖ ≤ Real.sqrt B * ‖g‖ := by
          nlinarith [sq ‖y‖]
        calc ‖y‖ ^ 2 ≤ (Real.sqrt B * ‖g‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hlin 2
          _ = B * ‖g‖ ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hB.nonneg]
    have hg_norm_sq : ‖g‖ ^ 2 = ∑ k ∈ p.support, ‖c k‖ ^ 2 := by
      have horth := orthonormal_basisVec (moment μ) hm
      have hsum_sq : ∀ s : Finset ℕ,
          ‖∑ k ∈ s, c k • basisVec (moment μ) hm (n + k)‖ ^ 2 = ∑ k ∈ s, ‖c k‖ ^ 2 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have horth_a : ⟪c a • basisVec (moment μ) hm (n + a),
              ∑ k ∈ s, c k • basisVec (moment μ) hm (n + k)⟫_ℂ = 0 := by
            rw [inner_sum]
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hne : n + a ≠ n + k := by
              have hak : a ≠ k := fun h ↦ ha (h ▸ hk)
              omega
            rw [inner_smul_left, inner_smul_right, horth.2 hne, mul_zero, mul_zero]
          have hpyth := norm_add_sq (𝕜 := ℂ)
            (c a • basisVec (moment μ) hm (n + a))
            (∑ k ∈ s, c k • basisVec (moment μ) hm (n + k))
          have hre0 : RCLike.re ⟪c a • basisVec (moment μ) hm (n + a),
              ∑ k ∈ s, c k • basisVec (moment μ) hm (n + k)⟫_ℂ = 0 := by
            rw [horth_a, map_zero]
          rw [hre0, norm_smul, horth.1 (n + a), mul_one] at hpyth
          linarith
      exact hsum_sq p.support
    have hae_y : (y : ℂ → ℂ) =ᵐ[μ] fun z : ℂ ↦ z ^ n * p.eval z := by
      have hae_sum : (y : ℂ → ℂ) =ᵐ[μ]
          fun z : ℂ ↦ ∑ k ∈ p.support, c k * ((normMonomial μ (n + k) : ℂ → ℂ) z) := by
        dsimp [y]
        induction p.support using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact Lp.coeFn_zero ℂ 2 μ
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add (c a • normMonomial μ (n + a)) _,
            Lp.coeFn_smul (c a) (normMonomial μ (n + a)), ih] with z hadd hsmul hih
          rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hih, Finset.sum_insert ha]
      have hae_mon : ∀ᵐ z ∂μ, ∀ k ∈ p.support,
          (normMonomial μ (n + k) : ℂ → ℂ) z = z ^ (n + k) / (Real.sqrt (moment μ (n + k)) : ℂ) :=
        (ae_ball_iff p.support.countable_toSet).mpr fun k _ ↦ normMonomial_ae_eq hμ (n + k)
      filter_upwards [hae_sum, hae_mon] with z hz1 hz2
      rw [hz1, Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : (Real.sqrt (moment μ (n + k)) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (hm (n + k))).ne'
      dsimp [c]
      rw [hz2 k hk, mul_assoc, mul_div_cancel₀ _ hne, pow_add]
      ring
    have hy_int : ‖y‖ ^ 2 = ∫ z : ℂ, ‖z‖ ^ (2 * n) * ‖p.eval z‖ ^ 2 ∂μ := by
      rw [lp_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hae_y] with z hz
      rw [hz, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm n 2]
    have hg_sum : ∑ k ∈ p.support, ‖c k‖ ^ 2 =
        ∑ k ∈ p.support, ‖p.coeff k‖ ^ 2 * moment μ (n + k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [c]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (hm (n + k)).le]
    have hcont_p : Continuous (fun z : ℂ ↦ ‖p.eval z‖ ^ 2) := by fun_prop
    rw [integral_radialMomentMeasure hμ (hm n) hcont_p]
    calc (moment μ n)⁻¹ * ∫ z : ℂ, ‖z‖ ^ (2 * n) * ‖p.eval z‖ ^ 2 ∂μ
        = (moment μ n)⁻¹ * ‖y‖ ^ 2 := by rw [hy_int]
      _ ≤ (moment μ n)⁻¹ * (B * ∑ k ∈ p.support, ‖p.coeff k‖ ^ 2 * moment μ (n + k)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (hm n).le)
          rw [hg_norm_sq, hg_sum] at hy_norm_le
          exact hy_norm_le
      _ = B * ∑ k ∈ p.support, ‖p.coeff k‖ ^ 2 * (moment μ (n + k) / moment μ n) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [div_eq_inv_mul]
          ring
  let fpoly : C(ℂ, ℝ) := ⟨fun z : ℂ ↦ ‖p.eval z‖ ^ 2, by fun_prop⟩
  have hlhs_lim : Tendsto (fun j : ℕ ↦ ∫ z : ℂ, ‖p.eval z‖ ^ 2 ∂(radialMomentMeasure μ (φ j)))
      atTop (𝓝 (∫ z : ℂ, ‖p.eval z‖ ^ 2 ∂σ₀)) :=
    tendsto_integral_of_subseq_radialMomentMeasureProb hμ hm hφ_lim fpoly
  have hrhs_lim : Tendsto
      (fun j : ℕ ↦ B * ∑ k ∈ p.support, ‖p.coeff k‖ ^ 2 * (moment μ (φ j + k) / moment μ (φ j)))
      atTop (𝓝 (B * ∫ z : ℂ, ‖p.eval z‖ ^ 2 ∂haarCircle)) := by
    have hsum_lim : Tendsto
        (fun n : ℕ ↦ ∑ k ∈ p.support, ‖p.coeff k‖ ^ 2 * (moment μ (n + k) / moment μ n))
        atTop (𝓝 (∑ k ∈ p.support, ‖p.coeff k‖ ^ 2 * 1)) := by
      induction p.support using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (tendsto_const_nhds.mul (tendsto_moment_add_div_moment hμ hr hm a)).add ih
    have hsub := hsum_lim.comp hφ_mono.tendsto_atTop
    have hmul := tendsto_const_nhds (x := B).mul hsub
    simpa [mul_one, integral_poly_norm_sq_haarCircle p] using hmul
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall fun j ↦ hstep (φ j))

/-- **Theorem 3.3 (`thm:3-3`, `eq:3-1`)**: if `(normMonomial μ)` is a Bessel family in
`Lp ℂ 2 μ` with bound `B`, then `1 ≤ B * haarCircle.real (outerSpectralSet μ)` and
`0 < haarCircle.real (outerSpectralSet μ)`. -/
theorem besselBound_mul_haarCircle_outerSpectralSet_ge_one {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (hr : outerRadius μ = 1)
    (hm : ∀ n, 0 < moment μ n) {B : ℝ}
    (hB : InnerProductSpace.IsBesselFamily ℂ (normMonomial μ) B) :
    1 ≤ B * haarCircle.real (outerSpectralSet μ) ∧ 0 < haarCircle.real (outerSpectralSet μ) := by
  obtain ⟨σ, φ, hφ_mono, hφ_lim⟩ :=
    exists_subseq_tendsto_diskProbabilityMeasure (radialMomentMeasureProb hμ hm)
  let σ₀ : Measure ℂ := Measure.map Subtype.val (σ : Measure (Metric.closedBall (0 : ℂ) 1))
  have hσ₀_prob : IsProbabilityMeasure σ₀ :=
    ⟨by rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hsupp_sub : Measure.support σ₀ ⊆ outerSpectralSet μ :=
    support_subseq_limit_subset_outerSpectralSet hμ hr hm hφ_mono hφ_lim
  have hdom : σ₀ ≤ ENNReal.ofReal B • haarCircle :=
    bessel_subseq_limit_le_haarCircle hμ hr hm hB hφ_mono hφ_lim
  have hσ₀_E : σ₀ (outerSpectralSet μ) = 1 := by
    have hcompl : σ₀ (outerSpectralSet μ)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hsupp_sub) Measure.measure_compl_support
    rw [prob_compl_eq_one_sub (measurableSet_outerSpectralSet μ), tsub_eq_zero_iff_le] at hcompl
    exact le_antisymm prob_le_one hcompl
  have hle_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal B * haarCircle (outerSpectralSet μ) := by
    calc (1 : ℝ≥0∞) = σ₀ (outerSpectralSet μ) := hσ₀_E.symm
      _ ≤ (ENNReal.ofReal B • haarCircle) (outerSpectralSet μ) := hdom (outerSpectralSet μ)
      _ = ENNReal.ofReal B * haarCircle (outerSpectralSet μ) := by
          rw [smul_apply, smul_eq_mul]
  have hle_real : 1 ≤ B * haarCircle.real (outerSpectralSet μ) := by
    have htoReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top haarCircle _)) hle_enn
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB.nonneg, measureReal_def] using htoReal
  have hpos_real : 0 < haarCircle.real (outerSpectralSet μ) := by
    by_contra hnot
    push Not at hnot
    have h0 : haarCircle.real (outerSpectralSet μ) = 0 :=
      le_antisymm hnot measureReal_nonneg
    rw [h0, mul_zero] at hle_real
    linarith
  exact ⟨hle_real, hpos_real⟩

/-- **Theorem 3.4 (`thm:3-4`, `eq:3-4`)**: for any closed `F ⊆ Metric.sphere (0 : ℂ) 1` with
`0 < haarCircle.real F`, the normalized restriction `μ = (haarCircle.real F)⁻¹ • haarCircle|_F`
has `outerRadius μ = 1`, `haarCircle.real (outerSpectralSet μ) = haarCircle.real F`, and optimal
Bessel bound `(haarCircle.real F)⁻¹`. -/
theorem exists_measure_sharp_besselBound {F : Set ℂ} (hF_closed : IsClosed F)
    (hF_sph : F ⊆ Metric.sphere (0 : ℂ) 1) (hF_pos : 0 < haarCircle.real F) :
    let μ : Measure ℂ := ENNReal.ofReal ((haarCircle.real F)⁻¹) • haarCircle.restrict F
    IsFiniteMeasure μ ∧
      μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0 ∧
      (∀ n, 0 < moment μ n) ∧
      outerRadius μ = 1 ∧
      haarCircle.real (outerSpectralSet μ) = haarCircle.real F ∧
      InnerProductSpace.IsBesselFamily ℂ (normMonomial μ) (haarCircle.real F)⁻¹ ∧
      ∀ B : ℝ, InnerProductSpace.IsBesselFamily ℂ (normMonomial μ) B →
        (haarCircle.real F)⁻¹ ≤ B := by
  intro μ
  set α : ℝ := haarCircle.real F
  have hα_pos : 0 < α := hF_pos
  have hα_inv_pos : 0 < α⁻¹ := inv_pos.mpr hα_pos
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hμ_cb : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0 := by
    simp only [μ, smul_apply, smul_eq_mul,
      Measure.restrict_apply Metric.isClosed_closedBall.measurableSet.compl]
    have hemp : (Metric.closedBall (0 : ℂ) 1)ᶜ ∩ F = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
      exact fun h1 h2 ↦ h1 (Metric.sphere_subset_closedBall (hF_sph h2))
    rw [hemp, measure_empty, mul_zero]
  have hmom_one : ∀ n : ℕ, moment μ n = 1 := by
    intro n
    rw [moment_def]
    dsimp [μ]
    rw [integral_smul_measure, ENNReal.toReal_ofReal hα_inv_pos.le, smul_eq_mul]
    have hset : (∫ z in F, ‖z‖ ^ (2 * n) ∂haarCircle) = ∫ _ in F, (1 : ℝ) ∂haarCircle := by
      refine setIntegral_congr_fun hF_closed.measurableSet fun z hzF ↦ ?_
      have hnorm1 : ‖z‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hF_sph hzF
      simp [hnorm1]
    rw [hset]
    simp only [integral_const, smul_eq_mul, mul_one]
    rw [measureReal_def, Measure.restrict_apply_univ]
    change α⁻¹ * α = 1
    exact inv_mul_cancel₀ hα_pos.ne'
  have hmom_pos : ∀ n : ℕ, 0 < moment μ n := fun n ↦ by
    rw [hmom_one n]
    exact zero_lt_one
  have hrad_one : outerRadius μ = 1 := by
    refine le_antisymm (outerRadius_le_one hμ_cb) ?_
    rw [outerRadius_def]
    refine le_csInf (⟨1, ⟨zero_le_one, ?_⟩⟩ : {r : ℝ | 0 ≤ r ∧ μ {z : ℂ | r < ‖z‖} = 0}.Nonempty) ?_
    · have hset : {z : ℂ | (1 : ℝ) < ‖z‖} = (Metric.closedBall (0 : ℂ) 1)ᶜ := by
        ext z; simp [Metric.mem_closedBall, dist_zero_right]
      rwa [hset]
    · rintro r ⟨_, hr_null⟩
      by_contra hlt
      push Not at hlt
      have hF_sub : F ⊆ {z : ℂ | r < ‖z‖} := by
        intro z hzF
        have hnorm1 : ‖z‖ = 1 := by
          simpa [Metric.mem_sphere, dist_zero_right] using hF_sph hzF
        simp [hnorm1, hlt]
      have hμF_zero : μ F = 0 := measure_mono_null hF_sub hr_null
      simp only [μ, smul_apply, smul_eq_mul,
        Measure.restrict_apply hF_closed.measurableSet, Set.inter_self, mul_eq_zero,
        ENNReal.ofReal_eq_zero] at hμF_zero
      rcases hμF_zero with hinv_le | hhaar_zero
      · linarith [hα_inv_pos]
      · have : α = 0 := by simp [α, measureReal_def, hhaar_zero]
        linarith
  have hhaar_E : haarCircle.real (outerSpectralSet μ) = α := by
    have hE_sub_F : outerSpectralSet μ ⊆ F := by
      intro z hz
      have hz_supp : z ∈ Measure.support μ := hz.1
      by_contra hzF
      have hμFc : μ Fᶜ = 0 := by
        simp only [μ, smul_apply, smul_eq_mul,
          Measure.restrict_apply hF_closed.measurableSet.compl, Set.compl_inter_self,
          measure_empty, mul_zero]
      exact (measure_pos_of_mem_support hz_supp hF_closed.isOpen_compl hzF).ne' hμFc
    have hdiff_zero : haarCircle (F \ outerSpectralSet μ) = 0 := by
      have hsub_supp : F \ outerSpectralSet μ ⊆ (Measure.support μ)ᶜ := by
        intro z ⟨hzF, hzE⟩ hz_supp
        exact hzE ⟨hz_supp, hF_sph hzF⟩
      have hμ_diff : μ (F \ outerSpectralSet μ) = 0 :=
        measure_mono_null hsub_supp Measure.measure_compl_support
      have hinter : (F \ outerSpectralSet μ) ∩ F = F \ outerSpectralSet μ :=
        Set.inter_eq_left.mpr Set.sdiff_subset
      simp only [μ, smul_apply, smul_eq_mul,
        Measure.restrict_apply (hF_closed.measurableSet.diff (measurableSet_outerSpectralSet μ)),
        hinter, mul_eq_zero, ENNReal.ofReal_eq_zero] at hμ_diff
      exact hμ_diff.resolve_left (not_le.mpr hα_inv_pos)
    have hmeas_eq : haarCircle (outerSpectralSet μ) = haarCircle F := by
      have h1 := measure_inter_add_sdiff F (measurableSet_outerSpectralSet μ) (μ := haarCircle)
      rw [Set.inter_eq_right.mpr hE_sub_F, hdiff_zero, add_zero] at h1
      exact h1
    simp [measureReal_def, hmeas_eq, α]
  have hbessel : InnerProductSpace.IsBesselFamily ℂ (normMonomial μ) α⁻¹ := by
    rw [InnerProductSpace.isBesselFamily_iff]
    refine ⟨hα_inv_pos.le, fun f ↦ ?_⟩
    let g₀ : ℂ → ℂ := F.indicator fun z : ℂ ↦ (α⁻¹ : ℂ) * (f : ℂ → ℂ) z
    have hα_inv_ne : ENNReal.ofReal α⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr hα_inv_pos).ne'
    have hf_ae_restr : AEStronglyMeasurable (f : ℂ → ℂ) (haarCircle.restrict F) :=
      (Lp.stronglyMeasurable f).aestronglyMeasurable
    have hg₀_ae : AEStronglyMeasurable g₀ haarCircle :=
      (aestronglyMeasurable_indicator_iff hF_closed.measurableSet).mpr
        (aestronglyMeasurable_const.mul hf_ae_restr)
    have hf_sq_int_μ : Integrable (fun z : ℂ ↦ ‖(f : ℂ → ℂ) z‖ ^ 2) μ := by
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      have hi := (Lp.memLp f).integrable_norm_rpow (by norm_num) (by norm_num)
      rw [h2] at hi
      simpa [Real.rpow_two] using hi
    have hf_sq_int_F : IntegrableOn (fun z : ℂ ↦ ‖(f : ℂ → ℂ) z‖ ^ 2) F haarCircle :=
      (integrable_smul_measure hα_inv_ne ENNReal.ofReal_ne_top).mp hf_sq_int_μ
    have hg₀_sq_eq : (fun z : ℂ ↦ ‖g₀ z‖ ^ 2) =
        F.indicator (fun z : ℂ ↦ α⁻¹ ^ 2 * ‖(f : ℂ → ℂ) z‖ ^ 2) := by
      ext z
      by_cases hzF : z ∈ F
      · simp [g₀, hzF, Complex.norm_real, mul_pow]
      · simp [g₀, hzF]
    have hg₀_sq_int : Integrable (fun z : ℂ ↦ ‖g₀ z‖ ^ 2) haarCircle := by
      rw [hg₀_sq_eq]
      exact IntegrableOn.integrable_indicator (hf_sq_int_F.const_mul (α⁻¹ ^ 2))
        hF_closed.measurableSet
    have hg₀_mem : MemLp g₀ 2 haarCircle :=
      (memLp_two_iff_integrable_sq_norm hg₀_ae).mpr hg₀_sq_int
    let g : Lp ℂ 2 haarCircle := hg₀_mem.toLp g₀
    have hg_norm_sq : ‖g‖ ^ 2 = α⁻¹ * ‖f‖ ^ 2 := by
      have hng := lp_norm_sq_eq_integral haarCircle g
      have hnf := lp_norm_sq_eq_integral μ f
      have hae_g : (fun z : ℂ ↦ ‖(g : ℂ → ℂ) z‖ ^ 2) =ᵐ[haarCircle]
          F.indicator (fun z : ℂ ↦ α⁻¹ ^ 2 * ‖(f : ℂ → ℂ) z‖ ^ 2) := by
        filter_upwards [MemLp.coeFn_toLp hg₀_mem] with z hz
        rw [hz]
        exact congrFun hg₀_sq_eq z
      rw [hng, integral_congr_ae hae_g, integral_indicator hF_closed.measurableSet,
        integral_const_mul, hnf]
      dsimp [μ]
      rw [integral_smul_measure, ENNReal.toReal_ofReal hα_inv_pos.le, smul_eq_mul]
      ring
    have hinner_eq : ∀ n : ℕ,
        ⟪normMonomial μ n, f⟫_ℂ = ∫ z : ℂ, (starRingEnd ℂ z) ^ n * (g : ℂ → ℂ) z ∂haarCircle := by
      intro n
      rw [inner_normMonomial_apply hμ_cb n f]
      have hsqrt1 : (Real.sqrt (moment μ n) : ℂ) = 1 := by
        simp [hmom_one n]
      simp_rw [hsqrt1, div_one]
      dsimp [μ]
      rw [integral_smul_measure, ENNReal.toReal_ofReal hα_inv_pos.le, Complex.real_smul,
        ← integral_const_mul, ← integral_indicator hF_closed.measurableSet]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hg₀_mem] with z hz
      rw [hz]
      by_cases hzF : z ∈ F
      · simp only [g₀, Set.indicator_of_mem hzF, Complex.ofReal_inv]
        ring
      · simp [g₀, hzF]
    obtain ⟨hsum_haar, htsum_haar⟩ := tsum_inner_monomial_haarCircle_le g
    simp_rw [← hinner_eq] at hsum_haar htsum_haar
    refine ⟨hsum_haar, ?_⟩
    rw [hg_norm_sq] at htsum_haar
    exact htsum_haar
  refine ⟨hμ_fin, hμ_cb, hmom_pos, hrad_one, hhaar_E, hbessel, fun B hB ↦ ?_⟩
  have hge := (besselBound_mul_haarCircle_outerSpectralSet_ge_one hμ_cb hrad_one hmom_pos hB).1
  rw [hhaar_E] at hge
  exact (inv_le_iff_one_le_mul₀' hα_pos).mpr (by linarith)

/-- Normalized restriction `ENNReal.ofReal ((haarCircle.real E)⁻¹) • haarCircle.restrict E`
to `E = outerSpectralSet μ` is a probability measure whenever `0 < haarCircle.real E`. -/
theorem isProbabilityMeasure_restrict_outerSpectralSet {μ : Measure ℂ}
    (hE_pos : 0 < haarCircle.real (outerSpectralSet μ)) :
    IsProbabilityMeasure
      (ENNReal.ofReal ((haarCircle.real (outerSpectralSet μ))⁻¹) •
        haarCircle.restrict (outerSpectralSet μ)) := by
  refine ⟨?_⟩
  simp only [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  have hne : haarCircle (outerSpectralSet μ) ≠ ⊤ := measure_ne_top haarCircle _
  rw [← ENNReal.ofReal_toReal hne]
  change ENNReal.ofReal ((haarCircle.real (outerSpectralSet μ))⁻¹) *
    ENNReal.ofReal (haarCircle.real (outerSpectralSet μ)) = 1
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hE_pos.le), inv_mul_cancel₀ hE_pos.ne',
    ENNReal.ofReal_one]

/-- Normalized restriction `ENNReal.ofReal ((haarCircle.real E)⁻¹) • haarCircle.restrict E`
to `E = outerSpectralSet μ` vanishes outside `Metric.closedBall (0 : ℂ) 1`. -/
theorem restrict_outerSpectralSet_closedBall_compl (μ : Measure ℂ) :
    (ENNReal.ofReal ((haarCircle.real (outerSpectralSet μ))⁻¹) •
      haarCircle.restrict (outerSpectralSet μ)) (Metric.closedBall (0 : ℂ) 1)ᶜ = 0 := by
  simp only [smul_apply, smul_eq_mul,
    Measure.restrict_apply Metric.isClosed_closedBall.measurableSet.compl]
  have hemp : (Metric.closedBall (0 : ℂ) 1)ᶜ ∩ outerSpectralSet μ = ∅ := by
    ext z
    simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
    exact fun h1 h2 ↦ h1 (outerSpectralSet_subset_closedBall μ h2)
  rw [hemp, measure_empty, mul_zero]

/-- **Theorem 3.5 (`thm:3-5`, `eq:3-9`)**: when equality
`B * haarCircle.real (outerSpectralSet μ) = 1` holds in Theorem 3.3, the entire sequence
`radialMomentMeasureProb hμ hm` converges weakly to normalized Haar measure restricted to
`outerSpectralSet μ`. -/
theorem tendsto_radialMomentMeasure_of_besselBound_mul_eq_one {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (hr : outerRadius μ = 1)
    (hm : ∀ n, 0 < moment μ n) {B : ℝ}
    (hB : InnerProductSpace.IsBesselFamily ℂ (normMonomial μ) B)
    (hB_eq : B * haarCircle.real (outerSpectralSet μ) = 1) :
    have hE_pos : 0 < haarCircle.real (outerSpectralSet μ) :=
      (besselBound_mul_haarCircle_outerSpectralSet_ge_one hμ hr hm hB).2
    have := isProbabilityMeasure_restrict_outerSpectralSet hE_pos
    Tendsto (radialMomentMeasureProb hμ hm) atTop
      (𝓝 (diskProbabilityMeasure
        (ENNReal.ofReal ((haarCircle.real (outerSpectralSet μ))⁻¹) •
          haarCircle.restrict (outerSpectralSet μ))
        (restrict_outerSpectralSet_closedBall_compl μ))) := by
  intro hE_pos _
  let E : Set ℂ := outerSpectralSet μ
  let α : ℝ := haarCircle.real E
  have hα_pos : 0 < α := hE_pos
  have hB_inv : B = α⁻¹ := eq_inv_of_mul_eq_one_left hB_eq
  let ν : Measure ℂ := ENNReal.ofReal α⁻¹ • haarCircle.restrict E
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_restrict_outerSpectralSet hE_pos
  let ν_prob : ProbabilityMeasure (Metric.closedBall (0 : ℂ) 1) :=
    diskProbabilityMeasure ν (restrict_outerSpectralSet_closedBall_compl μ)
  refine tendsto_of_all_subseq_tendsto_diskProbabilityMeasure fun φ σ hφ_mono hφ_lim ↦ ?_
  let σ₀ : Measure ℂ := Measure.map Subtype.val (σ : Measure (Metric.closedBall (0 : ℂ) 1))
  have hσ₀_prob : IsProbabilityMeasure σ₀ :=
    ⟨by rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hsupp_sub : Measure.support σ₀ ⊆ E :=
    support_subseq_limit_subset_outerSpectralSet hμ hr hm hφ_mono hφ_lim
  have hσ₀_Ec : σ₀ Eᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hsupp_sub) Measure.measure_compl_support
  have hdom : σ₀ ≤ ENNReal.ofReal B • haarCircle :=
    bessel_subseq_limit_le_haarCircle hμ hr hm hB hφ_mono hφ_lim
  have hσ₀_le_ν : σ₀ ≤ ν := by
    rw [Measure.le_iff]
    intro s hs
    have hs_eq : σ₀ s = σ₀ (s ∩ E) := by
      have h1 := measure_inter_add_sdiff s (measurableSet_outerSpectralSet μ) (μ := σ₀)
      have hdiff0 : σ₀ (s \ E) = 0 := measure_mono_null (fun _ hz ↦ hz.2) hσ₀_Ec
      rw [hdiff0, add_zero] at h1
      exact h1.symm
    calc σ₀ s = σ₀ (s ∩ E) := hs_eq
      _ ≤ (ENNReal.ofReal B • haarCircle) (s ∩ E) := hdom (s ∩ E)
      _ = ENNReal.ofReal α⁻¹ * haarCircle (s ∩ E) := by
          rw [smul_apply, smul_eq_mul, hB_inv]
      _ = ν s := by
          dsimp [ν, E]
          rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs]
  have hσ₀_eq_ν : σ₀ = ν := by
    ext s hs
    have hle1 : σ₀ s ≤ ν s := hσ₀_le_ν s
    have hle2 : σ₀ sᶜ ≤ ν sᶜ := hσ₀_le_ν sᶜ
    rw [prob_compl_eq_one_sub hs, prob_compl_eq_one_sub hs] at hle2
    have hge1 : ν s ≤ σ₀ s :=
      (ENNReal.sub_le_sub_iff_left prob_le_one ENNReal.one_ne_top).mp hle2
    exact le_antisymm hle1 hge1
  apply Subtype.ext
  ext s hs
  have hemb : MeasurableEmbedding (Subtype.val : Metric.closedBall (0 : ℂ) 1 → ℂ) :=
    MeasurableEmbedding.subtype_coe Metric.isClosed_closedBall.measurableSet
  have hmap_eq : Measure.map Subtype.val (σ : Measure (Metric.closedBall (0 : ℂ) 1)) =
      Measure.map Subtype.val (ν_prob : Measure (Metric.closedBall (0 : ℂ) 1)) := by
    rw [map_subtypeVal_diskProbabilityMeasure ν (restrict_outerSpectralSet_closedBall_compl μ)]
    exact hσ₀_eq_ν
  have h1 := congrArg (fun m : Measure ℂ ↦ m (Subtype.val '' s)) hmap_eq
  rw [Measure.map_apply hemb.measurable (hemb.measurableSet_image.mpr hs),
    Measure.map_apply hemb.measurable (hemb.measurableSet_image.mpr hs),
    Set.preimage_image_eq _ Subtype.val_injective] at h1
  exact h1

end MainTheorems

/-! ### Operator consequences (Corollaries 3.6 and 3.7) -/

section OperatorConsequences

private lemma measure_outerRadius_lt_eq_zero_of_closedBall_compl {μ : Measure ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hμ : μ (Metric.closedBall (0 : ℂ) R)ᶜ = 0) :
    μ {z : ℂ | outerRadius μ < ‖z‖} = 0 := by
  have hne : {r : ℝ | 0 ≤ r ∧ μ {z : ℂ | r < ‖z‖} = 0}.Nonempty := by
    refine ⟨R, hR, ?_⟩
    have hset : {z : ℂ | R < ‖z‖} = (Metric.closedBall (0 : ℂ) R)ᶜ := by
      ext z; simp [Metric.mem_closedBall, dist_zero_right]
    rwa [hset]
  have hunion : {z : ℂ | outerRadius μ < ‖z‖} =
      ⋃ n : ℕ, {z : ℂ | outerRadius μ + 1 / ((n : ℝ) + 1) < ‖z‖} := by
    ext z; simp only [Set.mem_ofPred_eq, mem_iUnion]
    refine ⟨fun hz ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
      exact ⟨n, by linarith⟩
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [hunion, measure_iUnion_null_iff]
  intro n
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hlt : outerRadius μ < outerRadius μ + 1 / ((n : ℝ) + 1) := by linarith
  rw [outerRadius_def] at hlt
  obtain ⟨r, hr, hrl⟩ := exists_lt_of_csInf_lt hne hlt
  exact measure_mono_null
    (fun z hz ↦ by rw [Set.mem_ofPred_eq, outerRadius_def] at hz; exact lt_trans hrl hz) hr.2

private lemma outerRadius_scaleMeasure_eq_one_of_closedBall_compl {μ : Measure ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hμ : μ (Metric.closedBall (0 : ℂ) R)ᶜ = 0) (hr : 0 < outerRadius μ) :
    outerRadius (scaleMeasure μ (outerRadius μ)) = 1 := by
  have hcb : scaleMeasure μ (outerRadius μ) (Metric.closedBall (0 : ℂ) 1)ᶜ = 0 :=
    scaleMeasure_closedBall_compl_eq_zero hr
      (measure_outerRadius_lt_eq_zero_of_closedBall_compl hR hμ)
  refine le_antisymm (outerRadius_le_one hcb) ?_
  rw [outerRadius_def]
  refine le_csInf (⟨1, ⟨zero_le_one, ?_⟩⟩ :
    {r : ℝ | 0 ≤ r ∧ scaleMeasure μ (outerRadius μ) {z : ℂ | r < ‖z‖} = 0}.Nonempty) ?_
  · have hset : {z : ℂ | (1 : ℝ) < ‖z‖} = (Metric.closedBall (0 : ℂ) 1)ᶜ := by
      ext z; simp [Metric.mem_closedBall, dist_zero_right]
    rwa [hset]
  · rintro s ⟨hs0, hsnull⟩
    by_contra hlt
    push Not at hlt
    have hmeas : MeasurableSet {z : ℂ | s < ‖z‖} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet
    rw [scaleMeasure_def, Measure.map_apply (by fun_prop) hmeas] at hsnull
    have hpre : (fun z : ℂ ↦ ((outerRadius μ)⁻¹ : ℂ) * z) ⁻¹' {z : ℂ | s < ‖z‖} =
        {z : ℂ | outerRadius μ * s < ‖z‖} := by
      ext z
      simp only [mem_preimage, Set.mem_ofPred_eq, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      rw [inv_mul_eq_div, lt_div_iff₀ hr, mul_comm]
    rw [hpre] at hsnull
    have hpos := measure_lt_outerRadius_pos (mul_nonneg hr.le hs0) (mul_lt_of_lt_one_right hr hlt)
    exact hpos.ne' hsnull

private lemma outerRadius_scalarSpectralMeasure_pos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) [IsStarNormal T] (g : H)
    (hg : ∀ n : ℕ, (T ^ n) g ≠ 0) :
    0 < outerRadius (scalarSpectralMeasure T g) := by
  let μ := scalarSpectralMeasure T g
  by_contra hnot
  have hrad0 : outerRadius μ = 0 := le_antisymm (not_lt.mp hnot) (outerRadius_nonneg μ)
  have hnull : μ {z : ℂ | (0 : ℝ) < ‖z‖} = 0 := by
    have h := measure_outerRadius_lt_eq_zero_of_closedBall_compl (norm_nonneg T)
      (scalarSpectralMeasure_closedBall_compl T g)
    rwa [hrad0] at h
  have hae : ∀ᵐ z ∂μ, z = 0 := by
    rw [ae_iff]
    have heq : {z : ℂ | z ≠ 0} = {z : ℂ | (0 : ℝ) < ‖z‖} := by
      ext z; simp [norm_pos_iff]
    rwa [heq]
  have hmom1 : moment μ 1 = 0 := by
    rw [moment_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with z hz
    simp [hz]
  have hnorm1 := norm_pow_apply_eq_sqrt_moment T g 1
  rw [hmom1, Real.sqrt_zero, norm_eq_zero] at hnorm1
  exact hg 1 hnorm1

/-- **Corollary 3.6 (`cor:3-6`, `eq:3-11`)**: for a bounded normal operator `T` on a complex
Hilbert space `H` and vector `g` with `(T ^ n) g ≠ 0` for all `n`, the scalar spectral measure
has positive outer radius `r`, and if the normalized orbit `(‖(T ^ n) g‖⁻¹ • (T ^ n) g)` is a
Bessel family with bound `B`, then `1 ≤ B * haarCircle.real (outerSpectralSet μ_scaled)` for
`μ_scaled = scaleMeasure (scalarSpectralMeasure T g) r`. -/
theorem besselBound_mul_haarCircle_outerSpectralSet_operator_ge_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) [IsStarNormal T] (g : H) (hg : ∀ n : ℕ, (T ^ n) g ≠ 0) {B : ℝ}
    (hB : InnerProductSpace.IsBesselFamily ℂ
      (fun n : ℕ ↦ (‖(T ^ n) g‖⁻¹ : ℂ) • (T ^ n) g) B) :
    0 < outerRadius (scalarSpectralMeasure T g) ∧
      1 ≤ B * haarCircle.real
        (outerSpectralSet (scaleMeasure (scalarSpectralMeasure T g)
          (outerRadius (scalarSpectralMeasure T g)))) := by
  let μ := scalarSpectralMeasure T g
  have hr : 0 < outerRadius μ := outerRadius_scalarSpectralMeasure_pos T g hg
  let r : ℝ := outerRadius μ
  let μ_scaled : Measure ℂ := scaleMeasure μ r
  have hμ_lt : μ {z : ℂ | r < ‖z‖} = 0 :=
    measure_outerRadius_lt_eq_zero_of_closedBall_compl (norm_nonneg T)
      (scalarSpectralMeasure_closedBall_compl T g)
  have hμ_scaled_cb : μ_scaled (Metric.closedBall (0 : ℂ) 1)ᶜ = 0 :=
    scaleMeasure_closedBall_compl_eq_zero hr hμ_lt
  have hrad_scaled : outerRadius μ_scaled = 1 :=
    outerRadius_scaleMeasure_eq_one_of_closedBall_compl (norm_nonneg T)
      (scalarSpectralMeasure_closedBall_compl T g) hr
  have hmom_μ : ∀ n : ℕ, 0 < moment μ n := by
    intro n
    have hnorm := norm_pow_apply_eq_sqrt_moment T g n
    have hpos : 0 < ‖(T ^ n) g‖ := norm_pos_iff.mpr (hg n)
    rw [hnorm, Real.sqrt_pos] at hpos
    exact hpos
  have hmom_scaled : ∀ n : ℕ, 0 < moment μ_scaled n := fun n ↦
    moment_scaleMeasure_pos hr (hmom_μ n)
  let v_cyc : ℕ → cyclicSubspace T g := fun n ↦
    ⟨(‖(T ^ n) g‖⁻¹ : ℂ) • (T ^ n) g,
      Submodule.smul_mem _ _ (mem_cyclicSubspace_pow T g n)⟩
  have hv_cyc_bessel : InnerProductSpace.IsBesselFamily ℂ v_cyc B := by
    rw [InnerProductSpace.isBesselFamily_iff] at hB ⊢
    refine ⟨hB.1, fun y ↦ ?_⟩
    simpa [v_cyc, Submodule.coe_inner, Submodule.norm_coe] using hB.2 (y : H)
  let e : cyclicSubspace T g ≃ₗᵢ[ℂ] Lp ℂ 2 μ_scaled :=
    (cyclicSpectralEquiv T g).trans (scaleLpEquiv μ hr)
  have he_map : ∀ n : ℕ, e (v_cyc n) = normMonomial μ_scaled n := by
    intro n
    have hcyc : cyclicSpectralEquiv T g (v_cyc n) =
        (‖(T ^ n) g‖⁻¹ : ℂ) •
          ((multZ μ (norm_nonneg T) (scalarSpectralMeasure_closedBall_compl T g) ^ n)
            (oneLp μ)) := by
      have hv_eq : v_cyc n =
          (‖(T ^ n) g‖⁻¹ : ℂ) • ⟨(T ^ n) g, mem_cyclicSubspace_pow T g n⟩ := by
        ext1
        rfl
      rw [hv_eq, map_smul, cyclicSpectralEquiv_pow T g n]
    have he_n : e (v_cyc n) =
        (‖(T ^ n) g‖⁻¹ : ℂ) •
          scaleLpEquiv μ hr
            ((multZ μ (norm_nonneg T) (scalarSpectralMeasure_closedBall_compl T g) ^ n)
              (oneLp μ)) := by
      dsimp [e]
      rw [hcyc, map_smul]
    rw [he_n, Lp.ext_iff]
    have hsqrt_scaled : Real.sqrt (moment μ_scaled n) =
        Real.sqrt (moment μ n) / r ^ n := by
      rw [moment_scaleMeasure μ hr n, Real.sqrt_mul (zpow_nonneg hr.le _), zpow_neg,
        mul_comm (2 : ℤ) (n : ℤ), zpow_mul, zpow_natCast, zpow_ofNat, Real.sqrt_inv,
        Real.sqrt_sq (pow_nonneg hr.le n), inv_mul_eq_div]
    have h1 := Lp.coeFn_smul ((‖(T ^ n) g‖⁻¹ : ℂ))
      (scaleLpEquiv μ hr
        ((multZ μ (norm_nonneg T) (scalarSpectralMeasure_closedBall_compl T g) ^ n) (oneLp μ)))
    have h2 := scaleLpEquiv_apply_ae hr
      ((multZ μ (norm_nonneg T) (scalarSpectralMeasure_closedBall_compl T g) ^ n) (oneLp μ))
    have h3 : (fun w : ℂ ↦
        ((multZ μ (norm_nonneg T) (scalarSpectralMeasure_closedBall_compl T g) ^ n)
          (oneLp μ) : ℂ → ℂ) ((r : ℂ) * w)) =ᵐ[μ_scaled]
        fun w : ℂ ↦ ((r : ℂ) * w) ^ n := by
      have hmp : MeasurePreserving (fun w : ℂ ↦ (r : ℂ) * w) μ_scaled μ :=
        ⟨by fun_prop, by
          dsimp [μ_scaled]
          rw [scaleMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
          have hcomp : ((fun w : ℂ ↦ (r : ℂ) * w) ∘ fun z : ℂ ↦ (r⁻¹ : ℂ) * z) = id := by
            ext z
            simp only [Function.comp_apply, id_eq, ← mul_assoc]
            rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul]
          rw [hcomp, Measure.map_id]⟩
      exact hmp.quasiMeasurePreserving.ae
        (multZ_pow_one_ae_eq μ (norm_nonneg T) (scalarSpectralMeasure_closedBall_compl T g) n)
    have h4 := normMonomial_ae_eq hμ_scaled_cb n
    filter_upwards [h1, h2, h3, h4] with w hw1 hw2 hw3 hw4
    dsimp [μ]
    rw [hw1, Pi.smul_apply, smul_eq_mul, hw2, hw3, hw4, norm_pow_apply_eq_sqrt_moment T g n,
      hsqrt_scaled, mul_pow, Complex.ofReal_div, Complex.ofReal_pow, div_div_eq_mul_div,
      mul_comm (w ^ n), inv_mul_eq_div]
  have hmon_bessel : InnerProductSpace.IsBesselFamily ℂ (normMonomial μ_scaled) B := by
    have heq : (fun n : ℕ ↦ e (v_cyc n)) = normMonomial μ_scaled := funext he_map
    rw [← heq]
    exact (InnerProductSpace.isBesselFamily_map_linearIsometryEquiv_iff e).mpr hv_cyc_bessel
  refine ⟨hr, ?_⟩
  exact (besselBound_mul_haarCircle_outerSpectralSet_ge_one hμ_scaled_cb hrad_scaled hmom_scaled
    hmon_bessel).1

private lemma haarCircle_singleton_eq_zero (c : ℂ) : haarCircle {c} = 0 := by
  by_cases hc : c ∈ Metric.sphere (0 : ℂ) 1
  · have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 / ((n : ℝ) + 1)) / Real.pi))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) / Real.pi) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const Real.pi
      simpa using ENNReal.tendsto_ofReal h0
    refine nonpos_iff_eq_zero.mp
      (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n ↦ ?_)
    have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) :=
      div_nonneg zero_le_one (Nat.cast_add_one_pos n).le
    have hsub :
        ({c} : Set ℂ) ⊆ {w ∈ Metric.sphere (0 : ℂ) 1 | arcDist c w ≤ 1 / ((n : ℝ) + 1)} := by
      intro w hw
      rw [mem_singleton_iff] at hw
      subst hw
      exact ⟨hc, by simp [arcDist_self, (Nat.cast_add_one_pos n).le]⟩
    exact (measure_mono hsub).trans (haarCircle_arcBall_le hc hpos)
  · exact measure_mono_null (Set.singleton_subset_iff.mpr hc) haarCircle_sphere_compl

/-- **Corollary 3.7 (`cor:3-7`)**: if `T` is a bounded self-adjoint operator on a complex Hilbert
space `H` and `(T ^ n) g ≠ 0` for all `n`, then the normalized orbit
`(‖(T ^ n) g‖⁻¹ • (T ^ n) g)` cannot be a Bessel sequence for any bound `B`. -/
theorem not_isBesselFamily_normalizedOrbit_of_isSelfAdjoint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) [IsStarNormal T] (hsa : IsSelfAdjoint T)
    (g : H) (hg : ∀ n : ℕ, (T ^ n) g ≠ 0) (B : ℝ) :
    ¬ InnerProductSpace.IsBesselFamily ℂ
      (fun n : ℕ ↦ (‖(T ^ n) g‖⁻¹ : ℂ) • (T ^ n) g) B := by
  intro hB
  obtain ⟨hr, hge⟩ := besselBound_mul_haarCircle_outerSpectralSet_operator_ge_one T g hg hB
  let μ := scalarSpectralMeasure T g
  let r : ℝ := outerRadius μ
  let μ_scaled : Measure ℂ := scaleMeasure μ r
  have hscaled_im : μ_scaled {w : ℂ | w.im ≠ 0} = 0 := by
    dsimp [μ_scaled]
    rw [scaleMeasure_def, Measure.map_apply (by fun_prop)
      (isOpen_ne_fun Complex.continuous_im continuous_const).measurableSet]
    have hpre : (fun z : ℂ ↦ (r⁻¹ : ℂ) * z) ⁻¹' {w : ℂ | w.im ≠ 0} = {z : ℂ | z.im ≠ 0} := by
      ext z
      simp only [mem_preimage, Set.mem_ofPred_eq, ← Complex.ofReal_inv, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ne_eq, mul_eq_zero, inv_eq_zero]
      exact ⟨fun h hzim ↦ h (Or.inr hzim), fun hzim h ↦ hzim (h.resolve_left hr.ne')⟩
    rw [hpre]
    exact scalarSpectralMeasure_im_ne_zero T hsa g
  have hE_sub : outerSpectralSet μ_scaled ⊆ ({-1, 1} : Set ℂ) := by
    intro w hw
    have hw_supp : w ∈ Measure.support μ_scaled := hw.1
    have hw_sph : w ∈ Metric.sphere (0 : ℂ) 1 := hw.2
    have hw_im : w.im = 0 := by
      by_contra hne
      exact (measure_pos_of_mem_support hw_supp
        (isOpen_ne_fun Complex.continuous_im continuous_const) hne).ne' hscaled_im
    rw [Metric.mem_sphere, dist_zero_right] at hw_sph
    have hw_eq_re : w = (w.re : ℂ) := Complex.ext rfl (by simp [hw_im])
    rw [hw_eq_re, Complex.norm_real, Real.norm_eq_abs, abs_eq zero_le_one] at hw_sph
    rcases hw_sph with h1 | hm1
    · rw [hw_eq_re, h1]; simp
    · rw [hw_eq_re, hm1]; simp
  have hhaar_zero : haarCircle.real (outerSpectralSet μ_scaled) = 0 := by
    have hle : haarCircle (outerSpectralSet μ_scaled) ≤ haarCircle ({-1, 1} : Set ℂ) :=
      measure_mono hE_sub
    have hpair : haarCircle ({-1, 1} : Set ℂ) ≤ 0 := by
      have hunion : ({-1, 1} : Set ℂ) = ({-1} : Set ℂ) ∪ {1} := by ext z; simp [or_comm]
      rw [hunion]
      calc haarCircle (({-1} : Set ℂ) ∪ {1})
          ≤ haarCircle {-1} + haarCircle {1} := measure_union_le _ _
        _ = 0 := by simp [haarCircle_singleton_eq_zero]
    have h0 : haarCircle (outerSpectralSet μ_scaled) = 0 := nonpos_iff_eq_zero.mp (hle.trans hpair)
    simp [measureReal_def, h0]
  rw [hhaar_zero, mul_zero] at hge
  linarith

end OperatorConsequences

end Papers.arxiv_2609_23804

end
