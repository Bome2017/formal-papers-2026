module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqin Tang, Qing-Long Zhou, "Weak
   Inhomogeneous Poissonian Pair Correlation and Equidistribution", arXiv:2607.10773,
   https://arxiv.org/abs/2607.10773. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10773.Defs
public import Papers.arxiv_2607_10773.Autocorrelation
public import Mathlib.Probability.Independence.InfinitePi

import Papers.arxiv_2607_10773.IIDPairCorr
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Non-Equidistributed Sequences with Weak Inhomogeneous PPC (Theorem 1.2)

This module formalizes the second half of Section 3 and Theorem 1.2 (`\label{thm2}`) of Tang and
Zhou (`arXiv:2607.10773`), proved under standard Lean axioms:

- **Two-interval density construction (`twoBoxDensity`)**: defines the piecewise-constant density
  $g(x) = w_1 \mathbf{1}_{[0, \alpha)}(x) + w_2 \mathbf{1}_{[\gamma, \gamma + \alpha)}(x)$ on
  $[0, 1]$, proves $g \in L^2([0, 1])$, verifies that $G(u) = \int_0^u g(t)\,dt$ is an
  absolutely continuous distribution function on $[0, 1]$, and shows that i.i.d. draws from
  `unitDensityMeasure g` are almost surely not equidistributed modulo one because they miss the
  gap $[\alpha, (\alpha + \gamma)/2]$.
- **Case 1 ($0 < \gamma < 1/2$)**: sets $\alpha = \min(\gamma, 1 - 2\gamma) / 2 < 1/4$ and lets
  $t_1, t_2 > 0$ be the roots of $\alpha t^2 - t + 1 = 0$, giving $\int_0^1 g = 1$ and
  $\int_0^1 g(x) g(\{x + \gamma\})\,dx = \alpha t_1 t_2 = 1$.
- **Case 2 ($\gamma = 1/2$)**: sets $\alpha = 1/8 < 1/4$ and lets $t_3, t_4 > 0$ be the roots of
  $2\alpha t^2 - 2t + 1 = 0$, giving $\int_0^1 g = 1$ and
  $\int_0^1 g(x) g(\{x + 1/2\})\,dx = 2\alpha t_3 t_4 = 1$.
- **Theorem 1.2 (`exists_hasWeakInhomPPC_and_not_isEquidistributedModOne`)**: combines Lemma 3.1
  (`ae_tendsto_weakPairCorrFn_of_iIndep_dist`) with the non-equidistribution lemma to obtain a
  sequence satisfying weak $\gamma$-PPC with parameter $\delta$ that is not equidistributed.

## Main declarations

- `Papers.«arxiv-2607.10773».twoBoxDensity`
- `Papers.«arxiv-2607.10773».twoBoxDistFun`
- `Papers.«arxiv-2607.10773».twoBoxProb`
- `Papers.«arxiv-2607.10773».twoBoxDensity_memLp`
- `Papers.«arxiv-2607.10773».twoBoxDensity_isAbsContDistFunWithDensity`
- `Papers.«arxiv-2607.10773».case1Alpha`, `Papers.«arxiv-2607.10773».case1T1`,
  `Papers.«arxiv-2607.10773».case1T2`, `Papers.«arxiv-2607.10773».case1Density`
- `Papers.«arxiv-2607.10773».case2Alpha`, `Papers.«arxiv-2607.10773».case2T3`,
  `Papers.«arxiv-2607.10773».case2T4`, `Papers.«arxiv-2607.10773».case2Density`
- `Papers.«arxiv-2607.10773».exists_hasWeakInhomPPC_and_not_isEquidistributedModOne`

## Source correspondence

- Section 3 (Cases 1 and 2, `\label{thm2}`): `case1Alpha`, `case1T1`, `case1T2`, `case1Density`,
  `case2Alpha`, `case2T3`, `case2T4`, `case2Density`,
  `exists_hasWeakInhomPPC_and_not_isEquidistributedModOne`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2607_10773

/-! ### Two-Interval Density, Distribution Function, and Non-Equidistribution -/

/-- Piecewise-constant density $g(x) = w_1 \mathbf{1}_{[0, \alpha)}(x) +
w_2 \mathbf{1}_{[\gamma, \gamma + \alpha)}(x)$ supported on $[0, 1]$. -/
noncomputable def twoBoxDensity (α γ w₁ w₂ x : ℝ) : ℝ :=
  if x ∈ Set.Ico (0 : ℝ) α then w₁ else if x ∈ Set.Ico γ (γ + α) then w₂ else 0

/-- Definitional unfolding of `twoBoxDensity`. -/
theorem twoBoxDensity_def (α γ w₁ w₂ x : ℝ) :
    twoBoxDensity α γ w₁ w₂ x =
      if x ∈ Set.Ico (0 : ℝ) α then w₁ else if x ∈ Set.Ico γ (γ + α) then w₂ else 0 := by
  rfl

/-- `twoBoxDensity` vanishes on the gap $[\alpha, \gamma)$. -/
theorem twoBoxDensity_eq_zero_of_mem_Ico (α γ w₁ w₂ : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ico α γ) :
    twoBoxDensity α γ w₁ w₂ x = 0 := by
  rw [twoBoxDensity_def]
  have h1 : x ∉ Set.Ico (0 : ℝ) α := fun h ↦ hx.1.not_gt h.2
  have h2 : x ∉ Set.Ico γ (γ + α) := fun h ↦ hx.2.not_ge h.1
  simp [h1, h2]

/-- Distribution function $G(u) = \int_0^u g(t)\,dt$ associated to `twoBoxDensity`. -/
noncomputable def twoBoxDistFun (α γ w₁ w₂ u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, twoBoxDensity α γ w₁ w₂ t

/-- Definitional unfolding of `twoBoxDistFun`. -/
theorem twoBoxDistFun_def (α γ w₁ w₂ u : ℝ) :
    twoBoxDistFun α γ w₁ w₂ u = ∫ t in (0 : ℝ)..u, twoBoxDensity α γ w₁ w₂ t := by
  rfl

/-- Product probability space `P = (unitDensityMeasure (twoBoxDensity α γ w₁ w₂))^ℕ` on
`ℕ → ℝ`. -/
noncomputable def twoBoxProb (α γ w₁ w₂ : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ unitDensityMeasure (twoBoxDensity α γ w₁ w₂)

/-- Definitional unfolding of `twoBoxProb`. -/
theorem twoBoxProb_def (α γ w₁ w₂ : ℝ) :
    twoBoxProb α γ w₁ w₂ =
      Measure.infinitePi fun _ : ℕ ↦ unitDensityMeasure (twoBoxDensity α γ w₁ w₂) := by
  rfl

private lemma measurable_twoBoxDensity (α γ w₁ w₂ : ℝ) :
    Measurable (twoBoxDensity α γ w₁ w₂) := by
  have heq : twoBoxDensity α γ w₁ w₂ =
      fun x ↦ (Set.Ico (0 : ℝ) α).indicator (fun _ ↦ w₁) x +
        ((Set.Ico γ (γ + α)) \ Set.Ico (0 : ℝ) α).indicator (fun _ ↦ w₂) x := by
    ext x
    by_cases h1 : x ∈ Set.Ico (0 : ℝ) α <;> by_cases h2 : x ∈ Set.Ico γ (γ + α) <;>
      simp [twoBoxDensity_def, h1, h2]
  rw [heq]
  exact (measurable_const.indicator measurableSet_Ico).add
    (measurable_const.indicator (measurableSet_Ico.diff measurableSet_Ico))

/-- `twoBoxDensity` belongs to $L^2([0, 1])$. -/
theorem twoBoxDensity_memLp (α γ w₁ w₂ : ℝ) :
    MemLp (twoBoxDensity α γ w₁ w₂) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  refine MemLp.of_bound (measurable_twoBoxDensity α γ w₁ w₂).aestronglyMeasurable
    (max |w₁| |w₂|) (ae_of_all _ fun x ↦ ?_)
  rw [twoBoxDensity_def]
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _
  · simpa only [norm_zero] using le_max_of_le_left (abs_nonneg w₁)

private lemma intervalIntegrable_ite_Ico (a b c d e : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ if x ∈ Set.Ico a b then c else 0) volume d e := by
  refine (intervalIntegrable_const (c := |c|)).mono_fun' ?_ (ae_of_all _ fun x ↦ ?_)
  · have hind : (fun x : ℝ ↦ if x ∈ Set.Ico a b then c else 0) =
        (Set.Ico a b).indicator fun _ ↦ c := by
      ext x; simp [Set.indicator_apply]
    rw [hind]
    exact (measurable_const.indicator measurableSet_Ico).aestronglyMeasurable
  · dsimp only
    split_ifs
    · exact le_rfl
    · simp [abs_nonneg c]

private lemma integral_ite_Ico_eq {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ x in (0 : ℝ)..1, if x ∈ Set.Ico a b then c else 0) = (b - a) * c := by
  let f : ℝ → ℝ := fun x ↦ if x ∈ Set.Ico a b then c else 0
  have hint0a : IntervalIntegrable f volume 0 a := intervalIntegrable_ite_Ico a b c 0 a
  have hintab : IntervalIntegrable f volume a b := intervalIntegrable_ite_Ico a b c a b
  have hintb1 : IntervalIntegrable f volume b 1 := intervalIntegrable_ite_Ico a b c b 1
  have hsplit : (∫ x in (0 : ℝ)..1, f x) =
      (∫ x in (0 : ℝ)..a, f x) + (∫ x in a..b, f x) + (∫ x in b..1, f x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint0a hintab,
      intervalIntegral.integral_add_adjacent_intervals (hint0a.trans hintab) hintb1]
  have h1 : (∫ x in (0 : ℝ)..a, f x) = 0 := by
    have hae : ∀ᵐ x : ℝ, x ∈ Set.uIoc 0 a → f x = 0 := by
      have hne : ∀ᵐ x : ℝ, x ≠ a := ae_iff.mpr (by simp)
      filter_upwards [hne] with x hne hx
      rw [Set.uIoc_of_le ha] at hx
      have hnot : x ∉ Set.Ico a b := fun hmem ↦ (lt_of_le_of_ne hx.2 hne).not_ge hmem.1
      simp only [f, hnot, ↓reduceIte]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  have h2 : (∫ x in a..b, f x) = (b - a) * c := by
    have hae : ∀ᵐ x : ℝ, x ∈ Set.uIoc a b → f x = c := by
      have hne : ∀ᵐ x : ℝ, x ≠ b := ae_iff.mpr (by simp)
      filter_upwards [hne] with x hne hx
      rw [Set.uIoc_of_le hab] at hx
      have hmem : x ∈ Set.Ico a b := ⟨hx.1.le, lt_of_le_of_ne hx.2 hne⟩
      simp only [f, hmem, ↓reduceIte]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
  have h3 : (∫ x in b..1, f x) = 0 := by
    have hae : ∀ᵐ x : ℝ, x ∈ Set.uIoc b 1 → f x = 0 := by
      refine ae_of_all _ fun x hx ↦ ?_
      rw [Set.uIoc_of_le hb] at hx
      have hnot : x ∉ Set.Ico a b := fun hmem ↦ hx.1.not_ge hmem.2.le
      simp only [f, hnot, ↓reduceIte]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  rw [hsplit, h1, h2, h3, zero_add, add_zero]

/-- Under disjointness and normalization $\alpha(w_1 + w_2) = 1$, `twoBoxDistFun` is an
absolutely continuous distribution function on $[0, 1]$ with density `twoBoxDensity`. -/
theorem twoBoxDensity_isAbsContDistFunWithDensity {α γ w₁ w₂ : ℝ}
    (hα0 : 0 < α) (hαγ : α < γ) (hγα1 : γ + α ≤ 1)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hnorm : α * (w₁ + w₂) = 1) :
    IsAbsContDistFunWithDensity (twoBoxDistFun α γ w₁ w₂) (twoBoxDensity α γ w₁ w₂) := by
  refine ⟨fun t _ ↦ ?_, (twoBoxDensity_memLp α γ w₁ w₂).integrable one_le_two, ?_,
    fun u _ ↦ twoBoxDistFun_def α γ w₁ w₂ u⟩
  · rw [twoBoxDensity_def]
    split_ifs <;> first | exact hw₁ | exact hw₂ | exact le_rfl
  · have heq : twoBoxDensity α γ w₁ w₂ = fun x ↦
        (if x ∈ Set.Ico (0 : ℝ) α then w₁ else 0) +
          (if x ∈ Set.Ico γ (γ + α) then w₂ else 0) := by
      ext x
      by_cases h1 : x ∈ Set.Ico (0 : ℝ) α
      · have h2 : x ∉ Set.Ico γ (γ + α) := fun h ↦ h1.2.not_ge (hαγ.le.trans h.1)
        simp [twoBoxDensity_def, h1, h2]
      · by_cases h2 : x ∈ Set.Ico γ (γ + α) <;> simp [twoBoxDensity_def, h1, h2]
    rw [heq, intervalIntegral.integral_add (intervalIntegrable_ite_Ico 0 α w₁ 0 1)
        (intervalIntegrable_ite_Ico γ (γ + α) w₂ 0 1),
      integral_ite_Ico_eq le_rfl hα0.le (by linarith),
      integral_ite_Ico_eq (by linarith) (by linarith) hγα1]
    rw [← hnorm]
    ring

private lemma twoBoxProb_hasDistFunOnUnit {α γ w₁ w₂ : ℝ}
    (hα0 : 0 < α) (hαγ : α < γ) (hγα1 : γ + α ≤ 1)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hnorm : α * (w₁ + w₂) = 1) (n : ℕ) :
    HasDistFunOnUnit (fun ω : ℕ → ℝ ↦ ω n) (twoBoxProb α γ w₁ w₂)
      (twoBoxDistFun α γ w₁ w₂) := by
  have hg := twoBoxDensity_isAbsContDistFunWithDensity hα0 hαγ hγα1 hw₁ hw₂ hnorm
  have := isProbabilityMeasure_unitDensityMeasure hg
  intro u hu0 hu1
  let ν : Measure ℝ := unitDensityMeasure (twoBoxDensity α γ w₁ w₂)
  have hmap : (twoBoxProb α γ w₁ w₂).map (fun ω : ℕ → ℝ ↦ ω n) = ν := by
    rw [twoBoxProb_def]
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) n
  have hpre : (twoBoxProb α γ w₁ w₂).real {ω : ℕ → ℝ | ω n < u} = ν.real (Set.Iio u) := by
    rw [← hmap, Measure.real, Measure.real,
      Measure.map_apply (measurable_pi_apply n) measurableSet_Iio]
    rfl
  have hinter : Set.Iio u ∩ Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) u := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_le hu1⟩⟩
  have hν_Iio : ν (Set.Iio u) = ENNReal.ofReal (twoBoxDistFun α γ w₁ w₂ u) := by
    change unitDensityMeasure (twoBoxDensity α γ w₁ w₂) (Set.Iio u) =
      ENNReal.ofReal (twoBoxDistFun α γ w₁ w₂ u)
    rw [unitDensityMeasure_def, withDensity_apply _ measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, hinter,
      Measure.restrict_congr_set Ico_ae_eq_Ioc]
    have hint : Integrable (twoBoxDensity α γ w₁ w₂) (volume.restrict (Set.Ioc (0 : ℝ) u)) :=
      hg.2.1.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hu1))
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) u)] twoBoxDensity α γ w₁ w₂ :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
        hg.1 x (Set.Icc_subset_Icc_right hu1 (Set.Ioc_subset_Icc_self hx))
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hu0,
      twoBoxDistFun_def]
  have hG_nonneg : 0 ≤ twoBoxDistFun α γ w₁ w₂ u := by
    rw [twoBoxDistFun_def]
    exact intervalIntegral.integral_nonneg hu0 fun t ht ↦ hg.1 t ⟨ht.1, ht.2.trans hu1⟩
  rw [hpre, Measure.real, hν_Iio, ENNReal.toReal_ofReal hG_nonneg]

private lemma ae_not_isEquidistributedModOne_twoBox {α γ w₁ w₂ : ℝ}
    (hα0 : 0 < α) (hαγ : α < γ) (hγα1 : γ + α ≤ 1)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hnorm : α * (w₁ + w₂) = 1) :
    ∀ᵐ ω ∂(twoBoxProb α γ w₁ w₂), ¬ Real.IsEquidistributedModOne (fun n : ℕ ↦ ω n) := by
  have hg := twoBoxDensity_isAbsContDistFunWithDensity hα0 hαγ hγα1 hw₁ hw₂ hnorm
  have := isProbabilityMeasure_unitDensityMeasure hg
  let ν : Measure ℝ := unitDensityMeasure (twoBoxDensity α γ w₁ w₂)
  let a : ℝ := α
  let b : ℝ := (α + γ) / 2
  have ha0 : 0 ≤ a := hα0.le
  have hab : a < b := by dsimp [a, b]; linarith
  have hb1 : b ≤ 1 := by dsimp [b]; linarith
  have hν_compl : ν (Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
    change unitDensityMeasure (twoBoxDensity α γ w₁ w₂) (Set.Ico (0 : ℝ) 1)ᶜ = 0
    rw [unitDensityMeasure_def, withDensity_apply _ measurableSet_Ico.compl,
      Measure.restrict_restrict measurableSet_Ico.compl, Set.compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  have hν_gap : ν (Set.Icc a b) = 0 := by
    change unitDensityMeasure (twoBoxDensity α γ w₁ w₂) (Set.Icc a b) = 0
    rw [unitDensityMeasure_def, withDensity_apply _ measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc]
    have hzero : ∫⁻ x in Set.Icc a b ∩ Set.Ico (0 : ℝ) 1,
        ENNReal.ofReal (twoBoxDensity α γ w₁ w₂ x) =
        ∫⁻ _ in Set.Icc a b ∩ Set.Ico (0 : ℝ) 1, (0 : ℝ≥0∞) := by
      refine setLIntegral_congr_fun (measurableSet_Icc.inter measurableSet_Ico) fun x hx ↦ ?_
      have hx_gap : x ∈ Set.Ico α γ := ⟨hx.1.1, by dsimp [b] at hx; linarith [hx.1.2]⟩
      rw [twoBoxDensity_eq_zero_of_mem_Ico α γ w₁ w₂ hx_gap, ENNReal.ofReal_zero]
    rw [hzero, lintegral_zero]
  have hcoord : ∀ n : ℕ, ∀ᵐ ω ∂(twoBoxProb α γ w₁ w₂),
      ω n ∈ Set.Ico (0 : ℝ) 1 ∧ ω n ∉ Set.Icc a b := by
    intro n
    have hmap : (twoBoxProb α γ w₁ w₂).map (fun ω : ℕ → ℝ ↦ ω n) = ν := by
      rw [twoBoxProb_def]
      exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) n
    have h1 : (twoBoxProb α γ w₁ w₂) {ω : ℕ → ℝ | ω n ∉ Set.Ico (0 : ℝ) 1} = 0 := by
      have hmeas : MeasurableSet ((Set.Ico (0 : ℝ) 1)ᶜ) := measurableSet_Ico.compl
      have hpre := Measure.map_apply (measurable_pi_apply n) hmeas (μ := twoBoxProb α γ w₁ w₂)
      rw [hmap] at hpre
      exact hpre.symm.trans hν_compl
    have h2 : (twoBoxProb α γ w₁ w₂) {ω : ℕ → ℝ | ω n ∈ Set.Icc a b} = 0 := by
      have hmeas : MeasurableSet (Set.Icc a b) := measurableSet_Icc
      have hpre := Measure.map_apply (measurable_pi_apply n) hmeas (μ := twoBoxProb α γ w₁ w₂)
      rw [hmap] at hpre
      exact hpre.symm.trans hν_gap
    have hae1 : ∀ᵐ ω ∂(twoBoxProb α γ w₁ w₂), ω n ∈ Set.Ico (0 : ℝ) 1 := by
      rw [ae_iff]
      simpa only [Set.mem_Ico, not_and] using h1
    have hae2 : ∀ᵐ ω ∂(twoBoxProb α γ w₁ w₂), ω n ∉ Set.Icc a b := by
      rw [ae_iff]
      simpa only [not_not] using h2
    exact hae1.and hae2
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω heq
  have hlim := (Real.isEquidistributedModOne_iff (fun n : ℕ ↦ ω n)).mp heq a b ha0 hab hb1
  have hzero : (fun N : ℕ ↦
      (((Finset.Icc 1 N).filter fun n ↦
        a ≤ Int.fract (ω n) ∧ Int.fract (ω n) ≤ b).card : ℝ) / (N : ℝ)) = fun _ ↦ 0 := by
    funext N
    have hempty : ((Finset.Icc 1 N).filter fun n ↦
        a ≤ Int.fract (ω n) ∧ Int.fract (ω n) ≤ b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n _ ⟨hle1, hle2⟩
      rw [Int.fract_eq_self.mpr (hω n).1] at hle1 hle2
      exact (hω n).2 ⟨hle1, hle2⟩
    simp [hempty]
  rw [hzero] at hlim
  have heq0 : (0 : ℝ) = b - a := tendsto_nhds_unique tendsto_const_nhds hlim
  dsimp only [a, b] at heq0
  linarith

private lemma exists_hasWeakInhomPPC_and_not_isEquidistributedModOne_of_twoBox
    {α γ w₁ w₂ δ : ℝ} (hα0 : 0 < α) (hαγ : α < γ) (hγα1 : γ + α ≤ 1)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hnorm : α * (w₁ + w₂) = 1)
    (hauto : (∫ x in (0 : ℝ)..1,
      twoBoxDensity α γ w₁ w₂ x * twoBoxDensity α γ w₁ w₂ (Int.fract (x + γ))) = 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ x : ℕ → ℝ, HasWeakInhomPPC x γ δ ∧ ¬ Real.IsEquidistributedModOne x := by
  have hg := twoBoxDensity_isAbsContDistFunWithDensity hα0 hαγ hγα1 hw₁ hw₂ hnorm
  have := isProbabilityMeasure_unitDensityMeasure hg
  have : IsProbabilityMeasure (twoBoxProb α γ w₁ w₂) := by
    rw [twoBoxProb_def]
    infer_instance
  have hindep : ProbabilityTheory.iIndepFun (fun (n : ℕ) (ω : ℕ → ℝ) ↦ ω n)
      (twoBoxProb α γ w₁ w₂) := by
    rw [twoBoxProb_def]
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ unitDensityMeasure (twoBoxDensity α γ w₁ w₂))
      (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hae_ppc : ∀ᵐ ω ∂(twoBoxProb α γ w₁ w₂), HasWeakInhomPPC (fun n ↦ ω n) γ δ := by
    have hlim := ae_tendsto_weakPairCorrFn_of_iIndep_dist hδ0 hδ1 (fun n ↦ measurable_pi_apply n)
      hindep (twoBoxProb_hasDistFunOnUnit hα0 hαγ hγα1 hw₁ hw₂ hnorm) hg
      (twoBoxDensity_memLp α γ w₁ w₂) (γ := γ)
    filter_upwards [hlim] with ω hω s hs
    simpa only [hauto, mul_one] using hω s hs
  have hae_not_ud := ae_not_isEquidistributedModOne_twoBox hα0 hαγ hγα1 hw₁ hw₂ hnorm
  obtain ⟨ω, hω1, hω2⟩ := (hae_ppc.and hae_not_ud).exists
  exact ⟨fun n ↦ ω n, hω1, hω2⟩

/-! ### Case 1: `0 < γ < 1 / 2` -/

/-- Interval width $\alpha = \min(\gamma, 1 - 2\gamma) / 2$ for Case 1 ($0 < \gamma < 1/2$). -/
noncomputable def case1Alpha (γ : ℝ) : ℝ :=
  min γ (1 - 2 * γ) / 2

/-- Definitional unfolding of `case1Alpha`. -/
theorem case1Alpha_def (γ : ℝ) :
    case1Alpha γ = min γ (1 - 2 * γ) / 2 := by
  rfl

/-- Larger root $t_1 = (1 + \sqrt{1 - 4\alpha}) / (2\alpha)$ of $\alpha t^2 - t + 1 = 0$. -/
noncomputable def case1T1 (γ : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - 4 * case1Alpha γ)) / (2 * case1Alpha γ)

/-- Definitional unfolding of `case1T1`. -/
theorem case1T1_def (γ : ℝ) :
    case1T1 γ = (1 + Real.sqrt (1 - 4 * case1Alpha γ)) / (2 * case1Alpha γ) := by
  rfl

/-- Smaller root $t_2 = (1 - \sqrt{1 - 4\alpha}) / (2\alpha)$ of $\alpha t^2 - t + 1 = 0$. -/
noncomputable def case1T2 (γ : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 4 * case1Alpha γ)) / (2 * case1Alpha γ)

/-- Definitional unfolding of `case1T2`. -/
theorem case1T2_def (γ : ℝ) :
    case1T2 γ = (1 - Real.sqrt (1 - 4 * case1Alpha γ)) / (2 * case1Alpha γ) := by
  rfl

/-- Piecewise-constant density $g$ for Case 1 ($0 < \gamma < 1/2$). -/
noncomputable def case1Density (γ : ℝ) : ℝ → ℝ :=
  twoBoxDensity (case1Alpha γ) γ (case1T1 γ) (case1T2 γ)

/-- Definitional unfolding of `case1Density`. -/
theorem case1Density_def (γ x : ℝ) :
    case1Density γ x = twoBoxDensity (case1Alpha γ) γ (case1T1 γ) (case1T2 γ) x := by
  rfl

private lemma case1Alpha_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    0 < case1Alpha γ := by
  rw [case1Alpha_def]
  have h12γ : 0 < 1 - 2 * γ := by linarith
  exact div_pos (lt_min hγ0 h12γ) two_pos

private lemma case1Alpha_lt_gamma {γ : ℝ} (hγ0 : 0 < γ) :
    case1Alpha γ < γ := by
  rw [case1Alpha_def]
  have hmin : min γ (1 - 2 * γ) ≤ γ := min_le_left _ _
  linarith

private lemma two_gamma_add_case1Alpha_lt_one {γ : ℝ} (hγ1 : γ < 1 / 2) :
    2 * γ + case1Alpha γ < 1 := by
  rw [case1Alpha_def]
  have hmin : min γ (1 - 2 * γ) ≤ 1 - 2 * γ := min_le_right _ _
  have h12γ : 0 < 1 - 2 * γ := by linarith
  linarith

private lemma case1Alpha_lt_quarter {γ : ℝ} (hγ1 : γ < 1 / 2) :
    case1Alpha γ < 1 / 4 := by
  rw [case1Alpha_def]
  have h1 : min γ (1 - 2 * γ) ≤ γ := min_le_left _ _
  have h2 : min γ (1 - 2 * γ) ≤ 1 - 2 * γ := min_le_right _ _
  have h3 : 3 * min γ (1 - 2 * γ) ≤ 1 := by linarith
  linarith

private lemma case1T1_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    0 < case1T1 γ := by
  have hα0 := case1Alpha_pos hγ0 hγ1
  rw [case1T1_def]
  exact div_pos (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)) (mul_pos two_pos hα0)

private lemma case1T2_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    0 < case1T2 γ := by
  have hα0 := case1Alpha_pos hγ0 hγ1
  have hsqrt : Real.sqrt (1 - 4 * case1Alpha γ) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  rw [case1T2_def]
  exact div_pos (sub_pos.mpr hsqrt) (mul_pos two_pos hα0)

private lemma case1Alpha_mul_sum {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    case1Alpha γ * (case1T1 γ + case1T2 γ) = 1 := by
  have hα0 := (case1Alpha_pos hγ0 hγ1).ne'
  rw [case1T1_def, case1T2_def]
  field_simp [hα0]
  ring

private lemma case1Alpha_mul_prod {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    case1Alpha γ * (case1T1 γ * case1T2 γ) = 1 := by
  have hα0 := (case1Alpha_pos hγ0 hγ1).ne'
  have hdisc : 0 ≤ 1 - 4 * case1Alpha γ := by linarith [case1Alpha_lt_quarter hγ1]
  have hsq : Real.sqrt (1 - 4 * case1Alpha γ) ^ 2 = 1 - 4 * case1Alpha γ :=
    Real.sq_sqrt hdisc
  rw [case1T1_def, case1T2_def]
  have hnum : (1 + Real.sqrt (1 - 4 * case1Alpha γ)) *
      (1 - Real.sqrt (1 - 4 * case1Alpha γ)) = 4 * case1Alpha γ := by
    nlinarith [hsq]
  calc case1Alpha γ * (((1 + Real.sqrt (1 - 4 * case1Alpha γ)) / (2 * case1Alpha γ)) *
        ((1 - Real.sqrt (1 - 4 * case1Alpha γ)) / (2 * case1Alpha γ)))
      = case1Alpha γ * ((1 + Real.sqrt (1 - 4 * case1Alpha γ)) *
          (1 - Real.sqrt (1 - 4 * case1Alpha γ))) / (4 * case1Alpha γ ^ 2) := by ring
    _ = case1Alpha γ * (4 * case1Alpha γ) / (4 * case1Alpha γ ^ 2) := by rw [hnum]
    _ = 1 := by field_simp [hα0]

private lemma integral_case1Density_autocorr {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    (∫ x in (0 : ℝ)..1, case1Density γ x * case1Density γ (Int.fract (x + γ))) = 1 := by
  have hα0 := case1Alpha_pos hγ0 hγ1
  have hαγ := case1Alpha_lt_gamma hγ0
  have h2γα := two_gamma_add_case1Alpha_lt_one hγ1
  have heq : (fun x : ℝ ↦ case1Density γ x * case1Density γ (Int.fract (x + γ))) =
      fun x : ℝ ↦ if x ∈ Set.Ico (0 : ℝ) (case1Alpha γ) then case1T1 γ * case1T2 γ else 0 := by
    ext x
    rw [case1Density_def, twoBoxDensity_def]
    by_cases h1 : x ∈ Set.Ico (0 : ℝ) (case1Alpha γ)
    · have hfrac : Int.fract (x + γ) = x + γ :=
        Int.fract_eq_self.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
      have hnot : x + γ ∉ Set.Ico (0 : ℝ) (case1Alpha γ) :=
        fun h ↦ h.2.not_ge (by linarith [h1.1, hαγ])
      have hin : x + γ ∈ Set.Ico γ (γ + case1Alpha γ) :=
        ⟨by linarith [h1.1], by linarith [h1.2]⟩
      simp only [h1, ↓reduceIte, hfrac, case1Density_def, twoBoxDensity_def, hnot, hin]
    · by_cases h2 : x ∈ Set.Ico γ (γ + case1Alpha γ)
      · have hfrac : Int.fract (x + γ) = x + γ :=
          Int.fract_eq_self.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩
        have hnot1 : x + γ ∉ Set.Ico (0 : ℝ) (case1Alpha γ) :=
          fun h ↦ h.2.not_ge (by linarith [h2.1, hαγ])
        have hnot2 : x + γ ∉ Set.Ico γ (γ + case1Alpha γ) :=
          fun h ↦ h.2.not_ge (by linarith [h2.1, hαγ])
        simp only [h1, h2, ↓reduceIte, hfrac, case1Density_def, twoBoxDensity_def, hnot1, hnot2,
          mul_zero]
      · simp only [h1, h2, ↓reduceIte, zero_mul]
  rw [heq, integral_ite_Ico_eq le_rfl hα0.le (by linarith [case1Alpha_lt_quarter hγ1]), sub_zero]
  exact case1Alpha_mul_prod hγ0 hγ1

private lemma exists_hasWeakInhomPPC_and_not_isEquidistributedModOne_case1
    {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ x : ℕ → ℝ, HasWeakInhomPPC x γ δ ∧ ¬ Real.IsEquidistributedModOne x :=
  exists_hasWeakInhomPPC_and_not_isEquidistributedModOne_of_twoBox
    (case1Alpha_pos hγ0 hγ1) (case1Alpha_lt_gamma hγ0)
    (by linarith [two_gamma_add_case1Alpha_lt_one hγ1])
    (case1T1_pos hγ0 hγ1).le (case1T2_pos hγ0 hγ1).le (case1Alpha_mul_sum hγ0 hγ1)
    (by simpa only [case1Density_def] using integral_case1Density_autocorr hγ0 hγ1) hδ0 hδ1

/-! ### Case 2: `γ = 1 / 2` -/

/-- Interval width $\alpha = 1/8 < 1/4$ for Case 2 ($\gamma = 1/2$). -/
noncomputable def case2Alpha : ℝ := 1 / 8

/-- Definitional unfolding of `case2Alpha`. -/
theorem case2Alpha_def : case2Alpha = 1 / 8 := by
  rfl

/-- Larger root $t_3 = (2 + \sqrt{4 - 8\alpha}) / (4\alpha)$ of $2\alpha t^2 - 2t + 1 = 0$. -/
noncomputable def case2T3 : ℝ :=
  (2 + Real.sqrt (4 - 8 * case2Alpha)) / (4 * case2Alpha)

/-- Definitional unfolding of `case2T3`. -/
theorem case2T3_def :
    case2T3 = (2 + Real.sqrt (4 - 8 * case2Alpha)) / (4 * case2Alpha) := by
  rfl

/-- Smaller root $t_4 = (2 - \sqrt{4 - 8\alpha}) / (4\alpha)$ of $2\alpha t^2 - 2t + 1 = 0$. -/
noncomputable def case2T4 : ℝ :=
  (2 - Real.sqrt (4 - 8 * case2Alpha)) / (4 * case2Alpha)

/-- Definitional unfolding of `case2T4`. -/
theorem case2T4_def :
    case2T4 = (2 - Real.sqrt (4 - 8 * case2Alpha)) / (4 * case2Alpha) := by
  rfl

/-- Piecewise-constant density $g$ for Case 2 ($\gamma = 1/2$). -/
noncomputable def case2Density : ℝ → ℝ :=
  twoBoxDensity case2Alpha (1 / 2) case2T3 case2T4

/-- Definitional unfolding of `case2Density`. -/
theorem case2Density_def (x : ℝ) :
    case2Density x = twoBoxDensity case2Alpha (1 / 2) case2T3 case2T4 x := by
  rfl

private lemma case2T3_pos : 0 < case2T3 := by
  rw [case2T3_def, case2Alpha_def]
  exact div_pos (add_pos_of_pos_of_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by norm_num)

private lemma case2T4_pos : 0 < case2T4 := by
  have hsqrt : Real.sqrt (4 - 8 * case2Alpha) < 2 := by
    rw [Real.sqrt_lt' (by norm_num), case2Alpha_def]
    norm_num
  rw [case2T4_def]
  have hden : (0 : ℝ) < 4 * case2Alpha := by rw [case2Alpha_def]; norm_num
  exact div_pos (sub_pos.mpr hsqrt) hden

private lemma case2Alpha_mul_sum : case2Alpha * (case2T3 + case2T4) = 1 := by
  rw [case2T3_def, case2T4_def, case2Alpha_def]
  ring

private lemma two_mul_case2Alpha_mul_prod : 2 * case2Alpha * (case2T3 * case2T4) = 1 := by
  have hsq : Real.sqrt (4 - 8 * case2Alpha) ^ 2 = 4 - 8 * case2Alpha :=
    Real.sq_sqrt (by rw [case2Alpha_def]; norm_num)
  rw [case2T3_def, case2T4_def]
  have hnum : (2 + Real.sqrt (4 - 8 * case2Alpha)) *
      (2 - Real.sqrt (4 - 8 * case2Alpha)) = 8 * case2Alpha := by
    nlinarith [hsq]
  have hden : 4 * case2Alpha ≠ 0 := by rw [case2Alpha_def]; norm_num
  calc 2 * case2Alpha * (((2 + Real.sqrt (4 - 8 * case2Alpha)) / (4 * case2Alpha)) *
        ((2 - Real.sqrt (4 - 8 * case2Alpha)) / (4 * case2Alpha)))
      = 2 * case2Alpha * ((2 + Real.sqrt (4 - 8 * case2Alpha)) *
          (2 - Real.sqrt (4 - 8 * case2Alpha))) / (16 * case2Alpha ^ 2) := by ring
    _ = 2 * case2Alpha * (8 * case2Alpha) / (16 * case2Alpha ^ 2) := by rw [hnum]
    _ = 1 := by rw [case2Alpha_def]; norm_num

private lemma integral_case2Density_autocorr :
    (∫ x in (0 : ℝ)..1, case2Density x * case2Density (Int.fract (x + 1 / 2))) = 1 := by
  have heq : (fun x : ℝ ↦ case2Density x * case2Density (Int.fract (x + 1 / 2))) =
      fun x : ℝ ↦
        (if x ∈ Set.Ico (0 : ℝ) case2Alpha then case2T3 * case2T4 else 0) +
          (if x ∈ Set.Ico (1 / 2 : ℝ) (1 / 2 + case2Alpha) then case2T3 * case2T4 else 0) := by
    ext x
    rw [case2Density_def, case2Alpha_def, twoBoxDensity_def]
    by_cases h1 : x ∈ Set.Ico (0 : ℝ) (1 / 8)
    · have hnot_x2 : x ∉ Set.Ico (1 / 2 : ℝ) (1 / 2 + 1 / 8) :=
        fun h ↦ h1.2.not_ge (by linarith [h.1])
      have hfrac : Int.fract (x + 1 / 2) = x + 1 / 2 :=
        Int.fract_eq_self.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
      have hnot : x + 1 / 2 ∉ Set.Ico (0 : ℝ) (1 / 8) :=
        fun h ↦ h.2.not_ge (by linarith [h1.1])
      have hin : x + 1 / 2 ∈ Set.Ico (1 / 2 : ℝ) (1 / 2 + 1 / 8) :=
        ⟨by linarith [h1.1], by linarith [h1.2]⟩
      simp only [h1, hnot_x2, ↓reduceIte, hfrac, case2Density_def, twoBoxDensity_def,
        case2Alpha_def, hnot, hin, add_zero]
    · by_cases h2 : x ∈ Set.Ico (1 / 2 : ℝ) (1 / 2 + 1 / 8)
      · have hfrac : Int.fract (x + 1 / 2) = x - 1 / 2 := by
          have hadd : x + 1 / 2 = (x - 1 / 2) + ((1 : ℤ) : ℝ) := by norm_num; ring
          rw [hadd, Int.fract_add_intCast,
            Int.fract_eq_self.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩]
        have hin : x - 1 / 2 ∈ Set.Ico (0 : ℝ) (1 / 8) :=
          ⟨by linarith [h2.1], by linarith [h2.2]⟩
        simp only [h1, h2, ↓reduceIte, hfrac, case2Density_def, twoBoxDensity_def, case2Alpha_def,
          hin, zero_add]
        ring
      · simp only [h1, h2, ↓reduceIte, zero_mul, add_zero]
  rw [heq, intervalIntegral.integral_add
      (intervalIntegrable_ite_Ico 0 case2Alpha (case2T3 * case2T4) 0 1)
      (intervalIntegrable_ite_Ico (1 / 2) (1 / 2 + case2Alpha) (case2T3 * case2T4) 0 1),
    integral_ite_Ico_eq le_rfl (by rw [case2Alpha_def]; norm_num)
      (by rw [case2Alpha_def]; norm_num),
    integral_ite_Ico_eq (by norm_num) (by rw [case2Alpha_def]; norm_num)
      (by rw [case2Alpha_def]; norm_num),
    ← two_mul_case2Alpha_mul_prod]
  ring

private lemma exists_hasWeakInhomPPC_and_not_isEquidistributedModOne_case2
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ x : ℕ → ℝ, HasWeakInhomPPC x (1 / 2) δ ∧ ¬ Real.IsEquidistributedModOne x :=
  exists_hasWeakInhomPPC_and_not_isEquidistributedModOne_of_twoBox
    (by rw [case2Alpha_def]; norm_num) (by rw [case2Alpha_def]; norm_num)
    (by rw [case2Alpha_def]; norm_num)
    case2T3_pos.le case2T4_pos.le case2Alpha_mul_sum
    (by simpa only [case2Density_def] using integral_case2Density_autocorr) hδ0 hδ1

/-! ### Main Result: Theorem 1.2 -/

/-- **Theorem 1.2** (`\label{thm2}`): for every $\gamma \in (0, 1/2]$ and $\delta \in (0, 1)$,
there exists a real sequence $(x_n)_{n \in \mathbb{N}}$ satisfying weak inhomogeneous $\gamma$-PPC
with parameter $\delta$ that is not equidistributed modulo one. -/
theorem exists_hasWeakInhomPPC_and_not_isEquidistributedModOne
    {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ x : ℕ → ℝ, HasWeakInhomPPC x γ δ ∧ ¬ Real.IsEquidistributedModOne x := by
  rcases lt_or_eq_of_le hγ1 with hγ_lt | rfl
  · exact exists_hasWeakInhomPPC_and_not_isEquidistributedModOne_case1 hγ0 hγ_lt hδ0 hδ1
  · exact exists_hasWeakInhomPPC_and_not_isEquidistributedModOne_case2 hδ0 hδ1

end Papers.arxiv_2607_10773
