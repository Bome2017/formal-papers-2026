module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Asaf Petruschka, Nir
   Petruschka, "Fast Metric Decompositions in High Dimension", arXiv:2608.22488,
   https://arxiv.org/abs/2608.22488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncated Exponential Distribution $\mathrm{Texp}(\lambda)$ (Section 2.3)

Self-contained measure-theoretic formalization of the truncated exponential distribution
$\mathrm{Texp}(\lambda)$ on $[0, 1]$ (`main.tex:963`), its product measure, its tail-shift
inequality, and the Fubini threshold integration lemma used in the Conroy–Filtser
padded-decomposition reduction.

## Main definitions

- `texpPDF`, `texpTail`, `texpMeasure`, `texpPiMeasure`: density, tail function, probability
  measure, and $m$-fold i.i.d. product measure of $\mathrm{Texp}(\lambda)$.

## Main results

- `isProbabilityMeasure_texpMeasure`, `isProbabilityMeasure_texpPiMeasure`: probability-measure
  instances.
- `texpMeasure_real_Ioi`: exact identity `(texpMeasure lam).real (Set.Ioi t) = texpTail lam t`.
- `texpTail_add_ge`: exact shift inequality for $\mathrm{Texp}(\lambda)$ tails.
- `texpPiMeasure_piFinSuccAbove_threshold`: Fubini integration of coordinate threshold events.
- `texp_linear_param_sharpness`: witness showing why $\mathrm{Texp}(2 + 2s)$ (`main.tex:964`)
  decays exponentially in $s$ rather than polynomially, motivating $\lambda = 2 \ln(2 + 2s)$.
-/

public section

namespace Papers.arxiv_2608_22488

open MeasureTheory
open scoped ENNReal

/-! ### Truncated exponential distribution $\mathrm{Texp}(\lambda)$ (`main.tex:963`) -/

/-- Density $g(z) = \frac{\lambda e^{-\lambda z}}{1 - e^{-\lambda}}$ of $\mathrm{Texp}(\lambda)$
supported on $[0, 1]$ (`main.tex:963`). -/
noncomputable def texpPDF (lam z : ℝ) : ℝ :=
  if z ∈ Set.Icc (0 : ℝ) 1 then lam * Real.exp (-(lam * z)) / (1 - Real.exp (-lam)) else 0

/-- Tail probability $\Pr_{Z \sim \mathrm{Texp}(\lambda)}[Z > t]$. -/
noncomputable def texpTail (lam t : ℝ) : ℝ :=
  if t ≤ 0 then 1
  else if t ≤ 1 then (Real.exp (-(lam * t)) - Real.exp (-lam)) / (1 - Real.exp (-lam))
  else 0

/-- The truncated exponential probability measure $\mathrm{Texp}(\lambda)$ on `ℝ`. -/
noncomputable def texpMeasure (lam : ℝ) : Measure ℝ :=
  volume.withDensity (fun z => ENNReal.ofReal (texpPDF lam z))

/-- Independent product measure of `m` copies of $\mathrm{Texp}(\lambda)$. -/
noncomputable def texpPiMeasure (m : ℕ) (lam : ℝ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ : Fin m => texpMeasure lam)

/-- Product-measure characterization of `texpPiMeasure`. -/
theorem texpPiMeasure_eq_pi (m : ℕ) (lam : ℝ) :
    texpPiMeasure m lam = Measure.pi (fun _ : Fin m => texpMeasure lam) := by
  unfold texpPiMeasure; rfl

theorem one_sub_exp_neg_pos {lam : ℝ} (hlam : 0 < lam) : 0 < 1 - Real.exp (-lam) := by
  have hlt : Real.exp (-lam) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  linarith

theorem texpPDF_nonneg {lam : ℝ} (hlam : 0 < lam) (z : ℝ) : 0 ≤ texpPDF lam z := by
  unfold texpPDF
  split_ifs
  · exact div_nonneg (mul_nonneg hlam.le (Real.exp_pos _).le) (one_sub_exp_neg_pos hlam).le
  · exact le_rfl

theorem measurable_texpPDF (lam : ℝ) : Measurable (texpPDF lam) := by
  unfold texpPDF
  refine Measurable.ite measurableSet_Icc ?_ measurable_const
  exact ((measurable_const.mul (Real.measurable_exp.comp
    (measurable_const.mul measurable_id).neg)).div_const _)

theorem integral_texpPDF_Icc {lam a b : ℝ} (hlam : 0 < lam)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    ∫ z in Set.Icc a b, texpPDF lam z =
      (Real.exp (-(lam * a)) - Real.exp (-(lam * b))) / (1 - Real.exp (-lam)) := by
  have hden := (one_sub_exp_neg_pos hlam).ne'
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hcongr : ∀ z ∈ Set.uIcc a b,
      texpPDF lam z = lam * Real.exp (-(lam * z)) / (1 - Real.exp (-lam)) := by
    intro z hz
    rw [Set.uIcc_of_le hab] at hz
    unfold texpPDF
    exact ite_eq_left_iff.2 (fun h => absurd ⟨ha0.trans hz.1, hz.2.trans hb1⟩ h)
  rw [intervalIntegral.integral_congr hcongr]
  let F : ℝ → ℝ := fun z => -Real.exp (-(lam * z)) / (1 - Real.exp (-lam))
  have hderiv : ∀ z ∈ Set.uIcc a b,
      HasDerivAt F (lam * Real.exp (-(lam * z)) / (1 - Real.exp (-lam))) z := by
    intro z _
    have h1 : HasDerivAt (fun t : ℝ => -(lam * t)) (-lam) z := by
      have h0 : HasDerivAt (fun t : ℝ => lam * t) lam z := by
        simpa using (hasDerivAt_id z).const_mul lam
      exact h0.neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(lam * t)))
        (Real.exp (-(lam * z)) * (-lam)) z := h1.exp
    have h3 : HasDerivAt (fun t : ℝ => -Real.exp (-(lam * t)))
        (-(Real.exp (-(lam * z)) * (-lam))) z := h2.neg
    have h4 : HasDerivAt F (-(Real.exp (-(lam * z)) * (-lam)) / (1 - Real.exp (-lam))) z :=
      h3.div_const (1 - Real.exp (-lam))
    convert h4 using 1
    ring
  have hint : IntervalIntegrable (fun z => lam * Real.exp (-(lam * z)) / (1 - Real.exp (-lam)))
      volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    exact ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg)).div_const _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  ring

theorem lintegral_texpPDF_Icc {lam a b : ℝ} (hlam : 0 < lam)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    ∫⁻ z in Set.Icc a b, ENNReal.ofReal (texpPDF lam z) =
      ENNReal.ofReal ((Real.exp (-(lam * a)) - Real.exp (-(lam * b))) /
        (1 - Real.exp (-lam))) := by
  have hint : IntegrableOn (texpPDF lam) (Set.Icc a b) volume := by
    refine ContinuousOn.integrableOn_Icc ?_
    refine ContinuousOn.congr (f := fun z => lam * Real.exp (-(lam * z)) / (1 - Real.exp (-lam)))
      ?_ (fun z hz => by
        unfold texpPDF
        exact ite_eq_left_iff.2 (fun h => absurd ⟨ha0.trans hz.1, hz.2.trans hb1⟩ h))
    exact (((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg)).div_const _).continuousOn)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ (fun z => texpPDF_nonneg hlam z)), integral_texpPDF_Icc hlam ha0 hab hb1]

theorem texpMeasure_apply {lam : ℝ} {s : Set ℝ} (hs : MeasurableSet s) :
    texpMeasure lam s = ∫⁻ z in s, ENNReal.ofReal (texpPDF lam z) :=
  withDensity_apply _ hs

theorem texpMeasure_Icc {lam a b : ℝ} (hlam : 0 < lam)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    texpMeasure lam (Set.Icc a b) =
      ENNReal.ofReal ((Real.exp (-(lam * a)) - Real.exp (-(lam * b))) /
        (1 - Real.exp (-lam))) := by
  rw [texpMeasure_apply measurableSet_Icc, lintegral_texpPDF_Icc hlam ha0 hab hb1]

theorem texpMeasure_compl_Icc_zero_one (lam : ℝ) :
    texpMeasure lam (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [texpMeasure_apply measurableSet_Icc.compl]
  have hzero : ∀ z ∈ (Set.Icc (0 : ℝ) 1)ᶜ, ENNReal.ofReal (texpPDF lam z) = 0 := by
    intro z hz
    simp only [texpPDF, ite_eq_right_iff.2 (fun h => absurd h hz), ENNReal.ofReal_zero]
  rw [setLIntegral_congr_fun measurableSet_Icc.compl hzero]
  simp

theorem isProbabilityMeasure_texpMeasure {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (texpMeasure lam) := by
  refine ⟨?_⟩
  have huniv : (Set.univ : Set ℝ) = Set.Icc (0 : ℝ) 1 ∪ (Set.Icc (0 : ℝ) 1)ᶜ :=
    (Set.union_compl_self _).symm
  rw [huniv, measure_union disjoint_compl_right measurableSet_Icc.compl,
    texpMeasure_compl_Icc_zero_one, add_zero, texpMeasure_Icc hlam le_rfl (by norm_num) le_rfl]
  simp [div_self (one_sub_exp_neg_pos hlam).ne']

theorem isProbabilityMeasure_texpPiMeasure (m : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (texpPiMeasure m lam) := by
  have := isProbabilityMeasure_texpMeasure hlam
  unfold texpPiMeasure
  infer_instance

theorem texpMeasure_singleton (lam c : ℝ) : texpMeasure lam {c} = 0 := by
  rw [texpMeasure_apply (measurableSet_singleton c)]
  simp

theorem texpMeasure_Ico_zero_one {lam : ℝ} (hlam : 0 < lam) :
    texpMeasure lam (Set.Ico (0 : ℝ) 1) = 1 := by
  have := isProbabilityMeasure_texpMeasure hlam
  have h1 : Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) 1 ∪ {1} := (Set.Ico_union_right (by norm_num)).symm
  have hdisj : Disjoint (Set.Ico (0 : ℝ) 1) {1} := by
    rw [Set.disjoint_singleton_right]; simp
  have hIcc : texpMeasure lam (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [texpMeasure_Icc hlam le_rfl (by norm_num) le_rfl]
    simp [div_self (one_sub_exp_neg_pos hlam).ne']
  rw [h1, measure_union hdisj (measurableSet_singleton 1), texpMeasure_singleton, add_zero] at hIcc
  exact hIcc

theorem texpMeasure_real_Ioi {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    (texpMeasure lam).real (Set.Ioi t) = texpTail lam t := by
  have := isProbabilityMeasure_texpMeasure hlam
  unfold texpTail
  split_ifs with ht0 ht1
  · have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi t := fun z hz => lt_of_le_of_lt ht0 hz.1
    have hIoo : texpMeasure lam (Set.Ioo (0 : ℝ) 1) = 1 := by
      have hsplit : Set.Ico (0 : ℝ) 1 = {0} ∪ Set.Ioo (0 : ℝ) 1 := by
        ext z
        simp only [Set.mem_Ico, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioo]
        constructor
        · rintro ⟨hz0, hz1⟩
          rcases eq_or_lt_of_le hz0 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hlt, hz1⟩
        · rintro (rfl | ⟨hz0, hz1⟩)
          · exact ⟨le_rfl, by norm_num⟩
          · exact ⟨hz0.le, hz1⟩
      have hdisj : Disjoint ({0} : Set ℝ) (Set.Ioo (0 : ℝ) 1) := by
        rw [Set.disjoint_singleton_left]; simp
      have h := texpMeasure_Ico_zero_one hlam
      rw [hsplit, measure_union hdisj measurableSet_Ioo, texpMeasure_singleton, zero_add] at h
      exact h
    have hle1 : texpMeasure lam (Set.Ioi t) ≤ 1 := prob_le_one
    have hge1 : 1 ≤ texpMeasure lam (Set.Ioi t) := hIoo ▸ measure_mono hsub
    have heq : texpMeasure lam (Set.Ioi t) = 1 := le_antisymm hle1 hge1
    simp [Measure.real, heq]
  · push Not at ht0
    have heq : texpMeasure lam (Set.Ioi t) = texpMeasure lam (Set.Icc t 1) := by
      have h1 : Set.Ioi t = (Set.Ioi t ∩ Set.Icc 0 1) ∪ (Set.Ioi t ∩ (Set.Icc 0 1)ᶜ) :=
        (Set.inter_union_compl _ _).symm
      have hnull : texpMeasure lam (Set.Ioi t ∩ (Set.Icc 0 1)ᶜ) = 0 :=
        measure_mono_null Set.inter_subset_right (texpMeasure_compl_Icc_zero_one lam)
      have h2 : Set.Ioi t ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc t 1 := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
        exact ⟨fun ⟨hzt, _, hz1⟩ => ⟨hzt, hz1⟩, fun ⟨hzt, hz1⟩ => ⟨hzt, ht0.le.trans hzt.le, hz1⟩⟩
      rw [h1,
        measure_union (disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right)
          (measurableSet_Ioi.inter measurableSet_Icc.compl),
        hnull, add_zero, h2]
      have h3 : Set.Icc t 1 = Set.Ioc t 1 ∪ {t} := (Set.Ioc_union_left ht1).symm
      have hdisj : Disjoint (Set.Ioc t 1) ({t} : Set ℝ) := by
        rw [Set.disjoint_singleton_right]; simp
      rw [h3, measure_union hdisj (measurableSet_singleton t), texpMeasure_singleton, add_zero]
    rw [Measure.real, heq, texpMeasure_Icc hlam ht0.le ht1 le_rfl, mul_one]
    have hnn : 0 ≤ (Real.exp (-(lam * t)) - Real.exp (-lam)) / (1 - Real.exp (-lam)) := by
      apply div_nonneg _ (one_sub_exp_neg_pos hlam).le
      have : -lam ≤ -(lam * t) := by nlinarith
      linarith [Real.exp_le_exp.2 this]
    exact ENNReal.toReal_ofReal hnn
  · push Not at ht1
    have hsub : Set.Ioi t ⊆ (Set.Icc (0 : ℝ) 1)ᶜ := by
      intro z hz hmem
      linarith [Set.mem_Ioi.1 hz, (Set.mem_Icc.1 hmem).2]
    have h0 : texpMeasure lam (Set.Ioi t) = 0 :=
      measure_mono_null hsub (texpMeasure_compl_Icc_zero_one lam)
    simp [Measure.real, h0]

/-- Measurability of the truncated-exponential survival function `texpTail lam`. -/
theorem measurable_texpTail (lam : ℝ) : Measurable (texpTail lam) := by
  unfold texpTail
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  refine Measurable.ite measurableSet_Iic ?_ measurable_const
  exact (((Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).sub
    measurable_const).div_const _)

/-- Key Conroy–Filtser tail shift inequality for $\mathrm{Texp}(\lambda)$:
for all $\lambda > 0$, $u \in \mathbb{R}$, and $a \in [0, 1]$,
$$F(u + a) \ge e^{-\lambda a} F(u) - \frac{e^{-\lambda}(1 - e^{-\lambda a})}{1 - e^{-\lambda}}.$$ -/
theorem texpTail_add_ge {lam : ℝ} (hlam : 0 < lam) (u : ℝ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Real.exp (-(lam * a)) * texpTail lam u -
      Real.exp (-lam) * (1 - Real.exp (-(lam * a))) / (1 - Real.exp (-lam)) ≤
      texpTail lam (u + a) := by
  have hden_pos : 0 < 1 - Real.exp (-lam) := one_sub_exp_neg_pos hlam
  have hea_le1 : Real.exp (-(lam * a)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  have hpen_nn : 0 ≤ Real.exp (-lam) * (1 - Real.exp (-(lam * a))) / (1 - Real.exp (-lam)) := by
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) hden_pos.le
  unfold texpTail
  split_ifs with h1 h2 h3 h4 h5 h6
  · -- u ≤ 0 and u + a ≤ 0
    linarith
  · -- u ≤ 0 and 0 < u + a ≤ 1
    push Not at h2
    have hsub : Real.exp (-(lam * a)) ≤ Real.exp (-(lam * (u + a))) := by
      apply Real.exp_le_exp.2; nlinarith
    have hident : Real.exp (-(lam * a)) * 1 -
        Real.exp (-lam) * (1 - Real.exp (-(lam * a))) / (1 - Real.exp (-lam)) =
        (Real.exp (-(lam * a)) - Real.exp (-lam)) / (1 - Real.exp (-lam)) := by
      field_simp [hden_pos.ne']
      ring
    rw [hident]
    exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
  · -- u ≤ 0 and 1 < u + a: impossible since u ≤ 0 and a ≤ 1
    linarith
  · -- 0 < u ≤ 1 and u + a ≤ 0: impossible since 0 < u and 0 ≤ a
    linarith
  · -- 0 < u ≤ 1 and 0 < u + a ≤ 1: exact algebraic identity!
    have hexp_mul : Real.exp (-(lam * a)) * Real.exp (-(lam * u)) =
        Real.exp (-(lam * (u + a))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hident : Real.exp (-(lam * a)) *
          ((Real.exp (-(lam * u)) - Real.exp (-lam)) / (1 - Real.exp (-lam))) -
        Real.exp (-lam) * (1 - Real.exp (-(lam * a))) / (1 - Real.exp (-lam)) =
        (Real.exp (-(lam * (u + a))) - Real.exp (-lam)) / (1 - Real.exp (-lam)) := by
      rw [mul_div_assoc', ← sub_div]
      congr 1
      linarith
    rw [hident]
  · -- 0 < u ≤ 1 and 1 < u + a: RHS = 0 and LHS ≤ 0
    have h1ua : 1 < u + a := not_le.1 h6
    have hexp_mul : Real.exp (-(lam * a)) * Real.exp (-(lam * u)) =
        Real.exp (-(lam * (u + a))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hle : Real.exp (-(lam * (u + a))) ≤ Real.exp (-lam) := by
      apply Real.exp_le_exp.2; nlinarith
    have hident : Real.exp (-(lam * a)) *
          ((Real.exp (-(lam * u)) - Real.exp (-lam)) / (1 - Real.exp (-lam))) -
        Real.exp (-lam) * (1 - Real.exp (-(lam * a))) / (1 - Real.exp (-lam)) =
        (Real.exp (-(lam * (u + a))) - Real.exp (-lam)) / (1 - Real.exp (-lam)) := by
      rw [mul_div_assoc', ← sub_div]
      congr 1
      linarith
    rw [hident]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden_pos.le
  · -- 1 < u and u + a ≤ 0: impossible
    linarith
  · -- 1 < u and 0 < u + a ≤ 1: impossible since 0 ≤ a
    linarith
  · -- 1 < u and 1 < u + a: LHS = 0 - pen ≤ 0 = RHS
    linarith


/-- Fubini helper on `texpPiMeasure (m + 1) lam`: integrating a coordinate-`i` threshold event
against the remaining `m` coordinates. -/
theorem texpPiMeasure_piFinSuccAbove_threshold {m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (i : Fin (m + 1)) (g : (Fin m → ℝ) → ℝ) (hg_meas : Measurable g) :
    let μ := texpPiMeasure (m + 1) lam
    let μrest := texpPiMeasure m lam
    let E : Set (Fin (m + 1) → ℝ) :=
      {ω | (∀ k : Fin (m + 1), ω k ∈ Set.Ico (0 : ℝ) 1) ∧ g (i.removeNth ω) < ω i}
    MeasurableSet E ∧
    μ.real E = ∫ ω', texpTail lam (g ω') ∂μrest := by
  have := isProbabilityMeasure_texpMeasure hlam
  have := isProbabilityMeasure_texpPiMeasure (m + 1) hlam
  have := isProbabilityMeasure_texpPiMeasure m hlam
  set μ := texpPiMeasure (m + 1) lam
  set μrest := texpPiMeasure m lam
  set E : Set (Fin (m + 1) → ℝ) :=
    {ω | (∀ k : Fin (m + 1), ω k ∈ Set.Ico (0 : ℝ) 1) ∧ g (i.removeNth ω) < ω i}
  have hmeas_box : MeasurableSet {ω : Fin (m + 1) → ℝ | ∀ k, ω k ∈ Set.Ico (0 : ℝ) 1} := by
    have : {ω : Fin (m + 1) → ℝ | ∀ k, ω k ∈ Set.Ico (0 : ℝ) 1} =
        ⋂ k : Fin (m + 1), (fun ω => ω k) ⁻¹' Set.Ico (0 : ℝ) 1 := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iInter (fun k => measurableSet_Ico.preimage (measurable_pi_apply k))
  have hmeas_rem : Measurable (fun ω : Fin (m + 1) → ℝ => i.removeNth ω) :=
    Measurable.of_eval (fun j => measurable_pi_apply (i.succAbove j))
  have hmeas_lt : MeasurableSet {ω : Fin (m + 1) → ℝ | g (i.removeNth ω) < ω i} :=
    measurableSet_lt (hg_meas.comp hmeas_rem) (measurable_pi_apply i)
  have hE_meas : MeasurableSet E := hmeas_box.inter hmeas_lt
  refine ⟨hE_meas, ?_⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
  have hmp : MeasurePreserving e μ ((texpMeasure lam).prod μrest) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => texpMeasure lam) i
  let E' : Set (ℝ × (Fin m → ℝ)) := e.symm ⁻¹' E
  have hE'_meas : MeasurableSet E' := hE_meas.preimage e.symm.measurable
  have hμE : μ E = ((texpMeasure lam).prod μrest) E' := by
    rw [← hmp.measure_preimage hE'_meas.nullMeasurableSet]
    congr 1; ext ω; simp [E']
  have hprod : ((texpMeasure lam).prod μrest) E' =
      ∫⁻ ω', texpMeasure lam ((Prod.mk · ω') ⁻¹' E') ∂μrest :=
    Measure.prod_apply_symm hE'_meas
  have hbox_rest : μrest {ω' : Fin m → ℝ | ∀ j, ω' j ∈ Set.Ico (0 : ℝ) 1} = 1 := by
    have hset : {ω' : Fin m → ℝ | ∀ j, ω' j ∈ Set.Ico (0 : ℝ) 1} =
        Set.univ.pi (fun _ : Fin m => Set.Ico (0 : ℝ) 1) := by
      ext ω'; simp
    rw [hset, show μrest = Measure.pi (fun _ : Fin m => texpMeasure lam) from rfl, Measure.pi_pi]
    simp [texpMeasure_Ico_zero_one hlam]
  have hae_rest : ∀ᵐ ω' ∂μrest, ∀ j : Fin m, ω' j ∈ Set.Ico (0 : ℝ) 1 := by
    rw [ae_iff]
    have hcompl : μrest {ω' : Fin m → ℝ | ∀ j, ω' j ∈ Set.Ico (0 : ℝ) 1}ᶜ = 0 := by
      have hm : MeasurableSet {ω' : Fin m → ℝ | ∀ j, ω' j ∈ Set.Ico (0 : ℝ) 1} := by
        have : {ω' : Fin m → ℝ | ∀ j, ω' j ∈ Set.Ico (0 : ℝ) 1} =
            ⋂ j : Fin m, (fun ω' => ω' j) ⁻¹' Set.Ico (0 : ℝ) 1 := by ext ω'; simp
        rw [this]
        exact MeasurableSet.iInter (fun j => measurableSet_Ico.preimage (measurable_pi_apply j))
      rw [prob_compl_eq_one_sub hm, hbox_rest, tsub_self]
    exact hcompl
  have hslice_ae : ∀ᵐ ω' ∂μrest,
      texpMeasure lam ((Prod.mk · ω') ⁻¹' E') = ENNReal.ofReal (texpTail lam (g ω')) := by
    filter_upwards [hae_rest] with ω' hω'
    have hset : (Prod.mk · ω') ⁻¹' E' = Set.Ico (0 : ℝ) 1 ∩ Set.Ioi (g ω') := by
      ext z
      simp only [Set.mem_preimage, E', e, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, E, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ico,
        Set.mem_Ioi, Fin.insertNth_apply_same, Fin.removeNth_insertNth]
      constructor
      · rintro ⟨hall, hgt⟩
        have hi := hall i
        simp only [Fin.insertNth_apply_same] at hi
        exact ⟨hi, hgt⟩
      · rintro ⟨hz, hgt⟩
        refine ⟨fun k => ?_, hgt⟩
        by_cases hki : k = i
        · subst hki; simpa using hz
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
          simpa using hω' j
    rw [hset]
    have hIoi_eq : texpMeasure lam (Set.Ico (0 : ℝ) 1 ∩ Set.Ioi (g ω')) =
        texpMeasure lam (Set.Ioi (g ω')) := by
      have h1 : Set.Ioi (g ω') = (Set.Ico (0 : ℝ) 1 ∩ Set.Ioi (g ω')) ∪
          ((Set.Ico (0 : ℝ) 1)ᶜ ∩ Set.Ioi (g ω')) := by
        ext z; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
      have hnull : texpMeasure lam ((Set.Ico (0 : ℝ) 1)ᶜ ∩ Set.Ioi (g ω')) = 0 := by
        have hc : texpMeasure lam (Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
          rw [prob_compl_eq_one_sub measurableSet_Ico, texpMeasure_Ico_zero_one hlam, tsub_self]
        exact measure_mono_null Set.inter_subset_left hc
      conv_rhs => rw [h1]
      rw [measure_union (disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left)
        (measurableSet_Ico.compl.inter measurableSet_Ioi), hnull, add_zero]
    rw [hIoi_eq, ← texpMeasure_real_Ioi hlam (g ω'), Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hlint : μ E = ∫⁻ ω', ENNReal.ofReal (texpTail lam (g ω')) ∂μrest := by
    rw [hμE, hprod]
    exact lintegral_congr_ae hslice_ae
  have htail_nn : ∀ ω', 0 ≤ texpTail lam (g ω') := fun ω' => by
    rw [← texpMeasure_real_Ioi hlam]; exact measureReal_nonneg
  have htail_le1 : ∀ ω', texpTail lam (g ω') ≤ 1 := fun ω' => by
    rw [← texpMeasure_real_Ioi hlam]; simp
  have htail_meas : Measurable (fun ω' => texpTail lam (g ω')) :=
    (measurable_texpTail lam).comp hg_meas
  have hint : Integrable (fun ω' => texpTail lam (g ω')) μrest :=
    Integrable.of_bound htail_meas.aestronglyMeasurable 1 (ae_of_all _ (fun ω' => by
      rw [Real.norm_of_nonneg (htail_nn ω')]; exact htail_le1 ω'))
  rw [Measure.real, hlint, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ htail_nn),
    ENNReal.toReal_ofReal (integral_nonneg htail_nn)]


/-- Sharpness witness for the parameter in `main.tex:964` (`## Formalization Notes`):
for two i.i.d. $\mathrm{Texp}(\lambda)$ draws, $\Pr[|\delta_1 - \delta_2| \ge a] \le
e^{-\lambda a} / (1 - e^{-\lambda})^2$. When $\lambda = 2 + 2s$ (`main.tex:964`), this decays
exponentially in $s$ rather than polynomially in $s$, confirming that the Conroy–Filtser
parameter $\lambda = 2 \ln(2 + 2s)$ is needed for $(O(\beta \log s), \frac{1}{4\beta}, \Delta)$
padding. -/
theorem texp_linear_param_sharpness {lam a : ℝ} (hlam : 1 ≤ lam) (ha0 : 0 < a) :
    let μ := texpPiMeasure 2 lam
    μ.real {ω | a ≤ |ω 0 - ω 1|} ≤ Real.exp (-(lam * a)) / (1 - Real.exp (-lam)) ^ 2 := by
  have hlam0 : 0 < lam := by linarith
  have := isProbabilityMeasure_texpMeasure hlam0
  have := isProbabilityMeasure_texpPiMeasure 2 hlam0
  have hden_pos : 0 < 1 - Real.exp (-lam) := one_sub_exp_neg_pos hlam0
  have hhalf : ∀ i j : Fin 2, i ≠ j →
      (texpPiMeasure 2 lam).real {ω | ω j + a < ω i} ≤
        Real.exp (-(lam * a)) / (2 * (1 - Real.exp (-lam)) ^ 2) := by
    intro i j hij
    -- Use our Fubini threshold lemma for coordinate `i`.
    have hex : ∃ j0 : Fin 1, i.succAbove j0 = j := Fin.exists_succAbove_eq hij.symm
    obtain ⟨j0, hj0⟩ := hex
    let g : (Fin 1 → ℝ) → ℝ := fun ω' => ω' j0 + a
    have hg_meas : Measurable g := (measurable_pi_apply j0).add measurable_const
    have hfub := texpPiMeasure_piFinSuccAbove_threshold hlam0 i g hg_meas
    set E0 : Set (Fin 2 → ℝ) :=
      {ω | (∀ k : Fin 2, ω k ∈ Set.Ico (0 : ℝ) 1) ∧ g (i.removeNth ω) < ω i}
    have hE_eq : (texpPiMeasure 2 lam).real {ω | ω j + a < ω i} =
        (texpPiMeasure 2 lam).real E0 := by
      have hbox1 : texpPiMeasure 2 lam {ω : Fin 2 → ℝ | ∀ k, ω k ∈ Set.Ico (0 : ℝ) 1} = 1 := by
        have : {ω : Fin 2 → ℝ | ∀ k, ω k ∈ Set.Ico (0 : ℝ) 1} =
            Set.univ.pi (fun _ : Fin 2 => Set.Ico (0 : ℝ) 1) := by ext ω; simp
        rw [this, texpPiMeasure, Measure.pi_pi]
        simp [texpMeasure_Ico_zero_one hlam0]
      have hbox_m : MeasurableSet {ω : Fin 2 → ℝ | ∀ k, ω k ∈ Set.Ico (0 : ℝ) 1} := by
        have : {ω : Fin 2 → ℝ | ∀ k, ω k ∈ Set.Ico (0 : ℝ) 1} =
            ⋂ k : Fin 2, (fun ω => ω k) ⁻¹' Set.Ico (0 : ℝ) 1 := by ext ω; simp
        rw [this]
        exact MeasurableSet.iInter (fun k => measurableSet_Ico.preimage (measurable_pi_apply k))
      have hbox_c : texpPiMeasure 2 lam {ω : Fin 2 → ℝ | ∀ k, ω k ∈ Set.Ico (0 : ℝ) 1}ᶜ = 0 := by
        rw [prob_compl_eq_one_sub hbox_m, hbox1, tsub_self]
      have hsymm : {ω : Fin 2 → ℝ | ω j + a < ω i} ∩ {ω | ∀ k, ω k ∈ Set.Ico (0 : ℝ) 1} = E0 := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, E0, g, Fin.removeNth, hj0]
        tauto
      rw [Measure.real, Measure.real]
      congr 1
      have h1 : {ω : Fin 2 → ℝ | ω j + a < ω i} =
          ({ω | ω j + a < ω i} ∩ {ω | ∀ k, ω k ∈ Set.Ico (0 : ℝ) 1}) ∪
          ({ω | ω j + a < ω i} ∩ {ω | ∀ k, ω k ∈ Set.Ico (0 : ℝ) 1}ᶜ) :=
        (Set.inter_union_compl _ _).symm
      have hlt_m : MeasurableSet {ω : Fin 2 → ℝ | ω j + a < ω i} :=
        measurableSet_lt ((measurable_pi_apply j).add measurable_const) (measurable_pi_apply i)
      conv_lhs => rw [h1]
      rw [measure_union (disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right)
        (hlt_m.inter hbox_m.compl),
        measure_mono_null Set.inter_subset_right hbox_c, add_zero, hsymm]
    rw [hE_eq, hfub.2]
    -- Project `texpPiMeasure 1 lam` to `texpMeasure lam` at coordinate `j0`.
    let e1 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hmp1 : MeasurePreserving e1 (texpPiMeasure 1 lam) (texpMeasure lam) :=
      measurePreserving_eval (fun _ : Fin 1 => texpMeasure lam) (0 : Fin 1)
    have hj0_eq : j0 = 0 := Fin.eq_zero j0
    have hint_eq : ∫ ω', texpTail lam (g ω') ∂texpPiMeasure 1 lam =
        ∫ t, texpTail lam (t + a) ∂texpMeasure lam := by
      rw [← hmp1.integral_comp e1.measurableEmbedding (fun t => texpTail lam (t + a))]
      congr 1; ext ω'; simp [g, hj0_eq, e1]
    rw [hint_eq]
    have hIcc_eq : ∫ t, texpTail lam (t + a) ∂texpMeasure lam =
        ∫ t in Set.Icc (0 : ℝ) 1, texpTail lam (t + a) * texpPDF lam t := by
      rw [texpMeasure,
        integral_withDensity_eq_integral_toReal_smul (measurable_texpPDF lam).ennreal_ofReal
        (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
      have hcongr : ∀ t, (ENNReal.ofReal (texpPDF lam t)).toReal • texpTail lam (t + a) =
          Set.indicator (Set.Icc (0 : ℝ) 1) (fun t => texpTail lam (t + a) * texpPDF lam t) t := by
        intro t
        rw [ENNReal.toReal_ofReal (texpPDF_nonneg hlam0 t), smul_eq_mul, mul_comm]
        by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
        · simp [ht]
        · simp [ht, texpPDF]
      simp_rw [hcongr]
      rw [integral_indicator measurableSet_Icc]
    rw [hIcc_eq]
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        texpTail lam (t + a) * texpPDF lam t ≤
          Real.exp (-(lam * a)) / (1 -
            Real.exp (-lam)) ^ 2 * (lam * Real.exp (-(2 * lam * t))) := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 := ht.2
      have hpdf : texpPDF lam t = lam * Real.exp (-(lam * t)) / (1 - Real.exp (-lam)) := by
        unfold texpPDF; exact ite_eq_left_iff.2 (fun h => absurd ht h)
      have htail_le : texpTail lam (t + a) ≤
          Real.exp (-(lam * (t + a))) / (1 - Real.exp (-lam)) := by
        unfold texpTail
        split_ifs with h1 h2
        · linarith
        · exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-lam)]) hden_pos.le
        · exact div_nonneg (Real.exp_pos _).le hden_pos.le
      rw [hpdf]
      have hprod_le := mul_le_mul_of_nonneg_right htail_le
        (div_nonneg (mul_nonneg hlam0.le (Real.exp_pos (-(lam * t))).le) hden_pos.le)
      refine hprod_le.trans (le_of_eq ?_)
      have hexp : Real.exp (-(lam * (t + a))) * Real.exp (-(lam * t)) =
          Real.exp (-(lam * a)) * Real.exp (-(lam * t * 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      field_simp [hden_pos.ne']
      linarith
    have hint_lhs : IntegrableOn (fun t => texpTail lam (t + a) * texpPDF lam t)
        (Set.Icc (0 : ℝ) 1) volume := by
      have hm_tail : Measurable (fun t => texpTail lam (t + a)) :=
        (measurable_texpTail lam).comp (measurable_id.add measurable_const)
      refine IntegrableOn.mono_set (t := Set.Icc 0 1) ?_ Set.Subset.rfl
      refine Integrable.of_bound ((hm_tail.mul (measurable_texpPDF lam)).aestronglyMeasurable)
        (lam / (1 - Real.exp (-lam))) (ae_of_all _ (fun t => ?_))
      have htail_nn : 0 ≤ texpTail lam (t + a) := by
        rw [← texpMeasure_real_Ioi hlam0]; exact measureReal_nonneg
      have htail_le1 : texpTail lam (t + a) ≤ 1 := by
        rw [← texpMeasure_real_Ioi hlam0]; simp
      have hpdf_le : texpPDF lam t ≤ lam / (1 - Real.exp (-lam)) := by
        unfold texpPDF
        split_ifs with ht
        · apply div_le_div_of_nonneg_right _ hden_pos.le
          have hle1 : Real.exp (-(lam * t)) ≤ 1 := by
            rw [Real.exp_le_one_iff]; nlinarith [ht.1]
          nlinarith
        · positivity
      rw [Real.norm_of_nonneg (mul_nonneg htail_nn (texpPDF_nonneg hlam0 t))]
      calc texpTail lam (t + a) * texpPDF lam t ≤ 1 * (lam / (1 - Real.exp (-lam))) :=
            mul_le_mul htail_le1 hpdf_le (texpPDF_nonneg hlam0 t) zero_le_one
        _ = lam / (1 - Real.exp (-lam)) := one_mul _
    have hint_rhs : IntegrableOn (fun t => Real.exp (-(lam * a)) / (1 - Real.exp (-lam)) ^ 2 *
        (lam * Real.exp (-(2 * lam * t)))) (Set.Icc (0 : ℝ) 1) volume := by
      refine ContinuousOn.integrableOn_Icc ?_
      exact (continuous_const.mul (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))).continuousOn
    calc ∫ t in Set.Icc (0 : ℝ) 1, texpTail lam (t + a) * texpPDF lam t
        ≤ ∫ t in Set.Icc (0 : ℝ) 1,
            Real.exp (-(lam * a)) / (1 - Real.exp (-lam)) ^ 2 *
              (lam * Real.exp (-(2 * lam * t))) :=
          setIntegral_mono_on hint_lhs hint_rhs measurableSet_Icc hpt
      _ = Real.exp (-(lam * a)) / (1 - Real.exp (-lam)) ^ 2 *
            ∫ t in Set.Icc (0 : ℝ) 1, lam * Real.exp (-(2 * lam * t)) :=
          integral_const_mul _ _
      _ ≤ Real.exp (-(lam * a)) / (1 - Real.exp (-lam)) ^ 2 * (1 / 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          let F : ℝ → ℝ := fun t => -(1 / 2) * Real.exp (-(2 * lam * t))
          have hdF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
              HasDerivAt F (lam * Real.exp (-(2 * lam * t))) t := by
            intro t _
            have h1 : HasDerivAt (fun u : ℝ => -(2 * lam * u)) (-(2 * lam)) t := by
              have h0 : HasDerivAt (fun u : ℝ => 2 * lam * u) (2 * lam) t := by
                simpa using (hasDerivAt_id t).const_mul (2 * lam)
              exact h0.neg
            have h2 := (h1.exp).const_mul (-(1 / 2 : ℝ))
            convert h2 using 1; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF
            (Continuous.intervalIntegrable (continuous_const.mul
              (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)) 0 1)]
          dsimp only [F]
          have : 0 < Real.exp (-(2 * lam * 1)) := Real.exp_pos _
          simp only [mul_zero, neg_zero, Real.exp_zero]
          linarith
      _ = Real.exp (-(lam * a)) / (2 * (1 - Real.exp (-lam)) ^ 2) := by
          field_simp [hden_pos.ne']
  -- Combine both directions `ω 1 + a < ω 0`, `ω 0 + a < ω 1`, and measure-0 boundary `|ω 0 - ω 1| =
  -- a`.
  have hsub : {ω : Fin 2 → ℝ | a ≤ |ω 0 - ω 1|} ⊆
      ({ω | ω 1 + a < ω 0} ∪ {ω | ω 0 + a < ω 1}) ∪
      ({ω | ω 0 = ω 1 + a} ∪ {ω | ω 1 = ω 0 + a}) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.1 hω with h1 | h2
    · rcases lt_or_eq_of_le h1 with hlt | heq
      · exact Or.inl (Or.inl (by linarith))
      · exact Or.inr (Or.inl (by linarith))
    · rcases lt_or_eq_of_le h2 with hlt | heq
      · exact Or.inl (Or.inr (by linarith))
      · exact Or.inr (Or.inr (by linarith))
  have hzero_eq : ∀ (i j : Fin 2), i ≠ j →
      texpPiMeasure 2 lam {ω | ω i = ω j + a} = 0 := by
    intro i j hij
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) i
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin 2 => texpMeasure lam) i
    have := isProbabilityMeasure_texpPiMeasure 1 hlam0
    set S : Set (Fin 2 → ℝ) := {ω | ω i = ω j + a}
    have hSm : MeasurableSet S :=
      measurableSet_eq_fun (measurable_pi_apply i) ((measurable_pi_apply j).add measurable_const)
    have hμS : texpPiMeasure 2 lam S =
        ((texpMeasure lam).prod (texpPiMeasure 1 lam)) (e.symm ⁻¹' S) := by
      dsimp only [texpPiMeasure]
      rw [← hmp.measure_preimage (hSm.preimage e.symm.measurable).nullMeasurableSet]
      congr 1; ext ω; simp [e]
    rw [hμS, Measure.prod_apply_symm (hSm.preimage e.symm.measurable)]
    obtain ⟨j0, rfl⟩ := Fin.exists_succAbove_eq hij.symm
    have hz : ∀ ω' : Fin 1 → ℝ, texpMeasure lam ((Prod.mk · ω') ⁻¹' (e.symm ⁻¹' S)) = 0 := by
      intro ω'
      have hsub' : (Prod.mk · ω') ⁻¹' (e.symm ⁻¹' S) ⊆ {ω' j0 + a} := by
        intro z hz
        simp only [Set.mem_preimage, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv_apply, S, Set.mem_ofPred_eq, Fin.insertNth_apply_same,
          Fin.insertNth_apply_succAbove, Set.mem_singleton_iff] at hz ⊢
        exact hz
      exact measure_mono_null hsub' (texpMeasure_singleton lam _)
    simp [hz]
  have hnull_eq : (texpPiMeasure 2 lam).real
      ({ω | ω 0 = ω 1 + a} ∪ {ω | ω 1 = ω 0 + a}) = 0 := by
    have h0 : texpPiMeasure 2 lam ({ω | ω 0 = ω 1 + a} ∪ {ω | ω 1 = ω 0 + a}) = 0 :=
      measure_union_null (hzero_eq 0 1 (by decide)) (hzero_eq 1 0 (by decide))
    simp [Measure.real, h0]
  calc (texpPiMeasure 2 lam).real {ω | a ≤ |ω 0 - ω 1|}
      ≤ (texpPiMeasure 2 lam).real (({ω | ω 1 + a < ω 0} ∪ {ω | ω 0 + a < ω 1}) ∪
          ({ω | ω 0 = ω 1 + a} ∪ {ω | ω 1 = ω 0 + a})) := measureReal_mono hsub
    _ ≤ (texpPiMeasure 2 lam).real ({ω | ω 1 + a < ω 0} ∪ {ω | ω 0 + a < ω 1}) +
          (texpPiMeasure 2 lam).real ({ω | ω 0 = ω 1 + a} ∪ {ω | ω 1 = ω 0 + a}) :=
        measureReal_union_le _ _
    _ ≤ (texpPiMeasure 2 lam).real {ω | ω 1 + a < ω 0} +
          (texpPiMeasure 2 lam).real {ω | ω 0 + a < ω 1} + 0 := by
        rw [hnull_eq]; linarith [measureReal_union_le (μ := texpPiMeasure 2 lam)
          {ω | ω 1 + a < ω 0} {ω | ω 0 + a < ω 1}]
    _ ≤ Real.exp (-(lam * a)) / (2 * (1 - Real.exp (-lam)) ^ 2) +
          Real.exp (-(lam * a)) / (2 * (1 - Real.exp (-lam)) ^ 2) + 0 := by
        linarith [hhalf 0 1 (by decide), hhalf 1 0 (by decide)]
    _ = Real.exp (-(lam * a)) / (1 - Real.exp (-lam)) ^ 2 := by
        field_simp [hden_pos.ne']; ring


end Papers.arxiv_2608_22488
