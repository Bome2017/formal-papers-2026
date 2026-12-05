module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Mourrat, Loucas
   Pillaud-Vivien, "Oscillating solutions to the mean-field Langevin descent-ascent flow",
   arXiv:2604.11134, https://arxiv.org/abs/2604.11134. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11134.Defs
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess

import PaperLib.Probability.StochasticCalculus.ItoProcess
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Moment Inequalities, Time-Measure Calculus, and Polynomial-Drift Helpers

Elementary algebraic/Cauchy–Schwarz moment bounds, barrier comparison principles,
`timeMeasure`/`Ioc` integral conversion lemmas, Itô integral expectation bridges, and
polynomial-drift damping estimates supporting the moment propagation and a priori estimates in
Section 3 of Jean-Christophe Mourrat and Loucas Pillaud-Vivien, *Oscillating solutions to the
mean-field Langevin descent-ascent flow* (`arXiv:2604.11134`,
`wasserstein_gda.tex`).

## Main declarations

- `even_pow_nonneg`, `abs_pow_le_one_add_even_pow`, `sq_integral_le_integral_sq`,
  `sq_integral_mul_le`, `integrable_pow_of_even_bound`, `integrable_left_of_sum_even`,
  `integrable_of_liminf_enorm_le`: elementary $L^p$ and Fatou integrability tools.
- `integral_barrier_Ici`: barrier comparison principle via integral upper bounds.
- `integrableOn_Ioc_of_integrable_timeMeasure`, `integrable_timeMeasure_of_integrableOn_Ioc`,
  `continuous_of_integral_Ioc`, `hasDerivWithinAt_of_integral_Ioc`: `timeMeasure` and interval
  integral calculus bridges.
- `brownianIntegrable_of_abs_le`,
  `locallyBrownianIntegrable_of_isStronglyPredictable_ae_continuous`,
  `integrable_and_integral_eq_of_isItoProcess`, `isItoProcess_of_integral_Ioc`,
  `isItoProcess_pow`: Itô process integral expectation and power rules.
- `polyDrift`, `polyPowDrift`, `polyPowDrift_even_damped_le_const`, `polyPowDrift_abs_le`:
  cubic-dissipative drift $b(t) + c(t) Z_t + d(t) Z_t^2 - Z_t^3 / 3$ and its generator bounds.

## Source correspondence

- Equations `(3.1)–(3.6)` and proof machinery for Propositions 3.1–3.2 in Section 3 of
  `wasserstein_gda.tex`.

-/

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2604_11134

public section

/-! ### Elementary moment, Cauchy–Schwarz, and barrier helpers -/

/-- Even powers of real numbers are nonnegative. -/
lemma even_pow_nonneg (m : ℕ) (x : ℝ) : 0 ≤ x ^ (2 * m) := by
  rw [pow_mul']
  exact sq_nonneg (x ^ m)

/-- Lower powers are bounded by `1 + x ^ (2 * m)`. -/
lemma abs_pow_le_one_add_even_pow {r m : ℕ} (hr : r ≤ 2 * m) (x : ℝ) :
    |x| ^ r ≤ 1 + x ^ (2 * m) := by
  have hnonneg : 0 ≤ x ^ (2 * m) := even_pow_nonneg m x
  by_cases hx : |x| ≤ 1
  · calc |x| ^ r ≤ 1 ^ r := pow_le_pow_left₀ (abs_nonneg x) hx r
      _ = 1 := one_pow r
      _ ≤ 1 + x ^ (2 * m) := le_add_of_nonneg_right hnonneg
  · push Not at hx
    have h1 : (1 : ℝ) ≤ |x| := hx.le
    have hev : |x| ^ (2 * m) = x ^ (2 * m) := by
      rw [pow_mul, sq_abs, ← pow_mul]
    calc |x| ^ r ≤ |x| ^ (2 * m) := pow_le_pow_right₀ h1 hr
      _ = x ^ (2 * m) := hev
      _ ≤ 1 + x ^ (2 * m) := by linarith

/-- Jensen's inequality for the square function on a probability space. -/
lemma sq_integral_le_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : Integrable f P) (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  set m : ℝ := ∫ ω, f ω ∂P
  have hnonneg : 0 ≤ ∫ ω, (f ω ^ 2 - 2 * m * f ω + m ^ 2) ∂P :=
    integral_nonneg fun ω ↦ by
      have : f ω ^ 2 - 2 * m * f ω + m ^ 2 = (f ω - m) ^ 2 := by ring
      rw [this]
      exact sq_nonneg _
  rw [integral_add (f := fun ω ↦ f ω ^ 2 - 2 * m * f ω) (g := fun _ ↦ m ^ 2)
      (hf2.sub (hf.const_mul (2 * m))) (integrable_const (m ^ 2)),
    integral_sub (f := fun ω ↦ f ω ^ 2) (g := fun ω ↦ 2 * m * f ω)
      hf2 (hf.const_mul (2 * m)),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hnonneg
  change 0 ≤ (∫ ω, f ω ^ 2 ∂P) - 2 * m * m + m ^ 2 at hnonneg
  linarith

private lemma sq_integral_abs_mul_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f g : Ω → ℝ}
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) (hg2 : Integrable (fun ω ↦ g ω ^ 2) P)
    (hfg : Integrable (fun ω ↦ |f ω| * |g ω|) P) :
    (∫ ω, |f ω| * |g ω| ∂P) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂P) * (∫ ω, g ω ^ 2 ∂P) := by
  set A : ℝ := ∫ ω, f ω ^ 2 ∂P
  set B : ℝ := ∫ ω, |f ω| * |g ω| ∂P
  set C : ℝ := ∫ ω, g ω ^ 2 ∂P
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    have hnn : 0 ≤ ∫ ω, (t ^ 2 * f ω ^ 2 - 2 * t * (|f ω| * |g ω|) + g ω ^ 2) ∂P :=
      integral_nonneg fun ω ↦ by
        have : t ^ 2 * f ω ^ 2 - 2 * t * (|f ω| * |g ω|) + g ω ^ 2 =
            (t * |f ω| - |g ω|) ^ 2 := by
          rw [sub_sq, mul_pow, sq_abs, sq_abs]
          ring
        rw [this]
        exact sq_nonneg _
    rw [integral_add (f := fun ω ↦ t ^ 2 * f ω ^ 2 - 2 * t * (|f ω| * |g ω|))
        (g := fun ω ↦ g ω ^ 2)
        ((hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))) hg2,
      integral_sub (f := fun ω ↦ t ^ 2 * f ω ^ 2) (g := fun ω ↦ 2 * t * (|f ω| * |g ω|))
        (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    linarith
  rcases hA.eq_or_lt with hA0 | hApos
  · rw [← hA0] at hquad
    have hB0 : B ≤ 0 := by
      by_contra hBpos
      push Not at hBpos
      have := hquad ((C + 1) / (2 * B))
      have hmul : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp
      linarith
    have hBnn : 0 ≤ B := integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hBeq : B = 0 := le_antisymm hB0 hBnn
    rw [hBeq, ← hA0]
    simp
  · have h := hquad (B / A)
    have h1 : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by field_simp; ring
    rw [h1] at h
    have h2 : B ^ 2 / A ≤ C := by linarith
    rw [mul_comm]
    exact (div_le_iff₀ hApos).mp h2

/-- Cauchy–Schwarz inequality for integrals on a measure space. -/
lemma sq_integral_mul_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f g : Ω → ℝ}
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) (hg2 : Integrable (fun ω ↦ g ω ^ 2) P)
    (hfg : Integrable (fun ω ↦ f ω * g ω) P) :
    (∫ ω, f ω * g ω ∂P) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂P) * (∫ ω, g ω ^ 2 ∂P) := by
  have habs_int : Integrable (fun ω ↦ |f ω| * |g ω|) P := by
    simpa only [abs_mul] using hfg.abs
  have habs : |∫ ω, f ω * g ω ∂P| ≤ ∫ ω, |f ω| * |g ω| ∂P := by
    simpa only [abs_mul] using abs_integral_le_integral_abs (f := fun ω ↦ f ω * g ω) (μ := P)
  have hsq : (∫ ω, f ω * g ω ∂P) ^ 2 ≤ (∫ ω, |f ω| * |g ω| ∂P) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  exact hsq.trans (sq_integral_abs_mul_le hf2 hg2 habs_int)

/-- Integrability of `f ^ q` for `q ≤ 2 * m` from integrability of `f ^ (2 * m)` on a
probability space. -/
lemma integrable_pow_of_even_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} {m q : ℕ}
    (hq : q ≤ 2 * m) (hf_meas : AEStronglyMeasurable f P)
    (hf2m : Integrable (fun ω ↦ f ω ^ (2 * m)) P) :
    Integrable (fun ω ↦ f ω ^ q) P := by
  refine ((integrable_const (1 : ℝ)).add hf2m).mono' (hf_meas.pow q) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_pow]
  exact abs_pow_le_one_add_even_pow hq (f ω)

/-- Separating a sum of even powers into individual integrability statements. -/
lemma integrable_left_of_sum_even {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f g : Ω → ℝ} {m : ℕ}
    (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P)
    (hfg : Integrable (fun ω ↦ f ω ^ (2 * m) + g ω ^ (2 * m)) P) :
    Integrable (fun ω ↦ f ω ^ (2 * m)) P ∧ Integrable (fun ω ↦ g ω ^ (2 * m)) P := by
  refine ⟨hfg.mono' (hf.pow (2 * m)) (.of_forall fun ω ↦ ?_),
    hfg.mono' (hg.pow (2 * m)) (.of_forall fun ω ↦ ?_)⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (even_pow_nonneg m (f ω))]
    linarith [even_pow_nonneg m (g ω)]
  · rw [Real.norm_eq_abs, abs_of_nonneg (even_pow_nonneg m (g ω))]
    linarith [even_pow_nonneg m (f ω)]

/-- Fatou-type integrability and $L^1$ bound from uniformly bounded nonnegative approximants. -/
lemma integrable_of_liminf_enorm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {fn : ℕ → α → ℝ} {M : ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hfn_meas : ∀ n, Measurable (fn n))
    (hfn_nn : ∀ n x, 0 ≤ fn n x) (hfn_int : ∀ n, Integrable (fn n) μ)
    (hfn_le : ∀ n, ∫ x, fn n x ∂μ ≤ M)
    (hlim : ∀ᵐ x ∂μ, liminf (fun n ↦ ‖fn n x‖ₑ) atTop = ‖f x‖ₑ) :
    Integrable f μ ∧ ∫⁻ x, ‖f x‖ₑ ∂μ ≤ ENNReal.ofReal M := by
  have hlint : ∫⁻ x, ‖f x‖ₑ ∂μ ≤ ENNReal.ofReal M := by
    rw [← lintegral_congr_ae hlim]
    refine (lintegral_liminf_le fun n ↦ (hfn_meas n).eNorm).trans
      (liminf_le_of_le ⟨0, eventually_map.mpr (.of_forall fun _ ↦ OrderBot.bot_le _)⟩
        fun b hb ↦ ?_)
    obtain ⟨n, hn⟩ := hb.exists
    have hconv : ∫⁻ x, ‖fn n x‖ₑ ∂μ = ENNReal.ofReal (∫ x, fn n x ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hfn_int n) (.of_forall (hfn_nn n))]
      exact lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (hfn_nn n x)
    exact hn.trans (hconv ▸ ENNReal.ofReal_le_ofReal (hfn_le n))
  exact ⟨⟨hf_meas, hlint.trans_lt ENNReal.ofReal_lt_top⟩, hlint⟩

/-- Integral barrier comparison on `[0, ∞)`: if `y` is continuous on `[0, ∞)`, `y 0 ≤ B`,
`y t - y s ≤ ∫_{Ioc s t} g`, and `g ≤ 0` almost everywhere when `y > B`, then `y t ≤ B` for all
`t ≥ 0`. -/
lemma integral_barrier_Ici {y g : ℝ → ℝ} {B : ℝ}
    (hy : ContinuousOn y (Ici 0)) (hy0 : y 0 ≤ B)
    (hstep : ∀ s t : ℝ, 0 ≤ s → s ≤ t → y t - y s ≤ ∫ u in Ioc s t, g u)
    (hdec : ∀ᵐ u ∂volume, 0 ≤ u → B < y u → g u ≤ 0) :
    ∀ t : ℝ, 0 ≤ t → y t ≤ B := by
  intro t ht
  by_contra hgt
  push Not at hgt
  let S : Set ℝ := {s ∈ Icc 0 t | y s ≤ B}
  have hS_closed : IsClosed S :=
    (hy.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht⟩, hy0⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  set tstar : ℝ := sSup S
  have htstar : tstar ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
  have hlt : tstar < t := lt_of_le_of_ne htstar.1.2 fun heq ↦ by linarith [heq ▸ htstar.2]
  have hgt_after : ∀ u ∈ Ioc tstar t, B < y u := by
    intro u hu
    by_contra hle
    push Not at hle
    have huS : u ∈ S := ⟨⟨htstar.1.1.trans hu.1.le, hu.2⟩, hle⟩
    exact not_lt_of_ge (le_csSup hS_bdd huS) hu.1
  have hint_le : ∫ u in Ioc tstar t, g u ≤ 0 := by
    refine setIntegral_nonpos_ae measurableSet_Ioc ?_
    filter_upwards [hdec] with u hu_dec hu
    exact hu_dec (htstar.1.1.trans hu.1.le) (hgt_after u hu)
  have hdiff := hstep tstar t htstar.1.1 hlt.le
  linarith [htstar.2]

/-! ### `timeMeasure` and interval-integral calculus bridges -/

/-- Convert `Integrable g (timeMeasure T)` on `ℝ≥0` to `IntegrableOn` on `Ioc (0 : ℝ) T`. -/
lemma integrableOn_Ioc_of_integrable_timeMeasure {g : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hg : Integrable g (timeMeasure T)) :
    IntegrableOn (fun s : ℝ ↦ g s.toNNReal) (Ioc (0 : ℝ) T) := by
  have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hmap_coe : (timeMeasure T).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) T) := by
    rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc, hemb.map_comap,
      Measure.restrict_eq_self_of_ae_mem]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
  have hmap_toNNReal : (volume.restrict (Ioc (0 : ℝ) T)).map Real.toNNReal = timeMeasure T := by
    rw [← hmap_coe, Measure.map_map measurable_real_toNNReal NNReal.continuous_coe.measurable]
    have hid : Real.toNNReal ∘ ((↑) : ℝ≥0 → ℝ) = id := by
      ext s
      simp [Real.toNNReal_coe]
    rw [hid, Measure.map_id]
  have haesm :
      AEStronglyMeasurable (fun s : ℝ ↦ g s.toNNReal) (volume.restrict (Ioc (0 : ℝ) T)) :=
    (hmap_toNNReal ▸ hg.aestronglyMeasurable).comp_measurable measurable_real_toNNReal
  have haesm' : AEStronglyMeasurable (fun s : ℝ ↦ g s.toNNReal)
      ((timeMeasure T).map ((↑) : ℝ≥0 → ℝ)) := hmap_coe ▸ haesm
  refine ⟨haesm, ?_⟩
  have hlint : ∫⁻ s in Ioc (0 : ℝ) T, ‖g s.toNNReal‖ₑ = ∫⁻ s, ‖g s‖ₑ ∂(timeMeasure T) := by
    rw [← hmap_coe, lintegral_map' (haesm'.eNorm) hemb.measurable.aemeasurable]
    refine lintegral_congr fun s ↦ ?_
    simp [Real.toNNReal_coe]
  change ∫⁻ s in Ioc (0 : ℝ) T, ‖g s.toNNReal‖ₑ < ⊤
  rw [hlint]
  exact hg.2

/-- Convert `IntegrableOn` on `Ioc (0 : ℝ) T` to `Integrable g (timeMeasure T)`. -/
lemma integrable_timeMeasure_of_integrableOn_Ioc {g : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hg : IntegrableOn (fun s : ℝ ↦ g s.toNNReal) (Ioc (0 : ℝ) T)) :
    Integrable g (timeMeasure T) := by
  have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hmap_coe : (timeMeasure T).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) T) := by
    rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc, hemb.map_comap,
      Measure.restrict_eq_self_of_ae_mem]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
  have hg' : Integrable (fun s : ℝ ↦ g s.toNNReal) ((timeMeasure T).map ((↑) : ℝ≥0 → ℝ)) :=
    hmap_coe ▸ hg
  simpa only [Function.comp_def, Real.toNNReal_coe] using hemb.integrable_map_iff.mp hg'

/-- A function `F : ℝ≥0 → ℝ` given by an `Ioc` Lebesgue integral is continuous. -/
lemma continuous_of_integral_Ioc {F : ℝ≥0 → ℝ} {h : ℝ → ℝ}
    (hh : ∀ T : ℝ≥0, IntegrableOn h (Ioc (0 : ℝ) T))
    (hF : ∀ t : ℝ≥0, F t = F 0 + ∫ s in Ioc (0 : ℝ) t, h s) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let T : ℝ≥0 := t₀ + 1
  have hIcc : IntegrableOn h (Icc (0 : ℝ) T) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact hh T
  have hcont_Icc : ContinuousOn (fun x : ℝ ↦ F 0 + ∫ s in Icc (0 : ℝ) x, h s) (Icc 0 (T : ℝ)) :=
    continuousOn_const.add (intervalIntegral.continuousOn_primitive_Icc hIcc)
  have hcont_nn : ContinuousOn F (Iic T) := by
    have hcomp : ContinuousOn (fun t : ℝ≥0 ↦ F 0 + ∫ s in Icc (0 : ℝ) (t : ℝ), h s) (Iic T) :=
      hcont_Icc.comp NNReal.continuous_coe.continuousOn fun t ht ↦ ⟨t.coe_nonneg, ht⟩
    refine hcomp.congr fun t _ ↦ ?_
    dsimp only
    rw [hF t, integral_Icc_eq_integral_Ioc]
  exact (hcont_nn.continuousWithinAt (show t₀ ≤ T by simp [T])).continuousAt
    (Iic_mem_nhds (show t₀ < T by simp [T]))

/-- Fundamental theorem of calculus on `[0, ∞)` for primitives of continuous integrands. -/
lemma hasDerivWithinAt_of_integral_Ioc {F : ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ}
    (hg : Continuous g)
    (hF : ∀ t : ℝ≥0, F t = F 0 + ∫ s in Ioc (0 : ℝ) t, g s.toNNReal) (t : ℝ≥0) :
    HasDerivWithinAt (fun x : ℝ ↦ F x.toNNReal) (g t) (Ici 0) t := by
  let gc : ℝ → ℝ := fun s ↦ g s.toNNReal
  have hgc : Continuous gc := hg.comp continuous_real_toNNReal
  let ψ : ℝ → ℝ := fun x ↦ F 0 + ∫ s in (0 : ℝ)..x, gc s
  have hψ : HasDerivAt ψ (gc t) (t : ℝ) :=
    (intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable 0 t)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt).const_add (F 0)
  have hgt : gc t = g t := by simp [gc]
  rw [hgt] at hψ
  refine hψ.hasDerivWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
    (by simp [ψ, hF t, intervalIntegral.integral_of_le t.coe_nonneg, gc])
  have hcoe : ((x.toNNReal : ℝ≥0) : ℝ) = x := Real.coe_toNNReal x hx
  simp only [ψ, hF x.toNNReal, hcoe, intervalIntegral.integral_of_le hx, gc]

/-! ### Itô bridge and polynomial-drift definitions -/

/-- Domination criterion for `BrownianIntegrable`. -/
lemma brownianIntegrable_of_abs_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B K : ℝ≥0 → Ω → ℝ}
    (hB : BrownianIntegrable ℱ P B) (hK_pred : IsStronglyPredictable ℱ K)
    (hle : ∀ t ω, |K t ω| ≤ B t ω) :
    BrownianIntegrable ℱ P K :=
  ⟨hK_pred, fun T ↦ (hB.memLp T).mono (hK_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
    (.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hle p.1 p.2).trans (le_abs_self _))⟩

/-- A strongly predictable process with a.s. continuous paths is `LocallyBrownianIntegrable`. -/
lemma locallyBrownianIntegrable_of_isStronglyPredictable_ae_continuous
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {H : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable ℱ H)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ H t ω)) :
    LocallyBrownianIntegrable ℱ P H := by
  refine ⟨hpred, hcont.mono fun ω hc T ↦ ?_⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  refine MemLp.of_bound hc.stronglyMeasurable.aestronglyMeasurable (max M 0) ?_
  rw [NNReal.comap_volume_restrict_Ioc]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
    (hM t ⟨zero_le, ht.2⟩).trans (le_max_left M 0)

/-- Expectation identity for an Itô process with integrable drift and Brownian-integrable
diffusion. -/
lemma integrable_and_integral_eq_of_isItoProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Z μ σ : ℝ≥0 → Ω → ℝ} (hZ : IsItoProcess ℱ W P Z μ σ)
    (hZ0_int : Integrable (Z 0) P) (t : ℝ≥0)
    (hμ_int : Integrable (Function.uncurry μ) ((timeMeasure t).prod P))
    (hσ_bi : BrownianIntegrable ℱ P σ) :
    Integrable (Z t) P ∧
      ∫ ω, Z t ω ∂P = ∫ ω, Z 0 ω ∂P + ∫ s in Ioc (0 : ℝ) t, (∫ ω, μ s.toNNReal ω ∂P) := by
  have hW := hZ.isFilteredPreBrownian
  have hI_lp := hW.memLp_itoIntegral hZ.ae_continuous_W hσ_bi t
  have hI_int : Integrable (hW.itoIntegral σ t) P := hI_lp.integrable one_le_two
  have hI_zero : ∫ ω, hW.itoIntegral σ t ω ∂P = 0 :=
    hW.integral_itoIntegral_eq_zero hZ.ae_continuous_W hσ_bi t
  have hA_int : Integrable (fun ω ↦ ∫ s, μ s ω ∂(timeMeasure t)) P :=
    hμ_int.integral_prod_right
  have hae : Z t =ᵐ[P] fun ω ↦
      Z 0 ω + (∫ s, μ s ω ∂(timeMeasure t)) + hW.itoIntegral σ t ω := by
    filter_upwards [hZ.eq_indist,
      (hW.localItoIntegral_eq_itoIntegral_indist hZ.ae_continuous_W hσ_bi).ae_eq_eval t]
      with ω hZω hIω
    rw [hZω t, hIω, timeMeasure_def, nnvolume_def]
  have hZt_int : Integrable (Z t) P :=
    ((hZ0_int.add hA_int).add hI_int).congr hae.symm
  refine ⟨hZt_int, ?_⟩
  rw [integral_congr_ae hae,
    integral_add (f := fun ω ↦ Z 0 ω + ∫ s, μ s ω ∂(timeMeasure t))
      (g := hW.itoIntegral σ t) (hZ0_int.add hA_int) hI_int,
    integral_add (f := Z 0) (g := fun ω ↦ ∫ s, μ s ω ∂(timeMeasure t)) hZ0_int hA_int,
    hI_zero, add_zero]
  change ∫ ω, Z 0 ω ∂P + ∫ ω, ∫ s, Function.uncurry μ (s, ω) ∂(timeMeasure t) ∂P =
    ∫ ω, Z 0 ω ∂P + ∫ s in Ioc (0 : ℝ) t, ∫ ω, Function.uncurry μ (s.toNNReal, ω) ∂P
  rw [← integral_prod_symm (Function.uncurry μ) hμ_int,
    integral_prod (Function.uncurry μ) hμ_int,
    integral_timeMeasure_eq_setIntegral t (fun s ↦ ∫ ω, Function.uncurry μ (s, ω) ∂P)]

/-- A deterministic $C^1$ integral primitive is a zero-diffusion Itô process. -/
lemma isItoProcess_of_integral_Ioc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {f g : ℝ≥0 → ℝ} (hg : Continuous g)
    (hf : ∀ t : ℝ≥0, f t = f 0 + ∫ s in Ioc (0 : ℝ) t, g s.toNNReal) :
    IsItoProcess ℱ W P (fun t _ ↦ f t) (fun t _ ↦ g t) 0 := by
  have hint_g (T : ℝ≥0) : IntegrableOn (fun s : ℝ ↦ g s.toNNReal) (Ioc (0 : ℝ) T) :=
    (hg.comp continuous_real_toNNReal).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hf_cont : Continuous f := continuous_of_integral_Ioc hint_g hf
  refine ⟨hW, hcW,
    (hf_cont.measurable.comp ℱ.measurable_fst_predictable).stronglyMeasurable,
    .of_forall fun _ ↦ hf_cont,
    (hg.measurable.comp ℱ.measurable_fst_predictable).stronglyMeasurable,
    .of_forall fun _ T ↦ by
      change Integrable g (nnvolume.restrict (Ioc 0 T))
      rw [nnvolume_def, ← timeMeasure_def]
      exact integrable_timeMeasure_of_integrableOn_Ioc (hint_g T),
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hW.localItoIntegral_zero_indist hcW] with ω h0 t
  simp only [Pi.zero_apply, h0 t, add_zero]
  rw [nnvolume_def, ← timeMeasure_def, integral_timeMeasure_eq_setIntegral t g]
  exact hf t

private lemma deriv_pow_fn (p : ℕ) :
    deriv (fun x : ℝ ↦ x ^ p) = fun x : ℝ ↦ (p : ℝ) * x ^ (p - 1) := by
  ext x
  exact (hasDerivAt_pow p x).deriv

private lemma deriv_deriv_pow_fn {p : ℕ} (hp : 2 ≤ p) :
    deriv (deriv (fun x : ℝ ↦ x ^ p)) =
      fun x : ℝ ↦ (p : ℝ) * ((p - 1 : ℕ) : ℝ) * x ^ (p - 2) := by
  rw [deriv_pow_fn p]
  ext x
  have h := ((hasDerivAt_pow (p - 1) x).const_mul (p : ℝ)).deriv
  have hsub : p - 1 - 1 = p - 2 := by omega
  rw [hsub] at h
  rw [h, mul_assoc]

/-- Itô's formula for $Z_t^p$ ($p \ge 2$) when $Z$ has constant diffusion $\sqrt{2\varepsilon}$. -/
lemma isItoProcess_pow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {Z μ : ℝ≥0 → Ω → ℝ}
    {ε : ℝ} (hε : 0 ≤ ε)
    (hZ : IsItoProcess ℱ W P Z μ (fun _ _ ↦ Real.sqrt (2 * ε)))
    {p : ℕ} (hp : 2 ≤ p) :
    IsItoProcess ℱ W P (fun t ω ↦ Z t ω ^ p)
      (fun t ω ↦ (p : ℝ) * Z t ω ^ (p - 1) * μ t ω +
        ε * (p : ℝ) * ((p - 1 : ℕ) : ℝ) * Z t ω ^ (p - 2))
      (fun t ω ↦ (p : ℝ) * Z t ω ^ (p - 1) * Real.sqrt (2 * ε)) := by
  have hF : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ p) :=
    (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow p
  have hcomp := hZ.comp_contDiff hF
  have hd1 := deriv_pow_fn p
  have hd2 := deriv_deriv_pow_fn hp
  have hsq : Real.sqrt (2 * ε) ^ 2 = 2 * ε := Real.sq_sqrt (by positivity)
  have hμ_eq : (fun t ω ↦ deriv (fun x : ℝ ↦ x ^ p) (Z t ω) * μ t ω +
      (1 / 2) * deriv (deriv (fun x : ℝ ↦ x ^ p)) (Z t ω) *
        ((fun (_ : ℝ≥0) (_ : Ω) ↦ Real.sqrt (2 * ε)) t ω) ^ 2) =
      fun t ω ↦ (p : ℝ) * Z t ω ^ (p - 1) * μ t ω +
        ε * (p : ℝ) * ((p - 1 : ℕ) : ℝ) * Z t ω ^ (p - 2) := by
    ext t ω
    dsimp only
    rw [hd2, hd1, hsq]
    ring
  have hσ_eq : (fun t ω ↦ deriv (fun x : ℝ ↦ x ^ p) (Z t ω) *
      (fun (_ : ℝ≥0) (_ : Ω) ↦ Real.sqrt (2 * ε)) t ω) =
      fun t ω ↦ (p : ℝ) * Z t ω ^ (p - 1) * Real.sqrt (2 * ε) := by
    ext t ω
    dsimp only
    rw [hd1]
  rwa [hμ_eq, hσ_eq] at hcomp

/-- Cubic-dissipative polynomial drift $b(t) + c(t) Z_t + d(t) Z_t^2 - Z_t^3 / 3$. -/
@[expose] noncomputable def polyDrift {Ω : Type*} (b c d : ℝ≥0 → ℝ)
    (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  b t + c t * Z t ω + d t * Z t ω ^ 2 - Z t ω ^ 3 / 3

/-- Itô drift generator of $Z_t^p$ under `polyDrift b c d Z` and diffusion $\sqrt{2\varepsilon}$. -/
@[expose] noncomputable def polyPowDrift {Ω : Type*} (b c d : ℝ≥0 → ℝ) (ε : ℝ) (p : ℕ)
    (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (p : ℝ) * Z t ω ^ (p - 1) * polyDrift b c d Z t ω +
    ε * (p : ℝ) * ((p - 1 : ℕ) : ℝ) * Z t ω ^ (p - 2)

@[simp]
lemma polyDrift_apply {Ω : Type*} (b c d : ℝ≥0 → ℝ) (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    polyDrift b c d Z t ω = b t + c t * Z t ω + d t * Z t ω ^ 2 - Z t ω ^ 3 / 3 := rfl

@[simp]
lemma polyPowDrift_apply {Ω : Type*} (b c d : ℝ≥0 → ℝ) (ε : ℝ) (p : ℕ)
    (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    polyPowDrift b c d ε p Z t ω =
      (p : ℝ) * Z t ω ^ (p - 1) * polyDrift b c d Z t ω +
        ε * (p : ℝ) * ((p - 1 : ℕ) : ℝ) * Z t ω ^ (p - 2) := rfl

/-! ### Damping bounds and product-measure integrability helpers -/

/-- Damping upper bound for the even-power generator plus $(m / 3) z^{2m + 2}$. -/
lemma polyPowDrift_even_damped_le_const {m : ℕ} (hm : 1 ≤ m) {B ε : ℝ}
    (hB : 1 ≤ B) (hε0 : 0 ≤ ε) (hεB : ε ≤ B) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ b c d : ℝ, |b| ≤ B → |c| ≤ B → |d| ≤ B → ∀ z : ℝ,
      (2 * m : ℝ) * z ^ (2 * m - 1) * (b + c * z + d * z ^ 2 - z ^ 3 / 3) +
        ε * (2 * m : ℝ) * ((2 * m - 1 : ℕ) : ℝ) * z ^ (2 * m - 2) +
        ((m : ℝ) / 3) * z ^ (2 * m + 2) ≤ C₀ := by
  let R₀ : ℝ := 24 * B * (2 * (m : ℝ) + 1)
  have hR₀ : 1 ≤ R₀ := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp [R₀]; nlinarith
  let C₀ : ℝ := (2 * (m : ℝ)) * B * (R₀ ^ (2 * m + 1) + R₀ ^ (2 * m) + R₀ ^ (2 * m - 1)) +
    B * (2 * (m : ℝ)) * ((2 * m - 1 : ℕ) : ℝ) * R₀ ^ (2 * m - 2)
  have hC₀_nn : 0 ≤ C₀ := by positivity
  refine ⟨C₀, hC₀_nn, fun b c d hb hc hd z ↦ ?_⟩
  have hdecomp :
      (2 * (m : ℝ)) * z ^ (2 * m - 1) * (b + c * z + d * z ^ 2 - z ^ 3 / 3) +
        ε * (2 * (m : ℝ)) * ((2 * m - 1 : ℕ) : ℝ) * z ^ (2 * m - 2) +
        ((m : ℝ) / 3) * z ^ (2 * m + 2) =
      (2 * (m : ℝ)) * b * z ^ (2 * m - 1) + (2 * (m : ℝ)) * c * z ^ (2 * m) +
        (2 * (m : ℝ)) * d * z ^ (2 * m + 1) +
        ε * (2 * (m : ℝ)) * ((2 * m - 1 : ℕ) : ℝ) * z ^ (2 * m - 2) -
        ((m : ℝ) / 3) * z ^ (2 * m + 2) := by
    have hp1 : z ^ (2 * m - 1) * z = z ^ (2 * m) := by
      conv_rhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_add, pow_one]
    have hp2 : z ^ (2 * m - 1) * z ^ 2 = z ^ (2 * m + 1) := by
      conv_rhs => rw [show 2 * m + 1 = (2 * m - 1) + 2 by omega, pow_add]
    have hp3 : z ^ (2 * m - 1) * z ^ 3 = z ^ (2 * m + 2) := by
      conv_rhs => rw [show 2 * m + 2 = (2 * m - 1) + 3 by omega, pow_add]
    calc _ = (2 * (m : ℝ)) * b * z ^ (2 * m - 1) +
          (2 * (m : ℝ)) * c * (z ^ (2 * m - 1) * z) +
          (2 * (m : ℝ)) * d * (z ^ (2 * m - 1) * z ^ 2) +
          ε * (2 * (m : ℝ)) * ((2 * m - 1 : ℕ) : ℝ) * z ^ (2 * m - 2) -
          (2 * (m : ℝ)) / 3 * (z ^ (2 * m - 1) * z ^ 3) +
          ((m : ℝ) / 3) * z ^ (2 * m + 2) := by ring
      _ = _ := by rw [hp1, hp2, hp3]; ring
  rw [hdecomp]
  by_cases hz : |z| ≤ R₀
  · have hsm {a : ℝ} (ha : |a| ≤ B) (q : ℕ) :
        (2 * (m : ℝ)) * a * z ^ q ≤ (2 * (m : ℝ)) * B * R₀ ^ q := by
      calc (2 * (m : ℝ)) * a * z ^ q ≤ |(2 * (m : ℝ)) * a * z ^ q| := le_abs_self _
        _ = (2 * (m : ℝ)) * |a| * |z| ^ q := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_pow]
        _ ≤ (2 * (m : ℝ)) * B * R₀ ^ q := by gcongr
    have he1 : ε * (2 * (m : ℝ)) * ((2 * m - 1 : ℕ) : ℝ) * z ^ (2 * m - 2) ≤
        B * (2 * (m : ℝ)) * ((2 * m - 1 : ℕ) : ℝ) * R₀ ^ (2 * m - 2) := by
      calc _ ≤ |ε * (2 * (m : ℝ)) * ((2 * m - 1 : ℕ) : ℝ) * z ^ (2 * m - 2)| := le_abs_self _
        _ = ε * (2 * (m : ℝ)) * ((2 * m - 1 : ℕ) : ℝ) * |z| ^ (2 * m - 2) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hε0,
              abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_pow]
        _ ≤ _ := by gcongr
    have hsub : 0 ≤ ((m : ℝ) / 3) * z ^ (2 * m + 2) := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega]
      exact mul_nonneg (by positivity) (even_pow_nonneg (m + 1) z)
    have hb1 := hsm hb (2 * m - 1)
    have hc1 := hsm hc (2 * m)
    have hd1 := hsm hd (2 * m + 1)
    dsimp [C₀]; linarith
  · push Not at hz
    have hz1 : (1 : ℝ) ≤ |z| := hR₀.trans hz.le
    have hlead_abs : z ^ (2 * m + 2) = |z| ^ (2 * m + 2) := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, ← sq_abs, ← pow_mul]
    have h24B : 24 * B ≤ |z| := by
      have hm1 : (1 : ℝ) ≤ 2 * (m : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ m by positivity]
      exact (by dsimp [R₀]; nlinarith : 24 * B ≤ R₀).trans hz.le
    have hlg {a : ℝ} (ha : |a| ≤ B) {q : ℕ} (hq : q ≤ 2 * m + 1) :
        (2 * (m : ℝ)) * a * z ^ q ≤ (m : ℝ) / 12 * |z| ^ (2 * m + 2) := by
      have hpow : 24 * B * |z| ^ (2 * m + 1) ≤ |z| ^ (2 * m + 2) := by
        calc 24 * B * |z| ^ (2 * m + 1) ≤ |z| * |z| ^ (2 * m + 1) := by gcongr
          _ = |z| ^ (2 * m + 2) := by rw [← pow_succ']
      calc (2 * (m : ℝ)) * a * z ^ q ≤ (2 * (m : ℝ)) * |a| * |z| ^ q := by
            refine (le_abs_self _).trans_eq ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_pow]
        _ ≤ (2 * (m : ℝ)) * B * |z| ^ (2 * m + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity))
              (pow_le_pow_right₀ hz1 hq) (by positivity) (by positivity)
        _ ≤ (m : ℝ) / 12 * |z| ^ (2 * m + 2) := by nlinarith [show (0 : ℝ) ≤ m by positivity]
    have he1 : ε * (2 * (m : ℝ)) * ((2 * m - 1 : ℕ) : ℝ) * z ^ (2 * m - 2) ≤
        (m : ℝ) / 12 * |z| ^ (2 * m + 2) := by
      have hm_le : ((2 * m - 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) + 1 := by
        exact_mod_cast (by omega : 2 * m - 1 ≤ 2 * m + 1)
      have hR_mul : R₀ * |z| ^ (2 * m - 2) ≤ |z| ^ (2 * m + 2) := by
        calc R₀ * |z| ^ (2 * m - 2) ≤ |z| * |z| ^ (2 * m - 2) := by gcongr
          _ = |z| ^ (2 * m - 2 + 1) := by rw [← pow_succ']
          _ ≤ |z| ^ (2 * m + 2) := pow_le_pow_right₀ hz1 (by omega)
      calc _ ≤ ε * (2 * (m : ℝ)) * ((2 * m - 1 : ℕ) : ℝ) * |z| ^ (2 * m - 2) := by
            refine (le_abs_self _).trans_eq ?_
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hε0,
              abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_pow]
        _ ≤ B * (2 * (m : ℝ)) * (2 * (m : ℝ) + 1) * |z| ^ (2 * m - 2) := by gcongr
        _ = ((m : ℝ) / 12) * (R₀ * |z| ^ (2 * m - 2)) := by dsimp [R₀]; ring
        _ ≤ _ := by gcongr
    have hb1 := hlg hb (q := 2 * m - 1) (by omega)
    have hc1 := hlg hc (q := 2 * m) (by omega)
    have hd1 := hlg hd (q := 2 * m + 1) (by omega)
    rw [hlead_abs]
    linarith

/-- Growth bound for `polyPowDrift` in terms of `1 + |z| ^ (p + 2)`. -/
lemma polyPowDrift_abs_le {p : ℕ} (hp : 2 ≤ p) {B b c d ε : ℝ}
    (hB : 0 ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) (hd : |d| ≤ B)
    (hε0 : 0 ≤ ε) (hεB : ε ≤ B) (z : ℝ) :
    |(p : ℝ) * z ^ (p - 1) * (b + c * z + d * z ^ 2 - z ^ 3 / 3) +
      ε * (p : ℝ) * ((p - 1 : ℕ) : ℝ) * z ^ (p - 2)| ≤
      ((p : ℝ) * (3 * B + 1) + B * (p : ℝ) * ((p - 1 : ℕ) : ℝ)) * (1 + |z| ^ (p + 2)) := by
  have hpow_le {q : ℕ} (hq : q ≤ p + 2) : |z| ^ q ≤ 1 + |z| ^ (p + 2) := by
    by_cases hz : |z| ≤ 1
    · exact (pow_le_one₀ (abs_nonneg z) hz).trans (by linarith [pow_nonneg (abs_nonneg z) (p + 2)])
    · push Not at hz
      exact (pow_le_pow_right₀ hz.le hq).trans (by linarith)
  have hpoly : |b + c * z + d * z ^ 2 - z ^ 3 / 3| ≤
      B + B * |z| + B * |z| ^ 2 + |z| ^ 3 := by
    calc |b + c * z + d * z ^ 2 - z ^ 3 / 3|
      _ ≤ |b + c * z + d * z ^ 2| + |z ^ 3 / 3| := abs_sub _ _
      _ ≤ |b + c * z| + |d * z ^ 2| + |z ^ 3 / 3| := by gcongr; exact abs_add_le _ _
      _ ≤ |b| + |c * z| + |d * z ^ 2| + |z ^ 3 / 3| := by gcongr; exact abs_add_le _ _
      _ = |b| + |c| * |z| + |d| * |z| ^ 2 + |z| ^ 3 / 3 := by
          rw [abs_mul, abs_mul, abs_pow, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ B + B * |z| + B * |z| ^ 2 + |z| ^ 3 := by
          have : |z| ^ 3 / 3 ≤ |z| ^ 3 := by linarith [pow_nonneg (abs_nonneg z) 3]
          gcongr
  have hterm1 : |(p : ℝ) * z ^ (p - 1) * (b + c * z + d * z ^ 2 - z ^ 3 / 3)| ≤
      (p : ℝ) * (3 * B + 1) * (1 + |z| ^ (p + 2)) := by
    have hp1 : |z| ^ (p - 1) * |z| = |z| ^ p := by
      conv_rhs => rw [show p = (p - 1) + 1 by omega, pow_add, pow_one]
    have hp2 : |z| ^ (p - 1) * |z| ^ 2 = |z| ^ (p + 1) := by
      conv_rhs => rw [show p + 1 = (p - 1) + 2 by omega, pow_add]
    have hp3 : |z| ^ (p - 1) * |z| ^ 3 = |z| ^ (p + 2) := by
      conv_rhs => rw [show p + 2 = (p - 1) + 3 by omega, pow_add]
    have h0 := hpow_le (by omega : p - 1 ≤ p + 2)
    have h1 := hpow_le (by omega : p ≤ p + 2)
    have h2 := hpow_le (by omega : p + 1 ≤ p + 2)
    have h3 := hpow_le (le_rfl : p + 2 ≤ p + 2)
    calc |(p : ℝ) * z ^ (p - 1) * (b + c * z + d * z ^ 2 - z ^ 3 / 3)|
      _ = (p : ℝ) * |z| ^ (p - 1) * |b + c * z + d * z ^ 2 - z ^ 3 / 3| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_pow]
      _ ≤ (p : ℝ) * |z| ^ (p - 1) * (B + B * |z| + B * |z| ^ 2 + |z| ^ 3) := by gcongr
      _ = (p : ℝ) * (B * |z| ^ (p - 1) + B * (|z| ^ (p - 1) * |z|) +
          B * (|z| ^ (p - 1) * |z| ^ 2) + (|z| ^ (p - 1) * |z| ^ 3)) := by ring
      _ = (p : ℝ) * (B * |z| ^ (p - 1) + B * |z| ^ p + B * |z| ^ (p + 1) + |z| ^ (p + 2)) := by
          rw [hp1, hp2, hp3]
      _ ≤ (p : ℝ) * (B * (1 + |z| ^ (p + 2)) + B * (1 + |z| ^ (p + 2)) +
          B * (1 + |z| ^ (p + 2)) + (1 + |z| ^ (p + 2))) := by gcongr
      _ = (p : ℝ) * (3 * B + 1) * (1 + |z| ^ (p + 2)) := by ring
  have hterm2 : |ε * (p : ℝ) * ((p - 1 : ℕ) : ℝ) * z ^ (p - 2)| ≤
      B * (p : ℝ) * ((p - 1 : ℕ) : ℝ) * (1 + |z| ^ (p + 2)) := by
    have h5 := hpow_le (by omega : p - 2 ≤ p + 2)
    calc |ε * (p : ℝ) * ((p - 1 : ℕ) : ℝ) * z ^ (p - 2)|
      _ = ε * (p : ℝ) * ((p - 1 : ℕ) : ℝ) * |z| ^ (p - 2) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hε0,
            abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_pow]
      _ ≤ B * (p : ℝ) * ((p - 1 : ℕ) : ℝ) * (1 + |z| ^ (p + 2)) := by gcongr
  calc |(p : ℝ) * z ^ (p - 1) * (b + c * z + d * z ^ 2 - z ^ 3 / 3) +
        ε * (p : ℝ) * ((p - 1 : ℕ) : ℝ) * z ^ (p - 2)|
    _ ≤ |(p : ℝ) * z ^ (p - 1) * (b + c * z + d * z ^ 2 - z ^ 3 / 3)| +
        |ε * (p : ℝ) * ((p - 1 : ℕ) : ℝ) * z ^ (p - 2)| := abs_add_le _ _
    _ ≤ (p : ℝ) * (3 * B + 1) * (1 + |z| ^ (p + 2)) +
        B * (p : ℝ) * ((p - 1 : ℕ) : ℝ) * (1 + |z| ^ (p + 2)) := add_le_add hterm1 hterm2
    _ = ((p : ℝ) * (3 * B + 1) + B * (p : ℝ) * ((p - 1 : ℕ) : ℝ)) * (1 + |z| ^ (p + 2)) := by
        ring

/-- Product-measure `Integrable` from `BrownianIntegrable`. -/
lemma integrable_of_brownianIntegrable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : BrownianIntegrable ℱ P B) (u : ℝ≥0) :
    Integrable (Function.uncurry B) ((timeMeasure u).prod P) := by
  simpa only [NNReal.comap_volume_restrict_Ioc, timeMeasure_def] using
    (hB.memLp u).integrable one_le_two

/-- Simultaneous uniform bound on `[0, T]` for three continuous coefficient functions `b, c, d`
and scalar `ε`. -/
lemma exists_bound_three_continuous {b c d : ℝ≥0 → ℝ}
    (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) (ε : ℝ) (T : ℝ≥0) :
    ∃ B : ℝ, 1 ≤ B ∧ ε ≤ B ∧ ∀ t ≤ T, |b t| ≤ B ∧ |c t| ≤ B ∧ |d t| ≤ B := by
  obtain ⟨Bb, hBb⟩ :=
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn hb.continuousOn
  obtain ⟨Bc, hBc⟩ :=
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨Bd, hBd⟩ :=
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn hd.continuousOn
  refine ⟨max 1 (max ε (max Bb (max Bc Bd))), le_max_left 1 _,
    (le_max_left ε _).trans (le_max_right 1 _), fun t ht ↦ ⟨?_, ?_, ?_⟩⟩
  · exact le_trans (by simpa [Real.norm_eq_abs] using hBb t ⟨zero_le, ht⟩)
      ((le_max_left Bb _).trans ((le_max_right ε _).trans (le_max_right 1 _)))
  · exact le_trans (by simpa [Real.norm_eq_abs] using hBc t ⟨zero_le, ht⟩)
      ((le_max_left Bc _).trans ((le_max_right Bb _).trans
        ((le_max_right ε _).trans (le_max_right 1 _))))
  · exact le_trans (by simpa [Real.norm_eq_abs] using hBd t ⟨zero_le, ht⟩)
      ((le_max_right Bc _).trans ((le_max_right Bb _).trans
        ((le_max_right ε _).trans (le_max_right 1 _))))

end

end Papers.arxiv_2604_11134
