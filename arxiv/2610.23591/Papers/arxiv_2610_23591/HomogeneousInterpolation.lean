module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Nikov, Leonardo Tolomeo, "Gaussian
   measures under the Navier-Stokes and heat flows are mutually singular", arXiv:2610.23591,
   https://arxiv.org/abs/2610.23591. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23591.HomogSobolevMihlin

import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.MeanInequalities
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Homogeneous Sobolev Complex and Hilbert Interpolation

This module formalizes the interpolation inequality (`\label{lem:basics}` (ii)) from Section 2.1
of Niko Nikov and
Leonardo Tolomeo, *"Gaussian measures under the Navier-Stokes and heat flows are mutually
singular"*, `arXiv:2610.23591`, under standard Lean axioms:

1. **Full $\dot{W}^{s, p}(\mathbb{T}^d)$ Stein complex interpolation** (`1 < p, p₁, p₂ < ∞`,
   `0 ≤ θ ≤ 1`, `s = θ s₁ + (1 - θ) s₂`, `1/p = θ/p₁ + (1 - θ)/p₂`):
   `homogWspNorm_interpolation`, proved via duality against simple functions on $\mathbb{T}^d$,
   Hadamard's three-lines theorem with Gaussian damping $\mathrm{e}^{z^2 - \theta^2}$, and the
   $L^p(\mathbb{T}^d)$ imaginary-power Mihlin--Hörmander bound `eLpNorm_torusTrigPoly_imagPow_le`.
2. **Constant-$1$ Hilbert-space interpolation on $\dot{H}^s(\mathbb{T}^d)$** (`p = p₁ = p₂ = 2`):
   `Hdot.norm_interpolation_le`, `Hdot.norm_interpolation_embed_le`, and
   `Hdot.norm_sq_midpoint_le`.

## Main declarations

* `homogWspNorm_interpolation`: full complex interpolation for homogeneous periodic Sobolev norms
  $\|f\|_{\dot{W}^{s, p}(\mathbb{T}^d)} \le C \|f\|_{\dot{W}^{s_1, p_1}}^\theta
  \|f\|_{\dot{W}^{s_2, p_2}}^{1 - \theta}$ (`\label{lem:basics}` (ii)).
* `Hdot.norm_interpolation_le`, `Hdot.norm_interpolation_embed_le`, `Hdot.norm_sq_midpoint_le`:
  sharp constant-$1$ Fourier-Hölder interpolation inequalities on $\dot{H}^s(\mathbb{T}^d)$ and
  explicit midpoint form $\|u\|_{\dot{H}^{s+s'}}^2 \le \|u\|_{\dot{H}^s} \|u\|_{\dot{H}^{s+2s'}}$.

## Source correspondence

* `draft_34_submission.tex` (`arXiv:2610.23591`):
  Section 2.1 (`\label{subsec:basic est}`, Lemma `\label{lem:basics}` (ii), lines 430–440).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_23591

open MeasureTheory Complex UnitAddTorus Filter
open scoped Real InnerProductSpace ComplexConjugate Topology ENNReal NNReal ContDiff

/-! ### 1. Stein Complex Interpolation for `homogWspNorm` (`\label{lem:basics}` (ii)) -/

private theorem eLpNorm_euclidean_le_sum' {d : ℕ} {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) {F : Torus d → EuclideanSpace ℝ ι} (hF : Continuous F) :
    eLpNorm F p (volume : Measure (Torus d)) ≤
      ∑ i : ι, eLpNorm (fun z ↦ (F z i : ℂ)) p (volume : Measure (Torus d)) := by
  calc eLpNorm F p (volume : Measure (Torus d))
      ≤ eLpNorm (∑ i : ι, fun z : Torus d ↦ ‖F z i‖) p (volume : Measure (Torus d)) := by
        refine eLpNorm_mono_eNorm hF.aestronglyMeasurable fun z ↦ eNorm_le_iff_norm_le.mpr ?_
        rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg (F z i)),
          EuclideanSpace.norm_eq]
        exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
          Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _⟩
    _ ≤ ∑ i : ι, eLpNorm (fun z : Torus d ↦ ‖F z i‖) p (volume : Measure (Torus d)) :=
        eLpNorm_sum_le hp1
    _ = ∑ i : ι, eLpNorm (fun z : Torus d ↦ (F z i : ℂ)) p (volume : Measure (Torus d)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        let pi_cont := ((EuclideanSpace.proj i : StrongDual ℝ _).continuous).comp hF
        have hci : Continuous (fun z : Torus d ↦ (F z i : ℂ)) :=
          Complex.continuous_ofReal.comp pi_cont
        exact le_antisymm
          (eLpNorm_mono_eNorm pi_cont.norm.aestronglyMeasurable fun _ ↦
            eNorm_le_iff_norm_le.mpr (by simp))
          (eLpNorm_mono_eNorm hci.aestronglyMeasurable fun _ ↦
            eNorm_le_iff_norm_le.mpr (by simp))

private theorem eLpNorm_coord_le' {d : ℕ} {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    {F : Torus d → EuclideanSpace ℝ ι} (hF : Continuous F) (i : ι) :
    eLpNorm (fun z ↦ (F z i : ℂ)) p (volume : Measure (Torus d)) ≤
      eLpNorm F p (volume : Measure (Torus d)) := by
  have hci : Continuous (fun z : Torus d ↦ (F z i : ℂ)) :=
    Complex.continuous_ofReal.comp (((EuclideanSpace.proj i : StrongDual ℝ _).continuous).comp hF)
  refine eLpNorm_mono_eNorm hci.aestronglyMeasurable fun z ↦ eNorm_le_iff_norm_le.mpr ?_
  simpa [Complex.norm_real] using PiLp.norm_apply_le (F z) i

private def fracPowPoly {d : ℕ} (r : ℝ) (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) : Torus d → ℂ :=
  UnitAddTorus.torusTrigPoly S fun n ↦
    (if n = 0 then 0 else (((freqSq n : ℝ) ^ (r / 2) : ℝ) : ℂ)) * c n

private theorem continuous_fracPowPoly {d : ℕ} (r : ℝ) (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) : Continuous (fracPowPoly r S c) :=
  UnitAddTorus.continuous_torusTrigPoly S _

private def fracPowPolyC {d : ℕ} (w : ℂ) (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (z : Torus d) : ℂ :=
  ∑ n ∈ S, ((if n = 0 then (0 : ℂ) else (freqSq n : ℂ) ^ (w / 2)) * c n) * mFourier n z

private theorem fracPowPolyC_eq_ofReal {d : ℕ} (r : ℝ) (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (z : Torus d) :
    fracPowPolyC (r : ℂ) S c z = fracPowPoly r S c z := by
  simp only [fracPowPolyC, fracPowPoly, UnitAddTorus.torusTrigPoly_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have hpos : 0 < (freqSq n : ℝ) := Nat.cast_pos.mpr (freqSq_pos_iff.mpr hn)
    rw [show (freqSq n : ℂ) = ((freqSq n : ℝ) : ℂ) by simp,
      show (r : ℂ) / 2 = ((r / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hpos.le (r / 2)]

private theorem fracPowPolyC_split_line {d : ℕ} (r τ : ℝ) (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (hc0 : c 0 = 0) :
    fracPowPolyC ((r : ℂ) + I * (τ : ℂ)) S c =
      UnitAddTorus.torusTrigPoly S
        (fun n ↦ (if n = 0 then 0 else (freqSq n : ℂ) ^ (I * ((τ / 2 : ℝ) : ℂ))) *
          ((if n = 0 then 0 else (((freqSq n : ℝ) ^ (r / 2) : ℝ) : ℂ)) * c n)) := by
  ext z
  simp only [fracPowPolyC, UnitAddTorus.torusTrigPoly_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp [hc0]
  · simp only [hn, ↓reduceIte]
    have hne : (freqSq n : ℂ) ≠ 0 := by exact_mod_cast (freqSq_pos_iff.mpr hn).ne'
    have hpos : 0 < (freqSq n : ℝ) := Nat.cast_pos.mpr (freqSq_pos_iff.mpr hn)
    have hadd : ((r : ℂ) + I * (τ : ℂ)) / 2 = I * ((τ / 2 : ℝ) : ℂ) + ((r / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hadd, Complex.cpow_add _ _ hne]
    rw [show (freqSq n : ℂ) = ((freqSq n : ℝ) : ℂ) by simp,
      ← Complex.ofReal_cpow hpos.le (r / 2)]
    simp only [Complex.ofReal_natCast]; ring

private def powSignC (w c : ℂ) : ℂ :=
  c / (‖c‖ : ℂ) * cexp (w * (Real.log ‖c‖ : ℂ))

private theorem powSignC_one (c : ℂ) : powSignC 1 c = c := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [powSignC]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    rw [powSignC, one_mul, ← Complex.ofReal_exp, Real.exp_log hpos,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]

private theorem powSignC_zero_right (w : ℂ) : powSignC w 0 = 0 := by simp [powSignC]

private theorem norm_powSignC_le (w c : ℂ) : ‖powSignC w c‖ ≤ ‖c‖ ^ w.re := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [powSignC_zero_right, Real.rpow_nonneg]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    rw [powSignC, norm_mul, norm_div, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, div_self hpos.ne', one_mul, Real.rpow_def_of_pos hpos]
    simp [mul_comm]

private theorem norm_powSignC_le_exp (w c : ℂ) :
    ‖powSignC w c‖ ≤ Real.exp (|w.re| * |Real.log ‖c‖|) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [powSignC_zero_right]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    rw [powSignC, norm_mul, norm_div, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, div_self hpos.ne', one_mul]
    gcongr
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact (le_abs_self _).trans (abs_mul _ _).le

private def slopeT (a₀ a₁ θ : ℝ) : ℝ := (a₁ - a₀) / ((1 - θ) * a₀ + θ * a₁)

private def expoT (a₀ a₁ θ : ℝ) (z : ℂ) : ℂ := 1 + (z - θ) * (slopeT a₀ a₁ θ : ℂ)

private theorem re_expoT (a₀ a₁ θ : ℝ) (z : ℂ) :
    (expoT a₀ a₁ θ z).re = 1 + (z.re - θ) * slopeT a₀ a₁ θ := by simp [expoT]

private theorem expoT_self (a₀ a₁ θ : ℝ) : expoT a₀ a₁ θ θ = 1 := by simp [expoT]

private theorem re_expoT_mul {a₀ a₁ θ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (z : ℂ) :
    (expoT a₀ a₁ θ z).re * ((1 - θ) * a₀ + θ * a₁) = (1 - z.re) * a₀ + z.re * a₁ := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  rw [re_expoT, slopeT]
  rcases eq_or_ne ((1 - θ) * a₀ + θ * a₁) 0 with ha | ha
  · obtain ⟨rfl, rfl⟩ : a₀ = 0 ∧ a₁ = 0 := by
      constructor <;> nlinarith [mul_nonneg (sub_pos.mpr hθ1).le ha₀, mul_nonneg hθ0.le ha₁]
    simp
  · rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ ha]; ring

private theorem re_expoT_nonneg {a₀ a₁ θ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ} (hz : z.re ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (expoT a₀ a₁ θ z).re := by
  have h := re_expoT_mul ha₀ ha₁ hθ z
  obtain ⟨hθ0, hθ1⟩ := hθ
  have ha : 0 ≤ (1 - θ) * a₀ + θ * a₁ := by have := sub_pos.mpr hθ1; positivity
  rcases ha.eq_or_lt with ha | ha
  · obtain ⟨rfl, rfl⟩ : a₀ = 0 ∧ a₁ = 0 := by
      constructor <;> nlinarith [mul_nonneg (sub_pos.mpr hθ1).le ha₀, mul_nonneg hθ0.le ha₁]
    simp [re_expoT, slopeT]
  · have : 0 ≤ (1 - z.re) * a₀ + z.re * a₁ := by
      have := hz.1; have := sub_nonneg.mpr hz.2; positivity
    nlinarith

private theorem abs_re_expoT_le {a₀ a₁ θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z.re ∈ Set.Icc (0 : ℝ) 1) : |(expoT a₀ a₁ θ z).re| ≤ 1 + |slopeT a₀ a₁ θ| := by
  rw [re_expoT]
  have h1 : |z.re - θ| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1, hθ.2], by linarith [hz.2, hθ.1]⟩
  calc _ ≤ |(1 : ℝ)| + |(z.re - θ) * slopeT a₀ a₁ θ| := abs_add_le _ _
    _ ≤ 1 + 1 * |slopeT a₀ a₁ θ| := by rw [abs_one, abs_mul]; gcongr
    _ = _ := by ring

private theorem norm_powSignC_expoT_le {a₀ a₁ θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z.re ∈ Set.Icc (0 : ℝ) 1) (c : ℂ) :
    ‖powSignC (expoT a₀ a₁ θ z) c‖ ≤ Real.exp ((1 + |slopeT a₀ a₁ θ|) * |Real.log ‖c‖|) :=
  (norm_powSignC_le_exp _ _).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (abs_re_expoT_le hθ hz) (abs_nonneg _)))

private noncomputable def fiberIndTorus {d : ℕ} (u : SimpleFunc (Torus d) ℂ) (c : ℂ) :
    SimpleFunc (Torus d) ℂ :=
  (SimpleFunc.const (Torus d) (1 : ℂ)).restrict (u ⁻¹' {c})

private theorem map_apply_eq_sum_torus {d : ℕ} (u : SimpleFunc (Torus d) ℂ) (ψ : ℂ → ℂ)
    (x : Torus d) :
    u.map ψ x = ∑ c ∈ u.range, ψ c * fiberIndTorus u c x := by
  rw [SimpleFunc.map_apply]
  have heq : ψ (u x) = ∑ c ∈ u.range, (fun a ↦ ψ a * fiberIndTorus u a x) c := by
    rw [Finset.sum_eq_single (u x)]
    · simp [fiberIndTorus, SimpleFunc.restrict_apply _ (u.measurableSet_fiber (u x))]
    · intro c _ hcu
      simp [fiberIndTorus, SimpleFunc.restrict_apply _ (u.measurableSet_fiber c),
        Set.indicator_of_notMem, hcu.symm]
    · intro hx; exact (hx (SimpleFunc.mem_range_self u x)).elim
  exact heq

private theorem ofReal_re_expoT_mul_inv {s₀ s₁ s : ℝ≥0∞} (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹) {z : ℂ}
    (hz : z.re ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (expoT (s₀⁻¹).toReal (s₁⁻¹).toReal θ z).re * s⁻¹ =
      ENNReal.ofReal (1 - z.re) * s₀⁻¹ + ENNReal.ofReal z.re * s₁⁻¹ := by
  have h₀ : s₀⁻¹ ≠ (∞ : ℝ≥0∞) := ENNReal.inv_ne_top.mpr hs₀
  have h₁ : s₁⁻¹ ≠ (∞ : ℝ≥0∞) := ENNReal.inv_ne_top.mpr hs₁
  have hz1 : 0 ≤ 1 - z.re := sub_nonneg.mpr hz.2
  have hre := re_expoT_mul (ENNReal.toReal_nonneg (a := s₀⁻¹))
    (ENNReal.toReal_nonneg (a := s₁⁻¹)) hθ z
  have hnn := re_expoT_nonneg (ENNReal.toReal_nonneg (a := s₀⁻¹))
    (ENNReal.toReal_nonneg (a := s₁⁻¹)) hθ hz
  have h0 : (0 : ℝ) ≤ (s₀⁻¹).toReal := ENNReal.toReal_nonneg
  have h1 : (0 : ℝ) ≤ (s₁⁻¹).toReal := ENNReal.toReal_nonneg
  rw [TauCeti.inv_eq_ofReal_of_inv_eq hs₀ hs₁ (Set.Ioo_subset_Icc_self hθ) hs,
    ← ENNReal.ofReal_mul hnn, hre,
    ENNReal.ofReal_add (mul_nonneg hz1 h0) (mul_nonneg hz.1 h1),
    ENNReal.ofReal_mul hz1, ENNReal.ofReal_mul hz.1, ENNReal.ofReal_toReal h₀,
    ENNReal.ofReal_toReal h₁]

private theorem eLpNorm_map_powSignC_le_one {d : ℕ} (u : SimpleFunc (Torus d) ℂ)
    {s t : ℝ≥0∞} {w : ℂ} (hw : 0 ≤ w.re) (ht : t⁻¹ = ENNReal.ofReal w.re * s⁻¹)
    (hu : eLpNorm u s (volume : Measure (Torus d)) ≤ 1) :
    eLpNorm (u.map (powSignC w)) t (volume : Measure (Torus d)) ≤ 1 :=
  (TauCeti.eLpNorm_le_eLpNorm_rpow hw (u.map _).aestronglyMeasurable ht
    (ae_of_all _ fun x ↦ norm_powSignC_le w (u x))).trans (ENNReal.rpow_le_one hu hw)

private theorem eLpNorm_map_powSignC_expoT_le_one_zero {d : ℕ} (u : SimpleFunc (Torus d) ℂ)
    {s₀ s₁ s : ℝ≥0∞} (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹)
    (hu : eLpNorm u s (volume : Measure (Torus d)) ≤ 1) {z : ℂ} (hz : z.re = 0) :
    eLpNorm (u.map (powSignC (expoT (s₀⁻¹).toReal (s₁⁻¹).toReal θ z))) s₀
      (volume : Measure (Torus d)) ≤ 1 := by
  have hz' : z.re ∈ Set.Icc (0 : ℝ) 1 := by simp [hz]
  refine eLpNorm_map_powSignC_le_one u (re_expoT_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    hθ hz') ?_ hu
  rw [ofReal_re_expoT_mul_inv hs₀ hs₁ hθ hs hz', hz]; simp

private theorem eLpNorm_map_powSignC_expoT_le_one_one {d : ℕ} (u : SimpleFunc (Torus d) ℂ)
    {s₀ s₁ s : ℝ≥0∞} (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹)
    (hu : eLpNorm u s (volume : Measure (Torus d)) ≤ 1) {z : ℂ} (hz : z.re = 1) :
    eLpNorm (u.map (powSignC (expoT (s₀⁻¹).toReal (s₁⁻¹).toReal θ z))) s₁
      (volume : Measure (Torus d)) ≤ 1 := by
  have hz' : z.re ∈ Set.Icc (0 : ℝ) 1 := by simp [hz]
  refine eLpNorm_map_powSignC_le_one u (re_expoT_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    hθ hz') ?_ hu
  rw [ofReal_re_expoT_mul_inv hs₀ hs₁ hθ hs hz', hz]; simp

private theorem damp_exp_mul_poly_bound (d : ℕ) (θ σ : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (z : ℂ), z.re ∈ Set.Icc (0 : ℝ) 1 →
      ‖cexp (z ^ 2 - (θ : ℂ) ^ 2)‖ * (1 + |σ * z.im|) ^ (d + 1) ≤ B := by
  let L : ℕ := d + 1
  let B : ℝ := Real.exp 1 * 2 ^ L * (1 + |σ| ^ L * (2 * (L.factorial : ℝ)))
  have hB_pos : 0 < B := by positivity
  refine ⟨B, hB_pos, fun z hz ↦ ?_⟩
  have hre : (z ^ 2 - (θ : ℂ) ^ 2).re ≤ 1 + -(z.im ^ 2) := by
    simp only [Complex.sub_re, sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    have hz1 : z.re * z.re ≤ 1 := by nlinarith [hz.1, hz.2]
    have hθ0 : 0 ≤ θ * θ := mul_self_nonneg θ
    linarith
  have hexp_bd : ‖cexp (z ^ 2 - (θ : ℂ) ^ 2)‖ ≤ Real.exp 1 * Real.exp (-(z.im ^ 2)) := by
    rw [Complex.norm_exp]
    calc Real.exp (z ^ 2 - (θ : ℂ) ^ 2).re
        ≤ Real.exp (1 + -(z.im ^ 2)) := Real.exp_le_exp.mpr hre
      _ = Real.exp 1 * Real.exp (-(z.im ^ 2)) := Real.exp_add 1 (-(z.im ^ 2))
  have hpoly_bd : (1 + |σ * z.im|) ^ L ≤ 2 ^ L * (1 + |σ| ^ L * |z.im| ^ L) := by
    have h1 : (1 + |σ * z.im|) ^ L ≤ (2 * max 1 |σ * z.im|) ^ L := by
      refine pow_le_pow_left₀ (by positivity) ?_ L
      have := le_max_left (1 : ℝ) |σ * z.im|
      have := le_max_right (1 : ℝ) |σ * z.im|
      linarith
    have h2 : (max 1 |σ * z.im|) ^ L ≤ 1 + |σ * z.im| ^ L := by
      rcases le_total 1 |σ * z.im| with h | h
      · rw [max_eq_right h]; linarith [zero_le_one' ℝ]
      · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (abs_nonneg (σ * z.im)) L]
    calc (1 + |σ * z.im|) ^ L
        ≤ (2 * max 1 |σ * z.im|) ^ L := h1
      _ = 2 ^ L * (max 1 |σ * z.im|) ^ L := mul_pow ..
      _ ≤ 2 ^ L * (1 + |σ * z.im| ^ L) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 ^ L * (1 + |σ| ^ L * |z.im| ^ L) := by rw [abs_mul, mul_pow]
  have him_bd : Real.exp (-(z.im ^ 2)) * |z.im| ^ L ≤ 2 * (L.factorial : ℝ) := by
    have hpow : (z.im ^ 2) ^ L / (L.factorial : ℝ) ≤ Real.exp (z.im ^ 2) :=
      Real.pow_div_factorial_le_exp (z.im ^ 2) (sq_nonneg _) L
    have h1 : |z.im| ^ L ≤ 1 + |z.im| ^ (2 * L) := by
      rcases le_total |z.im| 1 with h | h
      · have : |z.im| ^ L ≤ 1 := pow_le_one₀ (abs_nonneg _) h
        linarith [pow_nonneg (abs_nonneg z.im) (2 * L)]
      · have : |z.im| ^ L ≤ |z.im| ^ (2 * L) := pow_le_pow_right₀ h (by omega)
        linarith [zero_le_one' ℝ]
    have h2 : |z.im| ^ (2 * L) = (z.im ^ 2) ^ L := by
      rw [← sq_abs z.im, ← pow_mul, mul_comm 2 L]
    have hfac : |z.im| ^ (2 * L) ≤ (L.factorial : ℝ) * Real.exp (z.im ^ 2) := by
      rw [h2]
      have hfac0 : (0 : ℝ) < (L.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos L)
      nlinarith [(div_le_iff₀ hfac0).mp hpow]
    have hsum_bd : Real.exp (-(z.im ^ 2)) * |z.im| ^ L ≤ Real.exp (-(z.im ^ 2)) * 1 +
        Real.exp (-(z.im ^ 2)) * ((L.factorial : ℝ) * Real.exp (z.im ^ 2)) := by
      have hexp_nn : 0 ≤ Real.exp (-(z.im ^ 2)) := (Real.exp_pos _).le
      calc Real.exp (-(z.im ^ 2)) * |z.im| ^ L
          ≤ Real.exp (-(z.im ^ 2)) * (1 + |z.im| ^ (2 * L)) := mul_le_mul_of_nonneg_left h1 hexp_nn
        _ = Real.exp (-(z.im ^ 2)) * 1 + Real.exp (-(z.im ^ 2)) * |z.im| ^ (2 * L) := by ring
        _ ≤ Real.exp (-(z.im ^ 2)) * 1 +
              Real.exp (-(z.im ^ 2)) * ((L.factorial : ℝ) * Real.exp (z.im ^ 2)) := by
            gcongr
    have hle1 : Real.exp (-(z.im ^ 2)) * 1 ≤ 1 := by
      rw [mul_one]; exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z.im])
    have hcancel : Real.exp (-(z.im ^ 2)) * ((L.factorial : ℝ) * Real.exp (z.im ^ 2)) =
        (L.factorial : ℝ) := by
      rw [mul_left_comm, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]
    have h1_le_fac : (1 : ℝ) ≤ (L.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos L)
    calc Real.exp (-(z.im ^ 2)) * |z.im| ^ L
        ≤ Real.exp (-(z.im ^ 2)) * 1 +
            Real.exp (-(z.im ^ 2)) * ((L.factorial : ℝ) * Real.exp (z.im ^ 2)) := hsum_bd
      _ ≤ 1 + (L.factorial : ℝ) := by rw [hcancel]; linarith [hle1]
      _ ≤ 2 * (L.factorial : ℝ) := by linarith
  have hexp_im_le1 : Real.exp (-(z.im ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z.im])
  calc ‖cexp (z ^ 2 - (θ : ℂ) ^ 2)‖ * (1 + |σ * z.im|) ^ L
      ≤ (Real.exp 1 * Real.exp (-(z.im ^ 2))) * (2 ^ L * (1 + |σ| ^ L * |z.im| ^ L)) :=
        mul_le_mul hexp_bd hpoly_bd (by positivity) (by positivity)
    _ = Real.exp 1 * 2 ^ L *
          (Real.exp (-(z.im ^ 2)) + |σ| ^ L * (Real.exp (-(z.im ^ 2)) * |z.im| ^ L)) := by ring
    _ ≤ Real.exp 1 * 2 ^ L * (1 + |σ| ^ L * (2 * (L.factorial : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add hexp_im_le1
          (mul_le_mul_of_nonneg_left him_bd (by positivity))) (by positivity)

private theorem damp_exp_bd_line (d : ℕ) (θ σ C : ℝ) (hC : 0 < C) :
    ∃ M : ℝ, 0 < M ∧ ∀ (z : ℂ), z.re ∈ Set.Icc (0 : ℝ) 1 →
      ‖cexp (z ^ 2 - (θ : ℂ) ^ 2)‖ * (C * (1 + |σ * z.im|) ^ (d + 1)) ≤ M := by
  obtain ⟨B, hB_pos, hB⟩ := damp_exp_mul_poly_bound d θ σ
  refine ⟨C * B, mul_pos hC hB_pos, fun z hz ↦ ?_⟩
  calc ‖cexp (z ^ 2 - (θ : ℂ) ^ 2)‖ * (C * (1 + |σ * z.im|) ^ (d + 1))
      = C * (‖cexp (z ^ 2 - (θ : ℂ) ^ 2)‖ * (1 + |σ * z.im|) ^ (d + 1)) := by ring
    _ ≤ C * B := mul_le_mul_of_nonneg_left (hB z hz) hC.le

private theorem fracPowPoly_hadamard_pairing {d : ℕ} (hd : 1 ≤ d) {p p₀ p₁ : ℝ≥0∞}
    (hp₀ : 1 < p₀) (hp₀_top : p₀ ≠ (∞ : ℝ≥0∞))
    (hp₁ : 1 < p₁) (hp₁_top : p₁ ≠ (∞ : ℝ≥0∞))
    {θ s₀ s₁ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    ∃ M : ℝ, 0 < M ∧ ∀ (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ), c 0 = 0 →
      ∀ (g : SimpleFunc (Torus d) ℂ),
        eLpNorm g p.conjExponent (volume : Measure (Torus d)) ≤ 1 →
        ‖∫ x : Torus d, fracPowPoly ((1 - θ) * s₀ + θ * s₁) S c x * g x‖ ≤
          M * (eLpNorm (fracPowPoly s₀ S c) p₀ (volume : Measure (Torus d))).toReal ^ (1 - θ) *
          (eLpNorm (fracPowPoly s₁ S c) p₁ (volume : Measure (Torus d))).toReal ^ θ := by
  have hp0_ge : 1 ≤ p₀ := hp₀.le
  have hp1_ge : 1 ≤ p₁ := hp₁.le
  have hθ_cc : θ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hθ
  have hp_ge : 1 ≤ p := TauCeti.one_le_of_inv_eq hp0_ge hp1_ge hθ_cc hp_eq
  have _hqc := ENNReal.HolderConjugate.conjExponent hp_ge
  have hq0c := ENNReal.HolderConjugate.conjExponent hp₀.le
  have hq1c := ENNReal.HolderConjugate.conjExponent hp₁.le
  have hq_inv := TauCeti.inv_conjExponent_eq_of_inv_eq hp0_ge hp1_ge hθ_cc hp_eq
  have hq0_ne : p₀.conjExponent ≠ 0 := hq0c.symm.ne_zero
  have hq1_ne : p₁.conjExponent ≠ 0 := hq1c.symm.ne_zero
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := eLpNorm_torusTrigPoly_imagPow_le hd hp₀ hp₀_top
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := eLpNorm_torusTrigPoly_imagPow_le hd hp₁ hp₁_top
  let Ctot : ℝ := max C₀ C₁
  have hCtot_pos : 0 < Ctot := lt_of_lt_of_le hC₀_pos (le_max_left _ _)
  obtain ⟨M, hM_pos, hM⟩ := damp_exp_bd_line d θ (s₁ - s₀) Ctot hCtot_pos
  refine ⟨M, hM_pos, fun S c hc0 g hg ↦ ?_⟩
  let Q : ℂ → ℂ := expoT (p₀.conjExponent⁻¹).toReal (p₁.conjExponent⁻¹).toReal θ
  let pairInt : (Fin d → ℤ) → ℂ → ℂ := fun n a ↦
    ∫ x : Torus d, mFourier n x * fiberIndTorus g a x
  let wExp : ℂ → ℂ := fun z ↦ (1 - z) * (s₀ : ℂ) + z * (s₁ : ℂ)
  let Φ : ℂ → ℂ := fun z ↦ cexp (z ^ 2 - (θ : ℂ) ^ 2) *
    ∑ n ∈ S, ∑ a ∈ g.range,
      ((if n = 0 then (0 : ℂ) else (freqSq n : ℂ) ^ (wExp z / 2)) * c n) *
        powSignC (Q z) a * pairInt n a
  have hint_term : ∀ n ∈ S, ∀ a ∈ g.range,
      Integrable (fun x : Torus d ↦ mFourier n x * fiberIndTorus g a x) := fun n _ a _ ↦ by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun x ↦ ?_)
    · exact ((mFourier n).continuous.aestronglyMeasurable).mul
        (fiberIndTorus g a).aestronglyMeasurable
    · rw [norm_mul]
      have hm1 : ‖mFourier n x‖ ≤ 1 :=
        (ContinuousMap.norm_coe_le_norm (mFourier n) x).trans_eq UnitAddTorus.mFourier_norm
      have hf1 : ‖fiberIndTorus g a x‖ ≤ 1 := by
        simp only [fiberIndTorus, SimpleFunc.restrict_apply _ (g.measurableSet_fiber a),
          SimpleFunc.coe_const, Set.indicator]
        split_ifs <;> simp
      exact (mul_le_mul hm1 hf1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hΦ_eq : ∀ z : ℂ, Φ z =
      cexp (z ^ 2 - (θ : ℂ) ^ 2) *
        ∫ x : Torus d, fracPowPolyC (wExp z) S c x * g.map (powSignC (Q z)) x := by
    intro z
    have hpt : (fun x : Torus d ↦ fracPowPolyC (wExp z) S c x * g.map (powSignC (Q z)) x) =
        fun x ↦ ∑ n ∈ S, ∑ a ∈ g.range,
          (((if n = 0 then (0 : ℂ) else (freqSq n : ℂ) ^ (wExp z / 2)) * c n) *
            powSignC (Q z) a) * (mFourier n x * fiberIndTorus g a x) := by
      funext x
      rw [fracPowPolyC, map_apply_eq_sum_torus, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    have hint_outer : ∀ n ∈ S, Integrable (fun x : Torus d ↦ ∑ a ∈ g.range,
        (((if n = 0 then (0 : ℂ) else (freqSq n : ℂ) ^ (wExp z / 2)) * c n) *
          powSignC (Q z) a) * (mFourier n x * fiberIndTorus g a x)) := fun n hn ↦
      integrable_finsetSum g.range fun a ha ↦ (hint_term n hn a ha).const_mul _
    have hint_inner : ∀ n ∈ S, ∀ a ∈ g.range,
        Integrable (fun x : Torus d ↦
          (((if n = 0 then (0 : ℂ) else (freqSq n : ℂ) ^ (wExp z / 2)) * c n) *
            powSignC (Q z) a) * (mFourier n x * fiberIndTorus g a x)) := fun n hn a ha ↦
      (hint_term n hn a ha).const_mul _
    rw [hpt, integral_finsetSum S hint_outer]
    dsimp only [Φ]
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [integral_finsetSum g.range (hint_inner n hn)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_const_mul, mul_assoc]
  have hdiff : Differentiable ℂ Φ := by
    refine (Differentiable.cexp (by fun_prop)).mul ?_
    refine Differentiable.fun_sum fun n _ ↦ ?_
    refine Differentiable.fun_sum fun a _ ↦ ?_
    have h1 : Differentiable ℂ (fun z : ℂ ↦
        (if n = 0 then (0 : ℂ) else (freqSq n : ℂ) ^ (wExp z / 2)) * c n) := by
      refine Differentiable.mul ?_ (differentiable_const _)
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        have hne : (freqSq n : ℂ) ≠ 0 := by exact_mod_cast (freqSq_pos_iff.mpr hn).ne'
        have hw : Differentiable ℂ (fun z : ℂ ↦ wExp z / 2) := by
          have hw0 : Differentiable ℂ wExp := by
            change Differentiable ℂ fun z : ℂ ↦ (1 - z) * (s₀ : ℂ) + z * (s₁ : ℂ)
            have h0 : Differentiable ℂ fun z : ℂ ↦ (1 - z) * (s₀ : ℂ) :=
              ((differentiable_const _).sub differentiable_id).mul (differentiable_const _)
            exact h0.add (differentiable_id.mul (differentiable_const _))
          exact hw0.div_const 2
        exact Differentiable.const_cpow hw (Or.inl hne)
    have h2 : Differentiable ℂ (fun z : ℂ ↦ powSignC (Q z) a) := by
      refine (differentiable_const _).mul (Differentiable.cexp ?_)
      have hQ : Differentiable ℂ Q := by
        change Differentiable ℂ fun z : ℂ ↦
          1 + (z - θ) * (slopeT (p₀.conjExponent⁻¹).toReal (p₁.conjExponent⁻¹).toReal θ : ℂ)
        exact (differentiable_const _).add
          (((differentiable_id).sub (differentiable_const _)).mul (differentiable_const _))
      exact hQ.mul (differentiable_const _)
    exact (h1.mul h2).mul (differentiable_const _)
  have hbdd : BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    let bound_n (n : Fin d → ℤ) : ℝ :=
      if n = 0 then 0
      else max ((freqSq n : ℝ) ^ (s₀ / 2)) ((freqSq n : ℝ) ^ (s₁ / 2)) * ‖c n‖
    let Bsum : ℝ := Real.exp 1 * ∑ n ∈ S, ∑ a ∈ g.range,
      bound_n n *
        Real.exp ((1 + |slopeT (p₀.conjExponent⁻¹).toReal (p₁.conjExponent⁻¹).toReal θ|) *
          |Real.log ‖a‖|) * ‖pairInt n a‖
    refine ⟨Bsum, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz_cc : z.re ∈ Set.Icc (0 : ℝ) 1 := hz
    have hexp_z : ‖cexp (z ^ 2 - (θ : ℂ) ^ 2)‖ ≤ Real.exp 1 := by
      rw [Complex.norm_exp, Real.exp_le_exp]
      simp only [Complex.sub_re, sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
      have hz1 : z.re * z.re ≤ 1 := by nlinarith [hz_cc.1, hz_cc.2]
      nlinarith [mul_self_nonneg θ, mul_self_nonneg z.im]
    have hcoeff_z (n : Fin d → ℤ) :
        ‖(if n = 0 then (0 : ℂ) else (freqSq n : ℂ) ^ (wExp z / 2)) * c n‖ ≤ bound_n n := by
      by_cases hn : n = 0
      · simp [bound_n, hn]
      · simp only [bound_n, hn, ↓reduceIte, norm_mul]
        have hpos : 0 < (freqSq n : ℝ) := Nat.cast_pos.mpr (freqSq_pos_iff.mpr hn)
        have h1_le : (1 : ℝ) ≤ (freqSq n : ℝ) := Nat.one_le_cast.mpr (one_le_freqSq_iff.mpr hn)
        have hwre : (wExp z / 2).re = (1 - z.re) * (s₀ / 2) + z.re * (s₁ / 2) := by
          simp only [wExp, Complex.div_re, Complex.re_ofNat, Complex.im_ofNat,
            Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero]
          norm_num; ring
        rw [show (freqSq n : ℂ) = ((freqSq n : ℝ) : ℂ) by simp,
          Complex.norm_cpow_eq_rpow_re_of_pos hpos, hwre]
        have hr_le : (1 - z.re) * (s₀ / 2) + z.re * (s₁ / 2) ≤ max (s₀ / 2) (s₁ / 2) := by
          have hz0 : 0 ≤ z.re := hz_cc.1
          have hz1 : 0 ≤ 1 - z.re := sub_nonneg.mpr hz_cc.2
          calc (1 - z.re) * (s₀ / 2) + z.re * (s₁ / 2)
              ≤ (1 - z.re) * max (s₀ / 2) (s₁ / 2) + z.re * max (s₀ / 2) (s₁ / 2) :=
                add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hz1)
                  (mul_le_mul_of_nonneg_left (le_max_right _ _) hz0)
            _ = max (s₀ / 2) (s₁ / 2) := by ring
        have hrpow_le : (freqSq n : ℝ) ^ ((1 - z.re) * (s₀ / 2) + z.re * (s₁ / 2)) ≤
            max ((freqSq n : ℝ) ^ (s₀ / 2)) ((freqSq n : ℝ) ^ (s₁ / 2)) := by
          refine (Real.rpow_le_rpow_of_exponent_le h1_le hr_le).trans ?_
          rcases le_total (s₀ / 2) (s₁ / 2) with hle | hle
          · rw [max_eq_right hle]; exact le_max_right _ _
          · rw [max_eq_left hle]; exact le_max_left _ _
        exact mul_le_mul_of_nonneg_right hrpow_le (norm_nonneg _)
    simp only [Function.comp_apply, Φ, norm_mul]
    calc ‖cexp (z ^ 2 - (θ : ℂ) ^ 2)‖ *
          ‖∑ n ∈ S, ∑ a ∈ g.range,
            ((if n = 0 then (0 : ℂ) else (freqSq n : ℂ) ^ (wExp z / 2)) * c n) *
              powSignC (Q z) a * pairInt n a‖
        ≤ Real.exp 1 * ∑ n ∈ S, ∑ a ∈ g.range,
            ‖((if n = 0 then (0 : ℂ) else (freqSq n : ℂ) ^ (wExp z / 2)) * c n) *
              powSignC (Q z) a * pairInt n a‖ :=
          mul_le_mul hexp_z
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ norm_sum_le _ _))
            (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ Bsum := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦
            Finset.sum_le_sum fun a _ ↦ ?_) (Real.exp_pos _).le
          rw [norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hcoeff_z n) (norm_powSignC_expoT_le hθ hz_cc a) (norm_nonneg _)
              (by simp only [bound_n]; split_ifs <;> positivity))
            (norm_nonneg _)
  have hline (r : ℝ) (p' : ℝ≥0∞) (hp' : 1 < p') (_hp'_top : p' ≠ (∞ : ℝ≥0∞))
      (hC' : ∀ (τ : ℝ) (S' : Finset (Fin d → ℤ)) (c' : (Fin d → ℤ) → ℂ), c' 0 = 0 →
        eLpNorm (UnitAddTorus.torusTrigPoly S'
          (fun k ↦ (if k = 0 then 0 else (freqSq k : ℂ) ^ (I * ((τ / 2 : ℝ) : ℂ))) * c' k))
          p' (volume : Measure (Torus d)) ≤
          ENNReal.ofReal (Ctot * (1 + |τ|) ^ (d + 1)) *
            eLpNorm (UnitAddTorus.torusTrigPoly S' c') p' (volume : Measure (Torus d)))
      (z : ℂ) (hz_cc : z.re ∈ Set.Icc (0 : ℝ) 1) (hre_w : (wExp z).re = r)
      (hg_line : eLpNorm (g.map (powSignC (Q z)))
          p'.conjExponent (volume : Measure (Torus d)) ≤ 1) :
      ‖Φ z‖ ≤ M * (eLpNorm (fracPowPoly r S c) p' (volume : Measure (Torus d))).toReal := by
    have _hp'c := ENNReal.HolderConjugate.conjExponent hp'.le
    have hτ : wExp z = (r : ℂ) + I * ((wExp z).im : ℂ) := by
      apply Complex.ext
      · simp [hre_w]
      · simp
    have hM_z := hM z hz_cc
    have him_eq : (wExp z).im = (s₁ - s₀) * z.im := by
      simp only [wExp, Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hΦ_eq z, norm_mul]
    have hhol : ‖∫ x : Torus d, fracPowPolyC (wExp z) S c x * g.map (powSignC (Q z)) x‖ ≤
        Ctot * (1 + |(s₁ - s₀) * z.im|) ^ (d + 1) *
          (eLpNorm (fracPowPoly r S c) p' (volume : Measure (Torus d))).toReal := by
      have hen : ‖∫ x : Torus d, fracPowPolyC (wExp z) S c x * g.map (powSignC (Q z)) x‖ₑ ≤
          ENNReal.ofReal (Ctot * (1 + |(s₁ - s₀) * z.im|) ^ (d + 1)) *
            eLpNorm (fracPowPoly r S c) p' (volume : Measure (Torus d)) := by
        calc ‖∫ x : Torus d, fracPowPolyC (wExp z) S c x * g.map (powSignC (Q z)) x‖ₑ
            ≤ eLpNorm (fracPowPolyC (wExp z) S c) p' (volume : Measure (Torus d)) *
                eLpNorm (g.map (powSignC (Q z))) p'.conjExponent (volume : Measure (Torus d)) :=
              TauCeti.enorm_integral_mul_le
          _ ≤ eLpNorm (fracPowPolyC (wExp z) S c) p' (volume : Measure (Torus d)) * 1 := by
              gcongr
          _ = eLpNorm (fracPowPolyC (wExp z) S c) p' (volume : Measure (Torus d)) := mul_one _
          _ ≤ ENNReal.ofReal (Ctot * (1 + |(s₁ - s₀) * z.im|) ^ (d + 1)) *
                eLpNorm (fracPowPoly r S c) p' (volume : Measure (Torus d)) := by
              rw [hτ, fracPowPolyC_split_line r (wExp z).im S c hc0, him_eq]
              refine hC' ((s₁ - s₀) * z.im) S _ ?_
              simp [hc0]
      have hfin : eLpNorm (fracPowPoly r S c) p' (volume : Measure (Torus d)) ≠ (∞ : ℝ≥0∞) :=
        ((continuous_fracPowPoly r S c).memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top.ne
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hen
      rwa [toReal_eNorm, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ Ctot * (1 + |(s₁ - s₀) * z.im|) ^ (d + 1))]
        at htr
    calc ‖cexp (z ^ 2 - (θ : ℂ) ^ 2)‖ *
          ‖∫ x : Torus d, fracPowPolyC (wExp z) S c x * g.map (powSignC (Q z)) x‖
        ≤ ‖cexp (z ^ 2 - (θ : ℂ) ^ 2)‖ *
            (Ctot * (1 + |(s₁ - s₀) * z.im|) ^ (d + 1) *
              (eLpNorm (fracPowPoly r S c) p' (volume : Measure (Torus d))).toReal) :=
          mul_le_mul_of_nonneg_left hhol (norm_nonneg _)
      _ = (‖cexp (z ^ 2 - (θ : ℂ) ^ 2)‖ * (Ctot * (1 + |(s₁ - s₀) * z.im|) ^ (d + 1))) *
            (eLpNorm (fracPowPoly r S c) p' (volume : Measure (Torus d))).toReal := by ring
      _ ≤ M * (eLpNorm (fracPowPoly r S c) p' (volume : Measure (Torus d))).toReal :=
          mul_le_mul_of_nonneg_right hM_z ENNReal.toReal_nonneg
  have hb₀ : ∀ z ∈ re ⁻¹' {(0 : ℝ)},
      ‖Φ z‖ ≤ M * (eLpNorm (fracPowPoly s₀ S c) p₀ (volume : Measure (Torus d))).toReal := by
    intro z hz
    have hz0 : z.re = 0 := hz
    refine hline s₀ p₀ hp₀ hp₀_top (fun τ S' c' hc' ↦ (hC₀ τ S' c' hc').trans ?_)
      z (by simp [hz0]) ?_ ?_
    · refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · simp only [wExp, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hz0]
      ring
    · exact eLpNorm_map_powSignC_expoT_le_one_zero g hq0_ne hq1_ne hθ hq_inv hg hz0
  have hb₁ : ∀ z ∈ re ⁻¹' {(1 : ℝ)},
      ‖Φ z‖ ≤ M * (eLpNorm (fracPowPoly s₁ S c) p₁ (volume : Measure (Torus d))).toReal := by
    intro z hz
    have hz1 : z.re = 1 := hz
    refine hline s₁ p₁ hp₁ hp₁_top (fun τ S' c' hc' ↦ (hC₁ τ S' c' hc').trans ?_)
      z (by simp [hz1]) ?_ ?_
    · refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · simp only [wExp, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hz1]
      ring
    · exact eLpNorm_map_powSignC_expoT_le_one_one g hq0_ne hq1_ne hθ hq_inv hg hz1
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (z := (θ : ℂ)) zero_lt_one (by simp [Complex.HadamardThreeLines.verticalClosedStrip,
      hθ.1.le, hθ.2.le]) hdiff.diffContOnCl hbdd hb₀ hb₁
  have hΦ_θ : Φ (θ : ℂ) = ∫ x : Torus d, fracPowPoly ((1 - θ) * s₀ + θ * s₁) S c x * g x := by
    rw [hΦ_eq (θ : ℂ)]
    have hwθ : wExp (θ : ℂ) = (((1 - θ) * s₀ + θ * s₁ : ℝ) : ℂ) := by
      simp only [wExp]; push_cast; ring
    have hg1 : g.map (powSignC (Q (θ : ℂ))) = g := SimpleFunc.ext fun x ↦ by
      simp only [SimpleFunc.map_apply, Q, expoT_self, powSignC_one]
    have hpt : (fun x : Torus d ↦ fracPowPolyC (wExp (θ : ℂ)) S c x *
        g.map (powSignC (Q (θ : ℂ))) x) =
        fun x ↦ fracPowPoly ((1 - θ) * s₀ + θ * s₁) S c x * g x := by
      funext x; rw [hwθ, fracPowPolyC_eq_ofReal, hg1]
    rw [hpt]; simp
  rw [hΦ_θ] at key
  simp only [Complex.ofReal_re, sub_zero, div_one] at key
  refine key.trans_eq ?_
  rw [Real.mul_rpow hM_pos.le ENNReal.toReal_nonneg,
    Real.mul_rpow hM_pos.le ENNReal.toReal_nonneg]
  have hM_comb : M ^ (1 - θ) * M ^ θ = M := by
    rw [← Real.rpow_add hM_pos]; simp
  calc (M ^ (1 - θ) *
          (eLpNorm (fracPowPoly s₀ S c) p₀ (volume : Measure (Torus d))).toReal ^ (1 - θ)) *
        (M ^ θ * (eLpNorm (fracPowPoly s₁ S c) p₁ (volume : Measure (Torus d))).toReal ^ θ)
      = (M ^ (1 - θ) * M ^ θ) *
          (eLpNorm (fracPowPoly s₀ S c) p₀ (volume : Measure (Torus d))).toReal ^ (1 - θ) *
          (eLpNorm (fracPowPoly s₁ S c) p₁ (volume : Measure (Torus d))).toReal ^ θ := by ring
    _ = M * (eLpNorm (fracPowPoly s₀ S c) p₀ (volume : Measure (Torus d))).toReal ^ (1 - θ) *
          (eLpNorm (fracPowPoly s₁ S c) p₁ (volume : Measure (Torus d))).toReal ^ θ := by
        rw [hM_comb]

private theorem fracPowPoly_interpolation {d : ℕ} (hd : 1 ≤ d) {p p₀ p₁ : ℝ≥0∞}
    (hp₀ : 1 < p₀) (hp₀_top : p₀ ≠ (∞ : ℝ≥0∞))
    (hp₁ : 1 < p₁) (hp₁_top : p₁ ≠ (∞ : ℝ≥0∞))
    {θ s₀ s₁ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    ∃ M : ℝ, 0 < M ∧ ∀ (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ), c 0 = 0 →
      (eLpNorm (fracPowPoly ((1 - θ) * s₀ + θ * s₁) S c) p (volume : Measure (Torus d))).toReal ≤
        M * (eLpNorm (fracPowPoly s₀ S c) p₀ (volume : Measure (Torus d))).toReal ^ (1 - θ) *
        (eLpNorm (fracPowPoly s₁ S c) p₁ (volume : Measure (Torus d))).toReal ^ θ := by
  obtain ⟨M, hM_pos, hM⟩ := fracPowPoly_hadamard_pairing hd hp₀ hp₀_top hp₁ hp₁_top hθ hp_eq
  have hp_ge : 1 ≤ p := TauCeti.one_le_of_inv_eq hp₀.le hp₁.le (Set.Ioo_subset_Icc_self hθ) hp_eq
  have hp_top : p ≠ (∞ : ℝ≥0∞) := by
    intro hp_inf
    have h := (TauCeti.eq_top_iff_of_inv_eq hθ hp_eq).mp hp_inf
    exact hp₀_top h.1
  have _hqc := ENNReal.HolderConjugate.conjExponent hp_ge
  refine ⟨M, hM_pos, fun S c hc0 ↦ ?_⟩
  let R : ℝ := M * (eLpNorm (fracPowPoly s₀ S c) p₀ (volume : Measure (Torus d))).toReal ^ (1 - θ) *
    (eLpNorm (fracPowPoly s₁ S c) p₁ (volume : Measure (Torus d))).toReal ^ θ
  have hR_nn : 0 ≤ R := by positivity
  have hmem : MemLp (fracPowPoly ((1 - θ) * s₀ + θ * s₁) S c) p (volume : Measure (Torus d)) :=
    (continuous_fracPowPoly _ S c).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle : eLpNorm (fracPowPoly ((1 - θ) * s₀ + θ * s₁) S c) p (volume : Measure (Torus d)) ≤
      ENNReal.ofReal R := by
    refine hmem.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top (q' := p.conjExponent)
      hp_top fun g _ ↦ ?_
    by_cases hg0 : eLpNorm g p.conjExponent (volume : Measure (Torus d)) = 0
    · have hgae : g =ᵐ[volume] 0 :=
        (eLpNorm_eq_zero_iff (ENNReal.HolderConjugate.conjExponent hp_ge).symm.ne_zero).mp hg0
      have hint0 : ∫ x : Torus d, fracPowPoly ((1 - θ) * s₀ + θ * s₁) S c x * g x = 0 := by
        calc ∫ x : Torus d, fracPowPoly ((1 - θ) * s₀ + θ * s₁) S c x * g x
            = ∫ _ : Torus d, (0 : ℂ) := integral_congr_ae (hgae.mono fun x hx ↦ by simp [hx])
          _ = 0 := by simp
      simp [hint0]
    · by_cases hg_top : eLpNorm g p.conjExponent (volume : Measure (Torus d)) = (∞ : ℝ≥0∞)
      · rw [hg_top]
        by_cases hR0 : R = 0
        · simp only [hR0, ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero]
          have hf0 : eLpNorm (fracPowPoly s₀ S c) p₀ (volume : Measure (Torus d)) = 0 ∨
              eLpNorm (fracPowPoly s₁ S c) p₁ (volume : Measure (Torus d)) = 0 := by
            have hmul0 : (eLpNorm (fracPowPoly s₀ S c) p₀ (volume : Measure (Torus d))).toReal ^
                (1 - θ) = 0 ∨
                (eLpNorm (fracPowPoly s₁ S c) p₁ (volume : Measure (Torus d))).toReal ^ θ = 0 := by
              have hprod0 : (eLpNorm (fracPowPoly s₀ S c) p₀ (volume : Measure (Torus d))).toReal ^
                  (1 - θ) *
                  (eLpNorm (fracPowPoly s₁ S c) p₁
                    (volume : Measure (Torus d))).toReal ^ θ = 0 := by
                have := mul_eq_zero.mp hR0
                rcases this with h | h
                · exact mul_eq_zero_of_left (mul_eq_zero.mp h |>.resolve_left hM_pos.ne') _
                · exact mul_eq_zero_of_right _ h
              exact mul_eq_zero.mp hprod0
            rcases hmul0 with h0 | h1
            · left
              have hto : (eLpNorm (fracPowPoly s₀ S c) p₀ (volume : Measure (Torus d))).toReal =
                  0 := by
                by_contra hne
                exact ((Real.rpow_pos_of_pos (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne))
                  _).ne') h0
              have hfin0 : eLpNorm (fracPowPoly s₀ S c) p₀ (volume : Measure (Torus d)) ≠
                  (∞ : ℝ≥0∞) :=
                ((continuous_fracPowPoly s₀ S c).memLp_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top.ne
              exact (ENNReal.toReal_eq_zero_iff _).mp hto |>.resolve_right hfin0
            · right
              have hto : (eLpNorm (fracPowPoly s₁ S c) p₁ (volume : Measure (Torus d))).toReal =
                  0 := by
                by_contra hne
                exact ((Real.rpow_pos_of_pos (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne))
                  _).ne') h1
              have hfin1 : eLpNorm (fracPowPoly s₁ S c) p₁ (volume : Measure (Torus d)) ≠
                  (∞ : ℝ≥0∞) :=
                ((continuous_fracPowPoly s₁ S c).memLp_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top.ne
              exact (ENNReal.toReal_eq_zero_iff _).mp hto |>.resolve_right hfin1
          have hzero_s : fracPowPoly ((1 - θ) * s₀ + θ * s₁) S c = 0 := by
            have hpoly0 : ∀ r' p', 1 < p' → p' ≠ (∞ : ℝ≥0∞) →
                eLpNorm (fracPowPoly r' S c) p' (volume : Measure (Torus d)) = 0 →
                ∀ n ∈ S, n ≠ 0 → c n = 0 := by
              intro r' p' hp' _ h0 n hnS hn0
              have hae : fracPowPoly r' S c =ᵐ[volume] 0 :=
                (eLpNorm_eq_zero_iff (lt_trans zero_lt_one hp').ne').mp h0
              have hcont : fracPowPoly r' S c = 0 :=
                Continuous.ae_eq_iff_eq volume (continuous_fracPowPoly r' S c) continuous_const
                  |>.mp hae
              have hcoeff : mFourierCoeff (fracPowPoly r' S c) n = 0 := by
                simp [hcont, mFourierCoeff]
              rw [fracPowPoly, UnitAddTorus.mFourierCoeff_torusTrigPoly] at hcoeff
              simp only [hnS, ↓reduceIte, hn0] at hcoeff
              have hpos : (0 : ℝ) < (freqSq n : ℝ) ^ (r' / 2) :=
                Real.rpow_pos_of_pos (Nat.cast_pos.mpr (freqSq_pos_iff.mpr hn0)) _
              exact (mul_eq_zero.mp hcoeff).resolve_left (Complex.ofReal_ne_zero.mpr hpos.ne')
            have hcS : ∀ n ∈ S, n ≠ 0 → c n = 0 := by
              rcases hf0 with h0 | h1
              · exact hpoly0 s₀ p₀ hp₀ hp₀_top h0
              · exact hpoly0 s₁ p₁ hp₁ hp₁_top h1
            funext x; simp only [fracPowPoly, UnitAddTorus.torusTrigPoly_apply, Pi.zero_apply]
            refine Finset.sum_eq_zero fun n hn ↦ ?_
            by_cases hn0 : n = 0
            · simp [hn0]
            · simp [hn0, hcS n hn hn0]
          simp [hzero_s]
        · rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hR_nn (Ne.symm hR0))).ne']
          exact le_top
      · let α : ℝ := (eLpNorm g p.conjExponent (volume : Measure (Torus d))).toReal
        have hα_pos : 0 < α := ENNReal.toReal_pos hg0 hg_top
        let g₁ : SimpleFunc (Torus d) ℂ := ((α⁻¹ : ℝ) : ℂ) • g
        have hg₁ : eLpNorm g₁ p.conjExponent (volume : Measure (Torus d)) ≤ 1 := by
          have hnorm : eLpNorm g₁ p.conjExponent (volume : Measure (Torus d)) =
              ‖((α⁻¹ : ℝ) : ℂ)‖ₑ * eLpNorm g p.conjExponent (volume : Measure (Torus d)) :=
            eLpNorm_const_smul ((α⁻¹ : ℝ) : ℂ) g _ _
          rw [hnorm, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
          have h_inv_le : ENNReal.ofReal |α⁻¹| *
              eLpNorm g p.conjExponent (volume : Measure (Torus d)) = 1 := by
            rw [abs_of_nonneg (inv_nonneg.mpr hα_pos.le), ← ENNReal.ofReal_toReal hg_top,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hα_pos.le), inv_mul_cancel₀ hα_pos.ne',
              ENNReal.ofReal_one]
          simpa using h_inv_le.le
        have hbd := hM S c hc0 g₁ hg₁
        have hint_eq : ∫ x : Torus d, fracPowPoly ((1 - θ) * s₀ + θ * s₁) S c x * g x =
            (α : ℂ) * ∫ x : Torus d, fracPowPoly ((1 - θ) * s₀ + θ * s₁) S c x * g₁ x := by
          have hpt : (fun x : Torus d ↦ fracPowPoly ((1 - θ) * s₀ + θ * s₁) S c x * g x) =
              fun x ↦ (α : ℂ) * (fracPowPoly ((1 - θ) * s₀ + θ * s₁) S c x * g₁ x) := by
            funext x; simp only [g₁, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
              Complex.ofReal_inv]
            have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
            calc fracPowPoly ((1 - θ) * s₀ + θ * s₁) S c x * g x
                = ((α : ℂ) * (α : ℂ)⁻¹) *
                    (fracPowPoly ((1 - θ) * s₀ + θ * s₁) S c x * g x) := by
                  rw [mul_inv_cancel₀ hαc, one_mul]
              _ = (α : ℂ) *
                    (fracPowPoly ((1 - θ) * s₀ + θ * s₁) S c x * ((α : ℂ)⁻¹ * g x)) := by
                  ring
          rw [hpt, integral_const_mul]
        rw [hint_eq, eNorm_mul, ← ofReal_norm]
        have hnorm_α : ‖(α : ℂ)‖ = α := by
          rw [Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
        rw [hnorm_α, ← ENNReal.ofReal_toReal hg_top, mul_comm (ENNReal.ofReal R)]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        calc ‖∫ x : Torus d, fracPowPoly ((1 - θ) * s₀ + θ * s₁) S c x * g₁ x‖ₑ
            = ENNReal.ofReal
                ‖∫ x : Torus d, fracPowPoly ((1 - θ) * s₀ + θ * s₁) S c x * g₁ x‖ :=
              (ofReal_norm _).symm
          _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal (hbd.trans (by simp [R]))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hR_nn)

private theorem continuous_finset_sum_torus {d : ℕ} {α : Type*} (S : Finset α)
    (F : α → Torus d → ℂ) (hF : ∀ a ∈ S, Continuous (F a)) :
    Continuous fun z ↦ ∑ a ∈ S, F a z := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a S ha ih =>
    have hfun : (fun z ↦ ∑ b ∈ insert a S, F b z) = fun z ↦ F a z + ∑ b ∈ S, F b z := by
      funext z; exact Finset.sum_insert ha
    rw [hfun]
    exact (hF a (Finset.mem_insert_self a S)).add
      (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))

private theorem eLpNorm_fracGradScalar_sub_trunc_tendsto {d : ℕ} (r : ℝ) {φ : Torus d → ℝ}
    (hφ : IsSmoothScalar φ) (p : ℝ≥0∞) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    Tendsto (fun S : Finset (Fin d → ℤ) ↦
      eLpNorm (fun z ↦ (fracGradScalar r φ z : ℂ) -
        fracPowPoly r S (fun n ↦ mFourierCoeff (fun w ↦ (φ w : ℂ)) n) z) p
        (volume : Measure (Torus d))) atTop (𝓝 0) := by
  have hsmooth : (fun z : Torus d ↦ (fracGradScalar r φ z : ℂ)) ∈
      TauCeti.UnitAddTorus.smoothFunctions (Fin d) :=
    (isSmoothScalar_def _).mp (hφ.fracGradScalar r)
  have hcoeff_eq : ∀ S : Finset (Fin d → ℤ),
      fracPowPoly r S (fun n ↦ mFourierCoeff (fun w ↦ (φ w : ℂ)) n) =
        ∑ n ∈ S, mFourierCoeff (fun z ↦ (fracGradScalar r φ z : ℂ)) n • ⇑(mFourier n) := by
    intro S; funext z
    simp only [fracPowPoly, UnitAddTorus.torusTrigPoly_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mFourierCoeff_fracGradScalar r hφ n]
    split_ifs <;> simp
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact ⟨1, one_pos, le_top⟩
    · refine ⟨min 1 (ε.toReal / 2), lt_min one_pos (half_pos (ENNReal.toReal_pos hε.ne' htop)), ?_⟩
      refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by simp,
        ENNReal.ofReal_toReal htop]
      exact ENNReal.half_le_self
  filter_upwards [TauCeti.UnitAddTorus.eventually_derivBound_sub_sum hsmooth 0 hδ_pos] with S hS
  rw [hcoeff_eq S]
  have hpt : ∀ z : Torus d,
      ‖(fracGradScalar r φ z : ℂ) -
        (∑ n ∈ S, mFourierCoeff (fun w ↦ (fracGradScalar r φ w : ℂ)) n • ⇑(mFourier n)) z‖ ≤
        δ := by
    intro z
    choose x hx using fun j : Fin d ↦ QuotientAddGroup.mk_surjective (z j)
    have hzx : (fun j : Fin d ↦ (x j : UnitAddCircle)) = z := funext hx
    have hbd := hS.norm_iteratedFDeriv_le (j := 0) le_rfl x
    rw [norm_iteratedFDeriv_zero] at hbd
    simpa [hzx] using hbd
  have hsum_cont : Continuous fun z : Torus d ↦
      (∑ n ∈ S, mFourierCoeff (fun w ↦ (fracGradScalar r φ w : ℂ)) n • ⇑(mFourier n)) z := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact continuous_finset_sum_torus S _ fun n _ ↦ continuous_const.mul (mFourier n).continuous
  have hmeas : AEStronglyMeasurable (fun z : Torus d ↦ (fracGradScalar r φ z : ℂ) -
      (∑ n ∈ S, mFourierCoeff (fun w ↦ (fracGradScalar r φ w : ℂ)) n • ⇑(mFourier n)) z)
      (volume : Measure (Torus d)) :=
    ((TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hsmooth).sub
      hsum_cont).aestronglyMeasurable
  calc eLpNorm _ p (volume : Measure (Torus d))
      ≤ eLpNorm (fun _ : Torus d ↦ δ) p (volume : Measure (Torus d)) :=
        eLpNorm_mono_eNorm hmeas fun z ↦ eNorm_le_iff_norm_le.mpr
          ((hpt z).trans (le_abs_self δ))
    _ ≤ ENNReal.ofReal δ := by
        by_cases hp0 : p = 0
        · simp [hp0, eLpNorm_exponent_zero (aestronglyMeasurable_const)]
        · rw [eLpNorm_const' δ hp0 hp_top]
          have h1 : (volume : Measure (Torus d)) Set.univ = 1 := measure_univ
          rw [h1, ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hδ_pos.le]
    _ ≤ ε := hδ_lt

private theorem tendsto_toReal_eLpNorm_fracPowPoly {d : ℕ} (r : ℝ) {φ : Torus d → ℝ}
    (hφ : IsSmoothScalar φ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    Tendsto (fun S : Finset (Fin d → ℤ) ↦
      (eLpNorm (fracPowPoly r S (fun n ↦ mFourierCoeff (fun w ↦ (φ w : ℂ)) n)) p
        (volume : Measure (Torus d))).toReal) atTop
      (𝓝 (eLpNorm (fun z ↦ (fracGradScalar r φ z : ℂ)) p (volume : Measure (Torus d))).toReal) := by
  let c : (Fin d → ℤ) → ℂ := fun n ↦ mFourierCoeff (fun w ↦ (φ w : ℂ)) n
  let F : Torus d → ℂ := fun z ↦ (fracGradScalar r φ z : ℂ)
  have hsub := eLpNorm_fracGradScalar_sub_trunc_tendsto r hφ p hp_top
  have hfin : eLpNorm F p (volume : Measure (Torus d)) ≠ (∞ : ℝ≥0∞) :=
    ((Complex.continuous_ofReal.comp ((hφ.fracGradScalar r).continuous)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top.ne
  have h_enn : Tendsto (fun S : Finset (Fin d → ℤ) ↦
      eLpNorm (fracPowPoly r S c) p (volume : Measure (Torus d))) atTop
      (𝓝 (eLpNorm F p (volume : Measure (Torus d)))) := by
    rw [ENNReal.tendsto_nhds hfin]
    intro ε hε
    rw [ENNReal.tendsto_nhds_zero] at hsub
    filter_upwards [hsub ε hε] with S hS
    have htri1 : F - (fun z ↦ F z - fracPowPoly r S c z) = fracPowPoly r S c := by
      ext z; simp
    have htri2 : fracPowPoly r S c + (fun z ↦ F z - fracPowPoly r S c z) = F := by
      ext z; simp
    have h1 : eLpNorm (fracPowPoly r S c) p (volume : Measure (Torus d)) ≤
        eLpNorm F p (volume : Measure (Torus d)) +
          eLpNorm (fun z ↦ F z - fracPowPoly r S c z) p (volume : Measure (Torus d)) := by
      have htri := eLpNorm_sub_le (μ := (volume : Measure (Torus d))) hp1
        (f := F) (g := fun z ↦ F z - fracPowPoly r S c z)
      rwa [htri1] at htri
    have h2 : eLpNorm F p (volume : Measure (Torus d)) ≤
        eLpNorm (fracPowPoly r S c) p (volume : Measure (Torus d)) +
          eLpNorm (fun z ↦ F z - fracPowPoly r S c z) p (volume : Measure (Torus d)) := by
      have htri := eLpNorm_add_le (μ := (volume : Measure (Torus d)))
        (f := fracPowPoly r S c) (g := fun z ↦ F z - fracPowPoly r S c z) hp1
      rwa [htri2] at htri
    have hS' : eLpNorm (fun z ↦ F z - fracPowPoly r S c z) p (volume : Measure (Torus d)) ≤ ε := hS
    exact ⟨tsub_le_iff_left.mpr ((h2.trans (add_le_add_right hS' _)).trans_eq (add_comm _ _)),
      h1.trans (add_le_add_right hS' _)⟩
  exact (ENNReal.continuousAt_toReal hfin).tendsto.comp h_enn

private theorem eLpNorm_fracGradScalar_interp_coord {d : ℕ} {p p₁ p₂ : ℝ≥0∞}
    (hp_ge : 1 ≤ p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hp₁_ge : 1 ≤ p₁) (hp₁_top : p₁ ≠ (∞ : ℝ≥0∞))
    (hp₂_ge : 1 ≤ p₂) (hp₂_top : p₂ ≠ (∞ : ℝ≥0∞))
    {θ s₁ s₂ M : ℝ} (hθ_pos : 0 < θ) (hθ1 : θ ≤ 1)
    (hM : ∀ (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ), c 0 = 0 →
      (eLpNorm (fracPowPoly (θ * s₁ + (1 - θ) * s₂) S c) p (volume : Measure (Torus d))).toReal ≤
        M * (eLpNorm (fracPowPoly s₁ S c) p₁ (volume : Measure (Torus d))).toReal ^ θ *
        (eLpNorm (fracPowPoly s₂ S c) p₂ (volume : Measure (Torus d))).toReal ^ (1 - θ))
    {φ : Torus d → ℝ} (hφ : IsSmoothScalar φ) (hφ0 : mFourierCoeff (fun z ↦ (φ z : ℂ)) 0 = 0) :
    (eLpNorm (fun z : Torus d ↦ (fracGradScalar (θ * s₁ + (1 - θ) * s₂) φ z : ℂ)) p
        (volume : Measure (Torus d))).toReal ≤
      M * (eLpNorm (fun z ↦ (fracGradScalar s₁ φ z : ℂ)) p₁
          (volume : Measure (Torus d))).toReal ^ θ *
        (eLpNorm (fun z ↦ (fracGradScalar s₂ φ z : ℂ)) p₂
          (volume : Measure (Torus d))).toReal ^ (1 - θ) := by
  let c : (Fin d → ℤ) → ℂ := fun n ↦ mFourierCoeff (fun z ↦ (φ z : ℂ)) n
  have h_ten_s := tendsto_toReal_eLpNorm_fracPowPoly (θ * s₁ + (1 - θ) * s₂) hφ hp_ge hp_top
  have h_ten_1 := tendsto_toReal_eLpNorm_fracPowPoly s₁ hφ hp₁_ge hp₁_top
  have h_ten_2 := tendsto_toReal_eLpNorm_fracPowPoly s₂ hφ hp₂_ge hp₂_top
  have h_ten_rhs : Tendsto (fun S : Finset (Fin d → ℤ) ↦
      M * (eLpNorm (fracPowPoly s₁ S c) p₁ (volume : Measure (Torus d))).toReal ^ θ *
      (eLpNorm (fracPowPoly s₂ S c) p₂ (volume : Measure (Torus d))).toReal ^ (1 - θ)) atTop
      (𝓝 (M * (eLpNorm (fun z ↦ (fracGradScalar s₁ φ z : ℂ)) p₁
          (volume : Measure (Torus d))).toReal ^ θ *
        (eLpNorm (fun z ↦ (fracGradScalar s₂ φ z : ℂ)) p₂
          (volume : Measure (Torus d))).toReal ^ (1 - θ))) :=
    (tendsto_const_nhds.mul (h_ten_1.rpow_const (Or.inr hθ_pos.le))).mul
      (h_ten_2.rpow_const (Or.inr (sub_nonneg.mpr hθ1)))
  exact le_of_tendsto_of_tendsto h_ten_s h_ten_rhs (Eventually.of_forall fun S ↦ hM S c hφ0)

/-- **Homogeneous periodic Sobolev complex interpolation** (`\label{lem:basics}` (ii)): for $1 <
p, p_1, p_2 < \infty$, $0 \le \theta \le 1$,
$s = \theta s_1 + (1 - \theta) s_2$, and $1/p = \theta / p_1 + (1 - \theta) / p_2$,
there is $C = C(d, p_1, p_2, \theta, s_1, s_2) > 0$ such that
$\|f\|_{\dot{W}^{s, p}} \le C \|f\|_{\dot{W}^{s_1, p_1}}^\theta
\|f\|_{\dot{W}^{s_2, p_2}}^{1 - \theta}$ for all smooth mean-zero $f : \mathbb{T}^d \to
\mathbb{R}^d$. -/
theorem homogWspNorm_interpolation {d : ℕ} (hd : 1 ≤ d) {p p₁ p₂ : ℝ≥0∞}
    (hp₁ : 1 < p₁) (hp₁_top : p₁ ≠ (∞ : ℝ≥0∞))
    (hp₂ : 1 < p₂) (hp₂_top : p₂ ≠ (∞ : ℝ≥0∞))
    {θ s₁ s₂ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hp_eq : p⁻¹ = ENNReal.ofReal θ * p₁⁻¹ + ENNReal.ofReal (1 - θ) * p₂⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Torus d → Vec d), IsSmoothVec f → vecFourierCoeff f 0 = 0 →
      homogWspNorm (θ * s₁ + (1 - θ) * s₂) p f ≤
        C * homogWspNorm s₁ p₁ f ^ θ * homogWspNorm s₂ p₂ f ^ (1 - θ) := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · refine ⟨1, one_pos, fun f _ _ ↦ ?_⟩
    have hp_eq' : p = p₂ := inv_injective (by simpa using hp_eq)
    simp [hp_eq']
  rcases eq_or_lt_of_le hθ1 with rfl | hθ_lt1
  · refine ⟨1, one_pos, fun f _ _ ↦ ?_⟩
    have hp_eq' : p = p₁ := inv_injective (by simpa using hp_eq)
    simp [hp_eq']
  have hθ' : (1 - θ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hθ_lt1, sub_lt_self 1 hθ_pos⟩
  have hp_eq' : p⁻¹ = ENNReal.ofReal (1 - (1 - θ)) * p₁⁻¹ + ENNReal.ofReal (1 - θ) * p₂⁻¹ := by
    simpa [sub_sub_cancel] using hp_eq
  obtain ⟨M, hM_pos, hM⟩ := fracPowPoly_interpolation hd hp₁ hp₁_top hp₂ hp₂_top hθ' hp_eq'
  have hp_ge : 1 ≤ p := TauCeti.one_le_of_inv_eq hp₁.le hp₂.le (Set.Ioo_subset_Icc_self hθ') hp_eq'
  have hp_top : p ≠ (∞ : ℝ≥0∞) := by
    intro hp_inf
    exact hp₁_top ((TauCeti.eq_top_iff_of_inv_eq hθ' hp_eq').mp hp_inf).1
  have hM' : ∀ (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ), c 0 = 0 →
      (eLpNorm (fracPowPoly (θ * s₁ + (1 - θ) * s₂) S c) p (volume : Measure (Torus d))).toReal ≤
        M * (eLpNorm (fracPowPoly s₁ S c) p₁ (volume : Measure (Torus d))).toReal ^ θ *
        (eLpNorm (fracPowPoly s₂ S c) p₂ (volume : Measure (Torus d))).toReal ^ (1 - θ) := by
    intro S c hc0
    have hms := hM S c hc0
    rwa [sub_sub_cancel] at hms
  refine ⟨(d : ℝ) * M + 1, by positivity, fun f hf hf0 ↦ ?_⟩
  let s : ℝ := θ * s₁ + (1 - θ) * s₂
  have hcoord : ∀ i : Fin d,
      (eLpNorm (fun z : Torus d ↦ (fracGradVec s f z i : ℂ)) p
          (volume : Measure (Torus d))).toReal ≤
        M * homogWspNorm s₁ p₁ f ^ θ * homogWspNorm s₂ p₂ f ^ (1 - θ) := by
    intro i
    let φ : Torus d → ℝ := fun z ↦ f z i
    have hφ : IsSmoothScalar φ := (isSmoothVec_def f).mp hf i
    have hφ0 : mFourierCoeff (fun z ↦ (φ z : ℂ)) 0 = 0 := by
      simpa [φ, vecFourierCoeff_apply] using congrArg (fun v : CVec d ↦ v i) hf0
    have h_le_lim := eLpNorm_fracGradScalar_interp_coord hp_ge hp_top hp₁.le hp₁_top hp₂.le hp₂_top
      hθ_pos hθ1 hM' hφ hφ0
    have hc1 : (eLpNorm (fun z ↦ (fracGradScalar s₁ φ z : ℂ)) p₁
        (volume : Measure (Torus d))).toReal ≤ homogWspNorm s₁ p₁ f := by
      rw [homogWspNorm_def]
      have hfin1 : eLpNorm (fracGradVec s₁ f) p₁ (volume : Measure (Torus d)) ≠ (∞ : ℝ≥0∞) :=
        ((hf.fracGradVec s₁).continuous.memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top.ne
      have hcoord1 := eLpNorm_coord_le' (hf.fracGradVec s₁).continuous i (p := p₁)
      simp only [fracGradVec_apply] at hcoord1
      exact ENNReal.toReal_mono hfin1 hcoord1
    have hc2 : (eLpNorm (fun z ↦ (fracGradScalar s₂ φ z : ℂ)) p₂
        (volume : Measure (Torus d))).toReal ≤ homogWspNorm s₂ p₂ f := by
      rw [homogWspNorm_def]
      have hfin2 : eLpNorm (fracGradVec s₂ f) p₂ (volume : Measure (Torus d)) ≠ (∞ : ℝ≥0∞) :=
        ((hf.fracGradVec s₂).continuous.memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top.ne
      have hcoord2 := eLpNorm_coord_le' (hf.fracGradVec s₂).continuous i (p := p₂)
      simp only [fracGradVec_apply] at hcoord2
      exact ENNReal.toReal_mono hfin2 hcoord2
    have h_res : (eLpNorm (fun z ↦ (fracGradScalar s φ z : ℂ)) p
        (volume : Measure (Torus d))).toReal ≤
        M * homogWspNorm s₁ p₁ f ^ θ * homogWspNorm s₂ p₂ f ^ (1 - θ) := by
      refine h_le_lim.trans ?_
      have hnn1 : 0 ≤ (eLpNorm (fun z ↦ (fracGradScalar s₁ φ z : ℂ)) p₁
          (volume : Measure (Torus d))).toReal := ENNReal.toReal_nonneg
      have hnn2 : 0 ≤ (eLpNorm (fun z ↦ (fracGradScalar s₂ φ z : ℂ)) p₂
          (volume : Measure (Torus d))).toReal := ENNReal.toReal_nonneg
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hnn1 hc1 hθ_pos.le) hM_pos.le)
        (Real.rpow_le_rpow hnn2 hc2 (sub_nonneg.mpr hθ1))
        (Real.rpow_nonneg hnn2 _)
        (mul_nonneg hM_pos.le (Real.rpow_nonneg (homogWspNorm_nonneg _ _ _) _))
    simpa only [fracGradVec_apply] using h_res
  rw [homogWspNorm_def]
  have hsum_le : eLpNorm (fracGradVec s f) p (volume : Measure (Torus d)) ≤
      ∑ i : Fin d, eLpNorm (fun z : Torus d ↦ (fracGradVec s f z i : ℂ)) p
        (volume : Measure (Torus d)) :=
    eLpNorm_euclidean_le_sum' hp_ge (hf.fracGradVec s).continuous
  have hfin_i : ∀ i : Fin d,
      eLpNorm (fun z : Torus d ↦ (fracGradVec s f z i : ℂ)) p
        (volume : Measure (Torus d)) ≠ (∞ : ℝ≥0∞) := fun i ↦
    ((Complex.continuous_ofReal.comp
      ((((isSmoothVec_def _).mp (hf.fracGradVec s) i)).continuous)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top.ne
  calc (eLpNorm (fracGradVec s f) p (volume : Measure (Torus d))).toReal
      ≤ (∑ i : Fin d, eLpNorm (fun z : Torus d ↦ (fracGradVec s f z i : ℂ)) p
          (volume : Measure (Torus d))).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ ↦ hfin_i i) hsum_le
    _ = ∑ i : Fin d, (eLpNorm (fun z : Torus d ↦ (fracGradVec s f z i : ℂ)) p
          (volume : Measure (Torus d))).toReal :=
        ENNReal.toReal_sum fun i _ ↦ hfin_i i
    _ ≤ ∑ _ : Fin d, M * homogWspNorm s₁ p₁ f ^ θ * homogWspNorm s₂ p₂ f ^ (1 - θ) :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (d : ℝ) * (M * homogWspNorm s₁ p₁ f ^ θ * homogWspNorm s₂ p₂ f ^ (1 - θ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((d : ℝ) * M + 1) * homogWspNorm s₁ p₁ f ^ θ * homogWspNorm s₂ p₂ f ^ (1 - θ) := by
        have h1 : 0 ≤ homogWspNorm s₁ p₁ f ^ θ * homogWspNorm s₂ p₂ f ^ (1 - θ) :=
          mul_nonneg (Real.rpow_nonneg (homogWspNorm_nonneg _ _ _) _)
            (Real.rpow_nonneg (homogWspNorm_nonneg _ _ _) _)
        nlinarith

/-! ### 2. Constant-1 Hilbert Interpolation on $\dot{H}^s(\mathbb{T}^d)$ (`p = p₁ = p₂ = 2`) -/

private theorem Hdot.norm_embed_congr {d : ℕ} {s s' smax : ℝ}
    (hs : s ≤ smax) (hs' : s' ≤ smax) (heq : s = s') (u : Hdot d smax) :
    ‖Hdot.embed hs u‖ = ‖Hdot.embed hs' u‖ := by
  subst heq; rfl

/-- **Sharp constant-1 Hilbert interpolation** on $\dot{H}^s(\mathbb{T}^d)$
(`\label{lem:basics}` (ii) with $p = p_1 = p_2 = 2$): for $0 \le \theta \le 1$,
$s = \theta s_1 + (1 - \theta) s_2$, and $u \in \dot{H}^{s_1} \cap \dot{H}^{s_2}$ represented as
embeds from a common higher regularity $s_{\max}$ (`s₁, s₂ ≤ s_max`),
$\|u\|_{\dot{H}^s} \le \|u\|_{\dot{H}^{s_1}}^\theta \|u\|_{\dot{H}^{s_2}}^{1 - \theta}$. -/
theorem Hdot.norm_interpolation_embed_le {d : ℕ} {s₁ s₂ smax θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hs₁ : s₁ ≤ smax) (hs₂ : s₂ ≤ smax) (u : Hdot d smax) :
    ‖Hdot.embed (show θ * s₁ + (1 - θ) * s₂ ≤ smax by nlinarith) u‖ ≤
      ‖Hdot.embed hs₁ u‖ ^ θ * ‖Hdot.embed hs₂ u‖ ^ (1 - θ) := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · simp only [sub_zero, Real.rpow_zero, Real.rpow_one, one_mul]
    exact (Hdot.norm_embed_congr _ hs₂ (by ring) u).le
  rcases eq_or_lt_of_le hθ1 with rfl | hθ_lt1
  · simp only [sub_self, Real.rpow_one, Real.rpow_zero, mul_one]
    exact (Hdot.norm_embed_congr _ hs₁ (by ring) u).le
  have hp : (θ⁻¹ : ℝ).HolderConjugate ((1 - θ)⁻¹ : ℝ) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_inv₀ hθ_pos).mpr hθ_lt1, ?_⟩
    simp [inv_inv]
  let s : ℝ := θ * s₁ + (1 - θ) * s₂
  have hs_le : s ≤ smax := by nlinarith
  let f : (Fin d → ℤ) → ℝ := fun n ↦
    ((freqSq n : ℝ) ^ s₁ * ‖Hdot.fourierCoeff u n‖ ^ 2) ^ θ
  let g : (Fin d → ℤ) → ℝ := fun n ↦
    ((freqSq n : ℝ) ^ s₂ * ‖Hdot.fourierCoeff u n‖ ^ 2) ^ (1 - θ)
  have hf_sum : Summable fun n ↦ f n ^ (θ⁻¹) := by
    refine (Hdot.summable_fourierCoeff (Hdot.embed hs₁ u)).congr fun n ↦ ?_
    simp only [f, Hdot.fourierCoeff_embed]
    rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hθ_pos.ne', Real.rpow_one]
  have hg_sum : Summable fun n ↦ g n ^ ((1 - θ)⁻¹) := by
    refine (Hdot.summable_fourierCoeff (Hdot.embed hs₂ u)).congr fun n ↦ ?_
    simp only [g, Hdot.fourierCoeff_embed]
    rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ (sub_pos.mpr hθ_lt1).ne', Real.rpow_one]
  have hhol := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hp
    (fun _ ↦ Real.rpow_nonneg (by positivity) _)
    (fun _ ↦ Real.rpow_nonneg (by positivity) _) hf_sum hg_sum
  have hprod : (fun n : Fin d → ℤ ↦ f n * g n) =
      fun n ↦ (freqSq n : ℝ) ^ s * ‖Hdot.fourierCoeff u n‖ ^ 2 := by
    funext n
    by_cases hn : n = 0
    · subst hn; simp only [f, g, Hdot.fourierCoeff_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, Real.zero_rpow hθ_pos.ne',
        Real.zero_rpow (sub_pos.mpr hθ_lt1).ne']
    · have hpos : 0 < (freqSq n : ℝ) := Nat.cast_pos.mpr (freqSq_pos_iff.mpr hn)
      have ha1 : 0 ≤ (freqSq n : ℝ) ^ s₁ := (Real.rpow_pos_of_pos hpos s₁).le
      have ha2 : 0 ≤ (freqSq n : ℝ) ^ s₂ := (Real.rpow_pos_of_pos hpos s₂).le
      have hc2 : 0 ≤ ‖Hdot.fourierCoeff u n‖ ^ 2 := sq_nonneg _
      simp only [f, g]
      rw [Real.mul_rpow ha1 hc2, Real.mul_rpow ha2 hc2]
      calc ((freqSq n : ℝ) ^ s₁) ^ θ * (‖Hdot.fourierCoeff u n‖ ^ 2) ^ θ *
            (((freqSq n : ℝ) ^ s₂) ^ (1 - θ) * (‖Hdot.fourierCoeff u n‖ ^ 2) ^ (1 - θ))
          = ((freqSq n : ℝ) ^ (s₁ * θ) * (freqSq n : ℝ) ^ (s₂ * (1 - θ))) *
              ((‖Hdot.fourierCoeff u n‖ ^ 2) ^ θ *
                (‖Hdot.fourierCoeff u n‖ ^ 2) ^ (1 - θ)) := by
            rw [← Real.rpow_mul hpos.le, ← Real.rpow_mul hpos.le]; ring
        _ = (freqSq n : ℝ) ^ s * ‖Hdot.fourierCoeff u n‖ ^ 2 := by
            rw [← Real.rpow_add hpos, ← Real.rpow_add' hc2 (by norm_num : θ + (1 - θ) ≠ 0)]
            simp [s, mul_comm]
  have hsq : ‖Hdot.embed hs_le u‖ ^ 2 ≤
      (‖Hdot.embed hs₁ u‖ ^ θ * ‖Hdot.embed hs₂ u‖ ^ (1 - θ)) ^ 2 := by
    have hrhs : (‖Hdot.embed hs₁ u‖ ^ θ * ‖Hdot.embed hs₂ u‖ ^ (1 - θ)) ^ 2 =
        (∑' n : Fin d → ℤ, (freqSq n : ℝ) ^ s₁ * ‖Hdot.fourierCoeff u n‖ ^ 2) ^ θ *
          (∑' n : Fin d → ℤ, (freqSq n : ℝ) ^ s₂ * ‖Hdot.fourierCoeff u n‖ ^ 2) ^ (1 - θ) := by
      rw [mul_pow, ← Real.rpow_natCast (‖Hdot.embed hs₁ u‖ ^ θ) 2,
        ← Real.rpow_mul (norm_nonneg _), mul_comm θ (2 : ℕ), Real.rpow_mul (norm_nonneg _),
        Real.rpow_natCast, Hdot.norm_sq_eq_tsum (Hdot.embed hs₁ u),
        ← Real.rpow_natCast (‖Hdot.embed hs₂ u‖ ^ (1 - θ)) 2,
        ← Real.rpow_mul (norm_nonneg _), mul_comm (1 - θ) (2 : ℕ), Real.rpow_mul (norm_nonneg _),
        Real.rpow_natCast, Hdot.norm_sq_eq_tsum (Hdot.embed hs₂ u)]
      simp only [Hdot.fourierCoeff_embed]
    rw [Hdot.norm_sq_eq_tsum (Hdot.embed hs_le u), hrhs]
    simp only [Hdot.fourierCoeff_embed]
    calc ∑' n : Fin d → ℤ, (freqSq n : ℝ) ^ s * ‖Hdot.fourierCoeff u n‖ ^ 2
        = ∑' n : Fin d → ℤ, f n * g n := by rw [hprod]
      _ ≤ (∑' n, f n ^ θ⁻¹) ^ (1 / θ⁻¹) * (∑' n, g n ^ (1 - θ)⁻¹) ^ (1 / (1 - θ)⁻¹) := hhol
      _ = (∑' n, (freqSq n : ℝ) ^ s₁ * ‖Hdot.fourierCoeff u n‖ ^ 2) ^ θ *
            (∑' n, (freqSq n : ℝ) ^ s₂ * ‖Hdot.fourierCoeff u n‖ ^ 2) ^ (1 - θ) := by
          simp only [one_div, inv_inv]
          congr 2 <;> refine tsum_congr fun n ↦ ?_
          · simp only [f]
            rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hθ_pos.ne', Real.rpow_one]
          · simp only [g]
            rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ (sub_pos.mpr hθ_lt1).ne',
              Real.rpow_one]
  nlinarith [norm_nonneg (Hdot.embed hs_le u),
    show 0 ≤ ‖Hdot.embed hs₁ u‖ ^ θ * ‖Hdot.embed hs₂ u‖ ^ (1 - θ) by positivity]

/-- **Sharp constant-1 Hilbert interpolation** on `Hdot.ofSmooth`
(`\label{lem:basics}` (ii) with $p = p_1 = p_2 = 2$). -/
theorem Hdot.norm_interpolation_le {d : ℕ} {s₁ s₂ θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {f : Torus d → Vec d} (hf : IsSmoothVec f) (h0 : vecFourierCoeff f 0 = 0) :
    ‖Hdot.ofSmooth (θ * s₁ + (1 - θ) * s₂) f hf h0‖ ≤
      ‖Hdot.ofSmooth s₁ f hf h0‖ ^ θ * ‖Hdot.ofSmooth s₂ f hf h0‖ ^ (1 - θ) := by
  let smax : ℝ := max s₁ s₂
  have hs₁ : s₁ ≤ smax := le_max_left _ _
  have hs₂ : s₂ ≤ smax := le_max_right _ _
  have h := Hdot.norm_interpolation_embed_le hθ0 hθ1 hs₁ hs₂ (Hdot.ofSmooth smax f hf h0)
  have heq0 : Hdot.embed (show θ * s₁ + (1 - θ) * s₂ ≤ smax by nlinarith)
      (Hdot.ofSmooth smax f hf h0) = Hdot.ofSmooth (θ * s₁ + (1 - θ) * s₂) f hf h0 :=
    Hdot.ext_fourierCoeff fun n ↦ by simp
  have heq1 : Hdot.embed hs₁ (Hdot.ofSmooth smax f hf h0) = Hdot.ofSmooth s₁ f hf h0 :=
    Hdot.ext_fourierCoeff fun n ↦ by simp
  have heq2 : Hdot.embed hs₂ (Hdot.ofSmooth smax f hf h0) = Hdot.ofSmooth s₂ f hf h0 :=
    Hdot.ext_fourierCoeff fun n ↦ by simp
  rwa [heq0, heq1, heq2] at h

/-- **Midpoint $\dot{H}^s$ interpolation**: $\|u\|_{\dot{H}^{s + s'}}^2 \le \|u\|_{\dot{H}^s}
\|u\|_{\dot{H}^{s + 2s'}}$ for $s' \ge 0$ (`\label{eqn:high bds}` in Lemma `\label{lem:r'' bd}`). -/
theorem Hdot.norm_sq_midpoint_le {d : ℕ} {s s' : ℝ} (hs' : 0 ≤ s')
    (u : Hdot d (s + 2 * s')) :
    ‖Hdot.embed (show s + s' ≤ s + 2 * s' by linarith) u‖ ^ 2 ≤
      ‖Hdot.embed (show s ≤ s + 2 * s' by linarith) u‖ * ‖u‖ := by
  have h := Hdot.norm_interpolation_embed_le (θ := 1 / 2) (by norm_num) (by norm_num)
    (show s ≤ s + 2 * s' by linarith) le_rfl u
  have hnorm_eq : ‖Hdot.embed (show (1 / 2 : ℝ) * s + (1 - 1 / 2) * (s + 2 * s') ≤ s + 2 * s' by
      linarith) u‖ = ‖Hdot.embed (show s + s' ≤ s + 2 * s' by linarith) u‖ :=
    Hdot.norm_embed_congr _ _ (by ring) u
  have hu_eq : Hdot.embed le_rfl u = u := Hdot.ext_fourierCoeff fun n ↦ by simp
  rw [hnorm_eq, hu_eq, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h
  have h1 : 0 ≤ ‖Hdot.embed (show s ≤ s + 2 * s' by linarith) u‖ := norm_nonneg _
  have h2 : 0 ≤ ‖u‖ := norm_nonneg _
  have hsq : ‖Hdot.embed (show s + s' ≤ s + 2 * s' by linarith) u‖ ^ 2 ≤
      (‖Hdot.embed (show s ≤ s + 2 * s' by linarith) u‖ ^ (1 / 2 : ℝ) *
        ‖u‖ ^ (1 / 2 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  refine hsq.trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul h1,
    ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul h2]
  simp

end Papers.arxiv_2610_23591


