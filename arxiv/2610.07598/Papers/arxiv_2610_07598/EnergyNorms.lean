module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nangao Zhang, "Stability threshold of the
   Poiseuille flow in 2D Navier-Stokes Boussinesq equations", arXiv:2610.07598,
   https://arxiv.org/abs/2610.07598. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.07598/README.md.
-/

public import Papers.arxiv_2610_07598.NonzeroOmega

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Energy Continuity, Time-Integration, and Decay Norm Equivalences

Provides time-integration of one-sided `HasDerivWithinAt` energy-dissipation inequalities on
`[0, ∞)`, `L²`-in-time Cauchy–Schwarz for square-root dissipation products, continuity of the
integrated energy functionals `totalOmegaEnergy`, `totalThetaEnergy`, `channelOmegaEnergy`, and
`channelThetaEnergySharp`, and decay/channel anisotropic Sobolev norm bounds for Nangao Zhang,
*Stability threshold of the Poiseuille flow in 2D Navier-Stokes Boussinesq equations*
(`arXiv:2610.07598`, `arXiv:2610.07598v1`), under standard Lean axioms.

## Source correspondence

Corresponds to `arXiv:2610.07598v1`, Sections 1 and 2 (`\eqref{1.6}`–`\eqref{1.7}`,
`\eqref{1.10}`–`\eqref{1.13}`, `\eqref{2.18}`–`\eqref{2.19}`, `\eqref{2.26}`–`\eqref{2.27}`).
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Complex Filter
open scoped Topology

/-! ### 1. Time Integration, Continuity of Primitives, and Cauchy–Schwarz -/

private theorem integrableOn_Icc_of_continuousOn_Ici {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {b : ℝ} : IntegrableOn f (Icc 0 b) volume :=
  (hf.mono Icc_subset_Ici_self).integrableOn_Icc

theorem continuousOn_of_exists_hasDerivWithinAt_Ici {E : ℝ → ℝ}
    (hE : ∀ τ, 0 ≤ τ → ∃ S, HasDerivWithinAt E S (Ici 0) τ) : ContinuousOn E (Ici 0) :=
  fun τ hτ ↦ (hE τ hτ).choose_spec.continuousWithinAt

theorem continuousOn_integral_Icc_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (fun t ↦ ∫ τ in Icc 0 t, f τ) (Ici 0) := by
  intro t₀ ht₀
  have hIcc : ContinuousOn (fun x ↦ ∫ τ in Icc 0 x, f τ) (Icc 0 (t₀ + 1)) :=
    intervalIntegral.continuousOn_primitive_Icc (integrableOn_Icc_of_continuousOn_Ici hf)
  have hmem : Icc 0 (t₀ + 1) ∈ 𝓝[Ici 0] t₀ := by
    refine mem_nhdsWithin.mpr ⟨Iio (t₀ + 1), isOpen_Iio, by simp, ?_⟩
    intro x hx
    exact ⟨hx.2, hx.1.le⟩
  exact (hIcc t₀ ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin hmem

theorem integral_Icc_zero_self (f : ℝ → ℝ) : ∫ τ in Icc (0 : ℝ) 0, f τ = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le le_rfl,
    intervalIntegral.integral_same]

theorem integral_Icc_nonneg_of_nonneg {f : ℝ → ℝ} {t : ℝ}
    (hf : ∀ τ, 0 ≤ τ → 0 ≤ f τ) : 0 ≤ ∫ τ in Icc 0 t, f τ :=
  setIntegral_nonneg measurableSet_Icc fun τ hτ ↦ hf τ hτ.1

theorem integral_le_of_hasDerivWithinAt_Ici {E D B : ℝ → ℝ} {c t : ℝ} (ht : 0 ≤ t)
    (hE : ∀ τ, 0 ≤ τ → ∃ S, HasDerivWithinAt E S (Ici 0) τ ∧ S + c * D τ ≤ B τ)
    (hD : ContinuousOn D (Ici 0)) (hB : ContinuousOn B (Ici 0)) :
    E t + c * ∫ τ in Icc 0 t, D τ ≤ E 0 + ∫ τ in Icc 0 t, B τ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [integral_Icc_zero_self, integral_Icc_zero_self]; simp
  let G : ℝ → ℝ := fun s ↦
    E s + c * (∫ τ in (0 : ℝ)..s, D τ) - ∫ τ in (0 : ℝ)..s, B τ
  have hE_cont : ContinuousOn E (Icc 0 t) :=
    (continuousOn_of_exists_hasDerivWithinAt_Ici fun τ hτ ↦
      let ⟨S, hd, _⟩ := hE τ hτ
      ⟨S, hd⟩).mono Icc_subset_Ici_self
  have hD_int_t : IntegrableOn D (uIcc 0 t) volume := by
    rw [uIcc_of_le ht_pos.le]; exact integrableOn_Icc_of_continuousOn_Ici hD
  have hB_int_t : IntegrableOn B (uIcc 0 t) volume := by
    rw [uIcc_of_le ht_pos.le]; exact integrableOn_Icc_of_continuousOn_Ici hB
  have hGD_cont : ContinuousOn (fun s ↦ ∫ τ in (0 : ℝ)..s, D τ) (Icc 0 t) := by
    simpa [uIcc_of_le ht_pos.le] using intervalIntegral.continuousOn_primitive_interval hD_int_t
  have hGB_cont : ContinuousOn (fun s ↦ ∫ τ in (0 : ℝ)..s, B τ) (Icc 0 t) := by
    simpa [uIcc_of_le ht_pos.le] using intervalIntegral.continuousOn_primitive_interval hB_int_t
  have hG_cont : ContinuousOn G (Icc 0 t) := (hE_cont.add (hGD_cont.const_mul c)).sub hGB_cont
  have hG_diff_and_nonpos : ∀ s ∈ interior (Icc 0 t),
      DifferentiableAt ℝ G s ∧ deriv G s ≤ 0 := by
    intro s hs
    rw [interior_Icc] at hs
    have hIci_nhds : Ici (0 : ℝ) ∈ 𝓝 s := Ici_mem_nhds hs.1
    obtain ⟨S, hEd, hSb⟩ := hE s hs.1.le
    have hEd' : HasDerivAt E S s := hEd.hasDerivAt hIci_nhds
    have hD_ii : IntervalIntegrable D volume 0 s :=
      (hD.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs.1.le
    have hB_ii : IntervalIntegrable B volume 0 s :=
      (hB.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs.1.le
    have hD_meas : StronglyMeasurableAtFilter D (𝓝 s) volume :=
      (hD.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs.1
    have hB_meas : StronglyMeasurableAtFilter B (𝓝 s) volume :=
      (hB.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs.1
    have hD_at : ContinuousAt D s := hD.continuousAt hIci_nhds
    have hB_at : ContinuousAt B s := hB.continuousAt hIci_nhds
    have hDd : HasDerivAt (fun u ↦ ∫ τ in (0 : ℝ)..u, D τ) (D s) s :=
      intervalIntegral.integral_hasDerivAt_right hD_ii hD_meas hD_at
    have hBd : HasDerivAt (fun u ↦ ∫ τ in (0 : ℝ)..u, B τ) (B s) s :=
      intervalIntegral.integral_hasDerivAt_right hB_ii hB_meas hB_at
    have hGd : HasDerivAt G (S + c * D s - B s) s := (hEd'.add (hDd.const_mul c)).sub hBd
    refine ⟨hGd.differentiableAt, ?_⟩
    rw [hGd.deriv]
    linarith
  have hG_anti : AntitoneOn G (Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hG_cont
      (fun s hs ↦ (hG_diff_and_nonpos s hs).1.differentiableWithinAt)
      (fun s hs ↦ (hG_diff_and_nonpos s hs).2)
  have hGt := hG_anti ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
  dsimp only [G] at hGt
  rw [intervalIntegral.integral_same, intervalIntegral.integral_same,
    intervalIntegral.integral_of_le ht_pos.le, intervalIntegral.integral_of_le ht_pos.le,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at hGt
  linarith

theorem integral_sqrt_mul_sqrt_Icc_le {f g : ℝ → ℝ} {t : ℝ}
    (hf_nn : ∀ τ, 0 ≤ τ → 0 ≤ f τ) (hg_nn : ∀ τ, 0 ≤ τ → 0 ≤ g τ)
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0)) :
    ∫ τ in Icc 0 t, Real.sqrt (f τ) * Real.sqrt (g τ) ≤
      Real.sqrt (∫ τ in Icc 0 t, f τ) * Real.sqrt (∫ τ in Icc 0 t, g τ) := by
  set A : ℝ := ∫ τ in Icc 0 t, f τ
  set B : ℝ := ∫ τ in Icc 0 t, g τ
  have hA_nn : 0 ≤ A := integral_Icc_nonneg_of_nonneg hf_nn
  have hB_nn : 0 ≤ B := integral_Icc_nonneg_of_nonneg hg_nn
  have hf_int : IntegrableOn f (Icc 0 t) volume := integrableOn_Icc_of_continuousOn_Ici hf
  have hg_int : IntegrableOn g (Icc 0 t) volume := integrableOn_Icc_of_continuousOn_Ici hg
  have hfg_cont : ContinuousOn (fun τ ↦ Real.sqrt (f τ) * Real.sqrt (g τ)) (Icc 0 t) :=
    (hf.mono Icc_subset_Ici_self).sqrt.mul (hg.mono Icc_subset_Ici_self).sqrt
  have hfg_int : IntegrableOn (fun τ ↦ Real.sqrt (f τ) * Real.sqrt (g τ)) (Icc 0 t) volume :=
    hfg_cont.integrableOn_Icc
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hae : f =ᵐ[volume.restrict (Icc 0 t)] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Icc
        fun τ hτ ↦ hf_nn τ hτ.1) hf_int).mp hA0.symm
    have hprod_ae : (fun τ ↦ Real.sqrt (f τ) * Real.sqrt (g τ)) =ᵐ[volume.restrict (Icc 0 t)] 0 :=
      hae.mono fun τ hτ ↦ by simp [hτ]
    rw [← hA0, Real.sqrt_zero, zero_mul, integral_eq_zero_of_ae hprod_ae]
  rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
  · have hae : g =ᵐ[volume.restrict (Icc 0 t)] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Icc
        fun τ hτ ↦ hg_nn τ hτ.1) hg_int).mp hB0.symm
    have hprod_ae : (fun τ ↦ Real.sqrt (f τ) * Real.sqrt (g τ)) =ᵐ[volume.restrict (Icc 0 t)] 0 :=
      hae.mono fun τ hτ ↦ by simp [hτ]
    rw [← hB0, Real.sqrt_zero, mul_zero, integral_eq_zero_of_ae hprod_ae]
  let c : ℝ := Real.sqrt B / Real.sqrt A
  have hc_pos : 0 < c := div_pos (Real.sqrt_pos.mpr hB_pos) (Real.sqrt_pos.mpr hA_pos)
  have hpt : ∀ τ ∈ Icc 0 t,
      2 * (Real.sqrt (f τ) * Real.sqrt (g τ)) ≤ c * f τ + c⁻¹ * g τ := by
    intro τ hτ
    have hsq : 0 ≤ (Real.sqrt c * Real.sqrt (f τ) - (Real.sqrt c)⁻¹ * Real.sqrt (g τ)) ^ 2 :=
      sq_nonneg _
    have hc_sq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc_pos.le
    have hcf : Real.sqrt (f τ) * Real.sqrt (f τ) = f τ := Real.mul_self_sqrt (hf_nn τ hτ.1)
    have hcg : Real.sqrt (g τ) * Real.sqrt (g τ) = g τ := Real.mul_self_sqrt (hg_nn τ hτ.1)
    have hsc_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
    have hprod_eq : (Real.sqrt c * Real.sqrt (f τ) - (Real.sqrt c)⁻¹ * Real.sqrt (g τ)) ^ 2 =
        c * f τ + c⁻¹ * g τ - 2 * (Real.sqrt (f τ) * Real.sqrt (g τ)) := by
      calc (Real.sqrt c * Real.sqrt (f τ) - (Real.sqrt c)⁻¹ * Real.sqrt (g τ)) ^ 2
          = (Real.sqrt c * Real.sqrt c) * (Real.sqrt (f τ) * Real.sqrt (f τ)) +
              (Real.sqrt c * Real.sqrt c)⁻¹ * (Real.sqrt (g τ) * Real.sqrt (g τ)) -
              2 * (Real.sqrt c * (Real.sqrt c)⁻¹) * (Real.sqrt (f τ) * Real.sqrt (g τ)) := by
            ring
        _ = c * f τ + c⁻¹ * g τ - 2 * (Real.sqrt (f τ) * Real.sqrt (g τ)) := by
            rw [hc_sq, hcf, hcg, mul_inv_cancel₀ hsc_ne, mul_one]
    linarith
  have hf_add : IntegrableOn (fun τ ↦ c * f τ + c⁻¹ * g τ) (Icc 0 t) volume :=
    (hf_int.const_mul c).add (hg_int.const_mul c⁻¹)
  have hmono := setIntegral_mono_on (hfg_int.const_mul 2) hf_add measurableSet_Icc hpt
  have hadd : ∫ τ in Icc 0 t, (c * f τ + c⁻¹ * g τ) = c * A + c⁻¹ * B := by
    rw [integral_add (hf_int.const_mul c) (hg_int.const_mul c⁻¹),
      integral_const_mul, integral_const_mul]
  rw [integral_const_mul, hadd] at hmono
  have hrhs : c * A + c⁻¹ * B = 2 * (Real.sqrt A * Real.sqrt B) := by
    have hsA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
    have hsB_ne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
    dsimp [c]
    rw [inv_div]
    field_simp [hsA_ne, hsB_ne]
    rw [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
    ring
  linarith

/-! ### 2. `channelThetaEnergySharp` and Continuity of Integrated Energy Functionals -/

/-- Channel-weighted integrated temperature functional with the sharp `2^(-14)` dissipation
coefficient matching `nonzeroThetaEnergy_2_17` (`\eqref{2.17}`) and `prop2_3_theta`. -/
noncomputable def channelThetaEnergySharp (ν μ m δ₀ : ℝ)
    (θ₀ : ℝ → ℝ → ℝ) (θk : ℝ → ℤ → ℝ → ℂ) (t : ℝ) : ℝ :=
  Real.exp (2 * δ₀ * kappaMin ν μ * t) * zeroThetaEnergy .channel μ (θ₀ t) +
    nonzeroThetaEnergy .channel ν μ m δ₀ t (θk t) +
    (2 : ℝ) ^ (-14 : ℤ) * ∫ τ in Set.Icc 0 t,
      (Real.exp (2 * δ₀ * kappaMin ν μ * τ) * zeroThetaDissipation .channel μ (θ₀ τ) +
        nonzeroThetaDissipation .channel ν μ m δ₀ τ (θk τ))

theorem channelThetaEnergySharp_def (ν μ m δ₀ : ℝ)
    (θ₀ : ℝ → ℝ → ℝ) (θk : ℝ → ℤ → ℝ → ℂ) (t : ℝ) :
    channelThetaEnergySharp ν μ m δ₀ θ₀ θk t =
      Real.exp (2 * δ₀ * kappaMin ν μ * t) * zeroThetaEnergy .channel μ (θ₀ t) +
        nonzeroThetaEnergy .channel ν μ m δ₀ t (θk t) +
        (2 : ℝ) ^ (-14 : ℤ) * ∫ τ in Set.Icc 0 t,
          (Real.exp (2 * δ₀ * kappaMin ν μ * τ) * zeroThetaDissipation .channel μ (θ₀ τ) +
            nonzeroThetaDissipation .channel ν μ m δ₀ τ (θk τ)) := by rfl

theorem channelThetaEnergySharp_zero_eq (ν μ m δ₀ : ℝ)
    (θ₀ : ℝ → ℝ → ℝ) (θk : ℝ → ℤ → ℝ → ℂ) :
    channelThetaEnergySharp ν μ m δ₀ θ₀ θk 0 =
      totalThetaEnergy .channel ν μ m δ₀ θ₀ θk 0 := by
  rw [channelThetaEnergySharp_def, totalThetaEnergy_def, mul_zero, Real.exp_zero, one_mul,
    integral_Icc_zero_self, integral_Icc_zero_self]

theorem channelOmegaEnergy_zero_eq (ν μ m δ₀ : ℝ)
    (ω₀ : ℝ → ℝ → ℝ) (ωk φk : ℝ → ℤ → ℝ → ℂ) :
    channelOmegaEnergy ν μ m δ₀ ω₀ ωk φk 0 =
      totalOmegaEnergy .channel ν μ m δ₀ ω₀ ωk φk 0 := by
  rw [channelOmegaEnergy_def, totalOmegaEnergy_def, mul_zero, Real.exp_zero, one_mul,
    integral_Icc_zero_self, integral_Icc_zero_self]

private theorem zeroOmegaEnergy_nonneg (D : VerticalDomain) {ν : ℝ} (hν : 0 ≤ ν)
    (ω₀ : ℝ → ℝ) : 0 ≤ zeroOmegaEnergy D ν ω₀ := by
  rw [zeroOmegaEnergy_def]
  positivity [yNormSq_nonneg D ω₀, yNormSq_nonneg D (fun y ↦ y * dyFun ω₀ y),
    yNormSq_nonneg D (dyFun ω₀)]

private theorem zeroThetaEnergy_nonneg (D : VerticalDomain) {μ : ℝ} (hμ : 0 ≤ μ)
    (θ₀ : ℝ → ℝ) : 0 ≤ zeroThetaEnergy D μ θ₀ := by
  rw [zeroThetaEnergy_def]
  positivity [yNormSq_nonneg D θ₀, yNormSq_nonneg D (fun y ↦ y * dyFun θ₀ y),
    yNormSq_nonneg D (dyFun θ₀)]

private theorem zeroOmegaDissipation_nonneg (D : VerticalDomain) {ν : ℝ} (hν : 0 ≤ ν)
    (ω₀ : ℝ → ℝ) : 0 ≤ zeroOmegaDissipation D ν ω₀ := by
  rw [zeroOmegaDissipation_def]
  positivity [yNormSq_nonneg D (dyFun ω₀), yNormSq_nonneg D (fun y ↦ y * dyyFun ω₀ y),
    yNormSq_nonneg D (dyyFun ω₀)]

private theorem zeroThetaDissipation_nonneg (D : VerticalDomain) {μ : ℝ} (hμ : 0 ≤ μ)
    (θ₀ : ℝ → ℝ) : 0 ≤ zeroThetaDissipation D μ θ₀ := by
  rw [zeroThetaDissipation_def]
  positivity [yNormSq_nonneg D (dyFun θ₀), yNormSq_nonneg D (fun y ↦ y * dyyFun θ₀ y),
    yNormSq_nonneg D (dyyFun θ₀)]

theorem totalOmegaEnergy_nonneg {D : VerticalDomain} {ν μ m δ₀ t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t)
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ) :
    0 ≤ totalOmegaEnergy D ν μ m δ₀ (fun s ↦ zeroModeReal (ω s)) (fun s ↦ xMode (ω s))
      (fun s ↦ xMode (φ s)) t := by
  rw [totalOmegaEnergy_def]
  have hE0 := zeroOmegaEnergy_nonneg D hν.le (zeroModeReal (ω t))
  have hEnz := nonzeroOmegaEnergy_nonneg hν
    (fun k hk ↦ (hsol.isSingleModeEvolution hk).reg_ω t ht)
    (μ := μ) (m := m) (δ₀ := δ₀) (t := t) (φk := xMode (φ t))
  have hint : 0 ≤ ∫ τ in Icc 0 t, (zeroOmegaDissipation D ν (zeroModeReal (ω τ)) +
      nonzeroOmegaDissipation D ν μ m δ₀ τ (xMode (ω τ)) (xMode (φ τ))) :=
    integral_Icc_nonneg_of_nonneg fun τ _ ↦
      add_nonneg (zeroOmegaDissipation_nonneg D hν.le _)
        (nonzeroOmegaDissipation_nonneg hν.le _ _)
  positivity

theorem totalThetaEnergy_nonneg {D : VerticalDomain} {ν μ m δ₀ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t)
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ) :
    0 ≤ totalThetaEnergy D ν μ m δ₀ (fun s ↦ zeroModeReal (θ s)) (fun s ↦ xMode (θ s)) t := by
  rw [totalThetaEnergy_def]
  have hE0 := zeroThetaEnergy_nonneg D hμ.le (zeroModeReal (θ t))
  have hEnz := nonzeroThetaEnergy_nonneg hμ
    (fun k hk ↦ (hsol.isSingleModeEvolution hk).reg_θ t ht)
    (ν := ν) (m := m) (δ₀ := δ₀) (t := t)
  have hint : 0 ≤ ∫ τ in Icc 0 t, (zeroThetaDissipation D μ (zeroModeReal (θ τ)) +
      nonzeroThetaDissipation D ν μ m δ₀ τ (xMode (θ τ))) :=
    integral_Icc_nonneg_of_nonneg fun τ _ ↦
      add_nonneg (zeroThetaDissipation_nonneg D hμ.le _)
        (nonzeroThetaDissipation_nonneg hμ.le _)
  positivity

theorem channelOmegaEnergy_nonneg {ν μ m δ₀ t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t)
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution .channel ν μ m u ω φ θ) :
    0 ≤ channelOmegaEnergy ν μ m δ₀ (fun s ↦ zeroModeReal (ω s)) (fun s ↦ xMode (ω s))
      (fun s ↦ xMode (φ s)) t := by
  rw [channelOmegaEnergy_def]
  have hE0 := zeroOmegaEnergy_nonneg .channel hν.le (zeroModeReal (ω t))
  have hEnz := nonzeroOmegaEnergy_nonneg hν
    (fun k hk ↦ (hsol.isSingleModeEvolution hk).reg_ω t ht)
    (μ := μ) (m := m) (δ₀ := δ₀) (t := t) (φk := xMode (φ t))
  have hint : 0 ≤ ∫ τ in Icc 0 t, (Real.exp (2 * δ₀ * kappaMin ν μ * τ) *
      zeroOmegaDissipation .channel ν (zeroModeReal (ω τ)) +
      nonzeroOmegaDissipation .channel ν μ m δ₀ τ (xMode (ω τ)) (xMode (φ τ))) :=
    integral_Icc_nonneg_of_nonneg fun τ _ ↦
      add_nonneg (mul_nonneg (Real.exp_pos _).le (zeroOmegaDissipation_nonneg .channel hν.le _))
        (nonzeroOmegaDissipation_nonneg hν.le _ _)
  positivity [Real.exp_pos (2 * δ₀ * kappaMin ν μ * t)]

theorem channelThetaEnergySharp_nonneg {ν μ m δ₀ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t)
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution .channel ν μ m u ω φ θ) :
    0 ≤ channelThetaEnergySharp ν μ m δ₀ (fun s ↦ zeroModeReal (θ s)) (fun s ↦ xMode (θ s)) t := by
  rw [channelThetaEnergySharp_def]
  have hE0 := zeroThetaEnergy_nonneg .channel hμ.le (zeroModeReal (θ t))
  have hEnz := nonzeroThetaEnergy_nonneg hμ
    (fun k hk ↦ (hsol.isSingleModeEvolution hk).reg_θ t ht)
    (ν := ν) (m := m) (δ₀ := δ₀) (t := t)
  have hint : 0 ≤ ∫ τ in Icc 0 t, (Real.exp (2 * δ₀ * kappaMin ν μ * τ) *
      zeroThetaDissipation .channel μ (zeroModeReal (θ τ)) +
      nonzeroThetaDissipation .channel ν μ m δ₀ τ (xMode (θ τ))) :=
    integral_Icc_nonneg_of_nonneg fun τ _ ↦
      add_nonneg (mul_nonneg (Real.exp_pos _).le (zeroThetaDissipation_nonneg .channel hμ.le _))
        (nonzeroThetaDissipation_nonneg hμ.le _)
  positivity [Real.exp_pos (2 * δ₀ * kappaMin ν μ * t)]

theorem channelThetaEnergy_le_four_mul_sharp {ν μ m δ₀ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t)
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution .channel ν μ m u ω φ θ) :
    channelThetaEnergy ν μ m δ₀ (fun s ↦ zeroModeReal (θ s)) (fun s ↦ xMode (θ s)) t ≤
      4 * channelThetaEnergySharp ν μ m δ₀ (fun s ↦ zeroModeReal (θ s))
        (fun s ↦ xMode (θ s)) t := by
  rw [channelThetaEnergy_def, channelThetaEnergySharp_def]
  have hE0 := mul_nonneg (Real.exp_pos (2 * δ₀ * kappaMin ν μ * t)).le
    (zeroThetaEnergy_nonneg .channel hμ.le (zeroModeReal (θ t)))
  have hEnz := nonzeroThetaEnergy_nonneg hμ
    (fun k hk ↦ (hsol.isSingleModeEvolution hk).reg_θ t ht)
    (ν := ν) (m := m) (δ₀ := δ₀) (t := t)
  have h4 : (2 : ℝ) ^ (-12 : ℤ) = 4 * (2 : ℝ) ^ (-14 : ℤ) := by norm_num
  rw [h4]
  linarith

theorem continuousOn_nonzeroOmegaDissipation {D : VerticalDomain} {ν μ m δ₀ : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ) :
    ContinuousOn (fun τ ↦ nonzeroOmegaDissipation D ν μ m δ₀ τ (xMode (ω τ)) (xMode (φ τ)))
      (Ici 0) := by
  have heq : (fun τ ↦ nonzeroOmegaDissipation D ν μ m δ₀ τ (xMode (ω τ)) (xMode (φ τ))) =
      fun τ ↦ Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * τ) *
        ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
          modeOmegaDissipation D ν k.1 (xMode (ω τ) k.1) (xMode (φ τ) k.1) :=
    funext fun τ ↦ nonzeroOmegaDissipation_def D ν μ m δ₀ τ (xMode (ω τ)) (xMode (φ τ))
  rw [heq]
  exact (by fun_prop : Continuous fun τ : ℝ ↦
    Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * τ)).continuousOn.mul
      hsol.continuousOn_unweighted_omegaDissipation

theorem continuousOn_nonzeroThetaDissipation {D : VerticalDomain} {ν μ m δ₀ : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ) :
    ContinuousOn (fun τ ↦ nonzeroThetaDissipation D ν μ m δ₀ τ (xMode (θ τ))) (Ici 0) := by
  have heq : (fun τ ↦ nonzeroThetaDissipation D ν μ m δ₀ τ (xMode (θ τ))) =
      fun τ ↦ Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * τ) *
        ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
          modeThetaDissipation D μ k.1 (xMode (θ τ) k.1) :=
    funext fun τ ↦ nonzeroThetaDissipation_def D ν μ m δ₀ τ (xMode (θ τ))
  rw [heq]
  exact (by fun_prop : Continuous fun τ : ℝ ↦
    Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * τ)).continuousOn.mul
      hsol.continuousOn_unweighted_thetaDissipation

theorem continuousOn_totalOmegaEnergy {D : VerticalDomain} {ν μ m δ₀ : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    (hν : 0 < ν) (hμ : 0 < μ) (hν1 : ν ≤ 1) (hμ1 : μ ≤ 1)
    (hm : 1 / 2 < m) (hδ₀ : 0 ≤ δ₀) (hδ_le : δ₀ ≤ (2 : ℝ) ^ (-16 : ℤ)) :
    ContinuousOn (totalOmegaEnergy D ν μ m δ₀ (fun s ↦ zeroModeReal (ω s))
      (fun s ↦ xMode (ω s)) (fun s ↦ xMode (φ s))) (Ici 0) := by
  have hE0 : ContinuousOn (fun s ↦ zeroOmegaEnergy D ν (zeroModeReal (ω s))) (Ici 0) :=
    continuousOn_of_exists_hasDerivWithinAt_Ici fun τ hτ ↦
      let ⟨S, hd, _⟩ := prop2_1_omega hsol hν hμ.le hm hδ₀ hτ
      ⟨S, hd⟩
  have hEnz : ContinuousOn (fun s ↦ nonzeroOmegaEnergy D ν μ m δ₀ s (xMode (ω s)) (xMode (φ s)))
      (Ici 0) :=
    continuousOn_of_exists_hasDerivWithinAt_Ici fun τ hτ ↦
      let ⟨S, hd, _⟩ := nonzeroOmegaEnergy_2_16 hsol hν hμ hν1 hμ1 hm hδ₀ hδ_le hτ
      ⟨S, hd⟩
  have hint : ContinuousOn (fun t ↦ ∫ τ in Icc 0 t,
      (zeroOmegaDissipation D ν (zeroModeReal (ω τ)) +
        nonzeroOmegaDissipation D ν μ m δ₀ τ (xMode (ω τ)) (xMode (φ τ)))) (Ici 0) :=
    continuousOn_integral_Icc_of_continuousOn
      (hsol.continuousOn_zeroOmegaDissipation.add (continuousOn_nonzeroOmegaDissipation hsol))
  exact ((hE0.add hEnz).add (hint.const_mul (1 / 4 : ℝ))).congr
    fun t _ ↦ by dsimp; rw [totalOmegaEnergy_def]

theorem continuousOn_totalThetaEnergy {D : VerticalDomain} {ν μ m δ₀ : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    (hν : 0 < ν) (hμ : 0 < μ) (hν1 : ν ≤ 1) (hμ1 : μ ≤ 1)
    (hm : 1 / 2 < m) (hδ₀ : 0 ≤ δ₀) (hδ_le : δ₀ ≤ (2 : ℝ) ^ (-16 : ℤ)) :
    ContinuousOn (totalThetaEnergy D ν μ m δ₀ (fun s ↦ zeroModeReal (θ s))
      (fun s ↦ xMode (θ s))) (Ici 0) := by
  have hE0 : ContinuousOn (fun s ↦ zeroThetaEnergy D μ (zeroModeReal (θ s))) (Ici 0) :=
    continuousOn_of_exists_hasDerivWithinAt_Ici fun τ hτ ↦
      let ⟨S, hd, _⟩ := prop2_1_theta hsol hν hμ hm hδ₀ hτ
      ⟨S, hd⟩
  have hEnz : ContinuousOn (fun s ↦ nonzeroThetaEnergy D ν μ m δ₀ s (xMode (θ s))) (Ici 0) :=
    continuousOn_of_exists_hasDerivWithinAt_Ici fun τ hτ ↦
      let ⟨S, hd, _⟩ := nonzeroThetaEnergy_2_17 hsol hν hμ hν1 hμ1 hm hδ₀ hδ_le hτ
      ⟨S, hd⟩
  have hint : ContinuousOn (fun t ↦ ∫ τ in Icc 0 t,
      (zeroThetaDissipation D μ (zeroModeReal (θ τ)) +
        nonzeroThetaDissipation D ν μ m δ₀ τ (xMode (θ τ)))) (Ici 0) :=
    continuousOn_integral_Icc_of_continuousOn
      (hsol.continuousOn_zeroThetaDissipation.add (continuousOn_nonzeroThetaDissipation hsol))
  exact ((hE0.add hEnz).add (hint.const_mul ((2 : ℝ) ^ (-14 : ℤ)))).congr
    fun t _ ↦ by dsimp; rw [totalThetaEnergy_def]

theorem continuousOn_channelOmegaEnergy {ν μ m δ₀ : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution .channel ν μ m u ω φ θ)
    (hν : 0 < ν) (hμ : 0 < μ) (hν1 : ν ≤ 1) (hμ1 : μ ≤ 1)
    (hm : 1 / 2 < m) (hδ₀ : 0 ≤ δ₀) (hδ_le : δ₀ ≤ (2 : ℝ) ^ (-16 : ℤ)) :
    ContinuousOn (channelOmegaEnergy ν μ m δ₀ (fun s ↦ zeroModeReal (ω s))
      (fun s ↦ xMode (ω s)) (fun s ↦ xMode (φ s))) (Ici 0) := by
  have hδ16 : δ₀ ≤ 1 / 6 := hδ_le.trans (by norm_num)
  have hκ4 : kappaMin ν μ ≤ 4 := by rw [kappaMin_apply]; exact (min_le_left _ _).trans (by linarith)
  have hE0 : ContinuousOn (fun s ↦ Real.exp (2 * δ₀ * kappaMin ν μ * s) *
      zeroOmegaEnergy .channel ν (zeroModeReal (ω s))) (Ici 0) :=
    continuousOn_of_exists_hasDerivWithinAt_Ici fun τ hτ ↦
      let ⟨S, hd, _⟩ := prop2_3_omega hsol hν hμ.le hm hδ₀ hδ16 hκ4 hτ
      ⟨S, hd⟩
  have hEnz : ContinuousOn (fun s ↦ nonzeroOmegaEnergy .channel ν μ m δ₀ s
      (xMode (ω s)) (xMode (φ s))) (Ici 0) :=
    continuousOn_of_exists_hasDerivWithinAt_Ici fun τ hτ ↦
      let ⟨S, hd, _⟩ := nonzeroOmegaEnergy_2_16 hsol hν hμ hν1 hμ1 hm hδ₀ hδ_le hτ
      ⟨S, hd⟩
  have hD0 : ContinuousOn (fun τ ↦ Real.exp (2 * δ₀ * kappaMin ν μ * τ) *
      zeroOmegaDissipation .channel ν (zeroModeReal (ω τ))) (Ici 0) :=
    (by fun_prop : Continuous fun τ : ℝ ↦
      Real.exp (2 * δ₀ * kappaMin ν μ * τ)).continuousOn.mul hsol.continuousOn_zeroOmegaDissipation
  have hint : ContinuousOn (fun t ↦ ∫ τ in Icc 0 t,
      (Real.exp (2 * δ₀ * kappaMin ν μ * τ) *
        zeroOmegaDissipation .channel ν (zeroModeReal (ω τ)) +
        nonzeroOmegaDissipation .channel ν μ m δ₀ τ (xMode (ω τ)) (xMode (φ τ)))) (Ici 0) :=
    continuousOn_integral_Icc_of_continuousOn (hD0.add (continuousOn_nonzeroOmegaDissipation hsol))
  exact ((hE0.add hEnz).add (hint.const_mul (1 / 4 : ℝ))).congr
    fun t _ ↦ by dsimp; rw [channelOmegaEnergy_def]

theorem continuousOn_channelThetaEnergySharp {ν μ m δ₀ : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution .channel ν μ m u ω φ θ)
    (hν : 0 < ν) (hμ : 0 < μ) (hν1 : ν ≤ 1) (hμ1 : μ ≤ 1)
    (hm : 1 / 2 < m) (hδ₀ : 0 ≤ δ₀) (hδ_le : δ₀ ≤ (2 : ℝ) ^ (-16 : ℤ)) :
    ContinuousOn (channelThetaEnergySharp ν μ m δ₀ (fun s ↦ zeroModeReal (θ s))
      (fun s ↦ xMode (θ s))) (Ici 0) := by
  have hδ16 : δ₀ ≤ 1 / 6 := hδ_le.trans (by norm_num)
  have hκ4 : kappaMin ν μ ≤ 4 := by rw [kappaMin_apply]; exact (min_le_left _ _).trans (by linarith)
  have hE0 : ContinuousOn (fun s ↦ Real.exp (2 * δ₀ * kappaMin ν μ * s) *
      zeroThetaEnergy .channel μ (zeroModeReal (θ s))) (Ici 0) :=
    continuousOn_of_exists_hasDerivWithinAt_Ici fun τ hτ ↦
      let ⟨S, hd, _⟩ := prop2_3_theta hsol hν hμ hm hδ₀ hδ16 hκ4 hτ
      ⟨S, hd⟩
  have hEnz : ContinuousOn (fun s ↦ nonzeroThetaEnergy .channel ν μ m δ₀ s
      (xMode (θ s))) (Ici 0) :=
    continuousOn_of_exists_hasDerivWithinAt_Ici fun τ hτ ↦
      let ⟨S, hd, _⟩ := nonzeroThetaEnergy_2_17 hsol hν hμ hν1 hμ1 hm hδ₀ hδ_le hτ
      ⟨S, hd⟩
  have hD0 : ContinuousOn (fun τ ↦ Real.exp (2 * δ₀ * kappaMin ν μ * τ) *
      zeroThetaDissipation .channel μ (zeroModeReal (θ τ))) (Ici 0) :=
    (by fun_prop : Continuous fun τ : ℝ ↦
      Real.exp (2 * δ₀ * kappaMin ν μ * τ)).continuousOn.mul hsol.continuousOn_zeroThetaDissipation
  have hint : ContinuousOn (fun t ↦ ∫ τ in Icc 0 t,
      (Real.exp (2 * δ₀ * kappaMin ν μ * τ) *
        zeroThetaDissipation .channel μ (zeroModeReal (θ τ)) +
        nonzeroThetaDissipation .channel ν μ m δ₀ τ (xMode (θ τ)))) (Ici 0) :=
    continuousOn_integral_Icc_of_continuousOn (hD0.add (continuousOn_nonzeroThetaDissipation hsol))
  exact ((hE0.add hEnz).add (hint.const_mul ((2 : ℝ) ^ (-14 : ℤ)))).congr
    fun t _ ↦ by dsimp; rw [channelThetaEnergySharp_def]

/-! ### 3. Initial and Decay Anisotropic Sobolev Norm Equivalences -/

theorem yNorm_le_sqrt_two_mul_zeroOmegaEnergy {D : VerticalDomain} {ν : ℝ} (hν : 0 ≤ ν)
    (ω₀ : ℝ → ℝ) : yNorm D ω₀ ≤ Real.sqrt 2 * Real.sqrt (zeroOmegaEnergy D ν ω₀) := by
  have hsq : yNormSq D ω₀ ≤ 2 * zeroOmegaEnergy D ν ω₀ := by
    rw [zeroOmegaEnergy_def]
    have h1 := yNormSq_nonneg D (fun y ↦ y * dyFun ω₀ y)
    have h2 := mul_nonneg (Real.rpow_nonneg hν (1 / 2 : ℝ)) (yNormSq_nonneg D (dyFun ω₀))
    linarith
  calc yNorm D ω₀ = Real.sqrt (yNormSq D ω₀) := yNorm_def D ω₀
    _ ≤ Real.sqrt (2 * zeroOmegaEnergy D ν ω₀) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 2 * Real.sqrt (zeroOmegaEnergy D ν ω₀) := Real.sqrt_mul zero_le_two _

private theorem zeroChannelNorm_le_abstract {D : VerticalDomain} {α : ℝ} (hα : 0 < α)
    (g : ℝ → ℝ) :
    (yNorm D g + α ^ (1 / 4 : ℝ) * yNorm D (dyFun g)) + yNorm D (fun y ↦ y * dyFun g y) ≤
      5 * Real.sqrt ((1 / 4 : ℝ) * (2 * yNormSq D g + yNormSq D (fun y ↦ y * dyFun g y) +
        2 * α ^ (1 / 2 : ℝ) * yNormSq D (dyFun g))) := by
  let E := (1 / 4 : ℝ) * (2 * yNormSq D g + yNormSq D (fun y ↦ y * dyFun g y) +
    2 * α ^ (1 / 2 : ℝ) * yNormSq D (dyFun g))
  have hnn1 : 0 ≤ yNormSq D g := yNormSq_nonneg D g
  have hnn2 : 0 ≤ yNormSq D (fun y ↦ y * dyFun g y) := yNormSq_nonneg D _
  have hnn3 : 0 ≤ yNormSq D (dyFun g) := yNormSq_nonneg D _
  have hE1 : yNormSq D g ≤ 2 * E := by
    dsimp [E]; have := mul_nonneg (Real.rpow_nonneg hα.le (1 / 2 : ℝ)) hnn3; linarith
  have hE2 : α ^ (1 / 2 : ℝ) * yNormSq D (dyFun g) ≤ 2 * E := by
    dsimp [E]; linarith
  have hE3 : yNormSq D (fun y ↦ y * dyFun g y) ≤ 4 * E := by
    dsimp [E]; have := mul_nonneg (Real.rpow_nonneg hα.le (1 / 2 : ℝ)) hnn3; linarith
  have h1 : yNorm D g ≤ Real.sqrt 2 * Real.sqrt E := by
    rw [yNorm_def, ← Real.sqrt_mul zero_le_two]; exact Real.sqrt_le_sqrt hE1
  have h2 : α ^ (1 / 4 : ℝ) * yNorm D (dyFun g) ≤ Real.sqrt 2 * Real.sqrt E := by
    have hrp : (α ^ (1 / 4 : ℝ)) ^ 2 = α ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hα.le]; congr 1; norm_num
    rw [yNorm_def, ← Real.sqrt_sq (Real.rpow_nonneg hα.le (1 / 4 : ℝ)), hrp,
      ← Real.sqrt_mul (Real.rpow_nonneg hα.le (1 / 2 : ℝ)), ← Real.sqrt_mul zero_le_two]
    exact Real.sqrt_le_sqrt hE2
  have h3 : yNorm D (fun y ↦ y * dyFun g y) ≤ 2 * Real.sqrt E := by
    rw [yNorm_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) ^ 2 = 4 by norm_num,
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_le_sqrt hE3
  have hE_nn : 0 ≤ E := by
    dsimp [E]; positivity
  have hs2 : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith [mul_le_mul_of_nonneg_right hs2 (Real.sqrt_nonneg E)]

theorem zeroOmegaChannelNorm_le {ν : ℝ} (hν : 0 < ν) (ω₀ : ℝ → ℝ) :
    zeroOmegaChannelNorm ν ω₀ ≤ 5 * Real.sqrt (zeroOmegaEnergy .channel ν ω₀) := by
  rw [zeroOmegaChannelNorm_def, zeroOmegaEnergy_def]
  exact zeroChannelNorm_le_abstract hν ω₀

theorem zeroThetaChannelNorm_le {μ : ℝ} (hμ : 0 < μ) (θ₀ : ℝ → ℝ) :
    zeroThetaChannelNorm μ θ₀ ≤ 5 * Real.sqrt (zeroThetaEnergy .channel μ θ₀) := by
  rw [zeroThetaChannelNorm_def, zeroThetaEnergy_def]
  exact zeroChannelNorm_le_abstract hμ θ₀

/-- Explicit `m`-dependent constant in `nonzeroOmegaDecayNorm_le` and `nonzeroThetaDecayNorm_le`. -/
noncomputable def nonzeroDecayConst (m : ℝ) : ℝ :=
  Real.sqrt (2 ^ (m + 1 : ℝ)) + 32 * Real.sqrt (2 ^ (m - 1 / 4 : ℝ)) + 64

theorem nonzeroDecayConst_def (m : ℝ) :
    nonzeroDecayConst m =
      Real.sqrt (2 ^ (m + 1 : ℝ)) + 32 * Real.sqrt (2 ^ (m - 1 / 4 : ℝ)) + 64 := by rfl

theorem nonzeroDecayConst_pos (m : ℝ) : 0 < nonzeroDecayConst m := by
  rw [nonzeroDecayConst_def]
  positivity

private theorem japBracket_two_rpow_le {p : ℝ} (hp : 0 ≤ p) {k : ℤ} (hk : k ≠ 0) :
    (japBracket (k : ℝ) ^ p) ^ 2 ≤ (2 : ℝ) ^ p * |(k : ℝ)| ^ (2 * p) := by
  have hk_pos : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have hj := japBracket_le_sqrt_two_mul_abs hk
  have hp1 := Real.rpow_le_rpow (japBracket_pos (k : ℝ)).le hj hp
  have hp2 := pow_le_pow_left₀ (Real.rpow_nonneg (japBracket_pos (k : ℝ)).le p) hp1 2
  have h2a : ((Real.sqrt 2) ^ p) ^ 2 = (2 : ℝ) ^ p := by
    rw [sq, ← Real.rpow_add (Real.sqrt_pos.mpr zero_lt_two), ← two_mul,
      Real.rpow_mul (Real.sqrt_nonneg 2), Real.rpow_two, Real.sq_sqrt zero_le_two]
  have h2b : (|(k : ℝ)| ^ p) ^ 2 = |(k : ℝ)| ^ (2 * p) := by
    rw [sq, ← Real.rpow_add hk_pos, ← two_mul]
  calc (japBracket (k : ℝ) ^ p) ^ 2
      ≤ ((Real.sqrt 2 * |(k : ℝ)|) ^ p) ^ 2 := hp2
    _ = ((Real.sqrt 2) ^ p) ^ 2 * (|(k : ℝ)| ^ p) ^ 2 := by
        rw [Real.mul_rpow (Real.sqrt_nonneg 2) hk_pos.le, mul_pow]
    _ = (2 : ℝ) ^ p * |(k : ℝ)| ^ (2 * p) := by rw [h2a, h2b]

private theorem abs_two_rpow_le_japBracket {p : ℝ} (hp : 0 ≤ p) (k : ℤ) :
    |(k : ℝ)| ^ (2 * p) ≤ (japBracket (k : ℝ) ^ p) ^ 2 := by
  have h1 := Real.rpow_le_rpow (abs_nonneg _) (abs_le_japBracket (k : ℝ)) hp
  have h2 := pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _) h1 2
  have heq : (|(k : ℝ)| ^ p) ^ 2 = |(k : ℝ)| ^ (2 * p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; congr 1; ring
  exact heq ▸ h2

private theorem nonzeroPlancherel_sq_le {D : VerticalDomain} {w : ℤ → ℝ}
    {gk : ℤ → ℝ → ℂ} {E c : ℝ} (hc : 0 ≤ c) {F : {k : ℤ // k ≠ 0} → ℝ}
    (hF : Summable F) (hF_sum : ∑' k, F k ≤ E)
    (hpt : ∀ k : {k : ℤ // k ≠ 0}, (w k.1) ^ 2 * yNormSq D (gk k.1) ≤ c * F k) :
    nonzeroPlancherelNorm D w gk ≤ Real.sqrt c * Real.sqrt E := by
  have hnn : ∀ k : {k : ℤ // k ≠ 0}, 0 ≤ (w k.1) ^ 2 * yNormSq D (gk k.1) := fun k ↦
    mul_nonneg (sq_nonneg _) (yNormSq_nonneg D _)
  have hsum : Summable fun k : {k : ℤ // k ≠ 0} ↦ (w k.1) ^ 2 * yNormSq D (gk k.1) :=
    Summable.of_nonneg_of_le hnn hpt (hF.mul_left c)
  have hts : ∑' k : {k : ℤ // k ≠ 0}, (w k.1) ^ 2 * yNormSq D (gk k.1) ≤ c * E := by
    refine (hsum.tsum_mono (hF.mul_left c) hpt).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hF_sum hc
  rw [nonzeroPlancherelNorm_def, ← Real.sqrt_mul hc]
  exact Real.sqrt_le_sqrt hts

private theorem sqrt_exp_inv_eq (δ₀ κ t : ℝ) :
    Real.sqrt ((Real.exp (2 * δ₀ * κ ^ (1 / 2 : ℝ) * t))⁻¹) =
      Real.exp (-δ₀ * κ ^ (1 / 2 : ℝ) * t) := by
  rw [← Real.exp_neg, ← Real.sqrt_sq (Real.exp_pos (-δ₀ * κ ^ (1 / 2 : ℝ) * t)).le, sq,
    ← Real.exp_add]
  congr 2; ring

private theorem rpow_quarter_mul_sqrt_half {α : ℝ} (hα : 0 < α) :
    α ^ (-(1 / 4 : ℝ)) * Real.sqrt (α ^ (1 / 2 : ℝ)) = 1 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hα.le, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by ring,
    ← Real.rpow_add hα, neg_add_cancel, Real.rpow_zero]

private theorem rpow_pos_quarter_mul_sqrt_neg_half {α : ℝ} (hα : 0 < α) :
    α ^ (1 / 4 : ℝ) * Real.sqrt (α ^ (-(1 / 2 : ℝ))) = 1 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hα.le,
    show -(1 / 2 : ℝ) * (1 / 2 : ℝ) = -(1 / 4 : ℝ) by ring,
    ← Real.rpow_add hα, add_neg_cancel, Real.rpow_zero]

theorem nonzeroOmegaDecayNorm_le {D : VerticalDomain} {ν μ m δ₀ t : ℝ}
    (hν : 0 < ν) (hm : 1 / 2 < m) (ht : 0 ≤ t)
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ) :
    nonzeroOmegaDecayNorm D ν m (xMode (ω t)) (xMode (φ t)) ≤
      nonzeroDecayConst m * Real.exp (-δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
        Real.sqrt (nonzeroOmegaEnergy D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) := by
  let E_ω := nonzeroOmegaEnergy D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))
  let ew := Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t)
  have hew_pos : 0 < ew := Real.exp_pos _
  let F : {k : ℤ // k ≠ 0} → ℝ := fun k ↦
    |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)
  have hsumD := hsol.summable_modeOmegaDissipation t ht
  have hsumF : Summable F := summable_modeOmegaEnergy_of_dissipation hsol hν ht
  have hF_sum : ∑' k, F k ≤ ew⁻¹ * E_ω := by
    have hEq : E_ω = ew * ∑' k, F k := nonzeroOmegaEnergy_def D ν μ m δ₀ t _ _
    rw [hEq, inv_mul_cancel_left₀ hew_pos.ne']
  have h1 : nonzeroPlancherelNorm D (fun k ↦ japBracket (k : ℝ) ^ m) (xMode (ω t)) ≤
      Real.sqrt (2 ^ (m + 1 : ℝ)) * Real.sqrt (ew⁻¹ * E_ω) := by
    refine nonzeroPlancherel_sq_le (by positivity) hsumF hF_sum fun k ↦ ?_
    have hreg := (hsol.isSingleModeEvolution k.2).reg_ω t ht
    have hlo := yNormSq_le_two_mul_modeOmegaEnergy_of_memLp (φ := xMode (φ t) k.1) hν k.2
      hreg.memLp_y_g hreg.memLp_dy
    have hjb := japBracket_two_rpow_le (p := m) (by linarith) k.2
    calc (japBracket (k.1 : ℝ) ^ m) ^ 2 * yNormSq D (xMode (ω t) k.1)
        ≤ (2 ^ m * |(k.1 : ℝ)| ^ (2 * m)) *
            (2 * modeOmegaEnergy D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) :=
          mul_le_mul hjb hlo (yNormSq_nonneg D _) (by positivity)
      _ = 2 ^ (m + 1 : ℝ) * F k := by
          rw [Real.rpow_add zero_lt_two, Real.rpow_one]; dsimp [F]; ring
  have h2 : ν ^ (1 / 4 : ℝ) * nonzeroPlancherelNorm D
      (fun k ↦ japBracket (k : ℝ) ^ (m - 1 / 4 : ℝ)) (fun k ↦ dyFun (xMode (ω t) k)) ≤
      32 * Real.sqrt (2 ^ (m - 1 / 4 : ℝ)) * Real.sqrt (ew⁻¹ * E_ω) := by
    have hsub := nonzeroPlancherel_sq_le (D := D)
      (w := fun k ↦ japBracket (k : ℝ) ^ (m - 1 / 4 : ℝ)) (gk := fun k ↦ dyFun (xMode (ω t) k))
      (E := ew⁻¹ * E_ω) (c := 4 * 2 ^ (m - 1 / 4 : ℝ) * ν ^ (-(1 / 2 : ℝ)))
      (by positivity) hsumF hF_sum fun k ↦ ?_
    · have hrp : ν ^ (1 / 4 : ℝ) * Real.sqrt (4 * 2 ^ (m - 1 / 4 : ℝ) * ν ^ (-(1 / 2 : ℝ))) =
          2 * Real.sqrt (2 ^ (m - 1 / 4 : ℝ)) := by
        have hs4 : Real.sqrt (4 : ℝ) = 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) ^ 2 = 4 by norm_num]
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), hs4]
        calc ν ^ (1 / 4 : ℝ) * (2 * Real.sqrt (2 ^ (m - 1 / 4 : ℝ)) *
              Real.sqrt (ν ^ (-(1 / 2 : ℝ))))
            = 2 * Real.sqrt (2 ^ (m - 1 / 4 : ℝ)) *
                (ν ^ (1 / 4 : ℝ) * Real.sqrt (ν ^ (-(1 / 2 : ℝ)))) := by ring
          _ = 2 * Real.sqrt (2 ^ (m - 1 / 4 : ℝ)) := by
                rw [rpow_pos_quarter_mul_sqrt_neg_half hν, mul_one]
      have hmul := mul_le_mul_of_nonneg_left hsub (Real.rpow_nonneg hν.le (1 / 4 : ℝ))
      rw [← mul_assoc, hrp] at hmul
      have hnn : 0 ≤ Real.sqrt (2 ^ (m - 1 / 4 : ℝ)) * Real.sqrt (ew⁻¹ * E_ω) := by positivity
      linarith
    · have hk_pos : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
      have hreg := (hsol.isSingleModeEvolution k.2).reg_ω t ht
      have hlo := yNormSq_dyFun_le_modeOmegaEnergy (φ := xMode (φ t) k.1)
        hν k.2 hreg.memLp_y_g hreg.memLp_dy
      have hjb := japBracket_two_rpow_le (p := (m - 1 / 4 : ℝ)) (by linarith) k.2
      have hpow : |(k.1 : ℝ)| ^ (2 * (m - 1 / 4 : ℝ)) * |(k.1 : ℝ)| ^ (1 / 2 : ℝ) =
          |(k.1 : ℝ)| ^ (2 * m) := by
        rw [← Real.rpow_add hk_pos]; congr 1; ring
      have hlo' : yNormSq D (dyFun (xMode (ω t) k.1)) ≤
          |(k.1 : ℝ)| ^ (1 / 2 : ℝ) * (4 * ν ^ (-(1 / 2 : ℝ)) *
            modeOmegaEnergy D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) := by
        have hm' := mul_le_mul_of_nonneg_left hlo (Real.rpow_nonneg hk_pos.le (1 / 2 : ℝ))
        rwa [← mul_assoc, ← Real.rpow_add hk_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hm'
      calc (japBracket (k.1 : ℝ) ^ (m - 1 / 4 : ℝ)) ^ 2 * yNormSq D (dyFun (xMode (ω t) k.1))
          ≤ (2 ^ (m - 1 / 4 : ℝ) * |(k.1 : ℝ)| ^ (2 * (m - 1 / 4 : ℝ))) *
              (|(k.1 : ℝ)| ^ (1 / 2 : ℝ) * (4 * ν ^ (-(1 / 2 : ℝ)) *
                modeOmegaEnergy D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1))) :=
            mul_le_mul hjb hlo' (yNormSq_nonneg D _) (by positivity)
        _ = 4 * 2 ^ (m - 1 / 4 : ℝ) * ν ^ (-(1 / 2 : ℝ)) *
              ((|(k.1 : ℝ)| ^ (2 * (m - 1 / 4 : ℝ)) * |(k.1 : ℝ)| ^ (1 / 2 : ℝ)) *
                modeOmegaEnergy D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) := by ring
        _ = _ := by rw [hpow]
  have h3 : ν ^ (-(1 / 4 : ℝ)) * nonzeroPlancherelNorm D
      (fun k ↦ |(k : ℝ)| ^ (m + 1 / 4 : ℝ)) (fun k y ↦ (y : ℂ) * xMode (ω t) k y) ≤
      32 * Real.sqrt (ew⁻¹ * E_ω) := by
    have hsub := nonzeroPlancherel_sq_le (D := D)
      (w := fun k ↦ |(k : ℝ)| ^ (m + 1 / 4 : ℝ)) (gk := fun k y ↦ (y : ℂ) * xMode (ω t) k y)
      (E := ew⁻¹ * E_ω) (c := ν ^ (1 / 2 : ℝ)) (by positivity) hsumF hF_sum
      fun k ↦ by
        have hk_pos : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
        have hreg := (hsol.isSingleModeEvolution k.2).reg_ω t ht
        have hlo := yNormSq_y_le_modeOmegaEnergy (φ := xMode (φ t) k.1)
          hν k.2 hreg.memLp_y_g hreg.memLp_dy
        have hsq : (|(k.1 : ℝ)| ^ (m + 1 / 4 : ℝ)) ^ 2 =
            |(k.1 : ℝ)| ^ (2 * m) * |(k.1 : ℝ)| ^ (1 / 2 : ℝ) := by
          rw [sq, ← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; congr 1; ring
        rw [hsq, mul_assoc]
        exact (mul_le_mul_of_nonneg_left hlo (by positivity)).trans_eq (by dsimp [F]; ring)
    have hmul := mul_le_mul_of_nonneg_left hsub (Real.rpow_nonneg hν.le (-(1 / 4 : ℝ)))
    rw [← mul_assoc, rpow_quarter_mul_sqrt_half hν, one_mul] at hmul
    have hnn : 0 ≤ Real.sqrt (ew⁻¹ * E_ω) := Real.sqrt_nonneg _
    linarith
  have h4 : ν ^ (-(1 / 4 : ℝ)) *
      nonzeroGradStreamNorm D (m + 1 / 4 : ℝ) (xMode (φ t)) ≤
      32 * Real.sqrt (ew⁻¹ * E_ω) := by
    have hpt4 : ∀ k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * (m + 1 / 4 : ℝ)) *
        modeGradSq D k.1 (xMode (φ t) k.1) ≤ ν ^ (1 / 2 : ℝ) * F k := fun k ↦ by
      have hk_pos : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
      have hreg := (hsol.isSingleModeEvolution k.2).reg_ω t ht
      have hlo := abs_rpow_half_mul_modeGradSq_le_modeOmegaEnergy (φ := xMode (φ t) k.1)
        hν k.2 hreg.memLp_y_g hreg.memLp_dy
      rw [show (2 * (m + 1 / 4 : ℝ)) = 2 * m + 1 / 2 by ring, Real.rpow_add hk_pos, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hlo (by positivity)).trans_eq (by dsimp [F]; ring)
    have hnn4 : ∀ k : {k : ℤ // k ≠ 0},
        0 ≤ |(k.1 : ℝ)| ^ (2 * (m + 1 / 4 : ℝ)) * modeGradSq D k.1 (xMode (φ t) k.1) := fun k ↦
      mul_nonneg (by positivity) (modeGradSq_nonneg D _ _)
    have hs4 := Summable.of_nonneg_of_le hnn4 hpt4 (hsumF.mul_left (ν ^ (1 / 2 : ℝ)))
    have hts4 : ∑' k : {k : ℤ // k ≠ 0},
        |(k.1 : ℝ)| ^ (2 * (m + 1 / 4 : ℝ)) * modeGradSq D k.1 (xMode (φ t) k.1) ≤
        ν ^ (1 / 2 : ℝ) * (ew⁻¹ * E_ω) := by
      refine (hs4.tsum_mono (hsumF.mul_left (ν ^ (1 / 2 : ℝ))) hpt4).trans ?_
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hF_sum (Real.rpow_nonneg hν.le _)
    have hgs : nonzeroGradStreamNorm D (m + 1 / 4 : ℝ) (xMode (φ t)) ≤
        Real.sqrt (ν ^ (1 / 2 : ℝ)) * Real.sqrt (ew⁻¹ * E_ω) := by
      rw [nonzeroGradStreamNorm_def, ← Real.sqrt_mul (Real.rpow_nonneg hν.le _)]
      exact Real.sqrt_le_sqrt hts4
    have hmul := mul_le_mul_of_nonneg_left hgs (Real.rpow_nonneg hν.le (-(1 / 4 : ℝ)))
    rw [← mul_assoc, rpow_quarter_mul_sqrt_half hν, one_mul] at hmul
    have hnn : 0 ≤ Real.sqrt (ew⁻¹ * E_ω) := Real.sqrt_nonneg _
    linarith
  have hEω_nn : 0 ≤ E_ω := nonzeroOmegaEnergy_nonneg hν fun k hk ↦
    (hsol.isSingleModeEvolution hk).reg_ω t ht
  have hrt : Real.sqrt (ew⁻¹ * E_ω) =
      Real.exp (-δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * Real.sqrt E_ω := by
    rw [Real.sqrt_mul (inv_nonneg.mpr hew_pos.le), sqrt_exp_inv_eq]
  rw [nonzeroOmegaDecayNorm_def]
  calc _ ≤ (Real.sqrt (2 ^ (m + 1 : ℝ)) + 32 * Real.sqrt (2 ^ (m - 1 / 4 : ℝ)) + 64) *
        Real.sqrt (ew⁻¹ * E_ω) := by linarith
    _ = _ := by rw [nonzeroDecayConst_def, hrt]; ring

theorem nonzeroThetaDecayNorm_le {D : VerticalDomain} {ν μ m δ₀ t : ℝ}
    (hμ : 0 < μ) (hm : 1 / 2 < m) (ht : 0 ≤ t)
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ) :
    nonzeroThetaDecayNorm D μ m (xMode (θ t)) ≤
      nonzeroDecayConst m * Real.exp (-δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
        Real.sqrt (nonzeroThetaEnergy D ν μ m δ₀ t (xMode (θ t))) := by
  let E_θ := nonzeroThetaEnergy D ν μ m δ₀ t (xMode (θ t))
  let ew := Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t)
  have hew_pos : 0 < ew := Real.exp_pos _
  let F : {k : ℤ // k ≠ 0} → ℝ := fun k ↦
    |(k.1 : ℝ)| ^ (2 * m) * modeThetaEnergy D μ k.1 (xMode (θ t) k.1)
  have hsumD := hsol.summable_modeThetaDissipation t ht
  have hsumF : Summable F := summable_modeThetaEnergy_of_dissipation hsol hμ ht
  have hF_sum : ∑' k, F k ≤ ew⁻¹ * E_θ := by
    have hEq : E_θ = ew * ∑' k, F k := nonzeroThetaEnergy_def D ν μ m δ₀ t _
    rw [hEq, inv_mul_cancel_left₀ hew_pos.ne']
  have h1 : nonzeroPlancherelNorm D (fun k ↦ japBracket (k : ℝ) ^ m) (xMode (θ t)) ≤
      Real.sqrt (2 ^ (m + 1 : ℝ)) * Real.sqrt (ew⁻¹ * E_θ) := by
    refine nonzeroPlancherel_sq_le (by positivity) hsumF hF_sum fun k ↦ ?_
    have hreg := (hsol.isSingleModeEvolution k.2).reg_θ t ht
    have hlo := yNormSq_le_two_mul_modeThetaEnergy_of_memLp hμ k.2 hreg.memLp_y_g hreg.memLp_dy
    have hjb := japBracket_two_rpow_le (p := m) (by linarith) k.2
    calc (japBracket (k.1 : ℝ) ^ m) ^ 2 * yNormSq D (xMode (θ t) k.1)
        ≤ (2 ^ m * |(k.1 : ℝ)| ^ (2 * m)) *
            (2 * modeThetaEnergy D μ k.1 (xMode (θ t) k.1)) :=
          mul_le_mul hjb hlo (yNormSq_nonneg D _) (by positivity)
      _ = 2 ^ (m + 1 : ℝ) * F k := by
          rw [Real.rpow_add zero_lt_two, Real.rpow_one]; dsimp [F]; ring
  have h2 : μ ^ (1 / 4 : ℝ) * nonzeroPlancherelNorm D
      (fun k ↦ japBracket (k : ℝ) ^ (m - 1 / 4 : ℝ)) (fun k ↦ dyFun (xMode (θ t) k)) ≤
      32 * Real.sqrt (2 ^ (m - 1 / 4 : ℝ)) * Real.sqrt (ew⁻¹ * E_θ) := by
    have hsub := nonzeroPlancherel_sq_le (D := D)
      (w := fun k ↦ japBracket (k : ℝ) ^ (m - 1 / 4 : ℝ)) (gk := fun k ↦ dyFun (xMode (θ t) k))
      (E := ew⁻¹ * E_θ) (c := (2 : ℝ) ^ 9 * 2 ^ (m - 1 / 4 : ℝ) * μ ^ (-(1 / 2 : ℝ)))
      (by positivity) hsumF hF_sum fun k ↦ ?_
    · have h29 : Real.sqrt ((2 : ℝ) ^ 9) ≤ 32 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 32)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hrp : μ ^ (1 / 4 : ℝ) *
            Real.sqrt ((2 : ℝ) ^ 9 * 2 ^ (m - 1 / 4 : ℝ) * μ ^ (-(1 / 2 : ℝ))) =
          Real.sqrt ((2 : ℝ) ^ 9) * Real.sqrt (2 ^ (m - 1 / 4 : ℝ)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        calc μ ^ (1 / 4 : ℝ) * (Real.sqrt ((2 : ℝ) ^ 9) * Real.sqrt (2 ^ (m - 1 / 4 : ℝ)) *
              Real.sqrt (μ ^ (-(1 / 2 : ℝ))))
            = Real.sqrt ((2 : ℝ) ^ 9) * Real.sqrt (2 ^ (m - 1 / 4 : ℝ)) *
                (μ ^ (1 / 4 : ℝ) * Real.sqrt (μ ^ (-(1 / 2 : ℝ)))) := by ring
          _ = Real.sqrt ((2 : ℝ) ^ 9) * Real.sqrt (2 ^ (m - 1 / 4 : ℝ)) := by
                rw [rpow_pos_quarter_mul_sqrt_neg_half hμ, mul_one]
      have hmul := mul_le_mul_of_nonneg_left hsub (Real.rpow_nonneg hμ.le (1 / 4 : ℝ))
      rw [← mul_assoc, hrp] at hmul
      have hcle : Real.sqrt ((2 : ℝ) ^ 9) * Real.sqrt (2 ^ (m - 1 / 4 : ℝ)) *
            Real.sqrt (ew⁻¹ * E_θ) ≤
          32 * Real.sqrt (2 ^ (m - 1 / 4 : ℝ)) * Real.sqrt (ew⁻¹ * E_θ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h29 (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)
      exact hmul.trans hcle
    · have hk_pos : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
      have hreg := (hsol.isSingleModeEvolution k.2).reg_θ t ht
      have hlo := yNormSq_dyFun_le_modeThetaEnergy hμ k.2 hreg.memLp_y_g hreg.memLp_dy
      have hjb := japBracket_two_rpow_le (p := (m - 1 / 4 : ℝ)) (by linarith) k.2
      have hpow : |(k.1 : ℝ)| ^ (2 * (m - 1 / 4 : ℝ)) * |(k.1 : ℝ)| ^ (1 / 2 : ℝ) =
          |(k.1 : ℝ)| ^ (2 * m) := by
        rw [← Real.rpow_add hk_pos]; congr 1; ring
      have hlo' : yNormSq D (dyFun (xMode (θ t) k.1)) ≤
          |(k.1 : ℝ)| ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ 9 * μ ^ (-(1 / 2 : ℝ)) *
            modeThetaEnergy D μ k.1 (xMode (θ t) k.1)) := by
        have hm' := mul_le_mul_of_nonneg_left hlo (Real.rpow_nonneg hk_pos.le (1 / 2 : ℝ))
        rwa [← mul_assoc, ← Real.rpow_add hk_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hm'
      calc (japBracket (k.1 : ℝ) ^ (m - 1 / 4 : ℝ)) ^ 2 * yNormSq D (dyFun (xMode (θ t) k.1))
          ≤ (2 ^ (m - 1 / 4 : ℝ) * |(k.1 : ℝ)| ^ (2 * (m - 1 / 4 : ℝ))) *
              (|(k.1 : ℝ)| ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ 9 * μ ^ (-(1 / 2 : ℝ)) *
                modeThetaEnergy D μ k.1 (xMode (θ t) k.1))) :=
            mul_le_mul hjb hlo' (yNormSq_nonneg D _) (by positivity)
        _ = (2 : ℝ) ^ 9 * 2 ^ (m - 1 / 4 : ℝ) * μ ^ (-(1 / 2 : ℝ)) *
              ((|(k.1 : ℝ)| ^ (2 * (m - 1 / 4 : ℝ)) * |(k.1 : ℝ)| ^ (1 / 2 : ℝ)) *
                modeThetaEnergy D μ k.1 (xMode (θ t) k.1)) := by ring
        _ = _ := by rw [hpow]
  have h3 : μ ^ (-(1 / 4 : ℝ)) * nonzeroPlancherelNorm D
      (fun k ↦ |(k : ℝ)| ^ (m + 1 / 4 : ℝ)) (fun k y ↦ (y : ℂ) * xMode (θ t) k y) ≤
      64 * Real.sqrt (ew⁻¹ * E_θ) := by
    have hsub := nonzeroPlancherel_sq_le (D := D)
      (w := fun k ↦ |(k : ℝ)| ^ (m + 1 / 4 : ℝ)) (gk := fun k y ↦ (y : ℂ) * xMode (θ t) k y)
      (E := ew⁻¹ * E_θ) (c := (2 : ℝ) ^ 11 * μ ^ (1 / 2 : ℝ)) (by positivity) hsumF hF_sum
      fun k ↦ by
        have hk_pos : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
        have hreg := (hsol.isSingleModeEvolution k.2).reg_θ t ht
        have hlo := yNormSq_y_le_modeThetaEnergy hμ k.2 hreg.memLp_y_g hreg.memLp_dy
        have hsq : (|(k.1 : ℝ)| ^ (m + 1 / 4 : ℝ)) ^ 2 =
            |(k.1 : ℝ)| ^ (2 * m) * |(k.1 : ℝ)| ^ (1 / 2 : ℝ) := by
          rw [sq, ← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; congr 1; ring
        rw [hsq, mul_assoc]
        exact (mul_le_mul_of_nonneg_left hlo (by positivity)).trans_eq (by dsimp [F]; ring)
    have h211 : Real.sqrt ((2 : ℝ) ^ 11) ≤ 64 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 64)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hsub (Real.rpow_nonneg hμ.le (-(1 / 4 : ℝ)))
    rw [Real.sqrt_mul (by positivity), ← mul_assoc, ← mul_assoc, mul_right_comm (μ ^ _),
      rpow_quarter_mul_sqrt_half hμ, one_mul] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right h211 (Real.sqrt_nonneg _))
  have hrt : Real.sqrt (ew⁻¹ * E_θ) =
      Real.exp (-δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * Real.sqrt E_θ := by
    rw [Real.sqrt_mul (inv_nonneg.mpr hew_pos.le), sqrt_exp_inv_eq]
  rw [nonzeroThetaDecayNorm_def]
  calc _ ≤ (Real.sqrt (2 ^ (m + 1 : ℝ)) + 32 * Real.sqrt (2 ^ (m - 1 / 4 : ℝ)) + 64) *
        Real.sqrt (ew⁻¹ * E_θ) := by linarith
    _ = _ := by rw [nonzeroDecayConst_def, hrt]; ring

end Papers.arxiv_2610_07598
