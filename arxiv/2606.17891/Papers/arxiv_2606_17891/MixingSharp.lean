module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia L. Celora, Marjorie Watts, Carles
   Falcó, Mohit P. Dalwadi, "A nonlinear theory for chemotactic fronts of mixed populations",
   arXiv:2606.17891 (v2), https://arxiv.org/abs/2606.17891. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2606_17891.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Order.IntermediateValue

/-!
# Colocalisation Metrics in Sharp-Front Sublimits C and D

This module formalizes the sensor-mass integral evaluations, Bernoulli mixing probabilities,
large-diffusivity limits, large-chemotactic-sensitivity asymptotics, monotonicity and critical
sensitivity curves, and sharp-regime comparison for Sublimits C and D in
*A nonlinear theory for chemotactic fronts of mixed populations* (`arXiv:2606.17891v2`).

## Main declarations

- `decayRateQ_eq_sqrt_mul_decayRateQSharp`, `decayRateQ_strictMono_kappa`,
  `decayRateQSharp_strictMono_kappa`: sensor decay-length ratio scalings across Sublimits C/D
  (bridged to `compositeSensorSharp` and `sensorSublimitC` for `(S58)`–`(S62)` in
  `SharpFrontsOuter.lean`).
- `integrableOn_tailMassBehind`, `tailMassBehind_eq`, `tailMassBehind_pos`: exact evaluation of
  the rear sensor mass `I_- = D_η / (κ - 1)`.
- `integrableOn_tailMassAheadC`, `tailMassAheadC_eq`, `colocBernoulliC_eq_mass_ratio`,
  `tendsto_colocBernoulliC_atTop_dEta`, `tendsto_log_colocBernoulliC_atTop_kappa`: Sublimit C
  upper incomplete Gamma evaluation, large-`D_η` limit `1 / κ`, and super-exponential decay
  `log μ_C / ((χ_ρ / D_η) κ log κ) → -1` (repaired from the typographical `D_ρ` in the source).
- `integrableOn_tailMassAheadD`, `tailMassAheadD_eq`, `colocBernoulliD_eq_mass_ratio`,
  `tendsto_colocBernoulliD_atTop_dEta`, `colocBernoulliD_isEquivalent_atTop_kappa`,
  `colocBernoulliD_isTheta_atTop_kappa`: Sublimit D lower incomplete Gamma evaluation, large-`D_η`
  limit `1 / κ`, and large-`κ` exponential-algebraic asymptotic equivalence with the exact
  `Γ(1 / D_η)⁻¹` prefactor.
- `existsUnique_colocBernoulliC_eq_half`, `tendsto_criticalKappaC_atTop_dEta`,
  `existsUnique_colocBernoulliD_eq_half`, `tendsto_criticalKappaD_atTop_dEta`,
  `colocBernoulliC_isLittleO_colocBernoulliD_atTop_kappa`: monotonicity, critical sensitivity
  convergence `κ_cr → 2` as `D_η → ∞`, and faster large-`κ` decay in Sublimit C than Sublimit D.

## Source correspondence

- Compiled source `apssamp.tex` (`arXiv:2606.17891v2`):
  - Section 3.2 (`apssamp.tex:236-239`),
  - Appendix D.3 (`apssamp.tex:830-855`, `(S58)`–`(S61)` `mixingC`, large-`D_η` and large-`κ`),
  - Appendix D.4 (`apssamp.tex:856-870`, `(S62)`–`(S64)` `eq:mixing D`, large-`D_η` and large-`κ`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_17891

open MeasureTheory Set Filter Topology Asymptotics

/-! ### Private shared helpers -/

private lemma eq_half_iff_div_eq_one {a b : ℝ} (hb : 0 < b) :
    (1 + a / b)⁻¹ = 1 / 2 ↔ a = b := by
  refine ⟨fun h ↦ (div_eq_one_iff_eq hb.ne').1 ?_, fun h ↦ by rw [h, div_self hb.ne']; norm_num⟩
  have hinv : 1 + a / b = 2 := by simpa using congrArg Inv.inv h
  linarith

private lemma tendsto_coloc_atTop_dEta_of_div {f I : ℝ → ℝ} {kappa : ℝ} (hk : 1 < kappa)
    (hdiv : Tendsto (fun dEta ↦ I dEta / dEta) atTop (𝓝 1))
    (hratio : ∀ᶠ dEta in atTop, f dEta = (1 + I dEta / tailMassBehind dEta kappa)⁻¹)
    (htail : ∀ᶠ dEta in atTop, tailMassBehind dEta kappa = dEta / (kappa - 1)) :
    Tendsto f atTop (𝓝 (1 / kappa)) := by
  have h1 : Tendsto (fun dEta ↦ I dEta / tailMassBehind dEta kappa) atTop (𝓝 (kappa - 1)) := by
    have hm := hdiv.const_mul (kappa - 1)
    rw [mul_one] at hm
    refine hm.congr' ?_
    filter_upwards [htail, eventually_gt_atTop (0 : ℝ)] with dEta ht hd
    rw [ht]
    field_simp [hd.ne', (sub_pos.2 hk).ne']
  have hden := (tendsto_const_nhds.add h1).inv₀ (by linarith : 1 + (kappa - 1) ≠ 0)
  rw [show 1 + (kappa - 1) = kappa by ring, inv_eq_one_div] at hden
  exact hden.congr' (hratio.mono fun _ h ↦ h.symm)

private lemma coloc_strictAntiOn_of_mass {f I tail : ℝ → ℝ}
    (hcoloc : ∀ {k : ℝ}, 1 < k → f k = (1 + I k / tail k)⁻¹)
    (hI_pos : ∀ {k : ℝ}, 1 < k → 0 < I k)
    (htail_pos : ∀ {k : ℝ}, 1 < k → 0 < tail k)
    (htail_anti : ∀ {k₁ k₂ : ℝ}, 1 < k₁ → k₁ < k₂ → tail k₂ < tail k₁)
    (hI_mono : ∀ {k₁ k₂ : ℝ}, 1 < k₁ → k₁ < k₂ → I k₁ ≤ I k₂) :
    StrictAntiOn f (Ioi 1) := by
  intro k₁ hk₁ k₂ hk₂ hlt
  rw [hcoloc hk₁, hcoloc hk₂]
  have hd1 := htail_pos hk₁
  have hdiv : I k₁ / tail k₁ < I k₂ / tail k₂ :=
    (div_le_div_of_nonneg_right (hI_mono hk₁ hlt) hd1.le).trans_lt
      (div_lt_div_of_pos_left (hI_pos hk₂) (htail_pos hk₂) (htail_anti hk₁ hlt))
  have hpos1 : 0 < 1 + I k₁ / tail k₁ := by
    have := div_pos (hI_pos hk₁) hd1
    linarith
  exact (inv_lt_inv₀ (by linarith) hpos1).2 (by linarith)

private lemma existsUnique_eq_half_of_strictAntiOn {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ioi 1)) (hanti : StrictAntiOn f (Ioi 1))
    (h1 : Tendsto f (𝓝[>] 1) (𝓝 1)) (hinf : Tendsto f atTop (𝓝 0)) :
    ∃! kappa : ℝ, kappa ∈ Ioi 1 ∧ f kappa = 1 / 2 := by
  have hmem : ∀ᶠ a : ℝ in 𝓝[>] 1, a ∈ Ioi (1 : ℝ) ∧ 1 / 2 < f a :=
    eventually_mem_nhdsWithin.and (h1 (Ioi_mem_nhds (by norm_num)))
  obtain ⟨a, ha1, ha_gt⟩ := hmem.exists
  obtain ⟨b, hab, hb_lt⟩ := ((eventually_gt_atTop a).and
    (hinf (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  have hsub : Icc a b ⊆ Ioi (1 : ℝ) := fun _ hk ↦ lt_of_lt_of_le ha1 hk.1
  obtain ⟨k0, hk0, hval⟩ :=
    intermediate_value_Icc' hab.le (hcont.mono hsub) ⟨hb_lt.le, ha_gt.le⟩
  refine ⟨k0, ⟨hsub hk0, hval⟩, fun k ⟨hk1, hkv⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hanti hk1 (hsub hk0) hlt]
  · linarith [hanti (hsub hk0) hk1 hgt]

private lemma tendsto_criticalKappa_of_bounds {f : ℝ → ℝ → ℝ} {kappaCrit : ℝ → ℝ}
    (hanti : ∀ {dEta : ℝ}, 0 < dEta → StrictAntiOn (f dEta) (Ioi 1))
    (hlim : ∀ {k : ℝ}, 1 < k → Tendsto (fun dEta ↦ f dEta k) atTop (𝓝 (1 / k)))
    (hspec : ∀ᶠ dEta in atTop, 1 < kappaCrit dEta ∧ f dEta (kappaCrit dEta) = 1 / 2) :
    Tendsto kappaCrit atTop (𝓝 2) := by
  rw [Metric.tendsto_atTop]
  intro eps heps
  let δ : ℝ := min (eps / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos heps) (by norm_num)
  have hδ1 : 1 < 2 - δ := by linarith [min_le_right (eps / 2) (1 / 2)]
  have hδ2 : 1 < 2 + δ := by linarith
  have hev_lo : ∀ᶠ dEta in atTop, 1 / 2 < f dEta (2 - δ) :=
    hlim hδ1 (Ioi_mem_nhds (one_div_lt_one_div_of_lt (by linarith) (by linarith)))
  have hev_hi : ∀ᶠ dEta in atTop, f dEta (2 + δ) < 1 / 2 :=
    hlim hδ2 (Iio_mem_nhds (one_div_lt_one_div_of_lt (by norm_num) (by linarith)))
  obtain ⟨N, hN⟩ :=
    (hspec.and (hev_lo.and (hev_hi.and (eventually_gt_atTop (0 : ℝ))))).exists_forall_of_atTop
  refine ⟨N, fun dEta hdEta ↦ ?_⟩
  obtain ⟨⟨hk_gt, hkeq⟩, hlo, hhi, hd0⟩ := hN dEta hdEta
  have h_gt_lo : 2 - δ < kappaCrit dEta := by
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.1 hle) with heq | hlt
    · rw [heq] at hkeq; linarith
    · linarith [hanti hd0 hk_gt hδ1 hlt]
  have h_lt_hi : kappaCrit dEta < 2 + δ := by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.1 hge) with heq | hgt
    · rw [← heq] at hkeq; linarith
    · linarith [hanti hd0 hδ2 hk_gt hgt]
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith [min_le_left (eps / 2) (1 / 2)]

private lemma tendsto_rpow_div_mul_exp_atTop_zero {dEta s : ℝ} (hdEta : 0 < dEta) :
    Tendsto (fun kappa : ℝ ↦ (kappa / dEta) ^ s * Real.exp (-kappa / dEta)) atTop (𝓝 0) := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s 1 zero_lt_one).comp
    (tendsto_id.atTop_div_const hdEta)).congr' (Eventually.of_forall fun _ ↦ ?_)
  simp [neg_div]

/-! ### Sensor decay ratios `Q` in sharp-interface Sublimits C and D -/

/-- The Sublimit C decay ratio `Q` scales with `√χ_ρ` times the Sublimit D decay ratio. -/
theorem decayRateQ_eq_sqrt_mul_decayRateQSharp {chiRho dRho : ℝ}
    (hchi : 0 ≤ chiRho) (dEta kappa : ℝ) :
    decayRateQ chiRho dRho dEta kappa =
      Real.sqrt chiRho * decayRateQSharp dRho dEta kappa := by
  rw [decayRateQ_apply, decayRateQSharp_apply, Real.sqrt_div hchi]; ring

/-- For fixed positive parameters, `κ ↦ decayRateQ chiRho dRho dEta κ` is strictly increasing. -/
theorem decayRateQ_strictMono_kappa {chiRho dRho dEta : ℝ}
    (hchi : 0 < chiRho) (hdRho : 0 < dRho) (hdEta : 0 < dEta) :
    StrictMono (fun kappa ↦ decayRateQ chiRho dRho dEta kappa) := by
  intro k₁ k₂ hk
  simp only [decayRateQ_apply]
  have hden : 0 < dEta / dRho := div_pos hdEta hdRho
  have hsq : 0 < Real.sqrt (chiRho / dRho) := Real.sqrt_pos.2 (div_pos hchi hdRho)
  gcongr

/-- For fixed positive parameters, `κ ↦ decayRateQSharp dRho dEta κ` is strictly increasing. -/
theorem decayRateQSharp_strictMono_kappa {dRho dEta : ℝ}
    (hdRho : 0 < dRho) (hdEta : 0 < dEta) :
    StrictMono (fun kappa ↦ decayRateQSharp dRho dEta kappa) := by
  intro k₁ k₂ hk
  simp only [decayRateQSharp_apply]
  have hden : 0 < dEta / dRho * Real.sqrt dRho :=
    mul_pos (div_pos hdEta hdRho) (Real.sqrt_pos.2 hdRho)
  gcongr

/-! ### Rear sensor mass `I_-` -/

/-- For `0 < D_η` and `1 < κ`, the rear sensor profile `exp ((κ - 1) z / D_η)` is integrable
on `(-∞, 0)`. -/
theorem integrableOn_tailMassBehind {dEta kappa : ℝ} (hdEta : 0 < dEta) (hkappa : 1 < kappa) :
    IntegrableOn (fun z : ℝ ↦ Real.exp ((kappa - 1) * z / dEta)) (Iio (0 : ℝ)) := by
  let c : ℝ := (kappa - 1) / dEta
  have hc : 0 < c := div_pos (sub_pos.2 hkappa) hdEta
  have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-(c * t))) (Ioi (0 : ℝ)) := by
    refine (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
      (s := (1 : ℝ)) zero_lt_one hc le_rfl).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only; rw [show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, one_mul]
  rw [IntegrableOn, ← Measure.map_neg_eq_self (volume : Measure ℝ)]
  let m : MeasurableEmbedding fun z : ℝ ↦ -z := (Homeomorph.neg ℝ).measurableEmbedding
  rw [← IntegrableOn, m.integrableOn_map_iff]
  simp only [Function.comp_def, neg_preimage, neg_Iio, neg_zero]
  exact hIoi.congr_fun (fun t _ ↦ by dsimp [c]; ring_nf) measurableSet_Ioi

/-- Exact evaluation of the rear sensor mass `I_- = D_η / (κ - 1)` for `0 < D_η` and `1 < κ`. -/
theorem tailMassBehind_eq {dEta kappa : ℝ} (hdEta : 0 < dEta) (hkappa : 1 < kappa) :
    tailMassBehind dEta kappa = dEta / (kappa - 1) := by
  let c : ℝ := (kappa - 1) / dEta
  have hc : 0 < c := div_pos (sub_pos.2 hkappa) hdEta
  rw [tailMassBehind_apply, ← integral_Iic_eq_integral_Iio, ← neg_zero, ← integral_comp_neg_Ioi]
  have hcongr : ∫ t in Ioi (0 : ℝ), Real.exp ((kappa - 1) * (-t) / dEta) =
      ∫ t in Ioi (0 : ℝ), t ^ ((1 : ℝ) - 1) * Real.exp (-(c * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun (t : ℝ) _ ↦ ?_
    rw [sub_self, Real.rpow_zero, one_mul]
    dsimp [c]; ring_nf
  rw [hcongr, Real.integral_Ioi_rpow_mul_exp_neg_mul (1 : ℝ) hc le_rfl, mul_zero,
    Real.upperIncompleteGamma_one_zero, mul_one, Real.rpow_neg_one]
  dsimp [c]; rw [inv_div]

/-- Positivity of `tailMassBehind` for `0 < D_η` and `1 < κ`. -/
theorem tailMassBehind_pos {dEta kappa : ℝ} (hdEta : 0 < dEta) (hkappa : 1 < kappa) :
    0 < tailMassBehind dEta kappa := by
  rw [tailMassBehind_eq hdEta hkappa]; exact div_pos hdEta (sub_pos.2 hkappa)

/-! ### Sublimit C: sharp interface with long-range signalling precursor -/

private lemma colocBernoulliC_prefactor_eq {chiRho dEta : ℝ}
    (hchi : 0 < chiRho) (hdEta : 0 < dEta) (kappa : ℝ) :
    (Real.exp 1 * dEta ^ kappa / chiRho ^ kappa) ^ (chiRho / dEta) =
      Real.exp (chiRho / dEta) * (chiRho / dEta) ^ (-(kappa * (chiRho / dEta))) := by
  have hc : 0 < chiRho / dEta := div_pos hchi hdEta
  have hexp : Real.exp (chiRho / dEta) = (Real.exp 1) ^ (chiRho / dEta) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
  have hpow : (chiRho / dEta) ^ (-(kappa * (chiRho / dEta))) =
      (dEta ^ kappa / chiRho ^ kappa) ^ (chiRho / dEta) := by
    rw [Real.rpow_neg hc.le, ← Real.inv_rpow hc.le, inv_div,
      Real.rpow_mul (div_pos hdEta hchi).le, Real.div_rpow hdEta.le hchi.le]
  rw [hexp, hpow, ← Real.mul_rpow (Real.exp_pos 1).le
    (div_nonneg (Real.rpow_nonneg hdEta.le _) (Real.rpow_nonneg hchi.le _)), mul_div_assoc]

/-- For `0 < χ_ρ`, `0 < D_η`, and every `κ : ℝ`, the Sublimit C leading-edge sensor density is
integrable on `(0, ∞)`. -/
theorem integrableOn_tailMassAheadC {chiRho dEta : ℝ} (hchi : 0 < chiRho) (hdEta : 0 < dEta)
    (kappa : ℝ) :
    IntegrableOn
      (fun z : ℝ ↦ Real.exp (-z / dEta) * (1 + z / chiRho) ^ (chiRho * kappa / dEta))
      (Ioi (0 : ℝ)) := by
  have hbase := Real.integrableOn_one_add_rpow_mul_pow_exp_neg 0 (chiRho * kappa / dEta)
    (div_pos hchi hdEta)
  have hcomp : IntegrableOn
      (fun x : ℝ ↦ Real.exp (-(chiRho * x) / dEta) *
        (1 + chiRho * x / chiRho) ^ (chiRho * kappa / dEta)) (Ioi (0 : ℝ)) := by
    refine hbase.congr_fun (fun (x : ℝ) _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [pow_zero, mul_one, mul_div_cancel_left₀ _ hchi.ne', mul_comm]
    congr 2; ring
  have hback := (integrableOn_Ioi_comp_mul_left_iff
    (fun z : ℝ ↦ Real.exp (-z / dEta) * (1 + z / chiRho) ^ (chiRho * kappa / dEta))
    0 hchi).1 hcomp
  rwa [mul_zero] at hback

/-- Exact evaluation of the Sublimit C leading-edge mass `I_+` in terms of
`Real.upperIncompleteGamma` for `0 < χ_ρ`, `0 < D_η`, and every `κ : ℝ`. -/
theorem tailMassAheadC_eq {chiRho dEta : ℝ} (hchi : 0 < chiRho) (hdEta : 0 < dEta)
    (kappa : ℝ) :
    tailMassAheadC chiRho dEta kappa =
      dEta * (Real.exp 1 * dEta ^ kappa / chiRho ^ kappa) ^ (chiRho / dEta) *
        Real.upperIncompleteGamma (kappa * chiRho / dEta + 1) (chiRho / dEta) := by
  have hc : 0 < chiRho / dEta := div_pos hchi hdEta
  rw [tailMassAheadC_apply]
  have hscale :
      ∫ z in Ioi (0 : ℝ), Real.exp (-z / dEta) * (1 + z / chiRho) ^ (chiRho * kappa / dEta) =
        chiRho * ∫ x in Ioi (0 : ℝ),
          (1 + x) ^ (chiRho * kappa / dEta) * x ^ 0 * Real.exp (-((chiRho / dEta) * x)) := by
    have hmul := integral_comp_mul_left_Ioi'
      (fun z ↦ Real.exp (-z / dEta) * (1 + z / chiRho) ^ (chiRho * kappa / dEta)) 0 hchi
    simp only [mul_zero, smul_eq_mul] at hmul
    rw [← hmul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun (x : ℝ) _ ↦ ?_
    rw [pow_zero, mul_one, mul_div_cancel_left₀ _ hchi.ne', mul_comm]
    congr 2; ring
  rw [hscale, Real.integral_Ioi_one_add_rpow_mul_pow_exp_neg 0 (chiRho * kappa / dEta) hc,
    Nat.zero_add, Finset.sum_range_one]
  simp only [Nat.cast_zero, add_zero, Nat.choose_self, Nat.cast_one, tsub_zero, pow_zero,
    mul_one, one_mul, Real.scaledUpperGamma_def]
  have harg : chiRho * kappa / dEta + 1 = kappa * chiRho / dEta + 1 := by ring
  have hsplit : (chiRho / dEta) ^ (-(kappa * chiRho / dEta + 1)) =
      (chiRho / dEta) ^ (-1 : ℝ) * (chiRho / dEta) ^ (-(kappa * (chiRho / dEta))) := by
    rw [← Real.rpow_add hc]; congr 1; ring
  rw [harg, colocBernoulliC_prefactor_eq hchi hdEta kappa, hsplit, Real.rpow_neg_one, inv_div]
  calc chiRho * (Real.exp (chiRho / dEta) *
        (dEta / chiRho * (chiRho / dEta) ^ (-(kappa * (chiRho / dEta))) *
          Real.upperIncompleteGamma (kappa * chiRho / dEta + 1) (chiRho / dEta)))
      = (chiRho * (dEta / chiRho)) * (Real.exp (chiRho / dEta) *
          (chiRho / dEta) ^ (-(kappa * (chiRho / dEta)))) *
          Real.upperIncompleteGamma (kappa * chiRho / dEta + 1) (chiRho / dEta) := by ring
    _ = _ := by rw [mul_div_cancel₀ _ hchi.ne']

/-- Positivity of `tailMassAheadC` for `0 < χ_ρ`, `0 < D_η`, and every `κ : ℝ`. -/
theorem tailMassAheadC_pos {chiRho dEta : ℝ} (hchi : 0 < chiRho) (hdEta : 0 < dEta)
    (kappa : ℝ) : 0 < tailMassAheadC chiRho dEta kappa := by
  rw [tailMassAheadC_eq hchi hdEta kappa]
  have h1 : 0 < Real.exp 1 * dEta ^ kappa / chiRho ^ kappa :=
    div_pos (mul_pos (Real.exp_pos 1) (Real.rpow_pos_of_pos hdEta _))
      (Real.rpow_pos_of_pos hchi _)
  exact mul_pos (mul_pos hdEta (Real.rpow_pos_of_pos h1 _))
    (Real.upperIncompleteGamma_pos_of_pos_right (div_pos hchi hdEta))

/-- Equivalence between `(1 + I_+ / I_-)⁻¹` and `colocBernoulliC` for `0 < χ_ρ`, `0 < D_η`,
and `1 < κ`. -/
theorem colocBernoulliC_eq_mass_ratio {chiRho dEta kappa : ℝ}
    (hchi : 0 < chiRho) (hdEta : 0 < dEta) (hkappa : 1 < kappa) :
    (1 + tailMassAheadC chiRho dEta kappa / tailMassBehind dEta kappa)⁻¹ =
      colocBernoulliC chiRho dEta kappa := by
  rw [tailMassAheadC_eq hchi hdEta kappa, tailMassBehind_eq hdEta hkappa, colocBernoulliC_apply]
  congr 1; field_simp [hdEta.ne', (sub_pos.2 hkappa).ne']

/-- Positivity of `colocBernoulliC` for `0 < χ_ρ`, `0 < D_η`, and `1 < κ`. -/
theorem colocBernoulliC_pos {chiRho dEta kappa : ℝ}
    (hchi : 0 < chiRho) (hdEta : 0 < dEta) (hkappa : 1 < kappa) :
    0 < colocBernoulliC chiRho dEta kappa := by
  rw [← colocBernoulliC_eq_mass_ratio hchi hdEta hkappa]
  have hpos := div_pos (tailMassAheadC_pos hchi hdEta kappa) (tailMassBehind_pos hdEta hkappa)
  positivity

/-- Strict upper bound `colocBernoulliC < 1` for `0 < χ_ρ`, `0 < D_η`, and `1 < κ`. -/
theorem colocBernoulliC_lt_one {chiRho dEta kappa : ℝ}
    (hchi : 0 < chiRho) (hdEta : 0 < dEta) (hkappa : 1 < kappa) :
    colocBernoulliC chiRho dEta kappa < 1 := by
  rw [← colocBernoulliC_eq_mass_ratio hchi hdEta hkappa]
  have hpos := div_pos (tailMassAheadC_pos hchi hdEta kappa) (tailMassBehind_pos hdEta hkappa)
  exact inv_lt_one_of_one_lt₀ (by linarith)

/-- Maximal mixing `colocBernoulliC = 1 / 2` holds iff ahead and rear sensor masses balance. -/
theorem colocBernoulliC_eq_half_iff {chiRho dEta kappa : ℝ}
    (hchi : 0 < chiRho) (hdEta : 0 < dEta) (hkappa : 1 < kappa) :
    colocBernoulliC chiRho dEta kappa = 1 / 2 ↔
      tailMassAheadC chiRho dEta kappa = tailMassBehind dEta kappa := by
  rw [← colocBernoulliC_eq_mass_ratio hchi hdEta hkappa]
  exact eq_half_iff_div_eq_one (tailMassBehind_pos hdEta hkappa)

/-! ### Sublimit C large-`D_η` asymptotics -/

private lemma tailMassAheadC_div_eq_integral {chiRho dEta : ℝ}
    (hdEta : 0 < dEta) (kappa : ℝ) :
    tailMassAheadC chiRho dEta kappa / dEta =
      ∫ w in Ioi (0 : ℝ), Real.exp (-w) * (1 + dEta * w / chiRho) ^ (chiRho * kappa / dEta) := by
  have hcov := integral_comp_mul_left_Ioi
    (fun z ↦ Real.exp (-z / dEta) * (1 + z / chiRho) ^ (chiRho * kappa / dEta)) 0 hdEta
  simp only [mul_zero, smul_eq_mul] at hcov
  rw [tailMassAheadC_apply, div_eq_inv_mul, ← hcov]
  refine setIntegral_congr_fun measurableSet_Ioi fun (w : ℝ) _ ↦ ?_
  rw [neg_div, mul_div_cancel_left₀ _ hdEta.ne']

private lemma tendsto_tailMassAheadC_div_atTop_dEta {chiRho kappa : ℝ}
    (hchi : 0 < chiRho) (hkappa : 0 ≤ kappa) :
    Tendsto (fun dEta ↦ tailMassAheadC chiRho dEta kappa / dEta) atTop (𝓝 1) := by
  let F : ℝ → ℝ → ℝ := fun dEta w ↦
    Real.exp (-w) * (1 + dEta * w / chiRho) ^ (chiRho * kappa / dEta)
  let bound : ℝ → ℝ := fun w ↦ Real.exp (chiRho * kappa) * (Real.exp (-w) * (1 + w / chiRho))
  have hIoi_one : ∫ w in Ioi (0 : ℝ), Real.exp (-w) = 1 := by
    simpa using Real.integral_Ioi_rpow_mul_exp_neg_mul (1 : ℝ) zero_lt_one le_rfl
  have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun w : ℝ ↦ Real.exp (-w)) (Ioi 0) :=
      (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := (1 : ℝ))
        zero_lt_one zero_lt_one le_rfl).congr_fun
        (fun w _ ↦ by dsimp only; rw [sub_self, Real.rpow_zero, one_mul, one_mul])
        measurableSet_Ioi
    have h2 : IntegrableOn (fun w : ℝ ↦ w * Real.exp (-w)) (Ioi 0) :=
      (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := (2 : ℝ))
        zero_lt_two zero_lt_one le_rfl).congr_fun
        (fun w _ ↦ by
          dsimp only; rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, one_mul])
        measurableSet_Ioi
    have hsum : IntegrableOn
        (fun w : ℝ ↦ Real.exp (chiRho * kappa) * (Real.exp (-w) + chiRho⁻¹ * (w * Real.exp (-w))))
        (Ioi 0) := (h1.add (h2.const_mul chiRho⁻¹)).const_mul (Real.exp (chiRho * kappa))
    exact hsum.congr_fun (fun w _ ↦ by dsimp [bound]; ring) measurableSet_Ioi
  have hF_meas : ∀ᶠ dEta in atTop,
      AEStronglyMeasurable (F dEta) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with dEta hdEta
    refine ContinuousOn.aestronglyMeasurable (fun w hw ↦ ?_) measurableSet_Ioi
    have hpos : 0 < 1 + dEta * w / chiRho := by
      linarith [div_pos (mul_pos hdEta (mem_Ioi.1 hw)) hchi]
    exact ((Real.continuous_exp.comp continuous_neg).continuousAt.mul
      ((continuousAt_const.add ((continuousAt_const.mul continuousAt_id).div_const _)).rpow
        continuousAt_const (Or.inl hpos.ne'))).continuousWithinAt
  have hbase_le : ∀ {dEta w : ℝ}, 1 ≤ dEta → 0 < w →
      (1 + dEta * w / chiRho) ^ (chiRho * kappa / dEta) ≤
        Real.exp (chiRho * kappa * (Real.log dEta / dEta)) *
          (1 + w / chiRho) ^ (chiRho * kappa / dEta) := fun {dEta w} hd1 hw0 ↦ by
    have hd0 : 0 < dEta := lt_of_lt_of_le zero_lt_one hd1
    have hbase : 1 + dEta * w / chiRho ≤ dEta * (1 + w / chiRho) := by
      nlinarith [show dEta * (1 + w / chiRho) = dEta + dEta * w / chiRho by ring]
    calc (1 + dEta * w / chiRho) ^ (chiRho * kappa / dEta)
        ≤ (dEta * (1 + w / chiRho)) ^ (chiRho * kappa / dEta) :=
          Real.rpow_le_rpow (by positivity) hbase (by positivity)
      _ = dEta ^ (chiRho * kappa / dEta) * (1 + w / chiRho) ^ (chiRho * kappa / dEta) :=
          Real.mul_rpow hd0.le (by linarith [div_pos hw0 hchi])
      _ = _ := by rw [Real.rpow_def_of_pos hd0]; congr 2; ring
  have hF_bound : ∀ᶠ dEta in atTop,
      ∀ᵐ w ∂(volume.restrict (Ioi (0 : ℝ))), ‖F dEta w‖ ≤ bound w := by
    filter_upwards [eventually_ge_atTop (max 1 (chiRho * kappa))] with dEta hdEta
    have hd1 : (1 : ℝ) ≤ dEta := le_trans (le_max_left _ _) hdEta
    have hdk : chiRho * kappa ≤ dEta := le_trans (le_max_right _ _) hdEta
    have hd0 : 0 < dEta := lt_of_lt_of_le zero_lt_one hd1
    refine (ae_restrict_mem measurableSet_Ioi).mono fun w hw ↦ ?_
    have hw0 : 0 < w := mem_Ioi.1 hw
    rw [Real.norm_of_nonneg (by dsimp [F]; positivity)]
    have hlog_div : Real.log dEta / dEta ≤ 1 :=
      (div_le_one hd0).2 (by linarith [Real.log_le_sub_one_of_pos hd0])
    have hexp_le : Real.exp (chiRho * kappa * (Real.log dEta / dEta)) ≤ Real.exp (chiRho * kappa) :=
      Real.exp_le_exp.2 (by nlinarith [mul_nonneg hchi.le hkappa])
    have hw_pow : (1 + w / chiRho) ^ (chiRho * kappa / dEta) ≤ 1 + w / chiRho :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith [div_pos hw0 hchi])
        ((div_le_one hd0).2 hdk)).trans_eq (Real.rpow_one _)
    have hrpow : (1 + dEta * w / chiRho) ^ (chiRho * kappa / dEta) ≤
        Real.exp (chiRho * kappa) * (1 + w / chiRho) :=
      (hbase_le hd1 hw0).trans (mul_le_mul hexp_le hw_pow (by positivity) (Real.exp_pos _).le)
    dsimp [F, bound]
    calc Real.exp (-w) * (1 + dEta * w / chiRho) ^ (chiRho * kappa / dEta)
        ≤ Real.exp (-w) * (Real.exp (chiRho * kappa) * (1 + w / chiRho)) :=
          mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le
      _ = _ := by ring
  have hF_lim : ∀ᵐ w ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun dEta ↦ F dEta w) atTop (𝓝 (Real.exp (-w))) := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun w hw ↦ ?_
    have hw0 : 0 < w := mem_Ioi.1 hw
    have hw_pos : 0 < 1 + w / chiRho := by linarith [div_pos hw0 hchi]
    have hupper : Tendsto (fun dEta : ℝ ↦
        Real.exp (chiRho * kappa * (Real.log dEta / dEta)) *
          (1 + w / chiRho) ^ (chiRho * kappa / dEta)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun dEta : ℝ ↦ Real.exp (chiRho * kappa * (Real.log dEta / dEta)))
          atTop (𝓝 (Real.exp (chiRho * kappa * 0))) :=
        Real.continuous_exp.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero)
      have h2 : Tendsto (fun dEta : ℝ ↦ (1 + w / chiRho) ^ (chiRho * kappa / dEta))
          atTop (𝓝 ((1 + w / chiRho) ^ (0 : ℝ))) :=
        (continuousAt_const.rpow continuousAt_id (Or.inl hw_pos.ne')).tendsto.comp
          (tendsto_const_nhds.div_atTop tendsto_id)
      simpa using h1.mul h2
    have hpow : Tendsto (fun dEta : ℝ ↦ (1 + dEta * w / chiRho) ^ (chiRho * kappa / dEta))
        atTop (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        ((eventually_gt_atTop (0 : ℝ)).mono fun _ hd ↦
          Real.one_le_rpow (by linarith [div_pos (mul_pos hd hw0) hchi]) (by positivity))
        ((eventually_ge_atTop (1 : ℝ)).mono fun _ hd1 ↦ hbase_le hd1 hw0)
    simpa [F] using tendsto_const_nhds.mul hpow
  have hdct := tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound
    hbound_int hF_lim
  rw [hIoi_one] at hdct
  exact hdct.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hd ↦
    (tailMassAheadC_div_eq_integral hd kappa).symm)

/-- Large-`D_η` limit in Sublimit C: for fixed `0 < χ_ρ` and `1 < κ`,
`colocBernoulliC chiRho dEta κ → 1 / κ` as `D_η → ∞`. -/
theorem tendsto_colocBernoulliC_atTop_dEta {chiRho kappa : ℝ}
    (hchi : 0 < chiRho) (hkappa : 1 < kappa) :
    Tendsto (fun dEta ↦ colocBernoulliC chiRho dEta kappa) atTop (𝓝 (1 / kappa)) :=
  tendsto_coloc_atTop_dEta_of_div hkappa
    (tendsto_tailMassAheadC_div_atTop_dEta hchi (zero_le_one.trans hkappa.le))
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hd ↦
      (colocBernoulliC_eq_mass_ratio hchi hd hkappa).symm)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hd ↦ tailMassBehind_eq hd hkappa)

/-- At critical sensitivity `κ = 2`, `colocBernoulliC chiRho dEta 2 → 1 / 2` as `D_η → ∞`. -/
theorem tendsto_colocBernoulliC_two_atTop_dEta {chiRho : ℝ} (hchi : 0 < chiRho) :
    Tendsto (fun dEta ↦ colocBernoulliC chiRho dEta 2) atTop (𝓝 (1 / 2)) :=
  tendsto_colocBernoulliC_atTop_dEta hchi one_lt_two

/-! ### Sublimit C large-`κ` super-exponential decay -/

private lemma lower_bound_upperIncompleteGamma_add_one {c s : ℝ}
    (hc : 0 < c) (hs : max c 1 ≤ s) :
    s ^ s * Real.exp (-(s + 1)) ≤ Real.upperIncompleteGamma (s + 1) c := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hs)
  rw [Real.upperIncompleteGamma_eq_integral hc.le]
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ ((s + 1) - 1) * Real.exp (-t)) (Ioi c) :=
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := s + 1) (c := 1) (by linarith)
      zero_lt_one hc.le).congr_fun (fun t _ ↦ by simp) measurableSet_Ioi
  have hsub : Ioc s (s + 1) ⊆ Ioi c :=
    fun t ht ↦ lt_of_le_of_lt (le_trans (le_max_left _ _) hs) ht.1
  have hmono1 :
      ∫ t in Ioc s (s + 1), t ^ ((s + 1) - 1) * Real.exp (-t) ≤
        ∫ t in Ioi c, t ^ ((s + 1) - 1) * Real.exp (-t) :=
    setIntegral_mono_set hint
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        mul_nonneg (Real.rpow_nonneg (hc.trans ht).le _) (Real.exp_pos _).le)
      (Eventually.of_forall hsub)
  have hmono2 :
      ∫ _ in Ioc s (s + 1), s ^ s * Real.exp (-(s + 1)) ≤
        ∫ t in Ioc s (s + 1), t ^ ((s + 1) - 1) * Real.exp (-t) := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub)
      measurableSet_Ioc fun t ht ↦ ?_
    rw [add_sub_cancel_right]
    exact mul_le_mul (Real.rpow_le_rpow hs0.le ht.1.le hs0.le)
      (Real.exp_le_exp.2 (neg_le_neg ht.2)) (Real.exp_pos _).le
      (Real.rpow_nonneg (hs0.le.trans ht.1.le) _)
  have hconst : ∫ _ in Ioc s (s + 1), s ^ s * Real.exp (-(s + 1)) =
      s ^ s * Real.exp (-(s + 1)) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith),
      add_sub_cancel_left, one_mul]
  linarith [hmono1, hmono2, hconst]

private lemma upper_bound_upperIncompleteGamma_add_one {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    Real.upperIncompleteGamma (s + 1) c ≤ 2 * (2 * s) ^ s * Real.exp (-s) := by
  rw [Real.upperIncompleteGamma_eq_integral hc.le]
  have hint_lhs : IntegrableOn (fun t : ℝ ↦ t ^ ((s + 1) - 1) * Real.exp (-t)) (Ioi c) :=
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := s + 1) (c := 1) (by linarith)
      zero_lt_one hc.le).congr_fun (fun t _ ↦ by simp) measurableSet_Ioi
  have hint_rhs :
      IntegrableOn (fun t : ℝ ↦ (2 * s) ^ s * Real.exp (-s) * Real.exp (-((1 / 2 : ℝ) * t)))
        (Ioi (0 : ℝ)) := by
    have h : IntegrableOn (fun t : ℝ ↦ (2 * s) ^ s * Real.exp (-s) *
        (t ^ ((1 : ℝ) - 1) * Real.exp (-((1 / 2 : ℝ) * t)))) (Ioi 0) :=
      (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := (1 : ℝ)) zero_lt_one
        (by norm_num : (0 : ℝ) < 1 / 2) le_rfl).const_mul ((2 * s) ^ s * Real.exp (-s))
    exact h.congr_fun (fun t _ ↦ by dsimp only; rw [sub_self, Real.rpow_zero, one_mul])
      measurableSet_Ioi
  have hmono1 :
      ∫ t in Ioi c, t ^ ((s + 1) - 1) * Real.exp (-t) ≤
        ∫ t in Ioi c, (2 * s) ^ s * Real.exp (-s) * Real.exp (-((1 / 2 : ℝ) * t)) := by
    refine setIntegral_mono_on hint_lhs (hint_rhs.mono_set (Ioi_subset_Ioi hc.le))
      measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := hc.trans ht
    have h2s : 0 < 2 * s := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos ht0 h2s)
    rw [Real.log_div ht0.ne' h2s.ne'] at hlog
    have hexp_le : s * Real.log t - t / 2 ≤ s * Real.log (2 * s) - s := by
      have := mul_le_mul_of_nonneg_left hlog hs.le
      nlinarith [show s * (t / (2 * s) - 1) = t / 2 - s by field_simp [h2s.ne']]
    have hrpow : t ^ s * Real.exp (-t / 2) ≤ (2 * s) ^ s * Real.exp (-s) := by
      rw [Real.rpow_def_of_pos ht0, Real.rpow_def_of_pos h2s, ← Real.exp_add, ← Real.exp_add,
        Real.exp_le_exp]
      linarith
    rw [add_sub_cancel_right, show t ^ s * Real.exp (-t) =
      (t ^ s * Real.exp (-t / 2)) * Real.exp (-((1 / 2) * t)) by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring]
    exact mul_le_mul_of_nonneg_right hrpow (Real.exp_pos _).le
  have hmono2 :
      ∫ t in Ioi c, (2 * s) ^ s * Real.exp (-s) * Real.exp (-((1 / 2 : ℝ) * t)) ≤
        ∫ t in Ioi (0 : ℝ), (2 * s) ^ s * Real.exp (-s) * Real.exp (-((1 / 2 : ℝ) * t)) :=
    setIntegral_mono_set hint_rhs
      ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ by positivity)
      (Eventually.of_forall (Ioi_subset_Ioi hc.le))
  have heval :
      ∫ t in Ioi (0 : ℝ), (2 * s) ^ s * Real.exp (-s) * Real.exp (-((1 / 2 : ℝ) * t)) =
        2 * (2 * s) ^ s * Real.exp (-s) := by
    rw [integral_const_mul]
    have hbase := Real.integral_Ioi_rpow_mul_exp_neg_mul (1 : ℝ) (c := (1 / 2 : ℝ))
      (by norm_num) le_rfl
    simp only [sub_self, Real.rpow_zero, one_mul, mul_zero,
      Real.upperIncompleteGamma_one_zero, Real.rpow_neg_one] at hbase
    rw [hbase]; norm_num; ring
  linarith [hmono1, hmono2, heval]

private lemma tendsto_log_upperIncompleteGamma_add_one_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun s : ℝ ↦ Real.log (Real.upperIncompleteGamma (s + 1) c) / (s * Real.log s))
      atTop (𝓝 1) := by
  have hslog : Tendsto (fun s : ℝ ↦ s * Real.log s) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop
  have hlow : Tendsto (fun s : ℝ ↦ 1 - 1 / Real.log s - 1 / (s * Real.log s)) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop Real.tendsto_log_atTop)).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hslog)
    simpa only [div_zero, sub_zero] using h
  have hup : Tendsto (fun s : ℝ ↦
      1 + Real.log 2 / (s * Real.log s) + (Real.log 2 - 1) / Real.log s) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := Real.log 2)).div_atTop hslog)).add
      ((tendsto_const_nhds (x := Real.log 2 - 1)).div_atTop Real.tendsto_log_atTop)
    simpa only [add_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop (max c 2)] with s hs
    have hs2 : 2 ≤ s := le_trans (le_max_right _ _) hs
    have hs0 : 0 < s := by linarith
    have hlog_pos : 0 < Real.log s := Real.log_pos (by linarith)
    have hlb := lower_bound_upperIncompleteGamma_add_one hc
      (max_le (le_trans (le_max_left _ _) hs) (by linarith))
    have hlog_lb : s * Real.log s - (s + 1) ≤ Real.log (Real.upperIncompleteGamma (s + 1) c) := by
      have hpos : 0 < s ^ s * Real.exp (-(s + 1)) :=
        mul_pos (Real.rpow_pos_of_pos hs0 _) (Real.exp_pos _)
      have hle := Real.log_le_log hpos hlb
      rwa [Real.log_mul (Real.rpow_pos_of_pos hs0 _).ne' (Real.exp_pos _).ne',
        Real.log_rpow hs0, Real.log_exp, ← sub_eq_add_neg] at hle
    refine le_trans ?_ (div_le_div_of_nonneg_right hlog_lb (mul_pos hs0 hlog_pos).le)
    field_simp [hs0.ne', hlog_pos.ne']; ring_nf; exact le_rfl
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs1
    have hs0 : 0 < s := zero_lt_one.trans hs1
    have hlog_pos : 0 < Real.log s := Real.log_pos hs1
    have hub := upper_bound_upperIncompleteGamma_add_one hc hs0
    have hlog_ub : Real.log (Real.upperIncompleteGamma (s + 1) c) ≤
        Real.log 2 + s * (Real.log 2 + Real.log s) - s := by
      have hle := Real.log_le_log (Real.upperIncompleteGamma_pos_of_pos_right hc) hub
      rw [Real.log_mul (mul_pos two_pos (Real.rpow_pos_of_pos (by positivity) _)).ne'
          (Real.exp_pos _).ne',
        Real.log_mul two_pos.ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
        Real.log_rpow (by positivity), Real.log_mul two_pos.ne' hs0.ne', Real.log_exp] at hle
      linarith
    exact (div_le_div_of_nonneg_right hlog_ub (mul_pos hs0 hlog_pos).le).trans_eq
      (by field_simp [hs0.ne', hlog_pos.ne']; ring)

/-- Large-`κ` super-exponential decay in Sublimit C (with `D_η` in place of the source's
typographical `D_ρ`): for fixed `0 < χ_ρ` and `0 < D_η`,
`log (colocBernoulliC chiRho dEta κ) / ((χ_ρ / D_η) * κ * log κ) → -1` as `κ → ∞`. -/
theorem tendsto_log_colocBernoulliC_atTop_kappa {chiRho dEta : ℝ}
    (hchi : 0 < chiRho) (hdEta : 0 < dEta) :
    Tendsto
      (fun kappa ↦ Real.log (colocBernoulliC chiRho dEta kappa) /
        ((chiRho / dEta) * kappa * Real.log kappa))
      atTop (𝓝 (-1)) := by
  let c : ℝ := chiRho / dEta
  have hc : 0 < c := div_pos hchi hdEta
  let T : ℝ → ℝ := fun kappa ↦
    (kappa - 1) * (Real.exp 1 * dEta ^ kappa / chiRho ^ kappa) ^ c *
      Real.upperIncompleteGamma (kappa * c + 1) c
  have hT_pos : ∀ᶠ kappa in atTop, 1 ≤ T kappa := by
    have hev_lin : ∀ᶠ kappa : ℝ in atTop, 1 ≤ (kappa - 1) * Real.exp (c - 1) :=
      ((tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_mul_const
        (Real.exp_pos (c - 1))) (eventually_ge_atTop 1)
    filter_upwards [hev_lin, eventually_ge_atTop (max (max 2 (1 / c)) (2 * Real.exp 1))] with
      kappa hke hkm
    have hk2 : 2 ≤ kappa := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hkm
    have hkc : 1 / c ≤ kappa := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hkm
    have hke_e : 2 * Real.exp 1 ≤ kappa := le_trans (le_max_right _ _) hkm
    have hkm1 : 0 ≤ kappa - 1 := by linarith
    have hs1 : max c 1 ≤ c * kappa := max_le (by nlinarith)
      (by have := mul_le_mul_of_nonneg_left hkc hc.le; rwa [mul_one_div_cancel hc.ne'] at this)
    have hlb := lower_bound_upperIncompleteGamma_add_one hc hs1
    have hck : (kappa / Real.exp 1) ^ (c * kappa) =
        c ^ (-(c * kappa)) * (c * kappa) ^ (c * kappa) * Real.exp (-(c * kappa)) := by
      have hc1 : (c * kappa) ^ (c * kappa) = c ^ (c * kappa) * kappa ^ (c * kappa) :=
        Real.mul_rpow hc.le (by linarith)
      have hc2 : (kappa / Real.exp 1) ^ (c * kappa) =
          kappa ^ (c * kappa) * Real.exp (-(c * kappa)) := by
        rw [Real.div_rpow (by linarith) (Real.exp_pos 1).le, div_eq_mul_inv,
          ← Real.rpow_neg (Real.exp_pos 1).le, Real.rpow_def_of_pos (Real.exp_pos 1),
          Real.log_exp, one_mul]
      rw [hc1, hc2, ← mul_assoc, ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul]
    have hprod_lb :
        (kappa - 1) * Real.exp (c - 1) * (kappa / Real.exp 1) ^ (c * kappa) ≤ T kappa := by
      have hpre := colocBernoulliC_prefactor_eq hchi hdEta kappa
      change (Real.exp 1 * dEta ^ kappa / chiRho ^ kappa) ^ c =
        Real.exp c * c ^ (-(kappa * c)) at hpre
      dsimp only [T]
      rw [hpre, mul_comm kappa c]
      calc (kappa - 1) * Real.exp (c - 1) * (kappa / Real.exp 1) ^ (c * kappa)
          = (kappa - 1) * (Real.exp c * c ^ (-(c * kappa))) *
              ((c * kappa) ^ (c * kappa) * Real.exp (-(c * kappa + 1))) := by
            rw [hck, show Real.exp (-(c * kappa + 1)) = Real.exp (-(c * kappa)) * Real.exp (-1) by
                rw [← Real.exp_add]; congr 1; ring,
              show Real.exp (c - 1) = Real.exp c * Real.exp (-1) by
                rw [← Real.exp_add]; congr 1]
            ring
        _ ≤ (kappa - 1) * (Real.exp c * c ^ (-(c * kappa))) *
              Real.upperIncompleteGamma (c * kappa + 1) c := by gcongr
    have hpow1 : 1 ≤ (kappa / Real.exp 1) ^ (c * kappa) :=
      Real.one_le_rpow (by rw [one_le_div (Real.exp_pos 1)]; linarith [Real.exp_pos 1])
        (by positivity)
    exact le_trans (one_le_mul_of_one_le_of_one_le hke hpow1) hprod_lb
  have hT_lim :
      Tendsto (fun kappa ↦ Real.log (T kappa) / (c * kappa * Real.log kappa)) atTop (𝓝 1) := by
    have hG := (tendsto_log_upperIncompleteGamma_add_one_atTop hc).comp
      (tendsto_id.const_mul_atTop hc)
    have hlog_ratio :
        Tendsto (fun kappa : ℝ ↦ Real.log (c * kappa) / Real.log kappa) atTop (𝓝 1) := by
      have h1 : Tendsto (fun kappa : ℝ ↦ Real.log c / Real.log kappa + 1) atTop (𝓝 (0 + 1)) :=
        (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
      rw [zero_add] at h1
      refine h1.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun kappa hk ↦ ?_)
      dsimp only
      rw [Real.log_mul hc.ne' (by linarith), add_div, div_self (Real.log_pos hk).ne']
    have hG' :
        Tendsto (fun kappa : ℝ ↦
            Real.log (Real.upperIncompleteGamma (kappa * c + 1) c) / (c * kappa * Real.log kappa))
          atTop (𝓝 1) := by
      have hmul := hG.mul hlog_ratio
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_gt_atTop (1 / c)] with kappa hk hkc
      have hck1 : 1 < c * kappa := by
        have := mul_lt_mul_of_pos_left hkc hc; rwa [mul_one_div_cancel hc.ne'] at this
      simp only [Function.comp_def, id_eq, mul_comm kappa c]
      field_simp [hc.ne', (by linarith : kappa ≠ 0), (Real.log_pos hk).ne',
        (Real.log_pos hck1).ne']
    have hrem1 : Tendsto (fun kappa : ℝ ↦ Real.log (kappa - 1) / (c * kappa * Real.log kappa))
        atTop (𝓝 0) := by
      have hlog1 : Tendsto (fun kappa : ℝ ↦ Real.log (kappa - 1) / (kappa - 1)) atTop (𝓝 0) :=
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
          (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
      have hfac : Tendsto (fun kappa : ℝ ↦ (kappa - 1) / (c * kappa * Real.log kappa))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun kappa : ℝ ↦ (1 - 1 / kappa) / (c * Real.log kappa)) atTop (𝓝 0) :=
          ((tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)).div_atTop
            (Real.tendsto_log_atTop.const_mul_atTop hc)
        refine h1.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun kappa hk ↦ ?_)
        field_simp [hc.ne', (by linarith : kappa ≠ 0), (Real.log_pos hk).ne']
      have hprod := hlog1.mul hfac
      rw [mul_zero] at hprod
      refine hprod.congr' ((eventually_gt_atTop (2 : ℝ)).mono fun kappa hk ↦ ?_)
      field_simp [(by linarith : kappa - 1 ≠ 0)]
    have hrem2 : Tendsto (fun kappa : ℝ ↦ c / (c * kappa * Real.log kappa)) atTop (𝓝 0) :=
      ((tendsto_const_nhds (x := c)).div_atTop
        ((tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop).const_mul_atTop hc)).congr'
        (Eventually.of_forall fun _ ↦ by simp only [id_eq]; ring)
    have hrem3 :
        Tendsto (fun kappa : ℝ ↦ -(c * kappa * Real.log c) / (c * kappa * Real.log kappa))
          atTop (𝓝 0) := by
      refine ((tendsto_const_nhds (x := -Real.log c)).div_atTop Real.tendsto_log_atTop).congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with kappa hk
      field_simp [hc.ne', (by linarith : kappa ≠ 0), (Real.log_pos hk).ne']
    have hsum := ((hrem1.add hrem2).add hrem3).add hG'
    simp only [zero_add] at hsum
    refine hsum.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun kappa hk ↦ ?_)
    have hpre := colocBernoulliC_prefactor_eq hchi hdEta kappa
    change (Real.exp 1 * dEta ^ kappa / chiRho ^ kappa) ^ c =
      Real.exp c * c ^ (-(kappa * c)) at hpre
    dsimp only [T]
    rw [hpre, mul_comm kappa c,
      Real.log_mul (mul_pos (sub_pos.2 hk) (mul_pos (Real.exp_pos _)
        (Real.rpow_pos_of_pos hc _))).ne' (Real.upperIncompleteGamma_pos_of_pos_right hc).ne',
      Real.log_mul (sub_pos.2 hk).ne' (mul_pos (Real.exp_pos _)
        (Real.rpow_pos_of_pos hc _)).ne',
      Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hc _).ne',
      Real.log_exp, Real.log_rpow hc]
    ring
  have hlog1T :
      Tendsto (fun kappa ↦ Real.log (1 + T kappa) / (c * kappa * Real.log kappa)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun kappa ↦ Real.log 2 / (c * kappa * Real.log kappa)) atTop (𝓝 0) :=
      ((tendsto_const_nhds (x := Real.log 2)).div_atTop
        ((tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop).const_mul_atTop hc)).congr'
        (Eventually.of_forall fun _ ↦ by simp only [id_eq]; ring)
    have hupper : Tendsto (fun kappa ↦ Real.log 2 / (c * kappa * Real.log kappa) +
        Real.log (T kappa) / (c * kappa * Real.log kappa)) atTop (𝓝 1) := by
      simpa using h0.add hT_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hT_lim hupper ?_ ?_
    · filter_upwards [hT_pos, eventually_gt_atTop (1 : ℝ)] with kappa hTk hk
      exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith))
        (mul_pos (mul_pos hc (by linarith)) (Real.log_pos hk)).le
    · filter_upwards [hT_pos, eventually_gt_atTop (1 : ℝ)] with kappa hTk hk
      have hle : Real.log (1 + T kappa) ≤ Real.log 2 + Real.log (T kappa) := by
        rw [← Real.log_mul two_pos.ne' (by linarith)]
        exact Real.log_le_log (by linarith) (by linarith)
      simpa [add_div] using div_le_div_of_nonneg_right hle
        (mul_pos (mul_pos hc (by linarith)) (Real.log_pos hk)).le
  refine hlog1T.neg.congr' (Eventually.of_forall fun kappa ↦ ?_)
  dsimp only
  rw [colocBernoulliC_apply, Real.log_inv, neg_div]
  have hmc : kappa * (chiRho / dEta) = kappa * chiRho / dEta := (mul_div_assoc _ _ _).symm
  dsimp only [T, c]
  rw [hmc]

/-- In Sublimit C, `colocBernoulliC chiRho dEta κ → 0` as `κ → ∞`. -/
theorem tendsto_colocBernoulliC_atTop_kappa {chiRho dEta : ℝ}
    (hchi : 0 < chiRho) (hdEta : 0 < dEta) :
    Tendsto (fun kappa ↦ colocBernoulliC chiRho dEta kappa) atTop (𝓝 0) := by
  let c : ℝ := chiRho / dEta
  have hc : 0 < c := div_pos hchi hdEta
  have hC_ub : ∀ᶠ kappa in atTop,
      Real.log (colocBernoulliC chiRho dEta kappa) ≤ -(c / 2) * kappa * Real.log kappa := by
    have hhalf := tendsto_log_colocBernoulliC_atTop_kappa hchi hdEta
      (Iio_mem_nhds (by norm_num : (-1 : ℝ) < -1 / 2))
    filter_upwards [hhalf, eventually_gt_atTop (1 : ℝ)] with kappa hlt hk1
    have hden : 0 < c * kappa * Real.log kappa :=
      mul_pos (mul_pos hc (by linarith)) (Real.log_pos hk1)
    linarith [(div_le_iff₀ hden).1 hlt.le]
  have hbot : Tendsto (fun kappa : ℝ ↦ -(c / 2) * kappa * Real.log kappa) atTop atBot := by
    simpa [mul_assoc] using tendsto_neg_atBot_iff.2
      ((tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop).const_mul_atTop (half_pos hc))
  refine (Real.tendsto_exp_atBot.comp (tendsto_atBot_mono' _ hC_ub hbot)).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with kappa hk
  exact Real.exp_log (colocBernoulliC_pos hchi hdEta hk)

/-! ### Sublimit C monotonicity, critical `κ_cr`, and convergence `κ_cr → 2` -/

/-- Continuity of `κ ↦ tailMassAheadC chiRho dEta κ` on `ℝ` for `0 < χ_ρ`, `0 < D_η`. -/
theorem continuous_tailMassAheadC_kappa {chiRho dEta : ℝ} (hchi : 0 < chiRho) (hdEta : 0 < dEta) :
    Continuous (fun kappa ↦ tailMassAheadC chiRho dEta kappa) := by
  rw [continuous_iff_continuousAt]
  intro kappa₀
  rw [ContinuousAt]
  simp only [tailMassAheadC_apply]
  let K : ℝ := kappa₀ + 1
  let F : ℝ → ℝ → ℝ := fun kappa z ↦
    Real.exp (-z / dEta) * (1 + z / chiRho) ^ (chiRho * kappa / dEta)
  let bound : ℝ → ℝ := fun z ↦
    Real.exp (-z / dEta) * (1 + z / chiRho) ^ (chiRho * K / dEta)
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_
    (integrableOn_tailMassAheadC hchi hdEta K) ?_
  · exact Eventually.of_forall fun _ ↦ ContinuousOn.aestronglyMeasurable (fun z hz ↦
      ((Real.continuous_exp.comp (continuous_neg.div_const _)).continuousAt.mul
        ((continuousAt_const.add (continuousAt_id.div_const _)).rpow continuousAt_const
          (Or.inl (by linarith [div_pos (mem_Ioi.1 hz) hchi] : 1 + z / chiRho ≠ 0))))
        |>.continuousWithinAt) measurableSet_Ioi
  · filter_upwards [eventually_le_nhds (by linarith : kappa₀ < K)] with kappa hk
    refine (ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦ ?_
    have h1 : 1 ≤ 1 + z / chiRho := by linarith [div_pos (mem_Ioi.1 hz) hchi]
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h1 (by gcongr)) (Real.exp_pos _).le
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦ ?_
    have hpos : 0 < 1 + z / chiRho := by linarith [div_pos (mem_Ioi.1 hz) hchi]
    exact tendsto_const_nhds.mul ((continuousAt_const.rpow
      ((continuousAt_const.mul continuousAt_id).div_const _) (Or.inl hpos.ne')).tendsto)

/-- For fixed `0 < χ_ρ`, `0 < D_η`, `κ ↦ colocBernoulliC chiRho dEta κ` is strictly decreasing
on `(1, ∞)`. -/
theorem colocBernoulliC_strictAntiOn_kappa {chiRho dEta : ℝ}
    (hchi : 0 < chiRho) (hdEta : 0 < dEta) :
    StrictAntiOn (fun kappa ↦ colocBernoulliC chiRho dEta kappa) (Ioi 1) := by
  refine coloc_strictAntiOn_of_mass (tail := tailMassBehind dEta)
    (fun hk ↦ (colocBernoulliC_eq_mass_ratio hchi hdEta hk).symm)
    (fun _ ↦ tailMassAheadC_pos hchi hdEta _) (fun hk ↦ tailMassBehind_pos hdEta hk)
    (fun hk₁ hlt ↦ ?_) (fun hk₁ hlt ↦ ?_)
  · rw [tailMassBehind_eq hdEta hk₁, tailMassBehind_eq hdEta (hk₁.trans hlt)]
    exact div_lt_div_of_pos_left hdEta (sub_pos.2 hk₁) (by linarith)
  · rw [tailMassAheadC_apply, tailMassAheadC_apply]
    refine setIntegral_mono_on (integrableOn_tailMassAheadC hchi hdEta _)
      (integrableOn_tailMassAheadC hchi hdEta _) measurableSet_Ioi fun z hz ↦ ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by linarith [div_pos (mem_Ioi.1 hz) hchi]) (by gcongr)) (Real.exp_pos _).le

/-- Right-hand limit `colocBernoulliC chiRho dEta κ → 1` as `κ → 1⁺`. -/
theorem tendsto_colocBernoulliC_nhdsGT_one {chiRho dEta : ℝ}
    (hchi : 0 < chiRho) (hdEta : 0 < dEta) :
    Tendsto (fun kappa ↦ colocBernoulliC chiRho dEta kappa) (𝓝[>] 1) (𝓝 1) := by
  let g : ℝ → ℝ := fun kappa ↦ (1 + (kappa - 1) / dEta * tailMassAheadC chiRho dEta kappa)⁻¹
  have hg : ContinuousAt g 1 := ContinuousAt.inv₀ (continuousAt_const.add
    (((continuousAt_id.sub continuousAt_const).div_const _).mul
      (continuous_tailMassAheadC_kappa hchi hdEta).continuousAt)) (by norm_num)
  have hg1 : g 1 = 1 := by simp [g]
  refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_ |>.trans_eq (congrArg 𝓝 hg1)
  filter_upwards [self_mem_nhdsWithin] with kappa hk
  rw [← colocBernoulliC_eq_mass_ratio hchi hdEta hk, tailMassBehind_eq hdEta hk]
  dsimp [g]; congr 1; field_simp [hdEta.ne', (sub_pos.2 hk).ne']

/-- Continuity of `κ ↦ colocBernoulliC chiRho dEta κ` on `(1, ∞)`. -/
theorem continuousOn_colocBernoulliC_Ioi_one {chiRho dEta : ℝ}
    (hchi : 0 < chiRho) (hdEta : 0 < dEta) :
    ContinuousOn (fun kappa ↦ colocBernoulliC chiRho dEta kappa) (Ioi 1) := by
  intro kappa hk
  let g : ℝ → ℝ := fun k ↦ (1 + (k - 1) / dEta * tailMassAheadC chiRho dEta k)⁻¹
  have hpos : 0 < 1 + (kappa - 1) / dEta * tailMassAheadC chiRho dEta kappa := by
    have := mul_pos (div_pos (sub_pos.2 hk) hdEta) (tailMassAheadC_pos hchi hdEta kappa); linarith
  have hg : ContinuousAt g kappa := ContinuousAt.inv₀ (continuousAt_const.add
    (((continuousAt_id.sub continuousAt_const).div_const _).mul
      (continuous_tailMassAheadC_kappa hchi hdEta).continuousAt)) hpos.ne'
  refine hg.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hk)] with k hk'
    rw [← colocBernoulliC_eq_mass_ratio hchi hdEta hk', tailMassBehind_eq hdEta hk']
    dsimp [g]; congr 1; field_simp [hdEta.ne', (sub_pos.2 hk').ne']
  · rw [← colocBernoulliC_eq_mass_ratio hchi hdEta hk, tailMassBehind_eq hdEta hk]
    dsimp [g]; congr 1; field_simp [hdEta.ne', (sub_pos.2 hk).ne']

/-- Existence and uniqueness of the critical sensitivity `κ_cr > 1` solving
`colocBernoulliC chiRho dEta κ = 1 / 2`. -/
theorem existsUnique_colocBernoulliC_eq_half {chiRho dEta : ℝ}
    (hchi : 0 < chiRho) (hdEta : 0 < dEta) :
    ∃! kappa : ℝ, kappa ∈ Ioi 1 ∧ colocBernoulliC chiRho dEta kappa = 1 / 2 :=
  existsUnique_eq_half_of_strictAntiOn (continuousOn_colocBernoulliC_Ioi_one hchi hdEta)
    (colocBernoulliC_strictAntiOn_kappa hchi hdEta)
    (tendsto_colocBernoulliC_nhdsGT_one hchi hdEta)
    (tendsto_colocBernoulliC_atTop_kappa hchi hdEta)

/-- In Sublimit C, any branch `κ_cr(D_η) > 1` solving `colocBernoulliC chiRho D_η κ_cr = 1 / 2`
satisfies `κ_cr(D_η) → 2` as `D_η → ∞`. -/
theorem tendsto_criticalKappaC_atTop_dEta {chiRho : ℝ} (hchi : 0 < chiRho)
    {kappaCrit : ℝ → ℝ}
    (hspec : ∀ᶠ dEta in atTop, 1 < kappaCrit dEta ∧
      colocBernoulliC chiRho dEta (kappaCrit dEta) = 1 / 2) :
    Tendsto kappaCrit atTop (𝓝 2) :=
  tendsto_criticalKappa_of_bounds
    (fun hd0 ↦ colocBernoulliC_strictAntiOn_kappa hchi hd0)
    (fun hk ↦ tendsto_colocBernoulliC_atTop_dEta hchi hk) hspec

/-! ### Sublimit D: sharp interface with short-range signalling precursor -/

private lemma tailMassAheadD_cov_setup {dEta kappa : ℝ} (hdEta : 0 < dEta) (hkappa : 0 < kappa) :
    let b : ℝ := kappa / dEta
    let φ : ℝ → ℝ := fun z ↦ b * Real.exp (-z)
    let g : ℝ → ℝ := fun t ↦
      (Real.exp kappa * dEta / kappa) ^ (1 / dEta) * (t ^ (1 / dEta - 1) * Real.exp (-t))
    (∀ z ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (-b * Real.exp (-z)) (Ioi 0) z) ∧
      InjOn φ (Ioi (0 : ℝ)) ∧ φ '' Ioi (0 : ℝ) = Ioo 0 b ∧
      ∀ z : ℝ, |(-b * Real.exp (-z))| • g (φ z) =
        Real.exp (-(z - kappa * (1 - Real.exp (-z))) / dEta) := by
  intro b φ g
  have hb : 0 < b := div_pos hkappa hdEta
  refine ⟨fun z _ ↦ ?_, fun z₁ _ z₂ _ hz ↦ ?_, ?_, fun z ↦ ?_⟩
  · simpa [φ, mul_neg] using ((hasDerivAt_neg z).exp.const_mul b).hasDerivWithinAt (s := Ioi 0)
  · dsimp [φ] at hz; exact neg_inj.1 (Real.exp_injective (mul_left_cancel₀ hb.ne' hz))
  · ext t; simp only [mem_image, mem_Ioi, mem_Ioo, φ]
    refine ⟨?_, fun ⟨ht0, htb⟩ ↦ ⟨-Real.log (t / b),
      neg_pos.2 (Real.log_neg (div_pos ht0 hb) ((div_lt_one hb).2 htb)), ?_⟩⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨mul_pos hb (Real.exp_pos _),
        mul_lt_of_lt_one_right hb (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hz))⟩
    · rw [neg_neg, Real.exp_log (div_pos ht0 hb), mul_div_cancel₀ _ hb.ne']
  · have hφ_pos : 0 < φ z := mul_pos hb (Real.exp_pos _)
    have habs : |-b * Real.exp (-z)| = φ z := by rw [neg_mul, abs_neg, abs_of_pos hφ_pos]
    rw [smul_eq_mul, habs]
    have hrpow1 : (φ z) ^ (1 / dEta - 1) * φ z = (φ z) ^ (1 / dEta) := by
      conv_rhs => rw [← sub_add_cancel (1 / dEta) 1]
      rw [Real.rpow_add hφ_pos, Real.rpow_one]
    have hpre : (Real.exp kappa * dEta / kappa) ^ (1 / dEta) * (φ z) ^ (1 / dEta) =
        Real.exp (kappa / dEta) * Real.exp (-z / dEta) := by
      rw [← Real.mul_rpow (div_pos (mul_pos (Real.exp_pos _) hdEta) hkappa).le hφ_pos.le]
      have hmul : Real.exp kappa * dEta / kappa * φ z = Real.exp kappa * Real.exp (-z) := by
        dsimp [φ, b]; field_simp [hdEta.ne', hkappa.ne']
      rw [hmul, Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le,
        Real.rpow_def_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _),
        Real.log_exp, Real.log_exp]
      congr 2 <;> ring
    dsimp [g]
    calc φ z * ((Real.exp kappa * dEta / kappa) ^ (1 / dEta) *
          ((φ z) ^ (1 / dEta - 1) * Real.exp (-(φ z))))
        = ((Real.exp kappa * dEta / kappa) ^ (1 / dEta) * ((φ z) ^ (1 / dEta - 1) * φ z)) *
            Real.exp (-(φ z)) := by ring
      _ = Real.exp (kappa / dEta) * Real.exp (-z / dEta) * Real.exp (-(φ z)) := by rw [hrpow1, hpre]
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [φ, b]; ring

/-- For `0 < D_η` and `0 < κ`, the Sublimit D leading-edge sensor density is integrable on
`(0, ∞)`. -/
theorem integrableOn_tailMassAheadD {dEta kappa : ℝ} (hdEta : 0 < dEta) (hkappa : 0 < kappa) :
    IntegrableOn (fun z : ℝ ↦ Real.exp (-(z - kappa * (1 - Real.exp (-z))) / dEta))
      (Ioi (0 : ℝ)) := by
  let g : ℝ → ℝ := fun t ↦
    (Real.exp kappa * dEta / kappa) ^ (1 / dEta) * (t ^ (1 / dEta - 1) * Real.exp (-t))
  obtain ⟨hderiv, hinj, himg, heq⟩ := tailMassAheadD_cov_setup hdEta hkappa
  have hg_int : IntegrableOn g (Ioo 0 (kappa / dEta)) :=
    ((TauCeti.intervalIntegrable_rpow_mul_exp_neg (p := 1 / dEta - 1)
      (by linarith [div_pos one_pos hdEta]) 0 (kappa / dEta)).1.mono_set Ioo_subset_Ioc_self)
      |>.const_mul _
  have hcomp := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    hderiv hinj g).1 (himg ▸ hg_int)
  exact hcomp.congr_fun (fun z _ ↦ heq z) measurableSet_Ioi

/-- Exact evaluation of the Sublimit D leading-edge mass `I_+` in terms of
`TauCeti.lowerIncompleteGamma` for `0 < D_η` and `0 < κ`. -/
theorem tailMassAheadD_eq {dEta kappa : ℝ} (hdEta : 0 < dEta) (hkappa : 0 < kappa) :
    tailMassAheadD dEta kappa =
      (Real.exp kappa * dEta / kappa) ^ (1 / dEta) *
        TauCeti.lowerIncompleteGamma (1 / dEta) (kappa / dEta) := by
  have hb : 0 < kappa / dEta := div_pos hkappa hdEta
  let g : ℝ → ℝ := fun t ↦
    (Real.exp kappa * dEta / kappa) ^ (1 / dEta) * (t ^ (1 / dEta - 1) * Real.exp (-t))
  obtain ⟨hderiv, hinj, himg, heq⟩ := tailMassAheadD_cov_setup hdEta hkappa
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g
  rw [himg] at hcov
  have hlhs : ∫ t in Ioo 0 (kappa / dEta), g t =
      (Real.exp kappa * dEta / kappa) ^ (1 / dEta) *
        TauCeti.lowerIncompleteGamma (1 / dEta) (kappa / dEta) := by
    dsimp [g]
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb.le,
      TauCeti.lowerIncompleteGamma_eq_integral hb.le]
  have hrhs : ∫ z in Ioi (0 : ℝ), |(-(kappa / dEta) * Real.exp (-z))| •
      g ((kappa / dEta) * Real.exp (-z)) = tailMassAheadD dEta kappa := by
    rw [tailMassAheadD_apply]; exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ heq z
  exact hrhs.symm.trans (hcov.symm.trans hlhs)

/-- Positivity of `tailMassAheadD` for `0 < D_η` and `0 < κ`. -/
theorem tailMassAheadD_pos {dEta kappa : ℝ} (hdEta : 0 < dEta) (hkappa : 0 < kappa) :
    0 < tailMassAheadD dEta kappa := by
  rw [tailMassAheadD_eq hdEta hkappa]
  have hs : 0 < 1 / dEta := div_pos one_pos hdEta
  have hreg := TauCeti.regularizedGamma_pos hs (div_pos hkappa hdEta)
  rw [TauCeti.regularizedGamma_eq_div, lt_div_iff₀ (Real.Gamma_pos_of_pos hs), zero_mul] at hreg
  exact mul_pos (Real.rpow_pos_of_pos (div_pos (mul_pos (Real.exp_pos _) hdEta) hkappa) _) hreg

/-- Equivalence between `(1 + I_+ / I_-)⁻¹` and `colocBernoulliD` for `0 < D_η` and `1 < κ`. -/
theorem colocBernoulliD_eq_mass_ratio {dEta kappa : ℝ}
    (hdEta : 0 < dEta) (hkappa : 1 < kappa) :
    (1 + tailMassAheadD dEta kappa / tailMassBehind dEta kappa)⁻¹ =
      colocBernoulliD dEta kappa := by
  rw [tailMassAheadD_eq hdEta (zero_lt_one.trans hkappa), tailMassBehind_eq hdEta hkappa,
    colocBernoulliD_apply]
  congr 1; field_simp [hdEta.ne', (sub_pos.2 hkappa).ne']

/-- Positivity of `colocBernoulliD` for `0 < D_η` and `1 < κ`. -/
theorem colocBernoulliD_pos {dEta kappa : ℝ} (hdEta : 0 < dEta) (hkappa : 1 < kappa) :
    0 < colocBernoulliD dEta kappa := by
  rw [← colocBernoulliD_eq_mass_ratio hdEta hkappa]
  have hpos := div_pos (tailMassAheadD_pos hdEta (zero_lt_one.trans hkappa))
    (tailMassBehind_pos hdEta hkappa)
  positivity

/-- Strict upper bound `colocBernoulliD < 1` for `0 < D_η` and `1 < κ`. -/
theorem colocBernoulliD_lt_one {dEta kappa : ℝ} (hdEta : 0 < dEta) (hkappa : 1 < kappa) :
    colocBernoulliD dEta kappa < 1 := by
  rw [← colocBernoulliD_eq_mass_ratio hdEta hkappa]
  have hpos := div_pos (tailMassAheadD_pos hdEta (zero_lt_one.trans hkappa))
    (tailMassBehind_pos hdEta hkappa)
  exact inv_lt_one_of_one_lt₀ (by linarith)

/-- Maximal mixing `colocBernoulliD = 1 / 2` holds iff ahead and rear sensor masses are equal. -/
theorem colocBernoulliD_eq_half_iff {dEta kappa : ℝ} (hdEta : 0 < dEta) (hkappa : 1 < kappa) :
    colocBernoulliD dEta kappa = 1 / 2 ↔
      tailMassAheadD dEta kappa = tailMassBehind dEta kappa := by
  rw [← colocBernoulliD_eq_mass_ratio hdEta hkappa]
  exact eq_half_iff_div_eq_one (tailMassBehind_pos hdEta hkappa)

/-! ### Sublimit D large-`D_η` asymptotics -/

private lemma tailMassAheadD_div_eq_integral {dEta : ℝ} (hdEta : 0 < dEta) (kappa : ℝ) :
    tailMassAheadD dEta kappa / dEta =
      ∫ w in Ioi (0 : ℝ), Real.exp (-w) * Real.exp (kappa * (1 - Real.exp (-dEta * w)) / dEta) := by
  have hcov := integral_comp_mul_left_Ioi
    (fun z ↦ Real.exp (-(z - kappa * (1 - Real.exp (-z))) / dEta)) 0 hdEta
  simp only [mul_zero, smul_eq_mul] at hcov
  rw [tailMassAheadD_apply, div_eq_inv_mul, ← hcov]
  refine setIntegral_congr_fun measurableSet_Ioi fun (w : ℝ) _ ↦ ?_
  rw [← Real.exp_add]; congr 1; field_simp [hdEta.ne']; ring

private lemma tendsto_tailMassAheadD_div_atTop_dEta {kappa : ℝ} (hkappa : 0 ≤ kappa) :
    Tendsto (fun dEta ↦ tailMassAheadD dEta kappa / dEta) atTop (𝓝 1) := by
  let F : ℝ → ℝ → ℝ := fun dEta w ↦
    Real.exp (-w) * Real.exp (kappa * (1 - Real.exp (-dEta * w)) / dEta)
  let bound : ℝ → ℝ := fun w ↦ Real.exp kappa * Real.exp (-w)
  have hIoi_one : ∫ w in Ioi (0 : ℝ), Real.exp (-w) = 1 := by
    simpa using Real.integral_Ioi_rpow_mul_exp_neg_mul (1 : ℝ) zero_lt_one le_rfl
  have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun w : ℝ ↦ Real.exp (-w)) (Ioi 0) :=
      (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := (1 : ℝ))
        zero_lt_one zero_lt_one le_rfl).congr_fun
        (fun w _ ↦ by dsimp only; rw [sub_self, Real.rpow_zero, one_mul, one_mul])
        measurableSet_Ioi
    exact h1.const_mul (Real.exp kappa)
  have hF_meas : ∀ᶠ dEta in atTop,
      AEStronglyMeasurable (F dEta) (volume.restrict (Ioi (0 : ℝ))) :=
    Eventually.of_forall fun _ ↦ ContinuousOn.aestronglyMeasurable
      ((Real.continuous_exp.comp continuous_neg).mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp
          (continuous_const.mul continuous_id)))).div_const _))).continuousOn measurableSet_Ioi
  have hF_bound : ∀ᶠ dEta in atTop,
      ∀ᵐ w ∂(volume.restrict (Ioi (0 : ℝ))), ‖F dEta w‖ ≤ bound w := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with dEta hd1
    have hd0 : 0 < dEta := lt_of_lt_of_le zero_lt_one hd1
    refine (ae_restrict_mem measurableSet_Ioi).mono fun w hw ↦ ?_
    have hw0 : 0 < w := mem_Ioi.1 hw
    have hexp_le : Real.exp (-dEta * w) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have harg_le : kappa * (1 - Real.exp (-dEta * w)) / dEta ≤ kappa := by
      have : kappa * (1 - Real.exp (-dEta * w)) ≤ kappa * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-dEta * w)]) hkappa
      exact (div_le_div_of_nonneg_right this hd0.le).trans
        ((div_le_iff₀ hd0).2 (by nlinarith))
    rw [Real.norm_of_nonneg (by dsimp [F]; positivity)]
    dsimp [F, bound]
    rw [mul_comm (Real.exp kappa)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 harg_le) (Real.exp_pos _).le
  have hF_lim : ∀ᵐ w ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun dEta ↦ F dEta w) atTop (𝓝 (Real.exp (-w))) := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun w hw ↦ ?_
    have hw0 : 0 < w := mem_Ioi.1 hw
    have harg_lim :
        Tendsto (fun dEta : ℝ ↦ kappa * (1 - Real.exp (-dEta * w)) / dEta) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_const_nhds (x := kappa)).div_atTop tendsto_id)
        ((eventually_gt_atTop (0 : ℝ)).mono fun d hd ↦ div_nonneg (mul_nonneg hkappa
          (by linarith [Real.exp_le_one_iff.2 (by nlinarith : -d * w ≤ 0)])) hd.le)
        ((eventually_gt_atTop (0 : ℝ)).mono fun d hd ↦ div_le_div_of_nonneg_right
          ((mul_le_mul_of_nonneg_left
            (show 1 - Real.exp (-d * w) ≤ 1 by linarith [Real.exp_pos (-d * w)])
            hkappa).trans_eq (mul_one _)) hd.le)
    simpa [F] using tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp harg_lim)
  have hdct := tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound
    hbound_int hF_lim
  rw [hIoi_one] at hdct
  exact hdct.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hd ↦
    (tailMassAheadD_div_eq_integral hd kappa).symm)

/-- Large-`D_η` limit in Sublimit D: for fixed `1 < κ`,
`colocBernoulliD dEta κ → 1 / κ` as `D_η → ∞`. -/
theorem tendsto_colocBernoulliD_atTop_dEta {kappa : ℝ} (hkappa : 1 < kappa) :
    Tendsto (fun dEta ↦ colocBernoulliD dEta kappa) atTop (𝓝 (1 / kappa)) :=
  tendsto_coloc_atTop_dEta_of_div hkappa
    (tendsto_tailMassAheadD_div_atTop_dEta (zero_le_one.trans hkappa.le))
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hd ↦ (colocBernoulliD_eq_mass_ratio hd hkappa).symm)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hd ↦ tailMassBehind_eq hd hkappa)

/-- At critical sensitivity `κ = 2`, `colocBernoulliD dEta 2 → 1 / 2` as `D_η → ∞`. -/
theorem tendsto_colocBernoulliD_two_atTop_dEta :
    Tendsto (fun dEta ↦ colocBernoulliD dEta 2) atTop (𝓝 (1 / 2)) :=
  tendsto_colocBernoulliD_atTop_dEta one_lt_two

/-! ### Sublimit D large-`κ` asymptotics -/

/-- Exact large-`κ` asymptotic equivalence in Sublimit D (retaining the exact
`Γ(1 / D_η)⁻¹` prefactor): for fixed `0 < D_η`,
`colocBernoulliD dEta κ ~ Γ(1 / D_η)⁻¹ * (κ / D_η) ^ (1 / D_η - 1) * exp (-κ / D_η)`. -/
theorem colocBernoulliD_isEquivalent_atTop_kappa {dEta : ℝ} (hdEta : 0 < dEta) :
    colocBernoulliD dEta ~[atTop]
      fun kappa ↦ (Real.Gamma (1 / dEta))⁻¹ * (kappa / dEta) ^ (1 / dEta - 1) *
        Real.exp (-kappa / dEta) := by
  let s : ℝ := 1 / dEta
  have hs : 0 < s := div_pos one_pos hdEta
  have hG : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  let g : ℝ → ℝ := fun kappa ↦
    (Real.Gamma s)⁻¹ * (kappa / dEta) ^ (s - 1) * Real.exp (-kappa / dEta)
  refine isEquivalent_of_tendsto_one ?_
  change Tendsto (fun kappa : ℝ ↦ colocBernoulliD dEta kappa / g kappa) atTop (𝓝 1)
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have h := (tendsto_rpow_div_mul_exp_atTop_zero hdEta (s := s - 1)).const_mul (Real.Gamma s)⁻¹
    rw [mul_zero] at h
    exact h.congr' (Eventually.of_forall fun _ ↦ by dsimp [g]; ring)
  have hlin_lim : Tendsto (fun kappa : ℝ ↦ (kappa - 1) / kappa) atTop (𝓝 1) := by
    refine ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)).congr' ?_
      |>.trans_eq (congrArg 𝓝 (sub_zero 1))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with kappa hk
    dsimp only [id_eq]; field_simp [hk.ne']
  have hgam_lim :
      Tendsto (fun kappa : ℝ ↦ TauCeti.lowerIncompleteGamma s (kappa / dEta) / Real.Gamma s)
        atTop (𝓝 1) := by
    have h := ((TauCeti.tendsto_lowerIncompleteGamma_atTop hs).comp
      (tendsto_id.atTop_div_const hdEta)).div_const (Real.Gamma s)
    rwa [div_self hG.ne'] at h
  have hrec_lim : Tendsto (fun kappa : ℝ ↦ (colocBernoulliD dEta kappa / g kappa)⁻¹)
      atTop (𝓝 1) := by
    have h := hg_lim.add (hlin_lim.mul hgam_lim)
    rw [zero_add, mul_one] at h
    refine h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun kappa hk ↦ ?_)
    have hk0 : 0 < kappa / dEta := div_pos hk hdEta
    have h1 : (Real.exp kappa * dEta / kappa) ^ s =
        Real.exp (kappa / dEta) * (kappa / dEta) ^ (-s) := by
      rw [show Real.exp kappa * dEta / kappa = Real.exp kappa * (kappa / dEta)⁻¹ by
          rw [inv_div]; ring,
        Real.mul_rpow (Real.exp_pos _).le (inv_nonneg.2 hk0.le),
        Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, Real.inv_rpow hk0.le,
        Real.rpow_neg hk0.le]
      congr 2; dsimp [s]; ring
    have hpow : (Real.exp kappa * dEta / kappa) ^ s *
        ((kappa / dEta) ^ (s - 1) * Real.exp (-kappa / dEta)) = dEta / kappa := by
      rw [h1, show Real.exp (kappa / dEta) * (kappa / dEta) ^ (-s) *
          ((kappa / dEta) ^ (s - 1) * Real.exp (-kappa / dEta)) =
          (Real.exp (kappa / dEta) * Real.exp (-kappa / dEta)) *
          ((kappa / dEta) ^ (-s) * (kappa / dEta) ^ (s - 1)) by ring,
        ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, one_mul,
        ← Real.rpow_add hk0, show -s + (s - 1) = -1 by ring, Real.rpow_neg_one, inv_div]
    dsimp only
    rw [inv_div, colocBernoulliD_apply, div_inv_eq_mul]
    calc g kappa + (kappa - 1) / kappa *
          (TauCeti.lowerIncompleteGamma s (kappa / dEta) / Real.Gamma s)
        = g kappa + (kappa - 1) / dEta * (Real.Gamma s)⁻¹ *
            ((Real.exp kappa * dEta / kappa) ^ s *
              ((kappa / dEta) ^ (s - 1) * Real.exp (-kappa / dEta))) *
            TauCeti.lowerIncompleteGamma s (kappa / dEta) := by
          rw [hpow]; field_simp [hk.ne', hdEta.ne', hG.ne']
      _ = _ := by dsimp [g, s]; ring
  have hinv := hrec_lim.inv₀ one_ne_zero
  rw [inv_one] at hinv
  exact hinv.congr' (Eventually.of_forall fun _ ↦ inv_inv _)

/-- Large-`κ` order estimate in Sublimit D:
`colocBernoulliD dEta κ =Θ (κ / D_η) ^ (1 / D_η - 1) * exp (-κ / D_η)` for fixed `0 < D_η`. -/
theorem colocBernoulliD_isTheta_atTop_kappa {dEta : ℝ} (hdEta : 0 < dEta) :
    colocBernoulliD dEta =Θ[atTop]
      fun kappa ↦ (kappa / dEta) ^ (1 / dEta - 1) * Real.exp (-kappa / dEta) := by
  have hG : (Real.Gamma (1 / dEta))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.Gamma_pos_of_pos (div_pos one_pos hdEta)).ne'
  have hfun : (fun kappa ↦ (Real.Gamma (1 / dEta))⁻¹ *
      (kappa / dEta) ^ (1 / dEta - 1) * Real.exp (-kappa / dEta)) =
      fun kappa ↦ (Real.Gamma (1 / dEta))⁻¹ *
        ((kappa / dEta) ^ (1 / dEta - 1) * Real.exp (-kappa / dEta)) := funext fun _ ↦ by ring
  exact (colocBernoulliD_isEquivalent_atTop_kappa hdEta).isTheta.trans
    (hfun ▸ (isTheta_const_mul_left hG).2 (isTheta_refl _ _))

/-- In Sublimit D, `colocBernoulliD dEta κ → 0` as `κ → ∞`. -/
theorem tendsto_colocBernoulliD_atTop_kappa {dEta : ℝ} (hdEta : 0 < dEta) :
    Tendsto (fun kappa ↦ colocBernoulliD dEta kappa) atTop (𝓝 0) := by
  have h := (tendsto_rpow_div_mul_exp_atTop_zero hdEta (s := 1 / dEta - 1)).const_mul
    (Real.Gamma (1 / dEta))⁻¹
  rw [mul_zero] at h
  exact (colocBernoulliD_isEquivalent_atTop_kappa hdEta).tendsto_nhds_iff.2
    (h.congr' (Eventually.of_forall fun _ ↦ by ring))

/-! ### Sublimit D monotonicity, critical `κ_cr → 2`, and Sublimit C vs D comparison -/

/-- For fixed `0 < D_η`, `κ ↦ colocBernoulliD dEta κ` is strictly decreasing on `(1, ∞)`. -/
theorem colocBernoulliD_strictAntiOn_kappa {dEta : ℝ} (hdEta : 0 < dEta) :
    StrictAntiOn (fun kappa ↦ colocBernoulliD dEta kappa) (Ioi 1) := by
  refine coloc_strictAntiOn_of_mass (tail := tailMassBehind dEta)
    (fun hk ↦ (colocBernoulliD_eq_mass_ratio hdEta hk).symm)
    (fun hk ↦ tailMassAheadD_pos hdEta (zero_lt_one.trans hk))
    (fun hk ↦ tailMassBehind_pos hdEta hk) (fun hk₁ hlt ↦ ?_) (fun hk₁ hlt ↦ ?_)
  · rw [tailMassBehind_eq hdEta hk₁, tailMassBehind_eq hdEta (hk₁.trans hlt)]
    exact div_lt_div_of_pos_left hdEta (sub_pos.2 hk₁) (by linarith)
  · rw [tailMassAheadD_apply, tailMassAheadD_apply]
    refine setIntegral_mono_on (integrableOn_tailMassAheadD hdEta (zero_lt_one.trans hk₁))
      (integrableOn_tailMassAheadD hdEta (zero_lt_one.trans (hk₁.trans hlt)))
      measurableSet_Ioi fun z hz ↦ ?_
    have hge : 0 ≤ 1 - Real.exp (-z) := by
      linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 (mem_Ioi.1 hz).le)]
    rw [Real.exp_le_exp]
    exact div_le_div_of_nonneg_right (by nlinarith) hdEta.le

/-- Right-hand limit `colocBernoulliD dEta κ → 1` as `κ → 1⁺`. -/
theorem tendsto_colocBernoulliD_nhdsGT_one {dEta : ℝ} (hdEta : 0 < dEta) :
    Tendsto (fun kappa ↦ colocBernoulliD dEta kappa) (𝓝[>] 1) (𝓝 1) := by
  have h1 : ContinuousAt (fun k : ℝ ↦ (Real.exp k * dEta / k) ^ (1 / dEta)) 1 :=
    ((Real.continuous_exp.continuousAt.mul continuousAt_const).div continuousAt_id
      one_ne_zero).rpow continuousAt_const
      (Or.inl (div_pos (mul_pos (Real.exp_pos 1) hdEta) one_pos).ne')
  have h2 : ContinuousAt (fun k : ℝ ↦ TauCeti.lowerIncompleteGamma (1 / dEta) (k / dEta)) 1 :=
    (TauCeti.continuous_lowerIncompleteGamma (1 / dEta)).continuousAt.comp
      (continuousAt_id.div_const _)
  have hg : ContinuousAt (colocBernoulliD dEta) 1 := by
    rw [colocBernoulliD_def]
    exact ContinuousAt.inv₀ (continuousAt_const.add
      ((((continuousAt_id.sub continuousAt_const).div_const _).mul h1).mul h2)) (by norm_num)
  have hg1 : colocBernoulliD dEta 1 = 1 := by simp [colocBernoulliD_apply]
  exact (hg.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 hg1)

/-- Continuity of `κ ↦ colocBernoulliD dEta κ` on `(1, ∞)`. -/
theorem continuousOn_colocBernoulliD_Ioi_one {dEta : ℝ} (hdEta : 0 < dEta) :
    ContinuousOn (fun kappa ↦ colocBernoulliD dEta kappa) (Ioi 1) := by
  intro kappa hk
  have hden : 1 + (kappa - 1) / dEta * (Real.exp kappa * dEta / kappa) ^ (1 / dEta) *
      TauCeti.lowerIncompleteGamma (1 / dEta) (kappa / dEta) ≠ 0 := by
    have hpos := colocBernoulliD_pos hdEta hk
    rw [colocBernoulliD_apply] at hpos
    exact (inv_pos.1 hpos).ne'
  have h1 : ContinuousAt (fun k : ℝ ↦ (Real.exp k * dEta / k) ^ (1 / dEta)) kappa :=
    ((Real.continuous_exp.continuousAt.mul continuousAt_const).div continuousAt_id
      (zero_lt_one.trans hk).ne').rpow continuousAt_const
      (Or.inl (div_pos (mul_pos (Real.exp_pos kappa) hdEta) (zero_lt_one.trans hk)).ne')
  have h2 : ContinuousAt (fun k : ℝ ↦ TauCeti.lowerIncompleteGamma (1 / dEta) (k / dEta)) kappa :=
    (TauCeti.continuous_lowerIncompleteGamma (1 / dEta)).continuousAt.comp
      (continuousAt_id.div_const _)
  rw [colocBernoulliD_def]
  exact (ContinuousAt.inv₀ (continuousAt_const.add
    ((((continuousAt_id.sub continuousAt_const).div_const _).mul h1).mul h2)) hden)
    |>.continuousWithinAt

/-- Existence and uniqueness of the critical sensitivity `κ_cr > 1` solving
`colocBernoulliD dEta κ = 1 / 2`. -/
theorem existsUnique_colocBernoulliD_eq_half {dEta : ℝ} (hdEta : 0 < dEta) :
    ∃! kappa : ℝ, kappa ∈ Ioi 1 ∧ colocBernoulliD dEta kappa = 1 / 2 :=
  existsUnique_eq_half_of_strictAntiOn (continuousOn_colocBernoulliD_Ioi_one hdEta)
    (colocBernoulliD_strictAntiOn_kappa hdEta)
    (tendsto_colocBernoulliD_nhdsGT_one hdEta)
    (tendsto_colocBernoulliD_atTop_kappa hdEta)

/-- In Sublimit D, any branch `κ_cr(D_η) > 1` solving `colocBernoulliD D_η κ_cr = 1 / 2`
satisfies `κ_cr(D_η) → 2` as `D_η → ∞`. -/
theorem tendsto_criticalKappaD_atTop_dEta {kappaCrit : ℝ → ℝ}
    (hspec : ∀ᶠ dEta in atTop, 1 < kappaCrit dEta ∧
      colocBernoulliD dEta (kappaCrit dEta) = 1 / 2) :
    Tendsto kappaCrit atTop (𝓝 2) :=
  tendsto_criticalKappa_of_bounds
    (fun hd0 ↦ colocBernoulliD_strictAntiOn_kappa hd0)
    (fun hk ↦ tendsto_colocBernoulliD_atTop_dEta hk) hspec

/-- Large-`κ` decay comparison: Sublimit C mixing decays strictly faster than Sublimit D
mixing (`μ_C = o(μ_D)` as `κ → ∞`). -/
theorem colocBernoulliC_isLittleO_colocBernoulliD_atTop_kappa {chiRho dEta : ℝ}
    (hchi : 0 < chiRho) (hdEta : 0 < dEta) :
    (fun kappa ↦ colocBernoulliC chiRho dEta kappa) =o[atTop]
      (fun kappa ↦ colocBernoulliD dEta kappa) := by
  let c : ℝ := chiRho / dEta
  have hc : 0 < c := div_pos hchi hdEta
  have hC_ub : ∀ᶠ kappa in atTop,
      Real.log (colocBernoulliC chiRho dEta kappa) ≤ -(c / 2) * kappa * Real.log kappa := by
    have hhalf := tendsto_log_colocBernoulliC_atTop_kappa hchi hdEta
      (Iio_mem_nhds (by norm_num : (-1 : ℝ) < -1 / 2))
    filter_upwards [hhalf, eventually_gt_atTop (1 : ℝ)] with kappa hlt hk1
    have hden : 0 < c * kappa * Real.log kappa :=
      mul_pos (mul_pos hc (by linarith)) (Real.log_pos hk1)
    linarith [(div_le_iff₀ hden).1 hlt.le]
  have hD_lb : ∀ᶠ kappa in atTop, -(2 / dEta) * kappa ≤ Real.log (colocBernoulliD dEta kappa) := by
    have hG : 0 < (Real.Gamma (1 / dEta))⁻¹ :=
      inv_pos.2 (Real.Gamma_pos_of_pos (div_pos one_pos hdEta))
    have hD_ratio := (isEquivalent_iff_tendsto_one ((eventually_gt_atTop (0 : ℝ)).mono fun _ hk ↦
      mul_ne_zero (mul_ne_zero hG.ne' (Real.rpow_pos_of_pos (div_pos hk hdEta) _).ne')
        (Real.exp_pos _).ne')).1 (colocBernoulliD_isEquivalent_atTop_kappa hdEta)
    have hsmall : ∀ᶠ kappa in atTop,
        Real.log ((1 / 2 : ℝ) * (Real.Gamma (1 / dEta))⁻¹) +
          (1 / dEta - 1) * Real.log (kappa / dEta) ≥ -kappa / dEta := by
      have h1 : Tendsto (fun kappa : ℝ ↦
          (Real.log ((1 / 2 : ℝ) * (Real.Gamma (1 / dEta))⁻¹) +
            (1 / dEta - 1) * Real.log (kappa / dEta)) / kappa) atTop (𝓝 0) := by
        have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
          (tendsto_id.atTop_div_const hdEta)
        have h2 : Tendsto (fun kappa : ℝ ↦
            Real.log ((1 / 2 : ℝ) * (Real.Gamma (1 / dEta))⁻¹) / kappa +
              (1 / dEta - 1) / dEta * (Real.log (kappa / dEta) / (kappa / dEta)))
            atTop (𝓝 0) := by
          simpa using ((tendsto_const_nhds (x :=
            Real.log ((1 / 2 : ℝ) * (Real.Gamma (1 / dEta))⁻¹))).div_atTop tendsto_id).add
            (hlog.const_mul _)
        refine h2.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun kappa hk ↦ ?_)
        field_simp [hk.ne', hdEta.ne']
      have hgt := h1 (Ioi_mem_nhds (div_neg_of_neg_of_pos (by norm_num) hdEta : -1 / dEta < 0))
      filter_upwards [hgt, eventually_gt_atTop (0 : ℝ)] with kappa hk1 hk0
      linarith [(lt_div_iff₀ hk0).1 hk1, show (-1 / dEta) * kappa = -kappa / dEta by ring]
    filter_upwards [hD_ratio (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)), hsmall,
      eventually_gt_atTop (1 : ℝ)] with kappa hD1 hs hk1
    have hkd : 0 < kappa / dEta := div_pos (zero_lt_one.trans hk1) hdEta
    have hg0 : 0 < (Real.Gamma (1 / dEta))⁻¹ * (kappa / dEta) ^ (1 / dEta - 1) *
        Real.exp (-kappa / dEta) :=
      mul_pos (mul_pos hG (Real.rpow_pos_of_pos hkd _)) (Real.exp_pos _)
    have hD_ge : (1 / 2 : ℝ) * (Real.Gamma (1 / dEta))⁻¹ * (kappa / dEta) ^ (1 / dEta - 1) *
        Real.exp (-kappa / dEta) ≤ colocBernoulliD dEta kappa := by
      linarith [(lt_div_iff₀ hg0).1 hD1]
    have hlogD := Real.log_le_log (mul_pos (mul_pos (mul_pos (by norm_num) hG)
      (Real.rpow_pos_of_pos hkd _)) (Real.exp_pos _)) hD_ge
    rw [Real.log_mul (mul_pos (mul_pos (by norm_num) hG)
        (Real.rpow_pos_of_pos hkd _)).ne' (Real.exp_pos _).ne',
      Real.log_mul (mul_pos (by norm_num) hG).ne' (Real.rpow_pos_of_pos hkd _).ne',
      Real.log_rpow hkd, Real.log_exp, neg_div] at hlogD
    rw [neg_div] at hs
    linarith [show -(2 / dEta) * kappa = -(kappa / dEta) - kappa / dEta by ring]
  have hlog_bot : Tendsto (fun kappa ↦ Real.log (colocBernoulliC chiRho dEta kappa /
      colocBernoulliD dEta kappa)) atTop atBot := by
    have hfac : Tendsto (fun kappa : ℝ ↦ 2 / dEta - (c / 2) * Real.log kappa) atTop atBot :=
      ((tendsto_const_nhds (x := 2 / dEta)).add_atBot
        (tendsto_neg_atBot_iff.2 (Real.tendsto_log_atTop.const_mul_atTop (half_pos hc)))).congr'
        (Eventually.of_forall fun _ ↦ by ring)
    refine tendsto_atBot_mono' _ ?_ (tendsto_id.atTop_mul_atBot₀ hfac)
    filter_upwards [hC_ub, hD_lb, eventually_gt_atTop (1 : ℝ)] with kappa hC hD hk1
    rw [Real.log_div (colocBernoulliC_pos hchi hdEta hk1).ne' (colocBernoulliD_pos hdEta hk1).ne']
    dsimp only [id_eq]
    linarith [show -(c / 2) * kappa * Real.log kappa - -(2 / dEta) * kappa =
      kappa * (2 / dEta - c / 2 * Real.log kappa) by ring]
  have hratio_zero :
      Tendsto (fun kappa ↦ colocBernoulliC chiRho dEta kappa / colocBernoulliD dEta kappa)
        atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp hlog_bot).congr'
      ((eventually_gt_atTop (1 : ℝ)).mono fun kappa hk1 ↦
        Real.exp_log (div_pos (colocBernoulliC_pos hchi hdEta hk1)
          (colocBernoulliD_pos hdEta hk1)))
  exact Asymptotics.isLittleO_of_tendsto'
    ((eventually_gt_atTop (1 : ℝ)).mono fun _ hk1 h0 ↦
      absurd h0 (colocBernoulliD_pos hdEta hk1).ne') hratio_zero

/-- Eventually as `κ → ∞`, Sublimit C mixing is strictly smaller than Sublimit D mixing. -/
theorem eventually_colocBernoulliC_lt_colocBernoulliD_atTop_kappa {chiRho dEta : ℝ}
    (hchi : 0 < chiRho) (hdEta : 0 < dEta) :
    ∀ᶠ kappa in atTop, colocBernoulliC chiRho dEta kappa < colocBernoulliD dEta kappa := by
  have ho := (colocBernoulliC_isLittleO_colocBernoulliD_atTop_kappa hchi hdEta).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [ho, eventually_gt_atTop (1 : ℝ)] with kappa hle hk1
  rw [Real.norm_of_nonneg (colocBernoulliC_pos hchi hdEta hk1).le,
    Real.norm_of_nonneg (colocBernoulliD_pos hdEta hk1).le] at hle
  linarith [colocBernoulliD_pos hdEta hk1]

/-- Exponential-algebraic decay in Sublimit D is strictly faster than `O(κ⁻²)` algebraic decay in
Sublimit A (`μ_D = o(μ_A)` as `κ → ∞`, `apssamp.tex:869`). -/
theorem colocBernoulliD_isLittleO_colocMeanA_atTop_kappa {dEta nu : ℝ} (hdEta : 0 < dEta)
    (hnu : 0 < nu) :
    (fun kappa ↦ colocBernoulliD dEta kappa) =o[atTop] (fun kappa ↦ colocMeanA nu kappa) := by
  have h1 : (fun kappa ↦ colocBernoulliD dEta kappa) =O[atTop]
      (fun kappa ↦ (kappa / dEta) ^ (1 / dEta - 1) * Real.exp (-kappa / dEta)) :=
    ((colocBernoulliD_isEquivalent_atTop_kappa hdEta).isBigO).trans
      (Asymptotics.IsBigO.of_bound (|(Real.Gamma (1 / dEta))⁻¹|) (Eventually.of_forall fun k ↦ by
        simp only [Real.norm_eq_abs, mul_assoc, abs_mul]; rfl))
  have h2 : (fun kappa ↦ (kappa / dEta) ^ (1 / dEta - 1) * Real.exp (-kappa / dEta)) =o[atTop]
      (fun kappa : ℝ ↦ kappa ^ (-2 : ℝ)) := by
    refine Asymptotics.isLittleO_of_tendsto' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hk h0 ↦
      absurd h0 (Real.rpow_pos_of_pos hk _).ne') ?_
    have hlim := (tendsto_rpow_div_mul_exp_atTop_zero (dEta := dEta)
      (s := 1 / dEta + 1) hdEta).const_mul (dEta ^ 2)
    rw [mul_zero] at hlim
    refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun kappa hk ↦ ?_)
    have hkd : 0 < kappa / dEta := div_pos hk hdEta
    have hpow2 : kappa ^ (-2 : ℝ) = (kappa ^ (2 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hk.le, ← Real.rpow_natCast]; norm_num
    have hpow_add : (kappa / dEta) ^ (1 / dEta + 1) =
        (kappa / dEta) ^ (1 / dEta - 1) * (kappa / dEta) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, show ((2 : ℕ) : ℝ) = 2 by norm_num, ← Real.rpow_add hkd]
      congr 1; ring
    dsimp only
    rw [hpow2, div_inv_eq_mul, hpow_add, div_pow]
    field_simp [hdEta.ne']
  have h3 : (fun kappa : ℝ ↦ kappa ^ (-2 : ℝ)) =O[atTop] (fun kappa ↦ colocMeanA nu kappa) := by
    refine Asymptotics.IsBigO.of_bound 15 ?_
    filter_upwards [eventually_ge_atTop (max 1 nu)] with kappa hk
    have hk1 : 1 ≤ kappa := le_trans (le_max_left _ _) hk
    have hnu_k : nu ≤ kappa := le_trans (le_max_right _ _) hk
    have hk0 : 0 < kappa := by linarith
    have hnum : 4 ≤ 2 * (1 + nu) * (2 + 3 * nu) := by nlinarith
    have hden : (2 * kappa + 3 * nu) * (2 * kappa + 4 * nu) ≤ 30 * kappa ^ 2 := by nlinarith
    have hcm : 4 / (30 * kappa ^ 2) ≤ colocMeanA nu kappa := by
      rw [colocMeanA_apply]
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
    have hcm_nn : 0 ≤ colocMeanA nu kappa := by rw [colocMeanA_apply]; positivity
    have hpow2 : kappa ^ (-2 : ℝ) = (kappa ^ 2)⁻¹ := by
      rw [Real.rpow_neg hk0.le, ← Real.rpow_natCast]; norm_num
    have h14 : 1 / (15 * kappa ^ 2) ≤ 4 / (30 * kappa ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [sq_nonneg kappa]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hk0.le _), Real.norm_of_nonneg hcm_nn, hpow2]
    calc (kappa ^ 2)⁻¹ = 15 * (1 / (15 * kappa ^ 2)) := by field_simp [hk0.ne']
      _ ≤ 15 * (4 / (30 * kappa ^ 2)) := mul_le_mul_of_nonneg_left h14 (by norm_num)
      _ ≤ 15 * colocMeanA nu kappa := mul_le_mul_of_nonneg_left hcm (by norm_num)
  exact (h1.trans_isLittleO h2).trans_isBigO h3

/-- Exponential-algebraic decay in Sublimit D is strictly faster than `O(κ⁻¹)` algebraic decay in
Sublimit B (`μ_D = o(μ_B)` as `κ → ∞`, `apssamp.tex:869`). -/
theorem colocBernoulliD_isLittleO_colocMeanB_atTop_kappa {dEta nu : ℝ} (hdEta : 0 < dEta)
    (hnu : 0 < nu) :
    (fun kappa ↦ colocBernoulliD dEta kappa) =o[atTop] (fun kappa ↦ colocMeanB nu kappa) := by
  have hAB : (fun kappa ↦ colocMeanA nu kappa) =O[atTop] (fun kappa ↦ colocMeanB nu kappa) := by
    have cA : 0 < 2 * (1 + nu) * (2 + 3 * nu) := by positivity
    refine Asymptotics.IsBigO.of_bound ((2 * (1 + nu) * (2 + 3 * nu)) / 2) ?_
    filter_upwards [eventually_ge_atTop (max 2 nu)] with kappa hk
    have hk2 : 2 ≤ kappa := le_trans (le_max_left _ _) hk
    have hnu_k : nu ≤ kappa := le_trans (le_max_right _ _) hk
    have hk0 : 0 < kappa := by linarith
    have hA_le : colocMeanA nu kappa ≤ 2 * (1 + nu) * (2 + 3 * nu) / (4 * kappa ^ 2) := by
      rw [colocMeanA_apply]
      exact div_le_div_of_nonneg_left cA.le (by positivity) (by nlinarith)
    have hB_ge : 1 / (3 * kappa) ≤ colocMeanB nu kappa := by
      rw [colocMeanB_apply]
      exact div_le_div₀ (by linarith) (by linarith) (by positivity) (by nlinarith)
    have hA_nn : 0 ≤ colocMeanA nu kappa := by rw [colocMeanA_apply]; positivity
    have hB_nn : 0 ≤ colocMeanB nu kappa := by rw [colocMeanB_apply]; positivity
    rw [Real.norm_of_nonneg hA_nn, Real.norm_of_nonneg hB_nn]
    calc colocMeanA nu kappa
        ≤ (2 * (1 + nu) * (2 + 3 * nu) / 2) * (1 / (3 * kappa)) := by
          refine hA_le.trans ?_
          rw [div_mul_div_comm, mul_one]
          exact div_le_div_of_nonneg_left cA.le (by positivity) (by nlinarith)
      _ ≤ (2 * (1 + nu) * (2 + 3 * nu) / 2) * colocMeanB nu kappa :=
          mul_le_mul_of_nonneg_left hB_ge (by positivity)
  exact (colocBernoulliD_isLittleO_colocMeanA_atTop_kappa hdEta hnu).trans_isBigO hAB

/-- Super-exponential decay in Sublimit C is strictly faster than `O(κ⁻²)` decay in Sublimit A
(`μ_C = o(μ_A)` as `κ → ∞`). -/
theorem colocBernoulliC_isLittleO_colocMeanA_atTop_kappa {chiRho dEta nu : ℝ}
    (hchi : 0 < chiRho) (hdEta : 0 < dEta) (hnu : 0 < nu) :
    (fun kappa ↦ colocBernoulliC chiRho dEta kappa) =o[atTop] (fun kappa ↦ colocMeanA nu kappa) :=
  (colocBernoulliC_isLittleO_colocBernoulliD_atTop_kappa hchi hdEta).trans
    (colocBernoulliD_isLittleO_colocMeanA_atTop_kappa hdEta hnu)

/-- Super-exponential decay in Sublimit C is strictly faster than `O(κ⁻¹)` decay in Sublimit B
(`μ_C = o(μ_B)` as `κ → ∞`). -/
theorem colocBernoulliC_isLittleO_colocMeanB_atTop_kappa {chiRho dEta nu : ℝ}
    (hchi : 0 < chiRho) (hdEta : 0 < dEta) (hnu : 0 < nu) :
    (fun kappa ↦ colocBernoulliC chiRho dEta kappa) =o[atTop] (fun kappa ↦ colocMeanB nu kappa) :=
  (colocBernoulliC_isLittleO_colocBernoulliD_atTop_kappa hchi hdEta).trans
    (colocBernoulliD_isLittleO_colocMeanB_atTop_kappa hdEta hnu)

end Papers.arxiv_2606_17891
