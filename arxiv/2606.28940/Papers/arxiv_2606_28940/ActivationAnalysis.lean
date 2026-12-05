module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaushlendra Pandey, Nithin V Sabu, Abhishek
   K. Gupta, "Modeling and Analysis of Sensing Assisted UAV Networks for Urban Vehicular
   Communications", arXiv:2606.28940 (v1), https://arxiv.org/abs/2606.28940. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_28940/README.md.
-/

public import Papers.arxiv_2606_28940.SectorCountPGF

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Full-Scan Vehicle Count PGF, UAV Activation Probability, and Asymptotic Road-Hitting Limits

This module formalizes Corollaries 3.5–3.6 and Remark 4
of `arXiv:2606.28940v1`:

1. **Corollary 3.5 (Full-scan circular disk PGF, lines 960–968)**:
   `omniPGFExponent`, `omniVehiclePGF`, exact LoS-thinned Cox intensity evaluation on
   `closedDisk2D (0, 0) rs` (`mplpLosIntensity_closedDisk2D`), the genuine stochastic Cox PGF
   theorem `pgf_omniVehicleCount_eq`, and canonical inhabitation
   `exists_omniVehicleCount_realization`.
2. **Corollary 3.6 (UAV idle & activation probabilities, lines 979–984 & Definition 7)**:
   `uavIdleProb` and `uavActivationProb`, together with stochastic event identities
   `measureReal_omniVehicleCount_eq_zero` and `measureReal_omniVehicleCount_pos`.
3. **Remark 4 (`\label{asym}`, lines 1015–1023)**:
   high-traffic asymptotic saturation limits $\lim_{\lambda \to \infty} \mathrm{p_{idle}} =
   \exp(-4\lambda_\ell r_{\mathrm{s}})$ (`tendsto_uavIdleProb_atTop`) and
   $\lim_{\lambda \to \infty} \mathrm{p_a} = 1 - \exp(-4\lambda_\ell r_{\mathrm{s}})$
   (`tendsto_uavActivationProb_atTop`), bridged to the exact MPLP disk road-hitting probability
   `mplp_hitting_closedDisk2D_prob`.

## Main declarations

- `Papers.arxiv_2606_28940.omniPGFExponent`, `Papers.arxiv_2606_28940.omniVehiclePGF`,
  `Papers.arxiv_2606_28940.mplpLosIntensity_closedDisk2D`,
  `Papers.arxiv_2606_28940.pgf_omniVehicleCount_eq`,
  `Papers.arxiv_2606_28940.exists_omniVehicleCount_realization`:
  Corollary 3.5 full-scan Cox PGF and inhabitation.
- `Papers.arxiv_2606_28940.uavIdleProb`, `Papers.arxiv_2606_28940.uavActivationProb`,
  `Papers.arxiv_2606_28940.measureReal_omniVehicleCount_eq_zero`,
  `Papers.arxiv_2606_28940.measureReal_omniVehicleCount_pos`:
  Corollary 3.6 idle and activation probabilities.
- `Papers.arxiv_2606_28940.tendsto_uavIdleProb_atTop`,
  `Papers.arxiv_2606_28940.tendsto_uavActivationProb_atTop`,
  `Papers.arxiv_2606_28940.mplp_hitting_closedDisk2D_prob`:
  Remark 4 saturation asymptotics and MPLP road-hitting equivalence.

## Source correspondence

- `uav_isac_f.tex` (`arXiv:2606.28940v1`):
  Section II Definition 7 (lines 530–543) and Section III, lines 960–984 (Corollaries 3.5–3.6)
  and lines 1015–1023 (Remark 4).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_28940

/-! ### Corollary 3.5: Full-scan disk PGF exponent and stochastic Cox theorem -/

/-- PGF exponent $g_{2\pi}(s, r_{\mathrm{s}})$ of the detectable vehicle count inside the
full-scan sensing disk $\mathbf{b}_2(\mathrm{o}, r_{\mathrm{s}})$:
$$g_{2\pi}(s, r_{\mathrm{s}}) = 4\lambda_\ell \left(\int_0^{r_{\mathrm{s}}}
  e^{\Lambda(\rho)(s - 1)}\,\mathrm{d}\rho - r_{\mathrm{s}}\right).$$ -/
def omniPGFExponent (a b H rs lamL lamV s : ℝ) : ℝ :=
  4 * lamL * ((∫ ρ in (0 : ℝ)..rs, Real.exp (omniChordIntensity a b H rs lamV ρ * (s - 1))) - rs)

/-- Defining equation for `omniPGFExponent`. -/
theorem omniPGFExponent_def (a b H rs lamL lamV s : ℝ) :
    omniPGFExponent a b H rs lamL lamV s =
      4 * lamL *
        ((∫ ρ in (0 : ℝ)..rs, Real.exp (omniChordIntensity a b H rs lamV ρ * (s - 1))) - rs) :=
  (rfl)

/-- At $s = 1$, the full-scan PGF exponent vanishes. -/
@[simp, grind =]
theorem omniPGFExponent_one (a b H rs lamL lamV : ℝ) :
    omniPGFExponent a b H rs lamL lamV 1 = 0 := by
  simp [omniPGFExponent_def]

/-- Interval integrability of $\rho \mapsto \exp(\Lambda(\rho)(s - 1))$ on
$[0, r_{\mathrm{s}}]$. -/
theorem intervalIntegrable_exp_omniChordIntensity {a : ℝ} (ha : 0 ≤ a) (b H : ℝ)
    {rs lamV : ℝ} (hrs : 0 ≤ rs) (hlamV : 0 ≤ lamV) (s : ℝ) :
    IntervalIntegrable
      (fun ρ ↦ Real.exp (omniChordIntensity a b H rs lamV ρ * (s - 1))) volume 0 rs := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hrs]
  have hm : Measurable fun ρ ↦ Real.exp (omniChordIntensity a b H rs lamV ρ * (s - 1)) :=
    Real.continuous_exp.measurable.comp
      ((measurable_omniChordIntensity a b H rs lamV).mul measurable_const)
  refine Integrable.mono' (g := fun _ ↦ Real.exp (2 * lamV * rs * |s - 1|))
    (integrableOn_const (by simp)) hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Icc fun ρ _ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have hnn := omniChordIntensity_nonneg ha b H rs hlamV ρ
  have hle := omniChordIntensity_le ha b H hrs hlamV ρ
  calc omniChordIntensity a b H rs lamV ρ * (s - 1)
      ≤ omniChordIntensity a b H rs lamV ρ * |s - 1| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hnn
    _ ≤ (2 * lamV * rs) * |s - 1| :=
        mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    _ = 2 * lamV * rs * |s - 1| := by ring

/-- Integral-minus-one form of `omniPGFExponent` matching the Cox Laplace functional expansion. -/
theorem omniPGFExponent_eq_integral_sub_one {a : ℝ} (ha : 0 ≤ a) (b H : ℝ)
    {rs : ℝ} (hrs : 0 ≤ rs) (lamL : ℝ) {lamV : ℝ} (hlamV : 0 ≤ lamV) (s : ℝ) :
    omniPGFExponent a b H rs lamL lamV s =
      4 * lamL *
        (∫ ρ in (0 : ℝ)..rs, (Real.exp (omniChordIntensity a b H rs lamV ρ * (s - 1)) - 1)) := by
  rw [omniPGFExponent_def,
    intervalIntegral.integral_sub (intervalIntegrable_exp_omniChordIntensity ha b H hrs hlamV s)
      intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-- Full-scan vehicle count probability generating function
$\mathcal{P}_{N(r_{\mathrm{s}})}(s) = \exp(g_{2\pi}(s, r_{\mathrm{s}}))$. -/
def omniVehiclePGF (a b H rs lamL lamV s : ℝ) : ℝ :=
  Real.exp (omniPGFExponent a b H rs lamL lamV s)

/-- Defining equation for `omniVehiclePGF`. -/
theorem omniVehiclePGF_def (a b H rs lamL lamV s : ℝ) :
    omniVehiclePGF a b H rs lamL lamV s = Real.exp (omniPGFExponent a b H rs lamL lamV s) := (rfl)

/-- At $s = 1$, `omniVehiclePGF` equals $1$. -/
@[simp, grind =]
theorem omniVehiclePGF_one (a b H rs lamL lamV : ℝ) :
    omniVehiclePGF a b H rs lamL lamV 1 = 1 := by
  simp [omniVehiclePGF_def]

/-- `omniVehiclePGF` is strictly positive everywhere. -/
theorem omniVehiclePGF_pos (a b H rs lamL lamV s : ℝ) :
    0 < omniVehiclePGF a b H rs lamL lamV s :=
  Real.exp_pos _

private lemma lintegral_ofReal_interval_eq_disk {f : ℝ → ℝ} {a0 b0 : ℝ} (hab : a0 ≤ b0)
    (hint : IntegrableOn f (Icc a0 b0) volume)
    (hf_nn : ∀ x, a0 ≤ x → x ≤ b0 → 0 ≤ f x) :
    ∫⁻ x, (if a0 ≤ x ∧ x ≤ b0 then ENNReal.ofReal (f x) else 0) =
      ENNReal.ofReal (∫ x in a0..b0, f x) := by
  have h_eq_ind : (fun x ↦ if a0 ≤ x ∧ x ≤ b0 then ENNReal.ofReal (f x) else 0) =
      (Icc a0 b0).indicator (fun x ↦ ENNReal.ofReal (f x)) := by
    ext x
    simp [indicator, mem_Icc]
  have h_set_nn : 0 ≤ᵐ[volume.restrict (Icc a0 b0)] f :=
    ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ hf_nn x hx.1 hx.2
  rw [h_eq_ind, lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hint h_set_nn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

/-- Exact evaluation of `mplpLosIntensity` on the full-scan circular disk
`closedDisk2D (0, 0) rs`: both horizontal and vertical road integrals carry the symmetric chord
intensity `omniChordIntensity`. -/
theorem mplpLosIntensity_closedDisk2D {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) (lamV : ℝ≥0)
    {rs : ℝ} (hrs : 0 ≤ rs) (ξh ξv : Measure ℝ) :
    mplpLosIntensity a b H lamV ξh ξv (closedDisk2D (0, 0) rs) =
      (∫⁻ ρ in Icc (-rs) rs, ENNReal.ofReal (omniChordIntensity a b H rs (lamV : ℝ) ρ) ∂ξh) +
        (∫⁻ ρ in Icc (-rs) rs, ENNReal.ofReal (omniChordIntensity a b H rs (lamV : ℝ) ρ) ∂ξv) := by
  let K : Set (ℝ × ℝ) := closedDisk2D (0, 0) rs
  have hK : MeasurableSet K := measurableSet_closedDisk2D (0, 0) rs
  let p : ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (losProb a b (√(z.1 ^ 2 + z.2 ^ 2)) H)
  have hp : Measurable p := ENNReal.measurable_ofReal.comp (measurable_losProb_euclid a b H)
  have hp_ind : Measurable (K.indicator p) := hp.indicator hK
  rw [mplpLosIntensity_def, withDensity_apply _ hK, mplpVehicleIntensity_def,
    Measure.restrict_add, lintegral_add_measure, ← lintegral_indicator hK,
    ← lintegral_indicator hK, lintegral_mplpHorizIntensity lamV ξh hp_ind,
    lintegral_mplpVertIntensity lamV ξv hp_ind]
  have hHoriz :
      (∫⁻ ρ, ∫⁻ x, (lamV : ℝ≥0∞) * K.indicator p (x, ρ) ∂volume ∂ξh) =
        ∫⁻ ρ in Icc (-rs) rs, ENNReal.ofReal (omniChordIntensity a b H rs (lamV : ℝ) ρ) ∂ξh := by
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun ρ ↦ ?_
    by_cases hρ : |ρ| ≤ rs
    · have hρ_mem : ρ ∈ Icc (-rs) rs := abs_le.mp hρ
      have hlen : -√(rs ^ 2 - ρ ^ 2) ≤ √(rs ^ 2 - ρ ^ 2) := by
        linarith [Real.sqrt_nonneg (rs ^ 2 - ρ ^ 2)]
      have hint : IntegrableOn (fun x : ℝ ↦ (lamV : ℝ) * losProb a b (√(x ^ 2 + ρ ^ 2)) H)
          (Icc (-√(rs ^ 2 - ρ ^ 2)) (√(rs ^ 2 - ρ ^ 2))) volume := by
        rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hlen]
        exact intervalIntegrable_lamV_mul_losProb ha b H (lamV : ℝ) ρ _ _
      have h_eq : (fun x ↦ (lamV : ℝ≥0∞) * K.indicator p (x, ρ)) =
          fun x ↦ if -√(rs ^ 2 - ρ ^ 2) ≤ x ∧ x ≤ √(rs ^ 2 - ρ ^ 2)
            then ENNReal.ofReal ((lamV : ℝ) * losProb a b (√(x ^ 2 + ρ ^ 2)) H) else 0 := by
        ext x
        have hmem := mem_closedDisk2D_horiz_iff hrs (ρ := ρ) (x := x)
        rw [diskChordInterval_def, mem_Icc] at hmem
        by_cases hx : -√(rs ^ 2 - ρ ^ 2) ≤ x ∧ x ≤ √(rs ^ 2 - ρ ^ 2)
        · have hxK : (x, ρ) ∈ K := hmem.mpr ⟨hρ, hx⟩
          simp only [hx, and_self, ↓reduceIte, indicator_of_mem hxK]
          simp only [p, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul (NNReal.coe_nonneg lamV)]
        · have hxK : (x, ρ) ∉ K := fun h ↦ hx (hmem.mp h).2
          simp only [hx, ite_false, indicator_of_notMem hxK, mul_zero]
      rw [h_eq, lintegral_ofReal_interval_eq_disk hlen hint
        (fun x _ _ ↦ mul_nonneg lamV.coe_nonneg (losProb_pos ha b _ H).le),
        indicator_of_mem hρ_mem,
        intervalIntegral_diskChord_eq_omniChordIntensity ha b H rs (lamV : ℝ) ρ]
    · have hρ_not : ρ ∉ Icc (-rs) rs := by simpa [mem_Icc, ← abs_le] using hρ
      rw [indicator_of_notMem hρ_not]
      have h0 : ∀ x, (lamV : ℝ≥0∞) * K.indicator p (x, ρ) = 0 := fun x ↦ by
        have hxK : (x, ρ) ∉ K := fun hx ↦ hρ ((mem_closedDisk2D_horiz_iff hrs).mp hx).1
        simp [hxK]
      simp [h0]
  have hVert :
      (∫⁻ ρ, ∫⁻ y, (lamV : ℝ≥0∞) * K.indicator p (ρ, y) ∂volume ∂ξv) =
        ∫⁻ ρ in Icc (-rs) rs, ENNReal.ofReal (omniChordIntensity a b H rs (lamV : ℝ) ρ) ∂ξv := by
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun ρ ↦ ?_
    by_cases hρ : |ρ| ≤ rs
    · have hρ_mem : ρ ∈ Icc (-rs) rs := abs_le.mp hρ
      have hlen : -√(rs ^ 2 - ρ ^ 2) ≤ √(rs ^ 2 - ρ ^ 2) := by
        linarith [Real.sqrt_nonneg (rs ^ 2 - ρ ^ 2)]
      have hint : IntegrableOn (fun y : ℝ ↦ (lamV : ℝ) * losProb a b (√(ρ ^ 2 + y ^ 2)) H)
          (Icc (-√(rs ^ 2 - ρ ^ 2)) (√(rs ^ 2 - ρ ^ 2))) volume := by
        rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hlen]
        have hswap : (fun y : ℝ ↦ (lamV : ℝ) * losProb a b (√(ρ ^ 2 + y ^ 2)) H) =
            fun y ↦ (lamV : ℝ) * losProb a b (√(y ^ 2 + ρ ^ 2)) H := by
          ext y; simp only [add_comm]
        rw [hswap]
        exact intervalIntegrable_lamV_mul_losProb ha b H (lamV : ℝ) ρ _ _
      have h_eq : (fun y ↦ (lamV : ℝ≥0∞) * K.indicator p (ρ, y)) =
          fun y ↦ if -√(rs ^ 2 - ρ ^ 2) ≤ y ∧ y ≤ √(rs ^ 2 - ρ ^ 2)
            then ENNReal.ofReal ((lamV : ℝ) * losProb a b (√(ρ ^ 2 + y ^ 2)) H) else 0 := by
        ext y
        have hmem := mem_closedDisk2D_vert_iff hrs (ρ := ρ) (y := y)
        rw [diskChordInterval_def, mem_Icc] at hmem
        by_cases hy : -√(rs ^ 2 - ρ ^ 2) ≤ y ∧ y ≤ √(rs ^ 2 - ρ ^ 2)
        · have hyK : (ρ, y) ∈ K := hmem.mpr ⟨hρ, hy⟩
          simp only [hy, and_self, ↓reduceIte, indicator_of_mem hyK]
          simp only [p, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul (NNReal.coe_nonneg lamV)]
        · have hyK : (ρ, y) ∉ K := fun h ↦ hy (hmem.mp h).2
          simp only [hy, ite_false, indicator_of_notMem hyK, mul_zero]
      rw [h_eq, lintegral_ofReal_interval_eq_disk hlen hint
        (fun y _ _ ↦ mul_nonneg lamV.coe_nonneg (losProb_pos ha b _ H).le),
        indicator_of_mem hρ_mem]
      congr 1
      rw [← intervalIntegral_diskChord_eq_omniChordIntensity ha b H rs (lamV : ℝ) ρ]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp only [add_comm]
    · have hρ_not : ρ ∉ Icc (-rs) rs := by simpa [mem_Icc, ← abs_le] using hρ
      rw [indicator_of_notMem hρ_not]
      have h0 : ∀ y, (lamV : ℝ≥0∞) * K.indicator p (ρ, y) = 0 := fun y ↦ by
        have hyK : (ρ, y) ∉ K := fun hy ↦ hρ ((mem_closedDisk2D_vert_iff hrs).mp hy).1
        simp [hyK]
      simp [h0]
  rw [hHoriz, hVert]

/-- On any probability space `(Ω, P)` carrying independent horizontal and vertical MPLP Poisson
random measures `Φh, Φv` of rate `lamL` and an LoS-thinned Cox process `Ψth` with directing
intensity `mplpLosIntensity a b H lamV (Φh ω) (Φv ω)`, the total full-scan vehicle count inside
$\mathbf{b}_2(\mathrm{o}, r_{\mathrm{s}})$ has PGF `omniVehiclePGF a b H rs lamL lamV s` for all
$|s| \le 1$. -/
theorem pgf_omniVehicleCount_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Φh Φv : Ω → Measure ℝ} {Ψth : Ω → Measure (ℝ × ℝ)}
    {a b H rs : ℝ} {lamL lamV : ℝ≥0} (ha : 0 ≤ a) (hrs : 0 ≤ rs)
    (hind : IndepFun Φh Φv P)
    (hΦh : TauCeti.Probability.IsPoissonRandomMeasure P Φh ((lamL : ℝ≥0∞) • volume))
    (hΦv : TauCeti.Probability.IsPoissonRandomMeasure P Φv ((lamL : ℝ≥0∞) • volume))
    (hCox : IsCoxProcess P Ψth fun ω ↦ mplpLosIntensity a b H lamV (Φh ω) (Φv ω))
    {s : ℝ} (hs : |s| ≤ 1) :
    TauCeti.Probability.pgf
        (fun ω ↦ ⌊(Ψth ω (closedDisk2D (0, 0) rs)).toNNReal⌋₊) P s =
      omniVehiclePGF a b H rs (lamL : ℝ) (lamV : ℝ) s := by
  let I : Measure ℝ → ℝ≥0∞ := fun ξ ↦
    ∫⁻ ρ in Icc (-rs) rs, ENNReal.ofReal (omniChordIntensity a b H rs (lamV : ℝ) ρ) ∂ξ
  have hI_meas : Measurable I := by
    have h_eq : I = fun ξ : Measure ℝ ↦ ∫⁻ ρ, (Icc (-rs) rs).indicator
        (fun r ↦ ENNReal.ofReal (omniChordIntensity a b H rs (lamV : ℝ) r)) ρ ∂ξ := by
      ext ξ
      exact (lintegral_indicator measurableSet_Icc _).symm
    rw [h_eq]
    exact Measure.measurable_lintegral
      ((ENNReal.measurable_ofReal.comp (measurable_omniChordIntensity a b H rs lamV)).indicator
        measurableSet_Icc)
  have h_nn : ∀ ρ ∈ Icc (-rs) rs, 0 ≤ omniChordIntensity a b H rs (lamV : ℝ) ρ :=
    fun ρ _ ↦ omniChordIntensity_nonneg ha b H rs lamV.coe_nonneg ρ
  have h_bnd : ∀ ρ ∈ Icc (-rs) rs,
      omniChordIntensity a b H rs (lamV : ℝ) ρ ≤ 2 * (lamV : ℝ) * rs :=
    fun ρ _ ↦ omniChordIntensity_le ha b H hrs lamV.coe_nonneg ρ
  have hcomb := pgf_cox_sum_two_eq hCox (measurableSet_closedDisk2D (0, 0) rs) hind
    hΦh.measurable hΦv.measurable hI_meas hI_meas
    (fun ω ↦ mplpLosIntensity_closedDisk2D ha b H lamV hrs (Φh ω) (Φv ω))
    (ae_setLIntegral_ofReal_lt_top hΦh h_bnd) (ae_setLIntegral_ofReal_lt_top hΦv h_bnd) hs
  have hs1 : s ≤ 1 := (abs_le.mp hs).2
  have hL1 := integral_exp_setLIntegral_symm_mul_sub_one hΦh hrs
    (measurable_omniChordIntensity a b H rs lamV) (omniChordIntensity_neg a b H rs lamV)
    h_nn h_bnd hs1
  have hL2 := integral_exp_setLIntegral_symm_mul_sub_one hΦv hrs
    (measurable_omniChordIntensity a b H rs lamV) (omniChordIntensity_neg a b H rs lamV)
    h_nn h_bnd hs1
  rw [hcomb, hL1, hL2, ← Real.exp_add, omniVehiclePGF_def,
    omniPGFExponent_eq_integral_sub_one ha b H hrs (lamL : ℝ) lamV.coe_nonneg s]
  congr 1
  ring

/-- Canonical non-vacuous stochastic inhabitation of `pgf_omniVehicleCount_eq` on a genuine
probability space. -/
theorem exists_omniVehicleCount_realization (lamL lamV : ℝ≥0) {a : ℝ} (ha : 0 ≤ a)
    (b H : ℝ) {rs : ℝ} (hrs : 0 ≤ rs) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Φh Φv : Ω → Measure ℝ) (Ψ Ψth : Ω → Measure (ℝ × ℝ)),
      IsProbabilityMeasure P ∧ IndepFun Φh Φv P ∧
        TauCeti.Probability.IsPoissonRandomMeasure P Φh ((lamL : ℝ≥0∞) • volume) ∧
        TauCeti.Probability.IsPoissonRandomMeasure P Φv ((lamL : ℝ≥0∞) • volume) ∧
        IsCoxProcess P Ψ (fun ω ↦ mplpVehicleIntensity lamV (Φh ω) (Φv ω)) ∧
        IsCoxProcess P Ψth (fun ω ↦ mplpLosIntensity a b H lamV (Φh ω) (Φv ω)) ∧
        (∀ ω A, Ψth ω A ≤ Ψ ω A) ∧
        ∀ s : ℝ, |s| ≤ 1 →
          TauCeti.Probability.pgf
              (fun ω ↦ ⌊(Ψth ω (closedDisk2D (0, 0) rs)).toNNReal⌋₊) P s =
            omniVehiclePGF a b H rs (lamL : ℝ) (lamV : ℝ) s := by
  let p : ℝ × ℝ → ℝ := fun z ↦ losProb a b (√(z.1 ^ 2 + z.2 ^ 2)) H
  have hp_meas : Measurable p := measurable_losProb_euclid a b H
  have hp1 : ∀ z, p z ≤ 1 := fun z ↦ losProb_le_one ha b _ H
  obtain ⟨Ω, _, P, Φh, Φv, Ψ, Ψth, hP, hind, hΦh, hΦv, hCox, hCox_th, hsub⟩ :=
    exists_mplp_cox_vehicleProcess lamL lamV hp_meas hp1
  have hΛ_eq : (fun ω ↦ (mplpVehicleIntensity lamV (Φh ω) (Φv ω)).withDensity
      fun z ↦ ENNReal.ofReal (p z)) = fun ω ↦ mplpLosIntensity a b H lamV (Φh ω) (Φv ω) := by
    funext ω
    rw [mplpLosIntensity_def]
  rw [hΛ_eq] at hCox_th
  refine ⟨Ω, inferInstance, P, Φh, Φv, Ψ, Ψth, hP, hind, hΦh, hΦv, hCox, hCox_th, hsub, ?_⟩
  intro s hs
  exact pgf_omniVehicleCount_eq ha hrs hind hΦh hΦv hCox_th hs

/-! ### Corollary 3.6 & Definition 7: UAV idle and activation probabilities -/

/-- Full-scan UAV idle probability:
$$\mathrm{p_{idle}} = \mathbb{P}[N(r_{\mathrm{s}}) = 0] =
  \exp\!\left(4\lambda_\ell\left(\int_0^{r_{\mathrm{s}}} e^{-\Lambda(\rho)}\,\mathrm{d}\rho
    - r_{\mathrm{s}}\right)\right).$$ -/
def uavIdleProb (a b H lamL lamV rs : ℝ) : ℝ :=
  Real.exp (4 * lamL * ((∫ ρ in (0 : ℝ)..rs, Real.exp (-omniChordIntensity a b H rs lamV ρ)) - rs))

/-- Defining equation for `uavIdleProb`. -/
theorem uavIdleProb_def (a b H lamL lamV rs : ℝ) :
    uavIdleProb a b H lamL lamV rs =
      Real.exp
        (4 * lamL * ((∫ ρ in (0 : ℝ)..rs, Real.exp (-omniChordIntensity a b H rs lamV ρ)) - rs)) :=
  (rfl)

/-- `uavIdleProb` equals `omniVehiclePGF` evaluated at `s = 0`. -/
theorem uavIdleProb_eq_omniVehiclePGF_zero (a b H lamL lamV rs : ℝ) :
    uavIdleProb a b H lamL lamV rs = omniVehiclePGF a b H rs lamL lamV 0 := by
  simp only [uavIdleProb_def, omniVehiclePGF_def, omniPGFExponent_def, zero_sub, mul_neg_one]

/-- Full-scan UAV activation probability $\mathrm{p_a} = 1 - \mathrm{p_{idle}}$. -/
def uavActivationProb (a b H lamL lamV rs : ℝ) : ℝ :=
  uavActivationProbFromVoid (uavIdleProb a b H lamL lamV rs)

/-- Defining equation for `uavActivationProb`. -/
theorem uavActivationProb_def (a b H lamL lamV rs : ℝ) :
    uavActivationProb a b H lamL lamV rs = 1 - uavIdleProb a b H lamL lamV rs := by
  rw [uavActivationProb, uavActivationProbFromVoid_def]

/-- `uavIdleProb` is strictly positive everywhere. -/
theorem uavIdleProb_pos (a b H lamL lamV rs : ℝ) : 0 < uavIdleProb a b H lamL lamV rs :=
  Real.exp_pos _

/-- For physical nonnegative parameters, `uavIdleProb ≤ 1`. -/
theorem uavIdleProb_le_one {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {lamL lamV rs : ℝ}
    (hlamL : 0 ≤ lamL) (hlamV : 0 ≤ lamV) (hrs : 0 ≤ rs) :
    uavIdleProb a b H lamL lamV rs ≤ 1 := by
  rw [uavIdleProb_def, Real.exp_le_one_iff]
  have hint_le :
      (∫ ρ in (0 : ℝ)..rs, Real.exp (-omniChordIntensity a b H rs lamV ρ)) ≤
        ∫ _ in (0 : ℝ)..rs, (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on hrs ?_ intervalIntegrable_const fun ρ _ ↦ ?_
    · simpa only [zero_sub, mul_neg_one] using
        intervalIntegrable_exp_omniChordIntensity ha b H hrs hlamV 0
    · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (omniChordIntensity_nonneg ha b H rs hlamV ρ))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hint_le
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hlamL) (sub_nonpos.mpr hint_le)

/-- For nonnegative physical parameters, `0 ≤ uavActivationProb < 1`. -/
theorem uavActivationProb_mem_Ico {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {lamL lamV rs : ℝ}
    (hlamL : 0 ≤ lamL) (hlamV : 0 ≤ lamV) (hrs : 0 ≤ rs) :
    0 ≤ uavActivationProb a b H lamL lamV rs ∧ uavActivationProb a b H lamL lamV rs < 1 := by
  rw [uavActivationProb_def]
  exact ⟨sub_nonneg.mpr (uavIdleProb_le_one ha b H hlamL hlamV hrs),
    sub_lt_self _ (uavIdleProb_pos a b H lamL lamV rs)⟩

/-- On the LoS-thinned MPLP-PPP Cox process `Ψth`, the void probability
$\mathbb{P}(N(r_{\mathrm{s}}) = 0)$ equals `uavIdleProb`, and the activation event
$\{N(r_{\mathrm{s}}) \ge 1\}$ has probability `uavActivationProb`. -/
theorem measureReal_omniVehicleCount_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Φh Φv : Ω → Measure ℝ} {Ψth : Ω → Measure (ℝ × ℝ)}
    {a b H rs : ℝ} {lamL lamV : ℝ≥0} (ha : 0 ≤ a) (hrs : 0 ≤ rs)
    (hind : IndepFun Φh Φv P)
    (hΦh : TauCeti.Probability.IsPoissonRandomMeasure P Φh ((lamL : ℝ≥0∞) • volume))
    (hΦv : TauCeti.Probability.IsPoissonRandomMeasure P Φv ((lamL : ℝ≥0∞) • volume))
    (hCox : IsCoxProcess P Ψth fun ω ↦ mplpLosIntensity a b H lamV (Φh ω) (Φv ω)) :
    P.real {ω | ⌊(Ψth ω (closedDisk2D (0, 0) rs)).toNNReal⌋₊ = 0} =
        uavIdleProb a b H (lamL : ℝ) (lamV : ℝ) rs ∧
      P.real {ω | 1 ≤ ⌊(Ψth ω (closedDisk2D (0, 0) rs)).toNNReal⌋₊} =
        uavActivationProb a b H (lamL : ℝ) (lamV : ℝ) rs := by
  let N : Ω → ℕ := fun ω ↦ ⌊(Ψth ω (closedDisk2D (0, 0) rs)).toNNReal⌋₊
  have hK : MeasurableSet (closedDisk2D (0, 0) rs) := measurableSet_closedDisk2D (0, 0) rs
  have hCox_meas : Measurable Ψth := (isCoxProcess_iff.mp hCox).2.1
  have hN_meas : Measurable N :=
    Nat.measurable_floor.comp
      (ENNReal.measurable_toNNReal.comp ((Measure.measurable_coe hK).comp hCox_meas))
  have hS0 : MeasurableSet {ω : Ω | N ω = 0} := hN_meas (measurableSet_singleton 0)
  have hpgf0 := pgf_omniVehicleCount_eq ha hrs hind hΦh hΦv hCox (s := 0) (by norm_num)
  rw [← TauCeti.Probability.pgf_map hN_meas.aemeasurable 0, TauCeti.Probability.pgf_zero,
    measureReal_def, Measure.map_apply hN_meas (measurableSet_singleton 0),
    ← uavIdleProb_eq_omniVehiclePGF_zero] at hpgf0
  change P.real {ω | N ω = 0} = uavIdleProb a b H (lamL : ℝ) (lamV : ℝ) rs at hpgf0
  have hcompl : {ω : Ω | 1 ≤ N ω} = {ω : Ω | N ω = 0}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff]
    omega
  refine ⟨hpgf0, ?_⟩
  rw [hcompl, measureReal_compl hS0, probReal_univ, hpgf0, uavActivationProb_def]

/-- `P.voidProb` bridge: the void probability `P.voidProb Ψth (closedDisk2D (0, 0) rs)` equals
`uavIdleProb` in `.toReal`, linking the measure-level event `Ψth ω (b_2(o, r_s)) = 0` to
`uavIdleProb` and `Ψth ω (b_2(o, r_s)) ≥ 1` to `uavActivationProb`. -/
theorem voidProb_closedDisk2D_eq_uavIdleProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Φh Φv : Ω → Measure ℝ} {Ψth : Ω → Measure (ℝ × ℝ)}
    {a b H rs : ℝ} {lamL lamV : ℝ≥0} (ha : 0 ≤ a) (hrs : 0 ≤ rs)
    (hind : IndepFun Φh Φv P)
    (hΦh : TauCeti.Probability.IsPoissonRandomMeasure P Φh ((lamL : ℝ≥0∞) • volume))
    (hΦv : TauCeti.Probability.IsPoissonRandomMeasure P Φv ((lamL : ℝ≥0∞) • volume))
    (hCox : IsCoxProcess P Ψth fun ω ↦ mplpLosIntensity a b H lamV (Φh ω) (Φv ω)) :
    (P.voidProb Ψth (closedDisk2D (0, 0) rs)).toReal =
        uavIdleProb a b H (lamL : ℝ) (lamV : ℝ) rs ∧
      P.real {ω | 1 ≤ Ψth ω (closedDisk2D (0, 0) rs)} =
        uavActivationProb a b H (lamL : ℝ) (lamV : ℝ) rs := by
  have hK : MeasurableSet (closedDisk2D (0, 0) rs) := measurableSet_closedDisk2D (0, 0) rs
  have h_bnd : ∀ ρ ∈ Icc (-rs) rs,
      omniChordIntensity a b H rs (lamV : ℝ) ρ ≤ 2 * (lamV : ℝ) * rs :=
    fun ρ _ ↦ omniChordIntensity_le ha b H hrs lamV.coe_nonneg ρ
  have hfin : ∀ᵐ ω ∂P, mplpLosIntensity a b H lamV (Φh ω) (Φv ω) (closedDisk2D (0, 0) rs) < ∞ := by
    filter_upwards [ae_setLIntegral_ofReal_lt_top hΦh h_bnd,
      ae_setLIntegral_ofReal_lt_top hΦv h_bnd] with ω h1 h2
    rw [mplpLosIntensity_closedDisk2D ha b H lamV hrs (Φh ω) (Φv ω)]
    exact ENNReal.add_lt_top.mpr ⟨h1, h2⟩
  have hae_nat := hCox.ae_exists_eq_natCast hK hfin
  have hae_zero :
      ∀ᵐ ω ∂P, Ψth ω (closedDisk2D (0, 0) rs) = 0 ↔
        ⌊(Ψth ω (closedDisk2D (0, 0) rs)).toNNReal⌋₊ = 0 := by
    filter_upwards [hae_nat] with ω ⟨k, hk⟩
    simp [hk]
  have hvoid_set : P {ω | Ψth ω (closedDisk2D (0, 0) rs) = 0} =
      P {ω | ⌊(Ψth ω (closedDisk2D (0, 0) rs)).toNNReal⌋₊ = 0} :=
    measure_congr (Filter.eventuallyEqSet_iff.mpr hae_zero)
  have hvoid_real : (P.voidProb Ψth (closedDisk2D (0, 0) rs)).toReal =
      uavIdleProb a b H (lamL : ℝ) (lamV : ℝ) rs := by
    rw [Measure.voidProb_def, hvoid_set, ← measureReal_def]
    exact (measureReal_omniVehicleCount_eq_zero ha hrs hind hΦh hΦv hCox).1
  have hae_one :
      ∀ᵐ ω ∂P, (1 : ℝ≥0∞) ≤ Ψth ω (closedDisk2D (0, 0) rs) ↔
        1 ≤ ⌊(Ψth ω (closedDisk2D (0, 0) rs)).toNNReal⌋₊ := by
    filter_upwards [hae_nat] with ω ⟨k, hk⟩
    simp [hk]
  have hone_set : P {ω | 1 ≤ Ψth ω (closedDisk2D (0, 0) rs)} =
      P {ω | 1 ≤ ⌊(Ψth ω (closedDisk2D (0, 0) rs)).toNNReal⌋₊} :=
    measure_congr (Filter.eventuallyEqSet_iff.mpr hae_one)
  have hone_real : P.real {ω | 1 ≤ Ψth ω (closedDisk2D (0, 0) rs)} =
      P.real {ω | 1 ≤ ⌊(Ψth ω (closedDisk2D (0, 0) rs)).toNNReal⌋₊} := by
    rw [measureReal_def, measureReal_def, hone_set]
  rw [hone_real]
  exact ⟨hvoid_real, (measureReal_omniVehicleCount_eq_zero ha hrs hind hΦh hΦv hCox).2⟩

/-! ### Remark 4: High-traffic asymptotics and MPLP disk road-hitting probability -/

/-- As the 1D vehicular density $\lambda \to \infty$, the UAV idle probability converges to
$\exp(-4\lambda_\ell r_{\mathrm{s}})$. -/
theorem tendsto_uavIdleProb_atTop {a : ℝ} (ha : 0 ≤ a) (b H lamL : ℝ)
    {rs : ℝ} (hrs : 0 ≤ rs) :
    Tendsto (fun lamV : ℝ ↦ uavIdleProb a b H lamL lamV rs) atTop
      (𝓝 (Real.exp (-(4 * lamL * rs)))) := by
  rcases hrs.eq_or_lt with rfl | hrs_pos
  · simp [uavIdleProb_def]
  · have h_int_tendsto :
        Tendsto (fun lamV : ℝ ↦
            ∫ ρ in (0 : ℝ)..rs, Real.exp (-omniChordIntensity a b H rs lamV ρ))
          atTop (𝓝 (0 : ℝ)) := by
      simpa only [intervalIntegral.integral_zero] using
        (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (F := fun lamV ρ ↦ Real.exp (-omniChordIntensity a b H rs lamV ρ))
          (f := fun _ ↦ (0 : ℝ)) (μ := volume)
          (fun _ ↦ (1 : ℝ))
          (Eventually.of_forall fun lamV ↦
            ((Real.continuous_exp.measurable.comp
              (measurable_omniChordIntensity a b H rs lamV).neg).aestronglyMeasurable).restrict)
          (by
            rw [eventually_atTop]
            refine ⟨0, fun lamV hlamV ↦ ae_of_all _ fun ρ _ ↦ ?_⟩
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
            exact omniChordIntensity_nonneg ha b H rs hlamV ρ)
          intervalIntegrable_const
          (by
            have hae_ne : ∀ᵐ ρ ∂volume, ρ ≠ rs := by
              rw [ae_iff]
              exact measure_mono_null (fun x hx ↦ by simpa using hx) (measure_singleton rs)
            filter_upwards [hae_ne] with ρ hρ_ne hρ_mem
            rw [Set.uIoc_of_le hrs_pos.le, mem_Ioc] at hρ_mem
            have hρ_lt : ρ < rs := lt_of_le_of_ne hρ_mem.2 hρ_ne
            have hc : 0 < omniChordIntensity a b H rs 1 ρ :=
              omniChordIntensity_one_pos ha b H hrs_pos hρ_mem.1 hρ_lt
            have hscale : (fun lamV : ℝ ↦ Real.exp (-omniChordIntensity a b H rs lamV ρ)) =
                fun lamV : ℝ ↦ Real.exp (-(lamV * omniChordIntensity a b H rs 1 ρ)) := by
              ext lamV
              rw [omniChordIntensity_eq_mul_unit]
            rw [hscale]
            exact Real.tendsto_exp_atBot.comp
              (tendsto_neg_atTop_atBot.comp (Tendsto.atTop_mul_const hc tendsto_id))))
    have h_exp :
        Tendsto (fun lamV : ℝ ↦
            Real.exp (4 * lamL *
              ((∫ ρ in (0 : ℝ)..rs, Real.exp (-omniChordIntensity a b H rs lamV ρ)) - rs)))
          atTop (𝓝 (Real.exp (4 * lamL * ((0 : ℝ) - rs)))) :=
      Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (h_int_tendsto.sub tendsto_const_nhds))
    have h_simp : Real.exp (4 * lamL * ((0 : ℝ) - rs)) = Real.exp (-(4 * lamL * rs)) := by
      congr 1; ring
    simpa [uavIdleProb_def, h_simp] using h_exp

/-- As $\lambda \to \infty$, the UAV activation probability saturates at
$1 - \exp(-4\lambda_\ell r_{\mathrm{s}})$. -/
theorem tendsto_uavActivationProb_atTop {a : ℝ} (ha : 0 ≤ a) (b H lamL : ℝ)
    {rs : ℝ} (hrs : 0 ≤ rs) :
    Tendsto (fun lamV : ℝ ↦ uavActivationProb a b H lamL lamV rs) atTop
      (𝓝 (1 - Real.exp (-(4 * lamL * rs)))) := by
  simp_rw [uavActivationProb_def]
  exact tendsto_const_nhds.sub (tendsto_uavIdleProb_atTop ha b H lamL hrs)

/-- MPLP road-hitting identification:
on an MPLP road network $(\Phi_{\mathrm{h}}, \Phi_{\mathrm{v}})$ with line density
$\lambda_\ell$, the probability that no road intersects the sensing disk
$\mathbf{b}_2(\mathrm{o}, r_{\mathrm{s}})$ is $\exp(-4\lambda_\ell r_{\mathrm{s}})$, and the
probability that at least one road intersects $\mathbf{b}_2(\mathrm{o}, r_{\mathrm{s}})$ is
$1 - \exp(-4\lambda_\ell r_{\mathrm{s}})$. -/
theorem mplp_hitting_closedDisk2D_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Φh Φv : Ω → Measure ℝ} {lamL : ℝ≥0}
    (hind : IndepFun Φh Φv P)
    (hΦh : TauCeti.Probability.IsPoissonRandomMeasure P Φh ((lamL : ℝ≥0∞) • volume))
    (hΦv : TauCeti.Probability.IsPoissonRandomMeasure P Φv ((lamL : ℝ≥0∞) • volume))
    {rs : ℝ} (hrs : 0 ≤ rs) :
    P.real {ω |
        ⌊(Φh ω (ProbabilityTheory.hittingLocus horizLine (closedDisk2D (0, 0) rs))).toNNReal⌋₊ +
          ⌊(Φv ω (ProbabilityTheory.hittingLocus vertLine (closedDisk2D (0, 0) rs))).toNNReal⌋₊ =
            0} =
        Real.exp (-(4 * (lamL : ℝ) * rs)) ∧
      P.real {ω |
          1 ≤ ⌊(Φh ω
              (ProbabilityTheory.hittingLocus horizLine (closedDisk2D (0, 0) rs))).toNNReal⌋₊ +
            ⌊(Φv ω
              (ProbabilityTheory.hittingLocus vertLine (closedDisk2D (0, 0) rs))).toNNReal⌋₊} =
        1 - Real.exp (-(4 * (lamL : ℝ) * rs)) := by
  let K : Set (ℝ × ℝ) := closedDisk2D (0, 0) rs
  let N : Ω → ℕ := fun ω ↦
    ⌊(Φh ω (ProbabilityTheory.hittingLocus horizLine K)).toNNReal⌋₊ +
      ⌊(Φv ω (ProbabilityTheory.hittingLocus vertLine K)).toNNReal⌋₊
  have hlaw := hasLaw_mplp_totalLine_hits hind hΦh hΦv
    (convex_closedDisk2D (0, 0) rs) (isBounded_closedDisk2D (0, 0) rs)
  have hN_meas : Measurable N := by
    have hm1 : Measurable fun μ : Measure ℝ ↦
        ⌊(μ (ProbabilityTheory.hittingLocus horizLine K)).toNNReal⌋₊ := by
      rw [hittingLocus_horizLine]
      exact Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp
        (Measure.measurable_coe (measurableSet_yProj_of_convex (convex_closedDisk2D (0, 0) rs))))
    have hm2 : Measurable fun μ : Measure ℝ ↦
        ⌊(μ (ProbabilityTheory.hittingLocus vertLine K)).toNNReal⌋₊ := by
      rw [hittingLocus_vertLine]
      exact Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp
        (Measure.measurable_coe (measurableSet_xProj_of_convex (convex_closedDisk2D (0, 0) rs))))
    exact (hm1.comp hΦh.measurable).add (hm2.comp hΦv.measurable)
  have hS0 : MeasurableSet {ω : Ω | N ω = 0} := hN_meas (measurableSet_singleton 0)
  have hproj := volume_real_proj_closedDisk2D_zero hrs
  have hrate :
      ((lamL * ((volume (yProj K)).toNNReal + (volume (xProj K)).toNNReal) : ℝ≥0) : ℝ) =
        4 * (lamL : ℝ) * rs := by
    simp only [NNReal.coe_mul, NNReal.coe_add]
    change (lamL : ℝ) * (volume.real (yProj K) + volume.real (xProj K)) = 4 * (lamL : ℝ) * rs
    rw [hproj.1, hproj.2]
    ring
  have h0 : P.real {ω | N ω = 0} = Real.exp (-(4 * (lamL : ℝ) * rs)) := by
    change P.real (N ⁻¹' {0}) = _
    rw [measureReal_def, ← Measure.map_apply hN_meas (measurableSet_singleton 0), hlaw.map_eq,
      ← measureReal_def, TauCeti.Probability.poissonMeasure_real_singleton_zero, hrate]
  have hcompl : {ω : Ω | 1 ≤ N ω} = {ω : Ω | N ω = 0}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff]
    omega
  refine ⟨h0, ?_⟩
  rw [show {ω : Ω |
      1 ≤ ⌊(Φh ω (ProbabilityTheory.hittingLocus horizLine (closedDisk2D (0, 0) rs))).toNNReal⌋₊ +
        ⌊(Φv ω (ProbabilityTheory.hittingLocus vertLine (closedDisk2D (0, 0) rs))).toNNReal⌋₊} =
      {ω : Ω | 1 ≤ N ω} from rfl, hcompl, measureReal_compl hS0, probReal_univ, h0]

end Papers.arxiv_2606_28940

