module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. S. Hallyburton, I. Giorgio, C.
   Rodriguez, "One-dimensional second-gradient elasticity: pantograph-inspired energies and
   solitary waves", arXiv:2610.36198 (v1), https://arxiv.org/abs/2610.36198. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Filter
public import Papers.arxiv_2610_36198.Kinematics
public import Papers.arxiv_2610_36198.VirtualPower
public import Papers.arxiv_2610_36198.FirstIntegral
public import Papers.arxiv_2610_36198.ExistenceCriterion
public import Papers.arxiv_2610_36198.StrainTransform
public import Papers.arxiv_2610_36198.GreenLagrangeModel
public import Papers.arxiv_2610_36198.HenckyCoercivity

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Engineering Solitary Waves, Explicit Hencky Waves, Rescaling, and Joint Non-Vacuity

Formalizes Section 4.5 completion (`engineeringProfile_solitary_wave`), Section 4.7 Part 2
(explicit Hencky solitary waves `F_{L,c}` and `L_c`, compressive/tensile admissibility, speed
condition `\rho_0 c^2 > \mu - 2|a|/3 + b/2`, turning point, and full `proposition_general`
verification), Section 4.8 (exponential tail asymptotics for the explicit Hencky stretch and
strain profiles), Section 4.9 (dimensionless rescaling and benchmark parameter admissibility
`\widehat{r}_*(c) < 1/3 < e^{-1}` for `a = \pm 1, b = 2`, `\sqrt{8}/3 < |c| < 1`), and joint
non-vacuity witnesses for all three explicit wave families and Proposition 2, from R. S.
Hallyburton, I. Giorgio, and C. Rodriguez,
*One-dimensional second-gradient elasticity: pantograph-inspired energies and solitary waves*
(`arXiv:2610.36198v1`).

## Main declarations

* `engineeringProfile_solitary_wave`: complete solitary-wave verification and exact
  identification for the explicit engineering-strain profile `F_{\mathrm{eng}, c}(z) = 1 + r_c(z)`.
* `henckyStretchProfile`, `henckyStrainProfile`, `henckyProfile_admissible_compressive`,
  `henckyProfile_admissible_tensile`, `hencky_tensile_amplitude_iff`, `hencky_tensile_speed_iff`,
  `hencky_turning_point`, `henckyProfile_solitary_wave`: explicit Hencky solitary waves and their
  full admissibility, turning-point, PDE, energy, offset, and uniqueness properties.
* `henckyProfile_decay`, `henckyStrainProfile_decay`: exponential physical tail asymptotics
  `O(\exp(-2 \lambda_c |z - z_0|))` for the explicit Hencky stretch and strain profiles.
* `dimensionless_matched_rescaling`, `benchmark_parameters_admissible`,
  `benchmark_waves_nonvacuous`, `coercivity_witness_nonvacuous`: dimensionless normalization of
  matched traveling waves and quartic profiles, verification of the benchmark parameters, and
  concrete non-vacuity witnesses for all three explicit models and Proposition 2.

## Source correspondence

Corresponds to `1D_SG_Elasticity_v26.tex`, Section 4.5
(lines 1620–1623), Section 4.7 Part 2 (lines 1872–1910,
`\label{explicit-hencky-transformed-profile}` through `\label{hencky-profile-speed-condition}`),
Section 4.8 (lines 1928–1950), and Section 4.9 (lines 1951–1982).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36198

open Filter MeasureTheory Set Topology Asymptotics

/-! ### Private Helpers -/

private lemma quartic_pullback_solitary_wave (S : NormalizedStrain)
    {μ a b ρ₀ c κ : ℝ} (hκ : 0 < κ) (hμc : 0 < μ - ρ₀ * c ^ 2) (hb : 0 < b)
    (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * (μ - ρ₀ * c ^ 2))
    {U : ℝ → ℝ} (hU_eq : ∀ ε ∈ S.range, U ε = pullbackEnergy S (quarticPotential μ a b) ε)
    (hU_cd : ContDiffOn ℝ (⊤ : ℕ∞) U S.range)
    (hU0 : U 0 = 0) (hU'0 : deriv U 0 = 0) (hU''0 : iteratedDeriv 2 U 0 = μ)
    {A : ℝ} (hA_pos : 0 < A) (hseg : uIcc 0 (quarticSign a * A) ⊆ S.range)
    (hq_pos : ∀ s ∈ Ioo 0 A, 0 < effectivePotential S U ρ₀ c (quarticSign a * s))
    (hq_A : effectivePotential S U ρ₀ c (quarticSign a * A) = 0)
    (hq'_A : deriv (fun s ↦ effectivePotential S U ρ₀ c (quarticSign a * s)) A < 0)
    {ε F : ℝ → ℝ} (hε_cd : ContDiff ℝ (⊤ : ℕ∞) ε)
    (hε_mem : ∀ z, ε z ∈ S.range) (hε0 : ε 0 = quarticSign a * A)
    (hε_even : ∀ z, ε (-z) = ε z)
    (hRε : ∀ z, canonicalStrainMap S (ε z) = quarticProfile (μ - ρ₀ * c ^ 2) a b κ 0 z)
    (hηF : ∀ z, S.η (F z) = ε z) (hFJ : ∀ z, F z ∈ S.J) :
    let σ := quarticSign a
    let q : ℝ → ℝ := fun s ↦ effectivePotential S U ρ₀ c (σ * s)
    let disp : ℝ → ℝ := centeredDisplacementProfile S U ρ₀ c κ σ A 0
    A = |ε 0| ∧
    (∀ z, ε z = centeredStrainProfile σ κ q A z) ∧
    (∀ z, F z = centeredStretchProfile S U ρ₀ c κ σ A z) ∧
    IsMatchedTravelingSolitaryWave S U ρ₀ c κ disp ∧
    ContDiff ℝ (⊤ : ℕ∞) disp ∧
    (¬ ∃ C : ℝ, ∀ z, disp z = C) ∧
    (∀ z, 1 + deriv disp z = F z) ∧
    (∀ z, 0 < F z) ∧
    (∀ z, S.η (F z) = ε z) ∧
    (∀ t : ℝ, StrictMono (fun X ↦ X + disp (X - c * t)) ∧
      Function.Bijective (fun X ↦ X + disp (X - c * t))) ∧
    Integrable (fun z ↦ ρ₀ * c ^ 2 / 2 * (F z - 1) ^ 2 +
      κ / 2 * (deriv ε z) ^ 2 + U (ε z)) volume ∧
    Tendsto disp atBot (𝓝 0) ∧
    Tendsto disp atTop (𝓝 (∫ y, (F y - 1))) ∧
    0 < σ * ∫ y, (F y - 1) ∧
    (∀ disp₂ : ℝ → ℝ,
      IsMatchedTravelingSolitaryWave S U ρ₀ c κ disp₂ →
      (¬ ∃ C : ℝ, ∀ z, disp₂ z = C) →
      (∀ z, S.η (1 + deriv disp₂ z) ∈ uIcc 0 (σ * A)) →
      ∃ z₀ C₀ : ℝ, ∀ z, disp₂ (z + z₀) = disp z + C₀) := by
  intro σ q disp
  set μc := μ - ρ₀ * c ^ 2
  let r : ℝ → ℝ := quarticProfile μc a b κ 0
  have hσ : σ = 1 ∨ σ = -1 := quarticSign_eq_one_or_neg_one a
  have hA_abs : A = |ε 0| := by
    rw [hε0, abs_mul, abs_quarticSign, one_mul, abs_of_pos hA_pos]
  have hε'_0 : deriv ε 0 = 0 := by
    have h0 : HasDerivAt ε (deriv ε (-(0 : ℝ))) (-(0 : ℝ)) :=
      (hε_cd.differentiable (by simp) (-(0 : ℝ))).hasDerivAt
    have hd : HasDerivAt (fun x ↦ ε (-x)) (-deriv ε 0) 0 := by
      simpa only [Function.comp_def, neg_zero, mul_neg_one] using
        h0.comp 0 (hasDerivAt_neg (0 : ℝ))
    have hfun : (fun x ↦ ε (-x)) = ε := funext hε_even
    rw [hfun] at hd
    linarith [hd.deriv]
  have hε_fi : ∀ z : ℝ,
      κ / 2 * (deriv ε z) ^ 2 = effectivePotential S U ρ₀ c (ε z) := fun z ↦ by
    have hfi_r := quarticProfile_first_integral (z₀ := 0) hμc hκ hΔ z
    have hcomp_eq : (fun x ↦ canonicalStrainMap S (ε x)) = r := funext hRε
    have hiff := transformed_first_integral_iff S (quarticPotential μ a b) ρ₀ c κ
      (hε_cd.differentiable (by simp) z) (hε_mem z)
    rw [hcomp_eq, hRε z] at hiff
    rw [effectivePotential_def, hU_eq (ε z) (hε_mem z)]
    exact hiff.mp hfi_r
  have hQ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (effectivePotential S U ρ₀ c) S.range :=
    contDiffOn_effectivePotential S ρ₀ c hU_cd
  have hε_ode_ne : ∀ z : ℝ, z ≠ 0 →
      κ * iteratedDeriv 2 ε z = deriv (effectivePotential S U ρ₀ c) (ε z) := by
    intro z hz
    have hε1 : HasDerivAt ε (deriv ε z) z := (hε_cd.differentiable (by simp) z).hasDerivAt
    have hε2 : HasDerivAt (deriv ε) (iteratedDeriv 2 ε z) z := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hε_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).deriv'
        (n := 1)).differentiable (by simp) z |>.hasDerivAt
    have hQ_at : HasDerivAt (effectivePotential S U ρ₀ c)
        (deriv (effectivePotential S U ρ₀ c) (ε z)) (ε z) :=
      ((hQ_cd.contDiffAt (S.isOpen_range.mem_nhds (hε_mem z))).differentiableAt
        (by simp)).hasDerivAt
    have hLHS_d : HasDerivAt (fun x ↦ κ / 2 * (deriv ε x) ^ 2)
        (κ * deriv ε z * iteratedDeriv 2 ε z) z := by
      convert (hε2.fun_pow 2).const_mul (κ / 2) using 1
      norm_num; ring
    have hRHS_d : HasDerivAt (fun x ↦ effectivePotential S U ρ₀ c (ε x))
        (deriv (effectivePotential S U ρ₀ c) (ε z) * deriv ε z) z :=
      hQ_at.comp z hε1
    have hfun_fi : (fun x ↦ κ / 2 * (deriv ε x) ^ 2) =
        fun x ↦ effectivePotential S U ρ₀ c (ε x) := funext hε_fi
    rw [hfun_fi] at hLHS_d
    have hmul_eq : κ * deriv ε z * iteratedDeriv 2 ε z =
        deriv (effectivePotential S U ρ₀ c) (ε z) * deriv ε z :=
      hLHS_d.unique hRHS_d
    have hε'_ne : deriv ε z ≠ 0 := by
      obtain ⟨-, -, -, -, hlt_amp⟩ := quarticAmplitude_eq (κ := κ) (z₀ := 0) hμc hb hκ hΔ
      obtain ⟨-, -, hV_pos, -, -⟩ := quartic_transformedPotential_turning_point hμc hb hΔ
      have ha_ne : a ≠ 0 := fun h0 ↦ by subst h0; nlinarith
      have hr_ne : r z ≠ 0 := by
        rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
        · exact ((quarticProfile_sign (κ := κ) (z₀ := 0) hμc hΔ).2 ha_neg z).ne
        · exact ((quarticProfile_sign (κ := κ) (z₀ := 0) hμc hΔ).1 ha_pos z).ne'
      have hσr_eq : σ * |r z| = r z := by
        rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
        · have hneg := (quarticProfile_sign (κ := κ) (z₀ := 0) hμc hΔ).2 ha_neg z
          rw [show σ = -1 from quarticSign_of_neg ha_neg, abs_of_neg hneg]; ring
        · have hpos := (quarticProfile_sign (κ := κ) (z₀ := 0) hμc hΔ).1 ha_pos z
          rw [show σ = 1 from quarticSign_of_pos ha_pos, abs_of_pos hpos, one_mul]
      have hQtilde_pos : 0 < transformedPotential (quarticPotential μ a b) ρ₀ c (r z) := by
        rw [← hσr_eq]
        exact hV_pos |r z| ⟨abs_pos.mpr hr_ne, hlt_amp z hz⟩
      have hQ_pos : 0 < effectivePotential S U ρ₀ c (ε z) := by
        rw [effectivePotential_def, hU_eq (ε z) (hε_mem z),
          effectivePotential_pullback_eq S (quarticPotential μ a b) ρ₀ c (hε_mem z), hRε z]
        exact div_pos hQtilde_pos (sq_pos_of_pos (canonicalStrainMap_deriv_pos S (ε z) (hε_mem z)))
      intro h0
      have hfi_z := hε_fi z
      rw [h0, zero_pow two_ne_zero, mul_zero] at hfi_z
      linarith
    have hfac : (κ * iteratedDeriv 2 ε z - deriv (effectivePotential S U ρ₀ c) (ε z)) *
        deriv ε z = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hε'_ne)
  have hε_ode : ∀ z : ℝ,
      κ * iteratedDeriv 2 ε z = deriv (effectivePotential S U ρ₀ c) (ε z) := fun z ↦ by
    by_cases hz : z = 0
    · subst hz
      have hLHS_cont : ContinuousAt (fun x ↦ κ * iteratedDeriv 2 ε x) 0 := by
        have h2 : Continuous (iteratedDeriv 2 ε) := by
          have heq : iteratedDeriv 2 ε = deriv (deriv ε) := by
            ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]
          rw [heq]
          exact (((hε_cd.of_le (by simp : (3 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).deriv'
            (n := 2)).deriv' (n := 1)).continuous
        exact (continuous_const.mul h2).continuousAt
      have hRHS_cont : ContinuousAt (fun x ↦ deriv (effectivePotential S U ρ₀ c) (ε x)) 0 := by
        have hQ'_cont : ContinuousAt (deriv (effectivePotential S U ρ₀ c)) (ε 0) :=
          (hQ_cd.deriv_of_isOpen S.isOpen_range (m := (⊤ : ℕ∞))
            (by simp)).continuousOn.continuousAt (S.isOpen_range.mem_nhds (hε_mem 0))
        exact hQ'_cont.comp hε_cd.continuous.continuousAt
      have ht1 : Tendsto (fun x ↦ κ * iteratedDeriv 2 ε x) (𝓝[≠] 0)
          (𝓝 (κ * iteratedDeriv 2 ε 0)) :=
        hLHS_cont.tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto (fun x ↦ deriv (effectivePotential S U ρ₀ c) (ε x)) (𝓝[≠] 0)
          (𝓝 (deriv (effectivePotential S U ρ₀ c) (ε 0))) :=
        hRHS_cont.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique ht1
        (ht2.congr' (by
          filter_upwards [self_mem_nhdsWithin] with x hx
          exact (hε_ode_ne x hx).symm))
    · exact hε_ode_ne z hz
  have hε_eq : ∀ z : ℝ, ε z = centeredStrainProfile σ κ q A z :=
    centeredStrainProfile_eq_of_first_integral S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA_pos hseg
      hq_pos hq_A hq'_A (hε_cd.of_le (by simp)) hε_mem hε0 hε'_0 hε_ode
  have hF_eq : ∀ z : ℝ, F z = centeredStretchProfile S U ρ₀ c κ σ A z := fun z ↦ by
    rw [centeredStretchProfile_def, ← hε_eq z, ← hηF z]
    exact (S.inv_apply (hFJ z)).symm
  obtain ⟨hwave, hdisp_cd, hnc, h1add, hf_pos, hηf, hbij, -, -, -, -, -, -, -, -, -,
    henergy, hbot, htop, hoff, huniq⟩ :=
    proposition_general_solitary_wave S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA_pos hseg
      hq_pos hq_A hq'_A
  have h1add' : ∀ z, 1 + deriv disp z = F z := fun z ↦ (h1add z).trans (hF_eq z).symm
  have hf_pos' : ∀ z, 0 < F z := fun z ↦ by rw [hF_eq z]; exact hf_pos z
  have hηf' : ∀ z, S.η (F z) = ε z := fun z ↦ by rw [hF_eq z, hε_eq z]; exact hηf z
  have henergy' : Integrable (fun z ↦ ρ₀ * c ^ 2 / 2 * (F z - 1) ^ 2 +
      κ / 2 * (deriv ε z) ^ 2 + U (ε z)) volume := by
    have hε_fun : ε = centeredStrainProfile σ κ
        (fun s ↦ effectivePotential S U ρ₀ c (σ * s)) A := funext hε_eq
    refine henergy.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [← hF_eq z, ← hε_fun]
  have htop' : Tendsto disp atTop (𝓝 (∫ y, (F y - 1))) := by
    have hF_fun : (fun y ↦ F y - 1) =
        fun y ↦ centeredStretchProfile S U ρ₀ c κ σ A y - 1 := funext fun y ↦ by rw [hF_eq y]
    simpa only [hF_fun] using htop
  have hoff' : 0 < σ * ∫ y, (F y - 1) := by
    have hF_fun : (fun y ↦ F y - 1) =
        fun y ↦ centeredStretchProfile S U ρ₀ c κ σ A y - 1 := funext fun y ↦ by rw [hF_eq y]
    simpa only [hF_fun] using hoff
  exact ⟨hA_abs, hε_eq, hF_eq, hwave, hdisp_cd, hnc, h1add', hf_pos', hηf', hbij, henergy', hbot,
    htop', hoff', huniq⟩

private lemma quarticProfile_tendsto_zero {μc a b κ z₀ : ℝ}
    (hμc : 0 < μc) (hκ : 0 < κ) (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * μc) :
    Tendsto (quarticProfile μc a b κ z₀) (cocompact ℝ) (𝓝 0) ∧
    (quarticProfile μc a b κ z₀) =O[cocompact ℝ]
      (fun z : ℝ ↦ Real.exp (-quarticDecayRate μc κ * |z - z₀|)) := by
  set lam := quarticDecayRate μc κ
  have hlam : 0 < lam := by
    dsimp only [lam]; rw [quarticDecayRate_def]; exact Real.sqrt_pos.mpr (div_pos hμc hκ)
  have hr_dec := quarticProfile_decay (z₀ := z₀) hμc hκ hΔ
  have hexp21 : (fun z : ℝ ↦ Real.exp (-2 * lam * |z - z₀|)) =O[cocompact ℝ]
      (fun z : ℝ ↦ Real.exp (-lam * |z - z₀|)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Eventually.of_forall fun z ↦ ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _), one_mul]
    exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (z - z₀)])
  have hr_bigO : (quarticProfile μc a b κ z₀) =O[cocompact ℝ]
      (fun z : ℝ ↦ Real.exp (-lam * |z - z₀|)) :=
    ((hr_dec.trans hexp21).add
      ((isBigO_refl (fun z : ℝ ↦ Real.exp (-lam * |z - z₀|)) (cocompact ℝ)).const_mul_left
        (quarticSign a * (4 * μc / quarticDelta a b μc)))).congr'
      (Eventually.of_forall fun z ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  have hexp_tend : Tendsto (fun z : ℝ ↦ Real.exp (-lam * |z - z₀|)) (cocompact ℝ) (𝓝 0) := by
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    have htop_base : Tendsto (fun u : ℝ ↦ Real.exp (-lam * u)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))
    have hshift_top : Tendsto (fun z : ℝ ↦ z - z₀) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-z₀) tendsto_id
    have hshift_bot : Tendsto (fun z : ℝ ↦ -(z - z₀)) atBot atTop :=
      tendsto_neg_atBot_atTop.comp (tendsto_atBot_add_const_right atBot (-z₀) tendsto_id)
    refine ⟨(htop_base.comp hshift_bot).congr' ?_, (htop_base.comp hshift_top).congr' ?_⟩
    · filter_upwards [eventually_le_atBot z₀] with z hz
      dsimp only [Function.comp_apply]
      rw [abs_of_nonpos (sub_nonpos.mpr hz)]
    · filter_upwards [eventually_ge_atTop z₀] with z hz
      dsimp only [Function.comp_apply]
      rw [abs_of_nonneg (sub_nonneg.mpr hz)]
  exact ⟨hr_bigO.trans_tendsto hexp_tend, hr_bigO⟩

/-! ### Section 4.5 Completion: Engineering Solitary Wave -/

/-- Complete solitary-wave verification and exact identification for the explicit engineering-strain
profile `F_{\mathrm{eng}, c}(z) = 1 + r_c(z)`: under subsonic speed `\mu_c = \mu - \rho_0 c^2 > 0`,
`b > 0`, `4 a^2 / 9 - 2 b \mu_c > 0`, and compressive amplitude bound `\widehat{r}_*(c) < 1` when
`a < 0`, the explicit centered strain and stretch profiles `r_c` and `1 + r_c` coincide identically
with the unique solitary wave produced by the general turning-point criterion, solve the full
dynamic second-gradient PDE with positive stretch and orientation-preserving bijective motion,
have finite total mechanical energy and a nonzero signed displacement offset, and are unique up
to translation and additive displacement constant. -/
theorem engineeringProfile_solitary_wave {μ a b ρ₀ c κH : ℝ}
    (hκ : 0 < κH) (hμc : 0 < μ - ρ₀ * c ^ 2) (hb : 0 < b)
    (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * (μ - ρ₀ * c ^ 2))
    (hamp : a < 0 → quarticAmplitude (μ - ρ₀ * c ^ 2) a b < 1) :
    let μc := μ - ρ₀ * c ^ 2
    let σ := quarticSign a
    let A := quarticAmplitude μc a b
    let q : ℝ → ℝ := fun s ↦
      effectivePotential engineeringNormalizedStrain (quarticPotential μ a b) ρ₀ c (σ * s)
    let r : ℝ → ℝ := quarticProfile μc a b κH 0
    let F : ℝ → ℝ := engineeringProfile μc a b κH 0
    let disp : ℝ → ℝ :=
      centeredDisplacementProfile engineeringNormalizedStrain (quarticPotential μ a b)
        ρ₀ c κH σ A 0
    A = |r 0| ∧
    (∀ z, r z = centeredStrainProfile σ κH q A z) ∧
    (∀ z, F z = centeredStretchProfile engineeringNormalizedStrain (quarticPotential μ a b)
      ρ₀ c κH σ A z) ∧
    IsMatchedTravelingSolitaryWave engineeringNormalizedStrain (quarticPotential μ a b)
      ρ₀ c κH disp ∧
    ContDiff ℝ (⊤ : ℕ∞) disp ∧
    (¬ ∃ C : ℝ, ∀ z, disp z = C) ∧
    (∀ z, 1 + deriv disp z = F z) ∧
    (∀ z, 0 < F z) ∧
    (∀ z, engineeringNormalizedStrain.η (F z) = r z) ∧
    (∀ t : ℝ, StrictMono (fun X ↦ X + disp (X - c * t)) ∧
      Function.Bijective (fun X ↦ X + disp (X - c * t))) ∧
    Integrable (fun z ↦ ρ₀ * c ^ 2 / 2 * (F z - 1) ^ 2 +
      κH / 2 * (deriv r z) ^ 2 + quarticPotential μ a b (r z)) volume ∧
    Tendsto disp atBot (𝓝 0) ∧
    Tendsto disp atTop (𝓝 (∫ y, (F y - 1))) ∧
    0 < σ * ∫ y, (F y - 1) ∧
    (∀ disp₂ : ℝ → ℝ,
      IsMatchedTravelingSolitaryWave engineeringNormalizedStrain (quarticPotential μ a b)
        ρ₀ c κH disp₂ →
      (¬ ∃ C : ℝ, ∀ z, disp₂ z = C) →
      (∀ z, engineeringNormalizedStrain.η (1 + deriv disp₂ z) ∈ uIcc 0 (σ * A)) →
      ∃ z₀ C₀ : ℝ, ∀ z, disp₂ (z + z₀) = disp z + C₀) := by
  intro μc σ A q r F disp
  obtain ⟨hV0, hV'0, hV''0, hV_cd⟩ := quarticPotential_reference μ a b
  obtain ⟨-, hA_pos, hseg, hq_pos, hq_A, hq'_A⟩ :=
    engineering_turning_point hμc hb hΔ hamp
  have ha_ne : a ≠ 0 := fun h0 ↦ by subst h0; nlinarith
  have hr_mem : ∀ z : ℝ, r z ∈ engineeringNormalizedStrain.range := fun z ↦ by
    rw [engineeringNormalizedStrain_range, mem_Ioi]
    rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
    · have hF_pos := (engineeringProfile_admissible_compressive (κH := κH) (z₀ := 0)
        hμc hΔ ha_neg (hamp ha_neg) z).1
      rw [engineeringProfile_def] at hF_pos
      dsimp only [r]; linarith
    · have hpos : 0 < r z := (quarticProfile_sign (κ := κH) (z₀ := 0) hμc hΔ).1 ha_pos z
      linarith
  have hr0 : r 0 = σ * A := by
    dsimp only [r, σ, A]
    rw [quarticProfile_def, quarticAmplitude_def]
    simp
  have hFJ : ∀ z : ℝ, F z ∈ engineeringNormalizedStrain.J := fun z ↦ by
    rw [engineeringNormalizedStrain_J, mem_Ioi]
    dsimp only [F]; rw [engineeringProfile_def]
    have hm := hr_mem z
    rw [engineeringNormalizedStrain_range, mem_Ioi] at hm
    linarith
  have hq_pos' : ∀ s ∈ Ioo 0 A,
      0 < effectivePotential engineeringNormalizedStrain (quarticPotential μ a b) ρ₀ c (σ * s) :=
    fun s hs ↦ by rw [effectivePotential_def]; exact hq_pos s hs
  have hq_A' :
      effectivePotential engineeringNormalizedStrain (quarticPotential μ a b) ρ₀ c (σ * A) = 0 := by
    rw [effectivePotential_def]; exact hq_A
  have hq'_A' : deriv (fun s ↦
      effectivePotential engineeringNormalizedStrain (quarticPotential μ a b) ρ₀ c (σ * s))
      A < 0 := by
    have hfun : (fun s ↦ effectivePotential engineeringNormalizedStrain (quarticPotential μ a b)
        ρ₀ c (σ * s)) = fun s ↦ quarticPotential μ a b (σ * s) -
        ρ₀ * c ^ 2 / 2 * (engineeringNormalizedStrain.inv (σ * s) - 1) ^ 2 :=
      funext fun s ↦ effectivePotential_def _ _ _ _ _
    rw [hfun]; exact hq'_A
  exact quartic_pullback_solitary_wave engineeringNormalizedStrain hκ hμc hb hΔ
    (fun ε hε ↦ (pullbackEnergy_engineering (quarticPotential μ a b) ε hε).symm)
    hV_cd.contDiffOn hV0 hV'0 hV''0 hA_pos hseg hq_pos' hq_A' hq'_A'
    (quarticProfile_contDiff hΔ) hr_mem hr0 (quarticProfile_even_centered μc a b κH)
    (fun z ↦ canonicalStrainMap_engineering (r z) (hr_mem z))
    (fun z ↦ by dsimp only [F, r]; rw [engineeringNormalizedStrain_η, engineeringProfile_def]; ring)
    hFJ

/-! ### Section 4.7 Part 2: Explicit Hencky Solitary-Wave Profiles and Speed Conditions -/

/-- Explicit Hencky solitary-wave stretch profile
`F_{L,c}(z) = 1 / (1 - r_{L,c}(z))`. -/
noncomputable def henckyStretchProfile (μc a b κL z₀ z : ℝ) : ℝ :=
  1 / (1 - quarticProfile μc a b κL z₀ z)

lemma henckyStretchProfile_def (μc a b κL z₀ z : ℝ) :
    henckyStretchProfile μc a b κL z₀ z = 1 / (1 - quarticProfile μc a b κL z₀ z) := by
  rfl

/-- Explicit Hencky solitary-wave strain profile
`L_c(z) = -\log(1 - r_{L,c}(z))`. -/
noncomputable def henckyStrainProfile (μc a b κL z₀ z : ℝ) : ℝ :=
  -Real.log (1 - quarticProfile μc a b κL z₀ z)

lemma henckyStrainProfile_def (μc a b κL z₀ z : ℝ) :
    henckyStrainProfile μc a b κL z₀ z = -Real.log (1 - quarticProfile μc a b κL z₀ z) := by
  rfl

/-- Algebraic compatibility `\eta_0(F_{L,c}(z)) = L_c(z)` between the explicit Hencky stretch and
strain profiles. -/
lemma henckyNormalizedStrain_eta_henckyStretchProfile (μc a b κL z₀ z : ℝ) :
    henckyNormalizedStrain.η (henckyStretchProfile μc a b κL z₀ z) =
      henckyStrainProfile μc a b κL z₀ z := by
  rw [henckyNormalizedStrain_η, henckyStretchProfile_def, henckyStrainProfile_def, one_div,
    Real.log_inv]

/-- Compressive Hencky solitary-wave profiles (`a < 0`) are automatically admissible and satisfy
`0 < F_{L,c}(z) < 1` everywhere. -/
theorem henckyProfile_admissible_compressive {μc a b κL z₀ : ℝ}
    (hμc : 0 < μc) (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * μc) (ha : a < 0) :
    ∀ z : ℝ, 0 < henckyStretchProfile μc a b κL z₀ z ∧
      henckyStretchProfile μc a b κL z₀ z < 1 := fun z ↦ by
  have hneg : quarticProfile μc a b κL z₀ z < 0 :=
    (quarticProfile_sign (κ := κL) (z₀ := z₀) hμc hΔ).2 ha z
  have hgt1 : 1 < 1 - quarticProfile μc a b κL z₀ z := by linarith
  rw [henckyStretchProfile_def]
  exact ⟨div_pos zero_lt_one (by linarith), (div_lt_one (by linarith)).mpr hgt1⟩

/-- Tensile Hencky solitary-wave profiles (`a > 0`) with peak amplitude `\widehat{r}_*(c) < 1`
stay inside `(-\infty, 1)` in the transformed coordinate and satisfy `1 < F_{L,c}(z)` everywhere. -/
theorem henckyProfile_admissible_tensile {μc a b κL z₀ : ℝ}
    (hμc : 0 < μc) (hb : 0 < b) (hκ : 0 < κL)
    (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * μc) (ha : 0 < a)
    (hamp : quarticAmplitude μc a b < 1) :
    ∀ z : ℝ, 1 < henckyStretchProfile μc a b κL z₀ z := fun z ↦ by
  have hpos : 0 < quarticProfile μc a b κL z₀ z :=
    (quarticProfile_sign (κ := κL) (z₀ := z₀) hμc hΔ).1 ha z
  have hle : |quarticProfile μc a b κL z₀ z| ≤ quarticAmplitude μc a b :=
    (quarticAmplitude_eq hμc hb hκ hΔ).2.2.2.1 z
  rw [abs_of_pos hpos] at hle
  have hden_pos : 0 < 1 - quarticProfile μc a b κL z₀ z := by linarith
  rw [henckyStretchProfile_def, one_lt_div hden_pos]
  linarith

/-- Tensile admissibility criterion for the Hencky quartic model: under `b > 0` and positive
discriminant `4 a^2 / 9 - 2 b \mu_c > 0`, the amplitude bound `\widehat{r}_*(c) < 1` holds
automatically whenever `2 |a| / 3 \le b`, and when `b < 2 |a| / 3` it is equivalent to
`\mu_c < 2 |a| / 3 - b / 2`. -/
theorem hencky_tensile_amplitude_iff {μc a b : ℝ}
    (hb : 0 < b) (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * μc) :
    (2 * |a| / 3 ≤ b → quarticAmplitude μc a b < 1) ∧
    (b < 2 * |a| / 3 →
      (quarticAmplitude μc a b < 1 ↔ μc < 2 * |a| / 3 - b / 2)) := by
  set δ := quarticDelta a b μc
  have hδ : 0 < δ := by dsimp only [δ]; rw [quarticDelta_def]; exact Real.sqrt_pos.mpr hΔ
  have hδ_sq : δ ^ 2 = 4 * a ^ 2 / 9 - 2 * b * μc := by
    dsimp only [δ]; rw [quarticDelta_def]; exact Real.sq_sqrt hΔ.le
  have hden0 : 0 < 2 * |a| / 3 + δ := by
    have h0 : (0 : ℝ) ≤ 2 * |a| / 3 := by positivity
    linarith
  have hamp_eq : quarticAmplitude μc a b = (2 * |a| / 3 - δ) / b := by
    rw [quarticAmplitude_def, div_eq_div_iff hden0.ne' hb.ne']
    nlinarith [hδ_sq, sq_abs a]
  have hiff_lin : quarticAmplitude μc a b < 1 ↔ 2 * |a| / 3 - b < δ := by
    rw [hamp_eq, div_lt_one hb]
    constructor <;> intro h <;> linarith
  refine ⟨fun hle ↦ hiff_lin.mpr (by linarith), fun hgt ↦ ?_⟩
  rw [hiff_lin]
  have hpos_lhs : 0 < 2 * |a| / 3 - b := sub_pos.mpr hgt
  have hsq_iff : 2 * |a| / 3 - b < δ ↔ (2 * |a| / 3 - b) ^ 2 < δ ^ 2 := by
    constructor <;> intro h <;> nlinarith
  rw [hsq_iff, hδ_sq]
  have hid : (2 * |a| / 3 - b) ^ 2 = 4 * a ^ 2 / 9 - 2 * b * (2 * |a| / 3 - b / 2) := by
    have hsqa : |a| ^ 2 = a ^ 2 := sq_abs a
    nlinarith [hsqa]
  rw [hid]
  have h2b : 0 < 2 * b := by positivity
  constructor
  · intro h
    have h1 : 2 * b * μc < 2 * b * (2 * |a| / 3 - b / 2) := by linarith
    exact (mul_lt_mul_iff_right₀ h2b).mp h1
  · intro h
    have h1 : 2 * b * μc < 2 * b * (2 * |a| / 3 - b / 2) := (mul_lt_mul_iff_right₀ h2b).mpr h
    linarith

/-- Wave-speed formulation of the Hencky tensile amplitude condition when `b > 0`,
`4 a^2 / 9 - 2 b (\mu - \rho_0 c^2) > 0`, and `b < 2 |a| / 3`. -/
theorem hencky_tensile_speed_iff {μ a b ρ₀ c : ℝ}
    (hb : 0 < b) (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * (μ - ρ₀ * c ^ 2))
    (hab : b < 2 * |a| / 3) :
    quarticAmplitude (μ - ρ₀ * c ^ 2) a b < 1 ↔
      μ - 2 * |a| / 3 + b / 2 < ρ₀ * c ^ 2 := by
  rw [(hencky_tensile_amplitude_iff hb hΔ).2 hab]
  constructor <;> intro h <;> linarith

/-- Turning-point verification for the Hencky model with explicit lower-order energy
`\mathscr{U}_L` under the homoclinic speed window and tensile amplitude bound. -/
theorem hencky_turning_point {μ a b ρ₀ c : ℝ}
    (hμc : 0 < μ - ρ₀ * c ^ 2) (hb : 0 < b)
    (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * (μ - ρ₀ * c ^ 2))
    (hamp : 0 < a → quarticAmplitude (μ - ρ₀ * c ^ 2) a b < 1) :
    let σ := quarticSign a
    let A := σ * (-Real.log (1 - σ * quarticAmplitude (μ - ρ₀ * c ^ 2) a b))
    (σ = 1 ∨ σ = -1) ∧
    0 < A ∧
    uIcc 0 (σ * A) ⊆ henckyNormalizedStrain.range ∧
    (∀ s ∈ Ioo 0 A,
      0 < effectivePotential henckyNormalizedStrain (henckyLowerEnergy μ a b) ρ₀ c (σ * s)) ∧
    effectivePotential henckyNormalizedStrain (henckyLowerEnergy μ a b) ρ₀ c (σ * A) = 0 ∧
    deriv (fun s ↦
      effectivePotential henckyNormalizedStrain (henckyLowerEnergy μ a b) ρ₀ c (σ * s)) A < 0 := by
  intro σ A
  let S := henckyNormalizedStrain
  let V := quarticPotential μ a b
  set μc := μ - ρ₀ * c ^ 2
  set Rstar := quarticAmplitude μc a b
  have ha_ne : a ≠ 0 := fun h0 ↦ by subst h0; nlinarith
  have hσ2 : σ * σ = 1 := quarticSign_mul_self a
  rcases quartic_transformedPotential_turning_point hμc hb hΔ with
    ⟨hσ, hRstar_pos, hpos, hzero, hneg⟩
  have hσR_lt : σ * Rstar < 1 := by
    rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
    · have hσn : σ = -1 := quarticSign_of_neg ha_neg
      rw [hσn]; linarith
    · have hσp : σ = 1 := quarticSign_of_pos ha_pos
      rw [hσp, one_mul]; exact hamp ha_pos
  have h1sub_pos : 0 < 1 - σ * Rstar := sub_pos.mpr hσR_lt
  have hσA_eq : σ * A = -Real.log (1 - σ * Rstar) := by
    dsimp only [A]; rw [← mul_assoc, hσ2, one_mul]
  have hA_eq_Rstar : A = σ * (-Real.log (1 - σ * Rstar)) := rfl
  have hA_pos : 0 < A := by
    rw [hA_eq_Rstar]
    rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
    · have hσn : σ = -1 := quarticSign_of_neg ha_neg
      rw [hσn]
      have h1_lt : 1 < 1 - -1 * Rstar := by linarith
      have hlog_pos : 0 < Real.log (1 - -1 * Rstar) := Real.log_pos h1_lt
      linarith
    · have hσp : σ = 1 := quarticSign_of_pos ha_pos
      rw [hσp] at h1sub_pos ⊢
      have h_lt1 : 1 - 1 * Rstar < 1 := by linarith
      have hlog_neg : Real.log (1 - 1 * Rstar) < 0 := Real.log_neg h1sub_pos h_lt1
      linarith
  have hR_image : canonicalStrainMap S '' S.range = Iio 1 := by
    rw [← image_henckyStrainMap, henckyNormalizedStrain_range]
    exact image_congr fun L _ ↦ (henckyStrainMap_eq_canonicalStrainMap L).symm
  have him : uIcc 0 (σ * Rstar) ⊆ canonicalStrainMap S '' S.range := by
    rw [hR_image]
    exact ordConnected_Iio.uIcc_subset (by norm_num : (0 : ℝ) ∈ Iio 1) hσR_lt
  rcases pullback_turning_point_transfer S V hσ hRstar_pos him hpos hzero hneg with
    ⟨A', ⟨_, hsegA', hRA', hqpos', hqzero', hqneg'⟩, _⟩
  have hRA : canonicalStrainMap S (σ * A) = σ * Rstar := by
    rw [← henckyStrainMap_eq_canonicalStrainMap, henckyStrainMap_def, hσA_eq, neg_neg,
      Real.exp_log h1sub_pos]
    ring
  have hA'_eq : A' = A := by
    have hmemA : σ * A ∈ S.range := by simp [S]
    have heq : σ * A' = σ * A :=
      (canonicalStrainMap_strictMonoOn S).injOn (hsegA' right_mem_uIcc) hmemA
        (hRA'.trans hRA.symm)
    calc A' = σ * (σ * A') := by rw [← mul_assoc, hσ2, one_mul]
      _ = σ * (σ * A) := by rw [heq]
      _ = A := by rw [← mul_assoc, hσ2, one_mul]
  subst hA'_eq
  have heq_on : ∀ s : ℝ,
      pullbackEnergy S V (σ * s) - ρ₀ * c ^ 2 / 2 * (S.inv (σ * s) - 1) ^ 2 =
      effectivePotential S (henckyLowerEnergy μ a b) ρ₀ c (σ * s) := fun s ↦ by
    rw [effectivePotential_def, henckyLowerEnergy_eq_pullback]
  refine ⟨hσ, hA_pos, by simp, fun s hs ↦ ?_, ?_, ?_⟩
  · rw [← heq_on s]; exact hqpos' s hs
  · rw [← heq_on A]; exact hqzero'
  · have hfun : (fun s ↦ pullbackEnergy S V (σ * s) - ρ₀ * c ^ 2 / 2 * (S.inv (σ * s) - 1) ^ 2) =
        fun s ↦ effectivePotential S (henckyLowerEnergy μ a b) ρ₀ c (σ * s) :=
      funext heq_on
    rwa [← hfun]

private lemma quarticProfile_lt_one {μc a b κL z₀ : ℝ}
    (hμc : 0 < μc) (hb : 0 < b) (hκ : 0 < κL)
    (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * μc)
    (hamp : 0 < a → quarticAmplitude μc a b < 1) (z : ℝ) :
    quarticProfile μc a b κL z₀ z < 1 := by
  have ha_ne : a ≠ 0 := fun h0 ↦ by subst h0; nlinarith
  rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
  · linarith [(quarticProfile_sign (κ := κL) (z₀ := z₀) hμc hΔ).2 ha_neg z]
  · have hpos := (quarticProfile_sign (κ := κL) (z₀ := z₀) hμc hΔ).1 ha_pos z
    have hle := (quarticAmplitude_eq (z₀ := z₀) hμc hb hκ hΔ).2.2.2.1 z
    rw [abs_of_pos hpos] at hle
    linarith [hamp ha_pos]

/-- Complete solitary-wave verification and exact identification for the explicit Hencky
profile: under subsonic speed `\mu_c = \mu - \rho_0 c^2 > 0`, `b > 0`, `4 a^2 / 9 - 2 b \mu_c > 0`,
and tensile amplitude bound `\widehat{r}_*(c) < 1` when `a > 0`, the explicit centered strain and
stretch profiles `L_c` and `F_{L,c}` coincide identically with the unique solitary wave produced by
the general turning-point criterion, solve the full dynamic second-gradient PDE with positive
stretch and orientation-preserving bijective motion, have finite total mechanical energy and a
nonzero signed displacement offset, and are unique up to translation and additive displacement
constant. -/
theorem henckyProfile_solitary_wave {μ a b ρ₀ c κL : ℝ}
    (hκ : 0 < κL) (hμc : 0 < μ - ρ₀ * c ^ 2) (hb : 0 < b)
    (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * (μ - ρ₀ * c ^ 2))
    (hamp : 0 < a → quarticAmplitude (μ - ρ₀ * c ^ 2) a b < 1) :
    let μc := μ - ρ₀ * c ^ 2
    let σ := quarticSign a
    let A := σ * (-Real.log (1 - σ * quarticAmplitude μc a b))
    let q : ℝ → ℝ := fun s ↦
      effectivePotential henckyNormalizedStrain (henckyLowerEnergy μ a b) ρ₀ c (σ * s)
    let L : ℝ → ℝ := henckyStrainProfile μc a b κL 0
    let F : ℝ → ℝ := henckyStretchProfile μc a b κL 0
    let disp : ℝ → ℝ :=
      centeredDisplacementProfile henckyNormalizedStrain (henckyLowerEnergy μ a b)
        ρ₀ c κL σ A 0
    A = |L 0| ∧
    (∀ z, L z = centeredStrainProfile σ κL q A z) ∧
    (∀ z, F z = centeredStretchProfile henckyNormalizedStrain (henckyLowerEnergy μ a b)
      ρ₀ c κL σ A z) ∧
    IsMatchedTravelingSolitaryWave henckyNormalizedStrain (henckyLowerEnergy μ a b)
      ρ₀ c κL disp ∧
    ContDiff ℝ (⊤ : ℕ∞) disp ∧
    (¬ ∃ C : ℝ, ∀ z, disp z = C) ∧
    (∀ z, 1 + deriv disp z = F z) ∧
    (∀ z, 0 < F z) ∧
    (∀ z, henckyNormalizedStrain.η (F z) = L z) ∧
    (∀ t : ℝ, StrictMono (fun X ↦ X + disp (X - c * t)) ∧
      Function.Bijective (fun X ↦ X + disp (X - c * t))) ∧
    Integrable (fun z ↦ ρ₀ * c ^ 2 / 2 * (F z - 1) ^ 2 +
      κL / 2 * (deriv L z) ^ 2 + henckyLowerEnergy μ a b (L z)) volume ∧
    Tendsto disp atBot (𝓝 0) ∧
    Tendsto disp atTop (𝓝 (∫ y, (F y - 1))) ∧
    0 < σ * ∫ y, (F y - 1) ∧
    (∀ disp₂ : ℝ → ℝ,
      IsMatchedTravelingSolitaryWave henckyNormalizedStrain (henckyLowerEnergy μ a b)
        ρ₀ c κL disp₂ →
      (¬ ∃ C : ℝ, ∀ z, disp₂ z = C) →
      (∀ z, henckyNormalizedStrain.η (1 + deriv disp₂ z) ∈ uIcc 0 (σ * A)) →
      ∃ z₀ C₀ : ℝ, ∀ z, disp₂ (z + z₀) = disp z + C₀) := by
  intro μc σ A q L F disp
  obtain ⟨hU0, hU'0, hU''0⟩ := henckyLowerEnergy_reference μ a b
  obtain ⟨-, hA_pos, hseg, hq_pos, hq_A, hq'_A⟩ := hencky_turning_point hμc hb hΔ hamp
  let r : ℝ → ℝ := quarticProfile μc a b κL 0
  have hr_lt : ∀ z : ℝ, r z < 1 := quarticProfile_lt_one hμc hb hκ hΔ hamp
  have h1r_pos : ∀ z : ℝ, 0 < 1 - r z := fun z ↦ sub_pos.mpr (hr_lt z)
  have hL_cd : ContDiff ℝ (⊤ : ℕ∞) L := by
    have hfun : L = fun z ↦ -Real.log (1 - r z) := funext (henckyStrainProfile_def μc a b κL 0)
    rw [hfun]
    exact ((contDiff_const.sub (quarticProfile_contDiff hΔ)).log
      fun z ↦ (h1r_pos z).ne').neg
  have hr0 : r 0 = σ * quarticAmplitude μc a b := by
    dsimp only [r, σ]; rw [quarticProfile_def, quarticAmplitude_def]; simp
  have hL0 : L 0 = σ * A := by
    have hσ2 : σ * σ = 1 := quarticSign_mul_self a
    dsimp only [L, A]
    rw [henckyStrainProfile_def, ← mul_assoc, hσ2, one_mul]
    exact congrArg (fun t ↦ -Real.log (1 - t)) hr0
  have hL_even : ∀ z : ℝ, L (-z) = L z := fun z ↦ by
    dsimp only [L]
    rw [henckyStrainProfile_def, henckyStrainProfile_def, quarticProfile_even_centered]
  have hRL : ∀ z : ℝ, canonicalStrainMap henckyNormalizedStrain (L z) = r z := fun z ↦ by
    rw [← henckyStrainMap_eq_canonicalStrainMap, henckyStrainMap_def,
      show L z = -Real.log (1 - r z) from henckyStrainProfile_def μc a b κL 0 z,
      neg_neg, Real.exp_log (h1r_pos z)]
    ring
  have hFJ : ∀ z : ℝ, F z ∈ henckyNormalizedStrain.J := fun z ↦ by
    rw [henckyNormalizedStrain_J, mem_Ioi]
    dsimp only [F]; rw [henckyStretchProfile_def]
    exact div_pos zero_lt_one (h1r_pos z)
  exact quartic_pullback_solitary_wave henckyNormalizedStrain hκ hμc hb hΔ
    (fun ε _ ↦ henckyLowerEnergy_eq_pullback μ a b ε)
    (henckyLowerEnergy_contDiff μ a b).contDiffOn hU0 hU'0 hU''0 hA_pos hseg hq_pos hq_A hq'_A
    hL_cd (fun _ ↦ by simp) hL0 hL_even hRL
    (henckyNormalizedStrain_eta_henckyStretchProfile μc a b κL 0) hFJ

/-! ### Section 4.8: Exponential Physical Tails for the Explicit Hencky Profiles -/

/-- Exponential physical tail asymptotics for the Hencky solitary-wave stretch profile:
`F_{L,c}(z) - 1 = \sigma (4 \mu_c / \delta_c) \exp(-\lambda_c |z - z_0|)
 + O(\exp(-2 \lambda_c |z - z_0|))` as `|z| \to \infty`. -/
theorem henckyProfile_decay {μc a b κL z₀ : ℝ}
    (hμc : 0 < μc) (hκ : 0 < κL) (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * μc) :
    (fun z : ℝ ↦ (henckyStretchProfile μc a b κL z₀ z - 1) -
      quarticSign a * (4 * μc / quarticDelta a b μc) *
        Real.exp (-quarticDecayRate μc κL * |z - z₀|)) =O[cocompact ℝ]
      (fun z : ℝ ↦ Real.exp (-2 * quarticDecayRate μc κL * |z - z₀|)) := by
  let r : ℝ → ℝ := quarticProfile μc a b κL z₀
  set lam := quarticDecayRate μc κL
  obtain ⟨hr_tend, hr_bigO⟩ := quarticProfile_tendsto_zero (z₀ := z₀) hμc hκ hΔ
  have hr_dec := quarticProfile_decay (z₀ := z₀) hμc hκ hΔ
  have hinv_diff : (fun x : ℝ ↦ 1 / (1 - x) - 1 - x) =O[𝓝 0] (fun x : ℝ ↦ x ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hx
    have hden : 1 / 2 < 1 - x := by linarith
    have hrew : 1 / (1 - x) - 1 - x = x ^ 2 / (1 - x) := by
      field_simp [show (1 - x) ≠ 0 by linarith]; ring
    rw [hrew, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < 1 - x),
      div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg (x ^ 2))
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hr_rem : (fun z : ℝ ↦ (henckyStretchProfile μc a b κL z₀ z - 1) - r z) =O[cocompact ℝ]
      (fun z : ℝ ↦ Real.exp (-2 * lam * |z - z₀|)) := by
    refine ((hinv_diff.comp_tendsto hr_tend).trans (hr_bigO.pow 2)).congr'
      (Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun z ↦ ?_)
    · simp only [Function.comp_apply, henckyStretchProfile_def, r]
    · dsimp only
      rw [sq, ← Real.exp_add]
      congr 1; ring
  exact (hr_rem.add hr_dec).congr'
    (Eventually.of_forall fun z ↦ by dsimp only [r, lam]; ring)
    (Eventually.of_forall fun _ ↦ rfl)

/-- Exponential physical tail asymptotics for the Hencky solitary-wave strain profile:
`L_c(z) = \sigma (4 \mu_c / \delta_c) \exp(-\lambda_c |z - z_0|)
 + O(\exp(-2 \lambda_c |z - z_0|))` as `|z| \to \infty`. -/
theorem henckyStrainProfile_decay {μc a b κL z₀ : ℝ}
    (hμc : 0 < μc) (hκ : 0 < κL) (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * μc) :
    (fun z : ℝ ↦ henckyStrainProfile μc a b κL z₀ z -
      quarticSign a * (4 * μc / quarticDelta a b μc) *
        Real.exp (-quarticDecayRate μc κL * |z - z₀|)) =O[cocompact ℝ]
      (fun z : ℝ ↦ Real.exp (-2 * quarticDecayRate μc κL * |z - z₀|)) := by
  let r : ℝ → ℝ := quarticProfile μc a b κL z₀
  set lam := quarticDecayRate μc κL
  obtain ⟨hr_tend, hr_bigO⟩ := quarticProfile_tendsto_zero (z₀ := z₀) hμc hκ hΔ
  have hr_dec := quarticProfile_decay (z₀ := z₀) hμc hκ hΔ
  have hlog_cd : ContDiffAt ℝ (2 : ℕ) (fun x : ℝ ↦ -Real.log (1 - x)) 0 := by
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ -Real.log (1 - x)) (Iio 1) :=
      ((contDiffOn_const.sub contDiffOn_id).log fun x hx ↦ by
        rw [mem_Iio] at hx; dsimp; linarith).neg
    exact (hcd.contDiffAt (Iio_mem_nhds zero_lt_one)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hlog'_0 : deriv (fun x : ℝ ↦ -Real.log (1 - x)) 0 = 1 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_sub 1
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - 0)) 0 :=
      h1.log (by norm_num)
    have h3 : HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) (-(-1 / (1 - 0))) 0 := h2.neg
    rw [h3.deriv]; norm_num
  have hlog_lin : (fun x : ℝ ↦ -Real.log (1 - x) - x) =O[𝓝 0] (fun x : ℝ ↦ x ^ 2) := by
    refine (isBigO_taylor_sub_of_contDiffAt (n := 1) hlog_cd).congr'
      (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ by simp)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, iteratedDeriv_one, sub_zero, Real.log_one, neg_zero, hlog'_0,
      Nat.factorial, Nat.cast_one]
    ring
  have hr_rem : (fun z : ℝ ↦ henckyStrainProfile μc a b κL z₀ z - r z) =O[cocompact ℝ]
      (fun z : ℝ ↦ Real.exp (-2 * lam * |z - z₀|)) := by
    refine ((hlog_lin.comp_tendsto hr_tend).trans (hr_bigO.pow 2)).congr'
      (Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun z ↦ ?_)
    · simp only [Function.comp_apply, henckyStrainProfile_def, r]
    · dsimp only
      rw [sq, ← Real.exp_add]
      congr 1; ring
  exact (hr_rem.add hr_dec).congr'
    (Eventually.of_forall fun z ↦ by dsimp only [r, lam]; ring)
    (Eventually.of_forall fun _ ↦ rfl)

/-! ### Section 4.9: Dimensionless Rescaling, Benchmarks, and Joint Non-Vacuity -/

private lemma deriv_div_const_mul_left (g : ℝ → ℝ) (α μ z : ℝ) (hα : α ≠ 0) (hμ : μ ≠ 0) :
    deriv (fun y ↦ g (α * y) / μ) z = α / μ * deriv g (α * z) := by
  have hiff : DifferentiableAt ℝ (fun y ↦ g (α * y) / μ) z ↔ DifferentiableAt ℝ g (α * z) := by
    constructor
    · intro h
      have hmul : DifferentiableAt ℝ (fun y ↦ (g (α * y) / μ) * μ) z := h.mul_const μ
      have hgmul : (fun y ↦ g (α * y)) = fun y ↦ (g (α * y) / μ) * μ := by
        ext y; exact (div_mul_cancel₀ _ hμ).symm
      rw [← hgmul] at hmul
      have hmul_at : DifferentiableAt ℝ (fun y ↦ g (α * y)) (α⁻¹ * (α * z)) := by
        simpa only [inv_mul_cancel_left₀ hα] using hmul
      have hlin : DifferentiableAt ℝ (fun y : ℝ ↦ α⁻¹ * y) (α * z) :=
        differentiableAt_id.const_mul α⁻¹
      have hinv := hmul_at.comp (α * z) hlin
      refine hinv.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [mul_inv_cancel_left₀ hα]
    · intro h
      exact (h.comp z ((differentiableAt_const α).mul differentiableAt_id)).div_const μ
  by_cases hg : DifferentiableAt ℝ g (α * z)
  · have hd : HasDerivAt (fun y ↦ g (α * y) / μ) (deriv g (α * z) * α / μ) z := by
      have hlin : HasDerivAt (fun y : ℝ ↦ α * y) α z := by
        simpa using (hasDerivAt_id' z).const_mul α
      exact (hg.hasDerivAt.comp z hlin).div_const μ
    rw [hd.deriv]; ring
  · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ g (α * y) / μ) z := fun h ↦ hg (hiff.mp h)
    rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hg, mul_zero]

/-- Dimensionless normalization of matched second-gradient solitary waves and quartic models
(Section 4.9): introducing `\widehat{z} = z \sqrt{\mu / \kappa}`,
`\widehat{c} = c \sqrt{\rho_0 / \mu}`, `\widehat{\mathscr{U}} = \mathscr{U} / \mu`,
`\widehat{a} = a / \mu`, and `\widehat{b} = b / \mu` maps any matched solitary wave with
coefficients `(\rho_0, \mu, \kappa)` to a matched solitary wave with normalized coefficients
`(1, 1, 1)` while preserving the quartic profile, amplitude, and rescaled pullback energies. -/
theorem dimensionless_matched_rescaling {μ a b ρ₀ c κ : ℝ}
    (hκ : 0 < κ) (hμ : 0 < μ) (hρ : 0 ≤ ρ₀) :
    (∀ (S : NormalizedStrain) (U disp : ℝ → ℝ),
      IsMatchedTravelingSolitaryWave S U ρ₀ c κ disp →
      IsMatchedTravelingSolitaryWave S (fun ε ↦ U ε / μ) 1 (c * Real.sqrt (ρ₀ / μ)) 1
        (fun zHat ↦ Real.sqrt (μ / κ) * disp (Real.sqrt (κ / μ) * zHat))) ∧
    (∀ r, quarticPotential μ a b r / μ = quarticPotential 1 (a / μ) (b / μ) r) ∧
    (∀ E, greenLowerEnergy μ a b E / μ = greenLowerEnergy 1 (a / μ) (b / μ) E) ∧
    (∀ L, henckyLowerEnergy μ a b L / μ = henckyLowerEnergy 1 (a / μ) (b / μ) L) ∧
    (0 ≤ 4 * a ^ 2 / 9 - 2 * b * (μ - ρ₀ * c ^ 2) →
      quarticAmplitude (1 - 1 * (c * Real.sqrt (ρ₀ / μ)) ^ 2) (a / μ) (b / μ) =
        quarticAmplitude (μ - ρ₀ * c ^ 2) a b ∧
      ∀ zHat,
        quarticProfile (1 - 1 * (c * Real.sqrt (ρ₀ / μ)) ^ 2) (a / μ) (b / μ) 1 0 zHat =
          quarticProfile (μ - ρ₀ * c ^ 2) a b κ 0 (Real.sqrt (κ / μ) * zHat)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S U disp hwave
    rw [isMatchedTravelingSolitaryWave_iff_profile_ode] at hwave ⊢
    rcases hwave with ⟨hdisp_cd, hfJ, hode, hf_lim, hf'_lim, hf''_lim⟩
    set α : ℝ := Real.sqrt (κ / μ)
    set β : ℝ := Real.sqrt (μ / κ)
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hκ hμ)
    have hβ_pos : 0 < β := Real.sqrt_pos.mpr (div_pos hμ hκ)
    have hαβ : α * β = 1 := by
      rw [show α = Real.sqrt (κ / μ) from rfl, show β = Real.sqrt (μ / κ) from rfl,
        ← Real.sqrt_mul (div_pos hκ hμ).le, div_mul_div_cancel₀ hμ.ne',
        div_self hκ.ne', Real.sqrt_one]
    have hα2 : α ^ 2 = κ / μ := Real.sq_sqrt (div_pos hκ hμ).le
    let f : ℝ → ℝ := fun z ↦ 1 + deriv disp z
    let dispHat : ℝ → ℝ := fun zHat ↦ β * disp (α * zHat)
    let fHat : ℝ → ℝ := fun zHat ↦ 1 + deriv dispHat zHat
    have hdispHat_cd : ContDiff ℝ (4 : ℕ) dispHat :=
      contDiff_const.mul (hdisp_cd.comp (contDiff_const.mul contDiff_id))
    have hdispHat'_eq : ∀ zHat : ℝ, deriv dispHat zHat = deriv disp (α * zHat) := fun zHat ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ α * x) α zHat := by
        simpa using (hasDerivAt_id' zHat).const_mul α
      have hcomp : HasDerivAt (fun x ↦ β * disp (α * x))
          (β * (deriv disp (α * zHat) * α)) zHat := by
        simpa only [Function.comp_def] using
          ((hdisp_cd.differentiable (by simp) (α * zHat)).hasDerivAt.comp zHat hlin).const_mul β
      rw [show dispHat = fun x ↦ β * disp (α * x) from rfl, hcomp.deriv]
      calc β * (deriv disp (α * zHat) * α) = (α * β) * deriv disp (α * zHat) := by ring
        _ = deriv disp (α * zHat) := by rw [hαβ, one_mul]
    have hfHat_eq : ∀ zHat : ℝ, fHat zHat = f (α * zHat) := fun zHat ↦ by
      dsimp only [fHat, f]; rw [hdispHat'_eq zHat]
    have hfHat_fun : fHat = fun zHat ↦ f (α * zHat) := funext hfHat_eq
    have hf_cd3 : ContDiff ℝ (3 : ℕ) f := contDiff_const.add (hdisp_cd.deriv' (n := 3))
    have hfHat'_eq : ∀ zHat : ℝ, deriv fHat zHat = α * deriv f (α * zHat) := fun zHat ↦ by
      rw [hfHat_fun]
      have hlin : HasDerivAt (fun x : ℝ ↦ α * x) α zHat := by
        simpa using (hasDerivAt_id' zHat).const_mul α
      have hcomp : HasDerivAt (fun x ↦ f (α * x)) (deriv f (α * zHat) * α) zHat := by
        simpa only [Function.comp_def] using
          (hf_cd3.differentiable (by simp) (α * zHat)).hasDerivAt.comp zHat hlin
      rw [hcomp.deriv, mul_comm]
    have hshift_tend : Tendsto (fun zHat : ℝ ↦ α * zHat) (cocompact ℝ) (cocompact ℝ) := by
      rw [cocompact_eq_atBot_atTop]
      exact ((tendsto_id.const_mul_atBot hα_pos).mono_right le_sup_left).sup
        ((tendsto_id.const_mul_atTop hα_pos).mono_right le_sup_right)
    have hfHat_lim : Tendsto fHat (cocompact ℝ) (𝓝 1) := by
      rw [hfHat_fun]
      exact hf_lim.comp hshift_tend
    have hfHat'_lim : Tendsto (deriv fHat) (cocompact ℝ) (𝓝 0) := by
      rw [show deriv fHat = fun zHat ↦ α * deriv f (α * zHat) from funext hfHat'_eq]
      dsimp only [f]
      simpa only [Function.comp_def, mul_zero] using (hf'_lim.comp hshift_tend).const_mul α
    have hfHat''_lim : Tendsto (iteratedDeriv 2 fHat) (cocompact ℝ) (𝓝 0) := by
      have hfHat''_eq :
          iteratedDeriv 2 fHat = fun zHat ↦ α ^ 2 * iteratedDeriv 2 f (α * zHat) := by
        ext zHat
        rw [iteratedDeriv_succ, iteratedDeriv_one,
          show deriv fHat = fun x ↦ α * deriv f (α * x) from funext hfHat'_eq]
        have hf'_cd2 : ContDiff ℝ (2 : ℕ) (deriv f) :=
          (hf_cd3.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 3)).deriv' (n := 2)
        have hlin : HasDerivAt (fun x : ℝ ↦ α * x) α zHat := by
          simpa using (hasDerivAt_id' zHat).const_mul α
        have hcomp : HasDerivAt (fun x ↦ α * deriv f (α * x))
            (α * (deriv (deriv f) (α * zHat) * α)) zHat := by
          simpa only [Function.comp_def] using
            ((hf'_cd2.differentiable (by simp) (α * zHat)).hasDerivAt.comp zHat hlin).const_mul α
        rw [hcomp.deriv, iteratedDeriv_succ, iteratedDeriv_one]
        ring
      rw [hfHat''_eq]
      dsimp only [f]
      simpa only [Function.comp_def, mul_zero] using (hf''_lim.comp hshift_tend).const_mul (α ^ 2)
    refine ⟨hdispHat_cd, fun zHat ↦ by change fHat zHat ∈ S.J; rw [hfHat_eq]; exact hfJ _,
      fun zHat ↦ ?_, hfHat_lim, hfHat'_lim, hfHat''_lim⟩
    have hP_eq : ∀ y : ℝ, matchedPiolaForce 1 S.η (fun ε ↦ U ε / μ) fHat y =
        matchedPiolaForce κ S.η U f (α * y) / μ := fun y ↦ by
      rw [matchedPiolaForce_def, matchedPiolaForce_def, hfHat_eq y, hfHat'_eq y]
      have hU_div : deriv (fun ε ↦ U ε / μ) (S.η (f (α * y))) =
          deriv U (S.η (f (α * y))) / μ := deriv_div_const μ
      rw [hU_div, mul_pow, hα2]
      field_simp [hμ.ne']
    have hM_fun : matchedPiolaDoubleForce 1 S.η fHat =
        fun y ↦ (α / κ) * matchedPiolaDoubleForce κ S.η f (α * y) := funext fun y ↦ by
      rw [matchedPiolaDoubleForce_def, matchedPiolaDoubleForce_def, hfHat_eq y, hfHat'_eq y]
      field_simp [hκ.ne']
    have hM_cd2 : ContDiff ℝ (2 : ℕ) (matchedPiolaDoubleForce κ S.η f) := by
      have hfun : matchedPiolaDoubleForce κ S.η f =
          fun x ↦ κ * (deriv S.η (f x)) ^ 2 * deriv f x :=
        funext (matchedPiolaDoubleForce_def κ S.η f)
      rw [hfun]
      have hη'_cd : ContDiff ℝ (2 : ℕ) (fun x ↦ deriv S.η (f x)) :=
        ((S.contDiffOn.deriv_of_isOpen S.isOpen_J (m := (⊤ : ℕ∞))
          (by simp)).of_le (WithTop.coe_le_coe.mpr le_top)).comp_contDiff
          (hf_cd3.of_le (by norm_num)) hfJ
      have hf'_cd : ContDiff ℝ (2 : ℕ) (deriv f) :=
        (hf_cd3.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 3)).deriv' (n := 2)
      exact (contDiff_const.mul (hη'_cd.pow 2)).mul hf'_cd
    have hM'_eq : ∀ y : ℝ, deriv (matchedPiolaDoubleForce 1 S.η fHat) y =
        deriv (matchedPiolaDoubleForce κ S.η f) (α * y) / μ := fun y ↦ by
      rw [hM_fun]
      have hlin : HasDerivAt (fun x : ℝ ↦ α * x) α y := by
        simpa using (hasDerivAt_id' y).const_mul α
      have hcomp : HasDerivAt (fun x ↦ (α / κ) * matchedPiolaDoubleForce κ S.η f (α * x))
          ((α / κ) * (deriv (matchedPiolaDoubleForce κ S.η f) (α * y) * α)) y := by
        simpa only [Function.comp_def] using
          ((hM_cd2.differentiable (by simp) (α * y)).hasDerivAt.comp y hlin).const_mul (α / κ)
      rw [hcomp.deriv]
      have hmul : α / κ * (deriv (matchedPiolaDoubleForce κ S.η f) (α * y) * α) =
          α ^ 2 / κ * deriv (matchedPiolaDoubleForce κ S.η f) (α * y) := by ring
      rw [hmul, hα2]
      field_simp [hκ.ne', hμ.ne']
    have hPM_fun : (fun y ↦ matchedPiolaForce 1 S.η (fun ε ↦ U ε / μ) fHat y -
        deriv (matchedPiolaDoubleForce 1 S.η fHat) y) =
        fun y ↦ (matchedPiolaForce κ S.η U f (α * y) -
          deriv (matchedPiolaDoubleForce κ S.η f) (α * y)) / μ :=
      funext fun y ↦ by rw [hP_eq y, hM'_eq y]; ring
    let T : ℝ → ℝ := fun z ↦
      matchedPiolaForce κ S.η U f z - deriv (matchedPiolaDoubleForce κ S.η f) z
    have hLHS_f : (fun z ↦ 1 + deriv (fun zHat ↦ β * disp (α * zHat)) z) = fHat := rfl
    rw [hPM_fun, deriv_div_const_mul_left T α μ zHat hα_pos.ne' hμ.ne', hLHS_f, hfHat'_eq zHat,
      ← hode (α * zHat), one_mul, mul_pow, Real.sq_sqrt (div_nonneg hρ hμ.le)]
    field_simp [hμ.ne']
    ring
  · intro r; rw [quarticPotential_def, quarticPotential_def]; field_simp [hμ.ne']
  · intro E; rw [greenLowerEnergy_def, greenLowerEnergy_def]; field_simp [hμ.ne']
  · intro L
    rw [henckyLowerEnergy_def, henckyLowerEnergy_def, quarticPotential_def, quarticPotential_def]
    field_simp [hμ.ne']
  · intro hΔ_nn
    set μc := μ - ρ₀ * c ^ 2
    set cHat := c * Real.sqrt (ρ₀ / μ)
    have hμcHat : 1 - 1 * cHat ^ 2 = μc / μ := by
      dsimp only [cHat, μc]
      rw [one_mul, mul_pow, Real.sq_sqrt (div_nonneg hρ hμ.le)]
      field_simp [hμ.ne']
    have hδ_eq : quarticDelta (a / μ) (b / μ) (1 - 1 * cHat ^ 2) =
        quarticDelta a b μc / μ := by
      rw [hμcHat, quarticDelta_def, quarticDelta_def]
      have harg : 4 * (a / μ) ^ 2 / 9 - 2 * (b / μ) * (μc / μ) =
          (4 * a ^ 2 / 9 - 2 * b * μc) / μ ^ 2 := by field_simp [hμ.ne']
      rw [harg, Real.sqrt_div hΔ_nn, Real.sqrt_sq hμ.le]
    have hσ_eq : quarticSign (a / μ) = quarticSign a := by
      simp only [quarticSign_def, div_pos_iff_of_pos_right hμ]
    have hlam_eq : quarticDecayRate (1 - 1 * cHat ^ 2) 1 =
        Real.sqrt (κ / μ) * quarticDecayRate μc κ := by
      rw [hμcHat, quarticDecayRate_def, quarticDecayRate_def, div_one,
        ← Real.sqrt_mul (div_pos hκ hμ).le, mul_comm (κ / μ), div_mul_div_cancel₀ hκ.ne']
    have hamp_eq : quarticAmplitude (1 - 1 * cHat ^ 2) (a / μ) (b / μ) =
        quarticAmplitude μc a b := by
      rw [quarticAmplitude_def, quarticAmplitude_def, hδ_eq, hμcHat, abs_div, abs_of_pos hμ]
      field_simp [hμ.ne']
    refine ⟨hamp_eq, fun zHat ↦ ?_⟩
    rw [quarticProfile_def, quarticProfile_def, hδ_eq, hσ_eq, hlam_eq, hμcHat, abs_div,
      abs_of_pos hμ, sub_zero, sub_zero]
    have hden_eq : 2 * (|a| / μ) / 3 + quarticDelta a b μc / μ *
        Real.cosh (Real.sqrt (κ / μ) * quarticDecayRate μc κ * zHat) =
        (2 * |a| / 3 + quarticDelta a b μc *
          Real.cosh (quarticDecayRate μc κ * (Real.sqrt (κ / μ) * zHat))) / μ := by
      have hmul : Real.sqrt (κ / μ) * quarticDecayRate μc κ * zHat =
          quarticDecayRate μc κ * (Real.sqrt (κ / μ) * zHat) := by ring
      rw [hmul]; ring
    rw [hden_eq]
    field_simp [hμ.ne']

/-- Benchmark parameter verification (Section 4.9): for `|a| = 1`, `b = 2`, `\rho_0 = \mu = 1`,
and any wave speed satisfying `\sqrt{8}/3 < |c| < 1`, the positivity condition `2 a^2 < 9 b \mu`,
the homoclinic speed window `(\mu_c > 0, \delta_c^2 > 0)`, and the uniform amplitude bound
`\widehat{r}_*(c) < 1/3 < e^{-1} < 1` all hold, ensuring admissibility of both the Green–Lagrange
and Hencky explicit solitary waves across the entire speed window. -/
theorem benchmark_parameters_admissible {a c : ℝ} (ha : |a| = 1)
    (hc_lo : Real.sqrt 8 / 3 < |c|) (hc_hi : |c| < 1) :
    2 * a ^ 2 < 9 * (2 : ℝ) * 1 ∧
    0 < 1 - 1 * c ^ 2 ∧
    0 < 4 * a ^ 2 / 9 - 2 * 2 * (1 - 1 * c ^ 2) ∧
    quarticAmplitude (1 - 1 * c ^ 2) a 2 < 1 / 3 ∧
    (1 / 3 : ℝ) < Real.exp (-1) ∧
    Real.exp (-1) < 1 := by
  have ha2 : a ^ 2 = 1 := by rw [← sq_abs a, ha, one_pow]
  have hpos : 2 * a ^ 2 < 9 * (2 : ℝ) * 1 := by rw [ha2]; norm_num
  have hlo_eq : Real.sqrt ((1 - 2 * a ^ 2 / (9 * 2)) / 1) = Real.sqrt 8 / 3 := by
    rw [ha2, show ((1 - 2 * 1 / (9 * 2)) / 1 : ℝ) = 8 / 9 by norm_num,
      Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hwin : 0 < 1 - 1 * c ^ 2 ∧ 0 < 4 * a ^ 2 / 9 - 2 * 2 * (1 - 1 * c ^ 2) := by
    refine (quartic_speed_window_iff (μ := 1) (a := a) (b := 2) (ρ₀ := 1) (c := c)
      (by norm_num) one_pos hpos).mpr ⟨?_, ?_⟩
    · rwa [hlo_eq]
    · simpa using hc_hi
  have hδ : 0 < quarticDelta a 2 (1 - 1 * c ^ 2) := by
    rw [quarticDelta_def]; exact Real.sqrt_pos.mpr hwin.2
  have hden0 : 0 < 2 * |a| / 3 + quarticDelta a 2 (1 - 1 * c ^ 2) := by
    have : (0 : ℝ) ≤ 2 * |a| / 3 := by positivity
    linarith
  have hδ_sq : (quarticDelta a 2 (1 - 1 * c ^ 2)) ^ 2 =
      4 * a ^ 2 / 9 - 2 * 2 * (1 - 1 * c ^ 2) := by
    rw [quarticDelta_def, Real.sq_sqrt hwin.2.le]
  have hamp_alt : quarticAmplitude (1 - 1 * c ^ 2) a 2 =
      (2 * |a| / 3 - quarticDelta a 2 (1 - 1 * c ^ 2)) / 2 := by
    rw [quarticAmplitude_def, div_eq_div_iff hden0.ne' two_ne_zero]
    nlinarith [hδ_sq, sq_abs a]
  have hamp_lt : quarticAmplitude (1 - 1 * c ^ 2) a 2 < 1 / 3 := by
    rw [hamp_alt, ha]; linarith
  have hexp_lo : (1 / 3 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mpr
      (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hexp_hi : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact ⟨hpos, hwin.1, hwin.2, hamp_lt, hexp_lo, hexp_hi⟩

/-- Joint non-vacuity witness for Proposition 1 and all three explicit
solitary-wave families (Green–Lagrange, Hencky, and engineering strain) in both tensile (`a = 1`)
and compressive (`a = -1`) regimes at the benchmark parameters `b = 2, \rho_0 = \mu = \kappa = 1`
and `c = 19 / 20`. -/
theorem benchmark_waves_nonvacuous {a : ℝ} (ha : a = 1 ∨ a = -1) :
    let c : ℝ := 19 / 20
    ∃ (disp_G disp_L disp_E : ℝ → ℝ),
      IsMatchedTravelingSolitaryWave greenLagrangeNormalizedStrain (greenLowerEnergy 1 a 2)
        1 c 1 disp_G ∧
      (¬ ∃ C : ℝ, ∀ z, disp_G z = C) ∧
      (∀ z, 0 < 1 + deriv disp_G z) ∧
      IsMatchedTravelingSolitaryWave henckyNormalizedStrain (henckyLowerEnergy 1 a 2)
        1 c 1 disp_L ∧
      (¬ ∃ C : ℝ, ∀ z, disp_L z = C) ∧
      (∀ z, 0 < 1 + deriv disp_L z) ∧
      IsMatchedTravelingSolitaryWave engineeringNormalizedStrain (quarticPotential 1 a 2)
        1 c 1 disp_E ∧
      (¬ ∃ C : ℝ, ∀ z, disp_E z = C) ∧
      (∀ z, 0 < 1 + deriv disp_E z) := by
  intro c
  have ha_abs : |a| = 1 := by rcases ha with rfl | rfl <;> norm_num
  have hc_lo : Real.sqrt 8 / 3 < |c| := by
    have h89 : Real.sqrt 8 / 3 = Real.sqrt (8 / 9) := by
      rw [Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hc_pos : (0 : ℝ) ≤ c := by norm_num [c]
    rw [h89, abs_of_nonneg hc_pos, ← Real.sqrt_sq hc_pos]
    refine Real.sqrt_lt_sqrt (by norm_num) ?_
    dsimp only [c]; norm_num
  have hc_hi : |c| < 1 := by dsimp only [c]; norm_num
  obtain ⟨-, hμc, hΔ, hamp_lt, hexp_lo, hexp_hi⟩ :=
    benchmark_parameters_admissible ha_abs hc_lo hc_hi
  have hamp_exp : quarticAmplitude (1 - 1 * c ^ 2) a 2 < Real.exp (-1) := lt_trans hamp_lt hexp_lo
  have hamp_one : quarticAmplitude (1 - 1 * c ^ 2) a 2 < 1 := lt_trans hamp_exp hexp_hi
  obtain ⟨-, -, -, hwave_G, -, hnc_G, h1add_G, hFpos_G, -⟩ :=
    greenProfile_solitary_wave (μ := 1) (a := a) (b := 2) (ρ₀ := 1) (c := c) (κG := 1)
      one_pos hμc (by norm_num) hΔ (fun _ ↦ hamp_exp)
  obtain ⟨-, -, -, hwave_L, -, hnc_L, h1add_L, hFpos_L, -⟩ :=
    henckyProfile_solitary_wave (μ := 1) (a := a) (b := 2) (ρ₀ := 1) (c := c) (κL := 1)
      one_pos hμc (by norm_num) hΔ (fun _ ↦ hamp_one)
  obtain ⟨-, -, -, hwave_E, -, hnc_E, h1add_E, hFpos_E, -⟩ :=
    engineeringProfile_solitary_wave (μ := 1) (a := a) (b := 2) (ρ₀ := 1) (c := c) (κH := 1)
      one_pos hμc (by norm_num) hΔ (fun _ ↦ hamp_one)
  refine ⟨_, _, _, hwave_G, hnc_G, fun z ↦ ?_, hwave_L, hnc_L, fun z ↦ ?_,
    hwave_E, hnc_E, fun z ↦ ?_⟩
  · rw [h1add_G z]; exact hFpos_G z
  · rw [h1add_L z]; exact hFpos_L z
  · rw [h1add_E z]; exact hFpos_E z

/-- Joint non-vacuity witness for Proposition 2:
all hypotheses of `proposition_stored_energy_coercivity` (classical `C^4` finite-energy
dynamic solution with positive stretch, the unforced dynamic PDE, finite total mechanical energy
on `[0, 1]`, and whole-line energy conservation `\mathcal{E}(t) = \mathcal{E}_0` proved via
`whole_line_energy_conservation_of_flux_vanish`) are jointly satisfied by the explicit tensile
Hencky solitary wave `U(X, t) = \mathcal{U}(X - ct)` at `c = 19 / 20`, yielding explicit
constants `C > 0` and `M > 0` with `e^{-M} \le 1 + U_X(X, t) \le e^M` on
`\mathbb{R} \times [0, 1]`. -/
theorem coercivity_witness_nonvacuous :
    ∃ (C Mbound : ℝ) (U : ℝ × ℝ → ℝ),
      0 < C ∧ 0 < Mbound ∧
      (∀ (X : ℝ) (t : ℝ), ContDiffAt ℝ (4 : ℕ) U (X, t)) ∧
      (∀ (X : ℝ) (t : ℝ), 0 < 1 + partialF U (X, t)) ∧
      (∃ X t : ℝ, 1 + partialF U (X, t) ≠ 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ X : ℝ,
        let Ft : ℝ → ℝ := fun x ↦ 1 + partialF U (x, t)
        let Ht : ℝ → ℝ := fun x ↦ partialF (partialF U) (x, t)
        let Ψ : ℝ × ℝ → ℝ := fun p ↦ henckyStoredEnergy 1 1 1 2 p.1 p.2
        let P : ℝ → ℝ := fun x ↦ partialF Ψ (Ft x, Ht x)
        let M : ℝ → ℝ := fun x ↦ partialH Ψ (Ft x, Ht x)
        1 * partialH (partialH U) (X, t) = deriv (fun x ↦ P x - deriv M x) X) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        Integrable (fun X : ℝ ↦ 1 / 2 * (partialH U (X, t)) ^ 2 +
          henckyStoredEnergy 1 1 1 2 (1 + partialF U (X, t))
            (partialF (partialF U) (X, t))) volume) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        (∫ X : ℝ, (1 / 2 * (partialH U (X, t)) ^ 2 +
          henckyStoredEnergy 1 1 1 2 (1 + partialF U (X, t))
            (partialF (partialF U) (X, t)))) =
        (∫ X : ℝ, (1 / 2 * (partialH U (X, 0)) ^ 2 +
          henckyStoredEnergy 1 1 1 2 (1 + partialF U (X, 0))
            (partialF (partialF U) (X, 0))))) ∧
      (∀ (X : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
        Real.exp (-Mbound) ≤ 1 + partialF U (X, t) ∧
        1 + partialF U (X, t) ≤ Real.exp Mbound) := by
  let c : ℝ := 19 / 20
  have hc_lo : Real.sqrt 8 / 3 < |c| := by
    have h89 : Real.sqrt 8 / 3 = Real.sqrt (8 / 9) := by
      rw [Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hc_pos : (0 : ℝ) ≤ c := by norm_num [c]
    rw [h89, abs_of_nonneg hc_pos, ← Real.sqrt_sq hc_pos]
    refine Real.sqrt_lt_sqrt (by norm_num) ?_
    dsimp only [c]; norm_num
  have hc_hi : |c| < 1 := by dsimp only [c]; norm_num
  obtain ⟨hpos, hμc, hΔ, hamp_lt, hexp_lo, hexp_hi⟩ :=
    benchmark_parameters_admissible (a := 1) (c := c) (by norm_num) hc_lo hc_hi
  have hamp_one : quarticAmplitude (1 - 1 * c ^ 2) 1 2 < 1 :=
    lt_trans (lt_trans hamp_lt hexp_lo) hexp_hi
  obtain ⟨-, -, -, hwave, hdisp_cd, -, h1add, hF_pos, hηF, -, henergy, -⟩ :=
    henckyProfile_solitary_wave (μ := 1) (a := 1) (b := 2) (ρ₀ := 1) (c := c) (κL := 1)
      one_pos hμc (by norm_num) hΔ (fun _ ↦ hamp_one)
  let S := henckyNormalizedStrain
  let U_L := henckyLowerEnergy 1 1 2
  let F : ℝ → ℝ := henckyStretchProfile (1 - 1 * c ^ 2) 1 2 1 0
  let L : ℝ → ℝ := henckyStrainProfile (1 - 1 * c ^ 2) 1 2 1 0
  let disp : ℝ → ℝ :=
    centeredDisplacementProfile S U_L 1 c 1 (quarticSign 1)
      (quarticSign 1 * (-Real.log (1 - quarticSign 1 * quarticAmplitude (1 - 1 * c ^ 2) 1 2))) 0
  let U : ℝ × ℝ → ℝ := fun p ↦ disp (p.1 - c * p.2)
  have hU_cd_all : ContDiff ℝ (⊤ : ℕ∞) U :=
    hdisp_cd.comp (contDiff_fst.sub (contDiff_const.mul contDiff_snd))
  have hU_cd4 : ∀ X : ℝ, ∀ t ∈ (univ : Set ℝ), ContDiffAt ℝ (4 : ℕ) U (X, t) := fun X t _ ↦
    (hU_cd_all.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F := by
    have hfun : F = fun z ↦ 1 + deriv disp z := funext fun z ↦ (h1add z).symm
    rw [hfun]
    have hdisp'_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv disp) :=
      (hdisp_cd.of_le (by simp)).deriv' (n := (⊤ : ℕ∞))
    exact contDiff_const.add hdisp'_cd
  have hL_cd : ContDiff ℝ (⊤ : ℕ∞) L := by
    have hfun : L = fun z ↦ Real.log (F z) := funext fun z ↦ by
      dsimp only [L, F]; rw [← hηF z, henckyNormalizedStrain_η]
    rw [hfun]
    exact hF_cd.log fun z ↦ (hF_pos z).ne'
  have hpF : ∀ X t : ℝ, partialF U (X, t) = deriv disp (X - c * t) := fun X t ↦ by
    rw [partialF_def]
    exact deriv_comp_sub_const disp (c * t) X
  have h1pF : ∀ X t : ℝ, 1 + partialF U (X, t) = F (X - c * t) := fun X t ↦ by
    rw [hpF X t, h1add]
  have hpFF : ∀ X t : ℝ, partialF (partialF U) (X, t) = deriv F (X - c * t) := fun X t ↦ by
    rw [partialF_def]
    have hfun : (fun x ↦ partialF U (x, t)) = fun x ↦ F (x - c * t) - 1 := funext fun x ↦ by
      rw [hpF x t]; linarith [h1add (x - c * t)]
    rw [hfun, deriv_sub_const]
    exact deriv_comp_sub_const F (c * t) X
  have hpH : ∀ X t : ℝ, partialH U (X, t) = -c * (F (X - c * t) - 1) := fun X t ↦ by
    rw [partialH_def]
    dsimp only [U]
    have hlin : HasDerivAt (fun τ : ℝ ↦ X - c * τ) (-c) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul c).const_sub X
    have hd : HasDerivAt (fun τ : ℝ ↦ disp (X - c * τ)) (deriv disp (X - c * t) * (-c)) t := by
      simpa only [Function.comp_def] using
        ((hdisp_cd.differentiable (by simp) (X - c * t)).hasDerivAt).comp t hlin
    have h1 : deriv disp (X - c * t) = F (X - c * t) - 1 := by
      have := h1add (X - c * t)
      change 1 + deriv disp (X - c * t) = F (X - c * t) at this
      linarith
    rw [hd.deriv, h1]
    ring
  have hpHH : ∀ X t : ℝ,
      partialH (partialH U) (X, t) = iteratedDeriv 2 (fun s ↦ disp (X - c * s)) t :=
    fun X t ↦ by
      rw [partialH_def, iteratedDeriv_succ, iteratedDeriv_one]
      have hfun : (fun τ ↦ partialH U (X, τ)) = deriv (fun s ↦ disp (X - c * s)) :=
        funext fun τ ↦ by rw [partialH_def]
      rw [hfun]
  have hU_L_cd2 : ContDiffOn ℝ (2 : ℕ) U_L S.range :=
    ((henckyLowerEnergy_contDiff 1 1 2).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
  have hdyn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X : ℝ,
      let Ft : ℝ → ℝ := fun x ↦ 1 + partialF U (x, t)
      let Ht : ℝ → ℝ := fun x ↦ partialF (partialF U) (x, t)
      let Ψ : ℝ × ℝ → ℝ := fun p ↦ henckyStoredEnergy 1 1 1 2 p.1 p.2
      let P : ℝ → ℝ := fun x ↦ partialF Ψ (Ft x, Ht x)
      let M : ℝ → ℝ := fun x ↦ partialH Ψ (Ft x, Ht x)
      1 * partialH (partialH U) (X, t) = deriv (fun x ↦ P x - deriv M x) X := by
    intro t _ X Ft Ht Ψ P M
    have hP_eq : ∀ x : ℝ, P x = matchedPiolaForce 1 S.η U_L (fun y ↦ F (y - c * t)) x := fun x ↦ by
      dsimp only [P, Ψ, Ft, Ht]
      rw [partialF_def, h1pF x t, hpFF x t]
      dsimp only
      have hFJ : F (x - c * t) ∈ S.J := by
        rw [henckyNormalizedStrain_J, mem_Ioi]; exact hF_pos _
      have hrel :=
        (matched_constitutive_relations S 1 (H := deriv F (x - c * t)) hFJ hU_L_cd2).1
      rw [show (fun u ↦ henckyStoredEnergy 1 1 1 2 u (deriv F (x - c * t))) =
          fun u ↦ matchedEnergy 1 S.η U_L u (deriv F (x - c * t)) from
        funext fun u ↦ henckyStoredEnergy_def 1 1 1 2 u _, hrel.deriv,
        matchedPiolaForce_def, deriv_comp_sub_const F (c * t) x]
    have hM_fun : M = matchedPiolaDoubleForce 1 S.η (fun y ↦ F (y - c * t)) := funext fun x ↦ by
      dsimp only [M, Ψ, Ft, Ht]
      rw [partialH_def, h1pF x t, hpFF x t]
      dsimp only
      have hFJ : F (x - c * t) ∈ S.J := by
        rw [henckyNormalizedStrain_J, mem_Ioi]; exact hF_pos _
      have hrel :=
        (matched_constitutive_relations S 1 (H := deriv F (x - c * t)) hFJ hU_L_cd2).2
      rw [show (fun v ↦ henckyStoredEnergy 1 1 1 2 (F (x - c * t)) v) =
          fun v ↦ matchedEnergy 1 S.η U_L (F (x - c * t)) v from
        funext fun v ↦ henckyStoredEnergy_def 1 1 1 2 _ v, hrel.deriv,
        matchedPiolaDoubleForce_def, deriv_comp_sub_const F (c * t) x]
    have hPM_fun : (fun x ↦ P x - deriv M x) = fun x ↦
        matchedPiolaForce 1 S.η U_L (fun y ↦ F (y - c * t)) x -
          deriv (matchedPiolaDoubleForce 1 S.η (fun y ↦ F (y - c * t))) x :=
      funext fun x ↦ by rw [hP_eq x, hM_fun]
    rw [hpHH X t, hPM_fun]
    have hwave_copy := hwave
    rw [isMatchedTravelingSolitaryWave_def] at hwave_copy
    rcases hwave_copy with ⟨-, -, hpde, -⟩
    have h1add_fun : (fun y ↦ 1 + deriv (centeredDisplacementProfile henckyNormalizedStrain
        (henckyLowerEnergy 1 1 2) 1 c 1 (quarticSign 1)
        (quarticSign 1 * -Real.log (1 - quarticSign 1 *
          quarticAmplitude (1 - 1 * c ^ 2) 1 2)) 0) (y - c * t)) =
        fun y ↦ F (y - c * t) :=
      funext fun y ↦ h1add (y - c * t)
    dsimp only [S, U_L, disp]
    simpa only [h1add_fun] using hpde X t
  have hE_int : ∀ t ∈ Icc (0 : ℝ) 1,
      Integrable (fun X : ℝ ↦ 1 / 2 * (partialH U (X, t)) ^ 2 +
        henckyStoredEnergy 1 1 1 2 (1 + partialF U (X, t))
          (partialF (partialF U) (X, t))) volume := by
    intro t _
    have hshift : Integrable (fun X : ℝ ↦ 1 * c ^ 2 / 2 * (F (X - c * t) - 1) ^ 2 +
        1 / 2 * (deriv L (X - c * t)) ^ 2 + U_L (L (X - c * t))) volume :=
      henergy.comp_sub_right (c * t)
    refine hshift.congr (Eventually.of_forall fun X ↦ ?_)
    dsimp only
    have hηF' : ∀ z, S.η (F z) = L z := hηF
    rw [hpH X t, h1pF X t, hpFF X t, henckyStoredEnergy_def, matchedEnergy_def, hηF' (X - c * t)]
    have hL'_eq : deriv S.η (F (X - c * t)) * deriv F (X - c * t) = deriv L (X - c * t) := by
      have hFJ : F (X - c * t) ∈ S.J := by
        rw [henckyNormalizedStrain_J, mem_Ioi]; exact hF_pos _
      have hd := (S.hasDerivAt hFJ).comp (X - c * t)
        (hF_cd.differentiable (by simp) (X - c * t)).hasDerivAt
      rw [← hd.deriv]
      exact congrArg (fun f ↦ deriv f (X - c * t)) (funext hηF')
    rw [hL'_eq]
    ring
  have hflux : ∀ ε > 0, ∃ R₀ : ℝ, ∀ X : ℝ, R₀ ≤ |X| → ∀ t ∈ Icc (0 : ℝ) 1,
      let Ft : ℝ → ℝ := fun x ↦ 1 + partialF U (x, t)
      let Ht : ℝ → ℝ := fun x ↦ partialF (partialF U) (x, t)
      let Ψ : ℝ × ℝ → ℝ := fun p ↦ henckyStoredEnergy 1 1 1 2 p.1 p.2
      let P : ℝ → ℝ := fun x ↦ partialF Ψ (Ft x, Ht x)
      let M : ℝ → ℝ := fun x ↦ partialH Ψ (Ft x, Ht x)
      let V : ℝ → ℝ := fun x ↦ partialH U (x, t)
      |(P X - deriv M X) * V X + M X * deriv V X| ≤ ε := by
    obtain ⟨hU0, hU'0, -⟩ := henckyLowerEnergy_reference 1 1 2
    obtain ⟨htension, -, -⟩ := matched_solitary_wave_first_integral_of_pde S hU_L_cd2 hU0 hU'0 hwave
    have hwave_copy := hwave
    rw [isMatchedTravelingSolitaryWave_def] at hwave_copy
    rcases hwave_copy with ⟨-, -, -, hF_lim, hF'_lim, -⟩
    have h1add_fun : (fun z ↦ 1 + deriv disp z) = F := funext h1add
    rw [h1add_fun] at hF_lim hF'_lim
    let Φ : ℝ → ℝ := fun z ↦ -c ^ 3 * (F z - 1) ^ 2 - c * (deriv L z) ^ 2
    have hL'_tend : Tendsto (deriv L) (cocompact ℝ) (𝓝 0) := by
      have hL'_eq : deriv L = fun z ↦ (F z)⁻¹ * deriv F z := funext fun z ↦ by
        have hL_fun : L = fun y ↦ Real.log (F y) := funext fun y ↦ by
          dsimp only [L, F]; rw [← hηF y, henckyNormalizedStrain_η]
        have hd : HasDerivAt (fun y ↦ Real.log (F y)) ((F z)⁻¹ * deriv F z) z := by
          simpa only [Function.comp_def] using (Real.hasDerivAt_log (hF_pos z).ne').comp z
            (hF_cd.differentiable (by simp) z).hasDerivAt
        rw [hL_fun, hd.deriv]
      rw [hL'_eq]
      simpa using (hF_lim.inv₀ one_ne_zero).mul hF'_lim
    have hΦ_tend : Tendsto Φ (cocompact ℝ) (𝓝 0) := by
      dsimp only [Φ]
      have h1 : Tendsto (fun z ↦ -c ^ 3 * (F z - 1) ^ 2) (cocompact ℝ) (𝓝 0) := by
        simpa using ((hF_lim.sub_const 1).pow 2).const_mul (-c ^ 3)
      have h2 : Tendsto (fun z ↦ c * (deriv L z) ^ 2) (cocompact ℝ) (𝓝 0) := by
        simpa using (hL'_tend.pow 2).const_mul c
      simpa using h1.sub h2
    intro ε hε
    have hev : {z : ℝ | |Φ z| < ε} ∈ cocompact ℝ := by
      filter_upwards [hΦ_tend.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε)] with z hz
      exact abs_lt.mpr hz
    rw [Filter.mem_cocompact] at hev
    rcases hev with ⟨K, hK_c, hK_sub⟩
    rcases hK_c.isBounded.subset_closedBall (0 : ℝ) with ⟨R, hR⟩
    refine ⟨max R 0 + |c| + 1, fun X hX t ht ↦ ?_⟩
    dsimp only
    set z : ℝ := X - c * t
    have hz_ge : max R 0 + 1 ≤ |z| := by
      have htri : |X| ≤ |z| + |c * t| := by simpa [z] using abs_add_le (X - c * t) (c * t)
      have hct : |c * t| ≤ |c| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg c) (by rw [abs_of_nonneg ht.1]; exact ht.2)
      linarith
    have hz_notK : z ∉ K := fun hzK ↦ by
      have hle : |z| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hzK
      linarith [le_max_left R 0]
    have hΦz : |Φ z| ≤ ε := (hK_sub hz_notK).le
    have hFJ : F z ∈ S.J := by rw [henckyNormalizedStrain_J, mem_Ioi]; exact hF_pos z
    have hF_shift_cd : ContDiffAt ℝ (2 : ℕ) (fun y ↦ F (y - c * t)) X :=
      ((hF_cd.comp (contDiff_id.sub contDiff_const)).of_le
        (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    have hP_eq : ∀ x : ℝ,
        partialF (fun p ↦ henckyStoredEnergy 1 1 1 2 p.1 p.2)
          (1 + partialF U (x, t), partialF (partialF U) (x, t)) =
          matchedPiolaForce 1 S.η U_L (fun y ↦ F (y - c * t)) x := fun x ↦ by
      rw [partialF_def, h1pF x t, hpFF x t]
      dsimp only
      have hFJx : F (x - c * t) ∈ S.J := by
        rw [henckyNormalizedStrain_J, mem_Ioi]; exact hF_pos _
      have hrel :=
        (matched_constitutive_relations S 1 (H := deriv F (x - c * t)) hFJx hU_L_cd2).1
      rw [show (fun u ↦ henckyStoredEnergy 1 1 1 2 u (deriv F (x - c * t))) =
          fun u ↦ matchedEnergy 1 S.η U_L u (deriv F (x - c * t)) from
        funext fun u ↦ henckyStoredEnergy_def 1 1 1 2 u _, hrel.deriv,
        matchedPiolaForce_def, deriv_comp_sub_const F (c * t) x]
    have hM_fun : (fun x : ℝ ↦
        partialH (fun p ↦ henckyStoredEnergy 1 1 1 2 p.1 p.2)
          (1 + partialF U (x, t), partialF (partialF U) (x, t))) =
        matchedPiolaDoubleForce 1 S.η (fun y ↦ F (y - c * t)) := funext fun x ↦ by
      rw [partialH_def, h1pF x t, hpFF x t]
      dsimp only
      have hFJx : F (x - c * t) ∈ S.J := by
        rw [henckyNormalizedStrain_J, mem_Ioi]; exact hF_pos _
      have hrel :=
        (matched_constitutive_relations S 1 (H := deriv F (x - c * t)) hFJx hU_L_cd2).2
      rw [show (fun v ↦ henckyStoredEnergy 1 1 1 2 (F (x - c * t)) v) =
          fun v ↦ matchedEnergy 1 S.η U_L (F (x - c * t)) v from
        funext fun v ↦ henckyStoredEnergy_def 1 1 1 2 _ v, hrel.deriv,
        matchedPiolaDoubleForce_def, deriv_comp_sub_const F (c * t) x]
    have hPM_val : partialF (fun p ↦ henckyStoredEnergy 1 1 1 2 p.1 p.2)
          (1 + partialF U (X, t), partialF (partialF U) (X, t)) -
        deriv (fun x ↦ partialH (fun p ↦ henckyStoredEnergy 1 1 1 2 p.1 p.2)
          (1 + partialF U (x, t), partialF (partialF U) (x, t))) X =
        1 * c ^ 2 * (F z - 1) := by
      rw [hP_eq X, hM_fun, matched_effective_tension S 1 hF_shift_cd hFJ]
      have h2_eq : iteratedDeriv 2 (fun y ↦ S.η (F (y - c * t))) X =
          iteratedDeriv 2 (fun y ↦ S.η (F y)) z :=
        congrFun
          (iteratedDeriv_comp_sub_const (n := 2) (f := fun w ↦ S.η (F w)) (s := c * t)) X
      rw [h2_eq]
      have htz := htension z
      have h1f : (fun w ↦ 1 + deriv (centeredDisplacementProfile henckyNormalizedStrain
          (henckyLowerEnergy 1 1 2) 1 c 1 (quarticSign 1)
          (quarticSign 1 * -Real.log (1 - quarticSign 1 *
            quarticAmplitude (1 - 1 * c ^ 2) 1 2)) 0) w) = F := h1add_fun
      dsimp only [S, U_L]
      rw [h1f] at htz
      change deriv henckyNormalizedStrain.η (F z) * (deriv (henckyLowerEnergy 1 1 2)
          (henckyNormalizedStrain.η (F z)) -
        1 * iteratedDeriv 2 (fun y ↦ henckyNormalizedStrain.η (F y)) z) = 1 * c ^ 2 * (F z - 1)
      exact htz
    have hV_fun : (fun x ↦ partialH U (x, t)) = fun x ↦ -c * (F (x - c * t) - 1) :=
      funext fun x ↦ hpH x t
    have hV'_val : deriv (fun x ↦ partialH U (x, t)) X = -c * deriv F z := by
      rw [hV_fun, deriv_const_mul_field, deriv_sub_const, deriv_comp_sub_const F (c * t) X]
    have hM_val : matchedPiolaDoubleForce 1 S.η (fun y ↦ F (y - c * t)) X =
        1 * (deriv S.η (F z)) ^ 2 * deriv F z := by
      rw [matchedPiolaDoubleForce_def, deriv_comp_sub_const F (c * t) X]
    have hL'_eq : deriv S.η (F z) * deriv F z = deriv L z := by
      have hd := (S.hasDerivAt hFJ).comp z (hF_cd.differentiable (by simp) z).hasDerivAt
      rw [← hd.deriv]
      exact congrArg (fun f ↦ deriv f z) (funext hηF)
    have hflux_eq :
        (partialF (fun p ↦ henckyStoredEnergy 1 1 1 2 p.1 p.2)
            (1 + partialF U (X, t), partialF (partialF U) (X, t)) -
          deriv (fun x ↦ partialH (fun p ↦ henckyStoredEnergy 1 1 1 2 p.1 p.2)
            (1 + partialF U (x, t), partialF (partialF U) (x, t))) X) *
          partialH U (X, t) +
        partialH (fun p ↦ henckyStoredEnergy 1 1 1 2 p.1 p.2)
            (1 + partialF U (X, t), partialF (partialF U) (X, t)) *
          deriv (fun x ↦ partialH U (x, t)) X = Φ z := by
      rw [hPM_val, congrFun hM_fun X, hM_val, hpH X t, hV'_val]
      calc (1 * c ^ 2 * (F z - 1)) * (-c * (F z - 1)) +
            (1 * (deriv S.η (F z)) ^ 2 * deriv F z) * (-c * deriv F z)
          = -c ^ 3 * (F z - 1) ^ 2 - c * (deriv S.η (F z) * deriv F z) ^ 2 := by ring
        _ = Φ z := by rw [hL'_eq]
    rwa [hflux_eq]
  have hΨ_cd : ∀ X' : ℝ, ∀ t' ∈ (univ : Set ℝ),
      ContDiffAt ℝ (3 : ℕ) (fun p ↦ henckyStoredEnergy 1 1 1 2 p.1 p.2)
        (1 + partialF U (X', t'), partialF (partialF U) (X', t')) := fun X' t' _ ↦
    (contDiffAt_henckyStoredEnergy 1 1 1 2 (by rw [h1pF X' t']; exact hF_pos _)).of_le
      (by norm_num)
  have hE_cons : ∀ t ∈ Icc (0 : ℝ) 1,
      (∫ X : ℝ, (1 / 2 * (partialH U (X, t)) ^ 2 +
        henckyStoredEnergy 1 1 1 2 (1 + partialF U (X, t))
          (partialF (partialF U) (X, t)))) =
      (∫ X : ℝ, (1 / 2 * (partialH U (X, 0)) ^ 2 +
        henckyStoredEnergy 1 1 1 2 (1 + partialF U (X, 0))
          (partialF (partialF U) (X, 0)))) :=
    whole_line_energy_conservation_of_flux_vanish (ρ₀ := 1) (T := 1) zero_le_one
      isOpen_univ (subset_univ _) hU_cd4 hΨ_cd hdyn hE_int hflux
  obtain ⟨C, hC_pos, -, hdyn_coerc⟩ :=
    proposition_stored_energy_coercivity (κL := 1) (μ := 1) (a := 1) (b := 2) (ℓ := 1)
      one_pos (by norm_num) hpos one_pos
  have hbound := hdyn_coerc (ρ₀ := 1) (T := 1) one_pos zero_le_one
    (U := U) (s := univ) isOpen_univ (subset_univ _) hU_cd4
    (fun X t _ ↦ by rw [h1pF X t]; exact hF_pos (X - c * t)) hdyn hE_int hE_cons
  let E₀ : ℝ := ∫ X : ℝ, (1 / 2 * (partialH U (X, 0)) ^ 2 +
    henckyStoredEnergy 1 1 1 2 (1 + partialF U (X, 0)) (partialF (partialF U) (X, 0)))
  let Mbound : ℝ := Real.sqrt (E₀ / (2 * 1 * C))
  have hE₀_pos : 0 < E₀ := by
    let g : ℝ → ℝ := fun X ↦ 1 / 2 * (partialH U (X, 0)) ^ 2 +
      henckyStoredEnergy 1 1 1 2 (1 + partialF U (X, 0)) (partialF (partialF U) (X, 0))
    have hg_int : Integrable g volume := hE_int 0 (left_mem_Icc.mpr zero_le_one)
    have hg_nn : ∀ X : ℝ, 0 ≤ g X := fun X ↦ by
      dsimp only [g]
      have hkin : 0 ≤ 1 / 2 * (partialH U (X, 0)) ^ 2 := by positivity
      have hpot := (henckyStoredEnergy_physical_properties (κL := 1) (μ := 1) (a := 1) (b := 2)
        (F := 1 + partialF U (X, 0)) (H := partialF (partialF U) (X, 0))
        one_pos (by norm_num) hpos (by rw [h1pF X 0]; exact hF_pos _)).1
      linarith
    have hg_cont : Continuous g := by
      have hg_eq : g = fun X ↦ 1 * c ^ 2 / 2 * (F X - 1) ^ 2 + 1 / 2 * (deriv L X) ^ 2 +
          U_L (L X) := funext fun X ↦ by
        dsimp only [g]
        rw [hpH X 0, h1pF X 0, hpFF X 0, mul_zero, sub_zero, henckyStoredEnergy_def,
          matchedEnergy_def, hηF X]
        have hFJ : F X ∈ S.J := by rw [henckyNormalizedStrain_J, mem_Ioi]; exact hF_pos X
        have hd := (S.hasDerivAt hFJ).comp X (hF_cd.differentiable (by simp) X).hasDerivAt
        have hL'_eq : deriv S.η (F X) * deriv F X = deriv L X := by
          rw [← hd.deriv]; exact congrArg (fun f ↦ deriv f X) (funext hηF)
        rw [hL'_eq]; ring
      rw [hg_eq]
      exact ((continuous_const.mul ((hF_cd.continuous.sub continuous_const).pow 2)).add
        (continuous_const.mul ((hL_cd.continuous_deriv (by simp)).pow 2))).add
        ((henckyLowerEnergy_contDiff 1 1 2).continuous.comp hL_cd.continuous)
    have hF0_gt : 1 < F 0 :=
      henckyProfile_admissible_tensile hμc (by norm_num) one_pos hΔ one_pos hamp_one 0
    have hg0_pos : 0 < g 0 := by
      dsimp only [g]
      have hkin : 0 ≤ 1 / 2 * (partialH U (0, 0)) ^ 2 := by positivity
      have hprop := henckyStoredEnergy_physical_properties (κL := 1) (μ := 1) (a := 1) (b := 2)
        (F := 1 + partialF U (0, 0)) (H := partialF (partialF U) (0, 0))
        one_pos (by norm_num) hpos (by rw [h1pF 0 0]; exact hF_pos _)
      have hne0 : henckyStoredEnergy 1 1 1 2 (1 + partialF U (0, 0))
          (partialF (partialF U) (0, 0)) ≠ 0 := by
        rw [ne_eq, hprop.2, h1pF 0 0, mul_zero, sub_zero]
        rintro ⟨h1, -⟩
        linarith
      have hpot_pos := lt_of_le_of_ne hprop.1 hne0.symm
      linarith
    rw [show E₀ = ∫ X : ℝ, g X from rfl, integral_pos_iff_support_of_nonneg hg_nn hg_int]
    rcases Metric.mem_nhds_iff.mp (hg_cont.continuousAt.eventually (Ioi_mem_nhds hg0_pos)) with
      ⟨r, hr, hball⟩
    have hsub : Metric.ball (0 : ℝ) r ⊆ Function.support g := fun x hx ↦ (hball hx).ne'
    have hvol : 0 < volume (Metric.ball (0 : ℝ) r) := by
      rw [Real.volume_ball]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact lt_of_lt_of_le hvol (measure_mono hsub)
  have hMbound_pos : 0 < Mbound := Real.sqrt_pos.mpr (div_pos hE₀_pos (by positivity))
  refine ⟨C, Mbound, U, hC_pos, hMbound_pos, fun X t ↦ hU_cd4 X t trivial,
    fun X t ↦ by rw [h1pF X t]; exact hF_pos (X - c * t),
    ⟨0, 0, by rw [h1pF 0 0, mul_zero, sub_zero]; exact
      (henckyProfile_admissible_tensile hμc (by norm_num) one_pos hΔ one_pos hamp_one 0).ne'⟩,
    hdyn, hE_int, hE_cons, hbound⟩

end Papers.arxiv_2610_36198
