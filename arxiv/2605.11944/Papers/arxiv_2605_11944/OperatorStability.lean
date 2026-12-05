module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Debouchage, Xiaozhen Wang, Zhenjie
   Ren, Francois Buet-Golfouse, "Generative Transfer for Entropic Optimal Transport with Unknown
   Costs", arXiv:2605.11944, https://arxiv.org/abs/2605.11944. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2605.11944/README.md.
-/

public import Papers.arxiv_2605_11944.RelativePotentials

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform Doeblin Minorization and Operator Time-Lipschitz Stability

This module formalizes in Lean with standard Lean axioms the uniform Doeblin minorization,
centered `L^∞` contraction, and conditional operator time-Lipschitz stability from Appendix F.2
of `arXiv:2605.11944`:
1. Explicit uniform Doeblin minorization constant `doeblinAlpha` (`doeblin_from_bounds`) and
   centered `L^∞` contraction (`doeblin_centered_linfty`) for `(T_t, S_t)` of
   `eotPositiveCoupling A ht`.
2. Gibbs-kernel difference bound (`tilting_kernel_diff_bound`) and time-Lipschitz operator
   stability `opStabilityConst` / `operator_stability_linfty` for `(T_t, S_t)`.

## Main declarations

- `Papers.«arxiv-2605.11944».doeblinAlpha`, `Papers.«arxiv-2605.11944».doeblin_from_bounds`,
  `Papers.«arxiv-2605.11944».doeblin_centered_linfty`.
- `Papers.«arxiv-2605.11944».tilting_kernel_diff_bound`,
  `Papers.«arxiv-2605.11944».opStabilityConst`,
  `Papers.«arxiv-2605.11944».operator_stability_linfty`.

## Source correspondence

- `main.tex`: Appendix F.2 (`\label{lem:doeblin_from_bounds}`,
  `\label{lem:Doeblin_centered_Linfty}`, `\label{lem:operator_stability_Linfty}`).

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_11944

private lemma abs_exp_sub_one_le (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu)), abs_of_nonneg hu]
    have h2 : (1 - u) * Real.exp u ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-u)] :
        1 - u ≤ Real.exp (-u)) (Real.exp_pos u).le).trans_eq
        (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hu)), neg_sub, abs_of_nonpos hu]
    exact (by linarith [Real.add_one_le_exp u] : 1 - Real.exp u ≤ -u).trans
      (le_mul_of_one_le_right (neg_nonneg.mpr hu) (Real.one_le_exp (neg_nonneg.mpr hu)))

private lemma norm_le_supNormOn_of_bdd {d : ℕ} {Ω : CompactStateSpace d} {h : Euclid d → ℝ}
    {M : ℝ} (hh_bdd : ∀ y ∈ Ω.carrier, |h y| ≤ M) {y : Euclid d} (hy : y ∈ Ω.carrier) :
    |h y| ≤ supNormOn Ω.carrier h := by
  have hbdd : BddAbove ((fun z ↦ ‖h z‖) '' Ω.carrier) :=
    ⟨M, fun _ ⟨z, hz, hr⟩ ↦ hr ▸ by dsimp only; rw [Real.norm_eq_abs]; exact hh_bdd z hz⟩
  rw [← Real.norm_eq_abs]
  exact (le_csSup hbdd ⟨y, hy, rfl⟩).trans_eq (supNormOn_def Ω.carrier h).symm

private lemma setIntegral_sub_eq_op {d : ℕ} (Ω : CompactStateSpace d) {f g : Euclid d → ℝ}
    (hf : Integrable f Ω.vol) (hg : Integrable g Ω.vol) :
    ∫ x in Ω.carrier, (f x - g x) = (∫ x in Ω.carrier, f x) - ∫ x in Ω.carrier, g x := by
  have hsub := integral_sub hf hg
  change (∫ x in Ω.carrier, (f x - g x)) =
      (∫ x in Ω.carrier, f x) - ∫ x in Ω.carrier, g x at hsub
  exact hsub

/-! ### 1. Uniform Doeblin minorization and centered contraction -/

/-- Explicit uniform Doeblin minorization constant
`exp(-C_OT - 2 * relPotSupBound A) / (cμMax A * cνMax A)` from Lemma `lem:doeblin_from_bounds`. -/
def doeblinAlpha {d : ℕ} (A : TransferAssumptions d) : ℝ :=
  Real.exp (-A.ref.C_OT - 2 * relPotSupBound A) / (cμMax A * cνMax A)

/-- Unfolding identity for `doeblinAlpha`. -/
theorem doeblinAlpha_def {d : ℕ} (A : TransferAssumptions d) :
    doeblinAlpha A =
      Real.exp (-A.ref.C_OT - 2 * relPotSupBound A) / (cμMax A * cνMax A) := by rfl

/-- Strict positivity of `doeblinAlpha A`. -/
theorem doeblinAlpha_pos {d : ℕ} (A : TransferAssumptions d) : 0 < doeblinAlpha A := by
  rw [doeblinAlpha_def]
  exact div_pos (Real.exp_pos _) (mul_pos (cμMax_pos A) (cνMax_pos A))

/-- Upper bound `doeblinAlpha A ≤ 1`. -/
theorem doeblinAlpha_le_one {d : ℕ} (A : TransferAssumptions d) : doeblinAlpha A ≤ 1 := by
  rw [doeblinAlpha_def, div_le_one (mul_pos (cμMax_pos A) (cνMax_pos A))]
  have h1 : Real.exp (-A.ref.C_OT - 2 * relPotSupBound A) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := A.ref.hC_OT_nonneg; have := relPotSupBound_nonneg A; linarith)
  have h2 : 1 ≤ cμMax A * cνMax A := by
    rw [cμMax_def, cνMax_def, ← Real.exp_add, Real.one_le_exp_iff]
    have := A.ref.hC_μν_nonneg; have := A.vel.hC_uv_nonneg; linarith
  exact h1.trans h2

/-- Membership `doeblinAlpha A ∈ Set.Ioc 0 1`. -/
theorem doeblinAlpha_mem_Ioc {d : ℕ} (A : TransferAssumptions d) :
    doeblinAlpha A ∈ Set.Ioc (0 : ℝ) 1 := ⟨doeblinAlpha_pos A, doeblinAlpha_le_one A⟩

/-- **Uniform Doeblin minorization** (`lem:doeblin_from_bounds`): for every `t ∈ [0, 1]` and
`x, y ∈ A.Ω.carrier`, the conditional densities of `eotPositiveCoupling A ht` satisfy
`doeblinAlpha A * ν_t(y) ≤ π_t(y | x)` and `doeblinAlpha A * μ_t(x) ≤ π_t(x | y)`. -/
theorem doeblin_from_bounds {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {x y : Euclid d}
    (hx : x ∈ A.Ω.carrier) (hy : y ∈ A.Ω.carrier) :
    doeblinAlpha A * νDensity A t y ≤ condYGivenX (eotPositiveCoupling A ht) x y ∧
      doeblinAlpha A * μDensity A t x ≤ condXGivenY (eotPositiveCoupling A ht) x y := by
  have hreg := (phi_psi_regularity A ht).1
  have hφ_neg : -relPotSupBound A ≤ relPotPhi A t x := by
    have h1 := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
      (continuous_relPotPhi A t).continuousOn hx
    rw [Real.norm_eq_abs] at h1
    have h2 : supNormOn A.Ω.carrier (relPotPhi A t) ≤ relPotSupBound A :=
      le_trans (le_add_of_nonneg_right (supNormOn_nonneg _ _)) hreg
    exact (abs_le.mp (h1.trans h2)).1
  have hψ_neg : -relPotSupBound A ≤ relPotPsi A t y := by
    have h1 := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
      (continuous_relPotPsi A t).continuousOn hy
    rw [Real.norm_eq_abs] at h1
    have h2 : supNormOn A.Ω.carrier (relPotPsi A t) ≤ relPotSupBound A :=
      le_trans (le_add_of_nonneg_left (supNormOn_nonneg _ _)) hreg
    exact (abs_le.mp (h1.trans h2)).1
  have hπ_lo :
      Real.exp (-A.ref.C_OT - 2 * relPotSupBound A) ≤ eotCouplingDensity A t (x, y) := by
    rw [eotCouplingDensity_apply, show -A.ref.C_OT - 2 * relPotSupBound A =
      (-A.ref.C_OT) + (-relPotSupBound A + -relPotSupBound A) by ring, Real.exp_add]
    exact mul_le_mul (A.ref.exp_neg_le_π0_and_le_exp hx hy).1
      (Real.exp_le_exp.mpr (add_le_add hφ_neg hψ_neg))
      (Real.exp_pos _).le (A.ref.π0_pos x hx y hy).le
  have hdbx := density_bounds A ht hx
  have hdby := density_bounds A ht hy
  have hμx_pos : 0 < μDensity A t x := μDensity_pos A t x
  have hνy_pos : 0 < νDensity A t y := νDensity_pos A t y
  have hden_le : μDensity A t x * νDensity A t y ≤ cμMax A * cνMax A :=
    mul_le_mul hdbx.2.1 hdby.2.2.2 hνy_pos.le (cμMax_pos A).le
  have hlow :
      doeblinAlpha A * (μDensity A t x * νDensity A t y) ≤ eotCouplingDensity A t (x, y) := by
    rw [doeblinAlpha_def]
    calc (Real.exp (-A.ref.C_OT - 2 * relPotSupBound A) / (cμMax A * cνMax A)) *
          (μDensity A t x * νDensity A t y)
        ≤ (Real.exp (-A.ref.C_OT - 2 * relPotSupBound A) / (cμMax A * cνMax A)) *
            (cμMax A * cνMax A) :=
          mul_le_mul_of_nonneg_left hden_le (div_nonneg (Real.exp_pos _).le
            (mul_pos (cμMax_pos A) (cνMax_pos A)).le)
      _ = Real.exp (-A.ref.C_OT - 2 * relPotSupBound A) :=
          div_mul_cancel₀ _ (mul_pos (cμMax_pos A) (cνMax_pos A)).ne'
      _ ≤ eotCouplingDensity A t (x, y) := hπ_lo
  refine ⟨?_, ?_⟩
  · rw [condYGivenX_def, eotPositiveCoupling_π, eotPositiveCoupling_μ, le_div_iff₀ hμx_pos]
    linarith [hlow]
  · rw [condXGivenY_def, eotPositiveCoupling_π, eotPositiveCoupling_ν, le_div_iff₀ hνy_pos]
    linarith [hlow]

/-- **`L^∞` contraction of conditional tilting operators** (`lem:Doeblin_centered_Linfty`):
1. `T_t` and `S_t` are non-expansive on `L^∞(Ω)`.
2. `T_t` and `S_t ∘ T_t` contract `ν_t`-centered bounded measurable functions by `1 - α`.
3. `S_t` and `T_t ∘ S_t` contract `μ_t`-centered bounded measurable functions by `1 - α`. -/
theorem doeblin_centered_linfty {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let C := eotPositiveCoupling A ht
    let α := doeblinAlpha A
    (∀ (f : Euclid d → ℝ) (M : ℝ), AEStronglyMeasurable f A.Ω.vol →
      (∀ y ∈ A.Ω.carrier, |f y| ≤ M) →
      supNormOn A.Ω.carrier (tiltingOpT C f) ≤ supNormOn A.Ω.carrier f ∧
      supNormOn A.Ω.carrier (tiltingOpS C f) ≤ supNormOn A.Ω.carrier f) ∧
    (∀ (b : Euclid d → ℝ) (M : ℝ), AEStronglyMeasurable b A.Ω.vol →
      (∀ y ∈ A.Ω.carrier, |b y| ≤ M) →
      (∫ y in A.Ω.carrier, b y * νDensity A t y = 0) →
      supNormOn A.Ω.carrier (tiltingOpT C b) ≤ (1 - α) * supNormOn A.Ω.carrier b ∧
      supNormOn A.Ω.carrier (tiltingOpS C (tiltingOpT C b)) ≤
        (1 - α) * supNormOn A.Ω.carrier b) ∧
    (∀ (a : Euclid d → ℝ) (M : ℝ), AEStronglyMeasurable a A.Ω.vol →
      (∀ x ∈ A.Ω.carrier, |a x| ≤ M) →
      (∫ x in A.Ω.carrier, a x * μDensity A t x = 0) →
      supNormOn A.Ω.carrier (tiltingOpS C a) ≤ (1 - α) * supNormOn A.Ω.carrier a ∧
      supNormOn A.Ω.carrier (tiltingOpT C (tiltingOpS C a)) ≤
        (1 - α) * supNormOn A.Ω.carrier a) := by
  intro C α
  refine ⟨fun f M hfm hfb ↦ ⟨supNormOn_tiltingOpT_le C hfm hfb,
    supNormOn_tiltingOpS_le C hfm hfb⟩,
    fun b M hbm hbb hbc ↦ ?_, fun a M ham hab hac ↦ ?_⟩
  · have hCν : C.ν = νDensity A t := eotPositiveCoupling_ν A ht
    refine supNormOn_tiltingOpT_le_of_minorization C (doeblinAlpha_mem_Ioc A)
      (fun x hx y hy ↦ by
        have h := (doeblin_from_bounds A ht hx hy).1
        rwa [hCν])
      hbm hbb (by rwa [hCν])
  · have hCsymm_ν : C.symm.ν = μDensity A t := eotPositiveCoupling_μ A ht
    refine supNormOn_tiltingOpT_le_of_minorization C.symm (doeblinAlpha_mem_Ioc A)
      (fun y hy x hx ↦ by
        have h := (doeblin_from_bounds A ht hx hy).2
        rw [hCsymm_ν, condYGivenX_def]
        rw [condXGivenY_def] at h
        exact h)
      ham hab (by rwa [hCsymm_ν])

/-! ### 2. Gibbs-kernel difference bound and conditional operator stability -/

/-- Explicit operator stability constant `L_op = L_pot * exp (2 * L_pot)` from Lemma
`lem:operator_stability_Linfty`, depending solely on `relPotTimeLipBound A`. -/
def opStabilityConst {d : ℕ} (A : TransferAssumptions d) : ℝ :=
  relPotTimeLipBound A * Real.exp (2 * relPotTimeLipBound A)

/-- Unfolding identity for `opStabilityConst`. -/
theorem opStabilityConst_def {d : ℕ} (A : TransferAssumptions d) :
    opStabilityConst A = relPotTimeLipBound A * Real.exp (2 * relPotTimeLipBound A) := by rfl

/-- Nonnegativity of `opStabilityConst A`. -/
theorem opStabilityConst_nonneg {d : ℕ} (A : TransferAssumptions d) : 0 ≤ opStabilityConst A := by
  rw [opStabilityConst_def]
  exact mul_nonneg (relPotTimeLipBound_nonneg A) (Real.exp_pos _).le

/-- **Gibbs-normalized kernel expectation sensitivity bound**: if two continuous log-tilts `w₁, w₂`
differ by at most `ε` on `Ω.carrier` relative to a positive continuous kernel `K x`, then the
normalized expectations of any bounded measurable `h` differ by at most
`L_op * supNormOn Ω.carrier h * δ` whenever `2 * ε * exp (2 * ε) ≤ L_op * δ`. -/
theorem tilting_kernel_diff_bound {d : ℕ} (Ω : CompactStateSpace d)
    {K : Euclid d → Euclid d → ℝ} (hK_cont : ∀ x ∈ Ω.carrier, ContinuousOn (K x) Ω.carrier)
    (hK_pos : ∀ x ∈ Ω.carrier, ∀ y ∈ Ω.carrier, 0 < K x y)
    {w₁ w₂ h : Euclid d → ℝ} (hw₁ : Continuous w₁) (hw₂ : Continuous w₂)
    (hh_meas : AEStronglyMeasurable h Ω.vol) {M : ℝ} (hh_bdd : ∀ y ∈ Ω.carrier, |h y| ≤ M)
    {ε L_op δ : ℝ} (hε0 : 0 ≤ ε) (hεw : ∀ y ∈ Ω.carrier, |w₁ y - w₂ y| ≤ ε)
    (hL_bound : 2 * ε * Real.exp (2 * ε) ≤ L_op * δ) {x : Euclid d} (hx : x ∈ Ω.carrier) :
    |(∫ y in Ω.carrier, h y * (K x y * Real.exp (w₁ y) /
        ∫ z in Ω.carrier, K x z * Real.exp (w₁ z))) -
      ∫ y in Ω.carrier, h y * (K x y * Real.exp (w₂ y) /
        ∫ z in Ω.carrier, K x z * Real.exp (w₂ z))| ≤ L_op * supNormOn Ω.carrier h * δ := by
  let Z := fun (w : Euclid d → ℝ) ↦ ∫ z in Ω.carrier, K x z * Real.exp (w z)
  let p := fun (w : Euclid d → ℝ) (y : Euclid d) ↦ K x y * Real.exp (w y) / Z w
  have hZ_cont (w : Euclid d → ℝ) (hw : Continuous w) :
      ContinuousOn (fun z ↦ K x z * Real.exp (w z)) Ω.carrier :=
    (hK_cont x hx).mul (Real.continuous_exp.comp hw).continuousOn
  have hZ_pos (w : Euclid d → ℝ) (hw : Continuous w) : 0 < Z w :=
    integral_pos_of_continuousOn_pos Ω (hZ_cont w hw) fun z hz ↦
      mul_pos (hK_pos x hx z hz) (Real.exp_pos _)
  have hZ₁_pos := hZ_pos w₁ hw₁
  have hZ₂_pos := hZ_pos w₂ hw₂
  have hp_cont (w : Euclid d → ℝ) (hw : Continuous w) : ContinuousOn (p w) Ω.carrier :=
    (hZ_cont w hw).div continuousOn_const fun _ _ ↦ (hZ_pos w hw).ne'
  have hp_pos (w : Euclid d → ℝ) (hw : Continuous w) {y : Euclid d} (hy : y ∈ Ω.carrier) :
      0 < p w y := div_pos (mul_pos (hK_pos x hx y hy) (Real.exp_pos _)) (hZ_pos w hw)
  have hp_mass (w : Euclid d → ℝ) (hw : Continuous w) : ∫ y in Ω.carrier, p w y = 1 := by
    simp only [p, div_eq_mul_inv]
    rw [MeasureTheory.integral_mul_const]
    exact mul_inv_cancel₀ (hZ_pos w hw).ne'
  have hZ_ratio : |Real.log (Z w₁) - Real.log (Z w₂)| ≤ ε := by
    have h12 : Z w₁ ≤ Real.exp ε * Z w₂ := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_mono_on ((hZ_cont w₁ hw₁).integrableOn_compact Ω.isCompact)
        (((hZ_cont w₂ hw₂).integrableOn_compact Ω.isCompact).const_mul _) Ω.measurableSet
        fun z hz ↦ ?_
      have hle : Real.exp (w₁ z) ≤ Real.exp (ε + w₂ z) :=
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hεw z hz)).2])
      rw [Real.exp_add] at hle
      calc K x z * Real.exp (w₁ z) ≤ K x z * (Real.exp ε * Real.exp (w₂ z)) :=
            mul_le_mul_of_nonneg_left hle (hK_pos x hx z hz).le
        _ = Real.exp ε * (K x z * Real.exp (w₂ z)) := by ring
    have h21 : Z w₂ ≤ Real.exp ε * Z w₁ := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_mono_on ((hZ_cont w₂ hw₂).integrableOn_compact Ω.isCompact)
        (((hZ_cont w₁ hw₁).integrableOn_compact Ω.isCompact).const_mul _) Ω.measurableSet
        fun z hz ↦ ?_
      have hle : Real.exp (w₂ z) ≤ Real.exp (ε + w₁ z) :=
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hεw z hz)).1])
      rw [Real.exp_add] at hle
      calc K x z * Real.exp (w₂ z) ≤ K x z * (Real.exp ε * Real.exp (w₁ z)) :=
            mul_le_mul_of_nonneg_left hle (hK_pos x hx z hz).le
        _ = Real.exp ε * (K x z * Real.exp (w₁ z)) := by ring
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h := Real.log_le_log hZ₂_pos h21
      rw [Real.log_mul (Real.exp_pos _).ne' hZ₁_pos.ne', Real.log_exp] at h
      linarith
    · have h := Real.log_le_log hZ₁_pos h12
      rw [Real.log_mul (Real.exp_pos _).ne' hZ₂_pos.ne', Real.log_exp] at h
      linarith
  have hi1 : IntegrableOn (fun y ↦ h y * p w₁ y) Ω.carrier volume :=
    integrable_mul_contOn hh_meas hh_bdd (hp_cont w₁ hw₁)
  have hi2 : IntegrableOn (fun y ↦ h y * p w₂ y) Ω.carrier volume :=
    integrable_mul_contOn hh_meas hh_bdd (hp_cont w₂ hw₂)
  have hdiff_eq : (∫ y in Ω.carrier, h y * p w₁ y) - ∫ y in Ω.carrier, h y * p w₂ y =
      ∫ y in Ω.carrier, h y * (p w₁ y - p w₂ y) := by
    rw [← setIntegral_sub_eq_op Ω hi1 hi2]
    exact setIntegral_congr_fun Ω.measurableSet fun y _ ↦ by ring
  have hsup_nn : 0 ≤ supNormOn Ω.carrier h := supNormOn_nonneg _ _
  have hpt : ∀ y ∈ Ω.carrier,
      |h y * (p w₁ y - p w₂ y)| ≤
        (supNormOn Ω.carrier h * (2 * ε * Real.exp (2 * ε))) * p w₂ y :=
    fun y hy ↦ by
      set u := (w₁ y - w₂ y) - (Real.log (Z w₁) - Real.log (Z w₂))
      have hfac : p w₁ y - p w₂ y = p w₂ y * (Real.exp u - 1) := by
        have heu : Real.exp u = (Real.exp (w₁ y) / Real.exp (w₂ y)) * (Z w₂ / Z w₁) := by
          dsimp [u]; rw [Real.exp_sub, Real.exp_sub, Real.exp_sub,
            Real.exp_log hZ₁_pos, Real.exp_log hZ₂_pos]
          field_simp [hZ₁_pos.ne', hZ₂_pos.ne']
        have hquo : Real.exp (w₁ y) / Z w₁ - Real.exp (w₂ y) / Z w₂ =
            (Real.exp (w₂ y) / Z w₂) * (Real.exp u - 1) := by
          rw [heu, mul_sub, mul_one]; field_simp [hZ₁_pos.ne', hZ₂_pos.ne']
        dsimp only [p]; rw [mul_div_assoc, mul_div_assoc, ← mul_sub, hquo]; ring
      have hu : |u| ≤ 2 * ε := (abs_sub _ _).trans ((add_le_add (hεw y hy) hZ_ratio).trans_eq
        (by ring))
      have hexpu : |Real.exp u - 1| ≤ 2 * ε * Real.exp (2 * ε) :=
        (abs_exp_sub_one_le u).trans (mul_le_mul hu (Real.exp_le_exp.mpr hu)
          (Real.exp_pos _).le (by positivity))
      rw [hfac, abs_mul, abs_mul, abs_of_pos (hp_pos w₂ hw₂ hy)]
      calc |h y| * (p w₂ y * |Real.exp u - 1|)
          ≤ supNormOn Ω.carrier h * (p w₂ y * (2 * ε * Real.exp (2 * ε))) :=
            mul_le_mul (norm_le_supNormOn_of_bdd hh_bdd hy)
              (mul_le_mul_of_nonneg_left hexpu (hp_pos w₂ hw₂ hy).le)
              (mul_nonneg (hp_pos w₂ hw₂ hy).le (abs_nonneg _)) hsup_nn
        _ = (supNormOn Ω.carrier h * (2 * ε * Real.exp (2 * ε))) * p w₂ y := by ring
  have hi_diff : IntegrableOn (fun y ↦ h y * (p w₁ y - p w₂ y)) Ω.carrier volume := by
    have heq : (fun y ↦ h y * (p w₁ y - p w₂ y)) = fun y ↦ h y * p w₁ y - h y * p w₂ y := by
      ext y; ring
    rw [heq]; exact hi1.sub hi2
  change |(∫ y in Ω.carrier, h y * p w₁ y) - ∫ y in Ω.carrier, h y * p w₂ y| ≤
    L_op * supNormOn Ω.carrier h * δ
  rw [hdiff_eq]
  calc |∫ y in Ω.carrier, h y * (p w₁ y - p w₂ y)|
      ≤ ∫ y in Ω.carrier, |h y * (p w₁ y - p w₂ y)| := abs_integral_le_integral_abs
    _ ≤ ∫ y in Ω.carrier, (supNormOn Ω.carrier h * (2 * ε * Real.exp (2 * ε))) * p w₂ y :=
        setIntegral_mono_on hi_diff.abs
          ((hp_cont w₂ hw₂).integrableOn_compact Ω.isCompact |>.const_mul _) Ω.measurableSet hpt
    _ = supNormOn Ω.carrier h * (2 * ε * Real.exp (2 * ε)) := by
        rw [MeasureTheory.integral_const_mul, hp_mass w₂ hw₂, mul_one]
    _ ≤ supNormOn Ω.carrier h * (L_op * δ) :=
        mul_le_mul_of_nonneg_left hL_bound hsup_nn
    _ = L_op * supNormOn Ω.carrier h * δ := by ring

/-- **Time-Lipschitz stability of conditional operators** (`lem:operator_stability_Linfty`): for any
bounded measurable `h` on `A.Ω.carrier` and all `r, t ∈ [0, 1]`,
`supNormOn A.Ω.carrier (T_r h - T_t h) ≤ opStabilityConst A * supNormOn A.Ω.carrier h * |r - t|`
and
`supNormOn A.Ω.carrier (S_r h - S_t h) ≤ opStabilityConst A * supNormOn A.Ω.carrier h * |r - t|`.
-/
theorem operator_stability_linfty {d : ℕ} (A : TransferAssumptions d) {r t : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) {h : Euclid d → ℝ}
    (hh_meas : AEStronglyMeasurable h A.Ω.vol)
    {M : ℝ} (hh_bdd : ∀ y ∈ A.Ω.carrier, |h y| ≤ M) :
    supNormOn A.Ω.carrier (fun x ↦ tiltingOpT (eotPositiveCoupling A hr) h x -
        tiltingOpT (eotPositiveCoupling A ht) h x) ≤
        opStabilityConst A * supNormOn A.Ω.carrier h * |r - t| ∧
      supNormOn A.Ω.carrier (fun y ↦ tiltingOpS (eotPositiveCoupling A hr) h y -
        tiltingOpS (eotPositiveCoupling A ht) h y) ≤
        opStabilityConst A * supNormOn A.Ω.carrier h * |r - t| := by
  have hL0 := relPotTimeLipBound_nonneg A
  have hLop0 := opStabilityConst_nonneg A
  have hrt1 : |r - t| ≤ 1 := abs_le.mpr ⟨by linarith [hr.1, ht.2], by linarith [hr.2, ht.1]⟩
  set ε : ℝ := (relPotTimeLipBound A / 2) * |r - t|
  have hε0 : 0 ≤ ε := by positivity
  have h2ε_eq : 2 * ε = relPotTimeLipBound A * |r - t| := by dsimp [ε]; ring
  have h2ε_le : 2 * ε ≤ 2 * relPotTimeLipBound A := by
    rw [h2ε_eq]
    exact (mul_le_of_le_one_right hL0 hrt1).trans (by linarith)
  have hL_bound : 2 * ε * Real.exp (2 * ε) ≤ opStabilityConst A * |r - t| := by
    rw [opStabilityConst_def, h2ε_eq]
    calc (relPotTimeLipBound A * |r - t|) * Real.exp (relPotTimeLipBound A * |r - t|)
        ≤ (relPotTimeLipBound A * |r - t|) * Real.exp (2 * relPotTimeLipBound A) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by rw [← h2ε_eq]; exact h2ε_le)) (by positivity)
      _ = relPotTimeLipBound A * Real.exp (2 * relPotTimeLipBound A) * |r - t| := by ring
  have hbound_nn : 0 ≤ opStabilityConst A * supNormOn A.Ω.carrier h * |r - t| :=
    mul_nonneg (mul_nonneg hLop0 (supNormOn_nonneg _ _)) (abs_nonneg _)
  have hφ_err : ∀ x ∈ A.Ω.carrier, |relPotPhi A r x - relPotPhi A t x| ≤ ε := fun x hx ↦ by
    have hnm := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
      ((continuous_relPotPhi A r).sub (continuous_relPotPhi A t)).continuousOn hx
    rw [Real.norm_eq_abs] at hnm
    exact hnm.trans (pot_lip_time_linfty A r t).1
  have hψ_err : ∀ y ∈ A.Ω.carrier, |relPotPsi A r y - relPotPsi A t y| ≤ ε := fun y hy ↦ by
    have hnm := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
      ((continuous_relPotPsi A r).sub (continuous_relPotPsi A t)).continuousOn hy
    rw [Real.norm_eq_abs] at hnm
    exact hnm.trans (pot_lip_time_linfty A r t).2.1
  have hT_cond (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) {x : Euclid d} (hx : x ∈ A.Ω.carrier)
      {y : Euclid d} (hy : y ∈ A.Ω.carrier) :
      condYGivenX (eotPositiveCoupling A hs) x y =
        A.ref.π0Density (x, y) * Real.exp (relPotPsi A s y) /
          ∫ z in A.Ω.carrier, A.ref.π0Density (x, z) * Real.exp (relPotPsi A s z) := by
    rw [condYGivenX_def, eotPositiveCoupling_π, eotPositiveCoupling_μ,
      ← eotCouplingDensity_marginal_fst A hs hx]
    have hI : ∫ z in A.Ω.carrier, eotCouplingDensity A s (x, z) =
        Real.exp (relPotPhi A s x) *
          ∫ z in A.Ω.carrier, A.ref.π0Density (x, z) * Real.exp (relPotPsi A s z) := by
      rw [← MeasureTheory.integral_const_mul]
      exact setIntegral_congr_fun A.Ω.measurableSet fun z _ ↦ by
        rw [eotCouplingDensity_apply, Real.exp_add]; ring
    rw [eotCouplingDensity_apply, hI, Real.exp_add]
    have hexp_ne : Real.exp (relPotPhi A s x) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hexp_ne]
  have hS_cond (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) {y : Euclid d} (hy : y ∈ A.Ω.carrier)
      {x : Euclid d} (hx : x ∈ A.Ω.carrier) :
      condXGivenY (eotPositiveCoupling A hs) x y =
        A.ref.π0Density (x, y) * Real.exp (relPotPhi A s x) /
          ∫ z in A.Ω.carrier, A.ref.π0Density (z, y) * Real.exp (relPotPhi A s z) := by
    rw [condXGivenY_def, eotPositiveCoupling_π, eotPositiveCoupling_ν,
      ← eotCouplingDensity_marginal_snd A hs hy]
    have hI : ∫ z in A.Ω.carrier, eotCouplingDensity A s (z, y) =
        Real.exp (relPotPsi A s y) *
          ∫ z in A.Ω.carrier, A.ref.π0Density (z, y) * Real.exp (relPotPhi A s z) := by
      rw [← MeasureTheory.integral_const_mul]
      exact setIntegral_congr_fun A.Ω.measurableSet fun z _ ↦ by
        rw [eotCouplingDensity_apply, Real.exp_add]; ring
    rw [eotCouplingDensity_apply, hI, Real.exp_add]
    have hexp_ne : Real.exp (relPotPsi A s y) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hexp_ne]
  refine ⟨supNormOn_le_of_forall_le hbound_nn fun x hx ↦ ?_,
    supNormOn_le_of_forall_le hbound_nn fun y hy ↦ ?_⟩
  · rw [Real.norm_eq_abs]
    have hk := tilting_kernel_diff_bound A.Ω (K := fun u v ↦ A.ref.π0Density (u, v))
      (fun u hu ↦ A.ref.continuousOn_π0.comp
        (continuousOn_const.prodMk continuousOn_id) fun _ hv ↦ ⟨hu, hv⟩)
      A.ref.π0_pos (continuous_relPotPsi A r) (continuous_relPotPsi A t) hh_meas hh_bdd
      hε0 hψ_err hL_bound hx
    have heqr : tiltingOpT (eotPositiveCoupling A hr) h x =
        ∫ y in A.Ω.carrier, h y * (A.ref.π0Density (x, y) * Real.exp (relPotPsi A r y) /
          ∫ z in A.Ω.carrier, A.ref.π0Density (x, z) * Real.exp (relPotPsi A r z)) := by
      rw [tiltingOpT_def]
      exact setIntegral_congr_fun A.Ω.measurableSet fun y hy ↦ by rw [hT_cond r hr hx hy]
    have heqt : tiltingOpT (eotPositiveCoupling A ht) h x =
        ∫ y in A.Ω.carrier, h y * (A.ref.π0Density (x, y) * Real.exp (relPotPsi A t y) /
          ∫ z in A.Ω.carrier, A.ref.π0Density (x, z) * Real.exp (relPotPsi A t z)) := by
      rw [tiltingOpT_def]
      exact setIntegral_congr_fun A.Ω.measurableSet fun y hy ↦ by rw [hT_cond t ht hx hy]
    rw [heqr, heqt]; exact hk
  · rw [Real.norm_eq_abs]
    have hk := tilting_kernel_diff_bound A.Ω (K := fun v u ↦ A.ref.π0Density (u, v))
      (fun v hv ↦ A.ref.continuousOn_π0.comp
        (continuousOn_id.prodMk continuousOn_const) fun _ hu ↦ ⟨hu, hv⟩)
      (fun v hv u hu ↦ A.ref.π0_pos u hu v hv)
      (continuous_relPotPhi A r) (continuous_relPotPhi A t) hh_meas hh_bdd
      hε0 hφ_err hL_bound hy
    have heqr : tiltingOpS (eotPositiveCoupling A hr) h y =
        ∫ x in A.Ω.carrier, h x * (A.ref.π0Density (x, y) * Real.exp (relPotPhi A r x) /
          ∫ z in A.Ω.carrier, A.ref.π0Density (z, y) * Real.exp (relPotPhi A r z)) := by
      rw [tiltingOpS_def]
      exact setIntegral_congr_fun A.Ω.measurableSet fun x hx ↦ by rw [hS_cond r hr hy hx]
    have heqt : tiltingOpS (eotPositiveCoupling A ht) h y =
        ∫ x in A.Ω.carrier, h x * (A.ref.π0Density (x, y) * Real.exp (relPotPhi A t x) /
          ∫ z in A.Ω.carrier, A.ref.π0Density (z, y) * Real.exp (relPotPhi A t z)) := by
      rw [tiltingOpS_def]
      exact setIntegral_congr_fun A.Ω.measurableSet fun x hx ↦ by rw [hS_cond t ht hy hx]
    rw [heqr, heqt]; exact hk

end Papers.arxiv_2605_11944
