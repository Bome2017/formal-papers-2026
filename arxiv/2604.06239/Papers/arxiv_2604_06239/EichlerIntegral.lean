module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "The Domb Ap'ery-limit and a
   proof of the Ramanujan Machine conjecture Z2", arXiv:2604.06239,
   https://arxiv.org/abs/2604.06239. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06239.EllipticFixedPoint
public import Papers.arxiv_2604_06239.GeneratingSeries
public import Papers.arxiv_2604_06239.LFunctions
public import TauCeti.NumberTheory.ModularForms.EichlerIntegral.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Topology.Connected.Basic
import TauCeti.Analysis.Complex.Periodic
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Weight-$-2$ Eichler Integral $E(\tau)$ and Global Modular Parametrization

Formalizes the weight-$-2$ Eichler integral $E(\tau) = -\sum_{n \ge 1} \frac{a_n}{n^3} q^n$,
the variation-of-constants expression $\Phi(\tau) = -g(\tau)$, and the global modular
identities $A(\tau) = \mathcal{A}(\xi(\tau))$ and $A(\tau) E(\tau) = \mathcal{B}(\xi(\tau))$
from Section 3 of Alex Shvets's paper *"The Domb Apéry-limit and a proof of the Ramanujan Machine
conjecture Z2"* (`arXiv:2604.06239`) under standard Lean axioms.

## Main declarations

- `dombEichler`, `dombEichler_def`, `dombEichler_apply`, `dombEichler_mdifferentiable`,
  `periodic_dombEichler`, `qExpansion_coeff_dombG_eq_dombEisensteinCoeff`,
  `hasSum_dombEichler`, `hasSum_dombEichler_dombEisensteinCoeff`, `qExpansion_coeff_dombEichler`,
  `isZeroAtImInfty_dombEichler`, `iterate_three_normalizedDerivOfComplex_dombEichler`.
- `dombPhi`, `dombPhi_eq_neg_dombG`,
  `iterate_three_normalizedDerivOfComplex_dombEichler_eq_dombPhi`.
- `dombParamDomain`, `isOpen_dombParamDomain`, `isPreconnected_dombParamDomain`,
  `dombParamDomain_subset_preimage`, `exists_im_gt_subset_dombParamDomain`,
  `dombGeodesic_mem_dombParamDomain`.
- `dombA_eq_dombGenSeriesExt`, `dombA_eq_dombGenSeries`,
  `dombA_mul_dombEichler_eq_dombCompanionGenSeriesExt`,
  `dombEichler_eq_dombCompanionGenSeriesExt_div`, `dombEichler_eq_dombCompanionGenSeries_div`.

## Source correspondence

- `domb_apery_lim.tex`, `\eqref{eq:domb-param}` and
  `\eqref{eq:E-def}`:
  `dombA_eq_dombGenSeriesExt`, `dombA_eq_dombGenSeries`,
  `dombEichler_eq_dombCompanionGenSeriesExt_div`, `dombEichler_eq_dombCompanionGenSeries_div`.
- `domb_apery_lim.tex`,
  `\eqref{eq:E-qseries}`, and `\eqref{eq:phi-def}`:
  `dombEichler`, `hasSum_dombEichler_dombEisensteinCoeff`,
  `iterate_three_normalizedDerivOfComplex_dombEichler`, `dombPhi`, `dombPhi_eq_neg_dombG`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2604_06239

open UpperHalfPlane hiding I
open Complex Real Filter ModularForm Derivative TauCeti
open scoped Manifold ModularForm Topology

local notation "𝕢" => Function.Periodic.qParam

/-! ### 1. The Weight-$-2$ Eichler Integral $E(\tau)$ and $D^3 E = \Phi = -g$ -/

section EichlerAndParametrization

/-- Identification of the $q$-expansion coefficients of `dombG` with `dombEisensteinCoeff`. -/
theorem qExpansion_coeff_dombG_eq_dombEisensteinCoeff (n : ℕ) :
    (qExpansion 1 dombG).coeff n = dombEisensteinCoeff n :=
  qExpansion_coeff_dombG n

/-- The weight-$-2$ Eichler integral $E(\tau) = -\sum_{n \ge 1} \frac{a_n}{n^3} q^n$ associated
to `dombG`. -/
def dombEichler (τ : ℍ) : ℂ := -TauCeti.eichlerIntegral 1 3 dombG τ

/-- Function-level unfolding of `dombEichler`. -/
theorem dombEichler_def :
    dombEichler = fun τ : ℍ ↦ -TauCeti.eichlerIntegral 1 3 dombG τ := by rfl

@[simp, grind =] theorem dombEichler_apply (τ : ℍ) :
    dombEichler τ = -TauCeti.eichlerIntegral 1 3 dombG τ := by rfl

/-- `dombEichler` is holomorphic on $\mathbb{H}$. -/
theorem dombEichler_mdifferentiable : MDiff dombEichler :=
  (TauCeti.mdifferentiable_eichlerIntegral one_pos periodic_dombG dombGModularForm.holo'
    (ModularFormClass.bdd_at_infty dombGModularForm) 3).neg

/-- `dombEichler ∘ ofComplex` is $1$-periodic. -/
theorem periodic_dombEichler : Function.Periodic (dombEichler ∘ ofComplex) 1 := fun z ↦
  congrArg Neg.neg (TauCeti.periodic_eichlerIntegral_comp_ofComplex (h := 1) (f := dombG) 3 z)

/-- $q$-series expansion of `dombEichler` in terms of `(qExpansion 1 dombG).coeff`. -/
theorem hasSum_dombEichler (τ : ℍ) :
    HasSum (fun m : ℕ ↦ -(((1 : ℂ) / m) ^ 3 * (qExpansion 1 dombG).coeff m * 𝕢 1 (τ : ℂ) ^ m))
      (dombEichler τ) := by
  simpa [dombEichler_apply] using (TauCeti.hasSum_eichlerIntegral one_pos periodic_dombG
    dombGModularForm.holo' (ModularFormClass.bdd_at_infty dombGModularForm) 3 τ).neg

/-- $q$-series expansion $E(\tau) = -\sum_{m \ge 0} \frac{a_m}{m^3} q^m$ (with $a_0 = 0$) in terms
of `dombEisensteinCoeff`. -/
theorem hasSum_dombEichler_dombEisensteinCoeff (τ : ℍ) :
    HasSum (fun m : ℕ ↦ -(dombEisensteinCoeff m / (m : ℂ) ^ 3 * 𝕢 1 (τ : ℂ) ^ m))
      (dombEichler τ) := by
  refine (hasSum_dombEichler τ).congr_fun fun m ↦ ?_
  rw [qExpansion_coeff_dombG_eq_dombEisensteinCoeff, one_div, inv_pow, div_eq_mul_inv]
  ring

/-- `tsum` representation of `dombEichler`. -/
theorem dombEichler_eq_neg_tsum (τ : ℍ) :
    dombEichler τ =
      -∑' m : ℕ, ((1 : ℂ) / m) ^ 3 * (qExpansion 1 dombG).coeff m * 𝕢 1 (τ : ℂ) ^ m := by
  rw [← tsum_neg, (hasSum_dombEichler τ).tsum_eq]

/-- $q$-expansion coefficients of `dombEichler`:
`(qExpansion 1 dombEichler).coeff m = -(a_m / m^3)`. -/
theorem qExpansion_coeff_dombEichler (m : ℕ) :
    (qExpansion 1 dombEichler).coeff m = -(((1 : ℂ) / m) ^ 3 * (qExpansion 1 dombG).coeff m) := by
  have hfun : dombEichler = (-1 : ℂ) • TauCeti.eichlerIntegral 1 3 dombG := by
    ext τ; simp [dombEichler]
  have han : AnalyticAt ℂ (cuspFunction 1 (TauCeti.eichlerIntegral 1 3 dombG)) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
      (TauCeti.periodic_eichlerIntegral_comp_ofComplex 3)
      (TauCeti.mdifferentiable_eichlerIntegral one_pos periodic_dombG dombGModularForm.holo'
        (ModularFormClass.bdd_at_infty dombGModularForm) 3)
      (TauCeti.isZeroAtImInfty_eichlerIntegral one_pos periodic_dombG dombGModularForm.holo'
        (ModularFormClass.bdd_at_infty dombGModularForm) 2).isBoundedAtImInfty
  rw [hfun, UpperHalfPlane.qExpansion_smul han, PowerSeries.coeff_smul, smul_eq_mul,
    TauCeti.qExpansion_eichlerIntegral_coeff one_pos periodic_dombG dombGModularForm.holo'
      (ModularFormClass.bdd_at_infty dombGModularForm) 3 m]
  push_cast; ring

/-- Vanishing of `dombEichler` at the cusp $i\infty$. -/
theorem isZeroAtImInfty_dombEichler : IsZeroAtImInfty dombEichler :=
  ZeroAtFilter.neg (TauCeti.isZeroAtImInfty_eichlerIntegral one_pos periodic_dombG
    dombGModularForm.holo' (ModularFormClass.bdd_at_infty dombGModularForm) 2)

/-- Limit $E(\tau) \to 0$ as $\mathrm{Im}\,\tau \to \infty$. -/
theorem tendsto_dombEichler_atImInfty : Tendsto dombEichler atImInfty (𝓝 0) :=
  isZeroAtImInfty_dombEichler

/-- Eichler differential equation $D^3 E = -g$ on $\mathbb{H}$. -/
theorem iterate_three_normalizedDerivOfComplex_dombEichler :
    D^[3] dombEichler = -dombG := by
  have hmd : MDiff (TauCeti.eichlerIntegral 1 3 dombG) :=
    TauCeti.mdifferentiable_eichlerIntegral one_pos periodic_dombG dombGModularForm.holo'
      (ModularFormClass.bdd_at_infty dombGModularForm) 3
  have hD3 := TauCeti.iterate_normalizedDerivOfComplex_eichlerIntegral one_pos periodic_dombG
    dombGModularForm.holo' (ModularFormClass.bdd_at_infty dombGModularForm) 2
  have h0 : (qExpansion 1 dombG).coeff 0 = 0 := by simp [qExpansion_coeff_dombG]
  rw [h0] at hD3
  have hD3' : D^[3] (TauCeti.eichlerIntegral 1 3 dombG) = dombG :=
    funext fun τ ↦ by simpa using congrFun hD3 τ
  have hneg : dombEichler = -TauCeti.eichlerIntegral 1 3 dombG := dombEichler_def
  rw [hneg, Derivative.iterate_normalizedDerivOfComplex_neg hmd 3, hD3']

/-- The variation-of-constants rational modular expression
$\Phi(\tau) = \left(\frac{D\xi(\tau)}{\xi(\tau)}\right)^3
\frac{\xi(\tau)}{A(\tau)(1 - 4\xi(\tau))(1 - 16\xi(\tau))}$. -/
def dombPhi (τ : ℍ) : ℂ :=
  (D dombXi τ / dombXi τ) ^ 3 *
    (dombXi τ / (dombA τ * (1 - 4 * dombXi τ) * (1 - 16 * dombXi τ)))

/-- Unfolding formula for `dombPhi`. -/
theorem dombPhi_def (τ : ℍ) :
    dombPhi τ = (D dombXi τ / dombXi τ) ^ 3 *
      (dombXi τ / (dombA τ * (1 - 4 * dombXi τ) * (1 - 16 * dombXi τ))) := by rfl

/-- Away from the singular locus $(1 - 4\xi(\tau))(1 - 16\xi(\tau)) = 0$, the
variation-of-constants expression `dombPhi τ` equals `-dombG τ`. -/
theorem dombPhi_eq_neg_dombG {τ : ℍ}
    (hne : (1 - 4 * dombXi τ) * (1 - 16 * dombXi τ) ≠ 0) :
    dombPhi τ = -dombG τ := by
  have hA : dombA τ ≠ 0 := dombA_ne_zero τ
  have h1 : 1 - 4 * dombXi τ ≠ 0 := left_ne_zero_of_mul hne
  have h2 : 1 - 16 * dombXi τ ≠ 0 := right_ne_zero_of_mul hne
  have hsq := normalizedDerivOfComplex_dombXi_div_sq τ
  have hmul := normalizedDerivOfComplex_dombXi_div_mul_dombA_mul_dombXi τ
  have hpow3 : (D dombXi τ / dombXi τ) ^ 3 =
      (D dombXi τ / dombXi τ) ^ 2 * (D dombXi τ / dombXi τ) := by ring
  rw [dombPhi_def, hpow3, hsq]
  calc dombA τ ^ 2 * (1 - 4 * dombXi τ) * (1 - 16 * dombXi τ) * (D dombXi τ / dombXi τ) *
        (dombXi τ / (dombA τ * (1 - 4 * dombXi τ) * (1 - 16 * dombXi τ)))
      = (D dombXi τ / dombXi τ) * dombA τ * dombXi τ *
          ((dombA τ * (1 - 4 * dombXi τ) * (1 - 16 * dombXi τ)) /
            (dombA τ * (1 - 4 * dombXi τ) * (1 - 16 * dombXi τ))) := by ring
    _ = -dombG τ := by rw [div_self (mul_ne_zero (mul_ne_zero hA h1) h2), mul_one, hmul]

/-- Away from $(1 - 4\xi(\tau))(1 - 16\xi(\tau)) = 0$, $D^3 E(\tau) = \Phi(\tau)$. -/
theorem iterate_three_normalizedDerivOfComplex_dombEichler_eq_dombPhi {τ : ℍ}
    (hne : (1 - 4 * dombXi τ) * (1 - 16 * dombXi τ) ≠ 0) :
    D^[3] dombEichler τ = dombPhi τ := by
  rw [iterate_three_normalizedDerivOfComplex_dombEichler, Pi.neg_apply, (dombPhi_eq_neg_dombG hne)]

/-- Analyticity of `cuspFunction 1 dombEichler` at $q = 0$. -/
theorem analyticAt_cuspFunction_dombEichler : AnalyticAt ℂ (cuspFunction 1 dombEichler) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos periodic_dombEichler
    dombEichler_mdifferentiable isZeroAtImInfty_dombEichler.isBoundedAtImInfty

/-- Evaluation `cuspFunction 1 dombEichler 0 = 0`. -/
@[simp] theorem cuspFunction_dombEichler_zero : cuspFunction 1 dombEichler 0 = 0 := by
  have h := UpperHalfPlane.qExpansion_coeff (h := 1) dombEichler 0
  rw [qExpansion_coeff_dombEichler 0] at h; simpa using h.symm

/-! ### 2. The Connected Parametrization Domain and Global Identities $A = \mathcal{A}(\xi)$,
$AE = \mathcal{B}(\xi)$ -/

private lemma exists_im_gt_dombXi_mem_ball :
    ∃ R : ℝ, 0 < R ∧ ∀ τ : ℍ, R < τ.im → dombXi τ ∈ Metric.ball (0 : ℂ) (1 / 16) := by
  have hev := tendsto_dombXi_atImInfty.eventually
    (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 16))
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap] at hev
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hev
  exact ⟨max R₀ 1, by positivity, fun τ hτ ↦ hR₀ τ.im (le_trans (le_max_left _ _) hτ.le) τ rfl⟩

private noncomputable def dombBaseIm : ℝ := Classical.choose exists_im_gt_dombXi_mem_ball
private lemma dombBaseIm_pos : 0 < dombBaseIm :=
  (Classical.choose_spec exists_im_gt_dombXi_mem_ball).1
private lemma dombXi_mem_ball_of_dombBaseIm_lt {τ : ℍ} (hτ : dombBaseIm < τ.im) :
    dombXi τ ∈ Metric.ball (0 : ℂ) (1 / 16) :=
  (Classical.choose_spec exists_im_gt_dombXi_mem_ball).2 τ hτ

private noncomputable def dombBasePoint : ℍ :=
  ⟨Complex.I * ((dombBaseIm + 1 : ℝ) : ℂ), by simp; linarith [dombBaseIm_pos]⟩

private lemma dombBasePoint_im : dombBasePoint.im = dombBaseIm + 1 := by
  simp [dombBasePoint, UpperHalfPlane.im]

/-- Connected component of $\xi^{-1}(\mathrm{dombSlitDisc})$ containing the cusp $i\infty$. -/
def dombParamDomain : Set ℍ :=
  connectedComponentIn (dombXi ⁻¹' dombSlitDisc) dombBasePoint

/-- `dombParamDomain` is open in $\mathbb{H}$. -/
theorem isOpen_dombParamDomain : IsOpen dombParamDomain :=
  (isOpen_dombSlitDisc.preimage mdifferentiable_dombXi.continuous).connectedComponentIn

/-- `dombParamDomain` is preconnected. -/
theorem isPreconnected_dombParamDomain : IsPreconnected dombParamDomain :=
  isPreconnected_connectedComponentIn

/-- Every $\tau \in \mathrm{dombParamDomain}$ maps into `dombSlitDisc` under `dombXi`. -/
theorem dombParamDomain_subset_preimage : dombParamDomain ⊆ dombXi ⁻¹' dombSlitDisc :=
  connectedComponentIn_subset _ _

private lemma im_gt_mem_dombParamDomain {R : ℝ} (hR : dombBaseIm ≤ R) {τ : ℍ} (hτ : R < τ.im) :
    τ ∈ dombParamDomain := by
  let S : Set ℍ := {u : ℍ | dombBaseIm < u.im}
  have hS_pre : IsPreconnected S := by
    have hC_conv : Convex ℝ {z : ℂ | dombBaseIm < z.im} := by
      intro x hx y hy a b ha hb hab
      change dombBaseIm < (a • x + b • y).im
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      have hx' : dombBaseIm < x.im := hx; have hy' : dombBaseIm < y.im := hy
      have hsum : (a + b) * dombBaseIm = dombBaseIm := by rw [hab, one_mul]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy'
      · have h1 : a * dombBaseIm < a * x.im := mul_lt_mul_of_pos_left hx' ha_pos
        have h2 : b * dombBaseIm ≤ b * y.im := mul_le_mul_of_nonneg_left hy'.le hb
        linarith
    have himg : S = ofComplex '' {z : ℂ | dombBaseIm < z.im} := by
      ext u; simp only [S, Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun hu ↦ ⟨(u : ℂ), hu, ofComplex_apply u⟩, by
        rintro ⟨z, hz, rfl⟩
        simpa [ofComplex_apply_of_im_pos (lt_trans dombBaseIm_pos hz)] using hz⟩
    rw [himg]
    exact hC_conv.isPreconnected.image ofComplex fun z hz ↦
      (UpperHalfPlane.mdifferentiableAt_ofComplex
        (lt_trans dombBaseIm_pos hz)).continuousAt.continuousWithinAt
  have hS_sub : S ⊆ dombXi ⁻¹' dombSlitDisc := fun u hu ↦
    ball_one_div_sixteen_subset_dombSlitDisc (dombXi_mem_ball_of_dombBaseIm_lt hu)
  have hbase : dombBasePoint ∈ S := by
    change dombBaseIm < dombBasePoint.im; rw [dombBasePoint_im]; linarith
  exact hS_pre.subset_connectedComponentIn hbase hS_sub (lt_of_le_of_lt hR hτ)

/-- `dombParamDomain` contains an entire upper half-plane neighborhood `{τ | R < τ.im}` of
$i\infty$. -/
theorem exists_im_gt_subset_dombParamDomain :
    ∃ R : ℝ, 0 < R ∧ ∀ τ : ℍ, R < τ.im → τ ∈ dombParamDomain :=
  ⟨dombBaseIm, dombBaseIm_pos, fun _ hτ ↦ im_gt_mem_dombParamDomain le_rfl hτ⟩

/-- Every geodesic point $\tau(y)$ with $y > 1$ lies in `dombParamDomain`. -/
theorem dombGeodesic_mem_dombParamDomain {y : ℝ} (hy : 1 < y) :
    dombGeodesic y (by positivity) ∈ dombParamDomain := by
  let f : ℝ → ℍ := fun t ↦ if ht : 0 < t then dombGeodesic t ht else dombTauStar
  have hcont : Continuous (fun t : ℝ ↦ (1 / 2 : ℂ) + Complex.I * (t : ℂ) /
      ((2 * Real.sqrt 3 : ℝ) : ℂ)) := by fun_prop
  have hf_cont : ContinuousOn f (Set.Ici y) := by
    rw [UpperHalfPlane.isEmbedding_coe.continuousOn_iff]
    refine hcont.continuousOn.congr fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity : (0 : ℝ) < y) ht
    simp [f, ht_pos, coe_dombGeodesic]
  let S : Set ℍ := f '' Set.Ici y
  have hS_pre : IsPreconnected S := isPreconnected_Ici.image f hf_cont
  have hS_sub : S ⊆ dombXi ⁻¹' dombSlitDisc := by
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity : (0 : ℝ) < y) ht
    simpa [f, ht0] using
      ball_one_div_sixteen_subset_dombSlitDisc (dombXi_dombGeodesic_mem_ball (lt_of_lt_of_le hy ht))
  let t₀ : ℝ := max y (2 * Real.sqrt 3 * (dombBaseIm + 1))
  have ht₀_mem : t₀ ∈ Set.Ici y := le_max_left _ _
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le (by positivity : (0 : ℝ) < y) ht₀_mem
  have ht₀_im : dombBaseIm < (f t₀).im := by
    simp only [f, ht₀_pos, ↓reduceDIte, dombGeodesic_im]
    have hlt : dombBaseIm + 1 ≤ t₀ / (2 * Real.sqrt 3) :=
      (le_div_iff₀ (by positivity)).mpr
        (by linarith [le_max_right y (2 * Real.sqrt 3 * (dombBaseIm + 1))])
    linarith
  have ht₀_in : f t₀ ∈ dombParamDomain := im_gt_mem_dombParamDomain le_rfl ht₀_im
  change dombGeodesic y _ ∈ connectedComponentIn (dombXi ⁻¹' dombSlitDisc) dombBasePoint
  rw [← (connectedComponentIn_eq ht₀_in).symm]
  exact hS_pre.subset_connectedComponentIn ⟨t₀, ht₀_mem, rfl⟩ hS_sub
    ⟨y, le_rfl, by simp [f, show (0 : ℝ) < y by positivity]⟩

private lemma hasDerivAt_ofComplex_of_mdiff {f : ℍ → ℂ} (hf : MDiff f) (τ : ℍ) :
    HasDerivAt (f ∘ ofComplex) ((2 * Real.pi * Complex.I) * D f τ) (τ : ℂ) := by
  have hd := (UpperHalfPlane.mdifferentiableAt_iff.mp (hf τ)).hasDerivAt
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  convert hd using 1; rw [normalizedDerivOfComplex, mul_inv_cancel_left₀ h2piI]

private lemma dombD0_sq_apply (τ : ℍ) :
    dombD0 τ ^ 2 = dombA τ ^ 2 * (1 - 20 * dombXi τ + 64 * dombXi τ ^ 2) := by
  have h1 : dombD0 τ = D dombXi τ / dombXi τ := by
    rw [normalizedDerivOfComplex_dombXi, mul_div_cancel_right₀ _ (dombXi_ne_zero τ)]
  rw [h1, normalizedDerivOfComplex_dombXi_div_sq]; ring

private lemma dombThetaOperator_comp_dombXi_eq {F : ℂ → ℂ} {e : ℍ → ℂ} (he : MDiff e)
    {τ : ℍ} (hJ : dombD0 τ ≠ 0) (hF : AnalyticAt ℂ F (dombXi τ))
    (heq : ∀ᶠ u : ℍ in 𝓝 τ, F (dombXi u) = dombA u * e u) :
    dombThetaOperator F (dombXi τ) =
      (1 - 20 * dombXi τ + 64 * dombXi τ ^ 2) * (dombA τ / dombD0 τ ^ 3) * D^[3] e τ := by
  let c : ℂ := 2 * Real.pi * Complex.I
  have hc0 : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero]
  let J : ℍ → ℂ := ⇑dombD0; have hJ' : J τ ≠ 0 := hJ
  let M : ℍ → ℂ := fun u ↦ (1 / 6 : ℂ) * _root_.EisensteinSeries.E2 u + dombM0 u
  have hM_md : MDiff M := (mdifferentiable_const.mul E2_mdifferentiable).add dombM0.holo'
  have he1_md : MDiff (D e) := normalizedDerivOfComplex_mdifferentiable he
  have he2_md : MDiff (D^[2] e) := Derivative.iterate_normalizedDerivOfComplex_mdifferentiable he 2
  have hDA : ∀ u, D dombA u = M u * dombA u := normalizedDerivOfComplex_dombA
  have hDX : ∀ u, D dombXi u = J u * dombXi u := normalizedDerivOfComplex_dombXi
  have hDJ : ∀ u, D J u = M u * J u - 10 * dombA u ^ 2 * dombXi u +
      64 * dombA u ^ 2 * dombXi u ^ 2 := normalizedDerivOfComplex_dombD0
  have hDM : ∀ u, D M u = (1 / 2 : ℂ) * M u ^ 2 + 4 * dombA u ^ 2 * dombXi u -
      32 * dombA u ^ 2 * dombXi u ^ 2 := normalizedDerivOfComplex_dombLogDeriv
  have hA_at : ∀ u, HasDerivAt (dombA ∘ ofComplex) (c * D dombA u) (u : ℂ) := fun u ↦
    hasDerivAt_ofComplex_of_mdiff mdifferentiable_dombA u
  have hX_at : ∀ u, HasDerivAt (dombXi ∘ ofComplex) (c * D dombXi u) (u : ℂ) := fun u ↦
    hasDerivAt_ofComplex_of_mdiff mdifferentiable_dombXi u
  have hM_at : ∀ u, HasDerivAt (M ∘ ofComplex) (c * D M u) (u : ℂ) := fun u ↦
    hasDerivAt_ofComplex_of_mdiff hM_md u
  have hJ_at : ∀ u, HasDerivAt (J ∘ ofComplex) (c * D J u) (u : ℂ) := fun u ↦
    hasDerivAt_ofComplex_of_mdiff dombD0.holo' u
  have he0_at : ∀ u, HasDerivAt (e ∘ ofComplex) (c * D e u) (u : ℂ) := fun u ↦
    hasDerivAt_ofComplex_of_mdiff he u
  have he1_at : ∀ u, HasDerivAt ((D e) ∘ ofComplex) (c * D^[2] e u) (u : ℂ) := fun u ↦ by
    simpa [Function.iterate_succ_apply', Function.iterate_one] using
      hasDerivAt_ofComplex_of_mdiff he1_md u
  have he2_at : ∀ u, HasDerivAt ((D^[2] e) ∘ ofComplex) (c * D^[3] e u) (u : ℂ) := fun u ↦ by
    simpa [Function.iterate_succ_apply'] using hasDerivAt_ofComplex_of_mdiff he2_md u
  let P : ℍ → ℂ := fun u ↦ (3 / 2 : ℂ) * M u ^ 2 + 4 * dombA u ^ 2 * dombXi u -
    32 * dombA u ^ 2 * dombXi u ^ 2
  let N₁ : ℍ → ℂ := fun u ↦ dombA u * (M u * e u + D e u)
  let DN₁ : ℍ → ℂ := fun u ↦ dombA u * (P u * e u + 2 * M u * D e u + D^[2] e u)
  let N₂ : ℍ → ℂ := fun u ↦ DN₁ u * J u - N₁ u * D J u
  have hN1_at : ∀ u, HasDerivAt (N₁ ∘ ofComplex) (c * DN₁ u) (u : ℂ) := fun u ↦ by
    have hd := (hA_at u).fun_mul (((hM_at u).fun_mul (he0_at u)).fun_add (he1_at u))
    refine hd.congr_deriv ?_
    simp only [Function.comp_apply, ofComplex_apply, DN₁, P, hDA u, hDM u]; ring
  have hchain : ∀ {G : ℂ → ℂ} {h h' : ℍ → ℂ},
      (∀ u, HasDerivAt (h ∘ ofComplex) (c * h' u) (u : ℂ)) →
      AnalyticAt ℂ G (dombXi τ) → (∀ᶠ u : ℍ in 𝓝 τ, G (dombXi u) = h u) →
      ∀ᶠ u : ℍ in 𝓝 τ, thetaDeriv G (dombXi u) = h' u / J u := by
    intro G h h' hh hG huv
    have hcont : ContinuousAt dombXi τ := mdifferentiable_dombXi.continuous.continuousAt
    filter_upwards [hcont.eventually hG.eventually_analyticAt,
      dombD0.holo'.continuous.continuousAt.eventually_ne hJ, eventually_eventually_nhds.mpr huv]
      with u huG huJ huv_u
    change J u ≠ 0 at huJ
    have hGu : HasDerivAt G (deriv G (dombXi u)) ((dombXi ∘ ofComplex) (u : ℂ)) := by
      simpa [ofComplex_apply] using huG.differentiableAt.hasDerivAt
    have hc_deriv : deriv ((fun v ↦ G (dombXi v)) ∘ ofComplex) (u : ℂ) =
        deriv G (dombXi u) * (c * D dombXi u) := (hGu.comp (u : ℂ) (hX_at u)).deriv
    have hev_c : ((fun v ↦ G (dombXi v)) ∘ ofComplex) =ᶠ[𝓝 (u : ℂ)] (h ∘ ofComplex) := by
      have ht : Tendsto ofComplex (𝓝 (u : ℂ)) (𝓝 u) := by
        simpa [ofComplex_apply] using
          (UpperHalfPlane.mdifferentiableAt_ofComplex u.im_pos).continuousAt.tendsto
      exact ht.eventually huv_u
    have heq_d : deriv G (dombXi u) * (c * (J u * dombXi u)) = c * h' u := by
      rw [← hDX u, ← hc_deriv, hev_c.deriv_eq, (hh u).deriv]
    rw [thetaDeriv_apply]
    have heq_d' : deriv G (dombXi u) * (J u * dombXi u) = h' u :=
      mul_left_cancel₀ hc0 (by linear_combination heq_d)
    field_simp [huJ]; linear_combination heq_d'
  have h1_ev : ∀ᶠ u : ℍ in 𝓝 τ, thetaDeriv F (dombXi u) = N₁ u / J u := by
    refine hchain (fun u ↦ ?_) hF heq
    refine ((hA_at u).fun_mul (he0_at u)).congr_deriv ?_
    simp only [Function.comp_apply, ofComplex_apply, N₁, hDA u]; ring
  have h_theta1_an : AnalyticAt ℂ (thetaDeriv F) (dombXi τ) := analyticAt_id.mul hF.deriv
  have h_theta2_an : AnalyticAt ℂ (thetaDeriv^[2] F) (dombXi τ) := by
    rw [Function.iterate_succ_apply']; exact analyticAt_id.mul h_theta1_an.deriv
  have h2_ev : ∀ᶠ u : ℍ in 𝓝 τ, thetaDeriv^[2] F (dombXi u) = N₂ u / J u ^ 3 := by
    have hcont : ContinuousAt dombXi τ := mdifferentiable_dombXi.continuous.continuousAt
    filter_upwards [hcont.eventually h_theta1_an.eventually_analyticAt,
      dombD0.holo'.continuous.continuousAt.eventually_ne hJ,
      eventually_eventually_nhds.mpr h1_ev] with u huG huJ huv_u
    change J u ≠ 0 at huJ
    have hGu : HasDerivAt (thetaDeriv F) (deriv (thetaDeriv F) (dombXi u))
        ((dombXi ∘ ofComplex) (u : ℂ)) := by
      simpa [ofComplex_apply] using huG.differentiableAt.hasDerivAt
    have hc_deriv : deriv ((fun v ↦ thetaDeriv F (dombXi v)) ∘ ofComplex) (u : ℂ) =
        deriv (thetaDeriv F) (dombXi u) * (c * D dombXi u) := (hGu.comp (u : ℂ) (hX_at u)).deriv
    have hdiv_at := (hN1_at u).fun_div (hJ_at u) (by simpa [ofComplex_apply] using huJ)
    have hd_div : deriv ((fun v ↦ N₁ v / J v) ∘ ofComplex) (u : ℂ) =
        (c * DN₁ u * (J ∘ ofComplex) (u : ℂ) -
          (N₁ ∘ ofComplex) (u : ℂ) * (c * D J u)) / (J ∘ ofComplex) (u : ℂ) ^ 2 := hdiv_at.deriv
    have hev_c : ((fun v ↦ thetaDeriv F (dombXi v)) ∘ ofComplex) =ᶠ[𝓝 (u : ℂ)]
        ((fun v ↦ N₁ v / J v) ∘ ofComplex) := by
      have ht : Tendsto ofComplex (𝓝 (u : ℂ)) (𝓝 u) := by
        simpa [ofComplex_apply] using
          (UpperHalfPlane.mdifferentiableAt_ofComplex u.im_pos).continuousAt.tendsto
      exact ht.eventually huv_u
    have heq_d : deriv (thetaDeriv F) (dombXi u) * (c * (J u * dombXi u)) =
        (c * DN₁ u * J u - N₁ u * (c * D J u)) / J u ^ 2 := by
      rw [← hDX u, ← hc_deriv, hev_c.deriv_eq, hd_div]; simp [Function.comp_apply, ofComplex_apply]
    have heq_d' : deriv (thetaDeriv F) (dombXi u) * (J u * dombXi u) = N₂ u / J u ^ 2 := by
      refine mul_left_cancel₀ hc0 ?_; simp only [N₂]; linear_combination heq_d
    rw [Function.iterate_succ_apply', Function.iterate_one, thetaDeriv_apply]
    field_simp [huJ] at heq_d' ⊢; linear_combination heq_d'
  let DP_val : ℂ := 3 * M τ * D M τ +
    (8 * dombA τ * D dombA τ * dombXi τ + 4 * dombA τ ^ 2 * D dombXi τ) -
    (64 * dombA τ * D dombA τ * dombXi τ ^ 2 + 32 * dombA τ ^ 2 * (2 * dombXi τ * D dombXi τ))
  have hP_at : HasDerivAt (P ∘ ofComplex) (c * DP_val) (τ : ℂ) := by
    have hM2 := ((hM_at τ).fun_pow 2).const_mul (3 / 2 : ℂ)
    have hA2 := (hA_at τ).fun_pow 2; have hX2 := (hX_at τ).fun_pow 2
    refine (((hM2.fun_add ((hA2.fun_mul (hX_at τ)).const_mul 4)).fun_sub
      ((hA2.fun_mul hX2).const_mul 32)).congr_of_eventuallyEq (.of_forall fun w ↦ by
      dsimp only [Function.comp_apply, P]; ring)).congr_deriv ?_
    simp only [Function.comp_apply, ofComplex_apply, DP_val]; ring
  let DDN1_val : ℂ := D dombA τ * (P τ * e τ + 2 * M τ * D e τ + D^[2] e τ) +
    dombA τ * (DP_val * e τ + P τ * D e τ + 2 * (D M τ * D e τ + M τ * D^[2] e τ) + D^[3] e τ)
  have hDN1_at : HasDerivAt (DN₁ ∘ ofComplex) (c * DDN1_val) (τ : ℂ) := by
    have hPe := hP_at.fun_mul (he0_at τ)
    have hMde := ((hM_at τ).fun_mul (he1_at τ)).const_mul 2
    refine ((hA_at τ).fun_mul ((hPe.fun_add hMde).fun_add (he2_at τ))).congr_of_eventuallyEq
      (.of_forall fun w ↦ by dsimp only [Function.comp_apply, DN₁]; ring) |>.congr_deriv ?_
    simp only [Function.comp_apply, ofComplex_apply, DDN1_val]; ring
  let DDJ_val : ℂ := D M τ * J τ + M τ * D J τ -
    (20 * dombA τ * D dombA τ * dombXi τ + 10 * dombA τ ^ 2 * D dombXi τ) +
    (128 * dombA τ * D dombA τ * dombXi τ ^ 2 + 64 * dombA τ ^ 2 * (2 * dombXi τ * D dombXi τ))
  have hDJ_at : HasDerivAt ((D J) ∘ ofComplex) (c * DDJ_val) (τ : ℂ) := by
    have hA2 := (hA_at τ).fun_pow 2; have hX2 := (hX_at τ).fun_pow 2
    refine ((((hM_at τ).fun_mul (hJ_at τ)).fun_sub ((hA2.fun_mul (hX_at τ)).const_mul 10)).fun_add
      ((hA2.fun_mul hX2).const_mul 64)).congr_of_eventuallyEq
      (.of_forall fun w ↦ by dsimp only [Function.comp_apply]; rw [hDJ]; ring) |>.congr_deriv ?_
    simp only [Function.comp_apply, ofComplex_apply, DDJ_val]; ring
  let DN2_val : ℂ := DDN1_val * J τ + DN₁ τ * D J τ - (DN₁ τ * D J τ + N₁ τ * DDJ_val)
  have hN2_at : HasDerivAt (N₂ ∘ ofComplex) (c * DN2_val) (τ : ℂ) :=
    ((hDN1_at.fun_mul (hJ_at τ)).fun_sub ((hN1_at τ).fun_mul hDJ_at)).congr_deriv (by
      simp only [Function.comp_apply, ofComplex_apply, DN2_val]; ring)
  have h3_at : thetaDeriv^[3] F (dombXi τ) =
      (DN2_val * J τ - 3 * N₂ τ * D J τ) / J τ ^ 4 / J τ := by
    have hGu : HasDerivAt (thetaDeriv^[2] F) (deriv (thetaDeriv^[2] F) (dombXi τ))
        ((dombXi ∘ ofComplex) (τ : ℂ)) := by
      simpa [ofComplex_apply] using h_theta2_an.differentiableAt.hasDerivAt
    have hc_deriv : deriv ((fun v ↦ thetaDeriv^[2] F (dombXi v)) ∘ ofComplex) (τ : ℂ) =
        deriv (thetaDeriv^[2] F) (dombXi τ) * (c * D dombXi τ) := (hGu.comp (τ : ℂ) (hX_at τ)).deriv
    have hdiv_at := hN2_at.fun_div ((hJ_at τ).fun_pow 3)
      (by simpa [ofComplex_apply] using pow_ne_zero 3 hJ')
    have hd_div : deriv ((fun v ↦ N₂ v / J v ^ 3) ∘ ofComplex) (τ : ℂ) =
        (c * DN2_val * (J ∘ ofComplex) (τ : ℂ) ^ 3 -
          (N₂ ∘ ofComplex) (τ : ℂ) * (↑(3 : ℕ) * (J ∘ ofComplex) (τ : ℂ) ^ (3 - 1) *
            (c * D J τ))) / ((J ∘ ofComplex) (τ : ℂ) ^ 3) ^ 2 := hdiv_at.deriv
    have hev_c : ((fun v ↦ thetaDeriv^[2] F (dombXi v)) ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
        ((fun v ↦ N₂ v / J v ^ 3) ∘ ofComplex) := by
      have ht : Tendsto ofComplex (𝓝 (τ : ℂ)) (𝓝 τ) := by
        simpa [ofComplex_apply] using
          (UpperHalfPlane.mdifferentiableAt_ofComplex τ.im_pos).continuousAt.tendsto
      exact ht.eventually h2_ev
    have heq_d : deriv (thetaDeriv^[2] F) (dombXi τ) * (c * (J τ * dombXi τ)) =
        (c * DN2_val * J τ ^ 3 - N₂ τ * (3 * J τ ^ 2 * (c * D J τ))) / (J τ ^ 3) ^ 2 := by
      rw [← hDX τ, ← hc_deriv, hev_c.deriv_eq, hd_div]; simp [Function.comp_apply, ofComplex_apply]
    have heq_d' : deriv (thetaDeriv^[2] F) (dombXi τ) * (J τ * dombXi τ) =
        (DN2_val * J τ - 3 * N₂ τ * D J τ) / J τ ^ 4 := by
      refine mul_left_cancel₀ hc0 ?_
      calc c * (deriv (thetaDeriv^[2] F) (dombXi τ) * (J τ * dombXi τ))
          = deriv (thetaDeriv^[2] F) (dombXi τ) * (c * (J τ * dombXi τ)) := by ring
        _ = (c * DN2_val * J τ ^ 3 - N₂ τ * (3 * J τ ^ 2 * (c * D J τ))) / (J τ ^ 3) ^ 2 := heq_d
        _ = c * ((DN2_val * J τ - 3 * N₂ τ * D J τ) / J τ ^ 4) := by field_simp [hJ']
    rw [Function.iterate_succ_apply', thetaDeriv_apply]
    field_simp [hJ'] at heq_d' ⊢; linear_combination heq_d'
  change dombThetaOperator F (dombXi τ) =
    (1 - 20 * dombXi τ + 64 * dombXi τ ^ 2) * (dombA τ / J τ ^ 3) * D^[3] e τ
  rw [dombThetaOperator_apply, heq.self_of_nhds, h1_ev.self_of_nhds, h2_ev.self_of_nhds, h3_at]
  have hj2 : J τ ^ 2 = dombA τ ^ 2 * (1 - 20 * dombXi τ + 64 * dombXi τ ^ 2) := dombD0_sq_apply τ
  have hj3 : J τ ^ 3 = J τ * (dombA τ ^ 2 * (1 - 20 * dombXi τ + 64 * dombXi τ ^ 2)) := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, hj2]
  have hj4 : J τ ^ 4 = (dombA τ ^ 2 * (1 - 20 * dombXi τ + 64 * dombXi τ ^ 2)) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hj2]
  have hj5 : J τ ^ 5 = J τ * (dombA τ ^ 2 * (1 - 20 * dombXi τ + 64 * dombXi τ ^ 2)) ^ 2 := by
    rw [show (5 : ℕ) = 1 + 4 by rfl, pow_add, pow_one, hj4]
  simp only [DN2_val, DDN1_val, DDJ_val, DP_val, N₁, N₂, DN₁, P, hDJ τ, hDM τ, hDA τ, hDX τ]
  field_simp [hJ']; ring_nf; simp only [hj5, hj4, hj3, hj2]; ring

private lemma dombA_eq_dombGenSeriesExt_and_companion_large :
    ∃ R : ℝ, dombBaseIm < R ∧ ∀ τ : ℍ, R < τ.im →
      dombGenSeriesExt (dombXi τ) = dombA τ ∧
        dombCompanionGenSeriesExt (dombXi τ) = dombA τ * dombEichler τ := by
  let ψ : ℂ → ℂ := cuspFunction 1 dombXi
  have hψ_diff : HasStrictDerivAt ψ (-1) 0 :=
    (analyticAt_cuspFunction_dombXi.contDiffAt (n := 1)).hasStrictDerivAt
      (by simpa [deriv_cuspFunction_dombXi_zero] using
        analyticAt_cuspFunction_dombXi.differentiableAt.hasDerivAt) one_ne_zero
  have hψ_eq := hψ_diff.hasStrictFDerivAt_equiv (by norm_num : (-1 : ℂ) ≠ 0)
  let H := hψ_eq.toOpenPartialHomeomorph ψ
  let φ : ℂ → ℂ := hψ_diff.localInverse ψ (-1) 0 (by norm_num)
  have hφ_eq_H : φ = H.symm := rfl
  have h0_tgt : (0 : ℂ) ∈ H.target := by
    simpa [H, ψ, cuspFunction_dombXi_zero] using hψ_eq.image_mem_toOpenPartialHomeomorph_target
  have hφ_0 : φ 0 = 0 := by
    simpa [φ, ψ, cuspFunction_dombXi_zero] using hψ_eq.localInverse_apply_image
  obtain ⟨r₁, hr₁_pos, hψ_an⟩ := analyticAt_cuspFunction_dombXi.exists_ball_analyticOnNhd
  obtain ⟨r₂, hr₂_pos, hψ_dne⟩ := Metric.eventually_nhds_iff.mp
    ((analyticAt_cuspFunction_dombXi.deriv).continuousAt.eventually_ne
      (show deriv ψ 0 ≠ 0 by simp [ψ, deriv_cuspFunction_dombXi_zero]))
  have hφ_cont' : Tendsto φ (𝓝 0) (𝓝 0) := by
    convert (H.continuousAt_symm h0_tgt).tendsto using 2; exact hφ_0.symm
  have h1_ev : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ H.target := H.open_target.mem_nhds h0_tgt
  have h2_ev : ∀ᶠ z in 𝓝 (0 : ℂ), φ z ∈ Metric.ball (0 : ℂ) (min r₁ r₂) :=
    hφ_cont' (Metric.ball_mem_nhds 0 (lt_min hr₁_pos hr₂_pos))
  obtain ⟨δ₀, hδ₀_pos, hδ₀_mem⟩ := Metric.eventually_nhds_iff.mp (h1_ev.and h2_ev)
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) δ₀) := fun z hz ↦ by
    have hmem := hδ₀_mem (Metric.mem_ball.mp hz)
    have hψ_at : HasDerivAt ψ (deriv ψ (φ z)) (φ z) :=
      (hψ_an _ (Metric.ball_subset_ball (min_le_left _ _) hmem.2)).differentiableAt.hasDerivAt
    have hd_ne : deriv ψ (φ z) ≠ 0 :=
      hψ_dne (Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hmem.2))
    rw [hφ_eq_H]
    exact (H.hasDerivAt_symm hmem.1 hd_ne hψ_at).differentiableAt.differentiableWithinAt
  have hφ_an : AnalyticAt ℂ φ 0 :=
    (hφ_diff.analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self hδ₀_pos)
  have hψφ_ev : ∀ᶠ z in 𝓝 (0 : ℂ), ψ (φ z) = z := by
    simpa [φ, ψ, cuspFunction_dombXi_zero] using hψ_diff.eventually_right_inverse (by norm_num)
  have hφψ_ev : ∀ᶠ q in 𝓝 (0 : ℂ), φ (ψ q) = q :=
    hψ_diff.eventually_left_inverse (by norm_num)
  let cAE : ℂ → ℂ := cuspFunction 1 (fun τ ↦ dombA τ * dombEichler τ)
  have hAE_per : Function.Periodic ((fun τ ↦ dombA τ * dombEichler τ) ∘ ofComplex) 1 := fun x ↦ by
    change dombA (ofComplex (x + 1)) * dombEichler (ofComplex (x + 1)) =
      dombA (ofComplex x) * dombEichler (ofComplex x)
    rw [show dombA (ofComplex (x + 1)) = dombA (ofComplex x) from periodic_dombA x,
      show dombEichler (ofComplex (x + 1)) = dombEichler (ofComplex x) from periodic_dombEichler x]
  have hAE_zero : IsZeroAtImInfty (fun τ ↦ dombA τ * dombEichler τ) := by
    simpa [IsZeroAtImInfty, ZeroAtFilter] using
      tendsto_dombA_atImInfty.mul tendsto_dombEichler_atImInfty
  have hcAE_an : AnalyticAt ℂ cAE 0 := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
    hAE_per (mdifferentiable_dombA.mul dombEichler_mdifferentiable) hAE_zero.isBoundedAtImInfty
  have hcAE_0 : cAE 0 = 0 := by
    have hmul := UpperHalfPlane.cuspFunction_mul (h := 1)
      analyticAt_cuspFunction_dombA.continuousAt analyticAt_cuspFunction_dombEichler.continuousAt
    rw [show cAE = cuspFunction 1 (dombA * dombEichler) from rfl, hmul]; simp
  let Y : ℂ → ℂ := cuspFunction 1 dombA ∘ φ; let Z : ℂ → ℂ := cAE ∘ φ
  have hA_phi : AnalyticAt ℂ (cuspFunction 1 dombA) (φ 0) := by
    simpa [hφ_0] using analyticAt_cuspFunction_dombA
  have hAE_phi : AnalyticAt ℂ cAE (φ 0) := by simpa [hφ_0] using hcAE_an
  have hY_an : AnalyticAt ℂ Y 0 := hA_phi.comp hφ_an
  have hZ_an : AnalyticAt ℂ Z 0 := hAE_phi.comp hφ_an
  obtain ⟨rY, hrY_pos, hY_ball⟩ := hY_an.exists_ball_analyticOnNhd
  obtain ⟨rZ, hrZ_pos, hZ_ball⟩ := hZ_an.exists_ball_analyticOnNhd
  have hJ_lim : Tendsto (fun τ : ℍ ↦ dombD0 τ) atImInfty (𝓝 1) := by
    have htend (d : ℕ) [NeZero d] :
        Tendsto (fun τ : ℍ ↦ (TauCeti.EisensteinSeries.correctedE2 d τ : ℂ)) atImInfty
          (𝓝 ((1 - d : ℂ))) := by
      let f := TauCeti.EisensteinSeries.correctedE2 d
      have hper := SlashInvariantFormClass.periodic_comp_ofComplex f
        (one_mem_strictPeriods_Gamma0_map d)
      have han := ModularFormClass.analyticAt_cuspFunction_zero f one_pos
        (one_mem_strictPeriods_Gamma0_map d)
      have h0 : cuspFunction 1 (⇑f) 0 = 1 - d := by
        have hq := UpperHalfPlane.qExpansion_coeff (h := 1) (⇑f) 0
        rw [TauCeti.EisensteinSeries.qExpansion_coeff_correctedE2] at hq
        simpa using hq.symm
      rw [← h0]
      exact (han.continuousAt.tendsto.comp
        (UpperHalfPlane.qParam_tendsto_atImInfty one_pos)).congr
        fun τ ↦ UpperHalfPlane.eq_cuspFunction τ one_ne_zero hper
    have hcomb := (((htend 2).neg.add (htend 3)).sub (htend 6)).const_mul (1 / 4 : ℂ)
    have h1 : (1 / 4 : ℂ) * (-((1 : ℂ) - (2 : ℕ)) + ((1 : ℂ) - (3 : ℕ)) -
        ((1 : ℂ) - (6 : ℕ))) = 1 := by norm_num
    rw [h1] at hcomb
    exact hcomb.congr fun τ ↦ by simp only [dombD0_apply, dombC2_apply, dombC3_apply, dombC6_apply]
  obtain ⟨r_q, hr_q_pos, hr_q⟩ := Metric.eventually_nhds_iff.mp hφψ_ev
  have h_large : ∀ᶠ τ : ℍ in atImInfty, dombD0 τ ≠ 0 ∧
      dombXi τ ∈ Metric.ball (0 : ℂ) (min rY rZ) ∧ 𝕢 1 (τ : ℂ) ∈ Metric.ball (0 : ℂ) r_q :=
    (hJ_lim.eventually_ne one_ne_zero).and
      ((tendsto_dombXi_atImInfty.eventually (Metric.ball_mem_nhds 0 (lt_min hrY_pos hrZ_pos))).and
        ((UpperHalfPlane.qParam_tendsto_atImInfty one_pos).eventually
          (Metric.ball_mem_nhds 0 hr_q_pos)))
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap] at h_large
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp h_large
  have hagree_R1 : ∀ τ : ℍ, R₁ < τ.im → dombD0 τ ≠ 0 ∧
      dombXi τ ∈ Metric.ball (0 : ℂ) (min rY rZ) ∧
      Y (dombXi τ) = dombA τ ∧ Z (dombXi τ) = dombA τ * dombEichler τ := fun τ hτ ↦ by
    have hprop := hR₁ τ.im hτ.le τ rfl
    have hφψ_q : φ (ψ (𝕢 1 (τ : ℂ))) = 𝕢 1 (τ : ℂ) := hr_q (Metric.mem_ball.mp hprop.2.2)
    have hψ_q : ψ (𝕢 1 (τ : ℂ)) = dombXi τ :=
      UpperHalfPlane.eq_cuspFunction τ one_ne_zero periodic_dombXi
    refine ⟨hprop.1, hprop.2.1, ?_, ?_⟩
    · simp only [Y, Function.comp_apply, ← hψ_q, hφψ_q]
      exact UpperHalfPlane.eq_cuspFunction τ one_ne_zero periodic_dombA
    · simp only [Z, Function.comp_apply, ← hψ_q, hφψ_q]
      exact UpperHalfPlane.eq_cuspFunction τ one_ne_zero hAE_per
  have hode_R1 : ∀ τ : ℍ, R₁ < τ.im →
      dombThetaOperator Y (dombXi τ) = 0 ∧ dombThetaOperator Z (dombXi τ) = dombXi τ := by
    intro τ hτ
    have hτ' := hagree_R1 τ hτ
    have hU : ∀ᶠ u : ℍ in 𝓝 τ, R₁ < u.im :=
      UpperHalfPlane.continuous_im.continuousAt.eventually (Ioi_mem_nhds hτ)
    have hY_ode := dombThetaOperator_comp_dombXi_eq (e := fun _ ↦ (1 : ℂ))
      mdifferentiable_const hτ'.1
      (hY_ball _ (Metric.ball_subset_ball (min_le_left _ _) hτ'.2.1))
      (hU.mono fun u hu ↦ by simpa using (hagree_R1 u hu).2.2.1)
    have hZ_ode := dombThetaOperator_comp_dombXi_eq dombEichler_mdifferentiable hτ'.1
      (hZ_ball _ (Metric.ball_subset_ball (min_le_right _ _) hτ'.2.1))
      (hU.mono fun u hu ↦ (hagree_R1 u hu).2.2.2)
    have hD3_1 : D^[3] (fun _ : ℍ ↦ (1 : ℂ)) τ = 0 := by
      simp [Derivative.iterate_normalizedDerivOfComplex_const]
    have hD3_E : D^[3] dombEichler τ = -dombG τ := by
      rw [iterate_three_normalizedDerivOfComplex_dombEichler]; rfl
    rw [hD3_1, mul_zero] at hY_ode
    rw [hD3_E, dombG_eq_neg_dombD0_mul_dombA_mul_dombXi] at hZ_ode
    refine ⟨hY_ode, ?_⟩
    rw [hZ_ode]; have hJ0 : dombD0 τ ≠ 0 := hτ'.1; field_simp [hJ0]
    rw [dombD0_sq_apply τ]; ring
  have hode_nhds : (∀ᶠ z in 𝓝 (0 : ℂ), dombThetaOperator Y z = 0) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), dombThetaOperator Z z = z) := by
    have hnorm_ev : ∀ᶠ z in 𝓝 (0 : ℂ), ‖φ z‖ < Real.exp (-2 * Real.pi * (max R₁ 0)) :=
      (hφ_cont'.eventually (Metric.ball_mem_nhds 0 (Real.exp_pos _))).mono fun z hz ↦ by
        simpa using hz
    have hsmall : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        ψ (φ z) = z ∧ ‖φ z‖ < Real.exp (-2 * Real.pi * (max R₁ 0)) :=
      nhdsWithin_le_nhds (hψφ_ev.and hnorm_ev)
    have hne_ode : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        dombThetaOperator Y z = 0 ∧ dombThetaOperator Z z = z := by
      filter_upwards [self_mem_nhdsWithin, hsmall] with z hz0 ⟨hψφ, hnorm⟩
      have hφ_ne : φ z ≠ 0 := fun h0 ↦ hz0 (by rw [← hψφ, h0]; exact cuspFunction_dombXi_zero)
      have hnorm1 : ‖φ z‖ < 1 := hnorm.trans_le (Real.exp_le_one_iff.mpr (by
        have hmax : 0 ≤ max R₁ 0 := le_max_right _ _; nlinarith [Real.pi_pos]))
      let τz : ℍ := ⟨Function.Periodic.invQParam 1 (φ z),
        Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hnorm1 hφ_ne⟩
      have hqτ : 𝕢 1 (τz : ℂ) = φ z := Function.Periodic.qParam_right_inv one_ne_zero hφ_ne
      have him_gt : R₁ < τz.im := by
        have him_max : max R₁ 0 < (τz : ℂ).im := by
          rw [← Function.Periodic.norm_qParam_lt_iff one_pos (max R₁ 0) (τz : ℂ)]
          simpa [hqτ] using hnorm
        exact lt_of_le_of_lt (le_max_left _ _) him_max
      have hXi_τ : dombXi τz = z := by
        rw [← UpperHalfPlane.eq_cuspFunction τz one_ne_zero periodic_dombXi, hqτ]; exact hψφ
      have h := hode_R1 τz him_gt
      rwa [hXi_τ] at h
    exact ⟨eventuallyEq_nhds_of_eventuallyEq_nhdsNE (hne_ode.mono fun _ h ↦ h.1) (by simp),
      eventuallyEq_nhds_of_eventuallyEq_nhdsNE (hne_ode.mono fun _ h ↦ h.2) (by simp)⟩
  have hY_ext : Y =ᶠ[𝓝 (0 : ℂ)] dombGenSeriesExt :=
    (eventuallyEq_dombGenSeries_of_dombThetaOperator hY_an (by simp [Y, hφ_0]) hode_nhds.1).trans
      (Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 16))
        fun z hz ↦ (eqOn_dombGenSeriesExt_ball hz).symm)
  have hZ_ext : Z =ᶠ[𝓝 (0 : ℂ)] dombCompanionGenSeriesExt :=
    (eventuallyEq_dombCompanionGenSeries_of_dombThetaOperator hZ_an
      (by simp [Z, hφ_0, hcAE_0]) hode_nhds.2).trans
      (Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 16))
        fun z hz ↦ (eqOn_dombCompanionGenSeriesExt_ball hz).symm)
  have h_both_ev := tendsto_dombXi_atImInfty.eventually (hY_ext.and hZ_ext)
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap] at h_both_ev
  obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp h_both_ev
  refine ⟨max dombBaseIm (max R₁ R₂) + 1, by linarith [le_max_left dombBaseIm (max R₁ R₂)],
    fun τ hτ ↦ ?_⟩
  have h1 : R₁ < τ.im := lt_of_le_of_lt (le_trans (le_max_left R₁ R₂)
    (le_max_right dombBaseIm (max R₁ R₂))) (by linarith)
  have h2 : R₂ ≤ τ.im := le_trans (le_trans (le_max_right R₁ R₂)
    (le_max_right dombBaseIm (max R₁ R₂))) (by linarith)
  have ha1 := hagree_R1 τ h1
  have ha2 := hR₂ τ.im h2 τ rfl
  exact ⟨ha2.1.symm.trans ha1.2.2.1, ha2.2.symm.trans ha1.2.2.2⟩

private lemma eqOn_dombParamDomain_of_eventually_im {F : ℂ → ℂ} {h : ℍ → ℂ}
    (hF : AnalyticOnNhd ℂ F dombSlitDisc) (hh : MDiff h)
    {R : ℝ} (hR_base : dombBaseIm < R) (hR : ∀ τ : ℍ, R < τ.im → F (dombXi τ) = h τ)
    {τ : ℍ} (hτ : τ ∈ dombParamDomain) : F (dombXi τ) = h τ := by
  let U : Set ℂ := UpperHalfPlane.coe '' dombParamDomain
  have hU_pre : IsPreconnected U :=
    isPreconnected_dombParamDomain.image _ UpperHalfPlane.continuous_coe.continuousOn
  have hF1 : AnalyticOnNhd ℂ (F ∘ (dombXi ∘ ofComplex)) U := by
    rintro z ⟨u, hu, rfl⟩
    have hG : AnalyticAt ℂ F ((dombXi ∘ ofComplex) (u : ℂ)) := by
      simpa [ofComplex_apply] using hF (dombXi u) (dombParamDomain_subset_preimage hu)
    exact hG.comp (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex mdifferentiable_dombXi u.im_pos)
  have hF2 : AnalyticOnNhd ℂ (h ∘ ofComplex) U := by
    rintro z ⟨u, _, rfl⟩
    exact TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hh u.im_pos
  let τ₀ : ℍ := ⟨Complex.I * ((R + 1 : ℝ) : ℂ), by simp; linarith [dombBaseIm_pos, hR_base]⟩
  have hτ₀_im : R < τ₀.im := by simp [τ₀, UpperHalfPlane.im]
  have hτ₀_U : (τ₀ : ℂ) ∈ U := ⟨τ₀, im_gt_mem_dombParamDomain hR_base.le hτ₀_im, rfl⟩
  have hev : (F ∘ (dombXi ∘ ofComplex)) =ᶠ[𝓝 (τ₀ : ℂ)] (h ∘ ofComplex) := by
    have hopen : IsOpen {z : ℂ | R < z.im} := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hopen.mem_nhds hτ₀_im] with z hz
    have hz_pos : 0 < z.im := lt_trans (lt_trans dombBaseIm_pos hR_base) hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz_pos]
    exact hR ⟨z, hz_pos⟩ hz
  simpa [Function.comp_apply, ofComplex_apply] using
    (hF1.eqOn_of_preconnected_of_eventuallyEq hF2 hU_pre hτ₀_U hev) ⟨τ, hτ, rfl⟩

/-- Modular parametrization $\mathcal{A}_{\mathrm{ext}}(\xi(\tau)) = A(\tau)$ throughout
`dombParamDomain`. -/
theorem dombA_eq_dombGenSeriesExt {τ : ℍ} (hτ : τ ∈ dombParamDomain) :
    dombGenSeriesExt (dombXi τ) = dombA τ := by
  obtain ⟨R, hR_base, hR⟩ := dombA_eq_dombGenSeriesExt_and_companion_large
  exact eqOn_dombParamDomain_of_eventually_im analyticOnNhd_dombGenSeriesExt_dombSlitDisc
    mdifferentiable_dombA hR_base (fun u hu ↦ (hR u hu).1) hτ

/-- Power-series modular parametrization $\mathcal{A}(\xi(\tau)) = A(\tau)$ on
`dombParamDomain` whenever $|\xi(\tau)| < \frac{1}{16}$. -/
theorem dombA_eq_dombGenSeries {τ : ℍ} (hτ : τ ∈ dombParamDomain)
    (hball : dombXi τ ∈ Metric.ball (0 : ℂ) (1 / 16)) :
    dombGenSeries (dombXi τ) = dombA τ := by
  rw [← eqOn_dombGenSeriesExt_ball hball]
  exact dombA_eq_dombGenSeriesExt hτ

/-- Companion modular parametrization $\mathcal{B}_{\mathrm{ext}}(\xi(\tau)) = A(\tau) E(\tau)$
throughout `dombParamDomain`. -/
theorem dombA_mul_dombEichler_eq_dombCompanionGenSeriesExt {τ : ℍ} (hτ : τ ∈ dombParamDomain) :
    dombCompanionGenSeriesExt (dombXi τ) = dombA τ * dombEichler τ := by
  obtain ⟨R, hR_base, hR⟩ := dombA_eq_dombGenSeriesExt_and_companion_large
  exact eqOn_dombParamDomain_of_eventually_im analyticOnNhd_dombCompanionGenSeriesExt_dombSlitDisc
    (mdifferentiable_dombA.mul dombEichler_mdifferentiable) hR_base (fun u hu ↦ (hR u hu).2) hτ

/-- Ratio form $E(\tau) = \frac{\mathcal{B}_{\mathrm{ext}}(\xi(\tau))}{A(\tau)}$ throughout
`dombParamDomain`. -/
theorem dombEichler_eq_dombCompanionGenSeriesExt_div {τ : ℍ} (hτ : τ ∈ dombParamDomain) :
    dombEichler τ = dombCompanionGenSeriesExt (dombXi τ) / dombA τ := by
  rw [dombA_mul_dombEichler_eq_dombCompanionGenSeriesExt hτ,
    mul_div_cancel_left₀ _ (dombA_ne_zero τ)]

/-- Power-series ratio form $E(\tau) = \frac{\mathcal{B}(\xi(\tau))}{A(\tau)}$ on `dombParamDomain`
whenever $|\xi(\tau)| < \frac{1}{16}$. -/
theorem dombEichler_eq_dombCompanionGenSeries_div {τ : ℍ} (hτ : τ ∈ dombParamDomain)
    (hball : dombXi τ ∈ Metric.ball (0 : ℂ) (1 / 16)) :
    dombEichler τ = dombCompanionGenSeries (dombXi τ) / dombA τ := by
  rw [← eqOn_dombCompanionGenSeriesExt_ball hball]
  exact dombEichler_eq_dombCompanionGenSeriesExt_div hτ

end EichlerAndParametrization

end Papers.arxiv_2604_06239

end
