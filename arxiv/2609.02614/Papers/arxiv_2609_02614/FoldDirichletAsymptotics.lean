module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Valerio Lucarini,
   "Ruelle--Pollicott Theory for Metastable Systems: A Unified Framework for Tipping
   Transitions", arXiv:2609.02614 (v1), https://arxiv.org/abs/2609.02614. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02614.FoldDirichletBridge

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# 1D Fold Principal Dirichlet Eigenvalue--Kramers Asymptotics

Continuation of `FoldDirichletBridge` for Section 7 (`\label{sec:1D_fold_example}`, Eq. 126b,
`\label{eq:fold_killed_eigenvalue_kramers}`) of Chekroun and Lucarini (`arXiv:2609.02614v1`):

1. `dirichlet_eigenvalue_picone_le`: unconditional Picone upper bound on any nonnegative $C^2$
   Dirichlet eigenvalue on $(-\infty, b]$.
2. Potential growth bounds near `leftWell ε` and in the left tail $(-\infty, -2]$.
3. `dirichlet_eigenvalue_isEquivalent_fellerEscapeRate` and
   `dirichlet_eigenvalue_saddlePoint_isEquivalent` (Eq. 126b): asymptotic equivalence of the
   principal Dirichlet eigenvalue $\kappa(\sigma) = -\lambda_0^D(\epsilon)$ with
   `foldFellerEscapeRate` and
   $2 \Gamma_\pm(\epsilon) \exp(-\Delta\mathcal{V}_\pm(\epsilon)/\sigma^2)$ as $\sigma \to 0^+$.

All statements and proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section
open Asymptotics Filter MeasureTheory Set Topology

namespace Papers.arxiv_2609_02614

section DirichletEigenvalueKramersAsymptotics

private lemma tendsto_inv_sq_nhdsGT_zero : Tendsto (fun σ : ℝ ↦ (σ ^ 2)⁻¹) (𝓝[>] 0) atTop :=
  tendsto_inv_nhdsGT_zero.comp <| tendsto_nhdsWithin_iff.mpr
    ⟨((continuous_pow 2).tendsto 0).mono_left nhdsWithin_le_nhds |>.trans_eq (by norm_num),
      eventually_mem_nhdsWithin.mono fun _ (hσ : 0 < _) ↦ sq_pos_of_pos hσ⟩

/-- Unconditional Picone upper bound on any nonnegative Dirichlet eigenvalue of $K_\epsilon$ on
$(-\infty, b]$, requiring no boundary growth/integrability assumptions at $-\infty$. -/
theorem dirichlet_eigenvalue_picone_le (ε : ℝ) {σ κ b x₁ : ℝ} (hσ : σ ≠ 0) (hx₁b : x₁ < b)
    (hκ : 0 ≤ κ) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hb0 : h b = 0) (hpos : ∀ x < b, 0 < h x)
    (heig : ∀ x ≤ b, foldGenerator ε σ h x = -κ * h x) :
    κ ≤ (σ ^ 2 / 2) /
      ((∫ y in x₁..b, Real.exp (2 * foldPotential ε y / σ ^ 2)) *
        (∫ z in Iic x₁, Real.exp (-2 * foldPotential ε z / σ ^ 2))) := by
  by_cases hκ0 : κ = 0
  · subst hκ0
    have h1 : 0 ≤ ∫ y in x₁..b, Real.exp (2 * foldPotential ε y / σ ^ 2) :=
      intervalIntegral.integral_nonneg hx₁b.le fun _ _ ↦ (Real.exp_pos _).le
    have h2 : 0 ≤ ∫ z in Iic x₁, Real.exp (-2 * foldPotential ε z / σ ^ 2) :=
      integral_nonneg fun _ ↦ (Real.exp_pos _).le
    positivity
  have hκ_pos : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hκ0)
  let ρ := foldStationaryDensity ε σ
  have hρ_c : Continuous ρ := (continuous_unnormStationaryWeight ε σ).div_const _
  have hneg : ∀ l < b, deriv h l < 0 := fun l hl ↦
    deriv_dirichlet_eigenfunction_neg_of_pos ε hσ hκ_pos hh hb0 hpos heig hl
  have hleft_Iic : κ * ∫ x in Iic x₁, ρ x ≤ -(σ ^ 2 / 2) * (deriv h x₁ / h x₁) * ρ x₁ := by
    have hρ_int : IntegrableOn ρ (Iic x₁) := by
      have : (ρ : ℝ → ℝ) =
          fun x ↦ (stationaryPartition ε σ)⁻¹ * unnormStationaryWeight ε σ x :=
        funext fun x ↦ by
          dsimp only [ρ]; rw [foldStationaryDensity_def]; exact div_eq_inv_mul _ _
      rw [this]
      exact (integrable_unnormStationaryWeight ε hσ).integrableOn.const_mul _
    have hleft_bd : ∀ l < x₁, κ * ∫ x in l..x₁, ρ x ≤
        -(σ ^ 2 / 2) * (deriv h x₁ / h x₁) * ρ x₁ := fun l hlx ↦ by
      let g₁ : ℝ → ℝ := fun x ↦ (h x)⁻¹
      let g₁' : ℝ → ℝ := fun x ↦ -deriv h x / h x ^ 2
      have hg₁_da : ∀ x ∈ Icc l x₁, HasDerivAt g₁ (g₁' x) x := fun x hx ↦
        (hh.differentiable two_ne_zero x).hasDerivAt.inv (hpos x (hx.2.trans_lt hx₁b)).ne'
      have hg₁_c : ContinuousOn g₁ (Icc l x₁) :=
        hh.continuous.continuousOn.inv₀ fun x hx ↦ (hpos x (hx.2.trans_lt hx₁b)).ne'
      have hg₁'_c : ContinuousOn g₁' (Icc l x₁) :=
        (hh.continuous_deriv one_le_two).continuousOn.neg.div (hh.continuous.continuousOn.pow 2)
          fun x hx ↦ pow_ne_zero 2 (hpos x (hx.2.trans_lt hx₁b)).ne'
      have hibp := feller_eigen_ibp_on_Icc hσ hlx.le hh hg₁_c hg₁'_c hg₁_da
        fun x hx ↦ heig x (hx.2.trans hx₁b.le)
      have hmul1 : ∫ x in l..x₁, g₁ x * h x * ρ x = ∫ x in l..x₁, ρ x :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [uIcc_of_le hlx.le] at hx
          dsimp only [g₁]; rw [inv_mul_cancel₀ (hpos x (hx.2.trans_lt hx₁b)).ne', one_mul]
      have hle0 : ∫ x in l..x₁, g₁' x * deriv h x * ρ x ≤ 0 := by
        have hz : (0 : ℝ) = ∫ _ in l..x₁, (0 : ℝ) := by simp
        rw [hz]
        refine intervalIntegral.integral_mono_on hlx.le
          (((hg₁'_c.mul (hh.continuous_deriv one_le_two).continuousOn).mul
            hρ_c.continuousOn).intervalIntegrable_of_Icc hlx.le)
          intervalIntegrable_const fun x _ ↦ ?_
        dsimp only [g₁']
        have hsq : -(deriv h x ^ 2) / h x ^ 2 * ρ x ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)) (foldStationaryDensity_pos ε hσ x).le
        linarith [show (-deriv h x / h x ^ 2) * deriv h x * ρ x =
          -(deriv h x ^ 2) / h x ^ 2 * ρ x by ring]
      have hdl : (σ ^ 2 / 2) * (deriv h l / h l) * ρ l ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (div_pos (sq_pos_of_ne_zero hσ) zero_lt_two).le
            (div_nonpos_of_nonpos_of_nonneg (hneg l (hlx.trans hx₁b)).le
              (hpos l (hlx.trans hx₁b)).le))
          (foldStationaryDensity_pos ε hσ l).le
      rw [hmul1] at hibp
      dsimp only [g₁, ρ] at hibp hdl hle0 ⊢
      have h1 : (h l)⁻¹ * deriv h l * foldStationaryDensity ε σ l =
          deriv h l / h l * foldStationaryDensity ε σ l := by ring
      have h2 : (h x₁)⁻¹ * deriv h x₁ * foldStationaryDensity ε σ x₁ =
          deriv h x₁ / h x₁ * foldStationaryDensity ε σ x₁ := by ring
      rw [h1, h2] at hibp
      nlinarith [div_pos (sq_pos_of_ne_zero hσ) zero_lt_two]
    have htend := (intervalIntegral_tendsto_integral_Iic x₁ hρ_int tendsto_id).const_mul κ
    exact le_of_tendsto htend ((eventually_lt_atBot x₁).mono hleft_bd)
  let W : ℝ → ℝ := fun x ↦ ∫ y in x₁..x, Real.exp (2 * foldPotential ε y / σ ^ 2)
  have hW_da : ∀ x, HasDerivAt W (Real.exp (2 * foldPotential ε x / σ ^ 2)) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right
      ((continuous_exp_fold ε 2 σ).intervalIntegrable _ _)
      ((continuous_exp_fold ε 2 σ).stronglyMeasurable.stronglyMeasurableAtFilter)
      (continuous_exp_fold ε 2 σ).continuousAt
  have hW_cont : Continuous W := continuous_iff_continuousAt.mpr fun x ↦ (hW_da x).continuousAt
  have hIoo_le : ∀ b' ∈ Ioo x₁ b,
      κ * ∫ z in Iic x₁, Real.exp (-2 * foldPotential ε z / σ ^ 2) ≤ (σ ^ 2 / 2) / W b' := by
    intro b' hb'
    have hWb'_pos : 0 < W b' := intervalIntegral.integral_pos hb'.1
      (continuous_exp_fold ε 2 σ).continuousOn (fun _ _ ↦ (Real.exp_pos _).le)
      ⟨x₁, ⟨le_rfl, hb'.1.le⟩, Real.exp_pos _⟩
    let φ : ℝ → ℝ := fun x ↦ 1 - W x / W b'
    let φ' : ℝ → ℝ := fun x ↦ -Real.exp (2 * foldPotential ε x / σ ^ 2) / W b'
    let g₂ : ℝ → ℝ := fun x ↦ φ x ^ 2 / h x
    let g₂' : ℝ → ℝ := fun x ↦ (2 * φ x * φ' x * h x - φ x ^ 2 * deriv h x) / h x ^ 2
    have hφ_da : ∀ x, HasDerivAt φ (φ' x) x := fun x ↦
      (((hW_da x).div_const (W b')).const_sub (1 : ℝ)).congr_deriv (by dsimp only [φ']; ring)
    have hφ_cont : Continuous φ := continuous_const.sub (hW_cont.div_const _)
    have hφ'_cont : Continuous φ' := (continuous_exp_fold ε 2 σ).neg.div_const _
    have hg₂_da : ∀ x ∈ Icc x₁ b', HasDerivAt g₂ (g₂' x) x := fun x hx ↦
      (((hφ_da x).pow 2).div (hh.differentiable two_ne_zero x).hasDerivAt
        (hpos x (hx.2.trans_lt hb'.2)).ne').congr_deriv (by
          dsimp only [g₂']; simp only [Pi.pow_apply]; ring)
    have hg₂_c : ContinuousOn g₂ (Icc x₁ b') :=
      (hφ_cont.pow 2).continuousOn.div hh.continuous.continuousOn
        fun x hx ↦ (hpos x (hx.2.trans_lt hb'.2)).ne'
    have hg₂'_c : ContinuousOn g₂' (Icc x₁ b') :=
      (((continuous_const.mul hφ_cont).mul hφ'_cont).mul hh.continuous |>.sub
        ((hφ_cont.pow 2).mul (hh.continuous_deriv one_le_two))).continuousOn.div
        (hh.continuous.continuousOn.pow 2) fun x hx ↦ pow_ne_zero 2
          (hpos x (hx.2.trans_lt hb'.2)).ne'
    have hibp := feller_eigen_ibp_on_Icc hσ hb'.1.le hh hg₂_c hg₂'_c hg₂_da
      fun x hx ↦ heig x (hx.2.trans hb'.2.le)
    have hLHS_nn : 0 ≤ κ * ∫ x in x₁..b', g₂ x * h x * ρ x := by
      refine mul_nonneg hκ (intervalIntegral.integral_nonneg hb'.1.le fun x hx ↦ ?_)
      have hx_pos : 0 < h x := hpos x (hx.2.trans_lt hb'.2)
      dsimp only [g₂]
      rw [div_mul_cancel₀ _ hx_pos.ne']
      exact mul_nonneg (sq_nonneg _) (foldStationaryDensity_pos ε hσ x).le
    have hφx₁ : φ x₁ = 1 := by simp [φ, W, intervalIntegral.integral_same]
    have hφb' : φ b' = 0 := by simp [φ, div_self hWb'_pos.ne']
    have hg₂x₁ : g₂ x₁ = (h x₁)⁻¹ := by simp [g₂, hφx₁]
    have hg₂b' : g₂ b' = 0 := by simp [g₂, hφb']
    have hint_rhs_le : ∫ x in x₁..b', g₂' x * deriv h x * ρ x ≤
        (stationaryPartition ε σ)⁻¹ / W b' := by
      have hpoint : ∀ x ∈ Icc x₁ b', g₂' x * deriv h x * ρ x ≤
          ((stationaryPartition ε σ)⁻¹ / W b' ^ 2) *
            Real.exp (2 * foldPotential ε x / σ ^ 2) := fun x hx ↦ by
        have hx_pos : 0 < h x := hpos x (hx.2.trans_lt hb'.2)
        have hpic : g₂' x * deriv h x ≤ φ' x ^ 2 := by
          dsimp only [g₂']
          rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hx_pos)]
          linarith [sq_nonneg (φ' x * h x - φ x * deriv h x)]
        have hmul_ρ := mul_le_mul_of_nonneg_right hpic (foldStationaryDensity_pos ε hσ x).le
        refine hmul_ρ.trans_eq ?_
        dsimp only [φ', ρ]
        rw [foldStationaryDensity_def]; dsimp only
        rw [unnormStationaryWeight_apply, div_pow, neg_sq, sq,
          show -2 * foldPotential ε x / σ ^ 2 = -(2 * foldPotential ε x / σ ^ 2) by ring,
          Real.exp_neg]
        have hZ := (stationaryPartition_pos ε hσ).ne'
        have hex := (Real.exp_pos (2 * foldPotential ε x / σ ^ 2)).ne'
        field_simp [hWb'_pos.ne', hZ, hex]
      have hint_mono := intervalIntegral.integral_mono_on hb'.1.le
        (((hg₂'_c.mul (hh.continuous_deriv one_le_two).continuousOn).mul
          hρ_c.continuousOn).intervalIntegrable_of_Icc hb'.1.le)
        ((continuous_const.mul (continuous_exp_fold ε 2 σ)).intervalIntegrable
          (μ := volume) x₁ b') hpoint
      refine hint_mono.trans_eq ?_
      dsimp only [Pi.mul_apply]
      rw [intervalIntegral.integral_const_mul]
      change ((stationaryPartition ε σ)⁻¹ / W b' ^ 2) * W b' = (stationaryPartition ε σ)⁻¹ / W b'
      field_simp [hWb'_pos.ne']
    rw [hg₂x₁, hg₂b', zero_mul, zero_mul, sub_zero] at hibp
    have hbd_upper : -(σ ^ 2 / 2) * (deriv h x₁ / h x₁) * ρ x₁ ≤
        (σ ^ 2 / 2) * ((stationaryPartition ε σ)⁻¹ / W b') := by
      have h1 : 0 ≤ (σ ^ 2 / 2) * (deriv h x₁ / h x₁ * ρ x₁ + (stationaryPartition ε σ)⁻¹ / W b') :=
        hLHS_nn.trans (hibp.le.trans (mul_le_mul_of_nonneg_left (by
          rw [show (h x₁)⁻¹ * deriv h x₁ * ρ x₁ = deriv h x₁ / h x₁ * ρ x₁ by ring]
          exact add_le_add_right hint_rhs_le _) (div_pos (sq_pos_of_ne_zero hσ) zero_lt_two).le))
      linarith
    have hZ_inv : 0 < (stationaryPartition ε σ)⁻¹ := inv_pos.mpr (stationaryPartition_pos ε hσ)
    have hLHS_factor : κ * ∫ x in Iic x₁, ρ x =
        (stationaryPartition ε σ)⁻¹ *
          (κ * ∫ z in Iic x₁, Real.exp (-2 * foldPotential ε z / σ ^ 2)) := by
      have hcon : ∫ x in Iic x₁, ρ x = (stationaryPartition ε σ)⁻¹ *
          ∫ z in Iic x₁, Real.exp (-2 * foldPotential ε z / σ ^ 2) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Iic fun z _ ↦ ?_
        dsimp only [ρ]; rw [foldStationaryDensity_def]; dsimp only
        rw [unnormStationaryWeight_apply]; exact div_eq_inv_mul _ _
      rw [hcon]; ring
    have hcomb : (stationaryPartition ε σ)⁻¹ *
        (κ * ∫ z in Iic x₁, Real.exp (-2 * foldPotential ε z / σ ^ 2)) ≤
        (stationaryPartition ε σ)⁻¹ * ((σ ^ 2 / 2) / W b') := by
      calc (stationaryPartition ε σ)⁻¹ *
            (κ * ∫ z in Iic x₁, Real.exp (-2 * foldPotential ε z / σ ^ 2))
          = κ * ∫ x in Iic x₁, ρ x := hLHS_factor.symm
        _ ≤ -(σ ^ 2 / 2) * (deriv h x₁ / h x₁) * ρ x₁ := hleft_Iic
        _ ≤ (σ ^ 2 / 2) * ((stationaryPartition ε σ)⁻¹ / W b') := hbd_upper
        _ = (stationaryPartition ε σ)⁻¹ * ((σ ^ 2 / 2) / W b') := by ring
    exact (mul_le_mul_iff_right₀ hZ_inv).mp hcomb
  have hWb_pos : 0 < W b := intervalIntegral.integral_pos hx₁b
    (continuous_exp_fold ε 2 σ).continuousOn (fun _ _ ↦ (Real.exp_pos _).le)
    ⟨x₁, ⟨le_rfl, hx₁b.le⟩, Real.exp_pos _⟩
  have hlim : Tendsto (fun b' ↦ (σ ^ 2 / 2) / W b') (𝓝[<] b) (𝓝 ((σ ^ 2 / 2) / W b)) :=
    (tendsto_const_nhds.div (hW_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      hWb_pos.ne')
  have hle_b : κ * ∫ z in Iic x₁, Real.exp (-2 * foldPotential ε z / σ ^ 2) ≤ (σ ^ 2 / 2) / W b :=
    ge_of_tendsto hlim (by filter_upwards [Ioo_mem_nhdsLT hx₁b] with b' hb'; exact hIoo_le b' hb')
  have hI_pos : 0 < ∫ z in Iic x₁, Real.exp (-2 * foldPotential ε z / σ ^ 2) :=
    setIntegral_Iic_pos_of_cont x₁ (continuous_exp_fold ε (-2) σ)
      (fun _ _ ↦ (Real.exp_pos _).le) ⟨x₁ - 1, by linarith, Real.exp_pos _⟩
      (by simpa using integrableOn_Iic_exp_neg_sub ε 0 hσ x₁)
  exact ((le_div_iff₀ hI_pos).mpr hle_b).trans_eq (div_div _ _ _)

private lemma foldPotential_sub_left_identity (ε z y : ℝ) :
    foldPotential ε z - foldPotential ε y =
      (y - z) * (-deriv (foldPotential ε) y) + ((y - z) ^ 2 / 2) * (3 * y ^ 2 - 1) +
        (y - z) ^ 3 * (-y) + (y - z) ^ 4 / 4 := by
  rw [foldPotential_apply, foldPotential_apply, deriv_foldPotential_eq_sub]; ring

private lemma foldPotential_sub_left_quad_ge {ε : ℝ} (hε : |ε| < epsCrit) {z y : ℝ}
    (hzy : z ≤ y) (hy : y ≤ leftWell ε) :
    (deriv (deriv (foldPotential ε)) (leftWell ε) / 2) * (y - z) ^ 2 ≤
      foldPotential ε z - foldPotential ε y := by
  have hxm := (leftWell_spec hε).1.2
  have hxm_neg : leftWell ε < 0 := hxm.trans (by
    rw [xCrit_def]; exact neg_lt_zero.mpr (div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))))
  have hc0_pos : 0 < deriv (deriv (foldPotential ε)) (leftWell ε) :=
    deriv_deriv_foldPotential_leftWell_pos hε
  have hderiv_le : deriv (foldPotential ε) y ≤ 0 := by
    have hr : deriv (foldPotential ε) (leftWell ε) = 0 := by
      rw [deriv_foldPotential, (leftWell_spec hε).2, neg_zero]
    have hfac : deriv (foldPotential ε) y =
        (y - leftWell ε) * (y ^ 2 + y * leftWell ε + leftWell ε ^ 2 - 1) := by
      rw [deriv_foldPotential_eq_sub]
      rw [deriv_foldPotential_eq_sub] at hr
      linear_combination hr
    rw [deriv_deriv_foldPotential] at hc0_pos
    have hquad : 0 < y ^ 2 + y * leftWell ε + leftWell ε ^ 2 - 1 := by
      have h1 : leftWell ε ^ 2 ≤ y ^ 2 := by nlinarith
      have h2 : leftWell ε ^ 2 ≤ y * leftWell ε := by nlinarith
      linarith
    rw [hfac]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) hquad.le
  have h3y : deriv (deriv (foldPotential ε)) (leftWell ε) ≤ 3 * y ^ 2 - 1 := by
    rw [deriv_deriv_foldPotential]; nlinarith
  have ht : 0 ≤ y - z := sub_nonneg.mpr hzy
  have hyneg : 0 ≤ -y := by linarith
  rw [foldPotential_sub_left_identity]
  have h1 : 0 ≤ (y - z) * (-deriv (foldPotential ε) y) := mul_nonneg ht (neg_nonneg.mpr hderiv_le)
  have h2 : (deriv (deriv (foldPotential ε)) (leftWell ε) / 2) * (y - z) ^ 2 ≤
      ((y - z) ^ 2 / 2) * (3 * y ^ 2 - 1) := by
    have := mul_le_mul_of_nonneg_left h3y (div_nonneg (sq_nonneg (y - z)) zero_le_two)
    linarith
  have h3 : 0 ≤ (y - z) ^ 3 * (-y) := mul_nonneg (pow_nonneg ht 3) hyneg
  have h4 : 0 ≤ (y - z) ^ 4 / 4 := div_nonneg (pow_nonneg ht 4) (by norm_num)
  linarith

private lemma foldPotential_sub_left_tail_ge {ε : ℝ} (hε : |ε| < epsCrit) {z y : ℝ}
    (hzy : z ≤ y) (hy : y ≤ -2) :
    ((-y) ^ 3 / 2) * (y - z) ≤ foldPotential ε z - foldPotential ε y := by
  have heps1 : |ε| < 1 := hε.trans epsCrit_lt_one
  have hε_gt : -1 < ε := (abs_lt.mp heps1).1
  have ht_ge : 2 ≤ -y := by linarith
  have hlin : (-y) ^ 3 / 2 ≤ -deriv (foldPotential ε) y := by
    rw [deriv_foldPotential_eq_sub]
    have hpoly : -(y ^ 3 - y - ε) - (-y) ^ 3 / 2 =
        ((-y) * ((-y) ^ 2 - 2) + 2 * ε) / 2 := by ring
    have hpos_m : 0 ≤ (-y) * ((-y) ^ 2 - 2) - 2 := by nlinarith
    linarith
  have h3y : 0 ≤ 3 * y ^ 2 - 1 := by nlinarith
  have ht : 0 ≤ y - z := sub_nonneg.mpr hzy
  rw [foldPotential_sub_left_identity]
  have h1 : ((-y) ^ 3 / 2) * (y - z) ≤ (y - z) * (-deriv (foldPotential ε) y) :=
    (mul_le_mul_of_nonneg_left hlin ht).trans_eq' (mul_comm _ _)
  have h2 : 0 ≤ ((y - z) ^ 2 / 2) * (3 * y ^ 2 - 1) :=
    mul_nonneg (div_nonneg (sq_nonneg _) zero_le_two) h3y
  have h3 : 0 ≤ (y - z) ^ 3 * (-y) := mul_nonneg (pow_nonneg ht 3) (by linarith)
  have h4 : 0 ≤ (y - z) ^ 4 / 4 := div_nonneg (pow_nonneg ht 4) (by norm_num)
  linarith

private lemma integral_Iic_exp_neg_sub_quad_le {ε : ℝ} (hε : |ε| < epsCrit) {σ y : ℝ}
    (hσ : 0 < σ) (hy : y ≤ leftWell ε) :
    ∫ z in Iic y, Real.exp (-2 * (foldPotential ε z - foldPotential ε y) / σ ^ 2) ≤
      σ * Real.sqrt (Real.pi / deriv (deriv (foldPotential ε)) (leftWell ε)) := by
  set c₀ := deriv (deriv (foldPotential ε)) (leftWell ε)
  have hc0 : 0 < c₀ := deriv_deriv_foldPotential_leftWell_pos hε
  have hb_pos : 0 < c₀ / σ ^ 2 := div_pos hc0 (sq_pos_of_pos hσ)
  have hint_g : Integrable (fun z : ℝ ↦ Real.exp (-(c₀ / σ ^ 2) * (z - y) ^ 2)) :=
    (integrable_exp_neg_mul_sq hb_pos).comp_sub_right y
  have hint_l : IntegrableOn
      (fun z ↦ Real.exp (-2 * (foldPotential ε z - foldPotential ε y) / σ ^ 2)) (Iic y) :=
    integrableOn_Iic_exp_neg_sub ε (foldPotential ε y) hσ.ne' y
  calc ∫ z in Iic y, Real.exp (-2 * (foldPotential ε z - foldPotential ε y) / σ ^ 2)
      ≤ ∫ z in Iic y, Real.exp (-(c₀ / σ ^ 2) * (z - y) ^ 2) := by
        refine setIntegral_mono_on hint_l hint_g.integrableOn measurableSet_Iic fun z hz ↦ ?_
        refine Real.exp_le_exp.mpr ?_
        have hq := foldPotential_sub_left_quad_ge hε hz hy
        rw [show (z - y) ^ 2 = (y - z) ^ 2 by ring,
          show -2 * (foldPotential ε z - foldPotential ε y) / σ ^ 2 =
            -(2 * (foldPotential ε z - foldPotential ε y) / σ ^ 2) by ring,
          neg_mul, neg_le_neg_iff]
        have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq zero_le_two)
          (sq_nonneg σ)
        exact h2.trans_eq' (by ring)
    _ ≤ ∫ z : ℝ, Real.exp (-(c₀ / σ ^ 2) * (z - y) ^ 2) :=
        setIntegral_le_integral hint_g (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    _ = ∫ z : ℝ, Real.exp (-(c₀ / σ ^ 2) * z ^ 2) :=
        MeasureTheory.integral_sub_right_eq_self (fun z ↦ Real.exp (-(c₀ / σ ^ 2) * z ^ 2)) y
    _ = Real.sqrt (Real.pi / (c₀ / σ ^ 2)) := integral_gaussian (c₀ / σ ^ 2)
    _ = σ * Real.sqrt (Real.pi / c₀) := by
        rw [div_div_eq_mul_div, mul_comm Real.pi (σ ^ 2), mul_div_assoc,
          Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]

private lemma integral_Iic_exp_neg_sub_tail_le {ε : ℝ} (hε : |ε| < epsCrit) {σ y : ℝ}
    (hσ : 0 < σ) (hy : y ≤ -2) :
    ∫ z in Iic y, Real.exp (-2 * (foldPotential ε z - foldPotential ε y) / σ ^ 2) ≤
      2 * σ ^ 2 / (-y) ^ 3 := by
  set a := (-y) ^ 3 / σ ^ 2
  have hy3 : 0 < (-y) ^ 3 := by linarith [pow_pos (by linarith : 0 < -y) 3]
  have ha : 0 < a := div_pos hy3 (sq_pos_of_pos hσ)
  have hint_g : Integrable (fun z : ℝ ↦ Real.exp (-(a * |z - y|))) :=
    (TauCeti.integrable_exp_neg_mul_abs ha).comp_sub_right y
  have hint_l : IntegrableOn
      (fun z ↦ Real.exp (-2 * (foldPotential ε z - foldPotential ε y) / σ ^ 2)) (Iic y) :=
    integrableOn_Iic_exp_neg_sub ε (foldPotential ε y) hσ.ne' y
  calc ∫ z in Iic y, Real.exp (-2 * (foldPotential ε z - foldPotential ε y) / σ ^ 2)
      ≤ ∫ z in Iic y, Real.exp (-(a * |z - y|)) := by
        refine setIntegral_mono_on hint_l hint_g.integrableOn measurableSet_Iic
          fun z (hz : z ≤ y) ↦ ?_
        refine Real.exp_le_exp.mpr ?_
        rw [abs_of_nonpos (sub_nonpos.mpr hz), neg_sub,
          show -2 * (foldPotential ε z - foldPotential ε y) / σ ^ 2 =
            -(2 * (foldPotential ε z - foldPotential ε y) / σ ^ 2) by ring,
          neg_le_neg_iff]
        have hq := foldPotential_sub_left_tail_ge hε hz hy
        have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq zero_le_two)
          (sq_nonneg σ)
        calc a * (y - z)
            = 2 * ((-y) ^ 3 / 2 * (y - z)) / σ ^ 2 := by dsimp only [a]; ring
          _ ≤ 2 * (foldPotential ε z - foldPotential ε y) / σ ^ 2 := h2
    _ ≤ ∫ z : ℝ, Real.exp (-(a * |z - y|)) :=
        setIntegral_le_integral hint_g (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    _ = ∫ z : ℝ, Real.exp (-(a * |z|)) :=
        MeasureTheory.integral_sub_right_eq_self (fun z ↦ Real.exp (-(a * |z|))) y
    _ = 2 / a := TauCeti.integral_exp_neg_mul_abs ha
    _ = 2 * σ ^ 2 / (-y) ^ 3 := by dsimp only [a]; field_simp [hy3.ne', hσ.ne']

/-- Matkowsky--Schuss Kramers asymptotic equivalence between the principal Dirichlet eigenvalue
$\kappa = -\lambda_0^D(\epsilon)$ on $(-\infty, b]$ and `foldFellerEscapeRate ε σ b` for any
bounded-above positive $C^2$ Dirichlet eigenfunction family $h_\sigma$ with $0 \le \kappa(\sigma)$
and $b \in (x_-^\epsilon, x_s^\epsilon]$. -/
theorem dirichlet_eigenvalue_isEquivalent_fellerEscapeRate {ε b : ℝ} (hε : |ε| < epsCrit)
    (hb : b ∈ Ioc (leftWell ε) (saddlePoint ε))
    (κ : ℝ → ℝ) (h : ℝ → ℝ → ℝ)
    (hκ_nn : ∀ᶠ σ in 𝓝[>] (0 : ℝ), 0 ≤ κ σ)
    (hh : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ContDiff ℝ 2 (h σ))
    (hb0 : ∀ᶠ σ in 𝓝[>] (0 : ℝ), h σ b = 0)
    (hpos : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ x < b, 0 < h σ x)
    (hbdd : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∃ M : ℝ, ∀ x ≤ b, h σ x ≤ M)
    (heig : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ x ≤ b, foldGenerator ε σ (h σ) x = -κ σ * h σ x) :
    κ ~[𝓝[>] 0] (fun σ ↦ foldFellerEscapeRate ε σ b) := by
  set x₁ := (leftWell ε + b) / 2
  set m₁ := (x₁ + b) / 2
  set m₂ := (leftWell ε + x₁) / 2
  have hxm_x₁ : leftWell ε < x₁ := by dsimp only [x₁]; linarith [hb.1]
  have hx₁_b : x₁ < b := by dsimp only [x₁]; linarith [hb.1]
  have hxm_m₂ : leftWell ε < m₂ := by dsimp only [m₂]; linarith
  have hm₂_x₁ : m₂ < x₁ := by dsimp only [m₂]; linarith
  have hx₁_m₁ : x₁ < m₁ := by dsimp only [m₁]; linarith
  have hm₁_b : m₁ < b := by dsimp only [m₁]; linarith
  have hU_mono := foldPotential_strictMonoOn_left_saddle hε
  have hgap1 : 0 < foldPotential ε m₁ - foldPotential ε x₁ :=
    sub_pos.mpr (hU_mono ⟨hxm_x₁.le, hx₁_b.le.trans hb.2⟩
      ⟨hxm_x₁.le.trans hx₁_m₁.le, hm₁_b.le.trans hb.2⟩ hx₁_m₁)
  have hgap2 : 0 < foldPotential ε x₁ - foldPotential ε m₂ :=
    sub_pos.mpr (hU_mono ⟨hxm_m₂.le, hm₂_x₁.le.trans (hx₁_b.le.trans hb.2)⟩
      ⟨hxm_x₁.le, hx₁_b.le.trans hb.2⟩ hm₂_x₁)
  have hgap_tot : 0 < foldPotential ε m₁ - foldPotential ε m₂ := by linarith
  have hic_m₁ : ∀ {σ : ℝ}, 0 < σ →
      (b - m₁) * Real.exp (2 * foldPotential ε m₁ / σ ^ 2) ≤
        ∫ y in x₁..b, Real.exp (2 * foldPotential ε y / σ ^ 2) := fun {σ} hσ ↦ by
    have hsub : (b - m₁) * Real.exp (2 * foldPotential ε m₁ / σ ^ 2) ≤
        ∫ y in m₁..b, Real.exp (2 * foldPotential ε y / σ ^ 2) := by
      have hc : ∫ _ in m₁..b, Real.exp (2 * foldPotential ε m₁ / σ ^ 2) =
          (b - m₁) * Real.exp (2 * foldPotential ε m₁ / σ ^ 2) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]
      rw [← hc]
      refine intervalIntegral.integral_mono_on hm₁_b.le intervalIntegrable_const
        ((continuous_exp_fold ε 2 σ).intervalIntegrable _ _) fun y hy ↦ Real.exp_le_exp.mpr ?_
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hU_mono.monotoneOn
        ⟨hxm_x₁.le.trans hx₁_m₁.le, hm₁_b.le.trans hb.2⟩
        ⟨hxm_x₁.le.trans (hx₁_m₁.le.trans hy.1), hy.2.trans hb.2⟩ hy.1) zero_le_two) (sq_nonneg σ)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((continuous_exp_fold ε 2 σ).intervalIntegrable (μ := volume) x₁ m₁)
      ((continuous_exp_fold ε 2 σ).intervalIntegrable (μ := volume) m₁ b)
    have hnn : 0 ≤ ∫ y in x₁..m₁, Real.exp (2 * foldPotential ε y / σ ^ 2) :=
      intervalIntegral.integral_nonneg hx₁_m₁.le fun _ _ ↦ (Real.exp_pos _).le
    calc (b - m₁) * Real.exp (2 * foldPotential ε m₁ / σ ^ 2)
        ≤ ∫ y in m₁..b, Real.exp (2 * foldPotential ε y / σ ^ 2) := hsub
      _ ≤ (∫ y in x₁..m₁, Real.exp (2 * foldPotential ε y / σ ^ 2)) +
            ∫ y in m₁..b, Real.exp (2 * foldPotential ε y / σ ^ 2) := le_add_of_nonneg_left hnn
      _ = ∫ y in x₁..b, Real.exp (2 * foldPotential ε y / σ ^ 2) := hadj
  have hic_m₂ : ∀ {σ : ℝ}, σ ≠ 0 →
      (m₂ - leftWell ε) * Real.exp (-2 * foldPotential ε m₂ / σ ^ 2) ≤
        ∫ z in Iic x₁, Real.exp (-2 * foldPotential ε z / σ ^ 2) := fun {σ} hσ ↦ by
    have hint_x₁ : IntegrableOn (fun z ↦ Real.exp (-2 * foldPotential ε z / σ ^ 2)) (Iic x₁) := by
      simpa using integrableOn_Iic_exp_neg_sub ε 0 hσ x₁
    have hsub : (m₂ - leftWell ε) * Real.exp (-2 * foldPotential ε m₂ / σ ^ 2) ≤
        ∫ z in leftWell ε..m₂, Real.exp (-2 * foldPotential ε z / σ ^ 2) := by
      have hc : ∫ _ in leftWell ε..m₂, Real.exp (-2 * foldPotential ε m₂ / σ ^ 2) =
          (m₂ - leftWell ε) * Real.exp (-2 * foldPotential ε m₂ / σ ^ 2) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]
      rw [← hc]
      refine intervalIntegral.integral_mono_on hxm_m₂.le intervalIntegrable_const
        ((continuous_exp_fold ε (-2) σ).intervalIntegrable _ _) fun z hz ↦ Real.exp_le_exp.mpr ?_
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg σ)
      have hU := hU_mono.monotoneOn ⟨hz.1, hz.2.trans (hm₂_x₁.le.trans (hx₁_b.le.trans hb.2))⟩
        ⟨hxm_m₂.le, hm₂_x₁.le.trans (hx₁_b.le.trans hb.2)⟩ hz.2
      linarith
    rw [intervalIntegral.integral_of_le hxm_m₂.le] at hsub
    refine hsub.trans (setIntegral_mono_set hint_x₁ (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall fun _ hz ↦ hz.2.trans hm₂_x₁.le))
  set c₀ := deriv (deriv (foldPotential ε)) (leftWell ε)
  have hc₀ : 0 < c₀ := deriv_deriv_foldPotential_leftWell_pos hε
  set H : ℝ → ℝ := fun σ ↦ sSup (h σ '' Iic b)
  have hev_all := hκ_nn.and (hh.and (hb0.and (hpos.and (hbdd.and heig))))
  have hev_lower : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      1 - κ σ * (1 / 2 + 4 * Real.sqrt (Real.pi / c₀) / σ) ≤ h σ (leftWell ε) / H σ ∧
      h σ (leftWell ε) / H σ ≤ 1 ∧
      h σ (leftWell ε) / H σ ≤ κ σ / foldFellerEscapeRate ε σ b := by
    refine eventually_mem_nhdsWithin.mp <| hev_all.mono fun σ
        ⟨hκσ, hhσ, hb0σ, hposσ, ⟨M, hbddσ⟩, heigσ⟩ (hσ : 0 < σ) ↦ ?_
    obtain ⟨hκ_pos, hbdσ, hintσ⟩ := dirichlet_eigenvalue_pos_and_flux_tendsto_of_bddAbove
      ε hσ.ne' hκσ hhσ hb0σ hposσ hbddσ heigσ
    have hS_ne : (h σ '' Iic b).Nonempty := ⟨h σ (leftWell ε), leftWell ε, hb.1.le, rfl⟩
    have hS_bdd : BddAbove (h σ '' Iic b) := ⟨M, fun _ ⟨x, hx, he⟩ ↦ he ▸ hbddσ x hx⟩
    have hH_ge : h σ (leftWell ε) ≤ H σ := le_csSup hS_bdd ⟨leftWell ε, hb.1.le, rfl⟩
    have hH_pos : 0 < H σ := (hposσ (leftWell ε) hb.1).trans_le hH_ge
    have hH_mem : ∀ z ≤ b, h σ z ≤ H σ := fun z hz ↦ le_csSup hS_bdd ⟨z, hz, rfl⟩
    have hge := dirichlet_eigenvalue_ge_fellerEscapeRate ε hσ.ne' hb.1 hhσ hb0σ hκ_pos heigσ
      hbdσ hintσ hH_pos hH_mem
    have hdiv_ge : h σ (leftWell ε) / H σ ≤ κ σ / foldFellerEscapeRate ε σ b :=
      (le_div_iff₀ (foldFellerEscapeRate_pos hσ.ne' hb.1)).mpr hge
    have hanti : AntitoneOn (h σ) (Iic b) := (strictAntiOn_dirichlet_eigenfunction_Iic ε hσ.ne'
      hhσ hκ_pos hposσ heigσ hbdσ hintσ).antitoneOn
    have hle_left : ∀ x ≤ b, h σ x ≤ h σ (leftWell ε) +
        κ σ * (1 / 2 + 4 * Real.sqrt (Real.pi / c₀) / σ) * H σ := fun x hxb ↦ by
      have hr_nn : 0 ≤ κ σ * (1 / 2 + 4 * Real.sqrt (Real.pi / c₀) / σ) * H σ := by positivity
      rcases le_or_gt x (leftWell ε) with hxl | hlx
      · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun y _ ↦ (hhσ.differentiable two_ne_zero y).hasDerivAt.neg)
          ((hhσ.continuous_deriv one_le_two).neg.intervalIntegrable x (leftWell ε))
        have hsub_eq : h σ x - h σ (leftWell ε) = ∫ y in x..leftWell ε, -deriv (h σ) y := by
          dsimp only [Pi.neg_apply] at hftc; linarith
        have hbound_y : ∀ y ≤ leftWell ε, -deriv (h σ) y ≤
            (2 * κ σ * H σ / σ ^ 2) *
              ∫ z in Iic y, Real.exp (-2 * (foldPotential ε z - foldPotential ε y) / σ ^ 2) :=
          fun y hy ↦ by
            have hfl := feller_dirichlet_flux_scaleSpeed_eq ε hσ.ne' hhσ heigσ hbdσ hintσ
              (hy.trans hb.1.le)
            rw [hfl]
            have hsm : ∀ z, ProbabilityTheory.scaleDeriv (foldDrift ε) (fun _ ↦ σ ^ 2)
                (leftWell ε) y * ProbabilityTheory.speedDensity (foldDrift ε) (fun _ ↦ σ ^ 2)
                (leftWell ε) z =
                (2 / σ ^ 2) * Real.exp (-2 * (foldPotential ε z - foldPotential ε y) / σ ^ 2) :=
              fun z ↦ by
                rw [scaleDeriv_foldDrift, speedDensity_foldDrift ε hσ.ne', mul_left_comm,
                  ← Real.exp_add]
                congr 2; ring
            have hint_m : IntegrableOn (fun z ↦ ProbabilityTheory.speedDensity (foldDrift ε)
                (fun _ ↦ σ ^ 2) (leftWell ε) z * h σ z) (Iic y) := by
              have heq : (fun z ↦ ProbabilityTheory.speedDensity (foldDrift ε) (fun _ ↦ σ ^ 2)
                  (leftWell ε) z * h σ z) = fun z ↦
                  ((2 / σ ^ 2) * Real.exp (2 * foldPotential ε (leftWell ε) / σ ^ 2) *
                    stationaryPartition ε σ) * (h σ z * foldStationaryDensity ε σ z) :=
                funext fun z ↦ by
                  rw [speedDensity_foldDrift ε hσ.ne', foldStationaryDensity_def]; dsimp only
                  rw [unnormStationaryWeight_apply]
                  have hZ := (stationaryPartition_pos ε hσ.ne').ne'
                  field_simp [hZ]
                  rw [mul_assoc (h σ z), ← Real.exp_add, mul_comm (h σ z)]; congr 2; ring
              rw [heq]; exact (hintσ.mono_set (Iic_subset_Iic.mpr (hy.trans hb.1.le))).const_mul _
            have hint_e : IntegrableOn (fun z ↦
                Real.exp (-2 * (foldPotential ε z - foldPotential ε y) / σ ^ 2)) (Iic y) :=
              integrableOn_Iic_exp_neg_sub ε (foldPotential ε y) hσ.ne' y
            have hs_nn : 0 ≤ κ σ * ProbabilityTheory.scaleDeriv (foldDrift ε) (fun _ ↦ σ ^ 2)
                (leftWell ε) y :=
              mul_nonneg hκ_pos.le (ProbabilityTheory.scaleDeriv_pos _ _ _ _).le
            have hmono := setIntegral_mono_on hint_m (hint_e.const_mul ((2 / σ ^ 2) * H σ /
                ProbabilityTheory.scaleDeriv (foldDrift ε) (fun _ ↦ σ ^ 2) (leftWell ε) y))
              measurableSet_Iic fun z hz ↦ by
                have hm_pos := ProbabilityTheory.speedDensity_pos (foldDrift ε)
                  (a := fun _ ↦ σ ^ 2) (leftWell ε) (sq_pos_of_pos hσ) (x := z)
                have hz_le : h σ z ≤ H σ := hH_mem z (hz.trans (hy.trans hb.1.le))
                have h1 := mul_le_mul_of_nonneg_left hz_le hm_pos.le
                have hs'_ne := (ProbabilityTheory.scaleDeriv_pos (foldDrift ε) (fun _ ↦ σ ^ 2)
                  (leftWell ε) y).ne'
                refine h1.trans_eq ?_
                calc ProbabilityTheory.speedDensity (foldDrift ε) (fun _ ↦ σ ^ 2)
                      (leftWell ε) z * H σ
                    = (ProbabilityTheory.scaleDeriv (foldDrift ε) (fun _ ↦ σ ^ 2)
                        (leftWell ε) y * ProbabilityTheory.speedDensity (foldDrift ε)
                        (fun _ ↦ σ ^ 2) (leftWell ε) z) * H σ /
                        ProbabilityTheory.scaleDeriv (foldDrift ε) (fun _ ↦ σ ^ 2)
                        (leftWell ε) y := by field_simp [hs'_ne]
                  _ = _ := by rw [hsm z]; ring
            have hfin := mul_le_mul_of_nonneg_left hmono hs_nn
            rw [integral_const_mul] at hfin
            refine hfin.trans_eq ?_
            have hs'_ne := (ProbabilityTheory.scaleDeriv_pos (foldDrift ε) (fun _ ↦ σ ^ 2)
              (leftWell ε) y).ne'
            field_simp [hs'_ne]
        have hmid_bd : ∀ a₀, -2 ≤ a₀ → a₀ ≤ leftWell ε →
            ∫ y in a₀..leftWell ε, -deriv (h σ) y ≤
              κ σ * (4 * Real.sqrt (Real.pi / c₀) / σ) * H σ := fun a₀ ha₀ hal ↦ by
          have hxm2 := (leftWell_spec hε).1.1
          have hxm_lt0 : leftWell ε < 0 := (leftWell_spec hε).1.2.trans (by
            rw [xCrit_def]; exact neg_lt_zero.mpr (div_pos one_pos (Real.sqrt_pos.mpr
              (by norm_num))))
          have hlen : leftWell ε - a₀ ≤ 2 := by linarith
          calc ∫ y in a₀..leftWell ε, -deriv (h σ) y
              ≤ ∫ _ in a₀..leftWell ε,
                  (2 * κ σ * H σ / σ ^ 2) * (σ * Real.sqrt (Real.pi / c₀)) := by
                refine intervalIntegral.integral_mono_on hal
                  ((hhσ.continuous_deriv one_le_two).neg.intervalIntegrable _ _)
                  intervalIntegrable_const fun y hy ↦ ?_
                exact (hbound_y y hy.2).trans (mul_le_mul_of_nonneg_left
                  (integral_Iic_exp_neg_sub_quad_le hε hσ hy.2) (by positivity))
            _ = (leftWell ε - a₀) *
                  ((2 * κ σ * H σ / σ ^ 2) * (σ * Real.sqrt (Real.pi / c₀))) := by
                simp [intervalIntegral.integral_const, smul_eq_mul]; ring
            _ ≤ 2 * ((2 * κ σ * H σ / σ ^ 2) * (σ * Real.sqrt (Real.pi / c₀))) := by
                exact mul_le_mul_of_nonneg_right hlen (by positivity)
            _ = κ σ * (4 * Real.sqrt (Real.pi / c₀) / σ) * H σ := by
                field_simp [hσ.ne']; ring
        have hxm2 := (leftWell_spec hε).1.1
        rcases le_or_gt x (-2) with hx2 | h2x
        · have hadj := intervalIntegral.integral_add_adjacent_intervals
            ((hhσ.continuous_deriv one_le_two).neg.intervalIntegrable (μ := volume) x (-2))
            ((hhσ.continuous_deriv one_le_two).neg.intervalIntegrable
              (μ := volume) (-2) (leftWell ε))
          have htail : ∫ y in x..(-2 : ℝ), -deriv (h σ) y ≤ κ σ * (1 / 2) * H σ := by
            have hpt : ∫ y in x..(-2 : ℝ), -deriv (h σ) y ≤
                ∫ y in x..(-2 : ℝ), (4 * κ σ * H σ) * (-y)⁻¹ ^ 3 := by
              refine intervalIntegral.integral_mono_on hx2
                ((hhσ.continuous_deriv one_le_two).neg.intervalIntegrable _ _) ?_ fun y hy ↦ ?_
              · refine ContinuousOn.intervalIntegrable_of_Icc hx2 ?_
                refine continuousOn_const.mul ((ContinuousOn.inv₀
                  continuousOn_id.neg fun y hy ↦ by change -y ≠ 0; linarith [hy.2]).pow 3)
              · refine (hbound_y y (hy.2.trans hxm2.le)).trans ?_
                refine (mul_le_mul_of_nonneg_left
                  (integral_Iic_exp_neg_sub_tail_le hε hσ hy.2) (by positivity)).trans_eq ?_
                have hny : -y ≠ 0 := by linarith [hy.2]
                rw [inv_pow]
                field_simp [hσ.ne', hny]; ring
            have hftc_y : ∫ y in x..(-2 : ℝ), (-y)⁻¹ ^ 3 =
                (2 * ((-2 : ℝ) ^ 2))⁻¹ - (2 * (-x) ^ 2)⁻¹ := by
              have hda : ∀ y ∈ uIcc x (-2 : ℝ),
                  HasDerivAt (fun t : ℝ ↦ (2 * (-t) ^ 2)⁻¹) ((-y)⁻¹ ^ 3) y := fun y hy ↦ by
                rw [uIcc_of_le hx2] at hy
                have hny : -y ≠ 0 := by linarith [hy.2]
                have hd0 : HasDerivAt (fun t : ℝ ↦ 2 * (-t) ^ 2) (-4 * (-y)) y := by
                  have h1 : HasDerivAt (fun t : ℝ ↦ (-t) ^ 2) (2 * (-y) * (-1)) y :=
                    ((hasDerivAt_neg y).pow 2).congr_deriv (by ring)
                  exact (h1.const_mul 2).congr_deriv (by ring)
                refine (hd0.inv (by positivity)).congr_deriv ?_
                field_simp [hny]; ring
              refine (intervalIntegral.integral_eq_sub_of_hasDerivAt hda
                (ContinuousOn.intervalIntegrable_of_Icc hx2 ?_)).trans (by norm_num)
              exact (ContinuousOn.inv₀ continuousOn_id.neg fun y hy ↦ by
                change -y ≠ 0; linarith [hy.2]).pow 3
            have htail_le : (2 * ((-2 : ℝ) ^ 2))⁻¹ - (2 * (-x) ^ 2)⁻¹ ≤ (1 / 8 : ℝ) := by
              have hnn : 0 ≤ (2 * (-x) ^ 2)⁻¹ := by positivity
              linarith [show (2 * ((-2 : ℝ) ^ 2))⁻¹ = (1 / 8 : ℝ) by norm_num]
            rw [intervalIntegral.integral_const_mul, hftc_y] at hpt
            refine hpt.trans ?_
            linarith [mul_le_mul_of_nonneg_left htail_le (by positivity : 0 ≤ 4 * κ σ * H σ)]
          have hmid := hmid_bd (-2) le_rfl hxm2.le
          dsimp only [Pi.neg_apply] at hadj
          linarith
        · have hmid := hmid_bd x h2x.le hxl
          have hr_ext : κ σ * (4 * Real.sqrt (Real.pi / c₀) / σ) * H σ ≤
              κ σ * (1 / 2 + 4 * Real.sqrt (Real.pi / c₀) / σ) * H σ := by
            nlinarith [mul_nonneg hκ_pos.le hH_pos.le]
          linarith
      · have hle_x : h σ x ≤ h σ (leftWell ε) := hanti hb.1.le hxb hlx.le
        linarith
    have hH_le : H σ ≤ h σ (leftWell ε) + κ σ * (1 / 2 + 4 * Real.sqrt (Real.pi / c₀) / σ) * H σ :=
      csSup_le hS_ne fun _ ⟨x, hx, he⟩ ↦ he ▸ hle_left x hx
    refine ⟨?_, (div_le_one hH_pos).mpr hH_ge, hdiv_ge⟩
    rw [sub_le_iff_le_add]
    have hdiv := div_le_div_of_nonneg_right hH_le hH_pos.le
    rw [div_self hH_pos.ne', add_div, mul_div_cancel_right₀ _ hH_pos.ne'] at hdiv
    exact hdiv
  have hκ_upper : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      κ σ ≤ (σ ^ 2 / 2) / ((b - m₁) * (m₂ - leftWell ε) *
        Real.exp (2 * (foldPotential ε m₁ - foldPotential ε m₂) / σ ^ 2)) := by
    refine eventually_mem_nhdsWithin.mp <| hev_all.mono fun σ
        ⟨hκσ, hhσ, hb0σ, hposσ, _, heigσ⟩ (hσ : 0 < σ) ↦ ?_
    refine (dirichlet_eigenvalue_picone_le ε hσ.ne' hx₁_b hκσ hhσ hb0σ hposσ heigσ).trans ?_
    refine div_le_div_of_nonneg_left (div_nonneg (sq_nonneg σ) zero_le_two) (by positivity) ?_
    have hmul_le := mul_le_mul (hic_m₁ hσ) (hic_m₂ hσ.ne') (by positivity)
      (intervalIntegral.integral_nonneg hx₁_b.le fun _ _ ↦ (Real.exp_pos _).le)
    refine hmul_le.trans_eq' ?_
    have hexp : Real.exp (2 * (foldPotential ε m₁ - foldPotential ε m₂) / σ ^ 2) =
        Real.exp (2 * foldPotential ε m₁ / σ ^ 2) * Real.exp (-2 * foldPotential ε m₂ / σ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hr_tend : Tendsto (fun σ : ℝ ↦ κ σ * (1 / 2 + 4 * Real.sqrt (Real.pi / c₀) / σ))
      (𝓝[>] 0) (𝓝 0) := by
    set C₀ := (1 / 2 : ℝ) / ((b - m₁) * (m₂ - leftWell ε))
    have hC₀_pos : 0 < C₀ := by positivity
    have hκ_sq : ∀ᶠ σ in 𝓝[>] (0 : ℝ), 0 ≤ κ σ ∧ κ σ ≤ C₀ * σ ^ 2 :=
      eventually_mem_nhdsWithin.mp <| (hκ_nn.and hκ_upper).mono fun σ ⟨hnn, hup⟩ (hσ : 0 < σ) ↦ by
        refine ⟨hnn, hup.trans ?_⟩
        have hexp_ge : 1 ≤ Real.exp (2 * (foldPotential ε m₁ - foldPotential ε m₂) / σ ^ 2) :=
          Real.one_le_exp (div_nonneg (mul_nonneg zero_le_two hgap_tot.le) (sq_nonneg σ))
        have hden : (b - m₁) * (m₂ - leftWell ε) ≤
            (b - m₁) * (m₂ - leftWell ε) *
              Real.exp (2 * (foldPotential ε m₁ - foldPotential ε m₂) / σ ^ 2) :=
          le_mul_of_one_le_right (by positivity) hexp_ge
        calc (σ ^ 2 / 2) / ((b - m₁) * (m₂ - leftWell ε) *
              Real.exp (2 * (foldPotential ε m₁ - foldPotential ε m₂) / σ ^ 2))
            ≤ (σ ^ 2 / 2) / ((b - m₁) * (m₂ - leftWell ε)) :=
              div_le_div_of_nonneg_left (div_nonneg (sq_nonneg σ) zero_le_two) (by positivity) hden
          _ = C₀ * σ ^ 2 := by dsimp [C₀]; ring
    have hmaj_0 : Tendsto (fun σ : ℝ ↦
        C₀ * σ ^ 2 * (1 / 2) + C₀ * σ * (4 * Real.sqrt (Real.pi / c₀))) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun σ : ℝ ↦ C₀ * σ ^ 2 * (1 / 2)) (𝓝 0) (𝓝 0) := by
        simpa using (((continuous_pow 2).tendsto 0).const_mul C₀).mul_const (1 / 2 : ℝ)
      have h2 : Tendsto (fun σ : ℝ ↦ C₀ * σ * (4 * Real.sqrt (Real.pi / c₀))) (𝓝 0) (𝓝 0) := by
        simpa using ((continuous_id.tendsto 0).const_mul C₀).mul_const
          (4 * Real.sqrt (Real.pi / c₀))
      simpa using ((h1.add h2).mono_left nhdsWithin_le_nhds)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj_0
      (eventually_mem_nhdsWithin.mp <| hκ_nn.mono fun σ hnn (hσ : 0 < σ) ↦ by positivity)
      (eventually_mem_nhdsWithin.mp <| hκ_sq.mono fun σ ⟨_, hle⟩ (hσ : 0 < σ) ↦ by
        have hpos_f : 0 ≤ 1 / 2 + 4 * Real.sqrt (Real.pi / c₀) / σ := by positivity
        calc κ σ * (1 / 2 + 4 * Real.sqrt (Real.pi / c₀) / σ)
            ≤ (C₀ * σ ^ 2) * (1 / 2 + 4 * Real.sqrt (Real.pi / c₀) / σ) :=
              mul_le_mul_of_nonneg_right hle hpos_f
          _ = C₀ * σ ^ 2 * (1 / 2) + C₀ * σ * (4 * Real.sqrt (Real.pi / c₀)) := by
              field_simp [hσ.ne'])
  have hlow_lim : Tendsto (fun σ ↦ 1 - κ σ * (1 / 2 + 4 * Real.sqrt (Real.pi / c₀) / σ))
      (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hr_tend
  have hratio_lower : Tendsto (fun σ ↦ h σ (leftWell ε) / H σ) (𝓝[>] 0) (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds
      (hev_lower.mono fun _ hx ↦ hx.1) (hev_lower.mono fun _ hx ↦ hx.2.1)
  have hexp_lim : ∀ {g : ℝ}, 0 < g →
      Tendsto (fun σ : ℝ ↦ Real.exp (-2 * g / σ ^ 2)) (𝓝[>] 0) (𝓝 0) := fun {g} hg ↦ by
    have hpow : Tendsto (fun σ : ℝ ↦ -2 * g * (σ ^ 2)⁻¹) (𝓝[>] 0) atBot :=
      tendsto_inv_sq_nhdsGT_zero.const_mul_atTop_of_neg (by linarith)
    exact (Real.tendsto_exp_atBot.comp hpow).congr fun σ ↦ by simp [div_eq_mul_inv]
  have hfac1 : Tendsto (fun σ : ℝ ↦
      (∫ y in leftWell ε..b, Real.exp (2 * foldPotential ε y / σ ^ 2)) /
        (∫ y in x₁..b, Real.exp (2 * foldPotential ε y / σ ^ 2))) (𝓝[>] 0) (𝓝 1) := by
    have hsplit : ∀ {σ : ℝ}, 0 < σ →
        (∫ y in leftWell ε..b, Real.exp (2 * foldPotential ε y / σ ^ 2)) /
          (∫ y in x₁..b, Real.exp (2 * foldPotential ε y / σ ^ 2)) =
          1 + (∫ y in leftWell ε..x₁, Real.exp (2 * foldPotential ε y / σ ^ 2)) /
            (∫ y in x₁..b, Real.exp (2 * foldPotential ε y / σ ^ 2)) := fun {σ} hσ ↦ by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((continuous_exp_fold ε 2 σ).intervalIntegrable (μ := volume) (leftWell ε) x₁)
        ((continuous_exp_fold ε 2 σ).intervalIntegrable (μ := volume) x₁ b)
      have hden_pos : 0 < ∫ y in x₁..b, Real.exp (2 * foldPotential ε y / σ ^ 2) :=
        intervalIntegral.integral_pos hx₁_b (continuous_exp_fold ε 2 σ).continuousOn
          (fun _ _ ↦ (Real.exp_pos _).le) ⟨x₁, ⟨le_rfl, hx₁_b.le⟩, Real.exp_pos _⟩
      rw [← hadj, add_div, div_self hden_pos.ne', add_comm]
    have hrem_0 : Tendsto (fun σ : ℝ ↦
        (∫ y in leftWell ε..x₁, Real.exp (2 * foldPotential ε y / σ ^ 2)) /
          (∫ y in x₁..b, Real.exp (2 * foldPotential ε y / σ ^ 2))) (𝓝[>] 0) (𝓝 0) := by
      have hmaj : Tendsto (fun σ : ℝ ↦
          ((x₁ - leftWell ε) / (b - m₁)) * Real.exp (-2 * (foldPotential ε m₁ -
            foldPotential ε x₁) / σ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hexp_lim hgap1).const_mul ((x₁ - leftWell ε) / (b - m₁))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
        (eventually_mem_nhdsWithin.mono fun σ (hσ : 0 < σ) ↦ div_nonneg
          (intervalIntegral.integral_nonneg hxm_x₁.le fun _ _ ↦ (Real.exp_pos _).le)
          (intervalIntegral.integral_nonneg hx₁_b.le fun _ _ ↦ (Real.exp_pos _).le))
        (eventually_mem_nhdsWithin.mono fun σ (hσ : 0 < σ) ↦ ?_)
      have hnum : ∫ y in leftWell ε..x₁, Real.exp (2 * foldPotential ε y / σ ^ 2) ≤
          (x₁ - leftWell ε) * Real.exp (2 * foldPotential ε x₁ / σ ^ 2) := by
        have hc : ∫ _ in leftWell ε..x₁, Real.exp (2 * foldPotential ε x₁ / σ ^ 2) =
            (x₁ - leftWell ε) * Real.exp (2 * foldPotential ε x₁ / σ ^ 2) := by
          simp [intervalIntegral.integral_const, smul_eq_mul]
        rw [← hc]
        refine intervalIntegral.integral_mono_on hxm_x₁.le
          ((continuous_exp_fold ε 2 σ).intervalIntegrable _ _) intervalIntegrable_const
          fun y hy ↦ Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (hU_mono.monotoneOn ⟨hy.1, hy.2.trans (hx₁_b.le.trans hb.2)⟩
              ⟨hxm_x₁.le, hx₁_b.le.trans hb.2⟩ hy.2) zero_le_two) (sq_nonneg σ))
      calc (∫ y in leftWell ε..x₁, Real.exp (2 * foldPotential ε y / σ ^ 2)) /
            (∫ y in x₁..b, Real.exp (2 * foldPotential ε y / σ ^ 2))
          ≤ ((x₁ - leftWell ε) * Real.exp (2 * foldPotential ε x₁ / σ ^ 2)) /
              ((b - m₁) * Real.exp (2 * foldPotential ε m₁ / σ ^ 2)) :=
            div_le_div₀ (by positivity) hnum (by positivity) (hic_m₁ hσ)
        _ = ((x₁ - leftWell ε) / (b - m₁)) *
              Real.exp (-2 * (foldPotential ε m₁ - foldPotential ε x₁) / σ ^ 2) := by
            rw [mul_div_mul_comm, ← Real.exp_sub]
            congr 2; ring
    simpa using (tendsto_const_nhds.add hrem_0).congr'
      (eventually_mem_nhdsWithin.mono fun σ (hσ : 0 < σ) ↦ (hsplit hσ).symm)
  have hfac2 : Tendsto (fun σ : ℝ ↦
      (∫ z in Iic b, Real.exp (-2 * foldPotential ε z / σ ^ 2)) /
        (∫ z in Iic x₁, Real.exp (-2 * foldPotential ε z / σ ^ 2))) (𝓝[>] 0) (𝓝 1) := by
    have hsplit : ∀ {σ : ℝ}, σ ≠ 0 →
        (∫ z in Iic b, Real.exp (-2 * foldPotential ε z / σ ^ 2)) /
          (∫ z in Iic x₁, Real.exp (-2 * foldPotential ε z / σ ^ 2)) =
          1 + (∫ z in x₁..b, Real.exp (-2 * foldPotential ε z / σ ^ 2)) /
            (∫ z in Iic x₁, Real.exp (-2 * foldPotential ε z / σ ^ 2)) := fun {σ} hσ ↦ by
      have hint_b : IntegrableOn (fun z ↦ Real.exp (-2 * foldPotential ε z / σ ^ 2)) (Iic b) := by
        simpa using integrableOn_Iic_exp_neg_sub ε 0 hσ b
      have hsub := intervalIntegral.integral_Iic_sub_Iic
        (hint_b.mono_set (Iic_subset_Iic.mpr hx₁_b.le)) hint_b
      have hden_pos : 0 < ∫ z in Iic x₁, Real.exp (-2 * foldPotential ε z / σ ^ 2) :=
        setIntegral_Iic_pos_of_cont x₁ (continuous_exp_fold ε (-2) σ)
          (fun _ _ ↦ (Real.exp_pos _).le) ⟨x₁ - 1, by linarith, Real.exp_pos _⟩
          (by simpa using integrableOn_Iic_exp_neg_sub ε 0 hσ x₁)
      rw [eq_add_of_sub_eq' hsub, add_div, div_self hden_pos.ne']
    have hrem_0 : Tendsto (fun σ : ℝ ↦
        (∫ z in x₁..b, Real.exp (-2 * foldPotential ε z / σ ^ 2)) /
          (∫ z in Iic x₁, Real.exp (-2 * foldPotential ε z / σ ^ 2))) (𝓝[>] 0) (𝓝 0) := by
      have hmaj : Tendsto (fun σ : ℝ ↦
          ((b - x₁) / (m₂ - leftWell ε)) * Real.exp (-2 * (foldPotential ε x₁ -
            foldPotential ε m₂) / σ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hexp_lim hgap2).const_mul ((b - x₁) / (m₂ - leftWell ε))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
        (eventually_mem_nhdsWithin.mono fun σ _ ↦ div_nonneg
          (intervalIntegral.integral_nonneg hx₁_b.le fun _ _ ↦ (Real.exp_pos _).le)
          (integral_nonneg fun _ ↦ (Real.exp_pos _).le))
        (eventually_mem_nhdsWithin.mono fun σ (hσ : 0 < σ) ↦ ?_)
      have hnum : ∫ z in x₁..b, Real.exp (-2 * foldPotential ε z / σ ^ 2) ≤
          (b - x₁) * Real.exp (-2 * foldPotential ε x₁ / σ ^ 2) := by
        have hc : ∫ _ in x₁..b, Real.exp (-2 * foldPotential ε x₁ / σ ^ 2) =
            (b - x₁) * Real.exp (-2 * foldPotential ε x₁ / σ ^ 2) := by
          simp [intervalIntegral.integral_const, smul_eq_mul]
        rw [← hc]
        refine intervalIntegral.integral_mono_on hx₁_b.le
          ((continuous_exp_fold ε (-2) σ).intervalIntegrable _ _) intervalIntegrable_const
          fun z hz ↦ Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (sq_nonneg σ))
        have hU := hU_mono.monotoneOn ⟨hxm_x₁.le, hx₁_b.le.trans hb.2⟩
          ⟨hxm_x₁.le.trans hz.1, hz.2.trans hb.2⟩ hz.1
        linarith
      calc (∫ z in x₁..b, Real.exp (-2 * foldPotential ε z / σ ^ 2)) /
            (∫ z in Iic x₁, Real.exp (-2 * foldPotential ε z / σ ^ 2))
          ≤ ((b - x₁) * Real.exp (-2 * foldPotential ε x₁ / σ ^ 2)) /
              ((m₂ - leftWell ε) * Real.exp (-2 * foldPotential ε m₂ / σ ^ 2)) :=
            div_le_div₀ (by positivity) hnum (by positivity) (hic_m₂ hσ.ne')
        _ = ((b - x₁) / (m₂ - leftWell ε)) *
              Real.exp (-2 * (foldPotential ε x₁ - foldPotential ε m₂) / σ ^ 2) := by
            rw [mul_div_mul_comm, ← Real.exp_sub]
            congr 2; ring
    simpa using (tendsto_const_nhds.add hrem_0).congr'
      (eventually_mem_nhdsWithin.mono fun σ (hσ : 0 < σ) ↦ (hsplit hσ.ne').symm)
  have hupper_lim : Tendsto (fun σ : ℝ ↦
      ((∫ y in leftWell ε..b, Real.exp (2 * foldPotential ε y / σ ^ 2)) /
        (∫ y in x₁..b, Real.exp (2 * foldPotential ε y / σ ^ 2))) *
      ((∫ z in Iic b, Real.exp (-2 * foldPotential ε z / σ ^ 2)) /
        (∫ z in Iic x₁, Real.exp (-2 * foldPotential ε z / σ ^ 2)))) (𝓝[>] 0) (𝓝 1) := by
    simpa using hfac1.mul hfac2
  have hupper_bd : ∀ᶠ σ in 𝓝[>] (0 : ℝ), κ σ / foldFellerEscapeRate ε σ b ≤
      ((∫ y in leftWell ε..b, Real.exp (2 * foldPotential ε y / σ ^ 2)) /
        (∫ y in x₁..b, Real.exp (2 * foldPotential ε y / σ ^ 2))) *
      ((∫ z in Iic b, Real.exp (-2 * foldPotential ε z / σ ^ 2)) /
        (∫ z in Iic x₁, Real.exp (-2 * foldPotential ε z / σ ^ 2))) := by
    refine eventually_mem_nhdsWithin.mp <| hev_all.mono fun σ
        ⟨hκσ, hhσ, hb0σ, hposσ, _, heigσ⟩ (hσ : 0 < σ) ↦ ?_
    have hpic := dirichlet_eigenvalue_picone_le ε hσ.ne' hx₁_b hκσ hhσ hb0σ hposσ heigσ
    have hfer := foldFellerEscapeRate_eq ε hσ.ne' b
    have hfer_pos := foldFellerEscapeRate_pos hσ.ne' hb.1
    rw [div_le_iff₀ hfer_pos]
    refine hpic.trans_eq ?_
    rw [hfer]
    have hI1 : ∫ y in x₁..b, Real.exp (2 * foldPotential ε y / σ ^ 2) ≠ 0 :=
      (intervalIntegral.integral_pos hx₁_b (continuous_exp_fold ε 2 σ).continuousOn
        (fun _ _ ↦ (Real.exp_pos _).le) ⟨x₁, ⟨le_rfl, hx₁_b.le⟩, Real.exp_pos _⟩).ne'
    have hI2 : ∫ z in Iic x₁, Real.exp (-2 * foldPotential ε z / σ ^ 2) ≠ 0 :=
      (setIntegral_Iic_pos_of_cont x₁ (continuous_exp_fold ε (-2) σ)
        (fun _ _ ↦ (Real.exp_pos _).le) ⟨x₁ - 1, by linarith, Real.exp_pos _⟩
        (by simpa using integrableOn_Iic_exp_neg_sub ε 0 hσ.ne' x₁)).ne'
    have hI3 : ∫ y in leftWell ε..b, Real.exp (2 * foldPotential ε y / σ ^ 2) ≠ 0 :=
      (intervalIntegral.integral_pos hb.1 (continuous_exp_fold ε 2 σ).continuousOn
        (fun _ _ ↦ (Real.exp_pos _).le) ⟨leftWell ε, ⟨le_rfl, hb.1.le⟩, Real.exp_pos _⟩).ne'
    have hI4 : ∫ z in Iic b, Real.exp (-2 * foldPotential ε z / σ ^ 2) ≠ 0 :=
      (setIntegral_Iic_pos_of_cont b (continuous_exp_fold ε (-2) σ)
        (fun _ _ ↦ (Real.exp_pos _).le) ⟨b - 1, by linarith, Real.exp_pos _⟩
        (by simpa using integrableOn_Iic_exp_neg_sub ε 0 hσ.ne' b)).ne'
    have halg : ∀ a b c d e : ℝ, b ≠ 0 → c ≠ 0 → d ≠ 0 → e ≠ 0 →
        a / (b * c) = ((d / b) * (e / c)) * (a / (d * e)) := fun a b c d e hb hc hd he ↦ by
      field_simp
    exact halg (σ ^ 2 / 2) _ _ _ _ hI1 hI2 hI3 hI4
  have hdiv_1 : Tendsto (fun σ : ℝ ↦ κ σ / foldFellerEscapeRate ε σ b) (𝓝[>] 0) (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hratio_lower hupper_lim
      (hev_lower.mono fun _ hx ↦ hx.2.2) hupper_bd
  exact (isEquivalent_iff_tendsto_one (eventually_mem_nhdsWithin.mono fun σ (hσ : 0 < σ) ↦
    (foldFellerEscapeRate_pos hσ.ne' hb.1).ne')).mpr hdiv_1

/-- Full Matkowsky--Schuss Kramers asymptotic at $b = x_s^\epsilon$ (Eq. 126b):
any bounded-above positive $C^2$ Dirichlet eigenpair $(h_\sigma, \kappa(\sigma))$ on
$(-\infty, x_s^\epsilon]$ satisfies
$\kappa(\sigma) \sim 2 \Gamma_\pm(\epsilon) \exp(-\Delta\mathcal{V}_\pm(\epsilon)/\sigma^2)$
as $\sigma \to 0^+$. -/
theorem dirichlet_eigenvalue_saddlePoint_isEquivalent {ε : ℝ} (hε : |ε| < epsCrit)
    (κ : ℝ → ℝ) (h : ℝ → ℝ → ℝ)
    (hκ_nn : ∀ᶠ σ in 𝓝[>] (0 : ℝ), 0 ≤ κ σ)
    (hh : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ContDiff ℝ 2 (h σ))
    (hb0 : ∀ᶠ σ in 𝓝[>] (0 : ℝ), h σ (saddlePoint ε) = 0)
    (hpos : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ x < saddlePoint ε, 0 < h σ x)
    (hbdd : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∃ M : ℝ, ∀ x ≤ saddlePoint ε, h σ x ≤ M)
    (heig : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      ∀ x ≤ saddlePoint ε, foldGenerator ε σ (h σ) x = -κ σ * h σ x) :
    κ ~[𝓝[>] 0] (fun σ ↦ 2 * ekPrefactor ε * Real.exp (-quasipotentialBarrier ε / σ ^ 2)) :=
  (dirichlet_eigenvalue_isEquivalent_fellerEscapeRate hε
    ⟨(leftWell_lt_xCrit_lt_saddlePoint_lt_rightWell hε).1.trans
      (leftWell_lt_xCrit_lt_saddlePoint_lt_rightWell hε).2.1, le_rfl⟩
    κ h hκ_nn hh hb0 hpos hbdd heig).trans (foldFellerEscapeRate_saddlePoint_isEquivalent hε)

end DirichletEigenvalueKramersAsymptotics

end Papers.arxiv_2609_02614
end
end
