module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. E. Chorfi, A. Habbal, M. Jahid, L.
   Maniar, A. Ratnani, "Backward problem for a degenerate viscous Hamilton-Jacobi equation:
   stability and numerical identification", arXiv:2603.09509v1, https://arxiv.org/abs/2603.09509v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09509.LinearBackwardStability
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Backward Conditional Stability for Degenerate Viscous Hamilton-Jacobi Equations

Formalizes Section 3 of `arXiv:2603.09509`:
- the power-difference inequality `\eqref{kineq}` (`abs_rpow_sub_rpow_le`),
- nonlinear degenerate viscous Hamilton-Jacobi interior Hölder stability (`stabHJ`, Cases 1 and 2).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_09509

open MeasureTheory Set Filter TopologicalSpace intervalIntegral TauCeti.PDE
open scoped ENNReal Topology InnerProductSpace

/-! ### Power-difference inequality and $L^\infty$ forcing reduction -/

/-- Power-difference inequality `\eqref{kineq}` (`Identication_HJ.tex:567`):
$|x^q - y^q| \le q (x^{q-1} + y^{q-1}) |x - y|$ for all $q \ge 1$ and $x, y \ge 0$. -/
theorem abs_rpow_sub_rpow_le {q x y : ℝ} (hq : 1 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x ^ q - y ^ q| ≤ q * (x ^ (q - 1) + y ^ (q - 1)) * |x - y| := by
  have hordered : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v →
      v ^ q - u ^ q ≤ q * (u ^ (q - 1) + v ^ (q - 1)) * (v - u) := by
    intro u v hu huv
    rcases eq_or_lt_of_le huv with rfl | huv_lt
    · simp only [sub_self, mul_zero, le_refl]
    · rcases eq_or_lt_of_le hu with rfl | hu_pos
      · have hq0 : q ≠ 0 := by linarith
        have hv_pos : 0 < v := huv_lt
        rw [Real.zero_rpow hq0, sub_zero, sub_zero]
        have hpow_eq : v ^ q = v ^ (q - 1) * v := by
          conv_lhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add hv_pos, Real.rpow_one]
        have hsum_ge : v ^ (q - 1) ≤ (0 : ℝ) ^ (q - 1) + v ^ (q - 1) :=
          le_add_of_nonneg_left (Real.rpow_nonneg le_rfl _)
        calc v ^ q = 1 * v ^ (q - 1) * v := by rw [one_mul, hpow_eq]
          _ ≤ q * ((0 : ℝ) ^ (q - 1) + v ^ (q - 1)) * v := by gcongr
      · have hc_cont : ContinuousOn (fun t : ℝ ↦ t ^ q) (Set.Icc u v) :=
          (Real.continuous_rpow_const (by linarith)).continuousOn
        have hc_deriv : ∀ t ∈ Set.Ioo u v, HasDerivAt (fun t : ℝ ↦ t ^ q) (q * t ^ (q - 1)) t :=
          fun t _ ↦ Real.hasDerivAt_rpow_const (Or.inr hq)
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ _ huv_lt hc_cont hc_deriv
        have hc_le : c ^ (q - 1) ≤ u ^ (q - 1) + v ^ (q - 1) := by
          have hcv : c ^ (q - 1) ≤ v ^ (q - 1) :=
            Real.rpow_le_rpow (hu_pos.trans hc.1).le hc.2.le (sub_nonneg.mpr hq)
          linarith [Real.rpow_nonneg hu_pos.le (q - 1)]
        have hv_sub : 0 < v - u := sub_pos.mpr huv_lt
        rw [eq_div_iff hv_sub.ne'] at hslope
        rw [← hslope]
        nlinarith [mul_le_mul_of_nonneg_left hc_le (by linarith : 0 ≤ q)]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm x y, abs_sub_comm (x ^ q) (y ^ q),
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hx hxy (by linarith))),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hordered hx hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hy hyx (by linarith))),
      abs_of_nonneg (sub_nonneg.mpr hyx), add_comm (x ^ (q - 1))]
    exact hordered hy hyx

private theorem ae_ae_of_ae_prod_Ioo {T : ℝ} {P : ℝ × ℝ → Prop}
    (h : ∀ᵐ p ∂volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) T), P p) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) T),
      ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1), P (x, t) := by
  have hprod : ∀ᵐ p ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
      (volume.restrict (Set.Ioo (0 : ℝ) T))), P p := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := volume.restrict (Set.Ioo (0 : ℝ) T))
      (ν := volume.restrict (Set.Ioo (0 : ℝ) 1))).quasiMeasurePreserving.ae hprod)

private theorem memLp_top_ae_bound_Ioo {T : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : MemLp (fun p : ℝ × ℝ ↦ f p.1 p.2) ⊤
      (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) T))) :
    ∃ C_f : ℝ, 0 ≤ C_f ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) T),
      ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1), |f x t| ≤ C_f := by
  have hlt : eLpNorm (fun p : ℝ × ℝ ↦ f p.1 p.2) ⊤
      (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) T)) < ⊤ := hf.eLpNorm_lt_top
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at hlt
  let C_f : ℝ := (eLpNormEssSup (fun p : ℝ × ℝ ↦ f p.1 p.2)
    (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) T))).toReal
  refine ⟨C_f, ENNReal.toReal_nonneg,
    ae_ae_of_ae_prod_Ioo (T := T) (P := fun p ↦ |f p.1 p.2| ≤ C_f) ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := fun p : ℝ × ℝ ↦ f p.1 p.2)
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) T))] with p hp
  have hreal := ENNReal.toReal_mono hlt.ne hp
  rwa [toReal_eNorm, Real.norm_eq_abs] at hreal

private theorem integrable_invWeightMeasure_iff {a : ℝ → ℝ} {g : ℝ → ℝ} :
    Integrable g (invWeightMeasure a) ↔
      Integrable g ((volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal (a x)⁻¹)) := by
  rw [invWeightMeasure_def]

private theorem integrableOn_sq_div_of_L2InvWeight {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (u : L2InvWeight a) :
    IntegrableOn (fun x ↦ ((u : ℝ → ℝ) x) ^ 2 / a x) (Set.Ioo 0 1) := by
  have hint : Integrable (fun x ↦ ((u : ℝ → ℝ) x) ^ 2) (invWeightMeasure a) := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp u).integrable_norm_pow two_ne_zero
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (a x)⁻¹) (volume.restrict (Set.Ioo 0 1)) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable ha.aemeasurable_inv
  have hflt : ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), ENNReal.ofReal (a x)⁻¹ < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hvol := (integrable_withDensity_iff_integrable_smul₀' hmeas hflt).mp
    (integrable_invWeightMeasure_iff.mp hint)
  refine hvol.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [ENNReal.toReal_ofReal (inv_pos.mpr (ha.pos x hx)).le, smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem vhj_holder_stability_of_forcing_bound {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T t₀ M₁ C₁ C₂ : ℝ} (hT : 0 < T) (ht₀ : t₀ ∈ Set.Ioo 0 T) (hM₁ : 0 < M₁) :
    ∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ y : SpaceTimeH2H1 ha T,
      ‖y.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ≤ 2 * M₁ →
      (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        ‖(y.timeDerivL2 - y.aSecondDerivLp) t‖ ^ 2 ≤
          C₁ * ‖y.derivLp t‖ ^ 2 + C₂ * ‖y.valueL2 t‖ ^ 2) →
      ‖y.atL2 hT ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩‖ ≤
        C * (‖y.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ θ +
          ‖y.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖) := by
  obtain ⟨C_bulk, hC_bulk, lam₀, hlam₀, hsharp⟩ := carlemanEstimate_sharp
  let lam : ℝ := max lam₀ (2 * C_bulk * C₁) + 1
  have hlam : lam₀ < lam := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hlam_pos : 0 < lam := hlam₀.trans hlam
  have hC₁_le : 2 * C_bulk * C₁ ≤ lam := (le_max_right _ _).trans (by linarith)
  obtain ⟨s₀, hs₀, C_bdry, hC_bdry, hcar⟩ := hsharp hT lam hlam
  let s₁ : ℝ := max s₀ (2 * C_bulk * C₂ / lam ^ 2 + 1)
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le hs₀ (le_max_left _ _)
  obtain ⟨C, hC, θ, hθ, hhold⟩ := holder_of_carlemanBulkLHS
    (a := a) (ha := ha) (C_bdry := 2 * C_bdry) hT ht₀
    (by positivity : 0 < 2 * M₁) hlam_pos hs₁_pos (by positivity : 0 < 2 * C_bdry)
  refine ⟨C, hC, θ, hθ, fun y hyM hF_bd ↦ hhold y hyM fun s hs ↦ ?_⟩
  have hs0 : s₀ ≤ s := (le_max_left _ _).trans hs
  have hs_pos : 0 < s := hs₁_pos.trans_le hs
  have hC₂_le : 2 * C_bulk * C₂ ≤ s * lam ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hlam_pos)).mp
      ((le_trans (by linarith) (le_max_right s₀ (2 * C_bulk * C₂ / lam ^ 2 + 1))).trans hs)
  let F := y.timeDerivL2 - y.aSecondDerivLp
  have hcar' := hcar s hs0 y F (isLinearBackwardSol_iff _ _ _ |>.mpr rfl)
  have hint_F : IntegrableOn (fun t ↦ s * carlemanWeight lam t * ‖F t‖ ^ 2 *
      Real.exp (2 * s * carlemanWeight lam t)) (Set.Ioo 0 T) :=
    ((integrableOn_carlemanWeight_norm_sq hT lam (2 * s) 1 F).const_mul s).congr
      (Eventually.of_forall fun t ↦ by simp only [pow_one]; ring)
  have hint_b := integrableOn_carlemanBulk hT lam s y
  have hbulk_mono : C_bulk * (∫ t in Set.Ioo 0 T, s * carlemanWeight lam t * ‖F t‖ ^ 2 *
        Real.exp (2 * s * carlemanWeight lam t)) ≤
      (1 / 2 : ℝ) * carlemanBulkLHS T a lam s y := by
    rw [carlemanBulkLHS_def, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_mono_ae (hint_F.const_mul C_bulk)
      (hint_b.const_mul (1 / 2 : ℝ)) ?_
    filter_upwards [hF_bd, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    have hφ_ge : 1 ≤ carlemanWeight lam t := one_le_carlemanWeight hlam_pos.le hmem.1.le
    have hφ_pos : 0 ≤ carlemanWeight lam t := (carlemanWeight_pos _ _).le
    have hφ_sq : carlemanWeight lam t ≤ carlemanWeight lam t ^ 2 := by nlinarith
    have h1 : C_bulk * (s * carlemanWeight lam t * (C₁ * ‖y.derivLp t‖ ^ 2)) ≤
        (1 / 2 : ℝ) * (s * lam * carlemanWeight lam t * ‖y.derivLp t‖ ^ 2) := by
      have : C_bulk * C₁ ≤ (1 / 2 : ℝ) * lam := by linarith
      have : 0 ≤ s * carlemanWeight lam t * ‖y.derivLp t‖ ^ 2 := by positivity
      calc C_bulk * (s * carlemanWeight lam t * (C₁ * ‖y.derivLp t‖ ^ 2))
          = (C_bulk * C₁) * (s * carlemanWeight lam t * ‖y.derivLp t‖ ^ 2) := by ring
        _ ≤ ((1 / 2 : ℝ) * lam) * (s * carlemanWeight lam t * ‖y.derivLp t‖ ^ 2) :=
            mul_le_mul_of_nonneg_right ‹_› ‹_›
        _ = _ := by ring
    have h2 : C_bulk * (s * carlemanWeight lam t * (C₂ * ‖y.valueL2 t‖ ^ 2)) ≤
        (1 / 2 : ℝ) * (s ^ 2 * lam ^ 2 * carlemanWeight lam t ^ 2 * ‖y.valueL2 t‖ ^ 2) := by
      have hcc : C_bulk * C₂ ≤ (1 / 2 : ℝ) * (s * lam ^ 2) := by linarith
      have hterm1 : C_bulk * (s * carlemanWeight lam t * (C₂ * ‖y.valueL2 t‖ ^ 2)) ≤
          (1 / 2 : ℝ) * (s * lam ^ 2) * (s * carlemanWeight lam t * ‖y.valueL2 t‖ ^ 2) := by
        have : 0 ≤ s * carlemanWeight lam t * ‖y.valueL2 t‖ ^ 2 := by positivity
        calc C_bulk * (s * carlemanWeight lam t * (C₂ * ‖y.valueL2 t‖ ^ 2))
            = (C_bulk * C₂) * (s * carlemanWeight lam t * ‖y.valueL2 t‖ ^ 2) := by ring
          _ ≤ ((1 / 2 : ℝ) * (s * lam ^ 2)) * (s * carlemanWeight lam t * ‖y.valueL2 t‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hcc ‹_›
      have hterm2 : (1 / 2 : ℝ) * (s * lam ^ 2) * (s * carlemanWeight lam t * ‖y.valueL2 t‖ ^ 2) ≤
          (1 / 2 : ℝ) * (s ^ 2 * lam ^ 2 * carlemanWeight lam t ^ 2 * ‖y.valueL2 t‖ ^ 2) := by
        have : 0 ≤ (1 / 2 : ℝ) * (s ^ 2 * lam ^ 2 * ‖y.valueL2 t‖ ^ 2) := by positivity
        calc (1 / 2 : ℝ) * (s * lam ^ 2) * (s * carlemanWeight lam t * ‖y.valueL2 t‖ ^ 2)
            = carlemanWeight lam t * ((1 / 2 : ℝ) * (s ^ 2 * lam ^ 2 * ‖y.valueL2 t‖ ^ 2)) := by
              ring
          _ ≤ carlemanWeight lam t ^ 2 *
                ((1 / 2 : ℝ) * (s ^ 2 * lam ^ 2 * ‖y.valueL2 t‖ ^ 2)) :=
              mul_le_mul_of_nonneg_right hφ_sq ‹_›
          _ = _ := by ring
      exact hterm1.trans hterm2
    have hnn_ta : 0 ≤ ‖y.timeDerivL2 t‖ ^ 2 + ‖y.aSecondDerivLp t‖ ^ 2 := by positivity
    have h3 : C_bulk * (s * carlemanWeight lam t * ‖F t‖ ^ 2) ≤
        (1 / 2 : ℝ) * (‖y.timeDerivL2 t‖ ^ 2 + ‖y.aSecondDerivLp t‖ ^ 2 +
          s * lam * carlemanWeight lam t * ‖y.derivLp t‖ ^ 2 +
          s ^ 2 * lam ^ 2 * carlemanWeight lam t ^ 2 * ‖y.valueL2 t‖ ^ 2) := by
      have hFt : C_bulk * (s * carlemanWeight lam t * ‖F t‖ ^ 2) ≤
          C_bulk * (s * carlemanWeight lam t * (C₁ * ‖y.derivLp t‖ ^ 2 + C₂ * ‖y.valueL2 t‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity)) hC_bulk.le
      linarith
    calc C_bulk * (s * carlemanWeight lam t * ‖F t‖ ^ 2 * Real.exp (2 * s * carlemanWeight lam t))
        = C_bulk * (s * carlemanWeight lam t * ‖F t‖ ^ 2) *
            Real.exp (2 * s * carlemanWeight lam t) := by ring
      _ ≤ (1 / 2 : ℝ) * (‖y.timeDerivL2 t‖ ^ 2 + ‖y.aSecondDerivLp t‖ ^ 2 +
            s * lam * carlemanWeight lam t * ‖y.derivLp t‖ ^ 2 +
            s ^ 2 * lam ^ 2 * carlemanWeight lam t ^ 2 * ‖y.valueL2 t‖ ^ 2) *
            Real.exp (2 * s * carlemanWeight lam t) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = _ := by ring
  linarith

private theorem vhj_pointwise_forcing_eq_and_deriv {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T q : ℝ} {b c d G : ℝ → ℝ → ℝ} {u v : SpaceTimeH2H1 ha T}
    (hu : IsVHJSol T q b c d G u) (hv : IsVHJSol T q b c d G v) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) T),
      ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        ((((u - v).timeDerivL2 - (u - v).aSecondDerivLp) t : ℝ → ℝ) x =
            -(b x t / q) *
                (|((u.derivLp t : ℝ → ℝ) x)| ^ q - |((v.derivLp t : ℝ → ℝ) x)| ^ q) -
              d x t * (((u - v).derivLp t : ℝ → ℝ) x) -
              c x t * (((u - v).valueL2 t : ℝ → ℝ) x)) ∧
          (((u - v).derivLp t : ℝ → ℝ) x =
            (u.derivLp t : ℝ → ℝ) x - (v.derivLp t : ℝ → ℝ) x) := by
  let y := u - v
  let F := y.timeDerivL2 - y.aSecondDerivLp
  rw [isVHJSol_iff] at hu hv
  filter_upwards [hu, hv, Lp.coeFn_sub y.timeDerivL2 y.aSecondDerivLp,
    Lp.coeFn_sub u.timeDerivL2 v.timeDerivL2, Lp.coeFn_sub u.aSecondDerivLp v.aSecondDerivLp,
    Lp.coeFn_sub u.derivLp v.derivLp, Lp.coeFn_sub u.valueL2 v.valueL2]
    with t hut hvt hFt hyt hya hyd hyval
  have hy_t : (y.timeDerivL2 t : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)]
      fun x ↦ (u.timeDerivL2 t : ℝ → ℝ) x - (v.timeDerivL2 t : ℝ → ℝ) x := by
    have : y.timeDerivL2 t = u.timeDerivL2 t - v.timeDerivL2 t := by
      simpa [y, Pi.sub_apply] using hyt
    rw [this]; exact ha.ae_invWeightMeasure_iff.mp (Lp.coeFn_sub _ _)
  have hy_a : (y.aSecondDerivLp t : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)]
      fun x ↦ (u.aSecondDerivLp t : ℝ → ℝ) x - (v.aSecondDerivLp t : ℝ → ℝ) x := by
    have : y.aSecondDerivLp t = u.aSecondDerivLp t - v.aSecondDerivLp t := by
      simpa [y, Pi.sub_apply] using hya
    rw [this]; exact ha.ae_invWeightMeasure_iff.mp (Lp.coeFn_sub _ _)
  have hy_d : (y.derivLp t : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)]
      fun x ↦ (u.derivLp t : ℝ → ℝ) x - (v.derivLp t : ℝ → ℝ) x := by
    have : y.derivLp t = u.derivLp t - v.derivLp t := by simpa [y, Pi.sub_apply] using hyd
    rw [this]; exact Lp.coeFn_sub _ _
  have hy_v : (y.valueL2 t : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)]
      fun x ↦ (u.valueL2 t : ℝ → ℝ) x - (v.valueL2 t : ℝ → ℝ) x := by
    have : y.valueL2 t = u.valueL2 t - v.valueL2 t := by simpa [y, Pi.sub_apply] using hyval
    rw [this]; exact ha.ae_invWeightMeasure_iff.mp (Lp.coeFn_sub _ _)
  have hF_ae : (F t : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)]
      fun x ↦ (y.timeDerivL2 t : ℝ → ℝ) x - (y.aSecondDerivLp t : ℝ → ℝ) x := by
    have : F t = y.timeDerivL2 t - y.aSecondDerivLp t := hFt
    rw [this]; exact ha.ae_invWeightMeasure_iff.mp (Lp.coeFn_sub _ _)
  filter_upwards [hut, hvt, hy_t, hy_a, hy_d, hy_v, hF_ae] with x hux hvx htx hax hdx hvx' hFx
  refine ⟨?_, hdx⟩
  rw [hFx, htx, hax, hdx, hvx']; linarith [hux, hvx]

private theorem sq_div_le_of_abs_le_sqrt_mul {F_val a_val yx_val y_val A B : ℝ}
    (ha_pos : 0 < a_val)
    (habs : |F_val| ≤ A * Real.sqrt a_val * |yx_val| + B * |y_val|) :
    F_val ^ 2 / a_val ≤ (2 * A ^ 2) * yx_val ^ 2 + (2 * B ^ 2) * (y_val ^ 2 / a_val) := by
  have hsq1 : F_val ^ 2 ≤ (A * Real.sqrt a_val * |yx_val| + B * |y_val|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hsq2 : (A * Real.sqrt a_val * |yx_val| + B * |y_val|) ^ 2 ≤
      2 * (A * Real.sqrt a_val * |yx_val|) ^ 2 + 2 * (B * |y_val|) ^ 2 := by
    nlinarith [sq_nonneg (A * Real.sqrt a_val * |yx_val| - B * |y_val|)]
  have hsq_F : F_val ^ 2 ≤ 2 * A ^ 2 * a_val * yx_val ^ 2 + 2 * B ^ 2 * y_val ^ 2 := by
    calc F_val ^ 2 ≤ _ := hsq1.trans hsq2
      _ = _ := by rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha_pos.le, sq_abs, sq_abs]; ring
  calc F_val ^ 2 / a_val
      ≤ (2 * A ^ 2 * a_val * yx_val ^ 2 + 2 * B ^ 2 * y_val ^ 2) / a_val :=
        div_le_div_of_nonneg_right hsq_F ha_pos.le
    _ = (2 * A ^ 2) * yx_val ^ 2 + (2 * B ^ 2) * (y_val ^ 2 / a_val) := by
        field_simp [ha_pos.ne']

private theorem vhj_L2_forcing_bound_of_ae {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T C₁ C₂ : ℝ} (y : SpaceTimeH2H1 ha T)
    (hpt : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) T),
      ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        (((y.timeDerivL2 - y.aSecondDerivLp) t : ℝ → ℝ) x) ^ 2 / a x ≤
          C₁ * ((y.derivLp t : ℝ → ℝ) x) ^ 2 + C₂ * (((y.valueL2 t : ℝ → ℝ) x) ^ 2 / a x)) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) T),
      ‖(y.timeDerivL2 - y.aSecondDerivLp) t‖ ^ 2 ≤
        C₁ * ‖y.derivLp t‖ ^ 2 + C₂ * ‖y.valueL2 t‖ ^ 2 := by
  let F := y.timeDerivL2 - y.aSecondDerivLp
  filter_upwards [hpt] with t hpt_t
  have hL : ‖F t‖ ^ 2 = ∫ x in Set.Ioo 0 1, ((F t : ℝ → ℝ) x) ^ 2 / a x :=
    ha.norm_sq_eq_integral (F t)
  have hD : ‖y.derivLp t‖ ^ 2 = ∫ x in Set.Ioo 0 1, ((y.derivLp t : ℝ → ℝ) x) ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (y.derivLp t)]
    simp only [Real.norm_eq_abs, sq_abs]
  have hV : ‖y.valueL2 t‖ ^ 2 = ∫ x in Set.Ioo 0 1, ((y.valueL2 t : ℝ → ℝ) x) ^ 2 / a x :=
    ha.norm_sq_eq_integral (y.valueL2 t)
  have hint_l := integrableOn_sq_div_of_L2InvWeight ha (F t)
  have hint_d : IntegrableOn (fun x ↦ ((y.derivLp t : ℝ → ℝ) x) ^ 2) (Set.Ioo 0 1) := by
    rw [IntegrableOn]
    simpa [Real.norm_eq_abs, sq_abs] using
      (Lp.memLp (y.derivLp t)).integrable_norm_pow two_ne_zero
  have hint_v := integrableOn_sq_div_of_L2InvWeight ha (y.valueL2 t)
  have hmono := MeasureTheory.integral_mono_ae hint_l
    ((hint_d.const_mul C₁).add (hint_v.const_mul C₂)) hpt_t
  simp only [Pi.add_apply] at hmono
  rw [MeasureTheory.integral_add (hint_d.const_mul C₁) (hint_v.const_mul C₂),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
  rwa [hL, hD, hV]

/-- Conditional Hölder stability for the nonlinear degenerate viscous Hamilton-Jacobi equation
(`Identication_HJ.tex:538-551`, Theorem `stabHJ`, Case 1). -/
theorem vhj_holder_stability_case1 {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T t₀ q M₁ C_bd K : ℝ} (hT : 0 < T) (ht₀ : t₀ ∈ Set.Ioo 0 T) (hq : 1 ≤ q)
    (hM₁ : 0 < M₁) (hK : 0 < K) {b c d G : ℝ → ℝ → ℝ}
    (hc : MemLp (fun p : ℝ × ℝ ↦ c p.1 p.2) ⊤ (volume.restrict (Set.Ioo 0 1 ×ˢ Set.Ioo 0 T)))
    (hbd : ∀ᵐ p ∂volume.restrict (Set.Ioo 0 1 ×ˢ Set.Ioo 0 T),
      |b p.1 p.2| + |d p.1 p.2| ≤ C_bd * Real.sqrt (a p.1)) :
    ∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ u v : SpaceTimeH2H1 ha T,
      IsVHJSol T q b c d G u → IsVHJSol T q b c d G v →
      ‖u.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ≤ M₁ →
      ‖v.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ≤ M₁ →
      (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1),
        |((u.derivLp t : ℝ → ℝ) x)| ≤ K) →
      (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1),
        |((v.derivLp t : ℝ → ℝ) x)| ≤ K) →
      ‖u.atL2 hT ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩ -
          v.atL2 hT ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩‖ ≤
        C * (‖u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩ -
              v.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ θ +
            ‖u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩ -
              v.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖) := by
  obtain ⟨C_c, hCc_nn, hcae⟩ := memLp_top_ae_bound_Ioo hc
  let A : ℝ := C_bd * (2 * K ^ (q - 1) + 1)
  obtain ⟨C, hC, θ, hθ, hhold⟩ := vhj_holder_stability_of_forcing_bound
    (a := a) (C₁ := 2 * A ^ 2) (C₂ := 2 * C_c ^ 2) ha hT ht₀ hM₁
  refine ⟨C, hC, θ, hθ, fun u v hu hv huM hvM hu_bd hv_bd ↦ ?_⟩
  let y := u - v
  have hyM : ‖y.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ≤ 2 * M₁ := by
    rw [SpaceTimeH2H1.atH1_sub]; exact (norm_sub_le _ _).trans (by linarith)
  have hpt : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) T),
      ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        (((y.timeDerivL2 - y.aSecondDerivLp) t : ℝ → ℝ) x) ^ 2 / a x ≤
          (2 * A ^ 2) * ((y.derivLp t : ℝ → ℝ) x) ^ 2 +
            (2 * C_c ^ 2) * (((y.valueL2 t : ℝ → ℝ) x) ^ 2 / a x) := by
    filter_upwards [vhj_pointwise_forcing_eq_and_deriv ha hu hv, hu_bd, hv_bd, hcae,
      ae_ae_of_ae_prod_Ioo hbd] with t hF_t hub hvb hct hbdt
    filter_upwards [hF_t, hub, hvb, hct, hbdt, ae_restrict_mem measurableSet_Ioo]
      with x ⟨hFx_eq, hdx⟩ hux_bd hvx_bd hcx hbdx hmem
    have hq_pos : 0 < q := by linarith
    have hkin := abs_rpow_sub_rpow_le hq (abs_nonneg ((u.derivLp t : ℝ → ℝ) x))
      (abs_nonneg ((v.derivLp t : ℝ → ℝ) x))
    have huK := Real.rpow_le_rpow (abs_nonneg _) hux_bd (sub_nonneg.mpr hq)
    have hvK := Real.rpow_le_rpow (abs_nonneg _) hvx_bd (sub_nonneg.mpr hq)
    have hdiff : abs (|((u.derivLp t : ℝ → ℝ) x)| - |((v.derivLp t : ℝ → ℝ) x)|) ≤
        |((y.derivLp t : ℝ → ℝ) x)| := by rw [hdx]; exact abs_abs_sub_abs_le_abs_sub _ _
    have hr_bd : |(b x t / q) * (|((u.derivLp t : ℝ → ℝ) x)| ^ q -
          |((v.derivLp t : ℝ → ℝ) x)| ^ q)| ≤
        |b x t| * (2 * K ^ (q - 1)) * |((y.derivLp t : ℝ → ℝ) x)| := by
      rw [abs_mul, abs_div, abs_of_pos hq_pos]
      calc |b x t| / q * |(|((u.derivLp t : ℝ → ℝ) x)| ^ q - |((v.derivLp t : ℝ → ℝ) x)| ^ q)|
          ≤ |b x t| / q * (q * (K ^ (q - 1) + K ^ (q - 1)) * |((y.derivLp t : ℝ → ℝ) x)|) := by
            have h1 : |(|((u.derivLp t : ℝ → ℝ) x)| ^ q - |((v.derivLp t : ℝ → ℝ) x)| ^ q)| ≤
                q * (K ^ (q - 1) + K ^ (q - 1)) * |((y.derivLp t : ℝ → ℝ) x)| :=
              hkin.trans (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add huK hvK) hq_pos.le)
                hdiff (abs_nonneg _) (by positivity))
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = |b x t| * (2 * K ^ (q - 1)) * |((y.derivLp t : ℝ → ℝ) x)| := by
            field_simp [hq_pos.ne']; ring
    have hb_le : |b x t| ≤ C_bd * Real.sqrt (a x) := by linarith [abs_nonneg (d x t), hbdx]
    have hd_le : |d x t| ≤ C_bd * Real.sqrt (a x) := by linarith [abs_nonneg (b x t), hbdx]
    have habs_F : |(((y.timeDerivL2 - y.aSecondDerivLp) t : ℝ → ℝ) x)| ≤
        A * Real.sqrt (a x) * |((y.derivLp t : ℝ → ℝ) x)| + C_c * |((y.valueL2 t : ℝ → ℝ) x)| := by
      have htri : |(((y.timeDerivL2 - y.aSecondDerivLp) t : ℝ → ℝ) x)| ≤
          |(b x t / q) * (|((u.derivLp t : ℝ → ℝ) x)| ^ q - |((v.derivLp t : ℝ → ℝ) x)| ^ q)| +
          |d x t| * |((y.derivLp t : ℝ → ℝ) x)| + |c x t| * |((y.valueL2 t : ℝ → ℝ) x)| := by
        rw [hFx_eq]
        refine (abs_sub _ _).trans (add_le_add ?_ (abs_mul _ _).le)
        refine (abs_sub _ _).trans (add_le_add ?_ (abs_mul _ _).le)
        rw [neg_mul, abs_neg]
      have hK_nn : 0 ≤ 2 * K ^ (q - 1) := by positivity
      have hbr : |b x t| * (2 * K ^ (q - 1)) * |((y.derivLp t : ℝ → ℝ) x)| ≤
          C_bd * Real.sqrt (a x) * (2 * K ^ (q - 1)) * |((y.derivLp t : ℝ → ℝ) x)| := by gcongr
      have hdr : |d x t| * |((y.derivLp t : ℝ → ℝ) x)| ≤
          C_bd * Real.sqrt (a x) * |((y.derivLp t : ℝ → ℝ) x)| := by gcongr
      have hcr : |c x t| * |((y.valueL2 t : ℝ → ℝ) x)| ≤ C_c * |((y.valueL2 t : ℝ → ℝ) x)| := by
        gcongr
      dsimp only [A]; linarith
    exact sq_div_le_of_abs_le_sqrt_mul (ha.pos x hmem) habs_F
  rw [← SpaceTimeH2H1.atL2_sub, ← SpaceTimeH2H1.atH1_sub]
  exact hhold y hyM (vhj_L2_forcing_bound_of_ae ha y hpt)

/-- Conditional Hölder stability for the nonlinear degenerate viscous Hamilton-Jacobi equation
(`Identication_HJ.tex:538-551`, Theorem `stabHJ`, Case 2). -/
theorem vhj_holder_stability_case2 {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T t₀ q M₁ C_bd K : ℝ} (hT : 0 < T) (ht₀ : t₀ ∈ Set.Ioo 0 T) (hq : 1 ≤ q)
    (hM₁ : 0 < M₁) (hK : 0 < K) {b c d G : ℝ → ℝ → ℝ}
    (hb : MemLp (fun p : ℝ × ℝ ↦ b p.1 p.2) ⊤ (volume.restrict (Set.Ioo 0 1 ×ˢ Set.Ioo 0 T)))
    (hc : MemLp (fun p : ℝ × ℝ ↦ c p.1 p.2) ⊤ (volume.restrict (Set.Ioo 0 1 ×ˢ Set.Ioo 0 T)))
    (hd : ∀ᵐ p ∂volume.restrict (Set.Ioo 0 1 ×ˢ Set.Ioo 0 T),
      |d p.1 p.2| ≤ C_bd * Real.sqrt (a p.1)) :
    ∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ u v : SpaceTimeH2H1 ha T,
      IsVHJSol T q b c d G u → IsVHJSol T q b c d G v →
      ‖u.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ≤ M₁ →
      ‖v.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ≤ M₁ →
      (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1),
        |((u.derivLp t : ℝ → ℝ) x)| ^ (q - 1) / Real.sqrt (a x) ≤ K) →
      (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1),
        |((v.derivLp t : ℝ → ℝ) x)| ^ (q - 1) / Real.sqrt (a x) ≤ K) →
      ‖u.atL2 hT ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩ -
          v.atL2 hT ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩‖ ≤
        C * (‖u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩ -
              v.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ θ +
            ‖u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩ -
              v.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖) := by
  obtain ⟨C_b, hCb_nn, hbae⟩ := memLp_top_ae_bound_Ioo hb
  obtain ⟨C_c, hCc_nn, hcae⟩ := memLp_top_ae_bound_Ioo hc
  let A : ℝ := 2 * C_b * K + C_bd
  obtain ⟨C, hC, θ, hθ, hhold⟩ := vhj_holder_stability_of_forcing_bound
    (a := a) (C₁ := 2 * A ^ 2) (C₂ := 2 * C_c ^ 2) ha hT ht₀ hM₁
  refine ⟨C, hC, θ, hθ, fun u v hu hv huM hvM hu_bd hv_bd ↦ ?_⟩
  let y := u - v
  have hyM : ‖y.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ≤ 2 * M₁ := by
    rw [SpaceTimeH2H1.atH1_sub]; exact (norm_sub_le _ _).trans (by linarith)
  have hpt : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) T),
      ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        (((y.timeDerivL2 - y.aSecondDerivLp) t : ℝ → ℝ) x) ^ 2 / a x ≤
          (2 * A ^ 2) * ((y.derivLp t : ℝ → ℝ) x) ^ 2 +
            (2 * C_c ^ 2) * (((y.valueL2 t : ℝ → ℝ) x) ^ 2 / a x) := by
    filter_upwards [vhj_pointwise_forcing_eq_and_deriv ha hu hv, hu_bd, hv_bd, hbae, hcae,
      ae_ae_of_ae_prod_Ioo hd] with t hF_t hub hvb hbt hct hdt
    filter_upwards [hF_t, hub, hvb, hbt, hct, hdt, ae_restrict_mem measurableSet_Ioo]
      with x ⟨hFx_eq, hdx⟩ hux_bd hvx_bd hbx hcx hdx_bd hmem
    have ha_pos : 0 < a x := ha.pos x hmem
    have hsqa_pos : 0 < Real.sqrt (a x) := Real.sqrt_pos.mpr ha_pos
    have hq_pos : 0 < q := by linarith
    have hkin := abs_rpow_sub_rpow_le hq (abs_nonneg ((u.derivLp t : ℝ → ℝ) x))
      (abs_nonneg ((v.derivLp t : ℝ → ℝ) x))
    have hu_a : |((u.derivLp t : ℝ → ℝ) x)| ^ (q - 1) ≤ K * Real.sqrt (a x) :=
      (div_le_iff₀ hsqa_pos).mp hux_bd
    have hv_a : |((v.derivLp t : ℝ → ℝ) x)| ^ (q - 1) ≤ K * Real.sqrt (a x) :=
      (div_le_iff₀ hsqa_pos).mp hvx_bd
    have hdiff : abs (|((u.derivLp t : ℝ → ℝ) x)| - |((v.derivLp t : ℝ → ℝ) x)|) ≤
        |((y.derivLp t : ℝ → ℝ) x)| := by rw [hdx]; exact abs_abs_sub_abs_le_abs_sub _ _
    have hr_bd : |(b x t / q) * (|((u.derivLp t : ℝ → ℝ) x)| ^ q -
          |((v.derivLp t : ℝ → ℝ) x)| ^ q)| ≤
        2 * C_b * K * Real.sqrt (a x) * |((y.derivLp t : ℝ → ℝ) x)| := by
      rw [abs_mul, abs_div, abs_of_pos hq_pos]
      calc |b x t| / q * |(|((u.derivLp t : ℝ → ℝ) x)| ^ q - |((v.derivLp t : ℝ → ℝ) x)| ^ q)|
          ≤ |b x t| / q * (q * (K * Real.sqrt (a x) + K * Real.sqrt (a x)) *
              |((y.derivLp t : ℝ → ℝ) x)|) := by
            have h1 : |(|((u.derivLp t : ℝ → ℝ) x)| ^ q - |((v.derivLp t : ℝ → ℝ) x)| ^ q)| ≤
                q * (K * Real.sqrt (a x) + K * Real.sqrt (a x)) * |((y.derivLp t : ℝ → ℝ) x)| :=
              hkin.trans (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hu_a hv_a) hq_pos.le)
                hdiff (abs_nonneg _) (by positivity))
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = |b x t| * (2 * K * Real.sqrt (a x) * |((y.derivLp t : ℝ → ℝ) x)|) := by
            field_simp [hq_pos.ne']; ring
        _ ≤ C_b * (2 * K * Real.sqrt (a x) * |((y.derivLp t : ℝ → ℝ) x)|) := by gcongr
        _ = _ := by ring
    have habs_F : |(((y.timeDerivL2 - y.aSecondDerivLp) t : ℝ → ℝ) x)| ≤
        A * Real.sqrt (a x) * |((y.derivLp t : ℝ → ℝ) x)| + C_c * |((y.valueL2 t : ℝ → ℝ) x)| := by
      have htri : |(((y.timeDerivL2 - y.aSecondDerivLp) t : ℝ → ℝ) x)| ≤
          |(b x t / q) * (|((u.derivLp t : ℝ → ℝ) x)| ^ q - |((v.derivLp t : ℝ → ℝ) x)| ^ q)| +
          |d x t| * |((y.derivLp t : ℝ → ℝ) x)| + |c x t| * |((y.valueL2 t : ℝ → ℝ) x)| := by
        rw [hFx_eq]
        refine (abs_sub _ _).trans (add_le_add ?_ (abs_mul _ _).le)
        refine (abs_sub _ _).trans (add_le_add ?_ (abs_mul _ _).le)
        rw [neg_mul, abs_neg]
      have hdr : |d x t| * |((y.derivLp t : ℝ → ℝ) x)| ≤
          C_bd * Real.sqrt (a x) * |((y.derivLp t : ℝ → ℝ) x)| := by gcongr
      have hcr : |c x t| * |((y.valueL2 t : ℝ → ℝ) x)| ≤ C_c * |((y.valueL2 t : ℝ → ℝ) x)| := by
        gcongr
      dsimp only [A]; linarith
    exact sq_div_le_of_abs_le_sqrt_mul ha_pos habs_F
  rw [← SpaceTimeH2H1.atL2_sub, ← SpaceTimeH2H1.atH1_sub]
  exact hhold y hyM (vhj_L2_forcing_bound_of_ae ha y hpt)

end Papers.arxiv_2603_09509
