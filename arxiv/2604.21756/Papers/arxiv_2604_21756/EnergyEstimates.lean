module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gossrin Jean-Marc Bomisso, Ali Ouattara
   Kouma, Marie Esther Anassé, "Maximum principle and local stability for a class of coupled
   nonlinear thermo--reaction--phase systems", arXiv:2604.21756,
   https://arxiv.org/abs/2604.21756. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21756.EnergyCoercivity

import TauCeti.Analysis.Sobolev.W1p.Basic

/-!
# Perturbation Energy Dissipation Estimates (Theorem 4.3, Steps 1–4)

Formalizes Steps 1–4 of Theorem 4.3 of `arXiv:2604.21756`:
* `Papers.arxiv_2604_21756.stability_step1_thermal`: Thermal estimate (`\eqref{eq3}`).
* `Papers.arxiv_2604_21756.stability_step2_chemical` and
  `Papers.arxiv_2604_21756.stability_step2_chemical_damped`: Chemical estimate
  (`\eqref{eq:v-est}`) with equilibrium reaction damping via Lemma 4.2 (`reaction_lipschitz_bound`).
* `Papers.arxiv_2604_21756.stability_step3_phase`: Phase estimate (`\eqref{eq:w-est}`).
* `Papers.arxiv_2604_21756.stability_step4_cross_terms`: Gradient cross-term Young absorption
  (`\eqref{eq6}`–`\eqref{eq8}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_21756

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Energy Dissipation Steps 1–4 -/

section EnergyEstimates

variable {N : ℕ}

private lemma w1p_value_sub_const_ae
    {Ω_open : Opens (EuclideanSpace ℝ (Fin N))}
    [IsFiniteMeasure (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))]
    (f : TauCeti.W1p volume Ω_open 2) (a : ℝ) :
    ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      TauCeti.W1p.value (f - (TauCeti.W1p.const a : TauCeti.W1p volume Ω_open 2)) x =
        TauCeti.W1p.value f x - a := by
  filter_upwards [TauCeti.W1p.value_sub_ae f
      (TauCeti.W1p.const a : TauCeti.W1p volume Ω_open 2),
    Lp.coeFn_const (2 : ℝ≥0∞) (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))) a]
    with x hs hc
  rw [hs, Pi.sub_apply, TauCeti.W1p.value_const, hc, Function.const_apply]

/-- **Theorem 4.3, Step 1 (`\eqref{eq3}`, Thermal estimate)**: Testing the perturbation
temperature equation with $u(t)$ gives
$$\rho c_p \int_\Omega \partial_t u\, u\,dx + k_* \|\nabla u\|_{L^2(\Omega)}^2 \le
\alpha L_c \int_\Omega \partial_t v\, u\,dx + \alpha L_\phi \int_\Omega \partial_t w\, u\,dx.$$ -/
theorem stability_step1_thermal
    {Ω_open : Opens (EuclideanSpace ℝ (Fin N))}
    [IsFiniteMeasure (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))]
    {ρ c_p d_c τ_φ ε lam β γ α L_c L_φ θ_bar k_star k_sup 𝒯 : ℝ}
    {k K_d K_r F : ℝ → ℝ} {H_ext : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    {c₀ φ₀ : TauCeti.W1p volume Ω_open 2}
    {θ c φ : ℝ → TauCeti.W1p volume Ω_open 2}
    {dt_θ dt_c dt_φ :
      ℝ → Lp ℝ 2 (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))}
    (hk_star : 0 < k_star) (hk_sup : 0 < k_sup)
    (hk_bounds : ∀ s : ℝ, k_star ≤ k s ∧ k s ≤ k_sup)
    (hk_c1 : ContDiff ℝ 1 k)
    (hH7 : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin N), H_ext t x = 0)
    (h_sol : IsThermoReactionPhaseSolution Ω_open ρ c_p d_c τ_φ ε lam β γ α L_c L_φ
      k K_d K_r F H_ext θ₀ c₀ φ₀ 𝒯 θ c φ dt_θ dt_c dt_φ) :
    ∀ t ∈ Set.Ioo 0 𝒯,
      let u := θ t - (TauCeti.W1p.const θ_bar : TauCeti.W1p volume Ω_open 2)
      (∫ x in Ω_open, (ρ * c_p) * dt_θ t x * TauCeti.W1p.value u x) +
        k_star * ‖TauCeti.W1p.gradient u‖ ^ 2 ≤
        ∫ x in Ω_open,
          (α * L_c * dt_c t x + α * L_φ * dt_φ t x) * TauCeti.W1p.value u x := by
  let μ := volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))
  intro t ht
  dsimp only
  let u := θ t - (TauCeti.W1p.const θ_bar : TauCeti.W1p volume Ω_open 2)
  have hweak := h_sol.1.2.1 t ht u
  have hgu : ⇑(TauCeti.W1p.gradient u) =ᵐ[μ] ⇑(TauCeti.W1p.gradient (θ t)) := by
    have h1 : ⇑(TauCeti.W1p.gradient (θ t -
        (TauCeti.W1p.const θ_bar : TauCeti.W1p volume Ω_open 2))) =ᵐ[μ]
        TauCeti.W1p.gradient (θ t) -
          TauCeti.W1p.gradient (TauCeti.W1p.const θ_bar : TauCeti.W1p volume Ω_open 2) := by
      simpa only [← TauCeti.W1p.gradientL_apply, map_sub] using
        Lp.coeFn_sub (TauCeti.W1p.gradient (θ t))
          (TauCeti.W1p.gradient (TauCeti.W1p.const θ_bar : TauCeti.W1p volume Ω_open 2))
    filter_upwards [h1, Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) 2 μ] with x hx hz
    change ⇑(TauCeti.W1p.gradient (θ t -
      (TauCeti.W1p.const θ_bar : TauCeti.W1p volume Ω_open 2))) x = _
    rw [hx, Pi.sub_apply, TauCeti.W1p.gradient_const, hz, Pi.zero_apply, sub_zero]
  have hdiff_ge :
      k_star * ‖TauCeti.W1p.gradient u‖ ^ 2 ≤
        ∫ x in Ω_open, k (TauCeti.W1p.value (φ t) x) *
          ⟪TauCeti.W1p.gradient (θ t) x, TauCeti.W1p.gradient u x⟫_ℝ := by
    have hnorm_sq : ‖TauCeti.W1p.gradient u‖ ^ 2 =
        ∫ x in Ω_open, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq _)
    rw [hnorm_sq, ← integral_const_mul]
    refine integral_mono_ae
      (((Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq).const_mul k_star)
      (integrable_bdd_mul_inner
        (hk_c1.continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (TauCeti.W1p.value (φ t))))
        (fun x _ ↦ abs_le.mpr
          ⟨by linarith [(hk_bounds (TauCeti.W1p.value (φ t) x)).1, hk_star, hk_sup],
            (hk_bounds _).2⟩)
        (TauCeti.W1p.gradient (θ t)) (TauCeti.W1p.gradient u)) ?_
    filter_upwards [hgu] with x hgx
    rw [← hgx, real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right (hk_bounds _).1 (sq_nonneg _)
  have hrhs :
      (∫ x in Ω_open,
        (H_ext t x + α * L_c * dt_c t x + α * L_φ * dt_φ t x) * TauCeti.W1p.value u x) =
      ∫ x in Ω_open,
        (α * L_c * dt_c t x + α * L_φ * dt_φ t x) * TauCeti.W1p.value u x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hH7 t x, zero_add]
  linarith

/-- **Theorem 4.3, Step 2 (`\eqref{eq:v-est}`, Chemical estimate)**: Testing the perturbation
chemical equation with $v(t)$ and applying Lemma 4.2 + Young's inequality gives, for any
$\eta > 0$,
$$\int_\Omega \partial_t v\, v\,dx + d_c \|\nabla v\|_{L^2(\Omega)}^2 \le
\eta \|u\|_{L^2(\Omega)}^2 + \left(L_R + \frac{L_R^2}{4\eta}\right)\|v\|_{L^2(\Omega)}^2.$$ -/
theorem stability_step2_chemical
    {Ω_open : Opens (EuclideanSpace ℝ (Fin N))}
    [IsFiniteMeasure (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))]
    {ρ c_p d_c τ_φ ε lam β γ α L_c L_φ θ_bar c_bar L_R η 𝒯 : ℝ}
    {k K_d K_r F : ℝ → ℝ} {H_ext : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    {c₀ φ₀ : TauCeti.W1p volume Ω_open 2}
    {θ c φ : ℝ → TauCeti.W1p volume Ω_open 2}
    {dt_θ dt_c dt_φ :
      ℝ → Lp ℝ 2 (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))}
    (hL_R : 0 < L_R) (hη : 0 < η)
    (hK : HasKineticRateBounds K_d K_r)
    (hH8_R : reactionRate β γ K_d K_r θ_bar c_bar = 0)
    (hθ_pos : ∀ t ∈ Set.Ioo 0 𝒯,
      ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
        0 < TauCeti.W1p.value (θ t) x)
    (hR_lip : ∀ t ∈ Set.Ioo 0 𝒯,
      ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
        |reactionRate β γ K_d K_r (TauCeti.W1p.value (θ t) x) (TauCeti.W1p.value (c t) x) -
          reactionRate β γ K_d K_r θ_bar c_bar| ≤
        L_R * (|TauCeti.W1p.value (θ t) x - θ_bar| + |TauCeti.W1p.value (c t) x - c_bar|))
    (h_sol : IsThermoReactionPhaseSolution Ω_open ρ c_p d_c τ_φ ε lam β γ α L_c L_φ
      k K_d K_r F H_ext θ₀ c₀ φ₀ 𝒯 θ c φ dt_θ dt_c dt_φ) :
    ∀ t ∈ Set.Ioo 0 𝒯,
      let u := θ t - (TauCeti.W1p.const θ_bar : TauCeti.W1p volume Ω_open 2)
      let v := c t - (TauCeti.W1p.const c_bar : TauCeti.W1p volume Ω_open 2)
      (∫ x in Ω_open, dt_c t x * TauCeti.W1p.value v x) +
        d_c * ‖TauCeti.W1p.gradient v‖ ^ 2 ≤
        η * ‖TauCeti.W1p.value u‖ ^ 2 + (L_R + L_R ^ 2 / (4 * η)) * ‖TauCeti.W1p.value v‖ ^ 2 := by
  let μ := volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))
  intro t ht
  dsimp only
  let u := θ t - (TauCeti.W1p.const θ_bar : TauCeti.W1p volume Ω_open 2)
  let v := c t - (TauCeti.W1p.const c_bar : TauCeti.W1p volume Ω_open 2)
  have hweak := h_sol.2.1.2.1 t ht v
  have hgv : ⇑(TauCeti.W1p.gradient v) =ᵐ[μ] ⇑(TauCeti.W1p.gradient (c t)) := by
    have h1 : ⇑(TauCeti.W1p.gradient (c t -
        (TauCeti.W1p.const c_bar : TauCeti.W1p volume Ω_open 2))) =ᵐ[μ]
        TauCeti.W1p.gradient (c t) -
          TauCeti.W1p.gradient (TauCeti.W1p.const c_bar : TauCeti.W1p volume Ω_open 2) := by
      simpa only [← TauCeti.W1p.gradientL_apply, map_sub] using
        Lp.coeFn_sub (TauCeti.W1p.gradient (c t))
          (TauCeti.W1p.gradient (TauCeti.W1p.const c_bar : TauCeti.W1p volume Ω_open 2))
    filter_upwards [h1, Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) 2 μ] with x hx hz
    change ⇑(TauCeti.W1p.gradient (c t -
      (TauCeti.W1p.const c_bar : TauCeti.W1p volume Ω_open 2))) x = _
    rw [hx, Pi.sub_apply, TauCeti.W1p.gradient_const, hz, Pi.zero_apply, sub_zero]
  have hdiff_eq :
      (∫ x in Ω_open, d_c * ⟪TauCeti.W1p.gradient (c t) x, TauCeti.W1p.gradient v x⟫_ℝ) =
      d_c * ‖TauCeti.W1p.gradient v‖ ^ 2 := by
    have hnorm_sq : ‖TauCeti.W1p.gradient v‖ ^ 2 =
        ∫ x in Ω_open, ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient v x⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    rw [hnorm_sq, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hgv] with x hgx
    rw [← hgx]
  have hdt_eq :
      (∫ x in Ω_open, 1 * dt_c t x * TauCeti.W1p.value v x) =
      ∫ x in Ω_open, dt_c t x * TauCeti.W1p.value v x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have hu_ae : ∀ᵐ x ∂μ, TauCeti.W1p.value u x = TauCeti.W1p.value (θ t) x - θ_bar :=
    w1p_value_sub_const_ae (θ t) θ_bar
  have hv_ae : ∀ᵐ x ∂μ, TauCeti.W1p.value v x = TauCeti.W1p.value (c t) x - c_bar :=
    w1p_value_sub_const_ae (c t) c_bar
  have hint_dom : Integrable (fun x ↦
      η * (TauCeti.W1p.value u x) ^ 2 + (L_R + L_R ^ 2 / (4 * η)) * (TauCeti.W1p.value v x) ^ 2)
      μ :=
    (((Lp.memLp (TauCeti.W1p.value u)).integrable_sq).const_mul η).add
      (((Lp.memLp (TauCeti.W1p.value v)).integrable_sq).const_mul (L_R + L_R ^ 2 / (4 * η)))
  have hpt : ∀ᵐ x ∂μ,
      (-β * K_d (TauCeti.W1p.value (θ t) x) * TauCeti.W1p.value (c t) x +
        γ * K_r (TauCeti.W1p.value (θ t) x) * (1 - TauCeti.W1p.value (c t) x)) *
        TauCeti.W1p.value v x ≤
      η * (TauCeti.W1p.value u x) ^ 2 +
        (L_R + L_R ^ 2 / (4 * η)) * (TauCeti.W1p.value v x) ^ 2 := by
    filter_upwards [hR_lip t ht, hu_ae, hv_ae] with x hlip hux hvx
    have hR_eq : -β * K_d (TauCeti.W1p.value (θ t) x) * TauCeti.W1p.value (c t) x +
        γ * K_r (TauCeti.W1p.value (θ t) x) * (1 - TauCeti.W1p.value (c t) x) =
        reactionRate β γ K_d K_r (TauCeti.W1p.value (θ t) x) (TauCeti.W1p.value (c t) x) -
          reactionRate β γ K_d K_r θ_bar c_bar := by
      rw [hH8_R, sub_zero]; rfl
    rw [hR_eq]
    have habs_R : |reactionRate β γ K_d K_r (TauCeti.W1p.value (θ t) x)
        (TauCeti.W1p.value (c t) x) - reactionRate β γ K_d K_r θ_bar c_bar| ≤
        L_R * (|TauCeti.W1p.value u x| + |TauCeti.W1p.value v x|) := by
      rwa [hux, hvx]
    have hprod_le :
        (reactionRate β γ K_d K_r (TauCeti.W1p.value (θ t) x) (TauCeti.W1p.value (c t) x) -
          reactionRate β γ K_d K_r θ_bar c_bar) * TauCeti.W1p.value v x ≤
        L_R * |TauCeti.W1p.value u x| * |TauCeti.W1p.value v x| +
          L_R * (TauCeti.W1p.value v x) ^ 2 := by
      have h1 := le_abs_self ((reactionRate β γ K_d K_r (TauCeti.W1p.value (θ t) x)
        (TauCeti.W1p.value (c t) x) - reactionRate β γ K_d K_r θ_bar c_bar) *
        TauCeti.W1p.value v x)
      rw [abs_mul] at h1
      have h2 := mul_le_mul_of_nonneg_right habs_R (abs_nonneg (TauCeti.W1p.value v x))
      have h3 : L_R * (|TauCeti.W1p.value u x| + |TauCeti.W1p.value v x|) *
          |TauCeti.W1p.value v x| =
          L_R * |TauCeti.W1p.value u x| * |TauCeti.W1p.value v x| +
            L_R * (TauCeti.W1p.value v x) ^ 2 := by
        have hsv : |TauCeti.W1p.value v x| * |TauCeti.W1p.value v x| =
            (TauCeti.W1p.value v x) ^ 2 := by
          rw [← sq, sq_abs]
        calc
          L_R * (|TauCeti.W1p.value u x| + |TauCeti.W1p.value v x|) * |TauCeti.W1p.value v x| =
              L_R * |TauCeti.W1p.value u x| * |TauCeti.W1p.value v x| +
                L_R * (|TauCeti.W1p.value v x| * |TauCeti.W1p.value v x|) := by ring
          _ = L_R * |TauCeti.W1p.value u x| * |TauCeti.W1p.value v x| +
                L_R * (TauCeti.W1p.value v x) ^ 2 := by rw [hsv]
      linarith
    have hyoung : L_R * |TauCeti.W1p.value u x| * |TauCeti.W1p.value v x| ≤
        η * (TauCeti.W1p.value u x) ^ 2 + (L_R ^ 2 / (4 * η)) * (TauCeti.W1p.value v x) ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt η * |TauCeti.W1p.value u x| -
          (L_R / (2 * Real.sqrt η)) * |TauCeti.W1p.value v x|) ^ 2 := sq_nonneg _
      have hs : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hη.le
      have hs_ne : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
      have hexp :
          (Real.sqrt η * |TauCeti.W1p.value u x| -
            (L_R / (2 * Real.sqrt η)) * |TauCeti.W1p.value v x|) ^ 2 =
          (Real.sqrt η * Real.sqrt η) * (TauCeti.W1p.value u x) ^ 2 -
            L_R * |TauCeti.W1p.value u x| * |TauCeti.W1p.value v x| +
            (L_R ^ 2 / (4 * (Real.sqrt η * Real.sqrt η))) * (TauCeti.W1p.value v x) ^ 2 := by
        have hsu : |TauCeti.W1p.value u x| ^ 2 = (TauCeti.W1p.value u x) ^ 2 := sq_abs _
        have hsv : |TauCeti.W1p.value v x| ^ 2 = (TauCeti.W1p.value v x) ^ 2 := sq_abs _
        rw [← hsu, ← hsv]
        field_simp [hs_ne]; ring
      rw [hexp, hs] at hsq
      linarith
    linarith
  have hint_l : Integrable (fun x ↦
      (-β * K_d (TauCeti.W1p.value (θ t) x) * TauCeti.W1p.value (c t) x +
        γ * K_r (TauCeti.W1p.value (θ t) x) * (1 - TauCeti.W1p.value (c t) x)) *
        TauCeti.W1p.value v x) μ := by
    have hKd_meas : AEStronglyMeasurable (fun x ↦ K_d (TauCeti.W1p.value (θ t) x)) μ := by
      have hm : Measurable (fun r : ℝ ↦ if hr : r ∈ Set.Ioi (0 : ℝ) then K_d r else 0) :=
        Measurable.dite (f := fun x : Set.Ioi (0 : ℝ) ↦ K_d x.1)
          (g := fun _ : {r : ℝ // r ∉ Set.Ioi (0 : ℝ)} ↦ (0 : ℝ))
          (continuousOn_iff_continuous_domRestrict.mp hK.1.continuousOn).measurable
          measurable_const measurableSet_Ioi
      refine (hm.comp_aemeasurable (Lp.aestronglyMeasurable (TauCeti.W1p.value (θ t))).aemeasurable
        |>.aestronglyMeasurable).congr ?_
      filter_upwards [hθ_pos t ht] with x hx
      simp [hx]
    have hKr_meas : AEStronglyMeasurable (fun x ↦ K_r (TauCeti.W1p.value (θ t) x)) μ := by
      have hm : Measurable (fun r : ℝ ↦ if hr : r ∈ Set.Ioi (0 : ℝ) then K_r r else 0) :=
        Measurable.dite (f := fun x : Set.Ioi (0 : ℝ) ↦ K_r x.1)
          (g := fun _ : {r : ℝ // r ∉ Set.Ioi (0 : ℝ)} ↦ (0 : ℝ))
          (continuousOn_iff_continuous_domRestrict.mp hK.2.1.continuousOn).measurable
          measurable_const measurableSet_Ioi
      refine (hm.comp_aemeasurable (Lp.aestronglyMeasurable (TauCeti.W1p.value (θ t))).aemeasurable
        |>.aestronglyMeasurable).congr ?_
      filter_upwards [hθ_pos t ht] with x hx
      simp [hx]
    have hmeas : AEStronglyMeasurable (fun x ↦
        (-β * K_d (TauCeti.W1p.value (θ t) x) * TauCeti.W1p.value (c t) x +
          γ * K_r (TauCeti.W1p.value (θ t) x) * (1 - TauCeti.W1p.value (c t) x)) *
          TauCeti.W1p.value v x) μ :=
      (((hKd_meas.const_mul (-β)).mul (Lp.aestronglyMeasurable (TauCeti.W1p.value (c t)))).add
        ((hKr_meas.const_mul γ).mul
          (aestronglyMeasurable_const.sub (Lp.aestronglyMeasurable (TauCeti.W1p.value (c t)))))).mul
        (Lp.aestronglyMeasurable (TauCeti.W1p.value v))
    refine hint_dom.norm.mono' hmeas ?_
    filter_upwards [hpt, hR_lip t ht, hu_ae, hv_ae] with x hpt_x hlip hux hvx
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (mul_nonneg hη.le (sq_nonneg _))
        (mul_nonneg (by positivity) (sq_nonneg _))),
      abs_le]
    refine ⟨?_, hpt_x⟩
    have hR_eq : -β * K_d (TauCeti.W1p.value (θ t) x) * TauCeti.W1p.value (c t) x +
        γ * K_r (TauCeti.W1p.value (θ t) x) * (1 - TauCeti.W1p.value (c t) x) =
        reactionRate β γ K_d K_r (TauCeti.W1p.value (θ t) x) (TauCeti.W1p.value (c t) x) -
          reactionRate β γ K_d K_r θ_bar c_bar := by
      rw [hH8_R, sub_zero]; rfl
    rw [hR_eq]
    have habs_R : |reactionRate β γ K_d K_r (TauCeti.W1p.value (θ t) x)
        (TauCeti.W1p.value (c t) x) - reactionRate β γ K_d K_r θ_bar c_bar| ≤
        L_R * (|TauCeti.W1p.value u x| + |TauCeti.W1p.value v x|) := by
      rwa [hux, hvx]
    have hprod_ge : -(L_R * |TauCeti.W1p.value u x| * |TauCeti.W1p.value v x| +
        L_R * (TauCeti.W1p.value v x) ^ 2) ≤
        (reactionRate β γ K_d K_r (TauCeti.W1p.value (θ t) x) (TauCeti.W1p.value (c t) x) -
          reactionRate β γ K_d K_r θ_bar c_bar) * TauCeti.W1p.value v x := by
      have h1 := neg_abs_le ((reactionRate β γ K_d K_r (TauCeti.W1p.value (θ t) x)
        (TauCeti.W1p.value (c t) x) - reactionRate β γ K_d K_r θ_bar c_bar) *
        TauCeti.W1p.value v x)
      rw [abs_mul] at h1
      have h2 := mul_le_mul_of_nonneg_right habs_R (abs_nonneg (TauCeti.W1p.value v x))
      have h3 : L_R * (|TauCeti.W1p.value u x| + |TauCeti.W1p.value v x|) *
          |TauCeti.W1p.value v x| =
          L_R * |TauCeti.W1p.value u x| * |TauCeti.W1p.value v x| +
            L_R * (TauCeti.W1p.value v x) ^ 2 := by
        have hsv : |TauCeti.W1p.value v x| * |TauCeti.W1p.value v x| =
            (TauCeti.W1p.value v x) ^ 2 := by
          rw [← sq, sq_abs]
        calc
          L_R * (|TauCeti.W1p.value u x| + |TauCeti.W1p.value v x|) * |TauCeti.W1p.value v x| =
              L_R * |TauCeti.W1p.value u x| * |TauCeti.W1p.value v x| +
                L_R * (|TauCeti.W1p.value v x| * |TauCeti.W1p.value v x|) := by ring
          _ = L_R * |TauCeti.W1p.value u x| * |TauCeti.W1p.value v x| +
                L_R * (TauCeti.W1p.value v x) ^ 2 := by rw [hsv]
      linarith
    have hyoung : L_R * |TauCeti.W1p.value u x| * |TauCeti.W1p.value v x| ≤
        η * (TauCeti.W1p.value u x) ^ 2 + (L_R ^ 2 / (4 * η)) * (TauCeti.W1p.value v x) ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt η * |TauCeti.W1p.value u x| -
          (L_R / (2 * Real.sqrt η)) * |TauCeti.W1p.value v x|) ^ 2 := sq_nonneg _
      have hs : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hη.le
      have hs_ne : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
      have hexp :
          (Real.sqrt η * |TauCeti.W1p.value u x| -
            (L_R / (2 * Real.sqrt η)) * |TauCeti.W1p.value v x|) ^ 2 =
          (Real.sqrt η * Real.sqrt η) * (TauCeti.W1p.value u x) ^ 2 -
            L_R * |TauCeti.W1p.value u x| * |TauCeti.W1p.value v x| +
            (L_R ^ 2 / (4 * (Real.sqrt η * Real.sqrt η))) * (TauCeti.W1p.value v x) ^ 2 := by
        have hsu : |TauCeti.W1p.value u x| ^ 2 = (TauCeti.W1p.value u x) ^ 2 := sq_abs _
        have hsv : |TauCeti.W1p.value v x| ^ 2 = (TauCeti.W1p.value v x) ^ 2 := sq_abs _
        rw [← hsu, ← hsv]
        field_simp [hs_ne]; ring
      rw [hexp, hs] at hsq
      linarith
    linarith
  have hrhs_mono := integral_mono_ae hint_l hint_dom hpt
  have hint_dom_eq :
      (∫ x in Ω_open,
        (η * (TauCeti.W1p.value u x) ^ 2 +
          (L_R + L_R ^ 2 / (4 * η)) * (TauCeti.W1p.value v x) ^ 2)) =
      η * ‖TauCeti.W1p.value u‖ ^ 2 + (L_R + L_R ^ 2 / (4 * η)) * ‖TauCeti.W1p.value v‖ ^ 2 := by
    rw [integral_add
      (((Lp.memLp (TauCeti.W1p.value u)).integrable_sq).const_mul η)
      (((Lp.memLp (TauCeti.W1p.value v)).integrable_sq).const_mul (L_R + L_R ^ 2 / (4 * η))),
      integral_const_mul, integral_const_mul,
      ← lp_two_norm_sq_eq_integral_sq, ← lp_two_norm_sq_eq_integral_sq]
  linarith

/-- **Theorem 4.3, Step 2 (`\eqref{eq:v-est}`, Damped chemical estimate)**: Splitting
$\mathcal{R}(\theta, c) - \mathcal{R}(\bar\theta, \bar c) =
-(\beta K_d(\theta) + \gamma K_r(\theta)) v + (\mathcal{R}(\theta, \bar c) -
\mathcal{R}(\bar\theta, \bar c))$ and applying Lemma 4.2 (`reaction_lipschitz_bound`) at
$(\theta, \bar c)$ yields $L_R > 0$ such that for any $\eta > 0$,
$$\int_\Omega \partial_t v\, v\,dx + d_c \|\nabla v\|_{L^2(\Omega)}^2 +
\int_\Omega \bigl(\beta K_d(\theta) + \gamma K_r(\theta)\bigr) v^2\,dx \le
\eta \|u\|_{L^2(\Omega)}^2 + \frac{L_R^2}{4\eta}\|v\|_{L^2(\Omega)}^2.$$ -/
theorem stability_step2_chemical_damped
    {Ω_open : Opens (EuclideanSpace ℝ (Fin N))}
    [IsFiniteMeasure (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))]
    {ρ c_p d_c τ_φ ε lam β γ α L_c L_φ θ_min θ_max θ_bar c_bar η 𝒯 : ℝ}
    {k K_d K_r F : ℝ → ℝ} {H_ext : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    {c₀ φ₀ : TauCeti.W1p volume Ω_open 2}
    {θ c φ : ℝ → TauCeti.W1p volume Ω_open 2}
    {dt_θ dt_c dt_φ :
      ℝ → Lp ℝ 2 (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))}
    (hβ : 0 < β) (hγ : 0 < γ) (hη : 0 < η)
    (hK : HasKineticRateBounds K_d K_r)
    (hH8_R : reactionRate β γ K_d K_r θ_bar c_bar = 0)
    (hθ_bounds : 0 < θ_min ∧ θ_min ≤ θ_max ∧
      ∀ t ∈ Set.Ioo 0 𝒯,
        ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
          θ_min ≤ TauCeti.W1p.value (θ t) x ∧ TauCeti.W1p.value (θ t) x ≤ θ_max)
    (hθ_bar_in : θ_min ≤ θ_bar ∧ θ_bar ≤ θ_max)
    (hc_bar_in : 0 ≤ c_bar ∧ c_bar ≤ 1)
    (h_sol : IsThermoReactionPhaseSolution Ω_open ρ c_p d_c τ_φ ε lam β γ α L_c L_φ
      k K_d K_r F H_ext θ₀ c₀ φ₀ 𝒯 θ c φ dt_θ dt_c dt_φ) :
    ∃ L_R : ℝ, 0 < L_R ∧
      (∀ θ₁ c₁ θ₂ c₂ : ℝ,
        θ_min ≤ θ₁ → θ₁ ≤ θ_max → θ_min ≤ θ₂ → θ₂ ≤ θ_max →
        0 ≤ c₁ → c₁ ≤ 1 → 0 ≤ c₂ → c₂ ≤ 1 →
        |reactionRate β γ K_d K_r θ₁ c₁ - reactionRate β γ K_d K_r θ₂ c₂| ≤
          L_R * (|θ₁ - θ₂| + |c₁ - c₂|)) ∧
      ∀ t ∈ Set.Ioo 0 𝒯,
        let u := θ t - (TauCeti.W1p.const θ_bar : TauCeti.W1p volume Ω_open 2)
        let v := c t - (TauCeti.W1p.const c_bar : TauCeti.W1p volume Ω_open 2)
        (∫ x in Ω_open, dt_c t x * TauCeti.W1p.value v x) +
          d_c * ‖TauCeti.W1p.gradient v‖ ^ 2 +
          (∫ x in Ω_open,
            (β * K_d (TauCeti.W1p.value (θ t) x) + γ * K_r (TauCeti.W1p.value (θ t) x)) *
              (TauCeti.W1p.value v x) ^ 2) ≤
          η * ‖TauCeti.W1p.value u‖ ^ 2 + (L_R ^ 2 / (4 * η)) * ‖TauCeti.W1p.value v‖ ^ 2 := by
  let μ := volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))
  rcases hθ_bounds with ⟨hθ_min, _, hθ_in⟩
  obtain ⟨L_R, hL_R, hlip⟩ := reaction_lipschitz_bound hβ hγ hθ_min hK
  refine ⟨L_R, hL_R, hlip, fun t ht ↦ ?_⟩
  dsimp only
  let u := θ t - (TauCeti.W1p.const θ_bar : TauCeti.W1p volume Ω_open 2)
  let v := c t - (TauCeti.W1p.const c_bar : TauCeti.W1p volume Ω_open 2)
  have hweak := h_sol.2.1.2.1 t ht v
  have hgv : ⇑(TauCeti.W1p.gradient v) =ᵐ[μ] ⇑(TauCeti.W1p.gradient (c t)) := by
    have h1 : ⇑(TauCeti.W1p.gradient (c t -
        (TauCeti.W1p.const c_bar : TauCeti.W1p volume Ω_open 2))) =ᵐ[μ]
        TauCeti.W1p.gradient (c t) -
          TauCeti.W1p.gradient (TauCeti.W1p.const c_bar : TauCeti.W1p volume Ω_open 2) := by
      simpa only [← TauCeti.W1p.gradientL_apply, map_sub] using
        Lp.coeFn_sub (TauCeti.W1p.gradient (c t))
          (TauCeti.W1p.gradient (TauCeti.W1p.const c_bar : TauCeti.W1p volume Ω_open 2))
    filter_upwards [h1, Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) 2 μ] with x hx hz
    change ⇑(TauCeti.W1p.gradient (c t -
      (TauCeti.W1p.const c_bar : TauCeti.W1p volume Ω_open 2))) x = _
    rw [hx, Pi.sub_apply, TauCeti.W1p.gradient_const, hz, Pi.zero_apply, sub_zero]
  have hdiff_eq :
      (∫ x in Ω_open, d_c * ⟪TauCeti.W1p.gradient (c t) x, TauCeti.W1p.gradient v x⟫_ℝ) =
      d_c * ‖TauCeti.W1p.gradient v‖ ^ 2 := by
    have hnorm_sq : ‖TauCeti.W1p.gradient v‖ ^ 2 =
        ∫ x in Ω_open, ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient v x⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    rw [hnorm_sq, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hgv] with x hgx
    rw [← hgx]
  have hdt_eq :
      (∫ x in Ω_open, 1 * dt_c t x * TauCeti.W1p.value v x) =
      ∫ x in Ω_open, dt_c t x * TauCeti.W1p.value v x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have hu_ae : ∀ᵐ x ∂μ, TauCeti.W1p.value u x = TauCeti.W1p.value (θ t) x - θ_bar :=
    w1p_value_sub_const_ae (θ t) θ_bar
  have hv_ae : ∀ᵐ x ∂μ, TauCeti.W1p.value v x = TauCeti.W1p.value (c t) x - c_bar :=
    w1p_value_sub_const_ae (c t) c_bar
  obtain ⟨M_K, _, hM_K⟩ := hK.2.2.2 θ_min hθ_min
  have hint_damp : Integrable (fun x ↦
      (β * K_d (TauCeti.W1p.value (θ t) x) + γ * K_r (TauCeti.W1p.value (θ t) x)) *
        (TauCeti.W1p.value v x) ^ 2) μ := by
    have hKd_meas : AEStronglyMeasurable (fun x ↦ K_d (TauCeti.W1p.value (θ t) x)) μ := by
      have hm : Measurable (fun r : ℝ ↦ if hr : r ∈ Set.Ioi (0 : ℝ) then K_d r else 0) :=
        Measurable.dite (f := fun x : Set.Ioi (0 : ℝ) ↦ K_d x.1)
          (g := fun _ : {r : ℝ // r ∉ Set.Ioi (0 : ℝ)} ↦ (0 : ℝ))
          (continuousOn_iff_continuous_domRestrict.mp hK.1.continuousOn).measurable
          measurable_const measurableSet_Ioi
      refine (hm.comp_aemeasurable (Lp.aestronglyMeasurable (TauCeti.W1p.value (θ t))).aemeasurable
        |>.aestronglyMeasurable).congr ?_
      filter_upwards [hθ_in t ht] with x hx
      simp [lt_of_lt_of_le hθ_min hx.1]
    have hKr_meas : AEStronglyMeasurable (fun x ↦ K_r (TauCeti.W1p.value (θ t) x)) μ := by
      have hm : Measurable (fun r : ℝ ↦ if hr : r ∈ Set.Ioi (0 : ℝ) then K_r r else 0) :=
        Measurable.dite (f := fun x : Set.Ioi (0 : ℝ) ↦ K_r x.1)
          (g := fun _ : {r : ℝ // r ∉ Set.Ioi (0 : ℝ)} ↦ (0 : ℝ))
          (continuousOn_iff_continuous_domRestrict.mp hK.2.1.continuousOn).measurable
          measurable_const measurableSet_Ioi
      refine (hm.comp_aemeasurable (Lp.aestronglyMeasurable (TauCeti.W1p.value (θ t))).aemeasurable
        |>.aestronglyMeasurable).congr ?_
      filter_upwards [hθ_in t ht] with x hx
      simp [lt_of_lt_of_le hθ_min hx.1]
    have hmeas : AEStronglyMeasurable (fun x ↦
        (β * K_d (TauCeti.W1p.value (θ t) x) + γ * K_r (TauCeti.W1p.value (θ t) x)) *
          (TauCeti.W1p.value v x) ^ 2) μ :=
      ((hKd_meas.const_mul β).add (hKr_meas.const_mul γ)).mul
        ((Lp.aestronglyMeasurable (TauCeti.W1p.value v)).pow 2)
    refine (((Lp.memLp (TauCeti.W1p.value v)).integrable_sq).const_mul (β * M_K + γ * M_K)).mono'
      hmeas ?_
    filter_upwards [hθ_in t ht] with x hx
    have hθx_pos : 0 < TauCeti.W1p.value (θ t) x := lt_of_lt_of_le hθ_min hx.1
    have hnn_coeff : 0 ≤ β * K_d (TauCeti.W1p.value (θ t) x) +
        γ * K_r (TauCeti.W1p.value (θ t) x) :=
      add_nonneg (mul_nonneg hβ.le (hK.2.2.1 _ hθx_pos).1)
        (mul_nonneg hγ.le (hK.2.2.1 _ hθx_pos).2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn_coeff, abs_of_nonneg (sq_nonneg _)]
    have hb := hM_K (TauCeti.W1p.value (θ t) x) hx.1
    exact mul_le_mul_of_nonneg_right (by nlinarith [hb.1, hb.2]) (sq_nonneg _)
  have hint_dom : Integrable (fun x ↦
      η * (TauCeti.W1p.value u x) ^ 2 + (L_R ^ 2 / (4 * η)) * (TauCeti.W1p.value v x) ^ 2) μ :=
    (((Lp.memLp (TauCeti.W1p.value u)).integrable_sq).const_mul η).add
      (((Lp.memLp (TauCeti.W1p.value v)).integrable_sq).const_mul (L_R ^ 2 / (4 * η)))
  have hpt : ∀ᵐ x ∂μ,
      (-β * K_d (TauCeti.W1p.value (θ t) x) * TauCeti.W1p.value (c t) x +
        γ * K_r (TauCeti.W1p.value (θ t) x) * (1 - TauCeti.W1p.value (c t) x)) *
        TauCeti.W1p.value v x +
      (β * K_d (TauCeti.W1p.value (θ t) x) + γ * K_r (TauCeti.W1p.value (θ t) x)) *
        (TauCeti.W1p.value v x) ^ 2 ≤
      η * (TauCeti.W1p.value u x) ^ 2 +
        (L_R ^ 2 / (4 * η)) * (TauCeti.W1p.value v x) ^ 2 := by
    filter_upwards [hθ_in t ht, hu_ae, hv_ae] with x hx hux hvx
    have hsplit : (-β * K_d (TauCeti.W1p.value (θ t) x) * TauCeti.W1p.value (c t) x +
        γ * K_r (TauCeti.W1p.value (θ t) x) * (1 - TauCeti.W1p.value (c t) x)) *
        TauCeti.W1p.value v x +
        (β * K_d (TauCeti.W1p.value (θ t) x) + γ * K_r (TauCeti.W1p.value (θ t) x)) *
          (TauCeti.W1p.value v x) ^ 2 =
        (reactionRate β γ K_d K_r (TauCeti.W1p.value (θ t) x) c_bar -
          reactionRate β γ K_d K_r θ_bar c_bar) * TauCeti.W1p.value v x := by
      rw [hH8_R, sub_zero, reactionRate_def, hvx]
      ring
    rw [hsplit]
    have hlip_x := hlip (TauCeti.W1p.value (θ t) x) c_bar θ_bar c_bar
      hx.1 hx.2 hθ_bar_in.1 hθ_bar_in.2 hc_bar_in.1 hc_bar_in.2 hc_bar_in.1 hc_bar_in.2
    rw [sub_self, abs_zero, add_zero, ← hux] at hlip_x
    have hprod_le : (reactionRate β γ K_d K_r (TauCeti.W1p.value (θ t) x) c_bar -
        reactionRate β γ K_d K_r θ_bar c_bar) * TauCeti.W1p.value v x ≤
        L_R * |TauCeti.W1p.value u x| * |TauCeti.W1p.value v x| := by
      have h1 := le_abs_self ((reactionRate β γ K_d K_r (TauCeti.W1p.value (θ t) x) c_bar -
        reactionRate β γ K_d K_r θ_bar c_bar) * TauCeti.W1p.value v x)
      rw [abs_mul] at h1
      have h2 := mul_le_mul_of_nonneg_right hlip_x (abs_nonneg (TauCeti.W1p.value v x))
      linarith
    have hyoung : L_R * |TauCeti.W1p.value u x| * |TauCeti.W1p.value v x| ≤
        η * (TauCeti.W1p.value u x) ^ 2 + (L_R ^ 2 / (4 * η)) * (TauCeti.W1p.value v x) ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt η * |TauCeti.W1p.value u x| -
          (L_R / (2 * Real.sqrt η)) * |TauCeti.W1p.value v x|) ^ 2 := sq_nonneg _
      have hs : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hη.le
      have hs_ne : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
      have hexp :
          (Real.sqrt η * |TauCeti.W1p.value u x| -
            (L_R / (2 * Real.sqrt η)) * |TauCeti.W1p.value v x|) ^ 2 =
          (Real.sqrt η * Real.sqrt η) * (TauCeti.W1p.value u x) ^ 2 -
            L_R * |TauCeti.W1p.value u x| * |TauCeti.W1p.value v x| +
            (L_R ^ 2 / (4 * (Real.sqrt η * Real.sqrt η))) * (TauCeti.W1p.value v x) ^ 2 := by
        have hsu : |TauCeti.W1p.value u x| ^ 2 = (TauCeti.W1p.value u x) ^ 2 := sq_abs _
        have hsv : |TauCeti.W1p.value v x| ^ 2 = (TauCeti.W1p.value v x) ^ 2 := sq_abs _
        rw [← hsu, ← hsv]
        field_simp [hs_ne]; ring
      rw [hexp, hs] at hsq
      linarith
    linarith
  have hint_l : Integrable (fun x ↦
      (-β * K_d (TauCeti.W1p.value (θ t) x) * TauCeti.W1p.value (c t) x +
        γ * K_r (TauCeti.W1p.value (θ t) x) * (1 - TauCeti.W1p.value (c t) x)) *
        TauCeti.W1p.value v x) μ := by
    have hKd_meas : AEStronglyMeasurable (fun x ↦ K_d (TauCeti.W1p.value (θ t) x)) μ := by
      have hm : Measurable (fun r : ℝ ↦ if hr : r ∈ Set.Ioi (0 : ℝ) then K_d r else 0) :=
        Measurable.dite (f := fun x : Set.Ioi (0 : ℝ) ↦ K_d x.1)
          (g := fun _ : {r : ℝ // r ∉ Set.Ioi (0 : ℝ)} ↦ (0 : ℝ))
          (continuousOn_iff_continuous_domRestrict.mp hK.1.continuousOn).measurable
          measurable_const measurableSet_Ioi
      refine (hm.comp_aemeasurable (Lp.aestronglyMeasurable (TauCeti.W1p.value (θ t))).aemeasurable
        |>.aestronglyMeasurable).congr ?_
      filter_upwards [hθ_in t ht] with x hx
      simp [lt_of_lt_of_le hθ_min hx.1]
    have hKr_meas : AEStronglyMeasurable (fun x ↦ K_r (TauCeti.W1p.value (θ t) x)) μ := by
      have hm : Measurable (fun r : ℝ ↦ if hr : r ∈ Set.Ioi (0 : ℝ) then K_r r else 0) :=
        Measurable.dite (f := fun x : Set.Ioi (0 : ℝ) ↦ K_r x.1)
          (g := fun _ : {r : ℝ // r ∉ Set.Ioi (0 : ℝ)} ↦ (0 : ℝ))
          (continuousOn_iff_continuous_domRestrict.mp hK.2.1.continuousOn).measurable
          measurable_const measurableSet_Ioi
      refine (hm.comp_aemeasurable (Lp.aestronglyMeasurable (TauCeti.W1p.value (θ t))).aemeasurable
        |>.aestronglyMeasurable).congr ?_
      filter_upwards [hθ_in t ht] with x hx
      simp [lt_of_lt_of_le hθ_min hx.1]
    have hmeas : AEStronglyMeasurable (fun x ↦
        (-β * K_d (TauCeti.W1p.value (θ t) x) * TauCeti.W1p.value (c t) x +
          γ * K_r (TauCeti.W1p.value (θ t) x) * (1 - TauCeti.W1p.value (c t) x)) *
          TauCeti.W1p.value v x) μ :=
      (((hKd_meas.const_mul (-β)).mul (Lp.aestronglyMeasurable (TauCeti.W1p.value (c t)))).add
        ((hKr_meas.const_mul γ).mul
          (aestronglyMeasurable_const.sub (Lp.aestronglyMeasurable (TauCeti.W1p.value (c t)))))).mul
        (Lp.aestronglyMeasurable (TauCeti.W1p.value v))
    refine (hint_dom.add hint_damp).norm.mono' hmeas ?_
    filter_upwards [hpt, hθ_in t ht, hu_ae, hv_ae] with x hpt_x hx hux hvx
    simp only [Pi.add_apply]
    have hθx_pos : 0 < TauCeti.W1p.value (θ t) x := lt_of_lt_of_le hθ_min hx.1
    have hnn_d : 0 ≤ (β * K_d (TauCeti.W1p.value (θ t) x) +
        γ * K_r (TauCeti.W1p.value (θ t) x)) * (TauCeti.W1p.value v x) ^ 2 :=
      mul_nonneg (add_nonneg (mul_nonneg hβ.le (hK.2.2.1 _ hθx_pos).1)
        (mul_nonneg hγ.le (hK.2.2.1 _ hθx_pos).2)) (sq_nonneg _)
    have hnn_dom : 0 ≤ η * (TauCeti.W1p.value u x) ^ 2 +
        (L_R ^ 2 / (4 * η)) * (TauCeti.W1p.value v x) ^ 2 :=
      add_nonneg (mul_nonneg hη.le (sq_nonneg _)) (mul_nonneg (by positivity) (sq_nonneg _))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (add_nonneg hnn_dom hnn_d), abs_le]
    refine ⟨?_, by linarith⟩
    have hlow : (reactionRate β γ K_d K_r (TauCeti.W1p.value (θ t) x) c_bar -
        reactionRate β γ K_d K_r θ_bar c_bar) * TauCeti.W1p.value v x ≥
        -(η * (TauCeti.W1p.value u x) ^ 2 +
          (L_R ^ 2 / (4 * η)) * (TauCeti.W1p.value v x) ^ 2) := by
      have h1 := neg_abs_le ((reactionRate β γ K_d K_r (TauCeti.W1p.value (θ t) x) c_bar -
        reactionRate β γ K_d K_r θ_bar c_bar) * TauCeti.W1p.value v x)
      rw [abs_mul] at h1
      have hlip_x := hlip (TauCeti.W1p.value (θ t) x) c_bar θ_bar c_bar
        hx.1 hx.2 hθ_bar_in.1 hθ_bar_in.2 hc_bar_in.1 hc_bar_in.2 hc_bar_in.1 hc_bar_in.2
      rw [sub_self, abs_zero, add_zero, ← hux] at hlip_x
      have h2 := mul_le_mul_of_nonneg_right hlip_x (abs_nonneg (TauCeti.W1p.value v x))
      have hyoung : L_R * |TauCeti.W1p.value u x| * |TauCeti.W1p.value v x| ≤
          η * (TauCeti.W1p.value u x) ^ 2 + (L_R ^ 2 / (4 * η)) * (TauCeti.W1p.value v x) ^ 2 := by
        have hsq : 0 ≤ (Real.sqrt η * |TauCeti.W1p.value u x| -
            (L_R / (2 * Real.sqrt η)) * |TauCeti.W1p.value v x|) ^ 2 := sq_nonneg _
        have hs : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hη.le
        have hs_ne : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
        have hexp :
            (Real.sqrt η * |TauCeti.W1p.value u x| -
              (L_R / (2 * Real.sqrt η)) * |TauCeti.W1p.value v x|) ^ 2 =
            (Real.sqrt η * Real.sqrt η) * (TauCeti.W1p.value u x) ^ 2 -
              L_R * |TauCeti.W1p.value u x| * |TauCeti.W1p.value v x| +
              (L_R ^ 2 / (4 * (Real.sqrt η * Real.sqrt η))) * (TauCeti.W1p.value v x) ^ 2 := by
          have hsu : |TauCeti.W1p.value u x| ^ 2 = (TauCeti.W1p.value u x) ^ 2 := sq_abs _
          have hsv : |TauCeti.W1p.value v x| ^ 2 = (TauCeti.W1p.value v x) ^ 2 := sq_abs _
          rw [← hsu, ← hsv]
          field_simp [hs_ne]; ring
        rw [hexp, hs] at hsq
        linarith
      linarith
    have hsplit : (-β * K_d (TauCeti.W1p.value (θ t) x) * TauCeti.W1p.value (c t) x +
        γ * K_r (TauCeti.W1p.value (θ t) x) * (1 - TauCeti.W1p.value (c t) x)) *
        TauCeti.W1p.value v x +
        (β * K_d (TauCeti.W1p.value (θ t) x) + γ * K_r (TauCeti.W1p.value (θ t) x)) *
          (TauCeti.W1p.value v x) ^ 2 =
        (reactionRate β γ K_d K_r (TauCeti.W1p.value (θ t) x) c_bar -
          reactionRate β γ K_d K_r θ_bar c_bar) * TauCeti.W1p.value v x := by
      rw [hH8_R, sub_zero, reactionRate_def, hvx]
      ring
    linarith
  have hmono_int := integral_mono_ae (hint_l.add hint_damp) hint_dom hpt
  simp only [Pi.add_apply] at hmono_int
  have hint_l_add : (∫ x in Ω_open,
      ((-β * K_d (TauCeti.W1p.value (θ t) x) * TauCeti.W1p.value (c t) x +
        γ * K_r (TauCeti.W1p.value (θ t) x) * (1 - TauCeti.W1p.value (c t) x)) *
        TauCeti.W1p.value v x +
      (β * K_d (TauCeti.W1p.value (θ t) x) + γ * K_r (TauCeti.W1p.value (θ t) x)) *
        (TauCeti.W1p.value v x) ^ 2)) =
      (∫ x in Ω_open,
        (-β * K_d (TauCeti.W1p.value (θ t) x) * TauCeti.W1p.value (c t) x +
          γ * K_r (TauCeti.W1p.value (θ t) x) * (1 - TauCeti.W1p.value (c t) x)) *
          TauCeti.W1p.value v x) +
      (∫ x in Ω_open,
        (β * K_d (TauCeti.W1p.value (θ t) x) + γ * K_r (TauCeti.W1p.value (θ t) x)) *
          (TauCeti.W1p.value v x) ^ 2) := integral_add hint_l hint_damp
  have hint_dom_eq :
      (∫ x in Ω_open,
        (η * (TauCeti.W1p.value u x) ^ 2 +
          (L_R ^ 2 / (4 * η)) * (TauCeti.W1p.value v x) ^ 2)) =
      η * ‖TauCeti.W1p.value u‖ ^ 2 + (L_R ^ 2 / (4 * η)) * ‖TauCeti.W1p.value v‖ ^ 2 := by
    rw [integral_add
      (((Lp.memLp (TauCeti.W1p.value u)).integrable_sq).const_mul η)
      (((Lp.memLp (TauCeti.W1p.value v)).integrable_sq).const_mul (L_R ^ 2 / (4 * η))),
      integral_const_mul, integral_const_mul,
      ← lp_two_norm_sq_eq_integral_sq, ← lp_two_norm_sq_eq_integral_sq]
  linarith

/-- **Theorem 4.3, Step 3 (`\eqref{eq:w-est}`, Phase estimate)**: Testing the perturbation
phase equation with $w(t)$ when $|w(t, x)| \le \delta_0$ a.e. gives
$$\tau_\phi \int_\Omega \partial_t w\, w\,dx + \varepsilon^2 \|\nabla w\|_{L^2(\Omega)}^2 +
\left(2 m_F + \frac{\lambda}{2}\right)\|w\|_{L^2(\Omega)}^2 \le
\frac{\lambda}{2}\|v\|_{L^2(\Omega)}^2.$$ -/
theorem stability_step3_phase
    {Ω_open : Opens (EuclideanSpace ℝ (Fin N))}
    [IsFiniteMeasure (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))]
    {ρ c_p d_c τ_φ ε lam β γ α L_c L_φ c_bar φ_bar δ₀ m_F 𝒯 : ℝ}
    {k K_d K_r F : ℝ → ℝ} {H_ext : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    {c₀ φ₀ : TauCeti.W1p volume Ω_open 2}
    {θ c φ : ℝ → TauCeti.W1p volume Ω_open 2}
    {dt_θ dt_c dt_φ :
      ℝ → Lp ℝ 2 (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))}
    (hF : IsDoubleWellPotential F)
    (hlam : 0 < lam)
    (hH8_F : deriv F φ_bar = lam * (c_bar - φ_bar))
    (hF_mono : ∀ z : ℝ, |z| ≤ δ₀ →
      2 * m_F * z ^ 2 ≤ (doubleWellFDeriv (φ_bar + z) - doubleWellFDeriv φ_bar) * z)
    (hφ_in : ∀ t ∈ Set.Ioo 0 𝒯,
      ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ TauCeti.W1p.value (φ t) x ∧ TauCeti.W1p.value (φ t) x ≤ 1)
    (hw_small : ∀ t ∈ Set.Ioo 0 𝒯,
      ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
        |TauCeti.W1p.value (φ t - (TauCeti.W1p.const φ_bar : TauCeti.W1p volume Ω_open 2)) x| ≤ δ₀)
    (h_sol : IsThermoReactionPhaseSolution Ω_open ρ c_p d_c τ_φ ε lam β γ α L_c L_φ
      k K_d K_r F H_ext θ₀ c₀ φ₀ 𝒯 θ c φ dt_θ dt_c dt_φ) :
    ∀ t ∈ Set.Ioo 0 𝒯,
      let v := c t - (TauCeti.W1p.const c_bar : TauCeti.W1p volume Ω_open 2)
      let w := φ t - (TauCeti.W1p.const φ_bar : TauCeti.W1p volume Ω_open 2)
      (∫ x in Ω_open, τ_φ * dt_φ t x * TauCeti.W1p.value w x) +
        ε ^ 2 * ‖TauCeti.W1p.gradient w‖ ^ 2 +
        (2 * m_F + lam / 2) * ‖TauCeti.W1p.value w‖ ^ 2 ≤
        (lam / 2) * ‖TauCeti.W1p.value v‖ ^ 2 := by
  let μ := volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))
  intro t ht
  dsimp only
  let v := c t - (TauCeti.W1p.const c_bar : TauCeti.W1p volume Ω_open 2)
  let w := φ t - (TauCeti.W1p.const φ_bar : TauCeti.W1p volume Ω_open 2)
  have hweak := h_sol.2.2.2.1 t ht w
  have hgw : ⇑(TauCeti.W1p.gradient w) =ᵐ[μ] ⇑(TauCeti.W1p.gradient (φ t)) := by
    have h1 : ⇑(TauCeti.W1p.gradient (φ t -
        (TauCeti.W1p.const φ_bar : TauCeti.W1p volume Ω_open 2))) =ᵐ[μ]
        TauCeti.W1p.gradient (φ t) -
          TauCeti.W1p.gradient (TauCeti.W1p.const φ_bar : TauCeti.W1p volume Ω_open 2) := by
      simpa only [← TauCeti.W1p.gradientL_apply, map_sub] using
        Lp.coeFn_sub (TauCeti.W1p.gradient (φ t))
          (TauCeti.W1p.gradient (TauCeti.W1p.const φ_bar : TauCeti.W1p volume Ω_open 2))
    filter_upwards [h1, Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) 2 μ] with x hx hz
    change ⇑(TauCeti.W1p.gradient (φ t -
      (TauCeti.W1p.const φ_bar : TauCeti.W1p volume Ω_open 2))) x = _
    rw [hx, Pi.sub_apply, TauCeti.W1p.gradient_const, hz, Pi.zero_apply, sub_zero]
  have hdiff_eq :
      (∫ x in Ω_open, ε ^ 2 * ⟪TauCeti.W1p.gradient (φ t) x, TauCeti.W1p.gradient w x⟫_ℝ) =
      ε ^ 2 * ‖TauCeti.W1p.gradient w‖ ^ 2 := by
    have hnorm_sq : ‖TauCeti.W1p.gradient w‖ ^ 2 =
        ∫ x in Ω_open, ⟪TauCeti.W1p.gradient w x, TauCeti.W1p.gradient w x⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    rw [hnorm_sq, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hgw] with x hgx
    rw [← hgx]
  have hv_ae : ∀ᵐ x ∂μ, TauCeti.W1p.value v x = TauCeti.W1p.value (c t) x - c_bar :=
    w1p_value_sub_const_ae (c t) c_bar
  have hw_ae : ∀ᵐ x ∂μ, TauCeti.W1p.value w x = TauCeti.W1p.value (φ t) x - φ_bar :=
    w1p_value_sub_const_ae (φ t) φ_bar
  have hF_deriv_eq : deriv F = doubleWellFDeriv := by
    rw [hF]; ext y; exact (hasDerivAt_doubleWellF y).deriv
  have hint_l : Integrable (fun x ↦
      (lam * (TauCeti.W1p.value (c t) x - TauCeti.W1p.value (φ t) x) -
        deriv F (TauCeti.W1p.value (φ t) x)) * TauCeti.W1p.value w x) μ := by
    have hmeas : AEStronglyMeasurable (fun x ↦
        lam * (TauCeti.W1p.value (c t) x - TauCeti.W1p.value (φ t) x) -
          deriv F (TauCeti.W1p.value (φ t) x)) μ := by
      rw [hF_deriv_eq]
      have hcont_dw : Continuous doubleWellFDeriv := by
        have heq : doubleWellFDeriv =
            fun y : ℝ ↦ (1 / 2 : ℝ) * y * (1 - y) * (1 - 2 * y) := by
          ext y; exact doubleWellFDeriv_def y
        rw [heq]; fun_prop
      exact (((Lp.aestronglyMeasurable (TauCeti.W1p.value (c t))).sub
        (Lp.aestronglyMeasurable (TauCeti.W1p.value (φ t)))).const_mul lam).sub
        (hcont_dw.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (TauCeti.W1p.value (φ t))))
    have hdom : Integrable (fun x ↦
        (lam * (|TauCeti.W1p.value (c t) x| + |TauCeti.W1p.value (φ t) x|) + 1) *
          |TauCeti.W1p.value w x|) μ := by
      have i1 : Integrable (fun x ↦
          (lam * |TauCeti.W1p.value (c t) x|) * |TauCeti.W1p.value w x|) μ :=
        (((Lp.memLp (TauCeti.W1p.value (c t))).norm.const_mul lam).integrable_mul
          (Lp.memLp (TauCeti.W1p.value w)).norm)
      have i2 : Integrable (fun x ↦
          (lam * |TauCeti.W1p.value (φ t) x|) * |TauCeti.W1p.value w x|) μ :=
        (((Lp.memLp (TauCeti.W1p.value (φ t))).norm.const_mul lam).integrable_mul
          (Lp.memLp (TauCeti.W1p.value w)).norm)
      have i3 : Integrable (fun x ↦ 1 * |TauCeti.W1p.value w x|) μ :=
        (((Lp.memLp (TauCeti.W1p.value w)).integrable (by norm_num)).norm).const_mul 1
      exact ((i1.add i2).add i3).congr (Eventually.of_forall fun x ↦ by
        simp only [Pi.add_apply]; ring)
    refine hdom.mono' (hmeas.mul (Lp.aestronglyMeasurable (TauCeti.W1p.value w))) ?_
    filter_upwards [hφ_in t ht] with x hx
    rw [hF_deriv_eq, Real.norm_eq_abs, abs_mul]
    have h_dw : |doubleWellFDeriv (TauCeti.W1p.value (φ t) x)| ≤ 1 := by
      rw [doubleWellFDeriv_def, abs_le]
      have hprod : 0 ≤ TauCeti.W1p.value (φ t) x * (1 - TauCeti.W1p.value (φ t) x) :=
        mul_nonneg hx.1 (by linarith)
      constructor <;> nlinarith [hx.1, hx.2, hprod]
    have h_sub_cv : |TauCeti.W1p.value (c t) x - TauCeti.W1p.value (φ t) x| ≤
        |TauCeti.W1p.value (c t) x| + |TauCeti.W1p.value (φ t) x| :=
      abs_sub _ _
    have h1 : |lam * (TauCeti.W1p.value (c t) x - TauCeti.W1p.value (φ t) x) -
        doubleWellFDeriv (TauCeti.W1p.value (φ t) x)| ≤
        lam * (|TauCeti.W1p.value (c t) x| + |TauCeti.W1p.value (φ t) x|) + 1 := by
      refine le_trans (abs_sub _ _) (add_le_add ?_ h_dw)
      rw [abs_mul, abs_of_pos hlam]
      exact mul_le_mul_of_nonneg_left h_sub_cv hlam.le
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hint_r : Integrable (fun x ↦
      (lam / 2) * (TauCeti.W1p.value v x) ^ 2 -
        (2 * m_F + lam / 2) * (TauCeti.W1p.value w x) ^ 2) μ :=
    (((Lp.memLp (TauCeti.W1p.value v)).integrable_sq).const_mul (lam / 2)).sub
      (((Lp.memLp (TauCeti.W1p.value w)).integrable_sq).const_mul (2 * m_F + lam / 2))
  have hpt : ∀ᵐ x ∂μ,
      (lam * (TauCeti.W1p.value (c t) x - TauCeti.W1p.value (φ t) x) -
        deriv F (TauCeti.W1p.value (φ t) x)) * TauCeti.W1p.value w x ≤
      (lam / 2) * (TauCeti.W1p.value v x) ^ 2 -
        (2 * m_F + lam / 2) * (TauCeti.W1p.value w x) ^ 2 := by
    filter_upwards [hw_small t ht, hv_ae, hw_ae] with x hwx hvx hwx_eq
    rw [hF_deriv_eq]
    have hφ_eq : TauCeti.W1p.value (φ t) x = φ_bar + TauCeti.W1p.value w x := by linarith
    have hid : (lam * (TauCeti.W1p.value (c t) x - TauCeti.W1p.value (φ t) x) -
        doubleWellFDeriv (TauCeti.W1p.value (φ t) x)) * TauCeti.W1p.value w x =
        lam * (TauCeti.W1p.value v x * TauCeti.W1p.value w x) -
          lam * (TauCeti.W1p.value w x) ^ 2 -
          (doubleWellFDeriv (φ_bar + TauCeti.W1p.value w x) - doubleWellFDeriv φ_bar) *
            TauCeti.W1p.value w x := by
      have hH8' : doubleWellFDeriv φ_bar = lam * (c_bar - φ_bar) := by
        rw [← hF_deriv_eq]; exact hH8_F
      rw [hφ_eq, hH8']
      have hdiff_cv : TauCeti.W1p.value (c t) x - (φ_bar + TauCeti.W1p.value w x) =
          (TauCeti.W1p.value v x - TauCeti.W1p.value w x) + (c_bar - φ_bar) := by linarith
      rw [hdiff_cv]
      ring
    rw [hid]
    have hmono := hF_mono (TauCeti.W1p.value w x) hwx
    have hyoung : lam * (TauCeti.W1p.value v x * TauCeti.W1p.value w x) ≤
        (lam / 2) * (TauCeti.W1p.value v x) ^ 2 + (lam / 2) * (TauCeti.W1p.value w x) ^ 2 := by
      nlinarith [sq_nonneg (TauCeti.W1p.value v x - TauCeti.W1p.value w x)]
    linarith
  have hmono_int := integral_mono_ae hint_l hint_r hpt
  have hint_r_eq :
      (∫ x in Ω_open,
        (lam / 2) * (TauCeti.W1p.value v x) ^ 2 -
          (2 * m_F + lam / 2) * (TauCeti.W1p.value w x) ^ 2) =
      (lam / 2) * ‖TauCeti.W1p.value v‖ ^ 2 -
        (2 * m_F + lam / 2) * ‖TauCeti.W1p.value w‖ ^ 2 := by
    rw [integral_sub
      (((Lp.memLp (TauCeti.W1p.value v)).integrable_sq).const_mul (lam / 2))
      (((Lp.memLp (TauCeti.W1p.value w)).integrable_sq).const_mul (2 * m_F + lam / 2)),
      integral_const_mul, integral_const_mul,
      ← lp_two_norm_sq_eq_integral_sq, ← lp_two_norm_sq_eq_integral_sq]
  linarith

/-- **Theorem 4.3, Step 4 (`\eqref{eq6}`–`\eqref{eq8}`, Cross-term cancellation)**: Substituting
$\rho c_p \partial_t u = \nabla\cdot(k(\phi)\nabla u) + \alpha L_c \partial_t v +
\alpha L_\phi \partial_t w$ into $-\alpha L_c \int_\Omega (\partial_t u) v\,dx - \alpha L_\phi
\int_\Omega (\partial_t u) w\,dx$ and applying Young's inequality with
$\varepsilon_1 = \varepsilon_2 = \frac{k_*}{4}$ under `IsBelowCouplingThreshold` yields
$$\frac{\alpha L_c}{\rho c_p}\left|\int_\Omega k(\phi)\langle\nabla u,\nabla v\rangle\,dx\right| +
\frac{\alpha L_\phi}{\rho c_p}\left|\int_\Omega k(\phi)\langle\nabla u,\nabla w\rangle\,dx\right|
\le \frac{k_*}{4}\|\nabla u\|^2 + \frac{d_c}{2}\|\nabla v\|^2 +
\frac{\varepsilon^2}{2}\|\nabla w\|^2.$$ -/
theorem stability_step4_cross_terms
    {Ω_open : Opens (EuclideanSpace ℝ (Fin N))}
    {ρ c_p d_c τ_φ ε lam β γ α L_c L_φ k_star k_sup m_F : ℝ}
    {k : ℝ → ℝ}
    (hparam : HasPositiveParameters ρ c_p d_c τ_φ ε lam β γ α L_c L_φ)
    (hk_star : 0 < k_star) (hk_sup : 0 < k_sup)
    (hk_bounds : ∀ s : ℝ, k_star ≤ k s ∧ k s ≤ k_sup)
    (hk_c1 : ContDiff ℝ 1 k)
    (hα : IsBelowCouplingThreshold α ρ c_p d_c τ_φ ε k_star k_sup m_F L_c L_φ)
    (u v w : TauCeti.W1p volume Ω_open 2)
    (φ : TauCeti.W1p volume Ω_open 2) :
    (α * L_c / (ρ * c_p)) *
        |∫ x in Ω_open, k (TauCeti.W1p.value φ x) *
          ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ| +
      (α * L_φ / (ρ * c_p)) *
        |∫ x in Ω_open, k (TauCeti.W1p.value φ x) *
          ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient w x⟫_ℝ| ≤
      (k_star / 4) * ‖TauCeti.W1p.gradient u‖ ^ 2 +
        (d_c / 2) * ‖TauCeti.W1p.gradient v‖ ^ 2 +
        (ε ^ 2 / 2) * ‖TauCeti.W1p.gradient w‖ ^ 2 := by
  let μ := volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))
  obtain ⟨hρ, hcp, _, _, _, _, _, _, _, hLc, hLφ⟩ := hparam
  obtain ⟨hα0, _, _, hα_dc, hα_eps⟩ := hα
  have hρcp : 0 < ρ * c_p := mul_pos hρ hcp
  have h_cs_grad : ∀ (g₁ g₂ : TauCeti.W1p volume Ω_open 2),
      |∫ x in Ω_open, k (TauCeti.W1p.value φ x) *
        ⟪TauCeti.W1p.gradient g₁ x, TauCeti.W1p.gradient g₂ x⟫_ℝ| ≤
      k_sup * (‖TauCeti.W1p.gradient g₁‖ * ‖TauCeti.W1p.gradient g₂‖) := by
    intro g₁ g₂
    have hint1 := integrable_bdd_mul_inner
      (hk_c1.continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (TauCeti.W1p.value φ)))
      (fun x _ ↦ abs_le.mpr
        ⟨by linarith [(hk_bounds (TauCeti.W1p.value φ x)).1, hk_star],
          (hk_bounds (TauCeti.W1p.value φ x)).2⟩)
      (TauCeti.W1p.gradient g₁) (TauCeti.W1p.gradient g₂)
    have hint2 : Integrable (fun x ↦
        k_sup * (‖TauCeti.W1p.gradient g₁ x‖ * ‖TauCeti.W1p.gradient g₂ x‖)) μ :=
      (((Lp.memLp (TauCeti.W1p.gradient g₁)).norm.const_mul k_sup).integrable_mul
        (Lp.memLp (TauCeti.W1p.gradient g₂)).norm).congr
        (Eventually.of_forall fun x ↦ by simp only [Pi.mul_apply]; ring)
    have h1 : |∫ x in Ω_open, k (TauCeti.W1p.value φ x) *
        ⟪TauCeti.W1p.gradient g₁ x, TauCeti.W1p.gradient g₂ x⟫_ℝ| ≤
        ∫ x in Ω_open, k_sup * (‖TauCeti.W1p.gradient g₁ x‖ * ‖TauCeti.W1p.gradient g₂ x‖) := by
      rw [← Real.norm_eq_abs]
      refine le_trans (norm_integral_le_integral_norm _) (integral_mono_ae hint1.norm hint2 ?_)
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (le_trans hk_star.le (hk_bounds (TauCeti.W1p.value φ x)).1)]
      exact mul_le_mul (hk_bounds (TauCeti.W1p.value φ x)).2
        (abs_real_inner_le_norm (TauCeti.W1p.gradient g₁ x) (TauCeti.W1p.gradient g₂ x))
        (abs_nonneg _) hk_sup.le
    have h2 : (∫ x in Ω_open,
        k_sup * (‖TauCeti.W1p.gradient g₁ x‖ * ‖TauCeti.W1p.gradient g₂ x‖)) ≤
        k_sup * (‖TauCeti.W1p.gradient g₁‖ * ‖TauCeti.W1p.gradient g₂‖) := by
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ hk_sup.le
      let n₁ : Lp ℝ 2 μ := ((Lp.memLp (TauCeti.W1p.gradient g₁)).norm).toLp _
      let n₂ : Lp ℝ 2 μ := ((Lp.memLp (TauCeti.W1p.gradient g₂)).norm).toLp _
      have hn₁ : ‖n₁‖ = ‖TauCeti.W1p.gradient g₁‖ := by
        rw [Lp.norm_toLp, eLpNorm_norm (⇑(TauCeti.W1p.gradient g₁)), ← Lp.norm_def]
        exact Lp.aestronglyMeasurable _
      have hn₂ : ‖n₂‖ = ‖TauCeti.W1p.gradient g₂‖ := by
        rw [Lp.norm_toLp, eLpNorm_norm (⇑(TauCeti.W1p.gradient g₂)), ← Lp.norm_def]
        exact Lp.aestronglyMeasurable _
      have heq : (∫ x in Ω_open, ‖TauCeti.W1p.gradient g₁ x‖ * ‖TauCeti.W1p.gradient g₂ x‖) =
          ∫ x in Ω_open, n₁ x * n₂ x := by
        refine integral_congr_ae ?_
        filter_upwards [((Lp.memLp (TauCeti.W1p.gradient g₁)).norm).coeFn_toLp,
          ((Lp.memLp (TauCeti.W1p.gradient g₂)).norm).coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2]
      rw [heq, ← hn₁, ← hn₂]
      exact le_trans (le_abs_self _) (abs_integral_lp_mul_le n₁ n₂)
    exact le_trans h1 h2
  have hyoung_gen : ∀ (C A B : ℝ), 0 ≤ C →
      C * (A * B) ≤ (k_star / 8) * A ^ 2 + (C ^ 2 / (2 * (k_star / 4))) * B ^ 2 := by
    intro C A B hC
    have hsq : 0 ≤ (Real.sqrt (k_star / 8) * A -
        (C / (2 * Real.sqrt (k_star / 8))) * B) ^ 2 := sq_nonneg _
    have hs : Real.sqrt (k_star / 8) * Real.sqrt (k_star / 8) = k_star / 8 :=
      Real.mul_self_sqrt (by positivity)
    have hs_ne : Real.sqrt (k_star / 8) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hexp :
        (Real.sqrt (k_star / 8) * A - (C / (2 * Real.sqrt (k_star / 8))) * B) ^ 2 =
        (Real.sqrt (k_star / 8) * Real.sqrt (k_star / 8)) * A ^ 2 - C * (A * B) +
          (C ^ 2 / (4 * (Real.sqrt (k_star / 8) * Real.sqrt (k_star / 8)))) * B ^ 2 := by
      field_simp [hs_ne]; ring
    rw [hexp, hs] at hsq
    have hdenom : 4 * (k_star / 8) = 2 * (k_star / 4) := by ring
    rw [hdenom] at hsq
    linarith
  have b1 :
      (α * L_c / (ρ * c_p)) *
        |∫ x in Ω_open, k (TauCeti.W1p.value φ x) *
          ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ| ≤
      (k_star / 8) * ‖TauCeti.W1p.gradient u‖ ^ 2 +
        (((α * L_c / (ρ * c_p)) * k_sup) ^ 2 / (2 * (k_star / 4))) *
          ‖TauCeti.W1p.gradient v‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (h_cs_grad u v)
      (show 0 ≤ α * L_c / (ρ * c_p) by positivity)
    rw [← mul_assoc] at h1
    exact le_trans h1 (hyoung_gen ((α * L_c / (ρ * c_p)) * k_sup)
      ‖TauCeti.W1p.gradient u‖ ‖TauCeti.W1p.gradient v‖ (by positivity))
  have b2 :
      (α * L_φ / (ρ * c_p)) *
        |∫ x in Ω_open, k (TauCeti.W1p.value φ x) *
          ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient w x⟫_ℝ| ≤
      (k_star / 8) * ‖TauCeti.W1p.gradient u‖ ^ 2 +
        (((α * L_φ / (ρ * c_p)) * k_sup) ^ 2 / (2 * (k_star / 4))) *
          ‖TauCeti.W1p.gradient w‖ ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_left (h_cs_grad u w)
      (show 0 ≤ α * L_φ / (ρ * c_p) by positivity)
    rw [← mul_assoc] at h2
    exact le_trans h2 (hyoung_gen ((α * L_φ / (ρ * c_p)) * k_sup)
      ‖TauCeti.W1p.gradient u‖ ‖TauCeti.W1p.gradient w‖ (by positivity))
  have hc1_eq : ((α * L_c / (ρ * c_p)) * k_sup) ^ 2 / (2 * (k_star / 4)) =
      (α * L_c * k_sup) ^ 2 / (2 * (k_star / 4) * (ρ * c_p) ^ 2) := by
    field_simp [hρcp.ne', hk_star.ne']
  have hc2_eq : ((α * L_φ / (ρ * c_p)) * k_sup) ^ 2 / (2 * (k_star / 4)) =
      (α * L_φ * k_sup) ^ 2 / (2 * (k_star / 4) * (ρ * c_p) ^ 2) := by
    field_simp [hρcp.ne', hk_star.ne']
  rw [hc1_eq] at b1
  rw [hc2_eq] at b2
  nlinarith [sq_nonneg ‖TauCeti.W1p.gradient v‖, sq_nonneg ‖TauCeti.W1p.gradient w‖]


end EnergyEstimates

end Papers.arxiv_2604_21756

end
