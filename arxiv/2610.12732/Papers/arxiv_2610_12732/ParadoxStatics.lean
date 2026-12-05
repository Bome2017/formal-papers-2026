module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueyang Zhong, Jun Li, Senthil
   Veeraraghavan, "Childcare Waitlists", arXiv:2610.12732v1, https://arxiv.org/abs/2610.12732.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12732.Paradox

import Mathlib.Analysis.Convex.Deriv

/-!
# Inverse-Capacity Convexity and Comparative Statics of Equilibrium Acceptance

Formalizes the inverse-capacity convexity lemma from Appendix `A5-pooling.tex` and the
comparative statics of `alphaStar` from Section 3 (`sec3-paradox.tex`
and `A3-paradox.tex`) of Zhong, Li, and Veeraraghavan (`arXiv:2610.12732v1`).

## Main declarations

* **Inverse capacity calculus**: `eqCapacityDeriv`, `eqCapacityDeriv_def`,
  `eqCapacitySecondDeriv`, `eqCapacitySecondDeriv_def`, `hasDerivAt_eqCapacity`,
  `hasDerivAt_eqCapacityDeriv`, `eqCapacityDeriv_pos`, `eqCapacitySecondDeriv_pos`,
  `eqCapacity_strictMonoOn`, `eqCapacity_strictConvexOn`, `eqCapacity_alphaStar`,
  `alphaStar_eq_iff_eqCapacity`, `alphaStar_strictMonoOn_capacity`,
  `alphaStar_strictConcaveOn_capacity`, `hasDerivAt_alphaStar_capacity`,
  `alphaStar_continuousOn_capacity`, `alphaStar_continuousOn_capacity_nonneg`.
* **Comparative statics**: `alphaStar_antitoneOn_lam`, `alphaStar_antitoneOn_theta`,
  `alphaStar_monoOn_gamma`, `expectedWait_alphaStar_antitoneOn_gamma`,
  `slotUtilization_alphaStar_eq`, `slotUtilization_alphaStar_monoOn_gamma`,
  `hasDerivAt_alphaStar_lam_of_lt`, `hasDerivAt_alphaStar_lam_of_gt`,
  `deriv_alphaStar_lam_nonpos`, `hasDerivAt_alphaStar_theta`, `deriv_alphaStar_theta_nonpos`,
  `hasDerivAt_alphaStar_gamma_of_lt`, `hasDerivAt_alphaStar_gamma_of_gt`,
  `deriv_alphaStar_gamma_nonneg`, `hasDerivAt_expectedWait_toReal_alphaStar_gamma_of_lt`,
  `deriv_expectedWait_toReal_alphaStar_gamma_nonpos`,
  `hasDerivAt_slotUtilization_alphaStar_gamma_of_ne`,
  `deriv_slotUtilization_alphaStar_gamma_nonneg`, `lemma_alpha_cs`, `lemma_alpha_cs_classroom`.

## Source correspondence

* `sec3-paradox.tex`, `A3-paradox.tex`, and `A5-pooling.tex`:
  `\label{lemma:alpha_cs}` and `eqCapacity` strict convexity.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_12732

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

/-! ### Inverse Capacity `eqCapacity` Calculus -/

/-- First derivative of `eqCapacity δ γ lam p₀ θ` with respect to `α`. -/
def eqCapacityDeriv (δ γ lam p₀ θ α : ℝ) : ℝ :=
  (θ * p₀ / (p₀ - α) ^ 2) * (γ⁻¹ + α / δ) + (lam + θ * α / (p₀ - α)) * δ⁻¹

theorem eqCapacityDeriv_def (δ γ lam p₀ θ α : ℝ) : eqCapacityDeriv δ γ lam p₀ θ α =
    (θ * p₀ / (p₀ - α) ^ 2) * (γ⁻¹ + α / δ) + (lam + θ * α / (p₀ - α)) * δ⁻¹ := rfl

/-- Second derivative of `eqCapacity δ γ lam p₀ θ` with respect to `α`. -/
def eqCapacitySecondDeriv (δ γ p₀ θ α : ℝ) : ℝ :=
  2 * θ * p₀ * (γ⁻¹ + p₀ / δ) / (p₀ - α) ^ 3

theorem eqCapacitySecondDeriv_def (δ γ p₀ θ α : ℝ) :
    eqCapacitySecondDeriv δ γ p₀ θ α = 2 * θ * p₀ * (γ⁻¹ + p₀ / δ) / (p₀ - α) ^ 3 := rfl

private lemma hasDerivAt_theta_div_sub (p₀ θ : ℝ) {α : ℝ} (hα : α ≠ p₀) :
    HasDerivAt (fun x ↦ θ * x / (p₀ - x)) (θ * p₀ / (p₀ - α) ^ 2) α := by
  have hnum : HasDerivAt (fun x ↦ θ * x) θ α := by
    simpa only [mul_one] using (hasDerivAt_id' α).const_mul θ
  convert hnum.div ((hasDerivAt_id' α).const_sub p₀) (sub_ne_zero.mpr hα.symm) using 1; ring

/-- Derivative of `eqCapacity δ γ lam p₀ θ` away from `α = p₀`. -/
theorem hasDerivAt_eqCapacity (δ γ lam p₀ θ : ℝ) {α : ℝ} (hα : α ≠ p₀) :
    HasDerivAt (eqCapacity δ γ lam p₀ θ) (eqCapacityDeriv δ γ lam p₀ θ α) α := by
  have h12 := ((hasDerivAt_theta_div_sub p₀ θ hα).const_add lam).fun_mul
    (by simpa only [one_div] using ((hasDerivAt_id' α).div_const δ).const_add γ⁻¹ :
      HasDerivAt (fun x ↦ γ⁻¹ + x / δ) δ⁻¹ α)
  rw [show (fun x ↦ (lam + θ * x / (p₀ - x)) * (γ⁻¹ + x / δ)) = eqCapacity δ γ lam p₀ θ from
    funext fun x ↦ (eqCapacity_def δ γ lam p₀ θ x).symm] at h12
  convert h12 using 1; rw [eqCapacityDeriv_def]

/-- Second derivative of `eqCapacity δ γ lam p₀ θ` away from `α = p₀`. -/
theorem hasDerivAt_eqCapacityDeriv (δ γ lam p₀ θ : ℝ) {α : ℝ} (hα : α ≠ p₀) :
    HasDerivAt (eqCapacityDeriv δ γ lam p₀ θ) (eqCapacitySecondDeriv δ γ p₀ θ α) α := by
  have hne := sub_ne_zero.mpr hα.symm
  have hpow : HasDerivAt (fun x ↦ (p₀ - x) ^ 2) (2 * (p₀ - α) * (-1)) α := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using
      ((hasDerivAt_id' α).const_sub p₀).fun_pow 2
  have hfrac : HasDerivAt (fun x ↦ θ * p₀ / (p₀ - x) ^ 2) (2 * θ * p₀ / (p₀ - α) ^ 3) α := by
    convert (hasDerivAt_const α (θ * p₀)).div hpow (pow_ne_zero 2 hne) using 1
    field_simp [hne]; ring
  have hsum := (hfrac.fun_mul (by simpa only [one_div] using
    ((hasDerivAt_id' α).div_const δ).const_add γ⁻¹ :
      HasDerivAt (fun x ↦ γ⁻¹ + x / δ) δ⁻¹ α)).fun_add
    (((hasDerivAt_theta_div_sub p₀ θ hα).const_add lam).mul_const δ⁻¹)
  rw [show (fun x ↦ (θ * p₀ / (p₀ - x) ^ 2) * (γ⁻¹ + x / δ) +
      (lam + θ * x / (p₀ - x)) * δ⁻¹) = eqCapacityDeriv δ γ lam p₀ θ from
    funext fun x ↦ (eqCapacityDeriv_def δ γ lam p₀ θ x).symm] at hsum
  convert hsum using 1; rw [eqCapacitySecondDeriv_def]; field_simp [hne]; ring

/-- `eqCapacityDeriv` is strictly positive on `[0, p₀)`. -/
theorem eqCapacityDeriv_pos {δ γ lam p₀ θ α : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 ≤ lam)
    (hp₀ : 0 < p₀) (hθ : 0 < θ) (hα : α ∈ Set.Ico 0 p₀) :
    0 < eqCapacityDeriv δ γ lam p₀ θ α := by
  rw [eqCapacityDeriv_def]; have hsub := sub_pos.mpr hα.2; have ha := hα.1
  linarith [show 0 < (θ * p₀ / (p₀ - α) ^ 2) * (γ⁻¹ + α / δ) by positivity,
    show 0 ≤ (lam + θ * α / (p₀ - α)) * δ⁻¹ by positivity]

/-- `eqCapacitySecondDeriv` is strictly positive for `α < p₀`. -/
theorem eqCapacitySecondDeriv_pos {δ γ p₀ θ α : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hp₀ : 0 < p₀)
    (hθ : 0 < θ) (hα : α < p₀) : 0 < eqCapacitySecondDeriv δ γ p₀ θ α := by
  rw [eqCapacitySecondDeriv_def]; have hsub := sub_pos.mpr hα; positivity

/-- `eqCapacity` is strictly increasing on `[0, p₀)`. -/
theorem eqCapacity_strictMonoOn {δ γ lam p₀ θ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 ≤ lam)
    (hp₀ : 0 < p₀) (hθ : 0 < θ) : StrictMonoOn (eqCapacity δ γ lam p₀ θ) (Set.Ico 0 p₀) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 p₀)
    (fun α hα ↦ (hasDerivAt_eqCapacity δ γ lam p₀ θ hα.2.ne).continuousAt.continuousWithinAt)
    fun α hα ↦ ?_
  rw [interior_Ico] at hα; rw [(hasDerivAt_eqCapacity δ γ lam p₀ θ hα.2.ne).deriv]
  exact eqCapacityDeriv_pos hδ hγ hlam hp₀ hθ (Ioo_subset_Ico_self hα)

/-- `eqCapacity` is strictly convex on `[0, p₀)`. -/
theorem eqCapacity_strictConvexOn {δ γ lam p₀ θ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hp₀ : 0 < p₀)
    (hθ : 0 < θ) : StrictConvexOn ℝ (Set.Ico 0 p₀) (eqCapacity δ γ lam p₀ θ) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ico 0 p₀)
    (fun α hα ↦ (hasDerivAt_eqCapacity δ γ lam p₀ θ hα.2.ne).continuousAt.continuousWithinAt) ?_
  rw [interior_Ico]
  refine (strictMonoOn_of_deriv_pos (convex_Ioo 0 p₀)
    (fun α hα ↦
      (hasDerivAt_eqCapacityDeriv δ γ lam p₀ θ hα.2.ne).continuousAt.continuousWithinAt)
    fun α hα ↦ ?_).congr fun α hα ↦ (hasDerivAt_eqCapacity δ γ lam p₀ θ hα.2.ne).deriv.symm
  rw [interior_Ioo] at hα; rw [(hasDerivAt_eqCapacityDeriv δ γ lam p₀ θ hα.2.ne).deriv]
  exact eqCapacitySecondDeriv_pos hδ hγ hp₀ hθ hα.2

/-- In the regime `λ < κ * γ`, evaluating `eqCapacity` at `alphaStar` recovers `κ`. -/
theorem eqCapacity_alphaStar {κ δ γ lam p₀ θ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam)
    (hp₀ : 0 < p₀) (hθ : 0 < θ) (hlt : lam < κ * γ) :
    eqCapacity δ γ lam p₀ θ (alphaStar κ δ γ lam p₀ θ) = κ := by
  have hκ : 0 ≤ κ := by nlinarith
  rw [eqCapacity_def, rate_eq_effectiveClearanceRate_alphaStar hκ hδ hγ hlam hp₀ hθ hlt,
    effectiveClearanceRate_def]
  have hα0 := alphaStar_nonneg κ δ γ lam p₀ θ
  have hden : alphaStar κ δ γ lam p₀ θ * γ + δ ≠ 0 := by positivity
  field_simp [hγ.ne', hδ.ne', hden]; ring

/-- For `κ ≥ λ / γ` and `α ∈ [0, p₀)`, `alphaStar ... = α ↔ eqCapacity ... α = κ`. -/
theorem alphaStar_eq_iff_eqCapacity {κ δ γ lam p₀ θ α : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hκ : lam / γ ≤ κ) (hα : α ∈ Set.Ico 0 p₀) :
    alphaStar κ δ γ lam p₀ θ = α ↔ eqCapacity δ γ lam p₀ θ α = κ := by
  have hκ_nonneg := (div_pos hlam hγ).le.trans hκ
  have hmono := eqCapacity_strictMonoOn (lam := lam) hδ hγ hlam.le hp₀ hθ
  rcases hκ.eq_or_lt with rfl | hlt
  · rw [((lemma_alpha_star hκ_nonneg hδ hγ hlam hp₀ hθ).2 (by rw [div_mul_cancel₀ _ hγ.ne'])).1]
    exact ⟨fun heq ↦ by rw [← heq, eqCapacity_zero, div_eq_mul_inv], fun heq ↦
      (hmono.injOn hα ⟨le_rfl, hp₀⟩ (by rw [heq, eqCapacity_zero, div_eq_mul_inv])).symm⟩
  · have hcap := eqCapacity_alphaStar hδ hγ hlam hp₀ hθ ((div_lt_iff₀ hγ).mp hlt)
    exact ⟨fun heq ↦ heq ▸ hcap, fun heq ↦
      hmono.injOn (alphaStar_mem_Ico hκ_nonneg hδ hγ hlam hp₀ hθ) hα (hcap.trans heq.symm)⟩

/-- On `[λ / γ, ∞)`, `alphaStar` is strictly increasing in capacity `κ`. -/
theorem alphaStar_strictMonoOn_capacity {δ γ lam p₀ θ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    StrictMonoOn (fun k ↦ alphaStar k δ γ lam p₀ θ) (Set.Ici (lam / γ)) := by
  intro k₁ hk₁ k₂ hk₂ hlt; dsimp only
  have h1 := alphaStar_mem_Ico ((div_pos hlam hγ).le.trans hk₁) hδ hγ hlam hp₀ hθ
  have h2 := alphaStar_mem_Ico ((div_pos hlam hγ).le.trans hk₂) hδ hγ hlam hp₀ hθ; by_contra! hle
  linarith [(alphaStar_eq_iff_eqCapacity hδ hγ hlam hp₀ hθ hk₁ h1).mp rfl,
    (alphaStar_eq_iff_eqCapacity hδ hγ hlam hp₀ hθ hk₂ h2).mp rfl,
    (eqCapacity_strictMonoOn hδ hγ hlam.le hp₀ hθ).monotoneOn h2 h1 hle]

/-- On `[λ / γ, ∞)`, `alphaStar` is strictly concave in capacity `κ`. -/
theorem alphaStar_strictConcaveOn_capacity {δ γ lam p₀ θ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    StrictConcaveOn ℝ (Set.Ici (lam / γ)) (fun k ↦ alphaStar k δ γ lam p₀ θ) := by
  have hmono := alphaStar_strictMonoOn_capacity (δ := δ) (γ := γ) (lam := lam)
    (p₀ := p₀) (θ := θ) hδ hγ hlam hp₀ hθ
  have hconv := eqCapacity_strictConvexOn (lam := lam) hδ hγ hp₀ hθ
  have hcap_mono := eqCapacity_strictMonoOn (lam := lam) hδ hγ hlam.le hp₀ hθ
  refine ⟨convex_Ici _, fun k₁ hk₁ k₂ hk₂ hne a b ha hb hab ↦ ?_⟩
  have h1 := alphaStar_mem_Ico ((div_pos hlam hγ).le.trans hk₁) hδ hγ hlam hp₀ hθ
  have h2 := alphaStar_mem_Ico ((div_pos hlam hγ).le.trans hk₂) hδ hγ hlam hp₀ hθ
  have hk_mid := (convex_Ici (lam / γ)) hk₁ hk₂ ha.le hb.le hab
  have h3 := alphaStar_mem_Ico ((div_pos hlam hγ).le.trans hk_mid) hδ hγ hlam hp₀ hθ
  have hstrict : eqCapacity δ γ lam p₀ θ
      (a • alphaStar k₁ δ γ lam p₀ θ + b • alphaStar k₂ δ γ lam p₀ θ) <
      eqCapacity δ γ lam p₀ θ (alphaStar (a • k₁ + b • k₂) δ γ lam p₀ θ) :=
    (hconv.2 h1 h2 (hmono.injOn.ne hk₁ hk₂ hne) ha hb hab).trans_eq <| by
      rw [(alphaStar_eq_iff_eqCapacity hδ hγ hlam hp₀ hθ hk₁ h1).mp rfl,
        (alphaStar_eq_iff_eqCapacity hδ hγ hlam hp₀ hθ hk₂ h2).mp rfl,
        (alphaStar_eq_iff_eqCapacity hδ hγ hlam hp₀ hθ hk_mid h3).mp rfl]
  by_contra! hle
  linarith [hcap_mono.monotoneOn h3 ((convex_Ico 0 p₀) h1 h2 ha.le hb.le hab) hle]

private lemma continuousAt_of_leftInverse_strictMono {f g : ℝ → ℝ} {a b l u x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) (hmaps : ∀ x ∈ Set.Ioo a b, g x ∈ Set.Ioo l u ∧ f (g x) = x)
    (hmono : StrictMonoOn f (Set.Ioo l u)) : ContinuousAt g x₀ := by
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨hy₀, hfy₀⟩ := hmaps x₀ hx₀; set y₀ := g x₀
  set d := min (ε / 2) (min (y₀ - l) (u - y₀) / 2)
  have hd_pos := lt_min (half_pos hε) (half_pos (lt_min (sub_pos.mpr hy₀.1) (sub_pos.mpr hy₀.2)))
  have hd_lo := (min_le_right (ε / 2) _).trans
    (div_le_div_of_nonneg_right (min_le_left (y₀ - l) (u - y₀)) zero_le_two)
  have hd_hi := (min_le_right (ε / 2) _).trans
    (div_le_div_of_nonneg_right (min_le_right (y₀ - l) (u - y₀)) zero_le_two)
  have hy_lo : y₀ - d ∈ Set.Ioo l u := ⟨by linarith [hy₀.1, hy₀.2], by linarith [hy₀.1, hy₀.2]⟩
  have hy_hi : y₀ + d ∈ Set.Ioo l u := ⟨by linarith [hy₀.1, hy₀.2], by linarith [hy₀.1, hy₀.2]⟩
  set a' := max a (f (y₀ - d)); set b' := min b (f (y₀ + d))
  refine ⟨min (x₀ - a') (b' - x₀),
    lt_min (sub_pos.mpr (max_lt hx₀.1 (hfy₀ ▸ hmono hy_lo hy₀ (sub_lt_self y₀ hd_pos))))
      (sub_pos.mpr (lt_min hx₀.2 (hfy₀ ▸ hmono hy₀ hy_hi (lt_add_of_pos_right y₀ hd_pos)))),
    fun {x} hx ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hx ⊢
  have h1 : a' < x := by linarith [min_le_left (x₀ - a') (b' - x₀)]
  have h2 : x < b' := by linarith [min_le_right (x₀ - a') (b' - x₀)]
  obtain ⟨hgx, hfgx⟩ := hmaps x ⟨(le_max_left a _).trans_lt h1, h2.trans_le (min_le_left b _)⟩
  have hlo := (hmono.lt_iff_lt hy_lo hgx).mp (by rw [hfgx]; exact (le_max_right a _).trans_lt h1)
  have hhi := (hmono.lt_iff_lt hgx hy_hi).mp (by rw [hfgx]; exact h2.trans_le (min_le_right b _))
  have hd_le := min_le_left (ε / 2) (min (y₀ - l) (u - y₀) / 2); exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_of_leftInverse_Ioo (f f' g : ℝ → ℝ) {a b l u x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) (hmaps : ∀ x ∈ Set.Ioo a b, g x ∈ Set.Ioo l u ∧ f (g x) = x)
    (hderiv : ∀ y ∈ Set.Ioo l u, HasDerivAt f (f' y) y)
    (hsign : (∀ y ∈ Set.Ioo l u, 0 < f' y) ∨ (∀ y ∈ Set.Ioo l u, f' y < 0)) :
    HasDerivAt g (f' (g x₀))⁻¹ x₀ := by
  have hf_cont : ContinuousOn f (Set.Ioo l u) :=
    fun y hy ↦ (hderiv y hy).continuousAt.continuousWithinAt
  have hcont : ContinuousAt g x₀ := by
    rcases hsign with hpos | hneg
    · exact continuousAt_of_leftInverse_strictMono hx₀ hmaps <|
        strictMonoOn_of_deriv_pos (convex_Ioo l u) hf_cont fun y hy ↦ by
          rw [interior_Ioo] at hy; rw [(hderiv y hy).deriv]; exact hpos y hy
    · have hanti := strictAntiOn_of_deriv_neg (convex_Ioo l u) hf_cont fun y hy ↦ by
        rw [interior_Ioo] at hy; rw [(hderiv y hy).deriv]; exact hneg y hy
      have hcont_neg : ContinuousAt (fun x ↦ g (-x)) (-x₀) := by
        refine continuousAt_of_leftInverse_strictMono (a := -b) (b := -a) (l := l) (u := u)
          (f := fun y ↦ -f y) ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩ ?_
          fun x hx y hy hxy ↦ neg_lt_neg (hanti hx hy hxy)
        intro x hx; obtain ⟨hmem, hfeq⟩ := hmaps (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        exact ⟨hmem, by simp [hfeq]⟩
      simpa only [Function.comp_def, neg_neg] using hcont_neg.comp continuousAt_id.neg
  have hy₀ := (hmaps x₀ hx₀).1; exact (hderiv (g x₀) hy₀).of_local_left_inverse hcont
    (hsign.elim (fun h ↦ (h _ hy₀).ne') (fun h ↦ (h _ hy₀).ne))
    (Filter.eventually_of_mem (Ioo_mem_nhds hx₀.1 hx₀.2) fun x hx ↦ (hmaps x hx).2)

/-- Derivative of `alphaStar` with respect to capacity `κ` for `λ / γ < κ`. -/
theorem hasDerivAt_alphaStar_capacity {κ δ γ lam p₀ θ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hlt : lam / γ < κ) :
    HasDerivAt (fun k ↦ alphaStar k δ γ lam p₀ θ)
      (eqCapacityDeriv δ γ lam p₀ θ (alphaStar κ δ γ lam p₀ θ))⁻¹ κ := by
  refine hasDerivAt_of_leftInverse_Ioo (eqCapacity δ γ lam p₀ θ) (eqCapacityDeriv δ γ lam p₀ θ)
    (fun k ↦ alphaStar k δ γ lam p₀ θ) (a := lam / γ) (b := κ + 1) (l := 0) (u := p₀)
    ⟨hlt, lt_add_one κ⟩ ?_ (fun y hy ↦ hasDerivAt_eqCapacity δ γ lam p₀ θ hy.2.ne)
    (Or.inl fun y hy ↦ eqCapacityDeriv_pos hδ hγ hlam.le hp₀ hθ (Ioo_subset_Ico_self hy))
  intro k hk; have hk_nonneg := (div_pos hlam hγ).le.trans hk.1.le
  exact ⟨⟨((lemma_alpha_star hk_nonneg hδ hγ hlam hp₀ hθ).1 ((div_lt_iff₀ hγ).mp hk.1)).1,
      alphaStar_lt_p₀ hk_nonneg hδ hγ hlam hp₀ hθ⟩,
    eqCapacity_alphaStar hδ hγ hlam hp₀ hθ ((div_lt_iff₀ hγ).mp hk.1)⟩

/-- Continuity of `alphaStar` in capacity `κ` on `[λ / γ, ∞)`. -/
theorem alphaStar_continuousOn_capacity {δ γ lam p₀ θ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    ContinuousOn (fun k ↦ alphaStar k δ γ lam p₀ θ) (Set.Ici (lam / γ)) := by
  intro k hk; rcases eq_or_lt_of_le hk with rfl | hlt
  · rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    have h0_eq := ((lemma_alpha_star (div_pos hlam hγ).le hδ hγ hlam hp₀ hθ).2
      (by rw [div_mul_cancel₀ _ hγ.ne'])).1
    set α₁ := min (ε / 2) (p₀ / 2); have hα₁_pos := lt_min (half_pos hε) (half_pos hp₀)
    have hα₁_mem : α₁ ∈ Set.Ico 0 p₀ :=
      ⟨hα₁_pos.le, (min_le_right _ _).trans_lt (half_lt_self hp₀)⟩
    have hcap_lt : lam / γ < eqCapacity δ γ lam p₀ θ α₁ := by
      simpa only [eqCapacity_zero, div_eq_mul_inv] using
        eqCapacity_strictMonoOn (lam := lam) hδ hγ hlam.le hp₀ hθ ⟨le_rfl, hp₀⟩ hα₁_mem hα₁_pos
    refine ⟨eqCapacity δ γ lam p₀ θ α₁ - lam / γ, sub_pos.mpr hcap_lt, fun {k'} hk' hdist ↦ ?_⟩
    rw [h0_eq, Real.dist_eq, sub_zero, abs_of_nonneg (alphaStar_nonneg _ _ _ _ _ _)]
    rcases eq_or_lt_of_le hk' with rfl | _; · rwa [h0_eq]
    · have hk'_mem := alphaStar_mem_Ico ((div_pos hlam hγ).le.trans hk') hδ hγ hlam hp₀ hθ
      have heq_k' := (alphaStar_eq_iff_eqCapacity hδ hγ hlam hp₀ hθ hk' hk'_mem).mp rfl
      rw [Real.dist_eq, abs_lt] at hdist; have hα_lt : alphaStar k' δ γ lam p₀ θ < α₁ := by
        by_contra! hle
        linarith [(eqCapacity_strictMonoOn hδ hγ hlam.le hp₀ hθ).monotoneOn hα₁_mem hk'_mem hle]
      exact hα_lt.trans_le ((min_le_left _ _).trans (half_le_self hε.le))
  · exact (hasDerivAt_alphaStar_capacity hδ hγ hlam hp₀ hθ hlt).continuousAt.continuousWithinAt

/-- Global continuity of `alphaStar` in capacity `κ` on `[0, ∞)`. -/
theorem alphaStar_continuousOn_capacity_nonneg {δ γ lam p₀ θ : ℝ}
    (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    ContinuousOn (fun k ↦ alphaStar k δ γ lam p₀ θ) (Set.Ici 0) := by
  have h1 : ContinuousOn (fun k ↦ alphaStar k δ γ lam p₀ θ) (Set.Icc 0 (lam / γ)) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun k hk ↦
      ((lemma_alpha_star hk.1 hδ hγ hlam hp₀ hθ).2 ((le_div_iff₀ hγ).mp hk.2)).1
  rw [← Set.Icc_union_Ici_eq_Ici (div_pos hlam hγ).le]
  exact h1.union_of_isClosed (alphaStar_continuousOn_capacity hδ hγ hlam hp₀ hθ)
    isClosed_Icc isClosed_Ici

/-! ### Comparative Statics -/

private lemma fixedPoint_le_of_le (Φ₁ Φ₂ : ℝ → ℝ) {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hfp₁ : α₁ = Φ₁ α₁) (hfp₂ : α₂ = Φ₂ α₂)
    (hanti₁ : AntitoneOn Φ₁ (Set.Ici 0)) (hle : ∀ α ≥ 0, Φ₁ α ≤ Φ₂ α) : α₁ ≤ α₂ := by
  by_contra! hlt; linarith [hanti₁ hα₂ hα₁ hlt.le, hle α₂ hα₂]

private lemma branchForm_mono {p₀ θ u v : ℝ} (hp₀ : 0 < p₀) (hθ : 0 < θ) (hu : 0 ≤ u)
    (huv : u ≤ v) : p₀ * u / (u + θ) ≤ p₀ * v / (v + θ) := by
  have hv : 0 ≤ v := hu.trans huv
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith [mul_pos hp₀ hθ]

/-- Equilibrium acceptance probability `alphaStar` is antitone in arrival rate `λ` on `(0, ∞)`. -/
theorem alphaStar_antitoneOn_lam {κ δ γ p₀ θ : ℝ}
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hγ : 0 < γ) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    AntitoneOn (fun l ↦ alphaStar κ δ γ l p₀ θ) (Set.Ioi 0) := by
  intro l₁ hl₁ l₂ hl₂ hle; dsimp only
  refine fixedPoint_le_of_le (acceptanceOp κ δ γ l₂ p₀ θ) (acceptanceOp κ δ γ l₁ p₀ θ)
    (alphaStar_nonneg _ _ _ _ _ _) (alphaStar_nonneg _ _ _ _ _ _)
    (alphaStar_eq_acceptanceOp hκ hδ hγ hl₂ hp₀ hθ)
    (alphaStar_eq_acceptanceOp hκ hδ hγ hl₁ hp₀ hθ)
    (acceptanceOp_continuousOn_and_antitoneOn hκ hδ hγ.le hp₀ hθ).2 fun α _ ↦ ?_
  rw [acceptanceOp_eq_branchForm hθ.le, acceptanceOp_eq_branchForm hθ.le]
  exact branchForm_mono hp₀ hθ (le_max_right _ _) (max_le_max (sub_le_sub_left hle _) le_rfl)

/-- Equilibrium acceptance probability `alphaStar` is antitone in impatience `θ` on `(0, ∞)`. -/
theorem alphaStar_antitoneOn_theta {κ δ γ lam p₀ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) :
    AntitoneOn (fun t ↦ alphaStar κ δ γ lam p₀ t) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hle; dsimp only; rw [Set.mem_Ioi] at ht₁ ht₂
  refine fixedPoint_le_of_le (acceptanceOp κ δ γ lam p₀ t₂) (acceptanceOp κ δ γ lam p₀ t₁)
    (alphaStar_nonneg _ _ _ _ _ _) (alphaStar_nonneg _ _ _ _ _ _)
    (alphaStar_eq_acceptanceOp hκ hδ hγ hlam hp₀ ht₂)
    (alphaStar_eq_acceptanceOp hκ hδ hγ hlam hp₀ ht₁)
    (acceptanceOp_continuousOn_and_antitoneOn hκ hδ hγ.le hp₀ ht₂).2 fun α _ ↦ ?_
  rw [acceptanceOp_eq_branchForm ht₂.le, acceptanceOp_eq_branchForm ht₁.le]
  have hr0 := le_max_right (effectiveClearanceRate κ γ δ α - lam) 0
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

/-- Equilibrium acceptance probability `alphaStar` is monotone in offer rate `γ` on `(0, ∞)`. -/
theorem alphaStar_monoOn_gamma {κ δ lam p₀ θ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (hlam : 0 < lam)
    (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    MonotoneOn (fun g ↦ alphaStar κ δ g lam p₀ θ) (Set.Ioi 0) := by
  intro g₁ hg₁ g₂ hg₂ hle; dsimp only; rw [Set.mem_Ioi] at hg₁ hg₂
  refine fixedPoint_le_of_le (acceptanceOp κ δ g₁ lam p₀ θ) (acceptanceOp κ δ g₂ lam p₀ θ)
    (alphaStar_nonneg _ _ _ _ _ _) (alphaStar_nonneg _ _ _ _ _ _)
    (alphaStar_eq_acceptanceOp hκ hδ hg₁ hlam hp₀ hθ)
    (alphaStar_eq_acceptanceOp hκ hδ hg₂ hlam hp₀ hθ)
    (acceptanceOp_continuousOn_and_antitoneOn hκ hδ hg₁.le hp₀ hθ).2 fun α _ ↦ ?_
  rw [acceptanceOp_eq_branchForm hθ.le, acceptanceOp_eq_branchForm hθ.le]
  have heff : effectiveClearanceRate κ g₁ δ α ≤ effectiveClearanceRate κ g₂ δ α := by
    rw [effectiveClearanceRate_def, effectiveClearanceRate_def,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hκ (mul_nonneg hδ.le hδ.le)]
  exact branchForm_mono hp₀ hθ (le_max_right _ _) (max_le_max (sub_le_sub_right heff lam) le_rfl)

/-- Equilibrium expected wait `W(α*)` is antitone in offer rate `γ` on `(0, ∞)`. -/
theorem expectedWait_alphaStar_antitoneOn_gamma {κ δ lam p₀ θ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    AntitoneOn (fun g ↦ expectedWait κ δ g lam (alphaStar κ δ g lam p₀ θ)) (Set.Ioi 0) := by
  intro g₁ hg₁ g₂ hg₂ hle; dsimp only
  rcases lt_or_ge lam (κ * g₁) with hlt₁ | hge₁
  · have hlt₂ := hlt₁.trans_le (mul_le_mul_of_nonneg_left hle hκ)
    obtain ⟨hα₁_pos, _, _, _⟩ := (lemma_alpha_star hκ hδ hg₁ hlam hp₀ hθ).1 hlt₁
    rw [expectedWait_alphaStar_of_lt hκ hδ hg₁ hlam hp₀ hθ hlt₁,
      expectedWait_alphaStar_of_lt hκ hδ hg₂ hlam hp₀ hθ hlt₂]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (sub_le_sub_right
      (div_le_div_of_nonneg_left hp₀.le hα₁_pos
        (alphaStar_monoOn_gamma hκ hδ hlam hp₀ hθ hg₁ hg₂ hle)) 1) hθ.le)
  · rw [((lemma_alpha_star hκ hδ hg₁ hlam hp₀ hθ).2 hge₁).2.2]; exact le_top

/-- In equilibrium for `κ > 0`, slot utilization simplifies to `λ * α* / (κ * δ)`. -/
theorem slotUtilization_alphaStar_eq {κ δ γ lam p₀ θ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    slotUtilization κ δ γ lam (alphaStar κ δ γ lam p₀ θ) =
      lam * alphaStar κ δ γ lam p₀ θ / (κ * δ) := by
  rcases lt_or_ge lam (κ * γ) with hlt | hge
  · obtain ⟨hα_pos, _, hlam_lt, _⟩ := (lemma_alpha_star hκ.le hδ hγ hlam hp₀ hθ).1 hlt
    exact slotUtilization_eq_left_of_lt hκ hδ hγ.le hα_pos.le hlam_lt
  · rw [((lemma_alpha_star hκ.le hδ hγ hlam hp₀ hθ).2 hge).1, slotUtilization_zero_alpha,
      mul_zero, zero_div]

/-- Equilibrium slot utilization `U(α*)` is monotone in offer rate `γ` on `(0, ∞)`. -/
theorem slotUtilization_alphaStar_monoOn_gamma {κ δ lam p₀ θ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    MonotoneOn (fun g ↦ slotUtilization κ δ g lam (alphaStar κ δ g lam p₀ θ)) (Set.Ioi 0) :=
  fun g₁ hg₁ g₂ hg₂ hle ↦ by
  dsimp only; rw [slotUtilization_alphaStar_eq hκ hδ hg₁ hlam hp₀ hθ,
    slotUtilization_alphaStar_eq hκ hδ hg₂ hlam hp₀ hθ]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (alphaStar_monoOn_gamma hκ.le hδ hlam hp₀ hθ hg₁ hg₂ hle) hlam.le)
    (mul_pos hκ hδ).le

private lemma hasDerivAt_effectiveClearanceRate {κ γ δ α : ℝ} (hden : α * γ + δ ≠ 0) :
    HasDerivAt (effectiveClearanceRate κ γ δ) (-(κ * γ ^ 2 * δ) / (α * γ + δ) ^ 2) α := by
  rw [show effectiveClearanceRate κ γ δ = fun x ↦ κ * γ * δ / (x * γ + δ) from
    funext (effectiveClearanceRate_def κ γ δ)]
  convert (hasDerivAt_const α (κ * γ * δ)).div (((hasDerivAt_id' α).mul_const γ).add_const δ)
    hden using 1; ring

/-- For `λ < κ * γ`, `alphaStar` is differentiable in `λ` with strictly negative derivative. -/
theorem hasDerivAt_alphaStar_lam_of_lt {κ δ γ lam p₀ θ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ)
    (hγ : 0 < γ) (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hlt : lam < κ * γ) :
    ∃ a' < 0, HasDerivAt (fun l ↦ alphaStar κ δ γ l p₀ θ) a' lam := by
  let f : ℝ → ℝ := fun α ↦ effectiveClearanceRate κ γ δ α - θ * α / (p₀ - α)
  let f' : ℝ → ℝ := fun α ↦ -(κ * γ ^ 2 * δ / (α * γ + δ) ^ 2 + θ * p₀ / (p₀ - α) ^ 2)
  have hf'_neg : ∀ α ∈ Set.Ioo 0 p₀, f' α < 0 := fun α hα ↦ by
    have hα0 := hα.1.le; have hsub := sub_pos.mpr hα.2; have hden : 0 < α * γ + δ := by positivity
    simp only [f']
    linarith [show 0 < κ * γ ^ 2 * δ / (α * γ + δ) ^ 2 + θ * p₀ / (p₀ - α) ^ 2 by positivity]
  have hα₀_mem : alphaStar κ δ γ lam p₀ θ ∈ Set.Ioo 0 p₀ :=
    ⟨((lemma_alpha_star hκ hδ hγ hlam hp₀ hθ).1 hlt).1, alphaStar_lt_p₀ hκ hδ hγ hlam hp₀ hθ⟩
  refine ⟨(f' (alphaStar κ δ γ lam p₀ θ))⁻¹, inv_lt_zero.mpr (hf'_neg _ hα₀_mem),
    hasDerivAt_of_leftInverse_Ioo f f' (fun l ↦ alphaStar κ δ γ l p₀ θ)
      (a := 0) (b := κ * γ) (l := 0) (u := p₀) ⟨hlam, hlt⟩ ?_ ?_ (Or.inr hf'_neg)⟩
  · intro l hl; obtain ⟨hα_pos, _, _, _⟩ := (lemma_alpha_star hκ hδ hγ hl.1 hp₀ hθ).1 hl.2
    have hrate := rate_eq_effectiveClearanceRate_alphaStar hκ hδ hγ hl.1 hp₀ hθ hl.2
    exact ⟨⟨hα_pos, alphaStar_lt_p₀ hκ hδ hγ hl.1 hp₀ hθ⟩, by simp only [f]; linarith⟩
  · intro α hα; have hα0 := hα.1.le
    convert (hasDerivAt_effectiveClearanceRate (κ := κ) (γ := γ) (δ := δ) (α := α)
      (by positivity)).sub (hasDerivAt_theta_div_sub p₀ θ hα.2.ne) using 1; simp only [f']; ring

/-- For `κ * γ < λ`, `alphaStar` has derivative `0` with respect to `λ`. -/
theorem hasDerivAt_alphaStar_lam_of_gt {κ δ γ lam p₀ θ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ)
    (hγ : 0 < γ) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hgt : κ * γ < lam) :
    HasDerivAt (fun l ↦ alphaStar κ δ γ l p₀ θ) 0 lam :=
  (hasDerivAt_const lam 0).congr_of_eventuallyEq <| by
    filter_upwards [Ioi_mem_nhds hgt, Ioi_mem_nhds ((mul_nonneg hκ hγ.le).trans_lt hgt)] with
      l hl_gt hl_pos
    exact ((lemma_alpha_star hκ hδ hγ hl_pos hp₀ hθ).2 hl_gt.le).1

/-- Away from `λ = κ * γ`, `deriv (fun l ↦ alphaStar κ δ γ l p₀ θ) lam ≤ 0`. -/
theorem deriv_alphaStar_lam_nonpos {κ δ γ lam p₀ θ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hne : lam ≠ κ * γ) :
    deriv (fun l ↦ alphaStar κ δ γ l p₀ θ) lam ≤ 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨_, ha', hderiv⟩ := hasDerivAt_alphaStar_lam_of_lt hκ hδ hγ hlam hp₀ hθ hlt
    rw [hderiv.deriv]; exact ha'.le
  · rw [(hasDerivAt_alphaStar_lam_of_gt hκ hδ hγ hp₀ hθ hgt).deriv]

/-- For every `θ > 0`, `alphaStar` is differentiable in `θ` with nonpositive derivative. -/
theorem hasDerivAt_alphaStar_theta {κ δ γ lam p₀ θ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    ∃ a' ≤ 0, HasDerivAt (fun t ↦ alphaStar κ δ γ lam p₀ t) a' θ ∧ (lam < κ * γ → a' < 0) := by
  rcases lt_or_ge lam (κ * γ) with hlt | hge
  · have hκ_pos : 0 < κ := by nlinarith
    let u := min p₀ (δ * (κ * γ - lam) / (lam * γ))
    let f : ℝ → ℝ := fun α ↦ (p₀ / α - 1) * (effectiveClearanceRate κ γ δ α - lam)
    let f' : ℝ → ℝ := fun α ↦ -(p₀ / α ^ 2) * (effectiveClearanceRate κ γ δ α - lam) +
      (p₀ / α - 1) * (-(κ * γ ^ 2 * δ) / (α * γ + δ) ^ 2)
    have hf'_neg : ∀ α ∈ Set.Ioo 0 u, f' α < 0 := fun α hα ↦ by
      have hα_pos := hα.1; have hα_lt_bar := hα.2.trans_le (min_le_right _ _)
      have h1 := sub_pos.mpr ((one_lt_div hα_pos).2 (hα.2.trans_le (min_le_left _ _)))
      have hlamγ := mul_pos hlam hγ; have hden : 0 < (α * γ + δ) ^ 2 := by positivity
      have h2 : 0 < effectiveClearanceRate κ γ δ α - lam := by
        rw [effectiveClearanceRate_def, sub_pos, lt_div_iff₀ (by positivity)]
        rw [lt_div_iff₀ hlamγ] at hα_lt_bar; nlinarith
      exact add_neg
        (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hp₀ (sq_pos_of_pos hα_pos))) h2)
        (mul_neg_of_pos_of_neg h1 (div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hden))
    obtain ⟨hα₀_pos, hα₀_bar, _, _⟩ := (lemma_alpha_star hκ hδ hγ hlam hp₀ hθ).1 hlt
    have hneg := inv_lt_zero.mpr
      (hf'_neg _ ⟨hα₀_pos, lt_min (alphaStar_lt_p₀ hκ hδ hγ hlam hp₀ hθ) hα₀_bar⟩)
    refine ⟨_, hneg.le, hasDerivAt_of_leftInverse_Ioo f f' (fun t ↦ alphaStar κ δ γ lam p₀ t)
      (a := 0) (b := θ + 1) (l := 0) (u := u) ⟨hθ, lt_add_one θ⟩ ?_ ?_ (Or.inr hf'_neg),
      fun _ ↦ hneg⟩
    · intro t ht; obtain ⟨hα_pos, hα_bar, _, _⟩ := (lemma_alpha_star hκ hδ hγ hlam hp₀ ht.1).1 hlt
      have hα_lt := alphaStar_lt_p₀ hκ hδ hγ hlam hp₀ ht.1
      have hrate := rate_eq_effectiveClearanceRate_alphaStar hκ hδ hγ hlam hp₀ ht.1 hlt
      have hsub := (sub_pos.mpr hα_lt).ne'; refine ⟨⟨hα_pos, lt_min hα_lt hα_bar⟩, ?_⟩
      simp only [f]; rw [← hrate]; field_simp [hsub, hα_pos.ne']; ring
    · intro α hα; have hα0 := hα.1.le
      have h1 : HasDerivAt (fun x ↦ p₀ / x - 1) (-(p₀ / α ^ 2)) α := by
        convert ((hasDerivAt_const α p₀).fun_div (hasDerivAt_id' α) hα.1.ne').sub_const 1; ring
      exact h1.mul ((hasDerivAt_effectiveClearanceRate (by positivity)).sub_const lam)
  · refine ⟨0, le_rfl, (hasDerivAt_const θ 0).congr_of_eventuallyEq ?_,
      fun hlt ↦ (hlt.not_ge hge).elim⟩
    exact eventually_of_mem (Ioi_mem_nhds hθ) fun t ht ↦
      ((lemma_alpha_star hκ hδ hγ hlam hp₀ ht).2 hge).1

/-- For all `θ > 0`, `deriv (fun t ↦ alphaStar κ δ γ lam p₀ t) θ ≤ 0`. -/
theorem deriv_alphaStar_theta_nonpos {κ δ γ lam p₀ θ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    deriv (fun t ↦ alphaStar κ δ γ lam p₀ t) θ ≤ 0 := by
  obtain ⟨_, ha', hderiv, _⟩ := hasDerivAt_alphaStar_theta hκ hδ hγ hlam hp₀ hθ
  rwa [hderiv.deriv]

/-- For `λ < κ * γ`, `alphaStar` is differentiable in `γ` with strictly positive derivative. -/
theorem hasDerivAt_alphaStar_gamma_of_lt {κ δ γ lam p₀ θ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ)
    (hγ : 0 < γ) (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hlt : lam < κ * γ) :
    ∃ a' > 0, HasDerivAt (fun g ↦ alphaStar κ δ g lam p₀ θ) a' γ := by
  have hκ_pos : 0 < κ := by nlinarith
  let r : ℝ → ℝ := fun α ↦ lam + θ * α / (p₀ - α); let r' : ℝ → ℝ := fun α ↦ θ * p₀ / (p₀ - α) ^ 2
  let f : ℝ → ℝ := fun α ↦ r α * δ / (κ * δ - α * r α)
  let f' : ℝ → ℝ := fun α ↦
    (r' α * δ * (κ * δ - α * r α) - r α * δ * -(r α + α * r' α)) / (κ * δ - α * r α) ^ 2
  have hf_eq : ∀ g > lam / κ, f (alphaStar κ δ g lam p₀ θ) = g := fun g hg ↦ by
    have hg_pos := (div_pos hlam hκ_pos).trans hg
    have hr_val := rate_eq_effectiveClearanceRate_alphaStar hκ hδ hg_pos hlam hp₀ hθ
      ((div_lt_iff₀' hκ_pos).mp hg)
    have hα0 := alphaStar_nonneg κ δ g lam p₀ θ
    have hden : alphaStar κ δ g lam p₀ θ * g + δ ≠ 0 := by positivity
    dsimp only [f]
    rw [show r (alphaStar κ δ g lam p₀ θ) = _ from hr_val, effectiveClearanceRate_def]
    field_simp [hden, hκ_pos.ne', hδ.ne']; ring
  have hγ_gt := (div_lt_iff₀' hκ_pos).mpr hlt; have hγ1_gt := hγ_gt.trans (lt_add_one γ)
  let α₀ := alphaStar κ δ γ lam p₀ θ; let α₁ := alphaStar κ δ (γ + 1) lam p₀ θ
  have hα₁_lt_p₀ := alphaStar_lt_p₀ hκ hδ (by linarith : 0 < γ + 1) hlam hp₀ hθ
  have hα₀_pos := ((lemma_alpha_star hκ hδ hγ hlam hp₀ hθ).1 hlt).1
  have hα₀_lt_α₁ : α₀ < α₁ := lt_of_le_of_ne
    (alphaStar_monoOn_gamma hκ hδ hlam hp₀ hθ hγ
      (Set.mem_Ioi.mpr (by linarith)) (lt_add_one γ).le)
    fun heq ↦ by
      have hg0 := hf_eq γ hγ_gt; rw [show alphaStar κ δ γ lam p₀ θ = α₀ from rfl, heq] at hg0
      linarith [hf_eq (γ + 1) hγ1_gt]
  have hr_pos_of : ∀ α ∈ Set.Ioo 0 α₁, 0 < r α := fun α hα ↦ by
    have hα_pos := hα.1; have hsub := sub_pos.mpr (hα.2.trans hα₁_lt_p₀)
    dsimp only [r]; linarith [div_nonneg (mul_nonneg hθ.le hα_pos.le) hsub.le]
  have hden_pos : ∀ α ∈ Set.Ioo 0 α₁, 0 < κ * δ - α * r α := fun α hα ↦ by
    have hsub1 := sub_pos.mpr (hα.2.trans hα₁_lt_p₀); have hsub2 := sub_pos.mpr hα₁_lt_p₀
    have hr_lt : r α < r α₁ := by
      have hfrac : θ * α / (p₀ - α) < θ * α₁ / (p₀ - α₁) := by
        rw [div_lt_div_iff₀ hsub1 hsub2]; nlinarith [mul_pos hθ hp₀, hα.2]
      dsimp only [r]; linarith
    have hr_p := hr_pos_of α hα; have hmul : α * r α < α₁ * r α₁ := by nlinarith [hα.2]
    have hr1 := rate_eq_effectiveClearanceRate_alphaStar hκ hδ (by linarith : 0 < γ + 1)
      hlam hp₀ hθ ((div_lt_iff₀' hκ_pos).mp hγ1_gt)
    have hd1 : 0 < κ * δ - α₁ * r α₁ := by
      have hα₁0 := (hα₀_pos.trans hα₀_lt_α₁).le
      have hden1 : 0 < α₁ * (γ + 1) + δ := by positivity
      dsimp only [r]; rw [hr1, effectiveClearanceRate_def, sub_pos, mul_div_assoc',
        div_lt_iff₀ hden1]; nlinarith [mul_pos hκ_pos (mul_pos hδ hδ)]
    linarith
  have hf'_pos : ∀ α ∈ Set.Ioo 0 α₁, 0 < f' α := fun α hα ↦ by
    have hα_pos := hα.1; have hsub := sub_pos.mpr (hα.2.trans hα₁_lt_p₀)
    have hr_p := hr_pos_of α hα; have hr'_p : 0 < r' α := by dsimp only [r']; positivity
    have hd_p := hden_pos α hα; have ht1 : 0 < r' α * δ * (κ * δ - α * r α) := by positivity
    have ht2 : 0 < r α * δ * (r α + α * r' α) := by positivity
    exact div_pos (by linarith) (sq_pos_of_pos hd_p)
  refine ⟨(f' α₀)⁻¹, inv_pos.mpr (hf'_pos α₀ ⟨hα₀_pos, hα₀_lt_α₁⟩),
    hasDerivAt_of_leftInverse_Ioo f f' (fun g ↦ alphaStar κ δ g lam p₀ θ)
      (a := lam / κ) (b := γ + 1) (l := 0) (u := α₁) ⟨hγ_gt, lt_add_one γ⟩ ?_ ?_ (Or.inl hf'_pos)⟩
  · intro g hg; have hg_pos := (div_pos hlam hκ_pos).trans hg.1
    have hg_pos_α :=
      ((lemma_alpha_star hκ hδ hg_pos hlam hp₀ hθ).1 ((div_lt_iff₀' hκ_pos).mp hg.1)).1
    have hg_le := alphaStar_monoOn_gamma hκ hδ hlam hp₀ hθ hg_pos
      (Set.mem_Ioi.mpr (by linarith)) hg.2.le
    refine ⟨⟨hg_pos_α, lt_of_le_of_ne hg_le fun heq ↦ ?_⟩, hf_eq g hg.1⟩
    have hf1 := hf_eq g hg.1; rw [heq] at hf1; linarith [hf_eq (γ + 1) hγ1_gt, hg.2]
  · intro α hα
    have hr_deriv := (hasDerivAt_theta_div_sub p₀ θ (hα.2.trans hα₁_lt_p₀).ne).const_add lam
    have hd_deriv : HasDerivAt (fun x ↦ κ * δ - x * r x) (-(r α + α * r' α)) α := by
      simpa only [one_mul] using ((hasDerivAt_id' α).fun_mul hr_deriv).const_sub (κ * δ)
    exact (hr_deriv.mul_const δ).div hd_deriv (hden_pos α hα).ne'

/-- For `κ * γ < λ`, `alphaStar` has derivative `0` with respect to offer rate `γ`. -/
theorem hasDerivAt_alphaStar_gamma_of_gt {κ δ γ lam p₀ θ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ)
    (hγ : 0 < γ) (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hgt : κ * γ < lam) :
    HasDerivAt (fun g ↦ alphaStar κ δ g lam p₀ θ) 0 γ := by
  have hcont : ContinuousAt (fun g ↦ κ * g) γ := by fun_prop
  exact (hasDerivAt_const γ 0).congr_of_eventuallyEq <| by
    filter_upwards [hcont.tendsto.eventually (isOpen_Iio.mem_nhds hgt), Ioi_mem_nhds hγ] with
      g hlt hg
    exact ((lemma_alpha_star hκ hδ hg hlam hp₀ hθ).2 hlt.le).1

/-- Away from `λ = κ * γ`, `0 ≤ deriv (fun g ↦ alphaStar κ δ g lam p₀ θ) γ`. -/
theorem deriv_alphaStar_gamma_nonneg {κ δ γ lam p₀ θ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hne : lam ≠ κ * γ) :
    0 ≤ deriv (fun g ↦ alphaStar κ δ g lam p₀ θ) γ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨_, ha', hderiv⟩ := hasDerivAt_alphaStar_gamma_of_lt hκ hδ hγ hlam hp₀ hθ hlt
    rw [hderiv.deriv]; exact ha'.le
  · rw [(hasDerivAt_alphaStar_gamma_of_gt hκ hδ hγ hlam hp₀ hθ hgt).deriv]

/-- For `λ < κ * γ`, `(expectedWait κ δ γ lam (alphaStar ...)).toReal` is differentiable in `γ`
with strictly negative derivative. -/
theorem hasDerivAt_expectedWait_toReal_alphaStar_gamma_of_lt {κ δ γ lam p₀ θ : ℝ} (hκ : 0 ≤ κ)
    (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hlt : lam < κ * γ) :
    ∃ w' < 0,
      HasDerivAt (fun g ↦ (expectedWait κ δ g lam (alphaStar κ δ g lam p₀ θ)).toReal) w' γ := by
  obtain ⟨a', ha'_pos, hderiv_α⟩ := hasDerivAt_alphaStar_gamma_of_lt hκ hδ hγ hlam hp₀ hθ hlt
  obtain ⟨hα_pos, _, _, _⟩ := (lemma_alpha_star hκ hδ hγ hlam hp₀ hθ).1 hlt
  have hform : HasDerivAt (fun g ↦ (p₀ / alphaStar κ δ g lam p₀ θ - 1) / θ)
      (-(p₀ * a' / alphaStar κ δ γ lam p₀ θ ^ 2) / θ) γ := by
    convert (((hasDerivAt_const γ p₀).div hderiv_α hα_pos.ne').sub_const 1).div_const θ using 1
    ring
  have hcont : ContinuousAt (fun g ↦ κ * g) γ := by fun_prop
  exact ⟨_, div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hθ,
    hform.congr_of_eventuallyEq <| by
      filter_upwards [hcont.tendsto.eventually (isOpen_Ioi.mem_nhds hlt), Ioi_mem_nhds hγ] with
        g hlt hg
      exact expectedWait_toReal_alphaStar_of_lt hκ hδ hg hlam hp₀ hθ hlt⟩

/-- For `λ < κ * γ`, `deriv (fun g ↦ (expectedWait ...).toReal) γ ≤ 0`. -/
theorem deriv_expectedWait_toReal_alphaStar_gamma_nonpos {κ δ γ lam p₀ θ : ℝ} (hκ : 0 ≤ κ)
    (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hlt : lam < κ * γ) :
    deriv (fun g ↦ (expectedWait κ δ g lam (alphaStar κ δ g lam p₀ θ)).toReal) γ ≤ 0 := by
  obtain ⟨w', hw', hderiv⟩ :=
    hasDerivAt_expectedWait_toReal_alphaStar_gamma_of_lt hκ hδ hγ hlam hp₀ hθ hlt
  rw [hderiv.deriv]; exact hw'.le

/-- Away from `λ = κ * γ`, `U(α*)` is differentiable in `γ` with nonnegative derivative. -/
theorem hasDerivAt_slotUtilization_alphaStar_gamma_of_ne {κ δ γ lam p₀ θ : ℝ} (hκ : 0 < κ)
    (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) (hne : lam ≠ κ * γ) :
    ∃ u' ≥ 0, HasDerivAt (fun g ↦ slotUtilization κ δ g lam (alphaStar κ δ g lam p₀ θ)) u' γ ∧
      (lam < κ * γ → 0 < u') := by
  have hev : ∀ᶠ g in 𝓝 γ, slotUtilization κ δ g lam (alphaStar κ δ g lam p₀ θ) =
      lam * alphaStar κ δ g lam p₀ θ / (κ * δ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hγ) fun g hg ↦
      slotUtilization_alphaStar_eq hκ hδ hg hlam hp₀ hθ
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨a', ha'_pos, hderiv_α⟩ :=
      hasDerivAt_alphaStar_gamma_of_lt hκ.le hδ hγ hlam hp₀ hθ hlt
    have hu' : 0 < lam * a' / (κ * δ) := div_pos (mul_pos hlam ha'_pos) (mul_pos hκ hδ)
    exact ⟨_, hu'.le, ((hderiv_α.const_mul lam).div_const (κ * δ)).congr_of_eventuallyEq hev,
      fun _ ↦ hu'⟩
  · have hderiv_α := hasDerivAt_alphaStar_gamma_of_gt hκ.le hδ hγ hlam hp₀ hθ hgt
    have h0 : HasDerivAt (fun g ↦ lam * alphaStar κ δ g lam p₀ θ / (κ * δ)) 0 γ := by
      simpa only [mul_zero, zero_div] using (hderiv_α.const_mul lam).div_const (κ * δ)
    exact ⟨0, le_rfl, h0.congr_of_eventuallyEq hev, fun hlt ↦ (hlt.not_gt hgt).elim⟩

/-- Away from `λ = κ * γ`, `0 ≤ deriv (fun g ↦ slotUtilization κ δ g lam (alphaStar ...)) γ`. -/
theorem deriv_slotUtilization_alphaStar_gamma_nonneg {κ δ γ lam p₀ θ : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ)
    (hne : lam ≠ κ * γ) :
    0 ≤ deriv (fun g ↦ slotUtilization κ δ g lam (alphaStar κ δ g lam p₀ θ)) γ := by
  obtain ⟨_, hu', hderiv, _⟩ :=
    hasDerivAt_slotUtilization_alphaStar_gamma_of_ne hκ hδ hγ hlam hp₀ hθ hne
  rwa [hderiv.deriv]

/-- **Comparative Statics of `α*`**: global monotonicity on `(0, ∞)`, differentiability away from
the stability kink `λ = κ * γ`, and derivative signs for `α*`, `W(α*).toReal`, and `U(α*)`. -/
theorem lemma_alpha_cs {κ δ γ lam p₀ θ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 < lam) (hp₀ : 0 < p₀) (hθ : 0 < θ) :
    ((lam ≠ κ * γ → deriv (fun l ↦ alphaStar κ δ γ l p₀ θ) lam ≤ 0) ∧
      deriv (fun t ↦ alphaStar κ δ γ lam p₀ t) θ ≤ 0 ∧
      (lam ≠ κ * γ → 0 ≤ deriv (fun g ↦ alphaStar κ δ g lam p₀ θ) γ) ∧
      (lam < κ * γ →
        deriv (fun g ↦ (expectedWait κ δ g lam (alphaStar κ δ g lam p₀ θ)).toReal) γ ≤ 0) ∧
      (lam ≠ κ * γ →
        0 ≤ deriv (fun g ↦ slotUtilization κ δ g lam (alphaStar κ δ g lam p₀ θ)) γ)) ∧
    (AntitoneOn (fun l ↦ alphaStar κ δ γ l p₀ θ) (Set.Ioi 0) ∧
      AntitoneOn (fun t ↦ alphaStar κ δ γ lam p₀ t) (Set.Ioi 0) ∧
      MonotoneOn (fun g ↦ alphaStar κ δ g lam p₀ θ) (Set.Ioi 0) ∧
      AntitoneOn (fun g ↦ expectedWait κ δ g lam (alphaStar κ δ g lam p₀ θ)) (Set.Ioi 0) ∧
      MonotoneOn (fun g ↦ slotUtilization κ δ g lam (alphaStar κ δ g lam p₀ θ)) (Set.Ioi 0)) ∧
    ((lam ≠ κ * γ → DifferentiableAt ℝ (fun l ↦ alphaStar κ δ γ l p₀ θ) lam) ∧
      DifferentiableAt ℝ (fun t ↦ alphaStar κ δ γ lam p₀ t) θ ∧
      (lam ≠ κ * γ → DifferentiableAt ℝ (fun g ↦ alphaStar κ δ g lam p₀ θ) γ) ∧
      (lam < κ * γ →
        DifferentiableAt ℝ
          (fun g ↦ (expectedWait κ δ g lam (alphaStar κ δ g lam p₀ θ)).toReal) γ) ∧
      (lam ≠ κ * γ →
        DifferentiableAt ℝ
          (fun g ↦ slotUtilization κ δ g lam (alphaStar κ δ g lam p₀ θ)) γ)) := by
  refine ⟨⟨deriv_alphaStar_lam_nonpos hκ.le hδ hγ hlam hp₀ hθ,
      deriv_alphaStar_theta_nonpos hκ.le hδ hγ hlam hp₀ hθ,
      deriv_alphaStar_gamma_nonneg hκ.le hδ hγ hlam hp₀ hθ,
      deriv_expectedWait_toReal_alphaStar_gamma_nonpos hκ.le hδ hγ hlam hp₀ hθ,
      deriv_slotUtilization_alphaStar_gamma_nonneg hκ hδ hγ hlam hp₀ hθ⟩,
    ⟨alphaStar_antitoneOn_lam hκ.le hδ hγ hp₀ hθ,
      alphaStar_antitoneOn_theta hκ.le hδ hγ hlam hp₀,
      alphaStar_monoOn_gamma hκ.le hδ hlam hp₀ hθ,
      expectedWait_alphaStar_antitoneOn_gamma hκ.le hδ hlam hp₀ hθ,
      slotUtilization_alphaStar_monoOn_gamma hκ hδ hlam hp₀ hθ⟩,
    ⟨fun hne ↦ ?_, ?_, fun hne ↦ ?_, fun hlt ↦ ?_, fun hne ↦ ?_⟩⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨_, _, hderiv⟩ := hasDerivAt_alphaStar_lam_of_lt hκ.le hδ hγ hlam hp₀ hθ hlt
      exact hderiv.differentiableAt
    · exact (hasDerivAt_alphaStar_lam_of_gt hκ.le hδ hγ hp₀ hθ hgt).differentiableAt
  · obtain ⟨_, _, hderiv, _⟩ := hasDerivAt_alphaStar_theta hκ.le hδ hγ hlam hp₀ hθ
    exact hderiv.differentiableAt
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨_, _, hderiv⟩ := hasDerivAt_alphaStar_gamma_of_lt hκ.le hδ hγ hlam hp₀ hθ hlt
      exact hderiv.differentiableAt
    · exact (hasDerivAt_alphaStar_gamma_of_gt hκ.le hδ hγ hlam hp₀ hθ hgt).differentiableAt
  · obtain ⟨_, _, hderiv⟩ :=
      hasDerivAt_expectedWait_toReal_alphaStar_gamma_of_lt hκ.le hδ hγ hlam hp₀ hθ hlt
    exact hderiv.differentiableAt
  · obtain ⟨_, _, hderiv, _⟩ :=
      hasDerivAt_slotUtilization_alphaStar_gamma_of_ne hκ hδ hγ hlam hp₀ hθ hne
    exact hderiv.differentiableAt

/-- `ChildcareClassroom` specialization of `lemma_alpha_cs` for `1 ≤ c.slots`. -/
theorem lemma_alpha_cs_classroom {c : ChildcareClassroom} (hK : 1 ≤ c.slots)
    (hδ : 0 < c.departureRate) (hγ : 0 < c.offerRate) (hlam : 0 < c.arrivalRate)
    (hp₀ : 0 < c.initAcceptProb) (hθ : 0 < c.impatienceRate) :
    ((c.arrivalRate ≠ (c.slots : ℝ) * c.offerRate →
        deriv (fun l ↦ alphaStar (c.slots : ℝ) c.departureRate c.offerRate l
          c.initAcceptProb c.impatienceRate) c.arrivalRate ≤ 0) ∧
      deriv (fun t ↦ alphaStar (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
        c.initAcceptProb t) c.impatienceRate ≤ 0 ∧
      (c.arrivalRate ≠ (c.slots : ℝ) * c.offerRate →
        0 ≤ deriv (fun g ↦ alphaStar (c.slots : ℝ) c.departureRate g c.arrivalRate
          c.initAcceptProb c.impatienceRate) c.offerRate) ∧
      (c.arrivalRate < (c.slots : ℝ) * c.offerRate →
        deriv (fun g ↦ (expectedWait (c.slots : ℝ) c.departureRate g c.arrivalRate
          (alphaStar (c.slots : ℝ) c.departureRate g c.arrivalRate
            c.initAcceptProb c.impatienceRate)).toReal) c.offerRate ≤ 0) ∧
      (c.arrivalRate ≠ (c.slots : ℝ) * c.offerRate →
        0 ≤ deriv (fun g ↦ slotUtilization (c.slots : ℝ) c.departureRate g c.arrivalRate
          (alphaStar (c.slots : ℝ) c.departureRate g c.arrivalRate
            c.initAcceptProb c.impatienceRate)) c.offerRate)) ∧
    (AntitoneOn (fun l ↦ alphaStar (c.slots : ℝ) c.departureRate c.offerRate l
        c.initAcceptProb c.impatienceRate) (Set.Ioi 0) ∧
      AntitoneOn (fun t ↦ alphaStar (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
        c.initAcceptProb t) (Set.Ioi 0) ∧
      MonotoneOn (fun g ↦ alphaStar (c.slots : ℝ) c.departureRate g c.arrivalRate
        c.initAcceptProb c.impatienceRate) (Set.Ioi 0) ∧
      AntitoneOn (fun g ↦ expectedWait (c.slots : ℝ) c.departureRate g c.arrivalRate
        (alphaStar (c.slots : ℝ) c.departureRate g c.arrivalRate
          c.initAcceptProb c.impatienceRate)) (Set.Ioi 0) ∧
      MonotoneOn (fun g ↦ slotUtilization (c.slots : ℝ) c.departureRate g c.arrivalRate
        (alphaStar (c.slots : ℝ) c.departureRate g c.arrivalRate
          c.initAcceptProb c.impatienceRate)) (Set.Ioi 0)) ∧
    ((c.arrivalRate ≠ (c.slots : ℝ) * c.offerRate →
        DifferentiableAt ℝ (fun l ↦ alphaStar (c.slots : ℝ) c.departureRate c.offerRate l
          c.initAcceptProb c.impatienceRate) c.arrivalRate) ∧
      DifferentiableAt ℝ (fun t ↦ alphaStar (c.slots : ℝ) c.departureRate c.offerRate
        c.arrivalRate c.initAcceptProb t) c.impatienceRate ∧
      (c.arrivalRate ≠ (c.slots : ℝ) * c.offerRate →
        DifferentiableAt ℝ (fun g ↦ alphaStar (c.slots : ℝ) c.departureRate g c.arrivalRate
          c.initAcceptProb c.impatienceRate) c.offerRate) ∧
      (c.arrivalRate < (c.slots : ℝ) * c.offerRate →
        DifferentiableAt ℝ (fun g ↦ (expectedWait (c.slots : ℝ) c.departureRate g c.arrivalRate
          (alphaStar (c.slots : ℝ) c.departureRate g c.arrivalRate
            c.initAcceptProb c.impatienceRate)).toReal) c.offerRate) ∧
      (c.arrivalRate ≠ (c.slots : ℝ) * c.offerRate →
        DifferentiableAt ℝ (fun g ↦ slotUtilization (c.slots : ℝ) c.departureRate g c.arrivalRate
          (alphaStar (c.slots : ℝ) c.departureRate g c.arrivalRate
            c.initAcceptProb c.impatienceRate)) c.offerRate)) :=
  lemma_alpha_cs (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK)) hδ hγ hlam hp₀ hθ

end Papers.arxiv_2610_12732
