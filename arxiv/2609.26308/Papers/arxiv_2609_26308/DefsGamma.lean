module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Payman Eskandari, "On two families of
   period integrals related to Catalan's constant", arXiv:2609.26308,
   https://arxiv.org/abs/2609.26308v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26308.Defs

import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Hypergeometric Families, Convergence Criteria, and Gamma Factors

This module develops the hypergeometric families of period integrals on the unit square $[0, 1]^2$,
establishes their sharp integrability criteria (including the 5-parameter real-exponent master
criterion and the Rivoal–Zudilin family), and proves the rationality, shift-ratio, and
Beta-function identities for the Gamma-factor $A_\varepsilon(m, n)$.

## Main declarations

* `Papers.arxiv_2609_26308.integrableOn_rpow_unitSquare`: master 5-parameter real-exponent
  integrability criterion on $[0, 1]^2$ when $\alpha, \beta, \gamma, \delta > -1$ and
  $\gamma + \delta - \rho > -2$.
* `Papers.arxiv_2609_26308.rzHypergeomIntegrand`,
  `Papers.arxiv_2609_26308.rzHypergeomIntegral`,
  `Papers.arxiv_2609_26308.integrableOn_rzHypergeomIntegrand_iff`: the 5-parameter Rivoal–Zudilin
  hypergeometric family and its sharp convergence criterion.
* `Papers.arxiv_2609_26308.origHypergeomIntegrand`,
  `Papers.arxiv_2609_26308.origHypergeomIntegral`,
  `Papers.arxiv_2609_26308.integrableOn_origHypergeomIntegrand_iff`: the 3-parameter
  hypergeometric subfamily and its sharp convergence criterion.
* `Papers.arxiv_2609_26308.hypergeomIntegrand`, `Papers.arxiv_2609_26308.hypergeomIntegral`,
  `Papers.arxiv_2609_26308.integrableOn_hypergeomIntegrand_iff`: the reparametrized
  hypergeometric family $J(s, m, n)$ and its sharp convergence criterion
  $m \ge 0,\; n \ge 0,\; s + n \ge 0$.
* `Papers.arxiv_2609_26308.gammaFactor`, `Papers.arxiv_2609_26308.motivicPlaneIntegral`,
  `Papers.arxiv_2609_26308.hypergeomPlaneIntegral`,
  `Papers.arxiv_2609_26308.renormHypergeomIntegral`: the rational Gamma-factor
  $A_\varepsilon(m, n)$, the special-plane integrals $I_\varepsilon(m, n)$, $J_\varepsilon(m, n)$,
  and $\widehat{J}_\varepsilon(m, n)$, together with rationality, Gamma shift-ratio, and
  Beta-function identities.

## Source correspondence

* `main-v1.tex`: Sections 1 and 2, Section 4.2 (`\label{eq J special plane notation}`, and
  Gamma-factor shift identities in the proof of
  Corollary 4.6), and Section 5 (special-plane notation `I_ε(m, n)` and Gamma/Beta identities in
  Sections 5.1–5.3).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_26308

open MeasureTheory Set

/-! ### Master 5-parameter real-exponent integrability on `[0, 1]^2` -/

/-- Master 5-parameter real-exponent integrability theorem on `unitSquare`:
`x^α * y^β * (1 - x)^γ * (1 - y)^δ / (1 - x y)^ρ` is integrable on `[0, 1]^2` whenever
`α, β, γ, δ > -1` and `γ + δ - ρ > -2`. -/
theorem integrableOn_rpow_unitSquare {α β γ δ ρ : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hγ : -1 < γ) (hδ : -1 < δ) (hγδ : -2 < γ + δ - ρ) :
    IntegrableOn (fun q : ℝ × ℝ ↦
      q.1 ^ α * q.2 ^ β * (1 - q.1) ^ γ * (1 - q.2) ^ δ / (1 - q.1 * q.2) ^ ρ) unitSquare := by
  rw [IntegrableOn, ← Measure.restrict_congr_set unitSquareInterior_ae_eq_unitSquare]
  have hmeas : AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦
        q.1 ^ α * q.2 ^ β * (1 - q.1) ^ γ * (1 - q.2) ^ δ / (1 - q.1 * q.2) ^ ρ)
      (volume.restrict unitSquareInterior) := by
    have h1 : Measurable (fun q : ℝ × ℝ ↦ q.1 ^ α) := measurable_fst.pow_const α
    have h2 : Measurable (fun q : ℝ × ℝ ↦ q.2 ^ β) := measurable_snd.pow_const β
    have h3 : Measurable (fun q : ℝ × ℝ ↦ (1 - q.1) ^ γ) :=
      (measurable_const.sub measurable_fst).pow_const γ
    have h4 : Measurable (fun q : ℝ × ℝ ↦ (1 - q.2) ^ δ) :=
      (measurable_const.sub measurable_snd).pow_const δ
    have h5 : Measurable (fun q : ℝ × ℝ ↦ (1 - q.1 * q.2) ^ ρ) :=
      (measurable_const.sub (measurable_fst.mul measurable_snd)).pow_const ρ
    exact ((((h1.mul h2).mul h3).mul h4).div h5).aestronglyMeasurable
  by_cases hρ : ρ ≤ 0
  · have hprod : IntegrableOn
        (fun q : ℝ × ℝ ↦ (q.1 ^ α * (1 - q.1) ^ γ) * (q.2 ^ β * (1 - q.2) ^ δ))
        unitSquareInterior := by
      rw [IntegrableOn, unitSquareInterior_def, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (beta_Ioo_integrableOn α γ hα hγ).mul_prod (beta_Ioo_integrableOn β δ hβ hδ)
    refine hprod.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_unitSquareInterior] with q hq
    have h1xy_pos : 0 < 1 - q.1 * q.2 := by nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
    have hden : (1 - q.1 * q.2) ^ (-ρ) ≤ 1 :=
      Real.rpow_le_one h1xy_pos.le (by nlinarith [hq.1.1, hq.2.1]) (by linarith)
    have hmul : 0 ≤ q.1 ^ α * q.2 ^ β * (1 - q.1) ^ γ * (1 - q.2) ^ δ :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hq.1.1.le α)
        (Real.rpow_nonneg hq.2.1.le β)) (Real.rpow_nonneg (sub_nonneg.2 hq.1.2.le) γ))
        (Real.rpow_nonneg (sub_nonneg.2 hq.2.2.le) δ)
    rw [Real.norm_of_nonneg (div_nonneg hmul (Real.rpow_nonneg h1xy_pos.le ρ)), div_eq_mul_inv,
      ← Real.rpow_neg h1xy_pos.le]
    calc q.1 ^ α * q.2 ^ β * (1 - q.1) ^ γ * (1 - q.2) ^ δ * (1 - q.1 * q.2) ^ (-ρ)
        ≤ q.1 ^ α * q.2 ^ β * (1 - q.1) ^ γ * (1 - q.2) ^ δ * 1 := by gcongr
      _ = (q.1 ^ α * (1 - q.1) ^ γ) * (q.2 ^ β * (1 - q.2) ^ δ) := by ring
  · have hρ_pos : 0 < ρ := lt_of_not_ge hρ
    let a : ℝ := γ + 1
    let b : ℝ := δ + 1
    have ha : 0 < a := by dsimp [a]; linarith
    have hb : 0 < b := by dsimp [b]; linarith
    let θ : ℝ := a / (a + b)
    have hθ0 : 0 < θ := div_pos ha (add_pos ha hb)
    have hθ1 : θ < 1 := (div_lt_one (add_pos ha hb)).2 (by linarith)
    have h1θ : 1 - θ = b / (a + b) := by
      dsimp [θ]; field_simp [(add_pos ha hb).ne']; ring
    have hγ' : -1 < γ - θ * ρ := by
      have hlt : ρ < a + b := by dsimp [a, b]; linarith
      have : θ * ρ < a := by
        dsimp [θ]
        calc a / (a + b) * ρ < a / (a + b) * (a + b) := by gcongr
          _ = a := div_mul_cancel₀ a (add_pos ha hb).ne'
      dsimp [a] at this; linarith
    have hδ' : -1 < δ - (1 - θ) * ρ := by
      have hlt : ρ < a + b := by dsimp [a, b]; linarith
      have : (1 - θ) * ρ < b := by
        rw [h1θ]
        calc b / (a + b) * ρ < b / (a + b) * (a + b) := by gcongr
          _ = b := div_mul_cancel₀ b (add_pos ha hb).ne'
      dsimp [b] at this; linarith
    have hprod : IntegrableOn
        (fun q : ℝ × ℝ ↦ (q.1 ^ α * (1 - q.1) ^ (γ - θ * ρ)) *
          (q.2 ^ β * (1 - q.2) ^ (δ - (1 - θ) * ρ))) unitSquareInterior := by
      rw [IntegrableOn, unitSquareInterior_def, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (beta_Ioo_integrableOn α (γ - θ * ρ) hα hγ').mul_prod
        (beta_Ioo_integrableOn β (δ - (1 - θ) * ρ) hβ hδ')
    refine hprod.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_unitSquareInterior] with q hq
    have h1x_pos : 0 < 1 - q.1 := sub_pos.2 hq.1.2
    have h1y_pos : 0 < 1 - q.2 := sub_pos.2 hq.2.2
    have h1xy_pos : 0 < 1 - q.1 * q.2 := by nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
    have hgeom : (1 - q.1) ^ θ * (1 - q.2) ^ (1 - θ) ≤ 1 - q.1 * q.2 := by
      have hp1 : (1 - q.1) ^ θ ≤ (1 - q.1 * q.2) ^ θ :=
        Real.rpow_le_rpow h1x_pos.le (by nlinarith [hq.1.1, hq.2.2]) hθ0.le
      have hp2 : (1 - q.2) ^ (1 - θ) ≤ (1 - q.1 * q.2) ^ (1 - θ) :=
        Real.rpow_le_rpow h1y_pos.le (by nlinarith [hq.1.2, hq.2.1]) (by linarith)
      calc (1 - q.1) ^ θ * (1 - q.2) ^ (1 - θ)
          ≤ (1 - q.1 * q.2) ^ θ * (1 - q.1 * q.2) ^ (1 - θ) :=
            mul_le_mul hp1 hp2 (Real.rpow_nonneg h1y_pos.le _) (Real.rpow_nonneg h1xy_pos.le _)
        _ = (1 - q.1 * q.2) ^ (θ + (1 - θ)) := (Real.rpow_add h1xy_pos _ _).symm
        _ = 1 - q.1 * q.2 := by simp
    have hden_le : (1 - q.1 * q.2) ^ (-ρ) ≤ (1 - q.1) ^ (-θ * ρ) * (1 - q.2) ^ (-(1 - θ) * ρ) := by
      have hr : (1 - q.1 * q.2) ^ (-ρ) ≤ ((1 - q.1) ^ θ * (1 - q.2) ^ (1 - θ)) ^ (-ρ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hgeom (by linarith)
      rw [Real.mul_rpow (Real.rpow_nonneg h1x_pos.le _) (Real.rpow_nonneg h1y_pos.le _),
        ← Real.rpow_mul h1x_pos.le, ← Real.rpow_mul h1y_pos.le] at hr
      simpa only [mul_neg, neg_mul] using hr
    have hmul : 0 ≤ q.1 ^ α * q.2 ^ β * (1 - q.1) ^ γ * (1 - q.2) ^ δ :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hq.1.1.le α)
        (Real.rpow_nonneg hq.2.1.le β)) (Real.rpow_nonneg h1x_pos.le γ))
        (Real.rpow_nonneg h1y_pos.le δ)
    rw [Real.norm_of_nonneg (div_nonneg hmul (Real.rpow_nonneg h1xy_pos.le ρ)), div_eq_mul_inv,
      ← Real.rpow_neg h1xy_pos.le]
    have hexp_x : γ + -(θ * ρ) = γ - θ * ρ := by ring
    have hexp_y : δ + -((1 - θ) * ρ) = δ - (1 - θ) * ρ := by ring
    calc q.1 ^ α * q.2 ^ β * (1 - q.1) ^ γ * (1 - q.2) ^ δ * (1 - q.1 * q.2) ^ (-ρ)
        ≤ q.1 ^ α * q.2 ^ β * (1 - q.1) ^ γ * (1 - q.2) ^ δ *
            ((1 - q.1) ^ (-θ * ρ) * (1 - q.2) ^ (-(1 - θ) * ρ)) := by gcongr
      _ = q.1 ^ α * ((1 - q.1) ^ γ * (1 - q.1) ^ (-(θ * ρ))) *
            (q.2 ^ β * ((1 - q.2) ^ δ * (1 - q.2) ^ (-((1 - θ) * ρ)))) := by
          simp only [neg_mul]; ring
      _ = (q.1 ^ α * (1 - q.1) ^ (γ - θ * ρ)) *
            (q.2 ^ β * (1 - q.2) ^ (δ - (1 - θ) * ρ)) := by
          rw [← Real.rpow_add h1x_pos, ← Real.rpow_add h1y_pos, hexp_x, hexp_y]

/-! ### Rivoal–Zudilin and reparametrized hypergeometric families -/

private lemma rzHypergeomIntegrand_nonneg {a₁ a₂ a₃ b₁ b₂ : ℤ} {q : ℝ × ℝ}
    (hq : q ∈ unitSquareInterior) :
    0 ≤ q.1 ^ ((a₁ : ℝ) - 1 / 2) * q.2 ^ a₂ * (1 - q.1) ^ b₁ *
      (1 - q.2) ^ ((b₂ : ℝ) - 1 / 2) / (1 - q.1 * q.2) ^ (a₃ + 1) := by
  have h1xy : 0 < 1 - q.1 * q.2 := by nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hq.1.1.le _)
    (zpow_nonneg hq.2.1.le _)) (zpow_nonneg (sub_nonneg.2 hq.1.2.le) _))
    (Real.rpow_nonneg (sub_nonneg.2 hq.2.2.le) _)) (zpow_nonneg h1xy.le _)

/-- The 5-parameter Rivoal–Zudilin hypergeometric integrand on `[0, 1]^2`. -/
@[expose] noncomputable def rzHypergeomIntegrand (a₁ a₂ a₃ b₁ b₂ : ℤ) (q : ℝ × ℝ) : ℝ :=
  q.1 ^ ((a₁ : ℝ) - 1 / 2) * q.2 ^ a₂ * (1 - q.1) ^ b₁ *
    (1 - q.2) ^ ((b₂ : ℝ) - 1 / 2) / (1 - q.1 * q.2) ^ (a₃ + 1)

/-- The 5-parameter Rivoal–Zudilin hypergeometric integral over `[0, 1]^2`. -/
@[expose] noncomputable def rzHypergeomIntegral (a₁ a₂ a₃ b₁ b₂ : ℤ) : ℝ :=
  ∫ q in unitSquare, rzHypergeomIntegrand a₁ a₂ a₃ b₁ b₂ q

lemma rzHypergeomIntegrand_def (a₁ a₂ a₃ b₁ b₂ : ℤ) (q : ℝ × ℝ) :
    rzHypergeomIntegrand a₁ a₂ a₃ b₁ b₂ q =
      q.1 ^ ((a₁ : ℝ) - 1 / 2) * q.2 ^ a₂ * (1 - q.1) ^ b₁ *
        (1 - q.2) ^ ((b₂ : ℝ) - 1 / 2) / (1 - q.1 * q.2) ^ (a₃ + 1) := rfl

lemma rzHypergeomIntegral_def (a₁ a₂ a₃ b₁ b₂ : ℤ) :
    rzHypergeomIntegral a₁ a₂ a₃ b₁ b₂ =
      ∫ q in unitSquare, rzHypergeomIntegrand a₁ a₂ a₃ b₁ b₂ q := rfl

private lemma rzHypergeomIntegrand_eq_rpow (a₁ a₂ a₃ b₁ b₂ : ℤ) (q : ℝ × ℝ) :
    rzHypergeomIntegrand a₁ a₂ a₃ b₁ b₂ q =
      q.1 ^ ((a₁ : ℝ) - 1 / 2) * q.2 ^ (a₂ : ℝ) * (1 - q.1) ^ (b₁ : ℝ) *
        (1 - q.2) ^ ((b₂ : ℝ) - 1 / 2) / (1 - q.1 * q.2) ^ ((a₃ : ℝ) + 1) := by
  rw [rzHypergeomIntegrand_def, Real.rpow_intCast q.2 a₂, Real.rpow_intCast (1 - q.1) b₁]
  have hcast : ((a₃ : ℝ) + 1) = ((a₃ + 1 : ℤ) : ℝ) := by push_cast; ring
  rw [hcast, Real.rpow_intCast (1 - q.1 * q.2) (a₃ + 1)]

private lemma not_integrableOn_rz_neg_a₁ {a₁ a₂ a₃ b₁ b₂ : ℤ} (ha₁ : a₁ < 0) :
    ¬ IntegrableOn (rzHypergeomIntegrand a₁ a₂ a₃ b₁ b₂) unitSquare := by
  intro hint
  have hsub : Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (1 / 4 : ℝ) (1 / 2) ⊆ unitSquareInterior := by
    intro q hq; exact ⟨⟨hq.1.1, by linarith [hq.1.2]⟩, ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
  let c : ℝ := min ((1 / 4 : ℝ) ^ a₂) ((1 / 2 : ℝ) ^ a₂) *
    min ((1 / 2 : ℝ) ^ b₁) ((1 : ℝ) ^ b₁) *
    min ((1 / 2 : ℝ) ^ ((b₂ : ℝ) - 1 / 2)) ((3 / 4 : ℝ) ^ ((b₂ : ℝ) - 1 / 2)) *
    min ((3 / 4 : ℝ) ^ (-(a₃ + 1))) ((1 : ℝ) ^ (-(a₃ + 1)))
  have hc_pos : 0 < c := by positivity
  have hpow : IntegrableOn (fun q : ℝ × ℝ ↦ c * q.1 ^ ((a₁ : ℝ) - 1 / 2))
      (Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (1 / 4 : ℝ) (1 / 2)) := by
    refine integrableOn_mono_nonneg
      (hint.mono_set (hsub.trans unitSquareInterior_subset_unitSquare))
      (measurable_const.mul (measurable_fst.pow_const _)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
    refine ⟨mul_nonneg hc_pos.le (Real.rpow_nonneg hq.1.1.le _), ?_⟩
    have hy_lb := min_zpow_le_zpow (by norm_num) hq.2.1.le hq.2.2.le a₂
    have h1x_lb := min_zpow_le_zpow (by norm_num)
      (by linarith [hq.1.2] : (1 / 2 : ℝ) ≤ 1 - q.1) (by linarith [hq.1.1] : 1 - q.1 ≤ 1) b₁
    have h1y_lb := min_rpow_le_rpow (by norm_num)
      (by linarith [hq.2.2] : (1 / 2 : ℝ) ≤ 1 - q.2) (by linarith [hq.2.1] : 1 - q.2 ≤ 3 / 4)
      ((b₂ : ℝ) - 1 / 2)
    have h1xy_lb := min_zpow_le_zpow (by norm_num)
      (by nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2] : (3 / 4 : ℝ) ≤ 1 - q.1 * q.2)
      (by nlinarith [hq.1.1, hq.2.1] : 1 - q.1 * q.2 ≤ 1) (-(a₃ + 1))
    rw [rzHypergeomIntegrand_def, div_eq_mul_inv (b := (1 - q.1 * q.2) ^ (a₃ + 1)), ← zpow_neg]
    have h0 : 0 ≤ q.1 ^ ((a₁ : ℝ) - 1 / 2) := Real.rpow_nonneg hq.1.1.le _
    have h2 : 0 ≤ min ((1 / 4 : ℝ) ^ a₂) ((1 / 2 : ℝ) ^ a₂) := by positivity
    have h3 : 0 ≤ min ((1 / 2 : ℝ) ^ b₁) ((1 : ℝ) ^ b₁) := by positivity
    have h4 : 0 ≤ (1 - q.2) ^ ((b₂ : ℝ) - 1 / 2) := Real.rpow_nonneg (by linarith [hq.2.2]) _
    have h5 : 0 ≤ min ((1 / 2 : ℝ) ^ ((b₂ : ℝ) - 1 / 2)) ((3 / 4 : ℝ) ^ ((b₂ : ℝ) - 1 / 2)) := by
      positivity
    have h6 : 0 ≤ min ((3 / 4 : ℝ) ^ (-(a₃ + 1))) ((1 : ℝ) ^ (-(a₃ + 1))) := by positivity
    have h7 : 0 ≤ (1 - q.1) ^ b₁ := zpow_nonneg (by linarith [hq.1.2]) _
    have hp1 : 0 ≤ q.1 ^ ((a₁ : ℝ) - 1 / 2) * q.2 ^ a₂ :=
      mul_nonneg h0 (zpow_nonneg (by linarith [hq.2.1]) _)
    have hp2 : 0 ≤ q.1 ^ ((a₁ : ℝ) - 1 / 2) * q.2 ^ a₂ * (1 - q.1) ^ b₁ := mul_nonneg hp1 h7
    have hp3 : 0 ≤ q.1 ^ ((a₁ : ℝ) - 1 / 2) * q.2 ^ a₂ * (1 - q.1) ^ b₁ *
        (1 - q.2) ^ ((b₂ : ℝ) - 1 / 2) := mul_nonneg hp2 h4
    calc c * q.1 ^ ((a₁ : ℝ) - 1 / 2)
        = q.1 ^ ((a₁ : ℝ) - 1 / 2) * min ((1 / 4 : ℝ) ^ a₂) ((1 / 2 : ℝ) ^ a₂) *
            min ((1 / 2 : ℝ) ^ b₁) ((1 : ℝ) ^ b₁) *
            min ((1 / 2 : ℝ) ^ ((b₂ : ℝ) - 1 / 2)) ((3 / 4 : ℝ) ^ ((b₂ : ℝ) - 1 / 2)) *
            min ((3 / 4 : ℝ) ^ (-(a₃ + 1))) ((1 : ℝ) ^ (-(a₃ + 1))) := by simp only [c]; ring
      _ ≤ q.1 ^ ((a₁ : ℝ) - 1 / 2) * q.2 ^ a₂ * (1 - q.1) ^ b₁ *
            (1 - q.2) ^ ((b₂ : ℝ) - 1 / 2) * (1 - q.1 * q.2) ^ (-(a₃ + 1)) := by gcongr
  have ha1_le : (a₁ : ℝ) - 1 / 2 ≤ -1 := by
    have : (a₁ : ℝ) ≤ -1 := by exact_mod_cast (by omega : a₁ ≤ -1)
    linarith
  exact not_integrableOn_Ioo_rpow_of_le (by norm_num) ha1_le
    (integrableOn_fst_of_prod hc_pos.ne'
      (by simp [Real.volume_Ioo]; norm_num : volume (Set.Ioo (1 / 4 : ℝ) (1 / 2)) ≠ 0)
      (fun x : ℝ ↦ x ^ ((a₁ : ℝ) - 1 / 2)) hpow)

private lemma not_integrableOn_rz_neg_a₂ {a₁ a₂ a₃ b₁ b₂ : ℤ} (ha₂ : a₂ < 0) :
    ¬ IntegrableOn (rzHypergeomIntegrand a₁ a₂ a₃ b₁ b₂) unitSquare := by
  intro hint
  have hsub : Set.Ioo (1 / 4 : ℝ) (1 / 2) ×ˢ Set.Ioo (0 : ℝ) (1 / 2) ⊆ unitSquareInterior := by
    intro q hq; exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, ⟨hq.2.1, by linarith [hq.2.2]⟩⟩
  let c : ℝ := min ((1 / 4 : ℝ) ^ ((a₁ : ℝ) - 1 / 2)) ((1 / 2 : ℝ) ^ ((a₁ : ℝ) - 1 / 2)) *
    min ((1 / 2 : ℝ) ^ b₁) ((3 / 4 : ℝ) ^ b₁) *
    min ((1 / 2 : ℝ) ^ ((b₂ : ℝ) - 1 / 2)) ((1 : ℝ) ^ ((b₂ : ℝ) - 1 / 2)) *
    min ((3 / 4 : ℝ) ^ (-(a₃ + 1))) ((1 : ℝ) ^ (-(a₃ + 1)))
  have hc_pos : 0 < c := by positivity
  have hpow : IntegrableOn (fun q : ℝ × ℝ ↦ c * q.2 ^ a₂)
      (Set.Ioo (1 / 4 : ℝ) (1 / 2) ×ˢ Set.Ioo (0 : ℝ) (1 / 2)) := by
    refine integrableOn_mono_nonneg
      (hint.mono_set (hsub.trans unitSquareInterior_subset_unitSquare))
      (measurable_const.mul (measurable_snd.pow_const a₂)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
    refine ⟨mul_nonneg hc_pos.le (zpow_nonneg hq.2.1.le _), ?_⟩
    have hx_lb := min_rpow_le_rpow (by norm_num) hq.1.1.le hq.1.2.le ((a₁ : ℝ) - 1 / 2)
    have h1x_lb := min_zpow_le_zpow (by norm_num)
      (by linarith [hq.1.2] : (1 / 2 : ℝ) ≤ 1 - q.1) (by linarith [hq.1.1] : 1 - q.1 ≤ 3 / 4) b₁
    have h1y_lb := min_rpow_le_rpow (by norm_num)
      (by linarith [hq.2.2] : (1 / 2 : ℝ) ≤ 1 - q.2) (by linarith [hq.2.1] : 1 - q.2 ≤ 1)
      ((b₂ : ℝ) - 1 / 2)
    have h1xy_lb := min_zpow_le_zpow (by norm_num)
      (by nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2] : (3 / 4 : ℝ) ≤ 1 - q.1 * q.2)
      (by nlinarith [hq.1.1, hq.2.1] : 1 - q.1 * q.2 ≤ 1) (-(a₃ + 1))
    rw [rzHypergeomIntegrand_def, div_eq_mul_inv (b := (1 - q.1 * q.2) ^ (a₃ + 1)), ← zpow_neg]
    have h0 : 0 ≤ q.2 ^ a₂ := zpow_nonneg hq.2.1.le _
    have h1 : 0 ≤ q.1 ^ ((a₁ : ℝ) - 1 / 2) := Real.rpow_nonneg (by linarith [hq.1.1]) _
    have h2 : 0 ≤ min ((1 / 4 : ℝ) ^ ((a₁ : ℝ) - 1 / 2)) ((1 / 2 : ℝ) ^ ((a₁ : ℝ) - 1 / 2)) := by
      positivity
    have h3 : 0 ≤ min ((1 / 2 : ℝ) ^ b₁) ((3 / 4 : ℝ) ^ b₁) := by positivity
    have h4 : 0 ≤ (1 - q.1) ^ b₁ := zpow_nonneg (by linarith [hq.1.2]) _
    have h5 : 0 ≤ min ((1 / 2 : ℝ) ^ ((b₂ : ℝ) - 1 / 2)) ((1 : ℝ) ^ ((b₂ : ℝ) - 1 / 2)) := by
      positivity
    have h6 : 0 ≤ (1 - q.2) ^ ((b₂ : ℝ) - 1 / 2) := Real.rpow_nonneg (by linarith [hq.2.2]) _
    have h7 : 0 ≤ min ((3 / 4 : ℝ) ^ (-(a₃ + 1))) ((1 : ℝ) ^ (-(a₃ + 1))) := by positivity
    have hp1 : 0 ≤ q.1 ^ ((a₁ : ℝ) - 1 / 2) * q.2 ^ a₂ := mul_nonneg h1 h0
    have hp2 : 0 ≤ q.1 ^ ((a₁ : ℝ) - 1 / 2) * q.2 ^ a₂ * (1 - q.1) ^ b₁ := mul_nonneg hp1 h4
    have hp3 : 0 ≤ q.1 ^ ((a₁ : ℝ) - 1 / 2) * q.2 ^ a₂ * (1 - q.1) ^ b₁ *
        (1 - q.2) ^ ((b₂ : ℝ) - 1 / 2) := mul_nonneg hp2 h6
    calc c * q.2 ^ a₂
        = min ((1 / 4 : ℝ) ^ ((a₁ : ℝ) - 1 / 2)) ((1 / 2 : ℝ) ^ ((a₁ : ℝ) - 1 / 2)) *
            q.2 ^ a₂ * min ((1 / 2 : ℝ) ^ b₁) ((3 / 4 : ℝ) ^ b₁) *
            min ((1 / 2 : ℝ) ^ ((b₂ : ℝ) - 1 / 2)) ((1 : ℝ) ^ ((b₂ : ℝ) - 1 / 2)) *
            min ((3 / 4 : ℝ) ^ (-(a₃ + 1))) ((1 : ℝ) ^ (-(a₃ + 1))) := by simp only [c]; ring
      _ ≤ q.1 ^ ((a₁ : ℝ) - 1 / 2) * q.2 ^ a₂ * (1 - q.1) ^ b₁ *
            (1 - q.2) ^ ((b₂ : ℝ) - 1 / 2) * (1 - q.1 * q.2) ^ (-(a₃ + 1)) := by gcongr
  have hsnd := integrableOn_snd_of_prod hc_pos.ne'
    (by simp [Real.volume_Ioo]; norm_num : volume (Set.Ioo (1 / 4 : ℝ) (1 / 2)) ≠ 0)
    (fun y : ℝ ↦ y ^ a₂) hpow
  exact not_integrableOn_Ioo_rpow_of_le (by norm_num) (by exact_mod_cast (by omega : a₂ ≤ -1))
    (hsnd.congr_fun (fun y _ ↦ (Real.rpow_intCast y a₂).symm) measurableSet_Ioo)

private lemma not_integrableOn_rz_neg_b₁ {a₁ a₂ a₃ b₁ b₂ : ℤ} (hb₁ : b₁ < 0) :
    ¬ IntegrableOn (rzHypergeomIntegrand a₁ a₂ a₃ b₁ b₂) unitSquare := by
  intro hint
  have hsub : Set.Ioo (1 / 2 : ℝ) 1 ×ˢ Set.Ioo (1 / 4 : ℝ) (1 / 2) ⊆ unitSquareInterior := by
    intro q hq; exact ⟨⟨by linarith [hq.1.1], hq.1.2⟩, ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
  let c : ℝ := min ((1 / 2 : ℝ) ^ ((a₁ : ℝ) - 1 / 2)) ((1 : ℝ) ^ ((a₁ : ℝ) - 1 / 2)) *
    min ((1 / 4 : ℝ) ^ a₂) ((1 / 2 : ℝ) ^ a₂) *
    min ((1 / 2 : ℝ) ^ ((b₂ : ℝ) - 1 / 2)) ((3 / 4 : ℝ) ^ ((b₂ : ℝ) - 1 / 2)) *
    min ((1 / 2 : ℝ) ^ (-(a₃ + 1))) ((1 : ℝ) ^ (-(a₃ + 1)))
  have hc_pos : 0 < c := by positivity
  have hpow : IntegrableOn (fun q : ℝ × ℝ ↦ c * (1 - q.1) ^ b₁)
      (Set.Ioo (1 / 2 : ℝ) 1 ×ˢ Set.Ioo (1 / 4 : ℝ) (1 / 2)) := by
    refine integrableOn_mono_nonneg
      (hint.mono_set (hsub.trans unitSquareInterior_subset_unitSquare))
      (measurable_const.mul
        ((measurable_const.sub measurable_fst).pow_const b₁)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
    refine ⟨mul_nonneg hc_pos.le (zpow_nonneg (by linarith [hq.1.2]) _), ?_⟩
    have hx_lb := min_rpow_le_rpow (by norm_num) hq.1.1.le hq.1.2.le ((a₁ : ℝ) - 1 / 2)
    have hy_lb := min_zpow_le_zpow (by norm_num) hq.2.1.le hq.2.2.le a₂
    have h1y_lb := min_rpow_le_rpow (by norm_num)
      (by linarith [hq.2.2] : (1 / 2 : ℝ) ≤ 1 - q.2) (by linarith [hq.2.1] : 1 - q.2 ≤ 3 / 4)
      ((b₂ : ℝ) - 1 / 2)
    have h1xy_lb := min_zpow_le_zpow (by norm_num)
      (by nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2] : (1 / 2 : ℝ) ≤ 1 - q.1 * q.2)
      (by nlinarith [hq.1.1, hq.2.1] : 1 - q.1 * q.2 ≤ 1) (-(a₃ + 1))
    rw [rzHypergeomIntegrand_def, div_eq_mul_inv (b := (1 - q.1 * q.2) ^ (a₃ + 1)), ← zpow_neg]
    have h0 : 0 ≤ (1 - q.1) ^ b₁ := zpow_nonneg (by linarith [hq.1.2]) _
    have h1 : 0 ≤ q.1 ^ ((a₁ : ℝ) - 1 / 2) := Real.rpow_nonneg (by linarith [hq.1.1]) _
    have h2 : 0 ≤ min ((1 / 2 : ℝ) ^ ((a₁ : ℝ) - 1 / 2)) ((1 : ℝ) ^ ((a₁ : ℝ) - 1 / 2)) := by
      positivity
    have h3 : 0 ≤ min ((1 / 4 : ℝ) ^ a₂) ((1 / 2 : ℝ) ^ a₂) := by positivity
    have h4 : 0 ≤ q.2 ^ a₂ := zpow_nonneg (by linarith [hq.2.1]) _
    have h5 : 0 ≤ min ((1 / 2 : ℝ) ^ ((b₂ : ℝ) - 1 / 2)) ((3 / 4 : ℝ) ^ ((b₂ : ℝ) - 1 / 2)) := by
      positivity
    have h6 : 0 ≤ (1 - q.2) ^ ((b₂ : ℝ) - 1 / 2) := Real.rpow_nonneg (by linarith [hq.2.2]) _
    have h7 : 0 ≤ min ((1 / 2 : ℝ) ^ (-(a₃ + 1))) ((1 : ℝ) ^ (-(a₃ + 1))) := by positivity
    have hp1 : 0 ≤ q.1 ^ ((a₁ : ℝ) - 1 / 2) * q.2 ^ a₂ := mul_nonneg h1 h4
    have hp2 : 0 ≤ q.1 ^ ((a₁ : ℝ) - 1 / 2) * q.2 ^ a₂ * (1 - q.1) ^ b₁ := mul_nonneg hp1 h0
    have hp3 : 0 ≤ q.1 ^ ((a₁ : ℝ) - 1 / 2) * q.2 ^ a₂ * (1 - q.1) ^ b₁ *
        (1 - q.2) ^ ((b₂ : ℝ) - 1 / 2) := mul_nonneg hp2 h6
    calc c * (1 - q.1) ^ b₁
        = min ((1 / 2 : ℝ) ^ ((a₁ : ℝ) - 1 / 2)) ((1 : ℝ) ^ ((a₁ : ℝ) - 1 / 2)) *
            min ((1 / 4 : ℝ) ^ a₂) ((1 / 2 : ℝ) ^ a₂) *
            (1 - q.1) ^ b₁ *
            min ((1 / 2 : ℝ) ^ ((b₂ : ℝ) - 1 / 2)) ((3 / 4 : ℝ) ^ ((b₂ : ℝ) - 1 / 2)) *
            min ((1 / 2 : ℝ) ^ (-(a₃ + 1))) ((1 : ℝ) ^ (-(a₃ + 1))) := by simp only [c]; ring
      _ ≤ q.1 ^ ((a₁ : ℝ) - 1 / 2) * q.2 ^ a₂ * (1 - q.1) ^ b₁ *
            (1 - q.2) ^ ((b₂ : ℝ) - 1 / 2) * (1 - q.1 * q.2) ^ (-(a₃ + 1)) := by gcongr
  have hfst := integrableOn_fst_of_prod hc_pos.ne'
    (by simp [Real.volume_Ioo]; norm_num : volume (Set.Ioo (1 / 4 : ℝ) (1 / 2)) ≠ 0)
    (fun x : ℝ ↦ (1 - x) ^ b₁) hpow
  exact not_integrableOn_one_sub_rpow_of_le (by norm_num : (1 / 2 : ℝ) < 1)
    (by exact_mod_cast (by omega : b₁ ≤ -1))
    (hfst.congr_fun (fun x _ ↦ (Real.rpow_intCast (1 - x) b₁).symm) measurableSet_Ioo)

private lemma not_integrableOn_rz_neg_b₂ {a₁ a₂ a₃ b₁ b₂ : ℤ} (hb₂ : b₂ < 0) :
    ¬ IntegrableOn (rzHypergeomIntegrand a₁ a₂ a₃ b₁ b₂) unitSquare := by
  intro hint
  have hsub : Set.Ioo (1 / 4 : ℝ) (1 / 2) ×ˢ Set.Ioo (1 / 2 : ℝ) 1 ⊆ unitSquareInterior := by
    intro q hq; exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, ⟨by linarith [hq.2.1], hq.2.2⟩⟩
  let c : ℝ := min ((1 / 4 : ℝ) ^ ((a₁ : ℝ) - 1 / 2)) ((1 / 2 : ℝ) ^ ((a₁ : ℝ) - 1 / 2)) *
    min ((1 / 2 : ℝ) ^ a₂) ((1 : ℝ) ^ a₂) *
    min ((1 / 2 : ℝ) ^ b₁) ((3 / 4 : ℝ) ^ b₁) *
    min ((1 / 2 : ℝ) ^ (-(a₃ + 1))) ((1 : ℝ) ^ (-(a₃ + 1)))
  have hc_pos : 0 < c := by positivity
  have hpow : IntegrableOn (fun q : ℝ × ℝ ↦ c * (1 - q.2) ^ ((b₂ : ℝ) - 1 / 2))
      (Set.Ioo (1 / 4 : ℝ) (1 / 2) ×ˢ Set.Ioo (1 / 2 : ℝ) 1) := by
    refine integrableOn_mono_nonneg
      (hint.mono_set (hsub.trans unitSquareInterior_subset_unitSquare))
      (measurable_const.mul
        ((measurable_const.sub measurable_snd).pow_const _)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
    refine ⟨mul_nonneg hc_pos.le (Real.rpow_nonneg (by linarith [hq.2.2]) _), ?_⟩
    have hx_lb := min_rpow_le_rpow (by norm_num) hq.1.1.le hq.1.2.le ((a₁ : ℝ) - 1 / 2)
    have hy_lb := min_zpow_le_zpow (by norm_num) hq.2.1.le hq.2.2.le a₂
    have h1x_lb := min_zpow_le_zpow (by norm_num)
      (by linarith [hq.1.2] : (1 / 2 : ℝ) ≤ 1 - q.1) (by linarith [hq.1.1] : 1 - q.1 ≤ 3 / 4) b₁
    have h1xy_lb := min_zpow_le_zpow (by norm_num)
      (by nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2] : (1 / 2 : ℝ) ≤ 1 - q.1 * q.2)
      (by nlinarith [hq.1.1, hq.2.1] : 1 - q.1 * q.2 ≤ 1) (-(a₃ + 1))
    rw [rzHypergeomIntegrand_def, div_eq_mul_inv (b := (1 - q.1 * q.2) ^ (a₃ + 1)), ← zpow_neg]
    have h0 : 0 ≤ (1 - q.2) ^ ((b₂ : ℝ) - 1 / 2) := Real.rpow_nonneg (by linarith [hq.2.2]) _
    have h1 : 0 ≤ q.1 ^ ((a₁ : ℝ) - 1 / 2) := Real.rpow_nonneg (by linarith [hq.1.1]) _
    have h2 : 0 ≤ min ((1 / 4 : ℝ) ^ ((a₁ : ℝ) - 1 / 2)) ((1 / 2 : ℝ) ^ ((a₁ : ℝ) - 1 / 2)) := by
      positivity
    have h3 : 0 ≤ min ((1 / 2 : ℝ) ^ a₂) ((1 : ℝ) ^ a₂) := by positivity
    have h4 : 0 ≤ q.2 ^ a₂ := zpow_nonneg (by linarith [hq.2.1]) _
    have h5 : 0 ≤ min ((1 / 2 : ℝ) ^ b₁) ((3 / 4 : ℝ) ^ b₁) := by positivity
    have h6 : 0 ≤ (1 - q.1) ^ b₁ := zpow_nonneg (by linarith [hq.1.2]) _
    have h7 : 0 ≤ min ((1 / 2 : ℝ) ^ (-(a₃ + 1))) ((1 : ℝ) ^ (-(a₃ + 1))) := by positivity
    have hp1 : 0 ≤ q.1 ^ ((a₁ : ℝ) - 1 / 2) * q.2 ^ a₂ := mul_nonneg h1 h4
    have hp2 : 0 ≤ q.1 ^ ((a₁ : ℝ) - 1 / 2) * q.2 ^ a₂ * (1 - q.1) ^ b₁ := mul_nonneg hp1 h6
    have hp3 : 0 ≤ q.1 ^ ((a₁ : ℝ) - 1 / 2) * q.2 ^ a₂ * (1 - q.1) ^ b₁ *
        (1 - q.2) ^ ((b₂ : ℝ) - 1 / 2) := mul_nonneg hp2 h0
    calc c * (1 - q.2) ^ ((b₂ : ℝ) - 1 / 2)
        = min ((1 / 4 : ℝ) ^ ((a₁ : ℝ) - 1 / 2)) ((1 / 2 : ℝ) ^ ((a₁ : ℝ) - 1 / 2)) *
            min ((1 / 2 : ℝ) ^ a₂) ((1 : ℝ) ^ a₂) *
            min ((1 / 2 : ℝ) ^ b₁) ((3 / 4 : ℝ) ^ b₁) *
            (1 - q.2) ^ ((b₂ : ℝ) - 1 / 2) *
            min ((1 / 2 : ℝ) ^ (-(a₃ + 1))) ((1 : ℝ) ^ (-(a₃ + 1))) := by simp only [c]; ring
      _ ≤ q.1 ^ ((a₁ : ℝ) - 1 / 2) * q.2 ^ a₂ * (1 - q.1) ^ b₁ *
            (1 - q.2) ^ ((b₂ : ℝ) - 1 / 2) * (1 - q.1 * q.2) ^ (-(a₃ + 1)) := by gcongr
  have hb2_le : (b₂ : ℝ) - 1 / 2 ≤ -1 := by
    have : (b₂ : ℝ) ≤ -1 := by exact_mod_cast (by omega : b₂ ≤ -1)
    linarith
  exact not_integrableOn_one_sub_rpow_of_le (by norm_num : (1 / 2 : ℝ) < 1) hb2_le
    (integrableOn_snd_of_prod hc_pos.ne'
      (by simp [Real.volume_Ioo]; norm_num : volume (Set.Ioo (1 / 4 : ℝ) (1 / 2)) ≠ 0)
      (fun y : ℝ ↦ (1 - y) ^ ((b₂ : ℝ) - 1 / 2)) hpow)

private lemma not_integrableOn_rz_large_a₃ {a₁ a₂ a₃ b₁ b₂ : ℤ}
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (ha₃ : b₁ + b₂ < a₃) :
    ¬ IntegrableOn (rzHypergeomIntegrand a₁ a₂ a₃ b₁ b₂) unitSquare := by
  intro hint
  have hint_ind : Integrable
      (unitSquareInterior.indicator (rzHypergeomIntegrand a₁ a₂ a₃ b₁ b₂)) volume :=
    (integrable_indicator_iff measurableSet_unitSquareInterior).2
      (hint.mono_set unitSquareInterior_subset_unitSquare)
  have hint_ind' : Integrable
      (unitSquareInterior.indicator (rzHypergeomIntegrand a₁ a₂ a₃ b₁ b₂))
      (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  have hprod_iff := (integrable_prod_iff hint_ind'.aestronglyMeasurable).1 hint_ind'
  have hae := hprod_iff.1
  have hint_x := hprod_iff.2
  let C : ℝ := min ((3 / 4 : ℝ) ^ ((a₁ : ℝ) - 1 / 2)) ((1 : ℝ) ^ ((a₁ : ℝ) - 1 / 2)) *
    min ((1 / 2 : ℝ) ^ a₂) ((1 : ℝ) ^ a₂) *
    min ((1 / 2 : ℝ) ^ ((b₂ : ℝ) - 1 / 2)) 1 * (2 : ℝ) ^ (-(a₃ + 1))
  have hC_pos : 0 < C := by positivity
  have hint_inv : IntegrableOn (fun x : ℝ ↦ (C / 2) * (1 - x)⁻¹) (Set.Ioo (3 / 4 : ℝ) 1) := by
    refine hint_x.integrableOn.mono'
      (measurable_const.mul ((measurable_const.sub measurable_id).inv)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae] with x hx hslice
    let d : ℝ := 1 - x
    have hd_pos : 0 < d := by dsimp [d]; linarith [hx.2]
    have hd_lt : d < 1 / 4 := by dsimp [d]; linarith [hx.1]
    let S : Set ℝ := Set.Ioo (1 - d) (1 - d / 2)
    have hS_sub : S ⊆ {y : ℝ | (x, y) ∈ unitSquareInterior} := fun y hy ↦ by
      rw [Set.mem_ofPred_eq]
      exact ⟨⟨by linarith [hx.1], hx.2⟩,
        ⟨by dsimp [d] at *; linarith [hy.1], by dsimp [d] at *; linarith [hy.2]⟩⟩
    have hbound : ∀ y ∈ S, C * d ^ (-2 : ℝ) ≤
        ‖unitSquareInterior.indicator (rzHypergeomIntegrand a₁ a₂ a₃ b₁ b₂) (x, y)‖ := by
      intro y hy
      have hq_int : (x, y) ∈ unitSquareInterior := hS_sub hy
      rw [Set.indicator_of_mem hq_int, rzHypergeomIntegrand_def,
        Real.norm_of_nonneg (rzHypergeomIntegrand_nonneg hq_int),
        div_eq_mul_inv (b := (1 - x * y) ^ (a₃ + 1)), ← zpow_neg]
      have hy_ge : (1 / 2 : ℝ) ≤ y := by dsimp [d] at *; linarith [hy.1]
      have hx_lb := min_rpow_le_rpow (by norm_num) hx.1.le hx.2.le ((a₁ : ℝ) - 1 / 2)
      have hy_lb := min_zpow_le_zpow (by norm_num) hy_ge hq_int.2.2.le a₂
      have h1y_ge : d / 2 ≤ 1 - y := by dsimp [d]; linarith [hy.2]
      have h1y_le : 1 - y ≤ d := by dsimp [d]; linarith [hy.1]
      have h1y_pos : 0 < 1 - y := sub_pos.2 hq_int.2.2
      have h1y_rpow : min ((1 / 2 : ℝ) ^ ((b₂ : ℝ) - 1 / 2)) 1 * d ^ ((b₂ : ℝ) - 1 / 2) ≤
          (1 - y) ^ ((b₂ : ℝ) - 1 / 2) := by
        have hr := min_rpow_le_rpow (by positivity) h1y_ge h1y_le ((b₂ : ℝ) - 1 / 2)
        have heq : (d / 2) ^ ((b₂ : ℝ) - 1 / 2) =
            (1 / 2 : ℝ) ^ ((b₂ : ℝ) - 1 / 2) * d ^ ((b₂ : ℝ) - 1 / 2) := by
          rw [div_eq_mul_inv, mul_comm d 2⁻¹, Real.mul_rpow (by positivity) hd_pos.le, one_div]
        rw [min_mul_of_nonneg _ _ (Real.rpow_nonneg hd_pos.le _), one_mul, ← heq]
        exact hr
      have h1xy_pos : 0 < 1 - x * y := by nlinarith [hq_int.1.1, hq_int.1.2, hq_int.2.1, hq_int.2.2]
      have h1xy_le : 1 - x * y ≤ 2 * d := by
        have : 1 - x * y = d + x * (1 - y) := by dsimp [d]; ring
        nlinarith [hx.2, h1y_le]
      have h1xy_pow : (2 : ℝ) ^ (-(a₃ + 1)) * d ^ (-(a₃ + 1)) ≤
          (1 - x * y) ^ (-(a₃ + 1)) := by
        have ha₃_pos : 0 ≤ a₃ + 1 := by omega
        have hpow : (1 - x * y) ^ (a₃ + 1) ≤ (2 * d) ^ (a₃ + 1) := by
          lift a₃ + 1 to ℕ using ha₃_pos with nk
          simpa only [zpow_natCast] using pow_le_pow_left₀ h1xy_pos.le h1xy_le nk
        rw [← mul_zpow, zpow_neg, zpow_neg]
        exact inv_anti₀ (zpow_pos h1xy_pos _) hpow
      have h1x_eq : (1 - x) ^ b₁ = d ^ (b₁ : ℝ) := by dsimp [d]; rw [Real.rpow_intCast]
      have hd_exp : d ^ (-2 : ℝ) ≤ d ^ ((b₁ : ℝ) + ((b₂ : ℝ) - 1 / 2) - ((a₃ : ℝ) + 1)) := by
        refine Real.rpow_le_rpow_of_exponent_ge hd_pos (by linarith) ?_
        have hle : ((b₁ + b₂ : ℤ) : ℝ) + 1 ≤ (a₃ : ℝ) := by
          exact_mod_cast (by omega : b₁ + b₂ + 1 ≤ a₃)
        push_cast at hle ⊢; linarith
      have hprod_le : min ((3 / 4 : ℝ) ^ ((a₁ : ℝ) - 1 / 2)) ((1 : ℝ) ^ ((a₁ : ℝ) - 1 / 2)) *
          min ((1 / 2 : ℝ) ^ a₂) ((1 : ℝ) ^ a₂) * d ^ (b₁ : ℝ) *
          (min ((1 / 2 : ℝ) ^ ((b₂ : ℝ) - 1 / 2)) 1 * d ^ ((b₂ : ℝ) - 1 / 2)) *
          ((2 : ℝ) ^ (-(a₃ + 1)) * d ^ (-(a₃ + 1))) ≤
          x ^ ((a₁ : ℝ) - 1 / 2) * y ^ a₂ * (1 - x) ^ b₁ *
            (1 - y) ^ ((b₂ : ℝ) - 1 / 2) * (1 - x * y) ^ (-(a₃ + 1)) := by
        rw [h1x_eq]
        have ha1 : 0 ≤ min ((3 / 4 : ℝ) ^ ((a₁ : ℝ) - 1 / 2)) ((1 : ℝ) ^ ((a₁ : ℝ) - 1 / 2)) := by
          positivity
        have ha2 : 0 ≤ min ((1 / 2 : ℝ) ^ a₂) ((1 : ℝ) ^ a₂) := by positivity
        have ha3 : 0 ≤ d ^ (b₁ : ℝ) := Real.rpow_nonneg hd_pos.le _
        have ha4 : 0 ≤ min ((1 / 2 : ℝ) ^ ((b₂ : ℝ) - 1 / 2)) 1 * d ^ ((b₂ : ℝ) - 1 / 2) := by
          positivity
        have ha5 : 0 ≤ (2 : ℝ) ^ (-(a₃ + 1)) * d ^ (-(a₃ + 1)) := by positivity
        have hb1 : 0 ≤ x ^ ((a₁ : ℝ) - 1 / 2) := Real.rpow_nonneg (by linarith [hx.1]) _
        have hb2 : 0 ≤ y ^ a₂ := zpow_nonneg (by linarith [hy_ge]) _
        have hb3 : 0 ≤ (1 - y) ^ ((b₂ : ℝ) - 1 / 2) := Real.rpow_nonneg h1y_pos.le _
        exact mul_le_mul
          (mul_le_mul
            (mul_le_mul (mul_le_mul hx_lb hy_lb ha2 hb1) le_rfl ha3 (mul_nonneg hb1 hb2))
            h1y_rpow ha4 (mul_nonneg (mul_nonneg hb1 hb2) ha3))
          h1xy_pow ha5 (mul_nonneg (mul_nonneg (mul_nonneg hb1 hb2) ha3) hb3)
      have hcombine : min ((3 / 4 : ℝ) ^ ((a₁ : ℝ) - 1 / 2)) ((1 : ℝ) ^ ((a₁ : ℝ) - 1 / 2)) *
          min ((1 / 2 : ℝ) ^ a₂) ((1 : ℝ) ^ a₂) * d ^ (b₁ : ℝ) *
          (min ((1 / 2 : ℝ) ^ ((b₂ : ℝ) - 1 / 2)) 1 * d ^ ((b₂ : ℝ) - 1 / 2)) *
          ((2 : ℝ) ^ (-(a₃ + 1)) * d ^ (-(a₃ + 1))) =
          C * d ^ ((b₁ : ℝ) + ((b₂ : ℝ) - 1 / 2) - ((a₃ : ℝ) + 1)) := by
        dsimp [C]
        rw [show (b₁ : ℝ) + ((b₂ : ℝ) - 1 / 2) - ((a₃ : ℝ) + 1) =
          (b₁ : ℝ) + ((b₂ : ℝ) - 1 / 2) + ((-(a₃ + 1) : ℤ) : ℝ) by push_cast; ring,
          Real.rpow_add hd_pos, Real.rpow_add hd_pos, Real.rpow_intCast d (-(a₃ + 1))]
        ring
      calc C * d ^ (-2 : ℝ)
          ≤ C * d ^ ((b₁ : ℝ) + ((b₂ : ℝ) - 1 / 2) - ((a₃ : ℝ) + 1)) := by gcongr
        _ = _ := hcombine.symm
        _ ≤ _ := hprod_le
    have hge := setIntegral_ge_of_const_le_real measurableSet_Ioo (by simp [Real.volume_Ioo])
      hbound hslice.norm.integrableOn
    have hle := setIntegral_le_integral (s := S) hslice.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
    have hvol_real : volume.real S = d / 2 := by
      rw [Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
    have hcalc : C * d ^ (-2 : ℝ) * (d / 2) = (C / 2) * d⁻¹ := by
      have h1 : d ^ (-2 : ℝ) * d = d ^ (-1 : ℝ) := by
        calc d ^ (-2 : ℝ) * d = d ^ (-2 : ℝ) * d ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = d ^ ((-2 : ℝ) + 1) := (Real.rpow_add hd_pos (-2) 1).symm
          _ = d ^ (-1 : ℝ) := by norm_num
      rw [Real.rpow_neg_one] at h1
      calc C * d ^ (-2 : ℝ) * (d / 2) = (C / 2) * (d ^ (-2 : ℝ) * d) := by ring
        _ = (C / 2) * d⁻¹ := by rw [h1]
    rw [hvol_real, hcalc] at hge
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (inv_nonneg.2 hd_pos.le))]
    exact hge.trans hle
  have hinv_only : IntegrableOn (fun x : ℝ ↦ (1 - x)⁻¹) (Set.Ioo (3 / 4 : ℝ) 1) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.2 (by positivity : (C / 2 : ℝ) ≠ 0))
      (fun x : ℝ ↦ (1 - x)⁻¹)).1 hint_inv
  have hrpow : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (-1 : ℝ)) (Set.Ioo (3 / 4 : ℝ) 1) :=
    hinv_only.congr_fun (fun x _ ↦ (Real.rpow_neg_one (1 - x)).symm) measurableSet_Ioo
  exact not_integrableOn_one_sub_rpow_of_le (by norm_num : (3 / 4 : ℝ) < 1) le_rfl hrpow

/-- Sharp convergence criterion for the 5-parameter Rivoal–Zudilin hypergeometric family:
integrable on `[0, 1]^2` iff `0 ≤ a₁`, `0 ≤ a₂`, `0 ≤ b₁`, `0 ≤ b₂`, and
`a₃ ≤ b₁ + b₂`. -/
theorem integrableOn_rzHypergeomIntegrand_iff (a₁ a₂ a₃ b₁ b₂ : ℤ) :
    IntegrableOn (rzHypergeomIntegrand a₁ a₂ a₃ b₁ b₂) unitSquare ↔
      0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ a₃ ≤ b₁ + b₂ := by
  constructor
  · intro hint
    by_contra hneg
    by_cases ha₁ : 0 ≤ a₁
    · by_cases ha₂ : 0 ≤ a₂
      · by_cases hb₁ : 0 ≤ b₁
        · by_cases hb₂ : 0 ≤ b₂
          · exact not_integrableOn_rz_large_a₃ hb₁ hb₂ (by omega) hint
          · exact not_integrableOn_rz_neg_b₂ (by omega) hint
        · exact not_integrableOn_rz_neg_b₁ (by omega) hint
      · exact not_integrableOn_rz_neg_a₂ (by omega) hint
    · exact not_integrableOn_rz_neg_a₁ (by omega) hint
  · rintro ⟨ha₁, ha₂, hb₁, hb₂, ha₃⟩
    have ha₁' : -1 < (a₁ : ℝ) - 1 / 2 := by
      have : (0 : ℝ) ≤ a₁ := by exact_mod_cast ha₁
      linarith
    have ha₂' : -1 < (a₂ : ℝ) := by
      have : (0 : ℝ) ≤ a₂ := by exact_mod_cast ha₂
      linarith
    have hb₁' : -1 < (b₁ : ℝ) := by
      have : (0 : ℝ) ≤ b₁ := by exact_mod_cast hb₁
      linarith
    have hb₂' : -1 < (b₂ : ℝ) - 1 / 2 := by
      have : (0 : ℝ) ≤ b₂ := by exact_mod_cast hb₂
      linarith
    have hsum : -2 < (b₁ : ℝ) + ((b₂ : ℝ) - 1 / 2) - ((a₃ : ℝ) + 1) := by
      have : (a₃ : ℝ) ≤ b₁ + b₂ := by exact_mod_cast ha₃
      linarith
    have hrpow := integrableOn_rpow_unitSquare ha₁' ha₂' hb₁' hb₂' hsum
    have hcongr :
        (fun q : ℝ × ℝ ↦ q.1 ^ ((a₁ : ℝ) - 1 / 2) * q.2 ^ (a₂ : ℝ) * (1 - q.1) ^ (b₁ : ℝ) *
          (1 - q.2) ^ ((b₂ : ℝ) - 1 / 2) / (1 - q.1 * q.2) ^ ((a₃ : ℝ) + 1)) =
        rzHypergeomIntegrand a₁ a₂ a₃ b₁ b₂ :=
      funext fun q ↦ (rzHypergeomIntegrand_eq_rpow a₁ a₂ a₃ b₁ b₂ q).symm
    rwa [← hcongr]

/-- The 3-parameter hypergeometric integrand
`x^(m - 1/2) * y^m * (1 - x)^n * (1 - y)^(n - 1/2) / (1 - x y)^(p + 1)`. -/
@[expose] noncomputable def origHypergeomIntegrand (m n p : ℤ) (q : ℝ × ℝ) : ℝ :=
  q.1 ^ ((m : ℝ) - 1 / 2) * q.2 ^ m * (1 - q.1) ^ n *
    (1 - q.2) ^ ((n : ℝ) - 1 / 2) / (1 - q.1 * q.2) ^ (p + 1)

/-- The 3-parameter hypergeometric integral over `[0, 1]^2`. -/
@[expose] noncomputable def origHypergeomIntegral (m n p : ℤ) : ℝ :=
  ∫ q in unitSquare, origHypergeomIntegrand m n p q

lemma origHypergeomIntegrand_def (m n p : ℤ) (q : ℝ × ℝ) :
    origHypergeomIntegrand m n p q =
      q.1 ^ ((m : ℝ) - 1 / 2) * q.2 ^ m * (1 - q.1) ^ n *
        (1 - q.2) ^ ((n : ℝ) - 1 / 2) / (1 - q.1 * q.2) ^ (p + 1) := rfl

lemma origHypergeomIntegral_def (m n p : ℤ) :
    origHypergeomIntegral m n p = ∫ q in unitSquare, origHypergeomIntegrand m n p q := rfl

lemma origHypergeomIntegrand_eq_rzHypergeomIntegrand (m n p : ℤ) (q : ℝ × ℝ) :
    origHypergeomIntegrand m n p q = rzHypergeomIntegrand m m p n n q := rfl

/-- Sharp convergence criterion for the 3-parameter hypergeometric subfamily:
integrable on `[0, 1]^2` iff `0 ≤ m`, `0 ≤ n`, and `p ≤ 2 * n`. -/
theorem integrableOn_origHypergeomIntegrand_iff (m n p : ℤ) :
    IntegrableOn (origHypergeomIntegrand m n p) unitSquare ↔ 0 ≤ m ∧ 0 ≤ n ∧ p ≤ 2 * n := by
  have heq : origHypergeomIntegrand m n p = rzHypergeomIntegrand m m p n n :=
    funext (origHypergeomIntegrand_eq_rzHypergeomIntegrand m n p)
  rw [heq, integrableOn_rzHypergeomIntegrand_iff]; omega

/-- The reparametrized hypergeometric integrand
`(1 - x y)^s * (x y)^m * ((1 - x)(1 - y) / (1 - x y))^n / (√(x (1 - y)) * (1 - x y))`. -/
@[expose] noncomputable def hypergeomIntegrand (s m n : ℤ) (q : ℝ × ℝ) : ℝ :=
  (1 - q.1 * q.2) ^ s * (q.1 * q.2) ^ m *
    ((1 - q.1) * (1 - q.2) / (1 - q.1 * q.2)) ^ n /
      (Real.sqrt (q.1 * (1 - q.2)) * (1 - q.1 * q.2))

/-- The reparametrized hypergeometric integral `J(s, m, n)`. -/
@[expose] noncomputable def hypergeomIntegral (s m n : ℤ) : ℝ :=
  ∫ q in unitSquare, hypergeomIntegrand s m n q

lemma hypergeomIntegrand_def (s m n : ℤ) (q : ℝ × ℝ) :
    hypergeomIntegrand s m n q =
      (1 - q.1 * q.2) ^ s * (q.1 * q.2) ^ m *
        ((1 - q.1) * (1 - q.2) / (1 - q.1 * q.2)) ^ n /
          (Real.sqrt (q.1 * (1 - q.2)) * (1 - q.1 * q.2)) := rfl

lemma hypergeomIntegral_def (s m n : ℤ) :
    hypergeomIntegral s m n = ∫ q in unitSquare, hypergeomIntegrand s m n q := rfl

lemma hypergeomIntegrand_eq_origHypergeomIntegrand (s m n : ℤ) {q : ℝ × ℝ}
    (hq : q ∈ unitSquareInterior) :
    hypergeomIntegrand s m n q = origHypergeomIntegrand m n (n - s) q := by
  have hx0 : 0 < q.1 := hq.1.1
  have h1y0 : 0 < 1 - q.2 := sub_pos.2 hq.2.2
  have h1xy0 : 0 < 1 - q.1 * q.2 := by nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
  have hx_rpow : q.1 ^ m / Real.sqrt q.1 = q.1 ^ ((m : ℝ) - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast q.1 m, ← Real.rpow_sub hx0]
  have h1y_rpow : (1 - q.2) ^ n / Real.sqrt (1 - q.2) = (1 - q.2) ^ ((n : ℝ) - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast (1 - q.2) n, ← Real.rpow_sub h1y0]
  have h1xy_zpow : (1 - q.1 * q.2) ^ s / ((1 - q.1 * q.2) ^ n * (1 - q.1 * q.2)) =
      ((1 - q.1 * q.2) ^ (n - s + 1))⁻¹ := by
    have heq1 : (1 - q.1 * q.2) ^ n * (1 - q.1 * q.2) = (1 - q.1 * q.2) ^ (n + 1) := by
      rw [← zpow_add_one₀ h1xy0.ne']
    rw [heq1, ← zpow_sub₀ h1xy0.ne', ← zpow_neg]
    congr 1; ring
  have hsq1 : Real.sqrt q.1 ≠ 0 := (Real.sqrt_pos.2 hx0).ne'
  have hsq2 : Real.sqrt (1 - q.2) ≠ 0 := (Real.sqrt_pos.2 h1y0).ne'
  have hzn : (1 - q.1 * q.2) ^ n ≠ 0 := zpow_ne_zero n h1xy0.ne'
  have hzn1 : (1 - q.1 * q.2) ^ (n - s + 1) ≠ 0 := zpow_ne_zero _ h1xy0.ne'
  rw [hypergeomIntegrand_def, origHypergeomIntegrand_def, mul_zpow, div_zpow, mul_zpow,
    Real.sqrt_mul hx0.le, ← hx_rpow, ← h1y_rpow,
    div_eq_mul_inv (b := (1 - q.1 * q.2) ^ (n - s + 1)), ← h1xy_zpow]
  field_simp

lemma hypergeomIntegral_eq_origHypergeomIntegral (s m n : ℤ) :
    hypergeomIntegral s m n = origHypergeomIntegral m n (n - s) := by
  rw [hypergeomIntegral_def, origHypergeomIntegral_def,
    setIntegral_congr_set unitSquareInterior_ae_eq_unitSquare.symm,
    setIntegral_congr_set unitSquareInterior_ae_eq_unitSquare.symm]
  refine setIntegral_congr_fun measurableSet_unitSquareInterior fun q hq ↦ ?_
  exact hypergeomIntegrand_eq_origHypergeomIntegrand s m n hq

lemma hypergeomIntegral_eq_rpow_integral (s m n : ℤ) :
    hypergeomIntegral s m n = ∫ q in unitSquare,
      q.1 ^ ((m : ℝ) - 1 / 2) * q.2 ^ m * (1 - q.1) ^ n *
        (1 - q.2) ^ ((n : ℝ) - 1 / 2) / (1 - q.1 * q.2) ^ (n - s + 1) :=
  hypergeomIntegral_eq_origHypergeomIntegral s m n

/-- Sharp convergence criterion for the reparametrized hypergeometric family `J(s, m, n)`:
integrable on `[0, 1]^2` iff `0 ≤ m`, `0 ≤ n`, and `0 ≤ s + n`. -/
theorem integrableOn_hypergeomIntegrand_iff (s m n : ℤ) :
    IntegrableOn (hypergeomIntegrand s m n) unitSquare ↔ 0 ≤ m ∧ 0 ≤ n ∧ 0 ≤ s + n := by
  have hcongr : IntegrableOn (hypergeomIntegrand s m n) unitSquare ↔
      IntegrableOn (origHypergeomIntegrand m n (n - s)) unitSquare := by
    rw [IntegrableOn, IntegrableOn,
      ← Measure.restrict_congr_set unitSquareInterior_ae_eq_unitSquare]
    refine integrableOn_congr_fun (fun q hq ↦ ?_) measurableSet_unitSquareInterior
    exact hypergeomIntegrand_eq_origHypergeomIntegrand s m n hq
  rw [hcongr, integrableOn_origHypergeomIntegrand_iff]; omega

/-! ### Gamma factors and special-plane shorthands -/

/-- The rational Gamma-factor `A_ε(m, n)` relating motivic and hypergeometric period integrals. -/
@[expose] noncomputable def gammaFactor (ε m n : ℤ) : ℝ :=
  (2 : ℝ) ^ (-2 * n - 3) * (Real.Gamma ((n : ℝ) + 1 / 2) *
    Real.Gamma ((n : ℝ) + 3 / 2 - (ε : ℝ)) /
      (Real.Gamma ((2 * n - m : ℝ) + 3 / 2 - (ε : ℝ)) * Real.Gamma ((m : ℝ) + 1 / 2)))

/-- The special-plane motivic integral `I_ε(m, n) := I_ε(0, m, n)`. -/
@[expose] noncomputable def motivicPlaneIntegral (ε m n : ℤ) : ℝ := motivicIntegral ε 0 m n

/-- The special-plane hypergeometric integral `J_ε(m, n) := J(n - m + 1 - ε, m, n)`. -/
@[expose] noncomputable def hypergeomPlaneIntegral (ε m n : ℤ) : ℝ :=
  hypergeomIntegral (n - m + 1 - ε) m n

/-- The renormalized hypergeometric integral `Ĵ_ε(m, n) := A_ε(m, n) * J_ε(m, n)`. -/
@[expose] noncomputable def renormHypergeomIntegral (ε m n : ℤ) : ℝ :=
  gammaFactor ε m n * hypergeomPlaneIntegral ε m n

lemma gammaFactor_def (ε m n : ℤ) :
    gammaFactor ε m n = (2 : ℝ) ^ (-2 * n - 3) * (Real.Gamma ((n : ℝ) + 1 / 2) *
      Real.Gamma ((n : ℝ) + 3 / 2 - (ε : ℝ)) /
        (Real.Gamma ((2 * n - m : ℝ) + 3 / 2 - (ε : ℝ)) * Real.Gamma ((m : ℝ) + 1 / 2))) := rfl

lemma motivicPlaneIntegral_def (ε m n : ℤ) :
    motivicPlaneIntegral ε m n = motivicIntegral ε 0 m n := rfl

lemma hypergeomPlaneIntegral_def (ε m n : ℤ) :
    hypergeomPlaneIntegral ε m n = hypergeomIntegral (n - m + 1 - ε) m n := rfl

lemma renormHypergeomIntegral_def (ε m n : ℤ) :
    renormHypergeomIntegral ε m n = gammaFactor ε m n * hypergeomPlaneIntegral ε m n := rfl

private lemma Gamma_intCast_add_half_ne_zero (k : ℤ) : Real.Gamma ((k : ℝ) + 1 / 2) ≠ 0 := by
  rw [ne_eq, Real.Gamma_eq_zero_iff]
  rintro ⟨m, hm⟩
  have heq : ((2 * k + 1 : ℤ) : ℝ) = ((-2 * (m : ℤ) : ℤ) : ℝ) := by
    have hmul : (2 : ℝ) * ((k : ℝ) + 1 / 2) = (2 : ℝ) * (-(m : ℝ)) := congrArg (2 * ·) hm
    push_cast; linarith
  have : 2 * k + 1 = -2 * (m : ℤ) := Int.cast_injective heq
  omega

private lemma exists_rat_mul_sqrt_pi_eq_Gamma_neg_nat_add_half (m : ℕ) :
    ∃ q : ℚ, Real.Gamma (-(m : ℝ) + 1 / 2) = (q : ℝ) * √Real.pi := by
  induction m with
  | zero =>
    refine ⟨1, ?_⟩
    rw [Nat.cast_zero, neg_zero, zero_add, Rat.cast_one, one_mul, Real.Gamma_one_half_eq]
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih
    have hne : (-(m : ℝ) - 1 + 1 / 2 : ℝ) ≠ 0 := by
      intro h0; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
    have hstep := Real.Gamma_add_one hne
    have harg : (-(m : ℝ) - 1 + 1 / 2) + 1 = -(m : ℝ) + 1 / 2 := by ring
    rw [harg, hq] at hstep
    refine ⟨q / (-(m : ℚ) - 1 / 2), ?_⟩
    have hq_cast : ((q / (-(m : ℚ) - 1 / 2) : ℚ) : ℝ) = (q : ℝ) / (-(m : ℝ) - 1 + 1 / 2) := by
      push_cast; ring_nf
    rw [show -((m + 1 : ℕ) : ℝ) + 1 / 2 = -(m : ℝ) - 1 + 1 / 2 by push_cast; ring,
      hq_cast, div_mul_eq_mul_div, eq_div_iff hne]
    linarith

private lemma exists_rat_mul_sqrt_pi_eq_Gamma_intCast_add_half (k : ℤ) :
    ∃ q : ℚ, Real.Gamma ((k : ℝ) + 1 / 2) = (q : ℝ) * √Real.pi := by
  rcases le_or_gt 0 k with hk | hk
  · lift k to ℕ using hk with n
    refine ⟨(((2 * n : ℕ).factorial : ℚ) / (4 ^ n * (n.factorial : ℚ))), ?_⟩
    push_cast; rw [Real.Gamma_nat_add_half_eq_factorial n]; ring
  · have hpos : 0 < -k := by omega
    obtain ⟨m, hm'⟩ := Int.eq_ofNat_of_zero_le hpos.le
    have hm : k = -(m : ℤ) := by omega
    rw [hm, Int.cast_neg, Int.cast_natCast]
    exact exists_rat_mul_sqrt_pi_eq_Gamma_neg_nat_add_half m

/-- The Gamma-factor `A_ε(m, n)` is a rational number for all integers `ε, m, n`. -/
theorem exists_rat_eq_gammaFactor (ε m n : ℤ) :
    ∃ q : ℚ, gammaFactor ε m n = (q : ℝ) := by
  obtain ⟨q1, hq1⟩ := exists_rat_mul_sqrt_pi_eq_Gamma_intCast_add_half n
  obtain ⟨q2, hq2⟩ := exists_rat_mul_sqrt_pi_eq_Gamma_intCast_add_half (n + 1 - ε)
  obtain ⟨q3, hq3⟩ := exists_rat_mul_sqrt_pi_eq_Gamma_intCast_add_half (2 * n - m + 1 - ε)
  obtain ⟨q4, hq4⟩ := exists_rat_mul_sqrt_pi_eq_Gamma_intCast_add_half m
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have harg2 : (n : ℝ) + 3 / 2 - (ε : ℝ) = ((n + 1 - ε : ℤ) : ℝ) + 1 / 2 := by push_cast; ring
  have harg3 : (2 * n - m : ℝ) + 3 / 2 - (ε : ℝ) = ((2 * n - m + 1 - ε : ℤ) : ℝ) + 1 / 2 := by
    push_cast; ring
  refine ⟨(2 : ℚ) ^ (-2 * n - 3) * (q1 * q2 / (q3 * q4)), ?_⟩
  rw [gammaFactor_def, harg2, harg3, hq1, hq2, hq3, hq4]
  push_cast; field_simp

/-- On the diagonal `n = m`, the Gamma-factor simplifies to `A_ε(m, m) = 2 ^ (-2 * m - 3)`. -/
lemma gammaFactor_self (ε m : ℤ) :
    gammaFactor ε m m = (2 : ℝ) ^ (-2 * m - 3) := by
  rw [gammaFactor_def]
  have hne1 : Real.Gamma ((m : ℝ) + 1 / 2) ≠ 0 := Gamma_intCast_add_half_ne_zero m
  have hne2 : Real.Gamma ((m : ℝ) + 3 / 2 - (ε : ℝ)) ≠ 0 := by
    rw [show (m : ℝ) + 3 / 2 - (ε : ℝ) = ((m + 1 - ε : ℤ) : ℝ) + 1 / 2 by push_cast; ring]
    exact Gamma_intCast_add_half_ne_zero _
  rw [show (2 * m - m : ℝ) + 3 / 2 - (ε : ℝ) = (m : ℝ) + 3 / 2 - (ε : ℝ) by ring,
    mul_comm (Real.Gamma ((m : ℝ) + 3 / 2 - (ε : ℝ))) (Real.Gamma ((m : ℝ) + 1 / 2)),
    div_self (mul_ne_zero hne1 hne2), mul_one]

/-- Initial-value evaluation `A_1(0, 0) = 1 / 8`. -/
lemma gammaFactor_one_zero_zero : gammaFactor 1 0 0 = 1 / 8 := by
  rw [gammaFactor_self 1 0]; norm_num

/-! ### Gamma shift-ratio identities -/

private lemma Gamma_add_three_halves (k : ℤ) :
    Real.Gamma ((k : ℝ) + 3 / 2) = ((k : ℝ) + 1 / 2) * Real.Gamma ((k : ℝ) + 1 / 2) := by
  have hne : (k : ℝ) + 1 / 2 ≠ 0 := by
    intro h0
    have hmul : (2 : ℝ) * ((k : ℝ) + 1 / 2) = 0 := by rw [h0, mul_zero]
    have heq : ((2 * k + 1 : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by push_cast; linarith
    have : 2 * k + 1 = 0 := Int.cast_injective heq
    omega
  rw [show (k : ℝ) + 3 / 2 = ((k : ℝ) + 1 / 2) + 1 by ring, Real.Gamma_add_one hne]

private lemma two_mul_add_one_ne_zero (a : ℤ) : 2 * (a : ℝ) + 1 ≠ 0 := by
  intro h0
  have heq : ((2 * a + 1 : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by push_cast; linarith
  have : 2 * a + 1 = 0 := Int.cast_injective heq
  omega

/-- Gamma-factor shift identity `A_0(m, n) / (2n + 1) = A_1(m - 1, n) / (2m - 1)`. -/
theorem gammaFactor_zero_div_two_mul_add_one (m n : ℤ) :
    gammaFactor 0 m n / (2 * (n : ℝ) + 1) = gammaFactor 1 (m - 1) n / (2 * (m : ℝ) - 1) := by
  rw [gammaFactor_def, gammaFactor_def]
  simp only [Int.cast_zero, sub_zero, Int.cast_one, Int.cast_sub]
  have hGn : Real.Gamma ((n : ℝ) + 1 / 2) ≠ 0 := Gamma_intCast_add_half_ne_zero n
  have hGm1 : Real.Gamma ((m : ℝ) - 1 + 1 / 2) ≠ 0 := by
    rw [show (m : ℝ) - 1 + 1 / 2 = ((m - 1 : ℤ) : ℝ) + 1 / 2 by push_cast; ring]
    exact Gamma_intCast_add_half_ne_zero _
  have hG2nm : Real.Gamma (2 * (n : ℝ) - (m : ℝ) + 3 / 2) ≠ 0 := by
    rw [show 2 * (n : ℝ) - (m : ℝ) + 3 / 2 = ((2 * n - m + 1 : ℤ) : ℝ) + 1 / 2 by push_cast; ring]
    exact Gamma_intCast_add_half_ne_zero _
  have h1 : Real.Gamma ((n : ℝ) + 3 / 2) = ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) :=
    Gamma_add_three_halves n
  have h2 : Real.Gamma ((n : ℝ) + 3 / 2 - 1) = Real.Gamma ((n : ℝ) + 1 / 2) := by ring_nf
  have h3 : Real.Gamma ((m : ℝ) + 1 / 2) =
      ((m : ℝ) - 1 + 1 / 2) * Real.Gamma ((m : ℝ) - 1 + 1 / 2) := by
    have h := Gamma_add_three_halves (m - 1)
    rw [show ((m - 1 : ℤ) : ℝ) + 3 / 2 = (m : ℝ) + 1 / 2 by push_cast; ring,
      show ((m - 1 : ℤ) : ℝ) + 1 / 2 = (m : ℝ) - 1 + 1 / 2 by push_cast; ring] at h
    exact h
  have h4 : Real.Gamma (2 * (n : ℝ) - ((m : ℝ) - 1) + 3 / 2 - 1) =
      Real.Gamma (2 * (n : ℝ) - (m : ℝ) + 3 / 2) := by ring_nf
  have hn_ne : 2 * (n : ℝ) + 1 ≠ 0 := two_mul_add_one_ne_zero n
  have hm_ne : 2 * (m : ℝ) - 1 ≠ 0 := by
    have h := two_mul_add_one_ne_zero (m - 1)
    push_cast at h; intro h0; apply h; linarith
  rw [h1, h2, h3, h4, show (m : ℝ) - 1 + 1 / 2 = (2 * (m : ℝ) - 1) / 2 by ring,
    show (n : ℝ) + 1 / 2 = (2 * (n : ℝ) + 1) / 2 by ring]
  field_simp

/-- Gamma-factor shift identity `A_0(m, n) / (2n + 1) = A_1(m, n) / (4n - 2m + 1)`. -/
theorem gammaFactor_zero_div_two_mul_add_one_eq_right (m n : ℤ) :
    gammaFactor 0 m n / (2 * (n : ℝ) + 1) =
      gammaFactor 1 m n / (4 * (n : ℝ) - 2 * (m : ℝ) + 1) := by
  rw [gammaFactor_def, gammaFactor_def]
  simp only [Int.cast_zero, sub_zero, Int.cast_one]
  have hGn : Real.Gamma ((n : ℝ) + 1 / 2) ≠ 0 := Gamma_intCast_add_half_ne_zero n
  have hGm : Real.Gamma ((m : ℝ) + 1 / 2) ≠ 0 := Gamma_intCast_add_half_ne_zero m
  have hG2nm : Real.Gamma (2 * (n : ℝ) - (m : ℝ) + 3 / 2 - 1) ≠ 0 := by
    rw [show 2 * (n : ℝ) - (m : ℝ) + 3 / 2 - 1 = ((2 * n - m : ℤ) : ℝ) + 1 / 2 by push_cast; ring]
    exact Gamma_intCast_add_half_ne_zero _
  have h1 : Real.Gamma ((n : ℝ) + 3 / 2) = ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) :=
    Gamma_add_three_halves n
  have h2 : Real.Gamma ((n : ℝ) + 3 / 2 - 1) = Real.Gamma ((n : ℝ) + 1 / 2) := by ring_nf
  have h3 : Real.Gamma (2 * (n : ℝ) - (m : ℝ) + 3 / 2) =
      (2 * (n : ℝ) - (m : ℝ) + 3 / 2 - 1) * Real.Gamma (2 * (n : ℝ) - (m : ℝ) + 3 / 2 - 1) := by
    have h := Gamma_add_three_halves (2 * n - m)
    rw [show ((2 * n - m : ℤ) : ℝ) + 3 / 2 = 2 * (n : ℝ) - (m : ℝ) + 3 / 2 by push_cast; ring,
      show ((2 * n - m : ℤ) : ℝ) + 1 / 2 = 2 * (n : ℝ) - (m : ℝ) + 3 / 2 - 1 by
        push_cast; ring] at h
    exact h
  have hn_ne : 2 * (n : ℝ) + 1 ≠ 0 := two_mul_add_one_ne_zero n
  have h4nm_ne : 4 * (n : ℝ) - 2 * (m : ℝ) + 1 ≠ 0 := by
    have h := two_mul_add_one_ne_zero (2 * n - m)
    push_cast at h; intro h0; apply h; linarith
  rw [h1, h2, h3, show (n : ℝ) + 1 / 2 = (2 * (n : ℝ) + 1) / 2 by ring,
    show 2 * (n : ℝ) - (m : ℝ) + 3 / 2 - 1 = (4 * (n : ℝ) - 2 * (m : ℝ) + 1) / 2 by ring]
  field_simp

/-- Gamma-factor shift identity `4 * A_1(m, n + 1) / (2n + 1) = A_0(m - 1, n) / (2m - 1)`. -/
theorem four_mul_gammaFactor_one_succ_div (m n : ℤ) :
    4 * gammaFactor 1 m (n + 1) / (2 * (n : ℝ) + 1) =
      gammaFactor 0 (m - 1) n / (2 * (m : ℝ) - 1) := by
  rw [gammaFactor_def, gammaFactor_def]
  simp only [Int.cast_one, Int.cast_zero, sub_zero, Int.cast_add, Int.cast_sub]
  have hGn : Real.Gamma ((n : ℝ) + 1 / 2) ≠ 0 := Gamma_intCast_add_half_ne_zero n
  have hGm1 : Real.Gamma ((m : ℝ) - 1 + 1 / 2) ≠ 0 := by
    rw [show (m : ℝ) - 1 + 1 / 2 = ((m - 1 : ℤ) : ℝ) + 1 / 2 by push_cast; ring]
    exact Gamma_intCast_add_half_ne_zero _
  have hG2nm1 : Real.Gamma (2 * (n : ℝ) - ((m : ℝ) - 1) + 3 / 2) ≠ 0 := by
    rw [show 2 * (n : ℝ) - ((m : ℝ) - 1) + 3 / 2 = ((2 * n - m + 2 : ℤ) : ℝ) + 1 / 2 by
      push_cast; ring]
    exact Gamma_intCast_add_half_ne_zero _
  have h1 : Real.Gamma ((n : ℝ) + 1 + 1 / 2) =
      ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) := by
    simpa only [show (n : ℝ) + 1 + 1 / 2 = (n : ℝ) + 3 / 2 by ring] using Gamma_add_three_halves n
  have h2 : Real.Gamma ((n : ℝ) + 1 + 3 / 2 - 1) = Real.Gamma ((n : ℝ) + 3 / 2) := by ring_nf
  have h3 : Real.Gamma ((m : ℝ) + 1 / 2) =
      ((m : ℝ) - 1 + 1 / 2) * Real.Gamma ((m : ℝ) - 1 + 1 / 2) := by
    have h := Gamma_add_three_halves (m - 1)
    rw [show ((m - 1 : ℤ) : ℝ) + 3 / 2 = (m : ℝ) + 1 / 2 by push_cast; ring,
      show ((m - 1 : ℤ) : ℝ) + 1 / 2 = (m : ℝ) - 1 + 1 / 2 by push_cast; ring] at h
    exact h
  have h4 : (2 : ℝ) ^ (-2 * (n + 1) - 3) = (2 : ℝ) ^ (-2 * n - 3) * (4 : ℝ)⁻¹ := by
    rw [show (-2 * (n + 1) - 3 : ℤ) = (-2 * n - 3 : ℤ) + (-2 : ℤ) by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have h5 : Real.Gamma (2 * ((n : ℝ) + 1) - (m : ℝ) + 3 / 2 - 1) =
      Real.Gamma (2 * (n : ℝ) - ((m : ℝ) - 1) + 3 / 2) := by ring_nf
  have hn_ne : 2 * (n : ℝ) + 1 ≠ 0 := two_mul_add_one_ne_zero n
  have hm_ne : 2 * (m : ℝ) - 1 ≠ 0 := by
    have h := two_mul_add_one_ne_zero (m - 1)
    push_cast at h; intro h0; apply h; linarith
  rw [h1, h2, h3, h4, h5, show (m : ℝ) - 1 + 1 / 2 = (2 * (m : ℝ) - 1) / 2 by ring,
    show (n : ℝ) + 1 / 2 = (2 * (n : ℝ) + 1) / 2 by ring]
  field_simp

/-- Gamma-factor shift identity `4 * A_1(m, n + 1) / (2n + 1) = A_0(m, n) / (4n - 2m + 3)`. -/
theorem four_mul_gammaFactor_one_succ_div_eq_mid (m n : ℤ) :
    4 * gammaFactor 1 m (n + 1) / (2 * (n : ℝ) + 1) =
      gammaFactor 0 m n / (4 * (n : ℝ) - 2 * (m : ℝ) + 3) := by
  rw [gammaFactor_def, gammaFactor_def]
  simp only [Int.cast_one, Int.cast_zero, sub_zero, Int.cast_add]
  have hGn : Real.Gamma ((n : ℝ) + 1 / 2) ≠ 0 := Gamma_intCast_add_half_ne_zero n
  have hGm : Real.Gamma ((m : ℝ) + 1 / 2) ≠ 0 := Gamma_intCast_add_half_ne_zero m
  have hG2nm : Real.Gamma (2 * (n : ℝ) - (m : ℝ) + 3 / 2) ≠ 0 := by
    rw [show 2 * (n : ℝ) - (m : ℝ) + 3 / 2 = ((2 * n - m + 1 : ℤ) : ℝ) + 1 / 2 by push_cast; ring]
    exact Gamma_intCast_add_half_ne_zero _
  have h1 : Real.Gamma ((n : ℝ) + 1 + 1 / 2) =
      ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) := by
    simpa only [show (n : ℝ) + 1 + 1 / 2 = (n : ℝ) + 3 / 2 by ring] using Gamma_add_three_halves n
  have h2 : Real.Gamma ((n : ℝ) + 1 + 3 / 2 - 1) = Real.Gamma ((n : ℝ) + 3 / 2) := by ring_nf
  have h3 : Real.Gamma (2 * ((n : ℝ) + 1) - (m : ℝ) + 3 / 2 - 1) =
      (2 * (n : ℝ) - (m : ℝ) + 3 / 2) * Real.Gamma (2 * (n : ℝ) - (m : ℝ) + 3 / 2) := by
    have h := Gamma_add_three_halves (2 * n - m + 1)
    rw [show ((2 * n - m + 1 : ℤ) : ℝ) + 3 / 2 =
      2 * ((n : ℝ) + 1) - (m : ℝ) + 3 / 2 - 1 by push_cast; ring,
      show ((2 * n - m + 1 : ℤ) : ℝ) + 1 / 2 =
      2 * (n : ℝ) - (m : ℝ) + 3 / 2 by push_cast; ring] at h
    exact h
  have h4 : (2 : ℝ) ^ (-2 * (n + 1) - 3) = (2 : ℝ) ^ (-2 * n - 3) * (4 : ℝ)⁻¹ := by
    rw [show (-2 * (n + 1) - 3 : ℤ) = (-2 * n - 3 : ℤ) + (-2 : ℤ) by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have hn_ne : 2 * (n : ℝ) + 1 ≠ 0 := two_mul_add_one_ne_zero n
  have h4nm_ne : 4 * (n : ℝ) - 2 * (m : ℝ) + 3 ≠ 0 := by
    have h := two_mul_add_one_ne_zero (2 * n - m + 1)
    push_cast at h; intro h0; apply h; linarith
  rw [h1, h2, h3, h4, show (n : ℝ) + 1 / 2 = (2 * (n : ℝ) + 1) / 2 by ring,
    show 2 * (n : ℝ) - (m : ℝ) + 3 / 2 = (4 * (n : ℝ) - 2 * (m : ℝ) + 3) / 2 by ring]
  field_simp

/-- Gamma-factor shift identity
`4 * A_1(m, n + 1) / (2n + 1) = (2m + 1) * A_0(m + 1, n) / ((4n - 2m + 1) * (4n - 2m + 3))`. -/
theorem four_mul_gammaFactor_one_succ_div_eq_succ (m n : ℤ) :
    4 * gammaFactor 1 m (n + 1) / (2 * (n : ℝ) + 1) =
      (2 * (m : ℝ) + 1) * gammaFactor 0 (m + 1) n /
        ((4 * (n : ℝ) - 2 * (m : ℝ) + 1) * (4 * (n : ℝ) - 2 * (m : ℝ) + 3)) := by
  rw [four_mul_gammaFactor_one_succ_div_eq_mid, gammaFactor_def, gammaFactor_def]
  simp only [Int.cast_zero, sub_zero, Int.cast_add, Int.cast_one]
  have hGm : Real.Gamma ((m : ℝ) + 1 / 2) ≠ 0 := Gamma_intCast_add_half_ne_zero m
  have hG2nm : Real.Gamma (2 * (n : ℝ) - ((m : ℝ) + 1) + 3 / 2) ≠ 0 := by
    rw [show 2 * (n : ℝ) - ((m : ℝ) + 1) + 3 / 2 = ((2 * n - m : ℤ) : ℝ) + 1 / 2 by
      push_cast; ring]
    exact Gamma_intCast_add_half_ne_zero _
  have h1 : Real.Gamma ((m : ℝ) + 1 + 1 / 2) =
      ((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) := by
    simpa only [show (m : ℝ) + 1 + 1 / 2 = (m : ℝ) + 3 / 2 by ring] using Gamma_add_three_halves m
  have h2 : Real.Gamma (2 * (n : ℝ) - (m : ℝ) + 3 / 2) =
      (2 * (n : ℝ) - ((m : ℝ) + 1) + 3 / 2) *
        Real.Gamma (2 * (n : ℝ) - ((m : ℝ) + 1) + 3 / 2) := by
    have h := Gamma_add_three_halves (2 * n - m)
    rw [show ((2 * n - m : ℤ) : ℝ) + 3 / 2 = 2 * (n : ℝ) - (m : ℝ) + 3 / 2 by push_cast; ring,
      show ((2 * n - m : ℤ) : ℝ) + 1 / 2 = 2 * (n : ℝ) - ((m : ℝ) + 1) + 3 / 2 by
        push_cast; ring] at h
    exact h
  have h41_ne : 4 * (n : ℝ) - 2 * (m : ℝ) + 1 ≠ 0 := by
    have h := two_mul_add_one_ne_zero (2 * n - m)
    push_cast at h; intro h0; apply h; linarith
  have h43_ne : 4 * (n : ℝ) - 2 * (m : ℝ) + 3 ≠ 0 := by
    have h := two_mul_add_one_ne_zero (2 * n - m + 1)
    push_cast at h; intro h0; apply h; linarith
  have hm_ne : 2 * (m : ℝ) + 1 ≠ 0 := two_mul_add_one_ne_zero m
  rw [h1, h2, show (m : ℝ) + 1 / 2 = (2 * (m : ℝ) + 1) / 2 by ring,
    show 2 * (n : ℝ) - ((m : ℝ) + 1) + 3 / 2 = (4 * (n : ℝ) - 2 * (m : ℝ) + 1) / 2 by ring]
  field_simp

/-- Gamma-factor shift identity
`A_1(0, n) = 4 * (4n + 1) * (4n + 3) / (2n + 1)^2 * A_1(0, n + 1)`. -/
theorem gammaFactor_one_zero_eq_succ (n : ℤ) :
    gammaFactor 1 0 n =
      4 * (4 * (n : ℝ) + 1) * (4 * (n : ℝ) + 3) / (2 * (n : ℝ) + 1) ^ 2 *
        gammaFactor 1 0 (n + 1) := by
  rw [gammaFactor_def, gammaFactor_def]
  simp only [Int.cast_one, Int.cast_zero, sub_zero, Int.cast_add]
  have hGn : Real.Gamma ((n : ℝ) + 1 / 2) ≠ 0 := Gamma_intCast_add_half_ne_zero n
  have hG2n : Real.Gamma (2 * (n : ℝ) + 3 / 2 - 1) ≠ 0 := by
    rw [show 2 * (n : ℝ) + 3 / 2 - 1 = ((2 * n : ℤ) : ℝ) + 1 / 2 by push_cast; ring]
    exact Gamma_intCast_add_half_ne_zero _
  have hG12 : Real.Gamma ((1 : ℝ) / 2) ≠ 0 := by
    simpa only [Int.cast_zero, zero_add] using Gamma_intCast_add_half_ne_zero 0
  have h1 : Real.Gamma ((n : ℝ) + 1 + 1 / 2) =
      ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) := by
    simpa only [show (n : ℝ) + 1 + 1 / 2 = (n : ℝ) + 3 / 2 by ring] using Gamma_add_three_halves n
  have h2 : Real.Gamma ((n : ℝ) + 3 / 2 - 1) = Real.Gamma ((n : ℝ) + 1 / 2) := by ring_nf
  have h3 : Real.Gamma ((n : ℝ) + 1 + 3 / 2 - 1) =
      ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) := by
    rw [show (n : ℝ) + 1 + 3 / 2 - 1 = (n : ℝ) + 3 / 2 by ring]
    exact Gamma_add_three_halves n
  have h4 : Real.Gamma (2 * ((n : ℝ) + 1) + 3 / 2 - 1) =
      (2 * (n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 1 / 2) * Real.Gamma (2 * (n : ℝ) + 3 / 2 - 1) := by
    have ha := Gamma_add_three_halves (2 * n + 1)
    have hb := Gamma_add_three_halves (2 * n)
    rw [show ((2 * n + 1 : ℤ) : ℝ) + 3 / 2 = 2 * ((n : ℝ) + 1) + 3 / 2 - 1 by push_cast; ring,
      show ((2 * n + 1 : ℤ) : ℝ) + 1 / 2 = 2 * (n : ℝ) + 3 / 2 by push_cast; ring] at ha
    rw [show ((2 * n : ℤ) : ℝ) + 3 / 2 = 2 * (n : ℝ) + 3 / 2 by push_cast; ring,
      show ((2 * n : ℤ) : ℝ) + 1 / 2 = 2 * (n : ℝ) + 1 / 2 by push_cast; ring] at hb
    rw [ha, hb, show 2 * (n : ℝ) + 3 / 2 - 1 = 2 * (n : ℝ) + 1 / 2 by ring]; ring
  have h5 : (2 : ℝ) ^ (-2 * (n + 1) - 3) = (2 : ℝ) ^ (-2 * n - 3) * (4 : ℝ)⁻¹ := by
    rw [show (-2 * (n + 1) - 3 : ℤ) = (-2 * n - 3 : ℤ) + (-2 : ℤ) by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have hn_ne : 2 * (n : ℝ) + 1 ≠ 0 := two_mul_add_one_ne_zero n
  have h41_ne : 4 * (n : ℝ) + 1 ≠ 0 := by
    have h := two_mul_add_one_ne_zero (2 * n)
    push_cast at h; intro h0; apply h; linarith
  have h43_ne : 4 * (n : ℝ) + 3 ≠ 0 := by
    have h := two_mul_add_one_ne_zero (2 * n + 1)
    push_cast at h; intro h0; apply h; linarith
  have h2n_ne : (2 : ℝ) ^ (-2 * n - 3) ≠ 0 := zpow_ne_zero _ (by norm_num)
  rw [h1, h2, h3, h4, h5, show (n : ℝ) + 1 / 2 = (2 * (n : ℝ) + 1) / 2 by ring,
    show 2 * (n : ℝ) + 1 / 2 = (4 * (n : ℝ) + 1) / 2 by ring,
    show 2 * (n : ℝ) + 3 / 2 = (4 * (n : ℝ) + 3) / 2 by ring]
  have hA : (n : ℝ) * 4 + 3 ≠ 0 := by simpa [mul_comm] using h43_ne
  have hB : (n : ℝ) * 4 + 1 ≠ 0 := by simpa [mul_comm] using h41_ne
  field_simp

/-- Gamma-factor shift identity `A_0(0, n) / (4n + 3) = 4 * A_1(0, n + 1) / (2n + 1)`. -/
theorem gammaFactor_zero_zero_div_eq_four_mul_one_succ (n : ℕ) :
    gammaFactor 0 0 n / (4 * (n : ℝ) + 3) =
      4 * gammaFactor 1 0 (n + 1) / (2 * (n : ℝ) + 1) := by
  have h := (four_mul_gammaFactor_one_succ_div_eq_mid 0 (n : ℤ)).symm
  simpa only [Int.cast_zero, mul_zero, sub_zero, Int.cast_natCast] using h

/-- Gamma-factor shift identity
`A_0(0, n) / (4n + 3) = A_0(1, n) / ((4n + 1) * (4n + 3))`. -/
theorem gammaFactor_zero_zero_div_eq_zero_one (n : ℕ) :
    gammaFactor 0 0 n / (4 * (n : ℝ) + 3) =
      gammaFactor 0 1 n / ((4 * (n : ℝ) + 1) * (4 * (n : ℝ) + 3)) := by
  have h1 := four_mul_gammaFactor_one_succ_div_eq_mid 0 (n : ℤ)
  have h2 := four_mul_gammaFactor_one_succ_div_eq_succ 0 (n : ℤ)
  have heq := h1.symm.trans h2
  simpa only [Int.cast_zero, mul_zero, sub_zero, zero_add, one_mul, Int.cast_natCast] using heq

/-- Gamma-to-Beta ratio identity
`A_0(0, n) / (4n + 3) = B(2n + 2, 2n + 2) / ((4n + 2) * B(1 / 2, n + 1))`. -/
theorem gammaFactor_zero_zero_div_eq_beta_div (n : ℕ) :
    gammaFactor 0 0 n / (4 * (n : ℝ) + 3) =
      ProbabilityTheory.beta (2 * (n : ℝ) + 2) (2 * (n : ℝ) + 2) /
        ((4 * (n : ℝ) + 2) * ProbabilityTheory.beta (1 / 2) ((n : ℝ) + 1)) := by
  have hdup1 := Real.Gamma_mul_Gamma_add_half ((n : ℝ) + 1)
  have hdup2 := Real.Gamma_mul_Gamma_add_half (2 * (n : ℝ) + 2)
  rw [show (n : ℝ) + 1 + 1 / 2 = (n : ℝ) + 3 / 2 by ring,
    show 2 * ((n : ℝ) + 1) = 2 * (n : ℝ) + 2 by ring,
    show 1 - (2 * (n : ℝ) + 2) = -2 * (n : ℝ) - 1 by ring] at hdup1
  rw [show 2 * (n : ℝ) + 2 + 1 / 2 = 2 * (n : ℝ) + 5 / 2 by ring,
    show 2 * (2 * (n : ℝ) + 2) = 4 * (n : ℝ) + 4 by ring,
    show 1 - (4 * (n : ℝ) + 4) = -4 * (n : ℝ) - 3 by ring] at hdup2
  have hG2n5 : Real.Gamma (2 * (n : ℝ) + 5 / 2) =
      (2 * (n : ℝ) + 3 / 2) * Real.Gamma (2 * (n : ℝ) + 3 / 2) := by
    have h := Gamma_add_three_halves (2 * n + 1)
    rw [show ((2 * n + 1 : ℤ) : ℝ) + 3 / 2 = 2 * (n : ℝ) + 5 / 2 by push_cast; ring,
      show ((2 * n + 1 : ℤ) : ℝ) + 1 / 2 = 2 * (n : ℝ) + 3 / 2 by push_cast; ring] at h
    exact h
  have hGn3 : Real.Gamma ((n : ℝ) + 3 / 2) =
      ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) := by
    simpa only [Int.cast_natCast] using Gamma_add_three_halves n
  have hsqrt_pi : √Real.pi = Real.Gamma (1 / 2) := Real.Gamma_one_half_eq.symm
  have hG_n1 : Real.Gamma ((n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG_2n2 : Real.Gamma (2 * (n : ℝ) + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG_2n32 : Real.Gamma (2 * (n : ℝ) + 3 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG_4n4 : Real.Gamma (4 * (n : ℝ) + 4) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG_half : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h2_ne : ∀ r : ℝ, (2 : ℝ) ^ r ≠ 0 := fun r ↦ (Real.rpow_pos_of_pos two_pos r).ne'
  have h2_zpow : (2 : ℝ) ^ (-2 * (n : ℤ) - 3) =
      (2 : ℝ) ^ (-4 * (n : ℝ) - 3) / ((2 : ℝ) ^ (-2 * (n : ℝ) - 1) * (2 : ℝ)) := by
    rw [← Real.rpow_intCast (2 : ℝ) (-2 * (n : ℤ) - 3),
      show ((-2 * (n : ℤ) - 3 : ℤ) : ℝ) = -2 * (n : ℝ) - 3 by push_cast; ring,
      eq_div_iff (mul_ne_zero (h2_ne _) two_ne_zero)]
    calc (2 : ℝ) ^ (-2 * (n : ℝ) - 3) * ((2 : ℝ) ^ (-2 * (n : ℝ) - 1) * 2)
        = (2 : ℝ) ^ (-2 * (n : ℝ) - 3) * (2 : ℝ) ^ (-2 * (n : ℝ) - 1) * (2 : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]; ring
      _ = (2 : ℝ) ^ ((-2 * (n : ℝ) - 3) + (-2 * (n : ℝ) - 1) + 1) := by
          rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      _ = (2 : ℝ) ^ (-4 * (n : ℝ) - 3) := by congr 1; ring
  rw [gammaFactor_def, ProbabilityTheory.beta, ProbabilityTheory.beta]
  simp only [Int.cast_zero, sub_zero, zero_add, Int.cast_natCast]
  rw [show (2 * (n : ℝ) + 2) + (2 * (n : ℝ) + 2) = 4 * (n : ℝ) + 4 by ring,
    show (1 / 2 : ℝ) + ((n : ℝ) + 1) = (n : ℝ) + 3 / 2 by ring]
  have h2n2_eq : Real.Gamma (2 * (n : ℝ) + 2) =
      Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 3 / 2) /
        ((2 : ℝ) ^ (-2 * (n : ℝ) - 1) * Real.Gamma (1 / 2)) := by
    rw [eq_div_iff (mul_ne_zero (h2_ne _) hG_half), ← hsqrt_pi]
    linear_combination -hdup1
  have h4n4_eq : Real.Gamma (4 * (n : ℝ) + 4) =
      Real.Gamma (2 * (n : ℝ) + 2) * Real.Gamma (2 * (n : ℝ) + 5 / 2) /
        ((2 : ℝ) ^ (-4 * (n : ℝ) - 3) * Real.Gamma (1 / 2)) := by
    rw [eq_div_iff (mul_ne_zero (h2_ne _) hG_half), ← hsqrt_pi]
    linear_combination -hdup2
  have h2n5_ne : Real.Gamma (2 * (n : ℝ) + 5 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGn3_ne : Real.Gamma ((n : ℝ) + 3 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [h4n4_eq, h2n2_eq, hG2n5, hGn3, h2_zpow]
  have h_4n3_ne : (4 * (n : ℝ) + 3 : ℝ) ≠ 0 := by positivity
  have h_4n2_ne : (4 * (n : ℝ) + 2 : ℝ) ≠ 0 := by positivity
  have h_2n32_ne : (2 * (n : ℝ) + 3 / 2 : ℝ) ≠ 0 := by positivity
  field_simp; ring

end Papers.arxiv_2609_26308
