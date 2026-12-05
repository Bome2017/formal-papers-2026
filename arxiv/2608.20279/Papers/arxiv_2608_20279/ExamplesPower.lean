module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Power, "Robustness of random-walk
   Metropolis for steep potentials", arXiv:2608.20279, https://arxiv.org/abs/2608.20279v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20279.Acceptance

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# Bounded Curvature, Power-Law Profiles, and Radial Power Potentials

Formalization of Sections 3.1, 3.2, and 3.3 (including Examples 9 and 11 and the radial
dimensional-scaling sharpness / super-critical collapse theorem) of Sam Power,
*Robustness of random-walk Metropolis for steep potentials* (`arXiv:2608.20279`):

- Scaled localization constant `scaledLocalizationConst` ($\mathcal{K}^{(c)}_{d,\sigma}(G)$).
- Section 3.2 bounded curvature ($G(s) = L$): exact formula
  $\mathcal{K}^{(c)}_{d,\sigma}(L) = \frac{c}{2} L d \sigma^2$ (`scaledLocalizationConst_const`)
  and uniform acceptance for $\sigma \le (2 c L d)^{-1/2}$.
- Section 3.3 power-law curvature profile ($G(s) = L_0 + L_\beta s^\beta$, $0 < \beta < 1$):
  - Jensen envelope $L_0 + L_\beta y^\beta \le D_\beta ((L_0 / L_\beta)^{1/\beta} + y)^\beta$
    (`powerProfile_le_jensen_envelope`).
  - Scalar comparison flow bound (`powerProfile_comp_comparisonFlow_le`).
  - Supremum constant $m_\beta = \beta^\beta (1 - \beta)^{1 - \beta}$ (`powerSupConst`,
    `rpow_div_one_add_le_powerSupConst`).
  - Scaled localization bound (`scaledLocalizationConst_powerProfile_le`) and explicit step-size
    choice $\sigma = \eta(\beta, c) \min\{(L_0 d)^{-1/2}, (L_\beta d)^{-1/(2-\beta)}\}$
    (`scaledLocalizationConst_powerProfile_le_quarter`).
- Example 9: radial power potential $U_p(x) = p^{-1} \|x\|^p$ ($p > 2$) (`radialPowerPotential`),
  curvature-force smoothness with $\beta = (p - 2)/(p - 1)$, uniform acceptance at scale
  $\sigma \asymp d^{-(p-1)/p}$, and dimensional-scaling sharpness at $x_d = d^{1/p} e_1$
  (exact expansion `radialPowerPotential_increment_eq`, convexity lower bound, super-critical
  acceptance upper bound `radialPowerPotential_worstCaseAccept_le`, and collapse as
  $\tau_d \to \infty$).
- Example 11: regularized power potential $\widetilde{U}_p(x) = (1 + \|x\|^2)^{p/2}$ ($p > 2$)
  (`regPowerPotential`), $(L_{0,p}, L_{\beta,p}, \beta)$-smoothness, and $d^{-(p-1)/p}$ scaling.

## Main declarations

- `Papers.arxiv_2608_20279.scaledLocalizationConst`,
  `Papers.arxiv_2608_20279.scaledLocalizationConst_const`,
  `Papers.arxiv_2608_20279.bounded_curvature_acceptance_bound`.
- `Papers.arxiv_2608_20279.powerProfile`,
  `Papers.arxiv_2608_20279.powerSupConst`,
  `Papers.arxiv_2608_20279.powerProfile_le_jensen_envelope`,
  `Papers.arxiv_2608_20279.powerProfile_comp_comparisonFlow_le`,
  `Papers.arxiv_2608_20279.scaledLocalizationConst_powerProfile_le`,
  `Papers.arxiv_2608_20279.scaledLocalizationConst_powerProfile_le_quarter`.
- `Papers.arxiv_2608_20279.radialPowerPotential`,
  `Papers.arxiv_2608_20279.isCurvatureForceSmooth_radialPowerPotential`,
  `Papers.arxiv_2608_20279.radialPowerPotential_acceptance_bound`,
  `Papers.arxiv_2608_20279.radialPowerPotential_increment_eq`,
  `Papers.arxiv_2608_20279.radialPowerPotential_worstCaseAccept_le`,
  `Papers.arxiv_2608_20279.radialPowerPotential_tendsto_zero_of_supercritical`.
- `Papers.arxiv_2608_20279.regPowerPotential`,
  `Papers.arxiv_2608_20279.isCurvatureForceSmooth_regPowerPotential`,
  `Papers.arxiv_2608_20279.regPowerPotential_acceptance_bound`.

## Source correspondence

- `steep_rwm_arxiv.tex`:
  - Section 3.1: `scaledLocalizationConst`.
  - Section 3.2: `scaledLocalizationConst_const`, `bounded_curvature_acceptance_bound`.
  - Section 3.3: `powerProfile`, `powerSupConst`, `powerProfile_le_jensen_envelope`,
    `powerProfile_comp_comparisonFlow_le`, `scaledLocalizationConst_powerProfile_le`,
    `scaledLocalizationConst_powerProfile_le_quarter`.
  - Example 9 & sharpness: `radialPowerPotential`,
    `isCurvatureForceSmooth_radialPowerPotential`, `radialPowerPotential_acceptance_bound`,
    `radialPowerPotential_increment_eq`, `radialPowerPotential_worstCaseAccept_le`,
    `radialPowerPotential_tendsto_zero_of_supercritical`.
  - Example 11: `regPowerPotential`, `isCurvatureForceSmooth_regPowerPotential`,
    `regPowerPotential_acceptance_bound`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2608_20279

/-! ### Helper for $C^2$ smoothness from first and second Fréchet derivatives -/

/-- General helper: if $U : E \to \mathbb{R}$ has Fréchet derivative $U' : E \to (E \toL[\mathbb{R}]
\mathbb{R})$ everywhere, and $U'$ has continuous Fréchet derivative $U'' : E \to (E \toL[\mathbb{R}]
(E \toL[\mathbb{R}] \mathbb{R}))$ everywhere, then $U$ is $C^2$. -/
theorem contDiff_two_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → ℝ} {U' : E → E →L[ℝ] ℝ} {U'' : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    (hU' : ∀ x : E, HasFDerivAt U (U' x) x)
    (hU'' : ∀ x : E, HasFDerivAt U' (U'' x) x)
    (hcont : Continuous U'') :
    ContDiff ℝ 2 U := by
  have hdiffU : Differentiable ℝ U := fun x ↦ (hU' x).differentiableAt
  have hdiffU' : Differentiable ℝ U' := fun x ↦ (hU'' x).differentiableAt
  have heqU : fderiv ℝ U = U' := funext fun x ↦ (hU' x).fderiv
  have heqU' : fderiv ℝ U' = U'' := funext fun x ↦ (hU'' x).fderiv
  have hc1 : ContDiff ℝ 1 U' :=
    contDiff_one_iff_fderiv.mpr ⟨hdiffU', by rwa [heqU']⟩
  have h2 : (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 := rfl
  rw [h2, contDiff_succ_iff_fderiv]
  exact ⟨hdiffU, fun h ↦ absurd h (by simp), by rwa [heqU]⟩

/-! ### Scaled localization constant (§3.1) and bounded curvature (§3.2) -/

/-- Scaled localization constant
$\mathcal{K}^{(c)}_{d, \sigma}(G) := \mathcal{K}_{\sigma \sqrt{c d}, \sigma}(G)$. -/
def scaledLocalizationConst (c : ℝ) (d : ℕ) (σ : ℝ) (G : ℝ → ℝ) : ℝ :=
  localizationConst G (σ * Real.sqrt (c * d)) σ

/-- Definitional unfolding of `scaledLocalizationConst`. -/
theorem scaledLocalizationConst_def (c : ℝ) (d : ℕ) (σ : ℝ) (G : ℝ → ℝ) :
    scaledLocalizationConst c d σ G = localizationConst G (σ * Real.sqrt (c * d)) σ := rfl

/-- **Section 3.2 exact constant-profile formula**: for $G(s) = L$ ($L \ge 0$) and
$c, \sigma \ge 0$,
$$\mathcal{K}^{(c)}_{d, \sigma}(L) = \frac{c}{2} L d \sigma^2.$$ -/
theorem scaledLocalizationConst_const {L c σ : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c)
    (hσ : 0 ≤ σ) (d : ℕ) :
    scaledLocalizationConst c d σ (fun _ ↦ L) = c / 2 * L * d * σ ^ 2 := by
  rw [scaledLocalizationConst_def, localizationConst_def]
  have hsup : sSup ((fun s : ℝ ↦ averagedProfile (fun _ ↦ L) (σ * Real.sqrt (c * d)) s /
      (1 + σ * s)) '' Ici 0) = L := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨averagedProfile (fun _ ↦ L) (σ * Real.sqrt (c * d)) 0 / (1 + σ * 0),
        Set.mem_image_of_mem _ (show (0 : ℝ) ∈ Ici 0 from le_rfl)⟩ ?_
      rintro _ ⟨s, (hs : 0 ≤ s), rfl⟩
      dsimp only
      rw [averagedProfile_const hL (by positivity) hs]
      exact div_le_self hL (by linarith [mul_nonneg hσ hs])
    · have h0 : averagedProfile (fun _ ↦ L) (σ * Real.sqrt (c * d)) 0 / (1 + σ * 0) = L := by
        rw [averagedProfile_const hL (by positivity) le_rfl]; simp
      refine le_csSup ⟨L, ?_⟩ ⟨0, show (0 : ℝ) ∈ Ici 0 from le_rfl, h0⟩
      rintro _ ⟨s, (hs : 0 ≤ s), rfl⟩
      dsimp only
      rw [averagedProfile_const hL (by positivity) hs]
      exact div_le_self hL (by linarith [mul_nonneg hσ hs])
  rw [hsup, mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- **Section 3.2 bounded-curvature acceptance bound**: if $U$ is $L$-smooth ($L > 0$) on
$\mathbb{R}^d$ ($d \ge 2$) and $0 < \sigma \le (2 c_{d,\delta} L d)^{-1/2}$, then
$\underline{\alpha}_\sigma > \frac{1}{6}(1 - \delta)$. -/
theorem bounded_curvature_acceptance_bound {d : ℕ} (hd : 2 ≤ d) {L : ℝ} (hL : 0 < L)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsCurvatureForceSmooth (fun _ ↦ L) U)
    {δ σ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hσ0 : 0 < σ)
    (hσ_le : σ ≤ (2 * laurentMassartThreshold d δ * L * d) ^ (-(1 / 2 : ℝ))) :
    1 / 6 * (1 - δ) < rwmWorstCaseAccept U σ := by
  have hc := one_lt_laurentMassartThreshold hd hδ0 hδ1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hK : localizationConst (fun _ ↦ L)
      (σ * Real.sqrt (laurentMassartThreshold d δ * d)) σ ≤ 1 / 4 := by
    rw [← scaledLocalizationConst_def,
      scaledLocalizationConst_const hL.le (zero_lt_one.trans hc).le hσ0.le d]
    have hσ_sq : σ ^ 2 ≤ (2 * laurentMassartThreshold d δ * L * d)⁻¹ := by
      calc σ ^ 2 ≤ ((2 * laurentMassartThreshold d δ * L * d) ^ (-(1 / 2 : ℝ))) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_pos hσ0, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
              exact hσ_le)
        _ = ((2 * laurentMassartThreshold d δ * L * d) ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ) := by
            rw [← Real.rpow_natCast]; norm_num
        _ = (2 * laurentMassartThreshold d δ * L * d) ^ (-(1 / 2 : ℝ) * 2) := by
            rw [← Real.rpow_mul (by positivity)]
        _ = (2 * laurentMassartThreshold d δ * L * d) ^ (-1 : ℝ) := by norm_num
        _ = (2 * laurentMassartThreshold d δ * L * d)⁻¹ := Real.rpow_neg_one _
    calc laurentMassartThreshold d δ / 2 * L * d * σ ^ 2
        ≤ laurentMassartThreshold d δ / 2 * L * d *
            (2 * laurentMassartThreshold d δ * L * d)⁻¹ :=
          mul_le_mul_of_nonneg_left hσ_sq (by positivity)
      _ = 1 / 4 := by
          field_simp [hc.ne', hL.ne', hd_pos.ne']; ring
  have hacc := acceptance_gt_one_sixth_of_le_quarter hd (isCurvatureProfile_const hL.le) hU
    hδ0 hδ1 hσ0 hK
  exact hacc.1.trans_le hacc.2

/-! ### Power-law curvature profile (§3.3) -/

/-- Power-law curvature-force profile $G(s) = L_0 + L_\beta s^\beta$. -/
def powerProfile (L₀ Lβ β s : ℝ) : ℝ := L₀ + Lβ * s ^ β

theorem powerProfile_def (L₀ Lβ β s : ℝ) : powerProfile L₀ Lβ β s = L₀ + Lβ * s ^ β := rfl

theorem isCurvatureProfile_powerProfile {L₀ Lβ β : ℝ} (hL₀ : 0 ≤ L₀) (hLβ : 0 ≤ Lβ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    IsCurvatureProfile (powerProfile L₀ Lβ β) := by
  refine ⟨continuousOn_const.add (continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hβ0.le)),
    fun s hs t ht hst ↦ add_le_add_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs hst hβ0.le) hLβ) L₀,
    fun s hs ↦ add_nonneg hL₀ (mul_nonneg hLβ (Real.rpow_nonneg hs β)),
    L₀ + Lβ, Lβ, add_nonneg hL₀ hLβ, hLβ, fun s hs ↦ ?_⟩
  dsimp only [powerProfile]
  rcases le_total s 1 with hs1 | hs1
  · have : s ^ β ≤ 1 := Real.rpow_le_one hs hs1 hβ0.le
    nlinarith
  · have : s ^ β ≤ s ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1 hβ1
    rw [Real.rpow_one] at this
    nlinarith

/-- **Jensen envelope inequality (§3.3)**: for $0 < \beta < 1$, $L_0 \ge 0$, $L_\beta > 0$, and
$y \ge 0$, setting $D_\beta = 2^{1 - \beta} L_\beta$,
$$L_0 + L_\beta y^\beta \le D_\beta \Bigl((L_0 / L_\beta)^{1/\beta} + y\Bigr)^\beta.$$ -/
theorem powerProfile_le_jensen_envelope {L₀ Lβ β y : ℝ} (hL₀ : 0 ≤ L₀) (hLβ : 0 < Lβ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hy : 0 ≤ y) :
    powerProfile L₀ Lβ β y ≤
      (2 : ℝ) ^ (1 - β) * Lβ * ((L₀ / Lβ) ^ (1 / β) + y) ^ β := by
  let a : ℝ := (L₀ / Lβ) ^ (1 / β)
  have ha : 0 ≤ a := Real.rpow_nonneg (by positivity) _
  have ha_pow : a ^ β = L₀ / Lβ := by
    dsimp only [a]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', Real.rpow_one]
  have hconc := Real.concaveOn_rpow hβ0.le hβ1.le
  have hsec := hconc.2 (show a ∈ Ici 0 from ha) (show y ∈ Ici 0 from hy)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hsec
  have hhalf_eq : 1 / 2 * a + 1 / 2 * y = (a + y) / 2 := by ring
  rw [hhalf_eq, Real.div_rpow (by linarith) zero_le_two] at hsec
  have h2β : (2 : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two β).ne'
  have hmulβ := mul_le_mul_of_nonneg_left hsec (Real.rpow_nonneg zero_le_two β)
  rw [mul_div_cancel₀ _ h2β] at hmulβ
  have hstep : a ^ β + y ^ β ≤ (2 : ℝ) ^ (1 - β) * (a + y) ^ β := by
    have hmul2 := mul_le_mul_of_nonneg_left hmulβ (Real.rpow_nonneg zero_le_two (1 - β))
    have h2_comb : (2 : ℝ) ^ (1 - β) * ((2 : ℝ) ^ β * (1 / 2 * a ^ β + 1 / 2 * y ^ β)) =
        a ^ β + y ^ β := by
      rw [← mul_assoc, ← Real.rpow_add zero_lt_two, sub_add_cancel, Real.rpow_one]
      ring
    linarith
  dsimp only [powerProfile]
  calc L₀ + Lβ * y ^ β
      = Lβ * (a ^ β + y ^ β) := by rw [ha_pow]; field_simp [hLβ.ne']
    _ ≤ Lβ * ((2 : ℝ) ^ (1 - β) * (a + y) ^ β) := mul_le_mul_of_nonneg_left hstep hLβ.le
    _ = (2 : ℝ) ^ (1 - β) * Lβ * ((L₀ / Lβ) ^ (1 / β) + y) ^ β := by dsimp only [a]; ring

/-- **Scalar comparison flow bound for power-law profiles (§3.3)**: for $0 < \beta < 1$,
$L_0 \ge 0$, $L_\beta > 0$, setting $\gamma = \beta / (1 - \beta)$,
$D_\beta = 2^{1 - \beta} L_\beta$, and $C_\gamma = 2^{2 \max(\gamma - 1, 0)}$,
$$G(\Gamma_G(r, s)) \le D_\beta C_\gamma \Bigl(\frac{L_0}{L_\beta} + s^\beta +
  \bigl((1 - \beta) D_\beta r\bigr)^\gamma\Bigr).$$ -/
theorem powerProfile_comp_comparisonFlow_le {L₀ Lβ β r s : ℝ} (hL₀ : 0 ≤ L₀) (hLβ : 0 < Lβ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    powerProfile L₀ Lβ β (comparisonFlow (powerProfile L₀ Lβ β) r s) ≤
      ((2 : ℝ) ^ (1 - β) * Lβ) * (2 : ℝ) ^ (2 * max (β / (1 - β) - 1) 0) *
        (L₀ / Lβ + s ^ β + ((1 - β) * ((2 : ℝ) ^ (1 - β) * Lβ) * r) ^ (β / (1 - β))) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  let D : ℝ := (2 : ℝ) ^ (1 - β) * Lβ
  have hD : 0 < D := by positivity
  let a : ℝ := (L₀ / Lβ) ^ (1 / β)
  have ha : 0 ≤ a := Real.rpow_nonneg (by positivity) _
  let γ : ℝ := β / (1 - β)
  have hγ : 0 < γ := by positivity
  let Cγ : ℝ := (2 : ℝ) ^ max (γ - 1) 0
  have hG := isCurvatureProfile_powerProfile hL₀ hLβ.le hβ0 hβ1.le
  have hflow := comparisonFlow_le_rpow hG hβ0 hβ1 hD ha
    (fun u hu ↦ powerProfile_le_jensen_envelope hL₀ hLβ hβ0 hβ1 hu) hr hs
  have h1 : powerProfile L₀ Lβ β (comparisonFlow (powerProfile L₀ Lβ β) r s) ≤
      D * (a + comparisonFlow (powerProfile L₀ Lβ β) r s) ^ β :=
    powerProfile_le_jensen_envelope hL₀ hLβ hβ0 hβ1 (comparisonFlow_nonneg hG hr hs)
  have h2 : a + comparisonFlow (powerProfile L₀ Lβ β) r s ≤
      ((a + s) ^ (1 - β) + (1 - β) * D * r) ^ (1 / (1 - β)) := by linarith
  have h3 : (a + comparisonFlow (powerProfile L₀ Lβ β) r s) ^ β ≤
      ((a + s) ^ (1 - β) + (1 - β) * D * r) ^ γ := by
    calc (a + comparisonFlow (powerProfile L₀ Lβ β) r s) ^ β
        ≤ (((a + s) ^ (1 - β) + (1 - β) * D * r) ^ (1 / (1 - β))) ^ β :=
          Real.rpow_le_rpow (add_nonneg ha (comparisonFlow_nonneg hG hr hs)) h2 hβ0.le
      _ = ((a + s) ^ (1 - β) + (1 - β) * D * r) ^ (1 / (1 - β) * β) := by
          rw [← Real.rpow_mul (by positivity)]
      _ = ((a + s) ^ (1 - β) + (1 - β) * D * r) ^ γ := by
          dsimp only [γ]; congr 1; ring
  have hsub_1β : (a + s) ^ (1 - β) ≤ a ^ (1 - β) + s ^ (1 - β) :=
    Real.rpow_add_le_add_rpow ha hs h1β.le (by linarith)
  have h4 : ((a + s) ^ (1 - β) + (1 - β) * D * r) ^ γ ≤
      (a ^ (1 - β) + s ^ (1 - β) + (1 - β) * D * r) ^ γ :=
    Real.rpow_le_rpow (by positivity) (by linarith) hγ.le
  have hrpow_Cγ : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) ^ γ ≤ Cγ * (x ^ γ + y ^ γ) :=
    fun x y hx hy ↦ by
    rcases le_total γ 1 with hγ1 | hγ1
    · have hmax : max (γ - 1) 0 = 0 := max_eq_right (by linarith)
      have hC1 : Cγ = 1 := by dsimp only [Cγ]; rw [hmax, Real.rpow_zero]
      rw [hC1, one_mul]
      exact Real.rpow_add_le_add_rpow hx hy hγ.le hγ1
    · have hmax : max (γ - 1) 0 = γ - 1 := max_eq_left (by linarith)
      have hconv := convexOn_rpow hγ1
      have hsec := hconv.2 (show x ∈ Ici 0 from hx) (show y ∈ Ici 0 from hy)
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      simp only [smul_eq_mul] at hsec
      rw [show 1 / 2 * x + 1 / 2 * y = (x + y) / 2 by ring,
        Real.div_rpow (by linarith) zero_le_two] at hsec
      have h2γ : (2 : ℝ) ^ (γ - 1) * ((x + y) ^ γ / (2 : ℝ) ^ γ) = (x + y) ^ γ / 2 := by
        rw [Real.rpow_sub zero_lt_two, Real.rpow_one]
        have h2p : (2 : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two γ).ne'
        field_simp [h2p]
      have hmul := mul_le_mul_of_nonneg_left hsec (Real.rpow_nonneg zero_le_two (γ - 1))
      rw [h2γ] at hmul
      dsimp only [Cγ]; rw [hmax]
      linarith
  have h5 : (a ^ (1 - β) + s ^ (1 - β) + (1 - β) * D * r) ^ γ ≤
      Cγ * ((a ^ (1 - β) + s ^ (1 - β)) ^ γ + ((1 - β) * D * r) ^ γ) :=
    hrpow_Cγ _ _ (by positivity) (by positivity)
  have h6 : (a ^ (1 - β) + s ^ (1 - β)) ^ γ ≤
      Cγ * ((a ^ (1 - β)) ^ γ + (s ^ (1 - β)) ^ γ) :=
    hrpow_Cγ _ _ (by positivity) (by positivity)
  have hCγ_ge1 : 1 ≤ Cγ := Real.one_le_rpow one_le_two (le_max_right _ _)
  have ha_simp : (a ^ (1 - β)) ^ γ = L₀ / Lβ := by
    rw [← Real.rpow_mul ha]
    have hexp : (1 - β) * γ = β := by dsimp only [γ]; field_simp [h1β.ne']
    rw [hexp]
    dsimp only [a]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', Real.rpow_one]
  have hs_simp : (s ^ (1 - β)) ^ γ = s ^ β := by
    rw [← Real.rpow_mul hs]
    have hexp : (1 - β) * γ = β := by dsimp only [γ]; field_simp [h1β.ne']
    rw [hexp]
  have hcomb : (a + comparisonFlow (powerProfile L₀ Lβ β) r s) ^ β ≤
      Cγ ^ 2 * ((a ^ (1 - β)) ^ γ + (s ^ (1 - β)) ^ γ + ((1 - β) * D * r) ^ γ) := by
    have hstep1 : Cγ * ((a ^ (1 - β) + s ^ (1 - β)) ^ γ + ((1 - β) * D * r) ^ γ) ≤
        Cγ * (Cγ * ((a ^ (1 - β)) ^ γ + (s ^ (1 - β)) ^ γ) + ((1 - β) * D * r) ^ γ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hCγ_le_sq : Cγ ≤ Cγ ^ 2 := by
      calc Cγ = Cγ * 1 := (mul_one Cγ).symm
        _ ≤ Cγ * Cγ := mul_le_mul_of_nonneg_left hCγ_ge1 (by positivity)
        _ = Cγ ^ 2 := (sq Cγ).symm
    have hstep2 : Cγ * (Cγ * ((a ^ (1 - β)) ^ γ + (s ^ (1 - β)) ^ γ) + ((1 - β) * D * r) ^ γ) ≤
        Cγ ^ 2 * ((a ^ (1 - β)) ^ γ + (s ^ (1 - β)) ^ γ + ((1 - β) * D * r) ^ γ) := by
      calc Cγ * (Cγ * ((a ^ (1 - β)) ^ γ + (s ^ (1 - β)) ^ γ) + ((1 - β) * D * r) ^ γ)
          = Cγ ^ 2 * ((a ^ (1 - β)) ^ γ + (s ^ (1 - β)) ^ γ) + Cγ * ((1 - β) * D * r) ^ γ := by
            ring
        _ ≤ Cγ ^ 2 * ((a ^ (1 - β)) ^ γ + (s ^ (1 - β)) ^ γ) +
              Cγ ^ 2 * ((1 - β) * D * r) ^ γ := by gcongr
        _ = Cγ ^ 2 * ((a ^ (1 - β)) ^ γ + (s ^ (1 - β)) ^ γ + ((1 - β) * D * r) ^ γ) := by
            ring
    exact ((h3.trans h4).trans h5).trans (hstep1.trans hstep2)
  rw [ha_simp, hs_simp] at hcomb
  have hCγ_sq : Cγ ^ 2 = (2 : ℝ) ^ (2 * max (β / (1 - β) - 1) 0) := by
    dsimp only [Cγ, γ]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ max (β / (1 - β) - 1) 0) 2,
      ← Real.rpow_mul zero_le_two]
    congr 1; push_cast; ring
  calc powerProfile L₀ Lβ β (comparisonFlow (powerProfile L₀ Lβ β) r s)
      ≤ D * (a + comparisonFlow (powerProfile L₀ Lβ β) r s) ^ β := h1
    _ ≤ D * (Cγ ^ 2 * (L₀ / Lβ + s ^ β + ((1 - β) * D * r) ^ γ)) :=
        mul_le_mul_of_nonneg_left hcomb hD.le
    _ = ((2 : ℝ) ^ (1 - β) * Lβ) * (2 : ℝ) ^ (2 * max (β / (1 - β) - 1) 0) *
          (L₀ / Lβ + s ^ β + ((1 - β) * ((2 : ℝ) ^ (1 - β) * Lβ) * r) ^ (β / (1 - β))) := by
        rw [hCγ_sq]; dsimp only [D, γ]; ring

/-- Supremum constant $m_\beta := \sup_{u \ge 0} \frac{u^\beta}{1 + u} =
\beta^\beta (1 - \beta)^{1 - \beta}$ for $0 < \beta < 1$. -/
def powerSupConst (β : ℝ) : ℝ := β ^ β * (1 - β) ^ (1 - β)

theorem rpow_div_one_add_le_powerSupConst {β u : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hu : 0 ≤ u) :
    u ^ β / (1 + u) ≤ powerSupConst β := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hym := Real.geom_mean_le_arith_mean2_weighted hβ0.le h1β.le
    (show 0 ≤ u / β by positivity) (show 0 ≤ (1 - β)⁻¹ by positivity) (by ring)
  rw [Real.div_rpow hu hβ0.le, Real.inv_rpow h1β.le] at hym
  have hβ_pos : 0 < β ^ β := Real.rpow_pos_of_pos hβ0 β
  have h1β_pos : 0 < (1 - β) ^ (1 - β) := Real.rpow_pos_of_pos h1β (1 - β)
  have hcancel1 : β * (u / β) = u := mul_div_cancel₀ u hβ0.ne'
  have hcancel2 : (1 - β) * (1 - β)⁻¹ = 1 := mul_inv_cancel₀ h1β.ne'
  rw [hcancel1, hcancel2] at hym
  rw [div_le_iff₀ (by linarith)]
  dsimp only [powerSupConst]
  have hmul := mul_le_mul_of_nonneg_left hym (mul_pos hβ_pos h1β_pos).le
  have hlhs : β ^ β * (1 - β) ^ (1 - β) * (u ^ β / β ^ β * ((1 - β) ^ (1 - β))⁻¹) = u ^ β := by
    field_simp [hβ_pos.ne', h1β_pos.ne']
  linarith

/-- Explicit constant $C_{\beta, c}$ appearing in the scaled localization estimate for
$G(s) = L_0 + L_\beta s^\beta$. -/
def powerLocalizationConst (β c : ℝ) : ℝ :=
  let γ := β / (1 - β)
  let Cγ := (2 : ℝ) ^ (2 * max (γ - 1) 0)
  let A₀ := c / 2 * (2 : ℝ) ^ (1 - β) * Cγ
  max (max A₀ (A₀ * powerSupConst β))
    (c ^ (1 + γ / 2) / 2 * (2 : ℝ) ^ (1 - β) * Cγ *
      ((1 - β) * (2 : ℝ) ^ (1 - β)) ^ γ)

theorem powerLocalizationConst_pos {β c : ℝ} (hβ1 : β < 1) (hc : 0 < c) :
    0 < powerLocalizationConst β c := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  dsimp only [powerLocalizationConst]
  have hA₀ : 0 < c / 2 * (2 : ℝ) ^ (1 - β) * (2 : ℝ) ^ (2 * max (β / (1 - β) - 1) 0) := by
    positivity
  exact lt_of_lt_of_le (lt_of_lt_of_le hA₀ (le_max_left _ _)) (le_max_left _ _)

/-- **Section 3.3 scaled localization bound**: for $G(s) = L_0 + L_\beta s^\beta$
($0 < \beta < 1$, $L_0 \ge 0$, $L_\beta > 0$) and $c, \sigma > 0$, $d \ge 1$,
$$\mathcal{K}^{(c)}_{d, \sigma}(G) \le C_{\beta, c}
  \Bigl(L_0 d \sigma^2 + L_\beta d \sigma^{2 - \beta} +
  (L_\beta d \sigma^{2 - \beta})^{1/(1 - \beta)}\Bigr).$$ -/
theorem scaledLocalizationConst_powerProfile_le {L₀ Lβ β c σ : ℝ} (hL₀ : 0 ≤ L₀) (hLβ : 0 < Lβ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hσ : 0 < σ) {d : ℕ} (hd : 1 ≤ d) :
    scaledLocalizationConst c d σ (powerProfile L₀ Lβ β) ≤
      powerLocalizationConst β c *
        (L₀ * d * σ ^ 2 + Lβ * d * σ ^ (2 - β) +
          (Lβ * d * σ ^ (2 - β)) ^ (1 / (1 - β))) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  let r := σ * Real.sqrt (c * d)
  have hr : 0 ≤ r := by positivity
  let γ := β / (1 - β)
  let D := (2 : ℝ) ^ (1 - β) * Lβ
  let Cγ := (2 : ℝ) ^ (2 * max (γ - 1) 0)
  have hG := isCurvatureProfile_powerProfile hL₀ hLβ.le hβ0 hβ1.le
  let M := D * Cγ * (L₀ / Lβ + powerSupConst β * σ ^ (-β) + ((1 - β) * D * r) ^ γ)
  have hM : 0 ≤ M := by
    dsimp only [M, powerSupConst]; positivity
  have hpoint : ∀ s ≥ 0, averagedProfile (powerProfile L₀ Lβ β) r s / (1 + σ * s) ≤ M :=
    fun s hs ↦ by
    have h1 := (averagedProfile_le hG hr hs).trans
      (powerProfile_comp_comparisonFlow_le hL₀ hLβ hβ0 hβ1 hr hs)
    have hsup_s : s ^ β / (1 + σ * s) ≤ powerSupConst β * σ ^ (-β) := by
      have hss := rpow_div_one_add_le_powerSupConst hβ0 hβ1 (show 0 ≤ σ * s by positivity)
      rw [Real.mul_rpow hσ.le hs] at hss
      have hσβ_pos : 0 < σ ^ β := Real.rpow_pos_of_pos hσ β
      rw [div_le_iff₀ (by positivity)] at hss ⊢
      calc s ^ β
          = σ ^ (-β) * (σ ^ β * s ^ β) := by
            rw [← mul_assoc, ← Real.rpow_add hσ, neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ σ ^ (-β) * (powerSupConst β * (1 + σ * s)) :=
            mul_le_mul_of_nonneg_left hss (Real.rpow_nonneg hσ.le _)
        _ = powerSupConst β * σ ^ (-β) * (1 + σ * s) := by ring
    have h1_le : 1 ≤ 1 + σ * s := by linarith [mul_nonneg hσ.le hs]
    have hdiv1 : (L₀ / Lβ) / (1 + σ * s) ≤ L₀ / Lβ := div_le_self (by positivity) h1_le
    have hdiv3 : ((1 - β) * D * r) ^ γ / (1 + σ * s) ≤ ((1 - β) * D * r) ^ γ :=
      div_le_self (by positivity) h1_le
    dsimp only [M]
    calc averagedProfile (powerProfile L₀ Lβ β) r s / (1 + σ * s)
        ≤ (D * Cγ * (L₀ / Lβ + s ^ β + ((1 - β) * D * r) ^ γ)) / (1 + σ * s) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = D * Cγ * ((L₀ / Lβ) / (1 + σ * s) + s ^ β / (1 + σ * s) +
            ((1 - β) * D * r) ^ γ / (1 + σ * s)) := by ring
      _ ≤ D * Cγ * (L₀ / Lβ + powerSupConst β * σ ^ (-β) + ((1 - β) * D * r) ^ γ) := by
          gcongr
  have hloc := localizationConst_le_of_forall hpoint
  rw [scaledLocalizationConst]
  have hr_sq : r ^ 2 / 2 = c / 2 * d * σ ^ 2 := by
    dsimp only [r]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hterm1 : c / 2 * d * σ ^ 2 * (D * Cγ * (L₀ / Lβ)) =
      (c / 2 * (2 : ℝ) ^ (1 - β) * Cγ) * (L₀ * d * σ ^ 2) := by
    dsimp only [D]; field_simp [hLβ.ne']
  have hterm2 : c / 2 * d * σ ^ 2 * (D * Cγ * (powerSupConst β * σ ^ (-β))) =
      ((c / 2 * (2 : ℝ) ^ (1 - β) * Cγ) * powerSupConst β) * (Lβ * d * σ ^ (2 - β)) := by
    dsimp only [D]
    rw [Real.rpow_sub hσ, show σ ^ (2 : ℝ) = σ ^ 2 by norm_cast]
    have hσβ : σ ^ (-β) * σ ^ β = 1 := by
      rw [← Real.rpow_add hσ, neg_add_cancel, Real.rpow_zero]
    calc c / 2 * d * σ ^ 2 * ((2 : ℝ) ^ (1 - β) * Lβ * Cγ * (powerSupConst β * σ ^ (-β)))
        = ((c / 2 * (2 : ℝ) ^ (1 - β) * Cγ) * powerSupConst β) *
            (Lβ * d * (σ ^ 2 / σ ^ β)) * (σ ^ (-β) * σ ^ β) := by
          field_simp [(Real.rpow_pos_of_pos hσ β).ne']
      _ = ((c / 2 * (2 : ℝ) ^ (1 - β) * Cγ) * powerSupConst β) *
            (Lβ * d * (σ ^ 2 / σ ^ β)) := by rw [hσβ, mul_one]
  have hterm3 : c / 2 * d * σ ^ 2 * (D * Cγ * ((1 - β) * D * r) ^ γ) ≤
      (c ^ (1 + γ / 2) / 2 * (2 : ℝ) ^ (1 - β) * Cγ * ((1 - β) * (2 : ℝ) ^ (1 - β)) ^ γ) *
        (Lβ * d * σ ^ (2 - β)) ^ (1 / (1 - β)) := by
    have h1γ : 1 + γ = 1 / (1 - β) := by dsimp only [γ]; field_simp [h1β.ne']; ring
    have hr_rew : (1 - β) * D * r =
        ((1 - β) * (2 : ℝ) ^ (1 - β)) * c ^ (1 / 2 : ℝ) * (Lβ * d ^ (1 / 2 : ℝ) * σ) := by
      dsimp only [D, r]
      rw [Real.sqrt_eq_rpow, Real.mul_rpow hc.le hd_pos.le]
      ring
    rw [hr_rew, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hc.le,
      Real.mul_rpow (by positivity) hσ.le,
      Real.mul_rpow hLβ.le (by positivity),
      ← Real.rpow_mul hd_pos.le,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hσ.le _),
      Real.mul_rpow hLβ.le hd_pos.le,
      ← Real.rpow_mul hσ.le]
    have h_Lβ : Lβ * Lβ ^ γ = Lβ ^ (1 / (1 - β)) := by
      calc Lβ * Lβ ^ γ = Lβ ^ (1 : ℝ) * Lβ ^ γ := by rw [Real.rpow_one]
        _ = Lβ ^ (1 + γ) := (Real.rpow_add hLβ _ _).symm
        _ = Lβ ^ (1 / (1 - β)) := by rw [h1γ]
    have h_d : (d : ℝ) * (d : ℝ) ^ (1 / 2 * γ) ≤ (d : ℝ) ^ (1 / (1 - β)) := by
      calc (d : ℝ) * (d : ℝ) ^ (1 / 2 * γ)
          = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (1 / 2 * γ) := by rw [Real.rpow_one]
        _ = (d : ℝ) ^ (1 + 1 / 2 * γ) := (Real.rpow_add hd_pos _ _).symm
        _ ≤ (d : ℝ) ^ (1 / (1 - β)) := by
            refine Real.rpow_le_rpow_of_exponent_le hd_ge1 ?_
            rw [← h1γ]; linarith [show (0 : ℝ) < γ by positivity]
    have h_σ : σ ^ 2 * σ ^ γ = σ ^ ((2 - β) * (1 / (1 - β))) := by
      rw [← Real.rpow_natCast σ 2, ← Real.rpow_add hσ]
      congr 1; dsimp only [γ]; field_simp [h1β.ne']; ring
    have h_c : c * c ^ (1 / 2 * γ) = c ^ (1 + γ / 2) := by
      calc c * c ^ (1 / 2 * γ)
          = c ^ (1 : ℝ) * c ^ (1 / 2 * γ) := by rw [Real.rpow_one]
        _ = c ^ (1 + 1 / 2 * γ) := (Real.rpow_add hc _ _).symm
        _ = c ^ (1 + γ / 2) := by congr 1; ring
    dsimp only [D]
    calc c / 2 * d * σ ^ 2 * ((2 : ℝ) ^ (1 - β) * Lβ * Cγ *
          (((1 - β) * (2 : ℝ) ^ (1 - β)) ^ γ * c ^ (1 / 2 * γ) *
            (Lβ ^ γ * (d : ℝ) ^ (1 / 2 * γ) * σ ^ γ)))
        = ((c * c ^ (1 / 2 * γ)) / 2 * (2 : ℝ) ^ (1 - β) * Cγ *
            ((1 - β) * (2 : ℝ) ^ (1 - β)) ^ γ) *
            ((Lβ * Lβ ^ γ) * ((d : ℝ) * (d : ℝ) ^ (1 / 2 * γ)) * (σ ^ 2 * σ ^ γ)) := by ring
      _ ≤ (c ^ (1 + γ / 2) / 2 * (2 : ℝ) ^ (1 - β) * Cγ *
            ((1 - β) * (2 : ℝ) ^ (1 - β)) ^ γ) *
            (Lβ ^ (1 / (1 - β)) * (d : ℝ) ^ (1 / (1 - β)) *
              σ ^ ((2 - β) * (1 / (1 - β)))) := by
          rw [h_c, h_Lβ, h_σ]
          gcongr
  have hC1 : c / 2 * (2 : ℝ) ^ (1 - β) * Cγ ≤ powerLocalizationConst β c :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : (c / 2 * (2 : ℝ) ^ (1 - β) * Cγ) * powerSupConst β ≤ powerLocalizationConst β c :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hC3 : c ^ (1 + γ / 2) / 2 * (2 : ℝ) ^ (1 - β) * Cγ *
      ((1 - β) * (2 : ℝ) ^ (1 - β)) ^ γ ≤ powerLocalizationConst β c :=
    le_max_right _ _
  calc localizationConst (powerProfile L₀ Lβ β) r σ
      ≤ r ^ 2 / 2 * M := hloc
    _ = (c / 2 * d * σ ^ 2 * (D * Cγ * (L₀ / Lβ))) +
          (c / 2 * d * σ ^ 2 * (D * Cγ * (powerSupConst β * σ ^ (-β)))) +
          (c / 2 * d * σ ^ 2 * (D * Cγ * ((1 - β) * D * r) ^ γ)) := by
        rw [hr_sq]; dsimp only [M]; ring
    _ ≤ powerLocalizationConst β c * (L₀ * d * σ ^ 2) +
          powerLocalizationConst β c * (Lβ * d * σ ^ (2 - β)) +
          powerLocalizationConst β c * (Lβ * d * σ ^ (2 - β)) ^ (1 / (1 - β)) := by
        rw [hterm1, hterm2]
        have h1' : (c / 2 * (2 : ℝ) ^ (1 - β) * Cγ) * (L₀ * d * σ ^ 2) ≤
            powerLocalizationConst β c * (L₀ * d * σ ^ 2) := by gcongr
        have h2' : ((c / 2 * (2 : ℝ) ^ (1 - β) * Cγ) * powerSupConst β) *
            (Lβ * d * σ ^ (2 - β)) ≤ powerLocalizationConst β c * (Lβ * d * σ ^ (2 - β)) := by
          gcongr
        have h3' : c / 2 * d * σ ^ 2 * (D * Cγ * ((1 - β) * D * r) ^ γ) ≤
            powerLocalizationConst β c * (Lβ * d * σ ^ (2 - β)) ^ (1 / (1 - β)) := by
          refine hterm3.trans ?_; gcongr
        linarith
    _ = powerLocalizationConst β c *
          (L₀ * d * σ ^ 2 + Lβ * d * σ ^ (2 - β) +
            (Lβ * d * σ ^ (2 - β)) ^ (1 / (1 - β))) := by ring

/-- Explicit step-size prefactor $\eta(\beta, c) > 0$ for power-law curvature profiles. -/
def powerStepPrefactor (β c : ℝ) : ℝ :=
  let C := powerLocalizationConst β c
  min (min ((12 * C) ^ (-(1 / 2 : ℝ))) ((12 * C) ^ (-(1 / (2 - β)))))
    ((12 * C) ^ (-((1 - β) / (2 - β))))

theorem powerStepPrefactor_pos {β c : ℝ} (hβ1 : β < 1) (hc : 0 < c) :
    0 < powerStepPrefactor β c := by
  have hC := powerLocalizationConst_pos hβ1 hc
  dsimp only [powerStepPrefactor]
  exact lt_min (lt_min (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (by positivity) _)) (Real.rpow_pos_of_pos (by positivity) _)

private lemma power_prefactor_terms_le_inv_twelve {Lβ β C σ d_r : ℝ} (hLβ : 0 < Lβ)
    (hβ1 : β < 1) (hC : 0 < C) (hd_pos : 0 < d_r) (hσ : 0 < σ)
    (hσ_le2 : σ ≤ (12 * C) ^ (-(1 / (2 - β))) * (Lβ * d_r) ^ (-(1 / (2 - β))))
    (hσ_le3 : σ ≤ (12 * C) ^ (-((1 - β) / (2 - β))) * (Lβ * d_r) ^ (-(1 / (2 - β)))) :
    Lβ * d_r * σ ^ (2 - β) ≤ (12 * C)⁻¹ ∧
      (Lβ * d_r * σ ^ (2 - β)) ^ (1 / (1 - β)) ≤ (12 * C)⁻¹ := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have h2β : 0 < 2 - β := by linarith
  have ht2 : Lβ * d_r * σ ^ (2 - β) ≤ (12 * C)⁻¹ := by
    have hrp : σ ^ (2 - β) ≤ (12 * C)⁻¹ * (Lβ * d_r)⁻¹ := by
      calc σ ^ (2 - β)
          ≤ ((12 * C) ^ (-(1 / (2 - β))) * (Lβ * d_r) ^ (-(1 / (2 - β)))) ^ (2 - β) :=
            Real.rpow_le_rpow hσ.le hσ_le2 h2β.le
        _ = ((12 * C) ^ (-(1 / (2 - β)))) ^ (2 - β) *
              ((Lβ * d_r) ^ (-(1 / (2 - β)))) ^ (2 - β) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (12 * C)⁻¹ * (Lβ * d_r)⁻¹ := by
            rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
              show -(1 / (2 - β)) * (2 - β) = -1 by field_simp [h2β.ne'], Real.rpow_neg_one,
              Real.rpow_neg_one]
    calc Lβ * d_r * σ ^ (2 - β) ≤ Lβ * d_r * ((12 * C)⁻¹ * (Lβ * d_r)⁻¹) :=
          mul_le_mul_of_nonneg_left hrp (by positivity)
      _ = (12 * C)⁻¹ := by field_simp [hLβ.ne', hd_pos.ne']
  have ht3 : (Lβ * d_r * σ ^ (2 - β)) ^ (1 / (1 - β)) ≤ (12 * C)⁻¹ := by
    have hrp : σ ^ (2 - β) ≤ (12 * C) ^ (-(1 - β)) * (Lβ * d_r)⁻¹ := by
      calc σ ^ (2 - β)
          ≤ ((12 * C) ^ (-((1 - β) / (2 - β))) * (Lβ * d_r) ^ (-(1 / (2 - β)))) ^ (2 - β) :=
            Real.rpow_le_rpow hσ.le hσ_le3 h2β.le
        _ = ((12 * C) ^ (-((1 - β) / (2 - β)))) ^ (2 - β) *
              ((Lβ * d_r) ^ (-(1 / (2 - β)))) ^ (2 - β) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (12 * C) ^ (-(1 - β)) * (Lβ * d_r)⁻¹ := by
            rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
              show -((1 - β) / (2 - β)) * (2 - β) = -(1 - β) by field_simp [h2β.ne'],
              show -(1 / (2 - β)) * (2 - β) = -1 by field_simp [h2β.ne'], Real.rpow_neg_one]
    have hinner : Lβ * d_r * σ ^ (2 - β) ≤ (12 * C) ^ (-(1 - β)) := by
      calc Lβ * d_r * σ ^ (2 - β) ≤ Lβ * d_r * ((12 * C) ^ (-(1 - β)) * (Lβ * d_r)⁻¹) :=
            mul_le_mul_of_nonneg_left hrp (by positivity)
        _ = (12 * C) ^ (-(1 - β)) := by field_simp [hLβ.ne', hd_pos.ne']
    calc (Lβ * d_r * σ ^ (2 - β)) ^ (1 / (1 - β))
        ≤ ((12 * C) ^ (-(1 - β))) ^ (1 / (1 - β)) :=
          Real.rpow_le_rpow (by positivity) hinner (by positivity)
      _ = (12 * C) ^ (-(1 - β) * (1 / (1 - β))) := by
          rw [← Real.rpow_mul (by positivity)]
      _ = (12 * C)⁻¹ := by
          rw [show -(1 - β) * (1 / (1 - β)) = -1 by field_simp [h1β.ne'], Real.rpow_neg_one]
  exact ⟨ht2, ht3⟩

/-- **Section 3.3 step-size sufficiency ($L_0 > 0, L_\beta > 0$)**: taking
$\sigma = \eta(\beta, c) \min\{(L_0 d)^{-1/2}, (L_\beta d)^{-1/(2-\beta)}\}$ guarantees
$\mathcal{K}^{(c)}_{d, \sigma}(G) \le 1/4$. -/
theorem scaledLocalizationConst_powerProfile_le_quarter {L₀ Lβ β c : ℝ} (hL₀ : 0 < L₀)
    (hLβ : 0 < Lβ) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) {d : ℕ} (hd : 1 ≤ d) :
    scaledLocalizationConst c d
      (powerStepPrefactor β c * min ((L₀ * d) ^ (-(1 / 2 : ℝ))) ((Lβ * d) ^ (-(1 / (2 - β)))))
      (powerProfile L₀ Lβ β) ≤ 1 / 4 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let C := powerLocalizationConst β c
  have hC : 0 < C := powerLocalizationConst_pos hβ1 hc
  let η := powerStepPrefactor β c
  have hη : 0 < η := powerStepPrefactor_pos hβ1 hc
  let σ := η * min ((L₀ * d) ^ (-(1 / 2 : ℝ))) ((Lβ * d) ^ (-(1 / (2 - β))))
  have hσ : 0 < σ := mul_pos hη (lt_min (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (by positivity) _))
  have hη1 : η ≤ (12 * C) ^ (-(1 / 2 : ℝ)) := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ (12 * C) ^ (-(1 / (2 - β))) := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ (12 * C) ^ (-((1 - β) / (2 - β))) := min_le_right _ _
  have hσ_le1 : σ ≤ (12 * C) ^ (-(1 / 2 : ℝ)) * (L₀ * d) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul hη1 (min_le_left _ _) (by positivity) (by positivity)
  have hσ_le2 : σ ≤ (12 * C) ^ (-(1 / (2 - β))) * (Lβ * d) ^ (-(1 / (2 - β))) :=
    mul_le_mul hη2 (min_le_right _ _) (by positivity) (by positivity)
  have hσ_le3 : σ ≤ (12 * C) ^ (-((1 - β) / (2 - β))) * (Lβ * d) ^ (-(1 / (2 - β))) :=
    mul_le_mul hη3 (min_le_right _ _) (by positivity) (by positivity)
  have ht1 : L₀ * d * σ ^ 2 ≤ (12 * C)⁻¹ := by
    have hsq : σ ^ 2 ≤ (12 * C)⁻¹ * (L₀ * d)⁻¹ := by
      calc σ ^ 2 ≤ ((12 * C) ^ (-(1 / 2 : ℝ)) * (L₀ * d) ^ (-(1 / 2 : ℝ))) ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_pos hσ, abs_of_nonneg (by positivity)]; exact hσ_le1)
        _ = ((12 * C) ^ (-(1 / 2 : ℝ))) ^ 2 * ((L₀ * d) ^ (-(1 / 2 : ℝ))) ^ 2 := mul_pow _ _ _
        _ = (12 * C)⁻¹ * (L₀ * d)⁻¹ := by
            rw [← Real.rpow_natCast ((12 * C) ^ (-(1 / 2 : ℝ))) 2,
              ← Real.rpow_natCast ((L₀ * d) ^ (-(1 / 2 : ℝ))) 2,
              ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
            norm_num [Real.rpow_neg_one]
    calc L₀ * d * σ ^ 2 ≤ L₀ * d * ((12 * C)⁻¹ * (L₀ * d)⁻¹) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (12 * C)⁻¹ := by field_simp [hL₀.ne', hd_pos.ne']
  obtain ⟨ht2, ht3⟩ :=
    power_prefactor_terms_le_inv_twelve hLβ hβ1 hC hd_pos hσ hσ_le2 hσ_le3
  have hbound := scaledLocalizationConst_powerProfile_le hL₀.le hLβ hβ0 hβ1 hc hσ hd
  calc scaledLocalizationConst c d σ (powerProfile L₀ Lβ β)
      ≤ C * ((12 * C)⁻¹ + (12 * C)⁻¹ + (12 * C)⁻¹) := by
        dsimp only [C]; nlinarith
    _ = 1 / 4 := by field_simp [hC.ne']; ring

/-- **Section 3.3 uniform acceptance bound for $(L_0, L_\beta, \beta)$-smooth potentials**:
for $d \ge 2$, $L_0, L_\beta > 0$, $\beta \in (0, 1)$, $\delta \in (0, 1)$, and
$0 < \eta \le \eta(\beta, c_{d,\delta})$, the step size
$\sigma = \eta \min\{(L_0 d)^{-1/2}, (L_\beta d)^{-1/(2-\beta)}\}$ yields
$\underline{\alpha}_\sigma > \frac{1}{6}(1 - \delta)$. -/
theorem powerProfile_acceptance_bound {d : ℕ} (hd : 2 ≤ d) {L₀ Lβ β δ η : ℝ}
    (hL₀ : 0 < L₀) (hLβ : 0 < Lβ) (hβ0 : 0 < β) (hβ1 : β < 1)
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : IsCurvatureForceSmooth (powerProfile L₀ Lβ β) U)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη0 : 0 < η) (hη : η ≤ powerStepPrefactor β (laurentMassartThreshold d δ)) :
    let σ := η * min ((L₀ * d) ^ (-(1 / 2 : ℝ))) ((Lβ * d) ^ (-(1 / (2 - β))))
    1 / 6 * (1 - δ) < rwmWorstCaseAccept U σ := by
  intro σ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hc := one_lt_laurentMassartThreshold hd hδ0 hδ1
  let c := laurentMassartThreshold d δ
  have hc_pos : 0 < c := zero_lt_one.trans hc
  let σ_max := powerStepPrefactor β c *
    min ((L₀ * d) ^ (-(1 / 2 : ℝ))) ((Lβ * d) ^ (-(1 / (2 - β))))
  have hσ_pos : 0 < σ := by
    dsimp only [σ]
    exact mul_pos hη0 (lt_min (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_pos_of_pos (by positivity) _))
  have hσ_le : σ ≤ σ_max :=
    mul_le_mul_of_nonneg_right hη (le_min (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (by positivity) _))
  have hK_le : scaledLocalizationConst c d σ (powerProfile L₀ Lβ β) ≤ 1 / 4 := by
    have hK1 := scaledLocalizationConst_powerProfile_le hL₀.le hLβ hβ0 hβ1 hc_pos hσ_pos
      (by omega : 1 ≤ d)
    have hC_nn : 0 ≤ powerLocalizationConst β c := (powerLocalizationConst_pos hβ1 hc_pos).le
    have h1β : 0 < 1 - β := sub_pos.mpr hβ1
    have h2β : 0 < 2 - β := by linarith
    have hmono1 : L₀ * d * σ ^ 2 ≤ L₀ * d * σ_max ^ 2 := by gcongr
    have hmono2 : Lβ * d * σ ^ (2 - β) ≤ Lβ * d * σ_max ^ (2 - β) := by gcongr
    have hmono3 : (Lβ * d * σ ^ (2 - β)) ^ (1 / (1 - β)) ≤
        (Lβ * d * σ_max ^ (2 - β)) ^ (1 / (1 - β)) := by gcongr
    have hsum_le : powerLocalizationConst β c *
        (L₀ * d * σ_max ^ 2 + Lβ * d * σ_max ^ (2 - β) +
          (Lβ * d * σ_max ^ (2 - β)) ^ (1 / (1 - β))) ≤ 1 / 4 := by
      let C := powerLocalizationConst β c
      have hC : 0 < C := powerLocalizationConst_pos hβ1 hc_pos
      let η_max := powerStepPrefactor β c
      have hη_max : 0 < η_max := powerStepPrefactor_pos hβ1 hc_pos
      have hσ_max_pos : 0 < σ_max := mul_pos hη_max (lt_min (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_pos_of_pos (by positivity) _))
      have hη1 : η_max ≤ (12 * C) ^ (-(1 / 2 : ℝ)) := (min_le_left _ _).trans (min_le_left _ _)
      have hη2 : η_max ≤ (12 * C) ^ (-(1 / (2 - β))) := (min_le_left _ _).trans (min_le_right _ _)
      have hη3 : η_max ≤ (12 * C) ^ (-((1 - β) / (2 - β))) := min_le_right _ _
      have hσ_le1 : σ_max ≤ (12 * C) ^ (-(1 / 2 : ℝ)) * (L₀ * d) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul hη1 (min_le_left _ _) (by positivity) (by positivity)
      have hσ_le2 : σ_max ≤ (12 * C) ^ (-(1 / (2 - β))) * (Lβ * d) ^ (-(1 / (2 - β))) :=
        mul_le_mul hη2 (min_le_right _ _) (by positivity) (by positivity)
      have hσ_le3 : σ_max ≤ (12 * C) ^ (-((1 - β) / (2 - β))) * (Lβ * d) ^ (-(1 / (2 - β))) :=
        mul_le_mul hη3 (min_le_right _ _) (by positivity) (by positivity)
      have ht1 : L₀ * d * σ_max ^ 2 ≤ (12 * C)⁻¹ := by
        have hsq : σ_max ^ 2 ≤ (12 * C)⁻¹ * (L₀ * d)⁻¹ := by
          calc σ_max ^ 2 ≤ ((12 * C) ^ (-(1 / 2 : ℝ)) * (L₀ * d) ^ (-(1 / 2 : ℝ))) ^ 2 :=
                sq_le_sq.mpr (by
                  rw [abs_of_pos hσ_max_pos, abs_of_nonneg (by positivity)]; exact hσ_le1)
            _ = ((12 * C) ^ (-(1 / 2 : ℝ))) ^ 2 * ((L₀ * d) ^ (-(1 / 2 : ℝ))) ^ 2 := mul_pow _ _ _
            _ = (12 * C)⁻¹ * (L₀ * d)⁻¹ := by
                rw [← Real.rpow_natCast ((12 * C) ^ (-(1 / 2 : ℝ))) 2,
                  ← Real.rpow_natCast ((L₀ * d) ^ (-(1 / 2 : ℝ))) 2,
                  ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
                norm_num [Real.rpow_neg_one]
        calc L₀ * d * σ_max ^ 2 ≤ L₀ * d * ((12 * C)⁻¹ * (L₀ * d)⁻¹) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (12 * C)⁻¹ := by field_simp [hL₀.ne', hd_pos.ne']
      obtain ⟨ht2, ht3⟩ :=
        power_prefactor_terms_le_inv_twelve hLβ hβ1 hC hd_pos hσ_max_pos hσ_le2 hσ_le3
      calc C * (L₀ * d * σ_max ^ 2 + Lβ * d * σ_max ^ (2 - β) +
              (Lβ * d * σ_max ^ (2 - β)) ^ (1 / (1 - β)))
          ≤ C * ((12 * C)⁻¹ + (12 * C)⁻¹ + (12 * C)⁻¹) := by nlinarith
        _ = 1 / 4 := by field_simp [hC.ne']; ring
    calc scaledLocalizationConst c d σ (powerProfile L₀ Lβ β)
        ≤ powerLocalizationConst β c *
            (L₀ * d * σ ^ 2 + Lβ * d * σ ^ (2 - β) +
              (Lβ * d * σ ^ (2 - β)) ^ (1 / (1 - β))) := hK1
      _ ≤ powerLocalizationConst β c *
            (L₀ * d * σ_max ^ 2 + Lβ * d * σ_max ^ (2 - β) +
              (Lβ * d * σ_max ^ (2 - β)) ^ (1 / (1 - β))) := by gcongr
      _ ≤ 1 / 4 := hsum_le
  have hacc := acceptance_gt_one_sixth_of_le_quarter hd
    (isCurvatureProfile_powerProfile hL₀.le hLβ.le hβ0 hβ1.le) hU hδ0 hδ1 hσ_pos hK_le
  exact hacc.1.trans_le hacc.2

/-- **Section 3.3 step-size sufficiency ($L_0 = 0, L_\beta > 0$)**: taking
$\sigma = \eta(\beta, c) (L_\beta d)^{-1/(2-\beta)}$ guarantees
$\mathcal{K}^{(c)}_{d, \sigma}(G) \le 1/4$. -/
theorem scaledLocalizationConst_powerProfile_zero_le_quarter {Lβ β c : ℝ} (hLβ : 0 < Lβ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) {d : ℕ} (hd : 1 ≤ d) :
    scaledLocalizationConst c d
      (powerStepPrefactor β c * (Lβ * d) ^ (-(1 / (2 - β))))
      (powerProfile 0 Lβ β) ≤ 1 / 4 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let C := powerLocalizationConst β c
  have hC : 0 < C := powerLocalizationConst_pos hβ1 hc
  let η := powerStepPrefactor β c
  have hη : 0 < η := powerStepPrefactor_pos hβ1 hc
  let σ := η * (Lβ * d) ^ (-(1 / (2 - β)))
  have hσ : 0 < σ := mul_pos hη (Real.rpow_pos_of_pos (by positivity) _)
  have hη2 : η ≤ (12 * C) ^ (-(1 / (2 - β))) := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ (12 * C) ^ (-((1 - β) / (2 - β))) := min_le_right _ _
  have hσ_le2 : σ ≤ (12 * C) ^ (-(1 / (2 - β))) * (Lβ * d) ^ (-(1 / (2 - β))) :=
    mul_le_mul_of_nonneg_right hη2 (Real.rpow_nonneg (by positivity) _)
  have hσ_le3 : σ ≤ (12 * C) ^ (-((1 - β) / (2 - β))) * (Lβ * d) ^ (-(1 / (2 - β))) :=
    mul_le_mul_of_nonneg_right hη3 (Real.rpow_nonneg (by positivity) _)
  obtain ⟨ht2, ht3⟩ :=
    power_prefactor_terms_le_inv_twelve hLβ hβ1 hC hd_pos hσ hσ_le2 hσ_le3
  have hbound := scaledLocalizationConst_powerProfile_le le_rfl hLβ hβ0 hβ1 hc hσ hd
  simp only [zero_mul] at hbound
  calc scaledLocalizationConst c d σ (powerProfile 0 Lβ β)
      ≤ C * (0 + (12 * C)⁻¹ + (12 * C)⁻¹) := by dsimp only [C]; nlinarith
    _ ≤ 1 / 4 := by
        have h1 : C * (0 + (12 * C)⁻¹ + (12 * C)⁻¹) = 1 / 6 := by field_simp [hC.ne']; ring
        linarith

/-! ### Example 9: Radial power potential $U_p(x) = p^{-1} \|x\|^p$ ($p > 2$) & sharpness -/

/-- Radial power potential $U_p(x) := p^{-1} \|x\|^p$ on a real Hilbert space $E$. -/
def radialPowerPotential {E : Type*} [NormedAddCommGroup E] (p : ℝ) (x : E) : ℝ :=
  p⁻¹ * ‖x‖ ^ p

theorem radialPowerPotential_def {E : Type*} [NormedAddCommGroup E] (p : ℝ) (x : E) :
    radialPowerPotential p x = p⁻¹ * ‖x‖ ^ p := rfl

/-- Fréchet derivative of `radialPowerPotential p` at $x \in E$ for $p > 2$:
$D U_p(x)(v) = \|x\|^{p - 2} \langle x, v \rangle$. -/
theorem hasFDerivAt_radialPowerPotential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℝ} (hp : 2 < p) (x : E) :
    HasFDerivAt (radialPowerPotential p) (‖x‖ ^ (p - 2) • innerSL ℝ x) x := by
  have hp0 : 0 < p := by linarith
  refine ((hasFDerivAt_norm_rpow x (by linarith : 1 < p)).const_mul p⁻¹).congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp [hp0.ne']

/-- Gradient of `radialPowerPotential p`: $\nabla U_p(x) = \|x\|^{p - 2} x$ for $p > 2$. -/
theorem gradient_radialPowerPotential {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {p : ℝ} (hp : 2 < p) (x : E) :
    gradient (radialPowerPotential p) x = ‖x‖ ^ (p - 2) • x := by
  dsimp only [gradient]
  rw [(hasFDerivAt_radialPowerPotential hp x).fderiv, map_smul]
  congr 1
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]

/-- Second Fréchet derivative of `radialPowerPotential p` at $x \in E$ for $p > 2$:
$D^2 U_p(x)(h, v) = \|x\|^{p - 2} \langle h, v \rangle +
  (p - 2) \|x\|^{p - 4} \langle x, h \rangle \langle x, v \rangle$
for $x \ne 0$, and $0$ at $x = 0$. -/
def radialPowerHessian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) (x : E) : E →L[ℝ] (E →L[ℝ] ℝ) := by
  classical
  let I₂ : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  exact if x = 0 then 0
  else
    ‖x‖ ^ (p - 2) • I₂ +
      ((p - 2) * ‖x‖ ^ (p - 4)) • ((innerSL ℝ x).smulRight (innerSL ℝ x))

theorem norm_radialPowerHessian_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℝ} (hp : 2 < p) (x : E) :
    ‖radialPowerHessian p x‖ ≤ (p - 1) * ‖x‖ ^ (p - 2) := by
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  dsimp only [radialPowerHessian]
  split_ifs with hx
  · simp [hx, Real.zero_rpow hp2.ne']
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hp1.le (Real.rpow_nonneg hx_pos.le _))
      fun h ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg hp1.le (Real.rpow_nonneg hx_pos.le _)) (norm_nonneg h)) fun v ↦ ?_
    simp only [add_apply, smul_apply, innerSL_apply_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    have h1 : |⟪h, v⟫| ≤ ‖h‖ * ‖v‖ := abs_real_inner_le_norm h v
    have h2 : |⟪x, h⟫| ≤ ‖x‖ * ‖h‖ := abs_real_inner_le_norm x h
    have h3 : |⟪x, v⟫| ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
    have hpow_eq : ‖x‖ ^ (p - 4) * (‖x‖ * ‖x‖) = ‖x‖ ^ (p - 2) := by
      calc ‖x‖ ^ (p - 4) * (‖x‖ * ‖x‖)
          = ‖x‖ ^ (p - 4) * (‖x‖ ^ (1 : ℝ) * ‖x‖ ^ (1 : ℝ)) := by rw [Real.rpow_one]
        _ = ‖x‖ ^ (p - 4 + 1 + 1) := by
            rw [← mul_assoc, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
        _ = ‖x‖ ^ (p - 2) := by congr 1; ring
    calc |‖x‖ ^ (p - 2) * ⟪h, v⟫ + (p - 2) * ‖x‖ ^ (p - 4) * (⟪x, h⟫ * ⟪x, v⟫)|
        ≤ |‖x‖ ^ (p - 2) * ⟪h, v⟫| + |(p - 2) * ‖x‖ ^ (p - 4) * (⟪x, h⟫ * ⟪x, v⟫)| :=
          abs_add_le _ _
      _ = ‖x‖ ^ (p - 2) * |⟪h, v⟫| + (p - 2) * ‖x‖ ^ (p - 4) * (|⟪x, h⟫| * |⟪x, v⟫|) := by
          simp only [abs_mul,
            abs_of_nonneg (Real.rpow_nonneg hx_pos.le (p - 2)),
            abs_of_nonneg hp2.le,
            abs_of_nonneg (Real.rpow_nonneg hx_pos.le (p - 4))]
      _ ≤ ‖x‖ ^ (p - 2) * (‖h‖ * ‖v‖) +
            (p - 2) * ‖x‖ ^ (p - 4) * ((‖x‖ * ‖h‖) * (‖x‖ * ‖v‖)) := by
          gcongr
      _ = (‖x‖ ^ (p - 2) + (p - 2) * (‖x‖ ^ (p - 4) * (‖x‖ * ‖x‖))) * ‖h‖ * ‖v‖ := by ring
      _ = (p - 1) * ‖x‖ ^ (p - 2) * ‖h‖ * ‖v‖ := by rw [hpow_eq]; ring

theorem hasFDerivAt_fderiv_radialPowerPotential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℝ} (hp : 2 < p) (x : E) :
    HasFDerivAt (fun y : E ↦ ‖y‖ ^ (p - 2) • innerSL ℝ y) (radialPowerHessian p x) x := by
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : radialPowerHessian p (0 : E) = 0 := by simp [radialPowerHessian]
    rw [h0, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : E)
      (Real.rpow_pos_of_pos hc (1 / (p - 2)))] with h hh
    rw [mem_ball_zero_iff] at hh
    simp only [zero_add, norm_zero, Real.zero_rpow hp2.ne', zero_smul, sub_zero, zero_apply]
    have hpow_le : ‖h‖ ^ (p - 2) ≤ c := by
      calc ‖h‖ ^ (p - 2)
          ≤ (c ^ (1 / (p - 2))) ^ (p - 2) := Real.rpow_le_rpow (norm_nonneg h) hh.le hp2.le
        _ = c ^ (1 / (p - 2) * (p - 2)) := by rw [← Real.rpow_mul hc.le]
        _ = c := by rw [one_div_mul_cancel hp2.ne', Real.rpow_one]
    have hinner_norm : ‖innerSL ℝ h‖ ≤ ‖h‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg h) fun v ↦ by
        simpa [innerSL_apply_apply] using abs_real_inner_le_norm h v
    calc ‖‖h‖ ^ (p - 2) • innerSL ℝ h‖
        = ‖h‖ ^ (p - 2) * ‖innerSL ℝ h‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
      _ ≤ ‖h‖ ^ (p - 2) * ‖h‖ :=
          mul_le_mul_of_nonneg_left hinner_norm (Real.rpow_nonneg (norm_nonneg h) _)
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hpow_le (norm_nonneg h)
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hsq : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
      have h2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
      rw [← h2, Nat.cast_smul_eq_nsmul]
      exact (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have hcoeff : HasFDerivAt (fun y : E ↦ ‖y‖ ^ (p - 2))
        (((p - 2) * ‖x‖ ^ (p - 4)) • innerSL ℝ x) x := by
      have hp_raw := hsq.rpow_const (p := (p - 2) / 2) (Or.inl (sq_pos_of_pos hx_pos).ne')
      have heq_c : (fun y : E ↦ (‖y‖ ^ 2) ^ ((p - 2) / 2)) = fun y : E ↦ ‖y‖ ^ (p - 2) := by
        funext y
        rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]
        congr 1; push_cast; ring
      rw [heq_c] at hp_raw
      refine hp_raw.congr_fderiv ?_
      ext h
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
      have hexp : (2 : ℕ) * ((p - 2) / 2 - 1) = p - 4 := by push_cast; ring
      rw [hexp]; ring
    have hlin : HasFDerivAt (fun y : E ↦ innerSL ℝ y) (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) x :=
      (innerSL ℝ).hasFDerivAt
    have hprod := hcoeff.smul hlin
    refine hprod.congr_fderiv ?_
    simp only [radialPowerHessian, hx, ↓reduceIte]
    ext h v
    simp only [add_apply, smul_apply, innerSL_apply_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring

theorem continuous_radialPowerHessian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : 2 < p) :
    Continuous (radialPowerHessian p (E := E)) := by
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨(ε / (p - 1)) ^ (1 / (p - 2)),
      Real.rpow_pos_of_pos (div_pos hε hp1) _, fun y hy ↦ ?_⟩
    rw [dist_zero_right] at hy
    have h0 : radialPowerHessian p (0 : E) = 0 := by simp [radialPowerHessian]
    rw [h0, dist_zero_right]
    have hpow : ‖y‖ ^ (p - 2) < ε / (p - 1) := by
      have hpos_div : 0 < ε / (p - 1) := div_pos hε hp1
      calc ‖y‖ ^ (p - 2)
          < ((ε / (p - 1)) ^ (1 / (p - 2))) ^ (p - 2) :=
            Real.rpow_lt_rpow (norm_nonneg y) hy hp2
        _ = (ε / (p - 1)) ^ (1 / (p - 2) * (p - 2)) := by rw [← Real.rpow_mul hpos_div.le]
        _ = ε / (p - 1) := by rw [one_div_mul_cancel hp2.ne', Real.rpow_one]
    calc ‖radialPowerHessian p y‖
        ≤ (p - 1) * ‖y‖ ^ (p - 2) := norm_radialPowerHessian_le hp y
      _ < (p - 1) * (ε / (p - 1)) := mul_lt_mul_of_pos_left hpow hp1
      _ = ε := mul_div_cancel₀ ε hp1.ne'
  · have hopen : {y : E | y ≠ 0} ∈ 𝓝 x := isOpen_ne.mem_nhds hx
    let I₂ : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
    have hcont3 : ContinuousAt (fun y : E ↦ (innerSL ℝ y).smulRight (innerSL ℝ y)) x := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      let B : ℝ := 2 * ‖x‖ + 1
      have hB : 0 < B := by dsimp only [B]; positivity
      refine ⟨min 1 (ε / B), lt_min zero_lt_one (div_pos hε hB), fun y hy ↦ ?_⟩
      rw [dist_eq_norm] at hy ⊢
      have hy_lt1 : ‖y - x‖ < 1 := hy.trans_le (min_le_left _ _)
      have hy_norm : ‖y‖ ≤ ‖x‖ + 1 := by
        calc ‖y‖ = ‖(y - x) + x‖ := by simp
          _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
          _ ≤ 1 + ‖x‖ := by linarith
          _ = ‖x‖ + 1 := add_comm _ _
      have hop_diff : ‖(innerSL ℝ y).smulRight (innerSL ℝ y) -
          (innerSL ℝ x).smulRight (innerSL ℝ x)‖ ≤ B * ‖y - x‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply, smul_eq_mul]
        have hid : ⟪y, h⟫ * ⟪y, v⟫ - ⟪x, h⟫ * ⟪x, v⟫ =
            ⟪y - x, h⟫ * ⟪y, v⟫ + ⟪x, h⟫ * ⟪y - x, v⟫ := by
          rw [inner_sub_left, inner_sub_left]; ring
        rw [hid]
        have h1 : |⟪y - x, h⟫| ≤ ‖y - x‖ * ‖h‖ := abs_real_inner_le_norm _ _
        have h2 : |⟪y, v⟫| ≤ ‖y‖ * ‖v‖ := abs_real_inner_le_norm _ _
        have h3 : |⟪x, h⟫| ≤ ‖x‖ * ‖h‖ := abs_real_inner_le_norm _ _
        have h4 : |⟪y - x, v⟫| ≤ ‖y - x‖ * ‖v‖ := abs_real_inner_le_norm _ _
        calc |⟪y - x, h⟫ * ⟪y, v⟫ + ⟪x, h⟫ * ⟪y - x, v⟫|
            ≤ |⟪y - x, h⟫ * ⟪y, v⟫| + |⟪x, h⟫ * ⟪y - x, v⟫| := abs_add_le _ _
          _ = |⟪y - x, h⟫| * |⟪y, v⟫| + |⟪x, h⟫| * |⟪y - x, v⟫| := by rw [abs_mul, abs_mul]
          _ ≤ (‖y - x‖ * ‖h‖) * (‖y‖ * ‖v‖) + (‖x‖ * ‖h‖) * (‖y - x‖ * ‖v‖) := by gcongr
          _ = (‖y‖ + ‖x‖) * ‖y - x‖ * ‖h‖ * ‖v‖ := by ring
          _ ≤ B * ‖y - x‖ * ‖h‖ * ‖v‖ := by
              have hsum_le : ‖y‖ + ‖x‖ ≤ B := by dsimp only [B]; linarith
              gcongr
      have hlt_eps : B * ‖y - x‖ < ε := by
        have hlt := hy.trans_le (min_le_right _ _)
        rw [lt_div_iff₀ hB] at hlt
        linarith
      linarith
    have hcont_away : ContinuousAt (fun y : E ↦
        ‖y‖ ^ (p - 2) • I₂ +
          ((p - 2) * ‖y‖ ^ (p - 4)) • ((innerSL ℝ y).smulRight (innerSL ℝ y))) x := by
      have h1 : ContinuousAt (fun y : E ↦ ‖y‖ ^ (p - 2)) x :=
        (continuous_norm.continuousAt).rpow_const (Or.inl (norm_ne_zero_iff.mpr hx))
      have h2 : ContinuousAt (fun y : E ↦ (p - 2) * ‖y‖ ^ (p - 4)) x :=
        continuousAt_const.mul
          ((continuous_norm.continuousAt).rpow_const (Or.inl (norm_ne_zero_iff.mpr hx)))
      exact (h1.smul continuousAt_const).add (h2.smul hcont3)
    refine hcont_away.congr ?_
    filter_upwards [hopen] with y hy
    dsimp only [radialPowerHessian, I₂]
    simp [hy]

/-- **Example 9 curvature-force smoothness**: $U_p(x) = p^{-1} \|x\|^p$ ($p > 2$) is $G$-smooth
with $G(s) = (p - 1) s^{(p - 2)/(p - 1)}$. -/
theorem isCurvatureForceSmooth_radialPowerPotential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {p : ℝ} (hp : 2 < p) :
    IsCurvatureForceSmooth (powerProfile 0 (p - 1) ((p - 2) / (p - 1)))
      (radialPowerPotential p (E := E)) := by
  have hc2 : ContDiff ℝ 2 (radialPowerPotential p (E := E)) :=
    contDiff_two_of_hasFDerivAt (hasFDerivAt_radialPowerPotential hp)
      (hasFDerivAt_fderiv_radialPowerPotential hp) (continuous_radialPowerHessian hp)
  refine ⟨hc2, fun x ↦ ?_⟩
  let toDualSymm : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hfgrad : fderiv ℝ (gradient (radialPowerPotential p (E := E))) x =
      toDualSymm.comp (radialPowerHessian p x) := by
    have heq : gradient (radialPowerPotential p (E := E)) =
        toDualSymm ∘ (fun y : E ↦ ‖y‖ ^ (p - 2) • innerSL ℝ y) := by
      funext y
      dsimp only [gradient, Function.comp_def, toDualSymm,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        ContinuousLinearEquiv.coe_coe]
      rw [(hasFDerivAt_radialPowerPotential hp y).fderiv]
    rw [heq, fderiv_comp x toDualSymm.differentiableAt
      ((hasFDerivAt_fderiv_radialPowerPotential hp x).differentiableAt),
      (hasFDerivAt_fderiv_radialPowerPotential hp x).fderiv,
      ContinuousLinearMap.fderiv]
  have hop : ‖fderiv ℝ (gradient (radialPowerPotential p (E := E))) x‖ ≤
      ‖radialPowerHessian p x‖ := by
    rw [hfgrad]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h ↦ ?_
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, toDualSymm,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.le_opNorm _ h
  have hgrad_norm : ‖gradient (radialPowerPotential p (E := E)) x‖ = ‖x‖ ^ (p - 1) := by
    rw [gradient_radialPowerPotential hp x, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
      ← Real.rpow_add_one' (norm_nonneg x) (by linarith : p - 2 + 1 ≠ 0)]
    congr 1; ring
  dsimp only [powerProfile]
  rw [zero_add, hgrad_norm, ← Real.rpow_mul (norm_nonneg x)]
  have hexp : (p - 1) * ((p - 2) / (p - 1)) = p - 2 := by
    field_simp [(show p - 1 ≠ 0 by linarith)]
  rw [hexp]
  exact hop.trans (norm_radialPowerHessian_le hp x)

/-- **Example 9 uniform acceptance bound**: for $U_p(x) = p^{-1} \|x\|^p$ ($p > 2$) on
$\mathbb{R}^d$ ($d \ge 2$), the step size
$\sigma = \eta_{p, c_{d,\delta}} ((p - 1) d)^{-(p - 1)/p}$ yields
$\underline{\alpha}_\sigma > \frac{1}{6}(1 - \delta)$. -/
theorem radialPowerPotential_acceptance_bound {d : ℕ} (hd : 2 ≤ d) {p δ : ℝ}
    (hp : 2 < p) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let β := (p - 2) / (p - 1)
    let c := laurentMassartThreshold d δ
    let σ := powerStepPrefactor β c * ((p - 1) * d) ^ (-((p - 1) / p))
    1 / 6 * (1 - δ) <
      rwmWorstCaseAccept (radialPowerPotential p (E := EuclideanSpace ℝ (Fin d))) σ := by
  intro β c σ
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hβ0 : 0 < β := div_pos hp2 hp1
  have hβ1 : β < 1 := by
    dsimp only [β]; rw [div_lt_one hp1]; linarith
  have h2β : 2 - β = p / (p - 1) := by
    dsimp only [β]; field_simp [hp1.ne']; ring
  have hinv2β : -(1 / (2 - β)) = -((p - 1) / p) := by
    rw [h2β]; field_simp [hp0.ne', hp1.ne']
  have hc := one_lt_laurentMassartThreshold hd hδ0 hδ1
  have hK := scaledLocalizationConst_powerProfile_zero_le_quarter (Lβ := p - 1) hp1
    hβ0 hβ1 (zero_lt_one.trans hc) (by omega : 1 ≤ d)
  rw [hinv2β] at hK
  have hbase_pos : 0 < (p - 1) * (d : ℝ) := mul_pos hp1 hd_pos
  have hσ_pos : 0 < σ := mul_pos (powerStepPrefactor_pos hβ1 (zero_lt_one.trans hc))
    (Real.rpow_pos_of_pos hbase_pos _)
  have hacc := acceptance_gt_one_sixth_of_le_quarter hd
    (isCurvatureProfile_powerProfile le_rfl hp1.le hβ0 hβ1.le)
    (isCurvatureForceSmooth_radialPowerPotential hp) hδ0 hδ1 hσ_pos hK
  exact hacc.1.trans_le hacc.2

/-! ### Dimensional-scaling sharpness and super-critical collapse for $U_p$ (§3.3) -/

/-- **Exact radial increment expansion (Example 9 sharpness)**: at $x_d = d^{1/p} e_1$ with
$\tau_d = \sigma_d d^{(p-1)/p}$,
$$U_p(x_d + \sigma_d z) - U_p(x_d) = \frac{d}{p}\left[\left(1 +
  \frac{2 \tau_d \langle e_1, z \rangle + \tau_d^2 \|z\|^2 / d}{d}\right)^{p/2} - 1\right].$$ -/
theorem radialPowerPotential_increment_eq {d : ℕ} (hd : 1 ≤ d) {p σ : ℝ} (hp : 2 < p)
    (z : EuclideanSpace ℝ (Fin d)) :
    let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
    let x_d : EuclideanSpace ℝ (Fin d) := (d : ℝ) ^ (1 / p) • e₁
    let τ : ℝ := σ * (d : ℝ) ^ ((p - 1) / p)
    rwmEnergyIncrement (radialPowerPotential p) σ x_d z =
      (d : ℝ) / p * ((1 + (2 * τ * ⟪e₁, z⟫ + τ ^ 2 * ‖z‖ ^ 2 / d) / d) ^ (p / 2) - 1) := by
  intro e₁ x_d τ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := by linarith
  have he₁_norm : ‖e₁‖ = 1 := by dsimp only [e₁]; rw [PiLp.norm_single, norm_one]
  have hx_norm : ‖x_d‖ = (d : ℝ) ^ (1 / p) := by
    dsimp only [x_d]
    rw [norm_smul, he₁_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hd_pos.le _)]
  have hx_p : ‖x_d‖ ^ p = (d : ℝ) := by
    rw [hx_norm, ← Real.rpow_mul hd_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hnorm_sq : ‖x_d + σ • z‖ ^ 2 =
      (d : ℝ) ^ (2 / p) * (1 + (2 * τ * ⟪e₁, z⟫ + τ ^ 2 * ‖z‖ ^ 2 / d) / d) := by
    have hexp1 : ‖x_d + σ • z‖ ^ 2 = ‖x_d‖ ^ 2 + 2 * ⟪x_d, σ • z⟫ + ‖σ • z‖ ^ 2 :=
      norm_add_sq_real x_d (σ • z)
    have hσz_sq : (|σ| * ‖z‖) ^ 2 = σ ^ 2 * ‖z‖ ^ 2 := by
      rw [mul_pow, sq_abs]
    rw [hexp1, hx_norm, norm_smul, Real.norm_eq_abs, hσz_sq, inner_smul_right]
    dsimp only [x_d, τ]
    rw [inner_smul_left, RCLike.conj_to_real, ← Real.rpow_natCast ((d : ℝ) ^ (1 / p)) 2,
      ← Real.rpow_mul hd_pos.le]
    have h2p : (1 / p) * (2 : ℕ) = 2 / p := by push_cast; ring
    rw [h2p]
    have hd_2p : (d : ℝ) ^ (2 / p) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
    have h1_p : (d : ℝ) ^ (2 / p) * (d : ℝ) ^ ((p - 1) / p) = (d : ℝ) ^ (1 / p) * d := by
      calc (d : ℝ) ^ (2 / p) * (d : ℝ) ^ ((p - 1) / p)
          = (d : ℝ) ^ (2 / p + (p - 1) / p) := (Real.rpow_add hd_pos _ _).symm
        _ = (d : ℝ) ^ (1 / p + 1) := by congr 1; field_simp [hp_pos.ne']; ring
        _ = (d : ℝ) ^ (1 / p) * (d : ℝ) ^ (1 : ℝ) := Real.rpow_add hd_pos _ _
        _ = (d : ℝ) ^ (1 / p) * d := by rw [Real.rpow_one]
    have h_tau2 : (d : ℝ) ^ (2 / p) * ((d : ℝ) ^ ((p - 1) / p)) ^ 2 = (d : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast ((d : ℝ) ^ ((p - 1) / p)) 2, ← Real.rpow_mul hd_pos.le,
        ← Real.rpow_add hd_pos, ← Real.rpow_natCast (d : ℝ) 2]
      congr 1; push_cast; field_simp [hp_pos.ne']; ring
    have h1_p' : (d : ℝ) ^ (2 / p) * (d : ℝ) ^ ((p - 1) / p) * d =
        (d : ℝ) ^ (1 / p) * (d : ℝ) ^ 2 := by
      linear_combination d * h1_p
    field_simp [hd_pos.ne', hd_2p]
    calc ((d : ℝ) ^ (2 / p) + 2 * σ * (d : ℝ) ^ (1 / p) * ⟪e₁, z⟫ + σ ^ 2 * ‖z‖ ^ 2) *
          (d : ℝ) ^ 2
        = (d : ℝ) ^ (2 / p) * (d : ℝ) ^ 2 +
            2 * σ * ⟪e₁, z⟫ * ((d : ℝ) ^ (1 / p) * (d : ℝ) ^ 2) +
            σ ^ 2 * ‖z‖ ^ 2 * (d : ℝ) ^ 2 := by ring
      _ = (d : ℝ) ^ (2 / p) * (d : ℝ) ^ 2 +
            2 * σ * ⟪e₁, z⟫ * ((d : ℝ) ^ (2 / p) * (d : ℝ) ^ ((p - 1) / p) * d) +
            σ ^ 2 * ‖z‖ ^ 2 * ((d : ℝ) ^ (2 / p) * ((d : ℝ) ^ ((p - 1) / p)) ^ 2) := by
          rw [h1_p', h_tau2]
      _ = (d : ℝ) ^ (2 / p) *
            ((d : ℝ) ^ 2 + σ * (d : ℝ) ^ ((p - 1) / p) *
              (2 * ⟪e₁, z⟫ * d + σ * ‖z‖ ^ 2 * (d : ℝ) ^ ((p - 1) / p))) := by ring
  have hbase_nn : 0 ≤ 1 + (2 * τ * ⟪e₁, z⟫ + τ ^ 2 * ‖z‖ ^ 2 / d) / d := by
    have hsq_nn : 0 ≤ ‖x_d + σ • z‖ ^ 2 := sq_nonneg _
    rw [hnorm_sq] at hsq_nn
    exact nonneg_of_mul_nonneg_right hsq_nn (Real.rpow_pos_of_pos hd_pos _)
  rw [rwmEnergyIncrement_def, radialPowerPotential_def, radialPowerPotential_def]
  have hlhs : ‖x_d + σ • z‖ ^ p =
      (d : ℝ) * (1 + (2 * τ * ⟪e₁, z⟫ + τ ^ 2 * ‖z‖ ^ 2 / d) / d) ^ (p / 2) := by
    calc ‖x_d + σ • z‖ ^ p
        = (‖x_d + σ • z‖ ^ 2) ^ (p / 2) := by
          rw [← Real.rpow_natCast ‖x_d + σ • z‖ 2, ← Real.rpow_mul (norm_nonneg _)]
          congr 1; push_cast; ring
      _ = ((d : ℝ) ^ (2 / p) * (1 + (2 * τ * ⟪e₁, z⟫ + τ ^ 2 * ‖z‖ ^ 2 / d) / d)) ^ (p / 2) := by
          rw [hnorm_sq]
      _ = ((d : ℝ) ^ (2 / p)) ^ (p / 2) *
            (1 + (2 * τ * ⟪e₁, z⟫ + τ ^ 2 * ‖z‖ ^ 2 / d) / d) ^ (p / 2) :=
          Real.mul_rpow (by positivity) hbase_nn
      _ = (d : ℝ) * (1 + (2 * τ * ⟪e₁, z⟫ + τ ^ 2 * ‖z‖ ^ 2 / d) / d) ^ (p / 2) := by
          rw [← Real.rpow_mul hd_pos.le,
            show 2 / p * (p / 2) = 1 by field_simp [hp_pos.ne'], Real.rpow_one]
  rw [hlhs, hx_p]
  field_simp [hp_pos.ne']

private lemma quad_u_ge_neg_one {d τ inner_ez norm_z : ℝ} (hd : 0 < d)
    (hcs : |inner_ez| ≤ norm_z) :
    -1 ≤ (2 * τ * inner_ez + τ ^ 2 * norm_z ^ 2 / d) / d := by
  have hprod_abs : -(|τ| * norm_z) ≤ τ * inner_ez := by
    have habs : |τ * inner_ez| ≤ |τ| * norm_z := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hcs (abs_nonneg τ)
    exact (abs_le.mp habs).1
  have hsq : 0 ≤ (|τ| * norm_z - d) ^ 2 := sq_nonneg _
  have hnum_mul : -d ^ 2 ≤ (2 * τ * inner_ez + τ ^ 2 * norm_z ^ 2 / d) * d := by
    have hdiv_cancel : (2 * τ * inner_ez + τ ^ 2 * norm_z ^ 2 / d) * d =
        2 * (τ * inner_ez) * d + τ ^ 2 * norm_z ^ 2 := by
      field_simp [hd.ne']
    rw [hdiv_cancel]
    have hlin1 : -2 * (|τ| * norm_z) * d ≤ 2 * (τ * inner_ez) * d := by nlinarith
    nlinarith [sq_abs τ]
  have hnum : -d ≤ 2 * τ * inner_ez + τ ^ 2 * norm_z ^ 2 / d := by
    have hmul_d : (-d) * d ≤ (2 * τ * inner_ez + τ ^ 2 * norm_z ^ 2 / d) * d := by linarith
    exact le_of_mul_le_mul_right hmul_d hd
  rw [le_div_iff₀ hd]
  linarith

private lemma rpow_half_ge_linear {p u : ℝ} (hp : 2 < p) (hu : -1 ≤ u) :
    1 + p / 2 * u ≤ (1 + u) ^ (p / 2) := by
  have h1u : 0 ≤ 1 + u := by linarith
  have hq_gt1 : 1 < p / 2 := by linarith
  have hq_pos : 0 < p / 2 := by linarith
  have hgm := Real.geom_mean_le_arith_mean2_weighted
    (show (0 : ℝ) ≤ 1 / (p / 2) by positivity)
    (show (0 : ℝ) ≤ 1 - 1 / (p / 2) by
      rw [sub_nonneg, div_le_one hq_pos]; exact hq_gt1.le)
    (Real.rpow_nonneg h1u (p / 2)) zero_le_one (by ring)
  rw [← Real.rpow_mul h1u, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
    Real.one_rpow, mul_one] at hgm
  have hmul_q := mul_le_mul_of_nonneg_left hgm hq_pos.le
  have hid1 : p / 2 * (1 / (p / 2) * (1 + u) ^ (p / 2) + (1 - 1 / (p / 2))) =
      (1 + u) ^ (p / 2) + (p / 2 - 1) := by
    field_simp [hq_pos.ne']
  linarith

/-- **Pointwise convexity lower bound on the radial energy increment**: for $p > 2$,
$$U_p(x_d + \sigma_d z) - U_p(x_d) \ge
  \tau_d \langle e_1, z \rangle + \frac{\tau_d^2 \|z\|^2}{2 d}.$$ -/
theorem radialPowerPotential_increment_ge {d : ℕ} (hd : 1 ≤ d) {p σ : ℝ} (hp : 2 < p)
    (z : EuclideanSpace ℝ (Fin d)) :
    let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
    let x_d : EuclideanSpace ℝ (Fin d) := (d : ℝ) ^ (1 / p) • e₁
    let τ : ℝ := σ * (d : ℝ) ^ ((p - 1) / p)
    τ * ⟪e₁, z⟫ + τ ^ 2 * ‖z‖ ^ 2 / (2 * d) ≤
      rwmEnergyIncrement (radialPowerPotential p) σ x_d z := by
  intro e₁ x_d τ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := by linarith
  have he₁_norm : ‖e₁‖ = 1 := by dsimp only [e₁]; rw [PiLp.norm_single, norm_one]
  have hcs : |⟪e₁, z⟫| ≤ ‖z‖ := by
    simpa [he₁_norm] using abs_real_inner_le_norm e₁ z
  set u : ℝ := (2 * τ * ⟪e₁, z⟫ + τ ^ 2 * ‖z‖ ^ 2 / d) / d
  have hu_ge : -1 ≤ u := quad_u_ge_neg_one hd_pos hcs
  have hbernoulli : 1 + p / 2 * u ≤ (1 + u) ^ (p / 2) := rpow_half_ge_linear hp hu_ge
  have hmul : (d : ℝ) / p * (1 + p / 2 * u) ≤ (d : ℝ) / p * (1 + u) ^ (p / 2) :=
    mul_le_mul_of_nonneg_left hbernoulli (by positivity)
  have hlin_id : τ * ⟪e₁, z⟫ + τ ^ 2 * ‖z‖ ^ 2 / (2 * d) =
      (d : ℝ) / p * (1 + p / 2 * u) - (d : ℝ) / p := by
    dsimp only [u]; field_simp [hp_pos.ne', hd_pos.ne']; ring
  have heq := radialPowerPotential_increment_eq (σ := σ) hd hp z
  dsimp only at heq
  rw [heq]
  calc τ * ⟪e₁, z⟫ + τ ^ 2 * ‖z‖ ^ 2 / (2 * d)
      = (d : ℝ) / p * (1 + p / 2 * u) - (d : ℝ) / p := hlin_id
    _ ≤ (d : ℝ) / p * (1 + u) ^ (p / 2) - (d : ℝ) / p := sub_le_sub_right hmul _
    _ = (d : ℝ) / p * ((1 + u) ^ (p / 2) - 1) := by ring

private lemma quad_lower_bound_of_good {τ w r d : ℝ} (hτ : 0 ≤ τ) (hd : 0 < d) (hW : -τ / 8 ≤ w)
    (hR : d / 2 ≤ r) : τ ^ 2 / 8 ≤ τ * w + τ ^ 2 * r / (2 * d) := by
  have h1 : -τ ^ 2 / 8 ≤ τ * w := by nlinarith
  have h2 : τ ^ 2 / 4 ≤ τ ^ 2 * r / (2 * d) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [sq_nonneg τ]
  linarith

private lemma radialPowerPotential_pointAccept_le_of_good {d : ℕ} (hd : 1 ≤ d) {p σ : ℝ}
    (hp : 2 < p) (hσ : 0 ≤ σ) (z : EuclideanSpace ℝ (Fin d))
    (hW : -(σ * (d : ℝ) ^ ((p - 1) / p)) / 8 ≤
      ⟪EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), z⟫)
    (hR : (d : ℝ) / 2 ≤ ‖z‖ ^ 2) :
    rwmPointAccept (radialPowerPotential p) σ
      ((d : ℝ) ^ (1 / p) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)) z ≤
      Real.exp (-(σ * (d : ℝ) ^ ((p - 1) / p)) ^ 2 / 8) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hτ : 0 ≤ σ * (d : ℝ) ^ ((p - 1) / p) := by positivity
  have hinc := radialPowerPotential_increment_ge (σ := σ) hd hp z
  have hquad := quad_lower_bound_of_good hτ hd_pos hW hR
  have hinc_ge : (σ * (d : ℝ) ^ ((p - 1) / p)) ^ 2 / 8 ≤
      rwmEnergyIncrement (radialPowerPotential p) σ
        ((d : ℝ) ^ (1 / p) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)) z :=
    hquad.trans hinc
  rw [rwmPointAccept_def, ProbabilityTheory.mhLogAccept_apply]
  exact (min_le_right 1 _).trans (Real.exp_le_exp.mpr (by linarith))

private lemma rwmMeanAccept_le_of_good_direction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hd : 1 ≤ Module.finrank ℝ E)
    {U : E → ℝ} (hU_cont : Continuous U) {σ τ : ℝ} {e₁ x : E} (he₁_norm : ‖e₁‖ = 1)
    (hgood : ∀ z : E, -τ / 8 ≤ ⟪e₁, z⟫ → (Module.finrank ℝ E : ℝ) / 2 ≤ ‖z‖ ^ 2 →
      rwmPointAccept U σ x z ≤ Real.exp (-τ ^ 2 / 8)) :
    rwmMeanAccept U σ x ≤
      cdf (gaussianReal 0 1) (-τ / 8) + chiSqTailProb (Module.finrank ℝ E) (1 / 2) +
        Real.exp (-τ ^ 2 / 8) := by
  let μ := stdGaussian E
  let d : ℕ := Module.finrank ℝ E
  let W : E → ℝ := fun z ↦ ⟪e₁, z⟫
  let R : E → ℝ := fun z ↦ ‖z‖ ^ 2
  have hW_law : HasLaw W (gaussianReal 0 1) μ :=
    hasLaw_inner_unit_stdGaussian he₁_norm
  have hR_law : HasLaw R (TauCeti.Probability.chiSquaredMeasure d) μ := by
    have h := (HasLaw.mk measurable_id.aemeasurable Measure.map_id :
      HasLaw id μ μ).norm_sq_orthogonalProjectionOnto_stdGaussian (⊤ : Submodule ℝ E)
    rw [finrank_top] at h
    simpa [R, d, ← Submodule.starProjection_apply, Submodule.starProjection_top] using h
  let B₁ : Set E := {z | W z < -τ / 8}
  let B₂ : Set E := {z | R z < (d : ℝ) / 2}
  let G_good : Set E := {z | -τ / 8 ≤ W z ∧ (d : ℝ) / 2 ≤ R z}
  have hB₁_meas : MeasurableSet B₁ :=
    (continuous_const.inner continuous_id).measurable (measurableSet_Iio (a := -τ / 8))
  have hB₂_meas : MeasurableSet B₂ :=
    (continuous_norm.pow 2).measurable (measurableSet_Iio (a := (d : ℝ) / 2))
  have hG_meas : MeasurableSet G_good :=
    ((continuous_const.inner continuous_id).measurable (measurableSet_Ici (a := -τ / 8))).inter
      ((continuous_norm.pow 2).measurable (measurableSet_Ici (a := (d : ℝ) / 2)))
  have hcont_inc : Continuous (fun z : E ↦ rwmEnergyIncrement U σ x z) :=
    (hU_cont.comp (continuous_const.add (continuous_const.smul continuous_id))).sub continuous_const
  have hint_acc : Integrable (rwmPointAccept U σ x) μ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · exact (continuous_mhLogAccept.comp hcont_inc.neg).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (rwmPointAccept_nonneg _ _ _ _)]
      exact rwmPointAccept_le_one _ _ _ _
  have hcover : (univ : Set E) ⊆ B₁ ∪ B₂ ∪ G_good := fun z _ ↦ by
    by_cases h1 : W z < -τ / 8
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : R z < (d : ℝ) / 2
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨not_lt.mp h1, not_lt.mp h2⟩
  have hsplit : rwmMeanAccept U σ x ≤
      (∫ z in B₁ ∪ B₂, rwmPointAccept U σ x z ∂μ) +
        (∫ z in G_good, rwmPointAccept U σ x z ∂μ) := by
    rw [rwmMeanAccept_def, ← integral_indicator (hB₁_meas.union hB₂_meas),
      ← integral_indicator hG_meas,
      ← integral_add (hint_acc.indicator (hB₁_meas.union hB₂_meas)) (hint_acc.indicator hG_meas)]
    refine integral_mono hint_acc
      ((hint_acc.indicator (hB₁_meas.union hB₂_meas)).add (hint_acc.indicator hG_meas)) fun z ↦ ?_
    by_cases h1 : z ∈ B₁ ∪ B₂
    · rw [indicator_of_mem h1]
      exact le_add_of_nonneg_right
        (indicator_nonneg (fun _ _ ↦ rwmPointAccept_nonneg _ _ _ _) z)
    · have h2 : z ∈ G_good := (hcover (mem_univ z)).resolve_left h1
      rw [indicator_of_notMem h1, indicator_of_mem h2, zero_add]
  have hB12_bound : (∫ z in B₁ ∪ B₂, rwmPointAccept U σ x z ∂μ) ≤
      μ.real B₁ + μ.real B₂ := by
    calc (∫ z in B₁ ∪ B₂, rwmPointAccept U σ x z ∂μ)
        ≤ ∫ _ in B₁ ∪ B₂, (1 : ℝ) ∂μ :=
          setIntegral_mono_on hint_acc.integrableOn (integrableOn_const (hs := measure_ne_top _ _))
            (hB₁_meas.union hB₂_meas) fun z _ ↦ rwmPointAccept_le_one _ _ _ _
      _ = μ.real (B₁ ∪ B₂) := by simp
      _ ≤ μ.real B₁ + μ.real B₂ := measureReal_union_le B₁ B₂
  have hG_bound : (∫ z in G_good, rwmPointAccept U σ x z ∂μ) ≤
      Real.exp (-τ ^ 2 / 8) := by
    calc (∫ z in G_good, rwmPointAccept U σ x z ∂μ)
        ≤ ∫ _ in G_good, Real.exp (-τ ^ 2 / 8) ∂μ :=
          setIntegral_mono_on hint_acc.integrableOn
            (integrableOn_const (hs := measure_ne_top _ _)) hG_meas fun z ⟨hW, hR⟩ ↦
            hgood z hW hR
      _ = Real.exp (-τ ^ 2 / 8) * μ.real G_good := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ Real.exp (-τ ^ 2 / 8) * 1 :=
          mul_le_mul_of_nonneg_left measureReal_le_one (Real.exp_nonneg _)
      _ = Real.exp (-τ ^ 2 / 8) := mul_one _
  have hB1_prob : μ.real B₁ ≤ cdf (gaussianReal 0 1) (-τ / 8) := by
    have hsub : B₁ ⊆ W ⁻¹' Iic (-τ / 8) := fun z hz ↦ (Set.mem_Iio.mp hz).le
    refine (measureReal_mono hsub).trans_eq ?_
    rw [measureReal_def,
      ← Measure.map_apply (f := W) (continuous_const.inner continuous_id).measurable
        measurableSet_Iic,
      hW_law.map_eq, cdf_eq_real, measureReal_def]
  have hB2_prob : μ.real B₂ ≤ chiSqTailProb d (1 / 2) := by
    have hk_ne : d ≠ 0 := by omega
    have hsub : B₂ ⊆ R ⁻¹' Iic (1 / 2 * (d : ℝ)) := fun z hz ↦ by
      rw [mem_preimage, mem_Iic]
      have hz' : R z < (d : ℝ) / 2 := hz
      linarith
    refine (measureReal_mono hsub).trans_eq ?_
    rw [measureReal_def,
      ← Measure.map_apply (f := R) (continuous_norm.pow 2).measurable measurableSet_Iic,
      hR_law.map_eq, chiSqTailProb_of_ne_zero hk_ne, measureReal_def]
  calc rwmMeanAccept U σ x
      ≤ (∫ z in B₁ ∪ B₂, rwmPointAccept U σ x z ∂μ) +
          (∫ z in G_good, rwmPointAccept U σ x z ∂μ) := hsplit
    _ ≤ (μ.real B₁ + μ.real B₂) + Real.exp (-τ ^ 2 / 8) := add_le_add hB12_bound hG_bound
    _ ≤ (cdf (gaussianReal 0 1) (-τ / 8) + chiSqTailProb d (1 / 2)) +
        Real.exp (-τ ^ 2 / 8) := add_le_add_left (add_le_add hB1_prob hB2_prob) _

/-- **Super-critical collapse upper bound (Example 9 sharpness)**: for $p > 2$, $d \ge 1$, and
$\tau_d = \sigma_d d^{(p-1)/p} \ge 0$,
$$\underline{\alpha}_{\sigma_d} \le \alpha_{\sigma_d}(x_d) \le
  \Phi(-\tau_d / 8) + p_d(1/2) + \exp(-\tau_d^2 / 8),$$
where $p_d(1/2) = \mathbf{P}(\chi^2_d \le d / 2)$, so $\underline{\alpha}_{\sigma_d} \to 0$
whenever $d \to \infty$ and $\tau_d \to \infty$. -/
theorem radialPowerPotential_worstCaseAccept_le {d : ℕ} (hd : 1 ≤ d) {p σ : ℝ} (hp : 2 < p)
    (hσ : 0 ≤ σ) :
    let τ : ℝ := σ * (d : ℝ) ^ ((p - 1) / p)
    rwmWorstCaseAccept (radialPowerPotential p (E := EuclideanSpace ℝ (Fin d))) σ ≤
      cdf (gaussianReal 0 1) (-τ / 8) + chiSqTailProb d (1 / 2) +
        Real.exp (-τ ^ 2 / 8) := by
  intro τ
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  let x_d : EuclideanSpace ℝ (Fin d) := (d : ℝ) ^ (1 / p) • e₁
  have hU_cont : Continuous (radialPowerPotential p (E := EuclideanSpace ℝ (Fin d))) :=
    ((isCurvatureForceSmooth_radialPowerPotential hp).1.differentiable (by norm_num)).continuous
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hd_fin : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by rw [hfin]; exact hd
  have hmean := rwmMeanAccept_le_of_good_direction hd_fin hU_cont (σ := σ) (τ := τ)
    (x := x_d) he₁_norm fun z hW hR ↦ by
      rw [hfin] at hR
      exact radialPowerPotential_pointAccept_le_of_good hd hp hσ z hW hR
  rw [hfin] at hmean
  exact (csInf_le (rwmWorstCaseAccept_bddBelow _ σ) ⟨x_d, rfl⟩).trans hmean

/-- **Super-critical collapse as $\tau_d \to \infty$**: if $d_n \to \infty$ and
$\tau_n := \sigma_n d_n^{(p-1)/p} \to \infty$ with $\sigma_n \ge 0$, then
$\underline{\alpha}_{\sigma_n} \to 0$. -/
theorem radialPowerPotential_tendsto_zero_of_supercritical {p : ℝ} (hp : 2 < p)
    {d : ℕ → ℕ} (hd1 : ∀ n, 1 ≤ d n) (hd_top : Tendsto d atTop atTop)
    {σ : ℕ → ℝ} (hσ : ∀ n, 0 ≤ σ n)
    (hτ_top : Tendsto (fun n ↦ σ n * (d n : ℝ) ^ ((p - 1) / p)) atTop atTop) :
    Tendsto (fun n ↦ rwmWorstCaseAccept (radialPowerPotential p (E := EuclideanSpace ℝ (Fin (d n))))
      (σ n)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (α := ℕ) (x := (0 : ℝ))) ?_
    (fun n ↦ le_rwmWorstCaseAccept fun x ↦ rwmMeanAccept_nonneg _ _ x)
    (fun n ↦ radialPowerPotential_worstCaseAccept_le (hd1 n) hp (hσ n))
  have h1 : Tendsto (fun n ↦ cdf (gaussianReal 0 1) (-(σ n * (d n : ℝ) ^ ((p - 1) / p)) / 8))
      atTop (𝓝 0) := by
    have hneg : Tendsto (fun n ↦ -(σ n * (d n : ℝ) ^ ((p - 1) / p)) / 8) atTop atBot :=
      Tendsto.atBot_div_const (by norm_num) (tendsto_neg_atTop_atBot.comp hτ_top)
    exact (tendsto_cdf_atBot (gaussianReal 0 1)).comp hneg
  have h2 : Tendsto (fun n ↦ chiSqTailProb (d n) (1 / 2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds (α := ℕ) (x := (0 : ℝ)))
      (h := fun n ↦ Real.exp (-(d n : ℝ) / 24)) ?_
      (fun n ↦ chiSqTailProb_nonneg (d n) (1 / 2))
      (fun n ↦ ?_)
    · have hcast : Tendsto (fun n ↦ (d n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hd_top
      simpa only [Function.comp_def, neg_div] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Tendsto.atTop_div_const (by norm_num) hcast)
    · have hk_pos : (0 : ℝ) < d n := Nat.cast_pos.mpr (by have := hd1 n; omega)
      have hk_ne : d n ≠ 0 := by have := hd1 n; omega
      have hprob := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk_pos.le
      rw [chiSqTailProb_of_ne_zero hk_ne]
      let k_nn : ℝ≥0 := (d n : ℝ≥0)
      have hsg_neg := (hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure k_nn).neg_right
      have htail := hsg_neg.measureReal_ge_le (t := (d n : ℝ) / 2) (by positivity)
      have hset : Iic (1 / 2 * (d n : ℝ)) ⊆ {x : ℝ | (d n : ℝ) / 2 ≤ -(x - (d n : ℝ))} :=
        fun x hx ↦ by rw [mem_Iic] at hx; simp only [mem_ofPred_eq]; linarith
      refine (measureReal_mono hset (measure_ne_top _ _)).trans (htail.trans_eq ?_)
      simp only [NNReal.coe_mul, NNReal.coe_ofNat, k_nn, NNReal.coe_natCast]
      congr 1; field_simp [hk_pos.ne']; ring
  have h3 : Tendsto (fun n ↦ Real.exp (-(σ n * (d n : ℝ) ^ ((p - 1) / p)) ^ 2 / 8))
      atTop (𝓝 0) := by
    have hsq : Tendsto (fun n ↦ (σ n * (d n : ℝ) ^ ((p - 1) / p)) ^ 2 / 8) atTop atTop :=
      Tendsto.atTop_div_const (by norm_num) (tendsto_pow_atTop (by norm_num) |>.comp hτ_top)
    simpa only [Function.comp_def, neg_div] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq
  simpa using (h1.add h2).add h3

end Papers.arxiv_2608_20279

end
