module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C. Fetecau, Hansol Park, "Stability
   of equilibria of an aggregation-diffusion energy on sphere", arXiv:2608.26415v1,
   https://arxiv.org/abs/2608.26415v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2608_26415.SecondOrderFunctional
public import Papers.arxiv_2608_26415.SupercriticalBranches

/-!
# Rayleigh Quotient Evaluations on Full-Support and Strictly Cap-Supported Equilibria (`S^d`)

Closed-form evaluations and sign classifications for the second-variation Rayleigh quotient `calF`
on the orthogonal (`psiDir d m ρ x₁`) and axial (`psiDir d m ρ x₀`) critical directions across
consistent full-support and strictly cap-supported axial equilibria, derivative-sign equivalences
with `deriv (bifurcationF d m)`, and specializations to the supercritical (`equilSuper1`,
`equilSuper2`) and subcritical (`equilSubcrit`) branches on `S^d ⊆ ℝ^(d + 1)`, formalized under
standard Lean axioms.

## Main declarations

* **Full-support Rayleigh quotient identities and signs**:
  `calF_inv_psiDir_ortho_fullSupport`, `calF_psiDir_ortho_fullSupport`,
  `calF_inv_psiDir_axis_fullSupport`, `calF_inv_psiDir_axis_sub_fullSupport`,
  `sign_calF_inv_psiDir_axis_sub_fullSupport`, `calF_psiDir_axis_lt_of_fullSupport_two_lt`,
  `min_calF_lt_of_fullSupport_two_lt`, `min_calF_equilSuper2_lt_of_mem_Ioo_kappa2_kappa1`,
  `calF_psiDir_axis_gt_of_fullSupport_lt_two`.
* **Strictly cap-supported Rayleigh quotient identities and derivative-sign equivalences**:
  `calF_inv_psiDir_ortho_strictSupport`, `calF_psiDir_ortho_strictSupport`,
  `calF_inv_psiDir_axis_strictSupport`, `calF_inv_psiDir_axis_sub_strictSupport`,
  `calF_inv_psiDir_axis_sub_strictSupport_eq_bifurcationG`,
  `sign_calF_inv_psiDir_axis_sub_strictSupport`, `deriv_bifurcationF_pos_iff_lt_calF`,
  `deriv_bifurcationF_neg_iff_calF_lt`, `deriv_bifurcationF_eq_zero_iff_calF_eq`,
  `sign_calF_inv_sub_eq_neg_sign_deriv_bifurcationF`, `sign_calF_sub_eq_sign_deriv_bifurcationF`.
* **Supercritical and subcritical branch Rayleigh specializations**:
  `calF_equilSuper1_gt_of_kappa3_lt`, `calF_equilSuper1_kappa3`, `min_calF_equilSuper1_eq`,
  `calF_equilSuper2_lt_of_mem_Ioo_kappa3_kappa2`,
  `min_calF_equilSuper2_lt_of_mem_Ioo_kappa3_kappa2`,
  `min_calF_equilSubcrit_eq_of_mem_Ioo_kappa1_kappa2`, `min_calF_equilSubcrit_eq_of_kappa2_lt`.

## Source correspondence

* `main.tex` (`arXiv:2608.26415v1`), Section 6:
  - Subsection 6.1: `calF_inv_psiDir_ortho_fullSupport`, `calF_psiDir_ortho_fullSupport`,
    `calF_inv_psiDir_axis_fullSupport`, `calF_inv_psiDir_axis_sub_fullSupport`,
    `sign_calF_inv_psiDir_axis_sub_fullSupport`, `calF_psiDir_axis_lt_of_fullSupport_two_lt`,
    `min_calF_lt_of_fullSupport_two_lt`, `min_calF_equilSuper2_lt_of_mem_Ioo_kappa2_kappa1`,
    `calF_psiDir_axis_gt_of_fullSupport_lt_two`.
  - Subsection 6.2: `calF_inv_psiDir_ortho_strictSupport`,
    `calF_psiDir_ortho_strictSupport`, `calF_inv_psiDir_axis_strictSupport`,
    `calF_inv_psiDir_axis_sub_strictSupport`,
    `calF_inv_psiDir_axis_sub_strictSupport_eq_bifurcationG`,
    `sign_calF_inv_psiDir_axis_sub_strictSupport`, `deriv_bifurcationF_pos_iff_lt_calF`,
    `deriv_bifurcationF_neg_iff_calF_lt`, `deriv_bifurcationF_eq_zero_iff_calF_eq`,
    `sign_calF_inv_sub_eq_neg_sign_deriv_bifurcationF`, `sign_calF_sub_eq_sign_deriv_bifurcationF`,
    `calF_equilSuper1_gt_of_kappa3_lt`, `calF_equilSuper1_kappa3`, `min_calF_equilSuper1_eq`,
    `calF_equilSuper2_lt_of_mem_Ioo_kappa3_kappa2`,
    `min_calF_equilSuper2_lt_of_mem_Ioo_kappa3_kappa2`,
    `min_calF_equilSubcrit_eq_of_mem_Ioo_kappa1_kappa2`, `min_calF_equilSubcrit_eq_of_kappa2_lt`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_26415

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### 1. Shared Algebraic and Consistency Bridges -/

private theorem smul_norm_unitSphere {d : ℕ} {s : ℝ} (hs : 0 < s) (x₀ : UnitSphere d) :
    ‖s • (x₀ : AmbientSpace d)‖ = s := by
  rw [norm_smul, Real.norm_of_nonneg hs.le, norm_coe_unitSphere, mul_one]

private theorem sign_mul_of_pos_left {c x : ℝ} (hc : 0 < c) :
    Real.sign (c * x) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc hx), Real.sign_of_neg hx]
  · simp [Real.sign_zero]
  · rw [Real.sign_of_pos (mul_pos hc hx), Real.sign_of_pos hx]

private theorem sign_sub_eq_neg_sign_inv_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sign (a - b) = -Real.sign (a⁻¹ - b⁻¹) := by
  rcases lt_trichotomy a b with h | rfl | h
  · have hinv : 0 < a⁻¹ - b⁻¹ := sub_pos.mpr ((inv_lt_inv₀ hb ha).mpr h)
    rw [Real.sign_of_neg (sub_neg.mpr h), Real.sign_of_pos hinv]
  · simp [Real.sign_zero]
  · have hinv : a⁻¹ - b⁻¹ < 0 := sub_neg.mpr ((inv_lt_inv₀ ha hb).mpr h)
    rw [Real.sign_of_pos (sub_pos.mpr h), Real.sign_of_neg hinv, neg_neg]

private theorem moment_var_formula {m κ s c A B C : ℝ} (hm : 1 < m) (hκ : 0 < κ) (hs : 0 < s)
    (hA : 0 < A) (hB : B = m / ((m - 1) * κ * s) + c * A)
    (hC : C = m / ((m - 1) * κ) + c * B) :
    C - B ^ 2 / A =
      m / (κ * (m - 1)) - c * m / ((m - 1) * κ * s) -
        m ^ 2 / ((m - 1) ^ 2 * κ ^ 2 * s ^ 2 * A) := by
  have hm1 : m - 1 ≠ 0 := (sub_pos.mpr hm).ne'
  rw [hC, hB]
  field_simp [hm1, hκ.ne', hs.ne', hA.ne']
  ring

private theorem fullSupport_isCanonical_and_cm {d : ℕ} (hd : 1 ≤ d) {m κ s η : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hs : 0 < s) (hη : η ≤ -1) (x₀ : UnitSphere d)
    (h1 : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      fullSupportDenom d m η = 1)
    (hs_eq : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      fullSupportNumer d m η = s) :
    let ρ := fullSupportProfile d m κ s η x₀
    IsCanonicalEquilibrium d m κ ρ (-κ * s * η) ∧
      centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d) := by
  rw [fullSupportDenom_def] at h1
  rw [fullSupportNumer_def] at hs_eq
  have hcm := centerOfMass_fullSupportProfile hd hm hκ.le hs.le hη x₀ hs_eq
  exact ⟨isCanonicalEquilibrium_fullSupportProfile hd hm hκ hs hη x₀ h1 hs_eq,
    by rw [hcm, smul_norm_unitSphere hs]⟩

private theorem strictSupport_isCanonical_and_cm {d : ℕ} (hd : 1 ≤ d) {m κ s φ : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hs : 0 < s) (hφ : φ ∈ Ioo 0 Real.pi) (x₀ : UnitSphere d)
    (h1 : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * capDenom d m φ = 1)
    (hs_eq :
      Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * capNumer d m φ = s) :
    let ρ := strictSupportProfile d m κ s φ x₀
    IsCanonicalEquilibrium d m κ ρ (-κ * s * Real.cos φ) ∧
      centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d) := by
  rw [capDenom_def] at h1
  rw [capNumer_def] at hs_eq
  have hcm := centerOfMass_strictSupportProfile hd hm hκ.le hs.le ⟨hφ.1.le, hφ.2.le⟩ x₀ hs_eq
  exact ⟨isCanonicalEquilibrium_strictSupportProfile hd hm hκ hs ⟨hφ.1.le, hφ.2.le⟩ x₀ h1 hs_eq,
    by rw [hcm, smul_norm_unitSphere hs]⟩

/-! ### 2. Full-Support Equilibria: Rayleigh Quotient Identities and Signs -/

/-- Reciprocal orthogonal Rayleigh quotient `(calF d m ρ (psiDir d m ρ x₁))⁻¹ = m / κ` for any
consistent full-support axial equilibrium (`2 ≤ d`, `1 < m`, `0 < κ`, `0 < s`, `η ≤ -1`) and
`x₁ ⊥ x₀`. -/
theorem calF_inv_psiDir_ortho_fullSupport {d : ℕ} (hd : 2 ≤ d) {m κ s η : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hs : 0 < s) (hη : η ≤ -1) {x₀ x₁ : UnitSphere d}
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0)
    (h1 : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      fullSupportDenom d m η = 1)
    (hs_eq : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      fullSupportNumer d m η = s) :
    (calF d m (fullSupportProfile d m κ s η x₀)
        (psiDir d m (fullSupportProfile d m κ s η x₀) x₁))⁻¹ = m / κ := by
  obtain ⟨hce, hcm⟩ := fullSupport_isCanonical_and_cm (by omega) hm hκ hs hη x₀ h1 hs_eq
  have hd0 : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  rw [calF_inv_psiDir_ortho hd hm hκ hce hcm horth,
    (lemma_ABC_fullSupport_system hd hm hκ hs hη x₀ h1 hs_eq).2.2]
  field_simp [hd0, hκ.ne']

/-- Orthogonal Rayleigh quotient `calF d m ρ (psiDir d m ρ x₁) = κ / m` for any consistent
full-support axial equilibrium (`2 ≤ d`, `1 < m`, `0 < κ`, `0 < s`, `η ≤ -1`) and `x₁ ⊥ x₀`. -/
theorem calF_psiDir_ortho_fullSupport {d : ℕ} (hd : 2 ≤ d) {m κ s η : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hs : 0 < s) (hη : η ≤ -1) {x₀ x₁ : UnitSphere d}
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0)
    (h1 : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      fullSupportDenom d m η = 1)
    (hs_eq : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      fullSupportNumer d m η = s) :
    calF d m (fullSupportProfile d m κ s η x₀)
      (psiDir d m (fullSupportProfile d m κ s η x₀) x₁) = κ / m := by
  rw [← inv_inv (calF _ _ _ _), calF_inv_psiDir_ortho_fullSupport hd hm hκ hs hη horth h1 hs_eq,
    inv_div]

/-- Closed-form reciprocal axial Rayleigh quotient `(calF d m ρ (psiDir d m ρ x₀))⁻¹` in terms of
`momentA` for any consistent full-support axial equilibrium across all `η ≤ -1`. -/
theorem calF_inv_psiDir_axis_fullSupport {d : ℕ} (hd : 2 ≤ d) {m κ s η : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hs : 0 < s) (hη : η ≤ -1) (x₀ : UnitSphere d)
    (h1 : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      fullSupportDenom d m η = 1)
    (hs_eq : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      fullSupportNumer d m η = s) :
    (calF d m (fullSupportProfile d m κ s η x₀)
        (psiDir d m (fullSupportProfile d m κ s η x₀) x₀))⁻¹ =
      m / (κ * (m - 1)) - η * m / ((m - 1) * κ * s) -
        m ^ 2 / ((m - 1) ^ 2 * κ ^ 2 * s ^ 2 *
          momentA d m (fullSupportProfile d m κ s η x₀)) := by
  obtain ⟨hce, hcm⟩ := fullSupport_isCanonical_and_cm (by omega) hm hκ hs hη x₀ h1 hs_eq
  obtain ⟨hB, hC, _⟩ := lemma_ABC_fullSupport_system hd hm hκ hs hη x₀ h1 hs_eq
  rw [calF_inv_psiDir_axis hd hm hκ hce hcm]
  exact moment_var_formula hm hκ hs (momentA_pos_of_canonicalEquilibrium hd hm hκ hce hcm) hB hC

/-- Factored difference `(calF d m ρ (psiDir d m ρ x₀))⁻¹ - m / κ` for any consistent full-support
axial equilibrium with `η < -1`. -/
theorem calF_inv_psiDir_axis_sub_fullSupport {d : ℕ} (hd : 2 ≤ d) {m κ s η : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hs : 0 < s) (hη : η < -1) (x₀ : UnitSphere d)
    (h1 : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      fullSupportDenom d m η = 1)
    (hs_eq : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      fullSupportNumer d m η = s) :
    (calF d m (fullSupportProfile d m κ s η x₀)
        (psiDir d m (fullSupportProfile d m κ s η x₀) x₀))⁻¹ - m / κ =
      -(m / ((m - 1) * κ * s * (-s - η - s * (d : ℝ) * (m - 1)))) *
        (((m - 2) * s + η) * (-s - η - s * (d : ℝ) * (m - 1)) + η ^ 2 - 1) := by
  have hm1 : m - 1 ≠ 0 := (sub_pos.mpr hm).ne'
  have hm0 : m ≠ 0 := (by linarith : (0 : ℝ) < m).ne'
  have hη2 : η ^ 2 - 1 ≠ 0 := (by nlinarith : 0 < η ^ 2 - 1).ne'
  have hden := (fullSupport_denom_factor_pos hd hm hκ hs hη x₀ h1 hs_eq).ne'
  have hA_fac : -1 / (m - 1) - η / ((m - 1) * s) - (d : ℝ) =
      (-s - η - s * (d : ℝ) * (m - 1)) / ((m - 1) * s) := by field_simp [hm1, hs.ne']
  rw [calF_inv_psiDir_axis_fullSupport hd hm hκ hs hη.le x₀ h1 hs_eq,
    lemma_ABC_fullSupport_momentA hd hm hκ hs hη x₀ h1 hs_eq, hA_fac]
  generalize -s - η - s * (d : ℝ) * (m - 1) = D at hden ⊢
  field_simp [hm1, hm0, hκ.ne', hs.ne', hη2, hden]
  ring

/-- Sign identity for `(calF d m ρ (psiDir d m ρ x₀))⁻¹ - m / κ` on any consistent full-support
axial equilibrium with `η < -1`. -/
theorem sign_calF_inv_psiDir_axis_sub_fullSupport {d : ℕ} (hd : 2 ≤ d) {m κ s η : ℝ}
    (hm : 1 < m) (hκ : 0 < κ) (hs : 0 < s) (hη : η < -1) (x₀ : UnitSphere d)
    (h1 : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      fullSupportDenom d m η = 1)
    (hs_eq : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      fullSupportNumer d m η = s) :
    Real.sign ((calF d m (fullSupportProfile d m κ s η x₀)
        (psiDir d m (fullSupportProfile d m κ s η x₀) x₀))⁻¹ - m / κ) =
      -Real.sign (((m - 2) * s + η) * (-s - η - s * (d : ℝ) * (m - 1)) + η ^ 2 - 1) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  have hden := fullSupport_denom_factor_pos hd hm hκ hs hη x₀ h1 hs_eq
  have hfac : 0 < m / ((m - 1) * κ * s * (-s - η - s * (d : ℝ) * (m - 1))) := by positivity
  rw [calF_inv_psiDir_axis_sub_fullSupport hd hm hκ hs hη x₀ h1 hs_eq, neg_mul, Real.sign_neg,
    sign_mul_of_pos_left hfac]

/-- For `2 ≤ d`, `2 < m`, `0 < κ`, `η < -1`, and `bifurcationH d m η = κ⁻¹`, the full-support
axial perturbation satisfies `m / κ < (calF d m ρ (psiDir d m ρ x₀))⁻¹` and
`calF d m ρ (psiDir d m ρ x₀) < κ / m`. -/
theorem calF_psiDir_axis_lt_of_fullSupport_two_lt {d : ℕ} (hd : 2 ≤ d) {m κ η : ℝ} (hm : 2 < m)
    (hκ : 0 < κ) (hη : η < -1) (x₀ : UnitSphere d) (hH : bifurcationH d m η = κ⁻¹) :
    let ρ := fullSupportProfile d m κ (fullSupportCMNorm d m η) η x₀
    m / κ < (calF d m ρ (psiDir d m ρ x₀))⁻¹ ∧ calF d m ρ (psiDir d m ρ x₀) < κ / m := by
  have hm1 : 1 < m := by linarith
  have hm0 : 0 < m := by linarith
  let s := fullSupportCMNorm d m η
  have hs : 0 < s := fullSupportCMNorm_pos d hm1 hη.le
  obtain ⟨h1, hs_eq⟩ := (fullSupport_consistency_iff (by omega) hm1 hκ hs hη.le).mpr ⟨rfl, hH.symm⟩
  obtain ⟨hce, hcm⟩ := fullSupport_isCanonical_and_cm (by omega) hm1 hκ hs hη.le x₀ h1 hs_eq
  have hden := fullSupportCMNorm_denom_factor_pos hd hm1 hη
  have hfac : 0 < m / ((m - 1) * κ * s * (-s - η - s * (d : ℝ) * (m - 1))) := by
    have : 0 < m - 1 := sub_pos.mpr hm1; positivity
  have hpoly : ((m - 2) * s + η) * (-s - η - s * (d : ℝ) * (m - 1)) + η ^ 2 - 1 < 0 := by
    simpa only [add_comm ((m - 2) * s) η] using fullSupport_stability_poly_neg hd hm hη
  have hsub_pos : 0 < (calF d m (fullSupportProfile d m κ s η x₀)
      (psiDir d m (fullSupportProfile d m κ s η x₀) x₀))⁻¹ - m / κ := by
    rw [calF_inv_psiDir_axis_sub_fullSupport hd hm1 hκ hs hη x₀ h1 hs_eq, neg_mul, neg_pos]
    exact mul_neg_of_pos_of_neg hfac hpoly
  have hinv_gt : m / κ < (calF d m (fullSupportProfile d m κ s η x₀)
      (psiDir d m (fullSupportProfile d m κ s η x₀) x₀))⁻¹ := sub_pos.mp hsub_pos
  refine ⟨hinv_gt, ?_⟩
  have hF_pos := calF_psiDir_pos hd hm1 hκ hce hcm x₀
  simpa only [inv_div] using (lt_inv_comm₀ hF_pos (div_pos hm0 hκ)).mpr hinv_gt

/-- For `2 ≤ d`, `2 < m`, `0 < κ`, `η < -1`, `⟪x₀, x₁⟫ = 0`, and `bifurcationH d m η = κ⁻¹`, the
minimum Rayleigh quotient on the full-support axial equilibrium satisfies
`min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁)) < κ / m`. -/
theorem min_calF_lt_of_fullSupport_two_lt {d : ℕ} (hd : 2 ≤ d) {m κ η : ℝ} (hm : 2 < m)
    (hκ : 0 < κ) (hη : η < -1) {x₀ x₁ : UnitSphere d}
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0)
    (hH : bifurcationH d m η = κ⁻¹) :
    let ρ := fullSupportProfile d m κ (fullSupportCMNorm d m η) η x₀
    min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁)) < κ / m := by
  have hm1 : 1 < m := by linarith
  have hs := fullSupportCMNorm_pos d hm1 hη.le
  obtain ⟨h1, hs_eq⟩ := (fullSupport_consistency_iff (by omega) hm1 hκ hs hη.le).mpr ⟨rfl, hH.symm⟩
  have hx₀ := (calF_psiDir_axis_lt_of_fullSupport_two_lt hd hm hκ hη x₀ hH).2
  have hx₁ := calF_psiDir_ortho_fullSupport hd hm1 hκ hs hη.le horth h1 hs_eq
  dsimp only at hx₀ ⊢
  rw [hx₁, min_eq_left hx₀.le]
  exact hx₀

/-- Along the full-support segment `κ ∈ (kappa2 d m, kappa1 d m)` of `equilSuper2` (`2 ≤ d`,
`2 < m`, `⟪x₀, x₁⟫ = 0`), the orthogonal Rayleigh value equals `κ / m` while the axial value and
minimum are strictly below `κ / m`. -/
theorem min_calF_equilSuper2_lt_of_mem_Ioo_kappa2_kappa1 {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ}
    (hm : 2 < m) (hκ : κ ∈ Ioo (kappa2 d m) (kappa1 d m)) {x₀ x₁ : UnitSphere d}
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0) :
    calF d m (equilSuper2 d m κ x₀) (psiDir d m (equilSuper2 d m κ x₀) x₁) = κ / m ∧
      calF d m (equilSuper2 d m κ x₀) (psiDir d m (equilSuper2 d m κ x₀) x₀) < κ / m ∧
      min (calF d m (equilSuper2 d m κ x₀) (psiDir d m (equilSuper2 d m κ x₀) x₀))
        (calF d m (equilSuper2 d m κ x₀) (psiDir d m (equilSuper2 d m κ x₀) x₁)) < κ / m := by
  have hm1 : 1 < m := by linarith
  have hκ_pos : 0 < κ := (kappa2_pos (by omega) hm1).trans hκ.1
  obtain ⟨hη, hH⟩ := etaSuperBranch2_spec hd hm hκ
  have hs := fullSupportCMNorm_pos d hm1 hη.le
  obtain ⟨h1, hs_eq⟩ := (fullSupport_consistency_iff (by omega) hm1 hκ_pos hs hη.le).mpr
    ⟨rfl, hH.symm⟩
  have heq : equilSuper2 d m κ x₀ = fullSupportProfile d m κ
      (fullSupportCMNorm d m (etaSuperBranch2 d m κ)) (etaSuperBranch2 d m κ) x₀ := by
    rw [equilSuper2_def, ite_eq_right (not_lt.mpr hκ.1.le), ite_eq_left hκ.2]
  rw [heq]
  exact ⟨calF_psiDir_ortho_fullSupport hd hm1 hκ_pos hs hη.le horth h1 hs_eq,
    (calF_psiDir_axis_lt_of_fullSupport_two_lt hd hm hκ_pos hη x₀ hH).2,
    min_calF_lt_of_fullSupport_two_lt hd hm hκ_pos hη horth hH⟩

/-- Subcritical full-support axial Rayleigh inequality `κ / m < calF d m ρ (psiDir d m ρ x₀)` for
`2 ≤ d`, `1 < m < 2`, `0 < κ`, `η < -1`, and `bifurcationH d m η = κ⁻¹`. -/
theorem calF_psiDir_axis_gt_of_fullSupport_lt_two {d : ℕ} (hd : 2 ≤ d) {m κ η : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hκ : 0 < κ) (hη : η < -1) (x₀ : UnitSphere d)
    (hH : bifurcationH d m η = κ⁻¹) :
    κ / m < calF d m (fullSupportProfile d m κ (fullSupportCMNorm d m η) η x₀)
      (psiDir d m (fullSupportProfile d m κ (fullSupportCMNorm d m η) η x₀) x₀) := by
  have hm0 : 0 < m := by linarith
  let s := fullSupportCMNorm d m η
  have hs : 0 < s := fullSupportCMNorm_pos d hm1 hη.le
  obtain ⟨h1, hs_eq⟩ := (fullSupport_consistency_iff (by omega) hm1 hκ hs hη.le).mpr ⟨rfl, hH.symm⟩
  obtain ⟨hce, hcm⟩ := fullSupport_isCanonical_and_cm (by omega) hm1 hκ hs hη.le x₀ h1 hs_eq
  have hden := fullSupportCMNorm_denom_factor_pos hd hm1 hη
  have hfac : 0 < m / ((m - 1) * κ * s * (-s - η - s * (d : ℝ) * (m - 1))) := by
    have : 0 < m - 1 := sub_pos.mpr hm1; positivity
  have hG := fullSupportG_neg_of_lt_two hd hm1 hm2 hη
  rw [fullSupportG_eq_neg_quad] at hG
  have hpoly : 0 < ((m - 2) * s + η) * (-s - η - s * (d : ℝ) * (m - 1)) + η ^ 2 - 1 := by
    dsimp only [s]; linarith
  have hsub_neg : (calF d m (fullSupportProfile d m κ s η x₀)
      (psiDir d m (fullSupportProfile d m κ s η x₀) x₀))⁻¹ - m / κ < 0 := by
    rw [calF_inv_psiDir_axis_sub_fullSupport hd hm1 hκ hs hη x₀ h1 hs_eq, neg_mul]
    exact neg_neg_of_pos (mul_pos hfac hpoly)
  have hF_pos := calF_psiDir_pos hd hm1 hκ hce hcm x₀
  simpa only [inv_div] using (inv_lt_comm₀ (div_pos hm0 hκ) hF_pos).mpr (sub_neg.mp hsub_neg)

/-! ### 3. Strictly Cap-Supported Equilibria and Derivative-Sign Identities -/

/-- Reciprocal orthogonal Rayleigh quotient `(calF d m ρ (psiDir d m ρ x₁))⁻¹ = m / κ` for any
consistent strictly cap-supported axial equilibrium (`2 ≤ d`, `1 < m`, `0 < κ`, `0 < s`,
`φ ∈ (0, π)`) and `x₁ ⊥ x₀`. -/
theorem calF_inv_psiDir_ortho_strictSupport {d : ℕ} (hd : 2 ≤ d) {m κ s φ : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hs : 0 < s) (hφ : φ ∈ Ioo 0 Real.pi) {x₀ x₁ : UnitSphere d}
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0)
    (h1 : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * capDenom d m φ = 1)
    (hs_eq :
      Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * capNumer d m φ = s) :
    (calF d m (strictSupportProfile d m κ s φ x₀)
        (psiDir d m (strictSupportProfile d m κ s φ x₀) x₁))⁻¹ = m / κ := by
  obtain ⟨hce, hcm⟩ := strictSupport_isCanonical_and_cm (by omega) hm hκ hs hφ x₀ h1 hs_eq
  have hd0 : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  rw [calF_inv_psiDir_ortho hd hm hκ hce hcm horth,
    (lemma_ABC_strictSupport (by omega) hm hκ hs hφ x₀ h1 hs_eq).2.2.1]
  field_simp [hd0, hκ.ne']

/-- Orthogonal Rayleigh quotient `calF d m ρ (psiDir d m ρ x₁) = κ / m` for any consistent strictly
cap-supported axial equilibrium (`2 ≤ d`, `1 < m`, `0 < κ`, `0 < s`, `φ ∈ (0, π)`) and `x₁ ⊥ x₀`. -/
theorem calF_psiDir_ortho_strictSupport {d : ℕ} (hd : 2 ≤ d) {m κ s φ : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hs : 0 < s) (hφ : φ ∈ Ioo 0 Real.pi) {x₀ x₁ : UnitSphere d}
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0)
    (h1 : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * capDenom d m φ = 1)
    (hs_eq :
      Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * capNumer d m φ = s) :
    calF d m (strictSupportProfile d m κ s φ x₀)
      (psiDir d m (strictSupportProfile d m κ s φ x₀) x₁) = κ / m := by
  rw [← inv_inv (calF _ _ _ _), calF_inv_psiDir_ortho_strictSupport hd hm hκ hs hφ horth h1 hs_eq,
    inv_div]

/-- Closed-form reciprocal axial Rayleigh quotient `(calF d m ρ (psiDir d m ρ x₀))⁻¹` in terms of
`momentA` for any consistent strictly cap-supported axial equilibrium (`φ ∈ (0, π)`). -/
theorem calF_inv_psiDir_axis_strictSupport {d : ℕ} (hd : 2 ≤ d) {m κ s φ : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hs : 0 < s) (hφ : φ ∈ Ioo 0 Real.pi) (x₀ : UnitSphere d)
    (h1 : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * capDenom d m φ = 1)
    (hs_eq :
      Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * capNumer d m φ = s) :
    (calF d m (strictSupportProfile d m κ s φ x₀)
        (psiDir d m (strictSupportProfile d m κ s φ x₀) x₀))⁻¹ =
      m / (κ * (m - 1)) - m * Real.cos φ / ((m - 1) * κ * s) -
        m ^ 2 / ((m - 1) ^ 2 * κ ^ 2 * s ^ 2 *
          momentA d m (strictSupportProfile d m κ s φ x₀)) := by
  obtain ⟨hce, hcm⟩ := strictSupport_isCanonical_and_cm (by omega) hm hκ hs hφ x₀ h1 hs_eq
  obtain ⟨hB, hC, _, _⟩ := lemma_ABC_strictSupport (by omega) hm hκ hs hφ x₀ h1 hs_eq
  rw [calF_inv_psiDir_axis hd hm hκ hce hcm, mul_comm m (Real.cos φ)]
  exact moment_var_formula hm hκ hs (momentA_pos_of_canonicalEquilibrium hd hm hκ hce hcm) hB hC

/-- Factored difference `(calF d m ρ (psiDir d m ρ x₀))⁻¹ - m / κ` for any consistent strictly
cap-supported axial equilibrium (`φ ∈ (0, π)`). -/
theorem calF_inv_psiDir_axis_sub_strictSupport {d : ℕ} (hd : 2 ≤ d) {m κ s φ : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hs : 0 < s) (hφ : φ ∈ Ioo 0 Real.pi) (x₀ : UnitSphere d)
    (h1 : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * capDenom d m φ = 1)
    (hs_eq :
      Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * capNumer d m φ = s) :
    (calF d m (strictSupportProfile d m κ s φ x₀)
        (psiDir d m (strictSupportProfile d m κ s φ x₀) x₀))⁻¹ - m / κ =
      -(m / ((m - 1) * κ * s * (s + Real.cos φ + (d : ℝ) * (m - 1) * s))) *
        (((m - 2) * s + Real.cos φ) * (s + Real.cos φ + (d : ℝ) * (m - 1) * s) +
          Real.sin φ ^ 2) := by
  have hm1 : m - 1 ≠ 0 := (sub_pos.mpr hm).ne'
  have hm0 : m ≠ 0 := (by linarith : (0 : ℝ) < m).ne'
  have hsin2 : Real.sin φ ^ 2 ≠ 0 := (sq_pos_of_pos (Real.sin_pos_of_mem_Ioo hφ)).ne'
  have hden := (strictSupport_denom_factor_pos (by omega) hm hκ hs hφ x₀ h1 hs_eq).ne'
  have hA_fac : 1 / (m - 1) + Real.cos φ / ((m - 1) * s) + (d : ℝ) =
      (s + Real.cos φ + (d : ℝ) * (m - 1) * s) / ((m - 1) * s) := by field_simp [hm1, hs.ne']
  rw [calF_inv_psiDir_axis_strictSupport hd hm hκ hs hφ x₀ h1 hs_eq,
    (lemma_ABC_strictSupport (by omega) hm hκ hs hφ x₀ h1 hs_eq).2.2.2, hA_fac]
  generalize s + Real.cos φ + (d : ℝ) * (m - 1) * s = D at hden ⊢
  field_simp [hm1, hm0, hκ.ne', hs.ne', hsin2, hden]
  ring

/-- Along the `bifurcationF` locus (`s = capCMNorm d m φ`, `bifurcationF d m φ = κ⁻¹`), the
reciprocal Rayleigh difference is a negative multiple of `bifurcationG d m φ`. -/
theorem calF_inv_psiDir_axis_sub_strictSupport_eq_bifurcationG {d : ℕ} (hd : 2 ≤ d) {m κ φ : ℝ}
    (hm : 1 < m) (hκ : 0 < κ) (hφ : φ ∈ Ioo 0 Real.pi) (x₀ : UnitSphere d)
    (hF : bifurcationF d m φ = κ⁻¹) :
    (calF d m (strictSupportProfile d m κ (capCMNorm d m φ) φ x₀)
        (psiDir d m (strictSupportProfile d m κ (capCMNorm d m φ) φ x₀) x₀))⁻¹ - m / κ =
      -(m / ((m - 1) * κ * capCMNorm d m φ *
          (capCMNorm d m φ + Real.cos φ + (d : ℝ) * (m - 1) * capCMNorm d m φ))) *
        bifurcationG d m φ := by
  have hs := capCMNorm_pos d hm hφ
  obtain ⟨h1, hs_eq⟩ := (strictSupport_consistency_iff (by omega) hm hκ hs hφ).mpr ⟨rfl, hF.symm⟩
  rw [calF_inv_psiDir_axis_sub_strictSupport hd hm hκ hs hφ x₀ h1 hs_eq, bifurcationG_def]
  ring

/-- Sign identity for `(calF d m ρ (psiDir d m ρ x₀))⁻¹ - m / κ` on any consistent strictly
cap-supported axial equilibrium (`φ ∈ (0, π)`). -/
theorem sign_calF_inv_psiDir_axis_sub_strictSupport {d : ℕ} (hd : 2 ≤ d) {m κ s φ : ℝ}
    (hm : 1 < m) (hκ : 0 < κ) (hs : 0 < s) (hφ : φ ∈ Ioo 0 Real.pi) (x₀ : UnitSphere d)
    (h1 : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * capDenom d m φ = 1)
    (hs_eq :
      Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * capNumer d m φ = s) :
    Real.sign ((calF d m (strictSupportProfile d m κ s φ x₀)
        (psiDir d m (strictSupportProfile d m κ s φ x₀) x₀))⁻¹ - m / κ) =
      -Real.sign (((m - 2) * s + Real.cos φ) * (s + Real.cos φ + (d : ℝ) * (m - 1) * s) +
        Real.sin φ ^ 2) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  have hden := strictSupport_denom_factor_pos (by omega) hm hκ hs hφ x₀ h1 hs_eq
  have hfac : 0 < m / ((m - 1) * κ * s * (s + Real.cos φ + (d : ℝ) * (m - 1) * s)) := by positivity
  rw [calF_inv_psiDir_axis_sub_strictSupport hd hm hκ hs hφ x₀ h1 hs_eq, neg_mul, Real.sign_neg,
    sign_mul_of_pos_left hfac]

private theorem strictSupport_prefactor_and_calF_pos {d : ℕ} (hd : 2 ≤ d) {m κ φ : ℝ}
    (hm : 1 < m) (hκ : 0 < κ) (hφ : φ ∈ Ioo 0 Real.pi) (x₀ : UnitSphere d)
    (hF : bifurcationF d m φ = κ⁻¹) :
    0 < m / ((m - 1) * κ * capCMNorm d m φ *
        (capCMNorm d m φ + Real.cos φ + (d : ℝ) * (m - 1) * capCMNorm d m φ)) ∧
      0 < calF d m (strictSupportProfile d m κ (capCMNorm d m φ) φ x₀)
        (psiDir d m (strictSupportProfile d m κ (capCMNorm d m φ) φ x₀) x₀) := by
  have hd1 : 1 ≤ d := by omega
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  have hs := capCMNorm_pos d hm hφ
  have hden := capCMNorm_denom_factor_pos hd1 hm hφ
  obtain ⟨h1, hs_eq⟩ := (strictSupport_consistency_iff hd1 hm hκ hs hφ).mpr ⟨rfl, hF.symm⟩
  obtain ⟨hce, hcm⟩ := strictSupport_isCanonical_and_cm hd1 hm hκ hs hφ x₀ h1 hs_eq
  exact ⟨by positivity, calF_psiDir_pos hd hm hκ hce hcm x₀⟩

/-- Along `bifurcationF d m φ = κ⁻¹` (`2 ≤ d`, `1 < m`, `0 < κ`, `φ ∈ (0, π)`), strict positivity
`0 < deriv (bifurcationF d m) φ` is equivalent to `κ / m < calF d m ρ (psiDir d m ρ x₀)`. -/
theorem deriv_bifurcationF_pos_iff_lt_calF {d : ℕ} (hd : 2 ≤ d) {m κ φ : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hφ : φ ∈ Ioo 0 Real.pi) (x₀ : UnitSphere d) (hF : bifurcationF d m φ = κ⁻¹) :
    0 < deriv (bifurcationF d m) φ ↔
      κ / m < calF d m (strictSupportProfile d m κ (capCMNorm d m φ) φ x₀)
        (psiDir d m (strictSupportProfile d m κ (capCMNorm d m φ) φ x₀) x₀) := by
  have hm0 : 0 < m := by linarith
  obtain ⟨hfac, hF₀⟩ := strictSupport_prefactor_and_calF_pos hd hm hκ hφ x₀ hF
  have hdiff := calF_inv_psiDir_axis_sub_strictSupport_eq_bifurcationG hd hm hκ hφ x₀ hF
  refine (deriv_bifurcationF_pos_iff (by omega) hm hφ).trans ?_
  rw [← show (m / κ)⁻¹ = κ / m from inv_div m κ, inv_lt_comm₀ (div_pos hm0 hκ) hF₀]
  exact ⟨fun hG ↦ sub_neg.mp (by rw [hdiff, neg_mul]; exact neg_neg_of_pos (mul_pos hfac hG)),
    fun hlt ↦ by have h := sub_neg.mpr hlt; rw [hdiff] at h; nlinarith⟩

/-- Along `bifurcationF d m φ = κ⁻¹` (`2 ≤ d`, `1 < m`, `0 < κ`, `φ ∈ (0, π)`), strict negativity
`deriv (bifurcationF d m) φ < 0` is equivalent to `calF d m ρ (psiDir d m ρ x₀) < κ / m`. -/
theorem deriv_bifurcationF_neg_iff_calF_lt {d : ℕ} (hd : 2 ≤ d) {m κ φ : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hφ : φ ∈ Ioo 0 Real.pi) (x₀ : UnitSphere d) (hF : bifurcationF d m φ = κ⁻¹) :
    deriv (bifurcationF d m) φ < 0 ↔
      calF d m (strictSupportProfile d m κ (capCMNorm d m φ) φ x₀)
        (psiDir d m (strictSupportProfile d m κ (capCMNorm d m φ) φ x₀) x₀) < κ / m := by
  have hm0 : 0 < m := by linarith
  obtain ⟨hfac, hF₀⟩ := strictSupport_prefactor_and_calF_pos hd hm hκ hφ x₀ hF
  have hdiff := calF_inv_psiDir_axis_sub_strictSupport_eq_bifurcationG hd hm hκ hφ x₀ hF
  refine (deriv_bifurcationF_neg_iff (by omega) hm hφ).trans ?_
  rw [← show (m / κ)⁻¹ = κ / m from inv_div m κ, lt_inv_comm₀ hF₀ (div_pos hm0 hκ)]
  exact ⟨fun hG ↦ sub_pos.mp (by rw [hdiff, neg_mul, neg_pos]; exact mul_neg_of_pos_of_neg hfac hG),
    fun hgt ↦ by have h := sub_pos.mpr hgt; rw [hdiff] at h; nlinarith⟩

/-- Along `bifurcationF d m φ = κ⁻¹` (`2 ≤ d`, `1 < m`, `0 < κ`, `φ ∈ (0, π)`), vanishing
`deriv (bifurcationF d m) φ = 0` is equivalent to `calF d m ρ (psiDir d m ρ x₀) = κ / m`. -/
theorem deriv_bifurcationF_eq_zero_iff_calF_eq {d : ℕ} (hd : 2 ≤ d) {m κ φ : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hφ : φ ∈ Ioo 0 Real.pi) (x₀ : UnitSphere d) (hF : bifurcationF d m φ = κ⁻¹) :
    deriv (bifurcationF d m) φ = 0 ↔
      calF d m (strictSupportProfile d m κ (capCMNorm d m φ) φ x₀)
        (psiDir d m (strictSupportProfile d m κ (capCMNorm d m φ) φ x₀) x₀) = κ / m := by
  obtain ⟨hfac, _⟩ := strictSupport_prefactor_and_calF_pos hd hm hκ hφ x₀ hF
  have hdiff := calF_inv_psiDir_axis_sub_strictSupport_eq_bifurcationG hd hm hκ hφ x₀ hF
  refine (deriv_bifurcationF_eq_zero_iff (by omega) hm hφ).trans ?_
  refine ⟨fun hG ↦
    (inv_inj.mp (sub_eq_zero.mp (by rw [inv_inv, hdiff, hG, mul_zero]))).trans (inv_div m κ),
    fun heq ↦ ?_⟩
  have h0 : (calF d m (strictSupportProfile d m κ (capCMNorm d m φ) φ x₀)
      (psiDir d m (strictSupportProfile d m κ (capCMNorm d m φ) φ x₀) x₀))⁻¹ - m / κ = 0 := by
    rw [heq, inv_div, sub_self]
  rw [hdiff, mul_eq_zero] at h0
  exact h0.resolve_left (neg_ne_zero.mpr hfac.ne')

/-- Along `bifurcationF d m φ = κ⁻¹` (`2 ≤ d`, `1 < m`, `0 < κ`, `φ ∈ (0, π)`), the sign of
`(calF d m ρ (psiDir d m ρ x₀))⁻¹ - m / κ` equals `-Real.sign (deriv (bifurcationF d m) φ)`. -/
theorem sign_calF_inv_sub_eq_neg_sign_deriv_bifurcationF {d : ℕ} (hd : 2 ≤ d) {m κ φ : ℝ}
    (hm : 1 < m) (hκ : 0 < κ) (hφ : φ ∈ Ioo 0 Real.pi) (x₀ : UnitSphere d)
    (hF : bifurcationF d m φ = κ⁻¹) :
    Real.sign ((calF d m (strictSupportProfile d m κ (capCMNorm d m φ) φ x₀)
        (psiDir d m (strictSupportProfile d m κ (capCMNorm d m φ) φ x₀) x₀))⁻¹ - m / κ) =
      -Real.sign (deriv (bifurcationF d m) φ) := by
  obtain ⟨hfac, _⟩ := strictSupport_prefactor_and_calF_pos hd hm hκ hφ x₀ hF
  rw [calF_inv_psiDir_axis_sub_strictSupport_eq_bifurcationG hd hm hκ hφ x₀ hF, neg_mul,
    Real.sign_neg, sign_mul_of_pos_left hfac]
  congr 1
  rcases lt_trichotomy (deriv (bifurcationF d m) φ) 0 with hlt | h0 | hgt
  · rw [Real.sign_of_neg hlt,
      Real.sign_of_neg ((deriv_bifurcationF_neg_iff (by omega) hm hφ).mp hlt)]
  · rw [h0, Real.sign_zero,
      (deriv_bifurcationF_eq_zero_iff (by omega) hm hφ).mp h0, Real.sign_zero]
  · rw [Real.sign_of_pos hgt,
      Real.sign_of_pos ((deriv_bifurcationF_pos_iff (by omega) hm hφ).mp hgt)]

/-- Along `bifurcationF d m φ = κ⁻¹` (`2 ≤ d`, `1 < m`, `0 < κ`, `φ ∈ (0, π)`), the sign of
`calF d m ρ (psiDir d m ρ x₀) - κ / m` equals `Real.sign (deriv (bifurcationF d m) φ)`. -/
theorem sign_calF_sub_eq_sign_deriv_bifurcationF {d : ℕ} (hd : 2 ≤ d) {m κ φ : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hφ : φ ∈ Ioo 0 Real.pi) (x₀ : UnitSphere d) (hF : bifurcationF d m φ = κ⁻¹) :
    Real.sign (calF d m (strictSupportProfile d m κ (capCMNorm d m φ) φ x₀)
        (psiDir d m (strictSupportProfile d m κ (capCMNorm d m φ) φ x₀) x₀) - κ / m) =
      Real.sign (deriv (bifurcationF d m) φ) := by
  have hm0 : 0 < m := by linarith
  obtain ⟨_, hF₀⟩ := strictSupport_prefactor_and_calF_pos hd hm hκ hφ x₀ hF
  rw [sign_sub_eq_neg_sign_inv_sub hF₀ (div_pos hκ hm0), inv_div,
    sign_calF_inv_sub_eq_neg_sign_deriv_bifurcationF hd hm hκ hφ x₀ hF, neg_neg]

/-! ### 4. Supercritical and Subcritical Branch Specializations -/

/-- On the upper supercritical branch `equilSuper1` for `kappa3 d m < κ` (`2 ≤ d`, `2 < m`), the
axial Rayleigh quotient satisfies `κ / m < calF d m (equilSuper1 d m κ x₀) (psiDir ... x₀)`. -/
theorem calF_equilSuper1_gt_of_kappa3_lt {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ} (hm : 2 < m)
    (hκ : kappa3 d m < κ) (x₀ : UnitSphere d) :
    κ / m < calF d m (equilSuper1 d m κ x₀) (psiDir d m (equilSuper1 d m κ x₀) x₀) := by
  obtain ⟨hφ, hF⟩ := phiSuperBranch1_spec hd hm hκ
  have hφ_Ioo : phiSuperBranch1 d m κ ∈ Ioo 0 Real.pi :=
    ⟨hφ.1, hφ.2.trans (criticalAngle_mem_Ioo hd hm).2⟩
  rw [equilSuper1_def]
  exact (deriv_bifurcationF_pos_iff_lt_calF hd (by linarith) ((kappa3_pos hd hm).trans hκ)
    hφ_Ioo x₀ hF).mp (deriv_bifurcationF_pos_of_lt_criticalAngle hd hm hφ)

/-- At the saddle-node threshold `κ = kappa3 d m` (`2 ≤ d`, `2 < m`), the axial Rayleigh quotient
of `equilSuper1` equals `kappa3 d m / m`. -/
theorem calF_equilSuper1_kappa3 {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m) (x₀ : UnitSphere d) :
    calF d m (equilSuper1 d m (kappa3 d m) x₀)
      (psiDir d m (equilSuper1 d m (kappa3 d m) x₀) x₀) = kappa3 d m / m := by
  rw [equilSuper1_def, phiSuperBranch1_kappa3]
  exact (deriv_bifurcationF_eq_zero_iff_calF_eq hd (by linarith) (kappa3_pos hd hm)
    (criticalAngle_mem_Ioo hd hm) x₀ (by rw [kappa3_def, inv_inv])).mp
    (deriv_bifurcationF_criticalAngle hd hm)

/-- Along the upper supercritical branch `equilSuper1` across all `kappa3 d m ≤ κ` (`2 ≤ d`,
`2 < m`, `⟪x₀, x₁⟫ = 0`), the minimum Rayleigh quotient equals `κ / m`. -/
theorem min_calF_equilSuper1_eq {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ} (hm : 2 < m)
    (hκ : kappa3 d m ≤ κ) {x₀ x₁ : UnitSphere d}
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0) :
    min (calF d m (equilSuper1 d m κ x₀) (psiDir d m (equilSuper1 d m κ x₀) x₀))
      (calF d m (equilSuper1 d m κ x₀) (psiDir d m (equilSuper1 d m κ x₀) x₁)) = κ / m := by
  have hm1 : 1 < m := by linarith
  have hκ_pos : 0 < κ := (kappa3_pos hd hm).trans_le hκ
  obtain ⟨hφ, hF⟩ : phiSuperBranch1 d m κ ∈ Ioo 0 Real.pi ∧
      bifurcationF d m (phiSuperBranch1 d m κ) = κ⁻¹ := by
    rcases eq_or_lt_of_le hκ with rfl | hlt
    · rw [phiSuperBranch1_kappa3, kappa3_def, inv_inv]; exact ⟨criticalAngle_mem_Ioo hd hm, rfl⟩
    · obtain ⟨h, hF⟩ := phiSuperBranch1_spec hd hm hlt
      exact ⟨⟨h.1, h.2.trans (criticalAngle_mem_Ioo hd hm).2⟩, hF⟩
  have hs := capCMNorm_pos d hm1 hφ
  obtain ⟨h1, hs_eq⟩ :=
    (strictSupport_consistency_iff (by omega) hm1 hκ_pos hs hφ).mpr ⟨rfl, hF.symm⟩
  have hx₁ : calF d m (equilSuper1 d m κ x₀) (psiDir d m (equilSuper1 d m κ x₀) x₁) = κ / m := by
    rw [equilSuper1_def]; exact calF_psiDir_ortho_strictSupport hd hm1 hκ_pos hs hφ horth h1 hs_eq
  have hx₀ : κ / m ≤ calF d m (equilSuper1 d m κ x₀) (psiDir d m (equilSuper1 d m κ x₀) x₀) := by
    rcases eq_or_lt_of_le hκ with rfl | hlt
    · exact (calF_equilSuper1_kappa3 hd hm x₀).ge
    · exact (calF_equilSuper1_gt_of_kappa3_lt hd hm hlt x₀).le
  rw [hx₁, min_eq_right hx₀]

/-- Along the strictly cap-supported segment `κ ∈ (kappa3 d m, kappa2 d m)` of `equilSuper2`
(`2 ≤ d`, `2 < m`), the axial Rayleigh quotient satisfies `calF ... x₀ < κ / m`. -/
theorem calF_equilSuper2_lt_of_mem_Ioo_kappa3_kappa2 {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ioo (kappa3 d m) (kappa2 d m)) (x₀ : UnitSphere d) :
    calF d m (equilSuper2 d m κ x₀) (psiDir d m (equilSuper2 d m κ x₀) x₀) < κ / m := by
  obtain ⟨hφ, hF⟩ := phiSuperBranch2_spec hd hm hκ
  have hφ_Ioo : phiSuperBranch2 d m κ ∈ Ioo 0 Real.pi :=
    ⟨(criticalAngle_mem_Ioo hd hm).1.trans hφ.1, hφ.2⟩
  rw [equilSuper2_def, ite_eq_left hκ.2]
  exact (deriv_bifurcationF_neg_iff_calF_lt hd (by linarith) ((kappa3_pos hd hm).trans hκ.1)
    hφ_Ioo x₀ hF).mp (deriv_bifurcationF_neg_of_criticalAngle_lt hd hm hφ)

/-- Along the strictly cap-supported segment `κ ∈ (kappa3 d m, kappa2 d m)` of `equilSuper2`
(`2 ≤ d`, `2 < m`, `⟪x₀, x₁⟫ = 0`), the minimum Rayleigh quotient is strictly below `κ / m`. -/
theorem min_calF_equilSuper2_lt_of_mem_Ioo_kappa3_kappa2 {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ}
    (hm : 2 < m) (hκ : κ ∈ Ioo (kappa3 d m) (kappa2 d m)) {x₀ x₁ : UnitSphere d}
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0) :
    min (calF d m (equilSuper2 d m κ x₀) (psiDir d m (equilSuper2 d m κ x₀) x₀))
      (calF d m (equilSuper2 d m κ x₀) (psiDir d m (equilSuper2 d m κ x₀) x₁)) < κ / m := by
  have hm1 : 1 < m := by linarith
  have hκ_pos : 0 < κ := (kappa3_pos hd hm).trans hκ.1
  obtain ⟨hφ, hF⟩ := phiSuperBranch2_spec hd hm hκ
  have hφ_Ioo : phiSuperBranch2 d m κ ∈ Ioo 0 Real.pi :=
    ⟨(criticalAngle_mem_Ioo hd hm).1.trans hφ.1, hφ.2⟩
  have hs := capCMNorm_pos d hm1 hφ_Ioo
  obtain ⟨h1, hs_eq⟩ :=
    (strictSupport_consistency_iff (by omega) hm1 hκ_pos hs hφ_Ioo).mpr ⟨rfl, hF.symm⟩
  have hx₀ := calF_equilSuper2_lt_of_mem_Ioo_kappa3_kappa2 hd hm hκ x₀
  have hx₁ : calF d m (equilSuper2 d m κ x₀) (psiDir d m (equilSuper2 d m κ x₀) x₁) = κ / m := by
    rw [equilSuper2_def, ite_eq_left hκ.2]
    exact calF_psiDir_ortho_strictSupport hd hm1 hκ_pos hs hφ_Ioo horth h1 hs_eq
  rw [hx₁, min_eq_left hx₀.le]
  exact hx₀

/-- Along the full-support subcritical branch `equilSubcrit` on `κ ∈ (kappa1 d m, kappa2 d m)`
(`2 ≤ d`, `1 < m < 2`, `⟪x₀, x₁⟫ = 0`), `κ / m < calF ... x₀` and `min (calF ... x₀) (calF ... x₁)`
equals `κ / m`. -/
theorem min_calF_equilSubcrit_eq_of_mem_Ioo_kappa1_kappa2 {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ}
    (hm1 : 1 < m) (hm2 : m < 2) (hκ : κ ∈ Ioo (kappa1 d m) (kappa2 d m)) {x₀ x₁ : UnitSphere d}
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0) :
    κ / m < calF d m (equilSubcrit d m κ x₀) (psiDir d m (equilSubcrit d m κ x₀) x₀) ∧
      min (calF d m (equilSubcrit d m κ x₀) (psiDir d m (equilSubcrit d m κ x₀) x₀))
        (calF d m (equilSubcrit d m κ x₀) (psiDir d m (equilSubcrit d m κ x₀) x₁)) = κ / m := by
  have hκ_pos : 0 < κ := (kappa1_pos d hm1).trans hκ.1
  obtain ⟨hη, hH⟩ := etaSubcrit_spec hd hm1 hm2 hκ
  have hs := fullSupportCMNorm_pos d hm1 hη.le
  obtain ⟨h1, hs_eq⟩ :=
    (fullSupport_consistency_iff (by omega) hm1 hκ_pos hs hη.le).mpr ⟨rfl, hH.symm⟩
  rw [equilSubcrit_of_mem_Ioc ⟨hκ.1, hκ.2.le⟩]
  have hx₀ := calF_psiDir_axis_gt_of_fullSupport_lt_two hd hm1 hm2 hκ_pos hη x₀ hH
  have hx₁ := calF_psiDir_ortho_fullSupport hd hm1 hκ_pos hs hη.le horth h1 hs_eq
  exact ⟨hx₀, by rw [hx₁, min_eq_right hx₀.le]⟩

/-- Along the strictly cap-supported subcritical branch `equilSubcrit` for `kappa2 d m < κ`
(`2 ≤ d`, `1 < m < 2`, `⟪x₀, x₁⟫ = 0`), `κ / m < calF ... x₀` and `min (calF ... x₀) (calF ... x₁)`
equals `κ / m`. -/
theorem min_calF_equilSubcrit_eq_of_kappa2_lt {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hκ : kappa2 d m < κ) {x₀ x₁ : UnitSphere d}
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0) :
    κ / m < calF d m (equilSubcrit d m κ x₀) (psiDir d m (equilSubcrit d m κ x₀) x₀) ∧
      min (calF d m (equilSubcrit d m κ x₀) (psiDir d m (equilSubcrit d m κ x₀) x₀))
        (calF d m (equilSubcrit d m κ x₀) (psiDir d m (equilSubcrit d m κ x₀) x₁)) = κ / m := by
  have hκ_pos : 0 < κ := (kappa2_pos (by omega) hm1).trans hκ
  obtain ⟨hφ, hF⟩ := phiSubcrit_spec hd hm1 hm2 hκ
  have hs := capCMNorm_pos d hm1 hφ
  obtain ⟨h1, hs_eq⟩ := (strictSupport_consistency_iff (by omega) hm1 hκ_pos hs hφ).mpr
    ⟨rfl, hF.symm⟩
  rw [equilSubcrit_of_kappa2_lt hd hm1 hm2 hκ]
  have hx₀ := (deriv_bifurcationF_pos_iff_lt_calF hd hm1 hκ_pos hφ x₀ hF).mp
    (deriv_bifurcationF_pos_of_lt_two (by omega) hm1 hm2 hφ)
  have hx₁ := calF_psiDir_ortho_strictSupport hd hm1 hκ_pos hs hφ horth h1 hs_eq
  exact ⟨hx₀, by rw [hx₁, min_eq_right hx₀.le]⟩

end Papers.arxiv_2608_26415
