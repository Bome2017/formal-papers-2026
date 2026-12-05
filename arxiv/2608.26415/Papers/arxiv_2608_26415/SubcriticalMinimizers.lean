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

public import Papers.arxiv_2608_26415.SubcriticalBranches

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Order.IntermediateValue

/-!
# Global Energy Minimization and Asymptotics in the Subcritical Regime (`1 < m < 2`)

Bregman entropy subgradient inequality, 1D reduced-energy minimization over centre-of-mass norms,
global free-energy minimization and stability for `uniformDensity` (`κ ≤ κ₁`) and `equilSubcrit`
(`κ > κ₁`), near-bifurcation (`κ → κ₁⁺`) and far-field (`κ → +∞`) asymptotics, and the complete
subcritical bifurcation classification on `S^d ⊆ ℝ^(d + 1)`, formalized under standard Lean axioms.

## Main declarations

* **Global free-energy minimization and stability**:
  `isGlobalEnergyMinimizer_uniformDensity_of_lt_two`, `isGlobalEnergyMinimizer_equilSubcrit`,
  `isStable_equilSubcrit`.
* **Near-bifurcation (`κ → κ₁⁺`) and far-field (`κ → +∞`) asymptotics**:
  `tendsto_etaSubcrit_nhdsGT_kappa1`, `tendsto_cmNorm_equilSubcrit_nhdsGT_kappa1`,
  `tendsto_lamSubcrit_nhdsGT_kappa1`, `tendsto_equilSubcrit_uniform_nhdsGT_kappa1`,
  `tendsto_phiSubcrit_atTop`, `tendsto_cmNorm_equilSubcrit_atTop`.
* **Complete subcritical bifurcation theorem**: `prop_bifurcation_of_lt_two`.

## Source correspondence

* `main.tex` (`arXiv:2608.26415v1`), Subsection 2.2: Proposition 2.2 and Remarks 2.1–2.2.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_26415

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

private theorem unitSphere_coe_ne_zero {d : ℕ} (x₀ : UnitSphere d) : (x₀ : AmbientSpace d) ≠ 0 :=
  fun h ↦ (zero_ne_one : (0 : ℝ) ≠ 1) (by simpa [h] using norm_coe_unitSphere x₀)

private theorem align_cm {d : ℕ} (ρ : UnitSphere d → ℝ) :
    ∃ x₀ : UnitSphere d, centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d) := by
  rcases eq_or_ne (centerOfMass d ρ) 0 with h0 | hne
  · exact ⟨northPole d, by simp [h0]⟩
  · have hn := norm_pos_iff.mpr hne
    exact ⟨⟨‖centerOfMass d ρ‖⁻¹ • centerOfMass d ρ, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hn.le,
        inv_mul_cancel₀ hn.ne']⟩, by simp [smul_inv_smul₀ hn.ne']⟩

private theorem smul_norm_unitSphere {d : ℕ} {s : ℝ} (hs : 0 < s) (x₀ : UnitSphere d) :
    ‖s • (x₀ : AmbientSpace d)‖ = s := by
  rw [norm_smul, Real.norm_of_nonneg hs.le, norm_coe_unitSphere, mul_one]

private theorem sInf_spec_of_existsUnique {P : ℝ → Prop} (h : ∃! x, P x) :
    P (sInf {x | P x}) ∧ ∀ y, P y → y = sInf {x | P x} := by
  obtain ⟨x₀, hx₀, huniq⟩ := h
  rw [show {x | P x} = {x₀} from Set.ext fun x ↦ ⟨huniq x, fun hx ↦ hx ▸ hx₀⟩, csInf_singleton]
  exact ⟨hx₀, huniq⟩

/-! ### 1. Global Free-Energy Minimization via Bregman Inequality and Reduced Energy -/

private theorem young_entropy_ineq {a b m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 1 < m) :
    (1 / (m - 1)) * a ^ m + (m / (m - 1)) * a ^ (m - 1) * (b - a) ≤ (1 / (m - 1)) * b ^ m := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  have hgm := Real.geom_mean_le_arith_mean2_weighted (div_nonneg hm1.le hm0.le)
    (div_nonneg zero_le_one hm0.le) (Real.rpow_nonneg ha m) (Real.rpow_nonneg hb m)
    (by field_simp [hm0.ne']; ring)
  rw [← Real.rpow_mul ha, show m * ((m - 1) / m) = m - 1 by field_simp [hm0.ne'],
    ← Real.rpow_mul hb, mul_one_div_cancel hm0.ne', Real.rpow_one] at hgm
  have hmul := mul_le_mul_of_nonneg_left hgm (div_nonneg hm0.le hm1.le)
  have ha_pow : a ^ (m - 1) * a = a ^ m := by
    rcases eq_or_lt_of_le ha with rfl | hap
    · rw [mul_zero, Real.zero_rpow hm0.ne']
    · rw [← Real.rpow_add_one hap.ne', sub_add_cancel]
  have hrhs : (m / (m - 1)) * (((m - 1) / m) * a ^ m + (1 / m) * b ^ m) =
      a ^ m + (1 / (m - 1)) * b ^ m := by field_simp [hm0.ne', hm1.ne']
  have hlhs : (1 / (m - 1)) * a ^ m + (m / (m - 1)) * a ^ (m - 1) * (b - a) =
      (m / (m - 1)) * (a ^ (m - 1) * b) - a ^ m := by
    have : (m / (m - 1)) * (a ^ (m - 1) * a) - (1 / (m - 1)) * a ^ m = a ^ m := by
      rw [ha_pow]; field_simp [hm1.ne']
    linarith [show (m / (m - 1)) * a ^ (m - 1) * (b - a) =
      (m / (m - 1)) * (a ^ (m - 1) * b) - (m / (m - 1)) * (a ^ (m - 1) * a) by ring]
  linarith

private theorem canonicalEquilibrium_entropy_subgradient {d : ℕ} {m κstar lam : ℝ} (hm : 1 < m)
    {ρstar ρ' : UnitSphere d → ℝ} (hstar : IsCanonicalEquilibrium d m κstar ρstar lam)
    (hρ' : IsFiniteEnergyDensity d m ρ') :
    (1 / (m - 1)) * (∫ x, ρstar x ^ m ∂sphereMeasure d) +
        κstar * ⟪centerOfMass d ρstar, centerOfMass d ρ' - centerOfMass d ρstar⟫ ≤
      (1 / (m - 1)) * ∫ x, ρ' x ^ m ∂sphereMeasure d := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hfe := hstar.isFiniteEnergyDensity (by linarith)
  let ℓ : UnitSphere d → ℝ := fun x ↦ lam + κstar * ⟪centerOfMass d ρstar, (x : AmbientSpace d)⟫
  have hℓ : Continuous ℓ :=
    continuous_const.add (continuous_const.mul (continuous_const.inner continuous_subtype_val))
  have hdiff : Integrable (fun x ↦ ρ' x - ρstar x) (sphereMeasure d) :=
    hρ'.isProbDensity.integrable.sub hstar.isProbDensity.integrable
  have hint_lhs : Integrable (fun x ↦ ℓ x * (ρ' x - ρstar x)) (sphereMeasure d) := by
    have : Nonempty (UnitSphere d) := ⟨northPole d⟩
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hℓ.continuousOn
    refine (hdiff.norm.const_mul (max C 0)).mono'
      (hℓ.aestronglyMeasurable.mul hdiff.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    change ‖ℓ x * (ρ' x - ρstar x)‖ ≤ max C 0 * ‖ρ' x - ρstar x‖; rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC x (mem_univ x)).trans (le_max_left C 0)) (norm_nonneg _)
  have hpt : ∀ x, ℓ x * (ρ' x - ρstar x) ≤
      (1 / (m - 1)) * ρ' x ^ m - (1 / (m - 1)) * ρstar x ^ m := fun x ↦ by
    have hy := young_entropy_ineq (hstar.isProbDensity.nonneg x) (hρ'.isProbDensity.nonneg x) hm
    by_cases hx : x ∈ tsupport ρstar
    · have hfv := hstar.firstVarExpr_eq hx; rw [firstVarExpr_def] at hfv
      have : ℓ x = (m / (m - 1)) * ρstar x ^ (m - 1) := by dsimp only [ℓ]; linarith
      rw [this]; linarith
    · have hx0 : ρstar x = 0 := Function.notMem_support.mp fun hs ↦ hx (subset_tsupport _ hs)
      have hℓn : ℓ x < 0 := by
        have hx' := hstar.tsupport_eq ▸ hx; simp only [Set.mem_ofPred_eq, not_le] at hx'
        dsimp only [ℓ]; linarith
      rw [hx0, sub_zero, Real.zero_rpow (by linarith : m ≠ 0), mul_zero, sub_zero]
      exact (mul_nonpos_of_nonpos_of_nonneg hℓn.le (hρ'.isProbDensity.nonneg x)).trans
        (mul_nonneg (one_div_nonneg.mpr hm1.le) (Real.rpow_nonneg (hρ'.isProbDensity.nonneg x) m))
  have hint_ineq := integral_mono hint_lhs
    ((hρ'.integrable_rpow.const_mul (1 / (m - 1))).sub
      (hfe.integrable_rpow.const_mul (1 / (m - 1)))) hpt
  have hrhs_eq : (∫ x, ((fun y ↦ (1 / (m - 1)) * ρ' y ^ m) -
        fun y ↦ (1 / (m - 1)) * ρstar y ^ m) x ∂sphereMeasure d) =
      (1 / (m - 1)) * (∫ x, ρ' x ^ m ∂sphereMeasure d) -
        (1 / (m - 1)) * ∫ x, ρstar x ^ m ∂sphereMeasure d := by
    change ∫ x, ((1 / (m - 1)) * ρ' x ^ m - (1 / (m - 1)) * ρstar x ^ m) ∂sphereMeasure d = _
    rw [integral_sub (hρ'.integrable_rpow.const_mul _) (hfe.integrable_rpow.const_mul _),
      integral_const_mul, integral_const_mul]
  have hint_eval : ∫ x, ℓ x * (ρ' x - ρstar x) ∂sphereMeasure d =
      κstar * ⟪centerOfMass d ρstar, centerOfMass d ρ' - centerOfMass d ρstar⟫ := by
    have h1 := hdiff.const_mul lam
    have h2 : Integrable (fun x : UnitSphere d ↦
        κstar * ((ρ' x - ρstar x) * ⟪centerOfMass d ρstar, (x : AmbientSpace d)⟫))
        (sphereMeasure d) := (hint_lhs.sub h1).congr (ae_of_all _ fun x ↦ by
      change ℓ x * (ρ' x - ρstar x) - lam * (ρ' x - ρstar x) = _; dsimp only [ℓ]; ring)
    rw [show (fun x ↦ ℓ x * (ρ' x - ρstar x)) = fun x ↦ lam * (ρ' x - ρstar x) +
          κstar * ((ρ' x - ρstar x) * ⟪centerOfMass d ρstar, (x : AmbientSpace d)⟫) by
        ext x; dsimp only [ℓ]; ring,
      integral_add h1 h2, integral_const_mul, integral_sub hρ'.isProbDensity.integrable
        hstar.isProbDensity.integrable,
      hρ'.isProbDensity.integral_eq_one, hstar.isProbDensity.integral_eq_one, sub_self, mul_zero,
      zero_add, integral_const_mul, ← inner_firstMoment_left (centerOfMass d ρstar) hdiff,
      firstMoment_sub hρ'.isProbDensity.integrable hstar.isProbDensity.integrable,
      ← centerOfMass_def, ← centerOfMass_def]
  linarith

private def sTrans (d : ℕ) (m : ℝ) : ℝ := 1 / (1 + (d : ℝ) * (m - 1))
private def etaOfNorm (d : ℕ) (m s : ℝ) : ℝ := sInf {η ∈ Iic (-1) | fullSupportCMNorm d m η = s}
private def phiOfNorm (d : ℕ) (m s : ℝ) : ℝ := sInf {φ ∈ Ioo 0 Real.pi | capCMNorm d m φ = s}

private theorem etaOfNorm_spec {d : ℕ} (hd : 1 ≤ d) {m s : ℝ} (hm : 1 < m)
    (hs : s ∈ Ioc 0 (sTrans d m)) :
    etaOfNorm d m s ≤ -1 ∧ fullSupportCMNorm d m (etaOfNorm d m s) = s ∧
      ∀ η ≤ -1, fullSupportCMNorm d m η = s → η = etaOfNorm d m s := by
  have hex : ∃! η, η ∈ Iic (-1) ∧ fullSupportCMNorm d m η = s := by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact ⟨-1, ⟨le_rfl, fullSupportCMNorm_neg_one hd hm⟩, fun y hy ↦
        (strictMonoOn_fullSupportCMNorm d hm).injOn hy.1 le_rfl
          (hy.2.trans (fullSupportCMNorm_neg_one hd hm).symm)⟩
    · obtain ⟨η_lo, hlo_lt, hlo_cm⟩ := ((eventually_lt_atBot (-1 : ℝ)).and
        ((tendsto_fullSupportCMNorm_atBot hd hm).eventually (Iio_mem_nhds hs.1))).exists
      obtain ⟨η₀, hη₀, hη₀_eq⟩ := intermediate_value_Icc hlo_lt.le
        ((continuousOn_fullSupportCMNorm d hm).mono Icc_subset_Iic_self)
        ⟨hlo_cm.le, (fullSupportCMNorm_neg_one hd hm).symm ▸ hlt.le⟩
      exact ⟨η₀, ⟨hη₀.2, hη₀_eq⟩, fun y hy ↦
        (strictMonoOn_fullSupportCMNorm d hm).injOn hy.1 hη₀.2 (hy.2.trans hη₀_eq.symm)⟩
  obtain ⟨⟨h1, h2⟩, hu⟩ := sInf_spec_of_existsUnique hex
  exact ⟨h1, h2, fun η hη heq ↦ hu η ⟨hη, heq⟩⟩

private theorem phiOfNorm_spec {d : ℕ} (hd : 1 ≤ d) {m s : ℝ} (hm : 1 < m)
    (hs : s ∈ Ioo (sTrans d m) 1) :
    phiOfNorm d m s ∈ Ioo 0 Real.pi ∧ capCMNorm d m (phiOfNorm d m s) = s ∧
      ∀ φ ∈ Ioo 0 Real.pi, capCMNorm d m φ = s → φ = phiOfNorm d m s := by
  have hex : ∃! φ, φ ∈ Ioo 0 Real.pi ∧ capCMNorm d m φ = s := by
    obtain ⟨a, ha, hgt⟩ := (show ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioo 0 (Real.pi / 2) ∧
        s < capCMNorm d m a by
      filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos),
        (tendsto_capCMNorm_nhdsGT_zero d hm).eventually (Ioi_mem_nhds hs.2)] with a ha h
      exact ⟨ha, h⟩).exists
    obtain ⟨b, hb, hlt⟩ := (show ∀ᶠ b in 𝓝[<] Real.pi, b ∈ Ioo (Real.pi / 2) Real.pi ∧
        capCMNorm d m b < s by
      filter_upwards [Ioo_mem_nhdsLT (half_lt_self Real.pi_pos),
        (tendsto_capCMNorm_nhdsLT_pi hd hm).eventually (Iio_mem_nhds hs.1)] with b hb h
      exact ⟨hb, h⟩).exists
    obtain ⟨φ₀, hφ₀, hφ₀_eq⟩ := intermediate_value_Ioo' (ha.2.trans hb.1).le
      (fun φ hφ ↦ (lemma_capCMNorm_hasDerivAt hd hm
        ⟨ha.1.trans_le hφ.1, hφ.2.trans_lt hb.2⟩).continuousAt.continuousWithinAt) ⟨hlt, hgt⟩
    have hIoo : φ₀ ∈ Ioo 0 Real.pi := ⟨ha.1.trans hφ₀.1, hφ₀.2.trans hb.2⟩
    exact ⟨φ₀, ⟨hIoo, hφ₀_eq⟩, fun y hy ↦
      (lemma_capCMNorm_strictAntiOn hd hm).injOn hy.1 hIoo (hy.2.trans hφ₀_eq.symm)⟩
  obtain ⟨⟨h1, h2⟩, hu⟩ := sInf_spec_of_existsUnique hex
  exact ⟨h1, h2, fun φ hφ heq ↦ hu φ ⟨hφ, heq⟩⟩

private def effKappa (d : ℕ) (m s : ℝ) : ℝ :=
  if s ≤ 0 then kappa1 d m
  else if s ≤ sTrans d m then (bifurcationH d m (etaOfNorm d m s))⁻¹
  else (bifurcationF d m (phiOfNorm d m s))⁻¹

private def profileOfNorm (d : ℕ) (m s : ℝ) (x₀ : UnitSphere d) : UnitSphere d → ℝ :=
  if s ≤ 0 then uniformDensity d
  else if s ≤ sTrans d m then fullSupportProfile d m (effKappa d m s) s (etaOfNorm d m s) x₀
  else strictSupportProfile d m (effKappa d m s) s (phiOfNorm d m s) x₀

private def lamOfNorm (d : ℕ) (m s : ℝ) : ℝ :=
  if s ≤ 0 then lambdaUni d m
  else if s ≤ sTrans d m then -(effKappa d m s * s * etaOfNorm d m s)
  else -(effKappa d m s * s * Real.cos (phiOfNorm d m s))

private theorem profileOfNorm_equilibrium {d : ℕ} (hd : 1 ≤ d) {m s : ℝ} (hm : 1 < m)
    (hs : s ∈ Ico 0 1) (x₀ : UnitSphere d) :
    0 < effKappa d m s ∧
      IsCanonicalEquilibrium d m (effKappa d m s) (profileOfNorm d m s x₀) (lamOfNorm d m s) ∧
      centerOfMass d (profileOfNorm d m s x₀) = s • (x₀ : AmbientSpace d) ∧
      ∫ x, profileOfNorm d m s x₀ x ^ m ∂sphereMeasure d =
        ∫ x, profileOfNorm d m s (northPole d) x ^ m ∂sphereMeasure d := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · exact ⟨by simp [effKappa, kappa1_pos d hm],
      by simpa [profileOfNorm, effKappa, lamOfNorm] using
        isCanonicalEquilibrium_uniformDensity d hm _,
      by simp [profileOfNorm, centerOfMass_uniformDensity], by simp [profileOfNorm]⟩
  · rcases le_or_gt s (sTrans d m) with hle | hgt
    · obtain ⟨hη, hcm, _⟩ := etaOfNorm_spec hd hm ⟨hs_pos, hle⟩
      have hκ_eq : effKappa d m s = (bifurcationH d m (etaOfNorm d m s))⁻¹ := by
        simp [effKappa, not_le.mpr hs_pos, hle]
      have hκ_pos : 0 < effKappa d m s := hκ_eq ▸ inv_pos.mpr (bifurcationH_pos hd hm hη)
      have hH : (effKappa d m s)⁻¹ = bifurcationH d m (etaOfNorm d m s) := by rw [hκ_eq, inv_inv]
      refine ⟨hκ_pos, ?_, ?_, ?_⟩
      · simp only [profileOfNorm, lamOfNorm, not_le.mpr hs_pos, hle, ↓reduceIte]
        have h := isCanonicalEquilibrium_fullSupport_of_bifurcationH hd hm hκ_pos hη x₀ hH
        rw [hcm] at h; simpa [neg_mul] using h
      · simp only [profileOfNorm, not_le.mpr hs_pos, hle, ↓reduceIte]
        have h := centerOfMass_fullSupport_of_bifurcationH hd hm hκ_pos hη x₀ hH
        rwa [hcm] at h
      · let g : ℝ → ℝ := fun z ↦
          ((((m - 1) * effKappa d m s * s / m) * (z - etaOfNorm d m s)) ^ (1 / (m - 1))) ^ m
        have hgm : Measurable g :=
          (((measurable_const.mul (measurable_id.sub measurable_const)).pow_const _).pow_const m)
        have hz : ∀ u : UnitSphere d, (fun x : UnitSphere d ↦ profileOfNorm d m s u x ^ m) =
            fun x : UnitSphere d ↦ g ⟪(u : AmbientSpace d), (x : AmbientSpace d)⟫ := fun u ↦ by
          ext x; simp [profileOfNorm, not_le.mpr hs_pos, hle, fullSupportProfile_eq_inner, g]
        rw [hz x₀, hz (northPole d), integral_sphereMeasure_zonal hd x₀ hgm.aestronglyMeasurable,
          integral_sphereMeasure_zonal hd (northPole d) hgm.aestronglyMeasurable]
    · obtain ⟨hφ, hcm, _⟩ := phiOfNorm_spec hd hm ⟨hgt, hs.2⟩
      have hκ_eq : effKappa d m s = (bifurcationF d m (phiOfNorm d m s))⁻¹ := by
        simp [effKappa, not_le.mpr hs_pos, not_le.mpr hgt]
      have hκ_pos : 0 < effKappa d m s := hκ_eq ▸ inv_pos.mpr (bifurcationF_pos hd hm hφ)
      have hF : (effKappa d m s)⁻¹ = bifurcationF d m (phiOfNorm d m s) := by rw [hκ_eq, inv_inv]
      refine ⟨hκ_pos, ?_, ?_, ?_⟩
      · simp only [profileOfNorm, lamOfNorm, not_le.mpr hs_pos, not_le.mpr hgt, ↓reduceIte]
        have h := isCanonicalEquilibrium_strictSupport_of_bifurcationF hd hm hκ_pos hφ x₀ hF
        rw [hcm] at h; simpa [neg_mul] using h
      · simp only [profileOfNorm, not_le.mpr hs_pos, not_le.mpr hgt, ↓reduceIte]
        have h := centerOfMass_strictSupport_of_bifurcationF hd hm hκ_pos hφ x₀ hF
        rwa [hcm] at h
      · let g : ℝ → ℝ := fun z ↦
          ((((m - 1) * effKappa d m s * s / m) *
            max 0 (z - Real.cos (phiOfNorm d m s))) ^ (1 / (m - 1))) ^ m
        have hgm : Measurable g :=
          (((measurable_const.mul (measurable_const.max
            (measurable_id.sub measurable_const))).pow_const _).pow_const m)
        have hz : ∀ u : UnitSphere d, (fun x : UnitSphere d ↦ profileOfNorm d m s u x ^ m) =
            fun x : UnitSphere d ↦ g ⟪(u : AmbientSpace d), (x : AmbientSpace d)⟫ := fun u ↦ by
          ext x; simp only [profileOfNorm, not_le.mpr hs_pos, not_le.mpr hgt, ↓reduceIte,
            strictSupportProfile_eq_max hm _ _ ⟨hφ.1.le, hφ.2.le⟩, g]
        rw [hz x₀, hz (northPole d), integral_sphereMeasure_zonal hd x₀ hgm.aestronglyMeasurable,
          integral_sphereMeasure_zonal hd (northPole d) hgm.aestronglyMeasurable]

private theorem strictMonoOn_effKappa_of_lt_two {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) : StrictMonoOn (effKappa d m) (Ico 0 1) := by
  have hd1 : 1 ≤ d := by omega
  have hantiH := bifurcationH_strictAntiOn_of_lt_two hd hm1 hm2
  have hmonoF := strictMonoOn_bifurcationF_of_lt_two hd1 hm1 hm2
  have hH_bd : ∀ s ∈ Ioc 0 (sTrans d m), kappa1 d m < effKappa d m s ∧
      effKappa d m s ≤ kappa2 d m := fun s hs ↦ by
    obtain ⟨hη, _, _⟩ := etaOfNorm_spec hd1 hm1 hs
    rw [show effKappa d m s = (bifurcationH d m (etaOfNorm d m s))⁻¹ by
      simp [effKappa, not_le.mpr hs.1, hs.2]]
    exact ⟨(lt_inv_comm₀ (kappa1_pos d hm1) (bifurcationH_pos hd1 hm1 hη)).mpr
        (bifurcationH_lt_inv_kappa1_of_lt_two hd hm1 hm2 hη),
      kappa2_def d m ▸ inv_anti₀ (bifurcationH_pos hd1 hm1 le_rfl) (hantiH.antitoneOn hη le_rfl hη)⟩
  have hF_bd : ∀ s ∈ Ioo (sTrans d m) 1, kappa2 d m < effKappa d m s := fun s hs ↦ by
    obtain ⟨hφ, _, _⟩ := phiOfNorm_spec hd1 hm1 hs
    have hs_pos : 0 < s := (div_pos zero_lt_one (by have : (0 : ℝ) < d := by positivity
                                                    nlinarith)).trans hs.1
    rw [show effKappa d m s = (bifurcationF d m (phiOfNorm d m s))⁻¹ by
      simp [effKappa, not_le.mpr hs_pos, not_le.mpr hs.1], ← inv_bifurcationF_pi_eq_kappa2]
    exact inv_strictAnti₀ (bifurcationF_pos hd1 hm1 hφ)
      (hmonoF ⟨hφ.1.le, hφ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hφ.2)
  intro s₁ hs₁ s₂ hs₂ hlt
  rcases eq_or_lt_of_le hs₁.1 with rfl | hs₁_pos
  · rw [show effKappa d m 0 = kappa1 d m by simp [effKappa]]
    rcases le_or_gt s₂ (sTrans d m) with hle2 | hgt2
    · exact (hH_bd s₂ ⟨hlt, hle2⟩).1
    · exact (kappa1_lt_kappa2_of_lt_two hd hm1 hm2).trans (hF_bd s₂ ⟨hgt2, hs₂.2⟩)
  · have hs₂_pos := hs₁_pos.trans hlt
    rcases le_or_gt s₁ (sTrans d m) with hle1 | hgt1
    · rcases le_or_gt s₂ (sTrans d m) with hle2 | hgt2
      · obtain ⟨hη₁, hcm₁, _⟩ := etaOfNorm_spec hd1 hm1 ⟨hs₁_pos, hle1⟩
        obtain ⟨hη₂, hcm₂, _⟩ := etaOfNorm_spec hd1 hm1 ⟨hs₂_pos, hle2⟩
        have hη_lt : etaOfNorm d m s₁ < etaOfNorm d m s₂ := by
          by_contra! hge; linarith [(strictMonoOn_fullSupportCMNorm d hm1).monotoneOn hη₂ hη₁ hge]
        simp only [effKappa, not_le.mpr hs₁_pos, not_le.mpr hs₂_pos, hle1, hle2, ↓reduceIte]
        exact inv_strictAnti₀ (bifurcationH_pos hd1 hm1 hη₂) (hantiH hη₁ hη₂ hη_lt)
      · exact (hH_bd s₁ ⟨hs₁_pos, hle1⟩).2.trans_lt (hF_bd s₂ ⟨hgt2, hs₂.2⟩)
    · have hgt2 := hgt1.trans hlt
      obtain ⟨hφ₁, hcm₁, _⟩ := phiOfNorm_spec hd1 hm1 ⟨hgt1, hs₁.2⟩
      obtain ⟨hφ₂, hcm₂, _⟩ := phiOfNorm_spec hd1 hm1 ⟨hgt2, hs₂.2⟩
      have hφ_gt : phiOfNorm d m s₂ < phiOfNorm d m s₁ := by
        by_contra! hle; linarith [(lemma_capCMNorm_strictAntiOn hd1 hm1).antitoneOn hφ₁ hφ₂ hle]
      simp only [effKappa, not_le.mpr hs₁_pos, not_le.mpr hs₂_pos, not_le.mpr hgt1,
        not_le.mpr hgt2, ↓reduceIte]
      exact inv_strictAnti₀ (bifurcationF_pos hd1 hm1 hφ₂)
        (hmonoF ⟨hφ₂.1.le, hφ₂.2.le⟩ ⟨hφ₁.1.le, hφ₁.2.le⟩ hφ_gt)

private theorem exists_norm_effKappa_of_lt_two {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hκ : kappa1 d m ≤ κ) : ∃ s ∈ Ico 0 1, effKappa d m s = κ := by
  have hd1 : 1 ≤ d := by omega
  rcases eq_or_lt_of_le hκ with rfl | hk1_lt
  · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, by simp [effKappa]⟩
  · rcases le_or_gt κ (kappa2 d m) with hk2 | hk2
    · obtain ⟨hη, hH⟩ := etaSubcrit_spec_Ioc hd hm1 hm2 ⟨hk1_lt, hk2⟩
      let s := fullSupportCMNorm d m (etaSubcrit d m κ)
      have hs_pos := fullSupportCMNorm_pos d hm1 hη
      have hs_le : s ≤ sTrans d m := by
        rw [sTrans, ← fullSupportCMNorm_neg_one hd1 hm1]
        exact (strictMonoOn_fullSupportCMNorm d hm1).monotoneOn hη le_rfl hη
      refine ⟨s, ⟨hs_pos.le, fullSupportCMNorm_lt_one d hm1 hη⟩, ?_⟩
      rw [effKappa, ite_eq_right (not_le.mpr hs_pos), ite_eq_left hs_le,
        ← (etaOfNorm_spec hd1 hm1 ⟨hs_pos, hs_le⟩).2.2 _ hη rfl, hH, inv_inv]
    · obtain ⟨hφ, hF⟩ := phiSubcrit_spec hd hm1 hm2 hk2
      let s := capCMNorm d m (phiSubcrit d m κ)
      obtain ⟨hs_gt, hs_lt1⟩ := capCMNorm_gt_one_div hd1 hm1 hφ
      have hs_pos := capCMNorm_pos d hm1 hφ
      have hs_gt' : sTrans d m < s := hs_gt
      refine ⟨s, ⟨hs_pos.le, hs_lt1⟩, ?_⟩
      rw [effKappa, ite_eq_right (not_le.mpr hs_pos), ite_eq_right (not_le.mpr hs_gt'),
        ← (phiOfNorm_spec hd1 hm1 ⟨hs_gt', hs_lt1⟩).2.2 _ hφ rfl, hF, inv_inv]

private def redEntropy (d : ℕ) (m s : ℝ) : ℝ :=
  (1 / (m - 1)) * ∫ x, profileOfNorm d m s (northPole d) x ^ m ∂sphereMeasure d
private def redEnergy (d : ℕ) (m κ s : ℝ) : ℝ := redEntropy d m s - (κ / 2) * s ^ 2 + κ / 2

private theorem redEntropy_sub_bounds {d : ℕ} (hd : 1 ≤ d) {m s₁ s₂ : ℝ} (hm : 1 < m)
    (hs₁ : s₁ ∈ Ico 0 1) (hs₂ : s₂ ∈ Ico 0 1) :
    effKappa d m s₁ * s₁ * (s₂ - s₁) ≤ redEntropy d m s₂ - redEntropy d m s₁ ∧
      redEntropy d m s₂ - redEntropy d m s₁ ≤ effKappa d m s₂ * s₂ * (s₂ - s₁) := by
  obtain ⟨_, hce₁, hcm₁, _⟩ := profileOfNorm_equilibrium hd hm hs₁ (northPole d)
  obtain ⟨_, hce₂, hcm₂, _⟩ := profileOfNorm_equilibrium hd hm hs₂ (northPole d)
  have h1 := canonicalEquilibrium_entropy_subgradient hm hce₁
    (hce₂.isFiniteEnergyDensity (by linarith))
  have h2 := canonicalEquilibrium_entropy_subgradient hm hce₂
    (hce₁.isFiniteEnergyDensity (by linarith))
  rw [hcm₁, hcm₂, ← sub_smul, real_inner_smul_left, real_inner_smul_right, inner_self_unitSphere,
    mul_one] at h1 h2
  dsimp only [redEntropy]; constructor <;> linarith

private theorem continuousOn_redEnergy_of_lt_two {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) : ContinuousOn (redEnergy d m κ) (Ico 0 1) := by
  have hd1 : 1 ≤ d := by omega
  have hmono := strictMonoOn_effKappa_of_lt_two hd hm1 hm2
  have hc_ent : ContinuousOn (redEntropy d m) (Ico 0 1) := fun s₀ hs₀ ↦ by
    let b := (s₀ + 1) / 2
    have hb : b ∈ Ioo 0 1 := ⟨by dsimp [b]; linarith [hs₀.1], by dsimp [b]; linarith [hs₀.2]⟩
    let L := effKappa d m b + 1
    have hL : 0 < L := by
      linarith [(profileOfNorm_equilibrium hd1 hm1 ⟨hb.1.le, hb.2⟩ (northPole d)).1]
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    refine ⟨min (b - s₀) (ε / L), lt_min (by dsimp [b]; linarith [hs₀.2]) (div_pos hε hL),
      fun s hs hds ↦ ?_⟩
    rw [Real.dist_eq] at hds ⊢
    obtain ⟨hlo, hhi⟩ := redEntropy_sub_bounds hd1 hm1 hs₀ hs
    have h0n : 0 ≤ effKappa d m s₀ * s₀ :=
      mul_nonneg (profileOfNorm_equilibrium hd1 hm1 hs₀ (northPole d)).1.le hs₀.1
    have hsn : 0 ≤ effKappa d m s * s :=
      mul_nonneg (profileOfNorm_equilibrium hd1 hm1 hs (northPole d)).1.le hs.1
    have h0b : effKappa d m s₀ * s₀ ≤ L := by
      have := hmono.monotoneOn hs₀ ⟨hb.1.le, hb.2⟩ (by dsimp [b]; linarith [hs₀.2])
      dsimp [L]; nlinarith [hs₀.1, hs₀.2]
    have hsb : effKappa d m s * s ≤ L := by
      have := hmono.monotoneOn hs ⟨hb.1.le, hb.2⟩
        (by linarith [(abs_lt.mp hds).2, min_le_left (b - s₀) (ε / L)])
      dsimp [L]; nlinarith [hs.1, hs.2]
    have habs : |redEntropy d m s - redEntropy d m s₀| ≤ L * |s - s₀| := by
      rcases le_total s₀ s with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h),
          abs_of_nonneg ((mul_nonneg h0n (sub_nonneg.mpr h)).trans hlo)]
        exact hhi.trans (mul_le_mul_of_nonneg_right hsb (sub_nonneg.mpr h))
      · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub,
          abs_of_nonpos (hhi.trans (mul_nonpos_of_nonneg_of_nonpos hsn (sub_nonpos.mpr h))),
          neg_sub]
        exact (show redEntropy d m s₀ - redEntropy d m s ≤ effKappa d m s₀ * s₀ * (s₀ - s) by
          linarith).trans (mul_le_mul_of_nonneg_right h0b (sub_nonneg.mpr h))
    exact habs.trans_lt ((mul_lt_mul_of_pos_left (hds.trans_le (min_le_right _ _)) hL).trans_eq
      (mul_div_cancel₀ ε hL.ne'))
  exact (hc_ent.sub (continuousOn_const.mul (continuousOn_id.pow 2))).add continuousOn_const

private theorem hasDerivAt_redEnergy_of_lt_two {d : ℕ} (hd : 2 ≤ d) {m κ s : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hs : s ∈ Ioo 0 1) :
    HasDerivAt (redEnergy d m κ) ((effKappa d m s - κ) * s) s := by
  have hd1 : 1 ≤ d := by omega
  have hmono := strictMonoOn_effKappa_of_lt_two hd hm1 hm2
  have hc_eff : ContinuousAt (effKappa d m) s := by
    rw [Metric.continuousAt_iff]; intro ε hε
    have hgt1 : kappa1 d m < effKappa d m s :=
      (show effKappa d m 0 = kappa1 d m by simp [effKappa]) ▸
        hmono ⟨le_rfl, zero_lt_one⟩ ⟨hs.1.le, hs.2⟩ hs.1
    obtain ⟨s₁, hs₁, he₁⟩ := exists_norm_effKappa_of_lt_two hd hm1 hm2
      (le_max_left (kappa1 d m) (effKappa d m s - ε / 2))
    obtain ⟨s₂, hs₂, he₂⟩ := exists_norm_effKappa_of_lt_two hd hm1 hm2
      (show kappa1 d m ≤ effKappa d m s + ε / 2 by linarith)
    have h1lt : s₁ < s := by
      by_contra! h; exact not_le_of_gt (he₁.symm ▸ max_lt hgt1 (by linarith))
        (hmono.monotoneOn ⟨hs.1.le, hs.2⟩ hs₁ h)
    have h2gt : s < s₂ := by
      by_contra! h; exact not_le_of_gt (by rw [he₂]; linarith)
        (hmono.monotoneOn hs₂ ⟨hs.1.le, hs.2⟩ h)
    refine ⟨min (s - s₁) (s₂ - s), lt_min (sub_pos.mpr h1lt) (sub_pos.mpr h2gt), fun t ht ↦ ?_⟩
    rw [Real.dist_eq] at ht ⊢
    have hgt : s₁ < t := by linarith [(abs_lt.mp ht).1, min_le_left (s - s₁) (s₂ - s)]
    have hlt : t < s₂ := by linarith [(abs_lt.mp ht).2, min_le_right (s - s₁) (s₂ - s)]
    have htm : t ∈ Ico 0 1 := ⟨hs₁.1.trans hgt.le, hlt.trans hs₂.2⟩
    have hlo := ((le_max_right (kappa1 d m) _).trans_eq he₁.symm).trans (hmono hs₁ htm hgt).le
    have hhi := (hmono htm hs₂ hlt).trans_eq he₂
    rw [abs_lt]; constructor <;> linarith
  have hd_ent : HasDerivAt (redEntropy d m) (effKappa d m s * s) s := by
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hc_eff.mul continuousAt_id) ε hε
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hs.1 hs.2),
      nhdsWithin_le_nhds (Metric.ball_mem_nhds s hδ_pos), self_mem_nhdsWithin] with t ht hb hne
    rw [Set.mem_compl_singleton_iff] at hne
    obtain ⟨hlo, hhi⟩ := redEntropy_sub_bounds hd1 hm1 ⟨hs.1.le, hs.2⟩ ⟨ht.1.le, ht.2⟩
    rw [slope_def_field, Real.dist_eq]
    have hbd : |(redEntropy d m t - redEntropy d m s) / (t - s) - effKappa d m s * s| ≤
        |effKappa d m t * t - effKappa d m s * s| := by
      have ha1 := le_abs_self (effKappa d m t * t - effKappa d m s * s)
      have ha2 := neg_le_abs (effKappa d m t * t - effKappa d m s * s)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : effKappa d m t * t ≤ (redEntropy d m t - redEntropy d m s) / (t - s) := by
          rw [le_div_iff_of_neg (sub_neg.mpr hlt)]; linarith
        have h2 : (redEntropy d m t - redEntropy d m s) / (t - s) ≤ effKappa d m s * s := by
          rw [div_le_iff_of_neg (sub_neg.mpr hlt)]; linarith
        rw [abs_le]; constructor <;> linarith
      · have h1 := (le_div_iff₀ (sub_pos.mpr hgt)).mpr hlo
        have h2 := (div_le_iff₀ (sub_pos.mpr hgt)).mpr hhi
        rw [abs_le]; constructor <;> linarith
    exact hbd.trans_lt (by simpa [Real.dist_eq] using hδ hb)
  exact ((hd_ent.sub ((hasDerivAt_pow 2 s).const_mul (κ / 2))).add_const (κ / 2)).congr_deriv
    (by ring)

private theorem redEnergy_le_energy {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm : 1 < m)
    {ρ' : UnitSphere d → ℝ} (hρ' : IsFiniteEnergyDensity d m ρ') :
    redEnergy d m κ ‖centerOfMass d ρ'‖ ≤ energy d m κ ρ' := by
  obtain ⟨u, hu⟩ := align_cm ρ'
  obtain ⟨_, hce, hcm_u, hint_eq⟩ := profileOfNorm_equilibrium hd hm
    ⟨norm_nonneg _, norm_centerOfMass_lt_one hd hρ'.isProbDensity⟩ u
  have hsub := canonicalEquilibrium_entropy_subgradient hm hce hρ'
  rw [hcm_u, ← hu, sub_self, inner_zero_right, mul_zero, add_zero, hint_eq] at hsub
  rw [redEnergy, redEntropy, energy_eq_entropy_sub_centerOfMass_sq m κ hρ'.isProbDensity]; linarith

/-- For `2 ≤ d`, `1 < m < 2`, and `κ ≤ kappa1 d m`, `uniformDensity d` is a global energy
minimizer. -/
theorem isGlobalEnergyMinimizer_uniformDensity_of_lt_two {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ}
    (hm1 : 1 < m) (hm2 : m < 2) (hκ : κ ≤ kappa1 d m) :
    IsGlobalEnergyMinimizer d m κ (uniformDensity d) := by
  refine ⟨isFiniteEnergyDensity_uniformDensity d m, fun ρ' hρ' ↦ ?_⟩
  let s' := ‖centerOfMass d ρ'‖
  have hs' : s' ∈ Ico 0 1 := ⟨norm_nonneg _, norm_centerOfMass_lt_one (by omega) hρ'.isProbDensity⟩
  have h0_eq : energy d m κ (uniformDensity d) = redEnergy d m κ 0 := by
    rw [energy_eq_entropy_sub_centerOfMass_sq m κ (isProbDensity_uniformDensity d),
      centerOfMass_uniformDensity, norm_zero, redEnergy, redEntropy]; simp [profileOfNorm]
  rw [h0_eq]
  refine (?_ : redEnergy d m κ 0 ≤ redEnergy d m κ s').trans
    (redEnergy_le_energy (by omega) hm1 hρ')
  rcases eq_or_lt_of_le hs'.1 with h0 | hs'_pos
  · rw [← h0]
  · refine (strictMonoOn_of_deriv_pos (convex_Icc 0 s')
        ((continuousOn_redEnergy_of_lt_two hd hm1 hm2).mono
          fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hs'.2⟩) (fun s hs_in ↦ ?_) ⟨le_rfl, hs'_pos.le⟩
        ⟨hs'_pos.le, le_rfl⟩ hs'_pos).le
    rw [interior_Icc] at hs_in
    have hs_Ioo : s ∈ Ioo 0 1 := ⟨hs_in.1, hs_in.2.trans hs'.2⟩
    rw [(hasDerivAt_redEnergy_of_lt_two hd hm1 hm2 hs_Ioo).deriv]
    have hgt : kappa1 d m < effKappa d m s := by
      simpa [effKappa] using strictMonoOn_effKappa_of_lt_two hd hm1 hm2 ⟨le_rfl, zero_lt_one⟩
        ⟨hs_Ioo.1.le, hs_Ioo.2⟩ hs_Ioo.1
    exact mul_pos (by linarith) hs_in.1

/-- For `2 ≤ d`, `1 < m < 2`, and `kappa1 d m < κ`, `equilSubcrit d m κ x₀` is a global energy
minimizer for every direction `x₀ : UnitSphere d`. -/
theorem isGlobalEnergyMinimizer_equilSubcrit {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hκ : kappa1 d m < κ) (x₀ : UnitSphere d) :
    IsGlobalEnergyMinimizer d m κ (equilSubcrit d m κ x₀) := by
  have hd1 : 1 ≤ d := by omega
  have hce := isCanonicalEquilibrium_equilSubcrit hd hm1 hm2 κ x₀
  refine ⟨hce.isFiniteEnergyDensity (by linarith), fun ρ' hρ' ↦ ?_⟩
  obtain ⟨s₀, hs₀, hκ₀⟩ := exists_norm_effKappa_of_lt_two hd hm1 hm2 hκ.le
  have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀.1 fun h0 ↦ by
    rw [← h0, show effKappa d m 0 = kappa1 d m by simp [effKappa]] at hκ₀; linarith
  obtain ⟨_, hce_p, hcm_p, hint_eq⟩ := profileOfNorm_equilibrium hd1 hm1 hs₀ x₀
  have hprof : profileOfNorm d m s₀ x₀ = equilSubcrit d m κ x₀ := by
    rw [hκ₀] at hce_p
    exact ((unique_canonicalEquilibrium_subcrit_of_kappa1_lt hd hm1 hm2 hκ x₀).mp
      ⟨hce_p, (canonicalEquilibrium_eq_uniformDensity_iff hd hm1 ((kappa1_pos d hm1).trans hκ)
        hce_p).not.mpr (by rw [hcm_p]; exact smul_ne_zero hs₀_pos.ne' (unitSphere_coe_ne_zero x₀)),
        by rw [hcm_p, smul_norm_unitSphere hs₀_pos]⟩).1
  have he_star : energy d m κ (equilSubcrit d m κ x₀) = redEnergy d m κ s₀ := by
    rw [energy_eq_entropy_sub_centerOfMass_sq m κ hce.isProbDensity, ← hprof, hcm_p,
      smul_norm_unitSphere hs₀_pos, hint_eq, redEnergy, redEntropy]
  rw [he_star]; let s' := ‖centerOfMass d ρ'‖
  have hs' : s' ∈ Ico 0 1 := ⟨norm_nonneg _, norm_centerOfMass_lt_one hd1 hρ'.isProbDensity⟩
  refine (?_ : redEnergy d m κ s₀ ≤ redEnergy d m κ s').trans (redEnergy_le_energy hd1 hm1 hρ')
  have hmono_κ := strictMonoOn_effKappa_of_lt_two hd hm1 hm2
  rcases lt_trichotomy s' s₀ with hlt | rfl | hgt
  · refine (strictAntiOn_of_deriv_neg (convex_Icc 0 s₀)
        ((continuousOn_redEnergy_of_lt_two hd hm1 hm2).mono
          fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hs₀.2⟩) (fun s hs_in ↦ ?_) ⟨hs'.1, hlt.le⟩
        ⟨hs₀_pos.le, le_rfl⟩ hlt).le
    rw [interior_Icc] at hs_in; have hI : s ∈ Ioo 0 1 := ⟨hs_in.1, hs_in.2.trans hs₀.2⟩
    rw [(hasDerivAt_redEnergy_of_lt_two hd hm1 hm2 hI).deriv]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (hκ₀ ▸ hmono_κ ⟨hI.1.le, hI.2⟩ hs₀ hs_in.2)) hs_in.1
  · exact le_rfl
  · refine (strictMonoOn_of_deriv_pos (convex_Icc s₀ s')
        ((continuousOn_redEnergy_of_lt_two hd hm1 hm2).mono
          fun _ hx ↦ ⟨hs₀_pos.le.trans hx.1, hx.2.trans_lt hs'.2⟩) (fun s hs_in ↦ ?_)
        ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt).le
    rw [interior_Icc] at hs_in
    have hI : s ∈ Ioo 0 1 := ⟨hs₀_pos.trans hs_in.1, hs_in.2.trans hs'.2⟩
    rw [(hasDerivAt_redEnergy_of_lt_two hd hm1 hm2 hI).deriv]
    exact mul_pos (sub_pos.mpr (hκ₀ ▸ hmono_κ hs₀ ⟨hI.1.le, hI.2⟩ hs_in.1)) hI.1

/-- Every branch equilibrium `equilSubcrit d m κ x₀` (`2 ≤ d`, `1 < m < 2`) is directionally
stable. -/
theorem isStable_equilSubcrit {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (κ : ℝ) (x₀ : UnitSphere d) : IsStable d m κ (equilSubcrit d m κ x₀) := by
  rcases le_or_gt κ (kappa1 d m) with hle | hgt
  · rw [equilSubcrit_of_le_kappa1 hle]
    exact (isGlobalEnergyMinimizer_uniformDensity_of_lt_two hd hm1 hm2 hle).isStable
  · exact (isGlobalEnergyMinimizer_equilSubcrit hd hm1 hm2 hgt x₀).isStable

/-! ### 2. Near-Bifurcation (`κ → κ₁⁺`) and Far-Field (`κ → +∞`) Asymptotics for `1 < m < 2` -/

/-- As `κ → (kappa1 d m)⁺` (`2 ≤ d`, `1 < m < 2`), `etaSubcrit d m κ` diverges to `-∞`. -/
theorem tendsto_etaSubcrit_nhdsGT_kappa1 {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) : Tendsto (etaSubcrit d m) (𝓝[>] (kappa1 d m)) atBot := by
  have hd1 : 1 ≤ d := by omega
  rw [tendsto_atBot]; intro M
  let M' := min M (-2); have hM' : M' < -1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hanti := bifurcationH_strictAntiOn_of_lt_two hd hm1 hm2
  have hHM := bifurcationH_pos hd1 hm1 hM'.le
  have hgt : kappa1 d m < (bifurcationH d m M')⁻¹ :=
    (lt_inv_comm₀ (kappa1_pos d hm1) hHM).mpr
      (bifurcationH_lt_inv_kappa1_of_lt_two hd hm1 hm2 hM'.le)
  have hlt : (bifurcationH d m M')⁻¹ < kappa2 d m :=
    kappa2_def d m ▸ inv_strictAnti₀ (bifurcationH_pos hd1 hm1 le_rfl) (hanti hM'.le le_rfl hM')
  filter_upwards [Ioo_mem_nhdsGT hgt] with κ hκ
  obtain ⟨hη, hHκ⟩ := etaSubcrit_spec hd hm1 hm2 ⟨hκ.1, hκ.2.trans hlt⟩
  have hHgt : bifurcationH d m M' < bifurcationH d m (etaSubcrit d m κ) :=
    hHκ ▸ (lt_inv_comm₀ hHM ((kappa1_pos d hm1).trans hκ.1)).mpr hκ.2
  exact (by by_contra! hge; exact not_le_of_gt hHgt (hanti.antitoneOn hM'.le hη.le hge) :
    etaSubcrit d m κ < M').le.trans (min_le_left _ _)

/-- As `κ → (kappa1 d m)⁺` (`2 ≤ d`, `1 < m < 2`), the centre-of-mass norm of
`equilSubcrit d m κ x₀` converges to `0`. -/
theorem tendsto_cmNorm_equilSubcrit_nhdsGT_kappa1 {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (x₀ : UnitSphere d) :
    Tendsto (fun κ ↦ ‖centerOfMass d (equilSubcrit d m κ x₀)‖) (𝓝[>] (kappa1 d m)) (𝓝 0) := by
  have hd1 : 1 ≤ d := by omega
  refine ((tendsto_fullSupportCMNorm_atBot hd1 hm1).comp
    (tendsto_etaSubcrit_nhdsGT_kappa1 hd hm1 hm2)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (kappa1_lt_kappa2_of_lt_two hd hm1 hm2)] with κ hκ
  obtain ⟨hη, hH⟩ := etaSubcrit_spec hd hm1 hm2 hκ; dsimp only [Function.comp_def]
  rw [equilSubcrit_of_mem_Ioc ⟨hκ.1, hκ.2.le⟩,
    centerOfMass_fullSupport_of_bifurcationH hd1 hm1 ((kappa1_pos d hm1).trans hκ.1)
      hη.le x₀ hH.symm, smul_norm_unitSphere (fullSupportCMNorm_pos d hm1 hη.le)]

private theorem etaSubcrit_ev_H {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2) :
    ∀ᶠ κ in 𝓝[>] (kappa1 d m), 0 < κ ∧ bifurcationH d m (etaSubcrit d m κ) = κ⁻¹ := by
  filter_upwards [Ioo_mem_nhdsGT (kappa1_lt_kappa2_of_lt_two hd hm1 hm2)] with κ hκ
  exact ⟨(kappa1_pos d hm1).trans hκ.1, (etaSubcrit_spec hd hm1 hm2 hκ).2⟩

/-- As `κ → (kappa1 d m)⁺` (`2 ≤ d`, `1 < m < 2`), `lamSubcrit d m κ → lambdaUni d m`. -/
theorem tendsto_lamSubcrit_nhdsGT_kappa1 {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) : Tendsto (lamSubcrit d m) (𝓝[>] (kappa1 d m)) (𝓝 (lambdaUni d m)) := by
  refine ((fullSupport_tendsto_uniform_of_tendsto_atBot (by omega) hm1
    (tendsto_etaSubcrit_nhdsGT_kappa1 hd hm1 hm2) (etaSubcrit_ev_H hd hm1 hm2)).1).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (kappa1_lt_kappa2_of_lt_two hd hm1 hm2)] with κ hκ
  rw [lamSubcrit_def, ite_eq_right (not_le.mpr hκ.1), ite_eq_left hκ.2.le]

/-- Uniform convergence `equilSubcrit d m κ x₀ → uniformDensity d` as `κ → (kappa1 d m)⁺`
(`2 ≤ d`, `1 < m < 2`). -/
theorem tendsto_equilSubcrit_uniform_nhdsGT_kappa1 {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (x₀ : UnitSphere d) :
    ∀ ε > 0, ∀ᶠ κ in 𝓝[>] (kappa1 d m), ∀ x : UnitSphere d,
      |equilSubcrit d m κ x₀ x - uniformDensity d x| < ε := fun ε hε ↦ by
  filter_upwards [(fullSupport_tendsto_uniform_of_tendsto_atBot (by omega) hm1
      (tendsto_etaSubcrit_nhdsGT_kappa1 hd hm1 hm2) (etaSubcrit_ev_H hd hm1 hm2)).2 x₀ ε hε,
    Ioo_mem_nhdsGT (kappa1_lt_kappa2_of_lt_two hd hm1 hm2)] with κ hbd hκ x
  rw [equilSubcrit_of_mem_Ioc ⟨hκ.1, hκ.2.le⟩]; exact hbd x

/-- As `κ → +∞` (`2 ≤ d`, `1 < m < 2`), `phiSubcrit d m κ → 0`. -/
theorem tendsto_phiSubcrit_atTop {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2) :
    Tendsto (phiSubcrit d m) atTop (𝓝 0) :=
  (tendsto_nhdsGT_zero_of_strictMono_F (by omega) hm1 ⟨Real.pi_pos, le_rfl⟩
    (strictMonoOn_bifurcationF_of_lt_two (by omega) hm1 hm2)
    (fun _ hκ ↦ phiSubcrit_spec hd hm1 hm2 hκ)).mono_right nhdsWithin_le_nhds

/-- As `κ → +∞` (`2 ≤ d`, `1 < m < 2`), `‖centerOfMass d (equilSubcrit d m κ x₀)‖ → 1`. -/
theorem tendsto_cmNorm_equilSubcrit_atTop {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (x₀ : UnitSphere d) :
    Tendsto (fun κ ↦ ‖centerOfMass d (equilSubcrit d m κ x₀)‖) atTop (𝓝 1) := by
  have hd1 : 1 ≤ d := by omega
  refine ((tendsto_capCMNorm_nhdsGT_zero d hm1).comp (tendsto_nhdsGT_zero_of_strictMono_F hd1 hm1
    ⟨Real.pi_pos, le_rfl⟩ (strictMonoOn_bifurcationF_of_lt_two hd1 hm1 hm2)
    (fun _ hκ ↦ phiSubcrit_spec hd hm1 hm2 hκ))).congr' ?_
  filter_upwards [eventually_gt_atTop (kappa2 d m)] with κ hκ
  obtain ⟨hφ, hF⟩ := phiSubcrit_spec hd hm1 hm2 hκ; dsimp only [Function.comp_def]
  rw [equilSubcrit_of_kappa2_lt hd hm1 hm2 hκ,
    centerOfMass_strictSupport_of_bifurcationF hd1 hm1 ((kappa2_pos hd1 hm1).trans hκ)
      hφ x₀ hF.symm, smul_norm_unitSphere (capCMNorm_pos d hm1 hφ)]

/-- Complete bifurcation, support-transition, and global-minimization classification for `2 ≤ d`
and `1 < m < 2` across `(0, κ₁]`, `(κ₁, κ₂)`, and `(κ₂, +∞)`. -/
theorem prop_bifurcation_of_lt_two {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (x₀ : UnitSphere d) :
    kappa1 d m < kappa2 d m ∧
      (∀ κ ∈ Ioc 0 (kappa1 d m), IsGlobalEnergyMinimizer d m κ (uniformDensity d) ∧
        ∀ ρ lam, IsCanonicalEquilibrium d m κ ρ lam ↔
          ρ = uniformDensity d ∧ lam = lambdaUni d m) ∧
      (∀ κ ∈ Ioo (kappa1 d m) (kappa2 d m), tsupport (equilSubcrit d m κ x₀) = univ ∧
        IsGlobalEnergyMinimizer d m κ (equilSubcrit d m κ x₀) ∧
        ∀ ρ lam, (IsCanonicalEquilibrium d m κ ρ lam ∧ ρ ≠ uniformDensity d ∧
            centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) ↔
          ρ = equilSubcrit d m κ x₀ ∧ lam = lamSubcrit d m κ) ∧
      (∀ κ > kappa2 d m, tsupport (equilSubcrit d m κ x₀) = closedCap x₀ (phiSubcrit d m κ) ∧
        tsupport (equilSubcrit d m κ x₀) ≠ univ ∧
        IsGlobalEnergyMinimizer d m κ (equilSubcrit d m κ x₀) ∧
        ∀ ρ lam, (IsCanonicalEquilibrium d m κ ρ lam ∧ ρ ≠ uniformDensity d ∧
            centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) ↔
          ρ = equilSubcrit d m κ x₀ ∧ lam = lamSubcrit d m κ) :=
  ⟨kappa1_lt_kappa2_of_lt_two hd hm1 hm2,
    fun _ hκ ↦ ⟨isGlobalEnergyMinimizer_uniformDensity_of_lt_two hd hm1 hm2 hκ.2,
      fun _ _ ↦ unique_canonicalEquilibrium_of_le_kappa1 hd hm1 hm2 hκ.1 hκ.2⟩,
    fun _ hκ ↦ ⟨tsupport_equilSubcrit_of_mem_Ioc hd hm1 hm2 ⟨hκ.1, hκ.2.le⟩ x₀,
      isGlobalEnergyMinimizer_equilSubcrit hd hm1 hm2 hκ.1 x₀,
      fun _ _ ↦ unique_canonicalEquilibrium_subcrit_of_kappa1_lt hd hm1 hm2 hκ.1 x₀⟩,
    fun _ hκ ↦
      let ⟨hts, hne⟩ := tsupport_equilSubcrit_of_kappa2_lt hd hm1 hm2 hκ x₀
      let hk1 := (kappa1_lt_kappa2_of_lt_two hd hm1 hm2).trans hκ
      ⟨hts, hne, isGlobalEnergyMinimizer_equilSubcrit hd hm1 hm2 hk1 x₀,
        fun _ _ ↦ unique_canonicalEquilibrium_subcrit_of_kappa1_lt hd hm1 hm2 hk1 x₀⟩⟩

end Papers.arxiv_2608_26415
