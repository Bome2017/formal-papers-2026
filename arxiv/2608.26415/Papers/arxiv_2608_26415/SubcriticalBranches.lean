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

public import Papers.arxiv_2608_26415.FirstOrderStability
public import Papers.arxiv_2608_26415.FullSupportMonotonicity
public import Papers.arxiv_2608_26415.CapMonotonicity
public import Papers.arxiv_2608_26415.SecondOrderFunctional

/-!
# Canonical Equilibrium Parameters and Subcritical Bifurcation Branches (`S^d`)

Parameter-consistency characterization of canonical equilibria across all `m > 1`, shared
asymptotic limits along full-support and cap-supported branches, and the explicit subcritical
(`1 < m < 2`) equilibrium branch `equilSubcrit` with uniqueness on `S^d ⊆ ℝ^(d + 1)`, formalized
in Lean under standard Lean axioms.

## Main declarations

* **Boundary coincidence and equilibrium parameter equivalence**:
  `strictSupportProfile_pi_eq_fullSupportProfile_neg_one`,
  `strictSupportProfile_pi_capCMNorm_eq_fullSupportProfile_neg_one`,
  `canonicalEquilibrium_eq_uniformDensity_iff`, `canonicalEquilibrium_params_iff`.
* **Branch-inversion and near-uniform asymptotic bridges**:
  `tendsto_nhdsGT_zero_of_strictMono_F`, `fullSupport_tendsto_uniform_of_tendsto_atBot`.
* **Subcritical (`1 < m < 2`) equilibrium branch and uniqueness**:
  `etaSubcrit`, `etaSubcrit_spec`, `etaSubcrit_spec_Ioc`, `etaSubcrit_unique`, `phiSubcrit`,
  `phiSubcrit_spec`, `phiSubcrit_unique`, `equilSubcrit`, `lamSubcrit`,
  `equilSubcrit_of_le_kappa1`, `equilSubcrit_of_mem_Ioc`, `equilSubcrit_kappa2`,
  `equilSubcrit_of_kappa2_lt`, `isCanonicalEquilibrium_equilSubcrit`,
  `tsupport_equilSubcrit_of_mem_Ioc`, `tsupport_equilSubcrit_of_kappa2_lt`,
  `bifurcationH_lt_inv_kappa1_of_lt_two`, `unique_canonicalEquilibrium_of_le_kappa1`,
  `unique_canonicalEquilibrium_subcrit_of_kappa1_lt`.

## Source correspondence

* `main.tex` (`arXiv:2608.26415v1`), Subsection 2.2: Proposition 2.2 and Remark 2.1.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_26415

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### 1. Boundary Coincidence and Converse Consistency Bridge -/

/-- At `φ = π`, `strictSupportProfile` coincides pointwise with `fullSupportProfile` at `η = -1`. -/
theorem strictSupportProfile_pi_eq_fullSupportProfile_neg_one (d : ℕ) (m κ s : ℝ)
    (x₀ : UnitSphere d) :
    strictSupportProfile d m κ s Real.pi x₀ = fullSupportProfile d m κ s (-1) x₀ := by
  ext x; rw [strictSupportProfile_def, fullSupportProfile_def,
    ite_eq_left (colatitude_mem_Icc x₀ x).2, Real.cos_pi]

/-- At `φ = π` and `η = -1`, the cap-supported and full-support profiles with canonical
centre-of-mass norms coincide identically. -/
theorem strictSupportProfile_pi_capCMNorm_eq_fullSupportProfile_neg_one (d : ℕ) (m κ : ℝ)
    (x₀ : UnitSphere d) :
    strictSupportProfile d m κ (capCMNorm d m Real.pi) Real.pi x₀ =
      fullSupportProfile d m κ (fullSupportCMNorm d m (-1)) (-1) x₀ := by
  rw [capCMNorm_pi_eq_fullSupportCMNorm_neg_one,
    strictSupportProfile_pi_eq_fullSupportProfile_neg_one]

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

private theorem fullSupport_params_of_prob_cm {d : ℕ} (hd : 1 ≤ d) {m κ s η : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hs : 0 < s) (hη : η ≤ -1) {x₀ : UnitSphere d}
    (hprob : IsProbDensity d (fullSupportProfile d m κ s η x₀))
    (hcm : centerOfMass d (fullSupportProfile d m κ s η x₀) = s • (x₀ : AmbientSpace d)) :
    s = fullSupportCMNorm d m η ∧ κ⁻¹ = bifurcationH d m η := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hfac : 0 ≤ (m - 1) * κ * s / m := by positivity
  have hm0 : Measurable (fun z : ℝ ↦ (((m - 1) * κ * s / m) * (z - η)) ^ (1 / (m - 1))) :=
    (measurable_const.mul (measurable_id.sub measurable_const)).pow_const _
  have hpull : ∀ w : ℝ → ℝ, (∫ θ in (0 : ℝ)..Real.pi,
      (((m - 1) * κ * s / m) * (Real.cos θ - η)) ^ (1 / (m - 1)) * w θ) =
      ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * ∫ θ in (0 : ℝ)..Real.pi,
        (Real.cos θ - η) ^ (1 / (m - 1)) * w θ := fun w ↦ by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      rw [Real.mul_rpow hfac (by linarith [Real.neg_one_le_cos θ])]; ring
  have h1 : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      fullSupportDenom d m η = 1 := by
    have hi := hprob.integral_eq_one; simp_rw [fullSupportProfile_eq_inner] at hi
    rwa [integral_sphereMeasure_zonal hd x₀ hm0.aestronglyMeasurable,
      hpull (fun θ ↦ Real.sin θ ^ (d - 1)), ← mul_assoc] at hi
  have hs_eq : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      fullSupportNumer d m η = s := by
    have hin : ⟪(x₀ : AmbientSpace d), centerOfMass d (fullSupportProfile d m κ s η x₀)⟫ = s := by
      rw [hcm, real_inner_smul_right, inner_self_unitSphere, mul_one]
    rw [centerOfMass_def, inner_firstMoment_left (x₀ : AmbientSpace d) hprob.integrable] at hin
    simp_rw [fullSupportProfile_eq_inner] at hin
    rw [integral_sphereMeasure_zonal hd x₀ (g := fun z ↦
        (((m - 1) * κ * s / m) * (z - η)) ^ (1 / (m - 1)) * z)
        (hm0.mul measurable_id).aestronglyMeasurable] at hin
    have hc : (∫ θ in (0 : ℝ)..Real.pi, (((m - 1) * κ * s / m) * (Real.cos θ - η)) ^
        (1 / (m - 1)) * Real.cos θ * Real.sin θ ^ (d - 1)) =
        ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * fullSupportNumer d m η := by
      rw [show (∫ θ in (0 : ℝ)..Real.pi, (((m - 1) * κ * s / m) * (Real.cos θ - η)) ^
          (1 / (m - 1)) * Real.cos θ * Real.sin θ ^ (d - 1)) =
          ∫ θ in (0 : ℝ)..Real.pi, (((m - 1) * κ * s / m) * (Real.cos θ - η)) ^ (1 / (m - 1)) *
            (Real.sin θ ^ (d - 1) * Real.cos θ) from intervalIntegral.integral_congr fun _ _ ↦ by
              ring, hpull, fullSupportNumer_def]
      congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rwa [hc, ← mul_assoc] at hin
  exact (fullSupport_consistency_iff hd hm hκ hs hη).mp ⟨h1, hs_eq⟩

private theorem strictSupport_params_of_prob_cm {d : ℕ} (hd : 1 ≤ d) {m κ s φ : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hs : 0 < s) (hφ : φ ∈ Ioo 0 Real.pi) {x₀ : UnitSphere d}
    (hprob : IsProbDensity d (strictSupportProfile d m κ s φ x₀))
    (hcm : centerOfMass d (strictSupportProfile d m κ s φ x₀) = s • (x₀ : AmbientSpace d)) :
    s = capCMNorm d m φ ∧ κ⁻¹ = bifurcationF d m φ := by
  have hφc : φ ∈ Icc 0 Real.pi := ⟨hφ.1.le, hφ.2.le⟩
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hfac : 0 ≤ (m - 1) * κ * s / m := by positivity
  have hm0 : Measurable (fun z : ℝ ↦
      (((m - 1) * κ * s / m) * max 0 (z - Real.cos φ)) ^ (1 / (m - 1))) :=
    (measurable_const.mul (measurable_const.max (measurable_id.sub measurable_const))).pow_const _
  have hcompl0 : ∀ x ∉ closedCap x₀ φ, strictSupportProfile d m κ s φ x₀ x = 0 := fun x hx ↦ by
    rw [strictSupportProfile_def, ite_eq_right_iff]; exact fun h ↦ (hx (mem_closedCap.mpr h)).elim
  have hpull : ∀ w : ℝ → ℝ, (∫ θ in (0 : ℝ)..φ, (((m - 1) * κ * s / m) *
        max 0 (Real.cos θ - Real.cos φ)) ^ (1 / (m - 1)) * w θ) =
      ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * ∫ θ in (0 : ℝ)..φ,
        (Real.cos θ - Real.cos φ) ^ (1 / (m - 1)) * w θ := fun w ↦ by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hφ.1.le,
      intervalIntegral.integral_of_le hφ.1.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
    have hc : 0 ≤ Real.cos θ - Real.cos φ :=
      sub_nonneg.mpr (Real.strictAntiOn_cos.antitoneOn ⟨hθ.1.le, hθ.2.trans hφ.2.le⟩ hφc hθ.2)
    rw [max_eq_right hc, Real.mul_rpow hfac hc]; ring
  have h1 : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      capDenom d m φ = 1 := by
    have hi := hprob.integral_eq_one
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl0] at hi
    simp_rw [strictSupportProfile_eq_max hm κ s hφc x₀] at hi
    rwa [setIntegral_closedCap_zonal hd x₀ hφc hm0.aestronglyMeasurable,
      hpull (fun θ ↦ Real.sin θ ^ (d - 1)), ← mul_assoc] at hi
  have hs_eq : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      capNumer d m φ = s := by
    have hin : ⟪(x₀ : AmbientSpace d), centerOfMass d (strictSupportProfile d m κ s φ x₀)⟫ = s := by
      rw [hcm, real_inner_smul_right, inner_self_unitSphere, mul_one]
    rw [centerOfMass_def, inner_firstMoment_left (x₀ : AmbientSpace d) hprob.integrable,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by rw [hcompl0 x hx, zero_mul])]
      at hin
    simp_rw [strictSupportProfile_eq_max hm κ s hφc x₀] at hin
    rw [setIntegral_closedCap_zonal hd x₀ hφc (g := fun z ↦
        (((m - 1) * κ * s / m) * max 0 (z - Real.cos φ)) ^ (1 / (m - 1)) * z)
        (hm0.mul measurable_id).aestronglyMeasurable] at hin
    have hc : (∫ θ in (0 : ℝ)..φ, (((m - 1) * κ * s / m) *
        max 0 (Real.cos θ - Real.cos φ)) ^ (1 / (m - 1)) * Real.cos θ * Real.sin θ ^ (d - 1)) =
        ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * capNumer d m φ := by
      rw [show (∫ θ in (0 : ℝ)..φ, (((m - 1) * κ * s / m) *
          max 0 (Real.cos θ - Real.cos φ)) ^ (1 / (m - 1)) * Real.cos θ * Real.sin θ ^ (d - 1)) =
          ∫ θ in (0 : ℝ)..φ, (((m - 1) * κ * s / m) *
            max 0 (Real.cos θ - Real.cos φ)) ^ (1 / (m - 1)) * (Real.sin θ ^ (d - 1) * Real.cos θ)
          from intervalIntegral.integral_congr fun _ _ ↦ by ring, hpull, capNumer_def]
      congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rwa [hc, ← mul_assoc] at hin
  exact (strictSupport_consistency_iff hd hm hκ hs hφ).mp ⟨h1, hs_eq⟩

/-- A canonical equilibrium (`2 ≤ d`, `1 < m`, `0 < κ`) equals `uniformDensity d` iff its centre of
mass vanishes. -/
theorem canonicalEquilibrium_eq_uniformDensity_iff {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ}
    (hm : 1 < m) (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} (hρ : IsCanonicalEquilibrium d m κ ρ lam) :
    ρ = uniformDensity d ↔ centerOfMass d ρ = 0 := by
  refine ⟨fun h ↦ h ▸ centerOfMass_uniformDensity d, fun hcm0 ↦ ?_⟩
  rcases canonicalEquilibrium_dichotomy hd hm hκ (x₀ := northPole d) hρ
      (by simp [hcm0]) with ⟨_, rfl, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩
  · rfl
  all_goals (rw [hcm0, norm_zero] at hs; exact (lt_irrefl 0 hs).elim)

/-- Complete parameter characterization of canonical equilibria (`2 ≤ d`, `1 < m`, `0 < κ`) aligned
along `x₀`: uniform, full-support (`η ≤ -1`), or strict-support (`φ ∈ (0, π)`). -/
theorem canonicalEquilibrium_params_iff {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d} :
    (IsCanonicalEquilibrium d m κ ρ lam ∧
        centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) ↔
      (ρ = uniformDensity d ∧ lam = lambdaUni d m ∧ centerOfMass d ρ = 0) ∨
      (∃ η ≤ -1, bifurcationH d m η = κ⁻¹ ∧ ‖centerOfMass d ρ‖ = fullSupportCMNorm d m η ∧
        lam = -(κ * fullSupportCMNorm d m η * η) ∧
        ρ = fullSupportProfile d m κ (fullSupportCMNorm d m η) η x₀) ∨
      (∃ φ ∈ Ioo 0 Real.pi, bifurcationF d m φ = κ⁻¹ ∧ ‖centerOfMass d ρ‖ = capCMNorm d m φ ∧
        lam = -(κ * capCMNorm d m φ * Real.cos φ) ∧
        ρ = strictSupportProfile d m κ (capCMNorm d m φ) φ x₀) := by
  have hd1 : 1 ≤ d := by omega
  constructor
  · rintro ⟨hρ, hcm⟩
    rcases canonicalEquilibrium_dichotomy hd hm hκ hρ hcm with
      ⟨hcm0, rfl, rfl⟩ | ⟨hs, hη, hρ_fs, _⟩ | ⟨hs, hη_gt, hη_lt, hρ_ss, _, _⟩
    · exact Or.inl ⟨rfl, rfl, hcm0⟩
    · obtain ⟨hs_val, hH⟩ := fullSupport_params_of_prob_cm hd1 hm hκ hs hη
        (hρ_fs ▸ hρ.isProbDensity) (hρ_fs ▸ hcm)
      refine Or.inr (Or.inl ⟨-lam / (κ * ‖centerOfMass d ρ‖), hη, hH.symm, hs_val, ?_,
        hs_val ▸ hρ_fs⟩)
      rw [← hs_val]; field_simp [(mul_pos hκ hs).ne']
    · let φ := Real.arccos (-lam / (κ * ‖centerOfMass d ρ‖))
      have hcos : Real.cos φ = -lam / (κ * ‖centerOfMass d ρ‖) :=
        Real.cos_arccos hη_gt.le hη_lt.le
      have hφ : φ ∈ Ioo 0 Real.pi := ⟨Real.arccos_pos.mpr hη_lt,
        lt_of_le_of_ne (Real.arccos_le_pi _) fun heq ↦ by
          have : Real.cos φ = -1 := by rw [heq, Real.cos_pi]
          linarith⟩
      obtain ⟨hs_val, hF⟩ := strictSupport_params_of_prob_cm hd1 hm hκ hs hφ
        (hρ_ss ▸ hρ.isProbDensity) (hρ_ss ▸ hcm)
      refine Or.inr (Or.inr ⟨φ, hφ, hF.symm, hs_val, ?_, hs_val ▸ hρ_ss⟩)
      rw [hcos, ← hs_val]; field_simp [(mul_pos hκ hs).ne']
  · rintro (⟨rfl, rfl, _⟩ | ⟨η, hη, hH, _, rfl, rfl⟩ | ⟨φ, hφ, hF, _, rfl, rfl⟩)
    · exact ⟨isCanonicalEquilibrium_uniformDensity d hm κ, by simp⟩
    · refine ⟨by simpa [neg_mul] using
        isCanonicalEquilibrium_fullSupport_of_bifurcationH hd1 hm hκ hη x₀ hH.symm, ?_⟩
      rw [centerOfMass_fullSupport_of_bifurcationH hd1 hm hκ hη x₀ hH.symm,
        smul_norm_unitSphere (fullSupportCMNorm_pos d hm hη)]
    · refine ⟨by simpa [neg_mul] using
        isCanonicalEquilibrium_strictSupport_of_bifurcationF hd1 hm hκ hφ x₀ hF.symm, ?_⟩
      rw [centerOfMass_strictSupport_of_bifurcationF hd1 hm hκ hφ x₀ hF.symm,
        smul_norm_unitSphere (capCMNorm_pos d hm hφ)]

/-! ### 2. Shared Branch-Inversion and Asymptotic Bridges -/

private theorem sInf_spec_of_existsUnique {P : ℝ → Prop} (h : ∃! x, P x) :
    P (sInf {x | P x}) ∧ ∀ y, P y → y = sInf {x | P x} := by
  obtain ⟨x₀, hx₀, huniq⟩ := h
  rw [show {x | P x} = {x₀} from Set.ext fun x ↦ ⟨huniq x, fun hx ↦ hx ▸ hx₀⟩, csInf_singleton]
  exact ⟨hx₀, huniq⟩

/-- Right-hand convergence `φ(κ) → 0⁺` as `κ → +∞` along a branch solving
`bifurcationF d m (φ κ) = κ⁻¹` on an interval `[0, b]` where `bifurcationF d m` is strictly
increasing. -/
theorem tendsto_nhdsGT_zero_of_strictMono_F {d : ℕ} (hd : 1 ≤ d) {m b κ₀ : ℝ}
    (hm : 1 < m) (hb : b ∈ Ioc 0 Real.pi) (hmono : StrictMonoOn (bifurcationF d m) (Icc 0 b))
    {φf : ℝ → ℝ} (hspec : ∀ κ > κ₀, φf κ ∈ Ioo 0 b ∧ bifurcationF d m (φf κ) = κ⁻¹) :
    Tendsto φf atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_,
    (eventually_gt_atTop κ₀).mono fun κ hκ ↦ (hspec κ hκ).1.1⟩
  let a := min (ε / 2) (b / 2)
  have ha_pos : 0 < a := lt_min (half_pos hε) (half_pos hb.1)
  have ha_lt : a < b := (min_le_right _ _).trans_lt (half_lt_self hb.1)
  have hFa := bifurcationF_pos hd hm ⟨ha_pos, ha_lt.trans_le hb.2⟩
  filter_upwards [eventually_gt_atTop (max κ₀ (bifurcationF d m a)⁻¹)] with κ hκ
  obtain ⟨hφ, hF⟩ := hspec κ ((le_max_left _ _).trans_lt hκ)
  have hF_lt : bifurcationF d m (φf κ) < bifurcationF d m a := by
    have hgt := (le_max_right κ₀ _).trans_lt hκ
    rw [hF]; exact (inv_lt_comm₀ ((inv_pos.mpr hFa).trans hgt) hFa).mpr hgt
  have hlt : φf κ < a := by
    by_contra! hge
    exact not_le_of_gt hF_lt (hmono.monotoneOn ⟨ha_pos.le, ha_lt.le⟩ ⟨hφ.1.le, hφ.2.le⟩ hge)
  rw [Real.dist_0_eq_abs, abs_of_pos hφ.1]; linarith [min_le_left (ε / 2) (b / 2)]

/-- Along any filter where `η(κ) → -∞` and `bifurcationH d m (η κ) = κ⁻¹`, the associated
Lagrange multiplier converges to `lambdaUni d m` and `fullSupportProfile` converges uniformly on
`UnitSphere d` to `uniformDensity d`. -/
theorem fullSupport_tendsto_uniform_of_tendsto_atBot {d : ℕ} (hd : 1 ≤ d) {m : ℝ}
    (hm : 1 < m) {l : Filter ℝ} {ηf : ℝ → ℝ} (hη : Tendsto ηf l atBot)
    (hH : ∀ᶠ κ in l, 0 < κ ∧ bifurcationH d m (ηf κ) = κ⁻¹) :
    Tendsto (fun κ ↦ -(κ * fullSupportCMNorm d m (ηf κ) * ηf κ)) l (𝓝 (lambdaUni d m)) ∧
      ∀ x₀ : UnitSphere d, ∀ ε > 0, ∀ᶠ κ in l, ∀ x : UnitSphere d,
        |fullSupportProfile d m κ (fullSupportCMNorm d m (ηf κ)) (ηf κ) x₀ x -
          uniformDensity d x| < ε := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  let p := 1 / (m - 1); have hp : 0 < p := one_div_pos.mpr hm1
  have hV := TauCeti.roundSphereVolume_pos d
  let J₀ : ℝ → ℝ := fun u ↦
    ∫ θ in (0 : ℝ)..Real.pi, (1 + u * Real.cos θ) ^ p * Real.sin θ ^ (d - 1)
  have hAJ0 : Metric.unitSphereArea d * J₀ 0 = TauCeti.roundSphereVolume d := by
    have hz := integral_sphereMeasure_zonal hd (northPole d) (g := fun _ ↦ (1 : ℝ))
      measurable_const.aestronglyMeasurable
    simp only [one_mul, integral_const, smul_eq_mul, sphereMeasure_real_univ, mul_one] at hz
    simpa [J₀] using hz.symm
  have hJ0_lim : Tendsto J₀ (𝓝 0) (𝓝 (J₀ 0)) := by
    have hbd (s : ℝ) : Tendsto (fun u : ℝ ↦ (1 + s * |u|) ^ p * J₀ 0) (𝓝 0) (𝓝 (J₀ 0)) := by
      have hc : Continuous (fun u : ℝ ↦ (1 + s * |u|) ^ p * J₀ 0) :=
        ((continuous_const.add (continuous_const.mul continuous_abs)).rpow_const
          fun _ ↦ Or.inr hp.le).mul continuous_const
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
    have hmono_int : ∀ u, |u| < 1 / 2 →
        (1 - |u|) ^ p * J₀ 0 ≤ J₀ u ∧ J₀ u ≤ (1 + |u|) ^ p * J₀ 0 := fun u hu ↦ by
      have hci : IntervalIntegrable (fun θ ↦ (1 + u * Real.cos θ) ^ p * Real.sin θ ^ (d - 1))
          volume 0 Real.pi :=
        (((continuous_const.add (continuous_const.mul Real.continuous_cos)).rpow_const
          fun _ ↦ Or.inr hp.le).mul (Real.continuous_sin.pow _)).intervalIntegrable _ _
      have hcb : ∀ c : ℝ, IntervalIntegrable (fun θ ↦ c * Real.sin θ ^ (d - 1)) volume 0 Real.pi :=
        fun c ↦ (continuous_const.mul (Real.continuous_sin.pow _)).intervalIntegrable _ _
      have huc : ∀ θ, |u * Real.cos θ| ≤ |u| := fun θ ↦ by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)
      dsimp only [J₀]; simp only [zero_mul, add_zero, Real.one_rpow, one_mul]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      exact ⟨intervalIntegral.integral_mono_on Real.pi_pos.le (hcb _) hci fun θ hθ ↦
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by linarith) (by linarith [(abs_le.mp (huc θ)).1]) hp.le)
            (pow_nonneg (Real.sin_nonneg_of_mem_Icc hθ) _),
        intervalIntegral.integral_mono_on Real.pi_pos.le hci (hcb _) fun θ hθ ↦
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by linarith [(abs_le.mp (huc θ)).1])
              (by linarith [(abs_le.mp (huc θ)).2]) hp.le)
            (pow_nonneg (Real.sin_nonneg_of_mem_Icc hθ) _)⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hbd (-1)) (hbd 1) ?_ ?_
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
      rw [Metric.mem_ball, Real.dist_0_eq_abs] at hu
      simpa [sub_eq_add_neg] using (hmono_int u hu).1
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
      rw [Metric.mem_ball, Real.dist_0_eq_abs] at hu; simpa using (hmono_int u hu).2
  have hu_lim : Tendsto (fun κ ↦ (-ηf κ)⁻¹) l (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop).comp hη
  have hAJ_lim : Tendsto (fun κ ↦ Metric.unitSphereArea d * J₀ (-ηf κ)⁻¹) l
      (𝓝 (TauCeti.roundSphereVolume d)) := hAJ0 ▸ (hJ0_lim.comp hu_lim).const_mul _
  have hcore : ∀ᶠ κ in l, 0 < Metric.unitSphereArea d * J₀ (-ηf κ)⁻¹ ∧ ηf κ < -2 ∧
      (-ηf κ)⁻¹ ∈ Ioo (0 : ℝ) (1 / 2) ∧
      (((m - 1) * κ * fullSupportCMNorm d m (ηf κ) / m) * (-ηf κ)) ^ p =
        1 / (Metric.unitSphereArea d * J₀ (-ηf κ)⁻¹) ∧
      ∀ (x₀ x : UnitSphere d),
        fullSupportProfile d m κ (fullSupportCMNorm d m (ηf κ)) (ηf κ) x₀ x =
          (1 + (-ηf κ)⁻¹ * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) ^ p /
            (Metric.unitSphereArea d * J₀ (-ηf κ)⁻¹) := by
    filter_upwards [hH, hη.eventually (eventually_lt_atBot (-2 : ℝ)),
      hAJ_lim.eventually (Ioi_mem_nhds hV)] with κ ⟨hκ, hHκ⟩ hη2 hAJ_pos
    have hneg : 0 < -ηf κ := by linarith
    have hs := fullSupportCMNorm_pos d hm (by linarith : ηf κ ≤ -1)
    obtain ⟨h1, _⟩ := (fullSupport_consistency_iff hd hm hκ hs (by linarith)).mpr ⟨rfl, hHκ.symm⟩
    have hu_half : (-ηf κ)⁻¹ < 1 / 2 := by
      rw [inv_lt_comm₀ hneg (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num; linarith
    have hsplit : ∀ z : ℝ, z - ηf κ = (-ηf κ) * (1 + (-ηf κ)⁻¹ * z) := fun z ↦ by
      rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hneg.ne', one_mul]; ring
    have hden_eq : fullSupportDenom d m (ηf κ) = (-ηf κ) ^ p * J₀ (-ηf κ)⁻¹ := by
      rw [fullSupportDenom_def]; dsimp only [J₀, p]; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have h : -(-ηf κ)⁻¹ ≤ (-ηf κ)⁻¹ * Real.cos θ := by
        nlinarith [Real.neg_one_le_cos θ, inv_pos.mpr hneg]
      rw [hsplit (Real.cos θ), Real.mul_rpow hneg.le (by linarith), mul_assoc]
    have hγ : 0 ≤ (m - 1) * κ * fullSupportCMNorm d m (ηf κ) / m := by positivity
    have hprod : (((m - 1) * κ * fullSupportCMNorm d m (ηf κ) / m) * (-ηf κ)) ^ p =
        1 / (Metric.unitSphereArea d * J₀ (-ηf κ)⁻¹) := by
      rw [Real.mul_rpow hγ hneg.le]; rw [hden_eq] at h1
      exact eq_one_div_of_mul_eq_one_left (by dsimp only [p] at h1 ⊢; linarith)
    refine ⟨hAJ_pos, hη2, ⟨inv_pos.mpr hneg, hu_half⟩, hprod, fun x₀ x ↦ ?_⟩
    have h : -(-ηf κ)⁻¹ ≤ (-ηf κ)⁻¹ * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ := by
      nlinarith [(inner_unitSphere_mem_Icc x₀ x).1, inv_pos.mpr hneg]
    rw [fullSupportProfile_eq_inner, hsplit, ← mul_assoc,
      Real.mul_rpow (mul_nonneg hγ hneg.le) (by linarith)]
    change (((m - 1) * κ * fullSupportCMNorm d m (ηf κ) / m) * (-ηf κ)) ^ p * _ = _
    rw [hprod, one_div_mul_eq_div]
  refine ⟨?_, fun x₀ ε hε ↦ ?_⟩
  · refine (show Tendsto (fun κ ↦ (m / (m - 1)) /
        (Metric.unitSphereArea d * J₀ (-ηf κ)⁻¹) ^ (m - 1)) l (𝓝 (lambdaUni d m)) by
      rw [lambdaUni_def]
      exact tendsto_const_nhds.div ((Real.continuousAt_rpow_const _ _
        (Or.inl hV.ne')).tendsto.comp hAJ_lim) (Real.rpow_pos_of_pos hV _).ne').congr' ?_
    filter_upwards [hcore, hH] with κ ⟨hAJ_pos, hη2, _, hprod, _⟩ ⟨hκ, _⟩
    have hneg : 0 < -ηf κ := by linarith
    have hs := fullSupportCMNorm_pos d hm (by linarith : ηf κ ≤ -1)
    have hbase : 0 ≤ ((m - 1) * κ * fullSupportCMNorm d m (ηf κ) / m) * (-ηf κ) := by positivity
    have hrpow := congrArg (fun t : ℝ ↦ t ^ (m - 1)) hprod
    rw [← Real.rpow_mul hbase, show p * (m - 1) = 1 from one_div_mul_cancel hm1.ne',
      Real.rpow_one, Real.div_rpow zero_le_one hAJ_pos.le, Real.one_rpow] at hrpow
    have hm0 : m ≠ 0 := by linarith
    have h1 : -(κ * fullSupportCMNorm d m (ηf κ) * ηf κ) =
        (m / (m - 1)) * (((m - 1) * κ * fullSupportCMNorm d m (ηf κ) / m) * (-ηf κ)) := by
      field_simp [hm1.ne', hm0]
    change (m / (m - 1)) / (Metric.unitSphereArea d * J₀ (-ηf κ)⁻¹) ^ (m - 1) = _
    rw [h1, hrpow, mul_one_div]
  · have hpm (s : ℝ) : Tendsto (fun κ ↦ (1 + s * (-ηf κ)⁻¹) ^ p /
        (Metric.unitSphereArea d * J₀ (-ηf κ)⁻¹)) l (𝓝 (1 / TauCeti.roundSphereVolume d)) := by
      have hc : ContinuousAt (fun u : ℝ ↦ (1 + s * u) ^ p) 0 :=
        ((continuous_const.add (continuous_const.mul continuous_id)).rpow_const
          fun _ ↦ Or.inr hp.le).continuousAt
      exact (by simpa only [Function.comp_def, mul_zero, add_zero, Real.one_rpow] using
        hc.tendsto.comp hu_lim : Tendsto (fun κ ↦ (1 + s * (-ηf κ)⁻¹) ^ p) l (𝓝 1)).div
        hAJ_lim hV.ne'
    filter_upwards [hcore,
      (hpm (-1)).eventually (Ioo_mem_nhds (by linarith : 1 / TauCeti.roundSphereVolume d - ε < _)
        (by linarith : _ < 1 / TauCeti.roundSphereVolume d + ε)),
      (hpm 1).eventually (Ioo_mem_nhds (by linarith : 1 / TauCeti.roundSphereVolume d - ε < _)
        (by linarith : _ < 1 / TauCeti.roundSphereVolume d + ε))] with
      κ ⟨hAJ_pos, _, hu_mem, _, hprof⟩ hlo hhi x
    rw [hprof x₀ x, uniformDensity_apply, abs_lt]; have hz := inner_unitSphere_mem_Icc x₀ x
    have h1 := div_le_div_of_nonneg_right (Real.rpow_le_rpow (by linarith [hu_mem.2])
      (by nlinarith [hu_mem.1, hz.1] : 1 + (-1) * (-ηf κ)⁻¹ ≤
        1 + (-ηf κ)⁻¹ * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) hp.le) hAJ_pos.le
    have hba : 0 ≤ 1 + (-ηf κ)⁻¹ * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ := by
      nlinarith [hu_mem.1, hu_mem.2, hz.1]
    have hbb : 1 + (-ηf κ)⁻¹ * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ≤
        1 + 1 * (-ηf κ)⁻¹ := by nlinarith [hu_mem.1, hz.2]
    have h2 := div_le_div_of_nonneg_right (Real.rpow_le_rpow hba hbb hp.le) hAJ_pos.le
    exact ⟨by linarith [hlo.1], by linarith [hhi.2]⟩

/-! ### 3. Subcritical Regime (`1 < m < 2`): Equilibrium Branch and Uniqueness -/

/-- Full-support parameter `η_κ` for `1 < m < 2`: `-1` at `κ₂`, unique root `< -1` of
`bifurcationH d m η = κ⁻¹` on `(κ₁, κ₂)`. -/
def etaSubcrit (d : ℕ) (m κ : ℝ) : ℝ :=
  if κ = kappa2 d m then -1 else sInf {η : ℝ | η < -1 ∧ bifurcationH d m η = κ⁻¹}
/-- Definitional unfolding of `etaSubcrit`. -/
theorem etaSubcrit_def (d : ℕ) (m κ : ℝ) : etaSubcrit d m κ =
    if κ = kappa2 d m then -1 else sInf {η : ℝ | η < -1 ∧ bifurcationH d m η = κ⁻¹} := by rfl
@[simp] theorem etaSubcrit_kappa2 (d : ℕ) (m : ℝ) : etaSubcrit d m (kappa2 d m) = -1 := by
  simp [etaSubcrit_def]

/-- Specification of `etaSubcrit` on `(kappa1 d m, kappa2 d m)` (`2 ≤ d`, `1 < m < 2`). -/
theorem etaSubcrit_spec {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hκ : κ ∈ Ioo (kappa1 d m) (kappa2 d m)) :
    etaSubcrit d m κ < -1 ∧ bifurcationH d m (etaSubcrit d m κ) = κ⁻¹ := by
  rw [etaSubcrit_def, ite_eq_right hκ.2.ne]
  exact (sInf_spec_of_existsUnique (existsUnique_eta_bifurcationH_of_lt_two hd hm1 hm2 hκ)).1

/-- Specification of `etaSubcrit` on `(kappa1 d m, kappa2 d m]` (`2 ≤ d`, `1 < m < 2`). -/
theorem etaSubcrit_spec_Ioc {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hκ : κ ∈ Ioc (kappa1 d m) (kappa2 d m)) :
    etaSubcrit d m κ ≤ -1 ∧ bifurcationH d m (etaSubcrit d m κ) = κ⁻¹ := by
  rcases eq_or_lt_of_le hκ.2 with rfl | hlt
  · rw [etaSubcrit_kappa2, kappa2_def, inv_inv]; exact ⟨le_rfl, rfl⟩
  · exact let ⟨h1, h2⟩ := etaSubcrit_spec hd hm1 hm2 ⟨hκ.1, hlt⟩; ⟨h1.le, h2⟩

/-- Uniqueness of `etaSubcrit` on `(kappa1 d m, kappa2 d m)` (`2 ≤ d`, `1 < m < 2`). -/
theorem etaSubcrit_unique {d : ℕ} (hd : 2 ≤ d) {m κ η : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hκ : κ ∈ Ioo (kappa1 d m) (kappa2 d m)) (hη : η < -1) (hH : bifurcationH d m η = κ⁻¹) :
    η = etaSubcrit d m κ := by
  rw [etaSubcrit_def, ite_eq_right hκ.2.ne]
  exact (sInf_spec_of_existsUnique (existsUnique_eta_bifurcationH_of_lt_two hd hm1 hm2 hκ)).2
    η ⟨hη, hH⟩

/-- Cap radius `φ_κ` for `1 < m < 2`: `π` at `κ₂`, unique root in `(0, π)` of
`bifurcationF d m φ = κ⁻¹` for `κ₂ < κ`. -/
def phiSubcrit (d : ℕ) (m κ : ℝ) : ℝ :=
  if κ = kappa2 d m then Real.pi else sInf {φ ∈ Ioo 0 Real.pi | bifurcationF d m φ = κ⁻¹}
/-- Definitional unfolding of `phiSubcrit`. -/
theorem phiSubcrit_def (d : ℕ) (m κ : ℝ) : phiSubcrit d m κ =
    if κ = kappa2 d m then Real.pi else sInf {φ ∈ Ioo 0 Real.pi | bifurcationF d m φ = κ⁻¹} := by
  rfl
@[simp] theorem phiSubcrit_kappa2 (d : ℕ) (m : ℝ) : phiSubcrit d m (kappa2 d m) = Real.pi := by
  simp [phiSubcrit_def]

/-- Specification of `phiSubcrit` for `kappa2 d m < κ` (`2 ≤ d`, `1 < m < 2`). -/
theorem phiSubcrit_spec {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hκ : kappa2 d m < κ) :
    phiSubcrit d m κ ∈ Ioo 0 Real.pi ∧ bifurcationF d m (phiSubcrit d m κ) = κ⁻¹ := by
  rw [phiSubcrit_def, ite_eq_right hκ.ne']
  exact (sInf_spec_of_existsUnique
    (existsUnique_phi_bifurcationF_of_lt_two (by omega) hm1 hm2 hκ)).1

/-- Uniqueness of `phiSubcrit` for `kappa2 d m < κ` (`2 ≤ d`, `1 < m < 2`). -/
theorem phiSubcrit_unique {d : ℕ} (hd : 2 ≤ d) {m κ φ : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hκ : kappa2 d m < κ) (hφ : φ ∈ Ioo 0 Real.pi) (hF : bifurcationF d m φ = κ⁻¹) :
    φ = phiSubcrit d m κ := by
  rw [phiSubcrit_def, ite_eq_right hκ.ne']
  exact (sInf_spec_of_existsUnique
    (existsUnique_phi_bifurcationF_of_lt_two (by omega) hm1 hm2 hκ)).2 φ ⟨hφ, hF⟩

/-- Subcritical equilibrium branch `ρ_κ` (`1 < m < 2`) aligned along `x₀`. -/
def equilSubcrit (d : ℕ) (m κ : ℝ) (x₀ : UnitSphere d) : UnitSphere d → ℝ :=
  if κ ≤ kappa1 d m then uniformDensity d
  else if κ ≤ kappa2 d m then
    fullSupportProfile d m κ (fullSupportCMNorm d m (etaSubcrit d m κ)) (etaSubcrit d m κ) x₀
  else strictSupportProfile d m κ (capCMNorm d m (phiSubcrit d m κ)) (phiSubcrit d m κ) x₀
/-- Definitional unfolding of `equilSubcrit`. -/
theorem equilSubcrit_def (d : ℕ) (m κ : ℝ) (x₀ : UnitSphere d) :
    equilSubcrit d m κ x₀ =
      if κ ≤ kappa1 d m then uniformDensity d
      else if κ ≤ kappa2 d m then
        fullSupportProfile d m κ (fullSupportCMNorm d m (etaSubcrit d m κ)) (etaSubcrit d m κ) x₀
      else strictSupportProfile d m κ (capCMNorm d m (phiSubcrit d m κ)) (phiSubcrit d m κ) x₀ := by
  rfl

/-- Euler–Lagrange constant `λ_κ` associated with `equilSubcrit d m κ x₀` (`1 < m < 2`). -/
def lamSubcrit (d : ℕ) (m κ : ℝ) : ℝ :=
  if κ ≤ kappa1 d m then lambdaUni d m
  else if κ ≤ kappa2 d m then -(κ * fullSupportCMNorm d m (etaSubcrit d m κ) * etaSubcrit d m κ)
  else -(κ * capCMNorm d m (phiSubcrit d m κ) * Real.cos (phiSubcrit d m κ))
/-- Definitional unfolding of `lamSubcrit`. -/
theorem lamSubcrit_def (d : ℕ) (m κ : ℝ) : lamSubcrit d m κ =
    if κ ≤ kappa1 d m then lambdaUni d m
    else if κ ≤ kappa2 d m then -(κ * fullSupportCMNorm d m (etaSubcrit d m κ) * etaSubcrit d m κ)
    else -(κ * capCMNorm d m (phiSubcrit d m κ) * Real.cos (phiSubcrit d m κ)) := by rfl

/-- Unfolding of `equilSubcrit` for `κ ≤ kappa1 d m`. -/
theorem equilSubcrit_of_le_kappa1 {d : ℕ} {m κ : ℝ} (hκ : κ ≤ kappa1 d m) (x₀ : UnitSphere d) :
    equilSubcrit d m κ x₀ = uniformDensity d := by rw [equilSubcrit_def, ite_eq_left hκ]

/-- Unfolding of `equilSubcrit` on `(kappa1 d m, kappa2 d m]`. -/
theorem equilSubcrit_of_mem_Ioc {d : ℕ} {m κ : ℝ} (hκ : κ ∈ Ioc (kappa1 d m) (kappa2 d m))
    (x₀ : UnitSphere d) :
    equilSubcrit d m κ x₀ =
      fullSupportProfile d m κ (fullSupportCMNorm d m (etaSubcrit d m κ))
        (etaSubcrit d m κ) x₀ := by
  rw [equilSubcrit_def, ite_eq_right (not_le.mpr hκ.1), ite_eq_left hκ.2]

/-- At `κ = kappa2 d m` (`2 ≤ d`, `1 < m < 2`), `equilSubcrit` equals both the `η = -1` and
`φ = π` boundary profiles. -/
theorem equilSubcrit_kappa2 {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (x₀ : UnitSphere d) :
    equilSubcrit d m (kappa2 d m) x₀ =
        fullSupportProfile d m (kappa2 d m) (fullSupportCMNorm d m (-1)) (-1) x₀ ∧
      equilSubcrit d m (kappa2 d m) x₀ =
        strictSupportProfile d m (kappa2 d m) (capCMNorm d m Real.pi) Real.pi x₀ := by
  have hfs : equilSubcrit d m (kappa2 d m) x₀ =
      fullSupportProfile d m (kappa2 d m) (fullSupportCMNorm d m (-1)) (-1) x₀ := by
    rw [equilSubcrit_of_mem_Ioc ⟨kappa1_lt_kappa2_of_lt_two hd hm1 hm2, le_rfl⟩, etaSubcrit_kappa2]
  exact ⟨hfs, hfs.trans
    (strictSupportProfile_pi_capCMNorm_eq_fullSupportProfile_neg_one d m _ x₀).symm⟩

/-- Unfolding of `equilSubcrit` for `kappa2 d m < κ` (`2 ≤ d`, `1 < m < 2`). -/
theorem equilSubcrit_of_kappa2_lt {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hκ : kappa2 d m < κ) (x₀ : UnitSphere d) :
    equilSubcrit d m κ x₀ =
      strictSupportProfile d m κ (capCMNorm d m (phiSubcrit d m κ)) (phiSubcrit d m κ) x₀ := by
  rw [equilSubcrit_def,
    ite_eq_right (not_le.mpr ((kappa1_lt_kappa2_of_lt_two hd hm1 hm2).trans hκ)),
    ite_eq_right (not_le.mpr hκ)]

/-- For `2 ≤ d` and `1 < m < 2`, `equilSubcrit d m κ x₀` is a canonical equilibrium with
Lagrange constant `lamSubcrit d m κ` for every `κ : ℝ`. -/
theorem isCanonicalEquilibrium_equilSubcrit {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (κ : ℝ) (x₀ : UnitSphere d) :
    IsCanonicalEquilibrium d m κ (equilSubcrit d m κ x₀) (lamSubcrit d m κ) := by
  have hd1 : 1 ≤ d := by omega
  rw [equilSubcrit_def, lamSubcrit_def]; split_ifs with hk1 hk2
  · exact isCanonicalEquilibrium_uniformDensity d hm1 κ
  · obtain ⟨hη, hH⟩ := etaSubcrit_spec_Ioc hd hm1 hm2 ⟨not_le.mp hk1, hk2⟩
    simpa [neg_mul] using isCanonicalEquilibrium_fullSupport_of_bifurcationH hd1 hm1
      ((kappa1_pos d hm1).trans (not_le.mp hk1)) hη x₀ hH.symm
  · obtain ⟨hφ, hF⟩ := phiSubcrit_spec hd hm1 hm2 (not_le.mp hk2)
    simpa [neg_mul] using isCanonicalEquilibrium_strictSupport_of_bifurcationF hd1 hm1
      ((kappa2_pos hd1 hm1).trans (not_le.mp hk2)) hφ x₀ hF.symm

/-- Topological support of `equilSubcrit` on `(kappa1 d m, kappa2 d m]` is `univ`. -/
theorem tsupport_equilSubcrit_of_mem_Ioc {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hκ : κ ∈ Ioc (kappa1 d m) (kappa2 d m)) (x₀ : UnitSphere d) :
    tsupport (equilSubcrit d m κ x₀) = univ := by
  obtain ⟨hη, _⟩ := etaSubcrit_spec_Ioc hd hm1 hm2 hκ; rw [equilSubcrit_of_mem_Ioc hκ]
  exact tsupport_fullSupportProfile (by omega) hm1 ((kappa1_pos d hm1).trans hκ.1)
    (fullSupportCMNorm_pos d hm1 hη) hη x₀

/-- Topological support of `equilSubcrit` for `kappa2 d m < κ` is `closedCap x₀ (phiSubcrit d m κ)`
and is strictly contained in `univ`. -/
theorem tsupport_equilSubcrit_of_kappa2_lt {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hκ : kappa2 d m < κ) (x₀ : UnitSphere d) :
    tsupport (equilSubcrit d m κ x₀) = closedCap x₀ (phiSubcrit d m κ) ∧
      tsupport (equilSubcrit d m κ x₀) ≠ univ := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hφ, _⟩ := phiSubcrit_spec hd hm1 hm2 hκ
  have hts : tsupport (equilSubcrit d m κ x₀) = closedCap x₀ (phiSubcrit d m κ) := by
    rw [equilSubcrit_of_kappa2_lt hd hm1 hm2 hκ]
    exact tsupport_strictSupportProfile hd1 hm1 ((kappa2_pos hd1 hm1).trans hκ)
      (capCMNorm_pos d hm1 hφ) ⟨hφ.1, hφ.2.le⟩ x₀
  refine ⟨hts, fun huniv ↦ ?_⟩
  have hmem : -x₀ ∈ closedCap x₀ (phiSubcrit d m κ) := hts ▸ huniv ▸ mem_univ (-x₀)
  rw [mem_closedCap, colatitude_neg_right] at hmem; linarith [hφ.2]

/-- Strict upper bound `bifurcationH d m η < (kappa1 d m)⁻¹` on `(-∞, -1]` for `2 ≤ d` and
`1 < m < 2`. -/
theorem bifurcationH_lt_inv_kappa1_of_lt_two {d : ℕ} (hd : 2 ≤ d) {m η : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hη : η ≤ -1) : bifurcationH d m η < (kappa1 d m)⁻¹ := by
  have hanti := bifurcationH_strictAntiOn_of_lt_two hd hm1 hm2
  exact (hanti (mem_Iic.mpr (by linarith)) hη (by linarith : η - 1 < η)).trans_le
    (ge_of_tendsto (tendsto_bifurcationH_atBot (by omega) hm1)
      (Eventually.mono (eventually_le_atBot (η - 1)) fun y hy ↦
        hanti.antitoneOn (mem_Iic.mpr (by linarith)) (mem_Iic.mpr (by linarith)) hy))

/-- For `2 ≤ d`, `1 < m < 2`, and `0 < κ ≤ kappa1 d m`, `uniformDensity d` is the unique canonical
equilibrium. -/
theorem unique_canonicalEquilibrium_of_le_kappa1 {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ}
    (hm1 : 1 < m) (hm2 : m < 2) (hκ0 : 0 < κ) (hκ : κ ≤ kappa1 d m) {ρ : UnitSphere d → ℝ} :
    IsCanonicalEquilibrium d m κ ρ lam ↔ ρ = uniformDensity d ∧ lam = lambdaUni d m := by
  have hd1 : 1 ≤ d := by omega
  refine ⟨fun hρ ↦ ?_, by rintro ⟨rfl, rfl⟩; exact isCanonicalEquilibrium_uniformDensity d hm1 κ⟩
  obtain ⟨x₀, hcm⟩ := align_cm ρ
  rcases (canonicalEquilibrium_params_iff hd hm1 hκ0).mp ⟨hρ, hcm⟩ with
    ⟨rfl, rfl, _⟩ | ⟨η, hη, hH, _⟩ | ⟨φ, hφ, hF, _⟩
  · exact ⟨rfl, rfl⟩
  · linarith [(inv_le_inv₀ (kappa1_pos d hm1) hκ0).mpr hκ,
      bifurcationH_lt_inv_kappa1_of_lt_two hd hm1 hm2 hη]
  · have hinv := (inv_lt_inv₀ (kappa2_pos hd1 hm1) hκ0).mpr
      (hκ.trans_lt (kappa1_lt_kappa2_of_lt_two hd hm1 hm2))
    have hlt := strictMonoOn_bifurcationF_of_lt_two hd1 hm1 hm2 ⟨hφ.1.le, hφ.2.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ hφ.2
    rw [← inv_bifurcationF_pi_eq_kappa2, inv_inv] at hinv; linarith

/-- For `2 ≤ d`, `1 < m < 2`, and `kappa1 d m < κ`, `equilSubcrit d m κ x₀` is the unique
non-uniform canonical equilibrium aligned along `x₀`. -/
theorem unique_canonicalEquilibrium_subcrit_of_kappa1_lt {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ}
    (hm1 : 1 < m) (hm2 : m < 2) (hκ : kappa1 d m < κ) (x₀ : UnitSphere d) {ρ : UnitSphere d → ℝ} :
    (IsCanonicalEquilibrium d m κ ρ lam ∧ ρ ≠ uniformDensity d ∧
        centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) ↔
      ρ = equilSubcrit d m κ x₀ ∧ lam = lamSubcrit d m κ := by
  have hd1 : 1 ≤ d := by omega
  have hκ_pos : 0 < κ := (kappa1_pos d hm1).trans hκ
  constructor
  · rintro ⟨hρ, hne_u, hcm⟩
    rcases (canonicalEquilibrium_params_iff hd hm1 hκ_pos).mp ⟨hρ, hcm⟩ with
      ⟨rfl, _⟩ | ⟨η, hη, hH, _, rfl, rfl⟩ | ⟨φ, hφ, hF, _, rfl, rfl⟩
    · exact (hne_u rfl).elim
    · have hk2 : κ ≤ kappa2 d m := (inv_le_inv₀ (kappa2_pos hd1 hm1) hκ_pos).mp (by
        rw [kappa2_def, inv_inv, ← hH]
        exact (bifurcationH_strictAntiOn_of_lt_two hd hm1 hm2).antitoneOn hη le_rfl hη)
      have hη_eq : η = etaSubcrit d m κ := by
        rcases eq_or_lt_of_le hk2 with rfl | hlt
        · rw [etaSubcrit_kappa2]
          exact (bifurcationH_strictAntiOn_of_lt_two hd hm1 hm2).injOn hη le_rfl
            (hH.trans (by rw [kappa2_def, inv_inv]))
        · exact etaSubcrit_unique hd hm1 hm2 ⟨hκ, hlt⟩ (lt_of_le_of_ne hη fun heq ↦ by
            rw [heq] at hH; have := (inv_lt_inv₀ (kappa2_pos hd1 hm1) hκ_pos).mpr hlt
            rw [kappa2_def, inv_inv] at this; linarith) hH
      subst hη_eq
      rw [equilSubcrit_of_mem_Ioc ⟨hκ, hk2⟩, lamSubcrit_def,
        ite_eq_right (not_le.mpr hκ), ite_eq_left hk2]; exact ⟨rfl, rfl⟩
    · have hk2 : kappa2 d m < κ := (inv_lt_inv₀ hκ_pos (kappa2_pos hd1 hm1)).mp (by
        rw [← hF, ← inv_bifurcationF_pi_eq_kappa2, inv_inv]
        exact strictMonoOn_bifurcationF_of_lt_two hd1 hm1 hm2 ⟨hφ.1.le, hφ.2.le⟩
          ⟨Real.pi_pos.le, le_rfl⟩ hφ.2)
      have := phiSubcrit_unique hd hm1 hm2 hk2 hφ hF; subst this
      rw [equilSubcrit_of_kappa2_lt hd hm1 hm2 hk2, lamSubcrit_def,
        ite_eq_right (not_le.mpr hκ), ite_eq_right (not_le.mpr hk2)]; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    have hce := isCanonicalEquilibrium_equilSubcrit hd hm1 hm2 κ x₀
    have hpos_ok : ∀ {s : ℝ} (hs : 0 < s),
        centerOfMass d (equilSubcrit d m κ x₀) = s • (x₀ : AmbientSpace d) →
        IsCanonicalEquilibrium d m κ (equilSubcrit d m κ x₀) (lamSubcrit d m κ) ∧
          equilSubcrit d m κ x₀ ≠ uniformDensity d ∧
          centerOfMass d (equilSubcrit d m κ x₀) =
            ‖centerOfMass d (equilSubcrit d m κ x₀)‖ • (x₀ : AmbientSpace d) :=
      fun hs hcm ↦ ⟨hce, (canonicalEquilibrium_eq_uniformDensity_iff hd hm1 hκ_pos hce).not.mpr
        (by rw [hcm]; exact smul_ne_zero hs.ne' (unitSphere_coe_ne_zero x₀)),
        by rw [hcm, smul_norm_unitSphere hs]⟩
    rcases le_or_gt κ (kappa2 d m) with hk2 | hk2
    · obtain ⟨hη, hH⟩ := etaSubcrit_spec_Ioc hd hm1 hm2 ⟨hκ, hk2⟩
      exact hpos_ok (fullSupportCMNorm_pos d hm1 hη) (by
        rw [equilSubcrit_of_mem_Ioc ⟨hκ, hk2⟩]
        exact centerOfMass_fullSupport_of_bifurcationH hd1 hm1 hκ_pos hη x₀ hH.symm)
    · obtain ⟨hφ, hF⟩ := phiSubcrit_spec hd hm1 hm2 hk2
      exact hpos_ok (capCMNorm_pos d hm1 hφ) (by
        rw [equilSubcrit_of_kappa2_lt hd hm1 hm2 hk2]
        exact centerOfMass_strictSupport_of_bifurcationF hd1 hm1 hκ_pos hφ x₀ hF.symm)

end Papers.arxiv_2608_26415
