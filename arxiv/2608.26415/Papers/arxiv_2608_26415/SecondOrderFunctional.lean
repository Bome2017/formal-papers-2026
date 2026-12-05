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
public import Papers.arxiv_2608_26415.Moments

/-!
# Second-Variation Rayleigh Functional and Minimization on Tilde A (`S^d`)

Canonical equilibrium profile dichotomy, automatic integrability and strict Cauchy–Schwarz bounds
for the singular weight `ρ^(2 - m)`, the second-variation Rayleigh quotient `calF`, directional
critical perturbations `psiDir`, and the exact minimization and equality characterization of `calF`
over the extended perturbation class `tildeAdmissibleSet` on `S^d ⊆ ℝ^(d + 1)`, formalized in Lean
under standard Lean axioms.

## Main declarations

* **Canonical equilibrium dichotomy and weighted moment bounds**:
  `canonicalEquilibrium_dichotomy`, `exists_zonal_of_canonicalEquilibrium`,
  `integrable_invPowWeight_of_canonicalEquilibrium`,
  `ae_pos_on_tsupport_of_canonicalEquilibrium`, `momentA_pos_of_canonicalEquilibrium`,
  `momentC_lt_momentA_of_canonicalEquilibrium`,
  `momentB_sq_lt_momentA_mul_momentC_of_canonicalEquilibrium`.
* **Admissible perturbation classes, Rayleigh quotient, and critical points**:
  `tildeAdmissibleSet`, `admissibleSet`, `admissibleSet_subset_tildeAdmissibleSet`, `calF`,
  `calF_smul`, `invPowCenter`, `invPowCenter_of_canonicalEquilibrium`, `psiDirDenom`,
  `psiDirDenom_pos`, `psiDir`, `psiDir_neg`, `criticalPointSet`, `unitMomentCriticalSet`.
* **Minimization of `calF` over directional and extended perturbations**:
  `psiDir_mem_tildeAdmissibleSet`, `calF_psiDir_pos`, `firstMoment_psiDir_axis`,
  `psiDir_axis_mem_unitMomentCriticalSet`, `calF_psiDir_axis`, `firstMoment_psiDir_neg_axis`,
  `psiDir_neg_axis_mem_unitMomentCriticalSet`, `firstMoment_psiDir_ortho`,
  `psiDir_ortho_mem_unitMomentCriticalSet`, `calF_psiDir_ortho`,
  `lemma_psiDir_mem_unitMomentCriticalSet`, `calF_inv_psiDir_axis`, `calF_inv_psiDir_ortho`,
  `prop_calF_inv_psiDir_moments`, `lemma_calF_psiDir_eq_of_inner_eq`,
  `lemma_weighted_average_max`, `prop_min_calF_psiDir`,
  `integral_tsupport_rpow_sub_weightedProj_sq`,
  `min_calF_psiDir_le_calF_of_mem_tildeAdmissibleSet`, `prop_min_calF_tildeAdmissibleSet`,
  `inf_calF_tildeAdmissibleSet_eq_critical`, `eq_of_calF_eq_min`.

## Source correspondence

* `main.tex`, Sections 5.1–5.2:
  - Perturbation sets and Rayleigh quotient: `admissibleSet`,
    `tildeAdmissibleSet`, `calF`, `invPowCenter`, `psiDirDenom`, `psiDir`, `criticalPointSet`,
    `unitMomentCriticalSet`, `inf_calF_tildeAdmissibleSet_eq_critical`.
  - Parallel and orthogonal critical directions, rotational invariance, weighted-average maximum,
    directional and `tildeAdmissibleSet` minimization, and moment identities:
    `lemma_psiDir_mem_unitMomentCriticalSet`,
    `lemma_calF_psiDir_eq_of_inner_eq`, `lemma_weighted_average_max`, `prop_min_calF_psiDir`,
    `prop_min_calF_tildeAdmissibleSet`, `eq_of_calF_eq_min`, `prop_calF_inv_psiDir_moments`.

## Formalization Notes

None in Sections 5.1–5.2.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2608_26415

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### 1. Canonical Equilibrium Profile Dichotomy and Automatic Moment Positivity -/

private theorem integrable_mul_continuous {d : ℕ} {f w : UnitSphere d → ℝ}
    (hf : Integrable f (sphereMeasure d)) (hw : Continuous w) :
    Integrable (fun x ↦ f x * w x) (sphereMeasure d) := by
  have : Nonempty (UnitSphere d) := ⟨northPole d⟩
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  refine (hf.norm.const_mul (max C 0)).mono' (hf.aestronglyMeasurable.mul hw.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  change ‖f x * w x‖ ≤ max C 0 * ‖f x‖; rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC x (mem_univ x)).trans (le_max_left C 0)) (norm_nonneg _)

private theorem continuous_inner_const_left {d : ℕ} (v : AmbientSpace d) :
    Continuous (fun x : UnitSphere d ↦ ⟪v, (x : AmbientSpace d)⟫) :=
  continuous_const.inner continuous_subtype_val

private theorem continuous_inner_sub_const {d : ℕ} (v c : AmbientSpace d) :
    Continuous (fun x : UnitSphere d ↦ ⟪v, (x : AmbientSpace d) - c⟫) :=
  continuous_const.inner (continuous_subtype_val.sub continuous_const)

private theorem integrable_mul_inner {d : ℕ} {f : UnitSphere d → ℝ}
    (hf : Integrable f (sphereMeasure d)) (v : AmbientSpace d) :
    Integrable (fun x ↦ f x * ⟪v, (x : AmbientSpace d)⟫) (sphereMeasure d) :=
  integrable_mul_continuous hf (continuous_inner_const_left v)

private theorem integrable_mul_inner_sub {d : ℕ} {f : UnitSphere d → ℝ}
    (hf : Integrable f (sphereMeasure d)) (v c : AmbientSpace d) :
    Integrable (fun x ↦ f x * ⟪v, (x : AmbientSpace d) - c⟫) (sphereMeasure d) :=
  integrable_mul_continuous hf (continuous_inner_sub_const v c)

private theorem norm_sq_eq_inner_sq_add_perp_sq {d : ℕ} (x₀ : UnitSphere d) (v : AmbientSpace d) :
    ‖v‖ ^ 2 = ⟪(x₀ : AmbientSpace d), v⟫ ^ 2 +
      ‖v - ⟪(x₀ : AmbientSpace d), v⟫ • (x₀ : AmbientSpace d)‖ ^ 2 := by
  let v₀ := ⟪(x₀ : AmbientSpace d), v⟫
  let vp := v - v₀ • (x₀ : AmbientSpace d)
  have horth : ⟪(x₀ : AmbientSpace d), vp⟫ = 0 := by
    simp [vp, v₀, inner_sub_right, real_inner_smul_right]
  conv_lhs => rw [show v = v₀ • (x₀ : AmbientSpace d) + vp by simp [vp]]
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, norm_coe_unitSphere, mul_one, sq_abs,
    real_inner_smul_left, horth, mul_zero, mul_zero, add_zero]

private theorem rpow_sub_two_mul_two_sub {r : ℝ} (hr : 0 < r) (m : ℝ) :
    r ^ (m - 2) * r ^ (2 - m) = 1 := by
  rw [← Real.rpow_add hr, show m - 2 + (2 - m) = 0 by ring, Real.rpow_zero]

/-- Classification of any canonical equilibrium `ρ` (`2 ≤ d`, `1 < m`, `0 < κ`) with centre of
mass aligned along `x₀` into the uniform state, a full-support axial profile (`η ≤ -1`), or a
strictly cap-supported axial profile (`-1 < η < 1`). -/
theorem canonicalEquilibrium_dichotomy {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) :
    (centerOfMass d ρ = 0 ∧ ρ = uniformDensity d ∧ lam = lambdaUni d m) ∨
      (0 < ‖centerOfMass d ρ‖ ∧ -lam / (κ * ‖centerOfMass d ρ‖) ≤ -1 ∧
        ρ = fullSupportProfile d m κ ‖centerOfMass d ρ‖ (-lam / (κ * ‖centerOfMass d ρ‖)) x₀ ∧
        tsupport ρ = univ) ∨
      (0 < ‖centerOfMass d ρ‖ ∧ -1 < -lam / (κ * ‖centerOfMass d ρ‖) ∧
        -lam / (κ * ‖centerOfMass d ρ‖) < 1 ∧
        ρ = strictSupportProfile d m κ ‖centerOfMass d ρ‖
          (Real.arccos (-lam / (κ * ‖centerOfMass d ρ‖))) x₀ ∧
        tsupport ρ = closedCap x₀ (Real.arccos (-lam / (κ * ‖centerOfMass d ρ‖))) ∧
        tsupport ρ ≠ univ) := by
  have hd1 : 1 ≤ d := by omega
  have hinv_pos : 0 < 1 / (m - 1) := one_div_pos.mpr (sub_pos.mpr hm)
  obtain ⟨hprob, hprof⟩ := (isCanonicalEquilibrium_iff_eq_profile hd1 hm κ).mp hρ
  rcases eq_or_ne (centerOfMass d ρ) 0 with hcm0 | hcm_ne
  · refine Or.inl ⟨hcm0, ?_⟩
    let c : ℝ := (((m - 1) / m) * max 0 lam) ^ (1 / (m - 1))
    have hc_fun : ∀ x : UnitSphere d, ρ x = c := fun x ↦ by
      rw [hprof x, hcm0, inner_zero_left, mul_zero, add_zero]
    have hint : ∫ x, ρ x ∂sphereMeasure d = TauCeti.roundSphereVolume d * c := by
      simp_rw [hc_fun]; rw [integral_const, smul_eq_mul, sphereMeasure_real_univ]
    have hc_eq : c = 1 / TauCeti.roundSphereVolume d :=
      eq_one_div_of_mul_eq_one_right (hprob.integral_eq_one ▸ hint).symm
    have hρ_eq : ρ = uniformDensity d := by ext x; rw [hc_fun x, hc_eq, uniformDensity_apply]
    have hnp : northPole d ∈ tsupport ρ := by
      rw [hρ_eq, tsupport_uniformDensity]; exact mem_univ _
    have hfv := hρ.firstVarExpr_eq hnp
    rw [hρ_eq, firstVarExpr_uniformDensity] at hfv
    exact ⟨hρ_eq, hfv.symm⟩
  · refine Or.inr ?_
    let s : ℝ := ‖centerOfMass d ρ‖
    have hs : 0 < s := norm_pos_iff.mpr hcm_ne
    have hκs : 0 < κ * s := mul_pos hκ hs
    let η : ℝ := -lam / (κ * s)
    have hlam_eq : lam = -(κ * s * η) := by dsimp only [η]; field_simp [hκs.ne']
    have hprof_η : ∀ x : UnitSphere d, ρ x = (((m - 1) * κ * s / m) *
        max 0 (⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ - η)) ^ (1 / (m - 1)) := fun x ↦ by
      rw [hprof x, hcm, real_inner_smul_left]
      have hlin : lam + κ * (‖centerOfMass d ρ‖ * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) =
          (κ * s) * (⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ - η) := by
        dsimp only [s]; rw [hlam_eq]; ring
      have hmax : max (0 : ℝ) ((κ * s) * (⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ - η)) =
          (κ * s) * max 0 (⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ - η) := by
        simpa using
          (mul_max_of_nonneg 0 (⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ - η) hκs.le).symm
      rw [hlin, hmax]; congr 1; ring
    have hη_lt : η < 1 := by
      by_contra hge; push Not at hge
      have hae : ρ =ᵐ[sphereMeasure d] 0 := by
        filter_upwards [compl_mem_ae_iff.mpr (sphereMeasure_inner_eq_zero hd1 x₀ 1)] with x hx
        have hle := (inner_unitSphere_mem_Icc x₀ x).2
        rw [hprof_η x, max_eq_left (by linarith), mul_zero, Real.zero_rpow hinv_pos.ne']; rfl
      exact one_ne_zero (by rw [← hprob.integral_eq_one, integral_congr_ae hae, Pi.zero_def,
        integral_zero])
    rcases le_or_gt η (-1) with hη_le | hη_gt
    · have hρ_fs : ρ = fullSupportProfile d m κ s η x₀ := by
        ext x; rw [hprof_η x, fullSupportProfile_eq_inner,
          max_eq_right (by linarith [(inner_unitSphere_mem_Icc x₀ x).1])]
      exact Or.inl ⟨hs, hη_le, hρ_fs, hρ_fs ▸ tsupport_fullSupportProfile hd1 hm hκ hs hη_le x₀⟩
    · let φ : ℝ := Real.arccos η
      have hφ_pos : 0 < φ := Real.arccos_pos.mpr hη_lt
      have hcos_φ : Real.cos φ = η := Real.cos_arccos hη_gt.le hη_lt.le
      have hφ_lt : φ < Real.pi := lt_of_le_of_ne (Real.arccos_le_pi η) fun heq ↦ by
        have hc : Real.cos φ = -1 := by rw [heq, Real.cos_pi]
        linarith [hcos_φ]
      have hρ_ss : ρ = strictSupportProfile d m κ s φ x₀ := by
        ext x; rw [hprof_η x, strictSupportProfile_eq_max hm κ s ⟨hφ_pos.le, hφ_lt.le⟩ x₀ x, hcos_φ]
      have hts : tsupport ρ = closedCap x₀ φ :=
        hρ_ss ▸ tsupport_strictSupportProfile hd1 hm hκ hs ⟨hφ_pos, hφ_lt.le⟩ x₀
      refine Or.inr ⟨hs, hη_gt, hη_lt, hρ_ss, hts, fun huniv ↦ ?_⟩
      have hmem : -x₀ ∈ closedCap x₀ φ := hts ▸ huniv ▸ mem_univ (-x₀)
      rw [mem_closedCap, colatitude_neg_right] at hmem; linarith

/-- Every canonical equilibrium with centre of mass aligned along `x₀` is a zonal function of
`⟪x₀, x⟫`. -/
theorem exists_zonal_of_canonicalEquilibrium {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) :
    ∃ g : ℝ → ℝ, ∀ x : UnitSphere d, ρ x = g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ := by
  let s := ‖centerOfMass d ρ‖
  let η := -lam / (κ * s)
  rcases canonicalEquilibrium_dichotomy hd hm hκ hρ hcm with
      ⟨_, rfl, _⟩ | ⟨_, _, hρ_eq, _⟩ | ⟨_, _, _, hρ_eq, _, _⟩
  · exact ⟨fun _ ↦ 1 / TauCeti.roundSphereVolume d, fun x ↦ uniformDensity_apply d x⟩
  · exact ⟨fun z ↦ (((m - 1) * κ * s / m) * (z - η)) ^ (1 / (m - 1)), fun x ↦ by
      conv_lhs => rw [hρ_eq]
      exact fullSupportProfile_eq_inner d m κ s η x₀ x⟩
  · have hφ : Real.arccos η ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    exact ⟨fun z ↦ (((m - 1) * κ * s / m) * max 0 (z - Real.cos (Real.arccos η))) ^ (1 / (m - 1)),
      fun x ↦ by
        conv_lhs => rw [hρ_eq]
        exact strictSupportProfile_eq_max hm κ s hφ x₀ x⟩

private theorem invPowWeight_zonal_of_canonicalEquilibrium {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ}
    (hm : 1 < m) (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) :
    ∃ h : ℝ → ℝ, ∀ x : UnitSphere d,
      invPowWeight d m ρ x = h ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ := by
  obtain ⟨g, hg⟩ := exists_zonal_of_canonicalEquilibrium hd hm hκ hρ hcm
  rcases canonicalEquilibrium_dichotomy hd hm hκ hρ hcm with
      ⟨_, rfl, _⟩ | ⟨_, _, _, hts⟩ | ⟨_, _, _, _, hts, _⟩
  · exact ⟨fun z ↦ g z ^ (2 - m), fun x ↦ by
      rw [invPowWeight_def, tsupport_uniformDensity, indicator_univ, hg x]⟩
  · exact ⟨fun z ↦ g z ^ (2 - m), fun x ↦ by rw [invPowWeight_def, hts, indicator_univ, hg x]⟩
  · let φ := Real.arccos (-lam / (κ * ‖centerOfMass d ρ‖))
    change tsupport ρ = closedCap x₀ φ at hts
    have hφ : φ ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    refine ⟨fun z ↦ if Real.cos φ ≤ z then g z ^ (2 - m) else 0, fun x ↦ ?_⟩
    rw [invPowWeight_def, hts]; dsimp only
    by_cases hx : x ∈ closedCap x₀ φ
    · have hcos := (mem_closedCap_iff_cos_le hφ).mp hx
      rw [indicator_of_mem hx, hg x]; simp only [hcos, ↓reduceIte]
    · have hcos := mt (mem_closedCap_iff_cos_le hφ).mpr hx
      rw [indicator_of_notMem hx]; simp only [hcos, ↓reduceIte]

/-- Automatic integrability of `invPowWeight d m ρ` for any canonical equilibrium on `S^d`
(`2 ≤ d`, `1 < m`, `0 < κ`). -/
theorem integrable_invPowWeight_of_canonicalEquilibrium {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ}
    (hm : 1 < m) (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) :
    Integrable (invPowWeight d m ρ) (sphereMeasure d) := by
  rcases canonicalEquilibrium_dichotomy hd hm hκ hρ hcm with
      ⟨_, rfl, _⟩ | ⟨hs, hη, hρ_eq, _⟩ | ⟨hs, hη1, hη2, hρ_eq, _, _⟩
  · have hfun : invPowWeight d m (uniformDensity d) =
        fun _ : UnitSphere d ↦ (1 / TauCeti.roundSphereVolume d) ^ (2 - m) := by
      ext x; rw [invPowWeight_def, tsupport_uniformDensity, indicator_univ, uniformDensity_apply]
    rw [hfun]; exact integrable_const _
  · rw [hρ_eq]; exact integrable_invPowWeight_fullSupportProfile hd hm hκ hs hη x₀
  · have hφ_lt : Real.arccos (-lam / (κ * ‖centerOfMass d ρ‖)) < Real.pi :=
      lt_of_le_of_ne (Real.arccos_le_pi _) fun heq ↦ by
        have hc := Real.cos_arccos hη1.le hη2.le; rw [heq, Real.cos_pi] at hc; linarith
    rw [hρ_eq]
    exact integrable_invPowWeight_strictSupportProfile (by omega) hm hκ hs
      ⟨Real.arccos_pos.mpr hη2, hφ_lt⟩ x₀

/-- Any canonical equilibrium on `S^d` (`2 ≤ d`, `1 < m`, `0 < κ`) is strictly positive almost
everywhere on `tsupport ρ`. -/
theorem ae_pos_on_tsupport_of_canonicalEquilibrium {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ}
    (hm : 1 < m) (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) :
    ∀ᵐ x ∂(sphereMeasure d).restrict (tsupport ρ), 0 < ρ x := by
  rw [ae_restrict_iff' (isClosed_tsupport ρ).measurableSet]
  rcases canonicalEquilibrium_dichotomy hd hm hκ hρ hcm with
      ⟨_, rfl, _⟩ | ⟨hs, hη, hρ_eq, _⟩ | ⟨hs, _, _, hρ_eq, hts, _⟩
  · exact ae_of_all _ fun x _ ↦ uniformDensity_pos d x
  · have hfac : 0 < (m - 1) * κ * ‖centerOfMass d ρ‖ / m :=
      div_pos (mul_pos (mul_pos (by linarith) hκ) hs) (by linarith)
    filter_upwards [compl_mem_ae_iff.mpr (sphereMeasure_inner_eq_zero (by omega) x₀ (-1))]
      with x hx _
    have hgt := lt_of_le_of_ne (inner_unitSphere_mem_Icc x₀ x).1 (Ne.symm hx)
    rw [hρ_eq, fullSupportProfile_eq_inner]
    exact Real.rpow_pos_of_pos (mul_pos hfac (by linarith)) _
  · let φ := Real.arccos (-lam / (κ * ‖centerOfMass d ρ‖))
    have hφ : φ ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hfac : 0 < (m - 1) * κ * ‖centerOfMass d ρ‖ / m :=
      div_pos (mul_pos (mul_pos (by linarith) hκ) hs) (by linarith)
    filter_upwards [compl_mem_ae_iff.mpr (sphereMeasure_inner_eq_zero (by omega) x₀ (Real.cos φ))]
      with x hx hx_mem
    rw [hts, mem_closedCap_iff_cos_le hφ] at hx_mem
    have hgt := lt_of_le_of_ne hx_mem (Ne.symm hx)
    rw [hρ_eq, strictSupportProfile_eq_max hm κ ‖centerOfMass d ρ‖ hφ x₀ x]
    exact Real.rpow_pos_of_pos (mul_pos hfac (lt_max_of_lt_right (sub_pos.mpr hgt))) _

private theorem pos_at_pole_of_canonicalEquilibrium {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ}
    (hm : 1 < m) (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) : 0 < ρ x₀ := by
  rcases canonicalEquilibrium_dichotomy hd hm hκ hρ hcm with
      ⟨_, rfl, _⟩ | ⟨hs, hη, hρ_eq, _⟩ | ⟨hs, hη1, hη2, hρ_eq, _, _⟩
  · exact uniformDensity_pos d x₀
  · have hfac : 0 < (m - 1) * κ * ‖centerOfMass d ρ‖ / m :=
      div_pos (mul_pos (mul_pos (by linarith) hκ) hs) (by linarith)
    rw [hρ_eq, fullSupportProfile_eq_inner, inner_self_unitSphere]
    exact Real.rpow_pos_of_pos (mul_pos hfac (by linarith)) _
  · have hφ : Real.arccos (-lam / (κ * ‖centerOfMass d ρ‖)) ∈ Icc 0 Real.pi :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hfac : 0 < (m - 1) * κ * ‖centerOfMass d ρ‖ / m :=
      div_pos (mul_pos (mul_pos (by linarith) hκ) hs) (by linarith)
    rw [hρ_eq, strictSupportProfile_eq_max hm κ ‖centerOfMass d ρ‖ hφ x₀ x₀,
      inner_self_unitSphere, Real.cos_arccos hη1.le hη2.le]
    exact Real.rpow_pos_of_pos (mul_pos hfac (lt_max_of_lt_right (by linarith))) _

private theorem integrableOn_tsupport_invPow_mul {d : ℕ} {m : ℝ} {ρ : UnitSphere d → ℝ}
    (hint : Integrable (invPowWeight d m ρ) (sphereMeasure d)) (w : UnitSphere d → ℝ)
    (hw : Continuous w) :
    IntegrableOn (fun x ↦ ρ x ^ (2 - m) * w x) (tsupport ρ) (sphereMeasure d) := by
  rw [← integrable_indicator_iff (isClosed_tsupport ρ).measurableSet]
  refine (integrable_mul_continuous hint hw).congr (ae_of_all _ fun x ↦ ?_)
  rw [invPowWeight_def]; by_cases hx : x ∈ tsupport ρ <;> simp [hx]

private theorem setIntegral_tsupport_invPow_mul_eq {d : ℕ} {m : ℝ} (ρ w : UnitSphere d → ℝ) :
    ∫ x in tsupport ρ, ρ x ^ (2 - m) * w x ∂sphereMeasure d =
      ∫ x, invPowWeight d m ρ x * w x ∂sphereMeasure d := by
  rw [← integral_indicator (isClosed_tsupport ρ).measurableSet]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  rw [invPowWeight_def]; by_cases hx : x ∈ tsupport ρ <;> simp [hx]

private theorem setIntegral_invPow_mul_pos {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) (w : UnitSphere d → ℝ)
    (hw : Continuous w) (hwnn : ∀ x, 0 ≤ w x) (hw0 : sphereMeasure d {x | w x = 0} = 0) :
    0 < ∫ x in tsupport ρ, ρ x ^ (2 - m) * w x ∂sphereMeasure d := by
  have hint := integrable_invPowWeight_of_canonicalEquilibrium hd hm hκ hρ hcm
  have hnn : ∀ x, 0 ≤ invPowWeight d m ρ x * w x := fun x ↦ by
    rw [invPowWeight_def]
    exact mul_nonneg (indicator_nonneg (fun y _ ↦ Real.rpow_nonneg (hρ.isProbDensity.nonneg y) _) x)
      (hwnn x)
  rw [setIntegral_tsupport_invPow_mul_eq,
    integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hnn) (integrable_mul_continuous hint hw)]
  have hU_pos : 0 < sphereMeasure d (Function.support ρ) :=
    hρ.continuous.isOpen_support.measure_pos (sphereMeasure d)
      ⟨x₀, (pos_at_pole_of_canonicalEquilibrium hd hm hκ hρ hcm).ne'⟩
  by_contra hle; push Not at hle
  have hS0 := nonpos_iff_eq_zero.mp hle
  have hsub : Function.support ρ ⊆
      (Function.support fun x ↦ invPowWeight d m ρ x * w x) ∪ {x | w x = 0} := fun x hx ↦ by
    by_cases hwx : w x = 0
    · exact Or.inr hwx
    · refine Or.inl (mul_ne_zero ?_ hwx)
      rw [invPowWeight_def, indicator_of_mem (subset_tsupport ρ hx)]
      exact (Real.rpow_pos_of_pos ((hρ.isProbDensity.nonneg x).lt_of_ne' hx) _).ne'
  exact hU_pos.ne' (measure_mono_null hsub (measure_union_null hS0 hw0))

/-- Strict positivity `0 < momentA d m ρ` for any canonical equilibrium (`2 ≤ d`, `1 < m`,
`0 < κ`). -/
theorem momentA_pos_of_canonicalEquilibrium {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) :
    0 < momentA d m ρ := by
  simpa [momentA_def] using setIntegral_invPow_mul_pos hd hm hκ hρ hcm (fun _ ↦ 1)
    continuous_const (fun _ ↦ zero_le_one) (by simp)

/-- Strict inequality `momentC d m x₀ ρ < momentA d m ρ` for any canonical equilibrium (`2 ≤ d`,
`1 < m`, `0 < κ`). -/
theorem momentC_lt_momentA_of_canonicalEquilibrium {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ}
    (hm : 1 < m) (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) :
    momentC d m x₀ ρ < momentA d m ρ := by
  rw [← sub_pos, momentA_def, momentC_def]
  have hint := integrable_invPowWeight_of_canonicalEquilibrium hd hm hκ hρ hcm
  have hintA := integrableOn_tsupport_invPow_mul hint (fun _ ↦ 1) continuous_const
  have hintC := integrableOn_tsupport_invPow_mul hint
    (fun x ↦ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ^ 2) (by fun_prop)
  rw [show (∫ x in tsupport ρ, ρ x ^ (2 - m) ∂sphereMeasure d) =
        ∫ x in tsupport ρ, ρ x ^ (2 - m) * 1 ∂sphereMeasure d by simp,
    ← integral_sub hintA hintC,
    show (fun x : UnitSphere d ↦ (ρ x ^ (2 - m) * 1) -
          (ρ x ^ (2 - m) * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ^ 2)) =
      fun x ↦ ρ x ^ (2 - m) * (1 - ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ^ 2) by
      ext x; ring]
  refine setIntegral_invPow_mul_pos hd hm hκ hρ hcm _ (by fun_prop)
    (fun x ↦ by have hc := inner_unitSphere_mem_Icc x₀ x; nlinarith [hc.1, hc.2]) ?_
  refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null
    (sphereMeasure_inner_eq_zero (by omega) x₀ 1)
    (sphereMeasure_inner_eq_zero (by omega) x₀ (-1)))
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
  exact sq_eq_one_iff.mp (by linarith)

private theorem setIntegral_invPow_sub_ratio_sq {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) :
    ∫ x in tsupport ρ, ρ x ^ (2 - m) *
        (⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ -
          momentB d m x₀ ρ / momentA d m ρ) ^ 2 ∂sphereMeasure d =
      momentC d m x₀ ρ - momentB d m x₀ ρ ^ 2 / momentA d m ρ := by
  have hA := momentA_pos_of_canonicalEquilibrium hd hm hκ hρ hcm
  have hint := integrable_invPowWeight_of_canonicalEquilibrium hd hm hκ hρ hcm
  let r : ℝ := momentB d m x₀ ρ / momentA d m ρ
  have hint1 := integrableOn_tsupport_invPow_mul hint
    (fun x ↦ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ^ 2) (by fun_prop)
  have hint2 := (integrableOn_tsupport_invPow_mul hint
    (fun x ↦ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) (by fun_prop)).const_mul (2 * r)
  have hint3 := (integrableOn_tsupport_invPow_mul hint (fun _ ↦ 1) continuous_const).const_mul
    (r ^ 2)
  have h12 : IntegrableOn (fun x ↦ ρ x ^ (2 - m) *
      ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ^ 2 -
      (2 * r) * (ρ x ^ (2 - m) * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫))
      (tsupport ρ) (sphereMeasure d) := hint1.sub hint2
  have hpt : (fun x : UnitSphere d ↦ ρ x ^ (2 - m) *
        (⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ - r) ^ 2) =
      fun x ↦ (ρ x ^ (2 - m) * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ^ 2 -
        (2 * r) * (ρ x ^ (2 - m) * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫)) +
        r ^ 2 * (ρ x ^ (2 - m) * 1) := by ext x; ring
  rw [hpt, integral_add h12 hint3, integral_sub hint1 hint2, integral_const_mul, integral_const_mul,
    ← momentC_def, ← momentB_def]
  simp only [mul_one, ← momentA_def, r]; field_simp [hA.ne']; ring

/-- Strict weighted Cauchy–Schwarz inequality
`momentB d m x₀ ρ ^ 2 < momentA d m ρ * momentC d m x₀ ρ` for any canonical equilibrium
(`2 ≤ d`, `1 < m`, `0 < κ`). -/
theorem momentB_sq_lt_momentA_mul_momentC_of_canonicalEquilibrium {d : ℕ} (hd : 2 ≤ d)
    {m κ lam : ℝ} (hm : 1 < m) (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) :
    momentB d m x₀ ρ ^ 2 < momentA d m ρ * momentC d m x₀ ρ := by
  have hA := momentA_pos_of_canonicalEquilibrium hd hm hκ hρ hcm
  have hpos : 0 < momentC d m x₀ ρ - momentB d m x₀ ρ ^ 2 / momentA d m ρ := by
    rw [← setIntegral_invPow_sub_ratio_sq hd hm hκ hρ hcm]
    refine setIntegral_invPow_mul_pos hd hm hκ hρ hcm _ (by fun_prop) (fun _ ↦ sq_nonneg _) ?_
    refine measure_mono_null (fun x hx ↦ ?_)
      (sphereMeasure_inner_eq_zero (by omega) x₀ (momentB d m x₀ ρ / momentA d m ρ))
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  have hmul := mul_pos hA hpos
  have heq : momentA d m ρ * (momentC d m x₀ ρ - momentB d m x₀ ρ ^ 2 / momentA d m ρ) =
      momentA d m ρ * momentC d m x₀ ρ - momentB d m x₀ ρ ^ 2 := by field_simp [hA.ne']
  linarith

/-! ### 2. Admissible Perturbation Sets, Functional `calF`, Critical Sets, and `psiDir` -/

/-- Extended admissible perturbation set `𝒜̃` on `tsupport ρ`: zero-mean `L¹` perturbations
vanishing outside `tsupport ρ` with finite weighted quadratic integral and nonzero first moment. -/
def tildeAdmissibleSet (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) : Set (UnitSphere d → ℝ) :=
  {ψ | Integrable ψ (sphereMeasure d) ∧
    (∀ x ∉ tsupport ρ, ψ x = 0) ∧
    ∫ x in tsupport ρ, ψ x ∂sphereMeasure d = 0 ∧
    IntegrableOn (fun x ↦ ρ x ^ (m - 2) * ψ x ^ 2) (tsupport ρ) (sphereMeasure d) ∧
    firstMoment d ψ ≠ 0}

/-- Definitional unfolding of `tildeAdmissibleSet`. -/
theorem tildeAdmissibleSet_def (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) :
    tildeAdmissibleSet d m ρ = {ψ | Integrable ψ (sphereMeasure d) ∧
      (∀ x ∉ tsupport ρ, ψ x = 0) ∧ ∫ x in tsupport ρ, ψ x ∂sphereMeasure d = 0 ∧
      IntegrableOn (fun x ↦ ρ x ^ (m - 2) * ψ x ^ 2) (tsupport ρ) (sphereMeasure d) ∧
      firstMoment d ψ ≠ 0} := (rfl)

/-- Membership characterization for `tildeAdmissibleSet`. -/
@[simp, grind =]
theorem mem_tildeAdmissibleSet {d : ℕ} {m : ℝ} {ρ ψ : UnitSphere d → ℝ} :
    ψ ∈ tildeAdmissibleSet d m ρ ↔ Integrable ψ (sphereMeasure d) ∧
      (∀ x ∉ tsupport ρ, ψ x = 0) ∧ ∫ x in tsupport ρ, ψ x ∂sphereMeasure d = 0 ∧
      IntegrableOn (fun x ↦ ρ x ^ (m - 2) * ψ x ^ 2) (tsupport ρ) (sphereMeasure d) ∧
      firstMoment d ψ ≠ 0 := Iff.rfl

/-- Admissible second-order perturbation set `𝒜 ⊆ 𝒜̃` satisfying `ψ ≥ -(1 / ε₀) ρ` on
`tsupport ρ`. -/
def admissibleSet (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) (ε₀ : ℝ) : Set (UnitSphere d → ℝ) :=
  {ψ ∈ tildeAdmissibleSet d m ρ | ∀ x ∈ tsupport ρ, -((1 / ε₀) * ρ x) ≤ ψ x}

/-- Definitional unfolding of `admissibleSet`. -/
theorem admissibleSet_def (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) (ε₀ : ℝ) :
    admissibleSet d m ρ ε₀ =
      {ψ ∈ tildeAdmissibleSet d m ρ | ∀ x ∈ tsupport ρ, -((1 / ε₀) * ρ x) ≤ ψ x} := (rfl)

/-- Membership characterization for `admissibleSet`. -/
@[simp, grind =]
theorem mem_admissibleSet {d : ℕ} {m ε₀ : ℝ} {ρ ψ : UnitSphere d → ℝ} :
    ψ ∈ admissibleSet d m ρ ε₀ ↔
      ψ ∈ tildeAdmissibleSet d m ρ ∧ ∀ x ∈ tsupport ρ, -((1 / ε₀) * ρ x) ≤ ψ x := Iff.rfl

/-- Every perturbation in `admissibleSet d m ρ ε₀` belongs to `tildeAdmissibleSet d m ρ`. -/
theorem admissibleSet_subset_tildeAdmissibleSet (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) (ε₀ : ℝ) :
    admissibleSet d m ρ ε₀ ⊆ tildeAdmissibleSet d m ρ := fun _ h ↦ h.1

/-- Second-variation Rayleigh quotient functional
`(∫_{tsupport ρ} ρ(x)^(m - 2) ψ(x)^2 dS(x)) / ‖firstMoment d ψ‖^2`. -/
def calF (d : ℕ) (m : ℝ) (ρ ψ : UnitSphere d → ℝ) : ℝ :=
  (∫ x in tsupport ρ, ρ x ^ (m - 2) * ψ x ^ 2 ∂sphereMeasure d) / ‖firstMoment d ψ‖ ^ 2

/-- Definitional unfolding of `calF`. -/
theorem calF_def (d : ℕ) (m : ℝ) (ρ ψ : UnitSphere d → ℝ) :
    calF d m ρ ψ =
      (∫ x in tsupport ρ, ρ x ^ (m - 2) * ψ x ^ 2 ∂sphereMeasure d) / ‖firstMoment d ψ‖ ^ 2 :=
  (rfl)

/-- Zero-homogeneity `calF d m ρ (fun x ↦ α * ψ x) = calF d m ρ ψ` for every nonzero `α ≠ 0`. -/
theorem calF_smul (d : ℕ) (m : ℝ) (ρ ψ : UnitSphere d → ℝ) {α : ℝ} (hα : α ≠ 0) :
    calF d m ρ (fun x ↦ α * ψ x) = calF d m ρ ψ := by
  rw [calF_def, calF_def, firstMoment_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    show (fun x : UnitSphere d ↦ ρ x ^ (m - 2) * (α * ψ x) ^ 2) =
      fun x ↦ α ^ 2 * (ρ x ^ (m - 2) * ψ x ^ 2) by ext x; ring,
    integral_const_mul, mul_div_mul_left _ _ (pow_ne_zero 2 hα)]

/-- Normalized centre of mass `c_{ρ^(2 - m)}` of the singular weight `invPowWeight d m ρ`. -/
def invPowCenter (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) : AmbientSpace d :=
  generalCenterOfMass d (invPowWeight d m ρ)

/-- Definitional unfolding of `invPowCenter`. -/
theorem invPowCenter_def (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) :
    invPowCenter d m ρ = generalCenterOfMass d (invPowWeight d m ρ) := (rfl)

/-- Explicit axial formula `invPowCenter d m ρ = (momentB / momentA) • x₀` for any canonical
equilibrium (`2 ≤ d`, `1 < m`, `0 < κ`). -/
theorem invPowCenter_of_canonicalEquilibrium {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) :
    invPowCenter d m ρ = (momentB d m x₀ ρ / momentA d m ρ) • (x₀ : AmbientSpace d) := by
  obtain ⟨g, hg⟩ := exists_zonal_of_canonicalEquilibrium hd hm hκ hρ hcm
  rw [invPowCenter_def, generalCenterOfMass_invPowWeight_zonal m x₀ hg
    (integrable_invPowWeight_of_canonicalEquilibrium hd hm hκ hρ hcm)]

/-- Normalization denominator `∫_{tsupport ρ} ρ(z)^(2 - m) ⟪y, z - invPowCenter d m ρ⟫^2 dS(z)`
of `psiDir`. -/
def psiDirDenom (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) (y : AmbientSpace d) : ℝ :=
  ∫ z in tsupport ρ,
    ρ z ^ (2 - m) * ⟪y, (z : AmbientSpace d) - invPowCenter d m ρ⟫ ^ 2 ∂sphereMeasure d

/-- Definitional unfolding of `psiDirDenom`. -/
theorem psiDirDenom_def (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) (y : AmbientSpace d) :
    psiDirDenom d m ρ y = ∫ z in tsupport ρ,
      ρ z ^ (2 - m) * ⟪y, (z : AmbientSpace d) - invPowCenter d m ρ⟫ ^ 2 ∂sphereMeasure d := (rfl)

/-- Strict positivity `0 < psiDirDenom d m ρ (y : AmbientSpace d)` for every `y : UnitSphere d` at
any canonical equilibrium (`2 ≤ d`, `1 < m`, `0 < κ`). -/
theorem psiDirDenom_pos {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d} (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) (y : UnitSphere d) :
    0 < psiDirDenom d m ρ (y : AmbientSpace d) := by
  rw [psiDirDenom_def]
  refine setIntegral_invPow_mul_pos hd hm hκ hρ hcm _ (by fun_prop) (fun _ ↦ sq_nonneg _) ?_
  refine measure_mono_null (fun z hz ↦ ?_)
    (sphereMeasure_inner_eq_zero (by omega) y ⟪(y : AmbientSpace d), invPowCenter d m ρ⟫)
  simp only [Set.mem_ofPred_eq] at hz ⊢
  have h0 := sq_eq_zero_iff.mp hz; rwa [inner_sub_right, sub_eq_zero] at h0

/-- Directional trial perturbation `ψ_y` aligned with `y ∈ UnitSphere d`, vanishing wherever
`ρ x ≤ 0`. -/
def psiDir (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) (y : UnitSphere d) (x : UnitSphere d) : ℝ :=
  if 0 < ρ x then
    (ρ x ^ (2 - m) * ⟪(y : AmbientSpace d), (x : AmbientSpace d) - invPowCenter d m ρ⟫) /
      psiDirDenom d m ρ (y : AmbientSpace d)
  else 0

/-- Definitional unfolding of `psiDir`. -/
theorem psiDir_def (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) (y x : UnitSphere d) :
    psiDir d m ρ y x = if 0 < ρ x then
      (ρ x ^ (2 - m) * ⟪(y : AmbientSpace d), (x : AmbientSpace d) - invPowCenter d m ρ⟫) /
        psiDirDenom d m ρ (y : AmbientSpace d)
    else 0 := (rfl)

/-- Negating the direction `y ∈ UnitSphere d` negates `psiDir d m ρ y`. -/
theorem psiDir_neg (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) (y : UnitSphere d) :
    psiDir d m ρ (-y) = -psiDir d m ρ y := by
  have hden : psiDirDenom d m ρ ((-y : UnitSphere d) : AmbientSpace d) =
      psiDirDenom d m ρ (y : AmbientSpace d) := by
    rw [psiDirDenom_def, psiDirDenom_def, coe_neg_sphere]
    exact setIntegral_congr_fun (isClosed_tsupport ρ).measurableSet fun z _ ↦ by
      rw [inner_neg_left, neg_sq]
  ext x; rw [Pi.neg_apply, psiDir_def, psiDir_def, hden, coe_neg_sphere]
  split_ifs with hx
  · rw [inner_neg_left, mul_neg, neg_div]
  · simp

/-- Set `𝒞 ⊆ 𝒜̃` of critical points of `calF` satisfying the implicit Euler–Lagrange identity
almost everywhere on `tsupport ρ`. -/
def criticalPointSet (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) : Set (UnitSphere d → ℝ) :=
  {ψ ∈ tildeAdmissibleSet d m ρ |
    ∀ᵐ x ∂sphereMeasure d, x ∈ tsupport ρ →
      ψ x = (‖firstMoment d ψ‖ ^ 2 * ρ x ^ (2 - m) *
        ⟪firstMoment d ψ, (x : AmbientSpace d) - invPowCenter d m ρ⟫) /
        psiDirDenom d m ρ (firstMoment d ψ)}

/-- Definitional unfolding of `criticalPointSet`. -/
theorem criticalPointSet_def (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) :
    criticalPointSet d m ρ = {ψ ∈ tildeAdmissibleSet d m ρ |
      ∀ᵐ x ∂sphereMeasure d, x ∈ tsupport ρ →
        ψ x = (‖firstMoment d ψ‖ ^ 2 * ρ x ^ (2 - m) *
          ⟪firstMoment d ψ, (x : AmbientSpace d) - invPowCenter d m ρ⟫) /
          psiDirDenom d m ρ (firstMoment d ψ)} := (rfl)

/-- Membership characterization for `criticalPointSet`. -/
@[simp, grind =]
theorem mem_criticalPointSet {d : ℕ} {m : ℝ} {ρ ψ : UnitSphere d → ℝ} :
    ψ ∈ criticalPointSet d m ρ ↔ ψ ∈ tildeAdmissibleSet d m ρ ∧
      ∀ᵐ x ∂sphereMeasure d, x ∈ tsupport ρ →
        ψ x = (‖firstMoment d ψ‖ ^ 2 * ρ x ^ (2 - m) *
          ⟪firstMoment d ψ, (x : AmbientSpace d) - invPowCenter d m ρ⟫) /
          psiDirDenom d m ρ (firstMoment d ψ) := Iff.rfl

/-- Inclusion `criticalPointSet d m ρ ⊆ tildeAdmissibleSet d m ρ`. -/
theorem criticalPointSet_subset_tildeAdmissibleSet (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) :
    criticalPointSet d m ρ ⊆ tildeAdmissibleSet d m ρ := fun _ h ↦ h.1

/-- Unit-moment slice `𝒞' = {ψ ∈ 𝒞 | ‖firstMoment d ψ‖ = 1}` of `criticalPointSet`. -/
def unitMomentCriticalSet (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) : Set (UnitSphere d → ℝ) :=
  {ψ ∈ criticalPointSet d m ρ | ‖firstMoment d ψ‖ = 1}

/-- Definitional unfolding of `unitMomentCriticalSet`. -/
theorem unitMomentCriticalSet_def (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) :
    unitMomentCriticalSet d m ρ = {ψ ∈ criticalPointSet d m ρ | ‖firstMoment d ψ‖ = 1} := (rfl)

/-- Membership characterization for `unitMomentCriticalSet`. -/
@[simp, grind =]
theorem mem_unitMomentCriticalSet {d : ℕ} {m : ℝ} {ρ ψ : UnitSphere d → ℝ} :
    ψ ∈ unitMomentCriticalSet d m ρ ↔ ψ ∈ criticalPointSet d m ρ ∧ ‖firstMoment d ψ‖ = 1 :=
  Iff.rfl

/-- Inclusion `unitMomentCriticalSet d m ρ ⊆ criticalPointSet d m ρ`. -/
theorem unitMomentCriticalSet_subset_criticalPointSet (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) :
    unitMomentCriticalSet d m ρ ⊆ criticalPointSet d m ρ := fun _ h ↦ h.1

/-! ### 3. Critical Directions, Moment Identities, and Minimization on `tildeAdmissibleSet` -/

private theorem psiDir_ae_eq_invPowWeight {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) (y : UnitSphere d) :
    psiDir d m ρ y =ᵐ[sphereMeasure d] fun x ↦
      (invPowWeight d m ρ x * ⟪(y : AmbientSpace d), (x : AmbientSpace d) - invPowCenter d m ρ⟫) /
        psiDirDenom d m ρ (y : AmbientSpace d) := by
  filter_upwards [(ae_restrict_iff' (isClosed_tsupport ρ).measurableSet).mp
    (ae_pos_on_tsupport_of_canonicalEquilibrium hd hm hκ hρ hcm)] with x hx
  rw [psiDir_def, invPowWeight_def]
  by_cases hts : x ∈ tsupport ρ
  · have hpos := hx hts; simp [hts, hpos]
  · have h0 : ρ x = 0 := Function.notMem_support.mp fun hs ↦ hts (subset_tsupport ρ hs)
    simp [hts, h0]

private theorem integral_invPowWeight_inner_sub_center {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ}
    (hm : 1 < m) (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) (v : AmbientSpace d) :
    ∫ x : UnitSphere d,
        invPowWeight d m ρ x * ⟪v, (x : AmbientSpace d) - invPowCenter d m ρ⟫ ∂sphereMeasure d =
      0 := by
  have hA := momentA_pos_of_canonicalEquilibrium hd hm hκ hρ hcm
  have hint := integrable_invPowWeight_of_canonicalEquilibrium hd hm hκ hρ hcm
  have hint_in := integrable_mul_inner hint v
  have hpt : (fun x : UnitSphere d ↦
        invPowWeight d m ρ x * ⟪v, (x : AmbientSpace d) - invPowCenter d m ρ⟫) =
      fun x ↦ invPowWeight d m ρ x * ⟪v, (x : AmbientSpace d)⟫ -
        ⟪v, invPowCenter d m ρ⟫ * invPowWeight d m ρ x := by
    ext x; rw [inner_sub_right]; ring
  rw [hpt, integral_sub hint_in (hint.const_mul _), integral_const_mul,
    ← inner_firstMoment_left v hint, integral_invPowWeight_eq_momentA, invPowCenter_def,
    generalCenterOfMass_def, integral_invPowWeight_eq_momentA, real_inner_smul_right]
  field_simp [hA.ne']; ring

private theorem firstMoment_invPowWeight_axis {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) :
    firstMoment d (fun x ↦ invPowWeight d m ρ x *
        ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d) - invPowCenter d m ρ⟫) =
      (momentC d m x₀ ρ - momentB d m x₀ ρ ^ 2 / momentA d m ρ) • (x₀ : AmbientSpace d) := by
  obtain ⟨h, hh⟩ := invPowWeight_zonal_of_canonicalEquilibrium hd hm hκ hρ hcm
  have hA := momentA_pos_of_canonicalEquilibrium hd hm hκ hρ hcm
  have hint := integrable_invPowWeight_of_canonicalEquilibrium hd hm hκ hρ hcm
  have hc_eq := invPowCenter_of_canonicalEquilibrium hd hm hκ hρ hcm
  let r : ℝ := momentB d m x₀ ρ / momentA d m ρ
  let g₁ : ℝ → ℝ := fun z ↦ h z * (z - r)
  have hfun : (fun x : UnitSphere d ↦ invPowWeight d m ρ x *
        ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d) - invPowCenter d m ρ⟫) =
      fun x : UnitSphere d ↦ g₁ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ := by
    ext x; dsimp only [g₁, r]
    rw [hh x, hc_eq, inner_sub_right, real_inner_smul_right, inner_self_unitSphere, mul_one]
  have hint_f : Integrable (fun x : UnitSphere d ↦
      g₁ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) (sphereMeasure d) := by
    rw [← hfun]
    exact integrable_mul_inner_sub hint (x₀ : AmbientSpace d) (invPowCenter d m ρ)
  rw [hfun, firstMoment_zonal x₀ hint_f]
  refine congrArg (· • (x₀ : AmbientSpace d)) ?_
  have hintC : Integrable (fun x : UnitSphere d ↦
      invPowWeight d m ρ x * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ^ 2)
      (sphereMeasure d) :=
    integrable_mul_continuous hint ((continuous_inner_const_left (x₀ : AmbientSpace d)).pow 2)
  have hintB := (integrable_mul_inner hint (x₀ : AmbientSpace d)).const_mul r
  have hexp : (fun x : UnitSphere d ↦
        g₁ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ *
          ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) =
      fun x ↦ invPowWeight d m ρ x * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ^ 2 -
        r * (invPowWeight d m ρ x * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) := by
    ext x; rw [← congrFun hfun x, hc_eq, inner_sub_right, real_inner_smul_right,
      inner_self_unitSphere, mul_one]
    dsimp only [r]; ring
  rw [hexp, integral_sub hintC hintB, integral_const_mul, ← setIntegral_tsupport_invPow_mul_eq,
    ← setIntegral_tsupport_invPow_mul_eq, ← momentC_def, ← momentB_def]
  dsimp only [r]; field_simp [hA.ne']

private theorem firstMoment_invPowWeight_ortho {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d))
    {u : AmbientSpace d} (hu : ⟪(x₀ : AmbientSpace d), u⟫ = 0) :
    firstMoment d (fun x ↦ invPowWeight d m ρ x *
        ⟪u, (x : AmbientSpace d) - invPowCenter d m ρ⟫) =
      ((momentA d m ρ - momentC d m x₀ ρ) / (d : ℝ)) • u := by
  have hc_eq := invPowCenter_of_canonicalEquilibrium hd hm hκ hρ hcm
  have hsub : ∀ x : UnitSphere d, ⟪u, (x : AmbientSpace d) - invPowCenter d m ρ⟫ =
      ⟪u, (x : AmbientSpace d)⟫ := fun x ↦ by
    rw [hc_eq, inner_sub_right, real_inner_smul_right,
      real_inner_comm (x₀ : AmbientSpace d) u, hu, mul_zero, sub_zero]
  simp_rw [hsub]
  rcases eq_or_ne u 0 with rfl | hu_ne
  · simp only [inner_zero_left, mul_zero, smul_zero]; exact firstMoment_zero d
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let x₁ : UnitSphere d := ⟨‖u‖⁻¹ • u, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hnu.le,
      inv_mul_cancel₀ hnu.ne']⟩
  have hu_eq : u = ‖u‖ • (x₁ : AmbientSpace d) := by simp [x₁, smul_inv_smul₀ hnu.ne']
  have horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0 := by
    change ⟪(x₀ : AmbientSpace d), ‖u‖⁻¹ • u⟫ = 0; rw [real_inner_smul_right, hu, mul_zero]
  suffices firstMoment d (fun x ↦ invPowWeight d m ρ x *
        ⟪(x₁ : AmbientSpace d), (x : AmbientSpace d)⟫) =
      ((momentA d m ρ - momentC d m x₀ ρ) / (d : ℝ)) • (x₁ : AmbientSpace d) by
    have hsm : (fun x : UnitSphere d ↦ invPowWeight d m ρ x * ⟪u, (x : AmbientSpace d)⟫) =
        fun x ↦ ‖u‖ * (invPowWeight d m ρ x * ⟪(x₁ : AmbientSpace d), (x : AmbientSpace d)⟫) := by
      ext x; conv_lhs => rw [hu_eq]
      rw [real_inner_smul_left]; ring
    rw [hsm, firstMoment_smul, this, smul_comm, ← hu_eq]
  obtain ⟨g, hg⟩ := exists_zonal_of_canonicalEquilibrium hd hm hκ hρ hcm
  obtain ⟨h, hh⟩ := invPowWeight_zonal_of_canonicalEquilibrium hd hm hκ hρ hcm
  have hint := integrable_invPowWeight_of_canonicalEquilibrium hd hm hκ hρ hcm
  let f : UnitSphere d → ℝ := fun x ↦
    invPowWeight d m ρ x * ⟪(x₁ : AmbientSpace d), (x : AmbientSpace d)⟫
  have hint_f : Integrable f (sphereMeasure d) := integrable_mul_inner hint (x₁ : AmbientSpace d)
  have hm₁_x₁ : ⟪(x₁ : AmbientSpace d), firstMoment d f⟫ =
      (momentA d m ρ - momentC d m x₀ ρ) / (d : ℝ) := by
    rw [inner_firstMoment_left _ hint_f]
    simp_rw [f, mul_assoc, ← sq, ← setIntegral_tsupport_invPow_mul_eq]
    exact setIntegral_tsupport_ortho_sq_zonal (by omega) m x₀ x₁ hg hint horth
  let R := reflectOrthogonal x₁
  have hRx₀ : R (x₀ : AmbientSpace d) = (x₀ : AmbientSpace d) :=
    reflectOrthogonal_apply_of_ortho x₁ (by rw [real_inner_comm]; exact horth)
  have hRf : (fun x ↦ f (R.sphereEquiv 1 x)) = fun x ↦ -f x := by
    ext x; dsimp only [f]
    have h1 : ⟪(x₀ : AmbientSpace d), (R.sphereEquiv 1 x : AmbientSpace d)⟫ =
        ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ := by
      rw [LinearIsometryEquiv.coe_sphereEquiv_apply]
      conv_lhs => rw [← hRx₀]
      exact R.inner_map_map _ _
    have h2 : ⟪(x₁ : AmbientSpace d), (R.sphereEquiv 1 x : AmbientSpace d)⟫ =
        -⟪(x₁ : AmbientSpace d), (x : AmbientSpace d)⟫ := by
      rw [LinearIsometryEquiv.coe_sphereEquiv_apply]
      calc ⟪(x₁ : AmbientSpace d), R (x : AmbientSpace d)⟫
          = ⟪R (x₁ : AmbientSpace d), R (R (x : AmbientSpace d))⟫ := (R.inner_map_map _ _).symm
        _ = -⟪(x₁ : AmbientSpace d), (x : AmbientSpace d)⟫ := by
            rw [reflectOrthogonal_apply_self, reflectOrthogonal_apply_reflectOrthogonal,
              inner_neg_left]
    rw [hh (R.sphereEquiv 1 x), h1, ← hh x, h2, mul_neg]
  have hRm : R (firstMoment d f) = -firstMoment d f := by
    have hc := firstMoment_comp_sphereEquiv R f
    rw [hRf, firstMoment_neg, reflectOrthogonal_symm] at hc; exact hc.symm
  refine ext_inner_left ℝ fun w ↦ ?_
  let w' : AmbientSpace d := w - ⟪(x₁ : AmbientSpace d), w⟫ • (x₁ : AmbientSpace d)
  have hw'_orth : ⟪(x₁ : AmbientSpace d), w'⟫ = 0 := by
    simp [w', inner_sub_right, real_inner_smul_right]
  have hw'_m : ⟪w', firstMoment d f⟫ = 0 := by
    have h1 : ⟪w', firstMoment d f⟫ = -⟪w', firstMoment d f⟫ :=
      (R.inner_map_map _ _).symm.trans (by
        rw [reflectOrthogonal_apply_of_ortho x₁ hw'_orth, hRm, inner_neg_right])
    linarith
  conv_lhs => rw [show w = w' + ⟪(x₁ : AmbientSpace d), w⟫ • (x₁ : AmbientSpace d) by simp [w']]
  rw [inner_add_left, hw'_m, zero_add, real_inner_smul_left, hm₁_x₁, real_inner_smul_right,
    real_inner_comm (x₁ : AmbientSpace d) w]; ring

private theorem firstMoment_invPowWeight_vec {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) (v : AmbientSpace d) :
    firstMoment d (fun x ↦ invPowWeight d m ρ x *
        ⟪v, (x : AmbientSpace d) - invPowCenter d m ρ⟫) =
      ((momentC d m x₀ ρ - momentB d m x₀ ρ ^ 2 / momentA d m ρ) *
          ⟪(x₀ : AmbientSpace d), v⟫) • (x₀ : AmbientSpace d) +
        ((momentA d m ρ - momentC d m x₀ ρ) / (d : ℝ)) •
          (v - ⟪(x₀ : AmbientSpace d), v⟫ • (x₀ : AmbientSpace d)) := by
  have hint := integrable_invPowWeight_of_canonicalEquilibrium hd hm hκ hρ hcm
  let v₀ : ℝ := ⟪(x₀ : AmbientSpace d), v⟫
  let v_perp : AmbientSpace d := v - v₀ • (x₀ : AmbientSpace d)
  have horth : ⟪(x₀ : AmbientSpace d), v_perp⟫ = 0 := by
    simp [v_perp, v₀, inner_sub_right, real_inner_smul_right]
  have hint1 := (integrable_mul_inner_sub hint (x₀ : AmbientSpace d)
    (invPowCenter d m ρ)).const_mul v₀
  have hint2 := integrable_mul_inner_sub hint v_perp (invPowCenter d m ρ)
  have hdecomp : (fun x : UnitSphere d ↦ invPowWeight d m ρ x *
        ⟪v, (x : AmbientSpace d) - invPowCenter d m ρ⟫) =
      fun x ↦ v₀ * (invPowWeight d m ρ x *
        ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d) - invPowCenter d m ρ⟫) +
        invPowWeight d m ρ x * ⟪v_perp, (x : AmbientSpace d) - invPowCenter d m ρ⟫ := by
    ext x; conv_lhs => rw [show v = v₀ • (x₀ : AmbientSpace d) + v_perp by simp [v_perp]]
    rw [inner_add_left, real_inner_smul_left]; ring
  rw [hdecomp, firstMoment_add hint1 hint2, firstMoment_smul,
    firstMoment_invPowWeight_axis hd hm hκ hρ hcm,
    firstMoment_invPowWeight_ortho hd hm hκ hρ hcm horth, smul_smul, mul_comm v₀]

private theorem psiDirDenom_vec {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d} (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) (v : AmbientSpace d) :
    psiDirDenom d m ρ v =
      (momentC d m x₀ ρ - momentB d m x₀ ρ ^ 2 / momentA d m ρ) *
          ⟪(x₀ : AmbientSpace d), v⟫ ^ 2 +
        ((momentA d m ρ - momentC d m x₀ ρ) / (d : ℝ)) *
          ‖v - ⟪(x₀ : AmbientSpace d), v⟫ • (x₀ : AmbientSpace d)‖ ^ 2 := by
  have hint := integrable_invPowWeight_of_canonicalEquilibrium hd hm hκ hρ hcm
  let f : UnitSphere d → ℝ := fun z ↦
    invPowWeight d m ρ z * ⟪v, (z : AmbientSpace d) - invPowCenter d m ρ⟫
  have hint_f : Integrable f (sphereMeasure d) :=
    integrable_mul_inner_sub hint v (invPowCenter d m ρ)
  have hint_in : Integrable (fun z : UnitSphere d ↦ f z * ⟪v, (z : AmbientSpace d)⟫)
      (sphereMeasure d) := integrable_mul_inner hint_f v
  rw [psiDirDenom_def, setIntegral_tsupport_invPow_mul_eq]
  have hpt : (fun z : UnitSphere d ↦
        invPowWeight d m ρ z * ⟪v, (z : AmbientSpace d) - invPowCenter d m ρ⟫ ^ 2) =
      fun z ↦ f z * ⟪v, (z : AmbientSpace d)⟫ - ⟪v, invPowCenter d m ρ⟫ * f z := by
    ext z; dsimp only [f]; rw [sq, ← mul_assoc, inner_sub_right]; ring
  rw [hpt, integral_sub hint_in (hint_f.const_mul _), integral_const_mul,
    integral_invPowWeight_inner_sub_center hd hm hκ hρ hcm v, mul_zero, sub_zero,
    ← inner_firstMoment_left v hint_f, firstMoment_invPowWeight_vec hd hm hκ hρ hcm v]
  let v₀ : ℝ := ⟪(x₀ : AmbientSpace d), v⟫
  let v_perp : AmbientSpace d := v - v₀ • (x₀ : AmbientSpace d)
  have horth : ⟪(x₀ : AmbientSpace d), v_perp⟫ = 0 := by
    simp [v_perp, v₀, inner_sub_right, real_inner_smul_right]
  change ⟪v, ((momentC d m x₀ ρ - momentB d m x₀ ρ ^ 2 / momentA d m ρ) * v₀) •
      (x₀ : AmbientSpace d) + ((momentA d m ρ - momentC d m x₀ ρ) / (d : ℝ)) • v_perp⟫ =
    (momentC d m x₀ ρ - momentB d m x₀ ρ ^ 2 / momentA d m ρ) * v₀ ^ 2 +
      ((momentA d m ρ - momentC d m x₀ ρ) / (d : ℝ)) * ‖v_perp‖ ^ 2
  conv_lhs => rw [show v = v₀ • (x₀ : AmbientSpace d) + v_perp by simp [v_perp]]
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, inner_self_unitSphere, horth,
    real_inner_comm (x₀ : AmbientSpace d) v_perp, horth, real_inner_self_eq_norm_sq]; ring

private theorem psiDir_quad_integral_and_moment {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) (y : UnitSphere d) :
    IntegrableOn (fun x ↦ ρ x ^ (m - 2) * psiDir d m ρ y x ^ 2) (tsupport ρ) (sphereMeasure d) ∧
      (∫ x in tsupport ρ, ρ x ^ (m - 2) * psiDir d m ρ y x ^ 2 ∂sphereMeasure d =
        (psiDirDenom d m ρ (y : AmbientSpace d))⁻¹) ∧
      firstMoment d (psiDir d m ρ y) = (psiDirDenom d m ρ (y : AmbientSpace d))⁻¹ •
        (((momentC d m x₀ ρ - momentB d m x₀ ρ ^ 2 / momentA d m ρ) *
            ⟪(x₀ : AmbientSpace d), (y : AmbientSpace d)⟫) • (x₀ : AmbientSpace d) +
          ((momentA d m ρ - momentC d m x₀ ρ) / (d : ℝ)) •
            ((y : AmbientSpace d) -
              ⟪(x₀ : AmbientSpace d), (y : AmbientSpace d)⟫ • (x₀ : AmbientSpace d))) := by
  have hD := psiDirDenom_pos hd hm hκ hρ hcm y
  have hint := integrable_invPowWeight_of_canonicalEquilibrium hd hm hκ hρ hcm
  let D : ℝ := psiDirDenom d m ρ (y : AmbientSpace d)
  let L : UnitSphere d → ℝ := fun x ↦
    ⟪(y : AmbientSpace d), (x : AmbientSpace d) - invPowCenter d m ρ⟫
  have hdom : IntegrableOn (fun x ↦ (ρ x ^ (2 - m) * L x ^ 2) / D ^ 2)
      (tsupport ρ) (sphereMeasure d) :=
    (integrableOn_tsupport_invPow_mul hint (fun x ↦ L x ^ 2)
      ((continuous_inner_sub_const (y : AmbientSpace d) (invPowCenter d m ρ)).pow 2)).div_const
      (D ^ 2)
  have hae_quad : (fun x ↦ ρ x ^ (m - 2) * psiDir d m ρ y x ^ 2) =ᵐ[(sphereMeasure d).restrict
      (tsupport ρ)] fun x ↦ (ρ x ^ (2 - m) * L x ^ 2) / D ^ 2 := by
    filter_upwards [ae_pos_on_tsupport_of_canonicalEquilibrium hd hm hκ hρ hcm] with x hx
    dsimp only [L, D]; rw [psiDir_def]; simp only [hx, ↓reduceIte, div_pow, ← mul_div_assoc]
    congr 1
    calc ρ x ^ (m - 2) * (ρ x ^ (2 - m) *
            ⟪(y : AmbientSpace d), (x : AmbientSpace d) - invPowCenter d m ρ⟫) ^ 2
        = (ρ x ^ (m - 2) * ρ x ^ (2 - m)) * (ρ x ^ (2 - m) *
            ⟪(y : AmbientSpace d), (x : AmbientSpace d) - invPowCenter d m ρ⟫ ^ 2) := by ring
      _ = ρ x ^ (2 - m) *
            ⟪(y : AmbientSpace d), (x : AmbientSpace d) - invPowCenter d m ρ⟫ ^ 2 := by
          rw [rpow_sub_two_mul_two_sub hx m, one_mul]
  have hval_quad : ∫ x in tsupport ρ, ρ x ^ (m - 2) * psiDir d m ρ y x ^ 2 ∂sphereMeasure d =
      D⁻¹ := by
    rw [integral_congr_ae hae_quad, integral_div, ← psiDirDenom_def]
    change D / D ^ 2 = D⁻¹; field_simp [hD.ne']
  have hae_psi := psiDir_ae_eq_invPowWeight hd hm hκ hρ hcm y
  have hfm : firstMoment d (psiDir d m ρ y) = D⁻¹ •
      firstMoment d (fun x ↦ invPowWeight d m ρ x * L x) := by
    have hcongr : firstMoment d (psiDir d m ρ y) =
        firstMoment d (fun x ↦ D⁻¹ * (invPowWeight d m ρ x * L x)) := by
      rw [firstMoment_def, firstMoment_def]
      exact integral_congr_ae (hae_psi.mono fun x hx ↦ by
        dsimp only [D, L] at hx ⊢; rw [hx, div_eq_inv_mul])
    exact hcongr.trans (firstMoment_smul d D⁻¹ _)
  rw [hfm, firstMoment_invPowWeight_vec hd hm hκ hρ hcm (y : AmbientSpace d)]
  exact ⟨hdom.congr hae_quad.symm, hval_quad, rfl⟩

private theorem calF_psiDir_eq_formula {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) (y : UnitSphere d) :
    let D₀ := momentC d m x₀ ρ - momentB d m x₀ ρ ^ 2 / momentA d m ρ
    let D₁ := (momentA d m ρ - momentC d m x₀ ρ) / (d : ℝ)
    let c := ⟪(x₀ : AmbientSpace d), (y : AmbientSpace d)⟫
    0 < ‖firstMoment d (psiDir d m ρ y)‖ ^ 2 ∧
      calF d m ρ (psiDir d m ρ y) =
        (D₀ * c ^ 2 + D₁ * (1 - c ^ 2)) / (D₀ ^ 2 * c ^ 2 + D₁ ^ 2 * (1 - c ^ 2)) := by
  intro D₀ D₁ c
  have hA := momentA_pos_of_canonicalEquilibrium hd hm hκ hρ hcm
  have hD₀ : 0 < D₀ := by
    have hlt := momentB_sq_lt_momentA_mul_momentC_of_canonicalEquilibrium hd hm hκ hρ hcm
    dsimp only [D₀]; rw [sub_pos, div_lt_iff₀ hA]; linarith
  have hD₁ : 0 < D₁ := div_pos
    (sub_pos.mpr (momentC_lt_momentA_of_canonicalEquilibrium hd hm hκ hρ hcm))
    (Nat.cast_pos.mpr (by omega))
  have hD := psiDirDenom_pos hd hm hκ hρ hcm y
  obtain ⟨_, hquad, hfm⟩ := psiDir_quad_integral_and_moment hd hm hκ hρ hcm y
  let y_perp := (y : AmbientSpace d) - c • (x₀ : AmbientSpace d)
  have horth : ⟪(x₀ : AmbientSpace d), y_perp⟫ = 0 := by
    simp [y_perp, c, inner_sub_right, real_inner_smul_right]
  have hy_perp_sq : ‖y_perp‖ ^ 2 = 1 - c ^ 2 := by
    have h := norm_sq_eq_inner_sq_add_perp_sq x₀ (y : AmbientSpace d)
    rw [norm_coe_unitSphere, one_pow] at h; dsimp only [y_perp, c]; linarith
  have hden_eq : psiDirDenom d m ρ (y : AmbientSpace d) = D₀ * c ^ 2 + D₁ * (1 - c ^ 2) := by
    rw [psiDirDenom_vec hd hm hκ hρ hcm (y : AmbientSpace d), hy_perp_sq]
  have hvec_sq : ‖(D₀ * c) • (x₀ : AmbientSpace d) + D₁ • y_perp‖ ^ 2 =
      D₀ ^ 2 * c ^ 2 + D₁ ^ 2 * (1 - c ^ 2) := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      norm_coe_unitSphere, mul_one, mul_pow, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, horth, mul_zero, mul_zero, mul_zero, add_zero, hy_perp_sq]; ring
  have hnorm_sq : ‖firstMoment d (psiDir d m ρ y)‖ ^ 2 =
      (D₀ ^ 2 * c ^ 2 + D₁ ^ 2 * (1 - c ^ 2)) / psiDirDenom d m ρ (y : AmbientSpace d) ^ 2 := by
    rw [hfm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD.le), mul_pow, inv_pow]
    change (psiDirDenom d m ρ (y : AmbientSpace d) ^ 2)⁻¹ *
      ‖(D₀ * c) • (x₀ : AmbientSpace d) + D₁ • y_perp‖ ^ 2 = _
    rw [hvec_sq, div_eq_inv_mul]
  have hc_le : 0 ≤ 1 - c ^ 2 := by
    have hc_mem := inner_unitSphere_mem_Icc x₀ y; dsimp only [c]; nlinarith [hc_mem.1, hc_mem.2]
  have hnum_pos : 0 < D₀ ^ 2 * c ^ 2 + D₁ ^ 2 * (1 - c ^ 2) := by
    rcases eq_or_lt_of_le (sq_nonneg c) with hc0 | hc_pos
    · rw [← hc0, mul_zero, zero_add, sub_zero, mul_one]; exact sq_pos_of_pos hD₁
    · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hD₀) hc_pos)
        (mul_nonneg (sq_nonneg D₁) hc_le)
  have hfm_pos : 0 < ‖firstMoment d (psiDir d m ρ y)‖ ^ 2 :=
    hnorm_sq ▸ div_pos hnum_pos (sq_pos_of_pos hD)
  refine ⟨hfm_pos, ?_⟩
  rw [calF_def, hquad, hnorm_sq, hden_eq]; field_simp [hden_eq ▸ hD.ne', hnum_pos.ne']

/-- For every direction `y : UnitSphere d`, `psiDir d m ρ y` belongs to `tildeAdmissibleSet d m ρ`
at any canonical equilibrium (`2 ≤ d`, `1 < m`, `0 < κ`). -/
theorem psiDir_mem_tildeAdmissibleSet {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d} (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) (y : UnitSphere d) :
    psiDir d m ρ y ∈ tildeAdmissibleSet d m ρ := by
  have hint := integrable_invPowWeight_of_canonicalEquilibrium hd hm hκ hρ hcm
  have hae := psiDir_ae_eq_invPowWeight hd hm hκ hρ hcm y
  have hint_rhs :=
    (integrable_mul_inner_sub hint (y : AmbientSpace d) (invPowCenter d m ρ)).div_const
      (psiDirDenom d m ρ (y : AmbientSpace d))
  have hcompl : ∀ x ∉ tsupport ρ, psiDir d m ρ y x = 0 := fun x hx ↦ by
    have h0 : ρ x = 0 := Function.notMem_support.mp fun hs ↦ hx (subset_tsupport ρ hs)
    simp [psiDir_def, h0]
  have hmean : ∫ x in tsupport ρ, psiDir d m ρ y x ∂sphereMeasure d = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, integral_congr_ae hae,
      integral_div, integral_invPowWeight_inner_sub_center hd hm hκ hρ hcm (y : AmbientSpace d),
      zero_div]
  obtain ⟨hquad_int, _, _⟩ := psiDir_quad_integral_and_moment hd hm hκ hρ hcm y
  obtain ⟨hfm_pos, _⟩ := calF_psiDir_eq_formula hd hm hκ hρ hcm y
  exact ⟨hint_rhs.congr hae.symm, hcompl, hmean, hquad_int,
    fun h0 ↦ (by simp [h0] at hfm_pos : False)⟩

/-- Strict positivity `0 < calF d m ρ (psiDir d m ρ y)` for every direction `y : UnitSphere d` at
any canonical equilibrium (`2 ≤ d`, `1 < m`, `0 < κ`). -/
theorem calF_psiDir_pos {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d} (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) (y : UnitSphere d) :
    0 < calF d m ρ (psiDir d m ρ y) := by
  obtain ⟨_, hquad, _⟩ := psiDir_quad_integral_and_moment hd hm hκ hρ hcm y
  rw [calF_def, hquad]
  exact div_pos (inv_pos.mpr (psiDirDenom_pos hd hm hκ hρ hcm y))
    (calF_psiDir_eq_formula hd hm hκ hρ hcm y).1

private theorem psiDir_mem_unitMomentCriticalSet_of_firstMoment_eq {d : ℕ} (hd : 2 ≤ d)
    {m κ lam : ℝ} (hm : 1 < m) (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ y : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d))
    (hfm : firstMoment d (psiDir d m ρ y) = (y : AmbientSpace d)) :
    psiDir d m ρ y ∈ unitMomentCriticalSet d m ρ ∧
      calF d m ρ (psiDir d m ρ y) = (psiDirDenom d m ρ (y : AmbientSpace d))⁻¹ := by
  have hnorm : ‖firstMoment d (psiDir d m ρ y)‖ = 1 := by rw [hfm, norm_coe_unitSphere]
  obtain ⟨_, hquad, _⟩ := psiDir_quad_integral_and_moment hd hm hκ hρ hcm y
  refine ⟨⟨⟨psiDir_mem_tildeAdmissibleSet hd hm hκ hρ hcm y, ?_⟩, hnorm⟩, ?_⟩
  · filter_upwards [(ae_restrict_iff' (isClosed_tsupport ρ).measurableSet).mp
      (ae_pos_on_tsupport_of_canonicalEquilibrium hd hm hκ hρ hcm)] with x hx hts
    have hpos := hx hts; simp [psiDir_def, hpos, hfm]
  · rw [calF_def, hquad, hnorm, one_pow, div_one]

/-- First moment of the axial trial perturbation `psiDir d m ρ x₀` equals `x₀`. -/
theorem firstMoment_psiDir_axis {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d} (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) :
    firstMoment d (psiDir d m ρ x₀) = (x₀ : AmbientSpace d) := by
  have hD := psiDirDenom_pos hd hm hκ hρ hcm x₀
  obtain ⟨_, _, hfm⟩ := psiDir_quad_integral_and_moment hd hm hκ hρ hcm x₀
  have hden := psiDirDenom_vec hd hm hκ hρ hcm (x₀ : AmbientSpace d)
  rw [inner_self_unitSphere, one_smul, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
    add_zero, one_pow, mul_one] at hden
  rw [hfm, inner_self_unitSphere, mul_one, one_smul, sub_self, smul_zero, add_zero, ← hden,
    inv_smul_smul₀ hD.ne']

/-- The axial trial perturbation `psiDir d m ρ x₀` lies in `unitMomentCriticalSet d m ρ`. -/
theorem psiDir_axis_mem_unitMomentCriticalSet {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) :
    psiDir d m ρ x₀ ∈ unitMomentCriticalSet d m ρ :=
  (psiDir_mem_unitMomentCriticalSet_of_firstMoment_eq hd hm hκ hρ hcm
    (firstMoment_psiDir_axis hd hm hκ hρ hcm)).1

/-- Rayleigh quotient of `psiDir d m ρ x₀` equals `(psiDirDenom d m ρ x₀)⁻¹`. -/
theorem calF_psiDir_axis {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d} (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) :
    calF d m ρ (psiDir d m ρ x₀) = (psiDirDenom d m ρ (x₀ : AmbientSpace d))⁻¹ :=
  (psiDir_mem_unitMomentCriticalSet_of_firstMoment_eq hd hm hκ hρ hcm
    (firstMoment_psiDir_axis hd hm hκ hρ hcm)).2

/-- First moment of the antipodal trial perturbation `psiDir d m ρ (-x₀)` equals `-x₀`. -/
theorem firstMoment_psiDir_neg_axis {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d} (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) :
    firstMoment d (psiDir d m ρ (-x₀)) = -(x₀ : AmbientSpace d) := by
  rw [psiDir_neg]; exact (firstMoment_neg d (psiDir d m ρ x₀)).trans
    (congrArg Neg.neg (firstMoment_psiDir_axis hd hm hκ hρ hcm))

/-- The antipodal trial perturbation `psiDir d m ρ (-x₀)` lies in `unitMomentCriticalSet d m ρ`. -/
theorem psiDir_neg_axis_mem_unitMomentCriticalSet {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) :
    psiDir d m ρ (-x₀) ∈ unitMomentCriticalSet d m ρ :=
  (psiDir_mem_unitMomentCriticalSet_of_firstMoment_eq hd hm hκ hρ hcm
    ((firstMoment_psiDir_neg_axis hd hm hκ hρ hcm).trans (coe_neg_sphere x₀).symm)).1

/-- For any unit vector `x₁` orthogonal to `x₀`, `firstMoment d (psiDir d m ρ x₁) = x₁`. -/
theorem firstMoment_psiDir_ortho {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    {ρ : UnitSphere d → ℝ} {x₀ x₁ : UnitSphere d} (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d))
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0) :
    firstMoment d (psiDir d m ρ x₁) = (x₁ : AmbientSpace d) := by
  have hD := psiDirDenom_pos hd hm hκ hρ hcm x₁
  obtain ⟨_, _, hfm⟩ := psiDir_quad_integral_and_moment hd hm hκ hρ hcm x₁
  have hden := psiDirDenom_vec hd hm hκ hρ hcm (x₁ : AmbientSpace d)
  rw [horth, zero_pow two_ne_zero, mul_zero, zero_add, zero_smul, sub_zero, norm_coe_unitSphere,
    one_pow, mul_one] at hden
  rw [hfm, horth, mul_zero, zero_smul, zero_add, sub_zero, ← hden, inv_smul_smul₀ hD.ne']

/-- For any unit vector `x₁` orthogonal to `x₀`, `psiDir d m ρ x₁` lies in
`unitMomentCriticalSet d m ρ`. -/
theorem psiDir_ortho_mem_unitMomentCriticalSet {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ x₁ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d))
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0) :
    psiDir d m ρ x₁ ∈ unitMomentCriticalSet d m ρ :=
  (psiDir_mem_unitMomentCriticalSet_of_firstMoment_eq hd hm hκ hρ hcm
    (firstMoment_psiDir_ortho hd hm hκ hρ hcm horth)).1

/-- For any unit vector `x₁` orthogonal to `x₀`, `calF d m ρ (psiDir d m ρ x₁)` equals
`(psiDirDenom d m ρ x₁)⁻¹`. -/
theorem calF_psiDir_ortho {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    {ρ : UnitSphere d → ℝ} {x₀ x₁ : UnitSphere d} (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d))
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0) :
    calF d m ρ (psiDir d m ρ x₁) = (psiDirDenom d m ρ (x₁ : AmbientSpace d))⁻¹ :=
  (psiDir_mem_unitMomentCriticalSet_of_firstMoment_eq hd hm hκ hρ hcm
    (firstMoment_psiDir_ortho hd hm hκ hρ hcm horth)).2

/-- Every direction `y ∈ UnitSphere d` parallel or orthogonal to `x₀` yields a unit-moment
critical point `psiDir d m ρ y ∈ unitMomentCriticalSet d m ρ`. -/
theorem lemma_psiDir_mem_unitMomentCriticalSet {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ y : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d))
    (hy : (∃ c : ℝ, (y : AmbientSpace d) = c • (x₀ : AmbientSpace d)) ∨
      ⟪(x₀ : AmbientSpace d), (y : AmbientSpace d)⟫ = 0) :
    psiDir d m ρ y ∈ unitMomentCriticalSet d m ρ := by
  rcases hy with ⟨c, hc⟩ | horth
  · have h1 := congrArg norm hc
    rw [norm_coe_unitSphere, norm_smul, Real.norm_eq_abs, norm_coe_unitSphere, mul_one] at h1
    rcases (abs_eq (zero_le_one' ℝ)).mp h1.symm with rfl | rfl
    · rw [one_smul] at hc; rw [Subtype.ext hc]
      exact psiDir_axis_mem_unitMomentCriticalSet hd hm hκ hρ hcm
    · rw [neg_one_smul, ← coe_neg_sphere] at hc; rw [Subtype.ext hc]
      exact psiDir_neg_axis_mem_unitMomentCriticalSet hd hm hκ hρ hcm
  · exact psiDir_ortho_mem_unitMomentCriticalSet hd hm hκ hρ hcm horth

/-- Reciprocal identity `(calF d m ρ (psiDir d m ρ x₀))⁻¹ = momentC - momentB^2 / momentA`. -/
theorem calF_inv_psiDir_axis {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d} (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) :
    (calF d m ρ (psiDir d m ρ x₀))⁻¹ =
      momentC d m x₀ ρ - momentB d m x₀ ρ ^ 2 / momentA d m ρ := by
  rw [calF_psiDir_axis hd hm hκ hρ hcm, inv_inv, psiDirDenom_vec hd hm hκ hρ hcm,
    inner_self_unitSphere, one_pow, mul_one, one_smul, sub_self, norm_zero, zero_pow two_ne_zero,
    mul_zero, add_zero]

/-- Reciprocal identity `(calF d m ρ (psiDir d m ρ x₁))⁻¹ = (momentA - momentC) / d` for
`x₁ ⊥ x₀`. -/
theorem calF_inv_psiDir_ortho {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    {ρ : UnitSphere d → ℝ} {x₀ x₁ : UnitSphere d} (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d))
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0) :
    (calF d m ρ (psiDir d m ρ x₁))⁻¹ = (momentA d m ρ - momentC d m x₀ ρ) / (d : ℝ) := by
  rw [calF_psiDir_ortho hd hm hκ hρ hcm horth, inv_inv, psiDirDenom_vec hd hm hκ hρ hcm,
    horth, zero_pow two_ne_zero, mul_zero, zero_add, zero_smul, sub_zero, norm_coe_unitSphere,
    one_pow, mul_one]

/-- Combined weighted-moment formulas for `(calF d m ρ (psiDir d m ρ x₀))⁻¹` and
`(calF d m ρ (psiDir d m ρ x₁))⁻¹` when `⟪x₀, x₁⟫ = 0`. -/
theorem prop_calF_inv_psiDir_moments {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    {ρ : UnitSphere d → ℝ} {x₀ x₁ : UnitSphere d} (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d))
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0) :
    (calF d m ρ (psiDir d m ρ x₀))⁻¹ =
        momentC d m x₀ ρ - momentB d m x₀ ρ ^ 2 / momentA d m ρ ∧
      (calF d m ρ (psiDir d m ρ x₁))⁻¹ = (momentA d m ρ - momentC d m x₀ ρ) / (d : ℝ) :=
  ⟨calF_inv_psiDir_axis hd hm hκ hρ hcm, calF_inv_psiDir_ortho hd hm hκ hρ hcm horth⟩

/-- Rotational invariance of `calF d m ρ (psiDir d m ρ y)` with respect to `⟪y, x₀⟫`. -/
theorem lemma_calF_psiDir_eq_of_inner_eq {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ y y' : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d))
    (h : ⟪(y : AmbientSpace d), (x₀ : AmbientSpace d)⟫ =
      ⟪(y' : AmbientSpace d), (x₀ : AmbientSpace d)⟫) :
    calF d m ρ (psiDir d m ρ y) = calF d m ρ (psiDir d m ρ y') := by
  have hcomm : ⟪(x₀ : AmbientSpace d), (y : AmbientSpace d)⟫ =
      ⟪(x₀ : AmbientSpace d), (y' : AmbientSpace d)⟫ := by
    rw [real_inner_comm, h, real_inner_comm]
  rw [(calF_psiDir_eq_formula hd hm hκ hρ hcm y).2,
    (calF_psiDir_eq_formula hd hm hκ hρ hcm y').2, hcomm]

/-- Maximum of the trigonometric weighted average `(cos^2 α * X^2 + sin^2 α * Y^2) /`
`(cos^2 α * X + sin^2 α * Y)` over `α ∈ [0, π]` equals `max X Y` for `0 < X` and `0 < Y`. -/
theorem lemma_weighted_average_max {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    IsGreatest ((fun α : ℝ ↦ (Real.cos α ^ 2 * X ^ 2 + Real.sin α ^ 2 * Y ^ 2) /
      (Real.cos α ^ 2 * X + Real.sin α ^ 2 * Y)) '' Icc 0 Real.pi) (max X Y) := by
  refine ⟨?_, ?_⟩
  · rcases le_total X Y with hle | hle
    · refine ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
      simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, max_eq_right hle]
      field_simp [hY.ne']; ring
    · refine ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, ?_⟩
      simp only [Real.cos_zero, Real.sin_zero, max_eq_left hle]
      field_simp [hX.ne']; ring
  · rintro _ ⟨α, _, rfl⟩
    have hden_ge : min X Y ≤ Real.cos α ^ 2 * X + Real.sin α ^ 2 * Y := by
      calc min X Y = (Real.cos α ^ 2 + Real.sin α ^ 2) * min X Y := by
              rw [Real.cos_sq_add_sin_sq, one_mul]
        _ ≤ Real.cos α ^ 2 * X + Real.sin α ^ 2 * Y := by
            nlinarith [sq_nonneg (Real.cos α), sq_nonneg (Real.sin α), min_le_left X Y,
              min_le_right X Y]
    rw [div_le_iff₀ ((lt_min hX hY).trans_le hden_ge)]
    have h1 : Real.cos α ^ 2 * X ^ 2 ≤ Real.cos α ^ 2 * (X * max X Y) :=
      mul_le_mul_of_nonneg_left (by nlinarith [hX, le_max_left X Y]) (sq_nonneg _)
    have h2 : Real.sin α ^ 2 * Y ^ 2 ≤ Real.sin α ^ 2 * (Y * max X Y) :=
      mul_le_mul_of_nonneg_left (by nlinarith [hY, le_max_right X Y]) (sq_nonneg _)
    linarith

/-- Minimization of `calF d m ρ (psiDir d m ρ y)` over `y ∈ UnitSphere d` reduces to
`min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁))` for any `x₁ ⊥ x₀`. -/
theorem prop_min_calF_psiDir {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    {ρ : UnitSphere d → ℝ} {x₀ x₁ : UnitSphere d} (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d))
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0) :
    IsLeast ((fun y : UnitSphere d ↦ calF d m ρ (psiDir d m ρ y)) '' univ)
      (min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁))) := by
  refine ⟨?_, ?_⟩
  · rcases le_total (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁)) with hle | hle
    · exact ⟨x₀, mem_univ x₀, (min_eq_left hle).symm⟩
    · exact ⟨x₁, mem_univ x₁, (min_eq_right hle).symm⟩
  · rintro _ ⟨y, _, rfl⟩
    let F₀ := calF d m ρ (psiDir d m ρ x₀); let F₁ := calF d m ρ (psiDir d m ρ x₁)
    have hF₀ := calF_psiDir_pos hd hm hκ hρ hcm x₀
    have hF₁ := calF_psiDir_pos hd hm hκ hρ hcm x₁
    have hFy := calF_psiDir_pos hd hm hκ hρ hcm y
    let X := F₀⁻¹; let Y := F₁⁻¹
    have hX : 0 < X := inv_pos.mpr hF₀; have hY : 0 < Y := inv_pos.mpr hF₁
    let α := colatitude x₀ y
    have hsin_sq : 1 - ⟪(x₀ : AmbientSpace d), (y : AmbientSpace d)⟫ ^ 2 = Real.sin α ^ 2 := by
      rw [← cos_colatitude x₀ y]; linear_combination -(Real.sin_sq_add_cos_sq α)
    have hinv_eq : (calF d m ρ (psiDir d m ρ y))⁻¹ =
        (Real.cos α ^ 2 * X ^ 2 + Real.sin α ^ 2 * Y ^ 2) /
          (Real.cos α ^ 2 * X + Real.sin α ^ 2 * Y) := by
      rw [(calF_psiDir_eq_formula hd hm hκ hρ hcm y).2, inv_div, ← calF_inv_psiDir_axis hd hm hκ
        hρ hcm, ← calF_inv_psiDir_ortho hd hm hκ hρ hcm horth, hsin_sq, ← cos_colatitude x₀ y]
      dsimp only [α, X, Y, F₀, F₁]; ring
    have hub : (calF d m ρ (psiDir d m ρ y))⁻¹ ≤ max X Y :=
      hinv_eq ▸ (lemma_weighted_average_max hX hY).2 ⟨α, colatitude_mem_Icc x₀ y, rfl⟩
    have hmin_inv : (max X Y)⁻¹ = min F₀ F₁ := by
      rcases le_total F₀ F₁ with hle | hle
      · rw [min_eq_left hle, max_eq_left ((inv_le_inv₀ hF₁ hF₀).mpr hle), inv_inv]
      · rw [min_eq_right hle, max_eq_right ((inv_le_inv₀ hF₀ hF₁).mpr hle), inv_inv]
    rwa [← hmin_inv, inv_le_comm₀ (lt_max_of_lt_left hX) hFy]

/-- Exact weighted orthogonal-projection identity decomposing `∫_{tsupport ρ} ρ^(m - 2) ψ^2`
into a nonnegative residual square integral plus the axial and orthogonal Rayleigh components. -/
theorem integral_tsupport_rpow_sub_weightedProj_sq {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ}
    (hm : 1 < m) (hκ : 0 < κ) {ρ ψ : UnitSphere d → ℝ} {x₀ x₁ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d))
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0)
    (hψ : ψ ∈ tildeAdmissibleSet d m ρ) :
    let μ := firstMoment d ψ
    let μ₀ := ⟪(x₀ : AmbientSpace d), μ⟫
    let μ_perp := μ - μ₀ • (x₀ : AmbientSpace d)
    let z : UnitSphere d → ℝ := fun x ↦ if 0 < ρ x then
      ρ x ^ (2 - m) * (calF d m ρ (psiDir d m ρ x₀) * μ₀ *
          ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d) - invPowCenter d m ρ⟫ +
        calF d m ρ (psiDir d m ρ x₁) * ⟪μ_perp, (x : AmbientSpace d)⟫)
      else 0
    IntegrableOn (fun x ↦ ρ x ^ (m - 2) * (ψ x - z x) ^ 2) (tsupport ρ) (sphereMeasure d) ∧
      ∫ x in tsupport ρ, ρ x ^ (m - 2) * (ψ x - z x) ^ 2 ∂sphereMeasure d =
        (∫ x in tsupport ρ, ρ x ^ (m - 2) * ψ x ^ 2 ∂sphereMeasure d) -
          (calF d m ρ (psiDir d m ρ x₀) * μ₀ ^ 2 +
            calF d m ρ (psiDir d m ρ x₁) * ‖μ_perp‖ ^ 2) := by
  intro μ μ₀ μ_perp z
  obtain ⟨hψ_int, hψ_compl, hψ_mean, hψ_quad, _⟩ := hψ
  have hint := integrable_invPowWeight_of_canonicalEquilibrium hd hm hκ hρ hcm
  have hc_eq := invPowCenter_of_canonicalEquilibrium hd hm hκ hρ hcm
  let F₀ := calF d m ρ (psiDir d m ρ x₀); let F₁ := calF d m ρ (psiDir d m ρ x₁)
  have hF₀_pos := calF_psiDir_pos hd hm hκ hρ hcm x₀
  have hF₁_pos := calF_psiDir_pos hd hm hκ hρ hcm x₁
  let a : ℝ := F₀ * μ₀; let w_perp : AmbientSpace d := F₁ • μ_perp
  have horth_μ : ⟪(x₀ : AmbientSpace d), μ_perp⟫ = 0 := by
    simp [μ_perp, μ₀, inner_sub_right, real_inner_smul_right]
  have horth_w : ⟪(x₀ : AmbientSpace d), w_perp⟫ = 0 := by
    simp [w_perp, real_inner_smul_right, horth_μ]
  let v : AmbientSpace d := a • (x₀ : AmbientSpace d) + w_perp
  let L : UnitSphere d → ℝ := fun x ↦ ⟪v, (x : AmbientSpace d) - invPowCenter d m ρ⟫
  have hz_eq : ∀ x, 0 < ρ x → z x = ρ x ^ (2 - m) * L x := fun x hx ↦ by
    have hw_sub : ⟪w_perp, (x : AmbientSpace d) - invPowCenter d m ρ⟫ =
        F₁ * ⟪μ_perp, (x : AmbientSpace d)⟫ := by
      rw [inner_sub_right, hc_eq, real_inner_smul_right,
        real_inner_comm (x₀ : AmbientSpace d) w_perp, horth_w, mul_zero, sub_zero]
      dsimp only [w_perp]; rw [real_inner_smul_left]
    dsimp only [z, L, v]
    simp only [hx, ↓reduceIte]
    rw [inner_add_left, real_inner_smul_left, hw_sub]
  have hint_cross : Integrable (fun x ↦ ψ x * L x) (sphereMeasure d) :=
    integrable_mul_inner_sub hψ_int v (invPowCenter d m ρ)
  have hint_L2 : IntegrableOn (fun x ↦ ρ x ^ (2 - m) * L x ^ 2) (tsupport ρ) (sphereMeasure d) :=
    integrableOn_tsupport_invPow_mul hint (fun x ↦ L x ^ 2)
      ((continuous_inner_sub_const v (invPowCenter d m ρ)).pow 2)
  let f₁ : UnitSphere d → ℝ := fun x ↦ ρ x ^ (m - 2) * ψ x ^ 2
  let f₂ : UnitSphere d → ℝ := fun x ↦ 2 * (ψ x * L x)
  let f₃ : UnitSphere d → ℝ := fun x ↦ ρ x ^ (2 - m) * L x ^ 2
  have hae_exp : (fun x ↦ ρ x ^ (m - 2) * (ψ x - z x) ^ 2) =ᵐ[(sphereMeasure d).restrict
      (tsupport ρ)] fun x ↦ (f₁ x - f₂ x) + f₃ x := by
    filter_upwards [ae_pos_on_tsupport_of_canonicalEquilibrium hd hm hκ hρ hcm] with x hx
    rw [hz_eq x hx]; dsimp only [f₁, f₂, f₃]
    calc ρ x ^ (m - 2) * (ψ x - ρ x ^ (2 - m) * L x) ^ 2
        = ρ x ^ (m - 2) * ψ x ^ 2 - 2 * ((ρ x ^ (m - 2) * ρ x ^ (2 - m)) * (ψ x * L x)) +
            (ρ x ^ (m - 2) * ρ x ^ (2 - m)) * (ρ x ^ (2 - m) * L x ^ 2) := by ring
      _ = (ρ x ^ (m - 2) * ψ x ^ 2 - 2 * (ψ x * L x)) + ρ x ^ (2 - m) * L x ^ 2 := by
          rw [rpow_sub_two_mul_two_sub hx m, one_mul, one_mul]
  have h12 : IntegrableOn (fun x ↦ f₁ x - f₂ x) (tsupport ρ) (sphereMeasure d) :=
    hψ_quad.sub (hint_cross.integrableOn.const_mul 2)
  have hmean_univ : ∫ x, ψ x ∂sphereMeasure d = 0 := by
    rwa [← setIntegral_eq_integral_of_forall_compl_eq_zero hψ_compl]
  have hval_cross : ∫ x in tsupport ρ, ψ x * L x ∂sphereMeasure d =
      F₀ * μ₀ ^ 2 + F₁ * ‖μ_perp‖ ^ 2 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by rw [hψ_compl x hx, zero_mul]]
    have hint_v := integrable_mul_inner hψ_int v
    have hpt : (fun x : UnitSphere d ↦ ψ x * L x) =
        fun x ↦ ψ x * ⟪v, (x : AmbientSpace d)⟫ - ⟪v, invPowCenter d m ρ⟫ * ψ x := by
      ext x; dsimp only [L]; rw [inner_sub_right]; ring
    rw [hpt, integral_sub hint_v (hψ_int.const_mul _), integral_const_mul, hmean_univ, mul_zero,
      sub_zero, ← inner_firstMoment_left v hψ_int]
    change ⟪a • (x₀ : AmbientSpace d) + w_perp, μ⟫ = _
    conv_lhs => rw [show μ = μ₀ • (x₀ : AmbientSpace d) + μ_perp by simp [μ_perp]]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, inner_self_unitSphere,
      horth_μ, real_inner_comm (x₀ : AmbientSpace d) w_perp, horth_w]
    dsimp only [a, w_perp]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  have hval_L2 : ∫ x in tsupport ρ, f₃ x ∂sphereMeasure d = F₀ * μ₀ ^ 2 + F₁ * ‖μ_perp‖ ^ 2 := by
    dsimp only [f₃, L]
    rw [← psiDirDenom_def, psiDirDenom_vec hd hm hκ hρ hcm v,
      ← calF_inv_psiDir_axis hd hm hκ hρ hcm, ← calF_inv_psiDir_ortho hd hm hκ hρ hcm horth]
    have hv₀ : ⟪(x₀ : AmbientSpace d), v⟫ = a := by
      simp [v, inner_add_right, real_inner_smul_right, horth_w]
    rw [hv₀, show v - a • (x₀ : AmbientSpace d) = w_perp from add_sub_cancel_left _ _]
    change F₀⁻¹ * a ^ 2 + F₁⁻¹ * ‖w_perp‖ ^ 2 = F₀ * μ₀ ^ 2 + F₁ * ‖μ_perp‖ ^ 2
    dsimp only [a, w_perp, F₀, F₁]
    rw [norm_smul, Real.norm_of_nonneg hF₁_pos.le, mul_pow]
    field_simp [hF₀_pos.ne', hF₁_pos.ne']
  refine ⟨(h12.add hint_L2).congr hae_exp.symm, ?_⟩
  rw [integral_congr_ae hae_exp, integral_add h12 hint_L2,
    integral_sub hψ_quad (hint_cross.integrableOn.const_mul 2), hval_L2,
    integral_const_mul, hval_cross]
  ring

/-- Every perturbation `ψ ∈ tildeAdmissibleSet d m ρ` satisfies the lower bound
`min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁)) ≤ calF d m ρ ψ`. -/
theorem min_calF_psiDir_le_calF_of_mem_tildeAdmissibleSet {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ}
    (hm : 1 < m) (hκ : 0 < κ) {ρ ψ : UnitSphere d → ℝ} {x₀ x₁ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d))
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0)
    (hψ : ψ ∈ tildeAdmissibleSet d m ρ) :
    min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁)) ≤ calF d m ρ ψ := by
  obtain ⟨_, hproj⟩ := integral_tsupport_rpow_sub_weightedProj_sq hd hm hκ hρ hcm horth hψ
  let μ := firstMoment d ψ
  let μ₀ := ⟪(x₀ : AmbientSpace d), μ⟫
  let μ_perp := μ - μ₀ • (x₀ : AmbientSpace d)
  have hμ_sq : ‖μ‖ ^ 2 = μ₀ ^ 2 + ‖μ_perp‖ ^ 2 := norm_sq_eq_inner_sq_add_perp_sq x₀ μ
  have hμ_pos : 0 < ‖μ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ.2.2.2.2)
  have hres_nn : 0 ≤ ∫ x in tsupport ρ, (ρ x ^ (m - 2) *
      (ψ x - if 0 < ρ x then ρ x ^ (2 - m) * (calF d m ρ (psiDir d m ρ x₀) * μ₀ *
          ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d) - invPowCenter d m ρ⟫ +
        calF d m ρ (psiDir d m ρ x₁) * ⟪μ_perp, (x : AmbientSpace d)⟫) else 0) ^ 2)
      ∂sphereMeasure d :=
    integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (hρ.isProbDensity.nonneg x) _)
      (sq_nonneg _)
  let M := min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁))
  rw [calF_def d m ρ ψ, le_div_iff₀ hμ_pos]
  have hge : M * ‖μ‖ ^ 2 ≤
      calF d m ρ (psiDir d m ρ x₀) * μ₀ ^ 2 + calF d m ρ (psiDir d m ρ x₁) * ‖μ_perp‖ ^ 2 := by
    rw [hμ_sq]
    nlinarith [sq_nonneg μ₀, sq_nonneg ‖μ_perp‖,
      min_le_left (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁)),
      min_le_right (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁))]
  linarith [hproj, hres_nn]

/-- Exact minimum of `calF d m ρ` over `tildeAdmissibleSet d m ρ` equals
`min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁))` for any `x₁ ⊥ x₀`. -/
theorem prop_min_calF_tildeAdmissibleSet {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ x₁ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d))
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0) :
    IsLeast (calF d m ρ '' tildeAdmissibleSet d m ρ)
      (min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁))) := by
  refine ⟨?_, fun _ ⟨_, hψ, h⟩ ↦ h ▸
    min_calF_psiDir_le_calF_of_mem_tildeAdmissibleSet hd hm hκ hρ hcm horth hψ⟩
  rcases le_total (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁)) with hle | hle
  · exact ⟨psiDir d m ρ x₀, psiDir_mem_tildeAdmissibleSet hd hm hκ hρ hcm x₀,
      (min_eq_left hle).symm⟩
  · exact ⟨psiDir d m ρ x₁, psiDir_mem_tildeAdmissibleSet hd hm hκ hρ hcm x₁,
      (min_eq_right hle).symm⟩

private theorem exists_unitSphere_ortho {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d) :
    ∃ x₁ : UnitSphere d, ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0 := by
  have hdim : 0 < Module.finrank ℝ (ℝ ∙ (x₀ : AmbientSpace d))ᗮ := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (x₀ : AmbientSpace d))
    have hx0 : (x₀ : AmbientSpace d) ≠ 0 := fun h0 ↦ by simpa [h0] using norm_coe_unitSphere x₀
    rw [finrank_span_singleton hx0, finrank_ambientSpace] at hadd; omega
  have : Nontrivial (ℝ ∙ (x₀ : AmbientSpace d))ᗮ := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨e₀, he₀⟩ := exists_norm_eq (ℝ ∙ (x₀ : AmbientSpace d))ᗮ zero_le_one
  exact ⟨⟨(e₀ : AmbientSpace d), by rw [mem_sphere_zero_iff_norm]; simpa using he₀⟩,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp e₀.2⟩

/-- Equality of infima of `calF` over `tildeAdmissibleSet`, `criticalPointSet`, and
`unitMomentCriticalSet` at any canonical equilibrium (`2 ≤ d`, `1 < m`, `0 < κ`). -/
theorem inf_calF_tildeAdmissibleSet_eq_critical {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d)) :
    sInf (calF d m ρ '' tildeAdmissibleSet d m ρ) =
        sInf (calF d m ρ '' criticalPointSet d m ρ) ∧
      sInf (calF d m ρ '' criticalPointSet d m ρ) =
        sInf (calF d m ρ '' unitMomentCriticalSet d m ρ) := by
  obtain ⟨x₁, horth⟩ := exists_unitSphere_ortho (by omega) x₀
  let M := min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁))
  have hM_mem_unit : M ∈ calF d m ρ '' unitMomentCriticalSet d m ρ := by
    rcases le_total (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁)) with hle | hle
    · exact ⟨psiDir d m ρ x₀, psiDir_axis_mem_unitMomentCriticalSet hd hm hκ hρ hcm,
        (min_eq_left hle).symm⟩
    · exact ⟨psiDir d m ρ x₁, psiDir_ortho_mem_unitMomentCriticalSet hd hm hκ hρ hcm horth,
        (min_eq_right hle).symm⟩
  have hleast_tilde := prop_min_calF_tildeAdmissibleSet hd hm hκ hρ hcm horth
  have hleast_crit : IsLeast (calF d m ρ '' criticalPointSet d m ρ) M :=
    ⟨image_mono (unitMomentCriticalSet_subset_criticalPointSet d m ρ) hM_mem_unit,
      fun _ hy ↦ hleast_tilde.2 (image_mono (criticalPointSet_subset_tildeAdmissibleSet d m ρ) hy)⟩
  have hleast_unit : IsLeast (calF d m ρ '' unitMomentCriticalSet d m ρ) M :=
    ⟨hM_mem_unit, fun _ hy ↦
      hleast_crit.2 (image_mono (unitMomentCriticalSet_subset_criticalPointSet d m ρ) hy)⟩
  rw [hleast_tilde.csInf_eq, hleast_crit.csInf_eq, hleast_unit.csInf_eq]; exact ⟨rfl, rfl⟩

/-- Complete characterization of minimizers `ψ ∈ tildeAdmissibleSet d m ρ` achieving
`calF d m ρ ψ = min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁))`. -/
theorem eq_of_calF_eq_min {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    {ρ ψ : UnitSphere d → ℝ} {x₀ x₁ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d))
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0)
    (hψ : ψ ∈ tildeAdmissibleSet d m ρ)
    (hmin : calF d m ρ ψ = min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁))) :
    let a := calF d m ρ (psiDir d m ρ x₀) * ⟪(x₀ : AmbientSpace d), firstMoment d ψ⟫
    let w_perp := calF d m ρ (psiDir d m ρ x₁) •
      (firstMoment d ψ - ⟪(x₀ : AmbientSpace d), firstMoment d ψ⟫ • (x₀ : AmbientSpace d))
    (∀ᵐ x ∂(sphereMeasure d).restrict (tsupport ρ),
      ψ x = ρ x ^ (2 - m) *
        (a * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d) - invPowCenter d m ρ⟫ +
          ⟪w_perp, (x : AmbientSpace d)⟫)) ∧
      ⟪(x₀ : AmbientSpace d), w_perp⟫ = 0 ∧
      (a, w_perp) ≠ (0, 0) ∧
      (calF d m ρ (psiDir d m ρ x₁) < calF d m ρ (psiDir d m ρ x₀) → a = 0 ∧ w_perp ≠ 0) ∧
      (calF d m ρ (psiDir d m ρ x₀) < calF d m ρ (psiDir d m ρ x₁) → a ≠ 0 ∧ w_perp = 0) := by
  intro a w_perp
  obtain ⟨hint_res, hproj⟩ := integral_tsupport_rpow_sub_weightedProj_sq hd hm hκ hρ hcm horth hψ
  let μ := firstMoment d ψ; let μ₀ := ⟪(x₀ : AmbientSpace d), μ⟫
  let μ_perp := μ - μ₀ • (x₀ : AmbientSpace d)
  let F₀ := calF d m ρ (psiDir d m ρ x₀); let F₁ := calF d m ρ (psiDir d m ρ x₁)
  let M := min F₀ F₁
  have hF₀ := calF_psiDir_pos hd hm hκ hρ hcm x₀
  have hF₁ := calF_psiDir_pos hd hm hκ hρ hcm x₁
  have horth_w : ⟪(x₀ : AmbientSpace d), w_perp⟫ = 0 := by
    change ⟪(x₀ : AmbientSpace d), F₁ • μ_perp⟫ = 0
    simp [μ_perp, μ₀, inner_sub_right, real_inner_smul_right]
  have hμ_sq : ‖μ‖ ^ 2 = μ₀ ^ 2 + ‖μ_perp‖ ^ 2 := norm_sq_eq_inner_sq_add_perp_sq x₀ μ
  have hμ_pos : 0 < ‖μ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ.2.2.2.2)
  have hnum_eq : ∫ x in tsupport ρ, ρ x ^ (m - 2) * ψ x ^ 2 ∂sphereMeasure d = M * ‖μ‖ ^ 2 := by
    have h := hmin; rwa [calF_def d m ρ ψ, div_eq_iff hμ_pos.ne'] at h
  let z : UnitSphere d → ℝ := fun x ↦ if 0 < ρ x then
    ρ x ^ (2 - m) * (F₀ * μ₀ *
        ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d) - invPowCenter d m ρ⟫ +
      F₁ * ⟪μ_perp, (x : AmbientSpace d)⟫)
    else 0
  have hres_nn : 0 ≤ ∫ x in tsupport ρ, ρ x ^ (m - 2) * (ψ x - z x) ^ 2 ∂sphereMeasure d :=
    integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (hρ.isProbDensity.nonneg x) _)
      (sq_nonneg _)
  have hF₀M : 0 ≤ (F₀ - M) * μ₀ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (min_le_left F₀ F₁)) (sq_nonneg _)
  have hF₁M : 0 ≤ (F₁ - M) * ‖μ_perp‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (min_le_right F₀ F₁)) (sq_nonneg _)
  have hsum_zero : (∫ x in tsupport ρ, ρ x ^ (m - 2) * (ψ x - z x) ^ 2 ∂sphereMeasure d) +
      (F₀ - M) * μ₀ ^ 2 + (F₁ - M) * ‖μ_perp‖ ^ 2 = 0 := by
    change (∫ x in tsupport ρ, ρ x ^ (m - 2) * (ψ x - z x) ^ 2 ∂sphereMeasure d) = _ at hproj
    rw [hproj, hnum_eq, hμ_sq]; ring
  have hae_zero := (integral_eq_zero_iff_of_nonneg
    (fun x ↦ mul_nonneg (Real.rpow_nonneg (hρ.isProbDensity.nonneg x) _) (sq_nonneg _))
    hint_res).mp (by linarith : ∫ x in tsupport ρ, ρ x ^ (m - 2) * (ψ x - z x) ^ 2
      ∂sphereMeasure d = 0)
  have hae_eq : ∀ᵐ x ∂(sphereMeasure d).restrict (tsupport ρ), ψ x = ρ x ^ (2 - m) *
      (a * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d) - invPowCenter d m ρ⟫ +
        ⟪w_perp, (x : AmbientSpace d)⟫) := by
    filter_upwards [hae_zero, ae_pos_on_tsupport_of_canonicalEquilibrium hd hm hκ hρ hcm]
      with x hx0 hx_pos
    change ρ x ^ (m - 2) * (ψ x - z x) ^ 2 = 0 at hx0
    have hψz : ψ x = z x := sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hx0).resolve_left (Real.rpow_pos_of_pos hx_pos _).ne'))
    rw [hψz]; dsimp only [z, a, w_perp, F₀, F₁, μ₀, μ_perp, μ]
    simp only [hx_pos, ↓reduceIte, real_inner_smul_left]
  have hne_pair : (a, w_perp) ≠ (0, 0) := fun hp ↦ by
    obtain ⟨ha0, hw0⟩ := Prod.mk.inj hp
    have hμ₀_0 : μ₀ = 0 := (mul_eq_zero.mp ha0).resolve_left hF₀.ne'
    have hμp_0 : μ_perp = 0 := (smul_eq_zero.mp hw0).resolve_left hF₁.ne'
    rw [hμ_sq, hμ₀_0, hμp_0, norm_zero, zero_pow two_ne_zero, add_zero] at hμ_pos
    exact lt_irrefl 0 hμ_pos
  refine ⟨hae_eq, horth_w, hne_pair, fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · have hsub_pos : 0 < F₀ - M := by
      rw [show M = F₁ from min_eq_right hlt.le]; exact sub_pos.mpr hlt
    have hμ₀_0 : μ₀ = 0 := sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (by linarith : (F₀ - M) * μ₀ ^ 2 = 0)).resolve_left hsub_pos.ne')
    have ha0 : a = 0 := by change F₀ * μ₀ = 0; rw [hμ₀_0, mul_zero]
    exact ⟨ha0, fun hw0 ↦ hne_pair (Prod.ext ha0 hw0)⟩
  · have hsub_pos : 0 < F₁ - M := by
      rw [show M = F₀ from min_eq_left hlt.le]; exact sub_pos.mpr hlt
    have hμp_0 : μ_perp = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (by linarith : (F₁ - M) * ‖μ_perp‖ ^ 2 = 0)).resolve_left hsub_pos.ne'))
    have hw0 : w_perp = 0 := by change F₁ • μ_perp = 0; rw [hμp_0, smul_zero]
    exact ⟨fun ha0 ↦ hne_pair (Prod.ext ha0 hw0), hw0⟩

end Papers.arxiv_2608_26415
