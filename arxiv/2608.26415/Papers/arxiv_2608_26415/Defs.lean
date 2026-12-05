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

public import Papers.arxiv_2608_26415.SphereMeasure

/-!
# Aggregation-Diffusion Energy on the Unit Sphere: Moments, Equilibria, and Stability

Probability densities, spherical moments, centre of mass, aggregation-diffusion free energy,
first variation, uniform and canonical connected-support equilibria, and directional stability
definitions on `S^d ⊆ ℝ^(d + 1)`, formalized in Lean under standard Lean axioms.

## Main declarations

* **Densities, moments, and energy**: `IsProbDensity`, `IsFiniteEnergyDensity`, `firstMoment`,
  `integrable_smul_coe_iff`, `inner_firstMoment_left`, `norm_firstMoment_le`,
  `firstMoment_comp_sphereEquiv`, `firstMoment_zonal_eq_inner_smul`, `firstMoment_zonal`,
  `centerOfMass`, `norm_centerOfMass_le_one`, `norm_centerOfMass_lt_one`,
  `centerOfMass_comp_sphereEquiv`, `generalCenterOfMass`, `generalCenterOfMass_eq_centerOfMass`,
  `norm_generalCenterOfMass_le_one`, `energy`, `integrable_interaction_prod`,
  `energy_eq_iterated_integral`, `energy_eq_entropy_sub_centerOfMass_sq`, `energy_comp_sphereEquiv`.
* **First variation and equilibria**: `firstVarExpr`, `uniformDensity`, `lambdaUni`, `kappa1`,
  `isProbDensity_uniformDensity`, `isFiniteEnergyDensity_uniformDensity`,
  `centerOfMass_uniformDensity`, `tsupport_uniformDensity`, `firstVarExpr_uniformDensity`,
  `IsCanonicalEquilibrium`, `isCanonicalEquilibrium_uniformDensity`,
  `IsCanonicalEquilibrium.isFiniteEnergyDensity`.
* **Perturbations and stability**: `IsAdmissiblePerturbation`, `IsFiniteEnergyPerturbation`,
  `IsStable`, `IsStrictlyStable`, `IsUnstable`, `not_isStable_and_isUnstable`,
  `isUnstable_of_exists_energy_lt`, `IsGlobalEnergyMinimizer`, `IsGlobalEnergyMinimizer.isStable`.

## Source correspondence

* `main.tex`, Sections 1–2 and 4–5:
  - Free energy: `energy`,
    `energy_eq_iterated_integral`, `energy_eq_entropy_sub_centerOfMass_sq`,
    `energy_comp_sphereEquiv`.
  - Centre of mass: `firstMoment`, `centerOfMass`,
    `norm_centerOfMass_lt_one`, `generalCenterOfMass`, `norm_generalCenterOfMass_le_one`.
  - First variation and equilibria: `firstVarExpr`,
    `uniformDensity`, `lambdaUni`, `kappa1`, `IsCanonicalEquilibrium`.
  - Perturbations and stability: `IsAdmissiblePerturbation`, `IsFiniteEnergyPerturbation`,
    `IsStable`, `IsStrictlyStable`, `IsUnstable`, `IsGlobalEnergyMinimizer`.

## Formalization Notes

None in the definitions and foundational identities formalized in this module.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2608_26415

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### 1. Probability Densities, Moments, and Aggregation-Diffusion Energy -/

/-- Probability density on `UnitSphere d` with respect to `sphereMeasure d`. -/
def IsProbDensity (d : ℕ) (ρ : UnitSphere d → ℝ) : Prop :=
  Integrable ρ (sphereMeasure d) ∧ (∀ x, 0 ≤ ρ x) ∧ ∫ x, ρ x ∂sphereMeasure d = 1
theorem isProbDensity_def (d : ℕ) (ρ : UnitSphere d → ℝ) :
    IsProbDensity d ρ =
      (Integrable ρ (sphereMeasure d) ∧ (∀ x, 0 ≤ ρ x) ∧ ∫ x, ρ x ∂sphereMeasure d = 1) := (rfl)
@[simp, grind =] theorem isProbDensity_iff {d : ℕ} {ρ : UnitSphere d → ℝ} :
    IsProbDensity d ρ ↔
      Integrable ρ (sphereMeasure d) ∧ (∀ x, 0 ≤ ρ x) ∧ ∫ x, ρ x ∂sphereMeasure d = 1 := Iff.rfl
theorem IsProbDensity.integrable {d : ℕ} {ρ : UnitSphere d → ℝ} (h : IsProbDensity d ρ) :
    Integrable ρ (sphereMeasure d) := h.1
theorem IsProbDensity.nonneg {d : ℕ} {ρ : UnitSphere d → ℝ} (h : IsProbDensity d ρ)
    (x : UnitSphere d) : 0 ≤ ρ x := h.2.1 x
theorem IsProbDensity.integral_eq_one {d : ℕ} {ρ : UnitSphere d → ℝ} (h : IsProbDensity d ρ) :
    ∫ x, ρ x ∂sphereMeasure d = 1 := h.2.2

/-- Continuous nonnegative functions on `UnitSphere d` of integral `1` satisfy `IsProbDensity`. -/
theorem isProbDensity_of_continuous {d : ℕ} {ρ : UnitSphere d → ℝ} (hcont : Continuous ρ)
    (hnn : ∀ x, 0 ≤ ρ x) (hint : ∫ x, ρ x ∂sphereMeasure d = 1) : IsProbDensity d ρ :=
  ⟨hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), hnn, hint⟩

/-- Probability density on `UnitSphere d` with finite `m`-th power entropy integral. -/
def IsFiniteEnergyDensity (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) : Prop :=
  IsProbDensity d ρ ∧ Integrable (fun x ↦ ρ x ^ m) (sphereMeasure d)
theorem isFiniteEnergyDensity_def (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) :
    IsFiniteEnergyDensity d m ρ =
      (IsProbDensity d ρ ∧ Integrable (fun x ↦ ρ x ^ m) (sphereMeasure d)) := (rfl)
@[simp, grind =] theorem isFiniteEnergyDensity_iff {d : ℕ} {m : ℝ} {ρ : UnitSphere d → ℝ} :
    IsFiniteEnergyDensity d m ρ ↔
      IsProbDensity d ρ ∧ Integrable (fun x ↦ ρ x ^ m) (sphereMeasure d) := Iff.rfl
theorem IsFiniteEnergyDensity.isProbDensity {d : ℕ} {m : ℝ} {ρ : UnitSphere d → ℝ}
    (h : IsFiniteEnergyDensity d m ρ) : IsProbDensity d ρ := h.1
theorem IsFiniteEnergyDensity.integrable_rpow {d : ℕ} {m : ℝ} {ρ : UnitSphere d → ℝ}
    (h : IsFiniteEnergyDensity d m ρ) : Integrable (fun x ↦ ρ x ^ m) (sphereMeasure d) := h.2

/-- For `0 ≤ m`, continuous probability densities on `UnitSphere d` have finite `m`-energy. -/
theorem isFiniteEnergyDensity_of_continuous {d : ℕ} {m : ℝ} {ρ : UnitSphere d → ℝ} (hm : 0 ≤ m)
    (hcont : Continuous ρ) (hnn : ∀ x, 0 ≤ ρ x) (hint : ∫ x, ρ x ∂sphereMeasure d = 1) :
    IsFiniteEnergyDensity d m ρ :=
  ⟨isProbDensity_of_continuous hcont hnn hint,
    (hcont.rpow_const fun _ ↦ Or.inr hm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)⟩

/-- First ambient moment `∫ f(x) x dS(x) ∈ ℝ^(d + 1)` of a scalar function `f` on `UnitSphere d`. -/
def firstMoment (d : ℕ) (f : UnitSphere d → ℝ) : AmbientSpace d :=
  ∫ x : UnitSphere d, f x • (x : AmbientSpace d) ∂sphereMeasure d
theorem firstMoment_def (d : ℕ) (f : UnitSphere d → ℝ) :
    firstMoment d f = ∫ x : UnitSphere d, f x • (x : AmbientSpace d) ∂sphereMeasure d := (rfl)

/-- `x ↦ f x • (x : AmbientSpace d)` is integrable on `sphereMeasure d` iff `f` is integrable. -/
theorem integrable_smul_coe_iff {d : ℕ} {f : UnitSphere d → ℝ} :
    Integrable (fun x : UnitSphere d ↦ f x • (x : AmbientSpace d)) (sphereMeasure d) ↔
      Integrable f (sphereMeasure d) := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · have hmeas : AEStronglyMeasurable
        (fun x : UnitSphere d ↦ ⟪(x : AmbientSpace d), f x • (x : AmbientSpace d)⟫)
        (sphereMeasure d) :=
      (continuous_subtype_val.aestronglyMeasurable (μ := sphereMeasure d)).inner
        hf.aestronglyMeasurable
    have heq : (fun x : UnitSphere d ↦ ⟪(x : AmbientSpace d), f x • (x : AmbientSpace d)⟫) = f := by
      ext x; rw [real_inner_smul_right, inner_self_unitSphere, mul_one]
    refine hf.norm.mono' (heq ▸ hmeas) (ae_of_all _ fun x ↦ ?_)
    simp only [norm_smul, norm_coe_unitSphere, mul_one, le_rfl]
  · refine hf.norm.mono' (hf.aestronglyMeasurable.smul
        (continuous_subtype_val.aestronglyMeasurable (μ := sphereMeasure d)))
      (ae_of_all _ fun x ↦ ?_)
    simp only [norm_smul, norm_coe_unitSphere, mul_one, le_rfl]

@[simp, grind =] theorem firstMoment_zero (d : ℕ) : firstMoment d 0 = 0 := by simp [firstMoment_def]
/-- Scalar-multiplication linearity of `firstMoment`. -/
theorem firstMoment_smul (d : ℕ) (c : ℝ) (f : UnitSphere d → ℝ) :
    firstMoment d (fun x ↦ c * f x) = c • firstMoment d f := by
  simp_rw [firstMoment_def, mul_smul]; exact integral_smul c _
/-- Negation linearity of `firstMoment`. -/
theorem firstMoment_neg (d : ℕ) (f : UnitSphere d → ℝ) :
    firstMoment d (fun x ↦ -f x) = -firstMoment d f := by
  simp_rw [firstMoment_def, neg_smul]; exact integral_neg _
/-- Additivity of `firstMoment` on integrable scalar functions. -/
theorem firstMoment_add {d : ℕ} {f g : UnitSphere d → ℝ}
    (hf : Integrable f (sphereMeasure d)) (hg : Integrable g (sphereMeasure d)) :
    firstMoment d (fun x ↦ f x + g x) = firstMoment d f + firstMoment d g := by
  simp_rw [firstMoment_def, add_smul]
  exact integral_add (integrable_smul_coe_iff.mpr hf) (integrable_smul_coe_iff.mpr hg)
/-- Subtraction linearity of `firstMoment` on integrable scalar functions. -/
theorem firstMoment_sub {d : ℕ} {f g : UnitSphere d → ℝ}
    (hf : Integrable f (sphereMeasure d)) (hg : Integrable g (sphereMeasure d)) :
    firstMoment d (fun x ↦ f x - g x) = firstMoment d f - firstMoment d g := by
  simp_rw [firstMoment_def, sub_smul]
  exact integral_sub (integrable_smul_coe_iff.mpr hf) (integrable_smul_coe_iff.mpr hg)

/-- Inner product with `firstMoment d f` commutes with integration when `f` is integrable. -/
theorem inner_firstMoment_left {d : ℕ} (v : AmbientSpace d) {f : UnitSphere d → ℝ}
    (hf : Integrable f (sphereMeasure d)) :
    ⟪v, firstMoment d f⟫ =
      ∫ x : UnitSphere d, f x * ⟪v, (x : AmbientSpace d)⟫ ∂sphereMeasure d := by
  rw [← innerSL_apply_apply ℝ v, firstMoment_def,
    ← (innerSL ℝ v).integral_comp_comm (integrable_smul_coe_iff.mpr hf)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change (innerSL ℝ v) (f x • (x : AmbientSpace d)) = f x * ⟪v, (x : AmbientSpace d)⟫
  rw [innerSL_apply_apply, real_inner_smul_right]

/-- Triangle inequality bound `‖firstMoment d f‖ ≤ ∫ |f(x)| dS(x)`. -/
theorem norm_firstMoment_le (d : ℕ) (f : UnitSphere d → ℝ) :
    ‖firstMoment d f‖ ≤ ∫ x : UnitSphere d, |f x| ∂sphereMeasure d := by
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  simp only [norm_smul, Real.norm_eq_abs, norm_coe_unitSphere, mul_one]

/-- Equivariance of `firstMoment` under ambient linear isometry equivalences. -/
theorem firstMoment_comp_sphereEquiv {d : ℕ} (R : AmbientSpace d ≃ₗᵢ[ℝ] AmbientSpace d)
    (f : UnitSphere d → ℝ) :
    firstMoment d (fun x ↦ f (R.sphereEquiv 1 x)) = R.symm (firstMoment d f) := by
  rw [firstMoment_def, ← (measurePreserving_sphereEquiv R.symm).integral_comp
    (measurableEmbedding_sphereEquiv R.symm)
    (fun y : UnitSphere d ↦ f (R.sphereEquiv 1 y) • (y : AmbientSpace d))]
  have hfun : (fun x : UnitSphere d ↦ f (R.sphereEquiv 1 (R.symm.sphereEquiv 1 x)) •
        (R.symm.sphereEquiv 1 x : AmbientSpace d)) =
      fun x : UnitSphere d ↦ (R.symm.toLinearIsometry.toContinuousLinearMap)
        (f x • (x : AmbientSpace d)) := by
    funext x
    have hRx : R.sphereEquiv 1 (R.symm.sphereEquiv 1 x) = x := Subtype.ext (by simp)
    rw [hRx, LinearIsometryEquiv.coe_sphereEquiv_apply, map_smul]; rfl
  rw [hfun]
  by_cases hf : Integrable (fun x : UnitSphere d ↦ f x • (x : AmbientSpace d)) (sphereMeasure d)
  · exact (R.symm.toLinearIsometry.toContinuousLinearMap).integral_comp_comm hf
  · have hf' : ¬ Integrable (fun x : UnitSphere d ↦
        (R.symm.toLinearIsometry.toContinuousLinearMap) (f x • (x : AmbientSpace d)))
        (sphereMeasure d) := fun hint ↦
      hf (((R.toLinearIsometry.toContinuousLinearMap).integrable_comp hint).congr
        (ae_of_all _ fun x ↦ by simp))
    rw [integral_undef hf', firstMoment_def, integral_undef hf, map_zero]

/-- Axial symmetry: for any zonal function `x ↦ g ⟪x₀, x⟫`, `firstMoment` is parallel to `x₀`. -/
theorem firstMoment_zonal_eq_inner_smul {d : ℕ} (x₀ : UnitSphere d) (g : ℝ → ℝ) :
    firstMoment d (fun x ↦ g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) =
      ⟪(x₀ : AmbientSpace d),
        firstMoment d (fun x ↦ g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫)⟫ •
        (x₀ : AmbientSpace d) := by
  set m₁ := firstMoment d (fun x ↦ g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫)
  have horth : ∀ v : AmbientSpace d, ⟪(x₀ : AmbientSpace d), v⟫ = 0 → ⟪v, m₁⟫ = 0 := by
    intro v hv
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let u : UnitSphere d := ⟨‖v‖⁻¹ • v, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hn.le,
          inv_mul_cancel₀ hn.ne']⟩
      have hu_orth : ⟪(u : AmbientSpace d), (x₀ : AmbientSpace d)⟫ = 0 := by
        change ⟪‖v‖⁻¹ • v, (x₀ : AmbientSpace d)⟫ = 0
        rw [real_inner_smul_left, real_inner_comm, hv, mul_zero]
      have hinv : (fun x : UnitSphere d ↦
            g ⟪(x₀ : AmbientSpace d), ((reflectOrthogonal u).sphereEquiv 1 x : AmbientSpace d)⟫) =
          fun x : UnitSphere d ↦ g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ := by
        ext x
        have h1 : ⟪(x₀ : AmbientSpace d), reflectOrthogonal u (x : AmbientSpace d)⟫ =
            ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ := by
          calc ⟪(x₀ : AmbientSpace d), reflectOrthogonal u (x : AmbientSpace d)⟫
              = ⟪reflectOrthogonal u (x₀ : AmbientSpace d),
                  reflectOrthogonal u (reflectOrthogonal u (x : AmbientSpace d))⟫ :=
                ((reflectOrthogonal u).inner_map_map _ _).symm
            _ = ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ := by
                rw [reflectOrthogonal_apply_of_ortho u hu_orth,
                  reflectOrthogonal_apply_reflectOrthogonal]
        congr 1; rw [LinearIsometryEquiv.coe_sphereEquiv_apply, h1]
      have hRm : reflectOrthogonal u m₁ = m₁ := by
        have h := firstMoment_comp_sphereEquiv (reflectOrthogonal u)
          (fun x ↦ g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫)
        rw [hinv, reflectOrthogonal_symm] at h; exact h.symm
      have hum : ⟪(u : AmbientSpace d), m₁⟫ = 0 := by
        have h1 : ⟪(u : AmbientSpace d), reflectOrthogonal u m₁⟫ = -⟪(u : AmbientSpace d), m₁⟫ := by
          rw [reflectOrthogonal_apply, inner_sub_right, real_inner_smul_right,
            inner_self_unitSphere, mul_one]; ring
        rw [hRm] at h1; linarith
      have hv_eq : v = ‖v‖ • (u : AmbientSpace d) := by simp [u, smul_inv_smul₀ hn.ne']
      rw [hv_eq, real_inner_smul_left, hum, mul_zero]
  refine ext_inner_left ℝ fun w ↦ ?_
  have hw : ⟪(x₀ : AmbientSpace d),
      w - ⟪(x₀ : AmbientSpace d), w⟫ • (x₀ : AmbientSpace d)⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, inner_self_unitSphere, mul_one, sub_self]
  have hw0 := horth _ hw
  rw [inner_sub_left, real_inner_smul_left, sub_eq_zero] at hw0
  rw [real_inner_smul_right, hw0, real_inner_comm (x₀ : AmbientSpace d) w]; ring

/-- Axial first-moment formula for an integrable zonal function `x ↦ g ⟪x₀, x⟫`. -/
theorem firstMoment_zonal {d : ℕ} (x₀ : UnitSphere d) {g : ℝ → ℝ}
    (hg : Integrable (fun x : UnitSphere d ↦ g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫)
      (sphereMeasure d)) :
    firstMoment d (fun x ↦ g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) =
      (∫ x : UnitSphere d, g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ *
          ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ∂sphereMeasure d) •
        (x₀ : AmbientSpace d) := by
  rw [firstMoment_zonal_eq_inner_smul, inner_firstMoment_left (x₀ : AmbientSpace d) hg]

/-- Centre of mass `c_ρ = ∫ x ρ(x) dS(x)` of a probability density `ρ` on `UnitSphere d`. -/
def centerOfMass (d : ℕ) (ρ : UnitSphere d → ℝ) : AmbientSpace d := firstMoment d ρ
theorem centerOfMass_def (d : ℕ) (ρ : UnitSphere d → ℝ) : centerOfMass d ρ = firstMoment d ρ := rfl

/-- Every probability density on `UnitSphere d` has centre of mass of norm at most `1`. -/
theorem norm_centerOfMass_le_one {d : ℕ} {ρ : UnitSphere d → ℝ} (hρ : IsProbDensity d ρ) :
    ‖centerOfMass d ρ‖ ≤ 1 := by
  have heq : ∫ x : UnitSphere d, |ρ x| ∂sphereMeasure d = ∫ x, ρ x ∂sphereMeasure d :=
    integral_congr_ae (ae_of_all _ fun x ↦ abs_of_nonneg (hρ.nonneg x))
  exact (norm_firstMoment_le d ρ).trans_eq (heq.trans hρ.integral_eq_one)

/-- For `1 ≤ d`, every probability density on `UnitSphere d` has `‖centerOfMass d ρ‖ < 1`. -/
theorem norm_centerOfMass_lt_one {d : ℕ} (hd : 1 ≤ d) {ρ : UnitSphere d → ℝ}
    (hρ : IsProbDensity d ρ) : ‖centerOfMass d ρ‖ < 1 := by
  refine lt_of_le_of_ne (norm_centerOfMass_le_one hρ) fun hc ↦ ?_
  let x₀ : UnitSphere d := ⟨centerOfMass d ρ, by rw [mem_sphere_zero_iff_norm, hc]⟩
  have hint_in : Integrable
      (fun x : UnitSphere d ↦ ρ x * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫)
      (sphereMeasure d) := by
    refine hρ.integrable.norm.mono' (hρ.integrable.aestronglyMeasurable.mul
        (continuous_const.inner continuous_subtype_val).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    change ‖ρ x * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫‖ ≤ ‖ρ x‖
    rw [norm_mul, Real.norm_eq_abs ⟪_, _⟫]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_inner_unitSphere_le_one x₀ x)
  have hf_nn : 0 ≤ fun x : UnitSphere d ↦
      ρ x - ρ x * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ := fun x ↦ by
    change 0 ≤ ρ x - ρ x * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫
    nlinarith [hρ.nonneg x, (inner_unitSphere_mem_Icc x₀ x).2]
  have hf_zero : ∫ x : UnitSphere d,
      (ρ x - ρ x * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) ∂sphereMeasure d = 0 := by
    rw [integral_sub hρ.integrable hint_in, hρ.integral_eq_one,
      ← inner_firstMoment_left (x₀ : AmbientSpace d) hρ.integrable, ← centerOfMass_def]
    change 1 - ⟪centerOfMass d ρ, centerOfMass d ρ⟫ = 0
    rw [real_inner_self_eq_norm_sq, hc, one_pow, sub_self]
  have hf_ae := (integral_eq_zero_iff_of_nonneg hf_nn (hρ.integrable.sub hint_in)).mp hf_zero
  have hne_one : ∀ᵐ x : UnitSphere d ∂sphereMeasure d,
      ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ≠ 1 := by
    rw [ae_iff]
    exact measure_mono_null (fun _ hx ↦ not_not.mp hx) (sphereMeasure_inner_eq_zero hd x₀ 1)
  have hρ_ae : ρ =ᵐ[sphereMeasure d] 0 := by
    filter_upwards [hf_ae, hne_one] with x hx0 hx1
    change ρ x - ρ x * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ = 0 at hx0
    have hmul : ρ x * (1 - ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (Ne.symm hx1))
  have h10 : (1 : ℝ) = 0 := by
    rw [← hρ.integral_eq_one, integral_congr_ae hρ_ae, Pi.zero_def, integral_zero]
  exact one_ne_zero h10

/-- Equivariance of `centerOfMass` under ambient linear isometry equivalences. -/
theorem centerOfMass_comp_sphereEquiv {d : ℕ} (R : AmbientSpace d ≃ₗᵢ[ℝ] AmbientSpace d)
    (ρ : UnitSphere d → ℝ) :
    centerOfMass d (fun x ↦ ρ (R.sphereEquiv 1 x)) = R.symm (centerOfMass d ρ) :=
  firstMoment_comp_sphereEquiv R ρ

/-- Normalized centre of mass `c_f = (∫ f dS)⁻¹ • ∫ x f(x) dS(x)` of a general density `f`. -/
def generalCenterOfMass (d : ℕ) (f : UnitSphere d → ℝ) : AmbientSpace d :=
  (∫ x, f x ∂sphereMeasure d)⁻¹ • firstMoment d f
theorem generalCenterOfMass_def (d : ℕ) (f : UnitSphere d → ℝ) :
    generalCenterOfMass d f = (∫ x, f x ∂sphereMeasure d)⁻¹ • firstMoment d f := (rfl)

/-- When `∫ f dS = 1`, `generalCenterOfMass` coincides with `centerOfMass`. -/
theorem generalCenterOfMass_eq_centerOfMass {d : ℕ} {f : UnitSphere d → ℝ}
    (hf : ∫ x, f x ∂sphereMeasure d = 1) : generalCenterOfMass d f = centerOfMass d f := by
  rw [generalCenterOfMass_def, hf, inv_one, one_smul, centerOfMass_def]

/-- For a nonnegative function `f` with `0 < ∫ f dS`, `‖generalCenterOfMass d f‖ ≤ 1`. -/
theorem norm_generalCenterOfMass_le_one {d : ℕ} {f : UnitSphere d → ℝ} (hnn : ∀ x, 0 ≤ f x)
    (hpos : 0 < ∫ x, f x ∂sphereMeasure d) : ‖generalCenterOfMass d f‖ ≤ 1 := by
  rw [generalCenterOfMass_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  have heq : ∫ x, |f x| ∂sphereMeasure d = ∫ x, f x ∂sphereMeasure d :=
    integral_congr_ae (ae_of_all _ fun x ↦ abs_of_nonneg (hnn x))
  calc (∫ x, f x ∂sphereMeasure d)⁻¹ * ‖firstMoment d f‖
      ≤ (∫ x, f x ∂sphereMeasure d)⁻¹ * ∫ x, |f x| ∂sphereMeasure d :=
        mul_le_mul_of_nonneg_left (norm_firstMoment_le d f) (inv_nonneg.mpr hpos.le)
    _ = 1 := by rw [heq, inv_mul_cancel₀ hpos.ne']

/-- Aggregation-diffusion free energy functional
`E[ρ] = (1 / (m - 1)) ∫ ρ(x)^m dS(x) + (κ / 4) ∬ ‖x - y‖^2 ρ(x) ρ(y) dS(x) dS(y)`. -/
def energy (d : ℕ) (m κ : ℝ) (ρ : UnitSphere d → ℝ) : ℝ :=
  (1 / (m - 1)) * (∫ x : UnitSphere d, ρ x ^ m ∂sphereMeasure d) +
    (κ / 4) * ∫ p : UnitSphere d × UnitSphere d,
      ‖(p.1 : AmbientSpace d) - (p.2 : AmbientSpace d)‖ ^ 2 * ρ p.1 * ρ p.2
        ∂((sphereMeasure d).prod (sphereMeasure d))
theorem energy_def (d : ℕ) (m κ : ℝ) (ρ : UnitSphere d → ℝ) :
    energy d m κ ρ = (1 / (m - 1)) * (∫ x : UnitSphere d, ρ x ^ m ∂sphereMeasure d) +
      (κ / 4) * ∫ p : UnitSphere d × UnitSphere d,
        ‖(p.1 : AmbientSpace d) - (p.2 : AmbientSpace d)‖ ^ 2 * ρ p.1 * ρ p.2
          ∂((sphereMeasure d).prod (sphereMeasure d)) := (rfl)

/-- Product integrability of the quadratic interaction kernel against `ρ × ρ` for `ρ ∈ L¹(S^d)`. -/
theorem integrable_interaction_prod {d : ℕ} {ρ : UnitSphere d → ℝ}
    (hρ : Integrable ρ (sphereMeasure d)) :
    Integrable (fun p : UnitSphere d × UnitSphere d ↦
      ‖(p.1 : AmbientSpace d) - (p.2 : AmbientSpace d)‖ ^ 2 * ρ p.1 * ρ p.2)
      ((sphereMeasure d).prod (sphereMeasure d)) := by
  have hc : Continuous (fun p : UnitSphere d × UnitSphere d ↦
      ‖(p.1 : AmbientSpace d) - (p.2 : AmbientSpace d)‖ ^ 2) :=
    (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm).pow 2
  refine ((hρ.norm.mul_prod hρ.norm).const_mul 4).mono'
    ((hc.aestronglyMeasurable.mul hρ.aestronglyMeasurable.comp_fst).mul
      hρ.aestronglyMeasurable.comp_snd) (ae_of_all _ fun p ↦ ?_)
  change ‖‖(p.1 : AmbientSpace d) - (p.2 : AmbientSpace d)‖ ^ 2 * ρ p.1 * ρ p.2‖ ≤
    4 * (‖ρ p.1‖ * ‖ρ p.2‖)
  have hdist : ‖(p.1 : AmbientSpace d) - (p.2 : AmbientSpace d)‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [norm_coe_unitSphere, norm_coe_unitSphere]; norm_num)
  have hsq : ‖(p.1 : AmbientSpace d) - (p.2 : AmbientSpace d)‖ ^ 2 ≤ 4 := by
    nlinarith [norm_nonneg ((p.1 : AmbientSpace d) - (p.2 : AmbientSpace d)), hdist]
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_right hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Iterated Fubini integral representation of `energy d m κ ρ` for `ρ ∈ L¹(S^d)`. -/
theorem energy_eq_iterated_integral {d : ℕ} (m κ : ℝ) {ρ : UnitSphere d → ℝ}
    (hρ : Integrable ρ (sphereMeasure d)) :
    energy d m κ ρ = (1 / (m - 1)) * (∫ x : UnitSphere d, ρ x ^ m ∂sphereMeasure d) +
      (κ / 4) * ∫ x : UnitSphere d, ∫ y : UnitSphere d,
        ‖(x : AmbientSpace d) - (y : AmbientSpace d)‖ ^ 2 * ρ x * ρ y
          ∂sphereMeasure d ∂sphereMeasure d := by
  rw [energy_def, integral_prod _ (integrable_interaction_prod hρ)]

/-- Centre-of-mass reformulation of the free energy: for any probability density `ρ`,
`E[ρ] = (1 / (m - 1)) ∫ ρ(x)^m dS(x) - (κ / 2) ‖c_ρ‖^2 + κ / 2`. -/
theorem energy_eq_entropy_sub_centerOfMass_sq {d : ℕ} (m κ : ℝ) {ρ : UnitSphere d → ℝ}
    (hρ : IsProbDensity d ρ) :
    energy d m κ ρ = (1 / (m - 1)) * (∫ x : UnitSphere d, ρ x ^ m ∂sphereMeasure d) -
      (κ / 2) * ‖centerOfMass d ρ‖ ^ 2 + κ / 2 := by
  rw [energy_eq_iterated_integral m κ hρ.integrable]
  have hinner_y : ∀ x : UnitSphere d,
      ∫ y : UnitSphere d,
          ‖(x : AmbientSpace d) - (y : AmbientSpace d)‖ ^ 2 * ρ x * ρ y ∂sphereMeasure d =
        2 * ρ x - 2 * (ρ x * ⟪(x : AmbientSpace d), centerOfMass d ρ⟫) := by
    intro x
    have hfun : (fun y : UnitSphere d ↦
          ‖(x : AmbientSpace d) - (y : AmbientSpace d)‖ ^ 2 * ρ x * ρ y) =
        fun y ↦ (2 * ρ x) * ρ y -
          (2 * ρ x) * (ρ y * ⟪(x : AmbientSpace d), (y : AmbientSpace d)⟫) :=
      funext fun y ↦ by rw [norm_sub_sq_unitSphere]; ring
    have hint2 : Integrable
        (fun y : UnitSphere d ↦ ρ y * ⟪(x : AmbientSpace d), (y : AmbientSpace d)⟫)
        (sphereMeasure d) := by
      refine hρ.integrable.norm.mono' (hρ.integrable.aestronglyMeasurable.mul
          (continuous_const.inner continuous_subtype_val).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ ?_)
      change ‖ρ y * ⟪(x : AmbientSpace d), (y : AmbientSpace d)⟫‖ ≤ ‖ρ y‖
      rw [norm_mul, Real.norm_eq_abs ⟪_, _⟫]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_inner_unitSphere_le_one x y)
    rw [hfun, integral_sub (hρ.integrable.const_mul _) (hint2.const_mul _), integral_const_mul,
      integral_const_mul, hρ.integral_eq_one, mul_one, centerOfMass_def,
      ← inner_firstMoment_left (x : AmbientSpace d) hρ.integrable]; ring
  simp_rw [hinner_y]
  have hint_cm : Integrable
      (fun x : UnitSphere d ↦ ρ x * ⟪(x : AmbientSpace d), centerOfMass d ρ⟫)
      (sphereMeasure d) := by
    refine (hρ.integrable.norm.const_mul ‖centerOfMass d ρ‖).mono'
      (hρ.integrable.aestronglyMeasurable.mul
        (continuous_subtype_val.inner continuous_const).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    change ‖ρ x * ⟪(x : AmbientSpace d), centerOfMass d ρ⟫‖ ≤ ‖centerOfMass d ρ‖ * ‖ρ x‖
    rw [norm_mul, Real.norm_eq_abs ⟪_, _⟫, mul_comm ‖centerOfMass d ρ‖]
    exact mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm _ _).trans_eq (by rw [norm_coe_unitSphere, one_mul])) (norm_nonneg _)
  rw [integral_sub (hρ.integrable.const_mul 2) (hint_cm.const_mul 2), integral_const_mul,
    integral_const_mul, hρ.integral_eq_one, mul_one]
  have hcm_sq : ∫ x : UnitSphere d, ρ x * ⟪(x : AmbientSpace d), centerOfMass d ρ⟫
        ∂sphereMeasure d = ‖centerOfMass d ρ‖ ^ 2 := by
    have hcomm : (fun x : UnitSphere d ↦ ρ x * ⟪(x : AmbientSpace d), centerOfMass d ρ⟫) =
        fun x ↦ ρ x * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫ :=
      funext fun x ↦ by rw [real_inner_comm]
    rw [hcomm, ← inner_firstMoment_left (centerOfMass d ρ) hρ.integrable, ← centerOfMass_def,
      real_inner_self_eq_norm_sq]
  rw [hcm_sq]; ring

/-- Orthogonal invariance of `energy` under `AmbientSpace d ≃ₗᵢ[ℝ] AmbientSpace d`. -/
theorem energy_comp_sphereEquiv {d : ℕ} (m κ : ℝ) (R : AmbientSpace d ≃ₗᵢ[ℝ] AmbientSpace d)
    (ρ : UnitSphere d → ℝ) : energy d m κ (fun x ↦ ρ (R.sphereEquiv 1 x)) = energy d m κ ρ := by
  have hmp := measurePreserving_sphereEquiv R
  have hemb := measurableEmbedding_sphereEquiv R
  rw [energy_def, energy_def]
  congr 2
  · exact hmp.integral_comp hemb (fun x : UnitSphere d ↦ ρ x ^ m)
  · rw [← (hmp.prod hmp).integral_comp (hemb.prodMap hemb)
      (fun p : UnitSphere d × UnitSphere d ↦
        ‖(p.1 : AmbientSpace d) - (p.2 : AmbientSpace d)‖ ^ 2 * ρ p.1 * ρ p.2)]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    have hnorm : ‖(R.sphereEquiv 1 p.1 : AmbientSpace d) -
          (R.sphereEquiv 1 p.2 : AmbientSpace d)‖ =
        ‖(p.1 : AmbientSpace d) - (p.2 : AmbientSpace d)‖ := by
      rw [LinearIsometryEquiv.coe_sphereEquiv_apply, LinearIsometryEquiv.coe_sphereEquiv_apply,
        ← map_sub, R.norm_map]
    change ‖(p.1 : AmbientSpace d) - (p.2 : AmbientSpace d)‖ ^ 2 *
        ρ (R.sphereEquiv 1 p.1) * ρ (R.sphereEquiv 1 p.2) =
      ‖(R.sphereEquiv 1 p.1 : AmbientSpace d) - (R.sphereEquiv 1 p.2 : AmbientSpace d)‖ ^ 2 *
        ρ (R.sphereEquiv 1 p.1) * ρ (R.sphereEquiv 1 p.2)
    rw [hnorm]

/-! ### 2. First Variation, Uniform Equilibrium, and Canonical Equilibria -/

/-- First-variation expression `(m / (m - 1)) ρ(x)^(m - 1) - κ ⟪c_ρ, x⟫`. -/
def firstVarExpr (d : ℕ) (m κ : ℝ) (ρ : UnitSphere d → ℝ) (x : UnitSphere d) : ℝ :=
  (m / (m - 1)) * ρ x ^ (m - 1) - κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫
theorem firstVarExpr_def (d : ℕ) (m κ : ℝ) (ρ : UnitSphere d → ℝ) (x : UnitSphere d) :
    firstVarExpr d m κ ρ x =
      (m / (m - 1)) * ρ x ^ (m - 1) - κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫ := (rfl)

/-- Constant uniform probability density `ρ_uni(x) = 1 / |S^d|` on `UnitSphere d`. -/
def uniformDensity (d : ℕ) (_ : UnitSphere d) : ℝ := 1 / TauCeti.roundSphereVolume d
theorem uniformDensity_def (d : ℕ) :
    uniformDensity d = fun _ : UnitSphere d ↦ 1 / TauCeti.roundSphereVolume d := (rfl)
@[simp, grind =] theorem uniformDensity_apply (d : ℕ) (x : UnitSphere d) :
    uniformDensity d x = 1 / TauCeti.roundSphereVolume d := (rfl)

/-- Euler–Lagrange constant `λ_uni = (m / (m - 1)) / |S^d|^(m - 1)` of the uniform state. -/
def lambdaUni (d : ℕ) (m : ℝ) : ℝ := (m / (m - 1)) / TauCeti.roundSphereVolume d ^ (m - 1)
theorem lambdaUni_def (d : ℕ) (m : ℝ) :
    lambdaUni d m = (m / (m - 1)) / TauCeti.roundSphereVolume d ^ (m - 1) := (rfl)

/-- Critical bifurcation interaction strength `κ₁ = m (d + 1) / |S^d|^(m - 1)`. -/
def kappa1 (d : ℕ) (m : ℝ) : ℝ := m * ((d : ℝ) + 1) / TauCeti.roundSphereVolume d ^ (m - 1)
theorem kappa1_def (d : ℕ) (m : ℝ) :
    kappa1 d m = m * ((d : ℝ) + 1) / TauCeti.roundSphereVolume d ^ (m - 1) := (rfl)

/-- Strict positivity of `uniformDensity d`. -/
theorem uniformDensity_pos (d : ℕ) (x : UnitSphere d) : 0 < uniformDensity d x :=
  one_div_pos.mpr (TauCeti.roundSphereVolume_pos d)
/-- Strict positivity of `lambdaUni d m` for `1 < m`. -/
theorem lambdaUni_pos (d : ℕ) {m : ℝ} (hm : 1 < m) : 0 < lambdaUni d m :=
  div_pos (div_pos (by linarith) (by linarith))
    (Real.rpow_pos_of_pos (TauCeti.roundSphereVolume_pos d) _)
/-- Strict positivity of `kappa1 d m` for `1 < m`. -/
theorem kappa1_pos (d : ℕ) {m : ℝ} (hm : 1 < m) : 0 < kappa1 d m :=
  div_pos (mul_pos (by linarith) (by positivity))
    (Real.rpow_pos_of_pos (TauCeti.roundSphereVolume_pos d) _)

/-- `uniformDensity d` is a probability density on `UnitSphere d`. -/
theorem isProbDensity_uniformDensity (d : ℕ) : IsProbDensity d (uniformDensity d) := by
  refine ⟨integrable_const _, fun x ↦ (uniformDensity_pos d x).le, ?_⟩
  rw [uniformDensity_def, integral_const, smul_eq_mul, sphereMeasure_real_univ, mul_one_div,
    div_self (TauCeti.roundSphereVolume_pos d).ne']
/-- `uniformDensity d` has finite `m`-energy for every exponent `m`. -/
theorem isFiniteEnergyDensity_uniformDensity (d : ℕ) (m : ℝ) :
    IsFiniteEnergyDensity d m (uniformDensity d) :=
  ⟨isProbDensity_uniformDensity d, by simp_rw [uniformDensity_apply]; exact integrable_const _⟩
/-- The centre of mass of `uniformDensity d` vanishes. -/
@[simp, grind =] theorem centerOfMass_uniformDensity (d : ℕ) :
    centerOfMass d (uniformDensity d) = 0 := by
  rw [centerOfMass_def, firstMoment_def]; simp_rw [uniformDensity_apply]
  rw [integral_smul, integral_sphereMeasure_coe, smul_zero]
/-- `uniformDensity d` is strictly positive everywhere, so its support is `univ`. -/
@[simp, grind =] theorem support_uniformDensity (d : ℕ) :
    Function.support (uniformDensity d) = univ :=
  eq_univ_iff_forall.mpr fun x ↦ (uniformDensity_pos d x).ne'
/-- The topological support of `uniformDensity d` is the entire sphere `univ`. -/
@[simp, grind =] theorem tsupport_uniformDensity (d : ℕ) : tsupport (uniformDensity d) = univ := by
  rw [tsupport, support_uniformDensity, closure_univ]
/-- The first variation of the energy at `uniformDensity d` equals `lambdaUni d m` everywhere. -/
@[simp, grind =] theorem firstVarExpr_uniformDensity (d : ℕ) (m κ : ℝ) (x : UnitSphere d) :
    firstVarExpr d m κ (uniformDensity d) x = lambdaUni d m := by
  rw [firstVarExpr_def, centerOfMass_uniformDensity, inner_zero_left, mul_zero, sub_zero,
    uniformDensity_apply, Real.div_rpow zero_le_one (TauCeti.roundSphereVolume_pos d).le,
    Real.one_rpow, lambdaUni_def, mul_one_div]

/-- Canonical connected-support Euler–Lagrange equilibrium density on `UnitSphere d`:
continuous probability density whose topological support equals `{x | 0 ≤ κ ⟪c_ρ, x⟫ + λ}` and
on which the first variation takes the constant value `λ`. -/
def IsCanonicalEquilibrium (d : ℕ) (m κ : ℝ) (ρ : UnitSphere d → ℝ) (lam : ℝ) : Prop :=
  Continuous ρ ∧ IsProbDensity d ρ ∧
    tsupport ρ = {x : UnitSphere d | 0 ≤ κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫ + lam} ∧
    ∀ x ∈ tsupport ρ, firstVarExpr d m κ ρ x = lam

theorem isCanonicalEquilibrium_def (d : ℕ) (m κ : ℝ) (ρ : UnitSphere d → ℝ) (lam : ℝ) :
    IsCanonicalEquilibrium d m κ ρ lam = (Continuous ρ ∧ IsProbDensity d ρ ∧
      tsupport ρ = {x : UnitSphere d | 0 ≤ κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫ + lam} ∧
      ∀ x ∈ tsupport ρ, firstVarExpr d m κ ρ x = lam) := (rfl)

theorem IsCanonicalEquilibrium.continuous {d : ℕ} {m κ : ℝ} {ρ : UnitSphere d → ℝ} {lam : ℝ}
    (h : IsCanonicalEquilibrium d m κ ρ lam) : Continuous ρ := h.1
theorem IsCanonicalEquilibrium.isProbDensity {d : ℕ} {m κ : ℝ} {ρ : UnitSphere d → ℝ} {lam : ℝ}
    (h : IsCanonicalEquilibrium d m κ ρ lam) : IsProbDensity d ρ := h.2.1
theorem IsCanonicalEquilibrium.tsupport_eq {d : ℕ} {m κ : ℝ} {ρ : UnitSphere d → ℝ} {lam : ℝ}
    (h : IsCanonicalEquilibrium d m κ ρ lam) :
    tsupport ρ = {x : UnitSphere d | 0 ≤ κ * ⟪centerOfMass d ρ, (x : AmbientSpace d)⟫ + lam} :=
  h.2.2.1
theorem IsCanonicalEquilibrium.firstVarExpr_eq {d : ℕ} {m κ : ℝ} {ρ : UnitSphere d → ℝ} {lam : ℝ}
    (h : IsCanonicalEquilibrium d m κ ρ lam) {x : UnitSphere d} (hx : x ∈ tsupport ρ) :
    firstVarExpr d m κ ρ x = lam := h.2.2.2 x hx

/-- For `1 < m`, `uniformDensity d` is a canonical equilibrium with constant `lambdaUni d m`. -/
theorem isCanonicalEquilibrium_uniformDensity (d : ℕ) {m : ℝ} (hm : 1 < m) (κ : ℝ) :
    IsCanonicalEquilibrium d m κ (uniformDensity d) (lambdaUni d m) := by
  refine ⟨continuous_const, isProbDensity_uniformDensity d, ?_,
    fun x _ ↦ firstVarExpr_uniformDensity d m κ x⟩
  rw [tsupport_uniformDensity, centerOfMass_uniformDensity]; ext x; simp [(lambdaUni_pos d hm).le]

/-- Every canonical equilibrium has finite `m`-energy for `0 ≤ m`. -/
theorem IsCanonicalEquilibrium.isFiniteEnergyDensity {d : ℕ} {m κ : ℝ} {ρ : UnitSphere d → ℝ}
    {lam : ℝ} (hm : 0 ≤ m) (h : IsCanonicalEquilibrium d m κ ρ lam) :
    IsFiniteEnergyDensity d m ρ :=
  isFiniteEnergyDensity_of_continuous hm h.continuous h.isProbDensity.nonneg
    h.isProbDensity.integral_eq_one

/-! ### 3. Admissible Perturbations, Stability, Instability, and Global Minimizers -/

/-- Admissible linear perturbation `ψ ∈ L¹(S^d)` of a density `ρ` on step interval `[0, ε₀]`:
nontrivial zero-mean integrable function satisfying `ψ ≥ -(1 / ε₀) ρ` on `tsupport ρ` and
`ψ ≥ 0` outside `tsupport ρ`. -/
def IsAdmissiblePerturbation (d : ℕ) (ρ : UnitSphere d → ℝ) (ε₀ : ℝ)
    (ψ : UnitSphere d → ℝ) : Prop :=
  0 < ε₀ ∧ Integrable ψ (sphereMeasure d) ∧ ¬(ψ =ᵐ[sphereMeasure d] 0) ∧
    ∫ x, ψ x ∂sphereMeasure d = 0 ∧
    (∀ x ∈ tsupport ρ, -((1 / ε₀) * ρ x) ≤ ψ x) ∧ (∀ x ∉ tsupport ρ, 0 ≤ ψ x)
theorem isAdmissiblePerturbation_def (d : ℕ) (ρ : UnitSphere d → ℝ) (ε₀ : ℝ)
    (ψ : UnitSphere d → ℝ) : IsAdmissiblePerturbation d ρ ε₀ ψ =
      (0 < ε₀ ∧ Integrable ψ (sphereMeasure d) ∧ ¬(ψ =ᵐ[sphereMeasure d] 0) ∧
        ∫ x, ψ x ∂sphereMeasure d = 0 ∧
        (∀ x ∈ tsupport ρ, -((1 / ε₀) * ρ x) ≤ ψ x) ∧ (∀ x ∉ tsupport ρ, 0 ≤ ψ x)) := (rfl)
@[simp, grind =] theorem isAdmissiblePerturbation_iff {d : ℕ} {ρ : UnitSphere d → ℝ} {ε₀ : ℝ}
    {ψ : UnitSphere d → ℝ} : IsAdmissiblePerturbation d ρ ε₀ ψ ↔
      0 < ε₀ ∧ Integrable ψ (sphereMeasure d) ∧ ¬(ψ =ᵐ[sphereMeasure d] 0) ∧
        ∫ x, ψ x ∂sphereMeasure d = 0 ∧
        (∀ x ∈ tsupport ρ, -((1 / ε₀) * ρ x) ≤ ψ x) ∧ (∀ x ∉ tsupport ρ, 0 ≤ ψ x) := Iff.rfl

theorem IsAdmissiblePerturbation.eps_pos {d : ℕ} {ρ : UnitSphere d → ℝ} {ε₀ : ℝ}
    {ψ : UnitSphere d → ℝ} (h : IsAdmissiblePerturbation d ρ ε₀ ψ) : 0 < ε₀ := h.1
theorem IsAdmissiblePerturbation.integrable {d : ℕ} {ρ : UnitSphere d → ℝ} {ε₀ : ℝ}
    {ψ : UnitSphere d → ℝ} (h : IsAdmissiblePerturbation d ρ ε₀ ψ) :
    Integrable ψ (sphereMeasure d) := h.2.1
theorem IsAdmissiblePerturbation.not_ae_eq_zero {d : ℕ} {ρ : UnitSphere d → ℝ} {ε₀ : ℝ}
    {ψ : UnitSphere d → ℝ} (h : IsAdmissiblePerturbation d ρ ε₀ ψ) :
    ¬(ψ =ᵐ[sphereMeasure d] 0) := h.2.2.1
theorem IsAdmissiblePerturbation.integral_eq_zero {d : ℕ} {ρ : UnitSphere d → ℝ} {ε₀ : ℝ}
    {ψ : UnitSphere d → ℝ} (h : IsAdmissiblePerturbation d ρ ε₀ ψ) :
    ∫ x, ψ x ∂sphereMeasure d = 0 := h.2.2.2.1
theorem IsAdmissiblePerturbation.le_on_tsupport {d : ℕ} {ρ : UnitSphere d → ℝ} {ε₀ : ℝ}
    {ψ : UnitSphere d → ℝ} (h : IsAdmissiblePerturbation d ρ ε₀ ψ) {x : UnitSphere d}
    (hx : x ∈ tsupport ρ) : -((1 / ε₀) * ρ x) ≤ ψ x := h.2.2.2.2.1 x hx
theorem IsAdmissiblePerturbation.nonneg_of_notMem_tsupport {d : ℕ} {ρ : UnitSphere d → ℝ} {ε₀ : ℝ}
    {ψ : UnitSphere d → ℝ} (h : IsAdmissiblePerturbation d ρ ε₀ ψ) {x : UnitSphere d}
    (hx : x ∉ tsupport ρ) : 0 ≤ ψ x := h.2.2.2.2.2 x hx

/-- Pointwise nonnegativity of `ρ + ε ψ` for any admissible perturbation on `[0, ε₀]`. -/
theorem IsAdmissiblePerturbation.add_mul_nonneg {d : ℕ} {ρ : UnitSphere d → ℝ} {ε₀ ε : ℝ}
    {ψ : UnitSphere d → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (hψ : IsAdmissiblePerturbation d ρ ε₀ ψ)
    (hε : ε ∈ Icc 0 ε₀) (x : UnitSphere d) : 0 ≤ ρ x + ε * ψ x := by
  by_cases hx : x ∈ tsupport ρ
  · have h1 : ε * (-((1 / ε₀) * ρ x)) ≤ ε * ψ x :=
      mul_le_mul_of_nonneg_left (hψ.le_on_tsupport hx) hε.1
    have h2 : (ε / ε₀) * ρ x ≤ 1 * ρ x :=
      mul_le_mul_of_nonneg_right ((div_le_one hψ.eps_pos).mpr hε.2) (hρ x)
    linarith [show ε * (-((1 / ε₀) * ρ x)) = -((ε / ε₀) * ρ x) by ring]
  · have hx0 : ρ x = 0 := Function.notMem_support.mp fun hs ↦ hx (subset_tsupport ρ hs)
    rw [hx0, zero_add]; exact mul_nonneg hε.1 (hψ.nonneg_of_notMem_tsupport hx)

/-- Every admissible perturbation preserves `IsProbDensity` along `ρ + ε ψ` on `[0, ε₀]`. -/
theorem IsAdmissiblePerturbation.isProbDensity_add_mul {d : ℕ} {ρ : UnitSphere d → ℝ} {ε₀ ε : ℝ}
    {ψ : UnitSphere d → ℝ} (hρ : IsProbDensity d ρ) (hψ : IsAdmissiblePerturbation d ρ ε₀ ψ)
    (hε : ε ∈ Icc 0 ε₀) : IsProbDensity d (fun x ↦ ρ x + ε * ψ x) := by
  refine ⟨hρ.integrable.add (hψ.integrable.const_mul ε), hψ.add_mul_nonneg hρ.nonneg hε, ?_⟩
  rw [integral_add hρ.integrable (hψ.integrable.const_mul ε), integral_const_mul,
    hρ.integral_eq_one, hψ.integral_eq_zero, mul_zero, add_zero]

/-- Admissible perturbation `ψ` with finite `m`-energy along `ρ + ε ψ` for all `ε ∈ [0, ε₀]`. -/
def IsFiniteEnergyPerturbation (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) (ε₀ : ℝ)
    (ψ : UnitSphere d → ℝ) : Prop :=
  IsAdmissiblePerturbation d ρ ε₀ ψ ∧
    ∀ ε ∈ Icc 0 ε₀, Integrable (fun x ↦ (ρ x + ε * ψ x) ^ m) (sphereMeasure d)
theorem isFiniteEnergyPerturbation_def (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) (ε₀ : ℝ)
    (ψ : UnitSphere d → ℝ) : IsFiniteEnergyPerturbation d m ρ ε₀ ψ =
      (IsAdmissiblePerturbation d ρ ε₀ ψ ∧
        ∀ ε ∈ Icc 0 ε₀, Integrable (fun x ↦ (ρ x + ε * ψ x) ^ m) (sphereMeasure d)) := (rfl)
@[simp, grind =] theorem isFiniteEnergyPerturbation_iff {d : ℕ} {m : ℝ} {ρ : UnitSphere d → ℝ}
    {ε₀ : ℝ} {ψ : UnitSphere d → ℝ} : IsFiniteEnergyPerturbation d m ρ ε₀ ψ ↔
      IsAdmissiblePerturbation d ρ ε₀ ψ ∧
        ∀ ε ∈ Icc 0 ε₀, Integrable (fun x ↦ (ρ x + ε * ψ x) ^ m) (sphereMeasure d) := Iff.rfl

theorem IsFiniteEnergyPerturbation.isAdmissiblePerturbation {d : ℕ} {m : ℝ} {ρ : UnitSphere d → ℝ}
    {ε₀ : ℝ} {ψ : UnitSphere d → ℝ} (h : IsFiniteEnergyPerturbation d m ρ ε₀ ψ) :
    IsAdmissiblePerturbation d ρ ε₀ ψ := h.1
theorem IsFiniteEnergyPerturbation.integrable_rpow {d : ℕ} {m : ℝ} {ρ : UnitSphere d → ℝ}
    {ε₀ ε : ℝ} {ψ : UnitSphere d → ℝ} (h : IsFiniteEnergyPerturbation d m ρ ε₀ ψ)
    (hε : ε ∈ Icc 0 ε₀) : Integrable (fun x ↦ (ρ x + ε * ψ x) ^ m) (sphereMeasure d) := h.2 ε hε

/-- Every `IsFiniteEnergyPerturbation` yields `IsFiniteEnergyDensity` along `[0, ε₀]`. -/
theorem IsFiniteEnergyPerturbation.isFiniteEnergyDensity_add_mul {d : ℕ} {m : ℝ}
    {ρ : UnitSphere d → ℝ} {ε₀ ε : ℝ} {ψ : UnitSphere d → ℝ}
    (hρ : IsProbDensity d ρ) (hψ : IsFiniteEnergyPerturbation d m ρ ε₀ ψ) (hε : ε ∈ Icc 0 ε₀) :
    IsFiniteEnergyDensity d m (fun x ↦ ρ x + ε * ψ x) :=
  ⟨hψ.isAdmissiblePerturbation.isProbDensity_add_mul hρ hε, hψ.integrable_rpow hε⟩

private theorem add_rpow_le_two_rpow_mul_add {a b m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) :
    (a + b) ^ m ≤ 2 ^ m * (a ^ m + b ^ m) := by
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hmax : (max a b) ^ m ≤ a ^ m + b ^ m := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha m)
    · rw [max_eq_left hba]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb m)
  calc (a + b) ^ m
      ≤ (2 * max a b) ^ m := Real.rpow_le_rpow (add_nonneg ha hb) h1 hm
    _ = 2 ^ m * (max a b) ^ m := Real.mul_rpow (z := m) two_pos.le (ha.trans (le_max_left a b))
    _ ≤ 2 ^ m * (a ^ m + b ^ m) := mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg two_pos.le m)

/-- For `0 ≤ m`, any admissible perturbation dominated above by `g ≥ 0` with `g^m ∈ L¹(S^d)`
satisfies `IsFiniteEnergyPerturbation`. -/
theorem IsAdmissiblePerturbation.isFiniteEnergyPerturbation_of_le {d : ℕ} {m : ℝ} (hm : 0 ≤ m)
    {ρ : UnitSphere d → ℝ} (hρ : IsFiniteEnergyDensity d m ρ) {ε₀ : ℝ} {ψ g : UnitSphere d → ℝ}
    (hψ : IsAdmissiblePerturbation d ρ ε₀ ψ) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : Integrable (fun x ↦ g x ^ m) (sphereMeasure d)) (hle : ∀ x, ψ x ≤ g x) :
    IsFiniteEnergyPerturbation d m ρ ε₀ ψ := by
  refine ⟨hψ, fun ε hε ↦ ?_⟩
  have hdom : Integrable
      (fun x : UnitSphere d ↦ 2 ^ m * (ρ x ^ m + (ε₀ ^ m) * g x ^ m)) (sphereMeasure d) :=
    (hρ.integrable_rpow.add (hg_int.const_mul (ε₀ ^ m))).const_mul (2 ^ m)
  have hsum_aem : AEMeasurable (fun x : UnitSphere d ↦ ρ x + ε * ψ x) (sphereMeasure d) :=
    (hρ.isProbDensity.integrable.add (hψ.integrable.const_mul ε)).aestronglyMeasurable.aemeasurable
  have hmeas : AEStronglyMeasurable (fun x : UnitSphere d ↦ (ρ x + ε * ψ x) ^ m)
      (sphereMeasure d) :=
    ((measurable_id.pow_const m).comp_aemeasurable hsum_aem).aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  change ‖(ρ x + ε * ψ x) ^ m‖ ≤ 2 ^ m * (ρ x ^ m + ε₀ ^ m * g x ^ m)
  have hnn : 0 ≤ ρ x + ε * ψ x := hψ.add_mul_nonneg hρ.isProbDensity.nonneg hε x
  have hub : ρ x + ε * ψ x ≤ ρ x + ε₀ * g x := by
    have h1 : ε * ψ x ≤ ε * g x := mul_le_mul_of_nonneg_left (hle x) hε.1
    have h2 : ε * g x ≤ ε₀ * g x := mul_le_mul_of_nonneg_right hε.2 (hg_nn x)
    linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn m)]
  calc (ρ x + ε * ψ x) ^ m
      ≤ (ρ x + ε₀ * g x) ^ m := Real.rpow_le_rpow hnn hub hm
    _ ≤ 2 ^ m * (ρ x ^ m + (ε₀ * g x) ^ m) :=
        add_rpow_le_two_rpow_mul_add (hρ.isProbDensity.nonneg x)
          (mul_nonneg hψ.eps_pos.le (hg_nn x)) hm
    _ = 2 ^ m * (ρ x ^ m + (ε₀ ^ m) * g x ^ m) := by rw [Real.mul_rpow hψ.eps_pos.le (hg_nn x)]

/-- For `0 ≤ m`, every uniformly bounded admissible perturbation of a finite-energy density is a
finite-energy perturbation. -/
theorem IsAdmissiblePerturbation.isFiniteEnergyPerturbation_of_bdd {d : ℕ} {m : ℝ} (hm : 0 ≤ m)
    {ρ : UnitSphere d → ℝ} (hρ : IsFiniteEnergyDensity d m ρ) {ε₀ : ℝ} {ψ : UnitSphere d → ℝ}
    (hψ : IsAdmissiblePerturbation d ρ ε₀ ψ) (hbdd : ∃ M, ∀ x, |ψ x| ≤ M) :
    IsFiniteEnergyPerturbation d m ρ ε₀ ψ := by
  obtain ⟨M, hM⟩ := hbdd
  exact hψ.isFiniteEnergyPerturbation_of_le hm hρ (g := fun _ ↦ max M 0)
    (fun _ ↦ le_max_right M 0) (integrable_const _)
    (fun x ↦ (le_abs_self (ψ x)).trans ((hM x).trans (le_max_left M 0)))

/-- For `0 ≤ m`, every admissible perturbation bounded above by a constant multiple of `ρ` is a
finite-energy perturbation whenever `ρ` has finite energy. -/
theorem IsAdmissiblePerturbation.isFiniteEnergyPerturbation_of_le_mul_self {d : ℕ} {m : ℝ}
    (hm : 0 ≤ m) {ρ : UnitSphere d → ℝ} (hρ : IsFiniteEnergyDensity d m ρ) {ε₀ : ℝ}
    {ψ : UnitSphere d → ℝ} (hψ : IsAdmissiblePerturbation d ρ ε₀ ψ)
    (hle : ∃ C : ℝ, ∀ x, ψ x ≤ C * ρ x) : IsFiniteEnergyPerturbation d m ρ ε₀ ψ := by
  obtain ⟨C, hC⟩ := hle
  let C₀ := max C 0
  have hint : Integrable (fun x : UnitSphere d ↦ (C₀ * ρ x) ^ m) (sphereMeasure d) := by
    have hfun : (fun x : UnitSphere d ↦ (C₀ * ρ x) ^ m) = fun x ↦ C₀ ^ m * ρ x ^ m :=
      funext fun x ↦ Real.mul_rpow (z := m) (le_max_right C 0) (hρ.isProbDensity.nonneg x)
    rw [hfun]; exact hρ.integrable_rpow.const_mul _
  exact hψ.isFiniteEnergyPerturbation_of_le hm hρ
    (fun x ↦ mul_nonneg (le_max_right C 0) (hρ.isProbDensity.nonneg x)) hint
    (fun x ↦ (hC x).trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (hρ.isProbDensity.nonneg x)))

/-- Directional stability of a finite-energy density `ρ`: along every finite-energy admissible
perturbation `ψ`, `E[ρ] ≤ E[ρ + ε ψ]` for all sufficiently small `ε > 0`. -/
def IsStable (d : ℕ) (m κ : ℝ) (ρ : UnitSphere d → ℝ) : Prop :=
  IsFiniteEnergyDensity d m ρ ∧ ∀ ε₀ ψ, IsFiniteEnergyPerturbation d m ρ ε₀ ψ →
    ∃ δ ∈ Ioc 0 ε₀, ∀ ε ∈ Ioo 0 δ, energy d m κ ρ ≤ energy d m κ (fun x ↦ ρ x + ε * ψ x)
theorem isStable_def (d : ℕ) (m κ : ℝ) (ρ : UnitSphere d → ℝ) : IsStable d m κ ρ =
    (IsFiniteEnergyDensity d m ρ ∧ ∀ ε₀ ψ, IsFiniteEnergyPerturbation d m ρ ε₀ ψ →
      ∃ δ ∈ Ioc 0 ε₀, ∀ ε ∈ Ioo 0 δ, energy d m κ ρ ≤ energy d m κ (fun x ↦ ρ x + ε * ψ x)) := (rfl)
@[simp, grind =] theorem isStable_iff {d : ℕ} {m κ : ℝ} {ρ : UnitSphere d → ℝ} :
    IsStable d m κ ρ ↔ IsFiniteEnergyDensity d m ρ ∧
      ∀ ε₀ ψ, IsFiniteEnergyPerturbation d m ρ ε₀ ψ →
        ∃ δ ∈ Ioc 0 ε₀, ∀ ε ∈ Ioo 0 δ, energy d m κ ρ ≤ energy d m κ (fun x ↦ ρ x + ε * ψ x) :=
  Iff.rfl

/-- Strict directional stability of a finite-energy density `ρ`: along every finite-energy
admissible perturbation `ψ`, `E[ρ] < E[ρ + ε ψ]` for all sufficiently small `ε > 0`. -/
def IsStrictlyStable (d : ℕ) (m κ : ℝ) (ρ : UnitSphere d → ℝ) : Prop :=
  IsFiniteEnergyDensity d m ρ ∧ ∀ ε₀ ψ, IsFiniteEnergyPerturbation d m ρ ε₀ ψ →
    ∃ δ ∈ Ioc 0 ε₀, ∀ ε ∈ Ioo 0 δ, energy d m κ ρ < energy d m κ (fun x ↦ ρ x + ε * ψ x)
theorem isStrictlyStable_def (d : ℕ) (m κ : ℝ) (ρ : UnitSphere d → ℝ) : IsStrictlyStable d m κ ρ =
    (IsFiniteEnergyDensity d m ρ ∧ ∀ ε₀ ψ, IsFiniteEnergyPerturbation d m ρ ε₀ ψ →
      ∃ δ ∈ Ioc 0 ε₀, ∀ ε ∈ Ioo 0 δ, energy d m κ ρ < energy d m κ (fun x ↦ ρ x + ε * ψ x)) := (rfl)
@[simp, grind =] theorem isStrictlyStable_iff {d : ℕ} {m κ : ℝ} {ρ : UnitSphere d → ℝ} :
    IsStrictlyStable d m κ ρ ↔ IsFiniteEnergyDensity d m ρ ∧
      ∀ ε₀ ψ, IsFiniteEnergyPerturbation d m ρ ε₀ ψ →
        ∃ δ ∈ Ioc 0 ε₀, ∀ ε ∈ Ioo 0 δ, energy d m κ ρ < energy d m κ (fun x ↦ ρ x + ε * ψ x) :=
  Iff.rfl

/-- Strict directional stability implies directional stability. -/
theorem IsStrictlyStable.isStable {d : ℕ} {m κ : ℝ} {ρ : UnitSphere d → ℝ}
    (h : IsStrictlyStable d m κ ρ) : IsStable d m κ ρ :=
  ⟨h.1, fun ε₀ ψ hψ ↦ let ⟨δ, hδ, hlt⟩ := h.2 ε₀ ψ hψ; ⟨δ, hδ, fun ε hε ↦ (hlt ε hε).le⟩⟩

/-- Instability of a finite-energy density `ρ`: finite energy and not directionally stable. -/
def IsUnstable (d : ℕ) (m κ : ℝ) (ρ : UnitSphere d → ℝ) : Prop :=
  IsFiniteEnergyDensity d m ρ ∧ ¬ IsStable d m κ ρ
theorem isUnstable_def (d : ℕ) (m κ : ℝ) (ρ : UnitSphere d → ℝ) :
    IsUnstable d m κ ρ = (IsFiniteEnergyDensity d m ρ ∧ ¬ IsStable d m κ ρ) := (rfl)
@[simp, grind =] theorem isUnstable_iff {d : ℕ} {m κ : ℝ} {ρ : UnitSphere d → ℝ} :
    IsUnstable d m κ ρ ↔ IsFiniteEnergyDensity d m ρ ∧ ¬ IsStable d m κ ρ := Iff.rfl

/-- No density can be simultaneously stable and unstable. -/
theorem not_isStable_and_isUnstable {d : ℕ} {m κ : ℝ} {ρ : UnitSphere d → ℝ} :
    ¬ (IsStable d m κ ρ ∧ IsUnstable d m κ ρ) := fun ⟨hs, hu⟩ ↦ hu.2 hs

/-- Sufficient criterion for instability: existence of a finite-energy admissible perturbation `ψ`
along which `E[ρ + ε ψ] < E[ρ]` on `(0, δ)`. -/
theorem isUnstable_of_exists_energy_lt {d : ℕ} {m κ : ℝ} {ρ : UnitSphere d → ℝ}
    (hρ : IsFiniteEnergyDensity d m ρ)
    (hex : ∃ ε₀ ψ, IsFiniteEnergyPerturbation d m ρ ε₀ ψ ∧
      ∃ δ ∈ Ioc 0 ε₀, ∀ ε ∈ Ioo 0 δ, energy d m κ (fun x ↦ ρ x + ε * ψ x) < energy d m κ ρ) :
    IsUnstable d m κ ρ := by
  refine ⟨hρ, fun hstab ↦ ?_⟩
  obtain ⟨ε₀, ψ, hψ, δ₁, hδ₁, hlt⟩ := hex
  obtain ⟨δ₂, hδ₂, hle⟩ := hstab.2 ε₀ ψ hψ
  have hm_pos : 0 < min δ₁ δ₂ := lt_min hδ₁.1 hδ₂.1
  exact not_lt_of_ge
    (hle _ ⟨half_pos hm_pos, (half_lt_self hm_pos).trans_le (min_le_right δ₁ δ₂)⟩)
    (hlt _ ⟨half_pos hm_pos, (half_lt_self hm_pos).trans_le (min_le_left δ₁ δ₂)⟩)

/-- Global energy minimizer among all finite-energy probability densities on `UnitSphere d`. -/
def IsGlobalEnergyMinimizer (d : ℕ) (m κ : ℝ) (ρ : UnitSphere d → ℝ) : Prop :=
  IsFiniteEnergyDensity d m ρ ∧
    ∀ ρ', IsFiniteEnergyDensity d m ρ' → energy d m κ ρ ≤ energy d m κ ρ'
theorem isGlobalEnergyMinimizer_def (d : ℕ) (m κ : ℝ) (ρ : UnitSphere d → ℝ) :
    IsGlobalEnergyMinimizer d m κ ρ = (IsFiniteEnergyDensity d m ρ ∧
      ∀ ρ', IsFiniteEnergyDensity d m ρ' → energy d m κ ρ ≤ energy d m κ ρ') := (rfl)
@[simp, grind =] theorem isGlobalEnergyMinimizer_iff {d : ℕ} {m κ : ℝ} {ρ : UnitSphere d → ℝ} :
    IsGlobalEnergyMinimizer d m κ ρ ↔ IsFiniteEnergyDensity d m ρ ∧
      ∀ ρ', IsFiniteEnergyDensity d m ρ' → energy d m κ ρ ≤ energy d m κ ρ' := Iff.rfl

/-- Every global energy minimizer is directionally stable. -/
theorem IsGlobalEnergyMinimizer.isStable {d : ℕ} {m κ : ℝ} {ρ : UnitSphere d → ℝ}
    (h : IsGlobalEnergyMinimizer d m κ ρ) : IsStable d m κ ρ :=
  ⟨h.1, fun ε₀ _ hψ ↦ ⟨ε₀, ⟨hψ.isAdmissiblePerturbation.eps_pos, le_rfl⟩, fun _ hε ↦
    h.2 _ (hψ.isFiniteEnergyDensity_add_mul h.1.isProbDensity ⟨hε.1.le, hε.2.le⟩)⟩⟩

end Papers.arxiv_2608_26415
