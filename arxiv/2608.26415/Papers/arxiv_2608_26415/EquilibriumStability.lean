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

public import Papers.arxiv_2608_26415.EquilibriumRayleigh
public import Papers.arxiv_2608_26415.SecondOrderApproximation
public import Papers.arxiv_2608_26415.SecondOrderStability
public import Papers.arxiv_2608_26415.UniformStability

/-!
# Stability of Supercritical Equilibria and Counterexample Witnesses (`S^d`)

Directional stability and instability classification for full-support and strictly cap-supported
equilibria in the supercritical regime `m > 2`, explicit pitchfork and saddle-node bifurcation
summaries, concrete counterexample witnesses for the two errata on `S^2 ⊆ ℝ^3`, and joint
non-vacuity checks, formalized in Lean under standard Lean axioms.

## Main declarations

* **Stability of supercritical full-support equilibria**:
  `isUnstable_equilSuper2_of_mem_Ioo_kappa2_kappa1`,
  `thm_fullSupport_equilibrium_unstable`.
* **Stability of supercritical strictly cap-supported equilibria**:
  `isStrictlyStable_equilSuper1_of_kappa3_lt`,
  `isStrictlyStable_equilSuper1_kappa3`,
  `isStable_equilSuper1_of_kappa3_le`,
  `isUnstable_equilSuper2_of_mem_Ioo_kappa3_kappa2`,
  `thm_strictSupport_equilibria_stability`,
  `rmk_supercritical_bifurcation_summary`.
* **Concrete witnesses on `UnitSphere 2` and non-vacuity checks**:
  `erratum1_uniform_kappa1_unstable_witness`,
  `erratum2_strictSupport_antipodal_attainment_witness`,
  `supercritical_branches_joint_nonvacuity_witness`.

## Source correspondence

* `main.tex` (`arXiv:2608.26415v1`), Section 6:
  - Theorem 6.1: `thm_fullSupport_equilibrium_unstable`.
  - Theorem 6.2: `thm_strictSupport_equilibria_stability`.
  - Remark 6.1: `rmk_supercritical_bifurcation_summary`.

## Formalization Notes

* On `UnitSphere 2` with `m = 5 / 2`, `uniformDensity 2` is directionally unstable at
  `κ = kappa1 2 (5 / 2)` (`erratum1_uniform_kappa1_unstable_witness`).
* On `UnitSphere 2` with `m = 5 / 2` and `κ = kappa3 2 (5 / 2)`, an explicit positive multiple
  of the antipodal axial perturbation `psiDir 2 (5 / 2) ρ (-northPole 2)` lies in
  `admissibleSet 2 (5 / 2) ρ 1` and attains `calF = calF[ψ_{x₀}] = κ / m`
  (`erratum2_strictSupport_antipodal_attainment_witness`), while `equilSuper1` remains strictly
  stable by the fractional boundary-layer estimate.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_26415

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### 1. Orthogonal Vector Construction on `UnitSphere d` -/

private theorem exists_ortho_unitSphere {d : ℕ} (hd : 1 ≤ d) (x₀ : UnitSphere d) :
    ∃ x₁ : UnitSphere d, ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0 := by
  have hdim : 0 < Module.finrank ℝ (ℝ ∙ (x₀ : AmbientSpace d))ᗮ := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (x₀ : AmbientSpace d))
    have hx0 : (x₀ : AmbientSpace d) ≠ 0 := fun h0 ↦ by simpa [h0] using norm_coe_unitSphere x₀
    rw [finrank_span_singleton hx0, finrank_ambientSpace] at hadd; omega
  have : Nontrivial (ℝ ∙ (x₀ : AmbientSpace d))ᗮ := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨e₀, he₀⟩ := exists_norm_eq (ℝ ∙ (x₀ : AmbientSpace d))ᗮ zero_le_one
  exact ⟨⟨(e₀ : AmbientSpace d), by rw [mem_sphere_zero_iff_norm]; simpa using he₀⟩,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp e₀.2⟩

private theorem fullSupport_isCanonical_cm_aux {d : ℕ} (hd : 2 ≤ d) {m κ η : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hη : η ≤ -1) (x₀ : UnitSphere d) (hH : bifurcationH d m η = κ⁻¹) :
    let ρ := fullSupportProfile d m κ (fullSupportCMNorm d m η) η x₀
    IsCanonicalEquilibrium d m κ ρ (-κ * fullSupportCMNorm d m η * η) ∧
      centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d) := by
  have hd1 : 1 ≤ d := by omega
  have hs := fullSupportCMNorm_pos d hm hη
  have hcm := centerOfMass_fullSupport_of_bifurcationH hd1 hm hκ hη x₀ hH.symm
  refine ⟨isCanonicalEquilibrium_fullSupport_of_bifurcationH hd1 hm hκ hη x₀ hH.symm, ?_⟩
  rw [hcm, norm_smul, Real.norm_of_nonneg hs.le, norm_coe_unitSphere, mul_one]

private theorem strictSupport_isCanonical_cm_aux {d : ℕ} (hd : 2 ≤ d) {m κ φ : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hφ : φ ∈ Ioo 0 Real.pi) (x₀ : UnitSphere d)
    (hF : bifurcationF d m φ = κ⁻¹) :
    let ρ := strictSupportProfile d m κ (capCMNorm d m φ) φ x₀
    IsCanonicalEquilibrium d m κ ρ (-κ * capCMNorm d m φ * Real.cos φ) ∧
      centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d) := by
  have hd1 : 1 ≤ d := by omega
  have hs := capCMNorm_pos d hm hφ
  have hcm := centerOfMass_strictSupport_of_bifurcationF hd1 hm hκ hφ x₀ hF.symm
  refine ⟨isCanonicalEquilibrium_strictSupport_of_bifurcationF hd1 hm hκ hφ x₀ hF.symm, ?_⟩
  rw [hcm, norm_smul, Real.norm_of_nonneg hs.le, norm_coe_unitSphere, mul_one]

/-! ### 2. Stability of Supercritical Full-Support and Strict-Cap Equilibria -/

/-- On `κ ∈ (kappa2 d m, kappa1 d m)` with `2 ≤ d` and `2 < m`, the full-support lower
supercritical equilibrium `equilSuper2 d m κ x₀` is directionally unstable. -/
theorem isUnstable_equilSuper2_of_mem_Ioo_kappa2_kappa1 {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ}
    (hm : 2 < m) (hκ : κ ∈ Ioo (kappa2 d m) (kappa1 d m)) (x₀ : UnitSphere d) :
    IsUnstable d m κ (equilSuper2 d m κ x₀) := by
  have hm1 : 1 < m := by linarith
  have hκ_pos : 0 < κ := (kappa2_pos (by omega) hm1).trans hκ.1
  obtain ⟨x₁, horth⟩ := exists_ortho_unitSphere (by omega) x₀
  obtain ⟨hη, hH⟩ := etaSuperBranch2_spec hd hm hκ
  have heq : equilSuper2 d m κ x₀ = fullSupportProfile d m κ
      (fullSupportCMNorm d m (etaSuperBranch2 d m κ)) (etaSuperBranch2 d m κ) x₀ := by
    rw [equilSuper2_def, ite_eq_right (not_lt.mpr hκ.1.le), ite_eq_left hκ.2]
  obtain ⟨hce, hcm⟩ := fullSupport_isCanonical_cm_aux hd hm1 hκ_pos hη.le x₀ hH
  have hmin := (min_calF_equilSuper2_lt_of_mem_Ioo_kappa2_kappa1 hd hm hκ horth).2.2
  rw [heq] at hmin ⊢
  exact isUnstable_of_min_calF_lt hd hm1 hκ_pos hce hcm horth hmin

/-- Every consistent full-support supercritical equilibrium (`η < -1`, `2 ≤ d`, `2 < m`) as well
as the entire `equilSuper2` branch on `(kappa2 d m, kappa1 d m)` is directionally unstable. -/
theorem thm_fullSupport_equilibrium_unstable {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m)
    (x₀ : UnitSphere d) :
    (∀ κ > 0, ∀ η < -1, bifurcationH d m η = κ⁻¹ →
        IsUnstable d m κ (fullSupportProfile d m κ (fullSupportCMNorm d m η) η x₀)) ∧
      (∀ κ ∈ Ioo (kappa2 d m) (kappa1 d m), IsUnstable d m κ (equilSuper2 d m κ x₀)) := by
  refine ⟨fun κ hκ η hη hH ↦ ?_, fun κ hκ ↦ isUnstable_equilSuper2_of_mem_Ioo_kappa2_kappa1 hd hm hκ
    x₀⟩
  obtain ⟨x₁, horth⟩ := exists_ortho_unitSphere (by omega) x₀
  obtain ⟨hce, hcm⟩ := fullSupport_isCanonical_cm_aux hd (by linarith) hκ hη.le x₀ hH
  exact isUnstable_of_min_calF_lt hd (by linarith) hκ hce hcm horth
    (min_calF_lt_of_fullSupport_two_lt hd hm hκ hη horth hH)

/-- For `kappa3 d m < κ` (`2 ≤ d`, `2 < m`), the upper supercritical strictly cap-supported
equilibrium `equilSuper1 d m κ x₀` is strictly directionally stable. -/
theorem isStrictlyStable_equilSuper1_of_kappa3_lt {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ} (hm : 2 < m)
    (hκ : kappa3 d m < κ) (x₀ : UnitSphere d) :
    IsStrictlyStable d m κ (equilSuper1 d m κ x₀) := by
  have hm1 : 1 < m := by linarith
  have hκ_pos : 0 < κ := (kappa3_pos hd hm).trans hκ
  obtain ⟨x₁, horth⟩ := exists_ortho_unitSphere (by omega) x₀
  obtain ⟨hφ, hF⟩ := phiSuperBranch1_spec hd hm hκ
  have hφ_Ioo : phiSuperBranch1 d m κ ∈ Ioo 0 Real.pi :=
    ⟨hφ.1, hφ.2.trans (criticalAngle_mem_Ioo hd hm).2⟩
  obtain ⟨hce, hcm⟩ := strictSupport_isCanonical_cm_aux hd hm1 hκ_pos hφ_Ioo x₀ hF
  have hstrict : tsupport (equilSuper1 d m κ x₀) ≠ univ := by
    rw [equilSuper1_def, tsupport_strictSupportProfile (by omega) hm1 hκ_pos
      (capCMNorm_pos d hm1 hφ_Ioo) ⟨hφ_Ioo.1, hφ_Ioo.2.le⟩ x₀]
    intro heq
    have hmem : -x₀ ∈ closedCap x₀ (phiSuperBranch1 d m κ) := heq ▸ mem_univ (-x₀)
    rw [mem_closedCap, colatitude_neg_right] at hmem
    linarith [hφ_Ioo.2]
  have hmin := min_calF_equilSuper1_eq hd hm hκ.le horth
  rw [equilSuper1_def] at hmin hstrict ⊢
  exact isStrictlyStable_of_min_calF_eq_of_strictSupport_of_ne_two hd hm1 (by linarith) hκ_pos
    hce hcm horth hstrict hmin

/-- At the saddle-node bifurcation point `κ = kappa3 d m` (`2 ≤ d`, `2 < m`), the cap-supported
equilibrium `equilSuper1 d m (kappa3 d m) x₀` is strictly directionally stable. -/
theorem isStrictlyStable_equilSuper1_kappa3 {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m)
    (x₀ : UnitSphere d) :
    IsStrictlyStable d m (kappa3 d m) (equilSuper1 d m (kappa3 d m) x₀) := by
  have hm1 : 1 < m := by linarith
  have hκ_pos : 0 < kappa3 d m := kappa3_pos hd hm
  obtain ⟨x₁, horth⟩ := exists_ortho_unitSphere (by omega) x₀
  have hφ := criticalAngle_mem_Ioo hd hm
  have hF : bifurcationF d m (criticalAngle d m) = (kappa3 d m)⁻¹ := by rw [kappa3_def, inv_inv]
  obtain ⟨hce, hcm⟩ := strictSupport_isCanonical_cm_aux hd hm1 hκ_pos hφ x₀ hF
  have hstrict : tsupport (strictSupportProfile d m (kappa3 d m)
      (capCMNorm d m (criticalAngle d m)) (criticalAngle d m) x₀) ≠ univ := by
    rw [tsupport_strictSupportProfile (by omega) hm1 hκ_pos (capCMNorm_pos d hm1 hφ)
      ⟨hφ.1, hφ.2.le⟩ x₀]
    intro heq
    have hmem : -x₀ ∈ closedCap x₀ (criticalAngle d m) := heq ▸ mem_univ (-x₀)
    rw [mem_closedCap, colatitude_neg_right] at hmem
    linarith [hφ.2]
  have hmin := min_calF_equilSuper1_eq hd hm (le_refl (kappa3 d m)) horth
  rw [equilSuper1_def, phiSuperBranch1_kappa3] at hmin ⊢
  exact isStrictlyStable_of_min_calF_eq_of_strictSupport_of_ne_two hd hm1 (by linarith) hκ_pos
    hce hcm horth hstrict hmin

/-- For every `kappa3 d m ≤ κ` (`2 ≤ d`, `2 < m`), `equilSuper1 d m κ x₀` is directionally stable.
-/
theorem isStable_equilSuper1_of_kappa3_le {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ} (hm : 2 < m)
    (hκ : kappa3 d m ≤ κ) (x₀ : UnitSphere d) :
    IsStable d m κ (equilSuper1 d m κ x₀) := by
  rcases eq_or_lt_of_le hκ with rfl | hlt
  · exact (isStrictlyStable_equilSuper1_kappa3 hd hm x₀).isStable
  · exact (isStrictlyStable_equilSuper1_of_kappa3_lt hd hm hlt x₀).isStable

/-- On `κ ∈ (kappa3 d m, kappa2 d m)` (`2 ≤ d`, `2 < m`), the strictly cap-supported lower branch
`equilSuper2 d m κ x₀` is directionally unstable. -/
theorem isUnstable_equilSuper2_of_mem_Ioo_kappa3_kappa2 {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ}
    (hm : 2 < m) (hκ : κ ∈ Ioo (kappa3 d m) (kappa2 d m)) (x₀ : UnitSphere d) :
    IsUnstable d m κ (equilSuper2 d m κ x₀) := by
  have hm1 : 1 < m := by linarith
  have hκ_pos : 0 < κ := (kappa3_pos hd hm).trans hκ.1
  obtain ⟨x₁, horth⟩ := exists_ortho_unitSphere (by omega) x₀
  obtain ⟨hφ, hF⟩ := phiSuperBranch2_spec hd hm hκ
  have hφ_Ioo : phiSuperBranch2 d m κ ∈ Ioo 0 Real.pi :=
    ⟨(criticalAngle_mem_Ioo hd hm).1.trans hφ.1, hφ.2⟩
  obtain ⟨hce, hcm⟩ := strictSupport_isCanonical_cm_aux hd hm1 hκ_pos hφ_Ioo x₀ hF
  have hmin := min_calF_equilSuper2_lt_of_mem_Ioo_kappa3_kappa2 hd hm hκ horth
  rw [equilSuper2_def, ite_eq_left hκ.2] at hmin ⊢
  exact isUnstable_of_min_calF_lt hd hm1 hκ_pos hce hcm horth hmin

/-- Complete directional stability and instability classification for supercritical strictly
cap-supported equilibria (`equilSuper1` for `κ ≥ κ₃` and `equilSuper2` on `(κ₃, κ₂)`). -/
theorem thm_strictSupport_equilibria_stability {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m)
    (x₀ : UnitSphere d) :
    (∀ κ ≥ kappa3 d m, IsStrictlyStable d m κ (equilSuper1 d m κ x₀) ∧
        IsStable d m κ (equilSuper1 d m κ x₀)) ∧
      (∀ κ ∈ Ioo (kappa3 d m) (kappa2 d m), IsUnstable d m κ (equilSuper2 d m κ x₀)) :=
  ⟨fun κ hκ ↦ by
      rcases eq_or_lt_of_le hκ with rfl | hlt
      · have hs := isStrictlyStable_equilSuper1_kappa3 hd hm x₀; exact ⟨hs, hs.isStable⟩
      · have hs := isStrictlyStable_equilSuper1_of_kappa3_lt hd hm hlt x₀; exact ⟨hs, hs.isStable⟩,
    fun κ hκ ↦ isUnstable_equilSuper2_of_mem_Ioo_kappa3_kappa2 hd hm hκ x₀⟩

/-- Summary of the supercritical (`2 ≤ d`, `2 < m`) subcritical-pitchfork bifurcation at `κ = κ₁`
and saddle-node bifurcation at `κ = κ₃`, combining stability of `uniformDensity d`, `equilSuper1`,
and `equilSuper2`. -/
theorem rmk_supercritical_bifurcation_summary {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m)
    (x₀ : UnitSphere d) :
    (∀ κ < kappa1 d m, IsStrictlyStable d m κ (uniformDensity d) ∧
        IsStable d m κ (uniformDensity d)) ∧
      (∀ κ > kappa1 d m, IsUnstable d m κ (uniformDensity d)) ∧
      (∀ κ ∈ Ioo (kappa3 d m) (kappa1 d m), IsUnstable d m κ (equilSuper2 d m κ x₀) ∨
        κ = kappa2 d m) ∧
      (∀ κ ≥ kappa3 d m, IsStrictlyStable d m κ (equilSuper1 d m κ x₀) ∧
        IsStable d m κ (equilSuper1 d m κ x₀)) := by
  have hm1 : 1 < m := by linarith
  refine ⟨fun κ hκ ↦ ⟨uniformDensity_isStrictlyStable_of_lt_kappa1 hm1 hκ,
      uniformDensity_isStable_of_lt_kappa1 hm1 hκ⟩,
    fun κ hκ ↦ uniformDensity_isUnstable_of_kappa1_lt hm1 hκ,
    fun κ hκ ↦ ?_,
    (thm_strictSupport_equilibria_stability hd hm x₀).1⟩
  rcases lt_trichotomy κ (kappa2 d m) with hlt | rfl | hgt
  · exact Or.inl (isUnstable_equilSuper2_of_mem_Ioo_kappa3_kappa2 hd hm ⟨hκ.1, hlt⟩ x₀)
  · exact Or.inr rfl
  · exact Or.inl (isUnstable_equilSuper2_of_mem_Ioo_kappa2_kappa1 hd hm ⟨hgt, hκ.2⟩ x₀)

/-! ### 3. Concrete Errata Witnesses and Joint Non-Vacuity Verification -/

/-- Concrete counterexample witness on `UnitSphere 2` at `m = 5 / 2` showing that
`uniformDensity 2` is directionally unstable at `κ = kappa1 2 (5 / 2)`. -/
theorem erratum1_uniform_kappa1_unstable_witness :
    IsCanonicalEquilibrium 2 (5 / 2) (kappa1 2 (5 / 2)) (uniformDensity 2)
        (lambdaUni 2 (5 / 2)) ∧
      IsUnstable 2 (5 / 2) (kappa1 2 (5 / 2)) (uniformDensity 2) :=
  ⟨isCanonicalEquilibrium_uniformDensity 2 (by norm_num) (kappa1 2 (5 / 2)),
    uniformDensity_isUnstable_at_kappa1_of_two_lt_lt_three (by norm_num) (by norm_num)⟩

/-- Concrete witness on `UnitSphere 2` at `m = 5 / 2` and `κ = kappa3 2 (5 / 2)` demonstrating that
an explicit positive scaling of `psiDir 2 (5 / 2) ρ (-northPole 2)` belongs to
`admissibleSet 2 (5 / 2) ρ 1` and attains the minimum Rayleigh quotient `κ / m`, while
`equilSuper1` remains strictly stable. -/
theorem erratum2_strictSupport_antipodal_attainment_witness :
    let m : ℝ := 5 / 2
    let κ : ℝ := kappa3 2 m
    let x₀ : UnitSphere 2 := northPole 2
    let ρ : UnitSphere 2 → ℝ := equilSuper1 2 m κ x₀
    IsCanonicalEquilibrium 2 m κ ρ (lamSuper1 2 m κ) ∧
      tsupport ρ ≠ univ ∧
      (∃ α > 0, (fun x ↦ α * psiDir 2 m ρ (-x₀) x) ∈ admissibleSet 2 m ρ 1 ∧
        calF 2 m ρ (fun x ↦ α * psiDir 2 m ρ (-x₀) x) = κ / m) ∧
      IsStrictlyStable 2 m κ ρ := by
  intro m κ x₀ ρ
  have hm : (2 : ℝ) < m := by norm_num [m]
  have hm1 : (1 : ℝ) < m := by norm_num [m]
  have hκ : 0 < κ := kappa3_pos le_rfl hm
  have hφ := criticalAngle_mem_Ioo le_rfl hm
  have hs := capCMNorm_pos 2 hm1 hφ
  have hρ_eq : ρ = strictSupportProfile 2 m κ (capCMNorm 2 m (criticalAngle 2 m))
      (criticalAngle 2 m) x₀ := by
    dsimp only [ρ]; rw [equilSuper1_def, phiSuperBranch1_kappa3]
  have hce : IsCanonicalEquilibrium 2 m κ ρ (lamSuper1 2 m κ) :=
    isCanonicalEquilibrium_equilSuper1 le_rfl hm le_rfl x₀
  have hstrict : tsupport ρ ≠ univ := by
    rw [hρ_eq, tsupport_strictSupportProfile (by norm_num) hm1 hκ hs ⟨hφ.1, hφ.2.le⟩ x₀]
    intro heq
    have hmem : -x₀ ∈ closedCap x₀ (criticalAngle 2 m) := heq ▸ mem_univ (-x₀)
    rw [mem_closedCap, colatitude_neg_right] at hmem
    linarith [hφ.2]
  obtain ⟨α, hα_pos, hα_adm, hα_F⟩ := exists_smul_psiDir_neg_axis_mem_admissibleSet le_rfl hm1 hκ
    hs hφ one_pos hce hρ_eq
  have hF_eq : calF 2 m ρ (psiDir 2 m ρ x₀) = κ / m :=
    calF_equilSuper1_kappa3 le_rfl hm x₀
  refine ⟨hce, hstrict, ⟨α, hα_pos, hα_adm, hα_F.trans hF_eq⟩,
    isStrictlyStable_equilSuper1_kappa3 le_rfl hm x₀⟩

/-- Joint intended-domain non-vacuity check instantiating all supercritical hypotheses (`d = 2`,
`m = 5 / 2`) across `kappa3 < kappa2 < kappa1`, verifying existence and stability/instability on the
upper and lower branches jointly. -/
theorem supercritical_branches_joint_nonvacuity_witness :
    let m : ℝ := 5 / 2
    let x₀ : UnitSphere 2 := northPole 2
    kappa3 2 m < kappa2 2 m ∧
      kappa2 2 m < kappa1 2 m ∧
      IsStrictlyStable 2 m (kappa3 2 m + (kappa2 2 m - kappa3 2 m) / 2)
        (equilSuper1 2 m (kappa3 2 m + (kappa2 2 m - kappa3 2 m) / 2) x₀) ∧
      IsUnstable 2 m (kappa3 2 m + (kappa2 2 m - kappa3 2 m) / 2)
        (equilSuper2 2 m (kappa3 2 m + (kappa2 2 m - kappa3 2 m) / 2) x₀) ∧
      IsUnstable 2 m (kappa2 2 m + (kappa1 2 m - kappa2 2 m) / 2)
        (equilSuper2 2 m (kappa2 2 m + (kappa1 2 m - kappa2 2 m) / 2) x₀) := by
  intro m x₀
  have hm : (2 : ℝ) < m := by norm_num [m]
  have hk32 := kappa3_lt_kappa2 le_rfl hm
  have hk21 := kappa2_lt_kappa1_of_two_lt le_rfl hm
  refine ⟨hk32, hk21,
    isStrictlyStable_equilSuper1_of_kappa3_lt le_rfl hm (by linarith) x₀,
    isUnstable_equilSuper2_of_mem_Ioo_kappa3_kappa2 le_rfl hm ⟨by linarith, by linarith⟩ x₀,
    isUnstable_equilSuper2_of_mem_Ioo_kappa2_kappa1 le_rfl hm ⟨by linarith, by linarith⟩ x₀⟩

end Papers.arxiv_2608_26415
