module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingbo Dou, Yunyun Hu, Keqing Peng,
   "Classification of solutions to the Liouville equation with a nonlinear Robin boundary
   condition on the unit disk", arXiv:2609.12847, https://arxiv.org/abs/2609.12847. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12847.Basic
public import Papers.arxiv_2609_12847.CriticalCase
public import Papers.arxiv_2609_12847.NormalizedLift
public import Papers.arxiv_2609_12847.QuadraticObstruction
public import Papers.arxiv_2609_12847.SpinorRigidity

/-!
# Main Classification and Quadratic Obstruction Theorems

Headline theorems for Jingbo Dou, Yunyun Hu, and Keqing Peng, *Classification of solutions to the
Liouville equation with a nonlinear Robin boundary condition on the unit disk* (`arXiv:2609.12847`),
assembling the normalized holomorphic lift, Hardy-Wronskian rigidity, critical disk automorphism
classification, quadratic obstruction dichotomy, and five-regime radial classification under
standard Lean axioms.

## Main declarations

- **Theorem 1.1**:
  `Papers.arxiv_2609_12847.radial_rigidity_nonpos`,
  `Papers.arxiv_2609_12847.radial_rigidity_pos`,
  `Papers.arxiv_2609_12847.radial_rigidity`.
- **Theorem 1.3 and Remark 1.4**:
  `Papers.arxiv_2609_12847.critical_classification_forward`,
  `Papers.arxiv_2609_12847.critical_classification`,
  `Papers.arxiv_2609_12847.critical_classification_spherical`.
- **Theorem 1.5**:
  `Papers.arxiv_2609_12847.pde_quadratic_dichotomy`,
  `Papers.arxiv_2609_12847.pde_quadratic_nonradial_of_gt_one_add_sqrt_two`.
- **Intended-domain non-vacuity checks**:
  `Papers.arxiv_2609_12847.nonvacuity_subcritical_solution`,
  `Papers.arxiv_2609_12847.nonvacuity_critical_nonradial_solution`,
  `Papers.arxiv_2609_12847.nonvacuity_supercritical_two_radial_solutions`.

## Source correspondence

- Theorem 1.1: `radial_rigidity`, `radial_rigidity_nonpos`,
  `radial_rigidity_pos`.
- Theorem 1.3: `critical_classification_forward`,
  `critical_classification`.
- Remark 1.4: `critical_classification_spherical`.
- Theorem 1.5: `pde_quadratic_dichotomy`,
  `pde_quadratic_nonradial_of_gt_one_add_sqrt_two`.
- Corollary 1.6: `radial_classification_all_lambda`
  (proved in `SpinorRigidity`).

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped ComplexConjugate ContDiff

namespace Papers.arxiv_2609_12847

private lemma affine_lift_wronskian_and_boundary {lam : ℝ} {u : ℂ → ℝ} {Y : ℂ → Fin 2 → ℂ}
    {A₀ A₁ : Fin 2 → ℂ}
    (hsol : IsLiouvilleRobinSol lam u)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (hnorm : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, vecNormSq (Y z) / 2 = Real.exp (-u z))
    (haff : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Y z = A₀ + z • A₁) :
    wronskianDet A₁ A₀ = 1 ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        vecNormSq (A₀ + z • A₁) / 2 = Real.exp (-u z)) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) 1,
        radialDeriv (fun w ↦ vecNormSq (A₀ + w • A₁)) z = lam * vecNormSq (A₀ + z • A₁) - 2) := by
  have h0_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have h0_cb : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall h0_ball
  have hY0 : Y 0 = A₀ := by simpa using haff 0 h0_cb
  have hd_aff : HasDerivAt (fun w : ℂ ↦ A₀ + w • A₁) A₁ 0 := by
    have h1 : HasDerivAt (fun w : ℂ ↦ w • A₁) ((1 : ℂ) • A₁) 0 :=
      (hasDerivAt_id (0 : ℂ)).smul_const A₁
    simpa only [one_smul] using h1.const_add A₀
  have hev : Y =ᶠ[𝓝 (0 : ℂ)] fun w ↦ A₀ + w • A₁ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds h0_ball] with w hw
    exact haff w (Metric.ball_subset_closedBall hw)
  have hdY0 : deriv Y 0 = A₁ := by
    rw [hev.deriv_eq, hd_aff.deriv]
  have hdet : wronskianDet A₁ A₀ = 1 := by
    simpa only [hdY0, hY0] using hW 0 h0_ball
  have hrep : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      vecNormSq (A₀ + z • A₁) / 2 = Real.exp (-u z) := fun z hz ↦ by
    rw [← haff z hz]
    exact hnorm z hz
  have hbdy : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      radialDeriv (fun w ↦ vecNormSq (A₀ + w • A₁)) z = lam * vecNormSq (A₀ + z • A₁) - 2 :=
    radialDeriv_vecNormSq_of_lift hsol hrep
  exact ⟨hdet, hrep, hbdy⟩

private lemma isRadial_of_eqOn_radialBubble {u : ℂ → ℝ} {R : ℝ}
    (heq : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, u z = radialBubble R z) :
    IsRadial u := by
  rw [isRadial_def]
  intro z w hz hw hzw
  rw [heq z hz, heq w hw]
  exact (isRadial_def (radialBubble R) ▸ isRadial_radialBubble R) z w hz hw hzw

/-! ### 1. Theorem 1.1: Complete classification for `λ ≤ 2`, `λ ≠ 1` -/

/-- Nonexistence of smooth solutions for `λ ≤ 0`: the Liouville-Robin problem admits no smooth
solution on the closed unit disk when `λ ≤ 0`. -/
theorem radial_rigidity_nonpos {lam : ℝ} (hlam : lam ≤ 0) (u : ℂ → ℝ) :
    ¬ IsLiouvilleRobinSol lam u :=
  not_isLiouvilleRobinSol_of_nonpos hlam u

/-- Radial rigidity for `0 < λ ≤ 2` with `λ ≠ 1`: every smooth solution
`u ∈ C^∞(\overline{\mathbb{D}})` of the Liouville-Robin problem coincides on the closed unit disk
with `radialBubble R`, where `R > 0` is the unique positive root of `(λ - 2) R² - 2 R + λ = 0`. -/
theorem radial_rigidity_pos {lam : ℝ} {u : ℂ → ℝ}
    (hlam0 : 0 < lam) (hlam2 : lam ≤ 2) (hlam1 : lam ≠ 1) (hsol : IsLiouvilleRobinSol lam u) :
    ∃ R : ℝ, 0 < R ∧ radialParamEq lam R ∧
      (∀ R' : ℝ, 0 < R' → radialParamEq lam R' → R' = R) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, u z = radialBubble R z := by
  obtain ⟨Y, hY, hW, hnorm⟩ := exists_normalized_lift hsol
  have hbdry := radialDeriv_vecNormSq_of_lift hsol hnorm
  obtain ⟨A₀, A₁, haff⟩ := spinor_is_affine_of_pos_le_two hlam0 hlam2 hY hW hbdry
  obtain ⟨hdet, hrep, hbdy⟩ := affine_lift_wronskian_and_boundary hsol hW hnorm haff
  obtain ⟨R, hR_pos, hR_param, hu_eq⟩ := affine_spinor_radial_classification hlam1 hdet hrep hbdy
  obtain ⟨R₀, _, hR₀_uniq⟩ := radialParamEq_unique_of_pos_le_two hlam0 hlam2
  refine ⟨R, hR_pos, hR_param, fun R' hR'_pos hR'_param ↦ ?_, hu_eq⟩
  exact (hR₀_uniq R' ⟨hR'_pos, hR'_param⟩).trans (hR₀_uniq R ⟨hR_pos, hR_param⟩).symm

/-- Complete classification of smooth solutions to the Liouville-Robin problem for `λ ≤ 2`,
`λ ≠ 1`:
- if `λ ≤ 0`, there is no solution;
- if `0 < λ ≤ 2` with `λ ≠ 1`, then `u(z) = log (2R / (1 + R² |z|²))` on
  `\overline{\mathbb{D}}`, where `R > 0` is the unique positive solution of
  `(λ - 2) R² - 2 R + λ = 0`. -/
theorem radial_rigidity {lam : ℝ} (hlam2 : lam ≤ 2) (hlam1 : lam ≠ 1) (u : ℂ → ℝ) :
    (lam ≤ 0 → ¬ IsLiouvilleRobinSol lam u) ∧
    (0 < lam → IsLiouvilleRobinSol lam u →
      ∃ R : ℝ, 0 < R ∧ radialParamEq lam R ∧
        (∀ R' : ℝ, 0 < R' → radialParamEq lam R' → R' = R) ∧
        ∀ z ∈ Metric.closedBall (0 : ℂ) 1, u z = radialBubble R z) :=
  ⟨fun h0 ↦ radial_rigidity_nonpos h0 u,
    fun h0 hsol ↦ radial_rigidity_pos h0 hlam2 hlam1 hsol⟩

/-! ### 2. Theorem 1.3 and Remark 1.4: Critical classification for `λ = 1` -/

/-- Forward critical classification: every smooth solution `u ∈ C^∞(\overline{\mathbb{D}})` of the
Liouville-Robin problem at `λ = 1` coincides on `\overline{\mathbb{D}}` with `criticalBubble ψ`
for some disk automorphism `ψ ∈ Aut(𝔻)`. -/
theorem critical_classification_forward {u : ℂ → ℝ} (hsol : IsLiouvilleRobinSol 1 u) :
    ∃ ψ : TauCeti.unitDiscAut,
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, u z = criticalBubble ψ z := by
  obtain ⟨Y, hY, hW, hnorm⟩ := exists_normalized_lift hsol
  have hbdry := radialDeriv_vecNormSq_of_lift hsol hnorm
  obtain ⟨A₀, A₁, haff⟩ := spinor_is_affine_of_pos_le_two zero_lt_one one_le_two hY hW hbdry
  obtain ⟨hdet, hrep, hbdy⟩ := affine_lift_wronskian_and_boundary hsol hW hnorm haff
  exact affine_spinor_critical_classification hdet hrep (by simpa only [one_mul] using hbdy)

/-- Complete classification of smooth solutions to the Liouville-Robin problem at the conformally
invariant parameter `λ = 1`:
1. Every smooth solution equals `criticalBubble ψ` on `\overline{\mathbb{D}}` for some
   `ψ ∈ Aut(𝔻)`.
2. Conversely, `criticalBubble ψ` is a smooth solution for every `ψ ∈ Aut(𝔻)`.
3. The automorphism `ψ` is unique up to a rotation `ψ₂ = e^{iθ} ψ₁`. -/
theorem critical_classification :
    (∀ u : ℂ → ℝ, IsLiouvilleRobinSol 1 u →
      ∃ ψ : TauCeti.unitDiscAut,
        ∀ z ∈ Metric.closedBall (0 : ℂ) 1, u z = criticalBubble ψ z) ∧
    (∀ ψ : TauCeti.unitDiscAut, IsLiouvilleRobinSol 1 (criticalBubble ψ)) ∧
    (∀ ψ₁ ψ₂ : TauCeti.unitDiscAut,
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, criticalBubble ψ₁ z = criticalBubble ψ₂ z) →
      ∃ θ : ℝ, ∀ z : Complex.UnitDisc,
        ((ψ₂.1 z : Complex.UnitDisc) : ℂ) =
          Complex.exp (Complex.I * (θ : ℂ)) * ((ψ₁.1 z : Complex.UnitDisc) : ℂ)) :=
  ⟨fun _ hsol ↦ critical_classification_forward hsol,
    fun ψ ↦ isLiouvilleRobinSol_criticalBubble ψ,
    fun ψ₁ ψ₂ heq ↦ (criticalBubble_eq_iff_rotation ψ₁ ψ₂).mp heq⟩

/-- Explicit spherical bubble classification at `λ = 1`: every smooth solution `u` at `λ = 1`
admits the spherical bubble representation `log (2 μ / (‖z - x₀‖² + μ²))` with
`x₀ = (2 / denom) • ζ`, `μ = (1 - ‖ζ‖²) / denom`, `denom = ‖ζ‖² - 1 + √(2 (1 + ‖ζ‖⁴))` for some
`ζ ∈ ball 0 1`, and conversely every such spherical bubble coincides on `\overline{\mathbb{D}}`
with a smooth critical bubble solution. -/
theorem critical_classification_spherical :
    (∀ u : ℂ → ℝ, IsLiouvilleRobinSol 1 u →
      ∃ ζ ∈ Metric.ball (0 : ℂ) 1,
        let denom : ℝ := ‖ζ‖ ^ 2 - 1 + Real.sqrt (2 * (1 + ‖ζ‖ ^ 4))
        let x₀ : ℂ := ((2 / denom : ℝ) : ℂ) * ζ
        let μ : ℝ := (1 - ‖ζ‖ ^ 2) / denom
        ∀ z ∈ Metric.closedBall (0 : ℂ) 1, u z = sphericalBubble x₀ μ z) ∧
    (∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      let denom : ℝ := ‖ζ‖ ^ 2 - 1 + Real.sqrt (2 * (1 + ‖ζ‖ ^ 4))
      let x₀ : ℂ := ((2 / denom : ℝ) : ℂ) * ζ
      let μ : ℝ := (1 - ‖ζ‖ ^ 2) / denom
      ∃ ψ : TauCeti.unitDiscAut, IsLiouvilleRobinSol 1 (criticalBubble ψ) ∧
        ∀ z ∈ Metric.closedBall (0 : ℂ) 1, sphericalBubble x₀ μ z = criticalBubble ψ z) := by
  refine ⟨fun u hsol ↦ ?_, fun ζ hζ ↦ ?_⟩
  · obtain ⟨ψ, hψ⟩ := critical_classification_forward hsol
    obtain ⟨ζ, hζ, hsph⟩ := exists_sphericalBubble_of_criticalBubble ψ
    exact ⟨ζ, hζ, fun z hz ↦ (hψ z hz).trans (hsph z hz)⟩
  · obtain ⟨ψ, hψ⟩ := exists_criticalBubble_of_sphericalBubble hζ
    exact ⟨ψ, isLiouvilleRobinSol_criticalBubble ψ, hψ⟩

/-! ### 3. Theorem 1.5: Dichotomy and quadratic obstruction for `2 < λ ≤ 3` -/

/-- Dichotomy and quadratic obstruction for `2 < λ ≤ 3`: every smooth solution
`u ∈ C^∞(\overline{\mathbb{D}})` of the Liouville-Robin problem satisfies exact mutual exclusion
of:
- `u` is radially symmetric and coincides on `\overline{\mathbb{D}}` with `radialBubble R` for
  some `R > 0` solving `(λ - 2) R² - 2 R + λ = 0`;
- `u` is nonradial and `u_z(0)² - u_{zz}(0) ≠ 0`. -/
theorem pde_quadratic_dichotomy {lam : ℝ} {u : ℂ → ℝ}
    (hlam2 : 2 < lam) (hlam3 : lam ≤ 3) (hsol : IsLiouvilleRobinSol lam u) :
    Xor
      (IsRadial u ∧ ∃ R : ℝ, 0 < R ∧ radialParamEq lam R ∧
        ∀ z ∈ Metric.closedBall (0 : ℂ) 1, u z = radialBubble R z)
      (¬ IsRadial u ∧ uZ u 0 ^ 2 - uZZ u 0 ≠ 0) := by
  obtain ⟨Y, hY, hW, hnorm⟩ := exists_normalized_lift hsol
  have hbdry := radialDeriv_vecNormSq_of_lift hsol hnorm
  have hobs := (quadratic_obstruction_spinorOuterFactor hlam2 hlam3 hY hW hbdry).2
  have hlam1 : lam ≠ 1 := by linarith
  rcases hobs with ⟨⟨_, haff⟩, _⟩ | ⟨⟨hb2, _⟩, _⟩
  · obtain ⟨A₀, A₁, haff⟩ := haff
    obtain ⟨hdet, hrep, hbdy⟩ := affine_lift_wronskian_and_boundary hsol hW hnorm haff
    obtain ⟨R, hR_pos, hR_param, hu_eq⟩ := affine_spinor_radial_classification hlam1 hdet hrep hbdy
    have hrad : IsRadial u := isRadial_of_eqOn_radialBubble hu_eq
    exact Or.inl ⟨⟨hrad, R, hR_pos, hR_param, hu_eq⟩, fun h ↦ h.1 hrad⟩
  · have h0_cb : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := Metric.mem_closedBall_self zero_le_one
    have hq0_eq : uZ u 0 ^ 2 - uZZ u 0 =
        wronskianDet (holoDerivWithin Y 0) (holoDerivWithin (holoDerivWithin Y) 0) := by
      rw [projCoeff_eq_neg_projPotential hsol hY hW hnorm 0 h0_cb, projPotential_def]
      ring
    have hb0 : taylorCoeff (spinorOuterFactor Y) 0 ≠ 0 := by
      rw [taylorCoeff_zero]
      exact spinorOuterFactor_ne_zero Y 0 h0_cb
    have ha : ((lam - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hq0_ne : uZ u 0 ^ 2 - uZZ u 0 ≠ 0 := by
      rw [hq0_eq, projCoeff_zero_eq hY hW hbdry]
      exact mul_ne_zero (mul_ne_zero two_ne_zero ha) (div_ne_zero hb2 hb0)
    have hnrad : ¬ IsRadial u := fun hrad ↦ hq0_ne (uZ_sq_sub_uZZ_zero_of_isRadial hsol hrad)
    exact Or.inr ⟨⟨hnrad, hq0_ne⟩, fun h ↦ hnrad h.1⟩

/-- Nonradiality and nonvanishing quadratic obstruction for `1 + √2 < λ ≤ 3`: every smooth
solution `u ∈ C^∞(\overline{\mathbb{D}})` of the Liouville-Robin problem (if any exists) is
nonradial and satisfies `u_z(0)² - u_{zz}(0) ≠ 0`. -/
theorem pde_quadratic_nonradial_of_gt_one_add_sqrt_two {lam : ℝ} {u : ℂ → ℝ}
    (hlam_lo : 1 + Real.sqrt 2 < lam) (hlam_hi : lam ≤ 3) (hsol : IsLiouvilleRobinSol lam u) :
    ¬ IsRadial u ∧ uZ u 0 ^ 2 - uZZ u 0 ≠ 0 := by
  have hsqrt2_gt_one : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  have hlam2 : 2 < lam := by linarith
  rcases pde_quadratic_dichotomy hlam2 hlam_hi hsol with ⟨⟨hrad, _⟩, _⟩ | ⟨hii, _⟩
  · exact absurd hrad (not_isRadial_sol_of_gt_one_add_sqrt_two hlam_lo u hsol)
  · exact hii

/-! ### 4. Intended-domain non-vacuity checks -/

/-- Non-vacuity witness in the subcritical regime: at `λ = 1/2`, the explicit radial bubble with
`R = (1/2) / (1 + √(7/4))` is a smooth radial solution of the Liouville-Robin problem. -/
theorem nonvacuity_subcritical_solution :
    ∃ u : ℂ → ℝ, IsLiouvilleRobinSol (1 / 2) u ∧ IsRadial u := by
  have h := radial_classification_of_pos_lt_two (lam := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨_, h.1, h.2.1⟩

/-- Non-vacuity witness at the critical parameter: at `λ = 1`, the disk automorphism with center
`a = 1/2` yields a genuine non-radial smooth solution `criticalBubble ψ` of the Liouville-Robin
problem. -/
theorem nonvacuity_critical_nonradial_solution :
    ∃ u : ℂ → ℝ, IsLiouvilleRobinSol 1 u ∧ ¬ IsRadial u := by
  have ha_lt : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  let a : Complex.UnitDisc := Complex.UnitDisc.mk (1 / 2 : ℂ) ha_lt
  let ψ : TauCeti.unitDiscAut := TauCeti.unitDiscAutEquivProd.symm (1, a)
  refine ⟨criticalBubble ψ, isLiouvilleRobinSol_criticalBubble ψ, fun hrad ↦ ?_⟩
  have h1_cb : (1 / 2 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]; norm_num
  have hm1_cb : (-1 / 2 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]; norm_num
  have hnorm_eq : ‖(1 / 2 : ℂ)‖ = ‖(-1 / 2 : ℂ)‖ := by norm_num
  have heq : criticalBubble ψ (1 / 2 : ℂ) = criticalBubble ψ (-1 / 2 : ℂ) :=
    (isRadial_def (criticalBubble ψ) ▸ hrad) _ _ h1_cb hm1_cb hnorm_eq
  have hparam : TauCeti.unitDiscAutEquivProd ψ = (1, a) := Equiv.apply_symm_apply _ _
  have hpsi_pos : unitDiscAutExt ψ (1 / 2 : ℂ) = 0 := by
    rw [unitDiscAutExt_def, hparam]; simp [a]
  have hpsi_neg : unitDiscAutExt ψ (-1 / 2 : ℂ) = (-4 / 5 : ℂ) := by
    rw [unitDiscAutExt_def, hparam]
    simp only [Circle.coe_one, one_mul, Complex.UnitDisc.coe_mk, a, map_div₀, map_one,
      Complex.conj_ofNat]
    norm_num
  have hd_pos : ‖deriv (unitDiscAutExt ψ) (1 / 2 : ℂ)‖ = 4 / 3 := by
    rw [norm_deriv_unitDiscAutExt_of_mem_closedBall ψ h1_cb, hparam]
    simp only [Complex.UnitDisc.coe_mk, a, map_div₀, map_one, Complex.conj_ofNat]
    norm_num
  have hd_neg : ‖deriv (unitDiscAutExt ψ) (-1 / 2 : ℂ)‖ = 12 / 25 := by
    rw [norm_deriv_unitDiscAutExt_of_mem_closedBall ψ hm1_cb, hparam]
    simp only [Complex.UnitDisc.coe_mk, a, map_div₀, map_one, Complex.conj_ofNat]
    norm_num
  rw [criticalBubble_def, criticalBubble_def, hpsi_pos, hpsi_neg, hd_pos, hd_neg] at heq
  have hR_pos : 0 < criticalRadius := criticalRadius_pos
  have harg1 : 0 < 2 * criticalRadius * (4 / 3) / (1 + criticalRadius ^ 2 * ‖(0 : ℂ)‖ ^ 2) := by
    positivity
  have harg2 :
      0 < 2 * criticalRadius * (12 / 25) / (1 + criticalRadius ^ 2 * ‖(-4 / 5 : ℂ)‖ ^ 2) := by
    positivity
  have hval := Real.log_injOn_pos harg1 harg2 heq
  simp only [norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, div_one] at hval
  have hnorm45 : ‖(-4 / 5 : ℂ)‖ = 4 / 5 := by norm_num
  rw [hnorm45] at hval
  have hden_pos : (0 : ℝ) < 1 + criticalRadius ^ 2 * (4 / 5) ^ 2 := by positivity
  have hcross := (eq_div_iff hden_pos.ne').mp hval
  nlinarith [hR_pos, sq_nonneg criticalRadius]

/-- Non-vacuity witness in the two-branch supercritical regime: at `λ = 11/5`
(`2 < 11/5 < 1 + √2`), there exist two distinct smooth radial solutions of the Liouville-Robin
problem. -/
theorem nonvacuity_supercritical_two_radial_solutions :
    ∃ u₁ u₂ : ℂ → ℝ,
      IsLiouvilleRobinSol (11 / 5) u₁ ∧ IsRadial u₁ ∧
      IsLiouvilleRobinSol (11 / 5) u₂ ∧ IsRadial u₂ ∧
      ∃ z ∈ Metric.closedBall (0 : ℂ) 1, u₁ z ≠ u₂ z := by
  have hlt : (11 / 5 : ℝ) < 1 + Real.sqrt 2 := by
    have hsq : (6 / 5 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have h := radial_classification_of_two_lt_lt_one_add_sqrt_two (lam := 11 / 5) (by norm_num) hlt
  exact ⟨_, _, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

end Papers.arxiv_2609_12847

end
