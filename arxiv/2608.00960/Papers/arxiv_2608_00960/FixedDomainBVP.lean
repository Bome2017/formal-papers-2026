module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yavkreet Swami and Amneet Pal Singh Bhalla, "Self-similar structure of non-isothermal
variable-density mushy Stefan problems and an improved low-Mach enthalpy method",
arXiv:2608.00960, https://arxiv.org/abs/2608.00960. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2608_00960.UnequalDensityODE

/-!
# Fixed-Domain BVP Transformation and Equal-Density Initial Guess

Affine coordinate map between the mushy similarity interval $[\lambda_s, \lambda_l]$ and $[0, 1]$,
constitutive mushy velocity closure, bidirectional equivalence between the reduced mushy ODE BVP
and the first-order fixed-domain BVP system, and global existence and uniqueness of the
equal-density initial guess $\rho = \min(\rho^{\mathrm{S}}, \rho^{\mathrm{L}})$ with linear mushy
temperature profile across the unequal-density aluminum benchmarks under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_00960.fixedDomainVar`, `fixedDomainInv`, `fixedDomainInv_fixedDomainVar`,
  `fixedDomainVar_fixedDomainInv`, `strictMono_fixedDomainInv`, `strictMono_fixedDomainVar`,
  `fixedDomainInv_mem_Icc_iff`, `fixedDomainInv_mem_Ioo_iff`, `fixedDomainVar_mem_Icc_iff`,
  `fixedDomainVar_mem_Ioo_iff`, `hasDerivAt_fixedDomainInv`, `hasDerivAt_fixedDomainVar`
- `Papers.arxiv_2608_00960.bvpConstitutiveVel`, `bvpConstitutiveVel_eq_unmatchedVelocityElim`,
  `IsFixedDomainBvpSol`, `reduced_ode_iff_fixedDomain_bvp`, `fixedDomain_bvp_iff_reduced_ode`,
  `aluminumEqualDensity_isFixedDomainBvpSol`
- `Papers.arxiv_2608_00960.minDensityParams`, `initialGuessLinearTemp`,
  `existsUnique_initialGuessLinearTemp_eq_Tm`, `existsUnique_bvp_initial_guess`,
  `IsBvpInitialGuessRoot`, `aluminumLowRatio_has_unique_bvp_initial_guess`,
  `aluminumLargeRatio_has_unique_bvp_initial_guess`,
  `aluminumLargeRatioRapid_has_unique_bvp_initial_guess`

## Source correspondence

Compiled source `paper.tex` (`arXiv:2608.00960`,
`subsec_fixed_domain_unmatched`, `subsec_sharpvsmushy_results`,
`subsec_Low_volume_expansion_case`, `subsec_Large_volume_expansion_case`,
`sec_large_ratio_faster_phase_change`): `\label{eqn_fixed_domain_map_unmatched}`,
`\label{tab_thermophys_properties_Al}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_00960

open Filter MeasureTheory Set TauCeti.Real
open scoped Topology

/-! ### 1. Fixed-Domain Coordinate Map and Inverse -/

/-- Fixed-domain coordinate map $z(\eta) = (\eta - \lambda_s) / (\lambda_l - \lambda_s)$
mapping $[\lambda_s, \lambda_l]$ onto $[0, 1]$. -/
noncomputable def fixedDomainVar (lambdas lambdal η : ℝ) : ℝ :=
  (η - lambdas) / (lambdal - lambdas)
lemma fixedDomainVar_def (lambdas lambdal η : ℝ) :
    fixedDomainVar lambdas lambdal η = (η - lambdas) / (lambdal - lambdas) := by rfl

/-- Inverse fixed-domain coordinate map $\eta(z) = \lambda_s + (\lambda_l - \lambda_s) z$
mapping $[0, 1]$ onto $[\lambda_s, \lambda_l]$. -/
def fixedDomainInv (lambdas lambdal z : ℝ) : ℝ := lambdas + (lambdal - lambdas) * z
lemma fixedDomainInv_def (lambdas lambdal z : ℝ) :
    fixedDomainInv lambdas lambdal z = lambdas + (lambdal - lambdas) * z := by rfl
@[simp] lemma fixedDomainInv_zero (lambdas lambdal : ℝ) :
    fixedDomainInv lambdas lambdal 0 = lambdas := by rw [fixedDomainInv_def]; ring
@[simp] lemma fixedDomainInv_one (lambdas lambdal : ℝ) :
    fixedDomainInv lambdas lambdal 1 = lambdal := by rw [fixedDomainInv_def]; ring
@[simp] lemma fixedDomainVar_lambdas (lambdas lambdal : ℝ) :
    fixedDomainVar lambdas lambdal lambdas = 0 := by rw [fixedDomainVar_def, sub_self, zero_div]
lemma fixedDomainVar_lambdal {lambdas lambdal : ℝ} (hne : lambdas ≠ lambdal) :
    fixedDomainVar lambdas lambdal lambdal = 1 := by
  rw [fixedDomainVar_def, div_self (sub_ne_zero.mpr hne.symm)]
lemma fixedDomainInv_fixedDomainVar {lambdas lambdal : ℝ} (hne : lambdas ≠ lambdal) (η : ℝ) :
    fixedDomainInv lambdas lambdal (fixedDomainVar lambdas lambdal η) = η := by
  rw [fixedDomainInv_def, fixedDomainVar_def, mul_div_cancel₀ _ (sub_ne_zero.mpr hne.symm)]; ring
lemma fixedDomainVar_fixedDomainInv {lambdas lambdal : ℝ} (hne : lambdas ≠ lambdal) (z : ℝ) :
    fixedDomainVar lambdas lambdal (fixedDomainInv lambdas lambdal z) = z := by
  rw [fixedDomainVar_def, fixedDomainInv_def]
  have hΔ : lambdal - lambdas ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp [hΔ]; ring

/-- Strict monotonicity of `fixedDomainInv` and `fixedDomainVar` when $\lambda_s < \lambda_l$. -/
theorem strictMono_fixedDomainInv {lambdas lambdal : ℝ} (hlam : lambdas < lambdal) :
    StrictMono (fixedDomainInv lambdas lambdal) := fun _ _ hab ↦ by
  rw [fixedDomainInv_def, fixedDomainInv_def]
  linarith [mul_lt_mul_of_pos_left hab (sub_pos.mpr hlam)]
theorem strictMono_fixedDomainVar {lambdas lambdal : ℝ} (hlam : lambdas < lambdal) :
    StrictMono (fixedDomainVar lambdas lambdal) := fun _ _ hab ↦ by
  rw [fixedDomainVar_def, fixedDomainVar_def]
  exact div_lt_div_of_pos_right (sub_lt_sub_right hab lambdas) (sub_pos.mpr hlam)

/-- Interval membership equivalences between $[\lambda_s, \lambda_l]$, $(\lambda_s, \lambda_l)$
and $[0, 1]$, $(0, 1)$ when $\lambda_s < \lambda_l$. -/
theorem fixedDomainInv_mem_Icc_iff {lambdas lambdal z : ℝ} (hlam : lambdas < lambdal) :
    fixedDomainInv lambdas lambdal z ∈ Icc lambdas lambdal ↔ z ∈ Icc 0 1 := by
  have hΔ : 0 < lambdal - lambdas := sub_pos.mpr hlam
  rw [mem_Icc, mem_Icc, fixedDomainInv_def]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨nonneg_of_mul_nonneg_right (by linarith) hΔ, by nlinarith⟩,
    fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
theorem fixedDomainInv_mem_Ioo_iff {lambdas lambdal z : ℝ} (hlam : lambdas < lambdal) :
    fixedDomainInv lambdas lambdal z ∈ Ioo lambdas lambdal ↔ z ∈ Ioo 0 1 := by
  have hΔ : 0 < lambdal - lambdas := sub_pos.mpr hlam
  rw [mem_Ioo, mem_Ioo, fixedDomainInv_def]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨pos_of_mul_pos_right (by linarith) hΔ.le, by nlinarith⟩,
    fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
theorem fixedDomainVar_mem_Icc_iff {lambdas lambdal η : ℝ} (hlam : lambdas < lambdal) :
    fixedDomainVar lambdas lambdal η ∈ Icc 0 1 ↔ η ∈ Icc lambdas lambdal := by
  have h := (fixedDomainInv_mem_Icc_iff (z := fixedDomainVar lambdas lambdal η) hlam).symm
  rwa [fixedDomainInv_fixedDomainVar hlam.ne] at h
theorem fixedDomainVar_mem_Ioo_iff {lambdas lambdal η : ℝ} (hlam : lambdas < lambdal) :
    fixedDomainVar lambdas lambdal η ∈ Ioo 0 1 ↔ η ∈ Ioo lambdas lambdal := by
  have h := (fixedDomainInv_mem_Ioo_iff (z := fixedDomainVar lambdas lambdal η) hlam).symm
  rwa [fixedDomainInv_fixedDomainVar hlam.ne] at h

/-- Derivatives of `fixedDomainInv` and `fixedDomainVar`. -/
theorem hasDerivAt_fixedDomainInv (lambdas lambdal z : ℝ) :
    HasDerivAt (fixedDomainInv lambdas lambdal) (lambdal - lambdas) z := by
  convert ((hasDerivAt_id z).const_mul (lambdal - lambdas)).const_add lambdas using 1
  · funext w; exact (fixedDomainInv_def lambdas lambdal w).symm
  · ring
theorem hasDerivAt_fixedDomainVar (lambdas lambdal η : ℝ) :
    HasDerivAt (fixedDomainVar lambdas lambdal) (1 / (lambdal - lambdas)) η := by
  convert ((hasDerivAt_id η).sub_const lambdas).div_const (lambdal - lambdas) using 1
  funext w; exact (fixedDomainVar_def lambdas lambdal w).symm

/-! ### 2. Constitutive Mushy Velocity and First-Order Fixed-Domain BVP Equivalence -/

/-- Fixed-domain constitutive mushy velocity relation
$V(y_2) = \frac{\rho_T \kappa^{\mathrm{M}}}{2\rho^{\mathrm{L}}\rho^{\mathrm{S}} A}
\left[\frac{\kappa^{\mathrm{S}}}{\kappa^{\mathrm{M}}} \Theta^{\mathrm{S}}_\eta(\lambda_s)
- y_2\right]$. -/
noncomputable def bvpConstitutiveVel (p : BoundaryTempParams) (lambdas y2 : ℝ) : ℝ :=
  (p.ρT * p.κM / (2 * p.ρL * p.ρS * p.effectiveHeatCap)) *
    ((p.κS / p.κM) * thetaSolidDeriv p lambdas lambdas - y2)
lemma bvpConstitutiveVel_def (p : BoundaryTempParams) (lambdas y2 : ℝ) :
    bvpConstitutiveVel p lambdas y2 =
      (p.ρT * p.κM / (2 * p.ρL * p.ρS * p.effectiveHeatCap)) *
        ((p.κS / p.κM) * thetaSolidDeriv p lambdas lambdas - y2) := by rfl

/-- Under the solidus heat-flux boundary condition, `bvpConstitutiveVel` agrees with
`unmatchedVelocityElim`. -/
lemma bvpConstitutiveVel_eq_unmatchedVelocityElim (p : BoundaryTempParams) {lambdas : ℝ}
    {ΘM' : ℝ → ℝ} (hfluxS : p.κS * thetaSolidDeriv p lambdas lambdas = p.κM * ΘM' lambdas)
    (η : ℝ) :
    bvpConstitutiveVel p lambdas (ΘM' η) =
      unmatchedVelocityElim p.toThermophysicalParams lambdas ΘM' η := by
  rw [bvpConstitutiveVel_def, unmatchedVelocityElim_def,
    show (p.κS / p.κM) * thetaSolidDeriv p lambdas lambdas = ΘM' lambdas by
      rw [div_mul_eq_mul_div, hfluxS, mul_div_cancel_left₀ _ p.hκM.ne']]

/-- First-order fixed-domain boundary-value problem on $z \in [0, 1]$ for the state vector
$(y_1, y_2) = (\Theta^{\mathrm{M}}, \mathrm{d}\Theta^{\mathrm{M}}/\mathrm{d}\eta)$ and unknown
similarity parameters $(\lambda_s, \lambda_l, V_l)$. -/
def IsFixedDomainBvpSol (p : BoundaryTempParams) (lambdas lambdal Vl : ℝ)
    (y₁ y₂ : ℝ → ℝ) : Prop :=
  0 < lambdas ∧ lambdas < lambdal ∧ ContinuousOn y₁ (Icc 0 1) ∧ ContinuousOn y₂ (Icc 0 1) ∧
  (∀ z ∈ Ioo 0 1, HasDerivAt y₁ ((lambdal - lambdas) * y₂ z) z) ∧
  (∀ z ∈ Ioo 0 1, DifferentiableAt ℝ y₂ z) ∧
  (∀ z ∈ Icc 0 1, y₁ z ∈ Icc p.Tsol p.Tliq) ∧
  (∀ z ∈ Ioo 0 1, deriv y₂ z = -(lambdal - lambdas) * (2 * p.Γ (y₁ z) / p.κM) *
    (fixedDomainInv lambdas lambdal z - bvpConstitutiveVel p lambdas (y₂ z)) * y₂ z) ∧
  Vl = bvpConstitutiveVel p lambdas (y₂ 1) ∧ y₁ 0 = p.Tsol ∧ y₁ 1 = p.Tliq ∧
  p.κM * y₂ 0 = p.κS * thetaSolidDeriv p lambdas lambdas ∧
  p.κM * y₂ 1 = p.κL * thetaLiquidUnmatchedDeriv p lambdal Vl lambdal
lemma isFixedDomainBvpSol_def (p : BoundaryTempParams) (lambdas lambdal Vl : ℝ)
    (y₁ y₂ : ℝ → ℝ) :
    IsFixedDomainBvpSol p lambdas lambdal Vl y₁ y₂ =
      (0 < lambdas ∧ lambdas < lambdal ∧ ContinuousOn y₁ (Icc 0 1) ∧ ContinuousOn y₂ (Icc 0 1) ∧
      (∀ z ∈ Ioo 0 1, HasDerivAt y₁ ((lambdal - lambdas) * y₂ z) z) ∧
      (∀ z ∈ Ioo 0 1, DifferentiableAt ℝ y₂ z) ∧
      (∀ z ∈ Icc 0 1, y₁ z ∈ Icc p.Tsol p.Tliq) ∧
      (∀ z ∈ Ioo 0 1, deriv y₂ z = -(lambdal - lambdas) * (2 * p.Γ (y₁ z) / p.κM) *
        (fixedDomainInv lambdas lambdal z - bvpConstitutiveVel p lambdas (y₂ z)) * y₂ z) ∧
      Vl = bvpConstitutiveVel p lambdas (y₂ 1) ∧ y₁ 0 = p.Tsol ∧ y₁ 1 = p.Tliq ∧
      p.κM * y₂ 0 = p.κS * thetaSolidDeriv p lambdas lambdas ∧
      p.κM * y₂ 1 = p.κL * thetaLiquidUnmatchedDeriv p lambdal Vl lambdal) := by rfl

private lemma continuous_fixedDomainInv (lambdas lambdal : ℝ) :
    Continuous (fixedDomainInv lambdas lambdal) := by
  rw [show fixedDomainInv lambdas lambdal = fun z ↦ lambdas + (lambdal - lambdas) * z from
    funext (fixedDomainInv_def lambdas lambdal)]; fun_prop

private lemma continuous_fixedDomainVar (lambdas lambdal : ℝ) :
    Continuous (fixedDomainVar lambdas lambdal) := by
  rw [show fixedDomainVar lambdas lambdal = fun η ↦ (η - lambdas) / (lambdal - lambdas) from
    funext (fixedDomainVar_def lambdas lambdal)]; fun_prop

/-- Exact equivalence between solutions $(\Theta^{\mathrm{M}}, \Theta'_{\mathrm{M}})$ of the
reduced mushy BVP on $[\lambda_s, \lambda_l]$ and fixed-domain solutions
$(y_1(z), y_2(z)) = (\Theta^{\mathrm{M}}(\eta(z)), \Theta'_{\mathrm{M}}(\eta(z)))$ on $[0, 1]$. -/
theorem reduced_ode_iff_fixedDomain_bvp (p : BoundaryTempParams) {lambdas lambdal Vl : ℝ}
    {ΘM ΘM' : ℝ → ℝ} :
    IsUnmatchedMushyBvpSol p lambdas lambdal Vl ΘM ΘM' ↔
      IsFixedDomainBvpSol p lambdas lambdal Vl
        (fun z ↦ ΘM (fixedDomainInv lambdas lambdal z))
        (fun z ↦ ΘM' (fixedDomainInv lambdas lambdal z)) := by
  rw [isUnmatchedMushyBvpSol_def, isFixedDomainBvpSol_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨hs, hlam, hc1, hc2, hd1, hd2, hmem, hode, hVl, hbc1, hbc2, hfl1, hfl2⟩
    refine ⟨hs, hlam,
      hc1.comp (continuous_fixedDomainInv lambdas lambdal).continuousOn
        fun z hz ↦ (fixedDomainInv_mem_Icc_iff hlam).mpr hz,
      hc2.comp (continuous_fixedDomainInv lambdas lambdal).continuousOn
        fun z hz ↦ (fixedDomainInv_mem_Icc_iff hlam).mpr hz, ?_,
      fun z hz ↦ ((hd2 _ ((fixedDomainInv_mem_Ioo_iff hlam).mpr hz)).hasDerivAt.comp z
        (hasDerivAt_fixedDomainInv lambdas lambdal z)).differentiableAt,
      fun z hz ↦ hmem _ ((fixedDomainInv_mem_Icc_iff hlam).mpr hz), ?_, ?_,
      by rw [fixedDomainInv_zero]; exact hbc1,
      by rw [fixedDomainInv_one]; exact hbc2,
      by rw [fixedDomainInv_zero]; exact hfl1.symm,
      by rw [fixedDomainInv_one]; exact hfl2.symm⟩
    · intro z hz
      simpa only [Function.comp_def, mul_comm _ (lambdal - lambdas)] using
        (hd1 _ ((fixedDomainInv_mem_Ioo_iff hlam).mpr hz)).comp z
          (hasDerivAt_fixedDomainInv lambdas lambdal z)
    · intro z hz
      have hη := (fixedDomainInv_mem_Ioo_iff hlam).mpr hz
      have hcomp := ((hd2 _ hη).hasDerivAt).comp z (hasDerivAt_fixedDomainInv lambdas lambdal z)
      rw [show deriv (fun z ↦ ΘM' (fixedDomainInv lambdas lambdal z)) z =
          deriv ΘM' (fixedDomainInv lambdas lambdal z) * (lambdal - lambdas) from hcomp.deriv]
      have hode_z := hode _ hη
      rw [← bvpConstitutiveVel_eq_unmatchedVelocityElim p hfl1] at hode_z
      field_simp [p.hκM.ne']; linarith
    · rw [hVl, fixedDomainInv_one, bvpConstitutiveVel_eq_unmatchedVelocityElim p hfl1]
  · rintro ⟨hs, hlam, hc1, hc2, hd1, hd2, hmem, hode, hVl, hbc1, hbc2, hfl1, hfl2⟩
    have hΔ : lambdal - lambdas ≠ 0 := (sub_pos.mpr hlam).ne'
    let g1 : ℝ → ℝ := fun z ↦ ΘM (fixedDomainInv lambdas lambdal z)
    let g2 : ℝ → ℝ := fun z ↦ ΘM' (fixedDomainInv lambdas lambdal z)
    have hid1 : ΘM = fun η ↦ g1 (fixedDomainVar lambdas lambdal η) := by
      funext η; dsimp only [g1]; rw [fixedDomainInv_fixedDomainVar hlam.ne η]
    have hid2 : ΘM' = fun η ↦ g2 (fixedDomainVar lambdas lambdal η) := by
      funext η; dsimp only [g2]; rw [fixedDomainInv_fixedDomainVar hlam.ne η]
    have hfl1' : p.κS * thetaSolidDeriv p lambdas lambdas = p.κM * ΘM' lambdas := by
      rw [← hfl1, fixedDomainInv_zero]
    refine ⟨hs, hlam,
      hid1 ▸ hc1.comp (continuous_fixedDomainVar lambdas lambdal).continuousOn
        fun η hη ↦ (fixedDomainVar_mem_Icc_iff hlam).mpr hη,
      hid2 ▸ hc2.comp (continuous_fixedDomainVar lambdas lambdal).continuousOn
        fun η hη ↦ (fixedDomainVar_mem_Icc_iff hlam).mpr hη, ?_, ?_, ?_, ?_, ?_,
      by rwa [fixedDomainInv_zero] at hbc1,
      by rwa [fixedDomainInv_one] at hbc2, hfl1',
      by rw [fixedDomainInv_one] at hfl2; exact hfl2.symm⟩
    · intro η hη
      have hcomp := (hd1 _ ((fixedDomainVar_mem_Ioo_iff hlam).mpr hη)).comp η
        (hasDerivAt_fixedDomainVar lambdas lambdal η)
      rw [show g1 ∘ fixedDomainVar lambdas lambdal = ΘM from hid1.symm] at hcomp
      convert hcomp using 1
      change ΘM' η = (lambdal - lambdas) * g2 (fixedDomainVar lambdas lambdal η) *
          (1 / (lambdal - lambdas))
      have h2 : g2 (fixedDomainVar lambdas lambdal η) = ΘM' η := by
        dsimp only [g2]; rw [fixedDomainInv_fixedDomainVar hlam.ne η]
      rw [h2]; field_simp [hΔ]
    · intro η hη
      have hcomp := (hd2 _ ((fixedDomainVar_mem_Ioo_iff hlam).mpr hη)).hasDerivAt.comp η
        (hasDerivAt_fixedDomainVar lambdas lambdal η)
      rw [show g2 ∘ fixedDomainVar lambdas lambdal = ΘM' from hid2.symm] at hcomp
      exact hcomp.differentiableAt
    · intro η hη
      have hm := hmem _ ((fixedDomainVar_mem_Icc_iff hlam).mpr hη)
      rwa [fixedDomainInv_fixedDomainVar hlam.ne η] at hm
    · intro η hη
      have hz := (fixedDomainVar_mem_Ioo_iff hlam).mpr hη
      have hcomp := ((hd2 _ hz).hasDerivAt).comp η (hasDerivAt_fixedDomainVar lambdas lambdal η)
      rw [show g2 ∘ fixedDomainVar lambdas lambdal = ΘM' from hid2.symm] at hcomp
      have hode_z := hode _ hz
      change deriv g2 (fixedDomainVar lambdas lambdal η) = _ at hode_z
      rw [fixedDomainInv_fixedDomainVar hlam.ne η] at hode_z
      rw [hcomp.deriv, hode_z, ← bvpConstitutiveVel_eq_unmatchedVelocityElim p hfl1']
      field_simp [hΔ, p.hκM.ne']; ring
    · rw [hVl, fixedDomainInv_one]; exact bvpConstitutiveVel_eq_unmatchedVelocityElim p hfl1' _

/-- Inverse form of `reduced_ode_iff_fixedDomain_bvp` expressing fixed-domain BVP solutions in
terms of the physical similarity coordinate `fixedDomainVar`. -/
theorem fixedDomain_bvp_iff_reduced_ode (p : BoundaryTempParams) {lambdas lambdal Vl : ℝ}
    {y₁ y₂ : ℝ → ℝ} :
    IsFixedDomainBvpSol p lambdas lambdal Vl y₁ y₂ ↔
      IsUnmatchedMushyBvpSol p lambdas lambdal Vl
        (fun η ↦ y₁ (fixedDomainVar lambdas lambdal η))
        (fun η ↦ y₂ (fixedDomainVar lambdas lambdal η)) := by
  constructor <;> intro h
  · have hlam : lambdas < lambdal := by rw [isFixedDomainBvpSol_def] at h; exact h.2.1
    refine (reduced_ode_iff_fixedDomain_bvp p).mpr ?_
    simpa only [fixedDomainVar_fixedDomainInv hlam.ne] using h
  · have hlam : lambdas < lambdal := by rw [isUnmatchedMushyBvpSol_def] at h; exact h.2.1
    simpa only [fixedDomainVar_fixedDomainInv hlam.ne] using
      (reduced_ode_iff_fixedDomain_bvp p).mp h

/-- Joint non-vacuity of `IsFixedDomainBvpSol` on `aluminumEqualDensity` for $\Delta T \in
(0, 90)$. -/
theorem aluminumEqualDensity_isFixedDomainBvpSol (ΔT : ℝ) (hΔT : 0 < ΔT) (hΔT_lt : ΔT < 90) :
    ∃ lambdas lambdal : ℝ,
      let p := aluminumEqualDensity ΔT hΔT hΔT_lt
      IsFixedDomainBvpSol p lambdas lambdal 0
        (fun z ↦ thetaMush p lambdas lambdal (fixedDomainInv lambdas lambdal z))
        (fun z ↦ thetaMushDeriv p lambdas lambdal (fixedDomainInv lambdas lambdal z)) := by
  obtain ⟨lambdas, lambdal, hsol⟩ := aluminumEqualDensity_isUnmatchedMushyBvpSol ΔT hΔT hΔT_lt
  exact ⟨lambdas, lambdal, (reduced_ode_iff_fixedDomain_bvp _).mp hsol⟩

/-! ### 3. Equal-Density Minimum-Density Specialization and Linear Initial Guess -/

/-- Equal-density parameter specialization $\rho = \min(\rho^{\mathrm{S}}, \rho^{\mathrm{L}})$
used to generate the initial guess $(\lambda_s, \lambda_l)$ for the fixed-domain BVP solver. -/
noncomputable def minDensityParams (p : BoundaryTempParams) : BoundaryTempParams :=
  { p with
    ρS := min p.ρS p.ρL, ρL := min p.ρS p.ρL
    hρS := lt_min p.hρS p.hρL, hρL := lt_min p.hρS p.hρL }
lemma minDensityParams_def (p : BoundaryTempParams) :
    minDensityParams p =
      { p with
        ρS := min p.ρS p.ρL, ρL := min p.ρS p.ρL
        hρS := lt_min p.hρS p.hρL, hρL := lt_min p.hρS p.hρL } := by rfl
@[simp] lemma minDensityParams_ρS (p : BoundaryTempParams) :
    (minDensityParams p).ρS = min p.ρS p.ρL := by rfl
@[simp] lemma minDensityParams_ρL (p : BoundaryTempParams) :
    (minDensityParams p).ρL = min p.ρS p.ρL := by rfl
@[simp] lemma minDensityParams_T0 (p : BoundaryTempParams) :
    (minDensityParams p).T0 = p.T0 := by rfl
@[simp] lemma minDensityParams_Ti (p : BoundaryTempParams) :
    (minDensityParams p).Ti = p.Ti := by rfl
lemma minDensityParams_eq_density (p : BoundaryTempParams) :
    (minDensityParams p).ρS = (minDensityParams p).ρL := by rfl

/-- Linear initial-guess temperature profile connecting $T^{\mathrm{sol}}$ at $\eta = \lambda_s$
and $T^{\mathrm{liq}}$ at $\eta = \lambda_l$. -/
noncomputable def initialGuessLinearTemp (p : BoundaryTempParams)
    (lambdas lambdal η : ℝ) : ℝ :=
  p.Tsol + p.ΔT * fixedDomainVar lambdas lambdal η
lemma initialGuessLinearTemp_def (p : BoundaryTempParams) (lambdas lambdal η : ℝ) :
    initialGuessLinearTemp p lambdas lambdal η =
      p.Tsol + p.ΔT * fixedDomainVar lambdas lambdal η := by rfl
@[simp] lemma initialGuessLinearTemp_lambdas (p : BoundaryTempParams) (lambdas lambdal : ℝ) :
    initialGuessLinearTemp p lambdas lambdal lambdas = p.Tsol := by
  rw [initialGuessLinearTemp_def, fixedDomainVar_lambdas, mul_zero, add_zero]
lemma initialGuessLinearTemp_lambdal (p : BoundaryTempParams) {lambdas lambdal : ℝ}
    (hne : lambdas ≠ lambdal) :
    initialGuessLinearTemp p lambdas lambdal lambdal = p.Tliq := by
  rw [initialGuessLinearTemp_def, fixedDomainVar_lambdal hne, mul_one, p.ΔT_def]; ring
lemma initialGuessLinearTemp_fixedDomain (p : BoundaryTempParams) {lambdas lambdal : ℝ}
    (hne : lambdas ≠ lambdal) (z : ℝ) :
    initialGuessLinearTemp p lambdas lambdal (fixedDomainInv lambdas lambdal z) =
      p.Tsol + p.ΔT * z := by
  rw [initialGuessLinearTemp_def, fixedDomainVar_fixedDomainInv hne]

/-- Monotonicity, enclosure, derivative, and unique melting isotherm $\lambda_m \in
(\lambda_s, \lambda_l)$ for `initialGuessLinearTemp`. -/
theorem strictMono_initialGuessLinearTemp (p : BoundaryTempParams) {lambdas lambdal : ℝ}
    (hlam : lambdas < lambdal) : StrictMono (initialGuessLinearTemp p lambdas lambdal) :=
  fun _ _ hab ↦ by
    rw [initialGuessLinearTemp_def, initialGuessLinearTemp_def]
    exact add_lt_add_right
      (mul_lt_mul_of_pos_left (strictMono_fixedDomainVar hlam hab) p.ΔT_pos) _
theorem initialGuessLinearTemp_mem_Icc (p : BoundaryTempParams) {lambdas lambdal η : ℝ}
    (hlam : lambdas < lambdal) (hη : η ∈ Icc lambdas lambdal) :
    initialGuessLinearTemp p lambdas lambdal η ∈ Icc p.Tsol p.Tliq :=
  ⟨initialGuessLinearTemp_lambdas p lambdas lambdal ▸
      (strictMono_initialGuessLinearTemp p hlam).monotone hη.1,
    initialGuessLinearTemp_lambdal p hlam.ne ▸
      (strictMono_initialGuessLinearTemp p hlam).monotone hη.2⟩
theorem hasDerivAt_initialGuessLinearTemp (p : BoundaryTempParams) (lambdas lambdal η : ℝ) :
    HasDerivAt (initialGuessLinearTemp p lambdas lambdal) (p.ΔT / (lambdal - lambdas)) η := by
  convert ((hasDerivAt_fixedDomainVar lambdas lambdal η).const_mul p.ΔT).const_add p.Tsol using 1
  · funext x; exact (initialGuessLinearTemp_def p lambdas lambdal x).symm
  · ring
theorem existsUnique_initialGuessLinearTemp_eq_Tm (p : BoundaryTempParams)
    {lambdas lambdal : ℝ} (hlam : lambdas < lambdal) :
    ∃! lambdam : ℝ, lambdam ∈ Ioo lambdas lambdal ∧
      initialGuessLinearTemp p lambdas lambdal lambdam = p.Tm := by
  let z0 : ℝ := (p.Tm - p.Tsol) / p.ΔT
  have hz0_mem : z0 ∈ Ioo 0 1 := ⟨div_pos (sub_pos.mpr p.hTm_lo) p.ΔT_pos, by
    rw [div_lt_one p.ΔT_pos, p.ΔT_def]; linarith [p.hTm_hi]⟩
  let lm : ℝ := fixedDomainInv lambdas lambdal z0
  have hlm_eq : initialGuessLinearTemp p lambdas lambdal lm = p.Tm := by
    rw [initialGuessLinearTemp_fixedDomain p hlam.ne]
    dsimp only [z0]; rw [mul_div_cancel₀ _ p.ΔT_ne_zero]; ring
  exact ⟨lm, ⟨(fixedDomainInv_mem_Ioo_iff hlam).mpr hz0_mem, hlm_eq⟩, fun _ ⟨_, hη_eq⟩ ↦
    (strictMono_initialGuessLinearTemp p hlam).injective (hη_eq.trans hlm_eq.symm)⟩

/-! ### 4. Global Uniqueness of the BVP Initial Guess and Aluminum Benchmarks -/

/-- Existence and uniqueness of the equal-density initial-guess similarity constants
$(\lambda_s, \lambda_l)$ for any `BoundaryTempParams` using
$\rho = \min(\rho^{\mathrm{S}}, \rho^{\mathrm{L}})$. -/
theorem existsUnique_bvp_initial_guess (p : BoundaryTempParams) :
    ∃! pair : ℝ × ℝ,
      IsMatchedTranscendentalRoot (minDensityParams p).toThermophysicalParams
        p.T0 p.Ti pair.1 pair.2 :=
  existsUnique_matchedTranscendentalRoot (minDensityParams p).toThermophysicalParams p.hT0 p.hTi

/-- Predicate packaging a BVP initial-guess root $(\lambda_s, \lambda_l)$ for `minDensityParams p`
together with the boundary values and strict monotonicity of `initialGuessLinearTemp`. -/
def IsBvpInitialGuessRoot (p : BoundaryTempParams) (lambdas lambdal : ℝ) : Prop :=
  IsMatchedTranscendentalRoot (minDensityParams p).toThermophysicalParams
    p.T0 p.Ti lambdas lambdal ∧
  0 < lambdas ∧ lambdas < lambdal ∧
  initialGuessLinearTemp p lambdas lambdal lambdas = p.Tsol ∧
  initialGuessLinearTemp p lambdas lambdal lambdal = p.Tliq ∧
  StrictMono (initialGuessLinearTemp p lambdas lambdal)
lemma isBvpInitialGuessRoot_def (p : BoundaryTempParams) (lambdas lambdal : ℝ) :
    IsBvpInitialGuessRoot p lambdas lambdal =
      (IsMatchedTranscendentalRoot (minDensityParams p).toThermophysicalParams
        p.T0 p.Ti lambdas lambdal ∧
      0 < lambdas ∧ lambdas < lambdal ∧
      initialGuessLinearTemp p lambdas lambdal lambdas = p.Tsol ∧
      initialGuessLinearTemp p lambdas lambdal lambdal = p.Tliq ∧
      StrictMono (initialGuessLinearTemp p lambdas lambdal)) := by rfl

private lemma bvp_initial_guess_of_ratio (p : BoundaryTempParams) {r : ℝ} (hr : 1 ≤ r)
    (hrat : p.ρL / p.ρS = r) :
    (minDensityParams p).ρS = p.ρS ∧
      ∃! pair : ℝ × ℝ, IsBvpInitialGuessRoot p pair.1 pair.2 := by
  have hρL : p.ρL = r * p.ρS := (div_eq_iff p.hρS.ne').mp hrat
  have hle : p.ρS ≤ p.ρL := by nlinarith [p.hρS]
  obtain ⟨pair, hroot, huniq⟩ := existsUnique_bvp_initial_guess p
  have hroot' := hroot; rw [isMatchedTranscendentalRoot_def] at hroot'
  refine ⟨by rw [minDensityParams_ρS, min_eq_left hle], pair, ?_, fun q hq ↦ ?_⟩
  · dsimp only; rw [isBvpInitialGuessRoot_def]
    exact ⟨hroot, hroot'.1, hroot'.2.1, initialGuessLinearTemp_lambdas p _ _,
      initialGuessLinearTemp_lambdal p hroot'.2.1.ne,
      strictMono_initialGuessLinearTemp p hroot'.2.1⟩
  · dsimp only at hq; rw [isBvpInitialGuessRoot_def] at hq; exact huniq q hq.1

/-- Concrete unequal-density aluminum benchmarks ($\rho^{\mathrm{L}}/\rho^{\mathrm{S}} \in
\{2, 540\}$) admitting a unique BVP initial-guess root $(\lambda_s, \lambda_l)$. -/
theorem aluminumLowRatio_has_unique_bvp_initial_guess (ΔT : ℝ) (hΔT : 0 < ΔT)
    (hΔT_lt : ΔT < 90) :
    let p := aluminumLowRatio ΔT hΔT hΔT_lt
    (minDensityParams p).ρS = p.ρS ∧ ∃! pair : ℝ × ℝ, IsBvpInitialGuessRoot p pair.1 pair.2 :=
  bvp_initial_guess_of_ratio (aluminumLowRatio ΔT hΔT hΔT_lt) (by norm_num)
    (aluminumLowRatio_ratio ΔT hΔT hΔT_lt)
theorem aluminumLargeRatio_has_unique_bvp_initial_guess (ΔT : ℝ) (hΔT : 0 < ΔT)
    (hΔT_lt : ΔT < 90) :
    let p := aluminumLargeRatio ΔT hΔT hΔT_lt
    (minDensityParams p).ρS = p.ρS ∧ ∃! pair : ℝ × ℝ, IsBvpInitialGuessRoot p pair.1 pair.2 :=
  bvp_initial_guess_of_ratio (aluminumLargeRatio ΔT hΔT hΔT_lt) (by norm_num)
    (aluminumLargeRatio_ratio ΔT hΔT hΔT_lt)
theorem aluminumLargeRatioRapid_has_unique_bvp_initial_guess :
    let p := aluminumLargeRatioRapid
    (minDensityParams p).ρS = p.ρS ∧ ∃! pair : ℝ × ℝ, IsBvpInitialGuessRoot p pair.1 pair.2 :=
  bvp_initial_guess_of_ratio aluminumLargeRatioRapid (by norm_num)
    aluminumLargeRatioRapid_ratio

end Papers.arxiv_2608_00960
