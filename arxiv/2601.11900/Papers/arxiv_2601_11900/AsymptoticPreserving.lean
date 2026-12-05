module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shiheng Zhang and Jingwei Hu, "A Separable and Asymptotic-Preserving Dynamical Low-Rank Method
for the Vlasov-Poisson-Fokker-Planck System", arXiv:2601.11900, DOI 10.1051/m2an/2026047,
https://arxiv.org/abs/2601.11900. Original paper copyright (c) 2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2601_11900.CoercivityAndFluctuation
public import Papers.arxiv_2601_11900.UpwindAdvection
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI

/-!
# Asymptotic-Preserving Analysis and Numerical Benchmark Specifications for VPFP

This module formalizes Section 5.3 (, ,
constant-field remark) and Section 6 (, discrete `L¹` metrics
`\eqref{eq:dt_error_successive}`, `\eqref{eq:AP_error_global}`, initial profiles from Sections
6.1–6.3, and neutrality conditions from Sections 6.1–6.2) of Zhang and Hu (2026), *A Separable and
Asymptotic-Preserving Dynamical Low-Rank Method for the Vlasov--Poisson--Fokker--Planck System*
(`arXiv:2601.11900v2`, `revised.tex`, lines 708–1166), together
with a rank-2 non-constant-field non-vacuity witness on `smallTestGrid`.

## Main declarations

* `lStepResidual`, `projX_mul_lStepResidual`, `projX_mul_fpOp_eq_smul_lStepResidual`,
  `SmallFluctRegime`, `apAmpFactor`, `one_le_apAmpFactor`, `one_lt_apAmpFactor`,
  `normXV_densityVec_mul_discreteMaxwellian_le`,
  `normXV_le_maxwellianNodalMax_mul_relativeFluct`, `normXV_relativeFluct_le`,
  `ap_residual_and_distance_bounds`, `smallFluctRegime_of_const_field`,
  `apAmpFactor_eq_one_of_const_field`, `ap_strong_of_const_field`.
* `spaceLength`, `spaceLength_pos`, `spaceLength_eq_nx_mul_dx`, `normL1V`, `normL1V_nonneg`,
  `normL1V_smul`, `normL1V_add_le`, `normL1XV`, `normL1XV_nonneg`, `normL1XV_eq_sum_normL1V`,
  `normL1XV_smul`, `normL1XV_add_le`, `normL1V_le`, `normL1XV_le`, `timeDiscErrorL1`,
  `timeDiscErrorL1_nonneg`, `timeDiscErrorL1_triangle`, `apErrorGlobalL1`, `apErrorGlobalL1_nonneg`,
  `apErrorPointwiseL1`, `apErrorPointwiseL1_nonneg`, `apErrorGlobalL1_eq_sum_apErrorPointwiseL1`,
  `apErrorGlobalL1_le_of_ap_bound`.
* `rho0Sec61`, `rho0Sec61_pos`, `etaSec61`, `etaSec61_pos`, `fNeq0Sec61`, `fNeq0Sec61_pos`,
  `fEq0Sec61`, `fEq0Sec61_pos`, `integral_rho0Sec61`, `integral_etaSec61`,
  `integral_neutrality_sec61`.
* `epsMixedRegime`, `epsMixedRegime_pos`, `rho0Sec62`, `rho0Sec62_pos`, `etaSec62`, `etaSec62_pos`,
  `f0Sec62`, `f0Sec62_pos`, `integral_rho0Sec62`, `integral_etaSec62`, `neutrality_iff_sec62`,
  `exists_neutrality_const_sec62`.
* `tColdBumpOnTail`, `tColdBumpOnTail_pos`, `rho0BumpOnTail`, `rho0BumpOnTail_pos`, `etaBumpOnTail`,
  `etaBumpOnTail_pos`, `f0BumpOnTail`, `f0BumpOnTail_pos`.
* `ap_witness_smallTestGrid_rank2_nonconst_field`.

## Source correspondence

* `revised.tex` (`arXiv:2601.11900v2`, lines 708–1166):
  *  (`lines 712–718`, ):
    `SmallFluctRegime`.
  *  (`lines 720–770`, ,
    , ): `lStepResidual`, `apAmpFactor`,
    `one_le_apAmpFactor`, `normXV_densityVec_mul_discreteMaxwellian_le`,
    `normXV_le_maxwellianNodalMax_mul_relativeFluct`, `ap_residual_and_distance_bounds`.
  * Constant-field remark (`lines 772–774`): `smallFluctRegime_of_const_field`,
    `apAmpFactor_eq_one_of_const_field`, `ap_strong_of_const_field`.
  * Section 6.1 (`lines 794–853`, , ):
    `rho0Sec61`, `etaSec61`, `fNeq0Sec61`, `fEq0Sec61`, `integral_neutrality_sec61`, `normL1V`,
    `normL1XV`, `normL1XV_le`, `timeDiscErrorL1`, `apErrorGlobalL1`.
  * Section 6.2 (`lines 919–1013`): `epsMixedRegime`, `rho0Sec62`, `etaSec62`, `f0Sec62`,
    `exists_neutrality_const_sec62`, `apErrorPointwiseL1`.
  * Section 6.3 (`lines 1040–1053`): `tColdBumpOnTail`, `rho0BumpOnTail`, `etaBumpOnTail`,
    `f0BumpOnTail`.
  * Non-vacuity witness: `ap_witness_smallTestGrid_rank2_nonconst_field`.
-/

public section

namespace Papers.arxiv_2601_11900

open scoped BigOperators Matrix Papers.arxiv_2601_11900
open PaperLib

/-! ### 1. Small-Fluctuation Regime and Main AP Theorem (Section 5.3) -/

section MainAP

/-- Discrete L-step residual
`G^{n+1} = Δt⁻¹ (f^{n+1} - f^{(2)}) - P_X^{n+1} 𝒜_h(f^{(2)})`
rearranged from `\eqref{eq:L_fd_imex}`. -/
noncomputable def lStepResidual {r : ℕ} (G : PhaseGrid1D1V) (dt : ℝ)
    (X : Matrix (Fin G.Nx) (Fin r) ℝ) (f2 fNext : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) :
    Matrix (Fin G.Nx) (Fin G.Nv) ℝ :=
  dt⁻¹ • (fNext - f2) - projX (gridStepX G) X * upwindAdvection1D1V G f2

theorem lStepResidual_def {r : ℕ} (G : PhaseGrid1D1V) (dt : ℝ)
    (X : Matrix (Fin G.Nx) (Fin r) ℝ) (f2 fNext : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) :
    lStepResidual G dt X f2 fNext =
      dt⁻¹ • (fNext - f2) - projX (gridStepX G) X * upwindAdvection1D1V G f2 := by
  rw [lStepResidual]

@[simp, grind =]
theorem lStepResidual_apply {r : ℕ} (G : PhaseGrid1D1V) (dt : ℝ)
    (X : Matrix (Fin G.Nx) (Fin r) ℝ) (f2 fNext : Matrix (Fin G.Nx) (Fin G.Nv) ℝ)
    (p : Fin G.Nx) (q : Fin G.Nv) :
    lStepResidual G dt X f2 fNext p q =
      dt⁻¹ * (fNext p q - f2 p q) -
        (projX (gridStepX G) X * upwindAdvection1D1V G f2) p q := by
  rw [lStepResidual_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]

/-- When `X` is `dx`-orthonormal and `f2, fNext ∈ ran(projX dx X)`, the L-step residual
`lStepResidual G dt X f2 fNext` lies in `ran(projX dx X)`. -/
theorem projX_mul_lStepResidual {r : ℕ} (G : PhaseGrid1D1V) (dt : ℝ)
    {X : Matrix (Fin G.Nx) (Fin r) ℝ} (hX : IsXOrthonormal (gridStepX G) X)
    {f2 fNext : Matrix (Fin G.Nx) (Fin G.Nv) ℝ}
    (hf2 : projX (gridStepX G) X * f2 = f2) (hfNext : projX (gridStepX G) X * fNext = fNext) :
    projX (gridStepX G) X * lStepResidual G dt X f2 fNext = lStepResidual G dt X f2 fNext := by
  rw [lStepResidual_def, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_sub, hfNext, hf2,
    ← Matrix.mul_assoc, hX.projX_mul_self]

/-- Rearrangement of the projected L-step IMEX equation to `P_X ℒ_h(f^{n+1}) = ε G^{n+1}`
with `G^{n+1} = lStepResidual G dt X f2 fNext` when `ε ≠ 0`. -/
theorem projX_mul_fpOp_eq_smul_lStepResidual {r : ℕ} (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (dt eps : ℝ) (heps : eps ≠ 0) (X : Matrix (Fin G.Nx) (Fin r) ℝ)
    {f2 fNext : Matrix (Fin G.Nx) (Fin G.Nv) ℝ}
    (hL : dt⁻¹ • (fNext - f2) =
      projX (gridStepX G) X * upwindAdvection1D1V G f2 +
        eps⁻¹ • (projX (gridStepX G) X * fpOp G E fNext)) :
    projX (gridStepX G) X * fpOp G E fNext = eps • lStepResidual G dt X f2 fNext := by
  rw [lStepResidual_def, show dt⁻¹ • (fNext - f2) -
    projX (gridStepX G) X * upwindAdvection1D1V G f2 =
      eps⁻¹ • (projX (gridStepX G) X * fpOp G E fNext) by rw [hL, add_sub_cancel_left],
    smul_smul, mul_inv_cancel₀ heps, one_smul]

/-- Small-fluctuation regime condition `κ_h M_{\max} < γ_h` (,
`\eqref{eq:regime_condition}`), using the nodal maximum `maxwellianNodalMax`. -/
def SmallFluctRegime (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) : Prop :=
  fluctuationBoundConst G E * maxwellianNodalMax G E < coercivityConst G E

theorem smallFluctRegime_def (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) :
    SmallFluctRegime G E ↔
      fluctuationBoundConst G E * maxwellianNodalMax G E < coercivityConst G E := by
  rw [SmallFluctRegime]

/-- Amplification factor `Θ = γ_h / (γ_h - κ_h M_{\max})` in the AP estimate. -/
noncomputable def apAmpFactor (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) : ℝ :=
  coercivityConst G E /
    (coercivityConst G E - fluctuationBoundConst G E * maxwellianNodalMax G E)

theorem apAmpFactor_def (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) :
    apAmpFactor G E =
      coercivityConst G E /
        (coercivityConst G E - fluctuationBoundConst G E * maxwellianNodalMax G E) := by
  rw [apAmpFactor]

/-- Under `SmallFluctRegime G E`, the amplification factor satisfies `1 ≤ apAmpFactor G E`. -/
theorem one_le_apAmpFactor {G : PhaseGrid1D1V} {E : Fin G.Nx → ℝ}
    (hReg : SmallFluctRegime G E) : 1 ≤ apAmpFactor G E := by
  rw [apAmpFactor_def, one_le_div (sub_pos.mpr ((smallFluctRegime_def G E).mp hReg))]
  linarith [mul_nonneg (fluctuationBoundConst_nonneg G E) (maxwellianNodalMax_pos G E).le]

/-- Under `SmallFluctRegime G E` and `0 < fluctuationBoundConst G E`, `1 < apAmpFactor G E`. -/
theorem one_lt_apAmpFactor {G : PhaseGrid1D1V} {E : Fin G.Nx → ℝ}
    (hReg : SmallFluctRegime G E) (hκ : 0 < fluctuationBoundConst G E) :
    1 < apAmpFactor G E := by
  rw [apAmpFactor_def, one_lt_div (sub_pos.mpr ((smallFluctRegime_def G E).mp hReg))]
  linarith [mul_pos hκ (maxwellianNodalMax_pos G E)]

/-- Equilibrium phase-space norm bound `‖ρ M‖_{xv}^h ≤ M_{\max} √(L_v) ‖ρ‖_x^h`
used in . -/
theorem normXV_densityVec_mul_discreteMaxwellian_le (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (ρ : Fin G.Nx → ℝ) :
    normXV (gridStepX G) (gridStepV G) (Matrix.of fun p q ↦ ρ p * discreteMaxwellian G E p q) ≤
      maxwellianNodalMax G E * Real.sqrt (velLength G) * normX (gridStepX G) ρ := by
  have hdx := dx_pos G
  have hdv := dv_pos G
  have hMmax := maxwellianNodalMax_pos G E
  have hsq :
      normSqXV (gridStepX G) (gridStepV G)
          (Matrix.of fun p q ↦ ρ p * discreteMaxwellian G E p q) ≤
        (maxwellianNodalMax G E * Real.sqrt (velLength G) * normX (gridStepX G) ρ) ^ 2 := by
    rw [normSqXV_eq_innerXV, innerXV_apply, mul_pow, mul_pow, Real.sq_sqrt (velLength_pos G).le,
      normX_sq hdx.le, normSqX_eq_innerX, innerX_apply, velLength_eq_nv_mul_dv]
    calc ∑ p : Fin G.Nx, ∑ q : Fin G.Nv,
            (ρ p * discreteMaxwellian G E p q) * (ρ p * discreteMaxwellian G E p q) *
              gridStepX G * gridStepV G
        ≤ ∑ p : Fin G.Nx, ∑ _q : Fin G.Nv,
            ρ p ^ 2 * maxwellianNodalMax G E ^ 2 * gridStepX G * gridStepV G := by
          refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
          have hsqM : discreteMaxwellian G E p q ^ 2 ≤ maxwellianNodalMax G E ^ 2 :=
            (sq_le_sq₀ (discreteMaxwellian_pos G E p q).le hMmax.le).mpr
              (le_maxwellianNodalMax G E p q)
          rw [show (ρ p * discreteMaxwellian G E p q) * (ρ p * discreteMaxwellian G E p q) =
            ρ p ^ 2 * discreteMaxwellian G E p q ^ 2 by ring]
          gcongr
      _ = maxwellianNodalMax G E ^ 2 * ((G.Nv : ℝ) * gridStepV G) *
            ∑ p : Fin G.Nx, ρ p * ρ p * gridStepX G := by
          simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ ↦ by ring
  refine (sq_le_sq₀ (normXV_nonneg _ _ _)
    (mul_nonneg (mul_nonneg hMmax.le (Real.sqrt_nonneg _)) (normX_nonneg _ _))).mp ?_
  rwa [normXV_sq hdx.le hdv.le]

/-- Fluctuation-to-relative-fluctuation bound `‖g‖_{xv}^h ≤ M_{\max} ‖g / M‖_{xv}^h`
used in . -/
theorem normXV_le_maxwellianNodalMax_mul_relativeFluct (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (g : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) :
    normXV (gridStepX G) (gridStepV G) g ≤
      maxwellianNodalMax G E * normXV (gridStepX G) (gridStepV G) (relativeFluct G E g) := by
  have hdx := dx_pos G
  have hdv := dv_pos G
  have hMmax := maxwellianNodalMax_pos G E
  have hsq :
      normSqXV (gridStepX G) (gridStepV G) g ≤
        (maxwellianNodalMax G E *
          normXV (gridStepX G) (gridStepV G) (relativeFluct G E g)) ^ 2 := by
    rw [normSqXV_eq_innerXV, innerXV_apply, mul_pow, normXV_sq hdx.le hdv.le,
      normSqXV_eq_innerXV, innerXV_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hMpos := discreteMaxwellian_pos G E p q
    have hsqM : discreteMaxwellian G E p q ^ 2 ≤ maxwellianNodalMax G E ^ 2 :=
      (sq_le_sq₀ hMpos.le hMmax.le).mpr (le_maxwellianNodalMax G E p q)
    have hg_eq : g p q = discreteMaxwellian G E p q * relativeFluct G E g p q := by
      rw [relativeFluct_apply, mul_div_cancel₀ _ hMpos.ne']
    rw [show g p q * g p q = discreteMaxwellian G E p q ^ 2 * relativeFluct G E g p q ^ 2 by
        rw [hg_eq]; ring,
      show maxwellianNodalMax G E ^ 2 *
          (relativeFluct G E g p q * relativeFluct G E g p q * gridStepX G * gridStepV G) =
        maxwellianNodalMax G E ^ 2 * relativeFluct G E g p q ^ 2 *
          gridStepX G * gridStepV G by ring]
    gcongr
  refine (sq_le_sq₀ (normXV_nonneg _ _ _)
    (mul_nonneg hMmax.le (normXV_nonneg _ _ _))).mp ?_
  rwa [normXV_sq hdx.le hdv.le]

private lemma fpOp_normXV_le_of_proj {r : ℕ} (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    {X : Matrix (Fin G.Nx) (Fin r) ℝ} (hX : IsXOrthonormal (gridStepX G) X)
    {eps : ℝ} (heps : 0 ≤ eps) {fNext GNext : Matrix (Fin G.Nx) (Fin G.Nv) ℝ}
    (hf : projX (gridStepX G) X * fNext = fNext)
    (hprojEq : projX (gridStepX G) X * fpOp G E fNext = eps • GNext) :
    normXV (gridStepX G) (gridStepV G) (fpOp G E fNext) ≤
      eps * normXV (gridStepX G) (gridStepV G) GNext +
        fluctuationBoundConst G E *
          (maxwellianNodalMax G E * Real.sqrt (velLength G) *
              normX (gridStepX G) (densityVec (gridStepV G) fNext) +
            normXV (gridStepX G) (gridStepV G) (microMacroFluct G E fNext)) := by
  have hdx := dx_pos G
  have hdv := dv_pos G
  have hsplit :
      fpOp G E fNext =
        projX (gridStepX G) X * fpOp G E fNext +
          (1 - projX (gridStepX G) X) * fpOp G E fNext := by
    rw [← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]
  have hf_mat :
      fNext =
        (Matrix.of fun p q ↦
          densityVec (gridStepV G) fNext p * discreteMaxwellian G E p q) +
          microMacroFluct G E fNext := by
    ext p q
    exact eq_densityVec_mul_discreteMaxwellian_add_microMacroFluct G E fNext p q
  have hL_bound :
      normXV (gridStepX G) (gridStepV G) (fpOp G E fNext) ≤
        eps * normXV (gridStepX G) (gridStepV G) GNext +
          fluctuationBoundConst G E * normXV (gridStepX G) (gridStepV G) fNext := by
    rw [hsplit]
    refine (normXV_add_le hdx.le hdv.le _ _).trans (add_le_add ?_
      (normXV_one_sub_projX_fpOp_le G E X hX fNext hf))
    rw [hprojEq, normXV_smul, abs_of_nonneg heps]
  have hf_bound :
      normXV (gridStepX G) (gridStepV G) fNext ≤
        maxwellianNodalMax G E * Real.sqrt (velLength G) *
            normX (gridStepX G) (densityVec (gridStepV G) fNext) +
          normXV (gridStepX G) (gridStepV G) (microMacroFluct G E fNext) := by
    conv_lhs => rw [hf_mat]
    exact (normXV_add_le hdx.le hdv.le _ _).trans
      (add_le_add (normXV_densityVec_mul_discreteMaxwellian_le G E _) le_rfl)
  exact hL_bound.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hf_bound (fluctuationBoundConst_nonneg G E)))

/-- Relative fluctuation estimate
`‖g/M‖_{xv}^h ≤ (Θ / γ_h) (ε ‖G‖_{xv}^h + κ_h M_{\max} √(L_v) ‖ρ‖_x^h)`
in the proof of . -/
theorem normXV_relativeFluct_le {r : ℕ} (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    {X : Matrix (Fin G.Nx) (Fin r) ℝ} (hX : IsXOrthonormal (gridStepX G) X)
    (hReg : SmallFluctRegime G E) {eps : ℝ} (heps : 0 ≤ eps)
    {fNext GNext : Matrix (Fin G.Nx) (Fin G.Nv) ℝ}
    (hf : projX (gridStepX G) X * fNext = fNext)
    (hprojEq : projX (gridStepX G) X * fpOp G E fNext = eps • GNext) :
    normXV (gridStepX G) (gridStepV G) (relativeFluct G E (microMacroFluct G E fNext)) ≤
      (apAmpFactor G E / coercivityConst G E) *
        (eps * normXV (gridStepX G) (gridStepV G) GNext +
          fluctuationBoundConst G E * maxwellianNodalMax G E * Real.sqrt (velLength G) *
            normX (gridStepX G) (densityVec (gridStepV G) fNext)) := by
  have hdx := dx_pos G
  have hdv := dv_pos G
  have hκ := fluctuationBoundConst_nonneg G E
  have hγ := coercivityConst_pos G E
  have hgap : 0 < coercivityConst G E - fluctuationBoundConst G E * maxwellianNodalMax G E :=
    sub_pos.mpr ((smallFluctRegime_def G E).mp hReg)
  set R : ℝ :=
    eps * normXV (gridStepX G) (gridStepV G) GNext +
      fluctuationBoundConst G E * maxwellianNodalMax G E * Real.sqrt (velLength G) *
        normX (gridStepX G) (densityVec (gridStepV G) fNext)
  have hR : 0 ≤ R :=
    add_nonneg (mul_nonneg heps (normXV_nonneg _ _ _))
      (mul_nonneg (mul_nonneg (mul_nonneg hκ (maxwellianNodalMax_pos G E).le)
        (Real.sqrt_nonneg _)) (normX_nonneg _ _))
  rw [show apAmpFactor G E / coercivityConst G E =
      (coercivityConst G E - fluctuationBoundConst G E * maxwellianNodalMax G E)⁻¹ by
        rw [apAmpFactor_def]; field_simp [hγ.ne', hgap.ne'], ← div_eq_inv_mul]
  by_cases hu0 :
      normXV (gridStepX G) (gridStepV G) (relativeFluct G E (microMacroFluct G E fNext)) = 0
  · rw [hu0]
    exact div_nonneg hR hgap.le
  · have hu_pos :
        0 < normXV (gridStepX G) (gridStepV G)
          (relativeFluct G E (microMacroFluct G E fNext)) :=
      lt_of_le_of_ne (normXV_nonneg _ _ _) (Ne.symm hu0)
    have hL_u :
        normXV (gridStepX G) (gridStepV G) (fpOp G E fNext) ≤
          R + fluctuationBoundConst G E * maxwellianNodalMax G E *
            normXV (gridStepX G) (gridStepV G)
              (relativeFluct G E (microMacroFluct G E fNext)) := by
      have h1 := fpOp_normXV_le_of_proj G E hX heps hf hprojEq
      have h2 := normXV_le_maxwellianNodalMax_mul_relativeFluct G E (microMacroFluct G E fNext)
      calc normXV (gridStepX G) (gridStepV G) (fpOp G E fNext)
          ≤ eps * normXV (gridStepX G) (gridStepV G) GNext + fluctuationBoundConst G E *
              (maxwellianNodalMax G E * Real.sqrt (velLength G) *
                  normX (gridStepX G) (densityVec (gridStepV G) fNext) +
                maxwellianNodalMax G E * normXV (gridStepX G) (gridStepV G)
                  (relativeFluct G E (microMacroFluct G E fNext))) :=
            h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) hκ))
        _ = R + fluctuationBoundConst G E * maxwellianNodalMax G E *
              normXV (gridStepX G) (gridStepV G)
                (relativeFluct G E (microMacroFluct G E fNext)) := by dsimp [R]; ring
    have hcoerc :
        coercivityConst G E *
            normXV (gridStepX G) (gridStepV G)
              (relativeFluct G E (microMacroFluct G E fNext)) ^ 2 ≤
          -innerXV (gridStepX G) (gridStepV G) (fpOp G E fNext)
            (relativeFluct G E (microMacroFluct G E fNext)) := by
      rw [normXV_sq hdx.le hdv.le]
      exact neg_innerXV_fpOp_ge_coercivity G E (densityVec (gridStepV G) fNext) fNext
        (microMacroFluct G E fNext)
        (eq_densityVec_mul_discreteMaxwellian_add_microMacroFluct G E fNext)
        (densityVec_microMacroFluct_eq_zero G E fNext)
    have hcs :
        -innerXV (gridStepX G) (gridStepV G) (fpOp G E fNext)
            (relativeFluct G E (microMacroFluct G E fNext)) ≤
          normXV (gridStepX G) (gridStepV G) (fpOp G E fNext) *
            normXV (gridStepX G) (gridStepV G)
              (relativeFluct G E (microMacroFluct G E fNext)) :=
      (neg_le_abs _).trans (abs_innerXV_le_normXV_mul_normXV hdx.le hdv.le _ _)
    have hquad := hcoerc.trans (hcs.trans (mul_le_mul_of_nonneg_right hL_u hu_pos.le))
    have hlin :
        coercivityConst G E *
            normXV (gridStepX G) (gridStepV G)
              (relativeFluct G E (microMacroFluct G E fNext)) ≤
          R + fluctuationBoundConst G E * maxwellianNodalMax G E *
            normXV (gridStepX G) (gridStepV G)
              (relativeFluct G E (microMacroFluct G E fNext)) := by nlinarith
    exact (le_div_iff₀ hgap).mpr (by linarith)

/-- **Main AP theorem up to spatial fluctuation**:
under `SmallFluctRegime G E`, `IsXOrthonormal dx X`, `fNext ∈ ran(projX dx X)`, and
`projX dx X * fpOp G E fNext = eps • GNext` (`0 ≤ eps`), both the Fokker–Planck residual
(`\eqref{eq:residual_bound}`) and the equilibrium distance (`\eqref{eq:distance_bound}`) satisfy
the stated `Θ`-amplified `O(ε + κ_h)` bounds. -/
theorem ap_residual_and_distance_bounds {r : ℕ} (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    {X : Matrix (Fin G.Nx) (Fin r) ℝ} (hX : IsXOrthonormal (gridStepX G) X)
    (hReg : SmallFluctRegime G E) {eps : ℝ} (heps : 0 ≤ eps)
    {fNext GNext : Matrix (Fin G.Nx) (Fin G.Nv) ℝ}
    (hf : projX (gridStepX G) X * fNext = fNext)
    (hprojEq : projX (gridStepX G) X * fpOp G E fNext = eps • GNext) :
    normXV (gridStepX G) (gridStepV G) (fpOp G E fNext) ≤
        apAmpFactor G E *
          (eps * normXV (gridStepX G) (gridStepV G) GNext +
            fluctuationBoundConst G E * maxwellianNodalMax G E * Real.sqrt (velLength G) *
              normX (gridStepX G) (densityVec (gridStepV G) fNext)) ∧
      normXV (gridStepX G) (gridStepV G) (microMacroFluct G E fNext) ≤
        (maxwellianNodalMax G E / coercivityConst G E) * apAmpFactor G E *
          (eps * normXV (gridStepX G) (gridStepV G) GNext +
            fluctuationBoundConst G E * maxwellianNodalMax G E * Real.sqrt (velLength G) *
              normX (gridStepX G) (densityVec (gridStepV G) fNext)) := by
  have hκ := fluctuationBoundConst_nonneg G E
  have hMmax := maxwellianNodalMax_pos G E
  have hγ := coercivityConst_pos G E
  have hgap : 0 < coercivityConst G E - fluctuationBoundConst G E * maxwellianNodalMax G E :=
    sub_pos.mpr ((smallFluctRegime_def G E).mp hReg)
  set R : ℝ :=
    eps * normXV (gridStepX G) (gridStepV G) GNext +
      fluctuationBoundConst G E * maxwellianNodalMax G E * Real.sqrt (velLength G) *
        normX (gridStepX G) (densityVec (gridStepV G) fNext)
  have hdist :
      normXV (gridStepX G) (gridStepV G) (microMacroFluct G E fNext) ≤
        (maxwellianNodalMax G E / coercivityConst G E) * apAmpFactor G E * R := by
    calc normXV (gridStepX G) (gridStepV G) (microMacroFluct G E fNext)
        ≤ maxwellianNodalMax G E * normXV (gridStepX G) (gridStepV G)
            (relativeFluct G E (microMacroFluct G E fNext)) :=
          normXV_le_maxwellianNodalMax_mul_relativeFluct G E _
      _ ≤ maxwellianNodalMax G E * ((apAmpFactor G E / coercivityConst G E) * R) :=
          mul_le_mul_of_nonneg_left
            (normXV_relativeFluct_le G E hX hReg heps hf hprojEq) hMmax.le
      _ = (maxwellianNodalMax G E / coercivityConst G E) * apAmpFactor G E * R := by ring
  refine ⟨?_, hdist⟩
  have hcoeff :
      1 + fluctuationBoundConst G E *
          ((maxwellianNodalMax G E / coercivityConst G E) * apAmpFactor G E) =
        apAmpFactor G E := by
    rw [apAmpFactor_def]
    field_simp [hγ.ne', hgap.ne']
    ring
  calc normXV (gridStepX G) (gridStepV G) (fpOp G E fNext)
      ≤ eps * normXV (gridStepX G) (gridStepV G) GNext +
          fluctuationBoundConst G E *
            (maxwellianNodalMax G E * Real.sqrt (velLength G) *
                normX (gridStepX G) (densityVec (gridStepV G) fNext) +
              normXV (gridStepX G) (gridStepV G) (microMacroFluct G E fNext)) :=
        fpOp_normXV_le_of_proj G E hX heps hf hprojEq
    _ = R + fluctuationBoundConst G E *
          normXV (gridStepX G) (gridStepV G) (microMacroFluct G E fNext) := by dsimp [R]; ring
    _ ≤ R + fluctuationBoundConst G E *
          ((maxwellianNodalMax G E / coercivityConst G E) * apAmpFactor G E * R) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hdist hκ)
    _ = (1 + fluctuationBoundConst G E *
          ((maxwellianNodalMax G E / coercivityConst G E) * apAmpFactor G E)) * R := by ring
    _ = apAmpFactor G E * R := by rw [hcoeff]

/-- For a spatially constant electric field, `SmallFluctRegime G E` holds unconditionally
(Section 5.3 remark). -/
theorem smallFluctRegime_of_const_field (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    {E₀ : ℝ} (hE : ∀ p, E p = E₀) : SmallFluctRegime G E := by
  rw [smallFluctRegime_def, fluctuationBoundConst_eq_zero_of_const_field G E hE, zero_mul]
  exact coercivityConst_pos G E

/-- For a spatially constant electric field, `apAmpFactor G E = 1` (Section 5.3 remark). -/
theorem apAmpFactor_eq_one_of_const_field (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    {E₀ : ℝ} (hE : ∀ p, E p = E₀) : apAmpFactor G E = 1 := by
  rw [apAmpFactor_def, fluctuationBoundConst_eq_zero_of_const_field G E hE, zero_mul, sub_zero,
    div_self (coercivityConst_pos G E).ne']

/-- **Strong AP property for spatially constant electric fields** (Section 5.3 remark,
lines 772–774): when `E p = E₀` for all `p`, the spatial fluctuation term vanishes and both the
Fokker–Planck residual and equilibrium distance are `O(ε)`. -/
theorem ap_strong_of_const_field {r : ℕ} (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    {E₀ : ℝ} (hE : ∀ p, E p = E₀)
    {X : Matrix (Fin G.Nx) (Fin r) ℝ} (hX : IsXOrthonormal (gridStepX G) X)
    {eps : ℝ} (heps : 0 ≤ eps) {fNext GNext : Matrix (Fin G.Nx) (Fin G.Nv) ℝ}
    (hf : projX (gridStepX G) X * fNext = fNext)
    (hprojEq : projX (gridStepX G) X * fpOp G E fNext = eps • GNext) :
    normXV (gridStepX G) (gridStepV G) (fpOp G E fNext) ≤
        eps * normXV (gridStepX G) (gridStepV G) GNext ∧
      normXV (gridStepX G) (gridStepV G) (microMacroFluct G E fNext) ≤
        (maxwellianNodalMax G E / coercivityConst G E) *
          (eps * normXV (gridStepX G) (gridStepV G) GNext) := by
  have h := ap_residual_and_distance_bounds G E hX (smallFluctRegime_of_const_field G E hE)
    heps hf hprojEq
  simpa only [apAmpFactor_eq_one_of_const_field G E hE,
    fluctuationBoundConst_eq_zero_of_const_field G E hE,
    one_mul, mul_one, zero_mul, add_zero] using h

end MainAP

/-! ### 2. Discrete `L¹` Norms and Error Metrics (Section 6) -/

section DiscreteL1Metrics

/-- Total length `L_x = xMax - xMin` of the spatial domain. -/
def spaceLength (G : PhaseGrid1D1V) : ℝ := G.xMax - G.xMin

theorem spaceLength_def (G : PhaseGrid1D1V) : spaceLength G = G.xMax - G.xMin := by
  rw [spaceLength]

/-- Positivity of the spatial domain length `spaceLength G`. -/
theorem spaceLength_pos (G : PhaseGrid1D1V) : 0 < spaceLength G := by
  rw [spaceLength_def]; exact sub_pos.mpr G.hx

/-- Identity `spaceLength G = G.Nx * gridStepX G`. -/
theorem spaceLength_eq_nx_mul_dx (G : PhaseGrid1D1V) :
    spaceLength G = (G.Nx : ℝ) * gridStepX G := by
  rw [spaceLength_def, gridStepX_def]
  have hNx : (G.Nx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := G.hNx; omega)
  field_simp [hNx]

section L1Norms

variable {Nx Nv : ℕ}

/-- Discrete `L¹_v` norm `‖u‖_{L¹_v} = ∑ q, |u_q| Δv` in velocity at fixed `x` (Section 6). -/
def normL1V (dv : ℝ) (u : Fin Nv → ℝ) : ℝ := ∑ q : Fin Nv, |u q| * dv

theorem normL1V_def (dv : ℝ) (u : Fin Nv → ℝ) : normL1V dv u = ∑ q : Fin Nv, |u q| * dv := by
  rw [normL1V]

/-- Nonnegativity of `normL1V dv u` for `0 ≤ dv`. -/
theorem normL1V_nonneg {dv : ℝ} (hdv : 0 ≤ dv) (u : Fin Nv → ℝ) : 0 ≤ normL1V dv u := by
  rw [normL1V_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) hdv

/-- Scalar homogeneity `normL1V dv (c • u) = |c| * normL1V dv u`. -/
theorem normL1V_smul (dv c : ℝ) (u : Fin Nv → ℝ) : normL1V dv (c • u) = |c| * normL1V dv u := by
  rw [normL1V_def, normL1V_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]

/-- Triangle inequality for `normL1V` when `0 ≤ dv`. -/
theorem normL1V_add_le {dv : ℝ} (hdv : 0 ≤ dv) (u w : Fin Nv → ℝ) :
    normL1V dv (u + w) ≤ normL1V dv u + normL1V dv w := by
  rw [normL1V_def, normL1V_def, normL1V_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) hdv

/-- Discrete `L¹_{x,v}` norm `‖F‖_{L¹_{x,v}} = ∑ p, ∑ q, |F_{p,q}| Δx Δv` in phase space
(Section 6). -/
def normL1XV (dx dv : ℝ) (F : Matrix (Fin Nx) (Fin Nv) ℝ) : ℝ :=
  ∑ p : Fin Nx, ∑ q : Fin Nv, |F p q| * dx * dv

theorem normL1XV_def (dx dv : ℝ) (F : Matrix (Fin Nx) (Fin Nv) ℝ) :
    normL1XV dx dv F = ∑ p : Fin Nx, ∑ q : Fin Nv, |F p q| * dx * dv := by
  rw [normL1XV]

/-- Nonnegativity of `normL1XV dx dv F` for `0 ≤ dx` and `0 ≤ dv`. -/
theorem normL1XV_nonneg {dx dv : ℝ} (hdx : 0 ≤ dx) (hdv : 0 ≤ dv)
    (F : Matrix (Fin Nx) (Fin Nv) ℝ) : 0 ≤ normL1XV dx dv F := by
  rw [normL1XV_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (mul_nonneg (abs_nonneg _) hdx) hdv

/-- Fubini expansion `normL1XV dx dv F = ∑ p, normL1V dv (F p) * dx`. -/
theorem normL1XV_eq_sum_normL1V (dx dv : ℝ) (F : Matrix (Fin Nx) (Fin Nv) ℝ) :
    normL1XV dx dv F = ∑ p : Fin Nx, normL1V dv (F p) * dx := by
  rw [normL1XV_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [normL1V_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- Scalar homogeneity `normL1XV dx dv (c • F) = |c| * normL1XV dx dv F`. -/
theorem normL1XV_smul (dx dv c : ℝ) (F : Matrix (Fin Nx) (Fin Nv) ℝ) :
    normL1XV dx dv (c • F) = |c| * normL1XV dx dv F := by
  rw [normL1XV_eq_sum_normL1V, normL1XV_eq_sum_normL1V, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [show (c • F) p = c • F p from rfl, normL1V_smul]; ring

/-- Triangle inequality for `normL1XV` when `0 ≤ dx` and `0 ≤ dv`. -/
theorem normL1XV_add_le {dx dv : ℝ} (hdx : 0 ≤ dx) (hdv : 0 ≤ dv)
    (F G : Matrix (Fin Nx) (Fin Nv) ℝ) :
    normL1XV dx dv (F + G) ≤ normL1XV dx dv F + normL1XV dx dv G := by
  rw [normL1XV_eq_sum_normL1V, normL1XV_eq_sum_normL1V, normL1XV_eq_sum_normL1V,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (normL1V_add_le hdv (F p) (G p)) hdx

/-- Successive time-step discretization error
`ℰ_{Δt_k}(T) = ‖f^{Δt_k}(T) - f^{Δt_{k+1}}(T)‖_{L¹_{x,v}}`
(`\eqref{eq:dt_error_successive}`). -/
def timeDiscErrorL1 (dx dv : ℝ) (fCoarse fFine : Matrix (Fin Nx) (Fin Nv) ℝ) : ℝ :=
  normL1XV dx dv (fCoarse - fFine)

theorem timeDiscErrorL1_def (dx dv : ℝ) (fCoarse fFine : Matrix (Fin Nx) (Fin Nv) ℝ) :
    timeDiscErrorL1 dx dv fCoarse fFine = normL1XV dx dv (fCoarse - fFine) := by
  rw [timeDiscErrorL1]

/-- Nonnegativity of `timeDiscErrorL1` for `0 ≤ dx` and `0 ≤ dv`. -/
theorem timeDiscErrorL1_nonneg {dx dv : ℝ} (hdx : 0 ≤ dx) (hdv : 0 ≤ dv)
    (fCoarse fFine : Matrix (Fin Nx) (Fin Nv) ℝ) : 0 ≤ timeDiscErrorL1 dx dv fCoarse fFine := by
  rw [timeDiscErrorL1_def]
  exact normL1XV_nonneg hdx hdv _

/-- Triangle inequality for successive time-step errors `timeDiscErrorL1`. -/
theorem timeDiscErrorL1_triangle {dx dv : ℝ} (hdx : 0 ≤ dx) (hdv : 0 ≤ dv)
    (f1 f2 f3 : Matrix (Fin Nx) (Fin Nv) ℝ) :
    timeDiscErrorL1 dx dv f1 f3 ≤ timeDiscErrorL1 dx dv f1 f2 + timeDiscErrorL1 dx dv f2 f3 := by
  rw [timeDiscErrorL1_def, timeDiscErrorL1_def, timeDiscErrorL1_def,
    show f1 - f3 = (f1 - f2) + (f2 - f3) by abel]
  exact normL1XV_add_le hdx hdv _ _

end L1Norms

/-- Cauchy–Schwarz comparison between discrete `L¹_v` and `L²_v` velocity norms:
`‖u‖_{L¹_v} ≤ √(L_v) ‖u‖_v^h`. -/
theorem normL1V_le (G : PhaseGrid1D1V) (u : Fin G.Nv → ℝ) :
    normL1V (gridStepV G) u ≤ Real.sqrt (velLength G) * normV (gridStepV G) u := by
  have hdv := dv_pos G
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin G.Nv))
    (fun q ↦ |u q| * Real.sqrt (gridStepV G)) (fun _ ↦ Real.sqrt (gridStepV G))
  have hlhs :
      (∑ q : Fin G.Nv, (|u q| * Real.sqrt (gridStepV G)) * Real.sqrt (gridStepV G)) =
        normL1V (gridStepV G) u := by
    rw [normL1V_def]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [mul_assoc, Real.mul_self_sqrt hdv.le]
  have hrhs1 :
      (∑ q : Fin G.Nv, (|u q| * Real.sqrt (gridStepV G)) ^ 2) = normSqV (gridStepV G) u := by
    rw [normSqV_eq_innerV, innerV_apply]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [mul_pow, sq_abs, Real.sq_sqrt hdv.le]; ring
  have hrhs2 : (∑ _q : Fin G.Nv, Real.sqrt (gridStepV G) ^ 2) = velLength G := by
    rw [velLength_eq_nv_mul_dv]; simp [Real.sq_sqrt hdv.le]
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hsq :
      normL1V (gridStepV G) u ^ 2 ≤ (Real.sqrt (velLength G) * normV (gridStepV G) u) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (velLength_pos G).le, normV_sq hdv.le]; linarith
  exact (sq_le_sq₀ (normL1V_nonneg hdv.le u)
    (mul_nonneg (Real.sqrt_nonneg _) (normV_nonneg _ _))).mp hsq

/-- Cauchy–Schwarz comparison between discrete `L¹_{x,v}` and `L²_{x,v}` phase-space norms:
`‖F‖_{L¹_{x,v}} ≤ √(L_x L_v) ‖F‖_{xv}^h`. -/
theorem normL1XV_le (G : PhaseGrid1D1V) (F : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) :
    normL1XV (gridStepX G) (gridStepV G) F ≤
      Real.sqrt (spaceLength G * velLength G) * normXV (gridStepX G) (gridStepV G) F := by
  have hdx := dx_pos G
  have hdv := dv_pos G
  have hd : 0 ≤ gridStepX G * gridStepV G := mul_nonneg hdx.le hdv.le
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin G.Nx × Fin G.Nv))
    (fun pq ↦ |F pq.1 pq.2| * Real.sqrt (gridStepX G * gridStepV G))
    (fun _ ↦ Real.sqrt (gridStepX G * gridStepV G))
  have hlhs :
      (∑ pq : Fin G.Nx × Fin G.Nv,
          (|F pq.1 pq.2| * Real.sqrt (gridStepX G * gridStepV G)) *
            Real.sqrt (gridStepX G * gridStepV G)) = normL1XV (gridStepX G) (gridStepV G) F := by
    rw [Fintype.sum_prod_type, normL1XV_def]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
      rw [mul_assoc, Real.mul_self_sqrt hd]; ring
  have hrhs1 :
      (∑ pq : Fin G.Nx × Fin G.Nv,
          (|F pq.1 pq.2| * Real.sqrt (gridStepX G * gridStepV G)) ^ 2) =
        normSqXV (gridStepX G) (gridStepV G) F := by
    rw [Fintype.sum_prod_type, normSqXV_eq_innerXV, innerXV_apply]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
      rw [mul_pow, sq_abs, Real.sq_sqrt hd]; ring
  have hrhs2 :
      (∑ _pq : Fin G.Nx × Fin G.Nv, Real.sqrt (gridStepX G * gridStepV G) ^ 2) =
        spaceLength G * velLength G := by
    rw [spaceLength_eq_nx_mul_dx, velLength_eq_nv_mul_dv]
    simp only [Real.sq_sqrt hd, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]; ring
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hsq :
      normL1XV (gridStepX G) (gridStepV G) F ^ 2 ≤
        (Real.sqrt (spaceLength G * velLength G) * normXV (gridStepX G) (gridStepV G) F) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (spaceLength_pos G).le (velLength_pos G).le),
      normXV_sq hdx.le hdv.le]; linarith
  exact (sq_le_sq₀ (normL1XV_nonneg hdx.le hdv.le F)
    (mul_nonneg (Real.sqrt_nonneg _) (normXV_nonneg _ _ _))).mp hsq

/-- Global discrete `L¹_{x,v}` asymptotic-preserving error
`ℰ_{AP} = ‖f - ρ M‖_{L¹_{x,v}}` (`\eqref{eq:AP_error_global}`). -/
noncomputable def apErrorGlobalL1 (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (f : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) : ℝ :=
  normL1XV (gridStepX G) (gridStepV G) (microMacroFluct G E f)

theorem apErrorGlobalL1_def (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (f : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) :
    apErrorGlobalL1 G E f = normL1XV (gridStepX G) (gridStepV G) (microMacroFluct G E f) := by
  rw [apErrorGlobalL1]

/-- Nonnegativity of `apErrorGlobalL1 G E f`. -/
theorem apErrorGlobalL1_nonneg (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (f : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) : 0 ≤ apErrorGlobalL1 G E f := by
  rw [apErrorGlobalL1_def]
  exact normL1XV_nonneg (dx_pos G).le (dv_pos G).le _

/-- Pointwise discrete `L¹_v` asymptotic-preserving error at spatial cell `p` (Section 6.2). -/
noncomputable def apErrorPointwiseL1 (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (f : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) (p : Fin G.Nx) : ℝ :=
  normL1V (gridStepV G) (microMacroFluct G E f p)

theorem apErrorPointwiseL1_def (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (f : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) (p : Fin G.Nx) :
    apErrorPointwiseL1 G E f p = normL1V (gridStepV G) (microMacroFluct G E f p) := by
  rw [apErrorPointwiseL1]

/-- Nonnegativity of `apErrorPointwiseL1 G E f p`. -/
theorem apErrorPointwiseL1_nonneg (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (f : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) (p : Fin G.Nx) : 0 ≤ apErrorPointwiseL1 G E f p := by
  rw [apErrorPointwiseL1_def]
  exact normL1V_nonneg (dv_pos G).le _

/-- Spatial quadrature identity `ℰ_{AP} = ∑ p, ℰ_{AP}(x_p) Δx`. -/
theorem apErrorGlobalL1_eq_sum_apErrorPointwiseL1 (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (f : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) :
    apErrorGlobalL1 G E f = ∑ p : Fin G.Nx, apErrorPointwiseL1 G E f p * gridStepX G := by
  rw [apErrorGlobalL1_def, normL1XV_eq_sum_normL1V]
  simp_rw [apErrorPointwiseL1_def]

/-- Direct control of the numerical `L¹_{x,v}` AP error metric `apErrorGlobalL1` by the
theoretical `O(ε + κ_h)` bound from . -/
theorem apErrorGlobalL1_le_of_ap_bound {r : ℕ} (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    {X : Matrix (Fin G.Nx) (Fin r) ℝ} (hX : IsXOrthonormal (gridStepX G) X)
    (hReg : SmallFluctRegime G E) {eps : ℝ} (heps : 0 ≤ eps)
    {fNext GNext : Matrix (Fin G.Nx) (Fin G.Nv) ℝ}
    (hf : projX (gridStepX G) X * fNext = fNext)
    (hprojEq : projX (gridStepX G) X * fpOp G E fNext = eps • GNext) :
    apErrorGlobalL1 G E fNext ≤
      Real.sqrt (spaceLength G * velLength G) *
        ((maxwellianNodalMax G E / coercivityConst G E) * apAmpFactor G E *
          (eps * normXV (gridStepX G) (gridStepV G) GNext +
            fluctuationBoundConst G E * maxwellianNodalMax G E * Real.sqrt (velLength G) *
              normX (gridStepX G) (densityVec (gridStepV G) fNext))) := by
  rw [apErrorGlobalL1_def]
  exact (normL1XV_le G _).trans (mul_le_mul_of_nonneg_left
    (ap_residual_and_distance_bounds G E hX hReg heps hf hprojEq).2 (Real.sqrt_nonneg _))

end DiscreteL1Metrics

/-! ### 3. Continuous Initial Data and Neutrality Conditions (Sections 6.1–6.3) -/

section NumericalInitialData

private lemma integral_exp_cos_period_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (Real.cos θ) = 2 * Real.pi * Real.besselI 0 1 := by
  have hint : Continuous (fun θ : ℝ ↦ Real.exp (Real.cos θ)) := by fun_prop
  have hsplit :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (Real.cos θ) =
        (∫ θ in (0 : ℝ)..Real.pi, Real.exp (Real.cos θ)) +
          (∫ θ in Real.pi..(2 * Real.pi), Real.exp (Real.cos θ)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint.intervalIntegrable 0 Real.pi)
      (hint.intervalIntegrable Real.pi (2 * Real.pi))).symm
  have hshift :
      ∫ θ in Real.pi..(2 * Real.pi), Real.exp (Real.cos θ) =
        ∫ θ in (-Real.pi)..0, Real.exp (Real.cos θ) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun θ : ℝ ↦ Real.exp (Real.cos θ)) (a := -Real.pi) (b := 0) (2 * Real.pi)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun θ _ ↦ by rw [Real.cos_add_two_pi]
  have hcomb :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (Real.cos θ) =
        ∫ θ in (-Real.pi)..Real.pi, Real.exp (Real.cos θ) := by
    rw [hsplit, hshift, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hint.intervalIntegrable (-Real.pi) 0) (hint.intervalIntegrable 0 Real.pi)
  have hbess := Real.integral_exp_mul_cos_mul_cos 1 0
  simp only [one_mul, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hbess
  exact hcomb.trans hbess

/-! #### Section 6.1: Convergence and AP Tests -/

/-- Initial density `ρ⁰(x) = √(2π) (2 + cos(2π x))` for Section 6.1. -/
noncomputable def rho0Sec61 (x : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi) * (2 + Real.cos (2 * Real.pi * x))

theorem rho0Sec61_def (x : ℝ) :
    rho0Sec61 x = Real.sqrt (2 * Real.pi) * (2 + Real.cos (2 * Real.pi * x)) := by rw [rho0Sec61]

/-- Strict positivity `0 < rho0Sec61 x`. -/
theorem rho0Sec61_pos (x : ℝ) : 0 < rho0Sec61 x := by
  rw [rho0Sec61_def]
  have hcos := Real.neg_one_le_cos (2 * Real.pi * x)
  have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  linarith [mul_pos hsq (by linarith : (0 : ℝ) < 2 + Real.cos (2 * Real.pi * x))]

/-- Background charge `η(x) = (2 √(2π) / I₀(1)) exp(cos(2π x))` for Section 6.1. -/
noncomputable def etaSec61 (x : ℝ) : ℝ :=
  (2 * Real.sqrt (2 * Real.pi) / Real.besselI 0 1) * Real.exp (Real.cos (2 * Real.pi * x))

theorem etaSec61_def (x : ℝ) :
    etaSec61 x =
      (2 * Real.sqrt (2 * Real.pi) / Real.besselI 0 1) *
        Real.exp (Real.cos (2 * Real.pi * x)) := by rw [etaSec61]

/-- Strict positivity `0 < etaSec61 x`. -/
theorem etaSec61_pos (x : ℝ) : 0 < etaSec61 x := by
  rw [etaSec61_def]
  have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hI0 := Real.besselI_zero_left_pos 1
  positivity

/-- Non-equilibrium initial distribution `f_{neq}^0(x, v)` for Section 6.1 first-order tests. -/
noncomputable def fNeq0Sec61 (x v : ℝ) : ℝ :=
  (rho0Sec61 x / Real.sqrt (2 * Real.pi)) * Real.exp (-((v - 3 / 2) ^ 2 / 2))

theorem fNeq0Sec61_def (x v : ℝ) :
    fNeq0Sec61 x v =
      (rho0Sec61 x / Real.sqrt (2 * Real.pi)) * Real.exp (-((v - 3 / 2) ^ 2 / 2)) := by
  rw [fNeq0Sec61]

/-- Strict positivity `0 < fNeq0Sec61 x v`. -/
theorem fNeq0Sec61_pos (x v : ℝ) : 0 < fNeq0Sec61 x v := by
  rw [fNeq0Sec61_def]
  have hrho := rho0Sec61_pos x
  have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- Equilibrium initial distribution `f_{eq}^0(x, v)` for Section 6.1 second-order tests. -/
noncomputable def fEq0Sec61 (E0 : ℝ → ℝ) (x v : ℝ) : ℝ :=
  (rho0Sec61 x / Real.sqrt (2 * Real.pi)) * Real.exp (-((v - E0 x) ^ 2 / 2))

theorem fEq0Sec61_def (E0 : ℝ → ℝ) (x v : ℝ) :
    fEq0Sec61 E0 x v =
      (rho0Sec61 x / Real.sqrt (2 * Real.pi)) * Real.exp (-((v - E0 x) ^ 2 / 2)) := by
  rw [fEq0Sec61]

/-- Strict positivity `0 < fEq0Sec61 E0 x v`. -/
theorem fEq0Sec61_pos (E0 : ℝ → ℝ) (x v : ℝ) : 0 < fEq0Sec61 E0 x v := by
  rw [fEq0Sec61_def]
  have hrho := rho0Sec61_pos x
  have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- Exact integral of `rho0Sec61` on `[0, 1]`: `∫_0^1 ρ⁰(x) dx = 2 √(2π)`. -/
theorem integral_rho0Sec61 : ∫ x in (0 : ℝ)..1, rho0Sec61 x = 2 * Real.sqrt (2 * Real.pi) := by
  simp_rw [rho0Sec61_def]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.cos (2 * Real.pi * x)).intervalIntegrable _ _),
    intervalIntegral.integral_const]
  have hcos : ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left (fun θ ↦ Real.cos θ) (by positivity),
      mul_zero, mul_one, integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self, smul_zero]
  rw [hcos, sub_zero, one_smul, add_zero, mul_comm]

/-- Exact integral of `etaSec61` on `[0, 1]`: `∫_0^1 η(x) dx = 2 √(2π)`. -/
theorem integral_etaSec61 : ∫ x in (0 : ℝ)..1, etaSec61 x = 2 * Real.sqrt (2 * Real.pi) := by
  simp_rw [etaSec61_def]
  rw [intervalIntegral.integral_const_mul]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦ Real.exp (Real.cos θ)) (a := 0) (b := 1) h2pi
  rw [mul_zero, mul_one, integral_exp_cos_period_two_pi, smul_eq_mul,
    inv_mul_cancel_left₀ h2pi] at hcomp
  rw [hcomp, div_mul_cancel₀ _ (Real.besselI_zero_left_pos 1).ne']

/-- **Section 6.1 global neutrality**: `∫_0^1 (ρ⁰(x) - η(x)) dx = 0`. -/
theorem integral_neutrality_sec61 : ∫ x in (0 : ℝ)..1, (rho0Sec61 x - etaSec61 x) = 0 := by
  have hrho : IntervalIntegrable rho0Sec61 MeasureTheory.volume 0 1 :=
    (by rw [show rho0Sec61 = _ from funext rho0Sec61_def]; fun_prop :
      Continuous rho0Sec61).intervalIntegrable _ _
  have heta : IntervalIntegrable etaSec61 MeasureTheory.volume 0 1 :=
    (by rw [show etaSec61 = _ from funext etaSec61_def]; fun_prop :
      Continuous etaSec61).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hrho heta, integral_rho0Sec61, integral_etaSec61, sub_self]

/-! #### Section 6.2: Mixed Regime -/

/-- Spatially varying Knudsen number `ε(x)` for the Section 6.2 mixed-regime test (`ε₀ = 10⁻³`). -/
noncomputable def epsMixedRegime (x : ℝ) : ℝ :=
  if x ≤ 3 / 10 then
    (1 : ℝ) / 1000 + (Real.tanh (5 - 10 * x) + Real.tanh (5 + 10 * x)) / 2
  else (1 : ℝ) / 1000

theorem epsMixedRegime_def (x : ℝ) :
    epsMixedRegime x =
      if x ≤ 3 / 10 then
        (1 : ℝ) / 1000 + (Real.tanh (5 - 10 * x) + Real.tanh (5 + 10 * x)) / 2
      else (1 : ℝ) / 1000 := by rw [epsMixedRegime]

/-- Strict positivity `0 < epsMixedRegime x` for all `x : ℝ`. -/
theorem epsMixedRegime_pos (x : ℝ) : 0 < epsMixedRegime x := by
  rw [epsMixedRegime_def]
  split_ifs
  · have hsum :
        Real.tanh (5 - 10 * x) + Real.tanh (5 + 10 * x) =
          Real.sinh 10 / (Real.cosh (5 - 10 * x) * Real.cosh (5 + 10 * x)) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
        show Real.sinh 10 = Real.sinh (5 - 10 * x) * Real.cosh (5 + 10 * x) +
          Real.cosh (5 - 10 * x) * Real.sinh (5 + 10 * x) by rw [← Real.sinh_add]; ring_nf]
      field_simp [(Real.cosh_pos _).ne', (Real.cosh_pos _).ne']
    have hpos : 0 < Real.tanh (5 - 10 * x) + Real.tanh (5 + 10 * x) := by
      rw [hsum]
      have h10 : 0 < Real.sinh 10 := by
        rw [Real.sinh_eq]
        have hlt : Real.exp (-10 : ℝ) < Real.exp 10 := Real.exp_lt_exp.mpr (by norm_num)
        linarith
      exact div_pos h10 (mul_pos (Real.cosh_pos _) (Real.cosh_pos _))
    linarith
  · norm_num

/-- Initial density `ρ⁰(x) = (√(2π) / 6) (2 + sin(π x))` for Section 6.2. -/
noncomputable def rho0Sec62 (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) / 6) * (2 + Real.sin (Real.pi * x))

theorem rho0Sec62_def (x : ℝ) :
    rho0Sec62 x = (Real.sqrt (2 * Real.pi) / 6) * (2 + Real.sin (Real.pi * x)) := by rw [rho0Sec62]

/-- Strict positivity `0 < rho0Sec62 x`. -/
theorem rho0Sec62_pos (x : ℝ) : 0 < rho0Sec62 x := by
  rw [rho0Sec62_def]
  have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsin := Real.neg_one_le_sin (Real.pi * x)
  exact mul_pos (div_pos hsq (by norm_num)) (by linarith)

/-- Background charge `η(x) = C_η exp(cos(π x))` for Section 6.2. -/
noncomputable def etaSec62 (C_eta x : ℝ) : ℝ := C_eta * Real.exp (Real.cos (Real.pi * x))

theorem etaSec62_def (C_eta x : ℝ) :
    etaSec62 C_eta x = C_eta * Real.exp (Real.cos (Real.pi * x)) := by rw [etaSec62]

/-- Strict positivity `0 < etaSec62 C_eta x` when `0 < C_eta`. -/
theorem etaSec62_pos {C_eta : ℝ} (hC : 0 < C_eta) (x : ℝ) : 0 < etaSec62 C_eta x := by
  rw [etaSec62_def]; positivity

/-- Initial equilibrium distribution `f⁰(x, v)` for Section 6.2. -/
noncomputable def f0Sec62 (E0 : ℝ → ℝ) (x v : ℝ) : ℝ :=
  (rho0Sec62 x / Real.sqrt (2 * Real.pi)) * Real.exp (-((v - E0 x) ^ 2 / 2))

theorem f0Sec62_def (E0 : ℝ → ℝ) (x v : ℝ) :
    f0Sec62 E0 x v =
      (rho0Sec62 x / Real.sqrt (2 * Real.pi)) * Real.exp (-((v - E0 x) ^ 2 / 2)) := by rw [f0Sec62]

/-- Strict positivity `0 < f0Sec62 E0 x v`. -/
theorem f0Sec62_pos (E0 : ℝ → ℝ) (x v : ℝ) : 0 < f0Sec62 E0 x v := by
  rw [f0Sec62_def]
  have hrho := rho0Sec62_pos x
  have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- Exact integral of `rho0Sec62` on `[-1, 1]`: `∫_{-1}^1 ρ⁰(x) dx = (2 / 3) √(2π)`. -/
theorem integral_rho0Sec62 :
    ∫ x in (-1 : ℝ)..1, rho0Sec62 x = (2 / 3 : ℝ) * Real.sqrt (2 * Real.pi) := by
  simp_rw [rho0Sec62_def]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.sin (Real.pi * x)).intervalIntegrable _ _),
    intervalIntegral.integral_const]
  have hsin : ∫ x in (-1 : ℝ)..1, Real.sin (Real.pi * x) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left (fun θ ↦ Real.sin θ) Real.pi_ne_zero,
      mul_neg_one, mul_one, integral_sin, Real.cos_neg, sub_self, smul_zero]
  rw [hsin, add_zero, smul_eq_mul]; ring

/-- Exact integral of `etaSec62 C_eta` on `[-1, 1]`: `∫_{-1}^1 η(x) dx = 2 C_η I₀(1)`. -/
theorem integral_etaSec62 (C_eta : ℝ) :
    ∫ x in (-1 : ℝ)..1, etaSec62 C_eta x = 2 * C_eta * Real.besselI 0 1 := by
  simp_rw [etaSec62_def]
  rw [intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦ Real.exp (Real.cos θ)) (a := -1) (b := 1) Real.pi_ne_zero
  have hbess := Real.integral_exp_mul_cos_mul_cos 1 0
  simp only [one_mul, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hbess
  rw [mul_neg_one, mul_one, hbess, smul_eq_mul] at hcomp
  have hcomp' : ∫ x in (-1 : ℝ)..1, Real.exp (Real.cos (Real.pi * x)) = 2 * Real.besselI 0 1 := by
    rw [hcomp]
    field_simp [Real.pi_ne_zero]
  rw [hcomp']
  ring

/-- Characterization of the Section 6.2 neutrality constant:
`∫_{-1}^1 (η(x) - ρ⁰(x)) dx = 0 ↔ C_η = √(2π) / (3 I₀(1))`. -/
theorem neutrality_iff_sec62 (C_eta : ℝ) :
    ∫ x in (-1 : ℝ)..1, (etaSec62 C_eta x - rho0Sec62 x) = 0 ↔
      C_eta = Real.sqrt (2 * Real.pi) / (3 * Real.besselI 0 1) := by
  have heta : IntervalIntegrable (etaSec62 C_eta) MeasureTheory.volume (-1) 1 :=
    (by rw [show etaSec62 C_eta = _ from funext (etaSec62_def C_eta)]; fun_prop :
      Continuous (etaSec62 C_eta)).intervalIntegrable _ _
  have hrho : IntervalIntegrable rho0Sec62 MeasureTheory.volume (-1) 1 :=
    (by rw [show rho0Sec62 = _ from funext rho0Sec62_def]; fun_prop :
      Continuous rho0Sec62).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub heta hrho, integral_etaSec62, integral_rho0Sec62, sub_eq_zero]
  have hI0 : Real.besselI 0 1 ≠ 0 := (Real.besselI_zero_left_pos 1).ne'
  constructor
  · intro h; field_simp [hI0]; linarith
  · intro h; rw [h]; field_simp [hI0]

/-- **Section 6.2 neutrality constant existence**: there exists `C_η > 0` such that
`∫_{-1}^1 (η(x) - ρ⁰(x)) dx = 0`. -/
theorem exists_neutrality_const_sec62 :
    ∃ C_eta > 0, ∫ x in (-1 : ℝ)..1, (etaSec62 C_eta x - rho0Sec62 x) = 0 := by
  refine ⟨Real.sqrt (2 * Real.pi) / (3 * Real.besselI 0 1), ?_, (neutrality_iff_sec62 _).mpr rfl⟩
  have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hI0 := Real.besselI_zero_left_pos 1
  positivity

/-! #### Section 6.3: Bump-on-Tail Instability -/

/-- Cold beam temperature `T_{cold} = 5 × 10⁻³` for the Section 6.3 bump-on-tail benchmark. -/
noncomputable def tColdBumpOnTail : ℝ := 5 / 1000

theorem tColdBumpOnTail_def : tColdBumpOnTail = 5 / 1000 := by rw [tColdBumpOnTail]

/-- Strict positivity `0 < tColdBumpOnTail`. -/
theorem tColdBumpOnTail_pos : 0 < tColdBumpOnTail := by rw [tColdBumpOnTail_def]; norm_num

/-- Localized initial density `ρ⁰(x) = 0.3 + exp(-(x - 0.3)² / 0.01)` for Section 6.3. -/
noncomputable def rho0BumpOnTail (x : ℝ) : ℝ :=
  3 / 10 + Real.exp (-((x - 3 / 10) ^ 2 / (1 / 100)))

theorem rho0BumpOnTail_def (x : ℝ) :
    rho0BumpOnTail x = 3 / 10 + Real.exp (-((x - 3 / 10) ^ 2 / (1 / 100))) := by
  rw [rho0BumpOnTail]

/-- Strict positivity `0 < rho0BumpOnTail x`. -/
theorem rho0BumpOnTail_pos (x : ℝ) : 0 < rho0BumpOnTail x := by rw [rho0BumpOnTail_def]; positivity

/-- Localized background charge `η(x) = 0.3 + exp(-(x - 0.6)² / 0.01)` for Section 6.3. -/
noncomputable def etaBumpOnTail (x : ℝ) : ℝ :=
  3 / 10 + Real.exp (-((x - 6 / 10) ^ 2 / (1 / 100)))

theorem etaBumpOnTail_def (x : ℝ) :
    etaBumpOnTail x = 3 / 10 + Real.exp (-((x - 6 / 10) ^ 2 / (1 / 100))) := by
  rw [etaBumpOnTail]

/-- Strict positivity `0 < etaBumpOnTail x`. -/
theorem etaBumpOnTail_pos (x : ℝ) : 0 < etaBumpOnTail x := by rw [etaBumpOnTail_def]; positivity

/-- Initial bump-on-tail distribution `f⁰(x, v)` combining a thermal background and a cold
shifted beam (Section 6.3). -/
noncomputable def f0BumpOnTail (x v : ℝ) : ℝ :=
  (rho0BumpOnTail x / Real.sqrt (2 * Real.pi)) *
    (Real.exp (-(v ^ 2 / 2)) + Real.exp (-((v - 3 / 2) ^ 2 / (2 * tColdBumpOnTail))))

theorem f0BumpOnTail_def (x v : ℝ) :
    f0BumpOnTail x v =
      (rho0BumpOnTail x / Real.sqrt (2 * Real.pi)) *
        (Real.exp (-(v ^ 2 / 2)) + Real.exp (-((v - 3 / 2) ^ 2 / (2 * tColdBumpOnTail)))) := by
  rw [f0BumpOnTail]

/-- Strict positivity `0 < f0BumpOnTail x v`. -/
theorem f0BumpOnTail_pos (x v : ℝ) : 0 < f0BumpOnTail x v := by
  rw [f0BumpOnTail_def]
  have hrho := rho0BumpOnTail_pos x
  have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  positivity

end NumericalInitialData

/-! ### 4. Concrete Non-Degenerate Rank-2 Non-Constant-Field Non-Vacuity Witness -/

section Witness

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg] at h1
  have hexp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have h2 := mul_le_mul_of_nonneg_right h1 hexp.le
  rw [inv_mul_cancel₀ hexp.ne'] at h2
  linarith

private lemma exp_le_two_pow_of_le {x : ℝ} {n : ℕ} (hx : x ≤ (n : ℝ) / 2) :
    Real.exp x ≤ 2 ^ n := by
  calc Real.exp x ≤ Real.exp ((n : ℝ) * (1 / 2 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (1 / 2 : ℝ)) ^ n := Real.exp_nat_mul (1 / 2 : ℝ) n
    _ ≤ 2 ^ n := pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two n

private lemma inv_two_pow_le_exp_neg {x : ℝ} {n : ℕ} (hx : x ≤ (n : ℝ) / 2) :
    (2 ^ n : ℝ)⁻¹ ≤ Real.exp (-x) := by
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (exp_le_two_pow_of_le hx)

private lemma exp_sub_one_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) : |Real.exp x - 1| ≤ 2 * |x| := by
  have hlow : 1 - 2 * |x| ≤ Real.exp x := by
    linarith [Real.add_one_le_exp x, abs_nonneg x, neg_abs_le x]
  have hup_neg : 1 - |x| ≤ (Real.exp |x|)⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-|x|)]
  have hden : 0 < 1 - |x| := by linarith
  have hup : Real.exp x ≤ (1 - |x|)⁻¹ :=
    (Real.exp_le_exp.mpr (le_abs_self x)).trans
      ((inv_inv (Real.exp |x|)) ▸ inv_anti₀ hden (by simpa using hup_neg))
  have hinv_le : (1 - |x|)⁻¹ ≤ 1 + 2 * |x| := by
    rw [inv_le_iff_one_le_mul₀ hden]; nlinarith [abs_nonneg x]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma projX_mul_rank_factor {Nx Nv r : ℕ} {dx : ℝ} {X : Matrix (Fin Nx) (Fin r) ℝ}
    (hX : IsXOrthonormal dx X) (L : Matrix (Fin Nv) (Fin r) ℝ) :
    projX dx X * (X * Lᵀ) = X * Lᵀ := by
  rw [projX_def, Matrix.qOrthProj_def]
  have hgram : Xᵀ * (dx • (1 : Matrix (Fin Nx) (Fin Nx) ℝ)) * X = 1 :=
    (Matrix.isQOrthonormal_def _ _).mp ((isXOrthonormal_def dx X).mp hX)
  calc X * Xᵀ * (dx • (1 : Matrix (Fin Nx) (Fin Nx) ℝ)) * (X * Lᵀ)
      = X * (Xᵀ * (dx • (1 : Matrix (Fin Nx) (Fin Nx) ℝ)) * X) * Lᵀ := by
        simp only [Matrix.mul_assoc]
    _ = X * Lᵀ := by rw [hgram, Matrix.mul_one]

private lemma smallTestGrid_dx : gridStepX smallTestGrid = 1 / 4 := by
  rw [gridStepX_def]; change (1 - 0) / (4 : ℝ) = 1 / 4; norm_num

private lemma smallTestGrid_dv : gridStepV smallTestGrid = 3 := by
  rw [gridStepV_def]; change (6 - (-6 : ℝ)) / 4 = 3; norm_num

private lemma smallTestGrid_Lv : velLength smallTestGrid = 12 := by
  rw [velLength_def]; change (6 - (-6 : ℝ)) = 12; norm_num

private lemma smallTestGrid_vMin : smallTestGrid.vMin = -6 := rfl

private lemma smallTestGrid_Nx : smallTestGrid.Nx = 4 := rfl

private lemma smallTestGrid_Nv : smallTestGrid.Nv = 4 := rfl

private lemma smallTestGrid_gridV_abs (q : Fin smallTestGrid.Nv) :
    |gridV smallTestGrid q| ≤ 9 / 2 := by
  rw [gridV_apply, smallTestGrid_dv, smallTestGrid_vMin]
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
  have hq3 : (q : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp q.isLt
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma smallTestGrid_maxwellian_bounds {E : Fin smallTestGrid.Nx → ℝ}
    (hE : ∀ p, |E p| ≤ 1 / 100) :
    maxwellianNodalMax smallTestGrid E ≤ 3 ∧
      (2 ^ 21 : ℝ)⁻¹ / 12 ≤ maxwellianHalfMin smallTestGrid E := by
  have hM_le (p : Fin smallTestGrid.Nx) (q : Fin smallTestGrid.Nv) :
      discreteMaxwellian smallTestGrid E p q ≤ 8 / 3 := by
    rw [discreteMaxwellian_def]
    have hnum : Real.exp (-((gridV smallTestGrid q - E p) ^ 2) / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by norm_num))
    have hv1 : gridV smallTestGrid ⟨1, by decide⟩ = -(3 / 2 : ℝ) := by
      rw [gridV_apply, smallTestGrid_dv, smallTestGrid_vMin]
      change (-6 : ℝ) + ((1 : ℕ) + 1 / 2) * 3 = -(3 / 2); norm_num
    have hexp1 : (gridV smallTestGrid ⟨1, by decide⟩ - E p) ^ 2 / 2 ≤ (3 : ℝ) / 2 := by
      have hEp := abs_le.mp (hE p); rw [hv1]; nlinarith
    have hterm1 :
        (2 ^ 3 : ℝ)⁻¹ * 3 ≤
          Real.exp (-((gridV smallTestGrid ⟨1, by decide⟩ - E p) ^ 2) / 2) *
            gridStepV smallTestGrid := by
      rw [smallTestGrid_dv, show -((gridV smallTestGrid ⟨1, by decide⟩ - E p) ^ 2) / 2 =
        -((gridV smallTestGrid ⟨1, by decide⟩ - E p) ^ 2 / 2) by ring]
      exact mul_le_mul_of_nonneg_right (inv_two_pow_le_exp_neg hexp1) (by norm_num)
    have hden_ge :
        (3 / 8 : ℝ) ≤
          ∑ q' : Fin smallTestGrid.Nv,
            Real.exp (-((gridV smallTestGrid q' - E p) ^ 2) / 2) * gridStepV smallTestGrid := by
      have hsingle :
          Real.exp (-((gridV smallTestGrid ⟨1, by decide⟩ - E p) ^ 2) / 2) *
              gridStepV smallTestGrid ≤
            ∑ q' : Fin smallTestGrid.Nv,
              Real.exp (-((gridV smallTestGrid q' - E p) ^ 2) / 2) * gridStepV smallTestGrid :=
        Finset.single_le_sum (fun q' _ ↦
            mul_nonneg (Real.exp_pos (-((gridV smallTestGrid q' - E p) ^ 2) / 2)).le
              (dv_pos smallTestGrid).le)
          (Finset.mem_univ (⟨1, by decide⟩ : Fin smallTestGrid.Nv))
      linarith [show ((2 ^ 3 : ℝ)⁻¹ * 3 = 3 / 8) by norm_num]
    calc Real.exp (-((gridV smallTestGrid q - E p) ^ 2) / 2) /
          ∑ q' : Fin smallTestGrid.Nv,
            Real.exp (-((gridV smallTestGrid q' - E p) ^ 2) / 2) * gridStepV smallTestGrid
        ≤ 1 / (3 / 8 : ℝ) := div_le_div₀ (by norm_num) hnum (by norm_num) hden_ge
      _ = 8 / 3 := by norm_num
  have hM_ge (p : Fin smallTestGrid.Nx) (q : Fin smallTestGrid.Nv) :
      (2 ^ 21 : ℝ)⁻¹ / 12 ≤ discreteMaxwellian smallTestGrid E p q := by
    rw [discreteMaxwellian_def]
    have hexp_q : (gridV smallTestGrid q - E p) ^ 2 / 2 ≤ (21 : ℝ) / 2 := by
      have hdiff : |gridV smallTestGrid q - E p| ≤ 9 / 2 + 1 / 100 :=
        (abs_sub _ _).trans (add_le_add (smallTestGrid_gridV_abs q) (hE p))
      have hsq_le : (gridV smallTestGrid q - E p) ^ 2 ≤ (451 / 100 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr (by linarith)
      linarith [show ((451 / 100 : ℝ) ^ 2 / 2 ≤ 21 / 2) by norm_num]
    have hnum : (2 ^ 21 : ℝ)⁻¹ ≤ Real.exp (-((gridV smallTestGrid q - E p) ^ 2) / 2) := by
      rw [show -((gridV smallTestGrid q - E p) ^ 2) / 2 =
        -((gridV smallTestGrid q - E p) ^ 2 / 2) by ring]
      exact inv_two_pow_le_exp_neg hexp_q
    have hden_le :
        (∑ q' : Fin smallTestGrid.Nv,
            Real.exp (-((gridV smallTestGrid q' - E p) ^ 2) / 2) * gridStepV smallTestGrid) ≤
          12 := by
      calc (∑ q' : Fin smallTestGrid.Nv,
            Real.exp (-((gridV smallTestGrid q' - E p) ^ 2) / 2) * gridStepV smallTestGrid)
          ≤ ∑ _q' : Fin smallTestGrid.Nv, (1 : ℝ) * 3 := by
            refine Finset.sum_le_sum fun q' _ ↦ ?_
            rw [smallTestGrid_dv]
            exact mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
              (by norm_num)
        _ = 12 := by
            have hcard : (Finset.univ : Finset (Fin smallTestGrid.Nv)).card = 4 := by
              rw [Finset.card_univ, Fintype.card_fin, smallTestGrid_Nv]
            rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
    exact div_le_div₀ (by positivity) hnum
      (Finset.sum_pos (fun q' _ ↦ mul_pos (Real.exp_pos _) (dv_pos smallTestGrid))
        Finset.univ_nonempty) hden_le
  refine ⟨?_, ?_⟩
  · rw [maxwellianNodalMax_def]
    exact Finset.sup'_le _ _ fun pq _ ↦ (hM_le pq.1 pq.2).trans (by norm_num)
  · rw [maxwellianHalfMin_def]
    refine Finset.le_inf' _ _ fun pq _ ↦ ?_
    rw [halfMaxwellian_def]
    have hc : (0 : ℝ) ≤ (2 ^ 21 : ℝ)⁻¹ / 12 := by positivity
    rw [← Real.sqrt_mul_self hc]
    exact Real.sqrt_le_sqrt
      (mul_le_mul (hM_ge _ _) (hM_ge _ _) hc (discreteMaxwellian_pos _ _ _ _).le)

private lemma smallTestGrid_coercivity_ge {E : Fin smallTestGrid.Nx → ℝ}
    (hE : ∀ p, |E p| ≤ 1 / 100) :
    1 / (10584 * (2 ^ 21 : ℝ)) ≤ coercivityConst smallTestGrid E := by
  have ⟨hMmax_le, hMmin_ge⟩ := smallTestGrid_maxwellian_bounds hE
  have hgap_ge : (1 / 18 : ℝ) < neumannGap smallTestGrid := by
    rw [neumannGap_def, smallTestGrid_dv, smallTestGrid_Nv]
    have hcos : Real.cos (Real.pi / 4) = 1 - 2 * Real.sin (Real.pi / 8) ^ 2 := by
      have h2 := Real.cos_two_mul (Real.pi / 8)
      rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring] at h2
      linarith [Real.sin_sq_add_cos_sq (Real.pi / 8)]
    have hsqrt2 : Real.sqrt 2 < 3 / 2 :=
      (sq_lt_sq₀ (Real.sqrt_nonneg 2) (by norm_num)).mp (by norm_num)
    have hsin_gt : (1 / 8 : ℝ) < Real.sin (Real.pi / 8) ^ 2 := by
      rw [Real.cos_pi_div_four] at hcos; linarith
    norm_num at hsin_gt ⊢; nlinarith
  rw [coercivityConst_def]
  have hden_le :
      1 + Real.sqrt (velLength smallTestGrid * maxwellianNodalMax smallTestGrid E) ≤ 7 := by
    rw [smallTestGrid_Lv]
    have hsq36 := Real.sqrt_le_sqrt (by linarith : 12 * maxwellianNodalMax smallTestGrid E ≤ 36)
    linarith [show Real.sqrt 36 = 6 by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hden_sq :
      (1 + Real.sqrt (velLength smallTestGrid * maxwellianNodalMax smallTestGrid E)) ^ 2 ≤ 49 :=
    (sq_le_sq₀ (by positivity) (by norm_num)).mpr hden_le |>.trans (by norm_num)
  have hnum_ge := mul_le_mul hMmin_ge hgap_ge.le (by norm_num) (maxwellianHalfMin_pos _ _).le
  have hdiv := div_le_div₀ (by positivity) hnum_ge (by positivity) hden_sq
  linarith [show ((2 ^ 21 : ℝ)⁻¹ / 12) * (1 / 18) / 49 = 1 / (10584 * (2 ^ 21 : ℝ)) by ring]

private lemma smallTestGrid_fluctuation_le {E : Fin smallTestGrid.Nx → ℝ} {δ : ℝ}
    (hδ2 : 3 * δ ≤ 1 / 2) (hE : ∀ p, |E p| ≤ δ) :
    fluctuationBoundConst smallTestGrid E ≤ (10240 / 3 : ℝ) * δ := by
  have halpha_max : alphaMax smallTestGrid ≤ 2 ^ 9 := by
    rw [alphaMax_def]
    refine Finset.sup'_le _ _ fun q _ ↦ ?_
    rw [alphaWeight_def, gridV_apply, gridV_apply, smallTestGrid_dv, smallTestGrid_vMin]
    have hq2 : (q : ℝ) ≤ 2 := by
      have hlt : q.1 ≤ 2 := by have := q.isLt; have := smallTestGrid_Nv; omega
      exact_mod_cast hlt
    refine exp_le_two_pow_of_le ?_
    simp only [Nat.cast_add, Nat.cast_one]; linarith
  have halpha_min : (2 ^ 9 : ℝ)⁻¹ ≤ alphaMin smallTestGrid := by
    rw [alphaMin_def]
    refine Finset.le_inf' _ _ fun q _ ↦ ?_
    rw [alphaWeight_def, gridV_apply, gridV_apply, smallTestGrid_dv, smallTestGrid_vMin]
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
    have hneg := inv_two_pow_le_exp_neg (x := -((3 : ℝ) / 4 * ((-6 + ((q : ℝ) + 1 / 2) * 3) +
      (-6 + (((⟨q.1 + 1, by have := smallTestGrid.hNv; omega⟩ :
        Fin smallTestGrid.Nv) : ℝ) + 1 / 2) * 3)))) (n := 9)
      (by simp only [Nat.cast_add, Nat.cast_one]; linarith)
    simpa only [neg_neg] using hneg
  have hbeta_diff (p : Fin smallTestGrid.Nx) : |betaWeight smallTestGrid E p - 1| ≤ 3 * δ := by
    rw [betaWeight_def, smallTestGrid_dv]
    have harg : |-(3 / 2 * E p)| ≤ 1 / 2 := by
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith [hE p]
    calc |Real.exp (-(3 / 2 * E p)) - 1| ≤ 2 * |-(3 / 2 * E p)| := exp_sub_one_abs_le harg
      _ = 3 * |E p| := by rw [abs_neg, abs_mul, abs_of_pos (by norm_num)]; ring
      _ ≤ 3 * δ := by gcongr; exact hE p
  have hmean_diff : |betaMean smallTestGrid E - 1| ≤ 3 * δ := by
    rw [betaMean_def, Matrix.discreteMean_def]
    have hNx_real : (smallTestGrid.Nx : ℝ) = 4 := by rw [smallTestGrid_Nx]; norm_num
    have hcard : (Finset.univ : Finset (Fin smallTestGrid.Nx)).card = 4 := by
      rw [Finset.card_univ, Fintype.card_fin, smallTestGrid_Nx]
    have hsum1 : (∑ _p : Fin smallTestGrid.Nx, (1 : ℝ)) = 4 := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
    rw [hNx_real, show (∑ p : Fin smallTestGrid.Nx, betaWeight smallTestGrid E p) / 4 - 1 =
      (∑ p : Fin smallTestGrid.Nx, (betaWeight smallTestGrid E p - 1)) / 4 by
        rw [Finset.sum_sub_distrib, hsum1]; ring]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (by norm_num)]
    calc |∑ p : Fin smallTestGrid.Nx, (betaWeight smallTestGrid E p - 1)|
        ≤ ∑ p : Fin smallTestGrid.Nx, |betaWeight smallTestGrid E p - 1| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Fin smallTestGrid.Nx, 3 * δ := Finset.sum_le_sum fun p _ ↦ hbeta_diff p
      _ = 3 * δ * 4 := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
  have hdb_inf_le : deltaBetaInf smallTestGrid E ≤ 6 * δ := by
    rw [deltaBetaInf_def]
    refine Finset.sup'_le _ _ fun p _ ↦ ?_
    rw [deltaBeta_apply]
    calc |betaWeight smallTestGrid E p - betaMean smallTestGrid E|
        = |(betaWeight smallTestGrid E p - 1) - (betaMean smallTestGrid E - 1)| := by ring_nf
      _ ≤ |betaWeight smallTestGrid E p - 1| + |betaMean smallTestGrid E - 1| := abs_sub _ _
      _ ≤ 3 * δ + 3 * δ := add_le_add (hbeta_diff p) hmean_diff
      _ = 6 * δ := by ring
  have hCbeta_le : invBetaAmpConst smallTestGrid E ≤ 4 := by
    rw [invBetaAmpConst_def]
    refine Finset.sup'_le _ _ fun p _ ↦ ?_
    have hb : 1 / 2 ≤ betaWeight smallTestGrid E p := by linarith [(abs_le.mp (hbeta_diff p)).1]
    have hm : 1 / 2 ≤ betaMean smallTestGrid E := by linarith [(abs_le.mp hmean_diff).1]
    exact (inv_le_iff_one_le_mul₀ (mul_pos (betaWeight_pos _ _ _) (betaMean_pos _ _))).mpr
      (by nlinarith)
  rw [fluctuationBoundConst_def, smallTestGrid_dv]
  have ha_pos := alphaMin_pos smallTestGrid
  have hterm1 : 2 * alphaMax smallTestGrid / 3 ^ 2 ≤ 2 * (2 ^ 9 : ℝ) / 9 := by gcongr; norm_num
  have hterm2 :
      invBetaAmpConst smallTestGrid E * (2 / (alphaMin smallTestGrid * 3 ^ 2)) ≤
        4 * (2 / ((2 ^ 9 : ℝ)⁻¹ * 9)) :=
    mul_le_mul hCbeta_le (div_le_div₀ (by norm_num) le_rfl (by positivity) (by gcongr; norm_num))
      (by positivity) (by norm_num)
  have hsum_le :
      2 * alphaMax smallTestGrid / 3 ^ 2 +
          invBetaAmpConst smallTestGrid E * (2 / (alphaMin smallTestGrid * 3 ^ 2)) ≤ 5120 / 9 := by
    linarith [show 2 * (2 ^ 9 : ℝ) / 9 + 4 * (2 / ((2 ^ 9 : ℝ)⁻¹ * 9)) = 5120 / 9 by norm_num]
  have haMax := alphaMax_pos smallTestGrid
  have hCpos := invBetaAmpConst_pos smallTestGrid E
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hE 0)
  have hmul_le := mul_le_mul hdb_inf_le hsum_le (by positivity) (by linarith)
  linarith [show 6 * δ * (5120 / 9 : ℝ) = (10240 / 3 : ℝ) * δ by ring]

/-- Concrete joint non-vacuity witness on `smallTestGrid` (`4 × 4` on `[0, 1] × [-6, 6]`) with a
rank-2 orthonormal spatial basis `X` and non-constant small electric field `E = ![δ, -δ, δ, -δ]`
(`δ = 10⁻¹⁶`): `0 < κ_h`, `SmallFluctRegime` (`κ_h M_{\max} < γ_h`), `1 < Θ`, `X` is orthonormal,
`fNext ∈ ran(P_X)`, `P_X ℒ_h(fNext) = ε GNext`, `0 < ‖g‖_{xv}^h` (non-equilibrium), and both
 inequalities (`ap_residual_and_distance_bounds`) hold. -/
theorem ap_witness_smallTestGrid_rank2_nonconst_field :
    let δ : ℝ := 1 / 10 ^ 16
    let E : Fin smallTestGrid.Nx → ℝ := ![δ, -δ, δ, -δ]
    let X : Matrix (Fin smallTestGrid.Nx) (Fin 2) ℝ :=
      Matrix.of fun p j ↦ if j = 0 then 1 else if p.1 < 2 then 1 else -1
    let LNext : Matrix (Fin smallTestGrid.Nv) (Fin 2) ℝ :=
      Matrix.of fun q j ↦ if j = 0 then (q : ℝ) else if q = 0 then 1 else 0
    let fNext : Matrix (Fin smallTestGrid.Nx) (Fin smallTestGrid.Nv) ℝ := X * LNextᵀ
    let eps : ℝ := 1 / 1000
    let GNext : Matrix (Fin smallTestGrid.Nx) (Fin smallTestGrid.Nv) ℝ :=
      eps⁻¹ • (projX (gridStepX smallTestGrid) X * fpOp smallTestGrid E fNext)
    0 < fluctuationBoundConst smallTestGrid E ∧
      SmallFluctRegime smallTestGrid E ∧
      1 < apAmpFactor smallTestGrid E ∧
      IsXOrthonormal (gridStepX smallTestGrid) X ∧
      projX (gridStepX smallTestGrid) X * fNext = fNext ∧
      projX (gridStepX smallTestGrid) X * fpOp smallTestGrid E fNext = eps • GNext ∧
      0 < normXV (gridStepX smallTestGrid) (gridStepV smallTestGrid)
        (microMacroFluct smallTestGrid E fNext) ∧
      normXV (gridStepX smallTestGrid) (gridStepV smallTestGrid) (fpOp smallTestGrid E fNext) ≤
        apAmpFactor smallTestGrid E *
          (eps * normXV (gridStepX smallTestGrid) (gridStepV smallTestGrid) GNext +
            fluctuationBoundConst smallTestGrid E * maxwellianNodalMax smallTestGrid E *
              Real.sqrt (velLength smallTestGrid) *
              normX (gridStepX smallTestGrid) (densityVec (gridStepV smallTestGrid) fNext)) ∧
      normXV (gridStepX smallTestGrid) (gridStepV smallTestGrid)
          (microMacroFluct smallTestGrid E fNext) ≤
        (maxwellianNodalMax smallTestGrid E / coercivityConst smallTestGrid E) *
          apAmpFactor smallTestGrid E *
          (eps * normXV (gridStepX smallTestGrid) (gridStepV smallTestGrid) GNext +
            fluctuationBoundConst smallTestGrid E * maxwellianNodalMax smallTestGrid E *
              Real.sqrt (velLength smallTestGrid) *
              normX (gridStepX smallTestGrid) (densityVec (gridStepV smallTestGrid) fNext)) := by
  intro δ E X LNext fNext eps GNext
  have hEne : E 0 ≠ E 1 := by change δ ≠ -δ; norm_num [δ]
  have hκ_pos : 0 < fluctuationBoundConst smallTestGrid E :=
    fluctuationBoundConst_pos_of_ne smallTestGrid E hEne
  have hE_abs : ∀ p : Fin smallTestGrid.Nx, |E p| ≤ δ := fun p ↦ by
    fin_cases p
    · change |![δ, -δ, δ, -δ] 0| ≤ δ; simp [δ]
    · change |![δ, -δ, δ, -δ] 1| ≤ δ; simp [δ]
    · change |![δ, -δ, δ, -δ] 2| ≤ δ; simp [δ]
    · change |![δ, -δ, δ, -δ] 3| ≤ δ; simp [δ]
  have hE_100 : ∀ p : Fin smallTestGrid.Nx, |E p| ≤ 1 / 100 :=
    fun p ↦ (hE_abs p).trans (by norm_num [δ])
  have hReg : SmallFluctRegime smallTestGrid E := by
    rw [smallFluctRegime_def]
    have hprod_le := mul_le_mul (smallTestGrid_fluctuation_le (by norm_num [δ]) hE_abs)
      (smallTestGrid_maxwellian_bounds hE_100).1 (maxwellianNodalMax_pos _ _).le (by norm_num [δ])
    have hstrict : ((10240 / 3 : ℝ) * δ) * 3 < 1 / (10584 * (2 ^ 21 : ℝ)) := by norm_num [δ]
    exact lt_of_le_of_lt hprod_le (lt_of_lt_of_le hstrict (smallTestGrid_coercivity_ge hE_100))
  have hθ_gt : 1 < apAmpFactor smallTestGrid E := one_lt_apAmpFactor hReg hκ_pos
  have hofX (i : Fin 4) (j : Fin 2) :
      X i j = if j = 0 then 1 else if i.1 < 2 then 1 else -1 := rfl
  have hX : IsXOrthonormal (gridStepX smallTestGrid) X := by
    rw [isXOrthonormal_iff_innerX]
    intro i i'
    rw [innerX_apply, smallTestGrid_dx]
    fin_cases i <;> fin_cases i' <;>
      (change ∑ p : Fin 4, _ = _; rw [Fin.sum_univ_four]; simp only [hofX]; norm_num)
  have hf_proj : projX (gridStepX smallTestGrid) X * fNext = fNext :=
    projX_mul_rank_factor hX LNext
  have heps_pos : (0 : ℝ) < eps := by norm_num [eps]
  have hprojEq : projX (gridStepX smallTestGrid) X * fpOp smallTestGrid E fNext = eps • GNext := by
    dsimp [GNext]; rw [smul_smul, mul_inv_cancel₀ heps_pos.ne', one_smul]
  have hg_pos :
      0 < normXV (gridStepX smallTestGrid) (gridStepV smallTestGrid)
        (microMacroFluct smallTestGrid E fNext) := by
    rw [normXV_def, Matrix.weightedFrobeniusNorm_def, Real.sqrt_pos, ← normSqXV_def]
    by_contra hle
    have h0 : normSqXV (gridStepX smallTestGrid) (gridStepV smallTestGrid)
        (microMacroFluct smallTestGrid E fNext) = 0 := by
      have hnn := normXV_sq (dx_pos smallTestGrid).le (dv_pos smallTestGrid).le
        (microMacroFluct smallTestGrid E fNext)
      linarith [not_lt.mp hle, sq_nonneg (normXV (gridStepX smallTestGrid)
        (gridStepV smallTestGrid) (microMacroFluct smallTestGrid E fNext))]
    rw [normSqXV_eq_innerXV, innerXV_apply] at h0
    have hterm_nn (p : Fin smallTestGrid.Nx) (q : Fin smallTestGrid.Nv) :
        0 ≤ microMacroFluct smallTestGrid E fNext p q *
          microMacroFluct smallTestGrid E fNext p q *
          gridStepX smallTestGrid * gridStepV smallTestGrid :=
      mul_nonneg (mul_nonneg (mul_self_nonneg _) (dx_pos smallTestGrid).le)
        (dv_pos smallTestGrid).le
    have hrow2 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦
      Finset.sum_nonneg fun q _ ↦ hterm_nn p q).mp h0 ⟨2, by decide⟩ (Finset.mem_univ _)
    have hdx_ne := (dx_pos smallTestGrid).ne'
    have hdv_ne := (dv_pos smallTestGrid).ne'
    have hg20 : microMacroFluct smallTestGrid E fNext ⟨2, by decide⟩ 0 = 0 :=
      mul_self_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ hterm_nn ⟨2, by decide⟩ q).mp hrow2 0
          (Finset.mem_univ _))).resolve_right hdv_ne)).resolve_right hdx_ne)
    have hg21 : microMacroFluct smallTestGrid E fNext ⟨2, by decide⟩ ⟨1, by decide⟩ = 0 :=
      mul_self_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ hterm_nn ⟨2, by decide⟩ q).mp hrow2
          ⟨1, by decide⟩ (Finset.mem_univ _))).resolve_right hdv_ne)).resolve_right hdx_ne)
    rw [microMacroFluct_apply, sub_eq_zero] at hg20 hg21
    have hf20 : fNext ⟨2, by decide⟩ 0 = -1 := by
      dsimp [fNext]; rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [X, LNext, Matrix.transpose_apply, Matrix.of_apply]; norm_num
    have hf21 : fNext ⟨2, by decide⟩ ⟨1, by decide⟩ = 1 := by
      dsimp [fNext]; rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [X, LNext, Matrix.transpose_apply, Matrix.of_apply]; norm_num
    have hM20 := discreteMaxwellian_pos smallTestGrid E ⟨2, by decide⟩ 0
    have hM21 := discreteMaxwellian_pos smallTestGrid E ⟨2, by decide⟩ ⟨1, by decide⟩
    nlinarith
  have hAP := ap_residual_and_distance_bounds smallTestGrid E hX hReg heps_pos.le hf_proj hprojEq
  exact ⟨hκ_pos, hReg, hθ_gt, hX, hf_proj, hprojEq, hg_pos, hAP.1, hAP.2⟩

end Witness

end Papers.arxiv_2601_11900
