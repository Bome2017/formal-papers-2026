module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingzhou Ji, Li-Shi Luo, "Residual-Driven Lattice Boltzmann Equation. Part I: Framework and
Nonlinear Solution Methods", arXiv:2611.22078 (v1), https://arxiv.org/abs/2611.22078v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2611_22078.D2Q9Model
public import Papers.arxiv_2611_22078.ResidualOperator
public import Papers.arxiv_2611_22078.TransferOperators

import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Nonlinear Solvers for Residual-Driven LBE: Fixed-Point, FAS Multigrid, and JFNK

Formalization of the nonlinear solution algorithms in the residual-driven lattice Boltzmann
equation (LBE) framework from Xingzhou Ji and Li-Shi Luo, *Residual-Driven Lattice Boltzmann
Equation. Part I: Framework and Nonlinear Solution Methods* (`arXiv:2611.22078v1`).

## Main declarations

- **Weighted fixed-point iteration**:
  - `Papers.arxiv_2611_22078.weightedFixedPointStep`,
    `Papers.arxiv_2611_22078.weightedFixedPointStep_eq_convex`,
    `Papers.arxiv_2611_22078.weightedFixedPointStep_one`,
    `Papers.arxiv_2611_22078.weightedFixedPointStep_fixedPoint_iff`.
- **FAS viscosity relations and constant-viscosity relaxation**:
  - `Papers.arxiv_2611_22078.coarseOmegaConstVisc`,
    `Papers.arxiv_2611_22078.coarseOmegaConstVisc_spec`,
    `Papers.arxiv_2611_22078.coarseOmegaConstVisc_factor_two`,
    `Papers.arxiv_2611_22078.coarseOmegaConstVisc_bounds`,
    `Papers.arxiv_2611_22078.lbeViscosity_coarseOmegaConstVisc`,
    `Papers.arxiv_2611_22078.lbeViscosity_factor_two`,
    `Papers.arxiv_2611_22078.plbe_coarse_viscosity_eq`.
- **FAS defect, smoother, and recursive `L`-level V/W-cycle**:
  - `Papers.arxiv_2611_22078.fasDefect`, `Papers.arxiv_2611_22078.fasSmoother`,
    `Papers.arxiv_2611_22078.fasSmoothIter`,
    `Papers.arxiv_2611_22078.fasSmoother_fixedPoint_of_eq`,
    `Papers.arxiv_2611_22078.fasSmoothIter_fixedPoint_of_eq`,
    `Papers.arxiv_2611_22078.fasDefect_eq_of_residual_zero`.
  - `Papers.arxiv_2611_22078.cellVecGridSuccEquiv`,
    `Papers.arxiv_2611_22078.levelStateRestrict`,
    `Papers.arxiv_2611_22078.levelBilinearRestrict`,
    `Papers.arxiv_2611_22078.levelBilinearProlong`,
    `Papers.arxiv_2611_22078.fasCycle`,
    `Papers.arxiv_2611_22078.fasCycle_fixedPoint_of_eq`,
    `Papers.arxiv_2611_22078.fasCycle_fixedPoint`.
- **Concrete D2Q9 BGK multilevel instantiation**:
  - `Papers.arxiv_2611_22078.d2q9Shift`, `Papers.arxiv_2611_22078.d2q9CellCollision`,
    `Papers.arxiv_2611_22078.finProdEquivZModProd`,
    `Papers.arxiv_2611_22078.cellVecGridEquivPeriodicField`,
    `Papers.arxiv_2611_22078.d2q9PeriodicUpdate`,
    `Papers.arxiv_2611_22078.d2q9MultigridOp`,
    `Papers.arxiv_2611_22078.d2q9MultigridResidual`,
    `Papers.arxiv_2611_22078.d2q9MultigridResidual_const_equilibrium_eq_zero`,
    `Papers.arxiv_2611_22078.fasCycle_d2q9MultigridResidual_const_equilibrium`.
- **Newton–Krylov and JFNK directional finite differences**:
  - `Papers.arxiv_2611_22078.residualJacobian`,
    `Papers.arxiv_2611_22078.hasFDerivAt_unscaledResidual`,
    `Papers.arxiv_2611_22078.fderiv_unscaledResidual_eq_residualJacobian`,
    `Papers.arxiv_2611_22078.tendsto_unscaledResidual_fd`,
    `Papers.arxiv_2611_22078.IsDampedNewtonStep`,
    `Papers.arxiv_2611_22078.isDampedNewtonStep_zero_of_fixedPoint`,
    `Papers.arxiv_2611_22078.isDampedNewtonStep_nontrivial_witness`.
  - `Papers.arxiv_2611_22078.d2q9PeriodicL2Map`,
    `Papers.arxiv_2611_22078.differentiable_d2q9PeriodicL2Map`,
    `Papers.arxiv_2611_22078.tendsto_d2q9PeriodicL2Map_fd`.

## Source correspondence

Formalized from `main.tex` (`arXiv:2611.22078v1`):
- Section 3 (`\label{sec:solvers}`, lines 905–1262): unified residual-driven nonlinear solvers.
- Section 3.1 (`\label{sec:fixed-point}`, lines 915–972):
  weighted fixed-point iteration and PLBE relaxation relation.
- Section 3.2 (`\label{sec:fas}`, lines 974–1195): FAS defect
  equation, nonlinear smoother, fixed/constant-viscosity coarse-grid hierarchies, and recursive
  `L`-level V/W-cycle algorithm.
- Section 3.3 (`\label{sec:newton}`,
  lines 1197–1262): exact Newton Jacobian, damped Newton step, and JFNK directional finite
  difference approximation.
-/

@[expose] public section

namespace Papers.arxiv_2611_22078

open scoped Topology InnerProductSpace

/-! ### Weighted Fixed-Point Iteration -/

section WeightedFixedPoint

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Weighted residual fixed-point step
`f^{k+1} = f^k - λ δ_t A_δ(f^k)`. -/
noncomputable def weightedFixedPointStep (T : E → E) (δt lam : ℝ) (f : E) : E :=
  f - (lam * δt) • scaledResidual T δt f

theorem weightedFixedPointStep_def (T : E → E) (δt lam : ℝ) :
    weightedFixedPointStep T δt lam = fun f ↦ f - (lam * δt) • scaledResidual T δt f :=
  rfl

@[simp, grind =]
theorem weightedFixedPointStep_apply (T : E → E) (δt lam : ℝ) (f : E) :
    weightedFixedPointStep T δt lam f = f - (lam * δt) • scaledResidual T δt f :=
  rfl

/-- For `δ_t ≠ 0`, the weighted residual step equals the convex/relaxed combination
`(1 - λ) • f + λ • T f`. -/
theorem weightedFixedPointStep_eq_convex (T : E → E) {δt : ℝ} (hδ : δt ≠ 0) (lam : ℝ) (f : E) :
    weightedFixedPointStep T δt lam f = (1 - lam) • f + lam • T f := by
  rw [weightedFixedPointStep_apply, mul_smul, smul_scaledResidual_eq_unscaledResidual T hδ f,
    unscaledResidual_apply, smul_sub, sub_smul, one_smul]
  abel

/-- With unit weight `λ = 1` and `δ_t ≠ 0`, the weighted residual step recovers the primitive
LBE update `T f`. -/
theorem weightedFixedPointStep_one (T : E → E) {δt : ℝ} (hδ : δt ≠ 0) (f : E) :
    weightedFixedPointStep T δt 1 f = T f := by
  rw [weightedFixedPointStep_eq_convex T hδ, sub_self, zero_smul, zero_add, one_smul]

/-- For nonzero `δ_t` and `λ`, fixed points of the weighted residual iteration coincide with
fixed points of `T`. -/
theorem weightedFixedPointStep_fixedPoint_iff (T : E → E) {δt lam : ℝ} (hδ : δt ≠ 0)
    (hlam : lam ≠ 0) (f : E) :
    weightedFixedPointStep T δt lam f = f ↔ T f = f := by
  rw [weightedFixedPointStep_apply, sub_eq_self, mul_smul,
    smul_scaledResidual_eq_unscaledResidual T hδ f,
    fixedPoint_iff_unscaledResidual_eq_zero]
  constructor
  · intro h
    have h1 := congrArg (fun x ↦ lam⁻¹ • x) h
    simpa [smul_smul, inv_mul_cancel₀ hlam] using h1
  · intro h
    rw [h, smul_zero]

end WeightedFixedPoint

/-! ### FAS Viscosity Relations and Constant-Viscosity Relaxation -/

/-- Coarse-grid relaxation frequency `ω^H` preserving physical kinematic viscosity across
grids:
`1 / ω^H - 1 / 2 = (δ_t^h / δ_t^H) (1 / ω^h - 1 / 2)`. -/
noncomputable def coarseOmegaConstVisc (δtH δth ωh : ℝ) : ℝ :=
  1 / ((δth / δtH) * (1 / ωh - 1 / 2) + 1 / 2)

theorem coarseOmegaConstVisc_def (δtH δth ωh : ℝ) :
    coarseOmegaConstVisc δtH δth ωh = 1 / ((δth / δtH) * (1 / ωh - 1 / 2) + 1 / 2) :=
  rfl

/-- Defining relation `\label{eq:constant-viscosity-omega}` for `coarseOmegaConstVisc` when
`δ_t^H ≠ 0`, `ω^h ≠ 0`, and the denominator is nonzero. -/
theorem coarseOmegaConstVisc_spec {δtH δth ωh : ℝ} (hδH : δtH ≠ 0) (hωh : ωh ≠ 0)
    (hden : (δth / δtH) * (1 / ωh - 1 / 2) + 1 / 2 ≠ 0) :
    1 / coarseOmegaConstVisc δtH δth ωh - 1 / 2 = (δth / δtH) * (1 / ωh - 1 / 2) := by
  have hinv : 1 / coarseOmegaConstVisc δtH δth ωh = (δth / δtH) * (1 / ωh - 1 / 2) + 1 / 2 := by
    rw [coarseOmegaConstVisc_def, one_div]
    exact (mul_eq_one_iff_inv_eq₀ (one_div_ne_zero hden)).mp (one_div_mul_cancel hden)
  rw [hinv]
  field_simp [hδH, hωh]
  ring

/-- Under factor-two coarsening `δ_t^H = 2 δ_t^h`, the constant-viscosity coarse relaxation
frequency simplifies to `ω^H = 4 ω^h / (2 + ω^h)`. -/
theorem coarseOmegaConstVisc_factor_two {δth ωh : ℝ} (hδ : δth ≠ 0) (hω : ωh ≠ 0)
    (h2ω : 2 + ωh ≠ 0) :
    coarseOmegaConstVisc (2 * δth) δth ωh = 4 * ωh / (2 + ωh) := by
  have hden : (δth / (2 * δth)) * (1 / ωh - 1 / 2) + 1 / 2 = (2 + ωh) / (4 * ωh) := by
    field_simp [hδ, hω]
    ring
  rw [coarseOmegaConstVisc_def, hden]
  field_simp [hω, h2ω]

/-- When `δ_t^h > 0`, `δ_t^H > 0`, and `0 < ω^h < 2`, the constant-viscosity coarse
relaxation frequency satisfies `0 < ω^H < 2`. -/
theorem coarseOmegaConstVisc_bounds {δtH δth ωh : ℝ} (hδh : 0 < δth) (hδH : 0 < δtH)
    (hω0 : 0 < ωh) (hω2 : ωh < 2) :
    0 < coarseOmegaConstVisc δtH δth ωh ∧ coarseOmegaConstVisc δtH δth ωh < 2 := by
  have h1 : 0 < 1 / ωh - 1 / 2 := by
    rw [sub_pos, one_div_lt_one_div (by norm_num) hω0]
    exact hω2
  have hratio : 0 < δth / δtH := div_pos hδh hδH
  have hterm : 0 < (δth / δtH) * (1 / ωh - 1 / 2) := mul_pos hratio h1
  have hden_gt : (1 / 2 : ℝ) < (δth / δtH) * (1 / ωh - 1 / 2) + 1 / 2 := by linarith
  have hden_pos : 0 < (δth / δtH) * (1 / ωh - 1 / 2) + 1 / 2 := by linarith
  rw [coarseOmegaConstVisc_def]
  refine ⟨div_pos zero_lt_one hden_pos, ?_⟩
  rw [div_lt_iff₀ hden_pos]
  linarith

/-- Using `coarseOmegaConstVisc δtH δth ωh` preserves physical kinematic viscosity across
grids: `ν^H = ν^h`. -/
theorem lbeViscosity_coarseOmegaConstVisc (c : ℝ) {δtH δth ωh : ℝ} (hδh : 0 < δth)
    (hδH : 0 < δtH) (hω0 : 0 < ωh) (hω2 : ωh < 2) :
    lbeViscosity c δtH (coarseOmegaConstVisc δtH δth ωh) = lbeViscosity c δth ωh := by
  have h1 : 0 < 1 / ωh - 1 / 2 := by
    rw [sub_pos, one_div_lt_one_div (by norm_num) hω0]
    exact hω2
  have hden : (δth / δtH) * (1 / ωh - 1 / 2) + 1 / 2 ≠ 0 := by
    have hratio : 0 < δth / δtH := div_pos hδh hδH
    linarith [mul_pos hratio h1]
  rw [lbeViscosity_def, lbeViscosity_def, coarseOmegaConstVisc_spec hδH.ne' hω0.ne' hden]
  have hδHne : δtH ≠ 0 := hδH.ne'
  field_simp [hδHne]

/-- With fixed relaxation frequency `ω` and factor-two coarsening `δ_t^H = 2 δ_t^h`,
the coarse-grid viscosity doubles: `ν^H = 2 ν^h`. -/
theorem lbeViscosity_factor_two (c δth ω : ℝ) :
    lbeViscosity c (2 * δth) ω = 2 * lbeViscosity c δth ω := by
  rw [lbeViscosity_def, lbeViscosity_def]
  ring

/-- In FAS-PLBE, rescaling `1 / ω_p^H - 1 / 2 = (δ_t^h / δ_t^H) (1 / ω_p^h - 1 / 2)`
while maintaining `1 / ω - 1 / 2 = γ (1 / ω_p - 1 / 2)` on both grids preserves the
physical viscosity `ν^H = ν^h`. -/
theorem plbe_coarse_viscosity_eq (c : ℝ) {δtH δth γ ωH ωh ωpH ωph : ℝ} (hδH : δtH ≠ 0)
    (hωH : ωH ≠ 0) (hωh : ωh ≠ 0) (hωpH : ωpH ≠ 0) (hωph : ωph ≠ 0)
    (hp : 1 / ωpH - 1 / 2 = (δth / δtH) * (1 / ωph - 1 / 2))
    (hH : 1 / ωH - 1 / 2 = γ * (1 / ωpH - 1 / 2))
    (hh : 1 / ωh - 1 / 2 = γ * (1 / ωph - 1 / 2)) :
    lbeViscosity c δtH ωH = lbeViscosity c δth ωh := by
  rw [lbeViscosity_def, lbeViscosity_def]
  field_simp [hδH, hωH, hωh, hωpH, hωph] at hp hH hh ⊢
  apply mul_right_cancel₀ (mul_ne_zero hωpH hωph)
  linear_combination
    soundSpeed c ^ 2 * δtH * ωh * ωph * hH +
    soundSpeed c ^ 2 * γ * ωH * ωh * hp -
    soundSpeed c ^ 2 * δth * ωH * ωpH * hh

/-! ### FAS Defect, Smoother, and Recursive Multigrid Cycle -/

section FASOperators

/-- Coarse-grid FAS defect:
`D^H = R^H(Φ_p f^h) - (δ_t^H / δ_t^h) • Φ_b (R^h f^h)`. -/
noncomputable def fasDefect {Fine Coarse : Type*} [AddCommGroup Coarse] [Module ℝ Coarse]
    (RH : Coarse → Coarse) (Rh : Fine → Fine) (Φp Φb : Fine → Coarse)
    (δtH δth : ℝ) (fh : Fine) : Coarse :=
  RH (Φp fh) - (δtH / δth) • Φb (Rh fh)

theorem fasDefect_def {Fine Coarse : Type*} [AddCommGroup Coarse] [Module ℝ Coarse]
    (RH : Coarse → Coarse) (Rh : Fine → Fine) (Φp Φb : Fine → Coarse)
    (δtH δth : ℝ) (fh : Fine) :
    fasDefect RH Rh Φp Φb δtH δth fh = RH (Φp fh) - (δtH / δth) • Φb (Rh fh) :=
  rfl

@[simp, grind =]
theorem fasDefect_apply {Fine Coarse : Type*} [AddCommGroup Coarse] [Module ℝ Coarse]
    (RH : Coarse → Coarse) (Rh : Fine → Fine) (Φp Φb : Fine → Coarse)
    (δtH δth : ℝ) (fh : Fine) :
    fasDefect RH Rh Φp Φb δtH δth fh = RH (Φp fh) - (δtH / δth) • Φb (Rh fh) :=
  rfl

/-- Steady nonlinear FAS smoother:
`f^{h,k+1} = f^{h,k} - λ • (R^h(f^{h,k}) - D^h)`. -/
def fasSmoother {E : Type*} [AddCommGroup E] [Module ℝ E]
    (R : E → E) (lam : ℝ) (D f : E) : E :=
  f - lam • (R f - D)

theorem fasSmoother_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (R : E → E) (lam : ℝ) (D : E) :
    fasSmoother R lam D = fun f ↦ f - lam • (R f - D) :=
  rfl

@[simp, grind =]
theorem fasSmoother_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (R : E → E) (lam : ℝ) (D f : E) :
    fasSmoother R lam D f = f - lam • (R f - D) :=
  rfl

/-- `ν` iterations of the steady nonlinear FAS smoother. -/
def fasSmoothIter {E : Type*} [AddCommGroup E] [Module ℝ E]
    (R : E → E) (lam : ℝ) (D : E) (ν : ℕ) (f : E) : E :=
  (fasSmoother R lam D)^[ν] f

theorem fasSmoothIter_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (R : E → E) (lam : ℝ) (D : E) (ν : ℕ) (f : E) :
    fasSmoothIter R lam D ν f = (fasSmoother R lam D)^[ν] f :=
  rfl

@[simp]
theorem fasSmoothIter_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (R : E → E) (lam : ℝ) (D f : E) :
    fasSmoothIter R lam D 0 f = f :=
  rfl

theorem fasSmoothIter_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (R : E → E) (lam : ℝ) (D : E) (ν : ℕ) (f : E) :
    fasSmoothIter R lam D (ν + 1) f =
      fasSmoother R lam D (fasSmoothIter R lam D ν f) := by
  rw [fasSmoothIter_def, Function.iterate_succ_apply', ← fasSmoothIter_def]

/-- A solution `f` of `R f = D` is fixed by one step of `fasSmoother`. -/
theorem fasSmoother_fixedPoint_of_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {R : E → E} {lam : ℝ} {D f : E} (h : R f = D) :
    fasSmoother R lam D f = f := by
  rw [fasSmoother_apply, h, sub_self, smul_zero, sub_zero]

/-- A solution `f` of `R f = D` is fixed by any number `ν` of `fasSmoothIter` sweeps. -/
theorem fasSmoothIter_fixedPoint_of_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {R : E → E} {lam : ℝ} {D f : E} (ν : ℕ) (h : R f = D) :
    fasSmoothIter R lam D ν f = f := by
  rw [fasSmoothIter_def]
  exact Function.iterate_fixed (fasSmoother_fixedPoint_of_eq h) ν

/-- When the fine-grid residual vanishes (`R_h f_h = 0`) and `Φ_b 0 = 0`, the FAS defect
reduces to the coarse-grid residual of the restricted state `R_H(Φ_p f_h)`. -/
theorem fasDefect_eq_of_residual_zero {Fine Coarse : Type*} [Zero Fine] [AddCommGroup Coarse]
    [Module ℝ Coarse] {RH : Coarse → Coarse} {Rh : Fine → Fine} {Φp Φb : Fine → Coarse}
    {δtH δth : ℝ} {fh : Fine} (hRh : Rh fh = 0) (hΦb : Φb 0 = 0) :
    fasDefect RH Rh Φp Φb δtH δth fh = RH (Φp fh) := by
  rw [fasDefect_apply, hRh, hΦb, smul_zero, sub_zero]

end FASOperators

theorem mul_pow_succ (N ℓ : ℕ) : N * 2 ^ (ℓ + 1) = 2 * (N * 2 ^ ℓ) := by
  rw [pow_succ]
  ring

/-- Linear equivalence transporting `CellVecGrid (Nx * 2 ^ (ℓ + 1)) (Ny * 2 ^ (ℓ + 1)) q`
to `CellVecGrid (2 * (Nx * 2 ^ ℓ)) (2 * (Ny * 2 ^ ℓ)) q`. -/
def cellVecGridSuccEquiv (Nx Ny q ℓ : ℕ) :
    CellVecGrid (Nx * 2 ^ (ℓ + 1)) (Ny * 2 ^ (ℓ + 1)) q ≃ₗ[ℝ]
      CellVecGrid (2 * (Nx * 2 ^ ℓ)) (2 * (Ny * 2 ^ ℓ)) q where
  toFun u p := u (Fin.cast (mul_pow_succ Nx ℓ).symm p.1, Fin.cast (mul_pow_succ Ny ℓ).symm p.2)
  invFun v p := v (Fin.cast (mul_pow_succ Nx ℓ) p.1, Fin.cast (mul_pow_succ Ny ℓ) p.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem cellVecGridSuccEquiv_const (Nx Ny q ℓ : ℕ) (v₀ : Fin q → ℝ) :
    cellVecGridSuccEquiv Nx Ny q ℓ (fun _ ↦ v₀) = fun _ ↦ v₀ :=
  rfl

@[simp]
theorem cellVecGridSuccEquiv_symm_const (Nx Ny q ℓ : ℕ) (v₀ : Fin q → ℝ) :
    (cellVecGridSuccEquiv Nx Ny q ℓ).symm (fun _ ↦ v₀) = fun _ ↦ v₀ :=
  rfl

/-- Level-`(ℓ + 1)` to level-`ℓ` piecewise-constant state restriction `Φ_p` on 9-velocity
D2Q9 cell grids. -/
noncomputable def levelStateRestrict (Nx Ny ℓ : ℕ) :
    CellVecGrid (Nx * 2 ^ (ℓ + 1)) (Ny * 2 ^ (ℓ + 1)) 9 →ₗ[ℝ]
      CellVecGrid (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ) 9 :=
  (liftCellOp (stateRestrict (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ))).comp
    (cellVecGridSuccEquiv Nx Ny 9 ℓ).toLinearMap

/-- Level-`(ℓ + 1)` to level-`ℓ` bilinear residual restriction `Φ_b` on 9-velocity
D2Q9 cell grids. -/
noncomputable def levelBilinearRestrict (Nx Ny ℓ : ℕ) :
    CellVecGrid (Nx * 2 ^ (ℓ + 1)) (Ny * 2 ^ (ℓ + 1)) 9 →ₗ[ℝ]
      CellVecGrid (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ) 9 :=
  (liftCellOp (bilinearRestrict (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ))).comp
    (cellVecGridSuccEquiv Nx Ny 9 ℓ).toLinearMap

/-- Level-`ℓ` to level-`(ℓ + 1)` adjoint prolongation `P_b = 4 Φ_b^*` on 9-velocity
D2Q9 cell grids. -/
noncomputable def levelBilinearProlong (Nx Ny ℓ : ℕ) :
    CellVecGrid (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ) 9 →ₗ[ℝ]
      CellVecGrid (Nx * 2 ^ (ℓ + 1)) (Ny * 2 ^ (ℓ + 1)) 9 :=
  (cellVecGridSuccEquiv Nx Ny 9 ℓ).symm.toLinearMap.comp
    (liftCellOp (bilinearProlong (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ)))

/-- Piecewise-constant state restriction preserves spatially constant vector fields across
multigrid levels. -/
theorem levelStateRestrict_const (Nx Ny ℓ : ℕ) (v₀ : Fin 9 → ℝ) :
    levelStateRestrict Nx Ny ℓ (fun _ ↦ v₀) = fun _ ↦ v₀ := by
  ext p a
  simp only [levelStateRestrict, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    cellVecGridSuccEquiv_const, liftCellOp_apply]
  exact congrFun (stateRestrict_const (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ) (v₀ a)) p

/-- Recursive `L`-level FAS-LBE V-cycle (`μ = 1`) / W-cycle (`μ = 2`) on
the 2D cell-centered grid hierarchy `CellVecGrid (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ) 9`.
At intermediate level `ℓ + 1`, the residual of the defect equation is `R (ℓ + 1) g - D`, which
reduces to `R (ℓ + 1) g` at the finest level where `D = 0`. -/
noncomputable def fasCycle (Nx Ny : ℕ)
    (R : ∀ ℓ, CellVecGrid (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ) 9 →
      CellVecGrid (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ) 9)
    (δt : ℕ → ℝ) (lam : ℝ) (μ ν₁ ν₂ ν₃ : ℕ) :
    ∀ ℓ, CellVecGrid (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ) 9 →
      CellVecGrid (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ) 9 →
      CellVecGrid (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ) 9
  | 0, f, D => fasSmoothIter (R 0) lam D ν₃ f
  | ℓ + 1, f, D =>
    let fPre := fasSmoothIter (R (ℓ + 1)) lam D ν₁ f
    let Φp := levelStateRestrict Nx Ny ℓ
    let Φb := levelBilinearRestrict Nx Ny ℓ
    let Pb := levelBilinearProlong Nx Ny ℓ
    let fCoarse0 := Φp fPre
    let DCoarse := fasDefect (R ℓ) (fun g ↦ R (ℓ + 1) g - D) Φp Φb (δt ℓ) (δt (ℓ + 1)) fPre
    let fCoarse := (fun g ↦ fasCycle Nx Ny R δt lam μ ν₁ ν₂ ν₃ ℓ g DCoarse)^[μ] fCoarse0
    let fCorr := fPre + Pb (fCoarse - fCoarse0)
    fasSmoothIter (R (ℓ + 1)) lam D ν₂ fCorr

theorem fasCycle_zero (Nx Ny : ℕ)
    (R : ∀ ℓ, CellVecGrid (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ) 9 →
      CellVecGrid (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ) 9)
    (δt : ℕ → ℝ) (lam : ℝ) (μ ν₁ ν₂ ν₃ : ℕ)
    (f D : CellVecGrid (Nx * 2 ^ 0) (Ny * 2 ^ 0) 9) :
    fasCycle Nx Ny R δt lam μ ν₁ ν₂ ν₃ 0 f D = fasSmoothIter (R 0) lam D ν₃ f :=
  rfl

theorem fasCycle_succ (Nx Ny : ℕ)
    (R : ∀ ℓ, CellVecGrid (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ) 9 →
      CellVecGrid (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ) 9)
    (δt : ℕ → ℝ) (lam : ℝ) (μ ν₁ ν₂ ν₃ ℓ : ℕ)
    (f D : CellVecGrid (Nx * 2 ^ (ℓ + 1)) (Ny * 2 ^ (ℓ + 1)) 9) :
    fasCycle Nx Ny R δt lam μ ν₁ ν₂ ν₃ (ℓ + 1) f D =
      let fPre := fasSmoothIter (R (ℓ + 1)) lam D ν₁ f
      let Φp := levelStateRestrict Nx Ny ℓ
      let Φb := levelBilinearRestrict Nx Ny ℓ
      let Pb := levelBilinearProlong Nx Ny ℓ
      let fCoarse0 := Φp fPre
      let DCoarse := fasDefect (R ℓ) (fun g ↦ R (ℓ + 1) g - D) Φp Φb (δt ℓ) (δt (ℓ + 1)) fPre
      let fCoarse := (fun g ↦ fasCycle Nx Ny R δt lam μ ν₁ ν₂ ν₃ ℓ g DCoarse)^[μ] fCoarse0
      let fCorr := fPre + Pb (fCoarse - fCoarse0)
      fasSmoothIter (R (ℓ + 1)) lam D ν₂ fCorr :=
  rfl

/-- General defect fixed-point preservation for `fasCycle`: if `R ℓ f = D`, then the entire
recursive FAS cycle leaves `f` invariant. -/
theorem fasCycle_fixedPoint_of_eq (Nx Ny : ℕ)
    (R : ∀ ℓ, CellVecGrid (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ) 9 →
      CellVecGrid (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ) 9)
    (δt : ℕ → ℝ) (lam : ℝ) (μ ν₁ ν₂ ν₃ : ℕ) :
    ∀ ℓ (f D : CellVecGrid (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ) 9),
      R ℓ f = D → fasCycle Nx Ny R δt lam μ ν₁ ν₂ ν₃ ℓ f D = f
  | 0, f, D, h => by
    rw [fasCycle_zero]
    exact fasSmoothIter_fixedPoint_of_eq ν₃ h
  | ℓ + 1, f, D, h => by
    rw [fasCycle_succ]
    dsimp only
    have hfPre : fasSmoothIter (R (ℓ + 1)) lam D ν₁ f = f :=
      fasSmoothIter_fixedPoint_of_eq ν₁ h
    rw [hfPre]
    have hRes : R (ℓ + 1) f - D = 0 := sub_eq_zero.mpr h
    have hDCoarse :
        fasDefect (R ℓ) (fun g ↦ R (ℓ + 1) g - D)
            (levelStateRestrict Nx Ny ℓ) (levelBilinearRestrict Nx Ny ℓ)
            (δt ℓ) (δt (ℓ + 1)) f =
          R ℓ (levelStateRestrict Nx Ny ℓ f) :=
      fasDefect_eq_of_residual_zero hRes (levelBilinearRestrict Nx Ny ℓ).map_zero
    rw [hDCoarse]
    have ih := fasCycle_fixedPoint_of_eq Nx Ny R δt lam μ ν₁ ν₂ ν₃ ℓ
      (levelStateRestrict Nx Ny ℓ f) (R ℓ (levelStateRestrict Nx Ny ℓ f)) rfl
    have hfCoarse :
        (fun g ↦ fasCycle Nx Ny R δt lam μ ν₁ ν₂ ν₃ ℓ g
            (R ℓ (levelStateRestrict Nx Ny ℓ f)))^[μ] (levelStateRestrict Nx Ny ℓ f) =
          levelStateRestrict Nx Ny ℓ f :=
      Function.iterate_fixed ih μ
    rw [hfCoarse, sub_self, (levelBilinearProlong Nx Ny ℓ).map_zero, add_zero]
    exact fasSmoothIter_fixedPoint_of_eq ν₂ h

/-- **FAS-LBE fixed-point preservation**: for any grid dimensions `Nx Ny`, level count `L`,
cycle parameter `μ`, smoothing counts `ν₁, ν₂, ν₃`, time-step sequence `δt`, and smoother
weight `λ`, any exact steady state `R L fL = 0` is preserved by `fasCycle`. -/
theorem fasCycle_fixedPoint (Nx Ny : ℕ)
    (R : ∀ ℓ, CellVecGrid (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ) 9 →
      CellVecGrid (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ) 9)
    (δt : ℕ → ℝ) (lam : ℝ) (μ ν₁ ν₂ ν₃ L : ℕ)
    (fL : CellVecGrid (Nx * 2 ^ L) (Ny * 2 ^ L) 9) (h : R L fL = 0) :
    fasCycle Nx Ny R δt lam μ ν₁ ν₂ ν₃ L fL 0 = fL :=
  fasCycle_fixedPoint_of_eq Nx Ny R δt lam μ ν₁ ν₂ ν₃ L fL 0 h

/-! ### Concrete D2Q9 BGK Multilevel Instantiation -/

/-- Integer lattice streaming shifts `c_α ∈ ℤ × ℤ` for the D2Q9 velocity set. -/
def d2q9Shift : Fin 9 → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (0, 1)
  | 3 => (-1, 0)
  | 4 => (0, -1)
  | 5 => (1, 1)
  | 6 => (-1, 1)
  | 7 => (-1, -1)
  | 8 => (1, -1)

/-- Compatibility between integer shifts `d2q9Shift` and real lattice vectors `d2q9C`. -/
theorem d2q9Shift_eq_d2q9C (α : Fin 9) :
    ((d2q9Shift α).1 : ℝ) = d2q9C α 0 ∧ ((d2q9Shift α).2 : ℝ) = d2q9C α 1 := by
  fin_cases α <;>
    simp [d2q9Shift, d2q9C_zero, d2q9C_one, d2q9C_two, d2q9C_three, d2q9C_four,
      d2q9C_five, d2q9C_six, d2q9C_seven, d2q9C_eight]

/-- Scaled local D2Q9 BGK collision increment
`δ_t Ω_α(f) = -ω (f_α - f_α^{(0)}(p̂(f), u(f)))`. -/
noncomputable def d2q9CellCollision (c ω : ℝ) (f : Fin 9 → ℝ) : Fin 9 → ℝ :=
  fun α ↦ bgkCollisionScaled ω f
    (d2q9Equilibrium c (macroDensityPressure c f) (macroVelocity c f)) α

theorem d2q9CellCollision_def (c ω : ℝ) (f : Fin 9 → ℝ) :
    d2q9CellCollision c ω f = fun α ↦ bgkCollisionScaled ω f
      (d2q9Equilibrium c (macroDensityPressure c f) (macroVelocity c f)) α :=
  rfl

@[simp, grind =]
theorem d2q9CellCollision_apply (c ω : ℝ) (f : Fin 9 → ℝ) (α : Fin 9) :
    d2q9CellCollision c ω f α = bgkCollisionScaled ω f
      (d2q9Equilibrium c (macroDensityPressure c f) (macroVelocity c f)) α :=
  rfl

/-- At any D2Q9 equilibrium state `f^{(0)}(p̂, u)` with `c ≠ 0`, the local BGK collision
increment vanishes. -/
theorem d2q9CellCollision_d2q9Equilibrium {c : ℝ} (hc : c ≠ 0) (ω pHat : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    d2q9CellCollision c ω (d2q9Equilibrium c pHat u) = 0 := by
  ext α
  rw [d2q9CellCollision_apply, macroDensityPressure_d2q9Equilibrium hc,
    macroVelocity_d2q9Equilibrium hc, bgkCollisionScaled_apply, sub_self, mul_zero]
  rfl

/-- Index equivalence between `Fin Nx × Fin Ny` and `ZMod Nx × ZMod Ny` for positive
grid dimensions `0 < Nx` and `0 < Ny`. -/
def finProdEquivZModProd {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) :
    (Fin Nx × Fin Ny) ≃ (ZMod Nx × ZMod Ny) :=
  let : NeZero Nx := ⟨Nat.ne_of_gt hNx⟩
  let : NeZero Ny := ⟨Nat.ne_of_gt hNy⟩
  (ZMod.finEquiv Nx).toEquiv.prodCongr (ZMod.finEquiv Ny).toEquiv

/-- Linear equivalence identifying `CellVecGrid Nx Ny q` with `PeriodicField Nx Ny q`
when `0 < Nx` and `0 < Ny`. -/
def cellVecGridEquivPeriodicField {Nx Ny q : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) :
    CellVecGrid Nx Ny q ≃ₗ[ℝ] PeriodicField Nx Ny q where
  toFun u p := u ((finProdEquivZModProd hNx hNy).symm p)
  invFun v p := v (finProdEquivZModProd hNx hNy p)
  left_inv u := by
    ext p a
    simp
  right_inv v := by
    ext p a
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem cellVecGridEquivPeriodicField_const {Nx Ny q : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (v₀ : Fin q → ℝ) :
    cellVecGridEquivPeriodicField hNx hNy (fun _ ↦ v₀) = fun _ ↦ v₀ :=
  rfl

@[simp]
theorem cellVecGridEquivPeriodicField_symm_const {Nx Ny q : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (v₀ : Fin q → ℝ) :
    (cellVecGridEquivPeriodicField hNx hNy).symm (fun _ ↦ v₀) = fun _ ↦ v₀ :=
  rfl

/-- Periodic D2Q9 BGK collision-streaming update `T_δ` on `PeriodicField Nx Ny 9`. -/
noncomputable def d2q9PeriodicUpdate (c ω : ℝ) (Nx Ny : ℕ) :
    PeriodicField Nx Ny 9 → PeriodicField Nx Ny 9 :=
  periodicCollisionStream d2q9Shift (d2q9CellCollision c ω)

theorem d2q9PeriodicUpdate_def (c ω : ℝ) (Nx Ny : ℕ) :
    d2q9PeriodicUpdate c ω Nx Ny =
      periodicCollisionStream d2q9Shift (d2q9CellCollision c ω) :=
  rfl

/-- Periodic D2Q9 BGK collision-streaming operator transported to level `ℓ` of the
cell-centered multigrid hierarchy `CellVecGrid (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ) 9`. -/
noncomputable def d2q9MultigridOp (c ω : ℝ) (Nx Ny : ℕ) (hNx : 0 < Nx) (hNy : 0 < Ny)
    (ℓ : ℕ) (f : CellVecGrid (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ) 9) :
    CellVecGrid (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ) 9 :=
  have hNxℓ : 0 < Nx * 2 ^ ℓ := Nat.mul_pos hNx (pow_pos (by norm_num) ℓ)
  have hNyℓ : 0 < Ny * 2 ^ ℓ := Nat.mul_pos hNy (pow_pos (by norm_num) ℓ)
  (cellVecGridEquivPeriodicField hNxℓ hNyℓ).symm
    (d2q9PeriodicUpdate c ω (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ)
      (cellVecGridEquivPeriodicField hNxℓ hNyℓ f))

/-- Unscaled residual hierarchy `R_ℓ(f) = f - T_ℓ(f)` for the periodic D2Q9 BGK operator on
the cell-centered multigrid hierarchy. -/
noncomputable def d2q9MultigridResidual (c ω : ℝ) (Nx Ny : ℕ) (hNx : 0 < Nx) (hNy : 0 < Ny)
    (ℓ : ℕ) :
    CellVecGrid (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ) 9 → CellVecGrid (Nx * 2 ^ ℓ) (Ny * 2 ^ ℓ) 9 :=
  unscaledResidual (d2q9MultigridOp c ω Nx Ny hNx hNy ℓ)

/-- Any spatially constant D2Q9 equilibrium state has zero residual at every multigrid level. -/
theorem d2q9MultigridResidual_const_equilibrium_eq_zero {c : ℝ} (hc : c ≠ 0) (ω : ℝ)
    (Nx Ny : ℕ) (hNx : 0 < Nx) (hNy : 0 < Ny) (ℓ : ℕ) (pHat : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    d2q9MultigridResidual c ω Nx Ny hNx hNy ℓ (fun _ ↦ d2q9Equilibrium c pHat u) = 0 := by
  rw [d2q9MultigridResidual, ← fixedPoint_iff_unscaledResidual_eq_zero, d2q9MultigridOp]
  simp only [cellVecGridEquivPeriodicField_const]
  rw [d2q9PeriodicUpdate_def]
  have hfp :
      periodicCollisionStream d2q9Shift (d2q9CellCollision c ω)
          (fun _ : ZMod (Nx * 2 ^ ℓ) × ZMod (Ny * 2 ^ ℓ) ↦ d2q9Equilibrium c pHat u) =
        fun _ ↦ d2q9Equilibrium c pHat u :=
    (periodicCollisionStream_const_eq_self_iff d2q9Shift (d2q9CellCollision c ω)
      (d2q9Equilibrium c pHat u)).mpr (d2q9CellCollision_d2q9Equilibrium hc ω pHat u)
  rw [hfp, cellVecGridEquivPeriodicField_symm_const]

/-- An `L`-level FAS V/W-cycle (`fasCycle`) instantiated on the concrete periodic D2Q9 BGK
residual hierarchy preserves every spatially constant equilibrium state identically. -/
theorem fasCycle_d2q9MultigridResidual_const_equilibrium {c : ℝ} (hc : c ≠ 0) (ω : ℝ)
    (Nx Ny : ℕ) (hNx : 0 < Nx) (hNy : 0 < Ny) (δt : ℕ → ℝ) (lam : ℝ) (μ ν₁ ν₂ ν₃ L : ℕ)
    (pHat : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    fasCycle Nx Ny (d2q9MultigridResidual c ω Nx Ny hNx hNy) δt lam μ ν₁ ν₂ ν₃ L
        (fun _ ↦ d2q9Equilibrium c pHat u) 0 =
      fun _ ↦ d2q9Equilibrium c pHat u :=
  fasCycle_fixedPoint Nx Ny (d2q9MultigridResidual c ω Nx Ny hNx hNy) δt lam μ ν₁ ν₂ ν₃ L _
    (d2q9MultigridResidual_const_equilibrium_eq_zero hc ω Nx Ny hNx hNy L pHat u)

/-! ### Newton–Krylov Method and JFNK Finite Differences -/

section NewtonKrylov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact Jacobian of the unscaled LBE residual `R(f) = f - T(f)`:
`J_R(f) = I - Df(T, f)`. -/
noncomputable def residualJacobian (T : E → E) (f : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - fderiv ℝ T f

theorem residualJacobian_def (T : E → E) (f : E) :
    residualJacobian T f = ContinuousLinearMap.id ℝ E - fderiv ℝ T f :=
  rfl

@[simp, grind =]
theorem residualJacobian_apply (T : E → E) (f v : E) :
    residualJacobian T f v = v - fderiv ℝ T f v :=
  rfl

/-- If `T` has Fréchet derivative `T'` at `f`, then `unscaledResidual T` has Fréchet
derivative `I - T'` at `f`. -/
theorem hasFDerivAt_unscaledResidual {T : E → E} {T' : E →L[ℝ] E} {f : E}
    (hT : HasFDerivAt T T' f) :
    HasFDerivAt (unscaledResidual T) (ContinuousLinearMap.id ℝ E - T') f := by
  rw [unscaledResidual_def]
  exact (hasFDerivAt_id f).sub hT

/-- At any Fréchet-differentiable point `f` of `T`, `fderiv ℝ (unscaledResidual T) f` equals
`residualJacobian T f`. -/
theorem fderiv_unscaledResidual_eq_residualJacobian {T : E → E} {f : E}
    (hT : DifferentiableAt ℝ T f) :
    fderiv ℝ (unscaledResidual T) f = residualJacobian T f := by
  rw [residualJacobian_def, hT.hasFDerivAt.fderiv]
  exact (hasFDerivAt_unscaledResidual hT.hasFDerivAt).fderiv

/-- Jacobian-free Newton–Krylov (JFNK) directional finite-difference limit (lines 1241–1247):
`ε⁻¹ • (R(f + ε • v) - R(f)) → J_R(f) v` as `ε → 0`, `ε ≠ 0`. -/
theorem tendsto_unscaledResidual_fd {T : E → E} {T' : E →L[ℝ] E} {f : E}
    (hT : HasFDerivAt T T' f) (v : E) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ε⁻¹ • (unscaledResidual T (f + ε • v) - unscaledResidual T f))
      (𝓝[≠] (0 : ℝ)) (𝓝 (residualJacobian T f v)) := by
  have hline : HasFDerivAt (fun ε : ℝ ↦ f + ε • v)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight v) (0 : ℝ) := by
    simpa using ((hasFDerivAt_id (0 : ℝ)).smul_const v).const_add f
  have hT0 : HasFDerivAt (unscaledResidual T) (ContinuousLinearMap.id ℝ E - T')
      (f + (0 : ℝ) • v) := by
    simpa using hasFDerivAt_unscaledResidual hT
  have hcomp : HasFDerivAt (fun ε : ℝ ↦ unscaledResidual T (f + ε • v))
      ((ContinuousLinearMap.id ℝ E - T').comp ((ContinuousLinearMap.id ℝ ℝ).smulRight v))
      (0 : ℝ) :=
    HasFDerivAt.comp (g := unscaledResidual T) (f := fun ε : ℝ ↦ f + ε • v) (0 : ℝ) hT0 hline
  have hderiv : HasDerivAt (fun ε : ℝ ↦ unscaledResidual T (f + ε • v))
      (residualJacobian T f v) (0 : ℝ) := by
    have hd := hcomp.hasDerivAt
    simpa [residualJacobian_def, hT.fderiv] using hd
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
  refine hslope.congr fun ε ↦ ?_
  simp [slope_def_module, sub_zero]

/-- Damped Newton step relation: `T` is Fréchet differentiable at
`f`, `0 < η`, `J_R(f) δf = -R(f)`, and `fNext = f + η • δf`. -/
def IsDampedNewtonStep (T : E → E) (f δf fNext : E) (η : ℝ) : Prop :=
  DifferentiableAt ℝ T f ∧ 0 < η ∧
    residualJacobian T f δf = -unscaledResidual T f ∧ fNext = f + η • δf

theorem isDampedNewtonStep_def (T : E → E) (f δf fNext : E) (η : ℝ) :
    IsDampedNewtonStep T f δf fNext η ↔
      DifferentiableAt ℝ T f ∧ 0 < η ∧
        residualJacobian T f δf = -unscaledResidual T f ∧ fNext = f + η • δf :=
  Iff.rfl

/-- At any exact fixed point `T f = f` where `T` is Fréchet differentiable at `f`, `δf = 0` and
`fNext = f` satisfy the damped Newton step equation for every positive damping parameter
`0 < η`. -/
theorem isDampedNewtonStep_zero_of_fixedPoint {T : E → E} {f : E}
    (hT : DifferentiableAt ℝ T f) (hf : T f = f) {η : ℝ} (hη : 0 < η) :
    IsDampedNewtonStep T f 0 f η := by
  refine ⟨hT, hη, ?_, ?_⟩
  · rw [(fixedPoint_iff_unscaledResidual_eq_zero T f).mp hf, neg_zero, map_zero]
  · simp

end NewtonKrylov

/-- Non-degenerate witness for `IsDampedNewtonStep`: for the smooth contraction
`T(x) = x / 2 + 1` at the non-fixed point `f = 0` with damping `η = 1 / 2`, the Newton
increment `δf = 2 ≠ 0` and iterate `fNext = 1 ≠ 0` satisfy `IsDampedNewtonStep`. -/
theorem isDampedNewtonStep_nontrivial_witness :
    (2 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧
      IsDampedNewtonStep (fun x : ℝ ↦ x / 2 + 1) (0 : ℝ) 2 1 (1 / 2) := by
  have hT_eq : (fun x : ℝ ↦ x / 2 + 1) = fun x : ℝ ↦ (1 / 2 : ℝ) • x + 1 := by
    ext x
    simp only [smul_eq_mul]
    ring
  have hderiv :
      HasFDerivAt (fun x : ℝ ↦ x / 2 + 1)
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (0 : ℝ) := by
    rw [hT_eq]
    exact ((hasFDerivAt_id (0 : ℝ)).const_smul (1 / 2 : ℝ)).add_const (1 : ℝ)
  refine ⟨by norm_num, by norm_num, hderiv.differentiableAt, by norm_num, ?_, ?_⟩
  · rw [residualJacobian_apply, hderiv.fderiv, unscaledResidual_apply]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    norm_num
  · simp only [smul_eq_mul]
    norm_num

/-! ### Concrete Fréchet Differentiability of D2Q9 BGK Operator -/

/-- Periodic D2Q9 BGK collision-streaming operator on the finite-dimensional Hilbert space
`EuclideanSpace ℝ (ZMod Nx × ZMod Ny × Fin 9)`. -/
noncomputable def d2q9PeriodicL2Map (c ω : ℝ) (Nx Ny : ℕ) :
    EuclideanSpace ℝ (ZMod Nx × ZMod Ny × Fin 9) →
      EuclideanSpace ℝ (ZMod Nx × ZMod Ny × Fin 9) :=
  fun f ↦ WithLp.toLp 2 (fun p ↦
    d2q9PeriodicUpdate c ω Nx Ny (fun k β ↦ f (k.1, k.2, β)) (p.1, p.2.1) p.2.2)

theorem d2q9PeriodicL2Map_def (c ω : ℝ) (Nx Ny : ℕ) :
    d2q9PeriodicL2Map c ω Nx Ny = fun f ↦ WithLp.toLp 2 (fun p ↦
      d2q9PeriodicUpdate c ω Nx Ny (fun k β ↦ f (k.1, k.2, β)) (p.1, p.2.1) p.2.2) :=
  rfl

@[simp, grind =]
theorem d2q9PeriodicL2Map_apply (c ω : ℝ) (Nx Ny : ℕ)
    (f : EuclideanSpace ℝ (ZMod Nx × ZMod Ny × Fin 9))
    (jx : ZMod Nx) (jy : ZMod Ny) (α : Fin 9) :
    d2q9PeriodicL2Map c ω Nx Ny f (jx, jy, α) =
      d2q9PeriodicUpdate c ω Nx Ny (fun k β ↦ f (k.1, k.2, β)) (jx, jy) α :=
  rfl

private lemma differentiableAt_euclideanProj {ι : Type*} (p : ι)
    (f : EuclideanSpace ℝ ι) :
    DifferentiableAt ℝ (fun x : EuclideanSpace ℝ ι ↦ x p) f :=
  (PiLp.proj 2 (fun _ : ι ↦ ℝ) p : EuclideanSpace ℝ ι →L[ℝ] ℝ).differentiableAt

private lemma differentiableAt_d2q9Coord (c ω : ℝ) (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (p : ZMod Nx × ZMod Ny × Fin 9)
    (f : EuclideanSpace ℝ (ZMod Nx × ZMod Ny × Fin 9)) :
    DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (ZMod Nx × ZMod Ny × Fin 9) ↦
        d2q9PeriodicL2Map c ω Nx Ny x p) f := by
  rcases p with ⟨jx, jy, α⟩
  let jx' : ZMod Nx := jx - ((d2q9Shift α).1 : ZMod Nx)
  let jy' : ZMod Ny := jy - ((d2q9Shift α).2 : ZMod Ny)
  have heq :
      (fun x : EuclideanSpace ℝ (ZMod Nx × ZMod Ny × Fin 9) ↦
          d2q9PeriodicL2Map c ω Nx Ny x (jx, jy, α)) =
        fun x ↦
          x (jx', jy', α) +
            (-ω * (x (jx', jy', α) -
              (d2q9Weight α / soundSpeed c ^ 2) *
                ((soundSpeed c ^ 2 * ∑ β : Fin 9, x (jx', jy', β)) +
                  (d2q9Xi c α 0 * (∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 0) +
                    d2q9Xi c α 1 * (∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 1)) +
                  (1 / 2) *
                    ((d2q9Xi c α 0 * (∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 0) +
                        d2q9Xi c α 1 * (∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 1)) ^ 2 *
                        (soundSpeed c ^ 2)⁻¹ -
                      ((∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 0) *
                          (∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 0) +
                        (∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 1) *
                          (∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 1)))))) := by
    ext x
    rw [d2q9PeriodicL2Map_apply, d2q9PeriodicUpdate_def, periodicCollisionStream_apply,
      d2q9CellCollision_apply, bgkCollisionScaled_apply, d2q9Equilibrium_apply,
      macroDensityPressure_def]
    have hinner1 :
        ⟪d2q9Xi c α, macroVelocity c (fun β ↦ x (jx', jy', β))⟫_ℝ =
          d2q9Xi c α 0 * (∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 0) +
            d2q9Xi c α 1 * (∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 1) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [RCLike.inner_apply, macroVelocity_apply, mul_comm]
    have hinner2 :
        ⟪macroVelocity c (fun β ↦ x (jx', jy', β)),
            macroVelocity c (fun β ↦ x (jx', jy', β))⟫_ℝ =
          (∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 0) *
              (∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 0) +
            (∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 1) *
              (∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 1) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [macroVelocity_apply]
      ring
    rw [hinner1, hinner2]
    ring
  rw [heq]
  have hproj : ∀ β : Fin 9,
      DifferentiableAt ℝ
        (fun x : EuclideanSpace ℝ (ZMod Nx × ZMod Ny × Fin 9) ↦ x (jx', jy', β)) f :=
    fun β ↦ differentiableAt_euclideanProj (jx', jy', β) f
  have hpHat : DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (ZMod Nx × ZMod Ny × Fin 9) ↦
        soundSpeed c ^ 2 * ∑ β : Fin 9, x (jx', jy', β)) f :=
    (DifferentiableAt.fun_sum fun β _ ↦ hproj β).const_mul _
  have hu0 : DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (ZMod Nx × ZMod Ny × Fin 9) ↦
        ∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 0) f :=
    DifferentiableAt.fun_sum fun β _ ↦ (hproj β).mul_const _
  have hu1 : DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (ZMod Nx × ZMod Ny × Fin 9) ↦
        ∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 1) f :=
    DifferentiableAt.fun_sum fun β _ ↦ (hproj β).mul_const _
  have hxiu : DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (ZMod Nx × ZMod Ny × Fin 9) ↦
        d2q9Xi c α 0 * (∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 0) +
          d2q9Xi c α 1 * (∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 1)) f :=
    (hu0.const_mul _).add (hu1.const_mul _)
  have huu : DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (ZMod Nx × ZMod Ny × Fin 9) ↦
        (∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 0) *
            (∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 0) +
          (∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 1) *
            (∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 1)) f :=
    (hu0.mul hu0).add (hu1.mul hu1)
  have heq_term : DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (ZMod Nx × ZMod Ny × Fin 9) ↦
        (d2q9Weight α / soundSpeed c ^ 2) *
          ((soundSpeed c ^ 2 * ∑ β : Fin 9, x (jx', jy', β)) +
            (d2q9Xi c α 0 * (∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 0) +
              d2q9Xi c α 1 * (∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 1)) +
            (1 / 2) *
              ((d2q9Xi c α 0 * (∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 0) +
                  d2q9Xi c α 1 * (∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 1)) ^ 2 *
                  (soundSpeed c ^ 2)⁻¹ -
                ((∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 0) *
                    (∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 0) +
                  (∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 1) *
                    (∑ β : Fin 9, x (jx', jy', β) * d2q9Xi c β 1))))) f :=
    ((hpHat.add hxiu).add
      ((((hxiu.pow 2).mul_const _).sub huu).const_mul _)).const_mul _
  exact (hproj α).add (((hproj α).sub heq_term).const_mul _)

/-- The periodic D2Q9 BGK collision-streaming operator `d2q9PeriodicL2Map` is everywhere
Fréchet differentiable on `EuclideanSpace ℝ (ZMod Nx × ZMod Ny × Fin 9)`. -/
theorem differentiable_d2q9PeriodicL2Map (c ω : ℝ) (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (f : EuclideanSpace ℝ (ZMod Nx × ZMod Ny × Fin 9)) :
    DifferentiableAt ℝ (d2q9PeriodicL2Map c ω Nx Ny) f := by
  have hpi :
      DifferentiableAt ℝ
        (fun x : EuclideanSpace ℝ (ZMod Nx × ZMod Ny × Fin 9) ↦
          fun p ↦ d2q9PeriodicL2Map c ω Nx Ny x p) f :=
    differentiableAt_pi.mpr fun p ↦ differentiableAt_d2q9Coord c ω Nx Ny p f
  exact (EuclideanSpace.equiv (ZMod Nx × ZMod Ny × Fin 9) ℝ).symm.differentiableAt.comp f hpi

/-- Direct JFNK directional finite-difference convergence applied to the periodic D2Q9 BGK
operator `d2q9PeriodicL2Map`. -/
theorem tendsto_d2q9PeriodicL2Map_fd (c ω : ℝ) (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (f v : EuclideanSpace ℝ (ZMod Nx × ZMod Ny × Fin 9)) :
    Filter.Tendsto
      (fun ε : ℝ ↦
        ε⁻¹ •
          (unscaledResidual (d2q9PeriodicL2Map c ω Nx Ny) (f + ε • v) -
            unscaledResidual (d2q9PeriodicL2Map c ω Nx Ny) f))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (residualJacobian (d2q9PeriodicL2Map c ω Nx Ny) f v)) :=
  tendsto_unscaledResidual_fd (differentiable_d2q9PeriodicL2Map c ω Nx Ny f).hasFDerivAt v

end Papers.arxiv_2611_22078
