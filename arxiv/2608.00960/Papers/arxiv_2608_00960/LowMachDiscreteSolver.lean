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

public import Papers.arxiv_2608_00960.StaggeredConservation
public import Papers.arxiv_2608_00960.LowMachConstraint

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Newton Enthalpy Linearization, Coupled Low-Mach Solver, and Benchmark Grids

Quadratic Newton enthalpy linearization, coupled Crank–Nicolson discrete momentum and low-Mach
velocity-divergence solvability with an explicit unequal-density ($\rho^{\mathrm{S}} \ne
\rho^{\mathrm{L}}$) non-vacuity witness, non-periodic outflow mass balance, and dyadic
spatio-temporal benchmark refinement families under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_00960.newtonEnthalpyLinearization`, `enthalpyImproved_sub_newton_mushy_eq`,
  `abs_enthalpyImproved_sub_newton_mushy_le`, `enthalpyImproved_sub_newton_isBigO`
- `Papers.arxiv_2608_00960.coupledMomentumOpX`, `coupledMomentumOpY`, `coupledMomentum_kernel`,
  `coupledMomentum_existsUnique_zeroMean`, `coupledMomentum_existsUnique_ne_density_witness`
- `Papers.arxiv_2608_00960.nonPeriodicDiscreteDiv`, `sum_nonPeriodicDiscreteDiv_eq_outflow`,
  `nonPeriodic_mass_outflow_balance`
- `Papers.arxiv_2608_00960.largeRatioBenchmarkGrid`, `matchedLowRefinementGrid`,
  `largeRatioRefinementGrid`, `matchedLowRefinementDt`, `matchedLowRefinement_cfl_ratio`,
  `largeRatioRefinementDt`, `largeRatioRefinement_cfl_ratio`

## Source correspondence

Compiled source `paper.tex` (`arXiv:2608.00960`):
- `\label{sec_time_stepping}`,
  `\label{eqn_discrete_momentum}`: Newton enthalpy linearization, coupled Crank–Nicolson discrete
  momentum–divergence solver, unequal-density witness, and non-periodic outflow mass balance.
- `\label{sec_results}`,
  `\label{subsubsec_conv_large_ratio}`: benchmark grids and dyadic refinement schedules.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_00960

open Filter Set
open scoped Asymptotics Topology

/-! ### 1. Newton Enthalpy Linearization and Quadratic Remainder Bounds -/

section NewtonLinearization

/-- Newton enthalpy linearization $h_2(T^m) + (\mathrm{d}h/\mathrm{d}T)(T^m)(T^{m+1} - T^m)$. -/
noncomputable def newtonEnthalpyLinearization (p : ThermophysicalParams) (T_old T_new : ℝ) : ℝ :=
  p.enthalpyImproved T_old + p.enthalpyDeriv T_old * (T_new - T_old)
lemma newtonEnthalpyLinearization_def (p : ThermophysicalParams) (T_old T_new : ℝ) :
    newtonEnthalpyLinearization p T_old T_new =
      p.enthalpyImproved T_old + p.enthalpyDeriv T_old * (T_new - T_old) := by rfl
/-- Fixed-point consistency of `newtonEnthalpyLinearization` at equal temperatures. -/
@[simp] theorem newtonEnthalpyLinearization_self (p : ThermophysicalParams) (T : ℝ) :
    newtonEnthalpyLinearization p T T = p.enthalpyImproved T := by
  rw [newtonEnthalpyLinearization_def]; ring
/-- Synchronization with `tempOfEnthalpy` at equal temperatures. -/
theorem tempOfEnthalpy_newtonEnthalpyLinearization_self (p : ThermophysicalParams) (T : ℝ) :
    p.tempOfEnthalpy (newtonEnthalpyLinearization p T T) = T := by
  rw [newtonEnthalpyLinearization_self, p.tempOfEnthalpy_enthalpyImproved]
/-- Synchronization with `liquidFractionOfEnthalpy` at equal temperatures. -/
theorem liquidFractionOfEnthalpy_newtonEnthalpyLinearization_self (p : ThermophysicalParams)
    (T : ℝ) : p.liquidFractionOfEnthalpy (newtonEnthalpyLinearization p T T) =
      p.liquidFractionImproved T := by
  rw [newtonEnthalpyLinearization_self, p.liquidFractionOfEnthalpy_enthalpyImproved]

/-- Strict monotonicity of `newtonEnthalpyLinearization p T_old` in $T_{\mathrm{new}}$. -/
theorem strictMono_newtonEnthalpyLinearization (p : ThermophysicalParams) (T_old : ℝ) :
    StrictMono (newtonEnthalpyLinearization p T_old) := fun _ _ hT ↦ by
  rw [newtonEnthalpyLinearization_def, newtonEnthalpyLinearization_def]
  linarith [mul_lt_mul_of_pos_left hT (p.enthalpyDeriv_pos T_old)]
/-- Exact agreement of `newtonEnthalpyLinearization` with $h_2$ in the solid region. -/
theorem newtonEnthalpyLinearization_eq_of_lt_Tsol (p : ThermophysicalParams) {T_old T_new : ℝ}
    (h1 : T_old < p.Tsol) (h2 : T_new < p.Tsol) :
    newtonEnthalpyLinearization p T_old T_new = p.enthalpyImproved T_new := by
  rw [newtonEnthalpyLinearization_def, p.enthalpyImproved_of_lt h1, p.enthalpyDeriv_of_lt h1,
    p.enthalpyImproved_of_lt h2]; ring
/-- Exact agreement of `newtonEnthalpyLinearization` with $h_2$ in the liquid region. -/
theorem newtonEnthalpyLinearization_eq_of_Tliq_le (p : ThermophysicalParams) {T_old T_new : ℝ}
    (h1 : p.Tliq ≤ T_old) (h2 : p.Tliq ≤ T_new) :
    newtonEnthalpyLinearization p T_old T_new = p.enthalpyImproved T_new := by
  rw [newtonEnthalpyLinearization_def, p.enthalpyImproved_of_ge h1, p.enthalpyDeriv_of_ge h1,
    p.enthalpyImproved_of_ge h2]; ring

/-- Exact quadratic remainder formula for `newtonEnthalpyLinearization` on the mushy interval. -/
theorem enthalpyImproved_sub_newton_mushy_eq (p : ThermophysicalParams) {T_old T_new : ℝ}
    (h1 : T_old ∈ Ico p.Tsol p.Tliq) (h2 : T_new ∈ Icc p.Tsol p.Tliq) :
    p.enthalpyImproved T_new - newtonEnthalpyLinearization p T_old T_new =
      -(p.ρL * p.ρS * p.effectiveHeatCap * p.ρT /
        (p.mushyDensity T_old ^ 2 * p.mushyDensity T_new)) * (T_new - T_old) ^ 2 := by
  rw [newtonEnthalpyLinearization_def, p.enthalpyImproved_mushy_eq_simplified h1.1 h1.2.le,
    p.enthalpyImproved_mushy_eq_simplified h2.1 h2.2, p.enthalpyDeriv_of_mem h1.1 h1.2]
  have h₁ := (p.mushyDensity_pos h1.1 h1.2.le).ne'; have h₂ := (p.mushyDensity_pos h2.1 h2.2).ne'
  field_simp [h₁, h₂]; rw [p.mushyDensity_def T_old, p.mushyDensity_def T_new]; ring

/-- Uniform quadratic error bound for `newtonEnthalpyLinearization` across the mushy interval. -/
theorem abs_enthalpyImproved_sub_newton_mushy_le (p : ThermophysicalParams) {T_old T_new : ℝ}
    (h1 : T_old ∈ Ico p.Tsol p.Tliq) (h2 : T_new ∈ Icc p.Tsol p.Tliq) :
    |p.enthalpyImproved T_new - newtonEnthalpyLinearization p T_old T_new| ≤
      (p.ρL * p.ρS * p.effectiveHeatCap * |p.ρT| / min p.ρS p.ρL ^ 3) * (T_new - T_old) ^ 2 := by
  rw [enthalpyImproved_sub_newton_mushy_eq p h1 h2, abs_mul, abs_neg, abs_div]
  have hm_pos : 0 < min p.ρS p.ρL := lt_min p.hρS p.hρL
  have hden_pos := mul_pos (sq_pos_of_pos (p.mushyDensity_pos h1.1 h1.2.le))
    (p.mushyDensity_pos h2.1 h2.2)
  have hden_lo : min p.ρS p.ρL ^ 3 ≤ p.mushyDensity T_old ^ 2 * p.mushyDensity T_new := by
    have hsq := pow_le_pow_left₀ hm_pos.le (p.min_le_mushyDensity h1.1 h1.2.le) 2
    linarith [show min p.ρS p.ρL ^ 3 = min p.ρS p.ρL ^ 2 * min p.ρS p.ρL by ring,
      mul_le_mul hsq (p.min_le_mushyDensity h2.1 h2.2) hm_pos.le (sq_nonneg _)]
  have hpos := mul_pos (mul_pos p.hρL p.hρS) p.effectiveHeatCap_pos
  rw [abs_mul, abs_of_pos hpos, abs_of_pos hden_pos, abs_of_nonneg (sq_nonneg (T_new - T_old))]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
    (mul_nonneg hpos.le (abs_nonneg _)) (pow_pos hm_pos 3) hden_lo) (sq_nonneg _)
/-- Asymptotic quadratic Newton accuracy on $(T^{\mathrm{sol}}, T^{\mathrm{liq}})$. -/
theorem enthalpyImproved_sub_newton_isBigO (p : ThermophysicalParams) {T_old : ℝ}
    (hT : T_old ∈ Ioo p.Tsol p.Tliq) :
    (fun T_new ↦ p.enthalpyImproved T_new - newtonEnthalpyLinearization p T_old T_new) =O[𝓝 T_old]
      fun T_new ↦ (T_new - T_old) ^ 2 := by
  refine Asymptotics.isBigO_iff.mpr
    ⟨p.ρL * p.ρS * p.effectiveHeatCap * |p.ρT| / min p.ρS p.ρL ^ 3, ?_⟩
  filter_upwards [Icc_mem_nhds hT.1 hT.2] with T_new hT_new
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (T_new - T_old))] using
    abs_enthalpyImproved_sub_newton_mushy_le p ⟨hT.1.le, hT.2⟩ hT_new

end NewtonLinearization

/-! ### 2. Coupled Crank–Nicolson Discrete Momentum–Divergence Solver -/

section CoupledDiscreteSolver

/-- Coupled Crank–Nicolson discrete $x$-momentum operator on a 2D staggered grid. -/
noncomputable def coupledMomentumOpX (g : StaggeredGrid2D) (Δt : ℝ)
    (ρ_new Bd_x μc μn u v p : ZMod g.Nx × ZMod g.Ny → ℝ) (c : ZMod g.Nx × ZMod g.Ny) : ℝ :=
  (ρ_new c / Δt + Bd_x c) * u c - (1 / 2 : ℝ) * discreteViscousX g μc μn u v c +
    discreteGradX g p c
lemma coupledMomentumOpX_def (g : StaggeredGrid2D) (Δt : ℝ)
    (ρ_new Bd_x μc μn u v p : ZMod g.Nx × ZMod g.Ny → ℝ) (c : ZMod g.Nx × ZMod g.Ny) :
    coupledMomentumOpX g Δt ρ_new Bd_x μc μn u v p c = (ρ_new c / Δt + Bd_x c) * u c -
      (1 / 2 : ℝ) * discreteViscousX g μc μn u v c + discreteGradX g p c := by rfl

/-- Coupled Crank–Nicolson discrete $y$-momentum operator on a 2D staggered grid. -/
noncomputable def coupledMomentumOpY (g : StaggeredGrid2D) (Δt : ℝ)
    (ρ_new Bd_y μc μn u v p : ZMod g.Nx × ZMod g.Ny → ℝ) (c : ZMod g.Nx × ZMod g.Ny) : ℝ :=
  (ρ_new c / Δt + Bd_y c) * v c - (1 / 2 : ℝ) * discreteViscousY g μc μn u v c +
    discreteGradY g p c
lemma coupledMomentumOpY_def (g : StaggeredGrid2D) (Δt : ℝ)
    (ρ_new Bd_y μc μn u v p : ZMod g.Nx × ZMod g.Ny → ℝ) (c : ZMod g.Nx × ZMod g.Ny) :
    coupledMomentumOpY g Δt ρ_new Bd_y μc μn u v p c = (ρ_new c / Δt + Bd_y c) * v c -
      (1 / 2 : ℝ) * discreteViscousY g μc μn u v c + discreteGradY g p c := by rfl

private lemma discreteGrad_eq_zero_const (g : StaggeredGrid2D) {p : ZMod g.Nx × ZMod g.Ny → ℝ}
    (hx : ∀ c, discreteGradX g p c = 0) (hy : ∀ c, discreteGradY g p c = 0)
    (c₁ c₂ : ZMod g.Nx × ZMod g.Ny) : p c₁ = p c₂ := by
  have hX : ∀ j : ZMod g.Ny, ∀ k : ℕ, p ((k : ZMod g.Nx), j) = p (0, j) := fun j k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := (div_eq_zero_iff.mp (discreteGradX_def g p ((k + 1 : ℕ), j) ▸
        hx ((k + 1 : ℕ), j))).resolve_right g.hΔx.ne'
      rw [show ((k + 1 : ℕ) : ZMod g.Nx) - 1 = (k : ZMod g.Nx) by push_cast; ring] at h1; linarith
  have hY : ∀ k : ℕ, p (0, (k : ZMod g.Ny)) = p (0, 0) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := (div_eq_zero_iff.mp (discreteGradY_def g p (0, (k + 1 : ℕ)) ▸
        hy (0, (k + 1 : ℕ)))).resolve_right g.hΔy.ne'
      rw [show ((k + 1 : ℕ) : ZMod g.Ny) - 1 = (k : ZMod g.Ny) by push_cast; ring] at h1; linarith
  have h0 : ∀ c : ZMod g.Nx × ZMod g.Ny, p c = p (0, 0) := fun ⟨i, j⟩ ↦ by
    rw [← ZMod.natCast_zmod_val i, hX j i.val, ← ZMod.natCast_zmod_val j, hY j.val]
  rw [h0 c₁, h0 c₂]
private lemma gridInner_weighted_nonneg (g : StaggeredGrid2D) {w f : ZMod g.Nx × ZMod g.Ny → ℝ}
    (hw : ∀ c, 0 < w c) : 0 ≤ gridInner g f (fun c ↦ w c * f c) := by
  rw [gridInner_def]
  exact mul_nonneg (mul_nonneg (Finset.sum_nonneg fun c _ ↦ by
    have := hw c; nlinarith [sq_nonneg (f c)]) g.hΔx.le) g.hΔy.le
private lemma eq_zero_of_gridInner_weighted_eq_zero (g : StaggeredGrid2D)
    {w f : ZMod g.Nx × ZMod g.Ny → ℝ} (hw : ∀ c, 0 < w c)
    (hz : gridInner g f (fun c ↦ w c * f c) = 0) : f = 0 := by
  rw [gridInner_def] at hz
  have hsum := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right g.hΔy.ne')).resolve_right
    g.hΔx.ne'
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ ↦ by
    have := hw c; nlinarith [sq_nonneg (f c)])).mp hsum
  ext c; have heq : w c * f c ^ 2 = 0 := by linarith [hzero c (Finset.mem_univ c)]
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp heq).resolve_left (hw c).ne')
private lemma gridInner_linear_decomp (g : StaggeredGrid2D) (f w visc grad op :
    ZMod g.Nx × ZMod g.Ny → ℝ) (hop : ∀ c, op c = w c * f c - (1 / 2 : ℝ) * visc c + grad c) :
    gridInner g f op = gridInner g f (fun c ↦ w c * f c) -
      (1 / 2 : ℝ) * gridInner g f visc + gridInner g f grad := by
  have ht : ∀ c, f c * op c = f c * (w c * f c) - (1 / 2 : ℝ) * (f c * visc c) + f c * grad c :=
    fun c ↦ by rw [hop c]; ring
  rw [gridInner_def, gridInner_def, gridInner_def, gridInner_def]
  simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

/-- Kernel characterization of the coupled Crank–Nicolson discrete momentum and low-Mach
divergence system: any homogeneous solution $(\delta u, \delta v, \delta p)$ satisfies
$\delta u = 0$, $\delta v = 0$, and $\delta p$ spatially constant. -/
theorem coupledMomentum_kernel (g : StaggeredGrid2D) {Δt : ℝ} (hΔt : 0 < Δt)
    (ρx ρy Bd_x Bd_y μc μn δu δv δp : ZMod g.Nx × ZMod g.Ny → ℝ)
    (hρx : ∀ c, 0 < ρx c) (hρy : ∀ c, 0 < ρy c) (hBdx : ∀ c, 0 ≤ Bd_x c)
    (hBdy : ∀ c, 0 ≤ Bd_y c) (hμc : ∀ c, 0 ≤ μc c) (hμn : ∀ c, 0 ≤ μn c)
    (hX : ∀ c, coupledMomentumOpX g Δt ρx Bd_x μc μn δu δv δp c = 0)
    (hY : ∀ c, coupledMomentumOpY g Δt ρy Bd_y μc μn δu δv δp c = 0)
    (hdiv : ∀ c, discreteDiv g δu δv c = 0) : δu = 0 ∧ δv = 0 ∧ ∀ c₁ c₂, δp c₁ = δp c₂ := by
  have hpairX : gridInner g δu (coupledMomentumOpX g Δt ρx Bd_x μc μn δu δv δp) = 0 := by
    rw [gridInner_def]; simp [hX]
  have hpairY : gridInner g δv (coupledMomentumOpY g Δt ρy Bd_y μc μn δu δv δp) = 0 := by
    rw [gridInner_def]; simp [hY]
  have hgrad_pair : gridInner g δu (discreteGradX g δp) +
      gridInner g δv (discreteGradY g δp) = 0 := by
    have hgd := gridInner_discreteDiv_eq_neg_grad g δp δu δv
    have hd0 : gridInner g δp (discreteDiv g δu δv) = 0 := by rw [gridInner_def]; simp [hdiv]
    rw [gridInner_comm g δu, gridInner_comm g δv]; linarith
  have hexpX := gridInner_linear_decomp g δu (fun c ↦ ρx c / Δt + Bd_x c)
    (discreteViscousX g μc μn δu δv) (discreteGradX g δp) _
    (coupledMomentumOpX_def g Δt ρx Bd_x μc μn δu δv δp)
  have hexpY := gridInner_linear_decomp g δv (fun c ↦ ρy c / Δt + Bd_y c)
    (discreteViscousY g μc μn δu δv) (discreteGradY g δp) _
    (coupledMomentumOpY_def g Δt ρy Bd_y μc μn δu δv δp)
  have hwx : ∀ c, 0 < ρx c / Δt + Bd_x c :=
    fun c ↦ add_pos_of_pos_of_nonneg (div_pos (hρx c) hΔt) (hBdx c)
  have hwy : ∀ c, 0 < ρy c / Δt + Bd_y c :=
    fun c ↦ add_pos_of_pos_of_nonneg (div_pos (hρy c) hΔt) (hBdy c)
  have hux_nn := gridInner_weighted_nonneg g (f := δu) hwx
  have huy_nn := gridInner_weighted_nonneg g (f := δv) hwy
  have hvisc_nn : 0 ≤ (1 / 2 : ℝ) * (-(gridInner g δu (discreteViscousX g μc μn δu δv) +
      gridInner g δv (discreteViscousY g μc μn δu δv))) :=
    mul_nonneg (by norm_num) (gridInner_neg_discreteViscous_nonneg g μc μn δu δv hμc hμn)
  have hsum0 : gridInner g δu (fun c ↦ (ρx c / Δt + Bd_x c) * δu c) +
      gridInner g δv (fun c ↦ (ρy c / Δt + Bd_y c) * δv c) +
      (1 / 2 : ℝ) * (-(gridInner g δu (discreteViscousX g μc μn δu δv) +
        gridInner g δv (discreteViscousY g μc μn δu δv))) = 0 := by linarith
  obtain ⟨hux0, huy0⟩ := (add_eq_zero_iff_of_nonneg hux_nn huy_nn).mp
    ((add_eq_zero_iff_of_nonneg (add_nonneg hux_nn huy_nn) hvisc_nn).mp hsum0).1
  have hδu0 := eq_zero_of_gridInner_weighted_eq_zero g hwx hux0
  have hδv0 := eq_zero_of_gridInner_weighted_eq_zero g hwy huy0
  refine ⟨hδu0, hδv0, discreteGrad_eq_zero_const g (fun c ↦ ?_) (fun c ↦ ?_)⟩
  · have hc := hX c; rw [coupledMomentumOpX_def, hδu0, hδv0] at hc
    change _ - 1 / 2 * discreteViscousX g μc μn (fun _ ↦ 0) (fun _ ↦ 0) c + _ = 0 at hc
    rw [discreteViscousX_const] at hc; simp only [Pi.zero_apply] at hc; linarith
  · have hc := hY c; rw [coupledMomentumOpY_def, hδu0, hδv0] at hc
    change _ - 1 / 2 * discreteViscousY g μc μn (fun _ ↦ 0) (fun _ ↦ 0) c + _ = 0 at hc
    rw [discreteViscousY_const] at hc; simp only [Pi.zero_apply] at hc; linarith

private noncomputable def cellSumLinear (g : StaggeredGrid2D) :
    (ZMod g.Nx × ZMod g.Ny → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ c : ZMod g.Nx × ZMod g.Ny, f c
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.mul_sum]
private noncomputable def coupledStepLinearMap (g : StaggeredGrid2D) (Δt : ℝ)
    (ρx ρy Bd_x Bd_y μc μn : ZMod g.Nx × ZMod g.Ny → ℝ) :
    ((ZMod g.Nx × ZMod g.Ny → ℝ) × (ZMod g.Nx × ZMod g.Ny → ℝ) ×
      ↥(LinearMap.ker (cellSumLinear g))) →ₗ[ℝ]
      ((ZMod g.Nx × ZMod g.Ny → ℝ) × (ZMod g.Nx × ZMod g.Ny → ℝ) ×
        ↥(LinearMap.ker (cellSumLinear g))) where
  toFun w := (coupledMomentumOpX g Δt ρx Bd_x μc μn w.1 w.2.1 w.2.2.1,
    coupledMomentumOpY g Δt ρy Bd_y μc μn w.1 w.2.1 w.2.2.1,
    ⟨discreteDiv g w.1 w.2.1, sum_discreteDiv_eq_zero g w.1 w.2.1⟩)
  map_add' _ _ := by
    ext c <;> simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply,
      coupledMomentumOpX_def, coupledMomentumOpY_def, discreteViscousX_def, discreteViscousY_def,
      discreteGradX_def, discreteGradY_def, discreteDiv_def] <;> ring
  map_smul' _ _ := by
    ext c <;> simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, coupledMomentumOpX_def, coupledMomentumOpY_def,
      discreteViscousX_def, discreteViscousY_def, discreteGradX_def, discreteGradY_def,
      discreteDiv_def] <;> ring
private lemma coupledMomentumOpX_sub (g : StaggeredGrid2D) (Δt : ℝ)
    (ρx Bd_x μc μn u' v' p' u v p : ZMod g.Nx × ZMod g.Ny → ℝ) (c : ZMod g.Nx × ZMod g.Ny) :
    coupledMomentumOpX g Δt ρx Bd_x μc μn (u' - u) (v' - v) (p' - p) c =
      coupledMomentumOpX g Δt ρx Bd_x μc μn u' v' p' c -
        coupledMomentumOpX g Δt ρx Bd_x μc μn u v p c := by
  simp only [coupledMomentumOpX_def, discreteViscousX_def, discreteGradX_def, Pi.sub_apply]; ring
private lemma coupledMomentumOpY_sub (g : StaggeredGrid2D) (Δt : ℝ)
    (ρy Bd_y μc μn u' v' p' u v p : ZMod g.Nx × ZMod g.Ny → ℝ) (c : ZMod g.Nx × ZMod g.Ny) :
    coupledMomentumOpY g Δt ρy Bd_y μc μn (u' - u) (v' - v) (p' - p) c =
      coupledMomentumOpY g Δt ρy Bd_y μc μn u' v' p' c -
        coupledMomentumOpY g Δt ρy Bd_y μc μn u v p c := by
  simp only [coupledMomentumOpY_def, discreteViscousY_def, discreteGradY_def, Pi.sub_apply]; ring

/-- Existence and uniqueness (modulo zero-mean pressure) of the coupled discrete Crank–Nicolson
momentum and low-Mach velocity-divergence system for any compatible source
$\sum_c S_{\mathrm{div}}(c) = 0$. -/
theorem coupledMomentum_existsUnique_zeroMean (g : StaggeredGrid2D) {Δt : ℝ} (hΔt : 0 < Δt)
    (ρx ρy Bd_x Bd_y μc μn f_x f_y S_div : ZMod g.Nx × ZMod g.Ny → ℝ)
    (hρx : ∀ c, 0 < ρx c) (hρy : ∀ c, 0 < ρy c) (hBdx : ∀ c, 0 ≤ Bd_x c)
    (hBdy : ∀ c, 0 ≤ Bd_y c) (hμc : ∀ c, 0 ≤ μc c) (hμn : ∀ c, 0 ≤ μn c)
    (hS : ∑ c : ZMod g.Nx × ZMod g.Ny, S_div c = 0) :
    ∃ u v p : ZMod g.Nx × ZMod g.Ny → ℝ, (∑ c : ZMod g.Nx × ZMod g.Ny, p c = 0) ∧
      (∀ c, coupledMomentumOpX g Δt ρx Bd_x μc μn u v p c = f_x c) ∧
      (∀ c, coupledMomentumOpY g Δt ρy Bd_y μc μn u v p c = f_y c) ∧
      (∀ c, discreteDiv g u v c = S_div c) ∧
      ∀ u' v' p', (∀ c, coupledMomentumOpX g Δt ρx Bd_x μc μn u' v' p' c = f_x c) →
        (∀ c, coupledMomentumOpY g Δt ρy Bd_y μc μn u' v' p' c = f_y c) →
        (∀ c, discreteDiv g u' v' c = S_div c) →
        u' = u ∧ v' = v ∧ ∀ c, p' c - p c = p' (0, 0) - p (0, 0) := by
  let L := coupledStepLinearMap g Δt ρx ρy Bd_x Bd_y μc μn
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]; intro w hw
    obtain ⟨hu0, hv0, hp_const⟩ := coupledMomentum_kernel g hΔt ρx ρy Bd_x Bd_y μc μn w.1 w.2.1
      w.2.2.1 hρx hρy hBdx hBdy hμc hμn (fun c ↦ congrFun (congrArg Prod.fst hw) c)
      (fun c ↦ congrFun (congrArg (fun z ↦ z.2.1) hw) c)
      (fun c ↦ congrFun (congrArg Subtype.val (congrArg (fun z ↦ z.2.2) hw)) c)
    have hp0 : w.2.2.1 = 0 := funext fun c ↦ by
      have hcs : ∑ c' : ZMod g.Nx × ZMod g.Ny, w.2.2.1 c' =
          (Fintype.card (ZMod g.Nx × ZMod g.Ny) : ℝ) * w.2.2.1 c := by
        rw [Finset.sum_congr rfl fun c' _ ↦ hp_const c' c, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
      rw [show ∑ c' : ZMod g.Nx × ZMod g.Ny, w.2.2.1 c' = 0 from w.2.2.2] at hcs
      exact (mul_eq_zero.mp hcs.symm).resolve_left (Nat.cast_pos.mpr Fintype.card_pos).ne'
    exact Prod.ext hu0 (Prod.ext hv0 (Subtype.ext hp0))
  obtain ⟨⟨u, v, ⟨p, hp_mean⟩⟩, hsol⟩ :=
    (LinearMap.injective_iff_surjective.mp hinj) (f_x, f_y, ⟨S_div, hS⟩)
  have hX : ∀ c, coupledMomentumOpX g Δt ρx Bd_x μc μn u v p c = f_x c :=
    congrFun (congrArg Prod.fst hsol)
  have hY : ∀ c, coupledMomentumOpY g Δt ρy Bd_y μc μn u v p c = f_y c :=
    congrFun (congrArg (fun z ↦ z.2.1) hsol)
  have hD : ∀ c, discreteDiv g u v c = S_div c :=
    congrFun (congrArg Subtype.val (congrArg (fun z ↦ z.2.2) hsol))
  refine ⟨u, v, p, hp_mean, hX, hY, hD, fun u' v' p' hX' hY' hdiv' ↦ ?_⟩
  obtain ⟨hu_eq, hv_eq, hp_eq⟩ := coupledMomentum_kernel g hΔt ρx ρy Bd_x Bd_y μc μn
    (u' - u) (v' - v) (p' - p) hρx hρy hBdx hBdy hμc hμn
    (fun c ↦ by rw [coupledMomentumOpX_sub, hX' c, hX c, sub_self])
    (fun c ↦ by rw [coupledMomentumOpY_sub, hY' c, hY c, sub_self])
    (fun c ↦ by
      have h1 := hdiv' c; have h2 := hD c; rw [discreteDiv_def] at h1 h2 ⊢
      simp only [Pi.sub_apply, sub_div] at h1 h2 ⊢; linarith)
  exact ⟨sub_eq_zero.mp hu_eq, sub_eq_zero.mp hv_eq, fun c ↦ hp_eq c (0, 0)⟩

/-- Concrete unequal-density ($\rho^{\mathrm{S}} \ne \rho^{\mathrm{L}}$) non-vacuity witness for
`coupledMomentum_existsUnique_zeroMean` on a $2 \times 2$ staggered grid using `aluminumLowRatio`
($\rho^{\mathrm{S}} = 1350$, $\rho^{\mathrm{L}} = 2700$), spatially varying face densities,
positive Carman–Kozeny drag, positive cell and harmonic node viscosities, and a nonzero zero-sum
divergence source producing a genuinely non-uniform velocity solution. -/
theorem coupledMomentum_existsUnique_ne_density_witness :
    let p := (aluminumLowRatio 10 (by norm_num) (by norm_num)).toThermophysicalParams
    let g : StaggeredGrid2D :=
      { Nx := 2, Ny := 2, hNx := by norm_num, hNy := by norm_num,
        Δx := 1 / 2, Δy := 1 / 2, hΔx := by norm_num, hΔy := by norm_num }
    let Δt : ℝ := 1 / 10000
    let φ : ZMod g.Nx × ZMod g.Ny → ℝ :=
      fun c ↦ if c = (0, 0) then 0 else if c = (1, 1) then 1 else 1 / 2
    let ρx (c : ZMod g.Nx × ZMod g.Ny) := p.densityOfFraction ((φ (c.1 - 1, c.2) + φ c) / 2)
    let ρy (c : ZMod g.Nx × ZMod g.Ny) := p.densityOfFraction ((φ (c.1, c.2 - 1) + φ c) / 2)
    let Bd_x : ZMod g.Nx × ZMod g.Ny → ℝ :=
      fun c ↦ carmanKozenyDrag (ρx c / Δt) (1 / 1000) (1 - (φ (c.1 - 1, c.2) + φ c) / 2)
    let Bd_y : ZMod g.Nx × ZMod g.Ny → ℝ :=
      fun c ↦ carmanKozenyDrag (ρy c / Δt) (1 / 1000) (1 - (φ (c.1, c.2 - 1) + φ c) / 2)
    let μc : ZMod g.Nx × ZMod g.Ny → ℝ := fun _ ↦ 1 / 1000
    let μn : ZMod g.Nx × ZMod g.Ny → ℝ := nodeHarmonicVisc g μc
    let S_div : ZMod g.Nx × ZMod g.Ny → ℝ := fun c ↦ if c.1 = 0 then -1 else 1
    p.ρS ≠ p.ρL ∧ (∀ c, φ c ∈ Icc (0 : ℝ) 1) ∧
    p.densityOfFraction (φ (0, 0)) = p.ρS ∧ p.densityOfFraction (φ (1, 1)) = p.ρL ∧
    ρx (0, 0) ≠ ρx (0, 1) ∧ ρy (0, 0) ≠ ρy (1, 0) ∧
    (∀ c, 0 < ρx c) ∧ (∀ c, 0 < ρy c) ∧ (∀ c, 0 < Bd_x c) ∧ (∀ c, 0 < Bd_y c) ∧
    (∀ c, 0 < μc c) ∧ (∀ c, 0 < μn c) ∧ S_div ≠ 0 ∧ (∑ c : ZMod g.Nx × ZMod g.Ny, S_div c = 0) ∧
    ∃ u v pr : ZMod g.Nx × ZMod g.Ny → ℝ, (∑ c : ZMod g.Nx × ZMod g.Ny, pr c = 0) ∧
      (∀ c, coupledMomentumOpX g Δt ρx Bd_x μc μn u v pr c = 0) ∧
      (∀ c, coupledMomentumOpY g Δt ρy Bd_y μc μn u v pr c = 0) ∧
      (∀ c, discreteDiv g u v c = S_div c) ∧
      (u ≠ 0 ∨ v ≠ 0) ∧ ((∃ c, u c ≠ u (0, 0)) ∨ (∃ c, v c ≠ v (0, 0))) ∧
      ∀ u' v' pr', (∀ c, coupledMomentumOpX g Δt ρx Bd_x μc μn u' v' pr' c = 0) →
        (∀ c, coupledMomentumOpY g Δt ρy Bd_y μc μn u' v' pr' c = 0) →
        (∀ c, discreteDiv g u' v' c = S_div c) →
        u' = u ∧ v' = v ∧ ∀ c, pr' c - pr c = pr' (0, 0) - pr (0, 0) := by
  intro p g Δt φ ρx ρy Bd_x Bd_y μc μn S_div
  have hρS : p.ρS = 1350 := by
    change (aluminumLowRatio 10 _ _).ρS = 1350; rw [aluminumLowRatio_def, aluminumBase_ρS]
  have hρL : p.ρL = 2700 := by
    change (aluminumLowRatio 10 _ _).ρL = 2700; rw [aluminumLowRatio_def, aluminumBase_ρL]
  have hΔt : 0 < Δt := by norm_num [Δt]
  have hz01 : ((1 : ZMod 2) = 0) = False := eq_false (by decide)
  have hz10 : ((0 : ZMod 2) = 1) = False := eq_false (by decide)
  have hzm0 : (0 : ZMod 2) - 1 = 1 := by decide
  have hφ_mem : ∀ c, φ c ∈ Icc (0 : ℝ) 1 := fun _ ↦ by
    simp only [φ]; split_ifs <;> constructor <;> norm_num
  have hle_half : ∀ {c : ZMod g.Nx × ZMod g.Ny}, c ≠ (1, 1) → φ c ≤ 1 / 2 := fun hc ↦ by
    dsimp only [φ]; split_ifs <;> norm_num
  have hlt1 : ∀ {a b : ZMod g.Nx × ZMod g.Ny}, a ≠ b → (φ a + φ b) / 2 ∈ Ico (0 : ℝ) 1 := by
    intro a b hab; refine ⟨by linarith [(hφ_mem a).1, (hφ_mem b).1], ?_⟩
    by_cases ha : a = (1, 1)
    · linarith [(hφ_mem a).2, hle_half (ha ▸ hab.symm)]
    · linarith [(hφ_mem b).2, hle_half ha]
  have hφx : ∀ c, (φ (c.1 - 1, c.2) + φ c) / 2 ∈ Ico (0 : ℝ) 1 :=
    fun c ↦ hlt1 ((by decide : ∀ d : ZMod 2 × ZMod 2, (d.1 - 1, d.2) ≠ d) c)
  have hφy : ∀ c, (φ (c.1, c.2 - 1) + φ c) / 2 ∈ Ico (0 : ℝ) 1 :=
    fun c ↦ hlt1 ((by decide : ∀ d : ZMod 2 × ZMod 2, (d.1, d.2 - 1) ≠ d) c)
  have hρx_pos : ∀ c, 0 < ρx c := fun c ↦ p.densityOfFraction_pos (hφx c).1 (hφx c).2.le
  have hρy_pos : ∀ c, 0 < ρy c := fun c ↦ p.densityOfFraction_pos (hφy c).1 (hφy c).2.le
  have hBdx_pos : ∀ c, 0 < Bd_x c := fun c ↦ carmanKozenyDrag_pos_of_pos
    (div_pos (hρx_pos c) hΔt) (by norm_num) (sub_pos.mpr (hφx c).2) (by linarith [(hφx c).1])
  have hBdy_pos : ∀ c, 0 < Bd_y c := fun c ↦ carmanKozenyDrag_pos_of_pos
    (div_pos (hρy_pos c) hΔt) (by norm_num) (sub_pos.mpr (hφy c).2) (by linarith [(hφy c).1])
  have hμc_pos : ∀ c, 0 < μc c := fun _ ↦ by norm_num [μc]
  have hμn_pos : ∀ c, 0 < μn c := nodeHarmonicVisc_pos g μc hμc_pos
  have hS_ne : S_div ≠ 0 := fun h ↦ by have h0 := congrFun h (0, 0); simp [S_div] at h0
  have hsum2 : ∀ f : ZMod 2 → ℝ, ∑ i : ZMod 2, f i = f 0 + f 1 := Fin.sum_univ_two
  have hS_sum : ∑ c : ZMod g.Nx × ZMod g.Ny, S_div c = 0 := by
    rw [Fintype.sum_prod_type, hsum2, hsum2, hsum2]; simp only [S_div, hz01, ↓reduceIte]; norm_num
  obtain ⟨u, v, pr, hpr_mean, hX, hY, hD, huniq⟩ :=
    coupledMomentum_existsUnique_zeroMean g hΔt ρx ρy Bd_x Bd_y μc μn 0 0 S_div hρx_pos hρy_pos
      (fun c ↦ (hBdx_pos c).le) (fun c ↦ (hBdy_pos c).le) (fun c ↦ (hμc_pos c).le)
      (fun c ↦ (hμn_pos c).le) hS_sum
  have hnonunif : (∃ c, u c ≠ u (0, 0)) ∨ (∃ c, v c ≠ v (0, 0)) := by
    by_contra! hc; have hd0 : discreteDiv g u v (0, 0) = 0 := by
      rw [discreteDiv_def, hc.1 _, hc.2 _]; ring
    linarith [hD (0, 0), show S_div (0, 0) = -1 by simp [S_div]]
  have huv_ne : u ≠ 0 ∨ v ≠ 0 :=
    hnonunif.imp (fun ⟨_, hc⟩ hu ↦ hc (by simp [hu])) (fun ⟨_, hc⟩ hv ↦ hc (by simp [hv]))
  have hρx_ne : ρx (0, 0) ≠ ρx (0, 1) := by
    simp only [ρx, φ, p.densityOfFraction_def, hρS, hρL, Prod.mk.injEq, hz01, hz10, hzm0,
      and_self, and_false, false_and, ↓reduceIte]; norm_num
  have hρy_ne : ρy (0, 0) ≠ ρy (1, 0) := by
    simp only [ρy, φ, p.densityOfFraction_def, hρS, hρL, Prod.mk.injEq, hz01, hz10, hzm0,
      and_self, and_false, false_and, ↓reduceIte]; norm_num
  exact ⟨by rw [hρS, hρL]; norm_num, hφ_mem, by simp [φ], by simp [φ], hρx_ne, hρy_ne, hρx_pos,
    hρy_pos, hBdx_pos, hBdy_pos, hμc_pos, hμn_pos, hS_ne, hS_sum, u, v, pr, hpr_mean, hX, hY, hD,
    huv_ne, hnonunif, huniq⟩

end CoupledDiscreteSolver

/-! ### 3. Non-Periodic Discrete Divergence and Outflow Mass Balance -/

section NonPeriodicOutflow

/-- Non-periodic discrete divergence on `Fin g.Nx × ZMod g.Ny` (outflow in $x$, periodic $y$). -/
noncomputable def nonPeriodicDiscreteDiv (g : StaggeredGrid2D)
    (u : Fin (g.Nx + 1) → ZMod g.Ny → ℝ) (v : Fin g.Nx → ZMod g.Ny → ℝ)
    (i : Fin g.Nx) (j : ZMod g.Ny) : ℝ :=
  (u i.succ j - u i.castSucc j) / g.Δx + (v i (j + 1) - v i j) / g.Δy
lemma nonPeriodicDiscreteDiv_def (g : StaggeredGrid2D)
    (u : Fin (g.Nx + 1) → ZMod g.Ny → ℝ) (v : Fin g.Nx → ZMod g.Ny → ℝ)
    (i : Fin g.Nx) (j : ZMod g.Ny) : nonPeriodicDiscreteDiv g u v i j =
      (u i.succ j - u i.castSucc j) / g.Δx + (v i (j + 1) - v i j) / g.Δy := by rfl

private lemma fin_sum_sub_telescope (n : ℕ) (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  rw [Finset.sum_sub_distrib]; linarith [Fin.sum_univ_succ f, Fin.sum_univ_castSucc f]
/-- Telescoping discrete divergence identity on `Fin g.Nx × ZMod g.Ny` relating total cell
divergence to the net $x$-boundary outflow flux. -/
theorem sum_nonPeriodicDiscreteDiv_eq_outflow (g : StaggeredGrid2D)
    (u : Fin (g.Nx + 1) → ZMod g.Ny → ℝ) (v : Fin g.Nx → ZMod g.Ny → ℝ) :
    (∑ i : Fin g.Nx, ∑ j : ZMod g.Ny, nonPeriodicDiscreteDiv g u v i j) * g.Δx * g.Δy =
      (∑ j : ZMod g.Ny, (u (Fin.last g.Nx) j - u 0 j)) * g.Δy := by
  have hy : ∀ i : Fin g.Nx, ∑ j : ZMod g.Ny, (v i (j + 1) - v i j) / g.Δy = 0 := fun i ↦ by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Fintype.sum_equiv (Equiv.addRight 1)
      (fun j ↦ v i (j + 1)) (v i) (fun _ ↦ rfl), sub_self, zero_div]
  have hsum_div : ∑ i : Fin g.Nx, ∑ j : ZMod g.Ny, nonPeriodicDiscreteDiv g u v i j =
      (∑ j : ZMod g.Ny, (u (Fin.last g.Nx) j - u 0 j)) / g.Δx := by
    simp only [nonPeriodicDiscreteDiv_def, Finset.sum_add_distrib, hy, add_zero]
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_div]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ fin_sum_sub_telescope g.Nx (fun i ↦ u i j)
  have hΔx := g.hΔx.ne'; rw [hsum_div]; field_simp [hΔx]
/-- Non-periodic outflow mass balance on $[0, L] \times [0, W]$ with zero left-boundary flux at
$x = 0$: total domain mass change over $\Delta t \ne 0$ equals negated outflow flux times
$\Delta t$. -/
theorem nonPeriodic_mass_outflow_balance (g : StaggeredGrid2D) {Δt : ℝ} (hΔt : Δt ≠ 0)
    (ρ_old ρ_new : Fin g.Nx → ZMod g.Ny → ℝ)
    (mx : Fin (g.Nx + 1) → ZMod g.Ny → ℝ) (my : Fin g.Nx → ZMod g.Ny → ℝ)
    (hmass : ∀ i j, (ρ_new i j - ρ_old i j) / Δt + nonPeriodicDiscreteDiv g mx my i j = 0)
    (hleft : ∀ j : ZMod g.Ny, mx 0 j = 0) :
    (∑ i : Fin g.Nx, ∑ j : ZMod g.Ny, ρ_new i j) * g.Δx * g.Δy -
        (∑ i : Fin g.Nx, ∑ j : ZMod g.Ny, ρ_old i j) * g.Δx * g.Δy =
      -Δt * (∑ j : ZMod g.Ny, mx (Fin.last g.Nx) j) * g.Δy := by
  have hdiff (i) (j) : ρ_new i j - ρ_old i j = -Δt * nonPeriodicDiscreteDiv g mx my i j := by
    rw [← div_mul_cancel₀ (ρ_new i j - ρ_old i j) hΔt,
      eq_neg_of_add_eq_zero_left (hmass i j)]; ring
  have h1 : (∑ i : Fin g.Nx, ∑ j : ZMod g.Ny, ρ_new i j) -
      (∑ i : Fin g.Nx, ∑ j : ZMod g.Ny, ρ_old i j) =
      -Δt * ∑ i : Fin g.Nx, ∑ j : ZMod g.Ny, nonPeriodicDiscreteDiv g mx my i j := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_sub_distrib]]
    simp_rw [hdiff, ← Finset.mul_sum]
  have h2 := congrArg (Δt * ·) (sum_nonPeriodicDiscreteDiv_eq_outflow g mx my)
  simp_rw [hleft, sub_zero] at h2; rw [← sub_mul, ← sub_mul, h1]; linarith

end NonPeriodicOutflow

/-! ### 4. Benchmark Grids and Spatio-Temporal Refinement Schedules -/

section BenchmarkGrids

/-- Concrete $1280 \times 64$ benchmark staggered grid on $[0, 0.25] \times [0, 0.0125]$. -/
noncomputable def largeRatioBenchmarkGrid : StaggeredGrid2D :=
  { Nx := 1280, Ny := 64, hNx := by norm_num, hNy := by norm_num,
    Δx := (1 / 4 : ℝ) / 1280, Δy := (1 / 80 : ℝ) / 64, hΔx := by norm_num, hΔy := by norm_num }
lemma largeRatioBenchmarkGrid_def : largeRatioBenchmarkGrid =
    { Nx := 1280, Ny := 64, hNx := by norm_num, hNy := by norm_num, Δx := (1 / 4 : ℝ) / 1280,
      Δy := (1 / 80 : ℝ) / 64, hΔx := by norm_num, hΔy := by norm_num } := by rfl
@[simp] lemma largeRatioBenchmarkGrid_Nx : largeRatioBenchmarkGrid.Nx = 1280 := by rfl
@[simp] lemma largeRatioBenchmarkGrid_Ny : largeRatioBenchmarkGrid.Ny = 64 := by rfl
@[simp] lemma largeRatioBenchmarkGrid_Δx :
    largeRatioBenchmarkGrid.Δx = (1 / 4 : ℝ) / 1280 := by rfl
@[simp] lemma largeRatioBenchmarkGrid_Δy :
    largeRatioBenchmarkGrid.Δy = (1 / 80 : ℝ) / 64 := by rfl
/-- `largeRatioBenchmarkGrid` has isotropic square cells $\Delta x = \Delta y = 1 / 5120$. -/
theorem largeRatioBenchmarkGrid_dx_eq_dy :
    largeRatioBenchmarkGrid.Δx = largeRatioBenchmarkGrid.Δy := by simp; norm_num
/-- Domain extent of `largeRatioBenchmarkGrid`: $N_x \Delta x = 0.25$, $N_y \Delta y = 0.0125$. -/
theorem largeRatioBenchmarkGrid_domain_extent :
    (largeRatioBenchmarkGrid.Nx : ℝ) * largeRatioBenchmarkGrid.Δx = 1 / 4 ∧
      (largeRatioBenchmarkGrid.Ny : ℝ) * largeRatioBenchmarkGrid.Δy = 1 / 80 := by simp; norm_num

/-- Dyadic convergence grid family on $[0, 1] \times [0, 0.05]$. -/
noncomputable def matchedLowRefinementGrid (k : Fin 4) : StaggeredGrid2D :=
  { Nx := 320 * 2 ^ k.val, Ny := 16 * 2 ^ k.val, hNx := by positivity, hNy := by positivity,
    Δx := 1 / (320 * (2 : ℝ) ^ k.val), Δy := (5 / 100 : ℝ) / (16 * (2 : ℝ) ^ k.val),
    hΔx := by positivity, hΔy := by positivity }
lemma matchedLowRefinementGrid_def (k : Fin 4) : matchedLowRefinementGrid k =
    { Nx := 320 * 2 ^ k.val, Ny := 16 * 2 ^ k.val, hNx := by positivity, hNy := by positivity,
      Δx := 1 / (320 * (2 : ℝ) ^ k.val), Δy := (5 / 100 : ℝ) / (16 * (2 : ℝ) ^ k.val),
      hΔx := by positivity, hΔy := by positivity } := by rfl
@[simp] lemma matchedLowRefinementGrid_Nx (k : Fin 4) :
    (matchedLowRefinementGrid k).Nx = 320 * 2 ^ k.val := by rfl
@[simp] lemma matchedLowRefinementGrid_Ny (k : Fin 4) :
    (matchedLowRefinementGrid k).Ny = 16 * 2 ^ k.val := by rfl
@[simp] lemma matchedLowRefinementGrid_Δx (k : Fin 4) :
    (matchedLowRefinementGrid k).Δx = 1 / (320 * (2 : ℝ) ^ k.val) := by rfl
@[simp] lemma matchedLowRefinementGrid_Δy (k : Fin 4) :
    (matchedLowRefinementGrid k).Δy = (5 / 100 : ℝ) / (16 * (2 : ℝ) ^ k.val) := by rfl
/-- Isotropic cell width $\Delta x = \Delta y$ across `matchedLowRefinementGrid`. -/
theorem matchedLowRefinementGrid_dx_eq_dy (k : Fin 4) :
    (matchedLowRefinementGrid k).Δx = (matchedLowRefinementGrid k).Δy := by simp; ring
/-- Domain extent $[0, 1] \times [0, 0.05]$ across `matchedLowRefinementGrid`. -/
theorem matchedLowRefinementGrid_domain_extent (k : Fin 4) :
    ((matchedLowRefinementGrid k).Nx : ℝ) * (matchedLowRefinementGrid k).Δx = 1 ∧
      ((matchedLowRefinementGrid k).Ny : ℝ) * (matchedLowRefinementGrid k).Δy = 5 / 100 := by
  simp; constructor <;> field_simp [show (2 : ℝ) ^ k.val ≠ 0 by positivity]
/-- Spatial cell widths in `matchedLowRefinementGrid` halve across refinement levels. -/
theorem matchedLowRefinementGrid_halving (k : Fin 3) :
    (matchedLowRefinementGrid k.succ).Δx = (matchedLowRefinementGrid k.castSucc).Δx / 2 := by
  simp only [matchedLowRefinementGrid_Δx, Fin.val_succ, Fin.val_castSucc, pow_succ]; ring

/-- Dyadic convergence grid family on $[0, 0.25] \times [0, 0.0125]$. -/
noncomputable def largeRatioRefinementGrid (k : Fin 4) : StaggeredGrid2D :=
  { Nx := 320 * 2 ^ k.val, Ny := 16 * 2 ^ k.val, hNx := by positivity, hNy := by positivity,
    Δx := (1 / 4 : ℝ) / (320 * (2 : ℝ) ^ k.val), Δy := (1 / 80 : ℝ) / (16 * (2 : ℝ) ^ k.val),
    hΔx := by positivity, hΔy := by positivity }
lemma largeRatioRefinementGrid_def (k : Fin 4) : largeRatioRefinementGrid k =
    { Nx := 320 * 2 ^ k.val, Ny := 16 * 2 ^ k.val, hNx := by positivity, hNy := by positivity,
      Δx := (1 / 4 : ℝ) / (320 * (2 : ℝ) ^ k.val), Δy := (1 / 80 : ℝ) / (16 * (2 : ℝ) ^ k.val),
      hΔx := by positivity, hΔy := by positivity } := by rfl
@[simp] lemma largeRatioRefinementGrid_Nx (k : Fin 4) :
    (largeRatioRefinementGrid k).Nx = 320 * 2 ^ k.val := by rfl
@[simp] lemma largeRatioRefinementGrid_Ny (k : Fin 4) :
    (largeRatioRefinementGrid k).Ny = 16 * 2 ^ k.val := by rfl
@[simp] lemma largeRatioRefinementGrid_Δx (k : Fin 4) :
    (largeRatioRefinementGrid k).Δx = (1 / 4 : ℝ) / (320 * (2 : ℝ) ^ k.val) := by rfl
@[simp] lemma largeRatioRefinementGrid_Δy (k : Fin 4) :
    (largeRatioRefinementGrid k).Δy = (1 / 80 : ℝ) / (16 * (2 : ℝ) ^ k.val) := by rfl
/-- Isotropic cell width $\Delta x = \Delta y$ across `largeRatioRefinementGrid`. -/
theorem largeRatioRefinementGrid_dx_eq_dy (k : Fin 4) :
    (largeRatioRefinementGrid k).Δx = (largeRatioRefinementGrid k).Δy := by simp; ring
/-- Domain extent $[0, 0.25] \times [0, 0.0125]$ across `largeRatioRefinementGrid`. -/
theorem largeRatioRefinementGrid_domain_extent (k : Fin 4) :
    ((largeRatioRefinementGrid k).Nx : ℝ) * (largeRatioRefinementGrid k).Δx = 1 / 4 ∧
      ((largeRatioRefinementGrid k).Ny : ℝ) * (largeRatioRefinementGrid k).Δy = 1 / 80 := by
  simp; constructor <;> field_simp [show (2 : ℝ) ^ k.val ≠ 0 by positivity]
/-- Spatial cell widths in `largeRatioRefinementGrid` halve across refinement levels. -/
theorem largeRatioRefinementGrid_halving (k : Fin 3) :
    (largeRatioRefinementGrid k.succ).Δx = (largeRatioRefinementGrid k.castSucc).Δx / 2 := by
  simp only [largeRatioRefinementGrid_Δx, Fin.val_succ, Fin.val_castSucc, pow_succ]; ring

/-- Timestep schedule $\Delta t_k = 4 \times 10^{-4} / 2^k$ for matched- and low-ratio tests. -/
noncomputable def matchedLowRefinementDt (k : Fin 4) : ℝ := (4 / 10000 : ℝ) / (2 : ℝ) ^ k.val
lemma matchedLowRefinementDt_def (k : Fin 4) :
    matchedLowRefinementDt k = (4 / 10000 : ℝ) / (2 : ℝ) ^ k.val := by rfl
/-- Positivity of `matchedLowRefinementDt`. -/
theorem matchedLowRefinementDt_pos (k : Fin 4) : 0 < matchedLowRefinementDt k := by
  rw [matchedLowRefinementDt_def]; positivity
/-- Halving of `matchedLowRefinementDt` across successive refinement levels. -/
theorem matchedLowRefinementDt_halving (k : Fin 3) :
    matchedLowRefinementDt k.succ = matchedLowRefinementDt k.castSucc / 2 := by
  simp only [matchedLowRefinementDt_def, Fin.val_succ, Fin.val_castSucc, pow_succ]; ring
/-- Constant $\Delta t_k / \Delta x_k = 16 / 125$ CFL ratio on `matchedLowRefinementGrid`. -/
theorem matchedLowRefinement_cfl_ratio (k : Fin 4) :
    matchedLowRefinementDt k / (matchedLowRefinementGrid k).Δx = 16 / 125 := by
  rw [matchedLowRefinementDt_def, matchedLowRefinementGrid_Δx]
  field_simp [show (2 : ℝ) ^ k.val ≠ 0 by positivity]; norm_num

/-- Timestep schedule $\Delta t_k = 4 \times 10^{-6} / 2^k$ for large-density-ratio tests. -/
noncomputable def largeRatioRefinementDt (k : Fin 4) : ℝ := (4 / 1000000 : ℝ) / (2 : ℝ) ^ k.val
lemma largeRatioRefinementDt_def (k : Fin 4) :
    largeRatioRefinementDt k = (4 / 1000000 : ℝ) / (2 : ℝ) ^ k.val := by rfl
/-- Positivity of `largeRatioRefinementDt`. -/
theorem largeRatioRefinementDt_pos (k : Fin 4) : 0 < largeRatioRefinementDt k := by
  rw [largeRatioRefinementDt_def]; positivity
/-- Halving of `largeRatioRefinementDt` across successive refinement levels. -/
theorem largeRatioRefinementDt_halving (k : Fin 3) :
    largeRatioRefinementDt k.succ = largeRatioRefinementDt k.castSucc / 2 := by
  simp only [largeRatioRefinementDt_def, Fin.val_succ, Fin.val_castSucc, pow_succ]; ring
/-- Constant $\Delta t_k / \Delta x_k = 16 / 3125$ CFL ratio on `largeRatioRefinementGrid`. -/
theorem largeRatioRefinement_cfl_ratio (k : Fin 4) :
    largeRatioRefinementDt k / (largeRatioRefinementGrid k).Δx = 16 / 3125 := by
  rw [largeRatioRefinementDt_def, largeRatioRefinementGrid_Δx]
  field_simp [show (2 : ℝ) ^ k.val ≠ 0 by positivity]; norm_num

end BenchmarkGrids

end Papers.arxiv_2608_00960
