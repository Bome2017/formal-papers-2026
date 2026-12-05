module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogna Jaszczak-Dyka, Łukasz Płociniczak,
   "A Unified Model for Blood and Lymph Flow with Coupled Nonsmooth Biochemical Dynamics",
   arXiv:2603.00779, https://arxiv.org/abs/2603.00779. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.JumpCalculus
public import Mathlib.Algebra.Module.LinearMap.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonsmooth Biochemical Ca²⁺–NO Model: Parameters, Nondimensionalization, and Vector Fields

This module formalizes the dimensional and dimensionless $\mathrm{Ca}^{2+}$–$\mathrm{NO}$ kinetic
ODEs, parameter instances, planar state-space partition, and piecewise-smooth Filippov vector fields
from Section 3.1 and the start of Section 3.2 of Jaszczak-Dyka and Płociniczak
(`arXiv:2603.00779v1`).

## Main declarations

1. **Parameters, Heaviside switching (`heavisideStep`), and nondimensionalization**:
   - `BiochemicalParams`, `DimensionalBiochemParams`, `nondimensionalize`,
     `dimCaRHSWith`, `dimNORHSWith`, `dimCaRHS`, `dimNORHS`, `scaledCaRHSWith`, `scaledNORHSWith`,
     `scaledCaRHS`, `scaledNORHS`, `dimensional_ode_iff_scaled_ode_of_ne`,
     `dimensional_ode_iff_scaled_ode_of_inv_time`, `dimensional_ode_iff_scaled_ode`, and
     `dimensional_ode_iff_nonsmoothField`.
2. **Intended-domain parameter instances**:
   - `physiologicalParams`, `physiologicalDimensionalParams`, `bifurcationParams`,
     `bifurcationDemoParams`, `bifurcationDemoParams_0_5`, `bifurcationDemoParams_0_6`,
     `bifurcationDemoParams_0_8`, `bifurcationDemoParams_1_0`, and `bifurcationDemoParams_regimes`.
3. **Planar state space, switching regions, and piecewise-smooth vector fields**:
   - `positiveQuadrant`, `switchingFn`, `sigmaMinus`, `sigmaPlus`, `sigmaBoundary`,
     `regionPartition`, `pairwise_disjoint_regionPartition`,
     `disjoint_sigmaBoundary_regionPartition`, `positiveQuadrant_eq_union`, `fieldMinus`,
     `fieldPlus`, `fieldPair`, `nonsmoothField`, `scaledRHS_eq_nonsmoothField`, and
     `switchingNormal`.

## Source correspondence

- Specification source: `main.tex` (`arXiv:2603.00779v1`),
  Section 3.1, Section 3.2, and parameter tables in Sections 3.1 and 3.4.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2603_00779

/-! ### 1. Parameters, Heaviside Step, and Nondimensionalization -/

section ParametersAndScaling

/-- Dimensionless biochemical parameters `(α, β, γ, ζ)` for the coupled $\mathrm{Ca}^{2+}$–
$\mathrm{NO}$ system, all strictly positive. -/
@[ext]
structure BiochemicalParams where
  /-- Dimensionless $\mathrm{Ca}^{2+}$ degradation-to-$\mathrm{NO}$ decay rate ratio `α > 0`. -/
  α : ℝ
  /-- Dimensionless baseline plus stretch-activated $\mathrm{Ca}^{2+}$ influx rate `β > 0`. -/
  β : ℝ
  /-- Dimensionless threshold-activated $\mathrm{Ca}^{2+}$ channel influx rate `γ > 0`. -/
  γ : ℝ
  /-- Dimensionless shear-stress-induced $\mathrm{NO}$ production rate `ζ > 0`. -/
  ζ : ℝ
  /-- Positivity of `α`. -/
  hα : 0 < α
  /-- Positivity of `β`. -/
  hβ : 0 < β
  /-- Positivity of `γ`. -/
  hγ : 0 < γ
  /-- Positivity of `ζ`. -/
  hζ : 0 < ζ

namespace BiochemicalParams

@[simp] theorem α_pos (p : BiochemicalParams) : 0 < p.α := p.hα
@[simp] theorem β_pos (p : BiochemicalParams) : 0 < p.β := p.hβ
@[simp] theorem γ_pos (p : BiochemicalParams) : 0 < p.γ := p.hγ
@[simp] theorem ζ_pos (p : BiochemicalParams) : 0 < p.ζ := p.hζ

theorem α_ne_zero (p : BiochemicalParams) : p.α ≠ 0 := p.hα.ne'
theorem β_ne_zero (p : BiochemicalParams) : p.β ≠ 0 := p.hβ.ne'
theorem γ_ne_zero (p : BiochemicalParams) : p.γ ≠ 0 := p.hγ.ne'
theorem ζ_ne_zero (p : BiochemicalParams) : p.ζ ≠ 0 := p.hζ.ne'
theorem ζ_add_one_pos (p : BiochemicalParams) : 0 < p.ζ + 1 := by linarith [p.hζ]
theorem α_mul_ζ_add_one_pos (p : BiochemicalParams) : 0 < p.α * (p.ζ + 1) :=
  mul_pos p.hα p.ζ_add_one_pos

end BiochemicalParams

private lemma heavisideStep_mul_pos {a u : ℝ} (ha : 0 < a) :
    heavisideStep (a * u) = heavisideStep u := by
  by_cases hu : u < 0
  · rw [heavisideStep_of_neg hu, heavisideStep_of_neg (mul_neg_of_pos_of_neg ha hu)]
  · have hu' : 0 ≤ u := not_lt.mp hu
    rw [heavisideStep_of_nonneg hu', heavisideStep_of_nonneg (mul_nonneg ha.le hu')]

/-- Dimensional biophysical parameters for the $\mathrm{Ca}^{2+}$–$\mathrm{NO}$ kinetic ODEs
prior to nondimensionalization. -/
@[ext]
structure DimensionalBiochemParams where
  /-- $\mathrm{NO}$ degradation rate constant `kNOMinus > 0`. -/
  kNOMinus : ℝ
  /-- $\mathrm{NO}$ production rate constant `kNOPlus > 0`. -/
  kNOPlus : ℝ
  /-- $\mathrm{Ca}^{2+}$ degradation rate constant `kCaMinus > 0`. -/
  kCaMinus : ℝ
  /-- $\mathrm{Ca}^{2+}$ production rate constant `kCaPlus > 0`. -/
  kCaPlus : ℝ
  /-- Rate constant for $\mathrm{NO}$ inhibition of $\mathrm{Ca}^{2+}$ `m > 0`. -/
  m : ℝ
  /-- Mean vessel radius `R > 0`. -/
  R : ℝ
  /-- Critical radius activating stretch-activated channels `Rcrit > 0`. -/
  Rcrit : ℝ
  /-- Wall shear stress `τxx > 0`. -/
  τxx : ℝ
  /-- Reference shear stress activating $\mathrm{NO}$ production `τref > 0`. -/
  τref : ℝ
  /-- $\mathrm{Ca}^{2+}$ threshold activating shear-stress $\mathrm{NO}$ production. -/
  Cshear : ℝ
  /-- $\mathrm{Ca}^{2+}$ threshold activating calcium-dependent calcium channels. -/
  Ctresh : ℝ
  /-- Stretch-activated channel response function `S(R / Rcrit)`. -/
  S : ℝ → ℝ
  hkNOMinus : 0 < kNOMinus
  hkNOPlus : 0 < kNOPlus
  hkCaMinus : 0 < kCaMinus
  hkCaPlus : 0 < kCaPlus
  hm : 0 < m
  hR : 0 < R
  hRcrit : 0 < Rcrit
  hτxx : 0 < τxx
  hτref : 0 < τref
  hCshear : 0 < Cshear
  hCtresh : 0 < Ctresh
  hS : 0 ≤ S (R / Rcrit)

/-- Nondimensionalization map `DimensionalBiochemParams → BiochemicalParams` under
`C = Cshear * C̃`, `N = m⁻¹ * Ñ`, `t = (kNOMinus)⁻¹ * t̃`. -/
noncomputable def nondimensionalize (d : DimensionalBiochemParams) : BiochemicalParams where
  α := d.kCaMinus / d.kNOMinus
  β := d.kCaPlus * (1 + d.S (d.R / d.Rcrit)) / (d.kNOMinus * d.Cshear)
  γ := 10 * d.kCaPlus / (d.kNOMinus * d.Cshear)
  ζ := d.kNOPlus * d.m * (d.τxx / d.τref) / d.kNOMinus
  hα := div_pos d.hkCaMinus d.hkNOMinus
  hβ := div_pos (mul_pos d.hkCaPlus (by linarith [d.hS])) (mul_pos d.hkNOMinus d.hCshear)
  hγ := div_pos (mul_pos (by norm_num) d.hkCaPlus) (mul_pos d.hkNOMinus d.hCshear)
  hζ := div_pos (mul_pos (mul_pos d.hkNOPlus d.hm) (div_pos d.hτxx d.hτref)) d.hkNOMinus

@[simp, grind =]
theorem nondimensionalize_α (d : DimensionalBiochemParams) :
    (nondimensionalize d).α = d.kCaMinus / d.kNOMinus := rfl

@[simp, grind =]
theorem nondimensionalize_β (d : DimensionalBiochemParams) :
    (nondimensionalize d).β = d.kCaPlus * (1 + d.S (d.R / d.Rcrit)) / (d.kNOMinus * d.Cshear) :=
  rfl

@[simp, grind =]
theorem nondimensionalize_γ (d : DimensionalBiochemParams) :
    (nondimensionalize d).γ = 10 * d.kCaPlus / (d.kNOMinus * d.Cshear) := rfl

@[simp, grind =]
theorem nondimensionalize_ζ (d : DimensionalBiochemParams) :
    (nondimensionalize d).ζ = d.kNOPlus * d.m * (d.τxx / d.τref) / d.kNOMinus := rfl

/-- Right-hand side of the dimensional $\mathrm{Ca}^{2+}$ equation for a Heaviside step `H`. -/
noncomputable def dimCaRHSWith (H : ℝ → ℝ) (d : DimensionalBiochemParams) (N C : ℝ) : ℝ :=
  -d.kCaMinus * (1 + d.m * N) * C + d.kCaPlus + d.kCaPlus * d.S (d.R / d.Rcrit) +
    10 * d.kCaPlus * H (C - d.Ctresh)

/-- Right-hand side of the dimensional $\mathrm{NO}$ equation for a Heaviside step `H`. -/
noncomputable def dimNORHSWith (H : ℝ → ℝ) (d : DimensionalBiochemParams) (N C : ℝ) : ℝ :=
  -d.kNOMinus * N + H (C - d.Cshear) * d.kNOPlus * (d.τxx / d.τref)

/-- Right-hand side of the dimensional $\mathrm{Ca}^{2+}$ kinetic equation. -/
noncomputable def dimCaRHS (d : DimensionalBiochemParams) (N C : ℝ) : ℝ :=
  dimCaRHSWith heavisideStep d N C

/-- Right-hand side of the dimensional $\mathrm{NO}$ kinetic equation. -/
noncomputable def dimNORHS (d : DimensionalBiochemParams) (N C : ℝ) : ℝ :=
  dimNORHSWith heavisideStep d N C

/-- Right-hand side of the scaled $\mathrm{Ca}^{2+}$ equation for a Heaviside step `H`. -/
noncomputable def scaledCaRHSWith (H : ℝ → ℝ) (p : BiochemicalParams) (N C : ℝ) : ℝ :=
  -p.α * (1 + N) * C + p.β + p.γ * H (C - 1)

/-- Right-hand side of the scaled $\mathrm{NO}$ equation for a Heaviside step `H`. -/
noncomputable def scaledNORHSWith (H : ℝ → ℝ) (p : BiochemicalParams) (N C : ℝ) : ℝ :=
  -N + p.ζ * H (C - 1)

/-- Right-hand side of the dimensionless $\mathrm{Ca}^{2+}$ kinetic equation. -/
noncomputable def scaledCaRHS (p : BiochemicalParams) (N C : ℝ) : ℝ :=
  scaledCaRHSWith heavisideStep p N C

/-- Right-hand side of the dimensionless $\mathrm{NO}$ kinetic equation. -/
noncomputable def scaledNORHS (p : BiochemicalParams) (N C : ℝ) : ℝ :=
  scaledNORHSWith heavisideStep p N C

theorem dimCaRHSWith_def (H : ℝ → ℝ) (d : DimensionalBiochemParams) (N C : ℝ) :
    dimCaRHSWith H d N C = -d.kCaMinus * (1 + d.m * N) * C + d.kCaPlus +
      d.kCaPlus * d.S (d.R / d.Rcrit) + 10 * d.kCaPlus * H (C - d.Ctresh) := rfl

theorem dimNORHSWith_def (H : ℝ → ℝ) (d : DimensionalBiochemParams) (N C : ℝ) :
    dimNORHSWith H d N C = -d.kNOMinus * N + H (C - d.Cshear) * d.kNOPlus * (d.τxx / d.τref) := rfl

theorem scaledCaRHSWith_def (H : ℝ → ℝ) (p : BiochemicalParams) (N C : ℝ) :
    scaledCaRHSWith H p N C = -p.α * (1 + N) * C + p.β + p.γ * H (C - 1) := rfl

theorem scaledNORHSWith_def (H : ℝ → ℝ) (p : BiochemicalParams) (N C : ℝ) :
    scaledNORHSWith H p N C = -N + p.ζ * H (C - 1) := rfl

@[simp, grind =] theorem dimCaRHS_apply (d : DimensionalBiochemParams) (N C : ℝ) :
    dimCaRHS d N C = -d.kCaMinus * (1 + d.m * N) * C + d.kCaPlus +
      d.kCaPlus * d.S (d.R / d.Rcrit) + 10 * d.kCaPlus * heavisideStep (C - d.Ctresh) := rfl

@[simp, grind =] theorem dimNORHS_apply (d : DimensionalBiochemParams) (N C : ℝ) :
    dimNORHS d N C =
      -d.kNOMinus * N + heavisideStep (C - d.Cshear) * d.kNOPlus * (d.τxx / d.τref) := rfl

@[simp, grind =] theorem scaledCaRHS_apply (p : BiochemicalParams) (N C : ℝ) :
    scaledCaRHS p N C = -p.α * (1 + N) * C + p.β + p.γ * heavisideStep (C - 1) := rfl

@[simp, grind =] theorem scaledNORHS_apply (p : BiochemicalParams) (N C : ℝ) :
    scaledNORHS p N C = -N + p.ζ * heavisideStep (C - 1) := rfl

private lemma heaviside_eq_of_pos_scale {H : ℝ → ℝ}
    (hH_neg : ∀ u < 0, H u = 0) (hH_pos : ∀ u > 0, H u = 1)
    {a u : ℝ} (ha : 0 < a) (hu : u ≠ 0) : H (a * u) = H u := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · rw [hH_neg u hlt, hH_neg (a * u) (mul_neg_of_pos_of_neg ha hlt)]
  · rw [hH_pos u hgt, hH_pos (a * u) (mul_pos ha hgt)]

private lemma dimCaRHSWith_eq_scaled {H : ℝ → ℝ} (d : DimensionalBiochemParams)
    (hCtresh : d.Ctresh = d.Cshear) (N C : ℝ)
    (hH : H (d.Cshear * C - d.Cshear) = H (C - 1)) :
    dimCaRHSWith H d (d.m⁻¹ * N) (d.Cshear * C) =
      d.Cshear * d.kNOMinus * scaledCaRHSWith H (nondimensionalize d) N C := by
  have hkNO : d.kNOMinus ≠ 0 := d.hkNOMinus.ne'
  have hCs : d.Cshear ≠ 0 := d.hCshear.ne'
  have hm : d.m ≠ 0 := d.hm.ne'
  rw [dimCaRHSWith_def, scaledCaRHSWith_def, hCtresh, hH,
    nondimensionalize_α, nondimensionalize_β, nondimensionalize_γ]
  field_simp [hkNO, hCs, hm]; ring

private lemma dimNORHSWith_eq_scaled {H : ℝ → ℝ} (d : DimensionalBiochemParams) (N C : ℝ)
    (hH : H (d.Cshear * C - d.Cshear) = H (C - 1)) :
    dimNORHSWith H d (d.m⁻¹ * N) (d.Cshear * C) =
      d.m⁻¹ * d.kNOMinus * scaledNORHSWith H (nondimensionalize d) N C := by
  have hkNO : d.kNOMinus ≠ 0 := d.hkNOMinus.ne'
  have hm : d.m ≠ 0 := d.hm.ne'
  rw [dimNORHSWith_def, scaledNORHSWith_def, hH, nondimensionalize_ζ]
  field_simp [hkNO, hm]

/-- Pointwise scaling identity for the $\mathrm{Ca}^{2+}$ right-hand side under `C = Cshear * C̃`,
`N = m⁻¹ * Ñ` when `Ctresh = Cshear`. -/
theorem dimCaRHS_eq_scaledCaRHS (d : DimensionalBiochemParams) (hCtresh : d.Ctresh = d.Cshear)
    (N C : ℝ) :
    dimCaRHS d (d.m⁻¹ * N) (d.Cshear * C) =
      d.Cshear * d.kNOMinus * scaledCaRHS (nondimensionalize d) N C :=
  dimCaRHSWith_eq_scaled d hCtresh N C <| by
    rw [show d.Cshear * C - d.Cshear = d.Cshear * (C - 1) by ring]
    exact heavisideStep_mul_pos d.hCshear

/-- Pointwise scaling identity for the $\mathrm{NO}$ right-hand side under `C = Cshear * C̃`,
`N = m⁻¹ * Ñ`. -/
theorem dimNORHS_eq_scaledNORHS (d : DimensionalBiochemParams) (N C : ℝ) :
    dimNORHS d (d.m⁻¹ * N) (d.Cshear * C) =
      d.m⁻¹ * d.kNOMinus * scaledNORHS (nondimensionalize d) N C :=
  dimNORHSWith_eq_scaled d N C <| by
    rw [show d.Cshear * C - d.Cshear = d.Cshear * (C - 1) by ring]
    exact heavisideStep_mul_pos d.hCshear

private lemma hasDerivAt_rescaled_iff {a k t : ℝ} (ha : 0 < a) (hk : 0 < k)
    {f g : ℝ → ℝ} (hfg : ∀ s, f s = a * g (k * s)) {v : ℝ} :
    HasDerivAt f (a * k * v) t ↔ HasDerivAt g v (k * t) := by
  constructor
  · intro hf
    have hg_eq : g = fun τ ↦ a⁻¹ * f (k⁻¹ * τ) := by
      ext τ; rw [hfg (k⁻¹ * τ), mul_inv_cancel_left₀ hk.ne', inv_mul_cancel_left₀ ha.ne']
    rw [hg_eq]
    have hmul : HasDerivAt (fun τ : ℝ ↦ k⁻¹ * τ) k⁻¹ (k * t) := by
      simpa using (hasDerivAt_id (k * t)).const_mul k⁻¹
    have hf' : HasDerivAt f (a * k * v) (k⁻¹ * (k * t)) := by
      simpa [inv_mul_cancel_left₀ hk.ne'] using hf
    refine ((hf'.comp (k * t) hmul).const_mul a⁻¹).congr_deriv ?_
    field_simp [ha.ne', hk.ne']
  · intro hg
    have hf_eq : f = fun s ↦ a * g (k * s) := funext hfg
    rw [hf_eq]
    have hmul : HasDerivAt (fun s : ℝ ↦ k * s) k t := by simpa using (hasDerivAt_id t).const_mul k
    exact ((hg.comp t hmul).const_mul a).congr_deriv (by ring)

/-- Exact equivalence between the dimensional $\mathrm{Ca}^{2+}$–$\mathrm{NO}$ ODEs and the
scaled ODEs for any Heaviside step realization `H` when `C t ≠ d.Cshear` and
`d.Ctresh = d.Cshear`, under `C(t) = Cshear * C̃(kNOMinus * t)` and
`N(t) = m⁻¹ * Ñ(kNOMinus * t)`. -/
theorem dimensional_ode_iff_scaled_ode_of_ne {H : ℝ → ℝ}
    (hH_neg : ∀ u < 0, H u = 0) (hH_pos : ∀ u > 0, H u = 1)
    (d : DimensionalBiochemParams) (hCtresh : d.Ctresh = d.Cshear)
    {C N Cs Ns : ℝ → ℝ}
    (hC : ∀ t, C t = d.Cshear * Cs (d.kNOMinus * t))
    (hN : ∀ t, N t = d.m⁻¹ * Ns (d.kNOMinus * t))
    {t : ℝ} (ht_ne : C t ≠ d.Cshear) :
    let p := nondimensionalize d;
    let ts := d.kNOMinus * t;
    (HasDerivAt C (dimCaRHSWith H d (N t) (C t)) t ∧
      HasDerivAt N (dimNORHSWith H d (N t) (C t)) t) ↔
    (HasDerivAt Cs (scaledCaRHSWith H p (Ns ts) (Cs ts)) ts ∧
      HasDerivAt Ns (scaledNORHSWith H p (Ns ts) (Cs ts)) ts) := by
  intro p ts
  have hCs_ne : Cs ts - 1 ≠ 0 := by
    intro hzero; apply ht_ne; rw [hC t, show Cs ts = 1 by linarith, mul_one]
  have hH : H (d.Cshear * Cs ts - d.Cshear) = H (Cs ts - 1) := by
    rw [show d.Cshear * Cs ts - d.Cshear = d.Cshear * (Cs ts - 1) by ring]
    exact heaviside_eq_of_pos_scale hH_neg hH_pos d.hCshear hCs_ne
  rw [hC t, hN t, dimCaRHSWith_eq_scaled d hCtresh (Ns ts) (Cs ts) hH,
    dimNORHSWith_eq_scaled d (Ns ts) (Cs ts) hH]
  exact and_congr (hasDerivAt_rescaled_iff d.hCshear d.hkNOMinus hC)
    (hasDerivAt_rescaled_iff (inv_pos.mpr d.hm) d.hkNOMinus hN)

/-- Inverse-time parameterization form `t = (kNOMinus)⁻¹ * ts` of
`dimensional_ode_iff_scaled_ode_of_ne`. -/
theorem dimensional_ode_iff_scaled_ode_of_inv_time {H : ℝ → ℝ}
    (hH_neg : ∀ u < 0, H u = 0) (hH_pos : ∀ u > 0, H u = 1)
    (d : DimensionalBiochemParams) (hCtresh : d.Ctresh = d.Cshear)
    {C N Cs Ns : ℝ → ℝ}
    (hC : ∀ ts, C (d.kNOMinus⁻¹ * ts) = d.Cshear * Cs ts)
    (hN : ∀ ts, N (d.kNOMinus⁻¹ * ts) = d.m⁻¹ * Ns ts)
    {ts : ℝ} (ht_ne : C (d.kNOMinus⁻¹ * ts) ≠ d.Cshear) :
    let p := nondimensionalize d;
    let t := d.kNOMinus⁻¹ * ts;
    (HasDerivAt C (dimCaRHSWith H d (N t) (C t)) t ∧
      HasDerivAt N (dimNORHSWith H d (N t) (C t)) t) ↔
    (HasDerivAt Cs (scaledCaRHSWith H p (Ns ts) (Cs ts)) ts ∧
      HasDerivAt Ns (scaledNORHSWith H p (Ns ts) (Cs ts)) ts) := by
  have hkNO : d.kNOMinus ≠ 0 := d.hkNOMinus.ne'
  have hC' : ∀ s, C s = d.Cshear * Cs (d.kNOMinus * s) := fun s ↦ by
    simpa [inv_mul_cancel_left₀ hkNO] using hC (d.kNOMinus * s)
  have hN' : ∀ s, N s = d.m⁻¹ * Ns (d.kNOMinus * s) := fun s ↦ by
    simpa [inv_mul_cancel_left₀ hkNO] using hN (d.kNOMinus * s)
  simpa [mul_inv_cancel_left₀ hkNO] using
    dimensional_ode_iff_scaled_ode_of_ne hH_neg hH_pos d hCtresh hC' hN' ht_ne

/-- Exact equivalence between the dimensional $\mathrm{Ca}^{2+}$–$\mathrm{NO}$ ODEs and the
scaled ODEs under `C(t) = Cshear * Cs(kNOMinus * t)` and `N(t) = m⁻¹ * Ns(kNOMinus * t)` when
`Ctresh = Cshear`. -/
theorem dimensional_ode_iff_scaled_ode (d : DimensionalBiochemParams)
    (hCtresh : d.Ctresh = d.Cshear) {C N Cs Ns : ℝ → ℝ}
    (hC : ∀ t, C t = d.Cshear * Cs (d.kNOMinus * t))
    (hN : ∀ t, N t = d.m⁻¹ * Ns (d.kNOMinus * t)) (t : ℝ) :
    let p := nondimensionalize d;
    let ts := d.kNOMinus * t;
    (HasDerivAt C (dimCaRHS d (N t) (C t)) t ∧
      HasDerivAt N (dimNORHS d (N t) (C t)) t) ↔
    (HasDerivAt Cs (scaledCaRHS p (Ns ts) (Cs ts)) ts ∧
      HasDerivAt Ns (scaledNORHS p (Ns ts) (Cs ts)) ts) := by
  intro p ts
  rw [hC t, hN t, dimCaRHS_eq_scaledCaRHS d hCtresh (Ns ts) (Cs ts),
    dimNORHS_eq_scaledNORHS d (Ns ts) (Cs ts)]
  exact and_congr (hasDerivAt_rescaled_iff d.hCshear d.hkNOMinus hC)
    (hasDerivAt_rescaled_iff (inv_pos.mpr d.hm) d.hkNOMinus hN)

end ParametersAndScaling

/-! ### 2. Concrete Intended-Domain Parameter Instances -/

section ConcreteParams

/-- Physiological dimensionless parameters from Table 2:
`α = 5.01`, `β = 6.23`, `γ = 3.33`, `ζ = 1.07`. -/
def physiologicalParams : BiochemicalParams where
  α := 5.01; β := 6.23; γ := 3.33; ζ := 1.07
  hα := by norm_num
  hβ := by norm_num
  hγ := by norm_num
  hζ := by norm_num

@[simp] theorem physiologicalParams_α : physiologicalParams.α = 5.01 := rfl
@[simp] theorem physiologicalParams_β : physiologicalParams.β = 6.23 := rfl
@[simp] theorem physiologicalParams_γ : physiologicalParams.γ = 3.33 := rfl
@[simp] theorem physiologicalParams_ζ : physiologicalParams.ζ = 1.07 := rfl

/-- Physiological dimensional parameter set from Table 1 with Hill-type stretch activation
`S(r) = r ^ 11`. -/
def physiologicalDimensionalParams : DimensionalBiochemParams where
  kNOMinus := 75.1; kNOPlus := 20; kCaMinus := 375.9; kCaPlus := 2.5
  m := 0.5; R := 1; Rcrit := 0.77; τxx := 1; τref := 0.1
  Cshear := 0.1; Ctresh := 0.1; S := fun r ↦ r ^ 11
  hkNOMinus := by norm_num
  hkNOPlus := by norm_num
  hkCaMinus := by norm_num
  hkCaPlus := by norm_num
  hm := by norm_num
  hR := by norm_num
  hRcrit := by norm_num
  hτxx := by norm_num
  hτref := by norm_num
  hCshear := by norm_num
  hCtresh := by norm_num
  hS := by positivity

@[simp] theorem physiologicalDimensionalParams_kNOMinus :
    physiologicalDimensionalParams.kNOMinus = 75.1 := rfl
@[simp] theorem physiologicalDimensionalParams_kNOPlus :
    physiologicalDimensionalParams.kNOPlus = 20 := rfl
@[simp] theorem physiologicalDimensionalParams_kCaMinus :
    physiologicalDimensionalParams.kCaMinus = 375.9 := rfl
@[simp] theorem physiologicalDimensionalParams_kCaPlus :
    physiologicalDimensionalParams.kCaPlus = 2.5 := rfl
@[simp] theorem physiologicalDimensionalParams_m :
    physiologicalDimensionalParams.m = 0.5 := rfl
@[simp] theorem physiologicalDimensionalParams_R :
    physiologicalDimensionalParams.R = 1 := rfl
@[simp] theorem physiologicalDimensionalParams_Rcrit :
    physiologicalDimensionalParams.Rcrit = 0.77 := rfl
@[simp] theorem physiologicalDimensionalParams_τxx :
    physiologicalDimensionalParams.τxx = 1 := rfl
@[simp] theorem physiologicalDimensionalParams_τref :
    physiologicalDimensionalParams.τref = 0.1 := rfl
@[simp] theorem physiologicalDimensionalParams_Cshear :
    physiologicalDimensionalParams.Cshear = 0.1 := rfl
@[simp] theorem physiologicalDimensionalParams_Ctresh :
    physiologicalDimensionalParams.Ctresh = 0.1 := rfl
@[simp] theorem physiologicalDimensionalParams_S (r : ℝ) :
    physiologicalDimensionalParams.S r = r ^ 11 := rfl

/-- Parameterized bifurcation family `(β, γ)` with fixed `α = 0.3`, `ζ = 2`. -/
def bifurcationParams (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) : BiochemicalParams where
  α := 0.3; β := β; γ := γ; ζ := 2
  hα := by norm_num
  hβ := hβ
  hγ := hγ
  hζ := by norm_num

@[simp] theorem bifurcationParams_α (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) :
    (bifurcationParams β γ hβ hγ).α = 0.3 := rfl
@[simp] theorem bifurcationParams_β (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) :
    (bifurcationParams β γ hβ hγ).β = β := rfl
@[simp] theorem bifurcationParams_γ (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) :
    (bifurcationParams β γ hβ hγ).γ = γ := rfl
@[simp] theorem bifurcationParams_ζ (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) :
    (bifurcationParams β γ hβ hγ).ζ = 2 := rfl

/-- Bifurcation demonstration parameters with `α = 0.3`, `β = 1`, `ζ = 2`, and `γ > 0`. -/
def bifurcationDemoParams (γ : ℝ) (hγ : 0 < γ) : BiochemicalParams :=
  bifurcationParams 1 γ zero_lt_one hγ

@[simp] theorem bifurcationDemoParams_α (γ : ℝ) (hγ : 0 < γ) :
    (bifurcationDemoParams γ hγ).α = 0.3 := rfl
@[simp] theorem bifurcationDemoParams_β (γ : ℝ) (hγ : 0 < γ) :
    (bifurcationDemoParams γ hγ).β = 1 := rfl
@[simp] theorem bifurcationDemoParams_γ (γ : ℝ) (hγ : 0 < γ) :
    (bifurcationDemoParams γ hγ).γ = γ := rfl
@[simp] theorem bifurcationDemoParams_ζ (γ : ℝ) (hγ : 0 < γ) :
    (bifurcationDemoParams γ hγ).ζ = 2 := rfl

/-- Bifurcation demonstration parameters at `γ = 0.5` (`0 < γ < α * ζ`). -/
def bifurcationDemoParams_0_5 : BiochemicalParams := bifurcationDemoParams 0.5 (by norm_num)

/-- Bifurcation demonstration parameters at `γ = 0.6` (`γ = α * ζ`). -/
def bifurcationDemoParams_0_6 : BiochemicalParams := bifurcationDemoParams 0.6 (by norm_num)

/-- Bifurcation demonstration parameters at `γ = 0.8` (`α * ζ < γ < α * (ζ + 1)`). -/
def bifurcationDemoParams_0_8 : BiochemicalParams := bifurcationDemoParams 0.8 (by norm_num)

/-- Bifurcation demonstration parameters at `γ = 1.0` (`α * (ζ + 1) < γ`). -/
def bifurcationDemoParams_1_0 : BiochemicalParams := bifurcationDemoParams 1 (by norm_num)

/-- Verification of the four bifurcation sub-regimes for `γ ∈ {0.5, 0.6, 0.8, 1.0}` at
`α = 0.3`, `ζ = 2`. -/
theorem bifurcationDemoParams_regimes :
    (0 < bifurcationDemoParams_0_5.γ ∧
      bifurcationDemoParams_0_5.γ < bifurcationDemoParams_0_5.α * bifurcationDemoParams_0_5.ζ) ∧
    (bifurcationDemoParams_0_6.γ = bifurcationDemoParams_0_6.α * bifurcationDemoParams_0_6.ζ) ∧
    (bifurcationDemoParams_0_8.α * bifurcationDemoParams_0_8.ζ < bifurcationDemoParams_0_8.γ ∧
      bifurcationDemoParams_0_8.γ <
        bifurcationDemoParams_0_8.α * (bifurcationDemoParams_0_8.ζ + 1)) ∧
    (bifurcationDemoParams_1_0.α * (bifurcationDemoParams_1_0.ζ + 1) <
      bifurcationDemoParams_1_0.γ) := by
  simp only [bifurcationDemoParams_0_5, bifurcationDemoParams_0_6, bifurcationDemoParams_0_8,
    bifurcationDemoParams_1_0, bifurcationDemoParams_α, bifurcationDemoParams_γ,
    bifurcationDemoParams_ζ]
  norm_num

end ConcreteParams

/-! ### 3. Planar State Space, Regions, and Nonsmooth Vector Field -/

section StateSpaceAndFields

/-- Positive quadrant `ℝ₊² = {x = (N, C) | 0 ≤ N ∧ 0 ≤ C}` in `ℝ × ℝ`. -/
def positiveQuadrant : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ 0 ≤ x.2}

theorem positiveQuadrant_def : positiveQuadrant = {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2} := rfl

@[simp, grind =] theorem mem_positiveQuadrant_iff {x : ℝ × ℝ} :
    x ∈ positiveQuadrant ↔ 0 ≤ x.1 ∧ 0 ≤ x.2 := Iff.rfl

/-- Smooth switching function `H(N, C) = C - 1`. -/
def switchingFn (x : ℝ × ℝ) : ℝ := x.2 - 1

theorem switchingFn_def : switchingFn = fun x : ℝ × ℝ ↦ x.2 - 1 := rfl

@[simp, grind =] theorem switchingFn_apply (x : ℝ × ℝ) : switchingFn x = x.2 - 1 := rfl

/-- Sub-threshold region `Σ⁻ = {x ∈ ℝ₊² | H(x) < 0}`. -/
def sigmaMinus : Set (ℝ × ℝ) := {x | x ∈ positiveQuadrant ∧ switchingFn x < 0}

theorem sigmaMinus_def : sigmaMinus = {x : ℝ × ℝ | x ∈ positiveQuadrant ∧ switchingFn x < 0} :=
  rfl

@[simp, grind =] theorem mem_sigmaMinus_iff {x : ℝ × ℝ} :
    x ∈ sigmaMinus ↔ x ∈ positiveQuadrant ∧ switchingFn x < 0 := Iff.rfl

/-- Supra-threshold region `Σ⁺ = {x ∈ ℝ₊² | 0 < H(x)}`. -/
def sigmaPlus : Set (ℝ × ℝ) := {x | x ∈ positiveQuadrant ∧ 0 < switchingFn x}

theorem sigmaPlus_def : sigmaPlus = {x : ℝ × ℝ | x ∈ positiveQuadrant ∧ 0 < switchingFn x} := rfl

@[simp, grind =] theorem mem_sigmaPlus_iff {x : ℝ × ℝ} :
    x ∈ sigmaPlus ↔ x ∈ positiveQuadrant ∧ 0 < switchingFn x := Iff.rfl

/-- Switching manifold `Σ = {x ∈ ℝ₊² | H(x) = 0}`. -/
def sigmaBoundary : Set (ℝ × ℝ) := {x | x ∈ positiveQuadrant ∧ switchingFn x = 0}

theorem sigmaBoundary_def :
    sigmaBoundary = {x : ℝ × ℝ | x ∈ positiveQuadrant ∧ switchingFn x = 0} := rfl

@[simp, grind =] theorem mem_sigmaBoundary_iff {x : ℝ × ℝ} :
    x ∈ sigmaBoundary ↔ x ∈ positiveQuadrant ∧ switchingFn x = 0 := Iff.rfl

/-- Indexed region partition `false ↦ Σ⁻`, `true ↦ Σ⁺`. -/
def regionPartition (b : Bool) : Set (ℝ × ℝ) := if b then sigmaPlus else sigmaMinus

theorem regionPartition_def (b : Bool) :
    regionPartition b = if b then sigmaPlus else sigmaMinus := rfl

@[simp, grind =] theorem regionPartition_apply (b : Bool) :
    regionPartition b = if b then sigmaPlus else sigmaMinus := rfl

theorem regionPartition_false : regionPartition false = sigmaMinus := rfl
theorem regionPartition_true : regionPartition true = sigmaPlus := rfl

theorem mem_regionPartition_iff {b : Bool} {x : ℝ × ℝ} :
    x ∈ regionPartition b ↔ x ∈ if b then sigmaPlus else sigmaMinus := Iff.rfl

theorem disjoint_sigmaMinus_sigmaPlus : Disjoint sigmaMinus sigmaPlus :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [mem_sigmaMinus_iff, mem_sigmaPlus_iff] at h1 h2; linarith [h1.2, h2.2]

theorem disjoint_sigmaBoundary_sigmaMinus : Disjoint sigmaBoundary sigmaMinus :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [mem_sigmaBoundary_iff, mem_sigmaMinus_iff] at h1 h2; linarith [h1.2, h2.2]

theorem disjoint_sigmaBoundary_sigmaPlus : Disjoint sigmaBoundary sigmaPlus :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [mem_sigmaBoundary_iff, mem_sigmaPlus_iff] at h1 h2; linarith [h1.2, h2.2]

/-- The indexed regions `regionPartition` (`Σ⁻` and `Σ⁺`) are pairwise disjoint. -/
theorem pairwise_disjoint_regionPartition :
    Pairwise (fun b₁ b₂ ↦ Disjoint (regionPartition b₁) (regionPartition b₂)) := by
  intro b₁ b₂ hne
  cases b₁ <;> cases b₂
  · exact absurd rfl hne
  · exact disjoint_sigmaMinus_sigmaPlus
  · exact disjoint_sigmaMinus_sigmaPlus.symm
  · exact absurd rfl hne

/-- The switching boundary `sigmaBoundary` is disjoint from every region `regionPartition b`. -/
theorem disjoint_sigmaBoundary_regionPartition (b : Bool) :
    Disjoint sigmaBoundary (regionPartition b) := by
  cases b
  · exact disjoint_sigmaBoundary_sigmaMinus
  · exact disjoint_sigmaBoundary_sigmaPlus

/-- The positive quadrant is the union `Σ⁻ ∪ Σ ∪ Σ⁺`. -/
theorem positiveQuadrant_eq_union :
    positiveQuadrant = sigmaMinus ∪ sigmaBoundary ∪ sigmaPlus := by
  ext x
  simp only [mem_union, mem_sigmaMinus_iff, mem_sigmaBoundary_iff, mem_sigmaPlus_iff]
  constructor
  · intro hx
    rcases lt_trichotomy (switchingFn x) 0 with hlt | heq | hgt
    · exact Or.inl (Or.inl ⟨hx, hlt⟩)
    · exact Or.inl (Or.inr ⟨hx, heq⟩)
    · exact Or.inr ⟨hx, hgt⟩
  · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx

/-- Sub-threshold vector field `F₁(N, C) = (-N, -α(N + 1)C + β)` on `Σ⁻`. -/
def fieldMinus (p : BiochemicalParams) (x : ℝ × ℝ) : ℝ × ℝ :=
  (-x.1, -p.α * (x.1 + 1) * x.2 + p.β)

theorem fieldMinus_def (p : BiochemicalParams) :
    fieldMinus p = fun x : ℝ × ℝ ↦ (-x.1, -p.α * (x.1 + 1) * x.2 + p.β) := rfl

@[simp, grind =] theorem fieldMinus_apply (p : BiochemicalParams) (x : ℝ × ℝ) :
    fieldMinus p x = (-x.1, -p.α * (x.1 + 1) * x.2 + p.β) := rfl

/-- Supra-threshold vector field `F₂(N, C) = (-N + ζ, -α(N + 1)C + β + γ)` on `Σ⁺`. -/
def fieldPlus (p : BiochemicalParams) (x : ℝ × ℝ) : ℝ × ℝ :=
  (-x.1 + p.ζ, -p.α * (x.1 + 1) * x.2 + p.β + p.γ)

theorem fieldPlus_def (p : BiochemicalParams) :
    fieldPlus p = fun x : ℝ × ℝ ↦ (-x.1 + p.ζ, -p.α * (x.1 + 1) * x.2 + p.β + p.γ) := rfl

@[simp, grind =] theorem fieldPlus_apply (p : BiochemicalParams) (x : ℝ × ℝ) :
    fieldPlus p x = (-x.1 + p.ζ, -p.α * (x.1 + 1) * x.2 + p.β + p.γ) := rfl

/-- Indexed pair of smooth subsystem vector fields `false ↦ fieldMinus p`, `true ↦ fieldPlus p`. -/
def fieldPair (p : BiochemicalParams) (b : Bool) : (ℝ × ℝ) → (ℝ × ℝ) :=
  if b then fieldPlus p else fieldMinus p

theorem fieldPair_def (p : BiochemicalParams) :
    fieldPair p = fun b ↦ if b then fieldPlus p else fieldMinus p := rfl

@[simp, grind =] theorem fieldPair_apply (p : BiochemicalParams) (b : Bool) :
    fieldPair p b = if b then fieldPlus p else fieldMinus p := rfl

theorem fieldPair_false (p : BiochemicalParams) : fieldPair p false = fieldMinus p := rfl
theorem fieldPair_true (p : BiochemicalParams) : fieldPair p true = fieldPlus p := rfl

/-- Full piecewise-smooth vector field selecting `fieldMinus p` when `C < 1` and `fieldPlus p`
when `1 ≤ C`. -/
noncomputable def nonsmoothField (p : BiochemicalParams) (x : ℝ × ℝ) : ℝ × ℝ :=
  if x.2 < 1 then fieldMinus p x else fieldPlus p x

theorem nonsmoothField_def (p : BiochemicalParams) :
    nonsmoothField p = fun x : ℝ × ℝ ↦ if x.2 < 1 then fieldMinus p x else fieldPlus p x := rfl

@[simp, grind =] theorem nonsmoothField_apply (p : BiochemicalParams) (x : ℝ × ℝ) :
    nonsmoothField p x = if x.2 < 1 then fieldMinus p x else fieldPlus p x := rfl

theorem nonsmoothField_eq_fieldMinus {p : BiochemicalParams} {x : ℝ × ℝ} (hx : x.2 < 1) :
    nonsmoothField p x = fieldMinus p x := by
  rw [nonsmoothField_apply]; split_ifs; rfl

theorem nonsmoothField_eq_fieldPlus {p : BiochemicalParams} {x : ℝ × ℝ} (hx : 1 ≤ x.2) :
    nonsmoothField p x = fieldPlus p x := by
  rw [nonsmoothField_apply]; split_ifs with h
  · exact absurd h (not_lt.mpr hx)
  · rfl

theorem scaledRHS_eq_nonsmoothField (p : BiochemicalParams) (N C : ℝ) :
    (scaledNORHS p N C, scaledCaRHS p N C) = nonsmoothField p (N, C) := by
  by_cases hC : C < 1
  · have hC' : C - 1 < 0 := sub_neg.mpr hC
    rw [nonsmoothField_eq_fieldMinus hC]
    ext <;> simp only [scaledNORHS_apply, scaledCaRHS_apply, fieldMinus_apply,
      heavisideStep_of_neg hC', mul_zero, add_zero]
    ring
  · have hC1 : 1 ≤ C := not_lt.mp hC
    have hC' : 0 ≤ C - 1 := sub_nonneg.mpr hC1
    rw [nonsmoothField_eq_fieldPlus hC1]
    ext <;> simp only [scaledNORHS_apply, scaledCaRHS_apply, fieldPlus_apply,
      heavisideStep_of_nonneg hC', mul_one]
    ring

/-- Vector equivalence between dimensional $\mathrm{Ca}^{2+}$–$\mathrm{NO}$ ODEs and
`nonsmoothField` under `C = Cshear * Cs`, `N = m⁻¹ * Ns`, `t = (kNOMinus)⁻¹ * ts` when
`Ctresh = Cshear`. -/
theorem dimensional_ode_iff_nonsmoothField (d : DimensionalBiochemParams)
    (hCtresh : d.Ctresh = d.Cshear) {C N Cs Ns : ℝ → ℝ}
    (hC : ∀ t, C t = d.Cshear * Cs (d.kNOMinus * t))
    (hN : ∀ t, N t = d.m⁻¹ * Ns (d.kNOMinus * t)) (t : ℝ) :
    let p := nondimensionalize d;
    let ts := d.kNOMinus * t;
    (HasDerivAt C (dimCaRHS d (N t) (C t)) t ∧
      HasDerivAt N (dimNORHS d (N t) (C t)) t) ↔
    HasDerivAt (fun s ↦ (Ns s, Cs s)) (nonsmoothField p (Ns ts, Cs ts)) ts := by
  intro p ts
  have hscaled := dimensional_ode_iff_scaled_ode d hCtresh hC hN t
  dsimp only at hscaled
  rw [hscaled, and_comm, ← scaledRHS_eq_nonsmoothField]
  exact ⟨fun ⟨h1, h2⟩ ↦ h1.prodMk h2, fun h ↦
    ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt ts h,
     (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt ts h⟩⟩

/-- Normal functional `ν(u, v) = v` (`∇H(N, C) = (0, 1)ᵀ`) for `H(N, C) = C - 1`. -/
def switchingNormal : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ

theorem switchingNormal_def : switchingNormal = LinearMap.snd ℝ ℝ ℝ := rfl

@[simp, grind =]
theorem switchingNormal_apply (v : ℝ × ℝ) : switchingNormal v = v.2 := rfl

end StateSpaceAndFields

end Papers.arxiv_2603_00779

end
