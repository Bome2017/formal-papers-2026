module

/- Source paper attribution (adapted work):
Authors/Creators: Joaquín Menacho, Marta Pellicer, J. Solà-Morales
Title: On the rate of convergence to steady state in a linear chromatography model
Source: arXiv:2605.15973, https://arxiv.org/abs/2605.15973
Copyright (c) 2026 Joaquín Menacho, Marta Pellicer, J. Solà-Morales
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of Warranties: Provided without warranties (CC BY 4.0 Section 5).
Modifications: Adapted into a Lean 4 formalization from the source preprint;
  no endorsement by the original authors is implied. -/

public import PaperLib.Analysis.Normed.KreinRutman.Basic
public import PaperLib.Order.Interval.Subdivision
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Order

/-!
# Functional Setup, Dimensionless Reduction, Spaces, and Cone for the TMB Model

Dimensionless rescaling of the physical countercurrent chromatography equations, port-velocity
regimes, spectral-bound constants, four-zone uniform subdivision, canonical real and complex
`L²(-2, 2) × L²(-2, 2)` Hilbert spaces, complexification equivalence, positive cone `X_+`,
quadratic energy `E`, and zone restriction/gluing operators for the four-zone True Moving Bed
(TMB) model of linear chromatography (`arXiv:2605.15973`).

## Main declarations

* **Dimensionless reduction**: `dimlessX`, `dimlessT`, `dimlessC`, `dimlessQ`, `dimlessV`,
  `dimlessR`, `dimlessP`, `dimlessInflow`, `dimless_pde_iff`, `dimless_port_boundary_iff`.
* **Velocity regimes and spectral bounds**: `IsNonStrictDissipative`, `IsStrictDissipative`,
  `IsAnyStrictDissipative`, `IsEqualVelocity`, `isEqualVelocity_of_isNonStrictDissipative_of_eq`,
  `vMin`, `vMax`, `Q₀`, `M₀`, `εp`, `Mp`, `caseStudyV`, `caseStudyR`, `caseStudyP`.
* **Zones, spaces, complexification, cone, and energy**: `zoneLeft`, `zoneRight`, `zoneOpen`,
  `zoneSubdivision`, `TMBRealSpace`, `TMBComplexSpace`, `tmbComplexifyEquiv`,
  `tmbComplexifyCLE`, `tmbNonnegCone`, `isTotalCone_tmbNonnegCone`, `tmbEnergyReal`,
  `tmbEnergyComplex`, `zoneRestrictLp`, `glueZoneLp`.

## Source correspondence

* Section 1.1, `\eqref{sysbasic}`–`\eqref{bcn0t}`: `dimlessX`, `dimlessT`, `dimlessC`, `dimlessQ`,
  `dimlessV`, `dimlessR`, `dimlessP`, `dimlessInflow`, `dimless_pde_iff`,
  `dimless_port_boundary_iff`.
* Section 1.1, `\eqref{ineq}`: `IsStrictDissipative`, `IsNonStrictDissipative`,
  `IsAnyStrictDissipative`, `IsEqualVelocity`.
* Section 1.2 & Section 4, `\eqref{eps0}`, `\eqref{eq:Qp}`, `\eqref{eps00}`: `M₀`, `Q₀`, `εp`,
  `Mp`.
* Section 7: `caseStudyV`, `caseStudyR`, `caseStudyP`.
* Section 2, `\eqref{eq:energy}`: `TMBRealSpace`, `TMBComplexSpace`, `tmbComplexifyEquiv`,
  `tmbEnergyReal`, `tmbEnergyComplex`.
* Section 4: `tmbNonnegCone`, `isTotalCone_tmbNonnegCone`.

## Implementation notes

* `TauCeti.Complexification TMBRealSpace` carries the Taylor norm, whereas `TMBComplexSpace`
  carries the Hilbert `L²` norm; hence `tmbComplexifyEquiv` is stated on
  `WithLp 2 (TauCeti.Complexification TMBRealSpace)`.
-/

@[expose] public section

namespace Papers.arxiv_2605_15973

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology

/-! ### 1. Dimensionless Rescaling of the Physical TMB Equations -/

/-- Dimensionless spatial coordinate `x' = x / L` for zone length `L`. -/
noncomputable def dimlessX (L x : ℝ) : ℝ := x / L

/-- Dimensionless time coordinate `t' = (u_s / L) t` for zone length `L` and solid velocity
`u_s`. -/
noncomputable def dimlessT (L us t : ℝ) : ℝ := (us / L) * t

/-- Dimensionless liquid concentration `c' = √(H / F) (c / c_feed)`. -/
noncomputable def dimlessC (F H cFeed c : ℝ) : ℝ := Real.sqrt (H / F) * (c / cFeed)

/-- Dimensionless solid concentration `q' = q / c_feed`. -/
noncomputable def dimlessQ (cFeed q : ℝ) : ℝ := q / cFeed

/-- Dimensionless zone velocities `v_i = u_i / u_s`. -/
noncomputable def dimlessV (us : ℝ) (u : Fin 4 → ℝ) (i : Fin 4) : ℝ := u i / us

/-- Dimensionless kinetic mass-transfer parameter `R = k L / u_s`. -/
noncomputable def dimlessR (L us k : ℝ) : ℝ := k * L / us

/-- Dimensionless equilibrium parameter `P = √(F H)`. -/
noncomputable def dimlessP (F H : ℝ) : ℝ := Real.sqrt (F * H)

/-- Dimensionless feed inflow `f₀ = √(H / F) Q_feed / (u_s L²)`. -/
noncomputable def dimlessInflow (L us F H QFeed : ℝ) : ℝ :=
  Real.sqrt (H / F) * QFeed / (us * L ^ 2)

/-- Equivalence between the diffusionless physical transport-reaction equations on zone `i` and
their dimensionless form under the rescaling `(x', t', c', q')`. -/
theorem dimless_pde_iff {L us k F H cFeed : ℝ} {u : Fin 4 → ℝ}
    (hL : 0 < L) (hus : 0 < us) (hF : 0 < F) (hH : 0 < H) (hcF : 0 < cFeed)
    {c' q' : ℝ → ℝ → ℝ} {x t dc'x dc't dq'x dq't : ℝ} (i : Fin 4)
    (hc_x : HasDerivAt (fun y ↦ c' y (dimlessT L us t)) dc'x (dimlessX L x))
    (hc_t : HasDerivAt (fun s ↦ c' (dimlessX L x) s) dc't (dimlessT L us t))
    (hq_x : HasDerivAt (fun y ↦ q' y (dimlessT L us t)) dq'x (dimlessX L x))
    (hq_t : HasDerivAt (fun s ↦ q' (dimlessX L x) s) dq't (dimlessT L us t)) :
    let c := fun y s ↦ cFeed * Real.sqrt (F / H) * c' (dimlessX L y) (dimlessT L us s)
    let q := fun y s ↦ cFeed * q' (dimlessX L y) (dimlessT L us s)
    (deriv (fun s ↦ c x s) t + u i * deriv (fun y ↦ c y t) x =
        -F * k * (H * c x t - q x t) ∧
      deriv (fun s ↦ q x s) t - us * deriv (fun y ↦ q y t) x =
        k * (H * c x t - q x t)) ↔
    (dc't + dimlessV us u i * dc'x =
        dimlessR L us k * (-(dimlessP F H) ^ 2 * c' (dimlessX L x) (dimlessT L us t) +
          dimlessP F H * q' (dimlessX L x) (dimlessT L us t)) ∧
      dq't - dq'x =
        dimlessR L us k * (dimlessP F H * c' (dimlessX L x) (dimlessT L us t) -
          q' (dimlessX L x) (dimlessT L us t))) := by
  intro c q
  have hX : HasDerivAt (fun y ↦ dimlessX L y) (1 / L) x := by
    simpa [dimlessX] using (hasDerivAt_id x).div_const L
  have hT : HasDerivAt (fun s ↦ dimlessT L us s) (us / L) t := by
    simpa [dimlessT] using (hasDerivAt_id t).const_mul (us / L)
  have hcx : deriv (fun y ↦ c y t) x = cFeed * Real.sqrt (F / H) * (dc'x * (1 / L)) :=
    ((hc_x.comp x hX).const_mul (cFeed * Real.sqrt (F / H))).deriv
  have hct : deriv (fun s ↦ c x s) t = cFeed * Real.sqrt (F / H) * (dc't * (us / L)) :=
    ((hc_t.comp t hT).const_mul (cFeed * Real.sqrt (F / H))).deriv
  have hqx : deriv (fun y ↦ q y t) x = cFeed * (dq'x * (1 / L)) :=
    ((hq_x.comp x hX).const_mul cFeed).deriv
  have hqt : deriv (fun s ↦ q x s) t = cFeed * (dq't * (us / L)) :=
    ((hq_t.comp t hT).const_mul cFeed).deriv
  have hFH_pos : 0 < F / H := div_pos hF hH
  have hsFH_pos : 0 < Real.sqrt (F / H) := Real.sqrt_pos.mpr hFH_pos
  have hP_sq : (dimlessP F H) ^ 2 = F * H := Real.sq_sqrt (mul_pos hF hH).le
  have hH_sqrt : H * Real.sqrt (F / H) = dimlessP F H := by
    rw [dimlessP]; nth_rw 1 [← Real.sqrt_sq hH.le]
    rw [← Real.sqrt_mul (sq_nonneg H)]
    congr 1; field_simp [hH.ne']
  rw [hct, hcx, hqt, hqx]
  dsimp only [c, q, dimlessV, dimlessR]
  set C0 := c' (dimlessX L x) (dimlessT L us t)
  set Q0 := q' (dimlessX L x) (dimlessT L us t)
  have hscale1 : 0 < cFeed * Real.sqrt (F / H) * (us / L) :=
    mul_pos (mul_pos hcF hsFH_pos) (div_pos hus hL)
  have hscale2 : 0 < cFeed * (us / L) := mul_pos hcF (div_pos hus hL)
  have heq1 : cFeed * Real.sqrt (F / H) * (dc't * (us / L)) +
        u i * (cFeed * Real.sqrt (F / H) * (dc'x * (1 / L))) -
        (-F * k * (H * (cFeed * Real.sqrt (F / H) * C0) - cFeed * Q0)) =
      cFeed * Real.sqrt (F / H) * (us / L) *
        (dc't + u i / us * dc'x - k * L / us * (-(dimlessP F H) ^ 2 * C0 + dimlessP F H * Q0)) := by
    rw [hP_sq]
    have hF_div : F / Real.sqrt (F / H) = dimlessP F H := by
      have hs_ne : Real.sqrt (F / H) ≠ 0 := hsFH_pos.ne'
      rw [div_eq_iff hs_ne, ← hH_sqrt]
      calc F = H * (F / H) := by field_simp [hH.ne']
        _ = H * (Real.sqrt (F / H) * Real.sqrt (F / H)) := by rw [Real.mul_self_sqrt hFH_pos.le]
        _ = H * Real.sqrt (F / H) * Real.sqrt (F / H) := by ring
    rw [← hF_div]
    field_simp [hL.ne', hus.ne', hsFH_pos.ne']; ring
  have heq2 : cFeed * (dq't * (us / L)) - us * (cFeed * (dq'x * (1 / L))) -
        k * (H * (cFeed * Real.sqrt (F / H) * C0) - cFeed * Q0) =
      cFeed * (us / L) * (dq't - dq'x - k * L / us * (dimlessP F H * C0 - Q0)) := by
    rw [← hH_sqrt]
    field_simp [hL.ne', hus.ne']
  refine and_congr ?_ ?_
  · rw [← sub_eq_zero, heq1, mul_eq_zero, or_iff_right hscale1.ne', sub_eq_zero]
  · rw [← sub_eq_zero, heq2, mul_eq_zero, or_iff_right hscale2.ne', sub_eq_zero]

/-- Equivalence between the dimensional recycle/feed port balance equations (with feed flux per
cross-section `c_feed Q_feed / L²`) and their dimensionless counterparts. -/
theorem dimless_port_boundary_iff {L us F H cFeed QFeed : ℝ} {u : Fin 4 → ℝ}
    (hL : 0 < L) (hus : 0 < us) (hF : 0 < F) (hH : 0 < H) (hcF : 0 < cFeed)
    {c_m2 c_2 c_0m c_0p : ℝ} :
    (u 0 * c_m2 = u 3 * c_2 ∧ cFeed * QFeed / L ^ 2 + u 1 * c_0m = u 2 * c_0p) ↔
    (dimlessV us u 0 * dimlessC F H cFeed c_m2 =
        dimlessV us u 3 * dimlessC F H cFeed c_2 ∧
      dimlessInflow L us F H QFeed + dimlessV us u 1 * dimlessC F H cFeed c_0m =
        dimlessV us u 2 * dimlessC F H cFeed c_0p) := by
  have hsHF : 0 < Real.sqrt (H / F) := Real.sqrt_pos.mpr (div_pos hH hF)
  have hfac : 0 < Real.sqrt (H / F) / (us * cFeed) := div_pos hsHF (mul_pos hus hcF)
  dsimp only [dimlessV, dimlessC, dimlessInflow]
  refine and_congr ?_ ?_
  · have heq : u 0 / us * (Real.sqrt (H / F) * (c_m2 / cFeed)) -
        u 3 / us * (Real.sqrt (H / F) * (c_2 / cFeed)) =
        (Real.sqrt (H / F) / (us * cFeed)) * (u 0 * c_m2 - u 3 * c_2) := by
      field_simp [hus.ne', hcF.ne']
    rw [← sub_eq_zero, ← sub_eq_zero (a := u 0 / us * _), heq, mul_eq_zero,
      or_iff_right hfac.ne']
  · have heq : Real.sqrt (H / F) * QFeed / (us * L ^ 2) +
        u 1 / us * (Real.sqrt (H / F) * (c_0m / cFeed)) -
        u 2 / us * (Real.sqrt (H / F) * (c_0p / cFeed)) =
        (Real.sqrt (H / F) / (us * cFeed)) *
          (cFeed * QFeed / L ^ 2 + u 1 * c_0m - u 2 * c_0p) := by
      field_simp [hus.ne', hcF.ne', hL.ne']
    rw [← sub_eq_zero, ← sub_eq_zero (a := _ + _), heq, mul_eq_zero,
      or_iff_right hfac.ne']

/-! ### 2. Port-Velocity Regimes and Spectral-Bound Quantities -/

/-- Non-strict port-velocity inequalities: `v₂ ≤ v₁`, `v₂ ≤ v₃`, `v₄ ≤ v₃`, `v₄ ≤ v₁`. -/
def IsNonStrictDissipative (v : Fin 4 → ℝ) : Prop :=
  v 1 ≤ v 0 ∧ v 1 ≤ v 2 ∧ v 3 ≤ v 2 ∧ v 3 ≤ v 0

theorem isNonStrictDissipative_def (v : Fin 4 → ℝ) :
    IsNonStrictDissipative v = (v 1 ≤ v 0 ∧ v 1 ≤ v 2 ∧ v 3 ≤ v 2 ∧ v 3 ≤ v 0) := rfl

@[simp, grind =]
theorem isNonStrictDissipative_iff {v : Fin 4 → ℝ} :
    IsNonStrictDissipative v ↔ v 1 ≤ v 0 ∧ v 1 ≤ v 2 ∧ v 3 ≤ v 2 ∧ v 3 ≤ v 0 := Iff.rfl

/-- Strict port-velocity inequalities: `v₂ < v₁`, `v₂ < v₃`, `v₄ < v₃`, `v₄ < v₁`. -/
def IsStrictDissipative (v : Fin 4 → ℝ) : Prop :=
  v 1 < v 0 ∧ v 1 < v 2 ∧ v 3 < v 2 ∧ v 3 < v 0

theorem isStrictDissipative_def (v : Fin 4 → ℝ) :
    IsStrictDissipative v = (v 1 < v 0 ∧ v 1 < v 2 ∧ v 3 < v 2 ∧ v 3 < v 0) := rfl

@[simp, grind =]
theorem isStrictDissipative_iff {v : Fin 4 → ℝ} :
    IsStrictDissipative v ↔ v 1 < v 0 ∧ v 1 < v 2 ∧ v 3 < v 2 ∧ v 3 < v 0 := Iff.rfl

/-- Non-strict port-velocity inequalities with at least one strict port inequality. -/
def IsAnyStrictDissipative (v : Fin 4 → ℝ) : Prop :=
  IsNonStrictDissipative v ∧ (v 1 < v 0 ∨ v 1 < v 2 ∨ v 3 < v 2 ∨ v 3 < v 0)

theorem isAnyStrictDissipative_def (v : Fin 4 → ℝ) :
    IsAnyStrictDissipative v =
      (IsNonStrictDissipative v ∧ (v 1 < v 0 ∨ v 1 < v 2 ∨ v 3 < v 2 ∨ v 3 < v 0)) := rfl

@[simp, grind =]
theorem isAnyStrictDissipative_iff {v : Fin 4 → ℝ} :
    IsAnyStrictDissipative v ↔
      IsNonStrictDissipative v ∧ (v 1 < v 0 ∨ v 1 < v 2 ∨ v 3 < v 2 ∨ v 3 < v 0) := Iff.rfl

/-- Limit conservative equal-velocity regime `v₁ = v₂ = v₃ = v₄ = v₀ > 0`. -/
def IsEqualVelocity (v : Fin 4 → ℝ) : Prop := ∃ v₀ > 0, ∀ i, v i = v₀

theorem isEqualVelocity_def (v : Fin 4 → ℝ) :
    IsEqualVelocity v = ∃ v₀ > 0, ∀ i, v i = v₀ := rfl

@[simp, grind =]
theorem isEqualVelocity_iff {v : Fin 4 → ℝ} :
    IsEqualVelocity v ↔ ∃ v₀ > 0, ∀ i, v i = v₀ := Iff.rfl

theorem IsStrictDissipative.isNonStrictDissipative {v : Fin 4 → ℝ}
    (hv : IsStrictDissipative v) : IsNonStrictDissipative v :=
  ⟨hv.1.le, hv.2.1.le, hv.2.2.1.le, hv.2.2.2.le⟩

theorem IsStrictDissipative.isAnyStrictDissipative {v : Fin 4 → ℝ}
    (hv : IsStrictDissipative v) : IsAnyStrictDissipative v :=
  ⟨hv.isNonStrictDissipative, Or.inl hv.1⟩

theorem IsAnyStrictDissipative.isNonStrictDissipative {v : Fin 4 → ℝ}
    (hv : IsAnyStrictDissipative v) : IsNonStrictDissipative v := hv.1

theorem IsEqualVelocity.isNonStrictDissipative {v : Fin 4 → ℝ}
    (hv : IsEqualVelocity v) : IsNonStrictDissipative v := by
  obtain ⟨v₀, _, h⟩ := hv; simp [isNonStrictDissipative_iff, h]

theorem IsEqualVelocity.not_isAnyStrictDissipative {v : Fin 4 → ℝ}
    (hv : IsEqualVelocity v) : ¬ IsAnyStrictDissipative v := by
  obtain ⟨v₀, _, h⟩ := hv
  rintro ⟨_, hlt | hlt | hlt | hlt⟩ <;> linarith [h 0, h 1, h 2, h 3]

/-- Under positive velocities and non-strict dissipative inequalities, `v₂ = v₁` and `v₄ = v₃`
force all four zone velocities to coincide. -/
theorem isEqualVelocity_of_isNonStrictDissipative_of_eq {v : Fin 4 → ℝ}
    (hv_pos : ∀ i, 0 < v i) (hv : IsNonStrictDissipative v)
    (h10 : v 1 = v 0) (h32 : v 3 = v 2) : IsEqualVelocity v := by
  refine ⟨v 0, hv_pos 0, fun i ↦ ?_⟩
  have hv02 : v 0 = v 2 := by linarith [hv.2.1, hv.2.2.2, h10, h32]
  fin_cases i <;> first | rfl | exact h10 | exact hv02.symm | exact h32.trans hv02.symm

/-- Minimum of the four zone velocities `v^{min}`. -/
def vMin (v : Fin 4 → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty v

theorem vMin_def (v : Fin 4 → ℝ) : vMin v = Finset.univ.inf' Finset.univ_nonempty v := rfl

/-- Maximum of the four zone velocities `v^{max}`. -/
def vMax (v : Fin 4 → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty v

theorem vMax_def (v : Fin 4 → ℝ) : vMax v = Finset.univ.sup' Finset.univ_nonempty v := rfl

theorem vMin_le (v : Fin 4 → ℝ) (i : Fin 4) : vMin v ≤ v i :=
  Finset.inf'_le v (Finset.mem_univ i)

theorem le_vMax (v : Fin 4 → ℝ) (i : Fin 4) : v i ≤ vMax v :=
  Finset.le_sup' v (Finset.mem_univ i)

theorem exists_vMin (v : Fin 4 → ℝ) : ∃ i, v i = vMin v := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v; exact ⟨i, hi.symm⟩

theorem exists_vMax (v : Fin 4 → ℝ) : ∃ i, v i = vMax v := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v; exact ⟨i, hi.symm⟩

theorem vMin_pos {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) : 0 < vMin v := by
  obtain ⟨i, hi⟩ := exists_vMin v; exact hi ▸ hv i

theorem vMax_pos {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) : 0 < vMax v :=
  lt_of_lt_of_le (hv 0) (le_vMax v 0)

theorem vMin_le_vMax (v : Fin 4 → ℝ) : vMin v ≤ vMax v := (vMin_le v 0).trans (le_vMax v 0)

/-- Threshold `Q₀` entering the lower bound on the resolvent spectral radius. -/
noncomputable def Q₀ (v : Fin 4 → ℝ) (R P : ℝ) : ℝ :=
  (vMin v * ((vMax v - vMin v) / 2) + vMax v * (R * P ^ 2 + 1)) / (R * P)

theorem Q₀_def (v : Fin 4 → ℝ) (R P : ℝ) :
    Q₀ v R P = (vMin v * ((vMax v - vMin v) / 2) + vMax v * (R * P ^ 2 + 1)) / (R * P) := rfl

/-- Explicit magnitude `M₀` for the dominant-eigenvalue lower bound `-M₀ ≤ λ₀`. -/
noncomputable def M₀ (v : Fin 4 → ℝ) (R P : ℝ) : ℝ :=
  R - R ^ 2 * P ^ 2 * vMin v /
    (vMin v * ((vMax v - vMin v) / 2) + vMax v * (R * P ^ 2 + 1))

theorem M₀_def (v : Fin 4 → ℝ) (R P : ℝ) :
    M₀ v R P = R - R ^ 2 * P ^ 2 * vMin v /
      (vMin v * ((vMax v - vMin v) / 2) + vMax v * (R * P ^ 2 + 1)) := rfl

/-- Parameterized resolvent lower bound `ε^p(Q^p) = Q^p / ((R + 1) Q^p - R P v^{min})`. -/
noncomputable def εp (v : Fin 4 → ℝ) (R P Qp : ℝ) : ℝ :=
  Qp / ((R + 1) * Qp - R * P * vMin v)

/-- Parameterized eigenvalue lower-bound magnitude `M^p(Q^p) = R - R P v^{min} / Q^p`. -/
noncomputable def Mp (v : Fin 4 → ℝ) (R P Qp : ℝ) : ℝ :=
  R - R * P * vMin v / Qp

theorem denom_M₀_pos {v : Fin 4 → ℝ} {R P : ℝ}
    (hv : ∀ i, 0 < v i) (hR : 0 < R) (hP : 0 < P) :
    0 < vMin v * ((vMax v - vMin v) / 2) + vMax v * (R * P ^ 2 + 1) := by
  have h1 : 0 ≤ vMin v * ((vMax v - vMin v) / 2) :=
    mul_nonneg (vMin_pos hv).le (div_nonneg (sub_nonneg.mpr (vMin_le_vMax v)) zero_le_two)
  have h2 : 0 < vMax v * (R * P ^ 2 + 1) := mul_pos (vMax_pos hv) (by positivity)
  linarith

theorem Q₀_pos {v : Fin 4 → ℝ} {R P : ℝ} (hv : ∀ i, 0 < v i) (hR : 0 < R) (hP : 0 < P) :
    0 < Q₀ v R P :=
  div_pos (denom_M₀_pos hv hR hP) (mul_pos hR hP)

theorem R_mul_P_mul_vMax_div_lt_Q₀ {v : Fin 4 → ℝ} {R P : ℝ}
    (hv : ∀ i, 0 < v i) (hR : 0 < R) (hP : 0 < P) :
    R * P * vMax v / (R + 1) < Q₀ v R P := by
  have hRP : 0 < R * P := mul_pos hR hP
  have hR1 : 0 < R + 1 := by linarith
  rw [Q₀_def, div_lt_div_iff₀ hR1 hRP]
  have hdiff : 0 ≤ vMin v * ((vMax v - vMin v) / 2) * (R + 1) :=
    mul_nonneg (mul_nonneg (vMin_pos hv).le
      (div_nonneg (sub_nonneg.mpr (vMin_le_vMax v)) zero_le_two)) hR1.le
  have hRP2 : 0 < vMax v * R * P ^ 2 := mul_pos (mul_pos (vMax_pos hv) hR) (pow_pos hP 2)
  have hvR1 : 0 < vMax v * (R + 1) := mul_pos (vMax_pos hv) hR1
  nlinarith

theorem R_mul_P_mul_vMin_lt_succ_R_mul_Q₀ {v : Fin 4 → ℝ} {R P : ℝ}
    (hv : ∀ i, 0 < v i) (hR : 0 < R) (hP : 0 < P) :
    R * P * vMin v < (R + 1) * Q₀ v R P := by
  have hR1 : 0 < R + 1 := by linarith
  have h1 : R * P * vMin v ≤ R * P * vMax v :=
    mul_le_mul_of_nonneg_left (vMin_le_vMax v) (mul_pos hR hP).le
  exact h1.trans_lt ((div_lt_iff₀' hR1).mp (R_mul_P_mul_vMax_div_lt_Q₀ hv hR hP))

theorem M₀_eq_sub_div_Q₀ {v : Fin 4 → ℝ} {R P : ℝ}
    (hv : ∀ i, 0 < v i) (hR : 0 < R) (hP : 0 < P) :
    M₀ v R P = R - R * P * vMin v / Q₀ v R P := by
  have hD : vMin v * ((vMax v - vMin v) / 2) + vMax v * (R * P ^ 2 + 1) ≠ 0 :=
    (denom_M₀_pos hv hR hP).ne'
  rw [M₀_def, Q₀_def]; field_simp [hR.ne', hP.ne']

theorem M₀_pos {v : Fin 4 → ℝ} {R P : ℝ} (hv : ∀ i, 0 < v i) (hR : 0 < R) (hP : 0 < P) :
    0 < M₀ v R P := by
  rw [M₀_def, sub_pos, div_lt_iff₀ (denom_M₀_pos hv hR hP)]
  have h1 : 0 ≤ vMin v * ((vMax v - vMin v) / 2) :=
    mul_nonneg (vMin_pos hv).le (div_nonneg (sub_nonneg.mpr (vMin_le_vMax v)) zero_le_two)
  have hle : R ^ 2 * P ^ 2 * vMin v ≤ R ^ 2 * P ^ 2 * vMax v := by
    gcongr; exact vMin_le_vMax v
  have h3 : R * vMax v * (R * P ^ 2) < R * (vMax v * (R * P ^ 2 + 1)) := by
    nlinarith [vMax_pos hv]
  nlinarith

theorem M₀_lt_R {v : Fin 4 → ℝ} {R P : ℝ} (hv : ∀ i, 0 < v i) (hR : 0 < R) (hP : 0 < P) :
    M₀ v R P < R := by
  rw [M₀_def, sub_lt_self_iff]
  exact div_pos (mul_pos (mul_pos (pow_pos hR 2) (pow_pos hP 2)) (vMin_pos hv))
    (denom_M₀_pos hv hR hP)

/-- Zone velocity vector `v = (1.53, 1.12, 1.43, 1.02)` for the omeprazole enantiomer separation
case study. -/
noncomputable def caseStudyV : Fin 4 → ℝ
  | 0 => 153 / 100
  | 1 => 112 / 100
  | 2 => 143 / 100
  | 3 => 102 / 100

/-- Mass-transfer parameter `R = 18` for the omeprazole enantiomer separation case study. -/
def caseStudyR : ℝ := 18

/-- Equilibrium parameter `P = 1.03` for the omeprazole enantiomer separation case study. -/
noncomputable def caseStudyP : ℝ := 103 / 100

@[simp] theorem caseStudyV_zero : caseStudyV 0 = 153 / 100 := rfl
@[simp] theorem caseStudyV_one : caseStudyV 1 = 112 / 100 := rfl
@[simp] theorem caseStudyV_two : caseStudyV 2 = 143 / 100 := rfl
@[simp] theorem caseStudyV_three : caseStudyV 3 = 102 / 100 := rfl
@[simp] theorem caseStudyR_eq : caseStudyR = 18 := rfl
@[simp] theorem caseStudyP_eq : caseStudyP = 103 / 100 := rfl

theorem caseStudyV_pos : ∀ i, 0 < caseStudyV i := by intro i; fin_cases i <;> norm_num
theorem caseStudyR_pos : 0 < caseStudyR := by norm_num [caseStudyR]
theorem caseStudyP_pos : 0 < caseStudyP := by norm_num [caseStudyP]

theorem isStrictDissipative_caseStudyV : IsStrictDissipative caseStudyV := by
  rw [isStrictDissipative_iff]; norm_num

theorem isAnyStrictDissipative_caseStudyV : IsAnyStrictDissipative caseStudyV :=
  isStrictDissipative_caseStudyV.isAnyStrictDissipative

/-! ### 3. Zones, Canonical Hilbert Spaces, Complexification, Cone, and Energy -/

/-- Left endpoint `x_{i+1} = -2 + i` of zone `i : Fin 4`. -/
def zoneLeft (i : Fin 4) : ℝ := (-2 : ℝ) + i
theorem zoneLeft_def (i : Fin 4) : zoneLeft i = (-2 : ℝ) + i := rfl

/-- Right endpoint `x_{i+2} = -1 + i` of zone `i : Fin 4`. -/
def zoneRight (i : Fin 4) : ℝ := (-1 : ℝ) + i
theorem zoneRight_def (i : Fin 4) : zoneRight i = (-1 : ℝ) + i := rfl

@[simp] theorem zoneLeft_zero : zoneLeft 0 = -2 := by norm_num [zoneLeft_def]
@[simp] theorem zoneLeft_one : zoneLeft 1 = -1 := by norm_num [zoneLeft_def]
@[simp] theorem zoneLeft_two : zoneLeft 2 = 0 := by norm_num [zoneLeft_def]
@[simp] theorem zoneLeft_three : zoneLeft 3 = 1 := by norm_num [zoneLeft_def]
@[simp] theorem zoneRight_zero : zoneRight 0 = -1 := by norm_num [zoneRight_def]
@[simp] theorem zoneRight_one : zoneRight 1 = 0 := by norm_num [zoneRight_def]
@[simp] theorem zoneRight_two : zoneRight 2 = 1 := by norm_num [zoneRight_def]
@[simp] theorem zoneRight_three : zoneRight 3 = 2 := by norm_num [zoneRight_def]

theorem zoneLeft_lt_zoneRight (i : Fin 4) : zoneLeft i < zoneRight i := by
  rw [zoneLeft_def, zoneRight_def]; linarith

theorem zoneRight_sub_zoneLeft (i : Fin 4) : zoneRight i - zoneLeft i = 1 := by
  rw [zoneLeft_def, zoneRight_def]; ring

theorem zoneLeft_ge_neg_two (i : Fin 4) : -2 ≤ zoneLeft i := by
  fin_cases i <;> norm_num [zoneLeft_def]

theorem zoneRight_le_two (i : Fin 4) : zoneRight i ≤ 2 := by
  fin_cases i <;> norm_num [zoneRight_def]

theorem Ioo_zone_subset_Ioo (i : Fin 4) :
    Set.Ioo (zoneLeft i) (zoneRight i) ⊆ Set.Ioo (-2 : ℝ) 2 :=
  fun _ hx ↦ ⟨(zoneLeft_ge_neg_two i).trans_lt hx.1, hx.2.trans_le (zoneRight_le_two i)⟩

theorem pairwise_disjoint_Ioo_zone :
    Pairwise fun i j : Fin 4 ↦
      Disjoint (Set.Ioo (zoneLeft i) (zoneRight i)) (Set.Ioo (zoneLeft j) (zoneRight j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hx1 hx2
  fin_cases i <;> fin_cases j <;> simp at hij hx1 hx2 <;> linarith

/-- The five-node uniform subdivision `-2, -1, 0, 1, 2` of `[-2, 2]`. -/
def zoneSubdivision : Fin 5 → ℝ := fun i ↦ (-2 : ℝ) + i
theorem zoneSubdivision_def (i : Fin 5) : zoneSubdivision i = (-2 : ℝ) + i := rfl

@[simp] theorem zoneSubdivision_castSucc (i : Fin 4) :
    zoneSubdivision i.castSucc = zoneLeft i := by simp [zoneSubdivision_def, zoneLeft_def]

@[simp] theorem zoneSubdivision_succ (i : Fin 4) :
    zoneSubdivision i.succ = zoneRight i := by
  simp only [zoneSubdivision_def, zoneRight_def, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring

theorem isStrictIntervalSubdivision_zoneSubdivision :
    Order.IsStrictIntervalSubdivision zoneSubdivision (-2) 2 := by
  rw [Order.isStrictIntervalSubdivision_iff]
  refine ⟨fun i j hij ↦ ?_, by norm_num [zoneSubdivision_def], by norm_num [zoneSubdivision_def]⟩
  simp only [zoneSubdivision_def, add_lt_add_iff_left, Nat.cast_lt]; exact hij

/-- The open interval `I_i = (zoneLeft i, zoneRight i)` as an element of `Opens ℝ`. -/
abbrev zoneOpen (i : Fin 4) : Opens ℝ := ⟨Set.Ioo (zoneLeft i) (zoneRight i), isOpen_Ioo⟩

/-- The real Hilbert space `X = L²(-2, 2; ℝ) × L²(-2, 2; ℝ)` with its `ℓ²` product norm. -/
abbrev TMBRealSpace : Type :=
  WithLp 2 (Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)) ×
    Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)))

/-- The complex Hilbert space `X_ℂ = L²(-2, 2; ℂ) × L²(-2, 2; ℂ)` with its `ℓ²` product norm. -/
abbrev TMBComplexSpace : Type :=
  WithLp 2 (Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)) ×
    Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)))

/-- Embedding `L²(-2, 2; ℝ) →L[ℝ] L²(-2, 2; ℂ)` along the real axis. -/
noncomputable def ofRealLpCLM :
    Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)) →L[ℝ]
      Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)) :=
  Complex.ofRealCLM.compLpL 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))

/-- Real-part projection `L²(-2, 2; ℂ) →L[ℝ] L²(-2, 2; ℝ)`. -/
noncomputable def reLpCLM :
    Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)) :=
  Complex.reCLM.compLpL 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))

/-- Imaginary-part projection `L²(-2, 2; ℂ) →L[ℝ] L²(-2, 2; ℝ)`. -/
noncomputable def imLpCLM :
    Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)) :=
  Complex.imCLM.compLpL 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))

/-- Pointwise almost-everywhere formula for `ofRealLpCLM`. -/
theorem ofRealLpCLM_ae (f : Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) :
    ofRealLpCLM f =ᵐ[volume.restrict (Set.Ioo (-2 : ℝ) 2)] fun x ↦ (f x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL f

/-- Pointwise almost-everywhere formula for `reLpCLM`. -/
theorem reLpCLM_ae (f : Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) :
    reLpCLM f =ᵐ[volume.restrict (Set.Ioo (-2 : ℝ) 2)] fun x ↦ (f x).re :=
  Complex.reCLM.coeFn_compLpL f

/-- Pointwise almost-everywhere formula for `imLpCLM`. -/
theorem imLpCLM_ae (f : Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) :
    imLpCLM f =ᵐ[volume.restrict (Set.Ioo (-2 : ℝ) 2)] fun x ↦ (f x).im :=
  Complex.imCLM.coeFn_compLpL f

private lemma norm_sq_ofReal_add_I_smul (a b : Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) :
    ‖ofRealLpCLM a + Complex.I • ofRealLpCLM b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq a,
    ← Lp.integral_norm_sq_eq_norm_sq b,
    ← integral_add (Lp.memLp a).norm.integrable_sq (Lp.memLp b).norm.integrable_sq]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (ofRealLpCLM a) (Complex.I • ofRealLpCLM b),
    Lp.coeFn_smul Complex.I (ofRealLpCLM b), ofRealLpCLM_ae a, ofRealLpCLM_ae b]
    with x hadd hsmul ha hb
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, ha, hb,
    Complex.sq_norm, Complex.normSq_apply]
  simp [Real.norm_eq_abs, sq_abs]; ring

private lemma ofRealLpCLM_complex_smul (c : ℂ)
    (a b : Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) :
    ofRealLpCLM (c.re • a - c.im • b) + Complex.I • ofRealLpCLM (c.im • a + c.re • b) =
      c • (ofRealLpCLM a + Complex.I • ofRealLpCLM b) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (ofRealLpCLM (c.re • a - c.im • b))
      (Complex.I • ofRealLpCLM (c.im • a + c.re • b)),
    Lp.coeFn_smul Complex.I (ofRealLpCLM (c.im • a + c.re • b)),
    ofRealLpCLM_ae (c.re • a - c.im • b), ofRealLpCLM_ae (c.im • a + c.re • b),
    Lp.coeFn_sub (c.re • a) (c.im • b), Lp.coeFn_smul c.re a, Lp.coeFn_smul c.im b,
    Lp.coeFn_add (c.im • a) (c.re • b), Lp.coeFn_smul c.im a, Lp.coeFn_smul c.re b,
    Lp.coeFn_smul c (ofRealLpCLM a + Complex.I • ofRealLpCLM b),
    Lp.coeFn_add (ofRealLpCLM a) (Complex.I • ofRealLpCLM b),
    Lp.coeFn_smul Complex.I (ofRealLpCLM b), ofRealLpCLM_ae a, ofRealLpCLM_ae b]
    with x p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
  rw [p11, Pi.smul_apply, p12, Pi.add_apply, p13, Pi.smul_apply, p14, p15, p1, Pi.add_apply, p2,
    Pi.smul_apply, p3, p4, p5, Pi.sub_apply, p6, p7, p8, Pi.add_apply, p9, p10]
  apply Complex.ext
  · simp
  · simp; ring

/-- Real part of `ofRealLpCLM a + I • ofRealLpCLM b` recovers `a`. -/
theorem reLpCLM_ofReal_add_I_smul
    (a b : Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) :
    reLpCLM (ofRealLpCLM a + Complex.I • ofRealLpCLM b) = a := by
  apply Lp.ext
  filter_upwards [reLpCLM_ae (ofRealLpCLM a + Complex.I • ofRealLpCLM b),
    Lp.coeFn_add (ofRealLpCLM a) (Complex.I • ofRealLpCLM b),
    Lp.coeFn_smul Complex.I (ofRealLpCLM b), ofRealLpCLM_ae a, ofRealLpCLM_ae b]
    with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, h4, h5]; simp

/-- Imaginary part of `ofRealLpCLM a + I • ofRealLpCLM b` recovers `b`. -/
theorem imLpCLM_ofReal_add_I_smul
    (a b : Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) :
    imLpCLM (ofRealLpCLM a + Complex.I • ofRealLpCLM b) = b := by
  apply Lp.ext
  filter_upwards [imLpCLM_ae (ofRealLpCLM a + Complex.I • ofRealLpCLM b),
    Lp.coeFn_add (ofRealLpCLM a) (Complex.I • ofRealLpCLM b),
    Lp.coeFn_smul Complex.I (ofRealLpCLM b), ofRealLpCLM_ae a, ofRealLpCLM_ae b]
    with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, h4, h5]; simp

private lemma ofRealLpCLM_re_add_I_smul_im
    (g : Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) :
    ofRealLpCLM (reLpCLM g) + Complex.I • ofRealLpCLM (imLpCLM g) = g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (ofRealLpCLM (reLpCLM g)) (Complex.I • ofRealLpCLM (imLpCLM g)),
    Lp.coeFn_smul Complex.I (ofRealLpCLM (imLpCLM g)), ofRealLpCLM_ae (reLpCLM g),
    ofRealLpCLM_ae (imLpCLM g), reLpCLM_ae g, imLpCLM_ae g]
    with x h1 h2 h3 h4 h5 h6
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, h5, h6, mul_comm]
  exact Complex.re_add_im (g x)

/-- Isometric `ℂ`-linear equivalence between the Hilbert-space complexification
`WithLp 2 (TauCeti.Complexification TMBRealSpace)` and `TMBComplexSpace`. -/
noncomputable def tmbComplexifyEquiv :
    WithLp 2 (TauCeti.Complexification TMBRealSpace) ≃ₗᵢ[ℂ] TMBComplexSpace where
  toFun z := WithLp.toLp 2
    (ofRealLpCLM z.ofLp.re.fst + Complex.I • ofRealLpCLM z.ofLp.im.fst,
     ofRealLpCLM z.ofLp.re.snd + Complex.I • ofRealLpCLM z.ofLp.im.snd)
  invFun w := WithLp.toLp 2
    ⟨WithLp.toLp 2 (reLpCLM w.fst, reLpCLM w.snd),
     WithLp.toLp 2 (imLpCLM w.fst, imLpCLM w.snd)⟩
  map_add' z₁ z₂ := by
    apply WithLp.ofLp_injective 2; ext1 <;> simp <;> abel_nf
  map_smul' c z := by
    apply WithLp.ofLp_injective 2; ext1
    · simpa [WithLp.ofLp_smul, WithLp.smul_fst, WithLp.smul_snd] using
        ofRealLpCLM_complex_smul c z.ofLp.re.fst z.ofLp.im.fst
    · simpa [WithLp.ofLp_smul, WithLp.smul_fst, WithLp.smul_snd] using
        ofRealLpCLM_complex_smul c z.ofLp.re.snd z.ofLp.im.snd
  left_inv z := by
    apply WithLp.ofLp_injective 2; ext1
    · apply WithLp.ofLp_injective 2; ext1 <;> simp [reLpCLM_ofReal_add_I_smul]
    · apply WithLp.ofLp_injective 2; ext1 <;> simp [imLpCLM_ofReal_add_I_smul]
  right_inv w := by
    apply WithLp.ofLp_injective 2; ext1 <;> simp [ofRealLpCLM_re_add_I_smul_im]
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.complexification_norm_sq_eq, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖ofRealLpCLM z.ofLp.re.fst + Complex.I • ofRealLpCLM z.ofLp.im.fst‖ ^ 2 +
        ‖ofRealLpCLM z.ofLp.re.snd + Complex.I • ofRealLpCLM z.ofLp.im.snd‖ ^ 2 =
      (‖z.ofLp.re.fst‖ ^ 2 + ‖z.ofLp.re.snd‖ ^ 2) +
        (‖z.ofLp.im.fst‖ ^ 2 + ‖z.ofLp.im.snd‖ ^ 2)
    rw [norm_sq_ofReal_add_I_smul, norm_sq_ofReal_add_I_smul]; ring

theorem tmbComplexifyEquiv_def (z : WithLp 2 (TauCeti.Complexification TMBRealSpace)) :
    tmbComplexifyEquiv z = WithLp.toLp 2
      (ofRealLpCLM z.ofLp.re.fst + Complex.I • ofRealLpCLM z.ofLp.im.fst,
       ofRealLpCLM z.ofLp.re.snd + Complex.I • ofRealLpCLM z.ofLp.im.snd) := rfl

@[simp] theorem tmbComplexifyEquiv_apply_fst
    (z : WithLp 2 (TauCeti.Complexification TMBRealSpace)) :
    (tmbComplexifyEquiv z).fst =
      ofRealLpCLM z.ofLp.re.fst + Complex.I • ofRealLpCLM z.ofLp.im.fst := rfl
@[simp] theorem tmbComplexifyEquiv_apply_snd
    (z : WithLp 2 (TauCeti.Complexification TMBRealSpace)) :
    (tmbComplexifyEquiv z).snd =
      ofRealLpCLM z.ofLp.re.snd + Complex.I • ofRealLpCLM z.ofLp.im.snd := rfl
@[simp] theorem tmbComplexifyEquiv_symm_re_fst (w : TMBComplexSpace) :
    (tmbComplexifyEquiv.symm w).ofLp.re.fst = reLpCLM w.fst := rfl
@[simp] theorem tmbComplexifyEquiv_symm_re_snd (w : TMBComplexSpace) :
    (tmbComplexifyEquiv.symm w).ofLp.re.snd = reLpCLM w.snd := rfl
@[simp] theorem tmbComplexifyEquiv_symm_im_fst (w : TMBComplexSpace) :
    (tmbComplexifyEquiv.symm w).ofLp.im.fst = imLpCLM w.fst := rfl
@[simp] theorem tmbComplexifyEquiv_symm_im_snd (w : TMBComplexSpace) :
    (tmbComplexifyEquiv.symm w).ofLp.im.snd = imLpCLM w.snd := rfl

/-- `tmbComplexifyEquiv` preserves the complex inner product. -/
theorem inner_tmbComplexifyEquiv
    (z w : WithLp 2 (TauCeti.Complexification TMBRealSpace)) :
    ⟪tmbComplexifyEquiv z, tmbComplexifyEquiv w⟫_ℂ = ⟪z, w⟫_ℂ :=
  tmbComplexifyEquiv.inner_map_map z w

/-- Continuous `ℂ`-linear equivalence between the Taylor-normed complexification
`TauCeti.Complexification TMBRealSpace` and `TMBComplexSpace`. -/
noncomputable def tmbComplexifyCLE :
    TauCeti.Complexification TMBRealSpace ≃L[ℂ] TMBComplexSpace :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    ((WithLp.linearEquiv 2 ℂ (TauCeti.Complexification TMBRealSpace)).symm.trans
      tmbComplexifyEquiv.toLinearEquiv)
    2 2
    (fun z ↦ by
      change ‖tmbComplexifyEquiv (WithLp.toLp 2 z)‖ ≤ 2 * ‖z‖
      rw [tmbComplexifyEquiv.norm_map, WithLp.complexification_norm_eq]
      have hsplit : WithLp.toLp 2 (z.re, z.im) =
          WithLp.toLp 2 (z.re, (0 : TMBRealSpace)) +
            WithLp.toLp 2 ((0 : TMBRealSpace), z.im) := by
        apply WithLp.ofLp_injective 2; ext <;> simp
      have hle : ‖WithLp.toLp 2 (z.re, z.im)‖ ≤ ‖z.re‖ + ‖z.im‖ := by
        rw [hsplit]
        refine (norm_add_le _ _).trans_eq ?_
        rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]
      have hr := TauCeti.Complexification.norm_re_le z
      have hi := TauCeti.Complexification.norm_im_le z
      linarith)
    (fun w ↦ by
      change ‖(tmbComplexifyEquiv.symm w).ofLp‖ ≤ 2 * ‖w‖
      have hle := TauCeti.Complexification.norm_le_norm_re_add_norm_im
        (tmbComplexifyEquiv.symm w).ofLp
      have hre : ‖(tmbComplexifyEquiv.symm w).ofLp.re‖ ≤ ‖tmbComplexifyEquiv.symm w‖ := by
        rw [WithLp.complexification_norm_eq]; exact WithLp.norm_fst_le (x := WithLp.toLp 2 (_, _))
      have him : ‖(tmbComplexifyEquiv.symm w).ofLp.im‖ ≤ ‖tmbComplexifyEquiv.symm w‖ := by
        rw [WithLp.complexification_norm_eq]; exact WithLp.norm_snd_le (x := WithLp.toLp 2 (_, _))
      rw [tmbComplexifyEquiv.symm.norm_map] at hre him; linarith)

@[simp] theorem tmbComplexifyCLE_apply (z : TauCeti.Complexification TMBRealSpace) :
    tmbComplexifyCLE z = tmbComplexifyEquiv (WithLp.toLp 2 z) := rfl
@[simp] theorem tmbComplexifyCLE_symm_apply (w : TMBComplexSpace) :
    tmbComplexifyCLE.symm w = (tmbComplexifyEquiv.symm w).ofLp := rfl

/-- The nonnegative cone `X_+` of pairs `(c, q) ∈ TMBRealSpace` with `0 ≤ c` and `0 ≤ q`
almost everywhere on `(-2, 2)`. -/
def tmbNonnegCone : Set TMBRealSpace :=
  {u | (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2), 0 ≤ u.fst x) ∧
    (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2), 0 ≤ u.snd x)}

theorem tmbNonnegCone_def :
    tmbNonnegCone =
      {u : TMBRealSpace |
        (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2), 0 ≤ u.fst x) ∧
        (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2), 0 ≤ u.snd x)} := rfl

@[simp, grind =] theorem mem_tmbNonnegCone_iff {u : TMBRealSpace} :
    u ∈ tmbNonnegCone ↔
      (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2), 0 ≤ u.fst x) ∧
      (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2), 0 ≤ u.snd x) := Iff.rfl

theorem mem_tmbNonnegCone_iff_le {u : TMBRealSpace} :
    u ∈ tmbNonnegCone ↔ 0 ≤ u.fst ∧ 0 ≤ u.snd :=
  and_congr (by simpa [EventuallyLE] using Lp.coeFn_nonneg u.fst)
    (by simpa [EventuallyLE] using Lp.coeFn_nonneg u.snd)

theorem isClosed_tmbNonnegCone : IsClosed tmbNonnegCone := by
  have heq : tmbNonnegCone =
      ((WithLp.fstL 2 ℝ (Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)))
        (Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)))) ⁻¹' Set.Ici 0) ∩
      ((WithLp.sndL 2 ℝ (Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)))
        (Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)))) ⁻¹' Set.Ici 0) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici, WithLp.fstL_apply,
      WithLp.sndL_apply]
    exact mem_tmbNonnegCone_iff_le
  rw [heq]
  exact (isClosed_Ici.preimage (WithLp.fstL 2 ℝ _ _).continuous).inter
    (isClosed_Ici.preimage (WithLp.sndL 2 ℝ _ _).continuous)

theorem tmbNonnegCone_reproducing (u : TMBRealSpace) :
    ∃ x ∈ tmbNonnegCone, ∃ y ∈ tmbNonnegCone, u = x - y := by
  refine ⟨WithLp.toLp 2 (u.fst⁺, u.snd⁺), ?_, WithLp.toLp 2 (u.fst⁻, u.snd⁻), ?_, ?_⟩
  · rw [mem_tmbNonnegCone_iff_le]; exact ⟨posPart_nonneg u.fst, posPart_nonneg u.snd⟩
  · rw [mem_tmbNonnegCone_iff_le]; exact ⟨negPart_nonneg u.fst, negPart_nonneg u.snd⟩
  · apply WithLp.ofLp_injective 2; ext1 <;> exact (posPart_sub_negPart _).symm

theorem isTotalCone_tmbNonnegCone : IsTotalCone tmbNonnegCone := by
  rw [isTotalCone_iff, isProperConvexCone_iff]
  refine ⟨⟨isClosed_tmbNonnegCone, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx y hy a b ha hb _
    rw [mem_tmbNonnegCone_iff_le] at hx hy ⊢
    exact ⟨add_nonneg (smul_nonneg ha hx.1) (smul_nonneg hb hy.1),
      add_nonneg (smul_nonneg ha hx.2) (smul_nonneg hb hy.2)⟩
  · rw [mem_tmbNonnegCone_iff_le]; exact ⟨le_rfl, le_rfl⟩
  · intro c hc x hx
    rw [mem_tmbNonnegCone_iff_le] at hx ⊢
    exact ⟨smul_nonneg hc hx.1, smul_nonneg hc hx.2⟩
  · intro x hx hnx
    rw [mem_tmbNonnegCone_iff_le] at hx hnx
    exact WithLp.ofLp_injective 2 (Prod.ext (le_antisymm (neg_nonneg.mp hnx.1) hx.1)
      (le_antisymm (neg_nonneg.mp hnx.2) hx.2))
  · have huniv : {z : TMBRealSpace | ∃ x ∈ tmbNonnegCone, ∃ y ∈ tmbNonnegCone, z = x - y} =
        Set.univ := Set.eq_univ_of_forall tmbNonnegCone_reproducing
    rw [huniv]; exact dense_univ

/-- Natural quadratic energy `E(u) = (1 / 2) ‖u‖²` on `TMBRealSpace`. -/
noncomputable def tmbEnergyReal (u : TMBRealSpace) : ℝ := (1 / 2 : ℝ) * ‖u‖ ^ 2
theorem tmbEnergyReal_def (u : TMBRealSpace) : tmbEnergyReal u = (1 / 2 : ℝ) * ‖u‖ ^ 2 := rfl

/-- Natural quadratic energy `E(u) = (1 / 2) ‖u‖²` on `TMBComplexSpace`. -/
noncomputable def tmbEnergyComplex (u : TMBComplexSpace) : ℝ := (1 / 2 : ℝ) * ‖u‖ ^ 2
theorem tmbEnergyComplex_def (u : TMBComplexSpace) :
    tmbEnergyComplex u = (1 / 2 : ℝ) * ‖u‖ ^ 2 := rfl

theorem tmbEnergyReal_nonneg (u : TMBRealSpace) : 0 ≤ tmbEnergyReal u := by
  rw [tmbEnergyReal_def]; positivity

theorem tmbEnergyComplex_nonneg (u : TMBComplexSpace) : 0 ≤ tmbEnergyComplex u := by
  rw [tmbEnergyComplex_def]; positivity

theorem tmbEnergyReal_eq_zero_iff {u : TMBRealSpace} : tmbEnergyReal u = 0 ↔ u = 0 := by
  rw [tmbEnergyReal_def, mul_eq_zero]; simp

theorem tmbEnergyComplex_eq_zero_iff {u : TMBComplexSpace} : tmbEnergyComplex u = 0 ↔ u = 0 := by
  rw [tmbEnergyComplex_def, mul_eq_zero]; simp

theorem tmbEnergyReal_eq_half_inner (u : TMBRealSpace) :
    tmbEnergyReal u = (1 / 2 : ℝ) * ⟪u, u⟫_ℝ := by
  rw [tmbEnergyReal_def, real_inner_self_eq_norm_sq]

theorem tmbEnergyComplex_eq_half_re_inner (u : TMBComplexSpace) :
    tmbEnergyComplex u = (1 / 2 : ℝ) * (⟪u, u⟫_ℂ).re := by
  rw [tmbEnergyComplex_def]
  change (1 / 2 : ℝ) * ‖u‖ ^ 2 = (1 / 2 : ℝ) * RCLike.re ⟪u, u⟫_ℂ
  rw [inner_self_eq_norm_sq]

theorem tmbEnergyReal_eq_integral (u : TMBRealSpace) :
    tmbEnergyReal u = (1 / 2 : ℝ) *
      ∫ x in Set.Ioo (-2 : ℝ) 2, (u.fst x ^ 2 + u.snd x ^ 2) := by
  rw [tmbEnergyReal_def, WithLp.prod_norm_sq_eq_of_L2,
    ← Lp.integral_norm_sq_eq_norm_sq u.fst, ← Lp.integral_norm_sq_eq_norm_sq u.snd,
    ← integral_add (Lp.memLp u.fst).norm.integrable_sq (Lp.memLp u.snd).norm.integrable_sq]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [Real.norm_eq_abs, sq_abs]

theorem tmbEnergyReal_eq_intervalIntegral (u : TMBRealSpace) :
    tmbEnergyReal u = (1 / 2 : ℝ) * ∫ x in (-2 : ℝ)..2, (u.fst x ^ 2 + u.snd x ^ 2) := by
  rw [tmbEnergyReal_eq_integral, intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo]

theorem tmbEnergyComplex_eq_integral (u : TMBComplexSpace) :
    tmbEnergyComplex u = (1 / 2 : ℝ) *
      ∫ x in Set.Ioo (-2 : ℝ) 2, (‖u.fst x‖ ^ 2 + ‖u.snd x‖ ^ 2) := by
  rw [tmbEnergyComplex_def, WithLp.prod_norm_sq_eq_of_L2,
    ← Lp.integral_norm_sq_eq_norm_sq u.fst, ← Lp.integral_norm_sq_eq_norm_sq u.snd,
    ← integral_add (Lp.memLp u.fst).norm.integrable_sq (Lp.memLp u.snd).norm.integrable_sq]

theorem tmbEnergyComplex_eq_intervalIntegral (u : TMBComplexSpace) :
    tmbEnergyComplex u = (1 / 2 : ℝ) * ∫ x in (-2 : ℝ)..2, (‖u.fst x‖ ^ 2 + ‖u.snd x‖ ^ 2) := by
  rw [tmbEnergyComplex_eq_integral, intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo]

/-! ### 4. Zone Restriction, Gluing, and Integral Splitting -/

/-- Continuous linear restriction from `L²(-2, 2; 𝕜)` onto zone `i : Fin 4`. -/
noncomputable def zoneRestrictLp (𝕜 : Type*) [RCLike 𝕜] (i : Fin 4) :
    Lp 𝕜 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)) →L[𝕜]
      Lp 𝕜 2 (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ((Lp.memLp f).mono_measure
          (Measure.restrict_mono (Ioo_zone_subset_Ioo i) le_rfl)).toLp _
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _
          (ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (Lp.coeFn_add f g))
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _
          (ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (Lp.coeFn_smul c f)) }
    1
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_mono_measure _ (Measure.restrict_mono (Ioo_zone_subset_Ioo i) le_rfl))

theorem zoneRestrictLp_ae (𝕜 : Type*) [RCLike 𝕜] (i : Fin 4)
    (f : Lp 𝕜 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) :
    zoneRestrictLp 𝕜 i f =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_measure
    (Measure.restrict_mono (Ioo_zone_subset_Ioo i) le_rfl))

/-- Continuous linear gluing of four zone `L²` functions into `L²(-2, 2; 𝕜)` via extension by
zero. -/
noncomputable def glueZoneLp (𝕜 : Type*) [RCLike 𝕜] :
    (∀ i : Fin 4, Lp 𝕜 2 (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i)))) →L[𝕜]
      Lp 𝕜 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∑ i : Fin 4,
        TauCeti.extendByZeroLpₗᵢ 𝕜 volume
          (measurableSet_Ioo.nullMeasurableSet :
            NullMeasurableSet (Set.Ioo (zoneLeft i) (zoneRight i)) volume)
          (Ioo_zone_subset_Ioo i) (f i)
      map_add' := fun f g ↦ by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, map_smul, Finset.smul_sum] }
    4
    fun f ↦ by
      change ‖∑ i : Fin 4, TauCeti.extendByZeroLpₗᵢ 𝕜 volume
          (measurableSet_Ioo.nullMeasurableSet :
            NullMeasurableSet (Set.Ioo (zoneLeft i) (zoneRight i)) volume)
          (Ioo_zone_subset_Ioo i) (f i)‖ ≤ 4 * ‖f‖
      refine (norm_sum_le Finset.univ _).trans ?_
      have hterm : ∀ i : Fin 4,
          ‖TauCeti.extendByZeroLpₗᵢ 𝕜 volume
              (measurableSet_Ioo.nullMeasurableSet :
                NullMeasurableSet (Set.Ioo (zoneLeft i) (zoneRight i)) volume)
              (Ioo_zone_subset_Ioo i) (f i)‖ ≤
            ‖f‖ := fun i ↦ by
        rw [LinearIsometry.norm_map]; exact norm_le_pi_norm f i
      calc ∑ i : Fin 4, ‖TauCeti.extendByZeroLpₗᵢ 𝕜 volume
            (measurableSet_Ioo.nullMeasurableSet :
              NullMeasurableSet (Set.Ioo (zoneLeft i) (zoneRight i)) volume)
            (Ioo_zone_subset_Ioo i) (f i)‖
          ≤ ∑ _i : Fin 4, ‖f‖ := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = 4 * ‖f‖ := by simp

theorem glueZoneLp_apply (𝕜 : Type*) [RCLike 𝕜]
    (f : ∀ i : Fin 4, Lp 𝕜 2 (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i)))) :
    glueZoneLp 𝕜 f = ∑ i : Fin 4,
      TauCeti.extendByZeroLpₗᵢ 𝕜 volume
        (measurableSet_Ioo.nullMeasurableSet :
          NullMeasurableSet (Set.Ioo (zoneLeft i) (zoneRight i)) volume)
        (Ioo_zone_subset_Ioo i) (f i) := rfl

theorem glueZoneLp_ae_zone (𝕜 : Type*) [RCLike 𝕜]
    (f : ∀ i : Fin 4, Lp 𝕜 2 (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i)))) (j : Fin 4) :
    (glueZoneLp 𝕜 f : ℝ → 𝕜) =ᵐ[volume.restrict (Set.Ioo (zoneLeft j) (zoneRight j))] f j := by
  have hsum : (glueZoneLp 𝕜 f : ℝ → 𝕜) =ᵐ[volume.restrict (Set.Ioo (zoneLeft j) (zoneRight j))]
      fun x ↦ ∑ i : Fin 4, (TauCeti.extendByZeroLpₗᵢ 𝕜 volume
        (measurableSet_Ioo.nullMeasurableSet :
          NullMeasurableSet (Set.Ioo (zoneLeft i) (zoneRight i)) volume)
        (Ioo_zone_subset_Ioo i) (f i) : ℝ → 𝕜) x := by
    rw [glueZoneLp_apply]
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo j) <|
      Lp.coeFn_fun_finsetSum Finset.univ fun i ↦
        TauCeti.extendByZeroLpₗᵢ 𝕜 volume
          (measurableSet_Ioo.nullMeasurableSet :
            NullMeasurableSet (Set.Ioo (zoneLeft i) (zoneRight i)) volume)
          (Ioo_zone_subset_Ioo i) (f i)
  have hterm : ∀ i : Fin 4, ∀ᵐ x ∂volume.restrict (Set.Ioo (zoneLeft j) (zoneRight j)),
      (TauCeti.extendByZeroLpₗᵢ 𝕜 volume
        (measurableSet_Ioo.nullMeasurableSet :
          NullMeasurableSet (Set.Ioo (zoneLeft i) (zoneRight i)) volume)
        (Ioo_zone_subset_Ioo i) (f i) : ℝ → 𝕜) x =
          if i = j then (f j : ℝ → 𝕜) x else 0 := fun i ↦ by
    rcases eq_or_ne i j with rfl | hij
    · exact (TauCeti.coeFn_extendByZeroLpₗᵢ_restrict 𝕜
        (measurableSet_Ioo.nullMeasurableSet :
          NullMeasurableSet (Set.Ioo (zoneLeft i) (zoneRight i)) volume)
        (Ioo_zone_subset_Ioo i) (f i)).mono fun x hx ↦ by simp [hx]
    · simp only [hij, ↓reduceIte]
      have h0 := ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo j)
        (TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem 𝕜
          (measurableSet_Ioo.nullMeasurableSet :
            NullMeasurableSet (Set.Ioo (zoneLeft i) (zoneRight i)) volume)
          (Ioo_zone_subset_Ioo i) (f i))
      filter_upwards [h0, ae_restrict_mem measurableSet_Ioo] with x hx hxj
      exact hx (Set.disjoint_right.mp (pairwise_disjoint_Ioo_zone hij) hxj)
  filter_upwards [hsum, ae_all_iff.mpr hterm] with x hx1 hx2
  rw [hx1]; simp [hx2]

@[simp]
theorem zoneRestrictLp_glueZoneLp (𝕜 : Type*) [RCLike 𝕜]
    (f : ∀ i : Fin 4, Lp 𝕜 2 (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i)))) (j : Fin 4) :
    zoneRestrictLp 𝕜 j (glueZoneLp 𝕜 f) = f j :=
  Lp.ext ((zoneRestrictLp_ae 𝕜 j (glueZoneLp 𝕜 f)).trans (glueZoneLp_ae_zone 𝕜 f j))

/-- Almost every point in `(-2, 2)` belongs to one of the four open zones `I_i`. -/
theorem ae_mem_iUnion_zone_Ioo :
    ∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
      ∃ i : Fin 4, x ∈ Set.Ioo (zoneLeft i) (zoneRight i) := by
  have hfinite : ({(-1 : ℝ), 0, 1} : Set ℝ).Countable := by simp
  have hnull : ∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
      x ∉ ({(-1 : ℝ), 0, 1} : Set ℝ) :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (hfinite.measure_zero volume))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hnull] with x hx hnx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnx
  rcases lt_or_gt_of_ne hnx.1 with hm1 | hm1
  · exact ⟨0, by simp [hx.1, hm1]⟩
  · rcases lt_or_gt_of_ne hnx.2.1 with h0 | h0
    · exact ⟨1, by simp [hm1, h0]⟩
    · rcases lt_or_gt_of_ne hnx.2.2 with h1 | h1
      · exact ⟨2, by simp [h0, h1]⟩
      · exact ⟨3, by simp [h1, hx.2]⟩

@[simp]
theorem glueZoneLp_zoneRestrictLp (𝕜 : Type*) [RCLike 𝕜]
    (g : Lp 𝕜 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) :
    glueZoneLp 𝕜 (fun i ↦ zoneRestrictLp 𝕜 i g) = g := by
  apply Lp.ext
  have hzones : ∀ i : Fin 4, ∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
      x ∈ Set.Ioo (zoneLeft i) (zoneRight i) →
        (glueZoneLp 𝕜 (fun i ↦ zoneRestrictLp 𝕜 i g) : ℝ → 𝕜) x = g x := fun i ↦ by
    have h := (glueZoneLp_ae_zone 𝕜 (fun k ↦ zoneRestrictLp 𝕜 k g) i).trans
      (zoneRestrictLp_ae 𝕜 i g)
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at h
    exact ae_restrict_of_ae h
  filter_upwards [ae_mem_iUnion_zone_Ioo, ae_all_iff.mpr hzones] with x ⟨i, hi⟩ hx
  exact hx i hi

theorem norm_glueZoneLp_sub_le (𝕜 : Type*) [RCLike 𝕜]
    (f : ∀ i : Fin 4, Lp 𝕜 2 (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))))
    (g : Lp 𝕜 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) :
    ‖glueZoneLp 𝕜 f - g‖ ≤ ∑ i : Fin 4, ‖f i - zoneRestrictLp 𝕜 i g‖ := by
  calc ‖glueZoneLp 𝕜 f - g‖
      = ‖glueZoneLp 𝕜 (fun i ↦ f i - zoneRestrictLp 𝕜 i g)‖ := by
        nth_rw 1 [← glueZoneLp_zoneRestrictLp 𝕜 g]; rw [← map_sub]; rfl
    _ ≤ ∑ i : Fin 4, ‖TauCeti.extendByZeroLpₗᵢ 𝕜 volume
          (measurableSet_Ioo.nullMeasurableSet :
            NullMeasurableSet (Set.Ioo (zoneLeft i) (zoneRight i)) volume)
          (Ioo_zone_subset_Ioo i) (f i - zoneRestrictLp 𝕜 i g)‖ := by
        rw [glueZoneLp_apply]; exact norm_sum_le Finset.univ _
    _ = ∑ i : Fin 4, ‖f i - zoneRestrictLp 𝕜 i g‖ :=
        Finset.sum_congr rfl fun i _ ↦ LinearIsometry.norm_map _ _

/-- Decomposition of an integral over `(-2, 2)` into the sum of the four zone interval integrals.
-/
theorem integral_Ioo_eq_sum_zones {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hf : IntegrableOn f (Set.Ioo (-2 : ℝ) 2) volume) :
    ∫ x in Set.Ioo (-2 : ℝ) 2, f x = ∑ i : Fin 4, ∫ x in zoneLeft i..zoneRight i, f x := by
  have hint : IntervalIntegrable f volume (-2) 2 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 hf
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
  have hsub : ∀ (a b : ℝ), -2 ≤ a → a ≤ b → b ≤ 2 → IntervalIntegrable f volume a b :=
    fun a b ha hab hb ↦ hint.mono_set (uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨ha, hab.trans hb⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨ha.trans hab, hb⟩)))
  have h1 := hsub (-2) (-1) (by norm_num) (by norm_num) (by norm_num)
  have h2 := hsub (-1) 0 (by norm_num) (by norm_num) (by norm_num)
  have h3 := hsub 0 1 (by norm_num) (by norm_num) (by norm_num)
  have h4 := hsub 1 2 (by norm_num) (by norm_num) (by norm_num)
  rw [Fin.sum_univ_four]
  simp only [zoneLeft_zero, zoneRight_zero, zoneLeft_one, zoneRight_one,
    zoneLeft_two, zoneRight_two, zoneLeft_three, zoneRight_three]
  rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
    intervalIntegral.integral_add_adjacent_intervals ((h1.trans h2).trans h3) h4]

end Papers.arxiv_2605_15973
