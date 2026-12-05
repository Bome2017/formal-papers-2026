module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew P. Grace, David Richter,
   "Development and application of a multiphase Lagrangian structure function model in
   anisotropic turbulence", arXiv:2607.03455 (v1), https://arxiv.org/abs/2607.03455. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03455.MaxeyRiley
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Flow Phase Structure Functions, Anisotropy Scaling, and Channel DNS Model (§2.2, §2.3, §2.4.1)

Formalizes the open-channel forced incompressible Navier–Stokes Poiseuille model, the fluid phase
second-order structure function anisotropy measure `η^{(f)}`, the dissipative and inertial
small-scale isotropy limits, the logarithmic-layer monotonicity and saturation toward `1`, the
uncorrelated outer-scale limit, and the variance identity for uncorrelated or independent fields,
all under standard Lean axioms.

## Source correspondence
- `main.tex` (`arXiv:2607.03455v1`), §2.2
  (`\label{sect:carrier}`, lines 221–228): horizontal/vertical second-order structure functions.
- `main.tex`, §2.3 (lines 230–266): dissipative range
  (`\eqref{flow diss range}`), inertial sub-range, logarithmic range (`\eqref{flow log range}`),
  uncorrelated outer-scale limit (`\eqref{integral flow dynamics}`), and flow phase anisotropy
  (`\eqref{flow anisotropy}`).
- `main.tex`, §2.4.1 (`\label{sect:model}`, lines 297–304) and
  `fig1_schematic.pdf`: open-channel forced incompressible Navier–Stokes system with no-slip lower
  boundary `z = 0` and no-stress upper boundary `z = h`.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_03455

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace Laplacian Gradient

/-! ### Open-Channel Forced Incompressible Navier–Stokes Model (`main.tex:298-304`) -/

/-- Laminar open-channel Poiseuille velocity profile
`u(t, x) = Reτ * (h * x₂ - x₂² / 2) x̂` in `EuclideanSpace ℝ (Fin 3)`. -/
def channelPoiseuilleVel (Reτ h : ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  fun (_, x) ↦ (Reτ * (h * x 2 - x 2 ^ 2 / 2)) • EuclideanSpace.single 0 1

theorem channelPoiseuilleVel_def :
    channelPoiseuilleVel = fun (Reτ h : ℝ) (_, x) ↦
      (Reτ * (h * x 2 - x 2 ^ 2 / 2)) • EuclideanSpace.single 0 1 := by rfl

@[simp]
theorem channelPoiseuilleVel_apply (Reτ h t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    channelPoiseuilleVel Reτ h (t, x) =
      (Reτ * (h * x 2 - x 2 ^ 2 / 2)) • EuclideanSpace.single 0 1 := by rfl

theorem channelPoiseuilleVel_zero (Reτ h t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    channelPoiseuilleVel Reτ h (t, x) 0 = Reτ * (h * x 2 - x 2 ^ 2 / 2) := by
  simp [channelPoiseuilleVel_apply]

theorem channelPoiseuilleVel_one (Reτ h t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    channelPoiseuilleVel Reτ h (t, x) 1 = 0 := by
  simp [channelPoiseuilleVel_apply]

theorem channelPoiseuilleVel_two (Reτ h t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    channelPoiseuilleVel Reτ h (t, x) 2 = 0 := by
  simp [channelPoiseuilleVel_apply]

/-- Unit streamwise body forcing `x̂ = e₀` (`main.tex:300-303`). -/
def channelUnitForcing : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  fun _ ↦ EuclideanSpace.single 0 1

theorem channelUnitForcing_def :
    channelUnitForcing = fun (_ : ℝ × EuclideanSpace ℝ (Fin 3)) ↦
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by rfl

@[simp]
theorem channelUnitForcing_apply (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    channelUnitForcing q = EuclideanSpace.single 0 1 := by rfl

private def poiseuilleProfile (Reτ h z : ℝ) : ℝ :=
  Reτ * (h * z - z ^ 2 / 2)

private theorem hasDerivAt_poiseuilleProfile (Reτ h z : ℝ) :
    HasDerivAt (poiseuilleProfile Reτ h) (Reτ * (h - z)) z := by
  have hz1 : HasDerivAt (fun s : ℝ ↦ h * s) h z := by
    simpa using (hasDerivAt_id z).const_mul h
  have hz2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) z z := by
    simpa using ((hasDerivAt_pow 2 z).div_const 2)
  have hsub : HasDerivAt (fun s : ℝ ↦ h * s - s ^ 2 / 2) (h - z) z := hz1.fun_sub hz2
  exact hsub.const_mul Reτ

private theorem contDiff_poiseuilleProfile (Reτ h : ℝ) :
    ContDiff ℝ ⊤ (poiseuilleProfile Reτ h) := by
  unfold poiseuilleProfile
  exact contDiff_const.mul ((contDiff_const.mul contDiff_id).sub
    ((contDiff_id.pow 2).div_const 2))

theorem contDiff_channelPoiseuilleVel (Reτ h t : ℝ) :
    ContDiff ℝ 2 (fun x ↦ channelPoiseuilleVel Reτ h (t, x)) := by
  have hprof : ContDiff ℝ 2 (poiseuilleProfile Reτ h) :=
    (contDiff_poiseuilleProfile Reτ h).of_le (by simp)
  have hcomp : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦
      poiseuilleProfile Reτ h (x 2)) :=
    hprof.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hfun : (fun x ↦ channelPoiseuilleVel Reτ h (t, x)) =
      fun x ↦ poiseuilleProfile Reτ h (x 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    rfl
  rw [hfun]
  exact hcomp.smul contDiff_const

theorem fderiv_channelPoiseuilleVel (Reτ h t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y ↦ channelPoiseuilleVel Reτ h (t, y)) x =
      ((Reτ * (h - x 2)) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))).smulRight
        (EuclideanSpace.single 0 1) := by
  let p2 := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hd_comp : HasFDerivAt (poiseuilleProfile Reτ h ∘ ⇑p2)
      ((Reτ * (h - x 2)) • p2) x :=
    (hasDerivAt_poiseuilleProfile Reτ h (p2 x)).comp_hasFDerivAt x p2.hasFDerivAt
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ poiseuilleProfile Reτ h (y 2))
      ((Reτ * (h - x 2)) • p2) x := hd_comp
  have hfun : (fun y ↦ channelPoiseuilleVel Reτ h (t, y)) =
      fun y ↦ poiseuilleProfile Reτ h (y 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    rfl
  rw [hfun]
  exact (hd.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).fderiv

theorem pointwiseDiv_channelPoiseuilleVel (Reτ h t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ channelPoiseuilleVel Reτ h (t, y)) x = 0 := by
  rw [TauCeti.PDE.pointwiseDiv_apply, fderiv_channelPoiseuilleVel,
    ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight]
  simp

theorem isClassicalDivergenceFreeOn_channelPoiseuilleVel
    (Reτ h t : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (fun y ↦ channelPoiseuilleVel Reτ h (t, y)) :=
  ⟨((contDiff_channelPoiseuilleVel Reτ h t).differentiable (by simp)).differentiableOn,
    fun x _ ↦ pointwiseDiv_channelPoiseuilleVel Reτ h t x⟩

theorem directionalConvection_channelPoiseuilleVel_self
    (Reτ h t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.directionalConvection
      (fun y ↦ channelPoiseuilleVel Reτ h (t, y))
      (fun y ↦ channelPoiseuilleVel Reτ h (t, y)) x = 0 := by
  rw [TauCeti.PDE.directionalConvection_apply, fderiv_channelPoiseuilleVel]
  simp [channelPoiseuilleVel_apply]

theorem laplacian_channelPoiseuilleVel (Reτ h t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (fun y ↦ channelPoiseuilleVel Reτ h (t, y)) x = (-Reτ) • EuclideanSpace.single 0 1 := by
  let p2 := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let L0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := p2.smulRight e0
  have hf1 : fderiv ℝ (fun y ↦ channelPoiseuilleVel Reτ h (t, y)) =
      fun y ↦ (Reτ * (h - y 2)) • L0 := by
    ext y v i
    rw [fderiv_channelPoiseuilleVel]
    simp [p2, e0, L0]
  have hd_lin : HasDerivAt (fun z : ℝ ↦ Reτ * (h - z)) (-Reτ) (p2 x) := by
    have hsub : HasDerivAt (fun z : ℝ ↦ h - z) (-1) (p2 x) := by
      simpa using (hasDerivAt_const (p2 x) h).fun_sub (hasDerivAt_id (p2 x))
    simpa using hsub.const_mul Reτ
  have hfd2_comp : HasFDerivAt ((fun z : ℝ ↦ Reτ * (h - z)) ∘ ⇑p2) ((-Reτ) • p2) x :=
    hd_lin.comp_hasFDerivAt x p2.hasFDerivAt
  have hfd2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (Reτ * (h - y 2)) • L0)
      (((-Reτ) • p2).smulRight L0) x :=
    hfd2_comp.smul_const L0
  rw [TauCeti.laplacian_eq_traceL, hf1, hfd2.fderiv, TauCeti.traceL_apply]
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3))
  have hterm : ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))),
      (((-Reτ) • p2).smulRight L0) (b i) (b i) =
      (-Reτ * (⟪verticalUnit, b i⟫_ℝ * ⟪verticalUnit, b i⟫_ℝ)) • e0 := by
    intro i
    simp [p2, L0, smul_smul, mul_assoc]
  simp_rw [hterm, ← Finset.sum_smul, ← Finset.mul_sum]
  have hparseval :
      ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))),
        ⟪verticalUnit, b i⟫_ℝ * ⟪verticalUnit, b i⟫_ℝ = 1 := by
    have hsum := OrthonormalBasis.sum_inner_mul_inner b verticalUnit verticalUnit
    have hnorm : ⟪verticalUnit, verticalUnit⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, verticalUnit_norm, one_pow]
    simpa [real_inner_comm, hnorm] using hsum
  rw [hparseval, mul_one]

/-- The laminar open-channel Poiseuille velocity `(t, x) ↦ Reτ (h x₂ - x₂² / 2) x̂` with zero
pressure solves the forced incompressible Navier–Stokes equations (`main.tex:300-302`) with
kinematic viscosity `Reτ⁻¹` and unit streamwise forcing `channelUnitForcing` on `ℝ × ℝ³` for
every `Reτ > 0` and `h : ℝ`. -/
theorem isClassicalNavierStokesOn_channelPoiseuille {Reτ : ℝ} (hRe : 0 < Reτ) (h : ℝ) :
    TauCeti.PDE.IsClassicalNavierStokesOn Reτ⁻¹ channelUnitForcing Set.univ Set.univ
      (channelPoiseuilleVel Reτ h) 0 := by
  intro t _
  refine ⟨(contDiff_channelPoiseuilleVel Reτ h t).contDiffOn,
    isClassicalDivergenceFreeOn_channelPoiseuilleVel Reτ h t Set.univ,
    differentiableOn_const 0, fun x _ ↦ ⟨differentiableAt_const _, ?_⟩⟩
  have hdt : deriv (fun _ : ℝ ↦ channelPoiseuilleVel Reτ h (t, x)) t = 0 :=
    deriv_const t _
  have hconv := directionalConvection_channelPoiseuilleVel_self Reτ h t x
  have hlap := laplacian_channelPoiseuilleVel Reτ h t x
  have hgp :
      ∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        (0 : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (t, y)) x = 0 := by
    simp [gradient]
  change deriv (fun _ : ℝ ↦ channelPoiseuilleVel Reτ h (t, x)) t +
      TauCeti.PDE.directionalConvection
        (fun y ↦ channelPoiseuilleVel Reτ h (t, y))
        (fun y ↦ channelPoiseuilleVel Reτ h (t, y)) x -
      Reτ⁻¹ • Δ (fun y ↦ channelPoiseuilleVel Reτ h (t, y)) x +
      ∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        (0 : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (t, y)) x = channelUnitForcing (t, x)
  rw [hdt, hconv, hlap, hgp, zero_add, zero_sub, neg_smul, smul_neg, neg_neg, smul_smul,
    inv_mul_cancel₀ hRe.ne', one_smul, add_zero, channelUnitForcing_apply]

/-- Lower-wall no-slip boundary condition (`main.tex:304`): `u(t, x) = 0` at `z = 0`. -/
theorem channelPoiseuilleVel_noSlip (Reτ h t : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x 2 = 0) :
    channelPoiseuilleVel Reτ h (t, x) = 0 := by
  simp [channelPoiseuilleVel_apply, hx]

/-- Upper-boundary no-stress condition (`main.tex:304`): `∂u₀/∂z = 0` along `z • ẑ`
at `z = h`. -/
theorem channelPoiseuilleVel_noStress_deriv (Reτ h t : ℝ) :
    deriv (fun z ↦ channelPoiseuilleVel Reτ h (t, z • verticalUnit) 0) h = 0 := by
  have hfun : (fun z ↦ channelPoiseuilleVel Reτ h (t, z • verticalUnit) 0) =
      poiseuilleProfile Reτ h := by
    ext z
    simp [poiseuilleProfile]
  rw [hfun, (hasDerivAt_poiseuilleProfile Reτ h h).deriv]
  simp

/-- Upper-boundary no-stress condition (`main.tex:304`): `∂u₀/∂z = 0` along vertical fibers
`x + (z - x₂) • ẑ` at `z = h`. -/
theorem channelPoiseuilleVel_noStress_deriv_shift
    (Reτ h t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    deriv (fun z ↦ channelPoiseuilleVel Reτ h (t, x + (z - x 2) • verticalUnit) 0) h = 0 := by
  have hfun : (fun z ↦ channelPoiseuilleVel Reτ h (t, x + (z - x 2) • verticalUnit) 0) =
      poiseuilleProfile Reτ h := by
    ext z
    simp [poiseuilleProfile]
  rw [hfun, (hasDerivAt_poiseuilleProfile Reτ h h).deriv]
  simp

/-- Upper-boundary no-stress condition in Fréchet derivative form (`main.tex:304`):
`Du(x)(ẑ) = 0` whenever `x₂ = h`. -/
theorem channelPoiseuilleVel_noStress_fderiv
    (Reτ h t : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x 2 = h) :
    fderiv ℝ (fun y ↦ channelPoiseuilleVel Reτ h (t, y)) x verticalUnit = 0 := by
  rw [fderiv_channelPoiseuilleVel, hx, sub_self, mul_zero, zero_smul]
  simp

/-- Non-vacuity witness for the Poiseuille channel flow: in the interior `0 < x₂ ≤ h` with
`0 < Reτ`, the streamwise velocity component is strictly positive (`fig1_schematic.pdf`). -/
theorem channelPoiseuilleVel_interior_pos {Reτ : ℝ} (hRe : 0 < Reτ) (h t : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hz0 : 0 < x 2) (hzh : x 2 ≤ h) :
    0 < channelPoiseuilleVel Reτ h (t, x) 0 := by
  rw [channelPoiseuilleVel_zero]
  have hquad : 0 < h * x 2 - x 2 ^ 2 / 2 := by
    have : h * x 2 - x 2 ^ 2 / 2 = x 2 * (h - x 2 / 2) := by ring
    rw [this]
    exact mul_pos hz0 (sub_pos.mpr (by linarith))
  exact mul_pos hRe hquad

/-! ### Fluid Phase Structure Functions & Anisotropy (`main.tex:226-266`) -/

/-- Fluid phase scale-wise anisotropy metric (`\eqref{flow anisotropy}`, `main.tex:264`):
`η^{(f)} = (⟨δu_h²⟩⁺ - ⟨δw²⟩⁺) / (⟨δu_h²⟩⁺ + ⟨δw²⟩⁺)`. -/
def flowAniso (duSq dwSq : ℝ) : ℝ :=
  (duSq - dwSq) / (duSq + dwSq)

theorem flowAniso_def : flowAniso = fun duSq dwSq ↦ (duSq - dwSq) / (duSq + dwSq) := by rfl

@[simp]
theorem flowAniso_apply (duSq dwSq : ℝ) :
    flowAniso duSq dwSq = (duSq - dwSq) / (duSq + dwSq) := by rfl

theorem flowAniso_self (a : ℝ) : flowAniso a a = 0 := by simp [flowAniso_apply]

theorem flowAniso_zero_right {a : ℝ} (ha : a ≠ 0) : flowAniso a 0 = 1 := by
  simp [flowAniso_apply, div_self ha]

theorem flowAniso_zero_left {b : ℝ} (hb : b ≠ 0) : flowAniso 0 b = -1 := by
  simp [flowAniso_apply, neg_div, div_self hb]

/-- Bound `|η^{(f)}| ≤ 1` for nonnegative horizontal and vertical structure functions. -/
theorem flowAniso_abs_le_one {duSq dwSq : ℝ} (hu : 0 ≤ duSq) (hw : 0 ≤ dwSq) :
    |flowAniso duSq dwSq| ≤ 1 := by
  rw [flowAniso_apply]
  rcases eq_or_lt_of_le (add_nonneg hu hw) with h0 | hpos
  · simp [← h0]
  · rw [abs_div, abs_of_pos hpos, div_le_one hpos, abs_le]
    constructor <;> linarith

/-- Strict upper bound `η^{(f)} < 1` whenever `0 ≤ duSq` and `0 < dwSq` (correcting the
`η^{(f)} > 1` typo in `main.tex:318`). -/
theorem flowAniso_lt_one {duSq dwSq : ℝ} (hu : 0 ≤ duSq) (hw : 0 < dwSq) :
    flowAniso duSq dwSq < 1 := by
  rw [flowAniso_apply, div_lt_one (add_pos_of_nonneg_of_pos hu hw)]
  linarith

/-- Strict lower bound `-1 < η^{(f)}` whenever `0 < duSq` and `0 ≤ dwSq`. -/
theorem flowAniso_gt_neg_one {duSq dwSq : ℝ} (hu : 0 < duSq) (hw : 0 ≤ dwSq) :
    -1 < flowAniso duSq dwSq := by
  rw [flowAniso_apply, lt_div_iff₀ (add_pos_of_pos_of_nonneg hu hw)]
  linarith

theorem flowAniso_strictMono_left {dwSq a b : ℝ} (hw : 0 < dwSq)
    (ha : 0 ≤ a) (hab : a < b) :
    flowAniso a dwSq < flowAniso b dwSq := by
  rw [flowAniso_apply, flowAniso_apply,
    div_lt_div_iff₀ (add_pos_of_nonneg_of_pos ha hw)
      (add_pos_of_nonneg_of_pos (ha.trans hab.le) hw)]
  nlinarith

/-! ### Dissipative and Inertial Range Isotropy (`main.tex:236-243, 266`) -/

/-- General small-scale isotropy limit: if `duSq(s) / (c * s^p) → 1` and
`dwSq(s) / (c * s^p) → 1` as `s → 0⁺` with `0 < c`, then `flowAniso (duSq s) (dwSq s) → 0`. -/
theorem tendsto_flowAniso_zero_of_tendsto_ratio
    {duSq dwSq : ℝ → ℝ} {c p : ℝ} (hc : 0 < c)
    (hu : Tendsto (fun s ↦ duSq s / (c * s ^ p)) (𝓝[>] 0) (𝓝 1))
    (hw : Tendsto (fun s ↦ dwSq s / (c * s ^ p)) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun s ↦ flowAniso (duSq s) (dwSq s)) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto
      (fun s ↦ (duSq s / (c * s ^ p) - dwSq s / (c * s ^ p)) /
        (duSq s / (c * s ^ p) + dwSq s / (c * s ^ p)))
      (𝓝[>] 0) (𝓝 ((1 - 1) / (1 + 1))) :=
    (hu.sub hw).div (hu.add hw) (by norm_num)
  have hzero : ((1 : ℝ) - 1) / (1 + 1) = 0 := by norm_num
  rw [hzero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_pos : (0 : ℝ) < s := hs
  have hscale : c * s ^ p ≠ 0 := (mul_pos hc (Real.rpow_pos_of_pos hs_pos p)).ne'
  rw [flowAniso_apply]
  field_simp [hscale]

/-- Dissipative-range scaling law (`\eqref{flow diss range}`, `main.tex:236`):
`(z⁺ / (15 κ)) * (r / z)²`. -/
def dissRangeSoSF (zPlus κ r z : ℝ) : ℝ := (zPlus / (15 * κ)) * (r / z) ^ 2

theorem dissRangeSoSF_def :
    dissRangeSoSF = fun zPlus κ r z ↦ (zPlus / (15 * κ)) * (r / z) ^ 2 := by rfl

@[simp]
theorem dissRangeSoSF_apply (zPlus κ r z : ℝ) :
    dissRangeSoSF zPlus κ r z = (zPlus / (15 * κ)) * (r / z) ^ 2 := by rfl

/-- Inertial sub-range scaling law (`main.tex:241`):
`(C₀^{3/2} / κ)^{2/3} * (r / z)^{2/3}`. -/
def inertialRangeSoSF (C₀ κ r z : ℝ) : ℝ :=
  (C₀ ^ ((3 : ℝ) / 2) / κ) ^ ((2 : ℝ) / 3) * (r / z) ^ ((2 : ℝ) / 3)

theorem inertialRangeSoSF_def :
    inertialRangeSoSF = fun C₀ κ r z ↦
      (C₀ ^ ((3 : ℝ) / 2) / κ) ^ ((2 : ℝ) / 3) * (r / z) ^ ((2 : ℝ) / 3) := by rfl

@[simp]
theorem inertialRangeSoSF_apply (C₀ κ r z : ℝ) :
    inertialRangeSoSF C₀ κ r z =
      (C₀ ^ ((3 : ℝ) / 2) / κ) ^ ((2 : ℝ) / 3) * (r / z) ^ ((2 : ℝ) / 3) := by rfl

/-- Dissipative-range isotropy (`\eqref{flow diss range}`, `main.tex:236, 266`):
for `s = r / z → 0⁺`, `η^{(f)} → 0` when both components are asymptotic to `c * s²` (`c > 0`,
e.g. `c = z⁺ / (15 κ)`). -/
theorem tendsto_flowAniso_zero_dissipative
    {duSq dwSq : ℝ → ℝ} {zPlus κ : ℝ} (hz : 0 < zPlus) (hκ : 0 < κ)
    (hu : Tendsto (fun s ↦ duSq s / (zPlus / (15 * κ) * s ^ (2 : ℝ))) (𝓝[>] 0) (𝓝 1))
    (hw : Tendsto (fun s ↦ dwSq s / (zPlus / (15 * κ) * s ^ (2 : ℝ))) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun s ↦ flowAniso (duSq s) (dwSq s)) (𝓝[>] 0) (𝓝 0) :=
  tendsto_flowAniso_zero_of_tendsto_ratio (by positivity) hu hw

/-- Inertial sub-range isotropy (`main.tex:241, 266`):
for `s = r / z → 0⁺`, `η^{(f)} → 0` when both components are asymptotic to
`(C₀^{3/2} / κ)^{2/3} * s^{2/3}`. -/
theorem tendsto_flowAniso_zero_inertial
    {duSq dwSq : ℝ → ℝ} {C₀ κ : ℝ} (hC : 0 < C₀) (hκ : 0 < κ)
    (hu : Tendsto (fun s ↦ duSq s /
      ((C₀ ^ ((3 : ℝ) / 2) / κ) ^ ((2 : ℝ) / 3) * s ^ ((2 : ℝ) / 3))) (𝓝[>] 0) (𝓝 1))
    (hw : Tendsto (fun s ↦ dwSq s /
      ((C₀ ^ ((3 : ℝ) / 2) / κ) ^ ((2 : ℝ) / 3) * s ^ ((2 : ℝ) / 3))) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun s ↦ flowAniso (duSq s) (dwSq s)) (𝓝[>] 0) (𝓝 0) :=
  tendsto_flowAniso_zero_of_tendsto_ratio
    (Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hC _) hκ) _) hu hw

/-! ### Logarithmic Scaling Range (`main.tex:250, 266`) -/

/-- Logarithmic scaling law for the horizontal fluid structure function
(`\eqref{flow log range}`, `main.tex:250`): `A₁ + B₁ * log (r / z)` expressed in `s = r / z`. -/
def logRangeHorizSoSF (A₁ B₁ s : ℝ) : ℝ := A₁ + B₁ * Real.log s

theorem logRangeHorizSoSF_def :
    logRangeHorizSoSF = fun A₁ B₁ s ↦ A₁ + B₁ * Real.log s := by rfl

@[simp]
theorem logRangeHorizSoSF_apply (A₁ B₁ s : ℝ) :
    logRangeHorizSoSF A₁ B₁ s = A₁ + B₁ * Real.log s := by rfl

theorem logRangeHorizSoSF_strictMonoOn {A₁ B₁ : ℝ} (hB : 0 < B₁) :
    StrictMonoOn (logRangeHorizSoSF A₁ B₁) (Set.Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  simp only [logRangeHorizSoSF_apply]
  linarith [mul_lt_mul_of_pos_left (Real.log_lt_log hs₁ hlt) hB]

/-- In the logarithmic scaling range (`main.tex:250, 266`), for `0 < A₀` and `0 < B₁`, the
anisotropy `flowAniso (A₁ + B₁ log s) A₀` is strictly increasing on
`{s > 0 | 0 < A₁ + B₁ log s}`. -/
theorem flowAniso_logRange_strictMonoOn {A₁ B₁ A₀ : ℝ} (hA₀ : 0 < A₀) (hB : 0 < B₁) :
    StrictMonoOn (fun s ↦ flowAniso (logRangeHorizSoSF A₁ B₁ s) A₀)
      {s : ℝ | 0 < s ∧ 0 < logRangeHorizSoSF A₁ B₁ s} := by
  intro s₁ hs₁ s₂ hs₂ hlt
  exact flowAniso_strictMono_left hA₀ hs₁.2.le
    (logRangeHorizSoSF_strictMonoOn hB hs₁.1 hs₂.1 hlt)

/-- Pointwise monotonicity corollary in the logarithmic range (`main.tex:266`). -/
theorem flowAniso_logRange_lt_of_lt {A₁ B₁ A₀ s₁ s₂ : ℝ}
    (hA₀ : 0 < A₀) (hB : 0 < B₁) (hs₁ : 0 < s₁) (hlt : s₁ < s₂)
    (hpos : 0 < logRangeHorizSoSF A₁ B₁ s₁) :
    flowAniso (logRangeHorizSoSF A₁ B₁ s₁) A₀ <
      flowAniso (logRangeHorizSoSF A₁ B₁ s₂) A₀ := by
  have hs₂_pos : 0 < logRangeHorizSoSF A₁ B₁ s₂ :=
    hpos.trans (logRangeHorizSoSF_strictMonoOn hB hs₁ (hs₁.trans hlt) hlt)
  exact flowAniso_logRange_strictMonoOn hA₀ hB ⟨hs₁, hpos⟩ ⟨hs₁.trans hlt, hs₂_pos⟩ hlt

/-- In the logarithmic range with constant vertical SoSF `A₀` and `0 < B₁`, the anisotropy
approaches `1` as `s → ∞` (`main.tex:266`). -/
theorem tendsto_flowAniso_logRange_atTop {A₁ B₁ A₀ : ℝ} (hB : 0 < B₁) :
    Tendsto (fun s ↦ flowAniso (logRangeHorizSoSF A₁ B₁ s) A₀) atTop (𝓝 1) := by
  have hlog : Tendsto (fun s ↦ logRangeHorizSoSF A₁ B₁ s) atTop atTop := by
    simp only [logRangeHorizSoSF_def]
    exact tendsto_const_nhds.add_atTop (Real.tendsto_log_atTop.const_mul_atTop hB)
  have hdiv : Tendsto (fun x : ℝ ↦ (1 - A₀ / x) / (1 + A₀ / x)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ ↦ A₀ / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hlim : Tendsto (fun x : ℝ ↦ (1 - A₀ / x) / (1 + A₀ / x))
        atTop (𝓝 ((1 - 0) / (1 + 0))) :=
      (tendsto_const_nhds.sub h0).div (tendsto_const_nhds.add h0) (by norm_num)
    simpa using hlim
  refine (hdiv.comp hlog).congr' ?_
  filter_upwards [hlog.eventually_gt_atTop 0] with s hs
  have hs0 : logRangeHorizSoSF A₁ B₁ s ≠ 0 := hs.ne'
  dsimp only [Function.comp_apply]
  rw [flowAniso_apply]
  field_simp [hs0]

/-! ### Uncorrelated Outer-Scale Limit and Variance Identity (`main.tex:254-256`) -/

/-- Outer-scale integral anisotropy (`\eqref{integral flow dynamics}`, `main.tex:256, 266`):
`flowAniso (A₂ + B₂ * log (h / z)) A₀`, saturating to a constant independent of `r`. -/
def integralAniso (A₂ B₂ A₀ h z : ℝ) : ℝ := flowAniso (A₂ + B₂ * Real.log (h / z)) A₀

theorem integralAniso_def :
    integralAniso = fun A₂ B₂ A₀ h z ↦ flowAniso (A₂ + B₂ * Real.log (h / z)) A₀ := by rfl

@[simp]
theorem integralAniso_apply (A₂ B₂ A₀ h z : ℝ) :
    integralAniso A₂ B₂ A₀ h z = flowAniso (A₂ + B₂ * Real.log (h / z)) A₀ := by rfl

theorem integralAniso_abs_le_one {A₂ B₂ A₀ h z : ℝ}
    (hu : 0 ≤ A₂ + B₂ * Real.log (h / z)) (hA₀ : 0 ≤ A₀) :
    |integralAniso A₂ B₂ A₀ h z| ≤ 1 :=
  flowAniso_abs_le_one hu hA₀

/-- For any finite `h, z > 0` with `0 < A₀` and `0 ≤ A₂ + B₂ log (h / z)`, the outer-scale
anisotropy remains strictly below `1` (`main.tex:256, 264`). -/
theorem integralAniso_lt_one {A₂ B₂ A₀ h z : ℝ}
    (hu : 0 ≤ A₂ + B₂ * Real.log (h / z)) (hA₀ : 0 < A₀) :
    integralAniso A₂ B₂ A₀ h z < 1 :=
  flowAniso_lt_one hu hA₀

/-- As `z → 0⁺` for fixed `h > 0` (with `0 < B₂`), `integralAniso A₂ B₂ A₀ h z → 1`. -/
theorem tendsto_integralAniso_nhdsWithin_zero {A₂ B₂ A₀ h : ℝ} (hh : 0 < h) (hB : 0 < B₂) :
    Tendsto (fun z ↦ integralAniso A₂ B₂ A₀ h z) (𝓝[>] 0) (𝓝 1) := by
  have hhz : Tendsto (fun z : ℝ ↦ h / z) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hh
  have hcomp := (tendsto_flowAniso_logRange_atTop (A₁ := A₂) (A₀ := A₀) hB).comp hhz
  simpa [Function.comp_def, integralAniso_apply, logRangeHorizSoSF_apply] using hcomp

/-- As `h → ∞` for fixed `z > 0` (with `0 < B₂`), `integralAniso A₂ B₂ A₀ h z → 1`. -/
theorem tendsto_integralAniso_atTop_height {A₂ B₂ A₀ z : ℝ} (hz : 0 < z) (hB : 0 < B₂) :
    Tendsto (fun h ↦ integralAniso A₂ B₂ A₀ h z) atTop (𝓝 1) := by
  have hhz : Tendsto (fun h : ℝ ↦ h / z) atTop atTop := by
    simpa [div_eq_mul_inv] using tendsto_id.atTop_mul_const (inv_pos.mpr hz)
  have hcomp := (tendsto_flowAniso_logRange_atTop (A₁ := A₂) (A₀ := A₀) hB).comp hhz
  simpa [Function.comp_def, integralAniso_apply, logRangeHorizSoSF_apply] using hcomp

/-- Horizontal periodicity of the Poiseuille channel flow (`main.tex:304`, `fig1_schematic.pdf`):
shifting by any streamwise/spanwise offset `a * x̂ + b * ŷ` leaves `channelPoiseuilleVel`
invariant (in particular with periods `Γ_x = 2πh` and `Γ_y = πh`). -/
theorem channelPoiseuilleVel_horiz_periodic (Reτ h t a b : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    channelPoiseuilleVel Reτ h
        (t, x + a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1) =
      channelPoiseuilleVel Reτ h (t, x) := by
  simp [channelPoiseuilleVel_apply]

/-- Horizontal fluctuating velocity magnitude `u_h = √(u² + v²)` (`main.tex:222`). -/
def horizSpeed (u v : ℝ) : ℝ := Real.sqrt (u ^ 2 + v ^ 2)

theorem horizSpeed_def : horizSpeed = fun u v ↦ Real.sqrt (u ^ 2 + v ^ 2) := by rfl

@[simp]
theorem horizSpeed_apply (u v : ℝ) : horizSpeed u v = Real.sqrt (u ^ 2 + v ^ 2) := by rfl

theorem horizSpeed_nonneg (u v : ℝ) : 0 ≤ horizSpeed u v := Real.sqrt_nonneg _

theorem horizSpeed_sq (u v : ℝ) : horizSpeed u v ^ 2 = u ^ 2 + v ^ 2 := by
  rw [horizSpeed_apply]
  exact Real.sq_sqrt (by positivity)

/-- Fluid-phase second-order structure function `⟨(f(x + r) - f(x))²⟩` on a measure space
`Ω` (`main.tex:226`). -/
def fieldSecondOrderSF {Ω : Type*} [MeasureSpace Ω] (fShift fBase : Ω → ℝ) : ℝ :=
  ∫ ω, (fShift ω - fBase ω) ^ 2

theorem fieldSecondOrderSF_def {Ω : Type*} [MeasureSpace Ω] :
    (fieldSecondOrderSF : (Ω → ℝ) → (Ω → ℝ) → ℝ) =
      fun fShift fBase ↦ ∫ ω, (fShift ω - fBase ω) ^ 2 := by rfl

@[simp]
theorem fieldSecondOrderSF_apply {Ω : Type*} [MeasureSpace Ω] (fShift fBase : Ω → ℝ) :
    fieldSecondOrderSF fShift fBase = ∫ ω, (fShift ω - fBase ω) ^ 2 := by rfl

theorem fieldSecondOrderSF_nonneg {Ω : Type*} [MeasureSpace Ω] (fShift fBase : Ω → ℝ) :
    0 ≤ fieldSecondOrderSF fShift fBase :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Flow-phase anisotropy bound `|η^{(f)}| ≤ 1` directly for arbitrary fluid-phase second-order
structure functions (`main.tex:226, 264`). -/
theorem flowAniso_fieldSecondOrderSF_abs_le_one {Ω : Type*} [MeasureSpace Ω]
    (uShift uBase wShift wBase : Ω → ℝ) :
    |flowAniso (fieldSecondOrderSF uShift uBase) (fieldSecondOrderSF wShift wBase)| ≤ 1 :=
  flowAniso_abs_le_one (fieldSecondOrderSF_nonneg _ _) (fieldSecondOrderSF_nonneg _ _)

/-- Variance identity for uncorrelated zero-mean fluctuations (`main.tex:254` repaired):
on any measure space `(Ω, volume)`, if `X, Y : Ω → ℝ` are square-integrable (`MemLp · 2`),
uncorrelated (`∫ ω, X ω * Y ω = (∫ ω, X ω) * (∫ ω, Y ω)`), zero-mean (`∫ X = 0`, `∫ Y = 0`),
and have equal second moment `σSq`, then `fieldSecondOrderSF X Y = 2 * σSq`
(i.e. `⟨δu²⟩ = 2 ⟨u'²⟩`, correcting the factor-of-2 placement in `main.tex:254`). -/
theorem integral_sub_sq_eq_two_mul_of_uncorrelated
    {Ω : Type*} [MeasureSpace Ω] {X Y : Ω → ℝ} {σSq : ℝ}
    (hX : MemLp X 2 (volume : Measure Ω)) (hY : MemLp Y 2 (volume : Measure Ω))
    (hmeanX : ∫ ω, X ω = 0) (hmeanY : ∫ ω, Y ω = 0)
    (huncorr : ∫ ω, X ω * Y ω = (∫ ω, X ω) * (∫ ω, Y ω))
    (hvarX : ∫ ω, X ω ^ 2 = σSq) (hvarY : ∫ ω, Y ω ^ 2 = σSq) :
    ∫ ω, (X ω - Y ω) ^ 2 = 2 * σSq := by
  have hXsq : Integrable (fun ω ↦ X ω ^ 2) (volume : Measure Ω) := hX.integrable_sq
  have hYsq : Integrable (fun ω ↦ Y ω ^ 2) (volume : Measure Ω) := hY.integrable_sq
  have h2XY : Integrable (fun ω ↦ 2 * (X ω * Y ω)) (volume : Measure Ω) :=
    (hX.integrable_mul hY).const_mul 2
  have hsub : Integrable (fun ω ↦ X ω ^ 2 - 2 * (X ω * Y ω)) (volume : Measure Ω) :=
    hXsq.sub h2XY
  have hexpand : (fun ω ↦ (X ω - Y ω) ^ 2) =
      fun ω ↦ (X ω ^ 2 - 2 * (X ω * Y ω)) + Y ω ^ 2 := by
    ext ω
    ring
  rw [hexpand, integral_add hsub hYsq, integral_sub hXsq h2XY, integral_const_mul,
    huncorr, hmeanX, hmeanY, hvarX, hvarY]
  ring

/-- Variance identity for independent zero-mean fluctuations (`main.tex:254` repaired):
on any probability space `(Ω, volume)`, if `X, Y : Ω → ℝ` are independent (`IndepFun`),
square-integrable (`MemLp · 2`), zero-mean (`∫ X = 0`, `∫ Y = 0`), and have equal variance `σSq`,
then `∫ ω, (X ω - Y ω) ^ 2 = 2 * σSq`. -/
theorem integral_sub_sq_eq_two_mul_of_indep
    {Ω : Type*} [MeasureSpace Ω] {X Y : Ω → ℝ} {σSq : ℝ}
    (hX : MemLp X 2 (volume : Measure Ω)) (hY : MemLp Y 2 (volume : Measure Ω))
    (hindep : IndepFun X Y (volume : Measure Ω))
    (hmeanX : ∫ ω, X ω = 0) (hmeanY : ∫ ω, Y ω = 0)
    (hvarX : ∫ ω, X ω ^ 2 = σSq) (hvarY : ∫ ω, Y ω ^ 2 = σSq) :
    ∫ ω, (X ω - Y ω) ^ 2 = 2 * σSq :=
  integral_sub_sq_eq_two_mul_of_uncorrelated hX hY hmeanX hmeanY
    (hindep.integral_mul_eq_mul_integral hX.aestronglyMeasurable hY.aestronglyMeasurable)
    hvarX hvarY

end Papers.arxiv_2607_03455

end
end
