module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Abeyaratne, Roberto Paroni, Marco
   Picchi Scardaoni, "Surface Growth Driven by an Optimality Criterion", arXiv:2605.13602 (v1),
   https://arxiv.org/abs/2605.13602v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mechanics of a Layered Bernoulli--Navier Cantilever Beam

Formalization of the two-dimensional reference geometry, Bernoulli--Navier kinematics,
axial force and bending moment equilibrium equations, and closed-form equilibrium axial strain
and curvature formulas for unlayered, single-layer pre-stressed, and multi-layer pre-stressed
linearly elastic cantilever beams.

## Main declarations

- `beamRegion`, `layerRegion`: two-dimensional beam reference domain $R_i$ and accreted layer
  domain $L_i = R_i \setminus R_{i-1}$ in $\mathbb{R}^2$.
- `bernoulliNavierDisp`, `axialStrain`, `beamCurvature`, `totalStrain`: Bernoulli--Navier
  displacement field $\mathbf{u}(x,y) = v(x)\mathbf{e}_1 + w(x)\mathbf{e}_2 - y w'(x)\mathbf{e}_1$
  and linearized axial strain $e(x,y) = \varepsilon(x) + y\kappa(x)$.
- `IsBeamEquilibrium`: cross-sectional axial force balance $\int_0^h \sigma(y)\,dy = 0$ and
  bending moment balance $\int_0^h (-y)\sigma(y)\,dy = M$.
- `homogEquilAxialStrain`, `homogEquilCurvature`, `isBeamEquilibrium_homogStress_iff`:
  closed-form equilibrium axial strain $\varepsilon = 6M/(Eh_0^2)$ and curvature
  $\kappa = -12M/(Eh_0^3)$ for an unlayered beam.
- `oneLayerEquilAxialStrain`, `oneLayerEquilCurvature`, `isBeamEquilibrium_oneLayerStress_iff`,
  `oneLayerStress_on_regions`: closed-form equilibrium axial strain and curvature for a beam with
  one pre-stressed accreted layer, 2D region stress representation, and special cases.
- `multiLayerEquilAxialStrain`, `multiLayerEquilCurvature`,
  `isBeamEquilibrium_multiLayerStress_iff`, `multiLayerStress_on_regions`: general $S$-layer
  pre-stressed equilibrium formulas, 2D layer stress representation, and telescoping reduction.

## Source correspondence

- Section 2.1 (`sec11`), equations `\label{u}`, `\label{res0}`.
- Section 2.2, equations `\label{eps1p}`, and Remark 1.
- Section 2.3, equations `\label{epspi}` and `\label{stressi}` (`arXiv:2605.13602v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_13602

open MeasureTheory Set

private lemma intervalIntegrable_congr_Ioc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (heq : EqOn f g (Ioc a b)) :
    IntervalIntegrable g volume a b := by
  refine ⟨hf.1.congr_fun heq measurableSet_Ioc, ?_⟩
  rw [Ioc_eq_empty (not_lt.mpr hab)]
  exact integrableOn_empty

/-! ### Reference Domains and Accreted Layers -/

/-- Two-dimensional reference domain $R = \{(x,y) \in \mathbb{R}^2 \mid 0 \le x \le \ell,\;
0 \le y \le h(x)\}$ of a beam of length $\ell$ and cross-sectional height profile $h$. -/
def beamRegion (ℓ : ℝ) (h : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Icc (0 : ℝ) ℓ ∧ p 1 ∈ Icc (0 : ℝ) (h (p 0))}

theorem beamRegion_def (ℓ : ℝ) (h : ℝ → ℝ) :
    beamRegion ℓ h = {p | p 0 ∈ Icc (0 : ℝ) ℓ ∧ p 1 ∈ Icc (0 : ℝ) (h (p 0))} :=
  rfl

@[simp]
theorem mem_beamRegion_iff {ℓ : ℝ} {h : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ beamRegion ℓ h ↔ p 0 ∈ Icc (0 : ℝ) ℓ ∧ p 1 ∈ Icc (0 : ℝ) (h (p 0)) :=
  Iff.rfl

/-- Monotonicity of beam reference domains: if $h_0(x) \le h_1(x)$ for all $x \in [0,\ell]$,
then $R_0 \subseteq R_1$. -/
theorem beamRegion_mono {ℓ : ℝ} {h₀ h₁ : ℝ → ℝ} (hle : ∀ x ∈ Icc (0 : ℝ) ℓ, h₀ x ≤ h₁ x) :
    beamRegion ℓ h₀ ⊆ beamRegion ℓ h₁ := by
  intro p hp
  refine ⟨hp.1, hp.2.1, le_trans hp.2.2 (hle (p 0) hp.1)⟩

/-- Region $L_i := R_i \setminus R_{i-1}$ occupied by the material deposited during an
accretion step from height profile $h_{\mathrm{prev}}$ to $h_{\mathrm{next}}$. -/
def layerRegion (ℓ : ℝ) (hPrev hNext : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  beamRegion ℓ hNext \ beamRegion ℓ hPrev

theorem layerRegion_def (ℓ : ℝ) (hPrev hNext : ℝ → ℝ) :
    layerRegion ℓ hPrev hNext = beamRegion ℓ hNext \ beamRegion ℓ hPrev :=
  rfl

/-- Characterization of points in an accreted layer $L_i = R_i \setminus R_{i-1}$ when
$0 \le h_{\mathrm{prev}}(x) \le h_{\mathrm{next}}(x)$ on $[0,\ell]$. -/
theorem mem_layerRegion_iff {ℓ : ℝ} {hPrev hNext : ℝ → ℝ}
    (hnonneg : ∀ x ∈ Icc (0 : ℝ) ℓ, 0 ≤ hPrev x) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ layerRegion ℓ hPrev hNext ↔
      p 0 ∈ Icc (0 : ℝ) ℓ ∧ p 1 ∈ Ioc (hPrev (p 0)) (hNext (p 0)) := by
  simp only [layerRegion, mem_sdiff, mem_beamRegion_iff, mem_Icc, mem_Ioc]
  constructor
  · rintro ⟨⟨hx, hy0, hy1⟩, hnot⟩
    refine ⟨hx, ?_, hy1⟩
    by_contra hle
    exact hnot ⟨hx, hy0, not_lt.mp hle⟩
  · rintro ⟨hx, hy0, hy1⟩
    refine ⟨⟨hx, le_trans (hnonneg (p 0) hx) (le_of_lt hy0), hy1⟩, ?_⟩
    rintro ⟨_, _, hle⟩
    exact not_le_of_gt hy0 hle

/-! ### Bernoulli--Navier Kinematics and Linearized Strain -/

/-- Bernoulli--Navier displacement field
$\mathbf{u}(x,y) = v(x)\,\mathbf{e}_1 + w(x)\,\mathbf{e}_2 - y\,w'(x)\,\mathbf{e}_1$
expressed in the standard orthonormal basis of $\mathbb{R}^2$. -/
noncomputable def bernoulliNavierDisp (v w : ℝ → ℝ) (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  v x • EuclideanSpace.single (0 : Fin 2) 1 +
    w x • EuclideanSpace.single (1 : Fin 2) 1 -
    (y * deriv w x) • EuclideanSpace.single (0 : Fin 2) 1

theorem bernoulliNavierDisp_def (v w : ℝ → ℝ) (x y : ℝ) :
    bernoulliNavierDisp v w x y =
      v x • EuclideanSpace.single (0 : Fin 2) 1 +
        w x • EuclideanSpace.single (1 : Fin 2) 1 -
        (y * deriv w x) • EuclideanSpace.single (0 : Fin 2) 1 :=
  rfl

@[simp]
theorem bernoulliNavierDisp_apply_zero (v w : ℝ → ℝ) (x y : ℝ) :
    bernoulliNavierDisp v w x y 0 = v x - y * deriv w x := by
  simp [bernoulliNavierDisp]

@[simp]
theorem bernoulliNavierDisp_apply_one (v w : ℝ → ℝ) (x y : ℝ) :
    bernoulliNavierDisp v w x y 1 = w x := by
  simp [bernoulliNavierDisp]

/-- Axial strain $\varepsilon(x) := v'(x)$ of the reference line $y = 0$. -/
noncomputable def axialStrain (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv v x

theorem axialStrain_def (v : ℝ → ℝ) (x : ℝ) :
    axialStrain v x = deriv v x :=
  rfl

/-- Bending curvature $\kappa(x) := -w''(x)$ of the reference line $y = 0$. -/
noncomputable def beamCurvature (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv w) x

theorem beamCurvature_def (w : ℝ → ℝ) (x : ℝ) :
    beamCurvature w x = -deriv (deriv w) x :=
  rfl

/-- Total axial strain $e(x,y) = \varepsilon(x) + y\,\kappa(x)$ across the cross-section. -/
def totalStrain (ε κ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ε x + y * κ x

theorem totalStrain_def (ε κ : ℝ → ℝ) (x y : ℝ) :
    totalStrain ε κ x y = ε x + y * κ x :=
  rfl

/-- Under the Bernoulli--Navier kinematics, the axial normal strain $\partial_x u_1(x,y)$ equals
$e(x,y) = \varepsilon(x) + y\,\kappa(x)$, while the transverse normal strain $\partial_y u_2$
and linearized engineering shear strain $\partial_y u_1 + \partial_x u_2$ vanish identically. -/
theorem bernoulliNavierDisp_strain_components {v w : ℝ → ℝ} {x y : ℝ}
    (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x)
    (hw' : DifferentiableAt ℝ (deriv w) x) :
    HasDerivAt (fun ξ ↦ bernoulliNavierDisp v w ξ y 0)
        (totalStrain (axialStrain v) (beamCurvature w) x y) x ∧
      HasDerivAt (fun η ↦ bernoulliNavierDisp v w x η 1) 0 y ∧
      (HasDerivAt (fun η ↦ bernoulliNavierDisp v w x η 0) (-deriv w x) y ∧
        HasDerivAt (fun ξ ↦ bernoulliNavierDisp v w ξ y 1) (deriv w x) x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun ξ ↦ v ξ - y * deriv w ξ)
        (deriv v x - y * deriv (deriv w) x) x :=
      hv.hasDerivAt.sub (hw'.hasDerivAt.const_mul y)
    have heq : deriv v x - y * deriv (deriv w) x =
        totalStrain (axialStrain v) (beamCurvature w) x y := by
      simp [totalStrain, axialStrain, beamCurvature, sub_eq_add_neg]
    rw [heq] at h1
    simpa [bernoulliNavierDisp_apply_zero] using h1
  · simpa [bernoulliNavierDisp_apply_one] using hasDerivAt_const y (w x)
  · have h2 : HasDerivAt (fun η ↦ v x - η * deriv w x) (0 - 1 * deriv w x) y :=
      (hasDerivAt_const y (v x)).sub ((hasDerivAt_id y).mul_const (deriv w x))
    simpa [bernoulliNavierDisp_apply_zero] using h2
  · simpa [bernoulliNavierDisp_apply_one] using hw.hasDerivAt

/-! ### Cross-Sectional Equilibrium Equations -/

/-- Cross-sectional force and bending moment equilibrium at position $x$ for a beam of height
$h$ subjected to bending moment $M$ with axial stress profile $y \mapsto \sigma(y)$:
$\int_0^h \sigma(y)\,dy = 0$ and $\int_0^h (-y)\,\sigma(y)\,dy = M$. -/
def IsBeamEquilibrium (M h : ℝ) (σ : ℝ → ℝ) : Prop :=
  (∫ y in (0 : ℝ)..h, σ y) = 0 ∧ (∫ y in (0 : ℝ)..h, -y * σ y) = M

theorem isBeamEquilibrium_def (M h : ℝ) (σ : ℝ → ℝ) :
    IsBeamEquilibrium M h σ ↔
      (∫ y in (0 : ℝ)..h, σ y) = 0 ∧ (∫ y in (0 : ℝ)..h, -y * σ y) = M :=
  Iff.rfl

private lemma integral_affine_zero_to_h (a b h : ℝ) :
    (∫ y in (0 : ℝ)..h, (a + y * b)) = a * h + b * h ^ 2 / 2 := by
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) h,
      HasDerivAt (fun t ↦ a * t + b * t ^ 2 / 2) (a + y * b) y := by
    intro y _
    have h1 : HasDerivAt (fun t ↦ a * t) a y := by
      simpa using (hasDerivAt_id y).const_mul a
    have h2 : HasDerivAt (fun t ↦ b * t ^ 2 / 2) (y * b) y := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
        simpa using hasDerivAt_pow 2 y
      convert (hp.const_mul b).div_const 2 using 1
      ring
    exact h1.add h2
  have hint : IntervalIntegrable (fun y ↦ a + y * b) volume 0 h :=
    (continuous_const.add (continuous_id.mul continuous_const)).intervalIntegrable 0 h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma integral_neg_y_mul_affine_zero_to_h (a b h : ℝ) :
    (∫ y in (0 : ℝ)..h, -y * (a + y * b)) = -(a * h ^ 2 / 2 + b * h ^ 3 / 3) := by
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) h,
      HasDerivAt (fun t ↦ -(a * t ^ 2 / 2 + b * t ^ 3 / 3)) (-y * (a + y * b)) y := by
    intro y _
    have h1 : HasDerivAt (fun t ↦ a * t ^ 2 / 2) (a * y) y := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
        simpa using hasDerivAt_pow 2 y
      convert (hp.const_mul a).div_const 2 using 1
      ring
    have h2 : HasDerivAt (fun t ↦ b * t ^ 3 / 3) (b * y ^ 2) y := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * y ^ 2) y := by
        simpa using hasDerivAt_pow 3 y
      convert (hp.const_mul b).div_const 3 using 1
      ring
    convert (h1.add h2).neg using 1
    ring
  have hint : IntervalIntegrable (fun y ↦ -y * (a + y * b)) volume 0 h :=
    (continuous_neg.mul
      (continuous_const.add (continuous_id.mul continuous_const))).intervalIntegrable 0 h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-! ### Section 2.1: Unlayered Elastic Beam -/

/-- Axial stress $\sigma(y) = E(\varepsilon + y\kappa)$ in a homogeneous linearly elastic beam
without prestrain. -/
def homogStress (E ε κ y : ℝ) : ℝ :=
  E * (ε + y * κ)

theorem homogStress_def (E ε κ y : ℝ) :
    homogStress E ε κ y = E * (ε + y * κ) :=
  rfl

/-- Equilibrium axial strain $\varepsilon = \frac{6M}{E h_0^2}$ of an unlayered elastic beam. -/
noncomputable def homogEquilAxialStrain (E M h₀ : ℝ) : ℝ :=
  6 * M / (E * h₀ ^ 2)

theorem homogEquilAxialStrain_def (E M h₀ : ℝ) :
    homogEquilAxialStrain E M h₀ = 6 * M / (E * h₀ ^ 2) :=
  rfl

/-- Equilibrium bending curvature $\kappa = -\frac{12M}{E h_0^3}$ of an unlayered elastic beam. -/
noncomputable def homogEquilCurvature (E M h₀ : ℝ) : ℝ :=
  -12 * M / (E * h₀ ^ 3)

theorem homogEquilCurvature_def (E M h₀ : ℝ) :
    homogEquilCurvature E M h₀ = -12 * M / (E * h₀ ^ 3) :=
  rfl

/-- Equivalence characterizing equilibrium of an unlayered linearly elastic beam: for $E \ne 0$
and $h_0 \ne 0$, the homogeneous stress $\sigma(y) = E(\varepsilon + y\kappa)$ satisfies force
and moment balance if and only if $\varepsilon = \frac{6M}{Eh_0^2}$ and
$\kappa = -\frac{12M}{Eh_0^3}$. -/
theorem isBeamEquilibrium_homogStress_iff {E M h₀ ε κ : ℝ} (hE : E ≠ 0) (hh : h₀ ≠ 0) :
    IsBeamEquilibrium M h₀ (homogStress E ε κ) ↔
      ε = homogEquilAxialStrain E M h₀ ∧ κ = homogEquilCurvature E M h₀ := by
  have h1 : (∫ y in (0 : ℝ)..h₀, homogStress E ε κ y) = E * (ε * h₀ + κ * h₀ ^ 2 / 2) := by
    have hfun : homogStress E ε κ = fun y ↦ E * (ε + y * κ) := rfl
    rw [hfun, intervalIntegral.integral_const_mul, integral_affine_zero_to_h]
  have h2 : (∫ y in (0 : ℝ)..h₀, -y * homogStress E ε κ y) =
      -(E * (ε * h₀ ^ 2 / 2 + κ * h₀ ^ 3 / 3)) := by
    have hfun : (fun y ↦ -y * homogStress E ε κ y) = fun y ↦ E * (-y * (ε + y * κ)) := by
      ext y
      simp [homogStress]
      ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_neg_y_mul_affine_zero_to_h]
    ring
  rw [isBeamEquilibrium_def, h1, h2, homogEquilAxialStrain, homogEquilCurvature]
  constructor
  · rintro ⟨hf, hm⟩
    have hf0 : ε * h₀ + κ * h₀ ^ 2 / 2 = 0 := (mul_eq_zero.mp hf).resolve_left hE
    have hsol1 : E * h₀ ^ 2 * ε = 6 * M := by
      linear_combination 4 * E * h₀ * hf0 + 6 * hm
    have hsol2 : E * h₀ ^ 3 * κ = -12 * M := by
      linear_combination -6 * E * h₀ * hf0 - 12 * hm
    refine ⟨?_, ?_⟩
    · calc ε = (E * h₀ ^ 2 * ε) / (E * h₀ ^ 2) := by field_simp [hE, hh]
        _ = 6 * M / (E * h₀ ^ 2) := by rw [hsol1]
    · calc κ = (E * h₀ ^ 3 * κ) / (E * h₀ ^ 3) := by field_simp [hE, hh]
        _ = -12 * M / (E * h₀ ^ 3) := by rw [hsol2]
  · rintro ⟨rfl, rfl⟩
    constructor
    · field_simp [hE, hh]
      ring
    · field_simp [hE, hh]
      ring

/-! ### Section 2.2: Elastic Beam with One Pre-Stressed Layer -/

/-- Affine prestrain distribution $e_1^p(y) = \varepsilon_1^p + y\,\kappa_1^p$ in an accreted
layer. -/
def prestrainField (εp κp y : ℝ) : ℝ :=
  εp + y * κp

theorem prestrainField_def (εp κp y : ℝ) :
    prestrainField εp κp y = εp + y * κp :=
  rfl

/-- Piecewise axial stress in a beam with core height $h_0$ and one deposited layer on
$(h_0, h_1]$ carrying prestrain $e_1^p(y) = \varepsilon_1^p + y\kappa_1^p$:
$\sigma(y) = E(\varepsilon + y\kappa)$ for $y \le h_0$ and
$\sigma(y) = E(\varepsilon + y\kappa - \varepsilon_1^p - y\kappa_1^p)$ for $y > h_0$. -/
noncomputable def oneLayerStress (E h₀ ε κ ε₁p κ₁p y : ℝ) : ℝ :=
  if y ≤ h₀ then E * (ε + y * κ) else E * (ε + y * κ - prestrainField ε₁p κ₁p y)

theorem oneLayerStress_def (E h₀ ε κ ε₁p κ₁p y : ℝ) :
    oneLayerStress E h₀ ε κ ε₁p κ₁p y =
      if y ≤ h₀ then E * (ε + y * κ) else E * (ε + y * κ - prestrainField ε₁p κ₁p y) :=
  rfl

/-- Closed-form equilibrium axial strain for a beam with one pre-stressed layer:
$\varepsilon = \frac{\varepsilon_1^p h_1 - 3\varepsilon_1^p h_0 - 2\kappa_1^p h_0^2}{h_1^2}
(h_1 - h_0) + \frac{6M}{E h_1^2}$. -/
noncomputable def oneLayerEquilAxialStrain (E M h₀ h₁ ε₁p κ₁p : ℝ) : ℝ :=
  (ε₁p * h₁ - 3 * ε₁p * h₀ - 2 * κ₁p * h₀ ^ 2) / h₁ ^ 2 * (h₁ - h₀) +
    6 * M / (E * h₁ ^ 2)

theorem oneLayerEquilAxialStrain_def (E M h₀ h₁ ε₁p κ₁p : ℝ) :
    oneLayerEquilAxialStrain E M h₀ h₁ ε₁p κ₁p =
      (ε₁p * h₁ - 3 * ε₁p * h₀ - 2 * κ₁p * h₀ ^ 2) / h₁ ^ 2 * (h₁ - h₀) +
        6 * M / (E * h₁ ^ 2) :=
  rfl

/-- Closed-form equilibrium curvature for a beam with one pre-stressed layer:
$\kappa = \frac{4\kappa_1^p h_0^2 + \kappa_1^p h_0 h_1 + 6\varepsilon_1^p h_0 + \kappa_1^p h_1^2}
{h_1^3}(h_1 - h_0) - \frac{12M}{E h_1^3}$. -/
noncomputable def oneLayerEquilCurvature (E M h₀ h₁ ε₁p κ₁p : ℝ) : ℝ :=
  (4 * κ₁p * h₀ ^ 2 + κ₁p * h₀ * h₁ + 6 * ε₁p * h₀ + κ₁p * h₁ ^ 2) / h₁ ^ 3 * (h₁ - h₀) -
    12 * M / (E * h₁ ^ 3)

theorem oneLayerEquilCurvature_def (E M h₀ h₁ ε₁p κ₁p : ℝ) :
    oneLayerEquilCurvature E M h₀ h₁ ε₁p κ₁p =
      (4 * κ₁p * h₀ ^ 2 + κ₁p * h₀ * h₁ + 6 * ε₁p * h₀ + κ₁p * h₁ ^ 2) / h₁ ^ 3 * (h₁ - h₀) -
        12 * M / (E * h₁ ^ 3) :=
  rfl

private lemma integral_oneLayerStress_force (E h₀ h₁ ε κ ε₁p κ₁p : ℝ)
    (hh₀ : 0 ≤ h₀) (hle : h₀ ≤ h₁) :
    (∫ y in (0 : ℝ)..h₁, oneLayerStress E h₀ ε κ ε₁p κ₁p y) =
      E * (ε * h₁ + κ * h₁ ^ 2 / 2 -
        (ε₁p * (h₁ - h₀) + κ₁p * (h₁ ^ 2 - h₀ ^ 2) / 2)) := by
  have hbase1 : IntervalIntegrable (fun y ↦ E * (ε + y * κ)) volume 0 h₀ :=
    (continuous_const.mul
      (continuous_const.add (continuous_id.mul continuous_const))).intervalIntegrable 0 h₀
  have hbase2 : IntervalIntegrable
      (fun y ↦ E * (ε + y * κ - prestrainField ε₁p κ₁p y)) volume h₀ h₁ :=
    (continuous_const.mul ((continuous_const.add (continuous_id.mul continuous_const)).sub
      (continuous_const.add (continuous_id.mul continuous_const)))).intervalIntegrable h₀ h₁
  have heq1_closed : EqOn (fun y ↦ E * (ε + y * κ))
      (oneLayerStress E h₀ ε κ ε₁p κ₁p) (Icc 0 h₀) := by
    intro y hy
    simp [oneLayerStress, hy.2]
  have heq2_open : EqOn (fun y ↦ E * (ε + y * κ - prestrainField ε₁p κ₁p y))
      (oneLayerStress E h₀ ε κ ε₁p κ₁p) (Ioc h₀ h₁) := by
    intro y hy
    simp [oneLayerStress, not_le.mpr hy.1]
  have hint1 : IntervalIntegrable (oneLayerStress E h₀ ε κ ε₁p κ₁p) volume 0 h₀ :=
    intervalIntegrable_congr_Ioc hh₀ hbase1 (heq1_closed.mono Ioc_subset_Icc_self)
  have hint2 : IntervalIntegrable (oneLayerStress E h₀ ε κ ε₁p κ₁p) volume h₀ h₁ :=
    intervalIntegrable_congr_Ioc hle hbase2 heq2_open
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have ha : (∫ y in (0 : ℝ)..h₀, oneLayerStress E h₀ ε κ ε₁p κ₁p y) =
      ∫ y in (0 : ℝ)..h₀, E * (ε + y * κ) :=
    intervalIntegral.integral_congr (uIcc_of_le hh₀ ▸ heq1_closed.symm)
  have hb : (∫ y in h₀..h₁, oneLayerStress E h₀ ε κ ε₁p κ₁p y) =
      ∫ y in h₀..h₁, E * (ε + y * κ - prestrainField ε₁p κ₁p y) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy ↦ ?_)
    rw [uIoc_of_le hle] at hy
    exact (heq2_open hy).symm
  rw [ha, hb, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_affine_zero_to_h]
  have hsub : (∫ y in h₀..h₁, (ε + y * κ - prestrainField ε₁p κ₁p y)) =
      (∫ y in (0 : ℝ)..h₁, ((ε - ε₁p) + y * (κ - κ₁p))) -
        (∫ y in (0 : ℝ)..h₀, ((ε - ε₁p) + y * (κ - κ₁p))) := by
    have hfun : (fun y ↦ ε + y * κ - prestrainField ε₁p κ₁p y) =
        fun y ↦ (ε - ε₁p) + y * (κ - κ₁p) := by
      ext y
      simp [prestrainField]
      ring
    rw [hfun]
    have hi : ∀ a b : ℝ, IntervalIntegrable (fun y ↦ (ε - ε₁p) + y * (κ - κ₁p)) volume a b :=
      fun a b ↦ (continuous_const.add (continuous_id.mul continuous_const)).intervalIntegrable a b
    linarith [intervalIntegral.integral_add_adjacent_intervals (hi 0 h₀) (hi h₀ h₁)]
  rw [hsub, integral_affine_zero_to_h, integral_affine_zero_to_h]
  ring

private lemma integral_oneLayerStress_moment (E h₀ h₁ ε κ ε₁p κ₁p : ℝ)
    (hh₀ : 0 ≤ h₀) (hle : h₀ ≤ h₁) :
    (∫ y in (0 : ℝ)..h₁, -y * oneLayerStress E h₀ ε κ ε₁p κ₁p y) =
      -(E * (ε * h₁ ^ 2 / 2 + κ * h₁ ^ 3 / 3 -
        (ε₁p * (h₁ ^ 2 - h₀ ^ 2) / 2 + κ₁p * (h₁ ^ 3 - h₀ ^ 3) / 3))) := by
  have hbase1 : IntervalIntegrable (fun y ↦ E * (-y * (ε + y * κ))) volume 0 h₀ :=
    (continuous_const.mul (continuous_neg.mul
      (continuous_const.add (continuous_id.mul continuous_const)))).intervalIntegrable 0 h₀
  have hbase2 : IntervalIntegrable
      (fun y ↦ E * (-y * ((ε - ε₁p) + y * (κ - κ₁p)))) volume h₀ h₁ :=
    (continuous_const.mul (continuous_neg.mul
      (continuous_const.add (continuous_id.mul continuous_const)))).intervalIntegrable h₀ h₁
  have heq1_closed : EqOn (fun y ↦ E * (-y * (ε + y * κ)))
      (fun y ↦ -y * oneLayerStress E h₀ ε κ ε₁p κ₁p y) (Icc 0 h₀) := by
    intro y hy
    simp [oneLayerStress, hy.2]
    ring
  have heq2_open : EqOn (fun y ↦ E * (-y * ((ε - ε₁p) + y * (κ - κ₁p))))
      (fun y ↦ -y * oneLayerStress E h₀ ε κ ε₁p κ₁p y) (Ioc h₀ h₁) := by
    intro y hy
    simp [oneLayerStress, prestrainField, not_le.mpr hy.1]
    ring
  have hint1 : IntervalIntegrable (fun y ↦ -y * oneLayerStress E h₀ ε κ ε₁p κ₁p y) volume 0 h₀ :=
    intervalIntegrable_congr_Ioc hh₀ hbase1 (heq1_closed.mono Ioc_subset_Icc_self)
  have hint2 : IntervalIntegrable (fun y ↦ -y * oneLayerStress E h₀ ε κ ε₁p κ₁p y) volume h₀ h₁ :=
    intervalIntegrable_congr_Ioc hle hbase2 heq2_open
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have ha : (∫ y in (0 : ℝ)..h₀, -y * oneLayerStress E h₀ ε κ ε₁p κ₁p y) =
      ∫ y in (0 : ℝ)..h₀, E * (-y * (ε + y * κ)) :=
    intervalIntegral.integral_congr (uIcc_of_le hh₀ ▸ heq1_closed.symm)
  have hb : (∫ y in h₀..h₁, -y * oneLayerStress E h₀ ε κ ε₁p κ₁p y) =
      ∫ y in h₀..h₁, E * (-y * ((ε - ε₁p) + y * (κ - κ₁p))) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy ↦ ?_)
    rw [uIoc_of_le hle] at hy
    exact (heq2_open hy).symm
  rw [ha, hb, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_neg_y_mul_affine_zero_to_h]
  have hsub : (∫ y in h₀..h₁, -y * ((ε - ε₁p) + y * (κ - κ₁p))) =
      (∫ y in (0 : ℝ)..h₁, -y * ((ε - ε₁p) + y * (κ - κ₁p))) -
        (∫ y in (0 : ℝ)..h₀, -y * ((ε - ε₁p) + y * (κ - κ₁p))) := by
    have hi : ∀ a b : ℝ,
        IntervalIntegrable (fun y ↦ -y * ((ε - ε₁p) + y * (κ - κ₁p))) volume a b :=
      fun a b ↦ (continuous_neg.mul
        (continuous_const.add (continuous_id.mul continuous_const))).intervalIntegrable a b
    linarith [intervalIntegral.integral_add_adjacent_intervals (hi 0 h₀) (hi h₀ h₁)]
  rw [hsub, integral_neg_y_mul_affine_zero_to_h, integral_neg_y_mul_affine_zero_to_h]
  ring

/-- Equivalence characterizing equilibrium of an elastic beam with one pre-stressed accreted layer:
for $E \ne 0$, $h_1 \ne 0$, and $0 \le h_0 \le h_1$, the piecewise stress satisfies force and
moment equilibrium if and only if $\varepsilon$ and $\kappa$ equal `oneLayerEquilAxialStrain`
and `oneLayerEquilCurvature`. -/
theorem isBeamEquilibrium_oneLayerStress_iff {E M h₀ h₁ ε κ ε₁p κ₁p : ℝ}
    (hE : E ≠ 0) (hh₀ : 0 ≤ h₀) (hh₁ : h₁ ≠ 0) (hle : h₀ ≤ h₁) :
    IsBeamEquilibrium M h₁ (oneLayerStress E h₀ ε κ ε₁p κ₁p) ↔
      ε = oneLayerEquilAxialStrain E M h₀ h₁ ε₁p κ₁p ∧
        κ = oneLayerEquilCurvature E M h₀ h₁ ε₁p κ₁p := by
  rw [isBeamEquilibrium_def, integral_oneLayerStress_force E h₀ h₁ ε κ ε₁p κ₁p hh₀ hle,
    integral_oneLayerStress_moment E h₀ h₁ ε κ ε₁p κ₁p hh₀ hle,
    oneLayerEquilAxialStrain, oneLayerEquilCurvature]
  set A := ε₁p * (h₁ - h₀) + κ₁p * (h₁ ^ 2 - h₀ ^ 2) / 2
  set B := ε₁p * (h₁ ^ 2 - h₀ ^ 2) / 2 + κ₁p * (h₁ ^ 3 - h₀ ^ 3) / 3
  constructor
  · rintro ⟨hf, hm⟩
    have hf0 : ε * h₁ + κ * h₁ ^ 2 / 2 - A = 0 := (mul_eq_zero.mp hf).resolve_left hE
    have hsol1 : E * h₁ ^ 2 * ε =
        E * (ε₁p * h₁ - 3 * ε₁p * h₀ - 2 * κ₁p * h₀ ^ 2) * (h₁ - h₀) + 6 * M := by
      have hid : E * (ε₁p * h₁ - 3 * ε₁p * h₀ - 2 * κ₁p * h₀ ^ 2) * (h₁ - h₀) =
          4 * E * h₁ * A - 6 * E * B := by
        simp only [A, B]
        ring
      linear_combination 4 * E * h₁ * hf0 + 6 * hm - hid
    have hsol2 : E * h₁ ^ 3 * κ =
        E * (4 * κ₁p * h₀ ^ 2 + κ₁p * h₀ * h₁ + 6 * ε₁p * h₀ + κ₁p * h₁ ^ 2) * (h₁ - h₀) -
          12 * M := by
      have hid : E * (4 * κ₁p * h₀ ^ 2 + κ₁p * h₀ * h₁ + 6 * ε₁p * h₀ + κ₁p * h₁ ^ 2) *
          (h₁ - h₀) = 12 * E * B - 6 * E * h₁ * A := by
        simp only [A, B]
        ring
      linear_combination -6 * E * h₁ * hf0 - 12 * hm - hid
    refine ⟨?_, ?_⟩
    · calc ε = (E * h₁ ^ 2 * ε) / (E * h₁ ^ 2) := by field_simp [hE, hh₁]
        _ = (E * (ε₁p * h₁ - 3 * ε₁p * h₀ - 2 * κ₁p * h₀ ^ 2) * (h₁ - h₀) + 6 * M) /
              (E * h₁ ^ 2) := by rw [hsol1]
        _ = (ε₁p * h₁ - 3 * ε₁p * h₀ - 2 * κ₁p * h₀ ^ 2) / h₁ ^ 2 * (h₁ - h₀) +
              6 * M / (E * h₁ ^ 2) := by field_simp [hE, hh₁]
    · calc κ = (E * h₁ ^ 3 * κ) / (E * h₁ ^ 3) := by field_simp [hE, hh₁]
        _ = (E * (4 * κ₁p * h₀ ^ 2 + κ₁p * h₀ * h₁ + 6 * ε₁p * h₀ + κ₁p * h₁ ^ 2) * (h₁ - h₀) -
              12 * M) / (E * h₁ ^ 3) := by rw [hsol2]
        _ = (4 * κ₁p * h₀ ^ 2 + κ₁p * h₀ * h₁ + 6 * ε₁p * h₀ + κ₁p * h₁ ^ 2) / h₁ ^ 3 *
              (h₁ - h₀) - 12 * M / (E * h₁ ^ 3) := by field_simp [hE, hh₁]
  · rintro ⟨rfl, rfl⟩
    constructor
    · field_simp [hE, hh₁]
      simp only [A]
      ring
    · field_simp [hE, hh₁]
      simp only [B]
      ring

/-- Special case of a stress-free deposited layer ($\varepsilon_1^p = 0$ and $\kappa_1^p = 0$):
the equilibrium strain and curvature reduce to those of a homogeneous beam of height $h_1$. -/
theorem oneLayerEquil_zero_prestrain (E M h₀ h₁ : ℝ) :
    oneLayerEquilAxialStrain E M h₀ h₁ 0 0 = homogEquilAxialStrain E M h₁ ∧
      oneLayerEquilCurvature E M h₀ h₁ 0 0 = homogEquilCurvature E M h₁ := by
  simp only [oneLayerEquilAxialStrain, oneLayerEquilCurvature,
    homogEquilAxialStrain, homogEquilCurvature]
  constructor <;> ring

/-- Special case in which the prestrain and precurvature of the deposited layer equal the
equilibrium strain and curvature $\varepsilon_1^p = \frac{6M}{Eh_0^2}$ and
$\kappa_1^p = -\frac{12M}{Eh_0^3}$ of the loaded core beam: depositing the layer leaves the
equilibrium axial strain and curvature unchanged. -/
theorem oneLayerEquil_equilibrium_prestrain {E M h₀ h₁ : ℝ}
    (hE : E ≠ 0) (hh₀ : h₀ ≠ 0) (hh₁ : h₁ ≠ 0) :
    oneLayerEquilAxialStrain E M h₀ h₁
        (homogEquilAxialStrain E M h₀) (homogEquilCurvature E M h₀) =
      homogEquilAxialStrain E M h₀ ∧
    oneLayerEquilCurvature E M h₀ h₁
        (homogEquilAxialStrain E M h₀) (homogEquilCurvature E M h₀) =
      homogEquilCurvature E M h₀ := by
  simp only [oneLayerEquilAxialStrain, oneLayerEquilCurvature,
    homogEquilAxialStrain, homogEquilCurvature]
  constructor
  · field_simp [hE, hh₀, hh₁]
    ring
  · field_simp [hE, hh₀, hh₁]
    ring

/-! ### Section 2.3: Elastic Beam with $S$ Pre-Stressed Layers -/

/-- Piecewise axial stress after $k$ accreted layers $L_j = (h_{j-1}, h_j]$ ($1 \le j \le k$)
with layer prestrains $e_j^p(y) = \varepsilon_j^p + y\kappa_j^p$:
$\sigma(y) = E\,e(y)$ on the core $[0, h_0]$ and $\sigma(y) = E(e(y) - e_j^p(y))$ on each
layer $(h_{j-1}, h_j]$. -/
noncomputable def multiLayerStress (E : ℝ) (h : ℕ → ℝ) (ε κ : ℝ)
    (εp κp : ℕ → ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  if y ≤ h 0 then
    E * (ε + y * κ)
  else
    E * (ε + y * κ -
      ∑ j ∈ Finset.Icc 1 k,
        if h (j - 1) < y ∧ y ≤ h j then prestrainField (εp j) (κp j) y else 0)

theorem multiLayerStress_def (E : ℝ) (h : ℕ → ℝ) (ε κ : ℝ) (εp κp : ℕ → ℝ) (k : ℕ) (y : ℝ) :
    multiLayerStress E h ε κ εp κp k y =
      if y ≤ h 0 then E * (ε + y * κ)
      else E * (ε + y * κ -
        ∑ j ∈ Finset.Icc 1 k,
          if h (j - 1) < y ∧ y ≤ h j then prestrainField (εp j) (κp j) y else 0) :=
  rfl

/-- Cumulative prestrain axial force resultant
$A_k = \sum_{j=1}^k \left(\varepsilon_j^p(h_j - h_{j-1})
+ \frac{1}{2}\kappa_j^p(h_j^2 - h_{j-1}^2)\right)$ after $k$ deposited layers. -/
noncomputable def multiLayerPrestrainForceSum (h εp κp : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k, (εp j * (h j - h (j - 1)) + κp j * (h j ^ 2 - h (j - 1) ^ 2) / 2)

theorem multiLayerPrestrainForceSum_def (h εp κp : ℕ → ℝ) (k : ℕ) :
    multiLayerPrestrainForceSum h εp κp k =
      ∑ j ∈ Finset.Icc 1 k,
        (εp j * (h j - h (j - 1)) + κp j * (h j ^ 2 - h (j - 1) ^ 2) / 2) :=
  rfl

/-- Cumulative prestrain bending moment resultant
$B_k = \sum_{j=1}^k \left(\frac{1}{2}\varepsilon_j^p(h_j^2 - h_{j-1}^2)
+ \frac{1}{3}\kappa_j^p(h_j^3 - h_{j-1}^3)\right)$ after $k$ deposited layers. -/
noncomputable def multiLayerPrestrainMomentSum (h εp κp : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k,
    (εp j * (h j ^ 2 - h (j - 1) ^ 2) / 2 + κp j * (h j ^ 3 - h (j - 1) ^ 3) / 3)

theorem multiLayerPrestrainMomentSum_def (h εp κp : ℕ → ℝ) (k : ℕ) :
    multiLayerPrestrainMomentSum h εp κp k =
      ∑ j ∈ Finset.Icc 1 k,
        (εp j * (h j ^ 2 - h (j - 1) ^ 2) / 2 + κp j * (h j ^ 3 - h (j - 1) ^ 3) / 3) :=
  rfl

/-- Closed-form equilibrium axial strain after $k$ pre-stressed deposited layers:
$\varepsilon^{(k)} = \frac{4 h_k A_k - 6 B_k}{h_k^2} + \frac{6M}{E h_k^2}$. -/
noncomputable def multiLayerEquilAxialStrain (E M : ℝ) (h εp κp : ℕ → ℝ) (k : ℕ) : ℝ :=
  (4 * h k * multiLayerPrestrainForceSum h εp κp k -
      6 * multiLayerPrestrainMomentSum h εp κp k) / h k ^ 2 +
    6 * M / (E * h k ^ 2)

theorem multiLayerEquilAxialStrain_def (E M : ℝ) (h εp κp : ℕ → ℝ) (k : ℕ) :
    multiLayerEquilAxialStrain E M h εp κp k =
      (4 * h k * multiLayerPrestrainForceSum h εp κp k -
          6 * multiLayerPrestrainMomentSum h εp κp k) / h k ^ 2 +
        6 * M / (E * h k ^ 2) :=
  rfl

/-- Closed-form equilibrium curvature after $k$ pre-stressed deposited layers:
$\kappa^{(k)} = \frac{12 B_k - 6 h_k A_k}{h_k^3} - \frac{12M}{E h_k^3}$. -/
noncomputable def multiLayerEquilCurvature (E M : ℝ) (h εp κp : ℕ → ℝ) (k : ℕ) : ℝ :=
  (12 * multiLayerPrestrainMomentSum h εp κp k -
      6 * h k * multiLayerPrestrainForceSum h εp κp k) / h k ^ 3 -
    12 * M / (E * h k ^ 3)

theorem multiLayerEquilCurvature_def (E M : ℝ) (h εp κp : ℕ → ℝ) (k : ℕ) :
    multiLayerEquilCurvature E M h εp κp k =
      (12 * multiLayerPrestrainMomentSum h εp κp k -
          6 * h k * multiLayerPrestrainForceSum h εp κp k) / h k ^ 3 -
        12 * M / (E * h k ^ 3) :=
  rfl

/-- At $k = 0$ layers, `multiLayerEquilAxialStrain` and `multiLayerEquilCurvature` specialize
to the unlayered equilibrium formulas. -/
theorem multiLayerEquil_zero (E M : ℝ) (h εp κp : ℕ → ℝ) :
    multiLayerEquilAxialStrain E M h εp κp 0 = homogEquilAxialStrain E M (h 0) ∧
      multiLayerEquilCurvature E M h εp κp 0 = homogEquilCurvature E M (h 0) := by
  simp only [multiLayerEquilAxialStrain, multiLayerEquilCurvature,
    multiLayerPrestrainForceSum, multiLayerPrestrainMomentSum,
    homogEquilAxialStrain, homogEquilCurvature, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
    Finset.sum_empty]
  constructor <;> ring

/-- At $k = 1$ layer, `multiLayerEquilAxialStrain` and `multiLayerEquilCurvature` specialize
to the single-layer equilibrium formulas. -/
theorem multiLayerEquil_one (E M : ℝ) (h εp κp : ℕ → ℝ) :
    multiLayerEquilAxialStrain E M h εp κp 1 =
        oneLayerEquilAxialStrain E M (h 0) (h 1) (εp 1) (κp 1) ∧
      multiLayerEquilCurvature E M h εp κp 1 =
        oneLayerEquilCurvature E M (h 0) (h 1) (εp 1) (κp 1) := by
  simp only [multiLayerEquilAxialStrain, multiLayerEquilCurvature,
    multiLayerPrestrainForceSum, multiLayerPrestrainMomentSum,
    oneLayerEquilAxialStrain, oneLayerEquilCurvature, Finset.Icc_self, Finset.sum_singleton,
    Nat.sub_self]
  constructor <;> ring

private lemma multiLayerStress_eq_on_layer {E : ℝ} {h : ℕ → ℝ} (hmono : Monotone h)
    {ε κ : ℝ} {εp κp : ℕ → ℝ} {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k)
    {y : ℝ} (hy1 : h (m - 1) < y) (hy2 : y ≤ h m) :
    multiLayerStress E h ε κ εp κp k y =
      E * (ε + y * κ - prestrainField (εp m) (κp m) y) := by
  have hy0 : ¬ y ≤ h 0 := not_le.mpr (lt_of_le_of_lt (hmono (Nat.zero_le (m - 1))) hy1)
  rw [multiLayerStress, ite_eq_right (fun hle ↦ False.elim (hy0 hle))]
  congr 2
  rw [Finset.sum_eq_single m]
  · simp [hy1, hy2]
  · intro j _ hjm
    refine ite_eq_right (fun hpair ↦ False.elim ?_)
    rcases lt_trichotomy j m with hlt | rfl | hgt
    · exact not_lt_of_ge (le_trans hpair.2 (hmono (Nat.le_pred_of_lt hlt))) hy1
    · exact hjm rfl
    · exact not_lt_of_ge (le_trans hy2 (hmono (Nat.le_pred_of_lt hgt))) hpair.1
  · intro hnot
    exact False.elim (hnot (Finset.mem_Icc.mpr ⟨hm1, hmk⟩))

private lemma multiLayerStress_restrict_le {E : ℝ} {h : ℕ → ℝ} {ε κ : ℝ} {εp κp : ℕ → ℝ}
    {k : ℕ} {y : ℝ} (hyk : y ≤ h k) :
    multiLayerStress E h ε κ εp κp (k + 1) y = multiLayerStress E h ε κ εp κp k y := by
  by_cases hy0 : y ≤ h 0
  · simp [multiLayerStress, hy0]
  · rw [multiLayerStress, ite_eq_right (fun hle ↦ False.elim (hy0 hle)),
      multiLayerStress, ite_eq_right (fun hle ↦ False.elim (hy0 hle))]
    congr 2
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hnot : ¬ (h k < y ∧ y ≤ h (k + 1)) := fun hpair ↦ not_lt_of_ge hyk hpair.1
    simp [hnot]

private lemma intervalIntegrable_multiLayerStress (E : ℝ) {h : ℕ → ℝ}
    (hh₀ : 0 ≤ h 0) (hmono : Monotone h) (ε κ : ℝ) (εp κp : ℕ → ℝ) (k : ℕ) :
    IntervalIntegrable (multiLayerStress E h ε κ εp κp k) volume 0 (h k) := by
  induction k with
  | zero =>
    have hbase : IntervalIntegrable (fun y ↦ E * (ε + y * κ)) volume 0 (h 0) :=
      (continuous_const.mul
        (continuous_const.add (continuous_id.mul continuous_const))).intervalIntegrable 0 (h 0)
    have heq : EqOn (fun y ↦ E * (ε + y * κ))
        (multiLayerStress E h ε κ εp κp 0) (Ioc 0 (h 0)) := by
      intro y hy
      simp [multiLayerStress, hy.2]
    exact intervalIntegrable_congr_Ioc hh₀ hbase heq
  | succ k ih =>
    have h0k : 0 ≤ h k := le_trans hh₀ (hmono (Nat.zero_le k))
    have hle : h k ≤ h (k + 1) := hmono (Nat.le_succ k)
    have heq1 : EqOn (multiLayerStress E h ε κ εp κp k)
        (multiLayerStress E h ε κ εp κp (k + 1)) (Ioc 0 (h k)) := by
      intro y hy
      exact (multiLayerStress_restrict_le hy.2).symm
    have hint1 : IntervalIntegrable (multiLayerStress E h ε κ εp κp (k + 1)) volume 0 (h k) :=
      intervalIntegrable_congr_Ioc h0k ih heq1
    have hbase2 : IntervalIntegrable
        (fun y ↦ E * (ε + y * κ - prestrainField (εp (k + 1)) (κp (k + 1)) y))
        volume (h k) (h (k + 1)) :=
      (continuous_const.mul ((continuous_const.add (continuous_id.mul continuous_const)).sub
        (continuous_const.add (continuous_id.mul continuous_const)))).intervalIntegrable
          (h k) (h (k + 1))
    have heq2 : EqOn (fun y ↦ E * (ε + y * κ - prestrainField (εp (k + 1)) (κp (k + 1)) y))
        (multiLayerStress E h ε κ εp κp (k + 1)) (Ioc (h k) (h (k + 1))) := by
      intro y hy
      exact (multiLayerStress_eq_on_layer hmono (by omega) le_rfl hy.1 hy.2).symm
    have hint2 : IntervalIntegrable
        (multiLayerStress E h ε κ εp κp (k + 1)) volume (h k) (h (k + 1)) :=
      intervalIntegrable_congr_Ioc hle hbase2 heq2
    exact hint1.trans hint2

private lemma integral_multiLayerStress_force (E : ℝ) {h : ℕ → ℝ}
    (hh₀ : 0 ≤ h 0) (hmono : Monotone h) (ε κ : ℝ) (εp κp : ℕ → ℝ) (k : ℕ) :
    (∫ y in (0 : ℝ)..(h k), multiLayerStress E h ε κ εp κp k y) =
      E * (ε * h k + κ * h k ^ 2 / 2 - multiLayerPrestrainForceSum h εp κp k) := by
  induction k with
  | zero =>
    have ha : (∫ y in (0 : ℝ)..(h 0), multiLayerStress E h ε κ εp κp 0 y) =
        ∫ y in (0 : ℝ)..(h 0), E * (ε + y * κ) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hh₀] at hy
      simp [multiLayerStress, hy.2]
    rw [ha, intervalIntegral.integral_const_mul, integral_affine_zero_to_h]
    simp [multiLayerPrestrainForceSum]
  | succ k ih =>
    have h0k : 0 ≤ h k := le_trans hh₀ (hmono (Nat.zero_le k))
    have hle : h k ≤ h (k + 1) := hmono (Nat.le_succ k)
    have heq1_closed : EqOn (multiLayerStress E h ε κ εp κp k)
        (multiLayerStress E h ε κ εp κp (k + 1)) (Icc 0 (h k)) := by
      intro y hy
      exact (multiLayerStress_restrict_le hy.2).symm
    have hint1 : IntervalIntegrable (multiLayerStress E h ε κ εp κp (k + 1)) volume 0 (h k) :=
      intervalIntegrable_congr_Ioc h0k (intervalIntegrable_multiLayerStress E hh₀ hmono ε κ εp κp k)
        (heq1_closed.mono Ioc_subset_Icc_self)
    have heq2 : EqOn (fun y ↦ E * ((ε - εp (k + 1)) + y * (κ - κp (k + 1))))
        (multiLayerStress E h ε κ εp κp (k + 1)) (Ioc (h k) (h (k + 1))) := by
      intro y hy
      rw [multiLayerStress_eq_on_layer hmono (by omega) le_rfl hy.1 hy.2]
      simp only [prestrainField]
      ring
    have hbase2 : IntervalIntegrable
        (fun y ↦ E * ((ε - εp (k + 1)) + y * (κ - κp (k + 1)))) volume (h k) (h (k + 1)) :=
      (continuous_const.mul
        (continuous_const.add (continuous_id.mul continuous_const))).intervalIntegrable
          (h k) (h (k + 1))
    have hint2 : IntervalIntegrable
        (multiLayerStress E h ε κ εp κp (k + 1)) volume (h k) (h (k + 1)) :=
      intervalIntegrable_congr_Ioc hle hbase2 heq2
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have ha : (∫ y in (0 : ℝ)..(h k), multiLayerStress E h ε κ εp κp (k + 1) y) =
        ∫ y in (0 : ℝ)..(h k), multiLayerStress E h ε κ εp κp k y :=
      intervalIntegral.integral_congr (uIcc_of_le h0k ▸ heq1_closed.symm)
    have hb : (∫ y in (h k)..(h (k + 1)), multiLayerStress E h ε κ εp κp (k + 1) y) =
        ∫ y in (h k)..(h (k + 1)), E * ((ε - εp (k + 1)) + y * (κ - κp (k + 1))) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy ↦ ?_)
      rw [uIoc_of_le hle] at hy
      exact (heq2 hy).symm
    rw [ha, ih, hb, intervalIntegral.integral_const_mul]
    have hsub : (∫ y in (h k)..(h (k + 1)), ((ε - εp (k + 1)) + y * (κ - κp (k + 1)))) =
        (∫ y in (0 : ℝ)..(h (k + 1)), ((ε - εp (k + 1)) + y * (κ - κp (k + 1)))) -
          (∫ y in (0 : ℝ)..(h k), ((ε - εp (k + 1)) + y * (κ - κp (k + 1)))) := by
      have hi : ∀ a b : ℝ,
          IntervalIntegrable (fun y ↦ (ε - εp (k + 1)) + y * (κ - κp (k + 1))) volume a b :=
        fun a b ↦
          (continuous_const.add (continuous_id.mul continuous_const)).intervalIntegrable a b
      linarith
        [intervalIntegral.integral_add_adjacent_intervals (hi 0 (h k)) (hi (h k) (h (k + 1)))]
    rw [hsub, integral_affine_zero_to_h, integral_affine_zero_to_h]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    have hsum : multiLayerPrestrainForceSum h εp κp (k + 1) =
        (εp (k + 1) * (h (k + 1) - h k) + κp (k + 1) * (h (k + 1) ^ 2 - h k ^ 2) / 2) +
          multiLayerPrestrainForceSum h εp κp k := by
      rw [multiLayerPrestrainForceSum, hIcc, Finset.sum_insert hnotmem]
      rfl
    rw [hsum]
    ring

private lemma integral_multiLayerStress_moment (E : ℝ) {h : ℕ → ℝ}
    (hh₀ : 0 ≤ h 0) (hmono : Monotone h) (ε κ : ℝ) (εp κp : ℕ → ℝ) (k : ℕ) :
    (∫ y in (0 : ℝ)..(h k), -y * multiLayerStress E h ε κ εp κp k y) =
      -(E * (ε * h k ^ 2 / 2 + κ * h k ^ 3 / 3 - multiLayerPrestrainMomentSum h εp κp k)) := by
  induction k with
  | zero =>
    have ha : (∫ y in (0 : ℝ)..(h 0), -y * multiLayerStress E h ε κ εp κp 0 y) =
        ∫ y in (0 : ℝ)..(h 0), E * (-y * (ε + y * κ)) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hh₀] at hy
      simp [multiLayerStress, hy.2]
      ring
    rw [ha, intervalIntegral.integral_const_mul, integral_neg_y_mul_affine_zero_to_h]
    simp only [multiLayerPrestrainMomentSum, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
      Finset.sum_empty]
    ring
  | succ k ih =>
    have h0k : 0 ≤ h k := le_trans hh₀ (hmono (Nat.zero_le k))
    have hle : h k ≤ h (k + 1) := hmono (Nat.le_succ k)
    have hbase := intervalIntegrable_multiLayerStress E hh₀ hmono ε κ εp κp k
    have heq1_closed : EqOn (fun y ↦ -y * multiLayerStress E h ε κ εp κp k y)
        (fun y ↦ -y * multiLayerStress E h ε κ εp κp (k + 1) y) (Icc 0 (h k)) := by
      intro y hy
      simp [multiLayerStress_restrict_le hy.2]
    have hint1 : IntervalIntegrable
        (fun y ↦ -y * multiLayerStress E h ε κ εp κp (k + 1) y) volume 0 (h k) :=
      intervalIntegrable_congr_Ioc h0k (hbase.continuousOn_mul continuous_neg.continuousOn)
        (heq1_closed.mono Ioc_subset_Icc_self)
    have heq2 : EqOn (fun y ↦ E * (-y * ((ε - εp (k + 1)) + y * (κ - κp (k + 1)))))
        (fun y ↦ -y * multiLayerStress E h ε κ εp κp (k + 1) y) (Ioc (h k) (h (k + 1))) := by
      intro y hy
      dsimp only
      rw [multiLayerStress_eq_on_layer hmono (by omega) le_rfl hy.1 hy.2]
      simp only [prestrainField]
      ring
    have hbase2 : IntervalIntegrable
        (fun y ↦ E * (-y * ((ε - εp (k + 1)) + y * (κ - κp (k + 1))))) volume (h k) (h (k + 1)) :=
      (continuous_const.mul (continuous_neg.mul
        (continuous_const.add (continuous_id.mul continuous_const)))).intervalIntegrable
          (h k) (h (k + 1))
    have hint2 : IntervalIntegrable
        (fun y ↦ -y * multiLayerStress E h ε κ εp κp (k + 1) y) volume (h k) (h (k + 1)) :=
      intervalIntegrable_congr_Ioc hle hbase2 heq2
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have ha : (∫ y in (0 : ℝ)..(h k), -y * multiLayerStress E h ε κ εp κp (k + 1) y) =
        ∫ y in (0 : ℝ)..(h k), -y * multiLayerStress E h ε κ εp κp k y :=
      intervalIntegral.integral_congr (uIcc_of_le h0k ▸ heq1_closed.symm)
    have hb : (∫ y in (h k)..(h (k + 1)), -y * multiLayerStress E h ε κ εp κp (k + 1) y) =
        ∫ y in (h k)..(h (k + 1)), E * (-y * ((ε - εp (k + 1)) + y * (κ - κp (k + 1)))) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy ↦ ?_)
      rw [uIoc_of_le hle] at hy
      exact (heq2 hy).symm
    rw [ha, ih, hb, intervalIntegral.integral_const_mul]
    have hsub : (∫ y in (h k)..(h (k + 1)),
          -y * ((ε - εp (k + 1)) + y * (κ - κp (k + 1)))) =
        (∫ y in (0 : ℝ)..(h (k + 1)),
          -y * ((ε - εp (k + 1)) + y * (κ - κp (k + 1)))) -
        (∫ y in (0 : ℝ)..(h k),
          -y * ((ε - εp (k + 1)) + y * (κ - κp (k + 1)))) := by
      have hi : ∀ a b : ℝ, IntervalIntegrable
          (fun y ↦ -y * ((ε - εp (k + 1)) + y * (κ - κp (k + 1)))) volume a b :=
        fun a b ↦ (continuous_neg.mul
          (continuous_const.add (continuous_id.mul continuous_const))).intervalIntegrable a b
      linarith
        [intervalIntegral.integral_add_adjacent_intervals (hi 0 (h k)) (hi (h k) (h (k + 1)))]
    rw [hsub, integral_neg_y_mul_affine_zero_to_h, integral_neg_y_mul_affine_zero_to_h]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    have hsum : multiLayerPrestrainMomentSum h εp κp (k + 1) =
        (εp (k + 1) * (h (k + 1) ^ 2 - h k ^ 2) / 2 +
          κp (k + 1) * (h (k + 1) ^ 3 - h k ^ 3) / 3) +
          multiLayerPrestrainMomentSum h εp κp k := by
      rw [multiLayerPrestrainMomentSum, hIcc, Finset.sum_insert hnotmem]
      rfl
    rw [hsum]
    ring

/-- Equivalence characterizing equilibrium of an elastic beam after $k$ pre-stressed accreted
layers ($0 \le h_0 \le h_1 \le \cdots \le h_k$): for $E \ne 0$ and $h_k \ne 0$, the multi-layer
stress satisfies force and moment equilibrium if and only if $\varepsilon$ and $\kappa$ equal
`multiLayerEquilAxialStrain` and `multiLayerEquilCurvature`. -/
theorem isBeamEquilibrium_multiLayerStress_iff {E M : ℝ} {h : ℕ → ℝ}
    (hh₀ : 0 ≤ h 0) (hmono : Monotone h) {ε κ : ℝ} {εp κp : ℕ → ℝ} {k : ℕ}
    (hE : E ≠ 0) (hhk : h k ≠ 0) :
    IsBeamEquilibrium M (h k) (multiLayerStress E h ε κ εp κp k) ↔
      ε = multiLayerEquilAxialStrain E M h εp κp k ∧
        κ = multiLayerEquilCurvature E M h εp κp k := by
  rw [isBeamEquilibrium_def, integral_multiLayerStress_force E hh₀ hmono ε κ εp κp k,
    integral_multiLayerStress_moment E hh₀ hmono ε κ εp κp k,
    multiLayerEquilAxialStrain, multiLayerEquilCurvature]
  set A := multiLayerPrestrainForceSum h εp κp k
  set B := multiLayerPrestrainMomentSum h εp κp k
  constructor
  · rintro ⟨hf, hm⟩
    have hf0 : ε * h k + κ * h k ^ 2 / 2 - A = 0 := (mul_eq_zero.mp hf).resolve_left hE
    have hsol1 : E * h k ^ 2 * ε = E * (4 * h k * A - 6 * B) + 6 * M := by
      linear_combination 4 * E * h k * hf0 + 6 * hm
    have hsol2 : E * h k ^ 3 * κ = E * (12 * B - 6 * h k * A) - 12 * M := by
      linear_combination -6 * E * h k * hf0 - 12 * hm
    refine ⟨?_, ?_⟩
    · calc ε = (E * h k ^ 2 * ε) / (E * h k ^ 2) := by field_simp [hE, hhk]
        _ = (E * (4 * h k * A - 6 * B) + 6 * M) / (E * h k ^ 2) := by rw [hsol1]
        _ = (4 * h k * A - 6 * B) / h k ^ 2 + 6 * M / (E * h k ^ 2) := by field_simp [hE, hhk]
    · calc κ = (E * h k ^ 3 * κ) / (E * h k ^ 3) := by field_simp [hE, hhk]
        _ = (E * (12 * B - 6 * h k * A) - 12 * M) / (E * h k ^ 3) := by rw [hsol2]
        _ = (12 * B - 6 * h k * A) / h k ^ 3 - 12 * M / (E * h k ^ 3) := by field_simp [hE, hhk]
  · rintro ⟨rfl, rfl⟩
    constructor
    · field_simp [hE, hhk]
      ring
    · field_simp [hE, hhk]
      ring

/-- Telescoping reduction for layer-independent prestrain and precurvature: when
$\varepsilon_j^p = \varepsilon^p$ and $\kappa_j^p = \kappa^p$ for all $1 \le j \le k$, the
multi-layer equilibrium axial strain and curvature depend only on $h_0$ and $h_k$ and
coincide with the single-layer formulas `oneLayerEquilAxialStrain` and
`oneLayerEquilCurvature`. -/
theorem multiLayerEquil_const_prestrain (E M εp κp : ℝ) (h : ℕ → ℝ) (k : ℕ) :
    multiLayerEquilAxialStrain E M h (fun _ ↦ εp) (fun _ ↦ κp) k =
        oneLayerEquilAxialStrain E M (h 0) (h k) εp κp ∧
      multiLayerEquilCurvature E M h (fun _ ↦ εp) (fun _ ↦ κp) k =
        oneLayerEquilCurvature E M (h 0) (h k) εp κp := by
  have hA : ∀ m : ℕ, multiLayerPrestrainForceSum h (fun _ ↦ εp) (fun _ ↦ κp) m =
      εp * (h m - h 0) + κp * (h m ^ 2 - h 0 ^ 2) / 2 := by
    intro m
    induction m with
    | zero =>
      simp [multiLayerPrestrainForceSum]
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [multiLayerPrestrainForceSum, hIcc, Finset.sum_insert hnotmem]
      change (εp * (h (m + 1) - h m) + κp * (h (m + 1) ^ 2 - h m ^ 2) / 2) +
        multiLayerPrestrainForceSum h (fun _ ↦ εp) (fun _ ↦ κp) m = _
      rw [ih]
      ring
  have hB : ∀ m : ℕ, multiLayerPrestrainMomentSum h (fun _ ↦ εp) (fun _ ↦ κp) m =
      εp * (h m ^ 2 - h 0 ^ 2) / 2 + κp * (h m ^ 3 - h 0 ^ 3) / 3 := by
    intro m
    induction m with
    | zero =>
      simp [multiLayerPrestrainMomentSum]
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [multiLayerPrestrainMomentSum, hIcc, Finset.sum_insert hnotmem]
      change (εp * (h (m + 1) ^ 2 - h m ^ 2) / 2 + κp * (h (m + 1) ^ 3 - h m ^ 3) / 3) +
        multiLayerPrestrainMomentSum h (fun _ ↦ εp) (fun _ ↦ κp) m = _
      rw [ih]
      ring
  simp only [multiLayerEquilAxialStrain, multiLayerEquilCurvature, hA k, hB k,
    oneLayerEquilAxialStrain, oneLayerEquilCurvature]
  constructor <;> ring

/-- Two-dimensional stress representation for a beam with one pre-stressed accreted layer:
at any point $p = (x, y) \in \mathbb{R}^2$, `oneLayerStress` evaluates to $E\,e(x,y)$ on the
core domain $R_0$ and to $E(e(x,y) - e_1^p(x,y))$ on $L_1 = R_1 \setminus R_0$. -/
theorem oneLayerStress_on_regions {ℓ E : ℝ} {h₀ h₁ ε κ ε₁p κ₁p : ℝ → ℝ}
    (hh₀ : ∀ x ∈ Icc (0 : ℝ) ℓ, 0 ≤ h₀ x) {p : EuclideanSpace ℝ (Fin 2)} :
    (p ∈ beamRegion ℓ h₀ →
      oneLayerStress E (h₀ (p 0)) (ε (p 0)) (κ (p 0)) (ε₁p (p 0)) (κ₁p (p 0)) (p 1) =
        E * totalStrain ε κ (p 0) (p 1)) ∧
    (p ∈ layerRegion ℓ h₀ h₁ →
      oneLayerStress E (h₀ (p 0)) (ε (p 0)) (κ (p 0)) (ε₁p (p 0)) (κ₁p (p 0)) (p 1) =
        E * (totalStrain ε κ (p 0) (p 1) - prestrainField (ε₁p (p 0)) (κ₁p (p 0)) (p 1))) := by
  constructor
  · intro hp
    rw [mem_beamRegion_iff] at hp
    simp [oneLayerStress, totalStrain, hp.2.2]
  · intro hp
    rw [mem_layerRegion_iff hh₀] at hp
    simp [oneLayerStress, totalStrain, not_le.mpr hp.2.1]

/-- Two-dimensional stress representation `\label{stressi}` for a beam with $k$ pre-stressed
accreted layers: `multiLayerStress` evaluates to $E\,e(x,y)$ on the core domain $R_0$ and to
$E(e(x,y) - e_i^p(x,y))$ on each accreted layer $L_i = R_i \setminus R_{i-1}$ ($1 \le i \le k$). -/
theorem multiLayerStress_on_regions {ℓ E : ℝ} {h : ℕ → ℝ → ℝ} {ε κ : ℝ → ℝ}
    {εp κp : ℕ → ℝ → ℝ} {k : ℕ}
    (hh₀ : ∀ x ∈ Icc (0 : ℝ) ℓ, 0 ≤ h 0 x)
    (hmono : ∀ x ∈ Icc (0 : ℝ) ℓ, Monotone (fun j ↦ h j x))
    {p : EuclideanSpace ℝ (Fin 2)} :
    (p ∈ beamRegion ℓ (h 0) →
      multiLayerStress E (fun j ↦ h j (p 0)) (ε (p 0)) (κ (p 0))
        (fun j ↦ εp j (p 0)) (fun j ↦ κp j (p 0)) k (p 1) =
        E * totalStrain ε κ (p 0) (p 1)) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ k → p ∈ layerRegion ℓ (h (i - 1)) (h i) →
      multiLayerStress E (fun j ↦ h j (p 0)) (ε (p 0)) (κ (p 0))
        (fun j ↦ εp j (p 0)) (fun j ↦ κp j (p 0)) k (p 1) =
        E * (totalStrain ε κ (p 0) (p 1) -
          prestrainField (εp i (p 0)) (κp i (p 0)) (p 1))) := by
  constructor
  · intro hp
    rw [mem_beamRegion_iff] at hp
    simp [multiLayerStress, totalStrain, hp.2.2]
  · intro i hi1 hik hp
    have hh_prev : ∀ x ∈ Icc (0 : ℝ) ℓ, 0 ≤ h (i - 1) x :=
      fun x hx ↦ le_trans (hh₀ x hx) (hmono x hx (Nat.zero_le (i - 1)))
    rw [mem_layerRegion_iff hh_prev] at hp
    exact multiLayerStress_eq_on_layer (hmono (p 0) hp.1) hi1 hik hp.2.1 hp.2.2

end Papers.arxiv_2605_13602

end
