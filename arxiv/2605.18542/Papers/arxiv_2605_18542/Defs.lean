module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee Ricketson, Jingwei Hu, "An explicit,
   energy-conserving particle-in-cell scheme for relativistic plasmas", arXiv:2605.18542 (v1),
   https://arxiv.org/abs/2605.18542v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Carriers and Discretization Operators for Relativistic Energy-Conserving PIC

This module defines the Euclidean 3-vector carrier `Vec3`, cross-product API, relativistic
Lorentz factor `lorentzFactor` and velocity conversions (`properToVel`, `velToProper`), PIC
current deposition and field interpolation operators, discrete curl integration-by-parts, and
discrete total energy functionals for the relativistic Vlasov–Maxwell particle-in-cell schemes
of Ricketson and Hu (`arXiv:2605.18542v1`).

## Main declarations

- `Vec3`: 3-dimensional Euclidean space `EuclideanSpace ℝ (Fin 3)`.
- `vecCross`: Euclidean cross product on `Vec3` lifted from `crossProduct`.
- `lorentzFactor`: Relativistic Lorentz factor
  $\gamma(\mathbf{u}) = \sqrt{1 + \|\mathbf{u}\|^2/c^2}$.
- `properToVel`, `velToProper`: Conversions between proper velocity $\mathbf{u}$ and
  velocity $\mathbf{v}$.
- `depositCurrent`, `interpField`: PIC grid current deposition and particle field interpolation.
- `HasDiscreteIBP`: Discrete curl integration-by-parts property on a mesh.
- `classicalTotalEnergy`, `classicalFdtdEnergy`, `relativisticTotalEnergy`,
  `relativisticFdtdEnergy`: Discrete total energy functionals.

## Source correspondence

- `main.tex`, Section 2.1 (`eq:relenergy`), Section 2.2
  (`eq:jEB_defs`), Section 2.4 (`eq:discreteintegrationbyparts`), Section 2.5
  (`eq:particle_to_field_id`, `eq:nonstd_energy`), and Section 3 (`eq:opt_reasoning`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2605_18542

open scoped Matrix RealInnerProductSpace

/-- Three-dimensional Euclidean vector space $\mathbb{R}^3$ equipped with the standard $\ell^2$
inner product and Euclidean norm. -/
public abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

public section

/-- Euclidean cross product on `Vec3`, lifted from `crossProduct` on `Fin 3 → ℝ`. -/
def vecCross (u v : Vec3) : Vec3 :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v))

lemma vecCross_def (u v : Vec3) :
    vecCross u v = WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v)) := by
  unfold vecCross; rfl

@[simp]
lemma ofLp_vecCross (u v : Vec3) :
    WithLp.ofLp (vecCross u v) = crossProduct (WithLp.ofLp u) (WithLp.ofLp v) := by
  rw [vecCross_def]

/-- Inner product on `Vec3` expressed as `dotProduct` of underlying coordinate vectors. -/
lemma inner_eq_dotProduct (u v : Vec3) :
    ⟪u, v⟫ = WithLp.ofLp v ⬝ᵥ WithLp.ofLp u := by
  simpa using EuclideanSpace.inner_eq_star_dotProduct u v

/-- Squared Euclidean norm on `Vec3` expressed as self-dot-product. -/
lemma norm_sq_eq_dotProduct (u : Vec3) :
    ‖u‖ ^ 2 = WithLp.ofLp u ⬝ᵥ WithLp.ofLp u := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dotProduct]

@[simp]
lemma vecCross_self (u : Vec3) : vecCross u u = 0 := by
  simp [vecCross_def]

@[simp]
lemma zero_vecCross (u : Vec3) : vecCross 0 u = 0 := by
  simp [vecCross_def]

@[simp]
lemma vecCross_zero (u : Vec3) : vecCross u 0 = 0 := by
  simp [vecCross_def]

lemma vecCross_anticomm (u v : Vec3) : vecCross v u = -vecCross u v := by
  rw [vecCross_def, vecCross_def, ← WithLp.toLp_neg, ← cross_anticomm]

@[simp]
lemma inner_self_vecCross (u v : Vec3) : ⟪u, vecCross u v⟫ = 0 := by
  rw [inner_eq_dotProduct, ofLp_vecCross, dotProduct_comm, dot_self_cross]

@[simp]
lemma inner_vecCross_self (u v : Vec3) : ⟪v, vecCross u v⟫ = 0 := by
  rw [inner_eq_dotProduct, ofLp_vecCross, dotProduct_comm, dot_cross_self]

/-- Scalar triple product cyclic invariance `⟪u, v × w⟫ = ⟪v, w × u⟫`. -/
lemma inner_vecCross_perm (u v w : Vec3) :
    ⟪u, vecCross v w⟫ = ⟪v, vecCross w u⟫ := by
  simp only [inner_eq_dotProduct, ofLp_vecCross]
  rw [dotProduct_comm _ (WithLp.ofLp u), dotProduct_comm _ (WithLp.ofLp v)]
  exact triple_product_permutation (WithLp.ofLp u) (WithLp.ofLp v) (WithLp.ofLp w)

/-- Vector triple product identity `(u × v) × w = ⟪u, w⟫ • v - ⟪v, w⟫ • u`. -/
lemma vecCross_vecCross (u v w : Vec3) :
    vecCross (vecCross u v) w = ⟪u, w⟫ • v - ⟪v, w⟫ • u := by
  apply WithLp.ofLp_injective
  simp only [ofLp_vecCross, WithLp.ofLp_sub, WithLp.ofLp_smul, inner_eq_dotProduct]
  rw [dotProduct_comm (WithLp.ofLp w) (WithLp.ofLp u),
    dotProduct_comm (WithLp.ofLp w) (WithLp.ofLp v)]
  exact cross_cross_eq_smul_sub_smul (WithLp.ofLp u) (WithLp.ofLp v) (WithLp.ofLp w)

/-- Lagrange's identity `‖u × v‖^2 = ‖u‖^2 * ‖v‖^2 - ⟪u, v⟫^2`. -/
lemma norm_vecCross_sq (u v : Vec3) :
    ‖vecCross u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  simp only [norm_sq_eq_dotProduct, ofLp_vecCross, inner_eq_dotProduct]
  rw [cross_dot_cross, dotProduct_comm (WithLp.ofLp v) (WithLp.ofLp u)]
  ring

@[simp]
lemma vecCross_add_left (u₁ u₂ v : Vec3) :
    vecCross (u₁ + u₂) v = vecCross u₁ v + vecCross u₂ v := by
  apply WithLp.ofLp_injective
  simp [ofLp_vecCross]

@[simp]
lemma vecCross_add_right (u v₁ v₂ : Vec3) :
    vecCross u (v₁ + v₂) = vecCross u v₁ + vecCross u v₂ := by
  apply WithLp.ofLp_injective
  simp [ofLp_vecCross]

@[simp]
lemma vecCross_sub_left (u₁ u₂ v : Vec3) :
    vecCross (u₁ - u₂) v = vecCross u₁ v - vecCross u₂ v := by
  apply WithLp.ofLp_injective
  simp [ofLp_vecCross]

@[simp]
lemma vecCross_sub_right (u v₁ v₂ : Vec3) :
    vecCross u (v₁ - v₂) = vecCross u v₁ - vecCross u v₂ := by
  apply WithLp.ofLp_injective
  simp [ofLp_vecCross]

@[simp]
lemma vecCross_smul_left (a : ℝ) (u v : Vec3) :
    vecCross (a • u) v = a • vecCross u v := by
  apply WithLp.ofLp_injective
  simp [ofLp_vecCross]

@[simp]
lemma vecCross_smul_right (a : ℝ) (u v : Vec3) :
    vecCross u (a • v) = a • vecCross u v := by
  apply WithLp.ofLp_injective
  simp [ofLp_vecCross]

/-- Cauchy-Schwarz bound for the Euclidean cross product: `‖u × v‖ ≤ ‖u‖ * ‖v‖`. -/
lemma norm_vecCross_le (u v : Vec3) : ‖vecCross u v‖ ≤ ‖u‖ * ‖v‖ := by
  have hsq : ‖vecCross u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [norm_vecCross_sq]
    nlinarith [sq_nonneg ⟪u, v⟫]
  have hmul : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
  nlinarith [norm_nonneg (vecCross u v)]

/-- Relativistic Lorentz factor $\gamma(\mathbf{u}) = \sqrt{1 + \|\mathbf{u}\|^2 / c^2}$. -/
noncomputable def lorentzFactor (c : ℝ) (u : Vec3) : ℝ :=
  Real.sqrt (1 + ‖u‖ ^ 2 / c ^ 2)

lemma lorentzFactor_def (c : ℝ) (u : Vec3) :
    lorentzFactor c u = Real.sqrt (1 + ‖u‖ ^ 2 / c ^ 2) := by
  unfold lorentzFactor; rfl

lemma one_le_lorentzFactor (c : ℝ) (u : Vec3) : 1 ≤ lorentzFactor c u := by
  rw [lorentzFactor_def]
  exact Real.one_le_sqrt.mpr (by linarith [div_nonneg (sq_nonneg ‖u‖) (sq_nonneg c)])

lemma lorentzFactor_pos (c : ℝ) (u : Vec3) : 0 < lorentzFactor c u :=
  lt_of_lt_of_le zero_lt_one (one_le_lorentzFactor c u)

@[simp]
lemma lorentzFactor_zero (c : ℝ) : lorentzFactor c 0 = 1 := by
  simp [lorentzFactor_def]

@[simp]
lemma sq_lorentzFactor (c : ℝ) (u : Vec3) :
    lorentzFactor c u ^ 2 = 1 + ‖u‖ ^ 2 / c ^ 2 := by
  rw [lorentzFactor_def]
  exact Real.sq_sqrt (by linarith [div_nonneg (sq_nonneg ‖u‖) (sq_nonneg c)])

/-- Relativistic kinetic energy identity $c^2 (\gamma(\mathbf{u}) - 1) =
\|\mathbf{u}\|^2 / (\gamma(\mathbf{u}) + 1)$ for $c \ne 0$. -/
lemma c_sq_mul_lorentzFactor_sub_one {c : ℝ} (hc : c ≠ 0) (u : Vec3) :
    c ^ 2 * (lorentzFactor c u - 1) = ‖u‖ ^ 2 / (lorentzFactor c u + 1) := by
  have hγ : 0 < lorentzFactor c u + 1 := by linarith [lorentzFactor_pos c u]
  have hsq : lorentzFactor c u ^ 2 - 1 = ‖u‖ ^ 2 / c ^ 2 := by
    rw [sq_lorentzFactor]
    ring
  rw [eq_div_iff (ne_of_gt hγ)]
  calc
    c ^ 2 * (lorentzFactor c u - 1) * (lorentzFactor c u + 1)
        = c ^ 2 * (lorentzFactor c u ^ 2 - 1) := by ring
    _ = c ^ 2 * (‖u‖ ^ 2 / c ^ 2) := by rw [hsq]
    _ = ‖u‖ ^ 2 := by field_simp [hc]

/-- Physical velocity $\mathbf{v} = \mathbf{u} / \gamma(\mathbf{u})$ associated with proper
velocity $\mathbf{u}$. -/
noncomputable def properToVel (c : ℝ) (u : Vec3) : Vec3 :=
  (lorentzFactor c u)⁻¹ • u

lemma properToVel_def (c : ℝ) (u : Vec3) :
    properToVel c u = (lorentzFactor c u)⁻¹ • u := by
  unfold properToVel; rfl

/-- Proper velocity $\mathbf{u} = \mathbf{v} / \sqrt{1 - \|\mathbf{v}\|^2 / c^2}$ associated
with subluminal velocity $\mathbf{v}$. -/
noncomputable def velToProper (c : ℝ) (v : Vec3) : Vec3 :=
  (Real.sqrt (1 - ‖v‖ ^ 2 / c ^ 2))⁻¹ • v

lemma velToProper_def (c : ℝ) (v : Vec3) :
    velToProper c v = (Real.sqrt (1 - ‖v‖ ^ 2 / c ^ 2))⁻¹ • v := by
  unfold velToProper; rfl

/-- The physical velocity $\mathbf{v} = \mathbf{u} / \gamma(\mathbf{u})$ has norm strictly
less than $c$ whenever $c > 0$. -/
lemma norm_properToVel_lt {c : ℝ} (hc : 0 < c) (u : Vec3) :
    ‖properToVel c u‖ < c := by
  rw [properToVel_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (lorentzFactor_pos c u))]
  rw [inv_mul_lt_iff₀ (lorentzFactor_pos c u)]
  have hsq : ‖u‖ ^ 2 < (lorentzFactor c u * c) ^ 2 := by
    rw [mul_pow, sq_lorentzFactor]
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hc)
    calc
      ‖u‖ ^ 2 < ‖u‖ ^ 2 + c ^ 2 := by linarith [sq_pos_of_pos hc]
      _ = (1 + ‖u‖ ^ 2 / c ^ 2) * c ^ 2 := by field_simp [hc2]; ring
  nlinarith [norm_nonneg u, lorentzFactor_pos c u, mul_pos (lorentzFactor_pos c u) hc]

/-- Round-trip identity `velToProper c (properToVel c u) = u` for all $c \in \mathbb{R}$. -/
lemma velToProper_properToVel (c : ℝ) (u : Vec3) :
    velToProper c (properToVel c u) = u := by
  have hγpos : 0 < lorentzFactor c u := lorentzFactor_pos c u
  have hγ2 : lorentzFactor c u ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hγpos)
  have hγsq := sq_lorentzFactor c u
  have h1 : 1 - ‖properToVel c u‖ ^ 2 / c ^ 2 = (lorentzFactor c u ^ 2)⁻¹ := by
    rw [properToVel_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hγpos)]
    have hnorm : ((lorentzFactor c u)⁻¹ * ‖u‖) ^ 2 / c ^ 2 =
        (‖u‖ ^ 2 / c ^ 2) / lorentzFactor c u ^ 2 := by ring
    rw [hnorm, show ‖u‖ ^ 2 / c ^ 2 = lorentzFactor c u ^ 2 - 1 by linarith]
    field_simp [hγ2]
    ring
  rw [velToProper_def, h1, Real.sqrt_inv, Real.sqrt_sq (le_of_lt hγpos), inv_inv,
    properToVel_def, smul_smul, mul_inv_cancel₀ (ne_of_gt hγpos), one_smul]

/-- Lorentz factor expressed in terms of physical velocity $\mathbf{v}$:
$\gamma(\mathrm{velToProper}(c, \mathbf{v})) = 1 / \sqrt{1 - \|\mathbf{v}\|^2 / c^2}$. -/
lemma lorentzFactor_velToProper {c : ℝ} (hc : 0 < c) {v : Vec3} (hv : ‖v‖ < c) :
    lorentzFactor c (velToProper c v) = (Real.sqrt (1 - ‖v‖ ^ 2 / c ^ 2))⁻¹ := by
  have hsub : 0 < 1 - ‖v‖ ^ 2 / c ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos hc)]
    nlinarith [norm_nonneg v]
  set s := Real.sqrt (1 - ‖v‖ ^ 2 / c ^ 2)
  have hspos : 0 < s := Real.sqrt_pos.mpr hsub
  have hssq : s ^ 2 = 1 - ‖v‖ ^ 2 / c ^ 2 := Real.sq_sqrt (le_of_lt hsub)
  have hsne : s ≠ 0 := ne_of_gt hspos
  rw [lorentzFactor_def, velToProper_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hspos)]
  have hrad : 1 + (s⁻¹ * ‖v‖) ^ 2 / c ^ 2 = (s⁻¹) ^ 2 := by
    have hv2 : ‖v‖ ^ 2 / c ^ 2 = 1 - s ^ 2 := by linarith
    calc
      1 + (s⁻¹ * ‖v‖) ^ 2 / c ^ 2 = 1 + (‖v‖ ^ 2 / c ^ 2) / s ^ 2 := by ring
      _ = 1 + (1 - s ^ 2) / s ^ 2 := by rw [hv2]
      _ = (s⁻¹) ^ 2 := by field_simp [hsne]; ring
  rw [hrad, Real.sqrt_sq (le_of_lt (inv_pos.mpr hspos))]

/-- Round-trip identity `properToVel c (velToProper c v) = v` for $c > 0$ and
$\|\mathbf{v}\| < c$. -/
lemma properToVel_velToProper {c : ℝ} (hc : 0 < c) {v : Vec3} (hv : ‖v‖ < c) :
    properToVel c (velToProper c v) = v := by
  have hsub : 0 < 1 - ‖v‖ ^ 2 / c ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos hc)]
    nlinarith [norm_nonneg v]
  have hsne : Real.sqrt (1 - ‖v‖ ^ 2 / c ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsub)
  rw [properToVel_def, lorentzFactor_velToProper hc hv, inv_inv, velToProper_def, smul_smul,
    mul_inv_cancel₀ hsne, one_smul]

/-- PIC current deposition onto mesh node $h$:
$\mathbf{j}_h = \frac{1}{|\mathbf{h}|} \sum_p w_p \mathbf{v}_p S(\mathbf{x}_p - \mathbf{x}_h)$. -/
noncomputable def depositCurrent {ι_p ι_h : Type*} [Fintype ι_p]
    (vol : ℝ) (w : ι_p → ℝ) (v : ι_p → Vec3) (x : ι_p → Vec3)
    (xg : ι_h → Vec3) (S : Vec3 → ℝ) (h : ι_h) : Vec3 :=
  vol⁻¹ • ∑ p : ι_p, (w p * S (x p - xg h)) • v p

lemma depositCurrent_def {ι_p ι_h : Type*} [Fintype ι_p]
    (vol : ℝ) (w : ι_p → ℝ) (v : ι_p → Vec3) (x : ι_p → Vec3)
    (xg : ι_h → Vec3) (S : Vec3 → ℝ) (h : ι_h) :
    depositCurrent vol w v x xg S h = vol⁻¹ • ∑ p : ι_p, (w p * S (x p - xg h)) • v p := by
  unfold depositCurrent; rfl

/-- PIC field interpolation from mesh nodes to particle position $\mathbf{x}_p$:
$\mathbf{F}(\mathbf{x}_p) = \sum_h \mathbf{F}_h S(\mathbf{x}_p - \mathbf{x}_h)$. -/
def interpField {ι_h : Type*} [Fintype ι_h]
    (F : ι_h → Vec3) (xg : ι_h → Vec3) (S : Vec3 → ℝ) (xp : Vec3) : Vec3 :=
  ∑ h : ι_h, S (xp - xg h) • F h

lemma interpField_def {ι_h : Type*} [Fintype ι_h]
    (F : ι_h → Vec3) (xg : ι_h → Vec3) (S : Vec3 → ℝ) (xp : Vec3) :
    interpField F xg S xp = ∑ h : ι_h, S (xp - xg h) • F h := by
  unfold interpField; rfl

/-- Fundamental PIC particle-to-field energy transfer identity: when current deposition and
electric field interpolation share the same shape function $S$ and $|\mathbf{h}| \ne 0$,
$\Delta t |\mathbf{h}| \sum_h \langle \mathbf{E}_h, \mathbf{j}_h \rangle =
\Delta t \sum_p w_p \langle \mathbf{v}_p, \mathbf{E}(\mathbf{x}_p) \rangle$. -/
theorem dt_vol_sum_inner_current_eq {ι_p ι_h : Type*} [Fintype ι_p] [Fintype ι_h]
    {dt vol : ℝ} (hvol : vol ≠ 0)
    (w : ι_p → ℝ) (v : ι_p → Vec3) (x : ι_p → Vec3)
    (E : ι_h → Vec3) (xg : ι_h → Vec3) (S : Vec3 → ℝ) :
    dt * vol * ∑ h : ι_h, ⟪E h, depositCurrent vol w v x xg S h⟫ =
      dt * ∑ p : ι_p, w p * ⟪v p, interpField E xg S (x p)⟫ := by
  simp only [depositCurrent_def, interpField_def, inner_smul_right, inner_sum]
  rw [← Finset.mul_sum]
  have hmul : dt * vol * (vol⁻¹ *
      ∑ h : ι_h, ∑ p : ι_p, w p * S (x p - xg h) * ⟪E h, v p⟫) =
      dt * ∑ h : ι_h, ∑ p : ι_p, w p * S (x p - xg h) * ⟪E h, v p⟫ := by
    calc
      dt * vol * (vol⁻¹ *
          ∑ h : ι_h, ∑ p : ι_p, w p * S (x p - xg h) * ⟪E h, v p⟫)
          = dt * (vol * vol⁻¹) *
              ∑ h : ι_h, ∑ p : ι_p, w p * S (x p - xg h) * ⟪E h, v p⟫ := by ring
      _ = dt * ∑ h : ι_h, ∑ p : ι_p, w p * S (x p - xg h) * ⟪E h, v p⟫ := by
          rw [mul_inv_cancel₀ hvol, mul_one]
  rw [hmul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [real_inner_comm]
  ring

/-- Discrete integration-by-parts property for a grid curl operator $\nabla_h \times$:
$\sum_h (\langle \mathbf{G}_h, \nabla_h \times \mathbf{F}_h \rangle -
\langle \mathbf{F}_h, \nabla_h \times \mathbf{G}_h \rangle) = 0$. -/
def HasDiscreteIBP {ι_h : Type*} [Fintype ι_h]
    (curl : (ι_h → Vec3) → (ι_h → Vec3)) : Prop :=
  ∀ F G : ι_h → Vec3, ∑ h : ι_h, (⟪G h, curl F h⟫ - ⟪F h, curl G h⟫) = 0

lemma hasDiscreteIBP_iff {ι_h : Type*} [Fintype ι_h]
    (curl : (ι_h → Vec3) → (ι_h → Vec3)) :
    HasDiscreteIBP curl ↔
      ∀ F G : ι_h → Vec3, ∑ h : ι_h, ⟪G h, curl F h⟫ = ∑ h : ι_h, ⟪F h, curl G h⟫ := by
  constructor
  · intro hIBP F G
    have h0 := hIBP F G
    rw [Finset.sum_sub_distrib, sub_eq_zero] at h0
    exact h0
  · intro heq F G
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact heq F G

/-- Discrete total energy for the non-relativistic Crank–Nicolson and PSATD PIC schemes. -/
noncomputable def classicalTotalEnergy {ι_p ι_h : Type*} [Fintype ι_p] [Fintype ι_h]
    (c vol : ℝ) (w : ι_p → ℝ) (v : ι_p → Vec3)
    (E B : ι_h → Vec3) : ℝ :=
  ∑ p : ι_p, (w p / 2) * ‖v p‖ ^ 2 +
    (vol / 2) * ∑ h : ι_h, (‖E h‖ ^ 2 + c ^ 2 * ‖B h‖ ^ 2)

lemma classicalTotalEnergy_def {ι_p ι_h : Type*} [Fintype ι_p] [Fintype ι_h]
    (c vol : ℝ) (w : ι_p → ℝ) (v : ι_p → Vec3) (E B : ι_h → Vec3) :
    classicalTotalEnergy c vol w v E B =
      ∑ p : ι_p, (w p / 2) * ‖v p‖ ^ 2 +
        (vol / 2) * ∑ h : ι_h, (‖E h‖ ^ 2 + c ^ 2 * ‖B h‖ ^ 2) := by
  unfold classicalTotalEnergy; rfl

/-- Discrete total energy for the non-relativistic FDTD PIC scheme using staggered
half-step magnetic fields $\mathbf{B}_h^{n-1/2}$ and $\mathbf{B}_h^{n+1/2}$. -/
noncomputable def classicalFdtdEnergy {ι_p ι_h : Type*} [Fintype ι_p] [Fintype ι_h]
    (c vol : ℝ) (w : ι_p → ℝ) (v : ι_p → Vec3)
    (E Bprev Bnext : ι_h → Vec3) : ℝ :=
  ∑ p : ι_p, (w p / 2) * ‖v p‖ ^ 2 +
    (vol / 2) * ∑ h : ι_h, (‖E h‖ ^ 2 + c ^ 2 * ⟪Bprev h, Bnext h⟫)

lemma classicalFdtdEnergy_def {ι_p ι_h : Type*} [Fintype ι_p] [Fintype ι_h]
    (c vol : ℝ) (w : ι_p → ℝ) (v : ι_p → Vec3) (E Bprev Bnext : ι_h → Vec3) :
    classicalFdtdEnergy c vol w v E Bprev Bnext =
      ∑ p : ι_p, (w p / 2) * ‖v p‖ ^ 2 +
        (vol / 2) * ∑ h : ι_h, (‖E h‖ ^ 2 + c ^ 2 * ⟪Bprev h, Bnext h⟫) := by
  unfold classicalFdtdEnergy; rfl

/-- Discrete total relativistic energy for the Crank–Nicolson and PSATD PIC schemes:
$\mathcal{E}^n = \sum_p w_p c^2 (\gamma(\mathbf{u}_p^n) - 1) +
\frac{|\mathbf{h}|}{2} \sum_h (\|\mathbf{E}_h^n\|^2 + c^2 \|\mathbf{B}_h^n\|^2)$. -/
noncomputable def relativisticTotalEnergy {ι_p ι_h : Type*} [Fintype ι_p] [Fintype ι_h]
    (c vol : ℝ) (w : ι_p → ℝ) (u : ι_p → Vec3)
    (E B : ι_h → Vec3) : ℝ :=
  ∑ p : ι_p, w p * c ^ 2 * (lorentzFactor c (u p) - 1) +
    (vol / 2) * ∑ h : ι_h, (‖E h‖ ^ 2 + c ^ 2 * ‖B h‖ ^ 2)

lemma relativisticTotalEnergy_def {ι_p ι_h : Type*} [Fintype ι_p] [Fintype ι_h]
    (c vol : ℝ) (w : ι_p → ℝ) (u : ι_p → Vec3) (E B : ι_h → Vec3) :
    relativisticTotalEnergy c vol w u E B =
      ∑ p : ι_p, w p * c ^ 2 * (lorentzFactor c (u p) - 1) +
        (vol / 2) * ∑ h : ι_h, (‖E h‖ ^ 2 + c ^ 2 * ‖B h‖ ^ 2) := by
  unfold relativisticTotalEnergy; rfl

/-- Discrete total relativistic energy for the FDTD PIC scheme with staggered magnetic field
potential energy $\frac{|\mathbf{h}|}{2} \sum_h (\|\mathbf{E}_h^n\|^2 +
c^2 \langle \mathbf{B}_h^{n-1/2}, \mathbf{B}_h^{n+1/2} \rangle)$. -/
noncomputable def relativisticFdtdEnergy {ι_p ι_h : Type*} [Fintype ι_p] [Fintype ι_h]
    (c vol : ℝ) (w : ι_p → ℝ) (u : ι_p → Vec3)
    (E Bprev Bnext : ι_h → Vec3) : ℝ :=
  ∑ p : ι_p, w p * c ^ 2 * (lorentzFactor c (u p) - 1) +
    (vol / 2) * ∑ h : ι_h, (‖E h‖ ^ 2 + c ^ 2 * ⟪Bprev h, Bnext h⟫)

lemma relativisticFdtdEnergy_def {ι_p ι_h : Type*} [Fintype ι_p] [Fintype ι_h]
    (c vol : ℝ) (w : ι_p → ℝ) (u : ι_p → Vec3) (E Bprev Bnext : ι_h → Vec3) :
    relativisticFdtdEnergy c vol w u E Bprev Bnext =
      ∑ p : ι_p, w p * c ^ 2 * (lorentzFactor c (u p) - 1) +
        (vol / 2) * ∑ h : ι_h, (‖E h‖ ^ 2 + c ^ 2 * ⟪Bprev h, Bnext h⟫) := by
  unfold relativisticFdtdEnergy; rfl

end

end Papers.arxiv_2605_18542
