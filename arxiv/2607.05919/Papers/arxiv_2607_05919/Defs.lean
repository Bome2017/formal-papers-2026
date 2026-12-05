/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Distribution
   solutions of a static dispersion Schrödinger equation", arXiv:2607.05919,
   https://arxiv.org/abs/2607.05919. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_05919/README.md.
-/

public import PaperLib.Analysis.PDE.CoulombEigenfunction.Resolvent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Core Definitions for `arXiv:2607.05919`

This module introduces the fundamental definitions shared across the formalization of
Tiantian Zhou and Yutian Lei, *"Distribution solutions of a static dispersion Schrödinger
equation"* (`arXiv:2607.05919`):

- `coulombKernel`: the modified Coulomb potential $\mathcal{K}_a(x) = (1 - e^{-|x|/a}) / |x|$
  on $\mathbb{R}^3$ (with $\mathcal{K}_a(0) = 1/a$), built on
  `CoulombEigenfunction.yukawaCoulombAux`.
- `IsIntegralSol`, `IsIntegralSolAE`, `IsIntegralSuperSol`, `IsIntegralSuperSolAE`:
  pointwise and almost-everywhere solutions and supersolutions of the Coulomb integral equation
  eq. (1.7).
- `IsScaledIntegralSolAE`: scaled equation $u = c \mathcal{K}_a * u^q$ (in particular
  $c = (4\pi)^{-1}$ for the repaired equivalence with eq. (1.5)).
- `IsAllenCahnSol`: solutions of the Allen–Cahn type integral equation eq. (1.15).
- `IsRadialDecreasingAbout`: radial symmetry and radial monotonicity about a center
  $x_0 \in \mathbb{R}^3$.

## Source correspondence

- Eq. (1.7) (`20236.tex:200-207`): `coulombKernel`, `IsIntegralSol`, `IsIntegralSolAE`.
- Remark 2.1 (`20236.tex:869-874`): `IsIntegralSuperSol`, `IsIntegralSuperSolAE`.
- Eq. (1.15) (`20236.tex:415-419`): `IsAllenCahnSol`.
- Theorem 1.5(ii) (`20236.tex:381-382`): `IsRadialDecreasingAbout`.

## Formalization notes

See `README.md#formalization-notes` for the missing `4π` factor in Theorems 1.1, 2.5, 5.1,
and Remark 2.1, and the missing prefactor in Theorem 3.2.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_05919

open MeasureTheory

/-! ### Modified Coulomb Potential -/

/-- The modified Coulomb potential $\mathcal{K}_a(x) = (1 - e^{-\|x\|/a}) / \|x\|$ on
$\mathbb{R}^3$ (extended continuously to $a^{-1}$ at $x = 0$), expressed via
`CoulombEigenfunction.yukawaCoulombAux`. -/
def coulombKernel (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  a⁻¹ * CoulombEigenfunction.yukawaCoulombAux (a⁻¹ * ‖x‖)

theorem coulombKernel_def (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    coulombKernel a x = a⁻¹ * CoulombEigenfunction.yukawaCoulombAux (a⁻¹ * ‖x‖) := by
  rw [coulombKernel]

@[simp]
theorem coulombKernel_zero (a : ℝ) : coulombKernel a 0 = a⁻¹ := by
  simp [coulombKernel_def]

theorem coulombKernel_eq_of_ne_zero {a : ℝ} (ha : 0 < a)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    coulombKernel a x = (1 - Real.exp (-‖x‖ / a)) / ‖x‖ := by
  have hs : 0 < a⁻¹ * ‖x‖ := mul_pos (inv_pos.mpr ha) (norm_pos_iff.mpr hx)
  rw [coulombKernel_def, CoulombEigenfunction.yukawaCoulombAux_eq_of_pos hs]
  have hnorm : ‖x‖ ≠ 0 := (norm_pos_iff.mpr hx).ne'
  rw [show -(a⁻¹ * ‖x‖) = -‖x‖ / a by ring]
  field_simp [ha.ne', hnorm]

@[simp]
theorem coulombKernel_neg (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    coulombKernel a (-x) = coulombKernel a x := by
  simp [coulombKernel_def]

@[simp]
theorem coulombKernel_map_linearIsometryEquiv (a : ℝ)
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    coulombKernel a (e x) = coulombKernel a x := by
  simp [coulombKernel_def]

theorem coulombKernel_sub_comm (a : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    coulombKernel a (x - y) = coulombKernel a (y - x) := by
  simp [coulombKernel_def, norm_sub_rev]

/-! ### Integral Equations (A1), Scaled (A1), and Allen–Cahn (A3) -/

/-- A function $u : \mathbb{R}^3 \to \mathbb{R}$ is a positive pointwise solution of the
modified Coulomb integral equation `\eqref{A1}` with parameter $a > 0$ and exponent $q > 0$ if
$u(x) > 0$ everywhere, $\mathcal{K}_a(x - \cdot) u^q \in L^1(\mathbb{R}^3)$ for every $x$, and
$u(x) = \int_{\mathbb{R}^3} \mathcal{K}_a(x - y) u(y)^q \, dy$ for all $x \in \mathbb{R}^3$. -/
def IsIntegralSol (a q : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  AEStronglyMeasurable u volume ∧ (∀ x, 0 < u x) ∧
    (∀ x, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume) ∧
    ∀ x, u x = ∫ y, coulombKernel a (x - y) * (u y) ^ q

theorem isIntegralSol_iff (a q : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsIntegralSol a q u ↔
      AEStronglyMeasurable u volume ∧ (∀ x, 0 < u x) ∧
        (∀ x, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume) ∧
        ∀ x, u x = ∫ y, coulombKernel a (x - y) * (u y) ^ q :=
  Iff.rfl

theorem IsIntegralSol.mk' {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hmeas : AEStronglyMeasurable u volume) (hpos : ∀ x, 0 < u x)
    (hint : ∀ x, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume)
    (heq : ∀ x, u x = ∫ y, coulombKernel a (x - y) * (u y) ^ q) :
    IsIntegralSol a q u :=
  ⟨hmeas, hpos, hint, heq⟩

theorem IsIntegralSol.aestronglyMeasurable {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsIntegralSol a q u) : AEStronglyMeasurable u volume := h.1

theorem IsIntegralSol.pos {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsIntegralSol a q u) (x : EuclideanSpace ℝ (Fin 3)) : 0 < u x := h.2.1 x

theorem IsIntegralSol.integrable {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsIntegralSol a q u) (x : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume := h.2.2.1 x

theorem IsIntegralSol.eq {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsIntegralSol a q u) (x : EuclideanSpace ℝ (Fin 3)) :
    u x = ∫ y, coulombKernel a (x - y) * (u y) ^ q := h.2.2.2 x

/-- Almost-everywhere positive solution of the modified Coulomb integral equation `\eqref{A1}`. -/
def IsIntegralSolAE (a q : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  AEStronglyMeasurable u volume ∧ (∀ᵐ x ∂volume, 0 < u x) ∧
    (∀ᵐ x ∂volume, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume) ∧
    ∀ᵐ x ∂volume, u x = ∫ y, coulombKernel a (x - y) * (u y) ^ q

theorem isIntegralSolAE_iff (a q : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsIntegralSolAE a q u ↔
      AEStronglyMeasurable u volume ∧ (∀ᵐ x ∂volume, 0 < u x) ∧
        (∀ᵐ x ∂volume, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume) ∧
        ∀ᵐ x ∂volume, u x = ∫ y, coulombKernel a (x - y) * (u y) ^ q :=
  Iff.rfl

theorem IsIntegralSolAE.mk' {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hmeas : AEStronglyMeasurable u volume) (hpos : ∀ᵐ x ∂volume, 0 < u x)
    (hint : ∀ᵐ x ∂volume, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume)
    (heq : ∀ᵐ x ∂volume, u x = ∫ y, coulombKernel a (x - y) * (u y) ^ q) :
    IsIntegralSolAE a q u :=
  ⟨hmeas, hpos, hint, heq⟩

theorem IsIntegralSolAE.aestronglyMeasurable {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsIntegralSolAE a q u) : AEStronglyMeasurable u volume := h.1

theorem IsIntegralSolAE.ae_pos {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsIntegralSolAE a q u) : ∀ᵐ x ∂volume, 0 < u x := h.2.1

theorem IsIntegralSolAE.ae_integrable {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsIntegralSolAE a q u) :
    ∀ᵐ x ∂volume, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume := h.2.2.1

theorem IsIntegralSolAE.ae_eq {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsIntegralSolAE a q u) :
    ∀ᵐ x ∂volume, u x = ∫ y, coulombKernel a (x - y) * (u y) ^ q := h.2.2.2

theorem IsIntegralSol.toAE {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsIntegralSol a q u) : IsIntegralSolAE a q u :=
  ⟨h.1, Filter.Eventually.of_forall h.2.1, Filter.Eventually.of_forall h.2.2.1,
    Filter.Eventually.of_forall h.2.2.2⟩

/-- Pointwise positive supersolution of `\eqref{A1}`: $u(x) > 0$ and
$u(x) \ge \int_{\mathbb{R}^3} \mathcal{K}_a(x - y) u(y)^q \, dy$ for all $x \in \mathbb{R}^3$,
with the integral finite at every point. -/
def IsIntegralSuperSol (a q : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  AEStronglyMeasurable u volume ∧ (∀ x, 0 < u x) ∧
    (∀ x, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume) ∧
    ∀ x, ∫ y, coulombKernel a (x - y) * (u y) ^ q ≤ u x

theorem isIntegralSuperSol_iff (a q : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsIntegralSuperSol a q u ↔
      AEStronglyMeasurable u volume ∧ (∀ x, 0 < u x) ∧
        (∀ x, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume) ∧
        ∀ x, ∫ y, coulombKernel a (x - y) * (u y) ^ q ≤ u x :=
  Iff.rfl

theorem IsIntegralSuperSol.mk' {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hmeas : AEStronglyMeasurable u volume) (hpos : ∀ x, 0 < u x)
    (hint : ∀ x, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume)
    (hle : ∀ x, ∫ y, coulombKernel a (x - y) * (u y) ^ q ≤ u x) :
    IsIntegralSuperSol a q u :=
  ⟨hmeas, hpos, hint, hle⟩

theorem IsIntegralSuperSol.aestronglyMeasurable {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsIntegralSuperSol a q u) : AEStronglyMeasurable u volume := h.1

theorem IsIntegralSuperSol.pos {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsIntegralSuperSol a q u) (x : EuclideanSpace ℝ (Fin 3)) : 0 < u x := h.2.1 x

theorem IsIntegralSuperSol.integrable {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsIntegralSuperSol a q u) (x : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume := h.2.2.1 x

theorem IsIntegralSuperSol.le {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsIntegralSuperSol a q u) (x : EuclideanSpace ℝ (Fin 3)) :
    ∫ y, coulombKernel a (x - y) * (u y) ^ q ≤ u x := h.2.2.2 x

/-- Almost-everywhere positive supersolution of `\eqref{A1}`, as deduced in Remark `\ref{rem2.2}`
from a positive distribution supersolution of `\eqref{A2}`. -/
def IsIntegralSuperSolAE (a q : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  AEStronglyMeasurable u volume ∧ (∀ᵐ x ∂volume, 0 < u x) ∧
    (∀ᵐ x ∂volume, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume) ∧
    ∀ᵐ x ∂volume, ∫ y, coulombKernel a (x - y) * (u y) ^ q ≤ u x

theorem isIntegralSuperSolAE_iff (a q : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsIntegralSuperSolAE a q u ↔
      AEStronglyMeasurable u volume ∧ (∀ᵐ x ∂volume, 0 < u x) ∧
        (∀ᵐ x ∂volume, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume) ∧
        ∀ᵐ x ∂volume, ∫ y, coulombKernel a (x - y) * (u y) ^ q ≤ u x :=
  Iff.rfl

theorem IsIntegralSuperSolAE.mk' {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hmeas : AEStronglyMeasurable u volume) (hpos : ∀ᵐ x ∂volume, 0 < u x)
    (hint : ∀ᵐ x ∂volume, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume)
    (hle : ∀ᵐ x ∂volume, ∫ y, coulombKernel a (x - y) * (u y) ^ q ≤ u x) :
    IsIntegralSuperSolAE a q u :=
  ⟨hmeas, hpos, hint, hle⟩

theorem IsIntegralSuperSolAE.aestronglyMeasurable {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsIntegralSuperSolAE a q u) : AEStronglyMeasurable u volume := h.1

theorem IsIntegralSuperSolAE.ae_pos {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsIntegralSuperSolAE a q u) : ∀ᵐ x ∂volume, 0 < u x := h.2.1

theorem IsIntegralSuperSolAE.ae_integrable {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsIntegralSuperSolAE a q u) :
    ∀ᵐ x ∂volume, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume := h.2.2.1

theorem IsIntegralSuperSolAE.ae_le {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsIntegralSuperSolAE a q u) :
    ∀ᵐ x ∂volume, ∫ y, coulombKernel a (x - y) * (u y) ^ q ≤ u x := h.2.2.2

theorem IsIntegralSuperSol.toAE {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsIntegralSuperSol a q u) : IsIntegralSuperSolAE a q u :=
  ⟨h.1, Filter.Eventually.of_forall h.2.1, Filter.Eventually.of_forall h.2.2.1,
    Filter.Eventually.of_forall h.2.2.2⟩

theorem IsIntegralSol.toSuperSol {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsIntegralSol a q u) : IsIntegralSuperSol a q u :=
  ⟨h.1, h.2.1, h.2.2.1, fun x ↦ (h.2.2.2 x).symm.le⟩

theorem IsIntegralSolAE.toSuperSolAE {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsIntegralSolAE a q u) : IsIntegralSuperSolAE a q u :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.mono fun _ hx ↦ hx.symm.le⟩

/-- Almost-everywhere positive solution of the scaled Coulomb integral equation
$u(x) = c \int_{\mathbb{R}^3} \mathcal{K}_a(x - y) u(y)^q \, dy$. When $c = (4\pi)^{-1}$, this is
the exact integral equivalent of the PDE `\eqref{A2}`. -/
def IsScaledIntegralSolAE (a c q : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  AEStronglyMeasurable u volume ∧ (∀ᵐ x ∂volume, 0 < u x) ∧
    (∀ᵐ x ∂volume, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume) ∧
    ∀ᵐ x ∂volume, u x = c * ∫ y, coulombKernel a (x - y) * (u y) ^ q

theorem isScaledIntegralSolAE_iff (a c q : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsScaledIntegralSolAE a c q u ↔
      AEStronglyMeasurable u volume ∧ (∀ᵐ x ∂volume, 0 < u x) ∧
        (∀ᵐ x ∂volume, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume) ∧
        ∀ᵐ x ∂volume, u x = c * ∫ y, coulombKernel a (x - y) * (u y) ^ q :=
  Iff.rfl

theorem IsScaledIntegralSolAE.mk' {a c q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hmeas : AEStronglyMeasurable u volume) (hpos : ∀ᵐ x ∂volume, 0 < u x)
    (hint : ∀ᵐ x ∂volume, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume)
    (heq : ∀ᵐ x ∂volume, u x = c * ∫ y, coulombKernel a (x - y) * (u y) ^ q) :
    IsScaledIntegralSolAE a c q u :=
  ⟨hmeas, hpos, hint, heq⟩

theorem IsScaledIntegralSolAE.aestronglyMeasurable {a c q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsScaledIntegralSolAE a c q u) : AEStronglyMeasurable u volume := h.1

theorem IsScaledIntegralSolAE.ae_pos {a c q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsScaledIntegralSolAE a c q u) : ∀ᵐ x ∂volume, 0 < u x := h.2.1

theorem IsScaledIntegralSolAE.ae_integrable {a c q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsScaledIntegralSolAE a c q u) :
    ∀ᵐ x ∂volume, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume := h.2.2.1

theorem IsScaledIntegralSolAE.ae_eq {a c q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsScaledIntegralSolAE a c q u) :
    ∀ᵐ x ∂volume, u x = c * ∫ y, coulombKernel a (x - y) * (u y) ^ q := h.2.2.2

/-- Solution of the Allen–Cahn type integral equation `\eqref{A3}`:
$u(x) = l + C_* \int_{\mathbb{R}^3} \mathcal{K}_a(x - y) u(y)^{q-1} (1 - u(y)^q) \, dy$. -/
def IsAllenCahnSol (a l cStar q : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  AEStronglyMeasurable u volume ∧
    (∀ x, Integrable (fun y ↦
      coulombKernel a (x - y) * ((u y) ^ (q - 1) * (1 - (u y) ^ q))) volume) ∧
    ∀ x, u x = l + cStar * ∫ y,
      coulombKernel a (x - y) * ((u y) ^ (q - 1) * (1 - (u y) ^ q))

theorem isAllenCahnSol_iff (a l cStar q : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsAllenCahnSol a l cStar q u ↔
      AEStronglyMeasurable u volume ∧
        (∀ x, Integrable (fun y ↦
          coulombKernel a (x - y) * ((u y) ^ (q - 1) * (1 - (u y) ^ q))) volume) ∧
        ∀ x, u x = l + cStar * ∫ y,
          coulombKernel a (x - y) * ((u y) ^ (q - 1) * (1 - (u y) ^ q)) :=
  Iff.rfl

theorem IsAllenCahnSol.mk' {a l cStar q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hmeas : AEStronglyMeasurable u volume)
    (hint : ∀ x, Integrable (fun y ↦
      coulombKernel a (x - y) * ((u y) ^ (q - 1) * (1 - (u y) ^ q))) volume)
    (heq : ∀ x, u x = l + cStar * ∫ y,
      coulombKernel a (x - y) * ((u y) ^ (q - 1) * (1 - (u y) ^ q))) :
    IsAllenCahnSol a l cStar q u :=
  ⟨hmeas, hint, heq⟩

theorem IsAllenCahnSol.aestronglyMeasurable {a l cStar q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsAllenCahnSol a l cStar q u) : AEStronglyMeasurable u volume := h.1

theorem IsAllenCahnSol.integrable {a l cStar q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsAllenCahnSol a l cStar q u) (x : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun y ↦
      coulombKernel a (x - y) * ((u y) ^ (q - 1) * (1 - (u y) ^ q))) volume := h.2.1 x

theorem IsAllenCahnSol.eq {a l cStar q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsAllenCahnSol a l cStar q u) (x : EuclideanSpace ℝ (Fin 3)) :
    u x = l + cStar * ∫ y,
      coulombKernel a (x - y) * ((u y) ^ (q - 1) * (1 - (u y) ^ q)) := h.2.2 x

/-! ### Radial Symmetry and Local Boundedness -/

/-- Radial symmetry and monotone decrease about a center $x_0 \in \mathbb{R}^3$:
there is an antitone radial profile $g : [0, \infty) \to \mathbb{R}$ such that
$u(x) = g(\|x - x_0\|)$ for all $x \in \mathbb{R}^3$. -/
def IsRadialDecreasingAbout (x₀ : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  (∀ x y, ‖x - x₀‖ = ‖y - x₀‖ → u x = u y) ∧
    ∀ x y, ‖x - x₀‖ ≤ ‖y - x₀‖ → u y ≤ u x

theorem isRadialDecreasingAbout_iff (x₀ : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsRadialDecreasingAbout x₀ u ↔
      (∀ x y, ‖x - x₀‖ = ‖y - x₀‖ → u x = u y) ∧
        ∀ x y, ‖x - x₀‖ ≤ ‖y - x₀‖ → u y ≤ u x :=
  Iff.rfl

theorem IsRadialDecreasingAbout.mk' {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrad : ∀ x y, ‖x - x₀‖ = ‖y - x₀‖ → u x = u y)
    (hant : ∀ x y, ‖x - x₀‖ ≤ ‖y - x₀‖ → u y ≤ u x) :
    IsRadialDecreasingAbout x₀ u :=
  ⟨hrad, hant⟩

theorem IsRadialDecreasingAbout.radial {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (h : IsRadialDecreasingAbout x₀ u)
    {x y : EuclideanSpace ℝ (Fin 3)} (hxy : ‖x - x₀‖ = ‖y - x₀‖) : u x = u y :=
  h.1 x y hxy

theorem IsRadialDecreasingAbout.antitone {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (h : IsRadialDecreasingAbout x₀ u)
    {x y : EuclideanSpace ℝ (Fin 3)} (hxy : ‖x - x₀‖ ≤ ‖y - x₀‖) : u y ≤ u x :=
  h.2 x y hxy

/-- Local $L^\infty$-boundedness on $\mathbb{R}^3$: for every $R > 0$, $|u|$ is bounded
almost everywhere on the closed ball $\overline{B_R(0)}$. -/
def LocallyBoundedAE (u : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ M : ℝ, ∀ᵐ x ∂volume, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R →
    ‖u x‖ ≤ M

theorem locallyBoundedAE_iff (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    LocallyBoundedAE u ↔
      ∀ R : ℝ, 0 < R → ∃ M : ℝ,
        ∀ᵐ x ∂volume, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R → ‖u x‖ ≤ M :=
  Iff.rfl

theorem LocallyBoundedAE.mk' {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : ∀ R : ℝ, 0 < R → ∃ M : ℝ,
      ∀ᵐ x ∂volume, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R → ‖u x‖ ≤ M) :
    LocallyBoundedAE u := h

theorem LocallyBoundedAE.bound {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : LocallyBoundedAE u) {R : ℝ} (hR : 0 < R) :
    ∃ M : ℝ, ∀ᵐ x ∂volume, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R → ‖u x‖ ≤ M :=
  h R hR

end Papers.arxiv_2607_05919

end
