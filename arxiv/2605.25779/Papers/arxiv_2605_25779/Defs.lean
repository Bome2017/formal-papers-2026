module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Nasyrov, "Distortion of the triangular
   ratio metric under Moebius transformations", arXiv:2605.25779,
   https://arxiv.org/abs/2605.25779. Original paper copyright (c) 2026 S. Nasyrov, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HyperbolicDomain.Principle
public import PaperLib.Geometry.Metric.TriangularRatio
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Connected.Basic

/-!
# Definitions and Basic API for Möbius Distortion of the Triangular Ratio Metric

Core definitions and foundational API for the formalization of S. Nasyrov,
*Distortion of the triangular ratio metric under Moebius transformations* (`arXiv:2605.25779`).
All declarations reside inside `namespace Papers.arxiv_2605_25779` on canonical `Mathlib` and
`PaperLib` carriers (`Metric.ball`, `Metric.triangularRatio`, `Complex.domainHyperbolicDist`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_25779.moebiusDisk`: the unit-disk Möbius automorphism
  $f(z) = (z + a)/(1 + a z)$ (`\eqref{moeb}`) and its biholomorphism, boundary, inverse, and
  boundary-angle API.
- `Papers.arxiv_2605_25779.supportingHalfPlane`: the rotated supporting half-plane
  $\mathbb{H}_\vartheta = \{z \in \mathbb{C} : \mathrm{Re}(1 - e^{-i\vartheta} z) > 0\}$.
- `Papers.arxiv_2605_25779.IsSupportingHalfPlaneAt`,
  `Papers.arxiv_2605_25779.IsSupportingHalfPlane`: supporting open half-planes of planar domains.
- `Papers.arxiv_2605_25779.focalRadius`,
  `Papers.arxiv_2605_25779.maximalFocalEllipse`,
  `Papers.arxiv_2605_25779.IsFocalEllipseContact`,
  `Papers.arxiv_2605_25779.inwardNormalFocalEllipse`: the maximal inscribed focal ellipse $G$
  with foci $u, v$ in a planar domain $D$, its contact points $w \in \partial G \cap \partial D$,
  and its inward normal direction at $w$.

## Source correspondence

Corresponds to the introductory definitions (`\eqref{moeb}`) and Section 1 definitions
(`s-metric_under_moebius_transform_arx1.tex`, lines 64–159, `arXiv:2605.25779`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_25779

open Metric Set Topology
open scoped ComplexConjugate RealInnerProductSpace

/-! ### Unit-Disk Möbius Automorphisms -/

section MoebiusDisk

/-- The Möbius automorphism $f(z) = (z + a)/(1 + z a)$ of the open unit disk
(`s-metric_under_moebius_transform_arx1.tex`, `\eqref{moeb}`). -/
noncomputable def moebiusDisk (a : ℝ) (z : ℂ) : ℂ :=
  (z + (a : ℂ)) / (1 + z * (a : ℂ))

/-- Definitional unfolding of `moebiusDisk`. -/
theorem moebiusDisk_def (a : ℝ) (z : ℂ) :
    moebiusDisk a z = (z + (a : ℂ)) / (1 + z * (a : ℂ)) := by
  unfold moebiusDisk
  rfl

@[simp]
theorem moebiusDisk_zero_param (z : ℂ) : moebiusDisk 0 z = z := by
  simp [moebiusDisk_def]

@[simp]
theorem moebiusDisk_zero (a : ℝ) : moebiusDisk a 0 = (a : ℂ) := by
  simp [moebiusDisk_def]

/-- For $|a| < 1$ and $|z| \le 1$, the denominator $1 + z a$ is nonzero. -/
theorem moebiusDisk_denom_ne_zero {a : ℝ} (ha : |a| < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (1 : ℂ) + z * (a : ℂ) ≠ 0 := by
  intro h
  have hnorm : ‖z * (a : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [norm_nonneg z, abs_nonneg a]
  have hneg : z * (a : ℂ) = -1 := eq_neg_of_add_eq_zero_right h
  rw [hneg, norm_neg, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

/-- Exact radial identity for `moebiusDisk`:
$1 - |f(z)|^2 = (1 - a^2)(1 - |z|^2) / |1 + z a|^2$. -/
theorem one_sub_norm_moebiusDisk_sq {a : ℝ} {z : ℂ} (hden : (1 : ℂ) + z * (a : ℂ) ≠ 0) :
    1 - ‖moebiusDisk a z‖ ^ 2 =
      (1 - a ^ 2) * (1 - ‖z‖ ^ 2) / ‖(1 : ℂ) + z * (a : ℂ)‖ ^ 2 := by
  rw [moebiusDisk_def, norm_div, div_pow]
  have hpos : 0 < ‖(1 : ℂ) + z * (a : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden)
  have hnum : ‖(1 : ℂ) + z * (a : ℂ)‖ ^ 2 - ‖z + (a : ℂ)‖ ^ 2 =
      (1 - a ^ 2) * (1 - ‖z‖ ^ 2) := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im,
      zero_add, add_zero]
    ring
  field_simp [hpos.ne']
  linarith

/-- For $|a| < 1$, `moebiusDisk a` maps the open unit disk into itself. -/
theorem moebiusDisk_mem_ball {a : ℝ} (ha : |a| < 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    moebiusDisk a z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢
  have hden := moebiusDisk_denom_ne_zero ha hz.le
  have hid := one_sub_norm_moebiusDisk_sq hden
  have ha2 : 0 < 1 - a ^ 2 := by nlinarith [sq_abs a, abs_nonneg a]
  have hz2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hden2 : 0 < ‖(1 : ℂ) + z * (a : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden)
  have hpos : 0 < 1 - ‖moebiusDisk a z‖ ^ 2 := by
    rw [hid]
    positivity
  nlinarith [norm_nonneg (moebiusDisk a z)]

/-- For $|a| < 1$, `moebiusDisk a` maps the unit circle into itself. -/
theorem moebiusDisk_mem_sphere {a : ℝ} (ha : |a| < 1) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    moebiusDisk a z ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm] at hz ⊢
  have hden := moebiusDisk_denom_ne_zero ha hz.le
  have hid := one_sub_norm_moebiusDisk_sq hden
  rw [hz, one_pow, sub_self, mul_zero, zero_div] at hid
  nlinarith [norm_nonneg (moebiusDisk a z)]

/-- Left inverse identity: `moebiusDisk (-a) (moebiusDisk a z) = z` on the closed unit disk. -/
theorem moebiusDisk_neg_comp {a : ℝ} (ha : |a| < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    moebiusDisk (-a) (moebiusDisk a z) = z := by
  have hden : (1 : ℂ) + z * (a : ℂ) ≠ 0 := moebiusDisk_denom_ne_zero ha hz
  have ha1 : (1 : ℂ) - (a : ℂ) ^ 2 ≠ 0 := by
    have hpos : 0 < 1 - a ^ 2 := by nlinarith [sq_abs a, abs_nonneg a]
    exact_mod_cast hpos.ne'
  rw [moebiusDisk_def, moebiusDisk_def]
  push_cast
  have h1 : (z + (a : ℂ)) / (1 + z * (a : ℂ)) + -(a : ℂ) =
      z * (1 - (a : ℂ) ^ 2) / (1 + z * (a : ℂ)) := by
    field_simp [hden]
    ring
  have h2 : (1 : ℂ) + (z + (a : ℂ)) / (1 + z * (a : ℂ)) * -(a : ℂ) =
      (1 - (a : ℂ) ^ 2) / (1 + z * (a : ℂ)) := by
    field_simp [hden]
    ring
  rw [h1, h2]
  field_simp [hden, ha1]

/-- Right inverse identity: `moebiusDisk a (moebiusDisk (-a) z) = z` on the closed unit disk. -/
theorem moebiusDisk_comp_neg {a : ℝ} (ha : |a| < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    moebiusDisk a (moebiusDisk (-a) z) = z := by
  have ha' : |-a| < 1 := by simpa [abs_neg] using ha
  simpa using moebiusDisk_neg_comp ha' hz

/-- Negation symmetry: `moebiusDisk (-a) z = -moebiusDisk a (-z)`. -/
theorem moebiusDisk_neg_arg (a : ℝ) (z : ℂ) : moebiusDisk (-a) z = -moebiusDisk a (-z) := by
  rw [moebiusDisk_def, moebiusDisk_def]
  push_cast
  have h1 : z + -(a : ℂ) = -(-z + (a : ℂ)) := by ring
  have h2 : (1 : ℂ) + z * -(a : ℂ) = 1 + -z * (a : ℂ) := by ring
  rw [h1, h2, neg_div]

/-- For $|a| < 1$, `moebiusDisk a` is a bijection of the open unit disk onto itself. -/
theorem bijOn_moebiusDisk_ball {a : ℝ} (ha : |a| < 1) :
    BijOn (moebiusDisk a) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  have ha' : |-a| < 1 := by simpa [abs_neg] using ha
  refine ⟨fun z hz ↦ moebiusDisk_mem_ball ha hz, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun w hw ↦ ?_⟩
  · have h1 := moebiusDisk_neg_comp ha (mem_ball_zero_iff.mp hz₁).le
    have h2 := moebiusDisk_neg_comp ha (mem_ball_zero_iff.mp hz₂).le
    rw [← h1, ← h2, heq]
  · refine ⟨moebiusDisk (-a) w, moebiusDisk_mem_ball ha' hw, ?_⟩
    exact moebiusDisk_comp_neg ha (mem_ball_zero_iff.mp hw).le

/-- For $|a| < 1$, `moebiusDisk a` is holomorphic on the open unit disk. -/
theorem differentiableOn_moebiusDisk_ball {a : ℝ} (ha : |a| < 1) :
    DifferentiableOn ℂ (moebiusDisk a) (ball (0 : ℂ) 1) := by
  have heq : moebiusDisk a = fun z ↦ (z + (a : ℂ)) / (1 + z * (a : ℂ)) := by
    funext z
    exact moebiusDisk_def a z
  rw [heq]
  refine DifferentiableOn.div
    (DifferentiableOn.add differentiableOn_id (differentiableOn_const _))
    (DifferentiableOn.add (differentiableOn_const _)
      (DifferentiableOn.mul differentiableOn_id (differentiableOn_const _))) ?_
  intro z hz
  exact moebiusDisk_denom_ne_zero ha (mem_ball_zero_iff.mp hz).le

/-- Exact cosine formula for the preimage boundary angle $e^{i\theta} = f^{-1}(e^{i\phi})$:
$\cos \theta = ((1 + a^2)\cos\phi - 2a) / (1 + a^2 - 2a\cos\phi)$. -/
theorem cos_eq_of_exp_eq_moebiusDisk_neg {a : ℝ} (ha : |a| < 1) {θ φ : ℝ}
    (h : Complex.exp (Complex.I * θ) = moebiusDisk (-a) (Complex.exp (Complex.I * φ))) :
    Real.cos θ = ((1 + a ^ 2) * Real.cos φ - 2 * a) / (1 + a ^ 2 - 2 * a * Real.cos φ) := by
  have hexp_norm : ‖Complex.exp (Complex.I * φ)‖ = 1 := Complex.norm_exp_I_mul_ofReal φ
  have hden : (1 : ℂ) - Complex.exp (Complex.I * φ) * (a : ℂ) ≠ 0 := by
    have h' := moebiusDisk_denom_ne_zero (a := -a) (by simpa [abs_neg] using ha) hexp_norm.le
    simpa [mul_neg, sub_eq_add_neg] using h'
  have hcosθ : Real.cos θ = (Complex.exp (Complex.I * θ)).re := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  have hcosφ : Real.cos φ = (Complex.exp (Complex.I * φ)).re := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  have hsinφ : Real.sin φ = (Complex.exp (Complex.I * φ)).im := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_im]
  rw [hcosθ, h, moebiusDisk_def]
  push_cast
  have hrew :
      (Complex.exp (Complex.I * φ) + -(a : ℂ)) / (1 + Complex.exp (Complex.I * φ) * -(a : ℂ)) =
        (Complex.exp (Complex.I * φ) - (a : ℂ)) / (1 - Complex.exp (Complex.I * φ) * (a : ℂ)) := by
    ring
  rw [hrew, Complex.div_re]
  have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hnormSq : Complex.normSq (1 - Complex.exp (Complex.I * φ) * (a : ℂ)) =
      1 + a ^ 2 - 2 * a * Real.cos φ := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
      zero_sub, ← hcosφ, ← hsinφ]
    nlinarith [hcs]
  rw [hnormSq]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
    zero_sub, zero_add, ← hcosφ, ← hsinφ]
  have hnum : (Real.cos φ - a) * (1 - Real.cos φ * a) +
      Real.sin φ * -(Real.sin φ * a) =
      (1 + a ^ 2) * Real.cos φ - 2 * a := by
    linear_combination -a * hcs
  rw [← add_div, hnum]

/-- Every boundary point $e^{i\phi}$ of the unit disk has a boundary preimage $e^{i\theta}$
satisfying $f(e^{i\theta}) = e^{i\phi}$ and the exact cosine relation. -/
theorem exists_angle_moebiusDisk_exp {a : ℝ} (ha : |a| < 1) (φ : ℝ) :
    ∃ θ : ℝ,
      moebiusDisk a (Complex.exp (Complex.I * θ)) = Complex.exp (Complex.I * φ) ∧
      Complex.exp (Complex.I * θ) = moebiusDisk (-a) (Complex.exp (Complex.I * φ)) ∧
      Real.cos θ = ((1 + a ^ 2) * Real.cos φ - 2 * a) / (1 + a ^ 2 - 2 * a * Real.cos φ) := by
  have ha' : |-a| < 1 := by simpa [abs_neg] using ha
  have hφ_sp : Complex.exp (Complex.I * φ) ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact Complex.norm_exp_I_mul_ofReal φ
  set w : ℂ := moebiusDisk (-a) (Complex.exp (Complex.I * φ))
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp (moebiusDisk_mem_sphere ha' hφ_sp)
  refine ⟨Complex.arg w, ?_, ?_, ?_⟩
  · have hexp : Complex.exp (Complex.I * (Complex.arg w : ℂ)) = w := by
      have h1 := Complex.norm_mul_exp_arg_mul_I w
      rw [hw_norm, Complex.ofReal_one, one_mul, mul_comm] at h1
      exact h1
    rw [hexp]
    exact moebiusDisk_comp_neg ha (mem_sphere_zero_iff_norm.mp hφ_sp).le
  · have h1 := Complex.norm_mul_exp_arg_mul_I w
    rw [hw_norm, Complex.ofReal_one, one_mul, mul_comm] at h1
    exact h1
  · apply cos_eq_of_exp_eq_moebiusDisk_neg ha
    have h1 := Complex.norm_mul_exp_arg_mul_I w
    rw [hw_norm, Complex.ofReal_one, one_mul, mul_comm] at h1
    exact h1

end MoebiusDisk

/-! ### Rotated and General Supporting Half-Planes -/

section SupportingHalfPlanes

/-- The rotated supporting half-plane
$\mathbb{H}_\vartheta = \{z \in \mathbb{C} \mid \mathrm{Re}(1 - e^{-i\vartheta} z) > 0\}$
of the open unit disk at $e^{i\vartheta}$ (`s-metric_under_moebius_transform_arx1.tex`,
Theorem `\ref{supp1}`). -/
def supportingHalfPlane (θ : ℝ) : Set ℂ :=
  {z : ℂ | 0 < (1 - Complex.exp (-Complex.I * θ) * z).re}

/-- Definitional unfolding of `supportingHalfPlane`. -/
theorem supportingHalfPlane_def (θ : ℝ) :
    supportingHalfPlane θ = {z : ℂ | 0 < (1 - Complex.exp (-Complex.I * θ) * z).re} := by
  unfold supportingHalfPlane
  rfl

@[simp]
theorem mem_supportingHalfPlane_iff (θ : ℝ) (z : ℂ) :
    z ∈ supportingHalfPlane θ ↔ 0 < (1 - Complex.exp (-Complex.I * θ) * z).re := by
  rw [supportingHalfPlane_def]
  rfl

/-- Each rotated supporting half-plane $\mathbb{H}_\vartheta$ is a hyperbolic domain. -/
theorem isHyperbolicDomain_supportingHalfPlane (θ : ℝ) :
    Complex.IsHyperbolicDomain (supportingHalfPlane θ) := by
  rw [supportingHalfPlane_def]
  exact Complex.isHyperbolicDomain_rotatedHalfPlane θ

/-- Each rotated supporting half-plane $\mathbb{H}_\vartheta$ is open. -/
theorem isOpen_supportingHalfPlane (θ : ℝ) : IsOpen (supportingHalfPlane θ) :=
  (isHyperbolicDomain_supportingHalfPlane θ).isOpen

/-- The open unit disk is contained in every rotated supporting half-plane $\mathbb{H}_\vartheta$.
-/
theorem ball_subset_supportingHalfPlane (θ : ℝ) : ball (0 : ℂ) 1 ⊆ supportingHalfPlane θ := by
  intro z hz
  rw [mem_supportingHalfPlane_iff]
  rw [mem_ball_zero_iff] at hz
  have hexp : ‖Complex.exp (-Complex.I * θ)‖ = 1 := by
    have h1 : (-Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1]
    exact Complex.norm_exp_ofReal_mul_I (-θ)
  have hre : (Complex.exp (-Complex.I * θ) * z).re < 1 := by
    calc (Complex.exp (-Complex.I * θ) * z).re
        ≤ ‖Complex.exp (-Complex.I * θ) * z‖ := Complex.re_le_norm _
      _ = ‖Complex.exp (-Complex.I * θ)‖ * ‖z‖ := norm_mul _ _
      _ = ‖z‖ := by rw [hexp, one_mul]
      _ < 1 := hz
  simp only [Complex.sub_re, Complex.one_re]
  linarith

/-- Closed-form hyperbolic tangent formula on `supportingHalfPlane θ`. -/
theorem tanh_half_domainHyperbolicDist_supportingHalfPlane (θ : ℝ) {u v : ℂ}
    (hu : u ∈ supportingHalfPlane θ) (hv : v ∈ supportingHalfPlane θ) :
    Real.tanh ((Complex.domainHyperbolicDist (supportingHalfPlane θ) u v).toReal / 2) =
      ‖u - v‖ /
        ‖2 - Complex.exp (-Complex.I * θ) * u - Complex.exp (Complex.I * θ) * conj v‖ := by
  rw [supportingHalfPlane_def]
  exact Complex.tanh_half_domainHyperbolicDist_rotatedHalfPlane θ
    ((mem_supportingHalfPlane_iff θ u).mp hu) ((mem_supportingHalfPlane_iff θ v).mp hv)

/-- Closed-form triangular ratio formula on `supportingHalfPlane θ`. -/
theorem triangularRatio_supportingHalfPlane (θ : ℝ) {u v : ℂ}
    (hu : u ∈ supportingHalfPlane θ) (hv : v ∈ supportingHalfPlane θ) :
    Metric.triangularRatio (supportingHalfPlane θ) u v =
      ‖u - v‖ /
        ‖2 - Complex.exp (-Complex.I * θ) * u - Complex.exp (Complex.I * θ) * conj v‖ := by
  rw [supportingHalfPlane_def]
  exact Metric.triangularRatio_rotatedHalfPlane θ
    ((mem_supportingHalfPlane_iff θ u).mp hu) ((mem_supportingHalfPlane_iff θ v).mp hv)

/-- An open half-plane $H \subseteq \mathbb{C}$ is a *supporting half-plane of $D$ at $w$* if
$w \in \partial D$, $D \subseteq H$, and
$H = \{z \in \mathbb{C} \mid \mathrm{Re}((z - w)\bar{\nu}) > 0\}$ for some nonzero inward normal
$\nu \in \mathbb{C}$. -/
def IsSupportingHalfPlaneAt (D H : Set ℂ) (w : ℂ) : Prop :=
  w ∈ frontier D ∧ D ⊆ H ∧
    ∃ ν : ℂ, ν ≠ 0 ∧ H = {z : ℂ | 0 < ((z - w) * conj ν).re}

/-- Definitional unfolding of `IsSupportingHalfPlaneAt`. -/
theorem isSupportingHalfPlaneAt_def (D H : Set ℂ) (w : ℂ) :
    IsSupportingHalfPlaneAt D H w =
      (w ∈ frontier D ∧ D ⊆ H ∧
        ∃ ν : ℂ, ν ≠ 0 ∧ H = {z : ℂ | 0 < ((z - w) * conj ν).re}) := by
  unfold IsSupportingHalfPlaneAt
  rfl

/-- An open half-plane $H \subseteq \mathbb{C}$ is a *supporting half-plane of $D$* if it supports
$D$ at some boundary point $w \in \partial D$. -/
def IsSupportingHalfPlane (D H : Set ℂ) : Prop :=
  ∃ w : ℂ, IsSupportingHalfPlaneAt D H w

/-- Definitional unfolding of `IsSupportingHalfPlane`. -/
theorem isSupportingHalfPlane_def (D H : Set ℂ) :
    IsSupportingHalfPlane D H = ∃ w : ℂ, IsSupportingHalfPlaneAt D H w := by
  unfold IsSupportingHalfPlane
  rfl

theorem IsSupportingHalfPlaneAt.isSupportingHalfPlane {D H : Set ℂ} {w : ℂ}
    (h : IsSupportingHalfPlaneAt D H w) : IsSupportingHalfPlane D H := by
  rw [isSupportingHalfPlane_def]
  exact ⟨w, h⟩

theorem IsSupportingHalfPlaneAt.subset {D H : Set ℂ} {w : ℂ}
    (h : IsSupportingHalfPlaneAt D H w) : D ⊆ H := by
  rw [isSupportingHalfPlaneAt_def] at h
  exact h.2.1

theorem IsSupportingHalfPlane.subset {D H : Set ℂ} (h : IsSupportingHalfPlane D H) : D ⊆ H := by
  rw [isSupportingHalfPlane_def] at h
  obtain ⟨_, hw⟩ := h
  exact hw.subset

/-- Every supporting half-plane is a planar hyperbolic domain. -/
theorem IsSupportingHalfPlane.isHyperbolicDomain {D H : Set ℂ}
    (h : IsSupportingHalfPlane D H) : Complex.IsHyperbolicDomain H := by
  rw [isSupportingHalfPlane_def] at h
  obtain ⟨w, hw⟩ := h
  rw [isSupportingHalfPlaneAt_def] at hw
  obtain ⟨-, -, ν, hν, rfl⟩ := hw
  have hH_eq : {z : ℂ | 0 < ((z - w) * conj ν).re} =
      {z : ℂ | 0 < (conj ν * z + (-w * conj ν)).re} := by
    ext z
    change 0 < ((z - w) * conj ν).re ↔ 0 < (conj ν * z + (-w * conj ν)).re
    have h1 : (z - w) * conj ν = conj ν * z + (-w * conj ν) := by ring
    rw [h1]
  rw [hH_eq]
  exact Complex.isHyperbolicDomain_halfPlane ((map_ne_zero (starRingEnd ℂ)).mpr hν)

theorem IsSupportingHalfPlane.isOpen {D H : Set ℂ} (h : IsSupportingHalfPlane D H) : IsOpen H :=
  h.isHyperbolicDomain.isOpen

/-- The rotated half-plane $\mathbb{H}_\vartheta$ is a supporting half-plane of the open unit disk
at $e^{i\vartheta}$. -/
theorem supportingHalfPlane_isSupportingHalfPlaneAt (θ : ℝ) :
    IsSupportingHalfPlaneAt (ball (0 : ℂ) 1) (supportingHalfPlane θ)
      (Complex.exp (Complex.I * θ)) := by
  rw [isSupportingHalfPlaneAt_def]
  refine ⟨?_, ball_subset_supportingHalfPlane θ, -Complex.exp (Complex.I * θ),
    neg_ne_zero.mpr (Complex.exp_ne_zero _), ?_⟩
  · rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm]
    exact Complex.norm_exp_I_mul_ofReal θ
  · rw [supportingHalfPlane_def]
    ext z
    change 0 < (1 - Complex.exp (-Complex.I * θ) * z).re ↔
      0 < ((z - Complex.exp (Complex.I * θ)) * conj (-Complex.exp (Complex.I * θ))).re
    have hconj : conj (Complex.exp (Complex.I * θ)) = Complex.exp (-Complex.I * θ) := by
      rw [← Complex.exp_conj]
      simp
    have hmul : Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ) = 1 := by
      rw [← Complex.exp_add]
      simp
    have hid : (z - Complex.exp (Complex.I * θ)) * conj (-Complex.exp (Complex.I * θ)) =
        1 - Complex.exp (-Complex.I * θ) * z := by
      rw [map_neg, hconj]
      calc (z - Complex.exp (Complex.I * θ)) * -Complex.exp (-Complex.I * θ)
          = Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ) -
              Complex.exp (-Complex.I * θ) * z := by ring
        _ = 1 - Complex.exp (-Complex.I * θ) * z := by rw [hmul]
    rw [hid]

end SupportingHalfPlanes

/-! ### Maximal Inscribed Focal Ellipses and Contact Points -/

section FocalEllipse

/-- The focal radius $m = \inf_{w \in \partial D} (|u - w| + |w - v|)$ of the maximal ellipse
with foci $u, v$ inscribed in $D \subseteq \mathbb{C}$. -/
noncomputable def focalRadius (D : Set ℂ) (u v : ℂ) : ℝ :=
  sInf ((fun w : ℂ ↦ ‖u - w‖ + ‖w - v‖) '' frontier D)

/-- Definitional unfolding of `focalRadius`. -/
theorem focalRadius_def (D : Set ℂ) (u v : ℂ) :
    focalRadius D u v = sInf ((fun w : ℂ ↦ ‖u - w‖ + ‖w - v‖) '' frontier D) := by
  unfold focalRadius
  rfl

/-- The open maximal focal ellipse $G = \{z \in \mathbb{C} \mid |z - u| + |z - v| < m\}$ with
foci $u, v$ inscribed in $D \subseteq \mathbb{C}$. -/
def maximalFocalEllipse (D : Set ℂ) (u v : ℂ) : Set ℂ :=
  {z : ℂ | ‖z - u‖ + ‖z - v‖ < focalRadius D u v}

/-- Definitional unfolding of `maximalFocalEllipse`. -/
theorem maximalFocalEllipse_def (D : Set ℂ) (u v : ℂ) :
    maximalFocalEllipse D u v = {z : ℂ | ‖z - u‖ + ‖z - v‖ < focalRadius D u v} := by
  unfold maximalFocalEllipse
  rfl

@[simp]
theorem mem_maximalFocalEllipse_iff (D : Set ℂ) (u v z : ℂ) :
    z ∈ maximalFocalEllipse D u v ↔ ‖z - u‖ + ‖z - v‖ < focalRadius D u v := by
  rw [maximalFocalEllipse_def]
  rfl

/-- A boundary point $w \in \mathbb{C}$ is a *contact point* of the maximal inscribed focal
ellipse $G$ of $D$ with foci $u, v$ if $w \in \partial G \cap \partial D$. -/
def IsFocalEllipseContact (D : Set ℂ) (u v w : ℂ) : Prop :=
  w ∈ frontier (maximalFocalEllipse D u v) ∩ frontier D

/-- Definitional unfolding of `IsFocalEllipseContact`. -/
theorem isFocalEllipseContact_def (D : Set ℂ) (u v w : ℂ) :
    IsFocalEllipseContact D u v w = (w ∈ frontier (maximalFocalEllipse D u v) ∩ frontier D) := by
  unfold IsFocalEllipseContact
  rfl

/-- The inward normal direction $(u - w)/|u - w| + (v - w)/|v - w|$ to the focal ellipse with foci
$u, v$ at a boundary point $w$. -/
noncomputable def inwardNormalFocalEllipse (u v w : ℂ) : ℂ :=
  (u - w) / (‖u - w‖ : ℂ) + (v - w) / (‖v - w‖ : ℂ)

/-- Definitional unfolding of `inwardNormalFocalEllipse`. -/
theorem inwardNormalFocalEllipse_def (u v w : ℂ) :
    inwardNormalFocalEllipse u v w = (u - w) / (‖u - w‖ : ℂ) + (v - w) / (‖v - w‖ : ℂ) := by
  unfold inwardNormalFocalEllipse
  rfl

/-- The maximal focal ellipse is open in $\mathbb{C}$. -/
theorem isOpen_maximalFocalEllipse (D : Set ℂ) (u v : ℂ) : IsOpen (maximalFocalEllipse D u v) := by
  rw [maximalFocalEllipse_def]
  exact isOpen_lt
    ((continuous_id.sub continuous_const).norm.add (continuous_id.sub continuous_const).norm)
    continuous_const

/-- The maximal focal ellipse is convex in $\mathbb{C}$. -/
theorem convex_maximalFocalEllipse (D : Set ℂ) (u v : ℂ) :
    Convex ℝ (maximalFocalEllipse D u v) := by
  intro x hx y hy a b ha hb hab
  rw [mem_maximalFocalEllipse_iff] at hx hy ⊢
  have hu : a • x + b • y - u = a • (x - u) + b • (y - u) := by
    rw [smul_sub, smul_sub]
    have h1 : a • u + b • u = u := by rw [← add_smul, hab, one_smul]
    calc a • x + b • y - u = a • x + b • y - (a • u + b • u) := by rw [h1]
      _ = a • x - a • u + (b • y - b • u) := by abel
  have hv : a • x + b • y - v = a • (x - v) + b • (y - v) := by
    rw [smul_sub, smul_sub]
    have h1 : a • v + b • v = v := by rw [← add_smul, hab, one_smul]
    calc a • x + b • y - v = a • x + b • y - (a • v + b • v) := by rw [h1]
      _ = a • x - a • v + (b • y - b • v) := by abel
  have h1 : ‖a • x + b • y - u‖ ≤ a * ‖x - u‖ + b * ‖y - u‖ := by
    rw [hu]
    calc ‖a • (x - u) + b • (y - u)‖ ≤ ‖a • (x - u)‖ + ‖b • (y - u)‖ := norm_add_le _ _
      _ = a * ‖x - u‖ + b * ‖y - u‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h2 : ‖a • x + b • y - v‖ ≤ a * ‖x - v‖ + b * ‖y - v‖ := by
    rw [hv]
    calc ‖a • (x - v) + b • (y - v)‖ ≤ ‖a • (x - v)‖ + ‖b • (y - v)‖ := norm_add_le _ _
      _ = a * ‖x - v‖ + b * ‖y - v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    linarith
  · have hlt1 : a * (‖x - u‖ + ‖x - v‖) < a * focalRadius D u v :=
      mul_lt_mul_of_pos_left hx ha_pos
    have hle2 : b * (‖y - u‖ + ‖y - v‖) ≤ b * focalRadius D u v :=
      mul_le_mul_of_nonneg_left hy.le hb
    have hsum : a * focalRadius D u v + b * focalRadius D u v = focalRadius D u v := by
      rw [← add_mul, hab, one_mul]
    linarith

/-- In an open convex domain $D \subseteq \mathbb{C}$ with nonempty boundary, any $u, v \in D$
satisfy $|u - v| < \mathrm{focalRadius}(D, u, v)$. -/
theorem norm_sub_lt_focalRadius {D : Set ℂ} (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hbd : (frontier D).Nonempty) {u v : ℂ} (hu : u ∈ D) (hv : v ∈ D) :
    ‖u - v‖ < focalRadius D u v := by
  obtain ⟨w, hw_fr, hw_inf, -, -⟩ := Metric.exists_mem_frontier_triangularRatio_eq hDo hbd hu
  have hfr_eq : focalRadius D u v = ‖u - w‖ + ‖w - v‖ := by
    rw [focalRadius_def]
    simpa [dist_eq_norm] using hw_inf.symm
  rw [hfr_eq]
  have hle : ‖u - v‖ ≤ ‖u - w‖ + ‖w - v‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (u - w) (w - v)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hw_not_D : w ∉ D := fun h ↦ hw_fr.2 (hDo.interior_eq.symm ▸ h)
  have hwu_ne : u - w ≠ 0 := sub_ne_zero.mpr fun h ↦ hw_not_D (h ▸ hu)
  have hwv_ne : w - v ≠ 0 := sub_ne_zero.mpr fun h ↦ hw_not_D (h.symm ▸ hv)
  have huw_pos : 0 < ‖u - w‖ := norm_pos_iff.mpr hwu_ne
  have hwv_pos : 0 < ‖w - v‖ := norm_pos_iff.mpr hwv_ne
  have hsame : ∃ c : ℝ, 0 < c ∧ c • (u - w) = w - v := by
    have hsq : ‖(u - w) + (w - v)‖ ^ 2 = (‖u - w‖ + ‖w - v‖) ^ 2 := by
      rw [sub_add_sub_cancel, heq]
    rw [norm_add_sq_real] at hsq
    have hinner_eq : ⟪u - w, w - v⟫ = ‖u - w‖ * ‖w - v‖ := by linarith
    have hdiff_sq : ‖‖w - v‖ • (u - w) - ‖u - w‖ • (w - v)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hwv_pos.le,
        Real.norm_of_nonneg huw_pos.le, inner_smul_left, inner_smul_right, hinner_eq]
      simp only [conj_trivial]
      ring
    have hzero : ‖w - v‖ • (u - w) - ‖u - w‖ • (w - v) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
    refine ⟨‖w - v‖ / ‖u - w‖, div_pos hwv_pos huw_pos, ?_⟩
    have h1 : ‖w - v‖ • (u - w) = ‖u - w‖ • (w - v) := sub_eq_zero.mp hzero
    calc (‖w - v‖ / ‖u - w‖) • (u - w)
        = ‖u - w‖⁻¹ • (‖w - v‖ • (u - w)) := by rw [div_eq_inv_mul, mul_smul]
      _ = ‖u - w‖⁻¹ • (‖u - w‖ • (w - v)) := by rw [h1]
      _ = w - v := by rw [smul_smul, inv_mul_cancel₀ huw_pos.ne', one_smul]
  obtain ⟨c, hc_pos, hc_eq⟩ := hsame
  have hc1_pos : 0 < 1 + c := by linarith
  have hw_comb : w = (c / (1 + c)) • u + (1 / (1 + c)) • v := by
    have h1 : (1 + c) • w = c • u + v := by
      have h2 : c • u - c • w = w - v := by simpa [smul_sub] using hc_eq
      rw [add_smul, one_smul]
      calc w + c • w = (w - v) + c • w + v := by abel
        _ = (c • u - c • w) + c • w + v := by rw [← h2]
        _ = c • u + v := by abel
    calc w = (1 + c)⁻¹ • ((1 + c) • w) := by rw [smul_smul, inv_mul_cancel₀ hc1_pos.ne', one_smul]
      _ = (1 + c)⁻¹ • (c • u + v) := by rw [h1]
      _ = (c / (1 + c)) • u + (1 / (1 + c)) • v := by
        rw [smul_add, smul_smul, div_eq_inv_mul, one_div]
  have hw_in_D : w ∈ D := by
    rw [hw_comb]
    refine hDc hu hv (div_nonneg hc_pos.le hc1_pos.le) (div_nonneg zero_le_one hc1_pos.le) ?_
    field_simp [hc1_pos.ne']
    ring
  exact hw_not_D hw_in_D

/-- In an open convex domain $D \subseteq \mathbb{C}$ with nonempty boundary, the maximal focal
ellipse with foci $u, v \in D$ is contained in $D$. -/
theorem maximalFocalEllipse_subset {D : Set ℂ} (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hbd : (frontier D).Nonempty) {u v : ℂ} (hu : u ∈ D) (hv : v ∈ D) :
    maximalFocalEllipse D u v ⊆ D := by
  have hu_mem : u ∈ maximalFocalEllipse D u v := by
    rw [mem_maximalFocalEllipse_iff, sub_self, norm_zero, zero_add]
    exact norm_sub_lt_focalRadius hDo hDc hbd hu hv
  have hconn : IsConnected (maximalFocalEllipse D u v) :=
    (convex_maximalFocalEllipse D u v).isConnected ⟨u, hu_mem⟩
  have hdisj : Disjoint (maximalFocalEllipse D u v) (frontier D) := by
    rw [Set.disjoint_left]
    intro z hz hfr
    rw [mem_maximalFocalEllipse_iff] at hz
    have hle : focalRadius D u v ≤ ‖u - z‖ + ‖z - v‖ := by
      rw [focalRadius_def]
      refine csInf_le ⟨0, ?_⟩ ⟨z, hfr, rfl⟩
      rintro _ ⟨w, -, rfl⟩
      positivity
    rw [norm_sub_rev u z] at hle
    linarith
  have hsub_union : maximalFocalEllipse D u v ⊆ D ∪ (closure D)ᶜ := by
    intro z hz
    by_cases hD : z ∈ D
    · exact Or.inl hD
    · right
      intro hcl
      have hfr : z ∈ frontier D := ⟨hcl, by rwa [hDo.interior_eq]⟩
      exact Set.disjoint_left.mp hdisj hz hfr
  have hdisj_sides : Disjoint D (closure D)ᶜ :=
    Set.disjoint_left.mpr fun z hz hcl ↦ hcl (subset_closure hz)
  rcases hconn.isPreconnected.subset_or_subset hDo isClosed_closure.isOpen_compl
      hdisj_sides hsub_union with hsub | hsub
  · exact hsub
  · exfalso
    have hcl : u ∈ (closure D)ᶜ := hsub hu_mem
    exact hcl (subset_closure hu)

/-- For an open convex domain $D$ with nonempty boundary and $u, v \in D$, the frontier of the
maximal focal ellipse $G$ is the level set
$\{z \mid |z - u| + |z - v| = \mathrm{focalRadius}(D, u, v)\}$. -/
theorem frontier_maximalFocalEllipse_eq {D : Set ℂ} (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hbd : (frontier D).Nonempty) {u v : ℂ} (hu : u ∈ D) (hv : v ∈ D) :
    frontier (maximalFocalEllipse D u v) = {z : ℂ | ‖z - u‖ + ‖z - v‖ = focalRadius D u v} := by
  set m : ℝ := focalRadius D u v
  have hm_gt : ‖u - v‖ < m := norm_sub_lt_focalRadius hDo hDc hbd hu hv
  have hcont : Continuous fun z : ℂ ↦ ‖z - u‖ + ‖z - v‖ :=
    (continuous_id.sub continuous_const).norm.add (continuous_id.sub continuous_const).norm
  have hclosed : IsClosed {z : ℂ | ‖z - u‖ + ‖z - v‖ ≤ m} := isClosed_le hcont continuous_const
  ext z
  constructor
  · rintro ⟨hcl, hnotint⟩
    rw [(isOpen_maximalFocalEllipse D u v).interior_eq, mem_maximalFocalEllipse_iff] at hnotint
    have hsub_le : maximalFocalEllipse D u v ⊆ {y : ℂ | ‖y - u‖ + ‖y - v‖ ≤ m} := fun y hy ↦
      le_of_lt ((mem_maximalFocalEllipse_iff D u v y).mp hy)
    have hle : ‖z - u‖ + ‖z - v‖ ≤ m := closure_minimal hsub_le hclosed hcl
    have hge : m ≤ ‖z - u‖ + ‖z - v‖ := le_of_not_gt hnotint
    exact le_antisymm hle hge
  · intro hz
    have hz_eq : ‖z - u‖ + ‖z - v‖ = m := hz
    refine ⟨?_, ?_⟩
    · set c : ℂ := ((1 / 2 : ℝ) : ℂ) * (u + v)
      have hc_val : ‖c - u‖ + ‖c - v‖ = ‖u - v‖ := by
        have h1 : c - u = ((1 / 2 : ℝ) : ℂ) * (v - u) := by simp only [c]; push_cast; ring
        have h2 : c - v = ((1 / 2 : ℝ) : ℂ) * (u - v) := by simp only [c]; push_cast; ring
        rw [h1, h2, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
          norm_sub_rev v u]
        ring
      have hlim : Filter.Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) • z +
          (1 / ((n : ℝ) + 2)) • c) Filter.atTop (nhds z) := by
        have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (nhds (0 : ℝ)) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
        have ha : Filter.Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) • z)
            Filter.atTop (nhds z) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).smul_const z
        have hb : Filter.Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 2)) • c)
            Filter.atTop (nhds 0) := by
          simpa using h1.smul_const c
        simpa using ha.add hb
      refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
      rw [mem_maximalFocalEllipse_iff]
      set t : ℝ := 1 / ((n : ℝ) + 2)
      have ht_pos : 0 < t := by positivity
      have ht_lt : t < 1 := by
        dsimp [t]
        rw [div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
        linarith
      have hcomb_u : (1 - t) • z + t • c - u = (1 - t) • (z - u) + t • (c - u) := by
        simp only [Complex.real_smul]; push_cast; ring
      have hcomb_v : (1 - t) • z + t • c - v = (1 - t) • (z - v) + t • (c - v) := by
        simp only [Complex.real_smul]; push_cast; ring
      have hnu : ‖(1 - t) • z + t • c - u‖ ≤ (1 - t) * ‖z - u‖ + t * ‖c - u‖ := by
        rw [hcomb_u]
        calc ‖(1 - t) • (z - u) + t • (c - u)‖
            ≤ ‖(1 - t) • (z - u)‖ + ‖t • (c - u)‖ := norm_add_le _ _
          _ = (1 - t) * ‖z - u‖ + t * ‖c - u‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
              Real.norm_of_nonneg ht_pos.le]
      have hnv : ‖(1 - t) • z + t • c - v‖ ≤ (1 - t) * ‖z - v‖ + t * ‖c - v‖ := by
        rw [hcomb_v]
        calc ‖(1 - t) • (z - v) + t • (c - v)‖
            ≤ ‖(1 - t) • (z - v)‖ + ‖t • (c - v)‖ := norm_add_le _ _
          _ = (1 - t) * ‖z - v‖ + t * ‖c - v‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
              Real.norm_of_nonneg ht_pos.le]
      change ‖(1 - t) • z + t • c - u‖ + ‖(1 - t) • z + t • c - v‖ < m
      nlinarith [hz_eq, hc_val, hm_gt]
    · rw [(isOpen_maximalFocalEllipse D u v).interior_eq, mem_maximalFocalEllipse_iff]
      exact not_lt_of_ge (le_of_eq hz_eq.symm)

/-- Contact characterization: in an open convex domain $D$ with nonempty boundary and $u, v \in D$,
$w$ is a focal ellipse contact point iff $w \in \partial D$ and
$|u - w| + |w - v| = \mathrm{focalRadius}(D, u, v)$. -/
theorem isFocalEllipseContact_iff {D : Set ℂ} (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hbd : (frontier D).Nonempty) {u v w : ℂ} (hu : u ∈ D) (hv : v ∈ D) :
    IsFocalEllipseContact D u v w ↔ w ∈ frontier D ∧ ‖u - w‖ + ‖w - v‖ = focalRadius D u v := by
  rw [isFocalEllipseContact_def, frontier_maximalFocalEllipse_eq hDo hDc hbd hu hv]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rw [norm_sub_rev u w]
    exact h1
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    change ‖w - u‖ + ‖w - v‖ = focalRadius D u v
    rw [norm_sub_rev w u]
    exact h2

/-- Every open convex domain $D \subseteq \mathbb{C}$ with nonempty boundary admits at least one
contact point $w \in \partial G \cap \partial D$ for any $u, v \in D$. -/
theorem exists_isFocalEllipseContact {D : Set ℂ} (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hbd : (frontier D).Nonempty) {u v : ℂ} (hu : u ∈ D) (hv : v ∈ D) :
    ∃ w : ℂ, IsFocalEllipseContact D u v w := by
  obtain ⟨w, hw_fr, hw_inf, -, -⟩ := Metric.exists_mem_frontier_triangularRatio_eq hDo hbd hu
  refine ⟨w, (isFocalEllipseContact_iff hDo hDc hbd hu hv).mpr ⟨hw_fr, ?_⟩⟩
  rw [focalRadius_def]
  simpa [dist_eq_norm] using hw_inf

/-- On the open unit disk, the focal radius of any two points $u, v \in \mathbb{U}$ is at most $2$.
-/
theorem focalRadius_ball_le_two {u v : ℂ} (hu : u ∈ ball (0 : ℂ) 1) (hv : v ∈ ball (0 : ℂ) 1) :
    focalRadius (ball (0 : ℂ) 1) u v ≤ 2 := by
  rw [mem_ball_zero_iff] at hu hv
  have hfr : frontier (ball (0 : ℂ) 1) = sphere (0 : ℂ) 1 := frontier_ball 0 one_ne_zero
  have hle_of_sphere : ∀ w ∈ sphere (0 : ℂ) 1,
      focalRadius (ball (0 : ℂ) 1) u v ≤ ‖u - w‖ + ‖w - v‖ := fun w hw ↦ by
    rw [focalRadius_def, hfr]
    refine csInf_le ⟨0, ?_⟩ ⟨w, hw, rfl⟩
    rintro _ ⟨z, -, rfl⟩
    positivity
  have hkey : ∀ a b : ℂ, ‖a‖ < 1 → ‖b‖ < 1 → ‖b‖ ≤ ‖a‖ →
      ∃ w ∈ sphere (0 : ℂ) 1, ‖a - w‖ + ‖w - b‖ ≤ 2 := by
    intro a b ha hb hba
    by_cases ha0 : a = 0
    · have hb0 : b = 0 := norm_le_zero_iff.mp (by simpa [ha0] using hba)
      refine ⟨1, by simp, ?_⟩
      simp only [ha0, hb0, zero_sub, sub_zero, norm_neg, norm_one]
      norm_num
    · set w : ℂ := a / (‖a‖ : ℂ)
      have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      have hw_norm : ‖w‖ = 1 := by
        simp only [w, norm_div, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
        exact div_self ha_pos.ne'
      refine ⟨w, mem_sphere_zero_iff_norm.mpr hw_norm, ?_⟩
      have haw : ‖a - w‖ = 1 - ‖a‖ := by
        have hrew : a - w = ((‖a‖ - 1 : ℝ) : ℂ) * w := by
          have haC : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
          simp only [w]
          push_cast
          field_simp [haC]
        rw [hrew, norm_mul, hw_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (by linarith)]
        ring
      have hwb : ‖w - b‖ ≤ 1 + ‖b‖ := by
        calc ‖w - b‖ ≤ ‖w‖ + ‖b‖ := norm_sub_le w b
          _ = 1 + ‖b‖ := by rw [hw_norm]
      linarith
  rcases le_total ‖v‖ ‖u‖ with hvu | huv
  · obtain ⟨w, hw, hle⟩ := hkey u v hu hv hvu
    exact (hle_of_sphere w hw).trans hle
  · obtain ⟨w, hw, hle⟩ := hkey v u hv hu huv
    have hsym : ‖u - w‖ + ‖w - v‖ = ‖v - w‖ + ‖w - u‖ := by
      rw [norm_sub_rev u w, norm_sub_rev w v, add_comm]
    exact (hle_of_sphere w hw).trans (hsym ▸ hle)

/-- For an open convex domain $D \subseteq \mathbb{C}$, $u, v \in D$, and $w \in \partial D$, the
inward normal direction $(u - w)/|u - w| + (v - w)/|v - w|$ is nonzero. -/
theorem inwardNormalFocalEllipse_ne_zero {D : Set ℂ} (hDo : IsOpen D) (hDc : Convex ℝ D)
    {u v w : ℂ} (hu : u ∈ D) (hv : v ∈ D) (hw : w ∈ frontier D) :
    inwardNormalFocalEllipse u v w ≠ 0 := by
  intro hzero
  rw [inwardNormalFocalEllipse_def] at hzero
  have hw_not_D : w ∉ D := fun h ↦ hw.2 (hDo.interior_eq.symm ▸ h)
  have huw_ne : u - w ≠ 0 := sub_ne_zero.mpr fun h ↦ hw_not_D (h ▸ hu)
  have hvw_ne : v - w ≠ 0 := sub_ne_zero.mpr fun h ↦ hw_not_D (h ▸ hv)
  have huw_pos : 0 < ‖u - w‖ := norm_pos_iff.mpr huw_ne
  have hvw_pos : 0 < ‖v - w‖ := norm_pos_iff.mpr hvw_ne
  have huwC : (‖u - w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr huw_pos.ne'
  have hvwC : (‖v - w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvw_pos.ne'
  have hlin : (‖v - w‖ : ℂ) * (u - w) + (‖u - w‖ : ℂ) * (v - w) = 0 := by
    have hmul := congrArg (fun z ↦ (‖u - w‖ : ℂ) * (‖v - w‖ : ℂ) * z) hzero
    simp only [mul_zero, mul_add] at hmul
    have h1 : (‖u - w‖ : ℂ) * (‖v - w‖ : ℂ) * ((u - w) / (‖u - w‖ : ℂ)) =
        (‖v - w‖ : ℂ) * (u - w) := by field_simp [huwC]
    have h2 : (‖u - w‖ : ℂ) * (‖v - w‖ : ℂ) * ((v - w) / (‖v - w‖ : ℂ)) =
        (‖u - w‖ : ℂ) * (v - w) := by field_simp [hvwC]
    rw [h1, h2] at hmul
    exact hmul
  have hsum_pos : 0 < ‖u - w‖ + ‖v - w‖ := by positivity
  have hsumC : (‖u - w‖ : ℂ) + (‖v - w‖ : ℂ) ≠ 0 := by exact_mod_cast hsum_pos.ne'
  have hw_eq : w = (‖v - w‖ / (‖u - w‖ + ‖v - w‖)) • u +
      (‖u - w‖ / (‖u - w‖ + ‖v - w‖)) • v := by
    have h1 : ((‖u - w‖ : ℂ) + (‖v - w‖ : ℂ)) * w =
        (‖v - w‖ : ℂ) * u + (‖u - w‖ : ℂ) * v := by
      linear_combination -hlin
    simp only [Complex.real_smul]
    push_cast
    field_simp [hsumC]
    linear_combination h1
  have hw_in_D : w ∈ D := by
    rw [hw_eq]
    refine hDc hu hv (div_nonneg hvw_pos.le hsum_pos.le) (div_nonneg huw_pos.le hsum_pos.le) ?_
    field_simp [hsum_pos.ne']
    ring
  exact hw_not_D hw_in_D

end FocalEllipse

end Papers.arxiv_2605_25779
