module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weinan Wang, "A note on relativistic
   kinetic Schauder estimates", arXiv:2608.03126 (2026-08-04),
   https://arxiv.org/abs/2608.03126. Original paper copyright (c) 2026 Weinan Wang, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearKineticDecoupling.VelocityDispersion
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Relativistic Momentum-Velocity Diffeomorphism, Cylinders, and Hölder Spaces

This module formalizes the geometric, Hölder-space, and coefficient foundations from Section 2
of Weinan Wang's *A note on relativistic kinetic Schauder estimates*:

1. **Relativistic diffeomorphism** $\Phi, \Psi$ between $\mathbb{R}^3$ and $B_1 \subseteq
   \mathbb{R}^3$: reusing `MeasureTheory.lorentzFactor` and `MeasureTheory.relativisticVelocity`
   for $\langle p \rangle = \sqrt{1 + |p|^2}$ and $\Phi(p) = p / \langle p \rangle$, defining the
   inverse $\Psi(v) = v / \sqrt{1 - |v|^2}$ (`relMomentum`), proving smoothness (`ContDiff ℝ ⊤`
   and `ContDiffOn ℝ ⊤`), and proving the global non-expansiveness bound
   $\|D\Phi(p)\| \le 1$ and $\|\Phi(p) - \Phi(p')\| \le \|p - p'\|$.
2. **Kinetic cylinders**: $\mathcal{Q}_r = (-r^2, 0] \times B_{r^3} \times B_r$
   (`kineticCylinder`), with membership characterization, monotonicity, nonemptiness, and
   boundedness.
3. **Directional $L^\infty$ and Hölder seminorms and norms**: cylinder $L^\infty$, momentum
   Hölder $[h]_{C_p^\alpha(Q)}$, and spatial Hölder $[h]_{C_x^\beta(Q)}$ seminorms, together
   with momentum-ball norms/seminorms for coefficients and $C^1$-to-$C^\beta$ finiteness under
   the Frobenius norm on $3 \times 3$ matrices.
4. **Smooth elliptic coefficients**: the outer product $u \otimes v$ (`outerProd`) and the
   conjugation coefficients $A(p) = \langle p \rangle^2 (\mathrm{Id} + p \otimes p)^2$ (`coeffA`)
   and $B(p) = (3\langle p \rangle^4 + 2\langle p \rangle^2) p$ (`coeffB`), with smoothness,
   symmetry, Loewner ellipticity bounds on momentum balls (in particular $\mathrm{Id} \le A(p)
   \le 8\mathrm{Id}$ on $B_1$), and finiteness of momentum-ball Hölder and $L^\infty$ norms.

## Main declarations

* `Papers.arxiv_2608_03126.relMomentum`,
  `Papers.arxiv_2608_03126.relMomentum_relativisticVelocity`,
  `Papers.arxiv_2608_03126.relativisticVelocity_relMomentum`
* `Papers.arxiv_2608_03126.contDiff_lorentzFactor`,
  `Papers.arxiv_2608_03126.contDiff_relativisticVelocity`,
  `Papers.arxiv_2608_03126.contDiffOn_relMomentum`
* `Papers.arxiv_2608_03126.norm_fderiv_relativisticVelocity_apply_le`,
  `Papers.arxiv_2608_03126.norm_fderiv_relativisticVelocity_le_one`,
  `Papers.arxiv_2608_03126.norm_relativisticVelocity_sub_le`
* `Papers.arxiv_2608_03126.kineticCylinder`,
  `Papers.arxiv_2608_03126.mem_kineticCylinder_iff`,
  `Papers.arxiv_2608_03126.kineticCylinder_mono`,
  `Papers.arxiv_2608_03126.zero_mem_kineticCylinder`,
  `Papers.arxiv_2608_03126.nonempty_kineticCylinder`,
  `Papers.arxiv_2608_03126.isBounded_kineticCylinder`
* `Papers.arxiv_2608_03126.cylinderLinfENorm`, `Papers.arxiv_2608_03126.cylinderLinfNorm`,
  `Papers.arxiv_2608_03126.momentumHolderESeminorm`,
  `Papers.arxiv_2608_03126.momentumHolderSeminorm`,
  `Papers.arxiv_2608_03126.momentumHolderNorm`,
  `Papers.arxiv_2608_03126.spatialHolderESeminorm`,
  `Papers.arxiv_2608_03126.spatialHolderSeminorm`,
  `Papers.arxiv_2608_03126.momentumBallLinfENorm`,
  `Papers.arxiv_2608_03126.momentumBallLinfNorm`,
  `Papers.arxiv_2608_03126.momentumBallHolderESeminorm`,
  `Papers.arxiv_2608_03126.momentumBallHolderSeminorm`,
  `Papers.arxiv_2608_03126.momentumBallHolderNorm`,
  `Papers.arxiv_2608_03126.momentumBallHolderESeminorm_lt_top_of_lipschitzOn`,
  `Papers.arxiv_2608_03126.momentumBallHolderESeminorm_lt_top_of_contDiff`
* `Papers.arxiv_2608_03126.outerProd`, `Papers.arxiv_2608_03126.coeffA`,
  `Papers.arxiv_2608_03126.coeffB`, `Papers.arxiv_2608_03126.contDiff_outerProd`,
  `Papers.arxiv_2608_03126.contDiff_coeffA`, `Papers.arxiv_2608_03126.contDiff_coeffB`,
  `Papers.arxiv_2608_03126.coeffA_isSymm`, `Papers.arxiv_2608_03126.coeffA_isHermitian`,
  `Papers.arxiv_2608_03126.coeffA_loewner_bounds_ball`,
  `Papers.arxiv_2608_03126.coeffA_loewner_bounds_unit_ball`,
  `Papers.arxiv_2608_03126.momentumBallHolderESeminorm_coeffA_lt_top`,
  `Papers.arxiv_2608_03126.momentumBallLinfENorm_coeffA_lt_top`,
  `Papers.arxiv_2608_03126.momentumBallHolderESeminorm_coeffB_lt_top`,
  `Papers.arxiv_2608_03126.momentumBallLinfENorm_coeffB_lt_top`

## Source correspondence

Corresponds to `0803.tex` (`arXiv:2608.03126`):

* `\label{sec:conjugation}` (lines 73–92): `MeasureTheory.lorentzFactor`,
  `MeasureTheory.relativisticVelocity`, `relMomentum`, `kineticCylinder`, and the directional
  $L^\infty$ and Hölder seminorms and norms.
* `\label{eq:AB-def}` (lines 93–101): `outerProd`, `coeffA`, `coeffB`, smoothness, Loewner
  ellipticity bounds (`coeffA_loewner_bounds_ball`, `coeffA_loewner_bounds_unit_ball`), and
  momentum-ball finiteness.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_03126

open scoped ENNReal RealInnerProductSpace

/-! ### Section 1: Relativistic Diffeomorphism between $\mathbb{R}^3$ and $B_1$ -/

section RelativisticDiffeomorphism

/-- Inverse relativistic momentum map $\Psi(v) = v / \sqrt{1 - \|v\|^2}$ on $\mathbb{R}^3$,
matching `MeasureTheory.relativisticVelocityEquivBall.symm`. -/
def relMomentum (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt (1 - ‖v‖ ^ 2))⁻¹ • v

/-- Definitional equality for `relMomentum`. -/
theorem relMomentum_def (v : EuclideanSpace ℝ (Fin 3)) :
    relMomentum v = (Real.sqrt (1 - ‖v‖ ^ 2))⁻¹ • v := rfl

/-- Left inverse identity $\Psi(\Phi(p)) = p$ on $\mathbb{R}^3$. -/
@[simp, grind =]
theorem relMomentum_relativisticVelocity (p : EuclideanSpace ℝ (Fin 3)) :
    relMomentum (MeasureTheory.relativisticVelocity p) = p :=
  MeasureTheory.leftInverse_relativisticVelocity p

/-- Right inverse identity $\Phi(\Psi(v)) = v$ on the open unit velocity ball $\|v\| < 1$. -/
@[simp]
theorem relativisticVelocity_relMomentum {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ < 1) :
    MeasureTheory.relativisticVelocity (relMomentum v) = v :=
  congrArg Subtype.val
    (MeasureTheory.relativisticVelocityEquivBall.right_inv ⟨v, by simpa using hv⟩)

/-- Smoothness (`ContDiff ℝ ⊤`) of the Lorentz factor $\langle p \rangle = \sqrt{1 + \|p\|^2}$. -/
theorem contDiff_lorentzFactor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContDiff ℝ ⊤ (MeasureTheory.lorentzFactor (E := E)) := by
  have hfun : (MeasureTheory.lorentzFactor : E → ℝ) = fun p ↦ (1 + ‖p‖ ^ 2) ^ (1 / 2 : ℝ) :=
    funext fun p ↦ by rw [MeasureTheory.lorentzFactor_def, Real.sqrt_eq_rpow]
  rw [hfun]
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun p ↦ by positivity

/-- Global smoothness (`ContDiff ℝ ⊤`) of the relativistic velocity map
$\Phi(p) = p / \langle p \rangle$. -/
theorem contDiff_relativisticVelocity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContDiff ℝ ⊤ (MeasureTheory.relativisticVelocity (E := E)) := by
  have hfun : (MeasureTheory.relativisticVelocity : E → E) =
      fun p ↦ (MeasureTheory.lorentzFactor p)⁻¹ • p :=
    funext MeasureTheory.relativisticVelocity_def
  rw [hfun]
  exact (contDiff_lorentzFactor.inv fun p ↦ (MeasureTheory.lorentzFactor_pos p).ne').smul
    contDiff_id

/-- Smoothness (`ContDiffOn ℝ ⊤`) of $\Psi(v) = v / \sqrt{1 - \|v\|^2}$ on the open unit ball
$B(0, 1) \subseteq \mathbb{R}^3$. -/
theorem contDiffOn_relMomentum :
    ContDiffOn ℝ ⊤ relMomentum (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have h1 : ContDiffOn ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin 3) ↦ 1 - ‖u‖ ^ 2) (Metric.ball 0 1) :=
    (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn
  have h2 : ContDiffOn ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin 3) ↦ (1 - ‖u‖ ^ 2) ^ (-(1 / 2 : ℝ)))
      (Metric.ball 0 1) := by
    refine h1.rpow_const_of_ne fun u hu ↦ ?_
    have hu1 : ‖u‖ < 1 := by simpa using hu
    exact (by nlinarith [norm_nonneg u] : 0 < 1 - ‖u‖ ^ 2).ne'
  refine (h2.smul contDiffOn_id).congr fun u hu ↦ ?_
  have hu0 : 0 ≤ 1 - ‖u‖ ^ 2 := by
    have : ‖u‖ < 1 := by simpa using hu
    nlinarith [norm_nonneg u]
  change relMomentum u = (1 - ‖u‖ ^ 2) ^ (-(1 / 2 : ℝ)) • u
  rw [relMomentum_def, Real.sqrt_eq_rpow, ← Real.rpow_neg hu0]

/-- Pointwise operator bound $\|D\Phi(p)[w]\| \le \|w\|$ for the Fréchet derivative of
$\Phi = \mathrm{relativisticVelocity}$. -/
theorem norm_fderiv_relativisticVelocity_apply_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p w : E) :
    ‖fderiv ℝ MeasureTheory.relativisticVelocity p w‖ ≤ ‖w‖ := by
  set s : ℝ := 1 + ‖p‖ ^ 2
  have hs : 0 < s := by positivity
  have hsq : ‖fderiv ℝ MeasureTheory.relativisticVelocity p w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have hcomm : ⟪w, p⟫ = ⟪p, w⟫ := real_inner_comm p w
    rw [MeasureTheory.fderiv_relativisticVelocity_apply, norm_sub_sq_real, norm_smul, norm_smul,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right, hcomm]
    have ha2 : (s ^ (-(1 / 2 : ℝ))) ^ 2 = s⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num; exact Real.rpow_neg_one s
    have hab : s ^ (-(1 / 2 : ℝ)) * (s ^ (-(3 / 2 : ℝ)) * ⟪p, w⟫ * ⟪p, w⟫) =
        s ^ (-2 : ℝ) * ⟪p, w⟫ ^ 2 := by
      rw [show s ^ (-(1 / 2 : ℝ)) * (s ^ (-(3 / 2 : ℝ)) * ⟪p, w⟫ * ⟪p, w⟫) =
        (s ^ (-(1 / 2 : ℝ)) * s ^ (-(3 / 2 : ℝ))) * ⟪p, w⟫ ^ 2 by ring, ← Real.rpow_add hs]
      norm_num
    have hb2 : (s ^ (-(3 / 2 : ℝ)) * ⟪p, w⟫) ^ 2 = s ^ (-3 : ℝ) * ⟪p, w⟫ ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
    have htail : s ^ (-3 : ℝ) * ⟪p, w⟫ ^ 2 * ‖p‖ ^ 2 ≤ s ^ (-2 : ℝ) * ⟪p, w⟫ ^ 2 := by
      have hp_le : ‖p‖ ^ 2 ≤ s := by simp [s]
      calc s ^ (-3 : ℝ) * ⟪p, w⟫ ^ 2 * ‖p‖ ^ 2
          ≤ s ^ (-3 : ℝ) * ⟪p, w⟫ ^ 2 * s := mul_le_mul_of_nonneg_left hp_le (by positivity)
        _ = (s ^ (-3 : ℝ) * s) * ⟪p, w⟫ ^ 2 := by ring
        _ = s ^ (-2 : ℝ) * ⟪p, w⟫ ^ 2 := by rw [← Real.rpow_add_one hs.ne']; norm_num
    have hlead : s⁻¹ * ‖w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (by simp [s])) (sq_nonneg ‖w‖)
    change (s ^ (-(1 / 2 : ℝ))) ^ 2 * ‖w‖ ^ 2 -
        2 * (s ^ (-(1 / 2 : ℝ)) * (s ^ (-(3 / 2 : ℝ)) * ⟪p, w⟫ * ⟪p, w⟫)) +
        (s ^ (-(3 / 2 : ℝ)) * ⟪p, w⟫) ^ 2 * ‖p‖ ^ 2 ≤ ‖w‖ ^ 2
    rw [ha2, hab, hb2]
    have hmid : 0 ≤ s ^ (-2 : ℝ) * ⟪p, w⟫ ^ 2 := by positivity
    linarith
  exact le_of_sq_le_sq hsq (norm_nonneg w)

/-- Operator norm bound $\|D\Phi(p)\| \le 1$ for every $p$. -/
theorem norm_fderiv_relativisticVelocity_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : E) :
    ‖fderiv ℝ MeasureTheory.relativisticVelocity p‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
    simpa only [one_mul] using norm_fderiv_relativisticVelocity_apply_le p w

/-- Global non-expansiveness $\|\Phi(p) - \Phi(p')\| \le \|p - p'\|$ on $\mathbb{R}^3$. -/
theorem norm_relativisticVelocity_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p p' : E) :
    ‖MeasureTheory.relativisticVelocity p - MeasureTheory.relativisticVelocity p'‖ ≤ ‖p - p'‖ := by
  simpa only [one_mul] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun q _ ↦ MeasureTheory.differentiable_relativisticVelocity q)
    (fun q _ ↦ norm_fderiv_relativisticVelocity_le_one q) (Set.mem_univ p') (Set.mem_univ p)

end RelativisticDiffeomorphism

/-! ### Section 2: Kinetic Cylinders -/

section KineticCylinders

/-- Kinetic cylinder $\mathcal{Q}_r = (-r^2, 0] \times B_{r^3} \times B_r$ in
$\mathbb{R} \times \mathbb{R}^3 \times \mathbb{R}^3$. -/
def kineticCylinder (r : ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  Set.Ioc (-(r ^ 2)) 0 ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (r ^ 3) ×ˢ
    Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r

/-- Definitional equality for `kineticCylinder`. -/
theorem kineticCylinder_def (r : ℝ) :
    kineticCylinder r =
      Set.Ioc (-(r ^ 2)) 0 ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (r ^ 3) ×ˢ
        Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r := rfl

@[simp, grind =]
theorem mem_kineticCylinder_iff (r : ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    z ∈ kineticCylinder r ↔ (-(r ^ 2) < z.1 ∧ z.1 ≤ 0) ∧ ‖z.2.1‖ < r ^ 3 ∧ ‖z.2.2‖ < r := by
  simp [kineticCylinder, Set.mem_prod, Set.mem_Ioc, Metric.mem_ball, dist_zero_right]

/-- Monotonicity of kinetic cylinders in the radius $0 \le r_1 \le r_2$. -/
theorem kineticCylinder_mono {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) :
    kineticCylinder r₁ ⊆ kineticCylinder r₂ := by
  intro z hz
  rw [mem_kineticCylinder_iff] at hz ⊢
  exact ⟨⟨by linarith [pow_le_pow_left₀ hr₁ h 2, hz.1.1], hz.1.2⟩,
    hz.2.1.trans_le (pow_le_pow_left₀ hr₁ h 3), hz.2.2.trans_le h⟩

/-- The origin $(0, 0, 0)$ belongs to $\mathcal{Q}_r$ for every $r > 0$. -/
theorem zero_mem_kineticCylinder {r : ℝ} (hr : 0 < r) :
    (0 : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ∈ kineticCylinder r := by
  rw [mem_kineticCylinder_iff]
  exact ⟨⟨by simpa using sq_pos_of_pos hr, le_rfl⟩, by simpa using pow_pos hr 3, by simpa using hr⟩

/-- Nonemptiness of $\mathcal{Q}_r$ for $r > 0$. -/
theorem nonempty_kineticCylinder {r : ℝ} (hr : 0 < r) : (kineticCylinder r).Nonempty :=
  ⟨0, zero_mem_kineticCylinder hr⟩

/-- Boundedness of the kinetic cylinder $\mathcal{Q}_r$ for every $r \in \mathbb{R}$. -/
theorem isBounded_kineticCylinder (r : ℝ) : Bornology.IsBounded (kineticCylinder r) :=
  (Metric.isBounded_Ioc (-(r ^ 2)) 0).prod ((Metric.isBounded_ball).prod Metric.isBounded_ball)

end KineticCylinders

/-! ### Section 3: Directional $L^\infty$ and Hölder Seminorms and Norms -/

section HolderNorms

variable {F : Type*} [SeminormedAddCommGroup F]

/-- Extended $L^\infty$ norm $\sup_{z \in Q} \|h(z)\|$ on a phase-space set $Q$. -/
def cylinderLinfENorm (Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F) : ℝ≥0∞ :=
  ⨆ z ∈ Q, ‖h z‖ₑ

/-- Real-valued $L^\infty$ norm $\|h\|_{L^\infty(Q)}$ on a phase-space set $Q$. -/
def cylinderLinfNorm (Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F) : ℝ :=
  (cylinderLinfENorm Q h).toReal

/-- Definitional equality for `cylinderLinfENorm`. -/
theorem cylinderLinfENorm_def (Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F) :
    cylinderLinfENorm Q h = ⨆ z ∈ Q, ‖h z‖ₑ := rfl

/-- Definitional equality for `cylinderLinfNorm`. -/
theorem cylinderLinfNorm_def (Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F) :
    cylinderLinfNorm Q h = (cylinderLinfENorm Q h).toReal := rfl

/-- Nonnegativity of `cylinderLinfNorm`. -/
theorem cylinderLinfNorm_nonneg (Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F) :
    0 ≤ cylinderLinfNorm Q h :=
  ENNReal.toReal_nonneg

/-- Finiteness of `cylinderLinfENorm` from a uniform pointwise norm bound on $Q$. -/
theorem cylinderLinfENorm_lt_top_of_bound
    {Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    {h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F} {C : ℝ}
    (hC : ∀ z ∈ Q, ‖h z‖ ≤ C) : cylinderLinfENorm Q h < ⊤ :=
  (iSup₂_le fun z hz ↦ (ofReal_norm (h z)) ▸ ENNReal.ofReal_le_ofReal (hC z hz)).trans_lt
    (ENNReal.ofReal_lt_top (r := C))

/-- Pointwise bound $\|h(z)\| \le \|h\|_{L^\infty(Q)}$ for $z \in Q$ when finite. -/
theorem le_cylinderLinfNorm_of_lt_top
    {Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    {h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F}
    {z : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ Q) (hfin : cylinderLinfENorm Q h < ⊤) :
    ‖h z‖ ≤ cylinderLinfNorm Q h := by
  simpa [cylinderLinfNorm_def] using
    ENNReal.toReal_mono hfin.ne (le_iSup₂ (f := fun z _ ↦ ‖h z‖ₑ) z hz)

private lemma toReal_le_of_le_ofReal {x : ℝ≥0∞} {C : ℝ} (hC0 : 0 ≤ C)
    (hx : x ≤ ENNReal.ofReal C) : x.toReal ≤ C :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq (ENNReal.toReal_ofReal hC0)

/-- Upper bound $\|h\|_{L^\infty(Q)} \le C$ from a nonnegative pointwise bound on $Q$. -/
theorem cylinderLinfNorm_le_of_bound
    {Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    {h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F} {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ z ∈ Q, ‖h z‖ ≤ C) : cylinderLinfNorm Q h ≤ C :=
  toReal_le_of_le_ofReal hC0
    (iSup₂_le fun z hz ↦ (ofReal_norm (h z)) ▸ ENNReal.ofReal_le_ofReal (hC z hz))

/-- Extended directional momentum Hölder seminorm $[h]_{C_p^\alpha(Q)}$ taking values in
$[0, \infty]$. -/
def momentumHolderESeminorm (α : ℝ)
    (Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F) : ℝ≥0∞ :=
  ⨆ (z ∈ Q) (p' : EuclideanSpace ℝ (Fin 3))
    (_ : (z.1, z.2.1, p') ∈ Q ∧ 0 < ‖z.2.2 - p'‖ ∧ ‖z.2.2 - p'‖ < 1 / 2),
    ENNReal.ofReal (‖h z - h (z.1, z.2.1, p')‖ / ‖z.2.2 - p'‖ ^ α)

/-- Real-valued directional momentum Hölder seminorm $[h]_{C_p^\alpha(Q)}$. -/
def momentumHolderSeminorm (α : ℝ)
    (Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F) : ℝ :=
  (momentumHolderESeminorm α Q h).toReal

/-- Directional momentum Hölder norm $\|h\|_{L^\infty(Q)} + [h]_{C_p^\alpha(Q)}$. -/
def momentumHolderNorm (α : ℝ)
    (Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F) : ℝ :=
  cylinderLinfNorm Q h + momentumHolderSeminorm α Q h

/-- Definitional equality for `momentumHolderESeminorm`. -/
theorem momentumHolderESeminorm_def (α : ℝ)
    (Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F) :
    momentumHolderESeminorm α Q h =
      ⨆ (z ∈ Q) (p' : EuclideanSpace ℝ (Fin 3))
        (_ : (z.1, z.2.1, p') ∈ Q ∧ 0 < ‖z.2.2 - p'‖ ∧ ‖z.2.2 - p'‖ < 1 / 2),
        ENNReal.ofReal (‖h z - h (z.1, z.2.1, p')‖ / ‖z.2.2 - p'‖ ^ α) := rfl

/-- Definitional equality for `momentumHolderSeminorm`. -/
theorem momentumHolderSeminorm_def (α : ℝ)
    (Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F) :
    momentumHolderSeminorm α Q h = (momentumHolderESeminorm α Q h).toReal := rfl

/-- Definitional equality for `momentumHolderNorm`. -/
theorem momentumHolderNorm_def (α : ℝ)
    (Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F) :
    momentumHolderNorm α Q h = cylinderLinfNorm Q h + momentumHolderSeminorm α Q h := rfl

/-- Nonnegativity of `momentumHolderSeminorm`. -/
theorem momentumHolderSeminorm_nonneg (α : ℝ)
    (Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F) :
    0 ≤ momentumHolderSeminorm α Q h := ENNReal.toReal_nonneg

/-- Nonnegativity of `momentumHolderNorm`. -/
theorem momentumHolderNorm_nonneg (α : ℝ)
    (Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F) :
    0 ≤ momentumHolderNorm α Q h :=
  add_nonneg (cylinderLinfNorm_nonneg Q h) (momentumHolderSeminorm_nonneg α Q h)

/-- Finiteness of `momentumHolderESeminorm` from a uniform Hölder ratio bound on $Q$. -/
theorem momentumHolderESeminorm_lt_top_of_bound {α : ℝ}
    {Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    {h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F} {C : ℝ}
    (hC : ∀ z ∈ Q, ∀ p', (z.1, z.2.1, p') ∈ Q → 0 < ‖z.2.2 - p'‖ → ‖z.2.2 - p'‖ < 1 / 2 →
      ‖h z - h (z.1, z.2.1, p')‖ / ‖z.2.2 - p'‖ ^ α ≤ C) :
    momentumHolderESeminorm α Q h < ⊤ :=
  (iSup₂_le fun z hz ↦ iSup₂_le fun p' ⟨hz', hpos, hlt⟩ ↦
    ENNReal.ofReal_le_ofReal (hC z hz p' hz' hpos hlt)).trans_lt (ENNReal.ofReal_lt_top (r := C))

/-- Pointwise momentum difference-quotient bound by `[h]_{C_p^\alpha(Q)}` when finite. -/
theorem le_momentumHolderSeminorm_of_lt_top {α : ℝ}
    {Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    {h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F}
    {z : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    {p' : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ Q) (hz' : (z.1, z.2.1, p') ∈ Q)
    (hpos : 0 < ‖z.2.2 - p'‖) (hlt : ‖z.2.2 - p'‖ < 1 / 2)
    (hfin : momentumHolderESeminorm α Q h < ⊤) :
    ‖h z - h (z.1, z.2.1, p')‖ / ‖z.2.2 - p'‖ ^ α ≤ momentumHolderSeminorm α Q h := by
  simpa only [momentumHolderSeminorm_def, ENNReal.toReal_ofReal
    (div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))] using
    ENNReal.toReal_mono hfin.ne (le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le p'
      (le_iSup_of_le ⟨hz', hpos, hlt⟩ (le_refl _)))))

/-- Upper bound `[h]_{C_p^\alpha(Q)} \le C` from a nonnegative uniform Hölder ratio bound. -/
theorem momentumHolderSeminorm_le_of_bound {α : ℝ}
    {Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    {h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F} {C : ℝ}
    (hC0 : 0 ≤ C)
    (hC : ∀ z ∈ Q, ∀ p', (z.1, z.2.1, p') ∈ Q → 0 < ‖z.2.2 - p'‖ → ‖z.2.2 - p'‖ < 1 / 2 →
      ‖h z - h (z.1, z.2.1, p')‖ / ‖z.2.2 - p'‖ ^ α ≤ C) :
    momentumHolderSeminorm α Q h ≤ C :=
  toReal_le_of_le_ofReal hC0 (iSup₂_le fun z hz ↦ iSup₂_le fun p' ⟨hz', hpos, hlt⟩ ↦
    ENNReal.ofReal_le_ofReal (hC z hz p' hz' hpos hlt))

/-- Vanishing of the momentum Hölder seminorm for functions independent of momentum $p$ on $Q$. -/
theorem momentumHolderSeminorm_const_p {α : ℝ}
    {Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    {h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F}
    (hh : ∀ z ∈ Q, ∀ p', (z.1, z.2.1, p') ∈ Q → h z = h (z.1, z.2.1, p')) :
    momentumHolderSeminorm α Q h = 0 := by
  refine le_antisymm (momentumHolderSeminorm_le_of_bound le_rfl fun z hz p' hz' _ _ ↦ ?_)
    (momentumHolderSeminorm_nonneg α Q h)
  rw [hh z hz p' hz', sub_self, norm_zero, zero_div]

/-- Translation invariance of `momentumHolderSeminorm` under adding a constant. -/
theorem momentumHolderSeminorm_add_const (α : ℝ)
    (Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F) (c : F) :
    momentumHolderSeminorm α Q (fun z ↦ h z + c) = momentumHolderSeminorm α Q h := by
  simp only [momentumHolderSeminorm, momentumHolderESeminorm, add_sub_add_right_eq_sub]

/-- Extended directional spatial Hölder seminorm $[h]_{C_x^\beta(Q)}$ taking values in
$[0, \infty]$. -/
def spatialHolderESeminorm (β : ℝ)
    (Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F) : ℝ≥0∞ :=
  ⨆ (z ∈ Q) (x' : EuclideanSpace ℝ (Fin 3))
    (_ : (z.1, x', z.2.2) ∈ Q ∧ 0 < ‖z.2.1 - x'‖ ∧ ‖z.2.1 - x'‖ < 1 / 2),
    ENNReal.ofReal (‖h z - h (z.1, x', z.2.2)‖ / ‖z.2.1 - x'‖ ^ β)

/-- Real-valued directional spatial Hölder seminorm $[h]_{C_x^\beta(Q)}$. -/
def spatialHolderSeminorm (β : ℝ)
    (Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F) : ℝ :=
  (spatialHolderESeminorm β Q h).toReal

/-- Definitional equality for `spatialHolderESeminorm`. -/
theorem spatialHolderESeminorm_def (β : ℝ)
    (Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F) :
    spatialHolderESeminorm β Q h =
      ⨆ (z ∈ Q) (x' : EuclideanSpace ℝ (Fin 3))
        (_ : (z.1, x', z.2.2) ∈ Q ∧ 0 < ‖z.2.1 - x'‖ ∧ ‖z.2.1 - x'‖ < 1 / 2),
        ENNReal.ofReal (‖h z - h (z.1, x', z.2.2)‖ / ‖z.2.1 - x'‖ ^ β) := rfl

/-- Definitional equality for `spatialHolderSeminorm`. -/
theorem spatialHolderSeminorm_def (β : ℝ)
    (Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F) :
    spatialHolderSeminorm β Q h = (spatialHolderESeminorm β Q h).toReal := rfl

/-- Nonnegativity of `spatialHolderSeminorm`. -/
theorem spatialHolderSeminorm_nonneg (β : ℝ)
    (Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F) :
    0 ≤ spatialHolderSeminorm β Q h := ENNReal.toReal_nonneg

/-- Finiteness of `spatialHolderESeminorm` from a uniform spatial Hölder ratio bound on $Q$. -/
theorem spatialHolderESeminorm_lt_top_of_bound {β : ℝ}
    {Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    {h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F} {C : ℝ}
    (hC : ∀ z ∈ Q, ∀ x', (z.1, x', z.2.2) ∈ Q → 0 < ‖z.2.1 - x'‖ → ‖z.2.1 - x'‖ < 1 / 2 →
      ‖h z - h (z.1, x', z.2.2)‖ / ‖z.2.1 - x'‖ ^ β ≤ C) :
    spatialHolderESeminorm β Q h < ⊤ :=
  (iSup₂_le fun z hz ↦ iSup₂_le fun x' ⟨hz', hpos, hlt⟩ ↦
    ENNReal.ofReal_le_ofReal (hC z hz x' hz' hpos hlt)).trans_lt (ENNReal.ofReal_lt_top (r := C))

/-- Pointwise spatial difference-quotient bound by `[h]_{C_x^\beta(Q)}` when finite. -/
theorem le_spatialHolderSeminorm_of_lt_top {β : ℝ}
    {Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    {h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F}
    {z : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    {x' : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ Q) (hz' : (z.1, x', z.2.2) ∈ Q)
    (hpos : 0 < ‖z.2.1 - x'‖) (hlt : ‖z.2.1 - x'‖ < 1 / 2)
    (hfin : spatialHolderESeminorm β Q h < ⊤) :
    ‖h z - h (z.1, x', z.2.2)‖ / ‖z.2.1 - x'‖ ^ β ≤ spatialHolderSeminorm β Q h := by
  simpa only [spatialHolderSeminorm_def, ENNReal.toReal_ofReal
    (div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))] using
    ENNReal.toReal_mono hfin.ne (le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le x'
      (le_iSup_of_le ⟨hz', hpos, hlt⟩ (le_refl _)))))

/-- Upper bound `[h]_{C_x^\beta(Q)} \le C` from a nonnegative uniform spatial Hölder bound. -/
theorem spatialHolderSeminorm_le_of_bound {β : ℝ}
    {Q : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    {h : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → F} {C : ℝ}
    (hC0 : 0 ≤ C)
    (hC : ∀ z ∈ Q, ∀ x', (z.1, x', z.2.2) ∈ Q → 0 < ‖z.2.1 - x'‖ → ‖z.2.1 - x'‖ < 1 / 2 →
      ‖h z - h (z.1, x', z.2.2)‖ / ‖z.2.1 - x'‖ ^ β ≤ C) :
    spatialHolderSeminorm β Q h ≤ C :=
  toReal_le_of_le_ofReal hC0 (iSup₂_le fun z hz ↦ iSup₂_le fun x' ⟨hz', hpos, hlt⟩ ↦
    ENNReal.ofReal_le_ofReal (hC z hz x' hz' hpos hlt))

/-- Extended $L^\infty$ norm $\sup_{p \in U} \|g(p)\|$ on a momentum subset
$U \subseteq \mathbb{R}^3$. -/
def momentumBallLinfENorm (U : Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → F) : ℝ≥0∞ :=
  ⨆ p ∈ U, ‖g p‖ₑ

/-- Real-valued $L^\infty$ norm $\|g\|_{L^\infty(U)}$ on a momentum subset
$U \subseteq \mathbb{R}^3$. -/
def momentumBallLinfNorm (U : Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → F) : ℝ :=
  (momentumBallLinfENorm U g).toReal

/-- Extended momentum-ball Hölder seminorm $[g]_{C_p^\alpha(U)}$ taking values in $[0, \infty]$. -/
def momentumBallHolderESeminorm (α : ℝ) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → F) : ℝ≥0∞ :=
  ⨆ (p ∈ U) (p' ∈ U) (_ : 0 < ‖p - p'‖ ∧ ‖p - p'‖ < 1 / 2),
    ENNReal.ofReal (‖g p - g p'‖ / ‖p - p'‖ ^ α)

/-- Real-valued momentum-ball Hölder seminorm $[g]_{C_p^\alpha(U)}$. -/
def momentumBallHolderSeminorm (α : ℝ) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → F) : ℝ :=
  (momentumBallHolderESeminorm α U g).toReal

/-- Momentum-ball Hölder norm $\|g\|_{L^\infty(U)} + [g]_{C_p^\alpha(U)}$. -/
def momentumBallHolderNorm (α : ℝ) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → F) : ℝ :=
  momentumBallLinfNorm U g + momentumBallHolderSeminorm α U g

/-- Definitional equality for `momentumBallLinfENorm`. -/
theorem momentumBallLinfENorm_def (U : Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → F) : momentumBallLinfENorm U g = ⨆ p ∈ U, ‖g p‖ₑ := rfl

/-- Definitional equality for `momentumBallLinfNorm`. -/
theorem momentumBallLinfNorm_def (U : Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → F) :
    momentumBallLinfNorm U g = (momentumBallLinfENorm U g).toReal := rfl

/-- Definitional equality for `momentumBallHolderESeminorm`. -/
theorem momentumBallHolderESeminorm_def (α : ℝ) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → F) :
    momentumBallHolderESeminorm α U g =
      ⨆ (p ∈ U) (p' ∈ U) (_ : 0 < ‖p - p'‖ ∧ ‖p - p'‖ < 1 / 2),
        ENNReal.ofReal (‖g p - g p'‖ / ‖p - p'‖ ^ α) := rfl

/-- Definitional equality for `momentumBallHolderSeminorm`. -/
theorem momentumBallHolderSeminorm_def (α : ℝ) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → F) :
    momentumBallHolderSeminorm α U g = (momentumBallHolderESeminorm α U g).toReal := rfl

/-- Definitional equality for `momentumBallHolderNorm`. -/
theorem momentumBallHolderNorm_def (α : ℝ) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → F) :
    momentumBallHolderNorm α U g =
      momentumBallLinfNorm U g + momentumBallHolderSeminorm α U g := rfl

/-- Nonnegativity of `momentumBallLinfNorm`. -/
theorem momentumBallLinfNorm_nonneg (U : Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → F) : 0 ≤ momentumBallLinfNorm U g := ENNReal.toReal_nonneg

/-- Nonnegativity of `momentumBallHolderSeminorm`. -/
theorem momentumBallHolderSeminorm_nonneg (α : ℝ) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → F) : 0 ≤ momentumBallHolderSeminorm α U g :=
  ENNReal.toReal_nonneg

/-- Nonnegativity of `momentumBallHolderNorm`. -/
theorem momentumBallHolderNorm_nonneg (α : ℝ) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → F) : 0 ≤ momentumBallHolderNorm α U g :=
  add_nonneg (momentumBallLinfNorm_nonneg U g) (momentumBallHolderSeminorm_nonneg α U g)

/-- Finiteness of `momentumBallLinfENorm` from a uniform bound on $U$. -/
theorem momentumBallLinfENorm_lt_top_of_bound {U : Set (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → F} {C : ℝ} (hC : ∀ p ∈ U, ‖g p‖ ≤ C) :
    momentumBallLinfENorm U g < ⊤ :=
  (iSup₂_le fun p hp ↦ (ofReal_norm (g p)) ▸ ENNReal.ofReal_le_ofReal (hC p hp)).trans_lt
    (ENNReal.ofReal_lt_top (r := C))

/-- Pointwise bound $\|g(p)\| \le \|g\|_{L^\infty(U)}$ for $p \in U$ when finite. -/
theorem le_momentumBallLinfNorm_of_lt_top {U : Set (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → F} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ U) (hfin : momentumBallLinfENorm U g < ⊤) : ‖g p‖ ≤ momentumBallLinfNorm U g := by
  simpa [momentumBallLinfNorm_def] using
    ENNReal.toReal_mono hfin.ne (le_iSup₂ (f := fun p _ ↦ ‖g p‖ₑ) p hp)

/-- Upper bound $\|g\|_{L^\infty(U)} \le C$ from a nonnegative uniform bound on $U$. -/
theorem momentumBallLinfNorm_le_of_bound {U : Set (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → F} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ p ∈ U, ‖g p‖ ≤ C) :
    momentumBallLinfNorm U g ≤ C :=
  toReal_le_of_le_ofReal hC0
    (iSup₂_le fun p hp ↦ (ofReal_norm (g p)) ▸ ENNReal.ofReal_le_ofReal (hC p hp))

/-- Finiteness of `momentumBallHolderESeminorm` from a uniform Hölder ratio bound on $U$. -/
theorem momentumBallHolderESeminorm_lt_top_of_bound {α : ℝ} {U : Set (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → F} {C : ℝ}
    (hC : ∀ p ∈ U, ∀ p' ∈ U, 0 < ‖p - p'‖ → ‖p - p'‖ < 1 / 2 →
      ‖g p - g p'‖ / ‖p - p'‖ ^ α ≤ C) :
    momentumBallHolderESeminorm α U g < ⊤ :=
  (iSup₂_le fun p hp ↦ iSup₂_le fun p' hp' ↦ iSup_le fun ⟨hpos, hlt⟩ ↦
    ENNReal.ofReal_le_ofReal (hC p hp p' hp' hpos hlt)).trans_lt (ENNReal.ofReal_lt_top (r := C))

/-- Pointwise momentum-ball difference-quotient bound by `[g]_{C_p^\alpha(U)}` when finite. -/
theorem le_momentumBallHolderSeminorm_of_lt_top {α : ℝ} {U : Set (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → F} {p p' : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ U) (hp' : p' ∈ U) (hpos : 0 < ‖p - p'‖) (hlt : ‖p - p'‖ < 1 / 2)
    (hfin : momentumBallHolderESeminorm α U g < ⊤) :
    ‖g p - g p'‖ / ‖p - p'‖ ^ α ≤ momentumBallHolderSeminorm α U g := by
  simpa only [momentumBallHolderSeminorm_def, ENNReal.toReal_ofReal
    (div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))] using
    ENNReal.toReal_mono hfin.ne (le_iSup_of_le p (le_iSup_of_le hp (le_iSup_of_le p'
      (le_iSup_of_le hp' (le_iSup_of_le ⟨hpos, hlt⟩ (le_refl _))))))

/-- Upper bound `[g]_{C_p^\alpha(U)} \le C` from a nonnegative uniform Hölder ratio bound. -/
theorem momentumBallHolderSeminorm_le_of_bound {α : ℝ} {U : Set (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → F} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ p ∈ U, ∀ p' ∈ U, 0 < ‖p - p'‖ → ‖p - p'‖ < 1 / 2 →
      ‖g p - g p'‖ / ‖p - p'‖ ^ α ≤ C) :
    momentumBallHolderSeminorm α U g ≤ C :=
  toReal_le_of_le_ofReal hC0 (iSup₂_le fun p hp ↦ iSup₂_le fun p' hp' ↦
    iSup_le fun ⟨hpos, hlt⟩ ↦ ENNReal.ofReal_le_ofReal (hC p hp p' hp' hpos hlt))

/-- Finiteness of `momentumBallLinfENorm` on any open ball $B(0, R)$ for a continuous
function $g : \mathbb{R}^3 \to F$. -/
theorem momentumBallLinfENorm_lt_top_of_continuous {g : EuclideanSpace ℝ (Fin 3) → F}
    (hg : Continuous g) {R : ℝ} : momentumBallLinfENorm (Metric.ball 0 R) g < ⊤ := by
  rcases le_or_gt R 0 with hR | hR
  · simp [Metric.ball_eq_empty.mpr hR, momentumBallLinfENorm]
  · obtain ⟨p₀, -, hp₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).exists_isMaxOn
      (Metric.nonempty_closedBall.mpr hR.le) hg.norm.continuousOn
    exact momentumBallLinfENorm_lt_top_of_bound fun p hp ↦ hp₀ (Metric.ball_subset_closedBall hp)

/-- Finiteness of `momentumBallHolderESeminorm` for any Lipschitz function on $U$ and any
exponent $\beta \le 1$. -/
theorem momentumBallHolderESeminorm_lt_top_of_lipschitzOn {U : Set (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → F} {K : NNReal} (hg : LipschitzOnWith K g U)
    {β : ℝ} (hβ : β ≤ 1) : momentumBallHolderESeminorm β U g < ⊤ := by
  refine momentumBallHolderESeminorm_lt_top_of_bound (C := K) fun p hp p' hp' hpos hlt ↦ ?_
  have hpow : ‖p - p'‖ ^ (1 - β) ≤ 1 :=
    Real.rpow_le_one (norm_nonneg _) (by linarith) (sub_nonneg.mpr hβ)
  calc ‖g p - g p'‖ / ‖p - p'‖ ^ β
      ≤ ((K : ℝ) * ‖p - p'‖) / ‖p - p'‖ ^ β :=
        div_le_div_of_nonneg_right (hg.norm_sub_le hp hp') (Real.rpow_pos_of_pos hpos β).le
    _ = (K : ℝ) * ‖p - p'‖ ^ (1 - β) := by rw [mul_div_assoc, Real.rpow_sub hpos, Real.rpow_one]
    _ ≤ K := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow K.coe_nonneg

/-- Finiteness of `momentumBallHolderESeminorm` on any open ball $B(0, R)$ for every
$C^1$ function $g : \mathbb{R}^3 \to F$ and $\beta \le 1$. -/
theorem momentumBallHolderESeminorm_lt_top_of_contDiff
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : EuclideanSpace ℝ (Fin 3) → G} (hg : ContDiff ℝ 1 g) {β R : ℝ} (hβ : β ≤ 1) :
    momentumBallHolderESeminorm β (Metric.ball 0 R) g < ⊤ := by
  rcases le_or_gt R 0 with hR | hR
  · rw [Metric.ball_eq_empty.mpr hR]
    exact momentumBallHolderESeminorm_lt_top_of_lipschitzOn
      (lipschitzOnWith_empty (K := 0) (f := g)) hβ
  · obtain ⟨p₀, -, hp₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).exists_isMaxOn
      (Metric.nonempty_closedBall.mpr hR.le) (hg.continuous_fderiv one_ne_zero).norm.continuousOn
    have hlip := (convex_closedBall 0 R).lipschitzOnWith_of_nnNorm_fderiv_le
      (C := ⟨‖fderiv ℝ g p₀‖, norm_nonneg _⟩)
      (fun p _ ↦ hg.differentiable one_ne_zero p) (fun p hp ↦ hp₀ hp)
    exact momentumBallHolderESeminorm_lt_top_of_lipschitzOn
      (hlip.mono Metric.ball_subset_closedBall) hβ

end HolderNorms

/-! ### Section 4: Smooth Elliptic Coefficients `coeffA` and `coeffB` -/

section Coefficients

open scoped Matrix Matrix.Norms.Frobenius MatrixOrder

/-- Rank-one outer product matrix $(u \otimes v)_{ij} = u_i v_j$ on $\mathbb{R}^3$. -/
def outerProd (u v : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ u i * v j

/-- Definitional equality for `outerProd`. -/
theorem outerProd_def (u v : EuclideanSpace ℝ (Fin 3)) :
    outerProd u v = Matrix.of fun i j ↦ u i * v j := rfl

@[simp, grind =]
theorem outerProd_apply (u v : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    outerProd u v i j = u i * v j := rfl

/-- Transpose of an outer product swaps its vector factors. -/
@[simp, grind =]
theorem outerProd_transpose (u v : EuclideanSpace ℝ (Fin 3)) :
    (outerProd u v)ᵀ = outerProd v u := by
  ext i j
  simp [mul_comm]

/-- Self-outer products $p \otimes p$ are symmetric matrices. -/
theorem outerProd_self_isSymm (p : EuclideanSpace ℝ (Fin 3)) : (outerProd p p).IsSymm :=
  outerProd_transpose p p

/-- Conjugation diffusion matrix $A(p) = \langle p \rangle^2 (\mathrm{Id} + p \otimes p)^2$. -/
def coeffA (p : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 + ‖p‖ ^ 2) • ((1 + outerProd p p) ^ 2)

/-- Conjugation drift vector $B(p) = (3\langle p \rangle^4 + 2\langle p \rangle^2) p$. -/
def coeffB (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (3 * (1 + ‖p‖ ^ 2) ^ 2 + 2 * (1 + ‖p‖ ^ 2)) • p

/-- Definitional equality for `coeffA`. -/
theorem coeffA_def (p : EuclideanSpace ℝ (Fin 3)) :
    coeffA p = (1 + ‖p‖ ^ 2) • ((1 + outerProd p p) ^ 2) := rfl

/-- Definitional equality for `coeffB`. -/
theorem coeffB_def (p : EuclideanSpace ℝ (Fin 3)) :
    coeffB p = (3 * (1 + ‖p‖ ^ 2) ^ 2 + 2 * (1 + ‖p‖ ^ 2)) • p := rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of the outer product $(u, v) \mapsto u \otimes v$. -/
theorem contDiff_outerProd :
    ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      outerProd q.1 q.2) := by
  have hsum :
      (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ outerProd q.1 q.2) =
        fun q ↦ ∑ i : Fin 3, ∑ j : Fin 3,
          (q.1 i * q.2 j) •
            (Matrix.of fun a b : Fin 3 ↦ if a = i ∧ b = j then (1 : ℝ) else 0) := by
    ext q a b
    simp [outerProd_apply, Matrix.sum_apply, ite_and]
  rw [hsum]
  refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
  have hi : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ q.1 i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp contDiff_fst
  have hj : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ q.2 j) :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp contDiff_snd
  exact (hi.mul hj).smul contDiff_const

/-- Smoothness (`ContDiff ℝ ⊤`) of the self-outer product $p \mapsto p \otimes p$. -/
theorem contDiff_outerProd_self :
    ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) ↦ outerProd p p) :=
  contDiff_outerProd.comp (contDiff_id.prodMk contDiff_id)

/-- Smoothness (`ContDiff ℝ ⊤`) of the diffusion matrix $A(p)$. -/
theorem contDiff_coeffA : ContDiff ℝ ⊤ coeffA := by
  rw [show coeffA = fun p ↦ (1 + ‖p‖ ^ 2) • ((1 + outerProd p p) ^ 2) from funext coeffA_def]
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).smul
    ((contDiff_const.add contDiff_outerProd_self).pow 2)

/-- Smoothness (`ContDiff ℝ ⊤`) of the drift vector $B(p)$. -/
theorem contDiff_coeffB : ContDiff ℝ ⊤ coeffB := by
  rw [show coeffB = fun p ↦ (3 * (1 + ‖p‖ ^ 2) ^ 2 + 2 * (1 + ‖p‖ ^ 2)) • p from
    funext coeffB_def]
  have hbr : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) ↦ 1 + ‖p‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  exact ((contDiff_const.mul (hbr.pow 2)).add (contDiff_const.mul hbr)).smul contDiff_id

/-- Symmetry of $A(p)$ for every $p \in \mathbb{R}^3$. -/
theorem coeffA_isSymm (p : EuclideanSpace ℝ (Fin 3)) : (coeffA p).IsSymm := by
  rw [coeffA_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_pow,
    Matrix.transpose_add, Matrix.transpose_one, outerProd_transpose]

/-- Self-adjointness (`IsHermitian`) of $A(p)$ for every $p \in \mathbb{R}^3$. -/
theorem coeffA_isHermitian (p : EuclideanSpace ℝ (Fin 3)) : (coeffA p).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact coeffA_isSymm p

private lemma outerProd_sq (p : EuclideanSpace ℝ (Fin 3)) :
    outerProd p p ^ 2 = ‖p‖ ^ 2 • outerProd p p := by
  ext i j
  have hnorm : ‖p‖ ^ 2 = ∑ k : Fin 3, p k ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [sq, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, outerProd_apply, hnorm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [outerProd_apply]; ring

private lemma coeffA_eq_expand (p : EuclideanSpace ℝ (Fin 3)) :
    coeffA p = (1 + ‖p‖ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      ((1 + ‖p‖ ^ 2) * (2 + ‖p‖ ^ 2)) • outerProd p p := by
  have hsq : (1 + outerProd p p) ^ 2 =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) + (2 + ‖p‖ ^ 2) • outerProd p p := by
    ext i j
    have hsqij : (outerProd p p * outerProd p p) i j = ‖p‖ ^ 2 * outerProd p p i j := by
      rw [← sq, outerProd_sq]; rfl
    rw [sq]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    calc ∑ x : Fin 3, ((if i = x then 1 else 0) + outerProd p p i x) *
            ((if x = j then 1 else 0) + outerProd p p x j)
        = (if i = j then 1 else 0) + outerProd p p i j +
            (outerProd p p i j + ∑ x : Fin 3, outerProd p p i x * outerProd p p x j) := by
            simp [add_mul, mul_add, Finset.sum_add_distrib, add_assoc]
      _ = (if i = j then 1 else 0) + (2 + ‖p‖ ^ 2) * outerProd p p i j := by
            rw [show ∑ x : Fin 3, outerProd p p i x * outerProd p p x j =
              ‖p‖ ^ 2 * outerProd p p i j by simpa [Matrix.mul_apply] using hsqij]
            ring
  rw [coeffA_def, hsq, smul_add, smul_smul]

private lemma dotProduct_outerProd_mulVec (p : EuclideanSpace ℝ (Fin 3)) (x : Fin 3 → ℝ) :
    x ⬝ᵥ (outerProd p p *ᵥ x) = (∑ i : Fin 3, p i * x i) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, outerProd_apply]
  have hcomm : ∑ i : Fin 3, x i * ∑ j : Fin 3, p i * p j * x j =
      (∑ i : Fin 3, p i * x i) * (∑ j : Fin 3, p j * x j) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hcomm, sq]

private lemma outerProd_posSemidef (p : EuclideanSpace ℝ (Fin 3)) :
    (outerProd p p).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact outerProd_self_isSymm p
  rw [star_trivial, dotProduct_outerProd_mulVec]
  exact sq_nonneg _

private lemma outerProd_le_norm_sq_smul_one (p : EuclideanSpace ℝ (Fin 3)) :
    outerProd p p ≤ (‖p‖ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [outerProd_transpose]
  have hnorm : ‖p‖ ^ 2 = ∑ i : Fin 3, p i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have h1 : x ⬝ᵥ x = ∑ i : Fin 3, x i ^ 2 := by simp [dotProduct, sq]
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, hnorm, h1, dotProduct_outerProd_mulVec, sub_nonneg]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ p i) x

/-- Uniform Loewner ellipticity bounds on any momentum ball $B(0, R)$ ($R \ge 0$):
$\mathrm{Id} \le A(p) \le (1 + R^2)^3 \mathrm{Id}$. -/
theorem coeffA_loewner_bounds_ball {R : ℝ} (hR : 0 ≤ R) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) :
    (1 : Matrix (Fin 3) (Fin 3) ℝ) ≤ coeffA p ∧
      coeffA p ≤ ((1 + R ^ 2) ^ 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hpR : ‖p‖ < R := by simpa using hp
  have hsq : ‖p‖ ^ 2 ≤ R ^ 2 := sq_le_sq' ((neg_nonpos.mpr hR).trans (norm_nonneg p)) hpR.le
  have hcoeff_nonneg : 0 ≤ (1 + ‖p‖ ^ 2) * (2 + ‖p‖ ^ 2) := by positivity
  constructor
  · rw [Matrix.le_iff]
    have hdiff : coeffA p - (1 : Matrix (Fin 3) (Fin 3) ℝ) =
        (‖p‖ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          ((1 + ‖p‖ ^ 2) * (2 + ‖p‖ ^ 2)) • outerProd p p := by
      rw [coeffA_eq_expand]; ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hdiff]
    exact (Matrix.PosSemidef.one.smul (α := ℝ) (sq_nonneg ‖p‖)).add
      ((outerProd_posSemidef p).smul (α := ℝ) hcoeff_nonneg)
  · rw [Matrix.le_iff]
    have hcube : (1 + ‖p‖ ^ 2) ^ 3 ≤ (1 + R ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    have hdiff : ((1 + R ^ 2) ^ 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - coeffA p =
        ((1 + R ^ 2) ^ 3 - (1 + ‖p‖ ^ 2) ^ 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          ((1 + ‖p‖ ^ 2) * (2 + ‖p‖ ^ 2)) •
            ((‖p‖ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - outerProd p p) := by
      rw [coeffA_eq_expand]; ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hdiff]
    exact (Matrix.PosSemidef.one.smul (α := ℝ) (sub_nonneg.mpr hcube)).add
      ((Matrix.le_iff.mp (outerProd_le_norm_sq_smul_one p)).smul (α := ℝ) hcoeff_nonneg)

/-- Unit-ball Loewner ellipticity bounds:
$\mathrm{Id} \le A(p) \le 8\mathrm{Id}$ for $p \in B_1$. -/
theorem coeffA_loewner_bounds_unit_ball {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (1 : Matrix (Fin 3) (Fin 3) ℝ) ≤ coeffA p ∧
      coeffA p ≤ (8 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have h := coeffA_loewner_bounds_ball zero_le_one hp
  rwa [show ((1 + (1 : ℝ) ^ 2) ^ 3 : ℝ) = 8 by norm_num] at h

/-- Finiteness of the momentum-ball Hölder seminorm $[A]_{C_p^\beta(B_R)}$ (in the Frobenius norm)
for $\beta \le 1$. -/
theorem momentumBallHolderESeminorm_coeffA_lt_top {β R : ℝ} (hβ : β ≤ 1) :
    momentumBallHolderESeminorm β (Metric.ball 0 R) coeffA < ⊤ :=
  momentumBallHolderESeminorm_lt_top_of_contDiff (contDiff_coeffA.of_le le_top) hβ

/-- Finiteness of the momentum-ball $L^\infty$ norm $\|A\|_{L^\infty(B_R)}$ (in the Frobenius
norm). -/
theorem momentumBallLinfENorm_coeffA_lt_top {R : ℝ} :
    momentumBallLinfENorm (Metric.ball 0 R) coeffA < ⊤ :=
  momentumBallLinfENorm_lt_top_of_continuous contDiff_coeffA.continuous

/-- Finiteness of the momentum-ball Hölder seminorm $[B]_{C_p^\beta(B_R)}$ for $\beta \le 1$. -/
theorem momentumBallHolderESeminorm_coeffB_lt_top {β R : ℝ} (hβ : β ≤ 1) :
    momentumBallHolderESeminorm β (Metric.ball 0 R) coeffB < ⊤ :=
  momentumBallHolderESeminorm_lt_top_of_contDiff (contDiff_coeffB.of_le le_top) hβ

/-- Finiteness of the momentum-ball $L^\infty$ norm $\|B\|_{L^\infty(B_R)}$. -/
theorem momentumBallLinfENorm_coeffB_lt_top {R : ℝ} :
    momentumBallLinfENorm (Metric.ball 0 R) coeffB < ⊤ :=
  momentumBallLinfENorm_lt_top_of_continuous contDiff_coeffB.continuous

end Coefficients

end Papers.arxiv_2608_03126
