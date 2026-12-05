module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Abbas Jaber Al Furaiji, Ghorbanali
   Haghighatdoost, Mustafa Bazghandi, "Similarity Solutions for the Flux limited Keller Segel
   System with Time Varying Chemical Decay Rate", arXiv:2605.21394 (arXiv:2605.21394v2),
   https://arxiv.org/abs/2605.21394. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.JetBundle.SystemPdeSymmetry
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flux-Limited Keller--Segel System and Canonical Symmetry Generators

Shared definitions and foundational API for the `(1+1)`-dimensional flux-limited Keller--Segel
(FLKS) chemotaxis system with logistic cell growth and time-varying chemical degradation rate
`κ(t)`, formalizing Section 1 and the canonical symmetry generators and model Lie subalgebras of
Sections 4 and 5 of Al-Furaiji, Haghighatdoost, and Bazghandi (`arXiv:2605.21394v2`) under
standard Lean axioms:

- Algebraic flux limiter `fluxLimiter` (`F(p) = p / √(1 + p²)`), exact first and second
  derivatives `fluxLimiterDeriv` and `fluxLimiterDeriv2`, oddness, strict saturation bound
  `|F(p)| < 1`, smoothness, and rational Pythagorean functional-independence lemmas;
- Multi-component 2-jet PDE operator `flksJet2` on `Manifold.SystemJet2 2 2` (with independent
  coordinates `z 0 = x`, `z 1 = t` and dependent fields `w 0 = u`, `w 1 = v`), classical
  divergence-form solution predicate `IsClassicalFlksSolution`, and their `C²` equivalence;
- Integrating factor `decayFactor` (`Θ_κ(t) = exp(-(1/τ) ∫_{t₀}^t κ(s) ds)`), its ODE, smoothness,
  basepoint rescaling, canonical smooth point generators (`spaceTransGen`, `timeTransGen`,
  `depVTransGen`, `gaugeGen`, `constGaugeGen`), their exact Lie brackets, and the 2D generic and
  3D constant-decay Lie subalgebras (`genericSymmetrySubalgebra`, `constDecaySymmetrySubalgebra`)
  with explicit `Module.Basis` structures.

## Main declarations

- `Papers.arxiv_2605_21394.fluxLimiter`, `Papers.arxiv_2605_21394.fluxLimiterDeriv`,
  `Papers.arxiv_2605_21394.fluxLimiterDeriv2`, `Papers.arxiv_2605_21394.flux_three_term_indep`,
  `Papers.arxiv_2605_21394.flux_linear_indep`,
  `Papers.arxiv_2605_21394.flux_even_three_term_indep`.
- `Papers.arxiv_2605_21394.flksJet2`, `Papers.arxiv_2605_21394.pairField`,
  `Papers.arxiv_2605_21394.IsClassicalFlksSolution`,
  `Papers.arxiv_2605_21394.flksJet2_sysJet2Ext_pairField_eq_zero_iff`.
- `Papers.arxiv_2605_21394.decayFactor`, `Papers.arxiv_2605_21394.spaceTransGen`,
  `Papers.arxiv_2605_21394.timeTransGen`, `Papers.arxiv_2605_21394.depVTransGen`,
  `Papers.arxiv_2605_21394.gaugeGen`, `Papers.arxiv_2605_21394.constGaugeGen`,
  `Papers.arxiv_2605_21394.genericSymmetrySubalgebra`,
  `Papers.arxiv_2605_21394.constDecaySymmetrySubalgebra`,
  `Papers.arxiv_2605_21394.genericBasis`, `Papers.arxiv_2605_21394.constDecayBasis`.

## Source correspondence

`Flux-limited_KS_3.tex` (`arXiv:2605.21394v2`):
Section 1 (Equations (1), (2)),
Section 3 (Equation (10)),
Section 4 (Equations (12), (14)),
Section 5 (Equation (15)).
-/

public section

open Filter Topology MeasureTheory
open scoped ContDiff

namespace Papers.arxiv_2605_21394

/-! ### 1. Algebraic flux limiter and functional-independence identities -/

/-- Algebraic chemotactic flux limiter `F(p) = p / √(1 + p²)`. -/
noncomputable def fluxLimiter (p : ℝ) : ℝ := p / √(1 + p ^ 2)

/-- First derivative `F'(p) = 1 / (√(1 + p²))³ = (1 + p²)^{-3/2}` of `fluxLimiter`. -/
noncomputable def fluxLimiterDeriv (p : ℝ) : ℝ := 1 / (√(1 + p ^ 2)) ^ 3

/-- Second derivative `F''(p) = -3p / (√(1 + p²))⁵ = -3p (1 + p²)^{-5/2}` of `fluxLimiter`. -/
noncomputable def fluxLimiterDeriv2 (p : ℝ) : ℝ := -(3 * p) / (√(1 + p ^ 2)) ^ 5

/-- Definitional unfolding of `fluxLimiter`. -/
lemma fluxLimiter_def (p : ℝ) : fluxLimiter p = p / √(1 + p ^ 2) := by rfl

/-- Definitional unfolding of `fluxLimiterDeriv`. -/
lemma fluxLimiterDeriv_def (p : ℝ) : fluxLimiterDeriv p = 1 / (√(1 + p ^ 2)) ^ 3 := by rfl

/-- Definitional unfolding of `fluxLimiterDeriv2`. -/
lemma fluxLimiterDeriv2_def (p : ℝ) :
    fluxLimiterDeriv2 p = -(3 * p) / (√(1 + p ^ 2)) ^ 5 := by rfl

private lemma one_add_sq_pos (p : ℝ) : 0 < 1 + p ^ 2 := by positivity

private lemma sqrt_one_add_sq_pos (p : ℝ) : 0 < √(1 + p ^ 2) :=
  Real.sqrt_pos.mpr (one_add_sq_pos p)

private lemma sqrt_one_add_sq_ne_zero (p : ℝ) : √(1 + p ^ 2) ≠ 0 :=
  (sqrt_one_add_sq_pos p).ne'

/-- `fluxLimiter` vanishes at `0`. -/
@[simp] lemma fluxLimiter_zero : fluxLimiter 0 = 0 := by simp [fluxLimiter_def]

/-- `fluxLimiter` is an odd function of `p`. -/
@[simp] lemma fluxLimiter_neg (p : ℝ) : fluxLimiter (-p) = -fluxLimiter p := by
  simp [fluxLimiter_def, neg_div]

/-- `fluxLimiterDeriv` equals `1` at `0`. -/
@[simp] lemma fluxLimiterDeriv_zero : fluxLimiterDeriv 0 = 1 := by simp [fluxLimiterDeriv_def]

/-- `fluxLimiterDeriv` is an even function of `p`. -/
@[simp] lemma fluxLimiterDeriv_neg (p : ℝ) : fluxLimiterDeriv (-p) = fluxLimiterDeriv p := by
  simp [fluxLimiterDeriv_def]

/-- `fluxLimiterDeriv` is strictly positive everywhere. -/
lemma fluxLimiterDeriv_pos (p : ℝ) : 0 < fluxLimiterDeriv p := by
  rw [fluxLimiterDeriv_def]; exact div_pos one_pos (pow_pos (sqrt_one_add_sq_pos p) 3)

/-- `fluxLimiterDeriv2` vanishes at `0`. -/
@[simp] lemma fluxLimiterDeriv2_zero : fluxLimiterDeriv2 0 = 0 := by simp [fluxLimiterDeriv2_def]

/-- `fluxLimiterDeriv2` is an odd function of `p`. -/
@[simp] lemma fluxLimiterDeriv2_neg (p : ℝ) :
    fluxLimiterDeriv2 (-p) = -fluxLimiterDeriv2 p := by
  simp only [fluxLimiterDeriv2_def, even_two.neg_pow]; ring

/-- Strict saturation bound `|F(p)| < 1` for all `p ∈ ℝ`. -/
theorem abs_fluxLimiter_lt_one (p : ℝ) : |fluxLimiter p| < 1 := by
  rw [fluxLimiter_def, abs_div, abs_of_pos (sqrt_one_add_sq_pos p),
    div_lt_one (sqrt_one_add_sq_pos p)]
  have hlt : |p| ^ 2 < 1 + p ^ 2 := by rw [sq_abs]; linarith
  simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_lt_sqrt (sq_nonneg |p|) hlt

private lemma hasDerivAt_sqrt_one_add_sq (p : ℝ) :
    HasDerivAt (fun q : ℝ ↦ √(1 + q ^ 2)) (p / √(1 + p ^ 2)) p := by
  have hq : HasDerivAt (fun q : ℝ ↦ 1 + q ^ 2) (2 * p) p := by
    simpa using (hasDerivAt_pow 2 p).const_add (1 : ℝ)
  convert hq.sqrt (one_add_sq_pos p).ne' using 1
  field_simp [sqrt_one_add_sq_ne_zero p]

/-- Pointwise derivative `HasDerivAt fluxLimiter (fluxLimiterDeriv p) p`. -/
theorem hasDerivAt_fluxLimiter (p : ℝ) : HasDerivAt fluxLimiter (fluxLimiterDeriv p) p := by
  have hs := sqrt_one_add_sq_ne_zero p
  have hsq : √(1 + p ^ 2) ^ 2 = 1 + p ^ 2 := Real.sq_sqrt (one_add_sq_pos p).le
  have hdiv := (hasDerivAt_id' p).div (hasDerivAt_sqrt_one_add_sq p) hs
  rw [show fluxLimiter = fun q : ℝ ↦ q / √(1 + q ^ 2) from funext fluxLimiter_def]
  convert hdiv using 1
  rw [fluxLimiterDeriv_def]
  field_simp [hs]
  nlinarith [hsq]

/-- Derivative formula `deriv fluxLimiter p = fluxLimiterDeriv p`. -/
@[simp] lemma deriv_fluxLimiter (p : ℝ) : deriv fluxLimiter p = fluxLimiterDeriv p :=
  (hasDerivAt_fluxLimiter p).deriv

/-- Pointwise derivative `HasDerivAt fluxLimiterDeriv (fluxLimiterDeriv2 p) p`. -/
theorem hasDerivAt_fluxLimiterDeriv (p : ℝ) :
    HasDerivAt fluxLimiterDeriv (fluxLimiterDeriv2 p) p := by
  have hs := sqrt_one_add_sq_ne_zero p
  have hp3 := (hasDerivAt_sqrt_one_add_sq p).pow 3
  have hdiv := (hasDerivAt_const p (1 : ℝ)).div hp3 (pow_ne_zero 3 hs)
  rw [show fluxLimiterDeriv = fun q : ℝ ↦ 1 / ((fun x : ℝ ↦ √(1 + x ^ 2)) ^ 3) q from
    funext fluxLimiterDeriv_def]
  convert hdiv using 1
  rw [fluxLimiterDeriv2_def]
  dsimp only [Pi.pow_apply]
  field_simp [hs]
  ring

/-- Derivative formula `deriv fluxLimiterDeriv p = fluxLimiterDeriv2 p`. -/
@[simp] lemma deriv_fluxLimiterDeriv (p : ℝ) :
    deriv fluxLimiterDeriv p = fluxLimiterDeriv2 p :=
  (hasDerivAt_fluxLimiterDeriv p).deriv

private lemma contDiff_sqrt_one_add_sq : ContDiff ℝ ∞ (fun p : ℝ ↦ √(1 + p ^ 2)) :=
  (contDiff_const.add (contDiff_id.pow 2)).sqrt fun p ↦ (one_add_sq_pos p).ne'

/-- Smoothness (`C^∞`) of `fluxLimiter` on `ℝ`. -/
theorem contDiff_fluxLimiter : ContDiff ℝ ∞ fluxLimiter :=
  contDiff_id.div contDiff_sqrt_one_add_sq sqrt_one_add_sq_ne_zero

/-- Smoothness (`C^∞`) of `fluxLimiterDeriv` on `ℝ`. -/
theorem contDiff_fluxLimiterDeriv : ContDiff ℝ ∞ fluxLimiterDeriv :=
  contDiff_const.div (contDiff_sqrt_one_add_sq.pow 3) fun p ↦
    pow_ne_zero 3 (sqrt_one_add_sq_ne_zero p)

/-- Smoothness (`C^∞`) of `fluxLimiterDeriv2` on `ℝ`. -/
theorem contDiff_fluxLimiterDeriv2 : ContDiff ℝ ∞ fluxLimiterDeriv2 :=
  (contDiff_const.mul contDiff_id).neg.div (contDiff_sqrt_one_add_sq.pow 5) fun p ↦
    pow_ne_zero 5 (sqrt_one_add_sq_ne_zero p)

private lemma sqrt_3_4 : √(1 + (3 / 4 : ℝ) ^ 2) = 5 / 4 := by
  have h : (1 : ℝ) + (3 / 4) ^ 2 = (5 / 4) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

private lemma sqrt_4_3 : √(1 + (4 / 3 : ℝ) ^ 2) = 5 / 3 := by
  have h : (1 : ℝ) + (4 / 3) ^ 2 = (5 / 3) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

private lemma sqrt_12_5 : √(1 + (12 / 5 : ℝ) ^ 2) = 13 / 5 := by
  have h : (1 : ℝ) + (12 / 5) ^ 2 = (13 / 5) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

/-- Linear independence of `p`, `F(p)`, and `p F'(p)` over `ℝ`, proved via evaluation at the three
rational Pythagorean gradients `p = 3/4, 4/3, 12/5`. -/
theorem flux_three_term_indep {a b c : ℝ}
    (h : ∀ p : ℝ, a * p + b * fluxLimiter p + c * (p * fluxLimiterDeriv p) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h1 := h (3 / 4)
  have h2 := h (4 / 3)
  have h3 := h (12 / 5)
  rw [fluxLimiter_def, fluxLimiterDeriv_def, sqrt_3_4] at h1
  rw [fluxLimiter_def, fluxLimiterDeriv_def, sqrt_4_3] at h2
  rw [fluxLimiter_def, fluxLimiterDeriv_def, sqrt_12_5] at h3
  norm_num at h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Linear independence of `p F'(p)` and `F(p)` over `ℝ`: if
`a * (p * fluxLimiterDeriv p) + b * fluxLimiter p = 0` for all `p ∈ ℝ`, then `a = 0` and `b = 0`.
-/
theorem flux_linear_indep {a b : ℝ}
    (h : ∀ p : ℝ, a * (p * fluxLimiterDeriv p) + b * fluxLimiter p = 0) :
    a = 0 ∧ b = 0 := by
  have h3 : ∀ p : ℝ, 0 * p + b * fluxLimiter p + a * (p * fluxLimiterDeriv p) = 0 := fun p ↦ by
    linear_combination h p
  rcases flux_three_term_indep h3 with ⟨_, hb, ha⟩
  exact ⟨ha, hb⟩

/-- Linear independence of `1`, `p²`, and `p F(p) = p² / √(1 + p²)` over `ℝ`. -/
theorem flux_even_three_term_indep {a b c : ℝ}
    (h : ∀ p : ℝ, a + b * p ^ 2 + c * (p * fluxLimiter p) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h0 := h 0
  have h1 := h (3 / 4)
  have h2 := h (4 / 3)
  simp only [fluxLimiter_zero, mul_zero, sq, add_zero] at h0
  rw [fluxLimiter_def, sqrt_3_4] at h1
  rw [fluxLimiter_def, sqrt_4_3] at h2
  norm_num [h0] at h1 h2
  exact ⟨h0, by linarith, by linarith⟩

/-! ### 2. FLKS 2-jet system and classical divergence-form solutions -/

/-- Second-order 2-jet operator `Δ : SystemJet2 2 2 → (Fin 2 → ℝ)` of the `(1+1)`-dimensional
flux-limited Keller--Segel system (`z 0 = x`, `z 1 = t`, `w 0 = u`, `w 1 = v`):
- `Δ_0 = u_t - D u_{xx} + F(v_x) u_x + u F'(v_x) v_{xx} - r u (1 - u / K)`,
- `Δ_1 = τ v_t - v_{xx} + κ(t) v - u`. -/
noncomputable def flksJet2 (D τ r K : ℝ) (κ : ℝ → ℝ)
    (J : Manifold.SystemJet2 2 2) : Fin 2 → ℝ :=
  fun a ↦
    if a = 0 then
      J.2.2.1 0 1 - D * J.2.2.2 0 0 0 +
        fluxLimiter (J.2.2.1 1 0) * J.2.2.1 0 0 +
        J.2.1 0 * fluxLimiterDeriv (J.2.2.1 1 0) * J.2.2.2 1 0 0 -
        r * J.2.1 0 * (1 - J.2.1 0 / K)
    else
      τ * J.2.2.1 1 1 - J.2.2.2 1 0 0 + κ (J.1 1) * J.2.1 1 - J.2.1 0

/-- Definitional unfolding of `flksJet2`. -/
lemma flksJet2_def (D τ r K : ℝ) (κ : ℝ → ℝ) (J : Manifold.SystemJet2 2 2) :
    flksJet2 D τ r K κ J = fun a ↦
      if a = 0 then
        J.2.2.1 0 1 - D * J.2.2.2 0 0 0 +
          fluxLimiter (J.2.2.1 1 0) * J.2.2.1 0 0 +
          J.2.1 0 * fluxLimiterDeriv (J.2.2.1 1 0) * J.2.2.2 1 0 0 -
          r * J.2.1 0 * (1 - J.2.1 0 / K)
      else
        τ * J.2.2.1 1 1 - J.2.2.2 1 0 0 + κ (J.1 1) * J.2.1 1 - J.2.1 0 := by rfl

/-- Cell-density component `Δ_0` of `flksJet2`. -/
@[simp] lemma flksJet2_zero_apply (D τ r K : ℝ) (κ : ℝ → ℝ) (J : Manifold.SystemJet2 2 2) :
    flksJet2 D τ r K κ J 0 =
      J.2.2.1 0 1 - D * J.2.2.2 0 0 0 +
        fluxLimiter (J.2.2.1 1 0) * J.2.2.1 0 0 +
        J.2.1 0 * fluxLimiterDeriv (J.2.2.1 1 0) * J.2.2.2 1 0 0 -
        r * J.2.1 0 * (1 - J.2.1 0 / K) := by rfl

/-- Chemoattractant component `Δ_1` of `flksJet2`. -/
@[simp] lemma flksJet2_one_apply (D τ r K : ℝ) (κ : ℝ → ℝ) (J : Manifold.SystemJet2 2 2) :
    flksJet2 D τ r K κ J 1 =
      τ * J.2.2.1 1 1 - J.2.2.2 1 0 0 + κ (J.1 1) * J.2.1 1 - J.2.1 0 := by rfl

/-- `flksJet2 D τ r K κ J = 0` iff both equation components `0` and `1` vanish. -/
lemma flksJet2_eq_zero_iff (D τ r K : ℝ) (κ : ℝ → ℝ) (J : Manifold.SystemJet2 2 2) :
    flksJet2 D τ r K κ J = 0 ↔
      flksJet2 D τ r K κ J 0 = 0 ∧ flksJet2 D τ r K κ J 1 = 0 := by
  constructor
  · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨h0, h1⟩; funext a; match a with | 0 => exact h0 | 1 => exact h1

/-- Bundled two-component field `(z ↦ (u(x, t), v(x, t))) : (Fin 2 → ℝ) → (Fin 2 → ℝ)` from scalar
profiles `u, v : ℝ → ℝ → ℝ`. -/
def pairField (u v : ℝ → ℝ → ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun α ↦ if α = 0 then u (z 0) (z 1) else v (z 0) (z 1)

/-- First component `u(x, t)` of `pairField u v`. -/
@[simp] lemma pairField_zero_apply (u v : ℝ → ℝ → ℝ) (z : Fin 2 → ℝ) :
    pairField u v z 0 = u (z 0) (z 1) := by rfl

/-- Second component `v(x, t)` of `pairField u v`. -/
@[simp] lemma pairField_one_apply (u v : ℝ → ℝ → ℝ) (z : Fin 2 → ℝ) :
    pairField u v z 1 = v (z 0) (z 1) := by rfl

/-- Classical divergence-form PDE solution predicate on `ℝ × ℝ` for the flux-limited Keller--Segel
system:
`u_t = D u_{xx} - ∂_x(u F(v_x)) + r u (1 - u / K)` and `τ v_t = v_{xx} - κ(t) v + u`. -/
def IsClassicalFlksSolution (D τ r K : ℝ) (κ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t : ℝ,
    deriv (fun s ↦ u x s) t =
      D * deriv (fun y ↦ deriv (fun s ↦ u s t) y) x -
        deriv (fun y ↦ u y t * fluxLimiter (deriv (fun s ↦ v s t) y)) x +
        r * u x t * (1 - u x t / K)) ∧
  (∀ x t : ℝ,
    τ * deriv (fun s ↦ v x s) t =
      deriv (fun y ↦ deriv (fun s ↦ v s t) y) x - κ t * v x t + u x t)

/-- Definitional unfolding of `IsClassicalFlksSolution`. -/
lemma isClassicalFlksSolution_def (D τ r K : ℝ) (κ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) :
    IsClassicalFlksSolution D τ r K κ u v ↔
      (∀ x t : ℝ,
        deriv (fun s ↦ u x s) t =
          D * deriv (fun y ↦ deriv (fun s ↦ u s t) y) x -
            deriv (fun y ↦ u y t * fluxLimiter (deriv (fun s ↦ v s t) y)) x +
            r * u x t * (1 - u x t / K)) ∧
      (∀ x t : ℝ,
        τ * deriv (fun s ↦ v x s) t =
          deriv (fun y ↦ deriv (fun s ↦ v s t) y) x - κ t * v x t + u x t) := by rfl

private lemma spatialPartial_zero_scalar (g : ℝ → ℝ → ℝ) (x t : ℝ) :
    Manifold.spatialPartial (0 : Fin 2) (fun z : Fin 2 → ℝ ↦ g (z 0) (z 1)) ![x, t] =
      deriv (fun s ↦ g s t) x := by
  rw [Manifold.spatialPartial_def]
  let z₀ : Fin 2 → ℝ := ![x, t]
  let e₀ : Fin 2 → ℝ := Pi.single 0 1
  have heq : (fun τ_1 : ℝ ↦ g ((z₀ + τ_1 • e₀) 0) ((z₀ + τ_1 • e₀) 1)) =
      fun τ_1 ↦ g (x + τ_1) t := by
    funext s; simp [z₀, e₀]
  change deriv (fun τ_1 : ℝ ↦ g ((z₀ + τ_1 • e₀) 0) ((z₀ + τ_1 • e₀) 1)) 0 = _
  rw [heq, deriv_comp_const_add (fun s ↦ g s t) x 0, add_zero]

private lemma spatialPartial_one_scalar (g : ℝ → ℝ → ℝ) (x t : ℝ) :
    Manifold.spatialPartial (1 : Fin 2) (fun z : Fin 2 → ℝ ↦ g (z 0) (z 1)) ![x, t] =
      deriv (fun s ↦ g x s) t := by
  rw [Manifold.spatialPartial_def]
  let z₀ : Fin 2 → ℝ := ![x, t]
  let e₁ : Fin 2 → ℝ := Pi.single 1 1
  have heq : (fun τ_1 : ℝ ↦ g ((z₀ + τ_1 • e₁) 0) ((z₀ + τ_1 • e₁) 1)) =
      fun τ_1 ↦ g x (t + τ_1) := by
    funext s; simp [z₀, e₁]
  change deriv (fun τ_1 : ℝ ↦ g ((z₀ + τ_1 • e₁) 0) ((z₀ + τ_1 • e₁) 1)) 0 = _
  rw [heq, deriv_comp_const_add (fun s ↦ g x s) t 0, add_zero]

private lemma spatialPartial_zero_zero_scalar (g : ℝ → ℝ → ℝ) (x t : ℝ) :
    Manifold.spatialPartial (0 : Fin 2)
      (Manifold.spatialPartial (0 : Fin 2) (fun z : Fin 2 → ℝ ↦ g (z 0) (z 1))) ![x, t] =
      deriv (fun y ↦ deriv (fun s ↦ g s t) y) x := by
  have heq : Manifold.spatialPartial (0 : Fin 2) (fun z : Fin 2 → ℝ ↦ g (z 0) (z 1)) =
      fun z : Fin 2 → ℝ ↦ deriv (fun s ↦ g s (z 1)) (z 0) := by
    funext z
    have hz : z = ![z 0, z 1] := by ext i; fin_cases i <;> rfl
    conv_lhs => rw [hz]
    exact spatialPartial_zero_scalar g (z 0) (z 1)
  rw [heq, spatialPartial_zero_scalar (fun y s ↦ deriv (fun q ↦ g q s) y) x t]

/-- **Equivalence of 2-jet and divergence-form FLKS systems**: for spatially differentiable `u` and
`C²` `v` (specifically `x ↦ u x t` differentiable and `x ↦ deriv (s ↦ v s t) x` differentiable),
`flksJet2 D τ r K κ (sysJet2Ext (pairField u v) z) = 0` for all `z : Fin 2 → ℝ` if and only if
`IsClassicalFlksSolution D τ r K κ u v` holds. -/
theorem flksJet2_sysJet2Ext_pairField_eq_zero_iff (D τ r K : ℝ) (κ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ)
    (hu : ∀ x t, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hvx : ∀ x t, DifferentiableAt ℝ (fun y ↦ deriv (fun s ↦ v s t) y) x) :
    (∀ z : Fin 2 → ℝ, flksJet2 D τ r K κ (Manifold.sysJet2Ext (pairField u v) z) = 0) ↔
      IsClassicalFlksSolution D τ r K κ u v := by
  have hflux : ∀ x t : ℝ,
      deriv (fun y ↦ u y t * fluxLimiter (deriv (fun s ↦ v s t) y)) x =
        fluxLimiter (deriv (fun s ↦ v s t) x) * deriv (fun s ↦ u s t) x +
          u x t * fluxLimiterDeriv (deriv (fun s ↦ v s t) x) *
            deriv (fun y ↦ deriv (fun s ↦ v s t) y) x := fun x t ↦ by
    have hdf : HasDerivAt (fun y ↦ fluxLimiter (deriv (fun s ↦ v s t) y))
        (fluxLimiterDeriv (deriv (fun s ↦ v s t) x) *
          deriv (fun y ↦ deriv (fun s ↦ v s t) y) x) x :=
      (hasDerivAt_fluxLimiter _).comp x (hvx x t).hasDerivAt
    have hmul := ((hu x t).hasDerivAt.mul hdf).deriv
    change deriv (fun y ↦ u y t * fluxLimiter (deriv (fun s ↦ v s t) y)) x = _ at hmul
    rw [hmul]; ring
  rw [isClassicalFlksSolution_def]
  constructor
  · intro h
    refine ⟨fun x t ↦ ?_, fun x t ↦ ?_⟩
    · have h0 := congrFun (h ![x, t]) 0
      simp only [flksJet2_zero_apply, Manifold.sysJet2Ext_def, pairField_zero_apply,
        pairField_one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        spatialPartial_one_scalar, spatialPartial_zero_scalar,
        spatialPartial_zero_zero_scalar, Pi.zero_apply] at h0
      rw [hflux x t]; linarith
    · have h1 := congrFun (h ![x, t]) 1
      simp only [flksJet2_one_apply, Manifold.sysJet2Ext_def, pairField_zero_apply,
        pairField_one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        spatialPartial_one_scalar, spatialPartial_zero_zero_scalar, Pi.zero_apply] at h1
      linarith
  · rintro ⟨hu_eq, hv_eq⟩ z
    have hz : z = ![z 0, z 1] := by ext i; fin_cases i <;> rfl
    rw [hz, flksJet2_eq_zero_iff]
    refine ⟨?_, ?_⟩
    · simp only [flksJet2_zero_apply, Manifold.sysJet2Ext_def, pairField_zero_apply,
        pairField_one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        spatialPartial_one_scalar, spatialPartial_zero_scalar, spatialPartial_zero_zero_scalar]
      have := hu_eq (z 0) (z 1)
      rw [hflux (z 0) (z 1)] at this
      linarith
    · simp only [flksJet2_one_apply, Manifold.sysJet2Ext_def, pairField_zero_apply,
        pairField_one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        spatialPartial_one_scalar, spatialPartial_zero_zero_scalar]
      have := hv_eq (z 0) (z 1)
      linarith

/-! ### 3. Integrating factor, canonical generators, Lie brackets, and model subalgebras -/

/-- Decay integrating factor `Θ_κ(t) = exp(-(1 / τ) ∫_{t₀}^t κ(s) ds)`. -/
noncomputable def decayFactor (τ : ℝ) (κ : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  Real.exp (-(1 / τ) * ∫ s in t₀..t, κ s)

/-- Definitional unfolding of `decayFactor`. -/
lemma decayFactor_def (τ : ℝ) (κ : ℝ → ℝ) (t₀ t : ℝ) :
    decayFactor τ κ t₀ t = Real.exp (-(1 / τ) * ∫ s in t₀..t, κ s) := by rfl

/-- `decayFactor` is strictly positive everywhere. -/
lemma decayFactor_pos (τ : ℝ) (κ : ℝ → ℝ) (t₀ t : ℝ) : 0 < decayFactor τ κ t₀ t :=
  Real.exp_pos _

/-- `decayFactor` never vanishes. -/
lemma decayFactor_ne_zero (τ : ℝ) (κ : ℝ → ℝ) (t₀ t : ℝ) : decayFactor τ κ t₀ t ≠ 0 :=
  (decayFactor_pos τ κ t₀ t).ne'

/-- `decayFactor` evaluates to `1` at the reference time `t₀`. -/
@[simp] lemma decayFactor_self (τ : ℝ) (κ : ℝ → ℝ) (t₀ : ℝ) :
    decayFactor τ κ t₀ t₀ = 1 := by simp [decayFactor_def, intervalIntegral.integral_same]

/-- Pointwise derivative `HasDerivAt (decayFactor τ κ t₀) (-(κ t / τ) * decayFactor τ κ t₀ t) t`
for continuous `κ`. -/
theorem hasDerivAt_decayFactor (τ : ℝ) {κ : ℝ → ℝ} (hκ : Continuous κ) (t₀ t : ℝ) :
    HasDerivAt (decayFactor τ κ t₀) (-(κ t / τ) * decayFactor τ κ t₀ t) t := by
  have hint : HasDerivAt (fun s ↦ ∫ u in t₀..s, κ u) (κ t) t :=
    (intervalIntegral.integral_hasStrictDerivAt_right
      (hκ.intervalIntegrable t₀ t) (hκ.stronglyMeasurableAtFilter volume (𝓝 t))
      hκ.continuousAt).hasDerivAt
  have hexp := (hint.const_mul (-(1 / τ))).exp
  rw [show decayFactor τ κ t₀ = fun s ↦ Real.exp (-(1 / τ) * ∫ u in t₀..s, κ u) from
    funext (decayFactor_def τ κ t₀)]
  convert hexp using 1
  dsimp only; ring

/-- Derivative formula for `decayFactor` under continuity of `κ`. -/
lemma deriv_decayFactor (τ : ℝ) {κ : ℝ → ℝ} (hκ : Continuous κ) (t₀ t : ℝ) :
    deriv (decayFactor τ κ t₀) t = -(κ t / τ) * decayFactor τ κ t₀ t :=
  (hasDerivAt_decayFactor τ hκ t₀ t).deriv

/-- Linear homogeneous ODE `τ Θ_κ'(t) + κ(t) Θ_κ(t) = 0` for `τ ≠ 0` and continuous `κ`. -/
theorem decayFactor_ode {τ : ℝ} (hτ : τ ≠ 0) {κ : ℝ → ℝ} (hκ : Continuous κ) (t₀ t : ℝ) :
    τ * deriv (decayFactor τ κ t₀) t + κ t * decayFactor τ κ t₀ t = 0 := by
  rw [deriv_decayFactor τ hκ t₀ t]; field_simp [hτ]; ring

/-- Smoothness (`C^∞`) of the antiderivative `t ↦ ∫ s in t₀..t, κ s` when `κ` is smooth. -/
theorem contDiff_intervalIntegral_right {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (t₀ : ℝ) :
    ContDiff ℝ ∞ (fun t ↦ ∫ s in t₀..t, κ s) := by
  have hd : ∀ t, HasDerivAt (fun s ↦ ∫ u in t₀..s, κ u) (κ t) t := fun t ↦
    (intervalIntegral.integral_hasStrictDerivAt_right
      (hκ.continuous.intervalIntegrable t₀ t)
      (hκ.continuous.stronglyMeasurableAtFilter volume (𝓝 t))
      hκ.continuous.continuousAt).hasDerivAt
  have hderiv : deriv (fun s ↦ ∫ u in t₀..s, κ u) = κ := funext fun t ↦ (hd t).deriv
  exact contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hd t).differentiableAt, hderiv.symm ▸ hκ⟩

/-- Smoothness (`C^∞`) of `decayFactor τ κ t₀` when `κ` is smooth. -/
theorem contDiff_decayFactor (τ : ℝ) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (t₀ : ℝ) :
    ContDiff ℝ ∞ (decayFactor τ κ t₀) :=
  (contDiff_const.mul (contDiff_intervalIntegral_right hκ t₀)).exp

/-- Changing the reference point from `t₀` to `t₁` rescales `decayFactor` by a nonzero constant. -/
theorem decayFactor_change_basepoint (τ : ℝ) {κ : ℝ → ℝ} (hκ : Continuous κ) (t₀ t₁ t : ℝ) :
    decayFactor τ κ t₁ t =
      Real.exp ((1 / τ) * ∫ s in t₀..t₁, κ s) * decayFactor τ κ t₀ t := by
  rw [decayFactor_def, decayFactor_def, ← Real.exp_add]
  congr 1
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hκ.intervalIntegrable (μ := volume) t₀ t₁) (hκ.intervalIntegrable (μ := volume) t₁ t)
  linear_combination (-(1 / τ)) * hadd

/-- Closed form `decayFactor τ (fun _ ↦ κ₀) 0 t = exp(-(κ₀ * t / τ))` for constant decay. -/
@[simp] lemma decayFactor_const_zero (τ κ₀ t : ℝ) :
    decayFactor τ (fun _ ↦ κ₀) 0 t = Real.exp (-(κ₀ * t / τ)) := by
  rw [decayFactor_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  congr 1; ring

/-- Spatial translation generator `X₁ = ∂_x` in `SmoothSystemPdeVectorField 2 2`. -/
def spaceTransGen : Manifold.SmoothSystemPdeVectorField 2 2 :=
  Manifold.SmoothSystemPdeVectorField.indepTrans 2 0

/-- Time translation generator `X₃ = ∂_t` in `SmoothSystemPdeVectorField 2 2`. -/
def timeTransGen : Manifold.SmoothSystemPdeVectorField 2 2 :=
  Manifold.SmoothSystemPdeVectorField.indepTrans 2 1

/-- Pure `v`-translation generator `∂_v` in `SmoothSystemPdeVectorField 2 2`. -/
def depVTransGen : Manifold.SmoothSystemPdeVectorField 2 2 :=
  Manifold.SmoothSystemPdeVectorField.depTrans 2 1

private lemma contDiff_gaugeGen_profile (τ : ℝ) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (t₀ : ℝ) :
    ContDiff ℝ ∞ (fun z : Fin 2 → ℝ ↦
      decayFactor τ κ t₀ (z 1) • Pi.single (1 : Fin 2) (1 : ℝ)) :=
  (((contDiff_decayFactor τ hκ t₀).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff).smul
    contDiff_const)

/-- Time-dependent chemoattractant gauge generator `G_κ = Θ_κ(t) ∂_v`. -/
noncomputable def gaugeGen (τ : ℝ) (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ) (t₀ : ℝ) :
    Manifold.SmoothSystemPdeVectorField 2 2 :=
  Manifold.SmoothSystemPdeVectorField.fiberShift
    (fun z : Fin 2 → ℝ ↦ decayFactor τ κ t₀ (z 1) • Pi.single (1 : Fin 2) (1 : ℝ))
    (contDiff_gaugeGen_profile τ hκ t₀)

private lemma contDiff_constGaugeGen_profile (τ κ₀ : ℝ) :
    ContDiff ℝ ∞ (fun z : Fin 2 → ℝ ↦
      Real.exp (-(κ₀ * z 1 / τ)) • Pi.single (1 : Fin 2) (1 : ℝ)) :=
  ((((contDiff_const.mul
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff).div_const
    τ).neg.exp).smul contDiff_const)

/-- Constant-decay chemoattractant gauge generator `X₂ = exp(-κ₀ t / τ) ∂_v`. -/
noncomputable def constGaugeGen (τ κ₀ : ℝ) : Manifold.SmoothSystemPdeVectorField 2 2 :=
  Manifold.SmoothSystemPdeVectorField.fiberShift
    (fun z : Fin 2 → ℝ ↦ Real.exp (-(κ₀ * z 1 / τ)) • Pi.single (1 : Fin 2) (1 : ℝ))
    (contDiff_constGaugeGen_profile τ κ₀)

section GeneratorComponents
variable (τ κ₀ t₀ : ℝ) (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ) (z w : Fin 2 → ℝ)

/-- Underlying `xi` of `spaceTransGen`. -/
@[simp] lemma spaceTransGen_xi : spaceTransGen.toVectorField.xi z w = Pi.single 0 1 := by
  simp [spaceTransGen]
/-- Underlying `eta` of `spaceTransGen`. -/
@[simp] lemma spaceTransGen_eta : spaceTransGen.toVectorField.eta z w = 0 := by
  simp [spaceTransGen]
/-- Underlying `xi` of `timeTransGen`. -/
@[simp] lemma timeTransGen_xi : timeTransGen.toVectorField.xi z w = Pi.single 1 1 := by
  simp [timeTransGen]
/-- Underlying `eta` of `timeTransGen`. -/
@[simp] lemma timeTransGen_eta : timeTransGen.toVectorField.eta z w = 0 := by
  simp [timeTransGen]
/-- Underlying `xi` of `depVTransGen`. -/
@[simp] lemma depVTransGen_xi : depVTransGen.toVectorField.xi z w = 0 := by
  simp [depVTransGen]
/-- Underlying `eta` of `depVTransGen`. -/
@[simp] lemma depVTransGen_eta : depVTransGen.toVectorField.eta z w = Pi.single 1 1 := by
  simp [depVTransGen]
/-- Underlying `xi` of `gaugeGen`. -/
@[simp] lemma gaugeGen_xi : (gaugeGen τ κ hκ t₀).toVectorField.xi z w = 0 := by
  simp [gaugeGen]
/-- Underlying `eta` of `gaugeGen`. -/
@[simp] lemma gaugeGen_eta :
    (gaugeGen τ κ hκ t₀).toVectorField.eta z w =
      decayFactor τ κ t₀ (z 1) • Pi.single 1 1 := by
  simp [gaugeGen]
/-- Underlying `xi` of `constGaugeGen`. -/
@[simp] lemma constGaugeGen_xi : (constGaugeGen τ κ₀).toVectorField.xi z w = 0 := by
  simp [constGaugeGen]
/-- Underlying `eta` of `constGaugeGen`. -/
@[simp] lemma constGaugeGen_eta :
    (constGaugeGen τ κ₀).toVectorField.eta z w =
      Real.exp (-(κ₀ * z 1 / τ)) • Pi.single 1 1 := by
  simp [constGaugeGen]

end GeneratorComponents

/-- At `t₀ = 0` with constant `κ ≡ κ₀`, `gaugeGen` equals `constGaugeGen`. -/
@[simp] lemma gaugeGen_const_zero_eq (τ κ₀ : ℝ) :
    gaugeGen τ (fun _ ↦ κ₀) contDiff_const 0 = constGaugeGen τ κ₀ := by
  ext z w i <;> simp

/-- At `κ₀ = 0`, `constGaugeGen τ 0` reduces to `depVTransGen = ∂_v`. -/
@[simp] lemma constGaugeGen_zero (τ : ℝ) : constGaugeGen τ 0 = depVTransGen := by
  ext z w i <;> simp

/-- Changing the reference point `t₀` to `t₁` rescales `gaugeGen` by a positive scalar. -/
theorem gaugeGen_change_basepoint (τ : ℝ) (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ) (t₀ t₁ : ℝ) :
    gaugeGen τ κ hκ t₁ =
      Real.exp ((1 / τ) * ∫ s in t₀..t₁, κ s) • gaugeGen τ κ hκ t₀ := by
  ext z w i
  · simp
  · simp only [Manifold.SmoothSystemPdeVectorField.toVectorField_smul,
      Manifold.SystemPdeVectorField.smul_eta, gaugeGen_eta, Pi.smul_apply, smul_eq_mul,
      decayFactor_change_basepoint τ hκ.continuous t₀ t₁ (z 1)]
    ring

/-- `[∂_x, ∂_t] = 0`. -/
@[simp] theorem bracket_spaceTransGen_timeTransGen :
    ⁅spaceTransGen, timeTransGen⁆ = 0 := by
  ext z w k <;> simp [Manifold.SystemPdeVectorField.actionBase_def]

/-- `[∂_x, G_κ] = 0`: spatial translation commutes with the time-dependent gauge generator. -/
@[simp] theorem bracket_spaceTransGen_gaugeGen (τ : ℝ) (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (t₀ : ℝ) :
    ⁅spaceTransGen, gaugeGen τ κ hκ t₀⁆ = 0 := by
  ext z w k
  · simp [Manifold.SystemPdeVectorField.actionBase_def]
  · simp only [Manifold.SmoothSystemPdeVectorField.toVectorField_bracket,
      Manifold.SystemPdeVectorField.lieBracket_eta,
      Manifold.SmoothSystemPdeVectorField.toVectorField_zero,
      Manifold.SystemPdeVectorField.zero_eta, Pi.zero_apply]
    have hdiff1 := (((gaugeGen τ κ hκ t₀).isSmooth.contDiff_eta_coord k).differentiable
      (by simp)) (z, w)
    have hdiff2 := ((spaceTransGen.isSmooth.contDiff_eta_coord k).differentiable
      (by simp)) (z, w)
    rw [Manifold.SystemPdeVectorField.actionBase_eq_coord_sum _ hdiff1,
      Manifold.SystemPdeVectorField.actionBase_eq_coord_sum _ hdiff2]
    simp only [spaceTransGen_xi, spaceTransGen_eta, gaugeGen_xi, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, Fin.sum_univ_two, Fin.isValue, Pi.single_eq_same,
      one_mul, ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne]
    have hconst : (fun τ_1 : ℝ ↦ (gaugeGen τ κ hκ t₀).toVectorField.eta
        (z + τ_1 • Pi.single (0 : Fin 2) (1 : ℝ)) w k) =
        fun _ ↦ (gaugeGen τ κ hκ t₀).toVectorField.eta z w k := by
      funext s; simp
    rw [Manifold.sysIndepPartial_def, hconst, deriv_const]
    simp [Manifold.sysDepPartial_def]

/-- `[G_κ, ∂_x] = 0`. -/
@[simp] theorem bracket_gaugeGen_spaceTransGen (τ : ℝ) (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (t₀ : ℝ) :
    ⁅gaugeGen τ κ hκ t₀, spaceTransGen⁆ = 0 := by
  rw [← lie_skew, bracket_spaceTransGen_gaugeGen, neg_zero]

/-- `[∂_x, X₂] = 0` for the constant-decay gauge generator. -/
@[simp] theorem bracket_spaceTransGen_constGaugeGen (τ κ₀ : ℝ) :
    ⁅spaceTransGen, constGaugeGen τ κ₀⁆ = 0 := by
  rw [← gaugeGen_const_zero_eq, bracket_spaceTransGen_gaugeGen]

/-- `[X₂, ∂_x] = 0` for the constant-decay gauge generator. -/
@[simp] theorem bracket_constGaugeGen_spaceTransGen (τ κ₀ : ℝ) :
    ⁅constGaugeGen τ κ₀, spaceTransGen⁆ = 0 := by
  rw [← lie_skew, bracket_spaceTransGen_constGaugeGen, neg_zero]

/-- `[∂_t, G_κ] = -(κ(t) / τ) G_κ` at constant decay `κ ≡ κ₀`: specifically,
`⁅timeTransGen, constGaugeGen τ κ₀⁆ = -(κ₀ / τ) • constGaugeGen τ κ₀`. -/
@[simp] theorem bracket_timeTransGen_constGaugeGen (τ κ₀ : ℝ) :
    ⁅timeTransGen, constGaugeGen τ κ₀⁆ = -(κ₀ / τ) • constGaugeGen τ κ₀ := by
  ext z w k
  · simp [Manifold.SystemPdeVectorField.actionBase_def]
  · simp only [Manifold.SmoothSystemPdeVectorField.toVectorField_bracket,
      Manifold.SystemPdeVectorField.lieBracket_eta,
      Manifold.SmoothSystemPdeVectorField.toVectorField_smul,
      Manifold.SystemPdeVectorField.smul_eta, Pi.smul_apply, smul_eq_mul]
    have hdiff1 := (((constGaugeGen τ κ₀).isSmooth.contDiff_eta_coord k).differentiable
      (by simp)) (z, w)
    have hdiff2 := ((timeTransGen.isSmooth.contDiff_eta_coord k).differentiable
      (by simp)) (z, w)
    rw [Manifold.SystemPdeVectorField.actionBase_eq_coord_sum _ hdiff1,
      Manifold.SystemPdeVectorField.actionBase_eq_coord_sum _ hdiff2]
    simp only [timeTransGen_xi, timeTransGen_eta, constGaugeGen_xi, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, Fin.sum_univ_two, Fin.isValue, ne_eq, zero_ne_one,
      not_false_eq_true, Pi.single_eq_of_ne, Pi.single_eq_same, one_mul]
    rw [Manifold.sysIndepPartial_def]
    match k with
    | 0 => simp [Manifold.sysDepPartial_def]
    | 1 =>
      have heq : (fun s : ℝ ↦ (constGaugeGen τ κ₀).toVectorField.eta
          (z + s • Pi.single (1 : Fin 2) (1 : ℝ)) w 1) =
          fun s ↦ Real.exp (-(κ₀ * (z 1 + s) / τ)) := by
        funext s; simp
      rw [heq]
      have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-(κ₀ * (z 1 + s) / τ)))
          (-(κ₀ / τ) * Real.exp (-(κ₀ * z 1 / τ))) 0 := by
        have hlin : HasDerivAt (fun s : ℝ ↦ -(κ₀ * (z 1 + s) / τ)) (-(κ₀ / τ)) 0 := by
          have h1 : HasDerivAt (fun s : ℝ ↦ z 1 + s) 1 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_add (z 1)
          have h2 : HasDerivAt (fun s : ℝ ↦ κ₀ * (z 1 + s)) (κ₀ * 1) 0 := h1.const_mul κ₀
          convert (h2.div_const τ).neg using 1
          ring
        convert hlin.exp using 1
        simp [mul_comm]
      rw [hd.deriv]; simp [Manifold.sysDepPartial_def]

/-- `[X₂, X₃] = (κ₀ / τ) X₂` for the constant-decay gauge and time-translation generators. -/
@[simp] theorem bracket_constGaugeGen_timeTransGen (τ κ₀ : ℝ) :
    ⁅constGaugeGen τ κ₀, timeTransGen⁆ = (κ₀ / τ) • constGaugeGen τ κ₀ := by
  rw [← lie_skew, bracket_timeTransGen_constGaugeGen, neg_smul, neg_neg]

/-- `[∂_t, ∂_x] = 0`. -/
@[simp] theorem bracket_timeTransGen_spaceTransGen :
    ⁅timeTransGen, spaceTransGen⁆ = 0 := by
  rw [← lie_skew, bracket_spaceTransGen_timeTransGen, neg_zero]

/-- `[∂_x, ∂_v] = 0`. -/
@[simp] theorem bracket_spaceTransGen_depVTransGen :
    ⁅spaceTransGen, depVTransGen⁆ = 0 := by
  simpa using bracket_spaceTransGen_constGaugeGen (1 : ℝ) 0

/-- `[∂_v, ∂_x] = 0`. -/
@[simp] theorem bracket_depVTransGen_spaceTransGen :
    ⁅depVTransGen, spaceTransGen⁆ = 0 := by
  rw [← lie_skew, bracket_spaceTransGen_depVTransGen, neg_zero]

/-- `[∂_v, ∂_t] = 0`. -/
@[simp] theorem bracket_depVTransGen_timeTransGen :
    ⁅depVTransGen, timeTransGen⁆ = 0 := by
  simpa using bracket_constGaugeGen_timeTransGen (1 : ℝ) 0

/-- `[∂_t, ∂_v] = 0`. -/
@[simp] theorem bracket_timeTransGen_depVTransGen :
    ⁅timeTransGen, depVTransGen⁆ = 0 := by
  rw [← lie_skew, bracket_depVTransGen_timeTransGen, neg_zero]

/-- Generic 2D Lie subalgebra `𝔤^gen_κ = ⟨∂_x, G_κ⟩` of `SmoothSystemPdeVectorField 2 2`. -/
noncomputable def genericSymmetrySubalgebra (τ : ℝ) (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (t₀ : ℝ) : LieSubalgebra ℝ (Manifold.SmoothSystemPdeVectorField 2 2) where
  toSubmodule := Submodule.span ℝ {spaceTransGen, gaugeGen τ κ hκ t₀}
  lie_mem' {X Y} hX hY := by
    change X ∈ Submodule.span ℝ {spaceTransGen, gaugeGen τ κ hκ t₀} at hX
    change Y ∈ Submodule.span ℝ {spaceTransGen, gaugeGen τ κ hκ t₀} at hY
    change ⁅X, Y⁆ ∈ Submodule.span ℝ {spaceTransGen, gaugeGen τ κ hκ t₀}
    rw [Submodule.mem_span_pair] at hX hY
    rcases hX with ⟨a₁, b₁, rfl⟩
    rcases hY with ⟨a₂, b₂, rfl⟩
    simp [lie_add, add_lie, lie_smul, smul_lie]

/-- Membership in `genericSymmetrySubalgebra` as a linear combination of `∂_x` and `G_κ`. -/
lemma mem_genericSymmetrySubalgebra_iff (τ : ℝ) (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ) (t₀ : ℝ)
    (X : Manifold.SmoothSystemPdeVectorField 2 2) :
    X ∈ genericSymmetrySubalgebra τ κ hκ t₀ ↔
      ∃ a b : ℝ, a • spaceTransGen + b • gaugeGen τ κ hκ t₀ = X := by
  change X ∈ Submodule.span ℝ {spaceTransGen, gaugeGen τ κ hκ t₀} ↔ _
  exact Submodule.mem_span_pair

/-- `genericSymmetrySubalgebra` is an Abelian real Lie algebra (`[X₁, X₂] = 0`). -/
instance instIsLieAbelianGenericSymmetrySubalgebra (τ : ℝ) (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (t₀ : ℝ) : IsLieAbelian (genericSymmetrySubalgebra τ κ hκ t₀) := by
  constructor
  rintro ⟨X, hX⟩ ⟨Y, hY⟩
  ext1
  rw [mem_genericSymmetrySubalgebra_iff] at hX hY
  rcases hX with ⟨a₁, b₁, rfl⟩
  rcases hY with ⟨a₂, b₂, rfl⟩
  change ⁅a₁ • spaceTransGen + b₁ • gaugeGen τ κ hκ t₀,
    a₂ • spaceTransGen + b₂ • gaugeGen τ κ hκ t₀⁆ = 0
  simp [lie_add, add_lie, lie_smul, smul_lie]

/-- Linear independence of `(∂_x, G_κ)` in `SmoothSystemPdeVectorField 2 2`. -/
theorem linearIndependent_genericPair (τ : ℝ) (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ) (t₀ : ℝ) :
    LinearIndependent ℝ ![spaceTransGen, gaugeGen τ κ hκ t₀] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hxi : (∑ j : Fin 2, g j • ![spaceTransGen, gaugeGen τ κ hκ t₀] j).toVectorField.xi
      0 0 0 = 0 := by rw [hg]; rfl
  have heta : (∑ j : Fin 2, g j • ![spaceTransGen, gaugeGen τ κ hκ t₀] j).toVectorField.eta
      ![0, t₀] 0 1 = 0 := by rw [hg]; rfl
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Manifold.SmoothSystemPdeVectorField.toVectorField_add,
    Manifold.SmoothSystemPdeVectorField.toVectorField_smul,
    Manifold.SystemPdeVectorField.add_xi, Manifold.SystemPdeVectorField.smul_xi,
    Manifold.SystemPdeVectorField.add_eta, Manifold.SystemPdeVectorField.smul_eta,
    spaceTransGen_xi, spaceTransGen_eta, gaugeGen_xi, gaugeGen_eta, Pi.add_apply,
    Pi.smul_apply, Pi.zero_apply, Pi.single_eq_same, smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add, decayFactor_self] at hxi heta
  fin_cases i
  · exact hxi
  · exact heta

private noncomputable def genericSynthMap (τ : ℝ) (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ) (t₀ : ℝ) :
    (Fin 2 → ℝ) →ₗ[ℝ] genericSymmetrySubalgebra τ κ hκ t₀ where
  toFun c := ⟨c 0 • spaceTransGen + c 1 • gaugeGen τ κ hκ t₀,
    (mem_genericSymmetrySubalgebra_iff τ κ hκ t₀ _).mpr ⟨c 0, c 1, rfl⟩⟩
  map_add' c₁ c₂ := by ext1; simp [add_smul]; abel
  map_smul' r c := by ext1; simp [mul_smul, smul_add]

/-- Coordinate linear equivalence `genericSymmetrySubalgebra τ κ hκ t₀ ≃ₗ[ℝ] (Fin 2 → ℝ)`. -/
noncomputable def genericCoordEquiv (τ : ℝ) (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ) (t₀ : ℝ) :
    genericSymmetrySubalgebra τ κ hκ t₀ ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  (LinearEquiv.ofBijective (genericSynthMap τ κ hκ t₀) ⟨by
    intro c₁ c₂ hc
    have hsub : (c₁ - c₂) 0 • spaceTransGen + (c₁ - c₂) 1 • gaugeGen τ κ hκ t₀ = 0 := by
      have hval := congrArg Subtype.val hc
      dsimp [genericSynthMap] at hval
      simp only [Pi.sub_apply, sub_smul]
      rw [show c₁ 0 • spaceTransGen - c₂ 0 • spaceTransGen +
          (c₁ 1 • gaugeGen τ κ hκ t₀ - c₂ 1 • gaugeGen τ κ hκ t₀) =
          (c₁ 0 • spaceTransGen + c₁ 1 • gaugeGen τ κ hκ t₀) -
            (c₂ 0 • spaceTransGen + c₂ 1 • gaugeGen τ κ hκ t₀) by abel, hval, sub_self]
    have hsum : (∑ j : Fin 2, (c₁ - c₂) j • ![spaceTransGen, gaugeGen τ κ hκ t₀] j) = 0 := by
      simpa [Fin.sum_univ_two] using hsub
    have hli := Fintype.linearIndependent_iff.mp (linearIndependent_genericPair τ κ hκ t₀)
      (c₁ - c₂) hsum
    ext i; exact sub_eq_zero.mp (hli i), by
    rintro ⟨X, hX⟩
    rcases (mem_genericSymmetrySubalgebra_iff τ κ hκ t₀ X).mp hX with ⟨a, b, rfl⟩
    exact ⟨![a, b], by ext1; simp [genericSynthMap]⟩⟩).symm

/-- Canonical 2-element `ℝ`-basis `(X₁, X₂) = (∂_x, G_κ)` of `genericSymmetrySubalgebra`. -/
noncomputable def genericBasis (τ : ℝ) (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ) (t₀ : ℝ) :
    Module.Basis (Fin 2) ℝ (genericSymmetrySubalgebra τ κ hκ t₀) :=
  Module.Basis.ofEquivFun (genericCoordEquiv τ κ hκ t₀)

/-- First basis vector `(genericBasis 0).1 = spaceTransGen`. -/
@[simp] lemma coe_genericBasis_zero (τ : ℝ) (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ) (t₀ : ℝ) :
    ((genericBasis τ κ hκ t₀ 0 : genericSymmetrySubalgebra τ κ hκ t₀) :
      Manifold.SmoothSystemPdeVectorField 2 2) = spaceTransGen := by
  simp [genericBasis, Module.Basis.coe_ofEquivFun, genericCoordEquiv, genericSynthMap]

/-- Second basis vector `(genericBasis 1).1 = gaugeGen τ κ hκ t₀`. -/
@[simp] lemma coe_genericBasis_one (τ : ℝ) (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ) (t₀ : ℝ) :
    ((genericBasis τ κ hκ t₀ 1 : genericSymmetrySubalgebra τ κ hκ t₀) :
      Manifold.SmoothSystemPdeVectorField 2 2) = gaugeGen τ κ hκ t₀ := by
  simp [genericBasis, Module.Basis.coe_ofEquivFun, genericCoordEquiv, genericSynthMap]

/-- Constant-decay 3D Lie subalgebra `A^max_{κ₀} = ⟨∂_x, exp(-κ₀ t / τ) ∂_v, ∂_t⟩`. -/
noncomputable def constDecaySymmetrySubalgebra (τ κ₀ : ℝ) :
    LieSubalgebra ℝ (Manifold.SmoothSystemPdeVectorField 2 2) where
  toSubmodule := Submodule.span ℝ {spaceTransGen, constGaugeGen τ κ₀, timeTransGen}
  lie_mem' {X Y} hX hY := by
    change X ∈ Submodule.span ℝ {spaceTransGen, constGaugeGen τ κ₀, timeTransGen} at hX
    change Y ∈ Submodule.span ℝ {spaceTransGen, constGaugeGen τ κ₀, timeTransGen} at hY
    change ⁅X, Y⁆ ∈ Submodule.span ℝ {spaceTransGen, constGaugeGen τ κ₀, timeTransGen}
    have hmem : ∀ W ∈ Submodule.span ℝ ({spaceTransGen, constGaugeGen τ κ₀, timeTransGen} :
        Set (Manifold.SmoothSystemPdeVectorField 2 2)),
        ∃ a b c : ℝ, a • spaceTransGen + b • constGaugeGen τ κ₀ + c • timeTransGen = W := by
      intro W hW
      rw [Submodule.mem_span_insert] at hW
      rcases hW with ⟨a, Z, hZ, rfl⟩
      rw [Submodule.mem_span_pair] at hZ
      rcases hZ with ⟨b, c, rfl⟩
      exact ⟨a, b, c, by abel⟩
    rcases hmem X hX with ⟨a₁, b₁, c₁, rfl⟩
    rcases hmem Y hY with ⟨a₂, b₂, c₂, rfl⟩
    have hg_mem : constGaugeGen τ κ₀ ∈
        Submodule.span ℝ {spaceTransGen, constGaugeGen τ κ₀, timeTransGen} :=
      Submodule.subset_span (by simp)
    simp only [lie_add, add_lie, lie_smul, smul_lie, lie_self, smul_zero, add_zero, zero_add,
      bracket_spaceTransGen_constGaugeGen, bracket_constGaugeGen_spaceTransGen,
      bracket_spaceTransGen_timeTransGen, bracket_timeTransGen_spaceTransGen,
      bracket_timeTransGen_constGaugeGen, bracket_constGaugeGen_timeTransGen]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hg_mem)))
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hg_mem)))

/-- Membership in `constDecaySymmetrySubalgebra` as a linear combination of `(X₁, X₂, X₃)`. -/
lemma mem_constDecaySymmetrySubalgebra_iff (τ κ₀ : ℝ)
    (X : Manifold.SmoothSystemPdeVectorField 2 2) :
    X ∈ constDecaySymmetrySubalgebra τ κ₀ ↔
      ∃ a b c : ℝ, a • spaceTransGen + b • constGaugeGen τ κ₀ + c • timeTransGen = X := by
  change X ∈ Submodule.span ℝ {spaceTransGen, constGaugeGen τ κ₀, timeTransGen} ↔ _
  constructor
  · intro h
    rw [Submodule.mem_span_insert] at h
    rcases h with ⟨a, Z, hZ, rfl⟩
    rw [Submodule.mem_span_pair] at hZ
    rcases hZ with ⟨b, c, rfl⟩
    exact ⟨a, b, c, by abel⟩
  · rintro ⟨a, b, c, rfl⟩
    refine Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Linear independence of `(∂_x, exp(-κ₀ t / τ) ∂_v, ∂_t)` in `SmoothSystemPdeVectorField 2 2`. -/
theorem linearIndependent_constDecayTriple (τ κ₀ : ℝ) :
    LinearIndependent ℝ ![spaceTransGen, constGaugeGen τ κ₀, timeTransGen] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  let S := ∑ j : Fin 3, g j • ![spaceTransGen, constGaugeGen τ κ₀, timeTransGen] j
  have hxi0 : S.toVectorField.xi 0 0 0 = 0 := by dsimp [S]; rw [hg]; rfl
  have hxi1 : S.toVectorField.xi 0 0 1 = 0 := by dsimp [S]; rw [hg]; rfl
  have heta1 : S.toVectorField.eta 0 0 1 = 0 := by dsimp [S]; rw [hg]; rfl
  fin_cases i
  · simpa [S, Fin.sum_univ_three] using hxi0
  · simpa [S, Fin.sum_univ_three] using heta1
  · simpa [S, Fin.sum_univ_three] using hxi1

private noncomputable def constDecaySynthMap (τ κ₀ : ℝ) :
    (Fin 3 → ℝ) →ₗ[ℝ] constDecaySymmetrySubalgebra τ κ₀ where
  toFun c := ⟨c 0 • spaceTransGen + c 1 • constGaugeGen τ κ₀ + c 2 • timeTransGen,
    (mem_constDecaySymmetrySubalgebra_iff τ κ₀ _).mpr ⟨c 0, c 1, c 2, rfl⟩⟩
  map_add' c₁ c₂ := by ext1; simp [add_smul]; abel
  map_smul' r c := by ext1; simp [mul_smul, smul_add]

/-- Coordinate linear equivalence `constDecaySymmetrySubalgebra τ κ₀ ≃ₗ[ℝ] (Fin 3 → ℝ)`. -/
noncomputable def constDecayCoordEquiv (τ κ₀ : ℝ) :
    constDecaySymmetrySubalgebra τ κ₀ ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  (LinearEquiv.ofBijective (constDecaySynthMap τ κ₀) ⟨by
    intro c₁ c₂ hc
    have hsub : (c₁ - c₂) 0 • spaceTransGen + (c₁ - c₂) 1 • constGaugeGen τ κ₀ +
        (c₁ - c₂) 2 • timeTransGen = 0 := by
      have hval := congrArg Subtype.val hc
      dsimp [constDecaySynthMap] at hval
      simp only [Pi.sub_apply, sub_smul]
      rw [show c₁ 0 • spaceTransGen - c₂ 0 • spaceTransGen +
          (c₁ 1 • constGaugeGen τ κ₀ - c₂ 1 • constGaugeGen τ κ₀) +
          (c₁ 2 • timeTransGen - c₂ 2 • timeTransGen) =
          (c₁ 0 • spaceTransGen + c₁ 1 • constGaugeGen τ κ₀ + c₁ 2 • timeTransGen) -
            (c₂ 0 • spaceTransGen + c₂ 1 • constGaugeGen τ κ₀ + c₂ 2 • timeTransGen) by abel,
        hval, sub_self]
    have hsum :
        (∑ j : Fin 3, (c₁ - c₂) j • ![spaceTransGen, constGaugeGen τ κ₀, timeTransGen] j) = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hsub
    have hli := Fintype.linearIndependent_iff.mp (linearIndependent_constDecayTriple τ κ₀)
      (c₁ - c₂) hsum
    ext i; exact sub_eq_zero.mp (hli i), by
    rintro ⟨X, hX⟩
    rcases (mem_constDecaySymmetrySubalgebra_iff τ κ₀ X).mp hX with ⟨a, b, c, rfl⟩
    exact ⟨![a, b, c], by ext1; simp [constDecaySynthMap]⟩⟩).symm

/-- Canonical 3-element `ℝ`-basis `(X₁, X₂, X₃)` of `constDecaySymmetrySubalgebra τ κ₀`. -/
noncomputable def constDecayBasis (τ κ₀ : ℝ) :
    Module.Basis (Fin 3) ℝ (constDecaySymmetrySubalgebra τ κ₀) :=
  Module.Basis.ofEquivFun (constDecayCoordEquiv τ κ₀)

/-- First basis vector `(constDecayBasis 0).1 = spaceTransGen`. -/
@[simp] lemma coe_constDecayBasis_zero (τ κ₀ : ℝ) :
    ((constDecayBasis τ κ₀ 0 : constDecaySymmetrySubalgebra τ κ₀) :
      Manifold.SmoothSystemPdeVectorField 2 2) = spaceTransGen := by
  simp [constDecayBasis, Module.Basis.coe_ofEquivFun, constDecayCoordEquiv, constDecaySynthMap]

/-- Second basis vector `(constDecayBasis 1).1 = constGaugeGen τ κ₀`. -/
@[simp] lemma coe_constDecayBasis_one (τ κ₀ : ℝ) :
    ((constDecayBasis τ κ₀ 1 : constDecaySymmetrySubalgebra τ κ₀) :
      Manifold.SmoothSystemPdeVectorField 2 2) = constGaugeGen τ κ₀ := by
  simp [constDecayBasis, Module.Basis.coe_ofEquivFun, constDecayCoordEquiv, constDecaySynthMap]

/-- Third basis vector `(constDecayBasis 2).1 = timeTransGen`. -/
@[simp] lemma coe_constDecayBasis_two (τ κ₀ : ℝ) :
    ((constDecayBasis τ κ₀ 2 : constDecaySymmetrySubalgebra τ κ₀) :
      Manifold.SmoothSystemPdeVectorField 2 2) = timeTransGen := by
  simp [constDecayBasis, Module.Basis.coe_ofEquivFun, constDecayCoordEquiv, constDecaySynthMap]

/-- At `κ₀ = 0`, `constDecaySymmetrySubalgebra τ 0` is Abelian (`A^max_0 = ⟨∂_x, ∂_v, ∂_t⟩`). -/
instance instIsLieAbelianConstDecayZero (τ : ℝ) :
    IsLieAbelian (constDecaySymmetrySubalgebra τ 0) := by
  constructor
  rintro ⟨X, hX⟩ ⟨Y, hY⟩
  ext1
  rw [mem_constDecaySymmetrySubalgebra_iff] at hX hY
  rcases hX with ⟨a₁, b₁, c₁, rfl⟩
  rcases hY with ⟨a₂, b₂, c₂, rfl⟩
  change ⁅a₁ • spaceTransGen + b₁ • constGaugeGen τ 0 + c₁ • timeTransGen,
    a₂ • spaceTransGen + b₂ • constGaugeGen τ 0 + c₂ • timeTransGen⁆ = 0
  simp [lie_add, add_lie, lie_smul, smul_lie]

/-- Basis coordinate representation of `a • X₁ + b • X₂` in `genericBasis`. -/
@[simp] lemma genericBasis_repr_linearComb (τ : ℝ) (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (t₀ a b : ℝ) (hmem : a • spaceTransGen + b • gaugeGen τ κ hκ t₀ ∈
      genericSymmetrySubalgebra τ κ hκ t₀) :
    ((genericBasis τ κ hκ t₀).repr ⟨a • spaceTransGen + b • gaugeGen τ κ hκ t₀, hmem⟩ :
      Fin 2 → ℝ) = ![a, b] := by
  have heq : genericCoordEquiv τ κ hκ t₀ ⟨a • spaceTransGen + b • gaugeGen τ κ hκ t₀, hmem⟩ =
      ![a, b] := by
    apply (genericCoordEquiv τ κ hκ t₀).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    ext1; simp [genericCoordEquiv, genericSynthMap]
  funext i
  rw [genericBasis, Module.Basis.ofEquivFun_repr_apply, heq]

/-- Basis coordinate representation of `a • X₁ + b • X₂ + c • X₃` in `constDecayBasis`. -/
@[simp] lemma constDecayBasis_repr_linearComb (τ κ₀ a b c : ℝ)
    (hmem : a • spaceTransGen + b • constGaugeGen τ κ₀ + c • timeTransGen ∈
      constDecaySymmetrySubalgebra τ κ₀) :
    ((constDecayBasis τ κ₀).repr
      ⟨a • spaceTransGen + b • constGaugeGen τ κ₀ + c • timeTransGen, hmem⟩ : Fin 3 → ℝ) =
      ![a, b, c] := by
  have heq : constDecayCoordEquiv τ κ₀
      ⟨a • spaceTransGen + b • constGaugeGen τ κ₀ + c • timeTransGen, hmem⟩ = ![a, b, c] := by
    apply (constDecayCoordEquiv τ κ₀).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    ext1; simp [constDecayCoordEquiv, constDecaySynthMap]
  funext i
  rw [constDecayBasis, Module.Basis.ofEquivFun_repr_apply, heq]

end Papers.arxiv_2605_21394
