module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanley Rabinowitz, "The Probability That
   the Incenter of a Triangle Lies in a Random Diameter Disk", arXiv:2608.27491 (v1),
   https://arxiv.org/abs/2608.27491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27491.ArtanhBounds
public import Papers.arxiv_2608_27491.Gamma
public import Papers.arxiv_2608_27491.RolleFourth

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Superadditivity of the Angle Excess Function `f(θ)`

This module formalizes the midpoint inequality (`\label{lem:midpoint}`), one-variable
superadditivity (`\label{lem:superadd}`), and the angle-sum form of the main `Γ` triangle
inequality (`\label{prop:Gammaineq}`) from Stanley Rabinowitz, *The Probability That the Incenter
of a Triangle Lies in a Random Diameter Disk* (`arXiv:2608.27491v1`):

* `angleExcess` (`f`): the one-variable angle excess
  `f(θ) = 1 - κ - Γ(cos θ) + κ * cos θ`, satisfying `f(0) = 0`, the reflection symmetry
  `f(π - θ) = 2 * (1 - κ) - f(θ)`, continuity on `[0, π]`, and `C^∞` smoothness on `(0, π)`.
* `angleExcess_two_mul_ge` and `angleExcess_two_mul_eq_iff` (`\label{lem:midpoint}`): for
  `0 < t < π / 2`, `2 * f(t) ≤ f(2 * t)` with equality if and only if `t = π / 3`.
* `iteratedDeriv_four_angleExcess_pos` and `strictAntiOn_iteratedDeriv_four_angleExcess`: the
  positive cosine power series expansion of `f⁽⁴⁾(θ)` on `(0, π / 2)` together with the odd
  reflection `f⁽⁴⁾(π - θ) = -f⁽⁴⁾(θ)` on `(0, π)`.
* `angleExcess_add_ge` and `angleExcess_add_eq_iff` (`\label{lem:superadd}`): for `a, b > 0` with
  `a + b < π`, `f(a) + f(b) ≤ f(a + b)` with equality if and only if `a = b = π / 3`.
* `sum_gamma_cos_ge_of_angle_sum` and `sum_gamma_cos_eq_iff_of_angle_sum`
  (`\label{prop:Gammaineq}`): for positive triangle angles `A + B + C = π`,
  `1 + κ * (cos A + cos B + cos C - 1) ≤ Γ(cos A) + Γ(cos B) + Γ(cos C)` with equality if and
  only if `A = B = C = π / 3`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2608_27491

open Filter Set
open scoped Topology

/-! ### Definition and Basic Properties of the Angle Excess `f(θ)` -/

/-- The angle excess function `f(θ) = 1 - κ - Γ(cos θ) + κ * cos θ` (`\eqref{eq:fdef}`). -/
noncomputable def angleExcess (θ : ℝ) : ℝ :=
  1 - kappa - gamma (Real.cos θ) + kappa * Real.cos θ

/-- Definitional unfolding of `angleExcess`. -/
theorem angleExcess_def (θ : ℝ) :
    angleExcess θ = 1 - kappa - gamma (Real.cos θ) + kappa * Real.cos θ :=
  rfl

/-- `angleExcess` vanishes at `0` (`\eqref{eq:fzero}`). -/
@[simp]
theorem angleExcess_zero : angleExcess 0 = 0 := by
  simp [angleExcess_def]

/-- Reflection symmetry `f(π - θ) = 2 * (1 - κ) - f(θ)` (`\eqref{eq:fsym}`). -/
theorem angleExcess_pi_sub (θ : ℝ) :
    angleExcess (Real.pi - θ) = 2 * (1 - kappa) - angleExcess θ := by
  simp only [angleExcess_def, Real.cos_pi_sub, gamma_neg]
  ring

private lemma cos_mem_Ioo_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    Real.cos θ ∈ Ioo (-1 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · have hlt := Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
    simpa [Real.cos_pi] using hlt
  · have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
    simpa [Real.cos_zero] using hlt

/-- `angleExcess` is continuous on the closed interval `[0, π]`. -/
theorem continuousOn_angleExcess_Icc : ContinuousOn angleExcess (Icc (0 : ℝ) Real.pi) := by
  have hmap : MapsTo Real.cos (Icc (0 : ℝ) Real.pi) (Icc (-1 : ℝ) 1) := fun θ _ =>
    ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hcomp : ContinuousOn (fun θ : ℝ => gamma (Real.cos θ)) (Icc (0 : ℝ) Real.pi) :=
    continuousOn_gamma_Icc.comp Real.continuous_cos.continuousOn hmap
  refine (continuousOn_const.sub hcomp).add ?_
  fun_prop

/-- `angleExcess` is infinitely differentiable (`C^∞`) on `(0, π)`. -/
theorem contDiffOn_angleExcess_Ioo : ContDiffOn ℝ ⊤ angleExcess (Ioo (0 : ℝ) Real.pi) := by
  have hmap : MapsTo Real.cos (Ioo (0 : ℝ) Real.pi) (Ioo (-1 : ℝ) 1) := fun _ hθ =>
    cos_mem_Ioo_of_mem_Ioo hθ
  have hcomp : ContDiffOn ℝ ⊤ (fun θ : ℝ => gamma (Real.cos θ)) (Ioo (0 : ℝ) Real.pi) :=
    contDiffOn_gamma_Ioo.comp Real.contDiff_cos.contDiffOn hmap
  refine (contDiffOn_const.sub hcomp).add ?_
  fun_prop

/-! ### Midpoint Inequality (`\label{lem:midpoint}`) -/

private lemma angleExcess_two_mul_sub (t : ℝ) :
    angleExcess (2 * t) - 2 * angleExcess t = auxH (Real.cos t) := by
  have hcos2 : Real.cos (2 * t) = -(1 - 2 * Real.cos t ^ 2) := by
    rw [Real.cos_two_mul]
    ring
  rw [angleExcess_def, angleExcess_def, auxH_def, hcos2, gamma_neg]
  ring

/-- Midpoint inequality (`\label{lem:midpoint}`): for `0 < t < π / 2`,
`2 * angleExcess t ≤ angleExcess (2 * t)`. -/
theorem angleExcess_two_mul_ge {t : ℝ} (ht0 : 0 < t) (htπ : t < Real.pi / 2) :
    2 * angleExcess t ≤ angleExcess (2 * t) := by
  have hu0 : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, htπ⟩
  have hu1 : Real.cos t < 1 := (cos_mem_Ioo_of_mem_Ioo ⟨ht0, by linarith⟩).2
  have hH : 0 ≤ auxH (Real.cos t) := auxH_nonneg hu0 hu1
  linarith [angleExcess_two_mul_sub t]

/-- Equality characterization in the midpoint inequality (`\label{lem:midpoint}`): for
`0 < t < π / 2`, `angleExcess (2 * t) = 2 * angleExcess t` if and only if `t = π / 3`. -/
theorem angleExcess_two_mul_eq_iff {t : ℝ} (ht0 : 0 < t) (htπ : t < Real.pi / 2) :
    angleExcess (2 * t) = 2 * angleExcess t ↔ t = Real.pi / 3 := by
  have hu0 : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, htπ⟩
  have hu1 : Real.cos t < 1 := (cos_mem_Ioo_of_mem_Ioo ⟨ht0, by linarith⟩).2
  have hsub : angleExcess (2 * t) = 2 * angleExcess t ↔ auxH (Real.cos t) = 0 := by
    have := angleExcess_two_mul_sub t
    constructor <;> intro h <;> linarith
  rw [hsub, auxH_eq_zero_iff hu0 hu1]
  refine ⟨fun hcos => ?_, fun ht => by rw [ht, Real.cos_pi_div_three]⟩
  have hpi3 : Real.pi / 3 ∈ Icc (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have ht_icc : t ∈ Icc (0 : ℝ) Real.pi := ⟨ht0.le, by linarith⟩
  rw [← Real.cos_pi_div_three] at hcos
  exact Real.strictAntiOn_cos.injOn ht_icc hpi3 hcos

/-! ### Fourth Derivative of `angleExcess` and Its Cosine Power Series -/

private lemma iteratedDeriv_four_comp_sub {φ : ℝ → ℝ} {s x : ℝ}
    (hφ : ContDiffOn ℝ ⊤ φ (Ioo (0 : ℝ) Real.pi))
    (hx : x ∈ Ioo (0 : ℝ) s) (hs : s ≤ Real.pi) :
    iteratedDeriv 4 (fun t : ℝ => φ (s - t)) x = iteratedDeriv 4 φ (s - x) := by
  have hopen : IsOpen (Ioo (0 : ℝ) Real.pi) := isOpen_Ioo
  have hdiff : ∀ k ≤ 3, DifferentiableOn ℝ (iteratedDeriv k φ) (Ioo (0 : ℝ) Real.pi) :=
    fun k _ => differentiableOn_iteratedDeriv_of_contDiffOn hopen hφ (WithTop.coe_lt_top (k : ℕ∞))
  have hs_sub : ∀ y ∈ Ioo (0 : ℝ) s, s - y ∈ Ioo (0 : ℝ) Real.pi := fun y hy =>
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h1 : ∀ y ∈ Ioo (0 : ℝ) s,
      iteratedDeriv 1 (fun t : ℝ => φ (s - t)) y = -iteratedDeriv 1 φ (s - y) := by
    intro y hy
    have hd : HasDerivAt φ (deriv φ (s - y)) (s - y) :=
      ((hdiff 0 (by omega)).differentiableAt (hopen.mem_nhds (hs_sub y hy))).hasDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => φ (s - t)) (deriv φ (s - y) * (-1)) y :=
      hd.comp y ((hasDerivAt_id y).const_sub s)
    rw [iteratedDeriv_one, iteratedDeriv_one, hcomp.deriv]
    ring
  have h2 : ∀ y ∈ Ioo (0 : ℝ) s,
      iteratedDeriv 2 (fun t : ℝ => φ (s - t)) y = iteratedDeriv 2 φ (s - y) := by
    intro y hy
    have hev : iteratedDeriv 1 (fun t : ℝ => φ (s - t)) =ᶠ[𝓝 y]
        fun t : ℝ => -iteratedDeriv 1 φ (s - t) :=
      eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy) h1
    have hd : HasDerivAt (iteratedDeriv 1 φ) (deriv (iteratedDeriv 1 φ) (s - y)) (s - y) :=
      ((hdiff 1 (by omega)).differentiableAt (hopen.mem_nhds (hs_sub y hy))).hasDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => -iteratedDeriv 1 φ (s - t))
        (-(deriv (iteratedDeriv 1 φ) (s - y) * (-1))) y :=
      (hd.comp y ((hasDerivAt_id y).const_sub s)).neg
    rw [iteratedDeriv_succ, hev.deriv_eq, hcomp.deriv]
    simp [iteratedDeriv_succ]
  have h3 : ∀ y ∈ Ioo (0 : ℝ) s,
      iteratedDeriv 3 (fun t : ℝ => φ (s - t)) y = -iteratedDeriv 3 φ (s - y) := by
    intro y hy
    have hev : iteratedDeriv 2 (fun t : ℝ => φ (s - t)) =ᶠ[𝓝 y]
        fun t : ℝ => iteratedDeriv 2 φ (s - t) :=
      eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy) h2
    have hd : HasDerivAt (iteratedDeriv 2 φ) (deriv (iteratedDeriv 2 φ) (s - y)) (s - y) :=
      ((hdiff 2 (by omega)).differentiableAt (hopen.mem_nhds (hs_sub y hy))).hasDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => iteratedDeriv 2 φ (s - t))
        (deriv (iteratedDeriv 2 φ) (s - y) * (-1)) y :=
      hd.comp y ((hasDerivAt_id y).const_sub s)
    rw [iteratedDeriv_succ, hev.deriv_eq, hcomp.deriv]
    simp [iteratedDeriv_succ]
  have hev3 : iteratedDeriv 3 (fun t : ℝ => φ (s - t)) =ᶠ[𝓝 x]
      fun t : ℝ => -iteratedDeriv 3 φ (s - t) :=
    eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) h3
  have hd3 : HasDerivAt (iteratedDeriv 3 φ) (deriv (iteratedDeriv 3 φ) (s - x)) (s - x) :=
    ((hdiff 3 (by omega)).differentiableAt (hopen.mem_nhds (hs_sub x hx))).hasDerivAt
  have hcomp3 : HasDerivAt (fun t : ℝ => -iteratedDeriv 3 φ (s - t))
      (-(deriv (iteratedDeriv 3 φ) (s - x) * (-1))) x :=
    (hd3.comp x ((hasDerivAt_id x).const_sub s)).neg
  rw [iteratedDeriv_succ, hev3.deriv_eq, hcomp3.deriv]
  simp [iteratedDeriv_succ]

private lemma iteratedDeriv_four_const_sub {φ : ℝ → ℝ} (c : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) Real.pi) (hφ : ContDiffOn ℝ ⊤ φ (Ioo (0 : ℝ) Real.pi)) :
    iteratedDeriv 4 (fun t : ℝ => c - φ t) x = -iteratedDeriv 4 φ x := by
  have hopen : IsOpen (Ioo (0 : ℝ) Real.pi) := isOpen_Ioo
  have hdiff : ∀ k ≤ 3, DifferentiableOn ℝ (iteratedDeriv k φ) (Ioo (0 : ℝ) Real.pi) :=
    fun k _ => differentiableOn_iteratedDeriv_of_contDiffOn hopen hφ (WithTop.coe_lt_top (k : ℕ∞))
  have h1 : ∀ y ∈ Ioo (0 : ℝ) Real.pi,
      iteratedDeriv 1 (fun t : ℝ => c - φ t) y = -iteratedDeriv 1 φ y := by
    intro y hy
    have hd := ((hdiff 0 (by omega)).differentiableAt (hopen.mem_nhds hy)).hasDerivAt
    rw [iteratedDeriv_one, iteratedDeriv_one]
    exact (hd.const_sub c).deriv
  have h2 : ∀ y ∈ Ioo (0 : ℝ) Real.pi,
      iteratedDeriv 2 (fun t : ℝ => c - φ t) y = -iteratedDeriv 2 φ y := by
    intro y hy
    have hev : iteratedDeriv 1 (fun t : ℝ => c - φ t) =ᶠ[𝓝 y] fun t : ℝ => -iteratedDeriv 1 φ t :=
      eventuallyEq_of_mem (hopen.mem_nhds hy) h1
    have hd := ((hdiff 1 (by omega)).differentiableAt (hopen.mem_nhds hy)).hasDerivAt
    have hneg : deriv (fun t : ℝ => -iteratedDeriv 1 φ t) y = -deriv (iteratedDeriv 1 φ) y :=
      hd.neg.deriv
    rw [iteratedDeriv_succ, hev.deriv_eq, hneg]
    simp [iteratedDeriv_succ]
  have h3 : ∀ y ∈ Ioo (0 : ℝ) Real.pi,
      iteratedDeriv 3 (fun t : ℝ => c - φ t) y = -iteratedDeriv 3 φ y := by
    intro y hy
    have hev : iteratedDeriv 2 (fun t : ℝ => c - φ t) =ᶠ[𝓝 y] fun t : ℝ => -iteratedDeriv 2 φ t :=
      eventuallyEq_of_mem (hopen.mem_nhds hy) h2
    have hd := ((hdiff 2 (by omega)).differentiableAt (hopen.mem_nhds hy)).hasDerivAt
    have hneg : deriv (fun t : ℝ => -iteratedDeriv 2 φ t) y = -deriv (iteratedDeriv 2 φ) y :=
      hd.neg.deriv
    rw [iteratedDeriv_succ, hev.deriv_eq, hneg]
    simp [iteratedDeriv_succ]
  have hev3 : iteratedDeriv 3 (fun t : ℝ => c - φ t) =ᶠ[𝓝 x] fun t : ℝ => -iteratedDeriv 3 φ t :=
    eventuallyEq_of_mem (hopen.mem_nhds hx) h3
  have hd3 := ((hdiff 3 (by omega)).differentiableAt (hopen.mem_nhds hx)).hasDerivAt
  have hneg3 : deriv (fun t : ℝ => -iteratedDeriv 3 φ t) x = -deriv (iteratedDeriv 3 φ) x :=
    hd3.neg.deriv
  rw [iteratedDeriv_succ, hev3.deriv_eq, hneg3]
  simp [iteratedDeriv_succ]

/-- Odd reflection symmetry of the fourth derivative (`\eqref{eq:f4sym}`):
`iteratedDeriv 4 angleExcess (π - θ) = -iteratedDeriv 4 angleExcess θ` for `0 < θ < π`. -/
theorem iteratedDeriv_four_angleExcess_pi_sub {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    iteratedDeriv 4 angleExcess (Real.pi - θ) = -iteratedDeriv 4 angleExcess θ := by
  have hfun : (fun t : ℝ => angleExcess (Real.pi - t)) =
      (fun t : ℝ => 2 * (1 - kappa) - angleExcess t) :=
    funext angleExcess_pi_sub
  have h1 := iteratedDeriv_four_comp_sub contDiffOn_angleExcess_Ioo ⟨hθ0, hθπ⟩ le_rfl
  have h2 := iteratedDeriv_four_const_sub (2 * (1 - kappa)) ⟨hθ0, hθπ⟩ contDiffOn_angleExcess_Ioo
  rw [hfun] at h1
  linarith

/-- The fourth derivative of `angleExcess` vanishes at `π / 2`. -/
theorem iteratedDeriv_four_angleExcess_pi_div_two :
    iteratedDeriv 4 angleExcess (Real.pi / 2) = 0 := by
  have h0 : 0 < Real.pi / 2 := by positivity
  have hπ : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have hsym := iteratedDeriv_four_angleExcess_pi_sub h0 hπ
  have heq : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
  rw [heq] at hsym
  linarith

/-! ### Closed Form and Cosine Power Series of `f⁽⁴⁾(θ)` on `(0, π / 2)` -/

private noncomputable def gDeriv1 (t : ℝ) : ℝ :=
  2 * (Real.artanh t - t) / t ^ 3

private noncomputable def gDeriv2 (t : ℝ) : ℝ :=
  2 * (3 - 2 * t ^ 2) / (t ^ 3 * (1 - t ^ 2)) - 6 / t ^ 4 * Real.artanh t

private noncomputable def gDeriv3 (t : ℝ) : ℝ :=
  24 / t ^ 5 * Real.artanh t - 4 * (3 * t ^ 4 - 10 * t ^ 2 + 6) / (t ^ 4 * (1 - t ^ 2) ^ 2)

private noncomputable def gDeriv4 (t : ℝ) : ℝ :=
  8 * (15 - 40 * t ^ 2 + 33 * t ^ 4 - 6 * t ^ 6) / (t ^ 5 * (1 - t ^ 2) ^ 3) -
    120 / t ^ 6 * Real.artanh t

private lemma hasDerivAt_gDeriv1 {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1 \ {0}) :
    HasDerivAt gDeriv1 (gDeriv2 t) t := by
  have ht0 : t ≠ 0 := ht.2
  have h1t2 : 1 - t ^ 2 ≠ 0 := (by nlinarith [ht.1.1, ht.1.2] : (0 : ℝ) < 1 - t ^ 2).ne'
  have hnum : HasDerivAt (fun x : ℝ => 2 * (Real.artanh x - x)) (2 * ((1 - t ^ 2)⁻¹ - 1)) t :=
    ((Real.hasDerivAt_artanh ht.1).sub (hasDerivAt_id t)).const_mul 2
  have hden : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t :=
    (hasDerivAt_pow 3 t).congr_deriv (by ring)
  refine (hnum.div hden (pow_ne_zero 3 ht0)).congr_deriv ?_
  dsimp [gDeriv2]
  field_simp [ht0, h1t2]
  ring

private lemma hasDerivAt_gDeriv2 {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1 \ {0}) :
    HasDerivAt gDeriv2 (gDeriv3 t) t := by
  have ht0 : t ≠ 0 := ht.2
  have h1t2 : 1 - t ^ 2 ≠ 0 := (by nlinarith [ht.1.1, ht.1.2] : (0 : ℝ) < 1 - t ^ 2).ne'
  have hnum1 : HasDerivAt (fun x : ℝ => 2 * (3 - 2 * x ^ 2)) (-8 * t) t :=
    ((((hasDerivAt_pow 2 t).const_mul 2).const_sub 3).const_mul 2).congr_deriv (by ring)
  have hden1 :
      HasDerivAt (fun x : ℝ => x ^ 3 * (1 - x ^ 2))
        (3 * t ^ 2 * (1 - t ^ 2) + t ^ 3 * (-2 * t)) t :=
    ((hasDerivAt_pow 3 t).congr_deriv (by ring)).mul
      (((hasDerivAt_pow 2 t).const_sub 1).congr_deriv (by ring))
  have h1 := hnum1.div hden1 (mul_ne_zero (pow_ne_zero 3 ht0) h1t2)
  have h2a := (hasDerivAt_const t (6 : ℝ)).div (hasDerivAt_pow 4 t) (pow_ne_zero 4 ht0)
  refine (h1.sub (h2a.mul (Real.hasDerivAt_artanh ht.1))).congr_deriv ?_
  dsimp [gDeriv3]
  field_simp [ht0, h1t2]
  ring

private lemma hasDerivAt_gDeriv3 {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1 \ {0}) :
    HasDerivAt gDeriv3 (gDeriv4 t) t := by
  have ht0 : t ≠ 0 := ht.2
  have h1t2 : 1 - t ^ 2 ≠ 0 := (by nlinarith [ht.1.1, ht.1.2] : (0 : ℝ) < 1 - t ^ 2).ne'
  have h1a := (hasDerivAt_const t (24 : ℝ)).div (hasDerivAt_pow 5 t) (pow_ne_zero 5 ht0)
  have hnum2 :
      HasDerivAt (fun x : ℝ => 4 * (3 * x ^ 4 - 10 * x ^ 2 + 6))
        (4 * (12 * t ^ 3 - 20 * t)) t :=
    ((((((hasDerivAt_pow 4 t).const_mul 3).sub
      ((hasDerivAt_pow 2 t).const_mul 10)).add_const 6).const_mul 4)).congr_deriv (by ring)
  have hb0 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t :=
    ((hasDerivAt_pow 2 t).const_sub 1).congr_deriv (by ring)
  have hb : HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ 2) (2 * (1 - t ^ 2) * (-2 * t)) t := by
    have hmul : HasDerivAt (fun x : ℝ => (1 - x ^ 2) * (1 - x ^ 2))
        ((-2 * t) * (1 - t ^ 2) + (1 - t ^ 2) * (-2 * t)) t := hb0.mul hb0
    simpa only [← sq] using hmul.congr_deriv (by ring)
  have hp4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * t ^ 3) t :=
    (hasDerivAt_pow 4 t).congr_deriv (by norm_num)
  have h2 := hnum2.div (hp4.mul hb) (mul_ne_zero (pow_ne_zero 4 ht0) (pow_ne_zero 2 h1t2))
  refine ((h1a.mul (Real.hasDerivAt_artanh ht.1)).sub h2).congr_deriv ?_
  dsimp [gDeriv4]
  field_simp [ht0, h1t2]
  ring

private noncomputable def fDeriv1 (θ : ℝ) : ℝ :=
  Real.sin θ * (gDeriv1 (Real.cos θ) - kappa)

private noncomputable def fDeriv2 (θ : ℝ) : ℝ :=
  Real.cos θ * (gDeriv1 (Real.cos θ) - kappa) - Real.sin θ ^ 2 * gDeriv2 (Real.cos θ)

private noncomputable def fDeriv3 (θ : ℝ) : ℝ :=
  -Real.sin θ * (gDeriv1 (Real.cos θ) - kappa + 3 * Real.cos θ * gDeriv2 (Real.cos θ) -
    Real.sin θ ^ 2 * gDeriv3 (Real.cos θ))

private noncomputable def fDeriv4 (θ : ℝ) : ℝ :=
  -Real.cos θ * (gDeriv1 (Real.cos θ) - kappa) +
    (4 - 7 * Real.cos θ ^ 2) * gDeriv2 (Real.cos θ) +
    6 * Real.cos θ * (1 - Real.cos θ ^ 2) * gDeriv3 (Real.cos θ) -
    (1 - Real.cos θ ^ 2) ^ 2 * gDeriv4 (Real.cos θ)

private lemma cos_mem_Ioo_ne_zero {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi / 2) :
    Real.cos θ ∈ Ioo (-1 : ℝ) 1 \ {0} := by
  refine ⟨cos_mem_Ioo_of_mem_Ioo ⟨hθ0, by linarith⟩, ?_⟩
  exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθπ⟩).ne'

private lemma hasDerivAt_angleExcess_of_Ioo {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi / 2) :
    HasDerivAt angleExcess (fDeriv1 θ) θ := by
  have hcos := cos_mem_Ioo_ne_zero hθ0 hθπ
  have h1 : HasDerivAt (fun x : ℝ => gamma (Real.cos x))
      (gDeriv1 (Real.cos θ) * (-Real.sin θ)) θ :=
    (hasDerivAt_gamma hcos).comp θ (Real.hasDerivAt_cos θ)
  have h2 : HasDerivAt (fun x : ℝ => kappa * Real.cos x) (kappa * (-Real.sin θ)) θ :=
    (Real.hasDerivAt_cos θ).const_mul kappa
  have h3 : HasDerivAt (fun x : ℝ => 1 - kappa - gamma (Real.cos x) + kappa * Real.cos x)
      (0 - gDeriv1 (Real.cos θ) * (-Real.sin θ) + kappa * (-Real.sin θ)) θ :=
    ((hasDerivAt_const θ (1 - kappa)).sub h1).add h2
  refine h3.congr_deriv ?_
  dsimp [fDeriv1]
  ring

private lemma hasDerivAt_fDeriv1 {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi / 2) :
    HasDerivAt fDeriv1 (fDeriv2 θ) θ := by
  have hcos := cos_mem_Ioo_ne_zero hθ0 hθπ
  have hg1 : HasDerivAt (fun x : ℝ => gDeriv1 (Real.cos x) - kappa)
      (gDeriv2 (Real.cos θ) * (-Real.sin θ)) θ :=
    ((hasDerivAt_gDeriv1 hcos).comp θ (Real.hasDerivAt_cos θ)).sub_const kappa
  refine ((Real.hasDerivAt_sin θ).mul hg1).congr_deriv ?_
  dsimp [fDeriv2]
  ring

private lemma hasDerivAt_fDeriv2 {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi / 2) :
    HasDerivAt fDeriv2 (fDeriv3 θ) θ := by
  have hcos := cos_mem_Ioo_ne_zero hθ0 hθπ
  have hg1 : HasDerivAt (fun x : ℝ => gDeriv1 (Real.cos x) - kappa)
      (gDeriv2 (Real.cos θ) * (-Real.sin θ)) θ :=
    ((hasDerivAt_gDeriv1 hcos).comp θ (Real.hasDerivAt_cos θ)).sub_const kappa
  have hsin2 : HasDerivAt (fun x : ℝ => Real.sin x ^ 2)
      (2 * Real.sin θ ^ (2 - 1) * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).pow 2
  have hg2 : HasDerivAt (fun x : ℝ => gDeriv2 (Real.cos x))
      (gDeriv3 (Real.cos θ) * (-Real.sin θ)) θ :=
    (hasDerivAt_gDeriv2 hcos).comp θ (Real.hasDerivAt_cos θ)
  refine (((Real.hasDerivAt_cos θ).mul hg1).sub (hsin2.mul hg2)).congr_deriv ?_
  dsimp [fDeriv3]
  ring

private lemma hasDerivAt_fDeriv3 {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi / 2) :
    HasDerivAt fDeriv3 (fDeriv4 θ) θ := by
  have hcos := cos_mem_Ioo_ne_zero hθ0 hθπ
  have hg1 : HasDerivAt (fun x : ℝ => gDeriv1 (Real.cos x) - kappa)
      (gDeriv2 (Real.cos θ) * (-Real.sin θ)) θ :=
    ((hasDerivAt_gDeriv1 hcos).comp θ (Real.hasDerivAt_cos θ)).sub_const kappa
  have hg2 : HasDerivAt (fun x : ℝ => gDeriv2 (Real.cos x))
      (gDeriv3 (Real.cos θ) * (-Real.sin θ)) θ :=
    (hasDerivAt_gDeriv2 hcos).comp θ (Real.hasDerivAt_cos θ)
  have hg3 : HasDerivAt (fun x : ℝ => gDeriv3 (Real.cos x))
      (gDeriv4 (Real.cos θ) * (-Real.sin θ)) θ :=
    (hasDerivAt_gDeriv3 hcos).comp θ (Real.hasDerivAt_cos θ)
  have h3c : HasDerivAt (fun x : ℝ => 3 * Real.cos x) (3 * (-Real.sin θ)) θ :=
    (Real.hasDerivAt_cos θ).const_mul 3
  have hsin2 : HasDerivAt (fun x : ℝ => Real.sin x ^ 2)
      (2 * Real.sin θ ^ (2 - 1) * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).pow 2
  have hnsin : HasDerivAt (fun x : ℝ => -Real.sin x) (-Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).neg
  have hinner := (hg1.add (h3c.mul hg2)).sub (hsin2.mul hg3)
  refine (hnsin.mul hinner).congr_deriv ?_
  dsimp [fDeriv4]
  linear_combination
    (6 * Real.cos θ * gDeriv3 (Real.cos θ) + 4 * gDeriv2 (Real.cos θ) +
      (Real.cos θ ^ 2 - Real.sin θ ^ 2 - 1) * gDeriv4 (Real.cos θ)) * Real.sin_sq θ

private lemma iteratedDeriv_four_angleExcess_eq_fDeriv4 {θ : ℝ}
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi / 2) :
    iteratedDeriv 4 angleExcess θ = fDeriv4 θ := by
  have hopen : IsOpen (Ioo (0 : ℝ) (Real.pi / 2)) := isOpen_Ioo
  have ev {f f' : ℝ → ℝ}
      (hf : ∀ {x}, 0 < x → x < Real.pi / 2 → HasDerivAt f (f' x) x)
      {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (Real.pi / 2)) : deriv f =ᶠ[𝓝 x] f' := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact (hf hy.1 hy.2).deriv
  have hx : θ ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨hθ0, hθπ⟩
  rw [iteratedDeriv_succ',
    Filter.EventuallyEq.iteratedDeriv_eq 3 (ev hasDerivAt_angleExcess_of_Ioo hx),
    iteratedDeriv_succ', Filter.EventuallyEq.iteratedDeriv_eq 2 (ev hasDerivAt_fDeriv1 hx),
    iteratedDeriv_succ', Filter.EventuallyEq.iteratedDeriv_eq 1 (ev hasDerivAt_fDeriv2 hx),
    iteratedDeriv_one]
  exact (hasDerivAt_fDeriv3 hθ0 hθπ).deriv

private noncomputable def f4Coeff (n : ℕ) : ℝ :=
  if n = 0 then kappa + 10 / 21
  else 2 * (2 * n + 1) * (4 * n ^ 2 + 44 * n + 25) / ((2 * n + 3) * (2 * n + 5) * (2 * n + 7))

private lemma f4Coeff_pos (n : ℕ) : 0 < f4Coeff n := by
  dsimp [f4Coeff]
  split_ifs with hn
  · linarith [kappa_pos]
  · positivity

private lemma hasSum_iteratedDeriv_four_angleExcess {θ : ℝ}
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi / 2) :
    HasSum (fun n : ℕ => f4Coeff n * Real.cos θ ^ (2 * n + 1))
      (iteratedDeriv 4 angleExcess θ) := by
  set t : ℝ := Real.cos θ
  have ht0 : 0 < t := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθπ⟩
  have ht1 : t < 1 := (cos_mem_Ioo_of_mem_Ioo ⟨hθ0, by linarith⟩).2
  have htabs : |t| < 1 := abs_lt.mpr ⟨by linarith, ht1⟩
  have ht2_lt : t ^ 2 < 1 := by nlinarith
  have h1t2 : 1 - t ^ 2 ≠ 0 := by linarith
  have ht_ne : t ≠ 0 := ht0.ne'
  -- Expand `artanh t` from `n = 3` onward so `t ^ 6` factors out cleanly.
  let a : ℕ → ℝ := fun k => t ^ (2 * k + 1) / (2 * k + 1 : ℝ)
  have ha_sum : HasSum a (Real.artanh t) := hasSum_artanh htabs
  have ha_shift :
      HasSum (fun m : ℕ => a (m + 3)) (Real.artanh t - ∑ i ∈ Finset.range 3, a i) := by
    rw [hasSum_nat_add_iff (f := a) 3]
    simpa [sub_add_cancel] using ha_sum
  have hfin3 : ∑ i ∈ Finset.range 3, a i = t + t ^ 3 / 3 + t ^ 5 / 5 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    dsimp [a]
    norm_num
  rw [hfin3] at ha_shift
  set S : ℝ := (Real.artanh t - (t + t ^ 3 / 3 + t ^ 5 / 5)) / t ^ 6
  let b : ℕ → ℝ := fun m => t ^ (2 * m + 1) / (2 * m + 7 : ℝ)
  have hb_sum : HasSum b S := by
    have hdiv := ha_shift.div_const (t ^ 6)
    refine hdiv.congr_fun fun m => ?_
    dsimp [a, b]
    have hpow : t ^ (2 * (m + 3) + 1) = t ^ 6 * t ^ (2 * m + 1) := by
      rw [show 2 * (m + 3) + 1 = 6 + (2 * m + 1) by omega, pow_add]
    have hden : (2 * ((m + 3 : ℕ) : ℝ) + 1) = 2 * m + 7 := by
      push_cast
      ring
    rw [hpow, hden]
    field_simp [pow_ne_zero 6 ht_ne]
  -- Shift the `t ^ 2` and `t ^ 4` multiples of `b` to align powers `t ^ (2 * n + 1)`.
  let u₀ : ℕ → ℝ := fun n => 120 * b n
  let u₁ : ℕ → ℝ := fun n => if n = 0 then 0 else -120 * t ^ 2 * b (n - 1)
  let u₂ : ℕ → ℝ := fun n => if n < 2 then 0 else 16 * t ^ 4 * b (n - 2)
  have hu₀ : HasSum u₀ (120 * S) := hb_sum.mul_left 120
  have hu₁ : HasSum u₁ (-120 * t ^ 2 * S) := by
    have h1 : HasSum (fun n : ℕ => u₁ (n + 1)) (-120 * t ^ 2 * S) :=
      (hb_sum.mul_left (-120 * t ^ 2)).congr_fun fun n => by simp [u₁]
    have hsum1 : ∑ i ∈ Finset.range 1, u₁ i = 0 := by simp [u₁]
    have h1' := (hasSum_nat_add_iff (f := u₁) 1).mp h1
    rwa [hsum1, add_zero] at h1'
  have hu₂ : HasSum u₂ (16 * t ^ 4 * S) := by
    have h2 : HasSum (fun n : ℕ => u₂ (n + 2)) (16 * t ^ 4 * S) :=
      (hb_sum.mul_left (16 * t ^ 4)).congr_fun fun n => by simp [u₂]
    have hsum2 : ∑ i ∈ Finset.range 2, u₂ i = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [u₂]
    have h2' := (hasSum_nat_add_iff (f := u₂) 2).mp h2
    rwa [hsum2, add_zero] at h2'
  -- Geometric series for the rational remainder `2 * t ^ 5 / (1 - t ^ 2)`.
  let u₃ : ℕ → ℝ := fun n => if n < 2 then 0 else 2 * t ^ (2 * n + 1)
  have hu₃ : HasSum u₃ (2 * t ^ 5 / (1 - t ^ 2)) := by
    have h3 : HasSum (fun n : ℕ => u₃ (n + 2)) (2 * t ^ 5 / (1 - t ^ 2)) := by
      have hgeom := (hasSum_geometric_of_lt_one (sq_nonneg t) ht2_lt).mul_left (2 * t ^ 5)
      rw [div_eq_mul_inv]
      refine hgeom.congr_fun fun n => ?_
      simp only [u₃, show ¬(n + 2 < 2) by omega, ↓reduceIte]
      rw [show 2 * (n + 2) + 1 = 5 + 2 * n by omega, pow_add, pow_mul]
      ring
    have hsum2 : ∑ i ∈ Finset.range 2, u₃ i = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [u₃]
    have h3' := (hasSum_nat_add_iff (f := u₃) 2).mp h3
    rwa [hsum2, add_zero] at h3'
  -- Combine with the `n = 0` and `n = 1` finite corrections.
  let u₄ : ℕ → ℝ := fun n =>
    if n = 0 then (kappa - 50 / 3) * t else if n = 1 then (26 / 5) * t ^ 3 else 0
  have hu₄ : HasSum u₄ ((kappa - 50 / 3) * t + (26 / 5) * t ^ 3) := by
    have h4 : HasSum (fun n : ℕ => u₄ (n + 2)) 0 := by
      have hzero : (fun n : ℕ => u₄ (n + 2)) = fun _ => 0 := by
        ext n
        simp [u₄]
      rw [hzero]
      exact hasSum_zero
    have hsum2 : ∑ i ∈ Finset.range 2, u₄ i = (kappa - 50 / 3) * t + (26 / 5) * t ^ 3 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [u₄]
    have h4' := (hasSum_nat_add_iff (f := u₄) 2).mp h4
    rwa [hsum2, zero_add] at h4'
  have hcomb := (((hu₀.add hu₁).add hu₂).add hu₃).add hu₄
  have hlim :
      120 * S + -120 * t ^ 2 * S + 16 * t ^ 4 * S + 2 * t ^ 5 / (1 - t ^ 2) +
        ((kappa - 50 / 3) * t + (26 / 5) * t ^ 3) =
      iteratedDeriv 4 angleExcess θ := by
    rw [iteratedDeriv_four_angleExcess_eq_fDeriv4 hθ0 hθπ]
    dsimp [S, fDeriv4, gDeriv1, gDeriv2, gDeriv3, gDeriv4, t]
    have hcos_ne : Real.cos θ ≠ 0 := ht_ne
    have h1cos2 : 1 - Real.cos θ ^ 2 ≠ 0 := h1t2
    field_simp [hcos_ne, h1cos2]
    ring
  rw [hlim] at hcomb
  refine hcomb.congr_fun fun n => ?_
  rcases n with _ | _ | k
  · simp [u₀, u₁, u₂, u₃, u₄, b, f4Coeff]
    ring
  · simp [u₀, u₁, u₂, u₃, u₄, b, f4Coeff]
    ring
  · set m := k + 2
    have hm0 : m ≠ 0 := by omega
    have hm2 : ¬(m < 2) := by omega
    have hpow1 : t ^ (2 * (m - 1) + 1) * t ^ 2 = t ^ (2 * m + 1) := by
      rw [← pow_add, show 2 * (m - 1) + 1 + 2 = 2 * m + 1 by omega]
    have hpow2 : t ^ (2 * (m - 2) + 1) * t ^ 4 = t ^ (2 * m + 1) := by
      rw [← pow_add, show 2 * (m - 2) + 1 + 4 = 2 * m + 1 by omega]
    have hd1 : (2 * (m - 1 : ℕ) + 7 : ℝ) = 2 * m + 5 := by
      have : 2 * (m - 1) + 7 = 2 * m + 5 := by omega
      exact_mod_cast this
    have hd2 : (2 * (m - 2 : ℕ) + 7 : ℝ) = 2 * m + 3 := by
      have : 2 * (m - 2) + 7 = 2 * m + 3 := by omega
      exact_mod_cast this
    simp only [u₀, u₁, u₂, u₃, u₄, b, f4Coeff, hm0, hm2, ↓reduceIte, show m ≠ 1 by omega, add_zero]
    have hterm1 : -120 * t ^ 2 * (t ^ (2 * (m - 1) + 1) / (2 * (m - 1 : ℕ) + 7 : ℝ)) =
        (-120 / (2 * m + 5 : ℝ)) * t ^ (2 * m + 1) := by
      rw [hd1, ← hpow1]
      ring
    have hterm2 : 16 * t ^ 4 * (t ^ (2 * (m - 2) + 1) / (2 * (m - 2 : ℕ) + 7 : ℝ)) =
        (16 / (2 * m + 3 : ℝ)) * t ^ (2 * m + 1) := by
      rw [hd2, ← hpow2]
      ring
    rw [hterm1, hterm2]
    have hn3 : (2 * m + 3 : ℝ) ≠ 0 := by positivity
    have hn5 : (2 * m + 5 : ℝ) ≠ 0 := by positivity
    have hn7 : (2 * m + 7 : ℝ) ≠ 0 := by positivity
    field_simp [hn3, hn5, hn7]
    ring

/-- Positivity of `f⁽⁴⁾(θ)` on `(0, π / 2)` (`\eqref{eq:f4series}`). -/
theorem iteratedDeriv_four_angleExcess_pos {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi / 2) :
    0 < iteratedDeriv 4 angleExcess θ := by
  have hsum := hasSum_iteratedDeriv_four_angleExcess hθ0 hθπ
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθπ⟩
  have hnonneg : ∀ n : ℕ, 0 ≤ f4Coeff n * Real.cos θ ^ (2 * n + 1) := fun n =>
    mul_nonneg (f4Coeff_pos n).le (pow_nonneg hcos.le _)
  have h0 : 0 < f4Coeff 0 * Real.cos θ ^ (2 * 0 + 1) :=
    mul_pos (f4Coeff_pos 0) (pow_pos hcos _)
  rw [← hsum.tsum_eq]
  exact hsum.summable.tsum_pos hnonneg 0 h0

/-- Strict decrease of `f⁽⁴⁾(θ)` on `(0, π / 2)`. -/
theorem strictAntiOn_iteratedDeriv_four_angleExcess :
    StrictAntiOn (iteratedDeriv 4 angleExcess) (Ioo (0 : ℝ) (Real.pi / 2)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have hs₁ := hasSum_iteratedDeriv_four_angleExcess hθ₁.1 hθ₁.2
  have hs₂ := hasSum_iteratedDeriv_four_angleExcess hθ₂.1 hθ₂.2
  have hcos2_pos : 0 < Real.cos θ₂ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₂.1, Real.pi_pos], hθ₂.2⟩
  have hcos_lt : Real.cos θ₂ < Real.cos θ₁ :=
    Real.strictAntiOn_cos ⟨hθ₁.1.le, by linarith [hθ₁.2, Real.pi_pos]⟩
      ⟨hθ₂.1.le, by linarith [hθ₂.2, Real.pi_pos]⟩ hlt
  rw [← hs₁.tsum_eq, ← hs₂.tsum_eq]
  refine hs₂.summable.tsum_lt_tsum (i := 0) (fun n => ?_) ?_ hs₁.summable
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hcos2_pos.le hcos_lt.le _) (f4Coeff_pos n).le
  · simpa using mul_lt_mul_of_pos_left hcos_lt (f4Coeff_pos 0)

/-! ### Superadditivity of `angleExcess` (`\label{lem:superadd}`) -/

private noncomputable def superaddDiff (s t : ℝ) : ℝ :=
  angleExcess s - angleExcess t - angleExcess (s - t)

private lemma superaddDiff_zero (s : ℝ) : superaddDiff s 0 = 0 := by
  simp [superaddDiff]

private lemma superaddDiff_self (s : ℝ) : superaddDiff s s = 0 := by
  simp [superaddDiff]

private lemma continuousOn_superaddDiff {s : ℝ} (hsπ : s < Real.pi) :
    ContinuousOn (superaddDiff s) (Icc (0 : ℝ) s) := by
  have hmap1 : MapsTo (fun t : ℝ => t) (Icc (0 : ℝ) s) (Icc (0 : ℝ) Real.pi) := fun t ht =>
    ⟨ht.1, by linarith [ht.2]⟩
  have hmap2 : MapsTo (fun t : ℝ => s - t) (Icc (0 : ℝ) s) (Icc (0 : ℝ) Real.pi) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact (continuousOn_const.sub (continuousOn_angleExcess_Icc.comp continuousOn_id hmap1)).sub
    (continuousOn_angleExcess_Icc.comp (by fun_prop) hmap2)

private lemma contDiffOn_superaddDiff {s : ℝ} (hsπ : s < Real.pi) :
    ContDiffOn ℝ ⊤ (superaddDiff s) (Ioo (0 : ℝ) s) := by
  have hmap1 : MapsTo (fun t : ℝ => t) (Ioo (0 : ℝ) s) (Ioo (0 : ℝ) Real.pi) := fun t ht =>
    ⟨ht.1, by linarith [ht.2]⟩
  have hmap2 : MapsTo (fun t : ℝ => s - t) (Ioo (0 : ℝ) s) (Ioo (0 : ℝ) Real.pi) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact (contDiffOn_const.sub (contDiffOn_angleExcess_Ioo.comp contDiffOn_id hmap1)).sub
    (contDiffOn_angleExcess_Ioo.comp (by fun_prop) hmap2)

private lemma deriv_superaddDiff_mid {s : ℝ} (hs0 : 0 < s) (hsπ : s < Real.pi) :
    deriv (superaddDiff s) ((0 + s) / 2) = 0 := by
  have hmid : (0 + s) / 2 = s / 2 := by ring
  rw [hmid]
  have hm_mem : s / 2 ∈ Ioo (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
  have hf_diff : DifferentiableAt ℝ angleExcess (s / 2) :=
    (contDiffOn_angleExcess_Ioo.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds hm_mem)
  have hd1 : HasDerivAt angleExcess (deriv angleExcess (s / 2)) (s / 2) := hf_diff.hasDerivAt
  have hd2 : HasDerivAt (fun t : ℝ => angleExcess (s - t)) (deriv angleExcess (s / 2) * (-1))
      (s / 2) := by
    have hsub : s - s / 2 = s / 2 := by ring
    have hd1' : HasDerivAt angleExcess (deriv angleExcess (s / 2)) (s - s / 2) := by rwa [hsub]
    exact hd1'.comp (s / 2) ((hasDerivAt_id (s / 2)).const_sub s)
  have hd : HasDerivAt (superaddDiff s) 0 (s / 2) :=
    (((hasDerivAt_const (s / 2) (angleExcess s)).sub hd1).sub hd2).congr_deriv (by ring)
  exact hd.deriv

private lemma iteratedDeriv_four_angleExcess_add_pos {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x + y < Real.pi) :
    0 < iteratedDeriv 4 angleExcess x + iteratedDeriv 4 angleExcess y := by
  rcases lt_trichotomy y (Real.pi / 2) with hy_lt | rfl | hy_gt
  · rcases lt_trichotomy x (Real.pi / 2) with hx_lt | rfl | hx_gt
    · exact add_pos (iteratedDeriv_four_angleExcess_pos hx hx_lt)
        (iteratedDeriv_four_angleExcess_pos hy hy_lt)
    · rw [iteratedDeriv_four_angleExcess_pi_div_two, zero_add]
      exact iteratedDeriv_four_angleExcess_pos hy hy_lt
    · set v := Real.pi - x
      have hv0 : 0 < v := by dsimp [v]; linarith
      have hvπ : v < Real.pi / 2 := by dsimp [v]; linarith
      have hyv : y < v := by dsimp [v]; linarith
      have hanti := strictAntiOn_iteratedDeriv_four_angleExcess ⟨hy, hy_lt⟩ ⟨hv0, hvπ⟩ hyv
      have hsym : iteratedDeriv 4 angleExcess x = -iteratedDeriv 4 angleExcess v := by
        have hx_eq : Real.pi - v = x := by dsimp [v]; ring
        rw [← hx_eq, iteratedDeriv_four_angleExcess_pi_sub hv0 (by linarith)]
      linarith
  · rw [iteratedDeriv_four_angleExcess_pi_div_two, add_zero]
    exact iteratedDeriv_four_angleExcess_pos hx (by linarith)
  · set v := Real.pi - y
    have hv0 : 0 < v := by dsimp [v]; linarith
    have hvπ : v < Real.pi / 2 := by dsimp [v]; linarith
    have hxv : x < v := by dsimp [v]; linarith
    have hanti := strictAntiOn_iteratedDeriv_four_angleExcess ⟨hx, by linarith⟩ ⟨hv0, hvπ⟩ hxv
    have hsym : iteratedDeriv 4 angleExcess y = -iteratedDeriv 4 angleExcess v := by
      have hy_eq : Real.pi - v = y := by dsimp [v]; ring
      rw [← hy_eq, iteratedDeriv_four_angleExcess_pi_sub hv0 (by linarith)]
    linarith

private lemma iteratedDeriv_four_superaddDiff_neg {s : ℝ} (hsπ : s < Real.pi)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) s) :
    iteratedDeriv 4 (superaddDiff s) t < 0 := by
  have h1 := iteratedDeriv_four_const_sub (angleExcess s)
    ⟨ht.1, by linarith [ht.2]⟩ contDiffOn_angleExcess_Ioo
  have h2 := iteratedDeriv_four_comp_sub contDiffOn_angleExcess_Ioo ht hsπ.le
  have hsub :
      iteratedDeriv 4 (superaddDiff s) t =
        -(iteratedDeriv 4 angleExcess t + iteratedDeriv 4 angleExcess (s - t)) := by
    have hc1 : ContDiffOn ℝ ⊤ (fun x : ℝ => angleExcess s - angleExcess x) (Ioo (0 : ℝ) s) :=
      contDiffOn_const.sub (contDiffOn_angleExcess_Ioo.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
    have hc2 : ContDiffOn ℝ ⊤ (fun x : ℝ => angleExcess (s - x)) (Ioo (0 : ℝ) s) :=
      contDiffOn_angleExcess_Ioo.comp (by fun_prop)
        fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hlin := iteratedDeriv_sub (n := 4)
      ((hc1.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le le_top)
      ((hc2.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le le_top)
    have hfn :
        superaddDiff s =
          (fun x : ℝ => angleExcess s - angleExcess x) - (fun x : ℝ => angleExcess (s - x)) := rfl
    rw [hfn, hlin, h1, h2]
    ring
  rw [hsub]
  have hpos := iteratedDeriv_four_angleExcess_add_pos ht.1 (sub_pos.mpr ht.2) (by linarith)
  linarith

/-- Superadditivity of `angleExcess` (`\label{lem:superadd}`): for `a, b > 0` with `a + b < π`,
`angleExcess a + angleExcess b ≤ angleExcess (a + b)`. -/
theorem angleExcess_add_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < Real.pi) :
    angleExcess a + angleExcess b ≤ angleExcess (a + b) := by
  set s := a + b
  have hs0 : 0 < s := by dsimp [s]; linarith
  have hdiff : ∀ k ≤ 3, DifferentiableOn ℝ (iteratedDeriv k (superaddDiff s)) (Ioo (0 : ℝ) s) :=
    fun k _ => differentiableOn_iteratedDeriv_of_contDiffOn isOpen_Ioo
      (contDiffOn_superaddDiff hab) (WithTop.coe_lt_top (k : ℕ∞))
  have hd_mid : 0 ≤ superaddDiff s ((0 + s) / 2) := by
    have h2 : 2 * (s / 2) = s := by ring
    have hs2 : s - s / 2 = s / 2 := by ring
    have heq :
        superaddDiff s ((0 + s) / 2) = angleExcess (2 * (s / 2)) - 2 * angleExcess (s / 2) := by
      simp only [superaddDiff, zero_add, h2, hs2]
      ring
    rw [heq]
    have hge := angleExcess_two_mul_ge (t := s / 2) (by linarith) (by linarith)
    linarith
  have hnonneg := rolle_fourth_deriv_nonneg hs0 (continuousOn_superaddDiff hab) hdiff
    (fun _ hx => iteratedDeriv_four_superaddDiff_neg hab hx)
    (superaddDiff_zero s) (superaddDiff_self s)
    (deriv_superaddDiff_mid hs0 hab) hd_mid ⟨ha.le, by dsimp [s]; linarith⟩
  have hsb : s - a = b := by dsimp [s]; ring
  simp only [superaddDiff, hsb] at hnonneg
  linarith

/-- Equality characterization in the superadditivity of `angleExcess` (`\label{lem:superadd}`):
for `a, b > 0` with `a + b < π`, `angleExcess (a + b) = angleExcess a + angleExcess b` if and
only if `a = π / 3 ∧ b = π / 3`. -/
theorem angleExcess_add_eq_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < Real.pi) :
    angleExcess (a + b) = angleExcess a + angleExcess b ↔ a = Real.pi / 3 ∧ b = Real.pi / 3 := by
  refine ⟨fun heq => ?_, fun ⟨ha3, hb3⟩ => ?_⟩
  · set s := a + b
    have hs0 : 0 < s := by dsimp [s]; linarith
    have hdiff : ∀ k ≤ 3, DifferentiableOn ℝ (iteratedDeriv k (superaddDiff s)) (Ioo (0 : ℝ) s) :=
      fun k _ => differentiableOn_iteratedDeriv_of_contDiffOn isOpen_Ioo
        (contDiffOn_superaddDiff hab) (WithTop.coe_lt_top (k : ℕ∞))
    have hd_mid_ge : 0 ≤ superaddDiff s ((0 + s) / 2) := by
      have h2 : 2 * (s / 2) = s := by ring
      have hs2 : s - s / 2 = s / 2 := by ring
      have hm :
          superaddDiff s ((0 + s) / 2) = angleExcess (2 * (s / 2)) - 2 * angleExcess (s / 2) := by
        simp only [superaddDiff, zero_add, h2, hs2]
        ring
      rw [hm]
      linarith [angleExcess_two_mul_ge (t := s / 2) (by linarith) (by linarith)]
    have ha_mem : a ∈ Ioo (0 : ℝ) s := ⟨ha, by dsimp [s]; linarith⟩
    have hsb : s - a = b := by dsimp [s]; ring
    have hDa : superaddDiff s a = 0 := by
      simp only [superaddDiff, hsb]
      linarith
    have hd_mid_zero : superaddDiff s ((0 + s) / 2) = 0 := by
      by_contra hne
      have hd_pos : 0 < superaddDiff s ((0 + s) / 2) := lt_of_le_of_ne hd_mid_ge (Ne.symm hne)
      by_cases ham : a = (0 + s) / 2
      · rw [ham] at hDa; linarith
      · have hbound := rolle_fourth_deriv_bound hs0 (continuousOn_superaddDiff hab) hdiff
          (fun _ hx => iteratedDeriv_four_superaddDiff_neg hab hx)
          (superaddDiff_zero s) (superaddDiff_self s)
          (deriv_superaddDiff_mid hs0 hab) ha_mem ham
        have hparab :
            0 < 4 * superaddDiff s ((0 + s) / 2) / (s - 0) ^ 2 * (a - 0) * (s - a) := by
          have h1 : 0 < 4 * superaddDiff s ((0 + s) / 2) / (s - 0) ^ 2 := by positivity
          have h2 : 0 < a - 0 := sub_pos.mpr ha_mem.1
          have h3 : 0 < s - a := sub_pos.mpr ha_mem.2
          exact mul_pos (mul_pos h1 h2) h3
        linarith
    have ha_mid : a = (0 + s) / 2 :=
      (rolle_fourth_deriv_eq_zero_iff hs0 (continuousOn_superaddDiff hab) hdiff
        (fun _ hx => iteratedDeriv_four_superaddDiff_neg hab hx)
        (superaddDiff_zero s) (superaddDiff_self s)
        (deriv_superaddDiff_mid hs0 hab) hd_mid_zero ha_mem).mp hDa
    have hab_eq : a = b := by dsimp [s] at ha_mid; linarith
    have hs_eq_2a : s = 2 * a := by dsimp [s]; linarith
    have h2a : angleExcess (2 * a) = 2 * angleExcess a := by
      have hm : superaddDiff s ((0 + s) / 2) = angleExcess (2 * a) - 2 * angleExcess a := by
        rw [← ha_mid, hs_eq_2a]
        simp only [superaddDiff]
        have h2a' : 2 * a - a = a := by ring
        rw [h2a']
        ring
      linarith
    have ha3 : a = Real.pi / 3 :=
      (angleExcess_two_mul_eq_iff ha (by linarith)).mp h2a
    exact ⟨ha3, hab_eq ▸ ha3⟩
  · rw [ha3, hb3]
    have h2 : Real.pi / 3 + Real.pi / 3 = 2 * (Real.pi / 3) := by ring
    rw [h2, ← two_mul]
    exact (angleExcess_two_mul_eq_iff (by positivity) (by linarith [Real.pi_pos])).mpr rfl

/-! ### Angle-Sum Form of the Triangle Inequality for `Γ` (`\label{prop:Gammaineq}`) -/

private lemma sum_gamma_cos_sub_eq_angleExcess_sub {A B C : ℝ} (hsum : A + B + C = Real.pi) :
    (gamma (Real.cos A) + gamma (Real.cos B) + gamma (Real.cos C)) -
      (1 + kappa * (Real.cos A + Real.cos B + Real.cos C - 1)) =
      angleExcess (A + B) - (angleExcess A + angleExcess B) := by
  have hC : C = Real.pi - (A + B) := by linarith
  rw [hC]
  simp only [angleExcess_def, Real.cos_pi_sub, gamma_neg]
  ring

/-- Angle-sum form of the triangle inequality for `Γ` (`\label{prop:Gammaineq}`): for any
positive angles `A, B, C` with `A + B + C = π`,
`1 + κ * (cos A + cos B + cos C - 1) ≤ Γ(cos A) + Γ(cos B) + Γ(cos C)`. -/
theorem sum_gamma_cos_ge_of_angle_sum {A B C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hsum : A + B + C = Real.pi) :
    1 + kappa * (Real.cos A + Real.cos B + Real.cos C - 1) ≤
      gamma (Real.cos A) + gamma (Real.cos B) + gamma (Real.cos C) := by
  have hge := angleExcess_add_ge hA hB (by linarith)
  linarith [sum_gamma_cos_sub_eq_angleExcess_sub hsum]

/-- Equality characterization in the angle-sum form of the triangle inequality for `Γ`
(`\label{prop:Gammaineq}`): for positive angles `A, B, C` with `A + B + C = π`, equality holds
if and only if `A = π / 3 ∧ B = π / 3 ∧ C = π / 3`. -/
theorem sum_gamma_cos_eq_iff_of_angle_sum {A B C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hsum : A + B + C = Real.pi) :
    gamma (Real.cos A) + gamma (Real.cos B) + gamma (Real.cos C) =
      1 + kappa * (Real.cos A + Real.cos B + Real.cos C - 1) ↔
      A = Real.pi / 3 ∧ B = Real.pi / 3 ∧ C = Real.pi / 3 := by
  have hid := sum_gamma_cos_sub_eq_angleExcess_sub hsum
  have heq :
      gamma (Real.cos A) + gamma (Real.cos B) + gamma (Real.cos C) =
        1 + kappa * (Real.cos A + Real.cos B + Real.cos C - 1) ↔
        angleExcess (A + B) = angleExcess A + angleExcess B := by
    constructor <;> intro h <;> linarith
  rw [heq, angleExcess_add_eq_iff hA hB (by linarith)]
  refine ⟨fun ⟨hA3, hB3⟩ => ⟨hA3, hB3, by linarith⟩, fun ⟨hA3, hB3, _⟩ => ⟨hA3, hB3⟩⟩

end Papers.arxiv_2608_27491
