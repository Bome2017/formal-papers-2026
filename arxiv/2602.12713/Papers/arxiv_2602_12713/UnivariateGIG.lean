module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gérard Letac, Mauro Piccioni, Jacek
   Wesołowski, "GIG random matrices and a Yang-Baxter extension of the Matsumoto-Yor property",
   arXiv:2602.12713, https://arxiv.org/abs/2602.12713. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GeneralizedInverseGaussian
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Univariate Generalized Inverse Gaussian Characterization on `(0, ∞)`

This module proves the `C^2` univariate functional and differential characterization of generalized
inverse Gaussian (GIG) logarithmic densities on `(0, ∞)` used in Section 2.2 of Letac, Piccioni,
and Wesołowski (`arXiv:2602.12713`).

Specifically, if `α > 0`, `β > 0`, `α ≠ β`, and `hU, hV, hX, hY : ℝ → ℝ` are `ContDiffOn ℝ 2` on
`Set.Ioi 0` satisfying
`hU ((τ + β * σ) / (τ * (τ + α * σ))) + hV ((τ + β * σ) / (σ * (τ + α * σ))) = hX σ + hY τ`
for all `σ > 0` and `τ > 0`, then `hU, hV, hX, hY` have the exact GIG log-density forms on `(0, ∞)`
with parameters `(l, a, b)` and additive constants `cU + cV = cX + cY`. Furthermore, Lebesgue
integrability of the corresponding densities on `(0, ∞)` forces `a > 0` and `b > 0`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2602_12713

section AlgebraAndCalculus

private def univU (α β σ τ : ℝ) : ℝ := (τ + β * σ) / (τ * (τ + α * σ))

private def univV (α β σ τ : ℝ) : ℝ := (τ + β * σ) / (σ * (τ + α * σ))

private lemma univU_pos {α β σ τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) (hτ : 0 < τ) :
    0 < univU α β σ τ := by unfold univU; positivity

private lemma univV_pos {α β σ τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) (hτ : 0 < τ) :
    0 < univV α β σ τ := by unfold univV; positivity

private lemma univU_invol {α β σ τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) (hτ : 0 < τ) :
    univU α β (univU α β σ τ) (univV α β σ τ) = σ := by
  unfold univU univV
  have : 0 < τ + α * σ := by positivity
  have : 0 < τ + β * σ := by positivity
  field_simp

private lemma univV_invol {α β σ τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) (hτ : 0 < τ) :
    univV α β (univU α β σ τ) (univV α β σ τ) = τ := by
  unfold univU univV
  have : 0 < τ + α * σ := by positivity
  have : 0 < τ + β * σ := by positivity
  field_simp

private lemma functional_eq_swap {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {hU hV hX hY : ℝ → ℝ}
    (heq : ∀ σ τ : ℝ, 0 < σ → 0 < τ → hU (univU α β σ τ) + hV (univV α β σ τ) = hX σ + hY τ)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    hX (univU α β x y) + hY (univV α β x y) = hU x + hV y := by
  have h := heq (univU α β x y) (univV α β x y)
    (univU_pos hα hβ hx hy) (univV_pos hα hβ hx hy)
  rw [univU_invol hα hβ hx hy, univV_invol hα hβ hx hy] at h
  exact h.symm

private lemma differentiableAt_of_contDiffOn {n : WithTop ℕ∞} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ n f (Ioi 0)) (hn : n ≠ 0) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ f x :=
  (hf.differentiableOn hn).differentiableAt (isOpen_Ioi.mem_nhds hx)

private lemma contDiffOn_deriv_of_contDiffOn_two {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0)) :
    ContDiffOn ℝ 1 (deriv f) (Ioi 0) :=
  hf.deriv_of_isOpen isOpen_Ioi (by norm_num)

private lemma hasDerivAt_univU_left {α β x y : ℝ} (hα : 0 < α) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun t ↦ univU α β t y) ((β - α) / (y + α * x) ^ 2) x := by
  have h1 : HasDerivAt (fun t ↦ y + β * t) β x := by
    simpa using ((hasDerivAt_id x).const_mul β).const_add y
  have h2 : HasDerivAt (fun t ↦ y * (y + α * t)) (y * α) x := by
    simpa using (((hasDerivAt_id x).const_mul α).const_add y).const_mul y
  have h3 : HasDerivAt (fun t ↦ univU α β t y)
      ((β * (y * (y + α * x)) - (y + β * x) * (y * α)) / (y * (y + α * x)) ^ 2) x := by
    simpa [univU, Pi.div_def] using h1.div h2 (by positivity)
  convert h3 using 1; field_simp; ring

private lemma hasDerivAt_univV_left {α β x y : ℝ} (hα : 0 < α) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun t ↦ univV α β t y) (-1 / x ^ 2 - α * (β - α) / (y + α * x) ^ 2) x := by
  have h1 : HasDerivAt (fun t ↦ y + β * t) β x := by
    simpa using ((hasDerivAt_id x).const_mul β).const_add y
  have h2 : HasDerivAt (fun t ↦ t * (y + α * t)) (1 * (y + α * x) + x * α) x := by
    simpa [Pi.mul_def] using (hasDerivAt_id x).mul (((hasDerivAt_id x).const_mul α).const_add y)
  have h3 : HasDerivAt (fun t ↦ univV α β t y)
      ((β * (x * (y + α * x)) - (y + β * x) * (1 * (y + α * x) + x * α)) /
        (x * (y + α * x)) ^ 2) x := by
    simpa [univV, Pi.div_def] using h1.div h2 (by positivity)
  convert h3 using 1; field_simp; ring

private lemma hasDerivAt_univU_right {α β x y : ℝ} (hα : 0 < α) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun s ↦ univU α β x s)
      (-(y ^ 2 + 2 * β * x * y + α * β * x ^ 2) / (y ^ 2 * (y + α * x) ^ 2)) y := by
  have h1 : HasDerivAt (fun s ↦ s + β * x) 1 y := by
    simpa using (hasDerivAt_id y).add_const (β * x)
  have h2 : HasDerivAt (fun s ↦ s * (s + α * x)) (1 * (y + α * x) + y * 1) y := by
    simpa [Pi.mul_def] using (hasDerivAt_id y).mul ((hasDerivAt_id y).add_const (α * x))
  have h3 : HasDerivAt (fun s ↦ univU α β x s)
      ((1 * (y * (y + α * x)) - (y + β * x) * (1 * (y + α * x) + y * 1)) /
        (y * (y + α * x)) ^ 2) y := by
    simpa [univU, Pi.div_def] using h1.div h2 (by positivity)
  convert h3 using 1; field_simp; ring

private lemma hasDerivAt_univV_right {α β x y : ℝ} (hα : 0 < α) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun s ↦ univV α β x s) (-(β - α) / (y + α * x) ^ 2) y := by
  have h1 : HasDerivAt (fun s ↦ s + β * x) 1 y := by
    simpa using (hasDerivAt_id y).add_const (β * x)
  have h2 : HasDerivAt (fun s ↦ x * (s + α * x)) (x * 1) y := by
    simpa using ((hasDerivAt_id y).add_const (α * x)).const_mul x
  have h3 : HasDerivAt (fun s ↦ univV α β x s)
      ((1 * (x * (y + α * x)) - (y + β * x) * (x * 1)) / (x * (y + α * x)) ^ 2) y := by
    simpa [univV, Pi.div_def] using h1.div h2 (by positivity)
  convert h3 using 1; field_simp; ring

private lemma first_order_pde {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {hU hV hX hY : ℝ → ℝ}
    (hUc : ContDiffOn ℝ 2 hU (Ioi 0))
    (hXc : ContDiffOn ℝ 2 hX (Ioi 0)) (hYc : ContDiffOn ℝ 2 hY (Ioi 0))
    (heq : ∀ σ τ : ℝ, 0 < σ → 0 < τ → hU (univU α β σ τ) + hV (univV α β σ τ) = hX σ + hY τ)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ((β - α) / (y + α * x) ^ 2) * deriv hX (univU α β x y) +
      (-1 / x ^ 2 - α * (β - α) / (y + α * x) ^ 2) * deriv hY (univV α β x y) = deriv hU x := by
  have hev : (fun t ↦ hX (univU α β t y) + hY (univV α β t y)) =ᶠ[𝓝 x] fun t ↦ hU t + hV y := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t (ht : 0 < t)
    exact functional_eq_swap hα hβ heq ht hy
  have dhX := differentiableAt_of_contDiffOn hXc (by norm_num) (univU_pos hα hβ hx hy)
  have dhY := differentiableAt_of_contDiffOn hYc (by norm_num) (univV_pos hα hβ hx hy)
  have dhU := differentiableAt_of_contDiffOn hUc (by norm_num) hx
  have hlhs : HasDerivAt (fun t ↦ hX (univU α β t y) + hY (univV α β t y))
      (deriv hX (univU α β x y) * ((β - α) / (y + α * x) ^ 2) +
        deriv hY (univV α β x y) * (-1 / x ^ 2 - α * (β - α) / (y + α * x) ^ 2)) x :=
    (dhX.hasDerivAt.comp x (hasDerivAt_univU_left hα hx hy)).add
      (dhY.hasDerivAt.comp x (hasDerivAt_univV_left hα hx hy))
  have hrhs : HasDerivAt (fun t ↦ hU t + hV y) (deriv hU x) x := by
    simpa using dhU.hasDerivAt.add_const (hV y)
  have hder := hev.deriv_eq
  rw [hlhs.deriv, hrhs.deriv] at hder
  linarith [mul_comm (deriv hX (univU α β x y)) ((β - α) / (y + α * x) ^ 2),
    mul_comm (deriv hY (univV α β x y)) (-1 / x ^ 2 - α * (β - α) / (y + α * x) ^ 2)]

private lemma hasDerivAt_coeff1 {α β x y : ℝ} (hα : 0 < α) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun s ↦ (β - α) / (s + α * x) ^ 2) (-2 * (β - α) / (y + α * x) ^ 3) y := by
  have hp : HasDerivAt (fun s ↦ (s + α * x) ^ 2) (2 * (y + α * x) ^ 1 * 1) y :=
    ((hasDerivAt_id y).add_const (α * x)).pow 2
  convert (hp.inv (by positivity : (y + α * x) ^ 2 ≠ 0)).const_mul (β - α) using 1
  · ext s; dsimp; rw [div_eq_mul_inv]
  · field_simp

private lemma hasDerivAt_coeff2 {α β x y : ℝ} (hα : 0 < α) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun s ↦ -1 / x ^ 2 - α * (β - α) / (s + α * x) ^ 2)
      (2 * α * (β - α) / (y + α * x) ^ 3) y := by
  have hp : HasDerivAt (fun s ↦ (s + α * x) ^ 2) (2 * (y + α * x) ^ 1 * 1) y :=
    ((hasDerivAt_id y).add_const (α * x)).pow 2
  convert (hasDerivAt_const y (-1 / x ^ 2)).sub
      ((hp.inv (by positivity : (y + α * x) ^ 2 ≠ 0)).const_mul (α * (β - α))) using 1
  · ext s; dsimp; rw [div_eq_mul_inv, div_eq_mul_inv]
  · field_simp; ring

private lemma second_order_pde_xy {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β)
    {hU hV hX hY : ℝ → ℝ} (hUc : ContDiffOn ℝ 2 hU (Ioi 0))
    (hXc : ContDiffOn ℝ 2 hX (Ioi 0)) (hYc : ContDiffOn ℝ 2 hY (Ioi 0))
    (heq : ∀ σ τ : ℝ, 0 < σ → 0 < τ → hU (univU α β σ τ) + hV (univV α β σ τ) = hX σ + hY τ)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    -2 * deriv hX (univU α β x y) -
      ((y ^ 2 + 2 * β * x * y + α * β * x ^ 2) / (y ^ 2 * (y + α * x))) *
        deriv (deriv hX) (univU α β x y) +
      2 * α * deriv hY (univV α β x y) +
      ((y + α * x) / x ^ 2 + α * (β - α) / (y + α * x)) *
        deriv (deriv hY) (univV α β x y) = 0 := by
  set gX := deriv hX; set gY := deriv hY
  have hev : (fun s ↦ ((β - α) / (s + α * x) ^ 2) * gX (univU α β x s) +
      (-1 / x ^ 2 - α * (β - α) / (s + α * x) ^ 2) * gY (univV α β x s)) =ᶠ[𝓝 y]
      fun _ ↦ deriv hU x := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with s (hs : 0 < s)
    exact first_order_pde hα hβ hUc hXc hYc heq hx hs
  have dgX := differentiableAt_of_contDiffOn (contDiffOn_deriv_of_contDiffOn_two hXc)
    one_ne_zero (univU_pos hα hβ hx hy)
  have dgY := differentiableAt_of_contDiffOn (contDiffOn_deriv_of_contDiffOn_two hYc)
    one_ne_zero (univV_pos hα hβ hx hy)
  have hlhs : HasDerivAt (fun s ↦ ((β - α) / (s + α * x) ^ 2) * gX (univU α β x s) +
      (-1 / x ^ 2 - α * (β - α) / (s + α * x) ^ 2) * gY (univV α β x s))
      ((-2 * (β - α) / (y + α * x) ^ 3) * gX (univU α β x y) +
        ((β - α) / (y + α * x) ^ 2) * (deriv gX (univU α β x y) *
          (-(y ^ 2 + 2 * β * x * y + α * β * x ^ 2) / (y ^ 2 * (y + α * x) ^ 2))) +
        ((2 * α * (β - α) / (y + α * x) ^ 3) * gY (univV α β x y) +
          (-1 / x ^ 2 - α * (β - α) / (y + α * x) ^ 2) * (deriv gY (univV α β x y) *
            (-(β - α) / (y + α * x) ^ 2)))) y := by
    simpa [Pi.add_def, Pi.mul_def, Function.comp_def] using
      ((hasDerivAt_coeff1 (β := β) hα hx hy).mul
        (dgX.hasDerivAt.comp y (hasDerivAt_univU_right hα hx hy))).add
      ((hasDerivAt_coeff2 (β := β) hα hx hy).mul
        (dgY.hasDerivAt.comp y (hasDerivAt_univV_right hα hx hy)))
  have hder := hev.deriv_eq
  rw [hlhs.deriv, (hasDerivAt_const y (deriv hU x)).deriv] at hder
  have hba : β - α ≠ 0 := sub_ne_zero.mpr hαβ.symm
  have hden1 : y + α * x ≠ 0 := by positivity
  have hden2 : y ≠ 0 := hy.ne'; have hden3 : x ≠ 0 := hx.ne'
  have hprod : ((β - α) / (y + α * x) ^ 3) *
      (-2 * gX (univU α β x y) -
        ((y ^ 2 + 2 * β * x * y + α * β * x ^ 2) / (y ^ 2 * (y + α * x))) *
          deriv gX (univU α β x y) +
        2 * α * gY (univV α β x y) +
        ((y + α * x) / x ^ 2 + α * (β - α) / (y + α * x)) *
          deriv gY (univV α β x y)) = 0 := by
    rw [← hder]; field_simp; ring
  exact (mul_eq_zero.mp hprod).resolve_left (div_ne_zero hba (pow_ne_zero 3 hden1))

private lemma second_order_pde_poly {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β)
    {hU hV hX hY : ℝ → ℝ} (hUc : ContDiffOn ℝ 2 hU (Ioi 0))
    (hXc : ContDiffOn ℝ 2 hX (Ioi 0)) (hYc : ContDiffOn ℝ 2 hY (Ioi 0))
    (heq : ∀ σ τ : ℝ, 0 < σ → 0 < τ → hU (univU α β σ τ) + hV (univV α β σ τ) = hX σ + hY τ)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    -2 * u * v * (v + β * u) * deriv hX u -
      u ^ 2 * (v ^ 2 + 2 * β * u * v + α * β * u ^ 2) * deriv (deriv hX) u +
      2 * α * u * v * (v + β * u) * deriv hY v +
      v ^ 2 * (v ^ 2 + 2 * α * u * v + α * β * u ^ 2) * deriv (deriv hY) v = 0 := by
  set x := univU α β u v; set y := univV α β u v
  have h := second_order_pde_xy hα hβ hαβ hUc hXc hYc heq
    (univU_pos hα hβ hu hv) (univV_pos hα hβ hu hv)
  rw [univU_invol hα hβ hu hv, univV_invol hα hβ hu hv] at h
  have : 0 < v + α * u := by positivity
  have : 0 < v + β * u := by positivity
  have hmul : u * v * (v + β * u) *
      (-2 * deriv hX u -
        ((y ^ 2 + 2 * β * x * y + α * β * x ^ 2) / (y ^ 2 * (y + α * x))) * deriv (deriv hX) u +
        2 * α * deriv hY v +
        ((y + α * x) / x ^ 2 + α * (β - α) / (y + α * x)) * deriv (deriv hY) v) = 0 := by
    rw [h, mul_zero]
  rw [← hmul]; dsimp only [x, y, univU, univV]; field_simp; ring

private lemma exists_deriv_snd_form {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β)
    {hU hV hX hY : ℝ → ℝ} (hUc : ContDiffOn ℝ 2 hU (Ioi 0))
    (hXc : ContDiffOn ℝ 2 hX (Ioi 0)) (hYc : ContDiffOn ℝ 2 hY (Ioi 0))
    (heq : ∀ σ τ : ℝ, 0 < σ → 0 < τ → hU (univU α β σ τ) + hV (univV α β σ τ) = hX σ + hY τ) :
    ∃ p q r : ℝ, ∀ v : ℝ, 0 < v → deriv hY v = p * v⁻¹ + q - r * (v ^ 2)⁻¹ := by
  set gX := deriv hX; set gY := deriv hY
  let A (u : ℝ) : ℝ := -2 * u * gX u - u ^ 2 * deriv gX u
  let B (u : ℝ) : ℝ := -2 * β * u ^ 2 * gX u - 2 * β * u ^ 3 * deriv gX u
  let C (u : ℝ) : ℝ := -α * β * u ^ 4 * deriv gX u
  have hpoly : ∀ u v : ℝ, 0 < u → 0 < v →
      (v ^ 4 * deriv gY v) + u * (2 * α * v ^ 2 * gY v + 2 * α * v ^ 3 * deriv gY v) +
        u ^ 2 * (2 * α * β * v * gY v + α * β * v ^ 2 * deriv gY v) +
        (A u * v ^ 2 + B u * v + C u) = 0 := by
    intro u v hu hv
    have h := second_order_pde_poly hα hβ hαβ hUc hXc hYc heq hu hv
    dsimp only [gX, gY, A, B, C]; linear_combination h
  let c₂ : ℝ := -(A 3 - 2 * A 2 + A 1) / (2 * α * β)
  let c₁ : ℝ := -(B 3 - 2 * B 2 + B 1) / (2 * α * β)
  let c₀ : ℝ := -(C 3 - 2 * C 2 + C 1) / (2 * α * β)
  let d₂ : ℝ := -(A 3 - 3 * A 2 + 3 * A 1)
  let d₁ : ℝ := -(B 3 - 3 * B 2 + 3 * B 1)
  let d₀ : ℝ := -(C 3 - 3 * C 2 + 3 * C 1)
  have hab : 2 * α * β ≠ 0 := by positivity
  have hP20 : ∀ v : ℝ, 0 < v →
      (2 * v * gY v + v ^ 2 * deriv gY v = c₂ * v ^ 2 + c₁ * v + c₀) ∧
      (v ^ 4 * deriv gY v = d₂ * v ^ 2 + d₁ * v + d₀) := by
    intro v hv
    set X0 := v ^ 4 * deriv gY v
    set X1 := 2 * α * v ^ 2 * gY v + 2 * α * v ^ 3 * deriv gY v
    set X2 := 2 * α * β * v * gY v + α * β * v ^ 2 * deriv gY v
    have e1 : X0 + 1 * X1 + 1 ^ 2 * X2 + (A 1 * v ^ 2 + B 1 * v + C 1) = 0 :=
      hpoly 1 v (by norm_num) hv
    have e2 : X0 + 2 * X1 + 2 ^ 2 * X2 + (A 2 * v ^ 2 + B 2 * v + C 2) = 0 :=
      hpoly 2 v (by norm_num) hv
    have e3 : X0 + 3 * X1 + 3 ^ 2 * X2 + (A 3 * v ^ 2 + B 3 * v + C 3) = 0 :=
      hpoly 3 v (by norm_num) hv
    norm_num at e1 e2 e3
    have hlin0 : 2 * X2 + ((A 3 - 2 * A 2 + A 1) * v ^ 2 + (B 3 - 2 * B 2 + B 1) * v +
        (C 3 - 2 * C 2 + C 1)) = 0 := by linear_combination e3 - 2 * e2 + e1
    have hP0_0 : X0 + ((A 3 - 3 * A 2 + 3 * A 1) * v ^ 2 + (B 3 - 3 * B 2 + 3 * B 1) * v +
        (C 3 - 3 * C 2 + 3 * C 1)) = 0 := by linear_combination e3 - 3 * e2 + 3 * e1
    refine ⟨?_, ?_⟩
    · apply mul_left_cancel₀ hab
      dsimp only [c₂, c₁, c₀, X2] at hlin0 ⊢; field_simp; linear_combination hlin0
    · dsimp only [d₂, d₁, d₀, X0] at hP0_0 ⊢; linear_combination hP0_0
  let Φ (v : ℝ) : ℝ := v ^ 2 * gY v - ((c₂ / 3) * v ^ 3 + (c₁ / 2) * v ^ 2 + c₀ * v)
  have hΦ_deriv : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt Φ 0 v := by
    intro v (hv : 0 < v)
    have dgY := differentiableAt_of_contDiffOn (contDiffOn_deriv_of_contDiffOn_two hYc)
      one_ne_zero hv
    have h1 : HasDerivAt (fun t ↦ t ^ 2 * gY t) (2 * v ^ 1 * gY v + v ^ 2 * deriv gY v) v := by
      simpa [Pi.mul_def] using ((hasDerivAt_id v).pow 2).mul dgY.hasDerivAt
    have ha : HasDerivAt (fun t ↦ (c₂ / 3) * t ^ 3) ((c₂ / 3) * (3 * v ^ 2)) v := by
      simpa using (((hasDerivAt_id v).pow 3).const_mul (c₂ / 3))
    have hb : HasDerivAt (fun t ↦ (c₁ / 2) * t ^ 2) ((c₁ / 2) * (2 * v ^ 1)) v := by
      simpa using (((hasDerivAt_id v).pow 2).const_mul (c₁ / 2))
    have hc : HasDerivAt (fun t ↦ c₀ * t) (c₀ * 1) v := by
      simpa using ((hasDerivAt_id v).const_mul c₀)
    have h2 : HasDerivAt (fun t ↦ (c₂ / 3) * t ^ 3 + (c₁ / 2) * t ^ 2 + c₀ * t)
        ((c₂ / 3) * (3 * v ^ 2) + (c₁ / 2) * (2 * v ^ 1) + c₀ * 1) v := by
      simpa [Pi.add_def] using (ha.add hb).add hc
    convert h1.sub h2 using 1
    linear_combination -(hP20 v hv).1
  have hΦ_const : ∀ v : ℝ, 0 < v → Φ v = Φ 1 := fun v hv ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx ↦ (hΦ_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hΦ_deriv x hx).deriv) hv (by norm_num : (1 : ℝ) ∈ Ioi 0)
  let cₘ₁ : ℝ := Φ 1
  have hgY_form : ∀ v : ℝ, 0 < v →
      gY v = (c₂ / 3) * v + (c₁ / 2) + c₀ * v⁻¹ + cₘ₁ * (v ^ 2)⁻¹ := by
    intro v hv
    have h := hΦ_const v hv; have hv0 : v ≠ 0 := hv.ne'
    dsimp only [Φ, cₘ₁] at h ⊢; field_simp at h ⊢; linarith
  have hdgY_form : ∀ v : ℝ, 0 < v →
      deriv gY v = (c₂ / 3) - c₀ * (v ^ 2)⁻¹ - 2 * cₘ₁ * (v ^ 3)⁻¹ := by
    intro v hv
    have hev : gY =ᶠ[𝓝 v] fun t ↦ (c₂ / 3) * t + (c₁ / 2) + c₀ * t⁻¹ + cₘ₁ * (t ^ 2)⁻¹ := by
      filter_upwards [isOpen_Ioi.mem_nhds hv] with t (ht : 0 < t); exact hgY_form t ht
    have hv0 : v ≠ 0 := hv.ne'
    have h1 : HasDerivAt (fun t ↦ (c₂ / 3) * t + (c₁ / 2)) (c₂ / 3) v := by
      simpa using (((hasDerivAt_id v).const_mul (c₂ / 3)).add_const (c₁ / 2))
    have h2 := (hasDerivAt_inv hv0).const_mul c₀
    have h3 := (((hasDerivAt_id v).pow 2).inv (pow_ne_zero 2 hv0)).const_mul cₘ₁
    have hsum : HasDerivAt (fun t ↦ (c₂ / 3) * t + (c₁ / 2) + c₀ * t⁻¹ + cₘ₁ * (t ^ 2)⁻¹)
        ((c₂ / 3) + c₀ * (-(v ^ 2)⁻¹) + cₘ₁ * (-(2 * v ^ 1 * 1) / ((v ^ 2) ^ 2))) v := by
      simpa [Pi.add_def] using (h1.add h2).add h3
    rw [hev.deriv_eq, hsum.deriv]; field_simp; ring
  have hquart : ∀ v : ℝ, 0 < v →
      (c₂ / 3) * v ^ 4 - c₀ * v ^ 2 - 2 * cₘ₁ * v = d₂ * v ^ 2 + d₁ * v + d₀ := by
    intro v hv
    have h1 := (hP20 v hv).2; rw [hdgY_form v hv] at h1
    have hv0 : v ≠ 0 := hv.ne'; rw [← h1]; field_simp
  have hq1 := hquart 1 (by norm_num); have hq2 := hquart 2 (by norm_num)
  have hq3 := hquart 3 (by norm_num); have hq4 := hquart 4 (by norm_num)
  norm_num at hq1 hq2 hq3 hq4
  have hc2 : c₂ = 0 := by linarith
  refine ⟨c₀, c₁ / 2, -cₘ₁, fun v hv ↦ ?_⟩
  have h := hgY_form v hv; rw [hc2] at h; dsimp only [gY] at h
  linarith [show (0 / 3 : ℝ) * v = 0 by ring]

private lemma first_order_pde_right {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {hU hV hX hY : ℝ → ℝ}
    (hUc : ContDiffOn ℝ 2 hU (Ioi 0)) (hVc : ContDiffOn ℝ 2 hV (Ioi 0))
    (hYc : ContDiffOn ℝ 2 hY (Ioi 0))
    (heq : ∀ σ τ : ℝ, 0 < σ → 0 < τ → hU (univU α β σ τ) + hV (univV α β σ τ) = hX σ + hY τ)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (-(y ^ 2 + 2 * β * x * y + α * β * x ^ 2) / (y ^ 2 * (y + α * x) ^ 2)) *
        deriv hU (univU α β x y) +
      (-(β - α) / (y + α * x) ^ 2) * deriv hV (univV α β x y) = deriv hY y := by
  have hev : (fun s ↦ hU (univU α β x s) + hV (univV α β x s)) =ᶠ[𝓝 y] fun s ↦ hX x + hY s := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with s (hs : 0 < s); exact heq x s hx hs
  have dhU := differentiableAt_of_contDiffOn hUc (by norm_num) (univU_pos hα hβ hx hy)
  have dhV := differentiableAt_of_contDiffOn hVc (by norm_num) (univV_pos hα hβ hx hy)
  have dhY := differentiableAt_of_contDiffOn hYc (by norm_num) hy
  have hlhs : HasDerivAt (fun s ↦ hU (univU α β x s) + hV (univV α β x s))
      (deriv hU (univU α β x y) *
          (-(y ^ 2 + 2 * β * x * y + α * β * x ^ 2) / (y ^ 2 * (y + α * x) ^ 2)) +
        deriv hV (univV α β x y) * (-(β - α) / (y + α * x) ^ 2)) y :=
    (dhU.hasDerivAt.comp y (hasDerivAt_univU_right hα hx hy)).add
      (dhV.hasDerivAt.comp y (hasDerivAt_univV_right hα hx hy))
  have hrhs : HasDerivAt (fun s ↦ hX x + hY s) (deriv hY y) y := by
    simpa using dhY.hasDerivAt.const_add (hX x)
  have hder := hev.deriv_eq
  rw [hlhs.deriv, hrhs.deriv] at hder
  linarith [mul_comm (deriv hU (univU α β x y))
      (-(y ^ 2 + 2 * β * x * y + α * β * x ^ 2) / (y ^ 2 * (y + α * x) ^ 2)),
    mul_comm (deriv hV (univV α β x y)) (-(β - α) / (y + α * x) ^ 2)]

private lemma exists_deriv_fst_of_snd_right {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {hU hV hX hY : ℝ → ℝ} (hUc : ContDiffOn ℝ 2 hU (Ioi 0)) (hVc : ContDiffOn ℝ 2 hV (Ioi 0))
    (hYc : ContDiffOn ℝ 2 hY (Ioi 0))
    (heq : ∀ σ τ : ℝ, 0 < σ → 0 < τ → hU (univU α β σ τ) + hV (univV α β σ τ) = hX σ + hY τ)
    {pV qV rV pY qY rY : ℝ}
    (hV_der : ∀ τ : ℝ, 0 < τ → deriv hV τ = pV * τ⁻¹ + qV - rV * (τ ^ 2)⁻¹)
    (hY_der : ∀ τ : ℝ, 0 < τ → deriv hY τ = pY * τ⁻¹ + qY - rY * (τ ^ 2)⁻¹) :
    ∃ p q r : ℝ, ∀ w : ℝ, 0 < w → deriv hU w = p * w⁻¹ + q - r * (w ^ 2)⁻¹ := by
  let k : ℝ := (β + 1) / (α + 1); have hk : 0 < k := by positivity
  let denom : ℝ := 1 + 2 * β + α * β; have hden : denom ≠ 0 := by dsimp only [denom]; positivity
  refine ⟨-((β - α) * pV + (1 + α) * (1 + β) * pY) / denom,
    -((β - α) * qV - (1 + α) ^ 2 * rY) / denom,
    -((β - α) * rV - (1 + β) ^ 2 * qY) / denom, fun w hw ↦ ?_⟩
  let x : ℝ := k * w⁻¹; have hx : 0 < x := by positivity
  have hux : univU α β x x = w := by dsimp only [univU, x, k]; have := hw.ne'; field_simp; ring
  have hvx : univV α β x x = w := by dsimp only [univV, x, k]; have := hw.ne'; field_simp; ring
  have hpde := first_order_pde_right hα hβ hUc hVc hYc heq hx hx
  rw [hux, hvx, hV_der w hw, hY_der x hx] at hpde
  have hw0 : w ≠ 0 := hw.ne'
  apply mul_left_cancel₀ hden
  dsimp only [x, k, denom] at hpde ⊢; field_simp at hpde ⊢
  have hpde' : -(1 + 2 * β + α * β) * w ^ 2 * deriv hU w -
      (β - α) * (w * (pV + w * qV) - rV) =
      (β + 1) * ((α + 1) * w * pY + (β + 1) * qY) - (α + 1) ^ 2 * w ^ 2 * rY := by
    apply mul_left_cancel₀ (by positivity : (α + 1) ^ 2 ≠ 0); ring_nf at hpde ⊢; linarith
  ring_nf at hpde' ⊢; linarith

private lemma exists_all_deriv_forms {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β)
    {hU hV hX hY : ℝ → ℝ} (hUc : ContDiffOn ℝ 2 hU (Ioi 0)) (hVc : ContDiffOn ℝ 2 hV (Ioi 0))
    (hXc : ContDiffOn ℝ 2 hX (Ioi 0)) (hYc : ContDiffOn ℝ 2 hY (Ioi 0))
    (heq : ∀ σ τ : ℝ, 0 < σ → 0 < τ → hU (univU α β σ τ) + hV (univV α β σ τ) = hX σ + hY τ) :
    (∃ p q r : ℝ, ∀ τ : ℝ, 0 < τ → deriv hU τ = p * τ⁻¹ + q - r * (τ ^ 2)⁻¹) ∧
    (∃ p q r : ℝ, ∀ τ : ℝ, 0 < τ → deriv hV τ = p * τ⁻¹ + q - r * (τ ^ 2)⁻¹) ∧
    (∃ p q r : ℝ, ∀ τ : ℝ, 0 < τ → deriv hX τ = p * τ⁻¹ + q - r * (τ ^ 2)⁻¹) ∧
    (∃ p q r : ℝ, ∀ τ : ℝ, 0 < τ → deriv hY τ = p * τ⁻¹ + q - r * (τ ^ 2)⁻¹) := by
  have heq' : ∀ σ τ : ℝ, 0 < σ → 0 < τ → hX (univU α β σ τ) + hY (univV α β σ τ) = hU σ + hV τ :=
    fun σ τ hσ hτ ↦ functional_eq_swap hα hβ heq hσ hτ
  obtain ⟨pY, qY, rY, hY_der⟩ := exists_deriv_snd_form hα hβ hαβ hUc hXc hYc heq
  obtain ⟨pV, qV, rV, hV_der⟩ := exists_deriv_snd_form hα hβ hαβ hXc hUc hVc heq'
  obtain ⟨pU, qU, rU, hU_der⟩ :=
    exists_deriv_fst_of_snd_right hα hβ hUc hVc hYc heq hV_der hY_der
  obtain ⟨pX, qX, rX, hX_der⟩ :=
    exists_deriv_fst_of_snd_right hα hβ hXc hYc hVc heq' hY_der hV_der
  exact ⟨⟨pU, qU, rU, hU_der⟩, ⟨pV, qV, rV, hV_der⟩, ⟨pX, qX, rX, hX_der⟩, ⟨pY, qY, rY, hY_der⟩⟩

private lemma eq_logGig_of_deriv {h : ℝ → ℝ} (hc : ContDiffOn ℝ 2 h (Ioi 0))
    {p q r : ℝ} (hder : ∀ τ : ℝ, 0 < τ → deriv h τ = p * τ⁻¹ + q - r * (τ ^ 2)⁻¹) :
    ∃ c : ℝ, ∀ τ : ℝ, 0 < τ → h τ = p * Real.log τ + q * τ + r / τ + c := by
  let ψ (τ : ℝ) : ℝ := h τ - (p * Real.log τ + q * τ + r * τ⁻¹)
  have hψ_deriv : ∀ τ ∈ Ioi (0 : ℝ), HasDerivAt ψ 0 τ := by
    intro τ (hτ : 0 < τ)
    have dh := differentiableAt_of_contDiffOn hc (by norm_num) hτ
    have h1 := (Real.hasDerivAt_log hτ.ne').const_mul p
    have h2 : HasDerivAt (fun t ↦ q * t) (q * 1) τ := by simpa using (hasDerivAt_id τ).const_mul q
    have h3 := (hasDerivAt_inv hτ.ne').const_mul r
    have hsum : HasDerivAt (fun t ↦ p * Real.log t + q * t + r * t⁻¹)
        (p * τ⁻¹ + q * 1 + r * (-(τ ^ 2)⁻¹)) τ := by simpa [Pi.add_def] using (h1.add h2).add h3
    convert dh.hasDerivAt.sub hsum using 1; rw [hder τ hτ]; ring
  have hψ_const : ∀ τ : ℝ, 0 < τ → ψ τ = ψ 1 := fun τ hτ ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx ↦ (hψ_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hψ_deriv x hx).deriv) hτ (by norm_num : (1 : ℝ) ∈ Ioi 0)
  refine ⟨ψ 1, fun τ hτ ↦ ?_⟩
  have h1 := hψ_const τ hτ; dsimp only [ψ] at h1 ⊢; rw [div_eq_mul_inv]; linarith

private lemma match_parameters_half {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β)
    {hU hV hX hY : ℝ → ℝ} (hUc : ContDiffOn ℝ 2 hU (Ioi 0))
    (hXc : ContDiffOn ℝ 2 hX (Ioi 0)) (hYc : ContDiffOn ℝ 2 hY (Ioi 0))
    (heq : ∀ σ τ : ℝ, 0 < σ → 0 < τ → hU (univU α β σ τ) + hV (univV α β σ τ) = hX σ + hY τ)
    {pU qU rU pX qX rX pY qY rY : ℝ}
    (hU_der : ∀ τ : ℝ, 0 < τ → deriv hU τ = pU * τ⁻¹ + qU - rU * (τ ^ 2)⁻¹)
    (hX_der : ∀ τ : ℝ, 0 < τ → deriv hX τ = pX * τ⁻¹ + qX - rX * (τ ^ 2)⁻¹)
    (hY_der : ∀ τ : ℝ, 0 < τ → deriv hY τ = pY * τ⁻¹ + qY - rY * (τ ^ 2)⁻¹) :
    pU = -pY ∧ pX = -pY ∧ qX = α * qY ∧ rU = qY ∧ qU = α * rX ∧ rY = β * rX := by
  have hba : β - α ≠ 0 := sub_ne_zero.mpr hαβ.symm
  have hray : ∀ ρ x : ℝ, 0 < ρ → 0 < x →
      (β - α) * (pX * (ρ * (ρ + α) / (ρ + β)) * x + qX -
          rX * (ρ * (ρ + α) / (ρ + β)) ^ 2 * x ^ 2) -
        (ρ ^ 2 + 2 * α * ρ + α * β) *
          (pY * ((ρ + α) / (ρ + β)) * x + qY - rY * ((ρ + α) / (ρ + β)) ^ 2 * x ^ 2) =
      (ρ + α) ^ 2 * (pU * x + qU * x ^ 2 - rU) := by
    intro ρ x hρ hx
    have hy : 0 < ρ * x := mul_pos hρ hx
    have hpde := first_order_pde hα hβ hUc hXc hYc heq hx hy
    rw [hX_der _ (univU_pos hα hβ hx hy), hY_der _ (univV_pos hα hβ hx hy), hU_der x hx] at hpde
    dsimp only [univU, univV] at hpde
    have : 0 < ρ + α := by positivity
    have : 0 < ρ + β := by positivity
    have : 0 < ρ * x + α * x := by positivity
    have : 0 < ρ * x + β * x := by positivity
    have : x ≠ 0 := hx.ne'; have : ρ ≠ 0 := hρ.ne'
    field_simp at hpde ⊢; linear_combination hpde
  have hcoeff : ∀ ρ : ℝ, 0 < ρ →
      ((β - α) * qX - (ρ ^ 2 + 2 * α * ρ + α * β) * qY = -(ρ + α) ^ 2 * rU) ∧
      ((β - α) * ρ * pX - (ρ ^ 2 + 2 * α * ρ + α * β) * pY = (ρ + α) * (ρ + β) * pU) ∧
      (-(β - α) * ρ ^ 2 * rX + (ρ ^ 2 + 2 * α * ρ + α * β) * rY = (ρ + β) ^ 2 * qU) := by
    intro ρ hρ
    have e1 := hray ρ 1 hρ (by norm_num); have e2 := hray ρ 2 hρ (by norm_num)
    have e3 := hray ρ 3 hρ (by norm_num); norm_num at e1 e2 e3
    have h0 : (β - α) * qX - (ρ ^ 2 + 2 * α * ρ + α * β) * qY = -(ρ + α) ^ 2 * rU := by linarith
    have h1_raw : (β - α) * (pX * (ρ * (ρ + α) / (ρ + β))) -
        (ρ ^ 2 + 2 * α * ρ + α * β) * (pY * ((ρ + α) / (ρ + β))) = (ρ + α) ^ 2 * pU := by linarith
    have h2_raw : -(β - α) * (rX * (ρ * (ρ + α) / (ρ + β)) ^ 2) +
        (ρ ^ 2 + 2 * α * ρ + α * β) * (rY * ((ρ + α) / (ρ + β)) ^ 2) =
        (ρ + α) ^ 2 * qU := by linarith
    have hpa : ρ + α ≠ 0 := by positivity
    have hpb : ρ + β ≠ 0 := by positivity
    refine ⟨h0, ?_, ?_⟩
    · apply mul_left_cancel₀ (div_ne_zero hpa hpb); field_simp at h1_raw ⊢; linarith
    · apply mul_left_cancel₀ (pow_ne_zero 2 (div_ne_zero hpa hpb)); field_simp at h2_raw ⊢; linarith
  obtain ⟨c0_1, c1_1, c2_1⟩ := hcoeff 1 (by norm_num)
  obtain ⟨c0_2, c1_2, c2_2⟩ := hcoeff 2 (by norm_num)
  obtain ⟨c0_3, c1_3, c2_3⟩ := hcoeff 3 (by norm_num)
  norm_num at c0_1 c1_1 c2_1 c0_2 c1_2 c2_2 c0_3 c1_3 c2_3
  have hrU : rU = qY := by
    have h : (3 + 2 * α) * (rU - qY) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by positivity))
  have hqX : qX = α * qY := by
    rw [hrU] at c0_1
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (β - α) * (qX - α * qY) = 0 by linarith)
      ).resolve_left hba)
  have hpU : pU = -pY := by
    have h12 : (-2 + α * β) * (pU + pY) = 0 := by linarith
    have h13 : (-6 + 2 * (α * β)) * (pU + pY) = 0 := by linarith
    linarith
  have hpX : pX = -pY := by
    rw [hpU] at c1_1
    linarith [(mul_eq_zero.mp (show (β - α) * (pX + pY) = 0 by linarith)).resolve_left hba]
  have hqU_rel : α * rY = β * qU := by linarith
  have hrY : rY = β * rX := by
    have hquad : -(β - α) * rX + rY - qU = 0 := by linarith
    have h : (β - α) * (rY - β * rX) = 0 := by linear_combination β * hquad - hqU_rel
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hba)
  have hqU : qU = α * rX := by
    rw [hrY] at hqU_rel
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show β * (qU - α * rX) = 0 by linarith)
      ).resolve_left hβ.ne')
  exact ⟨hpU, hpX, hqX, hrU, hqU, hrY⟩

end AlgebraAndCalculus

section MainTheorems

/-- Univariate `C^2` GIG log-density characterization: any quadruple `(hU, hV, hX, hY)` of
`ContDiffOn ℝ 2` functions on `(0, ∞)` solving the quadrirational logarithmic functional equation
for distinct parameters `α, β > 0` has the exact GIG logarithmic density form with parameters
`(l, a, b)` and additive constants satisfying `cU + cV = cX + cY`. -/
theorem univariate_gig_log_density_characterization
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β)
    {hU hV hX hY : ℝ → ℝ}
    (hUc : ContDiffOn ℝ 2 hU (Ioi 0)) (hVc : ContDiffOn ℝ 2 hV (Ioi 0))
    (hXc : ContDiffOn ℝ 2 hX (Ioi 0)) (hYc : ContDiffOn ℝ 2 hY (Ioi 0))
    (heq : ∀ σ τ : ℝ, 0 < σ → 0 < τ →
      hU ((τ + β * σ) / (τ * (τ + α * σ))) +
        hV ((τ + β * σ) / (σ * (τ + α * σ))) = hX σ + hY τ) :
    ∃ l a b cU cV cX cY : ℝ,
      cU + cV = cX + cY ∧
      (∀ τ : ℝ, 0 < τ → hU τ = -l * Real.log τ - α * b * τ - a / τ + cU) ∧
      (∀ τ : ℝ, 0 < τ → hV τ = l * Real.log τ - b * τ - β * a / τ + cV) ∧
      (∀ τ : ℝ, 0 < τ → hX τ = -l * Real.log τ - α * a * τ - b / τ + cX) ∧
      (∀ τ : ℝ, 0 < τ → hY τ = l * Real.log τ - a * τ - β * b / τ + cY) := by
  have heq_uv : ∀ σ τ : ℝ, 0 < σ → 0 < τ →
      hU (univU α β σ τ) + hV (univV α β σ τ) = hX σ + hY τ := heq
  have heq_xy : ∀ σ τ : ℝ, 0 < σ → 0 < τ →
      hX (univU α β σ τ) + hY (univV α β σ τ) = hU σ + hV τ :=
    fun σ τ hσ hτ ↦ functional_eq_swap hα hβ heq_uv hσ hτ
  obtain ⟨⟨pU, qU, rU, hU_der⟩, ⟨pV, qV, rV, hV_der⟩,
    ⟨pX, qX, rX, hX_der⟩, ⟨pY, qY, rY, hY_der⟩⟩ :=
    exists_all_deriv_forms hα hβ hαβ hUc hVc hXc hYc heq_uv
  obtain ⟨hpU, hpX, hqX, hrU, hqU, hrY⟩ :=
    match_parameters_half hα hβ hαβ hUc hXc hYc heq_uv hU_der hX_der hY_der
  obtain ⟨hpX', _, _, hrX', _, hrV⟩ :=
    match_parameters_half hα hβ hαβ hXc hUc hVc heq_xy hX_der hU_der hV_der
  obtain ⟨cU, hcU⟩ := eq_logGig_of_deriv hUc hU_der
  obtain ⟨cV, hcV⟩ := eq_logGig_of_deriv hVc hV_der
  obtain ⟨cX, hcX⟩ := eq_logGig_of_deriv hXc hX_der
  obtain ⟨cY, hcY⟩ := eq_logGig_of_deriv hYc hY_der
  let l : ℝ := pY; let a : ℝ := -qY; let b : ℝ := -rX
  have hpV : pV = l := by dsimp only [l]; linarith
  have hqV : qV = -b := by dsimp only [b]; linarith
  have hrV' : rV = -β * a := by
    have : rV = β * qY := by rw [hrV, hrU]
    dsimp only [a]; linarith
  have hc_sum : cU + cV = cX + cY := by
    have h11 := heq 1 1 zero_lt_one zero_lt_one
    set u1 := (1 + β * 1) / (1 * (1 + α * 1))
    have hu1 : 0 < u1 := by dsimp only [u1]; positivity
    rw [hcU u1 hu1, hcV u1 hu1, hcX 1 zero_lt_one, hcY 1 zero_lt_one,
      hpU, hqU, hrU, hpV, hqV, hrV', hpX, hqX, hrY, Real.log_one] at h11
    dsimp only [l, a, b, u1] at h11; field_simp at h11
    exact mul_left_cancel₀ (by positivity : (1 + α) * (1 + β) ≠ 0)
      (by ring_nf at h11 ⊢; linarith)
  refine ⟨l, a, b, cU, cV, cX, cY, hc_sum, ?_, ?_, ?_, ?_⟩
  · intro τ hτ; rw [hcU τ hτ, hpU, hqU, hrU]; dsimp only [l, a, b]; ring
  · intro τ hτ; rw [hcV τ hτ, hpV, hqV, hrV']; dsimp only [l, a, b]; ring
  · intro τ hτ; rw [hcX τ hτ, hpX, hqX]; dsimp only [l, a, b]; ring
  · intro τ hτ; rw [hcY τ hτ, hrY]; dsimp only [l, a, b]; ring

private lemma integrableOn_gigKernel_of_exp_logGig {q a b c : ℝ} {h : ℝ → ℝ}
    (hh : ∀ τ : ℝ, 0 < τ → h τ = (q - 1) * Real.log τ - (a / 2) * τ - (b / 2) / τ + c)
    (hint : IntegrableOn (fun τ ↦ Real.exp (h τ)) (Ioi 0)) :
    IntegrableOn (ProbabilityTheory.gigKernel q a b) (Ioi 0) := by
  refine IntegrableOn.congr_fun (hint.const_mul (Real.exp c)⁻¹) (fun τ (hτ : 0 < τ) ↦ ?_)
    measurableSet_Ioi
  rw [hh τ hτ, ProbabilityTheory.gigKernel_of_pos q a b hτ, Real.rpow_def_of_pos hτ,
    ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

private lemma integrableOn_gigKernel_of_exp_logGig_mul_rpow {q a b c : ℝ} {h : ℝ → ℝ}
    (hh : ∀ τ : ℝ, 0 < τ → h τ = (q + 1) * Real.log τ - (a / 2) * τ - (b / 2) / τ + c)
    (hint : IntegrableOn (fun τ ↦ Real.exp (h τ) * τ ^ (-2 : ℝ)) (Ioi 0)) :
    IntegrableOn (ProbabilityTheory.gigKernel q a b) (Ioi 0) := by
  refine IntegrableOn.congr_fun (hint.const_mul (Real.exp c)⁻¹) (fun τ (hτ : 0 < τ) ↦ ?_)
    measurableSet_Ioi
  rw [hh τ hτ, ProbabilityTheory.gigKernel_of_pos q a b hτ, Real.rpow_def_of_pos hτ,
    Real.rpow_def_of_pos hτ, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

/-- Strict positivity of the GIG parameters `a > 0` and `b > 0` from Lebesgue integrability of
the `(X, Y)` densities `exp (hX τ)` and `exp (hY τ) * τ ^ (-2)` on `(0, ∞)`. -/
theorem pos_parameters_of_integrableOn_Ioi_xy
    {α β l a b cX cY : ℝ} (hα : 0 < α) (hβ : 0 < β) {hX hY : ℝ → ℝ}
    (hX_eq : ∀ τ : ℝ, 0 < τ → hX τ = -l * Real.log τ - α * a * τ - b / τ + cX)
    (hY_eq : ∀ τ : ℝ, 0 < τ → hY τ = l * Real.log τ - a * τ - β * b / τ + cY)
    (hX_int : IntegrableOn (fun τ ↦ Real.exp (hX τ)) (Ioi 0))
    (hY_int : IntegrableOn (fun τ ↦ Real.exp (hY τ) * τ ^ (-2 : ℝ)) (Ioi 0)) :
    0 < a ∧ 0 < b := by
  have hkX : IntegrableOn (ProbabilityTheory.gigKernel (1 - l) (2 * α * a) (2 * b)) (Ioi 0) :=
    integrableOn_gigKernel_of_exp_logGig (c := cX) (fun τ hτ ↦ by rw [hX_eq τ hτ]; ring) hX_int
  have hkY : IntegrableOn (ProbabilityTheory.gigKernel (l - 1) (2 * a) (2 * β * b)) (Ioi 0) :=
    integrableOn_gigKernel_of_exp_logGig_mul_rpow (c := cY)
      (fun τ hτ ↦ by rw [hY_eq τ hτ]; ring) hY_int
  rw [ProbabilityTheory.integrableOn_gigKernel_Ioi_iff] at hkX hkY
  rcases hkX with ⟨ha, hb⟩ | ⟨ha, hb, hl⟩ | ⟨ha, hb, hl⟩ <;>
    rcases hkY with ⟨ha', hb'⟩ | ⟨ha', hb', hl'⟩ | ⟨ha', hb', hl'⟩ <;>
    exact ⟨by nlinarith, by nlinarith⟩

/-- Strict positivity of the GIG parameters `a > 0` and `b > 0` from Lebesgue integrability of
the `(U, V)` densities `exp (hU τ)` and `exp (hV τ) * τ ^ (-2)` on `(0, ∞)`. -/
theorem pos_parameters_of_integrableOn_Ioi_uv
    {α β l a b cU cV : ℝ} (hα : 0 < α) (hβ : 0 < β) {hU hV : ℝ → ℝ}
    (hU_eq : ∀ τ : ℝ, 0 < τ → hU τ = -l * Real.log τ - α * b * τ - a / τ + cU)
    (hV_eq : ∀ τ : ℝ, 0 < τ → hV τ = l * Real.log τ - b * τ - β * a / τ + cV)
    (hU_int : IntegrableOn (fun τ ↦ Real.exp (hU τ)) (Ioi 0))
    (hV_int : IntegrableOn (fun τ ↦ Real.exp (hV τ) * τ ^ (-2 : ℝ)) (Ioi 0)) :
    0 < a ∧ 0 < b := by
  have h := pos_parameters_of_integrableOn_Ioi_xy hα hβ hU_eq hV_eq hU_int hV_int
  exact ⟨h.2, h.1⟩

/-- Strict positivity of the GIG parameters `a > 0` and `b > 0` from Lebesgue integrability of
`exp (hX τ)` and `exp (hU τ)` on `(0, ∞)`. -/
theorem pos_parameters_of_integrableOn_Ioi_xu
    {α l a b cX cU : ℝ} (hα : 0 < α) {hX hU : ℝ → ℝ}
    (hX_eq : ∀ τ : ℝ, 0 < τ → hX τ = -l * Real.log τ - α * a * τ - b / τ + cX)
    (hU_eq : ∀ τ : ℝ, 0 < τ → hU τ = -l * Real.log τ - α * b * τ - a / τ + cU)
    (hX_int : IntegrableOn (fun τ ↦ Real.exp (hX τ)) (Ioi 0))
    (hU_int : IntegrableOn (fun τ ↦ Real.exp (hU τ)) (Ioi 0)) :
    0 < a ∧ 0 < b := by
  have hkX : IntegrableOn (ProbabilityTheory.gigKernel (1 - l) (2 * α * a) (2 * b)) (Ioi 0) :=
    integrableOn_gigKernel_of_exp_logGig (c := cX) (fun τ hτ ↦ by rw [hX_eq τ hτ]; ring) hX_int
  have hkU : IntegrableOn (ProbabilityTheory.gigKernel (1 - l) (2 * α * b) (2 * a)) (Ioi 0) :=
    integrableOn_gigKernel_of_exp_logGig (c := cU) (fun τ hτ ↦ by rw [hU_eq τ hτ]; ring) hU_int
  rw [ProbabilityTheory.integrableOn_gigKernel_Ioi_iff] at hkX hkU
  rcases hkX with ⟨ha, hb⟩ | ⟨ha, hb, hl⟩ | ⟨ha, hb, hl⟩ <;>
    rcases hkU with ⟨ha', hb'⟩ | ⟨ha', hb', hl'⟩ | ⟨ha', hb', hl'⟩ <;>
    exact ⟨by nlinarith, by nlinarith⟩

/-- Complete univariate `C^2` GIG characterization with strictly positive parameters `a > 0` and
`b > 0` when the corresponding probability densities are Lebesgue integrable on `(0, ∞)`. -/
theorem univariate_gig_characterization
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β)
    {hU hV hX hY : ℝ → ℝ}
    (hUc : ContDiffOn ℝ 2 hU (Ioi 0)) (hVc : ContDiffOn ℝ 2 hV (Ioi 0))
    (hXc : ContDiffOn ℝ 2 hX (Ioi 0)) (hYc : ContDiffOn ℝ 2 hY (Ioi 0))
    (heq : ∀ σ τ : ℝ, 0 < σ → 0 < τ →
      hU ((τ + β * σ) / (τ * (τ + α * σ))) +
        hV ((τ + β * σ) / (σ * (τ + α * σ))) = hX σ + hY τ)
    (hX_int : IntegrableOn (fun τ ↦ Real.exp (hX τ)) (Ioi 0))
    (hY_int : IntegrableOn (fun τ ↦ Real.exp (hY τ) * τ ^ (-2 : ℝ)) (Ioi 0)) :
    ∃ l a b cU cV cX cY : ℝ,
      0 < a ∧ 0 < b ∧ cU + cV = cX + cY ∧
      (∀ τ : ℝ, 0 < τ → hU τ = -l * Real.log τ - α * b * τ - a / τ + cU) ∧
      (∀ τ : ℝ, 0 < τ → hV τ = l * Real.log τ - b * τ - β * a / τ + cV) ∧
      (∀ τ : ℝ, 0 < τ → hX τ = -l * Real.log τ - α * a * τ - b / τ + cX) ∧
      (∀ τ : ℝ, 0 < τ → hY τ = l * Real.log τ - a * τ - β * b / τ + cY) := by
  obtain ⟨l, a, b, cU, cV, cX, cY, hc_sum, hU_eq, hV_eq, hX_eq, hY_eq⟩ :=
    univariate_gig_log_density_characterization hα hβ hαβ hUc hVc hXc hYc heq
  obtain ⟨ha, hb⟩ := pos_parameters_of_integrableOn_Ioi_xy hα hβ hX_eq hY_eq hX_int hY_int
  exact ⟨l, a, b, cU, cV, cX, cY, ha, hb, hc_sum, hU_eq, hV_eq, hX_eq, hY_eq⟩

end MainTheorems

end Papers.arxiv_2602_12713
