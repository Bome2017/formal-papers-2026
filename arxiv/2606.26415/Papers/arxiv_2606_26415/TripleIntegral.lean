module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony A. Ruffa and Bourama Toni,
   "A Finitely Generated Module Representation of the Bickley-Naylor Functions",
   arXiv:2606.26415v1, https://arxiv.org/abs/2606.26415v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26415.Defs

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection

/-!
# Three-Dimensional Exponential Kernel Integral and Order-`2, 3, 4` Bickley–Naylor Identity

Evaluation of the three-dimensional exponential kernel integral
`Papers.arxiv_2606_26415.bickleyTripleIntegral` via Gaussian-Basset reduction and via the
Ruffa–Toni multivariate power and trigonometric substitutions, establishing the linear identity
`x^2 * Ki_2(x) + 3 * x * Ki_3(x) + 3 * Ki_4(x) = x^2 * K_2(x)` for `0 < x` in Section 2 of
Anthony A. Ruffa and Bourama Toni, *A Finitely Generated Module Representation of the
Bickley-Naylor Functions* (`arXiv:2606.26415v1`, `sn-article.tex`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2606_26415`.

* `bickleyTripleIntegral`, `bickleyTripleIntegral_def`, `integrable_bickleyTripleIntegrand`:
  three-dimensional exponential kernel integral on `(0, ∞)^3` with distinct inner integration
  variable `w` and joint product-measure integrability for `0 < x`.
* `besselK_five_halves`, `bickleyTripleIntegral_eq_besselK_two`: explicit Matérn closed form for
  `K_{5/2}(x)` and evaluation `bickleyTripleIntegral x = (8 * √π / x^3) * K_2(x)` for `0 < x`.
* `bickleyTripleIntegralLiteral`, `bickleyTripleIntegralLiteral_def`,
  `bickleyTripleIntegralLiteral_not_forall_eq`: literal parameter-free reading of the printed
  integrand when all occurrences of `x` are bound by `dx`, together with a witness that this
  constant cannot equal `(8 * √π / x^3) * K_2(x)` for all `0 < x`.
* `bickleyTripleIntegral_eq_power_subst`, `bickleyTripleIntegral_eq_u1_integral`,
  `bickleyTripleIntegral_eq_trig_integral`, `bickleyTripleIntegral_eq_intervalIntegral_trig`:
  intermediate integral identities produced by the multivariate power substitution
  `w = √(y + z) * u₁`, `y = z * u₂` and trigonometric substitution `u₁ = tan θ`.
* `sq_mul_bickleyNaylor_two_add`: linear relation
  `x^2 * Ki_2(x) + 3 * x * Ki_3(x) + 3 * Ki_4(x) = x^2 * K_2(x)` for `0 < x`.

## Source correspondence

* `sn-article.tex` (`arXiv:2606.26415v1`, Section 2, `lines 145–233`):
  - Lemma 2, Eq. (7) (`lines 149–169`) and Eq. (9) (`lines 186–202`): `bickleyTripleIntegral`,
    `bickleyTripleIntegral_def`, `integrable_bickleyTripleIntegrand`,
    `bickleyTripleIntegral_eq_besselK_two`, `bickleyTripleIntegralLiteral`,
    `bickleyTripleIntegralLiteral_def`, `bickleyTripleIntegralLiteral_not_forall_eq`.
  - Multivariate power substitution, Eq. (10) (`lines 204–216`): `besselK_five_halves`,
    `bickleyTripleIntegral_eq_power_subst`, `bickleyTripleIntegral_eq_u1_integral`.
  - Trigonometric substitution, Eq. (11) (`lines 218–229`):
    `bickleyTripleIntegral_eq_trig_integral`, `bickleyTripleIntegral_eq_intervalIntegral_trig`.
  - Theorem 1, Eq. (8) (`lines 174–181, 231–232`): `sq_mul_bickleyNaylor_two_add`.
-/

public section

noncomputable section

open Filter Set MeasureTheory Real
open scoped Topology

namespace Papers.arxiv_2606_26415

/-! ### Three-dimensional exponential kernel integral and product integrability -/

/-- Three-dimensional exponential kernel integral
`∫ w in Ioi 0, ∫ y in Ioi 0, ∫ z in Ioi 0, exp (-(x^2 / 4) * (w^2 + y + z)) * exp (-(y + z)⁻¹)`
with parameter `x : ℝ` separated from the inner integration variable `w`. -/
@[pp_nodot]
def bickleyTripleIntegral (x : ℝ) : ℝ :=
  ∫ w in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), ∫ z in Ioi (0 : ℝ),
    exp (-(x ^ 2 / 4) * (w ^ 2 + y + z)) * exp (-(y + z)⁻¹)

/-- Unfolds `bickleyTripleIntegral` to its iterated integral over `(0, ∞)^3`. -/
theorem bickleyTripleIntegral_def (x : ℝ) :
    bickleyTripleIntegral x =
      ∫ w in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), ∫ z in Ioi (0 : ℝ),
        exp (-(x ^ 2 / 4) * (w ^ 2 + y + z)) * exp (-(y + z)⁻¹) := by
  rfl

private lemma integrableOn_comp_mul_left_Ioi {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : IntegrableOn f (Ioi 0)) :
    IntegrableOn (fun z : ℝ ↦ f (r * z)) (Ioi 0) := by
  have himg : (fun z : ℝ ↦ r * z) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext y
    simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨z, hz, h⟩ ↦ h ▸ mul_pos hr hz,
      fun hy ↦ ⟨r⁻¹ * y, mul_pos (inv_pos.mpr hr) hy, mul_inv_cancel_left₀ hr.ne' y⟩⟩
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun z _ ↦ (((hasDerivAt_id' z).const_mul r).congr_deriv (mul_one r)).hasDerivWithinAt)
    (mul_right_injective₀ hr.ne').injOn] at hf
  exact IntegrableOn.congr_fun (hf.const_mul r⁻¹)
    (fun z _ ↦ by rw [smul_eq_mul, abs_of_pos hr, inv_mul_cancel_left₀ hr.ne'])
    measurableSet_Ioi

private lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ exp (-a * t)) (Ioi 0) :=
  IntegrableOn.congr_fun (integrableOn_comp_mul_left_Ioi ha (integrableOn_exp_neg_Ioi 0))
    (fun t _ ↦ by ring_nf) measurableSet_Ioi

private lemma integrable_yz_kernel {a : ℝ} (ha : 0 < a) :
    Integrable (fun p : ℝ × ℝ ↦ exp (-a * (p.1 + p.2)) * exp (-(p.1 + p.2)⁻¹))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ exp (-a * p.1) * exp (-a * p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (integrableOn_exp_neg_mul_Ioi ha).mul_prod (integrableOn_exp_neg_mul_Ioi ha)
  rw [Measure.prod_restrict] at hprod ⊢
  refine hprod.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p ⟨hp1, hp2⟩
  rw [mem_Ioi] at hp1 hp2
  rw [norm_eq_abs, abs_of_pos (mul_pos (exp_pos _) (exp_pos _)),
    show -a * (p.1 + p.2) = -a * p.1 + -a * p.2 by ring, exp_add]
  refine mul_le_of_le_one_right (mul_pos (exp_pos _) (exp_pos _)).le ?_
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (add_pos hp1 hp2).le))

/-- Joint product-measure integrability of the three-dimensional exponential kernel integrand on
`(0, ∞) × (0, ∞) × (0, ∞)` for `0 < x`. -/
theorem integrable_bickleyTripleIntegrand {x : ℝ} (hx : 0 < x) :
    Integrable
      (fun p : ℝ × ℝ × ℝ ↦
        exp (-(x ^ 2 / 4) * (p.1 ^ 2 + p.2.1 + p.2.2)) * exp (-(p.2.1 + p.2.2)⁻¹))
      ((volume.restrict (Ioi (0 : ℝ))).prod
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))) := by
  have ha : 0 < x ^ 2 / 4 := by positivity
  have hgw : IntegrableOn (fun w : ℝ ↦ exp (-(x ^ 2 / 4) * w ^ 2)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq ha).integrableOn
  refine (hgw.mul_prod (integrable_yz_kernel ha)).congr (Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [show -(x ^ 2 / 4) * (p.1 ^ 2 + p.2.1 + p.2.2) =
    -(x ^ 2 / 4) * p.1 ^ 2 + -(x ^ 2 / 4) * (p.2.1 + p.2.2) by ring, exp_add, mul_assoc]

/-! ### Half-integer `K_{5/2}`, Basset scaling lemma, and evaluation in terms of `K_2` -/

/-- Half-integer Matérn closed form
`K_{5/2}(x) = √(π / (2 * x)) * exp (-x) * (1 + 3 / x + 3 / x^2)` for `0 < x`. -/
theorem besselK_five_halves {x : ℝ} (hx : 0 < x) :
    besselK (5 / 2) x = √(π / (2 * x)) * exp (-x) * (1 + 3 / x + 3 / x ^ 2) := by
  have hrec := besselK_add_one_sub_besselK_sub_one (3 / 2) hx
  rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by ring, show (3 / 2 : ℝ) - 1 = 1 / 2 by ring,
    show 2 * (3 / 2 : ℝ) = 3 by ring, besselK_one_half hx, besselK_three_halves hx] at hrec
  field_simp [hx.ne'] at hrec ⊢
  linarith

private lemma basset_scaled_integrand_eq {ν c d u : ℝ} (hc : 0 < c) (hd : 0 < d) (hu : 0 < u) :
    √(d / c) * ((√(d / c) * u) ^ (ν - 1) *
        (exp (-c * (√(d / c) * u)) * exp (-d * (√(d / c) * u)⁻¹))) =
      (√(d / c)) ^ ν * (u ^ (ν - 1) * exp (-(2 * √(c * d) / 2) * (u + u⁻¹))) := by
  set r : ℝ := √(d / c)
  have hr : 0 < r := sqrt_pos.mpr (div_pos hd hc)
  have hpow : r * r ^ (ν - 1) = r ^ ν := by
    conv_rhs => rw [show ν = 1 + (ν - 1) by ring, rpow_add hr, rpow_one]
  have hcr : c * r = √(c * d) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
      dsimp [r]
      rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
      field_simp [hc.ne'])
  have hdr : d * r⁻¹ = √(c * d) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
      dsimp [r]
      rw [mul_pow, inv_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
      field_simp [hc.ne', hd.ne'])
  rw [mul_rpow hr.le hu.le, mul_inv,
    show -c * (r * u) = -(c * r) * u by ring,
    show -d * (r⁻¹ * u⁻¹) = -(d * r⁻¹) * u⁻¹ by ring,
    hcr, hdr, ← exp_add,
    show -√(c * d) * u + -√(c * d) * u⁻¹ = -(2 * √(c * d) / 2) * (u + u⁻¹) by ring]
  linear_combination
    u ^ (ν - 1) * exp (-(2 * √(c * d) / 2) * (u + u⁻¹)) * hpow

private lemma integrableOn_rpow_mul_exp_neg_add_inv (ν : ℝ) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    IntegrableOn (fun z : ℝ ↦ z ^ (ν - 1) * (exp (-c * z) * exp (-d * z⁻¹))) (Ioi 0) := by
  set r : ℝ := √(d / c)
  have hr : 0 < r := sqrt_pos.mpr (div_pos hd hc)
  have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr
  have hbasset : IntegrableOn
      (fun u : ℝ ↦ r ^ ν * (u ^ (ν - 1) * exp (-(2 * √(c * d) / 2) * (u + u⁻¹)))) (Ioi 0) :=
    (integrableOn_bassetMacdonald ν (by positivity : 0 < 2 * √(c * d))).const_mul (r ^ ν)
  refine IntegrableOn.congr_fun
    ((integrableOn_comp_mul_left_Ioi hr_inv hbasset).const_mul r⁻¹)
    (fun z (hz : 0 < z) ↦ ?_) measurableSet_Ioi
  have h1 := basset_scaled_integrand_eq (ν := ν) hc hd (mul_pos hr_inv hz)
  rw [mul_inv_cancel_left₀ hr.ne'] at h1
  rw [← h1, inv_mul_cancel_left₀ hr.ne']

private lemma integral_rpow_mul_exp_neg_add_inv (ν : ℝ) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∫ z in Ioi (0 : ℝ), z ^ (ν - 1) * (exp (-c * z) * exp (-d * z⁻¹)) =
      2 * (√(d / c)) ^ ν * besselK ν (2 * √(c * d)) := by
  set r : ℝ := √(d / c)
  have hr : 0 < r := sqrt_pos.mpr (div_pos hd hc)
  let g : ℝ → ℝ := fun z ↦ z ^ (ν - 1) * (exp (-c * z) * exp (-d * z⁻¹))
  have hsub := integral_comp_mul_left_Ioi g 0 hr
  rw [mul_zero, smul_eq_mul] at hsub
  have hlhs : ∫ z in Ioi (0 : ℝ), g z = ∫ u in Ioi (0 : ℝ), r * g (r * u) := by
    rw [integral_const_mul, hsub, mul_inv_cancel_left₀ hr.ne']
  rw [hlhs]
  have hcongr : (∫ u in Ioi (0 : ℝ), r * g (r * u)) =
      r ^ ν * ∫ u in Ioi (0 : ℝ), u ^ (ν - 1) * exp (-(2 * √(c * d) / 2) * (u + u⁻¹)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦
      basset_scaled_integrand_eq hc hd hu
  rw [hcongr, besselK_eq_basset_integral ν (by positivity : 0 < 2 * √(c * d))]
  ring

private lemma tendsto_neg_inv_one_add_atTop :
    Tendsto (fun t : ℝ ↦ -(1 + t)⁻¹) atTop (𝓝 0) := by
  simpa using
    (tendsto_inv_atTop_zero.comp ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_id)).neg

private lemma integrableOn_inv_one_add_sq_Ioi :
    IntegrableOn (fun u : ℝ ↦ ((1 + u) ^ 2)⁻¹) (Ioi 0) := by
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(1 + t)⁻¹) (((1 + u) ^ 2)⁻¹) u := by
    intro u (hu : 0 < u)
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 u :=
      ((hasDerivAt_id u).const_add 1).congr_deriv (by ring)
    exact ((h1.inv (by linarith)).neg).congr_deriv (by ring)
  have hcont : ContinuousWithinAt (fun t : ℝ ↦ -(1 + t)⁻¹) (Ici 0) 0 :=
    (((continuousAt_const.add continuousAt_id).inv₀ (by norm_num)).neg).continuousWithinAt
  exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun u _ ↦ by positivity)
    tendsto_neg_inv_one_add_atTop

private lemma integral_inv_one_add_sq_Ioi :
    ∫ u in Ioi (0 : ℝ), ((1 + u) ^ 2)⁻¹ = 1 := by
  have hderiv : ∀ u ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(1 + t)⁻¹) (((1 + u) ^ 2)⁻¹) u := by
    intro u (hu : 0 ≤ u)
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 u :=
      ((hasDerivAt_id u).const_add 1).congr_deriv (by ring)
    exact ((h1.inv (by linarith)).neg).congr_deriv (by ring)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv integrableOn_inv_one_add_sq_Ioi
    tendsto_neg_inv_one_add_atTop
  norm_num at hftc
  exact hftc

private lemma integral_yz_kernel_eq {a : ℝ} (ha : 0 < a) :
    (∫ y in Ioi (0 : ℝ), ∫ z in Ioi (0 : ℝ), exp (-a * (y + z)) * exp (-(y + z)⁻¹)) =
      ∫ s in Ioi (0 : ℝ), s * (exp (-a * s) * exp (-s⁻¹)) := by
  let h : ℝ → ℝ := fun s ↦ exp (-a * s) * exp (-s⁻¹)
  have hswap1 := integral_integral_swap
    (f := fun y z : ℝ ↦ exp (-a * (y + z)) * exp (-(y + z)⁻¹)) (integrable_yz_kernel ha)
  rw [hswap1]
  have hsub1 : (∫ z in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), h (y + z)) =
      ∫ z in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), z * h (z * (1 + u)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    have hm := integral_comp_mul_left_Ioi (fun y ↦ h (y + z)) 0 hz
    rw [mul_zero, smul_eq_mul] at hm
    rw [integral_const_mul,
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦
        show h (z * (1 + u)) = h (z * u + z) by congr 1; ring,
      hm, mul_inv_cancel_left₀ hz.ne']
  change (∫ z in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), h (y + z)) =
    ∫ s in Ioi (0 : ℝ), s * h s
  rw [hsub1]
  have hzu_int : Integrable (Function.uncurry fun z u : ℝ ↦ z * h (z * (1 + u)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' (Measurable.aestronglyMeasurable (by dsimp [h]; fun_prop))]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have h1u : 0 < 1 + u := by linarith
      have hint_s : IntegrableOn (fun s : ℝ ↦ s ^ ((2 : ℝ) - 1) * h s) (Ioi 0) := by
        simpa [h] using integrableOn_rpow_mul_exp_neg_add_inv 2 ha zero_lt_one
      refine IntegrableOn.congr_fun
        ((integrableOn_comp_mul_left_Ioi h1u hint_s).const_mul (1 + u)⁻¹)
        (fun z _ ↦ ?_) measurableSet_Ioi
      dsimp only [Function.uncurry]
      rw [show (2 : ℝ) - 1 = 1 by ring, rpow_one, mul_comm (1 + u) z]
      linear_combination h (z * (1 + u)) *
        (by field_simp [h1u.ne'] : (1 + u)⁻¹ * (z * (1 + u)) = z)
    · refine IntegrableOn.congr_fun
        (integrableOn_inv_one_add_sq_Ioi.mul_const (∫ s in Ioi (0 : ℝ), s * h s))
        (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
      dsimp only [Function.uncurry]
      have h1u : 0 < 1 + u := by linarith
      have hm := integral_comp_mul_left_Ioi (fun s ↦ s * h s) 0 h1u
      rw [mul_zero, smul_eq_mul] at hm
      have hnorm : (∫ z in Ioi (0 : ℝ), ‖z * h (z * (1 + u))‖) =
          (1 + u)⁻¹ * ∫ z in Ioi (0 : ℝ), ((1 + u) * z) * h ((1 + u) * z) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
        rw [norm_eq_abs, abs_of_pos (mul_pos hz (mul_pos (exp_pos _) (exp_pos _))),
          mul_comm (1 + u) z]
        linear_combination h (z * (1 + u)) *
          (by field_simp [h1u.ne'] : z = (1 + u)⁻¹ * (z * (1 + u)))
      rw [hnorm, hm, ← mul_assoc, ← inv_pow]
      ring
  rw [integral_integral_swap hzu_int]
  have hsub2 : (∫ u in Ioi (0 : ℝ), ∫ z in Ioi (0 : ℝ), z * h (z * (1 + u))) =
      ∫ u in Ioi (0 : ℝ), ((1 + u) ^ 2)⁻¹ * ∫ s in Ioi (0 : ℝ), s * h s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have h1u : 0 < 1 + u := by linarith
    have hm := integral_comp_mul_left_Ioi (fun s ↦ s * h s) 0 h1u
    rw [mul_zero, smul_eq_mul] at hm
    have hl : (∫ z in Ioi (0 : ℝ), z * h (z * (1 + u))) =
        (1 + u)⁻¹ * ∫ z in Ioi (0 : ℝ), ((1 + u) * z) * h ((1 + u) * z) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
      rw [mul_comm (1 + u) z]
      linear_combination h (z * (1 + u)) *
        (by field_simp [h1u.ne'] : z = (1 + u)⁻¹ * (z * (1 + u)))
    rw [hl, hm, ← mul_assoc, ← inv_pow]
    ring
  rw [hsub2, integral_mul_const, integral_inv_one_add_sq_Ioi, one_mul]

/-- Closed-form evaluation of the three-dimensional exponential kernel integral in terms of `K_2`:
for `0 < x`, `bickleyTripleIntegral x = (8 * √π / x^3) * K_2(x)`. -/
theorem bickleyTripleIntegral_eq_besselK_two {x : ℝ} (hx : 0 < x) :
    bickleyTripleIntegral x = 8 * √π / x ^ 3 * besselK 2 x := by
  have ha : 0 < x ^ 2 / 4 := by positivity
  have hfact : bickleyTripleIntegral x =
      (∫ w in Ioi (0 : ℝ), exp (-(x ^ 2 / 4) * w ^ 2)) *
        (∫ y in Ioi (0 : ℝ), ∫ z in Ioi (0 : ℝ),
          exp (-(x ^ 2 / 4) * (y + z)) * exp (-(y + z)⁻¹)) := by
    rw [bickleyTripleIntegral_def, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    rw [show -(x ^ 2 / 4) * (w ^ 2 + y + z) =
      -(x ^ 2 / 4) * w ^ 2 + -(x ^ 2 / 4) * (y + z) by ring, exp_add, mul_assoc]
  have hgauss : ∫ w in Ioi (0 : ℝ), exp (-(x ^ 2 / 4) * w ^ 2) = √π / x := by
    rw [integral_gaussian_Ioi (x ^ 2 / 4),
      show π / (x ^ 2 / 4) = (2 * √π / x) ^ 2 by
        field_simp [hx.ne']; rw [sq_sqrt pi_pos.le]; ring,
      sqrt_sq (by positivity)]
    ring
  have hyz : (∫ y in Ioi (0 : ℝ), ∫ z in Ioi (0 : ℝ),
      exp (-(x ^ 2 / 4) * (y + z)) * exp (-(y + z)⁻¹)) = 8 / x ^ 2 * besselK 2 x := by
    rw [integral_yz_kernel_eq ha]
    have hb := integral_rpow_mul_exp_neg_add_inv 2 ha zero_lt_one
    have hcongr : (∫ s in Ioi (0 : ℝ), s * (exp (-(x ^ 2 / 4) * s) * exp (-s⁻¹))) =
        ∫ s in Ioi (0 : ℝ), s ^ ((2 : ℝ) - 1) * (exp (-(x ^ 2 / 4) * s) * exp (-1 * s⁻¹)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [show (2 : ℝ) - 1 = 1 by ring, rpow_one, neg_one_mul]
    rw [hcongr, hb, show 1 / (x ^ 2 / 4) = (2 / x) ^ 2 by field_simp [hx.ne']; ring,
      sqrt_sq (by positivity), rpow_two,
      show x ^ 2 / 4 * 1 = (x / 2) ^ 2 by ring, sqrt_sq (by positivity),
      show 2 * (x / 2) = x by ring]
    ring
  rw [hfact, hgauss, hyz]
  field_simp [hx.ne']

/-! ### Variable-collision counterexample for the literal parameter-free integrand -/

/-- Parameter-free triple integral obtained by binding both occurrences of `x` in the printed
integrand `e^{-(w^2 / 4)(w^2 + y + z)} e^{-(y + z)⁻¹}` to the inner integration variable. -/
@[pp_nodot]
def bickleyTripleIntegralLiteral : ℝ :=
  ∫ w in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), ∫ z in Ioi (0 : ℝ),
    exp (-(w ^ 2 / 4) * (w ^ 2 + y + z)) * exp (-(y + z)⁻¹)

/-- Unfolds `bickleyTripleIntegralLiteral` to its iterated integral on `(0, ∞)^3`. -/
theorem bickleyTripleIntegralLiteral_def :
    bickleyTripleIntegralLiteral =
      ∫ w in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), ∫ z in Ioi (0 : ℝ),
        exp (-(w ^ 2 / 4) * (w ^ 2 + y + z)) * exp (-(y + z)⁻¹) := by
  rfl

/-- Witness that the literal `x`-independent integral `bickleyTripleIntegralLiteral` cannot
equal `(8 * √π / x^3) * K_2(x)` for all `0 < x`. -/
theorem bickleyTripleIntegralLiteral_not_forall_eq :
    ¬ ∀ x : ℝ, 0 < x → bickleyTripleIntegralLiteral = 8 * √π / x ^ 3 * besselK 2 x := by
  intro h
  have h1 := h 1 zero_lt_one
  have h2 := h 2 zero_lt_two
  have hpos1 : 0 < besselK 2 1 := besselK_pos 2 zero_lt_one
  have hanti : besselK 2 2 ≤ besselK 2 1 := besselK_anti_right 2 zero_lt_one (by norm_num)
  have hpi : 0 < √π := sqrt_pos.mpr pi_pos
  have hlt : 8 * √π / 2 ^ 3 * besselK 2 2 < 8 * √π / 1 ^ 3 * besselK 2 1 := by
    have ha : 8 * √π / 2 ^ 3 * besselK 2 2 = √π * besselK 2 2 := by ring
    have hb : 8 * √π / 1 ^ 3 * besselK 2 1 = 8 * (√π * besselK 2 1) := by ring
    rw [ha, hb]
    have hle : √π * besselK 2 2 ≤ √π * besselK 2 1 :=
      mul_le_mul_of_nonneg_left hanti hpi.le
    have hpos_prod : 0 < √π * besselK 2 1 := mul_pos hpi hpos1
    linarith
  linarith

/-! ### Multivariate power substitution and `u₁` single-integral reduction -/

private lemma sqrt_pow_eq {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : √(a ^ n) = (√a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, sqrt_mul (pow_nonneg ha n), ih, pow_succ]

private def powerSubstIntegrand (x u₁ u₂ z : ℝ) : ℝ :=
  exp (-(1 / 4) * z * x ^ 2 * (1 + u₁ ^ 2) * (1 + u₂)) * exp (-z⁻¹ * (1 + u₂)⁻¹) *
    z ^ ((3 : ℝ) / 2) * √(1 + u₂)

private def u1Kernel (x u₁ : ℝ) : ℝ :=
  exp (-x * √(1 + u₁ ^ 2)) *
    ((3 + x ^ 2 * (1 + u₁ ^ 2) + 3 * x * √(1 + u₁ ^ 2)) / √((1 + u₁ ^ 2) ^ 5))

private lemma integrableOn_u1Kernel {x : ℝ} (hx : 0 < x) :
    IntegrableOn (u1Kernel x) (Ioi 0) := by
  have hatan : IntegrableOn (fun u : ℝ ↦ (3 + x ^ 2 + 3 * x) * (1 + u ^ 2)⁻¹) (Ioi 0) := by
    have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt arctan ((1 + u ^ 2)⁻¹) u := fun u _ ↦ by
      simpa [one_div] using hasDerivAt_arctan u
    have htop : Tendsto arctan atTop (𝓝 (π / 2)) :=
      tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    exact (integrableOn_Ioi_deriv_of_nonneg continuous_arctan.continuousWithinAt hderiv
      (fun u _ ↦ by positivity) htop).const_mul (3 + x ^ 2 + 3 * x)
  have hcont : Continuous (u1Kernel x) := by
    refine Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop) fun u ↦ ?_)
    positivity
  refine hatan.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  have hu_pos : 0 ≤ u1Kernel x u := by dsimp [u1Kernel]; positivity
  rw [norm_eq_abs, abs_of_nonneg hu_pos]
  dsimp only [u1Kernel]
  rw [sqrt_pow_eq (by positivity) 5]
  generalize hq_eq : √(1 + u ^ 2) = q
  have hq1 : 1 ≤ q := by
    rw [← hq_eq, le_sqrt zero_le_one (by positivity)]
    nlinarith
  have hq_pos : 0 < q := zero_lt_one.trans_le hq1
  have hq2 : 1 + u ^ 2 = q ^ 2 := by rw [← hq_eq, sq_sqrt (by positivity)]
  rw [hq2]
  have hexp : exp (-x * q) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have hnum : 3 + x ^ 2 * q ^ 2 + 3 * x * q ≤ (3 + x ^ 2 + 3 * x) * q ^ 3 := by
    have hq2_le : q ^ 2 ≤ q ^ 3 := by nlinarith
    have hq1_le : q ≤ q ^ 3 := by nlinarith
    have h1_le : 1 ≤ q ^ 3 := by nlinarith
    nlinarith [sq_nonneg x]
  calc exp (-x * q) * ((3 + x ^ 2 * q ^ 2 + 3 * x * q) / q ^ 5)
      ≤ 1 * (((3 + x ^ 2 + 3 * x) * q ^ 3) / q ^ 5) := by
        refine mul_le_mul hexp ?_ (by positivity) zero_le_one
        exact div_le_div_of_nonneg_right hnum (by positivity)
    _ = (3 + x ^ 2 + 3 * x) * (q ^ 2)⁻¹ := by
        field_simp [hq_pos.ne']

private lemma integrableOn_powerSubst_z {x u₁ u₂ : ℝ} (hx : 0 < x) (hu₂ : 0 < u₂) :
    IntegrableOn (powerSubstIntegrand x u₁ u₂) (Ioi 0) := by
  set c : ℝ := (x ^ 2 / 4) * (1 + u₁ ^ 2) * (1 + u₂)
  set d : ℝ := (1 + u₂)⁻¹
  have hc : 0 < c := by positivity
  have hd : 0 < d := by positivity
  refine IntegrableOn.congr_fun
    ((integrableOn_rpow_mul_exp_neg_add_inv (5 / 2) hc hd).mul_const √(1 + u₂))
    (fun z _ ↦ ?_) measurableSet_Ioi
  dsimp only [powerSubstIntegrand]
  rw [show -(1 / 4) * z * x ^ 2 * (1 + u₁ ^ 2) * (1 + u₂) = -c * z by dsimp [c]; ring,
    show -z⁻¹ * (1 + u₂)⁻¹ = -d * z⁻¹ by dsimp [d]; ring,
    show (5 : ℝ) / 2 - 1 = 3 / 2 by ring]
  ring

private lemma integral_powerSubst_z {x u₁ u₂ : ℝ} (hx : 0 < x) (hu₂ : 0 < u₂) :
    ∫ z in Ioi (0 : ℝ), powerSubstIntegrand x u₁ u₂ z =
      ((1 + u₂) ^ 2)⁻¹ * ((8 * √π / x ^ 5) * u1Kernel x u₁) := by
  set c : ℝ := (x ^ 2 / 4) * (1 + u₁ ^ 2) * (1 + u₂)
  set d : ℝ := (1 + u₂)⁻¹
  have hc : 0 < c := by positivity
  have hd : 0 < d := by positivity
  have h1u2 : 0 < 1 + u₂ := by linarith
  have hcongr : (∫ z in Ioi (0 : ℝ), powerSubstIntegrand x u₁ u₂ z) =
      (∫ z in Ioi (0 : ℝ), z ^ ((5 : ℝ) / 2 - 1) * (exp (-c * z) * exp (-d * z⁻¹))) *
        √(1 + u₂) := by
    rw [← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    dsimp only [powerSubstIntegrand]
    rw [show -(1 / 4) * z * x ^ 2 * (1 + u₁ ^ 2) * (1 + u₂) = -c * z by dsimp [c]; ring,
      show -z⁻¹ * (1 + u₂)⁻¹ = -d * z⁻¹ by dsimp [d]; ring,
      show (5 : ℝ) / 2 - 1 = 3 / 2 by ring]
    ring
  rw [hcongr, integral_rpow_mul_exp_neg_add_inv (5 / 2) hc hd]
  dsimp only [u1Kernel]
  rw [sqrt_pow_eq (by positivity) 5]
  generalize hq_eq : √(1 + u₁ ^ 2) = q
  have hq : 0 < q := by rw [← hq_eq]; exact sqrt_pos.mpr (by positivity)
  have hq2 : 1 + u₁ ^ 2 = q ^ 2 := by rw [← hq_eq, sq_sqrt (by positivity)]
  set y₁ : ℝ := x * q
  have hy₁ : 0 < y₁ := mul_pos hx hq
  have hcd : 2 * √(c * d) = y₁ := by
    have h1 : c * d = (y₁ / 2) ^ 2 := by
      dsimp [c, d, y₁]
      rw [div_pow, mul_pow, hq2]
      field_simp [h1u2.ne']
      ring
    rw [h1, sqrt_sq (by positivity)]
    ring
  have hdc : √(d / c) = 2 / (y₁ * (1 + u₂)) := by
    have h1 : d / c = (2 / (y₁ * (1 + u₂))) ^ 2 := by
      dsimp [c, d, y₁]
      rw [div_pow, mul_pow, mul_pow, hq2]
      field_simp [hx.ne', h1u2.ne']
      ring
    rw [h1, sqrt_sq (by positivity)]
  have hrpow : (2 / (y₁ * (1 + u₂))) ^ ((5 : ℝ) / 2) * √(1 + u₂) =
      ((1 + u₂) ^ 2)⁻¹ * ((2 / y₁) ^ 2 * √(2 / y₁)) := by
    have hp : 0 < 2 / (y₁ * (1 + u₂)) := by positivity
    rw [show (5 : ℝ) / 2 = ((2 : ℕ) : ℝ) + 1 / 2 by norm_num, rpow_add hp, rpow_natCast,
      ← sqrt_eq_rpow, mul_assoc _ (√(2 / (y₁ * (1 + u₂)))) (√(1 + u₂)), ← sqrt_mul hp.le,
      show 2 / (y₁ * (1 + u₂)) * (1 + u₂) = 2 / y₁ by field_simp [h1u2.ne']]
    field_simp [hy₁.ne', h1u2.ne']
  have hsqrt_prod : √(2 / y₁) * √(π / (2 * y₁)) = √π / y₁ := by
    rw [← sqrt_mul (by positivity),
      show (2 / y₁) * (π / (2 * y₁)) = π / y₁ ^ 2 by field_simp [hy₁.ne'],
      sqrt_div pi_pos.le, sqrt_sq hy₁.le]
  rw [hcd, hdc, besselK_five_halves hy₁, hq2]
  calc 2 * (2 / (y₁ * (1 + u₂))) ^ ((5 : ℝ) / 2) *
        (√(π / (2 * y₁)) * exp (-y₁) * (1 + 3 / y₁ + 3 / y₁ ^ 2)) * √(1 + u₂)
      = 2 * ((2 / (y₁ * (1 + u₂))) ^ ((5 : ℝ) / 2) * √(1 + u₂)) *
          (√(π / (2 * y₁)) * exp (-y₁) * (1 + 3 / y₁ + 3 / y₁ ^ 2)) := by ring
    _ = 2 * (((1 + u₂) ^ 2)⁻¹ * ((2 / y₁) ^ 2 * √(2 / y₁))) *
          (√(π / (2 * y₁)) * exp (-y₁) * (1 + 3 / y₁ + 3 / y₁ ^ 2)) := by rw [hrpow]
    _ = 2 * ((1 + u₂) ^ 2)⁻¹ * (2 / y₁) ^ 2 * (√(2 / y₁) * √(π / (2 * y₁))) *
          exp (-y₁) * (1 + 3 / y₁ + 3 / y₁ ^ 2) := by ring
    _ = 2 * ((1 + u₂) ^ 2)⁻¹ * (2 / y₁) ^ 2 * (√π / y₁) *
          exp (-y₁) * (1 + 3 / y₁ + 3 / y₁ ^ 2) := by rw [hsqrt_prod]
    _ = ((1 + u₂) ^ 2)⁻¹ *
          ((8 * √π / x ^ 5) *
            (exp (-x * q) * ((3 + x ^ 2 * q ^ 2 + 3 * x * q) / q ^ 5))) := by
        dsimp only [y₁]
        rw [show -(x * q) = -x * q by ring]
        field_simp [hx.ne', hq.ne']
        ring

private lemma integrable_powerSubst_prod {x : ℝ} (hx : 0 < x) :
    Integrable (fun p : ℝ × ℝ × ℝ ↦ powerSubstIntegrand x p.1 p.2.1 p.2.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ × ℝ ↦ powerSubstIntegrand x p.1 p.2.1 p.2.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))) := by
    rw [Measure.prod_restrict, Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable ?_
      (measurableSet_Ioi.prod (measurableSet_Ioi.prod measurableSet_Ioi))
    rintro ⟨u₁, u₂, z⟩ ⟨_, hu₂, hz⟩
    rw [mem_Ioi] at hu₂ hz
    dsimp only [powerSubstIntegrand]
    have h1 : ContinuousAt
        (fun p : ℝ × ℝ × ℝ ↦
          exp (-(1 / 4) * p.2.2 * x ^ 2 * (1 + p.1 ^ 2) * (1 + p.2.1)))
        (u₁, u₂, z) := by fun_prop
    have h2 : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ exp (-p.2.2⁻¹ * (1 + p.2.1)⁻¹)) (u₁, u₂, z) := by
      have hpz : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (u₁, u₂, z) := by fun_prop
      have hpu : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ 1 + p.2.1) (u₁, u₂, z) := by fun_prop
      exact continuous_exp.continuousAt.comp
        ((hpz.inv₀ hz.ne').neg.mul (hpu.inv₀ (by linarith)))
    have h3 : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2 ^ ((3 : ℝ) / 2)) (u₁, u₂, z) :=
      ContinuousAt.rpow (by fun_prop) continuousAt_const (Or.inl hz.ne')
    have h4 : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ √(1 + p.2.1)) (u₁, u₂, z) := by fun_prop
    exact (((h1.mul h2).mul h3).mul h4).continuousWithinAt
  have hinner : ∀ u₁ : ℝ,
      Integrable (fun q : ℝ × ℝ ↦ powerSubstIntegrand x u₁ q.1 q.2)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    intro u₁
    have hm2 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ powerSubstIntegrand x u₁ q.1 q.2)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      rw [Measure.prod_restrict]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
      rintro ⟨u₂, z⟩ ⟨hu₂, hz⟩
      rw [mem_Ioi] at hu₂ hz
      dsimp only [powerSubstIntegrand]
      have h1 : ContinuousAt
          (fun q : ℝ × ℝ ↦ exp (-(1 / 4) * q.2 * x ^ 2 * (1 + u₁ ^ 2) * (1 + q.1))) (u₂, z) := by
        fun_prop
      have h2 : ContinuousAt (fun q : ℝ × ℝ ↦ exp (-q.2⁻¹ * (1 + q.1)⁻¹)) (u₂, z) := by
        have hqz : ContinuousAt (fun q : ℝ × ℝ ↦ q.2) (u₂, z) := by fun_prop
        have hqu : ContinuousAt (fun q : ℝ × ℝ ↦ 1 + q.1) (u₂, z) := by fun_prop
        exact continuous_exp.continuousAt.comp
          ((hqz.inv₀ hz.ne').neg.mul (hqu.inv₀ (by linarith)))
      have h3 : ContinuousAt (fun q : ℝ × ℝ ↦ q.2 ^ ((3 : ℝ) / 2)) (u₂, z) :=
        ContinuousAt.rpow continuousAt_snd continuousAt_const (Or.inl hz.ne')
      have h4 : ContinuousAt (fun q : ℝ × ℝ ↦ √(1 + q.1)) (u₂, z) := by fun_prop
      exact (((h1.mul h2).mul h3).mul h4).continuousWithinAt
    rw [integrable_prod_iff hm2]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u₂ (hu₂ : 0 < u₂)
      exact integrableOn_powerSubst_z hx hu₂
    · refine IntegrableOn.congr_fun
        (integrableOn_inv_one_add_sq_Ioi.mul_const ((8 * √π / x ^ 5) * u1Kernel x u₁))
        (fun u₂ (hu₂ : 0 < u₂) ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [← integral_powerSubst_z hx hu₂]
      refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
      dsimp only [powerSubstIntegrand]
      exact (norm_of_nonneg (by positivity)).symm
  rw [integrable_prod_iff hm]
  refine ⟨Eventually.of_forall hinner, ?_⟩
  refine IntegrableOn.congr_fun
    ((integrableOn_u1Kernel hx).const_mul (8 * √π / x ^ 5))
    (fun u₁ _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [integral_prod _ ((hinner u₁).norm)]
  have hstep : (∫ u₂ in Ioi (0 : ℝ), ∫ z in Ioi (0 : ℝ), ‖powerSubstIntegrand x u₁ u₂ z‖) =
      ∫ u₂ in Ioi (0 : ℝ), ((1 + u₂) ^ 2)⁻¹ * ((8 * √π / x ^ 5) * u1Kernel x u₁) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u₂ (hu₂ : 0 < u₂) ↦ ?_
    rw [← integral_powerSubst_z hx hu₂]
    refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    dsimp only [powerSubstIntegrand]
    exact norm_of_nonneg (by positivity)
  rw [hstep, integral_mul_const, integral_inv_one_add_sq_Ioi, one_mul]

private lemma triple_integral_swap_outer {K : ℝ × ℝ × ℝ → ℝ}
    (hK : Integrable K ((volume.restrict (Ioi (0 : ℝ))).prod
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))))) :
    (∫ a in Ioi (0 : ℝ), ∫ b in Ioi (0 : ℝ), ∫ c in Ioi (0 : ℝ), K (a, b, c)) =
      ∫ c in Ioi (0 : ℝ), ∫ b in Ioi (0 : ℝ), ∫ a in Ioi (0 : ℝ), K (a, b, c) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hlhs : (∫ a in Ioi (0 : ℝ), ∫ b in Ioi (0 : ℝ), ∫ c in Ioi (0 : ℝ), K (a, b, c)) =
      ∫ a in Ioi (0 : ℝ), ∫ bc, K (a, bc) ∂(μ.prod μ) := by
    refine integral_congr_ae ?_
    filter_upwards [hK.prod_right_ae] with a ha
    exact (integral_prod (fun bc ↦ K (a, bc)) ha).symm
  have hswap1 := integral_integral_swap (f := fun a (bc : ℝ × ℝ) ↦ K (a, bc)) hK
  have hL : Integrable (fun bc : ℝ × ℝ ↦ ∫ a in Ioi (0 : ℝ), K (a, bc)) (μ.prod μ) :=
    hK.integral_prod_right
  have hrhs1 := integral_prod (fun bc : ℝ × ℝ ↦ ∫ a in Ioi (0 : ℝ), K (a, bc)) hL
  have hswap2 := integral_integral_swap
    (f := fun b c : ℝ ↦ ∫ a in Ioi (0 : ℝ), K (a, b, c)) hL
  exact hlhs.trans (hswap1.trans (hrhs1.trans hswap2))

/-- Multivariate power substitution representation (`w = √(y + z) * u₁`, `y = z * u₂`):
for `0 < x`, `bickleyTripleIntegral x` equals the iterated integral over `(u₁, u₂, z) ∈ (0, ∞)^3`
of `exp (-(1/4) * z * x^2 * (1 + u₁^2) * (1 + u₂)) * exp (-z⁻¹ * (1 + u₂)⁻¹) * z^(3/2) *
√(1 + u₂)`. -/
theorem bickleyTripleIntegral_eq_power_subst {x : ℝ} (hx : 0 < x) :
    bickleyTripleIntegral x =
      ∫ u₁ in Ioi (0 : ℝ), ∫ u₂ in Ioi (0 : ℝ), ∫ z in Ioi (0 : ℝ),
        exp (-(1 / 4) * z * x ^ 2 * (1 + u₁ ^ 2) * (1 + u₂)) * exp (-z⁻¹ * (1 + u₂)⁻¹) *
          z ^ ((3 : ℝ) / 2) * √(1 + u₂) := by
  let F0 : ℝ × ℝ × ℝ → ℝ := fun p ↦
    exp (-(x ^ 2 / 4) * (p.1 ^ 2 + p.2.1 + p.2.2)) * exp (-(p.2.1 + p.2.2)⁻¹)
  have hstep1 : bickleyTripleIntegral x =
      ∫ z in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), ∫ w in Ioi (0 : ℝ), F0 (w, y, z) := by
    rw [bickleyTripleIntegral_def]
    exact triple_integral_swap_outer (integrable_bickleyTripleIntegrand hx)
  have hstep2 : (∫ z in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), ∫ w in Ioi (0 : ℝ), F0 (w, y, z)) =
      ∫ z in Ioi (0 : ℝ), ∫ u₂ in Ioi (0 : ℝ), ∫ u₁ in Ioi (0 : ℝ),
        powerSubstIntegrand x u₁ u₂ z := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    have hy : (∫ y in Ioi (0 : ℝ), ∫ w in Ioi (0 : ℝ), F0 (w, y, z)) =
        ∫ y in Ioi (0 : ℝ), √(y + z) * ∫ u₁ in Ioi (0 : ℝ),
          exp (-(x ^ 2 / 4) * ((y + z) * (1 + u₁ ^ 2))) * exp (-(y + z)⁻¹) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy_pos : 0 < y) ↦ ?_
      have hs : 0 < √(y + z) := sqrt_pos.mpr (add_pos hy_pos hz)
      have hm := integral_comp_mul_left_Ioi (fun w ↦ F0 (w, y, z)) 0 hs
      rw [mul_zero, smul_eq_mul] at hm
      have hcongr_w : (∫ u₁ in Ioi (0 : ℝ), F0 (√(y + z) * u₁, y, z)) =
          ∫ u₁ in Ioi (0 : ℝ),
            exp (-(x ^ 2 / 4) * ((y + z) * (1 + u₁ ^ 2))) * exp (-(y + z)⁻¹) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u₁ _ ↦ ?_
        dsimp only [F0]
        rw [mul_pow, sq_sqrt (add_pos hy_pos hz).le]
        congr 2
        ring
      rw [← hcongr_w, hm, mul_inv_cancel_left₀ hs.ne']
    rw [hy]
    let H : ℝ → ℝ := fun y ↦ √(y + z) * ∫ u₁ in Ioi (0 : ℝ),
      exp (-(x ^ 2 / 4) * ((y + z) * (1 + u₁ ^ 2))) * exp (-(y + z)⁻¹)
    have hmu2 := integral_comp_mul_left_Ioi H 0 hz
    rw [mul_zero, smul_eq_mul] at hmu2
    have hzu2 : ∫ y in Ioi (0 : ℝ), H y = ∫ u₂ in Ioi (0 : ℝ), z * H (z * u₂) := by
      rw [integral_const_mul, hmu2, mul_inv_cancel_left₀ hz.ne']
    change ∫ y in Ioi (0 : ℝ), H y = _
    rw [hzu2]
    refine setIntegral_congr_fun measurableSet_Ioi fun u₂ (hu₂ : 0 < u₂) ↦ ?_
    dsimp only [H]
    rw [← mul_assoc, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u₁ _ ↦ ?_
    dsimp only [powerSubstIntegrand]
    have hzy : z * √(z * u₂ + z) = z ^ ((3 : ℝ) / 2) * √(1 + u₂) := by
      rw [show z * u₂ + z = z * (1 + u₂) by ring, sqrt_mul hz.le, ← mul_assoc, sqrt_eq_rpow]
      have hpow : z * z ^ (1 / 2 : ℝ) = z ^ ((3 : ℝ) / 2) := by
        conv_rhs => rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, rpow_add hz, rpow_one]
      rw [hpow]
    have hinv : -(z * u₂ + z)⁻¹ = -z⁻¹ * (1 + u₂)⁻¹ := by
      rw [show z * u₂ + z = z * (1 + u₂) by ring, mul_inv]
      ring
    have hexp1 : -(x ^ 2 / 4) * ((z * u₂ + z) * (1 + u₁ ^ 2)) =
        -(1 / 4) * z * x ^ 2 * (1 + u₁ ^ 2) * (1 + u₂) := by ring
    rw [hexp1, hinv]
    linear_combination
      exp (-(1 / 4) * z * x ^ 2 * (1 + u₁ ^ 2) * (1 + u₂)) * exp (-z⁻¹ * (1 + u₂)⁻¹) * hzy
  have hstep3 := (triple_integral_swap_outer (integrable_powerSubst_prod hx)).symm
  rw [hstep1, hstep2, hstep3]
  rfl

/-- Single-variable `u₁` integral reduction after integrating out `z` and `u₂`: for `0 < x`,
`bickleyTripleIntegral x = (8 * √π / x^5) * ∫ u₁ in Ioi 0, exp (-x * √(1 + u₁^2)) *
((3 + x^2 * (1 + u₁^2) + 3 * x * √(1 + u₁^2)) / √((1 + u₁^2)^5))`. -/
theorem bickleyTripleIntegral_eq_u1_integral {x : ℝ} (hx : 0 < x) :
    bickleyTripleIntegral x =
      8 * √π / x ^ 5 * ∫ u₁ in Ioi (0 : ℝ),
        exp (-x * √(1 + u₁ ^ 2)) *
          ((3 + x ^ 2 * (1 + u₁ ^ 2) + 3 * x * √(1 + u₁ ^ 2)) / √((1 + u₁ ^ 2) ^ 5)) := by
  rw [bickleyTripleIntegral_eq_power_subst hx, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u₁ _ ↦ ?_
  have hinner : (∫ u₂ in Ioi (0 : ℝ), ∫ z in Ioi (0 : ℝ), powerSubstIntegrand x u₁ u₂ z) =
      ∫ u₂ in Ioi (0 : ℝ), ((1 + u₂) ^ 2)⁻¹ * ((8 * √π / x ^ 5) * u1Kernel x u₁) :=
    setIntegral_congr_fun measurableSet_Ioi fun u₂ (hu₂ : 0 < u₂) ↦ integral_powerSubst_z hx hu₂
  change (∫ u₂ in Ioi (0 : ℝ), ∫ z in Ioi (0 : ℝ), powerSubstIntegrand x u₁ u₂ z) =
    (8 * √π / x ^ 5) * u1Kernel x u₁
  rw [hinner, integral_mul_const, integral_inv_one_add_sq_Ioi, one_mul]

/-! ### Trigonometric substitution `u₁ = tan θ` and linear identity for `Ki_2, Ki_3, Ki_4` -/

private lemma image_arctan_Ioi : arctan '' Ioi (0 : ℝ) = Ioo 0 (π / 2) := by
  ext θ
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨by rw [← arctan_zero]; exact arctan_strictMono hu, arctan_lt_pi_div_two u⟩
  · rintro ⟨hθ0, hθpi⟩
    exact ⟨tan θ, tan_pos_of_pos_of_lt_pi_div_two hθ0 hθpi,
      arctan_tan (by linarith [pi_pos]) hθpi⟩

/-- Trigonometric set-integral representation via `u₁ = tan θ` on `(0, π / 2)`: for `0 < x`,
`bickleyTripleIntegral x = (8 * √π / x^5) * ∫ θ in Ioo 0 (π / 2),
exp (-x / cos θ) * (x^2 * cos θ + 3 * x * cos θ^2 + 3 * cos θ^3)`. -/
theorem bickleyTripleIntegral_eq_trig_integral {x : ℝ} (hx : 0 < x) :
    bickleyTripleIntegral x =
      8 * √π / x ^ 5 * ∫ θ in Ioo 0 (π / 2),
        exp (-x / cos θ) * (x ^ 2 * cos θ + 3 * x * cos θ ^ 2 + 3 * cos θ ^ 3) := by
  rw [bickleyTripleIntegral_eq_u1_integral hx]
  congr 1
  rw [← image_arctan_Ioi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ (hasDerivAt_arctan u).hasDerivWithinAt) arctan_strictMono.injective.injOn]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [smul_eq_mul, abs_of_pos (by positivity : 0 < 1 / (1 + u ^ 2)), cos_arctan,
    sqrt_pow_eq (by positivity) 5]
  generalize hq_eq : √(1 + u ^ 2) = q
  have hq : 0 < q := by rw [← hq_eq]; exact sqrt_pos.mpr (by positivity)
  have hq2 : 1 + u ^ 2 = q ^ 2 := by rw [← hq_eq, sq_sqrt (by positivity)]
  rw [hq2, show -x / (1 / q) = -x * q by field_simp [hq.ne']]
  field_simp [hq.ne']
  ring

/-- Trigonometric interval-integral representation on `0..(π / 2)`: for `0 < x`,
`bickleyTripleIntegral x = (8 * √π / x^5) * ∫ θ in 0..(π / 2),
exp (-x / cos θ) * (x^2 * cos θ + 3 * x * cos θ^2 + 3 * cos θ^3)`. -/
theorem bickleyTripleIntegral_eq_intervalIntegral_trig {x : ℝ} (hx : 0 < x) :
    bickleyTripleIntegral x =
      8 * √π / x ^ 5 * ∫ θ in 0..(π / 2),
        exp (-x / cos θ) * (x ^ 2 * cos θ + 3 * x * cos θ ^ 2 + 3 * cos θ ^ 3) := by
  rw [bickleyTripleIntegral_eq_trig_integral hx, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity)]

private lemma integrableOn_trig_bickley_succ (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun θ : ℝ ↦ exp (-x / cos θ) * (cos θ) ^ n) (Ioo 0 (π / 2)) := by
  have hcont : ContinuousOn (fun θ : ℝ ↦ exp (-x / cos θ) * (cos θ) ^ n) (Ioo 0 (π / 2)) := by
    intro θ ⟨_, hθpi⟩
    have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθpi⟩
    exact ((continuous_exp.continuousAt.comp
      (continuousAt_const.div continuous_cos.continuousAt hc.ne')).mul
      (continuous_cos.continuousAt.pow n)).continuousWithinAt
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ ⟨_, hθpi⟩
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθpi⟩
  rw [norm_eq_abs, abs_of_pos (mul_pos (exp_pos _) (pow_pos hc n))]
  have hexp : exp (-x / cos θ) ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) hc.le)
  have hpow : (cos θ) ^ n ≤ 1 := pow_le_one₀ hc.le (cos_le_one θ)
  nlinarith [pow_pos hc n]

/-- **Ruffa–Toni linear identity for `Ki_2`, `Ki_3`, and `Ki_4`**: for all `0 < x`,
`x^2 * Ki_2(x) + 3 * x * Ki_3(x) + 3 * Ki_4(x) = x^2 * K_2(x)`. -/
theorem sq_mul_bickleyNaylor_two_add {x : ℝ} (hx : 0 < x) :
    x ^ 2 * bickleyNaylor 2 x + 3 * x * bickleyNaylor 3 x + 3 * bickleyNaylor 4 x =
      x ^ 2 * besselK 2 x := by
  have hi1 : IntegrableOn (fun θ : ℝ ↦ x ^ 2 * (exp (-x / cos θ) * cos θ ^ 1)) (Ioo 0 (π / 2)) :=
    (integrableOn_trig_bickley_succ 1 hx.le).const_mul (x ^ 2)
  have hi2 : IntegrableOn (fun θ : ℝ ↦ 3 * x * (exp (-x / cos θ) * cos θ ^ 2)) (Ioo 0 (π / 2)) :=
    (integrableOn_trig_bickley_succ 2 hx.le).const_mul (3 * x)
  have hi12 : IntegrableOn
      (fun θ : ℝ ↦
        x ^ 2 * (exp (-x / cos θ) * cos θ ^ 1) + 3 * x * (exp (-x / cos θ) * cos θ ^ 2))
      (Ioo 0 (π / 2)) := hi1.add hi2
  have hi3 : IntegrableOn (fun θ : ℝ ↦ 3 * (exp (-x / cos θ) * cos θ ^ 3)) (Ioo 0 (π / 2)) :=
    (integrableOn_trig_bickley_succ 3 hx.le).const_mul 3
  have htrig : (∫ θ in Ioo 0 (π / 2),
        exp (-x / cos θ) * (x ^ 2 * cos θ + 3 * x * cos θ ^ 2 + 3 * cos θ ^ 3)) =
      x ^ 2 * bickleyNaylor 2 x + 3 * x * bickleyNaylor 3 x + 3 * bickleyNaylor 4 x := by
    have hcongr : (∫ θ in Ioo 0 (π / 2),
          exp (-x / cos θ) * (x ^ 2 * cos θ + 3 * x * cos θ ^ 2 + 3 * cos θ ^ 3)) =
        ∫ θ in Ioo 0 (π / 2),
          (x ^ 2 * (exp (-x / cos θ) * cos θ ^ 1) +
            3 * x * (exp (-x / cos θ) * cos θ ^ 2)) +
            3 * (exp (-x / cos θ) * cos θ ^ 3) :=
      setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by ring
    rw [hcongr, integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      ← bickleyNaylor_succ_eq_trig_integral 1 hx.le,
      ← bickleyNaylor_succ_eq_trig_integral 2 hx.le,
      ← bickleyNaylor_succ_eq_trig_integral 3 hx.le]
  have heq := (bickleyTripleIntegral_eq_trig_integral hx).symm.trans
    (bickleyTripleIntegral_eq_besselK_two hx)
  rw [htrig] at heq
  have hpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  field_simp [hx.ne', hpi] at heq
  linarith

end Papers.arxiv_2606_26415

end
