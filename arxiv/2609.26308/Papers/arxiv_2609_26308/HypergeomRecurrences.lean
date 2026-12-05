module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Payman Eskandari, "On two families of
   period integrals related to Catalan's constant", arXiv:2609.26308,
   https://arxiv.org/abs/2609.26308v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26308.DefsGamma

import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Recurrences for the Hypergeometric Period Integral Family

This module establishes the Pascal recurrence, the two general 3-parameter pole-reduction
recurrences, their specializations to the 2-parameter planes $J_\varepsilon(m, n)$ and their
renormalized counterparts $\widehat{J}_\varepsilon(m, n) = A_\varepsilon(m, n) J_\varepsilon(m, n)$,
and the non-homogeneous boundary recurrences at $m = 0$ and $m = 1$ with Beta-function forcing
terms.

## Main declarations

* `Papers.arxiv_2609_26308.hypergeomIntegral_pascal`: the 2-dimensional Pascal recurrence
  $J(s, m, n) = J(s + 1, m, n) + J(s, m + 1, n)$ for $m \ge 0,\; n \ge 0,\; s + n \ge 0$.
* `Papers.arxiv_2609_26308.hypergeomIntegral_pole_reduction_first`,
  `Papers.arxiv_2609_26308.hypergeomIntegral_pole_reduction_second`: the general 3-parameter
  pole-reduction recurrences for $J(s, m, n)$ when $m \ge 1,\; n \ge 0,\; s + n \ge 0$.
* `Papers.arxiv_2609_26308.hypergeomPlaneIntegral_special_first`,
  `Papers.arxiv_2609_26308.hypergeomPlaneIntegral_special_second`: specialization of the
  pole-reduction recurrences to $J_\varepsilon(m, n)$ for $1 \le m \le 2n$.
* `Papers.arxiv_2609_26308.renormHypergeomIntegral_pole_reduction_first`,
  `Papers.arxiv_2609_26308.renormHypergeomIntegral_pole_reduction_second`: the matching
  homogeneous pole-reduction recurrences for $\widehat{J}_\varepsilon(m, n)$ when $1 \le m \le 2n$.
* `Papers.arxiv_2609_26308.hypergeomIntegral_base_boundary_eq`,
  `Papers.arxiv_2609_26308.renormHypergeomIntegral_zero_one_eq`: the non-homogeneous boundary
  relation at $m = 0,\; s = n$ and its renormalized form expressing $\widehat{J}_0(1, n)$ in
  terms of $\widehat{J}_0(0, n)$, $\widehat{J}_1(0, n + 1)$, and $B(2n + 2, 2n + 2)$.

## Source correspondence

* `main-v1.tex`: Section 4 and Sections 5.2–5.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_26308

open MeasureTheory Set

/-! ### Pascal relation -/

/-- For integers $s, m, n$ with $m \ge 0$, $n \ge 0$, and $s + n \ge 0$, the hypergeometric period
integrals satisfy the Pascal relation $J(s, m, n) = J(s + 1, m, n) + J(s, m + 1, n)$. -/
theorem hypergeomIntegral_pascal {s m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hsn : 0 ≤ s + n) :
    hypergeomIntegral s m n = hypergeomIntegral (s + 1) m n + hypergeomIntegral s (m + 1) n := by
  have hint1 : IntegrableOn (hypergeomIntegrand (s + 1) m n) unitSquare :=
    (integrableOn_hypergeomIntegrand_iff (s + 1) m n).2 ⟨hm, hn, by omega⟩
  have hint2 : IntegrableOn (hypergeomIntegrand s (m + 1) n) unitSquare :=
    (integrableOn_hypergeomIntegrand_iff s (m + 1) n).2 ⟨by omega, hn, hsn⟩
  rw [hypergeomIntegral_def, hypergeomIntegral_def, hypergeomIntegral_def,
    ← integral_add hint1 hint2,
    setIntegral_congr_set unitSquareInterior_ae_eq_unitSquare.symm,
    setIntegral_congr_set unitSquareInterior_ae_eq_unitSquare.symm]
  refine setIntegral_congr_fun measurableSet_unitSquareInterior fun q hq ↦ ?_
  rw [unitSquareInterior_def] at hq
  have hxy_ne : q.1 * q.2 ≠ 0 := (mul_pos hq.1.1 hq.2.1).ne'
  have h1xy_ne : 1 - q.1 * q.2 ≠ 0 := (by nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2] :
    0 < 1 - q.1 * q.2).ne'
  rw [hypergeomIntegrand_def, hypergeomIntegrand_def, hypergeomIntegrand_def,
    zpow_add_one₀ h1xy_ne, zpow_add_one₀ hxy_ne]
  ring

/-! ### Fubini + 1D fundamental theorem of calculus on `[0, 1]^2` -/

private lemma setIntegral_linear_comb_three {f₁ f₂ f₃ : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (c₁ c₂ c₃ : ℝ) (hf₁ : IntegrableOn f₁ s) (hf₂ : IntegrableOn f₂ s) (hf₃ : IntegrableOn f₃ s) :
    ∫ q in s, (c₁ * f₁ q + c₂ * f₂ q + c₃ * f₃ q) =
      c₁ * (∫ q in s, f₁ q) + c₂ * (∫ q in s, f₂ q) + c₃ * (∫ q in s, f₃ q) := by
  have h1 : IntegrableOn (fun q ↦ c₁ * f₁ q) s := hf₁.const_mul c₁
  have h2 : IntegrableOn (fun q ↦ c₂ * f₂ q) s := hf₂.const_mul c₂
  have h3 : IntegrableOn (fun q ↦ c₃ * f₃ q) s := hf₃.const_mul c₃
  have h12 : IntegrableOn (fun q ↦ c₁ * f₁ q + c₂ * f₂ q) s := h1.add h2
  rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_const_mul]

private lemma setIntegral_linear_comb_four {f₁ f₂ f₃ f₄ : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (c₁ c₂ c₃ c₄ : ℝ) (hf₁ : IntegrableOn f₁ s) (hf₂ : IntegrableOn f₂ s)
    (hf₃ : IntegrableOn f₃ s) (hf₄ : IntegrableOn f₄ s) :
    ∫ q in s, (c₁ * f₁ q + c₂ * f₂ q + c₃ * f₃ q + c₄ * f₄ q) =
      c₁ * (∫ q in s, f₁ q) + c₂ * (∫ q in s, f₂ q) +
        c₃ * (∫ q in s, f₃ q) + c₄ * (∫ q in s, f₄ q) := by
  have h123 : IntegrableOn (fun q ↦ c₁ * f₁ q + c₂ * f₂ q + c₃ * f₃ q) s :=
    ((hf₁.const_mul c₁).add (hf₂.const_mul c₂)).add (hf₃.const_mul c₃)
  have h4 : IntegrableOn (fun q ↦ c₄ * f₄ q) s := hf₄.const_mul c₄
  rw [integral_add h123 h4, setIntegral_linear_comb_three c₁ c₂ c₃ hf₁ hf₂ hf₃,
    integral_const_mul]

private lemma setIntegral_unitSquare_derivX_eq
    {U Ux : ℝ × ℝ → ℝ}
    (hUx : IntegrableOn Ux unitSquare)
    (hU_cont : ∀ y ∈ Set.Ioo (0 : ℝ) 1, ContinuousOn (fun x ↦ U (x, y)) (Set.Icc 0 1))
    (hU_deriv : ∀ q ∈ unitSquareInterior, HasDerivAt (fun x ↦ U (x, q.2)) (Ux q) q.1) :
    ∫ q in unitSquare, Ux q = ∫ y in Set.Ioo (0 : ℝ) 1, (U (1, y) - U (0, y)) := by
  have hUx' : Integrable Ux
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod, ← unitSquareInterior_def,
      ← IntegrableOn, IntegrableOn, Measure.restrict_congr_set unitSquareInterior_ae_eq_unitSquare]
  rw [setIntegral_congr_set unitSquareInterior_ae_eq_unitSquare.symm, unitSquareInterior_def,
    Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm Ux hUx']
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hUx'.prod_left_ae] with y hy hslice
  have hint_iv : IntervalIntegrable (fun x ↦ Ux (x, y)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hslice
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (hU_cont y hy)
    (fun x hx ↦ hU_deriv (x, y) ⟨hx, hy⟩) hint_iv

private lemma setIntegral_unitSquare_derivY_eq
    {V Vy : ℝ × ℝ → ℝ}
    (hVy : IntegrableOn Vy unitSquare)
    (hV_cont : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ContinuousOn (fun y ↦ V (x, y)) (Set.Icc 0 1))
    (hV_deriv : ∀ q ∈ unitSquareInterior, HasDerivAt (fun y ↦ V (q.1, y)) (Vy q) q.2) :
    ∫ q in unitSquare, Vy q = ∫ x in Set.Ioo (0 : ℝ) 1, (V (x, 1) - V (x, 0)) := by
  have hVy' : Integrable Vy
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod, ← unitSquareInterior_def,
      ← IntegrableOn, IntegrableOn, Measure.restrict_congr_set unitSquareInterior_ae_eq_unitSquare]
  rw [setIntegral_congr_set unitSquareInterior_ae_eq_unitSquare.symm, unitSquareInterior_def,
    Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod Vy hVy']
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hVy'.prod_right_ae] with x hx hslice
  have hint_iv : IntervalIntegrable (fun y ↦ Vy (x, y)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hslice
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (hV_cont x hx)
    (fun y hy ↦ hV_deriv (x, y) ⟨hx, hy⟩) hint_iv

private lemma setIntegral_unitSquare_add_deriv_eq
    {U V Ux Vy : ℝ × ℝ → ℝ}
    (hUx : IntegrableOn Ux unitSquare)
    (hVy : IntegrableOn Vy unitSquare)
    (hU_cont : ∀ y ∈ Set.Ioo (0 : ℝ) 1, ContinuousOn (fun x ↦ U (x, y)) (Set.Icc 0 1))
    (hU_deriv : ∀ q ∈ unitSquareInterior, HasDerivAt (fun x ↦ U (x, q.2)) (Ux q) q.1)
    (hV_cont : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ContinuousOn (fun y ↦ V (x, y)) (Set.Icc 0 1))
    (hV_deriv : ∀ q ∈ unitSquareInterior, HasDerivAt (fun y ↦ V (q.1, y)) (Vy q) q.2) :
    ∫ q in unitSquare, (Ux q + Vy q) =
      (∫ y in Set.Ioo (0 : ℝ) 1, (U (1, y) - U (0, y))) +
        ∫ x in Set.Ioo (0 : ℝ) 1, (V (x, 1) - V (x, 0)) := by
  rw [integral_add hUx hVy, setIntegral_unitSquare_derivX_eq hUx hU_cont hU_deriv,
    setIntegral_unitSquare_derivY_eq hVy hV_cont hV_deriv]

/-! ### Monomial hypergeometric kernels and their partial derivatives -/

private noncomputable def kernelTerm (α β γ δ ρ : ℝ) (q : ℝ × ℝ) : ℝ :=
  q.1 ^ α * q.2 ^ β * (1 - q.1) ^ γ * (1 - q.2) ^ δ / (1 - q.1 * q.2) ^ ρ

private noncomputable def kernelDerivX (α β γ δ ρ : ℝ) (q : ℝ × ℝ) : ℝ :=
  α * kernelTerm (α - 1) β γ δ ρ q - γ * kernelTerm α β (γ - 1) δ ρ q +
    ρ * kernelTerm α (β + 1) γ δ (ρ + 1) q

private noncomputable def kernelDerivY (α β γ δ ρ : ℝ) (q : ℝ × ℝ) : ℝ :=
  β * kernelTerm α (β - 1) γ δ ρ q - δ * kernelTerm α β γ (δ - 1) ρ q +
    ρ * kernelTerm (α + 1) β γ δ (ρ + 1) q

private lemma kernelTerm_swap (α β γ δ ρ : ℝ) (x y : ℝ) :
    kernelTerm α β γ δ ρ (x, y) = kernelTerm β α δ γ ρ (y, x) := by
  simp only [kernelTerm, mul_comm x y]
  ring

private lemma kernelDerivY_eq_kernelDerivX_swap (α β γ δ ρ : ℝ) (x y : ℝ) :
    kernelDerivY α β γ δ ρ (x, y) = kernelDerivX β α δ γ ρ (y, x) := by
  simp only [kernelDerivY, kernelDerivX, kernelTerm_swap _ _ _ _ _ x y]

private lemma continuousOn_kernelTerm_fst {α β γ δ ρ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousOn (fun x ↦ kernelTerm α β γ δ ρ (x, y)) (Set.Icc 0 1) := by
  have hx1 : ContinuousOn (fun x : ℝ ↦ x ^ α) (Set.Icc 0 1) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα
  have hc1 : ContinuousOn (fun _ : ℝ ↦ y ^ β) (Set.Icc 0 1) := continuousOn_const
  have hx2 : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ γ) (Set.Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hγ
  have hc2 : ContinuousOn (fun _ : ℝ ↦ (1 - y) ^ δ) (Set.Icc 0 1) := continuousOn_const
  have h1xy_pos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - x * y := fun x hx ↦ by
    nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hx3 : ContinuousOn (fun x : ℝ ↦ (1 - x * y) ^ ρ) (Set.Icc 0 1) :=
    (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).rpow_const
      fun x hx ↦ Or.inl (h1xy_pos x hx).ne'
  exact (((hx1.mul hc1).mul hx2).mul hc2).div hx3
    fun x hx ↦ (Real.rpow_pos_of_pos (h1xy_pos x hx) ρ).ne'

private lemma continuousOn_kernelTerm_snd {α β γ δ ρ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousOn (fun y ↦ kernelTerm α β γ δ ρ (x, y)) (Set.Icc 0 1) := by
  simpa only [kernelTerm_swap α β γ δ ρ x] using continuousOn_kernelTerm_fst hβ hδ hx

private lemma hasDerivAt_kernelTerm_fst (α β γ δ ρ : ℝ) {q : ℝ × ℝ}
    (hq : q ∈ unitSquareInterior) :
    HasDerivAt (fun x ↦ kernelTerm α β γ δ ρ (x, q.2)) (kernelDerivX α β γ δ ρ q) q.1 := by
  rw [unitSquareInterior_def] at hq
  rcases q with ⟨x, y⟩
  have hx0 : 0 < x := hq.1.1
  have h1x : 0 < 1 - x := sub_pos.2 hq.1.2
  have hy0 : 0 < y := hq.2.1
  have h1xy : 0 < 1 - x * y := by nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
  have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ α) (α * x ^ (α - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ γ) (-γ * (1 - x) ^ (γ - 1)) x := by
    have h := (Real.hasDerivAt_rpow_const (p := γ) (Or.inl h1x.ne')).comp x
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
    exact h.congr_deriv (by ring)
  have hd3 : HasDerivAt (fun t : ℝ ↦ (1 - t * y) ^ (-ρ)) (ρ * y * (1 - x * y) ^ (-ρ - 1)) x := by
    have h := (Real.hasDerivAt_rpow_const (p := -ρ) (Or.inl h1xy.ne')).comp x
      ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).mul_const y))
    exact h.congr_deriv (by ring)
  have hd12 : HasDerivAt (fun t : ℝ ↦ t ^ α * (1 - t) ^ γ)
      (α * x ^ (α - 1) * (1 - x) ^ γ + x ^ α * (-γ * (1 - x) ^ (γ - 1))) x :=
    hd1.mul hd2
  have hd123 : HasDerivAt (fun t : ℝ ↦ t ^ α * (1 - t) ^ γ * (1 - t * y) ^ (-ρ))
      ((α * x ^ (α - 1) * (1 - x) ^ γ + x ^ α * (-γ * (1 - x) ^ (γ - 1))) * (1 - x * y) ^ (-ρ) +
        (x ^ α * (1 - x) ^ γ) * (ρ * y * (1 - x * y) ^ (-ρ - 1))) x :=
    hd12.mul hd3
  have hcomb : HasDerivAt
      (fun t : ℝ ↦ (y ^ β * (1 - y) ^ δ) * (t ^ α * (1 - t) ^ γ * (1 - t * y) ^ (-ρ)))
      ((y ^ β * (1 - y) ^ δ) *
        (((α * x ^ (α - 1) * (1 - x) ^ γ + x ^ α * (-γ * (1 - x) ^ (γ - 1))) *
          (1 - x * y) ^ (-ρ)) +
          (x ^ α * (1 - x) ^ γ) * (ρ * y * (1 - x * y) ^ (-ρ - 1)))) x :=
    hd123.const_mul (y ^ β * (1 - y) ^ δ)
  have hev : (fun t : ℝ ↦ (y ^ β * (1 - y) ^ δ) * (t ^ α * (1 - t) ^ γ * (1 - t * y) ^ (-ρ)))
      =ᶠ[nhds x] fun t ↦ kernelTerm α β γ δ ρ (t, y) := by
    filter_upwards [Ioo_mem_nhds hq.1.1 hq.1.2] with t ht
    have h1ty : 0 < 1 - t * y := by nlinarith [ht.1, ht.2, hq.2.1, hq.2.2]
    simp only [kernelTerm, div_eq_mul_inv, ← Real.rpow_neg h1ty.le]
    ring
  refine (hcomb.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hy_add : y ^ (β + 1) = y ^ β * y := by rw [Real.rpow_add hy0, Real.rpow_one]
  have hρ_exp : -(ρ + 1) = -ρ - 1 := by ring
  simp only [kernelDerivX, kernelTerm, div_eq_mul_inv, ← Real.rpow_neg h1xy.le, hy_add, hρ_exp]
  ring

private lemma hasDerivAt_kernelTerm_snd (α β γ δ ρ : ℝ) {q : ℝ × ℝ}
    (hq : q ∈ unitSquareInterior) :
    HasDerivAt (fun y ↦ kernelTerm α β γ δ ρ (q.1, y)) (kernelDerivY α β γ δ ρ q) q.2 := by
  rw [unitSquareInterior_def] at hq
  rcases q with ⟨x, y⟩
  have hswap : (y, x) ∈ unitSquareInterior := by
    rw [unitSquareInterior_def]
    exact ⟨hq.2, hq.1⟩
  simpa only [kernelTerm_swap α β γ δ ρ x, kernelDerivY_eq_kernelDerivX_swap α β γ δ ρ x y] using
    hasDerivAt_kernelTerm_fst β α δ γ ρ hswap

private lemma integrableOn_kernelDerivX {α β γ δ ρ : ℝ}
    (hα : 0 < α) (hβ : -1 < β) (hγ : 0 < γ) (hδ : -1 < δ) (hγδ : -1 < γ + δ - ρ) :
    IntegrableOn (kernelDerivX α β γ δ ρ) unitSquare := by
  have h1 : IntegrableOn (kernelTerm (α - 1) β γ δ ρ) unitSquare :=
    integrableOn_rpow_unitSquare (by linarith) hβ (by linarith) hδ (by linarith)
  have h2 : IntegrableOn (kernelTerm α β (γ - 1) δ ρ) unitSquare :=
    integrableOn_rpow_unitSquare (by linarith) hβ (by linarith) hδ (by linarith)
  have h3 : IntegrableOn (kernelTerm α (β + 1) γ δ (ρ + 1)) unitSquare :=
    integrableOn_rpow_unitSquare (by linarith) (by linarith) (by linarith) hδ (by linarith)
  exact ((h1.const_mul α).sub (h2.const_mul γ)).add (h3.const_mul ρ)

private lemma integrableOn_kernelDerivY {α β γ δ ρ : ℝ}
    (hα : -1 < α) (hβ : 0 ≤ β) (hγ : -1 < γ) (hδ : 0 < δ) (hγδ : -1 < γ + δ - ρ) :
    IntegrableOn (kernelDerivY α β γ δ ρ) unitSquare := by
  have h1 : IntegrableOn (fun q ↦ β * kernelTerm α (β - 1) γ δ ρ q) unitSquare := by
    rcases eq_or_lt_of_le hβ with rfl | hβ_pos
    · simpa only [zero_mul] using integrableOn_zero
    · exact (integrableOn_rpow_unitSquare hα (by linarith) hγ (by linarith)
        (by linarith)).const_mul β
  have h2 : IntegrableOn (kernelTerm α β γ (δ - 1) ρ) unitSquare :=
    integrableOn_rpow_unitSquare hα (by linarith) hγ (by linarith) (by linarith)
  have h3 : IntegrableOn (kernelTerm (α + 1) β γ δ (ρ + 1)) unitSquare :=
    integrableOn_rpow_unitSquare (by linarith) (by linarith) hγ (by linarith) (by linarith)
  exact (h1.sub (h2.const_mul δ)).add (h3.const_mul ρ)

private lemma setIntegral_kernelDerivX_eq_zero {α β γ δ ρ : ℝ}
    (hα : 0 < α) (hβ : -1 < β) (hγ : 0 < γ) (hδ : -1 < δ) (hγδ : -1 < γ + δ - ρ) :
    ∫ q in unitSquare, kernelDerivX α β γ δ ρ q = 0 := by
  rw [setIntegral_unitSquare_derivX_eq (integrableOn_kernelDerivX hα hβ hγ hδ hγδ)
    (fun y hy ↦ continuousOn_kernelTerm_fst hα.le hγ.le hy)
    (fun q hq ↦ hasDerivAt_kernelTerm_fst α β γ δ ρ hq)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ ?_
  simp only [kernelTerm, sub_self, Real.zero_rpow hα.ne', Real.zero_rpow hγ.ne', zero_mul,
    mul_zero, zero_div]

private lemma setIntegral_kernelDerivY_eq_zero {α β γ δ ρ : ℝ}
    (hα : -1 < α) (hβ : 0 < β) (hγ : -1 < γ) (hδ : 0 < δ) (hγδ : -1 < γ + δ - ρ) :
    ∫ q in unitSquare, kernelDerivY α β γ δ ρ q = 0 := by
  rw [setIntegral_unitSquare_derivY_eq (integrableOn_kernelDerivY hα hβ.le hγ hδ hγδ)
    (fun x hx ↦ continuousOn_kernelTerm_snd hβ.le hδ.le hx)
    (fun q hq ↦ hasDerivAt_kernelTerm_snd α β γ δ ρ hq)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
  simp only [kernelTerm, sub_self, Real.zero_rpow hβ.ne', Real.zero_rpow hδ.ne', mul_zero,
    zero_mul, zero_div]

private lemma setIntegral_kernelDerivY_zero_eq_neg_beta {α γ δ ρ : ℝ}
    (hα : -1 < α) (hγ : -1 < γ) (hδ : 0 < δ) (hγδ : -1 < γ + δ - ρ) :
    ∫ q in unitSquare, kernelDerivY α 0 γ δ ρ q = -ProbabilityTheory.beta (α + 1) (γ + 1) := by
  rw [setIntegral_unitSquare_derivY_eq (integrableOn_kernelDerivY hα le_rfl hγ hδ hγδ)
    (fun x hx ↦ continuousOn_kernelTerm_snd le_rfl hδ.le hx)
    (fun q hq ↦ hasDerivAt_kernelTerm_snd α 0 γ δ ρ hq)]
  have hcongr : ∫ x in Set.Ioo (0 : ℝ) 1,
      (kernelTerm α 0 γ δ ρ (x, 1) - kernelTerm α 0 γ δ ρ (x, 0)) =
      -(∫ x in Set.Ioo (0 : ℝ) 1, x ^ ((α + 1) - 1) * (1 - x) ^ ((γ + 1) - 1)) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    simp only [kernelTerm, sub_self, Real.zero_rpow hδ.ne', Real.rpow_zero, mul_zero, zero_div,
      mul_one, sub_zero, Real.one_rpow, div_one, zero_sub, add_sub_cancel_right]
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by linarith)]

/-! ### Algebraic reduction of kernel derivatives on `(0, 1)^2` -/

private lemma kernelTerm_shift {α₀ dα β₀ dβ γ₀ dγ δ₀ dδ ρ₀ dρ : ℝ} {q : ℝ × ℝ}
    (hq : q ∈ unitSquareInterior) :
    kernelTerm (α₀ + dα) (β₀ + dβ) (γ₀ + dγ) (δ₀ + dδ) (ρ₀ + dρ) q =
      (q.1 ^ dα * q.2 ^ dβ * (1 - q.1) ^ dγ * (1 - q.2) ^ dδ / (1 - q.1 * q.2) ^ dρ) *
        kernelTerm α₀ β₀ γ₀ δ₀ ρ₀ q := by
  rw [unitSquareInterior_def] at hq
  have hx0 : 0 < q.1 := hq.1.1
  have hy0 : 0 < q.2 := hq.2.1
  have h1x : 0 < 1 - q.1 := sub_pos.2 hq.1.2
  have h1y : 0 < 1 - q.2 := sub_pos.2 hq.2.2
  have h1xy : 0 < 1 - q.1 * q.2 := by nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
  simp only [kernelTerm, Real.rpow_add hx0, Real.rpow_add hy0, Real.rpow_add h1x,
    Real.rpow_add h1y, Real.rpow_add h1xy]
  ring

private lemma kernelTerm_rel {α β γ δ ρ : ℝ} (α₀ β₀ γ₀ δ₀ ρ₀ dα dβ dγ dδ dρ : ℝ)
    (hα : α₀ + dα = α) (hβ : β₀ + dβ = β) (hγ : γ₀ + dγ = γ) (hδ : δ₀ + dδ = δ)
    (hρ : ρ₀ + dρ = ρ) {q : ℝ × ℝ} (hq : q ∈ unitSquareInterior) :
    kernelTerm α β γ δ ρ q =
      (q.1 ^ dα * q.2 ^ dβ * (1 - q.1) ^ dγ * (1 - q.2) ^ dδ / (1 - q.1 * q.2) ^ dρ) *
        kernelTerm α₀ β₀ γ₀ δ₀ ρ₀ q := by
  rw [← hα, ← hβ, ← hγ, ← hδ, ← hρ, kernelTerm_shift hq]

private lemma kernelDerivX_eq_mul_kernelTerm (α β γ δ ρ : ℝ) {q : ℝ × ℝ}
    (hq : q ∈ unitSquareInterior) :
    kernelDerivX α β γ δ ρ q =
      (α / q.1 - γ / (1 - q.1) + ρ * q.2 / (1 - q.1 * q.2)) * kernelTerm α β γ δ ρ q := by
  have h1 := kernelTerm_shift (α₀ := α) (dα := -1) (β₀ := β) (dβ := 0) (γ₀ := γ) (dγ := 0)
    (δ₀ := δ) (dδ := 0) (ρ₀ := ρ) (dρ := 0) hq
  have h2 := kernelTerm_shift (α₀ := α) (dα := 0) (β₀ := β) (dβ := 0) (γ₀ := γ) (dγ := -1)
    (δ₀ := δ) (dδ := 0) (ρ₀ := ρ) (dρ := 0) hq
  have h3 := kernelTerm_shift (α₀ := α) (dα := 0) (β₀ := β) (dβ := 1) (γ₀ := γ) (dγ := 0)
    (δ₀ := δ) (dδ := 0) (ρ₀ := ρ) (dρ := 1) hq
  simp only [add_zero, Real.rpow_zero, Real.rpow_one, Real.rpow_neg_one, mul_one, one_mul,
    div_one] at h1 h2 h3
  rw [kernelDerivX, ← sub_eq_add_neg α 1, ← sub_eq_add_neg γ 1] at *
  rw [h1, h2, h3]
  ring

private lemma kernelDerivY_eq_mul_kernelTerm (α β γ δ ρ : ℝ) {q : ℝ × ℝ}
    (hq : q ∈ unitSquareInterior) :
    kernelDerivY α β γ δ ρ q =
      (β / q.2 - δ / (1 - q.2) + ρ * q.1 / (1 - q.1 * q.2)) * kernelTerm α β γ δ ρ q := by
  rw [unitSquareInterior_def] at hq
  rcases q with ⟨x, y⟩
  have hswap : (y, x) ∈ unitSquareInterior := by
    rw [unitSquareInterior_def]
    exact ⟨hq.2, hq.1⟩
  rw [kernelDerivY_eq_kernelDerivX_swap, kernelDerivX_eq_mul_kernelTerm β α δ γ ρ hswap,
    ← kernelTerm_swap α β γ δ ρ x y, mul_comm y x]

private lemma hypergeomIntegrand_eq_kernelTerm (s m n : ℤ) {q : ℝ × ℝ}
    (hq : q ∈ unitSquareInterior) :
    hypergeomIntegrand s m n q =
      kernelTerm ((m : ℝ) - 1 / 2) (m : ℝ) (n : ℝ) ((n : ℝ) - 1 / 2)
        ((n : ℝ) - (s : ℝ) + 1) q := by
  rw [hypergeomIntegrand_eq_origHypergeomIntegrand s m n hq, origHypergeomIntegrand_def,
    kernelTerm, Real.rpow_intCast q.2 m, Real.rpow_intCast (1 - q.1) n,
    show ((n : ℝ) - (s : ℝ) + 1) = ((n - s + 1 : ℤ) : ℝ) by push_cast; ring,
    Real.rpow_intCast (1 - q.1 * q.2) (n - s + 1)]

private lemma setIntegral_unitSquare_congr_interior {f g : ℝ × ℝ → ℝ}
    (hfg : ∀ q ∈ unitSquareInterior,
      q.1 ≠ 0 → q.2 ≠ 0 → 1 - q.1 ≠ 0 → 1 - q.2 ≠ 0 → 1 - q.1 * q.2 ≠ 0 → f q = g q) :
    ∫ q in unitSquare, f q = ∫ q in unitSquare, g q := by
  rw [setIntegral_congr_set unitSquareInterior_ae_eq_unitSquare.symm,
    setIntegral_congr_set unitSquareInterior_ae_eq_unitSquare.symm]
  refine setIntegral_congr_fun measurableSet_unitSquareInterior fun q hq ↦ ?_
  have hq' := hq; rw [unitSquareInterior_def] at hq'
  have h1xy : 0 < 1 - q.1 * q.2 := by nlinarith [hq'.1.1, hq'.1.2, hq'.2.1, hq'.2.2]
  exact hfg q hq hq'.1.1.ne' hq'.2.1.ne' (sub_pos.2 hq'.1.2).ne' (sub_pos.2 hq'.2.2).ne' h1xy.ne'

/-! ### General 3-parameter pole-reduction recurrences -/

/-- First pole-reduction recurrence for the hypergeometric period family: for integers $s, m, n$
with $m \ge 1$, $n \ge 0$, and $s + n \ge 0$,
$(2m + 2s + 1)^2 J(s + 1, m, n) = 2m(2m - 1) J(s + 1, m - 1, n)
- 2(n - s)(2n + 2s + 1) J(s, m, n)$. -/
theorem hypergeomIntegral_pole_reduction_first {s m n : ℤ}
    (hm : 1 ≤ m) (hn : 0 ≤ n) (hsn : 0 ≤ s + n) :
    (2 * (m : ℝ) + 2 * s + 1) ^ 2 * hypergeomIntegral (s + 1) m n =
      2 * (m : ℝ) * (2 * m - 1) * hypergeomIntegral (s + 1) (m - 1) n -
        2 * ((n : ℝ) - s) * (2 * n + 2 * s + 1) * hypergeomIntegral s m n := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (0 : ℝ) ≤ n := by exact_mod_cast hn
  have hsnR : (0 : ℝ) ≤ (s : ℝ) + n := by exact_mod_cast hsn
  let dU1 := kernelDerivX ((m : ℝ) - 1 / 2) ((m : ℝ) - 1) ((n : ℝ) + 1)
    ((n : ℝ) - 1 / 2) ((n : ℝ) - s + 1)
  let dU2 := kernelDerivX ((m : ℝ) + 1 / 2) (m : ℝ) ((n : ℝ) + 1)
    ((n : ℝ) - 1 / 2) ((n : ℝ) - s + 1)
  let dV1 := kernelDerivY ((m : ℝ) - 1 / 2) (m : ℝ) (n : ℝ)
    ((n : ℝ) + 1 / 2) ((n : ℝ) - s + 1)
  let dV2 := kernelDerivY ((m : ℝ) + 1 / 2) ((m : ℝ) + 1) (n : ℝ)
    ((n : ℝ) + 1 / 2) ((n : ℝ) - s + 1)
  have hiU1 : IntegrableOn dU1 unitSquare :=
    integrableOn_kernelDerivX (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hiU2 : IntegrableOn dU2 unitSquare :=
    integrableOn_kernelDerivX (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hiV1 : IntegrableOn dV1 unitSquare :=
    integrableOn_kernelDerivY (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hiV2 : IntegrableOn dV2 unitSquare :=
    integrableOn_kernelDerivY (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hzU1 : ∫ q in unitSquare, dU1 q = 0 :=
    setIntegral_kernelDerivX_eq_zero (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
  have hzU2 : ∫ q in unitSquare, dU2 q = 0 :=
    setIntegral_kernelDerivX_eq_zero (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
  have hzV1 : ∫ q in unitSquare, dV1 q = 0 :=
    setIntegral_kernelDerivY_eq_zero (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
  have hzV2 : ∫ q in unitSquare, dV2 q = 0 :=
    setIntegral_kernelDerivY_eq_zero (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
  let cU1 : ℝ := 4 * m
  let cU2 : ℝ := 4 * ((n : ℝ) - m - s)
  let cV1 : ℝ := 2 * (2 * (m : ℝ) + 2 * n + 1)
  let cV2 : ℝ := -2 * (2 * (m : ℝ) + 2 * s + 1)
  have hzero : ∫ q in unitSquare, (cU1 * dU1 q + cU2 * dU2 q + cV1 * dV1 q + cV2 * dV2 q) = 0 := by
    rw [setIntegral_linear_comb_four cU1 cU2 cV1 cV2 hiU1 hiU2 hiV1 hiV2,
      hzU1, hzU2, hzV1, hzV2]
    ring
  have hintJ1 : IntegrableOn (hypergeomIntegrand (s + 1) m n) unitSquare :=
    (integrableOn_hypergeomIntegrand_iff (s + 1) m n).2 ⟨by omega, hn, by omega⟩
  have hintJ2 : IntegrableOn (hypergeomIntegrand (s + 1) (m - 1) n) unitSquare :=
    (integrableOn_hypergeomIntegrand_iff (s + 1) (m - 1) n).2 ⟨by omega, hn, by omega⟩
  have hintJ3 : IntegrableOn (hypergeomIntegrand s m n) unitSquare :=
    (integrableOn_hypergeomIntegrand_iff s m n).2 ⟨by omega, hn, hsn⟩
  let cJ1 : ℝ := -(2 * (m : ℝ) + 2 * s + 1) ^ 2
  let cJ2 : ℝ := 2 * (m : ℝ) * (2 * m - 1)
  let cJ3 : ℝ := -2 * ((n : ℝ) - s) * (2 * n + 2 * s + 1)
  have heq : ∫ q in unitSquare, (cU1 * dU1 q + cU2 * dU2 q + cV1 * dV1 q + cV2 * dV2 q) =
      ∫ q in unitSquare, (cJ1 * hypergeomIntegrand (s + 1) m n q +
        cJ2 * hypergeomIntegrand (s + 1) (m - 1) n q +
        cJ3 * hypergeomIntegrand s m n q) := by
    refine setIntegral_unitSquare_congr_interior fun q hq hx_ne hy_ne h1x_ne h1y_ne h1xy_ne ↦ ?_
    let α₀ : ℝ := (m : ℝ) - 1 / 2
    let β₀ : ℝ := m
    let γ₀ : ℝ := n
    let δ₀ : ℝ := (n : ℝ) - 1 / 2
    let ρ₀ : ℝ := (n : ℝ) - s
    have hK_U1 : kernelTerm ((m : ℝ) - 1 / 2) ((m : ℝ) - 1) ((n : ℝ) + 1)
        ((n : ℝ) - 1 / 2) ((n : ℝ) - s + 1) q = _ :=
      kernelTerm_rel α₀ β₀ γ₀ δ₀ ρ₀ 0 (-1) 1 0 1
        (by ring) (by ring) (by ring) (by ring) (by ring) hq
    have hK_U2 : kernelTerm ((m : ℝ) + 1 / 2) (m : ℝ) ((n : ℝ) + 1)
        ((n : ℝ) - 1 / 2) ((n : ℝ) - s + 1) q = _ :=
      kernelTerm_rel α₀ β₀ γ₀ δ₀ ρ₀ 1 0 1 0 1
        (by ring) (by ring) (by ring) (by ring) (by ring) hq
    have hK_V1 : kernelTerm ((m : ℝ) - 1 / 2) (m : ℝ) (n : ℝ)
        ((n : ℝ) + 1 / 2) ((n : ℝ) - s + 1) q = _ :=
      kernelTerm_rel α₀ β₀ γ₀ δ₀ ρ₀ 0 0 0 1 1
        (by ring) (by ring) (by ring) (by ring) (by ring) hq
    have hK_V2 : kernelTerm ((m : ℝ) + 1 / 2) ((m : ℝ) + 1) (n : ℝ)
        ((n : ℝ) + 1 / 2) ((n : ℝ) - s + 1) q = _ :=
      kernelTerm_rel α₀ β₀ γ₀ δ₀ ρ₀ 1 1 0 1 1
        (by ring) (by ring) (by ring) (by ring) (by ring) hq
    have hK_J1 : kernelTerm ((m : ℝ) - 1 / 2) (m : ℝ) (n : ℝ)
        ((n : ℝ) - 1 / 2) ((n : ℝ) - ((s : ℝ) + 1) + 1) q = _ :=
      kernelTerm_rel α₀ β₀ γ₀ δ₀ ρ₀ 0 0 0 0 0
        (by ring) (by ring) (by ring) (by ring) (by ring) hq
    have hK_J2 : kernelTerm ((m : ℝ) - 1 - 1 / 2) ((m : ℝ) - 1) (n : ℝ)
        ((n : ℝ) - 1 / 2) ((n : ℝ) - ((s : ℝ) + 1) + 1) q = _ :=
      kernelTerm_rel α₀ β₀ γ₀ δ₀ ρ₀ (-1) (-1) 0 0 0
        (by ring) (by ring) (by ring) (by ring) (by ring) hq
    have hK_J3 : kernelTerm ((m : ℝ) - 1 / 2) (m : ℝ) (n : ℝ)
        ((n : ℝ) - 1 / 2) ((n : ℝ) - (s : ℝ) + 1) q = _ :=
      kernelTerm_rel α₀ β₀ γ₀ δ₀ ρ₀ 0 0 0 0 1
        (by ring) (by ring) (by ring) (by ring) (by ring) hq
    dsimp only [dU1, dU2, dV1, dV2, cU1, cU2, cV1, cV2, cJ1, cJ2, cJ3]
    rw [kernelDerivX_eq_mul_kernelTerm _ _ _ _ _ hq, kernelDerivX_eq_mul_kernelTerm _ _ _ _ _ hq,
      kernelDerivY_eq_mul_kernelTerm _ _ _ _ _ hq, kernelDerivY_eq_mul_kernelTerm _ _ _ _ _ hq,
      hypergeomIntegrand_eq_kernelTerm (s + 1) m n hq,
      hypergeomIntegrand_eq_kernelTerm (s + 1) (m - 1) n hq,
      hypergeomIntegrand_eq_kernelTerm s m n hq]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_one]
    rw [hK_U1, hK_U2, hK_V1, hK_V2, hK_J1, hK_J2, hK_J3]
    simp only [Real.rpow_zero, Real.rpow_one, Real.rpow_neg_one]
    field_simp
    ring
  rw [heq, setIntegral_linear_comb_three cJ1 cJ2 cJ3 hintJ1 hintJ2 hintJ3,
    ← hypergeomIntegral_def, ← hypergeomIntegral_def, ← hypergeomIntegral_def] at hzero
  dsimp only [cJ1, cJ2, cJ3] at hzero
  linarith

/-- Second pole-reduction recurrence for the hypergeometric period family: for integers $s, m, n$
with $m \ge 1$, $n \ge 0$, and $s + n \ge 0$,
$2(n + 1)(2n + 1) J(s + 1, m, n + 1) = 2m(2m - 1) J(s + 2, m - 1, n)
- (4m + 1)(2n + 2s + 3) J(s + 1, m, n) + (2n + 2s + 1)(2n + 2s + 3) J(s, m + 1, n)$. -/
theorem hypergeomIntegral_pole_reduction_second {s m n : ℤ}
    (hm : 1 ≤ m) (hn : 0 ≤ n) (hsn : 0 ≤ s + n) :
    2 * ((n : ℝ) + 1) * (2 * n + 1) * hypergeomIntegral (s + 1) m (n + 1) =
      2 * (m : ℝ) * (2 * m - 1) * hypergeomIntegral (s + 2) (m - 1) n -
        (4 * (m : ℝ) + 1) * (2 * n + 2 * s + 3) * hypergeomIntegral (s + 1) m n +
          (2 * (n : ℝ) + 2 * s + 1) * (2 * n + 2 * s + 3) * hypergeomIntegral s (m + 1) n := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (0 : ℝ) ≤ n := by exact_mod_cast hn
  have hsnR : (0 : ℝ) ≤ (s : ℝ) + n := by exact_mod_cast hsn
  let dU1 := kernelDerivX ((m : ℝ) - 1 / 2) ((m : ℝ) - 1) ((n : ℝ) + 1)
    ((n : ℝ) - 1 / 2) ((n : ℝ) - s + 1)
  let dU2 := kernelDerivX ((m : ℝ) + 1 / 2) (m : ℝ) ((n : ℝ) + 1)
    ((n : ℝ) - 1 / 2) ((n : ℝ) - s + 1)
  let dU3 := kernelDerivX ((m : ℝ) + 1 / 2) ((m : ℝ) + 1) ((n : ℝ) + 1)
    ((n : ℝ) - 1 / 2) ((n : ℝ) - s + 1)
  let dV1 := kernelDerivY ((m : ℝ) - 1 / 2) (m : ℝ) (n : ℝ)
    ((n : ℝ) + 1 / 2) ((n : ℝ) - s + 1)
  let dV2 := kernelDerivY ((m : ℝ) - 1 / 2) ((m : ℝ) + 1) (n : ℝ)
    ((n : ℝ) + 1 / 2) ((n : ℝ) - s + 1)
  let dV3 := kernelDerivY ((m : ℝ) + 1 / 2) ((m : ℝ) + 1) (n : ℝ)
    ((n : ℝ) + 1 / 2) ((n : ℝ) - s + 1)
  have hiU1 : IntegrableOn dU1 unitSquare :=
    integrableOn_kernelDerivX (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hiU2 : IntegrableOn dU2 unitSquare :=
    integrableOn_kernelDerivX (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hiU3 : IntegrableOn dU3 unitSquare :=
    integrableOn_kernelDerivX (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hiV1 : IntegrableOn dV1 unitSquare :=
    integrableOn_kernelDerivY (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hiV2 : IntegrableOn dV2 unitSquare :=
    integrableOn_kernelDerivY (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hiV3 : IntegrableOn dV3 unitSquare :=
    integrableOn_kernelDerivY (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hzU1 : ∫ q in unitSquare, dU1 q = 0 :=
    setIntegral_kernelDerivX_eq_zero (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
  have hzU2 : ∫ q in unitSquare, dU2 q = 0 :=
    setIntegral_kernelDerivX_eq_zero (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
  have hzU3 : ∫ q in unitSquare, dU3 q = 0 :=
    setIntegral_kernelDerivX_eq_zero (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
  have hzV1 : ∫ q in unitSquare, dV1 q = 0 :=
    setIntegral_kernelDerivY_eq_zero (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
  have hzV2 : ∫ q in unitSquare, dV2 q = 0 :=
    setIntegral_kernelDerivY_eq_zero (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
  have hzV3 : ∫ q in unitSquare, dV3 q = 0 :=
    setIntegral_kernelDerivY_eq_zero (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
  let cU1 : ℝ := 4 * m
  let cU2 : ℝ := -2 * (2 * (m : ℝ) + 2 * s + 2)
  let cU3 : ℝ := -2 * (2 * (n : ℝ) + 1)
  let cV1 : ℝ := 2 * (2 * (m : ℝ) + 2 * n + 1)
  let cV2 : ℝ := -2 * (2 * (n : ℝ) + 1)
  let cV3 : ℝ := -2 * (2 * (m : ℝ) + 2 * n + 2 * s + 3)
  have hiU : IntegrableOn (fun q ↦ cU1 * dU1 q + cU2 * dU2 q + cU3 * dU3 q) unitSquare :=
    ((hiU1.const_mul cU1).add (hiU2.const_mul cU2)).add (hiU3.const_mul cU3)
  have hiV : IntegrableOn (fun q ↦ cV1 * dV1 q + cV2 * dV2 q + cV3 * dV3 q) unitSquare :=
    ((hiV1.const_mul cV1).add (hiV2.const_mul cV2)).add (hiV3.const_mul cV3)
  have hzero : ∫ q in unitSquare,
      ((cU1 * dU1 q + cU2 * dU2 q + cU3 * dU3 q) +
        (cV1 * dV1 q + cV2 * dV2 q + cV3 * dV3 q)) = 0 := by
    rw [integral_add hiU hiV,
      setIntegral_linear_comb_three cU1 cU2 cU3 hiU1 hiU2 hiU3,
      setIntegral_linear_comb_three cV1 cV2 cV3 hiV1 hiV2 hiV3,
      hzU1, hzU2, hzU3, hzV1, hzV2, hzV3]
    ring
  have hintJ1 : IntegrableOn (hypergeomIntegrand (s + 2) (m - 1) n) unitSquare :=
    (integrableOn_hypergeomIntegrand_iff (s + 2) (m - 1) n).2 ⟨by omega, hn, by omega⟩
  have hintJ2 : IntegrableOn (hypergeomIntegrand (s + 1) m n) unitSquare :=
    (integrableOn_hypergeomIntegrand_iff (s + 1) m n).2 ⟨by omega, hn, by omega⟩
  have hintJ3 : IntegrableOn (hypergeomIntegrand s (m + 1) n) unitSquare :=
    (integrableOn_hypergeomIntegrand_iff s (m + 1) n).2 ⟨by omega, hn, hsn⟩
  have hintJ4 : IntegrableOn (hypergeomIntegrand (s + 1) m (n + 1)) unitSquare :=
    (integrableOn_hypergeomIntegrand_iff (s + 1) m (n + 1)).2 ⟨by omega, by omega, by omega⟩
  let cJ1 : ℝ := 2 * (m : ℝ) * (2 * m - 1)
  let cJ2 : ℝ := -(4 * (m : ℝ) + 1) * (2 * n + 2 * s + 3)
  let cJ3 : ℝ := (2 * (n : ℝ) + 2 * s + 1) * (2 * n + 2 * s + 3)
  let cJ4 : ℝ := -2 * ((n : ℝ) + 1) * (2 * n + 1)
  have heq : ∫ q in unitSquare,
      ((cU1 * dU1 q + cU2 * dU2 q + cU3 * dU3 q) +
        (cV1 * dV1 q + cV2 * dV2 q + cV3 * dV3 q)) =
      ∫ q in unitSquare, (cJ1 * hypergeomIntegrand (s + 2) (m - 1) n q +
        cJ2 * hypergeomIntegrand (s + 1) m n q +
        cJ3 * hypergeomIntegrand s (m + 1) n q +
        cJ4 * hypergeomIntegrand (s + 1) m (n + 1) q) := by
    refine setIntegral_unitSquare_congr_interior fun q hq hx_ne hy_ne h1x_ne h1y_ne h1xy_ne ↦ ?_
    let α₀ : ℝ := (m : ℝ) - 1 / 2
    let β₀ : ℝ := m
    let γ₀ : ℝ := n
    let δ₀ : ℝ := (n : ℝ) - 1 / 2
    let ρ₀ : ℝ := (n : ℝ) - s
    have hK_U1 : kernelTerm ((m : ℝ) - 1 / 2) ((m : ℝ) - 1) ((n : ℝ) + 1)
        ((n : ℝ) - 1 / 2) ((n : ℝ) - s + 1) q = _ :=
      kernelTerm_rel α₀ β₀ γ₀ δ₀ ρ₀ 0 (-1) 1 0 1
        (by ring) (by ring) (by ring) (by ring) (by ring) hq
    have hK_U2 : kernelTerm ((m : ℝ) + 1 / 2) (m : ℝ) ((n : ℝ) + 1)
        ((n : ℝ) - 1 / 2) ((n : ℝ) - s + 1) q = _ :=
      kernelTerm_rel α₀ β₀ γ₀ δ₀ ρ₀ 1 0 1 0 1
        (by ring) (by ring) (by ring) (by ring) (by ring) hq
    have hK_U3 : kernelTerm ((m : ℝ) + 1 / 2) ((m : ℝ) + 1) ((n : ℝ) + 1)
        ((n : ℝ) - 1 / 2) ((n : ℝ) - s + 1) q = _ :=
      kernelTerm_rel α₀ β₀ γ₀ δ₀ ρ₀ 1 1 1 0 1
        (by ring) (by ring) (by ring) (by ring) (by ring) hq
    have hK_V1 : kernelTerm ((m : ℝ) - 1 / 2) (m : ℝ) (n : ℝ)
        ((n : ℝ) + 1 / 2) ((n : ℝ) - s + 1) q = _ :=
      kernelTerm_rel α₀ β₀ γ₀ δ₀ ρ₀ 0 0 0 1 1
        (by ring) (by ring) (by ring) (by ring) (by ring) hq
    have hK_V2 : kernelTerm ((m : ℝ) - 1 / 2) ((m : ℝ) + 1) (n : ℝ)
        ((n : ℝ) + 1 / 2) ((n : ℝ) - s + 1) q = _ :=
      kernelTerm_rel α₀ β₀ γ₀ δ₀ ρ₀ 0 1 0 1 1
        (by ring) (by ring) (by ring) (by ring) (by ring) hq
    have hK_V3 : kernelTerm ((m : ℝ) + 1 / 2) ((m : ℝ) + 1) (n : ℝ)
        ((n : ℝ) + 1 / 2) ((n : ℝ) - s + 1) q = _ :=
      kernelTerm_rel α₀ β₀ γ₀ δ₀ ρ₀ 1 1 0 1 1
        (by ring) (by ring) (by ring) (by ring) (by ring) hq
    have hK_J1 : kernelTerm ((m : ℝ) - 1 - 1 / 2) ((m : ℝ) - 1) (n : ℝ)
        ((n : ℝ) - 1 / 2) ((n : ℝ) - ((s : ℝ) + 2) + 1) q = _ :=
      kernelTerm_rel α₀ β₀ γ₀ δ₀ ρ₀ (-1) (-1) 0 0 (-1)
        (by ring) (by ring) (by ring) (by ring) (by ring) hq
    have hK_J2 : kernelTerm ((m : ℝ) - 1 / 2) (m : ℝ) (n : ℝ)
        ((n : ℝ) - 1 / 2) ((n : ℝ) - ((s : ℝ) + 1) + 1) q = _ :=
      kernelTerm_rel α₀ β₀ γ₀ δ₀ ρ₀ 0 0 0 0 0
        (by ring) (by ring) (by ring) (by ring) (by ring) hq
    have hK_J3 : kernelTerm ((m : ℝ) + 1 - 1 / 2) ((m : ℝ) + 1) (n : ℝ)
        ((n : ℝ) - 1 / 2) ((n : ℝ) - (s : ℝ) + 1) q = _ :=
      kernelTerm_rel α₀ β₀ γ₀ δ₀ ρ₀ 1 1 0 0 1
        (by ring) (by ring) (by ring) (by ring) (by ring) hq
    have hK_J4 : kernelTerm ((m : ℝ) - 1 / 2) (m : ℝ) ((n : ℝ) + 1)
        ((n : ℝ) + 1 - 1 / 2) ((n : ℝ) + 1 - ((s : ℝ) + 1) + 1) q = _ :=
      kernelTerm_rel α₀ β₀ γ₀ δ₀ ρ₀ 0 0 1 1 1
        (by ring) (by ring) (by ring) (by ring) (by ring) hq
    dsimp only [dU1, dU2, dU3, dV1, dV2, dV3, cU1, cU2, cU3, cV1, cV2, cV3, cJ1, cJ2, cJ3, cJ4]
    rw [kernelDerivX_eq_mul_kernelTerm _ _ _ _ _ hq, kernelDerivX_eq_mul_kernelTerm _ _ _ _ _ hq,
      kernelDerivX_eq_mul_kernelTerm _ _ _ _ _ hq, kernelDerivY_eq_mul_kernelTerm _ _ _ _ _ hq,
      kernelDerivY_eq_mul_kernelTerm _ _ _ _ _ hq, kernelDerivY_eq_mul_kernelTerm _ _ _ _ _ hq,
      hypergeomIntegrand_eq_kernelTerm (s + 2) (m - 1) n hq,
      hypergeomIntegrand_eq_kernelTerm (s + 1) m n hq,
      hypergeomIntegrand_eq_kernelTerm s (m + 1) n hq,
      hypergeomIntegrand_eq_kernelTerm (s + 1) m (n + 1) hq]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_ofNat]
    rw [hK_U1, hK_U2, hK_U3, hK_V1, hK_V2, hK_V3, hK_J1, hK_J2, hK_J3, hK_J4]
    simp only [Real.rpow_zero, Real.rpow_one, Real.rpow_neg_one]
    field_simp
    ring
  rw [heq, setIntegral_linear_comb_four cJ1 cJ2 cJ3 cJ4 hintJ1 hintJ2 hintJ3 hintJ4,
    ← hypergeomIntegral_def, ← hypergeomIntegral_def, ← hypergeomIntegral_def,
    ← hypergeomIntegral_def] at hzero
  dsimp only [cJ1, cJ2, cJ3, cJ4] at hzero
  linarith

/-! ### Special-plane and renormalized recurrences -/

/-- First special-plane pole-reduction recurrence: for integers $m, n$ with $1 \le m \le 2n$,
$(2n + 1)^2 J_0(m, n) = 2m(2m - 1) J_1(m - 1, n) - 2m(4n - 2m + 1) J_1(m, n)$. -/
theorem hypergeomPlaneIntegral_special_first {m n : ℤ} (hm1 : 1 ≤ m) (hmn : m ≤ 2 * n) :
    (2 * (n : ℝ) + 1) ^ 2 * hypergeomPlaneIntegral 0 m n =
      2 * (m : ℝ) * (2 * m - 1) * hypergeomPlaneIntegral 1 (m - 1) n -
        2 * (m : ℝ) * (4 * n - 2 * m + 1) * hypergeomPlaneIntegral 1 m n := by
  have h := hypergeomIntegral_pole_reduction_first (s := n - m) (m := m) (n := n)
    hm1 (by omega) (by omega)
  rw [hypergeomPlaneIntegral_def, hypergeomPlaneIntegral_def, hypergeomPlaneIntegral_def,
    show n - m + 1 - 0 = (n - m) + 1 by omega,
    show n - (m - 1) + 1 - 1 = (n - m) + 1 by omega,
    show n - m + 1 - 1 = n - m by omega]
  push_cast at h
  linarith

/-- Second special-plane pole-reduction recurrence: for integers $m, n$ with $1 \le m \le 2n$,
$2(n + 1)(2n + 1) J_1(m, n + 1) = 2m(2m - 1) J_0(m - 1, n) - (4m + 1)(4n - 2m + 3) J_0(m, n)
+ (4n - 2m + 1)(4n - 2m + 3) J_0(m + 1, n)$. -/
theorem hypergeomPlaneIntegral_special_second {m n : ℤ} (hm1 : 1 ≤ m) (hmn : m ≤ 2 * n) :
    2 * ((n : ℝ) + 1) * (2 * n + 1) * hypergeomPlaneIntegral 1 m (n + 1) =
      2 * (m : ℝ) * (2 * m - 1) * hypergeomPlaneIntegral 0 (m - 1) n -
        (4 * (m : ℝ) + 1) * (4 * n - 2 * m + 3) * hypergeomPlaneIntegral 0 m n +
          (4 * (n : ℝ) - 2 * m + 1) * (4 * n - 2 * m + 3) * hypergeomPlaneIntegral 0 (m + 1) n := by
  have h := hypergeomIntegral_pole_reduction_second (s := n - m) (m := m) (n := n)
    hm1 (by omega) (by omega)
  rw [hypergeomPlaneIntegral_def, hypergeomPlaneIntegral_def, hypergeomPlaneIntegral_def,
    hypergeomPlaneIntegral_def,
    show (n + 1) - m + 1 - 1 = (n - m) + 1 by omega,
    show n - (m - 1) + 1 - 0 = (n - m) + 2 by omega,
    show n - m + 1 - 0 = (n - m) + 1 by omega,
    show n - (m + 1) + 1 - 0 = n - m by omega]
  push_cast at h
  linarith

/-- First pole-reduction recurrence for the renormalized hypergeometric integrals
$\widehat{J}_\varepsilon(m, n)$: for integers $m, n$ with $1 \le m \le 2n$,
$(2n + 1)\widehat{J}_0(m, n) = 2m \widehat{J}_1(m - 1, n) - 2m \widehat{J}_1(m, n)$. -/
theorem renormHypergeomIntegral_pole_reduction_first {m n : ℤ} (hm1 : 1 ≤ m) (hmn : m ≤ 2 * n) :
    (2 * (n : ℝ) + 1) * renormHypergeomIntegral 0 m n =
      2 * (m : ℝ) * renormHypergeomIntegral 1 (m - 1) n -
        2 * (m : ℝ) * renormHypergeomIntegral 1 m n := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmnR : (m : ℝ) ≤ 2 * n := by exact_mod_cast hmn
  have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by linarith
  have h2m1 : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
  have h4nm1 : 4 * (n : ℝ) - 2 * (m : ℝ) + 1 ≠ 0 := by linarith
  have hspec := hypergeomPlaneIntegral_special_first hm1 hmn
  have ht0 : gammaFactor 0 m n / (2 * (n : ℝ) + 1) *
      ((2 * (n : ℝ) + 1) ^ 2 * hypergeomPlaneIntegral 0 m n) =
      (2 * (n : ℝ) + 1) * renormHypergeomIntegral 0 m n := by
    rw [renormHypergeomIntegral_def]; field_simp
  have ht1 : gammaFactor 0 m n / (2 * (n : ℝ) + 1) *
      (2 * (m : ℝ) * (2 * m - 1) * hypergeomPlaneIntegral 1 (m - 1) n) =
      2 * (m : ℝ) * renormHypergeomIntegral 1 (m - 1) n := by
    rw [gammaFactor_zero_div_two_mul_add_one, renormHypergeomIntegral_def]; field_simp
  have ht2 : gammaFactor 0 m n / (2 * (n : ℝ) + 1) *
      (2 * (m : ℝ) * (4 * n - 2 * m + 1) * hypergeomPlaneIntegral 1 m n) =
      2 * (m : ℝ) * renormHypergeomIntegral 1 m n := by
    rw [gammaFactor_zero_div_two_mul_add_one_eq_right, renormHypergeomIntegral_def]
    field_simp
  linear_combination (gammaFactor 0 m n / (2 * (n : ℝ) + 1)) * hspec - ht0 + ht1 - ht2

/-- Second pole-reduction recurrence for the renormalized hypergeometric integrals
$\widehat{J}_\varepsilon(m, n)$: for integers $m, n$ with $1 \le m \le 2n$,
$(2m + 1)\widehat{J}_0(m + 1, n) = (4m + 1)\widehat{J}_0(m, n) - 2m \widehat{J}_0(m - 1, n)
+ 8(n + 1)\widehat{J}_1(m, n + 1)$. -/
theorem renormHypergeomIntegral_pole_reduction_second {m n : ℤ} (hm1 : 1 ≤ m) (hmn : m ≤ 2 * n) :
    (2 * (m : ℝ) + 1) * renormHypergeomIntegral 0 (m + 1) n =
      (4 * (m : ℝ) + 1) * renormHypergeomIntegral 0 m n -
        2 * (m : ℝ) * renormHypergeomIntegral 0 (m - 1) n +
          8 * ((n : ℝ) + 1) * renormHypergeomIntegral 1 m (n + 1) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmnR : (m : ℝ) ≤ 2 * n := by exact_mod_cast hmn
  have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by linarith
  have h2m1 : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
  have h4nm1 : 4 * (n : ℝ) - 2 * (m : ℝ) + 1 ≠ 0 := by linarith
  have h4nm3 : 4 * (n : ℝ) - 2 * (m : ℝ) + 3 ≠ 0 := by linarith
  have hspec := hypergeomPlaneIntegral_special_second hm1 hmn
  have ht0 : 4 * gammaFactor 1 m (n + 1) / (2 * (n : ℝ) + 1) *
      (2 * ((n : ℝ) + 1) * (2 * n + 1) * hypergeomPlaneIntegral 1 m (n + 1)) =
      8 * ((n : ℝ) + 1) * renormHypergeomIntegral 1 m (n + 1) := by
    rw [renormHypergeomIntegral_def]; field_simp; ring
  have ht1 : 4 * gammaFactor 1 m (n + 1) / (2 * (n : ℝ) + 1) *
      (2 * (m : ℝ) * (2 * m - 1) * hypergeomPlaneIntegral 0 (m - 1) n) =
      2 * (m : ℝ) * renormHypergeomIntegral 0 (m - 1) n := by
    rw [four_mul_gammaFactor_one_succ_div, renormHypergeomIntegral_def]; field_simp
  have ht2 : 4 * gammaFactor 1 m (n + 1) / (2 * (n : ℝ) + 1) *
      ((4 * (m : ℝ) + 1) * (4 * n - 2 * m + 3) * hypergeomPlaneIntegral 0 m n) =
      (4 * (m : ℝ) + 1) * renormHypergeomIntegral 0 m n := by
    rw [four_mul_gammaFactor_one_succ_div_eq_mid, renormHypergeomIntegral_def]; field_simp
  have ht3 : 4 * gammaFactor 1 m (n + 1) / (2 * (n : ℝ) + 1) *
      ((4 * (n : ℝ) - 2 * m + 1) * (4 * n - 2 * m + 3) * hypergeomPlaneIntegral 0 (m + 1) n) =
      (2 * (m : ℝ) + 1) * renormHypergeomIntegral 0 (m + 1) n := by
    rw [four_mul_gammaFactor_one_succ_div_eq_succ, renormHypergeomIntegral_def]; field_simp
  linear_combination -(4 * gammaFactor 1 m (n + 1) / (2 * (n : ℝ) + 1)) * hspec +
    ht0 - ht1 + ht2 - ht3

/-! ### Non-homogeneous boundary recurrences at `m = 0` and `m = 1` -/

/-- Non-homogeneous boundary relation for the hypergeometric period family at $m = 0$: for any
integer $n \ge 0$,
$-(4n + 3) J(n + 1, 0, n) + (4n + 1)(4n + 3) J(n, 1, n)
- 2(n + 1)(2n + 1) J(n + 1, 0, n + 1) = -(4n + 2) B(1 / 2, n + 1)$. -/
theorem hypergeomIntegral_base_boundary_eq {n : ℤ} (hn : 0 ≤ n) :
    -(4 * (n : ℝ) + 3) * hypergeomIntegral (n + 1) 0 n +
        (4 * (n : ℝ) + 1) * (4 * n + 3) * hypergeomIntegral n 1 n -
        2 * ((n : ℝ) + 1) * (2 * n + 1) * hypergeomIntegral (n + 1) 0 (n + 1) =
      -(4 * (n : ℝ) + 2) * ProbabilityTheory.beta (1 / 2) ((n : ℝ) + 1) := by
  have hnR : (0 : ℝ) ≤ n := by exact_mod_cast hn
  let dU1 := kernelDerivX (1 / 2) 0 ((n : ℝ) + 1) ((n : ℝ) - 1 / 2) 1
  let dU2 := kernelDerivX (1 / 2) 1 ((n : ℝ) + 1) ((n : ℝ) - 1 / 2) 1
  let dV1 := kernelDerivY (-1 / 2) 0 (n : ℝ) ((n : ℝ) + 3 / 2) 1
  let dV2 := kernelDerivY (1 / 2) 1 (n : ℝ) ((n : ℝ) + 1 / 2) 1
  have hiU1 : IntegrableOn dU1 unitSquare :=
    integrableOn_kernelDerivX (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
  have hiU2 : IntegrableOn dU2 unitSquare :=
    integrableOn_kernelDerivX (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
  have hiV1 : IntegrableOn dV1 unitSquare :=
    integrableOn_kernelDerivY (by norm_num) le_rfl (by linarith) (by linarith) (by linarith)
  have hiV2 : IntegrableOn dV2 unitSquare :=
    integrableOn_kernelDerivY (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
  have hzU1 : ∫ q in unitSquare, dU1 q = 0 :=
    setIntegral_kernelDerivX_eq_zero (by norm_num) (by norm_num) (by linarith) (by linarith)
      (by linarith)
  have hzU2 : ∫ q in unitSquare, dU2 q = 0 :=
    setIntegral_kernelDerivX_eq_zero (by norm_num) (by norm_num) (by linarith) (by linarith)
      (by linarith)
  have hbV1 : ∫ q in unitSquare, dV1 q = -ProbabilityTheory.beta (1 / 2) ((n : ℝ) + 1) := by
    have h := setIntegral_kernelDerivY_zero_eq_neg_beta (α := -1 / 2) (γ := (n : ℝ))
      (δ := (n : ℝ) + 3 / 2) (ρ := 1) (by norm_num) (by linarith) (by linarith) (by linarith)
    simpa only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using h
  have hzV2 : ∫ q in unitSquare, dV2 q = 0 :=
    setIntegral_kernelDerivY_eq_zero (by norm_num) (by norm_num) (by linarith) (by linarith)
      (by linarith)
  let cU1 : ℝ := -2 * (2 * (n : ℝ) + 2)
  let cU2 : ℝ := -2 * (2 * (n : ℝ) + 1)
  let cV1 : ℝ := 2 * (2 * (n : ℝ) + 1)
  let cV2 : ℝ := -2 * (4 * (n : ℝ) + 3)
  have hval : ∫ q in unitSquare, (cU1 * dU1 q + cU2 * dU2 q + cV1 * dV1 q + cV2 * dV2 q) =
      -(4 * (n : ℝ) + 2) * ProbabilityTheory.beta (1 / 2) ((n : ℝ) + 1) := by
    rw [setIntegral_linear_comb_four cU1 cU2 cV1 cV2 hiU1 hiU2 hiV1 hiV2,
      hzU1, hzU2, hbV1, hzV2]
    dsimp only [cV1]
    ring
  have hintJ1 : IntegrableOn (hypergeomIntegrand (n + 1) 0 n) unitSquare :=
    (integrableOn_hypergeomIntegrand_iff (n + 1) 0 n).2 ⟨le_rfl, hn, by omega⟩
  have hintJ2 : IntegrableOn (hypergeomIntegrand n 1 n) unitSquare :=
    (integrableOn_hypergeomIntegrand_iff n 1 n).2 ⟨by omega, hn, by omega⟩
  have hintJ3 : IntegrableOn (hypergeomIntegrand (n + 1) 0 (n + 1)) unitSquare :=
    (integrableOn_hypergeomIntegrand_iff (n + 1) 0 (n + 1)).2 ⟨le_rfl, by omega, by omega⟩
  let cJ1 : ℝ := -(4 * (n : ℝ) + 3)
  let cJ2 : ℝ := (4 * (n : ℝ) + 1) * (4 * n + 3)
  let cJ3 : ℝ := -2 * ((n : ℝ) + 1) * (2 * n + 1)
  have heq : ∫ q in unitSquare, (cU1 * dU1 q + cU2 * dU2 q + cV1 * dV1 q + cV2 * dV2 q) =
      ∫ q in unitSquare, (cJ1 * hypergeomIntegrand (n + 1) 0 n q +
        cJ2 * hypergeomIntegrand n 1 n q +
        cJ3 * hypergeomIntegrand (n + 1) 0 (n + 1) q) := by
    refine setIntegral_unitSquare_congr_interior fun q hq hx_ne hy_ne h1x_ne h1y_ne h1xy_ne ↦ ?_
    let α₀ : ℝ := -1 / 2
    let β₀ : ℝ := 0
    let γ₀ : ℝ := n
    let δ₀ : ℝ := (n : ℝ) - 1 / 2
    let ρ₀ : ℝ := 0
    have hK_U1 : kernelTerm (1 / 2) 0 ((n : ℝ) + 1) ((n : ℝ) - 1 / 2) 1 q = _ :=
      kernelTerm_rel α₀ β₀ γ₀ δ₀ ρ₀ 1 0 1 0 1
        (by ring) (by ring) (by ring) (by ring) (by ring) hq
    have hK_U2 : kernelTerm (1 / 2) 1 ((n : ℝ) + 1) ((n : ℝ) - 1 / 2) 1 q = _ :=
      kernelTerm_rel α₀ β₀ γ₀ δ₀ ρ₀ 1 1 1 0 1
        (by ring) (by ring) (by ring) (by ring) (by ring) hq
    have hK_V1 : kernelTerm (-1 / 2) 0 (n : ℝ) ((n : ℝ) + 3 / 2) 1 q = _ :=
      kernelTerm_rel α₀ β₀ γ₀ δ₀ ρ₀ 0 0 0 2 1
        (by ring) (by ring) (by ring) (by ring) (by ring) hq
    have hK_V2 : kernelTerm (1 / 2) 1 (n : ℝ) ((n : ℝ) + 1 / 2) 1 q = _ :=
      kernelTerm_rel α₀ β₀ γ₀ δ₀ ρ₀ 1 1 0 1 1
        (by ring) (by ring) (by ring) (by ring) (by ring) hq
    have hK_J1 : kernelTerm ((0 : ℝ) - 1 / 2) (0 : ℝ) (n : ℝ)
        ((n : ℝ) - 1 / 2) ((n : ℝ) - ((n : ℝ) + 1) + 1) q = _ :=
      kernelTerm_rel α₀ β₀ γ₀ δ₀ ρ₀ 0 0 0 0 0
        (by ring) (by ring) (by ring) (by ring) (by ring) hq
    have hK_J2 : kernelTerm ((1 : ℝ) - 1 / 2) (1 : ℝ) (n : ℝ)
        ((n : ℝ) - 1 / 2) ((n : ℝ) - (n : ℝ) + 1) q = _ :=
      kernelTerm_rel α₀ β₀ γ₀ δ₀ ρ₀ 1 1 0 0 1
        (by ring) (by ring) (by ring) (by ring) (by ring) hq
    have hK_J3 : kernelTerm ((0 : ℝ) - 1 / 2) (0 : ℝ) ((n : ℝ) + 1)
        ((n : ℝ) + 1 - 1 / 2) ((n : ℝ) + 1 - ((n : ℝ) + 1) + 1) q = _ :=
      kernelTerm_rel α₀ β₀ γ₀ δ₀ ρ₀ 0 0 1 1 1
        (by ring) (by ring) (by ring) (by ring) (by ring) hq
    dsimp only [dU1, dU2, dV1, dV2, cU1, cU2, cV1, cV2, cJ1, cJ2, cJ3]
    rw [kernelDerivX_eq_mul_kernelTerm _ _ _ _ _ hq, kernelDerivX_eq_mul_kernelTerm _ _ _ _ _ hq,
      kernelDerivY_eq_mul_kernelTerm _ _ _ _ _ hq, kernelDerivY_eq_mul_kernelTerm _ _ _ _ _ hq,
      hypergeomIntegrand_eq_kernelTerm (n + 1) 0 n hq,
      hypergeomIntegrand_eq_kernelTerm n 1 n hq,
      hypergeomIntegrand_eq_kernelTerm (n + 1) 0 (n + 1) hq]
    simp only [Int.cast_add, Int.cast_zero, Int.cast_one]
    rw [hK_U1, hK_U2, hK_V1, hK_V2, hK_J1, hK_J2, hK_J3]
    simp only [Real.rpow_zero, Real.rpow_one, Real.rpow_two]
    field_simp
    ring
  rw [heq, setIntegral_linear_comb_three cJ1 cJ2 cJ3 hintJ1 hintJ2 hintJ3,
    ← hypergeomIntegral_def, ← hypergeomIntegral_def, ← hypergeomIntegral_def] at hval
  dsimp only [cJ1, cJ2, cJ3] at hval
  linarith

/-- Non-homogeneous relation expressing the renormalized hypergeometric integral
$\widehat{J}_0(1, n)$ in terms of $\widehat{J}_0(0, n)$, $\widehat{J}_1(0, n + 1)$, and
$B(2n + 2, 2n + 2)$ for every $n \in \mathbb{N}$. -/
theorem renormHypergeomIntegral_zero_one_eq (n : ℕ) :
    renormHypergeomIntegral 0 1 (n : ℤ) =
      renormHypergeomIntegral 0 0 (n : ℤ) +
        8 * ((n : ℝ) + 1) * renormHypergeomIntegral 1 0 ((n : ℤ) + 1) -
        ProbabilityTheory.beta (2 * (n : ℝ) + 2) (2 * (n : ℝ) + 2) := by
  have hbase := hypergeomIntegral_base_boundary_eq (Nat.cast_nonneg n : 0 ≤ (n : ℤ))
  simp only [Int.cast_natCast] at hbase
  have h4n1 : 4 * (n : ℝ) + 1 ≠ 0 := by positivity
  have h4n2 : 4 * (n : ℝ) + 2 ≠ 0 := by positivity
  have h4n3 : 4 * (n : ℝ) + 3 ≠ 0 := by positivity
  have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hbeta_ne : ProbabilityTheory.beta (1 / 2) ((n : ℝ) + 1) ≠ 0 :=
    (ProbabilityTheory.beta_pos (by norm_num) (by positivity)).ne'
  have hp00 : hypergeomIntegral ((n : ℤ) + 1) 0 (n : ℤ) = hypergeomPlaneIntegral 0 0 (n : ℤ) := by
    rw [hypergeomPlaneIntegral_def]
    exact congrArg (fun k ↦ hypergeomIntegral k 0 (n : ℤ)) (by omega)
  have hp01 : hypergeomIntegral (n : ℤ) 1 (n : ℤ) = hypergeomPlaneIntegral 0 1 (n : ℤ) := by
    rw [hypergeomPlaneIntegral_def]
    exact congrArg (fun k ↦ hypergeomIntegral k 1 (n : ℤ)) (by omega)
  have hp10 : hypergeomIntegral ((n : ℤ) + 1) 0 ((n : ℤ) + 1) =
      hypergeomPlaneIntegral 1 0 ((n : ℤ) + 1) := by
    rw [hypergeomPlaneIntegral_def]
    exact congrArg (fun k ↦ hypergeomIntegral k 0 ((n : ℤ) + 1)) (by omega)
  have ht1 : gammaFactor 0 0 (n : ℤ) / (4 * (n : ℝ) + 3) *
      ((4 * (n : ℝ) + 3) * hypergeomIntegral ((n : ℤ) + 1) 0 (n : ℤ)) =
      renormHypergeomIntegral 0 0 (n : ℤ) := by
    rw [hp00, renormHypergeomIntegral_def]; field_simp
  have ht2 : gammaFactor 0 0 (n : ℤ) / (4 * (n : ℝ) + 3) *
      ((4 * (n : ℝ) + 1) * (4 * n + 3) * hypergeomIntegral (n : ℤ) 1 (n : ℤ)) =
      renormHypergeomIntegral 0 1 (n : ℤ) := by
    rw [gammaFactor_zero_zero_div_eq_zero_one n, hp01, renormHypergeomIntegral_def]
    field_simp
  have ht3 : gammaFactor 0 0 (n : ℤ) / (4 * (n : ℝ) + 3) *
      (2 * ((n : ℝ) + 1) * (2 * n + 1) * hypergeomIntegral ((n : ℤ) + 1) 0 ((n : ℤ) + 1)) =
      8 * ((n : ℝ) + 1) * renormHypergeomIntegral 1 0 ((n : ℤ) + 1) := by
    rw [gammaFactor_zero_zero_div_eq_four_mul_one_succ n, hp10, renormHypergeomIntegral_def]
    field_simp; ring
  have hrhs : gammaFactor 0 0 (n : ℤ) / (4 * (n : ℝ) + 3) *
      ((4 * (n : ℝ) + 2) * ProbabilityTheory.beta (1 / 2) ((n : ℝ) + 1)) =
      ProbabilityTheory.beta (2 * (n : ℝ) + 2) (2 * (n : ℝ) + 2) := by
    rw [gammaFactor_zero_zero_div_eq_beta_div n]; field_simp
  linear_combination (gammaFactor 0 0 (n : ℤ) / (4 * (n : ℝ) + 3)) * hbase + ht1 - ht2 + ht3 - hrhs

end Papers.arxiv_2609_26308
