module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Schachermayer, Josef Teichmann,
   Valentin Tissot-Daguette, "An Elementary Proof of the Hambly-Lyons Uniqueness Theorem",
   arXiv:2609.12283, https://arxiv.org/abs/2609.12283. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2609_12283.LevyAreaWinding

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Angular One-Form Formula and Polynomial One-Form Approximation

This module formalizes the Riemann–Stieltjes angular one-form representation of winding numbers
(`two_pi_mul_windingNumberBV_eq_stieltjesIntegral`) and uniform bivariate polynomial one-form
approximation on compact subsets of `ℝ² \ {0}` (`exists_mvPolynomial_approx_on_compact`,
`exists_mvPolynomial_angular_form_approx`, `exists_mvPolynomial_windingNumberBV_ne_zero`), in
standard Lean axioms.

## Main declarations

- `two_pi_mul_windingNumberBV_eq_stieltjesIntegral`: angular one-form formula expressing
  `2 * Real.pi * windingNumberBV` as a Riemann–Stieltjes integral for continuous bounded-variation
  loops.
- `exists_mvPolynomial_approx_on_compact`: Stone–Weierstrass polynomial approximation on compact
  subsets of `ℝ²`.
- `exists_mvPolynomial_angular_form_approx`: uniform polynomial approximation of the angular
  one-form coefficients `x / (x² + y²)` and `-y / (x² + y²)` on compact subsets of `ℝ² \ {0}`.
- `exists_mvPolynomial_windingNumberBV_ne_zero`: nonvanishing polynomial one-form integral for any
  closed continuous bounded-variation planar loop avoiding `0` with nonzero winding number.

## Source correspondence

Citing Walter Schachermayer, Josef Teichmann, and Valentin Tissot-Daguette, *An Elementary Proof of
the Hambly--Lyons Uniqueness Theorem* (`arXiv:2609.12283`,
`hambly_lyons_20260528.tex`):
- Section 2, Equation `\label{eq:LevyvsWinding}` and Section 4, Lemma `\label{lem:subinterval}`:
  `two_pi_mul_windingNumberBV_eq_stieltjesIntegral`, `exists_mvPolynomial_approx_on_compact`,
  `exists_mvPolynomial_angular_form_approx`, `exists_mvPolynomial_windingNumberBV_ne_zero`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2609_12283

private lemma continuous_coord_fin2_wfa (i : Fin 2) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) := by
  refine LipschitzWith.continuous (K := 1) fun x y ↦ ?_
  rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, ENNReal.coe_one, one_mul,
    ← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← PiLp.sub_apply, PiLp.norm_eq_of_L2]
  have hsq : ‖(x - y) i‖ ^ 2 ≤ ∑ j : Fin 2, ‖(x - y) j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j : Fin 2 ↦ ‖(x - y) j‖ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  calc
    ‖(x - y) i‖ = √(‖(x - y) i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(∑ j : Fin 2, ‖(x - y) j‖ ^ 2) := Real.sqrt_le_sqrt hsq

private lemma abs_arctan_sub_self_le_sq (x : ℝ) : |Real.arctan x - x| ≤ x ^ 2 := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.arctan s - s) (-(t ^ 2 / (1 + t ^ 2))) t := by
    intro t
    have h1 := (Real.hasDerivAt_arctan t).sub (hasDerivAt_id t)
    have h2 : -(t ^ 2 / (1 + t ^ 2)) = 1 / (1 + t ^ 2) - 1 := by
      field_simp [(by positivity : 1 + t ^ 2 ≠ 0)]
      ring
    exact h2 ▸ h1
  have hbound : ∀ t ∈ Set.uIcc 0 x, ‖-(t ^ 2 / (1 + t ^ 2))‖ ≤ |x| := by
    intro t ht
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    have ht_le : |t| ≤ |x| := by
      rcases Set.mem_uIcc.mp ht with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]; exact h1
      · rw [abs_of_nonpos h0, abs_of_nonpos (h1.trans h0)]; linarith
    have ht_sq : t ^ 2 ≤ |t| * |x| := by
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_left ht_le (abs_nonneg t)
    calc
      t ^ 2 / (1 + t ^ 2) ≤ (|t| * |x|) / (1 + t ^ 2) :=
        div_le_div_of_nonneg_right ht_sq (by positivity)
      _ = |x| * (|t| / (1 + t ^ 2)) := by ring
      _ ≤ |x| * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          nlinarith [sq_nonneg (|t| - 1), sq_abs t]
      _ = |x| := mul_one _
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hderiv t).hasDerivWithinAt) hbound (convex_uIcc 0 x)
    Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [Real.arctan_zero, sub_zero, Real.norm_eq_abs] at hmvt
  linarith [sq_abs x]

private lemma circle_exp_arctan_div {u v : ℝ} (hu : 0 < u) :
    Circle.exp (Real.arctan (v / u)) =
      unitCircleElem ⟨u, v⟩ (by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith) := by
  apply Circle.ext
  rw [Circle.coe_exp, coe_unitCircleElem]
  have hnorm : ‖(⟨u, v⟩ : ℂ)‖ = √(u ^ 2 + v ^ 2) := Complex.norm_eq_sqrt_sq_add_sq _
  rw [hnorm]
  have hsq_pos : 0 < u ^ 2 + v ^ 2 := by positivity
  have h1 : 1 + (v / u) ^ 2 = (u ^ 2 + v ^ 2) / u ^ 2 := by field_simp [hu.ne']
  have hsqrt : √(1 + (v / u) ^ 2) = √(u ^ 2 + v ^ 2) / u := by
    rw [h1, Real.sqrt_div hsq_pos.le, Real.sqrt_sq hu.le]
  have hcos : Real.cos (Real.arctan (v / u)) = u / √(u ^ 2 + v ^ 2) := by
    rw [Real.cos_arctan, hsqrt, one_div, inv_div]
  have hsin : Real.sin (Real.arctan (v / u)) = v / √(u ^ 2 + v ^ 2) := by
    rw [Real.sin_arctan, hsqrt]
    field_simp [hu.ne', (Real.sqrt_pos.mpr hsq_pos).ne']
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im]

/-- **Angular one-form formula:** for a closed continuous bounded-variation planar loop `γ`
avoiding `z₀ = (x₀, y₀)`, `2π · Wind_{z₀}(γ)` equals the Riemann–Stieltjes integral of
`((x - x₀) dy - (y - y₀) dx) / ((x - x₀)² + (y - y₀)²)` along `γ`. -/
theorem two_pi_mul_windingNumberBV_eq_stieltjesIntegral {γ : I → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsContBV γ) (hclosed : γ 0 = γ 1) (z₀ : ℂ)
    (hz₀ : z₀ ∉ Set.range (toComplex ∘ γ)) :
    2 * Real.pi * (windingNumberBV γ hγ.continuous hclosed z₀ hz₀ : ℝ) =
      stieltjesIntegral
        (fun t ↦ (planarX γ t - z₀.re) /
          ((planarX γ t - z₀.re) ^ 2 + (planarY γ t - z₀.im) ^ 2))
        (planarY γ) 0 1 -
      stieltjesIntegral
        (fun t ↦ (planarY γ t - z₀.im) /
          ((planarX γ t - z₀.re) ^ 2 + (planarY γ t - z₀.im) ^ 2))
        (planarX γ) 0 1 := by
  let w : I → ℂ := fun t ↦ toComplex (γ t) - z₀
  have hw_cont : Continuous w := (continuous_toComplex.comp hγ.continuous).sub continuous_const
  have hw_ne : ∀ t : I, w t ≠ 0 := fun t h ↦ hz₀ ⟨t, sub_eq_zero.mp h⟩
  obtain ⟨ρ, ⟨t_min, rfl⟩, ht_min⟩ :=
    (isCompact_range (continuous_norm.comp hw_cont)).exists_isLeast (range_nonempty _)
  have hρ_pos : 0 < ‖w t_min‖ := norm_pos_iff.mpr (hw_ne t_min)
  have hρ_le : ∀ t : I, ‖w t_min‖ ≤ ‖w t‖ := fun t ↦ ht_min ⟨t, rfl⟩
  let fx : ℝ → ℝ := fun t ↦ (planarX γ t - z₀.re) /
    ((planarX γ t - z₀.re) ^ 2 + (planarY γ t - z₀.im) ^ 2)
  let fy : ℝ → ℝ := fun t ↦ (planarY γ t - z₀.im) /
    ((planarX γ t - z₀.re) ^ 2 + (planarY γ t - z₀.im) ^ 2)
  have hden_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < (planarX γ t - z₀.re) ^ 2 + (planarY γ t - z₀.im) ^ 2 := by
    intro t ht
    let s : I := ⟨t, ht⟩
    have hnorm : ‖w s‖ ^ 2 = (planarX γ t - z₀.re) ^ 2 + (planarY γ t - z₀.im) ^ 2 := by
      have h1 : planarX γ t = (toComplex (γ s)).re := planarX_apply γ s
      have h2 : planarY γ t = (toComplex (γ s)).im := planarY_apply γ s
      rw [h1, h2, Complex.sq_norm, Complex.normSq_apply]
      dsimp [w]
      ring
    rw [← hnorm]
    exact sq_pos_of_pos (norm_pos_iff.mpr (hw_ne s))
  have hx_cont : ContinuousOn (planarX γ) (Set.Icc 0 1) :=
    (continuous_planarX hγ.continuous).continuousOn
  have hy_cont : ContinuousOn (planarY γ) (Set.Icc 0 1) :=
    (continuous_planarY hγ.continuous).continuousOn
  have hfx_cont : ContinuousOn fx (Set.Icc 0 1) :=
    ((hx_cont.sub continuousOn_const).div
      (((hx_cont.sub continuousOn_const).pow 2).add
        ((hy_cont.sub continuousOn_const).pow 2))
      fun t ht ↦ (hden_pos t ht).ne')
  have hfy_cont : ContinuousOn fy (Set.Icc 0 1) :=
    ((hy_cont.sub continuousOn_const).div
      (((hx_cont.sub continuousOn_const).pow 2).add
        ((hy_cont.sub continuousOn_const).pow 2))
      fun t ht ↦ (hden_pos t ht).ne')
  have hS_x := tendsto_stieltjesSum_uniform zero_le_one hfx_cont hγ.isContBVOn_planarY
  have hS_y := tendsto_stieltjesSum_uniform zero_le_one hfy_cont hγ.isContBVOn_planarX
  have hS_diff : Tendsto (fun n : ℕ ↦
      ∑ k ∈ Finset.range n,
        (fx (0 + (k : ℝ) * (1 - 0) / (n : ℝ)) *
          (planarY γ (0 + ((k + 1 : ℕ) : ℝ) * (1 - 0) / (n : ℝ)) -
            planarY γ (0 + (k : ℝ) * (1 - 0) / (n : ℝ))) -
        fy (0 + (k : ℝ) * (1 - 0) / (n : ℝ)) *
          (planarX γ (0 + ((k + 1 : ℕ) : ℝ) * (1 - 0) / (n : ℝ)) -
            planarX γ (0 + (k : ℝ) * (1 - 0) / (n : ℝ)))))
      Filter.atTop (𝓝 (stieltjesIntegral fx (planarY γ) 0 1 -
        stieltjesIntegral fy (planarX γ) 0 1)) := by
    simpa only [Finset.sum_sub_distrib] using hS_x.sub hS_y
  obtain ⟨θ, hθ⟩ := Circle.exists_lift (unitLoop γ hγ.continuous hclosed z₀ hz₀)
  have hθ_deg : θ 1 - θ 0 =
      2 * Real.pi * (windingNumberBV γ hγ.continuous hclosed z₀ hz₀ : ℝ) := by
    have hsub := Circle.sub_eq_degree_mul (unitLoop γ hγ.continuous hclosed z₀ hz₀) θ.continuous hθ
    rw [windingNumberBV_def]
    linarith [hsub]
  have hconv : Tendsto (fun n : ℕ ↦
      ∑ k ∈ Finset.range n,
        (fx (0 + (k : ℝ) * (1 - 0) / (n : ℝ)) *
          (planarY γ (0 + ((k + 1 : ℕ) : ℝ) * (1 - 0) / (n : ℝ)) -
            planarY γ (0 + (k : ℝ) * (1 - 0) / (n : ℝ))) -
        fy (0 + (k : ℝ) * (1 - 0) / (n : ℝ)) *
          (planarX γ (0 + ((k + 1 : ℕ) : ℝ) * (1 - 0) / (n : ℝ)) -
            planarX γ (0 + (k : ℝ) * (1 - 0) / (n : ℝ)))))
      Filter.atTop (𝓝 (θ 1 - θ 0)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let V : ℝ := (eVariationOn γ Set.univ).toReal
    have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
    let η : ℝ := min (‖w t_min‖ / 2) (ε * ‖w t_min‖ ^ 2 / (6 * (V + 1)))
    have hη_pos : 0 < η := lt_min (half_pos hρ_pos) (by positivity)
    obtain ⟨δ₁, hδ₁, hunif_w⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hw_cont) η hη_pos
    obtain ⟨δ₂, hδ₂, hunif_θ⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous θ.continuous) 1 zero_lt_one
    let δ : ℝ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
    filter_upwards [Filter.eventually_ge_atTop 1,
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0)).eventually
        (gt_mem_nhds hδ_pos)] with n hn hmesh
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    let s : ℕ → I := fun k ↦
      ⟨min ((k : ℝ) / (n : ℝ)) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
    have hs_val : ∀ k ≤ n, (s k : ℝ) = (k : ℝ) / (n : ℝ) := fun k hk ↦
      min_eq_left ((div_le_one hn_pos).mpr (Nat.cast_le.mpr hk))
    have hs0 : s 0 = 0 := by ext; simp [s]
    have hsn : s n = 1 := by ext; simp [s, div_self hn_ne]
    have htel : θ 1 - θ 0 = ∑ k ∈ Finset.range n, (θ (s (k + 1)) - θ (s k)) := by
      rw [Finset.sum_range_sub (fun k ↦ θ (s k)), hsn, hs0]
    rw [Real.dist_eq, htel, ← Finset.sum_sub_distrib]
    have hcell : ∀ k ∈ Finset.range n,
        |(fx (0 + (k : ℝ) * (1 - 0) / (n : ℝ)) *
            (planarY γ (0 + ((k + 1 : ℕ) : ℝ) * (1 - 0) / (n : ℝ)) -
              planarY γ (0 + (k : ℝ) * (1 - 0) / (n : ℝ))) -
          fy (0 + (k : ℝ) * (1 - 0) / (n : ℝ)) *
            (planarX γ (0 + ((k + 1 : ℕ) : ℝ) * (1 - 0) / (n : ℝ)) -
              planarX γ (0 + (k : ℝ) * (1 - 0) / (n : ℝ)))) -
          (θ (s (k + 1)) - θ (s k))| ≤
        (6 * η / ‖w t_min‖ ^ 2) * dist (γ (s (k + 1))) (γ (s k)) := by
      intro k hk
      have hk' : k < n := Finset.mem_range.mp hk
      have hdist_s : dist (s (k + 1)) (s k) < δ := by
        have hstep : ((k + 1 : ℕ) : ℝ) / (n : ℝ) - (k : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
          push_cast; ring
        rw [Subtype.dist_eq, hs_val (k + 1) hk', hs_val k hk'.le, Real.dist_eq, hstep,
          abs_of_nonneg (by positivity)]
        exact hmesh
      have hdw_lt : ‖w (s (k + 1)) - w (s k)‖ < η := by
        simpa [dist_eq_norm] using hunif_w (lt_of_lt_of_le hdist_s (min_le_left _ _))
      have hdθ_lt : |θ (s (k + 1)) - θ (s k)| < 1 := by
        simpa [Real.dist_eq] using hunif_θ (lt_of_lt_of_le hdist_s (min_le_right _ _))
      have hwk_ge : ‖w t_min‖ ≤ ‖w (s k)‖ := hρ_le (s k)
      have hwk_pos : 0 < ‖w (s k)‖ := lt_of_lt_of_le hρ_pos hwk_ge
      let q : ℂ := w (s (k + 1)) / w (s k)
      have hq_sub_one : ‖q - 1‖ = ‖w (s (k + 1)) - w (s k)‖ / ‖w (s k)‖ := by
        dsimp [q]
        rw [div_sub_one (hw_ne (s k)), norm_div]
      have hq_lt_half : ‖q - 1‖ < 1 / 2 := by
        rw [hq_sub_one, div_lt_iff₀ hwk_pos]
        calc
          ‖w (s (k + 1)) - w (s k)‖ < η := hdw_lt
          _ ≤ ‖w t_min‖ / 2 := min_le_left _ _
          _ ≤ (1 / 2) * ‖w (s k)‖ := by linarith
      have hu_pos : 1 / 2 < q.re := by
        have hre : |q.re - 1| ≤ ‖q - 1‖ := by
          simpa using Complex.abs_re_le_norm (q - 1)
        rcases abs_lt.mp (hre.trans_lt hq_lt_half) with ⟨hlo, _⟩
        norm_num at hlo
        linarith
      have hexp_eq : Circle.exp (θ (s (k + 1)) - θ (s k)) =
          Circle.exp (Real.arctan (q.im / q.re)) := by
        rw [Circle.exp_sub, hθ (s (k + 1)), hθ (s k),
          circle_exp_arctan_div (by linarith : 0 < q.re)]
        apply Circle.ext
        rw [Circle.coe_div, unitLoop_apply, unitLoop_apply, coe_unitCircleElem,
          coe_unitCircleElem, coe_unitCircleElem]
        let n1 : ℂ := ↑‖w (s (k + 1))‖
        let n2 : ℂ := ↑‖w (s k)‖
        let nq : ℂ := ↑‖w (s (k + 1)) / w (s k)‖
        change (w (s (k + 1)) / n1) / (w (s k) / n2) = (w (s (k + 1)) / w (s k)) / nq
        have hndiv : nq = n1 / n2 := by
          dsimp [nq, n1, n2]
          rw [norm_div, Complex.ofReal_div]
        rw [hndiv]
        have h1 : n1 ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hw_ne (s (k + 1))))
        have h2 : n2 ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hw_ne (s k)))
        field_simp [hw_ne (s k), h1, h2]
      have hIoc1 : θ (s (k + 1)) - θ (s k) ∈ Set.Ioc (-Real.pi) Real.pi := by
        have hpi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
        rcases abs_lt.mp hdθ_lt with ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩
      have hIoc2 : Real.arctan (q.im / q.re) ∈ Set.Ioc (-Real.pi) Real.pi := by
        have hpi2 : Real.pi / 2 < Real.pi := half_lt_self Real.pi_pos
        exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan (q.im / q.re)],
          by linarith [Real.arctan_lt_pi_div_two (q.im / q.re)]⟩
      have hdθ_eq : θ (s (k + 1)) - θ (s k) = Real.arctan (q.im / q.re) :=
        Circle.exp_injOn_Ioc (by linarith [Real.pi_pos]) hIoc1 hIoc2 hexp_eq
      have hSk_eq :
          fx (0 + (k : ℝ) * (1 - 0) / (n : ℝ)) *
            (planarY γ (0 + ((k + 1 : ℕ) : ℝ) * (1 - 0) / (n : ℝ)) -
              planarY γ (0 + (k : ℝ) * (1 - 0) / (n : ℝ))) -
          fy (0 + (k : ℝ) * (1 - 0) / (n : ℝ)) *
            (planarX γ (0 + ((k + 1 : ℕ) : ℝ) * (1 - 0) / (n : ℝ)) -
              planarX γ (0 + (k : ℝ) * (1 - 0) / (n : ℝ))) = q.im := by
        have h1 : 0 + (k : ℝ) * (1 - 0) / (n : ℝ) = (s k : ℝ) := by
          rw [hs_val k hk'.le]; ring
        have h2 : 0 + ((k + 1 : ℕ) : ℝ) * (1 - 0) / (n : ℝ) = (s (k + 1) : ℝ) := by
          rw [hs_val (k + 1) hk']; ring
        rw [h1, h2]
        dsimp [fx, fy, q, w]
        rw [planarX_apply, planarX_apply, planarY_apply, planarY_apply,
          Complex.div_im, Complex.normSq_apply]
        simp only [toComplex_re, toComplex_im, Complex.sub_re, Complex.sub_im]
        field_simp [(hden_pos (s k) (s k).2).ne']
        ring
      rw [hSk_eq, hdθ_eq]
      have hqim_le : |q.im| ≤ ‖q - 1‖ := by
        have h := Complex.abs_im_le_norm (q - 1)
        simpa using h
      have hqre_le : |q.re - 1| ≤ ‖q - 1‖ := by
        have h := Complex.abs_re_le_norm (q - 1)
        simpa using h
      have hq_norm_le : ‖q - 1‖ ≤ η / ‖w t_min‖ := by
        rw [hq_sub_one]
        exact div_le_div₀ hη_pos.le hdw_lt.le hρ_pos hwk_ge
      have hq_norm_dist : ‖q - 1‖ ≤ dist (γ (s (k + 1))) (γ (s k)) / ‖w t_min‖ := by
        rw [hq_sub_one]
        have hdist_eq : ‖w (s (k + 1)) - w (s k)‖ = dist (γ (s (k + 1))) (γ (s k)) := by
          dsimp [w]
          rw [sub_sub_sub_cancel_right, ← toComplex_sub, norm_toComplex, dist_eq_norm]
        rw [hdist_eq]
        exact div_le_div₀ dist_nonneg le_rfl hρ_pos hwk_ge
      have hratio_le : |q.im / q.re| ≤ 2 * ‖q - 1‖ := by
        rw [abs_div, abs_of_pos (by linarith : 0 < q.re), div_le_iff₀ (by linarith : 0 < q.re)]
        nlinarith [hqim_le, norm_nonneg (q - 1)]
      have hpart1 : |Real.arctan (q.im / q.re) - q.im / q.re| ≤
          (4 * η / ‖w t_min‖ ^ 2) * dist (γ (s (k + 1))) (γ (s k)) := by
        calc
          |Real.arctan (q.im / q.re) - q.im / q.re|
            ≤ (q.im / q.re) ^ 2 := abs_arctan_sub_self_le_sq _
          _ = |q.im / q.re| * |q.im / q.re| := by rw [← sq_abs, sq]
          _ ≤ (2 * ‖q - 1‖) * (2 * ‖q - 1‖) := by gcongr
          _ = 4 * ‖q - 1‖ * ‖q - 1‖ := by ring
          _ ≤ 4 * (η / ‖w t_min‖) * (dist (γ (s (k + 1))) (γ (s k)) / ‖w t_min‖) := by
              gcongr
          _ = (4 * η / ‖w t_min‖ ^ 2) * dist (γ (s (k + 1))) (γ (s k)) := by ring
      have hpart2 : |q.im / q.re - q.im| ≤
          (2 * η / ‖w t_min‖ ^ 2) * dist (γ (s (k + 1))) (γ (s k)) := by
        have hrew : q.im / q.re - q.im = (q.im / q.re) * (1 - q.re) := by
          field_simp [(by linarith : (0 : ℝ) < q.re).ne']
        rw [hrew, abs_mul, abs_sub_comm]
        calc
          |q.im / q.re| * |q.re - 1|
            ≤ (2 * ‖q - 1‖) * ‖q - 1‖ := by gcongr
          _ = 2 * ‖q - 1‖ * ‖q - 1‖ := by ring
          _ ≤ 2 * (η / ‖w t_min‖) * (dist (γ (s (k + 1))) (γ (s k)) / ‖w t_min‖) := by
              gcongr
          _ = (2 * η / ‖w t_min‖ ^ 2) * dist (γ (s (k + 1))) (γ (s k)) := by ring
      have hsub_tri : |Real.arctan (q.im / q.re) - q.im| ≤
          |Real.arctan (q.im / q.re) - q.im / q.re| + |q.im / q.re - q.im| :=
        abs_sub_le _ _ _
      have hcoeff :
          (4 * η / ‖w t_min‖ ^ 2) * dist (γ (s (k + 1))) (γ (s k)) +
            (2 * η / ‖w t_min‖ ^ 2) * dist (γ (s (k + 1))) (γ (s k)) =
          (6 * η / ‖w t_min‖ ^ 2) * dist (γ (s (k + 1))) (γ (s k)) := by ring
      rw [abs_sub_comm]
      linarith
    have hs_mono : Monotone s := fun i j hij ↦ by
      dsimp [s]
      exact Subtype.mk_le_mk.mpr (min_le_min_right 1 (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr hij) hn_pos.le))
    have hvar_sum : ∑ k ∈ Finset.range n, dist (γ (s (k + 1))) (γ (s k)) ≤ V := by
      have h1 : ENNReal.ofReal (∑ k ∈ Finset.range n, dist (γ (s (k + 1))) (γ (s k))) ≤
          eVariationOn γ Set.univ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg]
        simp_rw [← edist_dist]
        exact eVariationOn.sum_le (f := γ) hs_mono fun _ ↦ Set.mem_univ _
      exact (ENNReal.ofReal_le_iff_le_toReal hγ.boundedVariationOn).mp h1
    calc
      |∑ k ∈ Finset.range n,
          ((fx (0 + (k : ℝ) * (1 - 0) / (n : ℝ)) *
              (planarY γ (0 + ((k + 1 : ℕ) : ℝ) * (1 - 0) / (n : ℝ)) -
                planarY γ (0 + (k : ℝ) * (1 - 0) / (n : ℝ))) -
            fy (0 + (k : ℝ) * (1 - 0) / (n : ℝ)) *
              (planarX γ (0 + ((k + 1 : ℕ) : ℝ) * (1 - 0) / (n : ℝ)) -
                planarX γ (0 + (k : ℝ) * (1 - 0) / (n : ℝ)))) -
            (θ (s (k + 1)) - θ (s k)))|
        ≤ ∑ k ∈ Finset.range n,
            |(fx (0 + (k : ℝ) * (1 - 0) / (n : ℝ)) *
                (planarY γ (0 + ((k + 1 : ℕ) : ℝ) * (1 - 0) / (n : ℝ)) -
                  planarY γ (0 + (k : ℝ) * (1 - 0) / (n : ℝ))) -
              fy (0 + (k : ℝ) * (1 - 0) / (n : ℝ)) *
                (planarX γ (0 + ((k + 1 : ℕ) : ℝ) * (1 - 0) / (n : ℝ)) -
                  planarX γ (0 + (k : ℝ) * (1 - 0) / (n : ℝ)))) -
              (θ (s (k + 1)) - θ (s k))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range n,
            (6 * η / ‖w t_min‖ ^ 2) * dist (γ (s (k + 1))) (γ (s k)) :=
          Finset.sum_le_sum hcell
      _ = (6 * η / ‖w t_min‖ ^ 2) * ∑ k ∈ Finset.range n, dist (γ (s (k + 1))) (γ (s k)) := by
          rw [Finset.mul_sum]
      _ ≤ (6 * η / ‖w t_min‖ ^ 2) * V := by gcongr
      _ ≤ (6 * (ε * ‖w t_min‖ ^ 2 / (6 * (V + 1))) / ‖w t_min‖ ^ 2) * V := by
          gcongr
          exact min_le_right _ _
      _ = ε * (V / (V + 1)) := by
          field_simp [hρ_pos.ne', (by positivity : V + 1 ≠ 0)]
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  rw [← hθ_deg]
  exact tendsto_nhds_unique hconv hS_diff

/-! ### Polynomial one-form approximation on compact subsets of `ℝ² \ {0}` -/

/-- Uniform approximation of any continuous function on a compact subset `K ⊂ ℝ²` by bivariate
polynomials `MvPolynomial (Fin 2) ℝ`. -/
theorem exists_mvPolynomial_approx_on_compact {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsCompact K) (f : C(EuclideanSpace ℝ (Fin 2), ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin 2) ℝ,
      ∀ x ∈ K, |MvPolynomial.eval (fun i ↦ x i) P - f x| < ε := by
  let evalAlg : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] C(EuclideanSpace ℝ (Fin 2), ℝ) :=
    MvPolynomial.aeval fun i : Fin 2 ↦ ⟨fun x : EuclideanSpace ℝ (Fin 2) ↦ x i,
      continuous_coord_fin2_wfa i⟩
  have heval_apply : ∀ (P : MvPolynomial (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      evalAlg P x = MvPolynomial.eval (fun i ↦ x i) P := by
    intro P x
    have hcomm : (ContinuousMap.evalAlgHom ℝ ℝ x).comp evalAlg =
        MvPolynomial.aeval (fun i : Fin 2 ↦ x i) := by
      ext i
      simp [evalAlg]
    exact DFunLike.congr_fun hcomm P
  have hsep : evalAlg.range.SeparatesPoints := by
    intro x y hxy
    have hcoord : ∃ i : Fin 2, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (PiLp.ext hall)
    obtain ⟨i, hi⟩ := hcoord
    refine ⟨evalAlg (MvPolynomial.X i),
      ⟨evalAlg (MvPolynomial.X i), AlgHom.mem_range_self evalAlg (MvPolynomial.X i), rfl⟩, ?_⟩
    simpa [evalAlg] using hi
  obtain ⟨g, ⟨P, rfl⟩, hP⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hsep f hK hε
  refine ⟨P, fun x hx ↦ ?_⟩
  rw [← heval_apply, ← Real.norm_eq_abs]
  exact hP x hx

/-- On any compact subset `K ⊂ ℝ²` avoiding the origin, the angular one-form coefficients
`x / (x² + y²)` and `-y / (x² + y²)` are uniformly approximated on `K` by bivariate
polynomials. -/
theorem exists_mvPolynomial_angular_form_approx {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsCompact K) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ P Q : MvPolynomial (Fin 2) ℝ,
      (∀ x ∈ K, |MvPolynomial.eval (fun i ↦ x i) P - x 0 / (x 0 ^ 2 + x 1 ^ 2)| < ε) ∧
      (∀ x ∈ K, |MvPolynomial.eval (fun i ↦ x i) Q - (-x 1 / (x 0 ^ 2 + x 1 ^ 2))| < ε) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, 0, by simp, by simp⟩
  let rSq : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2 + x 1 ^ 2
  have hrSq_cont : Continuous rSq :=
    ((continuous_coord_fin2_wfa 0).pow 2).add ((continuous_coord_fin2_wfa 1).pow 2)
  obtain ⟨m, ⟨x_min, hx_min, rfl⟩, hm⟩ :=
    (hK.image hrSq_cont).exists_isLeast
      (hKne.image (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 + x 1 ^ 2))
  have hm_pos : 0 < rSq x_min := by
    by_contra hle
    push Not at hle
    have h0_eq : x_min 0 = 0 := by nlinarith [sq_nonneg (x_min 0), sq_nonneg (x_min 1)]
    have h1_eq : x_min 1 = 0 := by nlinarith [sq_nonneg (x_min 0), sq_nonneg (x_min 1)]
    have hx0 : x_min = 0 := by
      ext i
      fin_cases i <;> assumption
    exact h0 (hx0 ▸ hx_min)
  let den : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ max (rSq x) (rSq x_min)
  have hden_cont : Continuous den := hrSq_cont.max continuous_const
  have hden_ne : ∀ x, den x ≠ 0 := fun x ↦ (lt_of_lt_of_le hm_pos (le_max_right _ _)).ne'
  have hden_eq : ∀ x ∈ K, den x = x 0 ^ 2 + x 1 ^ 2 := fun x hx ↦
    max_eq_left (hm ⟨x, hx, rfl⟩)
  let fP : C(EuclideanSpace ℝ (Fin 2), ℝ) :=
    ⟨fun x ↦ x 0 / den x, (continuous_coord_fin2_wfa 0).div hden_cont hden_ne⟩
  let fQ : C(EuclideanSpace ℝ (Fin 2), ℝ) :=
    ⟨fun x ↦ -x 1 / den x, (continuous_coord_fin2_wfa 1).neg.div hden_cont hden_ne⟩
  obtain ⟨P, hP⟩ := exists_mvPolynomial_approx_on_compact hK fP hε
  obtain ⟨Q, hQ⟩ := exists_mvPolynomial_approx_on_compact hK fQ hε
  refine ⟨P, Q, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h := hP x hx
    dsimp [fP] at h
    rwa [hden_eq x hx] at h
  · have h := hQ x hx
    dsimp [fQ] at h
    rwa [hden_eq x hx] at h

/-- If a closed continuous bounded-variation planar loop `γ` avoids `0` and has nonzero winding
number around `0`, then there exist bivariate polynomials `P, Q : MvPolynomial (Fin 2) ℝ` such that
`∫_0^1 P(γ_t) dγ²_t + ∫_0^1 Q(γ_t) dγ¹_t ≠ 0`. -/
theorem exists_mvPolynomial_windingNumberBV_ne_zero {γ : I → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsContBV γ) (hclosed : γ 0 = γ 1)
    (hz₀ : (0 : ℂ) ∉ Set.range (toComplex ∘ γ))
    (hwind : windingNumberBV γ hγ.continuous hclosed 0 hz₀ ≠ 0) :
    ∃ P Q : MvPolynomial (Fin 2) ℝ,
      stieltjesIntegral (fun t ↦ MvPolynomial.eval ![planarX γ t, planarY γ t] P)
        (planarY γ) 0 1 +
      stieltjesIntegral (fun t ↦ MvPolynomial.eval ![planarX γ t, planarY γ t] Q)
        (planarX γ) 0 1 ≠ 0 := by
  have h0K : (0 : EuclideanSpace ℝ (Fin 2)) ∉ Set.range γ := by
    rintro ⟨t, ht⟩
    exact hz₀ ⟨t, by simp [ht]⟩
  let V : ℝ := (eVariationOn γ Set.univ).toReal
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  let ε : ℝ := Real.pi / (V + 1)
  have hε_pos : 0 < ε := div_pos Real.pi_pos (by positivity)
  obtain ⟨P, Q, hP, hQ⟩ :=
    exists_mvPolynomial_angular_form_approx (isCompact_range hγ.continuous) h0K hε_pos
  refine ⟨P, Q, fun heq ↦ ?_⟩
  let fP : ℝ → ℝ := fun t ↦ MvPolynomial.eval ![planarX γ t, planarY γ t] P
  let fQ : ℝ → ℝ := fun t ↦ MvPolynomial.eval ![planarX γ t, planarY γ t] Q
  let gP : ℝ → ℝ := fun t ↦ planarX γ t / (planarX γ t ^ 2 + planarY γ t ^ 2)
  let gQ : ℝ → ℝ := fun t ↦ -planarY γ t / (planarX γ t ^ 2 + planarY γ t ^ 2)
  have hden_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < planarX γ t ^ 2 + planarY γ t ^ 2 := by
    intro t ht
    let s : I := ⟨t, ht⟩
    have hs : (s : ℝ) = t := rfl
    have hne : γ s ≠ 0 := fun h ↦ h0K ⟨s, h⟩
    have hnorm : ‖γ s‖ ^ 2 = planarX γ t ^ 2 + planarY γ t ^ 2 := by
      rw [← hs, planarX_apply, planarY_apply, PiLp.norm_eq_of_L2,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [← hnorm]
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hx_cont : ContinuousOn (planarX γ) (Set.Icc 0 1) :=
    (continuous_planarX hγ.continuous).continuousOn
  have hy_cont : ContinuousOn (planarY γ) (Set.Icc 0 1) :=
    (continuous_planarY hγ.continuous).continuousOn
  have hgP_cont : ContinuousOn gP (Set.Icc 0 1) :=
    hx_cont.div
      ((hx_cont.pow 2).add (hy_cont.pow 2))
      fun t ht ↦ (hden_pos t ht).ne'
  have hgQ_cont : ContinuousOn gQ (Set.Icc 0 1) :=
    hy_cont.neg.div
      ((hx_cont.pow 2).add (hy_cont.pow 2))
      fun t ht ↦ (hden_pos t ht).ne'
  have heval_cont : ∀ R : MvPolynomial (Fin 2) ℝ,
      Continuous (fun t : ℝ ↦ MvPolynomial.eval ![planarX γ t, planarY γ t] R) := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.eval_C]
      exact continuous_const
    | add p q hp hq =>
      simp only [MvPolynomial.eval_add]
      exact hp.add hq
    | mul_X p i hp =>
      simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
      fin_cases i
      · exact hp.mul (continuous_planarX hγ.continuous)
      · exact hp.mul (continuous_planarY hγ.continuous)
  have hvarX : (eVariationOn (planarX γ) (Set.Icc 0 1)).toReal ≤ V :=
    ENNReal.toReal_mono hγ.boundedVariationOn (eVariationOn_planarX_le γ)
  have hvarY : (eVariationOn (planarY γ) (Set.Icc 0 1)).toReal ≤ V :=
    ENNReal.toReal_mono hγ.boundedVariationOn (eVariationOn_planarY_le γ)
  have hbP : |stieltjesIntegral fP (planarY γ) 0 1 - stieltjesIntegral gP (planarY γ) 0 1| ≤
      ε * V := by
    rw [← stieltjesIntegral_sub_left (heval_cont P).continuousOn hgP_cont]
    refine (abs_stieltjesIntegral_le zero_le_one hγ.isContBVOn_planarY fun t ht ↦ ?_).trans
      (mul_le_mul_of_nonneg_left hvarY hε_pos.le)
    let s : I := ⟨t, ht⟩
    have hs : (s : ℝ) = t := rfl
    have heval : ![planarX γ t, planarY γ t] = fun i : Fin 2 ↦ γ s i := by
      ext i
      fin_cases i
      · change planarX γ (s : ℝ) = γ s 0
        exact planarX_apply γ s
      · change planarY γ (s : ℝ) = γ s 1
        exact planarY_apply γ s
    have h0 : planarX γ t = γ s 0 := by rw [← hs, planarX_apply]
    have h1 : planarY γ t = γ s 1 := by rw [← hs, planarY_apply]
    have h := hP (γ s) (mem_range_self s)
    dsimp [fP, gP]
    rw [heval, h0, h1]
    exact h.le
  have hbQ : |stieltjesIntegral fQ (planarX γ) 0 1 - stieltjesIntegral gQ (planarX γ) 0 1| ≤
      ε * V := by
    rw [← stieltjesIntegral_sub_left (heval_cont Q).continuousOn hgQ_cont]
    refine (abs_stieltjesIntegral_le zero_le_one hγ.isContBVOn_planarX fun t ht ↦ ?_).trans
      (mul_le_mul_of_nonneg_left hvarX hε_pos.le)
    let s : I := ⟨t, ht⟩
    have hs : (s : ℝ) = t := rfl
    have heval : ![planarX γ t, planarY γ t] = fun i : Fin 2 ↦ γ s i := by
      ext i
      fin_cases i
      · change planarX γ (s : ℝ) = γ s 0
        exact planarX_apply γ s
      · change planarY γ (s : ℝ) = γ s 1
        exact planarY_apply γ s
    have h0 : planarX γ t = γ s 0 := by rw [← hs, planarX_apply]
    have h1 : planarY γ t = γ s 1 := by rw [← hs, planarY_apply]
    have h := hQ (γ s) (mem_range_self s)
    dsimp [fQ, gQ]
    rw [heval, h0, h1]
    exact h.le
  have hwind_eq : 2 * Real.pi * (windingNumberBV γ hγ.continuous hclosed 0 hz₀ : ℝ) =
      stieltjesIntegral gP (planarY γ) 0 1 + stieltjesIntegral gQ (planarX γ) 0 1 := by
    have h := two_pi_mul_windingNumberBV_eq_stieltjesIntegral hγ hclosed 0 hz₀
    have hgQ_rew : gQ = fun t ↦ (-1 : ℝ) * (planarY γ t / (planarX γ t ^ 2 + planarY γ t ^ 2)) := by
      ext t; dsimp [gQ]; ring
    rw [hgQ_rew, stieltjesIntegral_smul_left]
    simp only [Complex.zero_re, Complex.zero_im, sub_zero] at h
    linarith
  have hsmall : |2 * Real.pi * (windingNumberBV γ hγ.continuous hclosed 0 hz₀ : ℝ)| <
      2 * Real.pi := by
    rw [hwind_eq]
    have hrew : stieltjesIntegral gP (planarY γ) 0 1 + stieltjesIntegral gQ (planarX γ) 0 1 =
        (stieltjesIntegral fP (planarY γ) 0 1 + stieltjesIntegral fQ (planarX γ) 0 1) -
        ((stieltjesIntegral fP (planarY γ) 0 1 - stieltjesIntegral gP (planarY γ) 0 1) +
          (stieltjesIntegral fQ (planarX γ) 0 1 - stieltjesIntegral gQ (planarX γ) 0 1)) := by
      ring
    rw [hrew, heq, zero_sub, abs_neg]
    calc
      |(stieltjesIntegral fP (planarY γ) 0 1 - stieltjesIntegral gP (planarY γ) 0 1) +
          (stieltjesIntegral fQ (planarX γ) 0 1 - stieltjesIntegral gQ (planarX γ) 0 1)|
        ≤ |stieltjesIntegral fP (planarY γ) 0 1 - stieltjesIntegral gP (planarY γ) 0 1| +
            |stieltjesIntegral fQ (planarX γ) 0 1 - stieltjesIntegral gQ (planarX γ) 0 1| :=
          abs_add_le _ _
      _ ≤ ε * V + ε * V := add_le_add hbP hbQ
      _ = 2 * Real.pi * (V / (V + 1)) := by dsimp [ε]; ring
      _ < 2 * Real.pi := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [Real.pi_pos]
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
    mul_lt_iff_lt_one_right (by positivity : 0 < 2 * Real.pi), ← Int.cast_abs] at hsmall
  have habs_lt : |(windingNumberBV γ hγ.continuous hclosed 0 hz₀)| < 1 := by exact_mod_cast hsmall
  exact hwind (abs_lt.mp habs_lt |> fun ⟨h1, h2⟩ ↦ by omega)

end Papers.arxiv_2609_12283
