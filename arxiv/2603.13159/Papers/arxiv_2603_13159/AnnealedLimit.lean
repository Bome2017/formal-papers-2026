module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Catanzaro, Remco van der Hofstad,
   Diego Garlaschelli, "Clustering without geometry in sparse networks with independent edges",
   arXiv:2603.13159, https://arxiv.org/abs/2603.13159v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13159.AnnealedDegreeCount

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-! # Asymptotic Limit of the Annealed Clustering Function

Formalizes Theorem 1 (`app:firstMoments`, lines 513–547 of
`draft_short.tex`) for the multi-scale model (MSM)
of Catanzaro–van der Hofstad–Garlaschelli (`arXiv:2603.13159`).

## Main declarations

* `triangleTripleProb_nonneg`, `triangleTripleProb_le_one`, `triangleTripleProb_mono`:
  elementary bounds and monotonicity in weight `w ≥ 0` for the conditional triangle probability.
* `tendsto_rescaled_triangleTripleProb`: rescaled convergence
  `n * triangleTripleProb n α (w_n) → a^2 barC(a)` whenever `w_n n^{-1/(2α)} → a^{1/α} τ_α`
  (equations (S32)–(S35)).
* `tendsto_annealedClusteringFn`, `tendsto_annealedClusteringFn_floor`: convergence of the
  annealed clustering function `barC_n(k_n) → barC(a)` for `k_n / √n → a > 0` and specifically
  `k_n = ⌊a √n⌋` (Theorem 1, equation `eq:analytical_clustering_app`).

## Source correspondence

* Supplementary Information Section I (`app:firstMoments`), Theorem 1
  (`eq:analytical_clustering_app`), equations (S30)–(S35) in
  `draft_short.tex`.

## Formalization Notes

* In equation (S29), `draft_short.tex` retains an extra factor of `α` when substituting
  `dw = z^{(1 - α)/α} Γ(1 - α)^{-1/α} dz` into `α w^{-(α + 1)} dw = Γ(1 - α) z^{-2} dz`, giving
  `(k_n^2 / n) 𝔼[N_{k_n}] → Γ(1 - α)` rather than `α Γ(1 - α)`; the factor cancels in the
  ratio `barC_n(k_n)` of Theorem 1.
-/

public section

open scoped Topology
open MeasureTheory Real Set Filter ProbabilityTheory

namespace Papers.arxiv_2603_13159

/-! ### Part 1: Triangle Triple Probability Bounds, Monotonicity, and Rescaling -/

private lemma one_sub_exp_neg_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 1 - Real.exp (-x) := by
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)]

private lemma integrableOn_singleFactor_local {α c : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ (1 - Real.exp (-(c * x))) * x ^ (-(α + 1))) (Ioi (0 : ℝ)) := by
  have h1 : IntegrableOn (fun t : ℝ ↦ (1 - Real.exp (-t)) * (α * t ^ (-(α + 1))))
      (Ioi (c * 0)) := by
    simpa [mul_zero] using integrableOn_one_sub_exp_mul_rpow_Ioi hα0 hα1
  have h2 : IntegrableOn
      (fun x : ℝ ↦ (1 - Real.exp (-(c * x))) * (α * (c * x) ^ (-(α + 1)))) (Ioi (0 : ℝ)) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun t : ℝ ↦ (1 - Real.exp (-t)) * (α * t ^ (-(α + 1)))) 0 hc).mpr h1
  have hconst : α * c ^ (-(α + 1)) ≠ 0 := mul_ne_zero hα0.ne' (rpow_pos_of_pos hc _).ne'
  have h3 : IntegrableOn
      (fun x : ℝ ↦ (α * c ^ (-(α + 1)))⁻¹ *
        ((1 - Real.exp (-(c * x))) * (α * (c * x) ^ (-(α + 1)))))
      (Ioi (0 : ℝ)) := h2.const_mul (α * c ^ (-(α + 1)))⁻¹
  refine h3.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [mul_rpow hc.le hx.le]
  field_simp [hconst]

private lemma measurable_rescaledKernel (α c_val : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦ α ^ 2 *
      ((1 - Real.exp (-(q.1 * c_val))) *
        (1 - Real.exp (-(q.2 * c_val))) *
        (1 - Real.exp (-(q.1 * q.2))) *
        (q.1 * q.2) ^ (-(α + 1)))) := by
  fun_prop

/-- Rescaled convergence of the conditional triangle triple probability (equations (S32)–(S35)):
whenever `w_n n^{-1/(2α)} → a^{1/α} τ_α`, `n * triangleTripleProb n α (w_n) → a^2 barC(a)`. -/
lemma tendsto_rescaled_triangleTripleProb {α a : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a)
    {w : ℕ → ℝ}
    (hw_lim : Tendsto (fun n : ℕ ↦ w n * (n : ℝ) ^ (-(1 / (2 * α))))
      atTop (𝓝 (a ^ (1 / α) * tauConst α))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * triangleTripleProb n α (w n))
      atTop (𝓝 (a ^ 2 * annealedClusteringLimit α a)) := by
  set c := a ^ (1 / α) * tauConst α
  have hc : 0 < c := mul_pos (rpow_pos_of_pos ha _) (tauConst_pos hα1)
  have hdom1 := integrableOn_singleFactor_local hα0 hα1 (mul_pos two_pos hc)
  have hdom_prod : IntegrableOn
      (fun p : ℝ × ℝ ↦ α ^ 2 *
        (((1 - Real.exp (-((2 * c) * p.1))) * p.1 ^ (-(α + 1))) *
          ((1 - Real.exp (-((2 * c) * p.2))) * p.2 ^ (-(α + 1)))))
      ((Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ))) := by
    have hp : IntegrableOn
        (fun p : ℝ × ℝ ↦
          ((1 - Real.exp (-((2 * c) * p.1))) * p.1 ^ (-(α + 1))) *
            ((1 - Real.exp (-((2 * c) * p.2))) * p.2 ^ (-(α + 1))))
        ((Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ))) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hdom1.mul_prod hdom1
    exact hp.const_mul (α ^ 2)
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(1 / (2 * α)))
  let c_seq : ℕ → ℝ := fun n ↦ w n * b n
  have hb_lim : Tendsto b atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < 1 / (2 * α))).comp tendsto_natCast_atTop_atTop
  let K : ℝ → ℝ × ℝ → ℝ := fun c_val q ↦ α ^ 2 *
    ((1 - Real.exp (-(q.1 * c_val))) *
      (1 - Real.exp (-(q.2 * c_val))) *
      (1 - Real.exp (-(q.1 * q.2))) *
      (q.1 * q.2) ^ (-(α + 1)))
  let F : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    ((Ioi (b n)) ×ˢ (Ioi (b n))).indicator (K (c_seq n)) p
  have hF_int : ∀ᶠ n : ℕ in atTop,
      IntegrableOn (F n) ((Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ))) ∧
        (∀ᵐ p ∂volume.restrict ((Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ))),
          ‖F n p‖ ≤ α ^ 2 *
            (((1 - Real.exp (-((2 * c) * p.1))) * p.1 ^ (-(α + 1))) *
              ((1 - Real.exp (-((2 * c) * p.2))) * p.2 ^ (-(α + 1))))) := by
    filter_upwards [(tendsto_order.mp hw_lim).1 0 hc,
      (tendsto_order.mp hw_lim).2 (2 * c) (by linarith)] with n hc_pos hc_lt
    have hmeas : AEStronglyMeasurable (F n) (volume.restrict ((Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ)))) :=
      ((measurable_rescaledKernel α (c_seq n)).indicator
        (measurableSet_Ioi.prod measurableSet_Ioi)).aestronglyMeasurable
    have hbound : ∀ᵐ p ∂volume.restrict ((Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ))),
        ‖F n p‖ ≤ α ^ 2 *
          (((1 - Real.exp (-((2 * c) * p.1))) * p.1 ^ (-(α + 1))) *
            ((1 - Real.exp (-((2 * c) * p.2))) * p.2 ^ (-(α + 1)))) := by
      refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
        (ae_of_all _ fun p hp ↦ ?_)
      have hx : 0 < p.1 := hp.1
      have hy : 0 < p.2 := hp.2
      have hdom_nn : 0 ≤ α ^ 2 *
          (((1 - Real.exp (-((2 * c) * p.1))) * p.1 ^ (-(α + 1))) *
            ((1 - Real.exp (-((2 * c) * p.2))) * p.2 ^ (-(α + 1)))) :=
        mul_nonneg (sq_nonneg _)
          (mul_nonneg
            (mul_nonneg (one_sub_exp_neg_nonneg (by positivity)) (rpow_nonneg hx.le _))
            (mul_nonneg (one_sub_exp_neg_nonneg (by positivity)) (rpow_nonneg hy.le _)))
      dsimp only [F, K]
      by_cases hmem : p ∈ (Ioi (b n)) ×ˢ (Ioi (b n))
      · rw [Set.indicator_of_mem hmem]
        have h1_nn := one_sub_exp_neg_nonneg (mul_nonneg hx.le hc_pos.le)
        have h2_nn := one_sub_exp_neg_nonneg (mul_nonneg hy.le hc_pos.le)
        have h3_nn := one_sub_exp_neg_nonneg (mul_nonneg hx.le hy.le)
        have hxy_pow := rpow_nonneg (mul_nonneg hx.le hy.le) (-(α + 1))
        rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg h1_nn h2_nn) h3_nn)
            hxy_pow)),
          mul_rpow hx.le hy.le]
        have hm1 : 1 - Real.exp (-(p.1 * c_seq n)) ≤ 1 - Real.exp (-((2 * c) * p.1)) := by
          have : -((2 * c) * p.1) ≤ -(p.1 * c_seq n) := by nlinarith
          linarith [Real.exp_le_exp.mpr this]
        have hm2 : 1 - Real.exp (-(p.2 * c_seq n)) ≤ 1 - Real.exp (-((2 * c) * p.2)) := by
          have : -((2 * c) * p.2) ≤ -(p.2 * c_seq n) := by nlinarith
          linarith [Real.exp_le_exp.mpr this]
        have hm3 : 1 - Real.exp (-(p.1 * p.2)) ≤ 1 := by linarith [Real.exp_pos (-(p.1 * p.2))]
        have h1'_nn := one_sub_exp_neg_nonneg (by positivity : 0 ≤ (2 * c) * p.1)
        have hprod_le : (1 - Real.exp (-(p.1 * c_seq n))) *
            (1 - Real.exp (-(p.2 * c_seq n))) *
            (1 - Real.exp (-(p.1 * p.2))) ≤
            (1 - Real.exp (-((2 * c) * p.1))) *
              (1 - Real.exp (-((2 * c) * p.2))) := by
          calc (1 - Real.exp (-(p.1 * c_seq n))) *
                (1 - Real.exp (-(p.2 * c_seq n))) *
                (1 - Real.exp (-(p.1 * p.2)))
              ≤ ((1 - Real.exp (-((2 * c) * p.1))) *
                  (1 - Real.exp (-((2 * c) * p.2)))) * 1 :=
                mul_le_mul (mul_le_mul hm1 hm2 h2_nn h1'_nn) hm3 h3_nn
                  (mul_nonneg h1'_nn (one_sub_exp_neg_nonneg (by positivity)))
            _ = _ := mul_one _
        calc α ^ 2 * ((1 - Real.exp (-(p.1 * c_seq n))) *
              (1 - Real.exp (-(p.2 * c_seq n))) *
              (1 - Real.exp (-(p.1 * p.2))) *
              (p.1 ^ (-(α + 1)) * p.2 ^ (-(α + 1))))
            = α ^ 2 * (((1 - Real.exp (-(p.1 * c_seq n))) *
                (1 - Real.exp (-(p.2 * c_seq n))) *
                (1 - Real.exp (-(p.1 * p.2)))) *
                (p.1 ^ (-(α + 1)) * p.2 ^ (-(α + 1)))) := by ring
          _ ≤ α ^ 2 * (((1 - Real.exp (-((2 * c) * p.1))) *
                (1 - Real.exp (-((2 * c) * p.2)))) *
                (p.1 ^ (-(α + 1)) * p.2 ^ (-(α + 1)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hprod_le
                  (mul_nonneg (rpow_nonneg hx.le _) (rpow_nonneg hy.le _)))
                (sq_nonneg _)
          _ = α ^ 2 * (((1 - Real.exp (-((2 * c) * p.1))) * p.1 ^ (-(α + 1))) *
                ((1 - Real.exp (-((2 * c) * p.2))) * p.2 ^ (-(α + 1)))) := by ring
      · rw [Set.indicator_of_notMem hmem, norm_zero]
        exact hdom_nn
    exact ⟨hdom_prod.mono' hmeas hbound, hbound⟩
  have hrescaled : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * triangleTripleProb n α (w n) =
        ∫ p : ℝ × ℝ in (Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ)), F n p := by
    filter_upwards [eventually_gt_atTop 0, hF_int] with n hn ⟨hFn_int, _⟩
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hb_pos : 0 < b n := rpow_pos_of_pos hnR _
    let s := (n : ℝ) ^ (1 / (2 * α))
    have hs_pos : 0 < s := rpow_pos_of_pos hnR _
    have hs_inv : s⁻¹ = b n := by
      dsimp [s, b]
      rw [← rpow_neg_one, ← rpow_mul hnR.le]
      congr 1; ring
    have hbs : b n * s = 1 := by
      rw [← hs_inv]
      exact inv_mul_cancel₀ hs_pos.ne'
    have hscale_sq : s ^ 2 * msmScale n α = 1 := by
      dsimp [s]
      rw [msmScale_def, ← rpow_natCast, ← rpow_mul hnR.le, ← rpow_add hnR]
      have hexp : 1 / (2 * α) * (2 : ℕ) + -(1 / α) = 0 := by push_cast; field_simp [hα0.ne']; ring
      rw [hexp, rpow_zero]
    have hw_eq : w n * (s * msmScale n α) = c_seq n := by
      dsimp [c_seq, b, s]
      rw [msmScale_def, ← rpow_add hnR]
      have hexp : 1 / (2 * α) + -(1 / α) = -(1 / (2 * α)) := by field_simp [hα0.ne']; ring
      rw [hexp]
    have hrpow_s : s ^ (-(α + 1)) = (n : ℝ) ^ (-(1 / 2 : ℝ)) * b n := by
      rw [← hs_inv]
      dsimp [s]
      rw [← rpow_mul hnR.le, ← rpow_neg_one ((n : ℝ) ^ (1 / (2 * α))), ← rpow_mul hnR.le,
        ← rpow_add hnR]
      congr 1; field_simp [hα0.ne']; ring
    have hn_half : (n : ℝ) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) = 1 := by
      rw [← rpow_add hnR]
      nth_rw 1 [← rpow_one (n : ℝ)]
      rw [← rpow_add hnR]
      norm_num
    have hinner : ∀ x ∈ Ioi (1 : ℝ),
        (∫ y in Ioi (1 : ℝ),
          (1 - Real.exp (-(x * w n * msmScale n α))) *
            (1 - Real.exp (-(y * w n * msmScale n α))) *
            (1 - Real.exp (-(x * y * msmScale n α))) *
            paretoPDFReal 1 α x * paretoPDFReal 1 α y) =
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * α * paretoPDFReal 1 α x *
          ∫ v in Ioi (b n),
            (1 - Real.exp (-(x * w n * msmScale n α))) *
              (1 - Real.exp (-(v * c_seq n))) *
              (1 - Real.exp (-((x * b n) * v))) *
              v ^ (-(α + 1)) := by
      intro x hx
      have hcongr_y : EqOn
          (fun y : ℝ ↦ (1 - Real.exp (-(x * w n * msmScale n α))) *
            (1 - Real.exp (-(y * w n * msmScale n α))) *
            (1 - Real.exp (-(x * y * msmScale n α))) *
            paretoPDFReal 1 α x * paretoPDFReal 1 α y)
          (fun y : ℝ ↦ ((n : ℝ) ^ (-(1 / 2 : ℝ)) * α * paretoPDFReal 1 α x * b n) *
            ((1 - Real.exp (-(x * w n * msmScale n α))) *
              (1 - Real.exp (-((b n * y) * c_seq n))) *
              (1 - Real.exp (-((x * b n) * (b n * y)))) *
              (b n * y) ^ (-(α + 1))))
          (Ioi (1 : ℝ)) := by
        intro y hy
        dsimp only
        have hpy : paretoPDFReal 1 α y = α * y ^ (-(α + 1)) := by
          rw [paretoPDFReal, ite_eq_left hy.le, one_rpow, mul_one]
        have hy_pos : 0 < y := zero_lt_one.trans hy
        have hsy : y = s * (b n * y) := by
          calc y = (s * b n) * y := by rw [mul_comm s, hbs, one_mul]
            _ = s * (b n * y) := mul_assoc _ _ _
        have hexp1 : y * w n * msmScale n α = (b n * y) * c_seq n := by
          calc y * w n * msmScale n α
              = (b n * y) * (w n * (s * msmScale n α)) := by
                nth_rw 1 [hsy]; ring
            _ = (b n * y) * c_seq n := by rw [hw_eq]
        have hexp2 : x * y * msmScale n α = (x * b n) * (b n * y) := by
          have hs2 : b n * b n * s ^ 2 = 1 := by
            calc b n * b n * s ^ 2 = (b n * s) * (b n * s) := by ring
              _ = 1 := by rw [hbs, mul_one]
          calc x * y * msmScale n α
              = x * y * (b n * b n * s ^ 2) * msmScale n α := by rw [hs2, mul_one]
            _ = (x * b n) * (b n * y) * (s ^ 2 * msmScale n α) := by ring
            _ = (x * b n) * (b n * y) := by rw [hscale_sq, mul_one]
        have hy_pow : y ^ (-(α + 1)) =
            (n : ℝ) ^ (-(1 / 2 : ℝ)) * b n * (b n * y) ^ (-(α + 1)) := by
          calc y ^ (-(α + 1))
              = (s * (b n * y)) ^ (-(α + 1)) := by rw [← hsy]
            _ = s ^ (-(α + 1)) * (b n * y) ^ (-(α + 1)) :=
                mul_rpow hs_pos.le (mul_nonneg hb_pos.le hy_pos.le)
            _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) * b n * (b n * y) ^ (-(α + 1)) := by
                rw [hrpow_s]
        rw [hpy, hexp1, hexp2, hy_pow]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr_y, integral_const_mul]
      have hcomp := integral_comp_mul_left_Ioi
        (fun v : ℝ ↦ (1 - Real.exp (-(x * w n * msmScale n α))) *
          (1 - Real.exp (-(v * c_seq n))) *
          (1 - Real.exp (-((x * b n) * v))) *
          v ^ (-(α + 1))) 1 hb_pos
      have hb_inv : (b n)⁻¹ = s := by rw [← hs_inv, inv_inv]
      rw [hcomp, mul_one, hb_inv, smul_eq_mul]
      calc ((n : ℝ) ^ (-(1 / 2 : ℝ)) * α * paretoPDFReal 1 α x * b n) *
            (s * ∫ v in Ioi (b n),
              (1 - Real.exp (-(x * w n * msmScale n α))) *
                (1 - Real.exp (-(v * c_seq n))) *
                (1 - Real.exp (-((x * b n) * v))) *
                v ^ (-(α + 1)))
          = (n : ℝ) ^ (-(1 / 2 : ℝ)) * α * paretoPDFReal 1 α x * (b n * s) *
              ∫ v in Ioi (b n),
                (1 - Real.exp (-(x * w n * msmScale n α))) *
                  (1 - Real.exp (-(v * c_seq n))) *
                  (1 - Real.exp (-((x * b n) * v))) *
                  v ^ (-(α + 1)) := by ring
        _ = _ := by rw [hbs, mul_one]
    rw [triangleTripleProb_def, setIntegral_congr_fun measurableSet_Ioi hinner]
    have houter : EqOn
        (fun x : ℝ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * α * paretoPDFReal 1 α x *
          ∫ v in Ioi (b n),
            (1 - Real.exp (-(x * w n * msmScale n α))) *
              (1 - Real.exp (-(v * c_seq n))) *
              (1 - Real.exp (-((x * b n) * v))) *
              v ^ (-(α + 1)))
        (fun x : ℝ ↦ ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ 2 * b n) *
          (∫ v in Ioi (b n),
            (1 - Real.exp (-((b n * x) * c_seq n))) *
              (1 - Real.exp (-(v * c_seq n))) *
              (1 - Real.exp (-((b n * x) * v))) *
              ((b n * x) * v) ^ (-(α + 1))))
        (Ioi (1 : ℝ)) := by
      intro x hx
      dsimp only
      have hpx : paretoPDFReal 1 α x = α * x ^ (-(α + 1)) := by
        rw [paretoPDFReal, ite_eq_left hx.le, one_rpow, mul_one]
      have hx_pos : 0 < x := zero_lt_one.trans hx
      have hsx : x = s * (b n * x) := by
        calc x = (s * b n) * x := by rw [mul_comm s, hbs, one_mul]
          _ = s * (b n * x) := mul_assoc _ _ _
      have hexp1 : x * w n * msmScale n α = (b n * x) * c_seq n := by
        calc x * w n * msmScale n α
            = (b n * x) * (w n * (s * msmScale n α)) := by
              nth_rw 1 [hsx]; ring
          _ = (b n * x) * c_seq n := by rw [hw_eq]
      have hx_pow : x ^ (-(α + 1)) =
          (n : ℝ) ^ (-(1 / 2 : ℝ)) * b n * (b n * x) ^ (-(α + 1)) := by
        calc x ^ (-(α + 1))
            = (s * (b n * x)) ^ (-(α + 1)) := by rw [← hsx]
          _ = s ^ (-(α + 1)) * (b n * x) ^ (-(α + 1)) :=
              mul_rpow hs_pos.le (mul_nonneg hb_pos.le hx_pos.le)
          _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) * b n * (b n * x) ^ (-(α + 1)) := by
              rw [hrpow_s]
      rw [hpx, hexp1, hx_pow]
      have hpull : (b n * x) ^ (-(α + 1)) *
          (∫ v in Ioi (b n),
            (1 - Real.exp (-((b n * x) * c_seq n))) *
              (1 - Real.exp (-(v * c_seq n))) *
              (1 - Real.exp (-((x * b n) * v))) *
              v ^ (-(α + 1))) =
          ∫ v in Ioi (b n),
            (1 - Real.exp (-((b n * x) * c_seq n))) *
              (1 - Real.exp (-(v * c_seq n))) *
              (1 - Real.exp (-((b n * x) * v))) *
              ((b n * x) * v) ^ (-(α + 1)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
        have hv_pos : 0 < v := hb_pos.trans hv
        change (b n * x) ^ (-(α + 1)) *
            ((1 - Real.exp (-((b n * x) * c_seq n))) *
              (1 - Real.exp (-(v * c_seq n))) *
              (1 - Real.exp (-((x * b n) * v))) *
              v ^ (-(α + 1))) =
          (1 - Real.exp (-((b n * x) * c_seq n))) *
            (1 - Real.exp (-(v * c_seq n))) *
            (1 - Real.exp (-((b n * x) * v))) *
            ((b n * x) * v) ^ (-(α + 1))
        rw [mul_rpow (mul_nonneg hb_pos.le hx_pos.le) hv_pos.le,
          show x * b n = b n * x by ring]
        ring
      calc (n : ℝ) ^ (-(1 / 2 : ℝ)) * α *
            (α * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * b n * (b n * x) ^ (-(α + 1)))) *
            ∫ v in Ioi (b n),
              (1 - Real.exp (-((b n * x) * c_seq n))) *
                (1 - Real.exp (-(v * c_seq n))) *
                (1 - Real.exp (-((x * b n) * v))) *
                v ^ (-(α + 1))
          = ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ 2 * b n) *
              ((b n * x) ^ (-(α + 1)) *
                ∫ v in Ioi (b n),
                  (1 - Real.exp (-((b n * x) * c_seq n))) *
                    (1 - Real.exp (-(v * c_seq n))) *
                    (1 - Real.exp (-((x * b n) * v))) *
                    v ^ (-(α + 1))) := by ring
        _ = _ := by rw [hpull]
    rw [setIntegral_congr_fun measurableSet_Ioi houter, integral_const_mul]
    have hcomp_x := integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ ∫ v in Ioi (b n),
        (1 - Real.exp (-(u * c_seq n))) *
          (1 - Real.exp (-(v * c_seq n))) *
          (1 - Real.exp (-(u * v))) *
          (u * v) ^ (-(α + 1))) 1 hb_pos
    have hb_inv : (b n)⁻¹ = s := by rw [← hs_inv, inv_inv]
    rw [hcomp_x, mul_one, hb_inv, smul_eq_mul]
    have hsimp_prod : (n : ℝ) *
        (((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ 2 * b n) *
          (s * ∫ u in Ioi (b n), ∫ v in Ioi (b n),
            (1 - Real.exp (-(u * c_seq n))) *
              (1 - Real.exp (-(v * c_seq n))) *
              (1 - Real.exp (-(u * v))) *
              (u * v) ^ (-(α + 1)))) =
        ∫ u in Ioi (b n), ∫ v in Ioi (b n), K (c_seq n) (u, v) := by
      have hpull_alpha :
          (∫ u in Ioi (b n), ∫ v in Ioi (b n), K (c_seq n) (u, v)) =
          α ^ 2 * ∫ u in Ioi (b n), ∫ v in Ioi (b n),
            (1 - Real.exp (-(u * c_seq n))) *
              (1 - Real.exp (-(v * c_seq n))) *
              (1 - Real.exp (-(u * v))) *
              (u * v) ^ (-(α + 1)) := by
        dsimp [K]
        simp_rw [integral_const_mul]
      rw [hpull_alpha]
      calc (n : ℝ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ 2 * b n) *
              (s * ∫ u in Ioi (b n), ∫ v in Ioi (b n),
                (1 - Real.exp (-(u * c_seq n))) *
                  (1 - Real.exp (-(v * c_seq n))) *
                  (1 - Real.exp (-(u * v))) *
                  (u * v) ^ (-(α + 1))))
          = ((n : ℝ) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)))) * (b n * s) *
              (α ^ 2 * ∫ u in Ioi (b n), ∫ v in Ioi (b n),
                (1 - Real.exp (-(u * c_seq n))) *
                  (1 - Real.exp (-(v * c_seq n))) *
                  (1 - Real.exp (-(u * v))) *
                  (u * v) ^ (-(α + 1))) := by ring
        _ = _ := by rw [hn_half, hbs, mul_one, one_mul]
    rw [hsimp_prod]
    have hsub_prod : (Ioi (b n)) ×ˢ (Ioi (b n)) ⊆ (Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ)) :=
      Set.prod_mono (Ioi_subset_Ioi hb_pos.le) (Ioi_subset_Ioi hb_pos.le)
    have hFn_sub : IntegrableOn (K (c_seq n))
        ((Ioi (b n)) ×ˢ (Ioi (b n))) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      refine (hFn_int.mono_set hsub_prod).congr_fun (fun q hq ↦ ?_)
        (measurableSet_Ioi.prod measurableSet_Ioi)
      exact Set.indicator_of_mem hq (K (c_seq n))
    rw [← setIntegral_prod _ hFn_sub, ← Measure.volume_eq_prod]
    dsimp [F]
    rw [setIntegral_indicator (measurableSet_Ioi.prod measurableSet_Ioi),
      Set.inter_eq_right.mpr hsub_prod]
  have hf_lim_eq : ∫ p : ℝ × ℝ in (Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ)), K c p =
      a ^ 2 * annealedClusteringLimit α a := by
    have hf_int : IntegrableOn (K c) ((Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ))) := by
      refine hdom_prod.mono' (measurable_rescaledKernel α c).aestronglyMeasurable ?_
      refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
        (ae_of_all _ fun p hp ↦ ?_)
      have hx : 0 < p.1 := hp.1
      have hy : 0 < p.2 := hp.2
      have h1_nn := one_sub_exp_neg_nonneg (mul_nonneg hx.le hc.le)
      have h2_nn := one_sub_exp_neg_nonneg (mul_nonneg hy.le hc.le)
      have h3_nn := one_sub_exp_neg_nonneg (mul_nonneg hx.le hy.le)
      have hxy_pow := rpow_nonneg (mul_nonneg hx.le hy.le) (-(α + 1))
      dsimp only [K]
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg h1_nn h2_nn) h3_nn)
          hxy_pow)),
        mul_rpow hx.le hy.le]
      have hm1 : 1 - Real.exp (-(p.1 * c)) ≤ 1 - Real.exp (-((2 * c) * p.1)) := by
        have : -((2 * c) * p.1) ≤ -(p.1 * c) := by nlinarith
        linarith [Real.exp_le_exp.mpr this]
      have hm2 : 1 - Real.exp (-(p.2 * c)) ≤ 1 - Real.exp (-((2 * c) * p.2)) := by
        have : -((2 * c) * p.2) ≤ -(p.2 * c) := by nlinarith
        linarith [Real.exp_le_exp.mpr this]
      have hm3 : 1 - Real.exp (-(p.1 * p.2)) ≤ 1 := by linarith [Real.exp_pos (-(p.1 * p.2))]
      have h1'_nn := one_sub_exp_neg_nonneg (by positivity : 0 ≤ (2 * c) * p.1)
      have hprod_le : (1 - Real.exp (-(p.1 * c))) *
          (1 - Real.exp (-(p.2 * c))) *
          (1 - Real.exp (-(p.1 * p.2))) ≤
          (1 - Real.exp (-((2 * c) * p.1))) *
            (1 - Real.exp (-((2 * c) * p.2))) := by
        calc (1 - Real.exp (-(p.1 * c))) *
              (1 - Real.exp (-(p.2 * c))) *
              (1 - Real.exp (-(p.1 * p.2)))
            ≤ ((1 - Real.exp (-((2 * c) * p.1))) *
                (1 - Real.exp (-((2 * c) * p.2)))) * 1 :=
              mul_le_mul (mul_le_mul hm1 hm2 h2_nn h1'_nn) hm3 h3_nn
                (mul_nonneg h1'_nn (one_sub_exp_neg_nonneg (by positivity)))
          _ = _ := mul_one _
      calc α ^ 2 * ((1 - Real.exp (-(p.1 * c))) *
            (1 - Real.exp (-(p.2 * c))) *
            (1 - Real.exp (-(p.1 * p.2))) *
            (p.1 ^ (-(α + 1)) * p.2 ^ (-(α + 1))))
          = α ^ 2 * (((1 - Real.exp (-(p.1 * c))) *
              (1 - Real.exp (-(p.2 * c))) *
              (1 - Real.exp (-(p.1 * p.2)))) *
              (p.1 ^ (-(α + 1)) * p.2 ^ (-(α + 1)))) := by ring
        _ ≤ α ^ 2 * (((1 - Real.exp (-((2 * c) * p.1))) *
              (1 - Real.exp (-((2 * c) * p.2)))) *
              (p.1 ^ (-(α + 1)) * p.2 ^ (-(α + 1)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hprod_le
                (mul_nonneg (rpow_nonneg hx.le _) (rpow_nonneg hy.le _)))
              (sq_nonneg _)
        _ = α ^ 2 * (((1 - Real.exp (-((2 * c) * p.1))) * p.1 ^ (-(α + 1))) *
              ((1 - Real.exp (-((2 * c) * p.2))) * p.2 ^ (-(α + 1)))) := by ring
    have hf_int' : IntegrableOn (K c) ((Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ))) (volume.prod volume) := by
      rwa [← Measure.volume_eq_prod]
    rw [Measure.volume_eq_prod, setIntegral_prod _ hf_int']
    dsimp [K, c]
    simp_rw [integral_const_mul]
    rw [annealedClusteringLimit_def]
    have ha2 : a ^ 2 * (α ^ 2 / a ^ 2) = α ^ 2 := mul_div_cancel₀ _ (pow_ne_zero 2 ha.ne')
    rw [← mul_assoc (a ^ 2), ha2]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    ring_nf
  have hdct : Tendsto
      (fun n : ℕ ↦ ∫ p : ℝ × ℝ in (Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ)), F n p)
      atTop (𝓝 (∫ p : ℝ × ℝ in (Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ)), K c p)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun p ↦ α ^ 2 *
        (((1 - Real.exp (-((2 * c) * p.1))) * p.1 ^ (-(α + 1))) *
          ((1 - Real.exp (-((2 * c) * p.2))) * p.2 ^ (-(α + 1)))))
      (Eventually.of_forall fun n ↦
        ((measurable_rescaledKernel α (c_seq n)).indicator
          (measurableSet_Ioi.prod measurableSet_Ioi)).aestronglyMeasurable)
      (hF_int.mono fun _ h ↦ h.2) hdom_prod ?_
    refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
      (ae_of_all _ fun p hp ↦ ?_)
    have hev : ∀ᶠ n : ℕ in atTop, p ∈ (Ioi (b n)) ×ˢ (Ioi (b n)) := by
      filter_upwards [(tendsto_order.mp hb_lim).2 p.1 hp.1,
        (tendsto_order.mp hb_lim).2 p.2 hp.2] with n hx hy
      exact ⟨hx, hy⟩
    have hcont : Tendsto (fun n : ℕ ↦ K (c_seq n) p) atTop (𝓝 (K c p)) := by
      dsimp only [K]
      refine tendsto_const_nhds.mul (Tendsto.mul (Tendsto.mul (Tendsto.mul ?_ ?_)
        tendsto_const_nhds) tendsto_const_nhds)
      · exact tendsto_const_nhds.sub (Real.continuous_exp.tendsto _ |>.comp
          (Tendsto.neg (tendsto_const_nhds.mul hw_lim)))
      · exact tendsto_const_nhds.sub (Real.continuous_exp.tendsto _ |>.comp
          (Tendsto.neg (tendsto_const_nhds.mul hw_lim)))
    refine hcont.congr' ?_
    filter_upwards [hev] with n hmem
    exact (Set.indicator_of_mem hmem (K (c_seq n))).symm
  rw [← hf_lim_eq]
  exact hdct.congr' (hrescaled.mono fun _ h ↦ h.symm)

/-! ### Part 2: Monotonicity of Triangle Probability and Theorem 1 Clustering Limit -/

private lemma triangleTripleIntegrand_le_paretoProd {n : ℕ} {α w x y : ℝ}
    (hα : 0 < α) (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1 - Real.exp (-(x * w * msmScale n α))) *
        (1 - Real.exp (-(y * w * msmScale n α))) *
        (1 - Real.exp (-(x * y * msmScale n α))) *
        paretoPDFReal 1 α x * paretoPDFReal 1 α y ≤
      paretoPDFReal 1 α x * paretoPDFReal 1 α y := by
  have h1 := one_sub_exp_neg_nonneg (mul_nonneg (mul_nonneg hx hw) (msmScale_nonneg n α))
  have h2 := one_sub_exp_neg_nonneg (mul_nonneg (mul_nonneg hy hw) (msmScale_nonneg n α))
  have h3 := one_sub_exp_neg_nonneg (mul_nonneg (mul_nonneg hx hy) (msmScale_nonneg n α))
  have h1_le : 1 - Real.exp (-(x * w * msmScale n α)) ≤ 1 := by
    linarith [Real.exp_pos (-(x * w * msmScale n α))]
  have h2_le : 1 - Real.exp (-(y * w * msmScale n α)) ≤ 1 := by
    linarith [Real.exp_pos (-(y * w * msmScale n α))]
  have h3_le : 1 - Real.exp (-(x * y * msmScale n α)) ≤ 1 := by
    linarith [Real.exp_pos (-(x * y * msmScale n α))]
  have hprod_le :
      (1 - Real.exp (-(x * w * msmScale n α))) *
        (1 - Real.exp (-(y * w * msmScale n α))) *
        (1 - Real.exp (-(x * y * msmScale n α))) ≤ 1 := by
    calc _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul h1_le h2_le h2 zero_le_one)
            h3_le h3 (mul_nonneg zero_le_one zero_le_one)
      _ = 1 := by ring
  have hpx := paretoPDFReal_nonneg zero_le_one hα.le x
  have hpy := paretoPDFReal_nonneg zero_le_one hα.le y
  calc _ = ((1 - Real.exp (-(x * w * msmScale n α))) *
          (1 - Real.exp (-(y * w * msmScale n α))) *
          (1 - Real.exp (-(x * y * msmScale n α)))) *
          (paretoPDFReal 1 α x * paretoPDFReal 1 α y) := by ring
    _ ≤ 1 * (paretoPDFReal 1 α x * paretoPDFReal 1 α y) :=
        mul_le_mul_of_nonneg_right hprod_le (mul_nonneg hpx hpy)
    _ = paretoPDFReal 1 α x * paretoPDFReal 1 α y := one_mul _

private lemma integrableOn_triangleInner {n : ℕ} {α w x : ℝ}
    (hα : 0 < α) (hw : 0 ≤ w) (hx : 0 ≤ x) :
    IntegrableOn
      (fun y : ℝ ↦
        (1 - Real.exp (-(x * w * msmScale n α))) *
          (1 - Real.exp (-(y * w * msmScale n α))) *
          (1 - Real.exp (-(x * y * msmScale n α))) *
          paretoPDFReal 1 α x * paretoPDFReal 1 α y)
      (Ioi (1 : ℝ)) := by
  have hdom := (integrableOn_paretoPDFReal_Ioi hα).const_mul (paretoPDFReal 1 α x)
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦
        (1 - Real.exp (-(x * w * msmScale n α))) *
          (1 - Real.exp (-(y * w * msmScale n α))) *
          (1 - Real.exp (-(x * y * msmScale n α))) *
          paretoPDFReal 1 α x * paretoPDFReal 1 α y)
      (volume.restrict (Ioi (1 : ℝ))) :=
    Measurable.aestronglyMeasurable (by fun_prop)
  refine hdom.mono' hmeas ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy ↦ ?_)
  have hy0 : 0 ≤ y := zero_le_one.trans hy.le
  have h1 := one_sub_exp_neg_nonneg (mul_nonneg (mul_nonneg hx hw) (msmScale_nonneg n α))
  have h2 := one_sub_exp_neg_nonneg (mul_nonneg (mul_nonneg hy0 hw) (msmScale_nonneg n α))
  have h3 := one_sub_exp_neg_nonneg (mul_nonneg (mul_nonneg hx hy0) (msmScale_nonneg n α))
  have hpx := paretoPDFReal_nonneg zero_le_one hα.le x
  have hpy := paretoPDFReal_nonneg zero_le_one hα.le y
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) hpx) hpy)]
  exact triangleTripleIntegrand_le_paretoProd hα hw hx hy0

private lemma integrableOn_triangleOuter {n : ℕ} {α w : ℝ}
    (hα : 0 < α) (hw : 0 ≤ w) :
    IntegrableOn
      (fun x : ℝ ↦ ∫ y in Ioi (1 : ℝ),
        (1 - Real.exp (-(x * w * msmScale n α))) *
          (1 - Real.exp (-(y * w * msmScale n α))) *
          (1 - Real.exp (-(x * y * msmScale n α))) *
          paretoPDFReal 1 α x * paretoPDFReal 1 α y)
      (Ioi (1 : ℝ)) := by
  have hmeas_prod : Measurable (fun p : ℝ × ℝ ↦
      (1 - Real.exp (-(p.1 * w * msmScale n α))) *
        (1 - Real.exp (-(p.2 * w * msmScale n α))) *
        (1 - Real.exp (-(p.1 * p.2 * msmScale n α))) *
        paretoPDFReal 1 α p.1 * paretoPDFReal 1 α p.2) := by
    fun_prop
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ ∫ y in Ioi (1 : ℝ),
        (1 - Real.exp (-(x * w * msmScale n α))) *
          (1 - Real.exp (-(y * w * msmScale n α))) *
          (1 - Real.exp (-(x * y * msmScale n α))) *
          paretoPDFReal 1 α x * paretoPDFReal 1 α y)
      (volume.restrict (Ioi (1 : ℝ))) :=
    hmeas_prod.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  refine (integrableOn_paretoPDFReal_Ioi hα).mono' hmeas ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx ↦ ?_)
  have hx0 : 0 ≤ x := zero_le_one.trans hx.le
  have hnonneg : 0 ≤ ∫ y in Ioi (1 : ℝ),
      (1 - Real.exp (-(x * w * msmScale n α))) *
        (1 - Real.exp (-(y * w * msmScale n α))) *
        (1 - Real.exp (-(x * y * msmScale n α))) *
        paretoPDFReal 1 α x * paretoPDFReal 1 α y := by
    refine setIntegral_nonneg measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : 0 ≤ y := zero_le_one.trans hy.le
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg
            (one_sub_exp_neg_nonneg (mul_nonneg (mul_nonneg hx0 hw) (msmScale_nonneg n α)))
            (one_sub_exp_neg_nonneg (mul_nonneg (mul_nonneg hy0 hw) (msmScale_nonneg n α))))
          (one_sub_exp_neg_nonneg (mul_nonneg (mul_nonneg hx0 hy0) (msmScale_nonneg n α))))
        (paretoPDFReal_nonneg zero_le_one hα.le x))
      (paretoPDFReal_nonneg zero_le_one hα.le y)
  have hle : (∫ y in Ioi (1 : ℝ),
      (1 - Real.exp (-(x * w * msmScale n α))) *
        (1 - Real.exp (-(y * w * msmScale n α))) *
        (1 - Real.exp (-(x * y * msmScale n α))) *
        paretoPDFReal 1 α x * paretoPDFReal 1 α y) ≤ paretoPDFReal 1 α x := by
    calc _ ≤ ∫ y in Ioi (1 : ℝ), paretoPDFReal 1 α x * paretoPDFReal 1 α y := by
          refine setIntegral_mono_on (integrableOn_triangleInner hα hw hx0)
            ((integrableOn_paretoPDFReal_Ioi hα).const_mul _) measurableSet_Ioi fun y hy ↦ ?_
          exact triangleTripleIntegrand_le_paretoProd hα hw hx0 (zero_le_one.trans hy.le)
      _ = paretoPDFReal 1 α x * ∫ y in Ioi (1 : ℝ), paretoPDFReal 1 α y :=
          integral_const_mul _ _
      _ = paretoPDFReal 1 α x := by rw [integral_paretoPDFReal_Ioi hα, mul_one]
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact hle

/-- Nonnegativity of `triangleTripleProb n α w` for `α > 0` and `w ≥ 0`. -/
lemma triangleTripleProb_nonneg {n : ℕ} {α w : ℝ} (hα : 0 < α) (hw : 0 ≤ w) :
    0 ≤ triangleTripleProb n α w := by
  rw [triangleTripleProb_def]
  refine setIntegral_nonneg measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 ≤ x := zero_le_one.trans hx.le
  refine setIntegral_nonneg measurableSet_Ioi fun y hy ↦ ?_
  have hy0 : 0 ≤ y := zero_le_one.trans hy.le
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (one_sub_exp_neg_nonneg (mul_nonneg (mul_nonneg hx0 hw) (msmScale_nonneg n α)))
          (one_sub_exp_neg_nonneg (mul_nonneg (mul_nonneg hy0 hw) (msmScale_nonneg n α))))
        (one_sub_exp_neg_nonneg (mul_nonneg (mul_nonneg hx0 hy0) (msmScale_nonneg n α))))
      (paretoPDFReal_nonneg zero_le_one hα.le x))
    (paretoPDFReal_nonneg zero_le_one hα.le y)

/-- Upper bound `triangleTripleProb n α w ≤ 1` for `α > 0` and `w ≥ 0`. -/
lemma triangleTripleProb_le_one {n : ℕ} {α w : ℝ} (hα : 0 < α) (hw : 0 ≤ w) :
    triangleTripleProb n α w ≤ 1 := by
  rw [triangleTripleProb_def]
  calc _ ≤ ∫ x in Ioi (1 : ℝ), paretoPDFReal 1 α x := by
        refine setIntegral_mono_on (integrableOn_triangleOuter hα hw)
          (integrableOn_paretoPDFReal_Ioi hα) measurableSet_Ioi fun x hx ↦ ?_
        have hx0 : 0 ≤ x := zero_le_one.trans hx.le
        calc _ ≤ ∫ y in Ioi (1 : ℝ), paretoPDFReal 1 α x * paretoPDFReal 1 α y := by
              refine setIntegral_mono_on (integrableOn_triangleInner hα hw hx0)
                ((integrableOn_paretoPDFReal_Ioi hα).const_mul _) measurableSet_Ioi fun y hy ↦ ?_
              exact triangleTripleIntegrand_le_paretoProd hα hw hx0 (zero_le_one.trans hy.le)
          _ = paretoPDFReal 1 α x * ∫ y in Ioi (1 : ℝ), paretoPDFReal 1 α y :=
              integral_const_mul _ _
          _ = paretoPDFReal 1 α x := by rw [integral_paretoPDFReal_Ioi hα, mul_one]
    _ = 1 := integral_paretoPDFReal_Ioi hα

/-- Monotonicity of `triangleTripleProb n α w` in weight `w ≥ 0`. -/
lemma triangleTripleProb_mono {n : ℕ} {α w₁ w₂ : ℝ}
    (hα : 0 < α) (hw₁ : 0 ≤ w₁) (hw : w₁ ≤ w₂) :
    triangleTripleProb n α w₁ ≤ triangleTripleProb n α w₂ := by
  have hw₂ : 0 ≤ w₂ := hw₁.trans hw
  rw [triangleTripleProb_def, triangleTripleProb_def]
  refine setIntegral_mono_on (integrableOn_triangleOuter hα hw₁)
    (integrableOn_triangleOuter hα hw₂) measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 ≤ x := zero_le_one.trans hx.le
  refine setIntegral_mono_on (integrableOn_triangleInner hα hw₁ hx0)
    (integrableOn_triangleInner hα hw₂ hx0) measurableSet_Ioi fun y hy ↦ ?_
  have hy0 : 0 ≤ y := zero_le_one.trans hy.le
  have hs := msmScale_nonneg n α
  have h1 : 1 - Real.exp (-(x * w₁ * msmScale n α)) ≤ 1 - Real.exp (-(x * w₂ * msmScale n α)) := by
    have : -(x * w₂ * msmScale n α) ≤ -(x * w₁ * msmScale n α) :=
      neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hx0) hs)
    linarith [Real.exp_le_exp.mpr this]
  have h2 : 1 - Real.exp (-(y * w₁ * msmScale n α)) ≤ 1 - Real.exp (-(y * w₂ * msmScale n α)) := by
    have : -(y * w₂ * msmScale n α) ≤ -(y * w₁ * msmScale n α) :=
      neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hy0) hs)
    linarith [Real.exp_le_exp.mpr this]
  have h2_nn := one_sub_exp_neg_nonneg (mul_nonneg (mul_nonneg hy0 hw₁) hs)
  have h1'_nn := one_sub_exp_neg_nonneg (mul_nonneg (mul_nonneg hx0 hw₂) hs)
  have h3_nn := one_sub_exp_neg_nonneg (mul_nonneg (mul_nonneg hx0 hy0) hs)
  have hpxy := mul_nonneg (paretoPDFReal_nonneg zero_le_one hα.le x)
    (paretoPDFReal_nonneg zero_le_one hα.le y)
  calc _ = ((1 - Real.exp (-(x * w₁ * msmScale n α))) *
          (1 - Real.exp (-(y * w₁ * msmScale n α)))) *
          ((1 - Real.exp (-(x * y * msmScale n α))) *
            (paretoPDFReal 1 α x * paretoPDFReal 1 α y)) := by ring
    _ ≤ ((1 - Real.exp (-(x * w₂ * msmScale n α))) *
          (1 - Real.exp (-(y * w₂ * msmScale n α)))) *
          ((1 - Real.exp (-(x * y * msmScale n α))) *
            (paretoPDFReal 1 α x * paretoPDFReal 1 α y)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 h2_nn h1'_nn) (mul_nonneg h3_nn hpxy)
    _ = _ := by ring

private lemma measurable_triangleTripleProb (n : ℕ) (α : ℝ) :
    Measurable (triangleTripleProb n α) := by
  have hmeas3 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
      (1 - Real.exp (-(q.1.2 * q.1.1 * msmScale n α))) *
        (1 - Real.exp (-(q.2 * q.1.1 * msmScale n α))) *
        (1 - Real.exp (-(q.1.2 * q.2 * msmScale n α))) *
        paretoPDFReal 1 α q.1.2 * paretoPDFReal 1 α q.2) := by
    fun_prop
  have hmeas2 : StronglyMeasurable (fun p : ℝ × ℝ ↦ ∫ y in Ioi (1 : ℝ),
      (1 - Real.exp (-(p.2 * p.1 * msmScale n α))) *
        (1 - Real.exp (-(y * p.1 * msmScale n α))) *
        (1 - Real.exp (-(p.2 * y * msmScale n α))) *
        paretoPDFReal 1 α p.2 * paretoPDFReal 1 α y) :=
    hmeas3.stronglyMeasurable.integral_prod_right'
  exact hmeas2.integral_prod_right'.measurable

private lemma choose_two_cast_real (m : ℕ) :
    (Nat.choose m 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  cases m with
  | zero => simp
  | succ m =>
    have hnat : 2 * Nat.choose (m + 1) 2 = (m + 1) * m := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (mul_comm (m + 1) m ▸ (Nat.even_mul_succ_self m).two_dvd)
    have hreal : (2 : ℝ) * (Nat.choose (m + 1) 2 : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal ⊢
    linarith

/-- Theorem 1 (`eq:analytical_clustering_app`): for `α ∈ (0, 1)` and `k_n / √n → a > 0`,
the annealed clustering function `barC_n(k_n)` converges to `barC(a)`. -/
theorem tendsto_annealedClusteringFn {α a : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ annealedClusteringFn n α (k n))
      atTop (𝓝 (annealedClusteringLimit α a)) := by
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hk_nat := tendsto_nat_of_div_sqrt_tendsto ha hk
  have hk_top : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk_nat
  have hn_top : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hden_lim := tendsto_annealedDegreeCount_scaled hα0 hα1 ha hk
  have hwl_le_wu_ev : ∀ᶠ n : ℕ in atTop, windowLower n α (k n) ≤ windowUpper n α (k n) := by
    have hz_lim := tendsto_windowCenterZ_div_k hα0 hα1 ha hk
    have hk_rpow_small : ∀ᶠ n : ℕ in atTop, (k n : ℝ) ^ (-(3 / 8 : ℝ)) < 1 / 16 :=
      (tendsto_order.mp ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp hk_top)).2
        (1 / 16) (by norm_num)
    filter_upwards [hk_nat.eventually (eventually_gt_atTop 16),
      (tendsto_order.mp hz_lim).1 (7 / 8) (by norm_num), hk_rpow_small] with n hk16 hz_lo hk_r38
    have hkR : (0 : ℝ) < k n := Nat.cast_pos.mpr (by omega)
    have hz_gt : (7 / 8 : ℝ) * (k n : ℝ) < windowCenterZ n α (k n) := by
      have := (lt_div_iff₀ hkR).mp hz_lo; linarith
    have hk_th_lt : (k n : ℝ) ^ windowExp < (k n : ℝ) / 16 := by
      have hdiv : (k n : ℝ) ^ windowExp / (k n : ℝ) = (k n : ℝ) ^ (-(3 / 8 : ℝ)) := by
        rw [windowExp_def, ← rpow_sub_one hkR.ne']
        congr 1; norm_num
      have := (div_lt_iff₀ hkR).mp (hdiv.symm ▸ hk_r38)
      linarith
    have hnum_nn : 0 ≤ windowCenterZ n α (k n) - (k n : ℝ) ^ windowExp := by linarith
    rw [windowLower_def, windowUpper_def]
    exact rpow_le_rpow (div_nonneg hnum_nn hG.le)
      (div_le_div_of_nonneg_right
        (by linarith [rpow_nonneg hkR.le windowExp]) hG.le)
      (by positivity)
  let g : ℕ → ℝ → ℝ := fun n w ↦
    ((Nat.choose (n - 3) (k n - 2) : ℝ) * successProb n α w ^ (k n - 2) *
      (1 - successProb n α w) ^ ((n - 3) - (k n - 2))) * paretoPDFReal 1 α w
  -- 1. Central window integral limit
  have hwin_lim : Tendsto (fun n : ℕ ↦ (k n : ℝ) ^ 2 *
      ∫ w in Ioo (windowLower n α (k n)) (windowUpper n α (k n)),
        g n w * ((n : ℝ) * triangleTripleProb n α w))
      atTop (𝓝 ((a ^ 2 * annealedClusteringLimit α a) * Real.Gamma (1 - α))) := by
    have hwin_g := tendsto_binomial_pareto_window hα0 hα1 ha hk 3 2
    have hlow_prob := tendsto_rescaled_triangleTripleProb hα0 hα1 ha
      (tendsto_windowLower_rescaled hα0 hα1 ha hk)
    have hhigh_prob := tendsto_rescaled_triangleTripleProb hα0 hα1 ha
      (tendsto_windowUpper_rescaled hα0 hα1 ha hk)
    have hwl_gt_one : ∀ᶠ n : ℕ in atTop, 1 < windowLower n α (k n) := by
      have hwl_lim := tendsto_windowLower_rescaled hα0 hα1 ha hk
      have hc_pos : 0 < a ^ (1 / α) * tauConst α :=
        mul_pos (rpow_pos_of_pos ha _) (tauConst_pos hα1)
      have h1 : ∀ᶠ n : ℕ in atTop,
          (a ^ (1 / α) * tauConst α) / 2 < windowLower n α (k n) * (n : ℝ) ^ (-(1 / (2 * α))) :=
        (tendsto_order.mp hwl_lim).1 _ (by linarith)
      have h2 : ∀ᶠ n : ℕ in atTop,
          2 / (a ^ (1 / α) * tauConst α) < (n : ℝ) ^ (1 / (2 * α)) :=
        ((tendsto_rpow_atTop (by positivity : 0 < 1 / (2 * α))).comp hn_top).eventually
          (eventually_gt_atTop _)
      filter_upwards [eventually_gt_atTop 0, h1, h2] with n hn h1n h2n
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hmul := mul_lt_mul'' h1n h2n (div_nonneg hc_pos.le zero_le_two)
        (div_nonneg zero_le_two hc_pos.le)
      have hcan1 : ((a ^ (1 / α) * tauConst α) / 2) * (2 / (a ^ (1 / α) * tauConst α)) = 1 :=
        (div_mul_div_cancel₀' hc_pos.ne' 2 2).trans (div_self two_ne_zero)
      have hcan2 : windowLower n α (k n) * (n : ℝ) ^ (-(1 / (2 * α))) *
          (n : ℝ) ^ (1 / (2 * α)) = windowLower n α (k n) := by
        rw [mul_assoc, ← rpow_add hnR, neg_add_cancel, rpow_zero, mul_one]
      rwa [hcan1, hcan2] at hmul
    have hk_le_n : ∀ᶠ n : ℕ in atTop, k n + 1 < n := by
      have hratio : Tendsto (fun n : ℕ ↦ ((k n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
        have h1 := tendsto_div_n_zero_of_div_sqrt_tendsto hk
        have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hn_top
        simpa [add_div] using h1.add h2
      filter_upwards [eventually_gt_atTop 0,
        (tendsto_order.mp hratio).2 1 zero_lt_one] with n hn hlt
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      exact_mod_cast (div_lt_one hnR).mp hlt
    have hsand_lo : ∀ᶠ n : ℕ in atTop,
        ((n : ℝ) * triangleTripleProb n α (windowLower n α (k n))) *
          ((k n : ℝ) ^ 2 * ∫ w in Ioo (windowLower n α (k n)) (windowUpper n α (k n)), g n w) ≤
        (k n : ℝ) ^ 2 * ∫ w in Ioo (windowLower n α (k n)) (windowUpper n α (k n)),
          g n w * ((n : ℝ) * triangleTripleProb n α w) := by
      filter_upwards [eventually_gt_atTop 3, hk_nat.eventually (eventually_gt_atTop 2),
        hwl_gt_one, hk_le_n] with n hn3 hk2 hwl1 hkn
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hkm_le : k n - 2 ≤ n - 3 := by omega
      have hint_g : IntegrableOn (g n) (Ioo (windowLower n α (k n)) (windowUpper n α (k n))) :=
        (integrableOn_binomial_pareto_Ioi (m := n) hα0 hkm_le).mono_set
          (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hwl1.le))
      have hint_gp : IntegrableOn (fun w ↦ g n w * ((n : ℝ) * triangleTripleProb n α w))
          (Ioo (windowLower n α (k n)) (windowUpper n α (k n))) := by
        refine (hint_g.const_mul (n : ℝ)).mono'
          (hint_g.aestronglyMeasurable.mul
            (measurable_const.mul (measurable_triangleTripleProb n α)).aestronglyMeasurable) ?_
        refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun w hw ↦ ?_)
        have hw0 : 0 ≤ w := zero_le_one.trans (hwl1.trans hw.1).le
        have hg_nn : 0 ≤ g n w := by
          dsimp only [g]
          exact mul_nonneg
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (successProb_nonneg hα0 hw0) _))
              (pow_nonneg (sub_nonneg.mpr (successProb_le_one hα0 hw0)) _))
            (paretoPDFReal_nonneg zero_le_one hα0.le w)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg_nn
          (mul_nonneg hnR.le (triangleTripleProb_nonneg hα0 hw0)))]
        calc g n w * ((n : ℝ) * triangleTripleProb n α w)
            ≤ g n w * ((n : ℝ) * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (triangleTripleProb_le_one hα0 hw0) hnR.le) hg_nn
          _ = (n : ℝ) * g n w := by ring
      have hmono_int :
          (∫ w in Ioo (windowLower n α (k n)) (windowUpper n α (k n)),
            ((n : ℝ) * triangleTripleProb n α (windowLower n α (k n))) * g n w) ≤
          ∫ w in Ioo (windowLower n α (k n)) (windowUpper n α (k n)),
            g n w * ((n : ℝ) * triangleTripleProb n α w) := by
        refine setIntegral_mono_on (hint_g.const_mul _) hint_gp measurableSet_Ioo fun w hw ↦ ?_
        have hw0 : 0 ≤ w := zero_le_one.trans (hwl1.trans hw.1).le
        have hg_nn : 0 ≤ g n w := by
          dsimp only [g]
          exact mul_nonneg
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (successProb_nonneg hα0 hw0) _))
              (pow_nonneg (sub_nonneg.mpr (successProb_le_one hα0 hw0)) _))
            (paretoPDFReal_nonneg zero_le_one hα0.le w)
        calc ((n : ℝ) * triangleTripleProb n α (windowLower n α (k n))) * g n w
            = g n w * ((n : ℝ) * triangleTripleProb n α (windowLower n α (k n))) := by ring
          _ ≤ g n w * ((n : ℝ) * triangleTripleProb n α w) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (triangleTripleProb_mono hα0 (zero_le_one.trans hwl1.le) hw.1.le) hnR.le)
                hg_nn
      rw [integral_const_mul] at hmono_int
      calc ((n : ℝ) * triangleTripleProb n α (windowLower n α (k n))) *
            ((k n : ℝ) ^ 2 * ∫ w in Ioo (windowLower n α (k n)) (windowUpper n α (k n)), g n w)
          = (k n : ℝ) ^ 2 * (((n : ℝ) * triangleTripleProb n α (windowLower n α (k n))) *
              ∫ w in Ioo (windowLower n α (k n)) (windowUpper n α (k n)), g n w) := by ring
        _ ≤ (k n : ℝ) ^ 2 * ∫ w in Ioo (windowLower n α (k n)) (windowUpper n α (k n)),
              g n w * ((n : ℝ) * triangleTripleProb n α w) :=
            mul_le_mul_of_nonneg_left hmono_int (sq_nonneg _)
    have hsand_hi : ∀ᶠ n : ℕ in atTop,
        (k n : ℝ) ^ 2 * ∫ w in Ioo (windowLower n α (k n)) (windowUpper n α (k n)),
          g n w * ((n : ℝ) * triangleTripleProb n α w) ≤
        ((n : ℝ) * triangleTripleProb n α (windowUpper n α (k n))) *
          ((k n : ℝ) ^ 2 * ∫ w in Ioo (windowLower n α (k n)) (windowUpper n α (k n)), g n w) := by
      filter_upwards [eventually_gt_atTop 3, hk_nat.eventually (eventually_gt_atTop 2),
        hwl_gt_one, hk_le_n] with n hn3 hk2 hwl1 hkn
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hkm_le : k n - 2 ≤ n - 3 := by omega
      have hint_g : IntegrableOn (g n) (Ioo (windowLower n α (k n)) (windowUpper n α (k n))) :=
        (integrableOn_binomial_pareto_Ioi (m := n) hα0 hkm_le).mono_set
          (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hwl1.le))
      have hint_gp : IntegrableOn (fun w ↦ g n w * ((n : ℝ) * triangleTripleProb n α w))
          (Ioo (windowLower n α (k n)) (windowUpper n α (k n))) := by
        refine (hint_g.const_mul (n : ℝ)).mono'
          (hint_g.aestronglyMeasurable.mul
            (measurable_const.mul (measurable_triangleTripleProb n α)).aestronglyMeasurable) ?_
        refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun w hw ↦ ?_)
        have hw0 : 0 ≤ w := zero_le_one.trans (hwl1.trans hw.1).le
        have hg_nn : 0 ≤ g n w := by
          dsimp only [g]
          exact mul_nonneg
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (successProb_nonneg hα0 hw0) _))
              (pow_nonneg (sub_nonneg.mpr (successProb_le_one hα0 hw0)) _))
            (paretoPDFReal_nonneg zero_le_one hα0.le w)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg_nn
          (mul_nonneg hnR.le (triangleTripleProb_nonneg hα0 hw0)))]
        calc g n w * ((n : ℝ) * triangleTripleProb n α w)
            ≤ g n w * ((n : ℝ) * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (triangleTripleProb_le_one hα0 hw0) hnR.le) hg_nn
          _ = (n : ℝ) * g n w := by ring
      have hmono_int :
          (∫ w in Ioo (windowLower n α (k n)) (windowUpper n α (k n)),
            g n w * ((n : ℝ) * triangleTripleProb n α w)) ≤
          ∫ w in Ioo (windowLower n α (k n)) (windowUpper n α (k n)),
            ((n : ℝ) * triangleTripleProb n α (windowUpper n α (k n))) * g n w := by
        refine setIntegral_mono_on hint_gp (hint_g.const_mul _) measurableSet_Ioo fun w hw ↦ ?_
        have hw0 : 0 ≤ w := zero_le_one.trans (hwl1.trans hw.1).le
        have hg_nn : 0 ≤ g n w := by
          dsimp only [g]
          exact mul_nonneg
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (successProb_nonneg hα0 hw0) _))
              (pow_nonneg (sub_nonneg.mpr (successProb_le_one hα0 hw0)) _))
            (paretoPDFReal_nonneg zero_le_one hα0.le w)
        calc g n w * ((n : ℝ) * triangleTripleProb n α w)
            ≤ g n w * ((n : ℝ) * triangleTripleProb n α (windowUpper n α (k n))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (triangleTripleProb_mono hα0 hw0 hw.2.le) hnR.le) hg_nn
          _ = ((n : ℝ) * triangleTripleProb n α (windowUpper n α (k n))) * g n w := by ring
      rw [integral_const_mul] at hmono_int
      calc (k n : ℝ) ^ 2 * ∫ w in Ioo (windowLower n α (k n)) (windowUpper n α (k n)),
            g n w * ((n : ℝ) * triangleTripleProb n α w)
          ≤ (k n : ℝ) ^ 2 * (((n : ℝ) * triangleTripleProb n α (windowUpper n α (k n))) *
              ∫ w in Ioo (windowLower n α (k n)) (windowUpper n α (k n)), g n w) :=
            mul_le_mul_of_nonneg_left hmono_int (sq_nonneg _)
        _ = ((n : ℝ) * triangleTripleProb n α (windowUpper n α (k n))) *
              ((k n : ℝ) ^ 2 * ∫ w in Ioo (windowLower n α (k n)) (windowUpper n α (k n)), g n w) :=
            by ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hlow_prob.mul hwin_g) (hhigh_prob.mul hwin_g) hsand_lo hsand_hi
  -- 2. Exterior tail integral vanishes
  have htail_lim : Tendsto (fun n : ℕ ↦ (k n : ℝ) ^ 2 *
      ((∫ w in Ioc (1 : ℝ) (windowLower n α (k n)),
          g n w * ((n : ℝ) * triangleTripleProb n α w)) +
        (∫ w in Ici (windowUpper n α (k n)),
          g n w * ((n : ℝ) * triangleTripleProb n α w))))
      atTop (𝓝 0) := by
    have htail_g := tendsto_binomial_pareto_tail_zero hα0 hα1 ha hk 3 2 4
    have hdom_tail : Tendsto (fun n : ℕ ↦ (2 / a ^ 2) *
        ((k n : ℝ) ^ (4 : ℝ) *
          ((∫ w in Ioc (1 : ℝ) (windowLower n α (k n)), g n w) +
            (∫ w in Ici (windowUpper n α (k n)), g n w))))
        atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul htail_g
    have hn_le_k2 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ (2 / a ^ 2) * (k n : ℝ) ^ 2 := by
      have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
      have hsq_lim : Tendsto (fun n : ℕ ↦ ((k n : ℝ) / Real.sqrt n) ^ 2) atTop (𝓝 (a ^ 2)) :=
        hk.pow 2
      filter_upwards [eventually_gt_atTop 0,
        (tendsto_order.mp hsq_lim).1 (a ^ 2 / 2) (by linarith)] with n hn hgt
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsq_eq : ((k n : ℝ) / Real.sqrt n) ^ 2 = (k n : ℝ) ^ 2 / (n : ℝ) := by
        rw [div_pow, Real.sq_sqrt hnR.le]
      rw [hsq_eq, lt_div_iff₀ hnR] at hgt
      rw [div_mul_eq_mul_div, le_div_iff₀ ha2]
      linarith
    have hwl_gt_one : ∀ᶠ n : ℕ in atTop, 1 < windowLower n α (k n) := by
      have hwl_lim := tendsto_windowLower_rescaled hα0 hα1 ha hk
      have hc_pos : 0 < a ^ (1 / α) * tauConst α :=
        mul_pos (rpow_pos_of_pos ha _) (tauConst_pos hα1)
      have h1 : ∀ᶠ n : ℕ in atTop,
          (a ^ (1 / α) * tauConst α) / 2 < windowLower n α (k n) * (n : ℝ) ^ (-(1 / (2 * α))) :=
        (tendsto_order.mp hwl_lim).1 _ (by linarith)
      have h2 : ∀ᶠ n : ℕ in atTop,
          2 / (a ^ (1 / α) * tauConst α) < (n : ℝ) ^ (1 / (2 * α)) :=
        ((tendsto_rpow_atTop (by positivity : 0 < 1 / (2 * α))).comp hn_top).eventually
          (eventually_gt_atTop _)
      filter_upwards [eventually_gt_atTop 0, h1, h2] with n hn h1n h2n
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hmul := mul_lt_mul'' h1n h2n (div_nonneg hc_pos.le zero_le_two)
        (div_nonneg zero_le_two hc_pos.le)
      have hcan1 : ((a ^ (1 / α) * tauConst α) / 2) * (2 / (a ^ (1 / α) * tauConst α)) = 1 :=
        (div_mul_div_cancel₀' hc_pos.ne' 2 2).trans (div_self two_ne_zero)
      have hcan2 : windowLower n α (k n) * (n : ℝ) ^ (-(1 / (2 * α))) *
          (n : ℝ) ^ (1 / (2 * α)) = windowLower n α (k n) := by
        rw [mul_assoc, ← rpow_add hnR, neg_add_cancel, rpow_zero, mul_one]
      rwa [hcan1, hcan2] at hmul
    have hk_le_n : ∀ᶠ n : ℕ in atTop, k n + 1 < n := by
      have hratio : Tendsto (fun n : ℕ ↦ ((k n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
        have h1 := tendsto_div_n_zero_of_div_sqrt_tendsto hk
        have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hn_top
        simpa [add_div] using h1.add h2
      filter_upwards [eventually_gt_atTop 0,
        (tendsto_order.mp hratio).2 1 zero_lt_one] with n hn hlt
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      exact_mod_cast (div_lt_one hnR).mp hlt
    refine squeeze_zero' ?_ ?_ hdom_tail
    · filter_upwards [eventually_gt_atTop 3, hk_nat.eventually (eventually_gt_atTop 2),
        hwl_gt_one, hwl_le_wu_ev] with n hn3 hk2 hwl1 hwl_le_wu
      refine mul_nonneg (sq_nonneg _) (add_nonneg ?_ ?_)
      · refine setIntegral_nonneg measurableSet_Ioc fun w hw ↦ ?_
        have hw0 : 0 ≤ w := zero_le_one.trans hw.1.le
        have hg_nn : 0 ≤ g n w := by
          dsimp only [g]
          exact mul_nonneg
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (successProb_nonneg hα0 hw0) _))
              (pow_nonneg (sub_nonneg.mpr (successProb_le_one hα0 hw0)) _))
            (paretoPDFReal_nonneg zero_le_one hα0.le w)
        exact mul_nonneg hg_nn (mul_nonneg (Nat.cast_nonneg _) (triangleTripleProb_nonneg hα0 hw0))
      · refine setIntegral_nonneg measurableSet_Ici fun w hw ↦ ?_
        have hw0 : 0 ≤ w := zero_le_one.trans (hwl1.le.trans (hwl_le_wu.trans hw))
        have hg_nn : 0 ≤ g n w := by
          dsimp only [g]
          exact mul_nonneg
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (successProb_nonneg hα0 hw0) _))
              (pow_nonneg (sub_nonneg.mpr (successProb_le_one hα0 hw0)) _))
            (paretoPDFReal_nonneg zero_le_one hα0.le w)
        exact mul_nonneg hg_nn (mul_nonneg (Nat.cast_nonneg _) (triangleTripleProb_nonneg hα0 hw0))
    · filter_upwards [eventually_gt_atTop 3, hk_nat.eventually (eventually_gt_atTop 2),
        hwl_gt_one, hwl_le_wu_ev, hk_le_n, hn_le_k2] with n hn3 hk2 hwl1 hwl_le_wu hkn hn_k2
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hkm_le : k n - 2 ≤ n - 3 := by omega
      have hint_g := integrableOn_binomial_pareto_Ioi (m := n) hα0 hkm_le
      have hwu_ge1 : 1 ≤ windowUpper n α (k n) := hwl1.le.trans hwl_le_wu
      have hlow_le : (∫ w in Ioc (1 : ℝ) (windowLower n α (k n)),
          g n w * ((n : ℝ) * triangleTripleProb n α w)) ≤
          (n : ℝ) * ∫ w in Ioc (1 : ℝ) (windowLower n α (k n)), g n w := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on ?_ ((hint_g.mono_set Ioc_subset_Ioi_self).const_mul _)
          measurableSet_Ioc fun w hw ↦ ?_
        · refine ((hint_g.mono_set Ioc_subset_Ioi_self).const_mul (n : ℝ)).mono'
            ((hint_g.mono_set Ioc_subset_Ioi_self).aestronglyMeasurable.mul
              (measurable_const.mul (measurable_triangleTripleProb n α)).aestronglyMeasurable) ?_
          refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun w hw ↦ ?_)
          have hw0 : 0 ≤ w := zero_le_one.trans hw.1.le
          have hg_nn : 0 ≤ g n w := by
            dsimp only [g]
            exact mul_nonneg
              (mul_nonneg
                (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (successProb_nonneg hα0 hw0) _))
                (pow_nonneg (sub_nonneg.mpr (successProb_le_one hα0 hw0)) _))
              (paretoPDFReal_nonneg zero_le_one hα0.le w)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg_nn
            (mul_nonneg hnR.le (triangleTripleProb_nonneg hα0 hw0)))]
          calc g n w * ((n : ℝ) * triangleTripleProb n α w)
              ≤ g n w * ((n : ℝ) * 1) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (triangleTripleProb_le_one hα0 hw0) hnR.le) hg_nn
            _ = (n : ℝ) * g n w := by ring
        · have hw0 : 0 ≤ w := zero_le_one.trans hw.1.le
          have hg_nn : 0 ≤ g n w := by
            dsimp only [g]
            exact mul_nonneg
              (mul_nonneg
                (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (successProb_nonneg hα0 hw0) _))
                (pow_nonneg (sub_nonneg.mpr (successProb_le_one hα0 hw0)) _))
              (paretoPDFReal_nonneg zero_le_one hα0.le w)
          calc g n w * ((n : ℝ) * triangleTripleProb n α w)
              ≤ g n w * ((n : ℝ) * 1) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (triangleTripleProb_le_one hα0 hw0) hnR.le) hg_nn
            _ = (n : ℝ) * g n w := by ring
      have hhi_le : (∫ w in Ici (windowUpper n α (k n)),
          g n w * ((n : ℝ) * triangleTripleProb n α w)) ≤
          (n : ℝ) * ∫ w in Ici (windowUpper n α (k n)), g n w := by
        rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi, ← integral_const_mul]
        refine setIntegral_mono_on ?_
          ((hint_g.mono_set (Ioi_subset_Ioi hwu_ge1)).const_mul _)
          measurableSet_Ioi fun w hw ↦ ?_
        · refine ((hint_g.mono_set (Ioi_subset_Ioi hwu_ge1)).const_mul (n : ℝ)).mono'
            ((hint_g.mono_set (Ioi_subset_Ioi hwu_ge1)).aestronglyMeasurable.mul
              (measurable_const.mul (measurable_triangleTripleProb n α)).aestronglyMeasurable) ?_
          refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun w hw ↦ ?_)
          have hw0 : 0 ≤ w := zero_le_one.trans (hwu_ge1.trans hw.le)
          have hg_nn : 0 ≤ g n w := by
            dsimp only [g]
            exact mul_nonneg
              (mul_nonneg
                (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (successProb_nonneg hα0 hw0) _))
                (pow_nonneg (sub_nonneg.mpr (successProb_le_one hα0 hw0)) _))
              (paretoPDFReal_nonneg zero_le_one hα0.le w)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg_nn
            (mul_nonneg hnR.le (triangleTripleProb_nonneg hα0 hw0)))]
          calc g n w * ((n : ℝ) * triangleTripleProb n α w)
              ≤ g n w * ((n : ℝ) * 1) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (triangleTripleProb_le_one hα0 hw0) hnR.le) hg_nn
            _ = (n : ℝ) * g n w := by ring
        · have hw0 : 0 ≤ w := zero_le_one.trans (hwu_ge1.trans hw.le)
          have hg_nn : 0 ≤ g n w := by
            dsimp only [g]
            exact mul_nonneg
              (mul_nonneg
                (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (successProb_nonneg hα0 hw0) _))
                (pow_nonneg (sub_nonneg.mpr (successProb_le_one hα0 hw0)) _))
              (paretoPDFReal_nonneg zero_le_one hα0.le w)
          calc g n w * ((n : ℝ) * triangleTripleProb n α w)
              ≤ g n w * ((n : ℝ) * 1) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (triangleTripleProb_le_one hα0 hw0) hnR.le) hg_nn
            _ = (n : ℝ) * g n w := by ring
      have hk4_eq : (k n : ℝ) ^ (4 : ℝ) = (k n : ℝ) ^ 2 * (k n : ℝ) ^ 2 := by
        rw [show (4 : ℝ) = (4 : ℕ) by norm_num, rpow_natCast]
        ring
      have hsum_nonneg : 0 ≤ (∫ w in Ioc (1 : ℝ) (windowLower n α (k n)), g n w) +
          (∫ w in Ici (windowUpper n α (k n)), g n w) := by
        refine add_nonneg (setIntegral_nonneg measurableSet_Ioc fun w hw ↦ ?_)
          (setIntegral_nonneg measurableSet_Ici fun w hw ↦ ?_)
        · have hw0 : 0 ≤ w := zero_le_one.trans hw.1.le
          dsimp only [g]
          exact mul_nonneg
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (successProb_nonneg hα0 hw0) _))
              (pow_nonneg (sub_nonneg.mpr (successProb_le_one hα0 hw0)) _))
            (paretoPDFReal_nonneg zero_le_one hα0.le w)
        · have hw0 : 0 ≤ w := zero_le_one.trans (hwu_ge1.trans hw)
          dsimp only [g]
          exact mul_nonneg
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (successProb_nonneg hα0 hw0) _))
              (pow_nonneg (sub_nonneg.mpr (successProb_le_one hα0 hw0)) _))
            (paretoPDFReal_nonneg zero_le_one hα0.le w)
      calc (k n : ℝ) ^ 2 *
            ((∫ w in Ioc (1 : ℝ) (windowLower n α (k n)),
                g n w * ((n : ℝ) * triangleTripleProb n α w)) +
              (∫ w in Ici (windowUpper n α (k n)),
                g n w * ((n : ℝ) * triangleTripleProb n α w)))
          ≤ (k n : ℝ) ^ 2 * ((n : ℝ) *
              ((∫ w in Ioc (1 : ℝ) (windowLower n α (k n)), g n w) +
                (∫ w in Ici (windowUpper n α (k n)), g n w))) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            linarith
        _ ≤ (k n : ℝ) ^ 2 * (((2 / a ^ 2) * (k n : ℝ) ^ 2) *
              ((∫ w in Ioc (1 : ℝ) (windowLower n α (k n)), g n w) +
                (∫ w in Ici (windowUpper n α (k n)), g n w))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hn_k2 hsum_nonneg) (sq_nonneg _)
        _ = (2 / a ^ 2) * ((k n : ℝ) ^ (4 : ℝ) *
              ((∫ w in Ioc (1 : ℝ) (windowLower n α (k n)), g n w) +
                (∫ w in Ici (windowUpper n α (k n)), g n w))) := by
            rw [hk4_eq]; ring
  -- 3. Combine window + tail to get the full integral limit
  have hfull_int : Tendsto (fun n : ℕ ↦ (k n : ℝ) ^ 2 *
      ∫ w in Ioi (1 : ℝ), g n w * ((n : ℝ) * triangleTripleProb n α w))
      atTop (𝓝 ((a ^ 2 * annealedClusteringLimit α a) * Real.Gamma (1 - α))) := by
    have hsum := htail_lim.add hwin_lim
    rw [zero_add] at hsum
    have hwl_gt_one : ∀ᶠ n : ℕ in atTop, 1 < windowLower n α (k n) := by
      have hwl_lim := tendsto_windowLower_rescaled hα0 hα1 ha hk
      have hc_pos : 0 < a ^ (1 / α) * tauConst α :=
        mul_pos (rpow_pos_of_pos ha _) (tauConst_pos hα1)
      have h1 : ∀ᶠ n : ℕ in atTop,
          (a ^ (1 / α) * tauConst α) / 2 < windowLower n α (k n) * (n : ℝ) ^ (-(1 / (2 * α))) :=
        (tendsto_order.mp hwl_lim).1 _ (by linarith)
      have h2 : ∀ᶠ n : ℕ in atTop,
          2 / (a ^ (1 / α) * tauConst α) < (n : ℝ) ^ (1 / (2 * α)) :=
        ((tendsto_rpow_atTop (by positivity : 0 < 1 / (2 * α))).comp hn_top).eventually
          (eventually_gt_atTop _)
      filter_upwards [eventually_gt_atTop 0, h1, h2] with n hn h1n h2n
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hmul := mul_lt_mul'' h1n h2n (div_nonneg hc_pos.le zero_le_two)
        (div_nonneg zero_le_two hc_pos.le)
      have hcan1 : ((a ^ (1 / α) * tauConst α) / 2) * (2 / (a ^ (1 / α) * tauConst α)) = 1 :=
        (div_mul_div_cancel₀' hc_pos.ne' 2 2).trans (div_self two_ne_zero)
      have hcan2 : windowLower n α (k n) * (n : ℝ) ^ (-(1 / (2 * α))) *
          (n : ℝ) ^ (1 / (2 * α)) = windowLower n α (k n) := by
        rw [mul_assoc, ← rpow_add hnR, neg_add_cancel, rpow_zero, mul_one]
      rwa [hcan1, hcan2] at hmul
    have hk_le_n : ∀ᶠ n : ℕ in atTop, k n + 1 < n := by
      have hratio : Tendsto (fun n : ℕ ↦ ((k n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
        have h1 := tendsto_div_n_zero_of_div_sqrt_tendsto hk
        have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hn_top
        simpa [add_div] using h1.add h2
      filter_upwards [eventually_gt_atTop 0,
        (tendsto_order.mp hratio).2 1 zero_lt_one] with n hn hlt
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      exact_mod_cast (div_lt_one hnR).mp hlt
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop 3, hk_nat.eventually (eventually_gt_atTop 2),
      hwl_gt_one, hwl_le_wu_ev, hk_le_n] with n hn3 hk2 hwl1 hwl_le_wu hkn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hkm_le : k n - 2 ≤ n - 3 := by omega
    have hint_g := integrableOn_binomial_pareto_Ioi (m := n) hα0 hkm_le
    have hint_all : IntegrableOn (fun w ↦ g n w * ((n : ℝ) * triangleTripleProb n α w))
        (Ioi (1 : ℝ)) := by
      refine (hint_g.const_mul (n : ℝ)).mono'
        (hint_g.aestronglyMeasurable.mul
          (measurable_const.mul (measurable_triangleTripleProb n α)).aestronglyMeasurable) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun w hw ↦ ?_)
      have hw0 : 0 ≤ w := zero_le_one.trans hw.le
      have hg_nn : 0 ≤ g n w := by
        dsimp only [g]
        exact mul_nonneg
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (successProb_nonneg hα0 hw0) _))
            (pow_nonneg (sub_nonneg.mpr (successProb_le_one hα0 hw0)) _))
          (paretoPDFReal_nonneg zero_le_one hα0.le w)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg_nn
        (mul_nonneg hnR.le (triangleTripleProb_nonneg hα0 hw0)))]
      calc g n w * ((n : ℝ) * triangleTripleProb n α w)
          ≤ g n w * ((n : ℝ) * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (triangleTripleProb_le_one hα0 hw0) hnR.le) hg_nn
        _ = (n : ℝ) * g n w := by ring
    set f := fun w : ℝ ↦ g n w * ((n : ℝ) * triangleTripleProb n α w)
    have h_ioi_split : Ioc (1 : ℝ) (windowLower n α (k n)) ∪ Ioi (windowLower n α (k n)) =
        Ioi (1 : ℝ) := Ioc_union_Ioi_eq_Ioi hwl1.le
    have h_disj_a : Disjoint (Ioc (1 : ℝ) (windowLower n α (k n)))
        (Ioi (windowLower n α (k n))) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.out.not_ge h1.2
    have hint_a : ∫ w in Ioi (1 : ℝ), f w =
        (∫ w in Ioc (1 : ℝ) (windowLower n α (k n)), f w) +
          ∫ w in Ioi (windowLower n α (k n)), f w := by
      rw [← h_ioi_split, setIntegral_union h_disj_a measurableSet_Ioi
        (hint_all.mono_set Ioc_subset_Ioi_self)
        (hint_all.mono_set (Ioi_subset_Ioi hwl1.le))]
    have hint_b : ∫ w in Ioi (windowLower n α (k n)), f w =
        (∫ w in Ioo (windowLower n α (k n)) (windowUpper n α (k n)), f w) +
          ∫ w in Ici (windowUpper n α (k n)), f w := by
      rcases hwl_le_wu.eq_or_lt with heq | hlt
      · rw [heq, Ioo_self, setIntegral_empty, zero_add, integral_Ici_eq_integral_Ioi]
      · have hu_eq : Ioo (windowLower n α (k n)) (windowUpper n α (k n)) ∪
            Ici (windowUpper n α (k n)) = Ioi (windowLower n α (k n)) :=
          Ioo_union_Ici_eq_Ioi hlt
        have hdisj_b : Disjoint (Ioo (windowLower n α (k n)) (windowUpper n α (k n)))
            (Ici (windowUpper n α (k n))) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_ge h2
        have hwu_ge1 : 1 ≤ windowUpper n α (k n) := hwl1.le.trans hwl_le_wu
        have hint_ici : IntegrableOn f (Ici (windowUpper n α (k n))) := by
          rw [integrableOn_Ici_iff_integrableOn_Ioi]
          exact hint_all.mono_set (Ioi_subset_Ioi hwu_ge1)
        rw [← hu_eq, setIntegral_union hdisj_b measurableSet_Ici
          (hint_all.mono_set (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hwl1.le)))
          hint_ici]
    rw [hint_a, hint_b]
    ring
  -- 4. Prefactor limit `((n / k_n^2) * (k_n^2 / C(k_n, 2)) * (C(n - 1, 2) / n^2)) → 1 / a^2`
  have hpref_lim : Tendsto (fun n : ℕ ↦
      ((n : ℝ) / (k n : ℝ) ^ 2) *
        (((k n : ℝ) ^ 2 / (Nat.choose (k n) 2 : ℝ)) *
          ((Nat.choose (n - 1) 2 : ℝ) / (n : ℝ) ^ 2)))
      atTop (𝓝 (1 / a ^ 2)) := by
    have hn_div_k2 : Tendsto (fun n : ℕ ↦ (n : ℝ) / (k n : ℝ) ^ 2) atTop (𝓝 (1 / a ^ 2)) := by
      have hinv : Tendsto (fun n : ℕ ↦ (((k n : ℝ) / Real.sqrt n) ^ 2)⁻¹)
          atTop (𝓝 ((a ^ 2)⁻¹)) :=
        (hk.pow 2).inv₀ (pow_ne_zero 2 ha.ne')
      rw [← one_div] at hinv
      refine hinv.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [div_pow, Real.sq_sqrt hnR.le, inv_div]
    have hk2_div_c : Tendsto (fun n : ℕ ↦ (k n : ℝ) ^ 2 / (Nat.choose (k n) 2 : ℝ))
        atTop (𝓝 2) := by
      have hlim2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (1 - 1 / (k n : ℝ))) atTop (𝓝 2) := by
        have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / (k n : ℝ)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hk_top)
        rw [sub_zero] at h1
        have hdiv : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (1 - 1 / (k n : ℝ)))
            atTop (𝓝 ((2 : ℝ) / 1)) :=
          tendsto_const_nhds.div h1 one_ne_zero
        rwa [div_one] at hdiv
      refine hlim2.congr' ?_
      filter_upwards [hk_nat.eventually (eventually_gt_atTop 2)] with n hk2
      have hkR : (0 : ℝ) < k n := Nat.cast_pos.mpr (by omega)
      have hsub1 : (k n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) < k n := by exact_mod_cast hk2
        linarith
      rw [choose_two_cast_real]
      field_simp [hkR.ne', hsub1]
    have hc_div_n2 : Tendsto (fun n : ℕ ↦ (Nat.choose (n - 1) 2 : ℝ) / (n : ℝ) ^ 2)
        atTop (𝓝 (1 / 2)) := by
      have hlim_half : Tendsto
          (fun n : ℕ ↦ ((1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ))) / 2) atTop (𝓝 (1 / 2)) := by
        have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hn_top)
        have h2 : Tendsto (fun n : ℕ ↦ 1 - 2 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hn_top)
        rw [sub_zero] at h1 h2
        simpa using (h1.mul h2).div_const 2
      refine hlim_half.congr' ?_
      filter_upwards [eventually_gt_atTop 3] with n hn3
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have h1_le_n : 1 ≤ n := by omega
      have hcast_n1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub h1_le_n, Nat.cast_one]
      rw [choose_two_cast_real, hcast_n1]
      field_simp [hnR.ne']
      ring
    simpa [one_div_mul_one_div] using hn_div_k2.mul (hk2_div_c.mul hc_div_n2)
  -- 5. Combine numerator and denominator limits
  have hnum_lim : Tendsto (fun n : ℕ ↦ ((k n : ℝ) ^ 2 / (n : ℝ)) * annealedClusteringNum n α (k n))
      atTop (𝓝 (Real.Gamma (1 - α) * annealedClusteringLimit α a)) := by
    have hprod := hpref_lim.mul hfull_int
    have hlim_eq : (1 / a ^ 2) * ((a ^ 2 * annealedClusteringLimit α a) * Real.Gamma (1 - α)) =
        Real.Gamma (1 - α) * annealedClusteringLimit α a := by
      field_simp [ha.ne']
    rw [hlim_eq] at hprod
    have hk_le_n : ∀ᶠ n : ℕ in atTop, k n + 1 < n := by
      have hratio : Tendsto (fun n : ℕ ↦ ((k n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
        have h1 := tendsto_div_n_zero_of_div_sqrt_tendsto hk
        have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hn_top
        simpa [add_div] using h1.add h2
      filter_upwards [eventually_gt_atTop 0,
        (tendsto_order.mp hratio).2 1 zero_lt_one] with n hn hlt
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      exact_mod_cast (div_lt_one hnR).mp hlt
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 3, hk_nat.eventually (eventually_gt_atTop 2),
      hk_le_n] with n hn3 hk2 hkn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hkR : (0 : ℝ) < k n := Nat.cast_pos.mpr (by omega)
    have hcho_ne : (Nat.choose (k n) 2 : ℝ) ≠ 0 := by
      have hpos : 0 < Nat.choose (k n) 2 := Nat.choose_pos (by omega)
      exact Nat.cast_ne_zero.mpr hpos.ne'
    have hexp_eq : (n - 3) - (k n - 2) = n - 1 - k n := by omega
    rw [annealedClusteringNum_def]
    have hint_eq : (∫ w in Ioi (1 : ℝ), g n w * ((n : ℝ) * triangleTripleProb n α w)) =
        (n : ℝ) * ∫ w in Ioi (1 : ℝ),
          ((Nat.choose (n - 3) (k n - 2) : ℝ) * successProb n α w ^ (k n - 2) *
            (1 - successProb n α w) ^ (n - 1 - k n)) *
          triangleTripleProb n α w * paretoPDFReal 1 α w := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
      dsimp only [g]
      rw [hexp_eq]
      ring
    rw [hint_eq]
    field_simp [hnR.ne', hkR.ne', hcho_ne]
  have hquot := hnum_lim.div hden_lim hG.ne'
  have hquot_val : (Real.Gamma (1 - α) * annealedClusteringLimit α a) / Real.Gamma (1 - α) =
      annealedClusteringLimit α a := mul_div_cancel_left₀ _ hG.ne'
  rw [hquot_val] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hk_nat.eventually (eventually_gt_atTop 0)] with n hn hk0
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hkR : (0 : ℝ) < k n := Nat.cast_pos.mpr hk0
  rw [Pi.div_apply, annealedClusteringFn_def]
  field_simp [hnR.ne', hkR.ne']

/-- Specialization of `tendsto_annealedClusteringFn` to `k_n = ⌊a √n⌋`
(Theorem 1, eq. `eq:analytical_clustering_app`). -/
theorem tendsto_annealedClusteringFn_floor {α a : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ annealedClusteringFn n α ⌊a * Real.sqrt n⌋₊)
      atTop (𝓝 (annealedClusteringLimit α a)) := by
  refine tendsto_annealedClusteringFn hα0 hα1 ha ?_
  have hlim : Tendsto (fun n : ℕ ↦ a * Real.sqrt n) atTop atTop :=
    Tendsto.const_mul_atTop ha (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlow : ∀ᶠ n : ℕ in atTop,
      a - 1 / Real.sqrt n ≤ (⌊a * Real.sqrt n⌋₊ : ℝ) / Real.sqrt n := by
    filter_upwards [eventually_gt_atTop 0,
      hlim.eventually (eventually_ge_atTop (0 : ℝ))] with n hn _
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
    have hfl : a * Real.sqrt n - 1 ≤ (⌊a * Real.sqrt n⌋₊ : ℝ) :=
      (Nat.sub_one_lt_floor _).le
    rw [le_div_iff₀ hsq, sub_mul, div_mul_cancel₀ _ hsq.ne']
    exact hfl
  have hhigh : ∀ᶠ n : ℕ in atTop,
      (⌊a * Real.sqrt n⌋₊ : ℝ) / Real.sqrt n ≤ a := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
    rw [div_le_iff₀ hsq]
    exact Nat.floor_le (by positivity)
  have hinv0 : Tendsto (fun n : ℕ ↦ a - 1 / Real.sqrt n) atTop (𝓝 a) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv0 tendsto_const_nhds hlow hhigh

/-! ### Part 3: Counterexamples to Source Discrepancies in Section I -/

/-- Counterexample to the sign `(α / (α - 1))` in equation (S16) of `draft_short.tex`:
at `α = 1/2`, `w = 1`, `n = 1`, the source's right-hand side evaluates to `-1 < 0`,
whereas the true integral `∫_0^{w n^{-1/α}} (1 - e^{-s}) α s^{-(α + 1)} ds` is strictly positive
and bounded above by `(α / (1 - α)) w^{1 - α} n^{1 - 1/α} = 1` (`successProb_sub_bound`). -/
theorem erratum_S16_sign_counterexample :
    ((1 / 2 : ℝ) / ((1 / 2 : ℝ) - 1)) * (1 : ℝ) ^ (1 - (1 / 2 : ℝ)) *
        (1 : ℝ) ^ (1 - 1 / (1 / 2 : ℝ)) < 0 ∧
      0 < ((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ))) * (1 : ℝ) ^ (1 - (1 / 2 : ℝ)) *
        (1 : ℝ) ^ (1 - 1 / (1 / 2 : ℝ)) := by
  norm_num

/-- Counterexample to the extra factor `α` in equation (S29) of `draft_short.tex`:
for `α = 1/2` and `k_n = ⌊√n⌋`, `(k_n^2 / n) * annealedDegreeCount n (1/2) (k_n)` converges
to `Γ(1/2) > 0` (`tendsto_annealedDegreeCount_scaled`), so it cannot converge to
`(1/2) * Γ(1/2)`. -/
theorem erratum_S29_factor_counterexample :
    ¬ Tendsto
      (fun n : ℕ ↦ ((⌊(1 : ℝ) * Real.sqrt n⌋₊ : ℝ) ^ 2 / (n : ℝ)) *
        annealedDegreeCount n (1 / 2) ⌊(1 : ℝ) * Real.sqrt n⌋₊)
      atTop (𝓝 ((1 / 2 : ℝ) * Real.Gamma (1 - 1 / 2))) := by
  intro hfalse
  have htrue : Tendsto
      (fun n : ℕ ↦ ((⌊(1 : ℝ) * Real.sqrt n⌋₊ : ℝ) ^ 2 / (n : ℝ)) *
        annealedDegreeCount n (1 / 2) ⌊(1 : ℝ) * Real.sqrt n⌋₊)
      atTop (𝓝 (Real.Gamma (1 - 1 / 2))) := by
    refine tendsto_annealedDegreeCount_scaled (by norm_num) (by norm_num) zero_lt_one ?_
    have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) * Real.sqrt n) atTop atTop :=
      Tendsto.const_mul_atTop zero_lt_one
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hlow : ∀ᶠ n : ℕ in atTop,
        1 - 1 / Real.sqrt n ≤ (⌊(1 : ℝ) * Real.sqrt n⌋₊ : ℝ) / Real.sqrt n := by
      filter_upwards [eventually_gt_atTop 0,
        hlim.eventually (eventually_ge_atTop (0 : ℝ))] with n hn _
      have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      rw [le_div_iff₀ hsq, sub_mul, div_mul_cancel₀ _ hsq.ne']
      exact (Nat.sub_one_lt_floor _).le
    have hhigh : ∀ᶠ n : ℕ in atTop,
        (⌊(1 : ℝ) * Real.sqrt n⌋₊ : ℝ) / Real.sqrt n ≤ 1 := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      rw [div_le_iff₀ hsq]
      exact Nat.floor_le (by positivity)
    have hinv0 : Tendsto (fun n : ℕ ↦ 1 - 1 / Real.sqrt n) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv0 tendsto_const_nhds hlow hhigh
  have heq := tendsto_nhds_unique hfalse htrue
  have hG : 0 < Real.Gamma (1 - 1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  linarith

end Papers.arxiv_2603_13159
