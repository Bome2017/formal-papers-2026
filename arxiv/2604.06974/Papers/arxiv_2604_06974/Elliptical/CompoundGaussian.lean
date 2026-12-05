module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Pierre Delmas and Habti Abeida, "The Gaussian data assumption does not always lead to the
largest CRB" (arXiv metadata title: "The Gaussian data assumption does not always lead to the
largest Cramér-Rao bound"), arXiv:2604.06974 (v2), https://arxiv.org/abs/2604.06974. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2604_06974.Elliptical.Result3iAndii

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.InverseGamma.Basic
import TauCeti.Probability.Distributions.InverseGamma.Moments

/-!
# Abeida–Delmas Identity, Compound Gaussian Generators, and Result 3(iii)

Formalizes Section IV-D Result 3(iii) and lines 536–553 of
`paper4.tex` (`arXiv:2604.06974v2`) by Jean-Pierre Delmas and Habti Abeida:
1. Abeida–Delmas IBP identity (`abeida_delmas_integral_identity`), $\varphi' \le 0$ criterion, and
   Gaussian equality characterization.
2. Compound Gaussian generators `compoundGaussianDeriv` and `compoundGaussianGenerator`, uniform
   kernel bounds, differentiation under the integral, and Tonelli normalization/first moment.
3. Cauchy–Schwarz $[g'(t)]^2 \le g(t) g''(t)$, $\varphi'(t) \le 0$, and equality iff
   $\mu_\tau = \delta_1$.
4. General `compoundGaussianRegularGenerator`, `result3iii_compoundGaussian_crb`, two-point
   witness `exists_result3iii_two_point_witness`, and Student-$t$ ($\nu = 4$) witness
   `exists_result3iii_student_t_witness`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2604_06974

open MeasureTheory Real Set Filter
open scoped Topology Matrix Kronecker MatrixOrder ENNReal

private lemma eq_on_Ioi_one_of_deriv_ae_zero {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (deriv f x) x)
    (hae : deriv f =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] 0) {q : ℝ} (hq : 0 < q) : f q = f 1 := by
  have hae' : deriv f =ᵐ[volume.restrict (Set.uIoc (1 : ℝ) q)] 0 :=
    ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ lt_trans (lt_min one_pos hq) hx.1) hae
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hf x (lt_of_lt_of_le (lt_min one_pos hq) hx.1))
    ((intervalIntegrable_const (c := (0 : ℝ))).congr_ae hae'.symm)
  rw [intervalIntegral.integral_congr_ae_restrict hae'] at hsub
  simp only [Pi.zero_apply, intervalIntegral.integral_zero] at hsub
  linarith

/-! ### 1. Abeida–Delmas integration-by-parts identity (`paper4.tex`, lines 538–547) -/

/-- Derivative of the score generator $\varphi(t) = -2 g'(t) / g(t)$ when $g(t) \ne 0$. -/
theorem hasDerivAt_ellipticalPhi {g : ℝ → ℝ} {t : ℝ}
    (hg1 : DifferentiableAt ℝ g t) (hg2 : DifferentiableAt ℝ (deriv g) t) (hg0 : g t ≠ 0) :
    HasDerivAt (ellipticalPhi g)
      (-2 * (deriv (deriv g) t * g t - (deriv g t) ^ 2) / (g t) ^ 2) t := by
  rw [show ellipticalPhi g = fun x ↦ -2 * deriv g x / g x from funext (ellipticalPhi_def g)]
  exact ((hg2.hasDerivAt.const_mul (-2)).div hg1.hasDerivAt hg0).congr_deriv (by ring)

/-- Formula for `deriv (ellipticalPhi g) t` when $g$ is twice differentiable and $g(t) \ne 0$. -/
theorem deriv_ellipticalPhi {g : ℝ → ℝ} {t : ℝ}
    (hg1 : DifferentiableAt ℝ g t) (hg2 : DifferentiableAt ℝ (deriv g) t) (hg0 : g t ≠ 0) :
    deriv (ellipticalPhi g) t = -2 * (deriv (deriv g) t * g t - (deriv g t) ^ 2) / (g t) ^ 2 :=
  (hasDerivAt_ellipticalPhi hg1 hg2 hg0).deriv

/-- Product derivative identity for $q^{n/2 + 1} \varphi(q) g(q)$ at $q > 0$. -/
theorem hasDerivAt_rpow_half_add_one_mul_ellipticalPhi_mul (n : ℕ) {g : ℝ → ℝ} {q : ℝ}
    (hq : 0 < q) (hg0 : g q ≠ 0) (hg1 : DifferentiableAt ℝ g q)
    (hg2 : DifferentiableAt ℝ (deriv g) q) :
    HasDerivAt (fun t : ℝ ↦ t ^ ((n : ℝ) / 2 + 1) * ellipticalPhi g t * g t)
      (((n : ℝ) / 2 + 1) * q ^ ((n : ℝ) / 2) * ellipticalPhi g q * g q +
        q ^ ((n : ℝ) / 2 + 1) * deriv (ellipticalPhi g) q * g q -
        (1 / 2 : ℝ) * q ^ ((n : ℝ) / 2 + 1) * (ellipticalPhi g q) ^ 2 * g q) q := by
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ ((n : ℝ) / 2 + 1))
      (((n : ℝ) / 2 + 1) * q ^ ((n : ℝ) / 2)) q := by
    simpa [add_sub_cancel_right] using
      Real.hasDerivAt_rpow_const (p := (n : ℝ) / 2 + 1) (Or.inl hq.ne')
  refine ((hrpow.mul (hasDerivAt_ellipticalPhi hg1 hg2 hg0).differentiableAt.hasDerivAt).mul
    hg1.hasDerivAt).congr_deriv ?_
  have hdg : deriv g q = -(1 / 2 : ℝ) * ellipticalPhi g q * g q := by
    rw [ellipticalPhi_def]; field_simp [hg0]
  simp only [Pi.mul_apply, hdg]; ring

/-- **Abeida–Delmas identity (`paper4.tex`, lines 538–547)** via integration by parts on
$F(q) = q^{n/2 + 1} \varphi(q) g(q)$. -/
theorem abeida_delmas_integral_identity {n : ℕ} (G : RegularEllipticalGenerator n)
    (hgd2 : ∀ q > 0, DifferentiableAt ℝ (deriv G.g) q)
    (hint_phi' : IntegrableOn
      (fun q : ℝ ↦ q ^ 2 * deriv (ellipticalPhi G.g) q * radialPDF n G.g q) (Set.Ioi (0 : ℝ)))
    (hlim0 : Tendsto (fun q : ℝ ↦ q ^ ((n : ℝ) / 2 + 1) * ellipticalPhi G.g q * G.g q)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hlimTop : Tendsto (fun q : ℝ ↦ q ^ ((n : ℝ) / 2 + 1) * ellipticalPhi G.g q * G.g q)
      atTop (𝓝 0)) :
    ∫ q in Set.Ioi (0 : ℝ), q ^ 2 * deriv (ellipticalPhi G.g) q * radialPDF n G.g q =
      (1 / 2 : ℝ) *
          (∫ q in Set.Ioi (0 : ℝ), q ^ 2 * (ellipticalPhi G.g q) ^ 2 * radialPDF n G.g q) -
        (n : ℝ) * ((n : ℝ) + 2) / 2 := by
  let F : ℝ → ℝ := fun q ↦
    if q ≤ 0 then 0 else q ^ ((n : ℝ) / 2 + 1) * ellipticalPhi G.g q * G.g q
  let F' : ℝ → ℝ := fun q ↦ ellipticalDelta n *
    (((n : ℝ) / 2 + 1) * ((q * ellipticalPhi G.g q) * radialPDF n G.g q) +
      q ^ 2 * deriv (ellipticalPhi G.g) q * radialPDF n G.g q -
      (1 / 2 : ℝ) * (q ^ 2 * (ellipticalPhi G.g q) ^ 2 * radialPDF n G.g q))
  have hcont0 : ContinuousWithinAt F (Set.Ici (0 : ℝ)) 0 := by
    rw [ContinuousWithinAt, show F 0 = 0 by simp [F], Metric.tendsto_nhdsWithin_nhds]
    intro ε hε; obtain ⟨δ, hδ, hlim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim0 ε hε
    exact ⟨δ, hδ, fun q hq hqd ↦ (eq_or_lt_of_le (Set.mem_Ici.mp hq)).elim
      (fun h0 ↦ by simpa [F, ← h0] using hε)
      (fun hp ↦ by simpa [F, not_le.mpr hp] using hlim hp hqd)⟩
  have hderiv : ∀ q ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F' q) q := fun q hq ↦ by
    have hraw := hasDerivAt_rpow_half_add_one_mul_ellipticalPhi_mul n hq (G.g_pos q hq).ne'
      (G.differentiableOn_g.differentiableAt (isOpen_Ioi.mem_nhds hq)) (hgd2 q hq)
    have hev : F =ᶠ[𝓝 q] fun t : ℝ ↦ t ^ ((n : ℝ) / 2 + 1) * ellipticalPhi G.g t * G.g t := by
      filter_upwards [isOpen_Ioi.mem_nhds hq] with t (ht : 0 < t); simp [F, not_le.mpr ht]
    refine (hraw.congr_of_eventuallyEq hev).congr_deriv ?_
    have hp1 : q ^ ((n : ℝ) / 2) = q * q ^ ((n : ℝ) / 2 - 1) := by
      rw [Real.rpow_sub_one hq.ne', mul_div_cancel₀ _ hq.ne']
    have hp2 : q ^ ((n : ℝ) / 2 + 1) = q ^ 2 * q ^ ((n : ℝ) / 2 - 1) := by
      rw [show (n : ℝ) / 2 + 1 = 2 + ((n : ℝ) / 2 - 1) by ring, Real.rpow_add hq, Real.rpow_two]
    dsimp only [F']; rw [radialPDF_of_pos hq, hp1,
      hp2]; field_simp [ellipticalDelta_ne_zero G.n_pos]
  have h1 := G.integrable_score.const_mul ((n : ℝ) / 2 + 1)
  have h3 := G.integrable_sq_score.const_mul (1 / 2 : ℝ)
  have h12 : Integrable (fun q : ℝ ↦ ((n : ℝ) / 2 + 1) * ((q * ellipticalPhi G.g q) *
      radialPDF n G.g q) + q ^ 2 * deriv (ellipticalPhi G.g) q * radialPDF n G.g q)
      (volume.restrict (Set.Ioi (0 : ℝ))) := h1.add hint_phi'
  have hibp := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv
    ((h12.sub h3).const_mul (ellipticalDelta n))
    (hlimTop.congr' (by filter_upwards [eventually_gt_atTop 0] with q hq; simp [F, not_le.mpr hq]))
  rw [show F 0 = 0 by simp [F], sub_zero] at hibp
  have heval : ∫ q in Set.Ioi (0 : ℝ), F' q = ellipticalDelta n * (((n : ℝ) / 2 + 1) * (n : ℝ) +
      (∫ q in Set.Ioi (0 : ℝ), q ^ 2 * deriv (ellipticalPhi G.g) q * radialPDF n G.g q) -
      (1 / 2 : ℝ) *
        (∫ q in Set.Ioi (0 : ℝ), q ^ 2 * (ellipticalPhi G.g q) ^ 2 * radialPDF n G.g q)) := by
    dsimp only [F']
    rw [integral_const_mul, integral_sub h12 h3, integral_add h1 hint_phi',
      integral_const_mul, integral_const_mul, G.integral_score]
  rw [heval] at hibp
  linarith [(mul_eq_zero.mp hibp).resolve_left (ellipticalDelta_ne_zero G.n_pos)]

/-- **Abeida–Delmas formula for $a_{1,n}(g)$** (`paper4.tex`, lines 546–547). -/
theorem ellipticalA1_eq_half_add_of_ibp {n : ℕ} (G : RegularEllipticalGenerator n)
    (hgd2 : ∀ q > 0, DifferentiableAt ℝ (deriv G.g) q)
    (hint_phi' : IntegrableOn
      (fun q : ℝ ↦ q ^ 2 * deriv (ellipticalPhi G.g) q * radialPDF n G.g q) (Set.Ioi (0 : ℝ)))
    (hlim0 : Tendsto (fun q : ℝ ↦ q ^ ((n : ℝ) / 2 + 1) * ellipticalPhi G.g q * G.g q)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hlimTop : Tendsto (fun q : ℝ ↦ q ^ ((n : ℝ) / 2 + 1) * ellipticalPhi G.g q * G.g q)
      atTop (𝓝 0)) :
    ellipticalA1 n G.g = 1 / 2 +
      (∫ q in Set.Ioi (0 : ℝ), q ^ 2 * deriv (ellipticalPhi G.g) q * radialPDF n G.g q) /
        ((n : ℝ) * ((n : ℝ) + 2)) := by
  have hn := G.n_pos; have hnn2 : (n : ℝ) * ((n : ℝ) + 2) ≠ 0 := by positivity
  rw [ellipticalA1_def, abeida_delmas_integral_identity G hgd2 hint_phi' hlim0 hlimTop]
  field_simp [hnn2]; ring

/-- If $\varphi'(q) \le 0$ on $(0, \infty)$, then $a_{1,n}(g) \le 1/2$ and $a_{2,n}(g) \le 0$. -/
theorem ellipticalA1_le_half_and_ellipticalA2_le_zero_of_phi_deriv_nonpos {n : ℕ}
    (G : RegularEllipticalGenerator n) (hgd2 : ∀ q > 0, DifferentiableAt ℝ (deriv G.g) q)
    (hint_phi' : IntegrableOn
      (fun q : ℝ ↦ q ^ 2 * deriv (ellipticalPhi G.g) q * radialPDF n G.g q) (Set.Ioi (0 : ℝ)))
    (hlim0 : Tendsto (fun q : ℝ ↦ q ^ ((n : ℝ) / 2 + 1) * ellipticalPhi G.g q * G.g q)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hlimTop : Tendsto (fun q : ℝ ↦ q ^ ((n : ℝ) / 2 + 1) * ellipticalPhi G.g q * G.g q)
      atTop (𝓝 0)) (hphi' : ∀ q > 0, deriv (ellipticalPhi G.g) q ≤ 0) :
    ellipticalA1 n G.g ≤ 1 / 2 ∧ ellipticalA2 n G.g ≤ 0 := by
  have hn := G.n_pos; have hnn2 : 0 < (n : ℝ) * ((n : ℝ) + 2) := by positivity
  have hneg : ∫ q in Set.Ioi (0 : ℝ),
      q ^ 2 * deriv (ellipticalPhi G.g) q * radialPDF n G.g q ≤ 0 := by
    have hnn := setIntegral_nonneg measurableSet_Ioi (μ := volume) fun q (hq : 0 < q) ↦
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (sq_nonneg q) (hphi' q hq)) (radialPDF_nonneg hn (fun t ht ↦ (G.g_pos t ht).le) q))
    rw [integral_neg] at hnn; linarith
  have hA1 : ellipticalA1 n G.g ≤ 1 / 2 := by
    rw [ellipticalA1_eq_half_add_of_ibp G hgd2 hint_phi' hlim0 hlimTop]
    exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hneg hnn2.le)
  have h2 : 2 * ellipticalA1 n G.g ≤ 1 := by
    rw [two_mul]; exact (add_le_add hA1 hA1).trans_eq (by norm_num)
  refine ⟨hA1, ?_⟩; rw [ellipticalA2_def]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr h2)

/-- **Gaussian equality characterization (`paper4.tex`, lines 550–552)**: when $\varphi'(q) \le 0$
on $(0, \infty)$, $(a_{1,n}(g), a_{2,n}(g)) = (1/2, 0)$ iff $g = g_{\mathrm{Gaus},n}$ on
$(0, \infty)$. -/
theorem ellipticalA1_eq_half_and_ellipticalA2_eq_zero_iff_of_phi_deriv_nonpos {n : ℕ}
    (G : RegularEllipticalGenerator n) (hgd2 : ∀ q > 0, DifferentiableAt ℝ (deriv G.g) q)
    (hint_phi' : IntegrableOn
      (fun q : ℝ ↦ q ^ 2 * deriv (ellipticalPhi G.g) q * radialPDF n G.g q) (Set.Ioi (0 : ℝ)))
    (hlim0 : Tendsto (fun q : ℝ ↦ q ^ ((n : ℝ) / 2 + 1) * ellipticalPhi G.g q * G.g q)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hlimTop : Tendsto (fun q : ℝ ↦ q ^ ((n : ℝ) / 2 + 1) * ellipticalPhi G.g q * G.g q)
      atTop (𝓝 0)) (hphi' : ∀ q > 0, deriv (ellipticalPhi G.g) q ≤ 0) :
    (ellipticalA1 n G.g = 1 / 2 ∧ ellipticalA2 n G.g = 0) ↔
      ∀ q > 0, G.g q = gaussianGenerator n q := by
  have hn := G.n_pos
  constructor
  · rintro ⟨hA1, _⟩
    have hnn2 : (n : ℝ) * ((n : ℝ) + 2) ≠ 0 := by positivity
    rw [ellipticalA1_eq_half_add_of_ibp G hgd2 hint_phi' hlim0 hlimTop] at hA1
    have h_int0 : ∫ q in Set.Ioi (0 : ℝ),
        -(q ^ 2 * deriv (ellipticalPhi G.g) q * radialPDF n G.g q) = 0 := by
      rw [integral_neg, (div_eq_zero_iff.mp (add_eq_left.mp hA1)).resolve_right hnn2, neg_zero]
    have h_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        (fun q : ℝ ↦ -(q ^ 2 * deriv (ellipticalPhi G.g) q * radialPDF n G.g q)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with q (hq : 0 < q)
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (sq_nonneg q) (hphi' q hq)) (radialPDF_nonneg hn (fun t ht ↦ (G.g_pos t ht).le) q))
    have h_deriv_ae : deriv (ellipticalPhi G.g) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi,
        (setIntegral_eq_zero_iff_of_nonneg_ae h_nn hint_phi'.neg).mp h_int0]
        with q (hq : 0 < q) hq0
      exact (mul_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp hq0)).resolve_right
        (radialPDF_pos hn hq (G.g_pos q hq)).ne')).resolve_left (sq_pos_of_pos hq).ne'
    have hphi_const : ∀ q > 0, ellipticalPhi G.g q = ellipticalPhi G.g 1 := fun q hq ↦
      eq_on_Ioi_one_of_deriv_ae_zero (fun x hx ↦ (hasDerivAt_ellipticalPhi
        (G.differentiableOn_g.differentiableAt (isOpen_Ioi.mem_nhds hx))
        (hgd2 x hx) (G.g_pos x hx).ne').differentiableAt.hasDerivAt) h_deriv_ae hq
    have hc1 : ellipticalPhi G.g 1 = 1 := by
      have hscore := G.integral_score
      rw [setIntegral_congr_fun measurableSet_Ioi fun q hq ↦ by
          rw [hphi_const q hq, show q * ellipticalPhi G.g 1 * radialPDF n G.g q =
            ellipticalPhi G.g 1 * (q * radialPDF n G.g q) by ring],
        integral_const_mul, G.integral_mul_radialPDF] at hscore
      exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') (by rw [one_mul]; exact hscore)
    have hphi1 : ∀ q > 0, ellipticalPhi G.g q = 1 := fun q hq ↦ (hphi_const q hq).trans hc1
    have hint_a0 : IntegrableOn
        (fun q : ℝ ↦ q * (ellipticalPhi G.g q) ^ 2 * radialPDF n G.g q) (Set.Ioi (0 : ℝ)) :=
      G.integrable_mul_radialPDF.congr_fun
        (fun q hq ↦ by dsimp only; rw [hphi1 q hq, one_pow, mul_one]) measurableSet_Ioi
    exact (ellipticalA0_eq_one_iff G hint_a0).mp (by
      rw [ellipticalA0_def, setIntegral_congr_fun measurableSet_Ioi
        (g := fun q : ℝ ↦ q * radialPDF n G.g q)
        fun q hq ↦ by rw [hphi1 q hq, one_pow, mul_one], G.integral_mul_radialPDF,
        div_self (Nat.cast_ne_zero.mpr hn.ne')])
  · intro heq
    have hphi1 : ∀ q ∈ Set.Ioi (0 : ℝ), ellipticalPhi G.g q = 1 := fun q hq ↦ by
      have hev : G.g =ᶠ[𝓝 q] gaussianGenerator n := by
        filter_upwards [isOpen_Ioi.mem_nhds hq] with t ht; exact heq t ht
      rw [ellipticalPhi_def, hev.deriv_eq, heq q hq, ← ellipticalPhi_def,
        ellipticalPhi_gaussianGenerator]
    have hA1 : ellipticalA1 n G.g = 1 / 2 := by
      rw [ellipticalA1_def, setIntegral_congr_fun measurableSet_Ioi
        (g := fun q : ℝ ↦ q ^ 2 * (ellipticalPhi (gaussianGenerator n) q) ^ 2 *
          radialPDF n (gaussianGenerator n) q)
        fun q hq ↦ by
          dsimp only; rw [hphi1 q hq, radialPDF_of_pos hq, radialPDF_of_pos hq, heq q hq,
            ellipticalPhi_gaussianGenerator],
        ← ellipticalA1_def, ellipticalA1_gaussianGenerator hn]; norm_num
    exact ⟨hA1, by rw [ellipticalA2_def, hA1]; norm_num⟩

/-! ### 2. Compound Gaussian density generators and differentiation under the integral -/

/-- The $k$-th formal derivative $g^{(k)}(t)$ of a compound Gaussian density generator with texture
measure $\mu_\tau$ on $(0, \infty)$ (`paper4.tex`, line 543). -/
def compoundGaussianDeriv (n k : ℕ) (μτ : Measure ℝ) (t : ℝ) : ℝ :=
  (-2 : ℝ) ^ (-(k : ℤ)) * (2 * Real.pi) ^ (-((n : ℝ) / 2)) *
    ∫ τ in Set.Ioi (0 : ℝ), τ ^ (-((n : ℝ) / 2 + (k : ℝ))) * Real.exp (-t / (2 * τ)) ∂μτ

/-- Compound Gaussian density generator $g(t)$ (`paper4.tex`, line 537). -/
def compoundGaussianGenerator (n : ℕ) (μτ : Measure ℝ) (t : ℝ) : ℝ :=
  compoundGaussianDeriv n 0 μτ t

/-- Nonnegativity of `compoundGaussianGenerator n μτ t`. -/
theorem compoundGaussianGenerator_nonneg (n : ℕ) (μτ : Measure ℝ) (t : ℝ) :
    0 ≤ compoundGaussianGenerator n μτ t := by
  rw [compoundGaussianGenerator, compoundGaussianDeriv]
  simp only [Nat.cast_zero, neg_zero, zpow_zero, one_mul, add_zero]
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (setIntegral_nonneg measurableSet_Ioi
    fun τ (hτ : 0 < τ) ↦ mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.exp_pos _).le)

private lemma rpow_mul_exp_neg_div_two_le {m u : ℝ} (hm : 0 ≤ m) (hu : 0 < u) :
    u ^ m * Real.exp (-u / 2) ≤
      max 1 ((2 : ℝ) ^ (Nat.ceil m) * ((Nat.ceil m).factorial : ℝ)) := by
  set N : ℕ := Nat.ceil m
  by_cases hcase : u ≤ 1
  · exact ((mul_le_mul (Real.rpow_le_one hu.le hcase hm) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))) (Real.exp_pos _).le
      zero_le_one).trans_eq (mul_one _)).trans (le_max_left (1 : ℝ) _)
  · have hlt : 1 < u := lt_of_not_ge hcase
    have hexp_inv : Real.exp (-u / 2) ≤ (N.factorial : ℝ) * (2 / u) ^ N := by
      rw [neg_div, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      have hfac : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N)
      have hmul := mul_le_mul_of_nonneg_left
        (Real.pow_div_factorial_le_exp (u / 2) (by positivity) N)
        (by positivity : 0 ≤ (N.factorial : ℝ) * (2 / u) ^ N)
      rwa [show (N.factorial : ℝ) * (2 / u) ^ N * ((u / 2) ^ N / N.factorial) = 1 by
        rw [div_pow, div_pow]; field_simp [hfac.ne', hu.ne']] at hmul
    have hrpow_id : u ^ m * (2 / u) ^ N = (2 : ℝ) ^ N * u ^ (m - (N : ℝ)) := by
      rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast u N, ← Real.rpow_neg hu.le,
        mul_comm ((2 : ℝ) ^ N), ← mul_assoc, ← Real.rpow_add hu, mul_comm (u ^ _), sub_eq_add_neg]
    calc
      u ^ m * Real.exp (-u / 2)
        ≤ u ^ m * ((N.factorial : ℝ) * (2 / u) ^ N) :=
          mul_le_mul_of_nonneg_left hexp_inv (Real.rpow_nonneg hu.le _)
      _ = ((2 : ℝ) ^ N * (N.factorial : ℝ)) * u ^ (m - (N : ℝ)) := by
          rw [mul_comm (N.factorial : ℝ), ← mul_assoc, hrpow_id]; ring
      _ ≤ max 1 ((2 : ℝ) ^ N * (N.factorial : ℝ)) :=
          (mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hlt.le
            (sub_nonpos.mpr (Nat.le_ceil m))) (by positivity)).trans
            (by rw [mul_one]; exact le_max_right (1 : ℝ) _)


private lemma rpow_neg_mul_exp_neg_div_le {m t₀ t τ : ℝ} (hm : 0 ≤ m) (ht₀ : 0 < t₀) (ht : t₀ ≤ t)
    (hτ : 0 < τ) :
    τ ^ (-m) * Real.exp (-t / (2 * τ)) ≤
      t₀ ^ (-m) * max 1 ((2 : ℝ) ^ (Nat.ceil m) * ((Nat.ceil m).factorial : ℝ)) := by
  have hexp : Real.exp (-t / (2 * τ)) ≤ Real.exp (-t₀ / (2 * τ)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hid : τ ^ (-m) * Real.exp (-t₀ / (2 * τ)) =
      t₀ ^ (-m) * ((t₀ / τ) ^ m * Real.exp (-(t₀ / τ) / 2)) := by
    rw [Real.div_rpow ht₀.le hτ.le, div_eq_mul_inv (t₀ ^ m), ← Real.rpow_neg hτ.le,
      show t₀ ^ (-m) * (t₀ ^ m * τ ^ (-m) * Real.exp (-(t₀ / τ) / 2)) =
        (t₀ ^ (-m) * t₀ ^ m) * τ ^ (-m) * Real.exp (-(t₀ / τ) / 2) by ring,
      ← Real.rpow_add ht₀, neg_add_cancel, Real.rpow_zero, one_mul,
      show -(t₀ / τ) / 2 = -t₀ / (2 * τ) by ring]
  exact (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hτ.le _)).trans
    (hid ▸ mul_le_mul_of_nonneg_left (rpow_mul_exp_neg_div_two_le hm (div_pos ht₀ hτ))
      (Real.rpow_nonneg ht₀.le _))

/-- Automatic integrability of $\tau^{-m} e^{-t/(2\tau)}$ on $(0, \infty)$ for finite $\mu_\tau$,
$t > 0$, and $m \ge 0$. -/
theorem integrableOn_compoundGaussianKernel {μτ : Measure ℝ} [IsFiniteMeasure μτ]
    {t m : ℝ} (ht : 0 < t) (hm : 0 ≤ m) :
    IntegrableOn (fun τ : ℝ ↦ τ ^ (-m) * Real.exp (-t / (2 * τ))) (Set.Ioi (0 : ℝ)) μτ := by
  refine Integrable.mono'
    (integrable_const (t ^ (-m) * max 1 ((2 : ℝ) ^ (Nat.ceil m) * ((Nat.ceil m).factorial : ℝ))))
    (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.exp_pos _).le)]
  exact rpow_neg_mul_exp_neg_div_le hm ht le_rfl hτ

/-- Differentiation under the integral sign for `compoundGaussianDeriv n k μτ` at $t > 0$. -/
theorem compoundGaussianDeriv_hasDerivAt (n k : ℕ) {μτ : Measure ℝ} [IsFiniteMeasure μτ]
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (compoundGaussianDeriv n k μτ) (compoundGaussianDeriv n (k + 1) μτ t) t := by
  let t₀ : ℝ := t / 2; have ht₀ : 0 < t₀ := by positivity
  let m : ℝ := (n : ℝ) / 2 + ((k + 1 : ℕ) : ℝ)
  let F : ℝ → ℝ → ℝ := fun x τ ↦ τ ^ (-((n : ℝ) / 2 + (k : ℝ))) * Real.exp (-x / (2 * τ))
  let F' : ℝ → ℝ → ℝ := fun x τ ↦
    -(2⁻¹ : ℝ) * (τ ^ (-((n : ℝ) / 2 + ((k + 1 : ℕ) : ℝ))) * Real.exp (-x / (2 * τ)))
  have h_bound : ∀ᵐ τ ∂(μτ.restrict (Set.Ioi (0 : ℝ))), ∀ x ∈ Set.Ioi t₀,
      ‖F' x τ‖ ≤ (2⁻¹ : ℝ) *
        (t₀ ^ (-m) * max 1 ((2 : ℝ) ^ (Nat.ceil m) * ((Nat.ceil m).factorial : ℝ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ) x (hx : t₀ < x)
    dsimp only [F']
    rw [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹),
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left
      (rpow_neg_mul_exp_neg_div_le (by positivity) ht₀ hx.le hτ) (by norm_num)
  have h_diff : ∀ᵐ τ ∂(μτ.restrict (Set.Ioi (0 : ℝ))),
      ∀ x ∈ Set.Ioi t₀, HasDerivAt (fun y ↦ F y τ) (F' x τ) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ) x _
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y / (2 * τ)))
        (Real.exp (-x / (2 * τ)) * -(1 / (2 * τ))) x := by
      simpa [neg_div] using ((hasDerivAt_id x).neg.div_const (2 * τ)).exp
    refine (hexp.const_mul (τ ^ (-((n : ℝ) / 2 + (k : ℝ))))).congr_deriv ?_
    have hpow : τ ^ (-((n : ℝ) / 2 + (k : ℝ))) * τ⁻¹ =
        τ ^ (-((n : ℝ) / 2 + ((k + 1 : ℕ) : ℝ))) := by
      rw [Nat.cast_succ, ← Real.rpow_neg_one, ← Real.rpow_add hτ]; congr 1; ring
    dsimp only [F']
    rw [show τ ^ (-((n : ℝ) / 2 + (k : ℝ))) * (Real.exp (-x / (2 * τ)) * -(1 / (2 * τ))) =
        -(2⁻¹ : ℝ) * ((τ ^ (-((n : ℝ) / 2 + (k : ℝ))) * τ⁻¹) * Real.exp (-x / (2 * τ))) by ring,
      hpow]
  obtain ⟨_, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_Ioi.mem_nhds (by change t / 2 < t; linarith))
    (Filter.Eventually.of_forall fun x ↦ (by fun_prop : Measurable (F x)).aestronglyMeasurable)
    (integrableOn_compoundGaussianKernel ht (by positivity))
    (by fun_prop : Measurable (F' t)).aestronglyMeasurable h_bound (integrable_const _) h_diff
  rw [show compoundGaussianDeriv n k μτ = fun x ↦
      ((-2 : ℝ) ^ (-(k : ℤ)) * (2 * Real.pi) ^ (-((n : ℝ) / 2))) * ∫ τ in Set.Ioi 0, F x τ ∂μτ
    from rfl]
  refine (hderiv_int.const_mul _).congr_deriv ?_
  have hz : (-2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (-2 : ℝ) ^ (-(k : ℤ)) * -(2⁻¹ : ℝ) := by
    rw [Nat.cast_succ, neg_add, zpow_add₀ (by norm_num : (-2 : ℝ) ≠ 0)]; norm_num
  rw [compoundGaussianDeriv, hz]; dsimp only [F']; rw [integral_const_mul]; ring

/-- Differentiability of `compoundGaussianDeriv n k μτ` at $t > 0$. -/
theorem differentiableAt_compoundGaussianDeriv (n k : ℕ) {μτ : Measure ℝ} [IsFiniteMeasure μτ]
    {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ (compoundGaussianDeriv n k μτ) t :=
  (compoundGaussianDeriv_hasDerivAt n k ht).differentiableAt

/-- Differentiability of `compoundGaussianGenerator n μτ` at $t > 0$. -/
theorem differentiableAt_compoundGaussianGenerator (n : ℕ) {μτ : Measure ℝ} [IsFiniteMeasure μτ]
    {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ (compoundGaussianGenerator n μτ) t :=
  differentiableAt_compoundGaussianDeriv n 0 ht

/-- First derivative of `compoundGaussianGenerator n μτ` at $t > 0$. -/
theorem deriv_compoundGaussianGenerator (n : ℕ) {μτ : Measure ℝ} [IsFiniteMeasure μτ]
    {t : ℝ} (ht : 0 < t) :
    deriv (compoundGaussianGenerator n μτ) t = compoundGaussianDeriv n 1 μτ t :=
  (compoundGaussianDeriv_hasDerivAt n 0 ht).deriv

/-- Differentiability of `deriv (compoundGaussianGenerator n μτ)` at $t > 0$. -/
theorem differentiableAt_deriv_compoundGaussianGenerator (n : ℕ) {μτ : Measure ℝ}
    [IsFiniteMeasure μτ] {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (deriv (compoundGaussianGenerator n μτ)) t :=
  (differentiableAt_compoundGaussianDeriv n 1 ht).congr_of_eventuallyEq
    (by filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
        exact deriv_compoundGaussianGenerator n hx)

/-- Second derivative of `compoundGaussianGenerator n μτ` at $t > 0$. -/
theorem deriv_deriv_compoundGaussianGenerator (n : ℕ) {μτ : Measure ℝ} [IsFiniteMeasure μτ]
    {t : ℝ} (ht : 0 < t) :
    deriv (deriv (compoundGaussianGenerator n μτ)) t = compoundGaussianDeriv n 2 μτ t := by
  have hev : deriv (compoundGaussianGenerator n μτ) =ᶠ[𝓝 t] compoundGaussianDeriv n 1 μτ := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx; exact deriv_compoundGaussianGenerator n hx
  rw [hev.deriv_eq, (compoundGaussianDeriv_hasDerivAt n 1 ht).deriv]

private lemma setIntegral_kernel_pos {μτ : Measure ℝ} [IsFiniteMeasure μτ]
    (hμ : μτ (Set.Ioi (0 : ℝ)) ≠ 0) {t m : ℝ} (ht : 0 < t) (hm : 0 ≤ m) :
    0 < ∫ τ in Set.Ioi (0 : ℝ), τ ^ (-m) * Real.exp (-t / (2 * τ)) ∂μτ := by
  have hnn : 0 ≤ᵐ[μτ.restrict (Set.Ioi (0 : ℝ))] fun τ ↦ τ ^ (-m) * Real.exp (-t / (2 * τ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    exact mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.exp_pos _).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn (integrableOn_compoundGaussianKernel ht hm)]
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hμ) (measure_mono fun τ hτ ↦
    ⟨(mul_pos (Real.rpow_pos_of_pos hτ _) (Real.exp_pos _)).ne', hτ⟩)

/-- Strict positivity of `compoundGaussianGenerator n μτ t` when $\mu_\tau((0,\infty)) \ne 0$
and $t > 0$. -/
theorem compoundGaussianGenerator_pos (n : ℕ) {μτ : Measure ℝ} [IsFiniteMeasure μτ]
    (hμ : μτ (Set.Ioi (0 : ℝ)) ≠ 0) {t : ℝ} (ht : 0 < t) :
    0 < compoundGaussianGenerator n μτ t := by
  rw [compoundGaussianGenerator, compoundGaussianDeriv]
  simp only [Nat.cast_zero, neg_zero, zpow_zero, one_mul, add_zero]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (setIntegral_kernel_pos hμ ht (by positivity))

/-! ### 3. Tonelli normalization and unit-covariance moment constraint -/

private lemma integral_rpow_mul_exp_neg_div_two {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) :
    ∫ q in Set.Ioi (0 : ℝ), q ^ (m - 1) * Real.exp (-q / (2 * τ)) =
      (2 * τ) ^ m * Real.Gamma m := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := m - 1)
    (b := (2 * τ)⁻¹) one_pos (by linarith) (by positivity)
  have hcongr : (∫ q in Set.Ioi (0 : ℝ), q ^ (m - 1) * Real.exp (-q / (2 * τ))) =
      ∫ q in Set.Ioi (0 : ℝ), q ^ (m - 1) * Real.exp (-(2 * τ)⁻¹ * q ^ (1 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun q _ ↦ by rw [Real.rpow_one]; ring_nf
  rw [hcongr, h]
  simp only [div_one, mul_one, sub_add_cancel]
  rw [Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv]

private lemma integral_rpow_mul_radialPDF_compoundGaussian {n : ℕ} (hn : 0 < n)
    (μτ : Measure ℝ) [IsFiniteMeasure μτ] {k : ℝ} (hk : 0 ≤ k)
    (hτ_int : IntegrableOn (fun τ : ℝ ↦ τ ^ k) (Set.Ioi (0 : ℝ)) μτ) :
    IntegrableOn (fun q : ℝ ↦ q ^ k * radialPDF n (compoundGaussianGenerator n μτ) q)
        (Set.Ioi (0 : ℝ)) ∧
      ∫ q in Set.Ioi (0 : ℝ), q ^ k * radialPDF n (compoundGaussianGenerator n μτ) q =
        2 ^ k * (Real.Gamma ((n : ℝ) / 2 + k) / Real.Gamma ((n : ℝ) / 2)) *
          ∫ τ in Set.Ioi (0 : ℝ), τ ^ k ∂μτ := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hΓ0 : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  let c : ℝ := (ellipticalDelta n)⁻¹ * (2 * Real.pi) ^ (-((n : ℝ) / 2))
  let F : ℝ × ℝ → ℝ := fun z ↦
    c * (z.1 ^ ((n : ℝ) / 2 + k - 1) * z.2 ^ (-((n : ℝ) / 2)) * Real.exp (-z.1 / (2 * z.2)))
  let ν₁ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let ν₂ : Measure ℝ := μτ.restrict (Set.Ioi (0 : ℝ))
  have hc_nn : 0 ≤ c := mul_nonneg (inv_nonneg.mpr (ellipticalDelta_pos hn).le)
    (Real.rpow_nonneg (by positivity) _)
  have h_inner_val (τ : ℝ) (hτ : 0 < τ) : ∫ q : ℝ, ‖F (q, τ)‖ ∂ν₁ =
      (2 ^ k * (Real.Gamma ((n : ℝ) / 2 + k) / Real.Gamma ((n : ℝ) / 2))) * τ ^ k := by
    have hcongr_norm : ∫ q in Set.Ioi (0 : ℝ), ‖F (q, τ)‖ = (c * τ ^ (-((n : ℝ) / 2))) *
        ∫ q in Set.Ioi (0 : ℝ), q ^ ((n : ℝ) / 2 + k - 1) * Real.exp (-q / (2 * τ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun q (hq : 0 < q) ↦ ?_
      dsimp only [F]
      rw [Real.norm_of_nonneg (mul_nonneg hc_nn (mul_nonneg (mul_nonneg (Real.rpow_nonneg hq.le _)
        (Real.rpow_nonneg hτ.le _)) (Real.exp_pos _).le))]; ring
    have hgam := integral_rpow_mul_exp_neg_div_two (by positivity : (0 : ℝ) < (n : ℝ) / 2 + k) hτ
    have h2pi : c * ((2 : ℝ) ^ ((n : ℝ) / 2 + k) * Real.Gamma ((n : ℝ) / 2 + k)) =
        2 ^ k * (Real.Gamma ((n : ℝ) / 2 + k) / Real.Gamma ((n : ℝ) / 2)) := by
      dsimp only [c]
      rw [ellipticalDelta_def, Real.mul_rpow (by positivity) Real.pi_pos.le,
        Real.rpow_neg (by positivity), Real.rpow_neg Real.pi_pos.le, Real.rpow_add two_pos]
      field_simp [hΓ0, (Real.rpow_pos_of_pos two_pos _).ne',
        (Real.rpow_pos_of_pos Real.pi_pos _).ne']
    rw [hcongr_norm, hgam, Real.mul_rpow two_pos.le hτ.le, Real.rpow_add hτ]
    have htau : τ ^ (-((n : ℝ) / 2)) * (τ ^ ((n : ℝ) / 2) * τ ^ k) = τ ^ k := by
      rw [← mul_assoc, ← Real.rpow_add hτ, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [show c * τ ^ (-((n : ℝ) / 2)) * (2 ^ ((n : ℝ) / 2 + k) * (τ ^ ((n : ℝ) / 2) * τ ^ k) *
          Real.Gamma ((n : ℝ) / 2 + k)) = (c * (2 ^ ((n : ℝ) / 2 + k) *
          Real.Gamma ((n : ℝ) / 2 + k))) * (τ ^ (-((n : ℝ) / 2)) * (τ ^ ((n : ℝ) / 2) * τ ^ k))
          by ring, htau, h2pi]
  have h_prod : Integrable F (ν₁.prod ν₂) := by
    rw [integrable_prod_iff' (by fun_prop : Measurable F).aestronglyMeasurable]
    refine ⟨?_, IntegrableOn.congr_fun (hτ_int.const_mul _)
      (fun τ (hτ : 0 < τ) ↦ (h_inner_val τ hτ).symm) measurableSet_Ioi⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    exact IntegrableOn.congr_fun ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
      (by positivity : (0 : ℝ) < (n : ℝ) / 2 + k)
      (by positivity : (0 : ℝ) < (2 * τ)⁻¹)).const_mul (c * τ ^ (-((n : ℝ) / 2))))
      (fun q _ ↦ by dsimp only [F]; rw [show -((2 * τ)⁻¹ * q) = -q / (2 * τ) by ring]; ring)
      measurableSet_Ioi
  have h_left_eq : ∀ q ∈ Set.Ioi (0 : ℝ), (∫ τ in Set.Ioi (0 : ℝ), F (q, τ) ∂μτ) =
      q ^ k * radialPDF n (compoundGaussianGenerator n μτ) q := fun q hq ↦ by
    dsimp only [F]
    rw [show (fun τ : ℝ ↦ c * (q ^ ((n : ℝ) / 2 + k - 1) * τ ^ (-((n : ℝ) / 2)) *
        Real.exp (-q / (2 * τ)))) = fun τ ↦ (c * q ^ ((n : ℝ) / 2 + k - 1)) *
          (τ ^ (-((n : ℝ) / 2)) * Real.exp (-q / (2 * τ))) by ext τ; ring, integral_const_mul,
      radialPDF_of_pos hq, compoundGaussianGenerator, compoundGaussianDeriv]
    simp only [Nat.cast_zero, neg_zero, zpow_zero, one_mul, add_zero]
    rw [show (n : ℝ) / 2 + k - 1 = k + ((n : ℝ) / 2 - 1) by ring, Real.rpow_add hq]
    dsimp only [c]; ring
  refine ⟨IntegrableOn.congr_fun h_prod.integral_prod_left h_left_eq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi h_left_eq]
  change ∫ q : ℝ, (∫ τ : ℝ, F (q, τ) ∂ν₂) ∂ν₁ = _
  rw [integral_integral_swap h_prod]
  have h_right_eq : ∀ τ ∈ Set.Ioi (0 : ℝ), (∫ q : ℝ, F (q, τ) ∂ν₁) =
      (2 ^ k * (Real.Gamma ((n : ℝ) / 2 + k) / Real.Gamma ((n : ℝ) / 2))) * τ ^ k := fun τ hτ ↦ by
    rw [← h_inner_val τ hτ]
    exact setIntegral_congr_fun measurableSet_Ioi fun q (hq : 0 < q) ↦ (Real.norm_of_nonneg
      (mul_nonneg hc_nn (mul_nonneg (mul_nonneg (Real.rpow_nonneg hq.le _)
        (Real.rpow_nonneg hτ.le _)) (Real.exp_pos _).le))).symm
  change ∫ τ : ℝ, (∫ q : ℝ, F (q, τ) ∂ν₁) ∂ν₂ = _
  rw [setIntegral_congr_fun measurableSet_Ioi h_right_eq, integral_const_mul]

/-- **Compound Gaussian normalization (`paper4.tex`, line 430)**: for $n > 0$ and probability
measure $\mu_\tau$ supported on $(0, \infty)$, the radial density integrates to $1$. -/
theorem integral_radialPDF_compoundGaussian {n : ℕ} (hn : 0 < n) {μτ : Measure ℝ}
    [IsProbabilityMeasure μτ] (hμ : μτ (Set.Ioi (0 : ℝ)) = 1) :
    ∫ q in Set.Ioi (0 : ℝ), radialPDF n (compoundGaussianGenerator n μτ) q = 1 := by
  have hΓ0 : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h := (integral_rpow_mul_radialPDF_compoundGaussian hn μτ (le_refl (0 : ℝ))
    (IntegrableOn.congr_fun (integrable_const (1 : ℝ)) (fun _ _ ↦ by simp)
      measurableSet_Ioi)).2
  simp only [Real.rpow_zero, one_mul, add_zero, div_self hΓ0, mul_one, setIntegral_const,
    smul_eq_mul] at h
  simpa [measureReal_def, hμ] using h

/-- **Compound Gaussian unit-covariance moment (`paper4.tex`, line 448)**: adding
$\int_0^\infty \tau\,d\mu_\tau(\tau) = 1$, $\mathrm{E}[\mathcal{Q}] = n$. -/
theorem integral_mul_radialPDF_compoundGaussian {n : ℕ} (hn : 0 < n) {μτ : Measure ℝ}
    [IsProbabilityMeasure μτ] (hτ_int : IntegrableOn id (Set.Ioi (0 : ℝ)) μτ)
    (hτ_mean : ∫ τ in Set.Ioi (0 : ℝ), τ ∂μτ = 1) :
    ∫ q in Set.Ioi (0 : ℝ), q * radialPDF n (compoundGaussianGenerator n μτ) q = (n : ℝ) := by
  have hn2 : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have hΓ0 : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hn2).ne'
  have h := (integral_rpow_mul_radialPDF_compoundGaussian hn μτ zero_le_one
    (hτ_int.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi)).2
  simp only [Real.rpow_one] at h
  rw [h, Real.Gamma_add_one hn2.ne', mul_div_cancel_right₀ _ hΓ0,
    mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), hτ_mean, mul_one]

/-! ### 4. Cauchy–Schwarz inequality and Gaussian equality characterization -/

private lemma compoundGaussian_hessian_eq (n : ℕ) (μτ : Measure ℝ) (t : ℝ) :
    compoundGaussianDeriv n 2 μτ t * compoundGaussianDeriv n 0 μτ t -
        (compoundGaussianDeriv n 1 μτ t) ^ 2 =
      ((1 / 2 : ℝ) * (2 * Real.pi) ^ (-((n : ℝ) / 2))) ^ 2 *
        ((∫ τ in Set.Ioi (0 : ℝ), τ ^ (-((n : ℝ) / 2)) * Real.exp (-t / (2 * τ)) ∂μτ) *
          (∫ τ in Set.Ioi (0 : ℝ), τ ^ (-((n : ℝ) / 2 + 2)) * Real.exp (-t / (2 * τ)) ∂μτ) -
          (∫ τ in Set.Ioi (0 : ℝ), τ ^ (-((n : ℝ) / 2 + 1)) * Real.exp (-t / (2 * τ)) ∂μτ) ^
            2) := by
  simp only [compoundGaussianDeriv, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    neg_zero, zpow_zero, one_mul, add_zero]
  rw [show (-2 : ℝ) ^ (-(1 : ℤ)) = -(1 / 2 : ℝ) by norm_num,
    show (-2 : ℝ) ^ (-(2 : ℤ)) = (1 / 4 : ℝ) by norm_num]; ring

private lemma compoundGaussian_quad_integral (n : ℕ) {μτ : Measure ℝ} [IsFiniteMeasure μτ]
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    IntegrableOn (fun τ : ℝ ↦ (τ⁻¹ - x) ^ 2 *
        (τ ^ (-((n : ℝ) / 2)) * Real.exp (-t / (2 * τ)))) (Set.Ioi (0 : ℝ)) μτ ∧
      ∫ τ in Set.Ioi (0 : ℝ), (τ⁻¹ - x) ^ 2 *
          (τ ^ (-((n : ℝ) / 2)) * Real.exp (-t / (2 * τ))) ∂μτ =
        (∫ τ in Set.Ioi (0 : ℝ), τ ^ (-((n : ℝ) / 2 + 2)) * Real.exp (-t / (2 * τ)) ∂μτ) -
          2 * x * (∫ τ in Set.Ioi (0 : ℝ),
            τ ^ (-((n : ℝ) / 2 + 1)) * Real.exp (-t / (2 * τ)) ∂μτ) +
          x ^ 2 * (∫ τ in Set.Ioi (0 : ℝ),
            τ ^ (-((n : ℝ) / 2)) * Real.exp (-t / (2 * τ)) ∂μτ) := by
  have h0 := integrableOn_compoundGaussianKernel (μτ := μτ) ht (by positivity : 0 ≤ (n : ℝ) / 2)
  have h1 := integrableOn_compoundGaussianKernel (μτ := μτ) ht (by positivity : 0 ≤ (n : ℝ) / 2 + 1)
  have h2 := integrableOn_compoundGaussianKernel (μτ := μτ) ht (by positivity : 0 ≤ (n : ℝ) / 2 + 2)
  have hpt : ∀ τ ∈ Set.Ioi (0 : ℝ), (τ⁻¹ - x) ^ 2 *
      (τ ^ (-((n : ℝ) / 2)) * Real.exp (-t / (2 * τ))) =
      ((τ ^ (-((n : ℝ) / 2 + 2)) * Real.exp (-t / (2 * τ))) -
        (2 * x) * (τ ^ (-((n : ℝ) / 2 + 1)) * Real.exp (-t / (2 * τ)))) +
        x ^ 2 * (τ ^ (-((n : ℝ) / 2)) * Real.exp (-t / (2 * τ))) := fun τ hτ ↦ by
    have hp1 : τ ^ (-((n : ℝ) / 2 + 1)) = τ⁻¹ * τ ^ (-((n : ℝ) / 2)) := by
      rw [neg_add, Real.rpow_add hτ, Real.rpow_neg_one, mul_comm]
    have hp2 : τ ^ (-((n : ℝ) / 2 + 2)) = (τ⁻¹) ^ 2 * τ ^ (-((n : ℝ) / 2)) := by
      rw [show -((n : ℝ) / 2 + 2) = (-1 + -1) + -((n : ℝ) / 2) by ring,
        Real.rpow_add hτ, Real.rpow_add hτ, Real.rpow_neg_one, sq]
    rw [hp1, hp2]; ring
  refine ⟨IntegrableOn.congr_fun ((h2.sub' (h1.const_mul (2 * x))).add (h0.const_mul (x ^ 2)))
    (fun τ hτ ↦ by dsimp only [Pi.add_apply]; exact (hpt τ hτ).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hpt,
    integral_add (h2.sub' (h1.const_mul (2 * x))) (h0.const_mul (x ^ 2)),
    integral_sub h2 (h1.const_mul (2 * x)), integral_const_mul, integral_const_mul]

/-- **Cauchy–Schwarz inequality (`paper4.tex`, lines 548–550)**: $[g'(t)]^2 \le g(t) g''(t)$. -/
theorem sq_compoundGaussianDeriv_one_le (n : ℕ) {μτ : Measure ℝ} [IsFiniteMeasure μτ]
    {t : ℝ} (ht : 0 < t) :
    (compoundGaussianDeriv n 1 μτ t) ^ 2 ≤
      compoundGaussianDeriv n 0 μτ t * compoundGaussianDeriv n 2 μτ t := by
  let I0 := ∫ τ in Set.Ioi (0 : ℝ), τ ^ (-((n : ℝ) / 2)) * Real.exp (-t / (2 * τ)) ∂μτ
  let I1 := ∫ τ in Set.Ioi (0 : ℝ), τ ^ (-((n : ℝ) / 2 + 1)) * Real.exp (-t / (2 * τ)) ∂μτ
  let I2 := ∫ τ in Set.Ioi (0 : ℝ), τ ^ (-((n : ℝ) / 2 + 2)) * Real.exp (-t / (2 * τ)) ∂μτ
  have hI0_nn : 0 ≤ I0 := setIntegral_nonneg measurableSet_Ioi fun τ (hτ : 0 < τ) ↦
    mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.exp_pos _).le
  have hI1_nn : 0 ≤ I1 := setIntegral_nonneg measurableSet_Ioi fun τ (hτ : 0 < τ) ↦
    mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.exp_pos _).le
  have hquad (x : ℝ) : 0 ≤ I2 - 2 * x * I1 + x ^ 2 * I0 := by
    rw [← (compoundGaussian_quad_integral n (μτ := μτ) ht x).2]
    exact setIntegral_nonneg measurableSet_Ioi fun τ (hτ : 0 < τ) ↦
      mul_nonneg (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.exp_pos _).le)
  have hCS : 0 ≤ I0 * I2 - I1 ^ 2 := by
    rcases eq_or_lt_of_le hI0_nn with hI0_z | hI0_p
    · have hI1_z : I1 = 0 := by
        by_contra hne; have hI1_p : 0 < I1 := lt_of_le_of_ne hI1_nn (Ne.symm hne)
        have hq := hquad ((I2 + 1) / (2 * I1)); rw [← hI0_z, mul_zero, add_zero] at hq
        have hcancel : 2 * ((I2 + 1) / (2 * I1)) * I1 = I2 + 1 := by field_simp [hI1_p.ne']
        linarith
      rw [hI1_z, ← hI0_z]; norm_num
    · have hmul := mul_nonneg hI0_p.le (hquad (I1 / I0))
      have hsimp : I0 * (I2 - 2 * (I1 / I0) * I1 + (I1 / I0) ^ 2 * I0) = I0 * I2 - I1 ^ 2 := by
        field_simp [hI0_p.ne']; ring
      linarith
  have hdiff : 0 ≤ compoundGaussianDeriv n 2 μτ t * compoundGaussianDeriv n 0 μτ t -
      (compoundGaussianDeriv n 1 μτ t) ^ 2 := by rw [compoundGaussian_hessian_eq]; positivity
  linarith

/-- **Nonpositivity of $\varphi'(t)$ (`paper4.tex`, lines 548–550)**:
`deriv (ellipticalPhi (compoundGaussianGenerator n μτ)) t ≤ 0` for finite $\mu_\tau$ and
$t > 0$. -/
theorem compoundGaussian_phi_deriv_nonpos (n : ℕ) {μτ : Measure ℝ} [IsFiniteMeasure μτ]
    {t : ℝ} (ht : 0 < t) :
    deriv (ellipticalPhi (compoundGaussianGenerator n μτ)) t ≤ 0 := by
  by_cases hμ : μτ (Set.Ioi (0 : ℝ)) = 0
  · have hg0 : compoundGaussianGenerator n μτ = 0 := by
      ext y
      simp [compoundGaussianGenerator, compoundGaussianDeriv, Measure.restrict_eq_zero.mpr hμ]
    simp [show ellipticalPhi (compoundGaussianGenerator n μτ) =
      0 from by ext x; simp [ellipticalPhi_def, hg0]]
  · have hgpos := compoundGaussianGenerator_pos n hμ ht
    rw [deriv_ellipticalPhi (differentiableAt_compoundGaussianGenerator n ht)
        (differentiableAt_deriv_compoundGaussianGenerator n ht) hgpos.ne',
      deriv_compoundGaussianGenerator n ht, deriv_deriv_compoundGaussianGenerator n ht,
      compoundGaussianGenerator]
    exact div_nonpos_of_nonpos_of_nonneg
      (by linarith [sq_compoundGaussianDeriv_one_le n (μτ := μτ) ht]) (sq_nonneg _)

/-- Evaluation of `compoundGaussianDeriv` for a Dirac texture measure $\delta_\tau$ ($\tau > 0$). -/
theorem compoundGaussianDeriv_dirac (n k : ℕ) {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    compoundGaussianDeriv n k (Measure.dirac τ) t =
      (-2 : ℝ) ^ (-(k : ℤ)) * (2 * Real.pi) ^ (-((n : ℝ) / 2)) *
        (τ ^ (-((n : ℝ) / 2 + (k : ℝ))) * Real.exp (-t / (2 * τ))) := by
  classical simp [compoundGaussianDeriv, setIntegral_dirac, hτ]

/-- For $\mu_\tau = \delta_1$,
`compoundGaussianDeriv n k (Measure.dirac 1) t = (-2)^{-k} g_{\mathrm{Gaus},n}(t)`. -/
@[simp, grind =]
theorem compoundGaussianDeriv_dirac_one (n k : ℕ) (t : ℝ) :
    compoundGaussianDeriv n k (Measure.dirac 1) t =
      (-2 : ℝ) ^ (-(k : ℤ)) * gaussianGenerator n t := by
  rw [compoundGaussianDeriv_dirac n k one_pos t, Real.one_rpow, one_mul, mul_one,
    gaussianGenerator_def, mul_assoc]

/-- For $\mu_\tau = \delta_1$, `compoundGaussianGenerator n (Measure.dirac 1)` equals
`gaussianGenerator n` (`paper4.tex`, line 551). -/
@[grind =]
theorem compoundGaussianGenerator_dirac_one (n : ℕ) (t : ℝ) :
    compoundGaussianGenerator n (Measure.dirac 1) t = gaussianGenerator n t := by
  simp [compoundGaussianGenerator, compoundGaussianDeriv_dirac_one]

/-- **Gaussian equality iff $\mu_\tau = \delta_1$ (`paper4.tex`, lines 550–552)**: for
probability $\mu_\tau$ on $(0, \infty)$ with $\mathrm{E}[\tau] = 1$, $\varphi'(t) = 0$ at $t > 0$
iff $\mu_\tau = \delta_1$. -/
theorem compoundGaussian_phi_deriv_eq_zero_iff (n : ℕ) {μτ : Measure ℝ}
    [IsProbabilityMeasure μτ] (hμ : μτ (Set.Ioi (0 : ℝ)) = 1)
    (hτ_int : IntegrableOn id (Set.Ioi (0 : ℝ)) μτ)
    (hτ_mean : ∫ τ in Set.Ioi (0 : ℝ), τ ∂μτ = 1) {t : ℝ} (ht : 0 < t) :
    deriv (ellipticalPhi (compoundGaussianGenerator n μτ)) t = 0 ↔ μτ = Measure.dirac 1 := by
  constructor
  · intro hderiv0
    have hμ_ne : μτ (Set.Ioi (0 : ℝ)) ≠ 0 := by rw [hμ]; exact one_ne_zero
    have hgpos := compoundGaussianGenerator_pos n hμ_ne ht
    rw [deriv_ellipticalPhi (differentiableAt_compoundGaussianGenerator n ht)
        (differentiableAt_deriv_compoundGaussianGenerator n ht) hgpos.ne',
      deriv_compoundGaussianGenerator n ht, deriv_deriv_compoundGaussianGenerator n ht,
      compoundGaussianGenerator] at hderiv0
    have hg0' : compoundGaussianDeriv n 0 μτ t ≠ 0 := hgpos.ne'
    have hdet0 : compoundGaussianDeriv n 2 μτ t * compoundGaussianDeriv n 0 μτ t -
        (compoundGaussianDeriv n 1 μτ t) ^ 2 = 0 := by
      linarith [(div_eq_zero_iff.mp hderiv0).resolve_right (pow_ne_zero 2 hg0')]
    rw [compoundGaussian_hessian_eq] at hdet0
    let I0 := ∫ τ in Set.Ioi (0 : ℝ), τ ^ (-((n : ℝ) / 2)) * Real.exp (-t / (2 * τ)) ∂μτ
    let I1 := ∫ τ in Set.Ioi (0 : ℝ), τ ^ (-((n : ℝ) / 2 + 1)) * Real.exp (-t / (2 * τ)) ∂μτ
    let I2 := ∫ τ in Set.Ioi (0 : ℝ), τ ^ (-((n : ℝ) / 2 + 2)) * Real.exp (-t / (2 * τ)) ∂μτ
    have hI0_pos : 0 < I0 := setIntegral_kernel_pos hμ_ne ht (by positivity)
    have hI_rel : I0 * I2 - I1 ^ 2 = 0 := (mul_eq_zero.mp hdet0).resolve_left (by positivity)
    let x : ℝ := I1 / I0
    obtain ⟨hint_quad, hquad_val⟩ := compoundGaussian_quad_integral n (μτ := μτ) ht x
    have hint_zero : ∫ τ in Set.Ioi (0 : ℝ),
        (τ⁻¹ - x) ^ 2 * (τ ^ (-((n : ℝ) / 2)) * Real.exp (-t / (2 * τ))) ∂μτ = 0 := by
      rw [hquad_val]; change I2 - 2 * x * I1 + x ^ 2 * I0 = 0
      dsimp only [x]; field_simp [hI0_pos.ne']; linarith [hI_rel]
    have hnn_quad : 0 ≤ᵐ[μτ.restrict (Set.Ioi (0 : ℝ))] fun τ : ℝ ↦
        (τ⁻¹ - x) ^ 2 * (τ ^ (-((n : ℝ) / 2)) * Real.exp (-t / (2 * τ))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.exp_pos _).le)
    have hae_eq : (fun τ : ℝ ↦ τ) =ᵐ[μτ.restrict (Set.Ioi (0 : ℝ))] fun _ ↦ x⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi,
        (setIntegral_eq_zero_iff_of_nonneg_ae hnn_quad hint_quad).mp hint_zero]
        with τ (hτ : 0 < τ) hq0
      have hinv : τ⁻¹ = x := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hq0).resolve_right
        (mul_pos (Real.rpow_pos_of_pos hτ _) (Real.exp_pos _)).ne'))
      rw [← hinv, inv_inv]
    have hx_inv_one : x⁻¹ = 1 := by
      rw [integral_congr_ae hae_eq] at hτ_mean; simpa [measureReal_def, hμ] using hτ_mean
    have hrest : μτ.restrict (Set.Ioi (0 : ℝ)) = μτ := by
      have hc : μτ (Set.Ioi (0 : ℝ))ᶜ = 0 := by
        rw [measure_compl measurableSet_Ioi (measure_ne_top μτ _), measure_univ, hμ, tsub_self]
      have h := Measure.restrict_add_restrict_compl (μ := μτ) (measurableSet_Ioi (a := (0 : ℝ)))
      rwa [Measure.restrict_eq_zero.mpr hc, add_zero] at h
    have hnull : μτ ({(1 : ℝ)}ᶜ) = 0 :=
      ae_iff.mp (hrest ▸ (hae_eq.mono fun _ hτ ↦ hτ.trans hx_inv_one))
    ext s hs
    by_cases h1 : (1 : ℝ) ∈ s
    · have hsub : sᶜ ⊆ ({(1 : ℝ)}ᶜ : Set ℝ) := fun τ hτ h1τ ↦
        hτ (Set.mem_singleton_iff.mp h1τ ▸ h1)
      have hsum := measure_add_measure_compl (μ := μτ) hs
      rw [measure_mono_null hsub hnull, add_zero, measure_univ] at hsum
      rw [hsum, Measure.dirac_apply' _ hs, Set.indicator_of_mem h1, Pi.one_apply]
    · have hsub : s ⊆ ({(1 : ℝ)}ᶜ : Set ℝ) := fun τ hτ h1τ ↦
        h1 (Set.mem_singleton_iff.mp h1τ ▸ hτ)
      rw [measure_mono_null hsub hnull, Measure.dirac_apply' _ hs, Set.indicator_of_notMem h1]
  · intro hdir; subst hdir
    have hphi : ellipticalPhi (compoundGaussianGenerator n (Measure.dirac 1)) = fun _ ↦ 1 := by
      ext x; rw [show compoundGaussianGenerator n (Measure.dirac 1) = gaussianGenerator n from
        funext (compoundGaussianGenerator_dirac_one n), ellipticalPhi_gaussianGenerator]
    simp [hphi]

/-! ### 5. General compound-Gaussian regularity and Abeida–Delmas verification -/

private lemma continuousOn_compoundGaussianDeriv (n k : ℕ) {μτ : Measure ℝ} [IsFiniteMeasure μτ] :
    ContinuousOn (compoundGaussianDeriv n k μτ) (Set.Ioi (0 : ℝ)) :=
  fun _ hq ↦ (differentiableAt_compoundGaussianDeriv n k hq).continuousAt.continuousWithinAt

private lemma continuousOn_radialPDF_compoundGaussian (n : ℕ) (μτ : Measure ℝ)
    [IsFiniteMeasure μτ] :
    ContinuousOn (radialPDF n (compoundGaussianGenerator n μτ)) (Set.Ioi (0 : ℝ)) :=
  ((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
    fun _ hq ↦ Or.inl (ne_of_gt hq))).mul (continuousOn_compoundGaussianDeriv n 0)).congr
    fun _ hq ↦ by rw [radialPDF_of_pos hq]; rfl

private lemma integrableOn_rpow_add_mul_compoundGaussianKernel {n : ℕ} (hn : 0 < n) (k : ℕ)
    (μτ : Measure ℝ) [IsFiniteMeasure μτ] :
    IntegrableOn (fun q : ℝ ↦ q ^ ((n : ℝ) / 2 + (k : ℝ) - 1) *
        ∫ τ in Set.Ioi (0 : ℝ),
          τ ^ (-((n : ℝ) / 2 + (k : ℝ))) * Real.exp (-q / (2 * τ)) ∂μτ)
      (Set.Ioi (0 : ℝ)) := by
  let m : ℝ := (n : ℝ) / 2 + (k : ℝ)
  have hm : 0 < m := by positivity
  let F : ℝ × ℝ → ℝ := fun z ↦ z.1 ^ (m - 1) * (z.2 ^ (-m) * Real.exp (-z.1 / (2 * z.2)))
  have h_inner (τ : ℝ) (hτ : 0 < τ) :
      ∫ q in Set.Ioi (0 : ℝ), ‖F (q, τ)‖ = (2 : ℝ) ^ m * Real.Gamma m := by
    have hcongr_norm : ∫ q in Set.Ioi (0 : ℝ), ‖F (q, τ)‖ = τ ^ (-m) *
        ∫ q in Set.Ioi (0 : ℝ), q ^ (m - 1) * Real.exp (-q / (2 * τ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun q (hq : 0 < q) ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hq.le _)
        (mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.exp_pos _).le))]; dsimp only [F]; ring
    rw [hcongr_norm, integral_rpow_mul_exp_neg_div_two hm hτ, Real.mul_rpow two_pos.le hτ.le,
      show τ ^ (-m) * (2 ^ m * τ ^ m * Real.Gamma m) =
        (2 : ℝ) ^ m * (τ ^ (-m) * τ ^ m) * Real.Gamma m by ring,
      ← Real.rpow_add hτ, neg_add_cancel, Real.rpow_zero, mul_one]
  have h_prod : Integrable F ((volume.restrict (Set.Ioi (0 : ℝ))).prod
      (μτ.restrict (Set.Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' (by fun_prop : Measurable F).aestronglyMeasurable]
    refine ⟨?_, IntegrableOn.congr_fun (integrable_const ((2 : ℝ) ^ m * Real.Gamma m))
      (fun τ (hτ : 0 < τ) ↦ (h_inner τ hτ).symm) measurableSet_Ioi⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    exact IntegrableOn.congr_fun ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
      hm (by positivity : (0 : ℝ) < (2 * τ)⁻¹)).const_mul (τ ^ (-m)))
      (fun q _ ↦ by dsimp only [F]; rw [show -((2 * τ)⁻¹ * q) = -q / (2 * τ) by ring]; ring)
      measurableSet_Ioi
  exact IntegrableOn.congr_fun h_prod.integral_prod_left
    (fun q _ ↦ by dsimp only [F]; exact integral_const_mul _ _) measurableSet_Ioi

private lemma rpow_mul_compoundGaussianDeriv_eq (n k : ℕ) (μτ : Measure ℝ) {q : ℝ} (hq : 0 < q) :
    q ^ ((n : ℝ) / 2 + (k : ℝ)) * compoundGaussianDeriv n k μτ q =
      (-2 : ℝ) ^ (-(k : ℤ)) * (2 * Real.pi) ^ (-((n : ℝ) / 2)) *
        ∫ τ in Set.Ioi (0 : ℝ), (q / τ) ^ ((n : ℝ) / 2 +
          (k : ℝ)) * Real.exp (-q / (2 * τ)) ∂μτ := by
  rw [compoundGaussianDeriv, mul_left_comm (q ^ ((n : ℝ) / 2 + (k : ℝ))), ← integral_const_mul]
  exact congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ by
    rw [Real.div_rpow hq.le hτ.le, div_eq_mul_inv (q ^ _), ← Real.rpow_neg hτ.le, mul_assoc])

private lemma tendsto_integral_rpow_div_mul_exp {m : ℝ} (hm : 0 ≤ m) (μτ : Measure ℝ)
    [IsFiniteMeasure μτ] {l : Filter ℝ} [l.IsCountablyGenerated]
    (hl_pos : ∀ᶠ q in l, (0 : ℝ) < q)
    (hl_pt : ∀ τ : ℝ, 0 < τ →
      Tendsto (fun q : ℝ ↦ (q / τ) ^ m * Real.exp (-q / (2 * τ))) l (𝓝 0)) :
    Tendsto (fun q : ℝ ↦
        ∫ τ in Set.Ioi (0 : ℝ), (q / τ) ^ m * Real.exp (-q / (2 * τ)) ∂μτ) l (𝓝 0) := by
  have h_meas : ∀ᶠ q in l, AEStronglyMeasurable
      (fun τ : ℝ ↦ (q / τ) ^ m * Real.exp (-q / (2 * τ))) (μτ.restrict (Set.Ioi (0 : ℝ))) :=
    Filter.Eventually.of_forall fun _ ↦ (by fun_prop : Measurable _).aestronglyMeasurable
  have h_bound : ∃ C', ∀ᶠ q in l, ∀ᵐ τ ∂(μτ.restrict (Set.Ioi (0 : ℝ))),
      ‖(q / τ) ^ m * Real.exp (-q / (2 * τ))‖ ≤ C' := by
    refine ⟨max 1 ((2 : ℝ) ^ (Nat.ceil m) * ((Nat.ceil m).factorial : ℝ)), ?_⟩
    filter_upwards [hl_pos] with q hq
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (div_pos hq hτ).le _)
        (Real.exp_pos _).le), show -q / (2 * τ) = -(q / τ) / 2 by ring]
    exact rpow_mul_exp_neg_div_two_le hm (div_pos hq hτ)
  have hlim := MeasureTheory.tendsto_integral_filter_of_norm_le_const (f := fun _ ↦ (0 : ℝ)) h_meas
    h_bound (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ); exact hl_pt τ hτ)
  rwa [MeasureTheory.integral_zero] at hlim

private lemma tendsto_rpow_div_mul_exp_zero {m : ℝ} (hm : 0 < m) (τ : ℝ) :
    Tendsto (fun q : ℝ ↦ (q / τ) ^ m * Real.exp (-q / (2 * τ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hdiv : Tendsto (fun q : ℝ ↦ q / τ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((continuous_id.div_const τ).tendsto 0).mono_left nhdsWithin_le_nhds
  have hc := (Real.continuousAt_rpow_const (0 : ℝ) m (Or.inr hm.le)).tendsto.comp hdiv
  change Tendsto (fun q : ℝ ↦ (q / τ) ^ m) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ m)) at hc
  simpa [Real.zero_rpow hm.ne', neg_div] using hc.mul
    (((Real.continuous_exp.comp (continuous_neg.div_const (2 * τ))).tendsto 0).mono_left
      nhdsWithin_le_nhds)

private lemma tendsto_rpow_div_mul_exp_atTop (m : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun q : ℝ ↦ (q / τ) ^ m * Real.exp (-q / (2 * τ))) atTop (𝓝 0) := by
  have htop := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero m (1 / (2 * τ))
    (by positivity)).const_mul (τ ^ (-m))
  rw [mul_zero] at htop
  refine htop.congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    rw [Real.div_rpow hq.le hτ.le, div_eq_mul_inv (q ^ m), ← Real.rpow_neg hτ.le,
      show -(1 / (2 * τ)) * q = -q / (2 * τ) by ring]; ring)

private lemma tendsto_rpow_mul_compoundGaussianDeriv (n k : ℕ) (μτ : Measure ℝ)
    [IsFiniteMeasure μτ] {l : Filter ℝ} [l.IsCountablyGenerated]
    (hl_pos : ∀ᶠ q in l, (0 : ℝ) < q)
    (hl_pt : ∀ τ : ℝ, 0 < τ → Tendsto (fun q : ℝ ↦
      (q / τ) ^ ((n : ℝ) / 2 + (k : ℝ)) * Real.exp (-q / (2 * τ))) l (𝓝 0)) :
    Tendsto (fun q : ℝ ↦ q ^ ((n : ℝ) / 2 + (k : ℝ)) * compoundGaussianDeriv n k μτ q) l (𝓝 0) := by
  have hlim := (tendsto_integral_rpow_div_mul_exp (by positivity) μτ hl_pos hl_pt).const_mul
    ((-2 : ℝ) ^ (-(k : ℤ)) * (2 * Real.pi) ^ (-((n : ℝ) / 2)))
  rw [mul_zero] at hlim
  exact hlim.congr' (by
    filter_upwards [hl_pos] with q hq; exact (rpow_mul_compoundGaussianDeriv_eq n k μτ hq).symm)

private lemma sq_kernel_integral_le (n : ℕ) {μτ : Measure ℝ} [IsFiniteMeasure μτ]
    {q : ℝ} (hq : 0 < q) :
    (∫ τ in Set.Ioi (0 : ℝ), τ ^ (-((n : ℝ) / 2 + 1)) * Real.exp (-q / (2 * τ)) ∂μτ) ^ 2 ≤
      (∫ τ in Set.Ioi (0 : ℝ), τ ^ (-((n : ℝ) / 2)) * Real.exp (-q / (2 * τ)) ∂μτ) *
        (∫ τ in Set.Ioi (0 : ℝ), τ ^ (-((n : ℝ) / 2 + 2)) * Real.exp (-q / (2 * τ)) ∂μτ) := by
  have h := sub_nonneg.mpr (sq_compoundGaussianDeriv_one_le n (μτ := μτ) hq)
  rw [mul_comm (compoundGaussianDeriv n 0 _ _), compoundGaussian_hessian_eq] at h
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (by positivity)).mp h)

private lemma ellipticalPhi_compoundGaussian_eq (n : ℕ) {μτ : Measure ℝ} [IsFiniteMeasure μτ]
    (hμ_ne : μτ (Set.Ioi (0 : ℝ)) ≠ 0) {q : ℝ} (hq : 0 < q) :
    ellipticalPhi (compoundGaussianGenerator n μτ) q =
      (∫ τ in Set.Ioi (0 : ℝ), τ ^ (-((n : ℝ) / 2 + 1)) * Real.exp (-q / (2 * τ)) ∂μτ) /
        (∫ τ in Set.Ioi (0 : ℝ), τ ^ (-((n : ℝ) / 2)) * Real.exp (-q / (2 * τ)) ∂μτ) := by
  let I0 := ∫ τ in Set.Ioi (0 : ℝ), τ ^ (-((n : ℝ) / 2)) * Real.exp (-q / (2 * τ)) ∂μτ
  let I1 := ∫ τ in Set.Ioi (0 : ℝ), τ ^ (-((n : ℝ) / 2 + 1)) * Real.exp (-q / (2 * τ)) ∂μτ
  have hI0_pos : 0 < I0 := setIntegral_kernel_pos hμ_ne hq (by positivity)
  rw [ellipticalPhi_def, deriv_compoundGaussianGenerator n hq, compoundGaussianGenerator,
    compoundGaussianDeriv, compoundGaussianDeriv]
  simp only [Nat.cast_zero, Nat.cast_one, neg_zero, zpow_zero, one_mul, add_zero]
  rw [show (-2 : ℝ) ^ (-(1 : ℤ)) = -(1 / 2 : ℝ) by norm_num]
  have hc_ne : (2 * Real.pi) ^ (-((n : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  change -2 * (-(1 / 2 : ℝ) * (2 * Real.pi) ^ (-((n : ℝ) / 2)) * I1) /
      ((2 * Real.pi) ^ (-((n : ℝ) / 2)) * I0) = I1 / I0
  field_simp [hc_ne, hI0_pos.ne']

private lemma integrableOn_sq_mul_radialPDF_of_le_kernel_ratio {n : ℕ} (hn : 0 < n)
    {μτ : Measure ℝ} [IsFiniteMeasure μτ] (hμ : μτ (Set.Ioi (0 : ℝ)) ≠ 0) {C : ℝ}
    {h : ℝ → ℝ} (hh_cont : ContinuousOn h (Set.Ioi (0 : ℝ)))
    (hh_le : ∀ q > 0, ‖h q‖ ≤ C *
      ((∫ τ in Set.Ioi (0 : ℝ), τ ^ (-((n : ℝ) / 2 + 2)) * Real.exp (-q / (2 * τ)) ∂μτ) /
        (∫ τ in Set.Ioi (0 : ℝ), τ ^ (-((n : ℝ) / 2)) * Real.exp (-q / (2 * τ)) ∂μτ))) :
    IntegrableOn (fun q : ℝ ↦ q ^ 2 * h q * radialPDF n (compoundGaussianGenerator n μτ) q)
      (Set.Ioi (0 : ℝ)) := by
  let c : ℝ := C * ((ellipticalDelta n)⁻¹ * (2 * Real.pi) ^ (-((n : ℝ) / 2)))
  have hmeas : AEStronglyMeasurable (fun q : ℝ ↦ q ^ 2 * h q *
      radialPDF n (compoundGaussianGenerator n μτ) q) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (((ContinuousOn.pow continuousOn_id 2).mul hh_cont).mul
      (continuousOn_radialPDF_compoundGaussian n μτ)).aestronglyMeasurable measurableSet_Ioi
  refine Integrable.mono'
    ((integrableOn_rpow_add_mul_compoundGaussianKernel hn 2 μτ).const_mul c) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with q (hq : 0 < q)
  let I0 := ∫ τ in Set.Ioi (0 : ℝ), τ ^ (-((n : ℝ) / 2)) * Real.exp (-q / (2 * τ)) ∂μτ
  let I2 := ∫ τ in Set.Ioi (0 : ℝ), τ ^ (-((n : ℝ) / 2 + 2)) * Real.exp (-q / (2 * τ)) ∂μτ
  have hI0_pos : 0 < I0 := setIntegral_kernel_pos hμ hq (by positivity)
  have hrad_nn : 0 ≤ radialPDF n (compoundGaussianGenerator n μτ) q :=
    radialPDF_nonneg hn (fun t _ ↦ compoundGaussianGenerator_nonneg n μτ t) q
  have hg_eq : compoundGaussianGenerator n μτ q = (2 * Real.pi) ^ (-((n : ℝ) / 2)) * I0 := by
    rw [compoundGaussianGenerator, compoundGaussianDeriv]
    simp only [Nat.cast_zero, neg_zero, zpow_zero, one_mul, add_zero]; rfl
  have hpow : q ^ 2 * q ^ ((n : ℝ) / 2 - 1) = q ^ ((n : ℝ) / 2 + (2 : ℕ) - 1) := by
    rw [show (n : ℝ) / 2 + (2 : ℕ) - 1 = 2 + ((n : ℝ) / 2 - 1) by push_cast; ring,
      Real.rpow_add hq, Real.rpow_two]
  rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg q),
    Real.norm_of_nonneg hrad_nn]
  calc
    q ^ 2 * ‖h q‖ * radialPDF n (compoundGaussianGenerator n μτ) q
      ≤ q ^ 2 * (C * (I2 / I0)) * radialPDF n (compoundGaussianGenerator n μτ) q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hh_le q hq) (sq_nonneg q)) hrad_nn
    _ = c * (q ^ ((n : ℝ) / 2 + (2 : ℕ) - 1) * I2) := by
        rw [radialPDF_of_pos hq, hg_eq, ← hpow]; dsimp only [c]
        field_simp [hI0_pos.ne', (ellipticalDelta_pos hn).ne']

/-- Construct a `RegularEllipticalGenerator n` from any probability texture measure $\mu_\tau$
supported on $(0, \infty)$ with $\int_0^\infty \tau\,d\mu_\tau(\tau) = 1$
(`paper4.tex`, lines 508–510, 536–553). -/
def compoundGaussianRegularGenerator {n : ℕ} (hn : 0 < n) {μτ : Measure ℝ}
    [IsProbabilityMeasure μτ] (hμ : μτ (Set.Ioi (0 : ℝ)) = 1)
    (hτ_int : IntegrableOn id (Set.Ioi (0 : ℝ)) μτ)
    (hτ_mean : ∫ τ in Set.Ioi (0 : ℝ), τ ∂μτ = 1) : RegularEllipticalGenerator n :=
  have hμ_ne : μτ (Set.Ioi (0 : ℝ)) ≠ 0 := by rw [hμ]; exact one_ne_zero
  have hrad := integral_rpow_mul_radialPDF_compoundGaussian hn μτ (le_refl (0 : ℝ))
    (IntegrableOn.congr_fun (integrable_const (1 : ℝ)) (fun _ _ ↦ by simp) measurableSet_Ioi)
  have hmul := integral_rpow_mul_radialPDF_compoundGaussian hn μτ zero_le_one
    (hτ_int.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi)
  have hphi_cont : ContinuousOn (ellipticalPhi (compoundGaussianGenerator n μτ))
      (Set.Ioi (0 : ℝ)) := fun q hq ↦ by
    rw [show ellipticalPhi (compoundGaussianGenerator n μτ) =
        fun x ↦ -2 * deriv (compoundGaussianGenerator n μτ) x /
          compoundGaussianGenerator n μτ x from funext (ellipticalPhi_def _)]
    exact ((continuousOn_const.mul (fun _ hq' ↦
      (differentiableAt_deriv_compoundGaussianGenerator n hq').continuousAt.continuousWithinAt)).div
      (continuousOn_compoundGaussianDeriv n 0)
      fun x hx ↦ (compoundGaussianGenerator_pos n hμ_ne hx).ne') q hq
  { g := compoundGaussianGenerator n μτ, n_pos := hn
    g_pos := fun _ hq ↦ compoundGaussianGenerator_pos n hμ_ne hq
    differentiableOn_g := fun _ hq ↦
      (differentiableAt_compoundGaussianGenerator n hq).differentiableWithinAt
    integrable_radialPDF := hrad.1.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi
    integral_radialPDF := integral_radialPDF_compoundGaussian hn hμ
    integrable_mul_radialPDF := hmul.1.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi
    integral_mul_radialPDF := integral_mul_radialPDF_compoundGaussian hn hτ_int hτ_mean
    integrable_deriv_rpow := IntegrableOn.congr_fun
      ((integrableOn_rpow_add_mul_compoundGaussianKernel hn 1 μτ).const_mul
        ((-2 : ℝ) ^ (-(1 : ℤ)) * (2 * Real.pi) ^ (-((n : ℝ) / 2))))
      (fun q (hq : 0 < q) ↦ by
        rw [deriv_compoundGaussianGenerator n hq, compoundGaussianDeriv,
          show (n : ℝ) / 2 + ((1 : ℕ) : ℝ) - 1 = (n : ℝ) / 2 by norm_num, Nat.cast_one]; ring)
      measurableSet_Ioi
    tendsto_rpow_half_mul_zero := by
      simpa [compoundGaussianGenerator] using
        tendsto_rpow_mul_compoundGaussianDeriv n 0 μτ
          (self_mem_nhdsWithin : ∀ᶠ q in 𝓝[>] (0 : ℝ), (0 : ℝ) < q)
          fun τ _ ↦ by simpa using tendsto_rpow_div_mul_exp_zero (by positivity) τ
    tendsto_rpow_half_mul_atTop := by
      simpa [compoundGaussianGenerator] using
        tendsto_rpow_mul_compoundGaussianDeriv n 0 μτ (eventually_gt_atTop (0 : ℝ))
          fun _ hτ ↦ by simpa using tendsto_rpow_div_mul_exp_atTop _ hτ
    integrable_sq_score :=
      integrableOn_sq_mul_radialPDF_of_le_kernel_ratio hn hμ_ne (C := 1) (hphi_cont.pow 2)
        fun q hq ↦ by
          have hI0_pos := setIntegral_kernel_pos hμ_ne hq (by positivity : 0 ≤ (n : ℝ) / 2)
          rw [Real.norm_of_nonneg (sq_nonneg _), ellipticalPhi_compoundGaussian_eq n hμ_ne hq,
            one_mul, div_pow, div_le_div_iff₀ (sq_pos_of_pos hI0_pos) hI0_pos]
          exact (mul_le_mul_of_nonneg_right (sq_kernel_integral_le n hq) hI0_pos.le).trans_eq
            (by ring) }

/-- Integrability of $q^2 \varphi'(q) p(q)$ on $(0, \infty)$ for any finite $\mu_\tau$. -/
theorem integrableOn_sq_mul_deriv_phi_compoundGaussian {n : ℕ} (hn : 0 < n) {μτ : Measure ℝ}
    [IsFiniteMeasure μτ] :
    IntegrableOn (fun q : ℝ ↦ q ^ 2 * deriv (ellipticalPhi (compoundGaussianGenerator n μτ)) q *
      radialPDF n (compoundGaussianGenerator n μτ) q) (Set.Ioi (0 : ℝ)) := by
  by_cases hμ : μτ (Set.Ioi (0 : ℝ)) = 0
  · have hg0 : compoundGaussianGenerator n μτ = 0 := by
      ext y
      simp [compoundGaussianGenerator, compoundGaussianDeriv, Measure.restrict_eq_zero.mpr hμ]
    rw [show (fun q : ℝ ↦ q ^ 2 * deriv (ellipticalPhi (compoundGaussianGenerator n μτ)) q *
        radialPDF n (compoundGaussianGenerator n μτ) q) =
          0 from by ext q; simp [hg0, radialPDF_def]]
    exact integrableOn_zero
  · have hdphi_cont : ContinuousOn (deriv (ellipticalPhi (compoundGaussianGenerator n μτ)))
        (Set.Ioi (0 : ℝ)) :=
      (((continuousOn_const (c := (-2 : ℝ))).mul (((continuousOn_compoundGaussianDeriv n 2).mul
          (continuousOn_compoundGaussianDeriv n 0)).sub
          ((continuousOn_compoundGaussianDeriv n 1).pow 2))).div
        ((continuousOn_compoundGaussianDeriv n 0).pow 2)
        fun q hq ↦ pow_ne_zero 2 (compoundGaussianGenerator_pos n hμ hq).ne').congr
        fun q (hq : 0 < q) ↦ by
          rw [deriv_ellipticalPhi (differentiableAt_compoundGaussianGenerator n hq)
              (differentiableAt_deriv_compoundGaussianGenerator n hq)
              (compoundGaussianGenerator_pos n hμ hq).ne',
            deriv_compoundGaussianGenerator n hq, deriv_deriv_compoundGaussianGenerator n hq]; rfl
    refine integrableOn_sq_mul_radialPDF_of_le_kernel_ratio hn hμ (C := 1 / 2)
      hdphi_cont fun q hq ↦ ?_
    let I0 := ∫ τ in Set.Ioi (0 : ℝ), τ ^ (-((n : ℝ) / 2)) * Real.exp (-q / (2 * τ)) ∂μτ
    let I1 := ∫ τ in Set.Ioi (0 : ℝ), τ ^ (-((n : ℝ) / 2 + 1)) * Real.exp (-q / (2 * τ)) ∂μτ
    let I2 := ∫ τ in Set.Ioi (0 : ℝ), τ ^ (-((n : ℝ) / 2 + 2)) * Real.exp (-q / (2 * τ)) ∂μτ
    have hI0_pos : 0 < I0 := setIntegral_kernel_pos hμ hq (by positivity)
    have hc_ne : (2 * Real.pi) ^ (-((n : ℝ) / 2)) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    rw [Real.norm_eq_abs, abs_of_nonpos (compoundGaussian_phi_deriv_nonpos n hq),
      deriv_ellipticalPhi (differentiableAt_compoundGaussianGenerator n hq)
        (differentiableAt_deriv_compoundGaussianGenerator n hq)
        (compoundGaussianGenerator_pos n hμ hq).ne',
      deriv_compoundGaussianGenerator n hq, deriv_deriv_compoundGaussianGenerator n hq,
      compoundGaussianGenerator, compoundGaussian_hessian_eq, compoundGaussianDeriv]
    simp only [Nat.cast_zero, neg_zero, zpow_zero, one_mul, add_zero]
    rw [show -(-2 * (((1 / 2 : ℝ) * (2 * Real.pi) ^ (-((n : ℝ) / 2))) ^ 2 * (I0 * I2 - I1 ^ 2)) /
        ((2 * Real.pi) ^ (-((n : ℝ) / 2)) * I0) ^ 2) =
        (1 / 2 : ℝ) * (I0 * I2 - I1 ^ 2) / I0 ^ 2 by field_simp [hc_ne, hI0_pos.ne'],
      ← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos hI0_pos) hI0_pos]
    nlinarith [sq_nonneg I1, hI0_pos]

private lemma tendsto_rpow_half_add_one_mul_phi_mul_compoundGaussian (n : ℕ) {μτ : Measure ℝ}
    [IsFiniteMeasure μτ] {l : Filter ℝ} [l.IsCountablyGenerated]
    (hl_pos : ∀ᶠ q in l, (0 : ℝ) < q)
    (hl_pt : ∀ τ : ℝ, 0 < τ →
      Tendsto (fun q : ℝ ↦ (q / τ) ^ ((n : ℝ) / 2 + 1) * Real.exp (-q / (2 * τ))) l (𝓝 0)) :
    Tendsto (fun q : ℝ ↦ q ^ ((n : ℝ) / 2 + 1) *
      ellipticalPhi (compoundGaussianGenerator n μτ) q * compoundGaussianGenerator n μτ q)
      l (𝓝 0) := by
  by_cases hμ : μτ (Set.Ioi (0 : ℝ)) = 0
  · have hg0 : ∀ x, compoundGaussianDeriv n 0 μτ x = 0 := fun x ↦ by
      simp [compoundGaussianDeriv, Measure.restrict_eq_zero.mpr hμ]
    rw [show (fun q : ℝ ↦ q ^ ((n : ℝ) / 2 + 1) *
        ellipticalPhi (compoundGaussianGenerator n μτ) q *
        compoundGaussianGenerator n μτ q) = 0 from by
      ext q; simp [compoundGaussianGenerator, hg0]]
    exact tendsto_const_nhds
  · have hlim := (tendsto_rpow_mul_compoundGaussianDeriv n 1 μτ hl_pos
      (fun τ hτ ↦ by simpa using hl_pt τ hτ)).const_mul (-2 : ℝ)
    rw [mul_zero] at hlim
    refine hlim.congr' (by
      filter_upwards [hl_pos] with q (hq : 0 < q)
      rw [Nat.cast_one, ellipticalPhi_def, deriv_compoundGaussianGenerator n hq]
      have hg0 := (compoundGaussianGenerator_pos n hμ hq).ne'
      field_simp [hg0])

/-- Boundary decay $q^{n/2 + 1}\varphi(q)g(q) \to 0$ as $q \to 0^+$ for any finite $\mu_\tau$. -/
theorem tendsto_rpow_half_add_one_mul_phi_mul_compoundGaussian_zero (n : ℕ) {μτ : Measure ℝ}
    [IsFiniteMeasure μτ] :
    Tendsto (fun q : ℝ ↦ q ^ ((n : ℝ) / 2 + 1) *
      ellipticalPhi (compoundGaussianGenerator n μτ) q * compoundGaussianGenerator n μτ q)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_rpow_half_add_one_mul_phi_mul_compoundGaussian n self_mem_nhdsWithin
    fun τ _ ↦ tendsto_rpow_div_mul_exp_zero (by positivity) τ

/-- Boundary decay $q^{n/2 + 1}\varphi(q)g(q) \to 0$ as $q \to \infty$ for finite $\mu_\tau$. -/
theorem tendsto_rpow_half_add_one_mul_phi_mul_compoundGaussian_atTop (n : ℕ) {μτ : Measure ℝ}
    [IsFiniteMeasure μτ] :
    Tendsto (fun q : ℝ ↦ q ^ ((n : ℝ) / 2 + 1) *
      ellipticalPhi (compoundGaussianGenerator n μτ) q * compoundGaussianGenerator n μτ q)
      atTop (𝓝 0) :=
  tendsto_rpow_half_add_one_mul_phi_mul_compoundGaussian n (eventually_gt_atTop (0 : ℝ))
    fun _ hτ ↦ tendsto_rpow_div_mul_exp_atTop _ hτ

/-! ### 6. End-to-end Result 3(iii) and non-Gaussian witnesses -/

/-- Trace Cauchy–Schwarz inequality $\mathbf{M}_2 \le n\,\mathbf{M}_1$ in the Loewner order. -/
theorem covBasisM2_le_card_smul_covBasisM1 {ι q₂ : Type*} [Fintype ι] [DecidableEq ι] [Finite q₂]
    (dvecS : Matrix (ι × ι) q₂ ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ((Fintype.card ι : ℝ) • covBasisM1 dvecS S - covBasisM2 dvecS S).PosSemidef := by
  have : Fintype q₂ := Fintype.ofFinite q₂
  have hSinv_symm : S⁻¹ᵀ = S⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hS.inv.isHermitian.eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (((isSymm_covBasisM1 dvecS hS).smul (Fintype.card ι : ℝ)).sub (isSymm_covBasisM2 dvecS S))
    fun x ↦ ?_
  let v : ι × ι → ℝ := dvecS *ᵥ x
  let V : Matrix ι ι ℝ := Matrix.of fun i j ↦ v (j, i)
  have hV_vec : V.vec = v := rfl
  let R : Matrix ι ι ℝ := Matrix.posDefInvSqrt S; let W : Matrix ι ι ℝ := R * V * R
  have hM1 : x ⬝ᵥ (covBasisM1 dvecS S *ᵥ x) = ∑ i : ι, ∑ j : ι, (W i j) ^ 2 := by
    have hquad : x ⬝ᵥ (covBasisM1 dvecS S *ᵥ x) = V.vec ⬝ᵥ ((S⁻¹ ⊗ₖ S⁻¹) *ᵥ V.vec) := by
      rw [covBasisM1_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec, hV_vec]
    have hW_eq : Wᵀ * W = R * (Vᵀ * (S⁻¹ * V)) * R := by
      dsimp only [W, R]; rw [Matrix.transpose_mul, Matrix.transpose_mul, hS.isSymm_posDefInvSqrt.eq]
      calc
        S.posDefInvSqrt * (Vᵀ * S.posDefInvSqrt) * (S.posDefInvSqrt * V * S.posDefInvSqrt)
          = S.posDefInvSqrt * (Vᵀ * ((S.posDefInvSqrt * S.posDefInvSqrt) * V)) *
              S.posDefInvSqrt := by simp only [Matrix.mul_assoc]
        _ = S.posDefInvSqrt * (Vᵀ * (S⁻¹ * V)) * S.posDefInvSqrt := by
            rw [hS.posDefInvSqrt_mul_self]
    have htr : (Vᵀ * (S⁻¹ * V * S⁻¹)).trace = (Wᵀ * W).trace := by
      rw [hW_eq, Matrix.trace_mul_cycle R (Vᵀ * (S⁻¹ * V)) R, hS.posDefInvSqrt_mul_self,
        ← Matrix.mul_assoc Vᵀ (S⁻¹ * V) S⁻¹, Matrix.trace_mul_comm (Vᵀ * (S⁻¹ * V)) S⁻¹]
    rw [hquad, Matrix.kronecker_mulVec_vec, hSinv_symm, Matrix.vec_dotProduct_vec, htr]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
    exact Finset.sum_comm
  have hM2 : x ⬝ᵥ (covBasisM2 dvecS S *ᵥ x) = (∑ i : ι, W i i) ^ 2 := by
    have hquad : x ⬝ᵥ (covBasisM2 dvecS S *ᵥ x) = (S⁻¹.vec ⬝ᵥ V.vec) ^ 2 := by
      rw [covBasisM2_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
      change v ⬝ᵥ (Matrix.vecMulVec S⁻¹.vec S⁻¹.vec *ᵥ v) = _
      have hvv : v ⬝ᵥ (Matrix.vecMulVec S⁻¹.vec S⁻¹.vec *ᵥ v) = (S⁻¹.vec ⬝ᵥ v) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
        simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_assoc, ← Finset.sum_mul, mul_comm (v _), sq]
      rw [hvv, hV_vec]
    have htr : (S⁻¹ * V).trace = W.trace := by
      dsimp only [W]
      rw [← hS.posDefInvSqrt_mul_self, Matrix.mul_assoc R R V, Matrix.trace_mul_comm R (R * V)]
    rw [hquad, Matrix.vec_dotProduct_vec, hSinv_symm, htr, Matrix.trace]; rfl
  have hCS : (∑ i : ι, W i i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (W i i) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun i ↦ W i i)
  have hdiag := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    Finset.single_le_sum (f := fun j ↦ (W i j) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have htot := hCS.trans (mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg _))
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hM1, hM2]; linarith

/-- For every `RegularEllipticalGenerator n`, $\frac{n}{2(n+2)} < a_{1,n}(g)$
(`paper4.tex`, line 524). -/
theorem lt_ellipticalA1_of_regular {n : ℕ} (G : RegularEllipticalGenerator n) :
    (n : ℝ) / (2 * ((n : ℝ) + 2)) < ellipticalA1 n G.g := by
  refine lt_of_le_of_ne (le_ellipticalA1 G) fun heq ↦ ?_
  have h_int_zero : ∫ q in Set.Ioi (0 : ℝ),
      (q * ellipticalPhi G.g q - (n : ℝ)) ^ 2 * radialPDF n G.g q = 0 := by
    rw [integral_sq_sub_score_mul_radialPDF G, ← heq, sub_self, mul_zero]
  have hint_sub : IntegrableOn
      (fun q : ℝ ↦ (q * ellipticalPhi G.g q - (n : ℝ)) ^ 2 * radialPDF n G.g q)
      (Set.Ioi (0 : ℝ)) :=
    IntegrableOn.congr_fun ((G.integrable_sq_score.sub'
      (G.integrable_score.const_mul (2 * (n : ℝ)))).add
      (G.integrable_radialPDF.const_mul ((n : ℝ) ^ 2)))
      (fun _ _ ↦ by rw [Pi.add_apply]; ring) measurableSet_Ioi
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (fun q : ℝ ↦ (q * ellipticalPhi G.g q - (n : ℝ)) ^ 2 * radialPDF n G.g q) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q _
    exact mul_nonneg (sq_nonneg _) (radialPDF_nonneg G.n_pos (fun t ht ↦ (G.g_pos t ht).le) q)
  let F : ℝ → ℝ := fun t ↦ t ^ ((n : ℝ) / 2) * G.g t
  have hF_ae : deriv F =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      (setIntegral_eq_zero_iff_of_nonneg_ae hnn hint_sub).mp h_int_zero] with q (hq : 0 < q) hq0
    have hphi : q * ellipticalPhi G.g q = (n : ℝ) := sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hq0).resolve_right (radialPDF_pos G.n_pos hq (G.g_pos q hq)).ne'))
    exact (hasDerivAt_rpow_half_mul_zero_of_mul_ellipticalPhi_eq hq (G.g_pos q hq).ne'
      (G.differentiableOn_g.differentiableAt (isOpen_Ioi.mem_nhds hq)) hphi).deriv
  have hg_eq : ∀ q > 0, G.g q = G.g 1 * q ^ (-((n : ℝ) / 2)) := fun q hq ↦ by
    have hconst : q ^ ((n : ℝ) / 2) * G.g q = G.g 1 := by
      simpa [F, Real.one_rpow] using eq_on_Ioi_one_of_deriv_ae_zero (fun x hx ↦
        (hasDerivAt_rpow_half_mul n hx (G.differentiableOn_g.differentiableAt
          (isOpen_Ioi.mem_nhds hx))).differentiableAt.hasDerivAt) hF_ae hq
    rw [← hconst, mul_assoc, mul_comm (G.g q), ← mul_assoc, ← Real.rpow_add hq, add_neg_cancel,
      Real.rpow_zero, one_mul]
  refine not_integrableOn_Ioi_rpow (-1 : ℝ) (IntegrableOn.congr_fun
    (G.integrable_radialPDF.const_mul (ellipticalDelta n * (G.g 1)⁻¹))
    (fun q (hq : 0 < q) ↦ ?_) measurableSet_Ioi)
  rw [radialPDF_of_pos hq, hg_eq q hq]
  have hpow : q ^ ((n : ℝ) / 2 - 1) * q ^ (-((n : ℝ) / 2)) = q ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hq]; congr 1; ring
  rw [show ellipticalDelta n * (G.g 1)⁻¹ * ((ellipticalDelta n)⁻¹ * q ^ ((n : ℝ) / 2 - 1) *
        (G.g 1 * q ^ (-((n : ℝ) / 2)))) = q ^ ((n : ℝ) / 2 - 1) * q ^ (-((n : ℝ) / 2)) by
      field_simp [ellipticalDelta_ne_zero G.n_pos, (G.g_pos 1 one_pos).ne'], hpow]

/-- Positive definiteness of `ellipticalFIM22 (Fintype.card ι) G.g dvecS S` for regular $G$,
$\mathbf{\Sigma} \succ 0$, and injective `dvecS.mulVec`. -/
theorem posDef_ellipticalFIM22_of_regular {ι q₂ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype q₂] (G : RegularEllipticalGenerator (Fintype.card ι))
    (dvecS : Matrix (ι × ι) q₂ ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hd : Function.Injective dvecS.mulVec) :
    (ellipticalFIM22 (Fintype.card ι) G.g dvecS S).PosDef := by
  let n : ℕ := Fintype.card ι
  have ha1 : (n : ℝ) / (2 * ((n : ℝ) + 2)) < ellipticalA1 n G.g := lt_ellipticalA1_of_regular G
  have hM1 : (covBasisM1 dvecS S).PosDef := posDef_covBasisM1 dvecS hS hd
  rw [ellipticalFIM22_def]
  by_cases ha2 : 0 ≤ ellipticalA2 n G.g
  · exact (hM1.smul (lt_trans (by positivity) ha1)).add_posSemidef
      ((posSemidef_covBasisM2 dvecS S).smul ha2)
  · have ha2_neg : 0 < -ellipticalA2 n G.g := neg_pos.mpr (lt_of_not_ge ha2)
    have hcoeff : 0 < ellipticalA1 n G.g + (n : ℝ) * ellipticalA2 n G.g := by
      rw [ellipticalA2_def, show ellipticalA1 n G.g + (n : ℝ) * ((4⁻¹ : ℝ) *
          (2 * ellipticalA1 n G.g - 1)) = ((n : ℝ) + 2) / 2 *
          (ellipticalA1 n G.g - (n : ℝ) / (2 * ((n : ℝ) + 2))) by
        field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]; ring]
      exact mul_pos (by positivity) (sub_pos.mpr ha1)
    have hdecomp : ellipticalA1 n G.g • covBasisM1 dvecS S +
          ellipticalA2 n G.g • covBasisM2 dvecS S =
        (ellipticalA1 n G.g + (n : ℝ) * ellipticalA2 n G.g) • covBasisM1 dvecS S +
          (-ellipticalA2 n G.g) • ((n : ℝ) • covBasisM1 dvecS S - covBasisM2 dvecS S) := by
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hdecomp]
    exact (hM1.smul hcoeff).add_posSemidef
      ((covBasisM2_le_card_smul_covBasisM1 dvecS hS).smul ha2_neg.le)

/-- **General Result 3(iii) CRB dominance under $\varphi'(q) \le 0$** (`paper4.tex`, lines
538–553): for any `RegularEllipticalGenerator (Fintype.card ι)` satisfying the Abeida–Delmas
integration-by-parts conditions and $\varphi'(q) \le 0$ on $(0, \infty)$ (which holds for every
compound-Gaussian generator by `compoundGaussian_phi_deriv_nonpos`), the covariance CRB dominates
the Gaussian covariance CRB in the Loewner order, with strict positive-definite excess whenever
$g$ is not the Gaussian generator on $(0, \infty)$. -/
theorem result3iii_crb_of_phi_deriv_nonpos {ι q₂ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype q₂] [DecidableEq q₂] (G : RegularEllipticalGenerator (Fintype.card ι))
    (hgd2 : ∀ q > 0, DifferentiableAt ℝ (deriv G.g) q)
    (hint_phi' : IntegrableOn
      (fun q : ℝ ↦ q ^ 2 * deriv (ellipticalPhi G.g) q * radialPDF (Fintype.card ι) G.g q)
      (Set.Ioi (0 : ℝ)))
    (hlim0 : Tendsto
      (fun q : ℝ ↦ q ^ ((Fintype.card ι : ℝ) / 2 + 1) * ellipticalPhi G.g q * G.g q)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hlimTop : Tendsto
      (fun q : ℝ ↦ q ^ ((Fintype.card ι : ℝ) / 2 + 1) * ellipticalPhi G.g q * G.g q)
      atTop (𝓝 0))
    (hphi' : ∀ q > 0, deriv (ellipticalPhi G.g) q ≤ 0)
    (dvecS : Matrix (ι × ι) q₂ ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hd : Function.Injective dvecS.mulVec) :
    ((1 / 2 : ℝ) • covBasisM1 dvecS S)⁻¹ ≤ (ellipticalFIM22 (Fintype.card ι) G.g dvecS S)⁻¹ ∧
      ((¬ ∀ q > 0, G.g q = gaussianGenerator (Fintype.card ι) q) →
        ((ellipticalFIM22 (Fintype.card ι) G.g dvecS S)⁻¹ -
          ((1 / 2 : ℝ) • covBasisM1 dvecS S)⁻¹).PosDef) := by
  have hle := ellipticalA1_le_half_and_ellipticalA2_le_zero_of_phi_deriv_nonpos
    G hgd2 hint_phi' hlim0 hlimTop hphi'
  have hiff := ellipticalA1_eq_half_and_ellipticalA2_eq_zero_iff_of_phi_deriv_nonpos
    G hgd2 hint_phi' hlim0 hlimTop hphi'
  have hFIM := posDef_ellipticalFIM22_of_regular G dvecS hS hd
  have hrew : (1 / 2 : ℝ) • covBasisM1 dvecS S - ellipticalFIM22 (Fintype.card ι) G.g dvecS S =
      (1 / 2 - ellipticalA1 (Fintype.card ι) G.g) • covBasisM1 dvecS S +
        (-ellipticalA2 (Fintype.card ι) G.g) • covBasisM2 dvecS S := by
    ext i j; simp only [ellipticalFIM22_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  refine ⟨(Matrix.le_iff).mpr (posSemidef_inv_sub_inv hFIM (by
    rw [hrew]; exact ((posSemidef_covBasisM1 dvecS hS).smul (sub_nonneg.mpr hle.1)).add
      ((posSemidef_covBasisM2 dvecS S).smul (neg_nonneg.mpr hle.2)))), fun hne ↦ ?_⟩
  have hlt1 : ellipticalA1 (Fintype.card ι) G.g < 1 / 2 := lt_of_le_of_ne hle.1 fun h1 ↦
    hne (hiff.mp ⟨h1, by rw [ellipticalA2_def, h1]; norm_num⟩)
  have hlt2 : ellipticalA2 (Fintype.card ι) G.g < 0 := by rw [ellipticalA2_def]; linarith
  exact posDef_inv_sub_inv hFIM (by
    rw [hrew]; exact ((posDef_covBasisM1 dvecS hS hd).smul (sub_pos.mpr hlt1)).add_posSemidef
      ((posSemidef_covBasisM2 dvecS S).smul (neg_pos.mpr hlt2).le))

/-- **Result 3(iii) coefficient comparison (`paper4.tex`, lines 548–553)** for any probability
texture measure $\mu_\tau$ on $(0, \infty)$ with $\mathrm{E}[\tau] = 1$. -/
theorem result3iii_compoundGaussian_coeffs {n : ℕ} (hn : 0 < n) {μτ : Measure ℝ}
    [IsProbabilityMeasure μτ] (hμ : μτ (Set.Ioi (0 : ℝ)) = 1)
    (hτ_int : IntegrableOn id (Set.Ioi (0 : ℝ)) μτ)
    (hτ_mean : ∫ τ in Set.Ioi (0 : ℝ), τ ∂μτ = 1) :
    let g := compoundGaussianGenerator n μτ
    (ellipticalA1 n g ≤ 1 / 2 ∧ ellipticalA2 n g ≤ 0) ∧
      ((ellipticalA1 n g = 1 / 2 ∧ ellipticalA2 n g = 0) ↔ μτ = Measure.dirac 1) ∧
      (μτ ≠ Measure.dirac 1 → ellipticalA1 n g < 1 / 2 ∧ ellipticalA2 n g < 0) := by
  intro g
  let G := compoundGaussianRegularGenerator hn hμ hτ_int hτ_mean
  have hgd2 : ∀ q > 0, DifferentiableAt ℝ (deriv G.g) q :=
    fun _ hq ↦ differentiableAt_deriv_compoundGaussianGenerator n hq
  have hint_phi' := integrableOn_sq_mul_deriv_phi_compoundGaussian hn (μτ := μτ)
  have hlim0 := tendsto_rpow_half_add_one_mul_phi_mul_compoundGaussian_zero n (μτ := μτ)
  have hlimTop := tendsto_rpow_half_add_one_mul_phi_mul_compoundGaussian_atTop n (μτ := μτ)
  have hphi' : ∀ q > 0, deriv (ellipticalPhi G.g) q ≤ 0 :=
    fun _ hq ↦ compoundGaussian_phi_deriv_nonpos n hq
  have hle := ellipticalA1_le_half_and_ellipticalA2_le_zero_of_phi_deriv_nonpos
    G hgd2 hint_phi' hlim0 hlimTop hphi'
  have hiff_g := ellipticalA1_eq_half_and_ellipticalA2_eq_zero_iff_of_phi_deriv_nonpos
    G hgd2 hint_phi' hlim0 hlimTop hphi'
  change (_ ≤ 1 / 2 ∧ _ ≤ 0) at hle; change (_ = 1 / 2 ∧ _ = 0 ↔ _) at hiff_g
  have hiff_dirac : (ellipticalA1 n g = 1 / 2 ∧ ellipticalA2 n g = 0) ↔ μτ = Measure.dirac 1 := by
    constructor
    · intro heq; have hgauss := hiff_g.mp heq
      have hev1 : ellipticalPhi g =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ 1 := by
        filter_upwards [isOpen_Ioi.mem_nhds one_pos] with q hq
        have hev : g =ᶠ[𝓝 q] gaussianGenerator n := by
          filter_upwards [isOpen_Ioi.mem_nhds hq] with t ht; exact hgauss t ht
        rw [ellipticalPhi_def, hev.deriv_eq, show g q = gaussianGenerator n q from hgauss q hq,
          ← ellipticalPhi_def, ellipticalPhi_gaussianGenerator]
      exact (compoundGaussian_phi_deriv_eq_zero_iff n hμ hτ_int hτ_mean one_pos).mp
        (by rw [hev1.deriv_eq]; simp)
    · intro hdir; subst hdir; exact hiff_g.mpr fun q _ ↦ compoundGaussianGenerator_dirac_one n q
  refine ⟨hle, hiff_dirac, fun hne ↦ ?_⟩
  have hlt1 : ellipticalA1 n g < 1 / 2 := lt_of_le_of_ne hle.1 fun h1 ↦
    (mt hiff_dirac.mp hne) ⟨h1, by rw [ellipticalA2_def, h1]; norm_num⟩
  exact ⟨hlt1, by rw [ellipticalA2_def]; linarith⟩

/-- **End-to-end Result 3(iii) (`paper4.tex`, lines 508–510, 536–553)**: for any compound
Gaussian probability texture measure $\mu_\tau$ on $(0, \infty)$ with $\mathrm{E}[\tau] = 1$,
the covariance CRB dominates the Gaussian covariance CRB in the Loewner order, with strict
positive-definite excess whenever $\mu_\tau \ne \delta_1$ and `dvecS.mulVec` is injective. -/
theorem result3iii_compoundGaussian_crb {ι q₂ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype q₂] [DecidableEq q₂] {n : ℕ} (hn_eq : n = Fintype.card ι)
    {μτ : Measure ℝ} [IsProbabilityMeasure μτ] (hμ : μτ (Set.Ioi (0 : ℝ)) = 1)
    (hτ_int : IntegrableOn id (Set.Ioi (0 : ℝ)) μτ)
    (hτ_mean : ∫ τ in Set.Ioi (0 : ℝ), τ ∂μτ = 1)
    (dvecS : Matrix (ι × ι) q₂ ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hd : Function.Injective dvecS.mulVec) :
    let g := compoundGaussianGenerator n μτ
    (ellipticalA1 n g ≤ 1 / 2 ∧ ellipticalA2 n g ≤ 0) ∧
      ((ellipticalA1 n g = 1 / 2 ∧ ellipticalA2 n g = 0) ↔ μτ = Measure.dirac 1) ∧
      (μτ ≠ Measure.dirac 1 → ellipticalA1 n g < 1 / 2 ∧ ellipticalA2 n g < 0) ∧
      ((1 / 2 : ℝ) • covBasisM1 dvecS S)⁻¹ ≤ (ellipticalFIM22 n g dvecS S)⁻¹ ∧
      (μτ ≠ Measure.dirac 1 →
        ((ellipticalFIM22 n g dvecS S)⁻¹ - ((1 / 2 : ℝ) • covBasisM1 dvecS S)⁻¹).PosDef) := by
  subst hn_eq; intro g
  have hn : 0 < Fintype.card ι := Fintype.card_pos
  let G := compoundGaussianRegularGenerator hn hμ hτ_int hτ_mean
  obtain ⟨hle, hiff, hstrict⟩ := result3iii_compoundGaussian_coeffs hn hμ hτ_int hτ_mean
  have hint_phi' := integrableOn_sq_mul_deriv_phi_compoundGaussian hn (μτ := μτ)
  have hlim0 :=
    tendsto_rpow_half_add_one_mul_phi_mul_compoundGaussian_zero (Fintype.card ι) (μτ := μτ)
  have hlimTop :=
    tendsto_rpow_half_add_one_mul_phi_mul_compoundGaussian_atTop (Fintype.card ι) (μτ := μτ)
  obtain ⟨hcrb_le, hcrb_pos⟩ := result3iii_crb_of_phi_deriv_nonpos G
    (fun _ hq ↦ differentiableAt_deriv_compoundGaussianGenerator _ hq)
    hint_phi' hlim0 hlimTop (fun _ hq ↦ compoundGaussian_phi_deriv_nonpos _ hq) dvecS hS hd
  refine ⟨hle, hiff, hstrict, hcrb_le, fun hne ↦ hcrb_pos fun hgauss ↦ (hstrict hne).1.ne ?_⟩
  exact ((ellipticalA1_eq_half_and_ellipticalA2_eq_zero_iff_of_phi_deriv_nonpos G
    (fun _ hq ↦ differentiableAt_deriv_compoundGaussianGenerator _ hq)
    hint_phi' hlim0 hlimTop (fun _ hq ↦ compoundGaussian_phi_deriv_nonpos _ hq)).mpr hgauss).1

private lemma posDef_ellipticalFIM22_compoundGaussian {ι q₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype q₂] {n : ℕ} (hn_eq : n = Fintype.card ι) {μτ : Measure ℝ}
    [IsProbabilityMeasure μτ] (hμ : μτ (Set.Ioi (0 : ℝ)) = 1)
    (hτ_int : IntegrableOn id (Set.Ioi (0 : ℝ)) μτ)
    (hτ_mean : ∫ τ in Set.Ioi (0 : ℝ), τ ∂μτ = 1) (dvecS : Matrix (ι × ι) q₂ ℝ)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (hd : Function.Injective dvecS.mulVec) :
    (ellipticalFIM22 n (compoundGaussianGenerator n μτ) dvecS S).PosDef := by
  subst hn_eq
  exact posDef_ellipticalFIM22_of_regular
    (compoundGaussianRegularGenerator Fintype.card_pos hμ hτ_int hτ_mean) dvecS hS hd

private lemma result3iii_witness_of_measure {μτ : Measure ℝ} [IsProbabilityMeasure μτ]
    (hIoi : μτ (Set.Ioi (0 : ℝ)) = 1) (hτ_int : IntegrableOn id (Set.Ioi (0 : ℝ)) μτ)
    (hmean : ∫ τ in Set.Ioi (0 : ℝ), τ ∂μτ = 1) (hne : μτ ≠ Measure.dirac 1) :
    ∃ (dS : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (dvecS : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ ij k, dvecS ij k = (dS k).vec ij) ∧ (∀ k, (dS k).IsSymm) ∧
      S.PosDef ∧ Function.Injective dvecS.mulVec ∧
      (ellipticalFIM22 2 (compoundGaussianGenerator 2 μτ) dvecS S).PosDef ∧
      ((1 / 2 : ℝ) • covBasisM1 dvecS S).PosDef ∧
      ellipticalA1 2 (compoundGaussianGenerator 2 μτ) < 1 / 2 ∧
      ellipticalA2 2 (compoundGaussianGenerator 2 μτ) < 0 ∧
      ((1 / 2 : ℝ) • covBasisM1 dvecS S)⁻¹ ≤
        (ellipticalFIM22 2 (compoundGaussianGenerator 2 μτ) dvecS S)⁻¹ ∧
      ((ellipticalFIM22 2 (compoundGaussianGenerator 2 μτ) dvecS S)⁻¹ -
        ((1 / 2 : ℝ) • covBasisM1 dvecS S)⁻¹).PosDef := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := 1
  let dS : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![1, (0 : ℝ)]
  let dvecS : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ :=
    Matrix.of fun ij _ ↦ (Matrix.diagonal ![1, (0 : ℝ)]).vec ij
  have hS : S.PosDef := Matrix.PosDef.one
  have hd : Function.Injective dvecS.mulVec := fun u v huv ↦ by
    ext k; fin_cases k
    simpa [dvecS, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.vec] using
      congr_fun huv ((0 : Fin 2), (0 : Fin 2))
  obtain ⟨_, _, hstrict, hcrb_le, hcrb_pos⟩ :=
    result3iii_compoundGaussian_crb (n := 2) rfl hIoi hτ_int hmean dvecS hS hd
  obtain ⟨hlt1, hlt2⟩ := hstrict hne
  exact ⟨dS, dvecS, S, fun _ _ ↦ rfl, fun _ ↦ Matrix.isSymm_diagonal _, hS, hd,
    posDef_ellipticalFIM22_compoundGaussian rfl hIoi hτ_int hmean dvecS hS hd,
    (posDef_covBasisM1 dvecS hS hd).smul (by norm_num : (0 : ℝ) < 1 / 2),
    hlt1, hlt2, hcrb_le, hcrb_pos hne⟩

/-- Concrete two-point non-Gaussian witness for Result 3(iii) on
$\mu_\tau = \frac{1}{2}\delta_{1/2} + \frac{1}{2}\delta_{3/2}$, $\iota = \mathrm{Fin}\ 2$,
$q_2 = \mathrm{Fin}\ 1$, $\mathbf{\Sigma} = \mathbf{I}_2$, and
$d\mathbf{\Sigma}/d\theta_2 = \mathrm{diag}(1, 0)$. -/
theorem exists_result3iii_two_point_witness :
    ∃ (μτ : Measure ℝ) (dS : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (dvecS : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure μτ ∧ μτ (Set.Icc (1 / 2 : ℝ) (3 / 2 : ℝ)) = 1 ∧
      ∫ τ in Set.Ioi (0 : ℝ), τ ∂μτ = 1 ∧ μτ ≠ Measure.dirac 1 ∧
      (∀ ij k, dvecS ij k = (dS k).vec ij) ∧ (∀ k, (dS k).IsSymm) ∧
      S.PosDef ∧ Function.Injective dvecS.mulVec ∧
      (ellipticalFIM22 2 (compoundGaussianGenerator 2 μτ) dvecS S).PosDef ∧
      ((1 / 2 : ℝ) • covBasisM1 dvecS S).PosDef ∧
      ellipticalA1 2 (compoundGaussianGenerator 2 μτ) < 1 / 2 ∧
      ellipticalA2 2 (compoundGaussianGenerator 2 μτ) < 0 ∧
      ((1 / 2 : ℝ) • covBasisM1 dvecS S)⁻¹ ≤
        (ellipticalFIM22 2 (compoundGaussianGenerator 2 μτ) dvecS S)⁻¹ ∧
      ((ellipticalFIM22 2 (compoundGaussianGenerator 2 μτ) dvecS S)⁻¹ -
        ((1 / 2 : ℝ) • covBasisM1 dvecS S)⁻¹).PosDef := by
  let μτ : Measure ℝ :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 2 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (3 / 2 : ℝ)
  have hc : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hmem_one {s : Set ℝ} (hs : MeasurableSet s) (h1 : (1 / 2 : ℝ) ∈ s) (h2 : (3 / 2 : ℝ) ∈ s) :
      μτ s = 1 := by
    dsimp only [μτ]
    rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs,
      Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply, Pi.one_apply,
      smul_eq_mul, mul_one, one_div, ENNReal.inv_two_add_inv_two]
  have hprob : IsProbabilityMeasure μτ :=
    ⟨hmem_one MeasurableSet.univ (Set.mem_univ _) (Set.mem_univ _)⟩
  have hIcc : μτ (Set.Icc (1 / 2 : ℝ) (3 / 2 : ℝ)) = 1 :=
    hmem_one measurableSet_Icc (by constructor <;> norm_num) (by constructor <;> norm_num)
  have hIoi : μτ (Set.Ioi (0 : ℝ)) = 1 :=
    hmem_one measurableSet_Ioi (by norm_num) (by norm_num)
  have hτ_int : IntegrableOn id (Set.Ioi (0 : ℝ)) μτ := by
    dsimp only [μτ]
    rw [IntegrableOn, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul]
    exact ((integrable_dirac eNorm_lt_top).restrict.smul_measure hc).add_measure
      ((integrable_dirac eNorm_lt_top).restrict.smul_measure hc)
  have hmean : ∫ τ in Set.Ioi (0 : ℝ), τ ∂μτ = 1 := by
    dsimp only [μτ]
    have h12 : (1 / 2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
    have h32 : (3 / 2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
    rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      integral_add_measure ((integrable_dirac eNorm_lt_top).restrict.smul_measure hc)
        ((integrable_dirac eNorm_lt_top).restrict.smul_measure hc),
      integral_smul_measure, integral_smul_measure, setIntegral_dirac, setIntegral_dirac,
      ite_eq_left_iff.mpr fun h ↦ absurd h12 h, ite_eq_left_iff.mpr fun h ↦ absurd h32 h]
    simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]; norm_num
  have hne : μτ ≠ Measure.dirac 1 := fun h ↦ by
    have hpt := congrArg (fun ν : Measure ℝ ↦ ν {(1 : ℝ)}) h
    simp [μτ, Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ)),
      (by norm_num : (3 / 2 : ℝ) ≠ 1)] at hpt
  obtain ⟨dS, dvecS, S, hrest⟩ := result3iii_witness_of_measure hIoi hτ_int hmean hne
  exact ⟨μτ, dS, dvecS, S, hprob, hIcc, hmean, hne, hrest⟩

open TauCeti.Probability in
/-- Non-compact unbounded-support Student-$t$ ($\nu = 4$) witness for Result 3(iii) using
$\mu_\tau = \mathrm{InvGamma}(2, 1)$ (`TauCeti.Probability.inverseGammaMeasure 2 1`),
$\iota = \mathrm{Fin}\ 2$, $q_2 = \mathrm{Fin}\ 1$, $\mathbf{\Sigma} = \mathbf{I}_2$, and
$d\mathbf{\Sigma}/d\theta_2 = \mathrm{diag}(1, 0)$. -/
theorem exists_result3iii_student_t_witness :
    ∃ (μτ : Measure ℝ) (dS : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (dvecS : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure μτ ∧ μτ (Set.Ioi (0 : ℝ)) = 1 ∧
      IntegrableOn id (Set.Ioi (0 : ℝ)) μτ ∧
      ∫ τ in Set.Ioi (0 : ℝ), τ ∂μτ = 1 ∧ μτ ≠ Measure.dirac 1 ∧
      (∀ R : ℝ, μτ (Set.Ioi R) ≠ 0) ∧
      (∀ ij k, dvecS ij k = (dS k).vec ij) ∧ (∀ k, (dS k).IsSymm) ∧
      S.PosDef ∧ Function.Injective dvecS.mulVec ∧
      (ellipticalFIM22 2 (compoundGaussianGenerator 2 μτ) dvecS S).PosDef ∧
      ((1 / 2 : ℝ) • covBasisM1 dvecS S).PosDef ∧
      ellipticalA1 2 (compoundGaussianGenerator 2 μτ) < 1 / 2 ∧
      ellipticalA2 2 (compoundGaussianGenerator 2 μτ) < 0 ∧
      ((1 / 2 : ℝ) • covBasisM1 dvecS S)⁻¹ ≤
        (ellipticalFIM22 2 (compoundGaussianGenerator 2 μτ) dvecS S)⁻¹ ∧
      ((ellipticalFIM22 2 (compoundGaussianGenerator 2 μτ) dvecS S)⁻¹ -
        ((1 / 2 : ℝ) • covBasisM1 dvecS S)⁻¹).PosDef := by
  let μτ : Measure ℝ := inverseGammaMeasure 2 1
  have hprob : IsProbabilityMeasure μτ :=
    isProbabilityMeasure_inverseGammaMeasure (by norm_num) one_pos
  have hIoi : μτ (Set.Ioi (0 : ℝ)) = 1 := by
    have hcomp : μτ (Set.Ioi (0 : ℝ))ᶜ = 0 := by
      rw [Set.compl_Ioi]; exact inverseGammaMeasure_Iic_zero 2 1
    have hsum := measure_add_measure_compl (μ := μτ) (measurableSet_Ioi (a := (0 : ℝ)))
    rwa [hcomp, add_zero, measure_univ] at hsum
  have hτ_int : IntegrableOn id (Set.Ioi (0 : ℝ)) μτ :=
    ((integrable_id_inverseGammaMeasure_iff (by norm_num) one_pos).mpr (by norm_num)).integrableOn
  have hmean : ∫ τ in Set.Ioi (0 : ℝ), τ ∂μτ = 1 := by
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero
        ((ae_pos_inverseGammaMeasure 2 1).mono fun _ hx hnot ↦ absurd hx hnot),
      integral_id_inverseGammaMeasure one_pos (by norm_num)]; norm_num
  have hne : μτ ≠ Measure.dirac 1 := fun h ↦
    not_integrable_sq_inverseGammaMeasure (by norm_num) one_pos (le_refl (2 : ℝ))
      (by rw [show inverseGammaMeasure 2 1 = μτ from rfl, h]; exact integrable_dirac eNorm_lt_top)
  have hunbdd : ∀ R : ℝ, μτ (Set.Ioi R) ≠ 0 := fun R hzero ↦ by
    rw [show μτ = inverseGammaMeasure 2 1 from rfl, inverseGammaMeasure_eq_withDensity,
      withDensity_apply _ measurableSet_Ioi,
      lintegral_eq_zero_iff (measurable_inverseGammaPDF 2 1)] at hzero
    have hm : MeasurableSet {x : ℝ | inverseGammaPDF 2 1 x ≠ 0} :=
      (measurable_inverseGammaPDF 2 1) (measurableSet_singleton (0 : ℝ≥0∞)).compl
    have hnull : volume (Set.Ioi R ∩ {x : ℝ | inverseGammaPDF 2 1 x ≠ 0}) = 0 := by
      rw [Set.inter_comm, ← Measure.restrict_apply hm]; exact ae_iff.mp hzero
    have hsub : Set.Ioi (max R 0) ⊆ Set.Ioi R ∩ {x : ℝ | inverseGammaPDF 2 1 x ≠ 0} :=
      fun x hx ↦ by
        have hx0 : 0 < x := lt_of_le_of_lt (le_max_right R 0) hx
        refine ⟨lt_of_le_of_lt (le_max_left R 0) hx, ?_⟩
        rw [Set.mem_ofPred_eq, inverseGammaPDF_of_pos (by norm_num) one_pos hx0]
        exact (ENNReal.ofReal_pos.mpr (mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos one_pos _)
          (Real.Gamma_pos_of_pos (by norm_num))) (Real.rpow_pos_of_pos hx0 _))
          (Real.exp_pos _))).ne'
    exact ENNReal.top_ne_zero (by simpa [Real.volume_Ioi] using measure_mono_null hsub hnull)
  obtain ⟨dS, dvecS, S, hrest⟩ := result3iii_witness_of_measure hIoi hτ_int hmean hne
  exact ⟨μτ, dS, dvecS, S, hprob, hIoi, hτ_int, hmean, hne, hunbdd, hrest⟩

end Papers.arxiv_2604_06974
