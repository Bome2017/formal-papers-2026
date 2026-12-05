module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Harbuzova, Or Ordentlich, Yury
   Polyanskiy, "Price of metric universality in vector quantization is at most 0.11 bit",
   arXiv:2602.05790 (v2), https://arxiv.org/abs/2602.05790. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05790.RateDistortionCurves
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Worst-Case Rate Gap Bound: Analytic Bound and Theorem 2 (`arXiv:2602.05790v2`)

This module defines the rate-gap functional `rateGap` and normalized-spectrum predicate
`IsNormalizedSpectrum`, and establishes the finite-dimensional analytic rate-gap upper bound and
unrestricted Theorem 2 (`\label{thm:worst_case}`, Main Result II) of `arXiv:2602.05790v2`
(`intro.tex`, lines 287–315; `worst_case_gap_analytic.tex`, lines 1–36) under standard Lean axioms:

* **Rate-gap functional & normalized spectra** (`rateGap`, `IsNormalizedSpectrum`,
  `isNormalizedSpectrum_const_one`): defines
  $G(\lambda, D) = \mathbf{R}_{\mathrm{rc}}(\lambda, D) - \mathbf{R}_{\mathrm{wf}}(\lambda, D)$
  on nonnegative spectra $\lambda \in \mathbb{R}_+^n$ with $\sum_{i=1}^n \lambda_i = n$.
* **Universal analytic upper bound** (`rateGap_le_sharp_const`,
  `rateGap_le_sharp_const_of_normalized`, `sharp_const_lt_eleven_hundredths`): for every active
  distortion level $0 < D < \frac{1}{n} \sum_{i=1}^n \lambda_i$ on $\lambda \in \mathbb{R}_+^n$
  (and in particular for every normalized spectrum and $D \in (0, 1)$),
  $$\mathbf{R}_{\mathrm{rc}}(\lambda, D) - \mathbf{R}_{\mathrm{wf}}(\lambda, D)
    \le \frac{19}{250 \ln 2} < 0.11\,.$$
* **Unrestricted `v2` Theorem 2** (`worst_case_rateGap_le_Ioo`,
  `worst_case_rateGap_le_nonneg_orthant_Ioo`, `exists_pos_rateGap_lt_eleven_hundredths`): proves
  the $\le 0.11$ bit worst-case rate-gap bound over all
  $D^\star \in (0, 1)$ and normalized spectra $\lambda \in \mathbb{R}_+^n$ with
  $\sum_{i=1}^n \lambda_i = n$, pointwise and in fixed-$D^\star$, joint, and iterated double
  suprema (subsuming Figure 1, `worst_case_gap_plot2.png`), together with
  a strict interior witness on `Fin 2`.

## Main declarations

* `Papers.arxiv_2602_05790.rateGap`
* `Papers.arxiv_2602_05790.IsNormalizedSpectrum`
* `Papers.arxiv_2602_05790.sharp_const_lt_eleven_hundredths`
* `Papers.arxiv_2602_05790.rateGap_le_sharp_const`
* `Papers.arxiv_2602_05790.rateGap_le_sharp_const_of_normalized`
* `Papers.arxiv_2602_05790.worst_case_rateGap_le_Ioo`
* `Papers.arxiv_2602_05790.worst_case_rateGap_le_nonneg_orthant_Ioo`
* `Papers.arxiv_2602_05790.exists_pos_rateGap_lt_eleven_hundredths`

## Source correspondence

* `intro.tex` (`v2`, lines 287–315).
* `worst_case_gap_analytic.tex` (`v2` Appendix D, lines 1–36).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_05790

open Matrix Real BigOperators Set

/-! ### Section 1: Rate-Gap Functional and Normalized Spectra -/

/-- Rate-gap functional $G(\lambda, D) = \mathbf{R}_{\mathrm{rc}}(\lambda, D) -
\mathbf{R}_{\mathrm{wf}}(\lambda, D)$ (`intro.tex`, lines 287–291; `worst_case_gap_analytic.tex`,
lines 29–34). -/
noncomputable def rateGap {n : ℕ} (lam : Fin n → ℝ) (D : ℝ) : ℝ :=
  rcRate lam D - wfRate lam D

theorem rateGap_def {n : ℕ} :
    rateGap (n := n) = fun lam D ↦ rcRate lam D - wfRate lam D := by
  rfl

@[simp]
theorem rateGap_apply {n : ℕ} (lam : Fin n → ℝ) (D : ℝ) :
    rateGap lam D = rcRate lam D - wfRate lam D := by
  rfl

theorem rateGap_comp_equiv {n : ℕ} (lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (D : ℝ) :
    rateGap (lam ∘ σ) D = rateGap lam D := by
  rw [rateGap_apply, rateGap_apply, rcRate_comp_equiv, wfRate_comp_equiv]

/-- Scaled simplex of nonnegative spectra $\lambda \in \mathbb{R}_+^n$ with
$\sum_{i=1}^n \lambda_i = n$ (`intro.tex`, lines 287–291; `worst_case_gap_analytic.tex`,
lines 29–34). -/
def IsNormalizedSpectrum {n : ℕ} (lam : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 ≤ lam i) ∧ ∑ i : Fin n, lam i = (n : ℝ)

theorem isNormalizedSpectrum_def {n : ℕ} (lam : Fin n → ℝ) :
    IsNormalizedSpectrum lam = ((∀ i : Fin n, 0 ≤ lam i) ∧ ∑ i : Fin n, lam i = (n : ℝ)) := by
  rfl

@[simp]
theorem isNormalizedSpectrum_iff {n : ℕ} (lam : Fin n → ℝ) :
    IsNormalizedSpectrum lam ↔ (∀ i : Fin n, 0 ≤ lam i) ∧ ∑ i : Fin n, lam i = (n : ℝ) :=
  Iff.rfl

theorem IsNormalizedSpectrum.mean_eq_one {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : IsNormalizedSpectrum lam) :
    (1 / (n : ℝ)) * ∑ i : Fin n, lam i = 1 := by
  rw [hlam.2, one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne')]

theorem IsNormalizedSpectrum.le_dim {n : ℕ} {lam : Fin n → ℝ}
    (hlam : IsNormalizedSpectrum lam) (i : Fin n) :
    lam i ≤ (n : ℝ) := by
  rw [← hlam.2]
  exact Finset.single_le_sum (fun j _ ↦ hlam.1 j) (Finset.mem_univ i)

theorem IsNormalizedSpectrum.comp_equiv {n : ℕ} {lam : Fin n → ℝ}
    (hlam : IsNormalizedSpectrum lam) (σ : Equiv.Perm (Fin n)) :
    IsNormalizedSpectrum (lam ∘ σ) :=
  ⟨fun i ↦ hlam.1 (σ i), (Equiv.sum_comp σ lam).trans hlam.2⟩

theorem isNormalizedSpectrum_const_one (n : ℕ) :
    IsNormalizedSpectrum (fun _ : Fin n ↦ (1 : ℝ)) :=
  ⟨fun _ ↦ zero_le_one, by simp⟩

/-! ### Section 2: Numerical Bounds, Padé Inequality, and Pointwise Lagrangian Majorant -/

private lemma sharp_const_pos : 0 < (19 : ℝ) / (250 * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

/-- The analytic upper-bound constant $\frac{19}{250 \ln 2} \approx 0.10964$ is strictly below
$0.11$ bits. -/
theorem sharp_const_lt_eleven_hundredths : (19 : ℝ) / (250 * Real.log 2) < 11 / 100 := by
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  rw [div_lt_iff₀ (by linarith : 0 < 250 * Real.log 2)]; linarith

private lemma half_lt_log_thirty_three_twentieths : (1 / 2 : ℝ) < Real.log (33 / 20) := by
  have hexp : Real.exp 1 < (33 / 20 : ℝ) ^ 2 := by linarith [Real.exp_one_lt_d9]
  have hlog := Real.log_lt_log (Real.exp_pos 1) hexp
  rw [Real.log_exp, Real.log_pow] at hlog; norm_num at hlog; linarith

private lemma thirty_three_twentieths_le_slope {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) :
    (33 / 20 : ℝ) ≤ (19 / 125 - Real.log τ) / (1 - τ) := by
  have hln := Real.log_le_sub_one_of_pos (by positivity : 0 < (33 / 20 : ℝ) * τ)
  rw [Real.log_mul (by norm_num) hτ₀.ne'] at hln
  rw [le_div_iff₀ (sub_pos.mpr hτ₁)]; linarith [half_lt_log_thirty_three_twentieths]

private noncomputable def padeGap (x : ℝ) : ℝ :=
  x * (6 + x) / (6 + 4 * x) - Real.log (1 + x)

private lemma hasDerivAt_padeGap {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt padeGap (4 * x ^ 3 / ((6 + 4 * x) ^ 2 * (1 + x))) x := by
  have hden1 : 6 + 4 * x ≠ 0 := by linarith
  have hden2 : 1 + x ≠ 0 := by linarith
  have hnum := (hasDerivAt_id' x).mul ((hasDerivAt_const x (6 : ℝ)).add (hasDerivAt_id' x))
  have hden' := (hasDerivAt_const x (6 : ℝ)).add ((hasDerivAt_id' x).const_mul 4)
  have hlog := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x)).log hden2
  convert (hnum.div hden' hden1).sub hlog using 1
  · ext z; rfl
  · dsimp only [Pi.add_apply, Pi.mul_apply]; field_simp [hden1, hden2]; ring

private lemma log_one_add_le_pade {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x * (6 + x) / (6 + 4 * x) := by
  have hcont : ContinuousOn padeGap (Set.Ici 0) := fun z hz ↦
    (hasDerivAt_padeGap hz).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ padeGap (interior (Set.Ici 0)) := fun z hz ↦
    (hasDerivAt_padeGap (interior_subset hz)).differentiableAt.differentiableWithinAt
  have hderiv : ∀ z ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv padeGap z := fun z hz ↦ by
    rw [(hasDerivAt_padeGap (interior_subset hz)).deriv]
    have : 0 ≤ z := interior_subset hz; positivity
  have h0 : (0 : ℝ) ≤ padeGap x := by
    simpa [padeGap] using
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff hderiv (le_rfl : (0 : ℝ) ∈ _) hx hx
  dsimp only [padeGap] at h0; linarith

private lemma lagrangian_bound_case_one {y c : ℝ} (hy : 0 ≤ y) (hc : (33 / 20 : ℝ) ≤ c) :
    Real.log (1 + y) + c * (y / (1 + y) - y) ≤ 19 / 125 := by
  have h1y : 0 < 1 + y := by linarith
  have h3y : 0 < 2 * y + 3 := by linarith
  have hdiff_eq : y / (1 + y) - y = -y ^ 2 / (1 + y) := by field_simp [h1y.ne']; ring
  have hdiff_nonpos : y / (1 + y) - y ≤ 0 := by
    rw [hdiff_eq]; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg y)) h1y.le
  have hcmul := mul_le_mul_of_nonpos_right hc hdiff_nonpos
  have hpade := log_one_add_le_pade hy
  have hrat : 19 / 125 - (y * (6 + y) / (6 + 4 * y) + (33 / 20 : ℝ) * (-y ^ 2 / (1 + y))) =
      (1400 * y ^ 3 + 877 * y ^ 2 - 1120 * y + 228) / (500 * (y + 1) * (2 * y + 3)) := by
    rw [show 6 + 4 * y = 2 * (2 * y + 3) by ring]; field_simp [h1y.ne', h3y.ne']; ring
  have hnum_pos : 0 < 1400 * y ^ 3 + 877 * y ^ 2 - 1120 * y + 228 := by
    rw [show 1400 * y ^ 3 + 877 * y ^ 2 - 1120 * y + 228 =
      1400 * y * (y - 2 / 5) ^ 2 + ((1997 * y - 672) ^ 2 + 3732) / 1997 by ring]; positivity
  have hgap_pos : 0 < (1400 * y ^ 3 + 877 * y ^ 2 - 1120 * y + 228) /
      (500 * (y + 1) * (2 * y + 3)) := by positivity
  rw [hdiff_eq] at hcmul ⊢; linarith

private noncomputable def invLogAux (u : ℝ) : ℝ := (1 + u) * Real.log (1 + u) / u

private lemma hasDerivAt_invLogAux {u : ℝ} (hu : 0 < u) :
    HasDerivAt invLogAux ((u - Real.log (1 + u)) / u ^ 2) u := by
  have h1u : 1 + u ≠ 0 := by linarith
  have h1 := (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id' u)
  convert (h1.mul (h1.log h1u)).div (hasDerivAt_id' u) hu.ne' using 1
  · ext z; rfl
  · dsimp only [Pi.add_apply, Pi.mul_apply]; field_simp [hu.ne', h1u]; ring

private lemma monotoneOn_invLogAux : MonotoneOn invLogAux (Set.Ioi 0) := by
  have hcont : ContinuousOn invLogAux (Set.Ioi 0) := fun u hu ↦
    (hasDerivAt_invLogAux hu).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ invLogAux (interior (Set.Ioi 0)) := by
    rw [interior_Ioi]
    exact fun u hu ↦ (hasDerivAt_invLogAux hu).differentiableAt.differentiableWithinAt
  have hderiv : ∀ u ∈ interior (Set.Ioi (0 : ℝ)), 0 ≤ deriv invLogAux u := by
    rw [interior_Ioi]; intro u hu; have hu0 : 0 < u := hu
    rw [(hasDerivAt_invLogAux hu0).deriv]
    exact div_nonneg (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)])
      (sq_nonneg u)
  exact monotoneOn_of_deriv_nonneg (convex_Ioi 0) hcont hdiff hderiv

private lemma lagrangian_rewrite_above {τ y : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hy : 0 < y) :
    let c := (19 / 125 - Real.log τ) / (1 - τ)
    Real.log (1 + y) - Real.log (y / τ) + c * (y / (1 + y) - τ) =
      19 / 125 + Real.log (1 + 1 / y) - c / (1 + y) := by
  intro c
  have h1y : 0 < 1 + y := by linarith
  have h1my : 1 - τ ≠ 0 := (sub_pos.mpr hτ₁).ne'
  have h1inv : 0 < 1 + 1 / y := by positivity
  have hlog_eq : Real.log (1 + y) - Real.log (y / τ) = Real.log (1 + 1 / y) + Real.log τ := by
    have hprod : (1 + 1 / y) * τ = (1 + y) / (y / τ) := by field_simp [hy.ne', hτ₀.ne']; ring
    rw [← Real.log_div h1y.ne' (div_pos hy hτ₀).ne', ← hprod, Real.log_mul h1inv.ne' hτ₀.ne']
  have hlin_eq : c * (y / (1 + y) - τ) = (19 / 125 - Real.log τ) - c / (1 + y) := by
    have hsub : y / (1 + y) - τ = (1 - τ) - 1 / (1 + y) := by field_simp [h1y.ne']; ring
    rw [hsub, mul_sub, div_mul_cancel₀ _ h1my, mul_one_div]
  linarith

private lemma lagrangian_bound_case_two {τ y : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hτy : τ ≤ y) :
    let c := (19 / 125 - Real.log τ) / (1 - τ)
    Real.log (1 + y) - Real.log (y / τ) + c * (y / (1 + y) - τ) ≤ 19 / 125 := by
  intro c
  have hy : 0 < y := lt_of_lt_of_le hτ₀ hτy
  have hcase1_tau := lagrangian_bound_case_one hτ₀.le (thirty_three_twentieths_le_slope hτ₀ hτ₁)
  have hrew_tau := lagrangian_rewrite_above hτ₀ hτ₁ hτ₀
  rw [div_self hτ₀.ne', Real.log_one, sub_zero] at hrew_tau
  have htau_le_c : (1 + τ) * Real.log (1 + 1 / τ) ≤ c := by
    rw [mul_comm, ← le_div_iff₀ (by linarith : 0 < 1 + τ)]; linarith
  have hmono_step := monotoneOn_invLogAux (one_div_pos.mpr hy) (one_div_pos.mpr hτ₀)
    (one_div_le_one_div_of_le hτ₀ hτy)
  have h_eval : ∀ {z : ℝ}, 0 < z → invLogAux (1 / z) = (1 + z) * Real.log (1 + 1 / z) := by
    intro z hz; dsimp only [invLogAux]; field_simp [hz.ne']; ring
  rw [h_eval hy, h_eval hτ₀] at hmono_step
  have hy_le_c : Real.log (1 + 1 / y) ≤ c / (1 + y) := by
    rw [le_div_iff₀ (by linarith : 0 < 1 + y), mul_comm]; exact hmono_step.trans htau_le_c
  linarith [lagrangian_rewrite_above hτ₀ hτ₁ hy]

/-! ### Section 2: Universal Analytic Rate-Gap Bound and Claim D.4 -/

/-- Universal analytic upper bound on the rate-distortion gap: for every spectrum
$\lambda \in \mathbb{R}_+^n$ and every active distortion level
$0 < D < \frac{1}{n} \sum_{i=1}^n \lambda_i$,
$$\mathbf{R}_{\mathrm{rc}}(\lambda, D) - \mathbf{R}_{\mathrm{wf}}(\lambda, D)
  \le \frac{19}{250 \ln 2}\,.$$ -/
theorem rateGap_le_sharp_const {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i : Fin n, 0 ≤ lam i)
    {D : ℝ} (hD₀ : 0 < D) (hD₁ : D < (1 / (n : ℝ)) * ∑ i : Fin n, lam i) :
    rateGap lam D ≤ 19 / (250 * Real.log 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hD₁; linarith
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set T : ℝ := rcParamOfDistortion lam D
  set t : ℝ := wfLevelOfDistortion lam D
  have hT_pos : 0 < T := rcParamOfDistortion_pos hn hlam hD₀ hD₁
  have ht_pos : 0 < t := wfLevelOfDistortion_pos hn hlam hD₀ hD₁
  have hrcD : rcDistortionParam lam T = D := rcDistortionParam_rcParamOfDistortion hn hlam hD₀ hD₁
  have hwfD : wfDistortionParam lam t = D := wfDistortionParam_wfLevelOfDistortion hn hlam hD₀ hD₁
  set x : Fin n → ℝ := fun i ↦ lam i * T
  set τ : ℝ := t * T
  have hx_nn : ∀ i : Fin n, 0 ≤ x i := fun i ↦ mul_nonneg (hlam i) hT_pos.le
  have hτ_pos : 0 < τ := mul_pos ht_pos hT_pos
  have hsum_x : ∑ i : Fin n, x i / (1 + x i) = (n : ℝ) * D * T := by
    rw [rcDistortionParam_apply] at hrcD
    have h1 : ∑ i : Fin n, x i / (1 + x i) = T * ∑ i : Fin n, lam i / (1 + lam i * T) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [x]; ring
    rw [h1, ← hrcD]; field_simp [hn_ne]
  have hsum_min : ∑ i : Fin n, min (x i) τ = (n : ℝ) * D * T := by
    rw [wfDistortionParam_apply] at hwfD
    have hmin_T : ∀ i : Fin n, min (x i) τ = min (lam i) t * T := fun i ↦
      (min_mul_of_nonneg (lam i) t hT_pos.le).symm
    simp_rw [hmin_T, ← Finset.sum_mul, ← hwfD]; field_simp [hn_ne]
  have hsum_eq : ∑ i : Fin n, x i / (1 + x i) = ∑ i : Fin n, min (x i) τ :=
    hsum_x.trans hsum_min.symm
  have hex_x_pos : ∃ i₀ : Fin n, 0 < x i₀ := by
    by_contra! hall0
    have hzero : ∀ i : Fin n, x i = 0 := fun i ↦ le_antisymm (hall0 i) (hx_nn i)
    linarith [show ∑ i : Fin n, x i / (1 + x i) = 0 by simp [hzero],
      show 0 < (n : ℝ) * D * T by positivity]
  have hτ_lt_one : τ < 1 := by
    by_contra! hτ_ge; rcases hex_x_pos with ⟨i₀, hi₀⟩
    have hlt_sum : ∑ i : Fin n, x i / (1 + x i) < ∑ i : Fin n, min (x i) τ := by
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · rcases eq_or_lt_of_le (hx_nn i) with h0 | hpos
        · simp [← h0, hτ_pos.le]
        · exact le_min (div_le_self hpos.le (by linarith))
            (((div_le_one (by linarith)).mpr (by linarith)).trans hτ_ge)
      · exact lt_min (div_lt_self hi₀ (by linarith))
          (lt_of_lt_of_le ((div_lt_one (by linarith)).mpr (by linarith)) hτ_ge)
    linarith
  set c : ℝ := (19 / 125 - Real.log τ) / (1 - τ)
  have hc : (33 / 20 : ℝ) ≤ c := thirty_three_twentieths_le_slope hτ_pos hτ_lt_one
  have hpt : ∀ i : Fin n,
      Real.log (1 + x i) - max 0 (Real.log (x i / τ)) + c * (x i / (1 + x i) - min (x i) τ) ≤
        19 / 125 := fun i ↦ by
    rcases le_total (x i) τ with hle | hge
    · rw [min_eq_left hle, max_eq_left (Real.log_nonpos (div_nonneg (hx_nn i) hτ_pos.le)
        ((div_le_one hτ_pos).mpr hle)), sub_zero]
      exact lagrangian_bound_case_one (hx_nn i) hc
    · rw [min_eq_right hge, max_eq_right (Real.log_nonneg ((one_le_div hτ_pos).mpr hge))]
      exact lagrangian_bound_case_two hτ_pos hτ_lt_one hge
  have hsum_pt : ∑ i : Fin n, (Real.log (1 + x i) - max 0 (Real.log (x i / τ))) ≤
      (19 / 125 : ℝ) * (n : ℝ) := by
    have hzero_sum : ∑ i : Fin n, (x i / (1 + x i) - min (x i) τ) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hpt i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hzero_sum, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgap_eq : rateGap lam D = (1 / (2 * (n : ℝ) * Real.log 2)) *
      ∑ i : Fin n, (Real.log (1 + x i) - max 0 (Real.log (x i / τ))) := by
    rw [rateGap_apply, rcRate_def, wfRate_def, rcRateParam_apply, wfRateParam_apply]
    change (1 / (2 * (n : ℝ))) * ∑ i : Fin n, Real.logb 2 (1 + lam i * T) -
        (1 / (2 * (n : ℝ))) * ∑ i : Fin n, max 0 (Real.logb 2 (lam i / t)) = _
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin n, Real.logb 2 (1 + lam i * T) - max 0 (Real.logb 2 (lam i / t)) =
        (Real.log (1 + x i) - max 0 (Real.log (x i / τ))) / Real.log 2 := fun i ↦ by
      have hratio : lam i / t = x i / τ := (mul_div_mul_right (lam i) t hT_pos.ne').symm
      have hmax_div : max 0 (Real.log (x i / τ) / Real.log 2) =
          max 0 (Real.log (x i / τ)) / Real.log 2 := by
        rcases le_total 0 (Real.log (x i / τ)) with hnn | hnp
        · rw [max_eq_right (div_nonneg hnn hlog2_pos.le), max_eq_right hnn]
        · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hnp hlog2_pos.le),
            max_eq_left hnp, zero_div]
      rw [hratio, Real.logb, Real.logb, hmax_div, sub_div]
    simp_rw [hterm, ← Finset.sum_div]; field_simp [hn_ne, hlog2_pos.ne']
  rw [hgap_eq]
  refine (mul_le_mul_of_nonneg_left hsum_pt (by positivity)).trans_eq ?_
  field_simp [hn_ne, hlog2_pos.ne']; ring

/-- Analytic upper bound `rateGap lam D ≤ 19 / (250 * Real.log 2)` for every normalized spectrum
($\mathrm{tr}(\Lambda) = n$) and distortion $D \in (0, 1)$, across all $n \in \mathbb{N}$. -/
theorem rateGap_le_sharp_const_of_normalized {n : ℕ} {lam : Fin n → ℝ}
    (hlam : IsNormalizedSpectrum lam) {D : ℝ} (hD : D ∈ Set.Ioo (0 : ℝ) 1) :
    rateGap lam D ≤ 19 / (250 * Real.log 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hrc0 : rcRate lam D = 0 := by rw [rcRate_def, rcRateParam_apply]; simp
    linarith [rateGap_apply lam D, wfRate_nonneg lam D, sharp_const_pos]
  · exact rateGap_le_sharp_const ((isNormalizedSpectrum_iff lam).mp hlam).1 hD.1
      (by rw [hlam.mean_eq_one hn]; exact hD.2)

/-! ### Section 3: Theorem 2 and Non-Vacuity -/

/-- **Theorem 2** (`\label{thm:worst_case}`, `intro.tex`, lines 287–291;
`worst_case_gap_analytic.tex`, lines 21–34): for every $n \in \mathbb{N}$, all distortions
$D^\star \in (0, 1)$, and all normalized spectra $\lambda \in \mathbb{R}_+^n$ with
$\sum_{i=1}^n \lambda_i = n$, the worst-case rate gap satisfies `rateGap lam Dstar ≤ 11 / 100`
pointwise and in fixed-$D^\star$, joint, and iterated double suprema. -/
theorem worst_case_rateGap_le_Ioo {n : ℕ} :
    (∀ Dstar ∈ Set.Ioo (0 : ℝ) 1, ∀ lam : Fin n → ℝ, IsNormalizedSpectrum lam →
      rateGap lam Dstar ≤ 11 / 100) ∧
    (∀ Dstar ∈ Set.Ioo (0 : ℝ) 1,
      sSup {r : ℝ | ∃ lam : Fin n → ℝ, IsNormalizedSpectrum lam ∧ r = rateGap lam Dstar} ≤
        11 / 100) ∧
    sSup {r : ℝ | ∃ Dstar ∈ Set.Ioo (0 : ℝ) 1, ∃ lam : Fin n → ℝ,
      IsNormalizedSpectrum lam ∧ r = rateGap lam Dstar} ≤ 11 / 100 ∧
    sSup {r : ℝ | ∃ Dstar ∈ Set.Ioo (0 : ℝ) 1,
      r = sSup {v : ℝ | ∃ lam : Fin n → ℝ,
        IsNormalizedSpectrum lam ∧ v = rateGap lam Dstar}} ≤ 11 / 100 := by
  have hpt : ∀ Dstar ∈ Set.Ioo (0 : ℝ) 1, ∀ lam : Fin n → ℝ, IsNormalizedSpectrum lam →
      rateGap lam Dstar ≤ 11 / 100 := fun Dstar hDstar lam hlam ↦
    (rateGap_le_sharp_const_of_normalized hlam hDstar).trans sharp_const_lt_eleven_hundredths.le
  have hfix : ∀ Dstar ∈ Set.Ioo (0 : ℝ) 1,
      sSup {r : ℝ | ∃ lam : Fin n → ℝ, IsNormalizedSpectrum lam ∧ r = rateGap lam Dstar} ≤
        11 / 100 := fun Dstar hDstar ↦
    csSup_le ⟨rateGap (fun _ ↦ 1) Dstar, fun _ ↦ 1, isNormalizedSpectrum_const_one n, rfl⟩
      fun r ⟨lam, hlam, hr⟩ ↦ hr ▸ hpt Dstar hDstar lam hlam
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨hpt, hfix,
    csSup_le ⟨rateGap (fun _ ↦ 1) (1 / 2), 1 / 2, h12, fun _ ↦ 1,
      isNormalizedSpectrum_const_one n, rfl⟩
      (fun r ⟨Dstar, hDstar, lam, hlam, hr⟩ ↦ hr ▸ hpt Dstar hDstar lam hlam),
    csSup_le ⟨_, 1 / 2, h12, rfl⟩ fun r ⟨Dstar, hDstar, hr⟩ ↦ hr ▸ hfix Dstar hDstar⟩

/-- **Theorem 2** (unfolded nonnegative-orthant normalized-trace form,
`intro.tex`, lines 287–291; `worst_case_gap_analytic.tex`, lines 29–34): for every
$n \in \mathbb{N}$, across all $D^\star \in (0, 1)$ and $\lambda \in \mathbb{R}_+^n$ with
$\sum_{i=1}^n \lambda_i = n$,
$\mathbf{R}_{\mathrm{rc}}(\lambda, D^\star) - \mathbf{R}_{\mathrm{wf}}(\lambda, D^\star) \le 0.11$
pointwise and in joint and iterated double suprema. -/
theorem worst_case_rateGap_le_nonneg_orthant_Ioo {n : ℕ} :
    (∀ Dstar ∈ Set.Ioo (0 : ℝ) 1, ∀ lam : Fin n → ℝ, (∀ i : Fin n, 0 ≤ lam i) →
      ∑ i : Fin n, lam i = (n : ℝ) → rcRate lam Dstar - wfRate lam Dstar ≤ 11 / 100) ∧
    sSup {r : ℝ | ∃ Dstar ∈ Set.Ioo (0 : ℝ) 1, ∃ lam : Fin n → ℝ,
      (∀ i : Fin n, 0 ≤ lam i) ∧ ∑ i : Fin n, lam i = (n : ℝ) ∧
        r = rcRate lam Dstar - wfRate lam Dstar} ≤ 11 / 100 ∧
    sSup {r : ℝ | ∃ Dstar ∈ Set.Ioo (0 : ℝ) 1,
      r = sSup {v : ℝ | ∃ lam : Fin n → ℝ,
        (∀ i : Fin n, 0 ≤ lam i) ∧ ∑ i : Fin n, lam i = (n : ℝ) ∧
          v = rcRate lam Dstar - wfRate lam Dstar}} ≤ 11 / 100 := by
  have hpt : ∀ Dstar ∈ Set.Ioo (0 : ℝ) 1, ∀ lam : Fin n → ℝ, (∀ i : Fin n, 0 ≤ lam i) →
      ∑ i : Fin n, lam i = (n : ℝ) → rcRate lam Dstar - wfRate lam Dstar ≤ 11 / 100 :=
    fun Dstar hDstar lam hnn hsum ↦ by
      rw [← rateGap_apply]
      exact (rateGap_le_sharp_const_of_normalized ((isNormalizedSpectrum_iff lam).mpr ⟨hnn, hsum⟩)
        hDstar).trans sharp_const_lt_eleven_hundredths.le
  have h1 := (isNormalizedSpectrum_iff (fun _ : Fin n ↦ (1 : ℝ))).mp
    (isNormalizedSpectrum_const_one n)
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨hpt,
    csSup_le ⟨_, 1 / 2, h12, fun _ ↦ 1, h1.1, h1.2, rfl⟩
      (fun r ⟨Dstar, hDstar, lam, hnn, hsum, hr⟩ ↦ hr ▸ hpt Dstar hDstar lam hnn hsum),
    csSup_le ⟨_, 1 / 2, h12, rfl⟩ fun r ⟨Dstar, hDstar, hr⟩ ↦ hr ▸
      csSup_le ⟨_, fun _ ↦ 1, h1.1, h1.2, rfl⟩
        fun v ⟨lam, hnn, hsum, hv⟩ ↦ hv ▸ hpt Dstar hDstar lam hnn hsum⟩

/-- Concrete non-vacuity witness for Theorem 2: on `Fin 2`, $\lambda = (3/2, 1/2)$ and
$D^\star = 1/2 \in (0, 1)$ satisfy `IsNormalizedSpectrum lam` and exhibit a strictly positive
universal quantization rate gap strictly below $0.11$ bits per entry. -/
theorem exists_pos_rateGap_lt_eleven_hundredths :
    ∃ (lam : Fin 2 → ℝ) (Dstar : ℝ),
      Dstar ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsNormalizedSpectrum lam ∧
      0 < rateGap lam Dstar ∧
      rateGap lam Dstar < 11 / 100 := by
  set lam : Fin 2 → ℝ := ![3 / 2, 1 / 2]
  set Dstar : ℝ := 1 / 2
  have hDstar_mem : Dstar ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp only [Dstar]; constructor <;> norm_num
  have hlam_nn : ∀ i : Fin 2, 0 ≤ lam i :=
    Fin.forall_fin_two.mpr ⟨by simp [lam]; norm_num, by simp [lam]⟩
  have hlam_sum : ∑ i : Fin 2, lam i = (2 : ℝ) := by rw [Fin.sum_univ_two]; simp [lam]; norm_num
  have hnorm : IsNormalizedSpectrum lam := (isNormalizedSpectrum_iff lam).mpr ⟨hlam_nn, hlam_sum⟩
  have hD₀ : 0 < Dstar := by norm_num [Dstar]
  have hD₁ : Dstar < (1 / (2 : ℝ)) * ∑ i : Fin 2, lam i := by rw [hlam_sum]; norm_num [Dstar]
  have ht_eq : wfLevelOfDistortion lam Dstar = 1 / 2 := by
    refine wfLevelOfDistortion_eq_of_wfDistortionParam_eq (by decide) hlam_nn hD₀ hD₁
      (by norm_num) ?_
    rw [wfDistortionParam_apply, Fin.sum_univ_two]; simp [lam, Dstar]; norm_num
  set T₀ : ℝ := (√13 - 1) / 3
  have hsqrt13_gt3 : (3 : ℝ) < √13 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hT₀_pos : 0 < T₀ := by dsimp only [T₀]; linarith
  have hquad : 3 * T₀ ^ 2 + 2 * T₀ = 4 := by
    have hsq13 : √13 ^ 2 = (13 : ℝ) := Real.sq_sqrt (by norm_num)
    calc 3 * ((√13 - 1) / 3) ^ 2 + 2 * ((√13 - 1) / 3)
        = (√13 ^ 2 + 1) / 3 - 2 / 3 := by ring
      _ = 4 := by rw [hsq13]; norm_num
  have hT_eq : rcParamOfDistortion lam Dstar = T₀ := by
    refine rcParamOfDistortion_eq_of_rcDistortionParam_eq (by decide) hlam_nn hD₀ hD₁ hT₀_pos ?_
    rw [rcDistortionParam_apply, Fin.sum_univ_two]
    simp only [lam, Dstar, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
    field_simp [(by linarith : 1 + (3 / 2 : ℝ) * T₀ ≠ 0), (by linarith : 1 + (1 / 2 : ℝ) * T₀ ≠ 0)]
    linarith [hquad]
  have hwf_val : wfRate lam Dstar = (1 / 4 : ℝ) * Real.logb 2 3 := by
    rw [wfRate_def, ht_eq, wfRateParam_apply, Fin.sum_univ_two]
    simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
    have hlog3_nn : 0 ≤ Real.logb 2 3 :=
      div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos (by norm_num)).le
    rw [show (3 / 2 : ℝ) / (1 / 2) = 3 by norm_num, show (1 / 2 : ℝ) / (1 / 2) = 1 by norm_num,
      Real.logb_one, max_self, add_zero, max_eq_right hlog3_nn]; ring
  have hrc_val : rcRate lam Dstar =
      (1 / 4 : ℝ) * Real.logb 2 ((1 + (3 / 2 : ℝ) * T₀) * (1 + (1 / 2 : ℝ) * T₀)) := by
    rw [rcRate_def, hT_eq, rcRateParam_apply, Fin.sum_univ_two]
    simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
    rw [Real.logb, Real.logb, Real.logb, ← add_div,
      Real.log_mul (by linarith : 0 < 1 + (3 / 2 : ℝ) * T₀).ne'
        (by linarith : 0 < 1 + (1 / 2 : ℝ) * T₀).ne']; ring
  have hprod_gt3 : (3 : ℝ) < (1 + (3 / 2 : ℝ) * T₀) * (1 + (1 / 2 : ℝ) * T₀) := by
    have hexp : (1 + (3 / 2 : ℝ) * T₀) * (1 + (1 / 2 : ℝ) * T₀) =
        1 + (3 * T₀ ^ 2 + 2 * T₀) / 4 + (3 / 2 : ℝ) * T₀ := by ring
    rw [hexp, hquad]; dsimp only [T₀] at *; linarith
  have hgap_pos : 0 < rateGap lam Dstar := by
    rw [rateGap_apply, hrc_val, hwf_val, ← mul_sub]
    have hlt : Real.logb 2 3 < Real.logb 2 ((1 + (3 / 2 : ℝ) * T₀) * (1 + (1 / 2 : ℝ) * T₀)) :=
      div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) hprod_gt3) (Real.log_pos (by norm_num))
    linarith
  have hgap_lt : rateGap lam Dstar < 11 / 100 :=
    (rateGap_le_sharp_const_of_normalized hnorm ⟨by norm_num [Dstar], by norm_num [Dstar]⟩).trans_lt
      sharp_const_lt_eleven_hundredths
  exact ⟨lam, Dstar, hDstar_mem, hnorm, hgap_pos, hgap_lt⟩

end Papers.arxiv_2602_05790
