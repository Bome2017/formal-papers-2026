module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Pedon, "Analytical properties of
   $q$-metallic numbers", arXiv:2604.19898 (v2), https://arxiv.org/abs/2604.19898. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19898.SingularityAsymptotics
public import Papers.arxiv_2604_19898.SmallMetallicRoots

/-!
# Explicit Asymptotics for the `q`-Golden, `q`-Silver, and `q`-Bronze Numbers

This module formalizes Theorem 5.2(2)–(4) (`\label{thm-asymp}`, `\eqref{asymp-gold}`,
`\eqref{asymp-silver}`, `\eqref{asymp-bronze}`) and Introduction item D of
Emmanuel Pedon, *Analytical properties of `q`-metallic numbers* (`arXiv:2604.19898v2`). All
results are proved under standard Lean axioms from the generic singularity asymptotics in
`SingularityAsymptotics` and the dominant-root determinations in `SmallMetallicRoots`.

## Main results

* `Papers.arxiv_2604_19898.qMetallicGamma_one_q1Gold`,
  `Papers.arxiv_2604_19898.qMetallicCoeff_one_asymptotic`,
  `Papers.arxiv_2604_19898.qMetallicCoeff_one_asymptotic_golden`:
  Theorem 5.2(2) (`\eqref{asymp-gold}`) for the `q`-golden ratio (`n = 1`).
* `Papers.arxiv_2604_19898.rnaCount_asymptotic_bigO`,
  `Papers.arxiv_2604_19898.rnaCount_isEquivalent`:
  Introduction item D, asymptotic formula for the generalized Catalan / RNA
  secondary structure counts `rnaCount`.
* `Papers.arxiv_2604_19898.qMetallicGamma_two_q2Silver`,
  `Papers.arxiv_2604_19898.qMetallicCoeff_two_asymptotic`,
  `Papers.arxiv_2604_19898.qMetallicCoeff_two_asymptotic_real`:
  Theorem 5.2(3) (`\eqref{asymp-silver}`) for the `q`-silver ratio (`n = 2`).
* `Papers.arxiv_2604_19898.qMetallicCoeff_three_asymptotic`,
  `Papers.arxiv_2604_19898.qMetallicCoeff_three_asymptotic_real`:
  Theorem 5.2(4) (`\eqref{asymp-bronze}`) for the `q`-bronze ratio (`n = 3`).

## Source correspondence

* `q-metallic_AX_2026-09-24.tex` (`arXiv:2604.19898v2`):
  - Introduction item D (`\label{prop-asy}`, L372–375): `rnaCount_asymptotic_bigO`,
    `rnaCount_isEquivalent`.
  - Theorem 5.2(2)–(4) (`\label{thm-asymp}`, `\eqref{asymp-gold}`, `\eqref{asymp-silver}`,
    `\eqref{asymp-bronze}`, L1245–1266): `qMetallicGamma_one_q1Gold`,
    `qMetallicCoeff_one_asymptotic`, `qMetallicCoeff_one_asymptotic_golden`,
    `qMetallicGamma_two_q2Silver`, `qMetallicCoeff_two_asymptotic_real`,
    `qMetallicCoeff_two_asymptotic`, `qMetallicCoeff_three_asymptotic_real`,
    `qMetallicCoeff_three_asymptotic`.
-/

public section

namespace Papers.arxiv_2604_19898

open Asymptotics Filter Topology

/-! ### Auxiliary lemmas on complex square roots and conjugate-pair asymptotics -/

private theorem cpow_half_sq_eq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul]
    have h2 : ((2 : ℕ) : ℂ) * (Complex.log z * (1 / 2 : ℂ)) = Complex.log z := by push_cast; ring
    rw [h2, Complex.exp_log hz]

private theorem cpow_half_re_pos_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    0 < (w ^ (1 / 2 : ℂ)).re := by
  have hne : w ≠ 0 := fun h ↦ by simp [h] at hw
  have harg : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  rw [Complex.cpow_def_of_ne_zero hne, Complex.exp_re]
  have him : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
    simp [Complex.log_im]; ring
  rw [him]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  rw [abs_lt] at harg
  constructor <;> linarith

private theorem cpow_half_sector {w : ℂ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hre : 0 < w.re) (him : |w.im| ≤ 2 * α / (1 - α ^ 2) * w.re) :
    0 < (w ^ (1 / 2 : ℂ)).re ∧ |(w ^ (1 / 2 : ℂ)).im| ≤ α * (w ^ (1 / 2 : ℂ)).re := by
  set u : ℝ := (w ^ (1 / 2 : ℂ)).re
  set v : ℝ := (w ^ (1 / 2 : ℂ)).im
  have hu : 0 < u := cpow_half_re_pos_of_re_pos hre
  have hsq := cpow_half_sq_eq w
  have hwre : w.re = u ^ 2 - v ^ 2 := by
    have := congr_arg Complex.re hsq; simp [sq] at this; linarith
  have hwim : w.im = 2 * u * v := by
    have := congr_arg Complex.im hsq; simp [sq] at this; linarith
  have h1 : 0 < 1 - α ^ 2 := by nlinarith
  have habs : |w.im| = 2 * u * |v| := by
    rw [hwim, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hu]
  have hle : (1 - α ^ 2) * (2 * u * |v|) ≤ 2 * α * (u ^ 2 - v ^ 2) := by
    rw [← habs, ← hwre]
    have := mul_le_mul_of_nonneg_left him h1.le
    have hmul : (1 - α ^ 2) * (2 * α / (1 - α ^ 2) * w.re) = 2 * α * w.re := by
      field_simp [h1.ne']
    linarith
  have hfac : 0 ≤ (α * u - |v|) * (u + α * |v|) := by
    have hsqv : |v| ^ 2 = v ^ 2 := sq_abs v
    nlinarith
  have hpos : 0 < u + α * |v| := by nlinarith [abs_nonneg v]
  exact ⟨hu, by nlinarith⟩

private theorem cpow_half_div_two {w : ℂ} (hw : 0 < w.re) :
    (w / 2 : ℂ) ^ (1 / 2 : ℂ) = w ^ (1 / 2 : ℂ) / (Real.sqrt 2 : ℂ) := by
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs2_pos.ne'
  have hs2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq : ((w / 2 : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = (w ^ (1 / 2 : ℂ) / (Real.sqrt 2 : ℂ)) ^ 2 := by
    rw [cpow_half_sq_eq, div_pow, cpow_half_sq_eq, hs2_sq]
  rcases mul_eq_zero.mp (by linear_combination hsq :
      ((w / 2 : ℂ) ^ (1 / 2 : ℂ) - w ^ (1 / 2 : ℂ) / (Real.sqrt 2 : ℂ)) *
        ((w / 2 : ℂ) ^ (1 / 2 : ℂ) + w ^ (1 / 2 : ℂ) / (Real.sqrt 2 : ℂ)) = 0) with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have hw2 : 0 < (w / 2 : ℂ).re := by simp; linarith
    have h1 : 0 < ((w / 2 : ℂ) ^ (1 / 2 : ℂ)).re := cpow_half_re_pos_of_re_pos hw2
    have h2 : 0 < (w ^ (1 / 2 : ℂ) / (Real.sqrt 2 : ℂ)).re := by
      rw [Complex.div_ofReal_re]
      exact div_pos (cpow_half_re_pos_of_re_pos hw) hs2_pos
    have hre := congr_arg Complex.re h
    simp only [Complex.add_re, Complex.zero_re] at hre
    linarith

private theorem ofReal_nat_cpow (l : ℕ) (s : ℝ) :
    (((l : ℝ) ^ s : ℝ) : ℂ) = (l : ℂ) ^ (s : ℂ) := by
  rw [Complex.ofReal_cpow (Nat.cast_nonneg l), Complex.ofReal_natCast]

private theorem qMetallicCoeff_asymptotic_conj_pair {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ}
    (hdom : dominantRoots n = {ζ, starRingEnd ℂ ζ}) (hne : ζ ≠ starRingEnd ℂ ζ)
    (hrad : qMetallicRadius n = ‖ζ‖) :
    (fun l : ℕ ↦ (qMetallicCoeff n l : ℝ) -
      (-1 / Real.sqrt Real.pi) *
        ((qMetallicGamma n ζ * ζ ^ (-(l : ℤ))).re) *
        (l : ℝ) ^ (-(3 / 2 : ℝ))) =O[atTop]
    (fun l : ℕ ↦ ‖ζ‖⁻¹ ^ l * (l : ℝ) ^ (-(5 / 2 : ℝ))) := by
  have hgen := qMetallicCoeff_asymptotic_generic hn
  have hζ_mem : ζ ∈ dominantRoots n := by rw [hdom]; simp
  have hconj := qMetallicGamma_conj hn hζ_mem
  have hrew : (fun l : ℕ ↦ (((qMetallicCoeff n l : ℝ) -
        (-1 / Real.sqrt Real.pi) *
          ((qMetallicGamma n ζ * ζ ^ (-(l : ℤ))).re) *
          (l : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) =ᶠ[atTop]
      (fun l : ℕ ↦ (qMetallicCoeff n l : ℂ) -
        ∑ η ∈ dominantRoots n,
          (-(qMetallicGamma n η) / (2 * Real.sqrt Real.pi : ℂ)) *
            η⁻¹ ^ l * (l : ℂ) ^ (-(3 / 2 : ℂ))) := by
    refine Filter.Eventually.of_forall fun l ↦ ?_
    dsimp only
    rw [hdom, Finset.sum_pair hne, hconj]
    have hcp : (((l : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) = (l : ℂ) ^ (-(3 / 2 : ℂ)) := by
      simpa using ofReal_nat_cpow l (-(3 / 2 : ℝ))
    have hz1 : ζ⁻¹ ^ l = ζ ^ (-(l : ℤ)) := by rw [zpow_neg, zpow_natCast, inv_pow]
    have hz2 : (starRingEnd ℂ ζ)⁻¹ ^ l = starRingEnd ℂ (ζ ^ (-(l : ℤ))) := by
      rw [← map_inv₀, ← map_pow, hz1]
    have hadd : qMetallicGamma n ζ * ζ ^ (-(l : ℤ)) +
        starRingEnd ℂ (qMetallicGamma n ζ) * starRingEnd ℂ (ζ ^ (-(l : ℤ))) =
        (2 * (qMetallicGamma n ζ * ζ ^ (-(l : ℤ))).re : ℂ) := by
      rw [← map_mul, Complex.add_conj]
      push_cast; ring
    rw [hz1, hz2, ← hcp]
    push_cast
    have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    calc (qMetallicCoeff n l : ℂ) -
          (-1 / (Real.sqrt Real.pi : ℂ)) *
            ((qMetallicGamma n ζ * ζ ^ (-(l : ℤ))).re : ℂ) *
            (((l : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)
        = (qMetallicCoeff n l : ℂ) -
          (-(1 / (2 * (Real.sqrt Real.pi : ℂ))) *
            (2 * ((qMetallicGamma n ζ * ζ ^ (-(l : ℤ))).re : ℂ)) *
            (((l : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) := by field_simp [hpi]
      _ = (qMetallicCoeff n l : ℂ) -
          (-(1 / (2 * (Real.sqrt Real.pi : ℂ))) *
            (qMetallicGamma n ζ * ζ ^ (-(l : ℤ)) +
              starRingEnd ℂ (qMetallicGamma n ζ) * starRingEnd ℂ (ζ ^ (-(l : ℤ)))) *
            (((l : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) := by rw [← hadd]
      _ = _ := by ring
  have hC : (fun l : ℕ ↦ (((qMetallicCoeff n l : ℝ) -
        (-1 / Real.sqrt Real.pi) *
          ((qMetallicGamma n ζ * ζ ^ (-(l : ℤ))).re) *
          (l : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) =O[atTop]
      (fun l : ℕ ↦ ‖ζ‖⁻¹ ^ l * (l : ℝ) ^ (-(5 / 2 : ℝ))) := by
    rw [← hrad]
    exact hgen.congr' hrew.symm EventuallyEq.rfl
  exact (hC.norm_left.congr_left fun l ↦ Complex.norm_real _).of_norm_left

private theorem norm_zpow_mul_cpow_neg_five_halves (ζ : ℂ) :
    (fun l : ℕ ↦ ‖ζ ^ (-(l : ℤ)) * (l : ℂ) ^ (-(5 / 2 : ℂ))‖) =ᶠ[atTop]
    (fun l : ℕ ↦ ‖ζ‖⁻¹ ^ l * (l : ℝ) ^ (-(5 / 2 : ℝ))) := by
  refine Filter.Eventually.of_forall fun l ↦ ?_
  dsimp only
  have hcp : (l : ℂ) ^ (-(5 / 2 : ℂ)) = (((l : ℝ) ^ (-(5 / 2 : ℝ)) : ℝ) : ℂ) := by
    simpa using (ofReal_nat_cpow l (-(5 / 2 : ℝ))).symm
  rw [norm_mul, norm_zpow, zpow_neg, zpow_natCast, inv_pow, hcp, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg l) _)]

/-! ### Case `n = 1`: `q`-golden ratio (`\eqref{asymp-gold}`) and RNA counts -/

/-- Exact value of the singular amplitude `γ_1 = -5^{1/4}` for the `q`-golden ratio (`n = 1`). -/
theorem qMetallicGamma_one_q1Gold :
    qMetallicGamma 1 q1Gold = -(((5 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
  have hmem : (q1Gold : ℂ) ∈ dominantRoots 1 := by rw [dominantRoots_one]; simp
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hq1_neg : q1Gold < 0 := by
    rw [q1Gold_def]; nlinarith [Real.sqrt_nonneg 5]
  have hq1_ne : (q1Gold : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq1_neg.ne
  have hderiv : deriv (evalQ 1) (q1Gold : ℂ) = (Real.sqrt 5 : ℂ) := by
    have hfn : evalQ 1 = fun z : ℂ ↦ 1 + 3 * z + z ^ 2 := funext fun z ↦ by
      rw [evalQ_def, qMetallicQ_one]
      simp [Polynomial.aeval_def]
    have hd : HasDerivAt (fun z : ℂ ↦ 1 + 3 * z + z ^ 2) (3 + 2 * (q1Gold : ℂ)) (q1Gold : ℂ) := by
      have h1 := ((hasDerivAt_const (q1Gold : ℂ) (1 : ℂ)).add
        ((hasDerivAt_id (q1Gold : ℂ)).const_mul 3)).add ((hasDerivAt_id (q1Gold : ℂ)).pow 2)
      convert h1 using 1
      · ext z; simp
      · simp
    rw [hfn, hd.deriv, q1Gold_def]
    push_cast; ring
  have hsq_g : (qMetallicGamma 1 q1Gold) ^ 2 = (Real.sqrt 5 : ℂ) := by
    have hsq := qMetallicGamma_sq (n := 1) le_rfl hmem
    rw [hderiv] at hsq
    have hq1_poly : 1 - (q1Gold : ℂ) + (q1Gold : ℂ) ^ 2 = -4 * (q1Gold : ℂ) := by
      have h5 : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by exact_mod_cast hsq5
      rw [q1Gold_def]; push_cast; linear_combination h5 / 4
    rw [hq1_poly] at hsq
    have h4 : (4 * (q1Gold : ℂ) ^ 2) * (qMetallicGamma 1 q1Gold) ^ 2 =
        (4 * (q1Gold : ℂ) ^ 2) * (Real.sqrt 5 : ℂ) := by linear_combination hsq
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hq1_ne)) h4
  have h54_sq : (((5 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ^ 2 = (Real.sqrt 5 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  -- Determine the sign via continuity along the real segment `[0, 1] ∋ t ↦ nonDomSqrt 1 (t *
  -- q1Gold)`.
  obtain ⟨R, hR_gt, _, hne⟩ := exists_radius_gt_qMetallicRadius_nonDomPoly_ne_zero (n := 1) le_rfl
  have hnorm_q1 : ‖(q1Gold : ℂ)‖ = qMetallicRadius 1 :=
    ((mem_dominantRoots_iff (n := 1) le_rfl).mp hmem).2
  have hseg_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((t * q1Gold : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg ht.1]
    have habs : |q1Gold| = qMetallicRadius 1 := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hnorm_q1
    calc t * |q1Gold| ≤ 1 * |q1Gold| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
      _ = qMetallicRadius 1 := by rw [one_mul, habs]
      _ < R := hR_gt
  have hseg_im : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (nonDomSqrt 1 ((t * q1Gold : ℝ) : ℂ)).im = 0 := by
    intro t ht
    have hc := nonDomSqrt_conj (n := 1) le_rfl hne (hseg_ball t ht)
    rw [Complex.conj_ofReal] at hc
    have him := congr_arg Complex.im hc
    simp only [Complex.conj_im] at him
    linarith
  have hseg_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (nonDomSqrt 1 ((t * q1Gold : ℝ) : ℂ)).re ≠ 0 := by
    intro t ht hre0
    have hz0 : nonDomSqrt 1 ((t * q1Gold : ℝ) : ℂ) = 0 :=
      Complex.ext hre0 (hseg_im t ht)
    have hsq0 := nonDomSqrt_sq (n := 1) le_rfl ((t * q1Gold : ℝ) : ℂ)
    rw [hz0, zero_pow two_ne_zero] at hsq0
    exact hne _ (hseg_ball t ht) hsq0.symm
  let f : ℝ → ℝ := fun t ↦ (nonDomSqrt 1 ((t * q1Gold : ℝ) : ℂ)).re
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    have hcont_nd := (differentiableOn_nonDomSqrt (n := 1) le_rfl hne).continuousOn
    have hmap : ContinuousOn (fun t : ℝ ↦ ((t * q1Gold : ℝ) : ℂ)) (Set.Icc 0 1) :=
      (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).continuousOn
    exact Complex.continuous_re.comp_continuousOn (hcont_nd.comp hmap hseg_ball)
  have hf0 : f 0 = 1 := by simp [f]
  have hf1_pos : 0 < f 1 := by
    by_contra hle; push Not at hle
    have h0_mem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := ⟨hle, by linarith⟩
    obtain ⟨t, ht, hft⟩ := isPreconnected_Icc.intermediate_value
      (by simp : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1) (by simp : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
      hf_cont h0_mem
    exact hseg_ne t ht hft
  have hgamma_re_neg : (qMetallicGamma 1 q1Gold).re < 0 := by
    have hns : nonSingleFactor 1 q1Gold q1Gold = nonDomSqrt 1 q1Gold := by
      rw [nonSingleFactor_def, dominantRoots_one]; simp
    rw [qMetallicGamma_def, hns, show (2 : ℂ) * (q1Gold : ℂ) =
      ((2 * q1Gold : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_re]
    have hf1 : (nonDomSqrt 1 q1Gold).re = f 1 := by simp [f]
    rw [hf1]
    exact div_neg_of_pos_of_neg hf1_pos (by linarith)
  rcases mul_eq_zero.mp (by linear_combination hsq_g - h54_sq :
      (qMetallicGamma 1 q1Gold - (((5 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)) *
        (qMetallicGamma 1 q1Gold + (((5 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)) = 0) with h | h
  · exfalso
    have hre := congr_arg Complex.re (sub_eq_zero.mp h)
    simp only [Complex.ofReal_re] at hre
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) (1 / 4 : ℝ)]
  · exact eq_neg_of_add_eq_zero_left h

/-- Theorem 5.2(2) (`\eqref{asymp-gold}`, first form): asymptotic expansion of the `q`-golden
ratio coefficients `qMetallicCoeff 1 l` in terms of `GenContFract.metallicMean 1`. -/
theorem qMetallicCoeff_one_asymptotic :
    (fun l : ℕ ↦ (qMetallicCoeff 1 l : ℝ) -
      (-1 : ℝ) ^ l * ((5 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.sqrt Real.pi)) *
        (GenContFract.metallicMean 1) ^ (2 * l) * (l : ℝ) ^ (-(3 / 2 : ℝ))) =O[atTop]
    (fun l : ℕ ↦ (GenContFract.metallicMean 1) ^ (2 * l) * (l : ℝ) ^ (-(5 / 2 : ℝ))) := by
  have hgen := qMetallicCoeff_asymptotic_generic (n := 1) le_rfl
  have hφ_pos : 0 < GenContFract.metallicMean 1 := GenContFract.metallicMean_pos 1
  have hq1_inv : (q1Gold : ℂ)⁻¹ = (-((GenContFract.metallicMean 1) ^ 2 : ℝ) : ℂ) := by
    rw [q1Gold_eq_neg_inv_sq_metallicMean]
    push_cast
    rw [inv_neg, inv_pow, inv_inv]
  have hrad_inv : (qMetallicRadius 1)⁻¹ = (GenContFract.metallicMean 1) ^ 2 := by
    rw [qMetallicRadius_one]
    have hq1_neg : (3 - Real.sqrt 5) / 2 = -q1Gold := by rw [q1Gold_def]; ring
    rw [hq1_neg, q1Gold_eq_neg_inv_sq_metallicMean, neg_neg, inv_pow, inv_inv]
  have hrew : (fun l : ℕ ↦ (((qMetallicCoeff 1 l : ℝ) -
        (-1 : ℝ) ^ l * ((5 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.sqrt Real.pi)) *
          (GenContFract.metallicMean 1) ^ (2 * l) * (l : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) =ᶠ[atTop]
      (fun l : ℕ ↦ (qMetallicCoeff 1 l : ℂ) -
        ∑ ζ ∈ dominantRoots 1,
          (-(qMetallicGamma 1 ζ) / (2 * Real.sqrt Real.pi : ℂ)) *
            ζ⁻¹ ^ l * (l : ℂ) ^ (-(3 / 2 : ℂ))) := by
    refine Filter.Eventually.of_forall fun l ↦ ?_
    dsimp only
    rw [dominantRoots_one, Finset.sum_singleton, qMetallicGamma_one_q1Gold, hq1_inv,
      show (l : ℂ) ^ (-(3 / 2 : ℂ)) = (((l : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) by
        simpa using (ofReal_nat_cpow l (-(3 / 2 : ℝ))).symm]
    push_cast
    have hneg : (-((GenContFract.metallicMean 1 : ℂ) ^ 2)) ^ l =
        (-1 : ℂ) ^ l * (GenContFract.metallicMean 1 : ℂ) ^ (2 * l) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
    rw [neg_neg, hneg]
    ring
  have hC : (fun l : ℕ ↦ (((qMetallicCoeff 1 l : ℝ) -
        (-1 : ℝ) ^ l * ((5 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.sqrt Real.pi)) *
          (GenContFract.metallicMean 1) ^ (2 * l) * (l : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) =O[atTop]
      (fun l : ℕ ↦ (GenContFract.metallicMean 1) ^ (2 * l) * (l : ℝ) ^ (-(5 / 2 : ℝ))) := by
    refine hgen.congr' hrew.symm (Filter.Eventually.of_forall fun l ↦ ?_)
    dsimp only
    rw [hrad_inv, ← pow_mul]
  exact (hC.norm_left.congr_left fun l ↦ Complex.norm_real _).of_norm_left

private theorem metallicMean_one_sq :
    (GenContFract.metallicMean 1) ^ 2 = (3 + Real.sqrt 5) / 2 := by
  rw [GenContFract.metallicMean_one]
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Theorem 5.2(2) (`\eqref{asymp-gold}`, second form): asymptotic expansion of the `q`-golden
ratio coefficients `qMetallicCoeff 1 l` in terms of `((3 + √5) / 2)^l`. -/
theorem qMetallicCoeff_one_asymptotic_golden :
    (fun l : ℕ ↦ (qMetallicCoeff 1 l : ℝ) -
      (-1 : ℝ) ^ l * ((5 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.sqrt Real.pi)) *
        ((3 + Real.sqrt 5) / 2) ^ l * (l : ℝ) ^ (-(3 / 2 : ℝ))) =O[atTop]
    (fun l : ℕ ↦ ((3 + Real.sqrt 5) / 2) ^ l * (l : ℝ) ^ (-(5 / 2 : ℝ))) := by
  simpa only [pow_mul, metallicMean_one_sq] using qMetallicCoeff_one_asymptotic

private theorem isBigO_rpow_neg_three_halves_shift :
    (fun l : ℕ ↦ (l + 1 : ℝ) ^ (-(3 / 2 : ℝ)) - (l : ℝ) ^ (-(3 / 2 : ℝ))) =O[atTop]
    (fun l : ℕ ↦ (l : ℝ) ^ (-(5 / 2 : ℝ))) := by
  refine IsBigO.of_bound (5 / 2) ?_
  filter_upwards [eventually_ge_atTop 1] with l hl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl_pos : (0 : ℝ) < l := by linarith
  set a : ℝ := Real.sqrt ((l : ℝ) + 1)
  set b : ℝ := Real.sqrt (l : ℝ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hl_pos
  have ha_sq : a ^ 2 = (l : ℝ) + 1 := Real.sq_sqrt (by linarith)
  have hb_sq : b ^ 2 = (l : ℝ) := Real.sq_sqrt hl_pos.le
  have hba : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  have hrpow3 : ∀ x : ℝ, 0 ≤ x → x ^ (-(3 / 2 : ℝ)) = (Real.sqrt x ^ 3)⁻¹ := fun x hx ↦ by
    rw [Real.rpow_neg hx, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hrpow5 : (l : ℝ) ^ (-(5 / 2 : ℝ)) = (b ^ 5)⁻¹ := by
    rw [Real.rpow_neg hl_pos.le, show b = Real.sqrt (l : ℝ) from rfl, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul hl_pos.le]
    norm_num
  rw [hrpow3 _ (by linarith), hrpow3 _ hl_pos.le, hrpow5, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hb_pos.le 5))]
  have hdiff : (a ^ 3)⁻¹ - (b ^ 3)⁻¹ =
      -((a ^ 2 + a * b + b ^ 2) / ((a + b) * a ^ 3 * b ^ 3)) := by
    have hdiff_sq : a ^ 2 - b ^ 2 = 1 := by linarith
    have hden_ne : (a + b) * a ^ 3 * b ^ 3 ≠ 0 := by positivity
    field_simp [ha_pos.ne', hb_pos.ne', hden_ne]
    linear_combination -(a ^ 2 + a * b + b ^ 2) * hdiff_sq
  rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
  rw [div_le_iff₀ (by positivity : 0 < (a + b) * a ^ 3 * b ^ 3)]
  have hnum : a ^ 2 + a * b + b ^ 2 ≤ 5 * b ^ 2 := by nlinarith
  have hden : 2 * b ^ 7 ≤ (a + b) * a ^ 3 * b ^ 3 := by
    have ha3 : b ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hb_pos.le hba 3
    have hab : 2 * b ≤ a + b := by linarith
    have h1 : 2 * b ^ 4 ≤ (a + b) * a ^ 3 := by nlinarith [pow_nonneg hb_pos.le 3]
    nlinarith [pow_nonneg hb_pos.le 3]
  have h52 : 5 / 2 * (b ^ 5)⁻¹ * ((a + b) * a ^ 3 * b ^ 3) =
      5 * ((a + b) * a ^ 3 * b ^ 3) / (2 * b ^ 5) := by field_simp [hb_pos.ne']
  rw [h52, le_div_iff₀ (by positivity : 0 < 2 * b ^ 5)]
  nlinarith [pow_nonneg hb_pos.le 5]

/-- Introduction item D (`\label{prop-asy}`, sharp `O`-form): asymptotic expansion of the RNA
secondary structure counts `rnaCount l` as `l → ∞`. -/
theorem rnaCount_asymptotic_bigO :
    (fun l : ℕ ↦ (rnaCount l : ℝ) -
      ((5 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.sqrt Real.pi)) *
        ((1 + Real.sqrt 5) / 2) ^ (2 * l + 2) * (l : ℝ) ^ (-(3 / 2 : ℝ))) =O[atTop]
    (fun l : ℕ ↦ ((1 + Real.sqrt 5) / 2) ^ (2 * l + 2) * (l : ℝ) ^ (-(5 / 2 : ℝ))) := by
  have hφ : GenContFract.metallicMean 1 = (1 + Real.sqrt 5) / 2 :=
    GenContFract.metallicMean_one
  have hshift := qMetallicCoeff_one_asymptotic.comp_tendsto (Filter.tendsto_add_atTop_nat 1)
  have hstep1 : (fun l : ℕ ↦ (rnaCount l : ℝ) -
      ((5 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.sqrt Real.pi)) *
        ((1 + Real.sqrt 5) / 2) ^ (2 * l + 2) * (l + 1 : ℝ) ^ (-(3 / 2 : ℝ))) =O[atTop]
      (fun l : ℕ ↦ ((1 + Real.sqrt 5) / 2) ^ (2 * l + 2) * (l + 1 : ℝ) ^ (-(5 / 2 : ℝ))) := by
    refine (hshift.norm_left.congr' ?_ ?_).of_norm_left
    · filter_upwards [eventually_ge_atTop 1] with l hl
      have hrel := qMetallicCoeff_one_eq_rnaCount (l := l + 1) (by omega)
      have hrelR : (qMetallicCoeff 1 (l + 1) : ℝ) = (-1 : ℝ) ^ (l + 1) * (rnaCount l : ℝ) := by
        simpa using congr_arg (Int.cast (R := ℝ)) hrel
      simp only [Function.comp_def, hφ, Nat.cast_add, Nat.cast_one, hrelR]
      rw [show 2 * (l + 1) = 2 * l + 2 by ring,
        show (-1 : ℝ) ^ (l + 1) * (rnaCount l : ℝ) -
          (-1 : ℝ) ^ (l + 1) * ((5 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.sqrt Real.pi)) *
            ((1 + Real.sqrt 5) / 2) ^ (2 * l + 2) * ((l : ℝ) + 1) ^ (-(3 / 2 : ℝ)) =
          (-1 : ℝ) ^ (l + 1) * ((rnaCount l : ℝ) -
            ((5 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.sqrt Real.pi)) *
              ((1 + Real.sqrt 5) / 2) ^ (2 * l + 2) * ((l : ℝ) + 1) ^ (-(3 / 2 : ℝ))) by ring,
        norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    · refine Filter.Eventually.of_forall fun l ↦ ?_
      simp only [Function.comp_def, hφ, Nat.cast_add, Nat.cast_one]
      rw [show 2 * (l + 1) = 2 * l + 2 by ring]
  have hstep1' : (fun l : ℕ ↦ (rnaCount l : ℝ) -
      ((5 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.sqrt Real.pi)) *
        ((1 + Real.sqrt 5) / 2) ^ (2 * l + 2) * (l + 1 : ℝ) ^ (-(3 / 2 : ℝ))) =O[atTop]
      (fun l : ℕ ↦ ((1 + Real.sqrt 5) / 2) ^ (2 * l + 2) * (l : ℝ) ^ (-(5 / 2 : ℝ))) := by
    refine hstep1.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 1] with l hl
    have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
    have hbase_pos : 0 < (1 + Real.sqrt 5) / 2 := by positivity
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos hl_pos (by linarith) (by norm_num)
  have hstep2 : (fun l : ℕ ↦ ((5 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.sqrt Real.pi)) *
      ((1 + Real.sqrt 5) / 2) ^ (2 * l + 2) *
        ((l + 1 : ℝ) ^ (-(3 / 2 : ℝ)) - (l : ℝ) ^ (-(3 / 2 : ℝ)))) =O[atTop]
      (fun l : ℕ ↦ ((1 + Real.sqrt 5) / 2) ^ (2 * l + 2) * (l : ℝ) ^ (-(5 / 2 : ℝ))) := by
    have hmul := (isBigO_refl (fun l : ℕ ↦ ((1 + Real.sqrt 5) / 2) ^ (2 * l + 2)) atTop).mul
      isBigO_rpow_neg_three_halves_shift
    simpa [mul_assoc] using hmul.const_mul_left ((5 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.sqrt Real.pi))
  simpa [mul_sub] using hstep1'.add hstep2

/-- Introduction item D: asymptotic equivalence
`rnaCount l ~ (5^{1/4} / (2 √π)) ((1 + √5) / 2)^{2l + 2} l^{-3/2}` as `l → ∞`. -/
theorem rnaCount_isEquivalent :
    IsEquivalent atTop (fun l : ℕ ↦ (rnaCount l : ℝ))
      (fun l : ℕ ↦ ((5 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.sqrt Real.pi)) *
        ((1 + Real.sqrt 5) / 2) ^ (2 * l + 2) * (l : ℝ) ^ (-(3 / 2 : ℝ))) := by
  change (fun l : ℕ ↦ (rnaCount l : ℝ) -
      ((5 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.sqrt Real.pi)) *
        ((1 + Real.sqrt 5) / 2) ^ (2 * l + 2) * (l : ℝ) ^ (-(3 / 2 : ℝ))) =o[atTop] _
  refine rnaCount_asymptotic_bigO.trans_isLittleO ?_
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hc_pos : 0 < (5 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.sqrt Real.pi) :=
      div_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (mul_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos))
    have hinv : Tendsto
        (fun l : ℕ ↦ ((5 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.sqrt Real.pi))⁻¹ * (l : ℝ)⁻¹)
        atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
        ((5 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.sqrt Real.pi))⁻¹
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with l hl
    have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
    have hbase_ne : ((1 + Real.sqrt 5) / 2) ^ (2 * l + 2) ≠ 0 := by positivity
    have hrpow : (l : ℝ) ^ (-(5 / 2 : ℝ)) / (l : ℝ) ^ (-(3 / 2 : ℝ)) = (l : ℝ)⁻¹ := by
      rw [← Real.rpow_sub hl_pos, show -(5 / 2 : ℝ) - -(3 / 2 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one]
    calc ((5 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.sqrt Real.pi))⁻¹ * (l : ℝ)⁻¹
        = ((5 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.sqrt Real.pi))⁻¹ *
            ((l : ℝ) ^ (-(5 / 2 : ℝ)) / (l : ℝ) ^ (-(3 / 2 : ℝ))) := by rw [hrpow]
      _ = ((1 + Real.sqrt 5) / 2) ^ (2 * l + 2) * (l : ℝ) ^ (-(5 / 2 : ℝ)) /
            (((5 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.sqrt Real.pi)) *
              ((1 + Real.sqrt 5) / 2) ^ (2 * l + 2) * (l : ℝ) ^ (-(3 / 2 : ℝ))) := by
          field_simp [hc_pos.ne', hbase_ne, (Real.rpow_pos_of_pos hl_pos _).ne']
  · filter_upwards [eventually_ge_atTop 1] with l hl h0
    exfalso
    have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
    have hpos : 0 < ((5 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.sqrt Real.pi)) *
        ((1 + Real.sqrt 5) / 2) ^ (2 * l + 2) * (l : ℝ) ^ (-(3 / 2 : ℝ)) := by
      refine mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (mul_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos))) (by positivity))
        (Real.rpow_pos_of_pos hl_pos _)
    linarith

/-! ### Case `n = 2`: `q`-silver ratio (`\eqref{asymp-silver}`) -/

private theorem roots_nonDomPoly_two :
    (nonDomPoly 2).roots =
      {(1 + Complex.I * Real.sqrt 3) / 2, (1 - Complex.I * Real.sqrt 3) / 2,
        q2Silver⁻¹, (starRingEnd ℂ q2Silver)⁻¹} := by
  set ω₁ : ℂ := (1 + Complex.I * Real.sqrt 3) / 2
  set ω₂ : ℂ := (1 - Complex.I * Real.sqrt 3) / 2
  have hmem : q2Silver ∈ dominantRoots 2 := by rw [dominantRoots_two]; simp
  have hq2_ne : q2Silver ≠ 0 := by
    have hnorm := ((mem_dominantRoots_iff (n := 2) (by omega)).mp hmem).2
    exact norm_pos_iff.mp (hnorm.symm ▸ qMetallicRadius_pos (n := 2) (by omega))
  have hq2c_ne : starRingEnd ℂ q2Silver ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hq2_ne
  let R : Polynomial ℂ :=
    Polynomial.C (q2Silver * starRingEnd ℂ q2Silver) *
      (Polynomial.X - Polynomial.C ω₁) * (Polynomial.X - Polynomial.C ω₂) *
      (Polynomial.X - Polynomial.C q2Silver⁻¹) *
      (Polynomial.X - Polynomial.C (starRingEnd ℂ q2Silver)⁻¹)
  have hdom_eval : ∀ z : ℂ, (domFactorPoly 2).eval z =
      (1 - z / q2Silver) * (1 - z / starRingEnd ℂ q2Silver) := fun z ↦ by
    rw [domFactorPoly_def, dominantRoots_two, Finset.prod_pair q2Silver_ne_conj]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_X, div_eq_mul_inv]
    ring
  have hcyc : ∀ z : ℂ, 1 - z + z ^ 2 = (z - ω₁) * (z - ω₂) := fun z ↦ by
    have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hI3 : (Complex.I * Real.sqrt 3) ^ 2 = -3 := by rw [mul_pow, Complex.I_sq, hs3]; ring
    simp only [ω₁, ω₂]
    linear_combination (1 / 4 : ℂ) * hI3
  have hpoly_eq : domFactorPoly 2 * nonDomPoly 2 = domFactorPoly 2 * R := by
    refine Polynomial.funext fun z ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_mul]
    have hprod_eq : (domFactorPoly 2).eval z =
        ∏ ζ ∈ dominantRoots 2, (1 - z / ζ) := by
      rw [hdom_eval, dominantRoots_two, Finset.prod_pair q2Silver_ne_conj]
    rw [hprod_eq, ← evalP_eq_prod_mul_nonDomPoly (n := 2) (by omega) z,
      evalP_eq_mul_evalQ (n := 2) (by omega), hcyc, evalQ_two_eq_mul,
      dominantRoots_two, Finset.prod_pair q2Silver_ne_conj]
    simp only [R, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [hq2_ne, hq2c_ne]
    ring
  have hdom_ne : domFactorPoly 2 ≠ 0 := fun h0 ↦ by
    have := hdom_eval 0; rw [h0, Polynomial.eval_zero] at this; simp at this
  have hnd : nonDomPoly 2 = R := mul_left_cancel₀ hdom_ne hpoly_eq
  rw [hnd]
  have hc_ne : Polynomial.C (q2Silver * starRingEnd ℂ q2Silver) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (mul_ne_zero hq2_ne hq2c_ne)
  have hXne : ∀ a : ℂ, Polynomial.X - Polynomial.C a ≠ 0 := Polynomial.X_sub_C_ne_zero
  simp only [R]
  rw [Polynomial.roots_mul
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc_ne (hXne _)) (hXne _)) (hXne _))
        (hXne _)),
    Polynomial.roots_mul
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hc_ne (hXne _)) (hXne _)) (hXne _)),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hc_ne (hXne _)) (hXne _)),
    Polynomial.roots_mul (mul_ne_zero hc_ne (hXne _)),
    Polynomial.roots_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, zero_add]
  ext z
  simp [Multiset.insert_eq_cons]

private theorem q2Silver_re_im_bounds :
    (-0.12 : ℝ) < q2Silver.re ∧ q2Silver.re < -0.10 ∧
      (-0.53 : ℝ) < q2Silver.im ∧ q2Silver.im < -0.51 := by
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs7_sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hs2_lo : (1.414 : ℝ) < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hs2_hi : Real.sqrt 2 < 1.415 := by nlinarith [Real.sqrt_nonneg 2]
  have hs7_lo : (2.645 : ℝ) < Real.sqrt 7 := by nlinarith [Real.sqrt_nonneg 7]
  have hs7_hi : Real.sqrt 7 < 2.646 := by nlinarith [Real.sqrt_nonneg 7]
  have ha_sq : Real.sqrt (8 * Real.sqrt 2 - 11) ^ 2 = 8 * Real.sqrt 2 - 11 :=
    Real.sq_sqrt (by linarith)
  have hb_sq : Real.sqrt (8 * Real.sqrt 2 + 11) ^ 2 = 8 * Real.sqrt 2 + 11 :=
    Real.sq_sqrt (by linarith)
  have ha_lo : (0.55 : ℝ) < Real.sqrt (8 * Real.sqrt 2 - 11) := by
    nlinarith [Real.sqrt_nonneg (8 * Real.sqrt 2 - 11)]
  have ha_hi : Real.sqrt (8 * Real.sqrt 2 - 11) < 0.57 := by
    nlinarith [Real.sqrt_nonneg (8 * Real.sqrt 2 - 11)]
  have hb_lo : (4.72 : ℝ) < Real.sqrt (8 * Real.sqrt 2 + 11) := by
    nlinarith [Real.sqrt_nonneg (8 * Real.sqrt 2 + 11)]
  have hb_hi : Real.sqrt (8 * Real.sqrt 2 + 11) < 4.73 := by
    nlinarith [Real.sqrt_nonneg (8 * Real.sqrt 2 + 11)]
  have hx_eq : q2Silver.re = (-1 + Real.sqrt (8 * Real.sqrt 2 - 11)) / 4 := by
    simp [q2Silver_def]; ring
  have hy_eq : q2Silver.im = (Real.sqrt 7 - Real.sqrt (8 * Real.sqrt 2 + 11)) / 4 := by
    simp [q2Silver_def]; ring
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem nonSingleFactor_two_re_pos :
    0 < (nonSingleFactor 2 q2Silver q2Silver).re := by
  set ω₁ : ℂ := (1 + Complex.I * Real.sqrt 3) / 2
  set ω₂ : ℂ := (1 - Complex.I * Real.sqrt 3) / 2
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_lo : (1.73 : ℝ) < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have hs3_hi : Real.sqrt 3 < 1.74 := by nlinarith [Real.sqrt_nonneg 3]
  set x : ℝ := q2Silver.re
  set y : ℝ := q2Silver.im
  obtain ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩ := q2Silver_re_im_bounds
  change (-0.12 : ℝ) < x at hx_lo
  change x < -0.10 at hx_hi
  change (-0.53 : ℝ) < y at hy_lo
  change y < -0.51 at hy_hi
  have hω₁_inv : ω₁⁻¹ = ω₂ := inv_eq_of_mul_eq_one_right (by
    have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast hs3_sq
    have hI3 : (Complex.I * Real.sqrt 3) ^ 2 = -3 := by rw [mul_pow, Complex.I_sq, hs3]; ring
    simp only [ω₁, ω₂]
    linear_combination -(1 / 4 : ℂ) * hI3)
  clear hs3_sq
  have hω₂_inv : ω₂⁻¹ = ω₁ := by rw [← hω₁_inv, inv_inv]
  have hns : nonSingleFactor 2 q2Silver q2Silver =
      ((1 - q2Silver / ω₁) ^ (1 / 2 : ℂ) * (1 - q2Silver / ω₂) ^ (1 / 2 : ℂ)) *
        ((1 - q2Silver / q2Silver⁻¹) ^ (1 / 2 : ℂ) *
          (1 - q2Silver / starRingEnd ℂ q2Silver) ^ (1 / 2 : ℂ)) *
        (1 - q2Silver / (starRingEnd ℂ q2Silver)⁻¹) ^ (1 / 2 : ℂ) := by
    rw [nonSingleFactor_def, nonDomSqrt_def, roots_nonDomPoly_two, dominantRoots_two]
    have herase : ({q2Silver, starRingEnd ℂ q2Silver} : Finset ℂ).erase q2Silver =
        {starRingEnd ℂ q2Silver} := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne, fun h ↦ ⟨h ▸ q2Silver_ne_conj.symm, Or.inr h⟩⟩
    rw [herase, Finset.prod_singleton]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]
    ring
  have hsec : ∀ w : ℂ, 0 < w.re → |w.im| ≤ (3 / 4 : ℝ) * w.re →
      0 < (w ^ (1 / 2 : ℂ)).re ∧ |(w ^ (1 / 2 : ℂ)).im| ≤ (1 / 3 : ℝ) * (w ^ (1 / 2 : ℂ)).re := by
    intro w hre him
    exact cpow_half_sector (by norm_num) (by norm_num) hre (by linarith)
  have h1 : 0 < ((1 - q2Silver / ω₁) ^ (1 / 2 : ℂ)).re ∧
      |((1 - q2Silver / ω₁) ^ (1 / 2 : ℂ)).im| ≤
        (1 / 3 : ℝ) * ((1 - q2Silver / ω₁) ^ (1 / 2 : ℂ)).re := by
    apply hsec
    · rw [div_eq_mul_inv, hω₁_inv]; simp only [ω₂, Complex.sub_re, Complex.one_re, Complex.mul_re,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.sub_im, Complex.one_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith
    · rw [div_eq_mul_inv, hω₁_inv]; simp only [ω₂, Complex.sub_re, Complex.one_re, Complex.mul_re,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.sub_im, Complex.one_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      rw [abs_le]; constructor <;> nlinarith
  have h2 : 0 < ((1 - q2Silver / ω₂) ^ (1 / 2 : ℂ)).re ∧
      |((1 - q2Silver / ω₂) ^ (1 / 2 : ℂ)).im| ≤
        (1 / 3 : ℝ) * ((1 - q2Silver / ω₂) ^ (1 / 2 : ℂ)).re := by
    apply hsec
    · rw [div_eq_mul_inv, hω₂_inv]; simp only [ω₁, Complex.sub_re, Complex.one_re, Complex.mul_re,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im, Complex.one_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith
    · rw [div_eq_mul_inv, hω₂_inv]; simp only [ω₁, Complex.sub_re, Complex.one_re, Complex.mul_re,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im, Complex.sub_im,
        Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
      rw [abs_le]; constructor <;> nlinarith
  have h3 : 0 < ((1 - q2Silver / q2Silver⁻¹) ^ (1 / 2 : ℂ)).re ∧
      |((1 - q2Silver / q2Silver⁻¹) ^ (1 / 2 : ℂ)).im| ≤
        (1 / 3 : ℝ) * ((1 - q2Silver / q2Silver⁻¹) ^ (1 / 2 : ℂ)).re := by
    apply hsec
    · rw [div_inv_eq_mul]; simp only [Complex.sub_re, Complex.one_re, Complex.mul_re]
      change 0 < 1 - (x * x - y * y); nlinarith
    · rw [div_inv_eq_mul]; simp only [Complex.sub_re, Complex.one_re, Complex.mul_re,
        Complex.sub_im, Complex.one_im, Complex.mul_im]
      change |0 - (x * y + y * x)| ≤ 3 / 4 * (1 - (x * x - y * y))
      rw [abs_le]; constructor <;> nlinarith
  have h5 : 0 < ((1 - q2Silver / starRingEnd ℂ q2Silver) ^ (1 / 2 : ℂ)).re ∧
      |((1 - q2Silver / starRingEnd ℂ q2Silver) ^ (1 / 2 : ℂ)).im| ≤
        (1 / 3 : ℝ) * ((1 - q2Silver / starRingEnd ℂ q2Silver) ^ (1 / 2 : ℂ)).re := by
    have hnorm_pos : 0 < x ^ 2 + y ^ 2 := by nlinarith
    have hq_div : q2Silver / starRingEnd ℂ q2Silver =
        ((x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) : ℝ) +
          ((2 * x * y) / (x ^ 2 + y ^ 2) : ℝ) * Complex.I := by
      have hconj_ne : starRingEnd ℂ q2Silver ≠ 0 := by
        intro h; have := congr_arg Complex.im h; simp at this; linarith
      rw [div_eq_iff hconj_ne]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.mul_im,
          Complex.add_im]
        field_simp [hnorm_pos.ne']; ring
      · simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
          Complex.mul_re]
        field_simp [hnorm_pos.ne']; ring
    apply hsec
    · rw [hq_div]; simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul,
        sub_zero, add_zero]
      have : 1 - (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) = 2 * y ^ 2 / (x ^ 2 + y ^ 2) := by
        field_simp [hnorm_pos.ne']; ring
      rw [this]; exact div_pos (by nlinarith) hnorm_pos
    · rw [hq_div]; simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.sub_im,
        Complex.one_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, sub_zero,
        add_zero, zero_add, zero_sub]
      have hre5 : 1 - (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) = 2 * y ^ 2 / (x ^ 2 + y ^ 2) := by
        field_simp [hnorm_pos.ne']; ring
      rw [hre5, abs_le]
      constructor
      · rw [neg_le_iff_add_nonneg]
        have : -(2 * x * y / (x ^ 2 + y ^ 2)) + 3 / 4 * (2 * y ^ 2 / (x ^ 2 + y ^ 2)) =
            (3 * y ^ 2 - 4 * x * y) / (2 * (x ^ 2 + y ^ 2)) := by field_simp [hnorm_pos.ne']; ring
        rw [this]; exact div_nonneg (by nlinarith) (by positivity)
      · rw [← sub_nonneg]
        have : 3 / 4 * (2 * y ^ 2 / (x ^ 2 + y ^ 2)) - -(2 * x * y / (x ^ 2 + y ^ 2)) =
            (3 * y ^ 2 + 4 * x * y) / (2 * (x ^ 2 + y ^ 2)) := by field_simp [hnorm_pos.ne']; ring
        rw [this]; exact div_nonneg (by nlinarith) (by positivity)
  have h1m_pos : 0 < 1 - (x ^ 2 + y ^ 2) := by nlinarith
  have h4_eq : (1 - q2Silver / (starRingEnd ℂ q2Silver)⁻¹) ^ (1 / 2 : ℂ) =
      (Real.sqrt (1 - (x ^ 2 + y ^ 2)) : ℂ) := by
    have hval : 1 - q2Silver / (starRingEnd ℂ q2Silver)⁻¹ = ((1 - (x ^ 2 + y ^ 2) : ℝ) : ℂ) := by
      rw [div_inv_eq_mul]
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re]
        change 1 - (x * x - y * -y) = 1 - (x ^ 2 + y ^ 2); ring
      · simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_im]
        ring
    rw [hval, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow h1m_pos.le, Real.sqrt_eq_rpow]
  have hpair : ∀ z₁ z₂ : ℂ, 0 < z₁.re → |z₁.im| ≤ (1 / 3 : ℝ) * z₁.re →
      0 < z₂.re → |z₂.im| ≤ (1 / 3 : ℝ) * z₂.re →
      0 < (z₁ * z₂).re ∧ |(z₁ * z₂).im| ≤ (3 / 4 : ℝ) * (z₁ * z₂).re := by
    intro z₁ z₂ hr1 hi1 hr2 hi2
    rw [abs_le] at hi1 hi2 ⊢
    simp only [Complex.mul_re, Complex.mul_im]
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have h12 := hpair _ _ h1.1 h1.2 h2.1 h2.2
  have h35 := hpair _ _ h3.1 h3.2 h5.1 h5.2
  have h1235 : 0 < (((1 - q2Silver / ω₁) ^ (1 / 2 : ℂ) * (1 - q2Silver / ω₂) ^ (1 / 2 : ℂ)) *
      ((1 - q2Silver / q2Silver⁻¹) ^ (1 / 2 : ℂ) *
        (1 - q2Silver / starRingEnd ℂ q2Silver) ^ (1 / 2 : ℂ))).re := by
    have ha := abs_le.mp h12.2
    have hb := abs_le.mp h35.2
    rw [Complex.mul_re]
    nlinarith [h12.1, h35.1]
  rw [hns, h4_eq]
  rw [mul_comm _ (Real.sqrt (1 - (x ^ 2 + y ^ 2)) : ℂ), Complex.re_ofReal_mul]
  exact mul_pos (Real.sqrt_pos.mpr h1m_pos) h1235

/-- Exact radical formula for the singular amplitude `γ_1` of the `q`-silver ratio (`n = 2`). -/
theorem qMetallicGamma_two_q2Silver :
    qMetallicGamma 2 q2Silver =
      (1 / (2 * (Real.sqrt 2 : ℂ) * q2Silver)) *
        (((35 - Complex.I * Real.sqrt 7) * deltaSilver +
          32 * Complex.I * Real.sqrt 7) ^ (1 / 2 : ℂ)) := by
  set W : ℂ := (35 - Complex.I * Real.sqrt 7) * deltaSilver + 32 * Complex.I * Real.sqrt 7
  have hmem : q2Silver ∈ dominantRoots 2 := by rw [dominantRoots_two]; simp
  have hq2_ne : q2Silver ≠ 0 := by
    have hnorm := ((mem_dominantRoots_iff (n := 2) (by omega)).mp hmem).2
    exact norm_pos_iff.mp (hnorm.symm ▸ qMetallicRadius_pos (n := 2) (by omega))
  have hI7 : (Complex.I * Real.sqrt 7) ^ 2 = -7 := by
    rw [mul_pow, Complex.I_sq, show (Real.sqrt 7 : ℂ) ^ 2 = 7 by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
    ring
  have hderiv : deriv (evalQ 2) q2Silver =
      1 + 8 * q2Silver + 3 * q2Silver ^ 2 + 4 * q2Silver ^ 3 := by
    have hfn : evalQ 2 = fun z : ℂ ↦ 1 + z + 4 * z ^ 2 + z ^ 3 + z ^ 4 := funext fun z ↦ by
      rw [evalQ_def, qMetallicQ_two]
      simp [Polynomial.aeval_def]
    have hd : HasDerivAt (fun z : ℂ ↦ 1 + z + 4 * z ^ 2 + z ^ 3 + z ^ 4)
        (1 + 8 * q2Silver + 3 * q2Silver ^ 2 + 4 * q2Silver ^ 3) q2Silver := by
      have h1 := ((((hasDerivAt_const q2Silver (1 : ℂ)).add (hasDerivAt_id q2Silver)).add
        (((hasDerivAt_id q2Silver).pow 2).const_mul 4)).add
        ((hasDerivAt_id q2Silver).pow 3)).add ((hasDerivAt_id q2Silver).pow 4)
      convert h1 using 1
      · ext z; simp
      · simp; ring
    rw [hfn, hd.deriv]
  have hns_sq : (nonSingleFactor 2 q2Silver q2Silver) ^ 2 = W / 2 := by
    have hsq := qMetallicGamma_sq (n := 2) (by omega) hmem
    rw [qMetallicGamma_def, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hq2_ne), hderiv] at hsq
    rw [hsq, q2Silver_eq_deltaSilver]
    set s7 : ℂ := Complex.I * Real.sqrt 7
    set d : ℂ := deltaSilver
    have hd2 : d ^ 2 = -(11 + s7) / 2 := deltaSilver_sq
    have hs7 : s7 ^ 2 = -7 := hI7
    have hW : W = (35 - s7) * d + 32 * s7 := by simp [W, s7, d]; ring
    rw [hW]
    linear_combination
      (-d ^ 4 / 16 + d ^ 3 * (7 / 32 - 3 * s7 / 16) +
        d ^ 2 * (-15 * s7 ^ 2 / 64 + 37 * s7 / 64 - 17 / 32) +
        d * (-5 * s7 ^ 3 / 32 + 41 * s7 ^ 2 / 64 - 53 * s7 / 64 + 21 / 32) -
        15 * s7 ^ 4 / 256 + 25 * s7 ^ 3 / 64 - 5 * s7 ^ 2 / 16 - s7 / 8 - 133 / 256) * hd2 +
      (d * (-3 * s7 ^ 3 / 256 + 75 * s7 ^ 2 / 512 + 47 * s7 / 256 - 1403 / 512) -
        s7 ^ 4 / 1024 + 37 * s7 ^ 3 / 1024 + 81 * s7 ^ 2 / 1024 - 2061 * s7 / 1024 + 47 / 128) *
        hs7
  have hW_re : 0 < W.re := by
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs7_sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    have hs2_lo : (1.414 : ℝ) < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    have hs2_hi : Real.sqrt 2 < 1.415 := by nlinarith [Real.sqrt_nonneg 2]
    have hs7_hi : Real.sqrt 7 < 2.646 := by nlinarith [Real.sqrt_nonneg 7]
    have ha_sq : Real.sqrt (8 * Real.sqrt 2 - 11) ^ 2 = 8 * Real.sqrt 2 - 11 :=
      Real.sq_sqrt (by linarith)
    have hb_sq : Real.sqrt (8 * Real.sqrt 2 + 11) ^ 2 = 8 * Real.sqrt 2 + 11 :=
      Real.sq_sqrt (by linarith)
    have ha_lo : (0.55 : ℝ) < Real.sqrt (8 * Real.sqrt 2 - 11) := by
      nlinarith [Real.sqrt_nonneg (8 * Real.sqrt 2 - 11)]
    have hb_hi : Real.sqrt (8 * Real.sqrt 2 + 11) < 4.73 := by
      nlinarith [Real.sqrt_nonneg (8 * Real.sqrt 2 + 11)]
    have hWre : W.re = (35 * Real.sqrt (8 * Real.sqrt 2 - 11) -
        Real.sqrt 7 * Real.sqrt (8 * Real.sqrt 2 + 11)) / 2 := by
      simp [W, deltaSilver_def]; ring
    rw [hWre]
    nlinarith [Real.sqrt_nonneg 7, Real.sqrt_nonneg (8 * Real.sqrt 2 + 11)]
  have hns_eq : nonSingleFactor 2 q2Silver q2Silver = (W / 2) ^ (1 / 2 : ℂ) := by
    have hsq2 : ((W / 2) ^ (1 / 2 : ℂ)) ^ 2 = W / 2 := cpow_half_sq_eq (W / 2)
    rcases mul_eq_zero.mp (by linear_combination hns_sq - hsq2 :
        (nonSingleFactor 2 q2Silver q2Silver - (W / 2) ^ (1 / 2 : ℂ)) *
          (nonSingleFactor 2 q2Silver q2Silver + (W / 2) ^ (1 / 2 : ℂ)) = 0) with h | h
    · exact sub_eq_zero.mp h
    · exfalso
      have h1 := nonSingleFactor_two_re_pos
      have h2 : 0 < ((W / 2) ^ (1 / 2 : ℂ)).re :=
        cpow_half_re_pos_of_re_pos (by simp; linarith)
      have hre := congr_arg Complex.re h
      simp only [Complex.add_re, Complex.zero_re] at hre
      linarith
  rw [qMetallicGamma_def, hns_eq, cpow_half_div_two hW_re]
  ring

/-- Theorem 5.2(3) (`\eqref{asymp-silver}`, real-valued error bound): asymptotic expansion of the
`q`-silver ratio coefficients `qMetallicCoeff 2 l`. -/
theorem qMetallicCoeff_two_asymptotic_real :
    (fun l : ℕ ↦ (qMetallicCoeff 2 l : ℝ) -
      (-1 / (2 * Real.sqrt (2 * Real.pi))) *
        ((((35 - Complex.I * Real.sqrt 7) * deltaSilver +
          32 * Complex.I * Real.sqrt 7) ^ (1 / 2 : ℂ) *
          q2Silver ^ (-(l : ℤ) - 1)).re) *
        (l : ℝ) ^ (-(3 / 2 : ℝ))) =O[atTop]
    (fun l : ℕ ↦ ‖q2Silver‖⁻¹ ^ l * (l : ℝ) ^ (-(5 / 2 : ℝ))) := by
  have hbase := qMetallicCoeff_asymptotic_conj_pair (n := 2) (by omega)
    dominantRoots_two q2Silver_ne_conj qMetallicRadius_two
  have hq2_ne : q2Silver ≠ 0 := by
    have hmem : q2Silver ∈ dominantRoots 2 := by rw [dominantRoots_two]; simp
    have hnorm := ((mem_dominantRoots_iff (n := 2) (by omega)).mp hmem).2
    exact norm_pos_iff.mp (hnorm.symm ▸ qMetallicRadius_pos (n := 2) (by omega))
  refine hbase.congr_left fun l ↦ ?_
  set W : ℂ := (35 - Complex.I * Real.sqrt 7) * deltaSilver + 32 * Complex.I * Real.sqrt 7
  have hprod : qMetallicGamma 2 q2Silver * q2Silver ^ (-(l : ℤ)) =
      ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) * (W ^ (1 / 2 : ℂ) * q2Silver ^ (-(l : ℤ) - 1)) := by
    rw [qMetallicGamma_two_q2Silver, zpow_sub_one₀ hq2_ne]
    have hW_eq : (35 - Complex.I * Real.sqrt 7) * deltaSilver +
        32 * Complex.I * Real.sqrt 7 = W := rfl
    rw [hW_eq]
    push_cast
    field_simp [hq2_ne,
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  rw [hprod, Complex.re_ofReal_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Theorem 5.2(3) (`\eqref{asymp-silver}`): asymptotic expansion of the `q`-silver ratio
coefficients `qMetallicCoeff 2 l` with complex error term `O(q_2^{-l} l^{-5/2})`. -/
theorem qMetallicCoeff_two_asymptotic :
    (fun l : ℕ ↦ (((qMetallicCoeff 2 l : ℝ) -
      (-1 / (2 * Real.sqrt (2 * Real.pi))) *
        ((((35 - Complex.I * Real.sqrt 7) * deltaSilver +
          32 * Complex.I * Real.sqrt 7) ^ (1 / 2 : ℂ) *
          q2Silver ^ (-(l : ℤ) - 1)).re) *
        (l : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) =O[atTop]
    (fun l : ℕ ↦ q2Silver ^ (-(l : ℤ)) * (l : ℂ) ^ (-(5 / 2 : ℂ))) := by
  have h := qMetallicCoeff_two_asymptotic_real
  have h1 : (fun l : ℕ ↦ (qMetallicCoeff 2 l : ℝ) -
      (-1 / (2 * Real.sqrt (2 * Real.pi))) *
        ((((35 - Complex.I * Real.sqrt 7) * deltaSilver +
          32 * Complex.I * Real.sqrt 7) ^ (1 / 2 : ℂ) *
          q2Silver ^ (-(l : ℤ) - 1)).re) *
        (l : ℝ) ^ (-(3 / 2 : ℝ))) =O[atTop]
      (fun l : ℕ ↦ q2Silver ^ (-(l : ℤ)) * (l : ℂ) ^ (-(5 / 2 : ℂ))) := by
    refine (h.norm_right.congr' EventuallyEq.rfl ?_).of_norm_right
    filter_upwards [norm_zpow_mul_cpow_neg_five_halves q2Silver] with l hl
    rw [hl, Real.norm_of_nonneg (by positivity)]
  exact (h1.norm_left.congr_left fun l ↦ (Complex.norm_real _).symm).of_norm_left

/-! ### Case `n = 3`: `q`-bronze ratio (`\eqref{asymp-bronze}`) -/

/-- Theorem 5.2(4) (`\eqref{asymp-bronze}`, real-valued error bound): asymptotic expansion of the
`q`-bronze ratio coefficients `qMetallicCoeff 3 l`. -/
theorem qMetallicCoeff_three_asymptotic_real :
    (fun l : ℕ ↦ (qMetallicCoeff 3 l : ℝ) -
      (-1 / Real.sqrt Real.pi) *
        ((qMetallicGamma 3 q3Bronze * q3Bronze ^ (-(l : ℤ))).re) *
        (l : ℝ) ^ (-(3 / 2 : ℝ))) =O[atTop]
    (fun l : ℕ ↦ ‖q3Bronze‖⁻¹ ^ l * (l : ℝ) ^ (-(5 / 2 : ℝ))) :=
  qMetallicCoeff_asymptotic_conj_pair (n := 3) (by omega)
    dominantRoots_three q3Bronze_ne_conj qMetallicRadius_three

/-- Theorem 5.2(4) (`\eqref{asymp-bronze}`): asymptotic expansion of the `q`-bronze ratio
coefficients `qMetallicCoeff 3 l` with complex error term `O(q_3^{-l} l^{-5/2})`. -/
theorem qMetallicCoeff_three_asymptotic :
    (fun l : ℕ ↦ (((qMetallicCoeff 3 l : ℝ) -
      (-1 / Real.sqrt Real.pi) *
        ((qMetallicGamma 3 q3Bronze * q3Bronze ^ (-(l : ℤ))).re) *
        (l : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) =O[atTop]
    (fun l : ℕ ↦ q3Bronze ^ (-(l : ℤ)) * (l : ℂ) ^ (-(5 / 2 : ℂ))) := by
  have h := qMetallicCoeff_three_asymptotic_real
  have h1 : (fun l : ℕ ↦ (qMetallicCoeff 3 l : ℝ) -
      (-1 / Real.sqrt Real.pi) *
        ((qMetallicGamma 3 q3Bronze * q3Bronze ^ (-(l : ℤ))).re) *
        (l : ℝ) ^ (-(3 / 2 : ℝ))) =O[atTop]
      (fun l : ℕ ↦ q3Bronze ^ (-(l : ℤ)) * (l : ℂ) ^ (-(5 / 2 : ℂ))) := by
    refine (h.norm_right.congr' EventuallyEq.rfl ?_).of_norm_right
    filter_upwards [norm_zpow_mul_cpow_neg_five_halves q3Bronze] with l hl
    rw [hl, Real.norm_of_nonneg (by positivity)]
  exact (h1.norm_left.congr_left fun l ↦ (Complex.norm_real _).symm).of_norm_left

end Papers.arxiv_2604_19898
