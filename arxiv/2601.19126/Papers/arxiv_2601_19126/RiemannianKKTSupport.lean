module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Parastoo Sadeghi, Guodong Shi,
   "How Entanglement Reshapes the Geometry of Quantum Differential Privacy", arXiv:2601.19126
   (v2), https://arxiv.org/abs/2601.19126. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19126.RiemannianKKT

import Papers.arxiv_2601_19126.UnitaryCayleyCurve
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Supporting Lemmas for Riemannian KKT Necessity

Support-restricted directional derivatives, uniform-entropy perturbations, and active-support
multiplier lemmas supporting `RiemannianKKTNecessity.lean` for Theorem 3
(`\label{thm:manifold-opt-Jmax}`, Section 3.2, `main.tex:414-430`) of `arXiv:2601.19126v2`:
- `hasDerivAt_schmidtEnergyObj_lambda_support`, `hasDerivAt_shannonEntropyVec_support`,
  `eventually_nonneg_line_support`: directional derivatives and nonnegativity along directions
  supported on `0 < lam j`.
- `eq_inv_card_of_shannonEntropyVec_ge_log`, `shannonEntropyVec_eq_log_card_of_const_on_support`:
  characterizations of uniform distributions on a support `I`.
- `kkt_lambda_active_on_support`: active-entropy `(ST-λ)` multiplier existence on `0 < lam j`.
- `euclidGradLambda_le_on_uniform_support_of_local_max`: gradient equalization on a uniform
  strict-subset support via square-root–logarithmic entropy perturbations.

## Source correspondence

From `main.tex` (`arXiv:2601.19126v2`):
- Section 3.2 (`main.tex:378-434`) & Theorem 3: KKT necessity
  helpers on the positive Schmidt support.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2601_19126

lemma hasDerivAt_schmidtEnergyObj_lambda_support {N : ℕ}
    (KA KB : Matrix (Fin N) (Fin N) ℂ) {lam : Fin N → ℝ} (hlam0 : ∀ j : Fin N, 0 ≤ lam j)
    (UA UB : Matrix.unitaryGroup (Fin N) ℂ) {w : Fin N → ℝ}
    (hw_supp : ∀ j : Fin N, lam j = 0 → w j = 0) :
    HasDerivAt (fun t : ℝ ↦ schmidtEnergyObj KA KB (lam + t • w) UA.1 UB.1)
      (∑ j : Fin N, euclidGradLambda KA KB lam UA.1 UB.1 j * w j) 0 := by
  let c : Fin N → Fin N → ℝ := fun i j ↦ (rotatedObs UA.1 KA i j * rotatedObs UB.1 KB j i).re
  have hsqrt_d : ∀ i : Fin N, HasDerivAt (fun t : ℝ ↦ Real.sqrt ((lam + t • w) i))
      (w i * (1 / (2 * Real.sqrt (lam i)))) 0 := fun i ↦ by
    rcases eq_or_lt_of_le (hlam0 i) with h0 | hpos
    · have hi0 : lam i = 0 := h0.symm
      have hwi0 : w i = 0 := hw_supp i hi0
      rw [show (fun t : ℝ ↦ Real.sqrt ((lam + t • w) i)) = fun _ ↦ 0 by ext t; simp [hi0, hwi0],
        hwi0, zero_mul]
      exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · have hlin : HasDerivAt (fun t : ℝ ↦ lam i + t * w i) (w i) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (lam i)).fun_add
          ((hasDerivAt_id (0 : ℝ)).mul_const (w i))
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, mul_zero, add_zero,
        div_eq_mul_inv, one_div, one_mul, mul_comm] using hlin.sqrt (by simpa using hpos.ne')
  have hsum_d : HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin N, ∑ j : Fin N,
        Real.sqrt ((lam + t • w) i) * Real.sqrt ((lam + t • w) j) * c i j)
      (∑ i : Fin N, ∑ j : Fin N,
        ((w i * (1 / (2 * Real.sqrt (lam i)))) * Real.sqrt (lam j) +
          Real.sqrt (lam i) * (w j * (1 / (2 * Real.sqrt (lam j))))) * c i j) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ by
      simpa only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero] using
        ((hsqrt_d i).mul (hsqrt_d j)).mul_const (c i j)
  have hgrad_sum :
      (∑ i : Fin N, ∑ j : Fin N,
        ((w i * (1 / (2 * Real.sqrt (lam i)))) * Real.sqrt (lam j) +
          Real.sqrt (lam i) * (w j * (1 / (2 * Real.sqrt (lam j))))) * c i j) =
        ∑ i : Fin N, euclidGradLambda KA KB lam UA.1 UB.1 i * w i := by
    simp only [add_mul, Finset.sum_add_distrib]
    rw [show (∑ i : Fin N, ∑ j : Fin N,
        Real.sqrt (lam i) * (w j * (1 / (2 * Real.sqrt (lam j)))) * c i j) =
        ∑ i : Fin N, ∑ j : Fin N,
          (w i * (1 / (2 * Real.sqrt (lam i)))) * Real.sqrt (lam j) * c j i by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        ring, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [euclidGradLambda_eq_sum_sqrt, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [c]; ring
  rw [← hgrad_sum]; simpa only [schmidtEnergyObj_eq_sum_sqrt] using hsum_d

lemma hasDerivAt_shannonEntropyVec_support {N : ℕ}
    {lam : Fin N → ℝ} (hlam0 : ∀ j : Fin N, 0 ≤ lam j)
    {w : Fin N → ℝ} (hw_supp : ∀ j : Fin N, lam j = 0 → w j = 0) :
    HasDerivAt (fun t : ℝ ↦ shannonEntropyVec (lam + t • w))
      (∑ j : Fin N, -(1 + Real.log (lam j)) * w j) 0 := by
  have hterm : ∀ j : Fin N, HasDerivAt (fun t : ℝ ↦ Real.negMulLog (lam j + t * w j))
      (-(1 + Real.log (lam j)) * w j) 0 := fun j ↦ by
    rcases eq_or_lt_of_le (hlam0 j) with h0 | hpos
    · have hj0 : lam j = 0 := h0.symm
      have hwj0 : w j = 0 := hw_supp j hj0
      rw [show (fun t : ℝ ↦ Real.negMulLog (lam j + t * w j)) = fun _ ↦ 0 by
        ext t; simp [hj0, hwj0], hwj0, mul_zero]
      exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · have hlin : HasDerivAt (fun t : ℝ ↦ lam j + t * w j) (w j) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (lam j)).fun_add
          ((hasDerivAt_id (0 : ℝ)).mul_const (w j))
      rw [show -(1 + Real.log (lam j)) * w j = (-Real.log (lam j) - 1) * w j by ring]
      simpa only [Function.comp_def, zero_mul, add_zero] using
        (Real.hasDerivAt_negMulLog (by simpa using hpos.ne')).comp (0 : ℝ) hlin
  simpa only [shannonEntropyVec_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j

lemma eventually_nonneg_line_support {N : ℕ}
    {lam : Fin N → ℝ} (hlam0 : ∀ j : Fin N, 0 ≤ lam j)
    {w : Fin N → ℝ} (hw_supp : ∀ j : Fin N, lam j = 0 → w j = 0) :
    ∀ᶠ t : ℝ in nhds 0, ∀ j : Fin N, 0 ≤ (lam + t • w) j := by
  rw [Filter.eventually_all]
  intro j
  rcases eq_or_lt_of_le (hlam0 j) with h0 | hpos
  · exact Filter.Eventually.of_forall fun t ↦ by simp [h0.symm, hw_supp j h0.symm]
  · have hc : ContinuousAt (fun t : ℝ ↦ (lam + t • w) j) 0 :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
    filter_upwards [hc.tendsto.eventually (eventually_gt_nhds (by simpa using hpos))] with t ht
    exact ht.le

lemma eq_inv_card_of_shannonEntropyVec_ge_log {N : ℕ} {I : Finset (Fin N)}
    (hI : I.Nonempty) {lam : Fin N → ℝ}
    (h0 : ∀ j : Fin N, 0 ≤ lam j) (hsupp : ∀ j : Fin N, j ∉ I → lam j = 0)
    (h1 : ∑ j : Fin N, lam j = 1) (hent : Real.log (I.card : ℝ) ≤ shannonEntropyVec lam) :
    (∀ j ∈ I, lam j = 1 / (I.card : ℝ)) ∧ shannonEntropyVec lam = Real.log (I.card : ℝ) := by
  set m : ℝ := (I.card : ℝ) with hm_def
  have hm_pos : 0 < m := Nat.cast_pos.mpr (Finset.card_pos.mpr hI)
  have hinv_pos : 0 < 1 / m := div_pos zero_lt_one hm_pos
  have hsumI : ∑ j ∈ I, lam j = 1 := by
    rw [← h1]
    exact Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ hsupp j hj
  have hentI : ∑ j ∈ I, Real.negMulLog (lam j) = shannonEntropyVec lam := by
    rw [shannonEntropyVec_def]
    refine Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ ?_
    rw [hsupp j hj, Real.negMulLog_zero]
  let d : Fin N → ℝ := fun j ↦
    -(1 + Real.log (1 / m)) * (lam j - 1 / m) -
      (Real.negMulLog (lam j) - Real.negMulLog (1 / m))
  have hd_nonneg : ∀ j ∈ I, 0 ≤ d j := fun j _ ↦ by
    have hconv := negMulLog_sub_le_linear hinv_pos (h0 j); dsimp only [d]; linarith
  have hneg_inv : Real.negMulLog (1 / m) = (1 / m) * Real.log m := by
    simp only [Real.negMulLog_def, one_div, Real.log_inv]; ring
  have hd_sum_eq : ∑ j ∈ I, d j = Real.log m - shannonEntropyVec lam := by
    have hlin0 : ∑ j ∈ I, (lam j - 1 / m) = 0 := by
      rw [Finset.sum_sub_distrib, hsumI, Finset.sum_const, nsmul_eq_mul, ← hm_def]
      field_simp [hm_pos.ne']; ring
    have hconst : ∑ _j ∈ I, Real.negMulLog (1 / m) = Real.log m := by
      rw [Finset.sum_const, nsmul_eq_mul, ← hm_def, hneg_inv]; field_simp [hm_pos.ne']
    simp only [d, Finset.sum_sub_distrib, ← Finset.mul_sum, hlin0, mul_zero, zero_sub,
      hentI, hconst]
    ring
  have hd_sum_zero : ∑ j ∈ I, d j = 0 := le_antisymm (by linarith) (Finset.sum_nonneg hd_nonneg)
  have hd_zero : ∀ j ∈ I, d j = 0 := (Finset.sum_eq_zero_iff_of_nonneg hd_nonneg).mp hd_sum_zero
  refine ⟨fun j hj ↦ ?_, by linarith⟩
  have hdj0 := hd_zero j hj
  rcases eq_or_lt_of_le (h0 j) with hzero | hpos
  · exfalso
    have hlog_inv : Real.log (1 / m) = -Real.log m := by simp [one_div]
    dsimp only [d] at hdj0
    rw [← hzero, Real.negMulLog_zero, hneg_inv, hlog_inv] at hdj0; linarith
  · by_contra hne
    have hdiv_ne : (1 / m) / lam j ≠ 1 := by
      rw [ne_eq, div_eq_one_iff_eq hpos.ne']; exact Ne.symm hne
    have hlog_lt := Real.log_lt_sub_one_of_pos (div_pos hinv_pos hpos) hdiv_ne
    rw [Real.log_div hinv_pos.ne' hpos.ne'] at hlog_lt
    have hmul := mul_lt_mul_of_pos_left hlog_lt hpos
    rw [show lam j * ((1 / m) / lam j - 1) = 1 / m - lam j by field_simp [hpos.ne']] at hmul
    dsimp only [d] at hdj0; simp only [Real.negMulLog_def] at hdj0; linarith

private lemma negMulLog_inv_add_ge_quad {m h : ℝ} (hm : 0 < m) (hh : |h| ≤ 1 / (2 * m)) :
    Real.negMulLog (1 / m) - (1 + Real.log (1 / m)) * h - m * h ^ 2 ≤
      Real.negMulLog (1 / m + h) := by
  let f : ℝ → ℝ := fun x ↦
    Real.negMulLog (1 / m + x) - Real.negMulLog (1 / m) + (1 + Real.log (1 / m)) * x + m * x ^ 2
  let f' : ℝ → ℝ := fun x ↦ -Real.log (1 / m + x) + Real.log (1 / m) + 2 * m * x
  have hinv_pos : 0 < 1 / m := div_pos zero_lt_one hm
  have hhalf_lt : 1 / (2 * m) < 1 / m := by rw [div_lt_div_iff₀ (by positivity) hm]; linarith
  have hderiv : ∀ x : ℝ, -(1 / (2 * m)) ≤ x → HasDerivAt f (f' x) x := fun x hx ↦ by
    have hx_pos : 0 < 1 / m + x := by linarith
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 / m + t) 1 x := by
      simpa using (hasDerivAt_const x (1 / m)).fun_add (hasDerivAt_id x)
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.negMulLog (1 / m + t))
        (-Real.log (1 / m + x) - 1) x := by
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_negMulLog hx_pos.ne').comp x hlin
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 + Real.log (1 / m)) * t) (1 + Real.log (1 / m)) x := by
      simpa using (hasDerivAt_id x).const_mul (1 + Real.log (1 / m))
    have h3 : HasDerivAt (fun t : ℝ ↦ m * t ^ 2) (2 * m * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul m using 1; ring
    convert ((h1.fun_sub (hasDerivAt_const x (Real.negMulLog (1 / m)))).fun_add h2).fun_add h3
      using 1
    dsimp only [f']; ring
  have hf0 : f 0 = 0 := by simp [f]
  have hh_bounds := abs_le.mp hh
  have hf_nonneg : 0 ≤ f h := by
    rcases lt_trichotomy h 0 with hneg | rfl | hpos
    · have hcont : ContinuousOn f (Set.Icc h 0) := fun x hx ↦
        (hderiv x (le_trans hh_bounds.1 hx.1)).differentiableAt.continuousAt.continuousWithinAt
      obtain ⟨c, ⟨hch, hc0⟩, hslope⟩ := exists_hasDerivAt_eq_slope f f' hneg hcont
        fun x hx ↦ hderiv x (le_trans hh_bounds.1 hx.1.le)
      have hc_ge : 1 / (2 * m) ≤ 1 / m + c := by
        have : 1 / m - 1 / (2 * m) = 1 / (2 * m) := by field_simp [hm.ne']; ring
        linarith [hh_bounds.1]
      have hc_pos : 0 < 1 / m + c := lt_of_lt_of_le (by positivity) hc_ge
      have hlog : Real.log (1 / m) - Real.log (1 / m + c) ≤ -2 * m * c := by
        rw [← Real.log_div hinv_pos.ne' hc_pos.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hinv_pos hc_pos)
        have h2 : (1 / m) / (1 / m + c) - 1 = (-c) / (1 / m + c) := by
          rw [div_sub_one hc_pos.ne']; ring
        have h3 := div_le_div_of_nonneg_left (show 0 ≤ -c by linarith) (by positivity) hc_ge
        have h4 : (-c) / (1 / (2 * m)) = -2 * m * c := by field_simp [hm.ne']
        linarith
      rw [hf0, zero_sub, zero_sub] at hslope
      have hdiv : (-f h) / (-h) ≤ 0 := by dsimp only [f'] at hslope; linarith
      rwa [neg_div_neg_eq, div_le_iff_of_neg hneg, zero_mul] at hdiv
    · simp [f]
    · have hcont : ContinuousOn f (Set.Icc 0 h) := fun x hx ↦
        (hderiv x (by linarith [hx.1, show (0 : ℝ) < 1 / (2 * m) by positivity]))
          |>.differentiableAt.continuousAt.continuousWithinAt
      obtain ⟨c, ⟨hc0, _⟩, hslope⟩ := exists_hasDerivAt_eq_slope f f' hpos hcont
        fun x hx ↦ hderiv x (by linarith [hx.1, show (0 : ℝ) < 1 / (2 * m) by positivity])
      have hc_pos : 0 < 1 / m + c := by linarith
      have hlog : Real.log (1 / m + c) - Real.log (1 / m) ≤ m * c := by
        rw [← Real.log_div hc_pos.ne' hinv_pos.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hc_pos hinv_pos)
        have h2 : (1 / m + c) / (1 / m) - 1 = m * c := by field_simp [hm.ne']; ring
        linarith
      rw [hf0, sub_zero, sub_zero] at hslope
      have hdiv : 0 ≤ f h / h := by dsimp only [f'] at hslope; nlinarith
      rwa [le_div_iff₀ hpos, zero_mul] at hdiv
  dsimp only [f] at hf_nonneg; linarith

private lemma abs_sqrt_inv_add_sub_linear_le {m h : ℝ} (hm : 0 < m) (hh : |h| ≤ 1 / (2 * m)) :
    |Real.sqrt (1 / m + h) - (Real.sqrt (1 / m) + (Real.sqrt m / 2) * h)| ≤
      (m * Real.sqrt m / 2) * h ^ 2 := by
  set a : ℝ := Real.sqrt (1 / m + h)
  set b : ℝ := Real.sqrt (1 / m)
  have h1m_pos : 0 < 1 / m := div_pos zero_lt_one hm
  have hmh_nonneg : 0 ≤ 1 / m + h := by
    have : 1 / (2 * m) < 1 / m := by rw [div_lt_div_iff₀ (by positivity) hm]; linarith
    linarith [(abs_le.mp hh).1]
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb_pos : 0 < b := Real.sqrt_pos.mpr h1m_pos
  have hab_pos : 0 < a + b := by linarith
  have hbm : b * Real.sqrt m = 1 := by
    rw [show b * Real.sqrt m = Real.sqrt ((1 / m) * m) from (Real.sqrt_mul h1m_pos.le m).symm,
      one_div_mul_cancel hm.ne', Real.sqrt_one]
  have hid : a - (b + (Real.sqrt m / 2) * h) = -h ^ 2 / (2 * b * (a + b) ^ 2) := by
    rw [eq_div_iff (show 2 * b * (a + b) ^ 2 ≠ 0 by positivity)]
    have hh_eq : h = a ^ 2 - b ^ 2 := by
      linarith [Real.sq_sqrt hmh_nonneg, Real.sq_sqrt h1m_pos.le]
    calc (a - (b + Real.sqrt m / 2 * h)) * (2 * b * (a + b) ^ 2)
        = (2 * b * (a - b) - (b * Real.sqrt m) * h) * (a + b) ^ 2 := by ring
      _ = -(a ^ 2 - b ^ 2) ^ 2 := by rw [hbm, hh_eq]; ring
      _ = -h ^ 2 := by rw [← hh_eq]
  rw [hid, abs_div, abs_neg, abs_of_nonneg (sq_nonneg h),
    abs_of_pos (show 0 < 2 * b * (a + b) ^ 2 by positivity),
    div_le_iff₀ (show 0 < 2 * b * (a + b) ^ 2 by positivity)]
  have hfac : 1 ≤ m * Real.sqrt m / 2 * (2 * b * (a + b) ^ 2) := by
    rw [show m * Real.sqrt m / 2 * (2 * b * (a + b) ^ 2) =
        m * (b * Real.sqrt m) * (a + b) ^ 2 by ring, hbm, mul_one]
    have hmb : m * b ^ 2 = 1 := by rw [Real.sq_sqrt h1m_pos.le, mul_one_div_cancel hm.ne']
    nlinarith [show b ^ 2 ≤ (a + b) ^ 2 by nlinarith]
  nlinarith [sq_nonneg h]

lemma shannonEntropyVec_eq_log_card_of_const_on_support {N : ℕ} {I : Finset (Fin N)}
    (hI_pos : 0 < I.card) {lam : Fin N → ℝ} (hlam1 : ∑ j : Fin N, lam j = 1)
    (hsupp : ∀ j : Fin N, j ∉ I → lam j = 0) {c : ℝ} (hconst : ∀ j ∈ I, lam j = c) :
    shannonEntropyVec lam = Real.log (I.card : ℝ) := by
  have hm_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI_pos
  have hsumI : ∑ j ∈ I, lam j = 1 := by
    rw [← hlam1]; exact Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ hsupp j hj
  have hc : c = 1 / (I.card : ℝ) := by
    rw [Finset.sum_congr rfl fun j hj ↦ hconst j hj, Finset.sum_const, nsmul_eq_mul] at hsumI
    field_simp [hm_pos.ne']; linarith
  have hsub : ∑ j : Fin N, Real.negMulLog (lam j) = ∑ j ∈ I, Real.negMulLog (lam j) :=
    (Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ by
      rw [hsupp j hj, Real.negMulLog_zero]).symm
  rw [shannonEntropyVec_def, hsub, Finset.sum_congr rfl fun j hj ↦ by rw [hconst j hj, hc],
    Finset.sum_const, nsmul_eq_mul]
  simp only [Real.negMulLog_def, one_div, Real.log_inv]; field_simp [hm_pos.ne']

lemma kkt_lambda_active_on_support {N : ℕ}
    {KA KB : Matrix (Fin N) (Fin N) ℂ} {s : ℝ}
    {lam : Fin N → ℝ} (hlam0 : ∀ j : Fin N, 0 ≤ lam j) (hlam1 : ∑ j : Fin N, lam j = 1)
    (hs_eq : s = shannonEntropyVec lam)
    {I : Finset (Fin N)} (hI_def : I = Finset.univ.filter (fun j : Fin N ↦ 0 < lam j))
    (hI_pos : 0 < I.card) (hs_lt_I : s < Real.log (I.card : ℝ))
    (UA UB : Matrix.unitaryGroup (Fin N) ℂ)
    (hmax_lam : ∀ᶠ mu : Fin N → ℝ in nhds lam,
      (∀ j : Fin N, 0 ≤ mu j) → ∑ j : Fin N, mu j = 1 → s ≤ shannonEntropyVec mu →
      schmidtEnergyObj KA KB mu UA.1 UB.1 ≤ schmidtEnergyObj KA KB lam UA.1 UB.1) :
    ∃ (nu xi : ℝ), 0 ≤ xi ∧
      ∀ j : Fin N, 0 < lam j →
        euclidGradLambda KA KB lam UA.1 UB.1 j = nu - 0 + xi * (1 + Real.log (lam j)) := by
  classical
  let g : Fin N → ℝ := euclidGradLambda KA KB lam UA.1 UB.1
  let a : Fin N → ℝ := fun j ↦ -(1 + Real.log (lam j))
  let e : Fin I.card ≃ I := I.equivFin.symm
  let gI : Fin I.card → ℝ := fun k ↦ g (e k).1
  let aI : Fin I.card → ℝ := fun k ↦ a (e k).1
  let extVec : (Fin I.card → ℝ) → (Fin N → ℝ) := fun v j ↦
    if hj : j ∈ I then v (e.symm ⟨j, hj⟩) else 0
  have hext_supp : ∀ (v : Fin I.card → ℝ) (j : Fin N), lam j = 0 → extVec v j = 0 := by
    intro v j hj0; have hnot : j ∉ I := by rw [hI_def]; simp [hj0]
    simp [extVec, hnot]
  have hext_sum : ∀ (f : Fin N → ℝ) (v : Fin I.card → ℝ),
      ∑ j : Fin N, f j * extVec v j = ∑ k : Fin I.card, f (e k).1 * v k := fun f v ↦ by
    have hsub : ∑ j : Fin N, f j * extVec v j = ∑ j ∈ I, f j * extVec v j :=
      (Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ by simp [extVec, hj]).symm
    rw [hsub, ← Finset.sum_attach I]
    refine Fintype.sum_equiv e.symm _ _ fun x ↦ by simp [extVec, x.2]
  have hext_sum1 : ∀ v : Fin I.card → ℝ, ∑ j : Fin N, extVec v j = ∑ k : Fin I.card, v k :=
    fun v ↦ by simpa using hext_sum (fun _ ↦ 1) v
  let k0 : Fin I.card := ⟨0, hI_pos⟩
  have hmem_pos : ∀ j : Fin N, j ∈ I → 0 < lam j := fun j hj ↦ by
    rw [hI_def] at hj; exact (Finset.mem_filter.mp hj).2
  have hnot_mem_zero : ∀ j : Fin N, j ∉ I → lam j = 0 := fun j hj ↦ by
    rw [hI_def] at hj; exact le_antisymm (not_lt.mp (by simpa using hj)) (hlam0 j)
  have hnot_const : ¬ ∀ k : Fin I.card, aI k = aI k0 := fun hconst ↦ by
    have hlam_eq : ∀ j ∈ I, lam j = lam (e k0).1 := fun j hj ↦ by
      have ha := hconst (e.symm ⟨j, hj⟩)
      have hlog : Real.log (lam j) = Real.log (lam (e k0).1) := by
        dsimp only [aI, a] at ha
        simpa using (show Real.log (lam (e (e.symm ⟨j, hj⟩)).1) = Real.log (lam (e k0).1) by
          linarith)
      exact Real.log_injOn_pos (hmem_pos j hj) (hmem_pos (e k0).1 (e k0).2) hlog
    have hent_eq := shannonEntropyVec_eq_log_card_of_const_on_support hI_pos hlam1 hnot_mem_zero
      hlam_eq
    linarith
  obtain ⟨k1, hk1⟩ : ∃ k1 : Fin I.card, aI k1 ≠ aI k0 := by
    by_contra hno; exact hnot_const fun k ↦ by by_contra hne; exact hno ⟨k, hne⟩
  have hadiff0 : aI k1 - aI k0 ≠ 0 := sub_ne_zero.mpr hk1
  let w₀ : Fin I.card → ℝ := (aI k1 - aI k0)⁻¹ • (Pi.single k1 1 - Pi.single k0 1)
  have hw₀1 : ∑ k : Fin I.card, w₀ k = 0 := by simp [w₀, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hw₀a : ∑ k : Fin I.card, aI k * w₀ k = 1 := by
    simp only [w₀, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [show aI k1 * (aI k1 - aI k0)⁻¹ - aI k0 * (aI k1 - aI k0)⁻¹ =
        (aI k1 - aI k0) * (aI k1 - aI k0)⁻¹ by ring]
    exact mul_inv_cancel₀ hadiff0
  have hdir_nonpos : ∀ (v : Fin I.card → ℝ) (ε : ℝ),
      ∑ k : Fin I.card, v k = 0 → ∑ k : Fin I.card, aI k * v k = 0 → 0 < ε →
      ∑ k : Fin I.card, gI k * (v + ε • w₀) k ≤ 0 := fun v ε hv1 hva hε ↦ by
    set u := v + ε • w₀
    set w := extVec u
    have hw_supp : ∀ j : Fin N, lam j = 0 → w j = 0 := hext_supp u
    have hw1 : ∑ j : Fin N, w j = 0 := by
      rw [hext_sum1]; simp [u, Finset.sum_add_distrib, ← Finset.mul_sum, hv1, hw₀1]
    have hwa : ∑ j : Fin N, a j * w j = ε := by
      rw [hext_sum]
      simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      have h2 : ∑ k : Fin I.card, aI k * (ε * w₀ k) = ε * ∑ k : Fin I.card, aI k * w₀ k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      change ∑ k : Fin I.card, aI k * v k + ∑ k : Fin I.card, aI k * (ε * w₀ k) = ε
      rw [hva, zero_add, h2, hw₀a, mul_one]
    have hd_ent : HasDerivAt (fun t : ℝ ↦ shannonEntropyVec (lam + t • w)) ε 0 := by
      simpa only [a, hwa] using hasDerivAt_shannonEntropyVec_support hlam0 hw_supp
    have hslope_ent := (hasDerivAt_iff_tendsto_slope.mp hd_ent).mono_left
      (nhdsWithin_mono 0 fun _ (hx : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hx.out)
    have hent_pos_ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        s ≤ shannonEntropyVec (lam + t • w) := by
      filter_upwards [hslope_ent.eventually (eventually_gt_nhds hε),
        self_mem_nhdsWithin] with t hgt (ht0 : t ∈ Set.Ioi 0)
      have hpos_t : 0 < t := ht0.out
      rw [slope_def_field, sub_zero, zero_smul, add_zero] at hgt
      have hmul := mul_pos hgt hpos_t
      rw [div_mul_cancel₀ _ hpos_t.ne'] at hmul; linarith
    have hline_cont : ContinuousAt (fun t : ℝ ↦ lam + t • w) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hobj_le_ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        schmidtEnergyObj KA KB (lam + t • w) UA.1 UB.1 ≤
          schmidtEnergyObj KA KB lam UA.1 UB.1 := by
      have hpull_w := hline_cont.tendsto.eventually (by simpa using hmax_lam)
      filter_upwards [nhdsWithin_le_nhds hpull_w,
        nhdsWithin_le_nhds (eventually_nonneg_line_support hlam0 hw_supp),
        hent_pos_ev] with t hm hp he
      exact hm hp (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hlam1, hw1, mul_zero, add_zero]) he
    have hd_obj := hasDerivAt_schmidtEnergyObj_lambda_support KA KB hlam0 UA UB hw_supp
    have hslope_obj := (hasDerivAt_iff_tendsto_slope.mp hd_obj).mono_left
      (nhdsWithin_mono 0 fun _ (hx : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hx.out)
    have hle_w : ∑ j : Fin N, g j * w j ≤ 0 := by
      refine le_of_tendsto hslope_obj ?_
      filter_upwards [hobj_le_ev, self_mem_nhdsWithin] with t hle (ht0 : t ∈ Set.Ioi 0)
      rw [slope_def_field, sub_zero, zero_smul, add_zero]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) ht0.out.le
    simpa only [w, gI, hext_sum] using hle_w
  have hw0_nonpos : ∑ k : Fin I.card, gI k * w₀ k ≤ 0 := by
    simpa using hdir_nonpos 0 1 (by simp) (by simp) zero_lt_one
  have hker_half : ∀ u : Fin I.card → ℝ,
      ∑ k : Fin I.card, u k = 0 → ∑ k : Fin I.card, aI k * u k = 0 →
      ∑ k : Fin I.card, gI k * u k ≤ 0 := fun u hu1 hua ↦ by
    set C : ℝ := -∑ k : Fin I.card, gI k * w₀ k
    have hC1 : 0 < C + 1 := by linarith [neg_nonneg.mpr hw0_nonpos]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := δ / (C + 1)
    have hdir := hdir_nonpos u ε hu1 hua (div_pos hδ hC1)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib] at hdir
    rw [show ∑ k : Fin I.card, gI k * (ε * w₀ k) = ε * ∑ k : Fin I.card, gI k * w₀ k by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring] at hdir
    have hepsC_le : ε * C ≤ δ := by
      dsimp only [ε]; rw [div_mul_eq_mul_div,
        div_le_iff₀ hC1]; nlinarith [neg_nonneg.mpr hw0_nonpos]
    dsimp only [C] at hdir hepsC_le; linarith
  have hker_active : ∀ v : Fin I.card → ℝ,
      ∑ k : Fin I.card, v k = 0 → ∑ k : Fin I.card, aI k * v k = 0 →
      ∑ k : Fin I.card, gI k * v k = 0 := fun v hv1 hva ↦ by
    refine le_antisymm (hker_half v hv1 hva) ?_
    have hle_neg := hker_half (-v) (by simp [Finset.sum_neg_distrib, hv1])
      (by simp [mul_neg, Finset.sum_neg_distrib, hva])
    simpa only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_nonpos] using hle_neg
  obtain ⟨nu, xi_raw, hlin⟩ := exists_two_functional_multiplier gI aI hker_active
  have hxi_nonneg : 0 ≤ -xi_raw := by
    have hsum_w0 : ∑ k : Fin I.card, gI k * w₀ k = xi_raw := by
      simp_rw [hlin]
      simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hw₀1, mul_zero, zero_add]
      rw [show ∑ k : Fin I.card, xi_raw * aI k * w₀ k = xi_raw * ∑ k : Fin I.card, aI k * w₀ k by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring, hw₀a, mul_one]
    linarith
  refine ⟨nu, -xi_raw, hxi_nonneg, fun j hj_pos ↦ ?_⟩
  have hjI : j ∈ I := by rw [hI_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_pos⟩
  have h1 := hlin (e.symm ⟨j, hjI⟩)
  dsimp only [gI, aI, g, a] at h1; simp only [Equiv.apply_symm_apply] at h1; linarith

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {l : Filter ℝ}
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds 0)) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [add_zero] using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def uniformPerturbDelta (m ε : ℝ) : ℝ :=
  Real.sqrt (ε * Real.log (1 / ε) / (4 * m))

private def uniformPerturb {N : ℕ} (lam : Fin N → ℝ) (m : ℝ)
    (k₀ i₁ i₂ : Fin N) (ε : ℝ) (j : Fin N) : ℝ :=
  let δ := uniformPerturbDelta m ε
  if j = k₀ then ε
  else if j = i₁ then 1 / m + (δ - ε / 2)
  else if j = i₂ then 1 / m + (-δ - ε / 2)
  else lam j

private lemma sum_uniformPerturb_sub {N : ℕ} {lam : Fin N → ℝ} {m : ℝ}
    {k₀ i₁ i₂ : Fin N} (hk₀_ne1 : k₀ ≠ i₁) (hk₀_ne2 : k₀ ≠ i₂) (hne : i₁ ≠ i₂)
    (hlam_k₀ : lam k₀ = 0) (hlam_i₁ : lam i₁ = 1 / m) (hlam_i₂ : lam i₂ = 1 / m)
    (f : ℝ → ℝ) (hf0 : f 0 = 0) (ε : ℝ) :
    ∑ j : Fin N, (f (uniformPerturb lam m k₀ i₁ i₂ ε j) - f (lam j)) =
      f ε +
      (f (1 / m + (uniformPerturbDelta m ε - ε / 2)) - f (1 / m)) +
      (f (1 / m + (-uniformPerturbDelta m ε - ε / 2)) - f (1 / m)) := by
  have hterm : ∀ j : Fin N, f (uniformPerturb lam m k₀ i₁ i₂ ε j) - f (lam j) =
      (if j = k₀ then f ε else 0) +
      (if j = i₁ then f (1 / m + (uniformPerturbDelta m ε - ε / 2)) - f (1 / m) else 0) +
      (if j = i₂ then f (1 / m + (-uniformPerturbDelta m ε - ε / 2)) - f (1 / m) else 0) := by
    intro j; dsimp only [uniformPerturb]
    by_cases hjk : j = k₀
    · rw [hjk]; simp only [hk₀_ne1, hk₀_ne2, ↓reduceIte, hlam_k₀, hf0]; ring
    · by_cases hj1 : j = i₁
      · rw [hj1]; simp only [hk₀_ne1.symm, hne, ↓reduceIte, hlam_i₁]; ring
      · by_cases hj2 : j = i₂
        · rw [hj2]; simp only [hk₀_ne2.symm, hne.symm, ↓reduceIte, hlam_i₂]; ring
        · simp only [hjk, hj1, hj2, ↓reduceIte]; ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma tendsto_sqrt_rem_div {m : ℝ} (hm : 0 < m) {lF : Filter ℝ}
    {h δ : ℝ → ℝ} (hδ_pos : ∀ᶠ ε in lF, 0 < δ ε)
    (hh_zero : Filter.Tendsto h lF (nhds 0))
    {c : ℝ} (hh_div : Filter.Tendsto (fun ε ↦ h ε / δ ε) lF (nhds c)) :
    Filter.Tendsto
      (fun ε ↦ (Real.sqrt (1 / m + h ε) -
        (Real.sqrt (1 / m) + (Real.sqrt m / 2) * h ε)) / δ ε) lF (nhds 0) := by
  have ha1 : Filter.Tendsto (fun ε ↦ |h ε|) lF (nhds 0) := by
    simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp hh_zero
  have hb_ev : ∀ᶠ ε in lF, |h ε| ≤ 1 / (2 * m) := by
    filter_upwards [ha1.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < 1 / (2 * m)))]
      with ε hε; exact hε.le
  refine squeeze_zero_norm' (a := fun ε ↦ (m * Real.sqrt m / 2) * |h ε| * |h ε / δ ε|) ?_ ?_
  · filter_upwards [hδ_pos, hb_ev] with ε hδp hb
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hδp]
    have hsq := abs_sqrt_inv_add_sub_linear_le hm hb
    rw [show (h ε) ^ 2 = |h ε| * |h ε| by rw [← sq_abs, sq]] at hsq
    calc |Real.sqrt (1 / m + h ε) - (Real.sqrt (1 / m) + Real.sqrt m / 2 * h ε)| / δ ε
        ≤ ((m * Real.sqrt m / 2) * (|h ε| * |h ε|)) / δ ε :=
          div_le_div_of_nonneg_right hsq hδp.le
      _ = (m * Real.sqrt m / 2) * |h ε| * |h ε / δ ε| := by rw [abs_div, abs_of_pos hδp]; ring
  · have ha2 := (continuous_abs.tendsto c).comp hh_div
    simpa only [Function.comp_def, mul_zero, zero_mul] using ((tendsto_const_nhds.mul ha1).mul ha2)

private lemma uniformPerturb_limits {m : ℝ} (hm : 0 < m) :
    let lF : Filter ℝ := nhdsWithin 0 (Set.Ioi 0)
    let δ : ℝ → ℝ := uniformPerturbDelta m
    Filter.Tendsto (fun ε : ℝ ↦ Real.log (1 / ε)) lF Filter.atTop ∧
    Filter.Tendsto (fun ε : ℝ ↦ ε) lF (nhds 0) ∧ Filter.Tendsto δ lF (nhds 0) ∧
    (∀ᶠ ε : ℝ in lF, 0 < δ ε) ∧ Filter.Tendsto (fun ε : ℝ ↦ Real.sqrt ε / δ ε) lF (nhds 0) ∧
    Filter.Tendsto (fun ε : ℝ ↦ ε / δ ε) lF (nhds 0) ∧
    Filter.Tendsto (fun ε : ℝ ↦ (δ ε - ε / 2) / δ ε) lF (nhds 1) ∧
    Filter.Tendsto (fun ε : ℝ ↦ (-δ ε - ε / 2) / δ ε) lF (nhds (-1)) := by
  let lF : Filter ℝ := nhdsWithin 0 (Set.Ioi 0)
  have hL_top : Filter.Tendsto (fun ε : ℝ ↦ Real.log (1 / ε)) lF Filter.atTop := by
    simpa only [Function.comp_def, one_div] using
      Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hid0 : Filter.Tendsto (fun ε : ℝ ↦ ε) lF (nhds 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  have heL0 : Filter.Tendsto (fun ε : ℝ ↦ ε * Real.log (1 / ε)) lF (nhds 0) := by
    have h0 : Filter.Tendsto Real.negMulLog lF (nhds 0) := by
      simpa only [Real.negMulLog_zero] using
        (Real.continuous_negMulLog.tendsto 0).mono_left nhdsWithin_le_nhds
    refine h0.congr' (Filter.Eventually.of_forall fun ε ↦ ?_)
    simp only [Real.negMulLog_def, one_div, Real.log_inv, mul_neg, neg_mul]
  have hδ0 : Filter.Tendsto (uniformPerturbDelta m) lF (nhds 0) := by
    have hdiv : Filter.Tendsto (fun ε : ℝ ↦ ε * Real.log (1 / ε) / (4 * m)) lF (nhds 0) := by
      simpa only [zero_div] using heL0.div_const (4 * m)
    exact (show Filter.Tendsto (fun ε : ℝ ↦ Real.sqrt (ε * Real.log (1 / ε) / (4 * m))) lF
      (nhds 0) by simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hdiv)
  have hεp : ∀ᶠ ε : ℝ in lF, 0 < ε := self_mem_nhdsWithin
  have hLp : ∀ᶠ ε : ℝ in lF, 0 < Real.log (1 / ε) := hL_top.eventually_gt_atTop 0
  have hδp : ∀ᶠ ε : ℝ in lF, 0 < uniformPerturbDelta m ε := by
    filter_upwards [hεp, hLp] with ε hε hL; exact Real.sqrt_pos.mpr (by positivity)
  have hsq_div : Filter.Tendsto
      (fun ε : ℝ ↦ Real.sqrt ε / uniformPerturbDelta m ε) lF (nhds 0) := by
    have hlim : Filter.Tendsto (fun ε : ℝ ↦ Real.sqrt (4 * m / Real.log (1 / ε))) lF (nhds 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_nhds.div_atTop hL_top)
    refine hlim.congr' ?_
    filter_upwards [hεp, hLp] with ε hε hL
    have hdp : 0 < uniformPerturbDelta m ε := Real.sqrt_pos.mpr (by positivity)
    have hsq : (Real.sqrt (4 * m / Real.log (1 / ε))) ^ 2 =
        (Real.sqrt ε / uniformPerturbDelta m ε) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt hε.le,
        uniformPerturbDelta, Real.sq_sqrt (by positivity)]
      field_simp [hε.ne', hL.ne', hm.ne']
    nlinarith [Real.sqrt_nonneg (4 * m / Real.log (1 / ε)), div_nonneg (Real.sqrt_nonneg ε) hdp.le]
  have he_div : Filter.Tendsto (fun ε : ℝ ↦ ε / uniformPerturbDelta m ε) lF (nhds 0) := by
    have hs0 : Filter.Tendsto (fun ε : ℝ ↦ Real.sqrt ε) lF (nhds 0) := by
      simpa only [Function.comp_def,
        Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hid0
    refine (show Filter.Tendsto (fun ε : ℝ ↦ Real.sqrt ε * (Real.sqrt ε / uniformPerturbDelta m ε))
        lF (nhds 0) by simpa only [zero_mul] using hs0.mul hsq_div).congr' ?_
    filter_upwards [hεp] with ε hε; rw [mul_div_assoc', Real.mul_self_sqrt hε.le]
  have hh1 : Filter.Tendsto
      (fun ε : ℝ ↦ (uniformPerturbDelta m ε - ε / 2) / uniformPerturbDelta m ε) lF (nhds 1) := by
    refine (show Filter.Tendsto (fun ε : ℝ ↦ 1 - (ε / uniformPerturbDelta m ε) / 2) lF (nhds 1) by
      simpa only [zero_div, sub_zero] using tendsto_const_nhds.sub (he_div.div_const 2)).congr' ?_
    filter_upwards [hδp] with ε hdp; field_simp [hdp.ne']
  have hh2 : Filter.Tendsto
      (fun ε : ℝ ↦ (-uniformPerturbDelta m ε -
        ε / 2) / uniformPerturbDelta m ε) lF (nhds (-1)) := by
    refine (show Filter.Tendsto (fun ε : ℝ ↦ -1 - (ε / uniformPerturbDelta m ε) / 2) lF (nhds (-1))
      by simpa only [zero_div,
        sub_zero] using tendsto_const_nhds.sub (he_div.div_const 2)).congr' ?_
    filter_upwards [hδp] with ε hdp; field_simp [hdp.ne']
  exact ⟨hL_top, hid0, hδ0, hδp, hsq_div, he_div, hh1, hh2⟩

private lemma uniformPerturb_feasible_ev {N : ℕ} {lam : Fin N → ℝ} {m : ℝ}
    (hm : 0 < m) (hlam0 : ∀ j : Fin N, 0 ≤ lam j) (hlam1 : ∑ j : Fin N, lam j = 1)
    {k₀ i₁ i₂ : Fin N} (hk₀_ne1 : k₀ ≠ i₁) (hk₀_ne2 : k₀ ≠ i₂) (hne : i₁ ≠ i₂)
    (hlam_k₀ : lam k₀ = 0) (hlam_i₁ : lam i₁ = 1 / m) (hlam_i₂ : lam i₂ = 1 / m) :
    let lF : Filter ℝ := nhdsWithin 0 (Set.Ioi 0)
    Filter.Tendsto (uniformPerturb lam m k₀ i₁ i₂) lF (nhds lam) ∧
    (∀ᶠ ε : ℝ in lF, ∀ j : Fin N, 0 ≤ uniformPerturb lam m k₀ i₁ i₂ ε j) ∧
    (∀ ε : ℝ, ∑ j : Fin N, uniformPerturb lam m k₀ i₁ i₂ ε j = 1) ∧
    (∀ᶠ ε : ℝ in lF, shannonEntropyVec lam ≤
      shannonEntropyVec (uniformPerturb lam m k₀ i₁ i₂ ε)) := by
  let lF : Filter ℝ := nhdsWithin 0 (Set.Ioi 0)
  let δ := uniformPerturbDelta m
  let h₁ : ℝ → ℝ := fun ε ↦ δ ε - ε / 2
  let h₂ : ℝ → ℝ := fun ε ↦ -δ ε - ε / 2
  obtain ⟨hL_top, hid0, hδ0, _, _, _, _, _⟩ := uniformPerturb_limits hm
  have hh₁0 : Filter.Tendsto h₁ lF (nhds 0) := by
    simpa only [h₁, zero_div, sub_zero] using hδ0.sub (hid0.div_const 2)
  have hh₂0 : Filter.Tendsto h₂ lF (nhds 0) := by
    simpa only [h₂, neg_zero, zero_div, sub_zero] using hδ0.neg.sub (hid0.div_const 2)
  have hbound : ∀ {f : ℝ → ℝ}, Filter.Tendsto f lF (nhds 0) →
      ∀ᶠ ε : ℝ in lF, |f ε| ≤ 1 / (2 * m) := fun {f} hf ↦ by
    have ha : Filter.Tendsto (fun ε ↦ |f ε|) lF (nhds 0) := by
      simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp hf
    filter_upwards [ha.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < 1 / (2 * m)))]
      with ε h; exact h.le
  have h1b_ev := hbound hh₁0
  have h2b_ev := hbound hh₂0
  have htend : Filter.Tendsto (uniformPerturb lam m k₀ i₁ i₂) lF (nhds lam) := by
    rw [tendsto_pi_nhds]; intro j
    by_cases hjk : j = k₀
    · rw [hjk]; simpa only [uniformPerturb, ↓reduceIte, hlam_k₀] using hid0
    · by_cases hj1 : j = i₁
      · rw [hj1]; simpa only [uniformPerturb, hk₀_ne1.symm, ↓reduceIte, hlam_i₁, add_zero] using
          tendsto_const_nhds.add hh₁0
      · by_cases hj2 : j = i₂
        · rw [hj2]; simpa only [uniformPerturb, hk₀_ne2.symm, hne.symm, ↓reduceIte,
            hlam_i₂, add_zero] using tendsto_const_nhds.add hh₂0
        · simp only [uniformPerturb, hjk, hj1, hj2, ↓reduceIte]; exact tendsto_const_nhds
  have hnn_ev : ∀ᶠ ε : ℝ in lF, ∀ j : Fin N, 0 ≤ uniformPerturb lam m k₀ i₁ i₂ ε j := by
    filter_upwards [self_mem_nhdsWithin, h1b_ev, h2b_ev] with ε (hε : 0 < ε) h1b h2b j
    have hlt_half : 1 / (2 * m) < 1 / m := by rw [div_lt_div_iff₀ (by positivity) hm]; linarith
    dsimp only [uniformPerturb]
    by_cases hjk : j = k₀
    · simp only [hjk, ↓reduceIte]; exact hε.le
    · simp only [hjk, ↓reduceIte]
      by_cases hj1 : j = i₁
      · simp only [hj1, ↓reduceIte]; dsimp only [h₁, δ] at h1b; linarith [(abs_le.mp h1b).1]
      · simp only [hj1, ↓reduceIte]
        by_cases hj2 : j = i₂
        · simp only [hj2, ↓reduceIte]; dsimp only [h₂, δ] at h2b; linarith [(abs_le.mp h2b).1]
        · simp only [hj2, ↓reduceIte]; exact hlam0 j
  have hsum : ∀ ε : ℝ, ∑ j : Fin N, uniformPerturb lam m k₀ i₁ i₂ ε j = 1 := fun ε ↦ by
    have h := sum_uniformPerturb_sub hk₀_ne1 hk₀_ne2 hne hlam_k₀ hlam_i₁ hlam_i₂ id rfl ε
    simp only [id_eq, Finset.sum_sub_distrib] at h; linarith
  have hent_ev : ∀ᶠ ε : ℝ in lF,
      shannonEntropyVec lam ≤ shannonEntropyVec (uniformPerturb lam m k₀ i₁ i₂ ε) := by
    have hbig : ∀ᶠ ε : ℝ in lF, 2 * Real.log m + m * ε < Real.log (1 / ε) := by
      have hneg : Filter.Tendsto (fun ε : ℝ ↦ -(m * ε)) lF (nhds 0) := by
        simpa only [mul_zero, neg_zero] using (hid0.const_mul m).neg
      have hlin : Filter.Tendsto (fun ε : ℝ ↦ Real.log (1 / ε) - m * ε) lF Filter.atTop := by
        simpa only [sub_eq_add_neg] using hL_top.atTop_add hneg
      filter_upwards [hlin.eventually_gt_atTop (2 * Real.log m)] with ε h; linarith
    filter_upwards [self_mem_nhdsWithin, hL_top.eventually_gt_atTop 0, h1b_ev, h2b_ev, hbig]
      with ε (hε : 0 < ε) hL h1b h2b hbig
    have hdiff : shannonEntropyVec (uniformPerturb lam m k₀ i₁ i₂ ε) - shannonEntropyVec lam =
        Real.negMulLog ε +
          (Real.negMulLog (1 / m + h₁ ε) - Real.negMulLog (1 / m)) +
          (Real.negMulLog (1 / m + h₂ ε) - Real.negMulLog (1 / m)) := by
      simp only [shannonEntropyVec_def, ← Finset.sum_sub_distrib]
      exact sum_uniformPerturb_sub hk₀_ne1 hk₀_ne2 hne hlam_k₀ hlam_i₁ hlam_i₂
        Real.negMulLog Real.negMulLog_zero ε
    have hb1 := negMulLog_inv_add_ge_quad hm h1b
    have hb2 := negMulLog_inv_add_ge_quad hm h2b
    have hneg_e : Real.negMulLog ε = ε * Real.log (1 / ε) := by
      simp only [Real.negMulLog_def, one_div, Real.log_inv]; ring
    have hδ_sq : (δ ε) ^ 2 = ε * Real.log (1 / ε) / (4 * m) := Real.sq_sqrt (by positivity)
    have hquad : m * (h₁ ε) ^ 2 + m * (h₂ ε) ^ 2 =
        (1 / 2) * (ε * Real.log (1 / ε)) + m * ε ^ 2 / 2 := by
      have hsq : (h₁ ε) ^ 2 + (h₂ ε) ^ 2 = 2 * (δ ε) ^ 2 + ε ^ 2 / 2 := by dsimp only [h₁, h₂]; ring
      calc m * (h₁ ε) ^ 2 + m * (h₂ ε) ^ 2 = m * ((h₁ ε) ^ 2 + (h₂ ε) ^ 2) := by ring
        _ = m * (2 * (ε * Real.log (1 / ε) / (4 * m)) + ε ^ 2 / 2) := by rw [hsq, hδ_sq]
        _ = (1 / 2) * (ε * Real.log (1 / ε)) + m * ε ^ 2 / 2 := by field_simp [hm.ne']; ring
    have hlin : -(1 + Real.log (1 / m)) * h₁ ε + -(1 + Real.log (1 / m)) * h₂ ε =
        ε * (1 - Real.log m) := by
      rw [show Real.log (1 / m) = -Real.log m by simp [one_div]]; dsimp only [h₁, h₂]; ring
    have hlb : (1 / 2) * ε * (Real.log (1 / ε) - 2 * Real.log m - m * ε) + ε ≤
        shannonEntropyVec (uniformPerturb lam m k₀ i₁ i₂ ε) - shannonEntropyVec lam := by linarith
    nlinarith
  exact ⟨htend, hnn_ev, hsum, hent_ev⟩

lemma euclidGradLambda_le_on_uniform_support_of_local_max {N : ℕ}
    {KA KB : Matrix (Fin N) (Fin N) ℂ} {lam : Fin N → ℝ}
    (hlam0 : ∀ j : Fin N, 0 ≤ lam j) (hlam1 : ∑ j : Fin N, lam j = 1)
    (UA UB : Matrix.unitaryGroup (Fin N) ℂ)
    {I : Finset (Fin N)} (hI_def : I = Finset.univ.filter (fun j : Fin N ↦ 0 < lam j))
    (hI_unif : ∀ j ∈ I, lam j = 1 / (I.card : ℝ)) (hI_lt : I.card < N)
    (hmax_lam : ∀ᶠ mu : Fin N → ℝ in nhds lam,
      (∀ j : Fin N, 0 ≤ mu j) → ∑ j : Fin N, mu j = 1 →
      shannonEntropyVec lam ≤ shannonEntropyVec mu →
      schmidtEnergyObj KA KB mu UA.1 UB.1 ≤ schmidtEnergyObj KA KB lam UA.1 UB.1)
    {i₁ i₂ : Fin N} (hi₁ : i₁ ∈ I) (hi₂ : i₂ ∈ I) (hne : i₁ ≠ i₂) :
    euclidGradLambda KA KB lam UA.1 UB.1 i₁ ≤ euclidGradLambda KA KB lam UA.1 UB.1 i₂ := by
  classical
  by_contra hlt; push Not at hlt
  let g : Fin N → ℝ := euclidGradLambda KA KB lam UA.1 UB.1
  have hdg_pos : 0 < g i₁ - g i₂ := sub_pos.mpr hlt
  set m : ℝ := (I.card : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₁, hi₁⟩)
  have hinv_pos : 0 < 1 / m := div_pos zero_lt_one hm_pos
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin N, k₀ ∉ I := by
    by_contra hall; push Not at hall
    have : N ≤ I.card := by simpa using Finset.card_le_card (fun j (_ : j ∈ Finset.univ) ↦ hall j)
    omega
  have hlam_k₀ : lam k₀ = 0 := by
    rw [hI_def] at hk₀; exact le_antisymm (not_lt.mp (by simpa using hk₀)) (hlam0 k₀)
  have hlam_i₁ : lam i₁ = 1 / m := hI_unif i₁ hi₁
  have hlam_i₂ : lam i₂ = 1 / m := hI_unif i₂ hi₂
  have hk₀_ne1 : k₀ ≠ i₁ := fun h ↦ hk₀ (h ▸ hi₁)
  have hk₀_ne2 : k₀ ≠ i₂ := fun h ↦ hk₀ (h ▸ hi₂)
  let lF : Filter ℝ := nhdsWithin 0 (Set.Ioi 0)
  let δ := uniformPerturbDelta m
  let lam' := uniformPerturb lam m k₀ i₁ i₂
  obtain ⟨_, hid0, hδ0, hδp, hsq_div, he_div, hh1_div, hh2_div⟩ := uniformPerturb_limits hm_pos
  obtain ⟨hlam'_t, hlam'_nn, hlam'_sum, hent_ev⟩ := uniformPerturb_feasible_ev hm_pos hlam0 hlam1
    hk₀_ne1 hk₀_ne2 hne hlam_k₀ hlam_i₁ hlam_i₂
  let c : Fin N → Fin N → ℝ := fun i j ↦ (rotatedObs UA.1 KA i j * rotatedObs UB.1 KB j i).re
  let u : Fin N → ℝ := fun i ↦ Real.sqrt (lam i)
  let Δu : ℝ → Fin N → ℝ := fun ε i ↦ Real.sqrt (lam' ε i) - u i
  let lin : ℝ → Fin N → ℝ := fun ε i ↦
    if i = i₁ then (Real.sqrt m / 2) * δ ε else if i = i₂ then -(Real.sqrt m / 2) * δ ε else 0
  let rem : ℝ → Fin N → ℝ := fun ε i ↦ Δu ε i - lin ε i
  have hrem_div_zero : ∀ i : Fin N, Filter.Tendsto (fun ε : ℝ ↦ rem ε i / δ ε) lF (nhds 0) := by
    intro i
    by_cases hik : i = k₀
    · rw [hik]
      refine hsq_div.congr' (Filter.Eventually.of_forall fun ε ↦ ?_)
      simp only [rem, Δu, lin, lam', uniformPerturb, u, hk₀_ne1, hk₀_ne2, ↓reduceIte,
        hlam_k₀, Real.sqrt_zero, sub_zero, δ]
    · by_cases hi1 : i = i₁
      · rw [hi1]
        have hr1 := tendsto_sqrt_rem_div hm_pos hδp
          (by simpa only [zero_div, sub_zero] using hδ0.sub (hid0.div_const 2)) hh1_div
        have heq : ∀ ε : ℝ, rem ε i₁ / δ ε =
            (Real.sqrt (1 / m + (δ ε - ε / 2)) -
              (Real.sqrt (1 / m) + (Real.sqrt m / 2) * (δ ε - ε / 2))) / δ ε -
              (Real.sqrt m / 4) * (ε / δ ε) := fun ε ↦ by
          rw [show rem ε i₁ = (Real.sqrt (1 / m + (δ ε - ε / 2)) -
              (Real.sqrt (1 / m) + (Real.sqrt m / 2) * (δ ε - ε / 2))) -
              (Real.sqrt m / 4) * ε by
            simp only [rem, Δu, lin, lam', uniformPerturb, u, hk₀_ne1.symm, ↓reduceIte,
              hlam_i₁, δ]; ring, sub_div, mul_div_assoc]
        simpa only [heq, mul_zero, sub_zero] using hr1.sub (he_div.const_mul (Real.sqrt m / 4))
      · by_cases hi2 : i = i₂
        · rw [hi2]
          have hr2 := tendsto_sqrt_rem_div hm_pos hδp
            (by simpa only [neg_zero, zero_div, sub_zero] using hδ0.neg.sub (hid0.div_const 2))
            hh2_div
          have heq : ∀ ε : ℝ, rem ε i₂ / δ ε =
              (Real.sqrt (1 / m + (-δ ε - ε / 2)) -
                (Real.sqrt (1 / m) + (Real.sqrt m / 2) * (-δ ε - ε / 2))) / δ ε -
                (Real.sqrt m / 4) * (ε / δ ε) := fun ε ↦ by
            rw [show rem ε i₂ = (Real.sqrt (1 / m + (-δ ε - ε / 2)) -
                (Real.sqrt (1 / m) + (Real.sqrt m / 2) * (-δ ε - ε / 2))) -
                (Real.sqrt m / 4) * ε by
              simp only [rem, Δu, lin, lam', uniformPerturb, u, hk₀_ne2.symm, hne.symm,
                ↓reduceIte, hlam_i₂, δ]; ring, sub_div, mul_div_assoc]
          simpa only [heq, mul_zero, sub_zero] using hr2.sub (he_div.const_mul (Real.sqrt m / 4))
        · have hz : (fun ε : ℝ ↦ rem ε i / δ ε) = fun _ ↦ 0 := by
            ext ε; simp only [rem, Δu, lin, lam', uniformPerturb, u, hik, hi1, hi2, ↓reduceIte,
              sub_self, zero_div]
          rw [hz]; exact tendsto_const_nhds
  have hΔu_zero : ∀ j : Fin N, Filter.Tendsto (fun ε : ℝ ↦ Δu ε j) lF (nhds 0) := fun j ↦ by
    have hc := (Real.continuous_sqrt.tendsto (lam j)).comp ((tendsto_pi_nhds.mp hlam'_t) j)
    simpa only [Function.comp_def, Δu, u, sub_self] using hc.sub (tendsto_const_nhds (x := u j))
  have hΔu_div_lim : ∀ i : Fin N, ∃ L_i : ℝ,
      Filter.Tendsto (fun ε : ℝ ↦ Δu ε i / δ ε) lF (nhds L_i) := fun i ↦ by
    let L_i : ℝ := if i = i₁ then Real.sqrt m / 2 else if i = i₂ then -(Real.sqrt m / 2) else 0
    refine ⟨L_i, (show Filter.Tendsto (fun ε : ℝ ↦ L_i + rem ε i / δ ε) lF (nhds L_i) by
      simpa only [add_zero] using tendsto_const_nhds.add (hrem_div_zero i)).congr' ?_⟩
    filter_upwards [hδp] with ε hdp
    have hl : lin ε i / δ ε = L_i := by
      dsimp only [lin, L_i, δ]
      split_ifs
      · exact mul_div_cancel_right₀ _ hdp.ne'
      · exact mul_div_cancel_right₀ _ hdp.ne'
      · exact zero_div _
    rw [← hl, ← add_div]; dsimp only [rem]; ring
  have hlin_energy : ∀ ε : ℝ,
      ∑ i : Fin N, ∑ j : Fin N, (lin ε i * u j + u i * lin ε j) * c i j = (g i₁ - g i₂) * δ ε := by
    intro ε; simp only [add_mul, Finset.sum_add_distrib]
    rw [show (∑ i : Fin N, ∑ j : Fin N, u i * lin ε j * c i j) =
        ∑ i : Fin N, ∑ j : Fin N, lin ε i * u j * c j i by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        ring, ← Finset.sum_add_distrib]
    have hgrad_id : ∀ k : Fin N, lam k = 1 / m →
        (Real.sqrt m / 2) * ∑ j : Fin N, u j * (c k j + c j k) = g k := fun k hk ↦ by
      rw [show g k = euclidGradLambda KA KB lam UA.1 UB.1 k from rfl, euclidGradLambda_eq_sum_sqrt,
        hk]
      have hsm : Real.sqrt (1 / m) * Real.sqrt m = 1 := by
        rw [← Real.sqrt_mul hinv_pos.le, one_div_mul_cancel hm_pos.ne', Real.sqrt_one]
      have hsp : 0 < Real.sqrt (1 / m) := Real.sqrt_pos.mpr hinv_pos
      rw [show 1 / (2 * Real.sqrt (1 / m)) = Real.sqrt m / 2 by field_simp [hsp.ne']; linarith]
    have hrow : ∀ i : Fin N,
        (∑ j : Fin N, lin ε i * u j * c i j) + (∑ j : Fin N, lin ε i * u j * c j i) =
          (if i = i₁ then g i₁ * δ ε else 0) + (if i = i₂ then -(g i₂ * δ ε) else 0) := fun i ↦ by
      rw [← Finset.sum_add_distrib, show ∑ j : Fin N, (lin ε i * u j * c i j +
          lin ε i * u j * c j i) = lin ε i * ∑ j : Fin N, u j * (c i j + c j i) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring]
      by_cases hi1 : i = i₁
      · rw [hi1]; simp only [lin, hne, ↓reduceIte, add_zero]
        rw [mul_comm (Real.sqrt m / 2) (δ ε), mul_assoc, hgrad_id i₁ hlam_i₁, mul_comm]
      · by_cases hi2 : i = i₂
        · rw [hi2]; simp only [lin, hne.symm, ↓reduceIte, zero_add]
          rw [show -(Real.sqrt m / 2) * δ ε * ∑ j : Fin N, u j * (c i₂ j + c j i₂) =
              -(δ ε * ((Real.sqrt m / 2) * ∑ j : Fin N, u j * (c i₂ j + c j i₂))) by ring,
            hgrad_id i₂ hlam_i₂, mul_comm]
        · simp only [lin, hi1, hi2, ↓reduceIte, zero_mul, add_zero]
    simp_rw [hrow]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  have hobj_div_lim : Filter.Tendsto
      (fun ε : ℝ ↦ (schmidtEnergyObj KA KB (lam' ε) UA.1 UB.1 -
        schmidtEnergyObj KA KB lam UA.1 UB.1) / δ ε) lF (nhds (g i₁ - g i₂)) := by
    have hrem_sum : Filter.Tendsto (fun ε : ℝ ↦ ∑ i : Fin N, ∑ j : Fin N,
        ((rem ε i / δ ε) * u j + u i * (rem ε j / δ ε) + (Δu ε i / δ ε) * Δu ε j) * c i j)
        lF (nhds 0) :=
      tendsto_finset_sum_zero Finset.univ _ fun i _ ↦
        tendsto_finset_sum_zero Finset.univ _ fun j _ ↦ by
          obtain ⟨L_i, hLi⟩ := hΔu_div_lim i
          simpa only [zero_mul, mul_zero, add_zero] using
            ((((hrem_div_zero i).mul_const (u j)).add ((hrem_div_zero j).const_mul (u i))).add
              (hLi.mul (hΔu_zero j))).mul_const (c i j)
    refine (show Filter.Tendsto (fun ε : ℝ ↦ (g i₁ - g i₂) + ∑ i : Fin N, ∑ j : Fin N,
        ((rem ε i / δ ε) * u j + u i * (rem ε j / δ ε) + (Δu ε i / δ ε) * Δu ε j) * c i j)
        lF (nhds (g i₁ - g i₂)) by
      simpa only [add_zero] using tendsto_const_nhds.add hrem_sum).congr' ?_
    filter_upwards [hδp] with ε hdp
    rw [schmidtEnergyObj_eq_sum_sqrt, schmidtEnergyObj_eq_sum_sqrt]
    have hsub : (∑ i : Fin N, ∑ j : Fin N, Real.sqrt (lam' ε i) * Real.sqrt (lam' ε j) * c i j) -
          (∑ i : Fin N, ∑ j : Fin N, u i * u j * c i j) =
        (∑ i : Fin N, ∑ j : Fin N, (lin ε i * u j + u i * lin ε j) * c i j) +
          ∑ i : Fin N, ∑ j : Fin N, (rem ε i * u j + u i * rem ε j + Δu ε i * Δu ε j) * c i j := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [rem, Δu]; ring
    change _ = ((∑ i : Fin N, ∑ j : Fin N, Real.sqrt (lam' ε i) * Real.sqrt (lam' ε j) * c i j) -
        (∑ i : Fin N, ∑ j : Fin N, u i * u j * c i j)) / δ ε
    rw [hsub, hlin_energy, add_div, mul_div_cancel_right₀ _ hdp.ne']
    congr 1; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ by field_simp [hdp.ne']
  have hcontr : ∀ᶠ ε : ℝ in lF, False := by
    filter_upwards [hδp, hlam'_nn, hent_ev, hlam'_t.eventually hmax_lam,
      hobj_div_lim.eventually (eventually_gt_nhds hdg_pos)] with ε hdp hnn hent hmax hpos
    linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax hnn (hlam'_sum ε) hent)) hdp.le]
  obtain ⟨_, hF⟩ := hcontr.exists; exact hF

end Papers.arxiv_2601_19126
