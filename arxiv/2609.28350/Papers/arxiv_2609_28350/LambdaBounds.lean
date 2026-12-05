module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Divyanshu Kala,
"On the monomials of Poincaré series of negative index", arXiv:2609.28350 (v1),
https://arxiv.org/abs/2609.28350. Original paper copyright (c) 2026 Divyanshu Kala,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.NumberTheory.ModularForms.PoincareSeries.BaselineZeros

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Bounds on the First Baseline Zero and Construction of the Weight-Shift Parameter $\lambda_{l,m}$

This module formalizes Section 3 ("Computation of $\lambda_{l,m}$") of Divyanshu Kala,
*On the monomials of Poincaré series of negative index* (`arXiv:2609.28350v1`), proved under
standard Lean axioms.

For an even modular weight $k \ge 50$ and negative integer index $m \le -1$, let
$\alpha_{k,m}^{(i)}$ (`ModularForm.poincareBaselineZero`) denote the $i$-th baseline zero of
$\cos b_{k,m}(\theta)$ in $(\pi/2, 2\pi/3)$, where
$b_{k,m}(\theta) = k\theta/2 + 2m\pi\cos\theta$ (`ModularForm.poincarePhase`) and
$r_k = k \bmod 4 \in \{0, 2\}$ (`ModularForm.weightModFour`). To separate the first zero of
$G_l(z, m)$ from the zeros of $G_k(z, m)$ in the mixed-residue regime $(r_k, r_l) = (0, 2)$, one
constructs an integer shift $\lambda_{l,m}$ splitting even weights $k \equiv 0 \pmod{4}$ below $l$
around $(l - 2\lambda_{l,m})/2$:

1. **Monotonicity across weights and indices, and explicit numerical bounds**:
   When $50 \le k < k'$ are even integers with $r_k = r_{k'}$ and $m' \le m \le -1$, the baseline
   zeros satisfy $\alpha_{k',m'}^{(i)} < \alpha_{k,m}^{(i)}$ for $1 \le i \le m(k) - m$. Dropping
   the residue condition yields
   $\alpha_{k',m'}^{(i)} \le \max(\alpha_{k,m}^{(i)}, \alpha_{k+2,m}^{(i)})$, and in particular
   $\alpha_{k,m}^{(1)} < 1.672 < 1.68$ and $\alpha_{k,m}^{(2)} < 1.773 < 1.78$ for all even
   $k \ge 50$ and $m \le -1$.
2. **Two-sided analytic bounds on $\alpha_{k,m}^{(1)}$**:
   Linearizing $b_{k,m}(\theta)$ at $\pi/2$ yields a strict lower bound for all even $k \ge 4$ and
   $m < 0$, while combining the $1.68$ localization (`2 * sin θ > 1.98` on $(\pi/2, 1.68)$) with a
   quadratic cosine refinement yields the matching upper bound for even $k \ge 50$ and $m < 0$.
3. **The interval $J_{l,m}$ and shift parameters $\lambda'_{l,m}, \lambda_{l,m}$**:
   For $l \ge 50$ and $m < 0$ with $0.06 \le \{-2m\pi\}$, the interval $J_{l,m}$
   (`Papers.arxiv_2609_28350.lambdaInterval`) contains the four consecutive integers
   $\lfloor -2m\pi \rfloor - 3, \dots, \lfloor -2m\pi \rfloor$, hence a unique integer
   $\lambda'_{l,m}$ (`Papers.arxiv_2609_28350.lambdaPrime`) with
   $l/2 - \lambda'_{l,m} \equiv 0 \pmod{4}$. Clamping at $l/2 - 52$ defines $\lambda_{l,m}$
   (`Papers.arxiv_2609_28350.lambdaShift`).
4. **Comparison of $\alpha_{l,m}^{(1)}$ across the threshold $(l - 2\lambda_{l,m})/2$**:
   For even $l \ge 50$ with $r_l = 2$ and $m < 0$, one has
   $\alpha_{(l - 2\lambda_{l,m})/2, m}^{(1)} < \alpha_{l,m}^{(1)}$ when $0.06 \le \{-2m\pi\}$, and
   $\alpha_{l,m}^{(1)} < \alpha_{(l - 2\lambda_{l,m} - 8)/2, m}^{(1)}$ whenever
   $l/2 - \lambda_{l,m} - 4 \ge 50$.

## Main declarations

- `Papers.arxiv_2609_28350.poincareBaselineZero_lt_of_weightModFour_eq`: strict decrease of
  $\alpha_{k,m}^{(i)}$ as even weight $k$ increases within a fixed residue class mod $4$ and $m$
  decreases.
- `Papers.arxiv_2609_28350.poincareBaselineZero_le_max_add_two`,
  `Papers.arxiv_2609_28350.poincareBaselineZero_le_max_fifty_fifty_two`: uniform upper bound
  by consecutive even weights $k, k + 2$ and specialization to $k = 50, 52$.
- `Papers.arxiv_2609_28350.poincareBaselineZero_one_lt_1672`,
  `Papers.arxiv_2609_28350.poincareBaselineZero_one_lt_168`,
  `Papers.arxiv_2609_28350.poincareBaselineZero_two_lt_1773`,
  `Papers.arxiv_2609_28350.two_mul_sin_gt_198`: explicit rational upper bounds on the first
  two baseline zeros and sine lower bound on $(\pi/2, 1.68)$.
- `Papers.arxiv_2609_28350.poincareBaselineZero_one_gt_linear`,
  `Papers.arxiv_2609_28350.poincareBaselineZero_one_bounds`: sharp lower and refined upper
  bounds on $\alpha_{k,m}^{(1)}$.
- `Papers.arxiv_2609_28350.lambdaInterval`,
  `Papers.arxiv_2609_28350.int_mem_lambdaInterval_iff`,
  `Papers.arxiv_2609_28350.ncard_int_mem_lambdaInterval`: the interval $J_{l,m}$ and its
  four-consecutive-integer characterization.
- `Papers.arxiv_2609_28350.lambdaPrime`, `Papers.arxiv_2609_28350.lambdaShift`: the
  unclamped and clamped integer shift parameters $\lambda'_{l,m}$ and $\lambda_{l,m}$ and their
  congruence and order properties.
- `Papers.arxiv_2609_28350.poincareBaselineZero_sub_lambdaShift_lt`,
  `Papers.arxiv_2609_28350.poincareBaselineZero_lt_sub_lambdaShift_sub_four`: baseline-zero
  inequalities above and below the threshold weight $(l - 2\lambda_{l,m})/2$.

## Source correspondence

- `arXiv:2609.28350v1`, Section 3 ("Computation of $\lambda_{l,m}$"):
  - Lemma 1:
    `Papers.arxiv_2609_28350.rankinQuotient_mono_of_weightModFour_eq`,
    `Papers.arxiv_2609_28350.poincareBaselineZero_lt_of_weightModFour_eq`,
    `Papers.arxiv_2609_28350.poincareBaselineZero_le_of_weightModFour_eq`.
  - Remark 1:
    `Papers.arxiv_2609_28350.poincareBaselineZero_le_max_add_two`,
    `Papers.arxiv_2609_28350.poincareBaselineZero_le_max_fifty_fifty_two`,
    `Papers.arxiv_2609_28350.poincareBaselineZero_fifty_one_lt_1672`,
    `Papers.arxiv_2609_28350.poincareBaselineZero_fifty_two_one_lt_1672`,
    `Papers.arxiv_2609_28350.poincareBaselineZero_fifty_two_lt_1773`,
    `Papers.arxiv_2609_28350.poincareBaselineZero_fifty_two_two_lt_1773`,
    `Papers.arxiv_2609_28350.poincareBaselineZero_one_lt_1672`,
    `Papers.arxiv_2609_28350.poincareBaselineZero_one_lt_168`,
    `Papers.arxiv_2609_28350.poincareBaselineZero_two_lt_1773`,
    `Papers.arxiv_2609_28350.poincareBaselineZero_two_lt_178`.
  - Lemma 2 ( and ):
    `Papers.arxiv_2609_28350.two_mul_sin_gt_198`,
    `Papers.arxiv_2609_28350.poincareBaselineZero_one_gt_linear`,
    `Papers.arxiv_2609_28350.poincareBaselineZero_one_lt_396`,
    `Papers.arxiv_2609_28350.half_mul_pi_two_add_weightModFour_sq_lt`,
    `Papers.arxiv_2609_28350.poincareBaselineZero_one_lt_refined`,
    `Papers.arxiv_2609_28350.poincareBaselineZero_one_bounds`.
  - Lemma 3 ( and ) and definitions of $\lambda'_{l,m}, \lambda_{l,m}$:
    `Papers.arxiv_2609_28350.lambdaInterval`,
    `Papers.arxiv_2609_28350.neg_mul_pi_mul_sq_pos`,
    `Papers.arxiv_2609_28350.neg_mul_pi_mul_sq_lt_five_hundredths`,
    `Papers.arxiv_2609_28350.int_mem_lambdaInterval_iff`,
    `Papers.arxiv_2609_28350.ncard_int_mem_lambdaInterval`,
    `Papers.arxiv_2609_28350.le_int_of_mem_lambdaInterval`,
    `Papers.arxiv_2609_28350.lambdaPrime`,
    `Papers.arxiv_2609_28350.mod_four_sub_lambdaPrime`,
    `Papers.arxiv_2609_28350.lambdaPrime_mem_Icc`,
    `Papers.arxiv_2609_28350.lambdaPrime_mem_lambdaInterval`,
    `Papers.arxiv_2609_28350.existsUnique_mem_lambdaInterval_mod_four`,
    `Papers.arxiv_2609_28350.le_lambdaPrime_of_fract_le`,
    `Papers.arxiv_2609_28350.lambdaPrime_le_sub_one_hundredth`,
    `Papers.arxiv_2609_28350.lambdaShift`,
    `Papers.arxiv_2609_28350.mod_four_sub_lambdaShift`,
    `Papers.arxiv_2609_28350.even_sub_two_mul_lambdaShift_div_two`,
    `Papers.arxiv_2609_28350.weightModFour_sub_two_mul_lambdaShift_div_two`,
    `Papers.arxiv_2609_28350.fifty_two_le_sub_two_mul_lambdaShift_div_two`,
    `Papers.arxiv_2609_28350.lambdaShift_le_lambdaPrime`,
    `Papers.arxiv_2609_28350.sub_two_mul_lambdaShift_div_two_lt`,
    `Papers.arxiv_2609_28350.lambdaShift_eq_lambdaPrime_of_ge`,
    `Papers.arxiv_2609_28350.lambdaShift_le_lambdaPrime_sub_four_of_lt`.
  - Lemma 4 ( and ):
    `Papers.arxiv_2609_28350.poincarePhase_sub_poincarePhase_lambdaShift_eq`,
    `Papers.arxiv_2609_28350.poincarePhase_sub_poincarePhase_lambdaShift_gt`,
    `Papers.arxiv_2609_28350.poincarePhase_sub_poincarePhase_lambdaShift_gt_one_hundredth`,
    `Papers.arxiv_2609_28350.poincareBaselineZero_sub_lambdaShift_lt`.
  - Lemma 5 ( and ):
    `Papers.arxiv_2609_28350.poincarePhase_lambdaShift_sub_four_sub_eq`,
    `Papers.arxiv_2609_28350.poincarePhase_lambdaShift_sub_four_sub_gt`,
    `Papers.arxiv_2609_28350.poincareBaselineZero_lt_sub_lambdaShift_sub_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28350

open PaperLib.ModularForm

private lemma weightModFour_fifty : weightModFour 50 = 2 := by
  rw [weightModFour_def]; decide

private lemma weightModFour_fifty_two : weightModFour 52 = 0 := by
  rw [weightModFour_def]; decide

private lemma rankinQuotient_fifty : rankinQuotient 50 = 3 := by
  rw [rankinQuotient_def, rankinRemainder_def]; decide

private lemma rankinQuotient_fifty_two : rankinQuotient 52 = 4 := by
  rw [rankinQuotient_def, rankinRemainder_def]; decide

/-! ### 1. Monotonicity across weights and indices, and numerical upper bounds -/

/-- For even weights $k \le k'$ in the same residue class modulo $4$, the Rankin quotient is
monotone: $m(k) \le m(k')$. -/
theorem rankinQuotient_mono_of_weightModFour_eq {k k' : ℤ}
    (hk : Even k) (hk' : Even k') (hmod : weightModFour k = weightModFour k') (hle : k ≤ k') :
    rankinQuotient k ≤ rankinQuotient k' := by
  have hsum := twelve_mul_rankinQuotient_add_rankinRemainder k
  have hsum' := twelve_mul_rankinQuotient_add_rankinRemainder k'
  have hmem := rankinRemainder_sub_three_mul_weightModFour_mem hk
  have hmem' := rankinRemainder_sub_three_mul_weightModFour_mem hk'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem hmem'
  omega

private lemma cos_neg_of_mem_Ioo_arc {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 2) (2 * Real.pi / 3)) :
    Real.cos θ < 0 := by
  rcases hθ with ⟨h₁, h₂⟩
  have hanti : Real.cos θ < Real.cos (Real.pi / 2) :=
    Real.strictAntiOn_cos
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [h₁, Real.pi_pos], by linarith [h₂, Real.pi_pos]⟩ h₁
  rwa [Real.cos_pi_div_two] at hanti

private lemma poincarePhase_diff_of_weightModFour_eq {k k' m m' i : ℤ}
    (hk_even : Even k) (hk'_even : Even k') (hmod : weightModFour k = weightModFour k')
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ rankinQuotient k - m) (hi₂' : i ≤ rankinQuotient k' - m') :
    poincarePhase k m (poincareBaselineZero k m i) -
      poincarePhase k m (poincareBaselineZero k' m' i) =
      ((k' - k : ℤ) : ℝ) / 2 * (poincareBaselineZero k' m' i - Real.pi / 2) +
        2 * Real.pi * ((m' - m : ℤ) : ℝ) * Real.cos (poincareBaselineZero k' m' i) := by
  have hα := poincarePhase_poincareBaselineZero hk_even hi₁ hi₂
  have hα' := poincarePhase_poincareBaselineZero hk'_even hi₁ hi₂'
  rw [hα]
  calc poincareBaselineTarget k i - poincarePhase k m (poincareBaselineZero k' m' i)
      = poincareBaselineTarget k i - poincareBaselineTarget k' i +
          (poincarePhase k' m' (poincareBaselineZero k' m' i) -
            poincarePhase k m (poincareBaselineZero k' m' i)) := by linarith [hα']
    _ = ((k' - k : ℤ) : ℝ) / 2 * (poincareBaselineZero k' m' i - Real.pi / 2) +
          2 * Real.pi * ((m' - m : ℤ) : ℝ) * Real.cos (poincareBaselineZero k' m' i) := by
        rw [poincareBaselineTarget_def, poincareBaselineTarget_def, hmod,
          poincarePhase_def, poincarePhase_def]
        push_cast
        ring

/-- For even integers $50 \le k < k'$ with $r_k = r_{k'}$, integers $m' \le m \le -1$, and
$1 \le i \le m(k) - m$, the $i$-th baseline zeros satisfy
$\alpha_{k',m'}^{(i)} < \alpha_{k,m}^{(i)}$. -/
theorem poincareBaselineZero_lt_of_weightModFour_eq {k k' m m' i : ℤ}
    (hk_even : Even k) (hk'_even : Even k') (hk : 50 ≤ k) (hkk' : k < k')
    (hmod : weightModFour k = weightModFour k') (hmm' : m' ≤ m) (hm : m ≤ -1)
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ rankinQuotient k - m) :
    poincareBaselineZero k' m' i < poincareBaselineZero k m i := by
  have hk_pos : 0 < k := lt_of_lt_of_le (by decide) hk
  have hm_nonpos : m ≤ 0 := le_trans hm (by decide)
  have hq : rankinQuotient k ≤ rankinQuotient k' :=
    rankinQuotient_mono_of_weightModFour_eq hk_even hk'_even hmod hkk'.le
  have hi₂' : i ≤ rankinQuotient k' - m' := by linarith
  have hmem := poincareBaselineZero_mem_Icc hk_even hi₁ hi₂
  have hmem'_oo := poincareBaselineZero_mem_Ioo hk'_even hi₁ hi₂'
  have hdiff := poincarePhase_diff_of_weightModFour_eq hk_even hk'_even hmod hi₁ hi₂ hi₂'
  have hkk'_pos : (0 : ℝ) < ((k' - k : ℤ) : ℝ) := by
    exact_mod_cast sub_pos.mpr hkk'
  have hα'_gt : 0 < poincareBaselineZero k' m' i - Real.pi / 2 := sub_pos.mpr hmem'_oo.1
  have hmm'_nonpos : ((m' - m : ℤ) : ℝ) ≤ 0 := by
    exact_mod_cast sub_nonpos.mpr hmm'
  have hcos_neg : Real.cos (poincareBaselineZero k' m' i) < 0 :=
    cos_neg_of_mem_Ioo_arc hmem'_oo
  have hterm2_nonneg :
      0 ≤ 2 * Real.pi * ((m' - m : ℤ) : ℝ) * Real.cos (poincareBaselineZero k' m' i) := by
    have hm_pi : 2 * Real.pi * ((m' - m : ℤ) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hmm'_nonpos
    exact mul_nonneg_of_nonpos_of_nonpos hm_pi hcos_neg.le
  have hphase_lt :
      poincarePhase k m (poincareBaselineZero k' m' i) <
        poincarePhase k m (poincareBaselineZero k m i) := by
    nlinarith
  by_contra! hle
  have hphase_ge :
      poincarePhase k m (poincareBaselineZero k m i) ≤
        poincarePhase k m (poincareBaselineZero k' m' i) :=
    (strictMonoOn_poincarePhase hk_pos hm_nonpos).monotoneOn hmem
      (Set.Ioo_subset_Icc_self hmem'_oo) hle
  linarith

/-- Non-strict monotonicity of `poincareBaselineZero` for even weights $50 \le k \le k'$ with
$r_k = r_{k'}$ and indices $m' \le m \le -1$. -/
theorem poincareBaselineZero_le_of_weightModFour_eq {k k' m m' i : ℤ}
    (hk_even : Even k) (hk'_even : Even k') (hk : 50 ≤ k) (hkk' : k ≤ k')
    (hmod : weightModFour k = weightModFour k') (hmm' : m' ≤ m) (hm : m ≤ -1)
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ rankinQuotient k - m) :
    poincareBaselineZero k' m' i ≤ poincareBaselineZero k m i := by
  have hk_pos : 0 < k := lt_of_lt_of_le (by decide) hk
  have hm_nonpos : m ≤ 0 := le_trans hm (by decide)
  have hq : rankinQuotient k ≤ rankinQuotient k' :=
    rankinQuotient_mono_of_weightModFour_eq hk_even hk'_even hmod hkk'
  have hi₂' : i ≤ rankinQuotient k' - m' := by linarith
  have hmem := poincareBaselineZero_mem_Icc hk_even hi₁ hi₂
  have hmem'_oo := poincareBaselineZero_mem_Ioo hk'_even hi₁ hi₂'
  have hdiff := poincarePhase_diff_of_weightModFour_eq hk_even hk'_even hmod hi₁ hi₂ hi₂'
  have hkk'_nonneg : (0 : ℝ) ≤ ((k' - k : ℤ) : ℝ) := by
    exact_mod_cast sub_nonneg.mpr hkk'
  have hα'_gt : 0 < poincareBaselineZero k' m' i - Real.pi / 2 := sub_pos.mpr hmem'_oo.1
  have hmm'_nonpos : ((m' - m : ℤ) : ℝ) ≤ 0 := by
    exact_mod_cast sub_nonpos.mpr hmm'
  have hcos_neg : Real.cos (poincareBaselineZero k' m' i) < 0 :=
    cos_neg_of_mem_Ioo_arc hmem'_oo
  have hterm1_nonneg :
      0 ≤ ((k' - k : ℤ) : ℝ) / 2 * (poincareBaselineZero k' m' i - Real.pi / 2) :=
    mul_nonneg (by linarith) hα'_gt.le
  have hterm2_nonneg :
      0 ≤ 2 * Real.pi * ((m' - m : ℤ) : ℝ) * Real.cos (poincareBaselineZero k' m' i) := by
    have hm_pi : 2 * Real.pi * ((m' - m : ℤ) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hmm'_nonpos
    exact mul_nonneg_of_nonpos_of_nonpos hm_pi hcos_neg.le
  have hphase_le :
      poincarePhase k m (poincareBaselineZero k' m' i) ≤
        poincarePhase k m (poincareBaselineZero k m i) := by
    linarith
  by_contra! hlt
  have hphase_gt :
      poincarePhase k m (poincareBaselineZero k m i) <
        poincarePhase k m (poincareBaselineZero k' m' i) :=
    strictMonoOn_poincarePhase hk_pos hm_nonpos hmem (Set.Ioo_subset_Icc_self hmem'_oo) hlt
  linarith

/-- For even integers $50 \le k < k'$, integers $m' \le m \le -1$, and
$1 \le i \le \min(m(k), m(k+2)) - m$, one has
$\alpha_{k',m'}^{(i)} \le \max(\alpha_{k,m}^{(i)}, \alpha_{k+2,m}^{(i)})$. -/
theorem poincareBaselineZero_le_max_add_two {k k' m m' i : ℤ}
    (hk_even : Even k) (hk'_even : Even k') (hk : 50 ≤ k) (hkk' : k < k')
    (hmm' : m' ≤ m) (hm : m ≤ -1) (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ min (rankinQuotient k) (rankinQuotient (k + 2)) - m) :
    poincareBaselineZero k' m' i ≤
      max (poincareBaselineZero k m i) (poincareBaselineZero (k + 2) m i) := by
  have hi_k : i ≤ rankinQuotient k - m := by
    have hmin : min (rankinQuotient k) (rankinQuotient (k + 2)) ≤ rankinQuotient k :=
      min_le_left _ _
    linarith
  have hi_k2 : i ≤ rankinQuotient (k + 2) - m := by
    have hmin : min (rankinQuotient k) (rankinQuotient (k + 2)) ≤ rankinQuotient (k + 2) :=
      min_le_right _ _
    linarith
  by_cases hmod : weightModFour k = weightModFour k'
  · exact le_trans
      (poincareBaselineZero_lt_of_weightModFour_eq hk_even hk'_even hk hkk' hmod hmm' hm hi₁
        hi_k).le
      (le_max_left _ _)
  · have hk2_even : Even (k + 2) := hk_even.add (by decide)
    have hmod2 : weightModFour (k + 2) = weightModFour k' := by
      rcases weightModFour_eq_zero_or_two hk_even with h0 | h2 <;>
        rcases weightModFour_eq_zero_or_two hk'_even with h0' | h2'
      · exact absurd (h0.trans h0'.symm) hmod
      · rw [weightModFour_def] at h0 ⊢
        rw [h2']
        omega
      · rw [weightModFour_def] at h2 ⊢
        rw [h0']
        omega
      · exact absurd (h2.trans h2'.symm) hmod
    have hk2_le : k + 2 ≤ k' := by
      rcases hk_even with ⟨r, rfl⟩
      rcases hk'_even with ⟨r', rfl⟩
      omega
    have hk2_50 : 50 ≤ k + 2 := by linarith
    exact le_trans
      (poincareBaselineZero_le_of_weightModFour_eq hk2_even hk'_even hk2_50 hk2_le hmod2 hmm' hm
        hi₁ hi_k2)
      (le_max_right _ _)

/-- For any even weight $k \ge 50$, integer index $m \le -1$, and $i \in \{1, 2\}$, the $i$-th
baseline zero is bounded above by $\max(\alpha_{50,-1}^{(i)}, \alpha_{52,-1}^{(i)})$. -/
theorem poincareBaselineZero_le_max_fifty_fifty_two {k m i : ℤ}
    (hk_even : Even k) (hk : 50 ≤ k) (hm : m ≤ -1) (hi : i ∈ ({1, 2} : Set ℤ)) :
    poincareBaselineZero k m i ≤
      max (poincareBaselineZero 50 (-1) i) (poincareBaselineZero 52 (-1) i) := by
  have hi₁ : 1 ≤ i := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    omega
  have hi_le_two : i ≤ 2 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    omega
  rcases weightModFour_eq_zero_or_two hk_even with hmod0 | hmod2
  · have h52_le : 52 ≤ k := by
      rw [weightModFour_def] at hmod0
      omega
    have hmod52 : weightModFour 52 = weightModFour k := by
      rw [weightModFour_fifty_two, hmod0]
    have hi52 : i ≤ rankinQuotient 52 - (-1) := by
      rw [rankinQuotient_fifty_two]
      omega
    exact le_trans
      (poincareBaselineZero_le_of_weightModFour_eq (by decide) hk_even (by decide) h52_le hmod52
        hm (by decide) hi₁ hi52)
      (le_max_right _ _)
  · have hmod50 : weightModFour 50 = weightModFour k := by
      rw [weightModFour_fifty, hmod2]
    have hi50 : i ≤ rankinQuotient 50 - (-1) := by
      rw [rankinQuotient_fifty]
      omega
    exact le_trans
      (poincareBaselineZero_le_of_weightModFour_eq (by decide) hk_even (by decide) hk hmod50
        hm (by decide) hi₁ hi50)
      (le_max_left _ _)

private lemma neg_cos_gt_of_gt_pi_div_two {θ u₀ : ℝ}
    (hu₀_pos : 0 < u₀) (hu₀_lt : u₀ < θ - Real.pi / 2) (hθ_hi : θ < Real.pi) :
    u₀ - u₀ ^ 3 / 6 < -Real.cos θ := by
  have hcos : -Real.cos θ = Real.sin (θ - Real.pi / 2) := by
    have heq : θ = θ - Real.pi / 2 + Real.pi / 2 := by ring
    nth_rw 1 [heq]
    rw [Real.cos_add_pi_div_two, neg_neg]
  rw [hcos]
  have hmono : Real.sin u₀ < Real.sin (θ - Real.pi / 2) :=
    Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ hu₀_lt
  exact lt_trans (Real.sin_gt_sub_cube hu₀_pos) hmono

/-- Tight numerical bound $\alpha_{50,-1}^{(1)} < 1.672$. -/
theorem poincareBaselineZero_fifty_one_lt_1672 :
    poincareBaselineZero 50 (-1) 1 < (1672 / 1000 : ℝ) := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by
    simpa [ show (3.1415 : ℝ) = 31415 / 10000 by norm_num ] using Real.pi_gt_d4
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by
    simpa [ show (3.1416 : ℝ) = 31416 / 10000 by norm_num ] using Real.pi_lt_d4
  have hθ_mem : (1672 / 1000 : ℝ) ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) :=
    ⟨by linarith, by linarith⟩
  have hα_mem : poincareBaselineZero 50 (-1) 1 ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) :=
    poincareBaselineZero_mem_Icc (k := 50) (m := -1) (i := 1) (by decide) le_rfl
      (by rw [rankinQuotient_fifty]; decide)
  have hcos := neg_cos_gt_of_gt_pi_div_two (θ := 1672 / 1000)
    (u₀ := 1672 / 1000 - 31416 / 20000) (by norm_num) (by linarith) (by linarith)
  have hphase_gt : poincareBaselineTarget 50 1 < poincarePhase 50 (-1) (1672 / 1000) := by
    rw [poincareBaselineTarget_def, weightModFour_fifty, poincarePhase_def]
    push_cast
    nlinarith
  rw [← poincarePhase_poincareBaselineZero (k := 50) (m := -1) (i := 1) (by decide) le_rfl
    (by rw [rankinQuotient_fifty]; decide)] at hphase_gt
  by_contra! hle
  have hphase_le :=
    (strictMonoOn_poincarePhase (k := 50) (m := -1) (by decide) (by decide)).monotoneOn
      hθ_mem hα_mem hle
  linarith

/-- Tight numerical bound $\alpha_{52,-1}^{(1)} < 1.672$. -/
theorem poincareBaselineZero_fifty_two_one_lt_1672 :
    poincareBaselineZero 52 (-1) 1 < (1672 / 1000 : ℝ) := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by
    simpa [ show (3.1415 : ℝ) = 31415 / 10000 by norm_num ] using Real.pi_gt_d4
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by
    simpa [ show (3.1416 : ℝ) = 31416 / 10000 by norm_num ] using Real.pi_lt_d4
  have hθ_mem : (1672 / 1000 : ℝ) ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) :=
    ⟨by linarith, by linarith⟩
  have hα_mem : poincareBaselineZero 52 (-1) 1 ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) :=
    poincareBaselineZero_mem_Icc (k := 52) (m := -1) (i := 1) (by decide) le_rfl
      (by rw [rankinQuotient_fifty_two]; decide)
  have hcos := neg_cos_gt_of_gt_pi_div_two (θ := 1672 / 1000)
    (u₀ := 1672 / 1000 - 31416 / 20000) (by norm_num) (by linarith) (by linarith)
  have hphase_gt : poincareBaselineTarget 52 1 < poincarePhase 52 (-1) (1672 / 1000) := by
    rw [poincareBaselineTarget_def, weightModFour_fifty_two, poincarePhase_def]
    push_cast
    nlinarith
  rw [← poincarePhase_poincareBaselineZero (k := 52) (m := -1) (i := 1) (by decide) le_rfl
    (by rw [rankinQuotient_fifty_two]; decide)] at hphase_gt
  by_contra! hle
  have hphase_le :=
    (strictMonoOn_poincarePhase (k := 52) (m := -1) (by decide) (by decide)).monotoneOn
      hθ_mem hα_mem hle
  linarith

/-- Tight numerical bound $\alpha_{50,-1}^{(2)} < 1.773$. -/
theorem poincareBaselineZero_fifty_two_lt_1773 :
    poincareBaselineZero 50 (-1) 2 < (1773 / 1000 : ℝ) := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by
    simpa [ show (3.1415 : ℝ) = 31415 / 10000 by norm_num ] using Real.pi_gt_d4
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by
    simpa [ show (3.1416 : ℝ) = 31416 / 10000 by norm_num ] using Real.pi_lt_d4
  have hθ_mem : (1773 / 1000 : ℝ) ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) :=
    ⟨by linarith, by linarith⟩
  have hα_mem : poincareBaselineZero 50 (-1) 2 ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) :=
    poincareBaselineZero_mem_Icc (k := 50) (m := -1) (i := 2) (by decide) (by decide)
      (by rw [rankinQuotient_fifty]; decide)
  have hcos := neg_cos_gt_of_gt_pi_div_two (θ := 1773 / 1000)
    (u₀ := 1773 / 1000 - 31416 / 20000) (by norm_num) (by linarith) (by linarith)
  have hphase_gt : poincareBaselineTarget 50 2 < poincarePhase 50 (-1) (1773 / 1000) := by
    rw [poincareBaselineTarget_def, weightModFour_fifty, poincarePhase_def]
    push_cast
    nlinarith
  rw [← poincarePhase_poincareBaselineZero (k := 50) (m := -1) (i := 2) (by decide) (by decide)
    (by rw [rankinQuotient_fifty]; decide)] at hphase_gt
  by_contra! hle
  have hphase_le :=
    (strictMonoOn_poincarePhase (k := 50) (m := -1) (by decide) (by decide)).monotoneOn
      hθ_mem hα_mem hle
  linarith

/-- Tight numerical bound $\alpha_{52,-1}^{(2)} < 1.773$. -/
theorem poincareBaselineZero_fifty_two_two_lt_1773 :
    poincareBaselineZero 52 (-1) 2 < (1773 / 1000 : ℝ) := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by
    simpa [ show (3.1415 : ℝ) = 31415 / 10000 by norm_num ] using Real.pi_gt_d4
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by
    simpa [ show (3.1416 : ℝ) = 31416 / 10000 by norm_num ] using Real.pi_lt_d4
  have hθ_mem : (1773 / 1000 : ℝ) ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) :=
    ⟨by linarith, by linarith⟩
  have hα_mem : poincareBaselineZero 52 (-1) 2 ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) :=
    poincareBaselineZero_mem_Icc (k := 52) (m := -1) (i := 2) (by decide) (by decide)
      (by rw [rankinQuotient_fifty_two]; decide)
  have hcos := neg_cos_gt_of_gt_pi_div_two (θ := 1773 / 1000)
    (u₀ := 1773 / 1000 - 31416 / 20000) (by norm_num) (by linarith) (by linarith)
  have hphase_gt : poincareBaselineTarget 52 2 < poincarePhase 52 (-1) (1773 / 1000) := by
    rw [poincareBaselineTarget_def, weightModFour_fifty_two, poincarePhase_def]
    push_cast
    nlinarith
  rw [← poincarePhase_poincareBaselineZero (k := 52) (m := -1) (i := 2) (by decide) (by decide)
    (by rw [rankinQuotient_fifty_two]; decide)] at hphase_gt
  by_contra! hle
  have hphase_le :=
    (strictMonoOn_poincarePhase (k := 52) (m := -1) (by decide) (by decide)).monotoneOn
      hθ_mem hα_mem hle
  linarith

/-- Uniform tight upper bound $\alpha_{k,m}^{(1)} < 1.672$ for all even $k \ge 50$ and
$m \le -1$. -/
theorem poincareBaselineZero_one_lt_1672 {k m : ℤ}
    (hk_even : Even k) (hk : 50 ≤ k) (hm : m ≤ -1) :
    poincareBaselineZero k m 1 < (1672 / 1000 : ℝ) := by
  refine lt_of_le_of_lt
    (poincareBaselineZero_le_max_fifty_fifty_two hk_even hk hm (by simp)) ?_
  exact max_lt poincareBaselineZero_fifty_one_lt_1672 poincareBaselineZero_fifty_two_one_lt_1672

/-- Uniform upper bound $\alpha_{k,m}^{(1)} < 1.68$ for all even $k \ge 50$ and $m \le -1$. -/
theorem poincareBaselineZero_one_lt_168 {k m : ℤ}
    (hk_even : Even k) (hk : 50 ≤ k) (hm : m ≤ -1) :
    poincareBaselineZero k m 1 < (168 / 100 : ℝ) :=
  lt_trans (poincareBaselineZero_one_lt_1672 hk_even hk hm) (by norm_num)

/-- Uniform tight upper bound $\alpha_{k,m}^{(2)} < 1.773$ for all even $k \ge 50$ and
$m \le -1$. -/
theorem poincareBaselineZero_two_lt_1773 {k m : ℤ}
    (hk_even : Even k) (hk : 50 ≤ k) (hm : m ≤ -1) :
    poincareBaselineZero k m 2 < (1773 / 1000 : ℝ) := by
  refine lt_of_le_of_lt
    (poincareBaselineZero_le_max_fifty_fifty_two hk_even hk hm (by simp)) ?_
  exact max_lt poincareBaselineZero_fifty_two_lt_1773 poincareBaselineZero_fifty_two_two_lt_1773

/-- Uniform upper bound $\alpha_{k,m}^{(2)} < 1.78$ for all even $k \ge 50$ and $m \le -1$. -/
theorem poincareBaselineZero_two_lt_178 {k m : ℤ}
    (hk_even : Even k) (hk : 50 ≤ k) (hm : m ≤ -1) :
    poincareBaselineZero k m 2 < (178 / 100 : ℝ) :=
  lt_trans (poincareBaselineZero_two_lt_1773 hk_even hk hm) (by norm_num)

/-- On the localized interval $(\pi/2, 1.68)$, one has $2 \sin\theta > 1.98$. -/
theorem two_mul_sin_gt_198 {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 2) (168 / 100)) :
    (198 / 100 : ℝ) < 2 * Real.sin θ := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by
    simpa [ show (3.1415 : ℝ) = 31415 / 10000 by norm_num ] using Real.pi_gt_d4
  have hsin_eq : Real.sin θ = Real.cos (θ - Real.pi / 2) := by
    have heq : θ = θ - Real.pi / 2 + Real.pi / 2 := by ring
    nth_rw 1 [heq]
    exact Real.sin_add_pi_div_two _
  rw [hsin_eq]
  have hu_pos : 0 < θ - Real.pi / 2 := sub_pos.mpr hθ.1
  have hu_hi : θ - Real.pi / 2 < 168 / 100 - 31415 / 20000 := by linarith [hθ.2]
  have hcos_ge := Real.one_sub_sq_div_two_le_cos (x := θ - Real.pi / 2)
  nlinarith

/-! ### 2. Two-sided analytic bounds on $\alpha_{k,m}^{(1)}$ -/

/-- Linearized lower bound
$\frac{\pi}{2} + \frac{\pi}{k - 4m\pi}\left(\frac{r_k}{2} + 1\right) < \alpha_{k,m}^{(1)}$
for any even weight $k \ge 4$ and negative index $m < 0$. -/
theorem poincareBaselineZero_one_gt_linear {k m : ℤ}
    (hk_even : Even k) (hk : 4 ≤ k) (hm : m < 0) :
    Real.pi / 2 +
        Real.pi / ((k : ℝ) - 4 * (m : ℝ) * Real.pi) * ((weightModFour k : ℝ) / 2 + 1) <
      poincareBaselineZero k m 1 := by
  have hq : 0 ≤ rankinQuotient k := rankinQuotient_nonneg hk_even hk
  have hN : 1 ≤ rankinQuotient k - m := by omega
  have hmem := poincareBaselineZero_mem_Ioo hk_even le_rfl hN
  have hleft : (Real.pi / 2 : ℝ) ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) :=
    ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hmvt := poincarePhase_sub_lt (k := k) hm hleft (Set.Ioo_subset_Icc_self hmem) hmem.1
  rw [poincarePhase_poincareBaselineZero hk_even le_rfl hN, poincarePhase_pi_div_two,
    poincareBaselineTarget_def] at hmvt
  have hk_pos : (0 : ℝ) < k := by
    exact_mod_cast lt_of_lt_of_le (by decide : (0 : ℤ) < 4) hk
  have hm_neg : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm
  have hden_pos : 0 < (k : ℝ) - 4 * (m : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
  suffices hsub :
      Real.pi / ((k : ℝ) - 4 * (m : ℝ) * Real.pi) * ((weightModFour k : ℝ) / 2 + 1) <
        poincareBaselineZero k m 1 - Real.pi / 2 by linarith
  rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
  push_cast at hmvt
  nlinarith

/-- First-stage linear upper bound
$\alpha_{k,m}^{(1)} < \frac{\pi}{2} + \frac{\pi}{k - 3.96 m\pi}\left(\frac{r_k}{2} + 1\right)$
for even $k \ge 50$ and $m < 0$. -/
theorem poincareBaselineZero_one_lt_396 {k m : ℤ}
    (hk_even : Even k) (hk : 50 ≤ k) (hm : m < 0) :
    poincareBaselineZero k m 1 <
      Real.pi / 2 +
        Real.pi / ((k : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi) *
          ((weightModFour k : ℝ) / 2 + 1) := by
  have hm1 : m ≤ -1 := by omega
  have hq : 0 ≤ rankinQuotient k := rankinQuotient_nonneg hk_even (le_trans (by decide) hk)
  have hN : 1 ≤ rankinQuotient k - m := by omega
  have hmem := poincareBaselineZero_mem_Ioo hk_even le_rfl hN
  have hlt168 := poincareBaselineZero_one_lt_168 hk_even hk hm1
  obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope (poincarePhase k m) _ hmem.1
    (continuous_poincarePhase k m).continuousOn
    (fun z _ ↦ hasDerivAt_poincarePhase k m z)
  have hξ_168 : ξ ∈ Set.Ioo (Real.pi / 2) (168 / 100) := ⟨hξ_mem.1, lt_trans hξ_mem.2 hlt168⟩
  have hsin := two_mul_sin_gt_198 hξ_168
  have hm_neg : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm
  have hk_ge : (50 : ℝ) ≤ k := by exact_mod_cast hk
  have hden_pos : 0 < (k : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
  have hpos_diff : 0 < poincareBaselineZero k m 1 - Real.pi / 2 := sub_pos.mpr hmem.1
  rw [eq_div_iff hpos_diff.ne', poincarePhase_poincareBaselineZero hk_even le_rfl hN,
    poincarePhase_pi_div_two, poincareBaselineTarget_def] at hξ
  have hslope_gt :
      ((k : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi) / 2 <
        (k : ℝ) / 2 - 2 * (m : ℝ) * Real.pi * Real.sin ξ := by
    have hm_pi : (m : ℝ) * Real.pi < 0 := mul_neg_of_neg_of_pos hm_neg Real.pi_pos
    nlinarith
  suffices hsub :
      poincareBaselineZero k m 1 - Real.pi / 2 <
        Real.pi / ((k : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi) *
          ((weightModFour k : ℝ) / 2 + 1) by linarith
  rw [div_mul_eq_mul_div, lt_div_iff₀ hden_pos]
  push_cast at hξ
  nlinarith

/-- Quadratic correction bound
$\frac{1}{2}\left(\frac{\pi(2 + r_k)}{2(k - 3.96 m\pi)}\right)^2 < 0.01$
for even $k \ge 50$ and $m < 0$. -/
theorem half_mul_pi_two_add_weightModFour_sq_lt {k m : ℤ}
    (hk_even : Even k) (hk : 50 ≤ k) (hm : m < 0) :
    (1 / 2 : ℝ) *
        (Real.pi * (2 + (weightModFour k : ℝ)) /
          (2 * ((k : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi))) ^ 2 <
      (1 / 100 : ℝ) := by
  have hk_ge : (50 : ℝ) ≤ k := by exact_mod_cast hk
  have hm_le : (m : ℝ) ≤ -1 := by
    have hm1 : m ≤ -1 := by omega
    exact_mod_cast hm1
  have hw_le : (weightModFour k : ℝ) ≤ 2 := by exact_mod_cast weightModFour_le_two hk_even
  have hw_nonneg : (0 : ℝ) ≤ weightModFour k := by exact_mod_cast weightModFour_nonneg k
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by
    simpa [ show (3.1416 : ℝ) = 31416 / 10000 by norm_num ] using Real.pi_lt_d4
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by
    simpa [ show (3.1415 : ℝ) = 31415 / 10000 by norm_num ] using Real.pi_gt_d4
  have hden_ge : 2 * (50 + (396 / 100 : ℝ) * (31415 / 10000)) ≤
      2 * ((k : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi) := by nlinarith
  have hnum_le : Real.pi * (2 + (weightModFour k : ℝ)) ≤ (31416 / 10000 : ℝ) * 4 := by nlinarith
  have hnum_nonneg : 0 ≤ Real.pi * (2 + (weightModFour k : ℝ)) := by nlinarith
  have hden_pos : 0 < 2 * ((k : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi) := by nlinarith
  have hquot_le :
      Real.pi * (2 + (weightModFour k : ℝ)) /
          (2 * ((k : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi)) ≤
        ((31416 / 10000 : ℝ) * 4) / (2 * (50 + (396 / 100 : ℝ) * (31415 / 10000))) := by
    calc Real.pi * (2 + (weightModFour k : ℝ)) /
            (2 * ((k : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi))
        ≤ ((31416 / 10000 : ℝ) * 4) /
            (2 * ((k : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi)) :=
          div_le_div_of_nonneg_right hnum_le hden_pos.le
      _ ≤ ((31416 / 10000 : ℝ) * 4) / (2 * (50 + (396 / 100 : ℝ) * (31415 / 10000))) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge
  have hquot_nonneg :
      0 ≤ Real.pi * (2 + (weightModFour k : ℝ)) /
        (2 * ((k : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi)) :=
    div_nonneg hnum_nonneg hden_pos.le
  nlinarith

/-- Refined second-stage upper bound on $\alpha_{k,m}^{(1)}$ for even $k \ge 50$ and $m < 0$. -/
theorem poincareBaselineZero_one_lt_refined {k m : ℤ}
    (hk_even : Even k) (hk : 50 ≤ k) (hm : m < 0) :
    poincareBaselineZero k m 1 <
      Real.pi / 2 +
        Real.pi /
          ((k : ℝ) - 4 * (m : ℝ) * Real.pi *
            (1 - (1 / 2 : ℝ) *
              (Real.pi * (2 + (weightModFour k : ℝ)) /
                (2 * ((k : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi))) ^ 2)) *
          ((weightModFour k : ℝ) / 2 + 1) := by
  have hq : 0 ≤ rankinQuotient k := rankinQuotient_nonneg hk_even (le_trans (by decide) hk)
  have hN : 1 ≤ rankinQuotient k - m := by omega
  have hmem := poincareBaselineZero_mem_Ioo hk_even le_rfl hN
  set u := poincareBaselineZero k m 1 - Real.pi / 2
  set δ := Real.pi * (2 + (weightModFour k : ℝ)) /
    (2 * ((k : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi))
  have hu_pos : 0 < u := sub_pos.mpr hmem.1
  have hm_neg : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm
  have hm_pi : (m : ℝ) * Real.pi < 0 := mul_neg_of_neg_of_pos hm_neg Real.pi_pos
  have hk_ge : (50 : ℝ) ≤ k := by exact_mod_cast hk
  have hden396_pos : 0 < (k : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi := by linarith
  have hu_lt_δ : u < δ := by
    have hstage1 := poincareBaselineZero_one_lt_396 hk_even hk hm
    have hδ_eq :
        Real.pi / ((k : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi) *
          ((weightModFour k : ℝ) / 2 + 1) = δ := by
      dsimp [δ]
      field_simp [hden396_pos.ne']
      ring
    dsimp [u]
    linarith
  have hsin_cube : u - u ^ 3 / 6 < Real.sin u := Real.sin_gt_sub_cube hu_pos
  have hu_sq_lt : u ^ 2 < δ ^ 2 := sq_lt_sq' (by linarith) hu_lt_δ
  have hsin_gt : u * (1 - (1 / 2 : ℝ) * δ ^ 2) < Real.sin u := by nlinarith
  have hu_def : poincareBaselineZero k m 1 = u + Real.pi / 2 := by dsimp [u]; ring
  have hcos_eq : Real.cos (poincareBaselineZero k m 1) = -Real.sin u := by
    rw [hu_def, Real.cos_add_pi_div_two]
  have hphase := poincarePhase_poincareBaselineZero hk_even le_rfl hN
  rw [poincarePhase_def, hcos_eq, hu_def, poincareBaselineTarget_def] at hphase
  have hquad_lt := half_mul_pi_two_add_weightModFour_sq_lt hk_even hk hm
  set D := (k : ℝ) - 4 * (m : ℝ) * Real.pi * (1 - (1 / 2 : ℝ) * δ ^ 2)
  have hD_pos : 0 < D := by
    have hquad_δ : (1 / 2 : ℝ) * δ ^ 2 < 1 / 100 := hquad_lt
    dsimp [D]
    nlinarith
  have hphase_diff :
      (k : ℝ) * u / 2 - 2 * (m : ℝ) * Real.pi * Real.sin u =
        Real.pi / 2 * ((weightModFour k : ℝ) / 2 + 1) := by
    push_cast at hphase
    linarith
  have hD_mul_lt : D / 2 * u < Real.pi / 2 * ((weightModFour k : ℝ) / 2 + 1) := by
    have h1 :
        D / 2 * u =
          (k : ℝ) * u / 2 - 2 * (m : ℝ) * Real.pi * (u * (1 - (1 / 2 : ℝ) * δ ^ 2)) := by
      dsimp [D]
      ring
    nlinarith
  suffices hu_lt : u < Real.pi / D * ((weightModFour k : ℝ) / 2 + 1) by
    dsimp [u] at hu_lt
    linarith
  rw [div_mul_eq_mul_div, lt_div_iff₀ hD_pos]
  linarith

/-- Combined two-sided bounds on $\alpha_{k,m}^{(1)}$ for even $k \ge 50$ and $m < 0$. -/
theorem poincareBaselineZero_one_bounds {k m : ℤ}
    (hk_even : Even k) (hk : 50 ≤ k) (hm : m < 0) :
    Real.pi / 2 +
        Real.pi / ((k : ℝ) - 4 * (m : ℝ) * Real.pi) * ((weightModFour k : ℝ) / 2 + 1) <
      poincareBaselineZero k m 1 ∧
    poincareBaselineZero k m 1 <
      Real.pi / 2 +
        Real.pi /
          ((k : ℝ) - 4 * (m : ℝ) * Real.pi *
            (1 - (1 / 2 : ℝ) *
              (Real.pi * (2 + (weightModFour k : ℝ)) /
                (2 * ((k : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi))) ^ 2)) *
          ((weightModFour k : ℝ) / 2 + 1) :=
  ⟨poincareBaselineZero_one_gt_linear hk_even (le_trans (by decide) hk) hm,
    poincareBaselineZero_one_lt_refined hk_even hk hm⟩

/-! ### 3. The interval $J_{l,m}$ and shift parameters $\lambda'_{l,m}$ and $\lambda_{l,m}$ -/

/-- The closed interval
$J_{l,m} = \left[-2m\pi - 4, -2m\pi + m\pi\left(\frac{2\pi}{l - 3.96 m\pi}\right)^2\right]$
used to locate the unclamped shift parameter $\lambda'_{l,m}$. -/
noncomputable def lambdaInterval (l m : ℤ) : Set ℝ :=
  Set.Icc (-2 * (m : ℝ) * Real.pi - 4)
    (-2 * (m : ℝ) * Real.pi +
      (m : ℝ) * Real.pi * (2 * Real.pi / ((l : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi)) ^ 2)

theorem lambdaInterval_def (l m : ℤ) :
    lambdaInterval l m =
      Set.Icc (-2 * (m : ℝ) * Real.pi - 4)
        (-2 * (m : ℝ) * Real.pi +
          (m : ℝ) * Real.pi *
            (2 * Real.pi / ((l : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi)) ^ 2) := by
  rfl

@[simp, grind =]
theorem mem_lambdaInterval_iff {l m : ℤ} {x : ℝ} :
    x ∈ lambdaInterval l m ↔
      -2 * (m : ℝ) * Real.pi - 4 ≤ x ∧
        x ≤ -2 * (m : ℝ) * Real.pi +
          (m : ℝ) * Real.pi *
            (2 * Real.pi / ((l : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi)) ^ 2 := by
  rfl

/-- Strict positivity $0 < -m\pi\left(\frac{2\pi}{l - 3.96 m\pi}\right)^2$ for $l \ge 50$ and
$m < 0$. -/
theorem neg_mul_pi_mul_sq_pos {l m : ℤ} (hl : 50 ≤ l) (hm : m < 0) :
    0 < -(m : ℝ) * Real.pi *
      (2 * Real.pi / ((l : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi)) ^ 2 := by
  have hl_pos : (0 : ℝ) < l := by
    exact_mod_cast lt_of_lt_of_le (by decide : (0 : ℤ) < 50) hl
  have hm_pos : 0 < -(m : ℝ) := neg_pos.mpr (Int.cast_lt_zero.mpr hm)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden_pos : 0 < (l : ℝ) + (396 / 100 : ℝ) * (-(m : ℝ)) * Real.pi :=
    add_pos hl_pos (mul_pos (mul_pos (by norm_num) hm_pos) hpi)
  have hden_eq : (l : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi =
      (l : ℝ) + (396 / 100 : ℝ) * (-(m : ℝ)) * Real.pi := by ring
  rw [hden_eq]
  exact mul_pos (mul_pos hm_pos hpi) (sq_pos_of_pos (div_pos (by positivity) hden_pos))

/-- Uniform upper bound $-m\pi\left(\frac{2\pi}{l - 3.96 m\pi}\right)^2 < 0.05$ for $l \ge 50$ and
$m < 0$. -/
theorem neg_mul_pi_mul_sq_lt_five_hundredths {l m : ℤ} (hl : 50 ≤ l) (hm : m < 0) :
    -(m : ℝ) * Real.pi *
      (2 * Real.pi / ((l : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi)) ^ 2 < (5 / 100 : ℝ) := by
  have hl_ge : (50 : ℝ) ≤ l := by exact_mod_cast hl
  have hm_neg : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by
    simpa [ show (3.1416 : ℝ) = 31416 / 10000 by norm_num ] using Real.pi_lt_d4
  set A := (l : ℝ)
  set B := -(396 / 100 : ℝ) * (m : ℝ) * Real.pi
  have hB_pos : 0 < B := by dsimp [B]; nlinarith
  have hAB_pos : 0 < A + B := by linarith
  have hamgm : 4 * A * B ≤ (A + B) ^ 2 := by
    nlinarith [sq_nonneg (A - B)]
  have hden_eq : (l : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi = A + B := by
    dsimp [A, B]; ring
  rw [hden_eq, div_pow, ← mul_div_assoc, div_lt_iff₀ (sq_pos_of_pos hAB_pos)]
  have hpi_sq : Real.pi ^ 2 < (31416 / 10000 : ℝ) ^ 2 := sq_lt_sq' (by linarith) hpi_hi
  have hm_pi_pos : 0 < -(m : ℝ) * Real.pi := by nlinarith
  have hnum_lt : -(m : ℝ) * Real.pi * (2 * Real.pi) ^ 2 <
      (5 / 100 : ℝ) * (4 * 50 * ((396 / 100 : ℝ) * (-(m : ℝ) * Real.pi))) := by
    nlinarith
  have hrhs_le : (5 / 100 : ℝ) * (4 * 50 * ((396 / 100 : ℝ) * (-(m : ℝ) * Real.pi))) ≤
      (5 / 100 : ℝ) * (A + B) ^ 2 := by
    have h4AB : 4 * 50 * ((396 / 100 : ℝ) * (-(m : ℝ) * Real.pi)) ≤ 4 * A * B := by
      dsimp [A, B]; nlinarith
    nlinarith
  linarith

/-- For $l \ge 50$ and $m < 0$ satisfying $0.06 \le \{-2m\pi\}$, an integer $n$ belongs to
$J_{l,m}$ if and only if $\lfloor -2m\pi \rfloor - 3 \le n \le \lfloor -2m\pi \rfloor$. -/
theorem int_mem_lambdaInterval_iff {l m n : ℤ} (hl : 50 ≤ l) (hm : m < 0)
    (hfract : (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi)) :
    (n : ℝ) ∈ lambdaInterval l m ↔
      n ∈ Set.Icc (⌊-2 * (m : ℝ) * Real.pi⌋ - 3) ⌊-2 * (m : ℝ) * Real.pi⌋ := by
  rw [mem_lambdaInterval_iff, Set.mem_Icc]
  set x := -2 * (m : ℝ) * Real.pi
  set ε := -(m : ℝ) * Real.pi *
    (2 * Real.pi / ((l : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi)) ^ 2
  have hε_pos : 0 < ε := neg_mul_pi_mul_sq_pos hl hm
  have hε_lt : ε < (5 / 100 : ℝ) := neg_mul_pi_mul_sq_lt_five_hundredths hl hm
  have hx_decomp : (⌊x⌋ : ℝ) + Int.fract x = x := Int.floor_add_fract x
  have hfract_lt : Int.fract x < 1 := Int.fract_lt_one x
  have hrhs_eq :
      -2 * (m : ℝ) * Real.pi +
        (m : ℝ) * Real.pi *
          (2 * Real.pi / ((l : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi)) ^ 2 = x - ε := by
    dsimp [x, ε]; ring
  rw [hrhs_eq]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hn_gt : (⌊x⌋ : ℝ) - 4 < (n : ℝ) := by linarith
    have hn_lt : (n : ℝ) < (⌊x⌋ : ℝ) + 1 := by linarith
    have hn_gt_Z : ⌊x⌋ - 4 < n := by exact_mod_cast hn_gt
    have hn_lt_Z : n < ⌊x⌋ + 1 := by exact_mod_cast hn_lt
    omega
  · rintro ⟨hlo, hhi⟩
    have hlo_R : (⌊x⌋ : ℝ) - 3 ≤ (n : ℝ) := by exact_mod_cast hlo
    have hhi_R : (n : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast hhi
    exact ⟨by linarith, by linarith⟩

/-- For $l \ge 50$ and $m < 0$ with $0.06 \le \{-2m\pi\}$, there are exactly $4$ integers in the
interval $J_{l,m}$ (namely the $4$ consecutive integers from $\lfloor -2m\pi \rfloor - 3$ to
$\lfloor -2m\pi \rfloor$). -/
theorem ncard_int_mem_lambdaInterval {l m : ℤ} (hl : 50 ≤ l) (hm : m < 0)
    (hfract : (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi)) :
    {n : ℤ | (n : ℝ) ∈ lambdaInterval l m}.ncard = 4 := by
  have hset : {n : ℤ | (n : ℝ) ∈ lambdaInterval l m} =
      (Finset.Icc (⌊-2 * (m : ℝ) * Real.pi⌋ - 3) ⌊-2 * (m : ℝ) * Real.pi⌋ : Set ℤ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.coe_Icc, int_mem_lambdaInterval_iff hl hm hfract]
  rw [hset, Set.ncard_coe_finset, Int.card_Icc]
  omega

/-- When $0.06 \le \{-2m\pi\} \le 0.99$, every integer in $J_{l,m}$ is bounded below by
$-2m\pi - 4 + 0.01$. -/
theorem le_int_of_mem_lambdaInterval {l m n : ℤ}
    (hfract_lo : (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi))
    (hfract_hi : Int.fract (-2 * (m : ℝ) * Real.pi) ≤ (99 / 100 : ℝ))
    (hn : (n : ℝ) ∈ lambdaInterval l m) :
    -2 * (m : ℝ) * Real.pi - 4 + (1 / 100 : ℝ) ≤ (n : ℝ) := by
  rw [mem_lambdaInterval_iff] at hn
  set x := -2 * (m : ℝ) * Real.pi
  have hx_decomp : (⌊x⌋ : ℝ) + Int.fract x = x := Int.floor_add_fract x
  have hn_gt : (⌊x⌋ : ℝ) - 4 < (n : ℝ) := by linarith [hn.1]
  have hn_ge_Z : ⌊x⌋ - 3 ≤ n := by
    have hlt_Z : ⌊x⌋ - 4 < n := by exact_mod_cast hn_gt
    omega
  have hn_ge_R : (⌊x⌋ : ℝ) - 3 ≤ (n : ℝ) := by exact_mod_cast hn_ge_Z
  linarith

/-- The unclamped integer parameter $\lambda'_{l,m}$, defined as the unique integer in
$[\lfloor -2m\pi \rfloor - 3, \lfloor -2m\pi \rfloor]$ satisfying
$l/2 - \lambda'_{l,m} \equiv 0 \pmod{4}$. -/
noncomputable def lambdaPrime (l m : ℤ) : ℤ :=
  ⌊-2 * (m : ℝ) * Real.pi⌋ - (⌊-2 * (m : ℝ) * Real.pi⌋ - l / 2) % 4

theorem lambdaPrime_def (l m : ℤ) :
    lambdaPrime l m = ⌊-2 * (m : ℝ) * Real.pi⌋ - (⌊-2 * (m : ℝ) * Real.pi⌋ - l / 2) % 4 := by
  rfl

/-- Congruence $l/2 - \lambda'_{l,m} \equiv 0 \pmod{4}$ for all $l, m \in \mathbb{Z}$. -/
@[simp]
theorem mod_four_sub_lambdaPrime (l m : ℤ) :
    (l / 2 - lambdaPrime l m) % 4 = 0 := by
  unfold lambdaPrime
  omega

/-- Membership $\lambda'_{l,m} \in [\lfloor -2m\pi \rfloor - 3, \lfloor -2m\pi \rfloor]$. -/
theorem lambdaPrime_mem_Icc (l m : ℤ) :
    lambdaPrime l m ∈ Set.Icc (⌊-2 * (m : ℝ) * Real.pi⌋ - 3) ⌊-2 * (m : ℝ) * Real.pi⌋ := by
  unfold lambdaPrime
  rw [Set.mem_Icc]
  omega

/-- Membership of `lambdaPrime l m` in `Finset.Icc (⌊-2mπ⌋ - 3) ⌊-2mπ⌋`. -/
theorem lambdaPrime_mem_finsetIcc (l m : ℤ) :
    lambdaPrime l m ∈ Finset.Icc (⌊-2 * (m : ℝ) * Real.pi⌋ - 3) ⌊-2 * (m : ℝ) * Real.pi⌋ := by
  rw [Finset.mem_Icc]
  exact lambdaPrime_mem_Icc l m

/-- For $l \ge 50$ and $m < 0$ with $0.06 \le \{-2m\pi\}$, $\lambda'_{l,m}$ belongs to $J_{l,m}$. -/
theorem lambdaPrime_mem_lambdaInterval {l m : ℤ} (hl : 50 ≤ l) (hm : m < 0)
    (hfract : (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi)) :
    (lambdaPrime l m : ℝ) ∈ lambdaInterval l m :=
  (int_mem_lambdaInterval_iff hl hm hfract).mpr (lambdaPrime_mem_Icc l m)

/-- Existence and uniqueness of an integer $n \in J_{l,m}$ with $l/2 - n \equiv 0 \pmod{4}$ when
$l \ge 50$, $m < 0$, and $0.06 \le \{-2m\pi\}$. -/
theorem existsUnique_mem_lambdaInterval_mod_four {l m : ℤ} (hl : 50 ≤ l) (hm : m < 0)
    (hfract : (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi)) :
    ∃! n : ℤ, (n : ℝ) ∈ lambdaInterval l m ∧ (l / 2 - n) % 4 = 0 := by
  refine ⟨lambdaPrime l m, ⟨lambdaPrime_mem_lambdaInterval hl hm hfract,
    mod_four_sub_lambdaPrime l m⟩, ?_⟩
  rintro n ⟨hn_mem, hn_mod⟩
  have hn_Icc := (int_mem_lambdaInterval_iff hl hm hfract).mp hn_mem
  have hlp_Icc := lambdaPrime_mem_Icc l m
  have hlp_mod := mod_four_sub_lambdaPrime l m
  rw [Set.mem_Icc] at hn_Icc hlp_Icc
  omega

/-- Strict lower bound $-2m\pi - 4 < \lambda'_{l,m}$ for all $l, m \in \mathbb{Z}$. -/
theorem neg_two_mul_pi_sub_four_lt_lambdaPrime (l m : ℤ) :
    -2 * (m : ℝ) * Real.pi - 4 < (lambdaPrime l m : ℝ) := by
  have hlo : (⌊-2 * (m : ℝ) * Real.pi⌋ : ℝ) - 3 ≤ (lambdaPrime l m : ℝ) := by
    exact_mod_cast (lambdaPrime_mem_Icc l m).1
  have hlt : -2 * (m : ℝ) * Real.pi < (⌊-2 * (m : ℝ) * Real.pi⌋ : ℝ) + 1 :=
    Int.lt_floor_add_one _
  linarith

/-- Upper bound $\lambda'_{l,m} \le -2m\pi$ for all $l, m \in \mathbb{Z}$. -/
theorem lambdaPrime_le_neg_two_mul_pi (l m : ℤ) :
    (lambdaPrime l m : ℝ) ≤ -2 * (m : ℝ) * Real.pi := by
  have hhi : (lambdaPrime l m : ℝ) ≤ (⌊-2 * (m : ℝ) * Real.pi⌋ : ℝ) := by
    exact_mod_cast (lambdaPrime_mem_Icc l m).2
  exact le_trans hhi (Int.floor_le _)

/-- When $\{-2m\pi\} \le 0.99$, one has $-2m\pi - 4 + 0.01 \le \lambda'_{l,m}$. -/
theorem le_lambdaPrime_of_fract_le {l m : ℤ}
    (hfract_hi : Int.fract (-2 * (m : ℝ) * Real.pi) ≤ (99 / 100 : ℝ)) :
    -2 * (m : ℝ) * Real.pi - 4 + (1 / 100 : ℝ) ≤ (lambdaPrime l m : ℝ) := by
  have hlo : (⌊-2 * (m : ℝ) * Real.pi⌋ : ℝ) - 3 ≤ (lambdaPrime l m : ℝ) := by
    exact_mod_cast (lambdaPrime_mem_Icc l m).1
  have hx := Int.floor_add_fract (-2 * (m : ℝ) * Real.pi)
  linarith

/-- When $l \ge 50$, $m < 0$, and $0.06 \le \{-2m\pi\}$, $\lambda'_{l,m}$ lies at least $0.01$
below the upper endpoint of $J_{l,m}$. -/
theorem lambdaPrime_le_sub_one_hundredth {l m : ℤ} (hl : 50 ≤ l) (hm : m < 0)
    (hfract : (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi)) :
    (lambdaPrime l m : ℝ) ≤
      -2 * (m : ℝ) * Real.pi *
        (1 - (1 / 2 : ℝ) * (2 * Real.pi / ((l : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi)) ^ 2) -
        (1 / 100 : ℝ) := by
  have hhi : (lambdaPrime l m : ℝ) ≤ (⌊-2 * (m : ℝ) * Real.pi⌋ : ℝ) := by
    exact_mod_cast (lambdaPrime_mem_Icc l m).2
  have hx := Int.floor_add_fract (-2 * (m : ℝ) * Real.pi)
  have hε := neg_mul_pi_mul_sq_lt_five_hundredths hl hm
  nlinarith

/-- The clamped shift parameter $\lambda_{l,m}$, equal to $\lambda'_{l,m}$ when
$l/2 - \lambda'_{l,m} \ge 52$ and to $l/2 - 52$ otherwise. -/
noncomputable def lambdaShift (l m : ℤ) : ℤ :=
  if 52 ≤ l / 2 - lambdaPrime l m then lambdaPrime l m else l / 2 - 52

theorem lambdaShift_def (l m : ℤ) :
    lambdaShift l m = if 52 ≤ l / 2 - lambdaPrime l m then lambdaPrime l m else l / 2 - 52 := by
  rfl

/-- Congruence $l/2 - \lambda_{l,m} \equiv 0 \pmod{4}$ for all $l, m \in \mathbb{Z}$. -/
@[simp]
theorem mod_four_sub_lambdaShift (l m : ℤ) :
    (l / 2 - lambdaShift l m) % 4 = 0 := by
  unfold lambdaShift
  split_ifs
  · exact mod_four_sub_lambdaPrime l m
  · omega

/-- Lower bound $52 \le l/2 - \lambda_{l,m}$ for all $l, m \in \mathbb{Z}$. -/
theorem fifty_two_le_sub_lambdaShift (l m : ℤ) :
    52 ≤ l / 2 - lambdaShift l m := by
  unfold lambdaShift
  split_ifs with h
  · exact h
  · omega

/-- When $l/2 - \lambda'_{l,m} < 52$, one has $\lambda_{l,m} = l/2 - 52$. -/
theorem lambdaShift_eq_sub_fifty_two_of_lt {l m : ℤ} (h : l / 2 - lambdaPrime l m < 52) :
    lambdaShift l m = l / 2 - 52 := by
  unfold lambdaShift
  split_ifs with h52
  · omega
  · rfl

/-- When $l/2 - \lambda'_{l,m} < 52$, congruence modulo $4$ implies $l/2 - \lambda'_{l,m} \le 48$,
hence $\lambda_{l,m} \le \lambda'_{l,m} - 4$. -/
theorem lambdaShift_le_lambdaPrime_sub_four_of_lt {l m : ℤ} (h : l / 2 - lambdaPrime l m < 52) :
    lambdaShift l m ≤ lambdaPrime l m - 4 := by
  rw [lambdaShift_eq_sub_fifty_two_of_lt h]
  have hmod := mod_four_sub_lambdaPrime l m
  omega

/-- For all $l, m \in \mathbb{Z}$, one has $\lambda_{l,m} \le \lambda'_{l,m}$. -/
theorem lambdaShift_le_lambdaPrime (l m : ℤ) :
    lambdaShift l m ≤ lambdaPrime l m := by
  by_cases h : 52 ≤ l / 2 - lambdaPrime l m
  · unfold lambdaShift
    split_ifs
    exact le_rfl
  · have hle := lambdaShift_le_lambdaPrime_sub_four_of_lt (lt_of_not_ge h)
    omega

/-- When $l \ge 50$, $m < 0$, and $0.06 \le \{-2m\pi\}$, $\lambda_{l,m}$ lies at least $0.01$ below
the upper endpoint of $J_{l,m}$. -/
theorem lambdaShift_le_sub_one_hundredth {l m : ℤ} (hl : 50 ≤ l) (hm : m < 0)
    (hfract : (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi)) :
    (lambdaShift l m : ℝ) ≤
      -2 * (m : ℝ) * Real.pi *
        (1 - (1 / 2 : ℝ) * (2 * Real.pi / ((l : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi)) ^ 2) -
        (1 / 100 : ℝ) := by
  have hle : (lambdaShift l m : ℝ) ≤ (lambdaPrime l m : ℝ) := by
    exact_mod_cast lambdaShift_le_lambdaPrime l m
  exact le_trans hle (lambdaPrime_le_sub_one_hundredth hl hm hfract)

/-- Whenever $53 \le l/2 - \lambda_{l,m}$, the clamping branch cannot occur and
$\lambda_{l,m} = \lambda'_{l,m}$. -/
theorem lambdaShift_eq_lambdaPrime_of_ge {l m : ℤ} (h : 53 ≤ l / 2 - lambdaShift l m) :
    lambdaShift l m = lambdaPrime l m := by
  unfold lambdaShift at h ⊢
  split_ifs at h ⊢ with h52
  · rfl
  · omega

/-- Specialization: when $50 \le l/2 - \lambda_{l,m} - 4$, one has
$\lambda_{l,m} = \lambda'_{l,m}$. -/
theorem lambdaShift_eq_lambdaPrime_of_sub_four_ge {l m : ℤ}
    (h : 50 ≤ l / 2 - lambdaShift l m - 4) :
    lambdaShift l m = lambdaPrime l m :=
  lambdaShift_eq_lambdaPrime_of_ge (by omega)

/-- For even $l$, $(l - 2\lambda_{l,m})/2 = l/2 - \lambda_{l,m}$. -/
theorem sub_two_mul_lambdaShift_div_two {l m : ℤ} (hl_even : Even l) :
    (l - 2 * lambdaShift l m) / 2 = l / 2 - lambdaShift l m := by
  rcases hl_even with ⟨r, rfl⟩
  omega

/-- For even $l$, $(l - 2\lambda_{l,m} - 8)/2 = l/2 - \lambda_{l,m} - 4$. -/
theorem sub_two_mul_lambdaShift_sub_eight_div_two {l m : ℤ} (hl_even : Even l) :
    (l - 2 * lambdaShift l m - 8) / 2 = l / 2 - lambdaShift l m - 4 := by
  rcases hl_even with ⟨r, rfl⟩
  omega

/-- For even $l$, the threshold weight $(l - 2\lambda_{l,m})/2$ is even. -/
theorem even_sub_two_mul_lambdaShift_div_two {l m : ℤ} (hl_even : Even l) :
    Even ((l - 2 * lambdaShift l m) / 2) := by
  rw [sub_two_mul_lambdaShift_div_two hl_even]
  have hmod := mod_four_sub_lambdaShift l m
  refine ⟨(l / 2 - lambdaShift l m) / 2, ?_⟩
  omega

/-- For even $l$, the threshold weight $(l - 2\lambda_{l,m})/2$ satisfies
$r_{(l - 2\lambda_{l,m})/2} = 0$. -/
theorem weightModFour_sub_two_mul_lambdaShift_div_two {l m : ℤ} (hl_even : Even l) :
    weightModFour ((l - 2 * lambdaShift l m) / 2) = 0 := by
  rw [weightModFour_def, sub_two_mul_lambdaShift_div_two hl_even]
  exact mod_four_sub_lambdaShift l m

/-- For even $l$, the shifted threshold weight $(l - 2\lambda_{l,m} - 8)/2$ is even. -/
theorem even_sub_two_mul_lambdaShift_sub_eight_div_two {l m : ℤ} (hl_even : Even l) :
    Even ((l - 2 * lambdaShift l m - 8) / 2) := by
  rw [sub_two_mul_lambdaShift_sub_eight_div_two hl_even]
  have hmod := mod_four_sub_lambdaShift l m
  refine ⟨(l / 2 - lambdaShift l m - 4) / 2, ?_⟩
  omega

/-- For even $l$, the shifted threshold weight $(l - 2\lambda_{l,m} - 8)/2$ satisfies
$r_{(l - 2\lambda_{l,m} - 8)/2} = 0$. -/
theorem weightModFour_sub_two_mul_lambdaShift_sub_eight_div_two {l m : ℤ}
    (hl_even : Even l) :
    weightModFour ((l - 2 * lambdaShift l m - 8) / 2) = 0 := by
  rw [weightModFour_def, sub_two_mul_lambdaShift_sub_eight_div_two hl_even]
  have hmod := mod_four_sub_lambdaShift l m
  omega

/-- For even $l$, one has $52 \le (l - 2\lambda_{l,m})/2$. -/
theorem fifty_two_le_sub_two_mul_lambdaShift_div_two {l m : ℤ} (hl_even : Even l) :
    52 ≤ (l - 2 * lambdaShift l m) / 2 := by
  rw [sub_two_mul_lambdaShift_div_two hl_even]
  exact fifty_two_le_sub_lambdaShift l m

private lemma three_le_lambdaPrime_of_neg {m : ℤ} (l : ℤ) (hm : m < 0) :
    3 ≤ lambdaPrime l m := by
  have hm1 : (m : ℝ) ≤ -1 := by
    have h0 : m ≤ -1 := by omega
    exact_mod_cast h0
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by
    simpa [ show (3.1415 : ℝ) = 31415 / 10000 by norm_num ] using Real.pi_gt_d4
  have h6 : (6 : ℝ) ≤ -2 * (m : ℝ) * Real.pi := by nlinarith
  have hfloor : 6 ≤ ⌊-2 * (m : ℝ) * Real.pi⌋ := Int.le_floor.mpr (by exact_mod_cast h6)
  have hmem := (lambdaPrime_mem_Icc l m).1
  omega

/-- For even $l \ge 54$ and $m < 0$, the threshold weight $(l - 2\lambda_{l,m})/2$ is strictly less
than $l$. -/
theorem sub_two_mul_lambdaShift_div_two_lt {l m : ℤ}
    (hl_even : Even l) (hl : 54 ≤ l) (hm : m < 0) :
    (l - 2 * lambdaShift l m) / 2 < l := by
  rw [sub_two_mul_lambdaShift_div_two hl_even]
  unfold lambdaShift
  split_ifs with h52
  · have h3 := three_le_lambdaPrime_of_neg l hm
    rcases hl_even with ⟨r, rfl⟩
    omega
  · rcases hl_even with ⟨r, rfl⟩
    omega

/-! ### 4. Baseline zero inequalities at threshold weights -/

/-- Exact phase difference identity at the upper threshold weight $k_0 = (l - 2\lambda_{l,m})/2$ for
even $l \ge 50$ with $r_l = 2$ and $m < 0$. -/
theorem poincarePhase_sub_poincarePhase_lambdaShift_eq {l m : ℤ}
    (hl_even : Even l) (hl : 50 ≤ l) (hmod : weightModFour l = 2) (hm : m < 0) :
    poincarePhase ((l - 2 * lambdaShift l m) / 2) m (poincareBaselineZero l m 1) -
        poincarePhase ((l - 2 * lambdaShift l m) / 2) m
          (poincareBaselineZero ((l - 2 * lambdaShift l m) / 2) m 1) =
      Real.pi / 2 -
        ((l + 2 * lambdaShift l m : ℤ) : ℝ) / 4 * (poincareBaselineZero l m 1 - Real.pi / 2) := by
  set k₀ := (l - 2 * lambdaShift l m) / 2
  have hk₀_even : Even k₀ := even_sub_two_mul_lambdaShift_div_two hl_even
  have hk₀_ge : 52 ≤ k₀ := fifty_two_le_sub_two_mul_lambdaShift_div_two hl_even
  have hk₀_mod : weightModFour k₀ = 0 := weightModFour_sub_two_mul_lambdaShift_div_two hl_even
  have hql : 0 ≤ rankinQuotient l := rankinQuotient_nonneg hl_even (le_trans (by decide) hl)
  have hqk₀ : 0 ≤ rankinQuotient k₀ := rankinQuotient_nonneg hk₀_even (le_trans (by decide) hk₀_ge)
  have hNl : 1 ≤ rankinQuotient l - m := by omega
  have hNk₀ : 1 ≤ rankinQuotient k₀ - m := by omega
  have hαl := poincarePhase_poincareBaselineZero hl_even le_rfl hNl
  have hαk₀ := poincarePhase_poincareBaselineZero hk₀_even le_rfl hNk₀
  have hk₀_two : 2 * k₀ = l - 2 * lambdaShift l m := by
    dsimp [k₀]
    rw [sub_two_mul_lambdaShift_div_two hl_even]
    rcases hl_even with ⟨r, rfl⟩
    omega
  have hk₀_eq : (k₀ : ℝ) = ((l : ℝ) - 2 * (lambdaShift l m : ℝ)) / 2 := by
    have hk₀_R : (2 : ℝ) * (k₀ : ℝ) = (l : ℝ) - 2 * (lambdaShift l m : ℝ) := by
      exact_mod_cast hk₀_two
    linarith
  rw [hαk₀]
  calc poincarePhase k₀ m (poincareBaselineZero l m 1) - poincareBaselineTarget k₀ 1
      = (poincarePhase k₀ m (poincareBaselineZero l m 1) -
          poincarePhase l m (poincareBaselineZero l m 1)) +
          (poincareBaselineTarget l 1 - poincareBaselineTarget k₀ 1) := by linarith [hαl]
    _ = Real.pi / 2 -
          ((l + 2 * lambdaShift l m : ℤ) : ℝ) / 4 * (poincareBaselineZero l m 1 - Real.pi / 2) := by
        rw [poincarePhase_def, poincarePhase_def, poincareBaselineTarget_def,
          poincareBaselineTarget_def, hmod, hk₀_mod, hk₀_eq]
        push_cast
        ring

/-- Strict phase difference lower bound at $k_0 = (l - 2\lambda_{l,m})/2$ for even $l \ge 54$ with
$r_l = 2$ and $m < 0$. -/
theorem poincarePhase_sub_poincarePhase_lambdaShift_gt {l m : ℤ}
    (hl_even : Even l) (hl : 54 ≤ l) (hmod : weightModFour l = 2) (hm : m < 0) :
    Real.pi / 2 -
        ((l + 2 * lambdaShift l m : ℤ) : ℝ) / 4 *
          (2 * Real.pi /
            ((l : ℝ) - 4 * (m : ℝ) * Real.pi *
              (1 - (1 / 2 : ℝ) *
                (2 * Real.pi / ((l : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi)) ^ 2))) <
      poincarePhase ((l - 2 * lambdaShift l m) / 2) m (poincareBaselineZero l m 1) -
        poincarePhase ((l - 2 * lambdaShift l m) / 2) m
          (poincareBaselineZero ((l - 2 * lambdaShift l m) / 2) m 1) := by
  have hl50 : 50 ≤ l := le_trans (by decide) hl
  rw [poincarePhase_sub_poincarePhase_lambdaShift_eq hl_even hl50 hmod hm]
  have hub := poincareBaselineZero_one_lt_refined hl_even hl50 hm
  rw [hmod] at hub
  push_cast at hub
  have hden396_pos : 0 < (l : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi := by
    have hl_ge : (50 : ℝ) ≤ l := by exact_mod_cast hl50
    have hm_neg : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm
    nlinarith [Real.pi_pos]
  have hsimp :
      Real.pi * (2 + 2) / (2 * ((l : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi)) =
        2 * Real.pi / ((l : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi) := by
    field_simp [hden396_pos.ne']
    ring
  have hmul2 :
      Real.pi /
          ((l : ℝ) - 4 * (m : ℝ) * Real.pi *
            (1 - (1 / 2 : ℝ) *
              (2 * Real.pi / ((l : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi)) ^ 2)) *
          ((2 : ℝ) / 2 + 1) =
        2 * Real.pi /
          ((l : ℝ) - 4 * (m : ℝ) * Real.pi *
            (1 - (1 / 2 : ℝ) *
              (2 * Real.pi / ((l : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi)) ^ 2)) := by ring
  rw [hsimp, hmul2] at hub
  have hcoeff_pos : 0 < l + 2 * lambdaShift l m := by
    unfold lambdaShift
    split_ifs with h52
    · have h3 := three_le_lambdaPrime_of_neg l hm
      omega
    · rcases hl_even with ⟨r, rfl⟩
      omega
  have hcoeff_R : (0 : ℝ) < ((l + 2 * lambdaShift l m : ℤ) : ℝ) := by exact_mod_cast hcoeff_pos
  nlinarith

private lemma fifty_lt_refined_denom {l m : ℤ} (hl : 50 ≤ l) (hm : m < 0) :
    (50 : ℝ) <
      (l : ℝ) - 4 * (m : ℝ) * Real.pi *
        (1 - (1 / 2 : ℝ) *
          (2 * Real.pi / ((l : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi)) ^ 2) := by
  have hl_ge : (50 : ℝ) ≤ l := by exact_mod_cast hl
  have hm_le : (m : ℝ) ≤ -1 := by
    have h0 : m ≤ -1 := by omega
    exact_mod_cast h0
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by
    simpa [ show (3.1415 : ℝ) = 31415 / 10000 by norm_num ] using Real.pi_gt_d4
  have hε := neg_mul_pi_mul_sq_lt_five_hundredths hl hm
  have hD_eq :
      (l : ℝ) - 4 * (m : ℝ) * Real.pi *
        (1 - (1 / 2 : ℝ) *
          (2 * Real.pi / ((l : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi)) ^ 2) =
        (l : ℝ) - 4 * (m : ℝ) * Real.pi -
          2 * (-(m : ℝ) * Real.pi *
            (2 * Real.pi / ((l : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi)) ^ 2) := by ring
  rw [hD_eq]
  nlinarith

/-- Quantitative phase lower bound at $k_0 = (l - 2\lambda_{l,m})/2$ valid for all even $l \ge 50$
with $r_l = 2$, $m < 0$, and $0.06 \le \{-2m\pi\}$. -/
theorem poincarePhase_sub_poincarePhase_lambdaShift_gt_one_hundredth {l m : ℤ}
    (hl_even : Even l) (hl : 50 ≤ l) (hmod : weightModFour l = 2) (hm : m < 0)
    (hfract : (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi)) :
    (1 / 100 : ℝ) * Real.pi /
        ((l : ℝ) - 4 * (m : ℝ) * Real.pi *
          (1 - (1 / 2 : ℝ) *
            (2 * Real.pi / ((l : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi)) ^ 2)) <
      poincarePhase ((l - 2 * lambdaShift l m) / 2) m (poincareBaselineZero l m 1) -
        poincarePhase ((l - 2 * lambdaShift l m) / 2) m
          (poincareBaselineZero ((l - 2 * lambdaShift l m) / 2) m 1) := by
  set D := (l : ℝ) - 4 * (m : ℝ) * Real.pi *
    (1 - (1 / 2 : ℝ) * (2 * Real.pi / ((l : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi)) ^ 2)
  have hD_gt_50 : (50 : ℝ) < D := fifty_lt_refined_denom hl hm
  have hD_pos : 0 < D := by linarith
  by_cases hl54 : 54 ≤ l
  · have hgt := poincarePhase_sub_poincarePhase_lambdaShift_gt hl_even hl54 hmod hm
    have hlam := lambdaShift_le_sub_one_hundredth hl hm hfract
    have hnum_le : ((l + 2 * lambdaShift l m : ℤ) : ℝ) ≤ D - (2 / 100 : ℝ) := by
      push_cast
      dsimp [D]
      linarith
    have hpi : 0 < Real.pi := Real.pi_pos
    have hstep :
        (1 / 100 : ℝ) * Real.pi / D ≤
          Real.pi / 2 - ((l + 2 * lambdaShift l m : ℤ) : ℝ) / 4 * (2 * Real.pi / D) := by
      have heq :
          Real.pi / 2 - (D - (2 / 100 : ℝ)) / 4 * (2 * Real.pi / D) =
            (1 / 100 : ℝ) * Real.pi / D := by
        field_simp [hD_pos.ne']
        ring
      rw [← heq]
      have h2piD : 0 ≤ 2 * Real.pi / D := div_nonneg (by positivity) hD_pos.le
      nlinarith
    exact lt_of_le_of_lt hstep hgt
  · have hl_eq : l = 50 := by
      rw [weightModFour_def] at hmod
      omega
    rw [poincarePhase_sub_poincarePhase_lambdaShift_eq hl_even hl hmod hm]
    have hcoeff_nonpos : ((l + 2 * lambdaShift l m : ℤ) : ℝ) ≤ 0 := by
      subst hl_eq
      unfold lambdaShift
      split_ifs with h52
      · have h3 := three_le_lambdaPrime_of_neg 50 hm
        omega
      · norm_num
    have hql : 0 ≤ rankinQuotient l := rankinQuotient_nonneg hl_even (le_trans (by decide) hl)
    have hα_pos : 0 < poincareBaselineZero l m 1 - Real.pi / 2 :=
      sub_pos.mpr (poincareBaselineZero_mem_Ioo (m := m) hl_even le_rfl (by omega)).1
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsmall : (1 / 100 : ℝ) * Real.pi / D < Real.pi / 2 := by
      rw [div_lt_iff₀ hD_pos]
      nlinarith
    nlinarith

/-- For even $l \ge 50$ with $r_l = 2$ and $m < 0$ satisfying $0.06 \le \{-2m\pi\}$, one has
$\alpha_{(l - 2\lambda_{l,m})/2, m}^{(1)} < \alpha_{l,m}^{(1)}$. -/
theorem poincareBaselineZero_sub_lambdaShift_lt {l m : ℤ}
    (hl_even : Even l) (hl : 50 ≤ l) (hmod : weightModFour l = 2) (hm : m < 0)
    (hfract : (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi)) :
    poincareBaselineZero ((l - 2 * lambdaShift l m) / 2) m 1 < poincareBaselineZero l m 1 := by
  set k₀ := (l - 2 * lambdaShift l m) / 2
  have hk₀_even : Even k₀ := even_sub_two_mul_lambdaShift_div_two hl_even
  have hk₀_ge : 52 ≤ k₀ := fifty_two_le_sub_two_mul_lambdaShift_div_two hl_even
  have hk₀_pos : 0 < k₀ := lt_of_lt_of_le (by decide) hk₀_ge
  have hql : 0 ≤ rankinQuotient l := rankinQuotient_nonneg hl_even (le_trans (by decide) hl)
  have hqk₀ : 0 ≤ rankinQuotient k₀ := rankinQuotient_nonneg hk₀_even (le_trans (by decide) hk₀_ge)
  have hmem_l := poincareBaselineZero_mem_Icc (m := m) hl_even le_rfl (by omega)
  have hmem_k₀ := poincareBaselineZero_mem_Icc (m := m) hk₀_even le_rfl (by omega)
  have hphase := poincarePhase_sub_poincarePhase_lambdaShift_gt_one_hundredth
    hl_even hl hmod hm hfract
  have hden_pos :
      0 < (l : ℝ) - 4 * (m : ℝ) * Real.pi *
        (1 - (1 / 2 : ℝ) *
          (2 * Real.pi / ((l : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi)) ^ 2) :=
    lt_trans (by norm_num) (fifty_lt_refined_denom hl hm)
  have hpos_lhs :
      0 < (1 / 100 : ℝ) * Real.pi /
        ((l : ℝ) - 4 * (m : ℝ) * Real.pi *
          (1 - (1 / 2 : ℝ) *
            (2 * Real.pi / ((l : ℝ) - (396 / 100 : ℝ) * (m : ℝ) * Real.pi)) ^ 2)) :=
    div_pos (by positivity) hden_pos
  by_contra! hle
  have hphase_le :
      poincarePhase k₀ m (poincareBaselineZero l m 1) ≤
        poincarePhase k₀ m (poincareBaselineZero k₀ m 1) :=
    (strictMonoOn_poincarePhase hk₀_pos hm.le).monotoneOn hmem_l hmem_k₀ hle
  linarith

/-- Exact phase difference identity at the lower threshold weight
$k_1 = (l - 2\lambda_{l,m} - 8)/2$ for even $l \ge 50$ with $r_l = 2$, $m < 0$, and
$50 \le l/2 - \lambda_{l,m} - 4$. -/
theorem poincarePhase_lambdaShift_sub_four_sub_eq {l m : ℤ}
    (hl_even : Even l) (hl : 50 ≤ l) (hmod : weightModFour l = 2) (hm : m < 0)
    (hlam : 50 ≤ l / 2 - lambdaShift l m - 4) :
    poincarePhase l m (poincareBaselineZero ((l - 2 * lambdaShift l m - 8) / 2) m 1) -
        poincarePhase l m (poincareBaselineZero l m 1) =
      ((l + 2 * lambdaShift l m + 8 : ℤ) : ℝ) / 4 *
          (poincareBaselineZero ((l - 2 * lambdaShift l m - 8) / 2) m 1 - Real.pi / 2) -
        Real.pi / 2 := by
  set k₁ := (l - 2 * lambdaShift l m - 8) / 2
  have hk₁_even : Even k₁ := even_sub_two_mul_lambdaShift_sub_eight_div_two hl_even
  have hk₁_ge : 50 ≤ k₁ := by
    dsimp [k₁]
    rw [sub_two_mul_lambdaShift_sub_eight_div_two hl_even]
    exact hlam
  have hk₁_mod : weightModFour k₁ = 0 :=
    weightModFour_sub_two_mul_lambdaShift_sub_eight_div_two hl_even
  have hql : 0 ≤ rankinQuotient l := rankinQuotient_nonneg hl_even (le_trans (by decide) hl)
  have hqk₁ : 0 ≤ rankinQuotient k₁ := rankinQuotient_nonneg hk₁_even (le_trans (by decide) hk₁_ge)
  have hNl : 1 ≤ rankinQuotient l - m := by omega
  have hNk₁ : 1 ≤ rankinQuotient k₁ - m := by omega
  have hαl := poincarePhase_poincareBaselineZero hl_even le_rfl hNl
  have hαk₁ := poincarePhase_poincareBaselineZero hk₁_even le_rfl hNk₁
  have hk₁_two : 2 * k₁ = l - 2 * lambdaShift l m - 8 := by
    dsimp [k₁]
    rw [sub_two_mul_lambdaShift_sub_eight_div_two hl_even]
    rcases hl_even with ⟨r, rfl⟩
    omega
  have hk₁_eq : (k₁ : ℝ) = ((l : ℝ) - 2 * (lambdaShift l m : ℝ) - 8) / 2 := by
    have hk₁_R : (2 : ℝ) * (k₁ : ℝ) = (l : ℝ) - 2 * (lambdaShift l m : ℝ) - 8 := by
      exact_mod_cast hk₁_two
    linarith
  rw [hαl]
  calc poincarePhase l m (poincareBaselineZero k₁ m 1) - poincareBaselineTarget l 1
      = (poincarePhase l m (poincareBaselineZero k₁ m 1) -
          poincarePhase k₁ m (poincareBaselineZero k₁ m 1)) +
          (poincareBaselineTarget k₁ 1 - poincareBaselineTarget l 1) := by linarith [hαk₁]
    _ = ((l + 2 * lambdaShift l m + 8 : ℤ) : ℝ) / 4 *
          (poincareBaselineZero k₁ m 1 - Real.pi / 2) - Real.pi / 2 := by
        rw [poincarePhase_def, poincarePhase_def, poincareBaselineTarget_def,
          poincareBaselineTarget_def, hmod, hk₁_mod, hk₁_eq]
        push_cast
        ring

/-- Strict phase difference lower bound at $k_1 = (l - 2\lambda_{l,m} - 8)/2$ for even $l \ge 50$
with $r_l = 2$, $m < 0$, and $50 \le l/2 - \lambda_{l,m} - 4$. -/
theorem poincarePhase_lambdaShift_sub_four_sub_gt {l m : ℤ}
    (hl_even : Even l) (hl : 50 ≤ l) (hmod : weightModFour l = 2) (hm : m < 0)
    (hlam : 50 ≤ l / 2 - lambdaShift l m - 4) :
    ((l + 2 * lambdaShift l m + 8 : ℤ) : ℝ) / 4 *
        (2 * Real.pi / ((l : ℝ) - 2 * (lambdaShift l m : ℝ) - 8 - 8 * (m : ℝ) * Real.pi)) -
        Real.pi / 2 <
      poincarePhase l m (poincareBaselineZero ((l - 2 * lambdaShift l m - 8) / 2) m 1) -
        poincarePhase l m (poincareBaselineZero l m 1) := by
  rw [poincarePhase_lambdaShift_sub_four_sub_eq hl_even hl hmod hm hlam]
  set k₁ := (l - 2 * lambdaShift l m - 8) / 2
  have hk₁_even : Even k₁ := even_sub_two_mul_lambdaShift_sub_eight_div_two hl_even
  have hk₁_ge : 50 ≤ k₁ := by
    dsimp [k₁]
    rw [sub_two_mul_lambdaShift_sub_eight_div_two hl_even]
    exact hlam
  have hk₁_mod : weightModFour k₁ = 0 :=
    weightModFour_sub_two_mul_lambdaShift_sub_eight_div_two hl_even
  have hlb := poincareBaselineZero_one_gt_linear hk₁_even (le_trans (by decide) hk₁_ge) hm
  rw [hk₁_mod] at hlb
  have hk₁_two : 2 * k₁ = l - 2 * lambdaShift l m - 8 := by
    dsimp [k₁]
    rw [sub_two_mul_lambdaShift_sub_eight_div_two hl_even]
    rcases hl_even with ⟨r, rfl⟩
    omega
  have hk₁_R : (2 : ℝ) * (k₁ : ℝ) = (l : ℝ) - 2 * (lambdaShift l m : ℝ) - 8 := by
    exact_mod_cast hk₁_two
  have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) - 4 * (m : ℝ) * Real.pi := by
    have hm_neg : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm
    have hk₁_50 : (50 : ℝ) ≤ k₁ := by exact_mod_cast hk₁_ge
    nlinarith [Real.pi_pos]
  have hlb_eq :
      Real.pi / ((k₁ : ℝ) - 4 * (m : ℝ) * Real.pi) * ((0 : ℤ) / 2 + 1) =
        2 * Real.pi / ((l : ℝ) - 2 * (lambdaShift l m : ℝ) - 8 - 8 * (m : ℝ) * Real.pi) := by
    have hden2 :
        (l : ℝ) - 2 * (lambdaShift l m : ℝ) - 8 - 8 * (m : ℝ) * Real.pi =
          2 * ((k₁ : ℝ) - 4 * (m : ℝ) * Real.pi) := by linarith
    rw [hden2]
    push_cast
    field_simp [hk₁_pos.ne']
    ring
  rw [hlb_eq] at hlb
  have hlam_eq := lambdaShift_eq_lambdaPrime_of_sub_four_ge hlam
  have h3 := three_le_lambdaPrime_of_neg l hm
  have hcoeff_pos : 0 < l + 2 * lambdaShift l m + 8 := by omega
  have hcoeff_R : (0 : ℝ) < ((l + 2 * lambdaShift l m + 8 : ℤ) : ℝ) := by
    exact_mod_cast hcoeff_pos
  nlinarith

/-- For even $l \ge 50$ with $r_l = 2$, $m < 0$, and $50 \le l/2 - \lambda_{l,m} - 4$, one has
$\alpha_{l,m}^{(1)} < \alpha_{(l - 2\lambda_{l,m} - 8)/2, m}^{(1)}$. -/
theorem poincareBaselineZero_lt_sub_lambdaShift_sub_four {l m : ℤ}
    (hl_even : Even l) (hl : 50 ≤ l) (hmod : weightModFour l = 2) (hm : m < 0)
    (hlam : 50 ≤ l / 2 - lambdaShift l m - 4) :
    poincareBaselineZero l m 1 < poincareBaselineZero ((l - 2 * lambdaShift l m - 8) / 2) m 1 := by
  have hl_pos : 0 < l := lt_of_lt_of_le (by decide) hl
  set k₁ := (l - 2 * lambdaShift l m - 8) / 2
  have hk₁_even : Even k₁ := even_sub_two_mul_lambdaShift_sub_eight_div_two hl_even
  have hk₁_ge : 50 ≤ k₁ := by
    dsimp [k₁]
    rw [sub_two_mul_lambdaShift_sub_eight_div_two hl_even]
    exact hlam
  have hql : 0 ≤ rankinQuotient l := rankinQuotient_nonneg hl_even (le_trans (by decide) hl)
  have hqk₁ : 0 ≤ rankinQuotient k₁ := rankinQuotient_nonneg hk₁_even (le_trans (by decide) hk₁_ge)
  have hmem_l := poincareBaselineZero_mem_Icc (m := m) hl_even le_rfl (by omega)
  have hmem_k₁ := poincareBaselineZero_mem_Icc (m := m) hk₁_even le_rfl (by omega)
  have hphase := poincarePhase_lambdaShift_sub_four_sub_gt hl_even hl hmod hm hlam
  have hlam_eq := lambdaShift_eq_lambdaPrime_of_sub_four_ge hlam
  have hlam_gt : -2 * (m : ℝ) * Real.pi - 4 < (lambdaShift l m : ℝ) := by
    rw [hlam_eq]
    exact neg_two_mul_pi_sub_four_lt_lambdaPrime l m
  have hden_pos :
      0 < (l : ℝ) - 2 * (lambdaShift l m : ℝ) - 8 - 8 * (m : ℝ) * Real.pi := by
    have hk₁_two : 2 * k₁ = l - 2 * lambdaShift l m - 8 := by
      dsimp [k₁]
      rw [sub_two_mul_lambdaShift_sub_eight_div_two hl_even]
      rcases hl_even with ⟨r, rfl⟩
      omega
    have hk₁_R : (2 : ℝ) * (k₁ : ℝ) = (l : ℝ) - 2 * (lambdaShift l m : ℝ) - 8 := by
      exact_mod_cast hk₁_two
    have hk₁_50 : (50 : ℝ) ≤ k₁ := by exact_mod_cast hk₁_ge
    have hm_neg : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm
    nlinarith [Real.pi_pos]
  have hquot_gt_one :
      1 < ((l + 2 * lambdaShift l m + 8 : ℤ) : ℝ) /
        ((l : ℝ) - 2 * (lambdaShift l m : ℝ) - 8 - 8 * (m : ℝ) * Real.pi) := by
    rw [one_lt_div hden_pos]
    push_cast
    linarith
  have hrhs_pos :
      0 < ((l + 2 * lambdaShift l m + 8 : ℤ) : ℝ) / 4 *
          (2 * Real.pi / ((l : ℝ) - 2 * (lambdaShift l m : ℝ) - 8 - 8 * (m : ℝ) * Real.pi)) -
          Real.pi / 2 := by
    have heq :
        ((l + 2 * lambdaShift l m + 8 : ℤ) : ℝ) / 4 *
            (2 * Real.pi / ((l : ℝ) - 2 * (lambdaShift l m : ℝ) - 8 - 8 * (m : ℝ) * Real.pi)) =
          (Real.pi / 2) *
            (((l + 2 * lambdaShift l m + 8 : ℤ) : ℝ) /
              ((l : ℝ) - 2 * (lambdaShift l m : ℝ) - 8 - 8 * (m : ℝ) * Real.pi)) := by ring
    rw [heq]
    nlinarith [Real.pi_pos]
  by_contra! hle
  have hphase_le :
      poincarePhase l m (poincareBaselineZero k₁ m 1) ≤
        poincarePhase l m (poincareBaselineZero l m 1) :=
    (strictMonoOn_poincarePhase hl_pos hm.le).monotoneOn hmem_k₁ hmem_l hle
  linarith

end Papers.arxiv_2609_28350
