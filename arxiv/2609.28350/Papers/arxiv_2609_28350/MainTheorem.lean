module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Divyanshu Kala,
"On the monomials of Poincaré series of negative index", arXiv:2609.28350 (v1),
https://arxiv.org/abs/2609.28350. Original paper copyright (c) 2026 Divyanshu Kala,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.NumberTheory.ModularForms.PoincareSeries.RankinZeros
public import Papers.arxiv_2609_28350.IndexDensity
public import Papers.arxiv_2609_28350.ZeroOrdering

import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Displacement Bounds, Zero Ordering, and Main Monomial-Separation Theorem

This module completes the formalization of Divyanshu Kala,
*On the monomials of Poincaré series of negative index* (`arXiv:2609.28350v1`), proved under
standard Lean axioms.

Combining Rankin's exact open-arc zero classification and symmetric sign-preservation displacement
criterion (`PaperLib.NumberTheory.PoincareSeries.RankinZeros`) with the baseline-zero
separation bounds and displacement envelopes (`Papers.arxiv_2609_28350.ZeroOrdering`), we prove:

1. **Displacement bounds for the first two open-arc zeros (Section 4.1, Lemmas 6–7)**:
   For even $k \ge 50$ and $m \le -1$,
   $$|\alpha_{k,m}^{(1)} - \tilde\alpha_{k,m}^{(1)}| \le
     \frac{0.001\pi e^{0.87 m\pi}}{k(k - 2\sqrt{3}\,m\pi)}, \qquad
     |\alpha_{k,m}^{(2)} - \tilde\alpha_{k,m}^{(2)}| \le
     \frac{0.1\pi}{k - 2\sqrt{3}\,m\pi}.$$
2. **Ordering of the zeros of $H_{k,m}$ and $H_{l,m}$ (Section 4.2, Corollaries 1–4 and
   Lemma 12)**:
   For even $50 \le k < l$ and admissible $m \le -1$ ($0.06 \le \{-2m\pi\} \le 0.99$),
   - $\tilde\alpha_{l,m}^{(1)} < \tilde\alpha_{k,m}^{(1)}$ whenever $(r_k, r_l) = (2, 0)$ or
     $r_k = r_l$ (Corollaries 1–2);
   - $\tilde\alpha_{l,m}^{(1)} < \tilde\alpha_{(l - 2\lambda_{l,m} - 8)/2, m}^{(1)}$ when
     $r_l = 2$ and $l/2 - \lambda_{l,m} - 4 \ge 50$ (Corollary 3), and
     $\tilde\alpha_{(l - 2\lambda_{l,m})/2, m}^{(1)} < \tilde\alpha_{l,m}^{(1)}$ when $r_l = 2$
     (Corollary 4);
   - $\tilde\alpha_{l,m}^{(1)} < \tilde\alpha_{k,m}^{(2)}$ for all even $50 \le k < l$ and
     $m \le -1$ (Lemma 12).
3. **Distinct-zero separation and Theorem 1 (Abstract, Section 1, Section 2.1, Section 4.3)**:
   Every even weight $l \ge 50$ with admissible $m < 0$ possesses an open-arc zero
   $z_l = e^{i\tilde\alpha_{l,m}^{(1)}} \in \mathbb{H}$ of $G_l(z, m)$ at which $G_k(z_l, m) \neq 0$
   for all even $50 \le k < l$. Consequently, no two nontrivial monomials
   $\prod_{i=1}^s G_{k_i}(z, m)$ and $\prod_{j=1}^t G_{l_j}(z, m)$ with disjoint weight sets
   $k_i, l_j \ge 50$ can coincide (Theorem 1, ). We also record the pole-order
   non-factorizability observation from the Abstract ($G_k(\cdot, m) \neq G_{k_1}(\cdot, m)
   G_{k_2}(\cdot, m)$ for all even $k, k_1, k_2 \ge 4$ and $m < 0$) and a concrete non-vacuity
   witness for Theorem 1.

## Source correspondence (`arXiv:2609.28350v1`)

- Abstract (lines 69–70, pole-order non-factorizability): `poincareSeries_ne_mul_of_neg`.
- Section 4.1 (Lemma 6, ): `abs_poincareBaselineZero_sub_poincareZero_one_le`.
- Section 4.1 (Lemma 7, ): `abs_poincareBaselineZero_sub_poincareZero_two_le`.
- Section 4.2 (Corollary 1, ): `poincareZero_one_lt_of_two_zero`.
- Section 4.2 (Corollary 2, ): `poincareZero_one_lt_of_weightModFour_eq`,
  `poincareZero_one_le_of_weightModFour_eq`.
- Section 4.2 (Corollary 3, ): `poincareZero_one_lt_sub_lambdaShift_sub_four`.
- Section 4.2 (Corollary 4, ): `poincareZero_one_sub_lambdaShift_lt`.
- Section 4.2 (Lemma 12, ): `poincareZero_one_lt_two`,
  `poincareBaselineZero_two_sub_one_ge_and_poincareZero_lt`.
- Section 2.1 & Section 4.3 (complete zero ordering and distinct-zero separation):
  `poincareZero_one_lt_of_zero_two_le`, `poincareZero_one_between_of_zero_two_ge`,
  `poincareSeries_unitCircleUHP_poincareZero_one_ne_zero`,
  `exists_poincareSeries_zero_ne_zero_of_lt`.
- Section 1 (Theorem 1, ) and non-vacuity witness:
  `exists_prod_poincareSeries_ne`, `prod_poincareSeries_ne`, `theorem_main_nonvacuous`.
-/

public section

namespace Papers.arxiv_2609_28350

open PaperLib.ModularForm UpperHalfPlane

/-! ### 1. Displacement bounds for the first two open-arc zeros (Lemmas 6–7) -/

private lemma rankinQuotient_ge_three {k : ℤ} (hk : 50 ≤ k) :
    3 ≤ rankinQuotient k := by
  have h1 := twelve_mul_rankinQuotient_add_rankinRemainder k
  have h2 := rankinRemainder_le_fourteen k
  omega

private lemma pi_div_three_lt_pi_div {D : ℝ} (hD : 0 < D) :
    Real.pi / (3 * D) < Real.pi / D := by
  have h1 : Real.pi / (3 * D) = (1 / 3 : ℝ) * (Real.pi / D) := by ring
  rw [h1]; linarith [div_pos Real.pi_pos hD]

/-- **Lemma 6**: For even $k \ge 50$ and $m \le -1$, the first open-arc zero
$\tilde\alpha_{k,m}^{(1)}$ of $H_{k,m}$ satisfies
$|\alpha_{k,m}^{(1)} - \tilde\alpha_{k,m}^{(1)}| \le
\frac{0.001\pi e^{0.87 m\pi}}{k(k - 2\sqrt{3}\,m\pi)}$. -/
theorem abs_poincareBaselineZero_sub_poincareZero_one_le {k m : ℤ}
    (hk_even : Even k) (hk : 50 ≤ k) (hm : m ≤ -1) :
    |poincareBaselineZero k m 1 - poincareZero k m 1| ≤
      (1 / 1000 : ℝ) * Real.pi * Real.exp ((87 / 100 : ℝ) * (m : ℝ) * Real.pi) /
        ((k : ℝ) * ((k : ℝ) - 2 * Real.sqrt 3 * (m : ℝ) * Real.pi)) := by
  have hm_neg : m < 0 := by omega
  have hq : 3 ≤ rankinQuotient k := rankinQuotient_ge_three hk
  have hi₂ : (1 : ℤ) ≤ rankinQuotient k - m := by omega
  set δ : ℝ := dispBoundOne k m
  have hδ_pos : 0 < δ := dispBoundOne_pos hk hm
  have hδ_le : δ ≤ Real.pi / (3 * ((k : ℝ) - 4 * (m : ℝ) * Real.pi)) :=
    dispBoundOne_le_pi_div_three hk hm
  have hD_pos : 0 < (k : ℝ) - 4 * (m : ℝ) * Real.pi := by
    have hkR : (50 : ℝ) ≤ k := by exact_mod_cast hk
    have hmR : (m : ℝ) ≤ -1 := by exact_mod_cast hm
    nlinarith [Real.pi_pos]
  have hδ_lt_pi : δ < Real.pi / ((k : ℝ) - 4 * (m : ℝ) * Real.pi) :=
    lt_of_le_of_lt hδ_le (pi_div_three_lt_pi_div hD_pos)
  have hmargin_l : δ < poincareBaselineZero k m 1 - poincareSignPoint k m (1 - 1) :=
    lt_trans hδ_lt_pi
      (poincareBaselineZero_sub_poincareSignPoint_gt hk_even (by omega) hm_neg le_rfl hi₂)
  have hmargin_r : δ < poincareSignPoint k m 1 - poincareBaselineZero k m 1 :=
    lt_trans hδ_lt_pi
      (poincareSignPoint_sub_poincareBaselineZero_gt hk_even (by omega) hm_neg le_rfl hi₂)
  have hsub_mem : poincareBaselineZero k m 1 - δ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) :=
    Set.Ioo_subset_Icc_self (Ioo_poincareSignPoint_subset_Ioo hk_even le_rfl hi₂
      ⟨by linarith, by linarith⟩)
  have hadd_mem : poincareBaselineZero k m 1 + δ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) :=
    Set.Ioo_subset_Icc_self (Ioo_poincareSignPoint_subset_Ioo hk_even le_rfl hi₂
      ⟨by linarith, by linarith⟩)
  have h168_mem : (168 / 100 : ℝ) ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) := by
    have hlo : (31415 / 10000 : ℝ) < Real.pi := by
      simpa [show (3.1415 : ℝ) = 31415 / 10000 by norm_num] using Real.pi_gt_d4
    have hhi : Real.pi < (31416 / 10000 : ℝ) := by
      simpa [show (3.1416 : ℝ) = 31416 / 10000 by norm_num] using Real.pi_lt_d4
    exact ⟨by linarith, by linarith⟩
  have hadd_lt_168 : poincareBaselineZero k m 1 + δ < 168 / 100 :=
    poincareBaselineZero_one_add_dispBoundOne_lt_168 hk_even hk hm
  have hP_mono := (strictMonoOn_poincareArcP (k := k) (m := m) (by omega) hm_neg.le).monotoneOn
  have hT_bound : ∀ θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3), θ ≤ 168 / 100 →
      |poincareArcT k m θ| ≤
        (3 * δ / Real.pi) * ((k : ℝ) - 2 * Real.sqrt 3 * (m : ℝ) * Real.pi) := fun θ hθ hθle ↦ by
    have hT := abs_poincareArcT_le_of_ten_le hk_even (by omega) hm_neg.le hθ
    have hP := hP_mono hθ h168_mem hθle
    have htail := poincareArcP_168_add_tail_lt hk_even hk hm
    have hrhs := three_mul_dispBoundOne_div_pi_mul hk hm
    linarith
  have hres := abs_poincareBaselineZero_sub_poincareZero_le hk_even (by omega) hm_neg le_rfl hi₂
    hδ_pos hδ_le (hT_bound _ hsub_mem (by linarith)) (hT_bound _ hadd_mem hadd_lt_168.le)
  simpa [δ, dispBoundOne_def] using hres

/-- **Lemma 7**: For even $k \ge 50$ and $m \le -1$, the second open-arc zero
$\tilde\alpha_{k,m}^{(2)}$ of $H_{k,m}$ satisfies
$|\alpha_{k,m}^{(2)} - \tilde\alpha_{k,m}^{(2)}| \le \frac{0.1\pi}{k - 2\sqrt{3}\,m\pi}$. -/
theorem abs_poincareBaselineZero_sub_poincareZero_two_le {k m : ℤ}
    (hk_even : Even k) (hk : 50 ≤ k) (hm : m ≤ -1) :
    |poincareBaselineZero k m 2 - poincareZero k m 2| ≤
      (1 / 10 : ℝ) * Real.pi / ((k : ℝ) - 2 * Real.sqrt 3 * (m : ℝ) * Real.pi) := by
  have hm_neg : m < 0 := by omega
  have hq : 3 ≤ rankinQuotient k := rankinQuotient_ge_three hk
  have hi₂ : (2 : ℤ) ≤ rankinQuotient k - m := by omega
  set δ : ℝ := dispBoundTwo k m
  have hδ_pos : 0 < δ := dispBoundTwo_pos hk hm
  have hδ_le : δ ≤ Real.pi / (3 * ((k : ℝ) - 4 * (m : ℝ) * Real.pi)) :=
    dispBoundTwo_le_pi_div_three hk hm
  have hD_pos : 0 < (k : ℝ) - 4 * (m : ℝ) * Real.pi := by
    have hkR : (50 : ℝ) ≤ k := by exact_mod_cast hk
    have hmR : (m : ℝ) ≤ -1 := by exact_mod_cast hm
    nlinarith [Real.pi_pos]
  have hδ_lt_pi : δ < Real.pi / ((k : ℝ) - 4 * (m : ℝ) * Real.pi) :=
    lt_of_le_of_lt hδ_le (pi_div_three_lt_pi_div hD_pos)
  have hmargin_l : δ < poincareBaselineZero k m 2 - poincareSignPoint k m (2 - 1) :=
    lt_trans hδ_lt_pi
      (poincareBaselineZero_sub_poincareSignPoint_gt hk_even (by omega) hm_neg (by decide) hi₂)
  have hmargin_r : δ < poincareSignPoint k m 2 - poincareBaselineZero k m 2 :=
    lt_trans hδ_lt_pi
      (poincareSignPoint_sub_poincareBaselineZero_gt hk_even (by omega) hm_neg (by decide) hi₂)
  have hsub_mem : poincareBaselineZero k m 2 - δ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) :=
    Set.Ioo_subset_Icc_self (Ioo_poincareSignPoint_subset_Ioo hk_even (by decide) hi₂
      ⟨by linarith, by linarith⟩)
  have hadd_mem : poincareBaselineZero k m 2 + δ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) :=
    Set.Ioo_subset_Icc_self (Ioo_poincareSignPoint_subset_Ioo hk_even (by decide) hi₂
      ⟨by linarith, by linarith⟩)
  have h178_mem : (178 / 100 : ℝ) ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) := by
    have hlo : (31415 / 10000 : ℝ) < Real.pi := by
      simpa [show (3.1415 : ℝ) = 31415 / 10000 by norm_num] using Real.pi_gt_d4
    have hhi : Real.pi < (31416 / 10000 : ℝ) := by
      simpa [show (3.1416 : ℝ) = 31416 / 10000 by norm_num] using Real.pi_lt_d4
    exact ⟨by linarith, by linarith⟩
  have hadd_lt_178 : poincareBaselineZero k m 2 + δ < 178 / 100 :=
    poincareBaselineZero_two_add_dispBoundTwo_lt_178 hk_even hk hm
  have hP_mono := (strictMonoOn_poincareArcP (k := k) (m := m) (by omega) hm_neg.le).monotoneOn
  have hT_bound : ∀ θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3), θ ≤ 178 / 100 →
      |poincareArcT k m θ| ≤
        (3 * δ / Real.pi) * ((k : ℝ) - 2 * Real.sqrt 3 * (m : ℝ) * Real.pi) := fun θ hθ hθle ↦ by
    have hT := abs_poincareArcT_le_of_ten_le hk_even (by omega) hm_neg.le hθ
    have hP := hP_mono hθ h178_mem hθle
    have htail := poincareArcP_178_add_tail_lt hk hm
    have hrhs := three_mul_dispBoundTwo_div_pi_mul hk hm
    linarith
  have hres := abs_poincareBaselineZero_sub_poincareZero_le hk_even (by omega) hm_neg
    (by decide) hi₂ hδ_pos hδ_le (hT_bound _ hsub_mem (by linarith))
    (hT_bound _ hadd_mem hadd_lt_178.le)
  simpa [δ, dispBoundTwo_def] using hres

/-! ### 2. Ordering of the zeros of $H_{k,m}$ and $H_{l,m}$ (Corollaries 1–4, Lemma 12) -/

private lemma lt_of_abs_sub_le_add_lt {a b a' b' da db : ℝ}
    (ha : |a - a'| ≤ da) (hb : |b - b'| ≤ db) (hgap : da + db < b - a) :
    a' < b' := by
  have h1 := (abs_le.mp ha).1
  have h2 := (abs_le.mp hb).2
  linarith

/-- **Corollary 1**: For even integers $50 \le k < l$ with $(r_k, r_l) = (2, 0)$
and $m \le -1$, one has $\tilde\alpha_{l,m}^{(1)} < \tilde\alpha_{k,m}^{(1)}$. -/
theorem poincareZero_one_lt_of_two_zero {k l m : ℤ}
    (hk_even : Even k) (hl_even : Even l) (hk : 50 ≤ k) (hkl : k < l)
    (hmodk : weightModFour k = 2) (hmodl : weightModFour l = 0) (hm : m ≤ -1) :
    poincareZero l m 1 < poincareZero k m 1 := by
  have hdk : |poincareBaselineZero k m 1 - poincareZero k m 1| ≤ dispBoundOne k m := by
    rw [dispBoundOne_def]
    exact abs_poincareBaselineZero_sub_poincareZero_one_le hk_even hk hm
  have hdl : |poincareBaselineZero l m 1 - poincareZero l m 1| ≤ dispBoundOne l m := by
    rw [dispBoundOne_def]
    exact abs_poincareBaselineZero_sub_poincareZero_one_le hl_even (by omega) hm
  have hgap := dispBoundOne_add_lt_of_two_zero hk_even hl_even hk hkl hmodk hmodl hm
  exact lt_of_abs_sub_le_add_lt hdl hdk (by linarith)

/-- **Corollary 2**: For even integers $50 \le k < l$ with $r_k = r_l$ and
$m \le -1$, one has $\tilde\alpha_{l,m}^{(1)} < \tilde\alpha_{k,m}^{(1)}$. -/
theorem poincareZero_one_lt_of_weightModFour_eq {k l m : ℤ}
    (hk_even : Even k) (hl_even : Even l) (hk : 50 ≤ k) (hkl : k < l)
    (hmod : weightModFour k = weightModFour l) (hm : m ≤ -1) :
    poincareZero l m 1 < poincareZero k m 1 := by
  have hdk : |poincareBaselineZero k m 1 - poincareZero k m 1| ≤ dispBoundOne k m := by
    rw [dispBoundOne_def]
    exact abs_poincareBaselineZero_sub_poincareZero_one_le hk_even hk hm
  have hdl : |poincareBaselineZero l m 1 - poincareZero l m 1| ≤ dispBoundOne l m := by
    rw [dispBoundOne_def]
    exact abs_poincareBaselineZero_sub_poincareZero_one_le hl_even (by omega) hm
  have hgap := dispBoundOne_add_lt_of_weightModFour_eq hk_even hl_even hk hkl hmod hm
  exact lt_of_abs_sub_le_add_lt hdl hdk (by linarith)

/-- Non-strict form of Corollary 2: for even integers $50 \le k \le l$ with $r_k = r_l$ and
$m \le -1$, one has $\tilde\alpha_{l,m}^{(1)} \le \tilde\alpha_{k,m}^{(1)}$. -/
theorem poincareZero_one_le_of_weightModFour_eq {k l m : ℤ}
    (hk_even : Even k) (hl_even : Even l) (hk : 50 ≤ k) (hkle : k ≤ l)
    (hmod : weightModFour k = weightModFour l) (hm : m ≤ -1) :
    poincareZero l m 1 ≤ poincareZero k m 1 := by
  rcases eq_or_lt_of_le hkle with rfl | hlt
  · exact le_rfl
  · exact (poincareZero_one_lt_of_weightModFour_eq hk_even hl_even hk hlt hmod hm).le

/-- **Corollary 3**: For even $l \ge 50$ with $r_l = 2$, $m \le -1$ satisfying
$\{-2m\pi\} \le 0.99$, and $l/2 - \lambda_{l,m} - 4 \ge 50$, one has
$\tilde\alpha_{l,m}^{(1)} < \tilde\alpha_{(l - 2\lambda_{l,m} - 8)/2, m}^{(1)}$. -/
theorem poincareZero_one_lt_sub_lambdaShift_sub_four {l m : ℤ}
    (hl_even : Even l) (hl : 50 ≤ l) (hmod : weightModFour l = 2) (hm : m ≤ -1)
    (hfract_hi : Int.fract (-2 * (m : ℝ) * Real.pi) ≤ 99 / 100)
    (hlam : 50 ≤ l / 2 - lambdaShift l m - 4) :
    poincareZero l m 1 < poincareZero ((l - 2 * lambdaShift l m - 8) / 2) m 1 := by
  have hk₁_even := even_sub_two_mul_lambdaShift_sub_eight_div_two (m := m) hl_even
  have hk₁_ge : 50 ≤ (l - 2 * lambdaShift l m - 8) / 2 := by
    rw [sub_two_mul_lambdaShift_sub_eight_div_two hl_even]; exact hlam
  have hdk : |poincareBaselineZero ((l - 2 * lambdaShift l m - 8) / 2) m 1 -
      poincareZero ((l - 2 * lambdaShift l m - 8) / 2) m 1| ≤
      dispBoundOne ((l - 2 * lambdaShift l m - 8) / 2) m := by
    rw [dispBoundOne_def]
    exact abs_poincareBaselineZero_sub_poincareZero_one_le hk₁_even hk₁_ge hm
  have hdl : |poincareBaselineZero l m 1 - poincareZero l m 1| ≤ dispBoundOne l m := by
    rw [dispBoundOne_def]
    exact abs_poincareBaselineZero_sub_poincareZero_one_le hl_even hl hm
  have hgap := dispBoundOne_add_lt_sub_lambdaShift_sub_four hl_even hl hmod hm hfract_hi hlam
  exact lt_of_abs_sub_le_add_lt hdl hdk (by linarith)

/-- **Corollary 4**: For even $l \ge 50$ with $r_l = 2$ and $m \le -1$ satisfying
$0.06 \le \{-2m\pi\}$, one has
$\tilde\alpha_{(l - 2\lambda_{l,m})/2, m}^{(1)} < \tilde\alpha_{l,m}^{(1)}$.
(Note that $l/2 - \lambda_{l,m} \ge 52 \ge 50$ holds automatically by definition of
$\lambda_{l,m}$.) -/
theorem poincareZero_one_sub_lambdaShift_lt {l m : ℤ}
    (hl_even : Even l) (hl : 50 ≤ l) (hmod : weightModFour l = 2) (hm : m ≤ -1)
    (hfract_lo : (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi)) :
    poincareZero ((l - 2 * lambdaShift l m) / 2) m 1 < poincareZero l m 1 := by
  have hk₀_even := even_sub_two_mul_lambdaShift_div_two (m := m) hl_even
  have hk₀_ge : 50 ≤ (l - 2 * lambdaShift l m) / 2 :=
    le_trans (by decide) (fifty_two_le_sub_two_mul_lambdaShift_div_two (m := m) hl_even)
  have hdk : |poincareBaselineZero ((l - 2 * lambdaShift l m) / 2) m 1 -
      poincareZero ((l - 2 * lambdaShift l m) / 2) m 1| ≤
      dispBoundOne ((l - 2 * lambdaShift l m) / 2) m := by
    rw [dispBoundOne_def]
    exact abs_poincareBaselineZero_sub_poincareZero_one_le hk₀_even hk₀_ge hm
  have hdl : |poincareBaselineZero l m 1 - poincareZero l m 1| ≤ dispBoundOne l m := by
    rw [dispBoundOne_def]
    exact abs_poincareBaselineZero_sub_poincareZero_one_le hl_even hl hm
  have hgap := dispBoundOne_add_lt_sub_lambdaShift hl_even hl hmod hm hfract_lo
  exact lt_of_abs_sub_le_add_lt hdk hdl hgap

/-- **Lemma 12 (, zero-ordering conclusion)**: For even integers $50 \le k < l$
and $m \le -1$, one has $\tilde\alpha_{l,m}^{(1)} < \tilde\alpha_{k,m}^{(2)}$. -/
theorem poincareZero_one_lt_two {k l m : ℤ}
    (hk_even : Even k) (hl_even : Even l) (hk : 50 ≤ k) (hkl : k < l) (hm : m ≤ -1) :
    poincareZero l m 1 < poincareZero k m 2 := by
  have hdl : |poincareBaselineZero l m 1 - poincareZero l m 1| ≤ dispBoundOne l m := by
    rw [dispBoundOne_def]
    exact abs_poincareBaselineZero_sub_poincareZero_one_le hl_even (by omega) hm
  have hdk : |poincareBaselineZero k m 2 - poincareZero k m 2| ≤ dispBoundTwo k m := by
    rw [dispBoundTwo_def]
    exact abs_poincareBaselineZero_sub_poincareZero_two_le hk_even hk hm
  have hgap := dispBoundOne_add_dispBoundTwo_lt_two_sub_one hk_even hl_even hk hkl hm
  exact lt_of_abs_sub_le_add_lt hdl hdk hgap

/-- **Lemma 12 (, full statement)**: For even integers $50 \le k < l$ and
$m \le -1$, both $\alpha_{k,m}^{(2)} - \alpha_{l,m}^{(1)} \ge \frac{\pi}{k - 4m\pi}$ and
$\tilde\alpha_{l,m}^{(1)} < \tilde\alpha_{k,m}^{(2)}$ hold. -/
theorem poincareBaselineZero_two_sub_one_ge_and_poincareZero_lt {k l m : ℤ}
    (hk_even : Even k) (hl_even : Even l) (hk : 50 ≤ k) (hkl : k < l) (hm : m ≤ -1) :
    Real.pi / ((k : ℝ) - 4 * (m : ℝ) * Real.pi) ≤
        poincareBaselineZero k m 2 - poincareBaselineZero l m 1 ∧
      poincareZero l m 1 < poincareZero k m 2 :=
  ⟨poincareBaselineZero_two_sub_one_ge hk_even hl_even hk hkl hm,
    poincareZero_one_lt_two hk_even hl_even hk hkl hm⟩

/-! ### 3. Complete ordering in $(0, 2)$ and distinct-zero separation (Sections 2.1 & 4.3) -/

/-- Open-arc zero ordering in the $(r_k, r_l) = (0, 2)$ regime below the lower threshold: when
$50 \le k \le l/2 - \lambda_{l,m} - 4 < l$ and $\{-2m\pi\} \le 0.99$, one has
$\tilde\alpha_{l,m}^{(1)} < \tilde\alpha_{k,m}^{(1)}$. -/
theorem poincareZero_one_lt_of_zero_two_le {k l m : ℤ}
    (hk_even : Even k) (hl_even : Even l) (hk : 50 ≤ k) (hkl : k < l)
    (hkle : k ≤ l / 2 - lambdaShift l m - 4)
    (hmodk : weightModFour k = 0) (hmodl : weightModFour l = 2) (hm : m ≤ -1)
    (hfract_hi : Int.fract (-2 * (m : ℝ) * Real.pi) ≤ 99 / 100) :
    poincareZero l m 1 < poincareZero k m 1 := by
  have hlam : 50 ≤ l / 2 - lambdaShift l m - 4 := le_trans hk hkle
  have hk₁_eq : (l - 2 * lambdaShift l m - 8) / 2 = l / 2 - lambdaShift l m - 4 :=
    sub_two_mul_lambdaShift_sub_eight_div_two hl_even
  have h1 := poincareZero_one_lt_sub_lambdaShift_sub_four hl_even (by omega) hmodl hm
    hfract_hi hlam
  have h2 := poincareZero_one_le_of_weightModFour_eq hk_even
    (even_sub_two_mul_lambdaShift_sub_eight_div_two (m := m) hl_even) hk
    (by rw [hk₁_eq]; exact hkle)
    (by rw [hmodk, weightModFour_sub_two_mul_lambdaShift_sub_eight_div_two hl_even]) hm
  exact lt_of_lt_of_le h1 h2

/-- Open-arc zero ordering in the $(r_k, r_l) = (0, 2)$ regime above the upper threshold: when
$50 \le l/2 - \lambda_{l,m} \le k < l$ and $0.06 \le \{-2m\pi\}$, one has
$\tilde\alpha_{k,m}^{(1)} < \tilde\alpha_{l,m}^{(1)} < \tilde\alpha_{k,m}^{(2)}$. -/
theorem poincareZero_one_between_of_zero_two_ge {k l m : ℤ}
    (hk_even : Even k) (hl_even : Even l) (hk : 50 ≤ k) (hkl : k < l)
    (hlek : l / 2 - lambdaShift l m ≤ k)
    (hmodk : weightModFour k = 0) (hmodl : weightModFour l = 2) (hm : m ≤ -1)
    (hfract_lo : (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi)) :
    poincareZero k m 1 < poincareZero l m 1 ∧ poincareZero l m 1 < poincareZero k m 2 := by
  have hk₀_eq : (l - 2 * lambdaShift l m) / 2 = l / 2 - lambdaShift l m :=
    sub_two_mul_lambdaShift_div_two hl_even
  have hk₀_even := even_sub_two_mul_lambdaShift_div_two (m := m) hl_even
  have hk₀_ge : 50 ≤ (l - 2 * lambdaShift l m) / 2 :=
    le_trans (by decide) (fifty_two_le_sub_two_mul_lambdaShift_div_two (m := m) hl_even)
  have h1 := poincareZero_one_le_of_weightModFour_eq hk₀_even hk_even hk₀_ge
    (by rw [hk₀_eq]; exact hlek)
    (by rw [weightModFour_sub_two_mul_lambdaShift_div_two hl_even, hmodk]) hm
  have h2 := poincareZero_one_sub_lambdaShift_lt hl_even (by omega) hmodl hm hfract_lo
  have h3 := poincareZero_one_lt_two hk_even hl_even hk hkl hm
  exact ⟨lt_of_le_of_lt h1 h2, h3⟩

/-- **Distinct-zero separation**: For even weights $50 \le k < l$ and $m < 0$ with
$0.06 \le \{-2m\pi\} \le 0.99$, the Poincaré series $G_k(\cdot, m)$ does not vanish at the first
open-arc zero $e^{i\tilde\alpha_{l,m}^{(1)}}$ of $G_l(\cdot, m)$. -/
theorem poincareSeries_unitCircleUHP_poincareZero_one_ne_zero {k l m : ℤ}
    (hk_even : Even k) (hl_even : Even l) (hk : 50 ≤ k) (hkl : k < l)
    (hm : m < 0) (hfract_lo : (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi))
    (hfract_hi : Int.fract (-2 * (m : ℝ) * Real.pi) ≤ 99 / 100) :
    poincareSeries k m (unitCircleUHP (poincareZero l m 1)) ≠ 0 := by
  have hm1 : m ≤ -1 := by omega
  have hql : 3 ≤ rankinQuotient l := rankinQuotient_ge_three (by omega)
  have hqk : 3 ≤ rankinQuotient k := rankinQuotient_ge_three hk
  have hmem_l : poincareZero l m 1 ∈ Set.Ioo (Real.pi / 2) (2 * Real.pi / 3) :=
    poincareZero_mem_Ioo hl_even (by omega) hm.le (Or.inl hm1) le_rfl (by omega)
  intro hzero
  obtain ⟨i, hi_mem, hi_eq⟩ :=
    (poincareSeries_unitCircleUHP_eq_zero_iff_exists_poincareZero hk_even (by omega) hm.le
      (Or.inl hm1) hmem_l).mp hzero
  have hi_ge1 : (1 : ℤ) ≤ i := hi_mem.1
  have hmono_one : poincareZero k m 1 ≤ poincareZero k m i :=
    poincareZero_mono hk_even (by omega) hm.le (Or.inl hm1) le_rfl hi_mem.2 hi_ge1
  rcases weightModFour_eq_zero_or_two hk_even with hmk | hmk <;>
    rcases weightModFour_eq_zero_or_two hl_even with hml | hml
  · have hlt := poincareZero_one_lt_of_weightModFour_eq hk_even hl_even hk hkl
      (by rw [hmk, hml]) hm1
    linarith
  · have hk_mod4 : k % 4 = 0 := by rwa [weightModFour_def] at hmk
    have hk₀_mod4 : (l / 2 - lambdaShift l m) % 4 = 0 := mod_four_sub_lambdaShift l m
    by_cases hle : k ≤ l / 2 - lambdaShift l m - 4
    · have hlt := poincareZero_one_lt_of_zero_two_le hk_even hl_even hk hkl hle hmk hml hm1
        hfract_hi
      linarith
    · have hge : l / 2 - lambdaShift l m ≤ k := by omega
      obtain ⟨hlt1, hlt2⟩ := poincareZero_one_between_of_zero_two_ge hk_even hl_even hk hkl hge
        hmk hml hm1 hfract_lo
      by_cases hi1 : i = 1
      · rw [hi1] at hi_eq; linarith
      · have hi2 : (2 : ℤ) ≤ i := by omega
        have hmono_two : poincareZero k m 2 ≤ poincareZero k m i :=
          poincareZero_mono hk_even (by omega) hm.le (Or.inl hm1) (by decide) hi_mem.2 hi2
        linarith
  · have hlt := poincareZero_one_lt_of_two_zero hk_even hl_even hk hkl hmk hml hm1
    linarith
  · have hlt := poincareZero_one_lt_of_weightModFour_eq hk_even hl_even hk hkl
      (by rw [hmk, hml]) hm1
    linarith

/-- For any even integer $l \ge 50$ and negative integer $m < 0$ with
$0.06 \le \{-2m\pi\} \le 0.99$, there exists $z \in \mathbb{H}$ (namely
$z = e^{i\tilde\alpha_{l,m}^{(1)}}$) which is a zero of $G_l(z, m)$ and is not a zero of
$G_k(z, m)$ for any even integer $50 \le k < l$. -/
theorem exists_poincareSeries_zero_ne_zero_of_lt {l m : ℤ}
    (hl_even : Even l) (hl : 50 ≤ l) (hm : m < 0)
    (hfract_lo : (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi))
    (hfract_hi : Int.fract (-2 * (m : ℝ) * Real.pi) ≤ 99 / 100) :
    ∃ z : ℍ, poincareSeries l m z = 0 ∧
      ∀ k : ℤ, Even k → 50 ≤ k → k < l → poincareSeries k m z ≠ 0 := by
  have hm1 : m ≤ -1 := by omega
  have hql : 3 ≤ rankinQuotient l := rankinQuotient_ge_three hl
  refine ⟨unitCircleUHP (poincareZero l m 1),
    poincareSeries_unitCircleUHP_poincareZero hl_even (by omega) hm.le (Or.inl hm1) le_rfl
      (by omega),
    fun k hk_even hk hkl ↦
      poincareSeries_unitCircleUHP_poincareZero_one_ne_zero hk_even hl_even hk hkl hm
        hfract_lo hfract_hi⟩

/-! ### 4. Abstract pole-order remark and Theorem 1 -/

/-- **Abstract remark (pole order at $i\infty$)**: For any even integers $k, k_1, k_2 \ge 4$ and
any negative integer $m < 0$, $G_k(z, m)$ cannot equal $G_{k_1}(z, m) G_{k_2}(z, m)$ as functions
on $\mathbb{H}$, since the left-hand side has a pole of order $-m$ at $i\infty$ while the
right-hand side has a pole of order $-2m > -m$. -/
theorem poincareSeries_ne_mul_of_neg {k k₁ k₂ m : ℤ}
    (hk_even : Even k) (hk₁_even : Even k₁) (hk₂_even : Even k₂)
    (hk : 4 ≤ k) (hk₁ : 4 ≤ k₁) (hk₂ : 4 ≤ k₂) (hm : m < 0) :
    (fun z : ℍ ↦ poincareSeries k m z) ≠
      (fun z : ℍ ↦ poincareSeries k₁ m z * poincareSeries k₂ m z) := by
  intro heq
  have hm_le : m ≤ 0 := hm.le
  have h1 := tendsto_discriminantPowMulPoincare_atImInfty (k := k) (m := m) (by omega) hk_even hm_le
  have h2 := tendsto_discriminantPowMulPoincare_atImInfty (k := k₁) (m := m) (by omega) hk₁_even
    hm_le
  have h3 := tendsto_discriminantPowMulPoincare_atImInfty (k := k₂) (m := m) (by omega) hk₂_even
    hm_le
  have hΔ0 : Filter.Tendsto (fun z : ℍ ↦ ModularForm.discriminant z) atImInfty (nhds 0) :=
    ModularForm.discriminant_isZeroAtImInfty
  have hpos : 0 < (-m).toNat := by omega
  have hΔpow : Filter.Tendsto (fun z : ℍ ↦ ModularForm.discriminant z ^ (-m).toNat)
      atImInfty (nhds 0) := by
    simpa [zero_pow hpos.ne'] using hΔ0.pow (-m).toNat
  have hlhs : Filter.Tendsto
      (fun z : ℍ ↦ ModularForm.discriminant z ^ (-m).toNat *
        discriminantPowMulPoincare (k := k) (m := m) (by omega) hk_even hm_le z)
      atImInfty (nhds 0) := by
    simpa using hΔpow.mul h1
  have hrhs : Filter.Tendsto
      (fun z : ℍ ↦
        discriminantPowMulPoincare (k := k₁) (m := m) (by omega) hk₁_even hm_le z *
        discriminantPowMulPoincare (k := k₂) (m := m) (by omega) hk₂_even hm_le z)
      atImInfty (nhds 1) := by
    simpa using h2.mul h3
  have hfun_eq :
      (fun z : ℍ ↦ ModularForm.discriminant z ^ (-m).toNat *
        discriminantPowMulPoincare (k := k) (m := m) (by omega) hk_even hm_le z) =
      (fun z : ℍ ↦
        discriminantPowMulPoincare (k := k₁) (m := m) (by omega) hk₁_even hm_le z *
        discriminantPowMulPoincare (k := k₂) (m := m) (by omega) hk₂_even hm_le z) := by
    funext z
    have hz : poincareSeries k m z = poincareSeries k₁ m z * poincareSeries k₂ m z :=
      congrFun heq z
    rw [discriminantPowMulPoincare_apply, discriminantPowMulPoincare_apply,
      discriminantPowMulPoincare_apply, hz]
    ring
  rw [hfun_eq] at hlhs
  exact zero_ne_one (tendsto_nhds_unique hlhs hrhs)

/-- **Theorem 1 (, pointwise separation)**: For integers $s, t \ge 1$, $m < 0$ with
$0.06 \le \{-2m\pi\} \le 0.99$, and even integers $k_i, l_j \ge 50$ ($1 \le i \le s$,
$1 \le j \le t$) satisfying $k_i \neq l_j$ for all $i, j$, there exists $z \in \mathbb{H}$ such
that $\prod_{i=1}^s G_{k_i}(z, m) \neq \prod_{j=1}^t G_{l_j}(z, m)$. -/
theorem exists_prod_poincareSeries_ne {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) {m : ℤ}
    (hm : m < 0) (hfract_lo : (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi))
    (hfract_hi : Int.fract (-2 * (m : ℝ) * Real.pi) ≤ 99 / 100)
    {k : Fin s → ℤ} {l : Fin t → ℤ}
    (hk_even : ∀ i, Even (k i)) (hk_ge : ∀ i, 50 ≤ k i)
    (hl_even : ∀ j, Even (l j)) (hl_ge : ∀ j, 50 ≤ l j)
    (hdisj : ∀ i j, k i ≠ l j) :
    ∃ z : ℍ, (∏ i : Fin s, poincareSeries (k i) m z) ≠
      (∏ j : Fin t, poincareSeries (l j) m z) := by
  have hne_s : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  have hne_t : (Finset.univ : Finset (Fin t)).Nonempty := ⟨⟨0, ht⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin s)) k hne_s
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin t)) l hne_t
  rcases lt_or_gt_of_ne (hdisj i₀ j₀) with hlt | hgt
  · obtain ⟨z, hz_zero, hz_ne⟩ := exists_poincareSeries_zero_ne_zero_of_lt (hl_even j₀)
      (hl_ge j₀) hm hfract_lo hfract_hi
    refine ⟨z, ?_⟩
    have hprod_r : (∏ j : Fin t, poincareSeries (l j) m z) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) hz_zero
    have hprod_l : (∏ i : Fin s, poincareSeries (k i) m z) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦
        hz_ne (k i) (hk_even i) (hk_ge i) (lt_of_le_of_lt (hi₀_max i (Finset.mem_univ i)) hlt)
    rw [hprod_r]; exact hprod_l
  · obtain ⟨z, hz_zero, hz_ne⟩ := exists_poincareSeries_zero_ne_zero_of_lt (hk_even i₀)
      (hk_ge i₀) hm hfract_lo hfract_hi
    refine ⟨z, ?_⟩
    have hprod_l : (∏ i : Fin s, poincareSeries (k i) m z) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) hz_zero
    have hprod_r : (∏ j : Fin t, poincareSeries (l j) m z) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦
        hz_ne (l j) (hl_even j) (hl_ge j) (lt_of_le_of_lt (hj₀_max j (Finset.mem_univ j)) hgt)
    rw [hprod_l]; exact hprod_r.symm

/-- **Theorem 1**: Let $s, t \ge 1$ and $m < 0$ be integers with
$0.06 \le \{-2m\pi\} \le 0.99$. For any even integers $k_i, l_j \ge 50$ ($1 \le i \le s$,
$1 \le j \le t$) such that $k_i \neq l_j$ for all $i, j$, the monomials
$z \mapsto \prod_{i=1}^s G_{k_i}(z, m)$ and $z \mapsto \prod_{j=1}^t G_{l_j}(z, m)$ are not equal
as functions on $\mathbb{H}$. -/
theorem prod_poincareSeries_ne {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) {m : ℤ}
    (hm : m < 0) (hfract_lo : (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi))
    (hfract_hi : Int.fract (-2 * (m : ℝ) * Real.pi) ≤ 99 / 100)
    {k : Fin s → ℤ} {l : Fin t → ℤ}
    (hk_even : ∀ i, Even (k i)) (hk_ge : ∀ i, 50 ≤ k i)
    (hl_even : ∀ j, Even (l j)) (hl_ge : ∀ j, 50 ≤ l j)
    (hdisj : ∀ i j, k i ≠ l j) :
    (fun z : ℍ ↦ ∏ i : Fin s, poincareSeries (k i) m z) ≠
      (fun z : ℍ ↦ ∏ j : Fin t, poincareSeries (l j) m z) := by
  intro heq
  obtain ⟨z, hz⟩ := exists_prod_poincareSeries_ne hs ht hm hfract_lo hfract_hi
    hk_even hk_ge hl_even hl_ge hdisj
  exact hz (congrFun heq z)

/-- Concrete non-vacuity witness for Theorem 1: at $m = -1$, $s = 1$, $t = 2$,
$k = (54)$, and $l = (50, 52)$, all hypotheses of Theorem 1 hold simultaneously and yield
$G_{54}(\cdot, -1) \neq G_{50}(\cdot, -1) G_{52}(\cdot, -1)$. -/
theorem theorem_main_nonvacuous :
    (fun z : ℍ ↦ poincareSeries 54 (-1) z) ≠
      (fun z : ℍ ↦ poincareSeries 50 (-1) z * poincareSeries 52 (-1) z) := by
  have hadm := isAdmissibleNegIndex_iff.mp isAdmissibleNegIndex_neg_one
  have hmain := prod_poincareSeries_ne (s := 1) (t := 2) le_rfl (by decide)
    hadm.1 hadm.2.1 hadm.2.2
    (k := ![54]) (l := ![50, 52])
    (fun i ↦ by fin_cases i; decide)
    (fun i ↦ by fin_cases i; decide)
    (fun j ↦ by fin_cases j <;> decide)
    (fun j ↦ by fin_cases j <;> decide)
    (fun i j ↦ by fin_cases i; fin_cases j <;> decide)
  simpa [Fin.prod_univ_one, Fin.prod_univ_two] using hmain

end Papers.arxiv_2609_28350
