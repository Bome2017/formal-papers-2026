module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiyoshi Sogo, "Divergent series in Gauss's
   diary and their extensions", arXiv:2601.08456, https://arxiv.org/abs/2601.08456. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.PoissonSummation
public import Papers.arxiv_2601_08456.Defs

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Numerical Evaluations, Concluding Remarks, and Erratum Counterexample

Certified rational bounds, Section 3 concluding remarks, and the unsigned-recap erratum
counterexample for Kiyoshi Sogo, *Divergent series in Gauss's diary and their extensions*
(`arXiv:2601.08456`), proved under standard Lean axioms:

1. **Certified rational bounds** for the polygonal series $S_3^{(1)}(1/2)$, $S_3^{(1)}(1/3)$,
   $S_4^{(1)}(1/2)$, $S_5^{(1)}(1/2)$, the inverted pentagonal series at $p = 1/2$, the trigonal
   infinite product $Q_\infty(1/2)$ and Cesàro limit $L(1/2)$, and the $q$-Pochhammer series
   $S_1^{(2)}(1/2)$, $S_2^{(2)}(1/2)$ and inverted series at $\kappa = 2, 3$ and $p = 1/2$.
2. **Euler's dual geometric series** for $|x| < 1$ and $|x| > 1$, including the evaluations at
   $x = 2$, together with the distributional Poisson summation identities for the Dirac comb and
   alternating Dirac comb.
3. **Unsigned-recap counterexample** showing that omitting the alternating sign $(-1)^n$ in
   $S_\rho^{(1)}(q)$ yields a strictly different value already at $\rho = 3$, $q = 1/2$.
-/

public section

namespace Papers.arxiv_2601_08456

open scoped FourierTransform

/-! ### 1. Elementary Tail, Product, and Alternating-Series Helpers -/

private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have h1 : 1 - x ≤ (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-x)]
  exact (le_inv_comm₀ (Real.exp_pos x) (by linarith)).mpr h1

private lemma prod_range_le {f g : ℕ → ℝ} (n : ℕ) (h0 : ∀ k, 0 ≤ f k) (hfg : ∀ k, f k ≤ g k) :
    ∏ k ∈ Finset.range n, f k ≤ ∏ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact mul_le_mul ih (hfg m) (h0 m) (Finset.prod_nonneg fun k _ ↦ (h0 k).trans (hfg k))

private lemma tsum_bounds_of_geom_tail {f : ℕ → ℝ} (N : ℕ) (C r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (htail : ∀ k : ℕ, |f (k + N)| ≤ C * r ^ k) :
    (∑ n ∈ Finset.range N, f n) - C / (1 - r) ≤ (∑' n : ℕ, f n) ∧
      (∑' n : ℕ, f n) ≤ (∑ n ∈ Finset.range N, f n) + C / (1 - r) := by
  have hgeom : HasSum (fun k : ℕ ↦ C * r ^ k) (C / (1 - r)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hr0 hr1).mul_left C
  have htail_summ : Summable fun k : ℕ ↦ f (k + N) :=
    Summable.of_norm_bounded hgeom.summable fun k ↦ by
      simpa [Real.norm_eq_abs] using htail k
  have hf_summ : Summable f := (summable_nat_add_iff N).mp htail_summ
  have hsplit : (∑ n ∈ Finset.range N, f n) + ∑' k : ℕ, f (k + N) = ∑' n : ℕ, f n :=
    hf_summ.sum_add_tsum_nat_add N
  have habs : |∑' k : ℕ, f (k + N)| ≤ C / (1 - r) := by
    calc |∑' k : ℕ, f (k + N)|
        = ‖∑' k : ℕ, f (k + N)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖f (k + N)‖ := norm_tsum_le_tsum_norm htail_summ.norm
      _ ≤ ∑' k : ℕ, C * r ^ k :=
          htail_summ.norm.tsum_le_tsum (fun k ↦ by simpa [Real.norm_eq_abs] using htail k)
            hgeom.summable
      _ = C / (1 - r) := hgeom.tsum_eq
  have hle := abs_le.mp habs
  constructor <;> linarith

private lemma tsum_bounds_of_tail_sandwich {f : ℕ → ℝ} (N : ℕ) (A B r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (htail : ∀ k : ℕ, A * r ^ k ≤ f (k + N) ∧ f (k + N) ≤ B * r ^ k) :
    (∑ n ∈ Finset.range N, f n) + A / (1 - r) ≤ (∑' n : ℕ, f n) ∧
      (∑' n : ℕ, f n) ≤ (∑ n ∈ Finset.range N, f n) + B / (1 - r) := by
  have hA : HasSum (fun k : ℕ ↦ A * r ^ k) (A / (1 - r)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hr0 hr1).mul_left A
  have hB : HasSum (fun k : ℕ ↦ B * r ^ k) (B / (1 - r)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hr0 hr1).mul_left B
  have hM : Summable fun k : ℕ ↦ max |A| |B| * r ^ k :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left (max |A| |B|)
  have htail_summ : Summable fun k : ℕ ↦ f (k + N) := by
    refine Summable.of_norm_bounded hM fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    have hk := htail k
    have hrk : 0 ≤ r ^ k := pow_nonneg hr0 k
    have hA' : -(max |A| |B|) ≤ A := by linarith [neg_abs_le A, le_max_left |A| |B|]
    have hB' : B ≤ max |A| |B| := (le_abs_self B).trans (le_max_right |A| |B|)
    constructor
    · calc -(max |A| |B| * r ^ k) = -(max |A| |B|) * r ^ k := by ring
        _ ≤ A * r ^ k := mul_le_mul_of_nonneg_right hA' hrk
        _ ≤ f (k + N) := hk.1
    · calc f (k + N) ≤ B * r ^ k := hk.2
        _ ≤ max |A| |B| * r ^ k := mul_le_mul_of_nonneg_right hB' hrk
  have hf_summ : Summable f := (summable_nat_add_iff N).mp htail_summ
  have hsplit : (∑ n ∈ Finset.range N, f n) + ∑' k : ℕ, f (k + N) = ∑' n : ℕ, f n :=
    hf_summ.sum_add_tsum_nat_add N
  have hlo : A / (1 - r) ≤ ∑' k : ℕ, f (k + N) := by
    rw [← hA.tsum_eq]
    exact hA.summable.tsum_le_tsum (fun k ↦ (htail k).1) htail_summ
  have hhi : ∑' k : ℕ, f (k + N) ≤ B / (1 - r) := by
    rw [← hB.tsum_eq]
    exact htail_summ.tsum_le_tsum (fun k ↦ (htail k).2) hB.summable
  constructor <;> linarith

private lemma weierstrass_prod_lower {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k ∧ u k ≤ 1) (n : ℕ) :
    1 - ∑ k ∈ Finset.range n, u k ≤ ∏ k ∈ Finset.range n, (1 - u k) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have h1 : 0 ≤ 1 - u m := by linarith [(hu m).2]
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range m, u k :=
      Finset.sum_nonneg fun k _ ↦ (hu k).1
    have hmul : (1 - ∑ k ∈ Finset.range m, u k) * (1 - u m) ≤
        (∏ k ∈ Finset.range m, (1 - u k)) * (1 - u m) :=
      mul_le_mul_of_nonneg_right ih h1
    have hprod_nonneg : 0 ≤ (∑ k ∈ Finset.range m, u k) * u m :=
      mul_nonneg hsum_nonneg (hu m).1
    nlinarith

private lemma geom_partial_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ (1 - r)⁻¹ := by
  have h := hasSum_geometric_of_lt_one hr0 hr1
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum (Finset.range n) (fun k _ ↦ pow_nonneg hr0 k)

private lemma qPochhammer_sandwich {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {κ : ℕ} (hκ : 1 ≤ κ)
    (N k : ℕ) :
    TauCeti.qPochhammer p (p ^ κ) N * (1 - p * (p ^ κ) ^ N / (1 - p ^ κ)) ≤
        TauCeti.qPochhammer p (p ^ κ) (N + k) ∧
      TauCeti.qPochhammer p (p ^ κ) (N + k) ≤ TauCeti.qPochhammer p (p ^ κ) N := by
  have hpk0 : 0 < p ^ κ := pow_pos hp0 κ
  have hpk1 : p ^ κ < 1 := pow_lt_one₀ hp0.le hp1 (by omega)
  have hNpos : 0 < TauCeti.qPochhammer p (p ^ κ) N :=
    TauCeti.qPochhammer_pos hp1 hpk0.le hpk1.le N
  rw [TauCeti.qPochhammer_add]
  have hu : ∀ j : ℕ, 0 ≤ p * (p ^ κ) ^ N * (p ^ κ) ^ j ∧
      p * (p ^ κ) ^ N * (p ^ κ) ^ j ≤ 1 := by
    intro j
    have h1 : (p ^ κ) ^ N ≤ 1 := pow_le_one₀ hpk0.le hpk1.le
    have h2 : (p ^ κ) ^ j ≤ 1 := pow_le_one₀ hpk0.le hpk1.le
    have h3 : p * (p ^ κ) ^ N ≤ 1 := by nlinarith
    exact ⟨by positivity, by nlinarith [pow_nonneg hpk0.le j]⟩
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ hNpos.le
    rw [TauCeti.qPochhammer_def]
    have hw := weierstrass_prod_lower hu k
    have hsum : ∑ j ∈ Finset.range k, p * (p ^ κ) ^ N * (p ^ κ) ^ j ≤
        p * (p ^ κ) ^ N / (1 - p ^ κ) := by
      rw [← Finset.mul_sum, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (geom_partial_sum_le hpk0.le hpk1 k) (by positivity)
    linarith
  · calc TauCeti.qPochhammer p (p ^ κ) N * TauCeti.qPochhammer (p * (p ^ κ) ^ N) (p ^ κ) k
        ≤ TauCeti.qPochhammer p (p ^ κ) N * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hNpos.le
          rw [TauCeti.qPochhammer_def]
          have hle := prod_range_le (f := fun j ↦ 1 - p * (p ^ κ) ^ N * (p ^ κ) ^ j)
            (g := fun _ ↦ (1 : ℝ)) k (fun j ↦ by linarith [(hu j).2])
            (fun j ↦ by linarith [(hu j).1])
          simpa using hle
      _ = TauCeti.qPochhammer p (p ^ κ) N := mul_one _

private lemma ratio_qPochhammer_sandwich {a b q : ℝ}
    (hb0 : 0 ≤ b) (hba : b ≤ a) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (N k : ℕ) (hsmall : a * q ^ N / (1 - q) < 1) :
    TauCeti.qPochhammer (-a) q N / TauCeti.qPochhammer (-b) q N ≤
        TauCeti.qPochhammer (-a) q (N + k) / TauCeti.qPochhammer (-b) q (N + k) ∧
      TauCeti.qPochhammer (-a) q (N + k) / TauCeti.qPochhammer (-b) q (N + k) ≤
        (TauCeti.qPochhammer (-a) q N / TauCeti.qPochhammer (-b) q N) *
          (1 - a * q ^ N / (1 - q))⁻¹ := by
  have ha0 : 0 ≤ a := hb0.trans hba
  have hNumN : 0 < TauCeti.qPochhammer (-a) q N :=
    TauCeti.qPochhammer_pos (by linarith) hq0 hq1.le N
  have hDenN : 0 < TauCeti.qPochhammer (-b) q N :=
    TauCeti.qPochhammer_pos (by linarith) hq0 hq1.le N
  have hDenk : 1 ≤ TauCeti.qPochhammer (-b * q ^ N) q k := by
    rw [TauCeti.qPochhammer_def]
    have hle := prod_range_le (f := fun _ ↦ (1 : ℝ))
      (g := fun j ↦ 1 - -b * q ^ N * q ^ j) k (fun _ ↦ zero_le_one) fun j ↦ by
      have : 0 ≤ b * q ^ N * q ^ j := by positivity
      linarith
    simpa using hle
  have hDenk_pos : 0 < TauCeti.qPochhammer (-b * q ^ N) q k := by linarith
  have hNumk_ge : TauCeti.qPochhammer (-b * q ^ N) q k ≤ TauCeti.qPochhammer (-a * q ^ N) q k := by
    rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
    refine prod_range_le k (fun j ↦ ?_) (fun j ↦ ?_)
    · have : 0 ≤ b * q ^ N * q ^ j := by positivity
      linarith
    · have hqnj : 0 ≤ q ^ N * q ^ j := by positivity
      have hmul : b * (q ^ N * q ^ j) ≤ a * (q ^ N * q ^ j) :=
        mul_le_mul_of_nonneg_right hba hqnj
      linarith
  have hNumk_le : TauCeti.qPochhammer (-a * q ^ N) q k ≤ (1 - a * q ^ N / (1 - q))⁻¹ := by
    rw [TauCeti.qPochhammer_def]
    calc ∏ j ∈ Finset.range k, (1 - -a * q ^ N * q ^ j)
        = ∏ j ∈ Finset.range k, (1 + a * q ^ N * q ^ j) := by
          refine Finset.prod_congr rfl fun j _ ↦ by ring
      _ ≤ ∏ j ∈ Finset.range k, Real.exp (a * q ^ N * q ^ j) :=
          prod_range_le k (fun j ↦ by positivity) fun j ↦ by
            linarith [Real.add_one_le_exp (a * q ^ N * q ^ j)]
      _ = Real.exp (∑ j ∈ Finset.range k, a * q ^ N * q ^ j) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (a * q ^ N / (1 - q)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [← Finset.mul_sum, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (geom_partial_sum_le hq0 hq1 k) (by positivity)
      _ ≤ (1 - a * q ^ N / (1 - q))⁻¹ := exp_le_inv_one_sub hsmall
  have hsplit : TauCeti.qPochhammer (-a) q (N + k) / TauCeti.qPochhammer (-b) q (N + k) =
      (TauCeti.qPochhammer (-a) q N / TauCeti.qPochhammer (-b) q N) *
        (TauCeti.qPochhammer (-a * q ^ N) q k / TauCeti.qPochhammer (-b * q ^ N) q k) := by
    rw [TauCeti.qPochhammer_add, TauCeti.qPochhammer_add]
    ring
  rw [hsplit]
  have hRN_pos : 0 < TauCeti.qPochhammer (-a) q N / TauCeti.qPochhammer (-b) q N :=
    div_pos hNumN hDenN
  constructor
  · have hge1 : 1 ≤ TauCeti.qPochhammer (-a * q ^ N) q k /
        TauCeti.qPochhammer (-b * q ^ N) q k := (one_le_div hDenk_pos).mpr hNumk_ge
    nlinarith
  · refine mul_le_mul_of_nonneg_left ?_ hRN_pos.le
    calc TauCeti.qPochhammer (-a * q ^ N) q k / TauCeti.qPochhammer (-b * q ^ N) q k
        ≤ TauCeti.qPochhammer (-a * q ^ N) q k / 1 :=
          div_le_div_of_nonneg_left (by linarith) zero_lt_one hDenk
      _ = TauCeti.qPochhammer (-a * q ^ N) q k := div_one _
      _ ≤ (1 - a * q ^ N / (1 - q))⁻¹ := hNumk_le

private lemma alternating_tsum_nonneg {d : ℕ → ℝ} (hd_anti : Antitone d) (hd_summ : Summable d) :
    0 ≤ ∑' n : ℕ, (-1 : ℝ) ^ n * d n := by
  have h1 : ∀ k : ℕ, (-1 : ℝ) ^ (2 * k) = 1 := fun k ↦ by rw [pow_mul]; norm_num
  have h2 : ∀ k : ℕ, (-1 : ℝ) ^ (2 * k + 1) = -1 := fun k ↦ by rw [pow_succ, h1]; norm_num
  have h_even : Summable fun k : ℕ ↦ d (2 * k) :=
    hd_summ.comp_injective (fun _ _ h ↦ by omega)
  have h_odd : Summable fun k : ℕ ↦ d (2 * k + 1) :=
    hd_summ.comp_injective (fun _ _ h ↦ by omega)
  have h_even_alt : Summable fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k) * d (2 * k) := by
    simpa only [h1, one_mul] using h_even
  have h_odd_alt : Summable fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k + 1) * d (2 * k + 1) := by
    simpa only [h2, neg_one_mul] using h_odd.neg
  have hpair := tsum_even_add_odd (f := fun n : ℕ ↦ (-1 : ℝ) ^ n * d n) h_even_alt h_odd_alt
  rw [← hpair]
  simp only [h1, h2, one_mul, neg_one_mul, tsum_neg, ← sub_eq_add_neg]
  rw [← h_even.tsum_sub h_odd]
  exact tsum_nonneg fun k ↦ sub_nonneg.mpr (hd_anti (by omega))

private lemma alternating_tsum_bounds {d : ℕ → ℝ} (hd_anti : Antitone d)
    (hd_nonneg : ∀ n, 0 ≤ d n) (hd_summ : Summable d) :
    0 ≤ (∑' n : ℕ, (-1 : ℝ) ^ n * d n) ∧ (∑' n : ℕ, (-1 : ℝ) ^ n * d n) ≤ d 0 := by
  refine ⟨alternating_tsum_nonneg hd_anti hd_summ, ?_⟩
  have hshift : Summable fun n : ℕ ↦ (-1 : ℝ) ^ n * d n :=
    Summable.of_norm_bounded hd_summ fun n ↦ by
      rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_neg, abs_one, one_pow, one_mul,
        Real.norm_eq_abs, abs_of_nonneg (hd_nonneg n)]
  have htail_nonneg : 0 ≤ ∑' n : ℕ, (-1 : ℝ) ^ n * d (n + 1) :=
    alternating_tsum_nonneg (fun _ _ h ↦ hd_anti (by omega)) ((summable_nat_add_iff 1).mpr hd_summ)
  have hneg : (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * d (n + 1)) =
      -(∑' n : ℕ, (-1 : ℝ) ^ n * d (n + 1)) := by
    simp_rw [pow_succ, mul_neg, mul_one, neg_mul]
    exact tsum_neg
  rw [hshift.tsum_eq_zero_add, hneg]
  simp only [pow_zero, one_mul]
  linarith

/-! ### 2. Certified Rational Bounds for Polygonal Series -/

/-- Certified rational enclosure for the trigonal series $S_3^{(1)}(1/2)$. -/
theorem polygonalSeries_three_one_half_bounds :
    (0.61032 : ℝ) < polygonalSeries 3 (1 / 2) ∧ polygonalSeries 3 (1 / 2 : ℝ) < 0.61033 := by
  simp only [polygonalSeries_def]
  have htail : ∀ k : ℕ,
      |(-1 : ℝ) ^ (k + 6) * (1 / 2 : ℝ) ^ polygonalExp 3 (k + 6)| ≤
        (1 / 2 : ℝ) ^ 21 * (1 / 2 : ℝ) ^ k := by
    intro k
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity), ← pow_add]
    refine pow_le_pow_of_le_one (by positivity) (by norm_num) ?_
    rw [polygonalExp_three_left]
    have hmul : 2 * (21 + k) ≤ (k + 6) * (k + 6 + 1) := by nlinarith
    omega
  have h := tsum_bounds_of_geom_tail (f := fun n ↦ (-1 : ℝ) ^ n * (1 / 2 : ℝ) ^ polygonalExp 3 n)
    6 ((1 / 2 : ℝ) ^ 21) (1 / 2 : ℝ) (by norm_num) (by norm_num) htail
  have hsum : (∑ n ∈ Finset.range 6, (-1 : ℝ) ^ n * (1 / 2 : ℝ) ^ polygonalExp 3 n) =
      19999 / 32768 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      polygonalExp_three_left]
    norm_num
  rw [hsum] at h
  constructor <;> linarith

/-- Certified rational enclosure for the trigonal series $S_3^{(1)}(1/3)$. -/
theorem polygonalSeries_three_one_third_bounds :
    (0.70234 : ℝ) < polygonalSeries 3 (1 / 3) ∧ polygonalSeries 3 (1 / 3 : ℝ) < 0.70235 := by
  simp only [polygonalSeries_def]
  have htail : ∀ k : ℕ,
      |(-1 : ℝ) ^ (k + 5) * (1 / 3 : ℝ) ^ polygonalExp 3 (k + 5)| ≤
        (1 / 3 : ℝ) ^ 15 * (1 / 3 : ℝ) ^ k := by
    intro k
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity), ← pow_add]
    refine pow_le_pow_of_le_one (by positivity) (by norm_num) ?_
    rw [polygonalExp_three_left]
    have hmul : 2 * (15 + k) ≤ (k + 5) * (k + 5 + 1) := by nlinarith
    omega
  have h := tsum_bounds_of_geom_tail (f := fun n ↦ (-1 : ℝ) ^ n * (1 / 3 : ℝ) ^ polygonalExp 3 n)
    5 ((1 / 3 : ℝ) ^ 15) (1 / 3 : ℝ) (by norm_num) (by norm_num) htail
  have hsum : (∑ n ∈ Finset.range 5, (-1 : ℝ) ^ n * (1 / 3 : ℝ) ^ polygonalExp 3 n) =
      41473 / 59049 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      polygonalExp_three_left]
    norm_num
  rw [hsum] at h
  constructor <;> linarith

/-- Certified rational enclosure for the square series $S_4^{(1)}(1/2)$. -/
theorem polygonalSeries_four_one_half_bounds :
    (0.56056 : ℝ) < polygonalSeries 4 (1 / 2) ∧ polygonalSeries 4 (1 / 2 : ℝ) < 0.56057 := by
  simp only [polygonalSeries_def]
  have htail : ∀ k : ℕ,
      |(-1 : ℝ) ^ (k + 5) * (1 / 2 : ℝ) ^ polygonalExp 4 (k + 5)| ≤
        (1 / 2 : ℝ) ^ 25 * (1 / 2 : ℝ) ^ k := by
    intro k
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity), ← pow_add]
    refine pow_le_pow_of_le_one (by positivity) (by norm_num) ?_
    rw [polygonalExp_four_left]
    nlinarith
  have h := tsum_bounds_of_geom_tail (f := fun n ↦ (-1 : ℝ) ^ n * (1 / 2 : ℝ) ^ polygonalExp 4 n)
    5 ((1 / 2 : ℝ) ^ 25) (1 / 2 : ℝ) (by norm_num) (by norm_num) htail
  have hsum : (∑ n ∈ Finset.range 5, (-1 : ℝ) ^ n * (1 / 2 : ℝ) ^ polygonalExp 4 n) =
      36737 / 65536 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      polygonalExp_four_left]
    norm_num
  rw [hsum] at h
  constructor <;> linarith

/-- Certified rational enclosure for the pentagonal series $S_5^{(1)}(1/2)$. -/
theorem polygonalSeries_five_one_half_bounds :
    (0.53100 : ℝ) < polygonalSeries 5 (1 / 2) ∧ polygonalSeries 5 (1 / 2 : ℝ) < 0.53101 := by
  simp only [polygonalSeries_def]
  have htail : ∀ k : ℕ,
      |(-1 : ℝ) ^ (k + 4) * (1 / 2 : ℝ) ^ polygonalExp 5 (k + 4)| ≤
        (1 / 2 : ℝ) ^ 22 * (1 / 2 : ℝ) ^ k := by
    intro k
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity), ← pow_add]
    refine pow_le_pow_of_le_one (by positivity) (by norm_num) ?_
    rw [polygonalExp_five_left]
    have hmul : 2 * (22 + k) ≤ (k + 4) * (3 * (k + 4) - 1) := by
      have : 3 * (k + 4) - 1 = 3 * k + 11 := by omega
      rw [this]; nlinarith
    omega
  have h := tsum_bounds_of_geom_tail (f := fun n ↦ (-1 : ℝ) ^ n * (1 / 2 : ℝ) ^ polygonalExp 5 n)
    4 ((1 / 2 : ℝ) ^ 22) (1 / 2 : ℝ) (by norm_num) (by norm_num) htail
  have hsum : (∑ n ∈ Finset.range 4, (-1 : ℝ) ^ n * (1 / 2 : ℝ) ^ polygonalExp 5 n) =
      2175 / 4096 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      polygonalExp_five_left]
    norm_num
  rw [hsum] at h
  constructor <;> linarith

/-- Certified rational enclosure for the inverted pentagonal series at $p = 1/2$. -/
theorem polygonalInvSeries_five_one_half_bounds :
    (0.7181 : ℝ) < polygonalInvSeries 5 (1 / 2) ∧
      polygonalInvSeries 5 (1 / 2 : ℝ) < 0.7182 := by
  simp only [polygonalInvSeries_def]
  let R : ℕ → ℝ := fun n ↦
    TauCeti.qPochhammer (-(1 / 2 : ℝ)) ((1 / 2 : ℝ) ^ 6) n /
      TauCeti.qPochhammer (-((1 / 2 : ℝ) ^ 4)) ((1 / 2 : ℝ) ^ 6) n
  have hR_bound : ∀ k : ℕ, R 2 ≤ R (2 + k) ∧ R (2 + k) ≤ R 2 * (8064 / 8063 : ℝ) := by
    intro k
    have h := ratio_qPochhammer_sandwich (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ) ^ 4)
      (q := (1 / 2 : ℝ) ^ 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      2 k (by norm_num)
    have hfac : (1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ 6) ^ 2 / (1 - (1 / 2 : ℝ) ^ 6))⁻¹ =
        8064 / 8063 := by norm_num
    rw [hfac] at h
    exact h
  have hterm : ∀ n : ℕ, polygonalInvTerm 5 (1 / 2 : ℝ) n =
      (-1 : ℝ) ^ n * (1 / 4 : ℝ) ^ n * R n := by
    intro n
    rw [polygonalInvTerm_def]
    have hpow : (1 / 2 : ℝ) ^ ((5 - 3) * n) = (1 / 4 : ℝ) ^ n := by
      rw [show (5 - 3) * n = 2 * n by omega, pow_mul]; norm_num
    rw [hpow]
  have hR2 : R 2 = 24768 / 17425 := by
    simp only [R, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero]; norm_num
  have hR1 : R 1 = 24 / 17 := by
    simp only [R, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero]; norm_num
  have hR0 : R 0 = 1 := by simp [R]
  have hdiff_bound : ∀ k : ℕ,
      |(-1 : ℝ) ^ (k + 2) * (1 / 4 : ℝ) ^ (k + 2) * (R (k + 2) - R 2)| ≤
        (R 2 / 8063 * (1 / 16 : ℝ)) * (1 / 4 : ℝ) ^ k := by
    intro k
    have hk := hR_bound k
    rw [Nat.add_comm 2 k] at hk
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity), abs_of_nonneg (by linarith [hk.1]), pow_add]
    have hsub : R (k + 2) - R 2 ≤ R 2 / 8063 := by linarith [hk.2]
    have hpow2 : (1 / 4 : ℝ) ^ 2 = 1 / 16 := by norm_num
    rw [hpow2]
    calc (1 / 4 : ℝ) ^ k * (1 / 16) * (R (k + 2) - R 2)
        ≤ (1 / 4 : ℝ) ^ k * (1 / 16) * (R 2 / 8063) := by gcongr
      _ = R 2 / 8063 * (1 / 16) * (1 / 4 : ℝ) ^ k := by ring
  have hM : HasSum (fun k : ℕ ↦ (R 2 / 8063 * (1 / 16 : ℝ)) * (1 / 4 : ℝ) ^ k)
      (R 2 / 8063 * (1 / 16 : ℝ) / (1 - 1 / 4 : ℝ)) := by
    simpa [div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left _
  have hdiff_summ : Summable fun k : ℕ ↦
      (-1 : ℝ) ^ (k + 2) * (1 / 4 : ℝ) ^ (k + 2) * (R (k + 2) - R 2) :=
    Summable.of_norm_bounded hM.summable fun k ↦ by
      simpa [Real.norm_eq_abs] using hdiff_bound k
  have hmain_hasSum : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 2) * (1 / 4 : ℝ) ^ (k + 2) * R 2)
      (R 2 / 20) := by
    have h1 : HasSum (fun k : ℕ ↦ (-(1 / 4 : ℝ)) ^ k) (1 - -(1 / 4 : ℝ))⁻¹ :=
      hasSum_geometric_of_norm_lt_one (by norm_num)
    convert h1.mul_right (R 2 / 16) using 1
    · ext k
      rw [pow_add, pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num,
        show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num,
        show (-(1 / 4 : ℝ)) ^ k = (-1 : ℝ) ^ k * (1 / 4 : ℝ) ^ k by rw [← mul_pow, neg_one_mul]]
      ring
    · ring
  have htail_summ : Summable fun k : ℕ ↦ polygonalInvTerm 5 (1 / 2 : ℝ) (k + 2) := by
    refine (hmain_hasSum.summable.add hdiff_summ).congr fun k ↦ ?_
    rw [hterm]; ring
  have hsplit := ((summable_nat_add_iff 2).mp htail_summ).sum_add_tsum_nat_add 2
  have htail_eq : (∑' k : ℕ, polygonalInvTerm 5 (1 / 2 : ℝ) (k + 2)) =
      R 2 / 20 +
        ∑' k : ℕ, (-1 : ℝ) ^ (k + 2) * (1 / 4 : ℝ) ^ (k + 2) * (R (k + 2) - R 2) := by
    rw [← hmain_hasSum.tsum_eq, ← hmain_hasSum.summable.tsum_add hdiff_summ]
    exact tsum_congr fun k ↦ by rw [hterm]; ring
  have herr : |∑' k : ℕ, (-1 : ℝ) ^ (k + 2) * (1 / 4 : ℝ) ^ (k + 2) * (R (k + 2) - R 2)| ≤
      R 2 / 8063 * (1 / 16 : ℝ) / (1 - 1 / 4 : ℝ) := by
    calc |∑' k : ℕ, (-1 : ℝ) ^ (k + 2) * (1 / 4 : ℝ) ^ (k + 2) * (R (k + 2) - R 2)|
        = ‖∑' k : ℕ, (-1 : ℝ) ^ (k + 2) * (1 / 4 : ℝ) ^ (k + 2) * (R (k + 2) - R 2)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖(-1 : ℝ) ^ (k + 2) * (1 / 4 : ℝ) ^ (k + 2) * (R (k + 2) - R 2)‖ :=
          norm_tsum_le_tsum_norm hdiff_summ.norm
      _ ≤ ∑' k : ℕ, (R 2 / 8063 * (1 / 16 : ℝ)) * (1 / 4 : ℝ) ^ k :=
          hdiff_summ.norm.tsum_le_tsum (fun k ↦ by simpa [Real.norm_eq_abs] using hdiff_bound k)
            hM.summable
      _ = R 2 / 8063 * (1 / 16 : ℝ) / (1 - 1 / 4 : ℝ) := hM.tsum_eq
  have hsum2 : (∑ n ∈ Finset.range 2, polygonalInvTerm 5 (1 / 2 : ℝ) n) = 11 / 17 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hterm, hR0, hR1]
    norm_num
  have habs := abs_le.mp herr
  rw [hsum2, htail_eq] at hsplit
  rw [hR2] at hsplit habs
  constructor <;> linarith

/-! ### 3. Certified Rational Bounds for Gauss Problem 1 ($Q_\infty(1/2)$ and $L(1/2)$) -/

private lemma trigonalProdFactor_step (n : ℕ) :
    trigonalProdFactor (1 / 2 : ℝ) (n + 1) =
      trigonalProdFactor (1 / 2 : ℝ) n *
        ((1 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n) / (1 + (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n)) := by
  simp only [trigonalProdFactor_def, TauCeti.qPochhammer_succ]
  rw [mul_div_mul_comm]
  have hsq : ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by norm_num
  rw [hsq]
  ring

private lemma trigonalProdFactor_one_half_enclosures :
    trigonalProdFactor (1 / 2 : ℝ) 0 = 1 ∧
      trigonalProdFactor (1 / 2 : ℝ) 1 = 6 / 5 ∧
      ((1.270588 : ℝ) ≤ trigonalProdFactor (1 / 2 : ℝ) 2 ∧
        trigonalProdFactor (1 / 2 : ℝ) 2 ≤ 1.270589) ∧
      ((1.290135 : ℝ) ≤ trigonalProdFactor (1 / 2 : ℝ) 3 ∧
        trigonalProdFactor (1 / 2 : ℝ) 3 ≤ 1.290137) ∧
      ((1.295154 : ℝ) ≤ trigonalProdFactor (1 / 2 : ℝ) 4 ∧
        trigonalProdFactor (1 / 2 : ℝ) 4 ≤ 1.295157) ∧
      ((1.296417 : ℝ) ≤ trigonalProdFactor (1 / 2 : ℝ) 5 ∧
        trigonalProdFactor (1 / 2 : ℝ) 5 ≤ 1.296421) ∧
      ((1.296733 : ℝ) ≤ trigonalProdFactor (1 / 2 : ℝ) 6 ∧
        trigonalProdFactor (1 / 2 : ℝ) 6 ≤ 1.296738) ∧
      ((1.296812 : ℝ) ≤ trigonalProdFactor (1 / 2 : ℝ) 7 ∧
        trigonalProdFactor (1 / 2 : ℝ) 7 ≤ 1.296818) ∧
      ((1.296831 : ℝ) ≤ trigonalProdFactor (1 / 2 : ℝ) 8 ∧
        trigonalProdFactor (1 / 2 : ℝ) 8 ≤ 1.296838) := by
  have h0 : trigonalProdFactor (1 / 2 : ℝ) 0 = 1 := trigonalProdFactor_zero _
  have h1 : trigonalProdFactor (1 / 2 : ℝ) 1 = 6 / 5 := by
    rw [trigonalProdFactor_step 0, h0]; norm_num
  have h2 : (1.270588 : ℝ) ≤ trigonalProdFactor (1 / 2 : ℝ) 2 ∧
      trigonalProdFactor (1 / 2 : ℝ) 2 ≤ 1.270589 := by
    rw [trigonalProdFactor_step 1, h1]; constructor <;> norm_num
  have h3 : (1.290135 : ℝ) ≤ trigonalProdFactor (1 / 2 : ℝ) 3 ∧
      trigonalProdFactor (1 / 2 : ℝ) 3 ≤ 1.290137 := by
    rw [trigonalProdFactor_step 2]
    have hf : (1 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 2) / (1 + (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ 2) =
        66 / 65 := by norm_num
    rw [hf]; constructor <;> linarith [h2.1, h2.2]
  have h4 : (1.295154 : ℝ) ≤ trigonalProdFactor (1 / 2 : ℝ) 4 ∧
      trigonalProdFactor (1 / 2 : ℝ) 4 ≤ 1.295157 := by
    rw [trigonalProdFactor_step 3]
    have hf : (1 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 3) / (1 + (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ 3) =
        258 / 257 := by norm_num
    rw [hf]; constructor <;> linarith [h3.1, h3.2]
  have h5 : (1.296417 : ℝ) ≤ trigonalProdFactor (1 / 2 : ℝ) 5 ∧
      trigonalProdFactor (1 / 2 : ℝ) 5 ≤ 1.296421 := by
    rw [trigonalProdFactor_step 4]
    have hf : (1 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 4) / (1 + (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ 4) =
        1026 / 1025 := by norm_num
    rw [hf]; constructor <;> linarith [h4.1, h4.2]
  have h6 : (1.296733 : ℝ) ≤ trigonalProdFactor (1 / 2 : ℝ) 6 ∧
      trigonalProdFactor (1 / 2 : ℝ) 6 ≤ 1.296738 := by
    rw [trigonalProdFactor_step 5]
    have hf : (1 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 5) / (1 + (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ 5) =
        4098 / 4097 := by norm_num
    rw [hf]; constructor <;> linarith [h5.1, h5.2]
  have h7 : (1.296812 : ℝ) ≤ trigonalProdFactor (1 / 2 : ℝ) 7 ∧
      trigonalProdFactor (1 / 2 : ℝ) 7 ≤ 1.296818 := by
    rw [trigonalProdFactor_step 6]
    have hf : (1 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 6) / (1 + (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ 6) =
        16386 / 16385 := by norm_num
    rw [hf]; constructor <;> linarith [h6.1, h6.2]
  have h8 : (1.296831 : ℝ) ≤ trigonalProdFactor (1 / 2 : ℝ) 8 ∧
      trigonalProdFactor (1 / 2 : ℝ) 8 ≤ 1.296838 := by
    rw [trigonalProdFactor_step 7]
    have hf : (1 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 7) / (1 + (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ 7) =
        65538 / 65537 := by norm_num
    rw [hf]; constructor <;> linarith [h7.1, h7.2]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

private lemma tendsto_trigonalProdFactor_one_half :
    Filter.Tendsto (trigonalProdFactor (1 / 2 : ℝ)) Filter.atTop
      (nhds (trigonalQInf (1 / 2 : ℝ))) := by
  have hq : ‖(1 / 2 : ℝ) ^ 2‖ < 1 := by norm_num
  have hnum := TauCeti.tendsto_qPochhammer hq (-(1 / 2 : ℝ))
  have hden := TauCeti.tendsto_qPochhammer hq (-((1 / 2 : ℝ) ^ 2))
  have hden_ne : TauCeti.qPochhammerInf (-((1 / 2 : ℝ) ^ 2)) ((1 / 2 : ℝ) ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hfun : trigonalProdFactor (1 / 2 : ℝ) =
      TauCeti.qPochhammer (-(1 / 2 : ℝ)) ((1 / 2 : ℝ) ^ 2) /
        TauCeti.qPochhammer (-((1 / 2 : ℝ) ^ 2)) ((1 / 2 : ℝ) ^ 2) := by
    funext n; exact trigonalProdFactor_def _ n
  rw [hfun, trigonalQInf_def]
  exact hnum.div hden hden_ne

private lemma trigonalProdFactor_one_half_monotone :
    Monotone (trigonalProdFactor (1 / 2 : ℝ)) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [trigonalProdFactor_step]
  have hpos : 0 < trigonalProdFactor (1 / 2 : ℝ) n := by
    rw [trigonalProdFactor_def]
    exact div_pos (TauCeti.qPochhammer_pos (by norm_num) (by norm_num) (by norm_num) n)
      (TauCeti.qPochhammer_pos (by norm_num) (by norm_num) (by norm_num) n)
  have hge1 : 1 ≤ (1 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n) /
      (1 + (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n) := by
    rw [one_le_div (by positivity)]
    have : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
    linarith
  nlinarith

private lemma trigonalQInf_one_half_tight :
    trigonalProdFactor (1 / 2 : ℝ) 8 ≤ trigonalQInf (1 / 2 : ℝ) ∧
      trigonalQInf (1 / 2 : ℝ) ≤
        trigonalProdFactor (1 / 2 : ℝ) 8 * (98304 / 98303 : ℝ) := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ trigonalProdFactor (1 / 2 : ℝ) (k + 8))
      Filter.atTop (nhds (trigonalQInf (1 / 2 : ℝ))) :=
    tendsto_trigonalProdFactor_one_half.comp (Filter.tendsto_add_atTop_nat 8)
  have hbound : ∀ k : ℕ, trigonalProdFactor (1 / 2 : ℝ) 8 ≤
      trigonalProdFactor (1 / 2 : ℝ) (k + 8) ∧
      trigonalProdFactor (1 / 2 : ℝ) (k + 8) ≤
        trigonalProdFactor (1 / 2 : ℝ) 8 * (98304 / 98303 : ℝ) := by
    intro k
    have h := ratio_qPochhammer_sandwich (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ) ^ 2)
      (q := (1 / 2 : ℝ) ^ 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      8 k (by norm_num)
    have hfac : (1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ 2) ^ 8 / (1 - (1 / 2 : ℝ) ^ 2))⁻¹ =
        98304 / 98303 := by norm_num
    rw [hfac, Nat.add_comm 8 k] at h
    simpa only [trigonalProdFactor_def] using h
  exact ⟨ge_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ (hbound k).1),
    le_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ (hbound k).2)⟩

/-- Certified rational enclosure for $Q_\infty(1/2)$. -/
theorem trigonalQInf_one_half_bounds :
    (1.2968 : ℝ) < trigonalQInf (1 / 2) ∧ trigonalQInf (1 / 2 : ℝ) < 1.2969 := by
  have henc := trigonalProdFactor_one_half_enclosures
  have ht := trigonalQInf_one_half_tight
  have h8 := henc.2.2.2.2.2.2.2.2
  constructor <;> linarith [ht.1, ht.2, h8.1, h8.2]

/-- Certified rational enclosure for the Cesàro limit $L(1/2)$ of Gauss Problem 1. -/
theorem trigonalCesaroLimit_one_half_bounds :
    (0.4275 : ℝ) < trigonalCesaroLimit (1 / 2) ∧ trigonalCesaroLimit (1 / 2 : ℝ) < 0.4276 := by
  simp only [trigonalCesaroLimit_def]
  let a : ℕ → ℝ := trigonalProdFactor (1 / 2 : ℝ)
  let Q : ℝ := trigonalQInf (1 / 2 : ℝ)
  let d : ℕ → ℝ := fun n ↦ Q - a n
  have hmono : Monotone a := trigonalProdFactor_one_half_monotone
  have hleQ : ∀ n : ℕ, a n ≤ Q := fun n ↦
    ge_of_tendsto tendsto_trigonalProdFactor_one_half
      (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hmono hm⟩)
  have hd_nonneg : ∀ n : ℕ, 0 ≤ d n := fun n ↦ sub_nonneg.mpr (hleQ n)
  have hd_anti : Antitone d := fun _ _ hmn ↦ sub_le_sub_left (hmono hmn) Q
  have hd_le_geom : ∀ n : ℕ, d n ≤ 4 * (1 / 4 : ℝ) ^ n := by
    intro n
    have hlim_n : Filter.Tendsto (fun k : ℕ ↦ a (k + n)) Filter.atTop (nhds Q) :=
      tendsto_trigonalProdFactor_one_half.comp (Filter.tendsto_add_atTop_nat n)
    have hpow_le : ((1 / 2 : ℝ) ^ 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hsmall : (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ 2) ^ n / (1 - (1 / 2 : ℝ) ^ 2) < 1 := by
      have hden : (1 - (1 / 2 : ℝ) ^ 2) = 3 / 4 := by norm_num
      rw [hden]; linarith
    have hQ_le : Q ≤ a n *
        (1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ 2) ^ n / (1 - (1 / 2 : ℝ) ^ 2))⁻¹ := by
      refine le_of_tendsto hlim_n (Filter.Eventually.of_forall fun k ↦ ?_)
      have h := (ratio_qPochhammer_sandwich (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ) ^ 2)
        (q := (1 / 2 : ℝ) ^ 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        n k hsmall).2
      rw [Nat.add_comm n k] at h
      simpa only [a, trigonalProdFactor_def] using h
    have han_le : a n ≤ 2 := by linarith [hleQ n, trigonalQInf_one_half_bounds.2]
    set t : ℝ := (2 / 3 : ℝ) * (1 / 4 : ℝ) ^ n with ht_def
    have ht_eq : (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ 2) ^ n / (1 - (1 / 2 : ℝ) ^ 2) = t := by
      rw [ht_def, show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]; ring
    have ht_nonneg : 0 ≤ t := by rw [ht_def]; positivity
    have ht_le : t ≤ 2 / 3 := by
      have : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [ht_def]; linarith
    have hinv_ge : 1 ≤ (1 - t)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
    have hinv_sub : (1 - t)⁻¹ - 1 ≤ 3 * t := by
      rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    rw [ht_eq] at hQ_le
    have h1 : Q - a n ≤ a n * ((1 - t)⁻¹ - 1) := by linarith
    have h2 : a n * ((1 - t)⁻¹ - 1) ≤ 2 * (3 * t) := by
      calc a n * ((1 - t)⁻¹ - 1) ≤ 2 * ((1 - t)⁻¹ - 1) :=
            mul_le_mul_of_nonneg_right han_le (by linarith)
        _ ≤ 2 * (3 * t) := by linarith
    change Q - a n ≤ 4 * (1 / 4 : ℝ) ^ n
    rw [ht_def] at h2
    linarith
  have hd_summ : Summable d :=
    Summable.of_nonneg_of_le hd_nonneg hd_le_geom
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 4)
  have hf_summ : Summable fun n : ℕ ↦ (-1 : ℝ) ^ n * (a n - Q) :=
    Summable.of_norm_bounded hd_summ fun n ↦ by
      rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_neg, abs_one, one_pow, one_mul,
        Real.norm_eq_abs, show a n - Q = -(Q - a n) by ring, abs_neg,
        abs_of_nonneg (hd_nonneg n)]
  have hsplit := hf_summ.sum_add_tsum_nat_add 8
  have htail_eq : (∑' k : ℕ, (-1 : ℝ) ^ (k + 8) * (a (k + 8) - Q)) =
      -(∑' k : ℕ, (-1 : ℝ) ^ k * d (k + 8)) := by
    rw [← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    rw [pow_add, show (-1 : ℝ) ^ 8 = 1 by norm_num, mul_one]
    change (-1 : ℝ) ^ k * (a (k + 8) - Q) = -((-1 : ℝ) ^ k * (Q - a (k + 8)))
    ring
  have htail_bounds := alternating_tsum_bounds (d := fun k ↦ d (k + 8))
    (fun _ _ hmn ↦ hd_anti (by omega)) (fun k ↦ hd_nonneg (k + 8))
    ((summable_nat_add_iff 8).mpr hd_summ)
  have hsum8 : (∑ n ∈ Finset.range 8, (-1 : ℝ) ^ n * (a n - Q)) =
      a 0 - a 1 + a 2 - a 3 + a 4 - a 5 + a 6 - a 7 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    ring
  rcases trigonalProdFactor_one_half_enclosures with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hQ_hi : Q ≤ 1.296852 := by
    change trigonalQInf (1 / 2 : ℝ) ≤ 1.296852
    linarith [trigonalQInf_one_half_tight.2, h8.2]
  have hd8 : d 8 = Q - a 8 := rfl
  change (0.4275 : ℝ) < Q / 2 + ∑' n : ℕ, (-1 : ℝ) ^ n * (a n - Q) ∧
    Q / 2 + ∑' n : ℕ, (-1 : ℝ) ^ n * (a n - Q) < 0.4276
  rw [← hsplit, hsum8, htail_eq]
  constructor <;>
    linarith [htail_bounds.1, htail_bounds.2, hd8, hQ_hi,
      h0, h1, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]

/-! ### 4. Certified Rational Bounds for $q$-Pochhammer Series -/

private lemma pochhammerSeries_bounds_of_cut {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {κ : ℕ} (hκ : 1 ≤ κ) (N : ℕ) :
    (∑ n ∈ Finset.range N, p ^ n * TauCeti.qPochhammer p (p ^ κ) n) +
        p ^ N * (TauCeti.qPochhammer p (p ^ κ) N *
          (1 - p * (p ^ κ) ^ N / (1 - p ^ κ))) / (1 - p) ≤
        pochhammerSeries κ p ∧
      pochhammerSeries κ p ≤
        (∑ n ∈ Finset.range N, p ^ n * TauCeti.qPochhammer p (p ^ κ) n) +
          p ^ N * TauCeti.qPochhammer p (p ^ κ) N / (1 - p) := by
  rw [pochhammerSeries_def]
  set cN : ℝ := TauCeti.qPochhammer p (p ^ κ) N
  refine tsum_bounds_of_tail_sandwich N
    (p ^ N * (cN * (1 - p * (p ^ κ) ^ N / (1 - p ^ κ)))) (p ^ N * cN) p hp0.le hp1 fun k ↦ ?_
  have hs := qPochhammer_sandwich hp0 hp1 hκ N k
  rw [Nat.add_comm N k] at hs
  rw [pow_add]
  have hpk : 0 ≤ p ^ N * p ^ k := by positivity
  constructor
  · calc p ^ N * (cN * (1 - p * (p ^ κ) ^ N / (1 - p ^ κ))) * p ^ k
        = (p ^ N * p ^ k) * (cN * (1 - p * (p ^ κ) ^ N / (1 - p ^ κ))) := by ring
      _ ≤ (p ^ N * p ^ k) * TauCeti.qPochhammer p (p ^ κ) (k + N) :=
          mul_le_mul_of_nonneg_left hs.1 hpk
      _ = p ^ k * p ^ N * TauCeti.qPochhammer p (p ^ κ) (k + N) := by ring
  · calc p ^ k * p ^ N * TauCeti.qPochhammer p (p ^ κ) (k + N)
        = (p ^ N * p ^ k) * TauCeti.qPochhammer p (p ^ κ) (k + N) := by ring
      _ ≤ (p ^ N * p ^ k) * cN := mul_le_mul_of_nonneg_left hs.2 hpk
      _ = p ^ N * cN * p ^ k := by ring

private lemma pochhammerInvSeries_bounds_of_cut {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {κ : ℕ} (hκ : 2 ≤ κ) (N : ℕ)
    (hlb : 0 < 1 - p * (p ^ κ) ^ N / (1 - p ^ κ)) :
    -((∑ n ∈ Finset.range N,
          p ^ ((κ - 1) * n + 1) / TauCeti.qPochhammer p (p ^ κ) (n + 1)) +
        (p ^ ((κ - 1) * N + 1) /
          (TauCeti.qPochhammer p (p ^ κ) N * (1 - p * (p ^ κ) ^ N / (1 - p ^ κ)))) /
          (1 - p ^ (κ - 1))) ≤
        pochhammerInvSeries κ p ∧
      pochhammerInvSeries κ p ≤
        -((∑ n ∈ Finset.range N,
            p ^ ((κ - 1) * n + 1) / TauCeti.qPochhammer p (p ^ κ) (n + 1)) +
          (p ^ ((κ - 1) * N + 1) / TauCeti.qPochhammer p (p ^ κ) N) /
            (1 - p ^ (κ - 1))) := by
  rw [pochhammerInvSeries_def]
  set cN : ℝ := TauCeti.qPochhammer p (p ^ κ) N
  set lb : ℝ := cN * (1 - p * (p ^ κ) ^ N / (1 - p ^ κ))
  have hpk0 : 0 < p ^ κ := pow_pos hp0 κ
  have hpk1 : p ^ κ < 1 := pow_lt_one₀ hp0.le hp1 (by omega)
  have hcN_pos : 0 < cN := TauCeti.qPochhammer_pos hp1 hpk0.le hpk1.le N
  have hlb_pos : 0 < lb := mul_pos hcN_pos hlb
  have hr0 : 0 ≤ p ^ (κ - 1) := by positivity
  have hr1 : p ^ (κ - 1) < 1 := pow_lt_one₀ hp0.le hp1 (by omega)
  have h := tsum_bounds_of_tail_sandwich N
    (p ^ ((κ - 1) * N + 1) / cN) (p ^ ((κ - 1) * N + 1) / lb) (p ^ (κ - 1)) hr0 hr1
    (f := fun n ↦ p ^ ((κ - 1) * n + 1) / TauCeti.qPochhammer p (p ^ κ) (n + 1)) fun k ↦ by
      have hs := qPochhammer_sandwich hp0 hp1 (κ := κ) (by omega) N (k + 1)
      have hidx : N + (k + 1) = k + N + 1 := by omega
      rw [hidx] at hs
      have hden_pos : 0 < TauCeti.qPochhammer p (p ^ κ) (k + N + 1) :=
        lt_of_lt_of_le hlb_pos hs.1
      have hpow : p ^ ((κ - 1) * (k + N) + 1) =
          p ^ ((κ - 1) * N + 1) * (p ^ (κ - 1)) ^ k := by
        rw [← pow_mul, ← pow_add]
        congr 1; ring
      rw [hpow]
      constructor
      · calc p ^ ((κ - 1) * N + 1) / cN * (p ^ (κ - 1)) ^ k
            = p ^ ((κ - 1) * N + 1) * (p ^ (κ - 1)) ^ k / cN := by ring
          _ ≤ p ^ ((κ - 1) * N + 1) * (p ^ (κ - 1)) ^ k /
                TauCeti.qPochhammer p (p ^ κ) (k + N + 1) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos hs.2
      · calc p ^ ((κ - 1) * N + 1) * (p ^ (κ - 1)) ^ k /
                TauCeti.qPochhammer p (p ^ κ) (k + N + 1)
            ≤ p ^ ((κ - 1) * N + 1) * (p ^ (κ - 1)) ^ k / lb :=
              div_le_div_of_nonneg_left (by positivity) hlb_pos hs.1
          _ = p ^ ((κ - 1) * N + 1) / lb * (p ^ (κ - 1)) ^ k := by ring
  constructor <;> linarith

/-- Certified rational enclosure for $S_1^{(2)}(1/2)$. -/
theorem pochhammerSeries_one_one_half_bounds :
    (1.4224 : ℝ) < pochhammerSeries 1 (1 / 2) ∧ pochhammerSeries 1 (1 / 2 : ℝ) < 1.4225 := by
  have h := pochhammerSeries_bounds_of_cut (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (κ := 1) (by omega) 7
  have hc7 : TauCeti.qPochhammer (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 1) 7 =
      1 * 3 * 7 * 15 * 31 * 63 * 127 / 2 ^ 28 := by
    simp only [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero]; norm_num
  have hsum : (∑ n ∈ Finset.range 7,
      (1 / 2 : ℝ) ^ n * TauCeti.qPochhammer (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 1) n) =
      (1 : ℝ) + (1 / 2) * (1 / 2) + (1 / 2) ^ 2 * (1 / 2 * (3 / 4)) +
        (1 / 2) ^ 3 * (1 / 2 * (3 / 4) * (7 / 8)) +
        (1 / 2) ^ 4 * (1 / 2 * (3 / 4) * (7 / 8) * (15 / 16)) +
        (1 / 2) ^ 5 * (1 / 2 * (3 / 4) * (7 / 8) * (15 / 16) * (31 / 32)) +
        (1 / 2) ^ 6 * (1 / 2 * (3 / 4) * (7 / 8) * (15 / 16) * (31 / 32) * (63 / 64)) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero]
    norm_num
  rw [hsum, hc7] at h
  constructor <;> linarith

/-- Certified rational enclosure for $S_2^{(2)}(1/2)$. -/
theorem pochhammerSeries_two_one_half_bounds :
    (1.4648 : ℝ) < pochhammerSeries 2 (1 / 2) ∧ pochhammerSeries 2 (1 / 2 : ℝ) < 1.4649 := by
  have h := pochhammerSeries_bounds_of_cut (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (κ := 2) (by omega) 5
  have hc5 : TauCeti.qPochhammer (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 2) 5 =
      1 * 7 * 31 * 127 * 511 / 2 ^ 25 := by
    simp only [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero]; norm_num
  have hsum : (∑ n ∈ Finset.range 5,
      (1 / 2 : ℝ) ^ n * TauCeti.qPochhammer (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 2) n) =
      (1 : ℝ) + (1 / 2) * (1 / 2) + (1 / 2) ^ 2 * (1 / 2 * (7 / 8)) +
        (1 / 2) ^ 3 * (1 / 2 * (7 / 8) * (31 / 32)) +
        (1 / 2) ^ 4 * (1 / 2 * (7 / 8) * (31 / 32) * (127 / 128)) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero]
    norm_num
  rw [hsum, hc5] at h
  constructor <;> linarith

/-- Certified rational enclosure for the inverted $q$-Pochhammer series at $\kappa = 2$,
$p = 1/2$ (Gauss Problem 3). -/
theorem pochhammerInvSeries_two_one_half_bounds :
    (-2.1640 : ℝ) < pochhammerInvSeries 2 (1 / 2) ∧
      pochhammerInvSeries 2 (1 / 2 : ℝ) < -2.1639 := by
  have h := pochhammerInvSeries_bounds_of_cut (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (κ := 2) (by omega) 5 (by norm_num)
  have hc5 : TauCeti.qPochhammer (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 2) 5 =
      1 * 7 * 31 * 127 * 511 / 2 ^ 25 := by
    simp only [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero]; norm_num
  have hsum : (∑ n ∈ Finset.range 5,
      (1 / 2 : ℝ) ^ ((2 - 1) * n + 1) /
        TauCeti.qPochhammer (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 2) (n + 1)) =
      (1 / 2) / (1 / 2) + (1 / 2) ^ 2 / (1 / 2 * (7 / 8)) +
        (1 / 2) ^ 3 / (1 / 2 * (7 / 8) * (31 / 32)) +
        (1 / 2) ^ 4 / (1 / 2 * (7 / 8) * (31 / 32) * (127 / 128)) +
        (1 / 2) ^ 5 / (1 / 2 * (7 / 8) * (31 / 32) * (127 / 128) * (511 / 512)) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero]
    norm_num
  rw [hsum, hc5] at h
  constructor <;> linarith

/-- Certified rational enclosure for the inverted $q$-Pochhammer series at $\kappa = 3$,
$p = 1/2$. -/
theorem pochhammerInvSeries_three_one_half_bounds :
    (-1.3563 : ℝ) < pochhammerInvSeries 3 (1 / 2) ∧
      pochhammerInvSeries 3 (1 / 2 : ℝ) < -1.3562 := by
  have h := pochhammerInvSeries_bounds_of_cut (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (κ := 3) (by omega) 4 (by norm_num)
  have hc4 : TauCeti.qPochhammer (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 3) 4 =
      1 * 15 * 127 * 1023 / 2 ^ 22 := by
    simp only [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero]; norm_num
  have hsum : (∑ n ∈ Finset.range 4,
      (1 / 2 : ℝ) ^ ((3 - 1) * n + 1) /
        TauCeti.qPochhammer (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 3) (n + 1)) =
      (1 / 2) / (1 / 2) + (1 / 2) ^ 3 / (1 / 2 * (15 / 16)) +
        (1 / 2) ^ 5 / (1 / 2 * (15 / 16) * (127 / 128)) +
        (1 / 2) ^ 7 / (1 / 2 * (15 / 16) * (127 / 128) * (1023 / 1024)) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero]
    norm_num
  rw [hsum, hc4] at h
  constructor <;> linarith

/-! ### 5. Section 3 Concluding Remarks: Euler's Dual Geometric Series and Poisson Summation -/

section EulerDualSeries

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Euler's alternating geometric series for $\|x\| < 1$:
$\sum_{n=0}^\infty (-1)^n x^n = (1 + x)^{-1}$. -/
theorem euler_alternating_lt_one {x : 𝕜} (hx : ‖x‖ < 1) :
    (∑' n : ℕ, (-1 : 𝕜) ^ n * x ^ n) = (1 + x)⁻¹ := by
  have h : (fun n : ℕ ↦ (-1 : 𝕜) ^ n * x ^ n) = fun n : ℕ ↦ (-x) ^ n := by
    ext n; rw [← mul_pow, neg_one_mul]
  rw [h, (hasSum_geometric_of_norm_lt_one (by simpa using hx)).tsum_eq, sub_neg_eq_add]

/-- Euler's dual alternating geometric series for $\|x\| > 1$:
$\sum_{n=0}^\infty (-1)^n (x^{-1})^{n+1} = (1 + x)^{-1}$. -/
theorem euler_alternating_gt_one {x : 𝕜} (hx : 1 < ‖x‖) :
    (∑' n : ℕ, (-1 : 𝕜) ^ n * (x⁻¹) ^ (n + 1)) = (1 + x)⁻¹ := by
  have hx0 : x ≠ 0 := by
    intro h; rw [h, norm_zero] at hx; linarith
  have hinv : ‖x⁻¹‖ < 1 := by
    rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hx
  have h1inv : (1 : 𝕜) + x⁻¹ ≠ 0 := by
    intro h
    have hxinv : x⁻¹ = -1 := eq_neg_of_add_eq_zero_right h
    rw [hxinv, norm_neg, norm_one] at hinv
    exact lt_irrefl 1 hinv
  have hterm : (fun n : ℕ ↦ (-1 : 𝕜) ^ n * (x⁻¹) ^ (n + 1)) =
      fun n : ℕ ↦ x⁻¹ * ((-1 : 𝕜) ^ n * (x⁻¹) ^ n) := by
    ext n; rw [pow_succ']; ring
  rw [hterm, tsum_mul_left, euler_alternating_lt_one hinv]
  have hmul : x⁻¹ * (1 + x⁻¹)⁻¹ * (1 + x) = 1 := by
    calc x⁻¹ * (1 + x⁻¹)⁻¹ * (1 + x)
        = (1 + x⁻¹)⁻¹ * (x⁻¹ * (1 + x)) := by ring
      _ = (1 + x⁻¹)⁻¹ * (1 + x⁻¹) := by
          congr 1
          rw [mul_add, mul_one, inv_mul_cancel₀ hx0]; ring
      _ = 1 := inv_mul_cancel₀ h1inv
  exact eq_inv_of_mul_eq_one_left hmul

/-- Euler's geometric series for $\|x\| < 1$: $\sum_{n=0}^\infty x^n = (1 - x)^{-1}$. -/
theorem euler_geometric_lt_one {x : 𝕜} (hx : ‖x‖ < 1) :
    (∑' n : ℕ, x ^ n) = (1 - x)⁻¹ :=
  (hasSum_geometric_of_norm_lt_one hx).tsum_eq

/-- Euler's dual geometric series for $\|x\| > 1$:
$-\sum_{n=0}^\infty (x^{-1})^{n+1} = (1 - x)^{-1}$. -/
theorem euler_geometric_gt_one {x : 𝕜} (hx : 1 < ‖x‖) :
    -(∑' n : ℕ, (x⁻¹) ^ (n + 1)) = (1 - x)⁻¹ := by
  have hx0 : x ≠ 0 := by
    intro h; rw [h, norm_zero] at hx; linarith
  have hinv : ‖x⁻¹‖ < 1 := by
    rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hx
  have h1inv : (1 : 𝕜) - x⁻¹ ≠ 0 := by
    intro h
    have hxinv : x⁻¹ = 1 := (sub_eq_zero.mp h).symm
    rw [hxinv, norm_one] at hinv
    exact lt_irrefl 1 hinv
  have hterm : (fun n : ℕ ↦ (x⁻¹) ^ (n + 1)) = fun n : ℕ ↦ x⁻¹ * (x⁻¹) ^ n := by
    ext n; rw [pow_succ']
  rw [hterm, tsum_mul_left, euler_geometric_lt_one hinv]
  have hmul : -(x⁻¹ * (1 - x⁻¹)⁻¹) * (1 - x) = 1 := by
    calc -(x⁻¹ * (1 - x⁻¹)⁻¹) * (1 - x)
        = (1 - x⁻¹)⁻¹ * (-(x⁻¹ * (1 - x))) := by ring
      _ = (1 - x⁻¹)⁻¹ * (1 - x⁻¹) := by
          congr 1
          rw [mul_sub, mul_one, inv_mul_cancel₀ hx0]; ring
      _ = 1 := inv_mul_cancel₀ h1inv
  exact eq_inv_of_mul_eq_one_left hmul

end EulerDualSeries

/-- Euler's dual alternating evaluation at $x = 2$, yielding $1/3$. -/
theorem euler_alternating_two :
    (∑' n : ℕ, (-1 : ℝ) ^ n * ((2 : ℝ)⁻¹) ^ (n + 1)) = 1 / 3 := by
  rw [euler_alternating_gt_one (x := (2 : ℝ)) (by norm_num)]
  norm_num

/-- Euler's dual geometric evaluation at $x = 2$, yielding $-1$. -/
theorem euler_geometric_two :
    -(∑' n : ℕ, ((2 : ℝ)⁻¹) ^ (n + 1)) = -1 := by
  rw [euler_geometric_gt_one (x := (2 : ℝ)) (by norm_num)]
  norm_num

private lemma integral_exp_mul_eq_fourier (f : ℝ → ℂ) (n : ℤ) :
    (∫ y : ℝ, Complex.exp (2 * Real.pi * Complex.I * n * y) * f y) =
      𝓕 f ((-n : ℤ) : ℝ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [smul_eq_mul]
  congr 2
  push_cast
  ring

private lemma fourier_half_eq_neg_one_zpow (n : ℤ) :
    fourier n ((1 / 2 : ℝ) : UnitAddCircle) = (-1 : ℂ) ^ n := by
  rw [fourier_coe_apply]
  have harg : 2 * ↑Real.pi * Complex.I * ↑n * ↑(1 / 2 : ℝ) / ↑(1 : ℝ) =
      ↑n * (↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- Distributional Dirac comb identity via Poisson summation:
$\sum_{n \in \mathbb{Z}} \int_{\mathbb{R}} e^{2\pi i n y} f(y)\,dy = \sum_{m \in \mathbb{Z}} f(m)$.
-/
theorem dirac_comb_poisson {f : ℝ → ℂ} (hc : Continuous f) {b : ℝ} (hb : 1 < b)
    (hf : Asymptotics.IsBigO (Filter.cocompact ℝ) f fun x : ℝ ↦ |x| ^ (-b))
    (hFf : Summable fun n : ℤ ↦ 𝓕 f n) :
    (∑' n : ℤ, ∫ y : ℝ, Complex.exp (2 * Real.pi * Complex.I * n * y) * f y) =
      ∑' m : ℤ, f m := by
  have hp := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc hb hf hFf 0
  simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at hp
  rw [hp]
  calc (∑' n : ℤ, ∫ y : ℝ, Complex.exp (2 * Real.pi * Complex.I * n * y) * f y)
      = ∑' n : ℤ, 𝓕 f ((-n : ℤ) : ℝ) := tsum_congr (integral_exp_mul_eq_fourier f)
    _ = ∑' n : ℤ, 𝓕 f n := (Equiv.neg ℤ).tsum_eq (fun n : ℤ ↦ 𝓕 f n)

/-- Distributional alternating Dirac comb identity via Poisson summation:
$\sum_{n \in \mathbb{Z}} (-1)^n \int_{\mathbb{R}} e^{2\pi i n y} f(y)\,dy =
\sum_{m \in \mathbb{Z}} f(m + 1/2)$. -/
theorem alternating_dirac_comb_poisson {f : ℝ → ℂ} (hc : Continuous f) {b : ℝ} (hb : 1 < b)
    (hf : Asymptotics.IsBigO (Filter.cocompact ℝ) f fun x : ℝ ↦ |x| ^ (-b))
    (hFf : Summable fun n : ℤ ↦ 𝓕 f n) :
    (∑' n : ℤ, (-1 : ℂ) ^ n * ∫ y : ℝ, Complex.exp (2 * Real.pi * Complex.I * n * y) * f y) =
      ∑' m : ℤ, f (m + 1 / 2) := by
  have hp := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc hb hf hFf (1 / 2)
  have hrhs : (∑' m : ℤ, f (1 / 2 + m)) = ∑' m : ℤ, f (m + 1 / 2) :=
    tsum_congr fun m ↦ by ring_nf
  rw [← hrhs, hp]
  calc (∑' n : ℤ, (-1 : ℂ) ^ n * ∫ y : ℝ, Complex.exp (2 * Real.pi * Complex.I * n * y) * f y)
      = ∑' n : ℤ, (-1 : ℂ) ^ (-n) * 𝓕 f ((-n : ℤ) : ℝ) := by
        refine tsum_congr fun n ↦ ?_
        rw [integral_exp_mul_eq_fourier, zpow_neg, ← inv_zpow, inv_neg, inv_one]
    _ = ∑' n : ℤ, (-1 : ℂ) ^ n * 𝓕 f n :=
        (Equiv.neg ℤ).tsum_eq (fun n : ℤ ↦ (-1 : ℂ) ^ n * 𝓕 f n)
    _ = ∑' n : ℤ, 𝓕 f n * fourier n ((1 / 2 : ℝ) : UnitAddCircle) := by
        refine tsum_congr fun n ↦ ?_
        rw [fourier_half_eq_neg_one_zpow, mul_comm]

/-! ### 6. Erratum 2: Unsigned Recap Counterexample -/

/-- The unsigned polygonal series at $\rho = 3$, $q = 1/2$ is at least $3/2$. -/
theorem polygonalUnsignedSeries_three_one_half_ge :
    (3 / 2 : ℝ) ≤ polygonalUnsignedSeries 3 (1 / 2) := by
  rw [polygonalUnsignedSeries_def]
  have hsumm : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ polygonalExp 3 n := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    refine pow_le_pow_of_le_one (by positivity) (by norm_num) ?_
    rw [polygonalExp_three_left]
    have hmul : 2 * n ≤ n * (n + 1) := by cases n <;> nlinarith
    omega
  have h2 := hsumm.sum_le_tsum (Finset.range 2) (fun _ _ ↦ by positivity)
  have hsum : (∑ n ∈ Finset.range 2, (1 / 2 : ℝ) ^ polygonalExp 3 n) = 3 / 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      polygonalExp_three_left]
    norm_num
  linarith

/-- Counterexample refuting the unsigned recap of $S_\rho^{(1)}(q)$: at $\rho = 3$ and $q = 1/2$,
the unsigned series is at least $3/2$ while the alternating series `polygonalSeries 3 (1/2)` is
less than $1$. -/
theorem erratum_unsigned_recap_counterexample :
    polygonalUnsignedSeries 3 (1 / 2 : ℝ) ≠ polygonalSeries 3 (1 / 2 : ℝ) := by
  intro h
  have hge := polygonalUnsignedSeries_three_one_half_ge
  have hlt := polygonalSeries_three_one_half_bounds.2
  linarith

end Papers.arxiv_2601_08456
