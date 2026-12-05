module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Mukherjee, "Parity of parts and
   excludant statistics in partitions", arXiv:2603.13915v1, https://arxiv.org/abs/2603.13915.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13915.MaxExcludantSumBasic

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Maximal Odd and Even Excludant Sums (Section 4, Theorem `\label{thm_sigmabar}`)

Formalizes the analytic transformation and disproofs for `\eqref{thm_sigmabar2}` in Section 4
(`\label{sec4}`) of `arXiv:2603.13915v1`, re-exporting `MaxExcludantSumBasic`
(`hasSum_sigmaOdMoaxOdd`, `sigmaOdMoax_thm_sigmabar1_false`, `hasSum_sigmaOdMeaxEven_basic`).

## Main declarations

- `hasSum_sigmaOdMeaxEven`: repaired closed-form generating function of `sigmaOdMeaxEven`.
- `sigmaOdMeax_thm_sigmabar2_false`: disproof of `\eqref{thm_sigmabar2}` for literal `sigmaOdMeax`.
- `sigmaOdMeaxEven_thm_sigmabar2_false`: disproof of the mis-indexed `\eqref{thm_sigmabar2}` for
  `sigmaOdMeaxEven`.

## Source correspondence

- `MexNew6.tex`, Theorem `\label{thm_sigmabar}` (lines 396–429),
  and Section 4 proof (lines 1094–1115).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Topology

namespace Papers.arxiv_2603_13915

private lemma summable_nat_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable fun k : ℕ ↦ (k : ℝ) * x ^ k := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · refine summable_of_ne_finset_zero (s := ∅) fun k _ ↦ ?_
    cases k <;> simp
  · set r : ℝ := (1 + x) / 2 with hr_def
    have hr0 : 0 < r := by rw [hr_def]; linarith
    have hr1 : r < 1 := by rw [hr_def]; linarith
    set a : ℝ := r / x - 1 with ha_def
    have ha : 0 < a := by
      have : 1 < r / x := (one_lt_div hxpos).mpr (by rw [hr_def]; linarith)
      rw [ha_def]; linarith
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hr0.le hr1).mul_left a⁻¹)
    have hbern : 1 + (k : ℝ) * a ≤ (1 + a) ^ k :=
      one_add_mul_le_pow (by linarith) k
    have h1a : 1 + a = r / x := by simp [a]
    rw [h1a, div_pow] at hbern
    have hxk : 0 < x ^ k := pow_pos hxpos k
    have hmul : (k : ℝ) * a * x ^ k ≤ r ^ k := by
      have hle : (k : ℝ) * a ≤ r ^ k / x ^ k := by linarith
      exact (le_div_iff₀ hxk).mp hle
    calc (k : ℝ) * x ^ k = a⁻¹ * ((k : ℝ) * a * x ^ k) := by field_simp [ha.ne']
      _ ≤ a⁻¹ * r ^ k := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr ha.le)

private lemma weighted_euler_sum {r t : ℂ} (hr : ‖r‖ < 1) (ht : ‖t‖ < 1) :
    (∑' k : ℕ, (k : ℂ) * t ^ k / TauCeti.qPochhammer r r k) =
      (TauCeti.qPochhammerInf t r)⁻¹ * ∑' j : ℕ, t * r ^ j / (1 - t * r ^ j) := by
  obtain ⟨c, hc, hbd⟩ := exists_norm_qPochhammer_ge hr hr
  let f : ℂ → ℂ := fun u ↦ ∑' k : ℕ, u ^ k / TauCeti.qPochhammer r r k
  let g : ℂ → ℂ := fun u ↦ ∑' k : ℕ, (k : ℂ) * u ^ k / TauCeti.qPochhammer r r k
  have hf_sum : ∀ u : ℂ, ‖u‖ < 1 → Summable fun k : ℕ ↦ u ^ k / TauCeti.qPochhammer r r k :=
    fun u hu ↦ Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [norm_div, norm_pow]; calc _ ≤ ‖u‖ ^ k / c := by gcongr; exact hbd k
        _ = c⁻¹ * ‖u‖ ^ k := by ring)
      ((summable_geometric_of_lt_one (norm_nonneg u) hu).mul_left c⁻¹))
  have hg_sum : ∀ u : ℂ, ‖u‖ < 1 →
      Summable fun k : ℕ ↦ (k : ℂ) * u ^ k / TauCeti.qPochhammer r r k := by
    intro u hu
    have hgeom := summable_nat_mul_pow (norm_nonneg u) hu
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hgeom.mul_left c⁻¹))
    rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow]
    calc _ ≤ (k : ℝ) * ‖u‖ ^ k / c := by gcongr; exact hbd k
      _ = c⁻¹ * ((k : ℝ) * ‖u‖ ^ k) := by ring
  have hf_eq : ∀ u : ℂ, ‖u‖ < 1 → f u = (TauCeti.qPochhammerInf u r)⁻¹ := fun u hu ↦ by
    have h := cauchy_qBinomial 0 hr hu
    simp only [TauCeti.qPochhammer_zero_left, zero_mul, TauCeti.qPochhammerInf_zero_left,
      one_div] at h
    simpa only [f, div_eq_inv_mul] using h
  have hstep : ∀ u : ℂ, ‖u‖ < 1 →
      g u / f u - g (r * u) / f (r * u) = u / (1 - u) := by
    intro u hu
    have hru : ‖r * u‖ < 1 := by
      rw [norm_mul]; nlinarith [norm_nonneg r, norm_nonneg u]
    have hsub : g u - g (r * u) = u * g u + u * f u := by
      simp only [g]
      rw [← Summable.tsum_sub (hg_sum u hu) (hg_sum (r * u) hru)]
      have hterm : ∀ k : ℕ,
          (k : ℂ) * u ^ k / TauCeti.qPochhammer r r k -
            (k : ℂ) * (r * u) ^ k / TauCeti.qPochhammer r r k =
          (k : ℂ) * u ^ k * (1 - r ^ k) / TauCeti.qPochhammer r r k := fun k ↦ by
        rw [mul_pow]; ring
      simp_rw [hterm]
      have h0 : ((0 : ℕ) : ℂ) * u ^ 0 * (1 - r ^ 0) / TauCeti.qPochhammer r r 0 = 0 := by simp
      have hsum_diff : Summable fun k : ℕ ↦
          (k : ℂ) * u ^ k * (1 - r ^ k) / TauCeti.qPochhammer r r k :=
        ((hg_sum u hu).sub (hg_sum (r * u) hru)).congr hterm
      rw [hsum_diff.tsum_eq_zero_add, h0, zero_add]
      have hshift : ∀ k : ℕ,
          ((k + 1 : ℕ) : ℂ) * u ^ (k + 1) * (1 - r ^ (k + 1)) /
            TauCeti.qPochhammer r r (k + 1) =
          u * ((k : ℂ) * u ^ k / TauCeti.qPochhammer r r k) +
            u * (u ^ k / TauCeti.qPochhammer r r k) := fun k ↦ by
        rw [TauCeti.qPochhammer_succ]
        have hne : 1 - r * r ^ k ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by
          have : ‖r * r ^ k‖ < 1 := by
            rw [norm_mul, norm_pow]
            have := pow_le_one₀ (norm_nonneg r) hr.le (n := k)
            nlinarith [norm_nonneg r]
          rw [← h1, norm_one] at this; exact lt_irrefl 1 this
        rw [show r ^ (k + 1) = r * r ^ k by rw [pow_succ']]
        push_cast; field_simp [hne]; ring
      simp_rw [hshift]
      rw [Summable.tsum_add ((hg_sum u hu).mul_left u) ((hf_sum u hu).mul_left u),
        tsum_mul_left, tsum_mul_left]
    have hf_shift : f (r * u) = (1 - u) * f u := by
      rw [hf_eq u hu, hf_eq (r * u) hru, TauCeti.qPochhammerInf_eq_mul_shift hr u]
      have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by
        rw [← h1, norm_one] at hu; exact lt_irrefl 1 hu
      rw [mul_comm r u, mul_inv]; field_simp [h1u]
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by
      rw [← h1, norm_one] at hu; exact lt_irrefl 1 hu
    have hfu : f u ≠ 0 := by
      rw [hf_eq u hu]
      exact inv_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hr hu)
    rw [hf_shift]
    have hre : (1 - u) * g u - g (r * u) = u * f u := by linear_combination hsub
    field_simp [h1u, hfu]
    linear_combination hre
  have htel : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, t * r ^ j / (1 - t * r ^ j)) =
        g t / f t - g (t * r ^ N) / f (t * r ^ N) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have htr : ‖t * r ^ N‖ < 1 := by
        rw [norm_mul, norm_pow]
        have := pow_le_one₀ (norm_nonneg r) hr.le (n := N)
        nlinarith [norm_nonneg t]
      have hs := hstep (t * r ^ N) htr
      rw [show r * (t * r ^ N) = t * r ^ (N + 1) by rw [pow_succ']; ring] at hs
      linear_combination -hs
  have htr_lim : Tendsto (fun N : ℕ ↦ t * r ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr).const_mul t
  have hf_lim : Tendsto (fun N : ℕ ↦ f (t * r ^ N)) atTop (𝓝 1) := by
    have hq_lim := (TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hr htr_lim).inv₀ one_ne_zero
    simp only [inv_one] at hq_lim
    refine hq_lim.congr fun N ↦ (hf_eq (t * r ^ N) ?_).symm
    rw [norm_mul, norm_pow]
    have := pow_le_one₀ (norm_nonneg r) hr.le (n := N)
    nlinarith [norm_nonneg t]
  have hg_lim : Tendsto (fun N : ℕ ↦ g (t * r ^ N)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hsum_half : Summable fun k : ℕ ↦ (k : ℝ) * (1 / 2 : ℝ) ^ k :=
      summable_nat_mul_pow (by norm_num) (by norm_num)
    let M : ℝ := c⁻¹ * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k
    have hM_nn : 0 ≤ M := by positivity
    have hev := (htr_lim.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))).and
      (htr_lim.eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < ε / (M + 1))))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N0, hN0⟩ := hev
    refine ⟨N0, fun N hN ↦ ?_⟩
    obtain ⟨h12, hεM⟩ := hN0 N hN
    rw [dist_zero_right] at h12 hεM ⊢
    let u := t * r ^ N
    have hu : ‖u‖ < 1 := by linarith
    have hshift_g : g u = ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * u ^ (k + 1) /
        TauCeti.qPochhammer r r (k + 1) := by
      simp only [g]
      rw [(hg_sum u hu).tsum_eq_zero_add]
      simp
    have hsum_maj : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k := by
      have h1 := (summable_nat_add_iff 1).mpr hsum_half
      refine (h1.mul_left 2).congr fun k ↦ ?_
      rw [pow_succ']; ring
    have hnorm_le : ‖g u‖ ≤ ‖u‖ * M := by
      rw [hshift_g]
      calc ‖∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * u ^ (k + 1) / TauCeti.qPochhammer r r (k + 1)‖
          ≤ ∑' k : ℕ, ‖((k + 1 : ℕ) : ℂ) * u ^ (k + 1) / TauCeti.qPochhammer r r (k + 1)‖ :=
            norm_tsum_le_tsum_norm (((summable_nat_add_iff 1).mpr (hg_sum u hu)).norm)
        _ ≤ ∑' k : ℕ, ‖u‖ * (c⁻¹ * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k)) := by
            refine Summable.tsum_le_tsum (fun k ↦ ?_)
              (((summable_nat_add_iff 1).mpr (hg_sum u hu)).norm)
              ((hsum_maj.mul_left c⁻¹).mul_left ‖u‖)
            rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow, pow_succ']
            calc ((k + 1 : ℕ) : ℝ) * (‖u‖ * ‖u‖ ^ k) / ‖TauCeti.qPochhammer r r (k + 1)‖
                ≤ ((k + 1 : ℕ) : ℝ) * (‖u‖ * (1 / 2 : ℝ) ^ k) / c := by
                  gcongr; exact hbd (k + 1)
              _ = ‖u‖ * (c⁻¹ * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k)) := by ring
        _ = ‖u‖ * M := by rw [tsum_mul_left, tsum_mul_left]
    calc ‖g u‖ ≤ ‖u‖ * M := hnorm_le
      _ ≤ ‖u‖ * (M + 1) := by gcongr; linarith
      _ < (ε / (M + 1)) * (M + 1) := by gcongr
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hlim_ratio : Tendsto (fun N : ℕ ↦ g t / f t - g (t * r ^ N) / f (t * r ^ N))
      atTop (𝓝 (g t / f t)) := by
    have h0 : Tendsto (fun N : ℕ ↦ g (t * r ^ N) / f (t * r ^ N)) atTop (𝓝 (0 / 1)) :=
      hg_lim.div hf_lim one_ne_zero
    simpa using tendsto_const_nhds.sub h0
  have hsum_j : Summable fun j : ℕ ↦ t * r ^ j / (1 - t * r ^ j) := by
    have hnorm : ∀ j : ℕ, ‖t * r ^ j / (1 - t * r ^ j)‖ ≤ ‖t‖ / (1 - ‖t‖) * ‖r‖ ^ j := fun j ↦ by
      rw [norm_div, norm_mul, norm_pow]
      have hden : 1 - ‖t‖ ≤ ‖1 - t * r ^ j‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (t * r ^ j)
        rw [norm_one, norm_mul, norm_pow] at htri
        have hle : ‖t‖ * ‖r‖ ^ j ≤ ‖t‖ :=
          mul_le_of_le_one_right (norm_nonneg t) (pow_le_one₀ (norm_nonneg r) hr.le)
        linarith
      calc ‖t‖ * ‖r‖ ^ j / ‖1 - t * r ^ j‖
          ≤ ‖t‖ * ‖r‖ ^ j / (1 - ‖t‖) := by gcongr
        _ = ‖t‖ / (1 - ‖t‖) * ‖r‖ ^ j := by ring
    exact Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm
      ((summable_geometric_of_lt_one (norm_nonneg r) hr).mul_left _))
  have hsum_lim : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, t * r ^ j / (1 - t * r ^ j))
      atTop (𝓝 (∑' j : ℕ, t * r ^ j / (1 - t * r ^ j))) :=
    hsum_j.hasSum.tendsto_sum_nat
  have hlim_eq : g t / f t = ∑' j : ℕ, t * r ^ j / (1 - t * r ^ j) :=
    tendsto_nhds_unique (by simpa only [htel] using hlim_ratio) hsum_lim
  have hfu : f t ≠ 0 := by
    rw [hf_eq t ht]; exact inv_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hr ht)
  rw [show (∑' k : ℕ, (k : ℂ) * t ^ k / TauCeti.qPochhammer r r k) = g t from rfl,
    ← hf_eq t ht, ← hlim_eq, mul_div_cancel₀ _ hfu]

private lemma qPochhammer_neg_mul_pos_sq (q : ℂ) (m : ℕ) :
    TauCeti.qPochhammer (-q ^ 2) (q ^ 2) m * TauCeti.qPochhammer (q ^ 2) (q ^ 2) m =
      TauCeti.qPochhammer (q ^ 4) (q ^ 4) m := by
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, TauCeti.qPochhammer_def,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsq : (q ^ 2 * (q ^ 2) ^ i) ^ 2 = q ^ 4 * (q ^ 4) ^ i := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1; ring
  linear_combination -hsq

private lemma sum_qPochhammer_telescope (z : ℂ) (n : ℕ) :
    (∑ m ∈ Finset.range n, z ^ (m + 1) * TauCeti.qPochhammer z z m) =
      1 - TauCeti.qPochhammer z z n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, TauCeti.qPochhammer_succ, pow_succ']
    ring

/-- Repaired closed-form generating function of `sigmaOdMeaxEven` on $\|q\| < 1$
(repaired form of `\eqref{thm_sigmabar2}` in Theorem `\label{thm_sigmabar}`, correcting the
$n$-index shift on line 1103 of `MexNew6.tex`). -/
theorem hasSum_sigmaOdMeaxEven {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (sigmaOdMeaxEven n : ℂ) * q ^ n)
      (2 * (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
        (1 - TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) +
          ∑' n : ℕ, q ^ (2 * (n + 1)) / (1 - q ^ (2 * (n + 1))) *
            (1 - TauCeti.qPochhammer (q ^ 4) (q ^ 4) (n + 1)))) := by
  have hbasic := hasSum_sigmaOdMeaxEven_basic hq
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨c2, hc2, hbd2⟩ := exists_norm_qPochhammer_ge hq2 hq2
  obtain ⟨C2, hC2, hbdN⟩ := exists_norm_qPochhammer_le (-q ^ 2) hq2
  let term : ℕ → ℕ → ℂ := fun k m ↦
    ((2 * (k + 1) : ℕ) : ℂ) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
      (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) m * q ^ ((2 * (k + 1) + 2) * (m + 1)))
  have hterm_sum : Summable (Function.uncurry term) := by
    refine Summable.of_norm ?_
    have hk_sum : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖q ^ 2‖ ^ k := by
      have h1 := summable_nat_mul_pow (norm_nonneg (q ^ 2)) hq2
      have h3 : Summable fun k : ℕ ↦ ‖q ^ 2‖ ^ k :=
        summable_geometric_of_lt_one (norm_nonneg _) hq2
      refine (h1.add h3).congr fun k ↦ by push_cast; ring
    have hm_sum : Summable fun m : ℕ ↦ ‖q ^ 2‖ ^ m :=
      summable_geometric_of_lt_one (norm_nonneg _) hq2
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨k, m⟩ ↦ ?_)
      ((hk_sum.mul_of_nonneg hm_sum (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left
        (2 / c2 * C2))
    simp only [Function.uncurry, term, norm_mul, norm_div, Complex.norm_natCast, norm_pow]
    have hpow : ‖q‖ ^ ((2 * (k + 1) + 2) * (m + 1)) ≤ ‖q ^ 2‖ ^ k * ‖q ^ 2‖ ^ m := by
      rw [norm_pow, ← pow_mul, ← pow_mul, ← pow_add]
      exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
    calc ((2 * (k + 1) : ℕ) : ℝ) / ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) k‖ *
          (‖TauCeti.qPochhammer (-q ^ 2) (q ^ 2) m‖ * ‖q‖ ^ ((2 * (k + 1) + 2) * (m + 1)))
        ≤ (2 * ((k + 1 : ℕ) : ℝ) / c2) * (C2 * (‖q ^ 2‖ ^ k * ‖q ^ 2‖ ^ m)) := by
          gcongr
          · push_cast; rfl
          · exact hbd2 k
          · exact hbdN m
      _ = 2 / c2 * C2 * (((k + 1 : ℕ) : ℝ) * ‖q ^ 2‖ ^ k * ‖q ^ 2‖ ^ m) := by ring
      _ = 2 / c2 * C2 * (((k + 1 : ℕ) : ℝ) * (‖q‖ ^ 2) ^ k * (‖q‖ ^ 2) ^ m) := by rw [norm_pow]
  have hswap : (∑' k : ℕ, ((2 * (k + 1) : ℕ) : ℂ) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
        ∑' m : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) m * q ^ ((2 * (k + 1) + 2) * (m + 1))) =
      ∑' m : ℕ, ∑' k : ℕ, term k m := by
    rw [show (∑' k : ℕ, ((2 * (k + 1) : ℕ) : ℂ) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
        ∑' m : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) m * q ^ ((2 * (k + 1) + 2) * (m + 1))) =
      ∑' k : ℕ, ∑' m : ℕ, term k m from tsum_congr fun k ↦ by simp only [term, tsum_mul_left],
      ← hterm_sum.tsum_comm]
  have hinner : ∀ m : ℕ, (∑' k : ℕ, term k m) =
      2 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        (q ^ (4 * (m + 1)) * TauCeti.qPochhammer (q ^ 4) (q ^ 4) m +
          q ^ (4 * (m + 1)) * TauCeti.qPochhammer (q ^ 4) (q ^ 4) m *
            ∑' j : ℕ, q ^ (2 * (m + j + 1)) / (1 - q ^ (2 * (m + j + 1)))) := by
    intro m
    let t := q ^ (2 * (m + 1))
    have ht : ‖t‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hf_sum : Summable fun k : ℕ ↦ t ^ k / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [norm_div, norm_pow]; calc _ ≤ ‖t‖ ^ k / c2 := by gcongr; exact hbd2 k
          _ = c2⁻¹ * ‖t‖ ^ k := by ring)
        ((summable_geometric_of_lt_one (norm_nonneg t) ht).mul_left c2⁻¹))
    have hg_sum : Summable fun k : ℕ ↦ (k : ℂ) * t ^ k / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow]
        calc _ ≤ (k : ℝ) * ‖t‖ ^ k / c2 := by gcongr; exact hbd2 k
          _ = c2⁻¹ * ((k : ℝ) * ‖t‖ ^ k) := by ring)
        ((summable_nat_mul_pow (norm_nonneg t) ht).mul_left c2⁻¹))
    have hsplit : ∀ k : ℕ, term k m =
        2 * (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) m * q ^ (4 * (m + 1))) *
          ((k : ℂ) * t ^ k / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k +
            t ^ k / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k) := fun k ↦ by
      simp only [term, t]
      rw [show q ^ ((2 * (k + 1) + 2) * (m + 1)) = q ^ (4 * (m + 1)) * (q ^ (2 * (m + 1))) ^ k by
        rw [← pow_mul, ← pow_add]; congr 1; ring]
      push_cast; ring
    have hf_val : (∑' k : ℕ, t ^ k / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k) =
        (TauCeti.qPochhammerInf t (q ^ 2))⁻¹ := by
      have h := cauchy_qBinomial 0 hq2 ht
      simp only [TauCeti.qPochhammer_zero_left, zero_mul, TauCeti.qPochhammerInf_zero_left,
        one_div] at h
      simpa only [div_eq_inv_mul] using h
    have hfac : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) m * TauCeti.qPochhammerInf t (q ^ 2) := by
      have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (q ^ 2) m
      rwa [show q ^ 2 * (q ^ 2) ^ m = t by
        simp only [t]; rw [← pow_mul, ← pow_add]; congr 1; ring] at h
    have hne_t := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 ht
    have hne_q2 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
    have hne_fin := maxEx_qPochhammer_ne_zero hq2 hq2 m
    have hinv_t : (TauCeti.qPochhammerInf t (q ^ 2))⁻¹ =
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) m / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
      rw [hfac]; field_simp [hne_t, hne_q2, hne_fin]
    have hpow_j : ∀ j : ℕ, t * (q ^ 2) ^ j = q ^ (2 * (m + j + 1)) := fun j ↦ by
      simp only [t]; rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [tsum_congr hsplit, tsum_mul_left, Summable.tsum_add hg_sum hf_sum,
      weighted_euler_sum hq2 ht, hf_val, hinv_t]
    simp_rw [hpow_j]
    have hmul_sq := qPochhammer_neg_mul_pos_sq q m
    field_simp [hne_q2]
    linear_combination q ^ (4 * (m + 1)) *
      (1 + ∑' j : ℕ, q ^ (2 * (m + j + 1)) / (1 - q ^ (2 * (m + j + 1)))) * hmul_sq
  obtain ⟨C4, hC4, hbd4⟩ := exists_norm_qPochhammer_le (q ^ 4) hq4
  have hA_sum : Summable fun m : ℕ ↦ q ^ (4 * (m + 1)) * TauCeti.qPochhammer (q ^ 4) (q ^ 4) m :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
      rw [norm_mul, norm_pow, show ‖q‖ ^ (4 * (m + 1)) = ‖q ^ 4‖ * ‖q ^ 4‖ ^ m by
        rw [norm_pow, ← pow_mul, ← pow_add]; congr 1; ring]
      calc _ ≤ ‖q ^ 4‖ * ‖q ^ 4‖ ^ m * C4 := by gcongr; exact hbd4 m
        _ = C4 * ‖q ^ 4‖ * ‖q ^ 4‖ ^ m := by ring)
      ((summable_geometric_of_lt_one (norm_nonneg _) hq4).mul_left _))
  have hA_val : (∑' m : ℕ, q ^ (4 * (m + 1)) * TauCeti.qPochhammer (q ^ 4) (q ^ 4) m) =
      1 - TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) := by
    have hlim1 : Tendsto (fun N : ℕ ↦
        ∑ m ∈ Finset.range N, q ^ (4 * (m + 1)) * TauCeti.qPochhammer (q ^ 4) (q ^ 4) m)
        atTop (𝓝 (∑' m : ℕ, q ^ (4 * (m + 1)) * TauCeti.qPochhammer (q ^ 4) (q ^ 4) m)) :=
      hA_sum.hasSum.tendsto_sum_nat
    have hlim2 : Tendsto (fun N : ℕ ↦ 1 - TauCeti.qPochhammer (q ^ 4) (q ^ 4) N)
        atTop (𝓝 (1 - TauCeti.qPochhammerInf (q ^ 4) (q ^ 4))) :=
      tendsto_const_nhds.sub (TauCeti.tendsto_qPochhammer hq4 (q ^ 4))
    have hpart : ∀ N : ℕ,
        (∑ m ∈ Finset.range N, q ^ (4 * (m + 1)) * TauCeti.qPochhammer (q ^ 4) (q ^ 4) m) =
          1 - TauCeti.qPochhammer (q ^ 4) (q ^ 4) N := fun N ↦ by
      rw [← sum_qPochhammer_telescope (q ^ 4) N]
      refine Finset.sum_congr rfl fun m _ ↦ by rw [← pow_mul]
    exact tendsto_nhds_unique hlim1 (by simpa only [← hpart] using hlim2)
  let pairTerm : ℕ × ℕ → ℂ := fun mn ↦
    if mn.2 ≤ mn.1 then
      q ^ (4 * (mn.2 + 1)) * TauCeti.qPochhammer (q ^ 4) (q ^ 4) mn.2 *
        (q ^ (2 * (mn.1 + 1)) / (1 - q ^ (2 * (mn.1 + 1))))
    else 0
  have hpair_sum : Summable pairTerm := by
    refine Summable.of_norm ?_
    have hg2 := summable_geometric_of_lt_one (norm_nonneg (q ^ 2)) hq2
    have hg4 := summable_geometric_of_lt_one (norm_nonneg (q ^ 4)) hq4
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨n, m⟩ ↦ ?_)
      ((hg2.mul_of_nonneg hg4 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left
        (C4 * ‖q ^ 4‖ * (‖q ^ 2‖ / (1 - ‖q ^ 2‖))))
    simp only [pairTerm]
    split_ifs with hle
    · rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow]
      have hden : 1 - ‖q ^ 2‖ ≤ ‖1 - q ^ (2 * (n + 1))‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (q ^ (2 * (n + 1)))
        rw [norm_one, norm_pow] at htri
        have : ‖q‖ ^ (2 * (n + 1)) ≤ ‖q ^ 2‖ := by
          rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
        linarith
      rw [show ‖q‖ ^ (4 * (m + 1)) = ‖q ^ 4‖ * ‖q ^ 4‖ ^ m by
            rw [norm_pow, ← pow_mul, ← pow_add]; congr 1; ring,
          show ‖q‖ ^ (2 * (n + 1)) = ‖q ^ 2‖ * ‖q ^ 2‖ ^ n by
            rw [norm_pow, ← pow_mul, ← pow_add]; congr 1; ring]
      calc ‖q ^ 4‖ * ‖q ^ 4‖ ^ m * ‖TauCeti.qPochhammer (q ^ 4) (q ^ 4) m‖ *
            (‖q ^ 2‖ * ‖q ^ 2‖ ^ n / ‖1 - q ^ (2 * (n + 1))‖)
          ≤ ‖q ^ 4‖ * ‖q ^ 4‖ ^ m * C4 * (‖q ^ 2‖ * ‖q ^ 2‖ ^ n / (1 - ‖q ^ 2‖)) := by
            gcongr; exact hbd4 m
        _ = C4 * ‖q ^ 4‖ * (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) * (‖q ^ 2‖ ^ n * ‖q ^ 4‖ ^ m) := by ring
    · rw [norm_zero]; positivity
  have hB_sum : Summable fun m : ℕ ↦
      q ^ (4 * (m + 1)) * TauCeti.qPochhammer (q ^ 4) (q ^ 4) m *
        ∑' j : ℕ, q ^ (2 * (m + j + 1)) / (1 - q ^ (2 * (m + j + 1))) := by
    have h1 := hpair_sum.prod_symm.prod
    refine h1.congr fun m ↦ ?_
    simp only [Prod.swap_prod_mk]
    have hrow : (∑' n : ℕ, pairTerm (n, m)) = ∑' j : ℕ, pairTerm (m + j, m) := by
      have hs : Summable fun n : ℕ ↦ pairTerm (n, m) :=
        hpair_sum.comp_injective fun _ _ h ↦ by cases h; rfl
      rw [← hs.sum_add_tsum_nat_add m]
      have hz : (∑ n ∈ Finset.range m, pairTerm (n, m)) = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          simp only [pairTerm, Finset.mem_range] at hn ⊢
          exact ite_eq_right_iff.mpr fun h ↦ by omega
      rw [hz, zero_add]
      refine tsum_congr fun j ↦ by rw [add_comm j m]
    rw [hrow, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    simp only [pairTerm, le_add_iff_nonneg_right, zero_le, ↓reduceIte]
  have hB_val : (∑' m : ℕ, q ^ (4 * (m + 1)) * TauCeti.qPochhammer (q ^ 4) (q ^ 4) m *
        ∑' j : ℕ, q ^ (2 * (m + j + 1)) / (1 - q ^ (2 * (m + j + 1)))) =
      ∑' n : ℕ, q ^ (2 * (n + 1)) / (1 - q ^ (2 * (n + 1))) *
        (1 - TauCeti.qPochhammer (q ^ 4) (q ^ 4) (n + 1)) := by
    have hL : (∑' m : ℕ, q ^ (4 * (m + 1)) * TauCeti.qPochhammer (q ^ 4) (q ^ 4) m *
          ∑' j : ℕ, q ^ (2 * (m + j + 1)) / (1 - q ^ (2 * (m + j + 1)))) =
        ∑' m : ℕ, ∑' n : ℕ, pairTerm (n, m) := by
      refine tsum_congr fun m ↦ ?_
      have hs : Summable fun n : ℕ ↦ pairTerm (n, m) :=
        hpair_sum.comp_injective fun _ _ h ↦ by cases h; rfl
      rw [← hs.sum_add_tsum_nat_add m]
      have hz : (∑ n ∈ Finset.range m, pairTerm (n, m)) = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          simp only [pairTerm, Finset.mem_range] at hn ⊢
          exact ite_eq_right_iff.mpr fun h ↦ by omega
      rw [hz, zero_add, ← tsum_mul_left]
      refine tsum_congr fun j ↦ by
        simp only [pairTerm, add_comm j m, le_add_iff_nonneg_right, zero_le, ↓reduceIte]
    rw [hL, hpair_sum.tsum_comm]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun m hm ↦ by
      simp only [Finset.mem_range, not_lt] at hm
      exact ite_eq_right_iff.mpr fun h ↦ by omega]
    have hfin : (∑ m ∈ Finset.range (n + 1), pairTerm (n, m)) =
        (∑ m ∈ Finset.range (n + 1),
          (q ^ 4) ^ (m + 1) * TauCeti.qPochhammer (q ^ 4) (q ^ 4) m) *
          (q ^ (2 * (n + 1)) / (1 - q ^ (2 * (n + 1)))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp only [Finset.mem_range] at hm
      simp only [pairTerm, show m ≤ n by omega, ↓reduceIte, ← pow_mul]
    rw [hfin, sum_qPochhammer_telescope (q ^ 4) (n + 1), mul_comm]
  have hrhs_eq :
      TauCeti.qPochhammerInf (-q) (q ^ 2) *
        ∑' k : ℕ, ((2 * (k + 1) : ℕ) : ℂ) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
          ∑' m : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) m *
            q ^ ((2 * (k + 1) + 2) * (m + 1)) =
      2 * (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
        (1 - TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) +
          ∑' n : ℕ, q ^ (2 * (n + 1)) / (1 - q ^ (2 * (n + 1))) *
            (1 - TauCeti.qPochhammer (q ^ 4) (q ^ 4) (n + 1))) := by
    rw [hswap, tsum_congr hinner, tsum_mul_left, Summable.tsum_add hA_sum hB_sum, hA_val, hB_val]
    ring
  rwa [hrhs_eq] at hbasic

private lemma sigmaOdMeax_small :
    sigmaOdMeax 0 = 0 ∧ sigmaOdMeax 1 = 0 ∧ sigmaOdMeax 2 = 0 ∧ sigmaOdMeax 3 = 2 := by
  simp only [sigmaOdMeax_eq_enum]
  decide

/-- **Disproof of `\eqref{thm_sigmabar2}` for literal `\label{def7}` `sigmaOdMeax`**:
$\sigma_{od}\mathrm{meax}(3) = 2$ (from $(3)$), whereas the right-hand side is $O(q^4)$ and thus
has $q^3$-coefficient $0$. -/
theorem sigmaOdMeax_thm_sigmabar2_false :
    ¬ ∀ q : ℂ, ‖q‖ < 1 →
      HasSum (fun n : ℕ ↦ (sigmaOdMeax n : ℂ) * q ^ n)
        (2 * (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
          (1 - TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) +
            ∑' n : ℕ, q ^ (2 * (n + 2)) / (1 - q ^ (2 * (n + 2))) *
              (1 - TauCeti.qPochhammer (q ^ 4) (q ^ 4) (n + 1)))) := by
  intro h
  have hlim_lhs := tendsto_sub_sum_range_div_pow 3 h
  have hsmall := sigmaOdMeax_small
  have hpoly : ∀ q : ℂ, (∑ n ∈ Finset.range 3, (sigmaOdMeax n : ℂ) * q ^ n) = 0 := fun q ↦ by
    simp [Finset.sum_range_succ, hsmall.1, hsmall.2.1, hsmall.2.2.1]
  simp_rw [hpoly, sub_zero, hsmall.2.2.2] at hlim_lhs
  have hev_small : ∀ᶠ q : ℂ in 𝓝[≠] 0, ‖q‖ ≤ 1 / 4 ∧ q ≠ 0 :=
    ((eventually_norm_lt_nhdsWithin (by norm_num : (0 : ℝ) < 1 / 4)).and self_mem_nhdsWithin).mono
      fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩
  have hpre : Tendsto (fun q : ℂ ↦
      2 * (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)))
      (𝓝[≠] 0) (𝓝 2) := by
    have hnum : Tendsto (fun q : ℂ ↦ TauCeti.qPochhammerInf (-q) (q ^ 2)) (𝓝[≠] 0) (𝓝 1) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [hev_small,
        eventually_norm_lt_nhdsWithin (by positivity : (0 : ℝ) < ε / (6 * Real.exp 1 + 1))]
        with q ⟨hq14, _⟩ hqe
      rw [dist_eq_norm]
      have hb := norm_qPochhammerInf_sub_one_le (x := -q) (r := q ^ 2)
        (by rw [norm_neg]; linarith) (by rw [norm_pow]; nlinarith [norm_nonneg q])
      rw [norm_neg] at hb
      calc _ ≤ 6 * Real.exp 1 * ‖q‖ := hb
        _ ≤ (6 * Real.exp 1 + 1) * ‖q‖ := by gcongr; linarith
        _ < (6 * Real.exp 1 + 1) * (ε / (6 * Real.exp 1 + 1)) := by gcongr
        _ = ε := mul_div_cancel₀ ε (by positivity)
    have hden : Tendsto (fun q : ℂ ↦ TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) (𝓝[≠] 0) (𝓝 1) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [hev_small,
        eventually_norm_lt_nhdsWithin (by positivity : (0 : ℝ) < ε / (6 * Real.exp 1 + 1))]
        with q ⟨hq14, _⟩ hqe
      rw [dist_eq_norm]
      have hq2_le : ‖q ^ 2‖ ≤ 1 / 4 := by rw [norm_pow]; nlinarith [norm_nonneg q]
      have hb := norm_qPochhammerInf_sub_one_le (x := q ^ 2) (r := q ^ 2) (by linarith) hq2_le
      calc _ ≤ 6 * Real.exp 1 * ‖q ^ 2‖ := hb
        _ ≤ (6 * Real.exp 1 + 1) * ‖q‖ := by
          rw [norm_pow]
          have : ‖q‖ ^ 2 ≤ ‖q‖ := by nlinarith [norm_nonneg q]
          nlinarith [Real.exp_pos 1]
        _ < (6 * Real.exp 1 + 1) * (ε / (6 * Real.exp 1 + 1)) := by gcongr
        _ = ε := mul_div_cancel₀ ε (by positivity)
    simpa using (tendsto_const_nhds (x := (2 : ℂ))).mul (hnum.div hden one_ne_zero)
  have h1 : Tendsto (fun q : ℂ ↦ (1 - TauCeti.qPochhammerInf (q ^ 4) (q ^ 4)) / q ^ 3)
      (𝓝[≠] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hev_small,
      eventually_norm_lt_nhdsWithin (by positivity : (0 : ℝ) < ε / (6 * Real.exp 1 + 1))]
      with q ⟨hq14, hq0⟩ hqe
    rw [dist_zero_right, norm_div, norm_pow, norm_sub_rev]
    have hq4_le : ‖q ^ 4‖ ≤ 1 / 4 := by
      rw [norm_pow]
      calc ‖q‖ ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ (norm_nonneg q) hq14 4
        _ ≤ 1 / 4 := by norm_num
    have hb := norm_qPochhammerInf_sub_one_le (x := q ^ 4) (r := q ^ 4) (by linarith) hq4_le
    rw [norm_pow] at hb
    have hq3_pos : 0 < ‖q‖ ^ 3 := pow_pos (norm_pos_iff.mpr hq0) 3
    calc ‖TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) - 1‖ / ‖q‖ ^ 3
        ≤ 6 * Real.exp 1 * ‖q‖ ^ 4 / ‖q‖ ^ 3 := div_le_div_of_nonneg_right hb hq3_pos.le
      _ = 6 * Real.exp 1 * ‖q‖ := by rw [pow_succ]; field_simp [hq3_pos.ne']
      _ ≤ (6 * Real.exp 1 + 1) * ‖q‖ := by gcongr; linarith
      _ < (6 * Real.exp 1 + 1) * (ε / (6 * Real.exp 1 + 1)) := by gcongr
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have h2 : Tendsto (fun q : ℂ ↦
      (∑' n : ℕ, q ^ (2 * (n + 2)) / (1 - q ^ (2 * (n + 2))) *
        (1 - TauCeti.qPochhammer (q ^ 4) (q ^ 4) (n + 1))) / q ^ 3) (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_tsum_div_pow_zero (C := 2 * (1 + Real.exp (1 / 2))) (by positivity) 3
      fun q hq14 n ↦ ?_
    have hq4_le : ‖q ^ 4‖ ≤ 1 / 4 := by
      rw [norm_pow]
      calc ‖q‖ ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ (norm_nonneg q) hq14 4
        _ ≤ 1 / 4 := by norm_num
    have hden : (1 : ℝ) / 2 ≤ ‖1 - q ^ (2 * (n + 2))‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (q ^ (2 * (n + 2)))
      rw [norm_one, norm_pow] at htri
      have : ‖q‖ ^ (2 * (n + 2)) ≤ ‖q‖ := by
        calc ‖q‖ ^ (2 * (n + 2)) ≤ ‖q‖ ^ 1 :=
              pow_le_pow_of_le_one (norm_nonneg q) (by linarith) (by omega)
          _ = ‖q‖ := pow_one _
      linarith
    have hfac : ‖1 - TauCeti.qPochhammer (q ^ 4) (q ^ 4) (n + 1)‖ ≤ 1 + Real.exp (1 / 2) := by
      calc ‖1 - TauCeti.qPochhammer (q ^ 4) (q ^ 4) (n + 1)‖
          ≤ ‖(1 : ℂ)‖ + ‖TauCeti.qPochhammer (q ^ 4) (q ^ 4) (n + 1)‖ := norm_sub_le _ _
        _ ≤ 1 + Real.exp (1 / 2) := by
          rw [norm_one]; gcongr
          exact norm_qPochhammer_le_exp hq4_le (by linarith) (n + 1)
    have hpow : ‖q‖ ^ (2 * (n + 2)) ≤ ‖q‖ ^ 4 * (1 / 2 : ℝ) ^ n := by
      rw [show 2 * (n + 2) = 4 + 2 * n by ring, pow_add, pow_mul]
      gcongr; nlinarith [norm_nonneg q]
    rw [norm_mul, norm_div, norm_pow]
    calc ‖q‖ ^ (2 * (n + 2)) / ‖1 - q ^ (2 * (n + 2))‖ *
          ‖1 - TauCeti.qPochhammer (q ^ 4) (q ^ 4) (n + 1)‖
        ≤ (‖q‖ ^ 4 * (1 / 2 : ℝ) ^ n) / (1 / 2) * (1 + Real.exp (1 / 2)) := by gcongr
      _ = 2 * (1 + Real.exp (1 / 2)) * ‖q‖ ^ 4 * (1 / 2 : ℝ) ^ n := by ring
  have hlim_rhs : Tendsto (fun q : ℂ ↦
      (2 * (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
        (1 - TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) +
          ∑' n : ℕ, q ^ (2 * (n + 2)) / (1 - q ^ (2 * (n + 2))) *
            (1 - TauCeti.qPochhammer (q ^ 4) (q ^ 4) (n + 1)))) / q ^ 3)
      (𝓝[≠] 0) (𝓝 0) := by
    have hcomb := hpre.mul (h1.add h2)
    norm_num at hcomb
    refine hcomb.congr fun q ↦ by ring
  have heq : ((2 : ℕ) : ℂ) = 0 := tendsto_nhds_unique hlim_lhs hlim_rhs
  norm_num at heq

/-- **Disproof of the mis-indexed `\eqref{thm_sigmabar2}` for `sigmaOdMeaxEven`**:
shifting the index in $\sum_{n \ge 1} \frac{q^{2(n+1)}}{1 - q^{2(n+1)}}(1 - (q^4; q^4)_n)$
omits the leading $q^6$-term $2 q^6$, so the difference divided by $q^6$ tends to $1 \ne 0$. -/
theorem sigmaOdMeaxEven_thm_sigmabar2_false :
    ¬ ∀ q : ℂ, ‖q‖ < 1 →
      HasSum (fun n : ℕ ↦ (sigmaOdMeaxEven n : ℂ) * q ^ n)
        (2 * (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
          (1 - TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) +
            ∑' n : ℕ, q ^ (2 * (n + 2)) / (1 - q ^ (2 * (n + 2))) *
              (1 - TauCeti.qPochhammer (q ^ 4) (q ^ 4) (n + 1)))) := by
  intro h
  have hev_small : ∀ᶠ q : ℂ in 𝓝[≠] 0, ‖q‖ ≤ 1 / 4 ∧ q ≠ 0 :=
    ((eventually_norm_lt_nhdsWithin (by norm_num : (0 : ℝ) < 1 / 4)).and self_mem_nhdsWithin).mono
      fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩
  let tailTerm : ℂ → ℕ → ℂ := fun q n ↦
    q ^ (2 * (n + 2)) / (1 - q ^ (2 * (n + 2))) *
      (q ^ (4 * (n + 2)) * TauCeti.qPochhammer (q ^ 4) (q ^ 4) (n + 1))
  have htail_lim : Tendsto (fun q : ℂ ↦ (∑' n : ℕ, tailTerm q n) / q ^ 6) (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_tsum_div_pow_zero (C := 2 * Real.exp (1 / 2)) (by positivity) 6
      fun q hq14 n ↦ ?_
    have hq4_le : ‖q ^ 4‖ ≤ 1 / 4 := by
      rw [norm_pow]
      calc ‖q‖ ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ (norm_nonneg q) hq14 4
        _ ≤ 1 / 4 := by norm_num
    have hden : (1 : ℝ) / 2 ≤ ‖1 - q ^ (2 * (n + 2))‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (q ^ (2 * (n + 2)))
      rw [norm_one, norm_pow] at htri
      have : ‖q‖ ^ (2 * (n + 2)) ≤ ‖q‖ := by
        calc ‖q‖ ^ (2 * (n + 2)) ≤ ‖q‖ ^ 1 :=
              pow_le_pow_of_le_one (norm_nonneg q) (by linarith) (by omega)
          _ = ‖q‖ := pow_one _
      linarith
    have hpow : ‖q‖ ^ (2 * (n + 2)) * ‖q‖ ^ (4 * (n + 2)) ≤ ‖q‖ ^ 7 * (1 / 2 : ℝ) ^ n := by
      rw [← pow_add, show 2 * (n + 2) + 4 * (n + 2) = 7 + 5 + 6 * n by ring, pow_add, pow_add,
        pow_mul]
      calc ‖q‖ ^ 7 * ‖q‖ ^ 5 * (‖q‖ ^ 6) ^ n
          ≤ ‖q‖ ^ 7 * 1 * (1 / 2 : ℝ) ^ n := by
            gcongr
            · exact pow_le_one₀ (norm_nonneg q) (by linarith)
            · calc ‖q‖ ^ 6 ≤ (1 / 4 : ℝ) ^ 6 := pow_le_pow_left₀ (norm_nonneg q) hq14 6
                _ ≤ 1 / 2 := by norm_num
        _ = ‖q‖ ^ 7 * (1 / 2 : ℝ) ^ n := by ring
    simp only [tailTerm, norm_mul, norm_div, norm_pow]
    calc ‖q‖ ^ (2 * (n + 2)) / ‖1 - q ^ (2 * (n + 2))‖ *
          (‖q‖ ^ (4 * (n + 2)) * ‖TauCeti.qPochhammer (q ^ 4) (q ^ 4) (n + 1)‖)
        = (‖q‖ ^ (2 * (n + 2)) * ‖q‖ ^ (4 * (n + 2))) / ‖1 - q ^ (2 * (n + 2))‖ *
            ‖TauCeti.qPochhammer (q ^ 4) (q ^ 4) (n + 1)‖ := by ring
      _ ≤ (‖q‖ ^ 7 * (1 / 2 : ℝ) ^ n) / (1 / 2) * Real.exp (1 / 2) := by
            gcongr; exact norm_qPochhammer_le_exp hq4_le (by linarith) (n + 1)
      _ = 2 * Real.exp (1 / 2) * ‖q‖ ^ 7 * (1 / 2 : ℝ) ^ n := by ring
  have h1_lim : Tendsto (fun q : ℂ ↦ (1 : ℂ) / (1 - q ^ 2)) (𝓝[≠] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun q : ℂ ↦ (1 : ℂ) / (1 - q ^ 2)) 0 := by
      fun_prop (disch := norm_num)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hsum_lim : Tendsto (fun q : ℂ ↦ (1 : ℂ) / (1 - q ^ 2) + (∑' n : ℕ, tailTerm q n) / q ^ 6)
      (𝓝[≠] 0) (𝓝 1) := by
    simpa using h1_lim.add htail_lim
  have hzero : Tendsto (fun q : ℂ ↦ (1 : ℂ) / (1 - q ^ 2) + (∑' n : ℕ, tailTerm q n) / q ^ 6)
      (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev_small] with q ⟨hq14, hq0⟩
    have hq : ‖q‖ < 1 := by linarith
    have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
    have hq4 : ‖q ^ 4‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have heq_rhs := (hasSum_sigmaOdMeaxEven hq).unique (h q hq)
    have hpre_ne : 2 * (TauCeti.qPochhammerInf (-q) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) ≠ 0 := by
      have h1 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (a := -q) hq2 (by simpa using hq)
      have h2 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
      exact mul_ne_zero two_ne_zero (div_ne_zero h1 h2)
    have hsum_eq :
        (∑' n : ℕ, q ^ (2 * (n + 1)) / (1 - q ^ (2 * (n + 1))) *
          (1 - TauCeti.qPochhammer (q ^ 4) (q ^ 4) (n + 1))) =
        ∑' n : ℕ, q ^ (2 * (n + 2)) / (1 - q ^ (2 * (n + 2))) *
          (1 - TauCeti.qPochhammer (q ^ 4) (q ^ 4) (n + 1)) := by
      have hc := mul_left_cancel₀ hpre_ne heq_rhs
      exact add_left_cancel hc
    have hq4_le : ‖q ^ 4‖ ≤ 1 / 4 := by
      rw [norm_pow]
      calc ‖q‖ ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ (norm_nonneg q) hq14 4
        _ ≤ 1 / 4 := by norm_num
    have hs_L : Summable fun n : ℕ ↦ q ^ (2 * (n + 1)) / (1 - q ^ (2 * (n + 1))) *
        (1 - TauCeti.qPochhammer (q ^ 4) (q ^ 4) (n + 1)) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg (q ^ 2)) hq2).mul_left
          (2 * ‖q ^ 2‖ * (1 + Real.exp (1 / 2)))))
      have hden : (1 : ℝ) / 2 ≤ ‖1 - q ^ (2 * (n + 1))‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (q ^ (2 * (n + 1)))
        rw [norm_one, norm_pow] at htri
        have : ‖q‖ ^ (2 * (n + 1)) ≤ ‖q‖ := by
          calc ‖q‖ ^ (2 * (n + 1)) ≤ ‖q‖ ^ 1 :=
                pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
            _ = ‖q‖ := pow_one _
        linarith
      have hfac : ‖1 - TauCeti.qPochhammer (q ^ 4) (q ^ 4) (n + 1)‖ ≤ 1 + Real.exp (1 / 2) := by
        calc _ ≤ ‖(1 : ℂ)‖ + ‖TauCeti.qPochhammer (q ^ 4) (q ^ 4) (n + 1)‖ := norm_sub_le _ _
          _ ≤ 1 + Real.exp (1 / 2) := by
            rw [norm_one]; gcongr
            exact norm_qPochhammer_le_exp hq4_le (by linarith) (n + 1)
      rw [norm_mul, norm_div, norm_pow, show ‖q‖ ^ (2 * (n + 1)) = ‖q ^ 2‖ * ‖q ^ 2‖ ^ n by
        rw [norm_pow, ← pow_mul, ← pow_add]; congr 1; ring]
      calc ‖q ^ 2‖ * ‖q ^ 2‖ ^ n / ‖1 - q ^ (2 * (n + 1))‖ *
            ‖1 - TauCeti.qPochhammer (q ^ 4) (q ^ 4) (n + 1)‖
          ≤ ‖q ^ 2‖ * ‖q ^ 2‖ ^ n / (1 / 2) * (1 + Real.exp (1 / 2)) := by gcongr
        _ = 2 * ‖q ^ 2‖ * (1 + Real.exp (1 / 2)) * ‖q ^ 2‖ ^ n := by ring
    have hs_R : Summable fun n : ℕ ↦ q ^ (2 * (n + 2)) / (1 - q ^ (2 * (n + 2))) *
        (1 - TauCeti.qPochhammer (q ^ 4) (q ^ 4) (n + 1)) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg (q ^ 2)) hq2).mul_left
          (2 * ‖q ^ 2‖ * (1 + Real.exp (1 / 2)))))
      have hden : (1 : ℝ) / 2 ≤ ‖1 - q ^ (2 * (n + 2))‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (q ^ (2 * (n + 2)))
        rw [norm_one, norm_pow] at htri
        have : ‖q‖ ^ (2 * (n + 2)) ≤ ‖q‖ := by
          calc ‖q‖ ^ (2 * (n + 2)) ≤ ‖q‖ ^ 1 :=
                pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
            _ = ‖q‖ := pow_one _
        linarith
      have hfac : ‖1 - TauCeti.qPochhammer (q ^ 4) (q ^ 4) (n + 1)‖ ≤ 1 + Real.exp (1 / 2) := by
        calc _ ≤ ‖(1 : ℂ)‖ + ‖TauCeti.qPochhammer (q ^ 4) (q ^ 4) (n + 1)‖ := norm_sub_le _ _
          _ ≤ 1 + Real.exp (1 / 2) := by
            rw [norm_one]; gcongr
            exact norm_qPochhammer_le_exp hq4_le (by linarith) (n + 1)
      rw [norm_mul, norm_div, norm_pow]
      have hp : ‖q‖ ^ (2 * (n + 2)) ≤ ‖q ^ 2‖ * ‖q ^ 2‖ ^ n := by
        rw [norm_pow, ← pow_mul, ← pow_add]
        exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
      calc ‖q‖ ^ (2 * (n + 2)) / ‖1 - q ^ (2 * (n + 2))‖ *
            ‖1 - TauCeti.qPochhammer (q ^ 4) (q ^ 4) (n + 1)‖
          ≤ ‖q ^ 2‖ * ‖q ^ 2‖ ^ n / (1 / 2) * (1 + Real.exp (1 / 2)) := by gcongr
        _ = 2 * ‖q ^ 2‖ * (1 + Real.exp (1 / 2)) * ‖q ^ 2‖ ^ n := by ring
    have hpeel := hs_L.tsum_eq_zero_add
    rw [hpeel] at hsum_eq
    have hdiff0 : q ^ 6 / (1 - q ^ 2) + ∑' n : ℕ, tailTerm q n = 0 := by
      have h0 : q ^ (2 * (0 + 1)) / (1 - q ^ (2 * (0 + 1))) *
          (1 - TauCeti.qPochhammer (q ^ 4) (q ^ 4) (0 + 1)) = q ^ 6 / (1 - q ^ 2) := by
        simp only [zero_add, mul_one, TauCeti.qPochhammer_one, sub_sub_cancel]; ring
      rw [h0] at hsum_eq
      have htail_eq :
          (∑' n : ℕ, q ^ (2 * (n + 1 + 1)) / (1 - q ^ (2 * (n + 1 + 1))) *
            (1 - TauCeti.qPochhammer (q ^ 4) (q ^ 4) (n + 1 + 1))) -
          (∑' n : ℕ, q ^ (2 * (n + 2)) / (1 - q ^ (2 * (n + 2))) *
            (1 - TauCeti.qPochhammer (q ^ 4) (q ^ 4) (n + 1))) =
          ∑' n : ℕ, tailTerm q n := by
        rw [← Summable.tsum_sub ((summable_nat_add_iff 1).mpr hs_L) hs_R]
        refine tsum_congr fun n ↦ ?_
        simp only [tailTerm, TauCeti.qPochhammer_succ]
        rw [show q ^ 4 * (q ^ 4) ^ (n + 1) = q ^ (4 * (n + 2)) by
          rw [← pow_mul, ← pow_add]; congr 1; ring]
        ring
      linear_combination hsum_eq - htail_eq
    have hq6 : q ^ 6 ≠ 0 := pow_ne_zero 6 hq0
    symm
    calc (1 : ℂ) / (1 - q ^ 2) + (∑' n : ℕ, tailTerm q n) / q ^ 6
        = (q ^ 6 / (1 - q ^ 2) + ∑' n : ℕ, tailTerm q n) / q ^ 6 := by
          field_simp [hq6]
      _ = 0 / q ^ 6 := by rw [hdiff0]
      _ = 0 := zero_div _
  have h10 : (1 : ℂ) = 0 := tendsto_nhds_unique hsum_lim hzero
  norm_num at h10

end Papers.arxiv_2603_13915
