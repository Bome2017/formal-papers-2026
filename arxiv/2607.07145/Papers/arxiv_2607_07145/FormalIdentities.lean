module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric H. Liu, Ernest X. W. Xia, "A proof of
   Andrews-El Bachraoui's conjecture on the parity of coefficients of a $q$-series",
   arXiv:2607.07145v2, https://arxiv.org/abs/2607.07145. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07145.CompanionDecompositions
public import Papers.arxiv_2607_07145.PartitionsAndCompanions

/-!
# Formal-Analytic Bridges and Companion Identities in `ℤ⟦X⟧`

Bridges between the formal power series in `ℤ⟦X⟧` (`PartitionsAndCompanions`) and their analytic
evaluations on $\lVert q \rVert < 1$ over $\mathbb{C}$ (`AnalyticCompanions`,
`CompanionDecompositions`), lifting the companion decompositions to exact algebraic identities in
`ℤ⟦X⟧` and deducing the modulo-$4$ characterization of $s_1(n)$.

## Main declarations

* `eval_seriesS1`, `eval_seriesTe`, `eval_seriesTo`, `eval_seriesP`, `eval_altTriSeries`,
  `eval_pentagonalSeries`: absolute norm-summability and evaluation of each formal series to its
  analytic counterpart on $\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$.
* `pentagonalSeries_mul_seriesTe_eq_seriesP`: Rogers's false theta identity
  `(X; X)_∞ * seriesTe = seriesP` in `ℤ⟦X⟧`.
* `seriesS1_eq_altTri_add_four_mul_X_mul_seriesTo`: `seriesS1 = altTriSeries + 4 * X * seriesTo`
  in `ℤ⟦X⟧`.
* `pentagonalSeries_sq_mul_two_mul_X_mul_seriesTo`: cleared-denominator identity
  `(X; X)_∞^2 * (2 * X * seriesTo) = (X^2; X^2)_∞^2 * seriesP - (X; X)_∞^2 * altTriSeries`.
* `seriesS1_eq_companion`: `(X; X)_∞ * seriesS1 = (X^2; X^2)_∞^2 * seriesTe + 2 * X * (X; X)_∞
  * seriesTo`.
* `s1_modEq_four`, `s1_mod_four_cases`: modulo-$4$ characterization of $s_1(n)$.

## Source correspondence

* Section 1: companion identity, Theorem 1.1 (`s1_modEq_four`, `s1_mod_four_cases`).
* Section 2: Rogers's identity (`pentagonalSeries_mul_seriesTe_eq_seriesP`), Eq. `(2.4)`
  (`pentagonalSeries_sq_mul_two_mul_X_mul_seriesTo`).
* Section 3: Eq. `(3.1)` (`seriesS1_eq_altTri_add_four_mul_X_mul_seriesTo`).
-/

@[expose] public section

namespace Papers.arxiv_2607_07145

open PowerSeries
open scoped PowerSeries.WithPiTopology

private noncomputable def cℤ (n : ℕ) (f : ℤ⟦X⟧) : ℤ := PowerSeries.coeff n f

private lemma cℤ_def (n : ℕ) (f : ℤ⟦X⟧) : cℤ n f = PowerSeries.coeff n f := rfl

private lemma norm_intCast_ℂ (z : ℤ) : ‖(z : ℂ)‖ = |(z : ℝ)| := by
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]

private lemma two_mul_tri_fi (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma two_mul_pentagonal_nat (n : ℕ) : 2 * (n * (3 * n + 1) / 2) = n * (3 * n + 1) := by
  have : Even (n * (3 * n + 1)) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (3 * (k + k) + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp this)

private lemma summable_of_even_and_odd {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (he : Summable fun m : ℕ ↦ f (2 * m)) (ho : Summable fun m : ℕ ↦ f (2 * m + 1)) :
    Summable f := by
  refine summable_of_sum_range_le hf (c := (∑' m, f (2 * m)) + ∑' m, f (2 * m + 1)) fun N ↦ ?_
  let s₀ := (Finset.range N).image (2 * ·)
  let s₁ := (Finset.range N).image (2 * · + 1)
  have hsub : Finset.range N ⊆ s₀ ∪ s₁ := fun n hn ↦ by
    rw [Finset.mem_range] at hn
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega),
        by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega),
        rfl⟩)
  calc ∑ n ∈ Finset.range N, f n
      ≤ ∑ n ∈ s₀ ∪ s₁, f n := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf _
    _ ≤ (∑ n ∈ s₀, f n) + ∑ n ∈ s₁, f n := by
        linarith [Finset.sum_union_inter (s₁ := s₀) (s₂ := s₁) (f := f),
          Finset.sum_nonneg (s := s₀ ∩ s₁) fun x _ ↦ hf x]
    _ = (∑ m ∈ Finset.range N, f (2 * m)) + ∑ m ∈ Finset.range N, f (2 * m + 1) := by
        rw [Finset.sum_image (fun a _ b _ h ↦ by omega),
          Finset.sum_image (fun a _ b _ h ↦ by omega)]
    _ ≤ (∑' m, f (2 * m)) + ∑' m, f (2 * m + 1) :=
        add_le_add (he.sum_le_tsum _ fun _ _ ↦ hf _) (ho.sum_le_tsum _ fun _ _ ↦ hf _)

private lemma eq_of_tsum_pow_eq {f g : ℤ⟦X⟧}
    (hf : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ ↦ ‖(cℤ n f : ℂ) * q ^ n‖)
    (hg : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ ↦ ‖(cℤ n g : ℂ) * q ^ n‖)
    (heq : ∀ q : ℂ, ‖q‖ < 1 →
      (∑' n : ℕ, (cℤ n f : ℂ) * q ^ n) = ∑' n : ℕ, (cℤ n g : ℂ) * q ^ n) : f = g := by
  let a : ℕ → ℤ := fun n ↦ cℤ n f - cℤ n g
  have ha_sum : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ ↦ ‖(a n : ℂ) * q ^ n‖ := fun q hq ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((hf q hq).add (hg q hq))
    have hsplit : (a n : ℂ) * q ^ n = (cℤ n f : ℂ) * q ^ n - (cℤ n g : ℂ) * q ^ n := by
      dsimp only [a]; push_cast; ring
    rw [hsplit]
    exact norm_sub_le _ _
  have ha_zero : ∀ q : ℂ, ‖q‖ < 1 → (∑' n : ℕ, (a n : ℂ) * q ^ n) = 0 := fun q hq ↦ by
    have hsum : (∑' n : ℕ, (a n : ℂ) * q ^ n) =
        (∑' n : ℕ, (cℤ n f : ℂ) * q ^ n) - ∑' n : ℕ, (cℤ n g : ℂ) * q ^ n := by
      rw [← (hf q hq).of_norm.tsum_sub (hg q hq).of_norm]
      refine tsum_congr fun n ↦ ?_
      dsimp only [a]; push_cast; ring
    rw [hsum, heq q hq, sub_self]
  ext n
  induction n using Nat.strong_induction_on with
  | ind N ih =>
    have hvan : ∀ r : ℂ, ‖r‖ < 1 → r ≠ 0 → (∑' m : ℕ, (a (N + m) : ℂ) * r ^ m) = 0 := by
      intro r hr hr0
      have h0 := ha_zero r hr
      have hs := (ha_sum r hr).of_norm
      rw [← hs.sum_add_tsum_nat_add N] at h0
      have hpref : (∑ k ∈ Finset.range N, (a k : ℂ) * r ^ k) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkn : k < N := Finset.mem_range.mp hk
        have := ih k hkn
        dsimp only [a, cℤ]; rw [sub_eq_zero.mpr this]; simp
      rw [hpref, zero_add] at h0
      have hpull : (∑' m : ℕ, (a (N + m) : ℂ) * r ^ (m + N)) =
          r ^ N * ∑' m : ℕ, (a (N + m) : ℂ) * r ^ m := by
        rw [← tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        rw [pow_add]; ring
      have hpull' : (∑' m : ℕ, (a (m + N) : ℂ) * r ^ (m + N)) =
          r ^ N * ∑' m : ℕ, (a (N + m) : ℂ) * r ^ m := by
        simpa only [add_comm] using hpull
      rw [hpull'] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero N hr0)
    have hhalf : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
    have hs_tail : Summable fun m : ℕ ↦ ‖(a (N + m + 1) : ℂ) * (1 / 2 : ℂ) ^ m‖ := by
      have h1 : Summable fun m : ℕ ↦ ‖(a (m + (N + 1)) : ℂ) * (1 / 2 : ℂ) ^ (m + (N + 1))‖ :=
        (ha_sum (1 / 2) hhalf).comp_injective (add_left_injective (N + 1))
      refine (h1.mul_left ((2 : ℝ) ^ (N + 1))).congr fun m ↦ ?_
      rw [show m + (N + 1) = (N + 1) + m by omega, norm_mul, norm_mul, norm_pow, norm_pow,
        show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      rw [pow_add (1 / 2 : ℝ) (N + 1) m]
      have hcancel : (2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ (N + 1) = 1 := by
        rw [← mul_pow]; norm_num
      calc (2 : ℝ) ^ (N + 1) * (‖(a ((N + 1) + m) : ℂ)‖ *
            ((1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ m))
          = ((2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ (N + 1)) *
              (‖(a ((N + 1) + m) : ℂ)‖ * (1 / 2 : ℝ) ^ m) := by ring
        _ = ‖(a ((N + 1) + m) : ℂ)‖ * (1 / 2 : ℝ) ^ m := by rw [hcancel, one_mul]
        _ = ‖(a (N + m + 1) : ℂ)‖ * (1 / 2 : ℝ) ^ m := by
            rw [show (N + 1) + m = N + m + 1 by omega]
    let C : ℝ := ∑' m : ℕ, ‖(a (N + m + 1) : ℂ) * (1 / 2 : ℂ) ^ m‖
    have hbound : ∀ k : ℕ, ‖(a N : ℂ)‖ ≤ (1 / ((k : ℝ) + 2)) * C := fun k ↦ by
      let r : ℂ := ((1 / ((k : ℝ) + 2) : ℝ) : ℂ)
      have hr0 : 0 < (1 / ((k : ℝ) + 2) : ℝ) := by positivity
      have hr_half : (1 / ((k : ℝ) + 2) : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      have hr1 : ‖r‖ < 1 := by
        dsimp only [r]; rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; linarith
      have hr_ne : r ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
      have hv := hvan r hr1 hr_ne
      have hs_r : Summable fun m : ℕ ↦ (a (N + m) : ℂ) * r ^ m := by
        have h1 : Summable fun m : ℕ ↦ (a (m + N) : ℂ) * r ^ (m + N) :=
          (ha_sum r hr1).of_norm.comp_injective (add_left_injective N)
        refine (h1.mul_left (r ^ N)⁻¹).congr fun m ↦ ?_
        rw [add_comm m N, pow_add]
        field_simp [pow_ne_zero N hr_ne]
      rw [hs_r.tsum_eq_zero_add, add_zero, pow_zero, mul_one] at hv
      have haN : (a N : ℂ) = -∑' m : ℕ, (a (N + (m + 1)) : ℂ) * r ^ (m + 1) :=
        eq_neg_of_add_eq_zero_left hv
      have hs_r_tail : Summable fun m : ℕ ↦ ‖(a (N + m + 1) : ℂ) * r ^ (m + 1)‖ := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
          (hs_tail.mul_left (1 / ((k : ℝ) + 2)))
        rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_succ',
          show ‖r‖ = (1 / ((k : ℝ) + 2) : ℝ) by
            dsimp only [r]; rw [Complex.norm_real, Real.norm_of_nonneg hr0.le],
          show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
        have h12 : (1 / ((k : ℝ) + 2) : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ m :=
          pow_le_pow_left₀ hr0.le hr_half m
        calc ‖(a (N + m + 1) : ℂ)‖ * ((1 / ((k : ℝ) + 2)) * (1 / ((k : ℝ) + 2)) ^ m)
            ≤ ‖(a (N + m + 1) : ℂ)‖ * ((1 / ((k : ℝ) + 2)) * (1 / 2 : ℝ) ^ m) := by gcongr
          _ = (1 / ((k : ℝ) + 2)) * (‖(a (N + m + 1) : ℂ)‖ * (1 / 2 : ℝ) ^ m) := by ring
      calc ‖(a N : ℂ)‖
          = ‖∑' m : ℕ, (a (N + m + 1) : ℂ) * r ^ (m + 1)‖ := by
            rw [haN, norm_neg]; rfl
        _ ≤ ∑' m : ℕ, ‖(a (N + m + 1) : ℂ) * r ^ (m + 1)‖ := norm_tsum_le_tsum_norm hs_r_tail
        _ ≤ ∑' m : ℕ, (1 / ((k : ℝ) + 2)) * ‖(a (N + m + 1) : ℂ) * (1 / 2 : ℂ) ^ m‖ := by
            refine hs_r_tail.tsum_le_tsum (fun m ↦ ?_) (hs_tail.mul_left _)
            rw [norm_mul, norm_mul, norm_pow, norm_pow,
              show ‖r‖ = (1 / ((k : ℝ) + 2) : ℝ) by
                dsimp only [r]; rw [Complex.norm_real, Real.norm_of_nonneg hr0.le],
              show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, pow_succ']
            have h12 : (1 / ((k : ℝ) + 2) : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ m :=
              pow_le_pow_left₀ hr0.le hr_half m
            calc ‖(a (N + m + 1) : ℂ)‖ * ((1 / ((k : ℝ) + 2)) * (1 / ((k : ℝ) + 2)) ^ m)
                ≤ ‖(a (N + m + 1) : ℂ)‖ * ((1 / ((k : ℝ) + 2)) * (1 / 2 : ℝ) ^ m) := by gcongr
              _ = (1 / ((k : ℝ) + 2)) * (‖(a (N + m + 1) : ℂ)‖ * (1 / 2 : ℝ) ^ m) := by ring
        _ = (1 / ((k : ℝ) + 2)) * C := tsum_mul_left
    have hlim : Filter.Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 2)) * C) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)).mul_const C
    have haN0 : (a N : ℂ) = 0 :=
      norm_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim
        (Filter.Eventually.of_forall hbound)) (norm_nonneg _))
    have hZ : a N = 0 := Int.cast_eq_zero.mp haN0
    exact sub_eq_zero.mp hZ

private lemma coeff_invOfUnit_one_sub_pow {b : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    cℤ n (invOfUnit (1 - (X : ℤ⟦X⟧) ^ b) 1) = if b ∣ n then 1 else 0 := by
  let g : ℤ⟦X⟧ := PowerSeries.mk fun m ↦ if b ∣ m then (1 : ℤ) else 0
  have hb0 : b ≠ 0 := by omega
  have hg : (1 - (X : ℤ⟦X⟧) ^ b) * g = 1 := by
    ext m
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
    by_cases hm : b ≤ m
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
      simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one, g]
      have hdiv : b ∣ m ↔ b ∣ m - b := ⟨fun h ↦ Nat.dvd_sub h dvd_rfl, fun h ↦ by
        obtain ⟨k, hk⟩ := h
        exact ⟨k + 1, by rw [mul_add, mul_one, ← hk, Nat.sub_add_cancel hm]⟩⟩
      by_cases hm0 : m = 0
      · exfalso; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm0]
        by_cases hbm : b ∣ m
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hbm h,
            ite_eq_left_iff.mpr fun h ↦ absurd (hdiv.mp hbm) h]; simp
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbm,
            ite_eq_right_iff.mpr fun h ↦ absurd (hdiv.mpr h) hbm]; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      simp only [sub_zero, PowerSeries.coeff_mk, PowerSeries.coeff_one, g]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hnb : ¬ b ∣ m := fun hbm ↦ by
          rcases hbm with ⟨k, rfl⟩
          rcases k with _ | k'
          · exact hm0 rfl
          · exact hm (Nat.le_mul_of_pos_right b (Nat.succ_pos k'))
        simp [hm0, hnb]
  have hcc : constantCoeff (1 - (X : ℤ⟦X⟧) ^ b) = 1 := by simp [hb0]
  have hu : IsUnit (1 - (X : ℤ⟦X⟧) ^ b) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hcc]; exact isUnit_one
  have heq : invOfUnit (1 - (X : ℤ⟦X⟧) ^ b) 1 = g :=
    hu.mul_left_cancel ((PowerSeries.mul_invOfUnit _ 1 hcc).trans hg.symm)
  rw [cℤ_def, heq, PowerSeries.coeff_mk]

private lemma invOfUnit_prod_eq_prod_invOfUnit {ι : Type*} (s : Finset ι) (f : ι → ℤ⟦X⟧)
    (hf : ∀ i ∈ s, constantCoeff (f i) = 1) :
    invOfUnit (∏ i ∈ s, f i) 1 = ∏ i ∈ s, invOfUnit (f i) 1 := by
  have hcc : constantCoeff (∏ i ∈ s, f i) = 1 := by
    rw [map_prod]; exact Finset.prod_eq_one hf
  have hu : IsUnit (∏ i ∈ s, f i) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hcc]; exact isUnit_one
  refine hu.mul_left_cancel ?_
  rw [PowerSeries.mul_invOfUnit _ 1 hcc, ← Finset.prod_mul_distrib]
  exact (Finset.prod_eq_one fun i hi ↦ PowerSeries.mul_invOfUnit (f i) 1 (hf i hi)).symm

private lemma tsum_coeff_invOfUnit_one_sub_pow {b : ℕ} (hb : 1 ≤ b) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(cℤ n (invOfUnit (1 - (X : ℤ⟦X⟧) ^ b) 1) : ℂ) * q ^ n‖) ∧
      (∑' n : ℕ, (cℤ n (invOfUnit (1 - (X : ℤ⟦X⟧) ^ b) 1) : ℂ) * q ^ n) = (1 - q ^ b)⁻¹ := by
  have hb0 : 0 < b := hb
  have hqb : ‖q ^ b‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hb0.ne'
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (norm_nonneg q) hq), ?_⟩
  · rw [coeff_invOfUnit_one_sub_pow hb n]; split_ifs <;> simp [norm_pow]
  · simp_rw [coeff_invOfUnit_one_sub_pow hb]
    have hinj : Function.Injective (fun k : ℕ ↦ b * k) :=
      fun x y h ↦ Nat.eq_of_mul_eq_mul_left hb0 h
    have h0 : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ ↦ b * k) →
        ((if b ∣ n then (1 : ℤ) else 0 : ℤ) : ℂ) * q ^ n = 0 := fun n hn ↦ by
      have hnd : ¬ b ∣ n := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
      simp [hnd]
    rw [← hinj.tsum_eq (Function.support_subset_iff'.mpr h0)]
    simp only [dvd_mul_right, ↓reduceIte, Int.cast_one, one_mul]
    simp_rw [pow_mul]
    exact tsum_geometric_of_norm_lt_one hqb

private lemma eval_mul_of_summable_norm {f g : ℤ⟦X⟧} {q : ℂ}
    (hf : Summable fun n : ℕ ↦ ‖(cℤ n f : ℂ) * q ^ n‖)
    (hg : Summable fun n : ℕ ↦ ‖(cℤ n g : ℂ) * q ^ n‖) :
    Summable (fun n : ℕ ↦ ‖(cℤ n (f * g) : ℂ) * q ^ n‖) ∧
      (∑' n : ℕ, (cℤ n (f * g) : ℂ) * q ^ n) =
        (∑' n : ℕ, (cℤ n f : ℂ) * q ^ n) * (∑' n : ℕ, (cℤ n g : ℂ) * q ^ n) := by
  have heq : ∀ n : ℕ, (cℤ n (f * g) : ℂ) * q ^ n =
      ∑ kl ∈ Finset.antidiagonal n,
        ((cℤ kl.1 f : ℂ) * q ^ kl.1) * ((cℤ kl.2 g : ℂ) * q ^ kl.2) := fun n ↦ by
    rw [cℤ_def, PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [Finset.mem_antidiagonal] at hkl
    rw [cℤ_def, cℤ_def, Int.cast_mul, ← hkl, pow_add]; ring
  refine ⟨(summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).congr
    fun n ↦ by rw [heq], ?_⟩
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg]
  exact tsum_congr fun n ↦ heq n

private lemma eval_prod_of_summable_norm {ι : Type*} (s : Finset ι) (f : ι → ℤ⟦X⟧) {q : ℂ}
    (hf : ∀ i ∈ s, Summable fun n : ℕ ↦ ‖(cℤ n (f i) : ℂ) * q ^ n‖) :
    Summable (fun n : ℕ ↦ ‖(cℤ n (∏ i ∈ s, f i) : ℂ) * q ^ n‖) ∧
      (∑' n : ℕ, (cℤ n (∏ i ∈ s, f i) : ℂ) * q ^ n) =
        ∏ i ∈ s, ∑' n : ℕ, (cℤ n (f i) : ℂ) * q ^ n := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨(summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [cℤ_def, Finset.mem_singleton.not.mp hn]).congr fun n ↦ rfl, ?_⟩
    simp only [Finset.prod_empty, cℤ_def, PowerSeries.coeff_one]
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn])]; simp
  | insert a t ha ih =>
    have ht := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a t)
    have hmul := eval_mul_of_summable_norm ha' ht.1
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨hmul.1, hmul.2.trans (congrArg _ ht.2)⟩

private lemma coeff_nonneg_mul {f g : ℤ⟦X⟧}
    (hf : ∀ n : ℕ, 0 ≤ cℤ n f) (hg : ∀ n : ℕ, 0 ≤ cℤ n g) (n : ℕ) :
    0 ≤ cℤ n (f * g) := by
  rw [cℤ_def, PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun xy _ ↦ mul_nonneg (hf xy.1) (hg xy.2)

private lemma coeff_nonneg_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ⟦X⟧)
    (hf : ∀ i ∈ s, ∀ n : ℕ, 0 ≤ cℤ n (f i)) (n : ℕ) :
    0 ≤ cℤ n (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction generalizing n with
  | empty => simp [cℤ_def, PowerSeries.coeff_one]; split_ifs <;> norm_num
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact coeff_nonneg_mul (hf a (Finset.mem_insert_self a t))
      (fun m ↦ ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) m) n

private lemma coeff_tprod_one_add_X_pow_add (k N d : ℕ) (hd : d ≤ N) :
    cℤ d (∏' j : ℕ, (1 + (X : ℤ⟦X⟧) ^ (k + 1 + j))) =
      cℤ d (∏ j ∈ Finset.range N, (1 + (X : ℤ⟦X⟧) ^ (k + 1 + j))) := by
  let g : ℕ → ℤ⟦X⟧ := fun j ↦ 1 + (X : ℤ⟦X⟧) ^ (k + 1 + j)
  have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (fun m : ℕ ↦ Finset.range (m + 1)) (g := g) fun m i hi ↦ by
      have him : m + 1 ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
      dsimp only [g]; rw [add_sub_cancel_left]
      exact pow_dvd_pow (X : ℤ⟦X⟧) (by omega)
  change PowerSeries.coeff d (∏' j : ℕ, g j) = PowerSeries.coeff d (∏ j ∈ Finset.range N, g j)
  rw [hp.tprod_eq, PowerSeries.coeff_mk]
  refine (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.range_mono (le_max_left (d + 1) N)) fun i hi ↦ ?_).symm.trans
    (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (le_max_right (d + 1) N)) fun i hi ↦ ?_)
  · have h1 : d + 1 ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2)
    dsimp only [g]; rw [add_sub_cancel_left]; exact pow_dvd_pow (X : ℤ⟦X⟧) (by omega)
  · have h1 : N ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2)
    dsimp only [g]; rw [add_sub_cancel_left]; exact pow_dvd_pow (X : ℤ⟦X⟧) (by omega)

private lemma eval_tprod_one_add_X_pow_add (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(cℤ n (∏' j : ℕ, (1 + (X : ℤ⟦X⟧) ^ (k + 1 + j))) : ℂ) * q ^ n‖) ∧
      (∑' n : ℕ, (cℤ n (∏' j : ℕ, (1 + (X : ℤ⟦X⟧) ^ (k + 1 + j))) : ℂ) * q ^ n) =
        TauCeti.qPochhammerInf (-q ^ (k + 1)) q := by
  let P : ℕ → ℤ⟦X⟧ := fun M ↦ ∏ j ∈ Finset.range M, (1 + (X : ℤ⟦X⟧) ^ (k + 1 + j))
  let G : ℤ⟦X⟧ := ∏' j : ℕ, (1 + (X : ℤ⟦X⟧) ^ (k + 1 + j))
  have hP_nonneg : ∀ M n : ℕ, 0 ≤ cℤ n (P M) := fun M n ↦
    coeff_nonneg_prod (Finset.range M) (fun j ↦ 1 + (X : ℤ⟦X⟧) ^ (k + 1 + j))
      (fun j _ m ↦ by
        rw [cℤ_def, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
        split_ifs <;> norm_num) n
  have hP_le : ∀ M n : ℕ, cℤ n (P M) ≤ cℤ n G := fun M n ↦ by
    have h1 : P (max M n) = P M * ∏ j ∈ Finset.Ico M (max M n), (1 + (X : ℤ⟦X⟧) ^ (k + 1 + j)) :=
      (Finset.prod_range_mul_prod_Ico _ (le_max_left M n)).symm
    have hG : cℤ n G = cℤ n (P (max M n)) :=
      coeff_tprod_one_add_X_pow_add k (max M n) n (le_max_right M n)
    rw [hG, cℤ_def, h1]
    let Q := ∏ j ∈ Finset.Ico M (max M n), (1 + (X : ℤ⟦X⟧) ^ (k + 1 + j))
    have hQ_cc : PowerSeries.constantCoeff Q = 1 := by
      dsimp only [Q]; rw [map_prod]; exact Finset.prod_eq_one fun j _ ↦ by simp
    have hQ_nn : ∀ m : ℕ, 0 ≤ cℤ m Q := fun m ↦
      coeff_nonneg_prod (Finset.Ico M (max M n)) (fun j ↦ 1 + (X : ℤ⟦X⟧) ^ (k + 1 + j))
        (fun j _ r ↦ by
          rw [cℤ_def, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
          split_ifs <;> norm_num) m
    change PowerSeries.coeff n (P M) ≤ PowerSeries.coeff n (P M * Q)
    rw [PowerSeries.coeff_mul]
    have hdiag : (n, 0) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr rfl
    calc PowerSeries.coeff n (P M)
        = PowerSeries.coeff n (P M) * PowerSeries.coeff 0 Q := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff, hQ_cc, mul_one]
      _ ≤ ∑ xy ∈ Finset.antidiagonal n, PowerSeries.coeff xy.1 (P M) * PowerSeries.coeff xy.2 Q :=
          Finset.single_le_sum (fun xy _ ↦ mul_nonneg (hP_nonneg M xy.1) (hQ_nn xy.2)) hdiag
  have hG_nn : ∀ n : ℕ, 0 ≤ cℤ n G := fun n ↦ (hP_nonneg n n).trans (hP_le n n)
  have hP_eval : ∀ (M : ℕ) (z : ℂ), ‖z‖ < 1 →
      (∑' n : ℕ, (cℤ n (P M) : ℂ) * z ^ n) =
        ∏ j ∈ Finset.range M, (1 + z ^ (k + 1 + j)) := fun M z _ ↦ by
    have he := eval_prod_of_summable_norm (Finset.range M)
      (fun j ↦ 1 + (X : ℤ⟦X⟧) ^ (k + 1 + j)) (q := z) fun j _ ↦ by
        refine (summable_of_ne_finset_zero (s := {0, k + 1 + j}) fun n hn ↦ ?_).congr fun _ ↦ rfl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [cℤ_def, hn.1, hn.2]
    dsimp only [P]; rw [he.2]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hf : ∀ n : ℕ, n ∉ ({0, k + 1 + j} : Finset ℕ) →
        (cℤ n (1 + (X : ℤ⟦X⟧) ^ (k + 1 + j)) : ℂ) * z ^ n = 0 := fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [cℤ_def, hn.1, hn.2]
    rw [tsum_eq_sum hf, Finset.sum_pair (by omega : (0 : ℕ) ≠ k + 1 + j)]
    simp [cℤ_def, PowerSeries.coeff_one]
  have hsum_G_real : Summable fun n : ℕ ↦ (cℤ n G : ℝ) * ‖q‖ ^ n := by
    refine summable_of_sum_range_le (fun n ↦ mul_nonneg (by exact_mod_cast hG_nn n)
      (pow_nonneg (norm_nonneg q) n)) (c := Real.exp (1 / (1 - ‖q‖))) fun N ↦ ?_
    have h1 : (∑ n ∈ Finset.range N, (cℤ n G : ℝ) * ‖q‖ ^ n) =
        ∑ n ∈ Finset.range N, (cℤ n (P N) : ℝ) * ‖q‖ ^ n :=
      Finset.sum_congr rfl fun n hn ↦ by
        rw [show G = ∏' j : ℕ, (1 + (X : ℤ⟦X⟧) ^ (k + 1 + j)) from rfl,
          coeff_tprod_one_add_X_pow_add k N n (Finset.mem_range.mp hn).le]
    have h2 : (∑ n ∈ Finset.range N, (cℤ n (P N) : ℝ) * ‖q‖ ^ n) ≤
        ∏ j ∈ Finset.range N, (1 + ‖q‖ ^ (k + 1 + j)) := by
      have hPN_sum : Summable fun n : ℕ ↦ (cℤ n (P N) : ℝ) * ‖q‖ ^ n := by
        have := (eval_prod_of_summable_norm (Finset.range N)
          (fun j ↦ 1 + (X : ℤ⟦X⟧) ^ (k + 1 + j)) (q := (‖q‖ : ℂ)) fun j _ ↦ by
            refine (summable_of_ne_finset_zero (s := {0, k + 1 + j}) fun n hn ↦ ?_).congr
              fun _ ↦ rfl
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
            simp [cℤ_def, hn.1, hn.2]).1
        exact this.congr fun n ↦ by
          rw [norm_mul, norm_intCast_ℂ, Complex.norm_pow, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg q),
            abs_of_nonneg (by exact_mod_cast hP_nonneg N n)]
      have hsum_val : (∑' n : ℕ, (cℤ n (P N) : ℝ) * ‖q‖ ^ n) =
          ∏ j ∈ Finset.range N, (1 + ‖q‖ ^ (k + 1 + j)) := by
        have hc := hP_eval N (‖q‖ : ℂ) (by simpa using hq)
        exact Complex.ofReal_injective (by simpa [Complex.ofReal_tsum] using hc)
      rw [← hsum_val]
      exact hPN_sum.sum_le_tsum (Finset.range N) fun n _ ↦
        mul_nonneg (by exact_mod_cast hP_nonneg N n) (pow_nonneg (norm_nonneg q) n)
    have h3 : (∏ j ∈ Finset.range N, (1 + ‖q‖ ^ (k + 1 + j))) ≤
        Real.exp (1 / (1 - ‖q‖)) := by
      calc (∏ j ∈ Finset.range N, (1 + ‖q‖ ^ (k + 1 + j)))
          ≤ ∏ j ∈ Finset.range N, Real.exp (‖q‖ ^ (k + 1 + j)) := by
            gcongr with j _
            linarith [Real.add_one_le_exp (‖q‖ ^ (k + 1 + j))]
        _ = Real.exp (∑ j ∈ Finset.range N, ‖q‖ ^ (k + 1 + j)) :=
            (Real.exp_sum _ _).symm
        _ ≤ Real.exp (1 / (1 - ‖q‖)) := by
            refine Real.exp_le_exp.mpr ?_
            have hgeo : ∑ j ∈ Finset.range N, ‖q‖ ^ (k + 1 + j) ≤ ∑ j ∈ Finset.range N, ‖q‖ ^ j :=
              Finset.sum_le_sum fun j _ ↦ pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
            have hgeom : Summable fun j : ℕ ↦ ‖q‖ ^ j :=
              summable_geometric_of_lt_one (norm_nonneg q) hq
            rw [one_div]
            exact hgeo.trans ((hgeom.sum_le_tsum (Finset.range N) fun _ _ ↦
              by positivity).trans_eq (tsum_geometric_of_lt_one (norm_nonneg q) hq))
    exact h1 ▸ h2.trans h3
  have hsum_G_norm : Summable fun n : ℕ ↦ ‖(cℤ n G : ℂ) * q ^ n‖ :=
    hsum_G_real.congr fun n ↦ by
      rw [norm_mul, norm_intCast_ℂ, Complex.norm_pow,
        abs_of_nonneg (by exact_mod_cast hG_nn n)]
  refine ⟨hsum_G_norm, ?_⟩
  have htend_prod : Filter.Tendsto (fun M : ℕ ↦ ∏ j ∈ Finset.range M, (1 + q ^ (k + 1 + j)))
      Filter.atTop (nhds (TauCeti.qPochhammerInf (-q ^ (k + 1)) q)) := by
    have hmul : Multipliable fun j : ℕ ↦ 1 + q ^ (k + 1 + j) :=
      (TauCeti.multipliable_one_sub_pow_mul hq (-q ^ k)).congr fun j ↦ by
        rw [mul_neg, sub_neg_eq_add, ← pow_add]
        congr 2; omega
    have hinf_eq : TauCeti.qPochhammerInf (-q ^ (k + 1)) q = ∏' j : ℕ, (1 + q ^ (k + 1 + j)) := by
      rw [QSeries.qPochhammerInf_eq_tprod (-q ^ (k + 1)) hq]
      refine tprod_congr fun j ↦ ?_
      rw [neg_mul, sub_neg_eq_add, ← pow_add]
    rw [hinf_eq]
    exact hmul.hasProd.tendsto_prod_nat
  have htend_eval : Filter.Tendsto
      (fun M : ℕ ↦ ∑' n : ℕ, (cℤ n (P M) : ℂ) * q ^ n)
      Filter.atTop (nhds (∑' n : ℕ, (cℤ n G : ℂ) * q ^ n)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have ht_real : Filter.Tendsto
        (fun M : ℕ ↦ (∑' n : ℕ, (cℤ n G : ℝ) * ‖q‖ ^ n) -
          ∑ n ∈ Finset.range M, (cℤ n G : ℝ) * ‖q‖ ^ n)
        Filter.atTop (nhds 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := ∑' n : ℕ,
        (cℤ n G : ℝ) * ‖q‖ ^ n)).sub hsum_G_real.hasSum.tendsto_sum_nat
    filter_upwards [(Metric.tendsto_nhds.mp ht_real) ε hε] with M hM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr
      (hsum_G_real.sum_le_tsum (Finset.range M) fun n _ ↦
        mul_nonneg (by exact_mod_cast hG_nn n) (pow_nonneg (norm_nonneg q) n)))] at hM
    have hPM_sum : Summable fun n : ℕ ↦ (cℤ n (P M) : ℂ) * q ^ n := by
      refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_G_norm).of_norm
      rw [norm_mul, norm_intCast_ℂ, Complex.norm_pow,
        abs_of_nonneg (by exact_mod_cast hP_nonneg M n),
        norm_mul, norm_intCast_ℂ, Complex.norm_pow,
        abs_of_nonneg (by exact_mod_cast hG_nn n)]
      exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr (hP_le M n)) (by positivity)
    have hdiff_sum : Summable fun n : ℕ ↦
        ‖(cℤ n (P M) : ℂ) * q ^ n - (cℤ n G : ℂ) * q ^ n‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ (norm_sub_le _ _).trans (by
          rw [norm_mul, norm_intCast_ℂ, Complex.norm_pow,
            abs_of_nonneg (by exact_mod_cast hP_nonneg M n),
            norm_mul, norm_intCast_ℂ, Complex.norm_pow,
            abs_of_nonneg (by exact_mod_cast hG_nn n)]
          have := hP_le M n
          have h0 : (0 : ℝ) ≤ cℤ n (P M) := by exact_mod_cast hP_nonneg M n
          have hle : (cℤ n (P M) : ℝ) ≤ cℤ n G := by exact_mod_cast this
          nlinarith [pow_nonneg (norm_nonneg q) n]))
        (hsum_G_real.mul_left 2)
    have hdiff_le : dist (∑' n : ℕ, (cℤ n (P M) : ℂ) * q ^ n)
          (∑' n : ℕ, (cℤ n G : ℂ) * q ^ n) ≤
        (∑' n : ℕ, (cℤ n G : ℝ) * ‖q‖ ^ n) -
          ∑ n ∈ Finset.range M, (cℤ n G : ℝ) * ‖q‖ ^ n := by
      rw [dist_eq_norm, ← hPM_sum.tsum_sub hsum_G_norm.of_norm]
      refine (norm_tsum_le_tsum_norm hdiff_sum).trans ?_
      rw [← hsum_G_real.sum_add_tsum_nat_add M, add_sub_cancel_left]
      rw [← hdiff_sum.sum_add_tsum_nat_add M]
      have hzero : (∑ n ∈ Finset.range M,
          ‖(cℤ n (P M) : ℂ) * q ^ n - (cℤ n G : ℂ) * q ^ n‖) = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          have hcn := coeff_tprod_one_add_X_pow_add k M n (Finset.mem_range.mp hn).le
          change ‖(cℤ n (P M) : ℂ) * q ^ n - (cℤ n G : ℂ) * q ^ n‖ = 0
          rw [show G = ∏' j : ℕ, (1 + (X : ℤ⟦X⟧) ^ (k + 1 + j)) from rfl, hcn, sub_self,
            norm_zero]
      rw [hzero, zero_add]
      refine (hdiff_sum.comp_injective (add_left_injective M)).tsum_le_tsum (fun n ↦ ?_)
        (hsum_G_real.comp_injective (add_left_injective M))
      change ‖(cℤ (n + M) (P M) : ℂ) * q ^ (n + M) - (cℤ (n + M) G : ℂ) * q ^ (n + M)‖ ≤
        (cℤ (n + M) G : ℝ) * ‖q‖ ^ (n + M)
      rw [← sub_mul, norm_mul, ← Int.cast_sub, norm_intCast_ℂ, Complex.norm_pow,
        show (|(cℤ (n + M) (P M) - cℤ (n + M) G : ℤ)| : ℝ) =
          (cℤ (n + M) G : ℝ) - cℤ (n + M) (P M) by
          have hle : (cℤ (n + M) (P M) : ℝ) ≤ cℤ (n + M) G :=
            by exact_mod_cast hP_le M (n + M)
          rw [Int.cast_sub, abs_of_nonpos (sub_nonpos.mpr hle)]
          ring]
      have h0 : (0 : ℝ) ≤ cℤ (n + M) (P M) := by exact_mod_cast hP_nonneg M (n + M)
      nlinarith [pow_nonneg (norm_nonneg q) (n + M)]
    exact lt_of_le_of_lt hdiff_le hM
  exact tendsto_nhds_unique (htend_eval.congr fun M ↦ hP_eval M q hq) htend_prod

private lemma eval_tsum_nonneg_of_X_pow {f : ℕ → ℤ⟦X⟧} {F : ℕ → ℂ → ℂ}
    (hf_nn : ∀ k n : ℕ, 0 ≤ cℤ n (f k))
    (hf_dvd : ∀ k n : ℕ, n < k → cℤ n (f k) = 0)
    (hf_eval : ∀ (k : ℕ) (q : ℂ), ‖q‖ < 1 →
      Summable (fun n : ℕ ↦ ‖(cℤ n (f k) : ℂ) * q ^ n‖) ∧
        (∑' n : ℕ, (cℤ n (f k) : ℂ) * q ^ n) = F k q)
    (hF_sum : ∀ q : ℂ, ‖q‖ < 1 → Summable fun k : ℕ ↦ ‖F k q‖)
    (hG_sum : Summable f) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(cℤ n (∑' k : ℕ, f k) : ℂ) * q ^ n‖) ∧
      (∑' n : ℕ, (cℤ n (∑' k : ℕ, f k) : ℂ) * q ^ n) = ∑' k : ℕ, F k q := by
  let G : ℤ⟦X⟧ := ∑' k : ℕ, f k
  have hcoeff_G : ∀ n : ℕ, cℤ n G = ∑ k ∈ Finset.range (n + 1), cℤ n (f k) := fun n ↦ by
    have hs := (hG_sum.hasSum.map _ (WithPiTopology.continuous_coeff ℤ n)).tsum_eq.symm
    change cℤ n G = ∑' k : ℕ, cℤ n (f k) at hs
    rw [hs]
    exact tsum_eq_sum fun k hk ↦
      hf_dvd k n (by rw [Finset.mem_range] at hk; omega)
  have hG_nn : ∀ n : ℕ, 0 ≤ cℤ n G := fun n ↦ by
    rw [hcoeff_G n]; exact Finset.sum_nonneg fun k _ ↦ hf_nn k n
  have hnorm_G : ∀ n : ℕ,
      ‖(cℤ n G : ℂ) * q ^ n‖ = (cℤ n G : ℝ) * ‖q‖ ^ n := fun n ↦ by
    rw [norm_mul, norm_intCast_ℂ, Complex.norm_pow,
      abs_of_nonneg (by exact_mod_cast hG_nn n)]
  have hFq_real : ∀ k : ℕ, (∑' n : ℕ, (cℤ n (f k) : ℝ) * ‖q‖ ^ n) =
      ‖F k (‖q‖ : ℂ)‖ := fun k ↦ by
    have hq_norm : ‖(‖q‖ : ℂ)‖ < 1 := by simpa using hq
    have he := (hf_eval k (‖q‖ : ℂ) hq_norm).2
    have him : F k (‖q‖ : ℂ) = ((∑' n : ℕ, (cℤ n (f k) : ℝ) * ‖q‖ ^ n : ℝ) : ℂ) := by
      rw [← he]; simp [Complex.ofReal_tsum]
    rw [him, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun n ↦
      mul_nonneg (by exact_mod_cast hf_nn k n) (pow_nonneg (norm_nonneg q) n))]
  let M : ℕ → ℕ → ℂ := fun n k ↦ (cℤ n (f k) : ℂ) * q ^ n
  have hM_norm_sum : Summable fun p : ℕ × ℕ ↦ ‖M p.1 p.2‖ := by
    refine summable_of_sum_le (fun _ ↦ norm_nonneg _)
      (c := ∑' k : ℕ, ‖F k (‖q‖ : ℂ)‖) fun S ↦ ?_
    let N := S.sup Prod.fst + 1
    let K := S.sup Prod.snd + 1
    have hsub : S ⊆ Finset.range N ×ˢ Finset.range K := fun p hp ↦
      Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hp)),
         Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hp))⟩
    calc ∑ p ∈ S, ‖M p.1 p.2‖
        ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range K, ‖M p.1 p.2‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
      _ = ∑ k ∈ Finset.range K, ∑ n ∈ Finset.range N, (cℤ n (f k) : ℝ) * ‖q‖ ^ n := by
          rw [Finset.sum_product_right' (Finset.range N) (Finset.range K)
            fun n k ↦ ‖M n k‖]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
          dsimp only [M]
          rw [norm_mul, norm_intCast_ℂ, Complex.norm_pow,
            abs_of_nonneg (by exact_mod_cast hf_nn k n)]
      _ ≤ ∑ k ∈ Finset.range K, ‖F k (‖q‖ : ℂ)‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [← hFq_real k]
          have hsn : Summable fun n : ℕ ↦ (cℤ n (f k) : ℝ) * ‖q‖ ^ n := by
            have := (hf_eval k (‖q‖ : ℂ) (by simpa using hq)).1
            exact this.congr fun n ↦ by
              rw [norm_mul, norm_intCast_ℂ, Complex.norm_pow, Complex.norm_real,
                Real.norm_of_nonneg (norm_nonneg q),
                abs_of_nonneg (by exact_mod_cast hf_nn k n)]
          exact hsn.sum_le_tsum (Finset.range N) fun n _ ↦
            mul_nonneg (by exact_mod_cast hf_nn k n) (pow_nonneg (norm_nonneg q) n)
      _ ≤ ∑' k : ℕ, ‖F k (‖q‖ : ℂ)‖ :=
          (hF_sum (‖q‖ : ℂ) (by simpa using hq)).sum_le_tsum (Finset.range K) fun _ _ ↦
            norm_nonneg _
  have hM_sum : Summable (Function.uncurry M) := hM_norm_sum.of_norm
  have hG_real_sum : Summable fun n : ℕ ↦ (cℤ n G : ℝ) * ‖q‖ ^ n := by
    refine summable_of_sum_range_le (fun n ↦ mul_nonneg (by exact_mod_cast hG_nn n)
      (pow_nonneg (norm_nonneg q) n)) (c := ∑' k : ℕ, ‖F k (‖q‖ : ℂ)‖) fun N ↦ ?_
    calc ∑ n ∈ Finset.range N, (cℤ n G : ℝ) * ‖q‖ ^ n
        = ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), (cℤ n (f k) : ℝ) * ‖q‖ ^ n := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [hcoeff_G n, Int.cast_sum, Finset.sum_mul]
      _ = ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N, ‖M n k‖ := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hnN : n + 1 ≤ N := Finset.mem_range.mp hn
          rw [← Finset.sum_subset (Finset.range_mono hnN) fun k _ hk ↦ ?_]
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp only [M]; rw [norm_mul, norm_intCast_ℂ, Complex.norm_pow,
              abs_of_nonneg (by exact_mod_cast hf_nn k n)]
          · dsimp only [M]
            rw [hf_dvd k n (by rw [Finset.mem_range] at hk; omega), Int.cast_zero, zero_mul,
              norm_zero]
      _ = ∑ p ∈ Finset.range N ×ˢ Finset.range N, ‖M p.1 p.2‖ :=
          (Finset.sum_product' _ _ _).symm
      _ ≤ ∑' p : ℕ × ℕ, ‖M p.1 p.2‖ :=
          hM_norm_sum.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
      _ = ∑' k : ℕ, ∑' n : ℕ, ‖M n k‖ := by
          rw [hM_norm_sum.tsum_prod, ← (hM_norm_sum.congr fun _ ↦ rfl :
            Summable (Function.uncurry fun n k ↦ ‖M n k‖)).tsum_comm]
      _ = ∑' k : ℕ, ‖F k (‖q‖ : ℂ)‖ := by
          refine tsum_congr fun k ↦ ?_
          rw [← hFq_real k]
          refine tsum_congr fun n ↦ ?_
          dsimp only [M]; rw [norm_mul, norm_intCast_ℂ, Complex.norm_pow,
            abs_of_nonneg (by exact_mod_cast hf_nn k n)]
  refine ⟨hG_real_sum.congr fun n ↦ (hnorm_G n).symm, ?_⟩
  have hrow : (∑' n : ℕ, (cℤ n G : ℂ) * q ^ n) = ∑' n : ℕ, ∑' k : ℕ, M n k := by
    refine tsum_congr fun n ↦ ?_
    rw [hcoeff_G n, Int.cast_sum, Finset.sum_mul]
    exact (tsum_eq_sum fun k hk ↦ by
      exact show M n k = 0 by
        dsimp only [M]; rw [hf_dvd k n (by rw [Finset.mem_range] at hk; omega),
          Int.cast_zero, zero_mul]).symm
  rw [hrow, ← hM_sum.tsum_comm]
  exact tsum_congr fun k ↦ (hf_eval k q hq).2

/-- Absolute summability and analytic evaluation of `seriesS1` for $\lVert q \rVert < 1$:
$\sum_{n=0}^\infty s_1(n) q^n = S_1(q)$. -/
theorem eval_seriesS1 {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(s1 n : ℂ) * q ^ n‖) ∧
      (∑' n : ℕ, (s1 n : ℂ) * q ^ n) = analyticS1 q := by
  let f : ℕ → ℤ⟦X⟧ := fun k ↦ (∏' j : ℕ, (1 + (X : ℤ⟦X⟧) ^ (k + 1 + j))) ^ 2 * X ^ k
  let F : ℕ → ℂ → ℂ := fun k z ↦ TauCeti.qPochhammerInf (-z ^ (k + 1)) z ^ 2 * z ^ k
  have hf_nn : ∀ k n : ℕ, 0 ≤ cℤ n (f k) := fun k n ↦ by
    dsimp only [f]
    have hP_nn : ∀ m : ℕ, 0 ≤ cℤ m (∏' j : ℕ, (1 + (X : ℤ⟦X⟧) ^ (k + 1 + j))) := fun m ↦ by
      rw [coeff_tprod_one_add_X_pow_add k m m le_rfl]
      exact coeff_nonneg_prod (Finset.range m) (fun j ↦ 1 + (X : ℤ⟦X⟧) ^ (k + 1 + j))
        (fun j _ r ↦ by
          rw [cℤ_def, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
          split_ifs <;> norm_num) m
    by_cases hkn : k ≤ n
    · rw [cℤ_def, mul_comm, PowerSeries.coeff_X_pow_mul' _ k n,
        ite_eq_left_iff.mpr (fun h ↦ absurd hkn h), sq]
      exact coeff_nonneg_mul hP_nn hP_nn (n - k)
    · rw [cℤ_def, mul_comm, PowerSeries.coeff_X_pow_mul' _ k n,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hkn)]
  have hf_dvd : ∀ k n : ℕ, n < k → cℤ n (f k) = 0 := fun k n hnk ↦ by
    dsimp only [f]
    rw [cℤ_def, mul_comm, PowerSeries.coeff_X_pow_mul' _ k n,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  have hf_eval : ∀ (k : ℕ) (z : ℂ), ‖z‖ < 1 →
      Summable (fun n : ℕ ↦ ‖(cℤ n (f k) : ℂ) * z ^ n‖) ∧
        (∑' n : ℕ, (cℤ n (f k) : ℂ) * z ^ n) = F k z := fun k z hz ↦ by
    have hG := eval_tprod_one_add_X_pow_add k hz
    have hsq := eval_mul_of_summable_norm hG.1 hG.1
    rw [← sq] at hsq
    have hXk : Summable fun n : ℕ ↦ ‖(cℤ n ((X : ℤ⟦X⟧) ^ k) : ℂ) * z ^ n‖ :=
      (summable_of_ne_finset_zero (s := {k}) fun n hn ↦ by
        simp [cℤ_def, PowerSeries.coeff_X_pow, Finset.mem_singleton.not.mp hn]).congr fun _ ↦ rfl
    have hX_val : (∑' n : ℕ, (cℤ n ((X : ℤ⟦X⟧) ^ k) : ℂ) * z ^ n) = z ^ k := by
      rw [tsum_eq_single k fun n hn ↦ by
        rw [cℤ_def, PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
        simp]
      simp [cℤ_def, PowerSeries.coeff_X_pow]
    have hmul := eval_mul_of_summable_norm hsq.1 hXk
    refine ⟨hmul.1, ?_⟩
    dsimp only [F]
    rw [hmul.2, hsq.2, hG.2, hX_val]; ring
  have hsum_f : Summable f := by
    refine WithPiTopology.summable_of_tendsto_order_atTop_nhds_top ℤ ?_
    rw [ENat.tendsto_nhds_top_iff_natCast_lt]
    intro N; rw [Filter.eventually_atTop]; refine ⟨N + 1, fun k hk ↦ ?_⟩
    have hd : (X : ℤ⟦X⟧) ^ (N + 1) ∣ f k := by
      dsimp only [f]; exact dvd_mul_of_dvd_right (pow_dvd_pow (X : ℤ⟦X⟧) hk) _
    exact lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self N))
      (PowerSeries.nat_le_order_iff.mpr (PowerSeries.X_pow_dvd_iff.mp hd))
  have hev := eval_tsum_nonneg_of_X_pow hf_nn hf_dvd hf_eval
    (fun z hz ↦ summable_norm_analyticS1 hz) hsum_f hq
  have hS1_eq : (∑' k : ℕ, f k) = seriesS1 := rfl
  simp_rw [hS1_eq, cℤ_def, coeff_seriesS1_eq_s1] at hev
  exact ⟨hev.1, hev.2.trans (analyticS1_def q).symm⟩

/-- Absolute summability and analytic evaluation of `seriesTe` for $\lVert q \rVert < 1$:
$\sum_{n=0}^\infty t_e(n) q^n = T_e(q)$. -/
theorem eval_seriesTe {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(te n : ℂ) * q ^ n‖) ∧
      (∑' n : ℕ, (te n : ℂ) * q ^ n) = analyticTe q := by
  let num : ℕ → ℤ⟦X⟧ := fun m ↦ ∏ i ∈ Finset.range (2 * m), (1 + (X : ℤ⟦X⟧) ^ i)
  let den : ℕ → ℤ⟦X⟧ := fun m ↦
    invOfUnit (∏ i ∈ Finset.range m, (1 - (X : ℤ⟦X⟧) ^ (2 * (i + 1)))) 1
  let f : ℕ → ℤ⟦X⟧ := fun m ↦ num m * den m * X ^ (2 * m)
  let F : ℕ → ℂ → ℂ := fun m z ↦
    TauCeti.qPochhammer (-1) z (2 * m) / TauCeti.qPochhammer (z ^ 2) (z ^ 2) m * z ^ (2 * m)
  have hden_eq : ∀ m : ℕ,
      den m = ∏ i ∈ Finset.range m, invOfUnit (1 - (X : ℤ⟦X⟧) ^ (2 * (i + 1))) 1 := fun m ↦
    invOfUnit_prod_eq_prod_invOfUnit _ _ fun i _ ↦ by simp
  have hf_nn : ∀ m n : ℕ, 0 ≤ cℤ n (f m) := fun m n ↦ by
    have hnum_nn : ∀ r : ℕ, 0 ≤ cℤ r (num m) := fun r ↦
      coeff_nonneg_prod _ _ (fun i _ j ↦ by
        rw [cℤ_def, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
        split_ifs <;> norm_num) r
    have hden_nn : ∀ r : ℕ, 0 ≤ cℤ r (den m) := fun r ↦ by
      rw [hden_eq m]
      exact coeff_nonneg_prod _ _ (fun i _ j ↦ by
        rw [coeff_invOfUnit_one_sub_pow (by omega)]; split_ifs <;> norm_num) r
    have hX_nn : ∀ r : ℕ, 0 ≤ cℤ r ((X : ℤ⟦X⟧) ^ (2 * m)) := fun r ↦ by
      rw [cℤ_def, PowerSeries.coeff_X_pow]; split_ifs <;> norm_num
    exact coeff_nonneg_mul (coeff_nonneg_mul hnum_nn hden_nn) hX_nn n
  have hf_dvd : ∀ m n : ℕ, n < m → cℤ n (f m) = 0 := fun m n hnm ↦ by
    dsimp only [f]
    rw [cℤ_def, mul_comm _ ((X : ℤ⟦X⟧) ^ (2 * m)), PowerSeries.coeff_X_pow_mul',
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have hf_eval : ∀ (m : ℕ) (z : ℂ), ‖z‖ < 1 →
      Summable (fun n : ℕ ↦ ‖(cℤ n (f m) : ℂ) * z ^ n‖) ∧
        (∑' n : ℕ, (cℤ n (f m) : ℂ) * z ^ n) = F m z := fun m z hz ↦ by
    have hnum_eval := eval_prod_of_summable_norm (Finset.range (2 * m))
      (fun i ↦ 1 + (X : ℤ⟦X⟧) ^ i) (q := z) fun i _ ↦ by
        refine (summable_of_ne_finset_zero (s := {0, i}) fun n hn ↦ ?_).congr fun _ ↦ rfl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [cℤ_def, hn.1, hn.2]
    have hnum_val : (∑' n : ℕ, (cℤ n (num m) : ℂ) * z ^ n) =
        TauCeti.qPochhammer (-1) z (2 * m) := by
      dsimp only [num]; rw [hnum_eval.2, TauCeti.qPochhammer_def]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i = 0
      · subst hi; rw [tsum_eq_single 0 fun n hn ↦ by simp [cℤ_def, hn]]
        simp [cℤ_def]; norm_num
      · have hf0 : ∀ n : ℕ, n ∉ ({0, i} : Finset ℕ) →
            (cℤ n (1 + (X : ℤ⟦X⟧) ^ i) : ℂ) * z ^ n = 0 := fun n hn ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
          simp [cℤ_def, hn.1, hn.2]
        rw [tsum_eq_sum hf0, Finset.sum_pair (Ne.symm hi)]
        simp [cℤ_def, hi]
    have hden_eval := eval_prod_of_summable_norm (Finset.range m)
      (fun i ↦ invOfUnit (1 - (X : ℤ⟦X⟧) ^ (2 * (i + 1))) 1) (q := z)
      fun i _ ↦ (tsum_coeff_invOfUnit_one_sub_pow (by omega) hz).1
    have hden_val : (∑' n : ℕ, (cℤ n (den m) : ℂ) * z ^ n) =
        (TauCeti.qPochhammer (z ^ 2) (z ^ 2) m)⁻¹ := by
      rw [hden_eq m, hden_eval.2, TauCeti.qPochhammer_def, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [(tsum_coeff_invOfUnit_one_sub_pow (by omega) hz).2]
      congr 2; ring
    have hXk : Summable fun n : ℕ ↦ ‖(cℤ n ((X : ℤ⟦X⟧) ^ (2 * m)) : ℂ) * z ^ n‖ :=
      (summable_of_ne_finset_zero (s := {2 * m}) fun n hn ↦ by
        simp [cℤ_def, PowerSeries.coeff_X_pow, Finset.mem_singleton.not.mp hn]).congr fun _ ↦ rfl
    have hX_val : (∑' n : ℕ, (cℤ n ((X : ℤ⟦X⟧) ^ (2 * m)) : ℂ) * z ^ n) = z ^ (2 * m) := by
      rw [tsum_eq_single (2 * m) fun n hn ↦ by
        rw [cℤ_def, PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
        simp]
      simp [cℤ_def, PowerSeries.coeff_X_pow]
    have h1 := eval_mul_of_summable_norm hnum_eval.1 (hden_eq m ▸ hden_eval.1)
    have h2 := eval_mul_of_summable_norm h1.1 hXk
    refine ⟨h2.1, ?_⟩
    dsimp only [F]
    rw [h2.2, h1.2, hnum_val, hden_val, hX_val, div_eq_mul_inv]
  have hsum_f : Summable f := by
    refine WithPiTopology.summable_of_tendsto_order_atTop_nhds_top ℤ ?_
    rw [ENat.tendsto_nhds_top_iff_natCast_lt]
    intro N; rw [Filter.eventually_atTop]; refine ⟨N + 1, fun m hm ↦ ?_⟩
    have hd : (X : ℤ⟦X⟧) ^ (N + 1) ∣ f m := by
      dsimp only [f]; exact dvd_mul_of_dvd_right (pow_dvd_pow (X : ℤ⟦X⟧) (by omega)) _
    exact lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self N))
      (PowerSeries.nat_le_order_iff.mpr (PowerSeries.X_pow_dvd_iff.mp hd))
  have hev := eval_tsum_nonneg_of_X_pow hf_nn hf_dvd hf_eval
    (fun z hz ↦ summable_norm_analyticTe hz) hsum_f hq
  have hTe_eq : (∑' m : ℕ, f m) = seriesTe := rfl
  simp_rw [hTe_eq, cℤ_def, ← te_def] at hev
  exact ⟨hev.1, hev.2.trans (analyticTe_def q).symm⟩

/-- Absolute summability and analytic evaluation of `seriesTo` for $\lVert q \rVert < 1$:
$\sum_{n=0}^\infty t_o(n) q^n = T_o(q)$. -/
theorem eval_seriesTo {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(toCoeff n : ℂ) * q ^ n‖) ∧
      (∑' n : ℕ, (toCoeff n : ℂ) * q ^ n) = analyticTo q := by
  let num : ℕ → ℤ⟦X⟧ := fun m ↦ ∏ i ∈ Finset.range (2 * m), (1 + (X : ℤ⟦X⟧) ^ (i + 1))
  let den : ℕ → ℤ⟦X⟧ := fun m ↦
    invOfUnit (∏ i ∈ Finset.range (m + 1), (1 - (X : ℤ⟦X⟧) ^ (2 * i + 1))) 1
  let f : ℕ → ℤ⟦X⟧ := fun m ↦ num m * den m * X ^ (2 * m)
  let F : ℕ → ℂ → ℂ := fun m z ↦
    TauCeti.qPochhammer (-z) z (2 * m) / TauCeti.qPochhammer z (z ^ 2) (m + 1) * z ^ (2 * m)
  have hden_eq : ∀ m : ℕ,
      den m = ∏ i ∈ Finset.range (m + 1), invOfUnit (1 - (X : ℤ⟦X⟧) ^ (2 * i + 1)) 1 := fun m ↦
    invOfUnit_prod_eq_prod_invOfUnit _ _ fun i _ ↦ by simp
  have hf_nn : ∀ m n : ℕ, 0 ≤ cℤ n (f m) := fun m n ↦ by
    have hnum_nn : ∀ r : ℕ, 0 ≤ cℤ r (num m) := fun r ↦
      coeff_nonneg_prod _ _ (fun i _ j ↦ by
        rw [cℤ_def, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
        split_ifs <;> norm_num) r
    have hden_nn : ∀ r : ℕ, 0 ≤ cℤ r (den m) := fun r ↦ by
      rw [hden_eq m]
      exact coeff_nonneg_prod _ _ (fun i _ j ↦ by
        rw [coeff_invOfUnit_one_sub_pow (by omega)]; split_ifs <;> norm_num) r
    have hX_nn : ∀ r : ℕ, 0 ≤ cℤ r ((X : ℤ⟦X⟧) ^ (2 * m)) := fun r ↦ by
      rw [cℤ_def, PowerSeries.coeff_X_pow]; split_ifs <;> norm_num
    exact coeff_nonneg_mul (coeff_nonneg_mul hnum_nn hden_nn) hX_nn n
  have hf_dvd : ∀ m n : ℕ, n < m → cℤ n (f m) = 0 := fun m n hnm ↦ by
    dsimp only [f]
    rw [cℤ_def, mul_comm _ ((X : ℤ⟦X⟧) ^ (2 * m)), PowerSeries.coeff_X_pow_mul',
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have hf_eval : ∀ (m : ℕ) (z : ℂ), ‖z‖ < 1 →
      Summable (fun n : ℕ ↦ ‖(cℤ n (f m) : ℂ) * z ^ n‖) ∧
        (∑' n : ℕ, (cℤ n (f m) : ℂ) * z ^ n) = F m z := fun m z hz ↦ by
    have hnum_eval := eval_prod_of_summable_norm (Finset.range (2 * m))
      (fun i ↦ 1 + (X : ℤ⟦X⟧) ^ (i + 1)) (q := z) fun i _ ↦ by
        refine (summable_of_ne_finset_zero (s := {0, i + 1}) fun n hn ↦ ?_).congr fun _ ↦ rfl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [cℤ_def, hn.1, hn.2]
    have hnum_val : (∑' n : ℕ, (cℤ n (num m) : ℂ) * z ^ n) =
        TauCeti.qPochhammer (-z) z (2 * m) := by
      dsimp only [num]; rw [hnum_eval.2, TauCeti.qPochhammer_def]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hf0 : ∀ n : ℕ, n ∉ ({0, i + 1} : Finset ℕ) →
          (cℤ n (1 + (X : ℤ⟦X⟧) ^ (i + 1)) : ℂ) * z ^ n = 0 := fun n hn ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [cℤ_def, hn.1, hn.2]
      rw [tsum_eq_sum hf0, Finset.sum_pair (by omega : (0 : ℕ) ≠ i + 1)]
      simp [cℤ_def, pow_succ']
    have hden_eval := eval_prod_of_summable_norm (Finset.range (m + 1))
      (fun i ↦ invOfUnit (1 - (X : ℤ⟦X⟧) ^ (2 * i + 1)) 1) (q := z)
      fun i _ ↦ (tsum_coeff_invOfUnit_one_sub_pow (by omega) hz).1
    have hden_val : (∑' n : ℕ, (cℤ n (den m) : ℂ) * z ^ n) =
        (TauCeti.qPochhammer z (z ^ 2) (m + 1))⁻¹ := by
      rw [hden_eq m, hden_eval.2, TauCeti.qPochhammer_def, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [(tsum_coeff_invOfUnit_one_sub_pow (by omega) hz).2]
      congr 2; ring
    have hXk : Summable fun n : ℕ ↦ ‖(cℤ n ((X : ℤ⟦X⟧) ^ (2 * m)) : ℂ) * z ^ n‖ :=
      (summable_of_ne_finset_zero (s := {2 * m}) fun n hn ↦ by
        simp [cℤ_def, PowerSeries.coeff_X_pow, Finset.mem_singleton.not.mp hn]).congr fun _ ↦ rfl
    have hX_val : (∑' n : ℕ, (cℤ n ((X : ℤ⟦X⟧) ^ (2 * m)) : ℂ) * z ^ n) = z ^ (2 * m) := by
      rw [tsum_eq_single (2 * m) fun n hn ↦ by
        rw [cℤ_def, PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
        simp]
      simp [cℤ_def, PowerSeries.coeff_X_pow]
    have h1 := eval_mul_of_summable_norm hnum_eval.1 (hden_eq m ▸ hden_eval.1)
    have h2 := eval_mul_of_summable_norm h1.1 hXk
    refine ⟨h2.1, ?_⟩
    dsimp only [F]
    rw [h2.2, h1.2, hnum_val, hden_val, hX_val, div_eq_mul_inv]
  have hsum_f : Summable f := by
    refine WithPiTopology.summable_of_tendsto_order_atTop_nhds_top ℤ ?_
    rw [ENat.tendsto_nhds_top_iff_natCast_lt]
    intro N; rw [Filter.eventually_atTop]; refine ⟨N + 1, fun m hm ↦ ?_⟩
    have hd : (X : ℤ⟦X⟧) ^ (N + 1) ∣ f m := by
      dsimp only [f]; exact dvd_mul_of_dvd_right (pow_dvd_pow (X : ℤ⟦X⟧) (by omega)) _
    exact lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self N))
      (PowerSeries.nat_le_order_iff.mpr (PowerSeries.X_pow_dvd_iff.mp hd))
  have hev := eval_tsum_nonneg_of_X_pow hf_nn hf_dvd hf_eval
    (fun z hz ↦ summable_norm_analyticTo hz) hsum_f hq
  have hTo_eq : (∑' m : ℕ, f m) = seriesTo := rfl
  simp_rw [hTo_eq, cℤ_def, ← toCoeff_def] at hev
  exact ⟨hev.1, hev.2.trans (analyticTo_def q).symm⟩

private lemma norm_sub_ite_one_le (a b n : ℕ) (_hab : a ≠ b) :
    ‖(((if a = n then (1 : ℤ) else 0) - (if b = n then (1 : ℤ) else 0) : ℤ) : ℂ)‖ ≤
      (if n = a then (1 : ℝ) else 0) + (if n = b then 1 else 0) := by
  split_ifs <;> norm_num <;> omega

private lemma mul_add_ite_pow (a b n : ℕ) (r : ℝ) (hab : a ≠ b) :
    ((if n = a then (1 : ℝ) else 0) + (if n = b then 1 else 0)) * r ^ n =
      (if n = a then r ^ a else 0) + (if n = b then r ^ b else 0) := by
  by_cases h1 : n = a <;> by_cases h2 : n = b
  · exfalso; exact hab (h1.symm.trans h2)
  · simp [h1, hab]
  · simp [h2, hab.symm]
  · simp [h1, h2]

/-- Absolute summability and analytic evaluation of `seriesP` for $\lVert q \rVert < 1$:
$\sum_{n=0}^\infty ([X^n] P) q^n = P(q)$. -/
theorem eval_seriesP {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖((PowerSeries.coeff (R := ℤ) n seriesP : ℤ) : ℂ) * q ^ n‖) ∧
      (∑' n : ℕ, ((PowerSeries.coeff (R := ℤ) n seriesP : ℤ) : ℂ) * q ^ n) = analyticP q := by
  change Summable (fun n : ℕ ↦ ‖(cℤ n seriesP : ℂ) * q ^ n‖) ∧
    (∑' n : ℕ, (cℤ n seriesP : ℂ) * q ^ n) = analyticP q
  let term : ℕ → ℤ⟦X⟧ := fun k ↦ (X : ℤ⟦X⟧) ^ (k * (3 * k + 1) / 2) * (1 - X ^ (2 * k + 1))
  have hsum_P : Summable term := by
    refine WithPiTopology.summable_of_tendsto_order_atTop_nhds_top ℤ ?_
    rw [ENat.tendsto_nhds_top_iff_natCast_lt]
    intro N; rw [Filter.eventually_atTop]; refine ⟨N + 1, fun k hk ↦ ?_⟩
    have hle : N + 1 ≤ k * (3 * k + 1) / 2 := by
      have h2 := two_mul_pentagonal_nat k
      rcases k with _ | k'
      · omega
      · nlinarith
    have hd : (X : ℤ⟦X⟧) ^ (N + 1) ∣ term k :=
      dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) hle) _
    exact lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self N))
      (PowerSeries.nat_le_order_iff.mpr (PowerSeries.X_pow_dvd_iff.mp hd))
  have hcoeff_P : ∀ n : ℕ, cℤ n seriesP = ∑ k ∈ Finset.range (n + 1), cℤ n (term k) := fun n ↦ by
    have hs := (hsum_P.hasSum.map _ (WithPiTopology.continuous_coeff ℤ n)).tsum_eq.symm
    change cℤ n seriesP = ∑' k : ℕ, cℤ n (term k) at hs
    rw [hs]
    refine tsum_eq_sum fun k hk ↦ ?_
    have hnk : n + 1 ≤ k := by rw [Finset.mem_range] at hk; omega
    have hlt : n < k * (3 * k + 1) / 2 := by
      have h2 := two_mul_pentagonal_nat k
      rcases k with _ | k'
      · omega
      · nlinarith
    dsimp only [term]
    rw [cℤ_def, PowerSeries.coeff_X_pow_mul' _ (k * (3 * k + 1) / 2) n,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have hterm_coeff : ∀ k n : ℕ, cℤ n (term k) =
      (if k * (3 * k + 1) / 2 = n then (1 : ℤ) else 0) -
        (if k * (3 * k + 1) / 2 + (2 * k + 1) = n then 1 else 0) := fun k n ↦ by
    dsimp only [term]
    rw [cℤ_def, mul_sub, mul_one, ← pow_add, map_sub, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_X_pow]
    simp only [eq_comm]
  let M : ℕ → ℕ → ℂ := fun n k ↦ (cℤ n (term k) : ℂ) * q ^ n
  have hM_norm_sum : Summable fun p : ℕ × ℕ ↦ ‖M p.1 p.2‖ := by
    refine summable_of_sum_le (fun _ ↦ norm_nonneg _)
      (c := 2 * ∑' k : ℕ, ‖q‖ ^ k) fun S ↦ ?_
    let N := S.sup Prod.fst + 1
    let K := S.sup Prod.snd + 1
    have hsub : S ⊆ Finset.range N ×ˢ Finset.range K := fun p hp ↦
      Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hp)),
         Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hp))⟩
    calc ∑ p ∈ S, ‖M p.1 p.2‖
        ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range K, ‖M p.1 p.2‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
      _ = ∑ k ∈ Finset.range K, ∑ n ∈ Finset.range N, ‖M n k‖ :=
          Finset.sum_product_right' (Finset.range N) (Finset.range K) fun n k ↦ ‖M n k‖
      _ ≤ ∑ k ∈ Finset.range K, (2 * ‖q‖ ^ k) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          let a := k * (3 * k + 1) / 2
          let b := a + (2 * k + 1)
          have hab : a ≠ b := by dsimp only [a, b]; omega
          have hfin : ∑ n ∈ Finset.range N, ‖M n k‖ ≤
              (if a ∈ Finset.range N then ‖q‖ ^ a else 0) +
                (if b ∈ Finset.range N then ‖q‖ ^ b else 0) := by
            have hle_n : ∀ n : ℕ, ‖M n k‖ ≤
                (if n = a then ‖q‖ ^ a else 0) + (if n = b then ‖q‖ ^ b else 0) := fun n ↦ by
              dsimp only [M]; rw [hterm_coeff k n, norm_mul, Complex.norm_pow]
              have hle_abs := norm_sub_ite_one_le (k * (3 * k + 1) / 2)
                (k * (3 * k + 1) / 2 + (2 * k + 1)) n hab
              have hmul_le := mul_le_mul_of_nonneg_right hle_abs (pow_nonneg (norm_nonneg q) n)
              exact hmul_le.trans_eq (mul_add_ite_pow a b n ‖q‖ hab)
            calc ∑ n ∈ Finset.range N, ‖M n k‖
                ≤ ∑ n ∈ Finset.range N,
                    ((if n = a then ‖q‖ ^ a else 0) + (if n = b then ‖q‖ ^ b else 0)) :=
                  Finset.sum_le_sum fun n _ ↦ hle_n n
              _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
          have hka : k ≤ a := by
            have h2 := two_mul_pentagonal_nat k; dsimp only [a] at h2 ⊢
            rcases k with _ | _ <;> [simp; nlinarith]
          have h1 : (if a ∈ Finset.range N then ‖q‖ ^ a else 0) ≤ ‖q‖ ^ k := by
            split_ifs
            · exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hka
            · positivity
          have h2 : (if b ∈ Finset.range N then ‖q‖ ^ b else 0) ≤ ‖q‖ ^ k := by
            split_ifs
            · exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
            · positivity
          linarith
      _ = 2 * ∑ k ∈ Finset.range K, ‖q‖ ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑' k : ℕ, ‖q‖ ^ k := by
          gcongr
          exact (summable_geometric_of_lt_one (norm_nonneg q) hq).sum_le_tsum (Finset.range K)
            fun _ _ ↦ by positivity
  have hM_sum : Summable (Function.uncurry M) := hM_norm_sum.of_norm
  have hsum_P_norm : Summable fun n : ℕ ↦ ‖(cℤ n seriesP : ℂ) * q ^ n‖ := by
    refine summable_of_sum_range_le (fun _ ↦ norm_nonneg _)
      (c := ∑' p : ℕ × ℕ, ‖M p.1 p.2‖) fun N ↦ ?_
    calc ∑ n ∈ Finset.range N, ‖(cℤ n seriesP : ℂ) * q ^ n‖
        ≤ ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), ‖M n k‖ := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [hcoeff_P n, Int.cast_sum, Finset.sum_mul]
          exact norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N, ‖M n k‖ := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hnN : n + 1 ≤ N := Finset.mem_range.mp hn
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnN) fun _ _ _ ↦
            norm_nonneg _
      _ = ∑ p ∈ Finset.range N ×ˢ Finset.range N, ‖M p.1 p.2‖ :=
          (Finset.sum_product' _ _ _).symm
      _ ≤ ∑' p : ℕ × ℕ, ‖M p.1 p.2‖ :=
          hM_norm_sum.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
  refine ⟨hsum_P_norm, ?_⟩
  have hrow : (∑' n : ℕ, (cℤ n seriesP : ℂ) * q ^ n) = ∑' n : ℕ, ∑' k : ℕ, M n k := by
    refine tsum_congr fun n ↦ ?_
    rw [hcoeff_P n, Int.cast_sum, Finset.sum_mul]
    exact (tsum_eq_sum fun k hk ↦ by
      have hlt : n < k * (3 * k + 1) / 2 := by
        have h2 := two_mul_pentagonal_nat k; rw [Finset.mem_range] at hk
        rcases k with _ | _ <;> [omega; nlinarith]
      dsimp only [M, term]
      rw [cℤ_def, PowerSeries.coeff_X_pow_mul' _ (k * (3 * k + 1) / 2) n,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), Int.cast_zero, zero_mul]).symm
  rw [hrow, ← hM_sum.tsum_comm, analyticP_def]
  refine tsum_congr fun k ↦ ?_
  let a := k * (3 * k + 1) / 2
  let b := a + (2 * k + 1)
  have hf0 : ∀ n : ℕ, n ∉ ({a, b} : Finset ℕ) → M n k = 0 := fun n hn ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    dsimp only [M]; rw [hterm_coeff k n, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hn.1,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hn.2]; simp
  rw [tsum_eq_sum hf0, Finset.sum_pair (by omega : a ≠ b)]
  dsimp only [M]
  rw [hterm_coeff k a, hterm_coeff k b]
  dsimp only [a, b]
  have hne1 : k * (3 * k + 1) / 2 ≠ k * (3 * k + 1) / 2 + (2 * k + 1) := by omega
  have hne2 : k * (3 * k + 1) / 2 + (2 * k + 1) ≠ k * (3 * k + 1) / 2 := by omega
  simp only [↓reduceIte, hne1, hne2]
  norm_num
  rw [pow_add]; ring

/-- Absolute summability and analytic evaluation of `altTriSeries` for $\lVert q \rVert < 1$:
$\sum_{n=0}^\infty \mu(n) q^n = \sum_{n=0}^\infty (-1)^n q^{n(n+1)/2}$. -/
theorem eval_altTriSeries {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(mu n : ℂ) * q ^ n‖) ∧
      (∑' n : ℕ, (mu n : ℂ) * q ^ n) = analyticAltTri q := by
  have hbd : ∀ n : ℕ, ‖(mu n : ℂ) * q ^ n‖ ≤ ‖q‖ ^ n := fun n ↦ by
    rw [norm_mul, norm_intCast_ℂ, Complex.norm_pow]
    have hmu : |mu n| ≤ 1 := by
      rw [mu_def]; dsimp only; split_ifs <;> simp [abs_pow]
    calc (|mu n| : ℝ) * ‖q‖ ^ n ≤ 1 * ‖q‖ ^ n :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hmu) (by positivity)
      _ = ‖q‖ ^ n := one_mul _
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
    (summable_geometric_of_lt_one (norm_nonneg q) hq), ?_⟩
  have hinj : Function.Injective fun m : ℕ ↦ m * (m + 1) / 2 := fun a b h ↦ by
    have h1 := two_mul_tri_fi a; have h2 := two_mul_tri_fi b
    have hmul : a * (a + 1) = b * (b + 1) := by
      calc a * (a + 1) = 2 * (a * (a + 1) / 2) := h1.symm
        _ = 2 * (b * (b + 1) / 2) := congrArg (2 * ·) h
        _ = b * (b + 1) := h2
    rcases lt_trichotomy a b with hab | rfl | hab
    · exfalso; nlinarith
    · rfl
    · exfalso; nlinarith
  have h0 : ∀ n : ℕ, n ∉ Set.range (fun m : ℕ ↦ m * (m + 1) / 2) → (mu n : ℂ) * q ^ n = 0 :=
    fun n hn ↦ by rw [mu_eq_zero fun m hm ↦ hn ⟨m, hm.symm⟩, Int.cast_zero, zero_mul]
  rw [← hinj.tsum_eq (Function.support_subset_iff'.mpr h0), analyticAltTri_def]
  refine tsum_congr fun m ↦ ?_
  rw [mu_tri, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- Absolute summability and analytic evaluation of `PowerSeries.pentagonalSeries ℤ` for
$\lVert q \rVert < 1$: Euler's pentagonal number theorem
$\sum_{n=0}^\infty ([X^n] (X; X)_\infty) q^n = (q; q)_\infty$. -/
theorem eval_pentagonalSeries {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖((PowerSeries.coeff (R := ℤ) n (pentagonalSeries ℤ) : ℤ) : ℂ) *
      q ^ n‖) ∧
      (∑' n : ℕ, ((PowerSeries.coeff (R := ℤ) n (pentagonalSeries ℤ) : ℤ) : ℂ) * q ^ n) =
        TauCeti.qPochhammerInf q q := by
  change Summable (fun n : ℕ ↦ ‖(cℤ n (pentagonalSeries ℤ) : ℂ) * q ^ n‖) ∧
    (∑' n : ℕ, (cℤ n (pentagonalSeries ℤ) : ℂ) * q ^ n) = TauCeti.qPochhammerInf q q
  have hbd : ∀ n : ℕ, ‖(cℤ n (pentagonalSeries ℤ) : ℂ) * q ^ n‖ ≤ ‖q‖ ^ n := fun n ↦ by
    rw [norm_mul, norm_intCast_ℂ, Complex.norm_pow]
    have hcp : |cℤ n (pentagonalSeries ℤ)| ≤ 1 := by
      rw [cℤ_def]
      by_cases hn : n ∈ Set.range pentagonal
      · obtain ⟨k, rfl⟩ := hn
        rw [coeff_pentagonalSeries_pentagonal]; norm_num
      · rw [coeff_pentagonalSeries_eq_zero ℤ hn]; norm_num
    calc (|cℤ n (pentagonalSeries ℤ)| : ℝ) * ‖q‖ ^ n ≤ 1 * ‖q‖ ^ n :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcp) (by positivity)
      _ = ‖q‖ ^ n := one_mul _
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
    (summable_geometric_of_lt_one (norm_nonneg q) hq), ?_⟩
  have h0 : ∀ n : ℕ, n ∉ Set.range pentagonal →
      (cℤ n (pentagonalSeries ℤ) : ℂ) * q ^ n = 0 := fun n hn ↦ by
    rw [cℤ_def, coeff_pentagonalSeries_eq_zero ℤ hn, Int.cast_zero, zero_mul]
  rw [← pentagonal_injective.tsum_eq (Function.support_subset_iff'.mpr h0)]
  have hcast : ∀ k : ℤ, ((cℤ (pentagonal k) (pentagonalSeries ℤ) : ℤ) : ℂ) = (-1 : ℂ) ^ k :=
    fun k ↦ by
      rw [cℤ_def, coeff_pentagonalSeries_pentagonal]
      rcases Int.even_or_odd k with hk | hk
      · rw [Int.negOnePow_even k hk, hk.neg_one_zpow]; simp
      · rw [Int.negOnePow_odd k hk, hk.neg_one_zpow]; simp
  simp_rw [hcast]
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single (0 : ℤ)]
    · simp [pentagonal_def]
    · intro k hk
      have hpos : 0 < pentagonal k := by
        rw [pentagonal_def]
        have h2 : 2 ≤ k * (3 * k - 1) := by rcases lt_or_gt_of_ne hk with h | h <;> nlinarith
        omega
      simp [hpos.ne']
  · have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
    have hnq : (-q : ℂ) ≠ 0 := neg_ne_zero.mpr hq0
    have hjtp := QCalculus.tsum_jacobi_triple_product_pos hq3 hnq
    have hdiv : -(q ^ 3) / (-q) = q ^ 2 := by field_simp [hq0]
    rw [hdiv, neg_neg] at hjtp
    have hcube := QCalculus.qPochhammerInf_eq_mul_cube q hq
    rw [show q * q ^ 2 = q ^ 3 by ring, ← sq] at hcube
    have hL : (∑' k : ℤ, (-1 : ℂ) ^ k * q ^ pentagonal k) =
        ∑' k : ℤ, (q ^ 3) ^ (k * (k - 1) / 2) * (-q) ^ k := by
      refine tsum_congr fun k ↦ ?_
      have hev1 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
        obtain ⟨t, ht⟩ := (Int.even_mul_pred_self k).two_dvd; omega
      have h2p : 2 * (pentagonal k : ℤ) = k * (3 * k - 1) := by
        have hnn : 0 ≤ k * (3 * k - 1) := by
          rcases le_or_gt 0 k with hk | hk
          · rcases eq_or_lt_of_le hk with rfl | h1
            · simp
            · nlinarith
          · nlinarith
        have hev2 : Even (k * (3 * k - 1)) := by
          rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨m * (3 * (m + m) - 1), by ring⟩
          · exact ⟨(2 * m + 1) * (3 * m + 1), by ring⟩
        obtain ⟨t, ht⟩ := hev2.two_dvd
        rw [pentagonal_def]
        have hnat : (k * (3 * k - 1) / 2).natAbs = t.natAbs := by congr 1; omega
        omega
      have hexp : (3 : ℤ) * (k * (k - 1) / 2) + k = (pentagonal k : ℤ) := by
        have hring : 3 * (k * (k - 1)) + 2 * k = k * (3 * k - 1) := by ring
        linarith [hev1, h2p, hring]
      have hsign : (-q : ℂ) ^ k = (-1 : ℂ) ^ k * q ^ k := by
        rw [show (-q : ℂ) = (-1 : ℂ) * q by ring, mul_zpow]
      rw [← zpow_natCast q 3, ← zpow_mul, hsign, mul_left_comm, ← zpow_add₀ hq0,
        show (↑(3 : ℕ) : ℤ) * (k * (k - 1) / 2) + k = (pentagonal k : ℤ) from hexp,
        zpow_natCast, mul_comm]
    rw [hL, hjtp, hcube]; ring

private lemma eval_sq_of_summable_norm {f : ℤ⟦X⟧} {q : ℂ}
    (hf : Summable fun n : ℕ ↦ ‖(cℤ n f : ℂ) * q ^ n‖) :
    Summable (fun n : ℕ ↦ ‖(cℤ n (f ^ 2) : ℂ) * q ^ n‖) ∧
      (∑' n : ℕ, (cℤ n (f ^ 2) : ℂ) * q ^ n) = (∑' n : ℕ, (cℤ n f : ℂ) * q ^ n) ^ 2 := by
  have hm := eval_mul_of_summable_norm hf hf
  rw [sq]
  exact ⟨hm.1, hm.2.trans (sq _).symm⟩

private lemma eval_seriesTe_cℤ {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(cℤ n seriesTe : ℂ) * q ^ n‖) ∧
      (∑' n : ℕ, (cℤ n seriesTe : ℂ) * q ^ n) = analyticTe q := by
  have h : ∀ n : ℕ, cℤ n seriesTe = te n := fun n ↦ (te_def n).symm
  exact ⟨(eval_seriesTe hq).1.congr fun n ↦ by rw [h n],
    (tsum_congr fun n ↦ by rw [h n]).trans (eval_seriesTe hq).2⟩

private lemma eval_seriesTo_cℤ {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(cℤ n seriesTo : ℂ) * q ^ n‖) ∧
      (∑' n : ℕ, (cℤ n seriesTo : ℂ) * q ^ n) = analyticTo q := by
  have h : ∀ n : ℕ, cℤ n seriesTo = toCoeff n := fun n ↦ (toCoeff_def n).symm
  exact ⟨(eval_seriesTo hq).1.congr fun n ↦ by rw [h n],
    (tsum_congr fun n ↦ by rw [h n]).trans (eval_seriesTo hq).2⟩

private lemma eval_seriesS1_cℤ {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(cℤ n seriesS1 : ℂ) * q ^ n‖) ∧
      (∑' n : ℕ, (cℤ n seriesS1 : ℂ) * q ^ n) = analyticS1 q := by
  have h : ∀ n : ℕ, cℤ n seriesS1 = (s1 n : ℤ) := fun n ↦ coeff_seriesS1_eq_s1 n
  exact ⟨(eval_seriesS1 hq).1.congr fun n ↦ by rw [h n, Int.cast_natCast],
    (tsum_congr fun n ↦ by rw [h n, Int.cast_natCast]).trans (eval_seriesS1 hq).2⟩

private lemma eval_altTriSeries_cℤ {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(cℤ n altTriSeries : ℂ) * q ^ n‖) ∧
      (∑' n : ℕ, (cℤ n altTriSeries : ℂ) * q ^ n) = analyticAltTri q := by
  have h : ∀ n : ℕ, cℤ n altTriSeries = mu n := fun n ↦ coeff_altTriSeries n
  exact ⟨(eval_altTriSeries hq).1.congr fun n ↦ by rw [h n],
    (tsum_congr fun n ↦ by rw [h n]).trans (eval_altTriSeries hq).2⟩

private noncomputable def seriesP2 : ℤ⟦X⟧ :=
  expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)

private lemma eval_seriesP2 {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(cℤ n seriesP2 : ℂ) * q ^ n‖) ∧
      (∑' n : ℕ, (cℤ n seriesP2 : ℂ) * q ^ n) = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have he2 : Summable (fun n : ℕ ↦ ‖(cℤ n (pentagonalSeries ℤ) : ℂ) * (q ^ 2) ^ n‖) ∧
      (∑' n : ℕ, (cℤ n (pentagonalSeries ℤ) : ℂ) * (q ^ 2) ^ n) =
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) :=
    eval_pentagonalSeries hq2
  have hcoeff_even : ∀ m : ℕ, cℤ (2 * m) seriesP2 = cℤ m (pentagonalSeries ℤ) := fun m ↦ by
    rw [cℤ_def, cℤ_def]; exact PowerSeries.coeff_expand_mul 2 (NeZero.ne 2) _ m
  have hcoeff_odd : ∀ m : ℕ, cℤ (2 * m + 1) seriesP2 = 0 := fun m ↦ by
    rw [cℤ_def]; dsimp only [seriesP2]
    exact PowerSeries.coeff_expand_of_not_dvd (R := ℤ) (p := 2) (hp := NeZero.ne 2)
      (φ := pentagonalSeries ℤ) (by omega)
  have hsum_split : Summable fun n : ℕ ↦ ‖(cℤ n seriesP2 : ℂ) * q ^ n‖ := by
    have heven : Summable fun m : ℕ ↦ ‖(cℤ (2 * m) seriesP2 : ℂ) * q ^ (2 * m)‖ :=
      he2.1.congr fun m ↦ by rw [hcoeff_even m, pow_mul]
    have hodd : Summable fun m : ℕ ↦ ‖(cℤ (2 * m + 1) seriesP2 : ℂ) * q ^ (2 * m + 1)‖ :=
      (summable_zero : Summable fun _ : ℕ ↦ (0 : ℝ)).congr fun m ↦ by
        rw [hcoeff_odd m, Int.cast_zero, zero_mul, norm_zero]
    exact summable_of_even_and_odd (fun _ ↦ norm_nonneg _) heven hodd
  refine ⟨hsum_split, ?_⟩
  have heven_c : Summable fun m : ℕ ↦ (cℤ (2 * m) seriesP2 : ℂ) * q ^ (2 * m) :=
    (he2.1.of_norm).congr fun m ↦ by rw [hcoeff_even m, pow_mul]
  have hodd_c : Summable fun m : ℕ ↦ (cℤ (2 * m + 1) seriesP2 : ℂ) * q ^ (2 * m + 1) :=
    (summable_zero : Summable fun _ : ℕ ↦ (0 : ℂ)).congr fun m ↦ by
      rw [hcoeff_odd m, Int.cast_zero, zero_mul]
  have hsplit := tsum_even_add_odd (f := fun n : ℕ ↦ (cℤ n seriesP2 : ℂ) * q ^ n) heven_c hodd_c
  rw [← hsplit]
  have hev_s : (∑' m : ℕ, (cℤ (2 * m) seriesP2 : ℂ) * q ^ (2 * m)) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
    rw [← he2.2]
    exact tsum_congr fun m ↦ by rw [hcoeff_even m, pow_mul]
  have hodd_s : (∑' m : ℕ, (cℤ (2 * m + 1) seriesP2 : ℂ) * q ^ (2 * m + 1)) = 0 := by
    simp_rw [hcoeff_odd, Int.cast_zero, zero_mul, tsum_zero]
  rw [hev_s, hodd_s, add_zero]

private lemma eval_pentagonalSeries_cℤ {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(cℤ n (pentagonalSeries ℤ) : ℂ) * q ^ n‖) ∧
      (∑' n : ℕ, (cℤ n (pentagonalSeries ℤ) : ℂ) * q ^ n) = TauCeti.qPochhammerInf q q :=
  eval_pentagonalSeries hq

private lemma eval_seriesP_cℤ {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(cℤ n seriesP : ℂ) * q ^ n‖) ∧
      (∑' n : ℕ, (cℤ n seriesP : ℂ) * q ^ n) = analyticP q :=
  eval_seriesP hq

/-- Formal version of Rogers's false theta identity in `ℤ⟦X⟧`:
$(X; X)_\infty T_e(X) = P(X)$. -/
theorem pentagonalSeries_mul_seriesTe_eq_seriesP :
    pentagonalSeries ℤ * seriesTe = seriesP := by
  refine eq_of_tsum_pow_eq
    (fun q hq ↦ (eval_mul_of_summable_norm (eval_pentagonalSeries_cℤ hq).1
      (eval_seriesTe_cℤ hq).1).1)
    (fun q hq ↦ (eval_seriesP_cℤ hq).1) fun q hq ↦ ?_
  rw [(eval_mul_of_summable_norm (eval_pentagonalSeries_cℤ hq).1 (eval_seriesTe_cℤ hq).1).2,
    (eval_pentagonalSeries_cℤ hq).2, (eval_seriesTe_cℤ hq).2, (eval_seriesP_cℤ hq).2]
  exact analyticTe_eq_div_pentagonal hq

/-- Formal power series identity $S_1(X) = \sum_{n=0}^\infty (-1)^n X^{n(n+1)/2} + 4 X T_o(X)$
in `ℤ⟦X⟧`. -/
theorem seriesS1_eq_altTri_add_four_mul_X_mul_seriesTo :
    seriesS1 = altTriSeries + (4 : ℤ⟦X⟧) * X * seriesTo := by
  have h4X_c : ∀ n : ℕ, cℤ n ((4 : ℤ⟦X⟧) * X) = if n = 1 then 4 else 0 := fun n ↦ by
    rw [cℤ_def, show (4 : ℤ⟦X⟧) * X = C 4 * X by simp, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X]
    split_ifs <;> simp
  have heval_rhs : ∀ q : ℂ, ‖q‖ < 1 →
      Summable (fun n : ℕ ↦ ‖(cℤ n (altTriSeries + (4 : ℤ⟦X⟧) * X * seriesTo) : ℂ) * q ^ n‖) ∧
        (∑' n : ℕ, (cℤ n (altTriSeries + (4 : ℤ⟦X⟧) * X * seriesTo) : ℂ) * q ^ n) =
          analyticAltTri q + 4 * q * analyticTo q := fun q hq ↦ by
    have h4X : Summable fun n : ℕ ↦ ‖(cℤ n ((4 : ℤ⟦X⟧) * X) : ℂ) * q ^ n‖ :=
      (summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
        rw [h4X_c n, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_singleton.not.mp hn)]
        simp).congr fun _ ↦ rfl
    have h4X_val : (∑' n : ℕ, (cℤ n ((4 : ℤ⟦X⟧) * X) : ℂ) * q ^ n) = 4 * q := by
      rw [tsum_eq_single 1 fun n hn ↦ by
        rw [h4X_c n, ite_eq_right_iff.mpr fun h ↦ absurd h hn]; simp]
      rw [h4X_c 1]; simp
    have hmul := eval_mul_of_summable_norm h4X (eval_seriesTo_cℤ hq).1
    have hadd_norm : Summable fun n : ℕ ↦
        ‖(cℤ n (altTriSeries + (4 : ℤ⟦X⟧) * X * seriesTo) : ℂ) * q ^ n‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((eval_altTriSeries_cℤ hq).1.add hmul.1)
      rw [cℤ_def, map_add, Int.cast_add, add_mul]
      exact (norm_add_le _ _).trans le_rfl
    refine ⟨hadd_norm, ?_⟩
    have hsum : (∑' n : ℕ, (cℤ n (altTriSeries + (4 : ℤ⟦X⟧) * X * seriesTo) : ℂ) * q ^ n) =
        (∑' n : ℕ, (cℤ n altTriSeries : ℂ) * q ^ n) +
          ∑' n : ℕ, (cℤ n ((4 : ℤ⟦X⟧) * X * seriesTo) : ℂ) * q ^ n := by
      rw [← (eval_altTriSeries_cℤ hq).1.of_norm.tsum_add hmul.1.of_norm]
      refine tsum_congr fun n ↦ ?_
      rw [cℤ_def, map_add, Int.cast_add, add_mul]; rfl
    rw [hsum, (eval_altTriSeries_cℤ hq).2, hmul.2, h4X_val, (eval_seriesTo_cℤ hq).2]
  refine eq_of_tsum_pow_eq (fun q hq ↦ (eval_seriesS1_cℤ hq).1)
    (fun q hq ↦ (heval_rhs q hq).1) fun q hq ↦ ?_
  rw [(eval_seriesS1_cℤ hq).2, (heval_rhs q hq).2]
  exact analyticS1_eq_altTri_add_four_mul_q_mul_analyticTo hq

/-- Modulo-$4$ characterization of $s_1(n)$: for every $n \in \mathbb{N}$,
$s_1(n) \equiv \mu(n) \pmod 4$. -/
theorem s1_modEq_four (n : ℕ) : (s1 n : ℤ) ≡ mu n [ZMOD 4] := by
  have hcoeff := congrArg (PowerSeries.coeff n) seriesS1_eq_altTri_add_four_mul_X_mul_seriesTo
  rw [coeff_seriesS1_eq_s1, map_add, coeff_altTriSeries] at hcoeff
  have h4 : PowerSeries.coeff n ((4 : ℤ⟦X⟧) * X * seriesTo) =
      4 * PowerSeries.coeff n (X * seriesTo) := by
    rw [mul_assoc, show (4 : ℤ⟦X⟧) = C 4 by simp, PowerSeries.coeff_C_mul]
  rw [h4] at hcoeff
  rw [Int.modEq_iff_dvd]
  exact ⟨-(PowerSeries.coeff n (X * seriesTo)), by linarith⟩

/-- Piecewise modulo-$4$ description of $s_1(n)$: $s_1(m(m+1)/2) \equiv (-1)^m \pmod 4$,
and $s_1(n) \equiv 0 \pmod 4$ when $n$ is not a triangular number. -/
theorem s1_mod_four_cases :
    (∀ m : ℕ, (s1 (m * (m + 1) / 2) : ℤ) ≡ (-1 : ℤ) ^ m [ZMOD 4]) ∧
      (∀ n : ℕ, (∀ m : ℕ, n ≠ m * (m + 1) / 2) → (s1 n : ℤ) ≡ 0 [ZMOD 4]) :=
  ⟨fun m ↦ by simpa using s1_modEq_four (m * (m + 1) / 2),
    fun n hn ↦ by simpa [mu_eq_zero hn] using s1_modEq_four n⟩

/-- Cleared-denominator formal identity in `ℤ⟦X⟧`:
$(X; X)_\infty^2 (2 X T_o(X)) = (X^2; X^2)_\infty^2 P(X) - (X; X)_\infty^2 \sum_{n=0}^\infty
(-1)^n X^{n(n+1)/2}$. -/
theorem pentagonalSeries_sq_mul_two_mul_X_mul_seriesTo :
    pentagonalSeries ℤ ^ 2 * ((2 : ℤ⟦X⟧) * X * seriesTo) =
      expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 * seriesP -
        pentagonalSeries ℤ ^ 2 * altTriSeries := by
  change pentagonalSeries ℤ ^ 2 * ((2 : ℤ⟦X⟧) * X * seriesTo) =
    seriesP2 ^ 2 * seriesP - pentagonalSeries ℤ ^ 2 * altTriSeries
  have h2X_c : ∀ n : ℕ, cℤ n ((2 : ℤ⟦X⟧) * X) = if n = 1 then 2 else 0 := fun n ↦ by
    rw [cℤ_def, show (2 : ℤ⟦X⟧) * X = C 2 * X by simp, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X]
    split_ifs <;> simp
  have h2X_sum : ∀ q : ℂ, ‖q‖ < 1 →
      Summable (fun n : ℕ ↦ ‖(cℤ n ((2 : ℤ⟦X⟧) * X) : ℂ) * q ^ n‖) ∧
        (∑' n : ℕ, (cℤ n ((2 : ℤ⟦X⟧) * X) : ℂ) * q ^ n) = 2 * q := fun q _ ↦ by
    refine ⟨(summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
      rw [h2X_c n, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_singleton.not.mp hn)]
      simp).congr fun _ ↦ rfl, ?_⟩
    rw [tsum_eq_single 1 fun n hn ↦ by
      rw [h2X_c n, ite_eq_right_iff.mpr fun h ↦ absurd h hn]; simp]
    rw [h2X_c 1]; simp
  refine eq_of_tsum_pow_eq (fun q hq ↦ ?_) (fun q hq ↦ ?_) fun q hq ↦ ?_
  · have hp2 := eval_sq_of_summable_norm (eval_pentagonalSeries_cℤ hq).1
    have h2X := eval_mul_of_summable_norm (h2X_sum q hq).1 (eval_seriesTo_cℤ hq).1
    exact (eval_mul_of_summable_norm hp2.1 h2X.1).1
  · have he2 := eval_sq_of_summable_norm (eval_seriesP2 hq).1
    have hL := eval_mul_of_summable_norm he2.1 (eval_seriesP_cℤ hq).1
    have hp2 := eval_sq_of_summable_norm (eval_pentagonalSeries_cℤ hq).1
    have hR := eval_mul_of_summable_norm hp2.1 (eval_altTriSeries_cℤ hq).1
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hL.1.add hR.1)
    rw [cℤ_def, map_sub, Int.cast_sub, sub_mul]
    exact (norm_sub_le _ _).trans le_rfl
  · have hp2 := eval_sq_of_summable_norm (eval_pentagonalSeries_cℤ hq).1
    have h2X := eval_mul_of_summable_norm (h2X_sum q hq).1 (eval_seriesTo_cℤ hq).1
    have hLHS := eval_mul_of_summable_norm hp2.1 h2X.1
    have he2 := eval_sq_of_summable_norm (eval_seriesP2 hq).1
    have hA := eval_mul_of_summable_norm he2.1 (eval_seriesP_cℤ hq).1
    have hB := eval_mul_of_summable_norm hp2.1 (eval_altTriSeries_cℤ hq).1
    have hRHS_sum : (∑' n : ℕ, (cℤ n (seriesP2 ^ 2 * seriesP -
        pentagonalSeries ℤ ^ 2 * altTriSeries) : ℂ) * q ^ n) =
        (∑' n : ℕ, (cℤ n (seriesP2 ^ 2 * seriesP) : ℂ) * q ^ n) -
        ∑' n : ℕ, (cℤ n (pentagonalSeries ℤ ^ 2 * altTriSeries) : ℂ) * q ^ n := by
      rw [← hA.1.of_norm.tsum_sub hB.1.of_norm]
      refine tsum_congr fun n ↦ ?_
      rw [cℤ_def, map_sub, Int.cast_sub, sub_mul]; rfl
    rw [hLHS.2, hp2.2, (eval_pentagonalSeries_cℤ hq).2, h2X.2, (h2X_sum q hq).2,
      (eval_seriesTo_cℤ hq).2, hRHS_sum, hA.2, he2.2, (eval_seriesP2 hq).2,
      (eval_seriesP_cℤ hq).2, hB.2, hp2.2, (eval_pentagonalSeries_cℤ hq).2,
      (eval_altTriSeries_cℤ hq).2]
    have hinf : TauCeti.qPochhammerInf q q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have h14 := two_mul_q_mul_analyticTo_eq hq
    rw [h14]; field_simp [hinf]

/-- Cleared-denominator companion decomposition in `ℤ⟦X⟧`:
$(X; X)_\infty S_1(X) = (X^2; X^2)_\infty^2 T_e(X) + 2 X (X; X)_\infty T_o(X)$. -/
theorem seriesS1_eq_companion :
    pentagonalSeries ℤ * seriesS1 =
      expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 * seriesTe +
        (2 : ℤ⟦X⟧) * X * pentagonalSeries ℤ * seriesTo := by
  have h1 : pentagonalSeries ℤ * (pentagonalSeries ℤ * seriesS1) =
      pentagonalSeries ℤ * (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 * seriesTe +
        (2 : ℤ⟦X⟧) * X * pentagonalSeries ℤ * seriesTo) := by
    calc pentagonalSeries ℤ * (pentagonalSeries ℤ * seriesS1)
        = pentagonalSeries ℤ ^ 2 * (altTriSeries + (4 : ℤ⟦X⟧) * X * seriesTo) := by
          rw [seriesS1_eq_altTri_add_four_mul_X_mul_seriesTo, ← mul_assoc, sq]
      _ = pentagonalSeries ℤ ^ 2 * altTriSeries +
            2 * (pentagonalSeries ℤ ^ 2 * ((2 : ℤ⟦X⟧) * X * seriesTo)) := by ring
      _ = pentagonalSeries ℤ ^ 2 * altTriSeries +
            2 * (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 * seriesP -
              pentagonalSeries ℤ ^ 2 * altTriSeries) := by
          rw [pentagonalSeries_sq_mul_two_mul_X_mul_seriesTo]
      _ = expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 *
            (2 * (pentagonalSeries ℤ * seriesTe)) -
            pentagonalSeries ℤ ^ 2 * altTriSeries := by
          rw [pentagonalSeries_mul_seriesTe_eq_seriesP]; ring
      _ = expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 *
            (pentagonalSeries ℤ * seriesTe) +
            pentagonalSeries ℤ ^ 2 * ((2 : ℤ⟦X⟧) * X * seriesTo) := by
          have h := pentagonalSeries_sq_mul_two_mul_X_mul_seriesTo
          rw [← pentagonalSeries_mul_seriesTe_eq_seriesP] at h
          linear_combination -h
      _ = pentagonalSeries ℤ * (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 * seriesTe +
            (2 : ℤ⟦X⟧) * X * pentagonalSeries ℤ * seriesTo) := by ring
  exact (PowerSeries.isUnit_pentagonalSeries ℤ).mul_left_cancel h1

end Papers.arxiv_2607_07145
