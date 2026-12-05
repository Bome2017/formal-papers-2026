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

public import Papers.arxiv_2607_07145.AnalyticCompanions

import PaperLib.Analysis.QCalculus.AnalyticBailey

/-!
# Analytic Companion Decompositions on the Unit Disk

Continuation of `Papers.arxiv_2607_07145.AnalyticCompanions`, proving Lebesgue's analytic
identity on $\lVert q \rVert < 1$, the bilateral sum identity for $(q^{m+1}; q)_\infty^2 q^m$,
and the companion decompositions linking $S_1(q)$, $T_e(q)$, $T_o(q)$, $P(q)$, and
$\sum_{n=0}^\infty (-1)^n q^{n(n+1)/2}$.

## Main declarations

* `tsum_lebesgue`: analytic Lebesgue identity
  $\sum_{j=0}^\infty \frac{(-z; q)_j}{(q; q)_j} q^{j(j+1)/2} =
  \frac{(-z q; q^2)_\infty}{(q; q^2)_\infty}$.
* `analyticAltTri_eq_tsum_qPochhammerInf_sq`:
  $\sum_{m=0}^\infty (q^{m+1}; q)_\infty^2 q^m = \sum_{n=0}^\infty (-1)^n q^{n(n+1)/2}$.
* `analyticS1_eq_companion`:
  $S_1(q) = \frac{(q^2; q^2)_\infty^2}{(q; q)_\infty} T_e(q) + 2 q T_o(q)$.
* `two_mul_q_mul_analyticTo_eq`:
  $2 q T_o(q) = \frac{(q^2; q^2)_\infty^2}{(q; q)_\infty^2} P(q) -
  \sum_{n=0}^\infty (-1)^n q^{n(n+1)/2}$.
* `analyticS1_eq_altTri_add_four_mul_q_mul_analyticTo`:
  $S_1(q) = \sum_{n=0}^\infty (-1)^n q^{n(n+1)/2} + 4 q T_o(q)$.

## Source correspondence

* Section 1: companion decomposition `S_1(q) = ((q^2; q^2)_∞^2 / (q; q)_∞) T_e(q) + 2 q T_o(q)`
  (`analyticS1_eq_companion`).
* Section 2: Eq. `(2.4)` (`two_mul_q_mul_analyticTo_eq`).
* Section 3: Eq. `(3.1)` (`analyticS1_eq_altTri_add_four_mul_q_mul_analyticTo`).
-/

@[expose] public section

namespace Papers.arxiv_2607_07145

open TauCeti QCalculus QAnalogue

private lemma norm_sq_lt_one' {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

private lemma two_mul_tri' (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma two_mul_choose_two' (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  rcases n with _ | m
  · simp
  · rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m, two_mul_tri']

private lemma choose_two_add_self (k : ℕ) : k.choose 2 + k = k * (k + 1) / 2 := by
  have h1 := two_mul_tri' k
  have h2 := two_mul_choose_two' k
  refine Nat.eq_of_mul_eq_mul_left two_pos ?_
  rw [mul_add, h2, h1]
  rcases k with _ | k'
  · simp
  · simp only [Nat.add_sub_cancel]; ring

/-- Analytic Lebesgue identity on $\lVert q \rVert < 1$: for any $z \in \mathbb{C}$,
$\sum_{j=0}^\infty \frac{(-z; q)_j}{(q; q)_j} q^{j(j+1)/2} =
\frac{(-z q; q^2)_\infty}{(q; q^2)_\infty}$. -/
theorem tsum_lebesgue (z : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' j : ℕ, TauCeti.qPochhammer (-z) q j / TauCeti.qPochhammer q q j *
        q ^ (j * (j + 1) / 2)) =
      TauCeti.qPochhammerInf (-z * q) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) := by
  have hq2 := norm_sq_lt_one' hq
  have hq_ne : ∀ r : ℕ, TauCeti.qPochhammer q q r ≠ 0 :=
    fun r ↦ qPochhammer_self_ne_zero_of_norm_lt_one hq r
  have hinf_q : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hinf_nq : TauCeti.qPochhammerInf (-q) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa using hq)
  have hnq_ne : ∀ r : ℕ, TauCeti.qPochhammer (-q) q r ≠ 0 :=
    fun r ↦ qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hinf_nq r
  let F : ℕ → ℕ → ℂ := fun j k ↦
    z ^ k * q ^ (k.choose 2 + j * (j + 1) / 2) /
      (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (j - k))
  have hF_sum : Summable fun p : ℕ × ℕ ↦ F (p.1 + p.2) p.1 := by
    let C := ((1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖) ^ 2
    have htri : Summable fun m : ℕ ↦ ‖q‖ ^ (m * (m + 1) / 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
        (summable_geometric_of_lt_one (norm_nonneg q) hq)
      have hle : m ≤ m * (m + 1) / 2 := by
        have := two_mul_tri' m; rcases m with _ | _ <;> [simp; nlinarith]
      exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hle
    have hsum_k : Summable fun k : ℕ ↦ ‖z‖ ^ k * ‖q‖ ^ (k ^ 2) := by
      have he := summable_norm_euler_qPochhammerInf hq (-z * q)
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        (he.mul_left (Real.exp (‖q‖ / (1 - ‖q‖))))
      have hne : ‖TauCeti.qPochhammer q q k‖ ≠ 0 := norm_ne_zero_iff.mpr (hq_ne k)
      have h1 := norm_qPochhammer_le_exp q hq k
      simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at he ⊢
      have hle := mul_le_mul_of_nonneg_right h1
        (div_nonneg (by positivity : 0 ≤ ‖q‖ ^ k.choose 2 * ‖-z * q‖ ^ k)
          (norm_nonneg (TauCeti.qPochhammer q q k)))
      rw [mul_div_cancel₀ _ hne, show -z * q = -(z * q) by ring, norm_neg, norm_mul] at hle
      refine le_trans ?_ hle
      have h2 : k * (k + 1) / 2 ≤ k ^ 2 := by
        have := two_mul_tri' k; rcases k with _ | _ <;> [simp; nlinarith]
      calc ‖z‖ ^ k * ‖q‖ ^ (k ^ 2)
          ≤ ‖z‖ ^ k * ‖q‖ ^ (k * (k + 1) / 2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg q) hq.le h2)
              (by positivity)
        _ = ‖q‖ ^ (k * (k + 1) / 2) * ‖z‖ ^ k := by ring
        _ = ‖q‖ ^ k.choose 2 * (‖z‖ * ‖q‖) ^ k := by
            rw [← choose_two_add_self, pow_add, mul_pow]; ring
    have hprod := (hsum_k.mul_of_nonneg htri (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)).mul_left C
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hprod).of_norm
    dsimp only [F]
    have hexp : p.1.choose 2 + (p.1 + p.2) * (p.1 + p.2 + 1) / 2 =
        p.1 ^ 2 + p.1 * p.2 + p.2 * (p.2 + 1) / 2 := by
      have h1 := two_mul_tri' p.2
      have h2 := two_mul_tri' (p.1 + p.2)
      have h3 := two_mul_choose_two' p.1
      refine Nat.eq_of_mul_eq_mul_left two_pos ?_
      rw [mul_add, h3, h2, show 2 * (p.1 ^ 2 + p.1 * p.2 + p.2 * (p.2 + 1) / 2) =
        2 * p.1 ^ 2 + 2 * (p.1 * p.2) + 2 * (p.2 * (p.2 + 1) / 2) by ring, h1]
      rcases p.1 with _ | k'
      · simp
      · simp only [Nat.add_sub_cancel]; ring
    rw [show p.1 + p.2 - p.1 = p.2 by omega, hexp, norm_div, norm_mul, norm_pow, norm_pow,
      norm_mul, div_eq_mul_inv, mul_inv]
    have h1 := norm_inv_qPochhammer_le hq hinf_q p.1
    have h2 := norm_inv_qPochhammer_le hq hinf_q p.2
    rw [norm_inv] at h1 h2
    set B : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
    have hinv_bd : ‖TauCeti.qPochhammer q q p.1‖⁻¹ * ‖TauCeti.qPochhammer q q p.2‖⁻¹ ≤ C := by
      calc ‖TauCeti.qPochhammer q q p.1‖⁻¹ * ‖TauCeti.qPochhammer q q p.2‖⁻¹
          ≤ B * B := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = C := by dsimp only [C, B]; ring
    have hpow_le : ‖q‖ ^ (p.1 ^ 2 + p.1 * p.2 + p.2 * (p.2 + 1) / 2) ≤
        ‖q‖ ^ (p.1 ^ 2) * ‖q‖ ^ (p.2 * (p.2 + 1) / 2) := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
    calc ‖z‖ ^ p.1 * ‖q‖ ^ (p.1 ^ 2 + p.1 * p.2 + p.2 * (p.2 + 1) / 2) *
          (‖TauCeti.qPochhammer q q p.1‖⁻¹ * ‖TauCeti.qPochhammer q q p.2‖⁻¹)
        ≤ (‖z‖ ^ p.1 * (‖q‖ ^ (p.1 ^ 2) * ‖q‖ ^ (p.2 * (p.2 + 1) / 2))) * C :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hinv_bd
            (by positivity) (by positivity)
      _ = C * (‖z‖ ^ p.1 * ‖q‖ ^ p.1 ^ 2 * ‖q‖ ^ (p.2 * (p.2 + 1) / 2)) := by ring
  have hLHS : (∑' j : ℕ, TauCeti.qPochhammer (-z) q j / TauCeti.qPochhammer q q j *
        q ^ (j * (j + 1) / 2)) =
      ∑' j : ℕ, ∑ k ∈ Finset.range (j + 1), F j k := by
    refine tsum_congr fun j ↦ ?_
    rw [qPochhammer_eq_sum_qBinom (-z) q j, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [qBinom_eq_qPochhammer_div_of_norm_lt_one hq hkj, neg_pow z k]
    have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have h1 := hq_ne j
    dsimp only [F]
    calc (-1 : ℂ) ^ k * q ^ k.choose 2 *
            (TauCeti.qPochhammer q q j /
              (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (j - k))) *
            ((-1 : ℂ) ^ k * z ^ k) / TauCeti.qPochhammer q q j * q ^ (j * (j + 1) / 2)
        = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (TauCeti.qPochhammer q q j / TauCeti.qPochhammer q q j) *
            (z ^ k * (q ^ k.choose 2 * q ^ (j * (j + 1) / 2)) /
              (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (j - k))) := by ring
      _ = z ^ k * q ^ (k.choose 2 + j * (j + 1) / 2) /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (j - k)) := by
          rw [hsign, div_self h1, pow_add]; ring
  rw [hLHS, tsum_range_triangular hF_sum]
  have hinner : ∀ k : ℕ, (∑' m : ℕ, F (k + m) k) =
      TauCeti.qPochhammerInf (-q) q *
        ((-1 : ℂ) ^ k * (q ^ 2) ^ k.choose 2 * (-z * q) ^ k /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) k) := fun k ↦ by
    have he := tsum_euler_qPochhammerInf hq (-q ^ (k + 1))
    have hm_sum : (∑' m : ℕ, F (k + m) k) =
        z ^ k * q ^ (k ^ 2) / TauCeti.qPochhammer q q k *
          ∑' m : ℕ, (-1 : ℂ) ^ m * q ^ m.choose 2 * (-q ^ (k + 1)) ^ m /
            TauCeti.qPochhammer q q m := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      dsimp only [F]
      rw [show k + m - k = m by omega, neg_pow (q ^ (k + 1)) m]
      have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hexp : k.choose 2 + (k + m) * (k + m + 1) / 2 =
          k ^ 2 + (m.choose 2 + (k + 1) * m) := by
        have h1 := two_mul_tri' (k + m)
        have h2 := two_mul_choose_two' k
        have h3 := two_mul_choose_two' m
        refine Nat.eq_of_mul_eq_mul_left two_pos ?_
        calc 2 * (k.choose 2 + (k + m) * (k + m + 1) / 2)
            = 2 * k.choose 2 + 2 * ((k + m) * (k + m + 1) / 2) := mul_add _ _ _
          _ = k * (k - 1) + (k + m) * (k + m + 1) := by rw [h2, h1]
          _ = 2 * k ^ 2 + m * (m - 1) + 2 * ((k + 1) * m) := by
              rcases k with _ | k' <;> rcases m with _ | m' <;> simp <;> ring
          _ = 2 * (k ^ 2 + (m.choose 2 + (k + 1) * m)) := by
              rw [mul_add, mul_add, h3]; ring
      rw [hexp, ← pow_mul q (k + 1) m]
      calc z ^ k * q ^ (k ^ 2 + (m.choose 2 + (k + 1) * m)) /
              (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q m)
          = (z ^ k * q ^ (k ^ 2) / TauCeti.qPochhammer q q k) *
              (1 * (q ^ m.choose 2 * q ^ ((k + 1) * m)) / TauCeti.qPochhammer q q m) := by
            rw [pow_add, pow_add]; ring
        _ = (z ^ k * q ^ (k ^ 2) / TauCeti.qPochhammer q q k) *
              ((-1 : ℂ) ^ m * q ^ m.choose 2 * ((-1 : ℂ) ^ m * q ^ ((k + 1) * m)) /
                TauCeti.qPochhammer q q m) := by
            rw [show (-1 : ℂ) ^ m * q ^ m.choose 2 * ((-1 : ℂ) ^ m * q ^ ((k + 1) * m)) =
              ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * (q ^ m.choose 2 * q ^ ((k + 1) * m)) by ring, hsign]
    rw [hm_sum, he]
    have hsplit : TauCeti.qPochhammerInf (-q) q =
        TauCeti.qPochhammer (-q) q k * TauCeti.qPochhammerInf (-q ^ (k + 1)) q := by
      have := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-q) k
      rwa [show (-q) * q ^ k = -q ^ (k + 1) by rw [neg_mul, pow_succ']] at this
    have hexp2 : (q ^ 2) ^ k.choose 2 * q ^ k = q ^ (k ^ 2) := by
      rw [← pow_mul, ← pow_add]; congr 1
      have h3 := two_mul_choose_two' k
      refine Nat.eq_of_mul_eq_mul_left two_pos ?_
      rw [mul_add, h3]
      rcases k with _ | k'
      · simp
      · simp; ring
    have hsq := qPochhammer_sq_sq q q k
    rw [hsplit, show (-z * q) ^ k = (-1 : ℂ) ^ k * (z ^ k * q ^ k) by
      rw [show -z * q = (-1 : ℂ) * (z * q) by ring, mul_pow, mul_pow]]
    have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hnk := hnq_ne k
    have hqk := hq_ne k
    calc z ^ k * q ^ (k ^ 2) / TauCeti.qPochhammer q q k *
            TauCeti.qPochhammerInf (-q ^ (k + 1)) q
        = (TauCeti.qPochhammer (-q) q k * TauCeti.qPochhammerInf (-q ^ (k + 1)) q) *
            (((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * ((q ^ 2) ^ k.choose 2 * q ^ k) * z ^ k /
              (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (-q) q k)) := by
          rw [hsign, one_mul, hexp2]; field_simp [hnk, hqk]
      _ = TauCeti.qPochhammer (-q) q k * TauCeti.qPochhammerInf (-q ^ (k + 1)) q *
            ((-1 : ℂ) ^ k * (q ^ 2) ^ k.choose 2 * ((-1 : ℂ) ^ k * (z ^ k * q ^ k)) /
              TauCeti.qPochhammer (q ^ 2) (q ^ 2) k) := by
          rw [hsq]; ring
  rw [tsum_congr hinner, tsum_mul_left, tsum_euler_qPochhammerInf hq2 (-z * q)]
  have hid : TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf q (q ^ 2) = 1 := by
    have h1 := QSeries.qPochhammerInf_sq_eq_mul_neg hq
    have h2 := QSeries.qPochhammerInf_odd_mul_even hq
    have hinf2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
    have hmul : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          (TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf q (q ^ 2)) =
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * 1 := by
      calc TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
              (TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf q (q ^ 2))
          = (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
              TauCeti.qPochhammerInf (-q) q := by ring
        _ = TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-q) q := by rw [h2]
        _ = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * 1 := by rw [h1, mul_one]
    exact mul_left_cancel₀ hinf2 hmul
  have hinf_odd : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  rw [eq_div_of_mul_eq hinf_odd hid, div_mul_eq_mul_div, one_mul]

private noncomputable def altTriTerm (q : ℂ) (m k : ℕ) : ℂ :=
  TauCeti.qPochhammerInf q q *
    ((-1 : ℂ) ^ k * q ^ k.choose 2 * q ^ ((m + 1) * k) * q ^ m /
      (TauCeti.qPochhammer q q m * TauCeti.qPochhammer q q k))

private lemma summable_altTriTerm {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (Function.uncurry (altTriTerm q)) := by
  have hinf : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hq_ne : ∀ r : ℕ, TauCeti.qPochhammer q q r ≠ 0 :=
    fun r ↦ qPochhammer_self_ne_zero_of_norm_lt_one hq r
  let B : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  let C : ℝ := ‖TauCeti.qPochhammerInf q q‖ * B ^ 2
  have hsum_k : Summable fun k : ℕ ↦ ‖q‖ ^ k.choose 2 * ‖q‖ ^ k := by
    have he := summable_norm_euler_qPochhammerInf hq q
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (he.mul_left (Real.exp (‖q‖ / (1 - ‖q‖))))
    have hne : ‖TauCeti.qPochhammer q q k‖ ≠ 0 := norm_ne_zero_iff.mpr (hq_ne k)
    have h1 := norm_qPochhammer_le_exp q hq k
    simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at he ⊢
    have hle := mul_le_mul_of_nonneg_right h1
      (div_nonneg (by positivity : 0 ≤ ‖q‖ ^ k.choose 2 * ‖q‖ ^ k)
        (norm_nonneg (TauCeti.qPochhammer q q k)))
    rwa [mul_div_cancel₀ _ hne] at hle
  have hprod := ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_of_nonneg hsum_k
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left C
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hprod).of_norm
  dsimp only [Function.uncurry, altTriTerm]
  have h1 := norm_inv_qPochhammer_le hq hinf p.1
  have h2 := norm_inv_qPochhammer_le hq hinf p.2
  rw [norm_inv] at h1 h2
  have hqm : ‖q‖ ^ ((p.1 + 1) * p.2) ≤ ‖q‖ ^ p.2 :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_mul_of_pos_left p.2 (by omega))
  rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow,
    norm_pow, norm_neg, norm_one, one_pow, one_mul, div_eq_mul_inv, mul_inv]
  calc ‖TauCeti.qPochhammerInf q q‖ *
          (‖q‖ ^ p.2.choose 2 * ‖q‖ ^ ((p.1 + 1) * p.2) * ‖q‖ ^ p.1 *
            (‖TauCeti.qPochhammer q q p.1‖⁻¹ * ‖TauCeti.qPochhammer q q p.2‖⁻¹))
      ≤ ‖TauCeti.qPochhammerInf q q‖ *
          ((‖q‖ ^ p.2.choose 2 * ‖q‖ ^ p.2 * ‖q‖ ^ p.1) * (B * B)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqm (by positivity))
            (by positivity))
          (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity) (by positivity))
          (by positivity)
    _ = C * (‖q‖ ^ p.1 * (‖q‖ ^ p.2.choose 2 * ‖q‖ ^ p.2)) := by dsimp only [C, B]; ring

/-- Series identity $\sum_{m=0}^\infty (q^{m+1}; q)_\infty^2 q^m =
\sum_{n=0}^\infty (-1)^n q^{n(n+1)/2}$ for $\lVert q \rVert < 1$. -/
theorem analyticAltTri_eq_tsum_qPochhammerInf_sq {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, TauCeti.qPochhammerInf (q ^ (m + 1)) q ^ 2 * q ^ m) = analyticAltTri q := by
  have hinf : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hq_ne : ∀ r : ℕ, TauCeti.qPochhammer q q r ≠ 0 :=
    fun r ↦ qPochhammer_self_ne_zero_of_norm_lt_one hq r
  have hF_sum := summable_altTriTerm hq
  have hL : (∑' m : ℕ, TauCeti.qPochhammerInf (q ^ (m + 1)) q ^ 2 * q ^ m) =
      ∑' m : ℕ, ∑' k : ℕ, altTriTerm q m k := by
    refine tsum_congr fun m ↦ ?_
    have he := tsum_euler_qPochhammerInf hq (q ^ (m + 1))
    have hsplit : TauCeti.qPochhammerInf (q ^ (m + 1)) q =
        TauCeti.qPochhammerInf q q / TauCeti.qPochhammer q q m := by
      have := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q m
      rw [← pow_succ'] at this
      exact eq_div_of_mul_eq (hq_ne m) (by rw [mul_comm, ← this])
    calc TauCeti.qPochhammerInf (q ^ (m + 1)) q ^ 2 * q ^ m
        = (TauCeti.qPochhammerInf q q * (q ^ m / TauCeti.qPochhammer q q m)) *
            TauCeti.qPochhammerInf (q ^ (m + 1)) q := by
          rw [sq, hsplit]; ring
      _ = (TauCeti.qPochhammerInf q q * (q ^ m / TauCeti.qPochhammer q q m)) *
            ∑' k : ℕ, (-1 : ℂ) ^ k * q ^ k.choose 2 * (q ^ (m + 1)) ^ k /
              TauCeti.qPochhammer q q k := by rw [he]
      _ = ∑' k : ℕ, altTriTerm q m k := by
          rw [← tsum_mul_left]
          refine tsum_congr fun k ↦ ?_
          dsimp only [altTriTerm]; rw [pow_mul]; ring
  rw [hL, ← hF_sum.tsum_comm, analyticAltTri_def]
  refine tsum_congr fun k ↦ ?_
  have hinv := tsum_inv_qPochhammer_mul_pow hq (t := q ^ (k + 1))
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k))
  have hsplit : 1 / TauCeti.qPochhammerInf (q ^ (k + 1)) q =
      TauCeti.qPochhammer q q k / TauCeti.qPochhammerInf q q := by
    have := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q k
    rw [← pow_succ'] at this
    rw [this]; field_simp [hq_ne k, hinf]
  have hsum_m : (∑' m : ℕ, altTriTerm q m k) =
      (TauCeti.qPochhammerInf q q * (-1 : ℂ) ^ k * q ^ k.choose 2 * q ^ k /
        TauCeti.qPochhammer q q k) *
        ∑' m : ℕ, (q ^ (k + 1)) ^ m / TauCeti.qPochhammer q q m := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    dsimp only [altTriTerm]
    have hqpow : q ^ ((m + 1) * k) * q ^ m = q ^ k * q ^ ((k + 1) * m) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    rw [← pow_mul, mul_assoc _ (q ^ ((m + 1) * k)), hqpow]
    ring
  rw [hsum_m, hinv, hsplit, ← choose_two_add_self k, pow_add]
  have hk0 := hq_ne k
  calc TauCeti.qPochhammerInf q q * (-1 : ℂ) ^ k * q ^ k.choose 2 * q ^ k /
            TauCeti.qPochhammer q q k *
          (TauCeti.qPochhammer q q k / TauCeti.qPochhammerInf q q)
      = (-1 : ℂ) ^ k * (q ^ k.choose 2 * q ^ k) *
          ((TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf q q) *
            (TauCeti.qPochhammer q q k / TauCeti.qPochhammer q q k)) := by ring
    _ = (-1 : ℂ) ^ k * (q ^ k.choose 2 * q ^ k) := by
        rw [div_self hinf, div_self hk0, mul_one, mul_one]

private noncomputable def analyticW (ε q : ℂ) : ℂ :=
  ∑' n : ℕ, TauCeti.qPochhammer (-1) q n * TauCeti.qPochhammerInf (q ^ (n + 2)) (q ^ 2) *
    (ε * q) ^ n

private lemma tsum_analyticW_split {ε q : ℂ} (hq : ‖q‖ < 1) (hε : ε ^ 2 = 1) :
    analyticW ε q =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * analyticTe q +
        ε * TauCeti.qPochhammerInf q (q ^ 2) * (2 * q * analyticTo q) := by
  have hq2 := norm_sq_lt_one' hq
  have hinf_odd : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  have hε_norm : ‖ε‖ = 1 := by
    have : ‖ε‖ ^ 2 = 1 := by rw [← norm_pow, hε, norm_one]
    nlinarith [norm_nonneg ε]
  let term : ℕ → ℂ := fun n ↦
    TauCeti.qPochhammer (-1) q n * TauCeti.qPochhammerInf (q ^ (n + 2)) (q ^ 2) * (ε * q) ^ n
  have hw_sum : Summable term := by
    let C := Real.exp (1 / (1 - ‖q‖)) * ((1 + ‖q ^ 2‖) * Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)))
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C)).of_norm
    have h1 := norm_qPochhammer_le_exp (-1 : ℂ) hq n
    rw [norm_neg, norm_one] at h1
    have h2 : ‖TauCeti.qPochhammerInf (q ^ (n + 2)) (q ^ 2)‖ ≤
        (1 + ‖q ^ 2‖) * Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) := by
      refine (TauCeti.norm_qPochhammerInf_le hq2 (q ^ (n + 2))).trans ?_
      have hqn : ‖q ^ (n + 2)‖ ≤ ‖q ^ 2‖ := by
        rw [norm_pow, norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
      refine mul_le_mul ((norm_sub_le (1 : ℂ) _).trans (by rw [norm_one]; linarith))
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          ((mul_le_of_le_one_left (norm_nonneg (q ^ (n + 2))) hq2.le).trans hqn) (by linarith)))
        (Real.exp_nonneg _) (by positivity)
    dsimp only [term]
    rw [norm_mul, norm_mul, norm_pow, norm_mul, hε_norm, one_mul, mul_comm C]
    calc ‖TauCeti.qPochhammer (-1) q n‖ * ‖TauCeti.qPochhammerInf (q ^ (n + 2)) (q ^ 2)‖ *
            ‖q‖ ^ n
        ≤ C * ‖q‖ ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
            (pow_nonneg (norm_nonneg q) n)
      _ = ‖q‖ ^ n * C := by ring
  have heven : (∑' m : ℕ, term (2 * m)) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * analyticTe q := by
    rw [analyticTe_def, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hsplit : TauCeti.qPochhammerInf (q ^ (2 * m + 2)) (q ^ 2) =
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) m := by
      have := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (q ^ 2) m
      rw [← pow_succ', ← pow_mul, show 2 * (m + 1) = 2 * m + 2 by omega] at this
      exact eq_div_of_mul_eq (qPochhammer_self_ne_zero_of_norm_lt_one hq2 m)
        (by rw [mul_comm, ← this])
    have hε2 : (ε * q) ^ (2 * m) = q ^ (2 * m) := by
      rw [mul_pow, pow_mul ε 2 m, hε, one_pow, one_mul]
    dsimp only [term]; rw [hsplit, hε2]; ring
  have hodd : (∑' m : ℕ, term (2 * m + 1)) =
      ε * TauCeti.qPochhammerInf q (q ^ 2) * (2 * q * analyticTo q) := by
    rw [analyticTo_def, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hsplit : TauCeti.qPochhammerInf (q ^ (2 * m + 1 + 2)) (q ^ 2) =
        TauCeti.qPochhammerInf q (q ^ 2) / TauCeti.qPochhammer q (q ^ 2) (m + 1) := by
      have := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 q (m + 1)
      rw [← pow_mul, ← pow_succ', show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega] at this
      have hne : TauCeti.qPochhammer q (q ^ 2) (m + 1) ≠ 0 :=
        qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq2 hinf_odd (m + 1)
      exact eq_div_of_mul_eq hne (by rw [mul_comm, ← this])
    have hqp : TauCeti.qPochhammer (-1) q (2 * m + 1) =
        2 * TauCeti.qPochhammer (-q) q (2 * m) := by
      rw [TauCeti.qPochhammer_succ_left, neg_one_mul]; ring
    have hε2 : (ε * q) ^ (2 * m + 1) = ε * q * q ^ (2 * m) := by
      rw [mul_pow, pow_succ', pow_mul ε 2 m, hε, one_pow]; ring
    dsimp only [term]; rw [hsplit, hqp, hε2]; ring
  rw [analyticW, ← tsum_even_add_odd (hw_sum.comp_injective (fun a b h ↦ by omega))
    (hw_sum.comp_injective (fun a b h ↦ by omega)), heven, hodd]

private noncomputable def wTermF (ε q : ℂ) (n k : ℕ) : ℂ :=
  TauCeti.qPochhammer (-1) q n * TauCeti.qPochhammer (q ^ (k + 1)) q n /
    TauCeti.qPochhammer q q n * (ε * q) ^ n * q ^ (k * (k + 1) / 2)

private lemma summable_wTermF {ε q : ℂ} (hq : ‖q‖ < 1) (hε : ε ^ 2 = 1) :
    Summable (Function.uncurry (wTermF ε q)) := by
  have hinf_q : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hε_norm : ‖ε‖ = 1 := by
    have : ‖ε‖ ^ 2 = 1 := by rw [← norm_pow, hε, norm_one]
    nlinarith [norm_nonneg ε]
  have htri : Summable fun k : ℕ ↦ ‖q‖ ^ (k * (k + 1) / 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
    have hle : k ≤ k * (k + 1) / 2 := by
      have := two_mul_tri' k; rcases k with _ | _ <;> [simp; nlinarith]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hle
  let B : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  let C : ℝ := Real.exp (1 / (1 - ‖q‖)) * Real.exp (‖q‖ / (1 - ‖q‖)) * B
  have hprod := ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_of_nonneg htri
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left C
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hprod).of_norm
  dsimp only [Function.uncurry, wTermF]
  have h1 := norm_qPochhammer_le_exp (-1 : ℂ) hq p.1
  rw [norm_neg, norm_one] at h1
  have h2 : ‖TauCeti.qPochhammer (q ^ (p.2 + 1)) q p.1‖ ≤ Real.exp (‖q‖ / (1 - ‖q‖)) := by
    refine (norm_qPochhammer_le_exp (q ^ (p.2 + 1)) hq p.1).trans (Real.exp_le_exp.mpr ?_)
    exact div_le_div_of_nonneg_right (by
      rw [norm_pow, pow_succ']
      exact mul_le_of_le_one_right (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) hq.le))
      (by linarith)
  have h3 := norm_inv_qPochhammer_le hq hinf_q p.1
  rw [norm_inv] at h3
  rw [norm_mul, norm_mul, norm_div, norm_mul, norm_pow, norm_pow, norm_mul, hε_norm,
    one_mul, div_eq_mul_inv]
  calc (‖TauCeti.qPochhammer (-1) q p.1‖ * ‖TauCeti.qPochhammer (q ^ (p.2 + 1)) q p.1‖ *
          ‖TauCeti.qPochhammer q q p.1‖⁻¹) * ‖q‖ ^ p.1 * ‖q‖ ^ (p.2 * (p.2 + 1) / 2)
      ≤ (Real.exp (1 / (1 - ‖q‖)) * Real.exp (‖q‖ / (1 - ‖q‖)) * B) *
          ‖q‖ ^ p.1 * ‖q‖ ^ (p.2 * (p.2 + 1) / 2) := by gcongr
    _ = C * (‖q‖ ^ p.1 * ‖q‖ ^ (p.2 * (p.2 + 1) / 2)) := by dsimp only [C, B]; ring

private noncomputable def wTermG (ε q : ℂ) (k m : ℕ) : ℂ :=
  TauCeti.qPochhammerInf q q *
    (TauCeti.qPochhammerInf (-ε * q) q / TauCeti.qPochhammerInf (ε * q) q) *
    (TauCeti.qPochhammer (ε * q) q m /
      (TauCeti.qPochhammer (-ε * q) q m * TauCeti.qPochhammer q q m)) *
    (q ^ (k * (k + 1) / 2) * (q ^ m) ^ k / TauCeti.qPochhammer q q k) * q ^ m

private lemma summable_wTermG {ε q : ℂ} (hq : ‖q‖ < 1) (hε : ε ^ 2 = 1) :
    Summable (Function.uncurry (wTermG ε q)) := by
  have hinf_q : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hε_norm : ‖ε‖ = 1 := by
    have : ‖ε‖ ^ 2 = 1 := by rw [← norm_pow, hε, norm_one]
    nlinarith [norm_nonneg ε]
  have hεq_norm : ‖ε * q‖ < 1 := by rwa [norm_mul, hε_norm, one_mul]
  have hinf_nεq : TauCeti.qPochhammerInf (-ε * q) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq
      (by rw [show -ε * q = -(ε * q) by ring, norm_neg]; exact hεq_norm)
  have htri : Summable fun k : ℕ ↦ ‖q‖ ^ (k * (k + 1) / 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
    have hle : k ≤ k * (k + 1) / 2 := by
      have := two_mul_tri' k; rcases k with _ | _ <;> [simp; nlinarith]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hle
  let Bq : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  let C := ‖TauCeti.qPochhammerInf q q‖ *
    ‖TauCeti.qPochhammerInf (-ε * q) q / TauCeti.qPochhammerInf (ε * q) q‖ *
    (Real.exp (‖q‖ / (1 - ‖q‖)) *
      (((1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf (-ε * q) q‖) * Bq)) *
    Bq
  have hprod := (htri.mul_of_nonneg (summable_geometric_of_lt_one (norm_nonneg q) hq)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left C
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hprod).of_norm
  dsimp only [Function.uncurry, wTermG]
  have h1 := norm_qPochhammer_le_exp (ε * q) hq p.2
  rw [norm_mul, hε_norm, one_mul] at h1
  have h2 := norm_inv_qPochhammer_le hq hinf_nεq p.2
  rw [show -ε * q = -(ε * q) by ring, norm_neg, norm_mul, hε_norm, one_mul, norm_inv] at h2
  have h3 := norm_inv_qPochhammer_le hq hinf_q p.1
  have h4 := norm_inv_qPochhammer_le hq hinf_q p.2
  rw [norm_inv] at h3 h4
  have hqmk : ‖(q ^ p.2) ^ p.1‖ ≤ 1 := by
    rw [norm_pow, norm_pow]; exact pow_le_one₀ (pow_nonneg (norm_nonneg q) _)
      (pow_le_one₀ (norm_nonneg q) hq.le)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_div, norm_div, norm_mul, norm_mul,
    norm_pow, norm_pow, norm_pow, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  calc ‖TauCeti.qPochhammerInf q q‖ *
          (‖TauCeti.qPochhammerInf (-ε * q) q‖ * ‖TauCeti.qPochhammerInf (ε * q) q‖⁻¹) *
          (‖TauCeti.qPochhammer (ε * q) q p.2‖ *
            (‖TauCeti.qPochhammer (-ε * q) q p.2‖⁻¹ * ‖TauCeti.qPochhammer q q p.2‖⁻¹)) *
          (‖q‖ ^ (p.1 * (p.1 + 1) / 2) * (‖q‖ ^ p.2) ^ p.1 * ‖TauCeti.qPochhammer q q p.1‖⁻¹) *
          ‖q‖ ^ p.2
      ≤ ‖TauCeti.qPochhammerInf q q‖ *
          ‖TauCeti.qPochhammerInf (-ε * q) q / TauCeti.qPochhammerInf (ε * q) q‖ *
          (Real.exp (‖q‖ / (1 - ‖q‖)) *
            (((1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) /
              ‖TauCeti.qPochhammerInf (-(ε * q)) q‖) * Bq)) *
          (‖q‖ ^ (p.1 * (p.1 + 1) / 2) * 1 * Bq) * ‖q‖ ^ p.2 := by
        rw [norm_div, div_eq_mul_inv, ← norm_pow q p.2, ← norm_pow (q ^ p.2) p.1]
        rw [← neg_mul] at h2 ⊢
        gcongr
    _ = C * (‖q‖ ^ (p.1 * (p.1 + 1) / 2) * ‖q‖ ^ p.2) := by
        rw [← neg_mul]; dsimp only [C, Bq]; ring

private lemma tsum_analyticW_one_and_neg_one {ε q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hε : ε ^ 2 = 1) :
    analyticW ε q = TauCeti.qPochhammerInf q (q ^ 2) *
      ∑' m : ℕ, TauCeti.qPochhammerInf q q *
        (TauCeti.qPochhammerInf (-ε * q) q / TauCeti.qPochhammerInf (ε * q) q) *
        (TauCeti.qPochhammer (ε * q) q m / TauCeti.qPochhammer (-ε * q) q m) *
        (TauCeti.qPochhammerInf (-q ^ (m + 1)) q / TauCeti.qPochhammer q q m) * q ^ m := by
  have hq2 := norm_sq_lt_one' hq
  have hq_ne : ∀ r : ℕ, TauCeti.qPochhammer q q r ≠ 0 :=
    fun r ↦ qPochhammer_self_ne_zero_of_norm_lt_one hq r
  have hε_norm : ‖ε‖ = 1 := by
    have : ‖ε‖ ^ 2 = 1 := by rw [← norm_pow, hε, norm_one]
    nlinarith [norm_nonneg ε]
  have hεq_norm : ‖ε * q‖ < 1 := by rwa [norm_mul, hε_norm, one_mul]
  have hinf_nεq : TauCeti.qPochhammerInf (-ε * q) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq
      (by rw [show -ε * q = -(ε * q) by ring, norm_neg]; exact hεq_norm)
  have hεq_ne : ∀ r : ℕ, TauCeti.qPochhammer (-ε * q) q r ≠ 0 :=
    fun r ↦ qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hinf_nεq r
  have hF_sum := summable_wTermF hq hε
  have hG_sum := summable_wTermG hq hε
  have hW_double : analyticW ε q =
      TauCeti.qPochhammerInf q (q ^ 2) * ∑' n : ℕ, ∑' k : ℕ, wTermF ε q n k := by
    rw [analyticW, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hleb := tsum_lebesgue (-q ^ (n + 1)) hq
    rw [neg_neg, show q ^ (n + 1) * q = q ^ (n + 2) by ring] at hleb
    have hinf_odd : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
    have hleb' : TauCeti.qPochhammerInf (q ^ (n + 2)) (q ^ 2) =
        TauCeti.qPochhammerInf q (q ^ 2) *
          ∑' k : ℕ, TauCeti.qPochhammer (q ^ (n + 1)) q k / TauCeti.qPochhammer q q k *
            q ^ (k * (k + 1) / 2) := by
      rw [hleb, mul_div_cancel₀ _ hinf_odd]
    have hrow : TauCeti.qPochhammer (-1) q n *
          (∑' k : ℕ, TauCeti.qPochhammer (q ^ (n + 1)) q k / TauCeti.qPochhammer q q k *
            q ^ (k * (k + 1) / 2)) * (ε * q) ^ n = ∑' k : ℕ, wTermF ε q n k := by
      rw [← tsum_mul_left, ← tsum_mul_right]
      refine tsum_congr fun k ↦ ?_
      dsimp only [wTermF]
      have hadd1 := TauCeti.qPochhammer_add q q n k
      have hadd2 := TauCeti.qPochhammer_add q q k n
      rw [← pow_succ'] at hadd1 hadd2
      have hcomm : TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ (n + 1)) q k =
          TauCeti.qPochhammer q q k * TauCeti.qPochhammer (q ^ (k + 1)) q n := by
        rw [← hadd1, ← hadd2, add_comm n k]
      have h1 := hq_ne n
      have h2 := hq_ne k
      have hfrac : TauCeti.qPochhammer (q ^ (n + 1)) q k / TauCeti.qPochhammer q q k =
          TauCeti.qPochhammer (q ^ (k + 1)) q n / TauCeti.qPochhammer q q n := by
        field_simp [h1, h2]
        rw [mul_comm (TauCeti.qPochhammer (q ^ (n + 1)) q k), hcomm]
      rw [hfrac]; ring
    rw [hleb']
    calc TauCeti.qPochhammer (-1) q n *
            (TauCeti.qPochhammerInf q (q ^ 2) *
              ∑' k : ℕ, TauCeti.qPochhammer (q ^ (n + 1)) q k / TauCeti.qPochhammer q q k *
                q ^ (k * (k + 1) / 2)) * (ε * q) ^ n
        = TauCeti.qPochhammerInf q (q ^ 2) *
            (TauCeti.qPochhammer (-1) q n *
              (∑' k : ℕ, TauCeti.qPochhammer (q ^ (n + 1)) q k / TauCeti.qPochhammer q q k *
                q ^ (k * (k + 1) / 2)) * (ε * q) ^ n) := by ring
      _ = TauCeti.qPochhammerInf q (q ^ 2) * ∑' k : ℕ, wTermF ε q n k := by rw [hrow]
  have hinner_k : ∀ k : ℕ, (∑' n : ℕ, wTermF ε q n k) = ∑' m : ℕ, wTermG ε q k m := fun k ↦ by
    have hheine := heine_first_transform (-1 : ℂ) (b := q ^ (k + 1)) (c := 0) (q := q) (z := ε * q)
      hq hεq_norm (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k))
      (pow_ne_zero (k + 1) hq0) (fun j ↦ by simp) fun j ↦ by
        intro h
        have hnorm : ‖(-1 : ℂ) * (ε * q) * q ^ j‖ < 1 := by
          rw [norm_mul, norm_mul, norm_neg, norm_one, one_mul, norm_pow]
          calc ‖ε * q‖ * ‖q‖ ^ j
              ≤ ‖ε * q‖ := mul_le_of_le_one_right (norm_nonneg (ε * q))
                (pow_le_one₀ (norm_nonneg q) hq.le (n := j))
            _ < 1 := hεq_norm
        rw [h, norm_one] at hnorm; exact lt_irrefl _ hnorm
    have hsplit_F : (∑' n : ℕ, wTermF ε q n k) =
        q ^ (k * (k + 1) / 2) * phi21 (-1 : ℂ) (q ^ (k + 1)) 0 q (ε * q) := by
      rw [phi21_eq_tsum, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      have h0 : TauCeti.qPochhammer (0 : ℂ) q n = 1 := by
        induction n with
        | zero => simp
        | succ n ih => rw [TauCeti.qPochhammer_succ, ih]; simp
      rw [h0, mul_one]; dsimp only [wTermF]; ring
    have hsplit_inf : TauCeti.qPochhammerInf (q ^ (k + 1)) q =
        TauCeti.qPochhammerInf q q / TauCeti.qPochhammer q q k := by
      have := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q k
      rw [← pow_succ'] at this
      exact eq_div_of_mul_eq (hq_ne k) (by rw [mul_comm, ← this])
    rw [hsplit_F, hheine, TauCeti.qPochhammerInf_zero_left, one_mul, hsplit_inf, phi21_eq_tsum,
      show (-1 : ℂ) * (ε * q) = -ε * q by ring, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have h0 : TauCeti.qPochhammer ((0 : ℂ) / q ^ (k + 1)) q m = 1 := by
      rw [zero_div]
      induction m with
      | zero => simp
      | succ m ih => rw [TauCeti.qPochhammer_succ, ih]; simp
    rw [h0, one_mul]; dsimp only [wTermG]
    rw [← pow_mul q (k + 1) m, ← pow_mul q m k,
      show (k + 1) * m = m + m * k by ring, pow_add q m (m * k)]
    have h1 := hq_ne m
    have h2 := hq_ne k
    have h3 := hεq_ne m
    field_simp [h1, h2, h3]
  rw [hW_double]
  congr 1
  rw [← hF_sum.tsum_comm, tsum_congr hinner_k, ← hG_sum.tsum_comm]
  refine tsum_congr fun m ↦ ?_
  have he := tsum_euler_qPochhammerInf hq (-q ^ (m + 1))
  have hsum_k : (∑' k : ℕ, wTermG ε q k m) =
      (TauCeti.qPochhammerInf q q *
        (TauCeti.qPochhammerInf (-ε * q) q / TauCeti.qPochhammerInf (ε * q) q) *
        (TauCeti.qPochhammer (ε * q) q m /
          (TauCeti.qPochhammer (-ε * q) q m * TauCeti.qPochhammer q q m)) * q ^ m) *
        ∑' k : ℕ, (-1 : ℂ) ^ k * q ^ k.choose 2 * (-q ^ (m + 1)) ^ k /
          TauCeti.qPochhammer q q k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only [wTermG]
    rw [neg_pow (q ^ (m + 1)) k, ← pow_mul q (m + 1) k, ← pow_mul q m k]
    have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hexp : k * (k + 1) / 2 + m * k = k.choose 2 + (m + 1) * k := by
      rw [← choose_two_add_self]; ring
    calc TauCeti.qPochhammerInf q q *
            (TauCeti.qPochhammerInf (-ε * q) q / TauCeti.qPochhammerInf (ε * q) q) *
            (TauCeti.qPochhammer (ε * q) q m /
              (TauCeti.qPochhammer (-ε * q) q m * TauCeti.qPochhammer q q m)) *
            (q ^ (k * (k + 1) / 2) * q ^ (m * k) / TauCeti.qPochhammer q q k) * q ^ m
        = (TauCeti.qPochhammerInf q q *
            (TauCeti.qPochhammerInf (-ε * q) q / TauCeti.qPochhammerInf (ε * q) q) *
            (TauCeti.qPochhammer (ε * q) q m /
              (TauCeti.qPochhammer (-ε * q) q m * TauCeti.qPochhammer q q m)) * q ^ m) *
            (1 * q ^ (k * (k + 1) / 2 + m * k) / TauCeti.qPochhammer q q k) := by
          rw [pow_add]; ring
      _ = (TauCeti.qPochhammerInf q q *
            (TauCeti.qPochhammerInf (-ε * q) q / TauCeti.qPochhammerInf (ε * q) q) *
            (TauCeti.qPochhammer (ε * q) q m /
              (TauCeti.qPochhammer (-ε * q) q m * TauCeti.qPochhammer q q m)) * q ^ m) *
            ((-1 : ℂ) ^ k * q ^ k.choose 2 * ((-1 : ℂ) ^ k * q ^ ((m + 1) * k)) /
              TauCeti.qPochhammer q q k) := by
          rw [hexp, pow_add q (k.choose 2) ((m + 1) * k)]
          rw [show (-1 : ℂ) ^ k * q ^ k.choose 2 * ((-1 : ℂ) ^ k * q ^ ((m + 1) * k)) =
            ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (q ^ k.choose 2 * q ^ ((m + 1) * k)) by ring, hsign]
  rw [hsum_k, he]; ring

private lemma tsum_analyticW_one {q : ℂ} (hq : ‖q‖ < 1) :
    analyticW 1 q = TauCeti.qPochhammerInf q (q ^ 2) * analyticS1 q := by
  by_cases hq0 : q = 0
  · subst hq0; rw [analyticW, analyticS1_def]
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn]),
      tsum_eq_single 0 (fun n hn ↦ by simp [hn])]
    simp
  · rw [tsum_analyticW_one_and_neg_one hq hq0 (by norm_num), analyticS1_def]
    congr 1; refine tsum_congr fun m ↦ ?_
    simp only [one_mul, neg_one_mul]
    have hsplit : TauCeti.qPochhammerInf (-q) q =
        TauCeti.qPochhammer (-q) q m * TauCeti.qPochhammerInf (-q ^ (m + 1)) q := by
      have := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-q) m
      rwa [show (-q) * q ^ m = -q ^ (m + 1) by rw [neg_mul, pow_succ']] at this
    have hinf_q : TauCeti.qPochhammerInf q q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have hq_ne : TauCeti.qPochhammer q q m ≠ 0 := qPochhammer_self_ne_zero_of_norm_lt_one hq m
    have hnq_ne : TauCeti.qPochhammer (-q) q m ≠ 0 :=
      qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq
        (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa using hq)) m
    rw [hsplit]
    set Pq := TauCeti.qPochhammerInf q q
    set Pm := TauCeti.qPochhammerInf (-q ^ (m + 1)) q
    set Qm := TauCeti.qPochhammer q q m
    set NQm := TauCeti.qPochhammer (-q) q m
    field_simp [hinf_q, hq_ne, hnq_ne]

private lemma tsum_analyticW_neg_one {q : ℂ} (hq : ‖q‖ < 1) :
    analyticW (-1) q = TauCeti.qPochhammerInf q (q ^ 2) * analyticAltTri q := by
  by_cases hq0 : q = 0
  · subst hq0; rw [analyticW, analyticAltTri_def]
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn]),
      tsum_eq_single 0 (fun n hn ↦ by
        rcases n with _ | n'
        · exact absurd rfl hn
        · have hpos : 0 < (n' + 1) * (n' + 2) / 2 := Nat.div_pos (by nlinarith) two_pos
          simp [zero_pow hpos.ne'])]
    simp
  · rw [tsum_analyticW_one_and_neg_one hq hq0 (by norm_num),
      ← analyticAltTri_eq_tsum_qPochhammerInf_sq hq]
    congr 1; refine tsum_congr fun m ↦ ?_
    simp only [neg_one_mul, neg_neg, one_mul]
    have hsplit_nq : TauCeti.qPochhammerInf (-q) q =
        TauCeti.qPochhammer (-q) q m * TauCeti.qPochhammerInf (-q ^ (m + 1)) q := by
      have := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-q) m
      rwa [show (-q) * q ^ m = -q ^ (m + 1) by rw [neg_mul, pow_succ']] at this
    have hsplit_q : TauCeti.qPochhammerInf q q =
        TauCeti.qPochhammer q q m * TauCeti.qPochhammerInf (q ^ (m + 1)) q := by
      have := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q m
      rwa [← pow_succ'] at this
    have hinf_nq : TauCeti.qPochhammerInf (-q) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa using hq)
    have hq_ne : TauCeti.qPochhammer q q m ≠ 0 := qPochhammer_self_ne_zero_of_norm_lt_one hq m
    have hnq_ne : TauCeti.qPochhammer (-q) q m ≠ 0 :=
      qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hinf_nq m
    have htail_nq : TauCeti.qPochhammerInf (-q ^ (m + 1)) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by
        rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m))
    rw [hsplit_nq, hsplit_q]
    set Qm := TauCeti.qPochhammer q q m
    set NQm := TauCeti.qPochhammer (-q) q m
    set Tq := TauCeti.qPochhammerInf (q ^ (m + 1)) q
    set Tnq := TauCeti.qPochhammerInf (-q ^ (m + 1)) q
    field_simp [hq_ne, hnq_ne, htail_nq]

/-- Companion decomposition on $\lVert q \rVert < 1$:
$S_1(q) = \frac{(q^2; q^2)_\infty^2}{(q; q)_\infty} T_e(q) + 2 q T_o(q)$. -/
theorem analyticS1_eq_companion {q : ℂ} (hq : ‖q‖ < 1) :
    analyticS1 q =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 / TauCeti.qPochhammerInf q q * analyticTe q +
        2 * q * analyticTo q := by
  have hq2 := norm_sq_lt_one' hq
  have hinf_odd : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  have hinf_q : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hw := tsum_analyticW_split hq (ε := 1) (by norm_num)
  rw [tsum_analyticW_one hq, one_mul] at hw
  have hodd := QSeries.qPochhammerInf_odd_mul_even hq
  have hmul : TauCeti.qPochhammerInf q (q ^ 2) * analyticS1 q =
      TauCeti.qPochhammerInf q (q ^ 2) *
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 / TauCeti.qPochhammerInf q q * analyticTe q +
          2 * q * analyticTo q) := by
    rw [hw]
    have heq : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
        TauCeti.qPochhammerInf q (q ^ 2) *
          (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 / TauCeti.qPochhammerInf q q) := by
      field_simp [hinf_q]; rw [← hodd]; ring
    calc TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * analyticTe q +
            TauCeti.qPochhammerInf q (q ^ 2) * (2 * q * analyticTo q)
        = (TauCeti.qPochhammerInf q (q ^ 2) *
            (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 / TauCeti.qPochhammerInf q q)) *
            analyticTe q +
            TauCeti.qPochhammerInf q (q ^ 2) * (2 * q * analyticTo q) := by rw [← heq]
      _ = TauCeti.qPochhammerInf q (q ^ 2) *
            (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 / TauCeti.qPochhammerInf q q *
              analyticTe q + 2 * q * analyticTo q) := by ring
  exact mul_left_cancel₀ hinf_odd hmul

/-- False theta companion identity on $\lVert q \rVert < 1$:
$2 q T_o(q) = \frac{(q^2; q^2)_\infty^2}{(q; q)_\infty^2} P(q) -
\sum_{n=0}^\infty (-1)^n q^{n(n+1)/2}$. -/
theorem two_mul_q_mul_analyticTo_eq {q : ℂ} (hq : ‖q‖ < 1) :
    2 * q * analyticTo q =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 / TauCeti.qPochhammerInf q q ^ 2 * analyticP q -
        analyticAltTri q := by
  have hq2 := norm_sq_lt_one' hq
  have hinf_odd : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  have hinf_q : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hw := tsum_analyticW_split hq (ε := -1) (by norm_num)
  rw [tsum_analyticW_neg_one hq] at hw
  have hodd := QSeries.qPochhammerInf_odd_mul_even hq
  have hte := analyticTe_eq_div_pentagonal hq
  have hte' : analyticTe q = analyticP q / TauCeti.qPochhammerInf q q :=
    eq_div_of_mul_eq hinf_q (by rw [mul_comm, hte])
  have h1 : TauCeti.qPochhammerInf q (q ^ 2) * (2 * q * analyticTo q) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * analyticTe q -
        TauCeti.qPochhammerInf q (q ^ 2) * analyticAltTri q := by
    rw [hw]; ring
  have heq : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        (analyticP q / TauCeti.qPochhammerInf q q) =
      TauCeti.qPochhammerInf q (q ^ 2) *
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 / TauCeti.qPochhammerInf q q ^ 2 *
          analyticP q) := by
    have hmul_eq :
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * analyticP q * TauCeti.qPochhammerInf q q =
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 * TauCeti.qPochhammerInf q (q ^ 2) *
          analyticP q := by
      calc TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * analyticP q * TauCeti.qPochhammerInf q q
          = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * analyticP q *
              (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
            rw [← hodd]
        _ = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 * TauCeti.qPochhammerInf q (q ^ 2) *
              analyticP q := by ring
    field_simp [hinf_q]
    rw [hmul_eq]; ring
  have hmul : TauCeti.qPochhammerInf q (q ^ 2) * (2 * q * analyticTo q) =
      TauCeti.qPochhammerInf q (q ^ 2) *
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 / TauCeti.qPochhammerInf q q ^ 2 *
          analyticP q - analyticAltTri q) := by
    rw [h1, hte', heq]; ring
  exact mul_left_cancel₀ hinf_odd hmul

/-- Key modulo-$4$ companion decomposition on $\lVert q \rVert < 1$:
$S_1(q) = \sum_{n=0}^\infty (-1)^n q^{n(n+1)/2} + 4 q T_o(q)$. -/
theorem analyticS1_eq_altTri_add_four_mul_q_mul_analyticTo {q : ℂ} (hq : ‖q‖ < 1) :
    analyticS1 q = analyticAltTri q + 4 * q * analyticTo q := by
  have hcomp := analyticS1_eq_companion hq
  have hto := two_mul_q_mul_analyticTo_eq hq
  have hte := analyticTe_eq_div_pentagonal hq
  have hinf_q : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hte' : analyticTe q = analyticP q / TauCeti.qPochhammerInf q q :=
    eq_div_of_mul_eq hinf_q (by rw [mul_comm, hte])
  have hsub : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 / TauCeti.qPochhammerInf q q *
        analyticTe q =
      analyticAltTri q + 2 * q * analyticTo q := by
    rw [hte']
    have heq : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 / TauCeti.qPochhammerInf q q *
          (analyticP q / TauCeti.qPochhammerInf q q) =
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 / TauCeti.qPochhammerInf q q ^ 2 *
          analyticP q := by
      field_simp [hinf_q]
    rw [heq]
    linear_combination -hto
  rw [hcomp, hsub]; ring

end Papers.arxiv_2607_07145
