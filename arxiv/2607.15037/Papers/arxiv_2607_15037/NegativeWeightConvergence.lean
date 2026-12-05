module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Iju, Takashi Nakamura, "Double
   $L$-values of Negative Weight Admitting Series Representations", arXiv:2607.15037,
   https://arxiv.org/abs/2607.15037. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2607_15037.MultipleLValues
public import Papers.arxiv_2607_15037.ThueMorseConstruction

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Convergent Double $L$-Values of Negative Weight

This module completes Section 3 and proves the main theorem of Daiki Iju and Takashi Nakamura,
*Double $L$-values of Negative Weight Admitting Series Representations* (`arXiv:2607.15037`,
`IN_paper.tex` lines 135–141 and 270–412), under standard Lean axioms.

For every natural number $l \ge 0$, using the periodic indicator sequence
$f_1 \in \mathcal{F}(\mathbb{Z}/2^{l+3}\mathbb{Z}; \mathbb{Q})$ and the Thue–Morse-weighted
cyclotomic sequence $f_2 \in \mathcal{F}(\mathbb{Z}/2^{l+3}\mathbb{Z};
\mathbb{Q}(\xi_{2^{l+2}}))$ constructed in `ThueMorseConstruction`:
- we establish the weight-$2$ progression identities and prove $L_\ast(2; g_{j1} + g_{j2} - h_j)
  = 0$ for $0 \le j < 2^l$, deducing $L_\ast(2; f_2) = 0$ and the finite-sum-to-tail identity
  $\sum_{m=1}^{2^{l+3} N - 1} f_2(m)/m^2 = -\sum_{m=2^{l+3} N}^\infty f_2(m)/m^2$;
- we decompose the weight-$2$ tail into $H(N) + G_1(N) + G_2(N)$, combine exact rational-polynomial
  remainder bounds for $(1 + x)^{-2}$ with Prouhet's vanishing of lower moments to isolate the
  leading coefficients $X_l$ and $Y_l$, and bound the resulting alternating and fourth-root-of-unity
  tails by $O(N^{-(l+2)})$;
- we deduce norm-summability of the grouped outer series at multiples $m_1 = 2^{l+3} N$ and prove
  convergence of the double $L$-value $L_\ast(-l, 2; f_1, f_2)$ as $R \to \infty$, establishing
  existence of convergent cyclotomic double $L$-values of arbitrary nonpositive first weight $-l$
  while recording that the ungrouped two-variable series is only conditionally convergent.

## Main declarations

- `Papers.arxiv_2607_15037.seqDiff`,
  `Papers.arxiv_2607_15037.tsum_seqG1_add_tsum_seqG2_eq_tsum_seqH`,
  `Papers.arxiv_2607_15037.multipleLStar_two_seqDiff_eq_zero`,
  `Papers.arxiv_2607_15037.multipleLStar_two_seqF2_eq_zero`,
  `Papers.arxiv_2607_15037.sum_Icc_seqF2_div_sq_eq_neg_tail`: weight-$2$ cancellation identities
  and finite-sum-to-tail reduction for $f_2$.
- `Papers.arxiv_2607_15037.tailH`, `Papers.arxiv_2607_15037.tailG1`,
  `Papers.arxiv_2607_15037.tailG2`, `Papers.arxiv_2607_15037.coeffX`,
  `Papers.arxiv_2607_15037.coeffY`, `Papers.arxiv_2607_15037.isBigO_tailH`,
  `Papers.arxiv_2607_15037.isBigO_tailG1`, `Papers.arxiv_2607_15037.isBigO_tailG2`,
  `Papers.arxiv_2607_15037.isBigO_tail_seqF2`: tail decomposition, explicit coefficients $X_l$
  and $Y_l$, and quantitative $O(N^{-(l+2)})$ tail bounds.
- `Papers.arxiv_2607_15037.multipleLStarConverges_seqF1Field_seqF2Field`,
  `Papers.arxiv_2607_15037.exists_cyclotomic_multipleLStarConverges_neg_two`,
  `Papers.arxiv_2607_15037.exists_nontrivial_cyclotomic_multipleLStarConverges_neg_two`,
  `Papers.arxiv_2607_15037.not_summable_multipleLStarTerm_seqF1Field_seqF2Field`: convergence of
  $L_\ast(-l, 2; f_1, f_2)$, the main existence theorem in
  $\mathcal{F}(\mathbb{Z}/2^{l+3}\mathbb{Z}; \mathbb{Q}(\xi_{2^{l+2}}))$, its infinite-support
  refinement, and failure of unconditional two-variable summability.

## Source correspondence

- Equations `\label{1}`, `\label{2}` (`IN_paper.tex` lines 274–297):
  `tsum_I_pow_div_sq_add_neg_I_pow_div_sq`, `tsum_two_mul_neg_one_pow_div_sq_eq`,
  `tsum_seqG1_add_tsum_seqG2_eq_tsum_seqH`, `seqDiff`, `tsum_seqDiff_div_sq_eq_zero`,
  `multipleLStar_two_seqDiff_eq_zero`, `tsum_seqF2_div_sq_eq_zero`,
  `multipleLStar_two_seqF2_eq_zero`, `sum_Icc_seqF2_div_sq_eq_neg_tail`.
- Equations `\label{46}`,
  `\label{48}` (`IN_paper.tex` lines 298–398): `tailH`, `tailG1`, `tailG2`,
  `tail_seqF2_eq_tailH_add_tailG1_add_tailG2`, `tailH_eq_tsum`, `tailG1_eq_tsum`, `tailG2_eq_tsum`,
  `coeffX`, `coeffY`, `abs_sum_thueMorse_inv_sq_sub_coeffX_le`,
  `abs_sum_thueMorse_inv_sq_sub_coeffY_le`, `tsum_alternating_tail_eq_pair_sum`,
  `norm_tailH_le`, `norm_tailG1_le`, `norm_tailG2_le`, `norm_tail_seqF2_le`,
  `isBigO_tailH`, `isBigO_tailG1`, `isBigO_tailG2`, `isBigO_tail_seqF2`.
- Theorem 3.2 (`\label{th3}`, lines 270–272 and 399–412) and Theorem 1.1 (`\label{th1}`,
  lines 137–140): `summable_norm_outer_seqF1_seqF2`,
  `multipleLStarConverges_seqF1Field_seqF2Field`,
  `multipleLStarConverges_unnormalized_seqF1_seqF2`,
  `exists_cyclotomic_multipleLStarConverges_neg_two`,
  `exists_nontrivial_cyclotomic_multipleLStarConverges_neg_two`,
  `not_summable_multipleLStarTerm_seqF1Field_seqF2Field`.

## Formalization Notes

In equation (3.11) (`\label{x}`, line 355 of `IN_paper.tex`, `arXiv:2607.15037`), the intermediate
paired series for $\sum_{m=4N}^\infty (-1)^m / m^{l+2}$ is printed with lower limit $m = N$
instead of $m = 2N$ (line 356 immediately restores the intended lower limit $m = 2N$). Because
every paired term $(2m)^{-(l+2)} - (2m+1)^{-(l+2)}$ is strictly positive for $m \ge 1$, the $m = N$
sum strictly exceeds $\sum_{m=4N}^\infty (-1)^m / m^{l+2}$ for all $l \ge 0$ and $N \ge 1$
(`tsum_alternating_tail_ne_pair_sum_from_N`), whereas the $m = 2N$ pairing holds identically
(`tsum_alternating_tail_eq_pair_sum`).
-/

public section

namespace Papers.arxiv_2607_15037

open scoped Topology

/-! ### Weight-Two Cancellation Identities and Vanishing of $L_\ast(2; f_2)$ -/

section WeightTwoCancellation

private def divModProdEquiv (P : ℕ) (hP : 0 < P) : ℕ × Fin P ≃ ℕ where
  toFun p := P * p.1 + p.2.1
  invFun n := (n / P, ⟨n % P, Nat.mod_lt n hP⟩)
  left_inv p := by
    ext
    · dsimp only
      rw [Nat.mul_add_div hP, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · dsimp only
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv n := Nat.div_add_mod n P

private lemma tsum_eq_tsum_sum_range_mul_add {P : ℕ} (hP : 0 < P) {g : ℕ → ℂ} (hg : Summable g) :
    (∑' n : ℕ, g n) = ∑' q : ℕ, ∑ r ∈ Finset.range P, g (P * q + r) := by
  have hprod : Summable (fun p : ℕ × Fin P ↦ g (divModProdEquiv P hP p)) :=
    (divModProdEquiv P hP).summable_iff.mpr hg
  rw [← (divModProdEquiv P hP).tsum_eq g,
    hprod.tsum_prod' fun _ ↦ (hasSum_fintype _).summable]
  refine tsum_congr fun q ↦ ?_
  rw [tsum_fintype, ← Fin.sum_univ_eq_sum_range]
  rfl

private lemma summable_norm_div_add_one_sq (B : ℝ) {g : ℕ → ℂ}
    (hg : ∀ m : ℕ, ‖g m‖ ≤ B / ((m + 1 : ℝ) ^ 2)) :
    Summable (fun m : ℕ ↦ ‖g m‖) := by
  have hinv : Summable (fun m : ℕ ↦ B * (((m + 1 : ℝ) ^ 2)⁻¹)) := by
    refine Summable.mul_left B ?_
    have h := ((Real.summable_nat_pow_inv (p := 2)).mpr (by omega)).comp_injective
      (add_left_injective 1)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hinv
  simpa only [div_eq_mul_inv] using hg m

private lemma summable_unit_pow_div_prog_sq (z : ℂ) (hz : ‖z‖ = 1) (A c : ℕ) (hA : 1 ≤ A) :
    Summable (fun m : ℕ ↦ z ^ (m + 1) / ((A * (m + 1) + c : ℂ) ^ 2)) := by
  refine (summable_norm_div_add_one_sq 1 fun m ↦ ?_).of_norm
  rw [norm_div, norm_pow, hz, one_pow, norm_pow]
  have hle : (m + 1 : ℝ) ≤ (A * (m + 1) + c : ℝ) := by
    have h1 : m + 1 ≤ A * (m + 1) + c := by
      have := Nat.mul_le_mul_right (m + 1) hA
      omega
    exact_mod_cast h1
  have hc : ((A * (m + 1) + c : ℂ)) = (((A * (m + 1) + c : ℕ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hcast : (((A * (m + 1) + c : ℕ) : ℝ)) = (A * (m + 1) + c : ℝ) := by
    push_cast; rfl
  rw [hcast]
  exact pow_le_pow_left₀ (by positivity) hle 2

/-- Adding the weight-$2$ arithmetic-progression series with numerators $i^{m+1}$ and $(-i)^{m+1}$
cancels odd indices and doubles the even-index series:
$\sum_{m=1}^\infty \frac{i^m}{(2^{l+1} m + 2j)^2}
+ \sum_{m=1}^\infty \frac{(-i)^m}{(2^{l+1} m + 2j)^2}
= \sum_{m=1}^\infty \frac{2(-1)^m}{(2^{l+2} m + 2j)^2}$. -/
theorem tsum_I_pow_div_sq_add_neg_I_pow_div_sq (l j : ℕ) :
    (∑' m : ℕ, Complex.I ^ (m + 1) / ((2 ^ (l + 1) * (m + 1) + 2 * j : ℂ) ^ 2)) +
        (∑' m : ℕ, (-Complex.I) ^ (m + 1) / ((2 ^ (l + 1) * (m + 1) + 2 * j : ℂ) ^ 2)) =
      ∑' m : ℕ, 2 * (-1 : ℂ) ^ (m + 1) / ((2 ^ (l + 2) * (m + 1) + 2 * j : ℂ) ^ 2) := by
  have hA : 1 ≤ 2 ^ (l + 1) := Nat.one_le_pow _ _ (by omega)
  have hs1 : Summable (fun m : ℕ ↦
      Complex.I ^ (m + 1) / ((2 ^ (l + 1) * (m + 1) + 2 * j : ℂ) ^ 2)) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
      summable_unit_pow_div_prog_sq Complex.I Complex.norm_I (2 ^ (l + 1)) (2 * j) hA
  have hs2 : Summable (fun m : ℕ ↦
      (-Complex.I) ^ (m + 1) / ((2 ^ (l + 1) * (m + 1) + 2 * j : ℂ) ^ 2)) := by
    have hnorm : ‖(-Complex.I : ℂ)‖ = 1 := by rw [norm_neg, Complex.norm_I]
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
      summable_unit_pow_div_prog_sq (-Complex.I) hnorm (2 ^ (l + 1)) (2 * j) hA
  rw [← hs1.tsum_add hs2]
  let g : ℕ → ℂ := fun m ↦
    Complex.I ^ (m + 1) / ((2 ^ (l + 1) * (m + 1) + 2 * j : ℂ) ^ 2) +
      (-Complex.I) ^ (m + 1) / ((2 ^ (l + 1) * (m + 1) + 2 * j : ℂ) ^ 2)
  have heven : HasSum (fun q : ℕ ↦ g (2 * q)) 0 := by
    have h0 : (fun q : ℕ ↦ g (2 * q)) = 0 := funext fun q ↦ by
      dsimp only [g, Pi.zero_apply]
      rw [← add_div, pow_add, pow_mul, Complex.I_sq, pow_one,
        pow_add (-Complex.I), pow_mul (-Complex.I), neg_sq, Complex.I_sq, pow_one,
        mul_neg, add_neg_cancel, zero_div]
    rw [h0]; exact hasSum_zero
  have hrhs : Summable (fun q : ℕ ↦
      2 * (-1 : ℂ) ^ (q + 1) / ((2 ^ (l + 2) * (q + 1) + 2 * j : ℂ) ^ 2)) := by
    have hbase : Summable (fun q : ℕ ↦
        (-1 : ℂ) ^ (q + 1) / ((2 ^ (l + 2) * (q + 1) + 2 * j : ℂ) ^ 2)) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
        summable_unit_pow_div_prog_sq (-1 : ℂ) (by simp) (2 ^ (l + 2)) (2 * j)
          (Nat.one_le_pow _ _ (by omega))
    exact (hbase.mul_left (2 : ℂ)).congr fun _ ↦ by rw [mul_div_assoc]
  have hodd_eq : (fun q : ℕ ↦ g (2 * q + 1)) =
      fun q : ℕ ↦ 2 * (-1 : ℂ) ^ (q + 1) / ((2 ^ (l + 2) * (q + 1) + 2 * j : ℂ) ^ 2) :=
    funext fun q ↦ by
      dsimp only [g]
      rw [← add_div, show 2 * q + 1 + 1 = 2 * (q + 1) by omega, pow_mul, Complex.I_sq,
        pow_mul (-Complex.I), neg_sq, Complex.I_sq, ← two_mul]
      congr 1; push_cast; rw [pow_succ' (2 : ℂ) (l + 1)]; ring
  have htotal : HasSum g
      (0 + ∑' q : ℕ, 2 * (-1 : ℂ) ^ (q + 1) / ((2 ^ (l + 2) * (q + 1) + 2 * j : ℂ) ^ 2)) := by
    refine HasSum.even_add_odd heven ?_; rw [hodd_eq]; exact hrhs.hasSum
  rw [zero_add] at htotal; exact htotal.tsum_eq

/-- Factoring $2$ out of the squared denominator identifies
$\sum_{m=1}^\infty \frac{2(-1)^m}{(2^{l+2} m + 2j)^2}$ with
$\sum_{m=1}^\infty \frac{(-1)^m / 2}{(2^{l+1} m + j)^2}$. -/
theorem tsum_two_mul_neg_one_pow_div_sq_eq (l j : ℕ) :
    (∑' m : ℕ, 2 * (-1 : ℂ) ^ (m + 1) / ((2 ^ (l + 2) * (m + 1) + 2 * j : ℂ) ^ 2)) =
      ∑' m : ℕ, ((-1 : ℂ) ^ (m + 1) / 2) / ((2 ^ (l + 1) * (m + 1) + j : ℂ) ^ 2) := by
  refine tsum_congr fun m ↦ ?_
  have hden : (2 ^ (l + 2) * (m + 1) + 2 * j : ℂ) = 2 * (2 ^ (l + 1) * (m + 1) + j : ℂ) := by
    rw [pow_succ' (2 : ℂ) (l + 1)]; ring
  rw [hden, mul_pow, ← div_div]; ring

private lemma dvd_two_pow_mul_add_sub_iff {P c r : ℕ} (hc : c < P) (hr : r < P) (q : ℕ) :
    (P : ℤ) ∣ (((P * q + r : ℕ) : ℤ) - (c : ℤ)) ↔ r = c := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ⟨q, by subst h; push_cast; ring⟩⟩
  have hsub : ((P * q + r : ℕ) : ℤ) - (c : ℤ) = (P : ℤ) * (q : ℤ) + ((r : ℤ) - (c : ℤ)) := by
    push_cast; ring
  obtain ⟨t, ht⟩ : (P : ℤ) ∣ ((r : ℤ) - (c : ℤ)) := ⟨k - (q : ℤ), by linarith⟩
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · nlinarith [show t ≤ -1 by omega]
  · omega
  · nlinarith [show 1 ≤ t by omega]

private lemma summable_bounded_div_sq {f : ℕ → ℂ} (B : ℝ) (hf : ∀ n, ‖f n‖ ≤ B) :
    Summable (fun m : ℕ ↦ f (m + 1) / ((m + 1 : ℂ) ^ 2)) := by
  refine (summable_norm_div_add_one_sq B fun m ↦ ?_).of_norm
  rw [norm_div, show ((m + 1 : ℂ) ^ 2) = (((m + 1 : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (hf (m + 1)) (by positivity)

private lemma norm_seqG1_le_one (l j m : ℕ) : ‖seqG1 l j (m : ZMod (2 ^ (l + 3)))‖ ≤ 1 := by
  rw [seqG1_natCast]; split_ifs
  · rw [norm_zpow, Complex.norm_I, one_zpow]
  · rw [norm_zero]; exact zero_le_one

private lemma norm_seqG2_le_one (l j m : ℕ) : ‖seqG2 l j (m : ZMod (2 ^ (l + 3)))‖ ≤ 1 := by
  rw [seqG2_natCast]; split_ifs
  · rw [norm_zpow, norm_neg, Complex.norm_I, one_zpow]
  · rw [norm_zero]; exact zero_le_one

private lemma norm_seqH_le_one (l j m : ℕ) : ‖seqH l j (m : ZMod (2 ^ (l + 2)))‖ ≤ 1 := by
  rw [seqH_natCast]; split_ifs
  · rw [norm_div, norm_zpow, norm_neg, norm_one, one_zpow, Complex.norm_ofNat]; norm_num
  · rw [norm_zero]; exact zero_le_one

private lemma tsum_prog_support_div_sq_eq {P c : ℕ} (hP : 0 < P) (hc : c < P)
    {F : ℕ → ℂ} (hF_bound : ∀ n, ‖F n‖ ≤ 1)
    (hF_off : ∀ q r, r < P → r ≠ c → F (P * q + r) = 0) :
    (∑' m : ℕ, F (m + 1) / ((m + 1 : ℂ) ^ 2)) =
      (if c = 0 then 0 else F c / ((c : ℂ) ^ 2)) +
        ∑' m : ℕ, F (P * (m + 1) + c) / ((P * (m + 1) + c : ℂ) ^ 2) := by
  let u : ℕ → ℂ := fun n ↦ if n = 0 then 0 else F n / ((n : ℂ) ^ 2)
  have hu_shift : (fun m : ℕ ↦ u (m + 1)) = fun m : ℕ ↦ F (m + 1) / ((m + 1 : ℂ) ^ 2) :=
    funext fun m ↦ by
      simp only [u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
        Nat.cast_one]
  have hu_sum : Summable u :=
    (summable_nat_add_iff 1).mp (hu_shift ▸ summable_bounded_div_sq 1 hF_bound)
  have htsum_u : (∑' m : ℕ, F (m + 1) / ((m + 1 : ℂ) ^ 2)) = ∑' n : ℕ, u n := by
    rw [hu_sum.tsum_eq_zero_add, hu_shift, show u 0 = 0 by simp only [u, ↓reduceIte], zero_add]
  rw [htsum_u, tsum_eq_tsum_sum_range_mul_add hP hu_sum]
  have hrow : ∀ q : ℕ, (∑ r ∈ Finset.range P, u (P * q + r)) = u (P * q + c) := fun q ↦ by
    refine Finset.sum_eq_single c (fun r hr hne ↦ ?_)
      (fun hnot ↦ (hnot (Finset.mem_range.mpr hc)).elim)
    dsimp only [u]; split_ifs with h0; · rfl
    rw [hF_off q r (Finset.mem_range.mp hr) hne, zero_div]
  simp_rw [hrow]
  have hq_sum : Summable (fun q : ℕ ↦ u (P * q + c)) :=
    hu_sum.comp_injective fun a b h ↦ Nat.eq_of_mul_eq_mul_left hP (Nat.add_right_cancel h)
  rw [hq_sum.tsum_eq_zero_add]; congr 1
  · dsimp only [u]; rw [Nat.mul_zero, zero_add]
  · refine tsum_congr fun m ↦ ?_
    have hpos : P * (m + 1) + c ≠ 0 := by positivity
    simp only [u, hpos, ↓reduceIte]; push_cast; rfl

private lemma tsum_seqG1_div_sq_eq {l j : ℕ} (hj : j < 2 ^ l) :
    (∑' m : ℕ, seqG1 l j (m + 1 : ℕ) / ((m + 1 : ℂ) ^ 2)) =
      (if j = 0 then 0 else 1 / ((2 * j : ℂ) ^ 2)) +
        ∑' m : ℕ, Complex.I ^ (m + 1) / ((2 ^ (l + 1) * (m + 1) + 2 * j : ℂ) ^ 2) := by
  have h2j : 2 * j < 2 ^ (l + 1) := by rw [pow_succ']; omega
  rw [tsum_prog_support_div_sq_eq (by positivity) h2j (norm_seqG1_le_one l j) fun q r hr hne ↦ by
    rw [seqG1_natCast]
    have hndvd : ¬ ((2 ^ (l + 1) : ℤ) ∣ (((2 ^ (l + 1) * q + r : ℕ) : ℤ) - 2 * (j : ℤ))) := by
      rw [show (2 * (j : ℤ)) = ((2 * j : ℕ) : ℤ) by push_cast; rfl]
      exact mt (dvd_two_pow_mul_add_sub_iff h2j hr q).mp hne
    simp only [hndvd, ↓reduceIte]]
  congr 1
  · by_cases hj0 : j = 0
    · subst hj0; simp only [mul_zero, ↓reduceIte]
    · have h2j_ne : 2 * j ≠ 0 := by omega
      have heval := seqG1_two_pow_mul_add_two_mul l j 0
      rw [Nat.mul_zero, zero_add, pow_zero] at heval
      simp only [hj0, h2j_ne, ↓reduceIte, heval]; push_cast; rfl
  · exact tsum_congr fun m ↦ by rw [seqG1_two_pow_mul_add_two_mul]; push_cast; rfl

private lemma tsum_seqG2_div_sq_eq {l j : ℕ} (hj : j < 2 ^ l) :
    (∑' m : ℕ, seqG2 l j (m + 1 : ℕ) / ((m + 1 : ℂ) ^ 2)) =
      (if j = 0 then 0 else 1 / ((2 * j : ℂ) ^ 2)) +
        ∑' m : ℕ, (-Complex.I) ^ (m + 1) / ((2 ^ (l + 1) * (m + 1) + 2 * j : ℂ) ^ 2) := by
  have h2j : 2 * j < 2 ^ (l + 1) := by rw [pow_succ']; omega
  rw [tsum_prog_support_div_sq_eq (by positivity) h2j (norm_seqG2_le_one l j) fun q r hr hne ↦ by
    rw [seqG2_natCast]
    have hndvd : ¬ ((2 ^ (l + 1) : ℤ) ∣ (((2 ^ (l + 1) * q + r : ℕ) : ℤ) - 2 * (j : ℤ))) := by
      rw [show (2 * (j : ℤ)) = ((2 * j : ℕ) : ℤ) by push_cast; rfl]
      exact mt (dvd_two_pow_mul_add_sub_iff h2j hr q).mp hne
    simp only [hndvd, ↓reduceIte]]
  congr 1
  · by_cases hj0 : j = 0
    · subst hj0; simp only [mul_zero, ↓reduceIte]
    · have h2j_ne : 2 * j ≠ 0 := by omega
      have heval := seqG2_two_pow_mul_add_two_mul l j 0
      rw [Nat.mul_zero, zero_add, pow_zero] at heval
      simp only [hj0, h2j_ne, ↓reduceIte, heval]; push_cast; rfl
  · exact tsum_congr fun m ↦ by rw [seqG2_two_pow_mul_add_two_mul]; push_cast; rfl

private lemma tsum_seqH_div_sq_eq {l j : ℕ} (hj : j < 2 ^ l) :
    (∑' m : ℕ, seqH l j (m + 1 : ℕ) / ((m + 1 : ℂ) ^ 2)) =
      (if j = 0 then 0 else ((1 : ℂ) / 2) / ((j : ℂ) ^ 2)) +
        ∑' m : ℕ, ((-1 : ℂ) ^ (m + 1) / 2) / ((2 ^ (l + 1) * (m + 1) + j : ℂ) ^ 2) := by
  have hjP : j < 2 ^ (l + 1) := by rw [pow_succ']; omega
  rw [tsum_prog_support_div_sq_eq (by positivity) hjP (norm_seqH_le_one l j) fun q r hr hne ↦ by
    rw [seqH_natCast]
    have hndvd : ¬ ((2 ^ (l + 1) : ℤ) ∣ (((2 ^ (l + 1) * q + r : ℕ) : ℤ) - (j : ℤ))) :=
      mt (dvd_two_pow_mul_add_sub_iff hjP hr q).mp hne
    simp only [hndvd, ↓reduceIte]]
  congr 1
  · by_cases hj0 : j = 0
    · subst hj0; simp only [↓reduceIte]
    · have heval := seqH_two_pow_mul_add l j 0
      rw [Nat.mul_zero, zero_add, pow_zero] at heval
      simp only [hj0, ↓reduceIte, heval]
  · exact tsum_congr fun m ↦ by rw [seqH_two_pow_mul_add]; push_cast; rfl

/-- For every $j < 2^l$, the weight-$2$ Dirichlet series of `seqG1 l j` and `seqG2 l j` sum to
that of `seqH l j`:
$\sum_{m=1}^\infty \frac{g_{j1}(m)}{m^2} + \sum_{m=1}^\infty \frac{g_{j2}(m)}{m^2}
= \sum_{m=1}^\infty \frac{h_j(m)}{m^2}$. -/
theorem tsum_seqG1_add_tsum_seqG2_eq_tsum_seqH {l j : ℕ} (hj : j < 2 ^ l) :
    (∑' m : ℕ, seqG1 l j (m + 1 : ℕ) / ((m + 1 : ℂ) ^ 2)) +
        (∑' m : ℕ, seqG2 l j (m + 1 : ℕ) / ((m + 1 : ℂ) ^ 2)) =
      ∑' m : ℕ, seqH l j (m + 1 : ℕ) / ((m + 1 : ℂ) ^ 2) := by
  rw [tsum_seqG1_div_sq_eq hj, tsum_seqG2_div_sq_eq hj, tsum_seqH_div_sq_eq hj, add_add_add_comm,
    tsum_I_pow_div_sq_add_neg_I_pow_div_sq, tsum_two_mul_neg_one_pow_div_sq_eq]
  congr 1
  split_ifs
  · rw [add_zero]
  · rw [mul_pow, ← div_div]; ring

/-- The $j$-th periodic cancellation component
$g_{j1}(x) + g_{j2}(x) - h_j(x \bmod 2^{l+2})$ on $\mathbb{Z}/2^{l+3}\mathbb{Z}$. -/
noncomputable def seqDiff (l j : ℕ) (x : ZMod (2 ^ (l + 3))) : ℂ :=
  seqG1 l j x + seqG2 l j x -
    seqH l j (ZMod.castHom (pow_dvd_pow 2 (by omega : l + 2 ≤ l + 3)) (ZMod (2 ^ (l + 2))) x)

/-- Definitional expansion of `seqDiff`. -/
theorem seqDiff_def (l j : ℕ) (x : ZMod (2 ^ (l + 3))) :
    seqDiff l j x =
      seqG1 l j x + seqG2 l j x -
        seqH l j (ZMod.castHom (pow_dvd_pow 2 (by omega : l + 2 ≤ l + 3))
          (ZMod (2 ^ (l + 2))) x) := by
  rfl

/-- Evaluation of `seqDiff l j` on a natural number $m \in \mathbb{N}$, simplifying the modular
projection to $\mathbb{Z}/2^{l+2}\mathbb{Z}$. -/
theorem seqDiff_natCast (l j m : ℕ) :
    seqDiff l j (m : ZMod (2 ^ (l + 3))) =
      seqG1 l j (m : ZMod (2 ^ (l + 3))) + seqG2 l j (m : ZMod (2 ^ (l + 3))) -
        seqH l j (m : ZMod (2 ^ (l + 2))) := by
  rw [seqDiff_def, map_natCast]

private lemma summable_periodic_div_sq {P : ℕ} [NeZero P] (f : ZMod P → ℂ) :
    Summable (fun m : ℕ ↦ f (m + 1 : ℕ) / ((m + 1 : ℂ) ^ 2)) := by
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y : ZMod P ↦ ‖f y‖)
  exact summable_bounded_div_sq B fun n ↦
    Finset.le_sup' (fun y : ZMod P ↦ ‖f y‖) (Finset.mem_univ (n : ZMod P))

private def strictAntiFinOneNatEquiv : {x : Fin 1 → ℕ // StrictAnti x} ≃ ℕ where
  toFun x := x.1 0
  invFun m := ⟨fun _ ↦ m, fun a b hab ↦ absurd (Subsingleton.elim a b) hab.ne⟩
  left_inv x := Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i])
  right_inv _ := rfl

private lemma multipleLStar_two_eq_tsum {P : ℕ} [NeZero P] (f : ZMod P → ℂ) :
    multipleLStar ![2] ![f] = ∑' m : ℕ, f (m + 1 : ℕ) / ((m + 1 : ℂ) ^ 2) := by
  have hk : ∀ i : Fin 1, (1 : ℤ) ≤ (![2] : Fin 1 → ℤ) i := fun i ↦ by
    rw [Fin.eq_zero i]
    decide
  rw [multipleLStar_eq_tsum_of_ge_two (by omega : 0 < 1) (by decide) hk ![f],
    ← strictAntiFinOneNatEquiv.symm.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [multipleLStarTerm_def, Fin.prod_univ_one]
  simp only [strictAntiFinOneNatEquiv, Equiv.coe_fn_symm_mk, Fin.isValue, Matrix.cons_val_zero,
    Nat.cast_add, Nat.cast_one, zpow_ofNat]

/-- For every $j < 2^l$, the weight-$2$ Dirichlet series of `seqDiff l j` vanishes identically:
$\sum_{m=1}^\infty \frac{g_{j1}(m) + g_{j2}(m) - h_j(m)}{m^2} = 0$. -/
theorem tsum_seqDiff_div_sq_eq_zero {l j : ℕ} (hj : j < 2 ^ l) :
    (∑' m : ℕ, seqDiff l j (m + 1 : ℕ) / ((m + 1 : ℂ) ^ 2)) = 0 := by
  have hsG1 : Summable (fun m : ℕ ↦ seqG1 l j (m + 1 : ℕ) / ((m + 1 : ℂ) ^ 2)) :=
    summable_periodic_div_sq (seqG1 l j)
  have hsG2 : Summable (fun m : ℕ ↦ seqG2 l j (m + 1 : ℕ) / ((m + 1 : ℂ) ^ 2)) :=
    summable_periodic_div_sq (seqG2 l j)
  have hsH : Summable (fun m : ℕ ↦ seqH l j (m + 1 : ℕ) / ((m + 1 : ℂ) ^ 2)) :=
    summable_periodic_div_sq (seqH l j)
  have hterm : (fun m : ℕ ↦ seqDiff l j (m + 1 : ℕ) / ((m + 1 : ℂ) ^ 2)) =
      fun m : ℕ ↦
        (seqG1 l j (m + 1 : ℕ) / ((m + 1 : ℂ) ^ 2) +
          seqG2 l j (m + 1 : ℕ) / ((m + 1 : ℂ) ^ 2)) -
        seqH l j (m + 1 : ℕ) / ((m + 1 : ℂ) ^ 2) := by
    ext m
    rw [seqDiff_natCast]
    ring
  rw [hterm, (hsG1.add hsG2).tsum_sub hsH, hsG1.tsum_add hsG2,
    tsum_seqG1_add_tsum_seqG2_eq_tsum_seqH hj, sub_self]

/-- For every $j < 2^l$, the depth-$1$ multiple $L$-value $L_\ast(2; g_{j1} + g_{j2} - h_j)$
equals $0$. -/
theorem multipleLStar_two_seqDiff_eq_zero {l j : ℕ} (hj : j < 2 ^ l) :
    multipleLStar ![2] ![seqDiff l j] = 0 := by
  rw [multipleLStar_two_eq_tsum, tsum_seqDiff_div_sq_eq_zero hj]

/-- For every $l \in \mathbb{N}$, the weight-$2$ Dirichlet series of `seqF2 l` vanishes:
$\sum_{m=1}^\infty \frac{f_2(m)}{m^2} = 0$. -/
theorem tsum_seqF2_div_sq_eq_zero (l : ℕ) :
    (∑' m : ℕ, seqF2 l (m + 1 : ℕ) / ((m + 1 : ℂ) ^ 2)) = 0 := by
  have hterm : (fun m : ℕ ↦ seqF2 l (m + 1 : ℕ) / ((m + 1 : ℂ) ^ 2)) =
      fun m : ℕ ↦ ∑ j ∈ Finset.range (2 ^ l),
        (-1 : ℂ) ^ thueMorseSeq j * (seqDiff l j (m + 1 : ℕ) / ((m + 1 : ℂ) ^ 2)) := by
    ext m
    rw [seqF2_natCast, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [seqDiff_natCast, mul_div_assoc]
  have hsum : HasSum
      (fun m : ℕ ↦ ∑ j ∈ Finset.range (2 ^ l),
        (-1 : ℂ) ^ thueMorseSeq j * (seqDiff l j (m + 1 : ℕ) / ((m + 1 : ℂ) ^ 2)))
      (∑ j ∈ Finset.range (2 ^ l),
        ∑' m : ℕ, (-1 : ℂ) ^ thueMorseSeq j * (seqDiff l j (m + 1 : ℕ) / ((m + 1 : ℂ) ^ 2))) :=
    hasSum_sum fun j _ ↦ ((summable_periodic_div_sq (seqDiff l j)).mul_left _).hasSum
  rw [hterm, hsum.tsum_eq]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [tsum_mul_left, tsum_seqDiff_div_sq_eq_zero (Finset.mem_range.mp hj), mul_zero]

/-- For every $l \in \mathbb{N}$, the depth-$1$ multiple $L$-value $L_\ast(2; f_2)$ equals $0$. -/
theorem multipleLStar_two_seqF2_eq_zero (l : ℕ) :
    multipleLStar ![2] ![seqF2 l] = 0 := by
  rw [multipleLStar_two_eq_tsum, tsum_seqF2_div_sq_eq_zero]

/-- Finite-sum-to-tail identity for `seqF2 l`: for every $l \in \mathbb{N}$ and $N \ge 1$,
$\sum_{m=1}^{2^{l+3} N - 1} \frac{f_2(m)}{m^2}
= -\sum_{r=0}^\infty \frac{f_2(2^{l+3} N + r)}{(2^{l+3} N + r)^2}$. -/
theorem sum_Icc_seqF2_div_sq_eq_neg_tail (l : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ m ∈ Finset.Icc 1 (2 ^ (l + 3) * N - 1), seqF2 l m / ((m : ℂ) ^ 2)) =
      -∑' r : ℕ, seqF2 l (2 ^ (l + 3) * N + r : ℕ) / ((2 ^ (l + 3) * N + r : ℂ) ^ 2) := by
  let M : ℕ := 2 ^ (l + 3) * N - 1
  have hM1 : M + 1 = 2 ^ (l + 3) * N := by
    have hpos : 1 ≤ 2 ^ (l + 3) * N := Nat.mul_pos (by positivity) hN
    omega
  have hrange : (∑ m ∈ Finset.Icc 1 M, seqF2 l m / ((m : ℂ) ^ 2)) =
      ∑ k ∈ Finset.range M, seqF2 l (k + 1 : ℕ) / ((k + 1 : ℂ) ^ 2) := by
    have hmap : Finset.Icc 1 M = (Finset.range M).map ⟨(· + 1), add_left_injective 1⟩ := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_range]
      exact ⟨fun hx ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨a, _, ha⟩ ↦ by omega⟩
    rw [hmap, Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, Nat.cast_add, Nat.cast_one]
  let g : ℕ → ℂ := fun k ↦ seqF2 l (k + 1 : ℕ) / ((k + 1 : ℂ) ^ 2)
  have hs : Summable g := summable_periodic_div_sq (seqF2 l)
  have hsplit : (∑ k ∈ Finset.range M, g k) + ∑' r : ℕ, g (r + M) = 0 := by
    rw [hs.sum_add_tsum_nat_add M]
    exact tsum_seqF2_div_sq_eq_zero l
  have htail : (∑' r : ℕ, g (r + M)) =
      ∑' r : ℕ, seqF2 l (2 ^ (l + 3) * N + r : ℕ) / ((2 ^ (l + 3) * N + r : ℂ) ^ 2) := by
    refine tsum_congr fun r ↦ ?_
    dsimp only [g]
    have hidx : r + M + 1 = 2 ^ (l + 3) * N + r := by omega
    have hden : ((r + M : ℕ) + 1 : ℂ) = (2 ^ (l + 3) * N + r : ℂ) := by
      rw [show ((r + M : ℕ) + 1 : ℂ) = ((r + M + 1 : ℕ) : ℂ) by push_cast; ring, hidx]
      push_cast
      rfl
    rw [hidx, hden]
  rw [hrange, ← htail]
  exact eq_neg_of_add_eq_zero_left hsplit

end WeightTwoCancellation

/-! ### Tail Decomposition, Prouhet Moment Cancellation, and $O(N^{-(l+2)})$ Bounds -/

section TailBounds

/-- First component $H(N)$ of the weight-$2$ tail at cutoff $2^{l+3} N$:
$-\sum_{r=0}^\infty \left(\sum_{j=0}^{2^l-1} (-1)^{t_j} h_j(2^{l+3} N + r)\right)
\frac{1}{(2^{l+3} N + r)^2}$. -/
noncomputable def tailH (l N : ℕ) : ℂ :=
  -∑' r : ℕ,
    (∑ j ∈ Finset.range (2 ^ l),
      (-1 : ℂ) ^ thueMorseSeq j * seqH l j (2 ^ (l + 3) * N + r : ℕ)) /
      ((2 ^ (l + 3) * N + r : ℂ) ^ 2)

/-- Definitional expansion of `tailH`. -/
theorem tailH_def (l N : ℕ) :
    tailH l N =
      -∑' r : ℕ,
        (∑ j ∈ Finset.range (2 ^ l),
          (-1 : ℂ) ^ thueMorseSeq j * seqH l j (2 ^ (l + 3) * N + r : ℕ)) /
          ((2 ^ (l + 3) * N + r : ℂ) ^ 2) := by
  rfl

/-- Second component $G_1(N)$ of the weight-$2$ tail at cutoff $2^{l+3} N$:
$\sum_{r=0}^\infty \left(\sum_{j=0}^{2^l-1} (-1)^{t_j} g_{j1}(2^{l+3} N + r)\right)
\frac{1}{(2^{l+3} N + r)^2}$. -/
noncomputable def tailG1 (l N : ℕ) : ℂ :=
  ∑' r : ℕ,
    (∑ j ∈ Finset.range (2 ^ l),
      (-1 : ℂ) ^ thueMorseSeq j * seqG1 l j (2 ^ (l + 3) * N + r : ℕ)) /
      ((2 ^ (l + 3) * N + r : ℂ) ^ 2)

/-- Definitional expansion of `tailG1`. -/
theorem tailG1_def (l N : ℕ) :
    tailG1 l N =
      ∑' r : ℕ,
        (∑ j ∈ Finset.range (2 ^ l),
          (-1 : ℂ) ^ thueMorseSeq j * seqG1 l j (2 ^ (l + 3) * N + r : ℕ)) /
          ((2 ^ (l + 3) * N + r : ℂ) ^ 2) := by
  rfl

/-- Third component $G_2(N)$ of the weight-$2$ tail at cutoff $2^{l+3} N$:
$\sum_{r=0}^\infty \left(\sum_{j=0}^{2^l-1} (-1)^{t_j} g_{j2}(2^{l+3} N + r)\right)
\frac{1}{(2^{l+3} N + r)^2}$. -/
noncomputable def tailG2 (l N : ℕ) : ℂ :=
  ∑' r : ℕ,
    (∑ j ∈ Finset.range (2 ^ l),
      (-1 : ℂ) ^ thueMorseSeq j * seqG2 l j (2 ^ (l + 3) * N + r : ℕ)) /
      ((2 ^ (l + 3) * N + r : ℂ) ^ 2)

/-- Definitional expansion of `tailG2`. -/
theorem tailG2_def (l N : ℕ) :
    tailG2 l N =
      ∑' r : ℕ,
        (∑ j ∈ Finset.range (2 ^ l),
          (-1 : ℂ) ^ thueMorseSeq j * seqG2 l j (2 ^ (l + 3) * N + r : ℕ)) /
          ((2 ^ (l + 3) * N + r : ℂ) ^ 2) := by
  rfl

private lemma summable_shifted_bounded_div_sq {f : ℕ → ℂ} (B : ℝ) (hf : ∀ n, ‖f n‖ ≤ B)
    (M : ℕ) :
    Summable (fun r : ℕ ↦ f (M + r) / ((M + r : ℂ) ^ 2)) := by
  rw [← summable_nat_add_iff 1]
  refine (summable_norm_div_add_one_sq (max B 0) fun r ↦ ?_).of_norm
  rw [norm_div, norm_pow]
  have hc : ((M : ℂ) + (r + 1 : ℕ)) = ((M + (r + 1) : ℕ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.norm_natCast]
  have hle : (r + 1 : ℝ) ^ 2 ≤ ((M + (r + 1) : ℕ) : ℝ) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    exact_mod_cast (by omega : r + 1 ≤ M + (r + 1))
  calc
    ‖f (M + (r + 1))‖ / (((M + (r + 1) : ℕ) : ℝ) ^ 2) ≤
        max B 0 / (((M + (r + 1) : ℕ) : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right ((hf _).trans (le_max_left B 0)) (by positivity)
    _ ≤ max B 0 / ((r + 1 : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (le_max_right B 0) (by positivity) hle

private lemma norm_sum_thueMorse_mul_le (l : ℕ) {f : ℕ → ℕ → ℂ} (hf : ∀ j n, ‖f j n‖ ≤ 1)
    (n : ℕ) :
    ‖∑ j ∈ Finset.range (2 ^ l), (-1 : ℂ) ^ thueMorseSeq j * f j n‖ ≤ (2 ^ l : ℝ) := by
  calc
    ‖∑ j ∈ Finset.range (2 ^ l), (-1 : ℂ) ^ thueMorseSeq j * f j n‖ ≤
        ∑ j ∈ Finset.range (2 ^ l), ‖(-1 : ℂ) ^ thueMorseSeq j * f j n‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (2 ^ l), (1 : ℝ) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact hf j n
    _ = (2 ^ l : ℝ) := by simp

/-- Decomposition of the weight-$2$ tail of `seqF2 l` into `tailH l N + tailG1 l N + tailG2 l N`. -/
theorem tail_seqF2_eq_tailH_add_tailG1_add_tailG2 (l N : ℕ) :
    (∑' r : ℕ, seqF2 l (2 ^ (l + 3) * N + r : ℕ) / ((2 ^ (l + 3) * N + r : ℂ) ^ 2)) =
      tailH l N + tailG1 l N + tailG2 l N := by
  have hs : ∀ f : ℕ → ℕ → ℂ, (∀ j n, ‖f j n‖ ≤ 1) →
      Summable (fun r : ℕ ↦ (∑ j ∈ Finset.range (2 ^ l),
        (-1 : ℂ) ^ thueMorseSeq j * f j (2 ^ (l + 3) * N + r)) /
        ((2 ^ (l + 3) * N + r : ℂ) ^ 2)) := fun f hf ↦ by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      summable_shifted_bounded_div_sq (2 ^ l : ℝ) (norm_sum_thueMorse_mul_le l hf) (2 ^ (l + 3) * N)
  have hsH := hs (fun j n ↦ seqH l j n) (norm_seqH_le_one l)
  have hsG1 := hs (fun j n ↦ seqG1 l j n) (norm_seqG1_le_one l)
  have hsG2 := hs (fun j n ↦ seqG2 l j n) (norm_seqG2_le_one l)
  rw [tailH_def, tailG1_def, tailG2_def, ← tsum_neg, ← hsH.neg.tsum_add hsG1,
    ← (hsH.neg.add hsG1).tsum_add hsG2]
  refine tsum_congr fun r ↦ ?_
  rw [seqF2_natCast]
  have hnum :
      (∑ j ∈ Finset.range (2 ^ l), (-1 : ℂ) ^ thueMorseSeq j *
        (seqG1 l j (2 ^ (l + 3) * N + r : ℕ) + seqG2 l j (2 ^ (l + 3) * N + r : ℕ) -
          seqH l j (2 ^ (l + 3) * N + r : ℕ))) =
      -(∑ j ∈ Finset.range (2 ^ l), (-1 : ℂ) ^ thueMorseSeq j *
          seqH l j (2 ^ (l + 3) * N + r : ℕ)) +
        (∑ j ∈ Finset.range (2 ^ l), (-1 : ℂ) ^ thueMorseSeq j *
          seqG1 l j (2 ^ (l + 3) * N + r : ℕ)) +
        (∑ j ∈ Finset.range (2 ^ l), (-1 : ℂ) ^ thueMorseSeq j *
          seqG2 l j (2 ^ (l + 3) * N + r : ℕ)) := by
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
  rw [hnum]; ring

private lemma tsum_tail_prog_support_div_sq_eq {P c K : ℕ} (hP : 0 < P) (hc : c < P)
    {F : ℕ → ℂ} (hF_bound : ∀ n, ‖F n‖ ≤ 1)
    (hF_off : ∀ q r, r < P → r ≠ c → F (P * q + r) = 0) :
    (∑' r : ℕ, F (P * K + r) / ((P * K + r : ℂ) ^ 2)) =
      ∑' q : ℕ, F (P * (K + q) + c) / ((P * (K + q) + c : ℂ) ^ 2) := by
  let g : ℕ → ℂ := fun r ↦ F (P * K + r) / ((P * K + r : ℂ) ^ 2)
  have hg : Summable g := by
    simpa only [g, Nat.cast_mul] using summable_shifted_bounded_div_sq 1 hF_bound (P * K)
  change (∑' r : ℕ, g r) = _
  rw [tsum_eq_tsum_sum_range_mul_add hP hg]
  refine tsum_congr fun q ↦ ?_
  have hsingle : (∑ s ∈ Finset.range P, g (P * q + s)) = g (P * q + c) := by
    refine Finset.sum_eq_single c (fun s hs hne ↦ ?_)
      (fun hnot ↦ (hnot (Finset.mem_range.mpr hc)).elim)
    dsimp only [g]
    rw [show P * K + (P * q + s) = P * (K + q) + s by ring,
      hF_off (K + q) s (Finset.mem_range.mp hs) hne, zero_div]
  rw [hsingle]; dsimp only [g]
  rw [show P * K + (P * q + c) = P * (K + q) + c by ring,
    show ((P : ℂ) * (K : ℂ) + ((P * q + c : ℕ) : ℂ)) =
      ((P : ℂ) * ((K + q : ℕ) : ℂ) + (c : ℂ)) by push_cast; ring]
  push_cast; rfl

private lemma tail_prog_sum_eq_tsum (l N : ℕ) (w : ℕ → ℂ) (hw : ∀ m, ‖w m‖ ≤ 1)
    (c : ℕ → ℕ) (hc : ∀ j < 2 ^ l, c j < 2 ^ (l + 1))
    (G : ℕ → ℕ → ℂ) (hG_norm : ∀ j n, ‖G j n‖ ≤ 1)
    (hG_off : ∀ j < 2 ^ l, ∀ q r, r < 2 ^ (l + 1) → r ≠ c j → G j (2 ^ (l + 1) * q + r) = 0)
    (hG_on : ∀ j m, G j (2 ^ (l + 1) * m + c j) = w m) :
    (∑' r : ℕ, (∑ j ∈ Finset.range (2 ^ l), (-1 : ℂ) ^ thueMorseSeq j * G j (2 ^ (l + 3) * N + r)) /
        ((2 ^ (l + 3) * N + r : ℂ) ^ 2)) =
      ∑' q : ℕ, w (4 * N + q) * ∑ j ∈ Finset.range (2 ^ l),
        (-1 : ℂ) ^ thueMorseSeq j / ((2 ^ (l + 1) * (4 * N + q) + c j : ℂ) ^ 2) := by
  have hP : 0 < 2 ^ (l + 1) := by positivity
  have hPK : 2 ^ (l + 3) * N = 2 ^ (l + 1) * (4 * N) := by ring
  have hPKc : (2 ^ (l + 3) * (N : ℂ)) = ((2 ^ (l + 1) : ℕ) : ℂ) * ((4 * N : ℕ) : ℂ) := by
    push_cast; ring
  have hF_lhs : (fun r : ℕ ↦
      (∑ j ∈ Finset.range (2 ^ l), (-1 : ℂ) ^ thueMorseSeq j * G j (2 ^ (l + 3) * N + r)) /
        ((2 ^ (l + 3) * N + r : ℂ) ^ 2)) =
      fun r : ℕ ↦ ∑ j ∈ Finset.range (2 ^ l), (-1 : ℂ) ^ thueMorseSeq j *
        (G j (2 ^ (l + 1) * (4 * N) + r) /
          ((((2 ^ (l + 1) : ℕ) : ℂ) * ((4 * N : ℕ) : ℂ) + (r : ℂ)) ^ 2)) := funext fun r ↦ by
    rw [Finset.sum_div, hPK, hPKc]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_div_assoc]
  have hs_lhs : ∀ j ∈ Finset.range (2 ^ l),
      Summable (fun r : ℕ ↦ (-1 : ℂ) ^ thueMorseSeq j * (G j (2 ^ (l + 1) * (4 * N) + r) /
        ((((2 ^ (l + 1) : ℕ) : ℂ) * ((4 * N : ℕ) : ℂ) + (r : ℂ)) ^ 2))) := fun j _ ↦ by
    refine Summable.mul_left _ ?_
    simpa only [Nat.cast_mul] using summable_shifted_bounded_div_sq 1 (hG_norm j)
      (2 ^ (l + 1) * (4 * N))
  rw [hF_lhs, (hasSum_sum fun j hj ↦ (hs_lhs j hj).hasSum).tsum_eq]
  have hs_rhs : ∀ j ∈ Finset.range (2 ^ l),
      Summable (fun q : ℕ ↦ (-1 : ℂ) ^ thueMorseSeq j *
        (w (4 * N + q) / ((2 ^ (l + 1) * (4 * N + q) + c j : ℂ) ^ 2))) := fun j _ ↦ by
    refine Summable.mul_left _ ?_
    rw [← summable_nat_add_iff 1]
    refine (summable_norm_div_add_one_sq 1 fun q ↦ ?_).of_norm
    rw [norm_div, norm_pow, show (2 ^ (l + 1) * (4 * (N : ℂ) + ((q + 1 : ℕ) : ℂ)) + (c j : ℂ)) =
        ((2 ^ (l + 1) * (4 * N + (q + 1)) + c j : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    have hden : (q + 1 : ℝ) ^ 2 ≤ ((2 ^ (l + 1) * (4 * N + (q + 1)) + c j : ℕ) : ℝ) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have h2 : 4 * N + (q + 1) ≤ 2 ^ (l + 1) * (4 * N + (q + 1)) :=
        Nat.le_mul_of_pos_left _ (by positivity)
      exact_mod_cast (by omega : q + 1 ≤ 2 ^ (l + 1) * (4 * N + (q + 1)) + c j)
    exact (div_le_div_of_nonneg_right (hw _) (by positivity)).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) hden)
  have hF_rhs : (fun q : ℕ ↦ w (4 * N + q) * ∑ j ∈ Finset.range (2 ^ l),
      (-1 : ℂ) ^ thueMorseSeq j / ((2 ^ (l + 1) * (4 * N + q) + c j : ℂ) ^ 2)) =
      fun q : ℕ ↦ ∑ j ∈ Finset.range (2 ^ l), (-1 : ℂ) ^ thueMorseSeq j *
        (w (4 * N + q) / ((2 ^ (l + 1) * (4 * N + q) + c j : ℂ) ^ 2)) := funext fun q ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hF_rhs, (hasSum_sum fun j hj ↦ (hs_rhs j hj).hasSum).tsum_eq]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [tsum_mul_left, tsum_mul_left]; congr 1
  have hjlt : j < 2 ^ l := Finset.mem_range.mp hj
  rw [tsum_tail_prog_support_div_sq_eq (K := 4 * N) hP (hc j hjlt) (hG_norm j) (hG_off j hjlt)]
  exact tsum_congr fun q ↦ by rw [hG_on]; push_cast; rfl

/-- Compressed progression representation of `tailH l N` starting at $4N$:
$H(N) = -\sum_{q=0}^\infty \frac{(-1)^{4N+q}}{2}
\sum_{j=0}^{2^l-1} \frac{(-1)^{t_j}}{(2^{l+1}(4N+q) + j)^2}$. -/
theorem tailH_eq_tsum (l N : ℕ) :
    tailH l N = -∑' q : ℕ, ((-1 : ℂ) ^ (4 * N + q) / 2) * ∑ j ∈ Finset.range (2 ^ l),
      (-1 : ℂ) ^ thueMorseSeq j / ((2 ^ (l + 1) * (4 * N + q) + j : ℂ) ^ 2) := by
  rw [tailH_def]; congr 1
  refine tail_prog_sum_eq_tsum l N (fun m ↦ (-1 : ℂ) ^ m / 2)
    (fun m ↦ by rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_ofNat]; norm_num)
    (fun j ↦ j) (fun j hj ↦ by rw [pow_succ']; omega) (fun j n ↦ seqH l j n)
    (norm_seqH_le_one l) (fun j hj q r hr hne ↦ ?_) (seqH_two_pow_mul_add l)
  rw [seqH_natCast]; have hjP : j < 2 ^ (l + 1) := by rw [pow_succ']; omega
  have hndvd : ¬ ((2 ^ (l + 1) : ℤ) ∣ (((2 ^ (l + 1) * q + r : ℕ) : ℤ) - (j : ℤ))) :=
    mt (dvd_two_pow_mul_add_sub_iff hjP hr q).mp hne
  simp only [hndvd, ↓reduceIte]

/-- Compressed progression representation of `tailG1 l N` starting at $4N$:
$G_1(N) = \sum_{q=0}^\infty i^{4N+q}
\sum_{j=0}^{2^l-1} \frac{(-1)^{t_j}}{(2^{l+1}(4N+q) + 2j)^2}$. -/
theorem tailG1_eq_tsum (l N : ℕ) :
    tailG1 l N = ∑' q : ℕ, Complex.I ^ (4 * N + q) * ∑ j ∈ Finset.range (2 ^ l),
      (-1 : ℂ) ^ thueMorseSeq j / ((2 ^ (l + 1) * (4 * N + q) + 2 * j : ℂ) ^ 2) := by
  rw [tailG1_def]
  have h := tail_prog_sum_eq_tsum l N (fun m ↦ Complex.I ^ m)
    (fun m ↦ by rw [norm_pow, Complex.norm_I, one_pow]) (fun j ↦ 2 * j)
    (fun j hj ↦ by rw [pow_succ']; omega) (fun j n ↦ seqG1 l j n) (norm_seqG1_le_one l)
    (fun j hj q r hr hne ↦ by
      rw [seqG1_natCast]; have h2jP : 2 * j < 2 ^ (l + 1) := by rw [pow_succ']; omega
      have hndvd : ¬ ((2 ^ (l + 1) : ℤ) ∣ (((2 ^ (l + 1) * q + r : ℕ) : ℤ) - 2 * (j : ℤ))) := by
        rw [show (2 * (j : ℤ)) = ((2 * j : ℕ) : ℤ) by push_cast; rfl]
        exact mt (dvd_two_pow_mul_add_sub_iff h2jP hr q).mp hne
      simp only [hndvd, ↓reduceIte]) (seqG1_two_pow_mul_add_two_mul l)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

/-- Compressed progression representation of `tailG2 l N` starting at $4N$:
$G_2(N) = \sum_{q=0}^\infty (-i)^{4N+q}
\sum_{j=0}^{2^l-1} \frac{(-1)^{t_j}}{(2^{l+1}(4N+q) + 2j)^2}$. -/
theorem tailG2_eq_tsum (l N : ℕ) :
    tailG2 l N = ∑' q : ℕ, (-Complex.I) ^ (4 * N + q) * ∑ j ∈ Finset.range (2 ^ l),
      (-1 : ℂ) ^ thueMorseSeq j / ((2 ^ (l + 1) * (4 * N + q) + 2 * j : ℂ) ^ 2) := by
  rw [tailG2_def]
  have h := tail_prog_sum_eq_tsum l N (fun m ↦ (-Complex.I) ^ m)
    (fun m ↦ by rw [norm_pow, norm_neg, Complex.norm_I, one_pow]) (fun j ↦ 2 * j)
    (fun j hj ↦ by rw [pow_succ']; omega) (fun j n ↦ seqG2 l j n) (norm_seqG2_le_one l)
    (fun j hj q r hr hne ↦ by
      rw [seqG2_natCast]; have h2jP : 2 * j < 2 ^ (l + 1) := by rw [pow_succ']; omega
      have hndvd : ¬ ((2 ^ (l + 1) : ℤ) ∣ (((2 ^ (l + 1) * q + r : ℕ) : ℤ) - 2 * (j : ℤ))) := by
        rw [show (2 * (j : ℤ)) = ((2 * j : ℕ) : ℤ) by push_cast; rfl]
        exact mt (dvd_two_pow_mul_add_sub_iff h2jP hr q).mp hne
      simp only [hndvd, ↓reduceIte]) (seqG2_two_pow_mul_add_two_mul l)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

/-- Explicit real coefficient
$X_l = \sum_{j=0}^{2^l-1} (-1)^{t_j} (-1)^l (l + 1) \frac{j^l}{2^{(l+1)(l+2)}}$ governing the
leading $m^{-(l+2)}$ asymptotic term in $H(N)$. -/
noncomputable def coeffX (l : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ l),
    (-1 : ℝ) ^ thueMorseSeq j * ((-1 : ℝ) ^ l * (l + 1 : ℝ)) * (j : ℝ) ^ l /
      (2 : ℝ) ^ ((l + 1) * (l + 2))

/-- Definitional expansion of `coeffX`. -/
theorem coeffX_def (l : ℕ) :
    coeffX l = ∑ j ∈ Finset.range (2 ^ l),
      (-1 : ℝ) ^ thueMorseSeq j * ((-1 : ℝ) ^ l * (l + 1 : ℝ)) * (j : ℝ) ^ l /
        (2 : ℝ) ^ ((l + 1) * (l + 2)) := by rfl

/-- Explicit real coefficient
$Y_l = \sum_{j=0}^{2^l-1} (-1)^{t_j} (-1)^l (l + 1) \frac{j^l}{2^{l^2 + 2l + 2}}$ governing the
leading $m^{-(l+2)}$ asymptotic term in $G_1(N)$ and $G_2(N)$. -/
noncomputable def coeffY (l : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ l),
    (-1 : ℝ) ^ thueMorseSeq j * ((-1 : ℝ) ^ l * (l + 1 : ℝ)) * (j : ℝ) ^ l /
      (2 : ℝ) ^ (l ^ 2 + 2 * l + 2)

/-- Definitional expansion of `coeffY`. -/
theorem coeffY_def (l : ℕ) :
    coeffY l = ∑ j ∈ Finset.range (2 ^ l),
      (-1 : ℝ) ^ thueMorseSeq j * ((-1 : ℝ) ^ l * (l + 1 : ℝ)) * (j : ℝ) ^ l /
        (2 : ℝ) ^ (l ^ 2 + 2 * l + 2) := by rfl

/-- Exact polynomial identity for the truncated negative-binomial expansion of $(1 + x)^{-2}$:
$(1 + x)^2 \sum_{k=0}^l (-1)^k (k + 1) x^k
= 1 + (-1)^l x^{l+1} ((l + 2) + (l + 1) x)$. -/
theorem one_add_sq_mul_sum_alternating_linear (l : ℕ) (x : ℝ) :
    (1 + x) ^ 2 * (∑ k ∈ Finset.range (l + 1), (-1 : ℝ) ^ k * (k + 1 : ℝ) * x ^ k) =
      1 + (-1 : ℝ) ^ l * x ^ (l + 1) * ((l + 2 : ℝ) + (l + 1 : ℝ) * x) := by
  induction l with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.cast_zero, one_mul, pow_one]; ring
  | succ l ih =>
    rw [Finset.sum_range_succ (n := l + 1), mul_add, ih, pow_succ (-1 : ℝ) l, pow_succ x (l + 1)]
    push_cast; ring

/-- Quantitative Taylor remainder bound for $(1 + x)^{-2}$ on $[0, \infty)$:
$\left|(1 + x)^{-2} - \sum_{k=0}^l (-1)^k (k + 1) x^k\right| \le (l + 2) x^{l+1}$. -/
theorem abs_inv_one_add_sq_sub_sum_le (l : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |(1 + x)⁻¹ ^ 2 - ∑ k ∈ Finset.range (l + 1), (-1 : ℝ) ^ k * (k + 1 : ℝ) * x ^ k| ≤
      (l + 2 : ℝ) * x ^ (l + 1) := by
  have hx1 : 0 < 1 + x := by linarith
  have hsq : 0 < (1 + x) ^ 2 := by positivity
  have hdiff : (1 + x)⁻¹ ^ 2 - (∑ k ∈ Finset.range (l + 1), (-1 : ℝ) ^ k * (k + 1 : ℝ) * x ^ k) =
      -((-1 : ℝ) ^ l * x ^ (l + 1) * ((l + 2 : ℝ) + (l + 1 : ℝ) * x)) / ((1 + x) ^ 2) := by
    rw [eq_div_iff hsq.ne', sub_mul, inv_pow, inv_mul_cancel₀ hsq.ne',
      mul_comm _ ((1 + x) ^ 2), one_add_sq_mul_sum_alternating_linear]; ring
  rw [hdiff, abs_div, abs_neg, abs_mul, abs_mul, abs_pow (-1 : ℝ), abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg (pow_nonneg hx _), abs_of_nonneg (by positivity),
    abs_of_pos hsq, mul_div_assoc, mul_comm (l + 2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hx _)
  rw [div_le_iff₀ hsq]
  have h0 : 0 ≤ (l + 3 : ℝ) * x + (l + 2 : ℝ) * x ^ 2 := by positivity
  nlinarith

private lemma sum_thueMorse_poly_eq_top_term (l : ℕ) (s : ℝ) :
    (∑ j ∈ Finset.range (2 ^ l), (-1 : ℝ) ^ thueMorseSeq j *
      (∑ k ∈ Finset.range (l + 1), (-1 : ℝ) ^ k * (k + 1 : ℝ) * ((j : ℝ) * s) ^ k)) =
      ∑ j ∈ Finset.range (2 ^ l),
        (-1 : ℝ) ^ thueMorseSeq j * ((-1 : ℝ) ^ l * (l + 1 : ℝ) * ((j : ℝ) * s) ^ l) := by
  have hsplit :
      (∑ j ∈ Finset.range (2 ^ l), (-1 : ℝ) ^ thueMorseSeq j *
        (∑ k ∈ Finset.range (l + 1), (-1 : ℝ) ^ k * (k + 1 : ℝ) * ((j : ℝ) * s) ^ k)) =
      (∑ j ∈ Finset.range (2 ^ l), (-1 : ℝ) ^ thueMorseSeq j *
        (∑ k ∈ Finset.range l, (-1 : ℝ) ^ k * (k + 1 : ℝ) * ((j : ℝ) * s) ^ k)) +
      ∑ j ∈ Finset.range (2 ^ l),
        (-1 : ℝ) ^ thueMorseSeq j * ((-1 : ℝ) ^ l * (l + 1 : ℝ) * ((j : ℝ) * s) ^ l) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_range_succ, mul_add]
  rw [hsplit]
  suffices hvanish :
      (∑ j ∈ Finset.range (2 ^ l), (-1 : ℝ) ^ thueMorseSeq j *
        (∑ k ∈ Finset.range l, (-1 : ℝ) ^ k * (k + 1 : ℝ) * ((j : ℝ) * s) ^ k)) = 0 by
    rw [hvanish, zero_add]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hfactor :
      (∑ j ∈ Finset.range (2 ^ l),
        (-1 : ℝ) ^ thueMorseSeq j * ((-1 : ℝ) ^ k * (k + 1 : ℝ) * ((j : ℝ) * s) ^ k)) =
      ((-1 : ℝ) ^ k * (k + 1 : ℝ) * s ^ k) *
        ∑ j ∈ Finset.range (2 ^ l), (-1 : ℝ) ^ thueMorseSeq j * (j : ℝ) ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow]; ring
  rw [hfactor, sum_neg_one_pow_thueMorseSeq_mul_pow_eq_zero (Finset.mem_range.mp hk), mul_zero]

private lemma abs_sum_thueMorse_scaled_sub_le (l : ℕ) {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 ≤ s)
    (hs_le : (2 : ℝ) ^ l * s ≤ (m : ℝ)⁻¹) :
    |((2 : ℝ) ^ (l + 1) * m)⁻¹ ^ 2 *
        (∑ j ∈ Finset.range (2 ^ l), (-1 : ℝ) ^ thueMorseSeq j * (1 + (j : ℝ) * s)⁻¹ ^ 2) -
      ((2 : ℝ) ^ (l + 1) * m)⁻¹ ^ 2 *
        (∑ j ∈ Finset.range (2 ^ l),
          (-1 : ℝ) ^ thueMorseSeq j * ((-1 : ℝ) ^ l * (l + 1 : ℝ) * ((j : ℝ) * s) ^ l))| ≤
      (2 ^ l * (l + 2) : ℝ) / ((m : ℝ) ^ (l + 3)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [← sum_thueMorse_poly_eq_top_term, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ((2 : ℝ) ^ (l + 1) * m)⁻¹ ^ 2)]
  have hA_inv_le : ((2 : ℝ) ^ (l + 1) * m)⁻¹ ^ 2 ≤ ((m : ℝ) ^ 2)⁻¹ := by
    rw [inv_pow]; refine inv_anti₀ (by positivity) ?_; rw [mul_pow]
    nlinarith [sq_nonneg (m : ℝ),
      show (1 : ℝ) ≤ ((2 : ℝ) ^ (l + 1)) ^ 2 from one_le_pow₀ (one_le_pow₀ (by norm_num))]
  have hsum_le :
      |∑ j ∈ Finset.range (2 ^ l),
        ((-1 : ℝ) ^ thueMorseSeq j * (1 + (j : ℝ) * s)⁻¹ ^ 2 - (-1 : ℝ) ^ thueMorseSeq j *
          ∑ k ∈ Finset.range (l + 1), (-1 : ℝ) ^ k * (k + 1 : ℝ) * ((j : ℝ) * s) ^ k)| ≤
        (2 ^ l * (l + 2) : ℝ) * ((m : ℝ) ^ (l + 1))⁻¹ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ ↦ (l + 2 : ℝ) * ((m : ℝ)⁻¹) ^ (l + 1)) fun j hj ↦ ?_).trans (le_of_eq ?_))
    · rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hjs_nonneg : 0 ≤ (j : ℝ) * s := mul_nonneg (Nat.cast_nonneg j) hs
      have hjlt : (j : ℝ) ≤ (2 : ℝ) ^ l := by exact_mod_cast (Finset.mem_range.mp hj).le
      have hjs_le : (j : ℝ) * s ≤ (m : ℝ)⁻¹ := (mul_le_mul_of_nonneg_right hjlt hs).trans hs_le
      exact (abs_inv_one_add_sq_sub_sum_le l hjs_nonneg).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hjs_nonneg hjs_le _) (by positivity))
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_pow, Nat.cast_pow,
        Nat.cast_ofNat]; ring
  refine (mul_le_mul hA_inv_le hsum_le (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [show (m : ℝ) ^ (l + 3) = (m : ℝ) ^ 2 * (m : ℝ) ^ (l + 1) by rw [← pow_add]; congr 1; omega,
    div_eq_mul_inv, mul_inv]; ring

/-- Prouhet–binomial asymptotic formula for the inner sum of $H(N)$: for every $l \in \mathbb{N}$
and $m \ge 1$,
$\left|\sum_{j=0}^{2^l-1} \frac{(-1)^{t_j}}{(2^{l+1} m + j)^2} - \frac{X_l}{m^{l+2}}\right|
\le \frac{2^l (l + 2)}{m^{l+3}}$. -/
theorem abs_sum_thueMorse_inv_sq_sub_coeffX_le (l : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    |(∑ j ∈ Finset.range (2 ^ l), (-1 : ℝ) ^ thueMorseSeq j / ((2 ^ (l + 1) * m + j : ℝ) ^ 2)) -
        coeffX l / ((m : ℝ) ^ (l + 2))| ≤
      (2 ^ l * (l + 2) : ℝ) / ((m : ℝ) ^ (l + 3)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hA_ne : ((2 : ℝ) ^ (l + 1) * m) ≠ 0 := by positivity
  have hlhs :
      (∑ j ∈ Finset.range (2 ^ l), (-1 : ℝ) ^ thueMorseSeq j / ((2 ^ (l + 1) * m + j : ℝ) ^ 2)) =
        ((2 : ℝ) ^ (l + 1) * m)⁻¹ ^ 2 * ∑ j ∈ Finset.range (2 ^ l),
          (-1 : ℝ) ^ thueMorseSeq j * (1 + (j : ℝ) * ((2 : ℝ) ^ (l + 1) * m)⁻¹)⁻¹ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (2 ^ (l + 1) * m + j : ℝ) =
        ((2 : ℝ) ^ (l + 1) * m) * (1 + (j : ℝ) * ((2 : ℝ) ^ (l + 1) * m)⁻¹) by field_simp [hA_ne],
      mul_pow, div_eq_mul_inv, mul_inv, inv_pow, inv_pow]; ring
  have hrhs :
      coeffX l / ((m : ℝ) ^ (l + 2)) =
        ((2 : ℝ) ^ (l + 1) * m)⁻¹ ^ 2 * ∑ j ∈ Finset.range (2 ^ l), (-1 : ℝ) ^ thueMorseSeq j *
          ((-1 : ℝ) ^ l * (l + 1 : ℝ) * ((j : ℝ) * ((2 : ℝ) ^ (l + 1) * m)⁻¹) ^ l) := by
    rw [coeffX_def, Finset.sum_div, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp2 : (2 : ℝ) ^ ((l + 1) * (l + 2)) =
        ((2 : ℝ) ^ (l + 1)) ^ 2 * ((2 : ℝ) ^ (l + 1)) ^ l := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    have hexpm : (m : ℝ) ^ (l + 2) = (m : ℝ) ^ 2 * (m : ℝ) ^ l := by
      rw [← pow_add]; congr 1; omega
    rw [hexp2, hexpm, mul_pow (j : ℝ), inv_pow, inv_pow, mul_pow, mul_pow]; field_simp [hm_pos.ne']
  rw [hlhs, hrhs]; refine abs_sum_thueMorse_scaled_sub_le l hm (by positivity) ?_
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega : l ≤ l + 1))
    (by positivity)).trans_eq (by field_simp [hm_pos.ne'])

/-- Prouhet–binomial asymptotic formula for the inner sum of $G_1(N)$ and $G_2(N)$: for every
$l \in \mathbb{N}$ and $m \ge 1$,
$\left|\sum_{j=0}^{2^l-1} \frac{(-1)^{t_j}}{(2^{l+1} m + 2j)^2} - \frac{Y_l}{m^{l+2}}\right|
\le \frac{2^l (l + 2)}{m^{l+3}}$. -/
theorem abs_sum_thueMorse_inv_sq_sub_coeffY_le (l : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    |(∑ j ∈ Finset.range (2 ^ l),
        (-1 : ℝ) ^ thueMorseSeq j / ((2 ^ (l + 1) * m + 2 * j : ℝ) ^ 2)) -
        coeffY l / ((m : ℝ) ^ (l + 2))| ≤
      (2 ^ l * (l + 2) : ℝ) / ((m : ℝ) ^ (l + 3)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hB_ne : ((2 : ℝ) ^ l * m) ≠ 0 := by positivity
  have hlhs :
      (∑ j ∈ Finset.range (2 ^ l),
        (-1 : ℝ) ^ thueMorseSeq j / ((2 ^ (l + 1) * m + 2 * j : ℝ) ^ 2)) =
        ((2 : ℝ) ^ (l + 1) * m)⁻¹ ^ 2 * ∑ j ∈ Finset.range (2 ^ l),
          (-1 : ℝ) ^ thueMorseSeq j * (1 + (j : ℝ) * ((2 : ℝ) ^ l * m)⁻¹)⁻¹ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hden : (2 ^ (l + 1) * m + 2 * j : ℝ) =
        ((2 : ℝ) ^ (l + 1) * m) * (1 + (j : ℝ) * ((2 : ℝ) ^ l * m)⁻¹) := by
      rw [pow_succ' (2 : ℝ) l]; field_simp [hB_ne]
    rw [hden, mul_pow, div_eq_mul_inv, mul_inv, inv_pow, inv_pow]; ring
  have hrhs :
      coeffY l / ((m : ℝ) ^ (l + 2)) =
        ((2 : ℝ) ^ (l + 1) * m)⁻¹ ^ 2 * ∑ j ∈ Finset.range (2 ^ l), (-1 : ℝ) ^ thueMorseSeq j *
          ((-1 : ℝ) ^ l * (l + 1 : ℝ) * ((j : ℝ) * ((2 : ℝ) ^ l * m)⁻¹) ^ l) := by
    rw [coeffY_def, Finset.sum_div, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp2 : (2 : ℝ) ^ (l ^ 2 + 2 * l + 2) =
        ((2 : ℝ) ^ (l + 1)) ^ 2 * ((2 : ℝ) ^ l) ^ l := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    have hexpm : (m : ℝ) ^ (l + 2) = (m : ℝ) ^ 2 * (m : ℝ) ^ l := by
      rw [← pow_add]; congr 1; omega
    rw [hexp2, hexpm, mul_pow (j : ℝ), inv_pow, inv_pow, mul_pow, mul_pow]; field_simp [hm_pos.ne']
  rw [hlhs, hrhs]; exact abs_sum_thueMorse_scaled_sub_le l hm (by positivity)
    (le_of_eq (by field_simp [hm_pos.ne']))

private lemma summable_real_shifted_inv_pow {k : ℕ} (hk : 2 ≤ k) {M : ℝ} (hM : 0 ≤ M) :
    Summable (fun r : ℕ ↦ 1 / ((M + r) ^ k)) := by
  rw [← summable_nat_add_iff 1]
  have h := ((Real.summable_nat_pow_inv (p := k)).mpr (by omega)).comp_injective
    (add_left_injective 1)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_) h
  dsimp only [Function.comp_def]
  rw [ ← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) k)

/-- Parity-paired series identity for the alternating inverse-power tail starting at $4N$: for all
$l, N \in \mathbb{N}$, $\sum_{r=0}^\infty \frac{(-1)^{4N+r}}{(4N+r)^{l+2}}
= \sum_{q=0}^\infty \left(\frac{1}{(2(2N+q))^{l+2}} - \frac{1}{(2(2N+q)+1)^{l+2}}\right)$. -/
theorem tsum_alternating_tail_eq_pair_sum (l N : ℕ) :
    (∑' r : ℕ, (-1 : ℝ) ^ (4 * N + r) / ((4 * N + r : ℝ) ^ (l + 2))) =
      ∑' q : ℕ,
        (1 / ((2 * (2 * N + q) : ℝ) ^ (l + 2)) - 1 / ((2 * (2 * N + q) + 1 : ℝ) ^ (l + 2))) := by
  let u : ℕ → ℝ := fun r ↦ (-1 : ℝ) ^ (4 * N + r) / ((4 * N + r : ℝ) ^ (l + 2))
  have hu : Summable u := (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun r ↦ by
    dsimp only [u]
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (by positivity)])
    (summable_real_shifted_inv_pow (k := l + 2) (by omega) (by positivity))).of_abs
  have heven : Summable (fun q : ℕ ↦ u (2 * q)) :=
    hu.comp_injective (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0))
  have hodd : Summable (fun q : ℕ ↦ u (2 * q + 1)) := hu.comp_injective fun _ _ h ↦ by omega
  have hpair : HasSum u (∑' q : ℕ, (u (2 * q) + u (2 * q + 1))) := by
    rw [heven.tsum_add hodd]; exact heven.hasSum.even_add_odd hodd.hasSum
  rw [show (∑' r : ℕ, (-1 : ℝ) ^ (4 * N + r) / ((4 * N + r : ℝ) ^ (l + 2))) = ∑' r, u r from rfl,
    hpair.tsum_eq]
  refine tsum_congr fun q ↦ ?_
  dsimp only [u]
  have he : 4 * N + 2 * q = 2 * (2 * N + q) := by omega
  have ho : 4 * N + (2 * q + 1) = 2 * (2 * N + q) + 1 := by omega
  have hce : (4 * (N : ℝ) + (2 * q : ℕ)) = (2 * (2 * (N : ℝ) + q)) := by push_cast; ring
  have hco : (4 * (N : ℝ) + (2 * q + 1 : ℕ)) = (2 * (2 * (N : ℝ) + q) + 1) := by push_cast; ring
  rw [he, ho, pow_mul, neg_one_sq, one_pow, pow_add (-1 : ℝ), pow_mul (-1 : ℝ), neg_one_sq,
    one_pow, pow_one, one_mul, hce, hco]
  ring

/-- For every $l \in \mathbb{N}$ and $N \ge 1$, the parity-paired difference series starting at $N$
strictly exceeds $\sum_{r=0}^\infty (-1)^{4N+r} / (4N+r)^{l+2}$ and is therefore unequal to it. -/
theorem tsum_alternating_tail_ne_pair_sum_from_N (l : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (∑' r : ℕ, (-1 : ℝ) ^ (4 * N + r) / ((4 * N + r : ℝ) ^ (l + 2))) ≠
      ∑' q : ℕ,
        (1 / ((2 * (N + q) : ℝ) ^ (l + 2)) - 1 / ((2 * (N + q) + 1 : ℝ) ^ (l + 2))) := by
  have hd_pos : ∀ m : ℕ, 1 ≤ m →
      0 < 1 / ((2 * (m : ℝ)) ^ (l + 2)) - 1 / ((2 * (m : ℝ) + 1) ^ (l + 2)) := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by
      have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      linarith
    exact sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_left₀ (by linarith) hm_pos.le (by omega)))
  have hd_sum : Summable (fun q : ℕ ↦
      1 / ((2 * (N + q) : ℝ) ^ (l + 2)) - 1 / ((2 * (N + q) + 1 : ℝ) ^ (l + 2))) := by
    have hmaj := summable_real_shifted_inv_pow (k := l + 2) (M := N) (by omega) (by positivity)
    refine Summable.sub
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun q ↦ ?_) hmaj)
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun q ↦ ?_) hmaj)
    · have hle : ((N : ℝ) + q) ≤ 2 * ((N : ℝ) + q) := by
        linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) q]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hle _)
    · have hle : ((N : ℝ) + q) ≤ 2 * ((N : ℝ) + q) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) q]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hle _)
  have hsplit := hd_sum.sum_add_tsum_nat_add N
  have htail :
      (∑' q : ℕ,
        (1 / ((2 * ((N : ℝ) + (q + N : ℕ))) ^ (l + 2)) -
          1 / ((2 * ((N : ℝ) + (q + N : ℕ)) + 1) ^ (l + 2)))) =
      ∑' r : ℕ, (-1 : ℝ) ^ (4 * N + r) / ((4 * N + r : ℝ) ^ (l + 2)) := by
    rw [tsum_alternating_tail_eq_pair_sum]
    refine tsum_congr fun q ↦ ?_
    have hc : ((N : ℝ) + (q + N : ℕ)) = (2 * (N : ℝ) + q) := by push_cast; ring
    rw [hc]
  have hsum_pos :
      0 < ∑ k ∈ Finset.range N,
        (1 / ((2 * (N + k) : ℝ) ^ (l + 2)) - 1 / ((2 * (N + k) + 1 : ℝ) ^ (l + 2))) := by
    have hterm_pos : ∀ k : ℕ,
        0 < 1 / ((2 * (N + k) : ℝ) ^ (l + 2)) - 1 / ((2 * (N + k) + 1 : ℝ) ^ (l + 2)) := fun k ↦ by
      simpa only [Nat.cast_add] using hd_pos (N + k) (by omega)
    exact lt_of_lt_of_le (hterm_pos 0)
      (Finset.single_le_sum (fun k _ ↦ (hterm_pos k).le) (Finset.mem_range.mpr (by omega)))
  rw [← hsplit, htail]
  linarith

private lemma tsum_inv_four_mul_pow_add_three_le (l : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (∑' q : ℕ, 1 / ((4 * N + q : ℝ) ^ (l + 3))) ≤ 1 / ((N : ℝ) ^ (l + 2)) := by
  let K : ℕ := 4 * N - 1
  have hK_ge : N ≤ K := by dsimp only [K]; omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine le_trans (Real.tsum_le_of_sum_range_le (c := 1 / ((K : ℝ) ^ (l + 2)))
    (fun _ ↦ by positivity) fun M ↦ ?_)
    (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ hN_pos.le (by exact_mod_cast hK_ge) (l + 2)))
  calc
    (∑ q ∈ Finset.range M, 1 / ((4 * N + q : ℝ) ^ (l + 3))) ≤
        ∑ q ∈ Finset.range M,
          (1 / (((K + q : ℕ) : ℝ) ^ (l + 2)) - 1 / (((K + (q + 1) : ℕ) : ℝ) ^ (l + 2))) := by
      refine Finset.sum_le_sum fun q _ ↦ ?_
      let x : ℝ := ((K + q : ℕ) : ℝ)
      have hx : 0 < x := by dsimp only [x]; exact_mod_cast (by dsimp only [K]; omega : 0 < K + q)
      have hx1 : 0 < x + 1 := by linarith
      have hpow : x ^ (l + 1) ≤ (x + 1) ^ (l + 1) := pow_le_pow_left₀ hx.le (by linarith) _
      have hdiff : x ^ (l + 1) ≤ (x + 1) ^ (l + 2) - x ^ (l + 2) := by
        rw [pow_succ (x + 1) (l + 1), pow_succ x (l + 1)]
        nlinarith [mul_le_mul_of_nonneg_left hpow hx.le, pow_nonneg hx.le (l + 1)]
      have hnum : x ^ (l + 2) ≤ (x + 1) * ((x + 1) ^ (l + 2) - x ^ (l + 2)) :=
        calc
          x ^ (l + 2) = x ^ (l + 1) * x := pow_succ x (l + 1)
          _ ≤ x ^ (l + 1) * (x + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hx.le _)
          _ ≤ (x + 1) * ((x + 1) ^ (l + 2) - x ^ (l + 2)) := by
            linarith [mul_le_mul_of_nonneg_left hdiff hx1.le]
      have hstep : 1 / ((x + 1) ^ (l + 3)) ≤ 1 / (x ^ (l + 2)) - 1 / ((x + 1) ^ (l + 2)) := by
        rw [one_div (x ^ (l + 2)), one_div ((x + 1) ^ (l + 2)),
          inv_sub_inv (pow_ne_zero _ hx.ne') (pow_ne_zero _ hx1.ne')]
        calc
          1 / ((x + 1) ^ (l + 3)) = x ^ (l + 2) / (x ^ (l + 2) * (x + 1) ^ (l + 3)) := by
            rw [div_mul_cancel_left₀ (pow_ne_zero _ hx.ne'), one_div]
          _ ≤ ((x + 1) * ((x + 1) ^ (l + 2) - x ^ (l + 2))) /
                (x ^ (l + 2) * (x + 1) ^ (l + 3)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
          _ = _ := by
            have hexp : x ^ (l + 2) * (x + 1) ^ (l + 3) =
                (x + 1) * (x ^ (l + 2) * (x + 1) ^ (l + 2)) := by ring
            rw [hexp, mul_div_mul_left _ _ hx1.ne']
      have h1 : x + 1 = 4 * (N : ℝ) + q := by
        dsimp only [x]
        exact_mod_cast (by dsimp only [K]; omega : K + q + 1 = 4 * N + q)
      have h2 : (((K + (q + 1) : ℕ) : ℝ)) = x + 1 := by dsimp only [x]; push_cast; ring
      rw [h2, ← h1]; exact hstep
    _ = 1 / (((K + 0 : ℕ) : ℝ) ^ (l + 2)) - 1 / (((K + M : ℕ) : ℝ) ^ (l + 2)) :=
      Finset.sum_range_sub' (fun q : ℕ ↦ 1 / (((K + q : ℕ) : ℝ) ^ (l + 2))) M
    _ ≤ 1 / ((K : ℝ) ^ (l + 2)) := by rw [Nat.add_zero]; exact sub_le_self _ (by positivity)

private lemma one_sub_mul_sum_geom_weight (ζ : ℂ) (a : ℕ → ℝ) (M : ℕ) :
    (1 - ζ) * (∑ q ∈ Finset.range M, ζ ^ q * (a q : ℂ)) =
      (a 0 : ℂ) - ζ ^ M * (a M : ℂ) -
        ∑ q ∈ Finset.range M, ζ ^ (q + 1) * ((a q - a (q + 1) : ℝ) : ℂ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ, pow_succ ζ M]; push_cast; ring

private lemma norm_tsum_unit_pow_div_pow_le (l : ℕ) {N : ℕ} (hN : 1 ≤ N) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) (h1 : 1 ≤ ‖1 - ζ‖) :
    ‖∑' q : ℕ, ζ ^ (4 * N + q) / ((4 * N + q : ℂ) ^ (l + 2))‖ ≤ 2 / ((N : ℝ) ^ (l + 2)) := by
  let a : ℕ → ℝ := fun q ↦ 1 / ((4 * N + q : ℝ) ^ (l + 2))
  have ha_nonneg : ∀ q, 0 ≤ a q := fun _ ↦ by dsimp only [a]; positivity
  have ha_anti : ∀ q, a (q + 1) ≤ a q := fun q ↦ by
    dsimp only [a]
    have hpos : (0 : ℝ) < 4 * (N : ℝ) + q := by
      have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      linarith [Nat.cast_nonneg (α := ℝ) q]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ hpos.le (by push_cast; linarith) _)
  let g : ℕ → ℂ := fun q ↦ ζ ^ q * (a q : ℂ)
  have hg_sum : Summable g := Summable.of_norm
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ by
      dsimp only [g, a]
      rw [norm_mul, norm_pow, hζ, one_pow, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (ha_nonneg q)])
      (summable_real_shifted_inv_pow (k := l + 2) (M := 4 * (N : ℝ)) (by omega) (by positivity)))
  have hpart : ∀ M : ℕ, ‖∑ q ∈ Finset.range M, g q‖ ≤ 2 * a 0 := fun M ↦ by
    have hprod : ‖1 - ζ‖ * ‖∑ q ∈ Finset.range M, g q‖ ≤ 2 * a 0 := by
      rw [← norm_mul, one_sub_mul_sum_geom_weight]
      calc
        ‖(a 0 : ℂ) - ζ ^ M * (a M : ℂ) -
            ∑ q ∈ Finset.range M, ζ ^ (q + 1) * ((a q - a (q + 1) : ℝ) : ℂ)‖ ≤
          (‖(a 0 : ℂ)‖ + ‖ζ ^ M * (a M : ℂ)‖) +
            ∑ q ∈ Finset.range M, ‖ζ ^ (q + 1) * ((a q - a (q + 1) : ℝ) : ℂ)‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sum_le _ _))
        _ = (a 0 + a M) + ∑ q ∈ Finset.range M, (a q - a (q + 1)) := by
          rw [Complex.norm_real, Real.norm_of_nonneg (ha_nonneg 0), norm_mul, norm_pow, hζ,
            one_pow, one_mul, Complex.norm_real, Real.norm_of_nonneg (ha_nonneg M)]
          congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [norm_mul, norm_pow, hζ, one_pow, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (sub_nonneg.mpr (ha_anti q))]
        _ = 2 * a 0 := by rw [Finset.sum_range_sub' a M]; ring
    exact (one_mul _).symm.le.trans ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans hprod)
  have htsum_g : ‖∑' q : ℕ, g q‖ ≤ 2 * a 0 :=
    le_of_tendsto hg_sum.hasSum.tendsto_sum_nat.norm (Filter.Eventually.of_forall hpart)
  have hrewrite : (∑' q : ℕ, ζ ^ (4 * N + q) / ((4 * N + q : ℂ) ^ (l + 2))) =
      ζ ^ (4 * N) * ∑' q : ℕ, g q := by
    rw [← tsum_mul_left]; refine tsum_congr fun q ↦ ?_
    dsimp only [g, a]; rw [pow_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow]
    push_cast; ring
  have ha0_le : a 0 ≤ 1 / ((N : ℝ) ^ (l + 2)) := by
    dsimp only [a]; rw [Nat.cast_zero, add_zero]
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hN_pos.le (by linarith) _)
  rw [hrewrite, norm_mul, norm_pow, hζ, one_pow, one_mul, div_eq_mul_one_div]
  exact htsum_g.trans (mul_le_mul_of_nonneg_left ha0_le zero_le_two)

private lemma norm_tsum_approx_tail_le (l : ℕ) {N : ℕ} (hN : 1 ≤ N)
    {c₀ ζ : ℂ} (hc₀ : ‖c₀‖ ≤ 1) (hζ : ‖ζ‖ = 1) (h1 : 1 ≤ ‖1 - ζ‖)
    {S : ℕ → ℝ} {C B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ m : ℕ, 1 ≤ m → |S m - C / ((m : ℝ) ^ (l + 2))| ≤ B / ((m : ℝ) ^ (l + 3))) :
    ‖∑' q : ℕ, (c₀ * ζ ^ (4 * N + q)) * (S (4 * N + q) : ℂ)‖ ≤
      (2 * |C| + B) / ((N : ℝ) ^ (l + 2)) := by
  let main : ℕ → ℂ := fun q ↦
    (c₀ * (C : ℂ)) * (ζ ^ (4 * N + q) / ((4 * N + q : ℂ) ^ (l + 2)))
  let rem : ℕ → ℂ := fun q ↦
    (c₀ * ζ ^ (4 * N + q)) * ((S (4 * N + q) - C / ((4 * N + q : ℝ) ^ (l + 2)) : ℝ) : ℂ)
  have hmain_sum : Summable main := by
    refine Summable.mul_left _ (Summable.of_norm ?_)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_)
      (summable_real_shifted_inv_pow (k := l + 2) (M := 4 * (N : ℝ)) (by omega) (by positivity))
    rw [norm_div, norm_pow, hζ, one_pow, norm_pow]
    have hc : (4 * (N : ℂ) + (q : ℂ)) = ((4 * N + q : ℕ) : ℂ) := by push_cast; rfl
    rw [hc, Complex.norm_natCast]; push_cast; rfl
  have hrem_norm_le : ∀ q : ℕ, ‖rem q‖ ≤ B * (1 / ((4 * N + q : ℝ) ^ (l + 3))) := fun q ↦ by
    dsimp only [rem]
    rw [norm_mul, norm_mul, norm_pow, hζ, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs]
    calc
      ‖c₀‖ * |S (4 * N + q) - C / ((4 * N + q : ℝ) ^ (l + 2))| ≤
          1 * (B / (((4 * N + q : ℕ) : ℝ) ^ (l + 3))) :=
        mul_le_mul hc₀
          (by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
            hS (4 * N + q) (by omega))
          (abs_nonneg _) zero_le_one
      _ = B * (1 / ((4 * N + q : ℝ) ^ (l + 3))) := by push_cast; ring
  have hmaj_rem : Summable (fun q : ℕ ↦ B * (1 / ((4 * N + q : ℝ) ^ (l + 3)))) :=
    (summable_real_shifted_inv_pow (k := l + 3) (M := 4 * (N : ℝ)) (by omega)
      (by positivity)).mul_left B
  have hrem_norm_sum : Summable (fun q : ℕ ↦ ‖rem q‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hrem_norm_le hmaj_rem
  have hsplit : (fun q : ℕ ↦ (c₀ * ζ ^ (4 * N + q)) * (S (4 * N + q) : ℂ)) =
      fun q ↦ main q + rem q := funext fun q ↦ by
    dsimp only [main, rem]
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow]; push_cast; ring
  rw [hsplit, hmain_sum.tsum_add hrem_norm_sum.of_norm]
  have hmain_le : ‖∑' q : ℕ, main q‖ ≤ (2 * |C|) / ((N : ℝ) ^ (l + 2)) := by
    dsimp only [main]
    rw [tsum_mul_left, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcC : ‖c₀‖ * |C| ≤ |C| := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc₀ (abs_nonneg C)
    calc
      (‖c₀‖ * |C|) * ‖∑' q : ℕ, ζ ^ (4 * N + q) / ((4 * N + q : ℂ) ^ (l + 2))‖ ≤
          |C| * (2 / ((N : ℝ) ^ (l + 2))) :=
        mul_le_mul hcC (norm_tsum_unit_pow_div_pow_le l hN hζ h1) (norm_nonneg _) (abs_nonneg C)
      _ = (2 * |C|) / ((N : ℝ) ^ (l + 2)) := by ring
  have hrem_le : ‖∑' q : ℕ, rem q‖ ≤ B / ((N : ℝ) ^ (l + 2)) := by
    calc
      ‖∑' q : ℕ, rem q‖ ≤ ∑' q : ℕ, ‖rem q‖ := norm_tsum_le_tsum_norm hrem_norm_sum
      _ ≤ ∑' q : ℕ, B * (1 / ((4 * N + q : ℝ) ^ (l + 3))) :=
        hrem_norm_sum.tsum_le_tsum hrem_norm_le hmaj_rem
      _ = B * ∑' q : ℕ, 1 / ((4 * N + q : ℝ) ^ (l + 3)) := tsum_mul_left
      _ ≤ B * (1 / ((N : ℝ) ^ (l + 2))) :=
        mul_le_mul_of_nonneg_left (tsum_inv_four_mul_pow_add_three_le l hN) hB
      _ = B / ((N : ℝ) ^ (l + 2)) := mul_one_div _ _
  calc
    ‖(∑' q : ℕ, main q) + ∑' q : ℕ, rem q‖ ≤ ‖∑' q : ℕ, main q‖ + ‖∑' q : ℕ, rem q‖ :=
      norm_add_le _ _
    _ ≤ (2 * |C|) / ((N : ℝ) ^ (l + 2)) + B / ((N : ℝ) ^ (l + 2)) := add_le_add hmain_le hrem_le
    _ = (2 * |C| + B) / ((N : ℝ) ^ (l + 2)) := (add_div _ _ _).symm

/-- Explicit $O(N^{-(l+2)})$ norm bound for `tailH l N` when $N \ge 1$. -/
theorem norm_tailH_le (l : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ‖tailH l N‖ ≤ (2 * |coeffX l| + 2 ^ l * (l + 2 : ℝ)) / ((N : ℝ) ^ (l + 2)) := by
  rw [tailH_eq_tsum, norm_neg, show
      (∑' q : ℕ, ((-1 : ℂ) ^ (4 * N + q) / 2) * ∑ j ∈ Finset.range (2 ^ l),
        (-1 : ℂ) ^ thueMorseSeq j / ((2 ^ (l + 1) * (4 * N + q) + j : ℂ) ^ 2)) =
      ∑' q : ℕ, (((1 : ℂ) / 2) * (-1 : ℂ) ^ (4 * N + q)) * ((∑ j ∈ Finset.range (2 ^ l),
        (-1 : ℝ) ^ thueMorseSeq j / ((2 ^ (l + 1) * (4 * N + q : ℕ) + j : ℝ) ^ 2) : ℝ) : ℂ) from
    tsum_congr fun _ ↦ by
      rw [Complex.ofReal_sum]; congr 1; · ring
      exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl]
  exact norm_tsum_approx_tail_le l hN (by norm_num) (by simp)
    (le_trans (by norm_num) (Complex.abs_re_le_norm _)) (by positivity)
    fun _ hm ↦ abs_sum_thueMorse_inv_sq_sub_coeffX_le l hm

/-- Explicit $O(N^{-(l+2)})$ norm bound for `tailG1 l N` when $N \ge 1$. -/
theorem norm_tailG1_le (l : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ‖tailG1 l N‖ ≤ (2 * |coeffY l| + 2 ^ l * (l + 2 : ℝ)) / ((N : ℝ) ^ (l + 2)) := by
  rw [tailG1_eq_tsum, show
      (∑' q : ℕ, Complex.I ^ (4 * N + q) * ∑ j ∈ Finset.range (2 ^ l),
        (-1 : ℂ) ^ thueMorseSeq j / ((2 ^ (l + 1) * (4 * N + q) + 2 * j : ℂ) ^ 2)) =
      ∑' q : ℕ, ((1 : ℂ) * Complex.I ^ (4 * N + q)) * ((∑ j ∈ Finset.range (2 ^ l),
        (-1 : ℝ) ^ thueMorseSeq j / ((2 ^ (l + 1) * (4 * N + q : ℕ) + 2 * j : ℝ) ^ 2) : ℝ) : ℂ) from
    tsum_congr fun _ ↦ by
      rw [one_mul, Complex.ofReal_sum]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl]
  exact norm_tsum_approx_tail_le l hN (by simp) Complex.norm_I
    (le_trans (by simp) (Complex.abs_re_le_norm _)) (by positivity)
    fun _ hm ↦ abs_sum_thueMorse_inv_sq_sub_coeffY_le l hm

/-- Explicit $O(N^{-(l+2)})$ norm bound for `tailG2 l N` when $N \ge 1$. -/
theorem norm_tailG2_le (l : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ‖tailG2 l N‖ ≤ (2 * |coeffY l| + 2 ^ l * (l + 2 : ℝ)) / ((N : ℝ) ^ (l + 2)) := by
  rw [tailG2_eq_tsum, show
      (∑' q : ℕ, (-Complex.I) ^ (4 * N + q) * ∑ j ∈ Finset.range (2 ^ l),
        (-1 : ℂ) ^ thueMorseSeq j / ((2 ^ (l + 1) * (4 * N + q) + 2 * j : ℂ) ^ 2)) =
      ∑' q : ℕ, ((1 : ℂ) * (-Complex.I) ^ (4 * N + q)) * ((∑ j ∈ Finset.range (2 ^ l),
        (-1 : ℝ) ^ thueMorseSeq j / ((2 ^ (l + 1) * (4 * N + q : ℕ) + 2 * j : ℝ) ^ 2) : ℝ) : ℂ) from
    tsum_congr fun _ ↦ by
      rw [one_mul, Complex.ofReal_sum]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl]
  exact norm_tsum_approx_tail_le l hN (by simp) (by rw [norm_neg, Complex.norm_I])
    (le_trans (by simp) (Complex.abs_re_le_norm _)) (by positivity)
    fun _ hm ↦ abs_sum_thueMorse_inv_sq_sub_coeffY_le l hm

/-- Explicit $O(N^{-(l+2)})$ norm bound for the full weight-$2$ tail of `seqF2 l` when $N \ge 1$. -/
theorem norm_tail_seqF2_le (l : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ‖∑' r : ℕ, seqF2 l (2 ^ (l + 3) * N + r : ℕ) / ((2 ^ (l + 3) * N + r : ℂ) ^ 2)‖ ≤
      (2 * |coeffX l| + 4 * |coeffY l| + 3 * 2 ^ l * (l + 2 : ℝ)) / ((N : ℝ) ^ (l + 2)) := by
  rw [tail_seqF2_eq_tailH_add_tailG1_add_tailG2]
  have htri : ‖tailH l N + tailG1 l N + tailG2 l N‖ ≤
      ‖tailH l N‖ + ‖tailG1 l N‖ + ‖tailG2 l N‖ := by
    linarith [norm_add_le (tailH l N + tailG1 l N) (tailG2 l N),
      norm_add_le (tailH l N) (tailG1 l N)]
  exact (htri.trans (add_le_add (add_le_add (norm_tailH_le l hN) (norm_tailG1_le l hN))
    (norm_tailG2_le l hN))).trans_eq (by ring)

private lemma isBigO_of_norm_div_pow_le {f : ℕ → ℂ} {C : ℝ} {d : ℕ}
    (hf : ∀ N : ℕ, 1 ≤ N → ‖f N‖ ≤ C / ((N : ℝ) ^ d)) :
    Asymptotics.IsBigO Filter.atTop f (fun N : ℕ ↦ 1 / ((N : ℝ) ^ d)) := by
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_one_div]; exact hf N hN

/-- Asymptotic bound $H(N) = O(N^{-(l+2)})$ as $N \to \infty$. -/
theorem isBigO_tailH (l : ℕ) :
    Asymptotics.IsBigO Filter.atTop (tailH l) (fun N : ℕ ↦ 1 / ((N : ℝ) ^ (l + 2))) :=
  isBigO_of_norm_div_pow_le fun _ hN ↦ norm_tailH_le l hN

/-- Asymptotic bound $G_1(N) = O(N^{-(l+2)})$ as $N \to \infty$. -/
theorem isBigO_tailG1 (l : ℕ) :
    Asymptotics.IsBigO Filter.atTop (tailG1 l) (fun N : ℕ ↦ 1 / ((N : ℝ) ^ (l + 2))) :=
  isBigO_of_norm_div_pow_le fun _ hN ↦ norm_tailG1_le l hN

/-- Asymptotic bound $G_2(N) = O(N^{-(l+2)})$ as $N \to \infty$. -/
theorem isBigO_tailG2 (l : ℕ) :
    Asymptotics.IsBigO Filter.atTop (tailG2 l) (fun N : ℕ ↦ 1 / ((N : ℝ) ^ (l + 2))) :=
  isBigO_of_norm_div_pow_le fun _ hN ↦ norm_tailG2_le l hN

/-- Asymptotic bound $\sum_{r=0}^\infty \frac{f_2(2^{l+3} N + r)}{(2^{l+3} N + r)^2}
= O(N^{-(l+2)})$ as $N \to \infty$. -/
theorem isBigO_tail_seqF2 (l : ℕ) :
    Asymptotics.IsBigO Filter.atTop
      (fun N : ℕ ↦ ∑' r : ℕ, seqF2 l (2 ^ (l + 3) * N + r : ℕ) / ((2 ^ (l + 3) * N + r : ℂ) ^ 2))
      (fun N : ℕ ↦ 1 / ((N : ℝ) ^ (l + 2))) :=
  isBigO_of_norm_div_pow_le fun _ hN ↦ norm_tail_seqF2_le l hN

end TailBounds

/-! ### Convergence of $L_\ast(-l, 2; f_1, f_2)$ and Main Existence Theorem -/

section NegativeWeightMain

/-- Absolute summability of the outer grouped series
$\sum_{n=1}^\infty \frac{1}{(2^{l+3} n)^{-l}}
\left(-\sum_{m=2^{l+3} n}^\infty \frac{f_2(m)}{m^2}\right)$ representing
$L_\ast(-l, 2; f_1, f_2)$. -/
theorem summable_norm_outer_seqF1_seqF2 (l : ℕ) :
    Summable (fun n : ℕ ↦
      ‖(1 / ((2 ^ (l + 3) * (n + 1) : ℂ) ^ (-(l : ℤ)))) *
        (-∑' r : ℕ, seqF2 l (2 ^ (l + 3) * (n + 1) + r : ℕ) /
          ((2 ^ (l + 3) * (n + 1) + r : ℂ) ^ 2))‖) := by
  let C : ℝ := 2 * |coeffX l| + 4 * |coeffY l| + 3 * 2 ^ l * (l + 2 : ℝ)
  refine summable_norm_div_add_one_sq (((2 : ℝ) ^ (l + 3)) ^ l * C) fun n ↦ ?_
  have hfac : ‖1 / ((2 ^ (l + 3) * (n + 1) : ℂ) ^ (-(l : ℤ)))‖ =
      ((2 : ℝ) ^ (l + 3)) ^ l * (n + 1 : ℝ) ^ l := by
    have hc : (2 ^ (l + 3) * ((n : ℂ) + 1)) = ((2 ^ (l + 3) * (n + 1) : ℕ) : ℂ) := by
      push_cast; rfl
    rw [zpow_neg, zpow_natCast, div_inv_eq_mul, one_mul, norm_pow, hc, Complex.norm_natCast]
    push_cast; rw [mul_pow]
  have htail :
      ‖∑' r : ℕ, seqF2 l (2 ^ (l + 3) * (n + 1) + r : ℕ) /
          ((2 ^ (l + 3) * (n + 1) + r : ℂ) ^ 2)‖ ≤ C / ((n + 1 : ℝ) ^ (l + 2)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using norm_tail_seqF2_le l (N := n + 1) (by omega)
  have hn_pos : (0 : ℝ) < n + 1 := by positivity
  rw [norm_mul, norm_neg, hfac]
  refine (mul_le_mul_of_nonneg_left htail (by positivity)).trans_eq ?_
  rw [show (n + 1 : ℝ) ^ (l + 2) = (n + 1 : ℝ) ^ l * (n + 1 : ℝ) ^ 2 by rw [← pow_add]]
  field_simp [hn_pos.ne']

private lemma multipleLStarPartialSum_seqF1Field_seqF2Field_eq (l R : ℕ) :
    multipleLStarPartialSum R ![-(l : ℤ), 2]
        ![fun x ↦ (seqF1Field l x : ℂ), fun x ↦ (seqF2Field l x : ℂ)] =
      ∑ n ∈ Finset.range (R / 2 ^ (l + 3)),
        (1 / ((2 ^ (l + 3) * (n + 1) : ℂ) ^ (-(l : ℤ)))) *
          (-∑' r : ℕ, seqF2 l (2 ^ (l + 3) * (n + 1) + r : ℕ) /
            ((2 ^ (l + 3) * (n + 1) + r : ℂ) ^ 2)) := by
  have hP : 0 < 2 ^ (l + 3) := by positivity
  rw [multipleLStarPartialSum_pair]
  have hfilter :
      (∑ m₁ ∈ Finset.Icc 1 R,
        (((seqF1Field l m₁ : ℂ) / ((m₁ : ℂ) ^ (-(l : ℤ)))) *
          ∑ m₂ ∈ Finset.Icc 1 (m₁ - 1), (seqF2Field l m₂ : ℂ) / ((m₂ : ℂ) ^ (2 : ℤ)))) =
      ∑ m₁ ∈ (Finset.Icc 1 R).filter (fun m₁ ↦ 2 ^ (l + 3) ∣ m₁),
        ((1 / ((m₁ : ℂ) ^ (-(l : ℤ)))) *
          ∑ m₂ ∈ Finset.Icc 1 (m₁ - 1), seqF2 l m₂ / ((m₂ : ℂ) ^ 2)) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    simp only [coe_seqF1Field_apply, coe_seqF2Field_apply, seqF1_natCast, zpow_ofNat]
    split_ifs <;> simp
  have himg : (Finset.Icc 1 R).filter (fun m₁ ↦ 2 ^ (l + 3) ∣ m₁) =
      (Finset.range (R / 2 ^ (l + 3))).image (fun n ↦ 2 ^ (l + 3) * (n + 1)) := by
    ext m₁; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hm1, hmR⟩, ⟨k, rfl⟩⟩
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by subst hk0; simp at hm1
      have hk_le : k ≤ R / 2 ^ (l + 3) := (Nat.le_div_iff_mul_le hP).mpr (by linarith)
      exact ⟨k - 1, by omega, by rw [Nat.sub_add_cancel hk1]⟩
    · rintro ⟨n, hn, rfl⟩
      have hle : (n + 1) * 2 ^ (l + 3) ≤ R := (Nat.le_div_iff_mul_le hP).mp (by omega)
      exact ⟨⟨Nat.mul_pos hP (by omega), by linarith⟩, dvd_mul_right _ _⟩
  rw [hfilter, himg, Finset.sum_image fun a _ b _ h ↦
    Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hP h)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [sum_Icc_seqF2_div_sq_eq_neg_tail l (N := n + 1) (by omega)]; push_cast; rfl

private lemma tendsto_multipleLStarPartialSum_seqF1Field_seqF2Field (l : ℕ) :
    Filter.Tendsto
      (fun R : ℕ ↦ multipleLStarPartialSum R ![-(l : ℤ), 2]
        ![fun x ↦ (seqF1Field l x : ℂ), fun x ↦ (seqF2Field l x : ℂ)])
      Filter.atTop
      (nhds (∑' n : ℕ, (1 / ((2 ^ (l + 3) * (n + 1) : ℂ) ^ (-(l : ℤ)))) *
        (-∑' r : ℕ, seqF2 l (2 ^ (l + 3) * (n + 1) + r : ℕ) /
          ((2 ^ (l + 3) * (n + 1) + r : ℂ) ^ 2)))) := by
  simp_rw [multipleLStarPartialSum_seqF1Field_seqF2Field_eq]
  have hP : 0 < 2 ^ (l + 3) := by positivity
  have hdiv : Filter.Tendsto (fun R : ℕ ↦ R / 2 ^ (l + 3)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨2 ^ (l + 3) * b, fun R hR ↦ (Nat.le_div_iff_mul_le hP).mpr (by linarith)⟩
  exact (summable_norm_outer_seqF1_seqF2 l).of_norm.hasSum.tendsto_sum_nat.comp hdiv

/-- For every $l \in \mathbb{N}$, the negative-weight double $L$-value
$L_\ast(-l, 2; f_1, f_2)$ of the constructed periodic sequences `seqF1Field l` and `seqF2Field l`
converges. -/
theorem multipleLStarConverges_seqF1Field_seqF2Field (l : ℕ) :
    MultipleLStarConverges ![-(l : ℤ), 2]
      ![fun x ↦ (seqF1Field l x : ℂ), fun x ↦ (seqF2Field l x : ℂ)] := by
  rw [multipleLStarConverges_def]
  exact ⟨_, tendsto_multipleLStarPartialSum_seqF1Field_seqF2Field l⟩

/-- Series representation of $L_\ast(-l, 2; f_1, f_2)$ as a convergent outer sum over multiples of
$2^{l+3}$:
$L_\ast(-l, 2; f_1, f_2) = \sum_{n=1}^\infty \frac{1}{(2^{l+3} n)^{-l}}
\left(-\sum_{m=2^{l+3} n}^\infty \frac{f_2(m)}{m^2}\right)$. -/
theorem multipleLStar_seqF1Field_seqF2Field_eq_tsum (l : ℕ) :
    multipleLStar ![-(l : ℤ), 2]
        ![fun x ↦ (seqF1Field l x : ℂ), fun x ↦ (seqF2Field l x : ℂ)] =
      ∑' n : ℕ, (1 / ((2 ^ (l + 3) * (n + 1) : ℂ) ^ (-(l : ℤ)))) *
        (-∑' r : ℕ, seqF2 l (2 ^ (l + 3) * (n + 1) + r : ℕ) /
          ((2 ^ (l + 3) * (n + 1) + r : ℂ) ^ 2)) :=
  multipleLStar_eq_of_tendsto (tendsto_multipleLStarPartialSum_seqF1Field_seqF2Field l)

/-- Convergence of $L_\ast(-l, 2; \tilde{f}_1, f_2)$ also holds if $f_1$ is replaced by the
unnormalized character sum $\tilde{f}_1(x) = \sum_{k=0}^{2^{l+3}-1} \psi_{2^{l+3}}(kx)
= 2^{l+3} f_1(x)$. -/
theorem multipleLStarConverges_unnormalized_seqF1_seqF2 (l : ℕ) :
    MultipleLStarConverges ![-(l : ℤ), 2]
      ![fun x : ZMod (2 ^ (l + 3)) ↦
          ∑ k ∈ Finset.range (2 ^ (l + 3)), ZMod.stdAddChar ((k : ZMod (2 ^ (l + 3))) * x),
        fun x ↦ (seqF2Field l x : ℂ)] := by
  rw [multipleLStarConverges_def]
  obtain ⟨L, hL⟩ := (multipleLStarConverges_def _ _).mp
    (multipleLStarConverges_seqF1Field_seqF2Field l)
  refine ⟨(2 ^ (l + 3) : ℂ) * L, ?_⟩
  have hscale : (fun R : ℕ ↦ multipleLStarPartialSum R ![-(l : ℤ), 2]
      ![fun x : ZMod (2 ^ (l + 3)) ↦
          ∑ k ∈ Finset.range (2 ^ (l + 3)), ZMod.stdAddChar ((k : ZMod (2 ^ (l + 3))) * x),
        fun x ↦ (seqF2Field l x : ℂ)]) =
      fun R : ℕ ↦ (2 ^ (l + 3) : ℂ) * multipleLStarPartialSum R ![-(l : ℤ), 2]
        ![fun x ↦ (seqF1Field l x : ℂ), fun x ↦ (seqF2Field l x : ℂ)] := funext fun R ↦ by
    rw [multipleLStarPartialSum_pair, multipleLStarPartialSum_pair, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    have hchar := seqF1_eq_normalized_char_sum l (m₁ : ZMod (2 ^ (l + 3)))
    have hne : (2 ^ (l + 3) : ℂ) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hmul : (∑ k ∈ Finset.range (2 ^ (l + 3)),
        ZMod.stdAddChar ((k : ZMod (2 ^ (l + 3))) * (m₁ : ZMod (2 ^ (l + 3))))) =
        (2 ^ (l + 3) : ℂ) * (seqF1Field l m₁ : ℂ) := by
      rw [coe_seqF1Field_apply, hchar]; field_simp [hne]
    rw [hmul]; ring
  rw [hscale]; exact hL.const_mul _

/-- Main existence theorem: for every $l \in \mathbb{N}$, there exist periodic sequences
$f_1, f_2 \in \mathcal{F}(\mathbb{Z}/2^{l+3}\mathbb{Z}; \mathbb{Q}(\xi_{2^{l+2}}))$ such that the
negative-weight double $L$-value $L_\ast(-l, 2; f_1, f_2)$ converges. -/
theorem exists_cyclotomic_multipleLStarConverges_neg_two (l : ℕ) :
    ∃ f₁ f₂ : ZMod (2 ^ (l + 3)) → Complex.cyclotomicIntermediateField (2 ^ (l + 2)),
      MultipleLStarConverges ![-(l : ℤ), 2] ![fun x ↦ (f₁ x : ℂ), fun x ↦ (f₂ x : ℂ)] :=
  ⟨seqF1Field l, seqF2Field l, multipleLStarConverges_seqF1Field_seqF2Field l⟩

/-- Strengthened main existence theorem incorporating the non-degeneracy remark: for every
$l \in \mathbb{N}$, there exist periodic sequences
$f_1, f_2 \in \mathcal{F}(\mathbb{Z}/2^{l+3}\mathbb{Z}; \mathbb{Q}(\xi_{2^{l+2}}))$ with infinite
support on $\mathbb{N}$ such that $L_\ast(-l, 2; f_1, f_2)$ converges. -/
theorem exists_nontrivial_cyclotomic_multipleLStarConverges_neg_two (l : ℕ) :
    ∃ f₁ f₂ : ZMod (2 ^ (l + 3)) → Complex.cyclotomicIntermediateField (2 ^ (l + 2)),
      MultipleLStarConverges ![-(l : ℤ), 2] ![fun x ↦ (f₁ x : ℂ), fun x ↦ (f₂ x : ℂ)] ∧
        {m : ℕ | f₁ m ≠ 0}.Infinite ∧ {m : ℕ | f₂ m ≠ 0}.Infinite :=
  ⟨seqF1Field l, seqF2Field l, multipleLStarConverges_seqF1Field_seqF2Field l,
    infinite_support_seqF1Field l, infinite_support_seqF2Field l⟩

/-- The ungrouped two-variable summand family of $L_\ast(-l, 2; f_1, f_2)$ is not unconditionally
summable over $\{x : \mathrm{Fin}\,2 \to \mathbb{N} \mid \mathrm{StrictAnti}\,x\}$, showing that
convergence holds specifically in the nested partial-sum sense of Arakawa and Kaneko. -/
theorem not_summable_multipleLStarTerm_seqF1Field_seqF2Field (l : ℕ) :
    ¬ Summable (multipleLStarTerm ![-(l : ℤ), 2]
      ![fun x ↦ (seqF1Field l x : ℂ), fun x ↦ (seqF2Field l x : ℂ)]) := by
  intro hs
  let ι : ℕ → {x : Fin 2 → ℕ // StrictAnti x} := fun t ↦
    ⟨![2 ^ (l + 3) * (t + 1) - 1, 2 ^ (l + 1) - 1], fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact (lt_irrefl _ hij).elim
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one]
        have h1 : 1 ≤ 2 ^ (l + 1) := Nat.one_le_pow _ _ (by omega)
        have h2 : 4 * 2 ^ (l + 1) ≤ 2 ^ (l + 3) * (t + 1) := by
          have : 2 ^ (l + 3) = 4 * 2 ^ (l + 1) := by ring
          nlinarith
        omega
      · exact (not_lt_of_ge (Fin.zero_le 1) hij).elim
      · exact (lt_irrefl _ hij).elim⟩
  have hι : Function.Injective ι := fun a b hab ↦ by
    have h0 := congrFun (congrArg Subtype.val hab) 0
    simp only [ι, Fin.isValue, Matrix.cons_val_zero] at h0
    have ha : 0 < 2 ^ (l + 3) * (a + 1) := by positivity
    have hb : 0 < 2 ^ (l + 3) * (b + 1) := by positivity
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (by positivity)
      (by omega : 2 ^ (l + 3) * (a + 1) = 2 ^ (l + 3) * (b + 1)))
  have hlim : Filter.Tendsto
      (fun t : ℕ ↦ ‖multipleLStarTerm ![-(l : ℤ), 2]
        ![fun x ↦ (seqF1Field l x : ℂ), fun x ↦ (seqF2Field l x : ℂ)] (ι t)‖)
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, norm_zero] using (hs.comp_injective hι).tendsto_atTop_zero.norm
  let c : ℝ := (1 / 2 : ℝ) / (((2 ^ (l + 1) : ℕ) : ℝ) ^ 2)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hge : ∀ t : ℕ, c ≤ ‖multipleLStarTerm ![-(l : ℤ), 2]
      ![fun x ↦ (seqF1Field l x : ℂ), fun x ↦ (seqF2Field l x : ℂ)] (ι t)‖ := fun t ↦ by
    rw [multipleLStarTerm_def, Fin.prod_univ_two]
    simp only [ι, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, coe_seqF1Field_apply,
      coe_seqF2Field_apply]
    have hm1 : 2 ^ (l + 3) * (t + 1) - 1 + 1 = 2 ^ (l + 3) * (t + 1) :=
      Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
    have hm2 : 2 ^ (l + 1) - 1 + 1 = 2 ^ (l + 1) :=
      Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
    have h1c : ((2 ^ (l + 3) * (t + 1) - 1 : ℕ) + 1 : ℂ) = ((2 ^ (l + 3) * (t + 1) : ℕ) : ℂ) :=
      by exact_mod_cast hm1
    have h2c : ((2 ^ (l + 1) - 1 : ℕ) + 1 : ℂ) = ((2 ^ (l + 1) : ℕ) : ℂ) :=
      by exact_mod_cast hm2
    have hdvd : 2 ^ (l + 3) ∣ 2 ^ (l + 3) * (t + 1) := dvd_mul_right _ _
    rw [hm1, hm2, h1c, h2c, seqF1_natCast]; simp only [hdvd, ↓reduceIte, Rat.cast_one]
    rw [seqF2_two_pow_succ, zpow_neg, zpow_natCast, div_inv_eq_mul, one_mul, zpow_ofNat,
      norm_mul, norm_pow, Complex.norm_natCast, norm_div, norm_div, norm_one, Complex.norm_ofNat,
      norm_pow, Complex.norm_natCast]
    have hpow1 : (1 : ℝ) ≤ ((2 ^ (l + 3) * (t + 1) : ℕ) : ℝ) ^ l :=
      one_le_pow₀ (by exact_mod_cast Nat.succ_le_of_lt (by positivity : 0 < 2 ^ (l + 3) * (t + 1)))
    simpa only [c, one_mul] using mul_le_mul_of_nonneg_right hpow1 hc_pos.le
  linarith [ge_of_tendsto' hlim hge]

end NegativeWeightMain

end Papers.arxiv_2607_15037
