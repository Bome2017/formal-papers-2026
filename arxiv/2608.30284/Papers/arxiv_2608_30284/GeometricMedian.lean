module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dragomir Grozev, Nikolai Nikolov, "A Note on the Converse Sendov Problem", arXiv:2608.30284
(2026-08-31), https://arxiv.org/abs/2608.30284. Original paper copyright (c) 2026 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2608_30284.Defs

/-!
# Converse Sendov Problem: Geometric Median Bound and Equality Cases

This module proves the sharp geometric-median upper bound on the distance from a critical point
of a complex polynomial to its zero set, together with the complete characterization of all
equality cases.

## Main declarations

All declarations live in `namespace Papers.arxiv_2608_30284`:

- `infDist_rootSet_le_sumDist_div`
- `infDist_rootSet_le_minSumDist_div`
- `isRoot_derivative_of_equidistant_centered`
- `isRoot_derivative_of_two_cluster`
- `minSumDist_eq_of_two_cluster`
- `infDist_rootSet_eq_minSumDist_div_iff`
- `two_cluster_subset_equidistant_centered`
- `proposition2_witness_case_i`
- `proposition2_witness_case_ii`

## Source correspondence

All references are to `Sendov_converse_problem.tex` (`arXiv:2608.30284`):
- Proposition 2, equation (3):
  `infDist_rootSet_le_minSumDist_div`,
  `infDist_rootSet_eq_minSumDist_div_iff`,
  `isRoot_derivative_of_equidistant_centered`,
  `isRoot_derivative_of_two_cluster`,
  `minSumDist_eq_of_two_cluster`,
  `two_cluster_subset_equidistant_centered`.
- Section 2, equation (4):
  `infDist_rootSet_le_sumDist_div` and equality analysis in
  `infDist_rootSet_eq_minSumDist_div_iff`.
-/

@[expose] public section

open Polynomial
open scoped Polynomial ComplexConjugate

namespace Papers.arxiv_2608_30284

private lemma prod_X_sub_C_monic {n : ℕ} (z : Fin n → ℂ) :
    (∏ j : Fin n, (X - C (z j))).Monic :=
  monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (z j)

private lemma roots_fin_prod_X_sub_C {n : ℕ} (z : Fin n → ℂ) :
    (∏ j : Fin n, (X - C (z j))).roots = Finset.univ.val.map z := by
  have hprod : (∏ j : Fin n, (X - C (z j))) =
      ((Finset.univ.val.map z).map fun a ↦ X - C a).prod := by
    simp [Finset.prod_eq_multiset_prod, Function.comp_def]
  rw [hprod, roots_multiset_prod_X_sub_C]

private lemma eval_prod_X_sub_C_ne_zero_iff {n : ℕ} (z : Fin n → ℂ) {w : ℂ} :
    (∏ j : Fin n, (X - C (z j))).eval w ≠ 0 ↔ ∀ j : Fin n, z j ≠ w := by
  rw [eval_prod, Finset.prod_ne_zero_iff]
  refine ⟨fun h j ↦ ?_, fun h j _ ↦ ?_⟩
  · simpa [sub_eq_zero, eq_comm] using h j (Finset.mem_univ j)
  · simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (Ne.symm (h j))

private lemma sum_inv_sub_eq_zero_of_isRoot_derivative {n : ℕ} (z : Fin n → ℂ) {w : ℂ}
    (hw : (∏ j : Fin n, (X - C (z j))).derivative.IsRoot w)
    (hne : (∏ j : Fin n, (X - C (z j))).eval w ≠ 0) :
    ∑ j : Fin n, (z j - w)⁻¹ = 0 := by
  have hsum := (isRoot_derivative_iff_sum_inv_eq_zero (prod_X_sub_C_monic z) hne).mp hw
  rw [roots_fin_prod_X_sub_C, Multiset.map_map] at hsum
  have hsum' : ∑ j : Fin n, (w - z j)⁻¹ = 0 := by
    simpa [Finset.sum_eq_multiset_sum] using hsum
  have hneg : ∑ j : Fin n, (z j - w)⁻¹ = - ∑ j : Fin n, (w - z j)⁻¹ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← inv_neg, neg_sub]
  rw [hneg, hsum', neg_zero]

private lemma isRoot_derivative_of_sum_inv_sub_eq_zero {n : ℕ} (z : Fin n → ℂ) {w : ℂ}
    (hne : ∀ j : Fin n, z j ≠ w) (hsum : ∑ j : Fin n, (z j - w)⁻¹ = 0) :
    (∏ j : Fin n, (X - C (z j))).derivative.IsRoot w := by
  have heval : (∏ j : Fin n, (X - C (z j))).eval w ≠ 0 :=
    (eval_prod_X_sub_C_ne_zero_iff z).mpr hne
  rw [isRoot_derivative_iff_sum_inv_eq_zero (prod_X_sub_C_monic z) heval,
    roots_fin_prod_X_sub_C, Multiset.map_map]
  have hsum' : ∑ j : Fin n, (w - z j)⁻¹ = 0 := by
    have hneg : ∑ j : Fin n, (w - z j)⁻¹ = - ∑ j : Fin n, (z j - w)⁻¹ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← inv_neg, neg_sub]
    rw [hneg, hsum, neg_zero]
  simpa [Finset.sum_eq_multiset_sum] using hsum'

private lemma infDist_prod_X_sub_C_le {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (w : ℂ)
    (j : Fin n) :
    Metric.infDist w ((∏ i : Fin n, (X - C (z i))).rootSet ℂ) ≤ ‖z j - w‖ := by
  have hp : (∏ i : Fin n, (X - C (z i))) = C (1 : ℂ) * ∏ i : Fin n, (X - C (z i)) := by
    simp
  rw [infDist_rootSet_eq_inf'_of_eq_C_mul_prod hn one_ne_zero hp w]
  exact Finset.inf'_le (fun i ↦ ‖z i - w‖) (Finset.mem_univ j)

private lemma infDist_prod_X_sub_C_pos {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) {w : ℂ}
    (hne : ∀ j : Fin n, z j ≠ w) :
    0 < Metric.infDist w ((∏ j : Fin n, (X - C (z j))).rootSet ℂ) := by
  have hp : (∏ i : Fin n, (X - C (z i))) = C (1 : ℂ) * ∏ i : Fin n, (X - C (z i)) := by
    simp
  rw [infDist_rootSet_eq_inf'_of_eq_C_mul_prod hn one_ne_zero hp w, Finset.lt_inf'_iff]
  intro j _
  exact norm_sub_pos_iff.mpr (hne j)

private lemma sum_sub_div_sub_eq {n : ℕ} (z : Fin n → ℂ) {w : ℂ}
    (hne : ∀ j : Fin n, z j ≠ w) (hsum : ∑ j : Fin n, (z j - w)⁻¹ = 0) (a : ℂ) :
    ∑ j : Fin n, (z j - a) / (z j - w) = (n : ℂ) := by
  have hrewrite : ∀ j : Fin n, (z j - a) / (z j - w) = 1 + (w - a) * (z j - w)⁻¹ := by
    intro j
    have hj : z j - w ≠ 0 := sub_ne_zero.mpr (hne j)
    field_simp [hj]
    ring
  simp_rw [hrewrite, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma inv_eq_inv_sq_mul_conj {a : ℂ} {d : ℝ} (hd : d ≠ 0) (ha : ‖a‖ = d) :
    a⁻¹ = (d ^ 2 : ℂ)⁻¹ * conj a := by
  have hd2_ne : (d ^ 2 : ℂ) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hd)
  have hsq : a * conj a = (d ^ 2 : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]
    norm_cast
  refine inv_eq_of_mul_eq_one_left ?_
  rw [mul_assoc, mul_comm (conj a), hsq, inv_mul_cancel₀ hd2_ne]

/-- If `w` is a critical point of `∏ j : Fin n, (X - C (z j))` (`2 ≤ n`), then the distance from
`w` to the root set is bounded above by `sumDist z a / n` for every `a : ℂ`. -/
theorem infDist_rootSet_le_sumDist_div {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) {w : ℂ}
    (hw : (∏ j : Fin n, (X - C (z j))).derivative.IsRoot w) (a : ℂ) :
    Metric.infDist w ((∏ j : Fin n, (X - C (z j))).rootSet ℂ) ≤ sumDist z a / n := by
  let p : ℂ[X] := ∏ j : Fin n, (X - C (z j))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  by_cases hpw : p.eval w = 0
  · have hp0 : p ≠ 0 := (prod_X_sub_C_monic z).ne_zero
    have hw_mem : w ∈ p.rootSet ℂ := (mem_rootSet_of_ne hp0).mpr (by simpa using hpw)
    rw [Metric.infDist_zero_of_mem hw_mem]
    exact div_nonneg (sumDist_nonneg z a) hn_pos.le
  · have hne : ∀ j : Fin n, z j ≠ w := (eval_prod_X_sub_C_ne_zero_iff z).mp hpw
    have hsum : ∑ j : Fin n, (z j - w)⁻¹ = 0 :=
      sum_inv_sub_eq_zero_of_isRoot_derivative z hw hpw
    let d : ℝ := Metric.infDist w (p.rootSet ℂ)
    have hd_pos : 0 < d := infDist_prod_X_sub_C_pos (by omega) z hne
    have hn_le : (n : ℝ) ≤ sumDist z a / d := by
      calc
        (n : ℝ) = ‖(n : ℂ)‖ := by simp
        _ = ‖∑ j : Fin n, (z j - a) / (z j - w)‖ := by
          rw [sum_sub_div_sub_eq z hne hsum a]
        _ ≤ ∑ j : Fin n, ‖(z j - a) / (z j - w)‖ := norm_sum_le _ _
        _ = ∑ j : Fin n, ‖z j - a‖ / ‖z j - w‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ norm_div _ _
        _ ≤ ∑ j : Fin n, ‖z j - a‖ / d := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact div_le_div_of_nonneg_left (norm_nonneg _) hd_pos
            (infDist_prod_X_sub_C_le (by omega) z w j)
        _ = sumDist z a / d := by
          rw [← Finset.sum_div, sumDist_def]
    rw [le_div_iff₀ hd_pos] at hn_le
    exact (le_div_iff₀ hn_pos).mpr (by linarith)

/-- If `w` is a critical point of `∏ j : Fin n, (X - C (z j))` (`2 ≤ n`), then the distance from
`w` to the root set is bounded above by `minSumDist z / n`. -/
theorem infDist_rootSet_le_minSumDist_div {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) {w : ℂ}
    (hw : (∏ j : Fin n, (X - C (z j))).derivative.IsRoot w) :
    Metric.infDist w ((∏ j : Fin n, (X - C (z j))).rootSet ℂ) ≤ minSumDist z / n := by
  obtain ⟨a₀, ha₀⟩ := exists_sumDist_eq_minSumDist (by omega) z
  rw [← ha₀]
  exact infDist_rootSet_le_sumDist_div hn z hw a₀

/-- Any point `w` equidistant from all `z j` and satisfying `∑ j, (z j - w) = 0` (`2 ≤ n`) is a
critical point of `∏ j, (X - C (z j))`, minimizes `sumDist z`, and attains equality in
`Metric.infDist w ((∏ j, (X - C (z j))).rootSet ℂ) = minSumDist z / n`. -/
theorem isRoot_derivative_of_equidistant_centered {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) {w : ℂ}
    (heq : ∀ i j : Fin n, ‖z i - w‖ = ‖z j - w‖) (hsum : ∑ j : Fin n, (z j - w) = 0) :
    (∏ j : Fin n, (X - C (z j))).derivative.IsRoot w ∧
      sumDist z w = minSumDist z ∧
      Metric.infDist w ((∏ j : Fin n, (X - C (z j))).rootSet ℂ) = minSumDist z / n := by
  let j₀ : Fin n := ⟨0, by omega⟩
  let d : ℝ := ‖z j₀ - w‖
  have hnorm_all : ∀ j : Fin n, ‖z j - w‖ = d := fun j ↦ heq j j₀
  have hinf_eq : Metric.infDist w ((∏ j : Fin n, (X - C (z j))).rootSet ℂ) = d := by
    have hp : (∏ i : Fin n, (X - C (z i))) = C (1 : ℂ) * ∏ i : Fin n, (X - C (z i)) := by
      simp
    rw [infDist_rootSet_eq_inf'_of_eq_C_mul_prod (by omega : 1 ≤ n) one_ne_zero hp w]
    refine le_antisymm (Finset.inf'_le (fun i ↦ ‖z i - w‖) (Finset.mem_univ j₀)) ?_
    exact Finset.le_inf' _ _ fun j _ ↦ (hnorm_all j).symm.le
  have hsumDist_eq : sumDist z w = (n : ℝ) * d := by
    rw [sumDist_def]
    simp_rw [hnorm_all]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hcrit : (∏ j : Fin n, (X - C (z j))).derivative.IsRoot w := by
    by_cases hd0 : d = 0
    · have hz_eq : ∀ j : Fin n, z j = w := fun j ↦
        sub_eq_zero.mp (norm_eq_zero.mp ((hnorm_all j).trans hd0))
      have hprod : (∏ j : Fin n, (X - C (z j))) = (X - C w) ^ n := by
        simp_rw [hz_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [IsRoot, hprod, derivative_pow, derivative_X_sub_C, mul_one, eval_mul, eval_pow,
        eval_sub, eval_X, eval_C]
      simp [sub_self, zero_pow (by omega : n - 1 ≠ 0)]
    · have hne : ∀ j : Fin n, z j ≠ w := fun j h ↦
        hd0 (by simpa [h] using (hnorm_all j).symm)
      have hinv : ∑ j : Fin n, (z j - w)⁻¹ = 0 := by
        have hterm : ∀ j : Fin n, (z j - w)⁻¹ = (d ^ 2 : ℂ)⁻¹ * conj (z j - w) := fun j ↦
          inv_eq_inv_sq_mul_conj hd0 (hnorm_all j)
        simp_rw [hterm, ← Finset.mul_sum, ← map_sum, hsum, map_zero, mul_zero]
      exact isRoot_derivative_of_sum_inv_sub_eq_zero z hne hinv
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmin_eq : sumDist z w = minSumDist z := by
    refine le_antisymm ?_ (minSumDist_le z w)
    rw [le_minSumDist_iff]
    intro a
    have hle := infDist_rootSet_le_sumDist_div hn z hcrit a
    rw [hinf_eq, le_div_iff₀ hn_pos] at hle
    linarith [hsumDist_eq]
  refine ⟨hcrit, hmin_eq, ?_⟩
  rw [hinf_eq, ← hmin_eq, hsumDist_eq, mul_div_cancel_left₀ _ hn_pos.ne']

/-- For `p = (X - C α)^k * (X - C β)^(n - k)` with `2 ≤ n`, `1 ≤ k ≤ n - 1`, the weighted
average `w = ((n - k) * α + k * β) / n` is a critical point of `p` at distance
`min k (n - k) / n * ‖α - β‖` from `p.rootSet ℂ`. -/
theorem isRoot_derivative_of_two_cluster {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1)
    {p : ℂ[X]} {α β w : ℂ} (hp : p = (X - C α) ^ k * (X - C β) ^ (n - k))
    (hw : w = (((n - k : ℕ) : ℂ) * α + (k : ℂ) * β) / n) :
    p.derivative.IsRoot w ∧
      Metric.infDist w (p.rootSet ℂ) = (min k (n - k) : ℝ) / n * ‖α - β‖ := by
  have hk_ne : k ≠ 0 := by omega
  have hnk_pos : 1 ≤ n - k := by omega
  have hnk_ne : n - k ≠ 0 := by omega
  have hn_ne_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hknk_c : (k : ℂ) + ((n - k : ℕ) : ℂ) = (n : ℂ) := by
    norm_cast
    omega
  have hcrit : p.derivative.IsRoot w := by
    rw [IsRoot, hp, derivative_mul, derivative_pow, derivative_pow, derivative_X_sub_C,
      derivative_X_sub_C, mul_one, mul_one]
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m', hm'⟩ : ∃ m', n - k = m' + 1 := ⟨n - k - 1, by omega⟩
    have hlin : (k : ℂ) * (w - β) + ((n - k : ℕ) : ℂ) * (w - α) = 0 := by
      have hmul : (n : ℂ) * w = ((n - k : ℕ) : ℂ) * α + (k : ℂ) * β := by
        rw [hw, mul_div_cancel₀ _ hn_ne_c]
      calc
        (k : ℂ) * (w - β) + ((n - k : ℕ) : ℂ) * (w - α) =
            ((k : ℂ) + ((n - k : ℕ) : ℂ)) * w -
              (((n - k : ℕ) : ℂ) * α + (k : ℂ) * β) := by ring
        _ = (n : ℂ) * w - (((n - k : ℕ) : ℂ) * α + (k : ℂ) * β) := by rw [hknk_c]
        _ = 0 := by rw [hmul, sub_self]
    calc
      (k : ℂ) * (w - α) ^ (k - 1) * (w - β) ^ (n - k) +
          (w - α) ^ k * ((n - k : ℕ) * (w - β) ^ (n - k - 1)) =
          (w - α) ^ k' * (w - β) ^ m' *
            ((k : ℂ) * (w - β) + ((n - k : ℕ) : ℂ) * (w - α)) := by
        have hk_sub : k - 1 = k' := by omega
        have hnk_sub : n - k - 1 = m' := by omega
        rw [hk_sub, hnk_sub]
        nth_rw 1 [hm']
        nth_rw 2 [hk']
        ring
      _ = 0 := by rw [hlin, mul_zero]
  have hp_monic : p.Monic := by
    rw [hp]
    exact ((monic_X_sub_C α).pow k).mul ((monic_X_sub_C β).pow (n - k))
  have hrootSet : p.rootSet ℂ = {α, β} := by
    ext x
    rw [mem_rootSet_of_ne hp_monic.ne_zero, coe_aeval_eq_eval, hp, eval_mul, eval_pow, eval_pow,
      eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C, mul_eq_zero, pow_eq_zero_iff hk_ne,
      pow_eq_zero_iff hnk_ne, sub_eq_zero, sub_eq_zero]
    simp
  have hpair : Metric.infDist w ({α, β} : Set ℂ) = min ‖w - α‖ ‖w - β‖ := by
    have hne_set : ({α, β} : Set ℂ).Nonempty := ⟨α, Set.mem_insert α {β}⟩
    refine le_antisymm ?_ ?_
    · refine le_min ?_ ?_
      · rw [← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem (Set.mem_insert α {β})
      · rw [← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem (Set.mem_insert_of_mem α rfl)
    · rw [Metric.le_infDist hne_set]
      rintro x (rfl | rfl)
      · rw [dist_eq_norm]
        exact min_le_left _ _
      · rw [dist_eq_norm]
        exact min_le_right _ _
  have hwα : w - α = ((k : ℂ) / n) * (β - α) := by
    rw [hw]
    field_simp [hn_ne_c]
    calc
      ((n - k : ℕ) : ℂ) * α + (k : ℂ) * β - α * (n : ℂ) =
          ((n - k : ℕ) : ℂ) * α + (k : ℂ) * β - α * ((k : ℂ) + ((n - k : ℕ) : ℂ)) := by
        rw [hknk_c]
      _ = (k : ℂ) * (β - α) := by ring
  have hwβ : w - β = (((n - k : ℕ) : ℂ) / n) * (α - β) := by
    rw [hw]
    field_simp [hn_ne_c]
    calc
      ((n - k : ℕ) : ℂ) * α + (k : ℂ) * β - β * (n : ℂ) =
          ((n - k : ℕ) : ℂ) * α + (k : ℂ) * β - β * ((k : ℂ) + ((n - k : ℕ) : ℂ)) := by
        rw [hknk_c]
      _ = ((n - k : ℕ) : ℂ) * (α - β) := by ring
  have hnorm_α : ‖w - α‖ = (k : ℝ) / n * ‖α - β‖ := by
    rw [hwα, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast, norm_sub_rev]
  have hnorm_β : ‖w - β‖ = ((n - k : ℕ) : ℝ) / n * ‖α - β‖ := by
    rw [hwβ, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcast_sub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
  have hmin_eq : min ((k : ℝ) / n * ‖α - β‖) (((n - k : ℕ) : ℝ) / n * ‖α - β‖) =
      (min k (n - k) : ℝ) / n * ‖α - β‖ := by
    rw [← hcast_sub]
    rcases le_total k (n - k) with hle | hle
    · have hle_r : (k : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_le.mpr hle
      have hle' : (k : ℝ) / n * ‖α - β‖ ≤ ((n - k : ℕ) : ℝ) / n * ‖α - β‖ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle_r hn_pos.le) (norm_nonneg _)
      rw [min_eq_left hle', min_eq_left hle_r]
    · have hle_r : ((n - k : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hle
      have hle' : ((n - k : ℕ) : ℝ) / n * ‖α - β‖ ≤ (k : ℝ) / n * ‖α - β‖ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle_r hn_pos.le) (norm_nonneg _)
      rw [min_eq_right hle', min_eq_right hle_r]
  refine ⟨hcrit, ?_⟩
  rw [hrootSet, hpair, hnorm_α, hnorm_β, hmin_eq]

private lemma sum_map_eq_of_two_cluster {n k : ℕ} {M : Type*} [AddCommMonoid M]
    {z : Fin n → ℂ} {α β : ℂ}
    (hp : ∏ j : Fin n, (X - C (z j)) = (X - C α) ^ k * (X - C β) ^ (n - k))
    (f : ℂ → M) :
    ∑ j : Fin n, f (z j) = k • f α + (n - k) • f β := by
  have hroots : Finset.univ.val.map z = k • {α} + (n - k) • {β} := by
    have hmul_ne : (X - C α) ^ k * (X - C β) ^ (n - k) ≠ 0 :=
      (((monic_X_sub_C α).pow k).mul ((monic_X_sub_C β).pow (n - k))).ne_zero
    rw [← roots_fin_prod_X_sub_C z, hp, roots_mul hmul_ne, roots_pow, roots_pow,
      roots_X_sub_C, roots_X_sub_C]
  have hsum : (Finset.univ.val.map (fun j ↦ f (z j))).sum =
      ((k • ({α} : Multiset ℂ) + (n - k) • ({β} : Multiset ℂ)).map f).sum := by
    rw [← hroots, Multiset.map_map, Function.comp_def]
  simp only [Multiset.map_add, Multiset.map_nsmul, Multiset.map_singleton,
    Multiset.sum_add, Multiset.sum_nsmul, Multiset.sum_singleton] at hsum
  simpa [Finset.sum_eq_multiset_sum] using hsum

private lemma mem_two_cluster_or {n k : ℕ} {z : Fin n → ℂ} {α β : ℂ}
    (hp : ∏ j : Fin n, (X - C (z j)) = (X - C α) ^ k * (X - C β) ^ (n - k))
    (j : Fin n) :
    z j = α ∨ z j = β := by
  have hj_mem : z j ∈ (∏ i : Fin n, (X - C (z i))).roots := by
    rw [roots_fin_prod_X_sub_C]
    exact Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hmul_ne : (X - C α) ^ k * (X - C β) ^ (n - k) ≠ 0 :=
    (((monic_X_sub_C α).pow k).mul ((monic_X_sub_C β).pow (n - k))).ne_zero
  rw [hp, roots_mul hmul_ne, roots_pow, roots_pow, roots_X_sub_C, roots_X_sub_C,
    Multiset.mem_add, Multiset.mem_nsmul, Multiset.mem_nsmul] at hj_mem
  rcases hj_mem with ⟨_, hmem_α⟩ | ⟨_, hmem_β⟩
  · exact Or.inl (Multiset.mem_singleton.mp hmem_α)
  · exact Or.inr (Multiset.mem_singleton.mp hmem_β)

/-- For a two-cluster polynomial `(X - C α)^k * (X - C β)^(n - k)` (`2 ≤ n`, `1 ≤ k ≤ n - 1`),
`minSumDist z` equals `min k (n - k) * ‖α - β‖`. -/
theorem minSumDist_eq_of_two_cluster {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1)
    (z : Fin n → ℂ) {α β : ℂ}
    (hp : ∏ j : Fin n, (X - C (z j)) = (X - C α) ^ k * (X - C β) ^ (n - k)) :
    minSumDist z = (min k (n - k) : ℝ) * ‖α - β‖ := by
  have hcast_sub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) :=
    Nat.cast_sub (le_trans hk2 (Nat.sub_le n 1))
  have hsumDist : ∀ a : ℂ,
      sumDist z a = (k : ℝ) * ‖α - a‖ + ((n - k : ℕ) : ℝ) * ‖β - a‖ := by
    intro a
    rw [sumDist_def]
    simpa [nsmul_eq_mul] using sum_map_eq_of_two_cluster hp (fun x ↦ ‖x - a‖)
  refine le_antisymm ?_ ?_
  · rw [← hcast_sub]
    rcases le_total k (n - k) with hle | hle
    · have hle_r : (k : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_le.mpr hle
      calc
        minSumDist z ≤ sumDist z β := minSumDist_le z β
        _ = (k : ℝ) * ‖α - β‖ := by simp [hsumDist]
        _ = min (k : ℝ) ((n - k : ℕ) : ℝ) * ‖α - β‖ := by rw [min_eq_left hle_r]
    · have hle_r : ((n - k : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hle
      calc
        minSumDist z ≤ sumDist z α := minSumDist_le z α
        _ = ((n - k : ℕ) : ℝ) * ‖β - α‖ := by simp [hsumDist]
        _ = min (k : ℝ) ((n - k : ℕ) : ℝ) * ‖α - β‖ := by rw [min_eq_right hle_r, norm_sub_rev]
  · let w : ℂ := (((n - k : ℕ) : ℂ) * α + (k : ℂ) * β) / n
    obtain ⟨hcrit, hinf⟩ := isRoot_derivative_of_two_cluster hn hk1 hk2 hp rfl
    have hle := infDist_rootSet_le_minSumDist_div hn z hcrit
    rw [hinf] at hle
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [le_div_iff₀ hn_pos] at hle
    have hmul : (min k (n - k) : ℝ) / n * ‖α - β‖ * n = (min k (n - k) : ℝ) * ‖α - β‖ := by
      field_simp [hn_pos.ne']
    linarith [hle, hmul]

private lemma complex_eq_ofReal_of_re_eq_norm {u : ℂ} (h : u.re = ‖u‖) :
    u = (‖u‖ : ℂ) := by
  have hsq : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [h] at hsq
  have him : u.im = 0 := by nlinarith [sq_nonneg u.im]
  apply Complex.ext
  · simp [h]
  · simp [him]

private lemma eq_star_of_infDist_eq_sumDist_div {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ)
    {w a : ℂ} (hne : ∀ j : Fin n, z j ≠ w) (hsum : ∑ j : Fin n, (z j - w)⁻¹ = 0)
    (hdist : sumDist z a =
      (n : ℝ) * Metric.infDist w ((∏ j : Fin n, (X - C (z j))).rootSet ℂ))
    {j : Fin n} (hja : z j ≠ a) :
    ‖z j - w‖ = Metric.infDist w ((∏ j : Fin n, (X - C (z j))).rootSet ℂ) ∧
      ((z j - a) / (z j - w)).re = ‖(z j - a) / (z j - w)‖ := by
  let d : ℝ := Metric.infDist w ((∏ j : Fin n, (X - C (z j))).rootSet ℂ)
  have hd_pos : 0 < d := infDist_prod_X_sub_C_pos (by omega) z hne
  let u : Fin n → ℂ := fun i ↦ (z i - a) / (z i - w)
  have hu_sum : ∑ i : Fin n, u i = (n : ℂ) := sum_sub_div_sub_eq z hne hsum a
  have hre_sum : ∑ i : Fin n, (u i).re = (n : ℝ) := by
    have := congrArg Complex.re hu_sum
    simpa [Complex.re_sum] using this
  have hnorm_sum_le : ∑ i : Fin n, ‖u i‖ ≤ ∑ i : Fin n, ‖z i - a‖ / d := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hd_pos
      (infDist_prod_X_sub_C_le (by omega) z w i)
  have hdiv_d_eq : ∑ i : Fin n, ‖z i - a‖ / d = (n : ℝ) := by
    rw [← Finset.sum_div, ← sumDist_def, hdist, mul_div_cancel_right₀ _ hd_pos.ne']
  have hre_le_norm : ∀ i : Fin n, (u i).re ≤ ‖u i‖ := fun i ↦ Complex.re_le_norm (u i)
  have hnorm_sum_eq : ∑ i : Fin n, ‖u i‖ = (n : ℝ) := by
    have h1 : (n : ℝ) ≤ ∑ i : Fin n, ‖u i‖ := by
      rw [← hre_sum]
      exact Finset.sum_le_sum fun i _ ↦ hre_le_norm i
    have h2 : ∑ i : Fin n, ‖u i‖ ≤ (n : ℝ) := hnorm_sum_le.trans_eq hdiv_d_eq
    linarith
  have hu_re_eq : (u j).re = ‖u j‖ := by
    have hdiff_sum : ∑ i : Fin n, (‖u i‖ - (u i).re) = 0 := by
      rw [Finset.sum_sub_distrib, hre_sum, hnorm_sum_eq, sub_self]
    have hterm : ‖u j‖ - (u j).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sub_nonneg.mpr (hre_le_norm i))).mp
        hdiff_sum j (Finset.mem_univ j)
    linarith
  have hnorm_div_eq : ‖u j‖ = ‖z j - a‖ / d := by
    have hdiff_sum : ∑ i : Fin n, (‖z i - a‖ / d - ‖u i‖) = 0 := by
      rw [Finset.sum_sub_distrib, hdiv_d_eq, hnorm_sum_eq, sub_self]
    have hterm : ‖z j - a‖ / d - ‖u j‖ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sub_nonneg.mpr (by
        rw [norm_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hd_pos
          (infDist_prod_X_sub_C_le (by omega) z w i)))).mp hdiff_sum j (Finset.mem_univ j)
    linarith
  have hja_pos : 0 < ‖z j - a‖ := norm_sub_pos_iff.mpr hja
  have h1 : ‖z j - a‖ / ‖z j - w‖ = ‖z j - a‖ / d := by
    simpa [u, norm_div] using hnorm_div_eq
  have h2 : ‖z j - a‖ * ‖z j - w‖⁻¹ = ‖z j - a‖ * d⁻¹ := by
    simpa [div_eq_mul_inv] using h1
  have hzw_norm : ‖z j - w‖ = d := inv_inj.mp (mul_left_cancel₀ hja_pos.ne' h2)
  exact ⟨hzw_norm, hu_re_eq⟩

private lemma root_eq_or_opposite_of_median_mem {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) {w a : ℂ}
    (hne : ∀ j : Fin n, z j ≠ w) (hsum : ∑ j : Fin n, (z j - w)⁻¹ = 0)
    (hdist : sumDist z a =
      (n : ℝ) * Metric.infDist w ((∏ j : Fin n, (X - C (z j))).rootSet ℂ))
    {j₀ : Fin n} (hj₀ : z j₀ = a) (j : Fin n) :
    z j = a ∨
      z j = w - ((Metric.infDist w ((∏ i : Fin n, (X - C (z i))).rootSet ℂ) / ‖a - w‖ : ℝ) : ℂ) *
        (a - w) := by
  let d : ℝ := Metric.infDist w ((∏ i : Fin n, (X - C (z i))).rootSet ℂ)
  have hd_pos : 0 < d := infDist_prod_X_sub_C_pos (by omega) z hne
  have hd_le_aw : d ≤ ‖a - w‖ := by
    rw [← hj₀]
    exact infDist_prod_X_sub_C_le (by omega) z w j₀
  have haw_pos : 0 < ‖a - w‖ := lt_of_lt_of_le hd_pos hd_le_aw
  by_cases hja : z j = a
  · exact Or.inl hja
  · right
    obtain ⟨hzw_norm, hu_re_eq⟩ :=
      eq_star_of_infDist_eq_sumDist_div hn z hne hsum hdist hja
    let u : ℂ := (z j - a) / (z j - w)
    let r : ℝ := ‖u‖
    have hr_pos : 0 < r := by
      dsimp [r, u]
      rw [norm_div]
      exact div_pos (norm_sub_pos_iff.mpr hja) (norm_sub_pos_iff.mpr (hne j))
    have hu_real : u = (r : ℂ) := complex_eq_ofReal_of_re_eq_norm hu_re_eq
    have hzw_ne : z j - w ≠ 0 := sub_ne_zero.mpr (hne j)
    have h1u : 1 - u = (a - w) / (z j - w) := by
      dsimp [u]
      field_simp [hzw_ne]
      ring
    have h1u_norm : ‖1 - u‖ = ‖a - w‖ / d := by
      rw [h1u, norm_div, hzw_norm]
    have h1u_real : 1 - u = ((1 - r : ℝ) : ℂ) := by
      rw [hu_real, Complex.ofReal_sub, Complex.ofReal_one]
    have h1u_abs : |1 - r| = ‖a - w‖ / d := by
      rw [← h1u_norm, h1u_real, Complex.norm_real]
      rfl
    have h1u_neg : 1 - r < 0 := by
      by_contra hnonneg
      push Not at hnonneg
      have habs : |1 - r| = 1 - r := abs_of_nonneg hnonneg
      have hge : 1 ≤ ‖a - w‖ / d := (one_le_div hd_pos).mpr hd_le_aw
      linarith
    have h1u_val : 1 - r = -(‖a - w‖ / d) := by
      rw [abs_of_neg h1u_neg] at h1u_abs
      linarith
    have hratio : (a - w) / (z j - w) = ((-(‖a - w‖ / d) : ℝ) : ℂ) := by
      rw [← h1u, h1u_real, h1u_val]
    have hrat_ne : ((-(‖a - w‖ / d) : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact neg_ne_zero.mpr (div_pos haw_pos hd_pos).ne'
    have hzw_eq : z j - w = -((d / ‖a - w‖ : ℝ) : ℂ) * (a - w) := by
      have hmul := (div_eq_iff hzw_ne).mp hratio
      have hinv : ((-(‖a - w‖ / d) : ℝ) : ℂ)⁻¹ = -((d / ‖a - w‖ : ℝ) : ℂ) := by
        push_cast
        field_simp [hd_pos.ne', haw_pos.ne']
      calc
        z j - w = ((-(‖a - w‖ / d) : ℝ) : ℂ)⁻¹ *
            (((-(‖a - w‖ / d) : ℝ) : ℂ) * (z j - w)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hrat_ne, one_mul]
        _ = ((-(‖a - w‖ / d) : ℝ) : ℂ)⁻¹ * (a - w) := by rw [← hmul]
        _ = -((d / ‖a - w‖ : ℝ) : ℂ) * (a - w) := by rw [hinv]
    linear_combination hzw_eq

private lemma eq_cluster_of_median_mem {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) {w a : ℂ}
    (hne : ∀ j : Fin n, z j ≠ w) (hsum : ∑ j : Fin n, (z j - w)⁻¹ = 0)
    (hdist : sumDist z a =
      (n : ℝ) * Metric.infDist w ((∏ j : Fin n, (X - C (z j))).rootSet ℂ))
    (ha : ∃ j₀ : Fin n, z j₀ = a) :
    ∃ (k : ℕ) (α β : ℂ), 1 ≤ k ∧ k ≤ n - 1 ∧
      ∏ j : Fin n, (X - C (z j)) = (X - C α) ^ k * (X - C β) ^ (n - k) ∧
      w = (((n - k : ℕ) : ℂ) * α + (k : ℂ) * β) / n := by
  let d : ℝ := Metric.infDist w ((∏ j : Fin n, (X - C (z j))).rootSet ℂ)
  have hd_pos : 0 < d := infDist_prod_X_sub_C_pos (by omega) z hne
  obtain ⟨j₀, hj₀⟩ := ha
  have haw_ne : a - w ≠ 0 := by
    rw [← hj₀]
    exact sub_ne_zero.mpr (hne j₀)
  have hd_le_aw : d ≤ ‖a - w‖ := by
    rw [← hj₀]
    exact infDist_prod_X_sub_C_le (by omega) z w j₀
  have haw_pos : 0 < ‖a - w‖ := lt_of_lt_of_le hd_pos hd_le_aw
  let β : ℂ := w - ((d / ‖a - w‖ : ℝ) : ℂ) * (a - w)
  have hdich : ∀ j : Fin n, z j = a ∨ z j = β :=
    root_eq_or_opposite_of_median_mem hn z hne hsum hdist hj₀
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ z j = a
  let k : ℕ := S.card
  have hk1 : 1 ≤ k :=
    Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  have hk_le_n : k ≤ n := by
    calc
      k ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
      _ = n := Fintype.card_fin n
  have hk2 : k ≤ n - 1 := by
    by_contra hk_ge
    have hk_eq : k = n := by omega
    have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simpa [k] using hk_eq)
    have hz_all : ∀ j : Fin n, z j = a := fun j ↦ by
      have hj : j ∈ S := by
        rw [hS_univ]
        exact Finset.mem_univ j
      exact (Finset.mem_filter.mp hj).2
    have hsum_all : ∑ j : Fin n, (z j - w)⁻¹ = (n : ℂ) * (a - w)⁻¹ := by
      simp_rw [hz_all, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_all, mul_eq_zero] at hsum
    rcases hsum with hn0 | haw0
    · exact absurd hn0 (Nat.cast_ne_zero.mpr (by omega))
    · exact haw_ne (inv_eq_zero.mp haw0)
  have hprod : ∏ j : Fin n, (X - C (z j)) = (X - C a) ^ k * (X - C β) ^ (n - k) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j ↦ z j = a)]
    have hleft : (∏ j ∈ Finset.univ.filter (fun j ↦ z j = a), (X - C (z j))) =
        (X - C a) ^ k := by
      calc
        (∏ j ∈ S, (X - C (z j))) = ∏ _j ∈ S, (X - C a) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [(Finset.mem_filter.mp hj).2]
        _ = (X - C a) ^ k := by rw [Finset.prod_const]
    have hcompl_card : (Finset.univ.filter (fun j : Fin n ↦ ¬ z j = a)).card = n - k := by
      have hcards := Finset.card_filter_add_card_filter_not (fun j : Fin n ↦ z j = a)
        (s := Finset.univ)
      rw [Finset.card_univ, Fintype.card_fin] at hcards
      change k + (Finset.univ.filter (fun j : Fin n ↦ ¬ z j = a)).card = n at hcards
      omega
    have hright : (∏ j ∈ Finset.univ.filter (fun j ↦ ¬ z j = a), (X - C (z j))) =
        (X - C β) ^ (n - k) := by
      calc
        (∏ j ∈ Finset.univ.filter (fun j ↦ ¬ z j = a), (X - C (z j))) =
            ∏ _j ∈ Finset.univ.filter (fun j ↦ ¬ z j = a), (X - C β) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hne_a : z j ≠ a := (Finset.mem_filter.mp hj).2
          rw [(hdich j).resolve_left hne_a]
        _ = (X - C β) ^ (n - k) := by rw [Finset.prod_const, hcompl_card]
    rw [hleft, hright]
  have hw_eq : w = (((n - k : ℕ) : ℂ) * a + (k : ℂ) * β) / n := by
    have hβ_ne : β - w ≠ 0 := by
      have hsc_pos : d / ‖a - w‖ ≠ 0 := (div_pos hd_pos haw_pos).ne'
      dsimp [β]
      rw [sub_sub_cancel_left]
      exact neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hsc_pos) haw_ne)
    have hsum_split : ∑ j : Fin n, (z j - w)⁻¹ =
        (k : ℂ) * (a - w)⁻¹ + ((n - k : ℕ) : ℂ) * (β - w)⁻¹ := by
      have := sum_map_eq_of_two_cluster hprod (fun x ↦ (x - w)⁻¹)
      simpa [nsmul_eq_mul] using this
    rw [hsum_split] at hsum
    have hknk_c : (k : ℂ) + ((n - k : ℕ) : ℂ) = (n : ℂ) := by
      norm_cast
      omega
    have hn_ne_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcleared : (k : ℂ) * (β - w) + ((n - k : ℕ) : ℂ) * (a - w) = 0 := by
      calc
        (k : ℂ) * (β - w) + ((n - k : ℕ) : ℂ) * (a - w) =
            (a - w) * (β - w) *
              ((k : ℂ) * (a - w)⁻¹ + ((n - k : ℕ) : ℂ) * (β - w)⁻¹) := by
          field_simp [haw_ne, hβ_ne]
        _ = 0 := by rw [hsum, mul_zero]
    have hnw : (n : ℂ) * w = ((n - k : ℕ) : ℂ) * a + (k : ℂ) * β := by
      calc
        (n : ℂ) * w = ((k : ℂ) + ((n - k : ℕ) : ℂ)) * w := by rw [hknk_c]
        _ = ((n - k : ℕ) : ℂ) * a + (k : ℂ) * β -
              ((k : ℂ) * (β - w) + ((n - k : ℕ) : ℂ) * (a - w)) := by ring
        _ = ((n - k : ℕ) : ℂ) * a + (k : ℂ) * β := by rw [hcleared, sub_zero]
    exact eq_div_of_mul_eq hn_ne_c (by rw [mul_comm, hnw])
  exact ⟨k, a, β, hk1, hk2, hprod, hw_eq⟩

private lemma equidistant_centered_of_median_not_mem {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ)
    {w a : ℂ} (hne : ∀ j : Fin n, z j ≠ w) (hsum : ∑ j : Fin n, (z j - w)⁻¹ = 0)
    (hdist : sumDist z a =
      (n : ℝ) * Metric.infDist w ((∏ j : Fin n, (X - C (z j))).rootSet ℂ))
    (ha : ∀ j : Fin n, z j ≠ a) :
    (∀ i j : Fin n, ‖z i - w‖ = ‖z j - w‖) ∧ ∑ j : Fin n, (z j - w) = 0 := by
  let d : ℝ := Metric.infDist w ((∏ j : Fin n, (X - C (z j))).rootSet ℂ)
  have hd_pos : 0 < d := infDist_prod_X_sub_C_pos (by omega) z hne
  have hnorm_all : ∀ j : Fin n, ‖z j - w‖ = d := fun j ↦
    (eq_star_of_infDist_eq_sumDist_div hn z hne hsum hdist (ha j)).1
  have heq : ∀ i j : Fin n, ‖z i - w‖ = ‖z j - w‖ :=
    fun i j ↦ (hnorm_all i).trans (hnorm_all j).symm
  have hsum_zero : ∑ j : Fin n, (z j - w) = 0 := by
    have hterm : ∀ j : Fin n, (z j - w)⁻¹ = (d ^ 2 : ℂ)⁻¹ * conj (z j - w) := fun j ↦
      inv_eq_inv_sq_mul_conj hd_pos.ne' (hnorm_all j)
    have hconj_sum : (d ^ 2 : ℂ)⁻¹ * conj (∑ j : Fin n, (z j - w)) = 0 := by
      rw [map_sum, Finset.mul_sum]
      simp_rw [← hterm, hsum]
    have hd2_inv_ne : (d ^ 2 : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hd_pos.ne'))
    have hconj : conj (∑ j : Fin n, (z j - w)) = 0 :=
      (mul_eq_zero.mp hconj_sum).resolve_left hd2_inv_ne
    exact star_eq_zero.mp hconj
  exact ⟨heq, hsum_zero⟩

/-- Complete characterization of equality in `infDist_rootSet_le_minSumDist_div`: equality holds if
and only if either all `z j` are equidistant from `w` and centered at `w`, or
`∏ j : Fin n, (X - C (z j))` factors as `(X - C α) ^ k * (X - C β) ^ (n - k)` for some
`1 ≤ k ≤ n - 1` with `w = (((n - k : ℕ) : ℂ) * α + (k : ℂ) * β) / n`. -/
theorem infDist_rootSet_eq_minSumDist_div_iff {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) {w : ℂ}
    (hw : (∏ j : Fin n, (X - C (z j))).derivative.IsRoot w) :
    Metric.infDist w ((∏ j : Fin n, (X - C (z j))).rootSet ℂ) = minSumDist z / n ↔
      ((∀ i j : Fin n, ‖z i - w‖ = ‖z j - w‖) ∧ ∑ j : Fin n, (z j - w) = 0) ∨
      (∃ (k : ℕ) (α β : ℂ), 1 ≤ k ∧ k ≤ n - 1 ∧
        ∏ j : Fin n, (X - C (z j)) = (X - C α) ^ k * (X - C β) ^ (n - k) ∧
        w = (((n - k : ℕ) : ℂ) * α + (k : ℂ) * β) / n) := by
  constructor
  · intro heq
    let p : ℂ[X] := ∏ j : Fin n, (X - C (z j))
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    obtain ⟨a, ha_min⟩ := exists_sumDist_eq_minSumDist (by omega) z
    have hdist : sumDist z a = (n : ℝ) * Metric.infDist w (p.rootSet ℂ) := by
      rw [ha_min, heq]
      field_simp [hn_pos.ne']
    by_cases hpw : p.eval w = 0
    · left
      have hp0 : p ≠ 0 := (prod_X_sub_C_monic z).ne_zero
      have hw_mem : w ∈ p.rootSet ℂ := (mem_rootSet_of_ne hp0).mpr (by simpa using hpw)
      have hinf0 : Metric.infDist w (p.rootSet ℂ) = 0 := Metric.infDist_zero_of_mem hw_mem
      rw [hinf0, mul_zero, sumDist_def] at hdist
      have hza : ∀ j : Fin n, z j = a := fun j ↦
        sub_eq_zero.mp (norm_eq_zero.mp
          ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ norm_nonneg _)).mp hdist j
            (Finset.mem_univ j)))
      have hzw_ex : ∃ j₀ : Fin n, z j₀ = w := by
        by_contra hne
        push Not at hne
        exact ((eval_prod_X_sub_C_ne_zero_iff z).mpr hne) hpw
      obtain ⟨j₀, hj₀⟩ := hzw_ex
      have hzw : ∀ j : Fin n, z j = w := fun j ↦ (hza j).trans ((hza j₀).symm.trans hj₀)
      refine ⟨fun i j ↦ by simp [hzw i, hzw j], ?_⟩
      simp [hzw]
    · have hne : ∀ j : Fin n, z j ≠ w := (eval_prod_X_sub_C_ne_zero_iff z).mp hpw
      have hsum : ∑ j : Fin n, (z j - w)⁻¹ = 0 :=
        sum_inv_sub_eq_zero_of_isRoot_derivative z hw hpw
      by_cases ha_mem : ∃ j₀ : Fin n, z j₀ = a
      · exact Or.inr (eq_cluster_of_median_mem hn z hne hsum hdist ha_mem)
      · push Not at ha_mem
        exact Or.inl (equidistant_centered_of_median_not_mem hn z hne hsum hdist ha_mem)
  · rintro (⟨heq, hsum⟩ | ⟨k, α, β, hk1, hk2, hp, hw_eq⟩)
    · exact (isRoot_derivative_of_equidistant_centered hn z heq hsum).2.2
    · have h1 := (isRoot_derivative_of_two_cluster hn hk1 hk2 hp hw_eq).2
      have h2 := minSumDist_eq_of_two_cluster hn hk1 hk2 z hp
      rw [h1, h2, div_mul_eq_mul_div]

/-- When `α = β` or `2 * k = n`, the two-cluster configuration satisfies the equidistant-centered
condition. -/
theorem two_cluster_subset_equidistant_centered {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n - 1) (z : Fin n → ℂ) {α β w : ℂ}
    (hp : ∏ j : Fin n, (X - C (z j)) = (X - C α) ^ k * (X - C β) ^ (n - k))
    (hw : w = (((n - k : ℕ) : ℂ) * α + (k : ℂ) * β) / n) (hcase : α = β ∨ 2 * k = n) :
    (∀ i j : Fin n, ‖z i - w‖ = ‖z j - w‖) ∧ ∑ j : Fin n, (z j - w) = 0 := by
  have hn_ne_c : (n : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) hn))
  have hkn : k ≤ n := le_trans hk2 (Nat.sub_le n 1)
  have hknk_c : (k : ℂ) + ((n - k : ℕ) : ℂ) = (n : ℂ) := by
    norm_cast
    exact Nat.add_sub_cancel' hkn
  have hmem : ∀ j : Fin n, z j = α ∨ z j = β := mem_two_cluster_or hp
  have hsum_eval : ∑ j : Fin n, (z j - w) =
      (k : ℂ) * (α - w) + ((n - k : ℕ) : ℂ) * (β - w) := by
    simpa [nsmul_eq_mul] using sum_map_eq_of_two_cluster hp (fun x ↦ x - w)
  rcases hcase with rfl | hhalf
  · have hw_eq : w = α := by
      rw [hw]
      calc
        (((n - k : ℕ) : ℂ) * α + (k : ℂ) * α) / n =
            (((k : ℂ) + ((n - k : ℕ) : ℂ)) * α) / n := by ring
        _ = (n : ℂ) * α / n := by rw [hknk_c]
        _ = α := by rw [mul_div_cancel_left₀ _ hn_ne_c]
    have hzw : ∀ j : Fin n, z j = α := fun j ↦ by
      rcases hmem j with h | h <;> exact h
    refine ⟨fun i j ↦ by simp [hzw i, hzw j], ?_⟩
    simp [hzw, hw_eq]
  · have hnk_eq : n - k = k := by omega
    have hw_mid : w = (α + β) / 2 := by
      have hn_eq : (n : ℂ) = 2 * (k : ℂ) := by exact_mod_cast hhalf.symm
      have hk_ne_c : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk1)
      rw [hw, hnk_eq, hn_eq]
      field_simp [hk_ne_c]
    have hnorm_αβ : ‖α - w‖ = ‖β - w‖ := by
      have h1 : α - w = (α - β) / 2 := by rw [hw_mid]; ring
      have h2 : β - w = -((α - β) / 2) := by rw [hw_mid]; ring
      rw [h1, h2, norm_neg]
    refine ⟨fun i j ↦ ?_, ?_⟩
    · rcases hmem i with hi | hi <;> rcases hmem j with hj | hj <;>
        simp [hi, hj, hnorm_αβ]
    · rw [hsum_eval, hnk_eq, hw_mid]
      ring

/-- Non-vacuity witness for Case (i) of the geometric-median characterization, using the three cube
roots of unity centered at `w = 0`, which do not form a two-cluster configuration. -/
theorem proposition2_witness_case_i :
    let z : Fin 3 → ℂ :=
      ![(1 : ℂ), (-1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I,
        (-1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I]
    (∏ j : Fin 3, (X - C (z j))).derivative.IsRoot 0 ∧
      Metric.infDist (0 : ℂ) ((∏ j : Fin 3, (X - C (z j))).rootSet ℂ) = 1 ∧
      minSumDist z = 3 ∧
      Metric.infDist (0 : ℂ) ((∏ j : Fin 3, (X - C (z j))).rootSet ℂ) =
        minSumDist z / 3 ∧
      ((∀ i j : Fin 3, ‖z i - 0‖ = ‖z j - 0‖) ∧ ∑ j : Fin 3, (z j - 0) = 0) ∧
      ¬ (∃ (k : ℕ) (α β : ℂ), 1 ≤ k ∧ k ≤ 3 - 1 ∧
        ∏ j : Fin 3, (X - C (z j)) = (X - C α) ^ k * (X - C β) ^ (3 - k) ∧
        (0 : ℂ) = (((3 - k : ℕ) : ℂ) * α + (k : ℂ) * β) / 3) := by
  intro z
  have hz0 : z 0 = 1 := rfl
  have hz1 : z 1 = (-1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I := rfl
  have hz2 : z 2 = (-1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I := rfl
  have hn0 : ‖z 0 - 0‖ = 1 := by simp [hz0]
  have hn1 : ‖z 1 - 0‖ = 1 := by
    rw [sub_zero, hz1, Complex.norm_eq_sqrt_sq_add_sq]
    have hre : ((-1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I).re = -1 / 2 := by
      simp
    have him : ((-1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I).im = Real.sqrt 3 / 2 := by
      simp
    rw [hre, him]
    have hsq : (-1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [hsq, Real.sqrt_one]
  have hn2 : ‖z 2 - 0‖ = 1 := by
    rw [sub_zero, hz2, Complex.norm_eq_sqrt_sq_add_sq]
    have hre : ((-1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I).re = -1 / 2 := by
      simp
    have him : ((-1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I).im = -(Real.sqrt 3 / 2) := by
      simp
    rw [hre, him]
    have hsq : (-1 / 2 : ℝ) ^ 2 + (-(Real.sqrt 3 / 2)) ^ 2 = 1 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [hsq, Real.sqrt_one]
  have hnorm_all : ∀ j : Fin 3, ‖z j - 0‖ = 1 := fun j ↦ by
    fin_cases j
    · exact hn0
    · exact hn1
    · exact hn2
  have heq : ∀ i j : Fin 3, ‖z i - 0‖ = ‖z j - 0‖ := fun i j ↦ by
    rw [hnorm_all i, hnorm_all j]
  have hsum : ∑ j : Fin 3, (z j - 0) = 0 := by
    rw [Fin.sum_univ_three, hz0, hz1, hz2]
    ring
  obtain ⟨hcrit, hmin, hinf⟩ :=
    isRoot_derivative_of_equidistant_centered (by norm_num) z heq hsum
  have hsumDist : sumDist z 0 = 3 := by
    rw [sumDist_def, Fin.sum_univ_three, hn0, hn1, hn2]
    norm_num
  have hmin_eq : minSumDist z = 3 := hmin.symm.trans hsumDist
  have hinf_eq : Metric.infDist (0 : ℂ) ((∏ j : Fin 3, (X - C (z j))).rootSet ℂ) = 1 := by
    rw [hinf, hmin_eq]
    norm_num
  have hnot_two : ¬ (∃ (k : ℕ) (α β : ℂ), 1 ≤ k ∧ k ≤ 3 - 1 ∧
      ∏ j : Fin 3, (X - C (z j)) = (X - C α) ^ k * (X - C β) ^ (3 - k) ∧
      (0 : ℂ) = (((3 - k : ℕ) : ℂ) * α + (k : ℂ) * β) / 3) := by
    rintro ⟨k, α, β, _, _, hprod, _⟩
    have hmem : ∀ j : Fin 3, z j = α ∨ z j = β := mem_two_cluster_or hprod
    have h01 : z 0 ≠ z 1 := by
      intro h
      have hre := congrArg Complex.re h
      rw [hz0, hz1] at hre
      norm_num at hre
    have h02 : z 0 ≠ z 2 := by
      intro h
      have hre := congrArg Complex.re h
      rw [hz0, hz2] at hre
      norm_num at hre
    have h12 : z 1 ≠ z 2 := by
      intro h
      have hdiff : z 1 - z 2 = (Real.sqrt 3 : ℂ) * Complex.I := by
        rw [hz1, hz2]
        ring
      rw [h, sub_self] at hdiff
      have hmul : (Real.sqrt 3 : ℂ) = 0 :=
        (mul_eq_zero.mp hdiff.symm).resolve_right Complex.I_ne_zero
      have hsqrt : Real.sqrt 3 = 0 := Complex.ofReal_eq_zero.mp hmul
      exact (Real.sqrt_pos.mpr (by norm_num)).ne' hsqrt
    rcases hmem 0 with h0 | h0 <;> rcases hmem 1 with h1 | h1 <;>
      rcases hmem 2 with h2 | h2
    · exact h01 (h0.trans h1.symm)
    · exact h01 (h0.trans h1.symm)
    · exact h02 (h0.trans h2.symm)
    · exact h12 (h1.trans h2.symm)
    · exact h12 (h1.trans h2.symm)
    · exact h02 (h0.trans h2.symm)
    · exact h01 (h0.trans h1.symm)
    · exact h01 (h0.trans h1.symm)
  exact ⟨hcrit, hinf_eq, hmin_eq, hinf, ⟨heq, hsum⟩, hnot_two⟩

/-- Non-vacuity witness for Case (ii) of the geometric-median characterization, using
`z = ![0, 3, 3]` and `w = 1`, which is not equidistant from `w`. -/
theorem proposition2_witness_case_ii :
    let z : Fin 3 → ℂ := ![0, 3, 3]
    (∏ j : Fin 3, (X - C (z j))).derivative.IsRoot 1 ∧
      Metric.infDist (1 : ℂ) ((∏ j : Fin 3, (X - C (z j))).rootSet ℂ) = 1 ∧
      minSumDist z = 3 ∧
      Metric.infDist (1 : ℂ) ((∏ j : Fin 3, (X - C (z j))).rootSet ℂ) =
        minSumDist z / 3 ∧
      ¬ ((∀ i j : Fin 3, ‖z i - 1‖ = ‖z j - 1‖) ∧ ∑ j : Fin 3, (z j - 1) = 0) ∧
      (∃ (k : ℕ) (α β : ℂ), 1 ≤ k ∧ k ≤ 3 - 1 ∧
        ∏ j : Fin 3, (X - C (z j)) = (X - C α) ^ k * (X - C β) ^ (3 - k) ∧
        (1 : ℂ) = (((3 - k : ℕ) : ℂ) * α + (k : ℂ) * β) / 3) := by
  intro z
  have hprod : ∏ j : Fin 3, (X - C (z j)) = (X - C 0) ^ 1 * (X - C 3) ^ (3 - 1) := by
    rw [Fin.prod_univ_three]
    change (X - C 0) * (X - C 3) * (X - C 3) = (X - C 0) ^ 1 * (X - C 3) ^ 2
    ring
  have hw : (1 : ℂ) = (((3 - 1 : ℕ) : ℂ) * 0 + ((1 : ℕ) : ℂ) * 3) / ((3 : ℕ) : ℂ) := by
    norm_num
  obtain ⟨hcrit, hinf_two⟩ :=
    isRoot_derivative_of_two_cluster (n := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num)
      hprod hw
  have hmin : minSumDist z = 3 := by
    rw [minSumDist_eq_of_two_cluster (n := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num)
      z hprod]
    norm_num
  have hinf : Metric.infDist (1 : ℂ) ((∏ j : Fin 3, (X - C (z j))).rootSet ℂ) = 1 := by
    rw [hinf_two]
    norm_num
  have hratio : Metric.infDist (1 : ℂ) ((∏ j : Fin 3, (X - C (z j))).rootSet ℂ) =
      minSumDist z / 3 := by
    rw [hinf, hmin]
    norm_num
  have hnot_one : ¬ ((∀ i j : Fin 3, ‖z i - 1‖ = ‖z j - 1‖) ∧ ∑ j : Fin 3, (z j - 1) = 0) := by
    rintro ⟨heq, _⟩
    have h01 := heq 0 1
    have h0 : z 0 = 0 := rfl
    have h1 : z 1 = 3 := rfl
    rw [h0, h1] at h01
    norm_num at h01
  exact ⟨hcrit, hinf, hmin, hratio, hnot_one,
    ⟨1, 0, 3, by norm_num, by norm_num, hprod, by norm_num⟩⟩

end Papers.arxiv_2608_30284
