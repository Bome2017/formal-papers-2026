module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Wang, "Sparse Polynomial-Weighted
   Expansions", arXiv:2606.24972 (v4), https://arxiv.org/abs/2606.24972. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24972.Defs
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Carries, Local Scale, and Window Complexity

This module establishes the properties of the increasing enumeration of an infinite support
$S \subseteq \mathbb{N}$, the carry recurrence, eventual integrality, polynomial upper bound, and
logarithmic gap bound for normalized rational polynomial-weighted expansions, the degree-zero
bounded-gap window density estimate, the local scale estimates on admissible windows
$I = (N, N + W]$ with $N^\theta \le W \le N$, and the window-mass, short-window, and positive-word
entropy bounds under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_24972.supportEnum_strictMono`, `supportEnum_mem`,
  `mem_iff_exists_supportEnum`, `supportGap_pos`, `supportEnum_add_supportGap`,
  `notMem_Ioo_supportEnum`, `wordSpan_windowWord`, `forall_mem_windowWord_pos`.
- `Papers.arxiv_2606_24972.carrySeq_succ`, `carrySeq_mem_int`, `carryBoundConst`,
  `carrySeq_bounds`, `gapBoundConst`, `supportGap_le_logb_add`.
- `Papers.arxiv_2606_24972.window_density_of_bounded_gaps`,
  `window_density_of_natDegree_eq_zero`.
- `Papers.arxiv_2606_24972.logScale`, `logScale_ge_of_pow_le`, `exists_mul_logScale_pow_le_rpow`,
  `windowCount`, `windowDensity`, `windowWordLen`, `windowDensity_ge_inv_logScale`,
  `windowWordLen_tendsto_unif`, `windowWordLen_lt_windowCount`,
  `supportEnum_le_three_mul_and_window_disp`, `supportEnum_le_add_mul_width`.
- `Papers.arxiv_2606_24972.windowIndexSet`, `windowSpan_le`, `sum_windowSpan_ge`,
  `sum_windowSpan_ge_one_sub_mul`, `sum_short_windowSpan_le`, `positiveWords`,
  `card_positiveWords_le`, `card_positiveWords_le_rpow_add`, `tendsto_wordEntropyExp_nhdsGT_zero`.

## Source correspondence

- `EP260_v5.tex`, Section 2, lines 256–416 (`arXiv:2606.24972v4`),
  covering `\label{lem:carries}`, degree-zero window density, `\label{lem:localscale}`,
  `\label{lem:windows}`, and `\label{eq:short}`.
-/

public section

namespace Papers.arxiv_2606_24972

open Polynomial

/-! ### Support enumeration and gap basics -/

/-- Strict monotonicity of `supportEnum S` when `S` is infinite. -/
theorem supportEnum_strictMono {S : Set ℕ} (hS_inf : S.Infinite) :
    StrictMono (supportEnum S) := fun _ _ hij ↦ by
  rw [supportEnum_def, supportEnum_def]; exact Nat.nth_strictMono (p := (· ∈ S)) hS_inf hij

/-- Every value `supportEnum S i` belongs to `S` when `S` is infinite. -/
theorem supportEnum_mem {S : Set ℕ} (hS_inf : S.Infinite) (i : ℕ) : supportEnum S i ∈ S := by
  rw [supportEnum_def]; exact Nat.nth_mem_of_infinite (p := (· ∈ S)) hS_inf i

/-- Characterization of membership in an infinite set `S ⊆ ℕ` as the range of `supportEnum S`. -/
theorem mem_iff_exists_supportEnum {S : Set ℕ} (hS_inf : S.Infinite) (n : ℕ) :
    n ∈ S ↔ ∃ i : ℕ, supportEnum S i = n := by
  classical
  refine ⟨fun hn ↦ ⟨Nat.count (· ∈ S) n, ?_⟩, fun ⟨i, hi⟩ ↦ hi ▸ supportEnum_mem hS_inf i⟩
  rw [supportEnum_def]; exact Nat.nth_count hn

/-- Every consecutive support gap $g_i = a_{i+1} - a_i$ of an infinite support is at least $1$. -/
theorem supportGap_pos {S : Set ℕ} (hS_inf : S.Infinite) (i : ℕ) : 1 ≤ supportGap S i := by
  have := supportEnum_strictMono hS_inf (show i < i + 1 by omega); rw [supportGap_def]; omega

/-- Additive step identity $a_i + g_i = a_{i+1}$ for `supportEnum` and `supportGap`. -/
theorem supportEnum_add_supportGap {S : Set ℕ} (hS_inf : S.Infinite) (i : ℕ) :
    supportEnum S i + supportGap S i = supportEnum S (i + 1) := by
  have := supportEnum_strictMono hS_inf (show i < i + 1 by omega); rw [supportGap_def]; omega

/-- No element of `S` lies strictly between consecutive support elements $a_i$ and $a_{i+1}$. -/
theorem notMem_Ioo_supportEnum {S : Set ℕ} (hS_inf : S.Infinite) (i : ℕ) {n : ℕ}
    (h1 : supportEnum S i < n) (h2 : n < supportEnum S (i + 1)) : n ∉ S := fun hn ↦ by
  rw [supportEnum_def] at h1 h2
  have := (Nat.nth_add_one_le_iff (p := (· ∈ S)) hS_inf hn).mpr h1; omega

/-- Telescoping identity identifying the sum of `windowWord S k m` with `windowSpan S k m`. -/
theorem wordSpan_windowWord {S : Set ℕ} (hS_inf : S.Infinite) (k m : ℕ) :
    wordSpan (windowWord S k m) = windowSpan S k m := by
  induction m with
  | zero => rw [windowWord_def, windowSpan_def]; simp
  | succ m ih =>
    have hmono := (supportEnum_strictMono hS_inf).monotone
    have h1 := hmono (show k ≤ k + m by omega); have h2 := hmono (show k + m ≤ k + m + 1 by omega)
    have hrw : windowWord S k (m + 1) = windowWord S k m ++ [supportGap S (k + m)] := by
      rw [windowWord_def, windowWord_def, List.range_succ, List.map_append, List.map_singleton]
    rw [hrw, wordSpan_append, ih, wordSpan_cons, wordSpan_nil, add_zero, windowSpan_def,
      windowSpan_def, supportGap_def, show k + (m + 1) = k + m + 1 by omega]; omega

/-- Every entry of the forward $m$-gap word `windowWord S k m` is at least $1$. -/
theorem forall_mem_windowWord_pos {S : Set ℕ} (hS_inf : S.Infinite) (k m : ℕ) :
    ∀ g ∈ windowWord S k m, 1 ≤ g := by
  intro g hg; rw [windowWord_def, List.mem_map] at hg
  rcases hg with ⟨r, _, rfl⟩; exact supportGap_pos hS_inf (k + r)

private theorem le_supportEnum_self {S : Set ℕ} (hS_inf : S.Infinite) (i : ℕ) :
    i ≤ supportEnum S i := (supportEnum_strictMono hS_inf).id_le i

private theorem windowSpan_eq_sum_range {S : Set ℕ} (hS_inf : S.Infinite) (k m : ℕ) :
    (windowSpan S k m : ℝ) = ∑ r ∈ Finset.range m, (supportGap S (k + r) : ℝ) := by
  induction m with
  | zero => rw [windowSpan_def]; simp
  | succ m ih =>
    have hmono := (supportEnum_strictMono hS_inf).monotone
    have h1 := hmono (show k ≤ k + m by omega); have h2 := hmono (show k + m ≤ k + m + 1 by omega)
    have hstep : windowSpan S k (m + 1) = windowSpan S k m + supportGap S (k + m) := by
      rw [windowSpan_def, windowSpan_def, supportGap_def, show k + (m + 1) = k + m + 1 by omega]
      omega
    rw [hstep, Nat.cast_add, ih, Finset.sum_range_succ]

/-! ### Carry sequence recurrence, integrality, bounds, and logarithmic gaps -/

private theorem carryTerm_eq_mul_weightedSeriesTerm {b : ℕ} (hb : 2 ≤ b) (w : ℚ[X])
    (S : Set ℕ) (N j : ℕ) :
    S.indicator (fun k : ℕ ↦ Rat.cast (w.eval (k : ℚ))) (N + (j + 1)) / (b : ℝ) ^ (j + 1) =
      (b : ℝ) ^ N * weightedSeriesTerm b w S (j + (N + 1)) := by
  have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  rw [show N + (j + 1) = j + (N + 1) by omega]; by_cases hm : j + (N + 1) ∈ S
  · rw [Set.indicator_of_mem hm, weightedSeriesTerm_of_mem hm,
      show (b : ℝ) ^ (j + (N + 1)) = (b : ℝ) ^ N * (b : ℝ) ^ (j + 1) by
        rw [show j + (N + 1) = N + (j + 1) by omega, pow_add]]
    field_simp [hb_ne]
  · rw [Set.indicator_of_notMem hm, weightedSeriesTerm_of_notMem hm, zero_div, mul_zero]

private theorem carrySeq_eq_mul_tsum_weightedSeriesTerm {b : ℕ} (hb : 2 ≤ b) (Q : ℕ)
    (w : ℚ[X]) (S : Set ℕ) (N : ℕ) :
    carrySeq b Q w S N =
      (Q : ℝ) * (b : ℝ) ^ N * ∑' j : ℕ, weightedSeriesTerm b w S (j + (N + 1)) := by
  rw [carrySeq_def, mul_assoc]; congr 1; rw [← tsum_mul_left]
  exact tsum_congr (carryTerm_eq_mul_weightedSeriesTerm hb w S N)

/-- One-step linear recurrence $R_{N+1} = b R_N - Q w(N+1) \mathbf{1}_S(N+1)$ for `carrySeq`. -/
theorem carrySeq_succ {b : ℕ} (hb : 2 ≤ b) (Q : ℕ) (w : ℚ[X]) (S : Set ℕ) (N : ℕ)
    [Decidable (N + 1 ∈ S)] :
    carrySeq b Q w S (N + 1) = (b : ℝ) * carrySeq b Q w S N -
      if N + 1 ∈ S then (Q : ℝ) * Rat.cast (w.eval ((N + 1 : ℕ) : ℚ)) else 0 := by
  have hsplit := ((summable_nat_add_iff (N + 1)).mpr
    (summable_weightedSeriesTerm hb w S)).tsum_eq_zero_add
  simp only [zero_add] at hsplit
  have hshift : (∑' j : ℕ, weightedSeriesTerm b w S (j + 1 + (N + 1))) =
      ∑' j : ℕ, weightedSeriesTerm b w S (j + (N + 2)) :=
    tsum_congr fun j ↦ by rw [show j + 1 + (N + 1) = j + (N + 2) by omega]
  rw [hshift] at hsplit; rw [carrySeq_eq_mul_tsum_weightedSeriesTerm hb Q w S (N + 1),
    carrySeq_eq_mul_tsum_weightedSeriesTerm hb Q w S N, hsplit]
  have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hterm : (b : ℝ) * ((Q : ℝ) * (b : ℝ) ^ N * weightedSeriesTerm b w S (N + 1)) =
      if N + 1 ∈ S then (Q : ℝ) * Rat.cast (w.eval ((N + 1 : ℕ) : ℚ)) else 0 := by
    by_cases hm : N + 1 ∈ S
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hm).elim, weightedSeriesTerm_of_mem hm, pow_succ]
      field_simp [hb_ne]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim, weightedSeriesTerm_of_notMem hm,
        mul_zero, mul_zero]
  rw [mul_add, left_distrib, hterm, pow_succ (b : ℝ) N]; ring

private theorem carrySeq_add_of_disjoint {b : ℕ} (hb : 2 ≤ b) (Q : ℕ) (w : ℚ[X])
    (S : Set ℕ) (x k : ℕ) (hdisj : ∀ r : ℕ, 1 ≤ r → r ≤ k → x + r ∉ S) :
    carrySeq b Q w S (x + k) = (b : ℝ) ^ k * carrySeq b Q w S x := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    have hnot : x + k + 1 ∉ S := by
      simpa [show x + (k + 1) = x + k + 1 by omega] using hdisj (k + 1) (by omega) le_rfl
    rw [show x + (k + 1) = (x + k) + 1 by omega, carrySeq_succ hb Q w S (x + k),
      ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, sub_zero,
      ih (fun r hr1 hrk ↦ hdisj r hr1 (by omega)), pow_succ']; ring

/-- Eventual integrality of `carrySeq b (Nat.radicalCoprimePart b Q_full) w S N` once
`Nat.radicalPart b Q_full` divides $b^N$. -/
theorem carrySeq_mem_int {b : ℕ} (hb : 2 ≤ b) {w : ℚ[X]} (hw_int : w ∈ Polynomial.intValuedInt)
    {S : Set ℕ} {P_num : ℤ} {Q_full N_star : ℕ} (hQ_full : 1 ≤ Q_full)
    (hser : (P_num : ℝ) / (Q_full : ℝ) = weightedSeries b w S)
    (hdvd : Nat.radicalPart b Q_full ∣ b ^ N_star) {N : ℕ} (hN : N_star ≤ N) :
    ∃ R : ℤ, (R : ℝ) = carrySeq b (Nat.radicalCoprimePart b Q_full) w S N := by
  rcases dvd_trans hdvd (Nat.pow_dvd_pow b hN) with ⟨k₁, hk₁⟩
  have hQ_ne : Q_full ≠ 0 := by omega
  have hfac := Nat.radicalPart_mul_radicalCoprimePart b hQ_ne
  have hsum := (summable_weightedSeriesTerm hb w S).sum_add_tsum_nat_add (N + 1)
  rw [← weightedSeries_def, ← hser] at hsum
  have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hQf_ne : (Q_full : ℝ) ≠ 0 := by exact_mod_cast hQ_ne
  have hQp_ne : (Nat.radicalPart b Q_full : ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.radicalPart_pos b Q_full).ne'
  have hfin_int : ∃ A : ℤ,
      (A : ℝ) = ∑ n ∈ Finset.range (N + 1), (b : ℝ) ^ N * weightedSeriesTerm b w S n := by
    have hterm : ∀ n : ℕ, ∃ z : ℤ,
        n ≤ N → (z : ℝ) = (b : ℝ) ^ N * weightedSeriesTerm b w S n := fun n ↦ by
      by_cases hmem : n ∈ S
      · rcases hw_int (n : ℤ) with ⟨m, hm⟩
        refine ⟨m * (b : ℤ) ^ (N - n), fun hn_le ↦ ?_⟩
        have hm' : w.eval (n : ℚ) = (m : ℚ) := by simpa using hm.symm
        rw [weightedSeriesTerm_of_mem hmem, hm',
          show (b : ℝ) ^ N = (b : ℝ) ^ (N - n) * (b : ℝ) ^ n by
            rw [← pow_add, Nat.sub_add_cancel hn_le]]; push_cast
        field_simp [pow_ne_zero n hb_ne]
      · exact ⟨0, fun _ ↦ by rw [weightedSeriesTerm_of_notMem hmem, mul_zero, Int.cast_zero]⟩
    classical
    choose z hz using hterm
    refine ⟨∑ n ∈ Finset.range (N + 1), z n, ?_⟩
    push_cast
    exact Finset.sum_congr rfl fun n hn ↦ hz n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
  rcases hfin_int with ⟨A, hA⟩
  refine ⟨P_num * (k₁ : ℤ) - (Nat.radicalCoprimePart b Q_full : ℤ) * A,
    mul_left_cancel₀ hQp_ne ?_⟩
  have hfacR : (Q_full : ℝ) =
      (Nat.radicalPart b Q_full : ℝ) * (Nat.radicalCoprimePart b Q_full : ℝ) := by
    exact_mod_cast hfac.symm
  have hk₁R : (b : ℝ) ^ N = (Nat.radicalPart b Q_full : ℝ) * (k₁ : ℝ) := by exact_mod_cast hk₁
  have htail : (Q_full : ℝ) * (b : ℝ) ^ N * ∑' j : ℕ, weightedSeriesTerm b w S (j + (N + 1)) =
      (Nat.radicalPart b Q_full : ℝ) * carrySeq b (Nat.radicalCoprimePart b Q_full) w S N := by
    rw [carrySeq_eq_mul_tsum_weightedSeriesTerm hb _ w S N, hfacR]; ring
  have hmul : (Q_full : ℝ) * (b : ℝ) ^ N *
      ((∑ n ∈ Finset.range (N + 1), weightedSeriesTerm b w S n) +
        ∑' j : ℕ, weightedSeriesTerm b w S (j + (N + 1))) = (P_num : ℝ) * (b : ℝ) ^ N := by
    rw [hsum]; field_simp [hQf_ne]
  have hdist : (Q_full : ℝ) * (b : ℝ) ^ N *
      (∑ n ∈ Finset.range (N + 1), weightedSeriesTerm b w S n) = (Q_full : ℝ) * (A : ℝ) := by
    rw [mul_assoc, Finset.mul_sum, ← hA]
  rw [left_distrib, hdist, htail, hfacR, hk₁R] at hmul; push_cast; linarith

/-- Explicit constant $C_{\mathrm{carry}}(b, Q, w) \ge 1$ bounding
$|R_N| \le C_{\mathrm{carry}} (N + 1)^d$ for all $N \in \mathbb{N}$. -/
noncomputable def carryBoundConst (b Q : ℕ) (w : ℚ[X]) : ℝ :=
  1 + (Q : ℝ) * (∑ i ∈ Finset.range (w.natDegree + 1), |(Rat.cast (w.coeff i) : ℝ)|) *
    ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ w.natDegree / (b : ℝ) ^ (j + 1)

/-- Definitional unfolding of `carryBoundConst`. -/
theorem carryBoundConst_def (b Q : ℕ) (w : ℚ[X]) :
    carryBoundConst b Q w =
      1 + (Q : ℝ) * (∑ i ∈ Finset.range (w.natDegree + 1), |(Rat.cast (w.coeff i) : ℝ)|) *
        ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ w.natDegree / (b : ℝ) ^ (j + 1) := by rfl

/-- The carry upper-bound constant `carryBoundConst` is at least $1$. -/
theorem one_le_carryBoundConst (b Q : ℕ) (w : ℚ[X]) : 1 ≤ carryBoundConst b Q w := by
  rw [carryBoundConst_def]
  have hsum : (0 : ℝ) ≤ ∑ i ∈ Finset.range (w.natDegree + 1), |(Rat.cast (w.coeff i) : ℝ)| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have htsum : 0 ≤ ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ w.natDegree / (b : ℝ) ^ (j + 1) :=
    tsum_nonneg fun _ ↦ div_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
      (pow_nonneg (Nat.cast_nonneg b) _)
  linarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg Q) hsum) htsum]

private theorem summable_pow_div_base_succ {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ k / (b : ℝ) ^ (j + 1)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb_inv : (b : ℝ)⁻¹ < 1 :=
    inv_lt_one_iff₀.mpr (Or.inr (by exact_mod_cast (by omega : 1 < b)))
  have hbase := summable_pow_mul_geometric_of_norm_lt_one k
    (by rwa [Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le)])
  exact ((summable_nat_add_iff 1).mpr hbase).congr fun j ↦ by rw [div_eq_mul_inv, ← inv_pow]

/-- Universal polynomial upper bound $|R_N| \le C_{\mathrm{carry}}(b, Q, w) (N + 1)^d$ for all
$N \in \mathbb{N}$. -/
theorem abs_carrySeq_le {b : ℕ} (hb : 2 ≤ b) (Q : ℕ) {w : ℚ[X]} {d : ℕ}
    (hw_deg : w.natDegree ≤ d) (S : Set ℕ) (N : ℕ) :
    |carrySeq b Q w S N| ≤ carryBoundConst b Q w * ((N + 1 : ℕ) : ℝ) ^ d := by
  let f : ℕ → ℝ := fun j ↦
    S.indicator (fun k : ℕ ↦ Rat.cast (w.eval (k : ℚ))) (N + (j + 1)) / (b : ℝ) ^ (j + 1)
  let A : ℝ := (∑ i ∈ Finset.range (w.natDegree + 1), |(Rat.cast (w.coeff i) : ℝ)|) *
    ((N + 1 : ℕ) : ℝ) ^ d
  have hf_bound : ∀ j : ℕ, ‖f j‖ ≤ A * (((j + 1 : ℕ) : ℝ) ^ w.natDegree / (b : ℝ) ^ (j + 1)) := by
    intro j; rw [Real.norm_eq_abs]; dsimp only [f]
    rw [abs_div, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) b) (j + 1))]
    have hind : |S.indicator (fun k : ℕ ↦ (Rat.cast (w.eval (k : ℚ)) : ℝ)) (N + (j + 1))| ≤
        |(Rat.cast (w.eval ((N + (j + 1) : ℕ) : ℚ)) : ℝ)| := by
      by_cases hm : N + (j + 1) ∈ S <;> simp [hm, abs_nonneg]
    have hpoly : (Rat.cast (w.eval ((N + (j + 1) : ℕ) : ℚ)) : ℝ) =
        ∑ i ∈ Finset.range (w.natDegree + 1),
          (Rat.cast (w.coeff i) : ℝ) * ((N + (j + 1) : ℕ) : ℝ) ^ i := by
      rw [Polynomial.eval_eq_sum_range]; push_cast; rfl
    have heval : |(Rat.cast (w.eval ((N + (j + 1) : ℕ) : ℚ)) : ℝ)| ≤
        A * ((j + 1 : ℕ) : ℝ) ^ w.natDegree := by
      rw [hpoly]; dsimp only [A]; rw [Finset.sum_mul, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
      have hi_le : i ≤ w.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) (N + (j + 1))) i),
        mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hprod : ((N + (j + 1) : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) :=
        by exact_mod_cast (by nlinarith : N + (j + 1) ≤ (N + 1) * (j + 1))
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hprod i).trans ((mul_pow _ _ i).le.trans
        (mul_le_mul (pow_le_pow_right₀ (Nat.one_le_cast.mpr (by omega)) (hi_le.trans hw_deg))
          (pow_le_pow_right₀ (Nat.one_le_cast.mpr (by omega)) hi_le)
          (pow_nonneg (Nat.cast_nonneg _) i) (pow_nonneg (Nat.cast_nonneg _) d)))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hind.trans heval) (pow_nonneg (Nat.cast_nonneg b) (j + 1))
  have hmaj := (summable_pow_div_base_succ hb w.natDegree).mul_left A
  have hf_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf_bound hmaj
  have htsum : |∑' j : ℕ, f j| ≤
      A * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ w.natDegree / (b : ℝ) ^ (j + 1) := by
    rw [← Real.norm_eq_abs, ← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm hf_sum).trans (hf_sum.tsum_le_tsum hf_bound hmaj)
  rw [carrySeq_def, abs_mul, abs_of_nonneg (Nat.cast_nonneg Q), carryBoundConst_def]
  have h1N : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ d := one_le_pow₀ (Nat.one_le_cast.mpr (by omega))
  dsimp only [A] at htsum; nlinarith [mul_le_mul_of_nonneg_left htsum (Nat.cast_nonneg Q)]

/-- Polynomial upper bound and eventual lower bound $1 \le R_N \le C_{\mathrm{carry}} (N + 1)^d$
for the normalized carry sequence. -/
theorem carrySeq_bounds {b : ℕ} (hb : 2 ≤ b) {w : ℚ[X]} (hw_int : w ∈ Polynomial.intValuedInt)
    {d N_pos : ℕ} (hw_deg : w.natDegree ≤ d) (hw_pos : ∀ n > N_pos, 1 ≤ w.eval (n : ℚ))
    {S : Set ℕ} (hS_inf : S.Infinite) {P_num : ℤ} {Q_full N_star : ℕ} (hQ_full : 1 ≤ Q_full)
    (hser : (P_num : ℝ) / (Q_full : ℝ) = weightedSeries b w S)
    (hdvd : Nat.radicalPart b Q_full ∣ b ^ N_star) :
    (∀ N : ℕ, |carrySeq b (Nat.radicalCoprimePart b Q_full) w S N| ≤
      carryBoundConst b (Nat.radicalCoprimePart b Q_full) w * ((N + 1 : ℕ) : ℝ) ^ d) ∧
    (∀ N ≥ max N_star N_pos, 1 ≤ carrySeq b (Nat.radicalCoprimePart b Q_full) w S N) := by
  refine ⟨fun N ↦ abs_carrySeq_le hb (Nat.radicalCoprimePart b Q_full) hw_deg S N, fun N hN ↦ ?_⟩
  rcases carrySeq_mem_int hb hw_int hQ_full hser hdvd ((le_max_left _ _).trans hN) with ⟨R, hR⟩
  have hN_pos : N_pos ≤ N := (le_max_right _ _).trans hN
  suffices hpos : 0 < carrySeq b (Nat.radicalCoprimePart b Q_full) w S N by
    rw [← hR] at hpos ⊢; have hR_pos : (0 : ℤ) < R := by exact_mod_cast hpos
    exact_mod_cast (by omega : (1 : ℤ) ≤ R)
  rw [carrySeq_eq_mul_tsum_weightedSeriesTerm hb (Nat.radicalCoprimePart b Q_full) w S N]
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hQ_pos : (0 : ℝ) < (Nat.radicalCoprimePart b Q_full : ℝ) :=
    by exact_mod_cast Nat.radicalCoprimePart_pos b Q_full
  refine mul_pos (mul_pos hQ_pos (pow_pos hb_pos N)) ?_
  have hsum := (summable_nat_add_iff (N + 1)).mpr (summable_weightedSeriesTerm hb w S)
  rcases hS_inf.exists_gt N with ⟨m, hmS, hNm⟩
  have hnonneg : ∀ j : ℕ, 0 ≤ weightedSeriesTerm b w S (j + (N + 1)) := fun j ↦ by
    by_cases hmem : j + (N + 1) ∈ S
    · rw [weightedSeriesTerm_of_mem hmem]
      have hw1 : (1 : ℝ) ≤ Rat.cast (w.eval ((j + (N + 1) : ℕ) : ℚ)) :=
        by exact_mod_cast hw_pos (j + (N + 1)) (by omega)
      exact div_nonneg (by linarith) (pow_nonneg hb_pos.le _)
    · rw [weightedSeriesTerm_of_notMem hmem]
  have hj₀_pos : 0 < weightedSeriesTerm b w S ((m - (N + 1)) + (N + 1)) := by
    rw [show (m - (N + 1)) + (N + 1) = m by omega, weightedSeriesTerm_of_mem hmS]
    have hw1 : (1 : ℝ) ≤ Rat.cast (w.eval (m : ℚ)) := by exact_mod_cast hw_pos m (by omega)
    exact div_pos (by linarith) (pow_pos hb_pos m)
  exact lt_of_lt_of_le hj₀_pos (hsum.le_tsum (m - (N + 1)) fun j _ ↦ hnonneg j)

/-- Explicit additive constant $C_{\mathrm{gap}}(b, Q, w, d) \ge 1$ in the eventual logarithmic
support-gap bound $g_i \le d \log_b a_i + C_{\mathrm{gap}}$. -/
noncomputable def gapBoundConst (b Q : ℕ) (w : ℚ[X]) (d : ℕ) : ℝ :=
  1 + max 0 (Real.logb (b : ℝ) (carryBoundConst b Q w * (2 : ℝ) ^ d))

/-- Definitional unfolding of `gapBoundConst`. -/
theorem gapBoundConst_def (b Q : ℕ) (w : ℚ[X]) (d : ℕ) :
    gapBoundConst b Q w d =
      1 + max 0 (Real.logb (b : ℝ) (carryBoundConst b Q w * (2 : ℝ) ^ d)) := by rfl

/-- `gapBoundConst` is at least $1$. -/
theorem one_le_gapBoundConst (b Q : ℕ) (w : ℚ[X]) (d : ℕ) : 1 ≤ gapBoundConst b Q w d := by
  rw [gapBoundConst_def]
  linarith [le_max_left 0 (Real.logb (b : ℝ) (carryBoundConst b Q w * (2 : ℝ) ^ d))]

/-- `gapBoundConst` is strictly positive. -/
theorem gapBoundConst_pos (b Q : ℕ) (w : ℚ[X]) (d : ℕ) : 0 < gapBoundConst b Q w d :=
  lt_of_lt_of_le zero_lt_one (one_le_gapBoundConst b Q w d)

private theorem exists_pow_lt_base_pow {b d : ℕ} (hb : 2 ≤ b) {C : ℝ} (hC : 1 ≤ C) :
    ∃ G₀ : ℕ, ∀ g ≥ G₀, 1 ≤ g → C * ((2 : ℝ) ^ d * (g : ℝ) ^ d) < (b : ℝ) ^ (g - 1) := by
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos (by norm_num) d
  have hC_pos : 0 < C := by linarith
  let ε : ℝ := 1 / (2 * (b : ℝ) * C * (2 : ℝ) ^ d)
  rcases Filter.eventually_atTop.mp
    ((isLittleO_pow_exp_pos_mul_atTop d (Real.log_pos hb_gt1)).bound (by positivity : 0 < ε))
    with ⟨X₀, hX₀⟩
  refine ⟨Nat.ceil X₀ + 1, fun g hg hg1 ↦ ?_⟩
  have happ := hX₀ (g : ℝ)
    ((Nat.le_ceil X₀).trans (by exact_mod_cast (by omega : Nat.ceil X₀ ≤ g)))
  have hexp : Real.exp (Real.log (b : ℝ) * (g : ℝ)) = (b : ℝ) ^ g := by
    rw [← Real.rpow_def_of_pos hb_pos, Real.rpow_natCast]
  rw [hexp, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg g) d),
    Real.norm_of_nonneg (pow_nonneg hb_pos.le g)] at happ
  have hbg_eq : (b : ℝ) ^ g = (b : ℝ) ^ (g - 1) * (b : ℝ) := by
    conv_lhs => rw [show g = (g - 1) + 1 by omega, pow_succ]
  have hm := mul_le_mul_of_nonneg_left happ (mul_pos hC_pos h2d_pos).le
  have hrhs : C * (2 : ℝ) ^ d * (ε * (b : ℝ) ^ g) = (b : ℝ) ^ (g - 1) / 2 := by
    dsimp [ε]; rw [hbg_eq]; field_simp [hb_pos.ne', (mul_pos hC_pos h2d_pos).ne']
  linarith [pow_pos hb_pos (g - 1)]

/-- Eventual logarithmic bound $g_i \le d \log_b a_i + C_{\mathrm{gap}}$ on consecutive support
gaps of a rational polynomial-weighted series. -/
theorem supportGap_le_logb_add {b : ℕ} (hb : 2 ≤ b) {w : ℚ[X]}
    (hw_int : w ∈ Polynomial.intValuedInt) {d N_pos : ℕ} (hw_deg : w.natDegree ≤ d)
    (hw_pos : ∀ n > N_pos, 1 ≤ w.eval (n : ℚ)) {S : Set ℕ} (hS_inf : S.Infinite)
    {P_num : ℤ} {Q_full : ℕ} (hQ_full : 1 ≤ Q_full)
    (hser : (P_num : ℝ) / (Q_full : ℝ) = weightedSeries b w S) :
    ∃ i₀ : ℕ, ∀ i ≥ i₀, (supportGap S i : ℝ) ≤
      (d : ℝ) * Real.logb (b : ℝ) (supportEnum S i : ℝ) +
        gapBoundConst b (Nat.radicalCoprimePart b Q_full) w d := by
  rcases exists_dvd_pow_radicalPart b Q_full with ⟨N_star, hdvd⟩
  rcases carrySeq_bounds hb hw_int hw_deg hw_pos hS_inf hQ_full hser hdvd with ⟨hupper, hlower⟩
  set Q := Nat.radicalCoprimePart b Q_full
  set C := carryBoundConst b Q w
  rcases exists_pow_lt_base_pow (d := d) hb (one_le_carryBoundConst b Q w) with ⟨G₀, hG₀⟩
  refine ⟨max 1 (max (max N_star N_pos) G₀), fun i hi ↦ ?_⟩
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hx_ge_i : i ≤ supportEnum S i := le_supportEnum_self hS_inf i
  have hg_pos : 1 ≤ supportGap S i := supportGap_pos hS_inf i
  have hC_ge1 : 1 ≤ C := one_le_carryBoundConst b Q w
  have hstep : carrySeq b Q w S (supportEnum S i + (supportGap S i - 1)) =
      (b : ℝ) ^ (supportGap S i - 1) * carrySeq b Q w S (supportEnum S i) := by
    refine carrySeq_add_of_disjoint hb Q w S (supportEnum S i) (supportGap S i - 1)
      fun r hr1 hrg ↦ notMem_Ioo_supportEnum hS_inf i (by omega) ?_
    rw [← supportEnum_add_supportGap hS_inf i]; omega
  have hRx_ge1 : 1 ≤ carrySeq b Q w S (supportEnum S i) :=
    hlower _ (((le_max_left _ _).trans (le_max_right _ _)).trans (hi.trans hx_ge_i))
  have hx_G₀ : G₀ ≤ supportEnum S i :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (hi.trans hx_ge_i)
  have hpow_le : (b : ℝ) ^ (supportGap S i - 1) ≤
      C * ((supportEnum S i + supportGap S i : ℕ) : ℝ) ^ d := by
    have h1 := le_mul_of_one_le_right (pow_nonneg hb_pos.le (supportGap S i - 1)) hRx_ge1
    have h2 := le_abs_self (carrySeq b Q w S (supportEnum S i + (supportGap S i - 1)))
    have h3 := hupper (supportEnum S i + (supportGap S i - 1))
    rw [show supportEnum S i + (supportGap S i - 1) + 1 = supportEnum S i + supportGap S i
      by omega] at h3; linarith
  have hxg_pow : ∀ u : ℕ, supportEnum S i + supportGap S i ≤ 2 * u →
      ((supportEnum S i + supportGap S i : ℕ) : ℝ) ^ d ≤ (2 : ℝ) ^ d * (u : ℝ) ^ d := fun u hu ↦
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hu) d).trans_eq (mul_pow _ _ d)
  have hg_lt_x : supportGap S i < supportEnum S i := by
    by_contra hgx; push Not at hgx
    have hstrict := hG₀ (supportGap S i) (hx_G₀.trans hgx) hg_pos
    linarith [mul_le_mul_of_nonneg_left (hxg_pow (supportGap S i) (by omega))
      (by linarith : 0 ≤ C)]
  have hpow_2x : (b : ℝ) ^ (supportGap S i - 1) ≤ (C * (2 : ℝ) ^ d) * (supportEnum S i : ℝ) ^ d :=
    hpow_le.trans ((mul_le_mul_of_nonneg_left (hxg_pow (supportEnum S i) (by omega))
      (by linarith)).trans_eq (by ring))
  have hx_pos : (0 : ℝ) < (supportEnum S i : ℝ) :=
    by exact_mod_cast (le_max_left _ _).trans (hi.trans hx_ge_i)
  have hlog := Real.logb_le_logb_of_le hb_gt1 (pow_pos hb_pos _) hpow_2x
  have hC2_pos : 0 < C * (2 : ℝ) ^ d := mul_pos (by linarith) (pow_pos (by norm_num) d)
  rw [Real.logb_pow, Real.logb_self_eq_one hb_gt1, mul_one, Nat.cast_sub hg_pos, Nat.cast_one,
    Real.logb_mul hC2_pos.ne' (pow_pos hx_pos d).ne', Real.logb_pow] at hlog
  rw [gapBoundConst_def]; linarith [le_max_right 0 (Real.logb (b : ℝ) (C * (2 : ℝ) ^ d))]

/-! ### Local scale and uniform window estimates -/

/-- Logarithmic scale $L = \lceil \log_b N \rceil$ of an interval $(N, N + W]$. -/
noncomputable def logScale (b N : ℕ) : ℕ := Nat.ceil (Real.logb (b : ℝ) (N : ℝ))

/-- Definitional unfolding of `logScale`. -/
theorem logScale_def (b N : ℕ) : logScale b N = Nat.ceil (Real.logb (b : ℝ) (N : ℝ)) := by rfl

/-- Support point count $M = |S \cap (N, N + W]|$ in an interval $(N, N + W]$. -/
noncomputable def windowCount (S : Set ℕ) (N W : ℕ) : ℕ := (S ∩ Set.Ioc N (N + W)).ncard

/-- Definitional unfolding of `windowCount`. -/
theorem windowCount_def (S : Set ℕ) (N W : ℕ) :
    windowCount S N W = (S ∩ Set.Ioc N (N + W)).ncard := by rfl

/-- Support density $\delta = M / W$ in an interval $(N, N + W]$. -/
noncomputable def windowDensity (S : Set ℕ) (N W : ℕ) : ℝ :=
  (windowCount S N W : ℝ) / (W : ℝ)

/-- Definitional unfolding of `windowDensity`. -/
theorem windowDensity_def (S : Set ℕ) (N W : ℕ) :
    windowDensity S N W = (windowCount S N W : ℝ) / (W : ℝ) := by rfl

/-- Window gap-word length $m = \lfloor L \sqrt{\delta} \rfloor$. -/
noncomputable def windowWordLen (b : ℕ) (S : Set ℕ) (N W : ℕ) : ℕ :=
  Nat.floor ((logScale b N : ℝ) * Real.sqrt (windowDensity S N W))

/-- Definitional unfolding of `windowWordLen`. -/
theorem windowWordLen_def (b : ℕ) (S : Set ℕ) (N W : ℕ) :
    windowWordLen b S N W =
      Nat.floor ((logScale b N : ℝ) * Real.sqrt (windowDensity S N W)) := by rfl

/-- Finite set of enumeration indices $k \in \mathbb{N}$ whose support element $a_k$ lies in
$(N, N + W]$. -/
noncomputable def windowIndexSet (S : Set ℕ) (N W : ℕ) : Finset ℕ :=
  (Finset.range (N + W + 1)).filter (fun k ↦ N < supportEnum S k ∧ supportEnum S k ≤ N + W)

/-- Definitional unfolding of `windowIndexSet`. -/
theorem windowIndexSet_def (S : Set ℕ) (N W : ℕ) :
    windowIndexSet S N W = (Finset.range (N + W + 1)).filter
      (fun k ↦ N < supportEnum S k ∧ supportEnum S k ≤ N + W) := by rfl

/-- Membership characterization for `windowIndexSet` on an infinite support. -/
theorem mem_windowIndexSet_iff {S : Set ℕ} (hS_inf : S.Infinite) {N W k : ℕ} :
    k ∈ windowIndexSet S N W ↔ supportEnum S k ∈ Set.Ioc N (N + W) := by
  rw [windowIndexSet_def, Finset.mem_filter, Finset.mem_range, Set.mem_Ioc]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by have := le_supportEnum_self hS_inf k; omega, h⟩⟩

/-- The cardinality of `windowIndexSet S N W` equals `windowCount S N W`. -/
theorem card_windowIndexSet {S : Set ℕ} (hS_inf : S.Infinite) (N W : ℕ) :
    (windowIndexSet S N W).card = windowCount S N W := by
  rw [windowCount_def]
  have himg : ((windowIndexSet S N W).image (supportEnum S) : Set ℕ) =
      S ∩ Set.Ioc N (N + W) := by
    ext n
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_windowIndexSet_iff hS_inf,
      Set.mem_inter_iff]
    refine ⟨fun ⟨k, hk, hkn⟩ ↦ ⟨hkn ▸ supportEnum_mem hS_inf k, hkn ▸ hk⟩, fun ⟨hnS, hnI⟩ ↦ ?_⟩
    rcases (mem_iff_exists_supportEnum hS_inf n).mp hnS with ⟨k, rfl⟩; exact ⟨k, hnI, rfl⟩
  rw [← himg, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ (supportEnum_strictMono hS_inf).injective]

private theorem windowIndexSet_eq_Ico {S : Set ℕ} (hS_inf : S.Infinite) (N W : ℕ) :
    ∃ i₁ : ℕ,
      windowIndexSet S N W = Finset.Ico i₁ (i₁ + windowCount S N W) ∧
      N < supportEnum S i₁ ∧
      (1 ≤ i₁ → supportEnum S (i₁ - 1) ≤ N) ∧
      N + W < supportEnum S (i₁ + windowCount S N W) ∧
      (1 ≤ windowCount S N W → supportEnum S (i₁ + windowCount S N W - 1) ≤ N + W) := by
  classical
  let i₁ := Nat.count (· ∈ S) (N + 1)
  let i₂ := Nat.count (· ∈ S) (N + W + 1)
  have hi_le : i₁ ≤ i₂ := Nat.count_monotone (· ∈ S) (by omega)
  have hset : windowIndexSet S N W = Finset.Ico i₁ i₂ := by
    ext k; rw [mem_windowIndexSet_iff hS_inf, Finset.mem_Ico, Set.mem_Ioc]
    have h1 : N < supportEnum S k ↔ i₁ ≤ k := by
      rw [supportEnum_def, ← Nat.add_one_le_iff, ← Nat.count_le_iff_le_nth (p := (· ∈ S)) hS_inf]
    have h2 : supportEnum S k ≤ N + W ↔ k < i₂ := by
      rw [supportEnum_def, ← Nat.lt_add_one_iff, ← Nat.lt_nth_iff_count_lt (p := (· ∈ S)) hS_inf]
    rw [h1, h2]
  have hcard : i₂ = i₁ + windowCount S N W := by
    have hc := congr_arg Finset.card hset
    rw [card_windowIndexSet hS_inf N W, Nat.card_Ico] at hc; omega
  refine ⟨i₁, hcard ▸ hset, ?_, fun hi₁ ↦ ?_, ?_, fun hM ↦ ?_⟩
  · have h := Nat.le_nth_count (p := (· ∈ S)) hS_inf (N + 1)
    rw [← supportEnum_def] at h; change N + 1 ≤ supportEnum S i₁ at h; omega
  · have h := Nat.nth_lt_of_lt_count (p := (· ∈ S)) (k := i₁ - 1) (n := N + 1) (by omega)
    rw [← supportEnum_def] at h; omega
  · rw [← hcard]; have h := Nat.le_nth_count (p := (· ∈ S)) hS_inf (N + W + 1)
    rw [← supportEnum_def] at h; change N + W + 1 ≤ supportEnum S i₂ at h; omega
  · have h := Nat.nth_lt_of_lt_count (p := (· ∈ S))
      (k := i₁ + windowCount S N W - 1) (n := N + W + 1) (by omega)
    rw [← supportEnum_def] at h; omega

private theorem le_add_one_mul_windowCount_of_gap_le {S : Set ℕ} (hS_inf : S.Infinite)
    {i₀ N : ℕ} (W : ℕ) {B : ℝ} (hi₀ : supportEnum S i₀ ≤ N)
    (hgap : ∀ i ≥ i₀, supportEnum S i ≤ N + W → (supportGap S i : ℝ) ≤ B) :
    (W : ℝ) ≤ ((windowCount S N W + 1 : ℕ) : ℝ) * B := by
  rcases windowIndexSet_eq_Ico hS_inf N W with ⟨i₁, _, hi₁_gt, hi₁_prev, hi₂_gt, hi₂_prev⟩
  have hi₀_lt : i₀ < i₁ := by
    by_contra hle; push Not at hle
    have := (supportEnum_strictMono hS_inf).monotone hle; omega
  have hprev_le : supportEnum S (i₁ - 1) ≤ N := hi₁_prev (by omega)
  have hspan_nat : W ≤ windowSpan S (i₁ - 1) (windowCount S N W + 1) := by
    rw [windowSpan_def, show i₁ - 1 + (windowCount S N W + 1) = i₁ + windowCount S N W by omega]
    omega
  refine (Nat.cast_le.mpr hspan_nat).trans ?_
  rw [windowSpan_eq_sum_range hS_inf]
  refine (Finset.sum_le_sum fun r hr ↦ hgap (i₁ - 1 + r) (by omega) ?_).trans ?_
  · have hr_lt := Finset.mem_range.mp hr
    by_cases hM : 1 ≤ windowCount S N W
    · exact ((supportEnum_strictMono hS_inf).monotone
        (by omega : i₁ - 1 + r ≤ i₁ + windowCount S N W - 1)).trans (hi₂_prev hM)
    · rw [show r = 0 by omega, add_zero]; omega
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Linear window-density lower bound $|S \cap (N, N + W]| \ge \frac{1}{2 G_{\max}} W$ across all
windows $W \ge N^\theta$ when consecutive support gaps are eventually bounded by $G_{\max}$. -/
theorem window_density_of_bounded_gaps {S : Set ℕ} (hS_inf : S.Infinite)
    {G_max i₀ : ℕ} (hG : 1 ≤ G_max) (hgap : ∀ i ≥ i₀, supportGap S i ≤ G_max)
    {θ : ℝ} (hθ_pos : 0 < θ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ W : ℕ, (N : ℝ) ^ θ ≤ (W : ℝ) →
      (1 / (2 * (G_max : ℝ))) * (W : ℝ) ≤ ((S ∩ Set.Ioc N (N + W)).ncard : ℝ) := by
  refine ⟨max (supportEnum S i₀) (Nat.ceil ((2 * (G_max : ℝ)) ^ (1 / θ)) + 1),
    fun N hN W hW_lo ↦ ?_⟩
  have hi₀ : supportEnum S i₀ ≤ N := (le_max_left _ _).trans hN
  have h2G_pos : (0 : ℝ) < 2 * (G_max : ℝ) := by exact_mod_cast (by omega : 0 < 2 * G_max)
  have hN_gt : (2 * (G_max : ℝ)) ^ (1 / θ) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr
      (Nat.le_of_lt (Nat.lt_of_add_one_le ((le_max_right _ _).trans hN))))
  have hW_ge : 2 * (G_max : ℝ) ≤ (W : ℝ) := by
    have hr := Real.rpow_le_rpow (by positivity) hN_gt hθ_pos.le
    rw [← Real.rpow_mul h2G_pos.le, one_div_mul_cancel hθ_pos.ne', Real.rpow_one] at hr
    exact hr.trans hW_lo
  have hcov := le_add_one_mul_windowCount_of_gap_le hS_inf W hi₀
    (B := (G_max : ℝ)) (fun i hi _ ↦ by exact_mod_cast hgap i hi)
  rw [← windowCount_def]; push_cast at hcov
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h2G_pos]; linarith

/-- Degree-zero specialization of linear window density with density constant depending only on
$b$, `Nat.radicalCoprimePart b Q_full`, and $w$. -/
theorem window_density_of_natDegree_eq_zero {b : ℕ} (hb : 2 ≤ b) {w : ℚ[X]}
    (hw_int : w ∈ Polynomial.intValuedInt) (hw_deg : w.natDegree = 0)
    {N_pos : ℕ} (hw_pos : ∀ n > N_pos, 1 ≤ w.eval (n : ℚ)) {S : Set ℕ} (hS_inf : S.Infinite)
    {P_num : ℤ} {Q_full : ℕ} (hQ_full : 1 ≤ Q_full)
    (hser : (P_num : ℝ) / (Q_full : ℝ) = weightedSeries b w S) {θ : ℝ} (hθ_pos : 0 < θ) :
    let G_max := Nat.ceil (gapBoundConst b (Nat.radicalCoprimePart b Q_full) w 0)
    1 ≤ G_max ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ W : ℕ, (N : ℝ) ^ θ ≤ (W : ℝ) →
      (1 / (2 * (G_max : ℝ))) * (W : ℝ) ≤ ((S ∩ Set.Ioc N (N + W)).ncard : ℝ) := by
  intro G_max
  have hG1 : 1 ≤ G_max := Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (gapBoundConst_pos b (Nat.radicalCoprimePart b Q_full) w 0)).ne'
  rcases supportGap_le_logb_add hb hw_int (d := 0) hw_deg.le hw_pos hS_inf hQ_full hser
    with ⟨i₀, hi₀⟩
  refine ⟨hG1, window_density_of_bounded_gaps (i₀ := i₀) hS_inf hG1 (fun i hi ↦ ?_) hθ_pos⟩
  have h := hi₀ i hi; simp only [Nat.cast_zero, zero_mul, zero_add] at h
  exact Nat.cast_le.mp (h.trans (Nat.le_ceil _))

private theorem windowCount_le_width (S : Set ℕ) (N W : ℕ) : windowCount S N W ≤ W := by
  rw [windowCount_def]
  have hsub : S ∩ Set.Ioc N (N + W) ⊆ (Finset.Ioc N (N + W) : Set ℕ) := fun _ hx ↦ by simp [hx.2]
  exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans
    (by rw [Set.ncard_coe_finset, Nat.card_Ioc]; omega)

private theorem windowDensity_le_one (S : Set ℕ) (N W : ℕ) : windowDensity S N W ≤ 1 := by
  rw [windowDensity_def]; by_cases hW : W = 0
  · subst hW; simp
  · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hW)]
    exact_mod_cast windowCount_le_width S N W

private theorem windowWordLen_le_logScale (b : ℕ) (S : Set ℕ) (N W : ℕ) :
    windowWordLen b S N W ≤ logScale b N := by
  rw [windowWordLen_def]
  have hsqrt : Real.sqrt (windowDensity S N W) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (windowDensity_le_one S N W)
  exact Nat.floor_le_of_le ((mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg _)).trans (by simp))

private theorem one_le_logScale_of_le {b N : ℕ} (hb : 2 ≤ b) (hN : 2 ≤ N) :
    1 ≤ logScale b N := by
  rw [logScale_def]; exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr
    (Real.logb_pos (by exact_mod_cast (by omega : 1 < b))
      (by exact_mod_cast (by omega : 1 < N)))).ne'

/-- Lower bound $L_0 \le \mathrm{logScale}(b, N)$ whenever $b^{L_0} \le N$ and $b \ge 2$. -/
theorem logScale_ge_of_pow_le {b L₀ N : ℕ} (hb : 2 ≤ b) (hN : b ^ L₀ ≤ N) :
    L₀ ≤ logScale b N := by
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlog := Real.logb_le_logb_of_le hb_gt1 (pow_pos (by linarith) L₀)
    (by exact_mod_cast hN : (b : ℝ) ^ L₀ ≤ (N : ℝ))
  rw [Real.logb_pow, Real.logb_self_eq_one hb_gt1, mul_one] at hlog
  rw [logScale_def]; exact Nat.cast_le.mp (hlog.trans (Nat.le_ceil _))

private theorem exists_mul_logScale_pow_lt_rpow {b : ℕ} (hb : 2 ≤ b) (k : ℕ) {θ C : ℝ}
    (hθ : 0 < θ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, C * ((logScale b N : ℝ) ^ k) < (N : ℝ) ^ θ := by
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  let K : ℝ := max 1 (|C| * (2 / Real.log (b : ℝ)) ^ k)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rcases Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (k : ℝ) hθ).bound (by positivity : (0 : ℝ) < 1 / (2 * K)))
    with ⟨X₀, hX₀⟩
  refine ⟨max b (Nat.ceil X₀ + 1), fun N hN ↦ ?_⟩
  have hNb : b ≤ N := (le_max_left _ _).trans hN
  have hNX : X₀ ≤ (N : ℝ) := (Nat.le_ceil X₀).trans
    (by exact_mod_cast Nat.le_of_lt (Nat.lt_of_add_one_le ((le_max_right _ _).trans hN)))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogbN_ge1 : 1 ≤ Real.logb (b : ℝ) (N : ℝ) := by
    have h1 := Real.logb_le_logb_of_le hb_gt1 (by exact_mod_cast (by omega : 0 < b))
      (by exact_mod_cast hNb : (b : ℝ) ≤ (N : ℝ))
    rwa [Real.logb_self_eq_one hb_gt1] at h1
  have hL_le : (logScale b N : ℝ) ≤ (2 / Real.log (b : ℝ)) * Real.log (N : ℝ) := by
    rw [logScale_def]
    have hceil := Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.logb (b : ℝ) (N : ℝ))
    exact hceil.le.trans ((by linarith : Real.logb (b : ℝ) (N : ℝ) + 1 ≤
      2 * Real.logb (b : ℝ) (N : ℝ)).trans_eq (by rw [Real.logb]; ring))
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hLk_le : (logScale b N : ℝ) ^ k ≤
      (2 / Real.log (b : ℝ)) ^ k * (Real.log (N : ℝ)) ^ k :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hL_le k).trans_eq (mul_pow _ _ k)
  have hX_app := hX₀ (N : ℝ) hNX
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hlogN_pos.le k),
    Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le θ)] at hX_app
  have h1 : C * (logScale b N : ℝ) ^ k ≤ K * (Real.log (N : ℝ)) ^ k :=
    ((mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (Nat.cast_nonneg _) k)).trans
      (mul_le_mul_of_nonneg_left hLk_le (abs_nonneg C))).trans
      ((by ring : |C| * ((2 / Real.log (b : ℝ)) ^ k * (Real.log (N : ℝ)) ^ k) =
        (|C| * (2 / Real.log (b : ℝ)) ^ k) * (Real.log (N : ℝ)) ^ k).le.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hlogN_pos.le k)))
  have h2 := (mul_le_mul_of_nonneg_left hX_app hK_pos.le).trans_eq
    (by field_simp [hK_pos.ne'] : K * ((1 / (2 * K)) * (N : ℝ) ^ θ) = (N : ℝ) ^ θ / 2)
  linarith [Real.rpow_pos_of_pos hN_pos θ]

/-- Any constant multiple of $(\mathrm{logScale}(b, N))^k$ is eventually at most $N^\eta$. -/
theorem exists_mul_logScale_pow_le_rpow {b : ℕ} (hb : 2 ≤ b) (k : ℕ) {η C : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, C * ((logScale b N : ℝ) ^ k) ≤ (N : ℝ) ^ η :=
  let ⟨N₀, hN₀⟩ := exists_mul_logScale_pow_lt_rpow hb k (C := C) hη
  ⟨N₀, fun N hN ↦ (hN₀ N hN).le⟩

/-- Explicit local density constant $c_\delta(b, Q, w, d) > 0$ such that
$\delta \ge c_\delta / L$ uniformly across admissible windows. -/
noncomputable def localDensityConst (b Q : ℕ) (w : ℚ[X]) (d : ℕ) : ℝ :=
  1 / (2 * (2 * (d : ℝ) + gapBoundConst b Q w d))

/-- Definitional unfolding of `localDensityConst`. -/
theorem localDensityConst_def (b Q : ℕ) (w : ℚ[X]) (d : ℕ) :
    localDensityConst b Q w d = 1 / (2 * (2 * (d : ℝ) + gapBoundConst b Q w d)) := by rfl

/-- Strict positivity of `localDensityConst`. -/
theorem localDensityConst_pos (b Q : ℕ) (w : ℚ[X]) (d : ℕ) : 0 < localDensityConst b Q w d := by
  rw [localDensityConst_def]; have := gapBoundConst_pos b Q w d; positivity

/-- Explicit additive constant $C_{\mathrm{local}}(b, Q, w, d) \ge 1$ bounding support gaps up to
$3N$ by $d L + C_{\mathrm{local}}$. -/
noncomputable def localGapConst (b Q : ℕ) (w : ℚ[X]) (d : ℕ) : ℝ :=
  (d : ℝ) * max 0 (Real.logb (b : ℝ) 3) + gapBoundConst b Q w d

/-- Definitional unfolding of `localGapConst`. -/
theorem localGapConst_def (b Q : ℕ) (w : ℚ[X]) (d : ℕ) :
    localGapConst b Q w d =
      (d : ℝ) * max 0 (Real.logb (b : ℝ) 3) + gapBoundConst b Q w d := by rfl

/-- `localGapConst` is at least $1$. -/
theorem one_le_localGapConst (b Q : ℕ) (w : ℚ[X]) (d : ℕ) : 1 ≤ localGapConst b Q w d := by
  rw [localGapConst_def]
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (le_max_left 0 (Real.logb (b : ℝ) 3)),
    one_le_gapBoundConst b Q w d]

/-- Strict positivity of `localGapConst`. -/
theorem localGapConst_pos (b Q : ℕ) (w : ℚ[X]) (d : ℕ) : 0 < localGapConst b Q w d :=
  lt_of_lt_of_le zero_lt_one (one_le_localGapConst b Q w d)

/-- Explicit displacement constant $C_{\mathrm{disp}}(b, Q, w, d) > 0$ bounding $m$-step window
displacement above $N + W$ by $C_{\mathrm{disp}} L^2$. -/
noncomputable def windowDispConst (b Q : ℕ) (w : ℚ[X]) (d : ℕ) : ℝ :=
  (d : ℝ) + localGapConst b Q w d

/-- Definitional unfolding of `windowDispConst`. -/
theorem windowDispConst_def (b Q : ℕ) (w : ℚ[X]) (d : ℕ) :
    windowDispConst b Q w d = (d : ℝ) + localGapConst b Q w d := by rfl

/-- Strict positivity of `windowDispConst`. -/
theorem windowDispConst_pos (b Q : ℕ) (w : ℚ[X]) (d : ℕ) : 0 < windowDispConst b Q w d := by
  rw [windowDispConst_def]; have := localGapConst_pos b Q w d; positivity

private theorem mul_localGap_le_windowDisp {b Q d N r : ℕ} {w : ℚ[X]}
    (hL1 : 1 ≤ logScale b N) (hr : r ≤ logScale b N) :
    (r : ℝ) * ((d : ℝ) * (logScale b N : ℝ) + localGapConst b Q w d) ≤
      windowDispConst b Q w d * (logScale b N : ℝ) ^ 2 := by
  have hL_ge1 : (1 : ℝ) ≤ (logScale b N : ℝ) := by exact_mod_cast hL1
  have hr_le : (r : ℝ) ≤ (logScale b N : ℝ) := by exact_mod_cast hr
  have hunit : (d : ℝ) * (logScale b N : ℝ) + localGapConst b Q w d ≤
      windowDispConst b Q w d * (logScale b N : ℝ) := by
    rw [windowDispConst_def]; nlinarith [localGapConst_pos b Q w d]
  exact (mul_le_mul hr_le hunit (by positivity [localGapConst_pos b Q w d])
    (Nat.cast_nonneg _)).trans_eq (by ring)

private theorem supportGap_le_localGapConst_of_le_three_mul {b Q d i₀ : ℕ} (hb : 2 ≤ b) {w : ℚ[X]}
    {S : Set ℕ} (hgap : ∀ i ≥ i₀, (supportGap S i : ℝ) ≤
      (d : ℝ) * Real.logb (b : ℝ) (supportEnum S i : ℝ) + gapBoundConst b Q w d)
    {N i : ℕ} (hN : 1 ≤ N) (hi : i₀ ≤ i) (ha_pos : 1 ≤ supportEnum S i)
    (ha_le : supportEnum S i ≤ 3 * N) :
    (supportGap S i : ℝ) ≤ (d : ℝ) * (logScale b N : ℝ) + localGapConst b Q w d := by
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hle := Real.logb_le_logb_of_le hb_gt1 (by exact_mod_cast ha_pos)
    (by exact_mod_cast ha_le : (supportEnum S i : ℝ) ≤ 3 * (N : ℝ))
  rw [Real.logb_mul (by norm_num) (by exact_mod_cast (by omega : N ≠ 0))] at hle
  have hceil : Real.logb (b : ℝ) (N : ℝ) ≤ (logScale b N : ℝ) := by
    rw [logScale_def]; exact Nat.le_ceil _
  rw [localGapConst_def]
  nlinarith [hgap i hi, Nat.cast_nonneg (α := ℝ) d, le_max_right 0 (Real.logb (b : ℝ) 3)]

/-- Uniform inverse-logarithmic lower bound $\delta \ge c_\delta / L$ on `windowDensity S N W`
across all admissible windows $N^\theta \le W \le N$. -/
theorem windowDensity_ge_inv_logScale {b : ℕ} (hb : 2 ≤ b) {w : ℚ[X]}
    (hw_int : w ∈ Polynomial.intValuedInt) {d N_pos : ℕ} (hw_deg : w.natDegree ≤ d)
    (hw_pos : ∀ n > N_pos, 1 ≤ w.eval (n : ℚ)) {S : Set ℕ} (hS_inf : S.Infinite)
    {P_num : ℤ} {Q_full : ℕ} (hQ_full : 1 ≤ Q_full)
    (hser : (P_num : ℝ) / (Q_full : ℝ) = weightedSeries b w S) {θ : ℝ} (hθ_pos : 0 < θ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ W : ℕ, (N : ℝ) ^ θ ≤ (W : ℝ) → W ≤ N →
      localDensityConst b (Nat.radicalCoprimePart b Q_full) w d / (logScale b N : ℝ) ≤
        windowDensity S N W := by
  rcases supportGap_le_logb_add hb hw_int hw_deg hw_pos hS_inf hQ_full hser with ⟨i₀, hgap⟩
  let K : ℝ := 2 * (d : ℝ) + gapBoundConst b (Nat.radicalCoprimePart b Q_full) w d
  have hK_pos : 0 < K := by
    have := gapBoundConst_pos b (Nat.radicalCoprimePart b Q_full) w d; positivity
  rcases exists_mul_logScale_pow_lt_rpow hb 1 (C := 2 * K) hθ_pos with ⟨N₁, hN₁⟩
  refine ⟨max 2 (max (supportEnum S (i₀ + 1)) N₁), fun N hN W hW_lo hW_hi ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hi₀1 : supportEnum S (i₀ + 1) ≤ N :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_asymp := hN₁ N (((le_max_right _ _).trans (le_max_right _ _)).trans hN)
  rw [pow_one] at hN_asymp
  have hL_ge1 : (1 : ℝ) ≤ (logScale b N : ℝ) := by exact_mod_cast one_le_logScale_of_le hb hN2
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hcov := le_add_one_mul_windowCount_of_gap_le hS_inf W hi₀1
    (B := K * (logScale b N : ℝ)) (fun i hi ha_le ↦ ?_)
  · have hW_ge : 2 * K * (logScale b N : ℝ) ≤ (W : ℝ) := hN_asymp.le.trans hW_lo
    have hW_pos : (0 : ℝ) < (W : ℝ) := lt_of_lt_of_le (by positivity) hW_ge
    push_cast at hcov; rw [windowDensity_def, localDensityConst_def]
    change (1 / (2 * K)) / (logScale b N : ℝ) ≤ (windowCount S N W : ℝ) / (W : ℝ)
    rw [div_div, div_le_div_iff₀ (by positivity) hW_pos]; nlinarith
  · have ha_pos : 1 ≤ supportEnum S i := by have := le_supportEnum_self hS_inf i; omega
    have hlog2 : Real.logb (b : ℝ) 2 ≤ 1 := by
      rw [Real.logb_le_iff_le_rpow hb_gt1 (by norm_num), Real.rpow_one]; exact_mod_cast hb
    have hle2N : (supportEnum S i : ℝ) ≤ 2 * (N : ℝ) :=
      by exact_mod_cast (by omega : supportEnum S i ≤ 2 * N)
    have hle := Real.logb_le_logb_of_le hb_gt1 (by exact_mod_cast ha_pos) hle2N
    rw [Real.logb_mul (by norm_num) (by exact_mod_cast (by omega : N ≠ 0))] at hle
    have hceil : Real.logb (b : ℝ) (N : ℝ) ≤ (logScale b N : ℝ) := by
      rw [logScale_def]; exact Nat.le_ceil _
    dsimp [K]
    nlinarith [hgap i (by omega), gapBoundConst_pos b (Nat.radicalCoprimePart b Q_full) w d,
      Nat.cast_nonneg (α := ℝ) d]

/-- Uniform divergence $m = \mathrm{windowWordLen}\, b\, S\, N\, W \to \infty$ as $N \to \infty$
across all admissible windows $N^\theta \le W \le N$. -/
theorem windowWordLen_tendsto_unif {b : ℕ} (hb : 2 ≤ b) {w : ℚ[X]}
    (hw_int : w ∈ Polynomial.intValuedInt) {d N_pos : ℕ} (hw_deg : w.natDegree ≤ d)
    (hw_pos : ∀ n > N_pos, 1 ≤ w.eval (n : ℚ)) {S : Set ℕ} (hS_inf : S.Infinite)
    {P_num : ℤ} {Q_full : ℕ} (hQ_full : 1 ≤ Q_full)
    (hser : (P_num : ℝ) / (Q_full : ℝ) = weightedSeries b w S)
    {θ : ℝ} (hθ_pos : 0 < θ) (M₀ : ℕ) :
    ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ W : ℕ, (N : ℝ) ^ θ ≤ (W : ℝ) → W ≤ N →
      M₀ ≤ windowWordLen b S N W := by
  rcases windowDensity_ge_inv_logScale hb hw_int hw_deg hw_pos hS_inf hQ_full hser hθ_pos
    with ⟨N₀, hN₀⟩
  set c := localDensityConst b (Nat.radicalCoprimePart b Q_full) w d
  have hc_pos : 0 < c := localDensityConst_pos b (Nat.radicalCoprimePart b Q_full) w d
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  rcases Filter.eventually_atTop.mp
    ((Real.tendsto_logb_atTop hb_gt1).eventually_ge_atTop (((M₀ : ℝ) ^ 2) / c)) with ⟨X₀, hX₀⟩
  refine ⟨max (max 2 N₀) (Nat.ceil X₀ + 1), fun N hN W hW_lo hW_hi ↦ ?_⟩
  have hN2 : 2 ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hδ := hN₀ N (((le_max_right _ _).trans (le_max_left _ _)).trans hN) W hW_lo hW_hi
  have hL_ge : ((M₀ : ℝ) ^ 2) / c ≤ (logScale b N : ℝ) :=
    (hX₀ (N : ℝ) ((Nat.le_ceil X₀).trans (Nat.cast_le.mpr
      (Nat.le_of_lt (Nat.lt_of_add_one_le ((le_max_right _ _).trans hN)))))).trans
      (by rw [logScale_def]; exact Nat.le_ceil _)
  have hL_pos : (0 : ℝ) < (logScale b N : ℝ) := by exact_mod_cast one_le_logScale_of_le hb hN2
  rw [windowWordLen_def]; refine Nat.le_floor ?_
  have hM₀_sq : (M₀ : ℝ) ^ 2 ≤ c * (logScale b N : ℝ) := by
    linarith [(div_le_iff₀ hc_pos).mp hL_ge]
  have hδ_nonneg : 0 ≤ windowDensity S N W := (div_pos hc_pos hL_pos).le.trans hδ
  have hprod_sq : c * (logScale b N : ℝ) ≤
      ((logScale b N : ℝ) * Real.sqrt (windowDensity S N W)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hδ_nonneg]
    have hm := mul_le_mul_of_nonneg_left hδ (sq_nonneg (logScale b N : ℝ))
    have hsimp : (logScale b N : ℝ) ^ 2 * (c / (logScale b N : ℝ)) = c * (logScale b N : ℝ) := by
      field_simp [hL_pos.ne']
    linarith
  have hnonneg : 0 ≤ (logScale b N : ℝ) * Real.sqrt (windowDensity S N W) :=
    mul_nonneg hL_pos.le (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg ((M₀ : ℝ) - (logScale b N : ℝ) * Real.sqrt (windowDensity S N W))]

/-- Uniform strict inequality $m < M$ (`windowWordLen b S N W < windowCount S N W`) across all
admissible windows $N^\theta \le W \le N$. -/
theorem windowWordLen_lt_windowCount {b : ℕ} (hb : 2 ≤ b) {w : ℚ[X]}
    (hw_int : w ∈ Polynomial.intValuedInt) {d N_pos : ℕ} (hw_deg : w.natDegree ≤ d)
    (hw_pos : ∀ n > N_pos, 1 ≤ w.eval (n : ℚ)) {S : Set ℕ} (hS_inf : S.Infinite)
    {P_num : ℤ} {Q_full : ℕ} (hQ_full : 1 ≤ Q_full)
    (hser : (P_num : ℝ) / (Q_full : ℝ) = weightedSeries b w S) {θ : ℝ} (hθ_pos : 0 < θ) :
    ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ W : ℕ, (N : ℝ) ^ θ ≤ (W : ℝ) → W ≤ N →
      windowWordLen b S N W < windowCount S N W := by
  rcases windowDensity_ge_inv_logScale hb hw_int hw_deg hw_pos hS_inf hQ_full hser hθ_pos
    with ⟨N₀, hN₀⟩
  set c := localDensityConst b (Nat.radicalCoprimePart b Q_full) w d
  have hc_pos : 0 < c := localDensityConst_pos b (Nat.radicalCoprimePart b Q_full) w d
  rcases exists_mul_logScale_pow_lt_rpow hb 3 (θ := 2 * θ) (C := 1 / c) (by positivity)
    with ⟨N₂, hN₂⟩
  refine ⟨max 2 (max N₀ N₂), fun N hN W hW_lo hW_hi ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hδ := hN₀ N (((le_max_left _ _).trans (le_max_right _ _)).trans hN) W hW_lo hW_hi
  have hL3 := hN₂ N (((le_max_right _ _).trans (le_max_right _ _)).trans hN)
  have hL_pos : (0 : ℝ) < (logScale b N : ℝ) := by exact_mod_cast one_le_logScale_of_le hb hN2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNθ_pos : 0 < (N : ℝ) ^ θ := Real.rpow_pos_of_pos hN_pos θ
  have hW_pos : (0 : ℝ) < (W : ℝ) := lt_of_lt_of_le hNθ_pos hW_lo
  have hW_sq : (N : ℝ) ^ (2 * θ) ≤ (W : ℝ) ^ 2 := by
    have hrw : (N : ℝ) ^ (2 * θ) = ((N : ℝ) ^ θ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ θ) 2, ← Real.rpow_mul hN_pos.le, mul_comm]; norm_num
    exact hrw ▸ pow_le_pow_left₀ hNθ_pos.le hW_lo 2
  have hL3_W2 : (logScale b N : ℝ) ^ 3 < c * (W : ℝ) ^ 2 := by
    have hm := mul_lt_mul_of_pos_left (lt_of_lt_of_le hL3 hW_sq) hc_pos
    have hsimp : c * ((1 / c) * (logScale b N : ℝ) ^ 3) = (logScale b N : ℝ) ^ 3 := by
      field_simp [hc_pos.ne']
    linarith
  rw [windowDensity_def] at hδ
  have hM_ge : c * (W : ℝ) / (logScale b N : ℝ) ≤ (windowCount S N W : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hδ hW_pos.le
    rwa [div_mul_cancel₀ _ hW_pos.ne', div_mul_eq_mul_div] at hm
  have hL2_lt_M : (logScale b N : ℝ) ^ 2 / (W : ℝ) < (windowCount S N W : ℝ) :=
    lt_of_lt_of_le ((div_lt_div_iff₀ hW_pos hL_pos).mpr (by nlinarith)) hM_ge
  have hM_pos : 0 < (windowCount S N W : ℝ) :=
    lt_trans (div_pos (pow_pos hL_pos 2) hW_pos) hL2_lt_M
  have hm_le : (windowWordLen b S N W : ℝ) ≤
      (logScale b N : ℝ) * Real.sqrt ((windowCount S N W : ℝ) / (W : ℝ)) := by
    rw [windowWordLen_def, windowDensity_def]
    exact Nat.floor_le (mul_nonneg hL_pos.le (Real.sqrt_nonneg _))
  have hsq_lt : (windowWordLen b S N W : ℝ) ^ 2 < (windowCount S N W : ℝ) ^ 2 := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 2).trans_lt ?_
    have heq : ((logScale b N : ℝ) * Real.sqrt ((windowCount S N W : ℝ) / (W : ℝ))) ^ 2 =
        ((logScale b N : ℝ) ^ 2 / (W : ℝ)) * (windowCount S N W : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hM_pos.le hW_pos.le)]; ring
    exact heq.trans_lt ((mul_lt_mul_of_pos_right hL2_lt_M hM_pos).trans_eq (sq _).symm)
  exact_mod_cast (by nlinarith [Nat.cast_nonneg (α := ℝ) (windowWordLen b S N W)] :
    (windowWordLen b S N W : ℝ) < (windowCount S N W : ℝ))

/-- Uniform displacement and gap bounds along any $m$-step window starting at
$a_k \in (N, N + W]$ ($W \le N$): every $a_{k+r}$ ($r \le m$) stays at most $3N$ and at most
$N + W + C_{\mathrm{disp}} L^2$, and every gap $g_{k+r}$ ($r < m$) is at most
$d L + C_{\mathrm{local}}$. -/
theorem supportEnum_le_three_mul_and_window_disp {b : ℕ} (hb : 2 ≤ b) {w : ℚ[X]}
    (hw_int : w ∈ Polynomial.intValuedInt) {d N_pos : ℕ} (hw_deg : w.natDegree ≤ d)
    (hw_pos : ∀ n > N_pos, 1 ≤ w.eval (n : ℚ)) {S : Set ℕ} (hS_inf : S.Infinite)
    {P_num : ℤ} {Q_full : ℕ} (hQ_full : 1 ≤ Q_full)
    (hser : (P_num : ℝ) / (Q_full : ℝ) = weightedSeries b w S) :
    ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ W ≤ N,
      ∀ k : ℕ, supportEnum S k ∈ Set.Ioc N (N + W) →
        (∀ r ≤ windowWordLen b S N W, supportEnum S (k + r) ≤ 3 * N ∧
          (supportEnum S (k + r) : ℝ) ≤ (N + W : ℝ) +
            windowDispConst b (Nat.radicalCoprimePart b Q_full) w d *
              (logScale b N : ℝ) ^ 2) ∧
        (∀ r < windowWordLen b S N W, (supportGap S (k + r) : ℝ) ≤
          (d : ℝ) * (logScale b N : ℝ) +
            localGapConst b (Nat.radicalCoprimePart b Q_full) w d) := by
  rcases supportGap_le_logb_add hb hw_int hw_deg hw_pos hS_inf hQ_full hser with ⟨i₀, hgap⟩
  set Q := Nat.radicalCoprimePart b Q_full
  rcases exists_mul_logScale_pow_lt_rpow hb 2 (θ := 1)
    (C := windowDispConst b Q w d) zero_lt_one with ⟨N₂, hN₂⟩
  refine ⟨max 2 (max (supportEnum S i₀) N₂), fun N hN W hW_hi k hk ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hi₀_N : supportEnum S i₀ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hdisp_lt : windowDispConst b Q w d * (logScale b N : ℝ) ^ 2 < (N : ℝ) := by
    have h := hN₂ N (((le_max_right _ _).trans (le_max_right _ _)).trans hN)
    rwa [Real.rpow_one] at h
  have hL1 := one_le_logScale_of_le hb hN2
  have hm_le_L := windowWordLen_le_logScale b S N W
  have hk_ge_i₀ : i₀ ≤ k := by
    by_contra hlt; push Not at hlt
    have := (supportEnum_strictMono hS_inf).monotone hlt.le; have := hk.1; omega
  have hmain : ∀ r ≤ windowWordLen b S N W, supportEnum S (k + r) ≤ 3 * N ∧
      (supportEnum S (k + r) : ℝ) ≤ (supportEnum S k : ℝ) +
        (r : ℝ) * ((d : ℝ) * (logScale b N : ℝ) + localGapConst b Q w d) := by
    intro r hr; induction r with
    | zero =>
      simp only [add_zero, Nat.cast_zero, zero_mul]
      exact ⟨by have := hk.2; omega, le_rfl⟩
    | succ r ih =>
      rcases ih (by omega) with ⟨ha_3N, ha_step⟩
      have ha_pos : 1 ≤ supportEnum S (k + r) := by
        have := (supportEnum_strictMono hS_inf).monotone (Nat.le_add_right k r)
        have := hk.1; omega
      have hg_le := supportGap_le_localGapConst_of_le_three_mul hb hgap
        (by omega : 1 ≤ N) (by omega : i₀ ≤ k + r) ha_pos ha_3N
      have hnext_eq : supportEnum S (k + (r + 1)) =
          supportEnum S (k + r) + supportGap S (k + r) := by
        rw [show k + (r + 1) = k + r + 1 by omega]
        exact (supportEnum_add_supportGap hS_inf (k + r)).symm
      have hnext_real : (supportEnum S (k + (r + 1)) : ℝ) ≤ (supportEnum S k : ℝ) +
          ((r + 1 : ℕ) : ℝ) * ((d : ℝ) * (logScale b N : ℝ) + localGapConst b Q w d) := by
        rw [hnext_eq, Nat.cast_add, Nat.cast_add, Nat.cast_one]; linarith
      have hdisp_r := mul_localGap_le_windowDisp (Q := Q) (w := w) (d := d) hL1 (hr.trans hm_le_L)
      have hak_le : (supportEnum S k : ℝ) ≤ 2 * (N : ℝ) :=
        by exact_mod_cast (hk.2.trans (by omega : N + W ≤ 2 * N))
      have hlt_3N : (supportEnum S (k + (r + 1)) : ℝ) ≤ ((3 * N : ℕ) : ℝ) := by
        push_cast; linarith
      exact ⟨Nat.cast_le.mp hlt_3N, hnext_real⟩
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rcases hmain r hr with ⟨ha_3N, ha_step⟩
    have hdisp_r := mul_localGap_le_windowDisp (Q := Q) (w := w) (d := d) hL1 (hr.trans hm_le_L)
    have hak_NW : (supportEnum S k : ℝ) ≤ (N + W : ℝ) := by exact_mod_cast hk.2
    exact ⟨ha_3N, by linarith⟩
  · rcases hmain r hr.le with ⟨ha_3N, _⟩
    have ha_pos : 1 ≤ supportEnum S (k + r) := by
      have := (supportEnum_strictMono hS_inf).monotone (Nat.le_add_right k r)
      have := hk.1; omega
    exact supportGap_le_localGapConst_of_le_three_mul hb hgap
      (by omega : 1 ≤ N) (by omega : i₀ ≤ k + r) ha_pos ha_3N

/-- Uniform $o(W)$ displacement bound $a_{k+r} \le N + W + \varepsilon W$ across all admissible
windows $N^\theta \le W \le N$ for every $\varepsilon > 0$. -/
theorem supportEnum_le_add_mul_width {b : ℕ} (hb : 2 ≤ b) {w : ℚ[X]}
    (hw_int : w ∈ Polynomial.intValuedInt) {d N_pos : ℕ} (hw_deg : w.natDegree ≤ d)
    (hw_pos : ∀ n > N_pos, 1 ≤ w.eval (n : ℚ)) {S : Set ℕ} (hS_inf : S.Infinite)
    {P_num : ℤ} {Q_full : ℕ} (hQ_full : 1 ≤ Q_full)
    (hser : (P_num : ℝ) / (Q_full : ℝ) = weightedSeries b w S)
    {θ : ℝ} (hθ_pos : 0 < θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N_ε : ℕ, ∀ N ≥ N_ε, ∀ W : ℕ, (N : ℝ) ^ θ ≤ (W : ℝ) → W ≤ N →
      ∀ k : ℕ, supportEnum S k ∈ Set.Ioc N (N + W) →
        ∀ r ≤ windowWordLen b S N W,
          (supportEnum S (k + r) : ℝ) ≤ (N + W : ℝ) + ε * (W : ℝ) := by
  rcases supportEnum_le_three_mul_and_window_disp hb hw_int hw_deg hw_pos hS_inf hQ_full hser
    with ⟨N₁, hN₁⟩
  set Q := Nat.radicalCoprimePart b Q_full
  rcases exists_mul_logScale_pow_lt_rpow hb 2 (θ := θ)
    (C := windowDispConst b Q w d / ε) hθ_pos with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun N hN W hW_lo hW_hi k hk r hr ↦ ?_⟩
  have hdisp := ((hN₁ N ((le_max_left _ _).trans hN) W hW_hi k hk).1 r hr).2
  have hasymp := hN₂ N ((le_max_right _ _).trans hN)
  have hm := mul_lt_mul_of_pos_left (lt_of_lt_of_le hasymp hW_lo) hε
  have hsimp : ε * ((windowDispConst b Q w d / ε) * (logScale b N : ℝ) ^ 2) =
      windowDispConst b Q w d * (logScale b N : ℝ) ^ 2 := by field_simp [hε.ne']
  linarith

/-! ### Window mass, short windows, and positive-word complexity -/

/-- Uniform upper bound $V_k \le m (d L + C_{\mathrm{local}})$ on the span of an $m$-gap window
starting at $a_k \in (N, N + W]$ for any $m \le \mathrm{windowWordLen}\, b\, S\, N\, W$. -/
theorem windowSpan_le {b : ℕ} (hb : 2 ≤ b) {w : ℚ[X]}
    (hw_int : w ∈ Polynomial.intValuedInt) {d N_pos : ℕ} (hw_deg : w.natDegree ≤ d)
    (hw_pos : ∀ n > N_pos, 1 ≤ w.eval (n : ℚ)) {S : Set ℕ} (hS_inf : S.Infinite)
    {P_num : ℤ} {Q_full : ℕ} (hQ_full : 1 ≤ Q_full)
    (hser : (P_num : ℝ) / (Q_full : ℝ) = weightedSeries b w S) :
    ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ W ≤ N,
      ∀ k ∈ windowIndexSet S N W, ∀ m ≤ windowWordLen b S N W,
        (windowSpan S k m : ℝ) ≤ (m : ℝ) *
          ((d : ℝ) * (logScale b N : ℝ) +
            localGapConst b (Nat.radicalCoprimePart b Q_full) w d) := by
  rcases supportEnum_le_three_mul_and_window_disp hb hw_int hw_deg hw_pos hS_inf hQ_full hser
    with ⟨N₁, hN₁⟩
  refine ⟨N₁, fun N hN W hW_hi k hk m hm ↦ ?_⟩
  have hgap := (hN₁ N hN W hW_hi k ((mem_windowIndexSet_iff hS_inf).mp hk)).2
  rw [windowSpan_eq_sum_range hS_inf]
  refine (Finset.sum_le_sum fun r hr ↦
    hgap r (lt_of_lt_of_le (Finset.mem_range.mp hr) hm)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Total window-span lower bound
$\sum_{k \in I} V_k \ge m W - m^2 (d L + C_{\mathrm{local}})$ uniformly across admissible windows
$N^\theta \le W \le N$. -/
theorem sum_windowSpan_ge {b : ℕ} (hb : 2 ≤ b) {w : ℚ[X]}
    (hw_int : w ∈ Polynomial.intValuedInt) {d N_pos : ℕ} (hw_deg : w.natDegree ≤ d)
    (hw_pos : ∀ n > N_pos, 1 ≤ w.eval (n : ℚ)) {S : Set ℕ} (hS_inf : S.Infinite)
    {P_num : ℤ} {Q_full : ℕ} (hQ_full : 1 ≤ Q_full)
    (hser : (P_num : ℝ) / (Q_full : ℝ) = weightedSeries b w S) {θ : ℝ} (hθ_pos : 0 < θ) :
    ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ W : ℕ, (N : ℝ) ^ θ ≤ (W : ℝ) → W ≤ N →
      let m := windowWordLen b S N W
      (m : ℝ) * (W : ℝ) - (m : ℝ) ^ 2 *
        ((d : ℝ) * (logScale b N : ℝ) +
          localGapConst b (Nat.radicalCoprimePart b Q_full) w d) ≤
        ∑ k ∈ windowIndexSet S N W, (windowSpan S k m : ℝ) := by
  rcases supportGap_le_logb_add hb hw_int hw_deg hw_pos hS_inf hQ_full hser with ⟨i₀, hgap⟩
  rcases supportEnum_le_three_mul_and_window_disp hb hw_int hw_deg hw_pos hS_inf hQ_full hser
    with ⟨N_disp, hdisp⟩
  rcases windowWordLen_lt_windowCount hb hw_int hw_deg hw_pos hS_inf hQ_full hser hθ_pos
    with ⟨N_lt, hlt_M⟩
  refine ⟨max 2 (max (supportEnum S (i₀ + 1)) (max N_disp N_lt)), fun N hN W hW_lo hW_hi ↦ ?_⟩
  intro m; by_cases hm0 : m = 0
  · simp [hm0, windowSpan_def]
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
  have hM_gt : m < windowCount S N W :=
    hlt_M N (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN)
      W hW_lo hW_hi
  rcases windowIndexSet_eq_Ico hS_inf N W with ⟨i₁, hIco, hi₁_gt, hi₁_prev, hi₂_gt, hi₂_prev⟩
  have hi₀1_le : supportEnum S (i₀ + 1) ≤ N :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hi₀_lt_i₁ : i₀ + 1 < i₁ := by
    by_contra hle; push Not at hle; have := (supportEnum_strictMono hS_inf).monotone hle; omega
  have hi₁_mem : supportEnum S i₁ ∈ Set.Ioc N (N + W) :=
    ⟨hi₁_gt, ((supportEnum_strictMono hS_inf).monotone
      (by omega : i₁ ≤ i₁ + windowCount S N W - 1)).trans (hi₂_prev (by omega))⟩
  have hdisp_i₁ := hdisp N
    (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN)
    W hW_hi i₁ hi₁_mem
  have hprev_gap : (supportGap S (i₁ - 1) : ℝ) ≤
      (d : ℝ) * (logScale b N : ℝ) + localGapConst b (Nat.radicalCoprimePart b Q_full) w d := by
    have ha_le : supportEnum S (i₁ - 1) ≤ N := hi₁_prev (by omega)
    have ha_pos : 1 ≤ supportEnum S (i₁ - 1) := by
      have := le_supportEnum_self hS_inf (i₁ - 1); omega
    exact supportGap_le_localGapConst_of_le_three_mul hb hgap
      (by have := (le_max_left _ _).trans hN; omega) (by omega) ha_pos (by omega)
  have hdouble : ∑ k ∈ windowIndexSet S N W, (windowSpan S k m : ℝ) =
      ∑ r ∈ Finset.range m,
        ((supportEnum S (i₁ + windowCount S N W + r) : ℝ) - (supportEnum S (i₁ + r) : ℝ)) := by
    rw [hIco, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    simp_rw [windowSpan_eq_sum_range hS_inf]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hrw : (∑ x ∈ Finset.range (windowCount S N W), (supportGap S (i₁ + x + r) : ℝ)) =
        ∑ x ∈ Finset.range (windowCount S N W), (supportGap S (i₁ + r + x) : ℝ) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [show i₁ + x + r = i₁ + r + x by omega]
    have hle : supportEnum S (i₁ + r) ≤ supportEnum S (i₁ + windowCount S N W + r) :=
      (supportEnum_strictMono hS_inf).monotone (by omega)
    rw [hrw, ← windowSpan_eq_sum_range hS_inf (i₁ + r) (windowCount S N W), windowSpan_def,
      show i₁ + r + windowCount S N W = i₁ + windowCount S N W + r by omega, Nat.cast_sub hle]
  rw [hdouble]
  set B := (d : ℝ) * (logScale b N : ℝ) + localGapConst b (Nat.radicalCoprimePart b Q_full) w d
  have hB_pos : 0 < B := by
    have := localGapConst_pos b (Nat.radicalCoprimePart b Q_full) w d; positivity
  have hterm_ge : ∀ r ∈ Finset.range m, (W : ℝ) - (m : ℝ) * B ≤
      (supportEnum S (i₁ + windowCount S N W + r) : ℝ) - (supportEnum S (i₁ + r) : ℝ) := by
    intro r hr; have hr_lt : r < m := Finset.mem_range.mp hr
    have hhi : (N : ℝ) + (W : ℝ) ≤ (supportEnum S (i₁ + windowCount S N W + r) : ℝ) := by
      have := (supportEnum_strictMono hS_inf).monotone
        (Nat.le_add_right (i₁ + windowCount S N W) r)
      exact_mod_cast (by omega : N + W ≤ supportEnum S (i₁ + windowCount S N W + r))
    have hlo1 : (supportEnum S i₁ : ℝ) ≤ (N : ℝ) + B := by
      have h := supportEnum_add_supportGap hS_inf (i₁ - 1)
      rw [show i₁ - 1 + 1 = i₁ by omega] at h
      have hprev_N : (supportEnum S (i₁ - 1) : ℝ) ≤ (N : ℝ) :=
        by exact_mod_cast hi₁_prev (by omega)
      rw [← h, Nat.cast_add]; linarith
    have hlo2 : (supportEnum S (i₁ + r) : ℝ) - (supportEnum S i₁ : ℝ) ≤ (r : ℝ) * B := by
      have hle := (supportEnum_strictMono hS_inf).monotone (Nat.le_add_right i₁ r)
      rw [← Nat.cast_sub hle, ← windowSpan_def, windowSpan_eq_sum_range hS_inf]
      refine (Finset.sum_le_sum fun t ht ↦
        hdisp_i₁.2 t ((Finset.mem_range.mp ht).trans hr_lt)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hr1_le : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hr_lt
    linarith [mul_le_mul_of_nonneg_right hr1_le hB_pos.le]
  have hsum_ge := Finset.sum_le_sum hterm_ge
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_ge
  linarith [show (m : ℝ) * ((W : ℝ) - (m : ℝ) * B) = (m : ℝ) * (W : ℝ) - (m : ℝ) ^ 2 * B by ring]

/-- Asymptotic window-mass lower bound $\sum_{k \in I} V_k \ge (1 - \varepsilon) m W$ holding
uniformly over $N^\theta \le W \le N$ for every $\varepsilon > 0$. -/
theorem sum_windowSpan_ge_one_sub_mul {b : ℕ} (hb : 2 ≤ b) {w : ℚ[X]}
    (hw_int : w ∈ Polynomial.intValuedInt) {d N_pos : ℕ} (hw_deg : w.natDegree ≤ d)
    (hw_pos : ∀ n > N_pos, 1 ≤ w.eval (n : ℚ)) {S : Set ℕ} (hS_inf : S.Infinite)
    {P_num : ℤ} {Q_full : ℕ} (hQ_full : 1 ≤ Q_full)
    (hser : (P_num : ℝ) / (Q_full : ℝ) = weightedSeries b w S)
    {θ : ℝ} (hθ_pos : 0 < θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N_ε : ℕ, ∀ N ≥ N_ε, ∀ W : ℕ, (N : ℝ) ^ θ ≤ (W : ℝ) → W ≤ N →
      (1 - ε) * (windowWordLen b S N W : ℝ) * (W : ℝ) ≤
        ∑ k ∈ windowIndexSet S N W, (windowSpan S k (windowWordLen b S N W) : ℝ) := by
  rcases sum_windowSpan_ge hb hw_int hw_deg hw_pos hS_inf hQ_full hser hθ_pos with ⟨N₁, hN₁⟩
  set Q := Nat.radicalCoprimePart b Q_full
  rcases exists_mul_logScale_pow_lt_rpow hb 2 (θ := θ)
    (C := windowDispConst b Q w d / ε) hθ_pos with ⟨N₂, hN₂⟩
  refine ⟨max 2 (max N₁ N₂), fun N hN W hW_lo hW_hi ↦ ?_⟩
  have hbase := hN₁ N (((le_max_left _ _).trans (le_max_right _ _)).trans hN) W hW_lo hW_hi
  have hasymp := hN₂ N (((le_max_right _ _).trans (le_max_right _ _)).trans hN)
  have hL1 := one_le_logScale_of_le hb ((le_max_left _ _).trans hN)
  set m := windowWordLen b S N W
  have herr_W : windowDispConst b Q w d * (logScale b N : ℝ) ^ 2 ≤ ε * (W : ℝ) := by
    have hm1 := mul_lt_mul_of_pos_left (lt_of_lt_of_le hasymp hW_lo) hε
    have hsimp : ε * ((windowDispConst b Q w d / ε) * (logScale b N : ℝ) ^ 2) =
        windowDispConst b Q w d * (logScale b N : ℝ) ^ 2 := by field_simp [hε.ne']
    linarith
  have h1 := mul_localGap_le_windowDisp (Q := Q) (w := w) (d := d) hL1
    (windowWordLen_le_logScale b S N W)
  nlinarith [mul_le_mul_of_nonneg_left (h1.trans herr_W) (Nat.cast_nonneg m)]

/-- Lower bound $\frac{1}{2} L \sqrt{\delta} \le m$ once $m$ (`windowWordLen b S N W`) is
positive. -/
theorem half_mul_le_windowWordLen_of_pos {b : ℕ} {S : Set ℕ} {N W : ℕ}
    (hm : 1 ≤ windowWordLen b S N W) :
    (1 / 2 : ℝ) * (logScale b N : ℝ) * Real.sqrt (windowDensity S N W) ≤
      (windowWordLen b S N W : ℝ) := by
  have hlt : (logScale b N : ℝ) * Real.sqrt (windowDensity S N W) <
      (windowWordLen b S N W : ℝ) + 1 := by rw [windowWordLen_def]; exact Nat.lt_floor_add_one _
  linarith [show (1 : ℝ) ≤ (windowWordLen b S N W : ℝ) by exact_mod_cast hm]

/-- Short-window total span estimate $\sum_{V_k \le C_0 L} V_k \le 2 C_0 \sqrt{\delta_0}\, m W$
under $\delta \le \delta_0$ and $m \ge \frac{1}{2} L \sqrt{\delta}$. -/
theorem sum_short_windowSpan_le {b : ℕ} {S : Set ℕ} (hS_inf : S.Infinite)
    {N W m : ℕ} {C₀ δ₀ : ℝ} (hC₀ : 0 ≤ C₀) (hδ : windowDensity S N W ≤ δ₀)
    (hm : (1 / 2 : ℝ) * (logScale b N : ℝ) * Real.sqrt (windowDensity S N W) ≤ (m : ℝ)) :
    ∑ k ∈ (windowIndexSet S N W).filter
        (fun k ↦ (windowSpan S k m : ℝ) ≤ C₀ * (logScale b N : ℝ)),
      (windowSpan S k m : ℝ) ≤ 2 * C₀ * Real.sqrt δ₀ * (m : ℝ) * (W : ℝ) := by
  set L := logScale b N
  by_cases hW : W = 0
  · subst hW; simp [show windowIndexSet S N 0 = ∅ by ext k; simp [mem_windowIndexSet_iff hS_inf]]
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hW
  have hsum_le_card :
      ∑ k ∈ (windowIndexSet S N W).filter
          (fun k ↦ (windowSpan S k m : ℝ) ≤ C₀ * (L : ℝ)), (windowSpan S k m : ℝ) ≤
        (windowCount S N W : ℝ) * (C₀ * (L : ℝ)) := by
    refine (Finset.sum_le_sum fun k hk ↦ (Finset.mem_filter.mp hk).2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← card_windowIndexSet hS_inf]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _)
      (mul_nonneg hC₀ (Nat.cast_nonneg L))
  refine hsum_le_card.trans ?_
  have hδ_nonneg : 0 ≤ windowDensity S N W := by rw [windowDensity_def]; positivity
  have hM_eq : (windowCount S N W : ℝ) =
      Real.sqrt (windowDensity S N W) * Real.sqrt (windowDensity S N W) * (W : ℝ) := by
    rw [Real.mul_self_sqrt hδ_nonneg, windowDensity_def, div_mul_cancel₀ _ hW_pos.ne']
  have h1 : C₀ * ((L : ℝ) * Real.sqrt (windowDensity S N W)) ≤ C₀ * (2 * (m : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hC₀
  have h2 := mul_le_mul h1 (Real.sqrt_le_sqrt hδ) (Real.sqrt_nonneg _) (by positivity)
  rw [hM_eq]; linarith [mul_le_mul_of_nonneg_right h2 hW_pos.le]

/-! ### Positive gap-word enumeration and entropy bound -/

private def positiveWordsUpTo : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | m + 1, K => insert [] ((Finset.Icc 1 K ×ˢ positiveWordsUpTo m K).image (fun p ↦ p.1 :: p.2))

private theorem mem_positiveWordsUpTo_iff (m K : ℕ) (gs : List ℕ) :
    gs ∈ positiveWordsUpTo m K ↔ (∀ g ∈ gs, 1 ≤ g ∧ g ≤ K) ∧ gs.length ≤ m := by
  induction m generalizing gs with
  | zero =>
    simp only [positiveWordsUpTo, Finset.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨by simp [h], h⟩, fun h ↦ h.2⟩
  | succ m ih =>
    simp only [positiveWordsUpTo, Finset.mem_insert, Finset.mem_image, Finset.mem_product,
      Finset.mem_Icc, Prod.exists]
    cases gs with
    | nil => simp
    | cons g tl =>
      simp only [reduceCtorEq, List.cons.injEq, false_or, List.mem_cons, forall_eq_or_imp,
        List.length_cons, Nat.add_le_add_iff_right]
      exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h1, h2⟩ ↦ h1 ▸ h2 ▸ ⟨⟨ha, ((ih b).mp hb).1⟩, ((ih b).mp hb).2⟩,
        fun ⟨⟨hg, htl⟩, hlen⟩ ↦ ⟨g, tl, ⟨hg, (ih tl).mpr ⟨htl, hlen⟩⟩, rfl, rfl⟩⟩

/-- Finite set of all positive-integer gap words `gs : List ℕ` (`∀ g ∈ gs, 1 ≤ g`) of length at
most `m` and real span `(wordSpan gs : ℝ) ≤ S_max` (for `S_max ≥ 0`). -/
noncomputable def positiveWords (m : ℕ) (S_max : ℝ) : Finset (List ℕ) :=
  (positiveWordsUpTo m (Nat.floor S_max)).filter (fun gs ↦ wordSpan gs ≤ Nat.floor S_max)

/-- Exact membership characterization of `positiveWords m S_max` for `0 ≤ S_max`. -/
theorem mem_positiveWords_iff {m : ℕ} {S_max : ℝ} (hS : 0 ≤ S_max) {gs : List ℕ} :
    gs ∈ positiveWords m S_max ↔
      (∀ g ∈ gs, 1 ≤ g) ∧ gs.length ≤ m ∧ (wordSpan gs : ℝ) ≤ S_max := by
  rw [positiveWords, Finset.mem_filter, mem_positiveWordsUpTo_iff, Nat.le_floor_iff hS]
  refine ⟨fun ⟨⟨hpos, hlen⟩, hspan⟩ ↦ ⟨fun g hg ↦ (hpos g hg).1, hlen, hspan⟩,
    fun ⟨hpos, hlen, hspan⟩ ↦ ⟨⟨fun g hg ↦ ⟨hpos g hg, ?_⟩, hlen⟩, hspan⟩⟩
  have hspan_nat : wordSpan gs ≤ Nat.floor S_max := Nat.le_floor hspan
  rw [wordSpan_def] at hspan_nat; exact (List.le_sum_of_mem hg).trans hspan_nat

private def partialSumsAux (prev : ℕ) : List ℕ → List ℕ
  | [] => []
  | g :: gs => (prev + g) :: partialSumsAux (prev + g) gs

private theorem length_partialSumsAux (prev : ℕ) (gs : List ℕ) :
    (partialSumsAux prev gs).length = gs.length := by
  induction gs generalizing prev <;> simp [partialSumsAux, *]

private theorem mem_partialSumsAux_bounds {prev : ℕ} {gs : List ℕ}
    (hpos : ∀ g ∈ gs, 1 ≤ g) {x : ℕ} (hx : x ∈ partialSumsAux prev gs) :
    prev + 1 ≤ x ∧ x ≤ prev + wordSpan gs := by
  induction gs generalizing prev with
  | nil => simp [partialSumsAux] at hx
  | cons g tl ih =>
    have hg1 := hpos g List.mem_cons_self
    have htl : ∀ y ∈ tl, 1 ≤ y := fun y hy ↦ hpos y (List.mem_cons_of_mem g hy)
    simp only [partialSumsAux, List.mem_cons, wordSpan_cons] at hx ⊢
    rcases hx with rfl | hx_tl
    · omega
    · have := ih htl hx_tl; omega

private theorem partialSumsAux_toFinset_inj {prev : ℕ} {gs₁ gs₂ : List ℕ}
    (hpos₁ : ∀ g ∈ gs₁, 1 ≤ g) (hpos₂ : ∀ g ∈ gs₂, 1 ≤ g)
    (heq : (partialSumsAux prev gs₁).toFinset = (partialSumsAux prev gs₂).toFinset) :
    gs₁ = gs₂ := by
  induction gs₁ generalizing prev gs₂ with
  | nil =>
    cases gs₂ with
    | nil => rfl
    | cons g₂ _ =>
      have : prev + g₂ ∈ (partialSumsAux prev []).toFinset := by rw [heq]; simp [partialSumsAux]
      simp [partialSumsAux] at this
  | cons g₁ tl₁ ih =>
    cases gs₂ with
    | nil =>
      have : prev + g₁ ∈ (partialSumsAux prev []).toFinset := by rw [← heq]; simp [partialSumsAux]
      simp [partialSumsAux] at this
    | cons g₂ tl₂ =>
      have htl₁ : ∀ y ∈ tl₁, 1 ≤ y := fun y hy ↦ hpos₁ y (List.mem_cons_of_mem g₁ hy)
      have htl₂ : ∀ y ∈ tl₂, 1 ≤ y := fun y hy ↦ hpos₂ y (List.mem_cons_of_mem g₂ hy)
      have hmem₁ : prev + g₁ ∈ (partialSumsAux prev (g₂ :: tl₂)).toFinset := by
        rw [← heq]; simp [partialSumsAux]
      have hmem₂ : prev + g₂ ∈ (partialSumsAux prev (g₁ :: tl₁)).toFinset := by
        rw [heq]; simp [partialSumsAux]
      simp only [partialSumsAux, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
        at hmem₁ hmem₂ heq
      have hg_eq : g₁ = g₂ := by
        rcases hmem₁ with h1 | h1 <;> rcases hmem₂ with h2 | h2
        · omega
        · have := (mem_partialSumsAux_bounds htl₁ h2).1; omega
        · have := (mem_partialSumsAux_bounds htl₂ h1).1; omega
        · have := (mem_partialSumsAux_bounds htl₂ h1).1
          have := (mem_partialSumsAux_bounds htl₁ h2).1; omega
      subst hg_eq
      have hnot₁ : prev + g₁ ∉ (partialSumsAux (prev + g₁) tl₁).toFinset := fun hm ↦ by
        have := (mem_partialSumsAux_bounds htl₁ (List.mem_toFinset.mp hm)).1; omega
      have hnot₂ : prev + g₁ ∉ (partialSumsAux (prev + g₁) tl₂).toFinset := fun hm ↦ by
        have := (mem_partialSumsAux_bounds htl₂ (List.mem_toFinset.mp hm)).1; omega
      have herase := congr_arg (fun s : Finset ℕ ↦ s.erase (prev + g₁)) heq
      rw [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] at herase
      rw [ih htl₁ htl₂ herase]

private theorem card_positiveWords_le_sum_choose (m : ℕ) {S_max : ℝ} (hS : 0 ≤ S_max) :
    (positiveWords m S_max).card ≤
      ∑ r ∈ Finset.range (m + 1), (Nat.floor S_max).choose r := by
  set K := Nat.floor S_max
  let T : Finset (Finset ℕ) := (Finset.range (m + 1)).biUnion ((Finset.Icc 1 K).powersetCard)
  have hinj : (positiveWords m S_max).card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun gs ↦ (partialSumsAux 0 gs).toFinset)
      (fun gs hgs ↦ ?_) (fun gs₁ hgs₁ gs₂ hgs₂ heq ↦
        partialSumsAux_toFinset_inj ((mem_positiveWords_iff hS).mp hgs₁).1
          ((mem_positiveWords_iff hS).mp hgs₂).1 heq)
    rcases (mem_positiveWords_iff hS).mp hgs with ⟨hpos, hlen, hspan⟩
    have hspan_nat : wordSpan gs ≤ K := (Nat.le_floor_iff hS).mpr hspan
    simp only [Finset.mem_coe, T, Finset.mem_biUnion]
    refine ⟨(partialSumsAux 0 gs).toFinset.card, Finset.mem_range.mpr ?_,
      Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, rfl⟩⟩
    · have hc := List.toFinset_card_le (partialSumsAux 0 gs)
      rw [length_partialSumsAux] at hc; omega
    · have hb := mem_partialSumsAux_bounds hpos (List.mem_toFinset.mp hx)
      rw [Finset.mem_Icc]; omega
  refine hinj.trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ ↦ ?_))
  rw [Finset.card_powersetCard, Nat.card_Icc, show K + 1 - 1 = K by omega]

private theorem sum_choose_le_exp_mul_div_pow {m K : ℕ} (hm_pos : 1 ≤ m) (hmK : m ≤ K) :
    (∑ r ∈ Finset.range (m + 1), (K.choose r : ℝ)) ≤
      (Real.exp 1 * (K : ℝ) / (m : ℝ)) ^ m := by
  have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hK_real : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hm_pos.trans hmK
  let t : ℝ := (m : ℝ) / (K : ℝ)
  have ht_pos : 0 < t := div_pos hm_real hK_real
  have ht_le1 : t ≤ 1 := (div_le_one hK_real).mpr (by exact_mod_cast hmK)
  have hmul : t ^ m * (∑ r ∈ Finset.range (m + 1), (K.choose r : ℝ)) ≤ (Real.exp 1) ^ m := by
    have h1 : t ^ m * (∑ r ∈ Finset.range (m + 1), (K.choose r : ℝ)) ≤
        ∑ r ∈ Finset.range (m + 1), t ^ r * (K.choose r : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one ht_pos.le ht_le1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
        (Nat.cast_nonneg _)
    have h2 : ∑ r ∈ Finset.range (m + 1), t ^ r * (K.choose r : ℝ) ≤
        ∑ r ∈ Finset.range (K + 1), t ^ r * (K.choose r : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hmK 1))
        fun r _ _ ↦ mul_nonneg (pow_nonneg ht_pos.le r) (Nat.cast_nonneg _)
    have h3 : (∑ r ∈ Finset.range (K + 1), t ^ r * (K.choose r : ℝ)) = (t + 1) ^ K := by
      rw [add_pow]; exact Finset.sum_congr rfl fun r _ ↦ by rw [one_pow, mul_one]
    have h4 : (t + 1) ^ K ≤ (Real.exp 1) ^ m := by
      refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp t) K).trans_eq ?_
      rw [← Real.exp_nat_mul t K]; dsimp [t]
      rw [mul_div_cancel₀ _ hK_real.ne', ← Real.exp_nat_mul, mul_one]
    linarith
  refine ((le_div_iff₀' (pow_pos ht_pos m)).mpr hmul).trans_eq ?_
  rw [← div_pow]; dsimp [t]; rw [div_div_eq_mul_div]

private theorem mul_one_sub_log_mono {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    u * (1 - Real.log u) ≤ v * (1 - Real.log v) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hlog := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [Real.log_div hv.ne' hu.ne'] at hlog
  have h := mul_le_mul_of_nonneg_left hlog hu.le
  have hrw : u * (v / u - 1) = v - u := by field_simp [hu.ne']
  nlinarith [Real.log_nonpos hv.le hv1]

/-- Explicit constant $C_{\mathrm{word}}(b, C_1, \rho_0) = b^{\omega_{C_1}(\rho_0)}$ in the
positive-word cardinality upper bound. -/
noncomputable def wordCountConst (b : ℕ) (C₁ ρ₀ : ℝ) : ℝ := (b : ℝ) ^ (wordEntropyExp b C₁ ρ₀)

/-- Definitional unfolding of `wordCountConst`. -/
theorem wordCountConst_def (b : ℕ) (C₁ ρ₀ : ℝ) :
    wordCountConst b C₁ ρ₀ = (b : ℝ) ^ (wordEntropyExp b C₁ ρ₀) := by rfl

private theorem wordEntropyExp_pos {b : ℕ} (hb : 2 ≤ b) {C₁ ρ₀ : ℝ} (hC₁ : 0 < C₁)
    (hρ_pos : 0 < ρ₀) (hρ_le : ρ₀ ≤ min (1 / 2 : ℝ) (C₁ / 2)) :
    0 < wordEntropyExp b C₁ ρ₀ := by
  rw [wordEntropyExp_def]
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hρ_half : ρ₀ ≤ 1 / 2 := hρ_le.trans (min_le_left _ _)
  have hexp_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  exact mul_pos (div_pos hρ_pos (Real.log_pos hb_gt1))
    (Real.log_pos ((one_lt_div hρ_pos).mpr (by nlinarith)))

/-- `wordCountConst b C₁ ρ₀` is at least $1$ on the admissible parameter range. -/
theorem one_le_wordCountConst {b : ℕ} (hb : 2 ≤ b) {C₁ ρ₀ : ℝ} (hC₁ : 0 < C₁)
    (hρ_pos : 0 < ρ₀) (hρ_le : ρ₀ ≤ min (1 / 2 : ℝ) (C₁ / 2)) :
    1 ≤ wordCountConst b C₁ ρ₀ := by
  rw [wordCountConst_def]; exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ b))
    (wordEntropyExp_pos hb hC₁ hρ_pos hρ_le).le

/-- Subpower entropy bound on the number of positive gap words of length $m \le \rho_0 L$ and span
at most $C_1 L$: cardinality is at most $C_{\mathrm{word}} N^{\omega_{C_1}(\rho_0)}$. -/
theorem card_positiveWords_le {b : ℕ} (hb : 2 ≤ b) {C₁ ρ₀ : ℝ} (hC₁ : 0 < C₁)
    (hρ_pos : 0 < ρ₀) (hρ_le : ρ₀ ≤ min (1 / 2 : ℝ) (C₁ / 2)) {N m : ℕ} (hN : 2 ≤ N)
    (hm : (m : ℝ) ≤ ρ₀ * (logScale b N : ℝ)) :
    ((positiveWords m (C₁ * (logScale b N : ℝ))).card : ℝ) ≤
      wordCountConst b C₁ ρ₀ * (N : ℝ) ^ (wordEntropyExp b C₁ ρ₀) := by
  set L := logScale b N
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast one_le_logScale_of_le hb hN
  have hS_nonneg : 0 ≤ C₁ * (L : ℝ) := mul_nonneg hC₁.le hL_pos.le
  have hcard_choose : ((positiveWords m (C₁ * (L : ℝ))).card : ℝ) ≤
      ∑ r ∈ Finset.range (m + 1), ((Nat.floor (C₁ * (L : ℝ))).choose r : ℝ) :=
    by exact_mod_cast card_positiveWords_le_sum_choose m hS_nonneg
  have hω_pos := wordEntropyExp_pos hb hC₁ hρ_pos hρ_le
  have hCw_ge1 := one_le_wordCountConst hb hC₁ hρ_pos hρ_le
  by_cases hm0 : m = 0
  · subst hm0
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
      Nat.cast_one] at hcard_choose
    nlinarith [Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N) : (1 : ℝ) ≤ (N : ℝ))
      hω_pos.le]
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
  have hρ_C₁ : ρ₀ ≤ C₁ / 2 := hρ_le.trans (min_le_right _ _)
  set K := Nat.floor (C₁ * (L : ℝ))
  have hmK : m ≤ K := Nat.le_floor (hm.trans (by nlinarith))
  have hK_le : (K : ℝ) ≤ (C₁ + 1) * (L : ℝ) := (Nat.floor_le hS_nonneg).trans (by nlinarith)
  have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  let x : ℝ := (m : ℝ) / (L : ℝ)
  have hx_pos : 0 < x := div_pos hm_real hL_pos
  have hx_le_ρ : x ≤ ρ₀ := (div_le_iff₀ hL_pos).mpr hm
  have hstep1 : ((positiveWords m (C₁ * (L : ℝ))).card : ℝ) ≤
      Real.exp ((L : ℝ) * (x * Real.log (Real.exp 1 * (C₁ + 1) / x))) := by
    refine hcard_choose.trans ((sum_choose_le_exp_mul_div_pow hm_pos hmK).trans ?_)
    have h1 : Real.exp 1 * (K : ℝ) / (m : ℝ) ≤ Real.exp 1 * (C₁ + 1) / x := by
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hK_le (Real.exp_pos 1).le) hm_real.le).trans_eq ?_
      dsimp [x]; field_simp [hL_pos.ne', hm_real.ne']
    refine (pow_le_pow_left₀ (by positivity) h1 m).trans_eq ?_
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
    congr 1; dsimp [x]; field_simp [hL_pos.ne']
  have hmono_x : x * Real.log (Real.exp 1 * (C₁ + 1) / x) ≤
      ρ₀ * Real.log (Real.exp 1 * (C₁ + 1) / ρ₀) := by
    have hC1_pos : 0 < C₁ + 1 := by linarith
    have hv1 : ρ₀ / (C₁ + 1) ≤ 1 :=
      (div_le_one hC1_pos).mpr (by linarith [hρ_le.trans (min_le_left _ _)])
    have hbase := mul_le_mul_of_nonneg_left
      (mul_one_sub_log_mono (div_pos hx_pos hC1_pos)
        (div_le_div_of_nonneg_right hx_le_ρ hC1_pos.le) hv1) hC1_pos.le
    have hrew : ∀ z : ℝ, 0 < z →
        (C₁ + 1) * ((z / (C₁ + 1)) * (1 - Real.log (z / (C₁ + 1)))) =
          z * Real.log (Real.exp 1 * (C₁ + 1) / z) := fun z hz ↦ by
      have h1 : (C₁ + 1) * ((z / (C₁ + 1)) * (1 - Real.log (z / (C₁ + 1)))) =
          z * (1 - Real.log (z / (C₁ + 1))) := by field_simp [hC1_pos.ne']
      rw [h1, Real.log_div hz.ne' hC1_pos.ne',
        Real.log_div (mul_pos (Real.exp_pos 1) hC1_pos).ne' hz.ne',
        Real.log_mul (Real.exp_pos 1).ne' hC1_pos.ne', Real.log_exp]; ring
    rwa [hrew x hx_pos, hrew ρ₀ hρ_pos] at hbase
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
  have hL_upper : (L : ℝ) ≤ Real.log (N : ℝ) / Real.log (b : ℝ) + 1 := by
    have hceil : (logScale b N : ℝ) < Real.logb (b : ℝ) (N : ℝ) + 1 := by
      rw [logScale_def]
      exact Nat.ceil_lt_add_one (Real.logb_nonneg hb_gt1 (by exact_mod_cast (by omega : 1 ≤ N)))
    rw [Real.logb] at hceil; exact hceil.le
  have hρ_eq : ρ₀ * Real.log (Real.exp 1 * (C₁ + 1) / ρ₀) =
      Real.log (b : ℝ) * wordEntropyExp b C₁ ρ₀ := by
    rw [wordEntropyExp_def]; field_simp [hlogb_pos.ne']
  have hexp_le : (L : ℝ) * (x * Real.log (Real.exp 1 * (C₁ + 1) / x)) ≤
      Real.log (b : ℝ) * wordEntropyExp b C₁ ρ₀ +
        Real.log (N : ℝ) * wordEntropyExp b C₁ ρ₀ := by
    refine (mul_le_mul_of_nonneg_left (hmono_x.trans_eq hρ_eq) hL_pos.le).trans ?_
    refine (mul_le_mul_of_nonneg_right hL_upper (mul_pos hlogb_pos hω_pos).le).trans_eq ?_
    field_simp [hlogb_pos.ne']; ring
  refine hstep1.trans ((Real.exp_le_exp.mpr hexp_le).trans_eq ?_)
  rw [Real.exp_add, wordCountConst_def, Real.rpow_def_of_pos (by linarith),
    Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < N))]

/-- Asymptotic $N^{\omega_{C_1}(\rho_0) + \varepsilon}$ form of `card_positiveWords_le` for every
$\varepsilon > 0$. -/
theorem card_positiveWords_le_rpow_add {b : ℕ} (hb : 2 ≤ b) {C₁ ρ₀ ε : ℝ} (hC₁ : 0 < C₁)
    (hρ_pos : 0 < ρ₀) (hρ_le : ρ₀ ≤ min (1 / 2 : ℝ) (C₁ / 2)) (hε : 0 < ε) :
    ∃ N_ε : ℕ, ∀ N ≥ N_ε, ∀ m : ℕ, (m : ℝ) ≤ ρ₀ * (logScale b N : ℝ) →
      ((positiveWords m (C₁ * (logScale b N : ℝ))).card : ℝ) ≤
        (N : ℝ) ^ (wordEntropyExp b C₁ ρ₀ + ε) := by
  refine ⟨max 2 (Nat.ceil ((wordCountConst b C₁ ρ₀) ^ (1 / ε)) + 1), fun N hN m hm ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hCw_pos : 0 < wordCountConst b C₁ ρ₀ :=
    lt_of_lt_of_le zero_lt_one (one_le_wordCountConst hb hC₁ hρ_pos hρ_le)
  have hN_ge : (wordCountConst b C₁ ρ₀) ^ (1 / ε) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr
      (Nat.le_of_lt (Nat.lt_of_add_one_le ((le_max_right _ _).trans hN))))
  have hCw_le_Nε : wordCountConst b C₁ ρ₀ ≤ (N : ℝ) ^ ε := by
    have hr := Real.rpow_le_rpow (by positivity) hN_ge hε.le
    rwa [← Real.rpow_mul hCw_pos.le, one_div_mul_cancel hε.ne', Real.rpow_one] at hr
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  refine (card_positiveWords_le hb hC₁ hρ_pos hρ_le hN2 hm).trans ?_
  refine (mul_le_mul_of_nonneg_right hCw_le_Nε (Real.rpow_nonneg hN_pos.le _)).trans_eq ?_
  rw [← Real.rpow_add hN_pos, add_comm]

/-- Right-hand limit $\omega_{C_1}(\rho) \to 0$ as $\rho \downarrow 0$ for any $C_1 \ge 0$. -/
theorem tendsto_wordEntropyExp_nhdsGT_zero (b : ℕ) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    Filter.Tendsto (wordEntropyExp b C₁) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hnum_pos : 0 < Real.exp 1 * (C₁ + 1) := mul_pos (Real.exp_pos 1) (by linarith)
  have hid : Filter.Tendsto (fun ρ : ℝ ↦ ρ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have hlog_mul : Filter.Tendsto (fun ρ : ℝ ↦ Real.log ρ * ρ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  let f : ℝ → ℝ := fun ρ ↦
    (Real.log (Real.exp 1 * (C₁ + 1)) / Real.log (b : ℝ)) * ρ -
      (1 / Real.log (b : ℝ)) * (Real.log ρ * ρ)
  have hf_tend : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [f] using (hid.const_mul (Real.log (Real.exp 1 * (C₁ + 1)) / Real.log (b : ℝ))).sub
      (hlog_mul.const_mul (1 / Real.log (b : ℝ)))
  refine hf_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  rw [Set.mem_Ioi] at hρ; dsimp [f]
  rw [wordEntropyExp_def, Real.log_div hnum_pos.ne' hρ.ne']; ring

end Papers.arxiv_2606_24972
