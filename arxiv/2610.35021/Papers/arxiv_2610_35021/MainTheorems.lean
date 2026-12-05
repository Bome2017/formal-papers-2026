module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Dilcher, Christophe Vignat, "Multiple
   harmonic star sums involving central binomial coefficients as weights", arXiv:2610.35021
   (v1), https://arxiv.org/abs/2610.35021. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_35021.CombinatorialIdentities
public import Papers.arxiv_2610_35021.Defs
public import Papers.arxiv_2610_35021.Theorem4AndArcsin

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Weighted Multiple Star Sum Theorems (`arXiv:2610.35021v1`)

Formalizes equations `\eqref{2.2}` and `\eqref{2.3}` (Section 2) together with the two main
results, Theorems 1.1 and 1.2 (Sections 1 and 3), of Karl Dilcher and Christophe Vignat,
*Multiple harmonic star sums involving central binomial coefficients as weights*
(`arXiv:2610.35021v1`, `harmonic4.tex`), completely under standard
Lean axioms:

1. **Infinite series evaluations**:
   $$\sum_{k=1}^\infty \frac{4^k}{\binom{2k}{k} k(2k + 2n)} =
     \frac{\binom{2n}{n}}{4^{n+1}} \left(\pi^2 + 2 \sum_{k=1}^n \frac{4^k}{\binom{2k}{k} k^2}
     \right)$$
   proved by induction on $n$ via Gosper telescoping from the $n = 0$ Maclaurin specialization of
   $(\arcsin x)^2$, together with its finite-sum parity decomposition.
2. **Weighted multiple harmonic star sum** (`theorem_1_1_weighted`, `theorem_1_1`):
   $$\sum_{1 \le k_1 \le \cdots \le k_r \le n} \frac{4^{k_1}}{\binom{2k_1}{k_1}} \cdot
     \frac{1}{k_1^2 \cdots k_r^2} = \frac{4}{\binom{2n}{n}}
     \sum_{k=0}^{\lfloor (n-1)/2 \rfloor} \frac{\binom{2n}{n - 2k - 1}}{(2k + 1)^{2r}}.$$
3. **Weighted multiple $t$-harmonic star sum** (`theorem_1_2_weighted`, `theorem_1_2`):
   $$\sum_{1 \le k_1 \le \cdots \le k_r \le n} \frac{\binom{2k_1}{k_1} k_1}{4^{k_1}} \cdot
     \frac{1}{(2k_1 - 1)^2 \cdots (2k_r - 1)^2} = \frac{\binom{2n}{n} n}{4^{2n-1}}
     \sum_{k=1}^n \frac{\binom{2n-1}{n-k}}{(2k - 1)^{2r}}.$$
4. **Concrete evaluations** at $n = 2, r = 2$ (`theorem_1_1_n2_r2`, `theorem_1_2_n2_r2`).

## Main declarations

- `Papers.arxiv_2610_35021.eq_2_2`, `Papers.arxiv_2610_35021.eq_2_3`,
  `Papers.arxiv_2610_35021.eq_2_3_combined`: infinite series evaluations with central binomial
  denominators and the combined odd-index parity sum.
- `Papers.arxiv_2610_35021.theorem_1_1_weighted`, `Papers.arxiv_2610_35021.theorem_1_1`,
  `Papers.arxiv_2610_35021.eq_3_1`: weighted multiple harmonic star sum identity in recursive
  and monotone-tuple forms, plus its Section 3 double-sum exchange.
- `Papers.arxiv_2610_35021.theorem_1_2_weighted`, `Papers.arxiv_2610_35021.theorem_1_2`,
  `Papers.arxiv_2610_35021.eq_3_2`: weighted multiple $t$-harmonic star sum identity in
  recursive and monotone-tuple forms, plus its Section 3 double-sum exchange.
- `Papers.arxiv_2610_35021.theorem_1_1_n2_r2`, `Papers.arxiv_2610_35021.theorem_1_2_n2_r2`:
  concrete non-vacuity checks at $n = 2, r = 2$.

## Source correspondence

- Equations `\eqref{2.2}` and `\eqref{2.3}` (`harmonic4.tex:181-196`): `eq_2_2`, `eq_2_3`,
  `eq_2_3_combined`.
- Theorem 1.1, `\eqref{1.7}`, `\eqref{3.1}` (`harmonic4.tex:128-135, 291-312`):
  `theorem_1_1_weighted`, `theorem_1_1`, `eq_3_1`.
- Theorem 1.2, `\eqref{1.8}`, `\eqref{3.2}` (`harmonic4.tex:141-148, 314-335`):
  `theorem_1_2_weighted`, `theorem_1_2`, `eq_3_2`.

## Formalization notes

None in this module (the printed index typo in `\eqref{2.11}` of `harmonic4.tex` is handled in
`Papers/arxiv_2610_35021/CombinatorialIdentities.lean`).
-/

public section

namespace Papers.arxiv_2610_35021

open Filter Finset
open scoped Topology

section EvenSeriesIdentities

private noncomputable def eq22Term (n k : ℕ) : ℝ :=
  (4 : ℝ) ^ (k + 1) /
    ((Nat.centralBinom (k + 1) : ℝ) * ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1) + 2 * (n : ℝ)))

private noncomputable def gosperEven (n k : ℕ) : ℝ :=
  (2 * ((4 : ℝ) ^ (n + 1) / (Nat.centralBinom (n + 1) : ℝ)) / ((n : ℝ) + 1)) *
    (1 / Real.centralBinomHalf k) / ((k : ℝ) + (n : ℝ) + 1)

private lemma gosperEven_zero (n : ℕ) :
    gosperEven n 0 =
      2 * (4 : ℝ) ^ (n + 1) / ((Nat.centralBinom (n + 1) : ℝ) * ((n : ℝ) + 1) ^ 2) := by
  have hcb : (Nat.centralBinom (n + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (n + 1)).ne'
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  dsimp only [gosperEven]
  rw [Real.centralBinomHalf_zero]
  field_simp
  ring

private lemma gosperEven_sub_succ (n m : ℕ) :
    gosperEven n m - gosperEven n (m + 1) =
      4 * ((4 : ℝ) ^ (n + 1) / (Nat.centralBinom (n + 1) : ℝ)) * eq22Term (n + 1) m -
        4 * ((4 : ℝ) ^ n / (Nat.centralBinom n : ℝ)) * eq22Term n m := by
  have hcb_m : 2 * ((m : ℝ) + 1) * Real.centralBinomHalf (m + 1) =
      (2 * (m : ℝ) + 1) * Real.centralBinomHalf m := by
    simpa [Nat.cast_add, Nat.cast_one] using Real.two_mul_succ_mul_centralBinomHalf_succ m
  have hcb_m1 : Real.centralBinomHalf (m + 1) =
      (Nat.centralBinom (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1) :=
    Real.centralBinomHalf_def (m + 1)
  have hcb_n : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
    have hnat := congrArg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ n)
    push_cast at hnat ⊢
    linarith
  have hm_half_pos : Real.centralBinomHalf m ≠ 0 := (Real.centralBinomHalf_pos m).ne'
  have hm1_half_pos : Real.centralBinomHalf (m + 1) ≠ 0 := (Real.centralBinomHalf_pos (m + 1)).ne'
  have hcb_m_eq : Real.centralBinomHalf m =
      2 * ((m : ℝ) + 1) * ((Nat.centralBinom (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1)) /
        (2 * (m : ℝ) + 1) := by
    have h2m1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    rw [← hcb_m1]
    exact (eq_div_iff h2m1).mpr (by linarith [hcb_m])
  have hcb_n_eq : (Nat.centralBinom n : ℝ) =
      ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) / (2 * (2 * (n : ℝ) + 1)) := by
    have h2n1 : 2 * (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    exact (eq_div_iff h2n1).mpr (by linarith [hcb_n])
  have hcb_n1_ne : (Nat.centralBinom (n + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (n + 1)).ne'
  have hcb_m1_ne : (Nat.centralBinom (m + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (m + 1)).ne'
  have hcb_n_ne : (Nat.centralBinom n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_pos n).ne'
  have hpow_n : (4 : ℝ) ^ (n + 1) = 4 * (4 : ℝ) ^ n := by rw [pow_succ']
  dsimp only [gosperEven, eq22Term]
  rw [hcb_m_eq, hcb_m1, hcb_n_eq, hpow_n]
  push_cast
  have hd1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hd2 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hd3 : (m : ℝ) + (n : ℝ) + 1 ≠ 0 := by positivity
  have hd4 : (m : ℝ) + 1 + (n : ℝ) + 1 ≠ 0 := by positivity
  have hd5 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  have hd6 : 2 * (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hd7 : 2 * ((m : ℝ) + 1) + 2 * ((n : ℝ) + 1) ≠ 0 := by positivity
  have hd8 : 2 * ((m : ℝ) + 1) + 2 * (n : ℝ) ≠ 0 := by positivity
  have hd9 : (4 : ℝ) ^ n ≠ 0 := by positivity
  have hd10 : (4 : ℝ) ^ (m + 1) ≠ 0 := by positivity
  field_simp
  ring

private lemma tendsto_gosperEven_atTop (n : ℕ) :
    Tendsto (fun N : ℕ ↦ gosperEven n N) atTop (𝓝 0) := by
  let C : ℝ := 2 * ((4 : ℝ) ^ (n + 1) / (Nat.centralBinom (n + 1) : ℝ)) / ((n : ℝ) + 1)
  have hC : 0 ≤ C := by positivity
  have hlim : Tendsto (fun N : ℕ ↦ C * (2 / Real.sqrt N)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hdiv : Tendsto (fun N : ℕ ↦ (2 : ℝ) / Real.sqrt N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt
    simpa using tendsto_const_nhds.mul hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun N ↦ ?_) ?_
  · dsimp only [gosperEven]
    have hcb : 0 ≤ Real.centralBinomHalf N := (Real.centralBinomHalf_pos N).le
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hinv_cb : 1 / Real.centralBinomHalf N ≤ 2 * Real.sqrt N := by
      rw [one_div_le (Real.centralBinomHalf_pos N) (by positivity)]
      exact Real.inv_two_mul_sqrt_le_centralBinomHalf hN
    have hinv_den : (1 : ℝ) / ((N : ℝ) + (n : ℝ) + 1) ≤ 1 / (N : ℝ) :=
      one_div_le_one_div_of_le hN_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hprod : (1 / Real.centralBinomHalf N) / ((N : ℝ) + (n : ℝ) + 1) ≤ 2 / Real.sqrt N := by
      rw [div_eq_mul_one_div]
      have hmul : (1 / Real.centralBinomHalf N) * (1 / ((N : ℝ) + (n : ℝ) + 1)) ≤
          (2 * Real.sqrt N) * (1 / (N : ℝ)) :=
        mul_le_mul hinv_cb hinv_den (by positivity) (by positivity)
      refine hmul.trans_eq ?_
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
      field_simp
      linarith [hsq]
    simpa [gosperEven, C, mul_div_assoc] using mul_le_mul_of_nonneg_left hprod hC

/-- Infinite series evaluation for reciprocals of central binomial coefficients against
`2 * (k + 1) + 2 * n`. -/
theorem eq_2_2 (n : ℕ) :
    HasSum
      (fun k : ℕ ↦ (4 : ℝ) ^ (k + 1) /
        ((Nat.centralBinom (k + 1) : ℝ) * ((k : ℝ) + 1) *
          (2 * ((k : ℝ) + 1) + 2 * (n : ℝ))))
      ((Nat.centralBinom n : ℝ) / (4 : ℝ) ^ (n + 1) *
        (Real.pi ^ 2 +
          2 * ∑ k ∈ Finset.Icc 1 n, (4 : ℝ) ^ k / ((Nat.centralBinom k : ℝ) * (k : ℝ) ^ 2))) := by
  change HasSum (eq22Term n) _
  induction n with
  | zero =>
    have h0 := (hasSum_four_pow_div_centralBinom_mul_sq).div_const 2
    have hrhs : (Nat.centralBinom 0 : ℝ) / (4 : ℝ) ^ (0 + 1) *
        (Real.pi ^ 2 + 2 * ∑ k ∈ Finset.Icc 1 0,
          (4 : ℝ) ^ k / ((Nat.centralBinom k : ℝ) * (k : ℝ) ^ 2)) =
        Real.pi ^ 2 / 2 / 2 := by
      simp [Nat.centralBinom_zero]
      ring
    rw [hrhs]
    refine h0.congr_fun fun k ↦ ?_
    dsimp only [eq22Term]
    have hcb : (Nat.centralBinom (k + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (k + 1)).ne'
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  | succ n ih =>
    let d : ℕ → ℝ := fun m ↦ (4 : ℝ) ^ m / (Nat.centralBinom m : ℝ)
    let g : ℕ → ℝ := fun k ↦ 4 * d (n + 1) * eq22Term (n + 1) k - 4 * d n * eq22Term n k
    have h_summ_succ : Summable (eq22Term (n + 1)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ by dsimp [eq22Term]; positivity)
        (fun k ↦ ?_) ih.summable
      dsimp only [eq22Term]
      have hcb : (Nat.centralBinom (k + 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (k + 1)).ne'
      have hpos : 0 < (Nat.centralBinom (k + 1) : ℝ) * ((k : ℝ) + 1) *
          (2 * ((k : ℝ) + 1) + 2 * (n : ℝ)) := by positivity
      have hle : (Nat.centralBinom (k + 1) : ℝ) * ((k : ℝ) + 1) *
          (2 * ((k : ℝ) + 1) + 2 * (n : ℝ)) ≤
          (Nat.centralBinom (k + 1) : ℝ) * ((k : ℝ) + 1) *
            (2 * ((k : ℝ) + 1) + 2 * ((n + 1 : ℕ) : ℝ)) := by
        push_cast
        have hnonneg : 0 ≤ (Nat.centralBinom (k + 1) : ℝ) * ((k : ℝ) + 1) := by positivity
        nlinarith
      exact div_le_div_of_nonneg_left (by positivity) hpos hle
    have hg_summ : Summable g := (h_summ_succ.mul_left _).sub (ih.summable.mul_left _)
    have hg_tendsto : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, g k) atTop
        (𝓝 (gosperEven n 0)) := by
      have hpart : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, g k) =
          fun N : ℕ ↦ gosperEven n 0 - gosperEven n N := by
        ext N
        have hcongr : ∑ k ∈ Finset.range N, g k =
            ∑ k ∈ Finset.range N, (gosperEven n k - gosperEven n (k + 1)) :=
          Finset.sum_congr rfl fun k _ ↦ (gosperEven_sub_succ n k).symm
        rw [hcongr, Finset.sum_range_sub']
      rw [hpart]
      simpa using tendsto_const_nhds.sub (tendsto_gosperEven_atTop n)
    have hg_sum_eq : ∑' k, g k = gosperEven n 0 :=
      tendsto_nhds_unique hg_summ.hasSum.tendsto_sum_nat hg_tendsto
    have hg_hasSum : HasSum g (gosperEven n 0) := hg_sum_eq ▸ hg_summ.hasSum
    have hadd : HasSum (fun k ↦ 4 * d (n + 1) * eq22Term (n + 1) k)
        (gosperEven n 0 +
          4 * d n * ((Nat.centralBinom n : ℝ) / (4 : ℝ) ^ (n + 1) *
            (Real.pi ^ 2 +
              2 * ∑ k ∈ Finset.Icc 1 n,
                (4 : ℝ) ^ k / ((Nat.centralBinom k : ℝ) * (k : ℝ) ^ 2)))) := by
      simpa [g, sub_add_cancel] using hg_hasSum.add (ih.mul_left (4 * d n))
    have hd_ne : 4 * d (n + 1) ≠ 0 := by
      have hcb : (Nat.centralBinom (n + 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (n + 1)).ne'
      dsimp only [d]
      positivity
    have hdiv := (hadd.div_const (4 * d (n + 1))).congr_fun fun k ↦
      (mul_div_cancel_left₀ (eq22Term (n + 1) k) hd_ne).symm
    have hsum_eq :
        (gosperEven n 0 +
          4 * d n * ((Nat.centralBinom n : ℝ) / (4 : ℝ) ^ (n + 1) *
            (Real.pi ^ 2 +
              2 * ∑ k ∈ Finset.Icc 1 n,
                (4 : ℝ) ^ k / ((Nat.centralBinom k : ℝ) * (k : ℝ) ^ 2)))) /
          (4 * d (n + 1)) =
        (Nat.centralBinom (n + 1) : ℝ) / (4 : ℝ) ^ (n + 1 + 1) *
          (Real.pi ^ 2 +
            2 * ∑ k ∈ Finset.Icc 1 (n + 1),
              (4 : ℝ) ^ k / ((Nat.centralBinom k : ℝ) * (k : ℝ) ^ 2)) := by
      rw [gosperEven_zero, Finset.sum_Icc_succ_top (by omega)]
      have hcb_n : (Nat.centralBinom n : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.centralBinom_pos n).ne'
      have hcb_n1 : (Nat.centralBinom (n + 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (n + 1)).ne'
      have hpow1 : (4 : ℝ) ^ (n + 1) = 4 * (4 : ℝ) ^ n := by rw [pow_succ']
      have hpow2 : (4 : ℝ) ^ (n + 1 + 1) = 4 * (4 : ℝ) ^ (n + 1) := by rw [pow_succ']
      dsimp only [d]
      rw [hpow2, hpow1]
      push_cast
      have h4n : (4 : ℝ) ^ n ≠ 0 := by positivity
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rwa [hsum_eq] at hdiv

/-- Parity-combination identity (`harmonic4.tex:192-196`) collapsing the last two terms of
`\eqref{2.3}` into the odd-index binomial sum for `1 ≤ n`. -/
theorem eq_2_3_combined {n : ℕ} (hn : 1 ≤ n) :
    (1 / (4 : ℝ) ^ n) *
        ∑ k ∈ Finset.Icc 1 n, ((2 * n).choose (n - k) : ℝ) / (k : ℝ) ^ 2 -
      (1 / (4 : ℝ) ^ n) *
        ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k * ((2 * n).choose (n - k) : ℝ) / (k : ℝ) ^ 2 =
      (2 : ℝ) / (4 : ℝ) ^ n *
        ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
          ((2 * n).choose (n - 2 * k - 1) : ℝ) / (2 * (k : ℝ) + 1) ^ 2 := by
  have hdiff :
      ∑ k ∈ Finset.Icc 1 n, ((2 * n).choose (n - k) : ℝ) / (k : ℝ) ^ 2 -
        ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k * ((2 * n).choose (n - k) : ℝ) / (k : ℝ) ^ 2 =
        2 * ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
          ((2 * n).choose (n - 2 * k - 1) : ℝ) / (2 * (k : ℝ) + 1) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    have hite :
        ∑ k ∈ Finset.Icc 1 n,
            (((2 * n).choose (n - k) : ℝ) / (k : ℝ) ^ 2 -
              (-1 : ℝ) ^ k * ((2 * n).choose (n - k) : ℝ) / (k : ℝ) ^ 2) =
          ∑ k ∈ Finset.Icc 1 n,
            if k % 2 = 1 then 2 * (((2 * n).choose (n - k) : ℝ) / (k : ℝ) ^ 2) else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
        rw [hm, pow_add, pow_mul]
        norm_num
        ring
      · obtain ⟨m, hm⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
        rw [hm, pow_mul]
        norm_num
    rw [hite, ← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_nbij' (fun k ↦ (k - 1) / 2) (fun m ↦ 2 * m + 1)
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk
        rw [Finset.mem_range]
        omega)
      (fun m hm ↦ by
        rw [Finset.mem_range] at hm
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega)
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk
        omega)
      (fun m _ ↦ by omega)
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk
        have hsub : n - 2 * ((k - 1) / 2) - 1 = n - k := by omega
        have hadd : 2 * (((k - 1) / 2 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          have hk_eq : 2 * ((k - 1) / 2) + 1 = k := by omega
          exact_mod_cast hk_eq
        rw [hsub, hadd])
  rw [← mul_sub, hdiff]
  ring

/-- Alternative parity-split evaluation of the same infinite series for `1 ≤ n`. -/
theorem eq_2_3 {n : ℕ} (hn : 1 ≤ n) :
    HasSum
      (fun k : ℕ ↦ (4 : ℝ) ^ (k + 1) /
        ((Nat.centralBinom (k + 1) : ℝ) * ((k : ℝ) + 1) *
          (2 * ((k : ℝ) + 1) + 2 * (n : ℝ))))
      ((Nat.centralBinom n : ℝ) / (2 : ℝ) ^ (2 * n + 1) * (Real.pi ^ 2 / 2) +
        (1 / (4 : ℝ) ^ n) *
          ∑ k ∈ Finset.Icc 1 n, ((2 * n).choose (n - k) : ℝ) / (k : ℝ) ^ 2 -
        (1 / (4 : ℝ) ^ n) *
          ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k * ((2 * n).choose (n - k) : ℝ) / (k : ℝ) ^ 2) := by
  have h22 := eq_2_2 n
  have h21 := lemma_2_1 hn
  have hrhs :
      (Nat.centralBinom n : ℝ) / (4 : ℝ) ^ (n + 1) *
          (Real.pi ^ 2 +
            2 * ∑ k ∈ Finset.Icc 1 n, (4 : ℝ) ^ k / ((Nat.centralBinom k : ℝ) * (k : ℝ) ^ 2)) =
        (Nat.centralBinom n : ℝ) / (2 : ℝ) ^ (2 * n + 1) * (Real.pi ^ 2 / 2) +
          (1 / (4 : ℝ) ^ n) *
            ∑ k ∈ Finset.Icc 1 n, ((2 * n).choose (n - k) : ℝ) / (k : ℝ) ^ 2 -
          (1 / (4 : ℝ) ^ n) *
            ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k * ((2 * n).choose (n - k) : ℝ) / (k : ℝ) ^ 2 := by
    rw [add_sub_assoc, eq_2_3_combined hn, h21]
    have hcb : (Nat.centralBinom n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralBinom_pos n).ne'
    have hpow2 : (2 : ℝ) ^ (2 * n + 1) = 2 * (4 : ℝ) ^ n := by
      rw [pow_succ', pow_mul]
      norm_num
    have hpow4 : (4 : ℝ) ^ (n + 1) = 4 * (4 : ℝ) ^ n := by rw [pow_succ']
    rw [hpow2, hpow4]
    have h4n : (4 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
    ring
  rwa [hrhs] at h22

end EvenSeriesIdentities

section MainWeightedStarTheorems

/-- Weighted multiple harmonic star sum identity in recursive `weightedStarSum` form for
`1 ≤ n` and `1 ≤ r`. -/
theorem theorem_1_1_weighted {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    weightedStarSum n r (fun k ↦ (4 : ℝ) ^ k / (Nat.centralBinom k : ℝ))
        (fun k ↦ 1 / (k : ℝ) ^ 2) =
      (4 : ℝ) / (Nat.centralBinom n : ℝ) *
        ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
          ((2 * n).choose (n - 2 * k - 1) : ℝ) / (2 * (k : ℝ) + 1) ^ (2 * r) := by
  induction r, hr using Nat.le_induction generalizing n with
  | base =>
    rw [weightedStarSum_one]
    have hlhs : ∑ k ∈ Finset.Icc 1 n,
        ((4 : ℝ) ^ k / (Nat.centralBinom k : ℝ)) * (1 / (k : ℝ) ^ 2) =
        ∑ k ∈ Finset.Icc 1 n, (4 : ℝ) ^ k / ((Nat.centralBinom k : ℝ) * (k : ℝ) ^ 2) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hlhs, lemma_2_1 hn]
  | succ r hr' ih =>
    let A : Finset ℕ := Finset.range ((n - 1) / 2 + 1)
    calc
      weightedStarSum n (r + 1) (fun k ↦ (4 : ℝ) ^ k / (Nat.centralBinom k : ℝ))
          (fun k ↦ 1 / (k : ℝ) ^ 2)
          = ∑ j ∈ Finset.Icc 1 n,
              (1 / (j : ℝ) ^ 2) *
                weightedStarSum j r (fun k ↦ (4 : ℝ) ^ k / (Nat.centralBinom k : ℝ))
                  (fun k ↦ 1 / (k : ℝ) ^ 2) :=
            weightedStarSum_succ_of_pos n hr' _ _
      _ = ∑ j ∈ Finset.Icc 1 n,
            (1 / (j : ℝ) ^ 2) * ((4 : ℝ) / (Nat.centralBinom j : ℝ) *
              ∑ k ∈ Finset.range ((j - 1) / 2 + 1),
                ((2 * j).choose (j - 2 * k - 1) : ℝ) / (2 * (k : ℝ) + 1) ^ (2 * r)) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [ih (Finset.mem_Icc.mp hj).1]
      _ = ∑ j ∈ Finset.Icc 1 n,
            ∑ k ∈ Finset.range ((j - 1) / 2 + 1),
              (4 / (2 * (k : ℝ) + 1) ^ (2 * r)) *
                (((2 * j).choose (j - (2 * k + 1)) : ℝ) /
                  ((Nat.centralBinom j : ℝ) * (j : ℝ) ^ 2)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [show j - (2 * k + 1) = j - 2 * k - 1 by omega]
            ring
      _ = ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ A,
            if 2 * k + 1 ≤ j then
              (4 / (2 * (k : ℝ) + 1) ^ (2 * r)) *
                (((2 * j).choose (j - (2 * k + 1)) : ℝ) /
                  ((Nat.centralBinom j : ℝ) * (j : ℝ) ^ 2))
            else 0 := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_Icc] at hj
            rw [← Finset.sum_filter]
            congr 1
            ext k
            simp only [A, Finset.mem_filter, Finset.mem_range]
            omega
      _ = ∑ k ∈ A, ∑ j ∈ Finset.Icc 1 n,
            if 2 * k + 1 ≤ j then
              (4 / (2 * (k : ℝ) + 1) ^ (2 * r)) *
                (((2 * j).choose (j - (2 * k + 1)) : ℝ) /
                  ((Nat.centralBinom j : ℝ) * (j : ℝ) ^ 2))
            else 0 := Finset.sum_comm
      _ = ∑ k ∈ A, (4 / (2 * (k : ℝ) + 1) ^ (2 * r)) *
            ∑ j ∈ Finset.Icc (2 * k + 1) n,
              ((2 * j).choose (j - (2 * k + 1)) : ℝ) /
                ((Nat.centralBinom j : ℝ) * (j : ℝ) ^ 2) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← Finset.sum_filter, Finset.mul_sum]
            congr 1
            ext j
            simp only [Finset.mem_filter, Finset.mem_Icc]
            omega
      _ = ∑ k ∈ A, (4 / (2 * (k : ℝ) + 1) ^ (2 * r)) *
            (((2 * n).choose (n - (2 * k + 1)) : ℝ) /
              ((Nat.centralBinom n : ℝ) * ((2 * k + 1 : ℕ) : ℝ) ^ 2)) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            simp only [A, Finset.mem_range] at hk
            rw [lemma_2_2 (by omega) (by omega)]
      _ = (4 : ℝ) / (Nat.centralBinom n : ℝ) *
            ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
              ((2 * n).choose (n - 2 * k - 1) : ℝ) / (2 * (k : ℝ) + 1) ^ (2 * (r + 1)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hcb : (Nat.centralBinom n : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.centralBinom_pos n).ne'
            have hk1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
            rw [show n - (2 * k + 1) = n - 2 * k - 1 by omega,
              show 2 * (r + 1) = 2 * r + 2 by omega, pow_add]
            push_cast
            field_simp

/-- Weighted multiple harmonic star sum identity in monotone-tuple form for `1 ≤ n` and
`1 ≤ r`. -/
theorem theorem_1_1 {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ∑ k : {k : Fin r → Fin n // Monotone k},
        ((4 : ℝ) ^ ((k.1 ⟨0, hr⟩ : ℕ) + 1) /
          (Nat.centralBinom ((k.1 ⟨0, hr⟩ : ℕ) + 1) : ℝ)) *
          ∏ i : Fin r, (1 : ℝ) / (((k.1 i : ℕ) + 1 : ℝ) ^ 2) =
      (4 : ℝ) / (Nat.centralBinom n : ℝ) *
        ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
          ((2 * n).choose (n - 2 * k - 1) : ℝ) / (2 * (k : ℝ) + 1) ^ (2 * r) := by
  have h := theorem_1_1_weighted hn hr
  rw [weightedStarSum_eq_sum_monotone n hr] at h
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- Weighted multiple $t$-harmonic star sum identity in recursive `weightedStarSum` form for all
`n : ℕ` and `1 ≤ r`. -/
theorem theorem_1_2_weighted (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    weightedStarSum n r (fun k ↦ (Nat.centralBinom k : ℝ) * (k : ℝ) / (4 : ℝ) ^ k)
        (fun k ↦ 1 / (2 * (k : ℝ) - 1) ^ 2) =
      (Nat.centralBinom n : ℝ) * (n : ℝ) / (4 : ℝ) ^ (2 * n - 1) *
        ∑ k ∈ Finset.Icc 1 n, ((2 * n - 1).choose (n - k) : ℝ) / (2 * (k : ℝ) - 1) ^ (2 * r) := by
  induction r, hr using Nat.le_induction generalizing n with
  | base =>
    rw [weightedStarSum_one]
    have hlhs : ∑ k ∈ Finset.Icc 1 n,
        ((Nat.centralBinom k : ℝ) * (k : ℝ) / (4 : ℝ) ^ k) * (1 / (2 * (k : ℝ) - 1) ^ 2) =
        ∑ k ∈ Finset.Icc 1 n,
          (Nat.centralBinom k : ℝ) * (k : ℝ) / ((4 : ℝ) ^ k * (2 * (k : ℝ) - 1) ^ 2) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
      have hk_ne : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
      have h4k_ne : (4 : ℝ) ^ k ≠ 0 := by positivity
      field_simp
    rw [hlhs, lemma_2_3 n]
  | succ r hr' ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [weightedStarSum_succ_of_pos 0 hr']
      simp
    calc
      weightedStarSum n (r + 1) (fun k ↦ (Nat.centralBinom k : ℝ) * (k : ℝ) / (4 : ℝ) ^ k)
          (fun k ↦ 1 / (2 * (k : ℝ) - 1) ^ 2)
          = ∑ j ∈ Finset.Icc 1 n,
              (1 / (2 * (j : ℝ) - 1) ^ 2) *
                weightedStarSum j r (fun k ↦ (Nat.centralBinom k : ℝ) * (k : ℝ) / (4 : ℝ) ^ k)
                  (fun k ↦ 1 / (2 * (k : ℝ) - 1) ^ 2) :=
            weightedStarSum_succ_of_pos n hr' _ _
      _ = ∑ j ∈ Finset.Icc 1 n,
            (1 / (2 * (j : ℝ) - 1) ^ 2) *
              ((Nat.centralBinom j : ℝ) * (j : ℝ) / (4 : ℝ) ^ (2 * j - 1) *
                ∑ k ∈ Finset.Icc 1 j,
                  ((2 * j - 1).choose (j - k) : ℝ) / (2 * (k : ℝ) - 1) ^ (2 * r)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [ih j]
      _ = ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 j,
            (4 / (2 * (k : ℝ) - 1) ^ (2 * r)) *
              ((Nat.centralBinom j : ℝ) * ((2 * j - 1).choose (j - k) : ℝ) * (j : ℝ) /
                ((4 : ℝ) ^ (2 * j) * (2 * (j : ℝ) - 1) ^ 2)) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_Icc] at hj
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj.1
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
            have hj_ne : 2 * (j : ℝ) - 1 ≠ 0 := by linarith
            have hk_ne : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
            have hpow : (4 : ℝ) ^ (2 * j) = 4 * (4 : ℝ) ^ (2 * j - 1) := by
              rw [← pow_succ', show (2 * j - 1) + 1 = 2 * j by omega]
            have h4j_ne : (4 : ℝ) ^ (2 * j - 1) ≠ 0 := by positivity
            rw [hpow]
            field_simp
      _ = ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc k n,
            (4 / (2 * (k : ℝ) - 1) ^ (2 * r)) *
              ((Nat.centralBinom j : ℝ) * ((2 * j - 1).choose (j - k) : ℝ) * (j : ℝ) /
                ((4 : ℝ) ^ (2 * j) * (2 * (j : ℝ) - 1) ^ 2)) := by
            simp_rw [← Finset.Ico_succ_right_eq_Icc]
            exact (Finset.sum_Ico_Ico_comm 1 (n + 1) fun k j ↦
              (4 / (2 * (k : ℝ) - 1) ^ (2 * r)) *
                ((Nat.centralBinom j : ℝ) * ((2 * j - 1).choose (j - k) : ℝ) * (j : ℝ) /
                  ((4 : ℝ) ^ (2 * j) * (2 * (j : ℝ) - 1) ^ 2))).symm
      _ = ∑ k ∈ Finset.Icc 1 n, (4 / (2 * (k : ℝ) - 1) ^ (2 * r)) *
            ∑ j ∈ Finset.Icc k n,
              (Nat.centralBinom j : ℝ) * ((2 * j - 1).choose (j - k) : ℝ) * (j : ℝ) /
                ((4 : ℝ) ^ (2 * j) * (2 * (j : ℝ) - 1) ^ 2) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
      _ = ∑ k ∈ Finset.Icc 1 n, (4 / (2 * (k : ℝ) - 1) ^ (2 * r)) *
            ((Nat.centralBinom n : ℝ) * ((2 * n - 1).choose (n - k) : ℝ) * (n : ℝ) /
              ((4 : ℝ) ^ (2 * n) * (2 * (k : ℝ) - 1) ^ 2)) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_Icc] at hk
            rw [lemma_2_4 hk.1 hk.2]
      _ = (Nat.centralBinom n : ℝ) * (n : ℝ) / (4 : ℝ) ^ (2 * n - 1) *
            ∑ k ∈ Finset.Icc 1 n,
              ((2 * n - 1).choose (n - k) : ℝ) / (2 * (k : ℝ) - 1) ^ (2 * (r + 1)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
            have hk_ne : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
            have hpow : (4 : ℝ) ^ (2 * n) = 4 * (4 : ℝ) ^ (2 * n - 1) := by
              rw [← pow_succ', show (2 * n - 1) + 1 = 2 * n by omega]
            have h4n_ne : (4 : ℝ) ^ (2 * n - 1) ≠ 0 := by positivity
            rw [hpow, show 2 * (r + 1) = 2 * r + 2 by omega, pow_add]
            field_simp

/-- Weighted multiple $t$-harmonic star sum identity in monotone-tuple form for all `n : ℕ` and
`1 ≤ r`. -/
theorem theorem_1_2 (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ∑ k : {k : Fin r → Fin n // Monotone k},
        ((Nat.centralBinom ((k.1 ⟨0, hr⟩ : ℕ) + 1) : ℝ) *
          (((k.1 ⟨0, hr⟩ : ℕ) + 1 : ℝ)) / (4 : ℝ) ^ ((k.1 ⟨0, hr⟩ : ℕ) + 1)) *
          ∏ i : Fin r, (1 : ℝ) / ((2 * (((k.1 i : ℕ) + 1 : ℝ)) - 1) ^ 2) =
      (Nat.centralBinom n : ℝ) * (n : ℝ) / (4 : ℝ) ^ (2 * n - 1) *
        ∑ k ∈ Finset.Icc 1 n, ((2 * n - 1).choose (n - k) : ℝ) / (2 * (k : ℝ) - 1) ^ (2 * r) := by
  have h := theorem_1_2_weighted n hr
  rw [weightedStarSum_eq_sum_monotone n hr] at h
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- Double-sum exchange identity `\eqref{3.1}` (`harmonic4.tex:297-302`) in the induction step of
Theorem 1.1 for `1 ≤ n` and `1 ≤ r`. -/
theorem eq_3_1 {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    weightedStarSum n (r + 1) (fun k ↦ (4 : ℝ) ^ k / (Nat.centralBinom k : ℝ))
        (fun k ↦ 1 / (k : ℝ) ^ 2) =
      ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
        (4 / (2 * (k : ℝ) + 1) ^ (2 * r)) *
          ∑ j ∈ Finset.Icc (2 * k + 1) n,
            ((2 * j).choose (j - 2 * k - 1) : ℝ) /
              ((Nat.centralBinom j : ℝ) * (j : ℝ) ^ 2) := by
  let A : Finset ℕ := Finset.range ((n - 1) / 2 + 1)
  calc
    weightedStarSum n (r + 1) (fun k ↦ (4 : ℝ) ^ k / (Nat.centralBinom k : ℝ))
        (fun k ↦ 1 / (k : ℝ) ^ 2)
        = ∑ j ∈ Finset.Icc 1 n,
            (1 / (j : ℝ) ^ 2) *
              weightedStarSum j r (fun k ↦ (4 : ℝ) ^ k / (Nat.centralBinom k : ℝ))
                (fun k ↦ 1 / (k : ℝ) ^ 2) :=
          weightedStarSum_succ_of_pos n hr _ _
    _ = ∑ j ∈ Finset.Icc 1 n,
          (1 / (j : ℝ) ^ 2) * ((4 : ℝ) / (Nat.centralBinom j : ℝ) *
            ∑ k ∈ Finset.range ((j - 1) / 2 + 1),
              ((2 * j).choose (j - 2 * k - 1) : ℝ) / (2 * (k : ℝ) + 1) ^ (2 * r)) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [theorem_1_1_weighted (Finset.mem_Icc.mp hj).1 hr]
    _ = ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ A,
          if 2 * k + 1 ≤ j then
            (4 / (2 * (k : ℝ) + 1) ^ (2 * r)) *
              (((2 * j).choose (j - 2 * k - 1) : ℝ) /
                ((Nat.centralBinom j : ℝ) * (j : ℝ) ^ 2))
          else 0 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
          have hfilt : A.filter (fun k ↦ 2 * k + 1 ≤ j) = Finset.range ((j - 1) / 2 + 1) := by
            ext k
            simp only [A, Finset.mem_filter, Finset.mem_range]
            omega
          rw [hfilt]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k ∈ A, ∑ j ∈ Finset.Icc 1 n,
          if 2 * k + 1 ≤ j then
            (4 / (2 * (k : ℝ) + 1) ^ (2 * r)) *
              (((2 * j).choose (j - 2 * k - 1) : ℝ) /
                ((Nat.centralBinom j : ℝ) * (j : ℝ) ^ 2))
          else 0 := Finset.sum_comm
    _ = ∑ k ∈ A, (4 / (2 * (k : ℝ) + 1) ^ (2 * r)) *
          ∑ j ∈ Finset.Icc (2 * k + 1) n,
            ((2 * j).choose (j - 2 * k - 1) : ℝ) /
              ((Nat.centralBinom j : ℝ) * (j : ℝ) ^ 2) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_filter, Finset.mul_sum]
          congr 1
          ext j
          simp only [Finset.mem_filter, Finset.mem_Icc]
          omega

/-- Double-sum exchange identity `\eqref{3.2}` (`harmonic4.tex:320-326`) in the induction step of
Theorem 1.2 for `n : ℕ` and `1 ≤ r`. -/
theorem eq_3_2 (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    weightedStarSum n (r + 1) (fun k ↦ (Nat.centralBinom k : ℝ) * (k : ℝ) / (4 : ℝ) ^ k)
        (fun k ↦ 1 / (2 * (k : ℝ) - 1) ^ 2) =
      ∑ k ∈ Finset.Icc 1 n,
        (1 / (2 * (k : ℝ) - 1) ^ (2 * r)) *
          ∑ j ∈ Finset.Icc k n,
            (Nat.centralBinom j : ℝ) * ((2 * j - 1).choose (j - k) : ℝ) * (j : ℝ) /
              ((4 : ℝ) ^ (2 * j - 1) * (2 * (j : ℝ) - 1) ^ 2) := by
  calc
    weightedStarSum n (r + 1) (fun k ↦ (Nat.centralBinom k : ℝ) * (k : ℝ) / (4 : ℝ) ^ k)
        (fun k ↦ 1 / (2 * (k : ℝ) - 1) ^ 2)
        = ∑ j ∈ Finset.Icc 1 n,
            (1 / (2 * (j : ℝ) - 1) ^ 2) *
              weightedStarSum j r (fun k ↦ (Nat.centralBinom k : ℝ) * (k : ℝ) / (4 : ℝ) ^ k)
                (fun k ↦ 1 / (2 * (k : ℝ) - 1) ^ 2) :=
          weightedStarSum_succ_of_pos n hr _ _
    _ = ∑ j ∈ Finset.Icc 1 n,
          (1 / (2 * (j : ℝ) - 1) ^ 2) *
            ((Nat.centralBinom j : ℝ) * (j : ℝ) / (4 : ℝ) ^ (2 * j - 1) *
              ∑ k ∈ Finset.Icc 1 j,
                ((2 * j - 1).choose (j - k) : ℝ) / (2 * (k : ℝ) - 1) ^ (2 * r)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [theorem_1_2_weighted j hr]
    _ = ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 j,
          (1 / (2 * (k : ℝ) - 1) ^ (2 * r)) *
            ((Nat.centralBinom j : ℝ) * ((2 * j - 1).choose (j - k) : ℝ) * (j : ℝ) /
              ((4 : ℝ) ^ (2 * j - 1) * (2 * (j : ℝ) - 1) ^ 2)) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hj).1
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
          have hj_ne : 2 * (j : ℝ) - 1 ≠ 0 := by linarith
          have hk_ne : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
          have h4j_ne : (4 : ℝ) ^ (2 * j - 1) ≠ 0 := by positivity
          field_simp
    _ = ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc k n,
          (1 / (2 * (k : ℝ) - 1) ^ (2 * r)) *
            ((Nat.centralBinom j : ℝ) * ((2 * j - 1).choose (j - k) : ℝ) * (j : ℝ) /
              ((4 : ℝ) ^ (2 * j - 1) * (2 * (j : ℝ) - 1) ^ 2)) := by
          simp_rw [← Finset.Ico_succ_right_eq_Icc]
          exact (Finset.sum_Ico_Ico_comm 1 (n + 1) fun k j ↦
            (1 / (2 * (k : ℝ) - 1) ^ (2 * r)) *
              ((Nat.centralBinom j : ℝ) * ((2 * j - 1).choose (j - k) : ℝ) * (j : ℝ) /
                ((4 : ℝ) ^ (2 * j - 1) * (2 * (j : ℝ) - 1) ^ 2))).symm
    _ = ∑ k ∈ Finset.Icc 1 n,
          (1 / (2 * (k : ℝ) - 1) ^ (2 * r)) *
            ∑ j ∈ Finset.Icc k n,
              (Nat.centralBinom j : ℝ) * ((2 * j - 1).choose (j - k) : ℝ) * (j : ℝ) /
                ((4 : ℝ) ^ (2 * j - 1) * (2 * (j : ℝ) - 1) ^ 2) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]

end MainWeightedStarTheorems

section ConcreteNonVacuity

private lemma centralBinom_one_val : Nat.centralBinom 1 = 2 := by
  decide

private lemma centralBinom_two_val : Nat.centralBinom 2 = 6 := by
  decide

/-- Concrete non-vacuity check of the weighted multiple harmonic star sum identity at `n = 2` and
`r = 2`, where both sides equal `8 / 3`. -/
theorem theorem_1_1_n2_r2 :
    weightedStarSum 2 2 (fun k ↦ (4 : ℝ) ^ k / (Nat.centralBinom k : ℝ))
        (fun k ↦ 1 / (k : ℝ) ^ 2) = (8 / 3 : ℝ) ∧
      (4 : ℝ) / (Nat.centralBinom 2 : ℝ) *
        ∑ k ∈ Finset.range ((2 - 1) / 2 + 1),
          ((2 * 2).choose (2 - 2 * k - 1) : ℝ) / (2 * (k : ℝ) + 1) ^ (2 * 2) = (8 / 3 : ℝ) := by
  have hIcc1 : Finset.Icc (1 : ℕ) 1 = {1} := by decide
  have hIcc2 : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  constructor
  · rw [weightedStarSum_succ_of_pos 2 (by omega), hIcc2, Finset.sum_pair (by omega)]
    rw [weightedStarSum_one, weightedStarSum_one, hIcc1, hIcc2, Finset.sum_singleton,
      Finset.sum_pair (by omega)]
    norm_num [centralBinom_one_val, centralBinom_two_val]
  · rw [centralBinom_two_val]
    norm_num [Finset.range_one]

/-- Concrete non-vacuity check of the weighted multiple $t$-harmonic star sum identity at `n = 2`
and `r = 2`, where both sides equal `61 / 108`. -/
theorem theorem_1_2_n2_r2 :
    weightedStarSum 2 2 (fun k ↦ (Nat.centralBinom k : ℝ) * (k : ℝ) / (4 : ℝ) ^ k)
        (fun k ↦ 1 / (2 * (k : ℝ) - 1) ^ 2) = (61 / 108 : ℝ) ∧
      (Nat.centralBinom 2 : ℝ) * (2 : ℝ) / (4 : ℝ) ^ (2 * 2 - 1) *
        ∑ k ∈ Finset.Icc (1 : ℕ) 2,
          ((2 * 2 - 1).choose (2 - k) : ℝ) / (2 * (k : ℝ) - 1) ^ (2 * 2) = (61 / 108 : ℝ) := by
  have hIcc1 : Finset.Icc (1 : ℕ) 1 = {1} := by decide
  have hIcc2 : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  constructor
  · rw [weightedStarSum_succ_of_pos 2 (by omega), hIcc2, Finset.sum_pair (by omega)]
    rw [weightedStarSum_one, weightedStarSum_one, hIcc1, hIcc2, Finset.sum_singleton,
      Finset.sum_pair (by omega)]
    norm_num [centralBinom_one_val, centralBinom_two_val]
  · rw [centralBinom_two_val, hIcc2, Finset.sum_pair (by omega)]
    norm_num [Nat.choose]

end ConcreteNonVacuity

end Papers.arxiv_2610_35021
