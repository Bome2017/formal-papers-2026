module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurab Bardhan, Nipen Saikia, "Relations
   for partitions with distinct even parts except the largest part which is even",
   arXiv:2602.15454, https://arxiv.org/abs/2602.15454. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15454.CubicCongruences
public import Papers.arxiv_2602_15454.HypergeometricIdentities

/-!
# Explicit Counterexamples for Source Discrepancies in `arXiv:2602.15454`

Compiling Lean 4 counterexamples on genuine carriers (`ℂ`, `ℝ`, `ℕ.Partition`, `ZMod`)
documenting the exact discrepancies between the literal statements in Bardhan--Saikia
(`arXiv:2602.15454`, `evenpart.tex`) and the repaired identities
established in this formalization.

## Main declarations

- `erratum_ie4_counterexample`: `\eqref{ie4}` (line 116) omits `(q; q)_n` in the denominator and
  sums over `n > 0` instead of `n ≥ 0` (witness: `α = β = q = 1 / 2 : ℂ`).
- `erratum_ie6_counterexample`: `\eqref{ie6}` (line 132) writes `q^{(n+1)/2}` instead of
  `q^{n(n+1)/2}` (witness: `q = 1 / 16 : ℝ`).
- `erratum_def3_def5_counterexample`: Definitions `\ref{d3}` and `\ref{d5}` (lines 184, 199)
  separating literal prose counts from `\eqref{d3e}`/`\eqref{d5e}` at `n = 6` and `n = 8`.
- `erratum_theorem4_counterexample`, `erratum_theorem3_counterexample`: Theorems `\ref{t4}`
  (line 221, at `n = 12`) and `\ref{t3}` (line 228, at `n = 10`) inheriting `\eqref{ie4}`.
- `erratum_theorem5_counterexample`: Theorem `\ref{t5}` (line 241, at `n = 3, 4`).
- `erratum_theorem7_counterexample`: Theorem `\ref{t7}` (line 253, at `n = 5`).
- `erratum_theorem8_counterexample`: Theorem `\ref{t8}` `(i)` (`n = 3 = T_2`) and `(ii)`
  (`n = 1 = T_1`, lines 263--266).
- `erratum_theorem10_counterexample`: Theorem `\ref{t10}` `(i)` and `(ii)` sharpness check at
  `n = 3 = T_2` (lines 272--274).
- `erratum_cor12_counterexample`: line 288 and Corollary `\ref{c12}` `(ii)` at `n = 0 = T_0`.
- `erratum_theorem14_counterexample`: Theorem `\ref{t14}` `(i)` at `n = 3` (line 309).
- `erratum_theorem15_counterexample`: Theorem `\ref{t15}` `(i)` at `n = 5` (line 316).
-/

@[expose] public section

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace Papers.arxiv_2602_15454

/-! ### 1. Equation `\eqref{ie4}` (Section 1, line 116) -/

/-- Counterexample to `\eqref{ie4}` at `α = β = q = 1 / 2 : ℂ`: with `‖q‖ < 1`, `β ≠ 0`, and
`1 - α q / β ≠ 0`, the sum over `n > 0` of `(α; q)_n / (β; q)_n * q^n` equals `1`, whereas the
right-hand side of `\eqref{ie4}` evaluates to `2`. -/
theorem erratum_ie4_counterexample :
    let α : ℂ := 1 / 2
    let β : ℂ := 1 / 2
    let q : ℂ := 1 / 2
    ‖q‖ < 1 ∧ β ≠ 0 ∧ 1 - α * q / β ≠ 0 ∧
      (∑' n : ℕ, if n = 0 then (0 : ℂ) else
        TauCeti.qPochhammer α q n / TauCeti.qPochhammer β q n * q ^ n) ≠
      q * TauCeti.qPochhammerInf α q /
          (β * TauCeti.qPochhammerInf β q * (1 - α * q / β)) +
        (1 - q / β) / (1 - α * q / β) := by
  dsimp only
  have hq_norm : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hqp_ne : ∀ n : ℕ, TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2 : ℂ) n ≠ 0 := by
    intro n
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro j _ hj
    have hlt : ‖(1 / 2 : ℂ) * (1 / 2 : ℂ) ^ j‖ < 1 := by
      rw [norm_mul, norm_pow]
      have h1 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      rw [h1]
      have hpow : ((1 / 2 : ℝ)) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    rw [hj, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hinf_ne : TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2 : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm hq_norm
  refine ⟨hq_norm, by norm_num, by norm_num, ?_⟩
  have hlhs : (∑' n : ℕ, if n = 0 then (0 : ℂ) else
      TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2 : ℂ) n /
        TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2 : ℂ) n * (1 / 2 : ℂ) ^ n) = 1 := by
    have hterm : (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else
        TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2 : ℂ) n /
          TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2 : ℂ) n * (1 / 2 : ℂ) ^ n) =
        fun n : ℕ ↦ if n = 0 then (0 : ℂ) else (1 / 2 : ℂ) ^ n := by
      ext n
      split_ifs with hn
      · rfl
      · rw [div_self (hqp_ne n), one_mul]
    rw [hterm]
    have hgeom : (∑' n : ℕ, (1 / 2 : ℂ) ^ n) = 2 := by
      rw [tsum_geometric_of_norm_lt_one hq_norm]
      norm_num
    have hsplit := (summable_geometric_of_norm_lt_one hq_norm).tsum_eq_add_tsum_ite 0
    rw [hgeom, pow_zero] at hsplit
    linear_combination -hsplit
  have hrhs : (1 / 2 : ℂ) * TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2 : ℂ) /
      ((1 / 2 : ℂ) * TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2 : ℂ) *
        (1 - (1 / 2 : ℂ) * (1 / 2 : ℂ) / (1 / 2 : ℂ))) +
      (1 - (1 / 2 : ℂ) / (1 / 2 : ℂ)) / (1 - (1 / 2 : ℂ) * (1 / 2 : ℂ) / (1 / 2 : ℂ)) = 2 := by
    field_simp [hinf_ne]
    norm_num
  rw [hlhs, hrhs]
  norm_num

/-! ### 2. Lebesgue Identity `\eqref{ie6}` (Section 1, line 132) -/

private lemma one_le_qPochhammer_neg_real {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (n : ℕ) :
    1 ≤ TauCeti.qPochhammer (-a) r n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [TauCeti.qPochhammer_succ]
    have h1 : 1 ≤ 1 - -a * r ^ k := by
      have : 0 ≤ a * r ^ k := by positivity
      linarith
    exact one_le_mul_of_one_le_of_one_le ih h1

/-- Counterexample to `\eqref{ie6}` at `q = 1 / 16 : ℝ`: with the misprinted exponent
`q ^ ((n + 1 : ℝ) / 2)`, the left-hand series is strictly less than `1`, whereas
`(-q^2; q^2)_∞ (-q; q)_∞ ≥ 1`. -/
theorem erratum_ie6_counterexample :
    let q : ℝ := 1 / 16
    0 < q ∧ q < 1 ∧
      (∑' n : ℕ,
        TauCeti.qPochhammer (-q) q n / TauCeti.qPochhammer q q n *
          q ^ ((n + 1 : ℝ) / 2)) <
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q) q := by
  dsimp only
  have hq_norm : ‖(1 / 16 : ℝ)‖ < 1 := by norm_num
  have hq2_norm : ‖(1 / 16 : ℝ) ^ 2‖ < 1 := by norm_num
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hqp_pos : ∀ n : ℕ, 0 < TauCeti.qPochhammer (1 / 16 : ℝ) (1 / 16 : ℝ) n := by
    intro n
    rw [TauCeti.qPochhammer_def]
    refine Finset.prod_pos fun j _ ↦ ?_
    have hj : (1 / 16 : ℝ) * (1 / 16 : ℝ) ^ j ≤ 1 / 16 :=
      mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    linarith
  have hqp_ge : ∀ n : ℕ, 1 / 2 ≤ TauCeti.qPochhammer (1 / 16 : ℝ) (1 / 16 : ℝ) n := by
    intro n
    have hprod_ge : ∀ m : ℕ,
        1 - (∑ j ∈ Finset.range m, (1 / 16 : ℝ) ^ (j + 1)) ≤
          TauCeti.qPochhammer (1 / 16 : ℝ) (1 / 16 : ℝ) m := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [TauCeti.qPochhammer_succ, Finset.sum_range_succ, ← pow_succ']
        have hf : 0 ≤ 1 - (1 / 16 : ℝ) ^ (m + 1) := by
          have : (1 / 16 : ℝ) ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith
        have hs : 0 ≤ ∑ j ∈ Finset.range m, (1 / 16 : ℝ) ^ (j + 1) :=
          Finset.sum_nonneg fun j _ ↦ by positivity
        nlinarith [show (0 : ℝ) ≤ (1 / 16 : ℝ) ^ (m + 1) by positivity]
    have hsum_le : (∑ j ∈ Finset.range n, (1 / 16 : ℝ) ^ (j + 1)) ≤ 1 / 15 := by
      simp_rw [pow_succ']
      have hgeom : (∑' j : ℕ, (1 / 16 : ℝ) * (1 / 16 : ℝ) ^ j) = 1 / 15 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      rw [← hgeom]
      exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left
        (1 / 16 : ℝ)).sum_le_tsum (Finset.range n) fun j _ ↦ by positivity
    linarith [hprod_ge n]
  have hnum_nonneg : ∀ n : ℕ, 0 ≤ TauCeti.qPochhammer (-(1 / 16 : ℝ)) (1 / 16 : ℝ) n := fun n ↦
    zero_le_one.trans (one_le_qPochhammer_neg_real (by norm_num) (by norm_num) n)
  have hnum_le : ∀ n : ℕ, TauCeti.qPochhammer (-(1 / 16 : ℝ)) (1 / 16 : ℝ) n ≤ 2 := by
    intro n
    have h1 := QCalculus.norm_qPochhammer_le_exp (-(1 / 16 : ℝ)) hq_norm n
    rw [Real.norm_of_nonneg (hnum_nonneg n), norm_neg,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)] at h1
    have hnorm : (1 / 16 : ℝ) / (1 - (1 / 16 : ℝ)) = 1 / 15 := by norm_num
    rw [hnorm] at h1
    have hexp : Real.exp (1 / 15 : ℝ) ≤ 15 / 14 := by
      have h2 := Real.add_one_le_exp (-(1 / 15 : ℝ))
      rw [Real.exp_neg] at h2
      have hpos := Real.exp_pos (1 / 15 : ℝ)
      have hmul := mul_le_mul_of_nonneg_left h2 hpos.le
      rw [mul_inv_cancel₀ hpos.ne'] at hmul
      linarith
    linarith
  have hrpow_eq : ∀ n : ℕ, (1 / 16 : ℝ) ^ ((n + 1 : ℝ) / 2) = (1 / 4 : ℝ) ^ (n + 1) := by
    intro n
    have hq4 : (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 := by norm_num
    rw [hq4, ← Real.rpow_natCast (1 / 4 : ℝ) 2, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (1 / 4 : ℝ) (n + 1)]
    congr 1
    push_cast
    ring
  have hterm_le : ∀ n : ℕ,
      TauCeti.qPochhammer (-(1 / 16 : ℝ)) (1 / 16 : ℝ) n /
          TauCeti.qPochhammer (1 / 16 : ℝ) (1 / 16 : ℝ) n *
        (1 / 16 : ℝ) ^ ((n + 1 : ℝ) / 2) ≤ 4 * (1 / 4 : ℝ) ^ (n + 1) := by
    intro n
    rw [hrpow_eq]
    have hdiv : TauCeti.qPochhammer (-(1 / 16 : ℝ)) (1 / 16 : ℝ) n /
        TauCeti.qPochhammer (1 / 16 : ℝ) (1 / 16 : ℝ) n ≤ 4 := by
      rw [div_le_iff₀ (hqp_pos n)]
      linarith [hnum_le n, hqp_ge n]
    exact mul_le_mul_of_nonneg_right hdiv (by positivity)
  have hmaj : Summable fun n : ℕ ↦ 4 * (1 / 4 : ℝ) ^ (n + 1) := by
    simp_rw [pow_succ']
    exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
      (1 / 4)).mul_left 4
  have hsumm : Summable fun n : ℕ ↦
      TauCeti.qPochhammer (-(1 / 16 : ℝ)) (1 / 16 : ℝ) n /
        TauCeti.qPochhammer (1 / 16 : ℝ) (1 / 16 : ℝ) n * (1 / 16 : ℝ) ^ ((n + 1 : ℝ) / 2) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (div_nonneg (hnum_nonneg n) (hqp_pos n).le) (by positivity))
      hterm_le hmaj
  have hsplit := hsumm.sum_add_tsum_nat_add 2
  have hmaj_split := hmaj.sum_add_tsum_nat_add 2
  have hmaj_tot : (∑' n : ℕ, 4 * (1 / 4 : ℝ) ^ (n + 1)) = 4 / 3 := by
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have htail_le :
      (∑' i : ℕ,
        TauCeti.qPochhammer (-(1 / 16 : ℝ)) (1 / 16 : ℝ) (i + 2) /
          TauCeti.qPochhammer (1 / 16 : ℝ) (1 / 16 : ℝ) (i + 2) *
          (1 / 16 : ℝ) ^ (((i + 2 : ℕ) + 1 : ℝ) / 2)) ≤
      ∑' i : ℕ, 4 * (1 / 4 : ℝ) ^ (i + 2 + 1) :=
    (hsumm.comp_injective (add_left_injective 2)).tsum_le_tsum
      (fun i ↦ hterm_le (i + 2)) (hmaj.comp_injective (add_left_injective 2))
  have h0_val : TauCeti.qPochhammer (-(1 / 16 : ℝ)) (1 / 16 : ℝ) 0 /
      TauCeti.qPochhammer (1 / 16 : ℝ) (1 / 16 : ℝ) 0 *
      (1 / 16 : ℝ) ^ (((0 : ℕ) + 1 : ℝ) / 2) = 1 / 4 := by
    rw [hrpow_eq 0, TauCeti.qPochhammer_zero, TauCeti.qPochhammer_zero]
    norm_num
  have h1_val : TauCeti.qPochhammer (-(1 / 16 : ℝ)) (1 / 16 : ℝ) 1 /
      TauCeti.qPochhammer (1 / 16 : ℝ) (1 / 16 : ℝ) 1 *
      (1 / 16 : ℝ) ^ (((1 : ℕ) + 1 : ℝ) / 2) = 17 / 240 := by
    rw [hrpow_eq 1, TauCeti.qPochhammer_one, TauCeti.qPochhammer_one]
    norm_num
  have hlhs_lt1 :
      (∑' n : ℕ,
        TauCeti.qPochhammer (-(1 / 16 : ℝ)) (1 / 16 : ℝ) n /
          TauCeti.qPochhammer (1 / 16 : ℝ) (1 / 16 : ℝ) n *
          (1 / 16 : ℝ) ^ ((n + 1 : ℝ) / 2)) < 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplit hmaj_split
    norm_num at hmaj_split
    rw [h0_val, h1_val] at hsplit
    linarith [hmaj_tot]
  have hrhs_ge1 : 1 ≤
      TauCeti.qPochhammerInf (-((1 / 16 : ℝ) ^ 2)) ((1 / 16 : ℝ) ^ 2) *
        TauCeti.qPochhammerInf (-(1 / 16 : ℝ)) (1 / 16 : ℝ) := by
    have h1 : 1 ≤ TauCeti.qPochhammerInf (-((1 / 16 : ℝ) ^ 2)) ((1 / 16 : ℝ) ^ 2) :=
      ge_of_tendsto' (TauCeti.tendsto_qPochhammer hq2_norm _) fun n ↦
        one_le_qPochhammer_neg_real (by norm_num) (by norm_num) n
    have h2 : 1 ≤ TauCeti.qPochhammerInf (-(1 / 16 : ℝ)) (1 / 16 : ℝ) :=
      ge_of_tendsto' (TauCeti.tendsto_qPochhammer hq_norm _) fun n ↦
        one_le_qPochhammer_neg_real (by norm_num) (by norm_num) n
    nlinarith
  linarith

/-! ### 3. Definitions `\ref{d3}` and `\ref{d5}` (Section 2, lines 184 and 199) -/

/-- Counterexample separating the literal prose of Definitions `\ref{d3}` (`DE_e`, at `n = 6`)
and `\ref{d5}` (`DE_{e\ge 2}`, at `n = 8`) from the generating-function-faithful counts of
`\eqref{d3e}` and `\eqref{d5e}`. -/
theorem erratum_def3_def5_counterexample :
    deECount 6 < deEUnrestrictedCount 6 ∧
      deEGeCount 2 8 < deEGeUnrestrictedCount 2 8 :=
  ⟨deECount_six_lt_deEUnrestrictedCount_six, deEGeCount_two_eight_lt_unrestricted⟩

/-! ### 4. Small Exact Values and Theorems `\ref{t4}` and `\ref{t3}` (lines 221 and 228) -/

private lemma hasSum_of_X_pow_dvd_ce {R : Type*} [CommRing R] [TopologicalSpace R]
    {f : ℕ → R⟦X⟧} (hf : ∀ n m : ℕ, n < m → (X : R⟦X⟧) ^ (n + 1) ∣ f m) :
    HasSum f (PowerSeries.mk fun n ↦ ∑ m ∈ Finset.range (n + 1), coeff n (f m)) := by
  rw [HasSum, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  refine tendsto_atTop_of_eventually_const (i₀ := Finset.range (n + 1)) fun s hs ↦ ?_
  rw [coeff_mk, map_sum, ← Finset.sum_subset hs]
  intro m _ hm
  have hlt : n < m := by
    rw [Finset.mem_range] at hm
    omega
  exact (X_pow_dvd_iff.mp (hf n m hlt)) n (Nat.lt_succ_self n)

private lemma coeff_inv_oneSubXPowOne_eq_one (d : ℕ) :
    coeff d (((oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = 1 := by
  have hm1 : (1 - (X : ℤ⟦X⟧) ^ 1) *
      (((oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = 1 := by
    have hv : ((oneSubXPowUnit ℤ 1 one_ne_zero : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) =
        1 - (X : ℤ⟦X⟧) ^ 1 := rfl
    rw [← hv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  induction d with
  | zero =>
    have hc := congrArg (coeff 0) hm1
    rw [sub_mul, one_mul, pow_one, map_sub, coeff_zero_X_mul, sub_zero, coeff_one] at hc
    exact hc
  | succ d ihd =>
    have hc := congrArg (coeff (d + 1)) hm1
    rw [sub_mul, one_mul, pow_one, map_sub, coeff_succ_X_mul, coeff_one] at hc
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hc
    linarith

private lemma deEqCount_two_le_nine (m : ℕ) (hm : m ≤ 9) :
    deEqCount 2 m =
      if m = 2 ∨ m = 6 ∨ m = 7 then 1 else if m = 8 ∨ m = 9 then 2 else 0 := by
  have h := congrArg (coeff m) (deEqSeries_eq_tsum ℤ (k := 2) (by decide))
  rw [coeff_deEqSeries] at h
  have hsum := hasSum_of_X_pow_dvd_ce
    (f := fun n : ℕ ↦ evenDistinctPoly ℤ n * oddLeSeries ℤ n * (X : ℤ⟦X⟧) ^ ((2 * n + 1) * 2))
    fun d n hn ↦ dvd_mul_of_dvd_right (pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith)) _
  rw [hsum.tsum_eq, coeff_mk] at h
  have hcut1 :
      (∑ n ∈ Finset.range (m + 1),
        coeff m (evenDistinctPoly ℤ n * oddLeSeries ℤ n * (X : ℤ⟦X⟧) ^ ((2 * n + 1) * 2))) =
      ∑ n ∈ Finset.range (max (m + 1) 2),
        coeff m (evenDistinctPoly ℤ n * oddLeSeries ℤ n * (X : ℤ⟦X⟧) ^ ((2 * n + 1) * 2)) := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun n _ hn ↦ ?_
    rw [Finset.mem_range] at hn
    rw [coeff_mul_X_pow', ite_eq_right (by omega)]
  have hcut2 :
      (∑ n ∈ Finset.range (max (m + 1) 2),
        coeff m (evenDistinctPoly ℤ n * oddLeSeries ℤ n * (X : ℤ⟦X⟧) ^ ((2 * n + 1) * 2))) =
      coeff m (evenDistinctPoly ℤ 0 * oddLeSeries ℤ 0 * (X : ℤ⟦X⟧) ^ ((2 * 0 + 1) * 2)) +
        coeff m (evenDistinctPoly ℤ 1 * oddLeSeries ℤ 1 * (X : ℤ⟦X⟧) ^ ((2 * 1 + 1) * 2)) := by
    rw [← Finset.sum_subset (s₁ := Finset.range 2) (Finset.range_mono (le_max_right _ _)),
      Finset.sum_range_succ, Finset.sum_range_one]
    intro n _ hn2
    rw [Finset.mem_range] at hn2
    rw [coeff_mul_X_pow', ite_eq_right (by nlinarith)]
  rw [hcut1, hcut2] at h
  have ht0 : coeff m (evenDistinctPoly ℤ 0 * oddLeSeries ℤ 0 *
      (X : ℤ⟦X⟧) ^ ((2 * 0 + 1) * 2)) = if m = 2 then 1 else 0 := by
    simp [evenDistinctPoly_def, oddLeSeries_def, coeff_X_pow]
  have ht1 : coeff m (evenDistinctPoly ℤ 1 * oddLeSeries ℤ 1 *
      (X : ℤ⟦X⟧) ^ ((2 * 1 + 1) * 2)) =
      if m = 6 ∨ m = 7 then 1 else if m = 8 ∨ m = 9 then 2 else 0 := by
    rw [show (2 * 1 + 1) * 2 = 6 by rfl, coeff_mul_X_pow']
    by_cases h6 : 6 ≤ m
    · rw [ite_eq_left h6]
      have he1 : evenDistinctPoly ℤ 1 = 1 + (X : ℤ⟦X⟧) ^ 2 := by
        simp [evenDistinctPoly_def, Finset.range_one]
      have ho1 : oddLeSeries ℤ 1 =
          (((oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
        simp [oddLeSeries_def, Finset.range_one]
      rw [he1, ho1, add_mul, one_mul, map_add, coeff_inv_oneSubXPowOne_eq_one]
      have hc2 : coeff (m - 6) ((X : ℤ⟦X⟧) ^ 2 *
          (((oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) =
          if 2 ≤ m - 6 then 1 else 0 := by
        rw [coeff_X_pow_mul']
        split_ifs
        · exact coeff_inv_oneSubXPowOne_eq_one _
        · rfl
      rw [hc2]
      interval_cases m <;> decide
    · rw [ite_eq_right h6]
      interval_cases m <;> decide
  rw [ht0, ht1] at h
  exact Nat.cast_injective (R := ℤ) (by
    rw [h]
    interval_cases m <;> decide)

private lemma deGeCount_three_le_nine (m : ℕ) (hm : m ≤ 9) :
    deGeCount 3 m =
      if m < 3 then 0 else if m < 9 then 1 else 2 := by
  have h := congrArg (coeff m) (deGeSeries_eq_tsum ℤ (k := 3) (by decide))
  rw [coeff_deGeSeries] at h
  have hsum := hasSum_of_X_pow_dvd_ce
    (f := fun n : ℕ ↦
      evenDistinctPoly ℤ n * oddLeSeries ℤ (n + 1) * (X : ℤ⟦X⟧) ^ ((2 * n + 1) * 3))
    fun d n hn ↦ dvd_mul_of_dvd_right (pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith)) _
  rw [hsum.tsum_eq, coeff_mk] at h
  have hcut1 :
      (∑ n ∈ Finset.range (m + 1),
        coeff m (evenDistinctPoly ℤ n * oddLeSeries ℤ (n + 1) *
          (X : ℤ⟦X⟧) ^ ((2 * n + 1) * 3))) =
      ∑ n ∈ Finset.range (max (m + 1) 2),
        coeff m (evenDistinctPoly ℤ n * oddLeSeries ℤ (n + 1) *
          (X : ℤ⟦X⟧) ^ ((2 * n + 1) * 3)) := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun n _ hn ↦ ?_
    rw [Finset.mem_range] at hn
    rw [coeff_mul_X_pow', ite_eq_right (by omega)]
  have hcut2 :
      (∑ n ∈ Finset.range (max (m + 1) 2),
        coeff m (evenDistinctPoly ℤ n * oddLeSeries ℤ (n + 1) *
          (X : ℤ⟦X⟧) ^ ((2 * n + 1) * 3))) =
      coeff m (evenDistinctPoly ℤ 0 * oddLeSeries ℤ 1 * (X : ℤ⟦X⟧) ^ ((2 * 0 + 1) * 3)) +
        coeff m (evenDistinctPoly ℤ 1 * oddLeSeries ℤ 2 * (X : ℤ⟦X⟧) ^ ((2 * 1 + 1) * 3)) := by
    rw [← Finset.sum_subset (s₁ := Finset.range 2) (Finset.range_mono (le_max_right _ _)),
      Finset.sum_range_succ, Finset.sum_range_one]
    intro n _ hn2
    rw [Finset.mem_range] at hn2
    rw [coeff_mul_X_pow', ite_eq_right (by nlinarith)]
  rw [hcut1, hcut2] at h
  have ho1 : oddLeSeries ℤ 1 =
      (((oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
    simp [oddLeSeries_def, Finset.range_one]
  have ht0 : coeff m (evenDistinctPoly ℤ 0 * oddLeSeries ℤ 1 *
      (X : ℤ⟦X⟧) ^ ((2 * 0 + 1) * 3)) = if 3 ≤ m then 1 else 0 := by
    rw [show (2 * 0 + 1) * 3 = 3 by rfl, coeff_mul_X_pow']
    split_ifs with h3
    · rw [evenDistinctPoly_def, Finset.range_zero, Finset.prod_empty, one_mul, ho1,
        coeff_inv_oneSubXPowOne_eq_one]
    · rfl
  have ht1 : coeff m (evenDistinctPoly ℤ 1 * oddLeSeries ℤ 2 *
      (X : ℤ⟦X⟧) ^ ((2 * 1 + 1) * 3)) = if m = 9 then 1 else 0 := by
    rw [show (2 * 1 + 1) * 3 = 9 by rfl, coeff_mul_X_pow']
    by_cases h9 : 9 ≤ m
    · rw [ite_eq_left h9, show m - 9 = 0 by omega, coeff_mul,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      have h0e : coeff 0 (evenDistinctPoly ℤ 1) = 1 := by
        simp [evenDistinctPoly_def, Finset.range_one]
      have h0o : coeff 0 (oddLeSeries ℤ 2) = 1 := by
        rw [oddLeSeries_def, Finset.prod_range_succ, Finset.prod_range_one, coeff_mul,
          Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
        have hm3 : (1 - (X : ℤ⟦X⟧) ^ 3) *
            (((oneSubXPowUnit ℤ 3 (by decide))⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = 1 := by
          have hv : ((oneSubXPowUnit ℤ 3 (by decide) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) =
              1 - (X : ℤ⟦X⟧) ^ 3 := rfl
          rw [← hv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
        have hc0 : coeff 0 ((1 - (X : ℤ⟦X⟧) ^ 3) *
            (((oneSubXPowUnit ℤ 3 (by decide))⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) =
            coeff 0 (((oneSubXPowUnit ℤ 3 (by decide))⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
          simp [sub_mul]
        rw [congrArg (coeff 0) hm3] at hc0
        rw [coeff_inv_oneSubXPowOne_eq_one 0, ← hc0, one_mul, coeff_one]
        rfl
      rw [h0e, h0o, mul_one, ite_eq_left (by omega)]
    · rw [ite_eq_right h9, ite_eq_right (by omega)]
  rw [ht0, ht1] at h
  exact Nat.cast_injective (R := ℤ) (by
    rw [h]
    interval_cases m <;> decide)

private lemma not_mem_pentagonal_of_small {d : ℕ}
    (hd0 : d ≠ 0) (hd1 : d ≠ 1) (hd2 : d ≠ 2) (hd5 : d ≠ 5) (hd7 : d ≠ 7) (hd10 : d ≤ 10) :
    d ∉ Set.range pentagonal := by
  rintro ⟨k, hk⟩
  rw [pentagonal_def] at hk
  have h2 : k * (3 * k - 1) = 2 * (d : ℤ) ∨ k * (3 * k - 1) = 2 * (d : ℤ) + 1 := by omega
  have hk_ge : (-2 : ℤ) ≤ k := by
    by_contra! hle
    have : 30 ≤ k * (3 * k - 1) := by nlinarith
    omega
  have hk_le : k ≤ 2 := by
    by_contra! hge
    have : 24 ≤ k * (3 * k - 1) := by nlinarith
    omega
  interval_cases k <;> omega

private lemma regPartitionCount_four_le_ten (m : ℕ) (hm : m ≤ 10) :
    regPartitionCount 4 m =
      if m = 0 then 1 else if m = 1 then 1 else if m = 2 then 2 else
      if m = 3 then 3 else if m = 4 then 4 else if m = 5 then 6 else
      if m = 6 then 9 else if m = 7 then 12 else if m = 8 then 16 else
      if m = 9 then 22 else 29 := by
  have hp := pentagonalSeries_mul_regSeries ℤ (t := 4) (by decide)
  have hp0 : coeff 0 (pentagonalSeries ℤ) = 1 := by
    rw [coeff_zero_eq_constantCoeff, constantCoeff_pentagonalSeries]
  have hp1 : coeff 1 (pentagonalSeries ℤ) = -1 := by
    have : pentagonal 1 = 1 := by simp [pentagonal_def]
    rw [← this, coeff_pentagonalSeries_pentagonal]; simp [Int.negOnePow]
  have hp2 : coeff 2 (pentagonalSeries ℤ) = -1 := by
    have : pentagonal (-1) = 2 := by simp [pentagonal_def]
    rw [← this, coeff_pentagonalSeries_pentagonal]; simp [Int.negOnePow]
  have hp3 : coeff 3 (pentagonalSeries ℤ) = 0 :=
    coeff_pentagonalSeries_eq_zero ℤ
      (not_mem_pentagonal_of_small
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have hp4 : coeff 4 (pentagonalSeries ℤ) = 0 :=
    coeff_pentagonalSeries_eq_zero ℤ
      (not_mem_pentagonal_of_small
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have hp5 : coeff 5 (pentagonalSeries ℤ) = 1 := by
    have : pentagonal 2 = 5 := by simp [pentagonal_def]
    rw [← this, coeff_pentagonalSeries_pentagonal]; simp [Int.negOnePow]
  have hp6 : coeff 6 (pentagonalSeries ℤ) = 0 :=
    coeff_pentagonalSeries_eq_zero ℤ
      (not_mem_pentagonal_of_small
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have hp7 : coeff 7 (pentagonalSeries ℤ) = 1 := by
    have : pentagonal (-2) = 7 := by simp [pentagonal_def]
    rw [← this, coeff_pentagonalSeries_pentagonal]; simp [Int.negOnePow]
  have hp8 : coeff 8 (pentagonalSeries ℤ) = 0 :=
    coeff_pentagonalSeries_eq_zero ℤ
      (not_mem_pentagonal_of_small
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have hp9 : coeff 9 (pentagonalSeries ℤ) = 0 :=
    coeff_pentagonalSeries_eq_zero ℤ
      (not_mem_pentagonal_of_small
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have hp10 : coeff 10 (pentagonalSeries ℤ) = 0 :=
    coeff_pentagonalSeries_eq_zero ℤ
      (not_mem_pentagonal_of_small
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have step : ∀ r ≤ 10,
      (regPartitionCount 4 r : ℤ) =
        coeff r (expand 4 (NeZero.ne 4) (pentagonalSeries ℤ)) -
          ∑ j ∈ Finset.Icc 1 r,
            coeff j (pentagonalSeries ℤ) * (regPartitionCount 4 (r - j) : ℤ) := by
    intro r hr
    have hc := congrArg (coeff r) hp
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ coeff a (pentagonalSeries ℤ) * coeff b (regSeries ℤ 4)) r] at hc
    rcases r with _ | r
    · simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, coeff_regSeries,
        hp0, one_mul, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty,
        sub_zero] at hc ⊢
      exact hc
    · rw [Finset.sum_range_succ', Nat.sub_zero, coeff_regSeries, hp0, one_mul] at hc
      have hsum : (∑ x ∈ Finset.range (r + 1),
          coeff (x + 1) (pentagonalSeries ℤ) * coeff (r + 1 - (x + 1)) (regSeries ℤ 4)) =
          ∑ j ∈ Finset.Icc 1 (r + 1),
            coeff j (pentagonalSeries ℤ) * (regPartitionCount 4 (r + 1 - j) : ℤ) := by
        rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun j ↦ coeff j (pentagonalSeries ℤ) *
          coeff (r + 1 - j) (regSeries ℤ 4)) 0 (r + 1) 1,
          show Finset.Ico (0 + 1) (r + 1 + 1) = Finset.Icc 1 (r + 1) by
            ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
        simp only [coeff_regSeries]
      rw [hsum] at hc
      linarith
  have h0 : regPartitionCount 4 0 = 1 := by
    have := step 0 (by omega)
    simp only [constantCoeff_expand, coeff_zero_eq_constantCoeff, constantCoeff_pentagonalSeries,
      Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, sub_zero] at this
    exact Nat.cast_injective (R := ℤ) this
  have h1 : regPartitionCount 4 1 = 1 := by
    have := step 1 (by omega)
    rw [coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by decide), Finset.Icc_self,
      Finset.sum_singleton, Nat.sub_self, h0, hp1] at this
    exact Nat.cast_injective (R := ℤ) (this.trans rfl)
  have h2 : regPartitionCount 4 2 = 2 := by
    have := step 2 (by omega)
    rw [coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by decide),
      show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
      h1, h0, hp1, hp2] at this
    exact Nat.cast_injective (R := ℤ) (this.trans rfl)
  have h3 : regPartitionCount 4 3 = 3 := by
    have := step 3 (by omega)
    rw [coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by decide),
      show Finset.Icc 1 3 = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      h2, h1, h0, hp1, hp2, hp3] at this
    exact Nat.cast_injective (R := ℤ) (this.trans rfl)
  have he4 : coeff 4 (expand 4 (NeZero.ne 4) (pentagonalSeries ℤ)) =
      coeff 1 (pentagonalSeries ℤ) := coeff_expand_mul 4 (NeZero.ne 4) _ 1
  have h4 : regPartitionCount 4 4 = 4 := by
    have := step 4 (by omega)
    rw [he4, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      h3, h2, h1, h0, hp1, hp2, hp3, hp4] at this
    exact Nat.cast_injective (R := ℤ) (this.trans rfl)
  have h5 : regPartitionCount 4 5 = 6 := by
    have := step 5 (by omega)
    rw [coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by decide),
      show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      h4, h3, h2, h1, h0, hp1, hp2, hp3, hp4, hp5] at this
    exact Nat.cast_injective (R := ℤ) (this.trans rfl)
  have h6 : regPartitionCount 4 6 = 9 := by
    have := step 6 (by omega)
    rw [coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by decide),
      show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      h5, h4, h3, h2, h1, h0, hp1, hp2, hp3, hp4, hp5, hp6] at this
    exact Nat.cast_injective (R := ℤ) (this.trans rfl)
  have h7 : regPartitionCount 4 7 = 12 := by
    have := step 7 (by omega)
    rw [coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by decide),
      show Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      h6, h5, h4, h3, h2, h1, h0, hp1, hp2, hp3, hp4, hp5, hp6, hp7] at this
    exact Nat.cast_injective (R := ℤ) (this.trans rfl)
  have he8 : coeff 8 (expand 4 (NeZero.ne 4) (pentagonalSeries ℤ)) =
      coeff 2 (pentagonalSeries ℤ) := coeff_expand_mul 4 (NeZero.ne 4) _ 2
  have h8 : regPartitionCount 4 8 = 16 := by
    have := step 8 (by omega)
    rw [he8, show Finset.Icc 1 8 = {1, 2, 3, 4, 5, 6, 7, 8} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      h7, h6, h5, h4, h3, h2, h1, h0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8] at this
    exact Nat.cast_injective (R := ℤ) (this.trans rfl)
  have h9 : regPartitionCount 4 9 = 22 := by
    have := step 9 (by omega)
    rw [coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by decide),
      show Finset.Icc 1 9 = {1, 2, 3, 4, 5, 6, 7, 8, 9} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      h8, h7, h6, h5, h4, h3, h2, h1, h0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9] at this
    exact Nat.cast_injective (R := ℤ) (this.trans rfl)
  have h10 : regPartitionCount 4 10 = 29 := by
    have := step 10 (by omega)
    rw [coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by decide),
      show Finset.Icc 1 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      h9, h8, h7, h6, h5, h4, h3, h2, h1, h0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9,
      hp10] at this
    exact Nat.cast_injective (R := ℤ) (this.trans rfl)
  interval_cases m <;> simp only [Nat.reduceEqDiff, ite_false, ite_true, *]

private lemma reg4_eq {m v : ℕ} (hm : m ≤ 10)
    (hv : (if m = 0 then 1 else if m = 1 then 1 else if m = 2 then 2 else
      if m = 3 then 3 else if m = 4 then 4 else if m = 5 then 6 else
      if m = 6 then 9 else if m = 7 then 12 else if m = 8 then 16 else
      if m = 9 then 22 else 29) = v) :
    regPartitionCount 4 m = v :=
  (regPartitionCount_four_le_ten m hm).trans hv

private lemma deECount_one_eq_zero : deECount 1 = 0 := by
  rw [deECount_eq_deEqCount_one_succ, deEqCount_def, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_deEqFinset] at hp
  have h1 : p.parts.count p.largestPart = 1 := hp.2.2.2
  have hmem : p.largestPart ∈ p.parts := Multiset.count_pos.mp (by omega)
  have hle := p.le_of_mem_parts hmem
  have hpos := p.parts_pos hmem
  rcases hp.2.2.1 with ⟨k, hk⟩
  have h1eq : p.largestPart = 1 := by omega
  rw [h1eq] at h1 hmem
  have herase_sum : (p.parts.erase 1).sum = 1 := by
    have hs := congrArg Multiset.sum (Multiset.cons_erase hmem)
    rw [Multiset.sum_cons, p.parts_sum] at hs
    omega
  have hne0 : p.parts.erase 1 ≠ 0 := fun h ↦ by simp [h] at herase_sum
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne0
  have hb_mem : b ∈ p.parts := Multiset.mem_of_mem_erase hb
  have hb_le : b ≤ 1 := by
    have := Multiset.le_sum_of_mem hb
    omega
  have hb_pos : 0 < b := p.parts_pos hb_mem
  have hb1 : b = 1 := by omega
  subst hb1
  have hcnt : 1 ≤ (p.parts.erase 1).count 1 := Multiset.count_pos.mpr hb
  rw [Multiset.count_erase_self] at hcnt
  omega

/-- Counterexample to **Theorem 4 (`\ref{t4}`, `\eqref{t4e}`, line 221)** at `n = 12`:
the left-hand side equals `1` whereas the right-hand side equals `18`. -/
theorem erratum_theorem4_counterexample :
    (deEqCount 2 9 : ℤ) - deEqCount 2 8 + deEqCount 2 6 - deEqCount 2 5 +
      deEqCount 2 4 - deEqCount 2 3 + deEqCount 2 1 - deEqCount 2 0 ≠
    (regPartitionCount 4 10 : ℤ) + regPartitionCount 4 9 - 2 * regPartitionCount 4 8 -
      regPartitionCount 4 7 + regPartitionCount 4 6 + 2 * regPartitionCount 4 4 -
      regPartitionCount 4 3 - 2 * regPartitionCount 4 2 + regPartitionCount 4 1 := by
  have hd : ∀ m ≤ 9, deEqCount 2 m =
      if m = 2 ∨ m = 6 ∨ m = 7 then 1 else if m = 8 ∨ m = 9 then 2 else 0 :=
    deEqCount_two_le_nine
  rw [hd 9 (by decide), hd 8 (by decide), hd 6 (by decide), hd 5 (by decide),
    hd 4 (by decide), hd 3 (by decide), hd 1 (by decide), hd 0 (by decide),
    reg4_eq (m := 10) (v := 29) (by decide) (by decide),
    reg4_eq (m := 9) (v := 22) (by decide) (by decide),
    reg4_eq (m := 8) (v := 16) (by decide) (by decide),
    reg4_eq (m := 7) (v := 12) (by decide) (by decide),
    reg4_eq (m := 6) (v := 9) (by decide) (by decide),
    reg4_eq (m := 4) (v := 4) (by decide) (by decide),
    reg4_eq (m := 3) (v := 3) (by decide) (by decide),
    reg4_eq (m := 2) (v := 2) (by decide) (by decide),
    reg4_eq (m := 1) (v := 1) (by decide) (by decide)]
  norm_num

/-- Counterexample to **Theorem 3 (`\ref{t3}`, `\eqref{t3e}`, line 228)** at `n = 10`:
the left-hand side equals `1` whereas the right-hand side equals `-49`. -/
theorem erratum_theorem3_counterexample :
    (deGeCount 3 9 : ℤ) - deGeCount 3 8 + deGeCount 3 6 - deGeCount 3 5 +
      deGeCount 3 4 - deGeCount 3 3 + deGeCount 3 1 - deGeCount 3 0 ≠
    -(regPartitionCount 4 10 : ℤ) - 3 * regPartitionCount 4 9 + 3 * regPartitionCount 4 8 -
      regPartitionCount 4 5 + regPartitionCount 4 4 := by
  have hd : ∀ m ≤ 9, deGeCount 3 m = if m < 3 then 0 else if m < 9 then 1 else 2 :=
    deGeCount_three_le_nine
  rw [hd 9 (by decide), hd 8 (by decide), hd 6 (by decide), hd 5 (by decide),
    hd 4 (by decide), hd 3 (by decide), hd 1 (by decide), hd 0 (by decide),
    reg4_eq (m := 10) (v := 29) (by decide) (by decide),
    reg4_eq (m := 9) (v := 22) (by decide) (by decide),
    reg4_eq (m := 8) (v := 16) (by decide) (by decide),
    reg4_eq (m := 5) (v := 6) (by decide) (by decide),
    reg4_eq (m := 4) (v := 4) (by decide) (by decide)]
  norm_num

/-! ### 5. Theorems `\ref{t5}` and `\ref{t7}` (Section 2, lines 241 and 253) -/

/-- Counterexample to **Theorem 5 (`\ref{t5}`, `\eqref{t5e}`, line 241)** at `n = 3` and `n = 4`:
at `n = 3` the missing `(-1)^{n/3}` term gives `1 ≠ 2`, and at `n = 4` the upper limit
`⌊(n - 1) / 3⌋ = 1` instead of `⌊(n - 2) / 3⌋ = 0` gives `3 ≠ 2`. -/
theorem erratum_theorem5_counterexample :
    (deECount 3 : ℤ) ≠
        ∑ i ∈ Finset.range ((3 - 1) / 3 + 1), (-1 : ℤ) ^ i * regPartitionCount 4 (3 - 1 - 3 * i) ∧
      (deECount 4 : ℤ) ≠
        ∑ i ∈ Finset.range ((4 - 1) / 3 + 1),
          (-1 : ℤ) ^ i * regPartitionCount 4 (4 - 1 - 3 * i) := by
  have hr0 := reg4_eq (m := 0) (v := 1) (by decide) (by decide)
  have hr2 := reg4_eq (m := 2) (v := 2) (by decide) (by decide)
  have hr3 := reg4_eq (m := 3) (v := 3) (by decide) (by decide)
  have h3 := theorem_five_repaired (n := 3) (by omega)
  have h4 := theorem_five_repaired (n := 4) (by omega)
  rw [show (3 + 1) / 3 = 1 by rfl, Finset.sum_range_one, pow_zero, one_mul,
    show 3 - 1 - 3 * 0 = 2 by rfl, hr2] at h3
  rw [show (4 + 1) / 3 = 1 by rfl, Finset.sum_range_one, pow_zero, one_mul,
    show 4 - 1 - 3 * 0 = 3 by rfl, hr3] at h4
  have hd3 : (deECount 3 : ℤ) = 1 := by norm_num at h3 ⊢; exact h3
  have hd4 : (deECount 4 : ℤ) = 3 := by norm_num at h4 ⊢; exact h4
  constructor
  · rw [show (3 - 1) / 3 + 1 = 1 by rfl, Finset.sum_range_one, hd3, hr2]
    norm_num
  · rw [show (4 - 1) / 3 + 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one,
      hd4, hr3, hr0]
    norm_num

/-- Counterexample to **Theorem 7 (`\ref{t7}`, `\eqref{t7e}`, line 253)** at `n = 5`:
summing up to `n - 1 = 4` includes the extra out-of-range terms `i = 2, 3, 4` (`5 - 3·i < 0`),
shifting the sum by `+1` even under `ℕ` subtraction (`regGtOneCount 4 0 = 1`). -/
theorem erratum_theorem7_counterexample :
    (deEGeCount 2 (5 - 2) + deGeCount 3 5 : ℤ) ≠
      ∑ i ∈ Finset.range 5, (-1 : ℤ) ^ i * regGtOneCount 4 (5 - 3 * i) := by
  have h7 := theorem_seven_repaired (n := 5) (by omega)
  rw [show (5 - 1) / 3 + 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one] at h7
  push_cast at h7
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hgt0 : regGtOneCount 4 0 = 1 := by
    rw [regGtOneCount_def, Finset.card_eq_one]
    refine ⟨default, ?_⟩
    ext p
    simp only [Finset.mem_singleton]
    refine ⟨fun _ ↦ ?_, fun h ↦ h ▸ by simp [mem_regGtOneFinset]⟩
    ext1
    have h0 : (default : (0 : ℕ).Partition).parts = 0 := rfl
    rw [h0]
    by_contra hne
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    have := p.parts_pos ha
    have := p.le_of_mem_parts ha
    omega
  rw [h7, show 5 - 3 * 2 = 0 by rfl, hgt0]
  norm_num

/-! ### 6. Theorems `\ref{t8}`, `\ref{t10}`, and Corollary `\ref{c12}` (lines 263--303) -/

/-- Counterexample to **Theorem 8 (`\ref{t8}`, lines 263--266)**:
- `(i)` fails at `n = 3 = T_2` (`3 ≠ 2 T_j` for all `j`, yet `LHS = 4 ≢ 1 = RHS (mod 2)`).
- `(ii)` fails at `n = 1 = T_1` (`1 ≠ 2 T_j` for all `j`, yet `LHS = 0 ≢ 1 = RHS (mod 2)`). -/
theorem erratum_theorem8_counterexample :
    ((∀ j : ℕ, 3 ≠ 2 * triNum j) ∧
      ¬ ((∑ j ∈ Finset.filter (fun j ↦ triNum j + 2 ≤ 3) (Finset.range 4),
          deECount (3 - triNum j + 1)) ≡
        (∑ j ∈ Finset.filter (fun j ↦ triNum j + 2 ≤ 3) (Finset.range 4),
          deECount (3 - triNum j - 2)) [MOD 2])) ∧
    ((∀ j : ℕ, 1 ≠ 2 * triNum j) ∧
      ¬ ((∑ j ∈ Finset.filter (fun j ↦ triNum j ≤ 1) (Finset.range 2),
          deEkCount 1 (1 - triNum j)) ≡
        (∑ j ∈ Finset.filter (fun j ↦ triNum j ≤ 1) (Finset.range 2),
          deEkCount 1 (1 - triNum j + 1)) [MOD 2])) := by
  have hr1 := reg4_eq (m := 1) (v := 1) (by decide) (by decide)
  have hr2 := reg4_eq (m := 2) (v := 2) (by decide) (by decide)
  have hr3 := reg4_eq (m := 3) (v := 3) (by decide) (by decide)
  have hfilt3 : Finset.filter (fun j ↦ triNum j + 2 ≤ 3) (Finset.range 4) = {0, 1} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hj1, hj2⟩
      interval_cases j <;> simp only [triNum_def] at hj2 <;> omega
    · rintro (rfl | rfl) <;> simp [triNum_zero, triNum_one]
  have hfilt1 : Finset.filter (fun j ↦ triNum j ≤ 1) (Finset.range 2) = {0, 1} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hj1, _⟩; interval_cases j <;> simp
    · rintro (rfl | rfl) <;> simp [triNum_zero, triNum_one]
  have hde4 : deECount 4 = 3 := by
    have h4 := theorem_five_repaired (n := 4) (by omega)
    rw [show (4 + 1) / 3 = 1 by rfl, Finset.sum_range_one, pow_zero, one_mul,
      show 4 - 1 - 3 * 0 = 3 by rfl, hr3] at h4
    norm_num at h4
    exact Nat.cast_injective (R := ℤ) h4
  have hde3 : deECount 3 = 1 := by
    have h3 := theorem_five_repaired (n := 3) (by omega)
    rw [show (3 + 1) / 3 = 1 by rfl, Finset.sum_range_one, pow_zero, one_mul,
      show 3 - 1 - 3 * 0 = 2 by rfl, hr2] at h3
    norm_num at h3
    exact h3
  have hde1 : deECount 1 = 0 := deECount_one_eq_zero
  have hde0 : deECount 0 = 1 := deECount_zero
  have he1_0 : deEkCount 1 0 = 0 := deEkCount_zero_right 1
  have he1_1 : deEkCount 1 1 = 0 := by
    rw [deEkCount_one_succ_eq_deGeCount_one 0, deGeCount_zero_right]
  have he1_2 : deEkCount 1 2 = 1 := by
    have h := deE1Count_succ_add_deE1Count (n := 1) le_rfl
    rw [he1_1, hr1] at h
    omega
  refine ⟨⟨fun j ↦ ?_, ?_⟩, ⟨fun j ↦ ?_, ?_⟩⟩
  · have h2 := two_mul_triNum j
    rcases j with _ | _ | _ | j
    · decide
    · decide
    · decide
    · have : 12 ≤ (j + 3) * (j + 3 + 1) := by nlinarith
      omega
  · rw [hfilt3, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    simp only [triNum_zero, triNum_one, hde4, hde3, hde1, hde0, Nat.ModEq]
    decide
  · have h2 := two_mul_triNum j
    rcases j with _ | _ | _ | j
    · decide
    · decide
    · decide
    · have : 12 ≤ (j + 3) * (j + 3 + 1) := by nlinarith
      omega
  · rw [hfilt1, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    simp only [triNum_zero, triNum_one, he1_0, he1_1, he1_2, Nat.ModEq]
    decide

/-- Sharpness / boundary check for **Theorem 10 (`\ref{t10}`, lines 272--274)** at
`n = 3 = T_2` (which violates `n ≠ T_j`): both `(i)` (`0 ≢ 3 (mod 2)`) and `(ii)`
(`4 ≢ 1 (mod 2)`) fail at `n = 3 = T_2`. -/
theorem erratum_theorem10_counterexample :
    ((3 : ℕ) = triNum 2) ∧
      ¬ (deECount (3 - 2) ≡ deECount (3 + 1) [MOD 2]) ∧
      ¬ ((∑ j ∈ Finset.Icc (-1 : ℤ) 1, deEkCount 1 (Int.toNat (3 - 2 * j ^ 2 + 1))) ≡
        (∑ j ∈ Finset.Icc (-1 : ℤ) 1, deEkCount 1 (Int.toNat (3 - 2 * j ^ 2))) [MOD 2]) := by
  have hr1 := reg4_eq (m := 1) (v := 1) (by decide) (by decide)
  have hr2 := reg4_eq (m := 2) (v := 2) (by decide) (by decide)
  have hr3 := reg4_eq (m := 3) (v := 3) (by decide) (by decide)
  have hde1 : deECount 1 = 0 := deECount_one_eq_zero
  have hde4 : deECount 4 = 3 := by
    have h4 := theorem_five_repaired (n := 4) (by omega)
    rw [show (4 + 1) / 3 = 1 by rfl, Finset.sum_range_one, pow_zero, one_mul,
      show 4 - 1 - 3 * 0 = 3 by rfl, hr3] at h4
    norm_num at h4
    exact Nat.cast_injective (R := ℤ) h4
  have he1_1 : deEkCount 1 1 = 0 := by
    rw [deEkCount_one_succ_eq_deGeCount_one 0, deGeCount_zero_right]
  have he1_2 : deEkCount 1 2 = 1 := by
    have h := deE1Count_succ_add_deE1Count (n := 1) le_rfl
    rw [he1_1, hr1] at h
    omega
  have he1_3 : deEkCount 1 3 = 1 := by
    have h := deE1Count_succ_add_deE1Count (n := 2) (by decide)
    rw [show 2 + 1 = 3 by rfl, he1_2, hr2] at h
    omega
  have he1_4 : deEkCount 1 4 = 2 := by
    have h := deE1Count_succ_add_deE1Count (n := 3) (by decide)
    rw [show 3 + 1 = 4 by rfl, he1_3, hr3] at h
    omega
  refine ⟨by decide, ?_, ?_⟩
  · simp [hde1, hde4, Nat.ModEq]
  · rw [show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp [he1_1, he1_2, he1_3, he1_4, Nat.ModEq]

/-- Counterexample to line 288 and **Corollary 12 (`\ref{c12}`) `(ii)` (line 301)**:
at `n = 0 = T_0`, `DE_{e1}(0) + DE_{e1}(1) = 0 ≢ 1 (mod 2)` and
`DE_{e1}(0) ≡ DE_{e1}(1) (mod 2)` even though `0 = T_0`. -/
theorem erratum_cor12_counterexample :
    deEkCount 1 0 + deEkCount 1 1 = 0 ∧
      ((0 : ℕ) = triNum 0 ∧ deEkCount 1 0 ≡ deEkCount 1 1 [MOD 2]) := by
  have he1_0 : deEkCount 1 0 = 0 := deEkCount_zero_right 1
  have he1_1 : deEkCount 1 1 = 0 := by
    rw [deEkCount_one_succ_eq_deGeCount_one 0, deGeCount_zero_right]
  simp [he1_0, he1_1, Nat.ModEq]

/-! ### 7. Theorems `\ref{t14}` and `\ref{t15}` (Section 2, lines 306--319) -/

private lemma cubicPartitionCount_le_five (m : ℕ) (hm : m ≤ 5) :
    cubicPartitionCount m =
      if m = 0 then 1 else if m = 1 then 1 else if m = 2 then 3 else
      if m = 3 then 4 else if m = 4 then 9 else 12 := by
  have hp := pentagonalSeries_mul_expand_two_mul_cubicSeries ℤ
  have hpe : ∀ d ≤ 5, coeff d (pentagonalSeries ℤ * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) =
      if d = 0 then 1 else if d = 1 then -1 else if d = 2 then -2 else
      if d = 3 then 1 else if d = 4 then 0 else 2 := by
    intro d hd
    have hp0 : coeff 0 (pentagonalSeries ℤ) = 1 := by
      rw [coeff_zero_eq_constantCoeff, constantCoeff_pentagonalSeries]
    have hp1 : coeff 1 (pentagonalSeries ℤ) = -1 := by
      have : pentagonal 1 = 1 := by simp [pentagonal_def]
      rw [← this, coeff_pentagonalSeries_pentagonal]; simp [Int.negOnePow]
    have hp2 : coeff 2 (pentagonalSeries ℤ) = -1 := by
      have : pentagonal (-1) = 2 := by simp [pentagonal_def]
      rw [← this, coeff_pentagonalSeries_pentagonal]; simp [Int.negOnePow]
    have hp3 : coeff 3 (pentagonalSeries ℤ) = 0 :=
      coeff_pentagonalSeries_eq_zero ℤ
        (not_mem_pentagonal_of_small
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hp4 : coeff 4 (pentagonalSeries ℤ) = 0 :=
      coeff_pentagonalSeries_eq_zero ℤ
        (not_mem_pentagonal_of_small
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hp5 : coeff 5 (pentagonalSeries ℤ) = 1 := by
      have : pentagonal 2 = 5 := by simp [pentagonal_def]
      rw [← this, coeff_pentagonalSeries_pentagonal]; simp [Int.negOnePow]
    have he0 : coeff 0 (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) =
        coeff 0 (pentagonalSeries ℤ) := by
      rw [coeff_zero_eq_constantCoeff, constantCoeff_expand, ← coeff_zero_eq_constantCoeff]
    have he2 : coeff 2 (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) =
        coeff 1 (pentagonalSeries ℤ) := coeff_expand_mul 2 (NeZero.ne 2) _ 1
    have he4 : coeff 4 (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) =
        coeff 2 (pentagonalSeries ℤ) := coeff_expand_mul 2 (NeZero.ne 2) _ 2
    interval_cases d
    · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ coeff a (pentagonalSeries ℤ) *
          coeff b (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ))) 0,
        Finset.range_one, Finset.sum_singleton, Nat.sub_self, he0, hp0]; decide
    · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ coeff a (pentagonalSeries ℤ) *
          coeff b (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ))) 1,
        Finset.sum_range_succ, Finset.sum_range_one,
        coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by decide), he0, hp0, hp1]; decide
    · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ coeff a (pentagonalSeries ℤ) *
          coeff b (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ))) 2,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        he2, coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by decide), he0, hp0, hp1, hp2]; decide
    · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ coeff a (pentagonalSeries ℤ) *
          coeff b (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ))) 3,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by decide), he2,
        coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by decide), he0, hp0, hp1, hp2, hp3]; decide
    · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ coeff a (pentagonalSeries ℤ) *
          coeff b (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ))) 4,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one,
        he4, coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by decide), he2,
        coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by decide), he0, hp0, hp1, hp2, hp3, hp4]
      decide
    · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ coeff a (pentagonalSeries ℤ) *
          coeff b (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ))) 5,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by decide), he4,
        coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by decide), he2,
        coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by decide), he0,
        hp0, hp1, hp2, hp3, hp4, hp5]; decide
  have hc0 : cubicPartitionCount 0 = 1 := by
    have h := congrArg (coeff 0) hp
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ coeff a (pentagonalSeries ℤ * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) *
        coeff b (cubicSeries ℤ)) 0,
      Finset.range_one, Finset.sum_singleton, Nat.sub_self, coeff_cubicSeries, coeff_one,
      hpe 0 (by decide)] at h
    exact Nat.cast_injective (R := ℤ) (by norm_num at h ⊢; linarith)
  have hc1 : cubicPartitionCount 1 = 1 := by
    have h := congrArg (coeff 1) hp
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ coeff a (pentagonalSeries ℤ * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) *
        coeff b (cubicSeries ℤ)) 1,
      Finset.sum_range_succ, Finset.sum_range_one, coeff_cubicSeries, coeff_cubicSeries, coeff_one,
      hpe 0 (by decide), hpe 1 (by decide), hc0] at h
    exact Nat.cast_injective (R := ℤ) (by norm_num at h ⊢; linarith)
  have hc2 : cubicPartitionCount 2 = 3 := by
    have h := congrArg (coeff 2) hp
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ coeff a (pentagonalSeries ℤ * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) *
        coeff b (cubicSeries ℤ)) 2,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      coeff_cubicSeries, coeff_cubicSeries, coeff_cubicSeries, coeff_one,
      hpe 0 (by decide), hpe 1 (by decide), hpe 2 (by decide), hc0, hc1] at h
    exact Nat.cast_injective (R := ℤ) (by norm_num at h ⊢; linarith)
  have hc3 : cubicPartitionCount 3 = 4 := by
    have h := congrArg (coeff 3) hp
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ coeff a (pentagonalSeries ℤ * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) *
        coeff b (cubicSeries ℤ)) 3,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      coeff_cubicSeries, coeff_cubicSeries, coeff_cubicSeries, coeff_cubicSeries, coeff_one,
      hpe 0 (by decide), hpe 1 (by decide), hpe 2 (by decide), hpe 3 (by decide),
      hc0, hc1, hc2] at h
    exact Nat.cast_injective (R := ℤ) (by norm_num at h ⊢; linarith)
  have hc4 : cubicPartitionCount 4 = 9 := by
    have h := congrArg (coeff 4) hp
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ coeff a (pentagonalSeries ℤ * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) *
        coeff b (cubicSeries ℤ)) 4,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one,
      coeff_cubicSeries, coeff_cubicSeries, coeff_cubicSeries, coeff_cubicSeries,
      coeff_cubicSeries, coeff_one,
      hpe 0 (by decide), hpe 1 (by decide), hpe 2 (by decide), hpe 3 (by decide), hpe 4 (by decide),
      hc0, hc1, hc2, hc3] at h
    exact Nat.cast_injective (R := ℤ) (by norm_num at h ⊢; linarith)
  have hc5 : cubicPartitionCount 5 = 12 := by
    have h := congrArg (coeff 5) hp
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ coeff a (pentagonalSeries ℤ * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) *
        coeff b (cubicSeries ℤ)) 5,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      coeff_cubicSeries, coeff_cubicSeries, coeff_cubicSeries, coeff_cubicSeries,
      coeff_cubicSeries, coeff_cubicSeries, coeff_one,
      hpe 0 (by decide), hpe 1 (by decide), hpe 2 (by decide), hpe 3 (by decide),
      hpe 4 (by decide), hpe 5 (by decide), hc0, hc1, hc2, hc3, hc4] at h
    exact Nat.cast_injective (R := ℤ) (by norm_num at h ⊢; linarith)
  interval_cases m <;> simp only [Nat.reduceEqDiff, ↓reduceIte, *]

private lemma cubic_eq {m v : ℕ} (hm : m ≤ 5)
    (hv : (if m = 0 then 1 else if m = 1 then 1 else if m = 2 then 3 else
      if m = 3 then 4 else if m = 4 then 9 else 12) = v) :
    cubicPartitionCount m = v :=
  (cubicPartitionCount_le_five m hm).trans hv

private lemma int_three_ne_sq (k : ℤ) : (3 : ℤ) ≠ k ^ 2 := by
  intro h
  rcases le_or_gt k (-2) with hk | hk
  · nlinarith
  · rcases le_or_gt 2 k with hk2 | hk2
    · nlinarith
    · interval_cases k <;> norm_num at h

private lemma int_three_ne_two_sq (k : ℤ) : (3 : ℤ) ≠ 2 * k ^ 2 := by
  intro h
  rcases le_or_gt k (-2) with hk | hk
  · nlinarith
  · rcases le_or_gt 2 k with hk2 | hk2
    · nlinarith
    · interval_cases k <;> norm_num at h

private lemma int_five_ne_sq (k : ℤ) : (5 : ℤ) ≠ k ^ 2 := by
  intro h
  rcases le_or_gt k (-3) with hk | hk
  · nlinarith
  · rcases le_or_gt 3 k with hk2 | hk2
    · nlinarith
    · interval_cases k <;> norm_num at h

private lemma int_five_ne_two_sq (k : ℤ) : (5 : ℤ) ≠ 2 * k ^ 2 := by
  intro h
  rcases le_or_gt k (-2) with hk | hk
  · nlinarith
  · rcases le_or_gt 2 k with hk2 | hk2
    · nlinarith
    · interval_cases k <;> norm_num at h

private lemma int_five_ne_four_sq (k : ℤ) : (5 : ℤ) ≠ 4 * k ^ 2 := by
  intro h
  rcases le_or_gt k (-2) with hk | hk
  · nlinarith
  · rcases le_or_gt 2 k with hk2 | hk2
    · nlinarith
    · interval_cases k <;> norm_num at h

private lemma int_five_ne_sq_add_two_sq (k l : ℤ) : (5 : ℤ) ≠ k ^ 2 + 2 * l ^ 2 := by
  intro h
  have hk_nonneg : 0 ≤ k ^ 2 := sq_nonneg k
  rcases le_or_gt l (-2) with hl | hl
  · nlinarith
  · rcases le_or_gt 2 l with hl2 | hl2
    · nlinarith
    · interval_cases l
      · norm_num at h; exact int_three_ne_sq k (by linarith)
      · norm_num at h; exact int_five_ne_sq k (by linarith)
      · norm_num at h; exact int_three_ne_sq k (by linarith)

/-- Counterexample to **Theorem 14 (`\ref{t14}`, line 306)** `(i)` at `n = 3`:
`3` is not of the form `k^2` or `2 k^2`, yet omitting the boundary terms `a(2) + a(3) = 7` gives
`4 ≢ 3 (mod 4)`. -/
theorem erratum_theorem14_counterexample :
    (∀ k : ℤ, (3 : ℤ) ≠ k ^ 2) ∧ (∀ k : ℤ, (3 : ℤ) ≠ 2 * k ^ 2) ∧
      ¬ ((∑ j ∈ Finset.filter (fun j ↦ j + 2 ≤ 3) (Finset.range 4),
          deECount (3 - j + 1) * cubicPartitionCount j) ≡
        3 * (∑ j ∈ Finset.filter (fun j ↦ j + 2 ≤ 3) (Finset.range 4),
          deECount (3 - j - 2) * cubicPartitionCount j) [MOD 4]) := by
  have ha2 := cubic_eq (m := 2) (v := 3) (by decide) (by decide)
  have ha3 := cubic_eq (m := 3) (v := 4) (by decide) (by decide)
  have h14 := theorem_fourteen_i_repaired (n := 3) int_three_ne_sq int_three_ne_two_sq
  rw [show 3 + 1 = 4 by rfl, ha2, ha3] at h14
  refine ⟨int_three_ne_sq, int_three_ne_two_sq, fun hbad ↦ ?_⟩
  rw [Nat.ModEq] at hbad h14
  omega

/-- Counterexample to **Theorem 15 (`\ref{t15}`, line 313)** `(i)` at `n = 5`:
`5` is not of the form `k^2`, `2 k^2`, `4 k^2`, or `k^2 + 2 l^2`, yet omitting the boundary terms
`a(4) + a(5) = 21` leaves `5 ≢ 2 (mod 8)` under multiplier `3` (and `7`). -/
theorem erratum_theorem15_counterexample :
    (∀ k l : ℤ, (5 : ℤ) ≠ k ^ 2 ∧ (5 : ℤ) ≠ 2 * k ^ 2 ∧
      (5 : ℤ) ≠ 4 * k ^ 2 ∧ (5 : ℤ) ≠ k ^ 2 + 2 * l ^ 2) ∧
      ¬ ((∑ j ∈ Finset.filter (fun j ↦ j + 2 ≤ 5) (Finset.range 6),
          deECount (5 - j + 1) * cubicPartitionCount j) ≡
        3 * (∑ j ∈ Finset.filter (fun j ↦ j + 2 ≤ 5) (Finset.range 6),
          deECount (5 - j - 2) * cubicPartitionCount j) [MOD 8]) := by
  have hr1 := reg4_eq (m := 1) (v := 1) (by decide) (by decide)
  have hr2 := reg4_eq (m := 2) (v := 2) (by decide) (by decide)
  have hr4 := reg4_eq (m := 4) (v := 4) (by decide) (by decide)
  have ha0 := cubic_eq (m := 0) (v := 1) (by decide) (by decide)
  have ha1 := cubic_eq (m := 1) (v := 1) (by decide) (by decide)
  have ha2 := cubic_eq (m := 2) (v := 3) (by decide) (by decide)
  have ha3 := cubic_eq (m := 3) (v := 4) (by decide) (by decide)
  have ha4 := cubic_eq (m := 4) (v := 9) (by decide) (by decide)
  have ha5 := cubic_eq (m := 5) (v := 12) (by decide) (by decide)
  have hde0 : deECount 0 = 1 := deECount_zero
  have hde1 : deECount 1 = 0 := deECount_one_eq_zero
  have hde2 : deECount 2 = 1 := by
    have h5 := theorem_five_repaired (n := 5) (by omega)
    rw [show (5 + 1) / 3 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, one_mul, pow_one, neg_one_mul,
      show 5 - 1 - 3 * 0 = 4 by rfl, show 5 - 1 - 3 * 1 = 1 by rfl, hr4, hr1] at h5
    norm_num at h5
    have hrec5 := deECount_add_deECount_sub_three (n := 5) (by omega)
    rw [show 5 - 3 = 2 by rfl, hr4] at hrec5
    omega
  have hde3 : deECount 3 = 1 := by
    have h3 := theorem_five_repaired (n := 3) (by omega)
    rw [show (3 + 1) / 3 = 1 by rfl, Finset.sum_range_one, pow_zero, one_mul,
      show 3 - 1 - 3 * 0 = 2 by rfl, hr2] at h3
    norm_num at h3
    exact h3
  have hs2 :
      (∑ j ∈ Finset.filter (fun j ↦ j + 2 ≤ 5) (Finset.range 6),
        deECount (5 - j - 2) * cubicPartitionCount j) = 6 := by
    rw [show Finset.filter (fun j ↦ j + 2 ≤ 5) (Finset.range 6) = {0, 1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num [hde0, hde1, hde2, hde3, ha0, ha1, ha2, ha3]
  have h15 := theorem_fifteen_i_repaired (n := 5)
    int_five_ne_sq int_five_ne_two_sq int_five_ne_four_sq int_five_ne_sq_add_two_sq
  rw [show 5 + 1 = 6 by rfl, ha4, ha5, hs2] at h15
  refine ⟨fun k l ↦ ⟨int_five_ne_sq k, int_five_ne_two_sq k,
    int_five_ne_four_sq k, int_five_ne_sq_add_two_sq k l⟩, fun hbad1 ↦ ?_⟩
  rw [hs2, Nat.ModEq] at hbad1
  rw [Nat.ModEq] at h15
  omega

end Papers.arxiv_2602_15454
