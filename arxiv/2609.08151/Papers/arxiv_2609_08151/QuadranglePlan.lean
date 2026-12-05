module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jongmin Lee, Sangyeop Woo, and Ernest K. Ryu,
"M-duality in fixed-point problems for general normed spaces", arXiv:2609.08151 (v1),
https://arxiv.org/abs/2609.08151v1. Original paper copyright (c) 2026 Jongmin Lee, Sangyeop Woo,
and Ernest K. Ryu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_08151.TransportMetric

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consecutive Quadrangle Terms and Explicit Optimal Transport Plans

This module formalizes Section 2 of Lee, Woo, and Ryu, *M-duality in fixed-point problems for
general normed spaces* (`arXiv:2609.08151v1`).

We define the first and second discrete differences $\Delta d_{i,j} = d_{i,j} - d_{i-1,j}$ and
$\Delta^2 d_{i,j} = \Delta d_{i,j} - \Delta d_{i,j-1}$ of the recursive optimal-transport distance,
prove the equivalence between $\Delta^2 d_{i,j} \ge 0$ and the convex quadrangle inequality
$d_{i,l} + d_{j,k} \le d_{i,k} + d_{j,l}$, construct the explicit optimal transport plan
$z^{i,j}_{k,l}$ together with its difference arrays $\Delta z^{i,j}_{k,l}$ and
$\Delta^2 z^{i,j}_{k,l}$, and establish by simultaneous induction that $\Delta d_{i,j} \le 0$,
$\Delta^2 d_{i,j} \ge 0$, and $d_{i,j}$ equals the explicit 3-sum transport cost under
monotonicity (`IsMonotoneMann`) and simple optimal transport (`IsSimpleOTMann`).

## Main declarations

- `mannDeltaDist`, `mannDeltaDist_def`, `mannDelta2Dist`, `mannDelta2Dist_def`,
  `mannDeltaDist_zero_nat`, `mannDelta2Dist_zero_nat`, `sum_sum_mannDelta2Dist_eq`,
  `convexQuadrangle_iff_mannDelta2Dist_nonneg`.
- `simpleMannPlan`, `simpleMannPlan_def`, `isMannPlan_simpleMannPlan`,
  `sum_simpleMannPlan_mul_eq`.
- `deltaSimplePlan`, `deltaSimplePlan_def`, `delta2SimplePlan`, `delta2SimplePlan_def`,
  `delta2SimplePlan_eq_cases`, `delta2SimplePlan_nonneg`, `delta2SimplePlan_diag`.
- `mannDelta2Dist_nonneg`, `mannDeltaDist_nonpos`, `mannOTDist_eq_simpleMannPlan`,
  `mannOTDist_eq_sum_simple`, `mannDelta2Dist_eq_sum`.

## Source correspondence

- `\label{sec:2}` (Lemma 5.1 of Bravo–Cominetti–Pavez-Signé):
  `mannDeltaDist`, `mannDelta2Dist`, `convexQuadrangle_iff_mannDelta2Dist_nonneg`.
- `\label{lem:sim}`: `simpleMannPlan`, `isMannPlan_simpleMannPlan`, `mannDelta2Dist_nonneg`,
  `mannDeltaDist_nonpos`, `mannOTDist_eq_simpleMannPlan`, `mannOTDist_eq_sum_simple`,
  `mannDelta2Dist_eq_sum`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_08151

/-! ### 1. Consecutive quadrangle differences and convex quadrangle equivalence -/

/-- First row-difference `Δ d_{i, j} = d_{i, j} - d_{i - 1, j}` of the Mann optimal-transport
distance. -/
@[expose] noncomputable def mannDeltaDist (m : ℕ → ℕ → ℝ) (ℓ : ℝ) (i j : ℤ) : ℝ :=
  mannOTDist m ℓ i j - mannOTDist m ℓ (i - 1) j

/-- Unfolding formula for `mannDeltaDist`. -/
theorem mannDeltaDist_def (m : ℕ → ℕ → ℝ) (ℓ : ℝ) (i j : ℤ) :
    mannDeltaDist m ℓ i j = mannOTDist m ℓ i j - mannOTDist m ℓ (i - 1) j := rfl

/-- Consecutive quadrangle term `Δ^2 d_{i, j} = Δ d_{i, j} - Δ d_{i, j - 1}` of the Mann
optimal-transport distance. -/
@[expose] noncomputable def mannDelta2Dist (m : ℕ → ℕ → ℝ) (ℓ : ℝ) (i j : ℤ) : ℝ :=
  mannDeltaDist m ℓ i j - mannDeltaDist m ℓ i (j - 1)

/-- Unfolding formula for `mannDelta2Dist`. -/
theorem mannDelta2Dist_def (m : ℕ → ℕ → ℝ) (ℓ : ℝ) (i j : ℤ) :
    mannDelta2Dist m ℓ i j = mannDeltaDist m ℓ i j - mannDeltaDist m ℓ i (j - 1) := rfl

/-- Boundary first difference `Δ d_{0, j} = (1 - m^j_0) - 1 / ℓ` for `0 ≤ j ≤ N`. -/
theorem mannDeltaDist_zero_nat {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ} (hm : IsMannCoeffs N m)
    (hℓ : 0 < ℓ) {j : ℕ} (hj : j ≤ N) :
    mannDeltaDist m ℓ 0 (j : ℤ) = (1 - m j 0) - 1 / ℓ := by
  rw [mannDeltaDist_def, show (0 : ℤ) - 1 = -1 from rfl,
    mannOTDist_zero_left hm hℓ hj, mannOTDist_neg_one_nat]

/-- Boundary consecutive quadrangle term `Δ^2 d_{0, j} = m^{j - 1}_0 - m^j_0` for `1 ≤ j ≤ N`. -/
theorem mannDelta2Dist_zero_nat {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ} (hm : IsMannCoeffs N m)
    (hℓ : 0 < ℓ) {j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    mannDelta2Dist m ℓ 0 (j : ℤ) = m (j - 1) 0 - m j 0 := by
  rw [mannDelta2Dist_def, mannDeltaDist_zero_nat hm hℓ hjN]
  have hjm : ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) := by omega
  rw [hjm, mannDeltaDist_zero_nat hm hℓ (by omega)]
  ring

private lemma sum_mannDeltaDist_Ico {a b : ℕ} (hab : a ≤ b) (m : ℕ → ℕ → ℝ) (ℓ : ℝ) (j : ℤ) :
    ∑ k ∈ Finset.Ico a b, mannDeltaDist m ℓ (k : ℤ) j =
      mannOTDist m ℓ ((b : ℤ) - 1) j - mannOTDist m ℓ ((a : ℤ) - 1) j := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak, ih, mannDeltaDist_def]
    have hk : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [hk]; ring

private lemma sum_mannDelta2Dist_Ico {c d : ℕ} (hcd : c ≤ d) (m : ℕ → ℕ → ℝ) (ℓ : ℝ) (i : ℤ) :
    ∑ l ∈ Finset.Ico c d, mannDelta2Dist m ℓ i (l : ℤ) =
      mannDeltaDist m ℓ i ((d : ℤ) - 1) - mannDeltaDist m ℓ i ((c : ℤ) - 1) := by
  induction d, hcd using Nat.le_induction with
  | base => simp
  | succ l hcl ih =>
    rw [Finset.sum_Ico_succ_top hcl, ih, mannDelta2Dist_def]
    have hl : ((l + 1 : ℕ) : ℤ) - 1 = (l : ℤ) := by omega
    rw [hl]; ring

private lemma quadrangle_excess_eq_sum {a b c d : ℤ} (ha : -1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (m : ℕ → ℕ → ℝ) (ℓ : ℝ) :
    (mannOTDist m ℓ a d + mannOTDist m ℓ b c) - (mannOTDist m ℓ a c + mannOTDist m ℓ b d) =
      -∑ k ∈ Finset.Ico (a + 1).toNat (b + 1).toNat,
        ∑ l ∈ Finset.Ico (c + 1).toNat (d + 1).toNat, mannDelta2Dist m ℓ (k : ℤ) (l : ℤ) := by
  have ha0 : 0 ≤ a + 1 := by omega
  have hb0 : 0 ≤ b + 1 := by omega
  have hc0 : 0 ≤ c + 1 := by omega
  have hd0 : 0 ≤ d + 1 := by omega
  have hab' : (a + 1).toNat ≤ (b + 1).toNat := by omega
  have hcd' : (c + 1).toNat ≤ (d + 1).toNat := by omega
  have ha_eq : (((a + 1).toNat : ℤ) - 1) = a := by omega
  have hb_eq : (((b + 1).toNat : ℤ) - 1) = b := by omega
  have hc_eq : (((c + 1).toNat : ℤ) - 1) = c := by omega
  have hd_eq : (((d + 1).toNat : ℤ) - 1) = d := by omega
  have hsum :
      (∑ k ∈ Finset.Ico (a + 1).toNat (b + 1).toNat,
        ∑ l ∈ Finset.Ico (c + 1).toNat (d + 1).toNat, mannDelta2Dist m ℓ (k : ℤ) (l : ℤ)) =
      (mannOTDist m ℓ b d - mannOTDist m ℓ a d) - (mannOTDist m ℓ b c - mannOTDist m ℓ a c) := by
    simp_rw [sum_mannDelta2Dist_Ico hcd', hc_eq, hd_eq, Finset.sum_sub_distrib,
      sum_mannDeltaDist_Ico hab', ha_eq, hb_eq]
  linarith

/-- Telescoping double-sum representation of `mannOTDist m ℓ i j` in terms of consecutive
quadrangle terms `mannDelta2Dist` for `0 ≤ i ≤ j ≤ N`. -/
theorem sum_sum_mannDelta2Dist_eq {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ} (hm : IsMannCoeffs N m)
    (hℓ : 0 < ℓ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    ∑ l ∈ Finset.Ico (i + 1) (j + 1), ∑ k ∈ Finset.range (i + 1),
      mannDelta2Dist m ℓ (k : ℤ) (l : ℤ) = mannOTDist m ℓ (i : ℤ) (j : ℤ) := by
  have hico0 : Finset.Ico 0 (i + 1) = Finset.range (i + 1) := by
    ext s; simp only [Finset.mem_Ico, Finset.mem_range]; omega
  rw [Finset.sum_comm, ← hico0]
  have hquad := quadrangle_excess_eq_sum (a := -1) (b := (i : ℤ)) (c := (i : ℤ)) (d := (j : ℤ))
    le_rfl (by omega) le_rfl (by omega) m ℓ
  have ha0 : ((-1 : ℤ) + 1).toNat = 0 := rfl
  have hb0 : (((i : ℤ) + 1).toNat) = i + 1 := by omega
  have hd0 : (((j : ℤ) + 1).toNat) = j + 1 := by omega
  rw [ha0, hb0, hd0] at hquad
  have h1 := mannOTDist_neg_one_nat m ℓ j
  have h2 := mannOTDist_neg_one_nat m ℓ i
  have h3 := mannOTDist_self hm hℓ (i := (i : ℤ)) (by omega) (by omega)
  linarith

/-- Equivalence between the convex quadrangle inequality
`d_{a, d} + d_{b, c} ≤ d_{a, c} + d_{b, d}` on `-1 ≤ a ≤ b ≤ c ≤ d ≤ N` and nonnegativity of all
consecutive quadrangle terms `Δ^2 d_{i, j} ≥ 0` on `0 ≤ i < j ≤ N`. -/
theorem convexQuadrangle_iff_mannDelta2Dist_nonneg (N : ℕ) (m : ℕ → ℕ → ℝ) (ℓ : ℝ) :
    (∀ ⦃a b c d : ℤ⦄, -1 ≤ a → a ≤ b → b ≤ c → c ≤ d → d ≤ (N : ℤ) →
      mannOTDist m ℓ a d + mannOTDist m ℓ b c ≤ mannOTDist m ℓ a c + mannOTDist m ℓ b d) ↔
    ∀ ⦃i j : ℕ⦄, i < j → j ≤ N → 0 ≤ mannDelta2Dist m ℓ (i : ℤ) (j : ℤ) := by
  constructor
  · intro hquad i j hij hjN
    have hq := hquad (a := (i : ℤ) - 1) (b := (i : ℤ)) (c := (j : ℤ) - 1) (d := (j : ℤ))
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [mannDelta2Dist_def, mannDeltaDist_def, mannDeltaDist_def]
    linarith
  · intro hnn a b c d ha hab hbc hcd hdN
    have hquad := quadrangle_excess_eq_sum ha hab hbc hcd m ℓ
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico (a + 1).toNat (b + 1).toNat,
        ∑ l ∈ Finset.Ico (c + 1).toNat (d + 1).toNat, mannDelta2Dist m ℓ (k : ℤ) (l : ℤ) := by
      refine Finset.sum_nonneg fun k hk ↦ Finset.sum_nonneg fun l hl ↦ ?_
      rw [Finset.mem_Ico] at hk hl
      exact hnn (by omega) (by omega)
    linarith

/-! ### 2. Explicit simple optimal transport plan `z^{i, j}_{k, l}` -/

/-- Explicit transport plan `z^{i, j}_{k, l}` from row `i` to row `j` (`0 ≤ i ≤ j`): diagonal
identity plan when `i = j`, and the 4-region simple optimal transport plan when `i < j`. -/
@[expose] def simpleMannPlan (m : ℕ → ℕ → ℝ) (i j k l : ℕ) : ℝ :=
  if i = j then
    if k ≤ i ∧ l = k then m i k else 0
  else if i < j then
    if k ≤ i ∧ l = k then m j k
    else if k = i ∧ i + 1 ≤ l ∧ l ≤ j - 1 then m j l
    else if k < i ∧ l = j then m i k - m j k
    else if k = i ∧ l = j then m i i - ∑ r ∈ Finset.Ico i j, m j r
    else 0
  else 0

/-- Unfolding formula for `simpleMannPlan`. -/
theorem simpleMannPlan_def (m : ℕ → ℕ → ℝ) (i j k l : ℕ) :
    simpleMannPlan m i j k l =
      if i = j then
        if k ≤ i ∧ l = k then m i k else 0
      else if i < j then
        if k ≤ i ∧ l = k then m j k
        else if k = i ∧ i + 1 ≤ l ∧ l ≤ j - 1 then m j l
        else if k < i ∧ l = j then m i k - m j k
        else if k = i ∧ l = j then m i i - ∑ r ∈ Finset.Ico i j, m j r
        else 0
      else 0 := rfl

private lemma simpleMannPlan_eq_of_eq {i k l : ℕ} (m : ℕ → ℕ → ℝ) :
    simpleMannPlan m i i k l = if k ≤ i ∧ l = k then m i k else 0 := by
  simp [simpleMannPlan]

private lemma simpleMannPlan_eq_of_lt {i j : ℕ} (hij : i < j) (m : ℕ → ℕ → ℝ) (k l : ℕ) :
    simpleMannPlan m i j k l =
      if k ≤ i ∧ l = k then m j k
      else if k = i ∧ i + 1 ≤ l ∧ l ≤ j - 1 then m j l
      else if k < i ∧ l = j then m i k - m j k
      else if k = i ∧ l = j then m i i - ∑ r ∈ Finset.Ico i j, m j r
      else 0 := by
  simp [simpleMannPlan, hij.ne, hij]

private lemma simpleMannPlan_of_eq_diag {i k : ℕ} (hk : k ≤ i) (m : ℕ → ℕ → ℝ) :
    simpleMannPlan m i i k k = m i k := by
  simp [simpleMannPlan, hk]

private lemma simpleMannPlan_of_eq_ne {i k l : ℕ} (hlk : l ≠ k) (m : ℕ → ℕ → ℝ) :
    simpleMannPlan m i i k l = 0 := by
  simp [simpleMannPlan, hlk]

private lemma simpleMannPlan_of_lt_diag {i j k : ℕ} (hij : i < j) (hk : k ≤ i) (m : ℕ → ℕ → ℝ) :
    simpleMannPlan m i j k k = m j k := by
  simp [simpleMannPlan, hij.ne, hij, hk]

private lemma simpleMannPlan_of_lt_mid {i j l : ℕ} (hij : i < j) (hil : i + 1 ≤ l)
    (hlj : l ≤ j - 1) (m : ℕ → ℕ → ℝ) :
    simpleMannPlan m i j i l = m j l := by
  rw [simpleMannPlan_eq_of_lt hij]
  split_ifs <;> first | exfalso; omega | rfl

private lemma simpleMannPlan_of_lt_last_col {i j k : ℕ} (hij : i < j) (hki : k < i)
    (m : ℕ → ℕ → ℝ) :
    simpleMannPlan m i j k j = m i k - m j k := by
  rw [simpleMannPlan_eq_of_lt hij]
  split_ifs <;> first | exfalso; omega | rfl

private lemma simpleMannPlan_of_lt_corner {i j : ℕ} (hij : i < j) (m : ℕ → ℕ → ℝ) :
    simpleMannPlan m i j i j = m i i - ∑ r ∈ Finset.Ico i j, m j r := by
  rw [simpleMannPlan_eq_of_lt hij]
  split_ifs <;> first | exfalso; omega | rfl

private lemma simpleMannPlan_of_lt_zero {i j k l : ℕ} (hij : i < j)
    (h1 : ¬(k ≤ i ∧ l = k)) (h2 : ¬(k = i ∧ i + 1 ≤ l ∧ l ≤ j - 1))
    (h3 : ¬(k < i ∧ l = j)) (h4 : ¬(k = i ∧ l = j)) (m : ℕ → ℕ → ℝ) :
    simpleMannPlan m i j k l = 0 := by
  rw [simpleMannPlan_eq_of_lt hij]
  split_ifs; rfl

private lemma simpleMannPlan_row_sum_of_coeffs {N : ℕ} {m : ℕ → ℕ → ℝ} (_hm : IsMannCoeffs N m)
    {i j k : ℕ} (hij : i ≤ j) (hj : j ≤ N) (hk : k ≤ i) :
    ∑ l ∈ Finset.range (j + 1), simpleMannPlan m i j k l = m i k := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · simp only [simpleMannPlan_eq_of_eq, hk, true_and]
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk; simp [hlk]
    · intro hnk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnk
  · rcases lt_or_eq_of_le hk with hki | rfl
    · have hsplit : Finset.range (j + 1) =
          insert k (insert j (((Finset.range (j + 1)).erase j).erase k)) := by
        ext r; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_range]; omega
      rw [hsplit, Finset.sum_insert, Finset.sum_insert]
      · have hrest :
            ∑ r ∈ ((Finset.range (j + 1)).erase j).erase k, simpleMannPlan m i j k r = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          simp only [Finset.mem_erase] at hr
          exact simpleMannPlan_of_lt_zero hlt (by omega) (by omega) (by omega) (by omega) m
        rw [hrest, add_zero, simpleMannPlan_of_lt_diag hlt hki.le,
          simpleMannPlan_of_lt_last_col hlt hki]
        ring
      · simp
      · simp [Finset.mem_insert, Finset.mem_erase, (hki.trans hlt).ne]
    · have hsplit :
          (∑ l ∈ Finset.range (j + 1), simpleMannPlan m k j k l) =
            simpleMannPlan m k j k j + ∑ l ∈ Finset.Ico k j, simpleMannPlan m k j k l := by
        rw [Finset.sum_range_succ, add_comm]; congr 1
        have hsub : Finset.Ico k j ⊆ Finset.range j := fun r hr ↦ by
          rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega
        rw [← Finset.sum_subset hsub]
        intro r hr hnr; rw [Finset.mem_range] at hr; rw [Finset.mem_Ico] at hnr
        exact simpleMannPlan_of_lt_zero hlt (by omega) (by omega) (by omega) (by omega) m
      rw [hsplit]
      have hsum_ico :
          ∑ l ∈ Finset.Ico k j, simpleMannPlan m k j k l = ∑ l ∈ Finset.Ico k j, m j l := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [Finset.mem_Ico] at hl
        rcases eq_or_lt_of_le hl.1 with rfl | hkl
        · simp [simpleMannPlan_eq_of_lt hlt]
        · exact simpleMannPlan_of_lt_mid hlt (by omega) (by omega) m
      rw [hsum_ico, simpleMannPlan_of_lt_corner hlt]
      exact sub_add_cancel _ _

private lemma simpleMannPlan_col_sum_of_coeffs {N : ℕ} {m : ℕ → ℕ → ℝ} (hm : IsMannCoeffs N m)
    {i j l : ℕ} (hij : i ≤ j) (hj : j ≤ N) (hl : l ≤ j) :
    ∑ k ∈ Finset.range (i + 1), simpleMannPlan m i j k l = m j l := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · simp only [simpleMannPlan_eq_of_eq]
    rw [Finset.sum_eq_single l]
    · simp [hl]
    · intro k _ hkl; simp [Ne.symm hkl]
    · intro hnl; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)) hnl
  · rcases lt_or_eq_of_le hl with hlj | hlj_eq
    · rcases lt_trichotomy l i with hli | hli_eq | hil
      · rw [Finset.sum_eq_single l]
        · exact simpleMannPlan_of_lt_diag hlt hli.le m
        · intro k _ hkl
          exact simpleMannPlan_of_lt_zero hlt (by omega) (by omega) (by omega) (by omega) m
        · intro hnl; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hli.le)) hnl
      · subst hli_eq
        rw [Finset.sum_eq_single l]
        · simp [simpleMannPlan_eq_of_lt hlt]
        · intro k _ hkl
          exact simpleMannPlan_of_lt_zero hlt (by omega) (by omega) (by omega) (by omega) m
        · intro hnl; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self l)) hnl
      · rw [Finset.sum_eq_single i]
        · exact simpleMannPlan_of_lt_mid hlt (by omega) (by omega) m
        · intro k _ hki
          exact simpleMannPlan_of_lt_zero hlt (by omega) (by omega) (by omega) (by omega) m
        · intro hni; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) hni
    · rw [hlj_eq, Finset.sum_range_succ]
      have hlt_sum : ∑ k ∈ Finset.range i, simpleMannPlan m i j k j =
          ∑ k ∈ Finset.range i, (m i k - m j k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hki := Finset.mem_range.mp hk
        exact simpleMannPlan_of_lt_last_col hlt hki m
      rw [hlt_sum, Finset.sum_sub_distrib, simpleMannPlan_of_lt_corner hlt]
      have hmi : (∑ k ∈ Finset.range i, m i k) + m i i = 1 := by
        rw [← Finset.sum_range_succ]; exact hm.sum_eq_one (hlt.le.trans hj)
      have h1 := Finset.sum_range_add_sum_Ico (fun r ↦ m j r) hlt.le
      have h2 := hm.sum_eq_one hj
      rw [Finset.sum_range_succ] at h2
      linarith

/-- Under `IsMannCoeffs`, `IsMonotoneMann`, and `IsSimpleOTMann`, the explicit array
`simpleMannPlan m i j` is a valid transport plan (`IsMannPlan m i j`) for all `0 ≤ i ≤ j ≤ N`. -/
theorem isMannPlan_simpleMannPlan {N : ℕ} {m : ℕ → ℕ → ℝ} (hm : IsMannCoeffs N m)
    (hmono : IsMonotoneMann N m) (hsim : IsSimpleOTMann N m) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    IsMannPlan m i j (simpleMannPlan m i j) := by
  rw [isMannPlan_iff]
  refine ⟨fun k hk l hl ↦ ?_,
    fun _ hk ↦ simpleMannPlan_row_sum_of_coeffs hm hij hj hk,
    fun _ hl ↦ simpleMannPlan_col_sum_of_coeffs hm hij hj hl⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · simp only [simpleMannPlan_eq_of_eq]; split_ifs
    · exact hm.nonneg hj hk
    · exact le_rfl
  · simp only [simpleMannPlan_eq_of_lt hlt]
    split_ifs with h1 h2 h3 h4
    · exact hm.nonneg hj (hk.trans hlt.le)
    · exact hm.nonneg hj (by omega)
    · exact sub_nonneg.mpr (hmono.le_of_le (le_of_lt h3.1) hlt.le hj)
    · exact sub_nonneg.mpr (hsim.sum_Ico_le hlt hj)
    · exact le_rfl

/-- Explicit 3-sum cost expansion of `simpleMannPlan m i j` against any zero-diagonal cost
`c : ℕ → ℕ → ℝ` for `0 ≤ i < j`. -/
theorem sum_simpleMannPlan_mul_eq (m : ℕ → ℕ → ℝ) {i j : ℕ} (hij : i < j) (c : ℕ → ℕ → ℝ)
    (hc_diag : ∀ k ≤ i, c k k = 0) :
    (∑ k ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1), simpleMannPlan m i j k l * c k l) =
      (∑ k ∈ Finset.Ico (i + 1) j, m j k * c i k) +
        (m i i - ∑ k ∈ Finset.Ico i j, m j k) * c i j +
        ∑ k ∈ Finset.range i, (m i k - m j k) * c k j := by
  rw [Finset.sum_range_succ]
  have hrow_lt : ∀ k ∈ Finset.range i,
      (∑ l ∈ Finset.range (j + 1), simpleMannPlan m i j k l * c k l) = (m i k - m j k) * c k j := by
    intro k hk
    have hki := Finset.mem_range.mp hk
    rw [Finset.sum_range_succ]
    have h1 : ∑ l ∈ Finset.range j, simpleMannPlan m i j k l * c k l = 0 := by
      rw [Finset.sum_eq_single k]
      · simp [simpleMannPlan_eq_of_lt hij, hc_diag k hki.le]
      · intro l hl hlk
        have hlj := Finset.mem_range.mp hl
        rw [simpleMannPlan_of_lt_zero hij (by omega) (by omega) (by omega) (by omega), zero_mul]
      · intro hnk
        exact absurd (Finset.mem_range.mpr (hki.trans hij)) hnk
    rw [h1, zero_add, simpleMannPlan_of_lt_last_col hij hki]
  have hrow_i :
      (∑ l ∈ Finset.range (j + 1), simpleMannPlan m i j i l * c i l) =
        (∑ k ∈ Finset.Ico (i + 1) j, m j k * c i k) +
          (m i i - ∑ k ∈ Finset.Ico i j, m j k) * c i j := by
    rw [Finset.sum_range_succ]; congr 1
    · have hsub : Finset.Ico (i + 1) j ⊆ Finset.range j := fun r hr ↦ by
        rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [Finset.mem_Ico] at hl
        rw [simpleMannPlan_of_lt_mid hij hl.1 (by omega)]
      · intro l hl hnl
        rw [Finset.mem_range] at hl; rw [Finset.mem_Ico] at hnl
        rcases eq_or_lt_of_le (Nat.not_lt.mp fun hlt' ↦ hnl ⟨hlt', hl⟩) with rfl | hli
        · simp [hc_diag l le_rfl]
        · rw [simpleMannPlan_of_lt_zero hij (by omega) (by omega) (by omega) (by omega), zero_mul]
    · rw [simpleMannPlan_of_lt_corner hij]
  rw [Finset.sum_congr rfl hrow_lt, hrow_i]
  ring

/-! ### 3. Difference plans `Δ z^{i, j}` and `Δ^2 z^{i, j}` -/

/-- First row-difference of the simple transport plan:
`Δ z^{i, j}_{k, l} = ∑_{s=k}^i (z^{i, j}_{s, l} - z^{i - 1, j}_{s, l})`. -/
@[expose] def deltaSimplePlan (m : ℕ → ℕ → ℝ) (i j k l : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc k i, (simpleMannPlan m i j s l - simpleMannPlan m (i - 1) j s l)

/-- Unfolding formula for `deltaSimplePlan`. -/
theorem deltaSimplePlan_def (m : ℕ → ℕ → ℝ) (i j k l : ℕ) :
    deltaSimplePlan m i j k l =
      ∑ s ∈ Finset.Icc k i, (simpleMannPlan m i j s l - simpleMannPlan m (i - 1) j s l) := rfl

/-- Second consecutive difference of the simple transport plan:
`Δ^2 z^{i, j}_{k, l} = ∑_{t=l}^j (Δ z^{i, j}_{k, t} - Δ z^{i, j - 1}_{k, t})`. -/
@[expose] def delta2SimplePlan (m : ℕ → ℕ → ℝ) (i j k l : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc l j, (deltaSimplePlan m i j k t - deltaSimplePlan m i (j - 1) k t)

/-- Unfolding formula for `delta2SimplePlan`. -/
theorem delta2SimplePlan_def (m : ℕ → ℕ → ℝ) (i j k l : ℕ) :
    delta2SimplePlan m i j k l =
      ∑ t ∈ Finset.Icc l j, (deltaSimplePlan m i j k t - deltaSimplePlan m i (j - 1) k t) := rfl

private lemma simpleMannPlan_top_zero {i j l : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (m : ℕ → ℕ → ℝ) :
    simpleMannPlan m (i - 1) j i l = 0 := by
  have him : i - 1 < j := by omega
  exact simpleMannPlan_of_lt_zero him (by omega) (by omega) (by omega) (by omega) m

private lemma sum_simpleMannPlan_Icc_eq_col_sum {N : ℕ} {m : ℕ → ℕ → ℝ} (hm : IsMannCoeffs N m)
    {i j l : ℕ} (hij : i ≤ j) (hj : j ≤ N) (hl : l ≤ j) :
    ∑ s ∈ Finset.Icc 0 i, simpleMannPlan m i j s l = m j l := by
  have h0 : Finset.Icc 0 i = Finset.range (i + 1) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rw [h0]
  exact simpleMannPlan_col_sum_of_coeffs hm hij hj hl

private lemma sum_simpleMannPlan_Icc_top_eq {i j k : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j)
    (hki : k ≤ i - 1) (m : ℕ → ℕ → ℝ) :
    ∑ s ∈ Finset.Icc k i, simpleMannPlan m i j s j =
      (∑ s ∈ Finset.Ico k i, m i s) + m i i - ∑ t ∈ Finset.Ico k j, m j t := by
  have hsplit : Finset.Icc k i = insert i (Finset.Ico k i) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
  rcases eq_or_lt_of_le hij with rfl | hlt
  · have hsum_ico : ∑ s ∈ Finset.Ico k i, simpleMannPlan m i i s i = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        rw [Finset.mem_Ico] at hs
        exact simpleMannPlan_of_eq_ne (by omega) m
    rw [hsum_ico, add_zero, simpleMannPlan_of_eq_diag le_rfl]
    ring
  · have hsum_ico : ∑ s ∈ Finset.Ico k i, simpleMannPlan m i j s j =
        ∑ s ∈ Finset.Ico k i, (m i s - m j s) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_Ico] at hs
      exact simpleMannPlan_of_lt_last_col hlt hs.2 m
    rw [hsum_ico, simpleMannPlan_of_lt_corner hlt, Finset.sum_sub_distrib]
    have hconsec := Finset.sum_Ico_consecutive (fun t ↦ m j t) (by omega : k ≤ i) hlt.le
    linarith

private lemma sum_Ico_diff_add_diag_eq {N : ℕ} {m : ℕ → ℕ → ℝ} (hm : IsMannCoeffs N m)
    {i k : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N) (hki : k ≤ i) :
    (∑ s ∈ Finset.Ico k i, (m i s - m (i - 1) s)) + m i i =
      ∑ s ∈ Finset.range k, (m (i - 1) s - m i s) := by
  have h1 : ∑ s ∈ Finset.range i, m (i - 1) s = 1 := by
    have h := hm.sum_eq_one (by omega : i - 1 ≤ N)
    rwa [show i - 1 + 1 = i by omega] at h
  have h2 : (∑ s ∈ Finset.range i, m i s) + m i i = 1 := by
    rw [← Finset.sum_range_succ]; exact hm.sum_eq_one hiN
  have hs1 := Finset.sum_range_add_sum_Ico (fun s ↦ m (i - 1) s) hki
  have hs2 := Finset.sum_range_add_sum_Ico (fun s ↦ m i s) hki
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  linarith

private lemma deltaSimplePlan_eq_cases {N : ℕ} {m : ℕ → ℕ → ℝ} (hm : IsMannCoeffs N m)
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N) (k l : ℕ) :
    deltaSimplePlan m i j k l =
      if k = i ∧ l = j then m i i - ∑ t ∈ Finset.Ico i j, m j t
      else if 1 ≤ k ∧ k ≤ i - 1 ∧ l = j then
        (∑ s ∈ Finset.Ico k i, (m i s - m (i - 1) s)) + m i i
      else if k = i ∧ i ≤ l ∧ l ≤ j - 1 then m j l
      else 0 := by
  by_cases hA : k = i ∧ l = j
  · rcases hA with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, deltaSimplePlan_def, Finset.Icc_self, Finset.sum_singleton,
      simpleMannPlan_top_zero hi1 hij, sub_zero]
    rcases eq_or_lt_of_le hij with rfl | hlt_ij
    · simp [simpleMannPlan_eq_of_eq]
    · exact simpleMannPlan_of_lt_corner hlt_ij m
  · by_cases hB : 1 ≤ k ∧ k ≤ i - 1 ∧ l = j
    · rcases hB with ⟨hk1, hki, hlj_eq⟩
      subst hlj_eq
      simp only [hk1, hki, and_self, ↓reduceIte, deltaSimplePlan_def, Finset.sum_sub_distrib]
      rw [sum_simpleMannPlan_Icc_top_eq hi1 hij hki]
      have hsub : Finset.Icc k i = insert i (Finset.Icc k (i - 1)) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        simpleMannPlan_top_zero hi1 hij, zero_add]
      rcases eq_or_lt_of_le hki with hkeq | hklt
      · rw [hkeq]
        have him : i - 1 < l := by omega
        simp only [Finset.Icc_self, Finset.sum_singleton]
        have hico1 : Finset.Ico (i - 1) i = {i - 1} := by
          ext s; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hico1, Finset.sum_singleton, simpleMannPlan_of_lt_corner him]
        simp [show i - 1 ≠ i by omega]
        ring
      · rw [sum_simpleMannPlan_Icc_top_eq (by omega) (by omega) (by omega)]
        have hico : Finset.Ico k i = insert (i - 1) (Finset.Ico k (i - 1)) := by
          ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have h1 := Finset.sum_insert (s := Finset.Ico k (i - 1)) (a := i - 1)
          (f := fun x ↦ m i x) (by simp only [Finset.mem_Ico]; omega)
        have h2 := Finset.sum_insert (s := Finset.Ico k (i - 1)) (a := i - 1)
          (f := fun x ↦ m (i - 1) x) (by simp only [Finset.mem_Ico]; omega)
        rw [hico, h1, h2]
        simp [show k ≠ i by omega]
        ring
    · by_cases hC : k = i ∧ i ≤ l ∧ l ≤ j - 1
      · rcases hC with ⟨hki_eq, hil, hlj⟩
        subst hki_eq
        have hlt_ij : k < j := by omega
        simp only [hB, hil, hlj, and_self, true_and, ↓reduceIte,
          deltaSimplePlan_def, Finset.Icc_self, Finset.sum_singleton,
          simpleMannPlan_top_zero hi1 hij, sub_zero]
        rcases eq_or_lt_of_le hil with rfl | hlt_kl
        · simp [simpleMannPlan_eq_of_lt hlt_ij, hlt_ij.ne]
        · rw [simpleMannPlan_of_lt_mid hlt_ij (by omega) hlj]
          symm; rw [ite_eq_right_iff]; intro h; omega
      · simp only [hA, hB, hC, ↓reduceIte]
        by_cases hki : k ≤ i
        · by_cases hlj : l ≤ j
          · rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk1
            · simp only [deltaSimplePlan_def, Finset.sum_sub_distrib]
              rw [sum_simpleMannPlan_Icc_eq_col_sum hm hij hj hlj]
              have hsub : Finset.Icc 0 i = insert i (Finset.Icc 0 (i - 1)) := by
                ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hsub, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
                simpleMannPlan_top_zero hi1 hij, zero_add,
                sum_simpleMannPlan_Icc_eq_col_sum hm (by omega) hj hlj, sub_self]
            · have hlj' : l < j := by omega
              rcases eq_or_lt_of_le hki with hki_eq | hki_lt
              · rw [hki_eq]
                simp only [deltaSimplePlan_def, Finset.Icc_self, Finset.sum_singleton,
                  simpleMannPlan_top_zero hi1 hij, sub_zero]
                rcases eq_or_lt_of_le hij with rfl | hlt_ij
                · exact simpleMannPlan_of_eq_ne (by omega) m
                · exact simpleMannPlan_of_lt_zero hlt_ij
                    (by omega) (by omega) (by omega) (by omega) m
              · have hsub : Finset.Icc k i = insert i (Finset.Icc k (i - 1)) := by
                  ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                simp only [deltaSimplePlan_def]
                rw [hsub, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
                  simpleMannPlan_top_zero hi1 hij, sub_zero]
                have him : i - 1 < j := by omega
                by_cases hil : i ≤ l
                · have hlt_ij : i < j := lt_of_le_of_lt hil hlj'
                  have htop_i : simpleMannPlan m i j i l = m j l := by
                    rcases eq_or_lt_of_le hil with rfl | hlt_il
                    · simp [simpleMannPlan_eq_of_lt hlt_ij]
                    · exact simpleMannPlan_of_lt_mid hlt_ij (by omega) (by omega) m
                  have hrest : ∑ s ∈ Finset.Icc k (i - 1),
                      (simpleMannPlan m i j s l - simpleMannPlan m (i - 1) j s l) = -m j l := by
                    have hsub2 : Finset.Icc k (i - 1) = insert (i - 1) (Finset.Ico k (i - 1)) := by
                      ext s; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
                    rw [hsub2, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
                    have hlast : simpleMannPlan m i j (i - 1) l -
                        simpleMannPlan m (i - 1) j (i - 1) l = -m j l := by
                      rw [simpleMannPlan_of_lt_zero hlt_ij
                            (by omega) (by omega) (by omega) (by omega),
                        simpleMannPlan_of_lt_mid him (by omega) (by omega), zero_sub]
                    have hprev : ∑ s ∈ Finset.Ico k (i - 1),
                        (simpleMannPlan m i j s l - simpleMannPlan m (i - 1) j s l) = 0 := by
                      refine Finset.sum_eq_zero fun s hs ↦ ?_
                      rw [Finset.mem_Ico] at hs
                      rw [simpleMannPlan_of_lt_zero hlt_ij
                            (by omega) (by omega) (by omega) (by omega),
                        simpleMannPlan_of_lt_zero him
                            (by omega) (by omega) (by omega) (by omega), sub_self]
                    rw [hlast, hprev, add_zero]
                  rw [htop_i, hrest, add_neg_cancel]
                · rcases eq_or_lt_of_le hij with rfl | hlt_ij
                  · rw [simpleMannPlan_of_eq_ne (by omega), zero_add]
                    refine Finset.sum_eq_zero fun s hs ↦ ?_
                    rw [Finset.mem_Icc] at hs
                    rcases hs with ⟨hs1, hs2⟩
                    by_cases hls : l = s
                    · subst hls
                      rw [simpleMannPlan_of_eq_diag (by omega),
                        simpleMannPlan_of_lt_diag him hs2, sub_self]
                    · rw [simpleMannPlan_of_eq_ne hls,
                        simpleMannPlan_of_lt_zero him
                          (by omega) (by omega) (by omega) (by omega), sub_self]
                  · rw [simpleMannPlan_of_lt_zero hlt_ij
                          (by omega) (by omega) (by omega) (by omega), zero_add]
                    refine Finset.sum_eq_zero fun s hs ↦ ?_
                    rw [Finset.mem_Icc] at hs
                    rcases hs with ⟨hs1, hs2⟩
                    by_cases hls : l = s
                    · subst hls
                      rw [simpleMannPlan_of_lt_diag hlt_ij (by omega),
                        simpleMannPlan_of_lt_diag him hs2, sub_self]
                    · rw [simpleMannPlan_of_lt_zero hlt_ij
                          (by omega) (by omega) (by omega) (by omega),
                        simpleMannPlan_of_lt_zero him
                          (by omega) (by omega) (by omega) (by omega), sub_self]
          · rw [deltaSimplePlan_def]; refine Finset.sum_eq_zero fun s hs ↦ ?_
            rw [Finset.mem_Icc] at hs
            have him : i - 1 < j := by omega
            rcases eq_or_lt_of_le hij with rfl | hlt_ij
            · rw [simpleMannPlan_of_eq_ne (by omega),
                simpleMannPlan_of_lt_zero him (by omega) (by omega) (by omega) (by omega), sub_self]
            · rw [simpleMannPlan_of_lt_zero hlt_ij (by omega) (by omega) (by omega) (by omega),
                simpleMannPlan_of_lt_zero him (by omega) (by omega) (by omega) (by omega), sub_self]
        · rw [deltaSimplePlan_def, Finset.Icc_eq_empty hki, Finset.sum_empty]

/-- Exact piecewise characterization of the second consecutive difference plan
`delta2SimplePlan m i j k l` (`Δ^2 z^{i, j}_{k, l}`) for `1 ≤ i < j ≤ N`. -/
theorem delta2SimplePlan_eq_cases {N : ℕ} {m : ℕ → ℕ → ℝ} (hm : IsMannCoeffs N m)
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hj : j ≤ N) (k l : ℕ) :
    delta2SimplePlan m i j k l =
      if k = i ∧ i ≤ l ∧ l ≤ j - 1 then ∑ t ∈ Finset.Ico i l, (m (j - 1) t - m j t)
      else if 1 ≤ k ∧ k ≤ i - 1 ∧ l = j then
        (∑ s ∈ Finset.Ico k i, (m i s - m (i - 1) s)) + m i i
      else if k = i ∧ l = j then m i i - ∑ t ∈ Finset.Ico i j, m j t
      else 0 := by
  have hij_m : i ≤ j - 1 := by omega
  have hj_m : j - 1 ≤ N := by omega
  have hdel_j := deltaSimplePlan_eq_cases hm hi1 hij.le hj k
  have hdel_jm := deltaSimplePlan_eq_cases hm hi1 hij_m hj_m k
  by_cases hlj : l ≤ j
  · rcases lt_or_eq_of_le hlj with hlt_l | hlj_eq
    · have hsplit : Finset.Icc l j = insert j (Finset.Icc l (j - 1)) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [delta2SimplePlan_def, hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have htop_jm : deltaSimplePlan m i (j - 1) k j = 0 := by
        rw [hdel_jm]; split_ifs with c1 c2 c3 <;> first | exfalso; omega | rfl
      rw [htop_jm, sub_zero]
      by_cases hki : k = i
      · subst hki
        have htop_j : deltaSimplePlan m k j k j = m k k - ∑ t ∈ Finset.Ico k j, m j t := by
          rw [hdel_j]; simp
        by_cases hkl : k ≤ l
        · have hsum_j : ∑ t ∈ Finset.Icc l (j - 1), deltaSimplePlan m k j k t =
              ∑ t ∈ Finset.Icc l (j - 1), m j t := by
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            rw [Finset.mem_Icc] at ht
            rw [hdel_j]; split_ifs with c1 c2 c3 <;> first | exfalso; omega | rfl
          have hsum_jm : ∑ t ∈ Finset.Icc l (j - 1), deltaSimplePlan m k (j - 1) k t =
              m k k - ∑ t ∈ Finset.Ico k l, m (j - 1) t := by
            have hsub2 : Finset.Icc l (j - 1) = insert (j - 1) (Finset.Ico l (j - 1)) := by
              ext t; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
            rw [hsub2, Finset.sum_insert (by simp), hdel_jm]
            simp only [true_and, ↓reduceIte]
            have hmid : ∑ t ∈ Finset.Ico l (j - 1), deltaSimplePlan m k (j - 1) k t =
                ∑ t ∈ Finset.Ico l (j - 1), m (j - 1) t := by
              refine Finset.sum_congr rfl fun t ht ↦ ?_
              rw [Finset.mem_Ico] at ht
              rw [hdel_jm]; split_ifs with c1 c2 c3 <;> first | exfalso; omega | rfl
            rw [hmid, ← Finset.sum_Ico_consecutive (m (j - 1)) hkl (by omega : l ≤ j - 1)]
            ring
          rw [Finset.sum_sub_distrib, hsum_j, hsum_jm, htop_j]
          have hico_j : Finset.Ico k j = Finset.Ico k l ∪ Finset.Icc l (j - 1) := by
            ext t; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega
          have hdisj : Disjoint (Finset.Ico k l) (Finset.Icc l (j - 1)) := by
            rw [Finset.disjoint_left]; intro t ht1 ht2
            rw [Finset.mem_Ico] at ht1; rw [Finset.mem_Icc] at ht2; omega
          rw [hico_j, Finset.sum_union hdisj, Finset.sum_sub_distrib]
          simp only [hkl, show l ≤ j - 1 by omega, and_self, ↓reduceIte]; ring
        · have hsub2 : Finset.Icc l (j - 1) = Finset.Ico l k ∪ Finset.Icc k (j - 1) := by
            ext t; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
          have hdisj : Disjoint (Finset.Ico l k) (Finset.Icc k (j - 1)) := by
            rw [Finset.disjoint_left]; intro t ht1 ht2
            rw [Finset.mem_Ico] at ht1; rw [Finset.mem_Icc] at ht2; omega
          have hsum_j : ∑ t ∈ Finset.Icc l (j - 1), deltaSimplePlan m k j k t =
              ∑ t ∈ Finset.Ico k j, m j t := by
            rw [hsub2, Finset.sum_union hdisj]
            have hzero : ∑ t ∈ Finset.Ico l k, deltaSimplePlan m k j k t = 0 := by
              refine Finset.sum_eq_zero fun t ht ↦ ?_
              rw [Finset.mem_Ico] at ht; rw [hdel_j]
              split_ifs with c1 c2 c3 <;> first | exfalso; omega | rfl
            have hpos : ∑ t ∈ Finset.Icc k (j - 1), deltaSimplePlan m k j k t =
                ∑ t ∈ Finset.Ico k j, m j t := by
              have hico_eq : Finset.Icc k (j - 1) = Finset.Ico k j := by
                ext t; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
              rw [hico_eq]; refine Finset.sum_congr rfl fun t ht ↦ ?_
              rw [Finset.mem_Ico] at ht; rw [hdel_j]
              split_ifs with c1 c2 c3 <;> first | exfalso; omega | rfl
            rw [hzero, zero_add, hpos]
          have hsum_jm : ∑ t ∈ Finset.Icc l (j - 1), deltaSimplePlan m k (j - 1) k t = m k k := by
            rw [hsub2, Finset.sum_union hdisj]
            have hzero : ∑ t ∈ Finset.Ico l k, deltaSimplePlan m k (j - 1) k t = 0 := by
              refine Finset.sum_eq_zero fun t ht ↦ ?_
              rw [Finset.mem_Ico] at ht; rw [hdel_jm]
              split_ifs with c1 c2 c3 <;> first | exfalso; omega | rfl
            have hsub3 : Finset.Icc k (j - 1) = insert (j - 1) (Finset.Ico k (j - 1)) := by
              ext t; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
            rw [hzero, zero_add, hsub3, Finset.sum_insert (by simp), hdel_jm]
            simp only [true_and, ↓reduceIte]
            have hmid : ∑ t ∈ Finset.Ico k (j - 1), deltaSimplePlan m k (j - 1) k t =
                ∑ t ∈ Finset.Ico k (j - 1), m (j - 1) t := by
              refine Finset.sum_congr rfl fun t ht ↦ ?_
              rw [Finset.mem_Ico] at ht; rw [hdel_jm]
              split_ifs with c1 c2 c3 <;> first | exfalso; omega | rfl
            rw [hmid]; ring
          rw [Finset.sum_sub_distrib, hsum_j, hsum_jm, htop_j]
          simp only [hkl, hlt_l.ne, false_and, and_false, ↓reduceIte]; ring
      · have htop_j : deltaSimplePlan m i j k j =
            if 1 ≤ k ∧ k ≤ i - 1 then (∑ s ∈ Finset.Ico k i, (m i s - m (i - 1) s)) + m i i
            else 0 := by
          rw [hdel_j]; split_ifs with c1 c2 c3 <;> first | exfalso; omega | rfl
        have hsum_j : ∑ t ∈ Finset.Icc l (j - 1), deltaSimplePlan m i j k t = 0 := by
          refine Finset.sum_eq_zero fun t ht ↦ ?_
          rw [Finset.mem_Icc] at ht; rw [hdel_j]
          split_ifs with c1 c2 c3 <;> first | exfalso; omega | rfl
        have hsum_jm : ∑ t ∈ Finset.Icc l (j - 1), deltaSimplePlan m i (j - 1) k t =
            if 1 ≤ k ∧ k ≤ i - 1 then (∑ s ∈ Finset.Ico k i, (m i s - m (i - 1) s)) + m i i
            else 0 := by
          have hsub2 : Finset.Icc l (j - 1) = insert (j - 1) (Finset.Ico l (j - 1)) := by
            ext t; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hsub2, Finset.sum_insert (by simp)]
          have hzero : ∑ t ∈ Finset.Ico l (j - 1), deltaSimplePlan m i (j - 1) k t = 0 := by
            refine Finset.sum_eq_zero fun t ht ↦ ?_
            rw [Finset.mem_Ico] at ht; rw [hdel_jm]
            split_ifs with c1 c2 c3 <;> first | exfalso; omega | rfl
          rw [hzero, add_zero, hdel_jm (j - 1)]
          split_ifs with c1 c2 c3 <;> first | exfalso; omega | rfl
        rw [Finset.sum_sub_distrib, hsum_j, hsum_jm, htop_j]
        simp only [hki, hlt_l.ne, false_and, and_false, ↓reduceIte]; ring
    · subst hlj_eq
      simp only [delta2SimplePlan_def, Finset.Icc_self, Finset.sum_singleton]
      have htop_jm : deltaSimplePlan m i (l - 1) k l = 0 := by
        rw [hdel_jm l]; split_ifs with c1 c2 c3 <;> first | exfalso; omega | rfl
      rw [htop_jm, sub_zero, hdel_j]
      simp only [and_true]
      split_ifs with c1 c2 c3 <;> first | exfalso; omega | rfl
  · rw [delta2SimplePlan_def, Finset.Icc_eq_empty hlj, Finset.sum_empty]
    split_ifs with c1 c2 c3 <;> first | exfalso; omega | rfl

/-- Nonnegativity of `delta2SimplePlan m i j k l` for `1 ≤ i < j ≤ N` and `1 ≤ k ≤ i, 1 ≤ l ≤ j`
under `IsMonotoneMann` and `IsSimpleOTMann`. -/
theorem delta2SimplePlan_nonneg {N : ℕ} {m : ℕ → ℕ → ℝ} (hm : IsMannCoeffs N m)
    (hmono : IsMonotoneMann N m) (hsim : IsSimpleOTMann N m) {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j)
    (hj : j ≤ N) (k l : ℕ) : 0 ≤ delta2SimplePlan m i j k l := by
  rw [delta2SimplePlan_eq_cases hm hi1 hij hj]
  split_ifs with h1 h2 h3
  · exact Finset.sum_nonneg fun t ht ↦ by
      rw [Finset.mem_Ico] at ht
      exact sub_nonneg.mpr (hmono.le_pred (by omega) hj)
  · rw [sum_Ico_diff_add_diag_eq hm hi1 (hij.le.trans hj) (by omega)]
    refine Finset.sum_nonneg fun s hs ↦ ?_
    have hsk := Finset.mem_range.mp hs
    exact sub_nonneg.mpr (hmono.le_pred (by omega) (hij.le.trans hj))
  · exact sub_nonneg.mpr (hsim.sum_Ico_le hij hj)
  · exact le_rfl

/-- Vanishing `delta2SimplePlan m i j k l = 0` whenever `l ≤ k` (in particular on the diagonal
`l = k`) for `1 ≤ i < j ≤ N`. -/
theorem delta2SimplePlan_eq_zero_of_le {N : ℕ} {m : ℕ → ℕ → ℝ} (hm : IsMannCoeffs N m) {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i < j) (hj : j ≤ N) {k l : ℕ} (hlk : l ≤ k) :
    delta2SimplePlan m i j k l = 0 := by
  rw [delta2SimplePlan_eq_cases hm hi1 hij hj]
  split_ifs with h1 h2 h3
  · rcases h1 with ⟨rfl, hil, _⟩
    have hkeq : l = k := by omega
    subst hkeq
    simp
  · omega
  · omega
  · rfl

/-! ### 4. Abel summation-by-parts and Proposition 1 -/

private lemma sum_Icc_one_eq_sum_range (m : ℕ) (g : ℕ → ℝ) :
    ∑ s ∈ Finset.Icc 1 (m + 1), g s = ∑ s ∈ Finset.range (m + 1), g (s + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ _ (m + 1),
      Finset.sum_range_succ _ m, add_assoc]

private lemma abel_sum_of_sum_eq_zero (n : ℕ) (a f : ℕ → ℝ)
    (h0 : ∑ s ∈ Finset.range (n + 1), a s = 0) :
    (∑ s ∈ Finset.range (n + 1), a s * f s) =
      ∑ k ∈ Finset.Icc 1 n, (∑ s ∈ Finset.Icc k n, a s) * (f k - f (k - 1)) := by
  cases n with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton] at h0 ⊢
    simp [h0]
  | succ m =>
    rw [Finset.sum_range_succ'] at h0
    have ha0 : a 0 = -∑ s ∈ Finset.Icc 1 (m + 1), a s := by
      rw [sum_Icc_one_eq_sum_range]; linarith
    rw [Finset.sum_range_succ', ha0]
    have h1 : (∑ s ∈ Finset.range (m + 1), a (s + 1) * f (s + 1)) +
        (-∑ s ∈ Finset.Icc 1 (m + 1), a s) * f 0 =
        ∑ s ∈ Finset.Icc 1 (m + 1), a s * (f s - f 0) := by
      rw [← sum_Icc_one_eq_sum_range m (fun s ↦ a s * f s), neg_mul, ← sub_eq_add_neg,
        Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [h1]
    have htele : ∀ s ∈ Finset.Icc 1 (m + 1),
        f s - f 0 = ∑ k ∈ Finset.Icc 1 s, (f k - f (k - 1)) := fun s hs ↦ by
      rw [Finset.mem_Icc] at hs
      induction s, hs.1 using Nat.le_induction with
      | base => simp
      | succ r hr ih =>
        have hsub : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsub, Finset.sum_insert (by simp), ← ih (by omega)]
        simp only [Nat.add_sub_cancel]
        ring
    rw [Finset.sum_congr rfl fun s hs ↦ by rw [htele s hs, Finset.mul_sum]]
    let S₁ := (Finset.Icc 1 (m + 1)).sigma fun s ↦ Finset.Icc 1 s
    let S₂ := (Finset.Icc 1 (m + 1)).sigma fun k ↦ Finset.Icc k (m + 1)
    have hlhs : (∑ s ∈ Finset.Icc 1 (m + 1), ∑ k ∈ Finset.Icc 1 s, a s * (f k - f (k - 1))) =
        ∑ p ∈ S₁, a p.1 * (f p.2 - f (p.2 - 1)) := by
      rw [Finset.sum_sigma]
    have hrhs :
        (∑ k ∈ Finset.Icc 1 (m + 1), (∑ s ∈ Finset.Icc k (m + 1), a s) * (f k - f (k - 1))) =
        ∑ q ∈ S₂, a q.2 * (f q.1 - f (q.1 - 1)) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_mul]
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨p1, p2⟩ hp
      dsimp only [S₁, S₂] at hp ⊢
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
      rcases hp with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; omega
    · intro p₁ _ p₂ _ heq
      have h1' := congrArg Sigma.fst heq
      have h2' := congrArg Sigma.snd heq
      ext <;> simp_all
    · rintro ⟨q1, q2⟩ hq
      refine ⟨⟨q2, q1⟩, ?_, rfl⟩
      dsimp only [S₁, S₂] at hq ⊢
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hq ⊢
      rcases hq with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · intro _ _; rfl

private lemma mannDeltaDist_eq_sum_deltaSimplePlan {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ}
    (hm : IsMannCoeffs N m) {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N)
    (hopt : ∀ a b : ℕ, a ≤ b → b ≤ j →
      mannOTDist m ℓ (a : ℤ) (b : ℤ) =
        ∑ s ∈ Finset.range (a + 1), ∑ t ∈ Finset.range (b + 1),
          simpleMannPlan m a b s t * (ℓ * mannOTDist m ℓ ((s : ℤ) - 1) ((t : ℤ) - 1))) :
    mannDeltaDist m ℓ (i : ℤ) (j : ℤ) =
      ∑ l ∈ Finset.range (j + 1), ∑ k ∈ Finset.Icc 1 i,
        deltaSimplePlan m i j k l * (ℓ * mannDeltaDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1)) := by
  have him : ((i : ℤ) - 1) = ((i - 1 : ℕ) : ℤ) := by omega
  rw [mannDeltaDist_def, him, hopt i j hij le_rfl, hopt (i - 1) j (by omega) le_rfl]
  have hzero_top : ∑ l ∈ Finset.range (j + 1),
      simpleMannPlan m (i - 1) j i l * (ℓ * mannOTDist m ℓ ((i : ℤ) - 1) ((l : ℤ) - 1)) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by rw [simpleMannPlan_top_zero hi1 hij]; ring
  have hpad : (∑ s ∈ Finset.range (i - 1 + 1), ∑ l ∈ Finset.range (j + 1),
        simpleMannPlan m (i - 1) j s l * (ℓ * mannOTDist m ℓ ((s : ℤ) - 1) ((l : ℤ) - 1))) =
      ∑ s ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
        simpleMannPlan m (i - 1) j s l * (ℓ * mannOTDist m ℓ ((s : ℤ) - 1) ((l : ℤ) - 1)) := by
    have hi_eq : i = (i - 1) + 1 := by omega
    have hstep : (∑ s ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
          simpleMannPlan m (i - 1) j s l * (ℓ * mannOTDist m ℓ ((s : ℤ) - 1) ((l : ℤ) - 1))) =
        (∑ s ∈ Finset.range i, ∑ l ∈ Finset.range (j + 1),
          simpleMannPlan m (i - 1) j s l * (ℓ * mannOTDist m ℓ ((s : ℤ) - 1) ((l : ℤ) - 1))) +
        ∑ l ∈ Finset.range (j + 1),
          simpleMannPlan m (i - 1) j i l * (ℓ * mannOTDist m ℓ ((i : ℤ) - 1) ((l : ℤ) - 1)) :=
      Finset.sum_range_succ _ i
    rw [hstep, hzero_top, add_zero, ← hi_eq]
  rw [hpad, Finset.sum_comm, Finset.sum_comm (s := Finset.range (i + 1)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlj : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [← Finset.sum_sub_distrib]
  have hsum0 : ∑ s ∈ Finset.range (i + 1),
      (simpleMannPlan m i j s l - simpleMannPlan m (i - 1) j s l) = 0 := by
    have hicc_eq : Finset.range (i + 1) = Finset.Icc 0 i := by
      ext s; simp only [Finset.mem_range, Finset.mem_Icc]; omega
    rw [Finset.sum_sub_distrib, hicc_eq, sum_simpleMannPlan_Icc_eq_col_sum hm hij hj hlj]
    have hsub : Finset.Icc 0 i = insert i (Finset.Icc 0 (i - 1)) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsub, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      simpleMannPlan_top_zero hi1 hij, zero_add,
      sum_simpleMannPlan_Icc_eq_col_sum hm (by omega) hj hlj, sub_self]
  have h1 : (∑ s ∈ Finset.range (i + 1),
        (simpleMannPlan m i j s l * (ℓ * mannOTDist m ℓ ((s : ℤ) - 1) ((l : ℤ) - 1)) -
          simpleMannPlan m (i - 1) j s l * (ℓ * mannOTDist m ℓ ((s : ℤ) - 1) ((l : ℤ) - 1)))) =
      ∑ s ∈ Finset.range (i + 1),
        (simpleMannPlan m i j s l - simpleMannPlan m (i - 1) j s l) *
          (ℓ * mannOTDist m ℓ ((s : ℤ) - 1) ((l : ℤ) - 1)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, abel_sum_of_sum_eq_zero i _ _ hsum0]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [← deltaSimplePlan_def, mannDeltaDist_def]
  have hkm : (((k - 1 : ℕ) : ℤ) - 1) = ((k : ℤ) - 1) - 1 := by omega
  rw [hkm]; ring

private lemma mannDelta2Dist_eq_sum_delta2SimplePlan {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ}
    (hm : IsMannCoeffs N m) {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hj : j ≤ N)
    (hopt : ∀ a b : ℕ, a ≤ b → b ≤ j →
      mannOTDist m ℓ (a : ℤ) (b : ℤ) =
        ∑ s ∈ Finset.range (a + 1), ∑ t ∈ Finset.range (b + 1),
          simpleMannPlan m a b s t * (ℓ * mannOTDist m ℓ ((s : ℤ) - 1) ((t : ℤ) - 1))) :
    mannDelta2Dist m ℓ (i : ℤ) (j : ℤ) =
      ∑ l ∈ Finset.Icc 1 j, ∑ k ∈ Finset.Icc 1 i,
        delta2SimplePlan m i j k l * (ℓ * mannDelta2Dist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1)) := by
  have hjm : ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) := by omega
  have hij_m : i ≤ j - 1 := by omega
  have hj_m : j - 1 ≤ N := by omega
  rw [mannDelta2Dist_def, hjm,
    mannDeltaDist_eq_sum_deltaSimplePlan hm hi1 hij.le hj hopt,
    mannDeltaDist_eq_sum_deltaSimplePlan hm hi1 hij_m hj_m
      (fun a b hab hb ↦ hopt a b hab (hb.trans (Nat.sub_le j 1)))]
  have hdel_j := deltaSimplePlan_eq_cases hm hi1 hij.le hj
  have hdel_jm := deltaSimplePlan_eq_cases hm hi1 hij_m hj_m
  have hzero_top : ∑ k ∈ Finset.Icc 1 i,
      deltaSimplePlan m i (j - 1) k j * (ℓ * mannDeltaDist m ℓ ((k : ℤ) - 1) ((j : ℤ) - 1)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [hdel_jm]; split_ifs with c1 c2 c3 <;> first | exfalso; omega | ring
  have hpad : (∑ l ∈ Finset.range (j - 1 + 1), ∑ k ∈ Finset.Icc 1 i,
        deltaSimplePlan m i (j - 1) k l * (ℓ * mannDeltaDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1))) =
      ∑ l ∈ Finset.range (j + 1), ∑ k ∈ Finset.Icc 1 i,
        deltaSimplePlan m i (j - 1) k l * (ℓ * mannDeltaDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1)) := by
    have hj_eq : j = (j - 1) + 1 := by omega
    have hstep : (∑ l ∈ Finset.range (j + 1), ∑ k ∈ Finset.Icc 1 i,
          deltaSimplePlan m i (j - 1) k l * (ℓ * mannDeltaDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1))) =
        (∑ l ∈ Finset.range j, ∑ k ∈ Finset.Icc 1 i,
          deltaSimplePlan m i (j - 1) k l * (ℓ * mannDeltaDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1))) +
        ∑ k ∈ Finset.Icc 1 i,
          deltaSimplePlan m i (j - 1) k j * (ℓ * mannDeltaDist m ℓ ((k : ℤ) - 1) ((j : ℤ) - 1)) :=
      Finset.sum_range_succ _ j
    rw [hstep, hzero_top, add_zero, ← hj_eq]
  rw [hpad]
  conv_lhs => arg 1; rw [Finset.sum_comm]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [← Finset.sum_sub_distrib]
  have hsum0 : ∑ t ∈ Finset.range (j + 1),
      (deltaSimplePlan m i j k t - deltaSimplePlan m i (j - 1) k t) = 0 := by
    rw [Finset.sum_sub_distrib]
    rcases lt_or_eq_of_le hk.2 with hlt_k | rfl
    · rw [Finset.sum_eq_single j, Finset.sum_eq_single (j - 1)]
      · rw [hdel_j, hdel_jm]; split_ifs <;> first | omega | ring
      · intro t _ htn; rw [hdel_jm]; split_ifs with c1 c2 c3 <;> first | exfalso; omega | rfl
      · intro hnj; exact absurd (Finset.mem_range.mpr (by omega)) hnj
      · intro t _ htj; rw [hdel_j]; split_ifs with c1 c2 c3 <;> first | exfalso; omega | rfl
      · intro hnj; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) hnj
    · have h1 : ∑ t ∈ Finset.range (j + 1), deltaSimplePlan m k j k t = m k k := by
        rw [Finset.sum_range_succ, add_comm]
        have hsub : Finset.Ico k j ⊆ Finset.range j := fun t ht ↦ by
          rw [Finset.mem_Ico] at ht; rw [Finset.mem_range]; omega
        rw [← Finset.sum_subset hsub]
        · rw [hdel_j]; simp only [true_and, ↓reduceIte]
          have hmid : ∑ t ∈ Finset.Ico k j, deltaSimplePlan m k j k t =
              ∑ t ∈ Finset.Ico k j, m j t := by
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            rw [Finset.mem_Ico] at ht; rw [hdel_j]
            split_ifs with c1 c2 c3 <;> first | exfalso; omega | rfl
          rw [hmid]; ring
        · intro t ht hnt; rw [Finset.mem_range] at ht; rw [Finset.mem_Ico] at hnt
          rw [hdel_j]; split_ifs with c1 c2 c3 <;> first | exfalso; omega | rfl
      have h2 : ∑ t ∈ Finset.range (j + 1), deltaSimplePlan m k (j - 1) k t = m k k := by
        have htop0 : deltaSimplePlan m k (j - 1) k j = 0 := by
          rw [hdel_jm]; split_ifs with c1 c2 c3 <;> first | exfalso; omega | rfl
        have hsum_split : ∑ t ∈ Finset.range (j + 1), deltaSimplePlan m k (j - 1) k t =
            (∑ t ∈ Finset.range j, deltaSimplePlan m k (j - 1) k t) +
              deltaSimplePlan m k (j - 1) k j :=
          Finset.sum_range_succ _ j
        have hrange_j : Finset.range j = Finset.range ((j - 1) + 1) := by congr 1; omega
        rw [hsum_split, htop0, add_zero, hrange_j]
        rcases eq_or_lt_of_le (show k ≤ j - 1 by omega) with heq | hlt'
        · rw [← heq] at hdel_jm ⊢
          rw [Finset.sum_range_succ]
          have hzero' : ∑ t ∈ Finset.range k, deltaSimplePlan m k k k t = 0 := by
            refine Finset.sum_eq_zero fun t ht ↦ ?_
            have htk := Finset.mem_range.mp ht
            rw [hdel_jm]; split_ifs with c1 c2 c3 <;> first | exfalso; omega | rfl
          rw [hzero', zero_add, hdel_jm]; simp
        · rw [Finset.sum_range_succ, add_comm]
          have hsub : Finset.Ico k (j - 1) ⊆ Finset.range (j - 1) := fun t ht ↦ by
            rw [Finset.mem_Ico] at ht; rw [Finset.mem_range]; omega
          rw [← Finset.sum_subset hsub]
          · rw [hdel_jm]; simp only [true_and, ↓reduceIte]
            have hmid : ∑ t ∈ Finset.Ico k (j - 1), deltaSimplePlan m k (j - 1) k t =
                ∑ t ∈ Finset.Ico k (j - 1), m (j - 1) t := by
              refine Finset.sum_congr rfl fun t ht ↦ ?_
              rw [Finset.mem_Ico] at ht; rw [hdel_jm]
              split_ifs with c1 c2 c3 <;> first | exfalso; omega | rfl
            rw [hmid]; ring
          · intro t ht hnt; rw [Finset.mem_range] at ht; rw [Finset.mem_Ico] at hnt
            rw [hdel_jm]; split_ifs with c1 c2 c3 <;> first | exfalso; omega | rfl
      rw [h1, h2, sub_self]
  have h1 : (∑ t ∈ Finset.range (j + 1),
        (deltaSimplePlan m i j k t * (ℓ * mannDeltaDist m ℓ ((k : ℤ) - 1) ((t : ℤ) - 1)) -
          deltaSimplePlan m i (j - 1) k t * (ℓ * mannDeltaDist m ℓ ((k : ℤ) - 1) ((t : ℤ) - 1)))) =
      ∑ t ∈ Finset.range (j + 1),
        (deltaSimplePlan m i j k t - deltaSimplePlan m i (j - 1) k t) *
          (ℓ * mannDeltaDist m ℓ ((k : ℤ) - 1) ((t : ℤ) - 1)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, abel_sum_of_sum_eq_zero j _ _ hsum0]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  rw [← delta2SimplePlan_def, mannDelta2Dist_def]
  have hlm : (((l - 1 : ℕ) : ℤ) - 1) = ((l : ℤ) - 1) - 1 := by omega
  rw [hlm]; ring

private lemma mannOTDist_eq_simpleMannPlan_of_prev_quad {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ}
    (hm : IsMannCoeffs N m) (hmono : IsMonotoneMann N m) (hsim : IsSimpleOTMann N m)
    (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N)
    (hquad : ∀ ⦃a b : ℕ⦄, a < b → b ≤ j - 1 → 0 ≤ mannDelta2Dist m ℓ (a : ℤ) (b : ℤ)) :
    mannOTDist m ℓ (i : ℤ) (j : ℤ) =
      ∑ k ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
        simpleMannPlan m i j k l * (ℓ * mannOTDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1)) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rw [mannOTDist_self hm hℓ₀ (by omega) (by omega)]
    symm; refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    simp only [simpleMannPlan_eq_of_eq]
    split_ifs with hkl
    · rcases hkl with ⟨_, rfl⟩
      rw [mannOTDist_self hm hℓ₀ (by omega) (by omega), mul_zero, mul_zero]
    · ring
  · refine le_antisymm
      (mannOTDist_le_of_isMannPlan hm ℓ (hlt.le.trans hj) hj
        (isMannPlan_simpleMannPlan hm hmono hsim hlt.le hj)) ?_
    let u : ℕ → ℝ := fun l ↦
      if l ≤ i then 1 - ℓ * mannOTDist m ℓ ((l : ℤ) - 1) ((j : ℤ) - 1)
      else 1 - ℓ * mannOTDist m ℓ ((i : ℤ) - 1) ((j : ℤ) - 1) +
        ℓ * mannOTDist m ℓ ((i : ℤ) - 1) ((l : ℤ) - 1)
    let v : ℕ → ℝ := fun k ↦ 1 - ℓ * mannOTDist m ℓ ((k : ℤ) - 1) ((j : ℤ) - 1)
    have hq_all := (convexQuadrangle_iff_mannDelta2Dist_nonneg (j - 1) m ℓ).mpr hquad
    have hfeas : ∀ k ≤ i, ∀ l ≤ j,
        u l - v k ≤ ℓ * mannOTDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1) := by
      intro k hk l hlj
      dsimp only [u, v]
      by_cases hli : l ≤ i
      · simp only [hli, ↓reduceIte]
        have htri := mannOTDist_triangle hm hℓ₀ hℓ₁ (i := (k : ℤ) - 1) (j := (l : ℤ) - 1)
          (k := (j : ℤ) - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        linarith [mul_le_mul_of_nonneg_left htri hℓ₀.le]
      · simp only [hli, ↓reduceIte]
        have hq := hq_all (a := (k : ℤ) - 1) (b := (i : ℤ) - 1) (c := (l : ℤ) - 1)
          (d := (j : ℤ) - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
        linarith [mul_le_mul_of_nonneg_left hq hℓ₀.le]
    have hcomp : ∀ k l : ℕ, k ≤ i → l ≤ j →
        simpleMannPlan m i j k l * (u l - v k) =
          simpleMannPlan m i j k l * (ℓ * mannOTDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1)) := by
      intro k l hk hlj
      simp only [simpleMannPlan_eq_of_lt hlt]
      split_ifs with h1 h2 h3 h4
      · rcases h1 with ⟨_, rfl⟩
        dsimp only [u, v]; simp only [hk, ↓reduceIte, sub_self, mul_zero]
        rw [mannOTDist_self hm hℓ₀ (by omega) (by omega), mul_zero, mul_zero]
      · rcases h2 with ⟨rfl, hil, _⟩
        dsimp only [u, v]
        have hnl : ¬(l ≤ k) := by omega
        simp only [hnl, ↓reduceIte]; ring
      · rcases h3 with ⟨hki, rfl⟩
        dsimp only [u, v]
        have hnl : ¬(l ≤ i) := by omega
        simp only [hnl, ↓reduceIte]; ring
      · rcases h4 with ⟨rfl, rfl⟩
        dsimp only [u, v]
        have hnl : ¬(l ≤ k) := by omega
        simp only [hnl, ↓reduceIte]; ring
      · ring
    have hdual_eq : (∑ l ∈ Finset.range (j + 1), u l * m j l) -
        (∑ k ∈ Finset.range (i + 1), v k * m i k) =
        ∑ k ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
          simpleMannPlan m i j k l * (ℓ * mannOTDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1)) := by
      have hp := isMannPlan_simpleMannPlan hm hmono hsim hlt.le hj
      have hu_sum : (∑ l ∈ Finset.range (j + 1), u l * m j l) =
          ∑ k ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
            simpleMannPlan m i j k l * u l := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [← Finset.sum_mul, hp.col_sum (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)), mul_comm]
      have hv_sum : (∑ k ∈ Finset.range (i + 1), v k * m i k) =
          ∑ k ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
            simpleMannPlan m i j k l * v k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← Finset.sum_mul, hp.row_sum (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), mul_comm]
      rw [hu_sum, hv_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [← mul_sub, hcomp k l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]
    exact hdual_eq ▸ dual_le_mannOTDist hm ℓ (hlt.le.trans hj) hj hfeas

private lemma proposition1_induction {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ} (hm : IsMannCoeffs N m)
    (hmono : IsMonotoneMann N m) (hsim : IsSimpleOTMann N m) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) :
    ∀ J ≤ N,
      (∀ i ≤ J, ∀ j ≤ J, i ≤ j →
        mannOTDist m ℓ (i : ℤ) (j : ℤ) =
          ∑ k ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
            simpleMannPlan m i j k l * (ℓ * mannOTDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1))) ∧
      (∀ i < J, 0 ≤ mannDelta2Dist m ℓ (i : ℤ) (J : ℤ)) ∧
      (∀ i < J, mannDeltaDist m ℓ (i : ℤ) (J : ℤ) ≤ 0) := by
  intro J
  induction J using Nat.strong_induction_on with
  | ind J ih =>
    intro hJN
    have hprev_quad : ∀ ⦃a b : ℕ⦄, a < b → b ≤ J - 1 → 0 ≤ mannDelta2Dist m ℓ (a : ℤ) (b : ℤ) := by
      intro a b hab hb
      have hbJ : b < J := by omega
      exact (ih b hbJ (hbJ.le.trans hJN)).2.1 a hab
    have hopt_J : ∀ i ≤ J, ∀ j ≤ J, i ≤ j →
        mannOTDist m ℓ (i : ℤ) (j : ℤ) =
          ∑ k ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
            simpleMannPlan m i j k l * (ℓ * mannOTDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1)) := by
      intro i hi j hj hij
      rcases lt_or_eq_of_le hj with hlt_j | rfl
      · exact (ih j hlt_j (hlt_j.le.trans hJN)).1 i hij j le_rfl hij
      · exact mannOTDist_eq_simpleMannPlan_of_prev_quad hm hmono hsim hℓ₀ hℓ₁ hij hJN hprev_quad
    have hquad_J : ∀ i < J, 0 ≤ mannDelta2Dist m ℓ (i : ℤ) (J : ℤ) := by
      intro i hiJ
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi1
      · rw [Nat.cast_zero, mannDelta2Dist_zero_nat hm hℓ₀ hiJ hJN]
        exact sub_nonneg.mpr (hmono.le_pred hiJ hJN)
      · rw [mannDelta2Dist_eq_sum_delta2SimplePlan hm hi1 hiJ hJN
          (fun a b hab hb ↦ hopt_J a (hab.trans hb) b hb hab)]
        refine Finset.sum_nonneg fun l hl ↦ Finset.sum_nonneg fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hl hk
        rcases le_or_gt l k with hlk | hkl
        · rw [delta2SimplePlan_eq_zero_of_le hm hi1 hiJ hJN hlk]; simp only [zero_mul]; exact le_rfl
        · refine mul_nonneg (delta2SimplePlan_nonneg hm hmono hsim hi1 hiJ hJN k l)
            (mul_nonneg hℓ₀.le ?_)
          have hkm : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
          have hlm : ((l : ℤ) - 1) = ((l - 1 : ℕ) : ℤ) := by omega
          rw [hkm, hlm]
          exact hprev_quad (by omega : k - 1 < l - 1) (by omega : l - 1 ≤ J - 1)
    have hdelta_J : ∀ i < J, mannDeltaDist m ℓ (i : ℤ) (J : ℤ) ≤ 0 := by
      intro i hiJ
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi1
      · rw [Nat.cast_zero, mannDeltaDist_zero_nat hm hℓ₀ hJN]
        have hm0 : 0 ≤ m J 0 := hm.nonneg hJN (Nat.zero_le J)
        have hinv : (1 : ℝ) ≤ 1 / ℓ := (le_div_iff₀ hℓ₀).mpr (by linarith)
        linarith
      · rw [mannDeltaDist_eq_sum_deltaSimplePlan hm hi1 hiJ.le hJN
          (fun a b hab hb ↦ hopt_J a (hab.trans hb) b hb hab)]
        refine Finset.sum_nonpos fun l hl ↦ Finset.sum_nonpos fun k hk ↦ ?_
        rw [Finset.mem_range] at hl; rw [Finset.mem_Icc] at hk
        rcases lt_or_ge l k with hlk | hkl
        · have hdz0 : deltaSimplePlan m i J k l = 0 := by
            rw [deltaSimplePlan_eq_cases hm hi1 hiJ.le hJN]
            split_ifs with c1 c2 c3 <;> first | exfalso; omega | rfl
          rw [hdz0]; simp only [zero_mul]; exact le_rfl
        · have hdz_nn : 0 ≤ deltaSimplePlan m i J k l := by
            rw [deltaSimplePlan_eq_cases hm hi1 hiJ.le hJN]
            split_ifs with c1 c2 c3
            · exact sub_nonneg.mpr (hsim.sum_Ico_le hiJ hJN)
            · rw [sum_Ico_diff_add_diag_eq hm hi1 (hiJ.le.trans hJN) (by omega)]
              refine Finset.sum_nonneg fun s hs ↦ ?_
              have hsk := Finset.mem_range.mp hs
              exact sub_nonneg.mpr (hmono.le_pred (by omega) (hiJ.le.trans hJN))
            · exact hm.nonneg hJN (by omega)
            · exact le_rfl
          have hd_np : mannDeltaDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1) ≤ 0 := by
            rcases lt_or_eq_of_le (show k - 1 ≤ l - 1 by omega) with hkl' | hkeq
            · have hkm : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
              have hlm : ((l : ℤ) - 1) = ((l - 1 : ℕ) : ℤ) := by omega
              rw [hkm, hlm]
              exact (ih (l - 1) (by omega) (by omega)).2.2 (k - 1) hkl'
            · have hkm : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
              have hlm : ((l : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
              rw [hkm, hlm, mannDeltaDist_def, mannOTDist_self hm hℓ₀ (by omega) (by omega),
                zero_sub]
              exact neg_nonpos.mpr
                (mannOTDist_nonneg hm hℓ₀ (by omega) (by omega) (by omega) (by omega))
          exact mul_nonpos_of_nonneg_of_nonpos hdz_nn
            (mul_nonpos_of_nonneg_of_nonpos hℓ₀.le hd_np)
    exact ⟨hopt_J, hquad_J, hdelta_J⟩

/-- Proposition 1 (part 1): under `IsMannCoeffs`, `IsMonotoneMann`, and `IsSimpleOTMann`, every
consecutive quadrangle term `Δ^2 d_{i, j}` is nonnegative for `0 ≤ i < j ≤ N`. -/
theorem mannDelta2Dist_nonneg {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ} (hm : IsMannCoeffs N m)
    (hmono : IsMonotoneMann N m) (hsim : IsSimpleOTMann N m) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    {i j : ℕ} (hij : i < j) (hj : j ≤ N) :
    0 ≤ mannDelta2Dist m ℓ (i : ℤ) (j : ℤ) :=
  (proposition1_induction hm hmono hsim hℓ₀ hℓ₁ j hj).2.1 i hij

/-- Nonpositivity of first row-differences `Δ d_{i, j} ≤ 0` for `0 ≤ i < j ≤ N` under
`IsMannCoeffs`, `IsMonotoneMann`, and `IsSimpleOTMann`. -/
theorem mannDeltaDist_nonpos {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ} (hm : IsMannCoeffs N m)
    (hmono : IsMonotoneMann N m) (hsim : IsSimpleOTMann N m) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    {i j : ℕ} (hij : i < j) (hj : j ≤ N) :
    mannDeltaDist m ℓ (i : ℤ) (j : ℤ) ≤ 0 :=
  (proposition1_induction hm hmono hsim hℓ₀ hℓ₁ j hj).2.2 i hij

/-- Optimality of `simpleMannPlan m i j` for `mannOTDist m ℓ i j` (`0 ≤ i ≤ j ≤ N`) under
`IsMannCoeffs`, `IsMonotoneMann`, and `IsSimpleOTMann`. -/
theorem mannOTDist_eq_simpleMannPlan {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ} (hm : IsMannCoeffs N m)
    (hmono : IsMonotoneMann N m) (hsim : IsSimpleOTMann N m) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    mannOTDist m ℓ (i : ℤ) (j : ℤ) =
      ∑ k ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
        simpleMannPlan m i j k l * (ℓ * mannOTDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1)) :=
  (proposition1_induction hm hmono hsim hℓ₀ hℓ₁ j hj).1 i hij j le_rfl hij

/-- Proposition 1 (part 2): explicit recursive 3-sum formula for
`mannOTDist m ℓ i j` (`0 ≤ i < j ≤ N`) under `IsMannCoeffs`, `IsMonotoneMann`, and
`IsSimpleOTMann`. -/
theorem mannOTDist_eq_sum_simple {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ} (hm : IsMannCoeffs N m)
    (hmono : IsMonotoneMann N m) (hsim : IsSimpleOTMann N m) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    {i j : ℕ} (hij : i < j) (hj : j ≤ N) :
    mannOTDist m ℓ (i : ℤ) (j : ℤ) =
      (∑ k ∈ Finset.Ico (i + 1) j, m j k * (ℓ * mannOTDist m ℓ ((i : ℤ) - 1) ((k : ℤ) - 1))) +
        (m i i - ∑ k ∈ Finset.Ico i j, m j k) * (ℓ * mannOTDist m ℓ ((i : ℤ) - 1) ((j : ℤ) - 1)) +
        ∑ k ∈ Finset.range i,
          (m i k - m j k) * (ℓ * mannOTDist m ℓ ((k : ℤ) - 1) ((j : ℤ) - 1)) := by
  rw [mannOTDist_eq_simpleMannPlan hm hmono hsim hℓ₀ hℓ₁ hij.le hj]
  exact sum_simpleMannPlan_mul_eq m hij _ fun k hk ↦ by
    rw [mannOTDist_self hm hℓ₀ (by omega) (by omega), mul_zero]

/-- Recursive expansion of the consecutive quadrangle term `Δ^2 d_{i, j}` (`0 < i < j ≤ N`) in
terms of `delta2SimplePlan m i j k l` under `IsMannCoeffs`, `IsMonotoneMann`, and
`IsSimpleOTMann`. -/
theorem mannDelta2Dist_eq_sum {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ} (hm : IsMannCoeffs N m)
    (hmono : IsMonotoneMann N m) (hsim : IsSimpleOTMann N m) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hj : j ≤ N) :
    mannDelta2Dist m ℓ (i : ℤ) (j : ℤ) =
      ∑ l ∈ Finset.Icc 1 j, ∑ k ∈ Finset.Icc 1 i,
        delta2SimplePlan m i j k l * (ℓ * mannDelta2Dist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1)) :=
  mannDelta2Dist_eq_sum_delta2SimplePlan hm hi1 hij hj fun _ _ hab hb ↦
    mannOTDist_eq_simpleMannPlan hm hmono hsim hℓ₀ hℓ₁ hab (hb.trans hj)

end Papers.arxiv_2609_08151
