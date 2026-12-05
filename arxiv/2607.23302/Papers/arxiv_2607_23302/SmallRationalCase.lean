module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricky Cipollini, "Optimality of Wouter van
   Doorn's Upper Bound for the Mayer-Erdős Farey Problem", arXiv:2607.23302,
   https://arxiv.org/abs/2607.23302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_23302.Auxiliary
public import Papers.arxiv_2607_23302.Defs
public import Papers.arxiv_2607_23302.TotientIncrements

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Opening, Primitive Progression Bridges, Small-Rational Case, and Truncated Sums

This module formalizes the opening estimates and Section 4.1 of Ricky Cipollini's preprint
*Optimality of Wouter van Doorn's Upper Bound for the Mayer--Erdős Farey Problem*
(`arXiv:2607.23302`), together with the reusable primitive-progression cardinality bridges and
truncated weighted totient sums used in Section 4.2:

- **Elementary interval length and small-denominator regime**: `elemInterval_length_gt_inv`
  ($|I_{a,b}| > 1/b$) and `elemIntervalCount_ge_of_b_le` (uniform Farey count lower bound when
  $b \le n / \log^2 n$).
- **Primitive progression bridges**: `sum_card_primitiveProgFinset_le_filter_left` and
  `sum_card_primitiveProgFinset_neg_le_filter_right`, injecting disjoint primitive progression
  fibers into filtered subintervals of `Rat.fareyFinset n`.
- **Small-rational case**: `elemIntervalCount_ge_of_small_rational`, showing that when $I_{a,b}$
  contains a reduced rational $r_{\mathrm{mid}} \in \mathcal{F}_Q$ ($Q = \lfloor b^{2/3} \rfloor$)
  strictly inside it, $N_n(a,b) \ge n/4 - 2\mu s (\log(2\mu s) + 1)$ with $\mu = n/b$ and
  $s = r_{\mathrm{mid}}.\mathrm{den}$.
- **Truncated weighted totient sums**: `weightedTruncatedSum` ($\mathcal{B}_\mu(r, w)$) and
  `weightedShiftedTruncatedSum` ($\mathcal{B}_{\mu,b}(r, w)$), the exact identity
  `weightedTruncatedSum_eq_mul_sub`, lower bound `weightedTruncatedSum_ge`
  ($\mathcal{B}_\mu(r, w) \ge \mu^2 w / 4$), and Lipschitz comparison
  `weightedTruncatedSum_sub_shifted_le`.

## Main declarations

- `Papers.arxiv_2607_23302.elemInterval_length_gt_inv`
- `Papers.arxiv_2607_23302.elemIntervalCount_ge_of_b_le`
- `Papers.arxiv_2607_23302.sum_card_primitiveProgFinset_le_filter_left`
- `Papers.arxiv_2607_23302.sum_card_primitiveProgFinset_neg_le_filter_right`
- `Papers.arxiv_2607_23302.elemIntervalCount_ge_of_small_rational`
- `Papers.arxiv_2607_23302.weightedTruncatedSum`,
  `Papers.arxiv_2607_23302.weightedShiftedTruncatedSum`
- `Papers.arxiv_2607_23302.weightedTruncatedSum_eq_mul_sub`,
  `Papers.arxiv_2607_23302.weightedTruncatedSum_ge`,
  `Papers.arxiv_2607_23302.weightedTruncatedSum_sub_shifted_le`

## Source correspondence

- `Erdos1005.tex`:
  - Section 4 opening:
    `elemInterval_length_gt_inv`, `elemIntervalCount_ge_of_b_le`.
  - Section 4.1: `sum_card_primitiveProgFinset_le_filter_left`,
    `sum_card_primitiveProgFinset_neg_le_filter_right`, `elemIntervalCount_ge_of_small_rational`.
  - Section 4.2.1: `weightedTruncatedSum`,
    `weightedShiftedTruncatedSum`, `weightedTruncatedSum_eq_mul_sub`, `weightedTruncatedSum_ge`,
    `weightedTruncatedSum_sub_shifted_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_23302

/-! ### Elementary Interval Length and Small-Denominator Regime -/

/-- Lower bound on the length of an elementary interval: for admissible parameters $(n, a, b)$,
$\frac{a + 1}{b - 1} - \frac{a}{b} > \frac{1}{b}$. -/
theorem elemInterval_length_gt_inv {n a b : ℕ} (hadm : IsAdmissibleElemParams n a b) :
    (1 : ℝ) / (b : ℝ) < ((a : ℝ) + 1) / ((b : ℝ) - 1) - (a : ℝ) / (b : ℝ) := by
  rw [isAdmissibleElemParams_def] at hadm
  rcases hadm with ⟨ha1, hab2, _, _⟩
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb1_pos : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 3 ≤ b)
    linarith
  have hdiff : ((a : ℝ) + 1) / ((b : ℝ) - 1) - (a : ℝ) / (b : ℝ) - (1 : ℝ) / (b : ℝ) =
      ((a : ℝ) + 1) / ((b : ℝ) * ((b : ℝ) - 1)) := by
    field_simp
    ring
  have hpos : (0 : ℝ) < ((a : ℝ) + 1) / ((b : ℝ) * ((b : ℝ) - 1)) := by positivity
  linarith

/-- Uniform Farey lower bound in the small-denominator regime $b \le n / \log^2 n$. -/
theorem elemIntervalCount_ge_of_b_le {n a b : ℕ} (hadm : IsAdmissibleElemParams n a b)
    (hb : (b : ℝ) ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 2) :
    3 / Real.pi ^ 2 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 -
        (6 * (n : ℝ) * (Real.log (n : ℝ) + 1) + 4 * (n : ℝ) + 3) ≤
      (elemIntervalCount n a b : ℝ) := by
  have hadm' := hadm
  rw [isAdmissibleElemParams_def] at hadm'
  rcases hadm' with ⟨_, hab2, _, hbn⟩
  have hn3 : 3 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hlen := elemInterval_length_gt_inv hadm
  set u : ℝ := (a : ℝ) / (b : ℝ)
  set v : ℝ := ((a : ℝ) + 1) / ((b : ℝ) - 1)
  have hu0 : 0 ≤ u := by positivity
  have huv : u ≤ v := by linarith [show (0 : ℝ) < 1 / (b : ℝ) by positivity]
  have hv1 : v ≤ 1 := by
    have hb1_pos : (0 : ℝ) < (b : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 3 ≤ b)
      linarith
    have hnum : (a : ℝ) + 1 ≤ (b : ℝ) - 1 := by
      have : (a : ℝ) + 2 ≤ (b : ℝ) := by exact_mod_cast hab2
      linarith
    exact (div_le_one hb1_pos).mpr hnum
  have hcnt := abs_card_fareyFinset_interval_sub_le hn1 hu0 huv hv1
    (J := elemInterval a b) (by rw [elemInterval_def])
    (by rw [elemInterval_def]; exact Set.Ioo_subset_Icc_self)
  rw [← elemIntervalCount_eq_card_real] at hcnt
  have hlower : 3 / Real.pi ^ 2 * (v - u) * (n : ℝ) ^ 2 -
      (6 * (n : ℝ) * (Real.log (n : ℝ) + 1) + 4 * (n : ℝ) + 3) ≤ (elemIntervalCount n a b : ℝ) := by
    linarith [(abs_le.mp hcnt).1]
  have hlog_sq_pos : 0 < (Real.log (n : ℝ)) ^ 2 := sq_pos_of_pos hlog_pos
  have hbn_mul : (b : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) :=
    (le_div_iff₀ hlog_sq_pos).mp hb
  have hmain_le : 3 / Real.pi ^ 2 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
      3 / Real.pi ^ 2 * (v - u) * (n : ℝ) ^ 2 := by
    have hinv_le : (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤ 1 / (b : ℝ) := by
      rw [div_le_div_iff₀ hn_pos hb_pos]
      nlinarith
    have hlen_le : (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤ v - u := hinv_le.trans hlen.le
    have heq1 : 3 / Real.pi ^ 2 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 =
        3 / Real.pi ^ 2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) * (n : ℝ) ^ 2 := by
      field_simp
    rw [heq1]
    have hpi_nonneg : 0 ≤ 3 / Real.pi ^ 2 := by positivity
    have hnsq_nonneg : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
    gcongr
  linarith

/-! ### Reusable Primitive Progression Injection Bridges -/

private lemma rat_div_num_den {p q : ℤ} (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q.natAbs) :
    ((p : ℚ) / (q : ℚ)).num = p ∧ ((p : ℚ) / (q : ℚ)).den = q.natAbs := by
  set r : ℚ := (p : ℚ) / (q : ℚ)
  have hq0 : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq.ne'
  have hr_eq : (r.num : ℚ) / (r.den : ℚ) = (p : ℚ) / (q : ℚ) := by
    rw [Rat.num_div_den]
  have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_pos.ne'
  have hcrossQ : (r.num : ℚ) * (q : ℚ) = (p : ℚ) * (r.den : ℚ) :=
    (div_eq_div_iff hden0 hq0).mp hr_eq
  have hcross : r.num * q = p * (r.den : ℤ) := by exact_mod_cast hcrossQ
  have habs : r.num.natAbs * q.natAbs = p.natAbs * r.den := by
    have h := congrArg Int.natAbs hcross
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using h
  have hdvd1 : r.den ∣ q.natAbs :=
    r.reduced.symm.dvd_of_dvd_mul_left ⟨p.natAbs, by linarith⟩
  have hdvd2 : q.natAbs ∣ r.den :=
    hcop.symm.dvd_of_dvd_mul_left ⟨r.num.natAbs, by linarith⟩
  have hden_eq : r.den = q.natAbs := Nat.dvd_antisymm hdvd1 hdvd2
  have hq_abs : (q.natAbs : ℤ) = q := Int.natAbs_of_nonneg hq.le
  have hdenZ : (r.den : ℤ) = q := by rw [hden_eq, hq_abs]
  have hnum_eq : r.num = p := by
    rw [hdenZ] at hcross
    exact mul_right_cancel₀ hq.ne' hcross
  exact ⟨hnum_eq, hden_eq⟩

/-- Inject primitive progression fibers solving $h q - s p = e$ ($e \in E$) into the subinterval
$((a/b, h/s) \cap (-\infty, (a+1)/(b-1))) \cap \mathcal{F}_n$. -/
theorem sum_card_primitiveProgFinset_le_filter_left {n a b h s : ℕ}
    (hadm : IsAdmissibleElemParams n a b) (hs : 1 ≤ s)
    (hlt : a * s < b * h) {E : Finset ℕ} (hE : ∀ e ∈ E, 1 ≤ e) {A B : ℕ → ℝ}
    (hA : ∀ e ∈ E, (b : ℝ) * (e : ℝ) / ((b * h - a * s : ℕ) : ℝ) ≤ A e)
    (hB : ∀ e ∈ E, B e ≤ (n : ℝ))
    (hupper : ∀ e ∈ E, ∀ p q : ℤ, A e < (q : ℝ) → (q : ℝ) < B e →
      (h : ℤ) * q - (s : ℤ) * p = (e : ℤ) →
      (p : ℚ) / (q : ℚ) < ((a : ℚ) + 1) / ((b : ℚ) - 1)) :
    ∑ e ∈ E, (primitiveProgFinset (h : ℤ) s e (A e) (B e)).card ≤
      ((Rat.fareyFinset n).filter fun r : ℚ ↦
        (a : ℚ) / (b : ℚ) < r ∧ r < (h : ℚ) / (s : ℚ) ∧
          r < ((a : ℚ) + 1) / ((b : ℚ) - 1)).card := by
  rw [isAdmissibleElemParams_def] at hadm
  rcases hadm with ⟨_, hab2, _, hbn⟩
  set S := E.sigma fun e ↦ primitiveProgFinset (h : ℤ) s e (A e) (B e)
  set T := (Rat.fareyFinset n).filter fun r : ℚ ↦
    (a : ℚ) / (b : ℚ) < r ∧ r < (h : ℚ) / (s : ℚ) ∧ r < ((a : ℚ) + 1) / ((b : ℚ) - 1)
  let f : (Σ _ : ℕ, ℤ) → ℚ := fun x ↦
    ((((h : ℤ) * x.2 - (x.1 : ℤ)) / (s : ℤ) : ℤ) : ℚ) / (x.2 : ℚ)
  have hs0_int : (s : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  have hS_card : S.card = ∑ e ∈ E, (primitiveProgFinset (h : ℤ) s e (A e) (B e)).card :=
    Finset.card_sigma _ _
  rw [← hS_card]
  refine Finset.card_le_card_of_injOn f (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
  · rcases Finset.mem_sigma.mp hx with ⟨he, hq⟩
    rw [mem_primitiveProgFinset hs] at hq
    rcases hq with ⟨hAq, hqB, p, hpq, hcop_pq⟩
    have hp_eq : ((h : ℤ) * x.2 - (x.1 : ℤ)) / (s : ℤ) = p := by
      rw [show (h : ℤ) * x.2 - (x.1 : ℤ) = (s : ℤ) * p by linarith,
        Int.mul_ediv_cancel_left p hs0_int]
    have hf_eq : f x = (p : ℚ) / (x.2 : ℚ) := by dsimp [f]; rw [hp_eq]
    have hu_pos : 0 < b * h - a * s := Nat.sub_pos_of_lt hlt
    have he1 : 1 ≤ x.1 := hE x.1 he
    have hb_posR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have he_posR : (0 : ℝ) < (x.1 : ℝ) := Nat.cast_pos.mpr he1
    have hu_posR : (0 : ℝ) < ((b * h - a * s : ℕ) : ℝ) := Nat.cast_pos.mpr hu_pos
    have hA_pos : 0 < A x.1 := lt_of_lt_of_le (by positivity) (hA x.1 he)
    have hq_posR : (0 : ℝ) < (x.2 : ℝ) := hA_pos.trans hAq
    have hq_posZ : 0 < x.2 := by exact_mod_cast hq_posR
    have hq_le_n : x.2.natAbs ≤ n := by
      have hqnR : (x.2 : ℝ) < (n : ℝ) := hqB.trans_le (hB x.1 he)
      have hqnZ : x.2 < (n : ℤ) := by exact_mod_cast hqnR
      omega
    have hnd := rat_div_num_den hq_posZ hcop_pq
    have hleft : (a : ℚ) / (b : ℚ) < (p : ℚ) / (x.2 : ℚ) := by
      have hmulR : (b : ℝ) * (x.1 : ℝ) < ((b * h - a * s : ℕ) : ℝ) * (x.2 : ℝ) := by
        linarith [(div_lt_iff₀ hu_posR).mp ((hA x.1 he).trans_lt hAq)]
      have hmulZ : (b : ℤ) * (x.1 : ℤ) < ((b * h - a * s : ℕ) : ℤ) * x.2 := by
        exact_mod_cast hmulR
      have huZ : ((b * h - a * s : ℕ) : ℤ) = (b : ℤ) * (h : ℤ) - (a : ℤ) * (s : ℤ) := by
        rw [Int.ofNat_sub hlt.le]
        push_cast
        ring
      rw [huZ, ← hpq] at hmulZ
      have hs_mul : (s : ℤ) * ((a : ℤ) * x.2) < (s : ℤ) * ((b : ℤ) * p) := by linarith
      have hs_posZ : (0 : ℤ) < (s : ℤ) := Int.natCast_pos.mpr hs
      have hcrossZ : (a : ℤ) * x.2 < (b : ℤ) * p := lt_of_mul_lt_mul_left hs_mul hs_posZ.le
      have hb_posQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
      have hq_posQ : (0 : ℚ) < (x.2 : ℚ) := Int.cast_pos.mpr hq_posZ
      rw [div_lt_div_iff₀ hb_posQ hq_posQ]
      exact_mod_cast (by linarith : (a : ℤ) * x.2 < p * (b : ℤ))
    have hmid : (p : ℚ) / (x.2 : ℚ) < (h : ℚ) / (s : ℚ) := by
      have hsp_lt : (s : ℤ) * p < (h : ℤ) * x.2 := by omega
      have hs_posQ : (0 : ℚ) < (s : ℚ) := Nat.cast_pos.mpr hs
      have hq_posQ : (0 : ℚ) < (x.2 : ℚ) := Int.cast_pos.mpr hq_posZ
      rw [div_lt_div_iff₀ hq_posQ hs_posQ]
      exact_mod_cast (by linarith : p * (s : ℤ) < (h : ℤ) * x.2)
    have hright : (p : ℚ) / (x.2 : ℚ) < ((a : ℚ) + 1) / ((b : ℚ) - 1) :=
      hupper x.1 he p x.2 hAq hqB hpq
    have hr_ge0 : 0 ≤ (p : ℚ) / (x.2 : ℚ) :=
      le_trans (by positivity : (0 : ℚ) ≤ (a : ℚ) / (b : ℚ)) hleft.le
    have hr_le1 : (p : ℚ) / (x.2 : ℚ) ≤ 1 := by
      have hb1_posQ : (0 : ℚ) < (b : ℚ) - 1 := by
        have : (3 : ℚ) ≤ (b : ℚ) := by exact_mod_cast (by omega : 3 ≤ b)
        linarith
      have htop_le1 : ((a : ℚ) + 1) / ((b : ℚ) - 1) ≤ 1 := by
        rw [div_le_one hb1_posQ]
        have : (a : ℚ) + 2 ≤ (b : ℚ) := by exact_mod_cast hab2
        linarith
      exact hright.le.trans htop_le1
    have hr_farey : f x ∈ Rat.fareyFinset n := by
      rw [hf_eq, Rat.mem_fareyFinset]
      exact ⟨⟨hr_ge0, hr_le1⟩, hnd.2 ▸ hq_le_n⟩
    rw [Finset.mem_coe, Finset.mem_filter, hf_eq]
    exact ⟨hf_eq ▸ hr_farey, hleft, hmid, hright⟩
  · rcases Finset.mem_sigma.mp hx₁ with ⟨he₁, hq₁⟩
    rcases Finset.mem_sigma.mp hx₂ with ⟨he₂, hq₂⟩
    rw [mem_primitiveProgFinset hs] at hq₁ hq₂
    rcases hq₁ with ⟨hAq₁, _, p₁, hpq₁, hcop₁⟩
    rcases hq₂ with ⟨hAq₂, _, p₂, hpq₂, hcop₂⟩
    have hp₁_eq : ((h : ℤ) * x₁.2 - (x₁.1 : ℤ)) / (s : ℤ) = p₁ := by
      rw [show (h : ℤ) * x₁.2 - (x₁.1 : ℤ) = (s : ℤ) * p₁ by linarith,
        Int.mul_ediv_cancel_left p₁ hs0_int]
    have hp₂_eq : ((h : ℤ) * x₂.2 - (x₂.1 : ℤ)) / (s : ℤ) = p₂ := by
      rw [show (h : ℤ) * x₂.2 - (x₂.1 : ℤ) = (s : ℤ) * p₂ by linarith,
        Int.mul_ediv_cancel_left p₂ hs0_int]
    have hu_pos : 0 < b * h - a * s := Nat.sub_pos_of_lt hlt
    have hq_posZ1 : 0 < x₁.2 := by
      have h1 : 0 < (b : ℝ) * (x₁.1 : ℝ) / ((b * h - a * s : ℕ) : ℝ) := by
        have : 1 ≤ x₁.1 := hE x₁.1 he₁
        have : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
        have : (0 : ℝ) < ((b * h - a * s : ℕ) : ℝ) := Nat.cast_pos.mpr hu_pos
        positivity
      exact_mod_cast (h1.trans_le (hA x₁.1 he₁)).trans hAq₁
    have hq_posZ2 : 0 < x₂.2 := by
      have h2 : 0 < (b : ℝ) * (x₂.1 : ℝ) / ((b * h - a * s : ℕ) : ℝ) := by
        have : 1 ≤ x₂.1 := hE x₂.1 he₂
        have : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
        have : (0 : ℝ) < ((b * h - a * s : ℕ) : ℝ) := Nat.cast_pos.mpr hu_pos
        positivity
      exact_mod_cast (h2.trans_le (hA x₂.1 he₂)).trans hAq₂
    have hnd1 := rat_div_num_den hq_posZ1 hcop₁
    have hnd2 := rat_div_num_den hq_posZ2 hcop₂
    have heq' : (p₁ : ℚ) / (x₁.2 : ℚ) = (p₂ : ℚ) / (x₂.2 : ℚ) := by
      dsimp [f] at heq
      rwa [hp₁_eq, hp₂_eq] at heq
    have hnum_eq : p₁ = p₂ := by rw [← hnd1.1, heq', hnd2.1]
    have hden_abs : x₁.2.natAbs = x₂.2.natAbs := by rw [← hnd1.2, heq', hnd2.2]
    have hq_eq : x₁.2 = x₂.2 := by
      rw [← Int.natAbs_of_nonneg hq_posZ1.le, ← Int.natAbs_of_nonneg hq_posZ2.le, hden_abs]
    have he_eq : x₁.1 = x₂.1 := by
      have heZ : (x₁.1 : ℤ) = (x₂.1 : ℤ) := by
        rw [← hpq₁, ← hpq₂, hq_eq, hnum_eq]
      exact_mod_cast heZ
    rcases x₁ with ⟨e₁, q₁⟩
    rcases x₂ with ⟨e₂, q₂⟩
    dsimp only at he_eq hq_eq
    subst he_eq hq_eq
    rfl

/-- Inject primitive progression fibers solving $s p - h q = e$ ($e \in E$) into the subinterval
$((a/b, (a+1)/(b-1)) \cap (h/s, \infty)) \cap \mathcal{F}_n$. -/
theorem sum_card_primitiveProgFinset_neg_le_filter_right {n a b h s : ℕ}
    (hadm : IsAdmissibleElemParams n a b) (hs : 1 ≤ s)
    (hlt : h * (b - 1) < (a + 1) * s) {E : Finset ℕ} (hE : ∀ e ∈ E, 1 ≤ e) {A B : ℕ → ℝ}
    (hA : ∀ e ∈ E, (b : ℝ) * (e : ℝ) / (((a + 1) * s - (b - 1) * h : ℕ) : ℝ) ≤ A e)
    (hB : ∀ e ∈ E, B e ≤ (n : ℝ))
    (hlower : ∀ e ∈ E, ∀ p q : ℤ, A e < (q : ℝ) → (q : ℝ) < B e →
      (s : ℤ) * p - (h : ℤ) * q = (e : ℤ) → (a : ℚ) / (b : ℚ) < (p : ℚ) / (q : ℚ)) :
    ∑ e ∈ E, (primitiveProgFinset (-(h : ℤ)) s e (A e) (B e)).card ≤
      ((Rat.fareyFinset n).filter fun r : ℚ ↦
        (a : ℚ) / (b : ℚ) < r ∧ (h : ℚ) / (s : ℚ) < r ∧
          r < ((a : ℚ) + 1) / ((b : ℚ) - 1)).card := by
  rw [isAdmissibleElemParams_def] at hadm
  rcases hadm with ⟨_, hab2, _, hbn⟩
  set S := E.sigma fun e ↦ primitiveProgFinset (-(h : ℤ)) s e (A e) (B e)
  set T := (Rat.fareyFinset n).filter fun r : ℚ ↦
    (a : ℚ) / (b : ℚ) < r ∧ (h : ℚ) / (s : ℚ) < r ∧ r < ((a : ℚ) + 1) / ((b : ℚ) - 1)
  let f : (Σ _ : ℕ, ℤ) → ℚ := fun x ↦
    ((((h : ℤ) * x.2 + (x.1 : ℤ)) / (s : ℤ) : ℤ) : ℚ) / (x.2 : ℚ)
  have hs0_int : (s : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  have hS_card : S.card = ∑ e ∈ E, (primitiveProgFinset (-(h : ℤ)) s e (A e) (B e)).card :=
    Finset.card_sigma _ _
  rw [← hS_card]
  refine Finset.card_le_card_of_injOn f (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
  · rcases Finset.mem_sigma.mp hx with ⟨he, hq⟩
    rw [mem_primitiveProgFinset_neg hs] at hq
    rcases hq with ⟨hAq, hqB, p, hpq, hcop_pq⟩
    have hp_eq : ((h : ℤ) * x.2 + (x.1 : ℤ)) / (s : ℤ) = p := by
      rw [show (h : ℤ) * x.2 + (x.1 : ℤ) = (s : ℤ) * p by linarith,
        Int.mul_ediv_cancel_left p hs0_int]
    have hf_eq : f x = (p : ℚ) / (x.2 : ℚ) := by dsimp [f]; rw [hp_eq]
    have hv_pos : 0 < (a + 1) * s - (b - 1) * h := by
      rw [mul_comm (b - 1) h]
      exact Nat.sub_pos_of_lt hlt
    have he1 : 1 ≤ x.1 := hE x.1 he
    have hb_posR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have he_posR : (0 : ℝ) < (x.1 : ℝ) := Nat.cast_pos.mpr he1
    have hv_posR : (0 : ℝ) < (((a + 1) * s - (b - 1) * h : ℕ) : ℝ) := Nat.cast_pos.mpr hv_pos
    have hA_pos : 0 < A x.1 := lt_of_lt_of_le (by positivity) (hA x.1 he)
    have hq_posR : (0 : ℝ) < (x.2 : ℝ) := hA_pos.trans hAq
    have hq_posZ : 0 < x.2 := by exact_mod_cast hq_posR
    have hq_le_n : x.2.natAbs ≤ n := by
      have hqnR : (x.2 : ℝ) < (n : ℝ) := hqB.trans_le (hB x.1 he)
      have hqnZ : x.2 < (n : ℤ) := by exact_mod_cast hqnR
      omega
    have hnd := rat_div_num_den hq_posZ hcop_pq
    have hleft : (a : ℚ) / (b : ℚ) < (p : ℚ) / (x.2 : ℚ) :=
      hlower x.1 he p x.2 hAq hqB hpq
    have hmid : (h : ℚ) / (s : ℚ) < (p : ℚ) / (x.2 : ℚ) := by
      have hhq_lt : (h : ℤ) * x.2 < (s : ℤ) * p := by omega
      have hs_posQ : (0 : ℚ) < (s : ℚ) := Nat.cast_pos.mpr hs
      have hq_posQ : (0 : ℚ) < (x.2 : ℚ) := Int.cast_pos.mpr hq_posZ
      rw [div_lt_div_iff₀ hs_posQ hq_posQ]
      exact_mod_cast (by linarith : (h : ℤ) * x.2 < p * (s : ℤ))
    have hright : (p : ℚ) / (x.2 : ℚ) < ((a : ℚ) + 1) / ((b : ℚ) - 1) := by
      have hmulR : (b : ℝ) * (x.1 : ℝ) < (((a + 1) * s - (b - 1) * h : ℕ) : ℝ) * (x.2 : ℝ) := by
        linarith [(div_lt_iff₀ hv_posR).mp ((hA x.1 he).trans_lt hAq)]
      have hmulZ : (b : ℤ) * (x.1 : ℤ) < (((a + 1) * s - (b - 1) * h : ℕ) : ℤ) * x.2 := by
        exact_mod_cast hmulR
      have hbm_lt : ((b : ℤ) - 1) * (x.1 : ℤ) < (b : ℤ) * (x.1 : ℤ) := by
        have : (0 : ℤ) < (x.1 : ℤ) := Int.natCast_pos.mpr he1
        linarith
      have hmulZ' := hbm_lt.trans hmulZ
      have hvZ : (((a + 1) * s - (b - 1) * h : ℕ) : ℤ) =
          ((a : ℤ) + 1) * (s : ℤ) - ((b : ℤ) - 1) * (h : ℤ) := by
        have h1 : (b - 1) * h ≤ (a + 1) * s := by rw [mul_comm]; exact hlt.le
        have h1b : 1 ≤ b := by omega
        have hZ1 : (((a + 1) * s - (b - 1) * h : ℕ) : ℤ) =
            (((a + 1) * s : ℕ) : ℤ) - (((b - 1) * h : ℕ) : ℤ) := Int.ofNat_sub h1
        have hZ2 : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Int.ofNat_sub h1b
        rw [hZ1, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hZ2]
      rw [hvZ, ← hpq] at hmulZ'
      have hs_mul : (s : ℤ) * (((b : ℤ) - 1) * p) < (s : ℤ) * (((a : ℤ) + 1) * x.2) := by
        linarith
      have hs_posZ : (0 : ℤ) < (s : ℤ) := Int.natCast_pos.mpr hs
      have hcrossZ : ((b : ℤ) - 1) * p < ((a : ℤ) + 1) * x.2 :=
        lt_of_mul_lt_mul_left hs_mul hs_posZ.le
      have hq_posQ : (0 : ℚ) < (x.2 : ℚ) := Int.cast_pos.mpr hq_posZ
      have hb1_posQ : (0 : ℚ) < (b : ℚ) - 1 := by
        have : (3 : ℚ) ≤ (b : ℚ) := by exact_mod_cast (by omega : 3 ≤ b)
        linarith
      rw [div_lt_div_iff₀ hq_posQ hb1_posQ]
      exact_mod_cast (by linarith : p * ((b : ℤ) - 1) < ((a : ℤ) + 1) * x.2)
    have hr_ge0 : 0 ≤ (p : ℚ) / (x.2 : ℚ) :=
      le_trans (by positivity : (0 : ℚ) ≤ (a : ℚ) / (b : ℚ)) hleft.le
    have hr_le1 : (p : ℚ) / (x.2 : ℚ) ≤ 1 := by
      have hb1_posQ : (0 : ℚ) < (b : ℚ) - 1 := by
        have : (3 : ℚ) ≤ (b : ℚ) := by exact_mod_cast (by omega : 3 ≤ b)
        linarith
      have htop_le1 : ((a : ℚ) + 1) / ((b : ℚ) - 1) ≤ 1 := by
        rw [div_le_one hb1_posQ]
        have : (a : ℚ) + 2 ≤ (b : ℚ) := by exact_mod_cast hab2
        linarith
      exact hright.le.trans htop_le1
    have hr_farey : f x ∈ Rat.fareyFinset n := by
      rw [hf_eq, Rat.mem_fareyFinset]
      exact ⟨⟨hr_ge0, hr_le1⟩, hnd.2 ▸ hq_le_n⟩
    rw [Finset.mem_coe, Finset.mem_filter, hf_eq]
    exact ⟨hf_eq ▸ hr_farey, hleft, hmid, hright⟩
  · rcases Finset.mem_sigma.mp hx₁ with ⟨he₁, hq₁⟩
    rcases Finset.mem_sigma.mp hx₂ with ⟨he₂, hq₂⟩
    rw [mem_primitiveProgFinset_neg hs] at hq₁ hq₂
    rcases hq₁ with ⟨hAq₁, _, p₁, hpq₁, hcop₁⟩
    rcases hq₂ with ⟨hAq₂, _, p₂, hpq₂, hcop₂⟩
    have hp₁_eq : ((h : ℤ) * x₁.2 + (x₁.1 : ℤ)) / (s : ℤ) = p₁ := by
      rw [show (h : ℤ) * x₁.2 + (x₁.1 : ℤ) = (s : ℤ) * p₁ by linarith,
        Int.mul_ediv_cancel_left p₁ hs0_int]
    have hp₂_eq : ((h : ℤ) * x₂.2 + (x₂.1 : ℤ)) / (s : ℤ) = p₂ := by
      rw [show (h : ℤ) * x₂.2 + (x₂.1 : ℤ) = (s : ℤ) * p₂ by linarith,
        Int.mul_ediv_cancel_left p₂ hs0_int]
    have hv_pos : 0 < (a + 1) * s - (b - 1) * h := by
      rw [mul_comm (b - 1) h]
      exact Nat.sub_pos_of_lt hlt
    have hq_posZ1 : 0 < x₁.2 := by
      have h1 : 0 < (b : ℝ) * (x₁.1 : ℝ) / (((a + 1) * s - (b - 1) * h : ℕ) : ℝ) := by
        have : 1 ≤ x₁.1 := hE x₁.1 he₁
        have : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
        have : (0 : ℝ) < (((a + 1) * s - (b - 1) * h : ℕ) : ℝ) := Nat.cast_pos.mpr hv_pos
        positivity
      exact_mod_cast (h1.trans_le (hA x₁.1 he₁)).trans hAq₁
    have hq_posZ2 : 0 < x₂.2 := by
      have h2 : 0 < (b : ℝ) * (x₂.1 : ℝ) / (((a + 1) * s - (b - 1) * h : ℕ) : ℝ) := by
        have : 1 ≤ x₂.1 := hE x₂.1 he₂
        have : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
        have : (0 : ℝ) < (((a + 1) * s - (b - 1) * h : ℕ) : ℝ) := Nat.cast_pos.mpr hv_pos
        positivity
      exact_mod_cast (h2.trans_le (hA x₂.1 he₂)).trans hAq₂
    have hnd1 := rat_div_num_den hq_posZ1 hcop₁
    have hnd2 := rat_div_num_den hq_posZ2 hcop₂
    have heq' : (p₁ : ℚ) / (x₁.2 : ℚ) = (p₂ : ℚ) / (x₂.2 : ℚ) := by
      dsimp [f] at heq
      rwa [hp₁_eq, hp₂_eq] at heq
    have hnum_eq : p₁ = p₂ := by rw [← hnd1.1, heq', hnd2.1]
    have hden_abs : x₁.2.natAbs = x₂.2.natAbs := by rw [← hnd1.2, heq', hnd2.2]
    have hq_eq : x₁.2 = x₂.2 := by
      rw [← Int.natAbs_of_nonneg hq_posZ1.le, ← Int.natAbs_of_nonneg hq_posZ2.le, hden_abs]
    have he_eq : x₁.1 = x₂.1 := by
      have heZ : (x₁.1 : ℤ) = (x₂.1 : ℤ) := by
        rw [← hpq₁, ← hpq₂, hq_eq, hnum_eq]
      exact_mod_cast heZ
    rcases x₁ with ⟨e₁, q₁⟩
    rcases x₂ with ⟨e₂, q₂⟩
    dsimp only at he_eq hq_eq
    subst he_eq hq_eq
    rfl

/-! ### Small-Rational Case -/

private lemma sum_card_primitiveProgFinset_ge_totientS {hZ : ℤ} {s b n m : ℕ}
    (hs : 0 < s) (hb : 0 < b) (hm : 1 ≤ m) (hbn : b ≤ n)
    (hcop : Nat.Coprime hZ.natAbs s) :
    ((b : ℝ) / (s : ℝ)) * (((n : ℝ) / (b : ℝ)) * totientS (m : ℝ)) -
        (((n : ℝ) / (b : ℝ)) * (m : ℝ)) * (Real.log (((n : ℝ) / (b : ℝ)) * (m : ℝ)) + 1) ≤
      ∑ e ∈ Finset.Ico 1 ⌈((n : ℝ) / (b : ℝ)) * (m : ℝ)⌉₊,
        ((primitiveProgFinset hZ s e ((b : ℝ) * (e : ℝ) / (m : ℝ)) (n : ℝ)).card : ℝ) := by
  set μ : ℝ := (n : ℝ) / (b : ℝ)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hb.trans_le hbn)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hμ1 : 1 ≤ μ := (one_le_div hb_pos).mpr (by exact_mod_cast hbn)
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ1
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hμm1 : 1 ≤ μ * (m : ℝ) := one_le_mul_of_one_le_of_one_le hμ1 hm1
  have hμm_pos : 0 < μ * (m : ℝ) := lt_of_lt_of_le zero_lt_one hμm1
  have hterm : ∀ e ∈ Finset.Ico 1 ⌈μ * (m : ℝ)⌉₊,
      ((b : ℝ) / (s : ℝ)) *
          (μ * ((1 - (e : ℝ) / (μ * (m : ℝ))) * ((e.totient : ℝ) / (e : ℝ)))) -
        (e.divisors.card : ℝ) ≤
      ((primitiveProgFinset hZ s e ((b : ℝ) * (e : ℝ) / (m : ℝ)) (n : ℝ)).card : ℝ) := by
    intro e he
    rw [Finset.mem_Ico] at he
    have he_pos : 0 < e := he.1
    have he_lt : (e : ℝ) < μ * (m : ℝ) := Nat.lt_ceil.mp he.2
    have hAB : (b : ℝ) * (e : ℝ) / (m : ℝ) < (n : ℝ) := by
      rw [div_lt_iff₀ hm_pos]
      have h1 : (b : ℝ) * (e : ℝ) < (b : ℝ) * (μ * (m : ℝ)) := mul_lt_mul_of_pos_left he_lt hb_pos
      have h2 : (b : ℝ) * (μ * (m : ℝ)) = (n : ℝ) * (m : ℝ) := by
        dsimp [μ]
        field_simp
      linarith
    have herr := abs_card_primitiveProgFinset_sub_le hs he_pos hcop hAB
    have hlow := (abs_le.mp herr).1
    have hid : ((e.totient : ℝ) / (e : ℝ)) * (((n : ℝ) - (b : ℝ) * (e : ℝ) / (m : ℝ)) / (s : ℝ)) =
        ((b : ℝ) / (s : ℝ)) *
          (μ * ((1 - (e : ℝ) / (μ * (m : ℝ))) * ((e.totient : ℝ) / (e : ℝ)))) := by
      dsimp [μ]
      field_simp
    linarith
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
  have htot_eq :
      ∑ e ∈ Finset.Ico 1 ⌈μ * (m : ℝ)⌉₊,
          (1 - (e : ℝ) / (μ * (m : ℝ))) * ((e.totient : ℝ) / (e : ℝ)) =
        totientS (μ * (m : ℝ)) := by
    rw [totientS_def, ite_eq_left hμm_pos]
  rw [htot_eq] at hsum_le
  have hmono : totientS (m : ℝ) ≤ totientS (μ * (m : ℝ)) :=
    totientS_mono_of_le (Nat.cast_nonneg m) (le_mul_of_one_le_left (Nat.cast_nonneg m) hμ1)
  have hdiv_le : ∑ e ∈ Finset.Ico 1 ⌈μ * (m : ℝ)⌉₊, (e.divisors.card : ℝ) ≤
      (μ * (m : ℝ)) * (Real.log (μ * (m : ℝ)) + 1) := sum_card_divisors_Ico_le hμm1
  have hmain_le : ((b : ℝ) / (s : ℝ)) * (μ * totientS (m : ℝ)) ≤
      ((b : ℝ) / (s : ℝ)) * (μ * totientS (μ * (m : ℝ))) := by
    have hcoeff : 0 ≤ (b : ℝ) / (s : ℝ) * μ := by positivity
    nlinarith
  linarith

/-- Lower bound for elementary intervals containing a small-denominator rational
$r_{\mathrm{mid}} \in \mathcal{F}_{\lfloor b^{2/3} \rfloor}$ strictly inside. -/
theorem elemIntervalCount_ge_of_small_rational {n a b : ℕ} (hadm : IsAdmissibleElemParams n a b)
    {r_mid : ℚ} (hr_mem : r_mid ∈ Rat.fareyFinset ⌊(b : ℝ) ^ ((2 : ℝ) / 3)⌋₊)
    (hr_left : (a : ℚ) / (b : ℚ) < r_mid)
    (hr_right : r_mid < ((a : ℚ) + 1) / ((b : ℚ) - 1)) :
    (n : ℝ) / 4 -
        2 * ((n : ℝ) / (b : ℝ)) * (r_mid.den : ℝ) *
          (Real.log (2 * ((n : ℝ) / (b : ℝ)) * (r_mid.den : ℝ)) + 1) ≤
      (elemIntervalCount n a b : ℝ) := by
  have hadm' := hadm
  rw [isAdmissibleElemParams_def] at hadm'
  rcases hadm' with ⟨ha1, hab2, _, hbn⟩
  have hb3 : 3 ≤ b := by omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hr_mem_farey := Rat.mem_fareyFinset.mp hr_mem
  have hr_num_nonneg : 0 ≤ r_mid.num := Rat.num_nonneg.mpr hr_mem_farey.1.1
  have hr_lt1 : r_mid < 1 := by
    have hb1_posQ : (0 : ℚ) < (b : ℚ) - 1 := by
      have : (3 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb3
      linarith
    have h1 : ((a : ℚ) + 1) / ((b : ℚ) - 1) ≤ 1 := by
      rw [div_le_one hb1_posQ]
      have : (a : ℚ) + 2 ≤ (b : ℚ) := by exact_mod_cast hab2
      linarith
    exact lt_of_lt_of_le hr_right h1
  set h : ℕ := r_mid.num.natAbs
  set s : ℕ := r_mid.den
  have hs_pos : 1 ≤ s := r_mid.den_pos
  have hh_cast : (h : ℤ) = r_mid.num := Int.natAbs_of_nonneg hr_num_nonneg
  have hr_eq : (h : ℚ) / (s : ℚ) = r_mid := by
    have hcast : (h : ℚ) = (r_mid.num : ℚ) := by exact_mod_cast hh_cast
    rw [hcast, Rat.num_div_den]
  have hh1 : 1 ≤ h := by
    by_contra! hh0
    have h0 : h = 0 := by omega
    have hr0 : r_mid = 0 := by rw [← hr_eq, h0]; simp
    have hpos_ab : (0 : ℚ) < (a : ℚ) / (b : ℚ) := by positivity
    linarith [hr0 ▸ hr_left]
  have hhs : h < s := by
    have hr' := hr_lt1
    rw [← hr_eq, div_lt_one (by exact_mod_cast hs_pos)] at hr'
    exact_mod_cast hr'
  have hs2 : 2 ≤ s := by omega
  have hcop : Nat.Coprime h s := r_mid.reduced
  have hlt_L : a * s < b * h := by
    have h1 := hr_left
    rw [← hr_eq, div_lt_div_iff₀ (by exact_mod_cast (by omega : 0 < b))
      (by exact_mod_cast hs_pos)] at h1
    exact_mod_cast (by linarith : (a : ℚ) * (s : ℚ) < (b : ℚ) * (h : ℚ))
  have hlt_R : h * (b - 1) < (a + 1) * s := by
    have h1 := hr_right
    have hb1_posQ : (0 : ℚ) < (b : ℚ) - 1 := by
      have : (3 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb3
      linarith
    rw [← hr_eq, div_lt_div_iff₀ (by exact_mod_cast hs_pos) hb1_posQ] at h1
    have h1b : 1 ≤ b := by omega
    have hcast : ((b - 1 : ℕ) : ℚ) = (b : ℚ) - 1 := by exact_mod_cast Int.ofNat_sub h1b
    rw [← hcast] at h1
    exact_mod_cast h1
  set u : ℕ := b * h - a * s
  set v : ℕ := (a + 1) * s - (b - 1) * h
  have hu1 : 1 ≤ u := Nat.sub_pos_of_lt hlt_L
  have hv1 : 1 ≤ v := by
    dsimp [v]
    rw [mul_comm (b - 1) h]
    exact Nat.sub_pos_of_lt hlt_R
  have huv : u + v = s + h := by
    have huZ : (u : ℤ) = (b : ℤ) * (h : ℤ) - (a : ℤ) * (s : ℤ) := by
      exact_mod_cast Int.ofNat_sub hlt_L.le
    have hvZ : (v : ℤ) = ((a : ℤ) + 1) * (s : ℤ) - ((b : ℤ) - 1) * (h : ℤ) := by
      have hle : (b - 1) * h ≤ (a + 1) * s := by rw [mul_comm]; exact hlt_R.le
      have hZ1 : (v : ℤ) = (((a + 1) * s : ℕ) : ℤ) - (((b - 1) * h : ℕ) : ℤ) := Int.ofNat_sub hle
      have hZ2 : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Int.ofNat_sub (by omega : 1 ≤ b)
      rw [hZ1, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hZ2]
    have hsumZ : (u : ℤ) + (v : ℤ) = (s : ℤ) + (h : ℤ) := by rw [huZ, hvZ]; ring
    exact_mod_cast hsumZ
  set μ : ℝ := (n : ℝ) / (b : ℝ)
  have hμ1 : 1 ≤ μ := (one_le_div hb_pos).mpr (by exact_mod_cast hbn)
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ1
  have hleft_inj :
      ∑ e ∈ Finset.Ico 1 ⌈μ * (u : ℝ)⌉₊,
          (primitiveProgFinset (h : ℤ) s e ((b : ℝ) * (e : ℝ) / (u : ℝ)) (n : ℝ)).card ≤
        ((Rat.fareyFinset n).filter fun r : ℚ ↦
          (a : ℚ) / (b : ℚ) < r ∧ r < (h : ℚ) / (s : ℚ) ∧
            r < ((a : ℚ) + 1) / ((b : ℚ) - 1)).card := by
    refine sum_card_primitiveProgFinset_le_filter_left hadm hs_pos hlt_L
      (fun e he ↦ (Finset.mem_Ico.mp he).1) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
      (fun e he p q hAq _ hpq ↦ ?_)
    have he1 : 1 ≤ e := (Finset.mem_Ico.mp he).1
    have hu_posR : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu1
    have hA_pos : 0 < (b : ℝ) * (e : ℝ) / (u : ℝ) := by positivity
    have hq_posZ : 0 < q := by exact_mod_cast hA_pos.trans hAq
    have hsp_lt : (s : ℤ) * p < (h : ℤ) * q := by omega
    have hlt_mid : (p : ℚ) / (q : ℚ) < (h : ℚ) / (s : ℚ) := by
      rw [div_lt_div_iff₀ (Int.cast_pos.mpr hq_posZ) (Nat.cast_pos.mpr hs_pos)]
      exact_mod_cast (by linarith : p * (s : ℤ) < (h : ℤ) * q)
    exact hlt_mid.trans (hr_eq ▸ hr_right)
  have hright_inj :
      ∑ e ∈ Finset.Ico 1 ⌈μ * (v : ℝ)⌉₊,
          (primitiveProgFinset (-(h : ℤ)) s e ((b : ℝ) * (e : ℝ) / (v : ℝ)) (n : ℝ)).card ≤
        ((Rat.fareyFinset n).filter fun r : ℚ ↦
          (a : ℚ) / (b : ℚ) < r ∧ (h : ℚ) / (s : ℚ) < r ∧
            r < ((a : ℚ) + 1) / ((b : ℚ) - 1)).card := by
    refine sum_card_primitiveProgFinset_neg_le_filter_right hadm hs_pos hlt_R
      (fun e he ↦ (Finset.mem_Ico.mp he).1) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
      (fun e he p q hAq _ hpq ↦ ?_)
    have he1 : 1 ≤ e := (Finset.mem_Ico.mp he).1
    have hv_posR : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv1
    have hA_pos : 0 < (b : ℝ) * (e : ℝ) / (v : ℝ) := by positivity
    have hq_posZ : 0 < q := by exact_mod_cast hA_pos.trans hAq
    have hhq_lt : (h : ℤ) * q < (s : ℤ) * p := by omega
    have hmid_lt : (h : ℚ) / (s : ℚ) < (p : ℚ) / (q : ℚ) := by
      rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hs_pos) (Int.cast_pos.mpr hq_posZ)]
      exact_mod_cast (by linarith : (h : ℤ) * q < p * (s : ℤ))
    exact (hr_eq ▸ hr_left).trans hmid_lt
  set FL := (Rat.fareyFinset n).filter fun r : ℚ ↦
    (a : ℚ) / (b : ℚ) < r ∧ r < (h : ℚ) / (s : ℚ) ∧ r < ((a : ℚ) + 1) / ((b : ℚ) - 1)
  set FR := (Rat.fareyFinset n).filter fun r : ℚ ↦
    (a : ℚ) / (b : ℚ) < r ∧ (h : ℚ) / (s : ℚ) < r ∧ r < ((a : ℚ) + 1) / ((b : ℚ) - 1)
  have hdisj : Disjoint FL FR := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [FL, FR, Finset.mem_filter] at hr1 hr2
    linarith
  have hunion_sub : FL ∪ FR ⊆ (Rat.fareyFinset n).filter fun r : ℚ ↦
      (a : ℚ) / (b : ℚ) < r ∧ r < ((a : ℚ) + 1) / ((b : ℚ) - 1) := by
    intro r hr
    simp only [FL, FR, Finset.mem_union, Finset.mem_filter] at hr ⊢
    rcases hr with ⟨hrF, h1, _, h3⟩ | ⟨hrF, h1, _, h3⟩ <;> exact ⟨hrF, h1, h3⟩
  have hcard_comb : FL.card + FR.card ≤ elemIntervalCount n a b := by
    rw [elemIntervalCount_def, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hunion_sub
  have htot_sum : (s : ℝ) / 4 ≤ totientS (u : ℝ) + totientS (v : ℝ) := by
    by_cases hu2 : 2 ≤ u
    · by_cases hv2 : 2 ≤ v
      · have h1 := totientS_nat_ge hu2
        have h2 := totientS_nat_ge hv2
        have huvR : (s : ℝ) ≤ (u : ℝ) + (v : ℝ) := by exact_mod_cast (by omega : s ≤ u + v)
        linarith
      · have hv_eq : v = 1 := by omega
        have hsu : s ≤ u := by omega
        have h1 := totientS_nat_ge (by omega : 2 ≤ u)
        have h2 : 0 ≤ totientS (v : ℝ) := totientS_nonneg
        have hsuR : (s : ℝ) ≤ (u : ℝ) := by exact_mod_cast hsu
        linarith
    · have hu_eq : u = 1 := by omega
      have hsv : s ≤ v := by omega
      have h1 : 0 ≤ totientS (u : ℝ) := totientS_nonneg
      have h2 := totientS_nat_ge (by omega : 2 ≤ v)
      have hsvR : (s : ℝ) ≤ (v : ℝ) := by exact_mod_cast hsv
      linarith
  have hL_sum := sum_card_primitiveProgFinset_ge_totientS (hZ := (h : ℤ))
    hs_pos (by omega : 0 < b) hu1 hbn (by simpa using hcop)
  have hR_sum := sum_card_primitiveProgFinset_ge_totientS (hZ := -(h : ℤ))
    hs_pos (by omega : 0 < b) hv1 hbn (by simpa [Int.natAbs_neg] using hcop)
  have hL_injR :
      ∑ e ∈ Finset.Ico 1 ⌈μ * (u : ℝ)⌉₊,
          ((primitiveProgFinset (h : ℤ) s e ((b : ℝ) * (e : ℝ) / (u : ℝ)) (n : ℝ)).card : ℝ) ≤
        (FL.card : ℝ) := by
    simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr hleft_inj
  have hR_injR :
      ∑ e ∈ Finset.Ico 1 ⌈μ * (v : ℝ)⌉₊,
          ((primitiveProgFinset (-(h : ℤ)) s e ((b : ℝ) * (e : ℝ) / (v : ℝ)) (n : ℝ)).card : ℝ) ≤
        (FR.card : ℝ) := by
    simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr hright_inj
  have hL_real : ((b : ℝ) / (s : ℝ)) * (μ * totientS (u : ℝ)) -
      (μ * (u : ℝ)) * (Real.log (μ * (u : ℝ)) + 1) ≤ (FL.card : ℝ) :=
    hL_sum.trans hL_injR
  have hR_real : ((b : ℝ) / (s : ℝ)) * (μ * totientS (v : ℝ)) -
      (μ * (v : ℝ)) * (Real.log (μ * (v : ℝ)) + 1) ≤ (FR.card : ℝ) :=
    hR_sum.trans hR_injR
  have hmain_comb : (n : ℝ) / 4 ≤
      ((b : ℝ) / (s : ℝ)) * (μ * totientS (u : ℝ)) +
        ((b : ℝ) / (s : ℝ)) * (μ * totientS (v : ℝ)) := by
    have hs_posR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
    have hid : ((b : ℝ) / (s : ℝ)) * (μ * totientS (u : ℝ)) +
          ((b : ℝ) / (s : ℝ)) * (μ * totientS (v : ℝ)) =
        ((n : ℝ) / (s : ℝ)) * (totientS (u : ℝ) + totientS (v : ℝ)) := by
      dsimp [μ]
      field_simp
    rw [hid]
    have hns_pos : 0 ≤ (n : ℝ) / (s : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left htot_sum hns_pos
    have hns_eq : ((n : ℝ) / (s : ℝ)) * ((s : ℝ) / 4) = (n : ℝ) / 4 := by field_simp
    linarith
  have hu_posR : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu1
  have hv_posR : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv1
  have hs_posR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have h2s : (u : ℝ) + (v : ℝ) ≤ 2 * (s : ℝ) := by
    exact_mod_cast (by omega : u + v ≤ 2 * s)
  have hu_le_2s : (u : ℝ) ≤ 2 * (s : ℝ) := by linarith
  have hv_le_2s : (v : ℝ) ≤ 2 * (s : ℝ) := by linarith
  have hμu_pos : 0 < μ * (u : ℝ) := mul_pos hμ_pos hu_posR
  have hμv_pos : 0 < μ * (v : ℝ) := mul_pos hμ_pos hv_posR
  have hμu_le : μ * (u : ℝ) ≤ 2 * μ * (s : ℝ) := by nlinarith
  have hμv_le : μ * (v : ℝ) ≤ 2 * μ * (s : ℝ) := by nlinarith
  have hlog_u : Real.log (μ * (u : ℝ)) ≤ Real.log (2 * μ * (s : ℝ)) :=
    Real.log_le_log hμu_pos hμu_le
  have hlog_v : Real.log (μ * (v : ℝ)) ≤ Real.log (2 * μ * (s : ℝ)) :=
    Real.log_le_log hμv_pos hμv_le
  have h2μs_ge1 : 1 ≤ 2 * μ * (s : ℝ) := by
    have hs1R : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
    nlinarith
  have hlog_nonneg : 0 ≤ Real.log (2 * μ * (s : ℝ)) + 1 := by
    have := Real.log_nonneg h2μs_ge1
    linarith
  have herr_comb :
      (μ * (u : ℝ)) * (Real.log (μ * (u : ℝ)) + 1) +
        (μ * (v : ℝ)) * (Real.log (μ * (v : ℝ)) + 1) ≤
      2 * μ * (s : ℝ) * (Real.log (2 * μ * (s : ℝ)) + 1) := by
    calc
      (μ * (u : ℝ)) * (Real.log (μ * (u : ℝ)) + 1) +
          (μ * (v : ℝ)) * (Real.log (μ * (v : ℝ)) + 1)
        ≤ (μ * (u : ℝ)) * (Real.log (2 * μ * (s : ℝ)) + 1) +
            (μ * (v : ℝ)) * (Real.log (2 * μ * (s : ℝ)) + 1) := by
          gcongr
      _ = μ * ((u : ℝ) + (v : ℝ)) * (Real.log (2 * μ * (s : ℝ)) + 1) := by ring
      _ ≤ μ * (2 * (s : ℝ)) * (Real.log (2 * μ * (s : ℝ)) + 1) := by
          gcongr
      _ = 2 * μ * (s : ℝ) * (Real.log (2 * μ * (s : ℝ)) + 1) := by ring
  have hcard_real : (FL.card : ℝ) + (FR.card : ℝ) ≤ (elemIntervalCount n a b : ℝ) := by
    exact_mod_cast hcard_comb
  dsimp [μ, s] at hmain_comb herr_comb hL_real hR_real hcard_real ⊢
  linarith

/-! ### Truncated Weighted Totient Sums -/

/-- Truncated weighted totient sum
$\mathcal{B}_\mu(r, w) = \sum_{e \ge 1} (\min(\mu, e/r) - e/(r+w))_+ \frac{\varphi(e)}{e}$. -/
noncomputable def weightedTruncatedSum (μ : ℝ) (r w : ℕ) : ℝ :=
  ∑ e ∈ Finset.Ico 1 ⌈μ * ((r : ℝ) + (w : ℝ))⌉₊,
    max (min μ ((e : ℝ) / (r : ℝ)) - (e : ℝ) / ((r : ℝ) + (w : ℝ))) 0 *
      ((e.totient : ℝ) / (e : ℝ))

/-- Definitional unfolding of `weightedTruncatedSum`. -/
lemma weightedTruncatedSum_def (μ : ℝ) (r w : ℕ) :
    weightedTruncatedSum μ r w =
      ∑ e ∈ Finset.Ico 1 ⌈μ * ((r : ℝ) + (w : ℝ))⌉₊,
        max (min μ ((e : ℝ) / (r : ℝ)) - (e : ℝ) / ((r : ℝ) + (w : ℝ))) 0 *
          ((e.totient : ℝ) / (e : ℝ)) :=
  rfl

/-- At `μ = 0`, `weightedTruncatedSum 0 r w = 0`. -/
@[simp, grind =]
lemma weightedTruncatedSum_zero_left (r w : ℕ) : weightedTruncatedSum 0 r w = 0 := by
  simp [weightedTruncatedSum_def]

/-- Non-negativity of `weightedTruncatedSum`. -/
theorem weightedTruncatedSum_nonneg (μ : ℝ) (r w : ℕ) : 0 ≤ weightedTruncatedSum μ r w := by
  rw [weightedTruncatedSum_def]
  exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (le_max_right _ _) (by positivity)

/-- Shifted truncated weighted totient sum
$\mathcal{B}_{\mu, b}(r, w) = \sum_{e \ge 1} (\min(\mu, (1 - 1/b)e/r) - e/(r+w))_+
\frac{\varphi(e)}{e}$. -/
noncomputable def weightedShiftedTruncatedSum (μ : ℝ) (b r w : ℕ) : ℝ :=
  ∑ e ∈ Finset.Ico 1 ⌈μ * ((r : ℝ) + (w : ℝ))⌉₊,
    max (min μ ((1 - 1 / (b : ℝ)) * ((e : ℝ) / (r : ℝ))) - (e : ℝ) / ((r : ℝ) + (w : ℝ))) 0 *
      ((e.totient : ℝ) / (e : ℝ))

/-- Definitional unfolding of `weightedShiftedTruncatedSum`. -/
lemma weightedShiftedTruncatedSum_def (μ : ℝ) (b r w : ℕ) :
    weightedShiftedTruncatedSum μ b r w =
      ∑ e ∈ Finset.Ico 1 ⌈μ * ((r : ℝ) + (w : ℝ))⌉₊,
        max (min μ ((1 - 1 / (b : ℝ)) * ((e : ℝ) / (r : ℝ))) -
            (e : ℝ) / ((r : ℝ) + (w : ℝ))) 0 *
          ((e.totient : ℝ) / (e : ℝ)) :=
  rfl

/-- At `μ = 0`, `weightedShiftedTruncatedSum 0 b r w = 0`. -/
@[simp, grind =]
lemma weightedShiftedTruncatedSum_zero_left (b r w : ℕ) :
    weightedShiftedTruncatedSum 0 b r w = 0 := by
  simp [weightedShiftedTruncatedSum_def]

/-- Non-negativity of `weightedShiftedTruncatedSum`. -/
theorem weightedShiftedTruncatedSum_nonneg (μ : ℝ) (b r w : ℕ) :
    0 ≤ weightedShiftedTruncatedSum μ b r w := by
  rw [weightedShiftedTruncatedSum_def]
  exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (le_max_right _ _) (by positivity)

/-- Exact totient-increment identity for `weightedTruncatedSum`: for $\mu > 0$ and $r, w \ge 1$,
$\mathcal{B}_\mu(r, w) = \mu (S(\mu(r + w)) - S(\mu r))$. -/
theorem weightedTruncatedSum_eq_mul_sub {μ : ℝ} (hμ : 0 < μ) {r w : ℕ} (hr : 1 ≤ r) (hw : 1 ≤ w) :
    weightedTruncatedSum μ r w =
      μ * (totientS (μ * ((r : ℝ) + (w : ℝ))) - totientS (μ * (r : ℝ))) := by
  set X : ℝ := μ * ((r : ℝ) + (w : ℝ))
  set Y : ℝ := μ * (r : ℝ)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  have hY_pos : 0 < Y := mul_pos hμ hr_pos
  have hX_pos : 0 < X := mul_pos hμ (by linarith)
  have hYX : Y ≤ X := by dsimp [X, Y]; nlinarith
  have hceil_Y : 1 ≤ ⌈Y⌉₊ := Nat.one_le_ceil_iff.mpr hY_pos
  have hceil_YX : ⌈Y⌉₊ ≤ ⌈X⌉₊ := Nat.ceil_le_ceil hYX
  have hIco_split : Finset.Ico 1 ⌈X⌉₊ = Finset.Ico 1 ⌈Y⌉₊ ∪ Finset.Ico ⌈Y⌉₊ ⌈X⌉₊ := by
    ext e
    simp only [Finset.mem_union, Finset.mem_Ico]
    omega
  have hIco_disj : Disjoint (Finset.Ico 1 ⌈Y⌉₊) (Finset.Ico ⌈Y⌉₊ ⌈X⌉₊) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [Finset.mem_Ico] at he1 he2
    omega
  rw [weightedTruncatedSum_def, hIco_split, Finset.sum_union hIco_disj]
  have hsum1 :
      ∑ e ∈ Finset.Ico 1 ⌈Y⌉₊,
          max (min μ ((e : ℝ) / (r : ℝ)) - (e : ℝ) / ((r : ℝ) + (w : ℝ))) 0 *
            ((e.totient : ℝ) / (e : ℝ)) =
        ∑ e ∈ Finset.Ico 1 ⌈Y⌉₊,
          (μ * (1 - (e : ℝ) / X) - μ * (1 - (e : ℝ) / Y)) * ((e.totient : ℝ) / (e : ℝ)) := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he_ltY : (e : ℝ) < Y := Nat.lt_ceil.mp (Finset.mem_Ico.mp he).2
    have he_r_lt : (e : ℝ) / (r : ℝ) < μ := (div_lt_iff₀ hr_pos).mpr he_ltY
    have hmin : min μ ((e : ℝ) / (r : ℝ)) = (e : ℝ) / (r : ℝ) := min_eq_right he_r_lt.le
    have hrw_pos : (0 : ℝ) < (r : ℝ) + (w : ℝ) := by linarith
    have hdiff_nn : 0 ≤ (e : ℝ) / (r : ℝ) - (e : ℝ) / ((r : ℝ) + (w : ℝ)) := by
      rw [sub_nonneg]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg e) hr_pos (by linarith)
    rw [hmin, max_eq_left hdiff_nn]
    congr 1
    dsimp [X, Y]
    field_simp
    ring
  have hsum2 :
      ∑ e ∈ Finset.Ico ⌈Y⌉₊ ⌈X⌉₊,
          max (min μ ((e : ℝ) / (r : ℝ)) - (e : ℝ) / ((r : ℝ) + (w : ℝ))) 0 *
            ((e.totient : ℝ) / (e : ℝ)) =
        ∑ e ∈ Finset.Ico ⌈Y⌉₊ ⌈X⌉₊, μ * (1 - (e : ℝ) / X) * ((e.totient : ℝ) / (e : ℝ)) := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Finset.mem_Ico] at he
    have hY_le : Y ≤ (e : ℝ) := Nat.ceil_le.mp he.1
    have he_ltX : (e : ℝ) < X := Nat.lt_ceil.mp he.2
    have hμ_le : μ ≤ (e : ℝ) / (r : ℝ) := (le_div_iff₀ hr_pos).mpr hY_le
    have hmin : min μ ((e : ℝ) / (r : ℝ)) = μ := min_eq_left hμ_le
    have hrw_pos : (0 : ℝ) < (r : ℝ) + (w : ℝ) := by linarith
    have he_rw_lt : (e : ℝ) / ((r : ℝ) + (w : ℝ)) < μ := (div_lt_iff₀ hrw_pos).mpr he_ltX
    have hdiff_nn : 0 ≤ μ - (e : ℝ) / ((r : ℝ) + (w : ℝ)) := sub_nonneg.mpr he_rw_lt.le
    rw [hmin, max_eq_left hdiff_nn]
    congr 1
    dsimp [X]
    field_simp
  rw [hsum1, hsum2, totientS_def, totientS_def, ite_eq_left hX_pos, ite_eq_left hY_pos]
  have hX_split :
      μ * ∑ e ∈ Finset.Ico 1 ⌈X⌉₊, (1 - (e : ℝ) / X) * ((e.totient : ℝ) / (e : ℝ)) =
        ∑ e ∈ Finset.Ico 1 ⌈Y⌉₊, μ * (1 - (e : ℝ) / X) * ((e.totient : ℝ) / (e : ℝ)) +
          ∑ e ∈ Finset.Ico ⌈Y⌉₊ ⌈X⌉₊, μ * (1 - (e : ℝ) / X) * ((e.totient : ℝ) / (e : ℝ)) := by
    rw [hIco_split, Finset.sum_union hIco_disj, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun e _ ↦ by ring
  have hY_mul :
      μ * ∑ e ∈ Finset.Ico 1 ⌈Y⌉₊, (1 - (e : ℝ) / Y) * ((e.totient : ℝ) / (e : ℝ)) =
        ∑ e ∈ Finset.Ico 1 ⌈Y⌉₊, μ * (1 - (e : ℝ) / Y) * ((e.totient : ℝ) / (e : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ by ring
  rw [mul_sub, hX_split, hY_mul]
  have hsub1 :
      ∑ e ∈ Finset.Ico 1 ⌈Y⌉₊,
          (μ * (1 - (e : ℝ) / X) - μ * (1 - (e : ℝ) / Y)) * ((e.totient : ℝ) / (e : ℝ)) =
        ∑ e ∈ Finset.Ico 1 ⌈Y⌉₊, μ * (1 - (e : ℝ) / X) * ((e.totient : ℝ) / (e : ℝ)) -
          ∑ e ∈ Finset.Ico 1 ⌈Y⌉₊, μ * (1 - (e : ℝ) / Y) * ((e.totient : ℝ) / (e : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hsub1]
  ring

/-- Lower bound on `weightedTruncatedSum`: for $\mu \ge 1$ and $r, w \ge 1$,
$\mathcal{B}_\mu(r, w) \ge \mu^2 w / 4$. -/
theorem weightedTruncatedSum_ge {μ : ℝ} (hμ : 1 ≤ μ) {r w : ℕ} (hr : 1 ≤ r) (hw : 1 ≤ w) :
    μ ^ 2 * (w : ℝ) / 4 ≤ weightedTruncatedSum μ r w := by
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
  rw [weightedTruncatedSum_eq_mul_sub hμ_pos hr hw]
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hx : 1 ≤ μ * (r : ℝ) := one_le_mul_of_one_le_of_one_le hμ hr1
  have hy : 1 ≤ μ * (w : ℝ) := one_le_mul_of_one_le_of_one_le hμ hw1
  have hinc := totientS_add_sub_ge_of_one_le hx hy
  rw [← mul_add] at hinc
  have hmul := mul_le_mul_of_nonneg_left hinc hμ_pos.le
  linarith

/-- Lipschitz comparison between `weightedTruncatedSum` and `weightedShiftedTruncatedSum`:
for $\mu \ge 1$ and $b, r, w \ge 1$,
$\mathcal{B}_\mu(r, w) - \mathcal{B}_{\mu, b}(r, w) \le \frac{\mu^2 (r + w)^2}{b r}$. -/
theorem weightedTruncatedSum_sub_shifted_le {μ : ℝ} (hμ : 1 ≤ μ) {b r w : ℕ}
    (hb : 1 ≤ b) (hr : 1 ≤ r) (hw : 1 ≤ w) :
    weightedTruncatedSum μ r w - weightedShiftedTruncatedSum μ b r w ≤
      μ ^ 2 * ((r : ℝ) + (w : ℝ)) ^ 2 / ((b : ℝ) * (r : ℝ)) := by
  rw [weightedTruncatedSum_def, weightedShiftedTruncatedSum_def, ← Finset.sum_sub_distrib]
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
  have hX_pos : 0 < μ * ((r : ℝ) + (w : ℝ)) := mul_pos hμ_pos (by linarith)
  have hterm : ∀ e ∈ Finset.Ico 1 ⌈μ * ((r : ℝ) + (w : ℝ))⌉₊,
      max (min μ ((e : ℝ) / (r : ℝ)) - (e : ℝ) / ((r : ℝ) + (w : ℝ))) 0 *
          ((e.totient : ℝ) / (e : ℝ)) -
        max (min μ ((1 - 1 / (b : ℝ)) * ((e : ℝ) / (r : ℝ))) -
            (e : ℝ) / ((r : ℝ) + (w : ℝ))) 0 *
          ((e.totient : ℝ) / (e : ℝ)) ≤
      (e.totient : ℝ) / ((b : ℝ) * (r : ℝ)) := by
    intro e he
    have he1 : 1 ≤ e := (Finset.mem_Ico.mp he).1
    have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
    set x : ℝ := (e : ℝ) / (r : ℝ)
    set y : ℝ := (1 - 1 / (b : ℝ)) * ((e : ℝ) / (r : ℝ))
    set c : ℝ := (e : ℝ) / ((r : ℝ) + (w : ℝ))
    have hyx : y ≤ x := by
      have hx_nn : 0 ≤ x := by dsimp [x]; positivity
      have h1_le : 1 - 1 / (b : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
      dsimp [y]
      nlinarith
    have hmin_diff : min μ x - min μ y ≤ x - y := by
      rcases le_total μ x with hμx | hxμ <;> rcases le_total μ y with hμy | hyμ
      · rw [min_eq_left hμx, min_eq_left hμy]; linarith
      · rw [min_eq_left hμx, min_eq_right hyμ]; linarith
      · rw [min_eq_right hxμ, min_eq_left hμy]; linarith
      · rw [min_eq_right hxμ, min_eq_right hyμ]
    have hmin_le : min μ y ≤ min μ x := min_le_min_left μ hyx
    have hmax_diff : max (min μ x - c) 0 - max (min μ y - c) 0 ≤ min μ x - min μ y := by
      rcases le_total (min μ x - c) 0 with hx0 | hx0 <;>
          rcases le_total (min μ y - c) 0 with hy0 | hy0 <;>
        simp only [max_eq_right, max_eq_left, *] <;> linarith
    have hxy_eq : x - y = (e : ℝ) / ((b : ℝ) * (r : ℝ)) := by
      dsimp [x, y]
      field_simp
      ring
    have hdiff_le : max (min μ x - c) 0 - max (min μ y - c) 0 ≤ (e : ℝ) / ((b : ℝ) * (r : ℝ)) :=
      hmax_diff.trans (hmin_diff.trans hxy_eq.le)
    rw [← sub_mul]
    have hmul := mul_le_mul_of_nonneg_right hdiff_le (by positivity : 0 ≤ (e.totient : ℝ) / (e : ℝ))
    have hid : ((e : ℝ) / ((b : ℝ) * (r : ℝ))) * ((e.totient : ℝ) / (e : ℝ)) =
        (e.totient : ℝ) / ((b : ℝ) * (r : ℝ)) := by
      field_simp
    exact hmul.trans_eq hid
  have hsum_le :
      ∑ e ∈ Finset.Ico 1 ⌈μ * ((r : ℝ) + (w : ℝ))⌉₊,
          (max (min μ ((e : ℝ) / (r : ℝ)) - (e : ℝ) / ((r : ℝ) + (w : ℝ))) 0 *
              ((e.totient : ℝ) / (e : ℝ)) -
            max (min μ ((1 - 1 / (b : ℝ)) * ((e : ℝ) / (r : ℝ))) -
                (e : ℝ) / ((r : ℝ) + (w : ℝ))) 0 *
              ((e.totient : ℝ) / (e : ℝ))) ≤
        (∑ e ∈ Finset.Ico 1 ⌈μ * ((r : ℝ) + (w : ℝ))⌉₊, (e.totient : ℝ)) /
          ((b : ℝ) * (r : ℝ)) := by
    calc
      _ ≤ ∑ e ∈ Finset.Ico 1 ⌈μ * ((r : ℝ) + (w : ℝ))⌉₊,
            (e.totient : ℝ) / ((b : ℝ) * (r : ℝ)) := Finset.sum_le_sum hterm
      _ = (∑ e ∈ Finset.Ico 1 ⌈μ * ((r : ℝ) + (w : ℝ))⌉₊, (e.totient : ℝ)) /
            ((b : ℝ) * (r : ℝ)) := by
          rw [← Finset.sum_div]
  have hceil_pos : 1 ≤ ⌈μ * ((r : ℝ) + (w : ℝ))⌉₊ := Nat.one_le_ceil_iff.mpr hX_pos
  set N : ℕ := ⌈μ * ((r : ℝ) + (w : ℝ))⌉₊ - 1
  have hIco_eq : Finset.Ico 1 ⌈μ * ((r : ℝ) + (w : ℝ))⌉₊ = Finset.Icc 1 N := by
    ext e
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hN_lt : (N : ℝ) < μ * ((r : ℝ) + (w : ℝ)) := by
    by_cases hN0 : N = 0
    · rw [hN0]; simpa using hX_pos
    · exact Nat.lt_ceil.mp (by omega)
  have htot_le : ∑ e ∈ Finset.Ico 1 ⌈μ * ((r : ℝ) + (w : ℝ))⌉₊, (e.totient : ℝ) ≤
      μ ^ 2 * ((r : ℝ) + (w : ℝ)) ^ 2 := by
    rw [hIco_eq]
    have h1 := Nat.sum_totient_le_sq_real N
    have h2 : (N : ℝ) ^ 2 ≤ (μ * ((r : ℝ) + (w : ℝ))) ^ 2 := by gcongr
    calc
      ∑ e ∈ Finset.Icc 1 N, (e.totient : ℝ) ≤ (N : ℝ) ^ 2 := h1
      _ ≤ (μ * ((r : ℝ) + (w : ℝ))) ^ 2 := h2
      _ = μ ^ 2 * ((r : ℝ) + (w : ℝ)) ^ 2 := by ring
  exact hsum_le.trans (div_le_div_of_nonneg_right htot_le (by positivity))

end Papers.arxiv_2607_23302

