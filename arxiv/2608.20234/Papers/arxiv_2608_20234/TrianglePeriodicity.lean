module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Gravel, "Algorithms, Complexity, and
   Entropy of the Bernard-Letac Fair-Sampling Construction", arXiv:2608.20234 (v2),
   https://arxiv.org/abs/2608.20234. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2608_20234.Defs
public import Papers.arxiv_2608_20234.KummerAndFairness
public import Papers.arxiv_2608_20234.Algorithms
public import Papers.arxiv_2608_20234.AvoidingPitfall
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Triangle Theorem, Membership Oracle, and Periodicity Lookup

Formalization of Theorem `thm:triangle`, Proposition `prop:alg3` (Algorithm 3), Theorem
`thm:periodicity`, and Proposition `prop:alg4` (Algorithm 4) of `arXiv:2608.20234v2`
(*Algorithms, Complexity, and Entropy of the Bernard--Letac Fair-Sampling Construction* by Claude
Gravel).

## Main declarations

- `natDigitDeg_le_monDeg`, `monDeg_eq_bot_iff`, `monDeg_eq_nat_log_sup`, `unbotD_monDeg_eq`,
  `lt_pow_succ_unbotD_monDeg`: `p`-adic highest-digit degree helpers.
- `thm_triangle`, `thm_triangle_mem_Hm`, `IsShallowPerturbation`, `algMembershipRun`,
  `algMembership`, `algMembershipSteps`, `prop_alg3`: Triangle Theorem (`thm:triangle`) and
  Algorithm 3.
- `intPadicOrder`, `le_intPadicOrder_of_dvd`, `thm_periodicity_dvd`, `thm_periodicity`,
  `algLookupPeriod`, `algLookupTable`, `algLookupQuery`, `prop_alg4`,
  `prop_alg4_short_table_counterexample`: Periodicity Theorem (`thm:periodicity`) and Algorithm 4.

## Source correspondence

Read against `manuscript_arxiv_v2.tex` (`arXiv:2608.20234v2`):
- Section 2 (`\label{thm:triangle}`,
  L349–376): `thm_triangle`, `algMembership`, `prop_alg3`.
- Section 2 (`\label{thm:periodicity}`,
  L380–411): `thm_periodicity`, `algLookupTable`, `prop_alg4`,
  `prop_alg4_short_table_counterexample`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2608_20234

/-! ### Degree, Finsupp, and p-adic valuation helpers -/

section DegreeHelpers
variable {I : Type*}

private lemma bddAbove_range_natDigitDeg (p : ℕ) (x : I →₀ ℕ) :
    BddAbove (Set.range fun i ↦ natDigitDeg p (x i)) := by
  classical
  let s : Finset (WithBot ℕ) := insert ⊥ (x.support.image fun i ↦ natDigitDeg p (x i))
  refine ⟨s.max' (Finset.insert_nonempty _ _), ?_⟩; rintro _ ⟨i, rfl⟩
  refine Finset.le_max' s _ ?_; dsimp only
  by_cases hi : i ∈ x.support
  · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)
  · rw [Finsupp.notMem_support_iff.mp hi, natDigitDeg_zero]; exact Finset.mem_insert_self _ _

/-- `natDigitDeg p (x i)` is bounded above by `monDeg p x`. -/
lemma natDigitDeg_le_monDeg (p : ℕ) (x : I →₀ ℕ) (i : I) : natDigitDeg p (x i) ≤ monDeg p x := by
  rw [monDeg_def]; exact le_ciSup (bddAbove_range_natDigitDeg p x) i

/-- `monDeg p x = ⊥` iff `x = 0`. -/
@[simp, grind =] lemma monDeg_eq_bot_iff (p : ℕ) (x : I →₀ ℕ) : monDeg p x = ⊥ ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun h ↦ by subst h; exact monDeg_zero p⟩
  ext i; by_contra hxi; have hle := natDigitDeg_le_monDeg p x i
  rw [hx, natDigitDeg_of_ne_zero hxi] at hle; exact not_lt_of_ge hle (WithBot.bot_lt_coe _)

/-- For `x ≠ 0`, `monDeg p x = (Nat.log p (x.support.sup x) : WithBot ℕ)`. -/
lemma monDeg_eq_nat_log_sup (p : ℕ) {x : I →₀ ℕ} (hx : x ≠ 0) :
    monDeg p x = (Nat.log p (x.support.sup x) : WithBot ℕ) := by
  obtain ⟨i₀, hi₀, hmax⟩ := x.support.exists_max_image x (Finsupp.support_nonempty_iff.mpr hx)
  have hsup : x.support.sup x = x i₀ := le_antisymm (Finset.sup_le hmax) (Finset.le_sup hi₀)
  have : Nonempty I := ⟨i₀⟩; refine le_antisymm ?_ ?_
  · rw [monDeg_def]; refine ciSup_le fun i ↦ ?_; by_cases hi : x i = 0
    · simp [hi]
    · rw [natDigitDeg_of_ne_zero hi]; exact WithBot.coe_le_coe.mpr
        (Nat.log_mono_right (Finset.le_sup (Finsupp.mem_support_iff.mpr hi)))
  · rw [hsup, ← natDigitDeg_of_ne_zero (Finsupp.mem_support_iff.mp hi₀)]
    exact natDigitDeg_le_monDeg p x i₀

/-- `WithBot.unbotD 0 (monDeg p x)` equals `Nat.log p (x.support.sup x)`. -/
lemma unbotD_monDeg_eq (p : ℕ) (x : I →₀ ℕ) :
    (monDeg p x).unbotD 0 = Nat.log p (x.support.sup x) := by
  by_cases hx : x = 0 <;> simp [monDeg_eq_nat_log_sup, hx]

/-- For `2 ≤ p`, every coordinate satisfies `x i < p ^ ((monDeg p x).unbotD 0 + 1)`. -/
lemma lt_pow_succ_unbotD_monDeg {p : ℕ} (hp : 2 ≤ p) (x : I →₀ ℕ) (i : I) :
    x i < p ^ ((monDeg p x).unbotD 0 + 1) := by
  classical
  rw [unbotD_monDeg_eq]
  have hle : x i ≤ x.support.sup x := if hi : i ∈ x.support then Finset.le_sup hi
    else by rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
  exact lt_of_le_of_lt hle (Nat.lt_pow_succ_log_self (by omega) _)


private lemma padicValNat_eq_factorization' {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    padicValNat p n = n.factorization p := by
  rw [Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp.out]

end DegreeHelpers

/-! ### Triangle Theorem and Algorithm 3 (`thm:triangle`, `prop:alg3`, `alg:membership`) -/

section TriangleAlgorithm
variable {I : Type*}

private lemma natDigitSum_eq_mod_add_div {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    natDigitSum p n = n % p + natDigitSum p (n / p) := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [natDigitSum_def, Nat.digits_eq_cons_digits_div (by omega) hn, List.sum_cons, natDigitSum_def]

private lemma natDigitSum_le_self' {p : ℕ} (hp : 2 ≤ p) : ∀ n : ℕ, natDigitSum p n ≤ n := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  have := ih (n / p) (Nat.div_lt_self hn (by omega))
  rw [natDigitSum_eq_mod_add_div hp n]; nlinarith [Nat.div_add_mod n p]

private lemma natDigitSum_succ_le {p : ℕ} (hp : 2 ≤ p) :
    ∀ n : ℕ, natDigitSum p (n + 1) ≤ natDigitSum p n + 1 := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  rw [natDigitSum_eq_mod_add_div hp (n + 1), natDigitSum_eq_mod_add_div hp n]
  have hd := Nat.div_add_mod n p; have hm := Nat.mod_lt n (by omega : 0 < p)
  by_cases h : n % p + 1 < p
  · rw [show n + 1 = p * (n / p) + (n % p + 1) by linarith, Nat.mul_add_mod,
      Nat.mod_eq_of_lt h, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, add_zero]; omega
  · have hpeq : n % p + 1 = p := by omega
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp at hpeq; omega
    · have := ih (n / p) (Nat.div_lt_self hn_pos (by omega))
      rw [show n + 1 = p * (n / p + 1) by nlinarith, Nat.mul_mod_right,
        Nat.mul_div_right _ (by omega)]; omega

private lemma natDigitSum_add_le {p : ℕ} (hp : 2 ≤ p) (a b : ℕ) :
    natDigitSum p (a + b) ≤ natDigitSum p a + natDigitSum p b := by
  suffices h : ∀ n a b, a + b = n →
      natDigitSum p (a + b) ≤ natDigitSum p a + natDigitSum p b from h _ a b rfl
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro a b hn; rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne b 0 with rfl | hb; · simp
  let q := (a % p + b % p) / p
  have hda := Nat.div_add_mod a p; have hdb := Nat.div_add_mod b p
  have hdq : p * q + (a % p + b % p) % p = a % p + b % p := Nat.div_add_mod _ p
  have hq_le : q ≤ 1 := Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by
    have := Nat.mod_lt a (by omega : 0 < p); have := Nat.mod_lt b (by omega : 0 < p); omega))
  have ih1 := ih (a / p + b / p) (by
    have := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega : 1 < p)
    have := Nat.div_le_self b p; omega) (a / p) (b / p) rfl
  have hq_step : natDigitSum p (a / p + b / p + q) ≤ natDigitSum p (a / p + b / p) + q := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq_le with hq0 | hq1
    · simp [hq0]
    · rw [hq1]; exact natDigitSum_succ_le hp _
  rw [natDigitSum_eq_mod_add_div hp (a + b), natDigitSum_eq_mod_add_div hp a,
    natDigitSum_eq_mod_add_div hp b,
    show a + b = p * (a / p + b / p + q) + (a % p + b % p) % p by linarith, Nat.mul_add_mod,
    Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), add_zero]
  have hq_mul : q ≤ p * q := Nat.le_mul_of_pos_left q (by omega)
  omega

private lemma natDigitSum_finset_sum_le {ι : Type*} {p : ℕ} (hp : 2 ≤ p) (s : Finset ι)
    (f : ι → ℕ) : natDigitSum p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, natDigitSum p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (natDigitSum_add_le hp _ _).trans (Nat.add_le_add_left ih _)

private lemma natDigitSum_add_mul_pow {p : ℕ} (hp : 2 ≤ p) :
    ∀ k n m : ℕ, n < p ^ k → natDigitSum p (n + p ^ k * m) = natDigitSum p n + natDigitSum p m
  | 0, n, _, hn => by obtain rfl : n = 0 := Nat.lt_one_iff.mp (by simpa using hn); simp
  | k + 1, n, m, hn => by
    rw [natDigitSum_eq_mod_add_div hp (n + p ^ (k + 1) * m), natDigitSum_eq_mod_add_div hp n,
      show (n + p ^ (k + 1) * m) % p = n % p by
        rw [pow_succ', mul_assoc, Nat.add_mul_mod_self_left],
      show (n + p ^ (k + 1) * m) / p = n / p + p ^ k * m by
        rw [pow_succ', mul_assoc, Nat.add_mul_div_left _ _ (by omega)],
      natDigitSum_add_mul_pow hp k (n / p) m
        (Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hn)), add_assoc]

private lemma sum_range_baseDigit_add_mul_pow {p : ℕ} (hp : 2 ≤ p) (k n m : ℕ) (hn : n < p ^ k) :
    ∑ α ∈ Finset.range k, baseDigit p α (n + p ^ k * m) = natDigitSum p n := by
  have heq : ∀ α ∈ Finset.range k, baseDigit p α (n + p ^ k * m) = baseDigit p α n := by
    intro α hα; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt
      (Finset.mem_range.mp hα))
    rw [baseDigit_def, baseDigit_def, show p ^ k = p ^ α * (p * p ^ d) by
      rw [hd, pow_add, pow_succ']; ring, mul_assoc (p ^ α),
      Nat.add_mul_div_left _ _ (pow_pos (by omega) α), mul_assoc p, Nat.add_mul_mod_self_left]
  rw [Finset.sum_congr rfl heq]; clear heq
  induction k generalizing n with
  | zero => obtain rfl : n = 0 := Nat.lt_one_iff.mp (by simpa using hn); simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp_rw [show ∀ α, baseDigit p (α + 1) n = baseDigit p α (n / p) from fun α ↦ by
      simp [baseDigit_def, pow_succ', Nat.div_div_eq_div_mul],
      ih (n / p) (Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hn))]
    rw [show baseDigit p 0 n = n % p by simp [baseDigit_def],
      natDigitSum_eq_mod_add_div hp n, Nat.add_comm]

/-- Triangle Theorem (`thm:triangle`): if `η_i ∈ {1, -1}`, `z = x + η y ∈ 𝔐`,
`v_p(x_i) > d(y)` for every `i`, and `∑ η_i y_i ≥ 0`, then `v_p(c(x)) ≤ v_p(c(z))`. -/
theorem thm_triangle {p : ℕ} [hp : Fact p.Prime] {x y z : I →₀ ℕ} {η : I → ℤ}
    (hη : ∀ i, η i = 1 ∨ η i = -1)
    (hz : ∀ i, (z i : ℤ) = (x i : ℤ) + η i * (y i : ℤ))
    (hshal : ∀ i, WithBot.map (Nat.cast : ℕ → ℕ∞) (monDeg p y) <
      (natPadicOrder p (x i) : WithBot ℕ∞))
    (hwt : 0 ≤ ∑ i ∈ y.support, η i * (y i : ℤ)) :
    padicValNat p (multinomialCoeff x) ≤ padicValNat p (multinomialCoeff z) := by
  classical
  have hp2 : 2 ≤ p := hp.out.two_le; have hp_pos : 0 < p := hp.out.pos
  by_cases hy : y = 0
  · subst hy; have hzx : z = x := by
      ext i; exact Int.ofNat.inj (by simpa using hz i)
    rw [hzx]
  · set k := (monDeg p y).unbotD 0 + 1; have hpk_pos : 0 < p ^ k := pow_pos hp_pos k
    have hdvd : ∀ i, p ^ k ∣ x i := fun i ↦ by
      rcases eq_or_ne (x i) 0 with hxi | hxi; · simp [hxi]
      have hs := hshal i
      rw [monDeg_eq_nat_log_sup p hy, natPadicOrder_of_ne_zero hxi] at hs
      change ((Nat.log p (y.support.sup y) : ℕ∞) : WithBot ℕ∞) <
        ((padicValNat p (x i) : ℕ∞) : WithBot ℕ∞) at hs
      rw [WithBot.coe_lt_coe, ENat.natCast_lt_natCast, padicValNat_eq_factorization'] at hs
      exact (Nat.Prime.pow_dvd_iff_le_factorization hp.out hxi).mpr
        (by dsimp [k]; rw [unbotD_monDeg_eq]; omega)
    let Q : I →₀ ℕ := x.mapRange (· / p ^ k) (Nat.zero_div _)
    have hQ : ∀ i, x i = p ^ k * Q i := fun i ↦
      (Nat.mul_div_cancel' (hdvd i)).symm.trans (by simp [Q])
    let R : I →₀ ℕ := Finsupp.onFinset y.support
      (fun i ↦ if η i = -1 ∧ 0 < y i then 1 else 0)
      (fun i hi ↦ by
        by_contra h0; simp only [Finsupp.mem_support_iff, not_not] at h0; simp [h0] at hi)
    let B : I →₀ ℕ := Finsupp.onFinset y.support
      (fun i ↦ if η i = -1 ∧ 0 < y i then p ^ k - y i else if 0 < y i then y i else 0)
      (fun i hi ↦ by
        by_contra h0; simp only [Finsupp.mem_support_iff, not_not] at h0; simp [h0] at hi)
    have hR_le_Q : R ≤ Q := fun i ↦ by
      rw [Finsupp.onFinset_apply]; split_ifs with h
      · have hzi := hz i; rw [h.1] at hzi
        exact Nat.pos_of_ne_zero fun hq ↦ by have := hQ i; rw [hq, mul_zero] at this; omega
      · exact Nat.zero_le _
    have hB_lt : ∀ i, B i < p ^ k := fun i ↦ by
      have := lt_pow_succ_unbotD_monDeg hp2 y i; rw [Finsupp.onFinset_apply]; split_ifs <;> omega
    have hz_eq : ∀ i, z i = p ^ k * (Q - R) i + B i := fun i ↦ by
      have hzi := hz i; have hQi := hQ i; have hRi := hR_le_Q i
      have hy_lt : y i < p ^ k := lt_pow_succ_unbotD_monDeg hp2 y i
      rw [Finsupp.tsub_apply, Finsupp.onFinset_apply]; rw [Finsupp.onFinset_apply] at hRi ⊢
      rcases hη i with hη1 | hηm <;> rcases Nat.eq_zero_or_pos (y i) with hy0 | hy_pos
      · simp [hy0] at hzi ⊢; omega
      · simp [hη1, show (1 : ℤ) ≠ -1 by decide, hy_pos] at hzi ⊢; omega
      · simp [hy0] at hzi ⊢; omega
      · simp only [hηm, ↓reduceIte, hy_pos, and_self] at hzi hRi ⊢
        have hmul : p ^ k * (Q i - 1) + p ^ k = p ^ k * Q i := by
          rw [← mul_add_one, Nat.sub_add_cancel hRi]
        have hzx : z i + y i = x i := by omega
        rw [hQi, ← hmul] at hzx; omega
    have hBR_supp : B.support ⊆ y.support ∧ R.support ⊆ y.support :=
      ⟨Finsupp.support_onFinset_subset, Finsupp.support_onFinset_subset⟩
    have hBR_le : p ^ k * monWeight R ≤ monWeight B := by
      have hBwt : (monWeight B : ℤ) = ∑ i ∈ y.support, (B i : ℤ) := by
        rw [monWeight_def, Finsupp.sum, Nat.cast_sum,
          Finset.sum_subset hBR_supp.1 fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]]
      have hRwt : (monWeight R : ℤ) = ∑ i ∈ y.support, (R i : ℤ) := by
        rw [monWeight_def, Finsupp.sum, Nat.cast_sum,
          Finset.sum_subset hBR_supp.2 fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]]
      have hid : ∑ i ∈ y.support, ((B i : ℤ) - (p ^ k : ℤ) * (R i : ℤ)) =
          ∑ i ∈ y.support, η i * (y i : ℤ) := Finset.sum_congr rfl fun i hi ↦ by
        have hy_pos : 0 < y i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        have hy_lt : y i < p ^ k := lt_pow_succ_unbotD_monDeg hp2 y i
        rw [Finsupp.onFinset_apply, Finsupp.onFinset_apply]
        rcases hη i with hη1 | hηm
        · simp [hη1, hy_pos]
        · simp only [hηm, ↓reduceIte, hy_pos, and_self, Nat.cast_one, mul_one, neg_mul, one_mul]
          have hsub : ((p ^ k - y i : ℕ) : ℤ) = (p ^ k : ℤ) - (y i : ℤ) := Int.ofNat_sub hy_lt.le
          rw [hsub]; ring
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hBwt, ← hRwt] at hid
      exact_mod_cast (by linarith : (p ^ k : ℤ) * (monWeight R : ℤ) ≤ (monWeight B : ℤ))
    set D := monWeight B / p ^ k; set B' := monWeight B % p ^ k; set S := D - monWeight R
    have hRD : monWeight R ≤ D :=
      (Nat.le_div_iff_mul_le hpk_pos).mpr (by rw [mul_comm]; exact hBR_le)
    have hB_dm : monWeight B = B' + p ^ k * D := by
      have := Nat.div_add_mod (monWeight B) (p ^ k); dsimp [B', D]; linarith
    have hw_QR : monWeight (Q - R) + monWeight R = monWeight Q := by
      rw [← monWeight_add, tsub_add_cancel_of_le hR_le_Q]
    have hw_z : monWeight z = B' + p ^ k * (monWeight Q + S) := by
      rw [show z = p ^ k • (Q - R) + B by ext i; simp [hz_eq i], monWeight_add,
        monWeight_nsmul, hB_dm, show monWeight Q + S = monWeight (Q - R) + D by omega]; ring
    have hcarry_D : kummerCarry p B (k - 1) = D := by
      have hs := sum_mod_pow_succ_eq p hp2 B (k - 1)
      rw [show k - 1 + 1 = k by omega, show ∑ i ∈ B.support, B i % p ^ k = monWeight B by
        rw [monWeight_def, Finsupp.sum]; exact Finset.sum_congr rfl fun i _ ↦
          Nat.mod_eq_of_lt (hB_lt i)] at hs
      exact (Nat.mul_left_cancel hpk_pos (by dsimp [B', D] at hB_dm ⊢; linarith)).symm
    have hp1 : p * D = (p - 1) * D + D := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hp_pos]
    have hB_bound : (p - 1) * D + D + natDigitSum p B' ≤
        ∑ i ∈ y.support, natDigitSum p (B i) := by
      rw [← Finset.sum_subset hBR_supp.1 fun i _ hi ↦ by
        simp [Finsupp.notMem_support_iff.mp hi]]
      rcases eq_or_ne D 0 with hD0 | hDne
      · simp only [hD0, mul_zero, zero_add, add_zero]
        rw [show B' = ∑ i ∈ B.support, B i by
          rw [show B' = monWeight B by rw [hB_dm, hD0, mul_zero, add_zero], monWeight_def,
            Finsupp.sum]]
        exact natDigitSum_finset_sum_le hp2 _ _
      · have htel := kummerCarry_telescope hp2 B k
        simp only [show k ≠ 0 by omega, ↓reduceIte, hcarry_D] at htel
        have hdig_B : ∑ α ∈ Finset.range k, ∑ i ∈ B.support, baseDigit p α (B i) =
            ∑ i ∈ B.support, natDigitSum p (B i) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by
            simpa using sum_range_baseDigit_add_mul_pow hp2 k (B i) 0 (hB_lt i)
        have hdig_wt : ∑ α ∈ Finset.range k, baseDigit p α (monWeight B) = natDigitSum p B' := by
          conv_lhs => rw [hB_dm]
          exact sum_range_baseDigit_add_mul_pow hp2 k B' D (Nat.mod_lt _ hpk_pos)
        have hD_le := Finset.single_le_sum (f := fun α ↦ kummerCarry p B α)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega : k - 1 < k))
        have hC_le : natDigitSum p B' ≤ ∑ i ∈ B.support, natDigitSum p (B i) := by
          have hs := natDigitSum_add_mul_pow hp2 k B' D (Nat.mod_lt _ hpk_pos)
          rw [← hB_dm] at hs
          have h2 : natDigitSum p (monWeight B) ≤ ∑ i ∈ B.support, natDigitSum p (B i) := by
            rw [monWeight_def, Finsupp.sum]; exact natDigitSum_finset_sum_le hp2 _ _
          omega
        rw [hcarry_D] at hD_le; rw [hdig_B, hdig_wt] at htel
        have h1 : (p - 1) * ∑ α ∈ Finset.range k, kummerCarry p B α + D + natDigitSum p B' =
            ∑ i ∈ B.support, natDigitSum p (B i) := by omega
        have h2 : (p - 1) * D + D ≤ (p - 1) * ∑ α ∈ Finset.range k, kummerCarry p B α + D :=
          Nat.add_le_add_right (Nat.mul_le_mul_left (p - 1) hD_le) D
        omega
    let U : Finset I := Q.support ∪ y.support
    have hU_x : x.support ⊆ U := fun i hi ↦ Finset.mem_union_left _
      (Finsupp.mem_support_iff.mpr fun hqi ↦ Finsupp.mem_support_iff.mp hi (by simp [hQ i, hqi]))
    have hU_z : z.support ⊆ U := fun i hi ↦ by
      by_cases hqi : Q i = 0
      · refine Finset.mem_union_right _ (hBR_supp.1 (Finsupp.mem_support_iff.mpr fun hbi ↦ ?_))
        have hri : (Q - R) i = 0 := by rw [Finsupp.tsub_apply, hqi, Nat.zero_sub]
        exact Finsupp.mem_support_iff.mp hi (by rw [hz_eq i, hri, hbi, mul_zero, add_zero])
      · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hqi)
    have hsum_U : ∀ w : I →₀ ℕ, w.support ⊆ U →
        ∑ i ∈ w.support, natDigitSum p (w i) = ∑ i ∈ U, natDigitSum p (w i) := fun w hw ↦
      Finset.sum_subset hw fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]
    have hdig0 : ∀ m, natDigitSum p (p ^ k * m) = natDigitSum p m := fun m ↦ by
      simpa using natDigitSum_add_mul_pow hp2 k 0 m hpk_pos
    have hx_val := padicValNat_multinomialCoeff_eq_sub_digitSum_div (p := p) x
    have hz_val := padicValNat_multinomialCoeff_eq_sub_digitSum_div (p := p) z
    have hx_dig : ∑ i ∈ x.support, natDigitSum p (x i) = ∑ i ∈ U, natDigitSum p (Q i) := by
      rw [hsum_U x hU_x]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hQ i, hdig0]
    have hwx_dig : natDigitSum p (monWeight x) = natDigitSum p (monWeight Q) := by
      rw [show x = p ^ k • Q by ext i; simp [hQ i], monWeight_nsmul, hdig0]
    have hQ_le_U : natDigitSum p (monWeight Q) ≤ ∑ i ∈ U, natDigitSum p (Q i) := by
      rw [monWeight_def, Finsupp.sum, Finset.sum_subset (Finset.subset_union_left : Q.support ⊆ U)
        fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi]
      exact natDigitSum_finset_sum_le hp2 U Q
    have hz_dig : ∑ i ∈ z.support, natDigitSum p (z i) =
        (∑ i ∈ U, natDigitSum p ((Q - R) i)) + ∑ i ∈ U, natDigitSum p (B i) := by
      rw [hsum_U z hU_z, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hz_eq i, add_comm (p ^ k * _),
          natDigitSum_add_mul_pow hp2 k (B i) ((Q - R) i) (hB_lt i), add_comm]
    have hwz_dig : natDigitSum p (monWeight z) =
        natDigitSum p B' + natDigitSum p (monWeight Q + S) := by
      rw [hw_z]; exact natDigitSum_add_mul_pow hp2 k B' _ (Nat.mod_lt _ hpk_pos)
    have hz_le_U : natDigitSum p (monWeight z) ≤ ∑ i ∈ z.support, natDigitSum p (z i) := by
      rw [monWeight_def, Finsupp.sum]; exact natDigitSum_finset_sum_le hp2 z.support z
    have hQR_step : ∑ i ∈ U, natDigitSum p (Q i) ≤
        (∑ i ∈ U, natDigitSum p ((Q - R) i)) + monWeight R := by
      rw [show monWeight R = ∑ i ∈ U, R i by
        rw [monWeight_def, Finsupp.sum]
        exact Finset.sum_subset (hBR_supp.2.trans Finset.subset_union_right)
          fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finsupp.onFinset_apply]; split_ifs with hR1
      · have h1 : Q i = (Q - R) i + 1 := by
          have := hR_le_Q i; rw [Finsupp.onFinset_apply] at this
          rw [Finsupp.tsub_apply, Finsupp.onFinset_apply]
          simp only [hR1, and_self, ↓reduceIte] at this ⊢; omega
        rw [h1]; exact natDigitSum_succ_le hp2 _
      · rw [Finsupp.tsub_apply, Finsupp.onFinset_apply]; simp [hR1]
    have hQS_step : natDigitSum p (monWeight Q + S) ≤ natDigitSum p (monWeight Q) + S :=
      (natDigitSum_add_le hp2 _ _).trans (Nat.add_le_add_left (natDigitSum_le_self' hp2 S) _)
    have hB_U : ∑ i ∈ y.support, natDigitSum p (B i) = ∑ i ∈ U, natDigitSum p (B i) :=
      Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ by
        simp [Finsupp.notMem_support_iff.mp fun hm ↦ hi (hBR_supp.1 hm)]
    rw [hx_dig, hwx_dig] at hx_val; rw [hz_dig, hwz_dig] at hz_val hz_le_U
    rw [← hB_U] at hz_val
    exact Nat.le_of_mul_le_mul_left (by omega :
      (p - 1) * padicValNat p (multinomialCoeff x) ≤
        (p - 1) * padicValNat p (multinomialCoeff z)) (Nat.sub_pos_of_lt hp.out.one_lt)

/-- Membership preservation corollary of `thm_triangle`: `x ∈ H_{p^n}` implies `z ∈ H_{p^n}`. -/
theorem thm_triangle_mem_Hm {p : ℕ} [hp : Fact p.Prime] (n : ℕ) {x y z : I →₀ ℕ} {η : I → ℤ}
    (hη : ∀ i, η i = 1 ∨ η i = -1)
    (hz : ∀ i, (z i : ℤ) = (x i : ℤ) + η i * (y i : ℤ))
    (hshal : ∀ i, WithBot.map (Nat.cast : ℕ → ℕ∞) (monDeg p y) <
      (natPadicOrder p (x i) : WithBot ℕ∞))
    (hwt : 0 ≤ ∑ i ∈ y.support, η i * (y i : ℤ))
    (hx : x ∈ Hm I (p ^ n)) : z ∈ Hm I (p ^ n) := by
  rw [mem_Hm] at hx ⊢
  have h1 := (Nat.Prime.pow_dvd_iff_le_factorization hp.out (multinomialCoeff_pos x).ne').mp hx
  rw [← padicValNat_eq_factorization'] at h1
  exact (Nat.Prime.pow_dvd_iff_le_factorization hp.out (multinomialCoeff_pos z).ne').mpr
    (by rw [← padicValNat_eq_factorization']; exact h1.trans (thm_triangle hη hz hshal hwt))

/-- Shallow perturbation condition in Algorithm 3 (`alg:membership`): `g ≤ x` and
`v_p(g_i) > d(x - g)` for every `i`. -/
def IsShallowPerturbation (p : ℕ) (g x : I →₀ ℕ) : Prop :=
  g ≤ x ∧ ∀ i : I, WithBot.map (Nat.cast : ℕ → ℕ∞) (monDeg p (x - g)) <
    (natPadicOrder p (g i) : WithBot ℕ∞)
/-- Definitional unfolding of `IsShallowPerturbation`. -/
lemma isShallowPerturbation_def (p : ℕ) (g x : I →₀ ℕ) :
    IsShallowPerturbation p g x ↔
      g ≤ x ∧ ∀ i : I, WithBot.map (Nat.cast : ℕ → ℕ∞) (monDeg p (x - g)) <
        (natPadicOrder p (g i) : WithBot ℕ∞) := by rfl

private noncomputable def algMembershipAux (p : ℕ) (x : I →₀ ℕ) :
    List (I →₀ ℕ) → ℕ → Option ℕ
  | [], _ => none
  | g :: gs, steps => by
    classical exact if IsShallowPerturbation p g x then some (steps + 1)
      else algMembershipAux p x gs (steps + 1)

/-- Executable runner of Algorithm 3 (`alg:membership`), returning `(decision, steps)`. -/
noncomputable def algMembershipRun (p n : ℕ) (G : List (I →₀ ℕ)) (x : I →₀ ℕ) : Bool × ℕ :=
  match algMembershipAux p x G 0 with
  | some steps => (true, steps)
  | none => (decide (n ≤ algKummer p x), G.length + algKummerSteps p x)
/-- Boolean membership decision of Algorithm 3 (`alg:membership`). -/
noncomputable def algMembership (p n : ℕ) (G : List (I →₀ ℕ)) (x : I →₀ ℕ) : Bool :=
  (algMembershipRun p n G x).1
/-- Step count executed by Algorithm 3 (`alg:membership`). -/
noncomputable def algMembershipSteps (p n : ℕ) (G : List (I →₀ ℕ)) (x : I →₀ ℕ) : ℕ :=
  (algMembershipRun p n G x).2
/-- Definitional unfolding of `algMembership`. -/
lemma algMembership_def (p n : ℕ) (G : List (I →₀ ℕ)) (x : I →₀ ℕ) :
    algMembership p n G x = (algMembershipRun p n G x).1 := by rfl
/-- Definitional unfolding of `algMembershipSteps`. -/
lemma algMembershipSteps_def (p n : ℕ) (G : List (I →₀ ℕ)) (x : I →₀ ℕ) :
    algMembershipSteps p n G x = (algMembershipRun p n G x).2 := by rfl

private lemma algMembershipAux_spec (p : ℕ) (x : I →₀ ℕ) :
    ∀ (G : List (I →₀ ℕ)) (s : ℕ),
      (∃ steps, algMembershipAux p x G s = some steps ∧ steps ≤ s + G.length ∧
        ∃ g ∈ G, IsShallowPerturbation p g x) ∨
      (algMembershipAux p x G s = none ∧ ∀ g ∈ G, ¬ IsShallowPerturbation p g x)
  | [], _ => Or.inr ⟨rfl, fun _ h ↦ by simp at h⟩
  | g :: gs, s => by
    classical
    rw [algMembershipAux.eq_2]; split_ifs with h
    · exact Or.inl ⟨s + 1, rfl, by simp, g, by simp, h⟩
    · rcases algMembershipAux_spec p x gs (s + 1) with
        ⟨steps, hsome, hle, g', hg', hsh⟩ | ⟨hnone, hall⟩
      · exact Or.inl ⟨steps, hsome, by simp only [List.length_cons]; omega, g', by simp [hg'], hsh⟩
      · refine Or.inr ⟨hnone, fun g' hg' ↦ ?_⟩
        rcases List.mem_cons.mp hg' with rfl | hgs <;> [exact h; exact hall g' hgs]

private lemma padicValNat_mc_pow_nsmul {p : ℕ} [hp : Fact p.Prime] (n : ℕ) (y : I →₀ ℕ) :
    padicValNat p (multinomialCoeff ((p ^ n) • y)) = padicValNat p (multinomialCoeff y) := by
  classical
  have hp2 : 2 ≤ p := hp.out.two_le; have hpn_pos : 0 < p ^ n := pow_pos hp.out.pos n
  have hdig0 : ∀ m, natDigitSum p (p ^ n * m) = natDigitSum p m := fun m ↦ by
    simpa using natDigitSum_add_mul_pow hp2 n 0 m hpn_pos
  have h1 := padicValNat_multinomialCoeff_eq_sub_digitSum_div (p := p) ((p ^ n) • y)
  have h2 := padicValNat_multinomialCoeff_eq_sub_digitSum_div (p := p) y
  rw [show ((p ^ n) • y).support = y.support by
    ext i; simp [Finsupp.mem_support_iff, hp.out.ne_zero], monWeight_nsmul] at h1
  simp_rw [Finsupp.smul_apply, smul_eq_mul, hdig0] at h1
  rw [← h2] at h1; exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.out.one_lt) h1

/-- Correctness, deep-generator existence, and step bounds for Algorithm 3 (`prop:alg3`). -/
theorem prop_alg3 {p : ℕ} [hp : Fact p.Prime] (n : ℕ) (G : List (I →₀ ℕ)) :
    ((∀ g ∈ G, g ∈ Hm I (p ^ n)) →
      ∀ x : I →₀ ℕ, algMembership p n G x = true ↔ x ∈ Hm I (p ^ n)) ∧
    (∀ y : I →₀ ℕ, y ∈ Hm I (p ^ n) →
      (p ^ n) • y ∈ Hm I (p ^ n) ∧
      ∀ i : I, (n : ℕ∞) ≤ natPadicOrder p (((p ^ n) • y) i)) ∧
    (∀ x : I →₀ ℕ, (∃ g ∈ G, IsShallowPerturbation p g x) →
      algMembership p n G x = true ∧ algMembershipSteps p n G x ≤ G.length) ∧
    (∀ x : I →₀ ℕ, algMembershipSteps p n G x ≤ G.length + algKummerSteps p x) := by
  refine ⟨fun hG x ↦ ?_, fun y hy ↦ ⟨?_, fun i ↦ ?_⟩, fun x ⟨g, hgG, hsh⟩ ↦ ?_, fun x ↦ ?_⟩
  · rw [algMembership_def, algMembershipRun]
    rcases algMembershipAux_spec p x G 0 with ⟨steps, hsome, _, g, hgG, hle, hsh⟩ | ⟨hnone, _⟩
    · rw [hsome]; simp only [true_iff]
      exact thm_triangle_mem_Hm n (x := g) (y := x - g) (η := fun _ ↦ 1) (fun _ ↦ Or.inl rfl)
        (fun i ↦ by have := hle i; simp only [Finsupp.tsub_apply, one_mul]; omega) hsh
        (Finset.sum_nonneg fun _ _ ↦ by simp) (hG g hgG)
    · rw [hnone]; dsimp only; rw [decide_eq_true_iff, algKummer_eq_padicValNat, mem_Hm,
        Nat.Prime.pow_dvd_iff_le_factorization hp.out (multinomialCoeff_pos x).ne',
        padicValNat_eq_factorization']
  · rw [mem_Hm, Nat.Prime.pow_dvd_iff_le_factorization hp.out (multinomialCoeff_pos _).ne',
      ← padicValNat_eq_factorization', padicValNat_mc_pow_nsmul]
    rwa [mem_Hm, Nat.Prime.pow_dvd_iff_le_factorization hp.out (multinomialCoeff_pos y).ne',
      ← padicValNat_eq_factorization'] at hy
  · rcases eq_or_ne (y i) 0 with hyi | hyi; · simp [hyi]
    have hne : ((p ^ n) • y) i ≠ 0 := mul_ne_zero (pow_ne_zero n hp.out.ne_zero) hyi
    rw [natPadicOrder_of_ne_zero hne, Nat.cast_le, padicValNat_eq_factorization']
    exact (Nat.Prime.pow_dvd_iff_le_factorization hp.out hne).mp
      (by simp [Finsupp.smul_apply, dvd_mul_right])
  · rw [algMembership_def, algMembershipSteps_def, algMembershipRun]
    rcases algMembershipAux_spec p x G 0 with ⟨steps, hsome, hle, _⟩ | ⟨_, hall⟩
    · rw [hsome]; exact ⟨rfl, by simpa using hle⟩
    · exact absurd hsh (hall g hgG)
  · rw [algMembershipSteps_def, algMembershipRun]
    rcases algMembershipAux_spec p x G 0 with ⟨steps, hsome, hle, _⟩ | ⟨hnone, _⟩
    · rw [hsome]; exact (by simpa using hle : steps ≤ G.length).trans (Nat.le_add_right _ _)
    · rw [hnone]

end TriangleAlgorithm

/-! ### Periodicity Theorem and Algorithm 4 (`thm:periodicity`, `prop:alg4`, `alg:lookup`) -/

section PeriodicityLookup
variable {I : Type*}

/-- Integer `p`-adic order `v_p(z) ∈ ℕ∞` with `v_p(0) = ⊤`. -/
noncomputable def intPadicOrder (p : ℕ) (z : ℤ) : ℕ∞ :=
  if z = 0 then ⊤ else (padicValInt p z : ℕ∞)
/-- Definitional unfolding of `intPadicOrder`. -/
lemma intPadicOrder_def (p : ℕ) (z : ℤ) :
    intPadicOrder p z = if z = 0 then ⊤ else (padicValInt p z : ℕ∞) := by rfl
/-- `intPadicOrder p 0 = ⊤`. -/
@[simp, grind =] lemma intPadicOrder_zero (p : ℕ) : intPadicOrder p 0 = ⊤ := by
  simp [intPadicOrder_def]
/-- For `z ≠ 0`, `intPadicOrder p z = (padicValInt p z : ℕ∞)`. -/
@[simp, grind =] lemma intPadicOrder_of_ne_zero {p : ℕ} {z : ℤ} (hz : z ≠ 0) :
    intPadicOrder p z = (padicValInt p z : ℕ∞) := by simp [intPadicOrder_def, hz]

/-- Divisibility `(p : ℤ) ^ k ∣ z` implies `(k : ℕ∞) ≤ intPadicOrder p z`. -/
lemma le_intPadicOrder_of_dvd {p : ℕ} [Fact p.Prime] {k : ℕ} {z : ℤ} (h : (p : ℤ) ^ k ∣ z) :
    (k : ℕ∞) ≤ intPadicOrder p z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [intPadicOrder_of_ne_zero hz, ENat.natCast_le_natCast]
    exact ((padicValInt_dvd_iff (p := p) k z).mp h).resolve_left hz

private lemma multinomialCoeff_smul_unitVec (a : ℕ) (i : I) :
    multinomialCoeff (a • unitVec i) = 1 := by
  classical
  rcases eq_or_ne a 0 with rfl | ha; · simp
  have hsupp : (a • unitVec i).support = {i} := by
    ext j; by_cases hij : i = j <;> simp [hij, ha, eq_comm]
  have hspec := multinomialCoeff_spec (a • unitVec i)
  rw [hsupp, Finset.prod_singleton, monWeight_nsmul, monWeight_unitVec, mul_one,
    Finsupp.smul_apply, smul_eq_mul, unitVec_apply] at hspec
  simp only [↓reduceIte, mul_one] at hspec
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos a) (by simpa using hspec)

private lemma multinomialCoeff_add_nsmul_of_apply_zero {y : I →₀ ℕ} {r : I} (hr : y r = 0)
    (a : ℕ) :
    multinomialCoeff (y + a • unitVec r) =
      Nat.choose (monWeight y + a) a * multinomialCoeff y := by
  classical
  rcases eq_or_ne a 0 with rfl | ha; · simp
  have hr_not : r ∉ y.support := Finsupp.notMem_support_iff.mpr hr
  have hsupp : (y + a • unitVec r).support = insert r y.support := by
    ext j; simp only [Finset.mem_insert, Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply,
      Finsupp.smul_apply, smul_eq_mul, unitVec_apply]
    by_cases h : r = j <;> simp [h, ha, eq_comm]
  have hprod : ∏ j ∈ (y + a • unitVec r).support, Nat.factorial ((y + a • unitVec r) j) =
      Nat.factorial a * ∏ j ∈ y.support, Nat.factorial (y j) := by
    rw [hsupp, Finset.prod_insert hr_not, Finsupp.coe_add, Pi.add_apply, hr, zero_add,
      Finsupp.smul_apply, smul_eq_mul, unitVec_apply]
    simp only [↓reduceIte, mul_one]
    exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
      simp [show r ≠ j from fun h ↦ hr_not (h ▸ hj)])
  have hspec := multinomialCoeff_spec (y + a • unitVec r)
  rw [hprod, monWeight_add, monWeight_nsmul, monWeight_unitVec, mul_one] at hspec
  have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left a (monWeight y))
  rw [Nat.add_sub_cancel_right, ← multinomialCoeff_spec y] at hch
  exact Nat.mul_left_cancel (mul_pos (Nat.factorial_pos a) (Finset.prod_pos fun _ _ ↦
    Nat.factorial_pos _)) (hspec.trans (by rw [← hch]; ring))

private lemma choose_add_prime_pow_modEq {p : ℕ} [hp : Fact p.Prime] {D n a M : ℕ}
    (hDn : D < n) (ha : a < p ^ (D + 1)) :
    Nat.choose (M + p ^ n) a ≡ Nat.choose M a [MOD p ^ (n - D)] := by
  have had : (a, 0) ∈ Finset.antidiagonal a := Finset.mem_antidiagonal.mpr (add_zero a)
  rw [Nat.add_choose_eq, ← Finset.add_sum_erase _ _ had, Nat.choose_zero_right, mul_one]
  have hdvd : p ^ (n - D) ∣ ∑ ij ∈ (Finset.antidiagonal a).erase (a, 0),
      Nat.choose M ij.1 * Nat.choose (p ^ n) ij.2 := by
    refine Finset.dvd_sum fun ij hij ↦ dvd_mul_of_dvd_right ?_ _
    have hmem := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hij).2
    have hij2_ne : ij.2 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hij).1 (Prod.ext (by omega) h0)
    have hij2_lt : ij.2 < p ^ (D + 1) := (show ij.2 ≤ a by omega).trans_lt ha
    have hij2_le : ij.2 ≤ p ^ n := hij2_lt.le.trans (Nat.pow_le_pow_right hp.out.pos hDn)
    have hfac := Nat.factorization_choose_prime_pow hp.out hij2_le hij2_ne
    have hfac_le : ij.2.factorization p ≤ D := by
      by_contra! hge
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hij2_ne)
        ((Nat.Prime.pow_dvd_iff_le_factorization hp.out hij2_ne).mpr hge)
      rw [← Nat.succ_eq_add_one] at hij2_lt; omega
    exact (Nat.Prime.pow_dvd_iff_le_factorization hp.out
      (Nat.choose_pos hij2_le).ne').mpr (by rw [hfac]; omega)
  obtain ⟨q, hq⟩ := hdvd; rw [Nat.ModEq, hq, Nat.add_mul_mod_self_left]

private lemma thm_periodicity_modEq {p : ℕ} [hp : Fact p.Prime] {x : I →₀ ℕ} {i : I}
    (hxi : x i = 0) (n t : ℕ) :
    let D := (monDeg p x).unbotD 0
    multinomialCoeff (x + (t + p ^ n) • unitVec i) ≡
      multinomialCoeff (x + t • unitVec i) [MOD p ^ (n - D)] := by
  classical
  intro D; by_cases hx : x = 0
  · subst hx; simp [multinomialCoeff_smul_unitVec]; rfl
  · by_cases hDn : n ≤ D
    · rw [Nat.sub_eq_zero_of_le hDn, pow_zero]; exact Nat.modEq_one
    · have hD_lt : D < n := not_le.mp hDn
      suffices h : ∀ s : Finset I, ∀ z : I →₀ ℕ, z.support ⊆ s → i ∉ s →
          (∀ j ∈ s, z j < p ^ (D + 1)) →
          multinomialCoeff (z + (t + p ^ n) • unitVec i) ≡
            multinomialCoeff (z + t • unitVec i) [MOD p ^ (n - D)] from
        h x.support x Finset.Subset.rfl (Finsupp.notMem_support_iff.mpr hxi)
          fun j _ ↦ lt_pow_succ_unbotD_monDeg hp.out.two_le x j
      intro s; induction s using Finset.induction_on with
      | empty =>
        intro z hz _ _
        obtain rfl : z = 0 := Finsupp.support_eq_empty.mp (Finset.subset_empty.mp hz)
        simp [multinomialCoeff_smul_unitVec]; rfl
      | insert r s hrs ih =>
        intro z hz hi_not hlt
        have hr_ne : r ≠ i := fun h ↦ hi_not (h ▸ Finset.mem_insert_self r s)
        let z' := z.erase r
        have hz_eq : z = z' + (z r) • unitVec r := by
          ext j; by_cases h : j = r <;> simp [z', h, Ne.symm, unitVec_apply]
        have hz'_supp : z'.support ⊆ s := fun j hj ↦ by
          rw [Finsupp.support_erase] at hj
          exact (Finset.mem_insert.mp (hz (Finset.mem_of_mem_erase hj))).resolve_left
            (Finset.ne_of_mem_erase hj)
        have ih_z' := ih z' hz'_supp (fun h ↦ hi_not (Finset.mem_insert_of_mem h)) fun j hjs ↦ by
          have hne : j ≠ r := fun h ↦ hrs (h ▸ hjs)
          simpa [z', hne] using hlt j (Finset.mem_insert_of_mem hjs)
        have hz1 : z + (t + p ^ n) • unitVec i =
            (z' + (t + p ^ n) • unitVec i) + (z r) • unitVec r := by
          conv_lhs => rw [hz_eq, add_right_comm]
        have hz2 : z + t • unitVec i = (z' + t • unitVec i) + (z r) • unitVec r := by
          conv_lhs => rw [hz_eq, add_right_comm]
        have hz1_0 : (z' + (t + p ^ n) • unitVec i) r = 0 := by simp [z', hr_ne.symm]
        have hz2_0 : (z' + t • unitVec i) r = 0 := by simp [z', hr_ne.symm]
        rw [hz1, hz2,
          multinomialCoeff_add_nsmul_of_apply_zero hz1_0,
          multinomialCoeff_add_nsmul_of_apply_zero hz2_0]
        have hch : Nat.choose (monWeight (z' + (t + p ^ n) • unitVec i) + z r) (z r) ≡
            Nat.choose (monWeight (z' + t • unitVec i) + z r) (z r) [MOD p ^ (n - D)] := by
          rw [monWeight_add, monWeight_nsmul, monWeight_unitVec, mul_one,
            monWeight_add, monWeight_nsmul, monWeight_unitVec, mul_one,
            show monWeight z' + (t + p ^ n) + z r = (monWeight z' + t + z r) + p ^ n by omega]
          exact choose_add_prime_pow_modEq hD_lt (hlt r (Finset.mem_insert_self r s))
        exact hch.mul ih_z'

/-- Periodicity divisibility (`thm:periodicity`): for prime `p`, `x i = 0`, and
`D = (monDeg p x).unbotD 0`, `p ^ (n - D) ∣ (c(x + t • ε^i) : ℤ) - c(x + (t + p^n) • ε^i)`. -/
theorem thm_periodicity_dvd {p : ℕ} [Fact p.Prime] {x : I →₀ ℕ} {i : I}
    (hxi : x i = 0) (n t : ℕ) :
    let D := (monDeg p x).unbotD 0
    ((p : ℤ) ^ (n - D)) ∣
      ((multinomialCoeff (x + t • unitVec i) : ℤ) -
        (multinomialCoeff (x + (t + p ^ n) • unitVec i) : ℤ)) := by
  simpa using Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (thm_periodicity_modEq hxi n t))

/-- `p`-adic order form of the Periodicity Theorem (`thm:periodicity`):
`v_p(c(x + t • ε^i) - c(x + (t + p^n) • ε^i)) ≥ n - d(x)` (and `= ⊤` when `x = 0`). -/
theorem thm_periodicity {p : ℕ} [Fact p.Prime] {x : I →₀ ℕ} {i : I} (hxi : x i = 0) (n t : ℕ) :
    let D := (monDeg p x).unbotD 0
    (x = 0 →
      multinomialCoeff (x + (t + p ^ n) • unitVec i) = multinomialCoeff (x + t • unitVec i) ∧
      intPadicOrder p
        ((multinomialCoeff (x + t • unitVec i) : ℤ) -
          (multinomialCoeff (x + (t + p ^ n) • unitVec i) : ℤ)) = ⊤) ∧
    ((n - D : ℕ) : ℕ∞) ≤
      intPadicOrder p
        ((multinomialCoeff (x + t • unitVec i) : ℤ) -
          (multinomialCoeff (x + (t + p ^ n) • unitVec i) : ℤ)) := by
  refine ⟨fun hx ↦ ?_, le_intPadicOrder_of_dvd (thm_periodicity_dvd hxi n t)⟩
  subst hx; simp [multinomialCoeff_smul_unitVec]

/-- Guaranteed modulus-`p^n` period `P` in Algorithm 4 (`alg:lookup`). -/
noncomputable def algLookupPeriod (p n : ℕ) (x : I →₀ ℕ) : ℕ := by
  classical exact if x = 0 then 1 else p ^ (n + (monDeg p x).unbotD 0)
/-- Definitional unfolding of `algLookupPeriod`. -/
lemma algLookupPeriod_def (p n : ℕ) (x : I →₀ ℕ) :
    algLookupPeriod p n x = by
      classical exact if x = 0 then 1 else p ^ (n + (monDeg p x).unbotD 0) := by
  classical rfl

/-- Precomputed table `T[0 .. P-1]` in Algorithm 4 (`alg:lookup`). -/
noncomputable def algLookupTable (p n : ℕ) (i : I) (x : I →₀ ℕ) : List ℕ :=
  List.ofFn fun t : Fin (algLookupPeriod p n x) ↦ multinomialCoeff (x + t.1 • unitVec i) % p ^ n
/-- Definitional unfolding of `algLookupTable`. -/
lemma algLookupTable_def (p n : ℕ) (i : I) (x : I →₀ ℕ) :
    algLookupTable p n i x = List.ofFn fun t : Fin (algLookupPeriod p n x) ↦
      multinomialCoeff (x + t.1 • unitVec i) % p ^ n := by rfl
/-- Length of `algLookupTable p n i x` equals `algLookupPeriod p n x`. -/
@[simp, grind =] lemma length_algLookupTable (p n : ℕ) (i : I) (x : I →₀ ℕ) :
    (algLookupTable p n i x).length = algLookupPeriod p n x := by
  rw [algLookupTable_def, List.length_ofFn]

/-- Constant-time lookup query `T[t % P]` in Algorithm 4 (`alg:lookup`). -/
noncomputable def algLookupQuery (p n : ℕ) (i : I) (x : I →₀ ℕ) (t : ℕ) : ℕ :=
  (algLookupTable p n i x).getD (t % algLookupPeriod p n x) 0
/-- Definitional unfolding of `algLookupQuery`. -/
lemma algLookupQuery_def (p n : ℕ) (i : I) (x : I →₀ ℕ) (t : ℕ) :
    algLookupQuery p n i x t =
      (algLookupTable p n i x).getD (t % algLookupPeriod p n x) 0 := by rfl

/-- Correctness and period size of Algorithm 4 (`prop:alg4`). -/
theorem prop_alg4 {p : ℕ} [hp : Fact p.Prime] {x : I →₀ ℕ} {i : I} (hxi : x i = 0) (n : ℕ) :
    (x = 0 → (algLookupTable p n i x).length = 1) ∧
    (x ≠ 0 → (algLookupTable p n i x).length = p ^ (n + (monDeg p x).unbotD 0)) ∧
    (monDeg p x = (0 : WithBot ℕ) → algLookupPeriod p n x = p ^ n) ∧
    ∀ t : ℕ, algLookupQuery p n i x t = multinomialCoeff (x + t • unitVec i) % p ^ n := by
  classical
  refine ⟨fun h ↦ by simp [algLookupPeriod_def, h], fun h ↦ by simp [algLookupPeriod_def, h],
    fun hd ↦ by have h : x ≠ 0 := fun he ↦ by subst he; simp at hd
                simp [algLookupPeriod_def, h, hd], fun t ↦ ?_⟩
  set P := algLookupPeriod p n x
  have hP_pos : 0 < P := by
    dsimp [P]; rw [algLookupPeriod_def]
    split_ifs <;> [exact Nat.one_pos; exact pow_pos hp.out.pos _]
  rw [algLookupQuery_def, List.getD_eq_getElem _ _
    (by rw [length_algLookupTable]; exact Nat.mod_lt t hP_pos)]
  simp only [algLookupTable_def, List.getElem_ofFn]
  by_cases hx0 : x = 0
  · subst hx0; simp [multinomialCoeff_smul_unitVec]
  · have hP_eq : P = p ^ (n + (monDeg p x).unbotD 0) := by simp [P, algLookupPeriod_def, hx0]
    suffices hmod : ∀ k r : ℕ, multinomialCoeff (x + (r + k * P) • unitVec i) ≡
        multinomialCoeff (x + r • unitVec i) [MOD p ^ n] by
      have h1 := hmod (t / P) (t % P); rw [Nat.mod_add_div'] at h1; exact h1.symm
    intro k; induction k with
    | zero => intro r; simp [Nat.ModEq]
    | succ k ih =>
      intro r
      have hs := thm_periodicity_modEq (p := p) hxi (n + (monDeg p x).unbotD 0) (r + k * P)
      dsimp only at hs; rw [Nat.add_sub_cancel, ← hP_eq] at hs
      rw [show r + (k + 1) * P = (r + k * P) + P by ring]; exact hs.trans (ih r)

/-- Short-table counterexample (`arXiv:2608.20234v2` L396): for `x = (0, 3)`, `p = 2`, `n = 2`,
the length-`4` table `[1, 0, 2, 0]` fails at `t = 4` (`c(4, 3) % 4 = 3 ≠ 1`), while the length-`8`
table `[1, 0, 2, 0, 3, 0, 0, 0]` is periodic. -/
theorem prop_alg4_short_table_counterexample :
    let x := fin2Vec 0 3
    monDeg 2 x = (1 : WithBot ℕ) ∧ algLookupPeriod 2 2 x = 8 ∧
      List.ofFn (fun t : Fin 4 ↦ multinomialCoeff (x + t.1 • unitVec 0) % 4) = [1, 0, 2, 0] ∧
      multinomialCoeff (x + 4 • unitVec 0) % 4 = 3 ∧
      algLookupTable 2 2 0 x = [1, 0, 2, 0, 3, 0, 0, 0] ∧
      ∀ t : ℕ, algLookupQuery 2 2 0 x t = multinomialCoeff (x + t • unitVec 0) % 4 := by
  dsimp only; set x := fin2Vec 0 3
  have hx0 : x 0 = 0 := fin2Vec_apply_zero 0 3
  have hadd : ∀ t : ℕ, x + t • unitVec 0 = fin2Vec t 3 := fun t ↦ by
    ext j; fin_cases j <;> simp [x, fin2Vec_def]
  have hxne : x ≠ 0 := fun h ↦ by have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp [x] at this
  have hsup : x.support.sup x = 3 := le_antisymm
    (Finset.sup_le fun j _ ↦ by fin_cases j <;> simp [x])
    (by have hle : x 1 ≤ x.support.sup x := Finset.le_sup (f := ⇑x)
          (Finsupp.mem_support_iff.mpr (by simp [x]))
        rwa [fin2Vec_apply_one 0 3] at hle)
  have hdeg : monDeg 2 x = (1 : WithBot ℕ) := by rw [monDeg_eq_nat_log_sup 2 hxne, hsup]; rfl
  have hP : algLookupPeriod 2 2 x = 8 := by simp [algLookupPeriod_def, hxne, hdeg]
  have htab : algLookupTable 2 2 0 x = [1, 0, 2, 0, 3, 0, 0, 0] := by
    rw [show algLookupTable 2 2 0 x = List.ofFn fun t : Fin 8 ↦ Nat.choose (t.1 + 3) t.1 % 4 by
      rw [algLookupTable_def, hP]; congr 1; funext t; simp [hadd, multinomialCoeff_fin2Vec]]
    decide
  refine ⟨hdeg, hP, ?_, by rw [hadd, multinomialCoeff_fin2Vec]; decide, htab,
    (prop_alg4 (p := 2) hx0 2).2.2.2⟩
  rw [show (List.ofFn fun t : Fin 4 ↦ multinomialCoeff (x + t.1 • unitVec 0) % 4) =
    List.ofFn fun t : Fin 4 ↦ Nat.choose (t.1 + 3) t.1 % 4 by
    congr 1; funext t; simp [hadd, multinomialCoeff_fin2Vec]]; decide

end PeriodicityLookup

end Papers.arxiv_2608_20234
