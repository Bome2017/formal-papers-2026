module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Banerjee, Manosij Ghosh Dastidar,
   "Conguences for Odd Unimodal Sequences and a Problem of Bringmann And Lovejoy",
   arXiv:2610.20135v1, https://arxiv.org/abs/2610.20135v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20135.Defs

import PaperLib.NumberTheory.QSeries.RamanujanTheta
import PaperLib.NumberTheory.QSeries.TwoDissection

/-!
# Square-Class Sets, Multiplicative Divisor Sums, and $\mathbb{Z}/2\mathbb{Z}$ Convolution Helpers

Foundational arithmetic and power-series helpers shared by the parity and modulo-$4$ analyses
of $c_2(n)$ and $c_1(n)$ in `UnimodalcongruenceBL.tex`
(`arXiv:2610.20135`):

* Prime-factorization criteria `mem_S2Set_iff_mem_S2SetEps_one` and `mem_S2SetEps_one_minFac_iff`
  for the square-class sets `S2SetEps 1` and `S2Set`, together with the Jacobi symbol evaluation
  `jacobiSym_neg_two_prime_eq_neg_one_iff`.
* Multiplicative divisor-sum congruence `sum_divisors_chiNeg4_modEq_two_iff_of_mod8_five` for
  `∑ d ∣ N, χ_{-4}(d) ≡ 2 (mod 4)` when `N ≡ 5 (mod 8)`.
* Modulo-$2$ coefficient-fiber convolution lemma `zmod2_coeff_mul_eq_card_filter`, pentagonal and
  triangular generating-series fiber identities `coeff_pentagonalSeries_zmod2_card`,
  `coeff_expand4_zmod2_card`, and `coeff_ramanujanPsi_zmod2_card`, the four-fold sign-fiber lemma
  `card_eq_four_mul_of_pm_fibers`, and the pentagonal index map `toPentIdx`.

## Main declarations

* `mem_S2Set_iff_mem_S2SetEps_one`, `jacobiSym_neg_two_prime_eq_neg_one_iff`,
  `mem_S2SetEps_one_minFac_iff`, `sum_divisors_chiNeg4_modEq_two_iff_of_mod8_five`.
* `zmod2_coeff_mul_eq_card_filter`, `twenty_four_mul_pentagonal_add_one`,
  `abs_le_of_pentagonal_le`, `coeff_pentagonalSeries_zmod2_card`, `coeff_expand4_zmod2_card`,
  `coeff_ramanujanPsi_zmod2_card`, `card_eq_four_mul_of_pm_fibers`.
* `toPentIdx`, `toPentIdx_def`, `toPentIdx_apply`, `six_mul_toPentIdx_sub_one_sq`.

## Source correspondence

Section 1 (`setdef`), Section 2 (`\label{L:CC}`), and Section 4 (`\label{lem:h}`) of
`UnimodalcongruenceBL.tex` (`arXiv:2610.20135`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_20135

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology NumberTheorySymbols

/-! ### Square-Class Sets `S2SetEps 1`, `S2Set`, and Multiplicative Divisor Sums -/

private theorem s2Set_eq : S2Set = S2SetEps 1 ∪ S2SetEps 2 :=
  S2Set_def

/-- For odd `N`, membership in `S_2 = S_2^{[1]} ∪ S_2^{[2]}` reduces to `S_2^{[1]}`. -/
theorem mem_S2Set_iff_mem_S2SetEps_one {N : ℕ} (hN : Odd N) :
    N ∈ S2Set ↔ N ∈ S2SetEps 1 := by
  rw [s2Set_eq, Set.mem_union, or_iff_left_iff_imp]
  rintro ⟨p, k, m, _, _, _, _, hNeq⟩
  obtain ⟨r, hr⟩ := hN
  rw [hNeq, mul_assoc] at hr
  omega

private theorem jacobiSym_neg_two_two : J(-2 | 2) = 0 := by
  rw [jacobiSym]
  simp only [Int.reduceNeg, Nat.primeFactorsList_two, List.pmap_cons, List.pmap_nil,
    List.prod_cons, List.prod_nil, mul_one, legendreSym]
  decide

/-- For a prime `p`, `(-2 / p) = -1` if and only if `p ≡ 5` or `7 (mod 8)`. -/
theorem jacobiSym_neg_two_prime_eq_neg_one_iff {p : ℕ} (hp : p.Prime) :
    J(-2 | p) = -1 ↔ p % 8 = 5 ∨ p % 8 = 7 := by
  rcases hp.eq_two_or_odd with rfl | hp_odd
  · rw [jacobiSym_neg_two_two]; decide
  · have hfact : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := by omega
    rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
    push_cast
    rw [ZMod.exists_sq_eq_neg_two_iff hp2]
    have hp8 : p % 8 < 8 := Nat.mod_lt p (by decide)
    omega

private theorem odd_prod_finset {s : Finset ℕ} {f : ℕ → ℕ} :
    Odd (∏ p ∈ s, f p) ↔ ∀ p ∈ s, Odd (f p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.prod_insert ha, Nat.odd_mul, ih, Finset.forall_mem_insert]

private theorem mem_S2SetEps_one_iff_factorization {N : ℕ} (hN : 1 ≤ N) :
    N ∈ S2SetEps 1 ↔ ∃ p : ℕ, p.Prime ∧ J(-2 | p) = -1 ∧
      N.factorization p % 4 = 1 ∧ ∀ q : ℕ, q ≠ p → Even (N.factorization q) := by
  have hN0 : N ≠ 0 := by omega
  constructor
  · rintro ⟨p, k, m, hp, hJ, hp_ndvd, hm_pos, rfl⟩
    have hm2_0 : m ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
    have hpow0 : p ^ (4 * k + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
    refine ⟨p, hp, hJ, ?_, fun q hqp ↦ ?_⟩
    · rw [one_mul, Nat.factorization_mul hpow0 hm2_0, Finsupp.coe_add, Pi.add_apply,
        hp.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (mt hp.dvd_of_dvd_pow hp_ndvd), add_zero]
      omega
    · rw [one_mul, Nat.factorization_mul hpow0 hm2_0, Finsupp.coe_add, Pi.add_apply,
        hp.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add,
        Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact ⟨m.factorization q, by ring⟩
  · rintro ⟨p, hp, hJ, hp_mod, hq_even⟩
    set k : ℕ := N.factorization p / 4
    have hfp_eq : N.factorization p = 4 * k + 1 := by omega
    set m : ℕ := ∏ q ∈ N.primeFactors.erase p, q ^ (N.factorization q / 2)
    have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).ne_zero
    have hm2_0 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
    have hp_ndvd : ¬ p ∣ m := by
      have hprod_ndvd : ∀ s : Finset ℕ,
          (∀ q ∈ s, q.Prime ∧ q ≠ p) → ¬ p ∣ ∏ q ∈ s, q ^ (N.factorization q / 2) := by
        intro s hs; induction s using Finset.induction_on with
        | empty => simp [hp.not_dvd_one]
        | @insert a t ha ih =>
          rw [Finset.prod_insert ha]
          obtain ⟨ha_pr, hap⟩ := hs a (Finset.mem_insert_self a t)
          rintro hdvd; rcases hp.dvd_mul.mp hdvd with h1 | h2
          · exact hap ((Nat.prime_dvd_prime_iff_eq hp ha_pr).mp (hp.dvd_of_dvd_pow h1)).symm
          · exact ih (fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)) h2
      exact hprod_ndvd _ fun q hq ↦ ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq),
        (Finset.mem_erase.mp hq).1⟩
    refine ⟨p, k, m, hp, hJ, hp_ndvd, Nat.pos_of_ne_zero hm0, ?_⟩
    rw [one_mul]
    have hpow0 : p ^ (4 * k + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
    refine Nat.factorization_inj hN0 (mul_ne_zero hpow0 hm2_0) ?_
    ext q
    rw [Nat.factorization_mul hpow0 hm2_0, Finsupp.coe_add, Pi.add_apply, hp.factorization_pow,
      Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Nat.factorization_prod fun r hr ↦
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)).ne_zero,
      Finset.sum_apply']
    by_cases hqp : q = p
    · rw [hqp, Finsupp.single_eq_same, hfp_eq, eq_comm, add_eq_left, mul_eq_zero]
      right; refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrp : r ≠ p := (Finset.mem_erase.mp hr).1
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)
      rw [hr_pr.factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hrp)]
    · rw [Finsupp.single_eq_of_ne hqp, zero_add]
      by_cases hq_mem : q ∈ N.primeFactors
      · have hq_er : q ∈ N.primeFactors.erase p := Finset.mem_erase.mpr ⟨hqp, hq_mem⟩
        have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
        rw [Finset.sum_eq_single q]
        · rw [hq_pr.factorization_pow, Finsupp.single_eq_same]
          obtain ⟨t, ht⟩ := hq_even q hqp; omega
        · intro r hr hrq
          have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)
          rw [hr_pr.factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hrq)]
        · intro hnot; exact absurd hq_er hnot
      · have hfq0 : N.factorization q = 0 := Finsupp.notMem_support_iff.mp hq_mem
        rw [hfq0, eq_comm, mul_eq_zero]
        right; refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)
        rw [hr_pr.factorization_pow, Finsupp.single_eq_of_ne fun (h : q = r) ↦
          hq_mem (h ▸ Finset.mem_of_mem_erase hr)]

private theorem odd_divisors_card_iff_isSquare {m : ℕ} (hm : 1 ≤ m) :
    Odd m.divisors.card ↔ IsSquare m := by
  have hm0 : m ≠ 0 := by omega
  rw [Nat.card_divisors hm0, odd_prod_finset]
  refine ⟨fun hev ↦ ?_, fun ⟨r, hr⟩ p _ ↦ ?_⟩
  · refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2), ?_⟩
    have hprod_ne : (∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp ↦
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
    refine Nat.factorization_inj hm0 (mul_ne_zero hprod_ne hprod_ne) ?_
    ext p
    rw [Nat.factorization_mul hprod_ne hprod_ne, Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_prod fun q hq ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero,
      Finset.sum_apply']
    by_cases hp : p ∈ m.primeFactors
    · rw [Finset.sum_eq_single p]
      · rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors hp),
          Finsupp.single_eq_same]
        have hodd_p := hev p hp; rw [Nat.odd_iff] at hodd_p; omega
      · intro q hq hne
        rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors hq),
          Finsupp.single_eq_of_ne (Ne.symm hne)]
      · intro hnot; exact absurd hp hnot
    · have hmp0 : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      rw [hmp0, eq_comm, add_eq_zero]
      refine ⟨Finset.sum_eq_zero fun q hq ↦ ?_, Finset.sum_eq_zero fun q hq ↦ ?_⟩ <;>
        rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors hq),
          Finsupp.single_eq_of_ne fun (h : p = q) ↦ hp (h ▸ hq)]
  · subst hr; rw [← sq, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact ⟨r.factorization p, rfl⟩

/-- Recursive prime-factorization characterization of `N ∈ S_2^{[1]}` via `N.minFac`. -/
theorem mem_S2SetEps_one_minFac_iff {N : ℕ} (hN : 1 < N) :
    N ∈ S2SetEps 1 ↔
      (J(-2 | N.minFac) = -1 ∧ N.factorization N.minFac % 4 = 1 ∧
        IsSquare (ordCompl[N.minFac] N)) ∨
      (Even (N.factorization N.minFac) ∧ ordCompl[N.minFac] N ∈ S2SetEps 1) := by
  have hN0 : N ≠ 0 := by omega
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  set k := N.factorization p
  set m := ordCompl[p] N
  have hdecomp : N = p ^ k * m := (Nat.ordProj_mul_ordCompl_eq_self N p).symm
  have hndvd_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hN0
  have hm_pos : 1 ≤ m := Nat.ordCompl_pos p hN0
  have hm0 : m ≠ 0 := by omega
  have hpow0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  have hfac_ne : ∀ {r : ℕ}, r ≠ p → m.factorization r = N.factorization r := fun hrp ↦ by
    rw [hdecomp, Nat.factorization_mul hpow0 hm0, Finsupp.coe_add, Pi.add_apply,
      hp.factorization_pow, Finsupp.single_eq_of_ne hrp, zero_add]
  rw [mem_S2SetEps_one_iff_factorization (by omega)]
  constructor
  · rintro ⟨q, hq, hJq, hfq_mod, hother_even⟩
    by_cases hqp : q = p
    · rw [hqp] at hq hJq hfq_mod hother_even
      left; refine ⟨hJq, hfq_mod, (odd_divisors_card_iff_isSquare hm_pos).mp ?_⟩
      rw [Nat.card_divisors hm0, odd_prod_finset]
      intro r hr
      have hrp : r ≠ p := fun h ↦ hndvd_m (h ▸ Nat.dvd_of_mem_primeFactors hr)
      rw [hfac_ne hrp]; obtain ⟨t, ht⟩ := hother_even r hrp; exact ⟨t, by omega⟩
    · right
      refine ⟨hother_even p (Ne.symm hqp), (mem_S2SetEps_one_iff_factorization hm_pos).mpr
        ⟨q, hq, hJq, ?_, fun r hrq ↦ ?_⟩⟩
      · rwa [hfac_ne hqp]
      · by_cases hrp : r = p
        · rw [hrp, Nat.factorization_eq_zero_of_not_dvd hndvd_m]; exact Even.zero
        · rw [hfac_ne hrp]; exact hother_even r hrq
  · rintro (⟨hJp, hk1, hm_sq⟩ | ⟨hk_ev, hm_mem⟩)
    · refine ⟨p, hp, hJp, hk1, fun r hrp ↦ ?_⟩
      rw [← hfac_ne hrp]; rcases hm_sq with ⟨r₀, hr₀⟩
      rw [hr₀, ← sq, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact ⟨r₀.factorization r, by ring⟩
    · obtain ⟨q, hq, hJq, hmq_mod, hmq_even⟩ :=
        (mem_S2SetEps_one_iff_factorization hm_pos).mp hm_mem
      have hqp : q ≠ p := fun h ↦ hndvd_m (h ▸
        (hq.dvd_iff_one_le_factorization hm0).mpr (by omega))
      refine ⟨q, hq, hJq, ?_, fun r hrq ↦ ?_⟩
      · rwa [← hfac_ne hqp]
      · by_cases hrp : r = p
        · rw [hrp]; exact hk_ev
        · rw [← hfac_ne hrp]; exact hmq_even r hrq

/-- Divisor sums of completely multiplicative functions factor across coprime products. -/
theorem sum_divisors_mul_of_mul {f : ℕ → ℤ} (hf : ∀ a b, f (a * b) = f a * f b)
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    (∑ d ∈ (a * b).divisors, f d) =
      (∑ d ∈ a.divisors, f d) * (∑ d ∈ b.divisors, f d) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']; symm
  refine Finset.sum_bij (fun p _ ↦ p.1 * p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hmul ↦ ?_)
    (fun d hd ↦ ?_) (fun p _ ↦ (hf _ _).symm)
  · simp only [Finset.mem_product, Nat.mem_divisors] at hp ⊢
    exact ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero ha hb⟩
  · simp only [Finset.mem_product, Nat.mem_divisors] at hp₁ hp₂
    have hc12 : p₁.1.Coprime p₂.2 := (hcop.coprime_dvd_left hp₁.1.1).coprime_dvd_right hp₂.2.1
    have hc21 : p₂.1.Coprime p₁.2 := (hcop.coprime_dvd_left hp₂.1.1).coprime_dvd_right hp₁.2.1
    have h1 : p₁.1 = p₂.1 := Nat.dvd_antisymm
      (hc12.dvd_of_dvd_mul_right ⟨p₁.2, hmul.symm⟩) (hc21.dvd_of_dvd_mul_right ⟨p₂.2, hmul⟩)
    have hp1_pos : p₁.1 ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hp₁.1.1 (Nat.pos_of_ne_zero ha))
    exact Prod.ext h1 (mul_left_cancel₀ hp1_pos (h1 ▸ hmul))
  · simp only [Nat.mem_divisors, Finset.mem_product] at hd ⊢
    obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hd.1
    exact ⟨(u, v), ⟨⟨hu, ha⟩, ⟨hv, hb⟩⟩, rfl⟩

/-- Alternating geometric sum `∑_{j=0}^k (-1)^j`. -/
theorem sum_range_neg_one_pow (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j) = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd k with hk | hk
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hk.add_one)),
        hk.add_one.neg_one_pow]; ring
    · have h_even_succ : Even (k + 1) := Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hk)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hk)),
        ite_eq_left_iff.mpr (fun h ↦ absurd h_even_succ h), hk.add_one.neg_one_pow]; ring

private theorem chiNeg4_eq (d : ℕ) :
    chiNeg4 d = if d % 2 = 0 then 0 else if d % 4 = 1 then 1 else -1 := rfl

private theorem chiNeg4_mul (a b : ℕ) : chiNeg4 (a * b) = chiNeg4 a * chiNeg4 b := by
  have ha4 : a % 4 < 4 := Nat.mod_lt a (by decide)
  have hb4 : b % 4 < 4 := Nat.mod_lt b (by decide)
  have hmod2 : (a * b) % 2 = ((a % 4) * (b % 4)) % 2 := by
    rw [Nat.mul_mod, ← Nat.mod_mod_of_dvd a (by decide : 2 ∣ 4),
      ← Nat.mod_mod_of_dvd b (by decide : 2 ∣ 4), ← Nat.mul_mod]
  have ha2 : a % 2 = (a % 4) % 2 := (Nat.mod_mod_of_dvd a (by decide : 2 ∣ 4)).symm
  have hb2 : b % 2 = (b % 4) % 2 := (Nat.mod_mod_of_dvd b (by decide : 2 ∣ 4)).symm
  simp only [chiNeg4_eq, hmod2, Nat.mul_mod a b 4, ha2, hb2]
  interval_cases ha' : a % 4 <;> interval_cases hb' : b % 4 <;> decide

private theorem sum_divisors_chiNeg4_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    (∑ d ∈ (p ^ k).divisors, chiNeg4 d) =
      if p % 4 = 1 then (k + 1 : ℤ) else if Even k then 1 else 0 := by
  rw [Nat.sum_divisors_prime_pow hp]
  have hp_odd := hp.odd_of_ne_two hp2; rw [Nat.odd_iff] at hp_odd
  have hpow_val : ∀ j : ℕ, chiNeg4 (p ^ j) = chiNeg4 p ^ j := fun j ↦ by
    induction j with
    | zero => simp [chiNeg4_eq]
    | succ j ih => rw [pow_succ', pow_succ', ← ih, chiNeg4_mul]
  simp_rw [hpow_val]
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
  · have hcp : chiNeg4 p = 1 := by simp [chiNeg4_eq, show p % 2 ≠ 0 by omega, h1]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]; simp [hcp]
  · have hcp : chiNeg4 p = -1 := by
      simp [chiNeg4_eq, show p % 2 ≠ 0 by omega, show p % 4 ≠ 1 by omega]
    rw [ite_eq_right_iff.mpr (by omega), hcp]; exact sum_range_neg_one_pow k

private theorem odd_sum_divisors_chiNeg4_iff_isSquare {m : ℕ} (hm_odd : Odd m) :
    Odd (∑ d ∈ m.divisors, chiNeg4 d).natAbs ↔ IsSquare m := by
  have hm1 : 1 ≤ m := hm_odd.pos
  have hmod2 : (∑ d ∈ m.divisors, chiNeg4 d) ≡ (m.divisors.card : ℤ) [ZMOD 2] := by
    rw [Int.modEq_iff_dvd, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun d hd ↦ ?_
    have hd_odd := Nat.odd_iff.mp (hm_odd.of_dvd_nat (Nat.dvd_of_mem_divisors hd))
    simp only [chiNeg4_eq, show d % 2 ≠ 0 by omega, ↓reduceIte]
    split_ifs <;> decide
  rw [Int.natAbs_odd, Int.odd_iff, ← odd_divisors_card_iff_isSquare hm1, Nat.odd_iff]
  have hmod' : (∑ d ∈ m.divisors, chiNeg4 d) % 2 = (m.divisors.card : ℤ) % 2 := hmod2
  omega

/-- In `ZMod 4`, `2 * x = 2` iff `x = 1` or `x = 3`. -/
theorem zmod4_two_mul_eq_two_iff (x : ZMod 4) : (2 : ZMod 4) * x = 2 ↔ x = 1 ∨ x = 3 := by
  revert x; decide

/-- In `ZMod 4`, multiplying by `a ∈ {1, 3}` preserves equality with `2`. -/
theorem zmod4_odd_mul_eq_two_iff {a : ZMod 4} (ha : a = 1 ∨ a = 3) (x : ZMod 4) :
    a * x = 2 ↔ x = 2 := by
  rcases ha with rfl | rfl <;> revert x <;> decide

/-- An integer `S` satisfies `(S : ZMod 4) ∈ {1, 3}` iff `S.natAbs` is odd. -/
theorem zmod4_eq_one_or_three_iff_odd (S : ℤ) :
    ((S : ZMod 4) = 1 ∨ (S : ZMod 4) = 3) ↔ Odd S.natAbs := by
  rw [Int.natAbs_odd, Int.odd_iff]
  have hS_mod : (S : ZMod 4) = (((S % 4).toNat : ℕ) : ZMod 4) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg S (by decide))]
    exact (ZMod.intCast_mod S 4).symm
  have hS4 : (S % 4).toNat < 4 := by
    have hlt := Int.emod_lt_of_pos S (by decide : (0 : ℤ) < 4)
    have hnn := Int.emod_nonneg S (by decide : (4 : ℤ) ≠ 0)
    omega
  have hr_eq : S % 4 = ((S % 4).toNat : ℤ) :=
    (Int.toNat_of_nonneg (Int.emod_nonneg S (by decide))).symm
  rw [hS_mod]
  set r := (S % 4).toNat
  have hodd_r : S % 2 = 1 ↔ r % 2 = 1 := by omega
  rw [hodd_r]; clear_value r; clear hS_mod hr_eq hodd_r S
  interval_cases r <;> decide

private theorem zmod4_natCast_succ_of_mod {k r : ℕ} (hr : (k + 1) % 4 = r) :
    ((k + 1 : ℤ) : ZMod 4) = (r : ZMod 4) := by
  simpa [hr] using (ZMod.natCast_mod (k + 1) 4).symm

/-- For `N ≡ 5 (mod 8)`, `∑_{d ∣ N} χ_{-4}(d) ≡ 2 (mod 4)` iff `N ∈ S_2^{[1]}`. -/
theorem sum_divisors_chiNeg4_modEq_two_iff_of_mod8_five {N : ℕ} (hN8 : N % 8 = 5) :
    (∑ d ∈ N.divisors, chiNeg4 d) ≡ 2 [ZMOD (4 : ℕ)] ↔ N ∈ S2SetEps 1 := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    have hN0 : N ≠ 0 := by omega
    have hN2 : 1 < N := by omega
    set p := N.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    set k := N.factorization p
    set m := ordCompl[p] N
    have hdecomp : N = p ^ k * m := (Nat.ordProj_mul_ordCompl_eq_self N p).symm
    have hk : 0 < k := hp.factorization_pos_of_dvd hN0 (Nat.minFac_dvd N)
    have hndvd_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hN0
    have hm_pos : 1 ≤ m := Nat.ordCompl_pos p hN0
    have hm_lt : m < N := by
      rw [hdecomp]; exact lt_mul_of_one_lt_left hm_pos (Nat.one_lt_pow hk.ne' hp.one_lt)
    have hcop : (p ^ k).Coprime m := (hp.coprime_iff_not_dvd.mpr hndvd_m).pow_left k
    have hpow0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
    have hm0 : m ≠ 0 := by omega
    have hp2 : p ≠ 2 := fun h ↦ by have hd : 2 ∣ N := h ▸ Nat.minFac_dvd N; omega
    have hm_odd : Odd m := by
      rcases Nat.even_or_odd m with ⟨t, ht⟩ | hodd
      · exfalso; have hN_even : N = 2 * (p ^ k * t) := by rw [hdecomp, ht]; ring
        omega
      · exact hodd
    have hp_odd := hp.odd_of_ne_two hp2; rw [Nat.odd_iff] at hp_odd
    have hsum_split : (∑ d ∈ N.divisors, chiNeg4 d) =
        (∑ d ∈ (p ^ k).divisors, chiNeg4 d) * ∑ d ∈ m.divisors, chiNeg4 d := by
      rw [hdecomp, sum_divisors_mul_of_mul chiNeg4_mul hpow0 hm0 hcop]
    rw [hsum_split, sum_divisors_chiNeg4_prime_pow hp hp2 k, mem_S2SetEps_one_minFac_iff hN2]
    change (if p % 4 = 1 then (k + 1 : ℤ) else if Even k then 1 else 0) *
        (∑ d ∈ m.divisors, chiNeg4 d) ≡ 2 [ZMOD (4 : ℕ)] ↔
      (J(-2 | p) = -1 ∧ k % 4 = 1 ∧ IsSquare m) ∨ (Even k ∧ m ∈ S2SetEps 1)
    clear_value p k m
    split_ifs with hp4 hk_even
    · rcases Nat.even_or_odd' k with ⟨t, hk_eq | hk_eq⟩
      · have hke : Even k := ⟨t, by omega⟩
        have hpk8 : (p ^ k) % 8 = 1 := by
          rw [hk_eq, pow_mul, Nat.pow_mod]
          rcases (by omega : p % 8 = 1 ∨ p % 8 = 5) with h | h <;> simp [Nat.pow_mod, h]
        have hm8 : m % 8 = 5 := by
          have hmul8 : N % 8 = ((p ^ k % 8) * (m % 8)) % 8 := by rw [hdecomp, Nat.mul_mod]
          rw [hpk8] at hmul8; omega
        have hk_odd_z : ((k + 1 : ℤ) : ZMod 4) = 1 ∨ ((k + 1 : ℤ) : ZMod 4) = 3 := by
          rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with ht0 | ht1
          · exact Or.inl (zmod4_natCast_succ_of_mod (r := 1) (by omega))
          · exact Or.inr (zmod4_natCast_succ_of_mod (r := 3) (by omega))
        rw [← ZMod.intCast_eq_intCast_iff _ _ 4, Int.cast_mul, Int.cast_ofNat,
          zmod4_odd_mul_eq_two_iff hk_odd_z, show (2 : ZMod 4) = ((2 : ℤ) : ZMod 4) by decide,
          ZMod.intCast_eq_intCast_iff _ _ 4, ih m hm_lt hm8]
        refine ⟨fun hm_mem ↦ Or.inr ⟨hke, hm_mem⟩, ?_⟩
        rintro (⟨_, hk1', _⟩ | ⟨_, hm_mem⟩)
        · omega
        · exact hm_mem
      · rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
        · have hk1 : k % 4 = 1 := by omega
          have hk2_z : ((k + 1 : ℤ) : ZMod 4) = 2 :=
            zmod4_natCast_succ_of_mod (r := 2) (by omega)
          rw [← ZMod.intCast_eq_intCast_iff _ _ 4, Int.cast_mul, Int.cast_ofNat, hk2_z,
            zmod4_two_mul_eq_two_iff, zmod4_eq_one_or_three_iff_odd,
            odd_sum_divisors_chiNeg4_iff_isSquare hm_odd]
          refine ⟨fun hm_sq ↦ Or.inl ⟨?_, hk1, hm_sq⟩, ?_⟩
          · rcases hm_sq with ⟨r, hr⟩
            have hr_odd := Nat.Odd.of_mul_left (hr ▸ hm_odd); rw [Nat.odd_iff] at hr_odd
            have hr8 : (r * r) % 8 = 1 := by
              rcases (by omega : r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7) with
                h | h | h | h <;> simp [Nat.mul_mod, h]
            rcases (by omega : p % 8 = 1 ∨ p % 8 = 5) with hp8_1 | hp8_5
            · exfalso
              have hpk8 : (p ^ k) % 8 = 1 := by rw [Nat.pow_mod, hp8_1, one_pow]; decide
              have hN8' : N % 8 = 1 := by rw [hdecomp, Nat.mul_mod, hpk8, hr, hr8]
              omega
            · rw [jacobiSym_neg_two_prime_eq_neg_one_iff hp]; exact Or.inl hp8_5
          · rintro (⟨_, _, hm_sq⟩ | ⟨hk_ev, _⟩)
            · exact hm_sq
            · obtain ⟨u, hu⟩ := hk_ev; omega
        · have hk0_z : ((k + 1 : ℤ) : ZMod 4) = 0 :=
            zmod4_natCast_succ_of_mod (r := 0) (by omega)
          rw [← ZMod.intCast_eq_intCast_iff _ _ 4, Int.cast_mul, Int.cast_ofNat, hk0_z, zero_mul]
          refine ⟨fun h ↦ absurd h (by decide), ?_⟩
          rintro (⟨_, hk1', _⟩ | ⟨hk_ev, _⟩)
          · omega
          · obtain ⟨u, hu⟩ := hk_ev; omega
    · rw [one_mul]
      have hpk8 : (p ^ k) % 8 = 1 := by
        obtain ⟨t, ht⟩ := hk_even
        rw [ht, ← two_mul, pow_mul, Nat.pow_mod]
        rcases (by omega : p % 8 = 3 ∨ p % 8 = 7) with h | h <;> simp [Nat.pow_mod, h]
      have hm8 : m % 8 = 5 := by
        have hmul8 : N % 8 = ((p ^ k % 8) * (m % 8)) % 8 := by rw [hdecomp, Nat.mul_mod]
        rw [hpk8] at hmul8; omega
      rw [ih m hm_lt hm8]
      refine ⟨fun hm_mem ↦ Or.inr ⟨hk_even, hm_mem⟩, ?_⟩
      rintro (⟨_, hk1, _⟩ | ⟨_, hm_mem⟩)
      · obtain ⟨t, ht⟩ := hk_even; omega
      · exact hm_mem
    · rw [zero_mul]
      refine ⟨fun h ↦ absurd ((ZMod.intCast_eq_intCast_iff _ _ 4).mpr h) (by decide), ?_⟩
      rintro (⟨_, _, hm_sq⟩ | ⟨hk_ev, _⟩)
      · exfalso; rcases hm_sq with ⟨r, hr⟩
        have hr_odd := Nat.Odd.of_mul_left (hr ▸ hm_odd); rw [Nat.odd_iff] at hr_odd
        have hr4 : (r * r) % 4 = 1 := by
          rcases (by omega : r % 4 = 1 ∨ r % 4 = 3) with h | h <;> simp [Nat.mul_mod, h]
        obtain ⟨t, ht⟩ := Nat.odd_iff.mpr (by omega : k % 2 = 1)
        have hp3 : p % 4 = 3 := by omega
        have hp2_4 : p ^ 2 % 4 = 1 := by rw [Nat.pow_mod, hp3]
        have hpk4 : (p ^ k) % 4 = 3 := by
          rw [ht, pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod (p ^ 2), hp2_4, hp3]
          norm_num
        have hN4 : N % 4 = 3 := by rw [hdecomp, Nat.mul_mod, hpk4, hr, hr4]
        omega
      · exact absurd hk_ev hk_even

/-! ### Shared Power-Series `ZMOD 2` Convolution & Fiber Helpers -/

/-- Modulo `2`, `coeff k (f * g)` counts pairs `(a, b) ∈ I₁ ×ˢ I₂` with `w₁ a + w₂ b = k`
whenever `f` and `g` count fibers of `w₁` and `w₂` modulo `2` up to `k`. -/
theorem zmod2_coeff_mul_eq_card_filter {α β : Type*}
    (I₁ : Finset α) (I₂ : Finset β) (w₁ : α → ℕ) (w₂ : β → ℕ)
    (f g : ℤ⟦X⟧) (k : ℕ)
    (hf : ∀ m ≤ k, coeff m f ≡ ((I₁.filter fun a ↦ w₁ a = m).card : ℤ) [ZMOD 2])
    (hg : ∀ m ≤ k, coeff m g ≡ ((I₂.filter fun b ↦ w₂ b = m).card : ℤ) [ZMOD 2]) :
    coeff k (f * g) ≡
      (((I₁ ×ˢ I₂).filter fun ab ↦ w₁ ab.1 + w₂ ab.2 = k).card : ℤ) [ZMOD 2] := by
  classical
  rw [coeff_mul]
  have hcard : ((I₁ ×ˢ I₂).filter fun ab ↦ w₁ ab.1 + w₂ ab.2 = k).card =
      ∑ ij ∈ Finset.antidiagonal k,
        (I₁.filter fun a ↦ w₁ a = ij.1).card * (I₂.filter fun b ↦ w₂ b = ij.2).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun ab : α × β ↦ (w₁ ab.1, w₂ ab.2))
      (t := Finset.antidiagonal k)
      (fun ab hab ↦ by
        rw [Finset.mem_coe, Finset.mem_antidiagonal]; exact (Finset.mem_filter.mp hab).2)]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hij' := Finset.mem_antidiagonal.mp hij
    have hset : (((I₁ ×ˢ I₂).filter fun ab ↦ w₁ ab.1 + w₂ ab.2 = k).filter
        fun ab ↦ (w₁ ab.1, w₂ ab.2) = ij) =
        (I₁.filter fun a ↦ w₁ a = ij.1) ×ˢ (I₂.filter fun b ↦ w₂ b = ij.2) := by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product]
      refine ⟨fun ⟨⟨hmem, _⟩, h12⟩ ↦ ⟨⟨hmem.1, congrArg Prod.fst h12⟩,
          ⟨hmem.2, congrArg Prod.snd h12⟩⟩,
        fun ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩ ↦ ⟨⟨⟨ha1, hb1⟩, by omega⟩, Prod.ext ha2 hb2⟩⟩
    rw [hset, Finset.card_product]
  rw [hcard, Nat.cast_sum, Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun ij hij ↦ ?_
  have hij' := Finset.mem_antidiagonal.mp hij; rw [Nat.cast_mul]
  exact Int.modEq_iff_dvd.mp ((hf ij.1 (by omega)).mul (hg ij.2 (by omega)))

/-- Identity `24 * pentagonal r + 1 = (6 * r - 1)^2` for `r : ℤ`. -/
theorem twenty_four_mul_pentagonal_add_one (r : ℤ) :
    24 * (pentagonal r : ℤ) + 1 = (6 * r - 1) ^ 2 := by
  have h2 := two_mul_natCast_pentagonal r
  linarith [show (6 * r - 1) ^ 2 = 12 * (r * (3 * r - 1)) + 1 by ring]

/-- Box bound `|r| ≤ 24 * n + 5` whenever `pentagonal r ≤ n`. -/
theorem abs_le_of_pentagonal_le {n : ℕ} {r : ℤ} (hr : pentagonal r ≤ n) :
    -(24 * n + 5 : ℤ) ≤ r ∧ r ≤ (24 * n + 5 : ℤ) := by
  have hid := twenty_four_mul_pentagonal_add_one r
  have hr_cast : (pentagonal r : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hr
  have hsq : (6 * r - 1) ^ 2 ≤ (24 * (n : ℤ) + 5) ^ 2 := by nlinarith
  have h6r : -(24 * (n : ℤ) + 5) ≤ 6 * r - 1 ∧ 6 * r - 1 ≤ 24 * (n : ℤ) + 5 :=
    ⟨by nlinarith, by nlinarith⟩
  omega

private theorem two_mul_tri_nat (j : ℕ) : 2 * (j * (j + 1) / 2) = j * (j + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self j))

/-- Identity `24 * (j * (j + 1) / 2) + 3 = 3 * (2 * j + 1)^2` for `j : ℕ`. -/
theorem twenty_four_mul_tri_add_three (j : ℕ) :
    24 * (j * (j + 1) / 2 : ℤ) + 3 = 3 * (2 * (j : ℤ) + 1) ^ 2 := by
  have h2 : (2 : ℤ) * (j * (j + 1) / 2 : ℤ) = (j : ℤ) * ((j : ℤ) + 1) := by
    exact_mod_cast two_mul_tri_nat j
  linarith [show 3 * (2 * (j : ℤ) + 1) ^ 2 = 12 * ((j : ℤ) * ((j : ℤ) + 1)) + 3 by ring]

/-- Bound `j ≤ j * (j + 1) / 2` for `j : ℕ`. -/
theorem tri_le_tri_nat (j : ℕ) : j ≤ j * (j + 1) / 2 := by
  rcases j with _ | m
  · simp
  · have h := two_mul_tri_nat (m + 1); nlinarith

/-- Modulo `2`, `coeff m (pentagonalSeries ℤ)` counts `r ∈ [-B, B]` with `pentagonal r = m`. -/
theorem coeff_pentagonalSeries_zmod2_card {B : ℤ} {m : ℕ}
    (hB : ∀ r : ℤ, pentagonal r = m → -B ≤ r ∧ r ≤ B) :
    coeff m (pentagonalSeries ℤ) ≡
      (((Finset.Icc (-B) B).filter fun r : ℤ ↦ pentagonal r = m).card : ℤ) [ZMOD 2] := by
  by_cases hmem : m ∈ Set.range pentagonal
  · obtain ⟨r, hr⟩ := hmem
    have hfilt : ((Finset.Icc (-B) B).filter fun r' : ℤ ↦ pentagonal r' = m) = {r} := by
      ext r'; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      refine ⟨fun ⟨_, hr'⟩ ↦ pentagonal_inj.mp (hr'.trans hr.symm), fun h ↦ h ▸ ⟨hB r hr, hr⟩⟩
    have hcoeff : coeff m (pentagonalSeries ℤ) = (r.negOnePow : ℤ) := by
      have h := coeff_pentagonalSeries_mul_eq_extend (R := ℤ) m (fun _ ↦ 1)
      rw [mul_one, ← hr, pentagonal_injective.extend_apply] at h
      rw [← hr]; simpa only [mul_one, Int.cast_id] using h
    rw [hcoeff, hfilt, Finset.card_singleton, Nat.cast_one, Int.modEq_iff_dvd]
    rcases Int.units_eq_one_or r.negOnePow with h | h <;> rw [h] <;> decide
  · rw [coeff_pentagonalSeries_eq_zero ℤ hmem]
    have hfilt : ((Finset.Icc (-B) B).filter fun r' : ℤ ↦ pentagonal r' = m) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro r' _ hr'; exact hmem ⟨r', hr'⟩
    rw [hfilt, Finset.card_empty, Nat.cast_zero]

/-- Modulo `2`, `coeff m (expand 4 _ f)` counts `a ∈ I` with `4 * w a = m`. -/
theorem coeff_expand4_zmod2_card {α : Type*} (I : Finset α) (w : α → ℕ) (f : ℤ⟦X⟧) {m : ℕ}
    (hf : ∀ q ≤ m, coeff q f ≡ ((I.filter fun a ↦ w a = q).card : ℤ) [ZMOD 2]) :
    coeff m (expand 4 (NeZero.ne 4) f) ≡
      ((I.filter fun a ↦ 4 * w a = m).card : ℤ) [ZMOD 2] := by
  by_cases hd4 : 4 ∣ m
  · obtain ⟨q, rfl⟩ := hd4; rw [coeff_expand_mul]
    have hfilt : (I.filter fun a ↦ 4 * w a = 4 * q) = (I.filter fun a ↦ w a = q) := by
      ext a; simp only [Finset.mem_filter, Nat.mul_right_inj (by decide : 4 ≠ 0)]
    rw [hfilt]; exact hf q (Nat.le_mul_of_pos_left q (by decide))
  · rw [coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ hd4]
    have hfilt : (I.filter fun a ↦ 4 * w a = m) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro a _ ha; exact hd4 ⟨w a, ha.symm⟩
    rw [hfilt, Finset.card_empty, Nat.cast_zero]

/-- Modulo `2`, `coeff m (ramanujanPsi ℤ)` counts `j < K` with `j * (j + 1) / 2 = m`. -/
theorem coeff_ramanujanPsi_zmod2_card {K m : ℕ} (hK : m < K) :
    coeff m (ramanujanPsi ℤ) ≡
      (((Finset.range K).filter fun j : ℕ ↦ j * (j + 1) / 2 = m).card : ℤ) [ZMOD 2] := by
  by_cases hex : ∃ j : ℕ, j * (j + 1) / 2 = m
  · obtain ⟨j, hj⟩ := hex
    have hj_lt : j < K := lt_of_le_of_lt ((tri_le_tri_nat j).trans (by omega)) hK
    have hfilt : ((Finset.range K).filter fun j' : ℕ ↦ j' * (j' + 1) / 2 = m) = {j} := by
      ext j'; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      refine ⟨fun ⟨_, hj'⟩ ↦ ?_, fun h ↦ h ▸ ⟨hj_lt, hj⟩⟩
      have h1' := two_mul_tri_nat j'; have h2' := two_mul_tri_nat j; nlinarith
    rw [← hj, coeff_ramanujanPsi_tri, hj, hfilt, Finset.card_singleton, Nat.cast_one]
  · push Not at hex; rw [coeff_ramanujanPsi_eq_zero ℤ hex]
    have hfilt : ((Finset.range K).filter fun j' : ℕ ↦ j' * (j' + 1) / 2 = m) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro j' _ hj'; exact hex j' hj'
    rw [hfilt, Finset.card_empty, Nat.cast_zero]

private theorem card_four_pairs {x₀ y₀ : ℤ} (hx : x₀ ≠ -x₀) (hy : y₀ ≠ -y₀) :
    ({(x₀, y₀), (x₀, -y₀), (-x₀, y₀), (-x₀, -y₀)} : Finset (ℤ × ℤ)).card = 4 := by
  have h1 : (x₀, y₀) ∉ ({(x₀, -y₀), (-x₀, y₀), (-x₀, -y₀)} : Finset (ℤ × ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  have h2 : (x₀, -y₀) ∉ ({(-x₀, y₀), (-x₀, -y₀)} : Finset (ℤ × ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  have h3 : (-x₀, y₀) ∉ ({(-x₀, -y₀)} : Finset (ℤ × ℤ)) := by
    simp only [Finset.mem_singleton, Prod.mk.injEq]; omega
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]

/-- If every fiber of `π : Q → P` consists of the four sign variants `(±x₀ q, ±y₀ q)` with
`x₀ q ≠ 0` and `y₀ q ≠ 0`, then `Q.card = 4 * P.card`. -/
theorem card_eq_four_mul_of_pm_fibers {α : Type*}
    (Q : Finset (ℤ × ℤ)) (P : Finset α) (π : ℤ × ℤ → α) (x₀ y₀ : α → ℤ)
    (hmaps : ∀ p ∈ Q, π p ∈ P)
    (hx_ne : ∀ q ∈ P, x₀ q ≠ -x₀ q) (hy_ne : ∀ q ∈ P, y₀ q ≠ -y₀ q)
    (hmem_pm : ∀ q ∈ P,
      (x₀ q, y₀ q) ∈ Q ∧ π (x₀ q, y₀ q) = q ∧
      (x₀ q, -y₀ q) ∈ Q ∧ π (x₀ q, -y₀ q) = q ∧
      (-x₀ q, y₀ q) ∈ Q ∧ π (-x₀ q, y₀ q) = q ∧
      (-x₀ q, -y₀ q) ∈ Q ∧ π (-x₀ q, -y₀ q) = q)
    (hfib_sub : ∀ q ∈ P, ∀ p ∈ Q, π p = q →
      (p.1 = x₀ q ∨ p.1 = -x₀ q) ∧ (p.2 = y₀ q ∨ p.2 = -y₀ q)) :
    Q.card = 4 * P.card := by
  classical
  have hfib : ∀ q ∈ P, (Q.filter fun p ↦ π p = q).card = 4 := by
    intro q hq
    obtain ⟨h11, h12, h21, h22, h31, h32, h41, h42⟩ := hmem_pm q hq
    have hset : (Q.filter fun p ↦ π p = q) =
        {(x₀ q, y₀ q), (x₀ q, -y₀ q), (-x₀ q, y₀ q), (-x₀ q, -y₀ q)} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨hp, hπ⟩ ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨hu, hv⟩ := hfib_sub q hq (u, v) hp hπ
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h11, h12⟩
        · exact ⟨h21, h22⟩
        · exact ⟨h31, h32⟩
        · exact ⟨h41, h42⟩
    rw [hset]; exact card_four_pairs (hx_ne q hq) (hy_ne q hq)
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib,
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- A square in `ℤ` is congruent to `0` or `1` modulo `4`. -/
theorem int_sq_mod_four (z : ℤ) : z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
  have hz : z = z % 2 + 2 * (z / 2) := (Int.emod_add_mul_ediv z 2).symm
  rcases (by omega : z % 2 = 0 ∨ z % 2 = 1) with h | h
  · have hsq : z ^ 2 = 4 * (z / 2) ^ 2 := by
      calc z ^ 2 = (z % 2 + 2 * (z / 2)) ^ 2 := by rw [← hz]
        _ = 4 * (z / 2) ^ 2 := by rw [h]; ring
    left; omega
  · have hsq : z ^ 2 = 1 + 4 * ((z / 2) + (z / 2) ^ 2) := by
      calc z ^ 2 = (z % 2 + 2 * (z / 2)) ^ 2 := by rw [← hz]
        _ = 1 + 4 * ((z / 2) + (z / 2) ^ 2) := by rw [h]; ring
    right; omega

/-- If `z ^ 2 % 4 = 0` in `ℤ`, then `z` is even. -/
theorem int_even_of_sq_mod_four_eq_zero {z : ℤ} (h : z ^ 2 % 4 = 0) : z % 2 = 0 := by
  have hz : z = z % 2 + 2 * (z / 2) := (Int.emod_add_mul_ediv z 2).symm
  rcases (by omega : z % 2 = 0 ∨ z % 2 = 1) with h0 | h1
  · exact h0
  · exfalso
    have hsq : z ^ 2 = 1 + 4 * ((z / 2) + (z / 2) ^ 2) := by
      calc z ^ 2 = (z % 2 + 2 * (z / 2)) ^ 2 := by rw [← hz]
        _ = 1 + 4 * ((z / 2) + (z / 2) ^ 2) := by rw [h1]; ring
    omega

/-- If `z ^ 2 % 4 = 1` in `ℤ`, then `z` is odd. -/
theorem int_odd_of_sq_mod_four_eq_one {z : ℤ} (h : z ^ 2 % 4 = 1) : z % 2 = 1 := by
  have hz : z = z % 2 + 2 * (z / 2) := (Int.emod_add_mul_ediv z 2).symm
  rcases (by omega : z % 2 = 0 ∨ z % 2 = 1) with h0 | h1
  · exfalso
    have hsq : z ^ 2 = 4 * (z / 2) ^ 2 := by
      calc z ^ 2 = (z % 2 + 2 * (z / 2)) ^ 2 := by rw [← hz]
        _ = 4 * (z / 2) ^ 2 := by rw [h0]; ring
    omega
  · exact h1

/-- If `z` is even, then `z ^ 2 % 8` is `0` or `4`. -/
theorem int_sq_mod_eight_of_even {z : ℤ} (hz : z % 2 = 0) :
    z ^ 2 % 8 = 0 ∨ z ^ 2 % 8 = 4 := by
  have hzq : z = z % 2 + 2 * (z / 2) := (Int.emod_add_mul_ediv z 2).symm
  have h4 := int_sq_mod_four (z / 2)
  have hsq : z ^ 2 = 4 * (z / 2) ^ 2 := by
    calc z ^ 2 = (z % 2 + 2 * (z / 2)) ^ 2 := by rw [← hzq]
      _ = 4 * (z / 2) ^ 2 := by rw [hz]; ring
  omega

/-- A square in `ℤ` is congruent to `0` or `1` modulo `3`. -/
theorem int_sq_mod_three (z : ℤ) : z ^ 2 % 3 = 0 ∨ z ^ 2 % 3 = 1 := by
  have hz : z = z % 3 + 3 * (z / 3) := (Int.emod_add_mul_ediv z 3).symm
  rcases (by omega : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2) with h | h | h
  · have hsq : z ^ 2 = 9 * (z / 3) ^ 2 := by
      calc z ^ 2 = (z % 3 + 3 * (z / 3)) ^ 2 := by rw [← hz]
        _ = 9 * (z / 3) ^ 2 := by rw [h]; ring
    left; omega
  · have hsq : z ^ 2 = 1 + 3 * (2 * (z / 3) + 3 * (z / 3) ^ 2) := by
      calc z ^ 2 = (z % 3 + 3 * (z / 3)) ^ 2 := by rw [← hz]
        _ = 1 + 3 * (2 * (z / 3) + 3 * (z / 3) ^ 2) := by rw [h]; ring
    right; omega
  · have hsq : z ^ 2 = 1 + 3 * (1 + 4 * (z / 3) + 3 * (z / 3) ^ 2) := by
      calc z ^ 2 = (z % 3 + 3 * (z / 3)) ^ 2 := by rw [← hz]
        _ = 1 + 3 * (1 + 4 * (z / 3) + 3 * (z / 3) ^ 2) := by rw [h]; ring
    right; omega

/-- If `z ^ 2 % 3 = 1` in `ℤ`, then `z % 3 ∈ {1, 2}`. -/
theorem int_not_dvd_three_of_sq_mod_three_eq_one {z : ℤ} (h : z ^ 2 % 3 = 1) :
    z % 3 = 1 ∨ z % 3 = 2 := by
  have hz : z = z % 3 + 3 * (z / 3) := (Int.emod_add_mul_ediv z 3).symm
  rcases (by omega : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2) with h0 | h1 | h2
  · exfalso
    have hsq : z ^ 2 = 9 * (z / 3) ^ 2 := by
      calc z ^ 2 = (z % 3 + 3 * (z / 3)) ^ 2 := by rw [← hz]
        _ = 9 * (z / 3) ^ 2 := by rw [h0]; ring
    omega
  · exact Or.inl h1
  · exact Or.inr h2

/-- If `z` is odd, then `z ^ 2 % 8 = 1`. -/
theorem int_sq_mod_eight_of_odd {z : ℤ} (hz : z % 2 = 1) : (z ^ 2) % 8 = 1 := by
  have hzq : z = z % 2 + 2 * (z / 2) := (Int.emod_add_mul_ediv z 2).symm
  have haq : z / 2 = (z / 2) % 2 + 2 * ((z / 2) / 2) := (Int.emod_add_mul_ediv (z / 2) 2).symm
  rcases (by omega : (z / 2) % 2 = 0 ∨ (z / 2) % 2 = 1) with h0 | h1
  · have hsq : z ^ 2 = 1 + 8 * ((z / 2) / 2 + 2 * ((z / 2) / 2) ^ 2) := by
      calc z ^ 2 = (z % 2 + 2 * ((z / 2) % 2 + 2 * ((z / 2) / 2))) ^ 2 := by rw [← haq, ← hzq]
        _ = 1 + 8 * ((z / 2) / 2 + 2 * ((z / 2) / 2) ^ 2) := by rw [hz, h0]; ring
    omega
  · have hsq : z ^ 2 = 1 + 8 * (1 + 3 * ((z / 2) / 2) + 2 * ((z / 2) / 2) ^ 2) := by
      calc z ^ 2 = (z % 2 + 2 * ((z / 2) % 2 + 2 * ((z / 2) / 2))) ^ 2 := by rw [← haq, ← hzq]
        _ = 1 + 8 * (1 + 3 * ((z / 2) / 2) + 2 * ((z / 2) / 2) ^ 2) := by rw [hz, h1]; ring
    omega

/-- Pentagonal index `r` corresponding to an integer `x ≡ ±1 (mod 6)` via `6r - 1 = ±x`. -/
def toPentIdx (x : ℤ) : ℤ :=
  if x % 6 = 5 then (x + 1) / 6 else (-x + 1) / 6

/-- Definitional equation for `toPentIdx`. -/
theorem toPentIdx_def :
    toPentIdx = fun x : ℤ ↦ if x % 6 = 5 then (x + 1) / 6 else (-x + 1) / 6 := by
  unfold toPentIdx; rfl

/-- Applied form of `toPentIdx`. -/
@[simp, grind =] theorem toPentIdx_apply (x : ℤ) :
    toPentIdx x = if x % 6 = 5 then (x + 1) / 6 else (-x + 1) / 6 := by
  unfold toPentIdx; rfl

/-- Whenever `x % 6 ∈ {1, 5}`, `(6 * toPentIdx x - 1)^2 = x^2`. -/
theorem six_mul_toPentIdx_sub_one_sq {x : ℤ} (hx : x % 6 = 1 ∨ x % 6 = 5) :
    (6 * toPentIdx x - 1) ^ 2 = x ^ 2 := by
  rw [toPentIdx_apply]
  rcases hx with h1 | h5
  · rw [ite_eq_right_iff.mpr (by omega)]
    have h6 : 6 * ((-x + 1) / 6) = -x + 1 := by omega
    rw [h6]; ring
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h5 h)]
    have h6 : 6 * ((x + 1) / 6) = x + 1 := by omega
    rw [h6]; ring

end Papers.arxiv_2610_20135
