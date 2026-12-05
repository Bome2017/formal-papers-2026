module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debattam Das, Krishnendu Gongopadhyay,
   Khushi Mishra, "Combinatorial Structure of Inert and Ambiguous Classes in Modular Group",
   arXiv:2602.19176 (v1), https://arxiv.org/abs/2602.19176. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Papers.arxiv_2602_19176.InertWords
import Mathlib.Data.Int.GCD
import Mathlib.Data.Set.Card

/-!
# Divisor Decomposition and Cardinality of Inert `(AB)`-Words

Two-adic divisor decomposition, overlap and disjointness properties of the anti-periodic sequence
sets `T_{2t, m}`, and exact cardinality formulas for `T_{2t}` and `𝒯_{4t}` from Section 2 of
`arXiv:2602.19176v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_19176.oddPart`, `Papers.arxiv_2602_19176.two_pow_mul_oddPart`,
  `Papers.arxiv_2602_19176.mem_divisors_eq_two_pow_mul`: odd part `ordCompl[2] t` and unique
  `2`-adic factorization of divisors of `t`.
* `Papers.arxiv_2602_19176.lemma_2_5_1`, `Papers.arxiv_2602_19176.lemma_2_5_2`,
  `Papers.arxiv_2602_19176.lemma_2_5_2_counterexample_l0`,
  `Papers.arxiv_2602_19176.lemma_2_5_3`, `Papers.arxiv_2602_19176.lemma_2_5_4`: intersection
  and inclusion relations among prime-power anti-periodic sequence sets (with counterexample to
  the `l = 0` boundary case of Lemma 2.5(2)).
* `Papers.arxiv_2602_19176.lemma_2_6_1`, `Papers.arxiv_2602_19176.lemma_2_6_2`,
  `Papers.arxiv_2602_19176.lemma_2_6_3`: maximal odd-divisor inclusions and disjointness across
  distinct `2`-adic valuations.
* `Papers.arxiv_2602_19176.thm_2_7_card_inertSeqSet`,
  `Papers.arxiv_2602_19176.thm_2_7_card_inertWordSet`,
  `Papers.arxiv_2602_19176.inert_maximal_extension_remark`: exact counts of `T_{2t}` and
  `𝒯_{4t}` via disjoint maximal-divisor blocks.

## Source correspondence

* `main.tex` (`arXiv:2602.19176v1`, Section 2, lines 498–595):
  - Lemma 2.5 (`\label{2.5}`, lines 498–534): `lemma_2_5_1`, `lemma_2_5_2`, `lemma_2_5_3`,
    `lemma_2_5_4`.
  - Lemma 2.6 (`\label{2.6}`, lines 536–566): `lemma_2_6_1`, `lemma_2_6_2`, `lemma_2_6_3`.
  - Theorem 2.7 (`\label{2.7}`, lines 568–575): `thm_2_7_card_inertSeqSet`,
    `thm_2_7_card_inertWordSet`.
  - Remark (lines 577–595): `inert_maximal_extension_remark`.

## Formalization notes

* In Lemma 2.5(2) (`\label{2.5}`, `arXiv:2602.19176v1`, lines 506–509), the disjointness
  `T_{2t, 2^l} ∩ T_{2t, p_j^{k_j}} = ∅` requires `1 ≤ l`: at `l = 0`, `2 ^ 0 = 1` is odd, so
  `T_{2t, 1} ⊆ T_{2t, p_j^{k_j}}` has cardinality `2` (witnessed at `t = 3, l = 0, p = 3, k = 1`
  by `lemma_2_5_2_counterexample_l0`).
-/

public section

namespace Papers.arxiv_2602_19176

/-! ### Odd part and `2`-adic divisor decomposition -/

/-- The odd part of a natural number `t`, defined as the `2`-free part `ordCompl[2] t`. -/
def oddPart (t : ℕ) : ℕ :=
  ordCompl[2] t

/-- Definitional unfolding of `oddPart`. -/
theorem oddPart_def (t : ℕ) : oddPart t = ordCompl[2] t := by rfl

/-- The odd part of `t` divides `t`. -/
theorem oddPart_dvd (t : ℕ) : oddPart t ∣ t :=
  Nat.ordCompl_dvd t 2

/-- The odd part of a positive natural number is positive. -/
theorem oddPart_pos {t : ℕ} (ht : 1 ≤ t) : 1 ≤ oddPart t :=
  Nat.pos_of_dvd_of_pos (oddPart_dvd t) ht

/-- The odd part of a positive natural number is odd. -/
theorem odd_oddPart {t : ℕ} (ht : 1 ≤ t) : Odd (oddPart t) := by
  rw [oddPart_def, ← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact Nat.not_dvd_ordCompl Nat.prime_two (by omega)

/-- Every natural number decomposes as the product of its `2`-power part and its odd part. -/
theorem two_pow_mul_oddPart (t : ℕ) : 2 ^ t.factorization 2 * oddPart t = t := by
  simpa [oddPart_def] using Nat.ordProj_mul_ordCompl_eq_self t 2

/-- For every `l ≤ t.factorization 2`, the divisor `2 ^ l * oddPart t` divides `t`. -/
theorem two_pow_mul_oddPart_dvd {t l : ℕ} (hl : l ≤ t.factorization 2) :
    2 ^ l * oddPart t ∣ t := by
  simpa [two_pow_mul_oddPart t] using mul_dvd_mul_right (pow_dvd_pow 2 hl) (oddPart t)

/-- If `2 ^ l * y` divides a positive natural number `t`, then `l ≤ t.factorization 2`. -/
theorem two_pow_le_of_mul_oddPart {t l y : ℕ} (ht : 1 ≤ t) (h : 2 ^ l * y ∣ t) :
    l ≤ t.factorization 2 :=
  (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp ((dvd_mul_right (2 ^ l) y).trans h)

/-- A natural number `y` divides `oddPart t` (`1 ≤ t`) iff `y ∣ t` and `y` is odd. -/
theorem dvd_oddPart_iff {t y : ℕ} (ht : 1 ≤ t) : y ∣ oddPart t ↔ y ∣ t ∧ Odd y := by
  constructor
  · intro hy
    refine ⟨hy.trans (oddPart_dvd t), ?_⟩
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h2y
    have h2o : 2 ∣ oddPart t := h2y.trans hy
    exact (Nat.not_even_iff_odd.mpr (odd_oddPart ht)) (even_iff_two_dvd.mpr h2o)
  · rintro ⟨hyt, hyodd⟩
    have hcop : Nat.Coprime y (2 ^ t.factorization 2) := by
      have h2 : Nat.Coprime y 2 := by
        rw [Nat.coprime_two_right]
        exact hyodd
      exact h2.pow_right _
    rw [← two_pow_mul_oddPart t] at hyt
    exact hcop.dvd_of_dvd_mul_left hyt

/-- The representation of a positive natural number as `2 ^ l * y` with `y` odd is unique. -/
theorem two_pow_mul_odd_eq_iff {l₁ l₂ y₁ y₂ : ℕ} (hy₁ : Odd y₁) (hy₂ : Odd y₂) :
    2 ^ l₁ * y₁ = 2 ^ l₂ * y₂ ↔ l₁ = l₂ ∧ y₁ = y₂ := by
  constructor
  · intro heq
    have hval : ∀ (l : ℕ) {y : ℕ}, Odd y → (2 ^ l * y).factorization 2 = l := by
      intro l y hy
      have hy0 : y ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hy
      have h2y : y.factorization 2 = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        right; left
        exact fun h ↦ (Nat.not_even_iff_odd.mpr hy) (even_iff_two_dvd.mpr h)
      rw [Nat.factorization_mul (by positivity) hy0, Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, h2y, add_zero]
    have hl : l₁ = l₂ := by
      have h1 := hval l₁ hy₁
      have h2 := hval l₂ hy₂
      rw [heq] at h1
      omega
    subst hl
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) heq⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Every divisor `m` of a positive natural number `t` factors as
`2 ^ m.factorization 2 * oddPart m` with `m.factorization 2 ≤ t.factorization 2` and
`oddPart m ∣ oddPart t`. -/
theorem dvd_eq_two_pow_mul_oddPart {t m : ℕ} (ht : 1 ≤ t) (hm : m ∣ t) :
    m = 2 ^ m.factorization 2 * oddPart m ∧
      m.factorization 2 ≤ t.factorization 2 ∧
      oddPart m ∣ oddPart t := by
  have hm_pos : 1 ≤ m := Nat.pos_of_dvd_of_pos hm ht
  have heq : m = 2 ^ m.factorization 2 * oddPart m := (two_pow_mul_oddPart m).symm
  have hl : m.factorization 2 ≤ t.factorization 2 :=
    two_pow_le_of_mul_oddPart ht (heq ▸ hm)
  have hy : oddPart m ∣ oddPart t :=
    (dvd_oddPart_iff ht).mpr ⟨(oddPart_dvd m).trans hm, odd_oddPart hm_pos⟩
  exact ⟨heq, hl, hy⟩

/-- Every divisor `m` of `t` (`1 ≤ t`) decomposes uniquely as `m = 2 ^ l * y` with
`l ≤ t.factorization 2` and `y ∣ oddPart t`. -/
theorem mem_divisors_eq_two_pow_mul {t m : ℕ} (ht : 1 ≤ t) (hm : m ∣ t) :
    ∃! p : ℕ × ℕ, p.1 ≤ t.factorization 2 ∧ p.2 ∣ oddPart t ∧ m = 2 ^ p.1 * p.2 := by
  obtain ⟨heq, hl, hy⟩ := dvd_eq_two_pow_mul_oddPart ht hm
  refine ⟨(m.factorization 2, oddPart m), ⟨hl, hy, heq⟩, ?_⟩
  rintro ⟨l, y⟩ ⟨_, hy', heq'⟩
  have hm_pos : 1 ≤ m := Nat.pos_of_dvd_of_pos hm ht
  have hyodd : Odd y := ((dvd_oddPart_iff ht).mp hy').2
  have huniq := (two_pow_mul_odd_eq_iff hyodd (odd_oddPart hm_pos)).mp (heq'.symm.trans heq)
  exact Prod.ext huniq.1 huniq.2

/-! ### Prime-power anti-periodic intersections and inclusions -/

/-- Anti-periodic sequence sets for distinct powers of `2` are disjoint. -/
theorem lemma_2_5_1 {t l₁ l₂ : ℕ} (hne : l₁ ≠ l₂) :
    antiPeriodicSeqs t (2 ^ l₁) ∩ antiPeriodicSeqs t (2 ^ l₂) = ∅ := by
  suffices hlt : ∀ {a b : ℕ}, b < a →
      antiPeriodicSeqs t (2 ^ a) ∩ antiPeriodicSeqs t (2 ^ b) = ∅ by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [Set.inter_comm]
      exact hlt h
    · exact hlt h
  intro a b hba
  ext α
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hαa hαb
  set h := a - b
  have hh_pos : 1 ≤ h := by omega
  have ha_eq : 2 ^ a = 2 ^ h * 2 ^ b := by
    rw [← pow_add, show h + b = a by omega]
  have hstep1 := (mem_antiPeriodicSeqs_iff.mp hαa).2 0
  have hstep2 := antiPeriodic_add_nat_mul hαb (2 ^ h) 0
  have hcast : ((2 ^ a : ℕ) : ZMod (2 * t)) =
      ((2 ^ h : ℕ) : ZMod (2 * t)) * ((2 ^ b : ℕ) : ZMod (2 * t)) := by
    rw [ha_eq, Nat.cast_mul]
  rw [hcast, hstep2] at hstep1
  have heven : Even (2 ^ h) := by
    rw [even_iff_two_dvd]
    exact dvd_pow_self 2 (by omega)
  rw [heven.neg_one_pow, one_mul] at hstep1
  have h0 : α 0 ≠ 0 := apply_ne_zero_of_mem_signSeqs (mem_antiPeriodicSeqs_iff.mp hαa).1 0
  omega

/-- For any `1 ≤ l` and odd `q`, the sets `T_{2t, 2^l}` and `T_{2t, q}` are disjoint. -/
theorem antiPeriodicSeqs_two_pow_inter_odd_eq_empty {t l q : ℕ} (hl : 1 ≤ l) (hq : Odd q) :
    antiPeriodicSeqs t (2 ^ l) ∩ antiPeriodicSeqs t q = ∅ := by
  ext α
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hα1 hα2
  have hstep1 := antiPeriodic_add_nat_mul hα1 q 0
  have hstep2 := antiPeriodic_add_nat_mul hα2 (2 ^ l) 0
  have hcomm : (0 : ZMod (2 * t)) + (q : ZMod (2 * t)) * ((2 ^ l : ℕ) : ZMod (2 * t)) =
      (0 : ZMod (2 * t)) + ((2 ^ l : ℕ) : ZMod (2 * t)) * (q : ZMod (2 * t)) := by
    ring
  rw [hcomm, hstep2] at hstep1
  have heven : Even (2 ^ l) := by
    rw [even_iff_two_dvd]
    exact dvd_pow_self 2 (by omega)
  rw [heven.neg_one_pow, hq.neg_one_pow] at hstep1
  have h0 : α 0 ≠ 0 := apply_ne_zero_of_mem_signSeqs (mem_antiPeriodicSeqs_iff.mp hα1).1 0
  omega

/-- For `1 ≤ l` and an odd prime `p`, the sets `T_{2t, 2^l}` and `T_{2t, p^k}` are disjoint. -/
theorem lemma_2_5_2 {t l p k : ℕ} (hl : 1 ≤ l) (hp : p.Prime) (hp2 : p ≠ 2) :
    antiPeriodicSeqs t (2 ^ l) ∩ antiPeriodicSeqs t (p ^ k) = ∅ :=
  antiPeriodicSeqs_two_pow_inter_odd_eq_empty hl (hp.odd_of_ne_two hp2).pow

/-- Counterexample showing that `1 ≤ l` cannot be dropped to `0 ≤ l` in the disjointness of
`T_{2t, 2^l}` and `T_{2t, p^k}`: at `t = 3`, `l = 0`, `p = 3`, `k = 1`, we have
`T_{6, 1} ⊆ T_{6, 3}`, witnessed by `i ↦ (-1)^i.val`, and `|T_{6, 1} ∩ T_{6, 3}| = 2`. -/
theorem lemma_2_5_2_counterexample_l0 :
    let α : ZMod (2 * 3) → ℤ := fun i ↦ (-1 : ℤ) ^ i.val
    2 ^ 0 ∣ 3 ∧ 3 ^ 1 ∣ 3 ∧ Nat.Prime 3 ∧ (3 : ℕ) ≠ 2 ∧
      antiPeriodicSeqs 3 (2 ^ 0) ⊆ antiPeriodicSeqs 3 (3 ^ 1) ∧
      α ∈ antiPeriodicSeqs 3 (2 ^ 0) ∩ antiPeriodicSeqs 3 (3 ^ 1) ∧
      (antiPeriodicSeqs 3 (2 ^ 0) ∩ antiPeriodicSeqs 3 (3 ^ 1)).Nonempty ∧
      Nat.card ↥(antiPeriodicSeqs 3 (2 ^ 0) ∩ antiPeriodicSeqs 3 (3 ^ 1)) = 2 := by
  intro α
  have hsub : antiPeriodicSeqs 3 (2 ^ 0) ⊆ antiPeriodicSeqs 3 (3 ^ 1) :=
    antiPeriodicSeqs_subset_of_dvd_odd (by norm_num) (by decide)
  have hmem1 : α ∈ antiPeriodicSeqs 3 (2 ^ 0) := by
    rw [mem_antiPeriodicSeqs_iff]
    refine ⟨mem_signSeqs_iff.mpr fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> decide
    · fin_cases i <;> decide
  have hmem : α ∈ antiPeriodicSeqs 3 (2 ^ 0) ∩ antiPeriodicSeqs 3 (3 ^ 1) :=
    ⟨hmem1, hsub hmem1⟩
  have hinter : antiPeriodicSeqs 3 (2 ^ 0) ∩ antiPeriodicSeqs 3 (3 ^ 1) =
      antiPeriodicSeqs 3 (2 ^ 0) := Set.inter_eq_left.mpr hsub
  have hcard : Nat.card ↥(antiPeriodicSeqs 3 (2 ^ 0) ∩ antiPeriodicSeqs 3 (3 ^ 1)) = 2 := by
    rw [hinter]
    simpa using card_antiPeriodicSeqs (t := 3) (m := 1) (by omega) (one_dvd 3)
  exact ⟨one_dvd 3, dvd_rfl, by decide, by decide, hsub, hmem, ⟨α, hmem⟩, hcard⟩

/-- Explicit description of `T_{2t, 1}` as alternating `±1`-sequences on `ZMod (2 * t)`. -/
theorem antiPeriodicSeqs_one_eq (t : ℕ) :
    antiPeriodicSeqs t 1 =
      {α ∈ signSeqs (2 * t) | ∀ i : ZMod (2 * t), α (i + 1) = -α i} := by
  ext α
  simp [mem_antiPeriodicSeqs_iff]

/-- For coprime odd natural numbers `u` and `v`, `T_{2t, u} ∩ T_{2t, v} = T_{2t, 1}`. -/
theorem antiPeriodicSeqs_inter_of_coprime_odd {t u v : ℕ}
    (hu : Odd u) (hv : Odd v) (hcop : u.Coprime v) :
    antiPeriodicSeqs t u ∩ antiPeriodicSeqs t v = antiPeriodicSeqs t 1 := by
  apply Set.Subset.antisymm
  · intro α hα
    rcases hα with ⟨hαu, hαv⟩
    rw [mem_antiPeriodicSeqs_iff]
    refine ⟨(mem_antiPeriodicSeqs_iff.mp hαu).1, fun i ↦ ?_⟩
    have hbez : (1 : ℤ) = (u : ℤ) * Nat.gcdA u v + (v : ℤ) * Nat.gcdB u v := by
      have hg := Nat.gcd_eq_gcd_ab u v
      rw [hcop.gcd_eq_one, Nat.cast_one] at hg
      exact hg
    set c : ℤ := Nat.gcdA u v
    set d : ℤ := Nat.gcdB u v
    have hodd_cd : Odd (c + d) := by
      rcases hu with ⟨a, rfl⟩
      rcases hv with ⟨b, rfl⟩
      refine ⟨-(c * (a : ℤ) + d * (b : ℤ)), ?_⟩
      push_cast at hbez
      linarith
    have hcast : (1 : ZMod (2 * t)) =
        (c : ZMod (2 * t)) * (u : ZMod (2 * t)) + (d : ZMod (2 * t)) * (v : ZMod (2 * t)) := by
      have hc := congr_arg (Int.cast : ℤ → ZMod (2 * t)) hbez
      push_cast at hc
      simpa [mul_comm] using hc
    have hstep1 := antiPeriodic_add_int_mul hαu c (i + (d : ZMod (2 * t)) * (v : ZMod (2 * t)))
    have hstep2 := antiPeriodic_add_int_mul hαv d i
    have hidx : i + ((1 : ℕ) : ZMod (2 * t)) =
        (i + (d : ZMod (2 * t)) * (v : ZMod (2 * t))) +
          (c : ZMod (2 * t)) * (u : ZMod (2 * t)) := by
      rw [Nat.cast_one, hcast]
      ring
    rw [hidx, hstep1, hstep2, ← mul_assoc]
    have hpow : (c.negOnePow : ℤ) * (d.negOnePow : ℤ) = -1 := by
      rw [← Units.val_mul, ← Int.negOnePow_add]
      rcases hodd_cd with ⟨k, hk⟩
      rw [hk, show 2 * k + 1 = k + k + 1 by ring, Int.negOnePow_add, Int.negOnePow_add]
      have hk2 : k.negOnePow * k.negOnePow = 1 := by
        rcases Int.units_eq_one_or k.negOnePow with h | h <;> simp [h]
      rw [hk2, one_mul]
      rfl
    rw [hpow]
    ring
  · exact Set.subset_inter
      (antiPeriodicSeqs_subset_of_dvd_odd (one_dvd u) (by simpa using hu))
      (antiPeriodicSeqs_subset_of_dvd_odd (one_dvd v) (by simpa using hv))

/-- For distinct odd primes `p₁ ≠ p₂`, `T_{2t, p₁^{k₁}} ∩ T_{2t, p₂^{k₂}} = T_{2t, 1}`. -/
theorem lemma_2_5_3 {t p₁ p₂ k₁ k₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₁2 : p₁ ≠ 2) (hp₂2 : p₂ ≠ 2) (hne : p₁ ≠ p₂) :
    antiPeriodicSeqs t (p₁ ^ k₁) ∩ antiPeriodicSeqs t (p₂ ^ k₂) = antiPeriodicSeqs t 1 :=
  antiPeriodicSeqs_inter_of_coprime_odd
    (hp₁.odd_of_ne_two hp₁2).pow
    (hp₂.odd_of_ne_two hp₂2).pow
    (((Nat.coprime_primes hp₁ hp₂).mpr hne).pow k₁ k₂)

/-- Monotonicity along odd prime powers: for an odd prime `p` and `k₁ ≤ k₂`,
`T_{2t, p^{k₁}} ⊆ T_{2t, p^{k₂}}`. -/
theorem lemma_2_5_4 {t p k₁ k₂ : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : k₁ ≤ k₂) :
    antiPeriodicSeqs t (p ^ k₁) ⊆ antiPeriodicSeqs t (p ^ k₂) := by
  have hdvd : p ^ k₁ ∣ p ^ k₂ := pow_dvd_pow p hk
  have hp_pos : 0 < p := hp.pos
  have hquot : p ^ k₂ / p ^ k₁ = p ^ (k₂ - k₁) := by
    have hmul : p ^ k₂ = p ^ (k₂ - k₁) * p ^ k₁ := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    exact Nat.div_eq_of_eq_mul_left (by positivity) hmul
  exact antiPeriodicSeqs_subset_of_dvd_odd hdvd (hquot ▸ (hp.odd_of_ne_two hp2).pow)

/-! ### Maximal odd-divisor inclusions and disjointness across `2`-powers -/

/-- Every odd divisor `y ∣ oddPart t` satisfies `T_{2t, y} ⊆ T_{2t, oddPart t}`. -/
theorem lemma_2_6_1 {t y : ℕ} (ht : 1 ≤ t) (hy : y ∣ oddPart t) :
    antiPeriodicSeqs t y ⊆ antiPeriodicSeqs t (oddPart t) := by
  have hodd_quot : Odd (oddPart t / y) := by
    have hq_dvd : oddPart t / y ∣ oddPart t := Nat.div_dvd_of_dvd hy
    exact ((dvd_oddPart_iff ht).mp hq_dvd).2
  exact antiPeriodicSeqs_subset_of_dvd_odd hy hodd_quot

/-- For every `l : ℕ` and odd divisor `y ∣ oddPart t`,
`T_{2t, 2^l * y} ⊆ T_{2t, 2^l * oddPart t}`. -/
theorem lemma_2_6_2 {t l y : ℕ} (ht : 1 ≤ t) (hy : y ∣ oddPart t) :
    antiPeriodicSeqs t (2 ^ l * y) ⊆ antiPeriodicSeqs t (2 ^ l * oddPart t) := by
  have hdvd : 2 ^ l * y ∣ 2 ^ l * oddPart t := mul_dvd_mul_left (2 ^ l) hy
  have hquot : (2 ^ l * oddPart t) / (2 ^ l * y) = oddPart t / y :=
    Nat.mul_div_mul_left (oddPart t) y (by positivity)
  have hodd_quot : Odd (oddPart t / y) :=
    ((dvd_oddPart_iff ht).mp (Nat.div_dvd_of_dvd hy)).2
  exact antiPeriodicSeqs_subset_of_dvd_odd hdvd (hquot ▸ hodd_quot)

/-- For distinct `2`-adic exponents `l₁ ≠ l₂` and odd `y, z`, the sets `T_{2t, 2^{l₁} * y}` and
`T_{2t, 2^{l₂} * z}` are disjoint. -/
theorem antiPeriodicSeqs_two_pow_mul_odd_inter_eq_empty {t l₁ l₂ y z : ℕ}
    (hne : l₁ ≠ l₂) (hy : Odd y) (hz : Odd z) :
    antiPeriodicSeqs t (2 ^ l₁ * y) ∩ antiPeriodicSeqs t (2 ^ l₂ * z) = ∅ := by
  suffices hlt : ∀ {a b u v : ℕ}, b < a → Odd u → Odd v →
      antiPeriodicSeqs t (2 ^ a * u) ∩ antiPeriodicSeqs t (2 ^ b * v) = ∅ by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [Set.inter_comm]
      exact hlt h hz hy
    · exact hlt h hy hz
  intro a b u v hba _ hv
  ext α
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hαa hαb
  set q := a - b
  have hq_pos : 1 ≤ q := by omega
  have hstep1 := antiPeriodic_add_nat_mul hαa v 0
  have hstep2 := antiPeriodic_add_nat_mul hαb (2 ^ q * u) 0
  have hnat : v * (2 ^ a * u) = (2 ^ q * u) * (2 ^ b * v) := by
    have ha : 2 ^ a = 2 ^ q * 2 ^ b := by
      rw [← pow_add, show q + b = a by omega]
    rw [ha]
    ring
  have hidx : (0 : ZMod (2 * t)) + (v : ZMod (2 * t)) * ((2 ^ a * u : ℕ) : ZMod (2 * t)) =
      (0 : ZMod (2 * t)) +
        ((2 ^ q * u : ℕ) : ZMod (2 * t)) * ((2 ^ b * v : ℕ) : ZMod (2 * t)) := by
    have hcast := congr_arg (Nat.cast : ℕ → ZMod (2 * t)) hnat
    simpa [Nat.cast_mul] using hcast
  rw [hidx, hstep2] at hstep1
  have heven : Even (2 ^ q * u) := by
    rw [even_iff_two_dvd]
    exact (dvd_pow_self 2 (by omega)).trans (dvd_mul_right (2 ^ q) u)
  rw [heven.neg_one_pow, hv.neg_one_pow] at hstep1
  have h0 : α 0 ≠ 0 := apply_ne_zero_of_mem_signSeqs (mem_antiPeriodicSeqs_iff.mp hαa).1 0
  omega

/-- For distinct `2`-adic exponents `l₁ ≠ l₂` and divisors `y, z ∣ oddPart t` (`1 ≤ t`),
`T_{2t, 2^{l₁} * y} ∩ T_{2t, 2^{l₂} * z} = ∅`. -/
theorem lemma_2_6_3 {t l₁ l₂ y z : ℕ} (ht : 1 ≤ t) (hne : l₁ ≠ l₂)
    (hy : y ∣ oddPart t) (hz : z ∣ oddPart t) :
    antiPeriodicSeqs t (2 ^ l₁ * y) ∩ antiPeriodicSeqs t (2 ^ l₂ * z) = ∅ :=
  antiPeriodicSeqs_two_pow_mul_odd_inter_eq_empty hne
    ((dvd_oddPart_iff ht).mp hy).2 ((dvd_oddPart_iff ht).mp hz).2

/-! ### Disjoint maximal-divisor union and exact cardinality of `T_{2t}` and `𝒯_{4t}` -/

/-- The maximal-divisor blocks `T_{2t, 2^l * oddPart t}` are pairwise disjoint across `l`. -/
theorem pairwiseDisjoint_antiPeriodicSeqs_maximal {t : ℕ} (ht : 1 ≤ t) :
    Set.PairwiseDisjoint (↑(Finset.range (t.factorization 2 + 1)) : Set ℕ)
      (fun l ↦ antiPeriodicSeqs t (2 ^ l * oddPart t)) := by
  intro l₁ _ l₂ _ hne
  exact Set.disjoint_iff_inter_eq_empty.mpr (lemma_2_6_3 ht hne dvd_rfl dvd_rfl)

/-- Every inert sequence set `T_{2t}` (`1 ≤ t`) is the union of the maximal-divisor blocks
`T_{2t, 2^l * oddPart t}` for `0 ≤ l ≤ t.factorization 2`. -/
theorem inertSeqSet_eq_biUnion_maximal {t : ℕ} (ht : 1 ≤ t) :
    inertSeqSet t =
      ⋃ l ∈ Finset.range (t.factorization 2 + 1),
        antiPeriodicSeqs t (2 ^ l * oddPart t) := by
  ext α
  rw [mem_inertSeqSet_iff_dvd ht]
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨m, hm, hα⟩
    obtain ⟨heq, hl, hy⟩ := dvd_eq_two_pow_mul_oddPart ht hm
    refine ⟨m.factorization 2, by omega, ?_⟩
    rw [heq] at hα
    exact lemma_2_6_2 ht hy hα
  · rintro ⟨l, hl, hα⟩
    exact ⟨2 ^ l * oddPart t, two_pow_mul_oddPart_dvd (by omega), hα⟩

private lemma natCard_biUnion_finset {α ι : Type*} (s : Finset ι) (f : ι → Set α)
    (hdisj : Set.PairwiseDisjoint (↑s : Set ι) f) (hfin : ∀ i ∈ s, (f i).Finite) :
    Nat.card ↥(⋃ i ∈ s, f i) = ∑ i ∈ s, Nat.card ↥(f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj_s : Set.PairwiseDisjoint (↑s : Set ι) f :=
      hdisj.subset (by simp)
    have hfin_s : ∀ i ∈ s, (f i).Finite := fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hfin_a : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfin_u : (⋃ i ∈ s, f i).Finite := s.finite_toSet.biUnion hfin_s
    have hdisj_au : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    have hunion : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
      ext x
      simp [Set.mem_iUnion]
    rw [hunion, Finset.sum_insert ha, ← ih hdisj_s hfin_s]
    have h1 := hfin_a.to_subtype
    have h2 := hfin_u.to_subtype
    rw [Nat.card_congr (Equiv.Set.union hdisj_au), Nat.card_sum]

/-- Exact cardinality of the inert binary sequence set `T_{2t}` (`1 ≤ t`):
`|T_{2t}| = ∑_{l=0}^{v_2(t)} 2^{2^l · oddPart(t)}`. -/
theorem thm_2_7_card_inertSeqSet {t : ℕ} (ht : 1 ≤ t) :
    Nat.card (inertSeqSet t) =
      ∑ l ∈ Finset.range (t.factorization 2 + 1), 2 ^ (2 ^ l * oddPart t) := by
  rw [inertSeqSet_eq_biUnion_maximal ht]
  have hfin : ∀ l ∈ Finset.range (t.factorization 2 + 1),
      (antiPeriodicSeqs t (2 ^ l * oddPart t)).Finite := by
    intro l hl
    have hdvd : 2 ^ l * oddPart t ∣ t :=
      two_pow_mul_oddPart_dvd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
    have hcard : Nat.card (antiPeriodicSeqs t (2 ^ l * oddPart t)) = 2 ^ (2 ^ l * oddPart t) :=
      card_antiPeriodicSeqs ht hdvd
    have hne : Nat.card (antiPeriodicSeqs t (2 ^ l * oddPart t)) ≠ 0 := by
      rw [hcard]
      positivity
    exact Set.finite_coe_iff.mp (Nat.finite_of_card_ne_zero hne)
  rw [natCard_biUnion_finset _ _ (pairwiseDisjoint_antiPeriodicSeqs_maximal ht) hfin]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  exact card_antiPeriodicSeqs ht
    (two_pow_mul_oddPart_dvd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)))

/-- Exact cardinality of the inert `(AB)`-word set `𝒯_{4t}` (`1 ≤ t`):
`|𝒯_{4t}| = ∑_{l=0}^{v_2(t)} 2^{2^l · oddPart(t)}`. -/
theorem thm_2_7_card_inertWordSet {t : ℕ} (ht : 1 ≤ t) :
    Nat.card (inertWordSet t) =
      ∑ l ∈ Finset.range (t.factorization 2 + 1), 2 ^ (2 ^ l * oddPart t) := by
  rw [Nat.card_congr (inertWordEquivSeq ht), thm_2_7_card_inertSeqSet ht]

/-- Every divisor `m ∣ t` (`1 ≤ t`) contributes only through its maximal odd-extended divisor
`2 ^ m.factorization 2 * oddPart t`, and maximal blocks with distinct `2`-adic exponents are
disjoint. -/
theorem inert_maximal_extension_remark {t : ℕ} (ht : 1 ≤ t) :
    (∀ m : ℕ, m ∣ t →
      m.factorization 2 ≤ t.factorization 2 ∧
        2 ^ m.factorization 2 * oddPart t ∣ t ∧
        antiPeriodicSeqs t m ⊆ antiPeriodicSeqs t (2 ^ m.factorization 2 * oddPart t)) ∧
      (∀ l₁ l₂ : ℕ, l₁ ≠ l₂ →
        Disjoint (antiPeriodicSeqs t (2 ^ l₁ * oddPart t))
          (antiPeriodicSeqs t (2 ^ l₂ * oddPart t))) := by
  refine ⟨fun m hm ↦ ?_, fun l₁ l₂ hne ↦ ?_⟩
  · obtain ⟨heq, hl, hy⟩ := dvd_eq_two_pow_mul_oddPart ht hm
    refine ⟨hl, two_pow_mul_oddPart_dvd hl, ?_⟩
    conv_lhs => rw [heq]
    exact lemma_2_6_2 ht hy
  · exact Set.disjoint_iff_inter_eq_empty.mpr (lemma_2_6_3 ht hne dvd_rfl dvd_rfl)

end Papers.arxiv_2602_19176
