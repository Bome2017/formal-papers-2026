module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Craig Costello, Gaurish Korpal, "On pairs
   of primes with small order reciprocity", arXiv:2608.03268, https://arxiv.org/abs/2608.03268,
   DOI: https://doi.org/10.1090/conm/840/16821. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03268.Defs

/-!
# Sieving Algorithms and Proof of Correctness

This module formalizes Algorithms 1 and 2 and their soundness, completeness, and duplicate-freeness
proofs from Section 2 (`sec:algo`) and Section 2.1 of Costello and Korpal, *On pairs of primes with
small order reciprocity* (`arXiv:2608.03268`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2608_03268.reciprocity`: Algorithm 1 (`\mathtt{reciprocity}(p, \alpha_p, k, k')`),
  enumerating primes `q < p` with `(k, k')`-order reciprocity with `p` from powers of a primitive
  root `α_p` modulo `p`.
- `Papers.arxiv_2608_03268.primepairs`: Algorithm 2 (`\mathtt{primepairs}(P, A, k, k')`),
  enumerating all prime pairs with `(k, k')`-order reciprocity whose larger prime belongs to `P`.
- `Papers.arxiv_2608_03268.mem_reciprocity_iff`,
  `Papers.arxiv_2608_03268.reciprocity_nodup`: exact characterization and duplicate-freeness of
  Algorithm 1.
- `Papers.arxiv_2608_03268.mem_primepairs_iff`,
  `Papers.arxiv_2608_03268.primepairs_nodup`: exact characterization and duplicate-freeness of
  Algorithm 2.

## Source correspondence

- `arxiv.tex`:
  - Algorithm 1 (`alg:reciprocity`): `reciprocity`.
  - Algorithm 2 (`alg:primepairs`): `primepairs`.
  - Section 2.1 (`Proof of correctness`): `mem_reciprocity_iff`, `reciprocity_nodup`,
    `mem_primepairs_iff`, `primepairs_nodup`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_03268

/-! ### 1. Algorithm 1 (`reciprocity`) and Algorithm 2 (`primepairs`) -/

/-- Algorithm 1 (`reciprocity(p, α_p, k, k')`): given a prime `p`, a primitive root `α_p` modulo
`p`, and target multiplicative orders `k, k'`, returns the list of all primes `q < p` such that
`HasOrderReciprocity p q k k'` (i.e., `orderOf (p : ZMod q) = k` and
`orderOf (q : ZMod p) = k'`). -/
def reciprocity (p α_p k k' : ℕ) : List ℕ :=
  if p % k' = 1 % k' then
    let t := (p - 1) / k'
    (List.range' 1 (k' - 1)).filterMap fun s ↦
      let m := s * t
      if Nat.gcd m (p - 1) = t then
        let q := (α_p ^ m) % p
        if q % k = 1 % k ∧ q.Prime then
          if p ^ k % q = 1 % q ∧
              (List.range' 1 (k - 1)).all fun d ↦ !(k % d = 0 && p ^ d % q = 1 % q) then
            some q
          else
            none
        else
          none
      else
        none
  else
    []

/-- Algorithm 2 (`primepairs(P, A, k, k')`): given a list of primes `P` and a parallel list `A` of
primitive roots modulo the corresponding primes in `P`, returns all pairs `(a, b)` of primes with
`HasOrderReciprocity a b k k'` whose larger prime (`max a b`) belongs to `P`. -/
def primepairs (P A : List ℕ) (k k' : ℕ) : List (ℕ × ℕ) :=
  (P.zip A).flatMap fun (p, α_p) ↦
    let first := (reciprocity p α_p k k').map fun q ↦ (p, q)
    let second := if k ≠ k' then (reciprocity p α_p k' k).map fun q' ↦ (q', p) else []
    first ++ second

/-! ### 2. Soundness and Completeness of Algorithm 1 (`reciprocity`) -/

private lemma mem_range'_one_sub_one_iff {x n : ℕ} :
    x ∈ List.range' 1 (n - 1) ↔ 1 ≤ x ∧ x < n := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨hx1, hxn⟩
    exact ⟨x - 1, by omega, by omega⟩

private lemma orderOf_zmod_eq_iff_pow_and_range {a b k : ℕ} (hb : b.Prime)
    (hab : (a : ZMod b) ≠ 0) (hk : 1 ≤ k) :
    orderOf (a : ZMod b) = k ↔
      a ^ k % b = 1 % b ∧ ∀ d ∈ List.range' 1 (k - 1), k % d = 0 → a ^ d % b ≠ 1 % b := by
  have : Fact b.Prime := ⟨hb⟩
  have hpow_iff (m : ℕ) : a ^ m % b = 1 % b ↔ ((a : ZMod b) ^ m) = 1 := by
    rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff]
    push_cast
    rfl
  constructor
  · rintro rfl
    refine ⟨(hpow_iff _).mpr (pow_orderOf_eq_one _), fun d hd hdvd hmod ↦ ?_⟩
    rw [mem_range'_one_sub_one_iff] at hd
    have hcast : ((a : ZMod b) ^ d) = 1 := (hpow_iff d).mp hmod
    have hle := orderOf_le_of_pow_eq_one hd.1 hcast
    omega
  · rintro ⟨hk_mod, hmin⟩
    have hk_cast : ((a : ZMod b) ^ k) = 1 := (hpow_iff k).mp hk_mod
    have hle : orderOf (a : ZMod b) ≤ k := orderOf_le_of_pow_eq_one (by omega) hk_cast
    have hb1 : 0 < b - 1 := by
      have := hb.one_lt
      omega
    have hpos : 0 < orderOf (a : ZMod b) :=
      orderOf_pos_iff.mpr
        (isOfFinOrder_iff_pow_eq_one.mpr ⟨b - 1, hb1, ZMod.pow_card_sub_one_eq_one hab⟩)
    by_contra hne
    have hlt : orderOf (a : ZMod b) < k := Nat.lt_of_le_of_ne hle hne
    have hdvd : orderOf (a : ZMod b) ∣ k := orderOf_dvd_of_pow_eq_one hk_cast
    refine hmin (orderOf (a : ZMod b)) (mem_range'_one_sub_one_iff.mpr ⟨hpos, hlt⟩)
      (Nat.mod_eq_zero_of_dvd hdvd) ((hpow_iff _).mpr (pow_orderOf_eq_one _))

private lemma zmod_natCast_ne_zero_of_prime_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q < p) : (p : ZMod q) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hdvd
  have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd
  omega

/-- **Soundness and completeness of Algorithm 1** (Section 2.1): for every prime `p`, primitive
root `α_p` modulo `p` (`orderOf (α_p : ZMod p) = p - 1`), and natural numbers `q, k, k'`, `q` is
returned by `reciprocity p α_p k k'` if and only if `q < p` and `HasOrderReciprocity p q k k'`. -/
theorem mem_reciprocity_iff {p α_p q k k' : ℕ} (hp : p.Prime)
    (hα : orderOf (α_p : ZMod p) = p - 1) :
    q ∈ reciprocity p α_p k k' ↔ q < p ∧ HasOrderReciprocity p q k k' := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hmem
    unfold reciprocity at hmem
    split_ifs at hmem with hp_mod
    · rw [List.mem_filterMap] at hmem
      obtain ⟨s, hs_range, hs_some⟩ := hmem
      rw [mem_range'_one_sub_one_iff] at hs_range
      dsimp only at hs_some
      split_ifs at hs_some with hgcd hq_cond hpow_cond
      injection hs_some with hq_eq
      subst hq_eq
      rcases hq_cond with ⟨hq_mod_k, hq_prime⟩
      rcases hpow_cond with ⟨hp_pow_k, hall⟩
      set t := (p - 1) / k'
      set m := s * t
      have hq_lt_p : (α_p ^ m) % p < p := Nat.mod_lt _ hp.pos
      have hp_ne_q : p ≠ (α_p ^ m) % p := by omega
      have hk'_ne_zero : k' ≠ 0 := by
        rintro rfl
        simp only [Nat.mod_zero] at hp_mod
        exact hp.ne_one hp_mod
      have hk_ne_zero : k ≠ 0 := by
        rintro rfl
        simp only [Nat.mod_zero] at hq_mod_k
        exact hq_prime.ne_one hq_mod_k
      have hdvd_k' : k' ∣ p - 1 := (Nat.modEq_iff_dvd' hp.pos).mp hp_mod.symm
      have hkt : k' * t = p - 1 := Nat.mul_div_cancel' hdvd_k'
      have ht_pos : 0 < t := by
        have hp1 : 0 < p - 1 := by
          have := hp.one_lt
          omega
        nlinarith
      have hq_cast : (((α_p ^ m) % p : ℕ) : ZMod p) = (α_p : ZMod p) ^ m := by
        rw [ZMod.natCast_mod]
        push_cast
        rfl
      have hα0 : (α_p : ZMod p) ≠ 0 := by
        intro h0
        rw [h0, orderOf_zero] at hα
        have := hp.one_lt
        omega
      let uα : (ZMod p)ˣ := Units.mk0 (α_p : ZMod p) hα0
      have huα_ord : orderOf uα = p - 1 := by
        rw [← orderOf_units, Units.val_mk0, hα]
      have hord_q_p : orderOf (((α_p ^ m) % p : ℕ) : ZMod p) = k' := by
        have hu_val : (((uα ^ m : (ZMod p)ˣ) : ZMod p)) = (((α_p ^ m) % p : ℕ) : ZMod p) := by
          rw [hq_cast, Units.val_pow_eq_pow_val, Units.val_mk0]
        rw [← hu_val, orderOf_units, orderOf_pow uα, huα_ord, Nat.gcd_comm, hgcd, ← hkt,
          Nat.mul_div_cancel _ ht_pos]
      have hp_ne_zero_q : (p : ZMod ((α_p ^ m) % p)) ≠ 0 :=
        zmod_natCast_ne_zero_of_prime_lt hp hq_prime hq_lt_p
      have hord_p_q : orderOf (p : ZMod ((α_p ^ m) % p)) = k := by
        refine (orderOf_zmod_eq_iff_pow_and_range hq_prime hp_ne_zero_q (by omega)).mpr
          ⟨hp_pow_k, ?_⟩
        intro d hd hdvd hpow_d
        rw [List.all_eq_true] at hall
        have hd_prop := hall d hd
        simp [hdvd, hpow_d] at hd_prop
      exact ⟨hq_lt_p, hp, hq_prime, hp_ne_q, hord_p_q, hord_q_p⟩
    · simp at hmem
  · rintro ⟨hq_lt_p, _, hq_prime, hp_ne_q, hord_p_q, hord_q_p⟩
    have hrec : HasOrderReciprocity p q k k' := ⟨hp, hq_prime, hp_ne_q, hord_p_q, hord_q_p⟩
    have hk_pos : 0 < k := hrec.pos_left
    have hk'_pos : 0 < k' := hrec.pos_right
    have hp_mod : p % k' = 1 % k' := hrec.modEq_one_left
    have hdvd_k' : k' ∣ p - 1 := hrec.dvd_sub_one_left
    set t := (p - 1) / k'
    have hkt : k' * t = p - 1 := Nat.mul_div_cancel' hdvd_k'
    have ht_pos : 0 < t := Nat.div_pos (Nat.le_of_dvd (by have := hp.one_lt; omega) hdvd_k') hk'_pos
    have hα0 : (α_p : ZMod p) ≠ 0 := by
      intro h0
      rw [h0, orderOf_zero] at hα
      have := hp.one_lt
      omega
    have hq0 : (q : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      exact hp_ne_q ((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hdvd)
    let uα : (ZMod p)ˣ := Units.mk0 (α_p : ZMod p) hα0
    let uq : (ZMod p)ˣ := Units.mk0 (q : ZMod p) hq0
    have huα_ord : orderOf uα = p - 1 := by
      rw [← orderOf_units, Units.val_mk0, hα]
    have huα_gen : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers uα := by
      intro u
      have hcard : Nat.card (Subgroup.zpowers uα) = Nat.card (ZMod p)ˣ := by
        rw [Nat.card_zpowers, huα_ord, Nat.card_eq_fintype_card, ZMod.card_units]
      have htop : Subgroup.zpowers uα = ⊤ :=
        Subgroup.eq_top_of_card_eq (Subgroup.zpowers uα) hcard
      rw [htop]
      exact Subgroup.mem_top u
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (huα_gen uq)
    let r : ℕ := (z % ((p - 1 : ℕ) : ℤ)).toNat
    have hp1_pos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by
      have := hp.one_lt
      omega
    have hr_lt : r < p - 1 := by
      have hmod_lt : z % ((p - 1 : ℕ) : ℤ) < ((p - 1 : ℕ) : ℤ) := Int.emod_lt_of_pos z hp1_pos
      have hmod_nonneg : 0 ≤ z % ((p - 1 : ℕ) : ℤ) := Int.emod_nonneg z hp1_pos.ne'
      omega
    have hzr : ((r : ℕ) : ℤ) = z % ((p - 1 : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg z hp1_pos.ne')
    have huα_pow_r : uα ^ r = uq := by
      have hperiod : uα ^ ((p - 1 : ℕ) : ℤ) = 1 := by
        rw [zpow_natCast, ← huα_ord, pow_orderOf_eq_one]
      have hpow_neg : (uα ^ ((p - 1 : ℕ) : ℤ)) ^ (-(z / ((p - 1 : ℕ) : ℤ))) = 1 := by
        rw [hperiod, one_zpow]
      calc
        uα ^ r = uα ^ ((r : ℕ) : ℤ) := (zpow_natCast uα r).symm
        _ = uα ^ (z % ((p - 1 : ℕ) : ℤ)) := by rw [hzr]
        _ = uα ^ (z - ((p - 1 : ℕ) : ℤ) * (z / ((p - 1 : ℕ) : ℤ))) := by
              rw [Int.emod_def]
        _ = uα ^ z * (uα ^ ((p - 1 : ℕ) : ℤ)) ^ (-(z / ((p - 1 : ℕ) : ℤ))) := by
              rw [sub_eq_add_neg, zpow_add, zpow_neg, zpow_mul, zpow_neg]
        _ = uq := by rw [hz, hpow_neg, mul_one]
    have hα_pow_r : (α_p : ZMod p) ^ r = (q : ZMod p) := by
      have hval := congr_arg Units.val huα_pow_r
      simpa [uα, uq] using hval
    have hgcd_r : Nat.gcd r (p - 1) = t := by
      have hord_r : (p - 1) / Nat.gcd r (p - 1) = k' := by
        calc
          (p - 1) / Nat.gcd r (p - 1) = orderOf uα / (orderOf uα).gcd r := by
                rw [huα_ord, Nat.gcd_comm]
          _ = orderOf (uα ^ r) := (orderOf_pow uα).symm
          _ = orderOf uq := by rw [huα_pow_r]
          _ = orderOf (q : ZMod p) := by rw [← orderOf_units, Units.val_mk0]
          _ = k' := hord_q_p
      have hdvd_gcd : Nat.gcd r (p - 1) ∣ p - 1 := Nat.gcd_dvd_right r (p - 1)
      have hmul_eq : Nat.gcd r (p - 1) * k' = p - 1 := by
        rw [← hord_r]
        exact Nat.mul_div_cancel' hdvd_gcd
      nlinarith
    have ht_dvd_r : t ∣ r := by
      rw [← hgcd_r]
      exact Nat.gcd_dvd_left r (p - 1)
    obtain ⟨s, hs_eq⟩ := ht_dvd_r
    have hs_mul_comm : s * t = t * s := mul_comm s t
    have hs_lt_k' : s < k' := by nlinarith
    have hs_pos : 1 ≤ s := by
      by_contra hs0
      have hs_eq0 : s = 0 := by omega
      rw [hs_eq, hs_eq0, mul_zero, pow_zero] at hα_pow_r
      have hq_mod1 : q % p = 1 % p := by
        rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff]
        simpa using hα_pow_r.symm
      rw [Nat.mod_eq_of_lt hq_lt_p, Nat.mod_eq_of_lt hp.one_lt] at hq_mod1
      exact hq_prime.ne_one hq_mod1
    have hq_eq_mod : (α_p ^ (s * t)) % p = q := by
      have hmod_eq : (α_p ^ (s * t)) % p = q % p := by
        rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff]
        push_cast
        rw [hs_mul_comm, ← hs_eq, hα_pow_r]
      rwa [Nat.mod_eq_of_lt hq_lt_p] at hmod_eq
    have hp_ne_zero_q : (p : ZMod q) ≠ 0 := zmod_natCast_ne_zero_of_prime_lt hp hq_prime hq_lt_p
    obtain ⟨hp_pow_k, hmin_k⟩ :=
      (orderOf_zmod_eq_iff_pow_and_range hq_prime hp_ne_zero_q hk_pos).mp hord_p_q
    have hgcd_cond : (s * ((p - 1) / k')).gcd (p - 1) = (p - 1) / k' := by
      change (s * t).gcd (p - 1) = t
      rw [hs_mul_comm, ← hs_eq, hgcd_r]
    dsimp only [t] at hq_eq_mod
    have hall_true :
        ((List.range' 1 (k - 1)).all fun d ↦
            !(decide (k % d = 0) && decide (p ^ d % q = 1 % q))) = true := by
      rw [List.all_eq_true]
      intro d hd
      have hnot := hmin_k d hd
      by_cases hdvd : k % d = 0
      · simp [hdvd, hnot hdvd]
      · simp [hdvd]
    have hq_mod_k : q % k = 1 % k := hrec.modEq_one_right
    unfold reciprocity
    simp only [hp_mod, ↓reduceIte, List.mem_filterMap]
    refine ⟨s, mem_range'_one_sub_one_iff.mpr ⟨hs_pos, hs_lt_k'⟩, ?_⟩
    simp only [hgcd_cond, hq_eq_mod, hq_mod_k, hq_prime, hp_pow_k, hall_true, and_self, ↓reduceIte]

/-- **Duplicate-freeness of Algorithm 1**: for every prime `p`, primitive root `α_p` modulo `p`,
and `k, k' : ℕ`, the output list `reciprocity p α_p k k'` contains no duplicate entries. -/
theorem reciprocity_nodup {p α_p k k' : ℕ} (hp : p.Prime)
    (hα : orderOf (α_p : ZMod p) = p - 1) :
    (reciprocity p α_p k k').Nodup := by
  have : Fact p.Prime := ⟨hp⟩
  unfold reciprocity
  split_ifs with hp_mod
  · let step : ℕ → Option ℕ := fun s ↦
      let m := s * ((p - 1) / k')
      if Nat.gcd m (p - 1) = (p - 1) / k' then
        let q := (α_p ^ m) % p
        if q % k = 1 % k ∧ q.Prime then
          if p ^ k % q = 1 % q ∧
              (List.range' 1 (k - 1)).all fun d ↦ !(k % d = 0 && p ^ d % q = 1 % q) then
            some q
          else none
        else none
      else none
    have h_eq :
        (List.range' 1 (k' - 1)).filterMap step =
          (List.range' 1 (k' - 1)).attach.filterMap (fun s ↦ step s.1) := by
      generalize List.range' 1 (k' - 1) = L
      induction L with
      | nil => rfl
      | cons a l ih =>
          simp only [List.attach_cons, List.filterMap_cons, List.filterMap_map, Function.comp_def]
          rw [← ih]
    change ((List.range' 1 (k' - 1)).filterMap step).Nodup
    rw [h_eq]
    refine (List.nodup_attach.mpr (List.nodup_range' (s := 1) (n := k' - 1))).filterMap ?_
    intro s₁ s₂ q h₁ h₂
    rw [Option.mem_def] at h₁ h₂
    have hs₁_range := mem_range'_one_sub_one_iff.mp s₁.2
    have hs₂_range := mem_range'_one_sub_one_iff.mp s₂.2
    dsimp only [step] at h₁ h₂
    split_ifs at h₁ with hgcd₁ hq₁ hpow₁
    injection h₁ with hq₁_eq
    split_ifs at h₂ with hgcd₂ hq₂ hpow₂
    injection h₂ with hq₂_eq
    set t := (p - 1) / k'
    have hdvd_k' : k' ∣ p - 1 := (Nat.modEq_iff_dvd' hp.pos).mp hp_mod.symm
    have hkt : k' * t = p - 1 := Nat.mul_div_cancel' hdvd_k'
    have ht_pos : 0 < t := by
      have hp1 : 0 < p - 1 := by
        have := hp.one_lt
        omega
      nlinarith
    have hs₁_mul_lt : s₁.1 * t < p - 1 := by nlinarith
    have hs₂_mul_lt : s₂.1 * t < p - 1 := by nlinarith
    have hα0 : (α_p : ZMod p) ≠ 0 := by
      intro h0
      rw [h0, orderOf_zero] at hα
      have := hp.one_lt
      omega
    let uα : (ZMod p)ˣ := Units.mk0 (α_p : ZMod p) hα0
    have huα_ord : orderOf uα = p - 1 := by
      rw [← orderOf_units, Units.val_mk0, hα]
    have hcast_eq : (α_p : ZMod p) ^ (s₁.1 * t) = (α_p : ZMod p) ^ (s₂.1 * t) := by
      have hc := congr_arg (Nat.cast (R := ZMod p)) (hq₁_eq.trans hq₂_eq.symm)
      simpa [ZMod.natCast_mod] using hc
    have hu_eq : uα ^ (s₁.1 * t) = uα ^ (s₂.1 * t) := Units.ext (by simpa [uα] using hcast_eq)
    have hmod_ord : s₁.1 * t ≡ s₂.1 * t [MOD p - 1] := by
      rw [← huα_ord]
      exact pow_eq_pow_iff_modEq.mp hu_eq
    have hrem : (s₁.1 * t) % (p - 1) = (s₂.1 * t) % (p - 1) := hmod_ord
    rw [Nat.mod_eq_of_lt hs₁_mul_lt, Nat.mod_eq_of_lt hs₂_mul_lt] at hrem
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_right ht_pos hrem)
  · exact List.nodup_nil

/-! ### 3. Soundness, Completeness, and `Nodup` for Algorithm 2 (`primepairs`) -/

private lemma zip_nodup_of_left {α β : Type*} {L₁ : List α} {L₂ : List β}
    (hL₁ : L₁.Nodup) : (L₁.zip L₂).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have hlen_le : (L₁.zip L₂).length ≤ L₁.length := by
    rw [List.length_zip]
    exact Nat.min_le_left _ _
  have hi : i.val < L₁.length := lt_of_lt_of_le i.isLt hlen_le
  have hj : j.val < L₁.length := lt_of_lt_of_le j.isLt hlen_le
  dsimp only at hij
  have h1 := congr_arg Prod.fst hij
  rw [List.getElem_zip, List.getElem_zip] at h1
  exact Fin.ext ((List.Nodup.getElem_inj_iff hL₁).mp h1)

/-- **Soundness and completeness of Algorithm 2** (Section 2.1): given a list `P` of primes and a
parallel list `A` of primitive roots modulo the corresponding primes in `P`, `primepairs P A k k'`
contains `(a, b)` if and only if `HasOrderReciprocity a b k k'` and the larger of `a` and `b`
belongs to `P` (with `a ∈ P` when `k = k'`). -/
theorem mem_primepairs_iff {P A : List ℕ} (hlen : P.length = A.length)
    (hP : ∀ i : Fin P.length, (P[i]).Prime)
    (hA : ∀ i : Fin P.length, orderOf ((A[i] : ℤ) : ZMod P[i]) = P[i] - 1)
    {a b k k' : ℕ} :
    (a, b) ∈ primepairs P A k k' ↔
      HasOrderReciprocity a b k k' ∧
        ((a ∈ P ∧ b < a) ∨ (k ≠ k' ∧ b ∈ P ∧ a < b)) := by
  have hzip_iff (p α_p : ℕ) : (p, α_p) ∈ P.zip A ↔
      ∃ i : Fin P.length, P[i] = p ∧ A[i] = α_p := by
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨n, hn, hget⟩
      have hnP : n < P.length := by
        rw [List.length_zip, ← hlen, min_self] at hn
        exact hn
      rw [List.getElem_zip] at hget
      exact ⟨⟨n, hnP⟩, congr_arg Prod.fst hget, congr_arg Prod.snd hget⟩
    · rintro ⟨i, rfl, rfl⟩
      refine ⟨i.val, ?_, ?_⟩
      · rw [List.length_zip, ← hlen, min_self]
        exact i.isLt
      · rw [List.getElem_zip]
        rfl
  unfold primepairs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨⟨p, α_p⟩, hmem_zip, hmem_pair⟩
    obtain ⟨i, rfl, rfl⟩ := (hzip_iff p α_p).mp hmem_zip
    have hp := hP i
    have hα : orderOf (A[i] : ZMod P[i]) = P[i] - 1 := by simpa using hA i
    rw [List.mem_append] at hmem_pair
    rcases hmem_pair with hfirst | hsecond
    · rw [List.mem_map] at hfirst
      obtain ⟨q, hq_mem, hpair⟩ := hfirst
      injection hpair with ha hb
      subst ha hb
      obtain ⟨hq_lt, hrec⟩ := (mem_reciprocity_iff hp hα).mp hq_mem
      exact ⟨hrec, Or.inl ⟨List.getElem_mem i.isLt, hq_lt⟩⟩
    · split_ifs at hsecond with hne
      · rw [List.mem_map] at hsecond
        obtain ⟨q', hq'_mem, hpair⟩ := hsecond
        injection hpair with ha hb
        subst ha hb
        obtain ⟨hq'_lt, hrec⟩ := (mem_reciprocity_iff hp hα).mp hq'_mem
        exact ⟨hrec.symm, Or.inr ⟨hne, List.getElem_mem i.isLt, hq'_lt⟩⟩
      · simp at hsecond
  · rintro ⟨hrec, ⟨haP, hba⟩ | ⟨hkk', hbP, hab⟩⟩
    · rw [List.mem_iff_getElem] at haP
      obtain ⟨n, hn, rfl⟩ := haP
      let i : Fin P.length := ⟨n, hn⟩
      refine ⟨(P[i], A[i]), (hzip_iff P[i] A[i]).mpr ⟨i, rfl, rfl⟩,
        List.mem_append.mpr (Or.inl ?_)⟩
      rw [List.mem_map]
      refine ⟨b, (mem_reciprocity_iff (hP i) (by simpa using hA i)).mpr ⟨hba, hrec⟩, rfl⟩
    · rw [List.mem_iff_getElem] at hbP
      obtain ⟨n, hn, rfl⟩ := hbP
      let i : Fin P.length := ⟨n, hn⟩
      refine ⟨(P[i], A[i]), (hzip_iff P[i] A[i]).mpr ⟨i, rfl, rfl⟩,
        List.mem_append.mpr (Or.inr ?_)⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hkk' h, List.mem_map]
      refine ⟨a, (mem_reciprocity_iff (hP i) (by simpa using hA i)).mpr ⟨hab, hrec.symm⟩, rfl⟩

/-- **Duplicate-freeness of Algorithm 2**: if `P` has no duplicate primes and `A` supplies a
primitive root modulo each entry of `P`, then `primepairs P A k k'` contains no duplicates. -/
theorem primepairs_nodup {P A : List ℕ} (hlen : P.length = A.length) (hP_nodup : P.Nodup)
    (hP : ∀ i : Fin P.length, (P[i]).Prime)
    (hA : ∀ i : Fin P.length, orderOf ((A[i] : ℤ) : ZMod P[i]) = P[i] - 1)
    (k k' : ℕ) :
    (primepairs P A k k').Nodup := by
  have hzip_iff (p α_p : ℕ) : (p, α_p) ∈ P.zip A ↔
      ∃ i : Fin P.length, P[i] = p ∧ A[i] = α_p := by
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨n, hn, hget⟩
      have hnP : n < P.length := by
        rw [List.length_zip, ← hlen, min_self] at hn
        exact hn
      rw [List.getElem_zip] at hget
      exact ⟨⟨n, hnP⟩, congr_arg Prod.fst hget, congr_arg Prod.snd hget⟩
    · rintro ⟨i, rfl, rfl⟩
      refine ⟨i.val, ?_, ?_⟩
      · rw [List.length_zip, ← hlen, min_self]
        exact i.isLt
      · rw [List.getElem_zip]
        rfl
  unfold primepairs
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, α_p⟩ hmem_zip
    obtain ⟨i, rfl, rfl⟩ := (hzip_iff p α_p).mp hmem_zip
    have hp := hP i
    have hα : orderOf (A[i] : ZMod P[i]) = P[i] - 1 := by simpa using hA i
    rw [List.nodup_append]
    refine ⟨(reciprocity_nodup hp hα).map fun _ _ h ↦ (Prod.mk.inj h).2, ?_, ?_⟩
    · split_ifs with hne
      · exact (reciprocity_nodup hp hα).map fun _ _ h ↦ (Prod.mk.inj h).1
      · exact List.nodup_nil
    · intro x hx y hy hxy
      subst hxy
      rw [List.mem_map] at hx
      obtain ⟨q, hq_mem, rfl⟩ := hx
      have hq_lt : q < P[i] := ((mem_reciprocity_iff hp hα).mp hq_mem).1
      split_ifs at hy with hne
      · rw [List.mem_map] at hy
        obtain ⟨q', hq'_mem, hpair⟩ := hy
        have h1 := congr_arg Prod.fst hpair
        have h2 := congr_arg Prod.snd hpair
        dsimp only at h1 h2
        omega
      · simp at hy
  · rw [List.pairwise_iff_getElem]
    intro i j hi_zip hj_zip hlt x hx₁ hx₂
    have hiP : i < P.length := by
      rw [List.length_zip, ← hlen, min_self] at hi_zip
      exact hi_zip
    have hjP : j < P.length := by
      rw [List.length_zip, ← hlen, min_self] at hj_zip
      exact hj_zip
    rw [List.getElem_zip] at hx₁ hx₂
    have hmax (idx : Fin P.length)
        (hz : x ∈ (reciprocity P[idx] A[idx] k k').map (fun q ↦ (P[idx], q)) ++
          if k ≠ k' then (reciprocity P[idx] A[idx] k' k).map (fun q' ↦ (q', P[idx])) else []) :
        max x.1 x.2 = P[idx] := by
      have hp_idx := hP idx
      have hα_idx : orderOf (A[idx] : ZMod P[idx]) = P[idx] - 1 := by simpa using hA idx
      rw [List.mem_append] at hz
      rcases hz with h1 | h2
      · rw [List.mem_map] at h1
        obtain ⟨q, hq_mem, rfl⟩ := h1
        have hlt_q := ((mem_reciprocity_iff hp_idx hα_idx).mp hq_mem).1
        exact max_eq_left hlt_q.le
      · split_ifs at h2 with hne'
        · rw [List.mem_map] at h2
          obtain ⟨q', hq'_mem, rfl⟩ := h2
          have hlt_q' := ((mem_reciprocity_iff hp_idx hα_idx).mp hq'_mem).1
          exact max_eq_right hlt_q'.le
        · simp at h2
    have hm₁ := hmax ⟨i, hiP⟩ hx₁
    have hm₂ := hmax ⟨j, hjP⟩ hx₂
    have hP_eq : P[i] = P[j] := hm₁.symm.trans hm₂
    have hij_eq : i = j := (List.Nodup.getElem_inj_iff hP_nodup).mp hP_eq
    omega

/-! ### 4. Executable Verification on Small Primes -/

/-- `reciprocity 5 2 2 4` finds `q = 3 < 5` with `(2, 4)`-order reciprocity with `p = 5`
(`ord_3(5) = 2` and `ord_5(3) = 4`). -/
theorem reciprocity_five_two_two_four : reciprocity 5 2 2 4 = [3] := by
  decide

/-- `primepairs [5, 7] [2, 3] 2 4` returns `[(5, 3)]`, while `primepairs [5, 7] [2, 3] 4 2`
returns `[(3, 5)]`. -/
theorem primepairs_five_seven_examples :
    primepairs [5, 7] [2, 3] 2 4 = [(5, 3)] ∧
    primepairs [5, 7] [2, 3] 4 2 = [(3, 5)] := by
  decide

end Papers.arxiv_2608_03268
