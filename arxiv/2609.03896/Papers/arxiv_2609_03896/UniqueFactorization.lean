
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. M. Emmerich, "The Prime
   Clockwork: A Dynamic Representation of Modular and Multiplicative Arithmetic",
   arXiv:2609.03896, https://arxiv.org/abs/2609.03896v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.LCM
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2609_03896.GrandCycle

/-!
# Unique Factorization and Elementary Arithmetic from Prime Clocks

This module formalizes Subsections 3.2 and 3.3 (`sec:factorized-generation`, `sec:clock-fta`,
`sec:elementary`, and `rem:global-reconstruction`) of Michael T. M. Emmerich, *The Prime
Clockwork: A Dynamic Representation of Modular and Multiplicative Arithmetic*
(`arXiv:2609.03896v1`).

## Main declarations

- `valuationReadout_mul`, `valuationVector_mul`: primewise additivity `V_p(a * b) = V_p(a) + V_p(b)`
  proved from the prime-clock zero-product lemma (`lem:valuation-additive`,
  `eq:valuation-additive`).
- `valuationVector_injective`: non-repetition of valuation rows `V(n) = V(m) → n = m` proved by
  minimal counterexample descent through minutes addresses (`prop:valuation-nonrepetition`,
  `eq:valuation-injective`).
- `synthesizeNat`, `valuationVector_synthesizeNat`, `synthesizeNat_valuationVector`: the
  synthesis map `F(v) = ∏_p p^{v_p}` inverting `V` (`eq:valuation-synthesis`,
  `eq:valuation-clock-tower`).
- `clock_fundamental_theorem_of_arithmetic`, `posNatEquivValuationVector`: fundamental theorem
  of arithmetic and the bijection `{n : ℕ // 0 < n} ≃ (Nat.Primes →₀ ℕ)` (`prop:clock-fta`).
- `dvd_iff_valuationVector_le`, `valuationVector_gcd`, `valuationVector_lcm`: divisibility as
  weak componentwise order and `gcd`/`lcm` as componentwise `min`/`max` (`eq:divisibility`,
  `eq:gcdmin`, `eq:lcmmax`).
- `isPower_iff_dvd_valuationVector`, `maxPowerExponent_spec`, `irrational_sqrt_two_clock`:
  perfect-power sublattices and irrationality of `√2` (`eq:kthpower`).
- `totient_eq_grandCycle_ratio`: Euler's totient as a grand-cycle survival observable
  (`eq:totient`).
- `bezout_from_clockwork`: Bézout's identity via valuation content removal and inverse motion on
  the residue clock (`eq:bezout`).
- `reconstructHandsFromValuation`, `secondsCounterZMod_add`: global reconstruction of hidden
  clock hands and additive evolution of seconds (`rem:global-reconstruction`).

## Source correspondence

- Lemma `lem:valuation-additive` (`prime_clockwork_arxiv_v33__4_.tex:511-519`).
- Proposition `prop:valuation-nonrepetition` (`prime_clockwork_arxiv_v33__4_.tex:536-544`).
- Theorem `prop:clock-fta` (`prime_clockwork_arxiv_v33__4_.tex:566-569`).
- Equations `(15)`–`(27)`: `eq:valuation-depth`, `eq:valuation-additive`, `eq:valuation-injective`,
  `eq:valuation-synthesis`, `eq:valuation-clock-tower`, `eq:divisibility`, `eq:gcdmin`,
  `eq:lcmmax`, `eq:kthpower`, `eq:totient`, `eq:bezout`.
- Remark `rem:global-reconstruction` (`prime_clockwork_arxiv_v33__4_.tex:772-787`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_03896

/-- Helper: every positive integer `n` decomposes as `n = p ^ V_p(n) * n₀` where `n₀ > 0` does not
make the `p`-clock ring (`¬ clockRings p n₀`). -/
private theorem decompose_valuationReadout {p : ℕ} (hp : p.Prime) :
    ∀ {n : ℕ}, 0 < n → ∃ n₀ : ℕ, 0 < n₀ ∧ ¬ clockRings p n₀ ∧
      n = p ^ valuationReadout p n * n₀ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hp2 : 2 ≤ p := hp.two_le
    by_cases hr : clockRings p n
    · have hn1 : 1 < n := by
        by_contra hle
        have hn_eq : n = 1 := by omega
        subst hn_eq
        rw [clockRings_iff_dvd hp2] at hr
        exact hp.not_dvd_one hr
      have hm := minutesCounter_pos_and_lt hp2 hn1 hr
      have hdiv : n = p * minutesCounter p n := by
        have := clock_division_identity hp2 n
        rw [clockRings_iff] at hr
        omega
      obtain ⟨n₀, hn₀_pos, hn₀_ring, hm_eq⟩ :=
        ih (minutesCounter p n) hm.2 (Nat.succ_le_iff.mp hm.1)
      refine ⟨n₀, hn₀_pos, hn₀_ring, ?_⟩
      rw [valuationReadout_of_rings hp2 hn1 ((clockRings_iff p n).mp hr), pow_add, pow_one]
      calc
        n = p * (p ^ valuationReadout p (minutesCounter p n) * n₀) := by
            conv_lhs => rw [hdiv, hm_eq]
        _ = p * p ^ valuationReadout p (minutesCounter p n) * n₀ := by ring
    · refine ⟨n, hn, hr, ?_⟩
      rw [valuationReadout_of_not_rings ((mt (clockRings_iff p n).mpr) hr), pow_zero, one_mul]

/-- Helper: if `m > 0` does not make the prime `p`-clock ring, then `V_p(p^k * m) = k`. -/
private theorem valuationReadout_pow_mul {p : ℕ} (hp : p.Prime) (k : ℕ) {m : ℕ}
    (hm : 0 < m) (hnm : ¬ clockRings p m) :
    valuationReadout p (p ^ k * m) = k := by
  have hp2 : 2 ≤ p := hp.two_le
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    exact valuationReadout_of_not_rings ((mt (clockRings_iff p m).mpr) hnm)
  | succ k ih =>
    have hmul : p ^ (k + 1) * m = p * (p ^ k * m) := by ring
    have hring : clockRings p (p ^ (k + 1) * m) := by
      rw [clockRings_iff_dvd hp2, hmul]
      exact dvd_mul_right p _
    have hgt1 : 1 < p ^ (k + 1) * m := by
      have hp_pow : 2 ≤ p ^ (k + 1) :=
        le_trans hp2 (le_self_pow₀ (by omega : 1 ≤ p) (Nat.succ_ne_zero k))
      nlinarith
    have hmin : minutesCounter p (p ^ (k + 1) * m) = p ^ k * m := by
      rw [minutesCounter_eq_div hp2, hmul, Nat.mul_div_right _ hp.pos]
    rw [valuationReadout_of_rings hp2 hgt1 ((clockRings_iff p _).mp hring), hmin, ih]
    ring

/-- Lemma (`lem:valuation-additive`): for every prime `p` and positive integers `a, b`,
`V_p(a * b) = V_p(a) + V_p(b)` (`eq:valuation-additive`), proved directly from
`clock_zero_product`. -/
theorem valuationReadout_mul {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) :
    valuationReadout p (a * b) = valuationReadout p a + valuationReadout p b := by
  obtain ⟨a₀, ha₀_pos, ha₀_ring, ha_eq⟩ := decompose_valuationReadout hp ha
  obtain ⟨b₀, hb₀_pos, hb₀_ring, hb_eq⟩ := decompose_valuationReadout hp hb
  have hab_ring : ¬ clockRings p (a₀ * b₀) := by
    intro hring
    rcases clock_zero_product hp hring with h1 | h2
    · exact ha₀_ring h1
    · exact hb₀_ring h2
  have hab_eq : a * b = p ^ (valuationReadout p a + valuationReadout p b) * (a₀ * b₀) := by
    calc
      a * b = (p ^ valuationReadout p a * a₀) * (p ^ valuationReadout p b * b₀) := by
        rw [← ha_eq, ← hb_eq]
      _ = p ^ (valuationReadout p a + valuationReadout p b) * (a₀ * b₀) := by
        rw [pow_add]
        ring
  rw [hab_eq]
  exact valuationReadout_pow_mul hp _ (Nat.mul_pos ha₀_pos hb₀_pos) hab_ring

/-- Coordinatewise additivity `V(a * b) = V(a) + V(b)` for positive integers `a, b`
(`lem:valuation-additive`). -/
theorem valuationVector_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    valuationVector (a * b) = valuationVector a + valuationVector b := by
  ext p
  simp only [Finsupp.add_apply, valuationVector_apply_eq_readout (Nat.mul_pos ha hb),
    valuationVector_apply_eq_readout ha, valuationVector_apply_eq_readout hb]
  exact valuationReadout_mul p.2 ha hb

/-- Valuation vector of a prime `p : Nat.Primes` is the standard basis vector `e_p`. -/
@[simp]
theorem valuationVector_prime (p : Nat.Primes) :
    valuationVector p.1 = Finsupp.single p 1 := by
  ext q
  simp only [valuationVector_apply, p.2.factorization, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 (Subtype.ext h1))
  · exact False.elim (h1 (congrArg Subtype.val h2))
  · rfl

/-- Helper: every integer `n > 1` has a prime `p` with `V_p(n) > 0`. -/
private theorem exists_prime_valuationReadout_pos {n : ℕ} (hn : 1 < n) :
    ∃ p : Nat.Primes, 0 < valuationVector n p := by
  by_cases hprime : n.Prime
  · let pn : Nat.Primes := ⟨n, hprime⟩
    refine ⟨pn, ?_⟩
    rw [valuationVector_prime pn]
    simp
  · obtain ⟨p, hp, _, hdvd⟩ := smaller_prime_factor hn hprime
    let pp : Nat.Primes := ⟨p, hp⟩
    refine ⟨pp, ?_⟩
    rw [valuationVector_apply_eq_readout (by omega)]
    have hr : secondsCounter p n = 0 := (clockRings_iff_dvd hp.two_le n).mpr hdvd
    change 0 < valuationReadout p n
    rw [valuationReadout_of_rings hp.two_le hn hr]
    omega

/-- Proposition (`prop:valuation-nonrepetition`): for positive integers `n` and `m`,
`V(n) = V(m) → n = m` (`eq:valuation-injective`), proved by minimal counterexample descent
through minutes addresses. -/
theorem valuationVector_injective :
    ∀ {m n : ℕ}, 0 < n → 0 < m → valuationVector n = valuationVector m → n = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro n hn hm hv
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm1
    · by_contra hn1
      obtain ⟨p, hp_pos⟩ := exists_prime_valuationReadout_pos (by omega : 1 < n)
      rw [hv, valuationVector_one, Finsupp.coe_zero, Pi.zero_apply] at hp_pos
      omega
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn1
      · obtain ⟨p, hp_pos⟩ := exists_prime_valuationReadout_pos hm1
        rw [← hv, valuationVector_one, Finsupp.coe_zero, Pi.zero_apply] at hp_pos
        omega
      · obtain ⟨p, hp_pos⟩ := exists_prime_valuationReadout_pos hm1
        have hp_n_pos : 0 < valuationVector n p := by rw [hv]; exact hp_pos
        rw [valuationVector_apply_eq_readout hn] at hp_n_pos
        rw [valuationVector_apply_eq_readout hm] at hp_pos
        have hr_n : clockRings p.1 n := by
          by_contra hnr
          rw [valuationReadout_of_not_rings ((mt (clockRings_iff p.1 n).mpr) hnr)] at hp_n_pos
          omega
        have hr_m : clockRings p.1 m := by
          by_contra hmr
          rw [valuationReadout_of_not_rings ((mt (clockRings_iff p.1 m).mpr) hmr)] at hp_pos
          omega
        have ha_bounds := minutesCounter_pos_and_lt p.2.two_le hn1 hr_n
        have hb_bounds := minutesCounter_pos_and_lt p.2.two_le hm1 hr_m
        have hn_eq : n = p.1 * minutesCounter p.1 n := by
          have := clock_division_identity p.2.two_le n
          rw [clockRings_iff] at hr_n
          omega
        have hm_eq : m = p.1 * minutesCounter p.1 m := by
          have := clock_division_identity p.2.two_le m
          rw [clockRings_iff] at hr_m
          omega
        have hv_step : valuationVector p.1 + valuationVector (minutesCounter p.1 n) =
            valuationVector p.1 + valuationVector (minutesCounter p.1 m) := by
          rw [← valuationVector_mul p.2.pos (Nat.succ_le_iff.mp ha_bounds.1),
            ← valuationVector_mul p.2.pos (Nat.succ_le_iff.mp hb_bounds.1), ← hn_eq, ← hm_eq, hv]
        have hv_sub : valuationVector (minutesCounter p.1 n) =
            valuationVector (minutesCounter p.1 m) :=
          add_left_cancel hv_step
        have hab_eq : minutesCounter p.1 n = minutesCounter p.1 m :=
          ih (minutesCounter p.1 m) hb_bounds.2 (Nat.succ_le_iff.mp ha_bounds.1)
            (Nat.succ_le_iff.mp hb_bounds.1) hv_sub
        rw [hn_eq, hm_eq, hab_eq]

/-- The synthesis map `F(v) = ∏_p p^{v_p}` reconstructing a positive integer from a finite-support
nonnegative prime-exponent vector (`eq:valuation-synthesis`). -/
noncomputable def synthesizeNat (v : Nat.Primes →₀ ℕ) : ℕ :=
  v.prod (fun p e ↦ p.1 ^ e)

theorem synthesizeNat_def (v : Nat.Primes →₀ ℕ) :
    synthesizeNat v = v.prod (fun p e ↦ p.1 ^ e) :=
  rfl

@[simp]
theorem synthesizeNat_zero : synthesizeNat 0 = 1 := by
  simp [synthesizeNat]

@[simp]
theorem synthesizeNat_single (p : Nat.Primes) (e : ℕ) :
    synthesizeNat (Finsupp.single p e) = (p : ℕ) ^ e := by
  rw [synthesizeNat_def]
  exact Finsupp.prod_single_index (pow_zero (p : ℕ))

/-- `synthesizeNat v` is always strictly positive. -/
theorem synthesizeNat_pos (v : Nat.Primes →₀ ℕ) : 0 < synthesizeNat v := by
  rw [synthesizeNat_def, Finsupp.prod]
  exact Finset.prod_pos (fun p _ ↦ pow_pos p.2.pos _)

/-- `synthesizeNat` is multiplicative: `F(u + v) = F(u) * F(v)`. -/
theorem synthesizeNat_add (u v : Nat.Primes →₀ ℕ) :
    synthesizeNat (u + v) = synthesizeNat u * synthesizeNat v := by
  rw [synthesizeNat_def, synthesizeNat_def, synthesizeNat_def]
  exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

/-- Valuation vector of a prime power `p^e`. -/
theorem valuationVector_prime_pow (p : Nat.Primes) (e : ℕ) :
    valuationVector (p.1 ^ e) = Finsupp.single p e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, valuationVector_mul (pow_pos p.2.pos e) p.2.pos, ih, valuationVector_prime,
      ← Finsupp.single_add]

/-- Equation `(18)` (`eq:valuation-synthesis`): `V(F(v)) = v` for every finite-support
nonnegative valuation vector `v`. -/
@[simp]
theorem valuationVector_synthesizeNat (v : Nat.Primes →₀ ℕ) :
    valuationVector (synthesizeNat v) = v := by
  induction v using Finsupp.induction with
  | zero => simp
  | single_add p e w hp _ ih =>
    rw [synthesizeNat_add, valuationVector_mul (synthesizeNat_pos _) (synthesizeNat_pos w),
      synthesizeNat_single, valuationVector_prime_pow, ih]

/-- Equation `(20)` (`eq:valuation-clock-tower`): `F(V(n)) = n` for every positive integer `n`. -/
@[simp]
theorem synthesizeNat_valuationVector {n : ℕ} (hn : 0 < n) :
    synthesizeNat (valuationVector n) = n :=
  valuationVector_injective (synthesizeNat_pos _) hn
    (valuationVector_synthesizeNat (valuationVector n))

/-- The bijection `{n : ℕ // 0 < n} ≃ (Nat.Primes →₀ ℕ)` between positive integers and
finite-support nonnegative prime-exponent vectors (L605-608). -/
noncomputable def posNatEquivValuationVector : {n : ℕ // 0 < n} ≃ (Nat.Primes →₀ ℕ) where
  toFun n := valuationVector n.1
  invFun v := ⟨synthesizeNat v, synthesizeNat_pos v⟩
  left_inv n := Subtype.ext (synthesizeNat_valuationVector n.2)
  right_inv v := valuationVector_synthesizeNat v

@[simp]
theorem posNatEquivValuationVector_apply (n : {n : ℕ // 0 < n}) :
    posNatEquivValuationVector n = valuationVector n.1 :=
  rfl

@[simp]
theorem posNatEquivValuationVector_symm_apply (v : Nat.Primes →₀ ℕ) :
    (posNatEquivValuationVector.symm v).1 = synthesizeNat v :=
  rfl

/-- Helper: for any list `l` of primes, `(valuationVector l.prod) ⟨p, hp⟩ = l.count p`. -/
private theorem valuationVector_list_prod_apply :
    ∀ (l : List ℕ), (∀ q ∈ l, q.Prime) → ∀ (p : Nat.Primes),
      valuationVector l.prod p = l.count p.1
  | [], _, p => by simp
  | q :: qs, hl, p => by
    have hq : q.Prime := hl q (List.mem_cons_self ..)
    have hqs : ∀ r ∈ qs, r.Prime := fun r hr ↦ hl r (List.mem_cons_of_mem q hr)
    have hprod_pos : 0 < qs.prod := List.prod_pos (fun r hr ↦ (hqs r hr).pos)
    rw [List.prod_cons, valuationVector_mul hq.pos hprod_pos, Finsupp.add_apply,
      valuationVector_list_prod_apply qs hqs p, List.count_cons]
    let pq : Nat.Primes := ⟨q, hq⟩
    have hsingle : valuationVector q p = Finsupp.single pq 1 p := by
      rw [valuationVector_prime pq]
    rw [hsingle, Finsupp.single_apply]
    simp only [beq_iff_eq]
    split_ifs with h1 h2 h2
    · simp [add_comm]
    · have : q = (p : ℕ) := congrArg Subtype.val h1
      exact False.elim (h2 this)
    · exact False.elim (h1 (Subtype.ext h2))
    · simp

/-- Theorem (`prop:clock-fta`): every integer `n > 1` is a product of primes, and that product
is unique up to the order of its factors. -/
theorem clock_fundamental_theorem_of_arithmetic {n : ℕ} (hn : 1 < n) :
    (∃ l : List ℕ, (∀ p ∈ l, p.Prime) ∧ l.prod = n) ∧
      ∀ l₁ l₂ : List ℕ, (∀ p ∈ l₁, p.Prime) → l₁.prod = n →
        (∀ p ∈ l₂, p.Prime) → l₂.prod = n → l₁.Perm l₂ := by
  refine ⟨⟨n.primeFactorsList, fun p hp ↦ Nat.prime_of_mem_primeFactorsList hp,
    Nat.prod_primeFactorsList (by omega)⟩, ?_⟩
  intro l₁ l₂ hl₁ hp₁ hl₂ hp₂
  rw [List.perm_iff_count]
  intro q
  by_cases hq : q.Prime
  · let pq : Nat.Primes := ⟨q, hq⟩
    have h1 := valuationVector_list_prod_apply l₁ hl₁ pq
    have h2 := valuationVector_list_prod_apply l₂ hl₂ pq
    rw [hp₁] at h1
    rw [hp₂] at h2
    exact h1.symm.trans h2
  · have hc1 : l₁.count q = 0 := List.count_eq_zero.mpr (fun hmem ↦ hq (hl₁ q hmem))
    have hc2 : l₂.count q = 0 := List.count_eq_zero.mpr (fun hmem ↦ hq (hl₂ q hmem))
    rw [hc1, hc2]

/-- Divisibility as weak componentwise order on valuation vectors (`eq:divisibility`):
for `a, b > 0`, `a ∣ b ↔ V(a) ≤ V(b)`. -/
theorem dvd_iff_valuationVector_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a ∣ b ↔ valuationVector a ≤ valuationVector b := by
  rw [← Nat.factorization_le_iff_dvd ha.ne' hb.ne']
  constructor
  · intro h p
    exact h p.1
  · intro h p
    by_cases hp : p.Prime
    · exact h ⟨p, hp⟩
    · simp [Nat.factorization_eq_zero_of_not_prime a hp]

/-- Coordinatewise minimum formula for `gcd` (`eq:gcdmin`):
`V(gcd(a, b)) = V(a) ⊓ V(b)` for `a, b > 0`. -/
theorem valuationVector_gcd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    valuationVector (Nat.gcd a b) = valuationVector a ⊓ valuationVector b := by
  ext p
  simp [Nat.factorization_gcd ha.ne' hb.ne']

/-- Coordinatewise maximum formula for `lcm` (`eq:lcmmax`):
`V(lcm(a, b)) = V(a) ⊔ V(b)` for `a, b > 0`. -/
theorem valuationVector_lcm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    valuationVector (Nat.lcm a b) = valuationVector a ⊔ valuationVector b := by
  ext p
  simp [Nat.factorization_lcm ha.ne' hb.ne']

/-- Identity `gcd(a, b) * lcm(a, b) = a * b` from `min(r, s) + max(r, s) = r + s` (L635-638). -/
theorem gcd_mul_lcm_clock {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Nat.gcd a b * Nat.lcm a b = a * b := by
  have hgcd_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hlcm_pos : 0 < Nat.lcm a b := Nat.lcm_pos ha hb
  apply valuationVector_injective (Nat.mul_pos hgcd_pos hlcm_pos) (Nat.mul_pos ha hb)
  rw [valuationVector_mul hgcd_pos hlcm_pos, valuationVector_mul ha hb,
    valuationVector_gcd ha hb, valuationVector_lcm ha hb]
  ext p
  simp [min_add_max]

/-- Helper: valuation vector of a power `m ^ j` for `0 < m`. -/
private theorem valuationVector_pow {m : ℕ} (hm : 0 < m) (j : ℕ) :
    valuationVector (m ^ j) = j • valuationVector m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, valuationVector_mul (pow_pos hm j) hm, ih, add_smul, one_smul]

/-- Perfect powers (`eq:kthpower`): for `n > 0`, `n` is a `k`-th power if and only if `k ∣ V_p(n)`
for every prime `p`. -/
theorem isPower_iff_dvd_valuationVector {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (∃ m : ℕ, m ^ k = n) ↔ ∀ p : Nat.Primes, k ∣ valuationVector n p := by
  constructor
  · rintro ⟨m, rfl⟩ p
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hm : 0 < m := by
        by_contra h0
        simp only [not_lt, Nat.le_zero] at h0
        subst h0
        rw [zero_pow hk.ne'] at hn
        omega
      rw [valuationVector_pow hm k, Finsupp.smul_apply, smul_eq_mul]
      exact dvd_mul_right k _
  · intro hdvd
    let w : Nat.Primes →₀ ℕ := (valuationVector n).mapRange (· / k) (Nat.zero_div k)
    refine ⟨synthesizeNat w, ?_⟩
    apply valuationVector_injective (pow_pos (synthesizeNat_pos w) k) hn
    ext p
    rw [valuationVector_pow (synthesizeNat_pos w) k, valuationVector_synthesizeNat]
    simp only [Finsupp.smul_apply, smul_eq_mul, w, Finsupp.mapRange_apply]
    exact Nat.mul_div_cancel' (hdvd p)

/-- Largest perfect-power exponent `gcd {e_p : e_p ≠ 0}` of a positive integer `n` (L674-676). -/
noncomputable def maxPowerExponent (n : ℕ) : ℕ :=
  (valuationVector n).support.gcd (valuationVector n)

/-- For `n > 1`, `maxPowerExponent n` is positive, `n` is a `(maxPowerExponent n)`-th power,
and `n` is a `k`-th power if and only if `k ∣ maxPowerExponent n`. -/
theorem maxPowerExponent_spec {n : ℕ} (hn : 1 < n) :
    0 < maxPowerExponent n ∧
      (∃ m : ℕ, m ^ maxPowerExponent n = n) ∧
      ∀ k : ℕ, (∃ m : ℕ, m ^ k = n) ↔ k ∣ maxPowerExponent n := by
  obtain ⟨p₀, hp₀⟩ := exists_prime_valuationReadout_pos hn
  have hmem₀ : p₀ ∈ (valuationVector n).support := Finsupp.mem_support_iff.mpr hp₀.ne'
  have hpos : 0 < maxPowerExponent n := by
    by_contra h0
    simp only [not_lt, Nat.le_zero] at h0
    have hdvd0 : maxPowerExponent n ∣ valuationVector n p₀ := Finset.gcd_dvd hmem₀
    rw [h0, zero_dvd_iff] at hdvd0
    omega
  refine ⟨hpos, ?_, ?_⟩
  · rw [isPower_iff_dvd_valuationVector (by omega)]
    intro p
    by_cases hp : p ∈ (valuationVector n).support
    · exact Finset.gcd_dvd hp
    · rw [Finsupp.notMem_support_iff.mp hp]
      exact dvd_zero _
  · intro k
    rw [isPower_iff_dvd_valuationVector (by omega)]
    constructor
    · intro h
      exact Finset.dvd_gcd (fun p _ ↦ h p)
    · intro hk p
      exact dvd_trans hk (by
        by_cases hp : p ∈ (valuationVector n).support
        · exact Finset.gcd_dvd hp
        · rw [Finsupp.notMem_support_iff.mp hp]; exact dvd_zero _)

/-- Irrationality of `√2` via the one-coordinate `2`-adic parity obstruction
`2 * V_2(a) = 1 + 2 * V_2(b)` (L678-683). -/
theorem irrational_sqrt_two_clock : Irrational (Real.sqrt 2) := by
  rintro ⟨q, hq⟩
  have hsq : (q : ℝ) ^ 2 = 2 := by
    rw [hq]
    exact Real.sq_sqrt (by norm_num)
  have hq_sq : q ^ 2 = 2 := by exact_mod_cast hsq
  have hnat_eq : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h1 : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
      calc
        (q.num : ℚ) ^ 2 = ((q.num : ℚ) / (q.den : ℚ)) ^ 2 * (q.den : ℚ) ^ 2 := by
          field_simp [hden_ne]
        _ = q ^ 2 * (q.den : ℚ) ^ 2 := by rw [Rat.num_div_den]
        _ = 2 * (q.den : ℚ) ^ 2 := by rw [hq_sq]
    have hint : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast h1
    have habs : (q.num ^ 2).natAbs = (2 * (q.den : ℤ) ^ 2).natAbs := congrArg Int.natAbs hint
    simpa [Int.natAbs_pow, Int.natAbs_mul] using habs
  have hb_pos : 0 < q.den := q.den_pos
  have ha_pos : 0 < q.num.natAbs := by
    by_contra ha0
    simp only [not_lt, Nat.le_zero] at ha0
    rw [ha0] at hnat_eq
    nlinarith
  have hv := congrArg (valuationReadout 2) hnat_eq
  rw [sq, sq, valuationReadout_mul Nat.prime_two ha_pos ha_pos,
    valuationReadout_mul Nat.prime_two (by decide) (Nat.mul_pos hb_pos hb_pos),
    valuationReadout_mul Nat.prime_two hb_pos hb_pos] at hv
  have hv2 : valuationReadout 2 2 = 1 := by
    rw [valuationReadout_eq_factorization Nat.prime_two (by decide),
      Nat.prime_two.factorization_self]
  rw [hv2] at hv
  omega

/-- Euler's totient as a grand-cycle survival observable (`eq:totient`): for `n > 0`,
`φ(n) = (n / P) * ∏_{p ∈ n.primeFactors} (p - 1)` where `P = ∏_{p ∈ n.primeFactors} p`,
and `(φ(n) : ℚ) = n * ∏_{p ∈ n.primeFactors} (1 - 1 / p)`. -/
theorem totient_eq_grandCycle_ratio {n : ℕ} (hn : 0 < n) :
    Nat.totient n =
      (n / ∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors, (p - 1) ∧
    (Nat.totient n : ℚ) =
      (n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) := by
  let P : ℕ := ∏ p ∈ n.primeFactors, p
  have hP_pos : 0 < P := Finset.prod_pos (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos)
  have hP_ne : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hP_pos.ne'
  have hP_dvd : P ∣ n := Nat.prod_primeFactors_dvd n
  have htot_rat : (Nat.totient n : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors n
  have htot_nat : Nat.totient n = (n / P) * ∏ p ∈ n.primeFactors, (p - 1) := by
    have hprod_eq : (P : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) =
        ((∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℚ) := by
      simp only [P, Nat.cast_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun p hp ↦ ?_)
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
      rw [Nat.cast_sub hp_prime.one_lt.le, Nat.cast_one]
      field_simp [hp_ne]
    have hq : ((Nat.totient n : ℕ) : ℚ) =
        (((n / P) * ∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℚ) := by
      rw [htot_rat, Nat.cast_mul, Nat.cast_div hP_dvd hP_ne, ← hprod_eq]
      field_simp [hP_ne]
    exact Nat.cast_injective hq
  exact ⟨htot_nat, htot_rat⟩

/-- Bézout's identity through valuation coordinates and residue clocks (`eq:bezout`):
for positive integers `a, b`, removing common valuation content `d = gcd(a, b)` leaves coprime
reduced factors `a', b'`; inverting `a'` on `ZMod b'` yields `x * a + (-k) * b = gcd(a, b)`. -/
theorem bezout_from_clockwork {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ x k : ℤ, x * (a : ℤ) + (-k) * (b : ℤ) = (Nat.gcd a b : ℤ) := by
  let d := Nat.gcd a b
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b ha
  let a' := a / d
  let b' := b / d
  have ha'_eq : a = d * a' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hb'_eq : b = d * b' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have ha'_pos : 0 < a' := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hd_pos
  have hb'_pos : 0 < b' := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hd_pos
  have hcop : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hd_pos
  have : NeZero b' := ⟨hb'_pos.ne'⟩
  have hinj : Function.Injective (fun r : ZMod b' ↦ r * (a' : ZMod b')) := by
    intro r₁ r₂ heq
    have hsub : ((r₁ - r₂) * (a' : ZMod b')) = 0 := by
      rw [sub_mul, sub_eq_zero]
      exact heq
    have hunit : IsUnit (a' : ZMod b') := (ZMod.isUnit_iff_coprime a' b').mpr hcop
    have hr0 : r₁ - r₂ = 0 := hunit.mul_left_eq_zero.mp hsub
    exact sub_eq_zero.mp hr0
  have hbij : Function.Bijective (fun r : ZMod b' ↦ r * (a' : ZMod b')) :=
    (Finite.injective_iff_bijective).mp hinj
  obtain ⟨r, hr⟩ := hbij.2 1
  let x : ℤ := (r.val : ℤ)
  have hmod1 : ((r.val : ZMod b') * (a' : ZMod b')) = (1 : ZMod b') := by
    rw [ZMod.natCast_zmod_val]
    exact hr
  have hdvd_b' : (b' : ℤ) ∣ (x * (a' : ℤ) - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [x]
    exact sub_eq_zero.mpr hmod1
  obtain ⟨k, hk⟩ := hdvd_b'
  refine ⟨x, k, ?_⟩
  have hbez' : x * (a' : ℤ) + (-k) * (b' : ℤ) = 1 := by linarith
  calc
    x * (a : ℤ) + (-k) * (b : ℤ)
      = (d : ℤ) * (x * (a' : ℤ) + (-k) * (b' : ℤ)) := by
          rw [ha'_eq, hb'_eq]
          push_cast
          ring
    _ = (d : ℤ) * 1 := by rw [hbez']
    _ = (Nat.gcd a b : ℤ) := by simp [d]

/-- Reconstructing all two-hand clock states `(R_p(n), M_p(n))` globally from the valuation
vector `V(n)` (`rem:global-reconstruction`). -/
noncomputable def reconstructHandsFromValuation (v : Nat.Primes →₀ ℕ) (p : ℕ) : ℕ × ℕ :=
  twoHandTrajectory p (synthesizeNat v)

/-- Global determinacy (`rem:global-reconstruction`): for every positive integer `n` and every
clock period `p`, `V(n)` recovers `(R_p(n), M_p(n))` uniquely. -/
theorem reconstructHandsFromValuation_eq {n : ℕ} (hn : 0 < n) (p : ℕ) :
    reconstructHandsFromValuation (valuationVector n) p =
      (secondsCounter p n, minutesCounter p n) := by
  rw [reconstructHandsFromValuation, synthesizeNat_valuationVector hn]
  rfl

/-- Additive evolution of seconds counters (`rem:global-reconstruction`): for `p ≥ 2`,
`R_p(a + b) = R_p(a) + R_p(b)` in `ZMod p`. -/
theorem secondsCounterZMod_add {p : ℕ} (hp : 2 ≤ p) (a b : ℕ) :
    secondsCounterZMod p (a + b) = secondsCounterZMod p a + secondsCounterZMod p b := by
  rw [secondsCounterZMod_eq_natCast hp, secondsCounterZMod_eq_natCast hp,
    secondsCounterZMod_eq_natCast hp, Nat.cast_add]

end Papers.arxiv_2609_03896
