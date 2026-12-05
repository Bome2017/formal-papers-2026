module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Somphong Jitman and Panthakan Boonsuriyatham,
"Good Integers: (T,k)-Subclasses and Applications to Galois Duality in Coding Theory",
arXiv:2605.27933 (v1), https://arxiv.org/abs/2605.27933. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# `(T, k)`-Good Integers and `2`-Adic Order Characterizations

For nonzero coprime integers `a` and `b` and integers `0 ≤ T < k`, a positive integer `d` is
`(T, k)`-good with respect to `a` and `b` when `d ∣ (a ^ (k * s + T) + b ^ (k * s + T))` for some
positive integer `s`. Specializing `(T, k)` to `(0, 1)`, `(0, 2)`, and `(1, 2)` recovers classical
good integers, evenly-good integers, and oddly-good integers.

## Main declarations

* `classicalGoodIntegers`, `oddlyGoodIntegers`, `evenlyGoodIntegers`, `tkGoodIntegers`,
  `oddTkGoodIntegers`: good integer families `G(a, b)`, `OG(a, b)`, `EG(a, b)`, `G_{(T, k)}(a, b)`
  and its odd subset.
* `modRatioOrder`, `primePowerOrderLcm`, `oddMultMod`: multiplicative order of `a * b⁻¹` in
  `ZMod m`, prime-power order LCM across `d`, and residue set `C_k(T)`.
* `isCoprime_of_mem_tkGoodIntegers`: coprimality of `(T, k)`-good integers to `a * b`.
* `dvd_pow_add_pow_iff_of_isCyclic_units`, `prime_pow_dvd_pow_add_pow_iff`: order characterization
  of `d ∣ a ^ N + b ^ N` under cyclic units and for odd prime powers.
* `modRatioOrder_prime_pow`, `padicValNat_two_modRatioOrder_prime_pow`,
  `prime_pow_mem_tkGoodIntegers_iff`, `prime_pow_mem_tkGoodIntegers_iff_exists_two_adic`:
  prime-power order lifting and local `(T, k)`-goodness criteria.
* `odd_mem_tkGoodIntegers_iff`, `odd_mem_classicalGoodIntegers_iff`: global `2`-adic
  characterizations of odd `(T, k)`-good and classical good integers.
* `oddMultMod_of_odd_div_gcd`, `oddMultMod_of_even_div_gcd`, `card_oddMultMod`,
  `oddMultMod_sub_self`: structure, cardinality, and symmetry of `C_k(T)`.

## Source correspondence

Formalizes Sections 1, 2.1–2.3, and the first part of Section 2.5 of Somphong Jitman and
Panthakan Boonsuriyatham, *Good Integers: `(T,k)`-Subclasses and Applications to Galois Duality
in Coding Theory*, `arXiv:2605.27933v1`:
* `\label{sec1}`, `\label{lem:coprime-to-ab}`: `classicalGoodIntegers`, `oddlyGoodIntegers`,
  `evenlyGoodIntegers`, `tkGoodIntegers`, `tkGoodIntegers_subset_classicalGoodIntegers`,
  `tkGoodIntegers_zero_one`, `tkGoodIntegers_zero_two`, `tkGoodIntegers_one_two`,
  `isCoprime_of_mem_tkGoodIntegers`.
* `\label{lem:minusone}`: `even_modRatioOrder_and_modEq_of_dvd_pow_add_pow`,
  `dvd_pow_add_pow_iff_of_isCyclic_units`, `prime_pow_dvd_pow_add_pow_iff`,
  `not_dvd_pow_add_pow_counterexample_fifteen`.
* `\label{cor:minusone-odd}`: `odd_mem_classicalGoodIntegers_iff`.
* `\label{prop:liftorder}`, `\label{cor:local-2adic}`:
  `modRatioOrder_prime_pow`, `padicValNat_two_modRatioOrder_prime_pow`,
  `prime_pow_mem_tkGoodIntegers_iff`, `prime_pow_mem_tkGoodIntegers_iff_exists_two_adic`.
* `\label{lem:common-alpha}`, `\label{thm:2adic}`:
  `padicValNat_two_modRatioOrder_eq_of_modEq`, `exists_modEq_of_two_adic_conditions`,
  `odd_mem_tkGoodIntegers_iff`.
* `\label{prop:CkT}`, `\label{lem:CkT-symmetry}`: `oddMultMod_of_odd_div_gcd`,
  `card_oddMultMod_of_odd_div_gcd`, `oddMultMod_of_even_div_gcd`,
  `card_oddMultMod_of_even_div_gcd`, `card_oddMultMod`, `oddMultMod_sub_self`.

## Formalization Notes

In `arXiv:2605.27933v1`, `\label{lem:minusone}` is stated for any integer `d ≥ 3` with
`gcd(d, a * b) = 1`. The forward implication holds for all such moduli
(`even_modRatioOrder_and_modEq_of_dvd_pow_add_pow`), whereas the converse deduces
`(a * b⁻¹) ^ (ord_d(a * b⁻¹) / 2) ≡ -1 (mod d)` from the left-hand side having order `2`. That step
requires `-1` to be the unique element of order `2` in `(ZMod d)ˣ`, which holds when `(ZMod d)ˣ` is
cyclic (`dvd_pow_add_pow_iff_of_isCyclic_units`) and in particular for every odd prime power
(`prime_pow_dvd_pow_add_pow_iff`), the case used throughout the paper, while failing for composite
moduli such as `d = 15`, `a = 4`, `b = 1`, `N = 1` (`not_dvd_pow_add_pow_counterexample_fifteen`).
-/

public section

namespace Papers.arxiv_2605_27933

/-! ### Core definitions and basic unfolding lemmas -/

/-- Classical good integers `G(a, b)`: positive `d` dividing `a ^ s + b ^ s` for some `0 < s`. -/
def classicalGoodIntegers (a b : ℤ) : Set ℕ :=
  { d : ℕ | 0 < d ∧ ∃ s : ℕ, 0 < s ∧ (d : ℤ) ∣ a ^ s + b ^ s }

theorem classicalGoodIntegers_def (a b : ℤ) :
    classicalGoodIntegers a b = { d : ℕ | 0 < d ∧ ∃ s : ℕ, 0 < s ∧ (d : ℤ) ∣ a ^ s + b ^ s } := by
  rfl

@[simp, grind =] theorem mem_classicalGoodIntegers_iff {a b : ℤ} {d : ℕ} :
    d ∈ classicalGoodIntegers a b ↔ 0 < d ∧ ∃ s : ℕ, 0 < s ∧ (d : ℤ) ∣ a ^ s + b ^ s := by rfl

/-- Oddly-good integers `OG(a, b)`: positive `d` dividing `a ^ s + b ^ s` for some odd `0 < s`. -/
def oddlyGoodIntegers (a b : ℤ) : Set ℕ :=
  { d : ℕ | 0 < d ∧ ∃ s : ℕ, 0 < s ∧ Odd s ∧ (d : ℤ) ∣ a ^ s + b ^ s }

theorem oddlyGoodIntegers_def (a b : ℤ) :
    oddlyGoodIntegers a b =
      { d : ℕ | 0 < d ∧ ∃ s : ℕ, 0 < s ∧ Odd s ∧ (d : ℤ) ∣ a ^ s + b ^ s } := by rfl

@[simp, grind =] theorem mem_oddlyGoodIntegers_iff {a b : ℤ} {d : ℕ} :
    d ∈ oddlyGoodIntegers a b ↔ 0 < d ∧ ∃ s : ℕ, 0 < s ∧ Odd s ∧ (d : ℤ) ∣ a ^ s + b ^ s := by rfl

/-- Evenly-good integers `EG(a, b)`: positive `d` dividing `a ^ s + b ^ s` for some even `0 < s`. -/
def evenlyGoodIntegers (a b : ℤ) : Set ℕ :=
  { d : ℕ | 0 < d ∧ ∃ s : ℕ, 0 < s ∧ Even s ∧ (d : ℤ) ∣ a ^ s + b ^ s }

theorem evenlyGoodIntegers_def (a b : ℤ) :
    evenlyGoodIntegers a b =
      { d : ℕ | 0 < d ∧ ∃ s : ℕ, 0 < s ∧ Even s ∧ (d : ℤ) ∣ a ^ s + b ^ s } := by rfl

@[simp, grind =] theorem mem_evenlyGoodIntegers_iff {a b : ℤ} {d : ℕ} :
    d ∈ evenlyGoodIntegers a b ↔ 0 < d ∧ ∃ s : ℕ, 0 < s ∧ Even s ∧ (d : ℤ) ∣ a ^ s + b ^ s := by rfl

/-- `(T, k)`-good integers `G_{(T, k)}(a, b)`: positive `d` dividing
`a ^ (k * s + T) + b ^ (k * s + T)` for some `0 < s`. -/
def tkGoodIntegers (a b : ℤ) (T k : ℕ) : Set ℕ :=
  { d : ℕ | 0 < d ∧ ∃ s : ℕ, 0 < s ∧ (d : ℤ) ∣ a ^ (k * s + T) + b ^ (k * s + T) }

theorem tkGoodIntegers_def (a b : ℤ) (T k : ℕ) :
    tkGoodIntegers a b T k =
      { d : ℕ | 0 < d ∧ ∃ s : ℕ, 0 < s ∧ (d : ℤ) ∣ a ^ (k * s + T) + b ^ (k * s + T) } := by rfl

@[simp, grind =] theorem mem_tkGoodIntegers_iff {a b : ℤ} {T k d : ℕ} :
    d ∈ tkGoodIntegers a b T k ↔
      0 < d ∧ ∃ s : ℕ, 0 < s ∧ (d : ℤ) ∣ a ^ (k * s + T) + b ^ (k * s + T) := by rfl

/-- The subset of odd `(T, k)`-good integers with respect to `a` and `b`. -/
def oddTkGoodIntegers (a b : ℤ) (T k : ℕ) : Set ℕ := { d : ℕ | d ∈ tkGoodIntegers a b T k ∧ Odd d }

theorem oddTkGoodIntegers_def (a b : ℤ) (T k : ℕ) :
    oddTkGoodIntegers a b T k = { d : ℕ | d ∈ tkGoodIntegers a b T k ∧ Odd d } := by rfl

@[simp, grind =] theorem mem_oddTkGoodIntegers_iff {a b : ℤ} {T k d : ℕ} :
    d ∈ oddTkGoodIntegers a b T k ↔ d ∈ tkGoodIntegers a b T k ∧ Odd d := by rfl

/-- The multiplicative order of the residue `(a : ZMod m) * (b : ZMod m)⁻¹` modulo `m`. -/
noncomputable def modRatioOrder (a b : ℤ) (m : ℕ) : ℕ := orderOf ((a : ZMod m) * (b : ZMod m)⁻¹)

theorem modRatioOrder_def (a b : ℤ) (m : ℕ) :
    modRatioOrder a b m = orderOf ((a : ZMod m) * (b : ZMod m)⁻¹) := by rfl

/-- When `b = 1`, `modRatioOrder a 1 m` reduces to `orderOf (a : ZMod m)`. -/
@[simp] theorem modRatioOrder_one_right (a : ℤ) (m : ℕ) :
    modRatioOrder a 1 m = orderOf (a : ZMod m) := by simp [modRatioOrder_def]

/-- LCM of `modRatioOrder a b (p ^ padicValNat p d)` over all prime factors `p` of `d`. -/
noncomputable def primePowerOrderLcm (a b : ℤ) (d : ℕ) : ℕ :=
  d.primeFactors.lcm (fun p ↦ modRatioOrder a b (p ^ padicValNat p d))

theorem primePowerOrderLcm_def (a b : ℤ) (d : ℕ) :
    primePowerOrderLcm a b d =
      d.primeFactors.lcm (fun p ↦ modRatioOrder a b (p ^ padicValNat p d)) := by rfl

/-- The finite set `C_k(T)` of residues modulo `k` of odd multiples `(2 * i + 1) * T`. -/
def oddMultMod (k T : ℕ) : Finset ℕ := (Finset.range k).image (fun i ↦ ((2 * i + 1) * T) % k)

theorem oddMultMod_def (k T : ℕ) :
    oddMultMod k T = (Finset.range k).image (fun i ↦ ((2 * i + 1) * T) % k) := by rfl

/-- For `0 < k`, an integer `x` belongs to `oddMultMod k T` if and only if `x` is the remainder
modulo `k` of `(2 * i + 1) * T` for some natural number `i`. -/
theorem mem_oddMultMod_iff {k T x : ℕ} (hk : 0 < k) :
    x ∈ oddMultMod k T ↔ ∃ i : ℕ, x = ((2 * i + 1) * T) % k := by
  rw [oddMultMod_def, Finset.mem_image]
  constructor
  · rintro ⟨i, -, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i % k, Finset.mem_range.mpr (Nat.mod_lt i hk),
      (((Nat.mod_modEq i k).mul_left 2).add_right 1).mul_right T⟩

/-- Every element of `oddMultMod k T` is strictly less than `k`. -/
theorem lt_of_mem_oddMultMod {k T x : ℕ} (hx : x ∈ oddMultMod k T) : x < k := by
  rw [oddMultMod_def, Finset.mem_image] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact Nat.mod_lt _ (by have := Finset.mem_range.mp hi; omega)

/-- For `T < k`, the residue `T` itself belongs to `oddMultMod k T`. -/
theorem self_mem_oddMultMod {k T : ℕ} (hT : T < k) : T ∈ oddMultMod k T :=
  (mem_oddMultMod_iff (by omega)).mpr ⟨0, by simp [Nat.mod_eq_of_lt hT]⟩

/-! ### Section 1 identities and coprimality to `a * b` -/

/-- `1` belongs to `tkGoodIntegers a b T k` for all `a`, `b`, `T`, and `k`. -/
theorem one_mem_tkGoodIntegers (a b : ℤ) (T k : ℕ) : 1 ∈ tkGoodIntegers a b T k :=
  ⟨Nat.one_pos, 1, Nat.one_pos, one_dvd _⟩

/-- When `T < k`, every `(T, k)`-good integer is a classical good integer. -/
theorem tkGoodIntegers_subset_classicalGoodIntegers {a b : ℤ} {T k : ℕ} (hT : T < k) :
    tkGoodIntegers a b T k ⊆ classicalGoodIntegers a b := by
  rintro d ⟨hd, s, hs, hdvd⟩
  have hk : 0 < k := by omega
  exact ⟨hd, k * s + T, by positivity, hdvd⟩

/-- `(0, 1)`-good integers coincide with classical good integers. -/
theorem tkGoodIntegers_zero_one (a b : ℤ) :
    tkGoodIntegers a b 0 1 = classicalGoodIntegers a b := by
  ext d; simp

/-- `(0, 2)`-good integers coincide with evenly-good integers. -/
theorem tkGoodIntegers_zero_two (a b : ℤ) :
    tkGoodIntegers a b 0 2 = evenlyGoodIntegers a b := by
  ext d
  simp only [mem_tkGoodIntegers_iff, add_zero, mem_evenlyGoodIntegers_iff, and_congr_right_iff]
  intro _
  refine ⟨fun ⟨s, hs, hdvd⟩ ↦ ⟨2 * s, by omega, even_two_mul s, hdvd⟩, ?_⟩
  rintro ⟨s, hs, ⟨m, rfl⟩, hdvd⟩
  exact ⟨m, by omega, by simpa [two_mul] using hdvd⟩

/-- `(1, 2)`-good integers coincide with oddly-good integers. -/
theorem tkGoodIntegers_one_two (a b : ℤ) :
    tkGoodIntegers a b 1 2 = oddlyGoodIntegers a b := by
  ext d
  simp only [mem_tkGoodIntegers_iff, mem_oddlyGoodIntegers_iff, and_congr_right_iff]
  intro _
  refine ⟨fun ⟨s, _, hdvd⟩ ↦ ⟨2 * s + 1, by omega, ⟨s, rfl⟩, hdvd⟩, ?_⟩
  rintro ⟨s, _, ⟨m, rfl⟩, hdvd⟩
  rcases m with _ | m
  · have h3 : a ^ 3 + b ^ 3 = (a + b) * (a ^ 2 - a * b + b ^ 2) := by ring
    exact ⟨1, Nat.one_pos, by simpa [h3] using dvd_mul_of_dvd_left (by simpa using hdvd) _⟩
  · exact ⟨m + 1, by omega, hdvd⟩

/-- For nonzero coprime integers `a` and `b` and `T < k`, every `(T, k)`-good integer is coprime
to `a * b`. -/
theorem isCoprime_of_mem_tkGoodIntegers {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : IsCoprime a b) {T k d : ℕ} (hT : T < k) (hd : d ∈ tkGoodIntegers a b T k) :
    IsCoprime (d : ℤ) (a * b) := by
  obtain ⟨hd_pos, s, hs_pos, hdvd⟩ := hd
  have hk_pos : 0 < k := by omega
  have hN_ne : k * s + T ≠ 0 := by positivity
  rw [Int.isCoprime_iff_gcd_eq_one]; change d.gcd (a * b).natAbs = 1
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hab_ne : (a * b).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (mul_ne_zero ha hb)
  by_contra hgcd
  obtain ⟨p, hp, hp_gcd⟩ := Nat.exists_prime_and_dvd hgcd
  have hp_mem : p ∈ (d.gcd (a * b).natAbs).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hp_gcd, Nat.gcd_ne_zero_left hd_ne⟩
  rw [Nat.primeFactors_gcd hd_ne hab_ne, Finset.mem_inter] at hp_mem
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_sum : (p : ℤ) ∣ a ^ (k * s + T) + b ^ (k * s + T) :=
    (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp_mem.1)).trans hdvd
  rcases hpZ.dvd_or_dvd (Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp_mem.2)) with hpa | hpb
  · exact hpZ.not_isUnit (hab.isUnit_of_dvd' hpa
      (hpZ.dvd_of_dvd_pow ((dvd_add_right (dvd_pow hpa hN_ne)).mp hp_sum)))
  · exact hpZ.not_isUnit (hab.isUnit_of_dvd'
      (hpZ.dvd_of_dvd_pow ((dvd_add_left (dvd_pow hpb hN_ne)).mp hp_sum)) hpb)

/-! ### Section 2.1: Multiplicative-order criterion for `d ∣ a ^ N + b ^ N` -/

private lemma isUnit_intCast_zmod_of_isCoprime {d : ℕ} {x : ℤ} (h : IsCoprime (d : ℤ) x) :
    IsUnit (x : ZMod d) := by
  obtain ⟨u, v, huv⟩ := h
  have hcast := congr_arg (Int.cast : ℤ → ZMod d) huv; push_cast at hcast
  rw [ZMod.natCast_self, mul_zero, zero_add, mul_comm] at hcast
  exact IsUnit.of_mul_eq_one (v : ZMod d) hcast

private lemma exists_ratio_unit {a b : ℤ} {d : ℕ} (hcop : IsCoprime (d : ℤ) (a * b)) :
    ∃ u : (ZMod d)ˣ, (u : ZMod d) = (a : ZMod d) * (b : ZMod d)⁻¹ ∧
      orderOf u = modRatioOrder a b d ∧
      ∀ N : ℕ, ((d : ℤ) ∣ a ^ N + b ^ N ↔ u ^ N = -1) := by
  have ha : IsUnit (a : ZMod d) := isUnit_intCast_zmod_of_isCoprime hcop.of_mul_right_left
  have hb : IsUnit (b : ZMod d) := isUnit_intCast_zmod_of_isCoprime hcop.of_mul_right_right
  have hu_val : ((ha.unit * hb.unit⁻¹ : (ZMod d)ˣ) : ZMod d) = (a : ZMod d) * (b : ZMod d)⁻¹ := by
    rw [Units.val_mul, IsUnit.unit_spec, ← ZMod.inv_coe_unit, IsUnit.unit_spec]
  refine ⟨ha.unit * hb.unit⁻¹, hu_val, by rw [modRatioOrder_def, ← hu_val, orderOf_units], ?_⟩
  intro N
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_pow, Int.cast_pow,
    add_eq_zero_iff_eq_neg]
  have hpow : (ha.unit * hb.unit⁻¹) ^ N = -1 ↔ ha.unit ^ N = -(hb.unit ^ N) := by
    rw [mul_pow, inv_pow, mul_inv_eq_iff_eq_mul, neg_one_mul]
  rw [hpow, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_pow_eq_pow_val,
    IsUnit.unit_spec, IsUnit.unit_spec]

private lemma neg_one_ne_one_units_zmod {d : ℕ} (hd : 3 ≤ d) :
    (-1 : (ZMod d)ˣ) ≠ 1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod d) = 0 := by
    have : (1 : ZMod d) + 1 = -1 + 1 := congr_arg (· + 1) (congr_arg Units.val h).symm
    simpa [one_add_one_eq_two] using this
  have hle := Nat.le_of_dvd zero_lt_two ((ZMod.natCast_eq_zero_iff 2 d).mp h2)
  omega

/-- Forward implication of the order criterion: if `3 ≤ d`, `gcd(d, a * b) = 1`, `0 < N`, and
`d ∣ a ^ N + b ^ N`, then `r = modRatioOrder a b d` is even and `N ≡ r / 2 (mod r)`. -/
theorem even_modRatioOrder_and_modEq_of_dvd_pow_add_pow {a b : ℤ} {d N : ℕ} (hd : 3 ≤ d)
    (hcop : IsCoprime (d : ℤ) (a * b)) (hN : 0 < N) (hdvd : (d : ℤ) ∣ a ^ N + b ^ N) :
    Even (modRatioOrder a b d) ∧ N ≡ modRatioOrder a b d / 2 [MOD modRatioOrder a b d] := by
  obtain ⟨u, -, hu_ord, hu_iff⟩ := exists_ratio_unit hcop
  rw [← hu_ord]
  have huN : u ^ N = -1 := (hu_iff N).mp hdvd
  have hr_dvd : orderOf u ∣ 2 * N :=
    orderOf_dvd_of_pow_eq_one (by rw [mul_comm, pow_mul, huN, neg_one_sq])
  have hr_pos : 0 < orderOf u := Nat.pos_of_dvd_of_pos hr_dvd (Nat.mul_pos zero_lt_two hN)
  have hr_ndvd : ¬ orderOf u ∣ N := by
    rw [orderOf_dvd_iff_pow_eq_one, huN]; exact neg_one_ne_one_units_zmod hd
  have hr_even : Even (orderOf u) := Nat.not_odd_iff_even.mp fun hodd ↦
    hr_ndvd ((hodd.coprime_two_right).dvd_of_dvd_mul_left hr_dvd)
  refine ⟨hr_even, ?_⟩
  obtain ⟨m, hm⟩ := even_iff_two_dvd.mp hr_even
  obtain ⟨q, rfl⟩ : m ∣ N := (Nat.mul_dvd_mul_iff_left zero_lt_two).mp (hm ▸ hr_dvd)
  obtain ⟨t, rfl⟩ : Odd q := Nat.not_even_iff_odd.mp fun ⟨t, ht⟩ ↦
    hr_ndvd ⟨t, by rw [ht, hm]; ring⟩
  rw [show orderOf u / 2 = m by omega, hm, Nat.ModEq,
    show m * (2 * t + 1) = m + 2 * m * t by ring, Nat.add_mul_mod_self_left]

/-- When `(ZMod d)ˣ` is cyclic and `3 ≤ d`, `d ∣ a ^ N + b ^ N` holds if and only if
`r = modRatioOrder a b d` is even and `N ≡ r / 2 (mod r)`. -/
theorem dvd_pow_add_pow_iff_of_isCyclic_units {a b : ℤ} {d N : ℕ} (hd : 3 ≤ d)
    [IsCyclic (ZMod d)ˣ] (hcop : IsCoprime (d : ℤ) (a * b)) (hN : 0 < N) :
    (d : ℤ) ∣ a ^ N + b ^ N ↔
      Even (modRatioOrder a b d) ∧ N ≡ modRatioOrder a b d / 2 [MOD modRatioOrder a b d] := by
  refine ⟨even_modRatioOrder_and_modEq_of_dvd_pow_add_pow hd hcop hN, fun ⟨heven, hmod⟩ ↦ ?_⟩
  have : NeZero d := ⟨by omega⟩
  obtain ⟨u, -, hu_ord, hu_iff⟩ := exists_ratio_unit hcop
  rw [hu_iff]; rw [← hu_ord] at heven hmod
  have hr_pos : 0 < orderOf u := orderOf_pos u
  obtain ⟨m, hm⟩ := even_iff_two_dvd.mp heven
  have hm_pos : 0 < m := by omega
  rw [show orderOf u / 2 = m by omega] at hmod
  rw [show u ^ N = u ^ m by rw [← pow_mod_orderOf, hmod, pow_mod_orderOf]]
  have hum_sq : (u ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, ← hm, pow_orderOf_eq_one]
  have hum_ne : u ^ m ≠ 1 := pow_ne_one_of_lt_orderOf hm_pos.ne' (by omega)
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod d)ˣ)
  have hR_pos : 0 < orderOf g := orderOf_pos g
  have huniq : ∀ x : (ZMod d)ˣ, x ^ 2 = 1 → x ≠ 1 → x = g ^ (orderOf g / 2) := by
    intro x hx2 hx1
    obtain ⟨k, hk⟩ := hg x; dsimp only at hk; subst hk
    rw [← pow_mod_orderOf (x := g)] at hx2 hx1 ⊢
    set r := k % orderOf g
    have hr_lt : r < orderOf g := Nat.mod_lt k hR_pos
    have hr_ne : r ≠ 0 := fun hr0 ↦ hx1 (by rw [hr0, pow_zero])
    obtain ⟨c, hc⟩ : orderOf g ∣ r * 2 := orderOf_dvd_of_pow_eq_one (by rwa [pow_mul])
    have hc0 : c ≠ 0 := by rintro rfl; omega
    have hc2 : c < 2 := by nlinarith
    rw [show r = orderOf g / 2 by rw [show c = 1 by omega, mul_one] at hc; omega]
  rw [huniq (u ^ m) hum_sq hum_ne, ← huniq (-1) neg_one_sq (neg_one_ne_one_units_zmod hd)]

private lemma isCoprime_prime_pow_of_not_dvd {a b : ℤ} {p : ℕ} (hp : p.Prime) (e : ℕ)
    (hab : ¬ (p : ℤ) ∣ a * b) : IsCoprime ((p ^ e : ℕ) : ℤ) (a * b) :=
  Nat.cast_pow (α := ℤ) p e ▸ ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hab).pow_left

/-- For an odd prime `p` not dividing `a * b`, positive `e`, and positive `N`, `p ^ e` divides
`a ^ N + b ^ N` if and only if `r = modRatioOrder a b (p ^ e)` is even and
`N ≡ r / 2 (mod r)`. -/
theorem prime_pow_dvd_pow_add_pow_iff {a b : ℤ} {p e N : ℕ} (hp : p.Prime) (hodd : Odd p)
    (he : 0 < e) (hab : ¬ (p : ℤ) ∣ a * b) (hN : 0 < N) :
    ((p ^ e : ℕ) : ℤ) ∣ a ^ N + b ^ N ↔
      Even (modRatioOrder a b (p ^ e)) ∧
        N ≡ modRatioOrder a b (p ^ e) / 2 [MOD modRatioOrder a b (p ^ e)] := by
  have hp2 : p ≠ 2 := by rintro rfl; exact Nat.not_even_iff_odd.mpr hodd even_two
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have : IsCyclic (ZMod (p ^ e))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 e
  exact dvd_pow_add_pow_iff_of_isCyclic_units (le_trans hp3 (Nat.le_self_pow he.ne' p))
    (isCoprime_prime_pow_of_not_dvd hp e hab) hN

/-- Counterexample showing that for composite odd modulus `d = 15` (where `(ZMod 15)ˣ` is not
cyclic), `a = 4`, `b = 1`, and `N = 1`, all standing hypotheses and order-parity/congruence
conditions hold while `15 ∤ 4 ^ 1 + 1 ^ 1`. -/
theorem not_dvd_pow_add_pow_counterexample_fifteen :
    (4 : ℤ) ≠ 0 ∧ (1 : ℤ) ≠ 0 ∧ IsCoprime (4 : ℤ) 1 ∧
      3 ≤ (15 : ℕ) ∧ Odd (15 : ℕ) ∧ IsCoprime ((15 : ℕ) : ℤ) (4 * 1) ∧
      0 < (1 : ℕ) ∧ Even (modRatioOrder 4 1 15) ∧
      1 ≡ modRatioOrder 4 1 15 / 2 [MOD modRatioOrder 4 1 15] ∧
      ¬ (((15 : ℕ) : ℤ) ∣ (4 : ℤ) ^ 1 + (1 : ℤ) ^ 1) := by
  have hord : modRatioOrder 4 1 15 = 2 :=
    modRatioOrder_one_right 4 15 ▸ orderOf_eq_prime (by decide) (by decide)
  refine ⟨by norm_num, by norm_num, isCoprime_one_right, by decide, by decide, ?_,
    Nat.one_pos, hord ▸ even_two, by rw [hord], by norm_num⟩
  rw [Int.isCoprime_iff_gcd_eq_one]; decide

/-! ### Section 2.2: Odd prime-power order lifting and local `(T, k)`-goodness -/

private lemma padicValNat_mul {p a b : ℕ} [Fact p.Prime] (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  simp only [Nat.padicValNat_def]; exact Nat.multiplicity_mul ha hb

private lemma padicValNat_eq_zero_of_not_dvd {p n : ℕ} (h : ¬ p ∣ n) : padicValNat p n = 0 := by
  rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd h

private lemma two_pow_eq_two_mul_pred {α : ℕ} (hα : 0 < α) : 2 ^ α = 2 * 2 ^ (α - 1) := by
  rcases α with _ | m; · omega
  simp [pow_succ']

private lemma half_two_pow_mul {α w : ℕ} (hα : 0 < α) : (2 ^ α * w) / 2 = 2 ^ (α - 1) * w := by
  rw [two_pow_eq_two_mul_pred hα, mul_assoc, Nat.mul_div_right _ zero_lt_two]

private lemma modRatioOrder_prime_pow_pos {a b : ℤ} {p : ℕ} (hp : p.Prime)
    (hab : ¬ (p : ℤ) ∣ a * b) (e : ℕ) : 0 < modRatioOrder a b (p ^ e) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  obtain ⟨u, -, hu_ord, -⟩ := exists_ratio_unit (isCoprime_prime_pow_of_not_dvd hp e hab)
  exact hu_ord ▸ orderOf_pos u

private lemma modRatioOrder_prime_pos {a b : ℤ} {p : ℕ} (hp : p.Prime)
    (hab : ¬ (p : ℤ) ∣ a * b) : 0 < modRatioOrder a b p := by
  simpa using modRatioOrder_prime_pow_pos hp hab 1

private lemma exists_pos_nat_eq_add_mul (s₀ : ℤ) {M : ℕ} (hM : 0 < M) :
    ∃ s t : ℕ, 0 < s ∧ (s : ℤ) = s₀ + (M : ℤ) * (t : ℤ) := by
  let t : ℕ := s₀.natAbs + 1
  have hM1 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  have ht : 1 ≤ s₀ + (t : ℤ) := by dsimp only [t]; omega
  have hmul : (t : ℤ) ≤ (M : ℤ) * (t : ℤ) := by nlinarith
  exact ⟨(s₀ + (M : ℤ) * (t : ℤ)).toNat, t, by omega, Int.toNat_of_nonneg (by omega)⟩

/-- Multiplicative order of `a * b⁻¹` modulo an odd prime power `p ^ e` in terms of its order
modulo `p` and the `p`-adic valuation `lam` of `(a * b_inv) ^ ord_p(a * b⁻¹) - 1`. -/
theorem modRatioOrder_prime_pow {a b b_inv : ℤ} {p e : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hab : ¬ (p : ℤ) ∣ a * b) (he : 0 < e)
    (hbinv : b * b_inv ≡ 1 [ZMOD ((p ^ e : ℕ) : ℤ)]) :
    let lam : ℕ∞ := emultiplicity (p : ℤ) ((a * b_inv) ^ modRatioOrder a b p - 1)
    modRatioOrder a b (p ^ e) =
      if (e : ℕ∞) ≤ lam then modRatioOrder a b p
      else modRatioOrder a b p * p ^ (e - lam.toNat) := by
  intro lam
  set r := modRatioOrder a b p
  set z : ℤ := a * b_inv
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hr_pos : 0 < r := modRatioOrder_prime_pos hp hab
  have hpe_inv : (b : ZMod (p ^ e))⁻¹ = (b_inv : ZMod (p ^ e)) :=
    ZMod.inv_eq_of_mul_eq_one _ _ _
      (by simpa using (ZMod.intCast_eq_intCast_iff (b * b_inv) 1 (p ^ e)).mpr hbinv)
  have hp_dvd_pe : (p : ℤ) ∣ ((p ^ e : ℕ) : ℤ) := by
    rw [Nat.cast_pow]; exact dvd_pow_self (p : ℤ) he.ne'
  have hp_inv : (b : ZMod p)⁻¹ = (b_inv : ZMod p) :=
    ZMod.inv_eq_of_mul_eq_one _ _ _
      (by simpa using (ZMod.intCast_eq_intCast_iff (b * b_inv) 1 p).mpr (hbinv.of_dvd hp_dvd_pe))
  have hR_eq : modRatioOrder a b (p ^ e) = orderOf (z : ZMod (p ^ e)) := by
    simp [modRatioOrder_def, z, hpe_inv]
  have hr_eq : r = orderOf (z : ZMod p) := by simp [r, modRatioOrder_def, z, hp_inv]
  have hz_ndvd : ¬ (p : ℤ) ∣ z := fun hz ↦ by
    rcases hpZ.dvd_or_dvd hz with hpa | hpbinv
    · exact hab (dvd_mul_of_dvd_left hpa b)
    · have h1 := (hbinv.of_dvd hp_dvd_pe).symm.dvd
      have h2 := dvd_mul_of_dvd_right hpbinv b
      exact hpZ.not_isUnit (isUnit_of_dvd_one ((dvd_sub_right h2).mp h1))
  have hpow_pe : ∀ k : ℕ, (z : ZMod (p ^ e)) ^ k = 1 ↔ (p : ℤ) ^ e ∣ z ^ k - 1 := fun k ↦ by
    rw [← sub_eq_zero, ← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
  have hpow_p : ∀ k : ℕ, (z : ZMod p) ^ k = 1 ↔ (p : ℤ) ∣ z ^ k - 1 := fun k ↦ by
    rw [← sub_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
  have hr_dvd_of_pe : ∀ k : ℕ, (z : ZMod (p ^ e)) ^ k = 1 → r ∣ k := fun k hk ↦ by
    rw [hr_eq]
    exact orderOf_dvd_of_pow_eq_one
      ((hpow_p k).mpr ((dvd_pow_self (p : ℤ) he.ne').trans ((hpow_pe k).mp hk)))
  have hzr_dvd : (p : ℤ) ∣ z ^ r - 1 := by rw [← hpow_p, hr_eq, pow_orderOf_eq_one]
  have hzr_ndvd : ¬ (p : ℤ) ∣ z ^ r := fun h ↦ hz_ndvd (hpZ.dvd_of_dvd_pow h)
  have hlte : ∀ m : ℕ, emultiplicity (p : ℤ) (z ^ (r * m) - 1) = lam + emultiplicity p m :=
    fun m ↦ by
      simpa [pow_mul, lam] using
        Int.emultiplicity_pow_sub_pow hp hodd (x := z ^ r) (y := 1) hzr_dvd hzr_ndvd m
  rw [hR_eq]
  split_ifs with hle
  · exact (orderOf_eq_iff hr_pos).mpr ⟨(hpow_pe r).mpr (pow_dvd_iff_le_emultiplicity.mpr hle),
      fun k hk_lt hk_pos hk1 ↦ Nat.not_dvd_of_pos_of_lt hk_pos hk_lt (hr_dvd_of_pe k hk1)⟩
  · have hlam_ne_top : lam ≠ ⊤ := fun htop ↦ hle (htop ▸ le_top)
    set L := lam.toNat
    have hlam_eq : lam = (L : ℕ∞) := (ENat.natCast_toNat hlam_ne_top).symm
    have hL_lt : L < e := by by_contra! hge; exact hle (hlam_eq ▸ Nat.cast_le.mpr hge)
    refine (orderOf_eq_iff (Nat.mul_pos hr_pos (pow_pos hp.pos _))).mpr ⟨?_, ?_⟩
    · rw [hpow_pe, pow_dvd_iff_le_emultiplicity, hlte, hlam_eq]
      calc (e : ℕ∞) = ((L + (e - L) : ℕ) : ℕ∞) := by rw [Nat.add_sub_of_le hL_lt.le]
        _ = (L : ℕ∞) + ((e - L : ℕ) : ℕ∞) := Nat.cast_add L (e - L)
        _ ≤ (L : ℕ∞) + emultiplicity p (p ^ (e - L)) :=
          add_le_add_right (le_emultiplicity_of_pow_dvd dvd_rfl) _
    · intro k hk_lt hk_pos hk1
      obtain ⟨m, rfl⟩ := hr_dvd_of_pe k hk1
      have hfin : FiniteMultiplicity p m :=
        Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, Nat.pos_of_mul_pos_left hk_pos⟩
      have hdvd_pe : (p : ℤ) ^ e ∣ z ^ (r * m) - 1 := (hpow_pe (r * m)).mp hk1
      rw [pow_dvd_iff_le_emultiplicity, hlte, hlam_eq, hfin.emultiplicity_eq_multiplicity,
        ← Nat.cast_add, Nat.cast_le] at hdvd_pe
      have hpow_dvd_m : p ^ (e - L) ∣ m :=
        (pow_dvd_pow p (by omega)).trans (pow_multiplicity_dvd p m)
      have hle_k := Nat.le_of_dvd hk_pos (mul_dvd_mul_left r hpow_dvd_m)
      omega

/-- For an odd prime `p` not dividing `a * b` and `0 < e`, the `2`-adic valuation of
`modRatioOrder a b (p ^ e)` equals that of `modRatioOrder a b p`. -/
theorem padicValNat_two_modRatioOrder_prime_pow {a b : ℤ} {p e : ℕ} (hp : p.Prime)
    (hodd : Odd p) (hab : ¬ (p : ℤ) ∣ a * b) (he : 0 < e) :
    padicValNat 2 (modRatioOrder a b (p ^ e)) = padicValNat 2 (modRatioOrder a b p) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hb_ndvd : ¬ (p : ℤ) ∣ b := fun h ↦ hab (dvd_mul_of_dvd_right h a)
  obtain ⟨b_inv, v, hbv⟩ : IsCoprime b (((p ^ e : ℕ) : ℤ)) := by
    rw [Nat.cast_pow]; exact (hpZ.coprime_iff_not_dvd.mpr hb_ndvd).pow_left.symm
  have hbinv : b * b_inv ≡ 1 [ZMOD ((p ^ e : ℕ) : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨v, by linear_combination -hbv⟩
  have hord := modRatioOrder_prime_pow hp hodd hab he hbinv
  dsimp only at hord; rw [hord]
  split_ifs
  · rfl
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [padicValNat_mul (modRatioOrder_prime_pos hp hab).ne' (pow_ne_zero _ hp.ne_zero),
      padicValNat_eq_zero_of_not_dvd (hodd.pow).not_two_dvd_nat, add_zero]

private lemma even_iff_padicValNat_two_pos {n : ℕ} (hn : 0 < n) :
    Even n ↔ 0 < padicValNat 2 n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.padicValNat_def, even_iff_two_dvd, dvd_iff_multiplicity_ne_zero hn.ne',
    Nat.pos_iff_ne_zero]

/-- Local characterization of `(T, k)`-good odd prime powers: for an odd prime `p` not dividing
`a * b`, `0 < e`, and `T < k`, `p ^ e ∈ G_{(T, k)}(a, b)` if and only if `modRatioOrder a b p` is
even and `T ≡ R / 2 (mod gcd(k, R))` where `R = modRatioOrder a b (p ^ e)`. -/
theorem prime_pow_mem_tkGoodIntegers_iff {a b : ℤ} {p e T k : ℕ} (hp : p.Prime)
    (hodd : Odd p) (hab : ¬ (p : ℤ) ∣ a * b) (he : 0 < e) (hT : T < k) :
    p ^ e ∈ tkGoodIntegers a b T k ↔
      Even (modRatioOrder a b p) ∧
        T ≡ modRatioOrder a b (p ^ e) / 2 [MOD Nat.gcd k (modRatioOrder a b (p ^ e))] := by
  set R := modRatioOrder a b (p ^ e)
  set r := modRatioOrder a b p
  have hr_pos : 0 < r := modRatioOrder_prime_pos hp hab
  have hR_pos : 0 < R := modRatioOrder_prime_pow_pos hp hab e
  have heven_iff : Even R ↔ Even r := by
    rw [even_iff_padicValNat_two_pos hR_pos, even_iff_padicValNat_two_pos hr_pos,
      padicValNat_two_modRatioOrder_prime_pow hp hodd hab he]
  have hk_pos : 0 < k := by omega
  constructor
  · rintro ⟨-, s, hs_pos, hdvd⟩
    obtain ⟨hR_even, hmod⟩ := (prime_pow_dvd_pow_add_pow_iff hp hodd he hab (by positivity)).mp hdvd
    refine ⟨heven_iff.mp hR_even, ?_⟩
    set g := Nat.gcd k R
    obtain ⟨c, hc⟩ := Nat.gcd_dvd_left k R
    have h2 : T ≡ k * s + T [MOD g] := by
      rw [show k * s + T = T + g * (c * s) by rw [hc]; ring, Nat.ModEq, Nat.add_mul_mod_self_left]
    exact h2.trans (hmod.of_dvd (Nat.gcd_dvd_right k R))
  · rintro ⟨hr_even, hmod⟩
    set g := Nat.gcd k R
    obtain ⟨c, hc⟩ : (g : ℤ) ∣ ((R / 2 : ℕ) : ℤ) - (T : ℤ) := Nat.modEq_iff_dvd.mp hmod
    have hbez : (g : ℤ) = (k : ℤ) * Nat.gcdA k R + (R : ℤ) * Nat.gcdB k R :=
      Nat.gcd_eq_gcd_ab k R
    obtain ⟨s, t, hs_pos, hs_cast⟩ := exists_pos_nat_eq_add_mul (Nat.gcdA k R * c) hR_pos
    have hmod_R : k * s + T ≡ R / 2 [MOD R] := by
      symm; rw [Nat.modEq_iff_dvd]
      refine ⟨-Nat.gcdB k R * c + (k : ℤ) * (t : ℤ), ?_⟩
      rw [Nat.cast_add, Nat.cast_mul, hs_cast]
      linear_combination -hc - c * hbez
    exact ⟨pow_pos hp.pos e, s, hs_pos,
      (prime_pow_dvd_pow_add_pow_iff hp hodd he hab (by positivity)).mpr
        ⟨heven_iff.mpr hr_even, hmod_R⟩⟩

private lemma odd_part_padicValNat_two {n : ℕ} (hn : 0 < n) :
    2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) = n ∧ Odd (n / 2 ^ padicValNat 2 n) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdvd : 2 ^ padicValNat 2 n ∣ n := by
    rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 n
  refine ⟨Nat.mul_div_cancel' hdvd, ?_⟩
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  rintro ⟨c, hc⟩
  have hpow : 2 ^ (multiplicity 2 n + 1) ∣ n := by
    rw [← Nat.padicValNat_def]
    refine ⟨c, ?_⟩
    calc n = 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) := (Nat.mul_div_cancel' hdvd).symm
      _ = 2 ^ (padicValNat 2 n + 1) * c := by rw [hc]; ring
  have hle := (multiplicity_dvd_iff_le hn.ne').mp hpow
  omega

private lemma gcd_two_pow_mul_of_odd {k u w : ℕ} (hu : Odd u) :
    Nat.gcd u (2 ^ k * w) = Nat.gcd u w := by
  refine Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_)
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left w _)))
  have hcop : Nat.Coprime (Nat.gcd u (2 ^ k * w)) (2 ^ k) :=
    ((hu.coprime_two_right).pow_right k).of_dvd_left (Nat.gcd_dvd_left u (2 ^ k * w))
  exact hcop.dvd_of_dvd_mul_left (Nat.gcd_dvd_right u (2 ^ k * w))

private lemma gcd_two_pow_mul_odd {a b u w : ℕ} (hu : Odd u) (hw : Odd w) :
    Nat.gcd (2 ^ a * u) (2 ^ b * w) = 2 ^ min a b * Nat.gcd u w := by
  rcases le_total a b with hab | hba
  · have hb : 2 ^ b * w = 2 ^ a * (2 ^ (b - a) * w) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hab]
    rw [min_eq_left hab, hb, Nat.gcd_mul_left, gcd_two_pow_mul_of_odd hu]
  · have ha : 2 ^ a * u = 2 ^ b * (2 ^ (a - b) * u) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hba]
    rw [min_eq_right hba, ha, Nat.gcd_mul_left, Nat.gcd_comm, gcd_two_pow_mul_of_odd hw,
      Nat.gcd_comm]

private lemma modEq_half_gcd_iff_two_adic {T k R α : ℕ} (hk : 0 < k) (hR : 0 < R)
    (hα : 0 < α) (hvR : padicValNat 2 R = α) :
    T ≡ R / 2 [MOD Nat.gcd k R] ↔
      T ≡ 2 ^ (α - 1) [MOD 2 ^ min (padicValNat 2 k) α] ∧
        Nat.gcd (k / 2 ^ padicValNat 2 k) (R / 2 ^ α) ∣ T := by
  obtain ⟨hk_eq, huk_odd⟩ := odd_part_padicValNat_two hk
  obtain ⟨hR_eq, hw_odd⟩ := odd_part_padicValNat_two hR
  rw [hvR] at hR_eq hw_odd
  set vk := padicValNat 2 k; set uk := k / 2 ^ vk; set w := R / 2 ^ α
  have hgcd : Nat.gcd k R = 2 ^ min vk α * Nat.gcd uk w := by
    conv_lhs => rw [← hk_eq, ← hR_eq]; exact gcd_two_pow_mul_odd huk_odd hw_odd
  have hcop : Nat.Coprime (2 ^ min vk α) (Nat.gcd uk w) :=
    (Nat.coprime_two_left.mpr (huk_odd.of_dvd_nat (Nat.gcd_dvd_left uk w))).pow_left _
  rw [hgcd, ← Nat.modEq_and_modEq_iff_modEq_mul hcop, show R / 2 = 2 ^ (α - 1) * w by
    rw [← hR_eq, half_two_pow_mul hα]]
  have hhalf_two : 2 ^ (α - 1) * w ≡ 2 ^ (α - 1) [MOD 2 ^ min vk α] := by
    obtain ⟨t, ht⟩ := hw_odd
    obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 (min_le_right vk α)
    rw [show 2 ^ (α - 1) * w = 2 ^ (α - 1) + 2 ^ α * t by
        rw [ht, two_pow_eq_two_mul_pred hα]; ring,
      hq, mul_assoc, Nat.ModEq, Nat.add_mul_mod_self_left]
  have hhalf_odd : 2 ^ (α - 1) * w ≡ 0 [MOD Nat.gcd uk w] :=
    Nat.modEq_zero_iff_dvd.mpr ((Nat.gcd_dvd_right uk w).trans (dvd_mul_left w _))
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.trans hhalf_two, Nat.modEq_zero_iff_dvd.mp (h2.trans hhalf_odd)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1.trans hhalf_two.symm, (Nat.modEq_zero_iff_dvd.mpr h2).trans hhalf_odd.symm⟩⟩

/-- `2`-adic local characterization of `(T, k)`-good odd prime powers: for an odd prime `p` not
dividing `a * b`, `0 < e`, and `T < k`, `p ^ e ∈ G_{(T, k)}(a, b)` if and only if there exists
`0 < α` with `padicValNat 2 (modRatioOrder a b p) = α`,
`T ≡ 2 ^ (α - 1) (mod 2 ^ min(padicValNat 2 k, α))`, and
`gcd(k / 2 ^ padicValNat 2 k, modRatioOrder a b (p ^ e) / 2 ^ α) ∣ T`. -/
theorem prime_pow_mem_tkGoodIntegers_iff_exists_two_adic {a b : ℤ} {p e T k : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hab : ¬ (p : ℤ) ∣ a * b) (he : 0 < e) (hT : T < k) :
    p ^ e ∈ tkGoodIntegers a b T k ↔
      ∃ α : ℕ, 0 < α ∧ padicValNat 2 (modRatioOrder a b p) = α ∧
        T ≡ 2 ^ (α - 1) [MOD 2 ^ min (padicValNat 2 k) α] ∧
        Nat.gcd (k / 2 ^ padicValNat 2 k) (modRatioOrder a b (p ^ e) / 2 ^ α) ∣ T := by
  rw [prime_pow_mem_tkGoodIntegers_iff hp hodd hab he hT,
    even_iff_padicValNat_two_pos (modRatioOrder_prime_pos hp hab)]
  have hR_pos := modRatioOrder_prime_pow_pos hp hab e
  have hk_pos : 0 < k := by omega
  have hv_eq := padicValNat_two_modRatioOrder_prime_pow hp hodd hab he
  exact ⟨fun ⟨hv_pos, hmod⟩ ↦
      ⟨_, hv_pos, rfl, (modEq_half_gcd_iff_two_adic hk_pos hR_pos hv_pos hv_eq).mp hmod⟩,
    fun ⟨α, hα, h, h1, h2⟩ ↦
      ⟨h ▸ hα, (modEq_half_gcd_iff_two_adic hk_pos hR_pos hα (h ▸ hv_eq)).mpr ⟨h1, h2⟩⟩⟩

/-! ### Section 2.3: Global `2`-adic characterization of odd `(T, k)`-good integers -/

private lemma prime_mem_primeFactors_props {a b : ℤ} {d p : ℕ} (hd_odd : Odd d)
    (hcop : IsCoprime (d : ℤ) (a * b)) (hp_mem : p ∈ d.primeFactors) :
    p.Prime ∧ Odd p ∧ ¬ (p : ℤ) ∣ a * b ∧ 0 < padicValNat p d := by
  obtain ⟨hp, hp_dvd, hd_ne⟩ := Nat.mem_primeFactors.mp hp_mem
  have : Fact p.Prime := ⟨hp⟩
  have he_pos : 0 < padicValNat p d := by
    rw [Nat.padicValNat_def]
    exact Nat.pos_iff_ne_zero.mpr ((dvd_iff_multiplicity_ne_zero hd_ne).mp hp_dvd)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  exact ⟨hp, hd_odd.of_dvd_nat hp_dvd,
    fun hab ↦ hpZ.not_isUnit (hcop.isUnit_of_dvd' (Int.natCast_dvd_natCast.mpr hp_dvd) hab),
    he_pos⟩

/-- If an integer `N` satisfies `N ≡ R_p / 2 (mod R_p)` for every prime factor `p` of an odd
integer `d` coprime to `a * b` (where `R_p = modRatioOrder a b (p ^ padicValNat p d)` is even),
then `padicValNat 2 (modRatioOrder a b p)` takes a common value across all prime factors of `d`. -/
theorem padicValNat_two_modRatioOrder_eq_of_modEq {a b : ℤ} {d : ℕ}
    (hd_odd : Odd d) (hcop : IsCoprime (d : ℤ) (a * b))
    (heven : ∀ p ∈ d.primeFactors, Even (modRatioOrder a b (p ^ padicValNat p d)))
    {N : ℤ}
    (hN : ∀ p ∈ d.primeFactors,
      N ≡ ((modRatioOrder a b (p ^ padicValNat p d) / 2 : ℕ) : ℤ)
        [ZMOD (modRatioOrder a b (p ^ padicValNat p d) : ℤ)])
    {p₁ p₂ : ℕ} (hp₁ : p₁ ∈ d.primeFactors) (hp₂ : p₂ ∈ d.primeFactors) :
    padicValNat 2 (modRatioOrder a b p₁) = padicValNat 2 (modRatioOrder a b p₂) := by
  have hcontra : ∀ {q₁ q₂ : ℕ}, q₁ ∈ d.primeFactors → q₂ ∈ d.primeFactors →
      ¬ padicValNat 2 (modRatioOrder a b q₁) < padicValNat 2 (modRatioOrder a b q₂) := by
    intro q₁ q₂ hq₁ hq₂ hlt
    obtain ⟨hq₁_p, hq₁_odd, hq₁_hab, he₁⟩ := prime_mem_primeFactors_props hd_odd hcop hq₁
    obtain ⟨hq₂_p, hq₂_odd, hq₂_hab, he₂⟩ := prime_mem_primeFactors_props hd_odd hcop hq₂
    set R₁ := modRatioOrder a b (q₁ ^ padicValNat q₁ d)
    set R₂ := modRatioOrder a b (q₂ ^ padicValNat q₂ d)
    have hR₁_pos : 0 < R₁ := modRatioOrder_prime_pow_pos hq₁_p hq₁_hab _
    have hR₂_pos : 0 < R₂ := modRatioOrder_prime_pow_pos hq₂_p hq₂_hab _
    set α₁ := padicValNat 2 R₁; set α₂ := padicValNat 2 R₂
    rw [← padicValNat_two_modRatioOrder_prime_pow hq₁_p hq₁_odd hq₁_hab he₁,
      ← padicValNat_two_modRatioOrder_prime_pow hq₂_p hq₂_odd hq₂_hab he₂] at hlt
    change α₁ < α₂ at hlt
    have hα₁_pos : 0 < α₁ := (even_iff_padicValNat_two_pos hR₁_pos).mp (heven q₁ hq₁)
    have hα₂_pos : 0 < α₂ := by omega
    obtain ⟨hR₁_fac, t₁, ht₁⟩ := odd_part_padicValNat_two hR₁_pos
    obtain ⟨hR₂_fac, -⟩ := odd_part_padicValNat_two hR₂_pos
    set w₁ := R₁ / 2 ^ α₁; set w₂ := R₂ / 2 ^ α₂
    have hR₁_half : R₁ / 2 = 2 ^ (α₁ - 1) * w₁ := by rw [← hR₁_fac, half_two_pow_mul hα₁_pos]
    have hR₂_half : R₂ / 2 = 2 ^ (α₂ - 1) * w₂ := by rw [← hR₂_fac, half_two_pow_mul hα₂_pos]
    obtain ⟨c₁, hc₁⟩ := (hN q₁ hq₁).symm.dvd; obtain ⟨c₂, hc₂⟩ := (hN q₂ hq₂).symm.dvd
    have hdiv₁ : ((2 ^ α₁ : ℕ) : ℤ) ∣ N - ((2 ^ (α₁ - 1) : ℕ) : ℤ) := by
      refine ⟨w₁ * c₁ + t₁, ?_⟩
      have h1 : (R₁ : ℤ) = ((2 ^ α₁ : ℕ) : ℤ) * (w₁ : ℤ) := by exact_mod_cast hR₁_fac.symm
      have h2 : ((R₁ / 2 : ℕ) : ℤ) = ((2 ^ (α₁ - 1) : ℕ) : ℤ) * (2 * (t₁ : ℤ) + 1) := by
        rw [hR₁_half, ht₁]; push_cast; ring
      have h3 : ((2 ^ α₁ : ℕ) : ℤ) = 2 * ((2 ^ (α₁ - 1) : ℕ) : ℤ) := by
        exact_mod_cast two_pow_eq_two_mul_pred hα₁_pos
      linear_combination hc₁ + c₁ * h1 + h2 - (t₁ : ℤ) * h3
    obtain ⟨u, hu⟩ := Nat.pow_dvd_pow 2 (show α₁ ≤ α₂ - 1 by omega)
    have hdiv₂ : ((2 ^ α₁ : ℕ) : ℤ) ∣ N := by
      refine ⟨2 * u * w₂ * c₂ + u * w₂, ?_⟩
      have h1 : (R₂ : ℤ) = 2 * ((2 ^ (α₂ - 1) : ℕ) : ℤ) * (w₂ : ℤ) := by
        exact_mod_cast (show R₂ = 2 * 2 ^ (α₂ - 1) * w₂ by
          rw [← hR₂_fac, ← two_pow_eq_two_mul_pred hα₂_pos])
      have h2 : ((R₂ / 2 : ℕ) : ℤ) = ((2 ^ (α₂ - 1) : ℕ) : ℤ) * (w₂ : ℤ) := by
        exact_mod_cast hR₂_half
      have h3 : ((2 ^ (α₂ - 1) : ℕ) : ℤ) = ((2 ^ α₁ : ℕ) : ℤ) * (u : ℤ) := by exact_mod_cast hu
      linear_combination hc₂ + c₂ * h1 + h2 + (2 * w₂ * c₂ + w₂ : ℤ) * h3
    have hdiv_pow : ((2 ^ α₁ : ℕ) : ℤ) ∣ ((2 ^ (α₁ - 1) : ℕ) : ℤ) :=
      (show ((2 ^ (α₁ - 1) : ℕ) : ℤ) = N - (N - ((2 ^ (α₁ - 1) : ℕ) : ℤ)) by ring) ▸
        dvd_sub hdiv₂ hdiv₁
    have hpow_le := Nat.le_of_dvd (by positivity) (Int.natCast_dvd_natCast.mp hdiv_pow)
    have hpow_lt := Nat.pow_lt_pow_right Nat.one_lt_two (show α₁ - 1 < α₁ by omega)
    omega
  rcases lt_trichotomy (padicValNat 2 (modRatioOrder a b p₁))
    (padicValNat 2 (modRatioOrder a b p₂)) with hlt | heq | hgt
  · exact (hcontra hp₁ hp₂ hlt).elim
  · exact heq
  · exact (hcontra hp₂ hp₁ hgt).elim

private lemma gcd_lcm_distrib_left {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Nat.gcd (Nat.lcm a b) c = Nat.lcm (Nat.gcd a c) (Nat.gcd b c) := by
  have hab : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  have hac : Nat.gcd a c ≠ 0 := Nat.gcd_ne_zero_left ha
  have hbc : Nat.gcd b c ≠ 0 := Nat.gcd_ne_zero_left hb
  refine Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left hab) (Nat.lcm_ne_zero hac hbc) fun p ↦ ?_
  simp only [Nat.factorization_gcd hab hc, Nat.factorization_lcm ha hb,
    Nat.factorization_lcm hac hbc, Nat.factorization_gcd ha hc, Nat.factorization_gcd hb hc,
    Finsupp.inf_apply, Finsupp.sup_apply]
  omega

private lemma gcd_finset_lcm_left {ι : Type*} (s : Finset ι) (m : ι → ℕ) {c : ℕ}
    (hm : ∀ i ∈ s, m i ≠ 0) (hc : c ≠ 0) :
    Nat.gcd (s.lcm m) c = s.lcm (fun i ↦ Nat.gcd (m i) c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t _ ih =>
    have hmx := hm x (Finset.mem_insert_self x t)
    have hmt : ∀ i ∈ t, m i ≠ 0 := fun i hi ↦ hm i (Finset.mem_insert_of_mem hi)
    have ht_lcm : t.lcm m ≠ 0 := fun h0 ↦ by
      obtain ⟨i, hi, hmi⟩ := Finset.lcm_eq_zero_iff.mp h0; exact hmt i hi hmi
    rw [Finset.lcm_insert, Finset.lcm_insert, lcm_eq_nat_lcm, lcm_eq_nat_lcm,
      gcd_lcm_distrib_left hmx ht_lcm hc, ih hmt]

private lemma exists_nat_modEq_finset {ι : Type*} (s : Finset ι) (r m : ι → ℕ)
    (hm : ∀ i ∈ s, 0 < m i)
    (hcompat : ∀ i ∈ s, ∀ j ∈ s, r i ≡ r j [MOD Nat.gcd (m i) (m j)]) :
    ∃ N : ℕ, ∀ i ∈ s, N ≡ r i [MOD m i] := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert x t _ ih =>
    have hmt : ∀ i ∈ t, 0 < m i := fun i hi ↦ hm i (Finset.mem_insert_of_mem hi)
    have hmx := hm x (Finset.mem_insert_self x t)
    obtain ⟨N₀, hN₀⟩ := ih hmt fun i hi j hj ↦
      hcompat i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have hcompat_x : N₀ ≡ r x [MOD Nat.gcd (t.lcm m) (m x)] := by
      rw [gcd_finset_lcm_left t m (fun i hi ↦ (hmt i hi).ne') hmx.ne', Nat.modEq_iff_dvd]
      refine Int.natCast_dvd.mpr (Finset.lcm_dvd fun i hi ↦ ?_)
      have h1 := (hN₀ i hi).of_dvd (Nat.gcd_dvd_left (m i) (m x))
      have h2 := hcompat i (Finset.mem_insert_of_mem hi) x (Finset.mem_insert_self x t)
      exact Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp (h1.trans h2))
    obtain ⟨N, hN_t, hN_x⟩ := Nat.chineseRemainder' hcompat_x
    refine ⟨N, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact hN_x
    · exact (hN_t.of_dvd (Finset.dvd_lcm hit)).trans (hN₀ i hit)

/-- Global congruence compatibility for odd integers: if `d` is odd and coprime to `a * b`, `T < k`,
`0 < α`, every prime factor `p` of `d` has `modRatioOrder a b (p ^ padicValNat p d) = 2 ^ α * w_p`
with `w_p` odd, `T ≡ 2 ^ (α - 1) (mod 2 ^ min(α, padicValNat 2 k))`, and
`gcd(k / 2 ^ padicValNat 2 k, lcm_p w_p) ∣ T`, then the system `N ≡ T (mod k)` and
`N ≡ R_p / 2 (mod R_p)` for all `p ∈ d.primeFactors` is simultaneously solvable in `ℤ`. -/
theorem exists_modEq_of_two_adic_conditions {a b : ℤ} {d T k α : ℕ}
    (hd_odd : Odd d) (hcop : IsCoprime (d : ℤ) (a * b)) (hT : T < k) (hα : 0 < α)
    (hord : ∀ p ∈ d.primeFactors, ∃ w : ℕ, Odd w ∧
      modRatioOrder a b (p ^ padicValNat p d) = 2 ^ α * w)
    (hT_two : T ≡ 2 ^ (α - 1) [MOD 2 ^ min α (padicValNat 2 k)])
    (hT_odd : Nat.gcd (k / 2 ^ padicValNat 2 k)
      (d.primeFactors.lcm (fun p ↦ modRatioOrder a b (p ^ padicValNat p d) / 2 ^ α)) ∣ T) :
    ∃ N : ℤ, N ≡ (T : ℤ) [ZMOD (k : ℤ)] ∧
      ∀ p ∈ d.primeFactors,
        N ≡ ((modRatioOrder a b (p ^ padicValNat p d) / 2 : ℕ) : ℤ)
          [ZMOD (modRatioOrder a b (p ^ padicValNat p d) : ℤ)] := by
  classical
  set S : Finset (Option ℕ) := insert none (d.primeFactors.image some)
  set r : Option ℕ → ℕ := fun | none => T | some p => modRatioOrder a b (p ^ padicValNat p d) / 2
  set m : Option ℕ → ℕ := fun | none => k | some p => modRatioOrder a b (p ^ padicValNat p d)
  have hm_pos : ∀ o ∈ S, 0 < m o := by
    intro o ho
    rcases Finset.mem_insert.mp ho with rfl | hp_img
    · exact Nat.zero_lt_of_lt hT
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp_img
      obtain ⟨hp_p, -, hp_hab, -⟩ := prime_mem_primeFactors_props hd_odd hcop hp
      exact modRatioOrder_prime_pow_pos hp_p hp_hab _
  have hlocal : ∀ p ∈ d.primeFactors, T ≡ m (some p) / 2 [MOD Nat.gcd k (m (some p))] := by
    intro p hp
    obtain ⟨hp_p, hp_odd, hp_hab, he⟩ := prime_mem_primeFactors_props hd_odd hcop hp
    obtain ⟨w, hw_odd, hw_eq⟩ := hord p hp
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hvR : padicValNat 2 (m (some p)) = α := by
      dsimp only [m]
      rw [hw_eq, padicValNat_mul (by positivity) (Odd.pos hw_odd).ne', Nat.padicValNat_def,
        multiplicity_pow_self two_ne_zero Nat.prime_two.prime.not_isUnit,
        padicValNat_eq_zero_of_not_dvd hw_odd.not_two_dvd_nat, add_zero]
    have hvp : padicValNat 2 (modRatioOrder a b p) = α := by
      rw [← padicValNat_two_modRatioOrder_prime_pow hp_p hp_odd hp_hab he, hvR]
    have hdiv_T : Nat.gcd (k / 2 ^ padicValNat 2 k) (m (some p) / 2 ^ α) ∣ T :=
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        ((Nat.gcd_dvd_right _ _).trans (Finset.dvd_lcm hp))).trans hT_odd
    have hmem := (prime_pow_mem_tkGoodIntegers_iff_exists_two_adic hp_p hp_odd hp_hab he hT).mpr
      ⟨α, hα, hvp, by rwa [min_comm], hdiv_T⟩
    exact ((prime_pow_mem_tkGoodIntegers_iff hp_p hp_odd hp_hab he hT).mp hmem).2
  have hpair : ∀ p ∈ d.primeFactors, ∀ q ∈ d.primeFactors,
      m (some p) / 2 ≡ m (some q) / 2 [MOD Nat.gcd (m (some p)) (m (some q))] := by
    intro p hp q hq
    obtain ⟨wp, hwp_odd, hwp_eq⟩ := hord p hp
    obtain ⟨wq, hwq_odd, hwq_eq⟩ := hord q hq
    set g := Nat.gcd wp wq
    have hgcd : Nat.gcd (m (some p)) (m (some q)) = 2 ^ α * g := by
      dsimp only [m]; rw [hwp_eq, hwq_eq, Nat.gcd_mul_left]
    rw [hgcd,
      show m (some p) / 2 = 2 ^ (α - 1) * wp by dsimp only [m]; rw [hwp_eq, half_two_pow_mul hα],
      show m (some q) / 2 = 2 ^ (α - 1) * wq by dsimp only [m]; rw [hwq_eq, half_two_pow_mul hα],
      Nat.modEq_iff_dvd]
    obtain ⟨up, hup⟩ : g ∣ wp := Nat.gcd_dvd_left wp wq
    obtain ⟨uq, huq⟩ : g ∣ wq := Nat.gcd_dvd_right wp wq
    obtain ⟨tp, rfl⟩ : Odd up := hwp_odd.of_dvd_nat ⟨g, by rw [hup, mul_comm]⟩
    obtain ⟨tq, rfl⟩ : Odd uq := hwq_odd.of_dvd_nat ⟨g, by rw [huq, mul_comm]⟩
    refine ⟨(tq : ℤ) - (tp : ℤ), ?_⟩
    rw [hup, huq, two_pow_eq_two_mul_pred hα]; push_cast; ring
  have hcompat : ∀ x ∈ S, ∀ y ∈ S, r x ≡ r y [MOD Nat.gcd (m x) (m y)] := by
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hx_img <;>
      rcases Finset.mem_insert.mp hy with rfl | hy_img
    · exact Nat.ModEq.refl _
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy_img; exact hlocal q hq
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx_img
      rw [Nat.gcd_comm]; exact (hlocal p hp).symm
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx_img
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy_img; exact hpair p hp q hq
  obtain ⟨N, hN⟩ := exists_nat_modEq_finset S r m hm_pos hcompat
  exact ⟨(N : ℤ), Int.natCast_modEq_iff.mpr (hN none (Finset.mem_insert_self _ _)),
    fun p hp ↦ Int.natCast_modEq_iff.mpr
      (hN (some p) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hp)))⟩

private lemma lcm_mul_left_nat (c a b : ℕ) : Nat.lcm (c * a) (c * b) = c * Nat.lcm a b := by
  rcases eq_or_ne c 0 with rfl | hc; · simp
  rcases eq_or_ne a 0 with rfl | ha; · simp
  have h1 := Nat.gcd_mul_lcm (c * a) (c * b)
  rw [Nat.gcd_mul_left] at h1
  have h3 : c * Nat.gcd a b * Nat.lcm (c * a) (c * b) =
      c * Nat.gcd a b * (c * Nat.lcm a b) := by
    calc c * Nat.gcd a b * Nat.lcm (c * a) (c * b) = c * a * (c * b) := h1
      _ = c * (c * (a * b)) := by ring
      _ = c * (c * (Nat.gcd a b * Nat.lcm a b)) := by rw [Nat.gcd_mul_lcm]
      _ = c * Nat.gcd a b * (c * Nat.lcm a b) := by ring
  exact Nat.eq_of_mul_eq_mul_left
    (Nat.mul_pos (Nat.pos_of_ne_zero hc) (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha))) h3

private lemma finset_lcm_mul_left {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (c : ℕ)
    (f : ι → ℕ) : s.lcm (fun i ↦ c * f i) = c * s.lcm f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert x t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp
    · rw [Finset.lcm_insert, Finset.lcm_insert, lcm_eq_nat_lcm, lcm_eq_nat_lcm,
        ih ht, lcm_mul_left_nat]

private lemma primePowerOrderLcm_div_two_pow {a b : ℤ} {d α : ℕ} (hS : d.primeFactors.Nonempty)
    (hd_odd : Odd d) (hcop : IsCoprime (d : ℤ) (a * b))
    (hval : ∀ p ∈ d.primeFactors, padicValNat 2 (modRatioOrder a b p) = α) :
    primePowerOrderLcm a b d / 2 ^ α =
      d.primeFactors.lcm (fun p ↦ modRatioOrder a b (p ^ padicValNat p d) / 2 ^ α) := by
  have hfac_all : ∀ p ∈ d.primeFactors, modRatioOrder a b (p ^ padicValNat p d) =
      2 ^ α * (modRatioOrder a b (p ^ padicValNat p d) / 2 ^ α) := fun p hp ↦ by
    obtain ⟨hp_p, hp_odd, hp_hab, he⟩ := prime_mem_primeFactors_props hd_odd hcop hp
    obtain ⟨hfac, -⟩ := odd_part_padicValNat_two (modRatioOrder_prime_pow_pos hp_p hp_hab _)
    rw [padicValNat_two_modRatioOrder_prime_pow hp_p hp_odd hp_hab he, hval p hp] at hfac
    exact hfac.symm
  rw [primePowerOrderLcm_def, Finset.lcm_congr rfl hfac_all, finset_lcm_mul_left hS,
    Nat.mul_div_right _ (by positivity)]

/-- Global `2`-adic characterization of odd `(T, k)`-good integers: for an odd integer `1 < d`
coprime to `a * b` and `T < k`, `d ∈ G_{(T, k)}(a, b)` if and only if there exists `0 < α` such
that `padicValNat 2 (modRatioOrder a b p) = α` for every prime `p ∣ d`,
`T ≡ 2 ^ (α - 1) (mod 2 ^ min(α, padicValNat 2 k))`, and
`gcd(k / 2 ^ padicValNat 2 k, primePowerOrderLcm a b d / 2 ^ α) ∣ T`. -/
theorem odd_mem_tkGoodIntegers_iff {a b : ℤ} {d T k : ℕ} (hd : 1 < d) (hd_odd : Odd d)
    (hcop : IsCoprime (d : ℤ) (a * b)) (hT : T < k) :
    d ∈ tkGoodIntegers a b T k ↔
      ∃ α : ℕ, 0 < α ∧
        (∀ p : ℕ, p.Prime → p ∣ d → padicValNat 2 (modRatioOrder a b p) = α) ∧
        T ≡ 2 ^ (α - 1) [MOD 2 ^ min α (padicValNat 2 k)] ∧
        Nat.gcd (k / 2 ^ padicValNat 2 k) (primePowerOrderLcm a b d / 2 ^ α) ∣ T := by
  have hd_ne : d ≠ 0 := by omega
  have hk_pos : 0 < k := by omega
  obtain ⟨p₀, hp₀_prime, hp₀_dvd⟩ := Nat.exists_prime_and_dvd hd.ne'
  have hp₀_mem : p₀ ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₀_prime, hp₀_dvd, hd_ne⟩
  have hS_ne : d.primeFactors.Nonempty := ⟨p₀, hp₀_mem⟩
  constructor
  · rintro ⟨-, s, hs_pos, hdvd⟩
    have hN_pos : 0 < k * s + T := by positivity
    have hpe_dvd : ∀ p ∈ d.primeFactors,
        ((p ^ padicValNat p d : ℕ) : ℤ) ∣ a ^ (k * s + T) + b ^ (k * s + T) := fun p _ ↦
      (Int.natCast_dvd_natCast.mpr
        (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p d)).trans hdvd
    have hpe_ord : ∀ p ∈ d.primeFactors,
        Even (modRatioOrder a b (p ^ padicValNat p d)) ∧
          (k * s + T : ℕ) ≡ modRatioOrder a b (p ^ padicValNat p d) / 2
            [MOD modRatioOrder a b (p ^ padicValNat p d)] := fun p hp ↦ by
      obtain ⟨hp_p, hp_odd, hp_hab, he⟩ := prime_mem_primeFactors_props hd_odd hcop hp
      exact (prime_pow_dvd_pow_add_pow_iff hp_p hp_odd he hp_hab hN_pos).mp (hpe_dvd p hp)
    obtain ⟨hp₀_p, hp₀_odd, hp₀_hab, he₀⟩ := prime_mem_primeFactors_props hd_odd hcop hp₀_mem
    obtain ⟨α, hα_pos, hα_p₀, hT_two, -⟩ :=
      (prime_pow_mem_tkGoodIntegers_iff_exists_two_adic hp₀_p hp₀_odd hp₀_hab he₀ hT).mp
        ⟨pow_pos hp₀_p.pos _, s, hs_pos, hpe_dvd p₀ hp₀_mem⟩
    have hα_mem : ∀ p ∈ d.primeFactors, padicValNat 2 (modRatioOrder a b p) = α := fun p hp ↦
      hα_p₀ ▸ padicValNat_two_modRatioOrder_eq_of_modEq hd_odd hcop
        (fun q hq ↦ (hpe_ord q hq).1)
        (fun q hq ↦ Int.natCast_modEq_iff.mpr (hpe_ord q hq).2) hp hp₀_mem
    refine ⟨α, hα_pos, fun p hp hpd ↦ hα_mem p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd_ne⟩),
      by rwa [min_comm], ?_⟩
    rw [primePowerOrderLcm_div_two_pow hS_ne hd_odd hcop hα_mem]
    obtain ⟨-, huk_odd⟩ := odd_part_padicValNat_two hk_pos
    have hw_ne : ∀ p ∈ d.primeFactors, modRatioOrder a b (p ^ padicValNat p d) / 2 ^ α ≠ 0 := by
      intro p hp
      obtain ⟨hp_p, hp_odd, hp_hab, he⟩ := prime_mem_primeFactors_props hd_odd hcop hp
      obtain ⟨-, hw_odd⟩ := odd_part_padicValNat_two (modRatioOrder_prime_pow_pos hp_p hp_hab _)
      rw [padicValNat_two_modRatioOrder_prime_pow hp_p hp_odd hp_hab he, hα_mem p hp] at hw_odd
      exact (Odd.pos hw_odd).ne'
    rw [Nat.gcd_comm, gcd_finset_lcm_left _ _ hw_ne (Odd.pos huk_odd).ne']
    refine Finset.lcm_dvd fun p hp ↦ ?_
    rw [Nat.gcd_comm]
    obtain ⟨hp_p, hp_odd, hp_hab, he⟩ := prime_mem_primeFactors_props hd_odd hcop hp
    obtain ⟨α', -, hα'_eq, -, hdiv'⟩ :=
      (prime_pow_mem_tkGoodIntegers_iff_exists_two_adic hp_p hp_odd hp_hab he hT).mp
        ⟨pow_pos hp_p.pos _, s, hs_pos, hpe_dvd p hp⟩
    rwa [← hα'_eq.symm.trans (hα_mem p hp)]
  · rintro ⟨α, hα_pos, hα_all, hT_two, hT_odd⟩
    have hα_mem : ∀ p ∈ d.primeFactors, padicValNat 2 (modRatioOrder a b p) = α :=
      fun p hp ↦ hα_all p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    have hord : ∀ p ∈ d.primeFactors, ∃ w : ℕ, Odd w ∧
        modRatioOrder a b (p ^ padicValNat p d) = 2 ^ α * w := fun p hp ↦ by
      obtain ⟨hp_p, hp_odd, hp_hab, he⟩ := prime_mem_primeFactors_props hd_odd hcop hp
      obtain ⟨hfac, hw_odd⟩ := odd_part_padicValNat_two (modRatioOrder_prime_pow_pos hp_p hp_hab _)
      rw [padicValNat_two_modRatioOrder_prime_pow hp_p hp_odd hp_hab he, hα_mem p hp] at hfac hw_odd
      exact ⟨_, hw_odd, hfac.symm⟩
    rw [primePowerOrderLcm_div_two_pow hS_ne hd_odd hcop hα_mem] at hT_odd
    obtain ⟨M, hM_k, hM_p⟩ :=
      exists_modEq_of_two_adic_conditions hd_odd hcop hT hα_pos hord hT_two hT_odd
    obtain ⟨s₀, hs₀⟩ : (k : ℤ) ∣ M - (T : ℤ) := hM_k.symm.dvd
    set L := primePowerOrderLcm a b d
    have hL_pos : 0 < L := Nat.pos_iff_ne_zero.mpr fun h0 ↦ by
      dsimp only [L] at h0; rw [primePowerOrderLcm_def, Finset.lcm_eq_zero_iff] at h0
      obtain ⟨p, hp, hp0⟩ := h0
      obtain ⟨hp_p, -, hp_hab, -⟩ := prime_mem_primeFactors_props hd_odd hcop hp
      exact (modRatioOrder_prime_pow_pos hp_p hp_hab _).ne' hp0
    obtain ⟨s, t, hs_pos, hs_cast⟩ := exists_pos_nat_eq_add_mul s₀ hL_pos
    have hN_pos : 0 < k * s + T := by positivity
    refine ⟨by omega, s, hs_pos, ?_⟩
    have hd_prod : d = ∏ p ∈ d.primeFactors, p ^ padicValNat p d := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hd_ne]
      exact Finset.prod_congr rfl fun p hp ↦ by
        rw [Nat.factorization_def d (Nat.prime_of_mem_primeFactors hp), ← Nat.padicValNat_def]
    have hcop_pair : Set.Pairwise (d.primeFactors : Set ℕ)
        (Function.onFun IsCoprime fun p ↦ ((p ^ padicValNat p d : ℕ) : ℤ)) :=
      fun p hp q hq hpq ↦ Nat.isCoprime_iff_coprime.mpr
        (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _)
    rw [hd_prod, Nat.cast_prod]
    refine Finset.prod_dvd_of_coprime hcop_pair fun p hp ↦ ?_
    obtain ⟨hp_p, hp_odd, hp_hab, he⟩ := prime_mem_primeFactors_props hd_odd hcop hp
    refine (prime_pow_dvd_pow_add_pow_iff hp_p hp_odd he hp_hab hN_pos).mpr ⟨?_, ?_⟩
    · obtain ⟨w, -, hw⟩ := hord p hp
      exact even_iff_two_dvd.mpr
        ⟨2 ^ (α - 1) * w, by rw [hw, two_pow_eq_two_mul_pred hα_pos, mul_assoc]⟩
    · rw [← Int.natCast_modEq_iff]
      obtain ⟨u, hu⟩ : (modRatioOrder a b (p ^ padicValNat p d) : ℤ) ∣ (L : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Finset.dvd_lcm hp)
      refine (Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨(k : ℤ) * u * (t : ℤ), ?_⟩)).trans (hM_p p hp)
      rw [Nat.cast_add, Nat.cast_mul, hs_cast]
      linear_combination -hs₀ + (k : ℤ) * (t : ℤ) * hu

/-- Characterization of odd classical good integers: for an odd integer `1 < d` coprime to `a * b`,
`d ∈ G(a, b)` if and only if there exists `0 < α` such that
`padicValNat 2 (modRatioOrder a b p) = α` for every prime `p ∣ d`. -/
theorem odd_mem_classicalGoodIntegers_iff {a b : ℤ} {d : ℕ} (hd : 1 < d) (hd_odd : Odd d)
    (hcop : IsCoprime (d : ℤ) (a * b)) :
    d ∈ classicalGoodIntegers a b ↔
      ∃ α : ℕ, 0 < α ∧ ∀ p : ℕ, p.Prime → p ∣ d → padicValNat 2 (modRatioOrder a b p) = α := by
  rw [← tkGoodIntegers_zero_one, odd_mem_tkGoodIntegers_iff hd hd_odd hcop Nat.one_pos]
  have hv1 : padicValNat 2 1 = 0 := padicValNat_eq_zero_of_not_dvd (by decide)
  simp [hv1, Nat.modEq_one]

/-! ### Section 2.5: Structure, cardinality, and symmetry of `oddMultMod` -/

private lemma mul_mod_eq_iff_modEq_div_gcd {k T x y : ℕ} (hT : T < k) :
    (x * T) % k = (y * T) % k ↔ x ≡ y [MOD k / Nat.gcd T k] := by
  set g := Nat.gcd T k
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right T (by omega)
  set m := k / g; set T' := T / g
  have hk_eq : k = m * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right T k)).symm
  have hT_eq : T = T' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left T k)).symm
  have hcop : Nat.Coprime T' m := Nat.coprime_div_gcd_div_gcd hg_pos
  change x * T ≡ y * T [MOD k] ↔ x ≡ y [MOD m]
  rw [Nat.modEq_iff_dvd, Nat.modEq_iff_dvd, hk_eq, hT_eq,
    show ((y * (T' * g) : ℕ) : ℤ) - ((x * (T' * g) : ℕ) : ℤ) =
      (((y : ℤ) - (x : ℤ)) * (T' : ℤ)) * (g : ℤ) by push_cast; ring,
    Nat.cast_mul, mul_dvd_mul_iff_right (by positivity)]
  exact ⟨(Nat.isCoprime_iff_coprime.mpr hcop.symm).dvd_of_dvd_mul_right,
    fun h ↦ dvd_mul_of_dvd_left h _⟩

/-- When `k / gcd(T, k)` is odd and `T < k`, `oddMultMod k T` equals the set of all multiples
`(i * T) % k` for `0 ≤ i < k / gcd(T, k)`. -/
theorem oddMultMod_of_odd_div_gcd {k T : ℕ} (hT : T < k) (hodd : Odd (k / Nat.gcd T k)) :
    oddMultMod k T = (Finset.range (k / Nat.gcd T k)).image (fun i ↦ (i * T) % k) := by
  set m := k / Nat.gcd T k
  ext x; rw [mem_oddMultMod_iff (by omega), Finset.mem_image]
  refine ⟨fun ⟨i, h⟩ ↦ ⟨(2 * i + 1) % m, Finset.mem_range.mpr (Nat.mod_lt _ (Odd.pos hodd)),
    h ▸ (mul_mod_eq_iff_modEq_div_gcd hT).mpr (Nat.mod_modEq (2 * i + 1) m)⟩, ?_⟩
  rintro ⟨j, -, rfl⟩
  obtain ⟨u, hm_eq⟩ := hodd
  rcases j.even_or_odd with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · refine ⟨q + u, ((mul_mod_eq_iff_modEq_div_gcd hT).mpr ?_).symm⟩
    rw [show 2 * (q + u) + 1 = q + q + m by rw [hm_eq]; ring, Nat.ModEq, Nat.add_mod_right]
  · exact ⟨q, rfl⟩

/-- When `k / gcd(T, k)` is odd and `T < k`, `oddMultMod k T` has cardinality `k / gcd(T, k)`. -/
theorem card_oddMultMod_of_odd_div_gcd {k T : ℕ} (hT : T < k) (hodd : Odd (k / Nat.gcd T k)) :
    (oddMultMod k T).card = k / Nat.gcd T k := by
  rw [oddMultMod_of_odd_div_gcd hT hodd, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  have hmod := (mul_mod_eq_iff_modEq_div_gcd hT).mp hij
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod

/-- When `k / gcd(T, k)` is even and `T < k`, `oddMultMod k T` equals the image of
`0 ≤ i < k / (2 * gcd(T, k))` under `i ↦ ((2 * i + 1) * T) % k`. -/
theorem oddMultMod_of_even_div_gcd {k T : ℕ} (hT : T < k) (heven : Even (k / Nat.gcd T k)) :
    oddMultMod k T =
      (Finset.range (k / (2 * Nat.gcd T k))).image (fun i ↦ ((2 * i + 1) * T) % k) := by
  have hk_pos : 0 < k := by omega
  set g := Nat.gcd T k; set m := k / g
  have hm_pos : 0 < m :=
    Nat.div_pos (Nat.le_of_dvd hk_pos (Nat.gcd_dvd_right T k)) (Nat.gcd_pos_of_pos_right T hk_pos)
  obtain ⟨h, hm_eq⟩ := even_iff_two_dvd.mp heven
  have hh_pos : 0 < h := by omega
  have hh_eq : k / (2 * g) = h := by
    rw [mul_comm 2 g, ← Nat.div_div_eq_div_mul]; change m / 2 = h; omega
  rw [hh_eq]; ext x; rw [mem_oddMultMod_iff hk_pos, Finset.mem_image]
  refine ⟨?_, fun ⟨i, _, h⟩ ↦ ⟨i, h.symm⟩⟩
  rintro ⟨i, rfl⟩
  refine ⟨i % h, Finset.mem_range.mpr (Nat.mod_lt i hh_pos),
    (mul_mod_eq_iff_modEq_div_gcd hT).mpr ?_⟩
  have hcalc : 2 * i + 1 = (2 * (i % h) + 1) + m * (i / h) := by
    conv_lhs => rw [(Nat.div_add_mod i h).symm]
    rw [hm_eq]; ring
  rw [Nat.ModEq]; conv_rhs => rw [hcalc, Nat.add_mul_mod_self_left]

/-- When `k / gcd(T, k)` is even and `T < k`, `oddMultMod k T` has cardinality
`k / (2 * gcd(T, k))`. -/
theorem card_oddMultMod_of_even_div_gcd {k T : ℕ} (hT : T < k) (heven : Even (k / Nat.gcd T k)) :
    (oddMultMod k T).card = k / (2 * Nat.gcd T k) := by
  set g := Nat.gcd T k; set m := k / g
  obtain ⟨h, hm_eq⟩ := even_iff_two_dvd.mp heven
  have hh_eq : k / (2 * g) = h := by
    rw [mul_comm 2 g, ← Nat.div_div_eq_div_mul]; change m / 2 = h; omega
  rw [oddMultMod_of_even_div_gcd hT heven, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range, hh_eq] at hi hj
  have hmod : (2 * i + 1) % m = (2 * j + 1) % m := (mul_mod_eq_iff_modEq_div_gcd hT).mp hij
  rw [hm_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega

/-- Closed-form cardinality of `oddMultMod k T` for `T < k`:
`(oddMultMod k T).card = k / gcd(k, 2 * gcd(T, k))`. -/
theorem card_oddMultMod {k T : ℕ} (hT : T < k) :
    (oddMultMod k T).card = k / Nat.gcd k (2 * Nat.gcd T k) := by
  set g := Nat.gcd T k; set m := k / g
  have hgcd : Nat.gcd k (2 * g) = Nat.gcd m 2 * g := by
    conv_lhs => rw [(Nat.div_mul_cancel (Nat.gcd_dvd_right T k)).symm]
    exact Nat.gcd_mul_right m g 2
  rcases m.even_or_odd with heven | hodd
  · rw [card_oddMultMod_of_even_div_gcd hT heven, hgcd,
      Nat.gcd_eq_right (even_iff_two_dvd.mp heven)]
  · rw [card_oddMultMod_of_odd_div_gcd hT hodd, hgcd,
      (hodd.coprime_two_right).gcd_eq_one, one_mul]

/-- Reflection symmetry of `oddMultMod`: for `T < k`, `oddMultMod k T = oddMultMod k (k - T)`. -/
theorem oddMultMod_sub_self {k T : ℕ} (hT : T < k) :
    oddMultMod k T = oddMultMod k (k - T) := by
  have hsymm : ∀ i < k, ((2 * (k - 1 - i) + 1) * (k - T)) % k = ((2 * i + 1) * T) % k := by
    intro i hi
    change (2 * (k - 1 - i) + 1) * (k - T) ≡ (2 * i + 1) * T [MOD k]
    rw [Nat.modEq_iff_dvd]
    refine ⟨-(2 * (k : ℤ) - 2 * (T : ℤ) - (2 * (i : ℤ) + 1)), ?_⟩
    have hj : ((2 * (k - 1 - i) + 1 : ℕ) : ℤ) = 2 * (k : ℤ) - (2 * (i : ℤ) + 1) := by omega
    rw [Nat.cast_mul, Nat.cast_mul, hj, Nat.cast_sub hT.le]; push_cast; ring
  ext x; simp only [oddMultMod_def, Finset.mem_image, Finset.mem_range]
  refine ⟨fun ⟨i, hi, h⟩ ↦ ⟨k - 1 - i, by omega, h ▸ hsymm i hi⟩, fun ⟨j, hj, h⟩ ↦
    ⟨k - 1 - j, by omega, ?_⟩⟩
  have hs := (hsymm (k - 1 - j) (by omega)).symm
  rw [show k - 1 - (k - 1 - j) = j by omega] at hs
  exact h ▸ hs

end Papers.arxiv_2605_27933
