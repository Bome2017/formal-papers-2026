module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, Jaeho Lee, "N-ary groups of
   panmagic permutations from the Post coset theorem", arXiv:2606.23735,
   https://arxiv.org/abs/2606.23735, DOI: https://doi.org/10.1016/j.disc.2025.114467. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23735.SquareRoots

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Modular Multiplicative Orders, Odd-Order Dichotomies, and Prime-Square Lifts

This module formalizes the modular multiplicative-order machinery and cycle-length order results
from Section 8 (`\label{CycAffPan}`) of Sergiy Koshkin and Jaeho Lee, *$N$-ary groups of panmagic
permutations from the Post coset theorem* (`arXiv:2606.23735`):
1. **Divisor reduction, coprime LCM, and prime-power order laws**: comparison of
   `orderOf ((a : ZMod n).val : ZMod d)` with `ZMod.unitsMap`, divisibility monotonicity, Chinese
   Remainder Theorem LCM decomposition, and prime-power order formulas
   $\mathrm{ord}_{p^\alpha}(x) = p^j \cdot \mathrm{ord}_p(x)$ ($j \le \alpha - 1$).
2. **Multiplicative orders of $a$ and $-a$ versus $a^2$ (`\label{ord+-a}`)**: the even-order law
   $\mathrm{ord}_n(a) = \mathrm{ord}_n(-a) = 2\mathrm{ord}_n(a^2)$, the composite counterexample
   $n = 77, a = 3$ to the unguarded odd-order $\{a, -a\}$ dichotomy, and both sharp repairs over
   $\sqrt{1}_n$ and when $\sqrt{1}_n = \{1, -1\}$ (including odd prime powers).
3. **Maximal odd-order Hall divisors and $p^2$ arithmetic-progression lifts**: `\label{ordaevenodd}`
   and `\label{q2orders}`.

## Main declarations

- `Papers.«arxiv-2606.23735».orderOf_val_cast_eq_orderOf_unitsMap`,
  `Papers.«arxiv-2606.23735».orderOf_val_cast_dvd_of_dvd`,
  `Papers.«arxiv-2606.23735».orderOf_mul_modulus_of_coprime`,
  `Papers.«arxiv-2606.23735».orderOf_val_cast_mul_of_coprime`,
  `Papers.«arxiv-2606.23735».orderOf_prime_pow_eq_pow_mul_orderOf`,
  `Papers.«arxiv-2606.23735».orderOf_val_cast_prime_pow_eq_pow_mul`.
- `Papers.«arxiv-2606.23735».orderOf_eq_two_mul_and_neg_of_even_orderOf_sq`,
  `Papers.«arxiv-2606.23735».erratumMod77Unit`,
  `Papers.«arxiv-2606.23735».not_odd_orderOf_sq_pm_dichotomy_77`,
  `Papers.«arxiv-2606.23735».orderOf_mul_of_mem_unitSqrtOne_of_odd_orderOf_sq`,
  `Papers.«arxiv-2606.23735».existsUnique_mem_unitSqrtOne_orderOf_mul_eq_of_odd_orderOf_sq`,
  `Papers.«arxiv-2606.23735».exists_mem_unitSqrtOne_orderOf_mul_eq_two_mul_of_odd_orderOf_sq`,
  `Papers.«arxiv-2606.23735».orderOf_or_neg_of_odd_orderOf_sq`,
  `Papers.«arxiv-2606.23735».orderOf_or_neg_of_odd_orderOf_sq_prime_pow`.
- `Papers.«arxiv-2606.23735».exists_max_dvd_odd_orderOf`,
  `Papers.«arxiv-2606.23735».forall_dvd_even_orderOf_iff_forall_primeFactors`,
  `Papers.«arxiv-2606.23735».existsUnique_mod_orderOf_add_mul_sq_eq`.

## Source correspondence

- `CompPanMag.tex` (`arXiv:2606.23735`), Section 8
  (`\label{CycAffPan}`):
  - Divisor, coprime, and prime-power order properties (lines 535–545):
    `orderOf_val_cast_eq_orderOf_unitsMap`, `orderOf_val_cast_dvd_of_dvd`,
    `orderOf_mul_modulus_of_coprime`, `orderOf_val_cast_mul_of_coprime`,
    `orderOf_prime_pow_eq_pow_mul_orderOf`, `orderOf_val_cast_prime_pow_eq_pow_mul`.
  - `\label{ord+-a}` (lines 523–534): `orderOf_eq_two_mul_and_neg_of_even_orderOf_sq`,
    `erratumMod77Unit`, `erratumMod77_polya`, `isUnit_erratumMod77Unit_sub_and_add_one`,
    `orderOf_erratumMod77Unit_sq`, `odd_orderOf_erratumMod77Unit_sq`, `orderOf_erratumMod77Unit`,
    `orderOf_neg_erratumMod77Unit`, `not_odd_orderOf_sq_pm_dichotomy_77`,
    `pow_orderOf_sq_mem_unitSqrtOne`, `orderOf_mul_of_mem_unitSqrtOne_of_odd_orderOf_sq`,
    `existsUnique_mem_unitSqrtOne_orderOf_mul_eq_of_odd_orderOf_sq`,
    `neg_pow_orderOf_sq_mem_and_ne`,
    `exists_mem_unitSqrtOne_orderOf_mul_eq_two_mul_of_odd_orderOf_sq`,
    `orderOf_or_neg_of_odd_orderOf_sq`, `orderOf_or_neg_of_odd_orderOf_sq_prime_pow`.
  - `\label{ordaevenodd}` (lines 545–555): `exists_max_dvd_odd_orderOf`,
    `forall_dvd_even_orderOf_iff_forall_primeFactors`.
  - `\label{q2orders}` (lines 589–601): `existsUnique_mod_orderOf_add_mul_sq_eq`.

## Formalization notes

- **Section 8.2, Lemma 4 (`CompPanMag.tex`, lines 523–534, `arXiv:2606.23735`)**: The
  second sentence states that whenever $\mathrm{ord}_n(a^2)$ is odd, one of $\mathrm{ord}_n(-a)$
  and $\mathrm{ord}_n(a)$ equals $\mathrm{ord}_n(a^2)$ and the other equals
  $2\mathrm{ord}_n(a^2)$, implicitly treating $a^{\mathrm{ord}_n(a^2)} \in \sqrt{1}_n$ as $\pm 1$.
  At $n = 77 = 7 \cdot 11$ ($1 < 77$, $2 \nmid 77$, $3 \nmid 77$) with panmagic unit
  $a = 3 \in (\mathbb{Z}/77\mathbb{Z})^\times$, $\mathrm{ord}_{77}(a^2) = 15$ is odd, while
  $3^{15} \equiv 34 \not\equiv \pm 1 \pmod{77}$ so
  $\mathrm{ord}_{77}(3) = \mathrm{ord}_{77}(-3) = 30$ (`not_odd_orderOf_sq_pm_dichotomy_77`). Both
  sharp repairs are formalized: over $\sqrt{1}_n$, $\varepsilon_0 = a^{\mathrm{ord}_n(a^2)}$ is the
  unique $\varepsilon \in \sqrt{1}_n$ with $\mathrm{ord}_n(\varepsilon a) = \mathrm{ord}_n(a^2)$
  while every $\varepsilon \in \sqrt{1}_n \setminus \{\varepsilon_0\}$ (nonempty for $n \ge 3$)
  satisfies $\mathrm{ord}_n(\varepsilon a) = 2\mathrm{ord}_n(a^2)$; and when $n \ge 3$ and
  $\sqrt{1}_n = \{1, -1\}$ (in particular for odd prime powers), the $\{a, -a\}$ dichotomy holds.
-/

public section

namespace Papers.arxiv_2606_23735

private lemma mulEquiv_orderOf_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H) (x : G) :
    orderOf (e x) = orderOf x :=
  orderOf_injective e.toMonoidHom e.injective x

private lemma orderOf_coe_units {R : Type*} [Monoid R] (u : Rˣ) : orderOf (u : R) = orderOf u := by
  rw [← Units.coeHom_apply]; exact orderOf_injective (Units.coeHom R) Units.val_injective u

private lemma castHom_eq_val_cast {d n : ℕ} [NeZero n] (hd : d ∣ n) (x : ZMod n) :
    ZMod.castHom hd (ZMod d) x = (x.val : ZMod d) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  simp

private lemma coe_unitsMap_eq_val_cast {d n : ℕ} [NeZero n] (hd : d ∣ n) (a : (ZMod n)ˣ) :
    ((ZMod.unitsMap hd a : (ZMod d)ˣ) : ZMod d) = ((a : ZMod n).val : ZMod d) := by
  rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, castHom_eq_val_cast]

private lemma prod_primeFactors_pow_factorization {d : ℕ} (hd : d ≠ 0) :
    ∏ p ∈ d.primeFactors, p ^ d.factorization p = d := by
  rw [← Nat.support_factorization]; exact Nat.prod_factorization_pow_eq_self hd

private lemma factorization_ne_zero_of_mem_primeFactors {n p : ℕ} (hp : p ∈ n.primeFactors) :
    n.factorization p ≠ 0 := by
  obtain ⟨hprime, hdvd, hn0⟩ := Nat.mem_primeFactors.mp hp
  have := (hprime.dvd_iff_one_le_factorization hn0).mp hdvd; omega

private lemma neg_one_ne_one_units {n : ℕ} (hn : 3 ≤ n) : (-1 : (ZMod n)ˣ) ≠ 1 := by
  intro h
  have hval : (-1 : ZMod n) = 1 := congr_arg Units.val h
  have h20 : (2 : ZMod n) = 0 := by
    calc (2 : ZMod n) = 1 + 1 := by ring
      _ = -1 + 1 := by nth_rw 1 [← hval]
      _ = 0 := neg_add_cancel 1
  have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 n).mp h20); omega

/-! ### Modular multiplicative-order reduction and prime-power formulas -/

/-- For $a \in (\mathbb{Z}/n\mathbb{Z})^\times$ ($n \neq 0$) and $d \mid n$, the multiplicative
order of $((a : \mathbb{Z}/n\mathbb{Z}).\mathrm{val} : \mathbb{Z}/d\mathbb{Z})$ equals
`orderOf (ZMod.unitsMap hd a)`. -/
theorem orderOf_val_cast_eq_orderOf_unitsMap {d n : ℕ} [NeZero n] (hd : d ∣ n) (a : (ZMod n)ˣ) :
    orderOf ((a : ZMod n).val : ZMod d) = orderOf (ZMod.unitsMap hd a) := by
  rw [← coe_unitsMap_eq_val_cast hd a, orderOf_coe_units]

/-- For $d' \mid d \mid n$ ($n \neq 0$) and $a \in (\mathbb{Z}/n\mathbb{Z})^\times$,
$\mathrm{ord}_{d'}(a) \mid \mathrm{ord}_d(a)$. -/
theorem orderOf_val_cast_dvd_of_dvd {d' d n : ℕ} [NeZero n] (h1 : d' ∣ d) (h2 : d ∣ n)
    (a : (ZMod n)ˣ) :
    orderOf ((a : ZMod n).val : ZMod d') ∣ orderOf ((a : ZMod n).val : ZMod d) := by
  rw [orderOf_val_cast_eq_orderOf_unitsMap (dvd_trans h1 h2),
    orderOf_val_cast_eq_orderOf_unitsMap h2, ← ZMod.unitsMap_comp h1 h2]
  exact orderOf_map_dvd (ZMod.unitsMap h1) (ZMod.unitsMap h2 a)

/-- For coprime $k, l$ and $x \in (\mathbb{Z}/(kl)\mathbb{Z})^\times$,
$\mathrm{ord}_{kl}(x) = \mathrm{lcm}(\mathrm{ord}_k(x), \mathrm{ord}_l(x))$. -/
theorem orderOf_mul_modulus_of_coprime {k l : ℕ} (hkl : k.Coprime l) (x : (ZMod (k * l))ˣ) :
    orderOf x =
      Nat.lcm (orderOf (ZMod.unitsMap (dvd_mul_right k l) x))
        (orderOf (ZMod.unitsMap (dvd_mul_left l k) x)) := by
  let cr : ZMod (k * l) ≃+* ZMod k × ZMod l := ZMod.chineseRemainder hkl
  let eu : (ZMod (k * l))ˣ ≃* (ZMod k)ˣ × (ZMod l)ˣ :=
    (Units.mapEquiv cr.toMulEquiv).trans MulEquiv.prodUnits
  have h1 : (RingHom.fst (ZMod k) (ZMod l)).comp cr.toRingHom =
      ZMod.castHom (dvd_mul_right k l) (ZMod k) := Subsingleton.elim _ _
  have h2 : (RingHom.snd (ZMod k) (ZMod l)).comp cr.toRingHom =
      ZMod.castHom (dvd_mul_left l k) (ZMod l) := Subsingleton.elim _ _
  have heu : eu x = (ZMod.unitsMap (dvd_mul_right k l) x, ZMod.unitsMap (dvd_mul_left l k) x) :=
    Prod.ext (Units.ext (DFunLike.congr_fun h1 (x : ZMod (k * l))))
      (Units.ext (DFunLike.congr_fun h2 (x : ZMod (k * l))))
  rw [← mulEquiv_orderOf_eq eu x, heu]
  exact Prod.orderOf_mk

/-- For coprime $k, l$ with $k l \mid n$ ($n \neq 0$) and $a \in (\mathbb{Z}/n\mathbb{Z})^\times$,
$\mathrm{ord}_{kl}(a) = \mathrm{lcm}(\mathrm{ord}_k(a), \mathrm{ord}_l(a))$. -/
theorem orderOf_val_cast_mul_of_coprime {k l n : ℕ} [NeZero n] (hkl : k.Coprime l)
    (hdiv : k * l ∣ n) (a : (ZMod n)ˣ) :
    orderOf ((a : ZMod n).val : ZMod (k * l)) =
      Nat.lcm (orderOf ((a : ZMod n).val : ZMod k)) (orderOf ((a : ZMod n).val : ZMod l)) := by
  rw [orderOf_val_cast_eq_orderOf_unitsMap hdiv,
    orderOf_val_cast_eq_orderOf_unitsMap (dvd_trans (dvd_mul_right k l) hdiv),
    orderOf_val_cast_eq_orderOf_unitsMap (dvd_trans (dvd_mul_left l k) hdiv),
    orderOf_mul_modulus_of_coprime hkl (ZMod.unitsMap hdiv a),
    ← MonoidHom.comp_apply, ZMod.unitsMap_comp, ← MonoidHom.comp_apply, ZMod.unitsMap_comp]

/-- For prime $p$, $\alpha \neq 0$, and $x \in (\mathbb{Z}/p^\alpha\mathbb{Z})^\times$, there
exists $j \le \alpha - 1$ such that $\mathrm{ord}_{p^\alpha}(x) = p^j \cdot \mathrm{ord}_p(x)$. -/
theorem orderOf_prime_pow_eq_pow_mul_orderOf {p α : ℕ} (hp : p.Prime) (hα : α ≠ 0)
    (x : (ZMod (p ^ α))ˣ) :
    ∃ j ≤ α - 1, orderOf x = p ^ j * orderOf (ZMod.unitsMap (dvd_pow_self p hα) x) := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let f := ZMod.unitsMap (dvd_pow_self p hα)
  have hcard_ker : Nat.card f.ker = p ^ (α - 1) := by
    have hmul := Subgroup.card_mul_index f.ker
    have hidx : f.ker.index = Nat.card (ZMod p)ˣ := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr
        (QuotientGroup.quotientKerEquivOfSurjective f (ZMod.unitsMap_surjective _)).toEquiv
    have hc1 : Nat.card (ZMod (p ^ α))ˣ = p ^ (α - 1) * (p - 1) := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime_pow hp (Nat.pos_of_ne_zero hα)]
    have hc2 : Nat.card (ZMod p)ˣ = p - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
    rw [hidx, hc1, hc2] at hmul
    exact Nat.mul_right_cancel (Nat.sub_pos_of_lt hp.one_lt) hmul
  set s := orderOf (f x)
  have hs_dvd : s ∣ orderOf x := orderOf_map_dvd f x
  let y : f.ker := ⟨x ^ s, by rw [MonoidHom.mem_ker, map_pow, pow_orderOf_eq_one]⟩
  have hord_ker : orderOf (x ^ s) ∣ p ^ (α - 1) := by
    change orderOf (y : (ZMod (p ^ α))ˣ) ∣ p ^ (α - 1)
    rw [← hcard_ker, Subgroup.orderOf_coe y]; exact orderOf_dvd_natCard y
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp hord_ker
  rw [orderOf_pow_of_dvd (orderOf_pos (f x)).ne' hs_dvd] at hj_eq
  exact ⟨j, hj_le, (Nat.div_eq_iff_eq_mul_left (orderOf_pos (f x)) hs_dvd).mp hj_eq⟩

/-- For prime $p$, $\alpha \neq 0$ with $p^\alpha \mid n$ ($n \neq 0$), and
$a \in (\mathbb{Z}/n\mathbb{Z})^\times$, there exists $j \le \alpha - 1$ such that
$\mathrm{ord}_{p^\alpha}(a) = p^j \cdot \mathrm{ord}_p(a)$. -/
theorem orderOf_val_cast_prime_pow_eq_pow_mul {p α n : ℕ} [NeZero n] (hp : p.Prime) (hα : α ≠ 0)
    (hd : p ^ α ∣ n) (a : (ZMod n)ˣ) :
    ∃ j ≤ α - 1,
      orderOf ((a : ZMod n).val : ZMod (p ^ α)) =
        p ^ j * orderOf ((a : ZMod n).val : ZMod p) := by
  rw [orderOf_val_cast_eq_orderOf_unitsMap hd,
    orderOf_val_cast_eq_orderOf_unitsMap (dvd_trans (dvd_pow_self p hα) hd)]
  obtain ⟨j, hj_le, hj_eq⟩ := orderOf_prime_pow_eq_pow_mul_orderOf hp hα (ZMod.unitsMap hd a)
  exact ⟨j, hj_le, by rwa [← MonoidHom.comp_apply, ZMod.unitsMap_comp] at hj_eq⟩

/-! ### Multiplicative orders of $a$ and $-a$ versus $a^2$, and the $n = 77$ counterexample -/

private lemma orderOf_eq_two_mul_of_even_orderOf_sq_group {G : Type*} [Group G]
    {x : G} (h : Even (orderOf (x ^ 2))) :
    orderOf x = 2 * orderOf (x ^ 2) := by
  have heven : Even (orderOf x) := by
    by_contra hnot
    have hodd : Odd (orderOf x) := Nat.not_even_iff_odd.mp hnot
    rw [hodd.coprime_two_right.orderOf_pow] at h
    exact Nat.not_even_iff_odd.mpr hodd h
  have h2dvd : 2 ∣ orderOf x := even_iff_two_dvd.mp heven
  rw [orderOf_pow_of_dvd (by decide : 2 ≠ 0) h2dvd]
  exact (Nat.mul_div_cancel' h2dvd).symm

/-- Whenever $\mathrm{ord}_n(a^2)$ is even for $a \in (\mathbb{Z}/n\mathbb{Z})^\times$, both $a$
and $-a$ have multiplicative order $2 \cdot \mathrm{ord}_n(a^2)$. -/
theorem orderOf_eq_two_mul_and_neg_of_even_orderOf_sq {n : ℕ} {a : (ZMod n)ˣ}
    (h : Even (orderOf (a ^ 2))) :
    orderOf a = 2 * orderOf (a ^ 2) ∧ orderOf (-a) = 2 * orderOf (a ^ 2) := by
  refine ⟨orderOf_eq_two_mul_of_even_orderOf_sq_group h, ?_⟩
  have hneg_sq : (-a) ^ 2 = a ^ 2 := by simp
  simpa [hneg_sq] using orderOf_eq_two_mul_of_even_orderOf_sq_group (x := -a) (hneg_sq ▸ h)

/-- The unit $a = 3 \in (\mathbb{Z}/77\mathbb{Z})^\times$ modulo $77 = 7 \cdot 11$, serving as a
counterexample to the unguarded odd-order $\{a, -a\}$ dichotomy. -/
def erratumMod77Unit : (ZMod 77)ˣ := ZMod.unitOfCoprime 3 (by decide)

lemma erratumMod77Unit_def : erratumMod77Unit = ZMod.unitOfCoprime 3 (by decide) := by rfl

@[simp, grind =]
lemma coe_erratumMod77Unit : (erratumMod77Unit : ZMod 77) = 3 := by rfl

/-- The modulus $77$ satisfies $1 < 77$, $2 \nmid 77$, and $3 \nmid 77$. -/
theorem erratumMod77_polya : 1 < 77 ∧ ¬ 2 ∣ 77 ∧ ¬ 3 ∣ 77 := by decide

/-- Both $a - 1 = 2$ and $a + 1 = 4$ are units in $\mathbb{Z}/77\mathbb{Z}$ for
`a = erratumMod77Unit`. -/
theorem isUnit_erratumMod77Unit_sub_and_add_one :
    IsUnit ((erratumMod77Unit : ZMod 77) - 1) ∧
      IsUnit ((erratumMod77Unit : ZMod 77) + 1) :=
  ⟨⟨ZMod.unitOfCoprime 2 (by decide), by decide⟩, ⟨ZMod.unitOfCoprime 4 (by decide), by decide⟩⟩

/-- `erratumMod77Unit ^ 2` ($9 \bmod 77$) has multiplicative order $15$. -/
theorem orderOf_erratumMod77Unit_sq : orderOf (erratumMod77Unit ^ 2) = 15 :=
  orderOf_eq_of_pow_and_pow_div_prime (by decide) fun p hp hdvd ↦ by
    have := Nat.le_of_dvd (by decide) hdvd; interval_cases p <;> revert hp hdvd <;> decide

/-- `erratumMod77Unit ^ 2` has odd multiplicative order ($15$) modulo $77$. -/
theorem odd_orderOf_erratumMod77Unit_sq : Odd (orderOf (erratumMod77Unit ^ 2)) := by
  rw [orderOf_erratumMod77Unit_sq]; decide

/-- `erratumMod77Unit` ($3 \bmod 77$) has multiplicative order $30$. -/
theorem orderOf_erratumMod77Unit : orderOf erratumMod77Unit = 30 :=
  orderOf_eq_of_pow_and_pow_div_prime (by decide) fun p hp hdvd ↦ by
    have := Nat.le_of_dvd (by decide) hdvd; interval_cases p <;> revert hp hdvd <;> decide

/-- `-erratumMod77Unit` ($-3 \bmod 77$) has multiplicative order $30$. -/
theorem orderOf_neg_erratumMod77Unit : orderOf (-erratumMod77Unit) = 30 :=
  orderOf_eq_of_pow_and_pow_div_prime (by decide) fun p hp hdvd ↦ by
    have := Nat.le_of_dvd (by decide) hdvd; interval_cases p <;> revert hp hdvd <;> decide

/-- Counterexample to the unguarded odd-order $\{a, -a\}$ dichotomy at $n = 77, a = 3$: although
$\mathrm{ord}_{77}(a^2) = 15$ is odd, both $\mathrm{ord}_{77}(a)$ and $\mathrm{ord}_{77}(-a)$
equal $30 = 2 \cdot \mathrm{ord}_{77}(a^2)$. -/
theorem not_odd_orderOf_sq_pm_dichotomy_77 :
    ¬ ((orderOf erratumMod77Unit = orderOf (erratumMod77Unit ^ 2) ∧
          orderOf (-erratumMod77Unit) = 2 * orderOf (erratumMod77Unit ^ 2)) ∨
        (orderOf (-erratumMod77Unit) = orderOf (erratumMod77Unit ^ 2) ∧
          orderOf erratumMod77Unit = 2 * orderOf (erratumMod77Unit ^ 2))) := by
  rw [orderOf_erratumMod77Unit_sq, orderOf_erratumMod77Unit, orderOf_neg_erratumMod77Unit]; omega

/-- For $a \in (\mathbb{Z}/n\mathbb{Z})^\times$, $a^{\mathrm{ord}_n(a^2)} \in \sqrt{1}_n$. -/
theorem pow_orderOf_sq_mem_unitSqrtOne {n : ℕ} (a : (ZMod n)ˣ) :
    a ^ orderOf (a ^ 2) ∈ unitSqrtOne n := by
  rw [mem_unitSqrtOne_iff, ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one]

/-- Sharp subgroup dichotomy for odd $\mathrm{ord}_n(a^2)$: for $\varepsilon \in \sqrt{1}_n$,
$\mathrm{ord}_n(\varepsilon a) = \mathrm{ord}_n(a^2)$ if $\varepsilon = a^{\mathrm{ord}_n(a^2)}$
and $\mathrm{ord}_n(\varepsilon a) = 2 \cdot \mathrm{ord}_n(a^2)$ otherwise. -/
theorem orderOf_mul_of_mem_unitSqrtOne_of_odd_orderOf_sq {n : ℕ} {a ε : (ZMod n)ˣ}
    (hε : ε ∈ unitSqrtOne n) (hodd : Odd (orderOf (a ^ 2))) :
    (ε = a ^ orderOf (a ^ 2) → orderOf (ε * a) = orderOf (a ^ 2)) ∧
      (ε ≠ a ^ orderOf (a ^ 2) → orderOf (ε * a) = 2 * orderOf (a ^ 2)) := by
  set m := orderOf (a ^ 2)
  have hε2 : ε ^ 2 = 1 := mem_unitSqrtOne_iff.mp hε
  have hmul_sq : (ε * a) ^ 2 = a ^ 2 := by rw [mul_pow, hε2, one_mul]
  have hε_pow : ε ^ m = ε := by
    obtain ⟨k, hk⟩ := hodd; rw [hk, pow_add, pow_mul, hε2, one_pow, one_mul, pow_one]
  have hpow_m : (ε * a) ^ m = ε * a ^ m := by rw [mul_pow, hε_pow]
  refine ⟨fun h_eq ↦ Nat.dvd_antisymm ?_ ?_, fun h_ne ↦ ?_⟩
  · refine orderOf_dvd_of_pow_eq_one ?_
    rw [hpow_m, h_eq, ← pow_add, ← two_mul, pow_mul]; exact pow_orderOf_eq_one (a ^ 2)
  · dsimp [m]; rw [← hmul_sq]; exact orderOf_pow_dvd 2
  · have hpow_ne : (ε * a) ^ m ≠ 1 := by
      rw [hpow_m]; intro h1; apply h_ne
      calc ε = ε * (ε * a ^ m) := by rw [h1, mul_one]
        _ = ε ^ 2 * a ^ m := by rw [← mul_assoc, ← sq]
        _ = a ^ m := by rw [hε2, one_mul]
    have hnot_odd : ¬ Odd (orderOf (ε * a)) := fun hodd_mul ↦ by
      have h_eq_m : m = orderOf (ε * a) := by
        dsimp [m]; rw [← hmul_sq, hodd_mul.coprime_two_right.orderOf_pow]
      exact hpow_ne (h_eq_m ▸ pow_orderOf_eq_one (ε * a))
    have h2dvd : 2 ∣ orderOf (ε * a) := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot_odd)
    have hm_div : m = orderOf (ε * a) / 2 := by
      dsimp [m]; rw [← hmul_sq, orderOf_pow_of_dvd (by decide : 2 ≠ 0) h2dvd]
    rw [hm_div]; exact (Nat.mul_div_cancel' h2dvd).symm

/-- Whenever $\mathrm{ord}_n(a^2)$ is odd, $\varepsilon = a^{\mathrm{ord}_n(a^2)}$ is the unique
$\varepsilon \in \sqrt{1}_n$ satisfying $\mathrm{ord}_n(\varepsilon a) = \mathrm{ord}_n(a^2)$. -/
theorem existsUnique_mem_unitSqrtOne_orderOf_mul_eq_of_odd_orderOf_sq {n : ℕ} {a : (ZMod n)ˣ}
    (hodd : Odd (orderOf (a ^ 2))) :
    ∃! ε : (ZMod n)ˣ, ε ∈ unitSqrtOne n ∧ orderOf (ε * a) = orderOf (a ^ 2) := by
  have hm_pos : 0 < orderOf (a ^ 2) := orderOf_pos (a ^ 2)
  refine ⟨a ^ orderOf (a ^ 2), ⟨pow_orderOf_sq_mem_unitSqrtOne a,
    (orderOf_mul_of_mem_unitSqrtOne_of_odd_orderOf_sq
      (pow_orderOf_sq_mem_unitSqrtOne a) hodd).1 rfl⟩, ?_⟩
  rintro ε ⟨hε, hord⟩; by_contra hne
  have := (orderOf_mul_of_mem_unitSqrtOne_of_odd_orderOf_sq hε hodd).2 hne; omega

/-- For $n \ge 3$ and $a \in (\mathbb{Z}/n\mathbb{Z})^\times$, $-(a^{\mathrm{ord}_n(a^2)})$ lies
in $\sqrt{1}_n$ and is distinct from $a^{\mathrm{ord}_n(a^2)}$. -/
theorem neg_pow_orderOf_sq_mem_and_ne {n : ℕ} (hn : 3 ≤ n) (a : (ZMod n)ˣ) :
    -(a ^ orderOf (a ^ 2)) ∈ unitSqrtOne n ∧ -(a ^ orderOf (a ^ 2)) ≠ a ^ orderOf (a ^ 2) := by
  refine ⟨by
      rw [mem_unitSqrtOne_iff, neg_sq]
      exact mem_unitSqrtOne_iff.mp (pow_orderOf_sq_mem_unitSqrtOne a),
    fun heq ↦ ?_⟩
  have hmul := congr_arg (· * (a ^ orderOf (a ^ 2))⁻¹) heq
  rw [neg_mul, mul_inv_cancel] at hmul; exact neg_one_ne_one_units hn hmul

/-- For $n \ge 3$ and odd $\mathrm{ord}_n(a^2)$, there exists $\varepsilon \in \sqrt{1}_n$ with
$\mathrm{ord}_n(\varepsilon a) = 2 \cdot \mathrm{ord}_n(a^2)$. -/
theorem exists_mem_unitSqrtOne_orderOf_mul_eq_two_mul_of_odd_orderOf_sq {n : ℕ} (hn : 3 ≤ n)
    {a : (ZMod n)ˣ} (hodd : Odd (orderOf (a ^ 2))) :
    ∃ ε ∈ unitSqrtOne n, orderOf (ε * a) = 2 * orderOf (a ^ 2) := by
  obtain ⟨hmem, hne⟩ := neg_pow_orderOf_sq_mem_and_ne hn a
  exact ⟨-(a ^ orderOf (a ^ 2)), hmem,
    (orderOf_mul_of_mem_unitSqrtOne_of_odd_orderOf_sq hmem hodd).2 hne⟩

/-- Sharp two-root odd-order dichotomy: when $n \ge 3$, $\sqrt{1}_n = \{1, -1\}$, and
$\mathrm{ord}_n(a^2)$ is odd, one of $\mathrm{ord}_n(a)$ and $\mathrm{ord}_n(-a)$ equals
$\mathrm{ord}_n(a^2)$ and the other equals $2 \cdot \mathrm{ord}_n(a^2)$. -/
theorem orderOf_or_neg_of_odd_orderOf_sq {n : ℕ} (hn : 3 ≤ n)
    (hsqrt : ∀ ε ∈ unitSqrtOne n, ε = 1 ∨ ε = -1) {a : (ZMod n)ˣ}
    (hodd : Odd (orderOf (a ^ 2))) :
    (orderOf a = orderOf (a ^ 2) ∧ orderOf (-a) = 2 * orderOf (a ^ 2)) ∨
      (orderOf (-a) = orderOf (a ^ 2) ∧ orderOf a = 2 * orderOf (a ^ 2)) := by
  have h1 : (1 : (ZMod n)ˣ) ∈ unitSqrtOne n := by simp
  have hneg1 : (-1 : (ZMod n)ˣ) ∈ unitSqrtOne n := by simp
  have hne : (-1 : (ZMod n)ˣ) ≠ 1 := neg_one_ne_one_units hn
  rcases hsqrt (a ^ orderOf (a ^ 2)) (pow_orderOf_sq_mem_unitSqrtOne a) with hp1 | hpneg1
  · refine Or.inl ⟨?_, ?_⟩
    · simpa using (orderOf_mul_of_mem_unitSqrtOne_of_odd_orderOf_sq h1 hodd).1 hp1.symm
    · simpa using
        (orderOf_mul_of_mem_unitSqrtOne_of_odd_orderOf_sq hneg1 hodd).2 (hp1.symm ▸ hne)
  · refine Or.inr ⟨?_, ?_⟩
    · simpa using (orderOf_mul_of_mem_unitSqrtOne_of_odd_orderOf_sq hneg1 hodd).1 hpneg1.symm
    · simpa using
        (orderOf_mul_of_mem_unitSqrtOne_of_odd_orderOf_sq h1 hodd).2 (hpneg1.symm ▸ hne.symm)

/-- Modulo any odd prime power $p^\alpha$ ($\alpha \neq 0$), if $\mathrm{ord}_{p^\alpha}(a^2)$ is
odd, one of $\mathrm{ord}_{p^\alpha}(\pm a)$ equals $\mathrm{ord}_{p^\alpha}(a^2)$ and the other
equals $2 \cdot \mathrm{ord}_{p^\alpha}(a^2)$. -/
theorem orderOf_or_neg_of_odd_orderOf_sq_prime_pow {p α : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hα : α ≠ 0) {a : (ZMod (p ^ α))ˣ} (hodd : Odd (orderOf (a ^ 2))) :
    (orderOf a = orderOf (a ^ 2) ∧ orderOf (-a) = 2 * orderOf (a ^ 2)) ∨
      (orderOf (-a) = orderOf (a ^ 2) ∧ orderOf a = 2 * orderOf (a ^ 2)) :=
  orderOf_or_neg_of_odd_orderOf_sq
    (le_trans (by have := hp.two_le; omega) (Nat.le_self_pow hα p))
    (fun _ hε ↦ (mem_unitSqrtOne_prime_pow_iff hp hp2).mp hε) hodd

/-! ### Maximal odd-order Hall divisors -/

private lemma odd_orderOf_val_cast_iff_forall_primeFactors {d n : ℕ} [NeZero n] (hn : Odd n)
    (hd : d ∣ n) (x : (ZMod n)ˣ) :
    Odd (orderOf ((x : ZMod n).val : ZMod d)) ↔
      ∀ p ∈ d.primeFactors, Odd (orderOf ((x : ZMod n).val : ZMod p)) := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne n) hd
  refine ⟨fun hodd p hp ↦ hodd.of_dvd_nat
    (orderOf_val_cast_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp) hd x), fun hall ↦ ?_⟩
  have hprod_odd : ∀ s : Finset ℕ, s ⊆ d.primeFactors →
      Odd (orderOf ((x : ZMod n).val : ZMod (∏ p ∈ s, p ^ d.factorization p))) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _; rw [Finset.prod_empty, orderOf_eq_one_iff.mpr (Subsingleton.elim _ _)]; exact odd_one
    | @insert p t hpt ih =>
      intro hsub
      have hp_mem : p ∈ d.primeFactors := hsub (Finset.mem_insert_self p t)
      have ht_sub : t ⊆ d.primeFactors := Finset.Subset.trans (Finset.subset_insert p t) hsub
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hcop : (p ^ d.factorization p).Coprime (∏ q ∈ t, q ^ d.factorization q) :=
        Nat.coprime_prod_right_iff.mpr fun q hq ↦
          ((Nat.coprime_primes hprime (Nat.prime_of_mem_primeFactors (ht_sub hq))).mpr
            fun heq ↦ hpt (heq ▸ hq)).pow _ _
      have hdvd_d : (∏ q ∈ insert p t, q ^ d.factorization q) ∣ d :=
        dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
          (by rw [prod_primeFactors_pow_factorization hd0])
      rw [Finset.prod_insert hpt] at hdvd_d ⊢
      rw [orderOf_val_cast_mul_of_coprime hcop (dvd_trans hdvd_d hd) x]
      obtain ⟨j, _, hj_eq⟩ := orderOf_val_cast_prime_pow_eq_pow_mul hprime
        (factorization_ne_zero_of_mem_primeFactors hp_mem)
        (dvd_trans (Nat.ordProj_dvd d p) hd) x
      have hp_odd : Odd p := hn.of_dvd_nat (dvd_trans (Nat.dvd_of_mem_primeFactors hp_mem) hd)
      have hleft_odd : Odd (orderOf ((x : ZMod n).val : ZMod (p ^ d.factorization p))) := by
        rw [hj_eq]; exact hp_odd.pow.mul (hall p hp_mem)
      exact (hleft_odd.mul (ih ht_sub)).of_dvd_nat (Nat.lcm_dvd_mul _ _)
  have hres := hprod_odd d.primeFactors Finset.Subset.rfl
  rwa [prod_primeFactors_pow_factorization hd0] at hres

/-- For odd $n$ and $x \in (\mathbb{Z}/n\mathbb{Z})^\times$, there exists a Hall divisor $h \mid n$
that is greatest under divisibility among divisors $d \mid n$ with $\mathrm{ord}_d(x)$ odd, and
every odd $\mathrm{ord}_d(x)$ ($d \mid n$) divides $\mathrm{ord}_h(x)$. -/
theorem exists_max_dvd_odd_orderOf {n : ℕ} (hn : Odd n) (x : (ZMod n)ˣ) :
    ∃ h, h ∣ n ∧ h.Coprime (n / h) ∧
      (∀ d, d ∣ n → (Odd (orderOf ((x : ZMod n).val : ZMod d)) ↔ d ∣ h)) ∧
      (∀ d, d ∣ n → Odd (orderOf ((x : ZMod n).val : ZMod d)) →
        orderOf ((x : ZMod n).val : ZMod d) ∣ orderOf ((x : ZMod n).val : ZMod h)) := by
  classical
  have hn0 : n ≠ 0 := hn.pos.ne'
  have : NeZero n := ⟨hn0⟩
  set P := n.primeFactors.filter fun p ↦ Odd (orderOf ((x : ZMod n).val : ZMod p))
  set Q := n.primeFactors.filter fun p ↦ ¬ Odd (orderOf ((x : ZMod n).val : ZMod p))
  set h := ∏ p ∈ P, p ^ n.factorization p
  set k := ∏ p ∈ Q, p ^ n.factorization p
  have hmul : h * k = n := by
    dsimp [h, k, P, Q]
    rw [Finset.prod_filter_mul_prod_filter_not, prod_primeFactors_pow_factorization hn0]
  have hh_pos : 0 < h := Finset.prod_pos fun p hp ↦
    pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)) _
  have hh_dvd : h ∣ n := ⟨k, hmul.symm⟩
  have hdiv_eq : n / h = k := by rw [← hmul, Nat.mul_div_cancel_left k hh_pos]
  have hcop : h.Coprime (n / h) := by
    rw [hdiv_eq, Nat.coprime_prod_left_iff]; intro p hp
    refine Nat.coprime_prod_right_iff.mpr fun q hq ↦ ?_
    have hpq : p ≠ q := fun heq ↦ (Finset.mem_filter.mp hq).2 (heq ▸ (Finset.mem_filter.mp hp).2)
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mpr hpq).pow _ _
  have hd_iff : ∀ d, d ∣ n → (Odd (orderOf ((x : ZMod n).val : ZMod d)) ↔ d ∣ h) := fun d hd ↦ by
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn0 hd
    rw [odd_orderOf_val_cast_iff_forall_primeFactors hn hd x]
    refine ⟨fun hall ↦ ?_, fun hdh p hp ↦ ?_⟩
    · rw [← prod_primeFactors_pow_factorization hd0]
      have hsub : d.primeFactors ⊆ P := fun p hp ↦ Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
          dvd_trans (Nat.dvd_of_mem_primeFactors hp) hd, hn0⟩, hall p hp⟩
      exact dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ fun p _ ↦
        pow_dvd_pow p ((Nat.factorization_le_iff_dvd hd0 hn0).mpr hd p))
        (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    · by_contra hnot
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hpQ : p ∈ Q := Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans hpd hd, hn0⟩, hnot⟩
      have hpk : p ∣ k := dvd_trans
        (dvd_pow_self p (factorization_ne_zero_of_mem_primeFactors (Finset.mem_filter.mp hpQ).1))
        (Finset.dvd_prod_of_mem _ hpQ)
      exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp_prime, dvd_trans hpd hdh, hpk⟩
        (hdiv_eq ▸ hcop)
  exact ⟨h, hh_dvd, hcop, hd_iff, fun d hd hodd ↦
    orderOf_val_cast_dvd_of_dvd ((hd_iff d hd).mp hodd) hh_dvd x⟩

/-- For odd $n$ and $x \in (\mathbb{Z}/n\mathbb{Z})^\times$, $\mathrm{ord}_d(x)$ is even for every
divisor $d \mid n$ ($d \neq 1$) iff $\mathrm{ord}_p(x)$ is even for all prime factors $p \mid n$. -/
theorem forall_dvd_even_orderOf_iff_forall_primeFactors {n : ℕ} (hn : Odd n) (x : (ZMod n)ˣ) :
    (∀ d, d ∣ n → d ≠ 1 → Even (orderOf ((x : ZMod n).val : ZMod d))) ↔
      ∀ p ∈ n.primeFactors, Even (orderOf ((x : ZMod n).val : ZMod p)) := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  have : NeZero n := ⟨hn0⟩
  refine ⟨fun h p hp ↦ h p (Nat.dvd_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hp).ne_one, fun hall d hd hd1 ↦ ?_⟩
  obtain ⟨p, hprime, hpd⟩ := Nat.exists_prime_and_dvd hd1
  have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hprime, dvd_trans hpd hd, hn0⟩
  rw [even_iff_two_dvd]
  exact dvd_trans (even_iff_two_dvd.mp (hall p hp_mem)) (orderOf_val_cast_dvd_of_dvd hpd hd x)

/-! ### Multiplicative orders of arithmetic-progression lifts modulo $p^2$ -/

private lemma add_pow_succ_of_sq_eq_zero {R : Type*} [CommSemiring R] (A b : R) (hb : b ^ 2 = 0) :
    ∀ t : ℕ, (A + b) ^ (t + 1) = A ^ (t + 1) + (t + 1 : ℕ) * A ^ t * b
  | 0 => by simp
  | t + 1 => by
    rw [pow_succ (A + b) (t + 1), add_pow_succ_of_sq_eq_zero A b hb t]
    calc (A ^ (t + 1) + (t + 1 : ℕ) * A ^ t * b) * (A + b)
        = A ^ (t + 2) + ((t + 1 : ℕ) + 1) * A ^ (t + 1) * b +
            (t + 1 : ℕ) * A ^ t * b ^ 2 := by ring
      _ = A ^ (t + 2) + (t + 2 : ℕ) * A ^ (t + 1) * b := by
            rw [hb, mul_zero, add_zero]; push_cast; ring

private lemma card_unit_lift_fiber_le {p : ℕ} (hp : p.Prime) :
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    (Finset.univ.filter (fun w : ZMod (p ^ 2) ↦
      ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) w = 1)).card ≤
      Fintype.card (ZMod p) := by
  intro _ _
  let g : ZMod p → ZMod (p ^ 2) := fun l ↦ 1 + (p : ZMod (p ^ 2)) * (l.val : ZMod (p ^ 2))
  have hg_inj : Function.Injective g := fun l₁ l₂ hgl ↦ by
    have hsub : (((p : ℤ) * ((l₁.val : ℤ) - (l₂.val : ℤ)) : ℤ) : ZMod (p ^ 2)) = 0 := by
      have := add_left_cancel hgl; push_cast; linear_combination this
    have hdvd : ((p : ℤ) ^ 2) ∣ (p : ℤ) * ((l₁.val : ℤ) - (l₂.val : ℤ)) := by
      simpa [Nat.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mp hsub
    have hdvd_l : (p : ℤ) ∣ (l₁.val : ℤ) - (l₂.val : ℤ) :=
      Int.dvd_of_mul_dvd_mul_left (Nat.cast_ne_zero.mpr hp.ne_zero) (by simpa [sq] using hdvd)
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_l
    simpa using sub_eq_zero.mp (by simpa using h0 : (l₁.val : ZMod p) - (l₂.val : ZMod p) = 0)
  have hsub : Finset.univ.filter (fun w : ZMod (p ^ 2) ↦
      ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) w = 1) ⊆
      Finset.univ.image g := fun w hw ↦ by
    have hw_mod : (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) (w - 1) = 0 := by
      rw [map_sub, (Finset.mem_filter.mp hw).2, map_one, sub_self]
    rw [castHom_eq_val_cast] at hw_mod
    obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ p).mp hw_mod
    have hc_lt : c < p := Nat.lt_of_mul_lt_mul_left (by rw [← hc, ← sq]; exact ZMod.val_lt (w - 1))
    refine Finset.mem_image.mpr ⟨(c : ZMod p), Finset.mem_univ _, ?_⟩
    dsimp [g]; rw [ZMod.val_natCast_of_lt hc_lt]
    have hw_eq : ((w - 1).val : ZMod (p ^ 2)) = w - 1 := ZMod.natCast_zmod_val (w - 1)
    rw [hc, Nat.cast_mul] at hw_eq; rw [hw_eq]; ring
  calc _ ≤ (Finset.univ.image g).card := Finset.card_le_card hsub
    _ = Fintype.card (ZMod p) := by rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ]

/-- For prime $p$, $m \in \mathbb{Z}$ with $p \mid m$ and $p^2 \nmid m$, and $a \in \mathbb{Z}$
invertible modulo $p$, there exists a unique $k_0 \in \mathbb{Z}/p\mathbb{Z}$ such that
$\mathrm{ord}_{p^2}(a + k m) = \mathrm{ord}_p(a)$ when $(k : \mathbb{Z}/p\mathbb{Z}) = k_0$ and
$\mathrm{ord}_{p^2}(a + k m) = p \cdot \mathrm{ord}_p(a)$ otherwise. -/
theorem existsUnique_mod_orderOf_add_mul_sq_eq {p : ℕ} (hp : p.Prime) {m a : ℤ}
    (hpm : (p : ℤ) ∣ m) (hp2m : ¬ ((p : ℤ) ^ 2 ∣ m)) (ha : IsUnit (a : ZMod p)) :
    ∃! k₀ : ZMod p, ∀ k : ℤ,
      ((k : ZMod p) = k₀ → orderOf ((a + k * m : ℤ) : ZMod (p ^ 2)) = orderOf (a : ZMod p)) ∧
      ((k : ZMod p) ≠ k₀ →
        orderOf ((a + k * m : ℤ) : ZMod (p ^ 2)) = p * orderOf (a : ZMod p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  obtain ⟨q, hmq⟩ := id hpm
  have hpq : ¬ (p : ℤ) ∣ q := fun hdvd ↦ hp2m (hmq ▸ sq (p : ℤ) ▸ mul_dvd_mul_left (p : ℤ) hdvd)
  let z : ZMod p → ZMod (p ^ 2) := fun x ↦ ((a + (x.val : ℤ) * m : ℤ) : ZMod (p ^ 2))
  have hz_int : ∀ k : ℤ, ((a + k * m : ℤ) : ZMod (p ^ 2)) = z (k : ZMod p) := fun k ↦ by
    dsimp [z]; rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    obtain ⟨r, hr⟩ : (p : ℤ) ∣ (k : ZMod p).val - k := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp
    refine ⟨r * q, ?_⟩; push_cast
    calc a + ↑(k : ZMod p).val * m - (a + k * m)
        = (((k : ZMod p).val : ℤ) - k) * m := by ring
      _ = ((p : ℤ) * r) * ((p : ℤ) * q) := by rw [hr, hmq]
      _ = (p : ℤ) ^ 2 * (r * q) := by ring
  have hcop_a : IsCoprime (p : ℤ) a := (ZMod.isUnit_intCast_iff_isCoprime a p).mp ha
  have hu_z : ∀ x : ZMod p, IsUnit (z x) := fun x ↦ by
    dsimp [z]; rw [ZMod.isUnit_intCast_iff_isCoprime, Nat.cast_pow]
    rw [hmq, show a + (x.val : ℤ) * ((p : ℤ) * q) = a + ((x.val : ℤ) * q) * (p : ℤ) by ring]
    exact (hcop_a.add_mul_right_right _).pow_left
  have hcast_z : ∀ x : ZMod p,
      ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (z x) = (a : ZMod p) := fun x ↦ by
    dsimp [z]; simp [(ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr hpm]
  set s := orderOf (a : ZMod p)
  have hs_unit : s = orderOf ha.unit := by
    change orderOf (a : ZMod p) = orderOf ha.unit
    conv_lhs => rw [← ha.unit_spec]
    exact orderOf_coe_units ha.unit
  have hs_pos : 0 < s := hs_unit ▸ orderOf_pos ha.unit
  have hs_dvd : s ∣ p - 1 := by
    rw [hs_unit, ← Nat.totient_prime hp, ← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card]
    exact orderOf_dvd_natCard ha.unit
  have hord_dichot : ∀ x : ZMod p,
      (z x ^ s = 1 → orderOf (z x) = s) ∧ (z x ^ s ≠ 1 → orderOf (z x) = p * s) := fun x ↦ by
    let ux := (hu_z x).unit
    have hmap_ux : ZMod.unitsMap (dvd_pow_self p (by decide : 2 ≠ 0)) ux = ha.unit :=
      Units.ext (by simpa [ux, ZMod.unitsMap_def] using hcast_z x)
    have hux_ord : orderOf (z x) = orderOf ux := by
      conv_lhs => rw [← (hu_z x).unit_spec]; exact orderOf_coe_units ux
    obtain ⟨j, hj_le, hj_eq⟩ := orderOf_prime_pow_eq_pow_mul_orderOf hp (by decide : 2 ≠ 0) ux
    rw [hmap_ux, ← hs_unit, ← hux_ord] at hj_eq
    have hj_cases : j = 0 ∨ j = 1 := by omega
    refine ⟨fun h1 ↦ ?_, fun hne1 ↦ ?_⟩
    · rcases hj_cases with rfl | rfl; · simpa using hj_eq
      rw [pow_one] at hj_eq
      have := Nat.le_of_dvd hs_pos (hj_eq ▸ orderOf_dvd_of_pow_eq_one h1)
      have := hp.one_lt; nlinarith
    · rcases hj_cases with rfl | rfl
      · exfalso; exact hne1 ((by simpa using hj_eq : orderOf (z x) = s) ▸ pow_orderOf_eq_one (z x))
      · simpa using hj_eq
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hs_pos.ne'
  have hs_eq : s = t + 1 := ht
  let f : ZMod p → ZMod (p ^ 2) := fun x ↦ z x ^ s
  have hm_sq : (m : ZMod (p ^ 2)) ^ 2 = 0 := by
    have hdvd : ((p ^ 2 : ℕ) : ℤ) ∣ m ^ 2 := ⟨q ^ 2, by rw [hmq]; push_cast; ring⟩
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (m ^ 2) (p ^ 2)).mpr hdvd
  have hf_expand : ∀ x : ZMod p, f x = (a : ZMod (p ^ 2)) ^ (t + 1) +
      ((t + 1 : ℕ) : ZMod (p ^ 2)) * (a : ZMod (p ^ 2)) ^ t * (x.val : ZMod (p ^ 2)) *
        (m : ZMod (p ^ 2)) := fun x ↦ by
    dsimp [f, z]; rw [hs_eq]; push_cast
    have hb_sq : ((x.val : ZMod (p ^ 2)) * (m : ZMod (p ^ 2))) ^ 2 = 0 := by
      rw [mul_pow, hm_sq, mul_zero]
    have hexp := add_pow_succ_of_sq_eq_zero (a : ZMod (p ^ 2))
      ((x.val : ZMod (p ^ 2)) * (m : ZMod (p ^ 2))) hb_sq t
    push_cast at hexp ⊢; linear_combination hexp
  have hs_unit_p2 : IsUnit (((t + 1 : ℕ) : ZMod (p ^ 2))) := by
    rw [← hs_eq, ZMod.isUnit_iff_coprime]
    refine ((hp.coprime_iff_not_dvd.mpr fun hps ↦ ?_).symm).pow_right 2
    have := hp.two_le; have := Nat.le_of_dvd (by omega) (dvd_trans hps hs_dvd); omega
  have ha_unit_p2 : IsUnit ((a : ZMod (p ^ 2)) ^ t) := by
    have ha0 : (a : ZMod (p ^ 2)) = z 0 := by simp [z]
    exact ha0 ▸ (hu_z 0).pow t
  have hf_inj : Function.Injective f := fun x₁ x₂ hfx ↦ by
    rw [hf_expand x₁, hf_expand x₂] at hfx
    have hsub : (((t + 1 : ℕ) : ZMod (p ^ 2)) * (a : ZMod (p ^ 2)) ^ t) *
        (((x₁.val : ZMod (p ^ 2)) - (x₂.val : ZMod (p ^ 2))) * (m : ZMod (p ^ 2))) = 0 := by
      linear_combination hfx
    have hxm : ((((x₁.val : ℤ) - (x₂.val : ℤ)) * m : ℤ) : ZMod (p ^ 2)) = 0 := by
      push_cast; exact (hs_unit_p2.mul ha_unit_p2).mul_right_eq_zero.mp hsub
    have hdvd_p2 : ((p : ℤ) ^ 2) ∣ ((x₁.val : ℤ) - (x₂.val : ℤ)) * m := by
      simpa [Nat.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mp hxm
    have hdvd_pq : (p : ℤ) ∣ ((x₁.val : ℤ) - (x₂.val : ℤ)) * q :=
      Int.dvd_of_mul_dvd_mul_left (Nat.cast_ne_zero.mpr hp.ne_zero)
        (by simpa [hmq, sq, mul_assoc, mul_left_comm] using hdvd_p2)
    have hdvd_diff : (p : ℤ) ∣ (x₁.val : ℤ) - (x₂.val : ℤ) :=
      ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hpq).dvd_of_dvd_mul_right hdvd_pq
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_diff
    simpa using sub_eq_zero.mp (by simpa using h0 : (x₁.val : ZMod p) - (x₂.val : ZMod p) = 0)
  let fiber : Finset (ZMod (p ^ 2)) :=
    Finset.univ.filter (fun w ↦ ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) w = 1)
  have himg_eq : Finset.univ.image f = fiber := by
    refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) (z x ^ s) = 1
      rw [map_pow, hcast_z x]; exact pow_orderOf_eq_one (a : ZMod p)
    · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
      exact card_unit_lift_fiber_le hp
  have h1_mem : (1 : ZMod (p ^ 2)) ∈ Finset.univ.image f := by
    rw [himg_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, map_one _⟩
  obtain ⟨k₀, _, hk₀⟩ := Finset.mem_image.mp h1_mem
  refine ⟨k₀, fun k ↦ ?_, fun k₁ hk₁ ↦ ?_⟩
  · rw [hz_int k]
    exact ⟨fun heq ↦ heq ▸ (hord_dichot k₀).1 hk₀,
      fun hne ↦ (hord_dichot (k : ZMod p)).2 fun h1 ↦ hne (hf_inj (h1.trans hk₀.symm))⟩
  · by_contra hne
    have hcast_k₁ : ((k₁.val : ℤ) : ZMod p) = k₁ := by simp
    have h_eq := (hk₁ k₁.val).1 hcast_k₁; rw [hz_int k₁.val, hcast_k₁] at h_eq
    have h_neq := (hord_dichot k₁).2 fun h1 ↦ hne (hf_inj (h1.trans hk₀.symm))
    rw [h_eq] at h_neq; have := hp.one_lt; nlinarith

end Papers.arxiv_2606_23735
