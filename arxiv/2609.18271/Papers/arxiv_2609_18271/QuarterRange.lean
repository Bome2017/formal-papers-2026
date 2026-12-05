module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Bachmann, "A $q$-recurrence for a
   finite Apéry limit", arXiv:2609.18271, https://arxiv.org/abs/2609.18271. Original paper
   copyright (c) 2026 Henrik Bachmann, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18271.Recurrence
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.BernoulliPolynomials
import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli
import PaperLib.NumberTheory.MultipleZeta.FiniteBernoulli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quarter-Range Reduction and Alternating Half-Sum Congruences

Formalization of Section 3.1 (`lem:integrality`, `prop:endpoint`, `lem:half-sum`, `eq:lambda`)
and the general odd-weight half-sum congruence (`eq:odd-half-sum`, Section 5) of Henrik Bachmann,
*A $q$-recurrence for a finite Apéry limit* (`arXiv:2609.18271`).

## Main declarations

- `IsPIntegral`: predicate `¬ p ∣ q.den` with ring/division closure and `Rat.cast : ℚ → ZMod p`.
- `quarterIndex`, `halfIndex`, `mirrorIndex`, `prime_four_cases`, `recCoeffA_quarter_zmod`,
  `recCoeffA_mirror_zmod`: indices $r = \lfloor(p+1)/4\rfloor$, $M = (p-1)/2$, and $p - r$.
- `isPIntegral_seqA`, `isPIntegral_seqC`, `isPIntegral_classicalPair`: `p`-integrality on
  $0 \le n \le p - 1$ and the triangle $\mathcal{T}$.
- `classicalDiag_quarter_zmod_one_mod_four`, `classicalDiag_quarter_zmod_three_mod_four`,
  `weightH_half_zmod_ne_zero`, `seqA_quarter_zmod_ne_zero`, `quarter_ratio_zmod`: reduction of
  $D_r$ to $U_M^{(0)}$ modulo $p$ and $\frac{21}{4} C_r / A_r \equiv E_M \pmod{p}$.
- `altOddSum`, `bernoulli_eval_one_half`, `altOddSum_half_zmod`, `altCubicSum_half_zmod`,
  `quarter_lambda_zmod`: Bernoulli congruences for $E_M^{(w)}$ and $C_r / A_r \pmod{p}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18271

/-! ### `p`-integrality API -/

/-- A rational number `q` is `p`-integral if `p` does not divide its reduced denominator. -/
def IsPIntegral (p : ℕ) (q : ℚ) : Prop := ¬ p ∣ q.den

/-- Definitional characterization of `IsPIntegral`. -/
theorem isPIntegral_def (p : ℕ) (q : ℚ) : IsPIntegral p q ↔ ¬ p ∣ q.den := Iff.rfl

/-- Negation preserves `p`-integrality. -/
theorem isPIntegral_neg {p : ℕ} {q : ℚ} (hq : IsPIntegral p q) : IsPIntegral p (-q) := by
  rw [isPIntegral_def, Rat.neg_den]; exact hq

private lemma not_dvd_int_natCast {p n : ℕ} (h0 : 0 < n) (hlt : n < p) :
    ¬ (p : ℤ) ∣ (n : ℤ) := by
  rw [Int.natCast_dvd_natCast]; exact Nat.not_dvd_of_pos_of_lt h0 hlt

private lemma rat_mul_eq_of_int_div {q : ℚ} {a b : ℤ} (hb0 : b ≠ 0)
    (hq : q = (a : ℚ) / (b : ℚ)) : q.num * b = a * (q.den : ℤ) := by
  have hq' : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by rw [Rat.num_div_den]; exact hq
  exact_mod_cast (div_eq_div_iff (Nat.cast_ne_zero.mpr q.den_nz)
    (Int.cast_ne_zero.mpr hb0)).mp hq'

private lemma isPIntegral_of_int_div {p : ℕ} {q : ℚ} {a b : ℤ}
    (hb : ¬ (p : ℤ) ∣ b) (hq : q = (a : ℚ) / (b : ℚ)) : IsPIntegral p q := by
  have hb0 : b ≠ 0 := fun h ↦ hb (h ▸ dvd_zero _)
  have hmul := rat_mul_eq_of_int_div hb0 hq
  have hcop : IsCoprime (q.den : ℤ) q.num := by
    rw [Int.isCoprime_iff_gcd_eq_one]; exact q.reduced.symm
  have hdvd : (q.den : ℤ) ∣ b := hcop.dvd_of_dvd_mul_left ⟨a, by rw [hmul, mul_comm]⟩
  exact fun hp ↦ hb (dvd_trans (Int.natCast_dvd_natCast.mpr hp) hdvd)

section PIntegralAPI

variable {p : ℕ} [Fact p.Prime]

/-- `IsPIntegral p q` holds iff the reduced denominator `q.den` is nonzero in `ZMod p`. -/
theorem isPIntegral_iff_den_ne_zero {q : ℚ} : IsPIntegral p q ↔ (q.den : ZMod p) ≠ 0 := by
  rw [isPIntegral_def, ne_eq, ZMod.natCast_eq_zero_iff]

private lemma zmod_natCast_ne_zero (n : ℕ) (h0 : 0 < n) (hlt : n < p) : (n : ZMod p) ≠ 0 :=
  (ZMod.natCast_eq_zero_iff n p).not.mpr (Nat.not_dvd_of_pos_of_lt h0 hlt)

private lemma not_dvd_pow_small {a k : ℕ} (ha0 : 0 < a) (hap : a < p) : ¬ p ∣ a ^ k :=
  fun hd ↦ Nat.not_dvd_of_pos_of_lt ha0 hap ((Fact.out : p.Prime).dvd_of_dvd_pow hd)

private lemma not_dvd_int_pow {a k : ℕ} (h0 : 0 < a) (hlt : a < p) :
    ¬ (p : ℤ) ∣ ((a ^ k : ℕ) : ℤ) := by
  rw [Int.natCast_dvd_natCast]; exact not_dvd_pow_small h0 hlt

private lemma not_dvd_factorial : ∀ {n : ℕ}, n < p → ¬ p ∣ n.factorial
  | 0, _ => (Fact.out : p.Prime).not_dvd_one
  | n + 1, hn => by
    rw [Nat.factorial_succ]
    exact fun hd ↦ ((Fact.out : p.Prime).dvd_mul.mp hd).elim
      (Nat.not_dvd_of_pos_of_lt (by omega) hn) (not_dvd_factorial (by omega))

private lemma ratCast_zmod_of_int_div {q : ℚ} {a b : ℤ}
    (hb : ¬ (p : ℤ) ∣ b) (hq : q = (a : ℚ) / (b : ℚ)) :
    (q : ZMod p) = (a : ZMod p) / (b : ZMod p) := by
  have hd0 := isPIntegral_iff_den_ne_zero.mp (isPIntegral_of_int_div hb hq)
  have hb0 : (b : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hb0z : b ≠ 0 := fun h ↦ hb (h ▸ dvd_zero _)
  have hmul := rat_mul_eq_of_int_div hb0z hq
  rw [Rat.cast_def, div_eq_div_iff hd0 hb0]
  simpa only [Int.cast_mul, Int.cast_natCast] using congrArg (Int.cast (R := ZMod p)) hmul

/-- `0` is `p`-integral for every prime `p`. -/
@[simp] theorem isPIntegral_zero : IsPIntegral p 0 := by
  rw [isPIntegral_def, Rat.den_zero]; exact (Fact.out : p.Prime).not_dvd_one

/-- `1` is `p`-integral for every prime `p`. -/
@[simp] theorem isPIntegral_one : IsPIntegral p 1 := by
  rw [isPIntegral_def, Rat.den_one]; exact (Fact.out : p.Prime).not_dvd_one

/-- Every natural number cast to `ℚ` is `p`-integral. -/
@[simp] theorem isPIntegral_natCast (n : ℕ) : IsPIntegral p (n : ℚ) := by
  rw [isPIntegral_def, Rat.den_natCast]; exact (Fact.out : p.Prime).not_dvd_one

/-- Every integer cast to `ℚ` is `p`-integral. -/
@[simp] theorem isPIntegral_intCast (n : ℤ) : IsPIntegral p (n : ℚ) := by
  rw [isPIntegral_def, Rat.den_intCast]; exact (Fact.out : p.Prime).not_dvd_one

private lemma add_eq_int_div (a b : ℚ) :
    a + b = ((a.num * (b.den : ℤ) + b.num * (a.den : ℤ) : ℤ) : ℚ) /
      (((a.den * b.den : ℕ) : ℤ) : ℚ) := by
  have ha0 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
  have hb0 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
  conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
  push_cast; field_simp

private lemma mul_eq_int_div (a b : ℚ) :
    a * b = ((a.num * b.num : ℤ) : ℚ) / (((a.den * b.den : ℕ) : ℤ) : ℚ) := by
  conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
  push_cast; ring

private lemma not_dvd_mul_den {a b : ℚ} (ha : IsPIntegral p a) (hb : IsPIntegral p b) :
    ¬ (p : ℤ) ∣ ((a.den * b.den : ℕ) : ℤ) := by
  rw [Int.natCast_dvd_natCast]; exact fun h ↦ ((Fact.out : p.Prime).dvd_mul.mp h).elim ha hb

/-- Addition preserves `p`-integrality. -/
theorem isPIntegral_add {a b : ℚ} (ha : IsPIntegral p a) (hb : IsPIntegral p b) :
    IsPIntegral p (a + b) :=
  isPIntegral_of_int_div (not_dvd_mul_den ha hb) (add_eq_int_div a b)

/-- Multiplication preserves `p`-integrality. -/
theorem isPIntegral_mul {a b : ℚ} (ha : IsPIntegral p a) (hb : IsPIntegral p b) :
    IsPIntegral p (a * b) :=
  isPIntegral_of_int_div (not_dvd_mul_den ha hb) (mul_eq_int_div a b)

/-- `Rat.cast : ℚ → ZMod p` preserves sums of `p`-integral rationals. -/
theorem ratCast_zmod_add {a b : ℚ} (ha : IsPIntegral p a) (hb : IsPIntegral p b) :
    ((a + b : ℚ) : ZMod p) = (a : ZMod p) + (b : ZMod p) := by
  rw [ratCast_zmod_of_int_div (not_dvd_mul_den ha hb) (add_eq_int_div a b),
    Rat.cast_def a, Rat.cast_def b]
  have ha0 := isPIntegral_iff_den_ne_zero.mp ha
  have hb0 := isPIntegral_iff_den_ne_zero.mp hb
  push_cast; field_simp

/-- `Rat.cast : ℚ → ZMod p` preserves products of `p`-integral rationals. -/
theorem ratCast_zmod_mul {a b : ℚ} (ha : IsPIntegral p a) (hb : IsPIntegral p b) :
    ((a * b : ℚ) : ZMod p) = (a : ZMod p) * (b : ZMod p) := by
  rw [ratCast_zmod_of_int_div (not_dvd_mul_den ha hb) (mul_eq_int_div a b),
    Rat.cast_def a, Rat.cast_def b]
  push_cast; ring

private def pIntSubring : Subring ℚ where
  carrier := {q : ℚ | IsPIntegral p q}
  mul_mem' := isPIntegral_mul
  one_mem' := isPIntegral_one
  add_mem' := isPIntegral_add
  zero_mem' := isPIntegral_zero
  neg_mem' := isPIntegral_neg

private def pIntToZMod : pIntSubring (p := p) →+* ZMod p where
  toFun x := (x.1 : ZMod p)
  map_one' := Rat.cast_one
  map_mul' x y := ratCast_zmod_mul x.2 y.2
  map_zero' := Rat.cast_zero
  map_add' x y := ratCast_zmod_add x.2 y.2

/-- Subtraction preserves `p`-integrality. -/
theorem isPIntegral_sub {a b : ℚ} (ha : IsPIntegral p a) (hb : IsPIntegral p b) :
    IsPIntegral p (a - b) := (pIntSubring (p := p)).sub_mem ha hb

/-- Natural powers preserve `p`-integrality. -/
theorem isPIntegral_pow {a : ℚ} (ha : IsPIntegral p a) (n : ℕ) : IsPIntegral p (a ^ n) :=
  (pIntSubring (p := p)).pow_mem ha n

/-- Finite sums of `p`-integral rationals are `p`-integral. -/
theorem isPIntegral_sum {ι : Type*} {s : Finset ι} {f : ι → ℚ}
    (hf : ∀ i ∈ s, IsPIntegral p (f i)) : IsPIntegral p (∑ i ∈ s, f i) :=
  (pIntSubring (p := p)).sum_mem hf

/-- Finite products of `p`-integral rationals are `p`-integral. -/
theorem isPIntegral_prod {ι : Type*} {s : Finset ι} {f : ι → ℚ}
    (hf : ∀ i ∈ s, IsPIntegral p (f i)) : IsPIntegral p (∏ i ∈ s, f i) :=
  (pIntSubring (p := p)).prod_mem hf

/-- `Rat.cast : ℚ → ZMod p` preserves differences of `p`-integral rationals. -/
theorem ratCast_zmod_sub {a b : ℚ} (ha : IsPIntegral p a) (hb : IsPIntegral p b) :
    ((a - b : ℚ) : ZMod p) = (a : ZMod p) - (b : ZMod p) :=
  (pIntToZMod (p := p)).map_sub ⟨a, ha⟩ ⟨b, hb⟩

/-- `Rat.cast : ℚ → ZMod p` preserves negation of `p`-integral rationals. -/
theorem ratCast_zmod_neg {a : ℚ} (ha : IsPIntegral p a) : ((-a : ℚ) : ZMod p) = -(a : ZMod p) :=
  (pIntToZMod (p := p)).map_neg ⟨a, ha⟩

/-- `Rat.cast : ℚ → ZMod p` preserves powers of `p`-integral rationals. -/
theorem ratCast_zmod_pow {a : ℚ} (ha : IsPIntegral p a) (n : ℕ) :
    ((a ^ n : ℚ) : ZMod p) = (a : ZMod p) ^ n :=
  (pIntToZMod (p := p)).map_pow ⟨a, ha⟩ n

/-- `Rat.cast : ℚ → ZMod p` preserves finite sums of `p`-integral rationals. -/
theorem ratCast_zmod_sum {ι : Type*} {s : Finset ι} {f : ι → ℚ}
    (hf : ∀ i ∈ s, IsPIntegral p (f i)) :
    ((∑ i ∈ s, f i : ℚ) : ZMod p) = ∑ i ∈ s, (f i : ZMod p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ratCast_zmod_add (hf a (Finset.mem_insert_self a s))
        (isPIntegral_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- `Rat.cast : ℚ → ZMod p` preserves finite products of `p`-integral rationals. -/
theorem ratCast_zmod_prod {ι : Type*} {s : Finset ι} {f : ι → ℚ}
    (hf : ∀ i ∈ s, IsPIntegral p (f i)) :
    ((∏ i ∈ s, f i : ℚ) : ZMod p) = ∏ i ∈ s, (f i : ZMod p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ratCast_zmod_mul (hf a (Finset.mem_insert_self a s))
        (isPIntegral_prod fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma inv_eq_int_div (a : ℚ) : a⁻¹ = ((a.den : ℤ) : ℚ) / (a.num : ℚ) := by
  conv_lhs => rw [← Rat.num_div_den a]
  rw [inv_div, Int.cast_natCast]

private lemma not_dvd_num_of_zmod_ne_zero {q : ℚ} (hq : IsPIntegral p q)
    (hne : (q : ZMod p) ≠ 0) : ¬ (p : ℤ) ∣ q.num := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hd0 := isPIntegral_iff_den_ne_zero.mp hq
  rw [← div_mul_cancel₀ (q.num : ZMod p) hd0, ← Rat.cast_def]
  exact mul_ne_zero hne hd0

/-- The inverse of a `p`-integral rational with nonzero reduction mod `p` is `p`-integral. -/
theorem isPIntegral_inv {q : ℚ} (hq : IsPIntegral p q) (hne : (q : ZMod p) ≠ 0) :
    IsPIntegral p q⁻¹ :=
  isPIntegral_of_int_div (not_dvd_num_of_zmod_ne_zero hq hne) (inv_eq_int_div q)

/-- `Rat.cast : ℚ → ZMod p` preserves inverses of `p`-integral rationals with nonzero reduction. -/
theorem ratCast_zmod_inv {a : ℚ} (ha : IsPIntegral p a) (ha0 : (a : ZMod p) ≠ 0) :
    ((a⁻¹ : ℚ) : ZMod p) = (a : ZMod p)⁻¹ := by
  rw [ratCast_zmod_of_int_div (not_dvd_num_of_zmod_ne_zero ha ha0) (inv_eq_int_div a),
    Rat.cast_def a, inv_div, Int.cast_natCast]

/-- The quotient of `p`-integral rationals with denominator nonzero mod `p` is `p`-integral. -/
theorem isPIntegral_div {a b : ℚ} (ha : IsPIntegral p a) (hb : IsPIntegral p b)
    (hb0 : (b : ZMod p) ≠ 0) : IsPIntegral p (a / b) := by
  rw [div_eq_mul_inv]; exact isPIntegral_mul ha (isPIntegral_inv hb hb0)

/-- `Rat.cast : ℚ → ZMod p` preserves quotients of `p`-integral rationals. -/
theorem ratCast_zmod_div {a b : ℚ} (ha : IsPIntegral p a) (hb : IsPIntegral p b)
    (hb0 : (b : ZMod p) ≠ 0) : ((a / b : ℚ) : ZMod p) = (a : ZMod p) / (b : ZMod p) := by
  rw [div_eq_mul_inv, ratCast_zmod_mul ha (isPIntegral_inv hb hb0), ratCast_zmod_inv hb hb0,
    div_eq_mul_inv]

/-- Dividing a `p`-integral rational by a natural number prime to `p` stays `p`-integral. -/
theorem isPIntegral_div_natCast {n : ℕ} {a : ℚ} (ha : IsPIntegral p a) (hn : ¬ p ∣ n) :
    IsPIntegral p (a / (n : ℚ)) :=
  isPIntegral_div ha (isPIntegral_natCast n)
    (by rw [Rat.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]; exact hn)

/-- Dividing a `p`-integral rational by an integer prime to `p` stays `p`-integral. -/
theorem isPIntegral_div_intCast {a : ℚ} {n : ℤ} (ha : IsPIntegral p a) (hn : ¬ (p : ℤ) ∣ n) :
    IsPIntegral p (a / (n : ℚ)) :=
  isPIntegral_div ha (isPIntegral_intCast n)
    (by rw [Rat.cast_intCast, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hn)

/-- Multiplying a `p`-integral rational by `p` stays `p`-integral. -/
theorem isPIntegral_prime_mul {q : ℚ} (hq : IsPIntegral p q) : IsPIntegral p ((p : ℚ) * q) :=
  isPIntegral_mul (isPIntegral_natCast p) hq

/-- Multiplying a `p`-integral rational by `p` reduces to `0` in `ZMod p`. -/
theorem ratCast_zmod_prime_mul {q : ℚ} (hq : IsPIntegral p q) :
    (((p : ℚ) * q : ℚ) : ZMod p) = 0 := by
  rw [ratCast_zmod_mul (isPIntegral_natCast p) hq, Rat.cast_natCast, ZMod.natCast_self, zero_mul]

/-- A `p`-integral rational `q` remains `p`-integral after dividing by `p` iff `q ≡ 0 (mod p)`. -/
theorem isPIntegral_div_prime_iff {q : ℚ} (hq : IsPIntegral p q) :
    IsPIntegral p (q / (p : ℚ)) ↔ (q : ZMod p) = 0 := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  constructor
  · intro hdiv
    rw [show q = (p : ℚ) * (q / (p : ℚ)) by field_simp]
    exact ratCast_zmod_prime_mul hdiv
  · intro h0
    have hnum0 : (q.num : ZMod p) = 0 := by
      rw [Rat.cast_def, div_eq_zero_iff] at h0
      exact h0.resolve_right (isPIntegral_iff_den_ne_zero.mp hq)
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd q.num p).mp hnum0 with ⟨k, hk⟩
    refine isPIntegral_of_int_div (a := k) (b := (q.den : ℤ)) (by rwa [Int.natCast_dvd_natCast]) ?_
    conv_lhs => rw [← Rat.num_div_den q, hk]
    push_cast; field_simp

end PIntegralAPI

/-! ### Quarter, half, and mirror indices -/

/-- Quarter index $r = \lfloor (p + 1) / 4 \rfloor$. -/
def quarterIndex (p : ℕ) : ℕ := (p + 1) / 4

/-- Definitional equation for `quarterIndex`. -/
theorem quarterIndex_def (p : ℕ) : quarterIndex p = (p + 1) / 4 := by rfl

/-- Half index $M = (p - 1) / 2$. -/
def halfIndex (p : ℕ) : ℕ := (p - 1) / 2

/-- Definitional equation for `halfIndex`. -/
theorem halfIndex_def (p : ℕ) : halfIndex p = (p - 1) / 2 := by rfl

/-- Mirror index $p - r$ complementary to `quarterIndex p`. -/
def mirrorIndex (p : ℕ) : ℕ := p - quarterIndex p

/-- Definitional equation for `mirrorIndex`. -/
theorem mirrorIndex_def (p : ℕ) : mirrorIndex p = p - quarterIndex p := by rfl

/-- Every odd prime `p` satisfies `p = 4r + 1` (`2r = M`) or `p = 4r - 1` (`2r - 1 = M`). -/
theorem prime_four_cases {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (p = 4 * quarterIndex p + 1 ∧ 2 * quarterIndex p = halfIndex p) ∨
    (p = 4 * quarterIndex p - 1 ∧ 2 * quarterIndex p - 1 = halfIndex p) := by
  rcases (Fact.out : p.Prime).odd_of_ne_two hp with ⟨k, hk⟩
  rw [quarterIndex_def, halfIndex_def]; omega

/-- Lower bound `3 ≤ quarterIndex p` for `p ≥ 11`. -/
theorem three_le_quarterIndex {p : ℕ} (hp : 11 ≤ p) : 3 ≤ quarterIndex p := by
  rw [quarterIndex_def]; omega

/-- Upper bound `2 * quarterIndex p < p` for `p ≥ 11`. -/
theorem two_mul_quarterIndex_lt {p : ℕ} (hp : 11 ≤ p) : 2 * quarterIndex p < p := by
  rw [quarterIndex_def]; omega

/-- Upper bound `4 * quarterIndex p - 3 < p` for `p ≥ 11`. -/
theorem four_mul_quarterIndex_sub_three_lt {p : ℕ} (hp : 11 ≤ p) :
    4 * quarterIndex p - 3 < p := by rw [quarterIndex_def]; omega

/-- Strict inequality `quarterIndex p < mirrorIndex p` for `p ≥ 11`. -/
theorem quarterIndex_lt_mirrorIndex {p : ℕ} (hp : 11 ≤ p) : quarterIndex p < mirrorIndex p := by
  rw [mirrorIndex_def, quarterIndex_def]; omega

/-- Upper bound `mirrorIndex p ≤ p - 2` for `p ≥ 11`. -/
theorem mirrorIndex_le_sub_two {p : ℕ} (hp : 11 ≤ p) : mirrorIndex p ≤ p - 2 := by
  rw [mirrorIndex_def, quarterIndex_def]; omega

/-- Strict inequality `halfIndex p < p` for `p ≥ 1`. -/
theorem halfIndex_lt {p : ℕ} (hp : 1 ≤ p) : halfIndex p < p := by rw [halfIndex_def]; omega

private lemma recCoeffA_eq_intCast (n : ℕ) :
    recCoeffA n = ((4 * (n : ℤ) ^ 2 * (16 * (n : ℤ) ^ 2 - 1) : ℤ) : ℚ) := by
  rw [recCoeffA_def]; push_cast; ring

private lemma recCoeffP_eq_intCast (n : ℕ) :
    recCoeffP n = ((65 * (n : ℤ) ^ 4 + 130 * (n : ℤ) ^ 3 +
      105 * (n : ℤ) ^ 2 + 40 * (n : ℤ) + 6 : ℤ) : ℚ) := by
  rw [recCoeffP_def]; push_cast; ring

/-- The recurrence coefficient $a_r$ vanishes modulo any odd prime `p`. -/
theorem recCoeffA_quarter_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (recCoeffA (quarterIndex p) : ZMod p) = 0 := by
  rw [recCoeffA_eq_intCast, Rat.cast_intCast]; push_cast
  rw [show 16 * (quarterIndex p : ZMod p) ^ 2 - 1 =
    (4 * (quarterIndex p : ZMod p) - 1) * (4 * (quarterIndex p : ZMod p) + 1) by ring]
  rcases prime_four_cases hp with ⟨h1, _⟩ | ⟨h3, _⟩
  · have h0 : 4 * (quarterIndex p : ZMod p) + 1 = 0 := by
      simpa [Nat.cast_add, Nat.cast_mul] using
        (show ((4 * quarterIndex p + 1 : ℕ) : ZMod p) = 0 by rw [← h1, ZMod.natCast_self])
    rw [h0, mul_zero, mul_zero]
  · have hpos : 1 ≤ 4 * quarterIndex p := by
      have := (Fact.out : p.Prime).two_le; rw [quarterIndex_def]; omega
    have h0 : 4 * (quarterIndex p : ZMod p) - 1 = 0 := by
      have := (show ((4 * quarterIndex p - 1 : ℕ) : ZMod p) = 0 by rw [← h3, ZMod.natCast_self])
      rwa [Nat.cast_sub hpos, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at this
    rw [h0, zero_mul, mul_zero]

/-- The recurrence coefficient $a_{p - r}$ vanishes modulo any odd prime `p`. -/
theorem recCoeffA_mirror_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (recCoeffA (mirrorIndex p) : ZMod p) = 0 := by
  have hle : quarterIndex p ≤ p := by rw [quarterIndex_def]; omega
  have hcast : (mirrorIndex p : ZMod p) = -(quarterIndex p : ZMod p) := by
    rw [mirrorIndex_def, Nat.cast_sub hle, ZMod.natCast_self, zero_sub]
  have hq := recCoeffA_quarter_zmod hp
  rw [recCoeffA_eq_intCast, Rat.cast_intCast] at hq ⊢; push_cast at hq ⊢
  rwa [hcast, neg_sq]

/-! ### `p`-integrality of `A_n`, `C_n`, and `U_m^{(k)}` (`lem:integrality`) -/

private lemma rhoCoeff_eq_int_div (m k : ℕ) :
    rhoCoeff m k =
      ((((m : ℤ) - 2 * (k : ℤ) - 2) * (2 * (m : ℤ) + 2 * (k : ℤ) + 1) *
        ((m : ℤ) ^ 2 - 2 * ((k : ℤ) + 1) * (m : ℤ) + 4 * ((k : ℤ) + 1) ^ 2) : ℤ) : ℚ) /
      (((4 : ℕ) : ℤ) : ℚ) := by
  rw [rhoCoeff_def]; push_cast; ring

private lemma isPIntegral_of_isAperyRecurrence {p : ℕ} [Fact p.Prime] {u : ℕ → ℚ}
    (hu : IsAperyRecurrence u) (h0 : IsPIntegral p (u 0)) (h1 : IsPIntegral p (u 1))
    (hp : 11 ≤ p) : ∀ n, n ≤ p - 1 → IsPIntegral p (u n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    match n with
    | 0 => exact h0
    | 1 => exact h1
    | m + 2 =>
      rw [hu.step m, show ((m : ℚ) + 2) ^ 4 = (((m + 2) ^ 4 : ℕ) : ℚ) by push_cast; ring]
      exact isPIntegral_div_natCast (isPIntegral_sub
        (isPIntegral_mul (by rw [recCoeffP_eq_intCast]; exact isPIntegral_intCast _)
          (ih (m + 1) (by omega) (by omega)))
        (isPIntegral_mul (by rw [recCoeffA_eq_intCast]; exact isPIntegral_intCast _)
          (ih m (by omega) (by omega))))
        (not_dvd_pow_small (by omega) (by omega))

/-- `seqA n` is `p`-integral for all `0 ≤ n ≤ p - 1` and prime `p ≥ 11`. -/
theorem isPIntegral_seqA {p n : ℕ} [Fact p.Prime] (hp : 11 ≤ p) (hn : n ≤ p - 1) :
    IsPIntegral p (seqA n) :=
  isPIntegral_of_isAperyRecurrence isAperyRecurrence_seqA
    (by rw [seqA_zero]; exact isPIntegral_one)
    (by rw [seqA_one]; exact isPIntegral_natCast 6) hp n hn

/-- `seqC n` is `p`-integral for all `0 ≤ n ≤ p - 1` and prime `p ≥ 11`. -/
theorem isPIntegral_seqC {p n : ℕ} [Fact p.Prime] (hp : 11 ≤ p) (hn : n ≤ p - 1) :
    IsPIntegral p (seqC n) :=
  isPIntegral_of_isAperyRecurrence isAperyRecurrence_seqC
    (by rw [seqC_zero]; exact isPIntegral_zero)
    (by rw [seqC_one]; exact isPIntegral_one) hp n hn

private lemma weightH_eq_int_div (m : ℕ) :
    weightH m = (((m.factorial : ℤ) ^ 2 * ((2 * m).factorial : ℤ) : ℤ) : ℚ) /
      (((8 ^ m : ℕ) : ℤ) : ℚ) := by
  rw [weightH_def]; push_cast; rfl

private lemma isPIntegral_weightH {p m : ℕ} [Fact p.Prime] (hp : 11 ≤ p) :
    IsPIntegral p (weightH m) :=
  isPIntegral_of_int_div (not_dvd_int_pow (by omega) (by omega)) (weightH_eq_int_div m)

private lemma isPIntegral_altCubicSum {p m : ℕ} [Fact p.Prime] (hm : m < p) :
    IsPIntegral p (altCubicSum m) := by
  rw [altCubicSum_def]; refine isPIntegral_sum fun k hk ↦ ?_; rw [Finset.mem_range] at hk
  exact isPIntegral_of_int_div (a := (-1 : ℤ) ^ k) (b := (((k + 1) ^ 3 : ℕ) : ℤ))
    (not_dvd_int_pow (by omega) (by omega)) (by push_cast; ring)

private lemma transCoeff_denom_not_dvd {p m k : ℕ} (hp : 11 ≤ p)
    (hk : k + 1 ≤ quarterIndex p) (hm : m ≤ 2 * quarterIndex p - (k + 1)) :
    ¬ (p : ℤ) ∣ (2 * (m : ℤ) - 2 * (k : ℤ) - 1) := by
  have h4r := four_mul_quarterIndex_sub_three_lt hp
  have h3r := three_le_quarterIndex hp
  intro ⟨t, ht⟩
  have hne0 : (2 * (m : ℤ) - 2 * (k : ℤ) - 1) ≠ 0 := by omega
  have habs_lt : |2 * (m : ℤ) - 2 * (k : ℤ) - 1| < (p : ℤ) := by rw [abs_lt]; omega
  have ht0 : t ≠ 0 := fun h0 ↦ hne0 (by rw [h0, mul_zero] at ht; exact ht)
  have habs_ge : (p : ℤ) ≤ |2 * (m : ℤ) - 2 * (k : ℤ) - 1| := by
    rw [ht, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (p : ℤ))]
    have := Int.one_le_abs ht0; nlinarith
  omega

private lemma isPIntegral_transCoeff {p m k : ℕ} (hp : 11 ≤ p)
    (hk : k + 1 ≤ quarterIndex p) (hm : m ≤ 2 * quarterIndex p - (k + 1)) :
    IsPIntegral p (transCoeff m k) :=
  isPIntegral_of_int_div (a := 2) (transCoeff_denom_not_dvd hp hk hm) (by
    rw [transCoeff_def]; push_cast; ring)

/-- Both coordinates of `classicalPair m k` are `p`-integral on the triangle
`k ≤ r`, `m ≤ 2r - k` for prime `p ≥ 11`. -/
theorem isPIntegral_classicalPair {p m k : ℕ} [Fact p.Prime] (hp : 11 ≤ p)
    (hk : k ≤ quarterIndex p) (hm : m ≤ 2 * quarterIndex p - k) :
    IsPIntegral p (classicalPair m k).1 ∧ IsPIntegral p (classicalPair m k).2 := by
  induction k generalizing m with
  | zero =>
    rw [classicalPair_zero]
    have hlt : m < p := lt_of_le_of_lt (by omega) (two_mul_quarterIndex_lt hp)
    exact ⟨isPIntegral_mul (isPIntegral_weightH hp) (isPIntegral_altCubicSum hlt),
      isPIntegral_weightH hp⟩
  | succ k ih =>
    rw [classicalPair_succ]
    have h1 := ih (by omega) (by omega : m + 1 ≤ 2 * quarterIndex p - k)
    have h0 := ih (by omega) (by omega : m ≤ 2 * quarterIndex p - k)
    have ht := isPIntegral_transCoeff hp hk hm
    have hr := isPIntegral_of_int_div (not_dvd_int_natCast (p := p) (by omega) (by omega))
      (rhoCoeff_eq_int_div (m + 1) k)
    exact ⟨isPIntegral_mul ht (isPIntegral_add h1.1 (isPIntegral_mul hr h0.1)),
      isPIntegral_mul ht (isPIntegral_add h1.2 (isPIntegral_mul hr h0.2))⟩

/-! ### Quarter-range endpoint proportionality (`prop:endpoint`) -/

private lemma classicalPair_step_zmod {p m k : ℕ} [Fact p.Prime] (hp : 11 ≤ p)
    (hk : k + 1 ≤ quarterIndex p) (hm : m ≤ 2 * quarterIndex p - (k + 1))
    (hsum : 2 * (m + 1) + 2 * k + 1 = p) :
    ((classicalPair m (k + 1)).1 : ZMod p) =
      ((2 : ZMod p) / (2 * (m : ZMod p) - 2 * (k : ZMod p) - 1)) *
        ((classicalPair (m + 1) k).1 : ZMod p) ∧
    ((classicalPair m (k + 1)).2 : ZMod p) =
      ((2 : ZMod p) / (2 * (m : ZMod p) - 2 * (k : ZMod p) - 1)) *
        ((classicalPair (m + 1) k).2 : ZMod p) := by
  have h1 := isPIntegral_classicalPair (p := p) hp (by omega)
    (by omega : m + 1 ≤ 2 * quarterIndex p - k)
  have h0 := isPIntegral_classicalPair (p := p) hp (by omega)
    (by omega : m ≤ 2 * quarterIndex p - k)
  have ht := isPIntegral_transCoeff hp hk hm
  have hr := isPIntegral_of_int_div (not_dvd_int_natCast (p := p) (by omega) (by omega))
    (rhoCoeff_eq_int_div (m + 1) k)
  have hr0 : (rhoCoeff (m + 1) k : ZMod p) = 0 := by
    rw [ratCast_zmod_of_int_div (not_dvd_int_natCast (by omega) (by omega))
      (rhoCoeff_eq_int_div (m + 1) k)]
    have hmid : 2 * ((m : ZMod p) + 1) + 2 * (k : ZMod p) + 1 = 0 := by
      simpa [Nat.cast_add, Nat.cast_mul] using
        (show ((2 * (m + 1) + 2 * k + 1 : ℕ) : ZMod p) = 0 by rw [hsum, ZMod.natCast_self])
    push_cast; rw [hmid, mul_zero, zero_mul, zero_div]
  have ht_cast : (transCoeff m k : ZMod p) =
      (2 : ZMod p) / (2 * (m : ZMod p) - 2 * (k : ZMod p) - 1) := by
    rw [ratCast_zmod_of_int_div (a := 2) (transCoeff_denom_not_dvd hp hk hm) (by
      rw [transCoeff_def]; push_cast; ring)]
    push_cast; rfl
  have hcoord : ∀ x y : ℚ, IsPIntegral p x → IsPIntegral p y →
      ((transCoeff m k * (x + rhoCoeff (m + 1) k * y) : ℚ) : ZMod p) =
        ((2 : ZMod p) / (2 * (m : ZMod p) - 2 * (k : ZMod p) - 1)) * (x : ZMod p) := by
    intro x y hx hy
    rw [ratCast_zmod_mul ht (isPIntegral_add hx (isPIntegral_mul hr hy)),
      ratCast_zmod_add hx (isPIntegral_mul hr hy), ratCast_zmod_mul hr hy,
      hr0, zero_mul, add_zero, ht_cast]
  rw [classicalPair_succ]
  exact ⟨hcoord _ _ h1.1 h0.1, hcoord _ _ h1.2 h0.2⟩

private lemma classicalPair_walk_zmod {p : ℕ} [Fact p.Prime] (hp : 11 ≤ p)
    (m₀ k₀ : ℕ) (hk₀ : k₀ ≤ quarterIndex p) (hm₀ : m₀ + k₀ ≤ 2 * quarterIndex p)
    (hsum : 2 * m₀ + 2 * k₀ + 1 = p) : ∀ n ≤ k₀,
    ((classicalPair m₀ k₀).1 : ZMod p) =
      (∏ j ∈ Finset.range n,
        (2 : ZMod p) / (2 * (m₀ : ZMod p) - 2 * (k₀ : ZMod p) + 4 * (j : ZMod p) + 1)) *
      ((classicalPair (m₀ + n) (k₀ - n)).1 : ZMod p) ∧
    ((classicalPair m₀ k₀).2 : ZMod p) =
      (∏ j ∈ Finset.range n,
        (2 : ZMod p) / (2 * (m₀ : ZMod p) - 2 * (k₀ : ZMod p) + 4 * (j : ZMod p) + 1)) *
      ((classicalPair (m₀ + n) (k₀ - n)).2 : ZMod p) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have hih := ih (by omega)
    have hsub : k₀ - n = (k₀ - (n + 1)) + 1 := by omega
    have hloc := classicalPair_step_zmod (p := p) (m := m₀ + n) (k := k₀ - (n + 1)) hp
      (by omega) (by omega) (by omega)
    have hden : 2 * ((m₀ + n : ℕ) : ZMod p) - 2 * ((k₀ - (n + 1) : ℕ) : ZMod p) - 1 =
        2 * (m₀ : ZMod p) - 2 * (k₀ : ZMod p) + 4 * (n : ZMod p) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub (by omega : n + 1 ≤ k₀), Nat.cast_add, Nat.cast_one]; ring
    rw [hden] at hloc; rw [Finset.prod_range_succ]
    exact ⟨by rw [hih.1, hsub, hloc.1, mul_assoc, show m₀ + n + 1 = m₀ + (n + 1) by omega],
      by rw [hih.2, hsub, hloc.2, mul_assoc, show m₀ + n + 1 = m₀ + (n + 1) by omega]⟩

/-- Explicit modulo-$p$ reduction of $D_r$ to $U_M^{(0)}$ when $p = 4r + 1$. -/
theorem classicalDiag_quarter_zmod_one_mod_four {p : ℕ} [Fact p.Prime] (hp : 11 ≤ p)
    (hmod : p = 4 * quarterIndex p + 1) :
    ((classicalDiag (quarterIndex p)).1 : ZMod p) =
      (∏ j ∈ Finset.range (quarterIndex p), (2 : ZMod p) / (4 * (j : ZMod p) + 1)) *
        ((classicalPair (halfIndex p) 0).1 : ZMod p) ∧
    ((classicalDiag (quarterIndex p)).2 : ZMod p) =
      (∏ j ∈ Finset.range (quarterIndex p), (2 : ZMod p) / (4 * (j : ZMod p) + 1)) *
        ((classicalPair (halfIndex p) 0).2 : ZMod p) := by
  set r := quarterIndex p
  have hw := classicalPair_walk_zmod (p := p) hp r r le_rfl (by omega) (by omega) r le_rfl
  have hM : r + r = halfIndex p := by rw [halfIndex_def]; omega
  simpa only [classicalDiag_def, Nat.sub_self, hM, sub_self, zero_add] using hw

/-- Explicit modulo-$p$ reduction of $D_r$ to $U_M^{(0)}$ when $p = 4r - 1$. -/
theorem classicalDiag_quarter_zmod_three_mod_four {p : ℕ} [Fact p.Prime] (hp : 11 ≤ p)
    (hmod : p = 4 * quarterIndex p - 1) :
    ((classicalDiag (quarterIndex p)).1 : ZMod p) =
      ((21 * (quarterIndex p : ZMod p) ^ 3 / 2) *
        ∏ j ∈ Finset.range (quarterIndex p - 1), (2 : ZMod p) / (4 * (j : ZMod p) + 3)) *
        ((classicalPair (halfIndex p) 0).1 : ZMod p) ∧
    ((classicalDiag (quarterIndex p)).2 : ZMod p) =
      ((21 * (quarterIndex p : ZMod p) ^ 3 / 2) *
        ∏ j ∈ Finset.range (quarterIndex p - 1), (2 : ZMod p) / (4 * (j : ZMod p) + 3)) *
        ((classicalPair (halfIndex p) 0).2 : ZMod p) := by
  set r := quarterIndex p
  have hr3 : 3 ≤ r := three_le_quarterIndex hp
  have hstepA := classicalDiag_step_A r (by omega)
  rw [classicalDiag_def (r - 1)] at hstepA
  have hu1 := isPIntegral_classicalPair (p := p) hp (k := r - 1) (m := r) (by omega) (by omega)
  have hd0 := isPIntegral_classicalPair (p := p) hp (k := r - 1) (m := r - 1) (by omega) (by omega)
  have hc1_eq : 21 * (r : ℚ) ^ 3 / 2 = ((21 * (r : ℤ) ^ 3 : ℤ) : ℚ) / (((2 : ℕ) : ℤ) : ℚ) := by
    push_cast; ring
  have hc2_eq : (r : ℚ) ^ 6 * (4 * (r : ℚ) - 1) / 8 =
      (((r : ℤ) ^ 6 * (4 * (r : ℤ) - 1) : ℤ) : ℚ) / (((8 : ℕ) : ℤ) : ℚ) := by push_cast; ring
  have h2nd := not_dvd_int_natCast (p := p) (n := 2) (by omega) (by omega)
  have h8nd := not_dvd_int_natCast (p := p) (n := 8) (by omega) (by omega)
  have hc1 := isPIntegral_of_int_div h2nd hc1_eq
  have hc2 := isPIntegral_of_int_div h8nd hc2_eq
  have hc1_cast : ((21 * (r : ℚ) ^ 3 / 2 : ℚ) : ZMod p) = 21 * (r : ZMod p) ^ 3 / 2 := by
    rw [ratCast_zmod_of_int_div h2nd hc1_eq]; push_cast; rfl
  have hc2_zero : (((r : ℚ) ^ 6 * (4 * (r : ℚ) - 1) / 8 : ℚ) : ZMod p) = 0 := by
    rw [ratCast_zmod_of_int_div h8nd hc2_eq]
    have h4r1 : 4 * (r : ZMod p) - 1 = 0 := by
      have := (show ((4 * r - 1 : ℕ) : ZMod p) = 0 by rw [← hmod, ZMod.natCast_self])
      rwa [Nat.cast_sub (by omega : 1 ≤ 4 * r), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at this
    push_cast; rw [h4r1, mul_zero, zero_div]
  have hw := classicalPair_walk_zmod (p := p) hp r (r - 1) (by omega) (by omega) (by omega)
    (r - 1) le_rfl
  have hM : r + (r - 1) = halfIndex p := by rw [halfIndex_def]; omega
  have hden : ∀ j : ℕ, 2 * (r : ZMod p) - 2 * ((r - 1 : ℕ) : ZMod p) + 4 * (j : ZMod p) + 1 =
      4 * (j : ZMod p) + 3 := fun j ↦ by rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; ring
  simp only [Nat.sub_self, hM, hden] at hw
  have hred : ∀ x y : ℚ, IsPIntegral p x → IsPIntegral p y →
      (((21 * (r : ℚ) ^ 3 / 2) * x + ((r : ℚ) ^ 6 * (4 * (r : ℚ) - 1) / 8) * y : ℚ) : ZMod p) =
        (21 * (r : ZMod p) ^ 3 / 2) * (x : ZMod p) := fun x y hx hy ↦ by
    rw [ratCast_zmod_add (isPIntegral_mul hc1 hx) (isPIntegral_mul hc2 hy),
      ratCast_zmod_mul hc1 hx, ratCast_zmod_mul hc2 hy, hc2_zero, zero_mul, add_zero, hc1_cast]
  exact ⟨by rw [hstepA.1, hred _ _ hu1.1 hd0.1, hw.1, mul_assoc],
    by rw [hstepA.2, hred _ _ hu1.2 hd0.2, hw.2, mul_assoc]⟩

/-- The weight `weightH M` is nonzero modulo every prime `p ≥ 11`. -/
theorem weightH_half_zmod_ne_zero {p : ℕ} [Fact p.Prime] (hp : 11 ≤ p) :
    (weightH (halfIndex p) : ZMod p) ≠ 0 := by
  set M := halfIndex p with hM_def
  have h2M : 2 * M < p := by rw [hM_def, halfIndex_def]; omega
  rw [ratCast_zmod_of_int_div (not_dvd_int_pow (by omega) (by omega)) (weightH_eq_int_div M)]
  push_cast
  exact div_ne_zero
    (mul_ne_zero
      (pow_ne_zero 2 ((ZMod.natCast_eq_zero_iff _ p).not.mpr (not_dvd_factorial (by omega))))
      ((ZMod.natCast_eq_zero_iff _ p).not.mpr (not_dvd_factorial h2M)))
    (pow_ne_zero M (by simpa using zmod_natCast_ne_zero (p := p) 8 (by omega) (by omega)))

private lemma zmod_21_ne_zero {p : ℕ} [Fact p.Prime] (hp : 11 ≤ p) : (21 : ZMod p) ≠ 0 := by
  have : ¬ p ∣ 21 := fun hd ↦ by
    rcases (Fact.out : p.Prime).dvd_mul.mp (show p ∣ 3 * 7 from hd) with h | h <;>
      have := Nat.le_of_dvd (by omega) h <;> omega
  simpa using (ZMod.natCast_eq_zero_iff 21 p).not.mpr this

private lemma exists_nonzero_scalar_diag_quarter {p : ℕ} [Fact p.Prime] (hp : 11 ≤ p) :
    ∃ c : ZMod p, c ≠ 0 ∧
      ((classicalDiag (quarterIndex p)).1 : ZMod p) =
        c * ((classicalPair (halfIndex p) 0).1 : ZMod p) ∧
      ((classicalDiag (quarterIndex p)).2 : ZMod p) =
        c * ((classicalPair (halfIndex p) 0).2 : ZMod p) := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (p := p) 2 (by omega) (by omega)
  have h4r3 := four_mul_quarterIndex_sub_three_lt hp
  rcases prime_four_cases (p := p) (by omega) with ⟨h1, _⟩ | ⟨h3, _⟩
  · refine ⟨∏ j ∈ Finset.range (quarterIndex p), (2 : ZMod p) / (4 * (j : ZMod p) + 1), ?_,
      classicalDiag_quarter_zmod_one_mod_four hp h1⟩
    rw [Finset.prod_ne_zero_iff]; intro j hj; rw [Finset.mem_range] at hj
    exact div_ne_zero h2ne (by
      simpa [Nat.cast_add, Nat.cast_mul] using
        zmod_natCast_ne_zero (p := p) (4 * j + 1) (by omega) (by omega))
  · refine ⟨(21 * (quarterIndex p : ZMod p) ^ 3 / 2) *
        ∏ j ∈ Finset.range (quarterIndex p - 1), (2 : ZMod p) / (4 * (j : ZMod p) + 3), ?_,
      classicalDiag_quarter_zmod_three_mod_four hp h3⟩
    have hrne : (quarterIndex p : ZMod p) ≠ 0 := by
      have := three_le_quarterIndex hp; have := two_mul_quarterIndex_lt hp
      exact zmod_natCast_ne_zero (quarterIndex p) (by omega) (by omega)
    refine mul_ne_zero (div_ne_zero (mul_ne_zero (zmod_21_ne_zero hp) (pow_ne_zero 3 hrne)) h2ne) ?_
    rw [Finset.prod_ne_zero_iff]; intro j hj; rw [Finset.mem_range] at hj
    exact div_ne_zero h2ne (by
      simpa [Nat.cast_add, Nat.cast_mul] using
        zmod_natCast_ne_zero (p := p) (4 * j + 3) (by omega) (by omega))

private lemma diag_quarter_zmod_identities {p : ℕ} [Fact p.Prime] (hp : 11 ≤ p) :
    let s : ZMod p := ((quarterIndex p).factorial : ZMod p) ^ 7 / (2 : ZMod p) ^ quarterIndex p
    ((classicalDiag (quarterIndex p)).1 : ZMod p) =
      s * ((21 / 4 : ZMod p) * (seqC (quarterIndex p) : ZMod p)) ∧
    ((classicalDiag (quarterIndex p)).2 : ZMod p) = s * (seqA (quarterIndex p) : ZMod p) := by
  set r := quarterIndex p
  have hrlt : r < p := lt_of_le_of_lt (by omega) (two_mul_quarterIndex_lt hp)
  have h2r_nd := not_dvd_int_pow (p := p) (a := 2) (k := r) (by omega) (by omega)
  have hs_eq : (r.factorial : ℚ) ^ 7 / (2 : ℚ) ^ r =
      (((r.factorial : ℤ) ^ 7 : ℤ) : ℚ) / (((2 ^ r : ℕ) : ℤ) : ℚ) := by push_cast; rfl
  have hs_int := isPIntegral_of_int_div h2r_nd hs_eq
  have hs_cast : (((r.factorial : ℚ) ^ 7 / (2 : ℚ) ^ r : ℚ) : ZMod p) =
      (r.factorial : ZMod p) ^ 7 / (2 : ZMod p) ^ r := by
    rw [ratCast_zmod_of_int_div h2r_nd hs_eq]; push_cast; rfl
  have h4nd := not_dvd_int_natCast (p := p) (n := 4) (by omega) (by omega)
  have h214_eq : (21 / 4 : ℚ) = ((21 : ℤ) : ℚ) / (((4 : ℕ) : ℤ) : ℚ) := by push_cast; rfl
  have h214_int := isPIntegral_of_int_div h4nd h214_eq
  have h214_cast : ((21 / 4 : ℚ) : ZMod p) = (21 / 4 : ZMod p) := by
    rw [ratCast_zmod_of_int_div h4nd h214_eq]; push_cast; rfl
  have hdiag := classicalDiag_eq r
  exact ⟨by rw [hdiag.1, ratCast_zmod_mul hs_int (isPIntegral_mul h214_int
        (isPIntegral_seqC hp (by omega))),
      ratCast_zmod_mul h214_int (isPIntegral_seqC hp (by omega)), hs_cast, h214_cast],
    by rw [hdiag.2, ratCast_zmod_mul hs_int (isPIntegral_seqA hp (by omega)), hs_cast]⟩

/-- The sequence term `A_r` does not vanish modulo `p` for prime `p ≥ 11`. -/
theorem seqA_quarter_zmod_ne_zero {p : ℕ} [Fact p.Prime] (hp : 11 ≤ p) :
    (seqA (quarterIndex p) : ZMod p) ≠ 0 := by
  rcases exists_nonzero_scalar_diag_quarter hp with ⟨c, hc0, _, h2⟩
  rcases diag_quarter_zmod_identities hp with ⟨_, hD2⟩
  rw [classicalPair_zero] at h2
  intro hA0; rw [hD2, hA0, mul_zero] at h2
  exact mul_ne_zero hc0 (weightH_half_zmod_ne_zero hp) h2.symm

/-- Quarter-range congruence $\frac{21}{4} \frac{C_r}{A_r} \equiv E_M \pmod{p}$ for prime
`p ≥ 11`. -/
theorem quarter_ratio_zmod {p : ℕ} [Fact p.Prime] (hp : 11 ≤ p) :
    (21 / 4 : ZMod p) * ((seqC (quarterIndex p) : ZMod p) / (seqA (quarterIndex p) : ZMod p)) =
      (altCubicSum (halfIndex p) : ZMod p) := by
  rcases exists_nonzero_scalar_diag_quarter hp with ⟨c, hc0, h1, h2⟩
  rcases diag_quarter_zmod_identities hp with ⟨hD1, hD2⟩
  rw [classicalPair_zero] at h1 h2; dsimp only at h1 h2
  rw [ratCast_zmod_mul (isPIntegral_weightH hp)
    (isPIntegral_altCubicSum (halfIndex_lt (by omega))), hD1] at h1
  rw [hD2] at h2
  have hprod : ((21 / 4 : ZMod p) * (seqC (quarterIndex p) : ZMod p)) *
      (c * (weightH (halfIndex p) : ZMod p)) =
      (altCubicSum (halfIndex p) : ZMod p) * (seqA (quarterIndex p) : ZMod p) *
        (c * (weightH (halfIndex p) : ZMod p)) := by
    linear_combination (seqA (quarterIndex p) : ZMod p) * h1 -
      ((21 / 4 : ZMod p) * (seqC (quarterIndex p) : ZMod p)) * h2
  have hcancel := mul_right_cancel₀ (mul_ne_zero hc0 (weightH_half_zmod_ne_zero hp)) hprod
  field_simp [seqA_quarter_zmod_ne_zero hp]
  linear_combination hcancel

/-! ### Odd-weight alternating half-sum and Bernoulli congruence -/

/-- Truncated alternating sum $E_m^{(w)} = \sum_{n=1}^m (-1)^{n-1} / n^w$ of weight `w`. -/
def altOddSum (w m : ℕ) : ℚ :=
  ∑ n ∈ Finset.Icc 1 m, (-1 : ℚ) ^ (n - 1) / (n : ℚ) ^ w

/-- Definitional equation for `altOddSum`. -/
theorem altOddSum_def (w m : ℕ) :
    altOddSum w m = ∑ n ∈ Finset.Icc 1 m, (-1 : ℚ) ^ (n - 1) / (n : ℚ) ^ w := by rfl

/-- At weight `w = 3`, `altOddSum` coincides with `altCubicSum`. -/
theorem altOddSum_three (m : ℕ) : altOddSum 3 m = altCubicSum m := by
  rw [altOddSum_def, altCubicSum_def]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih,
      show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

/-- Evaluation of the Bernoulli polynomial at `1 / 2`: $B_k(1/2) = (2^{1-k} - 1) B_k$. -/
theorem bernoulli_eval_one_half (k : ℕ) :
    (Polynomial.bernoulli k).eval (1 / 2 : ℚ) = ((2 : ℚ) ^ (1 - (k : ℤ)) - 1) * bernoulli k := by
  have h := Polynomial.bernoulli_eval_raabe k 2 (by norm_num) 0
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, zero_div, Nat.cast_one, Nat.cast_ofNat, mul_zero,
    Polynomial.bernoulli_eval_zero] at h
  linear_combination h

/-- `altOddSum w m` is `p`-integral whenever `m < p`. -/
theorem isPIntegral_altOddSum {p w m : ℕ} [Fact p.Prime] (hm : m < p) :
    IsPIntegral p (altOddSum w m) := by
  rw [altOddSum_def]; refine isPIntegral_sum fun n hn ↦ ?_; rw [Finset.mem_Icc] at hn
  exact isPIntegral_of_int_div (a := (-1 : ℤ) ^ (n - 1)) (b := ((n ^ w : ℕ) : ℤ))
    (not_dvd_int_pow (by omega) (by omega)) (by push_cast; rfl)

private lemma sum_Icc_two_mul_one_sub_neg_one_pow {R : Type*} [CommRing R] (f : ℕ → R) :
    ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 (2 * m), (1 - (-1 : R) ^ (j - 1)) * f j =
      ∑ i ∈ Finset.Icc 1 m, 2 * f (2 * i)
  | 0 => by simp
  | m + 1 => by
    have h1 : Finset.Icc 1 (2 * (m + 1)) =
        insert (2 * m + 2) (insert (2 * m + 1) (Finset.Icc 1 (2 * m))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      h2, Finset.sum_insert (by simp), sum_Icc_two_mul_one_sub_neg_one_pow f m,
      show 2 * m + 2 - 1 = 2 * m + 1 by omega, show 2 * m + 1 - 1 = 2 * m by omega,
      Odd.neg_one_pow ⟨m, rfl⟩, Even.neg_one_pow ⟨m, by ring⟩,
      show 2 * (m + 1) = 2 * m + 2 by omega]
    ring

private lemma bernoulli_eval_pInt_and_zmod {p m : ℕ} [Fact p.Prime] (hm : m < p - 1)
    {x : ℚ} (hx : IsPIntegral p x) :
    IsPIntegral p ((Polynomial.bernoulli m).eval x) ∧
    (((Polynomial.bernoulli m).eval x : ℚ) : ZMod p) =
      ∑ i ∈ Finset.range (m + 1),
        ((bernoulli (m - i) : ZMod p) * (m.choose i : ZMod p)) * (x : ZMod p) ^ i := by
  have hterm : ∀ i ∈ Finset.range (m + 1),
      IsPIntegral p ((Polynomial.monomial i (bernoulli (m - i) * (m.choose i : ℚ))).eval x) := by
    intro i hi; rw [Finset.mem_range] at hi; rw [Polynomial.eval_monomial]
    exact isPIntegral_mul (isPIntegral_mul (MultipleZeta.not_dvd_den_bernoulli_of_lt (by omega))
      (isPIntegral_natCast _)) (isPIntegral_pow hx i)
  rw [Polynomial.bernoulli_def, Polynomial.eval_finsetSum]
  refine ⟨isPIntegral_sum hterm, ?_⟩
  rw [ratCast_zmod_sum hterm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi; rw [Polynomial.eval_monomial]
  have hBi : IsPIntegral p (bernoulli (m - i)) :=
    MultipleZeta.not_dvd_den_bernoulli_of_lt (by omega)
  rw [ratCast_zmod_mul (isPIntegral_mul hBi (isPIntegral_natCast _)) (isPIntegral_pow hx i),
    ratCast_zmod_mul hBi (isPIntegral_natCast _), ratCast_zmod_pow hx i, Rat.cast_natCast]

/-- General odd-weight half-sum congruence modulo `p` (`eq:odd-half-sum`):
for odd `w ≥ 3` and prime `p > w`,
$E_M^{(w)} \equiv (1 - 2^{1-w}) B_{p-w} / w \pmod{p}$. -/
theorem altOddSum_half_zmod {p w : ℕ} [Fact p.Prime]
    (hw : Odd w) (hw3 : 3 ≤ w) (hpw : w < p) :
    (altOddSum w (halfIndex p) : ZMod p) =
      (1 - ((2 : ZMod p) ^ (w - 1))⁻¹) * ((bernoulli (p - w) : ZMod p) / (w : ZMod p)) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hpw2 : w + 2 ≤ p := by rcases hw with ⟨a, ha⟩; rcases hp_odd with ⟨b, hb⟩; omega
  set M := halfIndex p with hM_def
  have h2M : 2 * M = p - 1 := by rcases hp_odd with ⟨b, hb⟩; rw [hM_def, halfIndex_def]; omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (p := p) 2 (by omega) (by omega)
  have hwne : (w : ZMod p) ≠ 0 := zmod_natCast_ne_zero w (by omega) hpw
  have hE_cast : (altOddSum w M : ZMod p) =
      ∑ j ∈ Finset.Icc 1 M, (-1 : ZMod p) ^ (j - 1) * ((j : ZMod p) ^ w)⁻¹ := by
    rw [altOddSum_def, ratCast_zmod_sum]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_Icc] at hj
      rw [ratCast_zmod_of_int_div (a := (-1 : ℤ) ^ (j - 1)) (b := ((j ^ w : ℕ) : ℤ))
        (not_dvd_int_pow (by omega) (by omega)) (by push_cast; rfl)]
      push_cast; rw [div_eq_mul_inv]
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact isPIntegral_of_int_div (a := (-1 : ℤ) ^ (j - 1)) (b := ((j ^ w : ℕ) : ℤ))
        (not_dvd_int_pow (by omega) (by omega)) (by push_cast; rfl)
  let H : ℕ → ZMod p := fun n ↦ ∑ j ∈ Finset.Icc 1 n, ((j : ZMod p) ^ w)⁻¹
  let S : ZMod p := ∑ j ∈ Finset.Icc 1 (p - 1), (-1 : ZMod p) ^ (j - 1) * ((j : ZMod p) ^ w)⁻¹
  have hS_pair : S = 2 * (altOddSum w M : ZMod p) := by
    have hsplit : Finset.Icc 1 (p - 1) = Finset.Icc 1 M ∪ Finset.Icc (M + 1) (p - 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) (p - 1)) :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
    have hsecond : ∑ j ∈ Finset.Icc (M + 1) (p - 1),
        (-1 : ZMod p) ^ (j - 1) * ((j : ZMod p) ^ w)⁻¹ =
        ∑ j ∈ Finset.Icc 1 M, (-1 : ZMod p) ^ (j - 1) * ((j : ZMod p) ^ w)⁻¹ := by
      refine Finset.sum_nbij' (fun j ↦ p - j) (fun j ↦ p - j)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega) fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hpj : ((p - j : ℕ) : ZMod p) = -(j : ZMod p) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      have hsign : (-1 : ZMod p) ^ (p - j - 1) = -((-1 : ZMod p) ^ (j - 1)) := by
        have hmul : (-1 : ZMod p) ^ (p - j - 1) * (-1 : ZMod p) ^ (j - 1) = -1 := by
          rw [← pow_add]; rcases hp_odd with ⟨b, hb⟩; exact Odd.neg_one_pow ⟨b - 1, by omega⟩
        have hsq : (-1 : ZMod p) ^ (j - 1) * (-1 : ZMod p) ^ (j - 1) = 1 := by
          rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨j - 1, by ring⟩]
        linear_combination (-1 : ZMod p) ^ (j - 1) * hmul - (-1 : ZMod p) ^ (p - j - 1) * hsq
      rw [hpj, hw.neg_pow, inv_neg, hsign]; ring
    change ∑ j ∈ Finset.Icc 1 (p - 1), (-1 : ZMod p) ^ (j - 1) * ((j : ZMod p) ^ w)⁻¹ = _
    rw [hsplit, Finset.sum_union hdisj, hsecond, ← two_mul, hE_cast]
  have hS_even : S = H (p - 1) - 2 * ((2 : ZMod p) ^ w)⁻¹ * H M := by
    have hdiff : H (p - 1) - S = 2 * ((2 : ZMod p) ^ w)⁻¹ * H M := by
      rw [show H (p - 1) - S = ∑ j ∈ Finset.Icc 1 (2 * M),
          (1 - (-1 : ZMod p) ^ (j - 1)) * ((j : ZMod p) ^ w)⁻¹ by
        simp only [H, S, ← h2M, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      rw [sum_Icc_two_mul_one_sub_neg_one_pow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow, mul_inv]; ring
    linear_combination -hdiff
  have hfermat : ∀ j ∈ Finset.Icc 1 (p - 1),
      ((j : ZMod p) ^ w)⁻¹ = (j : ZMod p) ^ (p - 1 - w) := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    exact (eq_inv_of_mul_eq_one_right (by
      rw [← pow_add, show w + (p - 1 - w) = p - 1 by omega,
        ZMod.pow_card_sub_one_eq_one (zmod_natCast_ne_zero j (by omega) (by omega))])).symm
  have hHp0 : H (p - 1) = 0 := by
    have : H (p - 1) = ((∑ j ∈ Finset.Icc 1 (p - 1), j ^ (p - 1 - w) : ℕ) : ZMod p) := by
      simp only [H, Nat.cast_sum, Nat.cast_pow]; exact Finset.sum_congr rfl hfermat
    rw [this, ZMod.natCast_eq_zero_iff]
    exact MultipleZeta.dvd_sum_Icc_pow_of_lt (by omega) (by omega)
  have hE_H : (altOddSum w M : ZMod p) = -((2 : ZMod p) ^ w)⁻¹ * H M :=
    mul_left_cancel₀ h2ne (by linear_combination -hS_pair + hS_even + hHp0)
  have hHM_pow : H M = ((∑ k ∈ Finset.range (M + 1), (k : ℚ) ^ (p - 1 - w) : ℚ) : ZMod p) := by
    have hsum_q : (∑ k ∈ Finset.range (M + 1), (k : ℚ) ^ (p - 1 - w)) =
        ((∑ k ∈ Finset.range (M + 1), k ^ (p - 1 - w) : ℕ) : ℚ) := by push_cast; rfl
    rw [hsum_q, Rat.cast_natCast,
      show Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), zero_pow (by omega : p - 1 - w ≠ 0), zero_add, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Nat.cast_pow]; exact hfermat j (by rw [Finset.mem_Icc] at hj ⊢; omega)
  have h2nd := not_dvd_int_natCast (p := p) (n := 2) (by omega) (by omega)
  have hhalf_eq : (1 / 2 : ℚ) = ((1 : ℤ) : ℚ) / (((2 : ℕ) : ℤ) : ℚ) := by push_cast; rfl
  have hM1_half : (((M + 1 : ℕ) : ℚ) : ZMod p) = ((1 / 2 : ℚ) : ZMod p) := by
    rw [Rat.cast_natCast, ratCast_zmod_of_int_div h2nd hhalf_eq]; push_cast; rw [one_div]
    have h2M1 : (2 : ZMod p) * ((M : ZMod p) + 1) = 1 := by
      have : ((2 * (M + 1) : ℕ) : ZMod p) = ((p + 1 : ℕ) : ZMod p) := by congr 1; omega
      simpa [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self] using this
    exact eq_inv_of_mul_eq_one_right h2M1
  have hB_int : IsPIntegral p (bernoulli (p - w)) :=
    MultipleZeta.not_dvd_den_bernoulli_of_lt (by omega)
  have hB_half_zmod :
      (((Polynomial.bernoulli (p - w)).eval (1 / 2 : ℚ) : ℚ) : ZMod p) =
        ((2 : ZMod p) ^ w - 1) * (bernoulli (p - w) : ZMod p) := by
    rw [bernoulli_eval_one_half (p - w)]
    have hzpow : (2 : ℚ) ^ (1 - ((p - w : ℕ) : ℤ)) =
        ((1 : ℤ) : ℚ) / (((2 ^ (p - w - 1) : ℕ) : ℤ) : ℚ) := by
      rw [show (1 - ((p - w : ℕ) : ℤ)) = -((p - w - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      push_cast; rw [one_div]
    have h2pw_nd := not_dvd_int_pow (p := p) (a := 2) (k := p - w - 1) (by omega) (by omega)
    have hinv_int := isPIntegral_of_int_div h2pw_nd hzpow
    rw [ratCast_zmod_mul (isPIntegral_sub hinv_int isPIntegral_one) hB_int,
      ratCast_zmod_sub hinv_int isPIntegral_one, ratCast_zmod_of_int_div h2pw_nd hzpow,
      Rat.cast_one]
    push_cast; rw [one_div, (eq_inv_of_mul_eq_one_left (by
      rw [← pow_add, show w + (p - w - 1) = p - 1 by omega,
        ZMod.pow_card_sub_one_eq_one h2ne])).symm]
  have hSB_zmod : -(w : ZMod p) * H M = ((2 : ZMod p) ^ w - 2) * (bernoulli (p - w) : ZMod p) := by
    have hSB := Polynomial.sum_range_pow_eq_bernoulli_sub (M + 1) (p - 1 - w)
    rw [show (p - 1 - w).succ = p - w by omega,
      show ((p - 1 - w : ℕ) : ℚ) + 1 = ((p - w : ℕ) : ℚ) by
        exact_mod_cast (show (p - 1 - w) + 1 = p - w by omega)] at hSB
    have hB1 := bernoulli_eval_pInt_and_zmod (p := p) (m := p - w) (by omega)
      (isPIntegral_natCast (M + 1))
    have hB2 := bernoulli_eval_pInt_and_zmod (p := p) (m := p - w) (by omega)
      (isPIntegral_of_int_div h2nd hhalf_eq)
    have hcast := congrArg (Rat.cast (K := ZMod p)) hSB
    rw [ratCast_zmod_mul (isPIntegral_natCast (p - w))
        (isPIntegral_sum fun k _ ↦ isPIntegral_pow (isPIntegral_natCast k) _),
      ratCast_zmod_sub hB1.1 hB_int, hB1.2, hM1_half, ← hB2.2, hB_half_zmod, ← hHM_pow,
      Rat.cast_natCast, Nat.cast_sub (by omega : w ≤ p), ZMod.natCast_self, zero_sub] at hcast
    linear_combination hcast
  have hHM : H M = -(((2 : ZMod p) ^ w - 2) / (w : ZMod p)) * (bernoulli (p - w) : ZMod p) := by
    field_simp [hwne]; linear_combination -hSB_zmod
  rw [hE_H, hHM, show (2 : ZMod p) ^ w = 2 * (2 : ZMod p) ^ (w - 1) by
    rw [← pow_succ', show w - 1 + 1 = w by omega]]
  have h2wm1 : (2 : ZMod p) ^ (w - 1) ≠ 0 := pow_ne_zero _ h2ne
  field_simp [h2ne, h2wm1, hwne]

/-- Weight-3 half-sum congruence $E_M \equiv \frac{1}{4} B_{p-3} \pmod{p}$ for prime `p ≥ 7`
(`lem:half-sum`). -/
theorem altCubicSum_half_zmod {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    (altCubicSum (halfIndex p) : ZMod p) = (4 : ZMod p)⁻¹ * (bernoulli (p - 3) : ZMod p) := by
  rw [← altOddSum_three, altOddSum_half_zmod (w := 3) (by decide) (by omega) (by omega),
    show ((2 : ZMod p) ^ (3 - 1)) = 4 by norm_num]
  have h3ne : (3 : ZMod p) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (p := p) 3 (by omega) (by omega)
  have h4ne : (4 : ZMod p) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (p := p) 4 (by omega) (by omega)
  field_simp [h3ne, h4ne]; ring

/-- Quarter-range quotient $\lambda = C_r / A_r$ is `p`-integral and satisfies
$C_r / A_r \equiv \frac{1}{21} B_{p-3} \pmod{p}$ for prime `p ≥ 11` (`eq:lambda`). -/
theorem quarter_lambda_zmod {p : ℕ} [Fact p.Prime] (hp : 11 ≤ p) :
    IsPIntegral p (seqC (quarterIndex p) / seqA (quarterIndex p)) ∧
    ((seqC (quarterIndex p) / seqA (quarterIndex p) : ℚ) : ZMod p) =
      (21 : ZMod p)⁻¹ * (bernoulli (p - 3) : ZMod p) := by
  have hrlt : quarterIndex p ≤ p - 1 := by have := two_mul_quarterIndex_lt hp; omega
  have hC := isPIntegral_seqC hp hrlt
  have hA := isPIntegral_seqA hp hrlt
  have hA0 := seqA_quarter_zmod_ne_zero hp
  refine ⟨isPIntegral_div hC hA hA0, ?_⟩
  rw [ratCast_zmod_div hC hA hA0]
  have hrat := quarter_ratio_zmod hp
  rw [altCubicSum_half_zmod (by omega)] at hrat
  have h4ne : (4 : ZMod p) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (p := p) 4 (by omega) (by omega)
  have h21ne := zmod_21_ne_zero hp
  field_simp [h4ne, h21ne] at hrat ⊢
  linear_combination hrat

end Papers.arxiv_2609_18271
