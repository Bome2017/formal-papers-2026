module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Baker, "The sesquicentennial of the
   prime number $2^{127} - 1$", arXiv:2608.05319, https://arxiv.org/abs/2608.05319. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LucasLehmer

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lucas Sequences, Primitive Prime Divisors, and Lucas's Primality Criterion

This module formalizes the first part of Matthew Baker, *The sesquicentennial of the prime
number $2^{127} - 1$* (`arXiv:2608.05319`), covering the companion Lucas sequence $(L_n)$, its
relationship with the Fibonacci sequence $(F_n)$, primitive prime divisors of Fibonacci numbers,
Lucas's primality criterion for Mersenne numbers, and the binary chessboard squaring recurrence
$r_k = L_{2^k}$.

## Main declarations

- `lucas`: the companion Lucas sequence $L_0 = 2$, $L_1 = 1$, $L_{n+1} = L_n + L_{n-1}$.
- `fib_two_mul_eq_fib_mul_lucas`: the identity $F_{2n} = F_n L_n$.
- `gcd_fib_lucas_dvd_two`: the greatest common divisor property $\gcd(F_n, L_n) \mid 2$.
- `IsPrimitivePrimeDivisor`: primitive prime divisor predicate on positive indices $1 \le m < n$,
  alongside `IsPrimitivePrimeDivisorRaw` documenting the $m = 0$ index subtlety for $F_0 = 0$.
- `lucas_primitive_prime_divisor`: Lucas's theorem that any primitive prime divisor $q \ne 5$ of
  $F_n$ satisfies $q \equiv \pm 1 \pmod{n}$.
- `lucas_mersenne_sufficient`: Proposition 1, showing that for $p \ge 3$ prime, if
  $M_p \mid L_{2^{p-1}}$ then $M_p = 2^p - 1$ is prime.
- `lucasTwoPow` and `lucasTwoPow_succ`: the chessboard sequence $r_k = L_{2^k}$ satisfying
  $r_{k+1} = r_k^2 - 2$ for $k \ge 1$.

## Source correspondence

- `Lucas-Lehmer.tex`: equation `eq:F2n` (lines 134–136),
  primitive prime divisor definition and theorem (lines 139–143), Proposition 1 (lines 148–183),
  and the recurrence $r_k = L_{2^k}$ (lines 192–194).

## Formalization Notes

In `Lucas-Lehmer.tex` lines 139–142, a primitive prime divisor $q$ of $a_n$ is defined by
requiring $q \nmid a_m$ for all $0 \le m < n$. When $a_k = F_k$, $F_0 = 0$ is divisible by every
prime $q$, so the literal condition with $0 \le m < n$ fails for all $n \ge 1$. Restricting to
$1 \le m < n$ recovers the intended notion used in lines 143 and 168.
-/

@[expose] public section

namespace Papers.arxiv_2608_05319

/-- The companion Lucas sequence $L_0 = 2$, $L_1 = 1$, $L_{n+2} = L_n + L_{n+1}$. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas n + lucas (n + 1)

@[simp]
theorem lucas_zero : lucas 0 = 2 := rfl

@[simp]
theorem lucas_one : lucas 1 = 1 := rfl

@[simp]
theorem lucas_add_two (n : ℕ) : lucas (n + 2) = lucas n + lucas (n + 1) := rfl

private theorem one_le_lucas (n : ℕ) : 1 ≤ lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k ih1 ih2 => rw [lucas_add_two]; omega

private theorem two_le_lucas_two_mul_add_two (n : ℕ) : 2 ≤ lucas (2 * n + 2) := by
  rw [lucas_add_two]
  have h1 := one_le_lucas (2 * n)
  have h2 := one_le_lucas (2 * n + 1)
  omega

/-- Expression for $L_n$ in terms of adjacent Fibonacci numbers: $L_{n+1} = F_n + F_{n+2}$
for $n \ge 0$. -/
theorem lucas_succ_eq_fib (n : ℕ) : lucas (n + 1) = Nat.fib n + Nat.fib (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [Nat.fib_add_two]
  | more k ih1 ih2 =>
    have hf2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    have hf3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    have hf4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
    rw [show k + 1 + 1 = k + 2 by ring, lucas_add_two, ih1, ih2]
    rw [show k + 1 + 2 = k + 3 by ring, show k + 2 + 2 = k + 4 by ring]
    omega

/-- The duplication identity $F_{2n} = F_n L_n$ for all $n \ge 0$ (`eq:F2n`). -/
theorem fib_two_mul_eq_fib_mul_lucas (n : ℕ) : Nat.fib (2 * n) = Nat.fib n * lucas n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [Nat.fib_two_mul, lucas_succ_eq_fib]
    congr 1
    rw [Nat.fib_add_two]
    omega

/-- Relation $L_n + F_n = 2 F_{n+1}$ for all $n \ge 0$. -/
theorem lucas_add_fib_eq_two_fib_succ (n : ℕ) : lucas n + Nat.fib n = 2 * Nat.fib (n + 1) := by
  cases n with
  | zero => simp
  | succ k =>
    rw [lucas_succ_eq_fib, show k + 1 + 1 = k + 2 by ring, Nat.fib_add_two]
    ring

/-- Fundamental identity $L_n^2 - 5 F_n^2 = 4 (-1)^n$ in `ℤ`. -/
theorem lucas_sq_sub_five_fib_sq (n : ℕ) :
    (lucas n : ℤ) ^ 2 - 5 * (Nat.fib n : ℤ) ^ 2 = 4 * (-1 : ℤ) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num
  | more k ih1 ih2 =>
    have hL : (lucas (k + 2) : ℤ) = (lucas k : ℤ) + (lucas (k + 1) : ℤ) := by
      exact_mod_cast lucas_add_two k
    have hF : (Nat.fib (k + 2) : ℤ) = (Nat.fib k : ℤ) + (Nat.fib (k + 1) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := k)
    have hcross : (lucas k : ℤ) * (lucas (k + 1) : ℤ) -
        5 * (Nat.fib k : ℤ) * (Nat.fib (k + 1) : ℤ) = 2 * (-1 : ℤ) ^ k := by
      have hL1 : (lucas (k + 1) : ℤ) = 2 * (Nat.fib (k + 2) : ℤ) - (Nat.fib (k + 1) : ℤ) := by
        have h := lucas_add_fib_eq_two_fib_succ (k + 1)
        have hidx : k + 1 + 1 = k + 2 := by ring
        rw [hidx] at h
        omega
      have hL0 : (lucas k : ℤ) = 2 * (Nat.fib (k + 1) : ℤ) - (Nat.fib k : ℤ) := by
        have := lucas_add_fib_eq_two_fib_succ k
        omega
      have hc : (Nat.fib (k + 1) : ℤ) ^ 2 - (Nat.fib k : ℤ) * (Nat.fib (k + 2) : ℤ) =
          (-1 : ℤ) ^ k := by
        clear hL hF hL1 hL0 ih1 ih2
        induction k with
        | zero => norm_num
        | succ m ihm =>
          have hFm : (Nat.fib (m + 2) : ℤ) = (Nat.fib m : ℤ) + (Nat.fib (m + 1) : ℤ) := by
            exact_mod_cast Nat.fib_add_two (n := m)
          have hFm1 : (Nat.fib (m + 3) : ℤ) =
              (Nat.fib (m + 1) : ℤ) + (Nat.fib (m + 2) : ℤ) := by
            exact_mod_cast Nat.fib_add_two (n := m + 1)
          have hsub : (Nat.fib (m + 2) : ℤ) - (Nat.fib (m + 1) : ℤ) = (Nat.fib m : ℤ) := by
            linarith
          calc
            (Nat.fib (m + 2) : ℤ) ^ 2 - (Nat.fib (m + 1) : ℤ) * (Nat.fib (m + 3) : ℤ)
              = (Nat.fib (m + 2) : ℤ) ^ 2 -
                  (Nat.fib (m + 1) : ℤ) * ((Nat.fib (m + 1) : ℤ) + (Nat.fib (m + 2) : ℤ)) := by
                rw [hFm1]
            _ = -((Nat.fib (m + 1) : ℤ) ^ 2 -
                  ((Nat.fib (m + 2) : ℤ) - (Nat.fib (m + 1) : ℤ)) * (Nat.fib (m + 2) : ℤ)) := by
                ring
            _ = -((Nat.fib (m + 1) : ℤ) ^ 2 - (Nat.fib m : ℤ) * (Nat.fib (m + 2) : ℤ)) := by
                rw [hsub]
            _ = -((-1 : ℤ) ^ m) := by rw [ihm]
            _ = (-1 : ℤ) ^ (m + 1) := by rw [pow_succ]; ring
      calc
        (lucas k : ℤ) * (lucas (k + 1) : ℤ) - 5 * (Nat.fib k : ℤ) * (Nat.fib (k + 1) : ℤ)
          = (2 * (Nat.fib (k + 1) : ℤ) - (Nat.fib k : ℤ)) *
              (2 * ((Nat.fib k : ℤ) + (Nat.fib (k + 1) : ℤ)) - (Nat.fib (k + 1) : ℤ)) -
              5 * (Nat.fib k : ℤ) * (Nat.fib (k + 1) : ℤ) := by
            rw [hL0, hL1, hF]
        _ = 2 * ((Nat.fib (k + 1) : ℤ) ^ 2 -
              (Nat.fib k : ℤ) * ((Nat.fib k : ℤ) + (Nat.fib (k + 1) : ℤ))) := by ring
        _ = 2 * ((Nat.fib (k + 1) : ℤ) ^ 2 - (Nat.fib k : ℤ) * (Nat.fib (k + 2) : ℤ)) := by
            rw [hF]
        _ = 2 * (-1 : ℤ) ^ k := by rw [hc]
    calc
      (lucas (k + 2) : ℤ) ^ 2 - 5 * (Nat.fib (k + 2) : ℤ) ^ 2
        = ((lucas k : ℤ) + (lucas (k + 1) : ℤ)) ^ 2 -
            5 * ((Nat.fib k : ℤ) + (Nat.fib (k + 1) : ℤ)) ^ 2 := by rw [hL, hF]
      _ = ((lucas k : ℤ) ^ 2 - 5 * (Nat.fib k : ℤ) ^ 2) +
            ((lucas (k + 1) : ℤ) ^ 2 - 5 * (Nat.fib (k + 1) : ℤ) ^ 2) +
            2 * ((lucas k : ℤ) * (lucas (k + 1) : ℤ) -
              5 * (Nat.fib k : ℤ) * (Nat.fib (k + 1) : ℤ)) := by ring
      _ = 4 * (-1 : ℤ) ^ k + 4 * (-1 : ℤ) ^ (k + 1) + 2 * (2 * (-1 : ℤ) ^ k) := by
          rw [ih1, ih2, hcross]
      _ = 4 * (-1 : ℤ) ^ (k + 2) := by
          rw [pow_succ (-1 : ℤ) (k + 1), pow_succ (-1 : ℤ) k]
          ring

/-- Greatest common divisor property $\gcd(F_n, L_n) \mid 2$ for all $n \ge 0$. -/
theorem gcd_fib_lucas_dvd_two (n : ℕ) : Nat.gcd (Nat.fib n) (lucas n) ∣ 2 := by
  have hd1 : Nat.gcd (Nat.fib n) (lucas n) ∣ Nat.fib n := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd (Nat.fib n) (lucas n) ∣ lucas n := Nat.gcd_dvd_right _ _
  have hsum : Nat.gcd (Nat.fib n) (lucas n) ∣ 2 * Nat.fib (n + 1) := by
    rw [← lucas_add_fib_eq_two_fib_succ]
    exact dvd_add hd2 hd1
  have hcop : Nat.Coprime (Nat.gcd (Nat.fib n) (lucas n)) (Nat.fib (n + 1)) :=
    (Nat.fib_coprime_fib_succ n).coprime_dvd_left hd1
  exact hcop.dvd_of_dvd_mul_right hsum

/-- Greatest common divisor of Fibonacci numbers: $\gcd(F_m, F_n) = F_{\gcd(m, n)}$. -/
theorem gcd_fib_eq_fib_gcd (m n : ℕ) : Nat.gcd (Nat.fib m) (Nat.fib n) = Nat.fib (Nat.gcd m n) :=
  (Nat.fib_gcd m n).symm

/-- Verbatim primitive prime divisor predicate from `Lucas-Lehmer.tex` lines 139–142
including $m = 0$. -/
def IsPrimitivePrimeDivisorRaw (a : ℕ → ℤ) (n q : ℕ) : Prop :=
  q.Prime ∧ (q : ℤ) ∣ a n ∧ ∀ m : ℕ, m < n → ¬ ((q : ℤ) ∣ a m)

/-- Counterexample showing that for the Fibonacci sequence ($F_0 = 0$), no prime satisfies
`IsPrimitivePrimeDivisorRaw` at any index $n \ge 1$. -/
theorem not_isPrimitivePrimeDivisorRaw_fib {n q : ℕ} (hn : 1 ≤ n) :
    ¬ IsPrimitivePrimeDivisorRaw (fun k ↦ (Nat.fib k : ℤ)) n q := by
  rintro ⟨_, _, h⟩
  exact h 0 hn (by simp)

/-- Repaired primitive prime divisor predicate restricting to positive indices $1 \le m < n$. -/
def IsPrimitivePrimeDivisor (a : ℕ → ℤ) (n q : ℕ) : Prop :=
  q.Prime ∧ (q : ℤ) ∣ a n ∧ ∀ m : ℕ, 1 ≤ m → m < n → ¬ ((q : ℤ) ∣ a m)

/-- Any prime divisor $q$ of $F_{2^p}$ not dividing $F_{2^{p-1}}$ is a primitive prime divisor
of $F_{2^p}$ on positive indices $1 \le m < 2^p$. -/
theorem isPrimitivePrimeDivisor_fib_two_pow {p q : ℕ} (hq : q.Prime)
    (hdvd : q ∣ Nat.fib (2 ^ p)) (hndvd : ¬ (q ∣ Nat.fib (2 ^ (p - 1)))) :
    IsPrimitivePrimeDivisor (fun k ↦ (Nat.fib k : ℤ)) (2 ^ p) q := by
  refine ⟨hq, Int.ofNat_dvd.mpr hdvd, fun m hm1 hmlt hqm ↦ ?_⟩
  have hqm' : q ∣ Nat.fib m := Int.ofNat_dvd.mp hqm
  have hgcd_dvd : q ∣ Nat.fib (Nat.gcd m (2 ^ p)) := by
    rw [← gcd_fib_eq_fib_gcd]
    exact Nat.dvd_gcd hqm' hdvd
  obtain ⟨k, hk_le, hgcd_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right m (2 ^ p))
  have hk_lt : k < p := by
    by_contra hge
    push Not at hge
    have hpow_le : 2 ^ p ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hge
    have hdvd_m : 2 ^ k ∣ m := hgcd_eq ▸ Nat.gcd_dvd_left m (2 ^ p)
    exact Nat.not_le_of_gt hmlt (le_trans hpow_le (Nat.le_of_dvd hm1 hdvd_m))
  have hk_le_pred : k ≤ p - 1 := Nat.le_pred_of_lt hk_lt
  have hpow_dvd : 2 ^ k ∣ 2 ^ (p - 1) := Nat.pow_dvd_pow 2 hk_le_pred
  have hfib_dvd : Nat.fib (Nat.gcd m (2 ^ p)) ∣ Nat.fib (2 ^ (p - 1)) := by
    rw [hgcd_eq]
    exact Nat.isDvdSequence_fib (a := 2 ^ k) (b := 2 ^ (p - 1)) hpow_dvd
  exact hndvd (dvd_trans hgcd_dvd hfib_dvd)

section LucasPrimitiveDivisor

private theorem fib_two_dvd_iff (n : ℕ) : 2 ∣ Nat.fib n ↔ 3 ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => decide
    | 2 => decide
    | k + 3 =>
      have h1 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      have h2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
      have h3 : Nat.fib (k + 3) = Nat.fib k + 2 * Nat.fib (k + 1) := by omega
      rw [h3, Nat.dvd_add_left (dvd_mul_right 2 _), ih k (by omega)]
      omega

private theorem fib_zmod_formula (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (k : ℕ) :
    let φ : QuadraticAlgebra (ZMod q) 5 0 := ⟨(2 : ZMod q)⁻¹, (2 : ZMod q)⁻¹⟩
    let ψ : QuadraticAlgebra (ZMod q) 5 0 := ⟨(2 : ZMod q)⁻¹, -(2 : ZMod q)⁻¹⟩
    φ ^ k - ψ ^ k = (Nat.fib k : QuadraticAlgebra (ZMod q) 5 0) * QuadraticAlgebra.omega := by
  intro φ ψ
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := by
      have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
      rwa [ZMod.natCast_eq_zero_iff] at this
    exact hq2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left (Fact.out : q.Prime).ne_one)
  have hφ_sq : φ ^ 2 = φ + 1 := by
    ext <;> simp [φ, sq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;>
      field_simp [htwo] <;> ring
  have hψ_sq : ψ ^ 2 = ψ + 1 := by
    ext <;> simp [ψ, sq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;>
      field_simp [htwo] <;> ring
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    ext <;> simp [φ, ψ]; field_simp [htwo]; ring
  | more m ih1 ih2 =>
    have hpow_φ : φ ^ (m + 2) = φ ^ m + φ ^ (m + 1) := by
      calc
        φ ^ (m + 2) = φ ^ m * φ ^ 2 := by ring
        _ = φ ^ m * (φ + 1) := by rw [hφ_sq]
        _ = φ ^ m + φ ^ (m + 1) := by ring
    have hpow_ψ : ψ ^ (m + 2) = ψ ^ m + ψ ^ (m + 1) := by
      calc
        ψ ^ (m + 2) = ψ ^ m * ψ ^ 2 := by ring
        _ = ψ ^ m * (ψ + 1) := by rw [hψ_sq]
        _ = ψ ^ m + ψ ^ (m + 1) := by ring
    rw [hpow_φ, hpow_ψ, add_sub_add_comm, ih1, ih2, Nat.fib_add_two]
    push_cast
    ring

private theorem fib_dvd_pred_of_legendre_one {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hleg : legendreSym q 5 = 1) : q ∣ Nat.fib (q - 1) := by
  have hq : q.Prime := Fact.out
  have h5_ne : ((5 : ℤ) : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 5 := by
      have : ((5 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
      rwa [ZMod.natCast_eq_zero_iff] at this
    exact hq5 ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd |>.resolve_left hq.ne_one)
  obtain ⟨s, hs⟩ := (legendreSym.eq_one_iff q h5_ne).mp hleg
  have hs_sq : s ^ 2 = (5 : ZMod q) := by
    have : s * s = (5 : ZMod q) := by simpa using hs.symm
    simpa [sq] using this
  have hs_ne : s ≠ 0 := by
    intro hs0
    rw [hs0, zero_pow two_ne_zero] at hs_sq
    exact h5_ne (by simpa using hs_sq.symm)
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := by
      have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
      rwa [ZMod.natCast_eq_zero_iff] at this
    exact hq2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hq.ne_one)
  let f : QuadraticAlgebra (ZMod q) 5 0 →+* ZMod q :=
    (QuadraticAlgebra.lift ⟨s, by simpa using hs.symm⟩).toRingHom
  have hf_apply (z : QuadraticAlgebra (ZMod q) 5 0) : f z = z.re + z.im * s := by
    have hz : z = QuadraticAlgebra.C z.re + z.im • QuadraticAlgebra.omega := by
      ext <;> simp
    rw [hz]
    simp [f, Algebra.smul_def, mul_comm]
  let φ : QuadraticAlgebra (ZMod q) 5 0 := ⟨(2 : ZMod q)⁻¹, (2 : ZMod q)⁻¹⟩
  let ψ : QuadraticAlgebra (ZMod q) 5 0 := ⟨(2 : ZMod q)⁻¹, -(2 : ZMod q)⁻¹⟩
  have hprod : f φ * f ψ = -1 := by
    rw [hf_apply, hf_apply]
    simp only [φ, ψ]
    have hcalc : ((2 : ZMod q)⁻¹ + (2 : ZMod q)⁻¹ * s) * ((2 : ZMod q)⁻¹ + -(2 : ZMod q)⁻¹ * s) =
        ((2 : ZMod q)⁻¹) ^ 2 * (1 - s ^ 2) := by ring
    rw [hcalc, hs_sq]
    field_simp [htwo]
    norm_num
  have hfφ_ne : f φ ≠ 0 := left_ne_zero_of_mul (by rw [hprod]; exact neg_ne_zero.mpr one_ne_zero)
  have hfψ_ne : f ψ ≠ 0 := right_ne_zero_of_mul (by rw [hprod]; exact neg_ne_zero.mpr one_ne_zero)
  have hpow_φ : f φ ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hfφ_ne
  have hpow_ψ : f ψ ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hfψ_ne
  have hform := congrArg f (fib_zmod_formula q hq2 (q - 1))
  rw [map_sub, map_pow, map_pow, hpow_φ, hpow_ψ, sub_self, map_mul, map_natCast] at hform
  have hfω : f QuadraticAlgebra.omega = s := by simp [hf_apply]
  rw [hfω] at hform
  have hfib_zero : (Nat.fib (q - 1) : ZMod q) = 0 :=
    (mul_eq_zero.mp hform.symm).resolve_right hs_ne
  rwa [ZMod.natCast_eq_zero_iff] at hfib_zero

private theorem fib_dvd_succ_of_legendre_neg_one {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    (hleg : legendreSym q 5 = -1) : q ∣ Nat.fib (q + 1) := by
  have hq : q.Prime := Fact.out
  have hnsq : ¬ IsSquare (5 : ZMod q) := by
    simpa using (legendreSym.eq_neg_one_iff q).mp hleg
  have hnsq_fact : Fact (¬ IsSquare (5 : ZMod q)) := ⟨hnsq⟩
  have hq_odd : Odd q := hq.odd_of_ne_two hq2
  have hω_pow : (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod q) 5 0) ^ q =
      -QuadraticAlgebra.omega := by
    have hq_split : q = 2 * (q / 2) + 1 := (Nat.two_mul_div_two_add_one_of_odd hq_odd).symm
    calc
      (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod q) 5 0) ^ q
        = QuadraticAlgebra.omega ^ (2 * (q / 2) + 1) := by rw [← hq_split]
      _ = (QuadraticAlgebra.omega ^ 2) ^ (q / 2) * QuadraticAlgebra.omega := by ring
      _ = (QuadraticAlgebra.C (5 : ZMod q)) ^ (q / 2) * QuadraticAlgebra.omega := by
          have hω2 : (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod q) 5 0) ^ 2 =
              QuadraticAlgebra.C 5 := by
            ext <;> simp [sq, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
          rw [hω2]
      _ = QuadraticAlgebra.C ((5 : ZMod q) ^ (q / 2)) * QuadraticAlgebra.omega := by
          rw [← QuadraticAlgebra.C_pow]
      _ = QuadraticAlgebra.C ((legendreSym q 5 : ℤ) : ZMod q) * QuadraticAlgebra.omega := by
          congr 2
          simpa using (legendreSym.eq_pow q (5 : ℤ)).symm
      _ = -QuadraticAlgebra.omega := by
          rw [hleg]
          ext <;> simp
  have hchar : CharP (QuadraticAlgebra (ZMod q) 5 0) q :=
    charP_of_injective_algebraMap QuadraticAlgebra.C_injective q
  have hfrob (z : QuadraticAlgebra (ZMod q) 5 0) : z ^ q = star z := by
    have hz : z = QuadraticAlgebra.C z.re + QuadraticAlgebra.C z.im * QuadraticAlgebra.omega := by
      ext <;> simp
    rw [hz, add_pow_char, mul_pow, ← QuadraticAlgebra.C_pow, ← QuadraticAlgebra.C_pow,
      ZMod.pow_card, ZMod.pow_card, hω_pow]
    ext <;> simp
  let φ : QuadraticAlgebra (ZMod q) 5 0 := ⟨(2 : ZMod q)⁻¹, (2 : ZMod q)⁻¹⟩
  let ψ : QuadraticAlgebra (ZMod q) 5 0 := ⟨(2 : ZMod q)⁻¹, -(2 : ZMod q)⁻¹⟩
  have hstar_φ : star φ = ψ := by ext <;> simp [φ, ψ]
  have hstar_ψ : star ψ = φ := by ext <;> simp [φ, ψ]
  have hφ_pow : φ ^ (q + 1) = φ * ψ := by
    rw [pow_succ', hfrob, hstar_φ]
  have hψ_pow : ψ ^ (q + 1) = ψ * φ := by
    rw [pow_succ', hfrob, hstar_ψ]
  have hform := fib_zmod_formula q hq2 (q + 1)
  dsimp only at hform
  rw [hφ_pow, hψ_pow, mul_comm ψ φ, sub_self] at hform
  have hre := congrArg QuadraticAlgebra.im hform.symm
  simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_natCast, QuadraticAlgebra.re_natCast,
    QuadraticAlgebra.im_omega, QuadraticAlgebra.re_omega, mul_one, mul_zero, add_zero,
    QuadraticAlgebra.im_zero] at hre
  rwa [ZMod.natCast_eq_zero_iff] at hre

end LucasPrimitiveDivisor

/-- Lucas's theorem (line 143): if $q \ne 5$ is a primitive prime divisor of $F_n$ ($n \ge 1$),
then $n \mid q - 1$ or $n \mid q + 1$, i.e., $q \equiv \pm 1 \pmod{n}$. -/
theorem lucas_primitive_prime_divisor {n q : ℕ} (hn : 1 ≤ n) (hq5 : q ≠ 5)
    (hprim : IsPrimitivePrimeDivisor (fun k ↦ (Nat.fib k : ℤ)) n q) :
    n ∣ q - 1 ∨ n ∣ q + 1 := by
  obtain ⟨hq, hdvd_int, hmin⟩ := hprim
  have hdvd : q ∣ Nat.fib n := Int.ofNat_dvd.mp hdvd_int
  by_cases hq2 : q = 2
  · subst hq2
    have h3n : 3 ∣ n := (fib_two_dvd_iff n).mp hdvd
    have hn_eq : n = 3 := by
      by_contra hne
      have h3lt : 3 < n := lt_of_le_of_ne (Nat.le_of_dvd hn h3n) (Ne.symm hne)
      exact hmin 3 (by decide) h3lt (by decide)
    subst hn_eq
    exact Or.inr dvd_rfl
  · have hq_fact : Fact q.Prime := ⟨hq⟩
    have h5_ne : ((5 : ℤ) : ZMod q) ≠ 0 := by
      intro h
      have hd : q ∣ 5 := by
        have : ((5 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
        rwa [ZMod.natCast_eq_zero_iff] at this
      exact hq5 ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd |>.resolve_left hq.ne_one)
    rcases legendreSym.eq_one_or_neg_one q h5_ne with hleg | hleg
    · left
      have hfib_pred : q ∣ Nat.fib (q - 1) :=
        @fib_dvd_pred_of_legendre_one q hq_fact hq2 hq5 hleg
      have hgcd_dvd : q ∣ Nat.fib (Nat.gcd n (q - 1)) := by
        rw [← gcd_fib_eq_fib_gcd]
        exact Nat.dvd_gcd hdvd hfib_pred
      have hq_ge3 : 3 ≤ q := Nat.lt_of_le_of_ne hq.two_le (Ne.symm hq2)
      have hgcd_pos : 1 ≤ Nat.gcd n (q - 1) := Nat.gcd_pos_of_pos_left _ hn
      have hgcd_eq : Nat.gcd n (q - 1) = n := by
        by_contra hne
        have hlt : Nat.gcd n (q - 1) < n :=
          lt_of_le_of_ne (Nat.gcd_le_left _ (by omega)) hne
        exact hmin _ hgcd_pos hlt (Int.ofNat_dvd.mpr hgcd_dvd)
      exact Nat.gcd_eq_left_iff_dvd.mp hgcd_eq
    · right
      have hfib_succ : q ∣ Nat.fib (q + 1) :=
        @fib_dvd_succ_of_legendre_neg_one q hq_fact hq2 hleg
      have hgcd_dvd : q ∣ Nat.fib (Nat.gcd n (q + 1)) := by
        rw [← gcd_fib_eq_fib_gcd]
        exact Nat.dvd_gcd hdvd hfib_succ
      have hgcd_pos : 1 ≤ Nat.gcd n (q + 1) := Nat.gcd_pos_of_pos_left _ hn
      have hgcd_eq : Nat.gcd n (q + 1) = n := by
        by_contra hne
        have hlt : Nat.gcd n (q + 1) < n :=
          lt_of_le_of_ne (Nat.gcd_le_left _ (by omega)) hne
        exact hmin _ hgcd_pos hlt (Int.ofNat_dvd.mpr hgcd_dvd)
      exact Nat.gcd_eq_left_iff_dvd.mp hgcd_eq

private theorem not_five_dvd_mersenne_of_odd {p : ℕ} (hp : Odd p) : ¬ (5 ∣ mersenne p) := by
  obtain ⟨k, rfl⟩ := hp
  have hmod : 2 ^ (2 * k + 1) % 5 = 2 ∨ 2 ^ (2 * k + 1) % 5 = 3 := by
    induction k with
    | zero => left; decide
    | succ m ih =>
      have hpow : 2 ^ (2 * (m + 1) + 1) = 4 * 2 ^ (2 * m + 1) := by ring
      rw [hpow]
      omega
  have hpos : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_two_pow
  dsimp [mersenne]
  set x := 2 ^ (2 * k + 1)
  omega

/-- Proposition 1 (`Lucas-Lehmer.tex` lines 148–150): for $p \ge 3$ prime, if
$M_p \mid L_{2^{p-1}}$, then $M_p = 2^p - 1$ is prime. -/
theorem lucas_mersenne_sufficient {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hdvd : mersenne p ∣ lucas (2 ^ (p - 1))) : (mersenne p).Prime := by
  have hMp_gt1 : 1 < mersenne p := one_lt_mersenne.mpr (by omega)
  refine Nat.prime_def_minFac.mpr ⟨hMp_gt1, ?_⟩
  by_contra hne
  set q := (mersenne p).minFac
  have hq : q.Prime := Nat.minFac_prime hMp_gt1.ne'
  have hq_dvd_Mp : q ∣ mersenne p := Nat.minFac_dvd (mersenne p)
  have hq_dvd_L : q ∣ lucas (2 ^ (p - 1)) := dvd_trans hq_dvd_Mp hdvd
  have hp_split : 2 ^ p = 2 * 2 ^ (p - 1) := by
    have : p = (p - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hq_dvd_F2p : q ∣ Nat.fib (2 ^ p) := by
    rw [hp_split, fib_two_mul_eq_fib_mul_lucas]
    exact dvd_mul_of_dvd_right hq_dvd_L _
  have hq_ndvd_Fhalf : ¬ (q ∣ Nat.fib (2 ^ (p - 1))) := by
    intro hq_dvd_F
    have hgcd_dvd : q ∣ Nat.gcd (Nat.fib (2 ^ (p - 1))) (lucas (2 ^ (p - 1))) :=
      Nat.dvd_gcd hq_dvd_F hq_dvd_L
    have hq_dvd_two : q ∣ 2 := dvd_trans hgcd_dvd (gcd_fib_lucas_dvd_two (2 ^ (p - 1)))
    have hq_le_two : q ≤ 2 := Nat.le_of_dvd zero_lt_two hq_dvd_two
    have hq_eq2 : q = 2 := le_antisymm hq_le_two hq.two_le
    have hodd : Odd (mersenne p) := mersenne_odd.mpr (by omega)
    exact hodd.not_two_dvd_nat (hq_eq2 ▸ hq_dvd_Mp)
  have hprim : IsPrimitivePrimeDivisor (fun k ↦ (Nat.fib k : ℤ)) (2 ^ p) q :=
    isPrimitivePrimeDivisor_fib_two_pow hq hq_dvd_F2p hq_ndvd_Fhalf
  have hq5 : q ≠ 5 := by
    intro hq5
    exact not_five_dvd_mersenne_of_odd (hp.odd_of_ne_two (by omega)) (hq5 ▸ hq_dvd_Mp)
  have hcong : 2 ^ p ∣ q - 1 ∨ 2 ^ p ∣ q + 1 :=
    lucas_primitive_prime_divisor Nat.one_le_two_pow hq5 hprim
  have hq_le_Mp : q ≤ mersenne p := Nat.le_of_dvd (mersenne_pos.mpr (by omega)) hq_dvd_Mp
  have hpos_2p : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have hq_lt_2p : q < 2 ^ p := by
    dsimp [mersenne] at hq_le_Mp
    set x2p := 2 ^ p
    omega
  have hq_ge_Mp : mersenne p ≤ q := by
    rcases hcong with h1 | h2
    · exfalso
      have hpos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
      have hle : 2 ^ p ≤ q - 1 := Nat.le_of_dvd hpos h1
      omega
    · have hle : 2 ^ p ≤ q + 1 := Nat.le_of_dvd (Nat.succ_pos q) h2
      dsimp [mersenne]
      set x2p := 2 ^ p
      omega
  exact hne (le_antisymm hq_le_Mp hq_ge_Mp)

/-- The sequence $r_k = L_{2^k}$ used in Lucas's chessboard calculation (lines 192–194). -/
def lucasTwoPow (k : ℕ) : ℕ :=
  lucas (2 ^ k)

@[simp]
theorem lucasTwoPow_def (k : ℕ) : lucasTwoPow k = lucas (2 ^ k) := rfl

theorem lucasTwoPow_zero : lucasTwoPow 0 = 1 := rfl

theorem lucasTwoPow_one : lucasTwoPow 1 = 3 := rfl

/-- Doubling identity $L_{2n} = L_n^2 - 2 (-1)^n$ in `ℤ`. -/
theorem lucas_two_mul_int (n : ℕ) :
    (lucas (2 * n) : ℤ) = (lucas n : ℤ) ^ 2 - 2 * (-1 : ℤ) ^ n := by
  have hF2n : (Nat.fib (2 * n) : ℤ) = (Nat.fib n : ℤ) * (lucas n : ℤ) := by
    exact_mod_cast fib_two_mul_eq_fib_mul_lucas n
  have h1 := lucas_sq_sub_five_fib_sq (2 * n)
  have h2 := lucas_sq_sub_five_fib_sq n
  have hneg : (-1 : ℤ) ^ (2 * n) = 1 := by
    rw [pow_mul]
    norm_num
  rw [hneg, hF2n] at h1
  have hsq : (lucas (2 * n) : ℤ) ^ 2 = ((lucas n : ℤ) ^ 2 - 2 * (-1 : ℤ) ^ n) ^ 2 := by
    linear_combination h1 - (lucas n : ℤ) ^ 2 * h2 - 4 * hneg
  have hpos1 : (0 : ℤ) ≤ (lucas (2 * n) : ℤ) := Int.natCast_nonneg _
  have hpos2 : (0 : ℤ) ≤ (lucas n : ℤ) ^ 2 - 2 * (-1 : ℤ) ^ n := by
    cases n with
    | zero => norm_num
    | succ m =>
      have hL_ge1 : (1 : ℤ) ≤ (lucas (m + 1) : ℤ) := by
        exact_mod_cast one_le_lucas (m + 1)
      have hneg_le : (-1 : ℤ) ^ (m + 1) ≤ 1 := by
        rcases Nat.even_or_odd (m + 1) with he | ho
        · rw [he.neg_one_pow]
        · rw [ho.neg_one_pow]; norm_num
      nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg_eq
  · exact heq
  · exfalso
    have hL_pos : (1 : ℤ) ≤ (lucas (2 * n) : ℤ) := by
      exact_mod_cast one_le_lucas (2 * n)
    linarith

/-- Recurrence $r_{k+1} = r_k^2 - 2$ for all $k \ge 1$ (`Lucas-Lehmer.tex` line 192). -/
theorem lucasTwoPow_succ {k : ℕ} (hk : 1 ≤ k) :
    lucasTwoPow (k + 1) = lucasTwoPow k ^ 2 - 2 := by
  dsimp [lucasTwoPow]
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have heven : Even (2 ^ k) := even_two.pow_of_ne_zero (by omega)
  have hneg : (-1 : ℤ) ^ (2 ^ k) = 1 := heven.neg_one_pow
  have hmul := lucas_two_mul_int (2 ^ k)
  rw [hneg] at hmul
  have hge2 : 2 ≤ lucas (2 ^ k) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hpow2 : 2 ^ (1 + m) = 2 * 2 ^ m := by ring
    have hm_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hm_pos
    have hidx : 2 ^ (1 + m) = 2 * r + 2 := by omega
    rw [hidx]
    exact two_le_lucas_two_mul_add_two r
  have hge2_sq : 2 ≤ lucas (2 ^ k) ^ 2 := by nlinarith
  rw [hpow]
  zify [hge2_sq]
  linarith

end Papers.arxiv_2608_05319
