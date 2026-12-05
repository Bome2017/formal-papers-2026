module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carlos A. Cadavid, Paulina Hoyos, Jay Jorgenson, Lejla Smajlović, and J. D. Vélez,
"Diffusion Computation versus Quantum Computation: A Comparative Model for Order Finding and
Factoring", arXiv:2601.02518 (v1), https://arxiv.org/abs/2601.02518. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_02518.OrderFinding
public import Papers.arxiv_2601_02518.RCNetwork
public import Papers.arxiv_2601_02518.WeightedGraphMixing

import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.Prime

/-!
# Shared Modular Arithmetic Helpers, Example 2, and Three-Node RC-Network Instance

Shared kernel-reducible modular exponentiation and multiplicative-order helpers for the worked
numerical examples of Cadavid, Hoyos, Jorgenson, Smajlović, and Vélez (`arXiv:2601.02518v1`),
together with:

1. **Example 2 (`N = 1022117 = 1009 * 1013`, `b = 576`, `r = 5313`)**: exact order computation
   and diffusion order-finding recovery via `round (1 / dyadicHeatKernel 1022117 b n 1)`.
2. **Three-node RC-network Cayley graph (Figure 7, `N = 21`, `a = 2`, `b = a^(2^5) = 4`)**:
   dyadic oddification to the `3`-cycle subgroup `{1, 4, 16} ⊆ (ZMod 21)ˣ`, realization as a
   `2`-regular resistor network `rc21Network : ElectricalNetwork.ResistorNetwork (Fin 3)`, exact
   Laplacian identity `L = 2 I - A = -4 Δ`, and continuous-time RC diffusion ODE/sampling laws.

## Main declarations

- `Papers.arxiv_2601_02518.orderOf_eq_of_pow_eq_one`,
  `Papers.arxiv_2601_02518.powModFuel`,
  `Papers.arxiv_2601_02518.powMod64`,
  `Papers.arxiv_2601_02518.unit_pow_eq_one`,
  `Papers.arxiv_2601_02518.unit_pow_ne_one`,
  `Papers.arxiv_2601_02518.nat_modEq_one_of_powMod64`: shared modular arithmetic and exact
  multiplicative-order certification helpers.
- `Papers.arxiv_2601_02518.example2Unit`,
  `Papers.arxiv_2601_02518.example2_params`,
  `Papers.arxiv_2601_02518.orderOf_example2Unit`,
  `Papers.arxiv_2601_02518.odd_orderOf_example2Unit`,
  `Papers.arxiv_2601_02518.round_inv_dyadicHeatKernel_example2Unit_of_step_bound`: Example 2
  (`N = 1022117 = 1009 * 1013`).
- `Papers.arxiv_2601_02518.rc21BaseUnit`,
  `Papers.arxiv_2601_02518.rc21OddUnit`,
  `Papers.arxiv_2601_02518.rc21_dyadic_reduction`,
  `Papers.arxiv_2601_02518.rc21_zpowers_elements`,
  `Papers.arxiv_2601_02518.rc21_dyadic_generators`,
  `Papers.arxiv_2601_02518.rc21Network`,
  `Papers.arxiv_2601_02518.rc21Network_isRegular`,
  `Papers.arxiv_2601_02518.rc21Network_laplacianMatrix_eq`,
  `Papers.arxiv_2601_02518.rc21Network_rcVoltage_deriv_eq`: Figure 7 three-node RC-network
  instance.

## Source correspondence

Corresponds to Subsection 8.2 and Section 9, Figure 7 of `main_Jan1_PH_final.tex`
(`arXiv:2601.02518v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_02518

open scoped BigOperators Matrix
open ElectricalNetwork

/-! ### Shared arithmetic, binary modular exponentiation, and order helpers -/

/-- Prime-quotient criterion for exact multiplicative order: if `r > 0`, `b ^ r = 1`, and
`b ^ (r / p) ≠ 1` for every prime factor `p` of `r`, then `orderOf b = r`. -/
theorem orderOf_eq_of_pow_eq_one {G : Type*} [Group G] {b : G} {r : ℕ}
    (hr : 0 < r) (hpow : b ^ r = 1) (hprime : ∀ p ∈ r.primeFactors, b ^ (r / p) ≠ 1) :
    orderOf b = r := by
  have hdvd : orderOf b ∣ r := orderOf_dvd_of_pow_eq_one hpow
  by_contra hne
  obtain ⟨k, hk⟩ := hdvd
  have hk_ne_one : k ≠ 1 := fun hk1 ↦ hne (by rw [hk, hk1, mul_one])
  have hk_ne_zero : k ≠ 0 := fun hk0 ↦ by rw [hk, hk0, mul_zero] at hr; omega
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hk_ne_one
  obtain ⟨m, rfl⟩ := hp_dvd
  have hp_mem : p ∈ r.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp_prime, ⟨orderOf b * m, by rw [hk]; ring⟩, hr.ne'⟩
  have hdiv : r / p = orderOf b * m := by
    rw [show r = p * (orderOf b * m) by rw [hk]; ring, Nat.mul_div_cancel_left _ hp_prime.pos]
  exact hprime p hp_mem (by rw [hdiv, pow_mul, pow_orderOf_eq_one, one_pow])

/-- Structurally recursive binary modular exponentiation `(acc * a ^ k) % N` with fuel `f`. -/
@[expose] def powModFuel (N : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, acc, _ => acc % N
  | f + 1, a, acc, k =>
    if k = 0 then acc % N
    else powModFuel N f ((a * a) % N) (if k % 2 = 1 then (acc * a) % N else acc) (k / 2)

/-- Correctness of `powModFuel` whenever `k < 2 ^ f`. -/
theorem powModFuel_eq (N : ℕ) :
    ∀ f a acc k : ℕ, k < 2 ^ f → powModFuel N f a acc k = (acc * a ^ k) % N
  | 0, a, acc, k, hk => by
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp [powModFuel]
  | f + 1, a, acc, k, hk => by
    simp only [powModFuel]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp only [hk0, ↓reduceIte]
      have hk2 : k / 2 < 2 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
        simpa [pow_succ] using hk
      rw [powModFuel_eq N f ((a * a) % N) (if k % 2 = 1 then (acc * a) % N else acc) (k / 2) hk2]
      have hsq : ((a * a) % N) ^ (k / 2) % N = (a ^ (2 * (k / 2))) % N := by
        rw [← Nat.pow_mod, ← pow_two, ← pow_mul]
      split_ifs with hodd
      · have hk_split : k = 1 + 2 * (k / 2) := by omega
        calc ((acc * a) % N * ((a * a) % N) ^ (k / 2)) % N
            = ((acc * a) * ((a * a) % N) ^ (k / 2)) % N := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (((acc * a) % N) * (((a * a) % N) ^ (k / 2) % N)) % N := by rw [Nat.mul_mod]
          _ = (((acc * a) % N) * (a ^ (2 * (k / 2)) % N)) % N := by rw [hsq]
          _ = ((acc * a) * a ^ (2 * (k / 2))) % N := by rw [← Nat.mul_mod]
          _ = (acc * a ^ k) % N := by rw [mul_assoc, ← pow_succ', add_comm, ← hk_split]
      · have hk_split : k = 2 * (k / 2) := by omega
        calc (acc * ((a * a) % N) ^ (k / 2)) % N
            = ((acc % N) * (((a * a) % N) ^ (k / 2) % N)) % N := by rw [Nat.mul_mod]
          _ = ((acc % N) * (a ^ (2 * (k / 2)) % N)) % N := by rw [hsq]
          _ = (acc * a ^ (2 * (k / 2))) % N := by rw [← Nat.mul_mod]
          _ = (acc * a ^ k) % N := by rw [← hk_split]

/-- Fast kernel-reducible binary modular exponentiation `a ^ k % N` for `k < 2 ^ 64`. -/
@[expose] def powMod64 (a k N : ℕ) : ℕ :=
  powModFuel N 64 (a % N) 1 k

/-- Unfolding lemma for `powMod64`. -/
lemma powMod64_def (a k N : ℕ) : powMod64 a k N = powModFuel N 64 (a % N) 1 k :=
  rfl

/-- Correctness of `powMod64` for exponents `k < 2 ^ 64`. -/
theorem powMod64_eq {a k N : ℕ} (hk : k < 2 ^ 64) : powMod64 a k N = a ^ k % N := by
  rw [powMod64_def, powModFuel_eq N 64 (a % N) 1 k hk, one_mul, ← Nat.pow_mod]

/-- Equality of natural casts to `ZMod N` from modular congruence. -/
theorem zmod_natCast_eq_of_mod_eq {N a b : ℕ} (h : a % N = b % N) :
    (a : ZMod N) = (b : ZMod N) :=
  (ZMod.natCast_eq_natCast_iff a b N).mpr h

/-- Power evaluation in `ZMod N` from `powMod64`. -/
theorem zmod_pow_eq_of_powMod64 {N a k r : ℕ} (hk : k < 2 ^ 64) (hr : r < N)
    (h : powMod64 a k N = r) :
    ((a : ZMod N)) ^ k = (r : ZMod N) := by
  rw [← Nat.cast_pow]
  refine zmod_natCast_eq_of_mod_eq ?_
  rw [← powMod64_eq hk, h, Nat.mod_eq_of_lt hr]

/-- Modular congruence `a ^ k ≡ 1 [MOD N]` from `powMod64 a k N = 1`. -/
theorem nat_modEq_one_of_powMod64 {N a k : ℕ} (hk : k < 2 ^ 64) (hN : 1 < N)
    (h : powMod64 a k N = 1) :
    a ^ k ≡ 1 [MOD N] := by
  change a ^ k % N = 1 % N
  rw [← powMod64_eq hk, h, Nat.mod_eq_of_lt hN]

/-- Distinct residues below `N` map to distinct elements of `ZMod N`. -/
theorem zmod_natCast_ne_of_ne {N a b : ℕ} (ha : a < N) (hb : b < N) (hne : a ≠ b) :
    (a : ZMod N) ≠ (b : ZMod N) := by
  have : NeZero N := ⟨by omega⟩
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  exact hne hval

/-- Any residue `r` with `r + 1 < N` is not equal to `-1` in `ZMod N`. -/
theorem zmod_natCast_ne_neg_one {N r : ℕ} (hN : 1 < N) (hr : r + 1 < N) :
    (r : ZMod N) ≠ -1 := by
  intro h
  have hadd : (r : ZMod N) + (1 : ZMod N) = 0 := by rw [h, neg_add_cancel]
  have hcast : ((r + 1 : ℕ) : ZMod N) = ((0 : ℕ) : ZMod N) := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    exact hadd
  exact zmod_natCast_ne_of_ne hr (by omega) (by omega) hcast

/-- Unit power equals `1` in `(ZMod N)ˣ` from `powMod64 a k N = 1`. -/
theorem unit_pow_eq_one {N a b k : ℕ} {hinv : (a : ZMod N) * (b : ZMod N) = 1}
    (hk : k < 2 ^ 64) (hN : 1 < N) (h : powMod64 a k N = 1) :
    (Units.mkOfMulEqOne (a : ZMod N) (b : ZMod N) hinv) ^ k = 1 := by
  ext
  rw [Units.val_pow_eq_pow_val, Units.val_mkOfMulEqOne, Units.val_one]
  simpa using zmod_pow_eq_of_powMod64 hk hN h

/-- Unit power is not `1` in `(ZMod N)ˣ` from `powMod64 a k N = r` with `1 ≠ r < N`. -/
theorem unit_pow_ne_one {N a b k r : ℕ} {hinv : (a : ZMod N) * (b : ZMod N) = 1}
    (hk : k < 2 ^ 64) (hN : 1 < N) (hr : r < N) (hr1 : r ≠ 1) (h : powMod64 a k N = r) :
    (Units.mkOfMulEqOne (a : ZMod N) (b : ZMod N) hinv) ^ k ≠ 1 := by
  intro heq
  have hv : (a : ZMod N) ^ k = ((1 : ℕ) : ZMod N) := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val heq
  have hp := zmod_pow_eq_of_powMod64 hk hr h
  exact zmod_natCast_ne_of_ne hr hN hr1 (hp.symm.trans hv)

/-- Modular inverse witness `(a * b) % N = 1` lifts to `(a : ZMod N) * (b : ZMod N) = 1`. -/
theorem zmod_mul_eq_one_of_mod {N a b : ℕ} (hN : 1 < N) (h : (a * b) % N = 1) :
    (a : ZMod N) * (b : ZMod N) = 1 := by
  rw [← Nat.cast_mul]
  simpa using zmod_natCast_eq_of_mod_eq (N := N) (a := a * b) (b := 1)
    (by rw [h, Nat.mod_eq_of_lt hN])

/-- For a product `N = p * q` of two distinct primes, `N.primeFactors = {p, q}` of cardinality
`2`. -/
theorem card_primeFactors_mul_of_primes {N p q : ℕ} (hN : N = p * q)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
    N.primeFactors = {p, q} ∧ N.primeFactors.card = 2 := by
  have hpf : N.primeFactors = {p, q} := by
    rw [hN, Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
    ext x
    simp [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨hpf, by rw [hpf, Finset.card_pair hne]⟩

/-! ### Example 2: `N = 1022117 = 1009 * 1013`, `b = 576` -/

/-- The unit `b = 576 ∈ (ZMod 1022117)ˣ` from Example 2, with inverse `715127`. -/
def example2Unit : (ZMod 1022117)ˣ :=
  Units.mkOfMulEqOne (576 : ZMod 1022117) (715127 : ZMod 1022117)
    (by exact zmod_mul_eq_one_of_mod (by norm_num) (by norm_num))

/-- Residue and inverse characterization for `example2Unit`. -/
theorem example2Unit_def :
    (example2Unit : ZMod 1022117) = 576 ∧
      ((example2Unit⁻¹ : (ZMod 1022117)ˣ) : ZMod 1022117) = 715127 := by
  unfold example2Unit
  exact ⟨rfl, rfl⟩

@[simp]
theorem val_example2Unit : (example2Unit : ZMod 1022117) = 576 :=
  example2Unit_def.1

/-- Arithmetic parameters for Example 2 (`N = 1022117 = 1009 * 1013`, `b = 576`, `M = 20`). -/
theorem example2_params :
    1022117 = 1009 * 1013 ∧ Nat.Prime 1009 ∧ Nat.Prime 1013 ∧ Odd 1022117 ∧
      (Nat.primeFactors 1022117).card = 2 ∧ Nat.Coprime 576 1022117 ∧
      dyadicBound 1022117 = 20 := by
  have hp1 : Nat.Prime 1009 := by norm_num
  have hp2 : Nat.Prime 1013 := by norm_num
  have hcard :=
    (card_primeFactors_mul_of_primes (N := 1022117) (by norm_num) hp1 hp2 (by norm_num)).2
  refine ⟨by norm_num, hp1, hp2, ⟨511058, by norm_num⟩, hcard, by norm_num, ?_⟩
  rw [dyadicBound_def]
  norm_num

/-- The multiplicative order of `576` modulo `1022117` equals `5313 = 3 * 7 * 11 * 23`. -/
theorem orderOf_example2Unit : orderOf example2Unit = 5313 := by
  unfold example2Unit
  have hpow :
      (Units.mkOfMulEqOne (576 : ZMod 1022117) (715127 : ZMod 1022117)
        (by exact zmod_mul_eq_one_of_mod (by norm_num) (by norm_num))) ^ 5313 = 1 :=
    unit_pow_eq_one (by norm_num) (by norm_num) (by decide : powMod64 576 5313 1022117 = 1)
  have hpf : (5313 : ℕ).primeFactors = {3, 7, 11, 23} := by
    have h5313 : (5313 : ℕ) = 3 * (7 * (11 * 23)) := by norm_num
    rw [h5313, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      (by norm_num : Nat.Prime 3).primeFactors, (by norm_num : Nat.Prime 7).primeFactors,
      (by norm_num : Nat.Prime 11).primeFactors, (by norm_num : Nat.Prime 23).primeFactors]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  refine orderOf_eq_of_pow_eq_one (by norm_num) hpow fun p hp ↦ ?_
  rw [hpf] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact unit_pow_ne_one (r := 861051) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide)
  · exact unit_pow_ne_one (r := 866116) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide)
  · exact unit_pow_ne_one (r := 120072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide)
  · exact unit_pow_ne_one (r := 278485) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide)

/-- The multiplicative order of `example2Unit` is odd (`5313 = 2 * 2656 + 1`). -/
theorem odd_orderOf_example2Unit : Odd (orderOf example2Unit) := by
  rw [orderOf_example2Unit]
  exact ⟨2656, by norm_num⟩

/-- For every step count `n` above the theoretical diffusion bound
`4 * (dyadicBound 1022117 + 1) * (log_2 1022117 + 2)`, rounding `1 / p_n(1)` recovers `5313`. -/
theorem round_inv_dyadicHeatKernel_example2Unit_of_step_bound {n : ℕ}
    (hn : 4 * ((dyadicBound 1022117 : ℝ) + 1) * (Real.logb 2 (1022117 : ℝ) + 2) ≤ (n : ℝ)) :
    round (1 / dyadicHeatKernel 1022117 example2Unit n 1) = 5313 := by
  have hn' :
      4 * (((Nat.log 2 1022117 + 1 : ℕ) : ℝ) + 1) * (Real.logb 2 (1022117 : ℝ) + 2) ≤ (n : ℝ) := by
    rwa [← dyadicBound_def]
  simpa [orderOf_example2Unit] using
    round_inv_dyadicHeatKernel_one_eq_orderOf_of_step_bound (N := 1022117) (by norm_num)
      example2Unit hn'

/-! ### Three-node RC-network Cayley graph (Figure 7: `N = 21`, `a = 2`, `b = a^(2^5) = 4`) -/

/-- The initial base `a = 2 ∈ (ZMod 21)ˣ` in Figure 7, with inverse `11`. -/
def rc21BaseUnit : (ZMod 21)ˣ :=
  Units.mkOfMulEqOne (2 : ZMod 21) (11 : ZMod 21)
    (by exact zmod_mul_eq_one_of_mod (by norm_num) (by norm_num))

/-- Residue and inverse characterization for `rc21BaseUnit`. -/
theorem rc21BaseUnit_def :
    (rc21BaseUnit : ZMod 21) = 2 ∧ ((rc21BaseUnit⁻¹ : (ZMod 21)ˣ) : ZMod 21) = 11 := by
  unfold rc21BaseUnit
  exact ⟨rfl, rfl⟩

@[simp]
theorem val_rc21BaseUnit : (rc21BaseUnit : ZMod 21) = 2 :=
  rc21BaseUnit_def.1

/-- The oddified element `b = a ^ (2 ^ dyadicBound 21) = 2 ^ 32 ≡ 4 (mod 21)` in Figure 7. -/
def rc21OddUnit : (ZMod 21)ˣ :=
  rc21BaseUnit ^ (2 ^ dyadicBound 21)

/-- Unfolding lemma for `rc21OddUnit`. -/
theorem rc21OddUnit_def : rc21OddUnit = rc21BaseUnit ^ (2 ^ dyadicBound 21) := by
  unfold rc21OddUnit; rfl

/-- Dyadic oddification for `N = 21`, `a = 2`: `dyadicBound 21 = 5`, `orderOf a = 6`,
`b = a ^ 32 = 4`, and `orderOf b = 3`. -/
theorem rc21_dyadic_reduction :
    dyadicBound 21 = 5 ∧ orderOf rc21BaseUnit = 6 ∧
      (rc21OddUnit : ZMod 21) = 4 ∧ orderOf rc21OddUnit = 3 := by
  have hM : dyadicBound 21 = 5 := by rw [dyadicBound_def]; norm_num
  have hb_val : (rc21OddUnit : ZMod 21) = 4 := by
    rw [rc21OddUnit_def, hM, Units.val_pow_eq_pow_val, val_rc21BaseUnit]
    simpa using zmod_pow_eq_of_powMod64 (N := 21) (a := 2) (k := 32) (r := 4)
      (by norm_num) (by norm_num) (by decide)
  have hord_a : orderOf rc21BaseUnit = 6 := by
    unfold rc21BaseUnit
    have hpow6 :
        (Units.mkOfMulEqOne (2 : ZMod 21) (11 : ZMod 21)
          (by exact zmod_mul_eq_one_of_mod (by norm_num) (by norm_num))) ^ 6 = 1 :=
      unit_pow_eq_one (by norm_num) (by norm_num) (by decide : powMod64 2 6 21 = 1)
    have hpf6 : (6 : ℕ).primeFactors = {2, 3} :=
      (card_primeFactors_mul_of_primes (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    refine orderOf_eq_of_pow_eq_one (by norm_num) hpow6 fun p hp ↦ ?_
    rw [hpf6] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact unit_pow_ne_one (r := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by decide)
    · exact unit_pow_ne_one (r := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by decide)
  have hord_b : orderOf rc21OddUnit = 3 := by
    have hpow3 : rc21OddUnit ^ 3 = 1 := by
      ext
      rw [Units.val_pow_eq_pow_val, hb_val]
      simpa using zmod_pow_eq_of_powMod64 (N := 21) (a := 4) (k := 3) (r := 1)
        (by norm_num) (by norm_num) (by decide)
    have hpf3 : (3 : ℕ).primeFactors = {3} := (by norm_num : Nat.Prime 3).primeFactors
    refine orderOf_eq_of_pow_eq_one (by norm_num) hpow3 fun p hp ↦ ?_
    rw [hpf3, Finset.mem_singleton] at hp
    subst hp
    intro h
    have hv : ((4 : ℕ) : ZMod 21) = ((1 : ℕ) : ZMod 21) := by
      simpa [hb_val] using congrArg Units.val h
    exact zmod_natCast_ne_of_ne (by norm_num) (by norm_num) (by norm_num) hv
  exact ⟨hM, hord_a, hb_val, hord_b⟩

/-- The cyclic subgroup `Subgroup.zpowers rc21OddUnit` has cardinality `3` and underlying residue
set `{1, 4, 16}` in `ZMod 21`. -/
theorem rc21_zpowers_elements :
    Fintype.card (Subgroup.zpowers rc21OddUnit) = 3 ∧
      (Finset.univ.image fun x : Subgroup.zpowers rc21OddUnit ↦ ((x : (ZMod 21)ˣ) : ZMod 21)) =
        ({1, 4, 16} : Finset (ZMod 21)) := by
  have hcard : Fintype.card (Subgroup.zpowers rc21OddUnit) = 3 := by
    rw [Fintype.card_zpowers, rc21_dyadic_reduction.2.2.2]
  refine ⟨hcard, ?_⟩
  have hb_val := rc21_dyadic_reduction.2.2.1
  refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x.2
    have hmod : rc21OddUnit ^ k = rc21OddUnit ^ (k % 3).toNat := by
      have hord3 : (orderOf rc21OddUnit : ℤ) = 3 := by
        exact_mod_cast rc21_dyadic_reduction.2.2.2
      have hnn : 0 ≤ k % 3 := Int.emod_nonneg k (by norm_num)
      rw [← zpow_mod_orderOf, hord3, ← zpow_natCast, Int.toNat_of_nonneg hnn]
    have hlt : (k % 3).toNat < 3 := by
      have h1 : k % 3 < 3 := Int.emod_lt_of_pos k (by norm_num)
      have h2 : 0 ≤ k % 3 := Int.emod_nonneg k (by norm_num)
      omega
    have hx_eq : ((x : (ZMod 21)ˣ) : ZMod 21) = (4 : ZMod 21) ^ (k % 3).toNat := by
      rw [← hk, hmod, Units.val_pow_eq_pow_val, hb_val]
    rw [hx_eq]
    interval_cases (k % 3).toNat <;> decide
  · have h3 : ({1, 4, 16} : Finset (ZMod 21)).card = 3 := by decide
    have himg :
        (Finset.univ.image
          fun x : Subgroup.zpowers rc21OddUnit ↦ ((x : (ZMod 21)ˣ) : ZMod 21)).card = 3 := by
      rw [Finset.card_image_of_injective _ fun x y hxy ↦
        Subtype.ext (Units.ext hxy), Finset.card_univ, hcard]
    rw [h3, himg]

/-- For every dyadic exponent `t : ℕ`, the unordered generator pair
`{b ^ (2 ^ t), b ^ (-(2 ^ t : ℤ))}` (equivalently `{b ^ (2 ^ t), (b ^ (2 ^ t))⁻¹}`) equals
`{4, 16}` in `ZMod 21`, so the dyadic Cayley graph on `⟨4⟩ = {1, 4, 16}` is a `3`-cycle. -/
theorem rc21_dyadic_generators (t : ℕ) :
    ({((rc21OddUnit ^ (2 ^ t) : (ZMod 21)ˣ) : ZMod 21),
      ((rc21OddUnit ^ (-(2 ^ t : ℤ)) : (ZMod 21)ˣ) : ZMod 21)} : Finset (ZMod 21)) =
      ({4, 16} : Finset (ZMod 21)) ∧
    ({((rc21OddUnit ^ (2 ^ t) : (ZMod 21)ˣ) : ZMod 21),
      (((rc21OddUnit ^ (2 ^ t))⁻¹ : (ZMod 21)ˣ) : ZMod 21)} : Finset (ZMod 21)) =
      ({4, 16} : Finset (ZMod 21)) := by
  have hzpow : rc21OddUnit ^ (-(2 ^ t : ℤ)) = (rc21OddUnit ^ (2 ^ t))⁻¹ := by
    have hcast : ((2 ^ t : ℕ) : ℤ) = (2 : ℤ) ^ t := by push_cast; rfl
    rw [← hcast, zpow_neg, zpow_natCast]
  suffices hinv_pair :
      ({((rc21OddUnit ^ (2 ^ t) : (ZMod 21)ˣ) : ZMod 21),
        (((rc21OddUnit ^ (2 ^ t))⁻¹ : (ZMod 21)ˣ) : ZMod 21)} : Finset (ZMod 21)) =
        ({4, 16} : Finset (ZMod 21)) by
    exact ⟨by rw [hzpow, hinv_pair], hinv_pair⟩
  have hb_val := rc21_dyadic_reduction.2.2.1
  have hord := rc21_dyadic_reduction.2.2.2
  have hmod : 2 ^ t % 3 = 1 ∨ 2 ^ t % 3 = 2 := by
    clear hzpow
    induction t with
    | zero => left; norm_num
    | succ t ih =>
      rcases ih with h1 | h2
      · right; rw [pow_succ, Nat.mul_mod, h1]
      · left; rw [pow_succ, Nat.mul_mod, h2]
  have hpow : rc21OddUnit ^ (2 ^ t) = rc21OddUnit ^ (2 ^ t % 3) := by
    rw [← pow_mod_orderOf, hord]
  have hpow3 : rc21OddUnit ^ 3 = 1 := hord ▸ pow_orderOf_eq_one rc21OddUnit
  have hsq_val : (4 : ZMod 21) ^ 2 = 16 := by
    simpa using zmod_pow_eq_of_powMod64 (N := 21) (a := 4) (k := 2) (r := 16)
      (by norm_num) (by norm_num) (by decide)
  have hinv_eq : rc21OddUnit⁻¹ = rc21OddUnit ^ 2 := by
    apply mul_left_cancel (a := rc21OddUnit)
    rw [mul_inv_cancel, ← pow_succ', show 2 + 1 = 3 from rfl, hpow3]
  rcases hmod with h1 | h2
  · have hp : ((rc21OddUnit ^ (2 ^ t) : (ZMod 21)ˣ) : ZMod 21) = 4 := by
      rw [hpow, h1, pow_one, hb_val]
    have hi : (((rc21OddUnit ^ (2 ^ t))⁻¹ : (ZMod 21)ˣ) : ZMod 21) = 16 := by
      rw [hpow, h1, pow_one, hinv_eq, Units.val_pow_eq_pow_val, hb_val, hsq_val]
    rw [hp, hi]
  · have hp : ((rc21OddUnit ^ (2 ^ t) : (ZMod 21)ˣ) : ZMod 21) = 16 := by
      rw [hpow, h2, Units.val_pow_eq_pow_val, hb_val, hsq_val]
    have hi : (((rc21OddUnit ^ (2 ^ t))⁻¹ : (ZMod 21)ˣ) : ZMod 21) = 4 := by
      have hsq_inv : (rc21OddUnit ^ 2)⁻¹ = rc21OddUnit := by
        apply mul_left_cancel (a := rc21OddUnit ^ 2)
        rw [mul_inv_cancel, ← pow_succ, show 2 + 1 = 3 from rfl, hpow3]
      rw [hpow, h2, hsq_inv, hb_val]
    rw [hp, hi]
    ext x; simp [or_comm]

/-- Three-node unit-conductance `3`-cycle resistor network on `Fin 3` representing the RC-circuit
realization of the `N = 21`, `b = 4` Cayley graph in Figure 7 (`g_{ij} = 1` for `i ≠ j` and `0` on
the diagonal). -/
def rc21Network : ResistorNetwork (Fin 3) where
  conductance i j := if i = j then 0 else 1
  conductance_nonneg i j := by split_ifs <;> norm_num
  conductance_symm i j := by simp only [eq_comm]
  conductance_self i := by simp

/-- Unfolding lemma for `rc21Network.conductance`. -/
lemma rc21Network_conductance_def (i j : Fin 3) :
    rc21Network.conductance i j = if i = j then 0 else 1 := by
  unfold rc21Network; rfl

/-- Entrywise conductance evaluation for `rc21Network`. -/
@[simp, grind =]
lemma rc21Network_conductance_apply (i j : Fin 3) :
    rc21Network.conductance i j = if i = j then 0 else 1 := by
  unfold rc21Network; rfl

/-- `rc21Network` is `2`-regular (`d(i) = 2` at every node `i : Fin 3`). -/
theorem rc21Network_isRegular : IsRegular rc21Network 2 := by
  rw [isRegular_iff]
  intro i
  rw [degree_def]
  fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num

/-- Relation between the RC-network graph Laplacian `rc21Network.laplacianMatrix` on `Fin 3` and
the discrete probabilistic Laplacian of `rc21Network`: `L = 2 I - A = -4 Δ`. -/
theorem rc21Network_laplacianMatrix_eq :
    rc21Network.laplacianMatrix =
        (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - adjMatrix rc21Network ∧
      rc21Network.laplacianMatrix = (-4 : ℝ) • probLaplacian rc21Network 2 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three, probLaplacian_apply] <;> norm_num

/-- Continuous-time RC diffusion ODE on `rc21Network` (`C · d/dt V(t) = -L V(t)` for `C ≠ 0`). -/
theorem rc21Network_rcVoltage_deriv_eq {C : ℝ} (hC : C ≠ 0) (V₀ : Fin 3 → ℝ) (t : ℝ) :
    C • deriv (rcVoltage rc21Network C V₀) t =
      -(rc21Network.laplacianMatrix *ᵥ rcVoltage rc21Network C V₀ t) :=
  rcVoltage_deriv_eq rc21Network hC V₀ t

/-- Exact discrete-time sampling identity `V(n Δt) = (W_{Δt})^n V₀` for `rc21Network`. -/
theorem rc21Network_rcVoltage_nat_mul (C Δt : ℝ) (V₀ : Fin 3 → ℝ) (n : ℕ) :
    rcVoltage rc21Network C V₀ ((n : ℝ) * Δt) = (rcSampledOp rc21Network C Δt ^ n) *ᵥ V₀ :=
  rcVoltage_nat_mul rc21Network C Δt V₀ n

end Papers.arxiv_2601_02518
