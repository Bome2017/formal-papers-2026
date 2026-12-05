module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carlos A. Cadavid, Paulina Hoyos, Jay Jorgenson, Lejla Smajlović, and J. D. Vélez,
"Diffusion Computation versus Quantum Computation: A Comparative Model for Order Finding and
Factoring", arXiv:2601.02518 (v1), https://arxiv.org/abs/2601.02518. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_02518.ExampleCore
public import Papers.arxiv_2601_02518.OrderOddification

import Mathlib.Tactic.NormNum.Prime

/-!
# Examples 3, 4, and 5: Cycle-Collision Certificates, Running-GCD Stabilization, and Factoring

Formalization of Subsections 8.3--8.5 of Cadavid, Hoyos, Jorgenson, Smajlović, and
Vélez (`arXiv:2601.02518v1`), verifying exact multiplicative orders, reduced cycle-difference
certificates $D_{\min}$, running-gcd stabilization via `runningGcd`, and nontrivial square-root
divisor extraction $\gcd(a^{D/2} \mp 1, N)$ across three composite moduli:

1. **Example 3 (`F_5 = 2^{32} + 1 = 4294967297 = 641 * 6700417`, `a = 3945765912`)**: ten
   collision certificates, stabilization of `runningGcd` to $r = 6700416$ from collision #2
   onward, and factor recovery `6700417` and `641`.
2. **Example 4 (`N = 8219999 = 251 * 32749`, `a = 7081686`)**: ten collision certificates,
   stabilization of `runningGcd` to $r = 682250$ from collision #2 onward, and factor recovery
   `32749` and `251`.
3. **Example 5 (`N = 1099551473989 = 1048589 * 1048601`, `a = 750796458253`)**: intermediate
   attempt-3 certificate, exact order $r = 39269620600$, and single-collision factorization at
   $D_{\min} = 101 r$ recovering `1048589` and `1048601`.

## Main declarations

- `Papers.arxiv_2601_02518.fermatFive`,
  `Papers.arxiv_2601_02518.example3Unit`,
  `Papers.arxiv_2601_02518.example3Collisions`,
  `Papers.arxiv_2601_02518.example3_params`,
  `Papers.arxiv_2601_02518.orderOf_example3Unit`,
  `Papers.arxiv_2601_02518.example3_collision_table`,
  `Papers.arxiv_2601_02518.example3_order_to_factor`: Example 3 ($F_5 = 641 \cdot 6700417$).
- `Papers.arxiv_2601_02518.example4Unit`,
  `Papers.arxiv_2601_02518.example4Collisions`,
  `Papers.arxiv_2601_02518.example4_params`,
  `Papers.arxiv_2601_02518.orderOf_example4Unit`,
  `Papers.arxiv_2601_02518.example4_collision_table`,
  `Papers.arxiv_2601_02518.example4_order_to_factor`: Example 4 ($N = 8219999 = 251 \cdot 32749$).
- `Papers.arxiv_2601_02518.example5Unit`,
  `Papers.arxiv_2601_02518.example5_params`,
  `Papers.arxiv_2601_02518.orderOf_example5Unit`,
  `Papers.arxiv_2601_02518.example5_attempt3_collision`,
  `Papers.arxiv_2601_02518.example5_one_collision_factor`: Example 5
  ($N = 1099551473989 = 1048589 \cdot 1048601$).

## Source correspondence

Corresponds to Subsections 8.3--8.5 of
`main_Jan1_PH_final.tex` (`arXiv:2601.02518v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_02518

/-! ### Example 3: `F_5 = 2 ^ (2 ^ 5) + 1 = 4294967297 = 641 * 6700417`, `a = 3945765912` -/

/-- The fifth Fermat number `F_5 = 2 ^ (2 ^ 5) + 1 = 4294967297`. -/
def fermatFive : ℕ := 2 ^ (2 ^ 5) + 1

/-- Unfolding lemma for `fermatFive`. -/
lemma fermatFive_def : fermatFive = 2 ^ (2 ^ 5) + 1 := by
  unfold fermatFive; rfl

@[simp]
theorem fermatFive_eq : fermatFive = 4294967297 := by
  norm_num [fermatFive_def]

/-- The unit `a = 3945765912 ∈ (ZMod 4294967297)ˣ` from Example 3, with inverse `3085520102`. -/
def example3Unit : (ZMod 4294967297)ˣ :=
  Units.mkOfMulEqOne (3945765912 : ZMod 4294967297) (3085520102 : ZMod 4294967297)
    (by exact zmod_mul_eq_one_of_mod (by norm_num) (by norm_num))

/-- Residue and inverse characterization for `example3Unit`. -/
theorem example3Unit_def :
    (example3Unit : ZMod 4294967297) = 3945765912 ∧
      ((example3Unit⁻¹ : (ZMod 4294967297)ˣ) : ZMod 4294967297) = 3085520102 := by
  unfold example3Unit
  exact ⟨rfl, rfl⟩

@[simp]
theorem val_example3Unit : (example3Unit : ZMod 4294967297) = 3945765912 :=
  example3Unit_def.1

/-- The ten reduced cycle-difference values `D_min` reported in Example 3. -/
def example3Collisions : List ℕ :=
  [314919552, 32543920512, 52336949376, 22975726464, 40839035520,
   25012652928, 4187760000, 3986747520, 18097823616, 9749105280]

/-- Unfolding lemma for `example3Collisions`. -/
lemma example3Collisions_def :
    example3Collisions =
      [314919552, 32543920512, 52336949376, 22975726464, 40839035520,
       25012652928, 4187760000, 3986747520, 18097823616, 9749105280] := by
  unfold example3Collisions; rfl

/-- Factorization and primality parameters for Example 3 (`F_5 = 641 * 6700417`). -/
theorem example3_params :
    fermatFive = 4294967297 ∧ 4294967297 = 641 * 6700417 ∧
      Nat.Prime 641 ∧ Nat.Prime 6700417 ∧ Nat.Coprime 3945765912 4294967297 := by
  exact ⟨fermatFive_eq, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The exact multiplicative order of `3945765912` modulo `4294967297` is `6700416`. -/
theorem orderOf_example3Unit : orderOf example3Unit = 6700416 := by
  unfold example3Unit
  have hpow :
      (Units.mkOfMulEqOne (3945765912 : ZMod 4294967297) (3085520102 : ZMod 4294967297)
        (by exact zmod_mul_eq_one_of_mod (by norm_num) (by norm_num))) ^ 6700416 = 1 :=
    unit_pow_eq_one (by norm_num) (by norm_num)
      (by decide : powMod64 3945765912 6700416 4294967297 = 1)
  have hpf : (6700416 : ℕ).primeFactors = {2, 3, 17449} := by
    have hfac : (6700416 : ℕ) = 2 ^ 7 * (3 * 17449) := by norm_num
    rw [hfac, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_pow_succ, Nat.primeFactors_mul (by norm_num) (by norm_num),
      (by norm_num : Nat.Prime 2).primeFactors, (by norm_num : Nat.Prime 3).primeFactors,
      (by norm_num : Nat.Prime 17449).primeFactors]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  refine orderOf_eq_of_pow_eq_one (by norm_num) hpow fun p hp ↦ ?_
  rw [hpf] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact unit_pow_ne_one (r := 2928082230) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide)
  · exact unit_pow_ne_one (r := 3041328343) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide)
  · exact unit_pow_ne_one (r := 3488015603) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide)

/-- Verification of the ten collision certificates and running-gcd stabilization in Example 3:
every `D ∈ example3Collisions` satisfies `3945765912 ^ D ≡ 1 [MOD 4294967297]`, the first running
gcd equals `314919552`, and from collision #2 through collision #10 the running gcd stabilizes at
the exact order `6700416`. -/
theorem example3_collision_table :
    (∀ d ∈ example3Collisions, 3945765912 ^ d ≡ 1 [MOD 4294967297]) ∧
      runningGcd example3Collisions 1 = 314919552 ∧
      ∀ k ∈ Finset.Icc 2 10, runningGcd example3Collisions k = 6700416 := by
  simp only [example3Collisions_def, runningGcd_def]
  refine ⟨fun d hd ↦ ?_, by decide, by decide⟩
  have hlt : d < 2 ^ 64 := by revert d hd; decide
  have hp : powMod64 3945765912 d 4294967297 = 1 := by revert d hd; decide
  exact nat_modEq_one_of_powMod64 hlt (by norm_num) hp

/-- Order-to-factor step for Example 3: `r = 6700416` is even, `a ^ (r / 2)` is a nontrivial
square root of unity modulo `F_5`, and `gcd(a ^ (r / 2) ∓ 1, F_5)` recovers the prime factors
`6700417` and `641`. -/
theorem example3_order_to_factor :
    HasEvenOrderNontrivialSqrt example3Unit ∧
      let x := (example3Unit ^ (orderOf example3Unit / 2) : (ZMod 4294967297)ˣ).val.val
      Nat.gcd (x - 1) 4294967297 = 6700417 ∧ Nat.gcd (x + 1) 4294967297 = 641 := by
  have hval :
      ((example3Unit ^ (orderOf example3Unit / 2) : (ZMod 4294967297)ˣ) : ZMod 4294967297) =
        ((2928082230 : ℕ) : ZMod 4294967297) := by
    rw [orderOf_example3Unit, Units.val_pow_eq_pow_val, val_example3Unit]
    exact zmod_pow_eq_of_powMod64 (a := 3945765912) (k := 3350208) (r := 2928082230)
      (by norm_num) (by norm_num) (by decide)
  have hx_nat :
      (example3Unit ^ (orderOf example3Unit / 2) : (ZMod 4294967297)ˣ).val.val = 2928082230 := by
    rw [hval]
    exact ZMod.val_natCast_of_lt (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [hasEvenOrderNontrivialSqrt_iff]
    refine ⟨by rw [orderOf_example3Unit]; exact ⟨3350208, by norm_num⟩, ?_, ?_, ?_⟩
    · rw [← pow_mul, show orderOf example3Unit / 2 * 2 = orderOf example3Unit by
        rw [orderOf_example3Unit], pow_orderOf_eq_one]
    · intro h
      have hv : ((2928082230 : ℕ) : ZMod 4294967297) = ((1 : ℕ) : ZMod 4294967297) :=
        hval.symm.trans (congrArg Units.val h)
      exact zmod_natCast_ne_of_ne (by norm_num) (by norm_num) (by norm_num) hv
    · intro h
      exact zmod_natCast_ne_neg_one (N := 4294967297) (r := 2928082230)
        (by norm_num) (by norm_num) (hval.symm.trans (congrArg Units.val h))
  · dsimp only
    rw [hx_nat]
    constructor <;> norm_num

/-! ### Example 4: `N = 8219999 = 251 * 32749`, `a = 7081686` -/

/-- The unit `a = 7081686 ∈ (ZMod 8219999)ˣ` from Example 4, with inverse `4365634`. -/
def example4Unit : (ZMod 8219999)ˣ :=
  Units.mkOfMulEqOne (7081686 : ZMod 8219999) (4365634 : ZMod 8219999)
    (by exact zmod_mul_eq_one_of_mod (by norm_num) (by norm_num))

/-- Residue and inverse characterization for `example4Unit`. -/
theorem example4Unit_def :
    (example4Unit : ZMod 8219999) = 7081686 ∧
      ((example4Unit⁻¹ : (ZMod 8219999)ˣ) : ZMod 8219999) = 4365634 := by
  unfold example4Unit
  exact ⟨rfl, rfl⟩

@[simp]
theorem val_example4Unit : (example4Unit : ZMod 8219999) = 7081686 :=
  example4Unit_def.1

/-- The ten reduced cycle-difference values `D_min` reported in Example 4. -/
def example4Collisions : List ℕ :=
  [12962750, 111206750, 119393750, 42981750, 3411250,
   3411250, 130309750, 68907250, 104384250, 55262250]

/-- Unfolding lemma for `example4Collisions`. -/
lemma example4Collisions_def :
    example4Collisions =
      [12962750, 111206750, 119393750, 42981750, 3411250,
       3411250, 130309750, 68907250, 104384250, 55262250] := by
  unfold example4Collisions; rfl

/-- Factorization and primality parameters for Example 4 (`N = 8219999 = 251 * 32749`). -/
theorem example4_params :
    8219999 = 251 * 32749 ∧ Nat.Prime 251 ∧ Nat.Prime 32749 ∧ Nat.Coprime 7081686 8219999 := by
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The exact multiplicative order of `7081686` modulo `8219999` is `682250`. -/
theorem orderOf_example4Unit : orderOf example4Unit = 682250 := by
  unfold example4Unit
  have hpow :
      (Units.mkOfMulEqOne (7081686 : ZMod 8219999) (4365634 : ZMod 8219999)
        (by exact zmod_mul_eq_one_of_mod (by norm_num) (by norm_num))) ^ 682250 = 1 :=
    unit_pow_eq_one (by norm_num) (by norm_num) (by decide : powMod64 7081686 682250 8219999 = 1)
  have hpf : (682250 : ℕ).primeFactors = {2, 5, 2729} := by
    have hfac : (682250 : ℕ) = 2 * (5 ^ 3 * 2729) := by norm_num
    rw [hfac, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_pow_succ,
      (by norm_num : Nat.Prime 2).primeFactors, (by norm_num : Nat.Prime 5).primeFactors,
      (by norm_num : Nat.Prime 2729).primeFactors]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  refine orderOf_eq_of_pow_eq_one (by norm_num) hpow fun p hp ↦ ?_
  rw [hpf] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact unit_pow_ne_one (r := 7597769) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide)
  · exact unit_pow_ne_one (r := 1801196) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide)
  · exact unit_pow_ne_one (r := 2349110) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide)

/-- Verification of the ten collision certificates and running-gcd stabilization in Example 4:
every `D ∈ example4Collisions` satisfies `7081686 ^ D ≡ 1 [MOD 8219999]`, the first running gcd
equals `12962750`, and from collision #2 through collision #10 the running gcd stabilizes at the
exact order `682250`. -/
theorem example4_collision_table :
    (∀ d ∈ example4Collisions, 7081686 ^ d ≡ 1 [MOD 8219999]) ∧
      runningGcd example4Collisions 1 = 12962750 ∧
      ∀ k ∈ Finset.Icc 2 10, runningGcd example4Collisions k = 682250 := by
  simp only [example4Collisions_def, runningGcd_def]
  refine ⟨fun d hd ↦ ?_, by decide, by decide⟩
  have hlt : d < 2 ^ 64 := by revert d hd; decide
  have hp : powMod64 7081686 d 8219999 = 1 := by revert d hd; decide
  exact nat_modEq_one_of_powMod64 hlt (by norm_num) hp

/-- Order-to-factor step for Example 4: `r = 682250` is even, `a ^ (r / 2)` is a nontrivial
square root of unity modulo `8219999`, and `gcd(a ^ (r / 2) ∓ 1, 8219999)` recovers the prime
factors `32749` and `251`. -/
theorem example4_order_to_factor :
    HasEvenOrderNontrivialSqrt example4Unit ∧
      let x := (example4Unit ^ (orderOf example4Unit / 2) : (ZMod 8219999)ˣ).val.val
      Nat.gcd (x - 1) 8219999 = 32749 ∧ Nat.gcd (x + 1) 8219999 = 251 := by
  have hval :
      ((example4Unit ^ (orderOf example4Unit / 2) : (ZMod 8219999)ˣ) : ZMod 8219999) =
        ((7597769 : ℕ) : ZMod 8219999) := by
    rw [orderOf_example4Unit, Units.val_pow_eq_pow_val, val_example4Unit]
    exact zmod_pow_eq_of_powMod64 (a := 7081686) (k := 341125) (r := 7597769)
      (by norm_num) (by norm_num) (by decide)
  have hx_nat :
      (example4Unit ^ (orderOf example4Unit / 2) : (ZMod 8219999)ˣ).val.val = 7597769 := by
    rw [hval]
    exact ZMod.val_natCast_of_lt (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [hasEvenOrderNontrivialSqrt_iff]
    refine ⟨by rw [orderOf_example4Unit]; exact ⟨341125, by norm_num⟩, ?_, ?_, ?_⟩
    · rw [← pow_mul, show orderOf example4Unit / 2 * 2 = orderOf example4Unit by
        rw [orderOf_example4Unit], pow_orderOf_eq_one]
    · intro h
      have hv : ((7597769 : ℕ) : ZMod 8219999) = ((1 : ℕ) : ZMod 8219999) :=
        hval.symm.trans (congrArg Units.val h)
      exact zmod_natCast_ne_of_ne (by norm_num) (by norm_num) (by norm_num) hv
    · intro h
      exact zmod_natCast_ne_neg_one (N := 8219999) (r := 7597769)
        (by norm_num) (by norm_num) (hval.symm.trans (congrArg Units.val h))
  · dsimp only
    rw [hx_nat]
    constructor <;> norm_num

/-! ### Example 5: `N = 1099551473989 = 1048589 * 1048601`, `a = 750796458253` -/

/-- The unit `a = 750796458253 ∈ (ZMod 1099551473989)ˣ` from attempt 16 of Example 5, with
inverse `402214558884`. -/
def example5Unit : (ZMod 1099551473989)ˣ :=
  Units.mkOfMulEqOne (750796458253 : ZMod 1099551473989) (402214558884 : ZMod 1099551473989)
    (by exact zmod_mul_eq_one_of_mod (by norm_num) (by norm_num))

/-- Residue and inverse characterization for `example5Unit`. -/
theorem example5Unit_def :
    (example5Unit : ZMod 1099551473989) = 750796458253 ∧
      ((example5Unit⁻¹ : (ZMod 1099551473989)ˣ) : ZMod 1099551473989) = 402214558884 := by
  unfold example5Unit
  exact ⟨rfl, rfl⟩

@[simp]
theorem val_example5Unit : (example5Unit : ZMod 1099551473989) = 750796458253 :=
  example5Unit_def.1

/-- Factorization and primality parameters for Example 5
(`N = 1099551473989 = 1048589 * 1048601`). -/
theorem example5_params :
    1099551473989 = 1048589 * 1048601 ∧ Nat.Prime 1048589 ∧ Nat.Prime 1048601 ∧
      Nat.Coprime 750796458253 1099551473989 := by
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The exact multiplicative order of `750796458253` modulo `1099551473989` is
`39269620600 = 2 ^ 3 * 5 ^ 2 * 7 * 107 * 262147`. -/
theorem orderOf_example5Unit : orderOf example5Unit = 39269620600 := by
  unfold example5Unit
  have hpow :
      (Units.mkOfMulEqOne (750796458253 : ZMod 1099551473989) (402214558884 : ZMod 1099551473989)
        (by exact zmod_mul_eq_one_of_mod (by norm_num) (by norm_num))) ^ 39269620600 = 1 :=
    unit_pow_eq_one (by norm_num) (by norm_num)
      (by decide : powMod64 750796458253 39269620600 1099551473989 = 1)
  have hpf : (39269620600 : ℕ).primeFactors = {2, 5, 7, 107, 262147} := by
    have hfac : (39269620600 : ℕ) = 2 ^ 3 * (5 ^ 2 * (7 * (107 * 262147))) := by norm_num
    rw [hfac, Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_pow_succ,
      Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_pow_succ,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      (by norm_num : Nat.Prime 2).primeFactors, (by norm_num : Nat.Prime 5).primeFactors,
      (by norm_num : Nat.Prime 7).primeFactors, (by norm_num : Nat.Prime 107).primeFactors,
      (by norm_num : Nat.Prime 262147).primeFactors]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  refine orderOf_eq_of_pow_eq_one (by norm_num) hpow fun p hp ↦ ?_
  rw [hpf] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact unit_pow_ne_one (r := 183258753764) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by decide)
  · exact unit_pow_ne_one (r := 984665965972) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by decide)
  · exact unit_pow_ne_one (r := 868711945763) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by decide)
  · exact unit_pow_ne_one (r := 307055171104) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by decide)
  · exact unit_pow_ne_one (r := 90965088150) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by decide)

/-- Verification of the intermediate cycle certificate in attempt 3 of Example 5
(`a = 45342608514`, `D_min = 33192646812150`). -/
theorem example5_attempt3_collision :
    45342608514 ^ 33192646812150 ≡ 1 [MOD 1099551473989] :=
  nat_modEq_one_of_powMod64 (by norm_num) (by norm_num)
    (by decide : powMod64 45342608514 33192646812150 1099551473989 = 1)

/-- Aggressive one-collision factorization in attempt 16 of Example 5 (`a = 750796458253`,
`D_min = 3966231680600 = 101 * orderOf a`): `a ^ D_min ≡ 1 [MOD N]`, `x = a ^ (D_min / 2)` is a
nontrivial square root of unity modulo `N = 1099551473989`, and `gcd(x ∓ 1, N)` produces the prime
factors `1048589` and `1048601`. -/
theorem example5_one_collision_factor :
    3966231680600 = 101 * orderOf example5Unit ∧
      750796458253 ^ 3966231680600 ≡ 1 [MOD 1099551473989] ∧
      let x := (example5Unit ^ (3966231680600 / 2) : (ZMod 1099551473989)ˣ)
      x ^ 2 = 1 ∧ x ≠ 1 ∧ x ≠ -1 ∧
        Nat.gcd (x.val.val - 1) 1099551473989 = 1048589 ∧
        Nat.gcd (x.val.val + 1) 1099551473989 = 1048601 := by
  have hmult : 3966231680600 = 101 * orderOf example5Unit := by
    rw [orderOf_example5Unit]
  have hmod : 750796458253 ^ 3966231680600 ≡ 1 [MOD 1099551473989] :=
    nat_modEq_one_of_powMod64 (by norm_num) (by norm_num)
      (by decide : powMod64 750796458253 3966231680600 1099551473989 = 1)
  have hx_val :
      ((example5Unit ^ (3966231680600 / 2) : (ZMod 1099551473989)ˣ) : ZMod 1099551473989) =
        ((183258753764 : ℕ) : ZMod 1099551473989) := by
    rw [Units.val_pow_eq_pow_val, val_example5Unit]
    exact zmod_pow_eq_of_powMod64 (a := 750796458253) (k := 1983115840300) (r := 183258753764)
      (by norm_num) (by norm_num) (by decide)
  have hx_nat :
      (example5Unit ^ (3966231680600 / 2) : (ZMod 1099551473989)ˣ).val.val = 183258753764 := by
    rw [hx_val]
    exact ZMod.val_natCast_of_lt (by norm_num)
  refine ⟨hmult, hmod, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← pow_mul, show 3966231680600 / 2 * 2 = 3966231680600 by norm_num]
    exact unit_pow_eq_one (by norm_num) (by norm_num)
      (by decide : powMod64 750796458253 3966231680600 1099551473989 = 1)
  · intro h
    have hv : ((183258753764 : ℕ) : ZMod 1099551473989) = ((1 : ℕ) : ZMod 1099551473989) :=
      hx_val.symm.trans (congrArg Units.val h)
    exact zmod_natCast_ne_of_ne (by norm_num) (by norm_num) (by norm_num) hv
  · intro h
    exact zmod_natCast_ne_neg_one (N := 1099551473989) (r := 183258753764)
      (by norm_num) (by norm_num) (hx_val.symm.trans (congrArg Units.val h))
  · rw [hx_nat]; norm_num
  · rw [hx_nat]; norm_num

end Papers.arxiv_2601_02518
