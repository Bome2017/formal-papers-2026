module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Ayala, "The number of labeled
   partial orders and topologies on 19 points", arXiv:2606.31526 (v1),
   https://arxiv.org/abs/2606.31526v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31526.Defs
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

/-!
# Four-Prime CRT Arithmetic, Single-Fault Detection, and Constant Validation (`arXiv:2606.31526v1`)

Formalizes the modular arithmetic infrastructure and numerical constant checks from
Sections 2.4, 3.2, and 4 (Table 1) of Rafael Ayala's *"The number of labeled partial orders
and topologies on 19 points"* (`arXiv:2606.31526v1`):

1. **Primality and coprimality**: Lucas primality certificates proving `crtPrime1` through
   `crtPrime4` prime (`crtPrime1 = 2^61 - 1`) and pairwise coprime.
2. **Bitwidth and product bounds**: `crtPrime i < 2^61`, residue products `< 2^122`,
   `2^243 < ∏ i, crtPrime i < 2^244`, and `2^182 < ∏ i ≠ i₀, crtPrime i`.
3. **CRT reconstruction and fault detection**: `crtReconstruct` via `Nat.chineseRemainderOfFinset`,
   four-prime and three-prime uniqueness (`crtReconstruct_eq_of_lt`,
   `crtReconstruct_three_eq_of_lt`), and single-residue corruption detection
   (`crtReconstruct_single_fault_gt_pow182`).
4. **Reported constant checks**: `oeisModulus = (Finset.Icc 1 20).lcm id`, `eq:p19`, the OEIS
   `A001035` congruence `reportedP19 ≡ 163279579 [MOD 232792560]`, and magnitude bounds.
-/

namespace Papers.arxiv_2606_31526

public section

/-! ### Lucas Primality Certificate Helpers -/

section PrimalityHelpers

private theorem mem_fst_of_prime_dvd_list_prod {q₀ : ℕ} (hq₀ : q₀.Prime) :
    ∀ {fs : List (ℕ × ℕ)}, (∀ x ∈ fs, x.1.Prime) →
      q₀ ∣ (fs.map fun x => x.1 ^ x.2).prod → ∃ x ∈ fs, q₀ = x.1
  | [], _, hdvd => by
    simp only [List.map_nil, List.prod_nil, Nat.dvd_one] at hdvd
    exact absurd hdvd hq₀.ne_one
  | x :: xs, hps, hdvd => by
    simp only [List.map_cons, List.prod_cons] at hdvd
    rcases hq₀.dvd_mul.mp hdvd with h1 | h2
    · have hq : q₀ ∣ x.1 := hq₀.dvd_of_dvd_pow h1
      have hx : x.1.Prime := hps x List.mem_cons_self
      exact ⟨x, List.mem_cons_self, (Nat.prime_dvd_prime_iff_eq hq₀ hx).mp hq⟩
    · obtain ⟨y, hy, heq⟩ :=
        mem_fst_of_prime_dvd_list_prod hq₀ (fun y hy => hps y (List.mem_cons_of_mem _ hy)) h2
      exact ⟨y, List.mem_cons_of_mem _ hy, heq⟩

private theorem lucas_prime_of_list (p : ℕ) (a : ZMod p) (fs : List (ℕ × ℕ))
    (hprod : (fs.map fun x => x.1 ^ x.2).prod = p - 1)
    (hprimes : ∀ x ∈ fs, x.1.Prime)
    (hfermat : a ^ (p - 1) = 1)
    (hchecks : ∀ x ∈ fs, a ^ ((p - 1) / x.1) ≠ 1) :
    p.Prime := by
  refine lucas_primality p a hfermat ?_
  intro q hq hdvd
  rw [← hprod] at hdvd
  obtain ⟨x, hx, rfl⟩ := mem_fst_of_prime_dvd_list_prod hq hprimes hdvd
  exact hchecks x hx

private theorem lucas_prime_three (p : ℕ) (a : ZMod p) (q₁ k₁ q₂ k₂ q₃ : ℕ)
    (hprod : q₁ ^ k₁ * (q₂ ^ k₂ * q₃) = p - 1)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₃ : q₃.Prime)
    (hfermat : a ^ (p - 1) = 1)
    (h₁ : a ^ ((p - 1) / q₁) ≠ 1) (h₂ : a ^ ((p - 1) / q₂) ≠ 1)
    (h₃ : a ^ ((p - 1) / q₃) ≠ 1) : p.Prime := by
  refine lucas_prime_of_list p a [(q₁, k₁), (q₂, k₂), (q₃, 1)]
    (by simpa [pow_one, mul_assoc] using hprod) ?_ hfermat ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption

private theorem prime_10781 : Nat.Prime 10781 := by
  refine lucas_prime_of_list 10781 10 [(2, 2), (5, 1), (7, 2), (11, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      · reduce_mod_char; decide

private theorem prime_62189 : Nat.Prime 62189 := by
  refine lucas_prime_of_list 62189 2 [(2, 2), (7, 1), (2221, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;>
      · reduce_mod_char; decide

private theorem prime_776233 : Nat.Prime 776233 :=
  lucas_prime_three 776233 7 2 3 3 2 10781 (by norm_num) (by norm_num) (by norm_num)
    prime_10781 (by reduce_mod_char) (by reduce_mod_char; decide)
    (by reduce_mod_char; decide) (by reduce_mod_char; decide)

private theorem prime_1865671 : Nat.Prime 1865671 := by
  refine lucas_prime_of_list 1865671 11 [(2, 1), (3, 1), (5, 1), (62189, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_62189
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      · reduce_mod_char; decide

private theorem prime_17077127 : Nat.Prime 17077127 :=
  lucas_prime_three 17077127 5 2 1 11 1 776233 (by norm_num) (by norm_num) (by norm_num)
    prime_776233 (by reduce_mod_char) (by reduce_mod_char; decide)
    (by reduce_mod_char; decide) (by reduce_mod_char; decide)

private theorem prime_45569 : Nat.Prime 45569 := by
  refine lucas_prime_of_list 45569 3 [(2, 9), (89, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;>
      · reduce_mod_char; decide

private theorem prime_5850744257 : Nat.Prime 5850744257 :=
  lucas_prime_three 5850744257 3 2 6 7 2 1865671 (by norm_num) (by norm_num) (by norm_num)
    prime_1865671 (by reduce_mod_char) (by reduce_mod_char; decide)
    (by reduce_mod_char; decide) (by reduce_mod_char; decide)

private theorem prime_215833 : Nat.Prime 215833 := by
  refine lucas_prime_of_list 215833 5 [(2, 3), (3, 1), (17, 1), (23, 2)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      · reduce_mod_char; decide

private theorem prime_15790321 : Nat.Prime 15790321 := by
  refine lucas_prime_of_list 15790321 19 [(2, 4), (3, 2), (5, 1), (7, 1), (13, 1), (241, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · reduce_mod_char; decide

end PrimalityHelpers

/-! ### Primality and Coprimality of the Four 61-Bit CRT Primes -/

section CRTPrimes

/-- The first CRT prime equals the Mersenne prime `2^61 - 1`. -/
theorem crtPrime1_eq_mersenne : crtPrime1 = 2 ^ 61 - 1 := by
  rw [crtPrime1_def]
  norm_num

/-- `crtPrime1` is prime. -/
theorem crtPrime1_prime : Nat.Prime crtPrime1 := by
  rw [crtPrime1_def]
  refine lucas_prime_of_list 2305843009213693951 37
    [(2, 1), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (31, 1), (41, 1), (61, 1), (151, 1),
      (331, 1), (1321, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · reduce_mod_char; decide

/-- `crtPrime2` is prime. -/
theorem crtPrime2_prime : Nat.Prime crtPrime2 := by
  rw [crtPrime2_def]
  refine lucas_prime_of_list 2305843009213693921 14
    [(2, 5), (3, 1), (5, 1), (17, 1), (29, 1), (43, 1), (113, 1), (127, 1), (15790321, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_15790321
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · reduce_mod_char; decide

/-- `crtPrime3` is prime. -/
theorem crtPrime3_prime : Nat.Prime crtPrime3 := by
  rw [crtPrime3_def]
  refine lucas_prime_of_list 2305843009213693907 2
    [(2, 1), (11, 1), (83, 1), (215833, 1), (5850744257, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_215833
    · exact prime_5850744257
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      · reduce_mod_char; decide

/-- `crtPrime4` is prime. -/
theorem crtPrime4_prime : Nat.Prime crtPrime4 := by
  rw [crtPrime4_def]
  refine lucas_prime_of_list 2305843009213693723 2
    [(2, 1), (3, 1), (479, 1), (1031, 1), (45569, 1), (17077127, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_45569
    · exact prime_17077127
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · reduce_mod_char; decide

/-- Each of the four CRT moduli `crtPrime i` is prime. -/
theorem crtPrime_prime (i : Fin 4) : Nat.Prime (crtPrime i) := by
  fin_cases i
  · simpa using crtPrime1_prime
  · simpa using crtPrime2_prime
  · simpa using crtPrime3_prime
  · simpa using crtPrime4_prime

/-- The four CRT primes are pairwise coprime. -/
theorem crtPrime_pairwise_coprime :
    Pairwise (fun i j : Fin 4 => Nat.Coprime (crtPrime i) (crtPrime j)) := by
  intro i j hij
  refine (Nat.coprime_primes (crtPrime_prime i) (crtPrime_prime j)).mpr ?_
  have hval : ∀ k : Fin 4,
      crtPrime k = if k = 0 then 2305843009213693951 else if k = 1 then 2305843009213693921
        else if k = 2 then 2305843009213693907 else 2305843009213693723 := by
    intro k
    fin_cases k
    · change crtPrime 0 = _; rw [crtPrime_zero, crtPrime1_def]; decide
    · change crtPrime 1 = _; rw [crtPrime_one, crtPrime2_def]; decide
    · change crtPrime 2 = _; rw [crtPrime_two, crtPrime3_def]; decide
    · change crtPrime 3 = _; rw [crtPrime_three, crtPrime4_def]; decide
  rw [hval i, hval j]
  revert i j hij
  decide

end CRTPrimes

/-! ### Bitwidth and Product Bounds -/

section Bounds

/-- Every CRT prime fits strictly within 61 bits. -/
theorem crtPrime_lt_pow61 (i : Fin 4) : crtPrime i < 2 ^ 61 := by
  fin_cases i
  · change crtPrime 0 < 2 ^ 61; rw [crtPrime_zero, crtPrime1_def]; norm_num
  · change crtPrime 1 < 2 ^ 61; rw [crtPrime_one, crtPrime2_def]; norm_num
  · change crtPrime 2 < 2 ^ 61; rw [crtPrime_two, crtPrime3_def]; norm_num
  · change crtPrime 3 < 2 ^ 61; rw [crtPrime_three, crtPrime4_def]; norm_num

/-- The product of any two CRT primes is strictly below `2^122`. -/
theorem crtPrime_mul_lt_pow122 (i j : Fin 4) : crtPrime i * crtPrime j < 2 ^ 122 := by
  have hi : crtPrime i < 2 ^ 61 := crtPrime_lt_pow61 i
  have hj : crtPrime j < 2 ^ 61 := crtPrime_lt_pow61 j
  calc
    crtPrime i * crtPrime j < 2 ^ 61 * 2 ^ 61 := Nat.mul_lt_mul'' hi hj
    _ = 2 ^ 122 := by norm_num

/-- The product of all four CRT primes exceeds `2^243`. -/
theorem prod_crtPrime_gt_pow243 : 2 ^ 243 < ∏ i : Fin 4, crtPrime i := by
  rw [Fin.prod_univ_four, crtPrime_zero, crtPrime_one, crtPrime_two, crtPrime_three,
    crtPrime1_def, crtPrime2_def, crtPrime3_def, crtPrime4_def]
  norm_num

/-- The product of all four CRT primes is strictly below `2^244`. -/
theorem prod_crtPrime_lt_pow244 : ∏ i : Fin 4, crtPrime i < 2 ^ 244 := by
  rw [Fin.prod_univ_four, crtPrime_zero, crtPrime_one, crtPrime_two, crtPrime_three,
    crtPrime1_def, crtPrime2_def, crtPrime3_def, crtPrime4_def]
  norm_num

/-- The product of any three of the four CRT primes strictly exceeds `2^182`. -/
theorem prod_crtPrime_erase_gt_pow182 (i₀ : Fin 4) :
    2 ^ 182 < ∏ i ∈ Finset.univ.erase i₀, crtPrime i := by
  have hmul :
      crtPrime i₀ * ∏ i ∈ Finset.univ.erase i₀, crtPrime i = ∏ i : Fin 4, crtPrime i :=
    Finset.mul_prod_erase Finset.univ crtPrime (Finset.mem_univ i₀)
  have hprod : 2 ^ 61 * 2 ^ 182 < crtPrime i₀ * ∏ i ∈ Finset.univ.erase i₀, crtPrime i := by
    rw [hmul, show (2 : ℕ) ^ 61 * 2 ^ 182 = 2 ^ 243 by norm_num]
    exact prod_crtPrime_gt_pow243
  have hlt : crtPrime i₀ < 2 ^ 61 := crtPrime_lt_pow61 i₀
  by_contra h
  have hle : ∏ i ∈ Finset.univ.erase i₀, crtPrime i ≤ 2 ^ 182 := Nat.le_of_not_gt h
  have h1 :
      crtPrime i₀ * ∏ i ∈ Finset.univ.erase i₀, crtPrime i ≤ crtPrime i₀ * 2 ^ 182 :=
    Nat.mul_le_mul_left _ hle
  have h2 : crtPrime i₀ * 2 ^ 182 < 2 ^ 61 * 2 ^ 182 :=
    Nat.mul_lt_mul_of_pos_right hlt (by norm_num)
  exact lt_irrefl _ (lt_trans hprod (lt_of_le_of_lt h1 h2))

end Bounds

/-! ### CRT Reconstruction, Uniqueness, and Single-Fault Detection -/

section CRTReconstruction

private theorem modEq_prod_of_forall {ι : Type*} {a b : ℕ} {s : ι → ℕ}
    {t : Finset ι} (pp : Set.Pairwise (t : Set ι) fun i j => Nat.Coprime (s i) (s j))
    (h : ∀ i ∈ t, a ≡ b [MOD s i]) :
    a ≡ b [MOD ∏ i ∈ t, s i] := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | insert i t hi ih =>
    rw [Finset.prod_insert hi]
    refine (Nat.modEq_and_modEq_iff_modEq_mul ?_).mp
      ⟨h i (Finset.mem_insert_self i t), ih ?_ ?_⟩
    · exact Nat.coprime_prod_right_iff.mpr fun j hj =>
        pp (Finset.mem_insert_self i t) (Finset.mem_insert_of_mem hj) (fun h' => hi (h' ▸ hj))
    · exact pp.mono (Finset.coe_subset.mpr (Finset.subset_insert i t))
    · exact fun j hj => h j (Finset.mem_insert_of_mem hj)

/-- Reconstructs the unique natural number below `∏ i, crtPrime i` realizing the given four
residues modulo `crtPrime`. -/
def crtReconstruct (r : Fin 4 → ℕ) :
    { X : ℕ // (∀ i : Fin 4, X ≡ r i [MOD crtPrime i]) ∧ X < ∏ i : Fin 4, crtPrime i } :=
  let hs : ∀ i ∈ (Finset.univ : Finset (Fin 4)), crtPrime i ≠ 0 :=
    fun i _ => (crtPrime_prime i).ne_zero
  let hpp : Set.Pairwise (Finset.univ : Finset (Fin 4))
      fun i j => Nat.Coprime (crtPrime i) (crtPrime j) :=
    fun _ _ _ _ hij => crtPrime_pairwise_coprime hij
  let res := Nat.chineseRemainderOfFinset r crtPrime Finset.univ hs hpp
  ⟨res.1, ⟨fun i => res.2 i (Finset.mem_univ i),
    by simpa using Nat.chineseRemainderOfFinset_lt_prod r crtPrime hs hpp⟩⟩

/-- Four-prime CRT uniqueness: any `X < ∏ i, crtPrime i` matching the residues `r` equals
`(crtReconstruct r).1`. -/
theorem crtReconstruct_eq_of_lt {r : Fin 4 → ℕ} {X : ℕ}
    (hX_lt : X < ∏ i : Fin 4, crtPrime i)
    (hX_mod : ∀ i : Fin 4, X ≡ r i [MOD crtPrime i]) :
    (crtReconstruct r).1 = X := by
  have hY := (crtReconstruct r).2
  have hmod : (crtReconstruct r).1 ≡ X [MOD ∏ i : Fin 4, crtPrime i] := by
    refine modEq_prod_of_forall (t := Finset.univ)
      (fun _ _ _ _ hij => crtPrime_pairwise_coprime hij) ?_
    intro i _
    exact (hY.1 i).trans (hX_mod i).symm
  exact hmod.eq_of_lt_of_lt hY.2 hX_lt

/-- Three-prime CRT uniqueness: if `X` and `(crtReconstruct r).1` both lie below the product
of any three CRT primes and `r` agrees with `X` on those three primes, then
`(crtReconstruct r).1 = X`. -/
theorem crtReconstruct_three_eq_of_lt {i₀ : Fin 4} {r : Fin 4 → ℕ} {X : ℕ}
    (hX_lt : X < ∏ i ∈ Finset.univ.erase i₀, crtPrime i)
    (hY_lt : (crtReconstruct r).1 < ∏ i ∈ Finset.univ.erase i₀, crtPrime i)
    (h_mod : ∀ i : Fin 4, i ≠ i₀ → r i ≡ X [MOD crtPrime i]) :
    (crtReconstruct r).1 = X := by
  have hY := (crtReconstruct r).2.1
  have hmod : (crtReconstruct r).1 ≡ X [MOD ∏ i ∈ Finset.univ.erase i₀, crtPrime i] := by
    refine modEq_prod_of_forall (t := Finset.univ.erase i₀)
      (fun _ _ _ _ hij => crtPrime_pairwise_coprime hij) ?_
    intro i hi
    exact (hY i).trans (h_mod i (Finset.ne_of_mem_erase hi))
  exact hmod.eq_of_lt_of_lt hY_lt hX_lt

/-- Single-residue fault detection: if `X < 2^182` and three of the four residues agree with
`X` while the `i₀`-th residue disagrees, then `(crtReconstruct r).1 ≠ X` and
`2^182 < (crtReconstruct r).1`. -/
theorem crtReconstruct_single_fault_gt_pow182 {i₀ : Fin 4} {r : Fin 4 → ℕ} {X : ℕ}
    (hX_lt : X < 2 ^ 182)
    (h_ok : ∀ i : Fin 4, i ≠ i₀ → r i ≡ X [MOD crtPrime i])
    (h_bad : ¬ r i₀ ≡ X [MOD crtPrime i₀]) :
    (crtReconstruct r).1 ≠ X ∧ 2 ^ 182 < (crtReconstruct r).1 := by
  have hgt : 2 ^ 182 < (crtReconstruct r).1 := by
    by_contra hle
    have hY_le : (crtReconstruct r).1 ≤ 2 ^ 182 := Nat.le_of_not_gt hle
    have hprod := prod_crtPrime_erase_gt_pow182 i₀
    have heq := crtReconstruct_three_eq_of_lt (hX_lt.trans hprod)
      (lt_of_le_of_lt hY_le hprod) h_ok
    apply h_bad
    have hY_mod := (crtReconstruct r).2.1 i₀
    rw [heq] at hY_mod
    exact hY_mod.symm
  exact ⟨fun heq => by omega, hgt⟩

end CRTReconstruction

/-! ### Validation of Reported Constants -/

section ReportedConstants

/-- The OEIS modular periodicity modulus equals `lcm(1, ..., 20)`. -/
theorem oeisModulus_eq_lcm_Icc20 : oeisModulus = (Finset.Icc 1 20).lcm id := by
  rw [oeisModulus_def]
  decide

/-- The reported value `reportedP19` satisfies the reduced Erné–Stege identity. -/
theorem reportedP19_eq_formula :
    (reportedP19 : ℤ) =
      (reportedA : ℤ) - 11628 * (reportedG15_4 : ℤ) + 969 * (reportedG16_3 : ℤ) := by
  rw [reportedP19_def, reportedA_def, reportedG15_4_def, reportedG16_3_def]
  norm_num

/-- `reportedP19` satisfies the predicted congruence modulo `lcm(1..20)`. -/
theorem reportedP19_modEq_oeisResidue : reportedP19 ≡ oeisResidue [MOD oeisModulus] := by
  rw [reportedP19_def, oeisResidue_def, oeisModulus_def, Nat.ModEq]

/-- `reportedP19` lies strictly between `2^128` and `2^129`. -/
theorem reportedP19_bounds : 2 ^ 128 < reportedP19 ∧ reportedP19 < 2 ^ 129 := by
  rw [reportedP19_def]
  constructor <;> norm_num

/-- `reportedP19^100` lies between `2^12892` and `2^12893`, confirming
`128.92 < log₂ P(19) < 128.93`. -/
theorem reportedP19_pow_100_bounds :
    2 ^ 12892 < reportedP19 ^ 100 ∧ reportedP19 ^ 100 < 2 ^ 12893 := by
  rw [reportedP19_def]
  constructor
  · rw [show (12892 : ℕ) = 250 * 51 + 142 by norm_num, pow_add, pow_mul]
    norm_num
  · rw [show (12893 : ℕ) = 250 * 51 + 143 by norm_num, pow_add, pow_mul]
    norm_num

/-- The reported fourth-power moment `G(16, 4)` is strictly below `2^132`. -/
theorem reportedG16_4_lt_pow132 : reportedG16_4 < 2 ^ 132 := by
  rw [reportedG16_4_def]
  norm_num

/-- The reported frontier moment `G(16, 3)` lies strictly between `2^122` and `2^123`. -/
theorem reportedG16_3_bounds : 2 ^ 122 < reportedG16_3 ∧ reportedG16_3 < 2 ^ 123 := by
  rw [reportedG16_3_def]
  constructor <;> norm_num

/-- The reported labeled poset count `P(19)` is strictly smaller than the topology count
`T(19)`. -/
theorem reportedP19_lt_reportedT19 : reportedP19 < reportedT19 := by
  rw [reportedP19_def, reportedT19_def]
  norm_num

/-- `reportedP19` is a 39-digit positive integer (`10^38 ≤ P(19) < 10^39`). -/
theorem reportedP19_digits : 10 ^ 38 ≤ reportedP19 ∧ reportedP19 < 10 ^ 39 := by
  rw [reportedP19_def]
  constructor <;> norm_num

/-- `reportedG16_4` is a 40-digit positive integer (`10^39 ≤ G(16, 4) < 10^40`). -/
theorem reportedG16_4_digits : 10 ^ 39 ≤ reportedG16_4 ∧ reportedG16_4 < 10 ^ 40 := by
  rw [reportedG16_4_def]
  constructor <;> norm_num

/-- Every reported 16-point moment `G(16, 0..4)` lies strictly below `2^182`, so any three of
the four CRT primes uniquely determine each moment (`p19.tex`, Section 2.4). -/
theorem reportedG16_lt_pow182 :
    reportedG16_0 < 2 ^ 182 ∧ reportedG16_1 < 2 ^ 182 ∧ reportedG16_2 < 2 ^ 182 ∧
      reportedG16_3 < 2 ^ 182 ∧ reportedG16_4 < 2 ^ 182 := by
  rw [reportedG16_0_def, reportedG16_1_def, reportedG16_2_def, reportedG16_3_def,
    reportedG16_4_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Prime-power factorization of `oeisModulus = lcm(1..20)` (`p19.tex`, Section 3.2). -/
theorem oeisModulus_factorization :
    oeisModulus = 2 ^ 4 * 3 ^ 2 * 5 * 7 * 11 * 13 * 17 * 19 := by
  rw [oeisModulus_def]
  norm_num

/-- The product of any two residues strictly below their CRT primes fits strictly within `2^122`
(`p19.tex`, Section 2.4). -/
theorem mul_lt_pow122_of_lt_crtPrime {i j : Fin 4} {a b : ℕ}
    (ha : a < crtPrime i) (hb : b < crtPrime j) : a * b < 2 ^ 122 :=
  (Nat.mul_lt_mul'' ha hb).trans (crtPrime_mul_lt_pow122 i j)

/-- The reported 15-point labeled count `P(15)` lies strictly between `2^86` and `2^87`
(`p19.tex`, Section 3.2: `log₂ P(15) ≈ 86.0`). -/
theorem reportedP15_bounds : 2 ^ 86 < reportedP15 ∧ reportedP15 < 2 ^ 87 := by
  rw [reportedP15_def]
  constructor <;> norm_num

/-- Labeling-weight upper bound on reported 15-point counts (`p19.tex`, Section 2.1):
`P(15) ≤ A000112(15) * 15!`. -/
theorem reportedP15_le_reportedUnlabeled15_mul_factorial :
    reportedP15 ≤ reportedUnlabeled15 * Nat.factorial 15 := by
  rw [reportedP15_def, reportedUnlabeled15_def]
  norm_num [Nat.factorial]

/-- The reported 16-point poset count `G(16, 0) = P(16)` is strictly below `T(17)`
(`p19.tex`, Table 1). -/
theorem reportedG16_0_lt_reportedT17 : reportedG16_0 < reportedT17 := by
  rw [reportedG16_0_def, reportedT17_def]
  norm_num

end ReportedConstants

end

end Papers.arxiv_2606_31526
