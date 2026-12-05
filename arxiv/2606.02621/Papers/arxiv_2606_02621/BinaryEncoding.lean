module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel-Alejandro Reyes Jiménez, "A
   Fibonacci theorem for Collatz trajectories via modular graph structure", arXiv:2606.02621,
   https://arxiv.org/abs/2606.02621. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Collatz.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.ModEq

/-!
# Binary Encoding and Corrective Residues for the Integer Collatz Map

This module formalizes the binary encoding and corrective-residue theory for the accelerated
Collatz map $T : \mathbb{Z} \to \mathbb{Z}$ given by $T(n) = n/2$ for even $n$ and
$T(n) = (3n+1)/2$ for odd $n$.

Every declaration in this module is proved under standard Lean axioms (zero `sorry`, zero
custom axioms).

## Main declarations

- `collatzInt`, `collatzInt_def`, `collatzInt_of_even`, `collatzInt_of_odd`,
  `two_mul_collatzInt_of_even`, `two_mul_collatzInt_of_odd`, `collatzInt_two_mul`,
  `collatzInt_two_mul_add_one`, `collatzInt_natCast`, `iterate_collatzInt_natCast`:
  the accelerated Collatz map on $\mathbb{Z}$ and its bridge to `Nat.collatzStep`.
- `collatzParityBit`, `binaryEncoding`, `binaryEncoding_snoc`, `hammingWeight`, `partialWeight`,
  `partialWeight_le_hammingWeight`, `correctiveResidue`:
  the $m$-bit parity encoding $C^m(n)$, Hamming weight $s$, partial weights $r(i)$, and
  corrective residue $R(c)$.
- `two_pow_mul_iterate_collatzInt`, `correctiveResidue_eq_two_pow_sub`,
  `iterate_collatzInt_eq_rat`, `correctiveResidue_snoc`,
  `correctiveResidue_binaryEncoding_succ`:
  the structural identity $2^m T^m(n) = 3^s n + R(C^m(n))$, explicit summation formula for $R$,
  and one-step recursive law.
- `example_eleven_four`: explicit verification at $n = 11$, $m = 4$.
- `binaryEncoding_add_two_pow`, `binaryEncoding_eq_iff_modEq`, `phiEquiv`, `phiEquiv_apply`,
  `bijOn_binaryEncoding_Icc`:
  periodicity of $C^m$ with period $2^m$ and the bijection
  $\Phi_m : \{1, \dots, 2^m\} \simeq (\mathrm{Fin}\,m \to \mathbb{Z}/2\mathbb{Z})$.
- `collatzParityBit_add_two_pow`, `binaryEncoding_add_two_pow_castSucc`,
  `binaryEncoding_add_two_pow_last`:
  antisymmetry of the $(m+1)$-th bit under shifts by $2^m$.
- `iterate_collatzInt_add_mul_two_pow`, `iterate_collatzInt_sub_mul_two_pow`:
  displacement law for $T^m(n \pm t \cdot 2^{m+k})$.
- `IsCollatzCycle`, `IsPositiveCollatzCycle`, `two_pow_sub_three_pow_ne_zero`,
  `iterate_collatzInt_eq_self_iff_mul`, `iterate_collatzInt_eq_self_iff_rat`,
  `hammingWeight_pos_of_iterate_eq_self_of_pos`:
  cycle predicates, multiplicative independence of $2$ and $3$, and rational cycle equation
  $n = R(C^m(n)) / (2^m - 3^s)$.

## Source correspondence

- `sec2_new.tex`:
  - Binary encoding, Hamming weight, and partial weights: `collatzInt`, `collatzParityBit`,
    `binaryEncoding`, `hammingWeight`, `partialWeight`, `correctiveResidue`.
  - `\label{eq:residuo-def}`,
    `\label{eq:residuo-correctivo}`:
    `two_pow_mul_iterate_collatzInt`, `correctiveResidue_eq_two_pow_sub`,
    `iterate_collatzInt_eq_rat`, `correctiveResidue_snoc`,
    `correctiveResidue_binaryEncoding_succ`.
  - Concrete example at $n = 11$, $m = 4$: `example_eleven_four`.
  - `\label{prop:biy-fractal}`: `binaryEncoding_add_two_pow`, `binaryEncoding_eq_iff_modEq`,
    `phiEquiv`, `bijOn_binaryEncoding_Icc`.
  - `\label{lem:antisimet}`: `collatzParityBit_add_two_pow`,
    `binaryEncoding_add_two_pow_castSucc`, `binaryEncoding_add_two_pow_last`.
  - `\label{lem:traslacion}`: `iterate_collatzInt_add_mul_two_pow`,
    `iterate_collatzInt_sub_mul_two_pow`.
  - `\label{lem:cycle-eq}`, `\label{eq:ciclos}`: `IsCollatzCycle`, `IsPositiveCollatzCycle`,
    `two_pow_sub_three_pow_ne_zero`, `iterate_collatzInt_eq_self_iff_mul`,
    `iterate_collatzInt_eq_self_iff_rat`, `hammingWeight_pos_of_iterate_eq_self_of_pos`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02621

/-! ### 1. The Accelerated Collatz Map on Integers -/

/-- The accelerated Collatz map $T : \mathbb{Z} \to \mathbb{Z}$, sending even $n$ to $n / 2$ and
odd $n$ to $(3n + 1) / 2$. -/
def collatzInt (n : ℤ) : ℤ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- Definitional equality for `collatzInt`. -/
lemma collatzInt_def (n : ℤ) :
    collatzInt n = if Even n then n / 2 else (3 * n + 1) / 2 :=
  rfl

/-- Evaluation of `collatzInt` on an even integer. -/
theorem collatzInt_of_even {n : ℤ} (hn : Even n) : collatzInt n = n / 2 := by
  simp [collatzInt_def, hn]

/-- Evaluation of `collatzInt` on an odd integer. -/
theorem collatzInt_of_odd {n : ℤ} (hn : Odd n) : collatzInt n = (3 * n + 1) / 2 := by
  have hne : ¬ Even n := Int.not_even_iff_odd.mpr hn
  simp [collatzInt_def, hne]

/-- Evaluation of `collatzInt` on `2 * n`. -/
@[simp, grind =]
theorem collatzInt_two_mul (n : ℤ) : collatzInt (2 * n) = n := by
  have hev : Even (2 * n) := ⟨n, by ring⟩
  rw [collatzInt_of_even hev]
  omega

/-- Evaluation of `collatzInt` on `2 * n + 1`. -/
@[simp, grind =]
theorem collatzInt_two_mul_add_one (n : ℤ) : collatzInt (2 * n + 1) = 3 * n + 2 := by
  have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
  rw [collatzInt_of_odd hodd]
  omega

/-- Exact doubling identity for `collatzInt` on an even integer: `2 * T(n) = n`. -/
theorem two_mul_collatzInt_of_even {n : ℤ} (hn : Even n) : 2 * collatzInt n = n := by
  rcases hn with ⟨k, rfl⟩
  rw [show k + k = 2 * k by ring, collatzInt_two_mul]

/-- Exact doubling identity for `collatzInt` on an odd integer: `2 * T(n) = 3 * n + 1`. -/
theorem two_mul_collatzInt_of_odd {n : ℤ} (hn : Odd n) : 2 * collatzInt n = 3 * n + 1 := by
  rcases hn with ⟨k, rfl⟩
  rw [collatzInt_two_mul_add_one]
  ring

/-- Bridge between `collatzInt` on natural-number casts and `PaperLib.Nat.collatzStep`. -/
@[simp, grind =]
theorem collatzInt_natCast (n : ℕ) : collatzInt (n : ℤ) = (PaperLib.Nat.collatzStep n : ℤ) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [PaperLib.Nat.collatzStep_two_mul]
    push_cast
    exact collatzInt_two_mul (k : ℤ)
  · rw [PaperLib.Nat.collatzStep_two_mul_add_one]
    push_cast
    exact collatzInt_two_mul_add_one (k : ℤ)

/-- Bridge between iterates of `collatzInt` on natural-number casts and iterates of
`PaperLib.Nat.collatzStep`. -/
@[simp, grind =]
theorem iterate_collatzInt_natCast (k n : ℕ) :
    collatzInt^[k] (n : ℤ) = (PaperLib.Nat.collatzStep^[k] n : ℤ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, collatzInt_natCast, ih]

/-! ### 2. Binary Encoding, Weights, and Corrective Residue -/

/-- Parity bit `(T^j(n) mod 2) ∈ ZMod 2` of the `j`-th iterate of `collatzInt` starting at `n`. -/
def collatzParityBit (n : ℤ) (j : ℕ) : ZMod 2 :=
  (collatzInt^[j] n : ZMod 2)

/-- Definitional equality for `collatzParityBit`. -/
lemma collatzParityBit_def (n : ℤ) (j : ℕ) :
    collatzParityBit n j = (collatzInt^[j] n : ZMod 2) :=
  rfl

/-- The `m`-bit binary encoding `C^m(n) = (c_1, ..., c_m) ∈ (Fin m → ZMod 2)` recording the
parities of `n, T(n), ..., T^(m-1)(n)`. -/
def binaryEncoding (m : ℕ) (n : ℤ) : Fin m → ZMod 2 :=
  fun j ↦ collatzParityBit n j.1

/-- Definitional equality for `binaryEncoding`. -/
lemma binaryEncoding_def (m : ℕ) (n : ℤ) :
    binaryEncoding m n = fun j ↦ collatzParityBit n j.1 :=
  rfl

/-- Coordinate evaluation of `binaryEncoding`. -/
@[simp, grind =]
theorem binaryEncoding_apply (m : ℕ) (n : ℤ) (j : Fin m) :
    binaryEncoding m n j = collatzParityBit n j.1 :=
  rfl

/-- Snoc decomposition of `binaryEncoding (m + 1) n`. -/
theorem binaryEncoding_snoc (m : ℕ) (n : ℤ) :
    binaryEncoding (m + 1) n = Fin.snoc (binaryEncoding m n) (collatzParityBit n m) := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [Fin.snoc_last]
  · simp [Fin.snoc_castSucc]

/-- Hamming weight `s(c) = ∑ j, (c j).val` counting the `1`-entries of a binary word `c`. -/
def hammingWeight {m : ℕ} (c : Fin m → ZMod 2) : ℕ :=
  ∑ j : Fin m, (c j).val

/-- Definitional equality for `hammingWeight`. -/
lemma hammingWeight_def {m : ℕ} (c : Fin m → ZMod 2) :
    hammingWeight c = ∑ j : Fin m, (c j).val :=
  rfl

/-- Partial Hamming weight `r(k) = ∑_{j < k} (c j).val` of a binary word `c` up to prefix length
`k`. -/
def partialWeight {m : ℕ} (c : Fin m → ZMod 2) (k : ℕ) : ℕ :=
  ∑ j : Fin m, if j.1 < k then (c j).val else 0

/-- Definitional equality for `partialWeight`. -/
lemma partialWeight_def {m : ℕ} (c : Fin m → ZMod 2) (k : ℕ) :
    partialWeight c k = ∑ j : Fin m, if j.1 < k then (c j).val else 0 :=
  rfl

/-- Every partial weight is bounded above by the total Hamming weight. -/
theorem partialWeight_le_hammingWeight {m : ℕ} (c : Fin m → ZMod 2) (k : ℕ) :
    partialWeight c k ≤ hammingWeight c := by
  rw [partialWeight_def, hammingWeight_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs <;> omega

/-- Corrective residue `R(c) = ∑ j, 3^(s - r(j + 1)) * 2^j * (c j).val` associated to a binary
word `c : Fin m → ZMod 2`. -/
def correctiveResidue {m : ℕ} (c : Fin m → ZMod 2) : ℕ :=
  ∑ j : Fin m, 3 ^ (hammingWeight c - partialWeight c (j.1 + 1)) * 2 ^ j.1 * (c j).val

/-- Definitional equality for `correctiveResidue`. -/
lemma correctiveResidue_def {m : ℕ} (c : Fin m → ZMod 2) :
    correctiveResidue c =
      ∑ j : Fin m, 3 ^ (hammingWeight c - partialWeight c (j.1 + 1)) * 2 ^ j.1 * (c j).val :=
  rfl

private lemma intCast_zmod_two_of_even {x : ℤ} (hx : Even x) : (x : ZMod 2) = 0 := by
  rcases hx with ⟨k, rfl⟩
  rw [show k + k = 2 * k by ring]
  simp only [Int.cast_mul, Int.cast_ofNat]
  rw [show (2 : ZMod 2) = 0 from by decide, zero_mul]

private lemma intCast_zmod_two_of_odd {x : ℤ} (hx : Odd x) : (x : ZMod 2) = 1 := by
  rcases hx with ⟨k, rfl⟩
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
  rw [show (2 : ZMod 2) = 0 from by decide, zero_mul, zero_add]

private lemma hammingWeight_snoc {m : ℕ} (c : Fin m → ZMod 2) (b : ZMod 2) :
    hammingWeight (Fin.snoc c b) = hammingWeight c + b.val := by
  rw [hammingWeight_def, hammingWeight_def, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private lemma partialWeight_of_le {m : ℕ} (c : Fin m → ZMod 2) {k : ℕ} (hk : m ≤ k) :
    partialWeight c k = hammingWeight c := by
  rw [partialWeight_def, hammingWeight_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.1 < k := lt_of_lt_of_le j.2 hk
  simp [hj]

private lemma zmod_two_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma partialWeight_snoc_of_le {m : ℕ} (c : Fin m → ZMod 2) (b : ZMod 2)
    {k : ℕ} (hk : k ≤ m) :
    partialWeight (Fin.snoc c b) k = partialWeight c k := by
  rw [partialWeight_def, partialWeight_def, Fin.sum_univ_castSucc]
  have hnot : ¬ (m < k) := Nat.not_lt.mpr hk
  simp [hnot]

/-! ### 3. Structural Identity and Recursive Law -/

/-- Recursive law for `correctiveResidue` under appending a parity bit `b : ZMod 2`. -/
theorem correctiveResidue_snoc {m : ℕ} (c : Fin m → ZMod 2) (b : ZMod 2) :
    correctiveResidue (Fin.snoc c b) =
      if b = 0 then correctiveResidue c else 3 * correctiveResidue c + 2 ^ m := by
  rcases zmod_two_eq_zero_or_one b with rfl | rfl
  · have hlast_pw : partialWeight (Fin.snoc c (0 : ZMod 2)) (m + 1) =
        hammingWeight (Fin.snoc c (0 : ZMod 2)) :=
      partialWeight_of_le _ (le_refl (m + 1))
    rw [correctiveResidue_def, Fin.sum_univ_castSucc]
    simp only [Fin.val_last, hlast_pw, Nat.sub_self, pow_zero, one_mul, Fin.snoc_last,
      ZMod.val_zero, mul_zero, add_zero, ↓reduceIte]
    rw [correctiveResidue_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.1 + 1 ≤ m := j.2
    rw [Fin.val_castSucc, hammingWeight_snoc, ZMod.val_zero, add_zero,
      partialWeight_snoc_of_le c (0 : ZMod 2) hj, Fin.snoc_castSucc]
  · have hne : (1 : ZMod 2) ≠ 0 := by decide
    have hlast_pw : partialWeight (Fin.snoc c (1 : ZMod 2)) (m + 1) =
        hammingWeight (Fin.snoc c (1 : ZMod 2)) :=
      partialWeight_of_le _ (le_refl (m + 1))
    rw [correctiveResidue_def, Fin.sum_univ_castSucc]
    simp only [Fin.val_last, hlast_pw, Nat.sub_self, pow_zero, one_mul, Fin.snoc_last,
      ZMod.val_one, mul_one, hne, ↓reduceIte]
    congr 1
    rw [correctiveResidue_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.1 + 1 ≤ m := j.2
    have hle : partialWeight c (j.1 + 1) ≤ hammingWeight c :=
      partialWeight_le_hammingWeight c (j.1 + 1)
    rw [Fin.val_castSucc, hammingWeight_snoc, ZMod.val_one,
      partialWeight_snoc_of_le c (1 : ZMod 2) hj, Fin.snoc_castSucc]
    have hexp : hammingWeight c + 1 - partialWeight c (j.1 + 1) =
        (hammingWeight c - partialWeight c (j.1 + 1)) + 1 := by
      omega
    rw [hexp, pow_succ']
    ring

/-- One-step recursive law for the corrective residue of `binaryEncoding (m + 1) n`. -/
theorem correctiveResidue_binaryEncoding_succ (m : ℕ) (n : ℤ) :
    correctiveResidue (binaryEncoding (m + 1) n) =
      if collatzParityBit n m = 0 then correctiveResidue (binaryEncoding m n)
      else 3 * correctiveResidue (binaryEncoding m n) + 2 ^ m := by
  rw [binaryEncoding_snoc, correctiveResidue_snoc]

/-- Structural identity for `collatzInt` iterates:
`2 ^ m * T^m(n) = 3 ^ s * n + R(C^m(n))`. -/
theorem two_pow_mul_iterate_collatzInt (m : ℕ) (n : ℤ) :
    2 ^ m * collatzInt^[m] n =
      3 ^ hammingWeight (binaryEncoding m n) * n +
        (correctiveResidue (binaryEncoding m n) : ℤ) := by
  induction m with
  | zero =>
    have hc : hammingWeight (binaryEncoding 0 n) = 0 := by
      simp [hammingWeight_def]
    have hr : correctiveResidue (binaryEncoding 0 n) = 0 := by
      simp [correctiveResidue_def]
    simp [hc, hr]
  | succ m ih =>
    set x : ℤ := collatzInt^[m] n
    have hstep : collatzInt^[m + 1] n = collatzInt x := Function.iterate_succ_apply' collatzInt m n
    have hbin : binaryEncoding (m + 1) n = Fin.snoc (binaryEncoding m n) (collatzParityBit n m) :=
      binaryEncoding_snoc m n
    rcases Int.even_or_odd x with hx | hx
    · have hbit : collatzParityBit n m = 0 := by
        rw [collatzParityBit_def]
        exact intCast_zmod_two_of_even hx
      have h2x : 2 * collatzInt x = x := two_mul_collatzInt_of_even hx
      have hs : hammingWeight (binaryEncoding (m + 1) n) = hammingWeight (binaryEncoding m n) := by
        rw [hbin, hbit, hammingWeight_snoc, ZMod.val_zero, add_zero]
      have hr : correctiveResidue (binaryEncoding (m + 1) n) =
          correctiveResidue (binaryEncoding m n) := by
        rw [correctiveResidue_binaryEncoding_succ, hbit]
        simp
      rw [hstep, hs, hr, pow_succ, mul_assoc, h2x]
      exact ih
    · have hbit : collatzParityBit n m = 1 := by
        rw [collatzParityBit_def]
        exact intCast_zmod_two_of_odd hx
      have h2x : 2 * collatzInt x = 3 * x + 1 := two_mul_collatzInt_of_odd hx
      have hs : hammingWeight (binaryEncoding (m + 1) n) =
          hammingWeight (binaryEncoding m n) + 1 := by
        rw [hbin, hbit, hammingWeight_snoc, ZMod.val_one]
      have hr : correctiveResidue (binaryEncoding (m + 1) n) =
          3 * correctiveResidue (binaryEncoding m n) + 2 ^ m := by
        rw [correctiveResidue_binaryEncoding_succ, hbit]
        simp
      rw [hstep, hs, hr, pow_succ, mul_assoc, h2x]
      push_cast
      calc (2 : ℤ) ^ m * (3 * x + 1)
          = 3 * (2 ^ m * x) + 2 ^ m := by ring
        _ = 3 * (3 ^ hammingWeight (binaryEncoding m n) * n +
              (correctiveResidue (binaryEncoding m n) : ℤ)) + 2 ^ m := by rw [ih]
        _ = 3 ^ (hammingWeight (binaryEncoding m n) + 1) * n +
              (3 * (correctiveResidue (binaryEncoding m n) : ℤ) + 2 ^ m) := by
          rw [pow_succ']
          ring

/-- Defining formula for the corrective residue:
`R(C^m(n)) = 2 ^ m * T^m(n) - 3 ^ s * n`. -/
theorem correctiveResidue_eq_two_pow_sub (m : ℕ) (n : ℤ) :
    (correctiveResidue (binaryEncoding m n) : ℤ) =
      2 ^ m * collatzInt^[m] n - 3 ^ hammingWeight (binaryEncoding m n) * n := by
  linarith [two_pow_mul_iterate_collatzInt m n]

/-- Rational closed form for iterates of `collatzInt`:
`T^m(n) = (3 ^ s * n + R(C^m(n))) / 2 ^ m`. -/
theorem iterate_collatzInt_eq_rat (m : ℕ) (n : ℤ) :
    (collatzInt^[m] n : ℚ) =
      (3 ^ hammingWeight (binaryEncoding m n) * (n : ℚ) +
        correctiveResidue (binaryEncoding m n)) / 2 ^ m := by
  have h := congrArg (Int.cast : ℤ → ℚ) (two_pow_mul_iterate_collatzInt m n)
  push_cast at h
  have h2 : (2 : ℚ) ^ m ≠ 0 := by positivity
  field_simp [h2]
  linarith

/-- Explicit numerical verification at `n = 11` and `m = 4`:
orbit `11 -> 17 -> 26 -> 13 -> 20`, binary encoding `![1, 1, 0, 1]`, Hamming weight `3`,
and corrective residue `23`. -/
theorem example_eleven_four :
    binaryEncoding 4 11 = ![1, 1, 0, 1] ∧
      hammingWeight (binaryEncoding 4 11) = 3 ∧
      correctiveResidue (binaryEncoding 4 11) = 23 ∧
      collatzInt^[4] 11 = 20 := by
  have h1 : collatzInt 11 = 17 := by
    rw [show (11 : ℤ) = 2 * 5 + 1 by norm_num, collatzInt_two_mul_add_one]
    norm_num
  have h2 : collatzInt 17 = 26 := by
    rw [show (17 : ℤ) = 2 * 8 + 1 by norm_num, collatzInt_two_mul_add_one]
    norm_num
  have h3 : collatzInt 26 = 13 := by
    rw [show (26 : ℤ) = 2 * 13 by norm_num, collatzInt_two_mul]
  have h4 : collatzInt 13 = 20 := by
    rw [show (13 : ℤ) = 2 * 6 + 1 by norm_num, collatzInt_two_mul_add_one]
    norm_num
  have hit0 : collatzInt^[0] 11 = 11 := rfl
  have hit1 : collatzInt^[1] 11 = 17 := by rw [Function.iterate_one, h1]
  have hit2 : collatzInt^[2] 11 = 26 := by rw [Function.iterate_succ_apply', hit1, h2]
  have hit3 : collatzInt^[3] 11 = 13 := by rw [Function.iterate_succ_apply', hit2, h3]
  have hit4 : collatzInt^[4] 11 = 20 := by rw [Function.iterate_succ_apply', hit3, h4]
  have hbin : binaryEncoding 4 11 = ![1, 1, 0, 1] := by
    ext j
    fin_cases j
    · rw [binaryEncoding_apply, collatzParityBit_def, hit0]
      decide
    · rw [binaryEncoding_apply, collatzParityBit_def, hit1]
      decide
    · rw [binaryEncoding_apply, collatzParityBit_def, hit2]
      decide
    · rw [binaryEncoding_apply, collatzParityBit_def, hit3]
      decide
  have hwt : hammingWeight (binaryEncoding 4 11) = 3 := by
    rw [hbin, hammingWeight_def, Fin.sum_univ_four]
    decide
  have hres : correctiveResidue (binaryEncoding 4 11) = 23 := by
    have h2pow := two_pow_mul_iterate_collatzInt 4 11
    rw [hwt, hit4] at h2pow
    omega
  exact ⟨hbin, hwt, hres, hit4⟩

/-! ### 4. Periodicity and Bijectivity of `binaryEncoding` -/

/-- Periodicity of the `m`-bit binary encoding with period `2 ^ m`:
`C^m(n + 2 ^ m) = C^m(n)` for all `n : ℤ`. -/
theorem binaryEncoding_add_two_pow (m : ℕ) (n : ℤ) :
    binaryEncoding m (n + 2 ^ m) = binaryEncoding m n := by
  induction m generalizing n with
  | zero =>
    ext j
    exact j.elim0
  | succ m ih =>
    rw [binaryEncoding_snoc, binaryEncoding_snoc]
    have hprefix : binaryEncoding m (n + 2 ^ (m + 1)) = binaryEncoding m n := by
      have hadd : n + 2 ^ (m + 1) = (n + 2 ^ m) + 2 ^ m := by
        rw [pow_succ']
        ring
      rw [hadd, ih (n + 2 ^ m), ih n]
    have hlast : collatzParityBit (n + 2 ^ (m + 1)) m = collatzParityBit n m := by
      have h1 := two_pow_mul_iterate_collatzInt m (n + 2 ^ (m + 1))
      have h2 := two_pow_mul_iterate_collatzInt m n
      rw [hprefix] at h1
      have hmul :
          (2 : ℤ) ^ m * collatzInt^[m] (n + 2 ^ (m + 1)) =
            (2 : ℤ) ^ m * (collatzInt^[m] n + 2 * 3 ^ hammingWeight (binaryEncoding m n)) := by
        calc (2 : ℤ) ^ m * collatzInt^[m] (n + 2 ^ (m + 1))
            = 3 ^ hammingWeight (binaryEncoding m n) * (n + 2 ^ (m + 1)) +
                (correctiveResidue (binaryEncoding m n) : ℤ) := h1
          _ = (3 ^ hammingWeight (binaryEncoding m n) * n +
                (correctiveResidue (binaryEncoding m n) : ℤ)) +
                2 ^ m * (2 * 3 ^ hammingWeight (binaryEncoding m n)) := by
              rw [pow_succ']
              ring
          _ = 2 ^ m * collatzInt^[m] n +
                2 ^ m * (2 * 3 ^ hammingWeight (binaryEncoding m n)) := by rw [← h2]
          _ = 2 ^ m * (collatzInt^[m] n + 2 * 3 ^ hammingWeight (binaryEncoding m n)) := by ring
      have hpow_ne : (2 : ℤ) ^ m ≠ 0 := by positivity
      have heq := mul_left_cancel₀ hpow_ne hmul
      rw [collatzParityBit_def, collatzParityBit_def, heq]
      push_cast
      rw [show (2 : ZMod 2) = 0 from by decide, zero_mul, add_zero]
    rw [hprefix, hlast]

private lemma binaryEncoding_sub_two_pow (m : ℕ) (n : ℤ) :
    binaryEncoding m (n - 2 ^ m) = binaryEncoding m n := by
  have h := binaryEncoding_add_two_pow m (n - 2 ^ m)
  simpa using h.symm

private lemma binaryEncoding_add_mul_two_pow (m : ℕ) (n t : ℤ) :
    binaryEncoding m (n + t * 2 ^ m) = binaryEncoding m n := by
  induction t using Int.induction_on with
  | zero => simp
  | succ t ih =>
    rw [show n + ((t : ℤ) + 1) * 2 ^ m = (n + (t : ℤ) * 2 ^ m) + 2 ^ m by ring,
      binaryEncoding_add_two_pow, ih]
  | pred t ih =>
    rw [show n + (-(t : ℤ) - 1) * 2 ^ m = (n + -(t : ℤ) * 2 ^ m) - 2 ^ m by ring,
      binaryEncoding_sub_two_pow, ih]

/-- Congruence characterization of `binaryEncoding`:
`C^m(n₁) = C^m(n₂)` if and only if `n₁ ≡ n₂ [ZMOD 2 ^ m]`. -/
theorem binaryEncoding_eq_iff_modEq (m : ℕ) (n₁ n₂ : ℤ) :
    binaryEncoding m n₁ = binaryEncoding m n₂ ↔ n₁ ≡ n₂ [ZMOD (2 ^ m : ℤ)] := by
  constructor
  · intro h
    have h1 := two_pow_mul_iterate_collatzInt m n₁
    have h2 := two_pow_mul_iterate_collatzInt m n₂
    rw [h] at h1
    set s : ℕ := hammingWeight (binaryEncoding m n₂)
    have hdiff : (3 ^ s : ℤ) * (n₂ - n₁) =
        (2 ^ m : ℤ) * (collatzInt^[m] n₂ - collatzInt^[m] n₁) := by
      linarith
    have hdvd_mul : (2 ^ m : ℤ) ∣ (3 ^ s : ℤ) * (n₂ - n₁) :=
      ⟨collatzInt^[m] n₂ - collatzInt^[m] n₁, hdiff⟩
    have hcop_nat : Nat.Coprime (2 ^ m) (3 ^ s) :=
      (by decide : Nat.Coprime 2 3).pow m s
    have hcop_int : IsCoprime (2 ^ m : ℤ) (3 ^ s : ℤ) := by
      simpa using hcop_nat.isCoprime.map (Int.castRingHom ℤ)
    have hdvd : (2 ^ m : ℤ) ∣ n₂ - n₁ := hcop_int.dvd_of_dvd_mul_left hdvd_mul
    exact Int.modEq_iff_dvd.mpr hdvd
  · intro h
    have hdvd : (2 ^ m : ℤ) ∣ n₂ - n₁ := Int.modEq_iff_dvd.mp h
    obtain ⟨t, ht⟩ := hdvd
    have hn₁ : n₁ = n₂ + (-t) * 2 ^ m := by linarith
    rw [hn₁]
    exact binaryEncoding_add_mul_two_pow m n₂ (-t)

/-- Bijectivity of `binaryEncoding m` from `{1, ..., 2 ^ m}` onto `Fin m → ZMod 2`. -/
theorem bijOn_binaryEncoding_Icc (m : ℕ) :
    Set.BijOn (binaryEncoding m) ↑(Finset.Icc (1 : ℤ) (2 ^ m)) Set.univ := by
  have hinj : Set.InjOn (binaryEncoding m) ↑(Finset.Icc (1 : ℤ) (2 ^ m)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_Icc, Set.mem_Icc] at hx hy
    have hmod := (binaryEncoding_eq_iff_modEq m x y).mp hxy
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
    have hpos : (0 : ℤ) < 2 ^ m := by positivity
    have hk0 : k = 0 := by
      rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
      · have hk_le : k ≤ -1 := by omega
        have hmul : (2 : ℤ) ^ m * k ≤ -(2 ^ m) := by
          calc (2 : ℤ) ^ m * k ≤ (2 : ℤ) ^ m * (-1) := mul_le_mul_of_nonneg_left hk_le hpos.le
            _ = -(2 ^ m) := by ring
        omega
      · rfl
      · have hk_ge : 1 ≤ k := by omega
        have hmul : (2 : ℤ) ^ m ≤ (2 : ℤ) ^ m * k := by
          calc (2 : ℤ) ^ m = (2 : ℤ) ^ m * 1 := by ring
            _ ≤ (2 : ℤ) ^ m * k := mul_le_mul_of_nonneg_left hk_ge hpos.le
        omega
    rw [hk0, mul_zero] at hk
    omega
  refine ⟨Set.mapsTo_univ _ _, hinj, ?_⟩
  have himg_card :
      ((Finset.Icc (1 : ℤ) (2 ^ m)).image (binaryEncoding m)).card =
        Fintype.card (Fin m → ZMod 2) := by
    rw [Finset.card_image_of_injOn hinj, Int.card_Icc]
    have hpow : ((2 : ℤ) ^ m + 1 - 1).toNat = 2 ^ m := by
      have heq : (2 : ℤ) ^ m + 1 - 1 = ((2 ^ m : ℕ) : ℤ) := by
        push_cast
        ring
      rw [heq, Int.toNat_natCast]
    rw [hpow, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have himg_univ : (Finset.Icc (1 : ℤ) (2 ^ m)).image (binaryEncoding m) = Finset.univ :=
    Finset.eq_univ_of_card _ himg_card
  intro c _
  have hc : c ∈ (Finset.Icc (1 : ℤ) (2 ^ m)).image (binaryEncoding m) := by
    rw [himg_univ]
    exact Finset.mem_univ c
  rcases Finset.mem_image.mp hc with ⟨n, hn, hnc⟩
  exact ⟨n, hn, hnc⟩

/-- The canonical bijection `Φ_m : {n : ℤ // 1 ≤ n ∧ n ≤ 2 ^ m} ≃ (Fin m → ZMod 2)` induced by
`binaryEncoding m`. -/
noncomputable def phiEquiv (m : ℕ) :
    {n : ℤ // 1 ≤ n ∧ n ≤ (2 ^ m : ℤ)} ≃ (Fin m → ZMod 2) :=
  Equiv.ofBijective (fun x ↦ binaryEncoding m x.1) (by
    have hbij := bijOn_binaryEncoding_Icc m
    constructor
    · intro x y hxy
      apply Subtype.ext
      exact hbij.injOn (by simp) (by simp) hxy
    · intro c
      obtain ⟨n, hn, hnc⟩ := hbij.surjOn (Set.mem_univ c)
      simp only [Finset.coe_Icc, Set.mem_Icc] at hn
      exact ⟨⟨n, hn⟩, hnc⟩)

/-- Evaluation formula for `phiEquiv`. -/
@[simp]
theorem phiEquiv_apply (m : ℕ) (x : {n : ℤ // 1 ≤ n ∧ n ≤ (2 ^ m : ℤ)}) :
    phiEquiv m x = binaryEncoding m x.1 :=
  rfl

/-! ### 5. Antisymmetry and Arithmetic Translation Laws -/

/-- Antisymmetry at level `m + 1`: shifting by `2 ^ m` complements the `m`-th parity bit. -/
theorem collatzParityBit_add_two_pow (m : ℕ) (n : ℤ) :
    collatzParityBit (n + 2 ^ m) m = 1 - collatzParityBit n m := by
  have h1 := two_pow_mul_iterate_collatzInt m (n + 2 ^ m)
  have h2 := two_pow_mul_iterate_collatzInt m n
  rw [binaryEncoding_add_two_pow] at h1
  set s : ℕ := hammingWeight (binaryEncoding m n)
  have hmul :
      (2 : ℤ) ^ m * collatzInt^[m] (n + 2 ^ m) =
        (2 : ℤ) ^ m * (collatzInt^[m] n + 3 ^ s) := by
    calc (2 : ℤ) ^ m * collatzInt^[m] (n + 2 ^ m)
        = 3 ^ s * (n + 2 ^ m) + (correctiveResidue (binaryEncoding m n) : ℤ) := h1
      _ = (3 ^ s * n + (correctiveResidue (binaryEncoding m n) : ℤ)) + 2 ^ m * 3 ^ s := by ring
      _ = 2 ^ m * collatzInt^[m] n + 2 ^ m * 3 ^ s := by rw [← h2]
      _ = 2 ^ m * (collatzInt^[m] n + 3 ^ s) := by ring
  have hpow_ne : (2 : ℤ) ^ m ≠ 0 := by positivity
  have heq := mul_left_cancel₀ hpow_ne hmul
  rw [collatzParityBit_def, collatzParityBit_def, heq]
  push_cast
  have h3 : ((3 : ZMod 2) ^ s) = 1 := by
    rw [show (3 : ZMod 2) = 1 from by decide, one_pow]
  rw [h3]
  rcases zmod_two_eq_zero_or_one ((collatzInt^[m] n : ℤ) : ZMod 2) with h | h <;> rw [h] <;> decide

/-- Shifting by `2 ^ m` preserves the first `m` entries of `binaryEncoding (m + 1)`. -/
theorem binaryEncoding_add_two_pow_castSucc (m : ℕ) (n : ℤ) (j : Fin m) :
    binaryEncoding (m + 1) (n + 2 ^ m) j.castSucc = binaryEncoding (m + 1) n j.castSucc := by
  simp only [binaryEncoding_apply, Fin.val_castSucc]
  exact congrFun (binaryEncoding_add_two_pow m n) j

/-- Shifting by `2 ^ m` complements the last entry of `binaryEncoding (m + 1)`. -/
theorem binaryEncoding_add_two_pow_last (m : ℕ) (n : ℤ) :
    binaryEncoding (m + 1) (n + 2 ^ m) (Fin.last m) =
      1 - binaryEncoding (m + 1) n (Fin.last m) := by
  simp only [binaryEncoding_apply, Fin.val_last]
  exact collatzParityBit_add_two_pow m n

/-- Arithmetic translation law for positive multiples of `2 ^ (m + k)`:
`T^m(n + t * 2 ^ (m + k)) = T^m(n) + t * 2 ^ k * 3 ^ s`. -/
theorem iterate_collatzInt_add_mul_two_pow (m k : ℕ) (n t : ℤ) :
    collatzInt^[m] (n + t * 2 ^ (m + k)) =
      collatzInt^[m] n + t * 2 ^ k * 3 ^ hammingWeight (binaryEncoding m n) := by
  have hbin : binaryEncoding m (n + t * 2 ^ (m + k)) = binaryEncoding m n := by
    rw [show n + t * 2 ^ (m + k) = n + (t * 2 ^ k) * 2 ^ m by
      rw [pow_add]
      ring]
    exact binaryEncoding_add_mul_two_pow m n (t * 2 ^ k)
  have h1 := two_pow_mul_iterate_collatzInt m (n + t * 2 ^ (m + k))
  have h2 := two_pow_mul_iterate_collatzInt m n
  rw [hbin] at h1
  set s : ℕ := hammingWeight (binaryEncoding m n)
  have hmul :
      (2 : ℤ) ^ m * collatzInt^[m] (n + t * 2 ^ (m + k)) =
        (2 : ℤ) ^ m * (collatzInt^[m] n + t * 2 ^ k * 3 ^ s) := by
    calc (2 : ℤ) ^ m * collatzInt^[m] (n + t * 2 ^ (m + k))
        = 3 ^ s * (n + t * 2 ^ (m + k)) +
            (correctiveResidue (binaryEncoding m n) : ℤ) := h1
      _ = (3 ^ s * n + (correctiveResidue (binaryEncoding m n) : ℤ)) +
            2 ^ m * (t * 2 ^ k * 3 ^ s) := by
          rw [pow_add]
          ring
      _ = 2 ^ m * collatzInt^[m] n + 2 ^ m * (t * 2 ^ k * 3 ^ s) := by rw [← h2]
      _ = 2 ^ m * (collatzInt^[m] n + t * 2 ^ k * 3 ^ s) := by ring
  exact mul_left_cancel₀ (by positivity) hmul

/-- Arithmetic translation law for subtracted multiples of `2 ^ (m + k)`:
`T^m(n - t * 2 ^ (m + k)) = T^m(n) - t * 2 ^ k * 3 ^ s`. -/
theorem iterate_collatzInt_sub_mul_two_pow (m k : ℕ) (n t : ℤ) :
    collatzInt^[m] (n - t * 2 ^ (m + k)) =
      collatzInt^[m] n - t * 2 ^ k * 3 ^ hammingWeight (binaryEncoding m n) := by
  have h := iterate_collatzInt_add_mul_two_pow m k n (-t)
  rw [show n + -t * 2 ^ (m + k) = n - t * 2 ^ (m + k) by ring] at h
  rw [h]
  ring

/-! ### 6. Cycle Predicates and the Cycle Equation -/

/-- Predicate asserting that `n` generates a primitive cycle of exact length `m ≥ 1` under
`collatzInt`. -/
def IsCollatzCycle (m : ℕ) (n : ℤ) : Prop :=
  1 ≤ m ∧ collatzInt^[m] n = n ∧ ∀ j : ℕ, 1 ≤ j → j < m → collatzInt^[j] n ≠ n

/-- Definitional equality for `IsCollatzCycle`. -/
lemma isCollatzCycle_def (m : ℕ) (n : ℤ) :
    IsCollatzCycle m n =
      (1 ≤ m ∧ collatzInt^[m] n = n ∧ ∀ j : ℕ, 1 ≤ j → j < m → collatzInt^[j] n ≠ n) :=
  rfl

/-- Unfolding characterization of `IsCollatzCycle`. -/
@[simp, grind =]
theorem isCollatzCycle_iff (m : ℕ) (n : ℤ) :
    IsCollatzCycle m n ↔
      1 ≤ m ∧ collatzInt^[m] n = n ∧ ∀ j : ℕ, 1 ≤ j → j < m → collatzInt^[j] n ≠ n :=
  Iff.rfl

/-- Predicate asserting that `n > 0` generates a positive primitive cycle of length `m ≥ 1`
under `collatzInt`. -/
def IsPositiveCollatzCycle (m : ℕ) (n : ℤ) : Prop :=
  IsCollatzCycle m n ∧ 0 < n

/-- Definitional equality for `IsPositiveCollatzCycle`. -/
lemma isPositiveCollatzCycle_def (m : ℕ) (n : ℤ) :
    IsPositiveCollatzCycle m n = (IsCollatzCycle m n ∧ 0 < n) :=
  rfl

/-- Unfolding characterization of `IsPositiveCollatzCycle`. -/
@[simp, grind =]
theorem isPositiveCollatzCycle_iff (m : ℕ) (n : ℤ) :
    IsPositiveCollatzCycle m n ↔ IsCollatzCycle m n ∧ 0 < n :=
  Iff.rfl

/-- Multiplicative independence of `2` and `3`: `2 ^ m - 3 ^ s ≠ 0` whenever `s ≥ 1`. -/
theorem two_pow_sub_three_pow_ne_zero {m s : ℕ} (hs : 1 ≤ s) : (2 ^ m : ℤ) - 3 ^ s ≠ 0 := by
  intro h
  have hz : ((2 ^ m : ℕ) : ℤ) = ((3 ^ s : ℕ) : ℤ) := by
    push_cast
    exact sub_eq_zero.mp h
  have heq : 2 ^ m = 3 ^ s := Int.ofNat.inj hz
  have hdvd3 : 3 ∣ 3 ^ s := dvd_pow_self 3 (by omega)
  have hdvd2 : 3 ∣ 2 ^ m := heq ▸ hdvd3
  have hdvd : 3 ∣ 2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow hdvd2
  omega

/-- Multiplicative cycle equation: `T^m(n) = n` iff `(2 ^ m - 3 ^ s) * n = R(C^m(n))`. -/
theorem iterate_collatzInt_eq_self_iff_mul (m : ℕ) (n : ℤ) :
    collatzInt^[m] n = n ↔
      ((2 ^ m : ℤ) - 3 ^ hammingWeight (binaryEncoding m n)) * n =
        (correctiveResidue (binaryEncoding m n) : ℤ) := by
  have hstruct := two_pow_mul_iterate_collatzInt m n
  have h2pos : (2 : ℤ) ^ m ≠ 0 := by positivity
  constructor
  · intro h
    rw [h] at hstruct
    linarith
  · intro h
    have hmul : (2 : ℤ) ^ m * collatzInt^[m] n = (2 : ℤ) ^ m * n := by
      linarith
    exact mul_left_cancel₀ h2pos hmul

/-- Rational cycle equation: when `s ≥ 1`, `T^m(n) = n` iff `n = R(C^m(n)) / (2 ^ m - 3 ^ s)`. -/
theorem iterate_collatzInt_eq_self_iff_rat {m : ℕ} {n : ℤ}
    (hs : 1 ≤ hammingWeight (binaryEncoding m n)) :
    collatzInt^[m] n = n ↔
      (n : ℚ) =
        (correctiveResidue (binaryEncoding m n) : ℚ) /
          ((2 ^ m : ℚ) - 3 ^ hammingWeight (binaryEncoding m n)) := by
  have hne_int : (2 ^ m : ℤ) - 3 ^ hammingWeight (binaryEncoding m n) ≠ 0 :=
    two_pow_sub_three_pow_ne_zero hs
  have hne_rat : (2 ^ m : ℚ) - 3 ^ hammingWeight (binaryEncoding m n) ≠ 0 := by
    exact_mod_cast hne_int
  rw [iterate_collatzInt_eq_self_iff_mul]
  constructor
  · intro h
    have hq : ((2 ^ m : ℚ) - 3 ^ hammingWeight (binaryEncoding m n)) * (n : ℚ) =
        (correctiveResidue (binaryEncoding m n) : ℚ) := by
      exact_mod_cast h
    exact (eq_div_iff hne_rat).mpr (by linarith)
  · intro h
    have hq : (n : ℚ) * ((2 ^ m : ℚ) - 3 ^ hammingWeight (binaryEncoding m n)) =
        (correctiveResidue (binaryEncoding m n) : ℚ) :=
      (eq_div_iff hne_rat).mp h
    exact_mod_cast (by linarith :
      ((2 : ℚ) ^ m - 3 ^ hammingWeight (binaryEncoding m n)) * (n : ℚ) =
        (correctiveResidue (binaryEncoding m n) : ℚ))

private lemma correctiveResidue_pos_of_hammingWeight_pos {m : ℕ} {c : Fin m → ZMod 2}
    (hs : 1 ≤ hammingWeight c) : 0 < correctiveResidue c := by
  have hex : ∃ j ∈ (Finset.univ : Finset (Fin m)), (c j).val ≠ 0 := by
    by_contra hnot
    push Not at hnot
    have hzero : hammingWeight c = 0 := by
      rw [hammingWeight_def]
      exact Finset.sum_eq_zero hnot
    omega
  obtain ⟨j₀, hj₀, hval⟩ := hex
  have hterm :
      0 < 3 ^ (hammingWeight c - partialWeight c (j₀.1 + 1)) * 2 ^ j₀.1 * (c j₀).val := by
    positivity
  have hle :
      3 ^ (hammingWeight c - partialWeight c (j₀.1 + 1)) * 2 ^ j₀.1 * (c j₀).val ≤
        correctiveResidue c := by
    rw [correctiveResidue_def]
    exact Finset.single_le_sum (f := fun j : Fin m ↦
      3 ^ (hammingWeight c - partialWeight c (j.1 + 1)) * 2 ^ j.1 * (c j).val)
      (fun j _ ↦ Nat.zero_le _) hj₀
  omega

/-- Every positive fixed point of `T^m` (`m ≥ 1`, `n > 0`) takes at least one odd step (`s ≥ 1`)
and satisfies `3 ^ s < 2 ^ m`. -/
theorem hammingWeight_pos_of_iterate_eq_self_of_pos {m : ℕ} {n : ℤ}
    (hm : 1 ≤ m) (hn : 0 < n) (hcyc : collatzInt^[m] n = n) :
    1 ≤ hammingWeight (binaryEncoding m n) ∧ 3 ^ hammingWeight (binaryEncoding m n) < 2 ^ m := by
  set c := binaryEncoding m n
  set s := hammingWeight c
  have hmul : ((2 ^ m : ℤ) - 3 ^ s) * n = (correctiveResidue c : ℤ) :=
    (iterate_collatzInt_eq_self_iff_mul m n).mp hcyc
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have hs_zero : s = 0 := by omega
    have hcj_zero : ∀ j : Fin m, (c j).val = 0 := by
      have hsum : ∑ j : Fin m, (c j).val = 0 := hs_zero
      exact fun j ↦ (Finset.sum_eq_zero_iff.mp hsum) j (Finset.mem_univ j)
    have hR0 : correctiveResidue c = 0 := by
      rw [correctiveResidue_def]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hcj_zero j, mul_zero]
    rw [hs_zero, hR0] at hmul
    push_cast at hmul
    have h2m : (0 : ℤ) < (2 : ℤ) ^ m - 3 ^ 0 := by
      have hpow : (2 : ℕ) ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
      have h2m_int : (2 : ℤ) ≤ 2 ^ m := by exact_mod_cast hpow
      omega
    have hprod : 0 < ((2 : ℤ) ^ m - 3 ^ 0) * n := mul_pos h2m hn
    linarith
  have hRpos : (0 : ℤ) < (correctiveResidue c : ℤ) := by
    exact_mod_cast correctiveResidue_pos_of_hammingWeight_pos hs_pos
  have hdiff_pos : (0 : ℤ) < (2 ^ m : ℤ) - 3 ^ s := by
    by_contra hle
    have hle' : (2 ^ m : ℤ) - 3 ^ s ≤ 0 := by omega
    have hprod : ((2 ^ m : ℤ) - 3 ^ s) * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle' hn.le
    linarith
  have hlt : (3 ^ s : ℤ) < 2 ^ m := by linarith
  exact ⟨hs_pos, by exact_mod_cast hlt⟩

/-- Witness of the positive `1 <-> 2` Collatz cycle: `IsPositiveCollatzCycle 2 1`. -/
theorem isPositiveCollatzCycle_two_one : IsPositiveCollatzCycle 2 1 := by
  refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
  · have h1 : collatzInt 1 = 2 := by
      rw [show (1 : ℤ) = 2 * 0 + 1 by norm_num, collatzInt_two_mul_add_one]
      norm_num
    have h2 : collatzInt 2 = 1 := by
      rw [show (2 : ℤ) = 2 * 1 by norm_num, collatzInt_two_mul]
    simp [Function.iterate_succ_apply', h1, h2]
  · intro j hj1 hjm
    have hj_eq : j = 1 := by omega
    subst hj_eq
    have h1 : collatzInt 1 = 2 := by
      rw [show (1 : ℤ) = 2 * 0 + 1 by norm_num, collatzInt_two_mul_add_one]
      norm_num
    simp [h1]

end Papers.arxiv_2606_02621
