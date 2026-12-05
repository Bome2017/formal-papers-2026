module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, "$\mathit{SB}(3,n)$ has no
   Hamiltonian cycle when $n$ is even: a sign-of-permutation proof, with extension to all odd
   $m\equiv 3\pmod 4$", arXiv:2605.09489, https://arxiv.org/abs/2605.09489. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Necklace
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Necklace Enumeration, Dihedral Burnside Counting, and Even-Length Parity

This module formalizes the necklace enumeration formulas, dihedral group action on length-$n$
words, reflection fixed-point counts, bracelet orbit identity, and necklace parity theorems for
even word length $n$ under standard Lean axioms.

Over an $m$-letter alphabet $\Sigma_m$ modeled by `Fin m`, length-$n$ necklaces are cyclic-rotation
orbits `Necklace (Fin m) n`, counted by `necklaceCount n m`. Extending cyclic rotations by word
reversal `reverseWord` yields an action of `DihedralGroup n` on `Fin n → α` whose orbits are
bracelets `Bracelet α n`, counted by `braceletCount n m`. Applying the Cauchy–Frobenius (Burnside)
orbit-counting formula to `DihedralGroup n` for positive even $n$ yields the fourfold bracelet
identity
$$4 \, |D_n\text{-orbits}| = 2 \, N(n, m) + (m + 1) \, m^{n / 2},$$
from which $N(n, m)$ is even whenever $m \equiv 3 \pmod{4}$ and odd whenever
$m \equiv 1 \pmod{4}$. Descending reversal to `Necklace α n` via `necklaceReverse` yields the
index-$2$ bracelet identity $2 \, |D_n\text{-orbits}| = N(n, m) + \#\mathrm{Rfix}$ and all worked
counts and non-palindromic reversal-fixed witnesses at $(m, n) = (3, 4)$.

## Main declarations

* `Papers.«arxiv-2605.09489».necklaceCount`,
  `Papers.«arxiv-2605.09489».necklaceCount_mul_eq_sum_gcd`,
  `Papers.«arxiv-2605.09489».necklaceCount_eq_sum_gcd_div`,
  `Papers.«arxiv-2605.09489».necklaceCount_eq_sum_gcd_rat`,
  `Papers.«arxiv-2605.09489».necklaceCount_mul_eq_sum_totient`,
  `Papers.«arxiv-2605.09489».necklaceCount_eq_sum_totient_div`,
  `Papers.«arxiv-2605.09489».necklaceCount_eq_sum_totient_rat`:
  the necklace count $N(n, m)$ and both cyclic Burnside GCD and divisor-totient formulas over
  `ℕ` and `ℚ`.
* `Papers.«arxiv-2605.09489».reverseWord`,
  `Papers.«arxiv-2605.09489».dihedralWordMulAction`,
  `Papers.«arxiv-2605.09489».Bracelet`,
  `Papers.«arxiv-2605.09489».braceletCount`,
  `Papers.«arxiv-2605.09489».reflectionIndexMap`:
  word reversal $R$, the `DihedralGroup n` action on `Fin n → α`, the bracelet orbit quotient
  `Bracelet α n`, the totalized count `braceletCount n m`, and the reflection coordinate involution
  $\psi_k(i) = (n - 1 + k - i) \bmod n$.
* `Papers.«arxiv-2605.09489».card_fixedBy_sr_of_odd`,
  `Papers.«arxiv-2605.09489».card_fixedBy_sr_of_even`,
  `Papers.«arxiv-2605.09489».card_fixedBy_r_zmod`,
  `Papers.«arxiv-2605.09489».card_fixedBy_r`,
  `Papers.«arxiv-2605.09489».sum_card_fixedBy_sr`,
  `Papers.«arxiv-2605.09489».sum_card_fixedBy_r`,
  `Papers.«arxiv-2605.09489».four_mul_braceletCount_eq`,
  `Papers.«arxiv-2605.09489».braceletCount_eq_rat`,
  `Papers.«arxiv-2605.09489».braceletCount_eq_of_mod_four_eq_three`:
  fixed-point cardinalities of reflections and rotations, their sums over $0 \le k < n$, and the
  dihedral Burnside bracelet formula.
* `Papers.«arxiv-2605.09489».even_necklaceCount_of_mod_four_eq_three`,
  `Papers.«arxiv-2605.09489».odd_necklaceCount_of_mod_four_eq_one`:
  evenness of $N(n, m)$ when $m \equiv 3 \pmod{4}$ and oddness when $m \equiv 1 \pmod{4}$ for
  positive even $n$.
* `Papers.«arxiv-2605.09489».necklaceReverse`,
  `Papers.«arxiv-2605.09489».reversalFixedNecklaceCount`,
  `Papers.«arxiv-2605.09489».two_mul_braceletCount_eq`,
  `Papers.«arxiv-2605.09489».reversalFixedNecklaceCount_eq`,
  `Papers.«arxiv-2605.09489».necklaceCount_four_three`,
  `Papers.«arxiv-2605.09489».braceletCount_four_three`,
  `Papers.«arxiv-2605.09489».reversalFixedNecklaceCount_four_three`,
  `Papers.«arxiv-2605.09489».necklaceReverse_mk_example_four_three`,
  `Papers.«arxiv-2605.09489».not_palindrome_of_mk_eq_example_four_three`:
  induced reversal on necklaces, the index-$2$ bracelet identity, closed form for $\#\mathrm{Rfix}$,
  and all concrete $(m, n) = (3, 4)$ evaluations and witnesses.

## Source correspondence

Corresponds to Section 4 and Section 5 of `ex224.tex`
(`arXiv:2605.09489`):
* Definition 9 (`\label{def:necklace}`, lines 278–294) — `necklaceCount`,
  `necklaceCount_mul_eq_sum_gcd`, `necklaceCount_eq_sum_gcd_div`, `necklaceCount_eq_sum_gcd_rat`,
  `necklaceCount_mul_eq_sum_totient`, `necklaceCount_eq_sum_totient_div`,
  `necklaceCount_eq_sum_totient_rat`.
* Lemma 10 and Eq. (4) (`\label{lem:Npar}`, `\label{eq:Dorbits}`, lines 307–347) — `reverseWord`,
  `dihedralWordMulAction`, `Bracelet`, `braceletCount`, `reflectionIndexMap`,
  `reflectionIndexMap_involutive`, `card_fixed_reflectionIndexMap_of_even`,
  `card_fixed_reflectionIndexMap_of_odd`, `card_fixedBy_sr_of_odd`, `card_fixedBy_sr_of_even`,
  `card_fixedBy_r_zmod`, `card_fixedBy_r`, `sum_card_fixedBy_sr`, `sum_card_fixedBy_r`,
  `four_mul_braceletCount_eq`, `braceletCount_eq_rat`, `braceletCount_eq_of_mod_four_eq_three`,
  `even_necklaceCount_of_mod_four_eq_three`.
* Example 11 (`\label{ex:n4burnside}`, lines 349–401) — `necklaceReverse`,
  `reversalFixedNecklaceCount`, `two_mul_braceletCount_eq`,
  `two_mul_reversalFixedNecklaceCount_eq`, `reversalFixedNecklaceCount_eq`,
  `necklaceCount_four_three`, `braceletCount_four_three`, `reversalFixedNecklaceCount_four_three`,
  `card_fixedBy_table_four_three`, `sum_card_fixedBy_r_four_three`,
  `sum_card_fixedBy_sr_four_three`, `necklaceReverse_mk_example_four_three`,
  `not_palindrome_of_mk_eq_example_four_three`.
* Remark 16 parity counterpart (`\label{rem:scope}`, lines 453–460) —
  `odd_necklaceCount_of_mod_four_eq_one`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2605_09489

/-! ### Necklace count $N(n, m)$ and cyclic Burnside / Pólya formulas -/

section NecklaceCount

open scoped Necklace

/-- Number of length-`n` necklaces over the `m`-letter alphabet `Fin m`, i.e., the cardinality
of `Necklace (Fin m) n`. -/
noncomputable def necklaceCount (n m : ℕ) : ℕ :=
  Fintype.card (Necklace (Fin m) n)

/-- Defining equation for `necklaceCount`. -/
theorem necklaceCount_def (n m : ℕ) :
    necklaceCount n m = Fintype.card (Necklace (Fin m) n) :=
  rfl

/-- There is `1` necklace of length `0` over `Fin m` for every `m`. -/
@[simp]
theorem necklaceCount_zero (m : ℕ) : necklaceCount 0 m = 1 :=
  card_necklace_zero

/-- There are `m` necklaces of length `1` over `Fin m`. -/
@[simp]
theorem necklaceCount_one (m : ℕ) : necklaceCount 1 m = m := by
  rw [necklaceCount_def, card_necklace_one, Fintype.card_fin]

/-- Multiplicative cyclic Burnside GCD identity for `1 ≤ n`:
`necklaceCount n m * n = ∑ k ∈ Finset.range n, m ^ Nat.gcd k n`. -/
theorem necklaceCount_mul_eq_sum_gcd {n m : ℕ} (hn : 1 ≤ n) :
    necklaceCount n m * n = ∑ k ∈ Finset.range n, m ^ Nat.gcd k n := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hburn :=
    MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
      (G := Multiplicative (ZMod n)) (X := Fin n → Fin m)
  have horb :
      Fintype.card (MulAction.orbitRel.Quotient (Multiplicative (ZMod n)) (Fin n → Fin m)) =
        necklaceCount n m :=
    Fintype.card_congr (Necklace.equivOrbitQuotient (Fin m) n).symm
  have hgrp : Fintype.card (Multiplicative (ZMod n)) = n := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card n]
  rw [horb, hgrp] at hburn
  rw [← hburn, ← Multiplicative.toAdd.sum_comp]
  refine Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr (ZMod.val_lt x))
    (fun (x₁ : ZMod n) _ (x₂ : ZMod n) _ h ↦ ZMod.val_injective n h) ?_ ?_
  · intro k hk
    exact ⟨(k : ZMod n), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩
  · intro x _
    have hcard := card_fixedByWordRotate (α := Fin m) (n := n) x.val
    rw [Fintype.card_fin, Nat.gcd_comm] at hcard
    exact hcard

/-- Cyclic Burnside GCD formula for `necklaceCount n m` over `ℕ` when `1 ≤ n`. -/
theorem necklaceCount_eq_sum_gcd_div {n m : ℕ} (hn : 1 ≤ n) :
    necklaceCount n m = (∑ k ∈ Finset.range n, m ^ Nat.gcd k n) / n := by
  rw [← necklaceCount_mul_eq_sum_gcd hn, Nat.mul_div_cancel _ hn]

/-- Cyclic Burnside GCD formula for `necklaceCount n m` over `ℚ` when `1 ≤ n`. -/
theorem necklaceCount_eq_sum_gcd_rat {n m : ℕ} (hn : 1 ≤ n) :
    (necklaceCount n m : ℚ) =
      (1 / (n : ℚ)) * ∑ k ∈ Finset.range n, (m : ℚ) ^ Nat.gcd k n := by
  have h := congrArg (Nat.cast (R := ℚ)) (necklaceCount_mul_eq_sum_gcd (m := m) hn)
  push_cast at h
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [one_div, ← h, mul_comm, mul_assoc, mul_inv_cancel₀ hn0, mul_one]

/-- Multiplicative Moreau divisor-totient formula for `1 ≤ n`:
`necklaceCount n m * n = ∑ d ∈ n.divisors, Nat.totient d * m ^ (n / d)`. -/
theorem necklaceCount_mul_eq_sum_totient {n m : ℕ} (hn : 1 ≤ n) :
    necklaceCount n m * n = ∑ d ∈ n.divisors, Nat.totient d * m ^ (n / d) := by
  have h := card_necklace_mul_eq (α := Fin m) (n := n) hn
  rw [Fintype.card_fin] at h
  rw [necklaceCount_def, h]
  refine Finset.sum_bij (fun d _ ↦ n / d) ?_ ?_ ?_ ?_
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), by omega⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have h₁ := Nat.div_div_self (Nat.dvd_of_mem_divisors hd₁) (by omega : n ≠ 0)
    have h₂ := Nat.div_div_self (Nat.dvd_of_mem_divisors hd₂) (by omega : n ≠ 0)
    rw [← h₁, ← h₂, heq]
  · intro d hd
    refine ⟨n / d,
      Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), by omega⟩, ?_⟩
    exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (by omega : n ≠ 0)
  · intro d hd
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (by omega : n ≠ 0)]

/-- Divisor-totient formula for `necklaceCount n m` over `ℕ` when `1 ≤ n`. -/
theorem necklaceCount_eq_sum_totient_div {n m : ℕ} (hn : 1 ≤ n) :
    necklaceCount n m = (∑ d ∈ n.divisors, Nat.totient d * m ^ (n / d)) / n := by
  rw [← necklaceCount_mul_eq_sum_totient hn, Nat.mul_div_cancel _ hn]

/-- Divisor-totient formula for `necklaceCount n m` over `ℚ` when `1 ≤ n`. -/
theorem necklaceCount_eq_sum_totient_rat {n m : ℕ} (hn : 1 ≤ n) :
    (necklaceCount n m : ℚ) =
      (1 / (n : ℚ)) * ∑ d ∈ n.divisors, (Nat.totient d : ℚ) * (m : ℚ) ^ (n / d) := by
  have h := congrArg (Nat.cast (R := ℚ)) (necklaceCount_mul_eq_sum_totient (m := m) hn)
  push_cast at h
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [one_div, ← h, mul_comm, mul_assoc, mul_inv_cancel₀ hn0, mul_one]

end NecklaceCount

/-! ### Word reversal, dihedral group action $D_n$, and bracelet orbits -/

section DihedralAction

/-- Reversal of a length-`n` word `x : Fin n → α`, sending coordinate `i` to `x i.rev`. -/
def reverseWord {α : Type*} {n : ℕ} (x : Fin n → α) : Fin n → α :=
  fun i ↦ x i.rev

/-- Defining equation for `reverseWord`. -/
theorem reverseWord_def {α : Type*} {n : ℕ} (x : Fin n → α) :
    reverseWord x = fun i ↦ x i.rev :=
  rfl

/-- Coordinate evaluation of `reverseWord`. -/
@[simp, grind =]
theorem reverseWord_apply {α : Type*} {n : ℕ} (x : Fin n → α) (i : Fin n) :
    reverseWord x i = x i.rev :=
  rfl

/-- Reversing a word twice returns the original word. -/
@[simp]
theorem reverseWord_reverseWord {α : Type*} {n : ℕ} (x : Fin n → α) :
    reverseWord (reverseWord x) = x := by
  ext i
  simp

/-- Word reversal is an involution on `Fin n → α`. -/
theorem reverseWord_involutive (α : Type*) (n : ℕ) :
    Function.Involutive (reverseWord (α := α) (n := n)) :=
  reverseWord_reverseWord

private lemma zmod_natCast_mod {n : ℕ} (a : ℕ) : ((a % n : ℕ) : ZMod n) = (a : ZMod n) := by
  conv_rhs => rw [← Nat.mod_add_div a n]
  simp

private lemma fin_eq_of_zmod_eq {n : ℕ} {i j : Fin n}
    (h : (i.1 : ZMod n) = (j.1 : ZMod n)) : i = j := by
  ext
  simpa only [ZMod.val_natCast_of_lt i.2, ZMod.val_natCast_of_lt j.2] using congrArg ZMod.val h

private lemma fin_rev_val_zmod {n : ℕ} [NeZero n] (i : Fin n) :
    (i.rev.1 : ZMod n) = -1 - (i.1 : ZMod n) := by
  have hn : 1 ≤ n := NeZero.pos n
  have hsum : i.rev.1 + i.1 + 1 = n := by
    rw [Fin.val_rev]
    omega
  have hcast := congrArg (Nat.cast (R := ZMod n)) hsum
  push_cast at hcast
  rw [ZMod.natCast_self] at hcast
  calc
    (i.rev.1 : ZMod n) = ((i.rev.1 : ZMod n) + (i.1 : ZMod n) + 1) - 1 - (i.1 : ZMod n) := by
      ring
    _ = 0 - 1 - (i.1 : ZMod n) := by rw [hcast]
    _ = -1 - (i.1 : ZMod n) := by ring

/-- Group action of `DihedralGroup n` (`n ≠ 0`) on length-`n` words `Fin n → α`, where
`DihedralGroup.r k` acts by the `k`-step left cyclic shift `i ↦ x ((i + k) mod n)` and
`DihedralGroup.sr k` acts by `reverseWord (DihedralGroup.r k • x)`. Declared as a scoped instance
under `Papers.«arxiv-2605.09489»` so it never collides globally. -/
@[instance_reducible]
def dihedralWordMulAction (α : Type*) (n : ℕ) [NeZero n] :
    MulAction (DihedralGroup n) (Fin n → α) where
  smul
    | DihedralGroup.r k, x => fun i ↦ x ⟨(i.1 + k.val) % n, Nat.mod_lt _ (NeZero.pos n)⟩
    | DihedralGroup.sr k, x =>
        reverseWord (fun i ↦ x ⟨(i.1 + k.val) % n, Nat.mod_lt _ (NeZero.pos n)⟩)
  one_smul x := by
    ext i
    change x ⟨(i.1 + (0 : ZMod n).val) % n, _⟩ = x i
    congr 1
    ext
    simp [Nat.mod_eq_of_lt i.2]
  mul_smul g₁ g₂ x := by
    rcases g₁ with k₁ | k₁ <;> rcases g₂ with k₂ | k₂ <;> ext i <;>
      dsimp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, HSMul.hSMul, SMul.smul, reverseWord_apply] <;>
      congr 1 <;> apply fin_eq_of_zmod_eq <;>
      simp only [zmod_natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, fin_rev_val_zmod] <;>
      ring

scoped[Papers.arxiv_2605_09489] attribute [instance] dihedralWordMulAction

/-- Coordinate evaluation of a rotation `DihedralGroup.r k` acting on `x : Fin n → α`. -/
@[simp, grind =]
theorem dihedralWordMulAction_r_apply {α : Type*} {n : ℕ} [NeZero n]
    (k : ZMod n) (x : Fin n → α) (i : Fin n) :
    (DihedralGroup.r k • x) i = x ⟨(i.1 + k.val) % n, Nat.mod_lt _ (NeZero.pos n)⟩ :=
  rfl

/-- Every reflection `DihedralGroup.sr k` acts as word reversal composed with `DihedralGroup.r k`.
-/
theorem dihedralWordMulAction_sr_eq_reverseWord {α : Type*} {n : ℕ} [NeZero n]
    (k : ZMod n) (x : Fin n → α) :
    DihedralGroup.sr k • x = reverseWord (DihedralGroup.r k • x) :=
  rfl

/-- Coordinate evaluation of a reflection `DihedralGroup.sr k` acting on `x : Fin n → α`:
`(DihedralGroup.sr k • x) i = x ((n - 1 + k - i) mod n)`. -/
@[simp, grind =]
theorem dihedralWordMulAction_sr_apply {α : Type*} {n : ℕ} [NeZero n]
    (k : ZMod n) (x : Fin n → α) (i : Fin n) :
    (DihedralGroup.sr k • x) i =
      x ⟨(n - 1 + k.val - i.1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
  rw [dihedralWordMulAction_sr_eq_reverseWord, reverseWord_apply, dihedralWordMulAction_r_apply]
  congr 1
  apply fin_eq_of_zmod_eq
  have hn : 1 ≤ n := NeZero.pos n
  have hsum : (n - 1 + k.val - i.1) + i.1 + 1 = n + k.val := by omega
  have hcast := congrArg (Nat.cast (R := ZMod n)) hsum
  push_cast at hcast
  rw [ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val] at hcast
  simp only [zmod_natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, fin_rev_val_zmod]
  calc
    -1 - (i.1 : ZMod n) + k =
        -1 - (i.1 : ZMod n) + (((n - 1 + k.val - i.1 : ℕ) : ZMod n) + (i.1 : ZMod n) + 1) := by
      rw [hcast]
    _ = ((n - 1 + k.val - i.1 : ℕ) : ZMod n) := by ring

/-- The type of `n`-bead **bracelets** over `α` (`n ≠ 0`), defined as the orbit quotient of
`Fin n → α` under `DihedralGroup n`. -/
def Bracelet (α : Type*) (n : ℕ) [NeZero n] : Type _ :=
  MulAction.orbitRel.Quotient (DihedralGroup n) (Fin n → α)

/-- Defining equation for `Bracelet`. -/
theorem bracelet_def (α : Type*) (n : ℕ) [NeZero n] :
    Bracelet α n = MulAction.orbitRel.Quotient (DihedralGroup n) (Fin n → α) :=
  rfl

/-- Finite-type instance on `Bracelet α n` over a finite alphabet `α`. -/
noncomputable instance Bracelet.instFintype {α : Type*} [Fintype α] (n : ℕ) [NeZero n] :
    Fintype (Bracelet α n) := by
  classical
  exact Quotient.fintype (MulAction.orbitRel (DihedralGroup n) (Fin n → α))

/-- Number of length-`n` bracelets over `Fin m` (`|D_n\text{-orbits}|` for `0 < n`, and `1` at
`n = 0`, matching `necklaceCount 0 m = 1` without requiring a `[NeZero n]` binder). -/
noncomputable def braceletCount (n m : ℕ) : ℕ :=
  if hn : 0 < n then
    let _ : NeZero n := ⟨hn.ne'⟩
    Fintype.card (Bracelet (Fin m) n)
  else
    1

/-- Defining equation for `braceletCount`. -/
theorem braceletCount_def (n m : ℕ) :
    braceletCount n m =
      if hn : 0 < n then
        let _ : NeZero n := ⟨hn.ne'⟩
        Fintype.card (Bracelet (Fin m) n)
      else
        1 :=
  rfl

/-- For `n ≠ 0`, `braceletCount n m` equals `Fintype.card (Bracelet (Fin m) n)`. -/
theorem braceletCount_eq_card {n : ℕ} [NeZero n] (m : ℕ) :
    braceletCount n m = Fintype.card (Bracelet (Fin m) n) := by
  rw [braceletCount_def]
  split_ifs with hn
  · have hne : (⟨hn.ne'⟩ : NeZero n) = ‹NeZero n› := Subsingleton.elim _ _
    subst hne
    exact Fintype.card_congr (Equiv.refl _)
  · exact absurd (NeZero.pos n) hn

/-- There is `1` bracelet of length `0` over `Fin m`. -/
@[simp]
theorem braceletCount_zero (m : ℕ) : braceletCount 0 m = 1 :=
  rfl

/-- There are `m` bracelets of length `1` over `Fin m`. -/
@[simp]
theorem braceletCount_one (m : ℕ) : braceletCount 1 m = m := by
  rw [braceletCount_eq_card]
  have heq : Bracelet (Fin m) 1 ≃ Fin m :=
    { toFun := Quotient.lift (fun x : Fin 1 → Fin m ↦ x 0) fun u v h ↦ by
        change (MulAction.orbitRel (DihedralGroup 1) (Fin 1 → Fin m)).r u v at h
        rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h
        obtain ⟨g, rfl⟩ := h
        rcases g with k | k
        · rw [dihedralWordMulAction_r_apply]
          exact congrArg v (Subsingleton.elim _ 0)
        · rw [dihedralWordMulAction_sr_apply]
          exact congrArg v (Subsingleton.elim _ 0)
      invFun := fun a ↦ ⟦fun _ ↦ a⟧
      left_inv := Quotient.ind fun x ↦
        congrArg Quotient.mk'' (funext fun i ↦ congrArg x (Subsingleton.elim 0 i))
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_fin]

end DihedralAction

/-! ### Reflection index involution $\psi_k$, fixed-point counts, and dihedral Burnside parity -/

section ReflectionFixedPoints

/-- The reflection coordinate map `ψ_k : Fin n → Fin n` (`n ≠ 0`) sending `i` to
`(n - 1 + k - i) mod n`. -/
def reflectionIndexMap {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) : Fin n :=
  ⟨(n - 1 + k - i.1) % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- Defining equation for `reflectionIndexMap`. -/
theorem reflectionIndexMap_def {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    reflectionIndexMap k i = ⟨(n - 1 + k - i.1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ :=
  rfl

/-- Underlying natural-number value of `reflectionIndexMap k i`. -/
@[simp, grind =]
theorem reflectionIndexMap_val {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    (reflectionIndexMap k i).1 = (n - 1 + k - i.1) % n :=
  rfl

private lemma reflectionIndexMap_zmod {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    ((reflectionIndexMap k i).1 : ZMod n) = (k : ZMod n) - 1 - (i.1 : ZMod n) := by
  have hn : 1 ≤ n := NeZero.pos n
  have hsum : (n - 1 + k - i.1) + i.1 + 1 = n + k := by omega
  have hcast := congrArg (Nat.cast (R := ZMod n)) hsum
  push_cast at hcast
  rw [ZMod.natCast_self, zero_add] at hcast
  rw [reflectionIndexMap_val, zmod_natCast_mod, ← hcast]
  ring

/-- Applying `reflectionIndexMap k` twice returns the original index. -/
@[simp]
theorem reflectionIndexMap_involutive {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    reflectionIndexMap k (reflectionIndexMap k i) = i := by
  apply fin_eq_of_zmod_eq
  rw [reflectionIndexMap_zmod, reflectionIndexMap_zmod]
  ring

/-- `reflectionIndexMap k` is an involution on `Fin n`. -/
theorem reflectionIndexMap_involutive_fn {n : ℕ} [NeZero n] (k : ℕ) :
    Function.Involutive (reflectionIndexMap (n := n) k) :=
  reflectionIndexMap_involutive k

/-- For any `k : ℕ`, `DihedralGroup.sr (k : ZMod n)` acts on coordinates via
`reflectionIndexMap k`. -/
theorem dihedralWordMulAction_sr_natCast_apply {α : Type*} {n : ℕ} [NeZero n]
    (k : ℕ) (x : Fin n → α) (i : Fin n) :
    (DihedralGroup.sr (k : ZMod n) • x) i = x (reflectionIndexMap k i) := by
  rw [dihedralWordMulAction_sr_apply]
  congr 1
  apply fin_eq_of_zmod_eq
  have hn : 1 ≤ n := NeZero.pos n
  have hsum : (n - 1 + (k : ZMod n).val - i.1) + i.1 + 1 = n + (k : ZMod n).val := by omega
  have hcast := congrArg (Nat.cast (R := ZMod n)) hsum
  push_cast at hcast
  rw [ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val] at hcast
  rw [zmod_natCast_mod, reflectionIndexMap_zmod]
  calc
    ((n - 1 + (k : ZMod n).val - i.1 : ℕ) : ZMod n) =
        (((n - 1 + (k : ZMod n).val - i.1 : ℕ) : ZMod n) + (i.1 : ZMod n) + 1) - 1 -
          (i.1 : ZMod n) := by ring
    _ = (k : ZMod n) - 1 - (i.1 : ZMod n) := by rw [hcast]

/-- A word `x : Fin n → α` is fixed by `DihedralGroup.sr (k : ZMod n)` if and only if `x` is
constant on every orbit `{i, reflectionIndexMap k i}` of `reflectionIndexMap k`. -/
theorem mem_fixedBy_sr_natCast_iff {α : Type*} {n : ℕ} [NeZero n] (k : ℕ) (x : Fin n → α) :
    x ∈ MulAction.fixedBy (Fin n → α) (DihedralGroup.sr (k : ZMod n)) ↔
      ∀ i : Fin n, x (reflectionIndexMap k i) = x i := by
  rw [MulAction.mem_fixedBy, funext_iff]
  exact forall_congr' fun i ↦ by rw [dihedralWordMulAction_sr_natCast_apply]

/-- When `n` is even and `k` is even, `reflectionIndexMap k` has `0` fixed indices in `Fin n`. -/
theorem card_fixed_reflectionIndexMap_of_even {n k : ℕ} [NeZero n] (heven_n : Even n)
    (heven_k : Even k) :
    (Finset.univ.filter (fun i : Fin n ↦ reflectionIndexMap k i = i)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ heq
  have hval : (n - 1 + k - i.1) % n = i.1 := congrArg Fin.val heq
  set q := (n - 1 + k - i.1) / n
  have hdiv : n * q + (n - 1 + k - i.1) % n = n - 1 + k - i.1 :=
    Nat.div_add_mod (n - 1 + k - i.1) n
  obtain ⟨h, hh⟩ := heven_n
  obtain ⟨r, hr⟩ := heven_k
  have hi : i.1 < n := i.2
  have hnq : n * q = h * q + h * q := by rw [congrArg (· * q) hh, add_mul]
  omega

private lemma reflectionIndexMap_mod {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    reflectionIndexMap (k % n) i = reflectionIndexMap k i := by
  apply fin_eq_of_zmod_eq
  rw [reflectionIndexMap_zmod, reflectionIndexMap_zmod, zmod_natCast_mod]

private lemma card_fixed_reflectionIndexMap_of_odd_lt {n k : ℕ} [NeZero n] (heven_n : Even n)
    (hk : k < n) (hodd_k : Odd k) :
    (Finset.univ.filter (fun i : Fin n ↦ reflectionIndexMap k i = i)).card = 2 := by
  have hn : 1 ≤ n := NeZero.pos n
  obtain ⟨h, hh⟩ := heven_n
  obtain ⟨r, hr⟩ := hodd_k
  have hh_pos : 1 ≤ h := by omega
  have hr_lt : r < h := by omega
  let i₁ : Fin n := ⟨r, by omega⟩
  let i₂ : Fin n := ⟨r + h, by omega⟩
  have hne : i₁ ≠ i₂ := by
    intro heq
    have := congrArg Fin.val heq
    dsimp only [i₁, i₂] at this
    omega
  suffices Finset.univ.filter (fun i : Fin n ↦ reflectionIndexMap k i = i) = {i₁, i₂} by
    rw [this, Finset.card_pair hne]
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff, reflectionIndexMap_val, i₁, i₂]
  constructor
  · intro hval
    have hi : i.1 < n := i.2
    have hdiv := Nat.div_add_mod (n - 1 + k - i.1) n
    have hlt2 : n - 1 + k - i.1 < 2 * n := by omega
    have hq_le : (n - 1 + k - i.1) / n ≤ 1 := by
      have hlt_div : (n - 1 + k - i.1) / n < 2 :=
        (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
      omega
    rcases Nat.eq_zero_or_pos ((n - 1 + k - i.1) / n) with hq0 | hq1
    · rw [hq0, Nat.mul_zero, zero_add] at hdiv
      omega
    · have hq_eq : (n - 1 + k - i.1) / n = 1 := by omega
      rw [hq_eq, Nat.mul_one] at hdiv
      omega
  · rintro (h1 | h2)
    · have heq1 : n - 1 + k - i.1 = 1 * n + r := by omega
      rw [heq1, h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    · have heq2 : n - 1 + k - i.1 = r + h := by omega
      rw [heq2, h2, Nat.mod_eq_of_lt (by omega)]

/-- When `n` is even (`n ≠ 0`) and `k` is odd, `reflectionIndexMap k` has `2` fixed indices in
`Fin n` (namely `(k % n) / 2` and `(k % n) / 2 + n / 2`). -/
theorem card_fixed_reflectionIndexMap_of_odd {n k : ℕ} [NeZero n] (heven_n : Even n)
    (hodd_k : Odd k) :
    (Finset.univ.filter (fun i : Fin n ↦ reflectionIndexMap k i = i)).card = 2 := by
  have hmod_odd : Odd (k % n) := by
    have hdiv := Nat.div_add_mod k n
    obtain ⟨h, hh⟩ := heven_n
    obtain ⟨r, hr⟩ := hodd_k
    have hnq : n * (k / n) = 2 * (h * (k / n)) := by rw [hh]; ring
    exact Nat.odd_iff.mpr (by omega)
  have hcongr :
      Finset.univ.filter (fun i : Fin n ↦ reflectionIndexMap k i = i) =
        Finset.univ.filter (fun i : Fin n ↦ reflectionIndexMap (k % n) i = i) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter, reflectionIndexMap_mod]
  rw [hcongr]
  exact card_fixed_reflectionIndexMap_of_odd_lt heven_n (Nat.mod_lt k (NeZero.pos n)) hmod_odd

private lemma two_mul_card_le_filter_involution {n : ℕ} {ψ : Fin n → Fin n}
    (hψ : Function.Involutive ψ) :
    2 * (Finset.univ.filter (fun i : Fin n ↦ i ≤ ψ i)).card =
      n + (Finset.univ.filter (fun i : Fin n ↦ ψ i = i)).card := by
  set Fix := Finset.univ.filter (fun i : Fin n ↦ ψ i = i)
  set Lt := Finset.univ.filter (fun i : Fin n ↦ i < ψ i)
  set Gt := Finset.univ.filter (fun i : Fin n ↦ ψ i < i)
  set Rep := Finset.univ.filter (fun i : Fin n ↦ i ≤ ψ i)
  have hRep : Rep = Fix ∪ Lt := by
    ext i
    simp only [Rep, Fix, Lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun h ↦ (eq_or_lt_of_le h).imp Eq.symm id,
      fun h ↦ h.elim (fun e ↦ e.symm.le) le_of_lt⟩
  have hdisj_FL : Disjoint Fix Lt := by
    refine Finset.disjoint_left.mpr fun i h1 h2 ↦ ?_
    simp only [Fix, Lt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact (ne_of_lt h2) h1.symm
  have hLG_card : Lt.card = Gt.card := by
    refine Finset.card_bij (fun i _ ↦ ψ i) ?_ ?_ ?_
    · intro i hi
      simp only [Lt, Gt, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rwa [hψ i]
    · intro i₁ _ i₂ _ heq
      exact hψ.injective heq
    · intro j hj
      simp only [Gt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨ψ j, ?_, hψ j⟩
      simp only [Lt, Finset.mem_filter, Finset.mem_univ, true_and, hψ j]
      exact hj
  have hdisj_LG : Disjoint Lt Gt := by
    refine Finset.disjoint_left.mpr fun i h1 h2 ↦ ?_
    simp only [Lt, Gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have huniv : Fix ∪ (Lt ∪ Gt) = Finset.univ := by
    ext i
    simp only [Fix, Lt, Gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases lt_trichotomy i (ψ i) with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
  have hdisj_F_LG : Disjoint Fix (Lt ∪ Gt) := by
    refine Finset.disjoint_left.mpr fun i h1 h2 ↦ ?_
    simp only [Fix, Lt, Gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      at h1 h2
    rcases h2 with h2 | h2
    · exact (ne_of_lt h2) h1.symm
    · exact (ne_of_lt h2) h1
  have hn_eq : n = Fix.card + (Lt.card + Gt.card) := by
    calc
      n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
      _ = (Fix ∪ (Lt ∪ Gt)).card := by rw [huniv]
      _ = Fix.card + (Lt.card + Gt.card) := by
        rw [Finset.card_union_of_disjoint hdisj_F_LG, Finset.card_union_of_disjoint hdisj_LG]
  have hRep_card : Rep.card = Fix.card + Lt.card := by
    rw [hRep, Finset.card_union_of_disjoint hdisj_FL]
  omega

private def fixedByInvolutionEquiv (α : Type*) {n : ℕ} {ψ : Fin n → Fin n}
    (hψ : Function.Involutive ψ) :
    {x : Fin n → α // ∀ i : Fin n, x (ψ i) = x i} ≃
      ({i : Fin n // i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ ψ i)} → α) where
  toFun x j := x.1 j.1
  invFun y :=
    ⟨fun i ↦
        y ⟨min i (ψ i), by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases min_cases i (ψ i) with ⟨h, hle⟩ | ⟨h, hle⟩
          · rw [h]
            exact hle
          · rw [h, hψ i]
            exact hle.le⟩,
      fun i ↦ by
        dsimp only
        congr 1
        ext
        simp [hψ i, min_comm]⟩
  left_inv x := by
    ext i
    dsimp only
    rcases min_choice i (ψ i) with h | h
    · rw [h]
    · rw [h, x.2 i]
  right_inv y := by
    ext ⟨j, hj⟩
    dsimp only
    congr 1
    ext
    exact min_eq_left (Finset.mem_filter.mp hj).2

private lemma card_fixedBy_sr_eq_pow {n m k : ℕ} [NeZero n] :
    Fintype.card (MulAction.fixedBy (Fin n → Fin m) (DihedralGroup.sr (k : ZMod n))) =
      m ^ ((n + (Finset.univ.filter (fun i : Fin n ↦ reflectionIndexMap k i = i)).card) / 2) := by
  have heq₁ :
      MulAction.fixedBy (Fin n → Fin m) (DihedralGroup.sr (k : ZMod n)) ≃
        {x : Fin n → Fin m // ∀ i : Fin n, x (reflectionIndexMap k i) = x i} :=
    Equiv.subtypeEquivRight fun x ↦ mem_fixedBy_sr_natCast_iff k x
  have heq₂ := fixedByInvolutionEquiv (Fin m) (reflectionIndexMap_involutive_fn (n := n) k)
  rw [Fintype.card_congr (heq₁.trans heq₂), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe]
  congr 1
  have hcard := two_mul_card_le_filter_involution (reflectionIndexMap_involutive_fn (n := n) k)
  omega

/-- For even `n ≠ 0` and odd `k`, the reflection `DihedralGroup.sr (k : ZMod n)` fixes
`m ^ (n / 2 + 1)` words in `Fin n → Fin m`. -/
theorem card_fixedBy_sr_of_odd {n m k : ℕ} [NeZero n] (heven_n : Even n) (hodd_k : Odd k) :
    Fintype.card (MulAction.fixedBy (Fin n → Fin m) (DihedralGroup.sr (k : ZMod n))) =
      m ^ (n / 2 + 1) := by
  rw [card_fixedBy_sr_eq_pow, card_fixed_reflectionIndexMap_of_odd heven_n hodd_k]
  obtain ⟨h, hh⟩ := heven_n
  congr 1
  omega

/-- For even `n ≠ 0` and even `k`, the reflection `DihedralGroup.sr (k : ZMod n)` fixes
`m ^ (n / 2)` words in `Fin n → Fin m`. -/
theorem card_fixedBy_sr_of_even {n m k : ℕ} [NeZero n] (heven_n : Even n) (heven_k : Even k) :
    Fintype.card (MulAction.fixedBy (Fin n → Fin m) (DihedralGroup.sr (k : ZMod n))) =
      m ^ (n / 2) := by
  rw [card_fixedBy_sr_eq_pow, card_fixed_reflectionIndexMap_of_even heven_n heven_k, add_zero]

private lemma cyclicShiftPerm_pow_val {n : ℕ} [NeZero n] (s : ℕ) (x : Fin n) :
    (((TauCeti.cyclicShiftPerm n) ^ s) x).1 = (x.1 + s) % n := by
  induction s with
  | zero => simp [Nat.mod_eq_of_lt x.2]
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

private lemma dihedralRot_neg_eq_wordRotate {α : Type*} {n : ℕ} [NeZero n]
    (k : ZMod n) (x : Fin n → α) :
    DihedralGroup.r (-k) • x = wordRotate n k.val x := by
  ext i
  rw [dihedralWordMulAction_r_apply, wordRotate_apply]
  congr 1
  apply fin_eq_of_zmod_eq
  set j := ((TauCeti.cyclicShiftPerm n) ^ k.val).symm i
  have hj : ((TauCeti.cyclicShiftPerm n) ^ k.val) j = i := Equiv.apply_symm_apply _ i
  have hj_val : i.1 = (j.1 + k.val) % n := by
    rw [← hj, cyclicShiftPerm_pow_val]
  have hcast := congrArg (Nat.cast (R := ZMod n)) hj_val
  rw [zmod_natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val] at hcast
  rw [zmod_natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, hcast]
  ring

/-- For `n ≠ 0` and any `k : ZMod n`, the rotation `DihedralGroup.r k` fixes `m ^ Nat.gcd k.val n`
words in `Fin n → Fin m`. -/
theorem card_fixedBy_r_zmod {n m : ℕ} [NeZero n] (k : ZMod n) :
    Fintype.card (MulAction.fixedBy (Fin n → Fin m) (DihedralGroup.r k)) =
      m ^ Nat.gcd k.val n := by
  have heq :
      MulAction.fixedBy (Fin n → Fin m) (DihedralGroup.r k) ≃
        {v : Fin n → Fin m // wordRotate n k.val v = v} :=
    Equiv.subtypeEquivRight fun x ↦ by
      rw [MulAction.mem_fixedBy, eq_comm, ← inv_smul_eq_iff, DihedralGroup.inv_r,
        dihedralRot_neg_eq_wordRotate]
  rw [Fintype.card_congr heq, card_fixedByWordRotate (n := n) k.val, Fintype.card_fin,
    Nat.gcd_comm]

/-- For `n ≠ 0` and any `k : ℕ`, `DihedralGroup.r (k : ZMod n)` fixes `m ^ Nat.gcd k n` words in
`Fin n → Fin m`. -/
theorem card_fixedBy_r {n m : ℕ} [NeZero n] (k : ℕ) :
    Fintype.card (MulAction.fixedBy (Fin n → Fin m) (DihedralGroup.r (k : ZMod n))) =
      m ^ Nat.gcd k n := by
  rw [card_fixedBy_r_zmod, ZMod.val_natCast, ← Nat.gcd_rec n k, Nat.gcd_comm]

private lemma sum_range_two_mul_even_ite {h : ℕ} (A B : ℕ) :
    (∑ k ∈ Finset.range (2 * h), if Even k then A else B) = h * (A + B) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hev : Even (2 * h) := ⟨h, by ring⟩
    have hnev : ¬Even (2 * h + 1) := by rw [Nat.even_iff]; omega
    simp only [hev, ↓reduceIte, hnev]
    ring

/-- Sum of reflection fixed-point counts over `0 ≤ k < n` for even `n ≠ 0`:
`∑ k ∈ Finset.range n, |Fix(sr k)| = (n / 2) * (m + 1) * m ^ (n / 2)`. -/
theorem sum_card_fixedBy_sr {n m : ℕ} [NeZero n] (heven : Even n) :
    (∑ k ∈ Finset.range n,
        Fintype.card (MulAction.fixedBy (Fin n → Fin m) (DihedralGroup.sr (k : ZMod n)))) =
      (n / 2) * (m + 1) * m ^ (n / 2) := by
  have hcongr :
      (∑ k ∈ Finset.range n,
          Fintype.card (MulAction.fixedBy (Fin n → Fin m) (DihedralGroup.sr (k : ZMod n)))) =
        ∑ k ∈ Finset.range n, if Even k then m ^ (n / 2) else m ^ (n / 2 + 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hevk
    · exact card_fixedBy_sr_of_even heven hevk
    · exact card_fixedBy_sr_of_odd heven (Nat.not_even_iff_odd.mp hevk)
  rw [hcongr]
  obtain ⟨h, hh⟩ := heven
  have hdiv : n / 2 = h := by omega
  have h2 : n = 2 * h := by omega
  rw [hdiv, h2, sum_range_two_mul_even_ite, pow_succ]
  ring

/-- Sum of rotation fixed-point counts over `0 ≤ k < n` for `n ≠ 0`:
`∑ k ∈ Finset.range n, |Fix(r k)| = n * necklaceCount n m`. -/
theorem sum_card_fixedBy_r {n m : ℕ} [NeZero n] :
    (∑ k ∈ Finset.range n,
        Fintype.card (MulAction.fixedBy (Fin n → Fin m) (DihedralGroup.r (k : ZMod n)))) =
      n * necklaceCount n m := by
  have hcongr :
      (∑ k ∈ Finset.range n,
          Fintype.card (MulAction.fixedBy (Fin n → Fin m) (DihedralGroup.r (k : ZMod n)))) =
        ∑ k ∈ Finset.range n, m ^ Nat.gcd k n := by
    refine Finset.sum_congr rfl fun k _ ↦ card_fixedBy_r k
  rw [hcongr, ← necklaceCount_mul_eq_sum_gcd (NeZero.pos n), mul_comm]

private lemma sum_zmod_eq_sum_range {n : ℕ} [NeZero n] (F : ZMod n → ℕ) :
    (∑ z : ZMod n, F z) = ∑ k ∈ Finset.range n, F (k : ZMod n) := by
  symm
  refine Finset.sum_bij (fun k _ ↦ (k : ZMod n)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    (fun _ _ ↦ rfl)
  · intro k₁ hk₁ k₂ hk₂ heq
    have h₁ := ZMod.val_natCast_of_lt (Finset.mem_range.mp hk₁)
    have h₂ := ZMod.val_natCast_of_lt (Finset.mem_range.mp hk₂)
    rw [← h₁, ← h₂, heq]
  · intro z _
    exact ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩

/-- Fourfold dihedral Burnside bracelet formula for positive even `n`:
`4 * braceletCount n m = 2 * necklaceCount n m + (m + 1) * m ^ (n / 2)`. -/
theorem four_mul_braceletCount_eq {n m : ℕ} (hn : 1 ≤ n) (heven : Even n) :
    4 * braceletCount n m = 2 * necklaceCount n m + (m + 1) * m ^ (n / 2) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hburn :=
    MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
      (G := DihedralGroup n) (X := Fin n → Fin m)
  have horb :
      Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup n) (Fin n → Fin m)) =
        braceletCount n m := by
    rw [braceletCount_eq_card]
    exact Fintype.card_congr (Equiv.refl _)
  rw [horb, DihedralGroup.card] at hburn
  have hsplit :
      (∑ g : DihedralGroup n, Fintype.card (MulAction.fixedBy (Fin n → Fin m) g)) =
        (∑ k ∈ Finset.range n,
            Fintype.card (MulAction.fixedBy (Fin n → Fin m) (DihedralGroup.r (k : ZMod n)))) +
          (∑ k ∈ Finset.range n,
            Fintype.card (MulAction.fixedBy (Fin n → Fin m) (DihedralGroup.sr (k : ZMod n)))) := by
    rw [← DihedralGroup.equivSum.symm.sum_comp, Fintype.sum_sum_type]
    congr 1
    · rw [← sum_zmod_eq_sum_range (fun z ↦
        Fintype.card (MulAction.fixedBy (Fin n → Fin m) (DihedralGroup.r z)))]
      exact Finset.sum_congr rfl fun z _ ↦ Fintype.card_congr (Equiv.refl _)
    · rw [← sum_zmod_eq_sum_range (fun z ↦
        Fintype.card (MulAction.fixedBy (Fin n → Fin m) (DihedralGroup.sr z)))]
      exact Finset.sum_congr rfl fun z _ ↦ Fintype.card_congr (Equiv.refl _)
  rw [hsplit, sum_card_fixedBy_r, sum_card_fixedBy_sr heven] at hburn
  obtain ⟨h, hh⟩ := heven
  have hh_pos : 0 < h := by omega
  have hdiv : n / 2 = h := by omega
  rw [hdiv, hh] at hburn ⊢
  have hlin : h * (4 * braceletCount (h + h) m) =
      h * (2 * necklaceCount (h + h) m + (m + 1) * m ^ h) := by
    linarith
  exact Nat.eq_of_mul_eq_mul_left hh_pos hlin

/-- Rational dihedral Burnside bracelet formula for positive even `n`:
`braceletCount n m = necklaceCount n m / 2 + ((m + 1) / 4) * m ^ (n / 2)` in `ℚ`. -/
theorem braceletCount_eq_rat {n m : ℕ} (hn : 1 ≤ n) (heven : Even n) :
    (braceletCount n m : ℚ) =
      (necklaceCount n m : ℚ) / 2 + ((m + 1 : ℚ) / 4) * (m : ℚ) ^ (n / 2) := by
  have h := congrArg (Nat.cast (R := ℚ)) (four_mul_braceletCount_eq (m := m) hn heven)
  push_cast at h
  linarith

/-- Exact natural-number bracelet formula when `m % 4 = 3` and `n` is positive and even. -/
theorem braceletCount_eq_of_mod_four_eq_three {m n : ℕ} (hm : m % 4 = 3) (hn : 1 ≤ n)
    (heven : Even n) :
    braceletCount n m = necklaceCount n m / 2 + ((m + 1) / 4) * m ^ (n / 2) := by
  have h4 := four_mul_braceletCount_eq (m := m) hn heven
  have hm4 : m + 1 = 4 * ((m + 1) / 4) := by omega
  rw [hm4, mul_assoc] at h4
  omega

/-- **Necklace parity for $m \equiv 3 \pmod{4}$ and even $n$**: if `m % 4 = 3`, `1 ≤ n`, and `n`
is even, then `necklaceCount n m` is even. -/
theorem even_necklaceCount_of_mod_four_eq_three {m n : ℕ} (hm : m % 4 = 3) (hn : 1 ≤ n)
    (heven : Even n) :
    Even (necklaceCount n m) := by
  have h4 := four_mul_braceletCount_eq (m := m) hn heven
  have hm4 : m + 1 = 4 * ((m + 1) / 4) := by omega
  rw [hm4, mul_assoc] at h4
  exact Nat.even_iff.mpr (by omega)

/-- **Complementary necklace parity for $m \equiv 1 \pmod{4}$ and even $n$**: if `m % 4 = 1`,
`1 ≤ n`, and `n` is even, then `necklaceCount n m` is odd. -/
theorem odd_necklaceCount_of_mod_four_eq_one {m n : ℕ} (hm : m % 4 = 1) (hn : 1 ≤ n)
    (heven : Even n) :
    Odd (necklaceCount n m) := by
  have h4 := four_mul_braceletCount_eq (m := m) hn heven
  have hodd_m : Odd m := Nat.odd_iff.mpr (by omega)
  obtain ⟨t, ht⟩ := hodd_m.pow (n := n / 2)
  have hm4 : m + 1 = 4 * (m / 4) + 2 := by omega
  have hprod : (m + 1) * m ^ (n / 2) = 4 * ((m / 4) * (2 * t + 1) + t) + 2 := by
    rw [hm4, ht]
    ring
  rw [hprod] at h4
  exact Nat.odd_iff.mpr (by omega)

end ReflectionFixedPoints

/-! ### Reversal on necklaces, index-2 bracelet formula, and $(m = 3, n = 4)$ worked example -/

section ReversalFixedNecklaces

/-- Reversing a `k`-step rotated word equals rotating the reversed word by `n - k % n` steps. -/
theorem reverseWord_wordRotate {α : Type*} (n k : ℕ) (u : Fin n → α) :
    reverseWord (wordRotate n k u) = wordRotate n (n - k % n) (reverseWord u) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · have : NeZero n := ⟨hn.ne'⟩
    have symm_zmod : ∀ (s : ℕ) (j : Fin n),
        ((((TauCeti.cyclicShiftPerm n) ^ s).symm j : Fin n).1 : ZMod n) =
          (j.1 : ZMod n) - (s : ZMod n) := fun s j ↦ by
      set idx := ((TauCeti.cyclicShiftPerm n) ^ s).symm j
      have hidx : ((TauCeti.cyclicShiftPerm n) ^ s) idx = j := Equiv.apply_symm_apply _ j
      have hval : j.1 = (idx.1 + s) % n := by
        rw [← hidx, cyclicShiftPerm_pow_val]
      have hcast := congrArg (Nat.cast (R := ZMod n)) hval
      rw [zmod_natCast_mod, Nat.cast_add] at hcast
      rw [hcast]
      ring
    ext i
    rw [reverseWord_apply, wordRotate_apply, wordRotate_apply, reverseWord_apply]
    congr 1
    apply fin_eq_of_zmod_eq
    have hsub_cast : ((n - k % n : ℕ) : ZMod n) = -(k : ZMod n) := by
      have hle : k % n ≤ n := le_of_lt (Nat.mod_lt k hn)
      have hadd : (n - k % n) + k % n = n := Nat.sub_add_cancel hle
      have hcast := congrArg (Nat.cast (R := ZMod n)) hadd
      rw [Nat.cast_add, zmod_natCast_mod, ZMod.natCast_self] at hcast
      calc
        ((n - k % n : ℕ) : ZMod n) =
            (((n - k % n : ℕ) : ZMod n) + (k : ZMod n)) - (k : ZMod n) := by ring
        _ = 0 - (k : ZMod n) := by rw [hcast]
        _ = -(k : ZMod n) := by ring
    rw [symm_zmod, fin_rev_val_zmod, fin_rev_val_zmod, symm_zmod, hsub_cast]
    ring

/-- Word reversal descended to `Necklace α n`. -/
def necklaceReverse {α : Type*} {n : ℕ} : Necklace α n → Necklace α n :=
  @Quotient.map _ _ (necklaceSetoid α n) (necklaceSetoid α n) reverseWord fun u v ⟨k, hk⟩ ↦
    ⟨n - k % n, by rw [← hk, reverseWord_wordRotate]⟩

/-- Defining equation for `necklaceReverse`. -/
theorem necklaceReverse_def {α : Type*} {n : ℕ} :
    (necklaceReverse (α := α) (n := n)) =
      @Quotient.map _ _ (necklaceSetoid α n) (necklaceSetoid α n) reverseWord fun u v ⟨k, hk⟩ ↦
        ⟨n - k % n, by rw [← hk, reverseWord_wordRotate]⟩ :=
  rfl

/-- Applying `necklaceReverse` to `Necklace.mk u` yields `Necklace.mk (reverseWord u)`. -/
@[simp, grind =]
theorem necklaceReverse_mk {α : Type*} {n : ℕ} (u : Fin n → α) :
    necklaceReverse (Necklace.mk u) = Necklace.mk (reverseWord u) :=
  rfl

/-- Applying `necklaceReverse` twice returns the original necklace. -/
@[simp]
theorem necklaceReverse_necklaceReverse {α : Type*} {n : ℕ} (c : Necklace α n) :
    necklaceReverse (necklaceReverse c) = c := by
  obtain ⟨u, rfl⟩ := Quotient.exists_rep c
  change necklaceReverse (necklaceReverse (Necklace.mk u)) = Necklace.mk u
  simp

/-- `necklaceReverse` is an involution on `Necklace α n`. -/
theorem necklaceReverse_involutive (α : Type*) (n : ℕ) :
    Function.Involutive (necklaceReverse (α := α) (n := n)) :=
  necklaceReverse_necklaceReverse

/-- Number of length-`n` necklaces over `Fin m` that are fixed by `necklaceReverse`
(`#Rfix`). -/
noncomputable def reversalFixedNecklaceCount (n m : ℕ) : ℕ :=
  (Finset.univ.filter (fun c : Necklace (Fin m) n ↦ necklaceReverse c = c)).card

/-- Defining equation for `reversalFixedNecklaceCount`. -/
theorem reversalFixedNecklaceCount_def (n m : ℕ) :
    reversalFixedNecklaceCount n m =
      (Finset.univ.filter (fun c : Necklace (Fin m) n ↦ necklaceReverse c = c)).card :=
  rfl

@[instance_reducible]
private def necklaceReversalZModTwoAction (α : Type*) (n : ℕ) :
    MulAction (Multiplicative (ZMod 2)) (Necklace α n) where
  smul g c := if g.toAdd = 0 then c else necklaceReverse c
  one_smul c := by
    change (if (0 : ZMod 2) = 0 then c else necklaceReverse c) = c
    simp
  mul_smul g₁ g₂ c := by
    change (if g₁.toAdd + g₂.toAdd = 0 then c else necklaceReverse c) =
      if g₁.toAdd = 0 then (if g₂.toAdd = 0 then c else necklaceReverse c)
      else necklaceReverse (if g₂.toAdd = 0 then c else necklaceReverse c)
    have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hcases g₁.toAdd with h₁ | h₁ <;> rcases hcases g₂.toAdd with h₂ | h₂
    · simp [h₁, h₂]
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [h₁, h₂, h10]
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [h₁, h₂, h10]
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp [h₁, h₂, h10, h11]

private lemma bracelet_orbitRel_iff_necklace {α : Type*} {n : ℕ} [NeZero n] (x y : Fin n → α) :
    (MulAction.orbitRel (DihedralGroup n) (Fin n → α)).r x y ↔
      Necklace.mk x = Necklace.mk y ∨ necklaceReverse (Necklace.mk x) = Necklace.mk y := by
  have hrot_iff : ∀ u v : Fin n → α,
      (∃ k : ZMod n, DihedralGroup.r k • v = u) ↔ Necklace.mk u = Necklace.mk v := fun u v ↦ by
    constructor
    · rintro ⟨k, hk⟩
      have hneg : DihedralGroup.r (-(-k)) • v = u := by simpa only [neg_neg] using hk
      rw [dihedralRot_neg_eq_wordRotate] at hneg
      exact (Necklace.mk_eq_mk_iff.mpr ⟨(-k).val, hneg⟩).symm
    · intro huv
      obtain ⟨s, hs⟩ := Necklace.mk_eq_mk_iff.mp huv.symm
      refine ⟨-(s : ZMod n), ?_⟩
      have hneg : DihedralGroup.r (-((s : ZMod n))) • v = wordRotate n (s : ZMod n).val v :=
        dihedralRot_neg_eq_wordRotate (s : ZMod n) v
      rw [hneg, ZMod.val_natCast, wordRotate_mod, hs]
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨k | k, hk⟩
    · exact Or.inl ((hrot_iff x y).mp ⟨k, hk⟩)
    · right
      rw [dihedralWordMulAction_sr_eq_reverseWord] at hk
      have hr : DihedralGroup.r k • y = reverseWord x := by
        rw [← hk, reverseWord_reverseWord]
      rw [necklaceReverse_mk]
      exact (hrot_iff (reverseWord x) y).mp ⟨k, hr⟩
  · rintro (h | h)
    · obtain ⟨k, hk⟩ := (hrot_iff x y).mpr h
      exact ⟨DihedralGroup.r k, hk⟩
    · rw [necklaceReverse_mk] at h
      obtain ⟨k, hk⟩ := (hrot_iff (reverseWord x) y).mpr h
      refine ⟨DihedralGroup.sr k, ?_⟩
      rw [dihedralWordMulAction_sr_eq_reverseWord, hk, reverseWord_reverseWord]

/-- Index-2 bracelet identity for `1 ≤ n`:
`2 * braceletCount n m = necklaceCount n m + reversalFixedNecklaceCount n m`. -/
theorem two_mul_braceletCount_eq {n m : ℕ} (hn : 1 ≤ n) :
    2 * braceletCount n m = necklaceCount n m + reversalFixedNecklaceCount n m := by
  classical
  have : NeZero n := ⟨by omega⟩
  let _ : MulAction (Multiplicative (ZMod 2)) (Necklace (Fin m) n) :=
    necklaceReversalZModTwoAction (Fin m) n
  have hburn :=
    MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
      (G := Multiplicative (ZMod 2)) (X := Necklace (Fin m) n)
  have hgrp : Fintype.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card 2]
  have horb_equiv :
      Bracelet (Fin m) n ≃
        MulAction.orbitRel.Quotient (Multiplicative (ZMod 2)) (Necklace (Fin m) n) :=
    { toFun := Quotient.lift (fun x ↦ ⟦Necklace.mk x⟧) fun x y hxy ↦ by
        apply Quotient.sound
        change (MulAction.orbitRel (Multiplicative (ZMod 2)) (Necklace (Fin m) n)).r _ _
        rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
        rcases (bracelet_orbitRel_iff_necklace x y).mp hxy with h | h
        · refine ⟨Multiplicative.ofAdd 0, ?_⟩
          change (if (0 : ZMod 2) = 0 then Necklace.mk y else necklaceReverse (Necklace.mk y)) =
            Necklace.mk x
          simp [h]
        · refine ⟨Multiplicative.ofAdd 1, ?_⟩
          change (if (1 : ZMod 2) = 0 then Necklace.mk y else necklaceReverse (Necklace.mk y)) =
            Necklace.mk x
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          simp [h10, ← h]
      invFun := Quotient.lift
        (Quotient.lift (fun x : Fin n → Fin m ↦ (⟦x⟧ : Bracelet (Fin m) n)) fun x y hxy ↦
          Quotient.sound ((bracelet_orbitRel_iff_necklace x y).mpr (Or.inl
            (Necklace.mk_eq_mk_iff.mpr hxy))))
        fun c₁ c₂ hc ↦ by
          obtain ⟨x, rfl⟩ := Quotient.exists_rep c₁
          obtain ⟨y, rfl⟩ := Quotient.exists_rep c₂
          change (MulAction.orbitRel (Multiplicative (ZMod 2)) (Necklace (Fin m) n)).r
            (Necklace.mk x) (Necklace.mk y) at hc
          rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hc
          obtain ⟨g, hg⟩ := hc
          change (if g.toAdd = 0 then Necklace.mk y else necklaceReverse (Necklace.mk y)) =
            Necklace.mk x at hg
          change (⟦x⟧ : Bracelet (Fin m) n) = ⟦y⟧
          apply Quotient.sound
          change (MulAction.orbitRel (DihedralGroup n) (Fin n → Fin m)).r x y
          rw [bracelet_orbitRel_iff_necklace]
          split_ifs at hg with hg0
          · exact Or.inl hg.symm
          · right
            rw [← hg, necklaceReverse_necklaceReverse]
      left_inv := Quotient.ind fun _ ↦ rfl
      right_inv := Quotient.ind (Quotient.ind fun _ ↦ rfl) }
  have horb :
      Fintype.card (MulAction.orbitRel.Quotient (Multiplicative (ZMod 2)) (Necklace (Fin m) n)) =
        braceletCount n m := by
    rw [braceletCount_eq_card]
    exact Fintype.card_congr horb_equiv.symm
  rw [horb, hgrp, mul_comm] at hburn
  rw [← hburn, ← Multiplicative.ofAdd.sum_comp,
    sum_zmod_eq_sum_range (fun z : ZMod 2 ↦
      Fintype.card (MulAction.fixedBy (Necklace (Fin m) n) (Multiplicative.ofAdd z))),
    Finset.sum_range_succ, Finset.sum_range_one]
  congr 1
  · have heq₀ :
        MulAction.fixedBy (Necklace (Fin m) n) (Multiplicative.ofAdd ((0 : ℕ) : ZMod 2)) ≃
          Necklace (Fin m) n :=
      { toFun := Subtype.val
        invFun := fun c ↦ ⟨c, by
          change (if ((0 : ℕ) : ZMod 2) = 0 then c else necklaceReverse c) = c
          simp⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr heq₀, necklaceCount_def]
  · rw [reversalFixedNecklaceCount_def, ← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun c ↦ ?_)
    rw [MulAction.mem_fixedBy, Finset.mem_filter]
    change (if ((1 : ℕ) : ZMod 2) = 0 then c else necklaceReverse c) = c ↔
      c ∈ Finset.univ ∧ necklaceReverse c = c
    simp

/-- For positive even `n` and arbitrary `m`, twice the number of reversal-fixed necklaces equals
`(m + 1) * m ^ (n / 2)`. -/
theorem two_mul_reversalFixedNecklaceCount_eq {n m : ℕ} (hn : 1 ≤ n) (heven : Even n) :
    2 * reversalFixedNecklaceCount n m = (m + 1) * m ^ (n / 2) := by
  have h4 := four_mul_braceletCount_eq (m := m) hn heven
  have h2 := two_mul_braceletCount_eq (m := m) hn
  omega

/-- Closed form for the number of reversal-fixed necklaces `#Rfix` when `m` is odd and `n` is
positive and even: `reversalFixedNecklaceCount n m = ((m + 1) / 2) * m ^ (n / 2)`. -/
theorem reversalFixedNecklaceCount_eq {m n : ℕ} (hm : Odd m) (hn : 1 ≤ n) (heven : Even n) :
    reversalFixedNecklaceCount n m = ((m + 1) / 2) * m ^ (n / 2) := by
  have h2 := two_mul_reversalFixedNecklaceCount_eq (m := m) hn heven
  obtain ⟨r, rfl⟩ := hm
  have hm2 : 2 * r + 1 + 1 = 2 * ((2 * r + 1 + 1) / 2) := by omega
  rw [hm2, mul_assoc] at h2
  omega

/-! ### Worked evaluations and non-palindromic reversal-fixed witness at $(m, n) = (3, 4)$ -/

/-- At `(m, n) = (3, 4)`, there are `24` necklaces (`N(4, 3) = 24`). -/
theorem necklaceCount_four_three : necklaceCount 4 3 = 24 := by
  rw [necklaceCount_eq_sum_gcd_div (by decide)]
  decide

/-- At `(m, n) = (3, 4)`, there are `18` reversal-fixed necklaces (`#Rfix = 18`). -/
theorem reversalFixedNecklaceCount_four_three : reversalFixedNecklaceCount 4 3 = 18 := by
  rw [reversalFixedNecklaceCount_eq (by decide) (by decide) (by decide)]
  decide

/-- At `(m, n) = (3, 4)`, there are `21` bracelets (`|D_4\text{-orbits}| = 21`). -/
theorem braceletCount_four_three : braceletCount 4 3 = 21 := by
  have h := two_mul_braceletCount_eq (n := 4) (m := 3) (by decide)
  rw [necklaceCount_four_three, reversalFixedNecklaceCount_four_three] at h
  omega

/-- Individual rotation and reflection fixed-point counts for `(m, n) = (3, 4)` (`81, 3, 9, 3`
for rotations `k = 0, 1, 2, 3` and `9, 27, 9, 27` for reflections `k = 0, 1, 2, 3`). -/
theorem card_fixedBy_table_four_three :
    Fintype.card (MulAction.fixedBy (Fin 4 → Fin 3) (DihedralGroup.r (0 : ZMod 4))) = 81 ∧
      Fintype.card (MulAction.fixedBy (Fin 4 → Fin 3) (DihedralGroup.r (1 : ZMod 4))) = 3 ∧
      Fintype.card (MulAction.fixedBy (Fin 4 → Fin 3) (DihedralGroup.r (2 : ZMod 4))) = 9 ∧
      Fintype.card (MulAction.fixedBy (Fin 4 → Fin 3) (DihedralGroup.r (3 : ZMod 4))) = 3 ∧
      Fintype.card (MulAction.fixedBy (Fin 4 → Fin 3) (DihedralGroup.sr (0 : ZMod 4))) = 9 ∧
      Fintype.card (MulAction.fixedBy (Fin 4 → Fin 3) (DihedralGroup.sr (1 : ZMod 4))) = 27 ∧
      Fintype.card (MulAction.fixedBy (Fin 4 → Fin 3) (DihedralGroup.sr (2 : ZMod 4))) = 9 ∧
      Fintype.card (MulAction.fixedBy (Fin 4 → Fin 3) (DihedralGroup.sr (3 : ZMod 4))) = 27 := by
  decide

/-- At `(m, n) = (3, 4)`, the four rotation fixed-point counts sum to `96` (`81 + 3 + 9 + 3`). -/
theorem sum_card_fixedBy_r_four_three :
    (∑ k ∈ Finset.range 4,
        Fintype.card (MulAction.fixedBy (Fin 4 → Fin 3) (DihedralGroup.r (k : ZMod 4)))) = 96 := by
  rw [sum_card_fixedBy_r, necklaceCount_four_three]

/-- At `(m, n) = (3, 4)`, the four reflection fixed-point counts sum to `72` (`9 + 27 + 9 + 27`).
-/
theorem sum_card_fixedBy_sr_four_three :
    (∑ k ∈ Finset.range 4,
        Fintype.card (MulAction.fixedBy (Fin 4 → Fin 3) (DihedralGroup.sr (k : ZMod 4)))) =
      72 := by
  rw [sum_card_fixedBy_sr (by decide)]
  decide

/-- The ternary necklace `Necklace.mk ![0, 1, 0, 2]` of length `4` is fixed setwise by word
reversal (`R(0102) = 2010`, a cyclic rotation of `0102`). -/
theorem necklaceReverse_mk_example_four_three :
    necklaceReverse (Necklace.mk (![0, 1, 0, 2] : Fin 4 → Fin 3)) =
      Necklace.mk ![0, 1, 0, 2] := by
  decide

/-- No representative word in the reversal-fixed ternary necklace `Necklace.mk ![0, 1, 0, 2]`
(`{0102, 1020, 0201, 2010}`) is a palindrome. -/
theorem not_palindrome_of_mk_eq_example_four_three :
    ∀ u : Fin 4 → Fin 3, Necklace.mk u = Necklace.mk ![0, 1, 0, 2] → reverseWord u ≠ u := by
  decide

end ReversalFixedNecklaces

end Papers.arxiv_2605_09489
