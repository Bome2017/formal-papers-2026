module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Nir Petruschka,
   "Towards Lower Bounds for Geometric Spanners in High Dimension", arXiv:2608.08706,
   https://arxiv.org/abs/2608.08706. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08706.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_08706.TreeShortcutting

/-!
# Near-Linear `3`-Hop Spanner for the Hamming Cube (`arXiv:2608.08706`, Appendix A / Theorem A.1)

This module proves **Theorem A.1** (`main.tex:656-690`)
unconditionally under standard Lean axioms:

* Binary Hamming codes of block length `L = 2^ℓ - 1` (`ℓ ≥ 2`), defined via bitwise-XOR syndromes,
  with exact unique radius-`1` decoding, minimum distance `≥ 3`, and cardinality `2^L / (L + 1)`.
* Block-code partitioning of `{0, 1}^d` at every scale `3 ≤ ℓ ≤ ⌊log₂ d⌋` (handling arbitrary
  remainders `d = k_L L + q`, `0 ≤ q < L`), with exact center-count and degree bounds.
* **Theorem A.1** (`three_hop_hypercube_spanner` for all `d ≥ 1`, and
  `three_hop_hypercube_spanner_log` for all `d ≥ 2`):
  The `d`-dimensional Hamming cube `({0, 1}^d, ‖·‖₁)` admits a `3`-hop `128`-spanner with at most
  `6 * 2^d * log d` edges (for `d ≥ 2`) and at most `4 * 2^d * (log d + 1)` edges (for all `d ≥ 1`).
-/

public section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2608_08706

/-! ### 1. Binary Hamming Codes via Bitwise-XOR Syndromes -/

section HammingCode

/-- Flip coordinate `j` of a binary vector `x : Fin n → Bool`. -/
private def flipBit {n : ℕ} (x : Fin n → Bool) (j : Fin n) : Fin n → Bool :=
  Function.update x j (!x j)

private lemma flipBit_self {n : ℕ} (x : Fin n → Bool) (j : Fin n) :
    flipBit (flipBit x j) j = x := by
  funext i
  by_cases hij : i = j
  · subst hij; simp [flipBit]
  · simp [flipBit, hij]

private lemma hammingDist_flipBit {n : ℕ} (x : Fin n → Bool) (j : Fin n) :
    hammingDist x (flipBit x j) = 1 := by
  rw [hammingDist]
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ x i ≠ flipBit x j i) = {j} := by
    ext i
    rw [Finset.mem_filter, Finset.mem_singleton]
    by_cases hij : i = j
    · subst hij; simp [flipBit]
    · simp [flipBit, hij]
  rw [hfilt, Finset.card_singleton]

private lemma eq_flipBit_of_hammingDist_one {n : ℕ} {x y : Fin n → Bool}
    (h : hammingDist x y = 1) : ∃ j : Fin n, y = flipBit x j := by
  rw [hammingDist, Finset.card_eq_one] at h
  obtain ⟨j, hj⟩ := h
  refine ⟨j, funext fun i ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    have hmem : i ∈ Finset.univ.filter (fun k : Fin n ↦ x k ≠ y k) := by rw [hj]; simp
    have hne : x i ≠ y i := (Finset.mem_filter.mp hmem).2
    simp only [flipBit, Function.update_self]
    cases hx : x i <;> cases hy : y i <;> simp_all
  · have hnot : i ∉ Finset.univ.filter (fun k : Fin n ↦ x k ≠ y k) := by rw [hj]; simp [hij]
    have hEq : x i = y i := by simpa using hnot
    simp [flipBit, hij, hEq]

private lemma eq_flipBit_two_of_hammingDist_two {n : ℕ} {x y : Fin n → Bool}
    (h : hammingDist x y = 2) :
    ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ y = flipBit (flipBit x j₁) j₂ := by
  rw [hammingDist, Finset.card_eq_two] at h
  obtain ⟨j₁, j₂, hne, hset⟩ := h
  refine ⟨j₁, j₂, hne, funext fun i ↦ ?_⟩
  by_cases hi2 : i = j₂
  · subst hi2
    have hmem : i ∈ Finset.univ.filter (fun k : Fin n ↦ x k ≠ y k) := by rw [hset]; simp
    have hne_xy : x i ≠ y i := (Finset.mem_filter.mp hmem).2
    simp only [flipBit, Function.update_self, Function.update_of_ne hne.symm]
    cases hx : x i <;> cases hy : y i <;> simp_all
  · by_cases hi1 : i = j₁
    · subst hi1
      have hmem : i ∈ Finset.univ.filter (fun k : Fin n ↦ x k ≠ y k) := by rw [hset]; simp
      have hne_xy : x i ≠ y i := (Finset.mem_filter.mp hmem).2
      simp only [flipBit, Function.update_of_ne hi2, Function.update_self]
      cases hx : x i <;> cases hy : y i <;> simp_all
    · have hnot : i ∉ Finset.univ.filter (fun k : Fin n ↦ x k ≠ y k) := by
        rw [hset]; simp [hi1, hi2]
      have hEq : x i = y i := by simpa using hnot
      simp [flipBit, hi1, hi2, hEq]

/-- Bitwise-XOR syndrome of `x : Fin (2 ^ ℓ - 1) → Bool` (`∑_{x_i = 1} (i + 1)` in `GF(2)^ℓ`). -/
private def hammingSyndrome (ℓ : ℕ) (x : Fin (2 ^ ℓ - 1) → Bool) : ℕ :=
  have : Std.Commutative (fun a b : ℕ ↦ a ^^^ b) := ⟨Nat.xor_comm⟩
  have : Std.Associative (fun a b : ℕ ↦ a ^^^ b) := ⟨Nat.xor_assoc⟩
  (Finset.univ : Finset (Fin (2 ^ ℓ - 1))).fold (· ^^^ ·) 0 fun i ↦ if x i then i.val + 1 else 0

private lemma hammingSyndrome_lt (ℓ : ℕ) (x : Fin (2 ^ ℓ - 1) → Bool) :
    hammingSyndrome ℓ x < 2 ^ ℓ := by
  have : Std.Commutative (fun a b : ℕ ↦ a ^^^ b) := ⟨Nat.xor_comm⟩
  have : Std.Associative (fun a b : ℕ ↦ a ^^^ b) := ⟨Nat.xor_assoc⟩
  dsimp only [hammingSyndrome]
  have hrec : ∀ S : Finset (Fin (2 ^ ℓ - 1)),
      S.fold (· ^^^ ·) 0 (fun i ↦ if x i then i.val + 1 else 0) < 2 ^ ℓ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.fold_empty]
      exact Nat.two_pow_pos ℓ
    | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      refine Nat.xor_lt_two_pow ?_ ih
      split_ifs
      · have := a.isLt; omega
      · exact Nat.two_pow_pos ℓ
  exact hrec Finset.univ

private lemma hammingSyndrome_flipBit (ℓ : ℕ) (x : Fin (2 ^ ℓ - 1) → Bool)
    (j : Fin (2 ^ ℓ - 1)) :
    hammingSyndrome ℓ (flipBit x j) = hammingSyndrome ℓ x ^^^ (j.val + 1) := by
  have : Std.Commutative (fun a b : ℕ ↦ a ^^^ b) := ⟨Nat.xor_comm⟩
  have : Std.Associative (fun a b : ℕ ↦ a ^^^ b) := ⟨Nat.xor_assoc⟩
  dsimp only [hammingSyndrome]
  have huniv : (Finset.univ : Finset (Fin (2 ^ ℓ - 1))) = insert j (Finset.univ.erase j) :=
    (Finset.insert_erase (Finset.mem_univ j)).symm
  have hnot : j ∉ Finset.univ.erase j := Finset.notMem_erase j _
  rw [huniv, Finset.fold_insert hnot, Finset.fold_insert hnot]
  have hrest : (Finset.univ.erase j).fold (· ^^^ ·) 0
        (fun i ↦ if flipBit x j i then i.val + 1 else 0) =
      (Finset.univ.erase j).fold (· ^^^ ·) 0 (fun i ↦ if x i then i.val + 1 else 0) := by
    refine Finset.fold_congr fun i hi ↦ ?_
    simp [flipBit, Finset.ne_of_mem_erase hi]
  rw [hrest]
  set r := (Finset.univ.erase j).fold (· ^^^ ·) 0 (fun i ↦ if x i then i.val + 1 else 0)
  simp only [flipBit, Function.update_self]
  cases hx : x j
  · simp [Nat.xor_comm]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_xor]
    rw [Nat.xor_comm (j.val + 1) r, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- Syndrome decoder mapping any `x ∈ {0, 1}^{2^ℓ - 1}` to its unique Hamming codeword within
distance `≤ 1`. -/
private def hammingDecode (ℓ : ℕ) (x : Fin (2 ^ ℓ - 1) → Bool) : Fin (2 ^ ℓ - 1) → Bool :=
  if h : hammingSyndrome ℓ x = 0 then x
  else flipBit x ⟨hammingSyndrome ℓ x - 1, by
    have := hammingSyndrome_lt ℓ x; omega⟩

private lemma hammingSyndrome_decode (ℓ : ℕ) (x : Fin (2 ^ ℓ - 1) → Bool) :
    hammingSyndrome ℓ (hammingDecode ℓ x) = 0 := by
  dsimp only [hammingDecode]
  split_ifs with h
  · exact h
  · rw [hammingSyndrome_flipBit]
    have h1 : hammingSyndrome ℓ x - 1 + 1 = hammingSyndrome ℓ x := by omega
    rw [h1, Nat.xor_self]

private lemma hammingDist_decode_le_one (ℓ : ℕ) (x : Fin (2 ^ ℓ - 1) → Bool) :
    hammingDist x (hammingDecode ℓ x) ≤ 1 := by
  dsimp only [hammingDecode]
  split_ifs
  · simp [hammingDist_self]
  · rw [hammingDist_flipBit]

/-- Minimum distance `≥ 3` of the binary Hamming code `H_L = {c | hammingSyndrome ℓ c = 0}`. -/
private lemma hammingCode_minDist (ℓ : ℕ) {c₁ c₂ : Fin (2 ^ ℓ - 1) → Bool}
    (hc₁ : hammingSyndrome ℓ c₁ = 0) (hc₂ : hammingSyndrome ℓ c₂ = 0) (hne : c₁ ≠ c₂) :
    3 ≤ hammingDist c₁ c₂ := by
  by_contra hlt
  have hd : hammingDist c₁ c₂ = 0 ∨ hammingDist c₁ c₂ = 1 ∨ hammingDist c₁ c₂ = 2 := by omega
  rcases hd with h0 | h1 | h2
  · exact hne (hammingDist_eq_zero.mp h0)
  · obtain ⟨j, rfl⟩ := eq_flipBit_of_hammingDist_one h1
    rw [hammingSyndrome_flipBit, hc₁, Nat.zero_xor] at hc₂
    omega
  · obtain ⟨j₁, j₂, hjne, rfl⟩ := eq_flipBit_two_of_hammingDist_two h2
    rw [hammingSyndrome_flipBit, hammingSyndrome_flipBit, hc₁, Nat.zero_xor] at hc₂
    have hEq : j₁.val + 1 = j₂.val + 1 := by
      have h := congrArg (· ^^^ (j₂.val + 1)) hc₂
      simpa [Nat.xor_assoc, Nat.xor_self] using h
    exact hjne (Fin.ext (by omega))

/-- Decoding is `3`-Lipschitz in Hamming distance: `hammingDist (decode u) (decode v) ≤ 3 d(u, v)`.
-/
private lemma hammingDist_decode_le_three_mul (ℓ : ℕ) (u v : Fin (2 ^ ℓ - 1) → Bool) :
    hammingDist (hammingDecode ℓ u) (hammingDecode ℓ v) ≤ 3 * hammingDist u v := by
  by_cases hEq : hammingDecode ℓ u = hammingDecode ℓ v
  · rw [hEq, hammingDist_self]; omega
  · have h3 := hammingCode_minDist ℓ (hammingSyndrome_decode ℓ u) (hammingSyndrome_decode ℓ v) hEq
    have htri1 := hammingDist_triangle (hammingDecode ℓ u) u (hammingDecode ℓ v)
    have htri2 := hammingDist_triangle u v (hammingDecode ℓ v)
    have hdu : hammingDist (hammingDecode ℓ u) u ≤ 1 := by
      rw [hammingDist_comm]; exact hammingDist_decode_le_one ℓ u
    have hdv : hammingDist v (hammingDecode ℓ v) ≤ 1 := hammingDist_decode_le_one ℓ v
    omega

/-- Exact size identity for the binary Hamming code: `|H_L| * (L + 1) = 2 ^ L` where `L = 2^ℓ - 1`.
-/
private lemma hammingCode_card_mul (ℓ : ℕ) :
    Fintype.card {c : Fin (2 ^ ℓ - 1) → Bool // hammingSyndrome ℓ c = 0} * (2 ^ ℓ) =
      2 ^ (2 ^ ℓ - 1) := by
  let H := {c : Fin (2 ^ ℓ - 1) → Bool // hammingSyndrome ℓ c = 0}
  let e : H × Option (Fin (2 ^ ℓ - 1)) ≃ (Fin (2 ^ ℓ - 1) → Bool) :=
    { toFun := fun p ↦ match p.2 with
        | none => p.1.val
        | some j => flipBit p.1.val j
      invFun := fun x ↦
        if h : hammingSyndrome ℓ x = 0 then (⟨x, h⟩, none)
        else (⟨hammingDecode ℓ x, hammingSyndrome_decode ℓ x⟩,
          some ⟨hammingSyndrome ℓ x - 1, by have := hammingSyndrome_lt ℓ x; omega⟩)
      left_inv := fun ⟨⟨c, hc⟩, o⟩ ↦ by
        cases o with
        | none => simp [hc]
        | some j =>
          have hsyn : hammingSyndrome ℓ (flipBit c j) = j.val + 1 := by
            rw [hammingSyndrome_flipBit, hc, Nat.zero_xor]
          have hne0 : hammingSyndrome ℓ (flipBit c j) ≠ 0 := by omega
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false hne0)]
          have hidx : (⟨hammingSyndrome ℓ (flipBit c j) - 1, by
              have := hammingSyndrome_lt ℓ (flipBit c j); omega⟩ : Fin (2 ^ ℓ - 1)) = j := by
            apply Fin.ext; dsimp only; omega
          have hdec : hammingDecode ℓ (flipBit c j) = c := by
            dsimp only [hammingDecode]
            rw [dite_eq_right_of_eq_false (eq_false hne0), hidx, flipBit_self]
          exact Prod.ext (Subtype.ext hdec) (congrArg some hidx)
      right_inv := fun x ↦ by
        dsimp only
        split_ifs with h
        · rfl
        · dsimp only [hammingDecode]
          rw [dite_eq_right_of_eq_false (eq_false h), flipBit_self] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_pi] at hcard
  have hL1 : 2 ^ ℓ - 1 + 1 = 2 ^ ℓ := Nat.sub_add_cancel (Nat.one_le_two_pow)
  rw [hL1] at hcard
  simpa [Fintype.card_bool] using hcard

end HammingCode

/-! ### 2. Block-Code Partition, Center Count, and Stars-and-Bars Degree Bound -/

section BlockPartition

/-- Partition `Fin d → Bool` into `k = d / L` blocks of length `L` and a `q = d % L` suffix. -/
private def splitBlocks (d L : ℕ) (hL : 0 < L) :
    (Fin d → Bool) ≃ ((Fin (d / L) → Fin L → Bool) × (Fin (d % L) → Bool)) where
  toFun x :=
    (fun b j ↦ x ⟨b.val * L + j.val, by
        have h1 : b.val + 1 ≤ d / L := b.isLt
        have h2 : (b.val + 1) * L ≤ (d / L) * L := Nat.mul_le_mul_right L h1
        have h3 : (d / L) * L ≤ d := Nat.div_mul_le_self d L
        have h4 := j.isLt
        nlinarith⟩,
     fun r ↦ x ⟨(d / L) * L + r.val, by
        have hmod := Nat.div_add_mod d L
        have hr := r.isLt
        rw [Nat.mul_comm] at hmod
        omega⟩)
  invFun p i :=
    if hi : i.val < (d / L) * L then
      p.1 ⟨i.val / L, (Nat.div_lt_iff_lt_mul hL).mpr hi⟩ ⟨i.val % L, Nat.mod_lt _ hL⟩
    else
      p.2 ⟨i.val - (d / L) * L, by
        have hmod := Nat.div_add_mod d L
        have := i.isLt
        rw [Nat.mul_comm] at hmod
        omega⟩
  left_inv x := by
    funext i
    dsimp only
    split_ifs with hi
    · congr 1
      apply Fin.ext
      dsimp only
      have hmod := Nat.div_add_mod i.val L
      rw [Nat.mul_comm] at hmod
      exact hmod
    · congr 1
      apply Fin.ext
      dsimp only
      omega
  right_inv p := by
    rcases p with ⟨B, s⟩
    refine Prod.ext (funext fun b ↦ funext fun j ↦ ?_) (funext fun r ↦ ?_)
    · have hlt : b.val * L + j.val < (d / L) * L := by
        have h1 : b.val + 1 ≤ d / L := b.isLt
        have h2 : (b.val + 1) * L ≤ (d / L) * L := Nat.mul_le_mul_right L h1
        have h3 := j.isLt
        nlinarith
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hlt)]
      have hdiv : (b.val * L + j.val) / L = b.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      have hmod : (b.val * L + j.val) % L = j.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      have hb : (⟨(b.val * L + j.val) / L, (Nat.div_lt_iff_lt_mul hL).mpr hlt⟩ : Fin (d / L)) =
          b := Fin.ext hdiv
      have hj : (⟨(b.val * L + j.val) % L, Nat.mod_lt _ hL⟩ : Fin L) = j := Fin.ext hmod
      rw [hb, hj]
    · have hge : ¬ (d / L) * L + r.val < (d / L) * L := by omega
      dsimp only
      rw [dite_eq_right_of_eq_false (eq_false hge)]
      congr 1
      apply Fin.ext
      dsimp only
      omega

private lemma hammingDist_splitBlocks (d L : ℕ) (hL : 0 < L) (x y : Fin d → Bool) :
    hammingDist x y =
      (∑ b : Fin (d / L), hammingDist ((splitBlocks d L hL x).1 b) ((splitBlocks d L hL y).1 b)) +
        hammingDist ((splitBlocks d L hL x).2) ((splitBlocks d L hL y).2) := by
  let eIdx : Fin d ≃ (Fin (d / L) × Fin L) ⊕ Fin (d % L) :=
    { toFun := fun i ↦
        if hi : i.val < (d / L) * L then
          Sum.inl (⟨i.val / L, (Nat.div_lt_iff_lt_mul hL).mpr hi⟩, ⟨i.val % L, Nat.mod_lt _ hL⟩)
        else
          Sum.inr ⟨i.val - (d / L) * L, by
            have hmod := Nat.div_add_mod d L; rw [Nat.mul_comm] at hmod; have := i.isLt; omega⟩
      invFun := fun s ↦ match s with
        | Sum.inl (b, j) => ⟨b.val * L + j.val, by
            have h1 : b.val + 1 ≤ d / L := b.isLt
            have h2 : (b.val + 1) * L ≤ (d / L) * L := Nat.mul_le_mul_right L h1
            have h3 : (d / L) * L ≤ d := Nat.div_mul_le_self d L
            have h4 := j.isLt; nlinarith⟩
        | Sum.inr r => ⟨(d / L) * L + r.val, by
            have hmod := Nat.div_add_mod d L; rw [Nat.mul_comm] at hmod; have := r.isLt; omega⟩
      left_inv := fun i ↦ by
        dsimp only
        split_ifs with hi
        · apply Fin.ext; dsimp only
          have hmod := Nat.div_add_mod i.val L; rw [Nat.mul_comm] at hmod; exact hmod
        · apply Fin.ext; dsimp only; omega
      right_inv := fun s ↦ by
        rcases s with ⟨b, j⟩ | r
        · have hlt : b.val * L + j.val < (d / L) * L := by
            have h1 : b.val + 1 ≤ d / L := b.isLt
            have h2 : (b.val + 1) * L ≤ (d / L) * L := Nat.mul_le_mul_right L h1
            have h3 := j.isLt; nlinarith
          dsimp only
          rw [dite_eq_left_of_eq_true (eq_true hlt)]
          congr 1
          refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
          · dsimp only
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
          · dsimp only
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
        · have hge : ¬ (d / L) * L + r.val < (d / L) * L := by omega
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false hge)]
          congr 1; apply Fin.ext; dsimp only; omega }
  have h1 : hammingDist x y = ∑ i : Fin d, if x i ≠ y i then 1 else 0 := by
    rw [hammingDist, Finset.card_filter]
  rw [h1]
  refine (Fintype.sum_equiv eIdx (fun i ↦ if x i ≠ y i then 1 else 0)
    (fun s ↦ match s with
      | Sum.inl (b, j) =>
          if (splitBlocks d L hL x).1 b j ≠ (splitBlocks d L hL y).1 b j then 1 else 0
      | Sum.inr r =>
          if (splitBlocks d L hL x).2 r ≠ (splitBlocks d L hL y).2 r then 1 else 0) ?_).trans ?_
  · intro i
    dsimp only [eIdx, Equiv.coe_fn_mk]
    by_cases hi : i.val < (d / L) * L
    · rw [dite_eq_left_of_eq_true (eq_true hi)]
      have hmod := Nat.div_add_mod i.val L
      rw [Nat.mul_comm] at hmod
      have heq : (⟨i.val / L * L + i.val % L, by
          have h1 : i.val / L + 1 ≤ d / L := (Nat.div_lt_iff_lt_mul hL).mpr hi
          have h2 : (i.val / L + 1) * L ≤ (d / L) * L := Nat.mul_le_mul_right L h1
          have h3 : (d / L) * L ≤ d := Nat.div_mul_le_self d L
          have h4 := Nat.mod_lt i.val hL; nlinarith⟩ : Fin d) = i := Fin.ext hmod
      simp only [splitBlocks, Equiv.coe_fn_mk, heq]
    · rw [dite_eq_right_of_eq_false (eq_false hi)]
      have heq : (⟨(d / L) * L + (i.val - (d / L) * L), by
          have := i.isLt; omega⟩ : Fin d) = i := Fin.ext (by dsimp only; omega)
      simp only [splitBlocks, Equiv.coe_fn_mk, heq]
  · rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hammingDist, Finset.card_filter]
    · rw [hammingDist, Finset.card_filter]

/-- Block-code center projection `π_L : {0, 1}^d → {0, 1}^d` at level `ℓ ≥ 1` (`L = 2^ℓ - 1`):
decodes each of the `d / L` blocks of length `L` to its Hamming codeword and copies the `d % L`
suffix unchanged (`main.tex:666, 689`). -/
private def projCenter (d ℓ : ℕ) (hℓ : 1 ≤ ℓ) (x : Fin d → Bool) : Fin d → Bool :=
  have hL : 0 < 2 ^ ℓ - 1 := by
    have : 2 ≤ 2 ^ ℓ := Nat.le_self_pow (by omega) 2
    omega
  let p := splitBlocks d (2 ^ ℓ - 1) hL x
  (splitBlocks d (2 ^ ℓ - 1) hL).symm (fun b ↦ hammingDecode ℓ (p.1 b), p.2)

/-- Predicate identifying Hamming-code centers at level `ℓ ≥ 1`. -/
private abbrev isCenter (d ℓ : ℕ) (hℓ : 1 ≤ ℓ) (x : Fin d → Bool) : Prop :=
  have hL : 0 < 2 ^ ℓ - 1 := by
    have : 2 ≤ 2 ^ ℓ := Nat.le_self_pow (by omega) 2
    omega
  ∀ b : Fin (d / (2 ^ ℓ - 1)), hammingSyndrome ℓ ((splitBlocks d (2 ^ ℓ - 1) hL x).1 b) = 0

private lemma isCenter_projCenter (d ℓ : ℕ) (hℓ : 1 ≤ ℓ) (x : Fin d → Bool) :
    isCenter d ℓ hℓ (projCenter d ℓ hℓ x) := by
  intro b
  dsimp only [projCenter]
  rw [Equiv.apply_symm_apply]
  exact hammingSyndrome_decode ℓ _

private lemma hammingDist_projCenter_le (d ℓ : ℕ) (hℓ : 1 ≤ ℓ) (x : Fin d → Bool) :
    hammingDist x (projCenter d ℓ hℓ x) ≤ d / (2 ^ ℓ - 1) := by
  have hL : 0 < 2 ^ ℓ - 1 := by
    have : 2 ≤ 2 ^ ℓ := Nat.le_self_pow (by omega) 2
    omega
  rw [hammingDist_splitBlocks d (2 ^ ℓ - 1) hL]
  dsimp only [projCenter]
  rw [Equiv.apply_symm_apply, hammingDist_self, Nat.add_zero]
  calc
    ∑ b : Fin (d / (2 ^ ℓ - 1)),
        hammingDist ((splitBlocks d (2 ^ ℓ - 1) hL x).1 b)
          (hammingDecode ℓ ((splitBlocks d (2 ^ ℓ - 1) hL x).1 b))
        ≤ ∑ _b : Fin (d / (2 ^ ℓ - 1)), 1 :=
      Finset.sum_le_sum fun b _ ↦ hammingDist_decode_le_one ℓ _
    _ = d / (2 ^ ℓ - 1) := by simp

private lemma hammingDist_projCenter_projCenter_le (d ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (u v : Fin d → Bool) :
    hammingDist (projCenter d ℓ hℓ u) (projCenter d ℓ hℓ v) ≤ 3 * hammingDist u v := by
  have hL : 0 < 2 ^ ℓ - 1 := by
    have : 2 ≤ 2 ^ ℓ := Nat.le_self_pow (by omega) 2
    omega
  rw [hammingDist_splitBlocks d (2 ^ ℓ - 1) hL (projCenter d ℓ hℓ u) (projCenter d ℓ hℓ v),
    hammingDist_splitBlocks d (2 ^ ℓ - 1) hL u v]
  dsimp only [projCenter]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  dsimp only
  have hblocks :
      ∑ b : Fin (d / (2 ^ ℓ - 1)),
          hammingDist (hammingDecode ℓ ((splitBlocks d (2 ^ ℓ - 1) hL u).1 b))
            (hammingDecode ℓ ((splitBlocks d (2 ^ ℓ - 1) hL v).1 b)) ≤
        3 * ∑ b : Fin (d / (2 ^ ℓ - 1)),
          hammingDist ((splitBlocks d (2 ^ ℓ - 1) hL u).1 b)
            ((splitBlocks d (2 ^ ℓ - 1) hL v).1 b) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ ↦ hammingDist_decode_le_three_mul ℓ _ _
  omega

/-- Exact count of Hamming centers at level `ℓ`: `|Centers| * (2^ℓ)^{k_L} = 2^d`. -/
private lemma card_centers_mul (d ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (Finset.univ.filter fun x : Fin d → Bool ↦ isCenter d ℓ hℓ x).card *
      (2 ^ ℓ) ^ (d / (2 ^ ℓ - 1)) = 2 ^ d := by
  classical
  have hL : 0 < 2 ^ ℓ - 1 := by
    have : 2 ≤ 2 ^ ℓ := Nat.le_self_pow (by omega) 2
    omega
  let H := {c : Fin (2 ^ ℓ - 1) → Bool // hammingSyndrome ℓ c = 0}
  let C := {x : Fin d → Bool // isCenter d ℓ hℓ x}
  let e : C ≃ (Fin (d / (2 ^ ℓ - 1)) → H) × (Fin (d % (2 ^ ℓ - 1)) → Bool) :=
    { toFun := fun x ↦
        (fun b ↦ ⟨(splitBlocks d (2 ^ ℓ - 1) hL x.val).1 b, x.property b⟩,
         (splitBlocks d (2 ^ ℓ - 1) hL x.val).2)
      invFun := fun p ↦
        ⟨(splitBlocks d (2 ^ ℓ - 1) hL).symm (fun b ↦ (p.1 b).val, p.2), fun b ↦ by
          rw [Equiv.apply_symm_apply]; exact (p.1 b).property⟩
      left_inv := fun x ↦ Subtype.ext (by
        change (splitBlocks d (2 ^ ℓ - 1) hL).symm (splitBlocks d (2 ^ ℓ - 1) hL x.val) = x.val
        exact (splitBlocks d (2 ^ ℓ - 1) hL).symm_apply_apply x.val)
      right_inv := fun ⟨f, s⟩ ↦ by
        refine Prod.ext (funext fun b ↦ Subtype.ext ?_) ?_
        · change ((splitBlocks d (2 ^ ℓ - 1) hL)
            ((splitBlocks d (2 ^ ℓ - 1) hL).symm (fun b ↦ (f b).val, s))).1 b = (f b).val
          rw [Equiv.apply_symm_apply]
        · change ((splitBlocks d (2 ^ ℓ - 1) hL)
            ((splitBlocks d (2 ^ ℓ - 1) hL).symm (fun b ↦ (f b).val, s))).2 = s
          rw [Equiv.apply_symm_apply] }
  have hcard_eq : (Finset.univ.filter fun x : Fin d → Bool ↦ isCenter d ℓ hℓ x).card =
      Fintype.card C := by
    rw [Fintype.card_subtype]
  rw [hcard_eq, Fintype.card_congr e, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool]
  calc
    Fintype.card H ^ (d / (2 ^ ℓ - 1)) * 2 ^ (d % (2 ^ ℓ - 1)) * (2 ^ ℓ) ^ (d / (2 ^ ℓ - 1))
        = (Fintype.card H * 2 ^ ℓ) ^ (d / (2 ^ ℓ - 1)) * 2 ^ (d % (2 ^ ℓ - 1)) := by
      rw [mul_pow]; ring
    _ = (2 ^ (2 ^ ℓ - 1)) ^ (d / (2 ^ ℓ - 1)) * 2 ^ (d % (2 ^ ℓ - 1)) := by
      rw [hammingCode_card_mul ℓ]
    _ = 2 ^ ((2 ^ ℓ - 1) * (d / (2 ^ ℓ - 1)) + d % (2 ^ ℓ - 1)) := by
      rw [← pow_mul, ← pow_add]
    _ = 2 ^ d := by rw [Nat.div_add_mod]

/-- Stars-and-bars bound: the number of nonnegative integer profiles `(t : Fin k → ℕ, j : ℕ)`
with `∑ b, t b + j ≤ D` is at most `2 ^ k * 2 ^ (D + 1)`. -/
private lemma card_distance_profiles_le (k D : ℕ) :
    (Finset.univ.filter fun p : (Fin k → Fin (D + 1)) × Fin (D + 1) ↦
      (∑ b : Fin k, (p.1 b).val) + p.2.val ≤ D).card ≤ 2 ^ k * 2 ^ (D + 1) := by
  classical
  let Dom : Finset ((Fin k → Fin (D + 1)) × Fin (D + 1)) :=
    Finset.univ.filter fun p ↦ (∑ b : Fin k, (p.1 b).val) + p.2.val ≤ D
  let Φ : ((Fin k → Fin (D + 1)) × Fin (D + 1)) → Finset (Fin k) × Finset (Fin (D + 1)) :=
    fun p ↦
      if h : (∑ b : Fin k, (p.1 b).val) + p.2.val ≤ D then
        let S : Finset (Fin k) := Finset.univ.filter fun b ↦ 0 < (p.1 b).val
        let P : Finset (Fin (D + 1)) :=
          (S.attach.image fun b ↦
            ⟨(∑ a ∈ Finset.univ.filter (· ≤ b.val), (p.1 a).val) - 1, by
              have hsub : ∑ a ∈ Finset.univ.filter (· ≤ b.val), (p.1 a).val ≤
                  ∑ a : Fin k, (p.1 a).val :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
              omega⟩) ∪
          {⟨(∑ a : Fin k, (p.1 a).val) + p.2.val, by omega⟩}
        (S, P)
      else (∅, ∅)
  have hΦ_inj : Set.InjOn Φ (Dom : Set _) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have h1 : (∑ b : Fin k, (p₁.1 b).val) + p₁.2.val ≤ D :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
    have h2 : (∑ b : Fin k, (p₂.1 b).val) + p₂.2.val ≤ D :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
    dsimp only [Φ] at hEq
    rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at hEq
    have hS : Finset.univ.filter (fun b : Fin k ↦ 0 < (p₁.1 b).val) =
        Finset.univ.filter (fun b : Fin k ↦ 0 < (p₂.1 b).val) := congrArg Prod.fst hEq
    have hP := congrArg Prod.snd hEq
    -- First show `p₁.1 = p₂.1` by strong induction on `b : Fin k`.
    have hpart_lt_tot : ∀ (p : (Fin k → Fin (D + 1)) × Fin (D + 1))
        (hp : (∑ a : Fin k, (p.1 a).val) + p.2.val ≤ D) (b : Fin k),
        0 < (p.1 b).val →
        (∑ a ∈ Finset.univ.filter (· ≤ b), (p.1 a).val) - 1 <
          (∑ a : Fin k, (p.1 a).val) + p.2.val := by
      intro p hp b hb
      have hge1 : (p.1 b).val ≤ ∑ a ∈ Finset.univ.filter (· ≤ b), (p.1 a).val :=
        Finset.single_le_sum (f := fun a ↦ (p.1 a).val) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ b, le_rfl⟩)
      have hle_tot : ∑ a ∈ Finset.univ.filter (· ≤ b), (p.1 a).val ≤
          ∑ a : Fin k, (p.1 a).val :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      omega
    have ht_eq : ∀ b : Fin k, (p₁.1 b).val = (p₂.1 b).val := by
      intro b
      induction hbv : b.val using Nat.strong_induction_on generalizing b with
      | _ m ih =>
        have hprev : ∑ a ∈ Finset.univ.filter (· < b), (p₁.1 a).val =
            ∑ a ∈ Finset.univ.filter (· < b), (p₂.1 a).val := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have hlt : a.val < m := by
            have := (Finset.mem_filter.mp ha).2
            rw [← hbv]; exact this
          exact ih a.val hlt a rfl
        have hsplit : ∀ p : (Fin k → Fin (D + 1)) × Fin (D + 1),
            ∑ a ∈ Finset.univ.filter (· ≤ b), (p.1 a).val =
              (∑ a ∈ Finset.univ.filter (· < b), (p.1 a).val) + (p.1 b).val := fun p ↦ by
          have hset : Finset.univ.filter (· ≤ b) = insert b (Finset.univ.filter (· < b)) := by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            exact le_iff_eq_or_lt
          have hnot : b ∉ Finset.univ.filter (· < b) := by simp
          rw [hset, Finset.sum_insert hnot, Nat.add_comm]
        have hpos_iff : 0 < (p₁.1 b).val ↔ 0 < (p₂.1 b).val := by
          have := Finset.ext_iff.mp hS b
          simpa using this
        by_cases hpos : 0 < (p₁.1 b).val
        · have hpos2 : 0 < (p₂.1 b).val := hpos_iff.mp hpos
          -- Show no contradiction in either strict direction via `hP`.
          have hno_lt : ∀ (q₁ q₂ : (Fin k → Fin (D + 1)) × Fin (D + 1)),
              (hq₁ : (∑ a : Fin k, (q₁.1 a).val) + q₁.2.val ≤ D) →
              (hq₂ : (∑ a : Fin k, (q₂.1 a).val) + q₂.2.val ≤ D) →
              (∀ a : Fin k, a < b → (q₁.1 a).val = (q₂.1 a).val) →
              0 < (q₁.1 b).val →
              ((Finset.univ.filter fun c : Fin k ↦ 0 < (q₁.1 c).val).attach.image fun c ↦
                (⟨(∑ a ∈ Finset.univ.filter (· ≤ c.val), (q₁.1 a).val) - 1, by
                  have hsub : ∑ a ∈ Finset.univ.filter (· ≤ c.val), (q₁.1 a).val ≤
                      ∑ a : Fin k, (q₁.1 a).val :=
                    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
                  omega⟩ : Fin (D + 1))) ∪
                {⟨(∑ a : Fin k, (q₁.1 a).val) + q₁.2.val, by omega⟩} =
              ((Finset.univ.filter fun c : Fin k ↦ 0 < (q₂.1 c).val).attach.image fun c ↦
                (⟨(∑ a ∈ Finset.univ.filter (· ≤ c.val), (q₂.1 a).val) - 1, by
                  have hsub : ∑ a ∈ Finset.univ.filter (· ≤ c.val), (q₂.1 a).val ≤
                      ∑ a : Fin k, (q₂.1 a).val :=
                    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
                  omega⟩ : Fin (D + 1))) ∪
                {⟨(∑ a : Fin k, (q₂.1 a).val) + q₂.2.val, by omega⟩} →
              ¬ (q₁.1 b).val < (q₂.1 b).val := by
            intro q₁ q₂ hq₁ hq₂ hlt_eq hq₁b hPeq hltb
            let v : Fin (D + 1) := ⟨(∑ a ∈ Finset.univ.filter (· ≤ b), (q₁.1 a).val) - 1, by
              have hsub : ∑ a ∈ Finset.univ.filter (· ≤ b), (q₁.1 a).val ≤
                  ∑ a : Fin k, (q₁.1 a).val :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
              omega⟩
            have hv1 : v ∈ ((Finset.univ.filter fun c : Fin k ↦ 0 < (q₁.1 c).val).attach.image
                fun c ↦ (⟨(∑ a ∈ Finset.univ.filter (· ≤ c.val), (q₁.1 a).val) - 1, by
                  have hsub : ∑ a ∈ Finset.univ.filter (· ≤ c.val), (q₁.1 a).val ≤
                      ∑ a : Fin k, (q₁.1 a).val :=
                    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
                  omega⟩ : Fin (D + 1))) ∪
                {⟨(∑ a : Fin k, (q₁.1 a).val) + q₁.2.val, by omega⟩} := by
              refine Finset.mem_union_left _ (Finset.mem_image.mpr
                ⟨⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hq₁b⟩⟩, Finset.mem_attach _ _, rfl⟩)
            rw [hPeq, Finset.mem_union] at hv1
            have hprev_q : ∑ a ∈ Finset.univ.filter (· < b), (q₁.1 a).val =
                ∑ a ∈ Finset.univ.filter (· < b), (q₂.1 a).val :=
              Finset.sum_congr rfl fun a ha ↦ hlt_eq a (Finset.mem_filter.mp ha).2
            rcases hv1 with hmem_img | hmem_sing
            · rcases Finset.mem_image.mp hmem_img with ⟨⟨c, hc⟩, -, hvc⟩
              have hv_val : (∑ a ∈ Finset.univ.filter (· ≤ c), (q₂.1 a).val) - 1 =
                  (∑ a ∈ Finset.univ.filter (· ≤ b), (q₁.1 a).val) - 1 := congrArg Fin.val hvc
              have hcb_or : c < b ∨ b ≤ c := lt_or_ge c b
              rcases hcb_or with hltc | hgec
              · have hsub_lt : Finset.univ.filter (· ≤ c) ⊆ Finset.univ.filter (· < b) :=
                  fun a ha ↦ Finset.mem_filter.mpr
                    ⟨Finset.mem_univ a, lt_of_le_of_lt (Finset.mem_filter.mp ha).2 hltc⟩
                have hle_prev : ∑ a ∈ Finset.univ.filter (· ≤ c), (q₂.1 a).val ≤
                    ∑ a ∈ Finset.univ.filter (· < b), (q₂.1 a).val :=
                  Finset.sum_le_sum_of_subset hsub_lt
                have hge1 : 1 ≤ ∑ a ∈ Finset.univ.filter (· ≤ c), (q₂.1 a).val := by
                  have hcpos := (Finset.mem_filter.mp hc).2
                  have hsing := Finset.single_le_sum (s := Finset.univ.filter (· ≤ c))
                    (f := fun a ↦ (q₂.1 a).val)
                    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ c, le_rfl⟩)
                  omega
                rw [hsplit q₁, hprev_q] at hv_val
                omega
              · have hsub_ge : Finset.univ.filter (· ≤ b) ⊆ Finset.univ.filter (· ≤ c) :=
                  fun a ha ↦ Finset.mem_filter.mpr
                    ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2.trans hgec⟩
                have hge_b : ∑ a ∈ Finset.univ.filter (· ≤ b), (q₂.1 a).val ≤
                    ∑ a ∈ Finset.univ.filter (· ≤ c), (q₂.1 a).val :=
                  Finset.sum_le_sum_of_subset hsub_ge
                rw [hsplit q₁, hprev_q] at hv_val
                rw [hsplit q₂] at hge_b
                omega
            · have hv_val : (∑ a ∈ Finset.univ.filter (· ≤ b), (q₁.1 a).val) - 1 =
                  (∑ a : Fin k, (q₂.1 a).val) + q₂.2.val :=
                congrArg Fin.val (Finset.mem_singleton.mp hmem_sing)
              have hle_tot : ∑ a ∈ Finset.univ.filter (· ≤ b), (q₂.1 a).val ≤
                  ∑ a : Fin k, (q₂.1 a).val :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
              rw [hsplit q₁, hprev_q] at hv_val
              rw [hsplit q₂] at hle_tot
              omega
          have h12 := hno_lt p₁ p₂ h1 h2 (fun a ha ↦ ih a.val (by rw [← hbv]; exact ha) a rfl)
            hpos hP
          have h21 := hno_lt p₂ p₁ h2 h1
            (fun a ha ↦ (ih a.val (by rw [← hbv]; exact ha) a rfl).symm) hpos2 hP.symm
          omega
        · have hnot2 : ¬ 0 < (p₂.1 b).val := mt hpos_iff.mpr hpos
          omega
    have hp1_eq : p₁.1 = p₂.1 := funext fun b ↦ Fin.ext (ht_eq b)
    -- Next show `p₁.2 = p₂.2` by comparing the maximum element of `P`.
    have htot_eq : (∑ a : Fin k, (p₁.1 a).val) + p₁.2.val =
        (∑ a : Fin k, (p₂.1 a).val) + p₂.2.val := by
      have hle_both : ∀ (q₁ q₂ : (Fin k → Fin (D + 1)) × Fin (D + 1)),
          (hq₁ : (∑ a : Fin k, (q₁.1 a).val) + q₁.2.val ≤ D) →
          (hq₂ : (∑ a : Fin k, (q₂.1 a).val) + q₂.2.val ≤ D) →
          ((Finset.univ.filter fun c : Fin k ↦ 0 < (q₁.1 c).val).attach.image fun c ↦
            (⟨(∑ a ∈ Finset.univ.filter (· ≤ c.val), (q₁.1 a).val) - 1, by
              have hsub : ∑ a ∈ Finset.univ.filter (· ≤ c.val), (q₁.1 a).val ≤
                  ∑ a : Fin k, (q₁.1 a).val :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
              omega⟩ : Fin (D + 1))) ∪
            {⟨(∑ a : Fin k, (q₁.1 a).val) + q₁.2.val, by omega⟩} =
          ((Finset.univ.filter fun c : Fin k ↦ 0 < (q₂.1 c).val).attach.image fun c ↦
            (⟨(∑ a ∈ Finset.univ.filter (· ≤ c.val), (q₂.1 a).val) - 1, by
              have hsub : ∑ a ∈ Finset.univ.filter (· ≤ c.val), (q₂.1 a).val ≤
                  ∑ a : Fin k, (q₂.1 a).val :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
              omega⟩ : Fin (D + 1))) ∪
            {⟨(∑ a : Fin k, (q₂.1 a).val) + q₂.2.val, by omega⟩} →
          (∑ a : Fin k, (q₁.1 a).val) + q₁.2.val ≤ (∑ a : Fin k, (q₂.1 a).val) + q₂.2.val := by
        intro q₁ q₂ hq₁ hq₂ hPeq
        let m : Fin (D + 1) := ⟨(∑ a : Fin k, (q₁.1 a).val) + q₁.2.val, by omega⟩
        have hm : m ∈ ((Finset.univ.filter fun c : Fin k ↦ 0 < (q₁.1 c).val).attach.image fun c ↦
            (⟨(∑ a ∈ Finset.univ.filter (· ≤ c.val), (q₁.1 a).val) - 1, by
              have hsub : ∑ a ∈ Finset.univ.filter (· ≤ c.val), (q₁.1 a).val ≤
                  ∑ a : Fin k, (q₁.1 a).val :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
              omega⟩ : Fin (D + 1))) ∪ {m} := Finset.mem_union_right _ (Finset.mem_singleton_self _)
        rw [hPeq, Finset.mem_union] at hm
        rcases hm with hmem_img | hmem_sing
        · rcases Finset.mem_image.mp hmem_img with ⟨⟨c, hc⟩, -, hmc⟩
          have hm_val := congrArg Fin.val hmc
          dsimp only [m] at hm_val
          have hlt := hpart_lt_tot q₂ hq₂ c (Finset.mem_filter.mp hc).2
          omega
        · have hm_val := congrArg Fin.val (Finset.mem_singleton.mp hmem_sing)
          dsimp only [m] at hm_val
          omega
      exact le_antisymm (hle_both p₁ p₂ h1 h2 hP) (hle_both p₂ p₁ h2 h1 hP.symm)
    have hp2_eq : p₁.2 = p₂.2 := by
      rw [hp1_eq] at htot_eq
      exact Fin.ext (by omega)
    exact Prod.ext hp1_eq hp2_eq
  calc
    Dom.card = (Dom.image Φ).card := (Finset.card_image_of_injOn hΦ_inj).symm
    _ ≤ Fintype.card (Finset (Fin k) × Finset (Fin (D + 1))) := Finset.card_le_univ _
    _ = 2 ^ k * 2 ^ (D + 1) := by
      rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_finset,
        Fintype.card_fin, Fintype.card_fin]

/-- Number of binary vectors `y : Fin n → Bool` at exact Hamming distance `t` from `x` is
`Nat.choose n t ≤ n ^ t`. -/
private lemma card_hammingSphere_le_pow (n t : ℕ) (x : Fin n → Bool) :
    (Finset.univ.filter fun y : Fin n → Bool ↦ hammingDist x y = t).card ≤ n ^ t := by
  classical
  let f : (Fin n → Bool) → Finset (Fin n) := fun y ↦ Finset.univ.filter fun i ↦ x i ≠ y i
  have hf_inj : Function.Injective f := by
    intro y₁ y₂ hEq
    funext i
    have hmem := Finset.ext_iff.mp hEq i
    simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    cases hx : x i <;> cases hy1 : y₁ i <;> cases hy2 : y₂ i <;> simp_all
  have himg : (Finset.univ.filter fun y : Fin n → Bool ↦ hammingDist x y = t).image f ⊆
      (Finset.univ : Finset (Fin n)).powersetCard t := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨y, hy, rfl⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hy).2⟩
  have hchoose_le : Nat.choose n t ≤ n ^ t := by
    have h1 := Nat.descFactorial_le_pow n t
    have h2 := Nat.descFactorial_eq_factorial_mul_choose n t
    have hfac : 1 ≤ t.factorial := Nat.factorial_pos t
    nlinarith
  calc
    (Finset.univ.filter fun y : Fin n → Bool ↦ hammingDist x y = t).card
        = ((Finset.univ.filter fun y : Fin n → Bool ↦ hammingDist x y = t).image f).card :=
      (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ ((Finset.univ : Finset (Fin n)).powersetCard t).card := Finset.card_le_card himg
    _ = Nat.choose n t := by simp
    _ ≤ n ^ t := hchoose_le

/-- Degree bound for the center-center graph at level `ℓ ≥ 3` (`L = 2^ℓ - 1 ≥ 7`):
every `x : Fin d → Bool` has at most `2 * (L + 1) ^ (d / L)` points `y` within Hamming distance
`3 * (d / L) / 8` (`main.tex:670-678, 689`). -/
private lemma card_close_hamming_le (d ℓ : ℕ) (hℓ : 3 ≤ ℓ) (x : Fin d → Bool) :
    let L := 2 ^ ℓ - 1
    let k := d / L
    (Finset.univ.filter fun y : Fin d → Bool ↦ 8 * hammingDist x y ≤ 3 * k).card ≤
      2 * (2 ^ ℓ) ^ k := by
  classical
  intro L k
  have hL7 : 7 ≤ L := by
    have : 2 ^ 3 ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) hℓ
    dsimp only [L]; omega
  have hL : 0 < L := by omega
  let D : ℕ := 3 * k / 8
  let Dom : Finset ((Fin k → Fin (D + 1)) × Fin (D + 1)) :=
    Finset.univ.filter fun p ↦ (∑ b : Fin k, (p.1 b).val) + p.2.val ≤ D
  let prof : (Fin d → Bool) → (Fin k → Fin (D + 1)) × Fin (D + 1) := fun y ↦
    if h : 8 * hammingDist x y ≤ 3 * k then
      have hD : hammingDist x y ≤ D := by dsimp only [D]; omega
      have hsplit := hammingDist_splitBlocks d L hL x y
      (fun b ↦ ⟨hammingDist ((splitBlocks d L hL x).1 b) ((splitBlocks d L hL y).1 b), by
          have hle : hammingDist ((splitBlocks d L hL x).1 b) ((splitBlocks d L hL y).1 b) ≤
              ∑ c : Fin (d / L),
                hammingDist ((splitBlocks d L hL x).1 c) ((splitBlocks d L hL y).1 c) :=
            Finset.single_le_sum
              (f := fun c : Fin (d / L) ↦
                hammingDist ((splitBlocks d L hL x).1 c) ((splitBlocks d L hL y).1 c))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)
          have hle' : hammingDist ((splitBlocks d L hL x).1 b) ((splitBlocks d L hL y).1 b) ≤
              hammingDist x y := by rw [hsplit]; exact hle.trans (Nat.le_add_right _ _)
          omega⟩,
       ⟨hammingDist ((splitBlocks d L hL x).2) ((splitBlocks d L hL y).2), by omega⟩)
    else (fun _ ↦ ⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩)
  let Nbrs : Finset (Fin d → Bool) :=
    Finset.univ.filter fun y : Fin d → Bool ↦ 8 * hammingDist x y ≤ 3 * k
  have hmaps : ∀ y ∈ Nbrs, prof y ∈ Dom := by
    intro y hy
    have hcond : 8 * hammingDist x y ≤ 3 * k := (Finset.mem_filter.mp hy).2
    have hD : hammingDist x y ≤ D := by dsimp only [D]; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [prof]
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    dsimp only
    have hsplit := hammingDist_splitBlocks d L hL x y
    change (∑ b : Fin (d / L),
        hammingDist ((splitBlocks d L hL x).1 b) ((splitBlocks d L hL y).1 b)) +
      hammingDist ((splitBlocks d L hL x).2) ((splitBlocks d L hL y).2) ≤ D
    rw [← hsplit]
    exact hD
  have hfib_card : ∀ p ∈ Dom, (Nbrs.filter fun y ↦ prof y = p).card ≤ L ^ D := by
    intro p hp
    have hpD : (∑ b : Fin k, (p.1 b).val) + p.2.val ≤ D := (Finset.mem_filter.mp hp).2
    let sphB : ∀ b : Fin k, Finset (Fin L → Bool) := fun b ↦
      Finset.univ.filter fun z ↦ hammingDist ((splitBlocks d L hL x).1 b) z = (p.1 b).val
    let sphS : Finset (Fin (d % L) → Bool) :=
      Finset.univ.filter fun z ↦ hammingDist ((splitBlocks d L hL x).2) z = p.2.val
    let Target : Finset ((Fin k → Fin L → Bool) × (Fin (d % L) → Bool)) :=
      (Fintype.piFinset sphB) ×ˢ sphS
    have himg : (Nbrs.filter fun y ↦ prof y = p).image (splitBlocks d L hL) ⊆ Target := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      have hyN : y ∈ Nbrs := (Finset.mem_filter.mp hy).1
      have hpy : prof y = p := (Finset.mem_filter.mp hy).2
      have hcond : 8 * hammingDist x y ≤ 3 * k := (Finset.mem_filter.mp hyN).2
      dsimp only [prof] at hpy
      rw [dite_eq_left_of_eq_true (eq_true hcond)] at hpy
      refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun b ↦ ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact congrArg Fin.val (congrFun (congrArg Prod.fst hpy) b)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact congrArg Fin.val (congrArg Prod.snd hpy)
    have hq_le_L : d % L ≤ L := (Nat.mod_lt d hL).le
    calc
      (Nbrs.filter fun y ↦ prof y = p).card
          = ((Nbrs.filter fun y ↦ prof y = p).image (splitBlocks d L hL)).card :=
        (Finset.card_image_of_injective _ (splitBlocks d L hL).injective).symm
      _ ≤ Target.card := Finset.card_le_card himg
      _ = (∏ b : Fin k, (sphB b).card) * sphS.card := by
        dsimp only [Target]; rw [Finset.card_product, Fintype.card_piFinset]
      _ ≤ (∏ b : Fin k, L ^ (p.1 b).val) * (d % L) ^ p.2.val := by
        refine Nat.mul_le_mul ?_ (card_hammingSphere_le_pow (d % L) p.2.val _)
        exact Finset.prod_le_prod fun b _ ↦ card_hammingSphere_le_pow L (p.1 b).val _
      _ ≤ (∏ b : Fin k, L ^ (p.1 b).val) * L ^ p.2.val :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq_le_L _)
      _ = L ^ ((∑ b : Fin k, (p.1 b).val) + p.2.val) := by
        rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
      _ ≤ L ^ D := Nat.pow_le_pow_right hL hpD
  have htot : Nbrs.card ≤ 2 ^ k * 2 ^ (D + 1) * L ^ D := by
    calc
      Nbrs.card = ∑ p ∈ Dom, (Nbrs.filter fun y ↦ prof y = p).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ ∑ _p ∈ Dom, L ^ D := Finset.sum_le_sum hfib_card
      _ = Dom.card * L ^ D := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 ^ k * 2 ^ (D + 1)) * L ^ D :=
        Nat.mul_le_mul_right _ (card_distance_profiles_le k D)
  -- Key arithmetic inequality: `2 ^ (k + D) * L ^ D ≤ (L + 1) ^ k` (raised to the 8th power).
  have harith : 2 ^ (k + D) * L ^ D ≤ (2 ^ ℓ) ^ k := by
    have hL1 : L + 1 = 2 ^ ℓ := Nat.sub_add_cancel Nat.one_le_two_pow
    have h8D : 8 * D ≤ 3 * k := Nat.mul_div_le (3 * k) 8
    have hbase : 2 ^ 11 * L ^ 3 ≤ (2 ^ ℓ) ^ 8 := by
      have h8 : 8 ≤ 2 ^ ℓ := by omega
      have h5 : 2 ^ 11 ≤ (2 ^ ℓ) ^ 5 := by
        calc
          2 ^ 11 ≤ 8 ^ 5 := by norm_num
          _ ≤ (2 ^ ℓ) ^ 5 := Nat.pow_le_pow_left h8 5
      have h3 : L ^ 3 ≤ (2 ^ ℓ) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      calc
        2 ^ 11 * L ^ 3 ≤ (2 ^ ℓ) ^ 5 * (2 ^ ℓ) ^ 3 := Nat.mul_le_mul h5 h3
        _ = (2 ^ ℓ) ^ 8 := by rw [← pow_add]
    have hpow8 : (2 ^ (k + D) * L ^ D) ^ 8 ≤ ((2 ^ ℓ) ^ k) ^ 8 := by
      calc
        (2 ^ (k + D) * L ^ D) ^ 8
            = 2 ^ (8 * k + 8 * D) * L ^ (8 * D) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, show (k + D) * 8 = 8 * k + 8 * D by ring,
            Nat.mul_comm D 8]
        _ ≤ 2 ^ (8 * k + 3 * k) * L ^ (3 * k) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
            (Nat.pow_le_pow_right hL h8D)
        _ = (2 ^ 11 * L ^ 3) ^ k := by
          rw [mul_pow, ← pow_mul, ← pow_mul, show 8 * k + 3 * k = 11 * k by ring]
        _ ≤ ((2 ^ ℓ) ^ 8) ^ k := Nat.pow_le_pow_left hbase k
        _ = ((2 ^ ℓ) ^ k) ^ 8 := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
          congr 1; ring
    by_contra hgt
    push Not at hgt
    have := Nat.pow_lt_pow_left hgt (by omega : 8 ≠ 0)
    omega
  calc
    Nbrs.card ≤ 2 ^ k * 2 ^ (D + 1) * L ^ D := htot
    _ = 2 * (2 ^ (k + D) * L ^ D) := by rw [pow_succ, pow_add]; ring
    _ ≤ 2 * (2 ^ ℓ) ^ k := Nat.mul_le_mul_left 2 harith

end BlockPartition

/-! ### 3. Theorem A.1: `3`-Hop `128`-Spanner for the Hamming Cube -/

section MainThreeHop

/-- Center-center graph at level `ℓ ≥ 3`: connects distinct Hamming centers within Hamming
distance `≤ 3 * (d / (2^ℓ - 1)) / 8`. -/
private def centerGraph (d ℓ : ℕ) (hℓ : 3 ≤ ℓ) : SimpleGraph (Fin d → Bool) where
  Adj x y :=
    x ≠ y ∧ isCenter d ℓ (by omega) x ∧ isCenter d ℓ (by omega) y ∧
      8 * hammingDist x y ≤ 3 * (d / (2 ^ ℓ - 1))
  symm := ⟨fun _ _ ⟨hne, hx, hy, hd⟩ ↦ ⟨hne.symm, hy, hx, by rwa [hammingDist_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma centerGraph_edgeSet_ncard_le (d ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    (centerGraph d ℓ hℓ).edgeSet.ncard ≤ 2 ^ d := by
  classical
  let G := centerGraph d ℓ hℓ
  let C : Finset (Fin d → Bool) := Finset.univ.filter fun x ↦ isCenter d ℓ (by omega) x
  have hhand : ∑ x : Fin d → Bool, G.degree x = 2 * G.edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hdeg_le : ∀ x : Fin d → Bool,
      G.degree x ≤ if x ∈ C then 2 * (2 ^ ℓ) ^ (d / (2 ^ ℓ - 1)) else 0 := by
    intro x
    by_cases hx : x ∈ C
    · simp only [hx, ↓reduceIte]
      have hsub : G.neighborFinset x ⊆
          Finset.univ.filter fun y : Fin d → Bool ↦
            8 * hammingDist x y ≤ 3 * (d / (2 ^ ℓ - 1)) := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy.2.2.2⟩
      exact (Finset.card_le_card hsub).trans (card_close_hamming_le d ℓ hℓ x)
    · simp only [hx, ↓reduceIte]
      have hnot : ¬ isCenter d ℓ (by omega) x := by simpa [C] using hx
      have hempty : G.neighborFinset x = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        exact hnot hy.2.1
      rw [SimpleGraph.degree, hempty, Finset.card_empty]
  have hsum_le : ∑ x : Fin d → Bool, G.degree x ≤ 2 * 2 ^ d := by
    calc
      ∑ x : Fin d → Bool, G.degree x
          ≤ ∑ x : Fin d → Bool, if x ∈ C then 2 * (2 ^ ℓ) ^ (d / (2 ^ ℓ - 1)) else 0 :=
        Finset.sum_le_sum fun x _ ↦ hdeg_le x
      _ = C.card * (2 * (2 ^ ℓ) ^ (d / (2 ^ ℓ - 1))) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, smul_eq_mul]
      _ = 2 * (C.card * (2 ^ ℓ) ^ (d / (2 ^ ℓ - 1))) := by ring
      _ = 2 * 2 ^ d := by rw [card_centers_mul d ℓ (by omega)]
  have hcard_eq : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  change G.edgeSet.ncard ≤ 2 ^ d
  omega

/-- Combined `3`-hop `128`-spanner on `Fin d → Bool`: star to `0^d`, plus point-to-center and
center-center graphs for every `3 ≤ ℓ ≤ Nat.log 2 d`. -/
private def threeHopCubeGraph (d : ℕ) : SimpleGraph (Fin d → Bool) :=
  let star : SimpleGraph (Fin d → Bool) := funGraph Finset.univ fun _ ↦ (fun _ ↦ false)
  let levels : Finset ℕ := Finset.Icc 3 (Nat.log 2 d)
  let levelGraph : ℕ → SimpleGraph (Fin d → Bool) := fun ℓ ↦
    if hℓ : 3 ≤ ℓ then
      funGraph Finset.univ (projCenter d ℓ (by omega)) ⊔ centerGraph d ℓ hℓ
    else ⊥
  star ⊔ levels.sup levelGraph

private lemma threeHopCubeGraph_edgeSet_ncard_le (d : ℕ) :
    (threeHopCubeGraph d).edgeSet.ncard ≤ 2 ^ d * (2 * Nat.log 2 d + 1) := by
  classical
  let star : SimpleGraph (Fin d → Bool) := funGraph Finset.univ fun _ ↦ (fun _ ↦ false)
  let levels : Finset ℕ := Finset.Icc 3 (Nat.log 2 d)
  let levelGraph : ℕ → SimpleGraph (Fin d → Bool) := fun ℓ ↦
    if hℓ : 3 ≤ ℓ then
      funGraph Finset.univ (projCenter d ℓ (by omega)) ⊔ centerGraph d ℓ hℓ
    else ⊥
  have hstar : star.edgeSet.ncard ≤ 2 ^ d := by
    refine (funGraph_edgeSet_ncard_le _ _).trans_eq ?_
    simp [Fintype.card_pi, Fintype.card_bool]
  have hlvl : ∀ ℓ ∈ levels, (levelGraph ℓ).edgeSet.ncard ≤ 2 * 2 ^ d := by
    intro ℓ hℓ
    have hℓ3 : 3 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    dsimp only [levelGraph]
    rw [dite_eq_left_of_eq_true (eq_true hℓ3)]
    have h1 : (funGraph (Finset.univ : Finset (Fin d → Bool))
        (projCenter d ℓ (by omega))).edgeSet.ncard ≤ 2 ^ d := by
      refine (funGraph_edgeSet_ncard_le _ _).trans_eq ?_
      simp [Fintype.card_pi, Fintype.card_bool]
    have h2 : (centerGraph d ℓ hℓ3).edgeSet.ncard ≤ 2 ^ d :=
      centerGraph_edgeSet_ncard_le d ℓ hℓ3
    have h3 := sup_edgeSet_ncard_le
      (funGraph Finset.univ (projCenter d ℓ (by omega))) (centerGraph d ℓ hℓ3)
    omega
  have hlevels_card : levels.card ≤ Nat.log 2 d := by
    dsimp only [levels]
    rw [Nat.card_Icc]
    omega
  have hsup : (levels.sup levelGraph).edgeSet.ncard ≤ 2 * 2 ^ d * Nat.log 2 d := by
    calc
      (levels.sup levelGraph).edgeSet.ncard
          ≤ ∑ ℓ ∈ levels, (levelGraph ℓ).edgeSet.ncard := finset_sup_edgeSet_ncard_le _ _
      _ ≤ ∑ _ℓ ∈ levels, (2 * 2 ^ d) := Finset.sum_le_sum hlvl
      _ = levels.card * (2 * 2 ^ d) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Nat.log 2 d * (2 * 2 ^ d) := Nat.mul_le_mul_right _ hlevels_card
      _ = 2 * 2 ^ d * Nat.log 2 d := by ring
  have htot := sup_edgeSet_ncard_le star (levels.sup levelGraph)
  change (star ⊔ levels.sup levelGraph).edgeSet.ncard ≤ _
  nlinarith

private lemma threeHopCubeGraph_walk (d : ℕ) (u v : Fin d → Bool) :
    ∃ p : (threeHopCubeGraph d).Walk u v,
      p.length ≤ 3 ∧
      walkWeight (fun a b ↦ (hammingDist a b : ℝ)) p ≤ 128 * (hammingDist u v : ℝ) := by
  classical
  let G := threeHopCubeGraph d
  by_cases huv : u = v
  · subst huv
    exact ⟨SimpleGraph.Walk.nil, by simp, by simp⟩
  have hw_pos : 1 ≤ hammingDist u v := Nat.pos_of_ne_zero (fun h ↦ huv (hammingDist_eq_zero.mp h))
  let w : ℕ := hammingDist u v
  let zeroVec : Fin d → Bool := fun _ ↦ false
  have hstar_le : funGraph Finset.univ (fun _ ↦ zeroVec) ≤ G := le_sup_left
  by_cases hbig : d ≤ 64 * w
  · -- Large distance (`‖u - v‖₁ ≥ d / 64`): 2-hop path through `0^d`.
    have hadj_u : u = zeroVec ∨ G.Adj u zeroVec := by
      by_cases h : u = zeroVec
      · exact Or.inl h
      · exact Or.inr (hstar_le ⟨h, Or.inl ⟨Finset.mem_univ u, rfl⟩⟩)
    have hadj_v : zeroVec = v ∨ G.Adj zeroVec v := by
      by_cases h : zeroVec = v
      · exact Or.inl h
      · exact Or.inr (hstar_le ⟨h, Or.inr ⟨Finset.mem_univ v, rfl⟩⟩)
    have hwalk_step : ∀ {a b : Fin d → Bool}, (a = b ∨ G.Adj a b) →
        ∃ q : G.Walk a b, q.length ≤ 1 ∧
          walkWeight (fun x y ↦ (hammingDist x y : ℝ)) q = (hammingDist a b : ℝ) := by
      intro a b hab
      rcases hab with rfl | hadj
      · exact ⟨SimpleGraph.Walk.nil, by simp, by simp [hammingDist_self]⟩
      · exact ⟨SimpleGraph.Walk.cons hadj .nil, by simp, by simp⟩
    obtain ⟨p₁, hp₁_len, hp₁_w⟩ := hwalk_step hadj_u
    obtain ⟨p₂, hp₂_len, hp₂_w⟩ := hwalk_step hadj_v
    refine ⟨p₁.append p₂, by simp only [SimpleGraph.Walk.length_append]; omega, ?_⟩
    rw [walkWeight_append, hp₁_w, hp₂_w]
    have hd1 : hammingDist u zeroVec ≤ d := by
      simpa [hammingDist] using
        Finset.card_le_univ (Finset.univ.filter fun i : Fin d ↦ u i ≠ zeroVec i)
    have hd2 : hammingDist zeroVec v ≤ d := by
      simpa [hammingDist] using
        Finset.card_le_univ (Finset.univ.filter fun i : Fin d ↦ zeroVec i ≠ v i)
    have hnat : hammingDist u zeroVec + hammingDist zeroVec v ≤ 128 * w := by omega
    exact_mod_cast hnat
  · -- Small distance (`64 * w < d`): pick maximal `ℓ ≥ 3` with `8 * w ≤ d / (2^ℓ - 1)`.
    push Not at hbig
    let Good : Finset ℕ := (Finset.Icc 3 (Nat.log 2 d)).filter fun ℓ ↦ 8 * w ≤ d / (2 ^ ℓ - 1)
    have h3_good : 3 ∈ Good := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩, ?_⟩
      · have hd8 : 2 ^ 3 ≤ d := by omega
        exact Nat.le_log_of_pow_le (by omega) hd8
      · have h7 : 2 ^ 3 - 1 = 7 := by norm_num
        rw [h7]
        exact (Nat.le_div_iff_mul_le (by omega : 0 < 7)).mpr (by omega)
    have hGood_ne : Good.Nonempty := ⟨3, h3_good⟩
    let ℓ : ℕ := Good.max' hGood_ne
    have hℓ_mem : ℓ ∈ Good := Finset.max'_mem Good hGood_ne
    have hℓ_Icc : ℓ ∈ Finset.Icc 3 (Nat.log 2 d) := (Finset.mem_filter.mp hℓ_mem).1
    have hℓ3 : 3 ≤ ℓ := (Finset.mem_Icc.mp hℓ_Icc).1
    have hℓ_good : 8 * w ≤ d / (2 ^ ℓ - 1) := (Finset.mem_filter.mp hℓ_mem).2
    let L : ℕ := 2 ^ ℓ - 1
    let k : ℕ := d / L
    have hL7 : 7 ≤ L := by
      have : 2 ^ 3 ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) hℓ3
      dsimp only [L]; omega
    -- Maximality gives `d / (2 * L + 1) < 8 * w`, hence `k < 24 * w`.
    have hnext_fail : d / (2 ^ (ℓ + 1) - 1) < 8 * w := by
      by_cases hnext_in : ℓ + 1 ≤ Nat.log 2 d
      · by_contra hge
        push Not at hge
        have hmem_next : ℓ + 1 ∈ Good :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hnext_in⟩, hge⟩
        have hle := Finset.le_max' Good (ℓ + 1) hmem_next
        omega
      · have hd_lt : d < 2 ^ (ℓ + 1) := by
          by_contra hge
          push Not at hge
          exact hnext_in (Nat.le_log_of_pow_le (by omega) hge)
        have hdiv_le1 : d / (2 ^ (ℓ + 1) - 1) ≤ 1 := by
          have hpos : 0 < 2 ^ (ℓ + 1) - 1 := by
            have : 2 ^ 3 ≤ 2 ^ (ℓ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).mpr (by omega))
        omega
    have hk_lt : k < 24 * w := by
      have hL2 : 2 ^ (ℓ + 1) - 1 = 2 * L + 1 := by
        dsimp only [L]; rw [pow_succ]; have : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow; omega
      rw [hL2] at hnext_fail
      have hd_lt : d < 8 * w * (2 * L + 1) := (Nat.div_lt_iff_lt_mul (by omega)).mp hnext_fail
      have hkL : k * L ≤ d := Nat.div_mul_le_self d L
      have h3L : 2 * L + 1 < 3 * L := by omega
      nlinarith
    -- Build the 3-hop path `u → π_L(u) → π_L(v) → v` in level `ℓ`.
    let levelGraph : ℕ → SimpleGraph (Fin d → Bool) := fun m ↦
      if hm : 3 ≤ m then
        funGraph Finset.univ (projCenter d m (by omega)) ⊔ centerGraph d m hm
      else ⊥
    have hlvl_le : levelGraph ℓ ≤ G :=
      (Finset.le_sup (f := levelGraph) hℓ_Icc).trans le_sup_right
    have hproj_le : funGraph Finset.univ (projCenter d ℓ (by omega)) ≤ G := by
      have : funGraph Finset.univ (projCenter d ℓ (by omega)) ≤ levelGraph ℓ := by
        dsimp only [levelGraph]; rw [dite_eq_left_of_eq_true (eq_true hℓ3)]; exact le_sup_left
      exact this.trans hlvl_le
    have hcent_le : centerGraph d ℓ hℓ3 ≤ G := by
      have : centerGraph d ℓ hℓ3 ≤ levelGraph ℓ := by
        dsimp only [levelGraph]; rw [dite_eq_left_of_eq_true (eq_true hℓ3)]; exact le_sup_right
      exact this.trans hlvl_le
    let cu := projCenter d ℓ (by omega) u
    let cv := projCenter d ℓ (by omega) v
    have hwalk_step : ∀ {a b : Fin d → Bool}, (a = b ∨ G.Adj a b) →
        ∃ q : G.Walk a b, q.length ≤ 1 ∧
          walkWeight (fun x y ↦ (hammingDist x y : ℝ)) q = (hammingDist a b : ℝ) := by
      intro a b hab
      rcases hab with rfl | hadj
      · exact ⟨SimpleGraph.Walk.nil, by simp, by simp [hammingDist_self]⟩
      · exact ⟨SimpleGraph.Walk.cons hadj .nil, by simp, by simp⟩
    have hadj1 : u = cu ∨ G.Adj u cu := by
      by_cases h : u = cu
      · exact Or.inl h
      · exact Or.inr (hproj_le ⟨h, Or.inl ⟨Finset.mem_univ u, rfl⟩⟩)
    have hadj3 : cv = v ∨ G.Adj cv v := by
      by_cases h : cv = v
      · exact Or.inl h
      · exact Or.inr (hproj_le ⟨h, Or.inr ⟨Finset.mem_univ v, rfl⟩⟩)
    have hdc : hammingDist cu cv ≤ 3 * w := hammingDist_projCenter_projCenter_le d ℓ (by omega) u v
    have hadj2 : cu = cv ∨ G.Adj cu cv := by
      by_cases h : cu = cv
      · exact Or.inl h
      · refine Or.inr (hcent_le ⟨h, isCenter_projCenter d ℓ (by omega) u,
          isCenter_projCenter d ℓ (by omega) v, ?_⟩)
        have h8w : 8 * w ≤ d / (2 ^ ℓ - 1) := hℓ_good
        omega
    obtain ⟨p₁, hp₁_len, hp₁_w⟩ := hwalk_step hadj1
    obtain ⟨p₂, hp₂_len, hp₂_w⟩ := hwalk_step hadj2
    obtain ⟨p₃, hp₃_len, hp₃_w⟩ := hwalk_step hadj3
    refine ⟨(p₁.append p₂).append p₃,
      by simp only [SimpleGraph.Walk.length_append]; omega, ?_⟩
    rw [walkWeight_append, walkWeight_append, hp₁_w, hp₂_w, hp₃_w]
    have hdu : hammingDist u cu ≤ k := hammingDist_projCenter_le d ℓ (by omega) u
    have hdv : hammingDist cv v ≤ k := by
      rw [hammingDist_comm]; exact hammingDist_projCenter_le d ℓ (by omega) v
    have hnat : hammingDist u cu + hammingDist cu cv + hammingDist cv v ≤ 128 * w := by omega
    exact_mod_cast hnat

/-- **Theorem A.1 (All `d ≥ 1` Form)** (`main.tex:656-690`):
For every `d ≥ 1`, the `d`-dimensional Hamming cube `({0, 1}^d, ‖·‖₁)` admits a `3`-hop
`128`-spanner with at most `4 * 2^d * (log d + 1)` edges. -/
theorem three_hop_hypercube_spanner (d : ℕ) (hd : 1 ≤ d) :
    ∃ G : SimpleGraph (hammingCubeSet (1 : ℝ≥0∞) d),
      IsHopGeometricSpanner G 3 128 ∧
      (G.edgeSet.ncard : ℝ) ≤ 4 * (2 : ℝ) ^ d * (Real.log (d : ℝ) + 1) := by
  classical
  let e : (Fin d → Bool) ≃ hammingCubeSet (1 : ℝ≥0∞) d := hammingCubeEquiv (1 : ℝ≥0∞) d
  let G0 : SimpleGraph (Fin d → Bool) := threeHopCubeGraph d
  let G : SimpleGraph (hammingCubeSet (1 : ℝ≥0∞) d) := SimpleGraph.comap e.symm G0
  have hdist_eq : ∀ a b : Fin d → Bool, dist (e a) (e b) = (hammingDist a b : ℝ) := fun a b ↦
    dist_hammingCubeEquiv_one d a b
  refine ⟨G, ?_, ?_⟩
  · rw [isHopGeometricSpanner_iff_walk]
    intro x y
    obtain ⟨p, hp_len, hp_w⟩ := threeHopCubeGraph_walk d (e.symm x) (e.symm y)
    let f : G0 →g G :=
      ⟨e, fun {a b} hab ↦ by
        change G0.Adj (e.symm (e a)) (e.symm (e b))
        simpa using hab⟩
    let q : G.Walk x y := (p.map f).copy (e.apply_symm_apply x) (e.apply_symm_apply y)
    refine ⟨q, by simpa [q] using hp_len, ?_⟩
    have hqw : walkWeight dist q = walkWeight (fun a b ↦ (hammingDist a b : ℝ)) p := by
      have hcopy : ∀ {a b a' b' : hammingCubeSet (1 : ℝ≥0∞) d} (w : G.Walk a b) (ha : a = a')
          (hb : b = b'), walkWeight dist (w.copy ha hb) = walkWeight dist w := by
        intro a b a' b' w ha hb; subst ha hb; rfl
      rw [hcopy, walkWeight_map]
      have hcongr : ∀ {a b : Fin d → Bool} (r : G0.Walk a b),
          walkWeight (fun u v ↦ dist (e u) (e v)) r =
            walkWeight (fun u v ↦ (hammingDist u v : ℝ)) r := by
        intro a b r
        induction r with
        | nil => simp
        | cons hadj r' ihr => simp [hdist_eq]
      exact hcongr p
    have hdist_xy : dist x y = (hammingDist (e.symm x) (e.symm y) : ℝ) := by
      have := hdist_eq (e.symm x) (e.symm y)
      simpa using this
    rw [hqw, hdist_xy]
    exact hp_w
  · -- Edge count via `e : (Fin d → Bool) ≃ hammingCubeSet 1 d`.
    let eSym : Sym2 (Fin d → Bool) ≃ Sym2 (hammingCubeSet (1 : ℝ≥0∞) d) :=
      { toFun := Sym2.map e
        invFun := Sym2.map e.symm
        left_inv := fun s ↦ by
          induction s using Sym2.ind with
          | _ a b => change s(e.symm (e a), e.symm (e b)) = s(a, b); simp
        right_inv := fun s ↦ by
          induction s using Sym2.ind with
          | _ a b => change s(e (e.symm a), e (e.symm b)) = s(a, b); simp }
    have hImg : eSym '' G0.edgeSet = G.edgeSet := by
      ext s
      induction s using Sym2.ind with
      | _ x y =>
        simp only [Set.mem_image, SimpleGraph.mem_edgeSet, eSym]
        constructor
        · rintro ⟨s', hs', hEq⟩
          induction s' using Sym2.ind with
          | _ a b =>
            simp only [SimpleGraph.mem_edgeSet] at hs'
            change s(e a, e b) = s(x, y) at hEq
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simpa [G] using hs'
            · simpa [G] using hs'.symm
        · intro hxy
          refine ⟨s(e.symm x, e.symm y), hxy, ?_⟩
          change s(e (e.symm x), e (e.symm y)) = s(x, y)
          simp
    have hcard_eq : G.edgeSet.ncard = G0.edgeSet.ncard := by
      rw [← hImg, Set.ncard_image_of_injective _ eSym.injective]
    have hlog_le : (Nat.log 2 d : ℝ) ≤ 2 * Real.log (d : ℝ) := by
      have hpow : (2 : ℝ) ^ Nat.log 2 d ≤ (d : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 d) hpow
      rw [Real.log_pow] at hlog
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hnn : (0 : ℝ) ≤ (Nat.log 2 d : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hcard_r : (G.edgeSet.ncard : ℝ) ≤ (2 : ℝ) ^ d * (2 * (Nat.log 2 d : ℝ) + 1) := by
      rw [hcard_eq]
      exact_mod_cast threeHopCubeGraph_edgeSet_ncard_le d
    have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
    nlinarith

/-- **Theorem A.1 (`d ≥ 2` Literal `O(2^d log d)` Form)** (`main.tex:656-690`):
For every `d ≥ 2`, the `d`-dimensional Hamming cube `({0, 1}^d, ‖·‖₁)` admits a `3`-hop
`128`-spanner with at most `12 * 2^d * log d` edges. -/
theorem three_hop_hypercube_spanner_log (d : ℕ) (hd : 2 ≤ d) :
    ∃ G : SimpleGraph (hammingCubeSet (1 : ℝ≥0∞) d),
      IsHopGeometricSpanner G 3 128 ∧
      (G.edgeSet.ncard : ℝ) ≤ 12 * (2 : ℝ) ^ d * Real.log (d : ℝ) := by
  obtain ⟨G, hsp, hedges⟩ := three_hop_hypercube_spanner d (by omega)
  refine ⟨G, hsp, hedges.trans ?_⟩
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog_ge : (1 / 2 : ℝ) < Real.log (d : ℝ) := by
    have h1 : Real.log 2 ≤ Real.log (d : ℝ) := Real.log_le_log (by norm_num) hd2
    linarith [Real.log_two_gt_d9]
  have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
  nlinarith

end MainThreeHop

end Papers.arxiv_2608_08706
