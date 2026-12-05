module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild,
   "Weight-constrained universal sequences", arXiv:2607.22350 (v4),
   https://arxiv.org/abs/2607.22350v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2607_22350.DeBruijnSubgraph

/-!
# Weight Functions for $k$-ary Alphabets and the Single-Coordinate Change Lemma

This module formalizes Section 2 of Chris J Mitchell and Peter R Wild,
*Weight-constrained universal sequences* (arXiv:2607.22350v4):

1. **Hamming weight (`hammingWeight`, `hammingWeightQ`)**: Definition 2.1, counting non-zero
   entries of a $k$-ary $n$-tuple via Mathlib's canonical `hammingNorm`.
2. **Digit sum (`digitSum`, `digitSumQ`)**: Definition 2.2, summing entries of a $k$-ary $n$-tuple
   viewed as integers in $[0, k - 1]$, together with its agreement with Hamming weight for $k = 2$.
3. **Pseudoweight (`pseudoSymbolWeight`, `pseudoWeight`)**: Definition 2.3, assigning $k / 2$ to
   $0$ and $a \in \{1, \dots, k - 1\}$ to non-zero symbols, together with bounds
   $n \le w_p(\mathbf{a}) \le n(k - 1)$ and odd/even symbol-value characterizations.
4. **Permutation-agnostic weight functions (`IsPermutationAgnostic`) and Lemma 2.1
   (`lemma_one_change`)**: invariance under coordinate permutations and cyclic shifts, and the
   existence of directed paths in $W_k^{r,s}(n-1)$ between two $n$-tuples differing in a single
   coordinate.

## Main declarations

- `updateCoord`, `coord_updateCoord`
- `hammingWeight`, `hammingWeightQ`, `hammingWeight_eq_hammingNorm`, `hammingWeight_cyclicShift`
- `digitSum`, `digitSumQ`, `digitSum_cyclicShift`, `digitSum_eq_hammingWeight_of_two`
- `pseudoSymbolWeight`, `pseudoWeight`, `twoPseudoSymbolWeight`, `twoPseudoWeight`,
  `nat_le_pseudoWeight`, `pseudoWeight_le_mul_sub_one`, `pseudoWeight_cyclicShift`,
  `pseudoSymbolWeight_inj_of_odd`, `pseudoSymbolWeight_eq_iff_of_even`
- `IsPermutationAgnostic`, `isPermutationAgnostic_hammingWeightQ`,
  `isPermutationAgnostic_digitSumQ`, `isPermutationAgnostic_pseudoWeight`
- `edgeReachable_of_differ_at_most_one`, `lemma_one_change`

## Source correspondence

Corresponds to Section 2 of `arXiv:2607.22350v4`:
- Definition 2.1 — `hammingWeight`, `hammingWeightQ`.
- Definition 2.2 — `digitSum`, `digitSumQ`.
- Definition 2.3 — `pseudoSymbolWeight`, `pseudoWeight`.
- Definition 2.4 (permutation-agnostic weight function) — `IsPermutationAgnostic`.
- Lemma 2.1 — `edgeReachable_of_differ_at_most_one`,
  `lemma_one_change`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22350

open Finset Function

section CoordinateUpdate

/-- Replace the entry of a $k$-ary $n$-tuple `a` at coordinate `pos` with `x`. -/
@[expose]
def updateCoord {k n : ℕ} (a : KTuple k n) (pos : Fin n) (x : ZMod k) : KTuple k n :=
  tupleOfFn (Function.update (coord a) pos x)

@[simp, grind =]
lemma coord_updateCoord {k n : ℕ} (a : KTuple k n) (pos : Fin n) (x : ZMod k) (i : Fin n) :
    coord (updateCoord a pos x) i = if i = pos then x else coord a i := by
  simp [updateCoord, Function.update_apply]

@[simp]
lemma updateCoord_self {k n : ℕ} (a : KTuple k n) (pos : Fin n) :
    updateCoord a pos (coord a pos) = a := by
  ext i
  simp only [coord_updateCoord]
  split_ifs with h
  · rw [h]
  · rfl

end CoordinateUpdate

section HammingWeight

/-- Definition 2.1: the Hamming weight $w_h(\mathbf{a})$ of
a $k$-ary $n$-tuple `a`, equal to Mathlib's `hammingNorm (coord a)`, i.e., the number of
coordinates $i$ with $a_i \neq 0$. -/
@[expose]
def hammingWeight {k n : ℕ} (a : KTuple k n) : ℕ :=
  hammingNorm (coord a)

/-- Rational-valued Hamming weight $w_h(\mathbf{a}) \in \mathbb{Q}$ for use with
`weightSubgraph`. -/
@[expose]
def hammingWeightQ {k n : ℕ} (a : KTuple k n) : ℚ :=
  (hammingWeight a : ℚ)

lemma hammingWeight_eq_hammingNorm {k n : ℕ} (a : KTuple k n) :
    hammingWeight a = hammingNorm (coord a) :=
  rfl

lemma hammingWeight_def {k n : ℕ} (a : KTuple k n) :
    hammingWeight a = (Finset.univ.filter fun i : Fin n ↦ coord a i ≠ 0).card :=
  rfl

lemma hammingWeightQ_def {k n : ℕ} (a : KTuple k n) :
    hammingWeightQ a = (hammingWeight a : ℚ) :=
  rfl

lemma hammingWeight_le {k n : ℕ} (a : KTuple k n) : hammingWeight a ≤ n := by
  simpa [hammingWeight] using (hammingNorm_le_card_fintype (x := coord a))

@[simp]
lemma hammingWeight_zero (k n : ℕ) :
    hammingWeight (tupleOfFn fun _ : Fin n ↦ (0 : ZMod k)) = 0 := by
  simp [hammingWeight, hammingNorm_eq_zero, funext_iff]

lemma hammingWeight_eq_zero_iff {k n : ℕ} (a : KTuple k n) :
    hammingWeight a = 0 ↔ ∀ i : Fin n, coord a i = 0 := by
  simp [hammingWeight, hammingNorm_eq_zero, funext_iff]

lemma hammingWeight_eq_self_iff {k n : ℕ} (a : KTuple k n) :
    hammingWeight a = n ↔ ∀ i : Fin n, coord a i ≠ 0 := by
  rw [hammingWeight_def]
  simpa using (Finset.card_filter_eq_iff
    (p := fun i : Fin n ↦ coord a i ≠ 0) (s := Finset.univ))

/-- A $k$-ary $n$-tuple (`1 ≤ n`, `2 ≤ k`) has positive Hamming weight if and only if some entry is
non-zero, and has Hamming weight `< n` if and only if some entry is `0`. -/
lemma exists_coord_ne_zero_of_hammingWeight_pos {k n : ℕ} {a : KTuple k n}
    (hw : 0 < hammingWeight a) : ∃ i : Fin n, coord a i ≠ 0 := by
  by_contra hall
  push Not at hall
  rw [(hammingWeight_eq_zero_iff a).mpr hall] at hw
  omega

lemma exists_coord_eq_zero_of_hammingWeight_lt {k n : ℕ} {a : KTuple k n}
    (hw : hammingWeight a < n) : ∃ i : Fin n, coord a i = 0 := by
  by_contra hall
  push Not at hall
  rw [(hammingWeight_eq_self_iff a).mpr hall] at hw
  omega

lemma hammingWeight_updateCoord {k n : ℕ} (a : KTuple k n) (pos : Fin n) (x : ZMod k) :
    hammingWeight (updateCoord a pos x) + (if coord a pos ≠ 0 then 1 else 0) =
      hammingWeight a + (if x ≠ 0 then 1 else 0) := by
  classical
  have hsplit (b : KTuple k n) :
      hammingWeight b =
        (Finset.univ.erase pos |>.filter fun i : Fin n ↦ coord b i ≠ 0).card +
          (if coord b pos ≠ 0 then 1 else 0) := by
    rw [hammingWeight_def, ← Finset.insert_erase (Finset.mem_univ pos), Finset.filter_insert]
    split_ifs <;> simp [Finset.card_insert_of_notMem]
  have herase :
      (Finset.univ.erase pos |>.filter fun i : Fin n ↦ coord (updateCoord a pos x) i ≠ 0) =
        (Finset.univ.erase pos |>.filter fun i : Fin n ↦ coord a i ≠ 0) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
      and_congr_right_iff]
    intro hne
    simp [hne]
  rw [hsplit (updateCoord a pos x), hsplit a, herase]
  simp only [coord_updateCoord, ↓reduceIte]
  omega

end HammingWeight

section DigitSum

/-- Definition 2.2: the digit sum $w_s(\mathbf{a})$ of a $k$-ary
$n$-tuple `a`, computed as $\sum_{i=0}^{n-1} a_i \in \mathbb{N}$ with each $a_i \in \mathbb{Z}_k$
viewed as an integer in $[0, k - 1]$. -/
@[expose]
def digitSum {k n : ℕ} (a : KTuple k n) : ℕ :=
  ∑ i : Fin n, (coord a i).val

/-- Rational-valued digit sum $w_s(\mathbf{a}) \in \mathbb{Q}$ for use with `weightSubgraph`. -/
@[expose]
def digitSumQ {k n : ℕ} (a : KTuple k n) : ℚ :=
  (digitSum a : ℚ)

lemma digitSum_def {k n : ℕ} (a : KTuple k n) :
    digitSum a = ∑ i : Fin n, (coord a i).val :=
  rfl

lemma digitSumQ_def {k n : ℕ} (a : KTuple k n) :
    digitSumQ a = (digitSum a : ℚ) :=
  rfl

lemma digitSum_le {k n : ℕ} [NeZero k] (a : KTuple k n) :
    digitSum a ≤ n * (k - 1) := by
  calc digitSum a = ∑ i : Fin n, (coord a i).val := rfl
    _ ≤ ∑ _i : Fin n, (k - 1) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hlt := ZMod.val_lt (coord a i)
      omega
    _ = n * (k - 1) := by simp

@[simp]
lemma digitSum_zero (k n : ℕ) : digitSum (tupleOfFn fun _ : Fin n ↦ (0 : ZMod k)) = 0 := by
  simp [digitSum]

lemma digitSum_eq_zero_iff {k n : ℕ} (a : KTuple k n) :
    digitSum a = 0 ↔ ∀ i : Fin n, coord a i = 0 := by
  simp [digitSum, Finset.sum_eq_zero_iff, ZMod.val_eq_zero]

lemma digitSum_eq_mul_sub_one_iff {k n : ℕ} [NeZero k] (a : KTuple k n) :
    digitSum a = n * (k - 1) ↔ ∀ i : Fin n, (coord a i).val = k - 1 := by
  rw [digitSum]
  constructor
  · intro h i
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin n)), (coord a j).val ≤ k - 1 := fun j _ ↦ by
      have := ZMod.val_lt (coord a j); omega
    have hsum : ∑ j ∈ (Finset.univ : Finset (Fin n)), (coord a j).val =
        ∑ _j ∈ (Finset.univ : Finset (Fin n)), (k - 1) := by
      simpa using h
    exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum i (Finset.mem_univ i)
  · intro hall
    calc ∑ i : Fin n, (coord a i).val = ∑ _i : Fin n, (k - 1) :=
          Finset.sum_congr rfl fun i _ ↦ hall i
      _ = n * (k - 1) := by simp

/-- For a binary alphabet (`k = 2`), digit sum coincides with Hamming weight. -/
theorem digitSum_eq_hammingWeight_of_two {n : ℕ} (a : KTuple 2 n) :
    digitSum a = hammingWeight a := by
  rw [digitSum, hammingWeight_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlt := ZMod.val_lt (coord a i)
  split_ifs with hc
  · have hpos : 0 < (coord a i).val :=
      Nat.pos_of_ne_zero fun hv ↦ hc ((ZMod.val_eq_zero _).mp hv)
    omega
  · push Not at hc
    simp [hc]

lemma digitSum_updateCoord {k n : ℕ} (a : KTuple k n) (pos : Fin n) (x : ZMod k) :
    digitSum (updateCoord a pos x) + (coord a pos).val = digitSum a + x.val := by
  have hsplit (b : KTuple k n) :
      digitSum b = (∑ i ∈ Finset.univ.erase pos, (coord b i).val) + (coord b pos).val := by
    rw [digitSum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ pos), add_comm]
  have herase :
      ∑ i ∈ Finset.univ.erase pos, (coord (updateCoord a pos x) i).val =
        ∑ i ∈ Finset.univ.erase pos, (coord a i).val := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ pos := (Finset.mem_erase.mp hi).1
    simp [hne]
  rw [hsplit (updateCoord a pos x), hsplit a, herase]
  simp only [coord_updateCoord, ↓reduceIte]
  omega

end DigitSum

section Pseudoweight

/-- Definition 2.3, symbol weight $f : \mathbb{Z}_k \to
\mathbb{Q}$: $f(0) = k / 2$ and $f(a) = a$ (viewed in $[1, k - 1]$) for $a \neq 0$. -/
@[expose]
def pseudoSymbolWeight (k : ℕ) (a : ZMod k) : ℚ :=
  if a = 0 then (k : ℚ) / 2 else (a.val : ℚ)

/-- Doubled integer symbol pseudoweight $2 f(a) \in \mathbb{N}$: $k$ when $a = 0$ and $2 a$ when
$a \neq 0$. -/
@[expose]
def twoPseudoSymbolWeight (k : ℕ) (a : ZMod k) : ℕ :=
  if a = 0 then k else 2 * a.val

/-- Definition 2.3: the pseudoweight $w_p(\mathbf{a}) =
\sum_{i=0}^{n-1} f(a_i) \in \mathbb{Q}$ of a $k$-ary $n$-tuple `a`. -/
@[expose]
def pseudoWeight {k n : ℕ} (a : KTuple k n) : ℚ :=
  ∑ i : Fin n, pseudoSymbolWeight k (coord a i)

/-- Doubled integer pseudoweight $2 w_p(\mathbf{a}) \in \mathbb{N}$. -/
@[expose]
def twoPseudoWeight {k n : ℕ} (a : KTuple k n) : ℕ :=
  ∑ i : Fin n, twoPseudoSymbolWeight k (coord a i)

lemma pseudoSymbolWeight_def (k : ℕ) (a : ZMod k) :
    pseudoSymbolWeight k a = if a = 0 then (k : ℚ) / 2 else (a.val : ℚ) :=
  rfl

lemma twoPseudoSymbolWeight_def (k : ℕ) (a : ZMod k) :
    twoPseudoSymbolWeight k a = if a = 0 then k else 2 * a.val :=
  rfl

lemma pseudoWeight_def {k n : ℕ} (a : KTuple k n) :
    pseudoWeight a = ∑ i : Fin n, pseudoSymbolWeight k (coord a i) :=
  rfl

lemma twoPseudoWeight_def {k n : ℕ} (a : KTuple k n) :
    twoPseudoWeight a = ∑ i : Fin n, twoPseudoSymbolWeight k (coord a i) :=
  rfl

@[simp]
lemma pseudoSymbolWeight_zero (k : ℕ) : pseudoSymbolWeight k 0 = (k : ℚ) / 2 := by
  simp [pseudoSymbolWeight]

lemma pseudoSymbolWeight_of_ne_zero {k : ℕ} {a : ZMod k} (ha : a ≠ 0) :
    pseudoSymbolWeight k a = (a.val : ℚ) := by
  simp [pseudoSymbolWeight, ha]

lemma two_mul_pseudoSymbolWeight (k : ℕ) (a : ZMod k) :
    2 * pseudoSymbolWeight k a = (twoPseudoSymbolWeight k a : ℚ) := by
  unfold pseudoSymbolWeight twoPseudoSymbolWeight
  split_ifs <;> push_cast <;> ring

lemma two_mul_pseudoWeight {k n : ℕ} (a : KTuple k n) :
    2 * pseudoWeight a = (twoPseudoWeight a : ℚ) := by
  rw [pseudoWeight, twoPseudoWeight, Finset.mul_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ two_mul_pseudoSymbolWeight k (coord a i)

lemma one_le_pseudoSymbolWeight {k : ℕ} (hk : 2 ≤ k) (a : ZMod k) :
    (1 : ℚ) ≤ pseudoSymbolWeight k a := by
  have : NeZero k := ⟨by omega⟩
  unfold pseudoSymbolWeight
  split_ifs with ha
  · have hk2 : (2 : ℚ) ≤ (k : ℚ) := Nat.ofNat_le_cast.mpr hk
    linarith
  · have hpos : 1 ≤ a.val := Nat.one_le_iff_ne_zero.mpr fun hv ↦ ha ((ZMod.val_eq_zero a).mp hv)
    exact_mod_cast hpos

lemma pseudoSymbolWeight_le_sub_one {k : ℕ} (hk : 2 ≤ k) (a : ZMod k) :
    pseudoSymbolWeight k a ≤ (k : ℚ) - 1 := by
  have : NeZero k := ⟨by omega⟩
  unfold pseudoSymbolWeight
  split_ifs with ha
  · have hk2 : (2 : ℚ) ≤ (k : ℚ) := Nat.ofNat_le_cast.mpr hk
    linarith
  · have hlt : a.val ≤ k - 1 := Nat.le_pred_of_lt (ZMod.val_lt a)
    have hq : (a.val : ℚ) ≤ ((k - 1 : ℕ) : ℚ) := Nat.cast_le.mpr hlt
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hq
    exact hq

/-- For $k \ge 2$, every $k$-ary $n$-tuple has pseudoweight at least $n$. -/
theorem nat_le_pseudoWeight {k n : ℕ} (hk : 2 ≤ k) (a : KTuple k n) :
    (n : ℚ) ≤ pseudoWeight a := by
  calc (n : ℚ) = ∑ _i : Fin n, (1 : ℚ) := by simp
    _ ≤ ∑ i : Fin n, pseudoSymbolWeight k (coord a i) :=
      Finset.sum_le_sum fun i _ ↦ one_le_pseudoSymbolWeight hk (coord a i)
    _ = pseudoWeight a := rfl

/-- For $k \ge 2$, every $k$-ary $n$-tuple has pseudoweight at most $n(k - 1)$. -/
theorem pseudoWeight_le_mul_sub_one {k n : ℕ} (hk : 2 ≤ k) (a : KTuple k n) :
    pseudoWeight a ≤ (n : ℚ) * ((k : ℚ) - 1) := by
  calc pseudoWeight a = ∑ i : Fin n, pseudoSymbolWeight k (coord a i) := rfl
    _ ≤ ∑ _i : Fin n, ((k : ℚ) - 1) :=
      Finset.sum_le_sum fun i _ ↦ pseudoSymbolWeight_le_sub_one hk (coord a i)
    _ = (n : ℚ) * ((k : ℚ) - 1) := by simp [mul_sub]

lemma pseudoWeight_updateCoord {k n : ℕ} (a : KTuple k n) (pos : Fin n) (x : ZMod k) :
    pseudoWeight (updateCoord a pos x) + pseudoSymbolWeight k (coord a pos) =
      pseudoWeight a + pseudoSymbolWeight k x := by
  have hsplit (b : KTuple k n) :
      pseudoWeight b =
        (∑ i ∈ Finset.univ.erase pos, pseudoSymbolWeight k (coord b i)) +
          pseudoSymbolWeight k (coord b pos) := by
    rw [pseudoWeight, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ pos), add_comm]
  have herase :
      ∑ i ∈ Finset.univ.erase pos, pseudoSymbolWeight k (coord (updateCoord a pos x) i) =
        ∑ i ∈ Finset.univ.erase pos, pseudoSymbolWeight k (coord a i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ pos := (Finset.mem_erase.mp hi).1
    simp [hne]
  rw [hsplit (updateCoord a pos x), hsplit a, herase]
  simp only [coord_updateCoord, ↓reduceIte]
  ring

/-- When $k$ is odd ($k \ge 3$), the symbol pseudoweight map $f : \mathbb{Z}_k \to \mathbb{Q}$ is
injective. -/
theorem pseudoSymbolWeight_inj_of_odd {k : ℕ} (hk : 2 < k) (hodd : Odd k) :
    Function.Injective (pseudoSymbolWeight k) := by
  have : NeZero k := ⟨by omega⟩
  intro x y hxy
  have h2 : twoPseudoSymbolWeight k x = twoPseudoSymbolWeight k y := by
    have hq : (twoPseudoSymbolWeight k x : ℚ) = (twoPseudoSymbolWeight k y : ℚ) := by
      rw [← two_mul_pseudoSymbolWeight, ← two_mul_pseudoSymbolWeight, hxy]
    exact Nat.cast_injective hq
  unfold twoPseudoSymbolWeight at h2
  rcases hodd with ⟨m, rfl⟩
  split_ifs at h2 with hx hy hy
  · rw [hx, hy]
  · omega
  · omega
  · exact ZMod.val_injective _ (by omega)

/-- When $k$ is even ($k \ge 2$), $f(x) = f(y)$ holds if and only if either $x = y$ or both $x$ and
$y$ belong to $\{0, k / 2\}$. -/
theorem pseudoSymbolWeight_eq_iff_of_even {k : ℕ} (hk : 2 ≤ k) (heven : Even k) (x y : ZMod k) :
    pseudoSymbolWeight k x = pseudoSymbolWeight k y ↔
      x = y ∨ ((x = 0 ∨ x.val = k / 2) ∧ (y = 0 ∨ y.val = k / 2)) := by
  have : NeZero k := ⟨by omega⟩
  constructor
  · intro hxy
    have h2 : twoPseudoSymbolWeight k x = twoPseudoSymbolWeight k y := by
      have hq : (twoPseudoSymbolWeight k x : ℚ) = (twoPseudoSymbolWeight k y : ℚ) := by
        rw [← two_mul_pseudoSymbolWeight, ← two_mul_pseudoSymbolWeight, hxy]
      exact Nat.cast_injective hq
    unfold twoPseudoSymbolWeight at h2
    rcases heven with ⟨m, rfl⟩
    split_ifs at h2 with hx hy hy
    · exact .inl (hx.trans hy.symm)
    · exact .inr ⟨.inl hx, .inr (by omega)⟩
    · exact .inr ⟨.inr (by omega), .inl hy⟩
    · exact .inl (ZMod.val_injective _ (by omega))
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · have hf (z : ZMod k) (hz : z = 0 ∨ z.val = k / 2) :
          pseudoSymbolWeight k z = (k : ℚ) / 2 := by
        rcases hz with rfl | hval
        · exact pseudoSymbolWeight_zero k
        · by_cases hz0 : z = 0
          · rw [hz0, pseudoSymbolWeight_zero]
          · rw [pseudoSymbolWeight_of_ne_zero hz0, hval]
            rcases heven with ⟨m, rfl⟩
            have hdiv : (m + m) / 2 = m := by omega
            rw [hdiv]
            push_cast
            ring
      rw [hf x hx, hf y hy]

end Pseudoweight

section PermutationAgnosticAndOneChange

/-- Definition 2.4: a weight function $w : \mathbb{Z}_k^n \to \mathbb{Q}$ is
*permutation-agnostic* if $w(\mathbf{a}) = w(\mathbf{a} \circ \sigma)$ for every permutation
$\sigma$ of the $n$ coordinates. -/
@[expose]
def IsPermutationAgnostic {k n : ℕ} (w : KTuple k n → ℚ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (a : KTuple k n), w (tupleOfFn (coord a ∘ σ)) = w a

lemma IsPermutationAgnostic.cyclicShift {k n : ℕ} (hn : 1 ≤ n) {w : KTuple k n → ℚ}
    (hw : IsPermutationAgnostic w) (a : KTuple k n) :
    w (cyclicShift a) = w a := by
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i ↦ ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
      invFun := fun i ↦ ⟨(i.1 + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i ↦ by
        ext
        dsimp
        have h : (i.1 + 1 + (n - 1)) % n = (i.1 + n) % n := by congr 1; omega
        rw [Nat.mod_add_mod, h, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      right_inv := fun i ↦ by
        ext
        dsimp
        have h : (i.1 + (n - 1) + 1) % n = (i.1 + n) % n := by congr 1; omega
        rw [Nat.mod_add_mod, h, Nat.add_mod_right, Nat.mod_eq_of_lt i.2] }
  have hcyc : Papers.arxiv_2607_22350.cyclicShift a = tupleOfFn (coord a ∘ σ) := by
    ext i
    simp [σ, coord_cyclicShift hn]
  change w (Papers.arxiv_2607_22350.cyclicShift a) = w a
  rw [hcyc]
  exact hw σ a

/-- Hamming weight `hammingWeightQ` is permutation-agnostic. -/
theorem isPermutationAgnostic_hammingWeightQ (k n : ℕ) :
    IsPermutationAgnostic (hammingWeightQ (k := k) (n := n)) := by
  intro σ a
  simp only [hammingWeightQ, hammingWeight_def, Nat.cast_inj]
  refine Finset.card_bij (fun i _ ↦ σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      coord_tupleOfFn] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact σ.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp [hj]

lemma hammingWeight_cyclicShift {k n : ℕ} (hn : 1 ≤ n) (a : KTuple k n) :
    hammingWeight (cyclicShift a) = hammingWeight a := by
  have h := (isPermutationAgnostic_hammingWeightQ k n).cyclicShift hn a
  simpa [hammingWeightQ] using h

/-- Digit sum `digitSumQ` is permutation-agnostic. -/
theorem isPermutationAgnostic_digitSumQ (k n : ℕ) :
    IsPermutationAgnostic (digitSumQ (k := k) (n := n)) := by
  intro σ a
  simp only [digitSumQ, digitSum, Nat.cast_inj, coord_tupleOfFn, Function.comp_apply]
  exact Equiv.sum_comp σ fun i : Fin n ↦ (coord a i).val

lemma digitSum_cyclicShift {k n : ℕ} (hn : 1 ≤ n) (a : KTuple k n) :
    digitSum (cyclicShift a) = digitSum a := by
  have h := (isPermutationAgnostic_digitSumQ k n).cyclicShift hn a
  simpa [digitSumQ] using h

/-- Pseudoweight `pseudoWeight` is permutation-agnostic. -/
theorem isPermutationAgnostic_pseudoWeight (k n : ℕ) :
    IsPermutationAgnostic (pseudoWeight (k := k) (n := n)) := by
  intro σ a
  simp only [pseudoWeight, coord_tupleOfFn, Function.comp_apply]
  exact Equiv.sum_comp σ fun i : Fin n ↦ pseudoSymbolWeight k (coord a i)

lemma pseudoWeight_cyclicShift {k n : ℕ} (hn : 1 ≤ n) (a : KTuple k n) :
    pseudoWeight (cyclicShift a) = pseudoWeight a :=
  (isPermutationAgnostic_pseudoWeight k n).cyclicShift hn a

/-- Generalized single-coordinate transition lemma: in $W_k^{r,s}(n-1)$ ($n \ge 2$) for any
permutation-agnostic weight function `w`, if two edges `a` and `b` both have weights in `[r, s]`
and agree at every coordinate except possibly `pos`, then there is a directed path from `a` to
`b` in $W_k^{r,s}(n-1)$. -/
theorem edgeReachable_of_differ_at_most_one {k n : ℕ} (hn : 2 ≤ n) (w : KTuple k n → ℚ)
    (hw : IsPermutationAgnostic w) (r s : ℚ) {a b : KTuple k n}
    (ha_lo : r ≤ w a) (ha_hi : w a ≤ s) (hb_lo : r ≤ w b) (hb_hi : w b ≤ s)
    (pos : Fin n) (hdiff : ∀ i : Fin n, i ≠ pos → coord a i = coord b i) :
    EdgeReachable (weightSubgraph hn w r s) hn a b := by
  let H := weightSubgraph hn w r s
  have hshift := hw.cyclicShift (by omega)
  have hiter_w (m : ℕ) (x : KTuple k n) : w (cyclicShift^[m] x) = w x := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', hshift, ih]
  let a' := cyclicShift^[pos.1] a
  let b' := cyclicShift^[pos.1 + 1] b
  have hwa' : w a' = w a := hiter_w pos.1 a
  have hwb' : w b' = w b := hiter_w (pos.1 + 1) b
  have hadj_a' : H.Adj (tupleSrc hn a') (tupleDst hn a') := by
    rw [weightSubgraph_adj_tupleSrc_tupleDst_iff, hwa']
    exact ⟨ha_lo, ha_hi⟩
  have hadj_b' : H.Adj (tupleSrc hn b') (tupleDst hn b') := by
    rw [weightSubgraph_adj_tupleSrc_tupleDst_iff, hwb']
    exact ⟨hb_lo, hb_hi⟩
  have hdst_src : tupleDst hn a' = tupleSrc hn b' := by
    ext i
    rw [coord_tupleDst, coord_tupleSrc]
    have hca : coord a' ⟨i.1 + 1, by have := i.2; omega⟩ =
        coord a ⟨(i.1 + 1 + pos.1) % n, Nat.mod_lt _ (by omega)⟩ :=
      coord_iterate_cyclicShift (by omega) pos.1 a ⟨i.1 + 1, by have := i.2; omega⟩
    have hcb : coord b' ⟨i.1, by have := i.2; omega⟩ =
        coord b ⟨(i.1 + (pos.1 + 1)) % n, Nat.mod_lt _ (by omega)⟩ :=
      coord_iterate_cyclicShift (by omega) (pos.1 + 1) b ⟨i.1, by have := i.2; omega⟩
    rw [hca, hcb]
    have hidx_eq : (i.1 + 1 + pos.1) % n = (i.1 + (pos.1 + 1)) % n := by congr 1; omega
    have hfin_eq :
        (⟨(i.1 + 1 + pos.1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨(i.1 + (pos.1 + 1)) % n, Nat.mod_lt _ (by omega)⟩ := by
      ext; exact hidx_eq
    rw [hfin_eq]
    apply hdiff
    intro hcontra
    have hval : (i.1 + (pos.1 + 1)) % n = pos.1 := congrArg Fin.val hcontra
    have hlt : i.1 + 1 < n := by have := i.2; omega
    have hmod : (pos.1 + (i.1 + 1)) % n = pos.1 := by
      have : pos.1 + (i.1 + 1) = i.1 + (pos.1 + 1) := by omega
      rw [this, hval]
    have hzero : (i.1 + 1) % n = 0 := by
      have hsub := congrArg (fun x ↦ (x + (n - pos.1)) % n) hmod
      have h1 : (pos.1 + (i.1 + 1) + (n - pos.1)) % n = (i.1 + 1) % n := by
        have : pos.1 + (i.1 + 1) + (n - pos.1) = (i.1 + 1) + n := by omega
        rw [this, Nat.add_mod_right]
      have h2 : (pos.1 + (n - pos.1)) % n = 0 := by
        have : pos.1 + (n - pos.1) = n := by omega
        rw [this, Nat.mod_self]
      rw [Nat.mod_add_mod, h1, h2] at hsub
      exact hsub
    rw [Nat.mod_eq_of_lt hlt] at hzero
    omega
  have h1 : EdgeReachable H hn a a' :=
    edgeReachable_iterate_cyclicShift hn w hshift r s ha_lo ha_hi pos.1
  have h2 : EdgeReachable H hn a' b' :=
    .of_tupleDst_eq_tupleSrc hdst_src
  have h3 : EdgeReachable H hn b' b := by
    have hrem := edgeReachable_iterate_cyclicShift hn w hshift r s
      (hwb' ▸ hb_lo) (hwb' ▸ hb_hi) (n - (pos.1 + 1))
    have hcyc_eq : cyclicShift^[n - (pos.1 + 1)] b' = b := by
      have hsum : n - (pos.1 + 1) + (pos.1 + 1) = n := by omega
      calc cyclicShift^[n - (pos.1 + 1)] (cyclicShift^[pos.1 + 1] b)
          = cyclicShift^[n - (pos.1 + 1) + (pos.1 + 1)] b :=
            (Function.iterate_add_apply cyclicShift _ _ b).symm
        _ = cyclicShift^[n] b := by rw [hsum]
        _ = b := iterate_cyclicShift_self (by omega) b
    rwa [hcyc_eq] at hrem
  exact (h1.trans hadj_a' h2).trans hadj_b' h3

/-- Lemma 2.1: for $n \ge 2$, $r \le s \in \mathbb{Q}$, and any
permutation-agnostic weight function $w : \mathbb{Z}_k^n \to \mathbb{Q}$, if $\mathbf{a}$ and
$\mathbf{b}$ are $n$-tuples with $w(\mathbf{a}) = r$ and $w(\mathbf{b}) = s$ that differ in a
single position, then there are directed paths from $\mathbf{a}$ to $\mathbf{b}$ and from
$\mathbf{b}$ to $\mathbf{a}$ in $W_k^{r,s}(n-1)$. -/
theorem lemma_one_change {k n : ℕ} (hn : 2 ≤ n) (w : KTuple k n → ℚ)
    (hw : IsPermutationAgnostic w) {r s : ℚ} (hrs : r ≤ s) {a b : KTuple k n}
    (hwa : w a = r) (hwb : w b = s)
    (pos : Fin n) (hdiff : ∀ i : Fin n, i ≠ pos → coord a i = coord b i) :
    EdgeReachable (weightSubgraph hn w r s) hn a b ∧
      EdgeReachable (weightSubgraph hn w r s) hn b a := by
  refine ⟨?_, ?_⟩
  · exact edgeReachable_of_differ_at_most_one hn w hw r s
      (hwa ▸ le_rfl) (hwa ▸ hrs) (hwb ▸ hrs) (hwb ▸ le_rfl) pos hdiff
  · exact edgeReachable_of_differ_at_most_one hn w hw r s
      (hwb ▸ hrs) (hwb ▸ le_rfl) (hwa ▸ le_rfl) (hwa ▸ hrs) pos fun i hi ↦ (hdiff i hi).symm

end PermutationAgnosticAndOneChange

end Papers.arxiv_2607_22350
