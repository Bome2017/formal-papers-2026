module

public import PaperLib.Combinatorics.Enumerative.Delannoy
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Delannoy--Steinhaus Triangles: Definitions, Delannoy Entry Formula, and Parity

Formalizes Section 2 of Hacène Belbachir and Randa Ouchene, *Delannoy--Steinhaus triangles over
$\mathbb{Z}/2\mathbb{Z}$: weight spectrum, balanced triangles, and extremal values*
(`main.tex`):

1. **Triangular Delannoy array and oddness (`delannoyTri`, `odd_delannoyTri`)**: defines
   $d_{i,k} = D_{i-k,k}$ for $0 \le k \le i$ (and $0$ for $k > i$), establishes the closed form,
   boundary evaluations, Pascal--Delannoy recurrence, and proves that every $d_{i,k}$
   ($0 \le k \le i$) is odd.
2. **Delannoy--Steinhaus triangles (`TriangleIndex`, `entry`, `triangle`)**: models the valid
   triangular positions $(i, j)$ with $i + j < n$, defines the Delannoy--Steinhaus triangle $D(X)$
   over an arbitrary additive commutative monoid (specializing to $\mathbb{Z}/m\mathbb{Z}$), and
   proves the linear entry expansion $a_{i,j} = \sum_{k=0}^{i} d_{i,k} a_{0,j+k}$.
3. **Binary weight, balance, and benchmark (`triangleWeight`, `weight`, `IsBalanced`,
   `exampleSeq`)**: defines the weight $|D(X)|$ and balancedness of binary triangles and verifies
   the paper's $n = 5$ example $X = (1, 0, 1, 1, 0)$ of weight $8$.

## Main declarations

- `Papers.arxiv_2608_17606.delannoyTri`, `delannoyTri_def`, `delannoyTri_of_le`,
  `delannoyTri_of_gt`, `delannoyTri_zero_right`, `delannoyTri_self`, `delannoyTri_eq_sum`,
  `delannoyTri_add_two_succ`, `odd_delannoyNumber`, `odd_delannoyTri`,
  `delannoyTri_cast_zmod_two`.
- `Papers.arxiv_2608_17606.TriangleIndex`, `card_triangleIndex`,
  `card_triangleIndex_eq_choose`.
- `Papers.arxiv_2608_17606.entry`, `entry_def`, `entry_zero`, `entry_one`,
  `entry_add_two`, `entry_eq_of_one_le`, `triangle`, `triangle_def`, `triangle_apply`,
  `entry_eq_sum_delannoyTri_nsmul`, `entry_eq_sum_delannoyTri`,
  `triangle_apply_eq_sum_delannoyTri`.
- `Papers.arxiv_2608_17606.triangleWeight`, `triangleWeight_def`, `weight`, `weight_def`,
  `IsBalanced`, `isBalanced_def`, `isBalanced_iff_two_mul_triangleWeight`,
  `isBalanced_iff_four_mul_triangleWeight`, `exampleSeq`, `weight_exampleSeq`.

## Source correspondence

- `main.tex`, Section 2:
  - Equation (1): `delannoyTri`, `delannoyTri_eq_sum`.
  - Lemma 2.1: `odd_delannoyNumber`, `odd_delannoyTri`.
  - Example 2.2: `exampleSeq`, `entry_exampleSeq_row_zero`,
    `entry_exampleSeq_row_one`, `entry_exampleSeq_row_two`, `entry_exampleSeq_row_three`,
    `entry_exampleSeq_row_four`, `weight_exampleSeq`.
  - Proposition 2.3, Equation (2): `entry_eq_sum_delannoyTri`,
    `triangle_apply_eq_sum_delannoyTri`.
-/

@[expose] public section

namespace Papers.arxiv_2608_17606

/-! ### Triangular Delannoy array and oddness -/

/-- The Delannoy number `D(u, v)` counting lattice paths from `(0, 0)` to `(u, v)` with steps
`(1, 0)`, `(0, 1)`, and `(1, 1)`. -/
def delannoyNumber (u v : ℕ) : ℕ :=
  ∑ l ∈ Finset.range (min u v + 1), u.choose l * v.choose l * 2 ^ l

/-- Definitional unfolding lemma for `delannoyNumber`. -/
theorem delannoyNumber_def (u v : ℕ) :
    delannoyNumber u v =
      ∑ l ∈ Finset.range (min u v + 1), u.choose l * v.choose l * 2 ^ l :=
  rfl

@[simp, grind =]
theorem delannoyNumber_zero_left (v : ℕ) : delannoyNumber 0 v = 1 := by
  simp [delannoyNumber_def]

@[simp, grind =]
theorem delannoyNumber_zero_right (u : ℕ) : delannoyNumber u 0 = 1 := by
  simp [delannoyNumber_def]

private lemma delannoyNumber_eq_sum_range {u v N : ℕ} (hN : min u v ≤ N) :
    delannoyNumber u v = ∑ l ∈ Finset.range (N + 1), u.choose l * v.choose l * 2 ^ l := by
  rw [delannoyNumber_def]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun l _ hl ↦ ?_
  rw [Finset.mem_range, not_lt] at hl
  by_cases hu : u < l
  · simp [Nat.choose_eq_zero_of_lt hu]
  · have hv : v < l := by omega
    simp [Nat.choose_eq_zero_of_lt hv]

/-- Recurrence relation for Delannoy numbers. -/
theorem delannoyNumber_succ_succ (u v : ℕ) :
    delannoyNumber (u + 1) (v + 1) =
      delannoyNumber u (v + 1) + delannoyNumber (u + 1) v + delannoyNumber u v := by
  let N := u + v + 2
  have h1 : min (u + 1) (v + 1) ≤ N := by omega
  have h2 : min u (v + 1) ≤ N := by omega
  have h3 : min (u + 1) v ≤ N := by omega
  have h4 : min u v ≤ N := by omega
  rw [delannoyNumber_eq_sum_range h1, delannoyNumber_eq_sum_range h2,
    delannoyNumber_eq_sum_range h3, delannoyNumber_eq_sum_range h4]
  let T : ℕ → ℕ := fun l ↦ u.choose l * v.choose l * 2 ^ l
  have hstep : ∀ l : ℕ,
      (u + 1).choose (l + 1) * (v + 1).choose (l + 1) * 2 ^ (l + 1) + 2 * T (l + 1) =
        (u.choose (l + 1) * (v + 1).choose (l + 1) +
          (u + 1).choose (l + 1) * v.choose (l + 1) +
          u.choose (l + 1) * v.choose (l + 1)) * 2 ^ (l + 1) + 2 * T l := by
    intro l
    dsimp only [T]
    rw [Nat.choose_succ_succ u l, Nat.choose_succ_succ v l, pow_succ']
    ring
  have hsum_step :
      ∑ l ∈ Finset.range N,
          ((u + 1).choose (l + 1) * (v + 1).choose (l + 1) * 2 ^ (l + 1) + 2 * T (l + 1)) =
        ∑ l ∈ Finset.range N,
          ((u.choose (l + 1) * (v + 1).choose (l + 1) +
            (u + 1).choose (l + 1) * v.choose (l + 1) +
            u.choose (l + 1) * v.choose (l + 1)) * 2 ^ (l + 1) + 2 * T l) :=
    Finset.sum_congr rfl fun l _ ↦ hstep l
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_step
  have hTN : T N = 0 := by
    dsimp only [T, N]
    rw [Nat.choose_eq_zero_of_lt (by omega : u < u + v + 2), zero_mul, zero_mul]
  have hT0 : T 0 = 1 := by simp [T]
  have hT_shift : ∑ l ∈ Finset.range N, T (l + 1) + 1 = ∑ l ∈ Finset.range N, T l := by
    have hA := Finset.sum_range_succ' T N
    have hB := Finset.sum_range_succ T N
    rw [hT0] at hA
    rw [hTN, add_zero] at hB
    rw [← hA, hB]
  rw [Finset.sum_range_succ' (fun l ↦ (u + 1).choose l * (v + 1).choose l * 2 ^ l) N,
    Finset.sum_range_succ' (fun l ↦ u.choose l * (v + 1).choose l * 2 ^ l) N,
    Finset.sum_range_succ' (fun l ↦ (u + 1).choose l * v.choose l * 2 ^ l) N,
    Finset.sum_range_succ' (fun l ↦ u.choose l * v.choose l * 2 ^ l) N]
  simp only [Nat.choose_zero_right, pow_zero, mul_one]
  simp only [add_mul, Finset.sum_add_distrib] at hsum_step
  omega

/-- Triangular Delannoy coefficient `d_{i, k} = D_{i - k, k}` for `k ≤ i`, extended by `0` when
`i < k`. -/
def delannoyTri (i k : ℕ) : ℕ :=
  if k ≤ i then delannoyNumber (i - k) k else 0

/-- Definitional unfolding lemma for `delannoyTri`. -/
theorem delannoyTri_def (i k : ℕ) :
    delannoyTri i k = if k ≤ i then delannoyNumber (i - k) k else 0 :=
  rfl

/-- Reduction of `delannoyTri i k` to `delannoyNumber (i - k) k` when `k ≤ i`. -/
theorem delannoyTri_of_le {i k : ℕ} (hk : k ≤ i) :
    delannoyTri i k = delannoyNumber (i - k) k := by
  simp [delannoyTri_def, hk]

@[simp, grind =]
theorem delannoyTri_of_gt {i k : ℕ} (hk : i < k) : delannoyTri i k = 0 := by
  simp [delannoyTri_def, Nat.not_le.mpr hk]

@[simp, grind =]
theorem delannoyTri_zero_right (i : ℕ) : delannoyTri i 0 = 1 := by
  simp [delannoyTri_of_le (Nat.zero_le i)]

@[simp, grind =]
theorem delannoyTri_self (i : ℕ) : delannoyTri i i = 1 := by
  simp [delannoyTri_of_le le_rfl]

/-- Explicit binomial closed form for `delannoyTri i k` (`k ≤ i`). -/
theorem delannoyTri_eq_sum {i k : ℕ} (hk : k ≤ i) :
    delannoyTri i k =
      ∑ l ∈ Finset.range (min k (i - k) + 1), k.choose l * (i - k).choose l * 2 ^ l := by
  rw [delannoyTri_of_le hk, delannoyNumber_def, min_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Delannoy recurrence for `delannoyTri (i + 2) k` when `1 ≤ k`, using the zero-extension
convention outside `0 ≤ k ≤ r`. -/
theorem delannoyTri_add_two_succ (i : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    delannoyTri (i + 2) k =
      delannoyTri (i + 1) k + delannoyTri (i + 1) (k - 1) + delannoyTri i (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  rcases lt_trichotomy (m + 1) (i + 2) with hlt | heq | hgt
  · have hm1 : m + 1 ≤ i + 1 := by omega
    have hm0 : m ≤ i := by omega
    rw [delannoyTri_of_le hlt.le, delannoyTri_of_le hm1,
      delannoyTri_of_le (Nat.le_succ_of_le hm0), delannoyTri_of_le hm0,
      show i + 2 - (m + 1) = (i + 1 - (m + 1)) + 1 by omega,
      show i + 1 - m = (i + 1 - (m + 1)) + 1 by omega,
      show i - m = i + 1 - (m + 1) by omega,
      delannoyNumber_succ_succ]
  · have hmk : m = i + 1 := by omega
    subst hmk
    simp
  · have h1 : i + 1 < m + 1 := by omega
    have h2 : i + 1 < m := by omega
    have h3 : i < m := by omega
    rw [delannoyTri_of_gt hgt, delannoyTri_of_gt h1, delannoyTri_of_gt h2, delannoyTri_of_gt h3]

/-- Every Delannoy number `delannoyNumber u v` is odd. -/
theorem odd_delannoyNumber (u v : ℕ) : Odd (delannoyNumber u v) := by
  rw [delannoyNumber_def, Finset.sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, mul_one]
  refine Even.add_odd ?_ odd_one
  refine Finset.even_sum _ fun l _ ↦ ?_
  rw [pow_succ']
  exact (even_two_mul _).mul_left _

/-- For every `i` and `k ≤ i`, the triangular Delannoy coefficient `delannoyTri i k` is odd. -/
theorem odd_delannoyTri {i k : ℕ} (hk : k ≤ i) : Odd (delannoyTri i k) := by
  rw [delannoyTri_of_le hk]
  exact odd_delannoyNumber (i - k) k

/-- Over `ZMod 2`, every triangular Delannoy coefficient `delannoyTri i k` (`k ≤ i`) equals `1`. -/
@[simp, grind =]
theorem delannoyTri_cast_zmod_two {i k : ℕ} (hk : k ≤ i) : (delannoyTri i k : ZMod 2) = 1 :=
  ZMod.natCast_eq_one_iff_odd.mpr (odd_delannoyTri hk)

/-! ### Triangle indices and Delannoy--Steinhaus triangles -/

/-- Valid entry indices `(i, j)` of a Delannoy--Steinhaus triangle generated by a sequence of
length `n`, satisfying `0 ≤ i ≤ n - 1` and `0 ≤ j ≤ n - i - 1` (`i + j < n`). -/
abbrev TriangleIndex (n : ℕ) : Type :=
  { p : Fin n × Fin n // (p.1 : ℕ) + (p.2 : ℕ) < n }

private def triangleIndexEquivSigma (n : ℕ) :
    TriangleIndex n ≃ Σ i : Fin n, Fin (n - i.1) where
  toFun p := ⟨p.1.1, ⟨p.1.2.1, by have := p.2; omega⟩⟩
  invFun q := ⟨(q.1, ⟨q.2.1, by have := q.1.isLt; have := q.2.isLt; omega⟩), by
    have hq1 : q.1.1 < n := q.1.isLt
    have hq2 : q.2.1 < n - q.1.1 := q.2.isLt
    change q.1.1 + q.2.1 < n
    omega⟩
  left_inv p := by ext <;> rfl
  right_inv q := by rcases q with ⟨i, j⟩; rfl

private lemma sum_range_succ_eq_div_two (n : ℕ) :
    ∑ i ∈ Finset.range n, (i + 1) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
    obtain ⟨m, hm⟩ := even_iff_two_dvd.mp heven
    have hcalc : (k + 1) * (k + 1 + 1) = 2 * (m + k + 1) := by
      calc (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
        _ = 2 * m + 2 * (k + 1) := by rw [hm]
        _ = 2 * (m + k + 1) := by ring
    rw [hm, hcalc]
    simp only [Nat.mul_div_right _ (by decide : 0 < 2)]
    omega

/-- The number of entries in an `n`-row Delannoy--Steinhaus triangle is `n * (n + 1) / 2`. -/
theorem card_triangleIndex (n : ℕ) : Fintype.card (TriangleIndex n) = n * (n + 1) / 2 := by
  rw [Fintype.card_congr (triangleIndexEquivSigma n), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ n - i) n]
  have hsum : ∑ i ∈ Finset.range n, (n - i) = ∑ i ∈ Finset.range n, (i + 1) := by
    rw [← Finset.sum_range_reflect (fun i ↦ i + 1) n]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i < n := Finset.mem_range.mp hi
    omega
  rw [hsum, sum_range_succ_eq_div_two]

/-- The number of entries in an `n`-row Delannoy--Steinhaus triangle equals `(n + 1).choose 2`. -/
theorem card_triangleIndex_eq_choose (n : ℕ) :
    Fintype.card (TriangleIndex n) = (n + 1).choose 2 := by
  rw [card_triangleIndex, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]

/-- Entry `(i, j)` of the Delannoy--Steinhaus triangle `D(X)` generated by `X : Fin n → M`,
defined for `i + j < n` and extended by `0` outside the triangle. -/
def entry {n : ℕ} {M : Type*} [AddCommMonoid M] (X : Fin n → M) : ℕ → ℕ → M
  | 0, j => if hj : j < n then X ⟨j, hj⟩ else 0
  | 1, j => if hj : j + 1 < n then X ⟨j, Nat.lt_of_succ_lt hj⟩ + X ⟨j + 1, hj⟩ else 0
  | i + 2, j =>
      if _ : i + 2 + j < n then
        entry X (i + 1) j + entry X (i + 1) (j + 1) + entry X i (j + 1)
      else 0

/-- Definitional unfolding lemma for `entry`. -/
theorem entry_def {n : ℕ} {M : Type*} [AddCommMonoid M] (X : Fin n → M) (i j : ℕ) :
    entry X i j =
      match i with
      | 0 => if hj : j < n then X ⟨j, hj⟩ else 0
      | 1 => if hj : j + 1 < n then X ⟨j, Nat.lt_of_succ_lt hj⟩ + X ⟨j + 1, hj⟩ else 0
      | i' + 2 =>
          if _ : i' + 2 + j < n then
            entry X (i' + 1) j + entry X (i' + 1) (j + 1) + entry X i' (j + 1)
          else 0 := by
  cases i with
  | zero => rfl
  | succ i' => cases i' <;> rfl

@[simp, grind =]
theorem entry_zero {n : ℕ} {M : Type*} [AddCommMonoid M] (X : Fin n → M)
    {j : ℕ} (hj : j < n) : entry X 0 j = X ⟨j, hj⟩ := by
  simp [entry_def, hj]

@[simp, grind =]
theorem entry_one {n : ℕ} {M : Type*} [AddCommMonoid M] (X : Fin n → M)
    {j : ℕ} (hj : j + 1 < n) :
    entry X 1 j = X ⟨j, Nat.lt_of_succ_lt hj⟩ + X ⟨j + 1, hj⟩ := by
  simp [entry_def, hj]

@[simp, grind =]
theorem entry_add_two {n : ℕ} {M : Type*} [AddCommMonoid M] (X : Fin n → M)
    {i j : ℕ} (hij : i + 2 + j < n) :
    entry X (i + 2) j = entry X (i + 1) j + entry X (i + 1) (j + 1) + entry X i (j + 1) := by
  rw [entry_def]
  dsimp only
  split_ifs
  rfl

/-- Index-shifted recurrence `a_{i+1, j} = a_{i, j} + a_{i, j+1} + a_{i-1, j+1}` for `1 ≤ i`
and `i + 1 + j < n`. -/
theorem entry_eq_of_one_le {n : ℕ} {M : Type*} [AddCommMonoid M] (X : Fin n → M)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i + 1 + j < n) :
    entry X (i + 1) j = entry X i j + entry X i (j + 1) + entry X (i - 1) (j + 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact entry_add_two X hij

/-- The Delannoy--Steinhaus triangle `D(X)` indexed by valid triangular coordinates
`TriangleIndex n`. -/
def triangle {n : ℕ} {M : Type*} [AddCommMonoid M] (X : Fin n → M) : TriangleIndex n → M :=
  fun p ↦ entry X p.1.1 p.1.2

/-- Definitional unfolding lemma for `triangle`. -/
theorem triangle_def {n : ℕ} {M : Type*} [AddCommMonoid M] (X : Fin n → M) :
    triangle X = fun p ↦ entry X p.1.1 p.1.2 :=
  rfl

@[simp, grind =]
theorem triangle_apply {n : ℕ} {M : Type*} [AddCommMonoid M] (X : Fin n → M)
    (p : TriangleIndex n) : triangle X p = entry X p.1.1 p.1.2 :=
  rfl

/-- General additive-monoid form of the Delannoy entry expansion: every entry `a_{i, j}` equals
`∑ k : Fin (i + 1), delannoyTri i k.1 • X ⟨j + k.1, ...⟩`. -/
theorem entry_eq_sum_delannoyTri_nsmul {n : ℕ} {M : Type*} [AddCommMonoid M]
    (X : Fin n → M) :
    ∀ {i j : ℕ} (hij : i + j < n),
      entry X i j =
        ∑ k : Fin (i + 1), delannoyTri i k.1 • X ⟨j + k.1, by have hk := k.isLt; omega⟩
  | 0, j, hij => by
    rw [entry_zero X (by omega), Fin.sum_univ_one]
    simp
  | 1, j, hij => by
    rw [entry_one X (by omega), Fin.sum_univ_two]
    simp
  | i + 2, j, hij => by
    have ih1 := entry_eq_sum_delannoyTri_nsmul X (i := i + 1) (j := j) (by omega)
    have ih2 := entry_eq_sum_delannoyTri_nsmul X (i := i + 1) (j := j + 1) (by omega)
    have ih0 := entry_eq_sum_delannoyTri_nsmul X (i := i) (j := j + 1) (by omega)
    rw [entry_add_two X hij, ih1, ih2, ih0]
    have h1 :
        (∑ k : Fin (i + 2),
          delannoyTri (i + 1) k.1 • X ⟨j + k.1, by have hk := k.isLt; omega⟩) =
          ∑ k : Fin (i + 3),
            delannoyTri (i + 1) k.1 • X ⟨j + k.1, by have hk := k.isLt; omega⟩ := by
      rw [Fin.sum_univ_castSucc (n := i + 2)
        (fun k : Fin (i + 3) ↦
          delannoyTri (i + 1) k.1 • X ⟨j + k.1, by have hk := k.isLt; omega⟩)]
      simp
    have h2 :
        (∑ k : Fin (i + 2),
          delannoyTri (i + 1) k.1 • X ⟨j + 1 + k.1, by have hk := k.isLt; omega⟩) =
          ∑ k : Fin (i + 3),
            (if k.1 = 0 then 0 else delannoyTri (i + 1) (k.1 - 1)) •
              X ⟨j + k.1, by have hk := k.isLt; omega⟩ := by
      rw [Fin.sum_univ_succ (n := i + 2)
        (fun k : Fin (i + 3) ↦
          (if k.1 = 0 then 0 else delannoyTri (i + 1) (k.1 - 1)) •
            X ⟨j + k.1, by have hk := k.isLt; omega⟩)]
      simp only [Fin.val_zero, ↓reduceIte, zero_smul, zero_add, Fin.val_succ,
        Nat.succ_ne_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 2
      ext
      dsimp
      omega
    have h0 :
        (∑ k : Fin (i + 1),
          delannoyTri i k.1 • X ⟨j + 1 + k.1, by have hk := k.isLt; omega⟩) =
          ∑ k : Fin (i + 3),
            (if k.1 = 0 then 0 else delannoyTri i (k.1 - 1)) •
              X ⟨j + k.1, by have hk := k.isLt; omega⟩ := by
      rw [Fin.sum_univ_succ (n := i + 2)
        (fun k : Fin (i + 3) ↦
          (if k.1 = 0 then 0 else delannoyTri i (k.1 - 1)) •
            X ⟨j + k.1, by have hk := k.isLt; omega⟩)]
      simp only [Fin.val_zero, ↓reduceIte, zero_smul, zero_add, Fin.val_succ,
        Nat.succ_ne_zero, Nat.add_sub_cancel]
      rw [Fin.sum_univ_castSucc (n := i + 1)
        (fun k : Fin (i + 2) ↦
          delannoyTri i k.1 • X ⟨j + (k.1 + 1), by have hk := k.isLt; omega⟩)]
      simp only [Fin.val_castSucc, Fin.val_last, delannoyTri_of_gt (Nat.lt_succ_self i),
        zero_smul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 2
      ext
      dsimp
      omega
    rw [h1, h2, h0, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
    · simp [hk0]
    · simp only [hkpos.ne', ↓reduceIte, ← add_nsmul]
      rw [delannoyTri_add_two_succ i hkpos]

/-- Delannoy entry expansion over `ZMod m`: for every valid `(i, j)` (`i + j < n`),
`entry X i j = ∑ k : Fin (i + 1), (delannoyTri i k.1 : ZMod m) * X ⟨j + k.1, ...⟩`. -/
theorem entry_eq_sum_delannoyTri {n m : ℕ} (X : Fin n → ZMod m)
    {i j : ℕ} (hij : i + j < n) :
    entry X i j =
      ∑ k : Fin (i + 1),
        (delannoyTri i k.1 : ZMod m) * X ⟨j + k.1, by have hk := k.isLt; omega⟩ := by
  rw [entry_eq_sum_delannoyTri_nsmul X hij]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [nsmul_eq_mul]

/-- Entry expansion at a `TriangleIndex n` coordinate of `triangle X`. -/
theorem triangle_apply_eq_sum_delannoyTri {n m : ℕ} (X : Fin n → ZMod m)
    (p : TriangleIndex n) :
    triangle X p =
      ∑ k : Fin ((p.1.1 : ℕ) + 1),
        (delannoyTri p.1.1 k.1 : ZMod m) *
          X ⟨p.1.2.1 + k.1, by have := p.2; have hk := k.isLt; omega⟩ := by
  rw [triangle_apply]
  exact entry_eq_sum_delannoyTri X p.2

/-! ### Binary weight, balance, and benchmark example -/

/-- The weight `|T|` of a binary triangle `T : TriangleIndex n → ZMod 2`, defined as the number
of entries equal to `1`. -/
def triangleWeight {n : ℕ} (T : TriangleIndex n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun p ↦ T p = 1).card

/-- Definitional unfolding lemma for `triangleWeight`. -/
theorem triangleWeight_def {n : ℕ} (T : TriangleIndex n → ZMod 2) :
    triangleWeight T = (Finset.univ.filter fun p ↦ T p = 1).card :=
  rfl

/-- The weight `|D(X)|` of the binary Delannoy--Steinhaus triangle generated by
`X : Fin n → ZMod 2`. -/
def weight {n : ℕ} (X : Fin n → ZMod 2) : ℕ :=
  triangleWeight (triangle X)

/-- Definitional unfolding lemma for `weight`. -/
theorem weight_def {n : ℕ} (X : Fin n → ZMod 2) :
    weight X = triangleWeight (triangle X) :=
  rfl

/-- A binary triangle `T : TriangleIndex n → ZMod 2` is balanced if it contains equally many
zeros and ones. -/
def IsBalanced {n : ℕ} (T : TriangleIndex n → ZMod 2) : Prop :=
  (Finset.univ.filter fun p ↦ T p = 0).card = (Finset.univ.filter fun p ↦ T p = 1).card

/-- Definitional unfolding lemma for `IsBalanced`. -/
theorem isBalanced_def {n : ℕ} (T : TriangleIndex n → ZMod 2) :
    IsBalanced T ↔
      (Finset.univ.filter fun p ↦ T p = 0).card = (Finset.univ.filter fun p ↦ T p = 1).card :=
  Iff.rfl

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma card_filter_zero_add_card_filter_one {n : ℕ} (T : TriangleIndex n → ZMod 2) :
    (Finset.univ.filter fun p ↦ T p = 0).card + (Finset.univ.filter fun p ↦ T p = 1).card =
      n * (n + 1) / 2 := by
  have hpart :
      (Finset.univ.filter fun p ↦ T p = 0) = Finset.univ.filter fun p ↦ ¬ T p = 1 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod_two_eq_zero_or_one (T p) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hpart, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ,
    card_triangleIndex]

/-- A binary triangle `T` is balanced if and only if `2 * |T| = n * (n + 1) / 2`. -/
theorem isBalanced_iff_two_mul_triangleWeight {n : ℕ} (T : TriangleIndex n → ZMod 2) :
    IsBalanced T ↔ 2 * triangleWeight T = n * (n + 1) / 2 := by
  rw [isBalanced_def, triangleWeight_def]
  have hsum := card_filter_zero_add_card_filter_one T
  omega

/-- A binary triangle `T` is balanced if and only if `4 * |T| = n * (n + 1)`. -/
theorem isBalanced_iff_four_mul_triangleWeight {n : ℕ} (T : TriangleIndex n → ZMod 2) :
    IsBalanced T ↔ 4 * triangleWeight T = n * (n + 1) := by
  rw [isBalanced_iff_two_mul_triangleWeight]
  have hdiv : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
  have hcancel : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.mul_div_cancel' hdiv
  omega

/-- Benchmark generating sequence `X = (1, 0, 1, 1, 0)` over `ZMod 2`. -/
def exampleSeq : Fin 5 → ZMod 2 := ![1, 0, 1, 1, 0]

/-- Row `i = 0` of `D(exampleSeq)` is `(1, 0, 1, 1, 0)`. -/
theorem entry_exampleSeq_row_zero :
    (fun j : Fin 5 ↦ entry exampleSeq 0 j.1) = ![1, 0, 1, 1, 0] := by
  decide

/-- Row `i = 1` of `D(exampleSeq)` is `(1, 1, 0, 1)`. -/
theorem entry_exampleSeq_row_one :
    (fun j : Fin 4 ↦ entry exampleSeq 1 j.1) = ![1, 1, 0, 1] := by
  decide

/-- Row `i = 2` of `D(exampleSeq)` is `(0, 0, 0)`. -/
theorem entry_exampleSeq_row_two :
    (fun j : Fin 3 ↦ entry exampleSeq 2 j.1) = ![0, 0, 0] := by
  decide

/-- Row `i = 3` of `D(exampleSeq)` is `(1, 0)`. -/
theorem entry_exampleSeq_row_three :
    (fun j : Fin 2 ↦ entry exampleSeq 3 j.1) = ![1, 0] := by
  decide

/-- Row `i = 4` of `D(exampleSeq)` is `(1)`. -/
theorem entry_exampleSeq_row_four :
    (fun j : Fin 1 ↦ entry exampleSeq 4 j.1) = ![1] := by
  decide

/-- The binary Delannoy--Steinhaus triangle generated by `exampleSeq = (1, 0, 1, 1, 0)` has
weight `|D(X)| = 8`. -/
theorem weight_exampleSeq : weight exampleSeq = 8 := by
  decide

end Papers.arxiv_2608_17606

end
