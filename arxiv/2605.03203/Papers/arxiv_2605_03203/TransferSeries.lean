module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincenzo M. Scarrica, "A Partition-Based
   Generating Function for Row-Convex Polyominoes", arXiv:2605.03203 (v1),
   https://arxiv.org/abs/2605.03203v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Transfer Series and Rational Generating Function on Ordered Compositions

This module formalizes the consecutive row-shift products on lists and ordered compositions, the
transfer formal power series $F_m(X)$, $G(X) = S(X)$, and $R(X)$ in `PowerSeries ℚ`, the closed
algebraic transfer system (`(*)`, `(1)`, `(2)`), the exact rational generating function
$G(X) = X(1 - X)^3 (1 - 5X + 7X^2 - 4X^3)^{-1}$, the third-order homogeneous
linear recurrence for $S(n)$ ($n \ge 2$), and the exact small-area values for $1 \le n \le 12$
from Sections 3 and 6 of Vincenzo M. Scarrica, *A Partition-Based
Generating Function for Row-Convex Polyominoes* (`arXiv:2605.03203v1`,
`main.tex`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_03203.listShiftProd`, `Papers.arxiv_2605_03203.compShiftProd`,
  `Papers.arxiv_2605_03203.compWeightSum`: the consecutive row-shift product
  $\prod_{i=1}^{k-1} (\pi_i + \pi_{i+1} - 1)$ on lists and compositions, and the total weight sum
  $S(n)$ over `Composition n`.
- `Papers.arxiv_2605_03203.endPartWeight`, `Papers.arxiv_2605_03203.endPartWeight_self`,
  `Papers.arxiv_2605_03203.endPartWeight_add`, `Papers.arxiv_2605_03203.sum_endPartWeight`:
  total shift weight of compositions of $n$ ending with last block $m$, together with its boundary
  values, append recurrence, and summation to `compWeightSum n`.
- `Papers.arxiv_2605_03203.transferSeries`, `Papers.arxiv_2605_03203.compGenFun`,
  `Papers.arxiv_2605_03203.weightedEndGenFun`: the formal power series $F_m(X)$, $G(X) = S(X)$,
  and $R(X)$ in `PowerSeries ℚ`.
- `Papers.arxiv_2605_03203.transferSeries_eq_X_pow_mul`,
  `Papers.arxiv_2605_03203.one_sub_two_X_mul_compGenFun`,
  `Papers.arxiv_2605_03203.one_sub_X_pow_three_mul_weightedEndGenFun`,
  `Papers.arxiv_2605_03203.poly_mul_compGenFun`,
  `Papers.arxiv_2605_03203.compGenFun_eq_mul_inv`:
  the closed transfer system and exact rational generating function.
- `Papers.arxiv_2605_03203.compWeightSum_recurrence`,
  `Papers.arxiv_2605_03203.compWeightSum_one` through
  `Papers.arxiv_2605_03203.compWeightSum_twelve`: third-order linear recurrence
  $S(n+4) + 7 S(n+2) = 5 S(n+3) + 4 S(n+1)$ for $n \ge 1$ and exact values for $1 \le n \le 12$.

## Source correspondence

- `main.tex`:
  - Section 3, Definition 3.4 (lines 407–413, generalized shift product): `listShiftProd`,
    `compShiftProd`.
  - Section 6.1 (lines 548–558, ordered-composition sum): `compWeightSum`.
  - Section 6.2 (lines 560–585, transfer series and equation `(*)`): `endPartWeight`,
    `endPartWeight_add`, `sum_endPartWeight`, `transferSeries`, `compGenFun`, `weightedEndGenFun`,
    `transferSeries_eq_X_pow_mul`.
  - Section 6.3, equations `(1)` and `(2)`, Theorem 6.1 (lines 621–627), and
    Table 1 (lines 637–658): `one_sub_two_X_mul_compGenFun`,
    `one_sub_X_pow_three_mul_weightedEndGenFun`, `poly_mul_compGenFun`, `compGenFun_eq_mul_inv`,
    `compWeightSum_recurrence`, `compWeightSum_one` through `compWeightSum_twelve`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_03203

/-! ### Consecutive Shift Products on Lists and Compositions -/

/-- Product of consecutive sliding factors $\prod_{i=1}^{k-1} (a_i + a_{i+1} - 1)$ along a list
of natural numbers, equal to $1$ on lists of length at most $1$. -/
@[nolint defsWithUnderscore]
def listShiftProd : List ℕ → ℕ
  | [] => 1
  | [_] => 1
  | a :: b :: t => (a + b - 1) * listShiftProd (b :: t)

@[simp, grind =] lemma listShiftProd_nil : listShiftProd [] = 1 := by rfl

@[simp, grind =] lemma listShiftProd_singleton (a : ℕ) : listShiftProd [a] = 1 := by rfl

@[simp, grind =] lemma listShiftProd_cons_cons (a b : ℕ) (t : List ℕ) :
    listShiftProd (a :: b :: t) = (a + b - 1) * listShiftProd (b :: t) := by rfl

lemma listShiftProd_append_singleton :
    ∀ {s : List ℕ} {l m : ℕ}, s.getLast? = some l →
      listShiftProd (s ++ [m]) = listShiftProd s * (l + m - 1)
  | [], _, _, h => by simp at h
  | [a], l, m, h => by
      simp only [List.getLast?_singleton, Option.some.injEq] at h
      subst h; simp [mul_comm]
  | a :: b :: t, l, m, h => by
      have hbt : (b :: t).getLast? = some l := by simpa [List.getLast?_cons_cons] using h
      have ih := listShiftProd_append_singleton (m := m) hbt
      simp only [List.cons_append] at ih ⊢
      rw [listShiftProd_cons_cons, listShiftProd_cons_cons, ih, mul_assoc]

/-- Reversing a list preserves `listShiftProd` since $a + b - 1 = b + a - 1$. -/
theorem listShiftProd_reverse : ∀ s : List ℕ, listShiftProd s.reverse = listShiftProd s
  | [] => by simp
  | [a] => by simp
  | a :: b :: t => by
    have hlast : (t.reverse ++ [b]).getLast? = some b := by simp
    have happ : (a :: b :: t).reverse = (t.reverse ++ [b]) ++ [a] := by simp
    rw [happ, listShiftProd_append_singleton hlast]
    have hbt : (b :: t).reverse = t.reverse ++ [b] := by simp
    rw [← hbt, listShiftProd_reverse (b :: t), listShiftProd_cons_cons, add_comm b a, mul_comm]

/-- Consecutive row-shift product $\prod_{i=1}^{k-1} (\pi_i + \pi_{i+1} - 1)$ of an ordered
composition `c : Composition n`. -/
@[nolint defsWithUnderscore]
def compShiftProd {n : ℕ} (c : Composition n) : ℕ :=
  listShiftProd c.blocks

lemma compShiftProd_def {n : ℕ} (c : Composition n) :
    compShiftProd c = listShiftProd c.blocks := by rfl

@[simp, grind =] lemma compShiftProd_single {m : ℕ} (hm : 0 < m) :
    compShiftProd (Composition.single m hm) = 1 := by
  rw [compShiftProd_def, Composition.single_blocks, listShiftProd_singleton]

lemma compShiftProd_append_single {n m l : ℕ} (c : Composition n) (hm : 0 < m)
    (hl : c.blocks.getLast? = some l) :
    compShiftProd (c.append (Composition.single m hm)) = (l + m - 1) * compShiftProd c := by
  rw [compShiftProd_def, Composition.append_blocks, Composition.single_blocks,
    listShiftProd_append_singleton hl, mul_comm, compShiftProd_def]

/-! ### Total Composition Shift Weight and End-Part Weight -/

/-- Total consecutive-shift weight
$S(n) = \sum_{c \in \mathrm{Composition}(n)} \mathrm{compShiftProd}(c)$ summed over all ordered
compositions of `n`. -/
@[nolint defsWithUnderscore]
def compWeightSum (n : ℕ) : ℕ :=
  ∑ c : Composition n, compShiftProd c

lemma compWeightSum_def (n : ℕ) :
    compWeightSum n = ∑ c : Composition n, compShiftProd c := by rfl

/-- Total shift weight of ordered compositions of `n` whose last block equals `m`. -/
@[nolint defsWithUnderscore]
def endPartWeight (n m : ℕ) : ℕ :=
  ∑ c : {c : Composition n // c.blocks.getLast? = some m}, compShiftProd c.1

lemma endPartWeight_def (n m : ℕ) :
    endPartWeight n m =
      ∑ c : {c : Composition n // c.blocks.getLast? = some m}, compShiftProd c.1 := by rfl

lemma endPartWeight_eq_sum_filter (n m : ℕ) :
    endPartWeight n m =
      ∑ c ∈ Finset.univ.filter (fun c : Composition n ↦ c.blocks.getLast? = some m),
        compShiftProd c := by
  rw [endPartWeight_def]
  exact (Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter_univ _) compShiftProd).symm

private lemma mem_blocks_of_getLast?_eq_some {n m : ℕ} {c : Composition n}
    (h : c.blocks.getLast? = some m) : m ∈ c.blocks :=
  List.mem_of_getLast? h

/-- No composition of `n` ends with `0`, so `endPartWeight n 0 = 0`. -/
@[simp, grind =] theorem endPartWeight_zero_right (n : ℕ) : endPartWeight n 0 = 0 := by
  rw [endPartWeight_eq_sum_filter]
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  rw [Finset.mem_filter] at hc
  exact absurd (c.blocks_pos (mem_blocks_of_getLast?_eq_some hc.2)) (Nat.lt_irrefl 0)

@[simp, grind =] lemma endPartWeight_zero_left (m : ℕ) : endPartWeight 0 m = 0 := by
  rw [endPartWeight_eq_sum_filter]
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  rw [Finset.mem_filter] at hc
  have hnil : c.blocks = [] := (Composition.blocks_eq_nil c).mpr rfl
  simp [hnil] at hc

/-- When `n < m`, no composition of `n` can have last block `m`, so `endPartWeight n m = 0`. -/
theorem endPartWeight_eq_zero_of_lt {n m : ℕ} (h : n < m) : endPartWeight n m = 0 := by
  rw [endPartWeight_eq_sum_filter]
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  rw [Finset.mem_filter] at hc
  exact absurd (c.blocks_le (mem_blocks_of_getLast?_eq_some hc.2)) (not_le_of_gt h)

private lemma eq_single_of_getLast?_self {m : ℕ} (hm : 1 ≤ m) {c : Composition m}
    (hc : c.blocks.getLast? = some m) : c = Composition.single m hm := by
  rcases List.getLast?_eq_some_iff.mp hc with ⟨s, hs⟩
  have hsum : s.sum + m = m := by
    have hbs := c.blocks_sum
    rw [hs, List.sum_append, List.sum_singleton] at hbs
    exact hbs
  have hs_zero : s.sum = 0 := by omega
  have hs_nil : s = [] := by
    cases s with
    | nil => rfl
    | cons a t =>
      have ha_mem : a ∈ c.blocks := by rw [hs]; simp
      have ha_pos : 0 < a := c.blocks_pos ha_mem
      simp only [List.sum_cons] at hs_zero
      omega
  ext1
  rw [hs, hs_nil, List.nil_append, Composition.single_blocks]

/-- For `1 ≤ m`, the unique composition of `m` ending in `m` is `[m]`, giving
`endPartWeight m m = 1`. -/
theorem endPartWeight_self {m : ℕ} (hm : 1 ≤ m) : endPartWeight m m = 1 := by
  rw [endPartWeight_eq_sum_filter]
  have hfilter :
      Finset.univ.filter (fun c : Composition m ↦ c.blocks.getLast? = some m) =
        {Composition.single m hm} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨eq_single_of_getLast?_self hm, ?_⟩
    rintro rfl
    simp
  rw [hfilter, Finset.sum_singleton, compShiftProd_single]

private def appendSingleEquiv {n m : ℕ} (hm : 1 ≤ m) :
    Composition n ≃ {c : Composition (n + m) // c.blocks.getLast? = some m} where
  toFun c :=
    ⟨c.append (Composition.single m hm), by
      rw [Composition.append_blocks, Composition.single_blocks,
        List.getLast?_append_of_ne_nil _ (by simp)]
      simp⟩
  invFun c :=
    { blocks := c.1.blocks.dropLast
      blocks_pos := fun hi ↦ c.1.blocks_pos (List.dropLast_subset _ hi)
      blocks_sum := by
        rcases List.getLast?_eq_some_iff.mp c.2 with ⟨s, hs⟩
        have hbs := c.1.blocks_sum
        rw [hs, List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
          List.append_nil]
        rw [hs, List.sum_append, List.sum_singleton] at hbs
        omega }
  left_inv c := by
    ext1
    simp [Composition.append_blocks, Composition.single_blocks]
  right_inv c := by
    ext1; ext1
    rcases List.getLast?_eq_some_iff.mp c.2 with ⟨s, hs⟩
    simp [Composition.append_blocks, Composition.single_blocks, hs]

private lemma getLast?_isSome_of_one_le {n : ℕ} (hn : 1 ≤ n) (c : Composition n) :
    ∃ m ∈ Finset.Icc 1 n, c.blocks.getLast? = some m := by
  have hne : c.blocks ≠ [] := by
    intro hnil
    have hn0 : n = 0 := (Composition.blocks_eq_nil c).mp hnil
    omega
  refine ⟨c.blocks.getLast hne, ?_, List.getLast?_eq_some_getLast hne⟩
  rw [Finset.mem_Icc]
  exact ⟨c.one_le_blocks (List.getLast_mem hne), c.blocks_le (List.getLast_mem hne)⟩

/-- Partitioning `Composition n` by the value of its last block expresses `compWeightSum n` as
the sum of `endPartWeight n m` over `1 ≤ m ≤ n`. -/
theorem sum_endPartWeight {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc 1 n, endPartWeight n m = compWeightSum n := by
  simp_rw [endPartWeight_eq_sum_filter, compWeightSum_def]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext c
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ getLast?_isSome_of_one_le hn c⟩
  · intro x _ y _ hxy
    refine Finset.disjoint_left.mpr fun c hcx hcy ↦ hxy ?_
    rw [Finset.mem_filter] at hcx hcy
    exact Option.some.inj (hcx.2.symm.trans hcy.2)

/-- Recurrence for `endPartWeight` upon appending a block of size `m`: for `1 ≤ n` and `1 ≤ m`,
every composition of `n + m` ending in `m` arises uniquely from appending `m` to a composition of
`n` ending in some `l ∈ {1, …, n}`. -/
theorem endPartWeight_add {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    endPartWeight (n + m) m = ∑ l ∈ Finset.Icc 1 n, (l + m - 1) * endPartWeight n l := by
  rw [endPartWeight_def, ← Equiv.sum_comp (appendSingleEquiv hm)]
  have hpart :
      (Finset.univ : Finset (Composition n)) =
        (Finset.Icc 1 n).biUnion fun l ↦
          Finset.univ.filter (fun c : Composition n ↦ c.blocks.getLast? = some l) := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    exact getLast?_isSome_of_one_le hn c
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [endPartWeight_eq_sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [Finset.mem_filter] at hc
    exact compShiftProd_append_single c hm hc.2
  · intro x _ y _ hxy
    refine Finset.disjoint_left.mpr fun c hcx hcy ↦ hxy ?_
    rw [Finset.mem_filter] at hcx hcy
    exact Option.some.inj (hcx.2.symm.trans hcy.2)

/-! ### Formal Power Series System and Rational Generating Function -/

section PowerSeries

/-- Transfer formal power series $F_m(X) = \sum_{n \ge 0} \mathrm{endPartWeight}(n, m)\, X^n$ in
`PowerSeries ℚ` enumerating ordered compositions ending with block `m`. -/
@[nolint defsWithUnderscore]
noncomputable def transferSeries (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (endPartWeight n m : ℚ)

lemma transferSeries_def (m : ℕ) :
    transferSeries m = PowerSeries.mk fun n ↦ (endPartWeight n m : ℚ) := by rfl

@[simp, grind =] lemma coeff_transferSeries (n m : ℕ) :
    PowerSeries.coeff n (transferSeries m) = (endPartWeight n m : ℚ) := by
  rw [transferSeries_def, PowerSeries.coeff_mk]

/-- Ordinary generating function $G(X) = \sum_{n \ge 1} S(n)\, X^n$ in `PowerSeries ℚ` of the
ordered-composition shift sums `compWeightSum n` (with zero constant term). -/
@[nolint defsWithUnderscore]
noncomputable def compGenFun : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (compWeightSum n : ℚ)

lemma compGenFun_def :
    compGenFun = PowerSeries.mk fun n ↦ if n = 0 then 0 else (compWeightSum n : ℚ) := by rfl

@[simp, grind =] lemma coeff_zero_compGenFun : PowerSeries.coeff 0 compGenFun = 0 := by
  simp [compGenFun_def]

@[simp, grind =] lemma constantCoeff_compGenFun : PowerSeries.constantCoeff compGenFun = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_compGenFun]

/-- For `1 ≤ n`, the degree-`n` coefficient of `compGenFun` equals `(compWeightSum n : ℚ)`. -/
@[simp, grind =] theorem coeff_compGenFun (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff n compGenFun = (compWeightSum n : ℚ) := by
  have hne : n ≠ 0 := by omega
  simp [compGenFun_def, hne]

/-- End-part weighted generating function
$R(X) = \sum_{n \ge 1} \left(\sum_{m=1}^{n} m \cdot \mathrm{endPartWeight}(n, m)\right) X^n$ in
`PowerSeries ℚ`. -/
@[nolint defsWithUnderscore]
noncomputable def weightedEndGenFun : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0 else ∑ m ∈ Finset.Icc 1 n, (m : ℚ) * (endPartWeight n m : ℚ)

lemma weightedEndGenFun_def :
    weightedEndGenFun =
      PowerSeries.mk fun n ↦
        if n = 0 then 0 else ∑ m ∈ Finset.Icc 1 n, (m : ℚ) * (endPartWeight n m : ℚ) := by rfl

@[simp, grind =] lemma coeff_zero_weightedEndGenFun :
    PowerSeries.coeff 0 weightedEndGenFun = 0 := by
  simp [weightedEndGenFun_def]

@[simp, grind =] lemma constantCoeff_weightedEndGenFun :
    PowerSeries.constantCoeff weightedEndGenFun = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_weightedEndGenFun]

lemma coeff_weightedEndGenFun {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n weightedEndGenFun =
      ∑ m ∈ Finset.Icc 1 n, (m : ℚ) * (endPartWeight n m : ℚ) := by
  have hne : n ≠ 0 := by omega
  simp [weightedEndGenFun_def, hne]

/-- Transfer series identity: for every $m \ge 1$,
$F_m(X) = X^m (1 + R(X) + (m - 1) S(X))$. -/
theorem transferSeries_eq_X_pow_mul {m : ℕ} (hm : 1 ≤ m) :
    transferSeries m =
      PowerSeries.X ^ m * (1 + weightedEndGenFun + ((m : ℚ) - 1) • compGenFun) := by
  ext n
  rw [coeff_transferSeries, PowerSeries.coeff_X_pow_mul']
  split_ifs with hmn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [Nat.add_sub_cancel_left]
    rcases eq_or_ne k 0 with rfl | hk
    · simp [endPartWeight_self hm]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      rw [add_comm m k, endPartWeight_add hk1 hm, map_add, map_add, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hk h)), zero_add, coeff_weightedEndGenFun hk1,
        PowerSeries.coeff_smul, coeff_compGenFun k hk1, smul_eq_mul, ← sum_endPartWeight hk1]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      have hlm : 1 ≤ l + m := by omega
      rw [Nat.cast_sub hlm]
      push_cast
      ring
  · exact mod_cast endPartWeight_eq_zero_of_lt (not_le.mp hmn)

private def geomPos : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else 1

private def geomLinear : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (n : ℚ)

private def geomQuad : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (n : ℚ) * ((n : ℚ) - 1)

private lemma one_sub_X_mul_geomPos : (1 - PowerSeries.X) * geomPos = PowerSeries.X := by
  ext n; rcases n with _ | _ | k <;> simp [geomPos, sub_mul, PowerSeries.coeff_X]

private lemma one_sub_X_mul_geomLinear : (1 - PowerSeries.X) * geomLinear = geomPos := by
  ext n; rcases n with _ | k <;> simp [geomLinear, geomPos, sub_mul]

private lemma one_sub_X_sq_mul_geomLinear :
    (1 - PowerSeries.X) ^ 2 * geomLinear = PowerSeries.X := by
  rw [sq, mul_assoc, one_sub_X_mul_geomLinear, one_sub_X_mul_geomPos]

private lemma one_sub_X_mul_geomQuad :
    (1 - PowerSeries.X) * geomQuad = 2 * PowerSeries.X * geomLinear := by
  ext n; rcases n with _ | k
  · simp [geomQuad, geomLinear, sub_mul]
  · simp only [geomQuad, geomLinear, sub_mul, one_mul, map_sub, mul_assoc,
      PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    push_cast; ring

private lemma cube_aux {A : Type} [CommRing A] (x q l : A)
    (hq : (1 - x) * q = 2 * x * l) (hl : (1 - x) ^ 2 * l = x) :
    (1 - x) ^ 3 * q = 2 * x ^ 2 := by
  calc
    (1 - x) ^ 3 * q = (1 - x) ^ 2 * ((1 - x) * q) := by ring
    _ = (1 - x) ^ 2 * (2 * x * l) := by rw [hq]
    _ = 2 * x * ((1 - x) ^ 2 * l) := by ring
    _ = 2 * x * x := by rw [hl]
    _ = 2 * x ^ 2 := by ring

private lemma one_sub_X_cube_mul_geomQuad :
    (1 - PowerSeries.X) ^ 3 * geomQuad = 2 * PowerSeries.X ^ 2 :=
  cube_aux PowerSeries.X geomQuad geomLinear one_sub_X_mul_geomQuad one_sub_X_sq_mul_geomLinear

private lemma range_split_zero_last (k : ℕ) :
    Finset.range (k + 2) = insert 0 (insert (k + 1) (Finset.Icc 1 k)) := by
  ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega

private lemma compGenFun_eq_convolution :
    compGenFun =
      geomPos * (1 + weightedEndGenFun) + PowerSeries.X * geomLinear * compGenFun := by
  ext n; rcases n with _ | k
  · simp [geomPos]
  · rw [coeff_compGenFun (k + 1) (by omega), ← sum_endPartWeight (by omega : 1 ≤ k + 1)]
    push_cast
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), endPartWeight_self (by omega), Nat.cast_one]
    have hlhs :
        ∑ m ∈ Finset.Icc 1 k, (endPartWeight (k + 1) m : ℚ) =
          (∑ m ∈ Finset.Icc 1 k, PowerSeries.coeff (k + 1 - m) weightedEndGenFun) +
            ∑ m ∈ Finset.Icc 1 k,
              ((m : ℚ) - 1) * PowerSeries.coeff (k + 1 - m) compGenFun := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
      rw [← coeff_transferSeries, transferSeries_eq_X_pow_mul hm1, PowerSeries.coeff_X_pow_mul',
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega))), map_add, map_add,
        PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), zero_add,
        PowerSeries.coeff_smul, smul_eq_mul]
    rw [hlhs, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    have h1 :
        ∑ p ∈ Finset.antidiagonal (k + 1),
            PowerSeries.coeff p.1 geomPos * PowerSeries.coeff p.2 (1 + weightedEndGenFun) =
          1 + ∑ m ∈ Finset.Icc 1 k, PowerSeries.coeff (k + 1 - m) weightedEndGenFun := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, range_split_zero_last k,
        Finset.sum_insert (by simp [Finset.mem_Icc]), Finset.sum_insert (by simp [Finset.mem_Icc])]
      simp only [geomPos, PowerSeries.coeff_mk, ↓reduceIte, zero_mul, zero_add,
        Nat.add_one_ne_zero, one_mul, Nat.sub_self, map_add, PowerSeries.coeff_zero_one,
        coeff_zero_weightedEndGenFun, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), one_mul, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), zero_add]
    have h2 :
        ∑ p ∈ Finset.antidiagonal (k + 1),
            PowerSeries.coeff p.1 (PowerSeries.X * geomLinear) *
              PowerSeries.coeff p.2 compGenFun =
          ∑ m ∈ Finset.Icc 1 k,
            ((m : ℚ) - 1) * PowerSeries.coeff (k + 1 - m) compGenFun := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, range_split_zero_last k,
        Finset.sum_insert (by simp [Finset.mem_Icc]), Finset.sum_insert (by simp [Finset.mem_Icc])]
      simp only [PowerSeries.coeff_zero_X_mul, zero_mul, zero_add, Nat.sub_self,
        coeff_zero_compGenFun, mul_zero]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm1
      rw [add_comm 1 j, PowerSeries.coeff_succ_X_mul]
      simp only [geomLinear, PowerSeries.coeff_mk]; push_cast; ring
    rw [h1, h2]; ring

private lemma weightedEndGenFun_eq_convolution :
    weightedEndGenFun =
      geomLinear * (1 + weightedEndGenFun) + geomQuad * compGenFun := by
  ext n; rcases n with _ | k
  · simp [geomLinear, geomQuad]
  · rw [coeff_weightedEndGenFun (by omega : 1 ≤ k + 1)]
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), endPartWeight_self (by omega)]
    push_cast; rw [mul_one]
    have hlhs :
        ∑ m ∈ Finset.Icc 1 k, (m : ℚ) * (endPartWeight (k + 1) m : ℚ) =
          (∑ m ∈ Finset.Icc 1 k,
              (m : ℚ) * PowerSeries.coeff (k + 1 - m) weightedEndGenFun) +
            ∑ m ∈ Finset.Icc 1 k,
              (m : ℚ) * ((m : ℚ) - 1) * PowerSeries.coeff (k + 1 - m) compGenFun := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
      rw [← coeff_transferSeries, transferSeries_eq_X_pow_mul hm1, PowerSeries.coeff_X_pow_mul',
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega))), map_add, map_add,
        PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), zero_add,
        PowerSeries.coeff_smul, smul_eq_mul]
      ring
    rw [hlhs, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    have h1 :
        ∑ p ∈ Finset.antidiagonal (k + 1),
            PowerSeries.coeff p.1 geomLinear * PowerSeries.coeff p.2 (1 + weightedEndGenFun) =
          ((k : ℚ) + 1) +
            ∑ m ∈ Finset.Icc 1 k,
              (m : ℚ) * PowerSeries.coeff (k + 1 - m) weightedEndGenFun := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, range_split_zero_last k,
        Finset.sum_insert (by simp [Finset.mem_Icc]), Finset.sum_insert (by simp [Finset.mem_Icc])]
      simp only [geomLinear, PowerSeries.coeff_mk, Nat.cast_zero, zero_mul, zero_add,
        Nat.cast_add, Nat.cast_one, Nat.sub_self, map_add, PowerSeries.coeff_zero_one,
        coeff_zero_weightedEndGenFun, add_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
      rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), zero_add]
    have h2 :
        ∑ p ∈ Finset.antidiagonal (k + 1),
            PowerSeries.coeff p.1 geomQuad * PowerSeries.coeff p.2 compGenFun =
          ∑ m ∈ Finset.Icc 1 k,
            (m : ℚ) * ((m : ℚ) - 1) * PowerSeries.coeff (k + 1 - m) compGenFun := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, range_split_zero_last k,
        Finset.sum_insert (by simp [Finset.mem_Icc]), Finset.sum_insert (by simp [Finset.mem_Icc])]
      simp only [geomQuad, PowerSeries.coeff_mk, Nat.cast_zero, zero_mul, zero_add,
        Nat.sub_self, coeff_zero_compGenFun, mul_zero]
    rw [h1, h2]; ring

private lemma eq_one_aux {A : Type} [CommRing A] (x g r p l : A)
    (hconv : g = p * (1 + r) + x * l * g)
    (hp : (1 - x) * p = x) (hl : (1 - x) ^ 2 * l = x) :
    (1 - 2 * x) * g = x * (1 - x) * (1 + r) := by
  have hstep : (1 - x) ^ 2 * g = x * (1 - x) * (1 + r) + x ^ 2 * g := by
    calc
      (1 - x) ^ 2 * g = (1 - x) ^ 2 * (p * (1 + r) + x * l * g) := by rw [← hconv]
      _ = (1 - x) * ((1 - x) * p) * (1 + r) + x * ((1 - x) ^ 2 * l) * g := by ring
      _ = (1 - x) * x * (1 + r) + x * x * g := by rw [hp, hl]
      _ = x * (1 - x) * (1 + r) + x ^ 2 * g := by ring
  linear_combination hstep

/-- Polynomial-multiplied transfer identity for `compGenFun`:
$(1 - 2X)\, G(X) = X (1 - X) (1 + R(X))$. -/
theorem one_sub_two_X_mul_compGenFun :
    (1 - 2 * PowerSeries.X) * compGenFun =
      PowerSeries.X * (1 - PowerSeries.X) * (1 + weightedEndGenFun) :=
  eq_one_aux PowerSeries.X compGenFun weightedEndGenFun geomPos geomLinear
    compGenFun_eq_convolution one_sub_X_mul_geomPos one_sub_X_sq_mul_geomLinear

private lemma eq_two_aux {A : Type} [CommRing A] (x g r l q : A)
    (hconv : r = l * (1 + r) + q * g)
    (hl : (1 - x) ^ 2 * l = x) (hq : (1 - x) ^ 3 * q = 2 * x ^ 2) :
    (1 - x) ^ 3 * r = x * (1 - x) * (1 + r) + 2 * x ^ 2 * g := by
  calc
    (1 - x) ^ 3 * r = (1 - x) ^ 3 * (l * (1 + r) + q * g) := by rw [← hconv]
    _ = (1 - x) * ((1 - x) ^ 2 * l) * (1 + r) + ((1 - x) ^ 3 * q) * g := by ring
    _ = (1 - x) * x * (1 + r) + 2 * x ^ 2 * g := by rw [hl, hq]
    _ = x * (1 - x) * (1 + r) + 2 * x ^ 2 * g := by ring

/-- Polynomial-multiplied transfer identity for `weightedEndGenFun`:
$(1 - X)^3 R(X) = X (1 - X) (1 + R(X)) + 2 X^2 G(X)$. -/
theorem one_sub_X_pow_three_mul_weightedEndGenFun :
    (1 - PowerSeries.X) ^ 3 * weightedEndGenFun =
      PowerSeries.X * (1 - PowerSeries.X) * (1 + weightedEndGenFun) +
        2 * PowerSeries.X ^ 2 * compGenFun :=
  eq_two_aux PowerSeries.X compGenFun weightedEndGenFun geomLinear geomQuad
    weightedEndGenFun_eq_convolution one_sub_X_sq_mul_geomLinear one_sub_X_cube_mul_geomQuad

private lemma poly_elim_aux {A : Type} [CommRing A] (x g r : A)
    (h1 : (1 - 2 * x) * g = x * (1 - x) * (1 + r))
    (h2 : (1 - x) ^ 3 * r = x * (1 - x) * (1 + r) + 2 * x ^ 2 * g) :
    (1 - x) * ((1 - 5 * x + 7 * x ^ 2 - 4 * x ^ 3) * g) =
      (1 - x) * (x * (1 - x) ^ 3) := by
  have hr1 : x * (1 - x) ^ 4 * r = (1 - x) ^ 3 * (x * (1 - x) * (1 + r)) - x * (1 - x) ^ 4 := by
    ring
  rw [← h1] at hr1
  have hr2 : x * (1 - x) ^ 4 * r = x * (1 - x) * ((1 - x) ^ 3 * r) := by ring
  rw [h2, ← h1] at hr2
  linear_combination hr2 - hr1

private lemma one_sub_X_mul_cancel {f g : PowerSeries ℚ}
    (h : (1 - PowerSeries.X) * f = (1 - PowerSeries.X) * g) : f = g := by
  ext n; induction n with
  | zero =>
      have h0 := congr_arg (PowerSeries.coeff 0) h
      simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero] at h0; exact h0
  | succ k ih =>
      have hk := congr_arg (PowerSeries.coeff (k + 1)) h
      simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, ih] at hk
      exact sub_left_inj.mp hk

/-- Closed polynomial identity $(1 - 5X + 7X^2 - 4X^3)\, G(X) = X (1 - X)^3$. -/
theorem poly_mul_compGenFun :
    (1 - 5 * PowerSeries.X + 7 * PowerSeries.X ^ 2 - 4 * PowerSeries.X ^ 3) * compGenFun =
      PowerSeries.X * (1 - PowerSeries.X) ^ 3 :=
  one_sub_X_mul_cancel
    (poly_elim_aux PowerSeries.X compGenFun weightedEndGenFun
      one_sub_two_X_mul_compGenFun one_sub_X_pow_three_mul_weightedEndGenFun)

lemma constantCoeff_denom :
    PowerSeries.constantCoeff
        (1 - 5 * PowerSeries.X + 7 * PowerSeries.X ^ 2 - 4 * PowerSeries.X ^ 3 :
          PowerSeries ℚ) ≠ 0 := by
  rw [map_sub, map_add, map_sub, PowerSeries.constantCoeff_one]
  have hx1 : PowerSeries.constantCoeff (5 * PowerSeries.X : PowerSeries ℚ) = 0 := by
    rw [map_mul, PowerSeries.constantCoeff_X, mul_zero]
  have hx2 : PowerSeries.constantCoeff (7 * PowerSeries.X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero]
  have hx3 : PowerSeries.constantCoeff (4 * PowerSeries.X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero]
  rw [hx1, hx2, hx3]; norm_num

/-- Rational generating function for ordered-composition shift weights:
$G(X) = X (1 - X)^3 (1 - 5X + 7X^2 - 4X^3)^{-1}$ in `PowerSeries ℚ`. -/
theorem compGenFun_eq_mul_inv :
    compGenFun =
      PowerSeries.X * (1 - PowerSeries.X) ^ 3 *
        (1 - 5 * PowerSeries.X + 7 * PowerSeries.X ^ 2 - 4 * PowerSeries.X ^ 3)⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq constantCoeff_denom, mul_comm]; exact poly_mul_compGenFun

end PowerSeries

/-! ### Homogeneous Linear Recurrence and Small-Area Enumeration Values -/

private lemma poly_expand_lhs {A : Type*} [CommRing A] (x g : A) :
    (1 - 5 * x + 7 * x ^ 2 - 4 * x ^ 3) * g =
      g - 5 * (x * g) + 7 * (x ^ 2 * g) - 4 * (x ^ 3 * g) := by ring

private lemma poly_expand_rhs {A : Type*} [CommRing A] (x : A) :
    x * (1 - x) ^ 3 = x - 3 * x ^ 2 + 3 * x ^ 3 - x ^ 4 := by ring

/-- Third-order homogeneous linear recurrence for `compWeightSum` (`S(n)`): for all $n \ge 1$,
$S(n + 4) + 7 S(n + 2) = 5 S(n + 3) + 4 S(n + 1)$. -/
theorem compWeightSum_recurrence (n : ℕ) (hn : 1 ≤ n) :
    compWeightSum (n + 4) + 7 * compWeightSum (n + 2) =
      5 * compWeightSum (n + 3) + 4 * compWeightSum (n + 1) := by
  have hcoeff := congr_arg (PowerSeries.coeff (n + 4)) poly_mul_compGenFun
  have hrhs : PowerSeries.coeff (n + 4) (PowerSeries.X * (1 - PowerSeries.X : PowerSeries ℚ) ^ 3) =
      0 := by
    rw [poly_expand_rhs, map_sub, map_add, map_sub, PowerSeries.coeff_ofNat_mul,
      PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]; norm_num
  have hlhs :
      PowerSeries.coeff (n + 4)
          ((1 - 5 * PowerSeries.X + 7 * PowerSeries.X ^ 2 - 4 * PowerSeries.X ^ 3) *
            compGenFun) =
        (compWeightSum (n + 4) : ℚ) - 5 * (compWeightSum (n + 3) : ℚ) +
          7 * (compWeightSum (n + 2) : ℚ) - 4 * (compWeightSum (n + 1) : ℚ) := by
    rw [poly_expand_lhs, map_sub, map_add, map_sub, PowerSeries.coeff_ofNat_mul,
      PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul]
    have hc4 : PowerSeries.coeff (n + 4) compGenFun = (compWeightSum (n + 4) : ℚ) :=
      coeff_compGenFun (n + 4) (by omega)
    have hc3 : PowerSeries.coeff (n + 4) (PowerSeries.X * compGenFun) =
        (compWeightSum (n + 3) : ℚ) := by
      rw [show n + 4 = (n + 3) + 1 from rfl, PowerSeries.coeff_succ_X_mul,
        coeff_compGenFun (n + 3) (by omega)]
    have hc2 : PowerSeries.coeff (n + 4) (PowerSeries.X ^ 2 * compGenFun) =
        (compWeightSum (n + 2) : ℚ) := by
      rw [show n + 4 = (n + 2) + 2 from rfl, PowerSeries.coeff_X_pow_mul,
        coeff_compGenFun (n + 2) (by omega)]
    have hc1 : PowerSeries.coeff (n + 4) (PowerSeries.X ^ 3 * compGenFun) =
        (compWeightSum (n + 1) : ℚ) := by
      rw [show n + 4 = (n + 1) + 3 from rfl, PowerSeries.coeff_X_pow_mul,
        coeff_compGenFun (n + 1) (by omega)]
    rw [hc4, hc3, hc2, hc1]
  rw [hlhs, hrhs] at hcoeff
  have hq :
      ((compWeightSum (n + 4) + 7 * compWeightSum (n + 2) : ℕ) : ℚ) =
        ((5 * compWeightSum (n + 3) + 4 * compWeightSum (n + 1) : ℕ) : ℚ) := by
    push_cast; linear_combination hcoeff
  exact Nat.cast_injective hq

private lemma sum_Icc_one_two (f : ℕ → ℕ) : ∑ k ∈ Finset.Icc 1 2, f k = f 1 + f 2 := by
  rw [Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]

private lemma sum_Icc_one_three (f : ℕ → ℕ) : ∑ k ∈ Finset.Icc 1 3, f k = f 1 + f 2 + f 3 := by
  rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_one_two]

private lemma sum_Icc_one_four (f : ℕ → ℕ) :
    ∑ k ∈ Finset.Icc 1 4, f k = f 1 + f 2 + f 3 + f 4 := by
  rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_one_three]

private lemma endPartWeight_two_one : endPartWeight 2 1 = 1 := by
  simpa [endPartWeight_self le_rfl] using endPartWeight_add (n := 1) (m := 1) le_rfl le_rfl

private lemma endPartWeight_three_one : endPartWeight 3 1 = 3 := by
  have h := endPartWeight_add (n := 2) (m := 1) (by omega) le_rfl
  rw [sum_Icc_one_two, endPartWeight_two_one, endPartWeight_self (by omega)] at h; exact h

private lemma endPartWeight_three_two : endPartWeight 3 2 = 2 := by
  simpa [endPartWeight_self le_rfl] using endPartWeight_add (n := 1) (m := 2) le_rfl (by omega)

/-- Exact composition-shift count $S(1) = 1$. -/
theorem compWeightSum_one : compWeightSum 1 = 1 := by
  rw [← sum_endPartWeight le_rfl, Finset.Icc_self, Finset.sum_singleton, endPartWeight_self le_rfl]

/-- Exact composition-shift count $S(2) = 2$. -/
theorem compWeightSum_two : compWeightSum 2 = 2 := by
  have hsum := sum_endPartWeight (n := 2) (by omega)
  rw [sum_Icc_one_two, endPartWeight_two_one, endPartWeight_self (by omega)] at hsum; omega

/-- Exact composition-shift count $S(3) = 6$. -/
theorem compWeightSum_three : compWeightSum 3 = 6 := by
  have hsum := sum_endPartWeight (n := 3) (by omega)
  rw [sum_Icc_one_three, endPartWeight_three_one, endPartWeight_three_two,
    endPartWeight_self (by omega)] at hsum; omega

/-- Exact composition-shift count $S(4) = 19$. -/
theorem compWeightSum_four : compWeightSum 4 = 19 := by
  have h41 : endPartWeight 4 1 = 10 := by
    have h := endPartWeight_add (n := 3) (m := 1) (by omega) le_rfl
    rw [sum_Icc_one_three, endPartWeight_three_one, endPartWeight_three_two,
      endPartWeight_self (by omega)] at h; exact h
  have h42 : endPartWeight 4 2 = 5 := by
    have h := endPartWeight_add (n := 2) (m := 2) (by omega) (by omega)
    rw [sum_Icc_one_two, endPartWeight_two_one, endPartWeight_self (by omega)] at h; exact h
  have h43 : endPartWeight 4 3 = 3 := by
    simpa [endPartWeight_self le_rfl] using endPartWeight_add (n := 1) (m := 3) le_rfl (by omega)
  have hsum := sum_endPartWeight (n := 4) (by omega)
  rw [sum_Icc_one_four, h41, h42, h43, endPartWeight_self (by omega)] at hsum; omega

private lemma compWeightSum_step_eval {n a b c e : ℕ} (hn : 1 ≤ n)
    (ha : compWeightSum (n + 1) = a) (hb : compWeightSum (n + 2) = b)
    (hc : compWeightSum (n + 3) = c) (he : 5 * c + 4 * a - 7 * b = e)
    (hle : 7 * b ≤ 5 * c + 4 * a) : compWeightSum (n + 4) = e := by
  have hrec := compWeightSum_recurrence n hn; rw [ha, hb, hc] at hrec; omega

/-- Exact composition-shift count $S(5) = 61$. -/
theorem compWeightSum_five : compWeightSum 5 = 61 :=
  compWeightSum_step_eval (n := 1) le_rfl compWeightSum_two compWeightSum_three
    compWeightSum_four rfl (by omega)

/-- Exact composition-shift count $S(6) = 196$. -/
theorem compWeightSum_six : compWeightSum 6 = 196 :=
  compWeightSum_step_eval (n := 2) (by omega) compWeightSum_three compWeightSum_four
    compWeightSum_five rfl (by omega)

/-- Exact composition-shift count $S(7) = 629$. -/
theorem compWeightSum_seven : compWeightSum 7 = 629 :=
  compWeightSum_step_eval (n := 3) (by omega) compWeightSum_four compWeightSum_five
    compWeightSum_six rfl (by omega)

/-- Exact composition-shift count $S(8) = 2017$. -/
theorem compWeightSum_eight : compWeightSum 8 = 2017 :=
  compWeightSum_step_eval (n := 4) (by omega) compWeightSum_five compWeightSum_six
    compWeightSum_seven rfl (by omega)

/-- Exact composition-shift count $S(9) = 6466$. -/
theorem compWeightSum_nine : compWeightSum 9 = 6466 :=
  compWeightSum_step_eval (n := 5) (by omega) compWeightSum_six compWeightSum_seven
    compWeightSum_eight rfl (by omega)

/-- Exact composition-shift count $S(10) = 20727$. -/
theorem compWeightSum_ten : compWeightSum 10 = 20727 :=
  compWeightSum_step_eval (n := 6) (by omega) compWeightSum_seven compWeightSum_eight
    compWeightSum_nine rfl (by omega)

/-- Exact composition-shift count $S(11) = 66441$. -/
theorem compWeightSum_eleven : compWeightSum 11 = 66441 :=
  compWeightSum_step_eval (n := 7) (by omega) compWeightSum_eight compWeightSum_nine
    compWeightSum_ten rfl (by omega)

/-- Exact composition-shift count $S(12) = 212980$. -/
theorem compWeightSum_twelve : compWeightSum 12 = 212980 :=
  compWeightSum_step_eval (n := 8) (by omega) compWeightSum_nine compWeightSum_ten
    compWeightSum_eleven rfl (by omega)

private lemma compWeightSum_shift_step (k : ℕ) :
    3 * compWeightSum (k + 2) ≤ compWeightSum (k + 3) ∧
      4 * compWeightSum (k + 3) ≤ compWeightSum (k + 4) + 3 * compWeightSum (k + 2) := by
  induction k with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add,
      compWeightSum_two, compWeightSum_three, compWeightSum_four]
    omega
  | succ k ih =>
    have hrec : compWeightSum (k + 5) + 7 * compWeightSum (k + 3) =
        5 * compWeightSum (k + 4) + 4 * compWeightSum (k + 2) :=
      compWeightSum_recurrence (k + 1) (by omega)
    have e2 : k + 1 + 2 = k + 3 := by omega
    have e3 : k + 1 + 3 = k + 4 := by omega
    have e4 : k + 1 + 4 = k + 5 := by omega
    rw [e2, e3, e4]
    omega

/-- Exponential lower bound on `compWeightSum`: for all $n \ge 2$,
$S(n + 1) \ge 3 S(n)$, proved via the polynomial identity
$X^3 - 5X^2 + 7X - 4 = (X - 3)(X - 1)^2 - 1$. -/
theorem three_mul_le_compWeightSum_succ {n : ℕ} (hn : 2 ≤ n) :
    3 * compWeightSum n ≤ compWeightSum (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := (compWeightSum_shift_step k).1
  rw [show 2 + k = k + 2 by omega, show k + 2 + 1 = k + 3 by omega]
  exact h

/-- Explicit $3^n$-scale lower bound: for all $n \ge 2$, $2 \cdot 3^{n - 2} \le S(n)$. -/
theorem two_mul_three_pow_le_compWeightSum {n : ℕ} (hn : 2 ≤ n) :
    2 * 3 ^ (n - 2) ≤ compWeightSum n := by
  have haux : ∀ k : ℕ, 2 * 3 ^ k ≤ compWeightSum (k + 2) := by
    intro k
    induction k with
    | zero => rw [Nat.zero_add, pow_zero, mul_one, compWeightSum_two]
    | succ k ih =>
      have hstep := (compWeightSum_shift_step k).1
      have hpow : 2 * 3 ^ (k + 1) = 3 * (2 * 3 ^ k) := by ring
      rw [hpow, show k + 1 + 2 = k + 3 by omega]
      exact (Nat.mul_le_mul_left 3 ih).trans hstep
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, add_comm 2 k]
  exact haux k

end Papers.arxiv_2605_03203
