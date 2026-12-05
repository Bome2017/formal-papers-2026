module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurab Bardhan, Nipen Saikia, "Some new
   congruences and identities for $SOME(n)$, $DSOME(n)$, $\overline{SOME}(n)$ functions and
   analogues", arXiv:2606.31264, https://arxiv.org/abs/2606.31264. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ColoredPartition
public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import PaperLib.NumberTheory.LSeries.LambertSeries.Basic
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.Data.Fintype.Pi
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.PowerSeries.Derivative

import PaperLib.NumberTheory.ClassFieldHecke.ExtremalSquares

/-!
# Definitions and Generating Functions for `SOME`, `DSOME`, `\overline{SOME}`, and Analogues

Under standard Lean axioms, this module formalizes the combinatorial definitions, sum-of-squares
representation counts, and double-counting generating-function factorizations from Gaurab Bardhan
and Nipen Saikia, *"Some new congruences and identities for $SOME(n)$, $DSOME(n)$,
$\overline{SOME}(n)$ functions and analogues"* (`arXiv:2606.31264`).

## Main declarations

- **Combinatorial parity weights and `SOME` analogues**:
  `oddPartSum`, `evenPartSum`, `partSomeWeight`, `familySome`, `some`, `dsome`,
  `overpartitionSome`, `coloredOddPartSum`, `coloredEvenPartSum`, `coloredPartSomeWeight`,
  `coloredSome`, together with parity-splitting identities, the fiberwise `2^k` formula
  `overpartitionSome_eq_sum_two_pow`, the distinct/ordinary convolution
  `overpartitionSome_eq_convolution`, the `1`-color specialization `coloredSome_const_one`, and
  small-value sanity checks `some_one`, `dsome_one`, `overpartitionSome_one`.
- **Sum of `t` squares ($r_t(m)$) and Jacobi formulas**:
  `sumOfSquaresFinset`, `sumOfSquaresCount`, `coeff_ramanujanPhi_pow`,
  `coeff_rescale_neg_one_ramanujanPhi_pow`, `sumOfSquaresCount_two_of_pos`, and
  `sumOfSquaresCount_four_of_pos`.
- **Formal power series generating functions**:
  `someSeries`, `dsomeSeries`, `overpartitionSomeSeries`, `coloredSomeSeries`,
  `invOneAddXPowSqTerm`, `sigmaSeries`, `someInnerSeries`, `dsomeInnerSeries`,
  `oddSomeInnerSeries`, `triangularWeightedSeries`, `posSqWeightedSeries`, the inner-series
  identities `someInnerSeries_eq_sigmaSeries_sub`, `dsomeInnerSeries_eq_someInnerSeries_sub`,
  `two_mul_oddSomeInnerSeries_eq`, and the double-counting factorizations
  `coloredSomeSeries_eq`, `someSeries_eq_partitionSeries_mul_someInnerSeries`,
  `dsomeSeries_eq_distinctsSeries_mul_dsomeInnerSeries`, `overpartitionSomeSeries_eq_add`, and
  `overpartitionSomeSeries_eq_two_mul_overpartitionSeries_mul_oddSomeInnerSeries`.

## Source correspondence

Source file: `Nsome.tex`:
- Section 1: `some`, `dsome`, `overpartitionSome`,
  `someSeries_eq_partitionSeries_mul_someInnerSeries`,
  `dsomeSeries_eq_distinctsSeries_mul_dsomeInnerSeries`,
  `overpartitionSomeSeries_eq_two_mul_overpartitionSeries_mul_oddSomeInnerSeries`.
- Section 2:
  `sumOfSquaresFinset`, `sumOfSquaresCount`, `coeff_ramanujanPhi_pow`,
  `sumOfSquaresCount_two_of_pos`, `sumOfSquaresCount_four_of_pos`.
- Section 3:
  `someInnerSeries_eq_sigmaSeries_sub`, `dsomeInnerSeries_eq_someInnerSeries_sub`,
  `two_mul_oddSomeInnerSeries_eq`, `overpartitionSomeSeries_eq_add`.
- Section 4: `oddPartSum`, `evenPartSum`,
  `partSomeWeight`, `familySome`, `oddPartSum_add_evenPartSum`, `even_evenPartSum`,
  `partSomeWeight_eq_sub_two_mul_evenPartSum`.
- Section 5: `coloredOddPartSum`, `coloredEvenPartSum`, `coloredPartSomeWeight`,
  `coloredSome`, `coloredSomeSeries`, `coloredSomeSeries_eq`.

## Formalization Notes

None in the definitions and generating-function identities formalized in this module.
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2606_31264

/-! ### Section 1: Combinatorial Partition Parity Weights and `SOME` Analogues -/

/-- Sum of all odd parts (counted with multiplicity) of an integer partition `p` of `n`. -/
def oddPartSum {n : ℕ} (p : Nat.Partition n) : ℕ := (p.parts.filter Odd).sum
theorem oddPartSum_def {n : ℕ} (p : Nat.Partition n) :
    oddPartSum p = (p.parts.filter Odd).sum := by rfl
@[simp] theorem oddPartSum_zero (p : Nat.Partition 0) : oddPartSum p = 0 := by
  have hp : p = default := Subsingleton.elim p default; subst hp; simp [oddPartSum_def]

/-- Sum of all even parts (counted with multiplicity) of an integer partition `p` of `n`. -/
def evenPartSum {n : ℕ} (p : Nat.Partition n) : ℕ := (p.parts.filter Even).sum
theorem evenPartSum_def {n : ℕ} (p : Nat.Partition n) :
    evenPartSum p = (p.parts.filter Even).sum := by rfl
@[simp] theorem evenPartSum_zero (p : Nat.Partition 0) : evenPartSum p = 0 := by
  have hp : p = default := Subsingleton.elim p default; subst hp; simp [evenPartSum_def]

private theorem multiset_filter_odd_eq_not_even (s : Multiset ℕ) :
    s.filter Odd = s.filter (fun a ↦ ¬ Even a) :=
  Multiset.filter_congr fun _ _ ↦ Nat.not_even_iff_odd.symm

/-- For every partition `p` of `n`, the sum of its odd parts plus the sum of its even parts equals
`n`. -/
theorem oddPartSum_add_evenPartSum {n : ℕ} (p : Nat.Partition n) :
    oddPartSum p + evenPartSum p = n := by
  rw [oddPartSum_def, evenPartSum_def, multiset_filter_odd_eq_not_even, add_comm,
    ← Multiset.sum_add, Multiset.filter_add_not, p.parts_sum]

private theorem even_sum_filter_even (s : Multiset ℕ) : Even (s.filter Even).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    by_cases ha : Even a
    · rw [Multiset.filter_cons_of_pos s ha, Multiset.sum_cons]; exact ha.add ih
    · rw [Multiset.filter_cons_of_neg s ha]; exact ih

/-- The sum of all even parts of any integer partition is even. -/
theorem even_evenPartSum {n : ℕ} (p : Nat.Partition n) : Even (evenPartSum p) :=
  even_sum_filter_even p.parts

/-- Parity-signed part weight $\omega(p) = O(p) - E(p)$ of an integer partition `p` of `n`. -/
def partSomeWeight {n : ℕ} (p : Nat.Partition n) : ℤ := (oddPartSum p : ℤ) - (evenPartSum p : ℤ)
theorem partSomeWeight_def {n : ℕ} (p : Nat.Partition n) :
    partSomeWeight p = (oddPartSum p : ℤ) - (evenPartSum p : ℤ) := by rfl
@[simp] theorem partSomeWeight_zero (p : Nat.Partition 0) : partSomeWeight p = 0 := by
  simp [partSomeWeight_def]

/-- Identity $\omega(p) = n - 2 E(p)$ relating `partSomeWeight p` to `evenPartSum p`. -/
theorem partSomeWeight_eq_sub_two_mul_evenPartSum {n : ℕ} (p : Nat.Partition n) :
    partSomeWeight p = (n : ℤ) - 2 * (evenPartSum p : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ)) (oddPartSum_add_evenPartSum p)
  rw [Nat.cast_add] at h; rw [partSomeWeight_def]; omega

private theorem sum_filter_odd_sub_even_eq_sum_map (s : Multiset ℕ) :
    ((s.filter Odd).sum : ℤ) - ((s.filter Even).sum : ℤ) =
      (s.map fun a : ℕ ↦ (-1 : ℤ) ^ (a + 1) * (a : ℤ)).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rcases Nat.even_or_odd a with ha | ha
    · rw [Multiset.filter_cons_of_neg s (Nat.not_odd_iff_even.mpr ha),
        Multiset.filter_cons_of_pos s ha, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
        Odd.neg_one_pow ha.add_one, Nat.cast_add, ← ih]; ring
    · rw [Multiset.filter_cons_of_pos s ha,
        Multiset.filter_cons_of_neg s (Nat.not_even_iff_odd.mpr ha), Multiset.sum_cons,
        Multiset.map_cons, Multiset.sum_cons, Even.neg_one_pow (ha.add_odd odd_one), Nat.cast_add,
        ← ih]; ring

/-- Multiset-map representation $\omega(p) = \sum_{a \in p} (-1)^{a + 1} a$. -/
theorem partSomeWeight_eq_sum_map {n : ℕ} (p : Nat.Partition n) :
    partSomeWeight p = (p.parts.map fun a : ℕ ↦ (-1 : ℤ) ^ (a + 1) * (a : ℤ)).sum := by
  rw [partSomeWeight_def, oddPartSum_def, evenPartSum_def]
  exact sum_filter_odd_sub_even_eq_sum_map p.parts

private theorem partSomeWeight_of_parts_add {a b c : ℕ} {p : Nat.Partition a}
    {q : Nat.Partition b} {r : Nat.Partition c} (h : p.parts = q.parts + r.parts) :
    partSomeWeight p = partSomeWeight q + partSomeWeight r := by
  rw [partSomeWeight_eq_sum_map, partSomeWeight_eq_sum_map, partSomeWeight_eq_sum_map,
    h, Multiset.map_add, Multiset.sum_add]

/-- General partition-family analogue $S_{\mathcal{P}}(n) = \sum_{p \in A(n)} \omega(p)$. -/
def familySome (A : ∀ n : ℕ, Finset (Nat.Partition n)) (n : ℕ) : ℤ := ∑ p ∈ A n, partSomeWeight p
theorem familySome_def (A : ∀ n : ℕ, Finset (Nat.Partition n)) (n : ℕ) :
    familySome A n = ∑ p ∈ A n, partSomeWeight p := by rfl
theorem familySome_eq_oddPartSum_sub_evenPartSum (A : ∀ n : ℕ, Finset (Nat.Partition n)) (n : ℕ) :
    familySome A n =
      ((∑ p ∈ A n, oddPartSum p : ℕ) : ℤ) - ((∑ p ∈ A n, evenPartSum p : ℕ) : ℤ) := by
  simp [familySome_def, partSomeWeight_def, Finset.sum_sub_distrib]

/-- The Andrews–Dastidar function $\mathrm{SOME}(n)$, summing $\omega(p)$ over all ordinary
partitions of `n`. -/
def some (n : ℕ) : ℤ := ∑ p : Nat.Partition n, partSomeWeight p
theorem some_def (n : ℕ) : some n = ∑ p : Nat.Partition n, partSomeWeight p := by rfl
theorem some_eq_familySome_univ (n : ℕ) : some n = familySome (fun _ ↦ Finset.univ) n := by rfl
theorem some_eq_oddPartSum_sub_evenPartSum (n : ℕ) :
    some n = ((∑ p : Nat.Partition n, oddPartSum p : ℕ) : ℤ) -
      ((∑ p : Nat.Partition n, evenPartSum p : ℕ) : ℤ) :=
  familySome_eq_oddPartSum_sub_evenPartSum (fun _ ↦ Finset.univ) n
@[simp] theorem some_zero : some 0 = 0 := by simp [some_def]

/-- The Andrews–Dastidar function $\mathrm{DSOME}(n)$, summing $\omega(p)$ over all partitions of
`n` into distinct parts. -/
def dsome (n : ℕ) : ℤ := ∑ p ∈ Nat.Partition.distincts n, partSomeWeight p
theorem dsome_def (n : ℕ) : dsome n = ∑ p ∈ Nat.Partition.distincts n, partSomeWeight p := by rfl
theorem dsome_eq_familySome_distincts (n : ℕ) :
    dsome n = familySome Nat.Partition.distincts n := by rfl
theorem dsome_eq_oddPartSum_sub_evenPartSum (n : ℕ) :
    dsome n = ((∑ p ∈ Nat.Partition.distincts n, oddPartSum p : ℕ) : ℤ) -
      ((∑ p ∈ Nat.Partition.distincts n, evenPartSum p : ℕ) : ℤ) :=
  familySome_eq_oddPartSum_sub_evenPartSum Nat.Partition.distincts n
@[simp] theorem dsome_zero : dsome 0 = 0 := by simp [dsome_def]

/-- The Gireesh–Hemanthkumar overpartition analogue $\overline{\mathrm{SOME}}(n)$, summing
$\omega(x.1)$ over all overpartitions $x \in \mathrm{overpartitions}(n)$. -/
def overpartitionSome (n : ℕ) : ℤ := ∑ x ∈ Nat.Partition.overpartitions n, partSomeWeight x.1
theorem overpartitionSome_def (n : ℕ) :
    overpartitionSome n = ∑ x ∈ Nat.Partition.overpartitions n, partSomeWeight x.1 := by rfl
theorem overpartitionSome_eq_oddPartSum_sub_evenPartSum (n : ℕ) :
    overpartitionSome n = ((∑ x ∈ Nat.Partition.overpartitions n, oddPartSum x.1 : ℕ) : ℤ) -
      ((∑ x ∈ Nat.Partition.overpartitions n, evenPartSum x.1 : ℕ) : ℤ) := by
  simp [overpartitionSome_def, partSomeWeight_def, Finset.sum_sub_distrib]

/-- Fiberwise formula $\overline{\mathrm{SOME}}(n) = \sum_{p \vdash n} 2^{\#\mathrm{toFinset}(p)}
\omega(p)$ grouping overpartitions by their underlying ordinary partition. -/
theorem overpartitionSome_eq_sum_two_pow (n : ℕ) :
    overpartitionSome n =
      ∑ p : Nat.Partition n, (2 ^ p.parts.toFinset.card : ℤ) * partSomeWeight p := by
  rw [overpartitionSome_def, Nat.Partition.overpartitions_def, Finset.sum_map, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change ∑ _s ∈ p.parts.toFinset.powerset, partSomeWeight p = _
  rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Combinatorial convolution $\overline{\mathrm{SOME}}(n) = \sum_{k=0}^n p_d(k)\,\mathrm{SOME}(n-k)
+ \sum_{k=0}^n p(n-k)\,\mathrm{DSOME}(k)$ induced by `Nat.Partition.overpartitionsEquiv`. -/
theorem overpartitionSome_eq_convolution (n : ℕ) :
    overpartitionSome n =
      ∑ k ∈ Finset.range (n + 1), ((Nat.Partition.distincts k).card : ℤ) * some (n - k) +
        ∑ k ∈ Finset.range (n + 1), (Fintype.card (Nat.Partition (n - k)) : ℤ) * dsome k := by
  rw [overpartitionSome_def, ← Finset.sum_coe_sort (Nat.Partition.overpartitions n),
    ← Equiv.sum_comp (Nat.Partition.overpartitionsEquiv n).symm]
  have hadd : ∀ y : Σ k : Fin (n + 1),
      {p // p ∈ Nat.Partition.distincts k.1} × Nat.Partition (n - k.1),
      partSomeWeight ((Nat.Partition.overpartitionsEquiv n).symm y).1.1 =
        partSomeWeight y.2.1.1 + partSomeWeight y.2.2 := fun y ↦
    partSomeWeight_of_parts_add (Nat.Partition.overpartitionsEquiv_symm_apply_fst_parts n y)
  simp_rw [hadd, Finset.sum_add_distrib, Fintype.sum_sigma, Fintype.sum_prod_type]
  have h1 : (∑ k : Fin (n + 1), ∑ _d : {p // p ∈ Nat.Partition.distincts k.1},
      ∑ q : Nat.Partition (n - k.1), partSomeWeight q) =
      ∑ k ∈ Finset.range (n + 1), ((Nat.Partition.distincts k).card : ℤ) * some (n - k) := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [some_def]
  have h2 : (∑ k : Fin (n + 1), ∑ d : {p // p ∈ Nat.Partition.distincts k.1},
      ∑ _q : Nat.Partition (n - k.1), partSomeWeight d.1) =
      ∑ k ∈ Finset.range (n + 1), (Fintype.card (Nat.Partition (n - k)) : ℤ) * dsome k := by
    rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_coe_sort (Nat.Partition.distincts k.1), dsome_def]
  rw [add_comm, h1, h2]

@[simp] theorem overpartitionSome_zero : overpartitionSome 0 = 0 := by
  rw [overpartitionSome_eq_sum_two_pow]; simp

/-- Sum of all odd part sizes (counted with multiplicity) in a `c`-colored partition `Λ` of `n`. -/
def coloredOddPartSum {c : ℕ → ℕ} {n : ℕ} (Λ : Combinatorics.ColoredPartition c n) : ℕ :=
  ((Λ.parts.map Prod.fst).filter Odd).sum
theorem coloredOddPartSum_def {c : ℕ → ℕ} {n : ℕ} (Λ : Combinatorics.ColoredPartition c n) :
    coloredOddPartSum Λ = ((Λ.parts.map Prod.fst).filter Odd).sum := by rfl
@[simp] theorem coloredOddPartSum_zero {c : ℕ → ℕ} (Λ : Combinatorics.ColoredPartition c 0) :
    coloredOddPartSum Λ = 0 := by rw [Λ.eq_empty]; simp [coloredOddPartSum_def]

/-- Sum of all even part sizes (counted with multiplicity) in a `c`-colored partition `Λ` of `n`. -/
def coloredEvenPartSum {c : ℕ → ℕ} {n : ℕ} (Λ : Combinatorics.ColoredPartition c n) : ℕ :=
  ((Λ.parts.map Prod.fst).filter Even).sum
theorem coloredEvenPartSum_def {c : ℕ → ℕ} {n : ℕ} (Λ : Combinatorics.ColoredPartition c n) :
    coloredEvenPartSum Λ = ((Λ.parts.map Prod.fst).filter Even).sum := by rfl
@[simp] theorem coloredEvenPartSum_zero {c : ℕ → ℕ} (Λ : Combinatorics.ColoredPartition c 0) :
    coloredEvenPartSum Λ = 0 := by rw [Λ.eq_empty]; simp [coloredEvenPartSum_def]

/-- For any colored partition `Λ` of `n`, `coloredOddPartSum Λ + coloredEvenPartSum Λ = n`. -/
theorem coloredOddPartSum_add_coloredEvenPartSum {c : ℕ → ℕ} {n : ℕ}
    (Λ : Combinatorics.ColoredPartition c n) :
    coloredOddPartSum Λ + coloredEvenPartSum Λ = n := by
  rw [coloredOddPartSum_def, coloredEvenPartSum_def, multiset_filter_odd_eq_not_even, add_comm,
    ← Multiset.sum_add, Multiset.filter_add_not, Λ.parts_sum]

/-- Parity-signed part weight of a `c`-colored partition `Λ` of `n`. -/
def coloredPartSomeWeight {c : ℕ → ℕ} {n : ℕ} (Λ : Combinatorics.ColoredPartition c n) : ℤ :=
  (coloredOddPartSum Λ : ℤ) - (coloredEvenPartSum Λ : ℤ)
theorem coloredPartSomeWeight_def {c : ℕ → ℕ} {n : ℕ} (Λ : Combinatorics.ColoredPartition c n) :
    coloredPartSomeWeight Λ = (coloredOddPartSum Λ : ℤ) - (coloredEvenPartSum Λ : ℤ) := by rfl
@[simp] theorem coloredPartSomeWeight_zero {c : ℕ → ℕ} (Λ : Combinatorics.ColoredPartition c 0) :
    coloredPartSomeWeight Λ = 0 := by simp [coloredPartSomeWeight_def]

/-- Multiset-map representation of `coloredPartSomeWeight Λ`. -/
theorem coloredPartSomeWeight_eq_sum_map {c : ℕ → ℕ} {n : ℕ}
    (Λ : Combinatorics.ColoredPartition c n) :
    coloredPartSomeWeight Λ =
      (Λ.parts.map fun p : ℕ × ℕ ↦ (-1 : ℤ) ^ (p.1 + 1) * (p.1 : ℤ)).sum := by
  rw [coloredPartSomeWeight_def, coloredOddPartSum_def, coloredEvenPartSum_def,
    sum_filter_odd_sub_even_eq_sum_map, Multiset.map_map]; rfl

/-- Color-partition analogue $S_{\mathbf{c}}(n)$ summing `coloredPartSomeWeight Λ` over all
`c`-colored partitions `Λ` of `n`. -/
noncomputable def coloredSome (c : ℕ → ℕ) (n : ℕ) : ℤ :=
  ∑ Λ : Combinatorics.ColoredPartition c n, coloredPartSomeWeight Λ
theorem coloredSome_def (c : ℕ → ℕ) (n : ℕ) :
    coloredSome c n = ∑ Λ : Combinatorics.ColoredPartition c n, coloredPartSomeWeight Λ := by rfl
theorem coloredSome_eq_oddPartSum_sub_evenPartSum (c : ℕ → ℕ) (n : ℕ) :
    coloredSome c n = ((∑ Λ : Combinatorics.ColoredPartition c n, coloredOddPartSum Λ : ℕ) : ℤ) -
      ((∑ Λ : Combinatorics.ColoredPartition c n, coloredEvenPartSum Λ : ℕ) : ℤ) := by
  simp [coloredSome_def, coloredPartSomeWeight_def, Finset.sum_sub_distrib]
@[simp] theorem coloredSome_zero (c : ℕ → ℕ) : coloredSome c 0 = 0 := by simp [coloredSome_def]

/-- At constant color multiplicity `1`, `coloredSome (fun _ ↦ 1) n` coincides with `some n`. -/
theorem coloredSome_const_one (n : ℕ) : coloredSome (fun _ ↦ 1) n = some n := by
  rw [coloredSome_def, some_def, ← Equiv.sum_comp (Combinatorics.coloredPartitionConstOneEquiv n)]
  refine Finset.sum_congr rfl fun Λ _ ↦ ?_
  rw [coloredPartSomeWeight_def, partSomeWeight_def, coloredOddPartSum_def, oddPartSum_def,
    coloredEvenPartSum_def, evenPartSum_def,
    Combinatorics.coloredPartitionConstOneEquiv_apply_parts]

/-! ### Section 2: Sum of `t` Squares Carrier `sumOfSquaresCount` and Jacobi Bridges -/

/-- Finite set of integer tuples `x : Fin t → ℤ` satisfying $\sum_{i=0}^{t-1} x_i^2 = m$. -/
def sumOfSquaresFinset (t m : ℕ) : Finset (Fin t → ℤ) :=
  (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc (-(m : ℤ)) (m : ℤ)).filter
    fun x ↦ ∑ i : Fin t, (x i) ^ 2 = (m : ℤ)
theorem sumOfSquaresFinset_def (t m : ℕ) :
    sumOfSquaresFinset t m =
      (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc (-(m : ℤ)) (m : ℤ)).filter
        fun x ↦ ∑ i : Fin t, (x i) ^ 2 = (m : ℤ) := by rfl

private theorem int_mem_Icc_of_sq_le {a : ℤ} {m : ℕ} (h : a ^ 2 ≤ (m : ℤ)) :
    a ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
  rw [Finset.mem_Icc]
  have h1 : -a ^ 2 ≤ a := by rcases le_or_gt a 0 with _ | _ <;> nlinarith
  have h2 : a ≤ a ^ 2 := by rcases le_or_gt a 0 with _ | _ <;> nlinarith
  exact ⟨by linarith, by linarith⟩

@[simp, grind =] theorem mem_sumOfSquaresFinset_iff {t m : ℕ} {x : Fin t → ℤ} :
    x ∈ sumOfSquaresFinset t m ↔ ∑ i : Fin t, (x i) ^ 2 = (m : ℤ) := by
  rw [sumOfSquaresFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨And.right, fun h ↦ ⟨fun i ↦ int_mem_Icc_of_sq_le ?_, h⟩⟩
  rw [← h]; exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)

/-- Number $r_t(m)$ of representations of $m \in \mathbb{N}$ as an ordered sum of $t$ squares of
integers. -/
def sumOfSquaresCount (t m : ℕ) : ℕ := (sumOfSquaresFinset t m).card
theorem sumOfSquaresCount_def (t m : ℕ) :
    sumOfSquaresCount t m = (sumOfSquaresFinset t m).card := by rfl
@[simp] theorem sumOfSquaresCount_at_zero (t : ℕ) : sumOfSquaresCount t 0 = 1 := by
  rw [sumOfSquaresCount_def]
  have hset : sumOfSquaresFinset t 0 = {0} := by
    ext x; rw [mem_sumOfSquaresFinset_iff, Finset.mem_singleton, Nat.cast_zero]
    refine ⟨fun h ↦ funext fun i ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (x j)).mp h i (Finset.mem_univ i)),
      by rintro rfl; simp⟩
  rw [hset, Finset.card_singleton]
theorem sumOfSquaresCount_zero_of_pos {m : ℕ} (hm : 0 < m) : sumOfSquaresCount 0 m = 0 := by
  rw [sumOfSquaresCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx; rw [mem_sumOfSquaresFinset_iff] at hx; simp at hx; omega

private theorem coeff_ramanujanPhi_int_eq_card_Icc (n : ℕ) :
    (PowerSeries.ramanujanPhi ℤ).coeff n =
      (((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun a ↦ a ^ 2 = (n : ℤ)).card : ℤ) := by
  rw [PowerSeries.coeff_ramanujanPhi]
  split_ifs with h0 hsq
  · subst h0; decide
  · set s : ℤ := (Nat.sqrt n : ℤ)
    have hs_pos : 0 < s := by
      dsimp only [s]; exact_mod_cast Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero h0)
    have hs_sq : s ^ 2 = (n : ℤ) := by
      dsimp only [s]; exact_mod_cast hsq
    have hset : (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun a : ℤ ↦ a ^ 2 = (n : ℤ)) = {s, -s} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, ha⟩
        have hmul : (a - s) * (a + s) = 0 := by nlinarith
        rcases mul_eq_zero.mp hmul with h | h <;> [left; right] <;> omega
      · rintro (rfl | rfl)
        · exact ⟨int_mem_Icc_of_sq_le hs_sq.le, hs_sq⟩
        · exact ⟨int_mem_Icc_of_sq_le (by rw [neg_sq]; exact hs_sq.le), by rw [neg_sq]; exact hs_sq⟩
    rw [hset, Finset.card_pair (by omega : s ≠ -s)]; norm_num
  · symm
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro a ha; rw [Finset.mem_filter] at ha
    have habs : a.natAbs ^ 2 = n := by
      have : ((a.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by push_cast; rw [sq_abs]; exact ha.2
      exact_mod_cast this
    refine hsq ?_
    rw [← habs, sq a.natAbs, Nat.sqrt_eq, ← sq]

/-- Generating-series bridge: $[X^m]\,\varphi(X)^t = r_t(m)$ for all $t, m \in \mathbb{N}$. -/
theorem coeff_ramanujanPhi_pow (t m : ℕ) :
    ((PowerSeries.ramanujanPhi ℤ) ^ t).coeff m = (sumOfSquaresCount t m : ℤ) := by
  induction t generalizing m with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · simp [sumOfSquaresCount_zero_of_pos (Nat.pos_of_ne_zero hm), hm]
  | succ t ih =>
    rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp_rw [coeff_ramanujanPhi_int_eq_card_Icc, ih, ← Nat.cast_mul, ← Nat.cast_sum]
    congr 1
    have hbij : ∀ i ∈ Finset.range (m + 1),
        ((Finset.Icc (-(i : ℤ)) (i : ℤ)).filter fun a ↦ a ^ 2 = (i : ℤ)).card *
          sumOfSquaresCount t (m - i) =
        ((sumOfSquaresFinset (t + 1) m).filter fun x ↦ (x 0) ^ 2 = (i : ℤ)).card := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [sumOfSquaresCount_def, ← Finset.card_product]
      refine Finset.card_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_
      · intro ⟨a, y⟩ hp
        simp only [Finset.mem_product, Finset.mem_filter, mem_sumOfSquaresFinset_iff] at hp ⊢
        rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        have hsub : ((m - i : ℕ) : ℤ) = (m : ℤ) - (i : ℤ) := Int.ofNat_sub (by omega)
        exact ⟨by linarith [hp.1.2, hp.2], hp.1.2⟩
      · intro ⟨a₁, y₁⟩ _ ⟨a₂, y₂⟩ _ hEq
        have ha : a₁ = a₂ := by simpa using congrFun hEq 0
        have hy : y₁ = y₂ := funext fun j ↦ by simpa using congrFun hEq j.succ
        exact Prod.ext ha hy
      · intro x hx
        rw [Finset.mem_filter, mem_sumOfSquaresFinset_iff] at hx
        refine ⟨(x 0, Fin.tail x), ?_, Fin.cons_self_tail x⟩
        simp only [Finset.mem_product, Finset.mem_filter, mem_sumOfSquaresFinset_iff]
        have hsum := hx.1
        rw [Fin.sum_univ_succ] at hsum
        have hsub : ((m - i : ℕ) : ℤ) = (m : ℤ) - (i : ℤ) := Int.ofNat_sub (by omega)
        exact ⟨⟨int_mem_Icc_of_sq_le hx.2.le, hx.2⟩, by dsimp [Fin.tail]; linarith [hx.2]⟩
    rw [Finset.sum_congr rfl hbij, ← Finset.card_biUnion]
    · rw [sumOfSquaresCount_def]
      congr 1; ext x
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hx, _⟩; exact hx
      · intro hx
        have hsum := mem_sumOfSquaresFinset_iff.mp hx
        have hle : (x 0) ^ 2 ≤ (m : ℤ) := by
          rw [← hsum]; exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ 0)
        have habs : (x 0).natAbs ^ 2 ≤ m := by
          have : (((x 0).natAbs ^ 2 : ℕ) : ℤ) = (x 0) ^ 2 := by push_cast; exact sq_abs (x 0)
          omega
        exact ⟨(x 0).natAbs ^ 2, by omega, hx, by push_cast; exact (sq_abs (x 0)).symm⟩
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (by exact_mod_cast h1.2.symm.trans h2.2)

/-- Signed generating-series bridge: $[X^m]\,\varphi(-X)^t = (-1)^m r_t(m)$. -/
theorem coeff_rescale_neg_one_ramanujanPhi_pow (t m : ℕ) :
    ((PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) ^ t).coeff m =
      (-1 : ℤ) ^ m * (sumOfSquaresCount t m : ℤ) := by
  rw [← map_pow, PowerSeries.coeff_rescale, coeff_ramanujanPhi_pow]

private theorem ramanujanPhi_int_eq_svTheta3Series :
    PowerSeries.ramanujanPhi ℤ = TauCeti.svTheta3Series := by
  ext n
  rw [PowerSeries.coeff_ramanujanPhi, TauCeti.svTheta3Series_def, TauCeti.coeff_svNegX,
    TauCeti.coeff_svTheta4Series, sq]
  by_cases h0 : n = 0
  · subst h0; simp
  · by_cases hsq : Nat.sqrt n * Nat.sqrt n = n
    · simp only [h0, hsq, ↓reduceIte]
      have hpar : (-1 : ℤ) ^ n * (-1 : ℤ) ^ Nat.sqrt n = 1 := by
        set s := Nat.sqrt n
        rw [← pow_add, ← hsq]
        rcases Nat.even_or_odd s with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact Even.neg_one_pow ⟨2 * k ^ 2 + k, by rw [hk]; ring⟩
        · exact Even.neg_one_pow ⟨2 * k ^ 2 + 3 * k + 1, by rw [hk]; ring⟩
      calc (2 : ℤ) = 2 * ((-1 : ℤ) ^ n * (-1 : ℤ) ^ Nat.sqrt n) := by rw [hpar, mul_one]
        _ = (-1 : ℤ) ^ n * (2 * (-1 : ℤ) ^ Nat.sqrt n) := by ring
    · simp [h0, hsq]

/-- **Jacobi's two-squares formula**: for $n \ge 1$,
$r_2(n) = 4 \sum_{d \mid n,\, d\text{ odd}} (-1)^{(d - 1) / 2}$. -/
theorem sumOfSquaresCount_two_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (sumOfSquaresCount 2 n : ℤ) =
      4 * ∑ d ∈ n.divisors.filter Odd, (-1 : ℤ) ^ ((d - 1) / 2) := by
  have h1 := coeff_ramanujanPhi_pow 2 n
  rw [ramanujanPhi_int_eq_svTheta3Series, TauCeti.svTheta3Series_sq_eq, map_add,
    PowerSeries.coeff_one, show (4 : ℤ⟦X⟧) = PowerSeries.C 4 from rfl, PowerSeries.coeff_C_mul,
    TauCeti.coeff_svChi4Lambert] at h1
  have hn0 : n ≠ 0 := by omega
  simp only [hn0, ↓reduceIte, zero_add] at h1
  rw [← h1]; congr 1
  have hfilt : ∑ d ∈ n.divisors, TauCeti.chi4 d =
      ∑ d ∈ n.divisors.filter Odd, TauCeti.chi4 d := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot ↦ ?_
    have hev : Even d := Nat.not_odd_iff_even.mp fun ho ↦ hnot (Finset.mem_filter.mpr ⟨hd, ho⟩)
    obtain ⟨k, rfl⟩ := hev
    have hmod : (k + k) % 4 = 0 ∨ (k + k) % 4 = 2 := by omega
    rcases hmod with h | h <;> simp [TauCeti.chi4_def, h]
  rw [hfilt]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hd).2
  rw [show (2 * k + 1 - 1) / 2 = k by omega, TauCeti.chi4_def]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hmod : (2 * (m + m) + 1) % 4 = 1 := by omega
    simp [hmod, Even.neg_one_pow ⟨m, rfl⟩]
  · have hmod : (2 * (2 * m + 1) + 1) % 4 = 3 := by omega
    simp [hmod, Odd.neg_one_pow ⟨m, rfl⟩]

/-- **Jacobi's four-squares formula**: for $n \ge 1$,
$r_4(n) = 8 \sum_{d \mid n,\, 4 \nmid d} d$. -/
theorem sumOfSquaresCount_four_of_pos {n : ℕ} (hn : 1 ≤ n) :
    sumOfSquaresCount 4 n = 8 * ∑ d ∈ n.divisors.filter (fun d ↦ ¬ 4 ∣ d), d := by
  refine Nat.cast_injective (R := ℤ) ?_
  rw [← coeff_ramanujanPhi_pow 4 n, ramanujanPhi_int_eq_svTheta3Series,
    TauCeti.coeff_svTheta3Series_pow_four n hn, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]

/-! ### Section 3: Formal Power Series Generating Functions and Inner Series -/

/-- Ordinary generating series $\sum_{n \ge 0} \mathrm{SOME}(n) X^n \in \mathbb{Z}\llbracket X
\rrbracket$. -/
noncomputable def someSeries : ℤ⟦X⟧ := PowerSeries.mk some
theorem someSeries_def : someSeries = PowerSeries.mk some := by rfl
@[simp, grind =] theorem coeff_someSeries (n : ℕ) : someSeries.coeff n = some n :=
  PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_someSeries : someSeries.constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_someSeries, some_zero]

/-- Ordinary generating series $\sum_{n \ge 0} \mathrm{DSOME}(n) X^n \in \mathbb{Z}\llbracket X
\rrbracket$. -/
noncomputable def dsomeSeries : ℤ⟦X⟧ := PowerSeries.mk dsome
theorem dsomeSeries_def : dsomeSeries = PowerSeries.mk dsome := by rfl
@[simp, grind =] theorem coeff_dsomeSeries (n : ℕ) : dsomeSeries.coeff n = dsome n :=
  PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_dsomeSeries : dsomeSeries.constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_dsomeSeries, dsome_zero]

/-- Ordinary generating series $\sum_{n \ge 0} \overline{\mathrm{SOME}}(n) X^n \in
\mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def overpartitionSomeSeries : ℤ⟦X⟧ := PowerSeries.mk overpartitionSome
theorem overpartitionSomeSeries_def :
    overpartitionSomeSeries = PowerSeries.mk overpartitionSome := by rfl
@[simp, grind =] theorem coeff_overpartitionSomeSeries (n : ℕ) :
    overpartitionSomeSeries.coeff n = overpartitionSome n := PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_overpartitionSomeSeries :
    overpartitionSomeSeries.constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_overpartitionSomeSeries,
    overpartitionSome_zero]

/-- Ordinary generating series $\sum_{n \ge 0} S_{\mathbf{c}}(n) X^n \in \mathbb{Z}\llbracket X
\rrbracket$. -/
noncomputable def coloredSomeSeries (c : ℕ → ℕ) : ℤ⟦X⟧ := PowerSeries.mk (coloredSome c)
theorem coloredSomeSeries_def (c : ℕ → ℕ) :
    coloredSomeSeries c = PowerSeries.mk (coloredSome c) := by rfl
@[simp, grind =] theorem coeff_coloredSomeSeries (c : ℕ → ℕ) (n : ℕ) :
    (coloredSomeSeries c).coeff n = coloredSome c n := PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_coloredSomeSeries (c : ℕ → ℕ) :
    (coloredSomeSeries c).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coloredSomeSeries, coloredSome_zero]

/-- Formal power series expansion of $X^m / (1 + X^m)^2 = \sum_{k \ge 1} (-1)^{k-1} k X^{km}$
(vanishing at $m = 0$). -/
noncomputable def invOneAddXPowSqTerm (m : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if m ≠ 0 ∧ m ∣ n then (-1 : ℤ) ^ (n / m - 1) * ((n / m : ℕ) : ℤ) else 0
theorem invOneAddXPowSqTerm_def (m : ℕ) :
    invOneAddXPowSqTerm m =
      PowerSeries.mk fun n ↦
        if m ≠ 0 ∧ m ∣ n then (-1 : ℤ) ^ (n / m - 1) * ((n / m : ℕ) : ℤ) else 0 := by rfl
@[simp, grind =] theorem coeff_invOneAddXPowSqTerm (m n : ℕ) :
    (invOneAddXPowSqTerm m).coeff n =
      if m ≠ 0 ∧ m ∣ n then (-1 : ℤ) ^ (n / m - 1) * ((n / m : ℕ) : ℤ) else 0 :=
  PowerSeries.coeff_mk n _
@[simp] theorem invOneAddXPowSqTerm_zero : invOneAddXPowSqTerm 0 = 0 := by ext n; simp
@[simp] theorem constantCoeff_invOneAddXPowSqTerm (m : ℕ) :
    (invOneAddXPowSqTerm m).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_invOneAddXPowSqTerm]; simp

private noncomputable def altGeomSeries (m : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if m ≠ 0 ∧ m ∣ n then (-1 : ℤ) ^ (n / m) else 0

private theorem coeff_altGeomSeries (m n : ℕ) :
    (altGeomSeries m).coeff n = if m ≠ 0 ∧ m ∣ n then (-1 : ℤ) ^ (n / m) else 0 :=
  PowerSeries.coeff_mk n _

private theorem one_add_X_pow_mul_altGeomSeries {m : ℕ} (hm : m ≠ 0) :
    (1 + (PowerSeries.X : ℤ⟦X⟧) ^ m) * altGeomSeries m = 1 := by
  rw [add_mul, one_mul]; ext n
  rw [map_add, PowerSeries.coeff_X_pow_mul', coeff_altGeomSeries, PowerSeries.coeff_one]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hm]
  · simp only [hn, ↓reduceIte]
    by_cases hle : m ≤ n
    · simp only [hle, ↓reduceIte, coeff_altGeomSeries]
      by_cases hdvd : m ∣ n
      · obtain ⟨k, rfl⟩ := hdvd
        have hk : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ hn (by simp [hk0])
        have hsub : m * k - m = m * (k - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
        simp only [ne_eq, hm, not_false_eq_true, dvd_mul_right, and_self, ↓reduceIte, hsub,
          Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm)]
        conv_lhs => arg 1; rw [show k = (k - 1) + 1 by omega, pow_succ]
        ring
      · have hnd : ¬ m ∣ n - m := fun hd ↦
          hdvd (by rw [← Nat.sub_add_cancel hle]; exact dvd_add hd dvd_rfl)
        simp [hdvd, hnd]
    · have hnd : ¬ m ∣ n := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) (not_le.mp hle)
      simp [hle, hnd]

private theorem invOneAddXPowSqTerm_eq_X_pow_mul_altGeomSeries_sq {m : ℕ} (hm : m ≠ 0) :
    invOneAddXPowSqTerm m = (PowerSeries.X : ℤ⟦X⟧) ^ m * altGeomSeries m ^ 2 := by
  ext n; rw [coeff_invOneAddXPowSqTerm, PowerSeries.coeff_X_pow_mul']
  by_cases hle : m ≤ n
  · simp only [hle, ↓reduceIte, sq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_altGeomSeries]
    by_cases hdvd : m ∣ n
    · obtain ⟨k, rfl⟩ := hdvd
      have hk : 1 ≤ k := by nlinarith [Nat.pos_of_ne_zero hm]
      have hsub : m * k - m = m * (k - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
      rw [hsub, Nat.succ_eq_add_one]
      simp only [ne_eq, hm, not_false_eq_true, dvd_mul_right, and_self, ↓reduceIte, true_and,
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm)]
      have hfilt : ∑ i ∈ Finset.range (m * (k - 1) + 1),
          (if m ∣ i then (-1 : ℤ) ^ (i / m) else 0) *
            (if m ∣ m * (k - 1) - i then (-1 : ℤ) ^ ((m * (k - 1) - i) / m) else 0) =
          ∑ r ∈ Finset.range k, (-1 : ℤ) ^ (k - 1) := by
        rw [← Finset.sum_subset (Finset.filter_subset (m ∣ ·) (Finset.range (m * (k - 1) + 1)))
          fun i hi hnot ↦ by
            have hnd : ¬ m ∣ i := fun hd ↦ hnot (Finset.mem_filter.mpr ⟨hi, hd⟩)
            simp [hnd]]
        refine Finset.sum_nbij' (· / m) (m * ·) ?_ ?_ ?_ ?_ ?_
        · intro i hi; obtain ⟨hiR, r, rfl⟩ := Finset.mem_filter.mp hi
          rw [Finset.mem_range] at hiR ⊢
          rw [Nat.mul_div_cancel_left r (Nat.pos_of_ne_zero hm)]
          have : m * r ≤ m * (k - 1) := by omega
          have := Nat.le_of_mul_le_mul_left this (Nat.pos_of_ne_zero hm); omega
        · intro r hr; rw [Finset.mem_range] at hr
          have : m * r ≤ m * (k - 1) := Nat.mul_le_mul_left m (by omega)
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), dvd_mul_right m r⟩
        · intro i hi; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hi).2
        · intro r _; exact Nat.mul_div_cancel_left r (Nat.pos_of_ne_zero hm)
        · intro i hi; obtain ⟨hiR, r, rfl⟩ := Finset.mem_filter.mp hi
          rw [Finset.mem_range] at hiR
          have hrle : r ≤ k - 1 := Nat.le_of_mul_le_mul_left (by omega) (Nat.pos_of_ne_zero hm)
          have hrem : m * (k - 1) - m * r = m * (k - 1 - r) :=
            (Nat.mul_sub_left_distrib m (k - 1) r).symm
          simp only [dvd_mul_right, ↓reduceIte, hrem,
            Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm), ← pow_add,
            Nat.add_sub_of_le hrle]
      rw [hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    · simp only [ne_eq, hm, not_false_eq_true, hdvd, and_false, ↓reduceIte, true_and]
      symm; refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      split_ifs with h1 h2
      · exfalso; refine hdvd ?_
        have htot : m ∣ i + (n - m - i) := dvd_add h1 h2
        rw [Nat.add_sub_cancel' (by omega)] at htot
        simpa [Nat.sub_add_cancel hle] using dvd_add htot dvd_rfl
      · simp
      · simp
      · simp
  · rcases eq_or_ne n 0 with rfl | hn
    · simp [hle]
    · have hnd : ¬ m ∣ n := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) (not_le.mp hle)
      simp [hle, hnd]

/-- Denominator-clearing identity $(1 + X^m)^2 \cdot \mathrm{invOneAddXPowSqTerm}(m) = X^m$ for
$m \ne 0$. -/
theorem one_add_X_pow_sq_mul_invOneAddXPowSqTerm {m : ℕ} (hm : m ≠ 0) :
    (1 + (PowerSeries.X : ℤ⟦X⟧) ^ m) ^ 2 * invOneAddXPowSqTerm m = PowerSeries.X ^ m := by
  rw [invOneAddXPowSqTerm_eq_X_pow_mul_altGeomSeries_sq hm]
  calc (1 + (PowerSeries.X : ℤ⟦X⟧) ^ m) ^ 2 * (PowerSeries.X ^ m * altGeomSeries m ^ 2)
      = PowerSeries.X ^ m * ((1 + PowerSeries.X ^ m) * altGeomSeries m) ^ 2 := by ring
    _ = PowerSeries.X ^ m := by rw [one_add_X_pow_mul_altGeomSeries hm]; ring

private theorem expand_two_invOneAddXPowSqTerm (m : ℕ) :
    PowerSeries.expand 2 (NeZero.ne 2) (invOneAddXPowSqTerm m) = invOneAddXPowSqTerm (2 * m) := by
  ext n; rw [PowerSeries.coeff_expand, coeff_invOneAddXPowSqTerm]
  by_cases h2 : 2 ∣ n
  · obtain ⟨k, rfl⟩ := h2
    rw [ite_eq_left (dvd_mul_right 2 k), Nat.mul_div_cancel_left k two_pos,
      coeff_invOneAddXPowSqTerm]
    by_cases hm : m = 0
    · subst hm; simp
    · simp [hm, mul_dvd_mul_iff_left (NeZero.ne 2), Nat.mul_div_mul_left k m two_pos]
  · have hnot : ¬ (2 * m ∣ n) := fun hd ↦ h2 (dvd_trans (dvd_mul_right 2 m) hd)
    simp [h2, hnot]

/-- Divisor-sum formal series $\sum_{n \ge 1} \sigma(n) X^n \in \mathbb{Z}\llbracket X \rrbracket$.
-/
noncomputable def sigmaSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (ArithmeticFunction.sigma 1 n : ℤ)
theorem sigmaSeries_def :
    sigmaSeries =
      PowerSeries.mk fun n ↦ if n = 0 then 0 else (ArithmeticFunction.sigma 1 n : ℤ) := by rfl
@[simp, grind =] theorem coeff_sigmaSeries (n : ℕ) :
    sigmaSeries.coeff n = if n = 0 then 0 else (ArithmeticFunction.sigma 1 n : ℤ) :=
  PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_sigmaSeries : sigmaSeries.constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_sigmaSeries]; simp

theorem sigmaSeries_eq_lambertSeries :
    sigmaSeries = PaperLib.PowerSeries.lambertSeries (fun d ↦ (d : ℤ)) := by
  ext n; rw [coeff_sigmaSeries, PaperLib.PowerSeries.coeff_lambertSeries]
  rcases eq_or_ne n 0 with rfl | hn <;> simp [*, ArithmeticFunction.sigma_apply]

/-- Inner rational series $\sum_{m \ge 1} \frac{X^m}{(1 + X^m)^2} = \sum_{n \ge 1}
(\sum_{d \mid n} (-1)^{d - 1} d) X^n$. -/
noncomputable def someInnerSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ d ∈ n.divisors, (-1 : ℤ) ^ (d - 1) * (d : ℤ)
theorem someInnerSeries_def :
    someInnerSeries =
      PowerSeries.mk fun n ↦ ∑ d ∈ n.divisors, (-1 : ℤ) ^ (d - 1) * (d : ℤ) := by rfl
@[simp, grind =] theorem coeff_someInnerSeries (n : ℕ) :
    someInnerSeries.coeff n = ∑ d ∈ n.divisors, (-1 : ℤ) ^ (d - 1) * (d : ℤ) :=
  PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_someInnerSeries : someInnerSeries.constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_someInnerSeries]; simp

theorem someInnerSeries_eq_lambertSeries :
    someInnerSeries =
      PaperLib.PowerSeries.lambertSeries (fun d ↦ (-1 : ℤ) ^ (d + 1) * (d : ℤ)) := by
  ext n; rw [coeff_someInnerSeries, PaperLib.PowerSeries.coeff_lambertSeries]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
  rw [show d + 1 = (d - 1) + 2 by omega, pow_add]; norm_num

/-- Alternating inner rational series $\sum_{m \ge 1} \frac{(-1)^{m - 1} X^m}{(1 + X^m)^2} =
\sum_{n \ge 1} (\sum_{d \mid n} (-1)^{d + n / d} d) X^n$. -/
noncomputable def dsomeInnerSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ d ∈ n.divisors, (-1 : ℤ) ^ (d + n / d) * (d : ℤ)
theorem dsomeInnerSeries_def :
    dsomeInnerSeries =
      PowerSeries.mk fun n ↦ ∑ d ∈ n.divisors, (-1 : ℤ) ^ (d + n / d) * (d : ℤ) := by rfl
@[simp, grind =] theorem coeff_dsomeInnerSeries (n : ℕ) :
    dsomeInnerSeries.coeff n = ∑ d ∈ n.divisors, (-1 : ℤ) ^ (d + n / d) * (d : ℤ) :=
  PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_dsomeInnerSeries : dsomeInnerSeries.constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_dsomeInnerSeries]; simp

/-- Odd-index inner rational series $\sum_{m \ge 1} \frac{X^{2m - 1}}{(1 + X^{2m - 1})^2}$. -/
noncomputable def oddSomeInnerSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ d ∈ n.divisors.filter Odd, (-1 : ℤ) ^ (n / d - 1) * ((n / d : ℕ) : ℤ)
theorem oddSomeInnerSeries_def :
    oddSomeInnerSeries =
      PowerSeries.mk fun n ↦
        ∑ d ∈ n.divisors.filter Odd, (-1 : ℤ) ^ (n / d - 1) * ((n / d : ℕ) : ℤ) := by rfl
@[simp, grind =] theorem coeff_oddSomeInnerSeries (n : ℕ) :
    oddSomeInnerSeries.coeff n =
      ∑ d ∈ n.divisors.filter Odd, (-1 : ℤ) ^ (n / d - 1) * ((n / d : ℕ) : ℤ) :=
  PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_oddSomeInnerSeries : oddSomeInnerSeries.constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_oddSomeInnerSeries]; simp

private theorem coeff_invOneAddXPowSqTerm_eq_zero_of_gt {m n : ℕ} (hgt : n < m) :
    (invOneAddXPowSqTerm m).coeff n = 0 := by
  rw [coeff_invOneAddXPowSqTerm]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) hgt]

private theorem sum_Icc_coeff_someInnerSeries {n M : ℕ} (hM : n ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, (invOneAddXPowSqTerm m).coeff n = someInnerSeries.coeff n := by
  rw [coeff_someInnerSeries]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · calc ∑ m ∈ Finset.Icc 1 M, (invOneAddXPowSqTerm m).coeff n
        = ∑ m ∈ (Finset.Icc 1 M).filter (· ∣ n),
            (-1 : ℤ) ^ (n / m - 1) * ((n / m : ℕ) : ℤ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
          simp [coeff_invOneAddXPowSqTerm, hm0]
      _ = ∑ m ∈ n.divisors, (-1 : ℤ) ^ (n / m - 1) * ((n / m : ℕ) : ℤ) := by
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
          exact ⟨fun ⟨_, hd⟩ ↦ ⟨hd, hn⟩, fun ⟨hd, _⟩ ↦
            ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn),
              (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans hM⟩, hd⟩⟩
      _ = ∑ d ∈ n.divisors, (-1 : ℤ) ^ (d - 1) * (d : ℤ) :=
          Nat.sum_div_divisors n fun d ↦ (-1 : ℤ) ^ (d - 1) * (d : ℤ)

private theorem sum_Icc_coeff_dsomeInnerSeries {n M : ℕ} (hM : n ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, (-1 : ℤ) ^ (m - 1) * (invOneAddXPowSqTerm m).coeff n =
      dsomeInnerSeries.coeff n := by
  rw [coeff_dsomeInnerSeries]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · calc ∑ m ∈ Finset.Icc 1 M, (-1 : ℤ) ^ (m - 1) * (invOneAddXPowSqTerm m).coeff n
        = ∑ m ∈ n.divisors, (-1 : ℤ) ^ (m - 1) * ((-1 : ℤ) ^ (n / m - 1) * ((n / m : ℕ) : ℤ)) := by
          have hfilt : (Finset.Icc 1 M).filter (· ∣ n) = n.divisors := by
            ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
            exact ⟨fun ⟨_, hd⟩ ↦ ⟨hd, hn⟩, fun ⟨hd, _⟩ ↦
              ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn),
                (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans hM⟩, hd⟩⟩
          rw [← hfilt, Finset.sum_filter]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
          simp [coeff_invOneAddXPowSqTerm, hm0]
      _ = ∑ m ∈ n.divisors, (-1 : ℤ) ^ (n / m + n / (n / m)) * ((n / m : ℕ) : ℤ) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hdvd : m ∣ n := Nat.dvd_of_mem_divisors hm
          have hm1 : 1 ≤ m := Nat.pos_of_mem_divisors hm
          have hq1 : 1 ≤ n / m := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) hm1
          rw [Nat.div_div_self hdvd hn, ← mul_assoc, ← pow_add]
          have hp2 : (-1 : ℤ) ^ (n / m + m) = (-1 : ℤ) ^ ((m - 1) + (n / m - 1)) := by
            rw [show n / m + m = (m - 1) + (n / m - 1) + 2 by omega, pow_add]; norm_num
          rw [hp2]
      _ = ∑ d ∈ n.divisors, (-1 : ℤ) ^ (d + n / d) * (d : ℤ) :=
          Nat.sum_div_divisors n fun d ↦ (-1 : ℤ) ^ (d + n / d) * (d : ℤ)

private theorem sum_Icc_coeff_oddSomeInnerSeries {n M : ℕ} (hM : n ≤ M) :
    ∑ m ∈ (Finset.Icc 1 M).filter Odd, (invOneAddXPowSqTerm m).coeff n =
      oddSomeInnerSeries.coeff n := by
  rw [coeff_oddSomeInnerSeries]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · calc ∑ m ∈ (Finset.Icc 1 M).filter Odd, (invOneAddXPowSqTerm m).coeff n
        = ∑ m ∈ ((Finset.Icc 1 M).filter Odd).filter (· ∣ n),
            (-1 : ℤ) ^ (n / m - 1) * ((n / m : ℕ) : ℤ) := by
          rw [Finset.sum_filter (p := (· ∣ n))]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1; omega
          simp [coeff_invOneAddXPowSqTerm, hm0]
      _ = ∑ d ∈ n.divisors.filter Odd, (-1 : ℤ) ^ (n / d - 1) * ((n / d : ℕ) : ℤ) := by
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
          exact ⟨fun ⟨⟨_, ho⟩, hd⟩ ↦ ⟨⟨hd, hn⟩, ho⟩, fun ⟨⟨hd, _⟩, ho⟩ ↦
            ⟨⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn),
              (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans hM⟩, ho⟩, hd⟩⟩

/-- Coefficientwise convergence $\sum_{m \ge 0} \frac{X^{m+1}}{(1 + X^{m+1})^2} =
\mathrm{someInnerSeries}$ in `PowerSeries.WithPiTopology`. -/
theorem hasSum_someInnerSeries :
    HasSum (fun m : ℕ ↦ invOneAddXPowSqTerm (m + 1)) someInnerSeries := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  have hvanish : ∀ m ∉ Finset.range n, (invOneAddXPowSqTerm (m + 1)).coeff n = 0 := fun m hm ↦
    coeff_invOneAddXPowSqTerm_eq_zero_of_gt (by rw [Finset.mem_range] at hm; omega)
  have hfin : ∑ m ∈ Finset.range n, (invOneAddXPowSqTerm (m + 1)).coeff n =
      someInnerSeries.coeff n := by
    rw [← sum_Icc_coeff_someInnerSeries le_rfl]
    exact Finset.sum_nbij' (· + 1) (· - 1)
      (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hm; omega⟩)
      (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
      (fun _ _ ↦ by omega) (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega) (fun _ _ ↦ rfl)
  exact hfin ▸ hasSum_sum_of_ne_finset_zero hvanish

/-- Coefficientwise convergence $\sum_{m \ge 0} (-1)^m \frac{X^{m+1}}{(1 + X^{m+1})^2} =
\mathrm{dsomeInnerSeries}$ in `PowerSeries.WithPiTopology`. -/
theorem hasSum_dsomeInnerSeries :
    HasSum (fun m : ℕ ↦ (-1 : ℤ) ^ m • invOneAddXPowSqTerm (m + 1)) dsomeInnerSeries := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  have hvanish : ∀ m ∉ Finset.range n,
      ((-1 : ℤ) ^ m • invOneAddXPowSqTerm (m + 1)).coeff n = 0 := fun m hm ↦ by
    rw [map_zsmul,
      coeff_invOneAddXPowSqTerm_eq_zero_of_gt (by rw [Finset.mem_range] at hm; omega), smul_zero]
  have hfin : ∑ m ∈ Finset.range n, ((-1 : ℤ) ^ m • invOneAddXPowSqTerm (m + 1)).coeff n =
      dsomeInnerSeries.coeff n := by
    rw [← sum_Icc_coeff_dsomeInnerSeries le_rfl]
    exact Finset.sum_nbij' (· + 1) (· - 1)
      (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hm; omega⟩)
      (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
      (fun _ _ ↦ by omega) (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega)
      (fun m _ ↦ by rw [map_zsmul, smul_eq_mul, Nat.add_sub_cancel])
  exact hfin ▸ hasSum_sum_of_ne_finset_zero hvanish

/-- Coefficientwise convergence $\sum_{m \ge 0} \frac{X^{2m+1}}{(1 + X^{2m+1})^2} =
\mathrm{oddSomeInnerSeries}$ in `PowerSeries.WithPiTopology`. -/
theorem hasSum_oddSomeInnerSeries :
    HasSum (fun m : ℕ ↦ invOneAddXPowSqTerm (2 * m + 1)) oddSomeInnerSeries := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  have hvanish : ∀ m ∉ Finset.range n, (invOneAddXPowSqTerm (2 * m + 1)).coeff n = 0 := fun m hm ↦
    coeff_invOneAddXPowSqTerm_eq_zero_of_gt (by rw [Finset.mem_range] at hm; omega)
  have hfin : ∑ m ∈ Finset.range n, (invOneAddXPowSqTerm (2 * m + 1)).coeff n =
      oddSomeInnerSeries.coeff n := by
    rw [← sum_Icc_coeff_oddSomeInnerSeries (show n ≤ 2 * n by omega)]
    refine Finset.sum_nbij' (fun m ↦ 2 * m + 1) (fun k ↦ k / 2) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro m hm; rw [Finset.mem_range] at hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨m, rfl⟩⟩
    · intro k hk; obtain ⟨hkI, m, rfl⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_Icc] at hkI; exact Finset.mem_range.mpr (by omega)
    · intro m _; omega
    · intro k hk; obtain ⟨_, m, rfl⟩ := Finset.mem_filter.mp hk; omega
  exact hfin ▸ hasSum_sum_of_ne_finset_zero hvanish

/-- Divisor-sum identity $\mathrm{someInnerSeries} = \sigma(X) - 4 \sigma(X^2)$. -/
theorem someInnerSeries_eq_sigmaSeries_sub :
    someInnerSeries = sigmaSeries - 4 * PowerSeries.expand 2 (NeZero.ne 2) sigmaSeries := by
  ext n
  rw [coeff_someInnerSeries, map_sub, coeff_sigmaSeries,
    show (4 : ℤ⟦X⟧) = PowerSeries.C 4 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_expand]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, ↓reduceIte, ArithmeticFunction.sigma_apply, pow_one, Nat.cast_sum]
    have hsplit : ∑ d ∈ n.divisors, (-1 : ℤ) ^ (d - 1) * (d : ℤ) =
        (∑ d ∈ n.divisors, (d : ℤ)) - 2 * ∑ d ∈ n.divisors.filter Even, (d : ℤ) := by
      rw [← Finset.sum_filter_add_sum_filter_not n.divisors Even (fun d ↦ (-1 : ℤ) ^ (d - 1) * d),
        ← Finset.sum_filter_add_sum_filter_not n.divisors Even (fun d ↦ (d : ℤ))]
      have hev : ∑ d ∈ n.divisors.filter Even, (-1 : ℤ) ^ (d - 1) * (d : ℤ) =
          -(∑ d ∈ n.divisors.filter Even, (d : ℤ)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun d hd ↦ ?_
        obtain ⟨hd_div, k, rfl⟩ := Finset.mem_filter.mp hd
        have hk1 : 1 ≤ k := by have := Nat.pos_of_mem_divisors hd_div; omega
        rw [Odd.neg_one_pow ⟨k - 1, by omega⟩]; ring
      have hodd : ∑ d ∈ n.divisors.filter (fun d ↦ ¬ Even d), (-1 : ℤ) ^ (d - 1) * (d : ℤ) =
          ∑ d ∈ n.divisors.filter (fun d ↦ ¬ Even d), (d : ℤ) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        obtain ⟨_, hne⟩ := Finset.mem_filter.mp hd
        obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hne
        rw [Even.neg_one_pow ⟨k, by omega⟩, one_mul]
      rw [hev, hodd]; ring
    rw [hsplit]
    by_cases h2 : 2 ∣ n
    · obtain ⟨i, rfl⟩ := h2
      have hi0 : i ≠ 0 := fun h0 ↦ hn (by simp [h0])
      rw [ite_eq_left (dvd_mul_right 2 i), Nat.mul_div_cancel_left i two_pos, coeff_sigmaSeries,
        ite_eq_right hi0, ArithmeticFunction.sigma_apply]
      simp only [pow_one, Nat.cast_sum]
      have heven_div : ∑ d ∈ (2 * i).divisors.filter Even, (d : ℤ) =
          2 * ∑ e ∈ i.divisors, (e : ℤ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij' (· / 2) (2 * ·) ?_ ?_ ?_ ?_ ?_
        · intro d hd; obtain ⟨hd_div, hd_ev⟩ := Finset.mem_filter.mp hd
          obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hd_ev
          rw [Nat.mem_divisors] at hd_div ⊢
          rw [Nat.mul_div_cancel_left k two_pos]
          exact ⟨(mul_dvd_mul_iff_left (NeZero.ne 2)).mp hd_div.1, hi0⟩
        · intro e he; rw [Nat.mem_divisors] at he
          exact Finset.mem_filter.mpr
            ⟨Nat.mem_divisors.mpr ⟨mul_dvd_mul_left 2 he.1, hn⟩, even_two_mul e⟩
        · intro d hd; exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Finset.mem_filter.mp hd).2)
        · intro e _; exact Nat.mul_div_cancel_left e two_pos
        · intro d hd; obtain ⟨_, hd_ev⟩ := Finset.mem_filter.mp hd
          obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hd_ev
          rw [Nat.mul_div_cancel_left k two_pos]; push_cast; ring
      rw [heven_div]; ring
    · have hempty : n.divisors.filter Even = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro d hd h_ev
        obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp h_ev
        exact h2 (dvd_trans (dvd_mul_right 2 k) (Nat.dvd_of_mem_divisors hd))
      simp [h2, hempty]

private theorem sum_even_Icc_eq {n : ℕ} (g : ℕ → ℤ) :
    ∑ m ∈ (Finset.Icc 1 (2 * n)).filter (fun m ↦ ¬ Odd m), g m =
      ∑ k ∈ Finset.Icc 1 n, g (2 * k) := by
  refine Finset.sum_nbij' (· / 2) (2 * ·) ?_ ?_ ?_ ?_ ?_
  · intro m hm; obtain ⟨hmI, hno⟩ := Finset.mem_filter.mp hm
    obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hno)
    rw [Finset.mem_Icc] at hmI ⊢; omega
  · intro k hk; rw [Finset.mem_Icc] at hk
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.not_odd_iff_even.mpr (even_two_mul k)⟩
  · intro m hm
    exact Nat.mul_div_cancel'
      (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hm).2))
  · intro k _; exact Nat.mul_div_cancel_left k two_pos
  · intro m hm
    rw [Nat.mul_div_cancel'
      (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hm).2))]

private theorem sum_even_coeff_invOneAddXPowSqTerm (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        (PowerSeries.expand 2 (NeZero.ne 2) (invOneAddXPowSqTerm k)).coeff n =
      (PowerSeries.expand 2 (NeZero.ne 2) someInnerSeries).coeff n := by
  rw [PowerSeries.coeff_expand]
  by_cases h2 : 2 ∣ n
  · rw [ite_eq_left h2, ← sum_Icc_coeff_someInnerSeries (Nat.div_le_self n 2)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [PowerSeries.coeff_expand, ite_eq_left h2]
  · rw [ite_eq_right h2]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [PowerSeries.coeff_expand, ite_eq_right h2]

private theorem someInnerSeries_eq_odd_add_expand :
    someInnerSeries =
      oddSomeInnerSeries + PowerSeries.expand 2 (NeZero.ne 2) someInnerSeries := by
  ext n; rw [map_add, ← sum_even_coeff_invOneAddXPowSqTerm,
    ← sum_Icc_coeff_someInnerSeries (show n ≤ 2 * n by omega),
    ← sum_Icc_coeff_oddSomeInnerSeries (show n ≤ 2 * n by omega),
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2 * n)) Odd, sum_even_Icc_eq]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ (expand_two_invOneAddXPowSqTerm k) ▸ rfl

private theorem dsomeInnerSeries_eq_odd_sub_expand :
    dsomeInnerSeries =
      oddSomeInnerSeries - PowerSeries.expand 2 (NeZero.ne 2) someInnerSeries := by
  ext n; rw [map_sub, ← sum_even_coeff_invOneAddXPowSqTerm,
    ← sum_Icc_coeff_dsomeInnerSeries (show n ≤ 2 * n by omega),
    ← sum_Icc_coeff_oddSomeInnerSeries (show n ≤ 2 * n by omega),
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2 * n)) Odd, sum_even_Icc_eq]
  have hodd : ∑ m ∈ (Finset.Icc 1 (2 * n)).filter Odd,
      (-1 : ℤ) ^ (m - 1) * (invOneAddXPowSqTerm m).coeff n =
      ∑ m ∈ (Finset.Icc 1 (2 * n)).filter Odd, (invOneAddXPowSqTerm m).coeff n :=
    Finset.sum_congr rfl fun m hm ↦ by
      obtain ⟨_, k, rfl⟩ := Finset.mem_filter.mp hm; rw [Even.neg_one_pow ⟨k, by omega⟩, one_mul]
  have hev : ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (2 * k - 1) * (invOneAddXPowSqTerm (2 * k)).coeff n =
      -(∑ k ∈ Finset.Icc 1 n,
        (PowerSeries.expand 2 (NeZero.ne 2) (invOneAddXPowSqTerm k)).coeff n) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [Odd.neg_one_pow ⟨k - 1, by omega⟩, expand_two_invOneAddXPowSqTerm]; ring
  rw [hodd, hev, sub_eq_add_neg]

/-- Algebraic relation $\mathrm{dsomeInnerSeries} = \mathrm{someInnerSeries} - 2 \cdot
\mathrm{someInnerSeries}(X^2)$. -/
theorem dsomeInnerSeries_eq_someInnerSeries_sub :
    dsomeInnerSeries =
      someInnerSeries - 2 * PowerSeries.expand 2 (NeZero.ne 2) someInnerSeries := by
  calc dsomeInnerSeries
      = oddSomeInnerSeries - PowerSeries.expand 2 (NeZero.ne 2) someInnerSeries :=
        dsomeInnerSeries_eq_odd_sub_expand
    _ = (oddSomeInnerSeries + PowerSeries.expand 2 (NeZero.ne 2) someInnerSeries) -
          2 * PowerSeries.expand 2 (NeZero.ne 2) someInnerSeries := by ring
    _ = someInnerSeries - 2 * PowerSeries.expand 2 (NeZero.ne 2) someInnerSeries := by
        rw [← someInnerSeries_eq_odd_add_expand]

/-- Algebraic relation $2 \cdot \mathrm{oddSomeInnerSeries} = \mathrm{someInnerSeries} +
\mathrm{dsomeInnerSeries}$. -/
theorem two_mul_oddSomeInnerSeries_eq :
    2 * oddSomeInnerSeries = someInnerSeries + dsomeInnerSeries := by
  rw [someInnerSeries_eq_odd_add_expand, dsomeInnerSeries_eq_odd_sub_expand]; ring

/-! ### Combinatorial Double-Counting Generating-Function Factorizations -/

private theorem coloredPartSomeWeight_eq_sum_count {c : ℕ → ℕ} {n : ℕ}
    (Λ : Combinatorics.ColoredPartition c n) :
    coloredPartSomeWeight Λ =
      ∑ j ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (j + 1) * (j : ℤ) *
        ∑ col ∈ Finset.range (c j), (Λ.parts.count (j, col) : ℤ) := by
  rw [coloredPartSomeWeight_eq_sum_map]
  have hgen : ∀ (s : Multiset (ℕ × ℕ)),
      (∀ p ∈ s, 1 ≤ p.1 ∧ p.1 ≤ n ∧ p.2 < c p.1) →
      (s.map fun p : ℕ × ℕ ↦ (-1 : ℤ) ^ (p.1 + 1) * (p.1 : ℤ)).sum =
        ∑ j ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (j + 1) * (j : ℤ) *
          ∑ col ∈ Finset.range (c j), (s.count (j, col) : ℤ) := by
    intro s; induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      intro hmem
      have ha : 1 ≤ a.1 ∧ a.1 ≤ n ∧ a.2 < c a.1 := hmem a (Multiset.mem_cons_self a s)
      rw [Multiset.map_cons, Multiset.sum_cons,
        ih fun p hp ↦ hmem p (Multiset.mem_cons_of_mem hp)]
      have hcnt : ∀ j ∈ Finset.Icc 1 n,
          (-1 : ℤ) ^ (j + 1) * (j : ℤ) *
            ∑ col ∈ Finset.range (c j), (((a ::ₘ s).count (j, col) : ℕ) : ℤ) =
          (-1 : ℤ) ^ (j + 1) * (j : ℤ) *
            ∑ col ∈ Finset.range (c j), (s.count (j, col) : ℤ) +
          if j = a.1 then (-1 : ℤ) ^ (a.1 + 1) * (a.1 : ℤ) else 0 := by
        intro j _
        simp_rw [Multiset.count_cons, Nat.cast_add, Finset.sum_add_distrib, mul_add]; congr 1
        by_cases hja : j = a.1
        · subst hja; rw [ite_eq_left rfl, Finset.sum_eq_single a.2]
          · simp
          · intro col _ hne; simp [Prod.ext_iff, hne]
          · intro hnot; exact absurd (Finset.mem_range.mpr ha.2.2) hnot
        · rw [ite_eq_right hja, Finset.sum_eq_zero fun col _ ↦ by simp [Prod.ext_iff, hja],
            mul_zero]
      rw [Finset.sum_congr rfl hcnt, Finset.sum_add_distrib, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_Icc.mpr ⟨ha.1, ha.2.1⟩), add_comm]
  exact hgen Λ.parts fun p hp ↦ ⟨Λ.parts_pos hp, Λ.le_of_mem_parts hp, Λ.parts_color hp⟩

private noncomputable def coloredPartCountSeries (c : ℕ → ℕ) (j col : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ Λ : Combinatorics.ColoredPartition c n, (Λ.parts.count (j, col) : ℤ)

private theorem one_sub_X_pow_mul_coloredPartCountSeries (c : ℕ → ℕ) {j col : ℕ}
    (hj : 1 ≤ j) (hcol : col < c j) :
    (1 - (PowerSeries.X : ℤ⟦X⟧) ^ j) * coloredPartCountSeries c j col =
      PowerSeries.X ^ j * PowerSeries.weightedPartitionSeries ℤ c := by
  rw [sub_mul, one_mul]; ext n
  rw [map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
    coloredPartCountSeries, PowerSeries.coeff_mk, PowerSeries.coeff_weightedPartitionSeries]
  by_cases hle : j ≤ n
  · simp only [hle, ↓reduceIte, PowerSeries.coeff_mk]
    have hfilt : (∑ Λ : Combinatorics.ColoredPartition c n, (Λ.parts.count (j, col) : ℤ)) =
        ∑ Λ ∈ Finset.univ.filter (fun Λ : Combinatorics.ColoredPartition c n ↦
          (j, col) ∈ Λ.parts), (Λ.parts.count (j, col) : ℤ) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun Λ _ hnot ↦ ?_
      have hnm : (j, col) ∉ Λ.parts := fun hm ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      simp [Multiset.count_eq_zero_of_notMem hnm]
    have hbij : ∑ Λ ∈ Finset.univ.filter (fun Λ : Combinatorics.ColoredPartition c n ↦
          (j, col) ∈ Λ.parts), (Λ.parts.count (j, col) : ℤ) =
        ∑ Δ : Combinatorics.ColoredPartition c (n - j), ((Δ.parts.count (j, col) : ℤ) + 1) := by
      refine Finset.sum_bij (fun Λ hΛ ↦ Λ.erasePart j col (Finset.mem_filter.mp hΛ).2)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro Λ₁ h₁ Λ₂ h₂ hEq
        have hc1 := congrArg Combinatorics.ColoredPartition.parts
          (Λ₁.insertPart_erasePart (Finset.mem_filter.mp h₁).2)
        have hc2 := congrArg Combinatorics.ColoredPartition.parts
          (Λ₂.insertPart_erasePart (Finset.mem_filter.mp h₂).2)
        simp only [Combinatorics.ColoredPartition.cast_parts,
          Combinatorics.ColoredPartition.insertPart_parts, hEq] at hc1 hc2
        ext1; exact hc1.symm.trans hc2
      · intro Δ _
        set Λ : Combinatorics.ColoredPartition c n :=
          (Δ.insertPart j col hj hcol).cast (Nat.sub_add_cancel hle)
        refine ⟨Λ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Λ]⟩, ?_⟩
        ext1; simp [Λ, Multiset.erase_cons_head]
      · intro Λ hΛ
        have hc := congrArg (Multiset.count (j, col))
          (Multiset.cons_erase (Finset.mem_filter.mp hΛ).2)
        simp only [Multiset.count_cons_self] at hc
        rw [Combinatorics.ColoredPartition.erasePart_parts, ← hc, Nat.cast_add, Nat.cast_one]
    rw [hfilt, hbij, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Combinatorics.card_coloredPartition, nsmul_eq_mul, mul_one]
    ring
  · simp only [hle, ↓reduceIte, sub_zero]
    exact Finset.sum_eq_zero fun Λ _ ↦ by
      have hnm : (j, col) ∉ Λ.parts := fun hm ↦ hle (Λ.le_of_mem_parts hm)
      simp [Multiset.count_eq_zero_of_notMem hnm]

private theorem sum_coloredPartCount_eq (c : ℕ → ℕ) {j col : ℕ} (hj : 1 ≤ j) (hcol : col < c j)
    (n : ℕ) :
    (∑ Λ : Combinatorics.ColoredPartition c n, (Λ.parts.count (j, col) : ℤ)) =
      ∑ k ∈ (Finset.Icc 1 n).filter (j ∣ ·),
        (Combinatorics.weightedPartitionCount c (n - k) : ℤ) := by
  have hj0 : j ≠ 0 := by omega
  have hu : IsUnit (1 - (PowerSeries.X : ℤ⟦X⟧) ^ j) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_X_pow,
      ite_eq_right hj0.symm, sub_zero]
    exact isUnit_one
  have heq : coloredPartCountSeries c j col =
      (PowerSeries.X ^ j * TauCeti.svInvOneSubXPow j) *
        PowerSeries.weightedPartitionSeries ℤ c :=
    hu.mul_left_cancel <| by
      rw [one_sub_X_pow_mul_coloredPartCountSeries c hj hcol]
      symm
      calc (1 - (PowerSeries.X : ℤ⟦X⟧) ^ j) *
              (PowerSeries.X ^ j * TauCeti.svInvOneSubXPow j *
                PowerSeries.weightedPartitionSeries ℤ c)
          = PowerSeries.X ^ j * ((1 - PowerSeries.X ^ j) * TauCeti.svInvOneSubXPow j) *
              PowerSeries.weightedPartitionSeries ℤ c := by ring
        _ = PowerSeries.X ^ j * PowerSeries.weightedPartitionSeries ℤ c := by
              rw [TauCeti.one_sub_X_pow_mul_svInvOneSubXPow hj, mul_one]
  have hc := congrArg (PowerSeries.coeff n) heq
  rw [coloredPartCountSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  rw [hc, ← Finset.sum_subset (s₁ := (Finset.Icc 1 n).filter (j ∣ ·))
    (fun k hk ↦ Finset.mem_range.mpr
      (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2; omega))
    (fun k hk hnot ↦ by
      rw [PowerSeries.coeff_X_pow_mul', TauCeti.svInvOneSubXPow_def, TauCeti.coeff_svSubPow]
      by_cases hjk : j ≤ k
      · have hnd : ¬ j ∣ k := fun hd ↦ hnot (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩, hd⟩)
        have hnd' : ¬ j ∣ k - j := fun hd ↦
          hnd (by rw [← Nat.sub_add_cancel hjk]; exact dvd_add hd dvd_rfl)
        simp [hjk, hnd']
      · simp [hjk])]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hkI, q, rfl⟩ := Finset.mem_filter.mp hk
  have hq1 : 1 ≤ q := by rw [Finset.mem_Icc] at hkI; nlinarith
  have hjk : j ≤ j * q := by nlinarith
  have hsub : j * q - j = j * (q - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_left hjk, TauCeti.svInvOneSubXPow_def,
    TauCeti.coeff_svSubPow, hsub, PowerSeries.coeff_weightedPartitionSeries]
  simp [hj0]

/-- Convolution formula $S_{\mathbf{c}}(n) = \sum_{k=1}^n p_{\mathbf{c}}(n - k)
\sum_{j \mid k} (-1)^{j + 1} j\, c(j)$. -/
theorem coloredSome_eq_sum_weightedPartitionCount (c : ℕ → ℕ) (n : ℕ) :
    coloredSome c n =
      ∑ k ∈ Finset.Icc 1 n, (Combinatorics.weightedPartitionCount c (n - k) : ℤ) *
        ∑ j ∈ k.divisors, (-1 : ℤ) ^ (j + 1) * (j : ℤ) * (c j : ℤ) := by
  rw [coloredSome_def]
  simp_rw [coloredPartSomeWeight_eq_sum_count]
  rw [Finset.sum_comm]
  have hcol_eval : ∀ j ∈ Finset.Icc 1 n,
      ∑ Λ : Combinatorics.ColoredPartition c n,
        (-1 : ℤ) ^ (j + 1) * (j : ℤ) * ∑ col ∈ Finset.range (c j), (Λ.parts.count (j, col) : ℤ) =
      ∑ k ∈ Finset.Icc 1 n,
        if j ∣ k then
          (Combinatorics.weightedPartitionCount c (n - k) : ℤ) *
            ((-1 : ℤ) ^ (j + 1) * (j : ℤ) * (c j : ℤ))
        else 0 := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∑ col ∈ Finset.range (c j),
        ∑ Λ : Combinatorics.ColoredPartition c n, (Λ.parts.count (j, col) : ℤ) =
        (c j : ℤ) * ∑ k ∈ (Finset.Icc 1 n).filter (j ∣ ·),
          (Combinatorics.weightedPartitionCount c (n - k) : ℤ) := by
      have hc : ∀ col ∈ Finset.range (c j),
          (∑ Λ : Combinatorics.ColoredPartition c n, (Λ.parts.count (j, col) : ℤ)) =
          ∑ k ∈ (Finset.Icc 1 n).filter (j ∣ ·),
            (Combinatorics.weightedPartitionCount c (n - k) : ℤ) := fun col hcol ↦
        sum_coloredPartCount_eq c hj1 (Finset.mem_range.mp hcol) n
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hinner, Finset.sum_filter, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hcol_eval, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
  rw [← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  exact ⟨fun ⟨_, hd⟩ ↦ ⟨hd, hk0⟩, fun ⟨hd, _⟩ ↦
    ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hk0),
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hd).trans hk_le⟩, hd⟩⟩

/-- **Colored `SOME` generating function**:
$\sum_{n \ge 0} S_{\mathbf{c}}(n) X^n = P_{\mathbf{c}}(X) \cdot
\mathrm{lambertSeries}(j \mapsto (-1)^{j+1} j\, c(j))$. -/
theorem coloredSomeSeries_eq (c : ℕ → ℕ) :
    coloredSomeSeries c =
      PowerSeries.weightedPartitionSeries ℤ c *
        PaperLib.PowerSeries.lambertSeries
          (fun j ↦ (-1 : ℤ) ^ (j + 1) * (j : ℤ) * (c j : ℤ)) := by
  rw [mul_comm]; ext n
  rw [coeff_coloredSomeSeries, coloredSome_eq_sum_weightedPartitionCount,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (PaperLib.PowerSeries.lambertSeries _).coeff a *
        (PowerSeries.weightedPartitionSeries ℤ c).coeff b),
    ← Finset.sum_subset (s₁ := Finset.Icc 1 n)
      (fun k hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega))
      (fun k hk hnot ↦ by
        have hk0 : k = 0 := by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc] at hnot; omega
        subst hk0; simp [PaperLib.PowerSeries.coeff_lambertSeries])]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PaperLib.PowerSeries.coeff_lambertSeries, PowerSeries.coeff_weightedPartitionSeries,
    mul_comm]

/-- **Generating function for `SOME(n)`**:
$\sum_{n \ge 0} \mathrm{SOME}(n) X^n = P(X) \cdot \mathrm{someInnerSeries}$. -/
theorem someSeries_eq_partitionSeries_mul_someInnerSeries :
    someSeries = Nat.Partition.partitionSeries ℤ * someInnerSeries := by
  have hcol : someSeries = coloredSomeSeries (fun _ ↦ 1) := by
    ext n; rw [coeff_someSeries, coeff_coloredSomeSeries, coloredSome_const_one]
  rw [hcol, coloredSomeSeries_eq, PowerSeries.weightedPartitionSeries_const_one,
    someInnerSeries_eq_lambertSeries]
  simp only [Nat.cast_one, mul_one]

private noncomputable def distinctsWithPartSeries (m : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (((Nat.Partition.distincts n).filter fun p ↦ m ∈ p.parts).card : ℤ)

private theorem one_add_X_pow_mul_distinctsWithPartSeries {m : ℕ} (hm : 1 ≤ m) :
    (1 + (PowerSeries.X : ℤ⟦X⟧) ^ m) * distinctsWithPartSeries m =
      PowerSeries.X ^ m * Nat.Partition.distinctsSeries ℤ := by
  rw [add_mul, one_mul]; ext n
  rw [map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
    distinctsWithPartSeries, PowerSeries.coeff_mk, Nat.Partition.coeff_distinctsSeries]
  by_cases hle : m ≤ n
  · simp only [hle, ↓reduceIte, PowerSeries.coeff_mk, ← Nat.cast_add]
    congr 1
    rw [add_comm,
      ← Finset.card_filter_add_card_filter_not (s := Nat.Partition.distincts (n - m))
        (p := fun q : Nat.Partition (n - m) ↦ m ∈ q.parts)]
    congr 1
    refine Finset.card_bij
      (fun p hp ↦ ⟨p.parts.erase m, fun {_} ha ↦ p.parts_pos (Multiset.mem_of_mem_erase ha), by
        have hs := congrArg Multiset.sum (Multiset.cons_erase (Finset.mem_filter.mp hp).2)
        simp only [Multiset.sum_cons, p.parts_sum] at hs; omega⟩)
      ?_ ?_ ?_
    · intro p hp
      obtain ⟨hd, hmp⟩ := Finset.mem_filter.mp hp
      have hnodup : p.parts.Nodup := by simpa [Nat.Partition.distincts] using hd
      have hnodup' : (m ::ₘ p.parts.erase m).Nodup := (Multiset.cons_erase hmp).symm ▸ hnodup
      obtain ⟨hnm, hnod_er⟩ := Multiset.nodup_cons.mp hnodup'
      simp [Nat.Partition.distincts, hnod_er, hnm]
    · intro p₁ hp₁ p₂ hp₂ hEq
      have h1 := Multiset.cons_erase (Finset.mem_filter.mp hp₁).2
      have h2 := Multiset.cons_erase (Finset.mem_filter.mp hp₂).2
      have her : p₁.parts.erase m = p₂.parts.erase m := congrArg Nat.Partition.parts hEq
      exact Nat.Partition.ext (by rw [← h1, ← h2, her])
    · intro q hq
      obtain ⟨hqd, hnm⟩ := Finset.mem_filter.mp hq
      have hqn : q.parts.Nodup := by simpa [Nat.Partition.distincts] using hqd
      set p : Nat.Partition n := ⟨m ::ₘ q.parts,
        fun {_} ha ↦ (Multiset.mem_cons.mp ha).elim (fun h ↦ h ▸ hm) q.parts_pos,
        by simp [q.parts_sum]; omega⟩
      exact ⟨p, by simp [p, Nat.Partition.distincts, Multiset.nodup_cons.mpr ⟨hnm, hqn⟩],
        Nat.Partition.ext (by simp [p])⟩
  · simp only [hle, ↓reduceIte, add_zero, Nat.cast_eq_zero, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro p _ hmp
    have hle' : m ≤ n := by simpa [p.parts_sum] using Multiset.le_sum_of_mem hmp
    omega

private theorem card_distincts_with_part_eq {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (((Nat.Partition.distincts n).filter fun p ↦ m ∈ p.parts).card : ℤ) =
      ∑ k ∈ (Finset.Icc 1 n).filter (m ∣ ·),
        (-1 : ℤ) ^ (k / m - 1) * ((Nat.Partition.distincts (n - k)).card : ℤ) := by
  have hm0 : m ≠ 0 := by omega
  have hu : IsUnit (1 + (PowerSeries.X : ℤ⟦X⟧) ^ m) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_X_pow,
      ite_eq_right hm0.symm, add_zero]
    exact isUnit_one
  have heq : distinctsWithPartSeries m =
      (PowerSeries.X ^ m * altGeomSeries m) * Nat.Partition.distinctsSeries ℤ :=
    hu.mul_left_cancel <| by
      rw [one_add_X_pow_mul_distinctsWithPartSeries hm]
      symm
      calc (1 + (PowerSeries.X : ℤ⟦X⟧) ^ m) *
              (PowerSeries.X ^ m * altGeomSeries m * Nat.Partition.distinctsSeries ℤ)
          = PowerSeries.X ^ m * ((1 + PowerSeries.X ^ m) * altGeomSeries m) *
              Nat.Partition.distinctsSeries ℤ := by ring
        _ = PowerSeries.X ^ m * Nat.Partition.distinctsSeries ℤ := by
              rw [one_add_X_pow_mul_altGeomSeries hm0, mul_one]
  have hc := congrArg (PowerSeries.coeff n) heq
  rw [distinctsWithPartSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  rw [hc, ← Finset.sum_subset (s₁ := (Finset.Icc 1 n).filter (m ∣ ·))
    (fun k hk ↦ Finset.mem_range.mpr
      (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2; omega))
    (fun k hk hnot ↦ by
      rw [PowerSeries.coeff_X_pow_mul', coeff_altGeomSeries]
      by_cases hmk : m ≤ k
      · have hnd : ¬ m ∣ k := fun hd ↦ hnot (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩, hd⟩)
        have hnd' : ¬ m ∣ k - m := fun hd ↦
          hnd (by rw [← Nat.sub_add_cancel hmk]; exact dvd_add hd dvd_rfl)
        simp [hmk, hnd']
      · simp [hmk])]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hkI, q, rfl⟩ := Finset.mem_filter.mp hk
  have hq1 : 1 ≤ q := by rw [Finset.mem_Icc] at hkI; nlinarith
  have hmk : m ≤ m * q := by nlinarith
  have hsub : m * q - m = m * (q - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_left hmk, coeff_altGeomSeries, hsub,
    Nat.Partition.coeff_distinctsSeries]
  simp [hm0, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm0)]

/-- **Generating function for `DSOME(n)`**:
$\sum_{n \ge 0} \mathrm{DSOME}(n) X^n = (-X; X)_\infty \cdot \mathrm{dsomeInnerSeries}$. -/
theorem dsomeSeries_eq_distinctsSeries_mul_dsomeInnerSeries :
    dsomeSeries = Nat.Partition.distinctsSeries ℤ * dsomeInnerSeries := by
  rw [mul_comm]; ext n
  rw [coeff_dsomeSeries, dsome_def, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ dsomeInnerSeries.coeff a * (Nat.Partition.distinctsSeries ℤ).coeff b)]
  have hp_wt : ∀ p ∈ Nat.Partition.distincts n,
      partSomeWeight p =
        ∑ m ∈ Finset.Icc 1 n, if m ∈ p.parts then (-1 : ℤ) ^ (m + 1) * (m : ℤ) else 0 := by
    intro p hp
    have hnodup : p.parts.Nodup := by simpa [Nat.Partition.distincts] using hp
    rw [partSomeWeight_eq_sum_map, Finset.sum_multiset_map_count, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun m hm ↦ ?_
    · ext m; simp only [Multiset.mem_toFinset, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun hm ↦
        ⟨⟨p.parts_pos hm, by simpa [p.parts_sum] using Multiset.le_sum_of_mem hm⟩, hm⟩,
        And.right⟩
    · rw [Multiset.count_eq_one_of_mem hnodup (Finset.mem_filter.mp hm).2, one_smul]
  rw [Finset.sum_congr rfl hp_wt, Finset.sum_comm]
  have hm_eval : ∀ m ∈ Finset.Icc 1 n,
      (∑ p ∈ Nat.Partition.distincts n,
        if m ∈ p.parts then (-1 : ℤ) ^ (m + 1) * (m : ℤ) else 0) =
      ∑ k ∈ Finset.Icc 1 n,
        if m ∣ k then
          (-1 : ℤ) ^ (m + k / m) * (m : ℤ) * ((Nat.Partition.distincts (n - k)).card : ℤ)
        else 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm _ ((-1 : ℤ) ^ _ * _),
      card_distincts_with_part_eq hm1 n, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    split_ifs with hdvd
    · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hq1 : 1 ≤ k / m := Nat.div_pos (Nat.le_of_dvd hk1 hdvd) hm1
      have hexp : (m + 1) + (k / m - 1) = m + k / m := by omega
      calc (-1 : ℤ) ^ (m + 1) * (m : ℤ) * ((-1 : ℤ) ^ (k / m - 1) *
              ((Nat.Partition.distincts (n - k)).card : ℤ))
          = ((-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ (k / m - 1)) * (m : ℤ) *
              ((Nat.Partition.distincts (n - k)).card : ℤ) := by ring
        _ = (-1 : ℤ) ^ (m + k / m) * (m : ℤ) *
              ((Nat.Partition.distincts (n - k)).card : ℤ) := by rw [← pow_add, hexp]
    · simp
  rw [Finset.sum_congr rfl hm_eval, Finset.sum_comm,
    ← Finset.sum_subset (s₁ := Finset.Icc 1 n)
      (fun k hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega))
      (fun k hk hnot ↦ by
        have hk0 : k = 0 := by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc] at hnot; omega
        subst hk0; simp)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
  rw [coeff_dsomeInnerSeries, Nat.Partition.coeff_distinctsSeries, ← Finset.sum_filter,
    ← Finset.sum_mul]
  congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  exact ⟨fun ⟨_, hd⟩ ↦ ⟨hd, hk0⟩, fun ⟨hd, _⟩ ↦
    ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hk0),
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hd).trans hk_le⟩, hd⟩⟩

/-- Generating-series convolution $\sum_{n \ge 0} \overline{\mathrm{SOME}}(n) X^n =
(-X; X)_\infty \cdot \mathrm{someSeries} + P(X) \cdot \mathrm{dsomeSeries}$. -/
theorem overpartitionSomeSeries_eq_add :
    overpartitionSomeSeries =
      Nat.Partition.distinctsSeries ℤ * someSeries +
        Nat.Partition.partitionSeries ℤ * dsomeSeries := by
  ext n
  rw [coeff_overpartitionSomeSeries, overpartitionSome_eq_convolution, map_add,
    PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (Nat.Partition.distinctsSeries ℤ).coeff a * someSeries.coeff b),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.Partition.coeff_distinctsSeries, coeff_someSeries]
  · rw [← Finset.sum_range_reflect fun k ↦ (Fintype.card (Nat.Partition (n - k)) : ℤ) * dsome k]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [Nat.Partition.coeff_partitionSeries, coeff_dsomeSeries,
      show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self (by omega)]

/-- **Generating function for `\overline{SOME}(n)`**:
$\sum_{n \ge 0} \overline{\mathrm{SOME}}(n) X^n = 2 \cdot \overline{P}(X) \cdot
\mathrm{oddSomeInnerSeries}$. -/
theorem overpartitionSomeSeries_eq_two_mul_overpartitionSeries_mul_oddSomeInnerSeries :
    overpartitionSomeSeries =
      2 * Nat.Partition.overpartitionSeries ℤ * oddSomeInnerSeries := by
  rw [overpartitionSomeSeries_eq_add, someSeries_eq_partitionSeries_mul_someInnerSeries,
    dsomeSeries_eq_distinctsSeries_mul_dsomeInnerSeries,
    Nat.Partition.overpartitionSeries_eq_distinctsSeries_mul_partitionSeries]
  calc Nat.Partition.distinctsSeries ℤ * (Nat.Partition.partitionSeries ℤ * someInnerSeries) +
          Nat.Partition.partitionSeries ℤ * (Nat.Partition.distinctsSeries ℤ * dsomeInnerSeries)
      = Nat.Partition.distinctsSeries ℤ * Nat.Partition.partitionSeries ℤ *
          (someInnerSeries + dsomeInnerSeries) := by ring
    _ = 2 * (Nat.Partition.distinctsSeries ℤ * Nat.Partition.partitionSeries ℤ) *
          oddSomeInnerSeries := by rw [← two_mul_oddSomeInnerSeries_eq]; ring

/-! ### Section 4: Weighted Triangular and Square Auxiliary Series & Small-Value Checks -/

/-- Weighted triangular-number series $\sum_{m=0}^\infty T_m X^{T_m} = X \frac{d}{dX} \psi(X)$,
where $T_m = m(m + 1) / 2$. -/
noncomputable def triangularWeightedSeries : ℤ⟦X⟧ :=
  PowerSeries.X * d⁄dX (PowerSeries.ramanujanPsi ℤ)
theorem triangularWeightedSeries_def :
    triangularWeightedSeries = PowerSeries.X * d⁄dX (PowerSeries.ramanujanPsi ℤ) := by rfl
@[simp, grind =] theorem coeff_triangularWeightedSeries (n : ℕ) :
    triangularWeightedSeries.coeff n = (n : ℤ) * (PowerSeries.ramanujanPsi ℤ).coeff n := by
  rw [triangularWeightedSeries_def, ← pow_one (PowerSeries.X : ℤ⟦X⟧),
    PowerSeries.coeff_X_pow_mul']
  rcases n with _ | m
  · simp
  · rw [ite_eq_left (by omega : 1 ≤ m + 1), Nat.add_sub_cancel, PowerSeries.coeff_derivative]
    push_cast; ring
/-- Coefficient of `triangularWeightedSeries` at the `m`-th triangular number `m * (m + 1) / 2`. -/
theorem coeff_triangularWeightedSeries_tri (m : ℕ) :
    triangularWeightedSeries.coeff (m * (m + 1) / 2) = ((m * (m + 1) / 2 : ℕ) : ℤ) := by
  rw [coeff_triangularWeightedSeries, PowerSeries.coeff_ramanujanPsi_tri, mul_one]
/-- Vanishing of `triangularWeightedSeries.coeff n` when `n` is not a triangular number. -/
theorem coeff_triangularWeightedSeries_eq_zero {n : ℕ} (hn : ∀ m : ℕ, m * (m + 1) / 2 ≠ n) :
    triangularWeightedSeries.coeff n = 0 := by
  rw [coeff_triangularWeightedSeries, PowerSeries.coeff_ramanujanPsi_eq_zero ℤ hn, mul_zero]

/-- Weighted positive-squares series $\sum_{k=1}^\infty k^2 X^{k^2}$. -/
noncomputable def posSqWeightedSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n ≠ 0 ∧ Nat.sqrt n ^ 2 = n then (n : ℤ) else 0
theorem posSqWeightedSeries_def :
    posSqWeightedSeries =
      PowerSeries.mk fun n ↦ if n ≠ 0 ∧ Nat.sqrt n ^ 2 = n then (n : ℤ) else 0 := by rfl
@[simp, grind =] theorem coeff_posSqWeightedSeries (n : ℕ) :
    posSqWeightedSeries.coeff n = if n ≠ 0 ∧ Nat.sqrt n ^ 2 = n then (n : ℤ) else 0 :=
  PowerSeries.coeff_mk n _
/-- Coefficient of `posSqWeightedSeries` at a positive square `k ^ 2`. -/
theorem coeff_posSqWeightedSeries_sq {k : ℕ} (hk : 1 ≤ k) :
    posSqWeightedSeries.coeff (k ^ 2) = ((k ^ 2 : ℕ) : ℤ) := by
  have hk0 : k ≠ 0 := by omega
  have hsqrt : Nat.sqrt (k ^ 2) = k := by rw [sq, Nat.sqrt_eq]
  rw [coeff_posSqWeightedSeries, hsqrt]; simp [hk0]

@[simp] theorem some_one : some 1 = 1 := by
  have h := congrArg (PowerSeries.coeff 1) someSeries_eq_partitionSeries_mul_someInnerSeries
  rw [coeff_someSeries, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa [Nat.Partition.coeff_partitionSeries, coeff_someInnerSeries] using h

@[simp] theorem dsome_one : dsome 1 = 1 := by
  have h := congrArg (PowerSeries.coeff 1) dsomeSeries_eq_distinctsSeries_mul_dsomeInnerSeries
  rw [coeff_dsomeSeries, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one] at h
  have hd0 : (Nat.Partition.distincts 0).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨default, by ext p; simp [Subsingleton.elim p default, Nat.Partition.distincts]⟩
  simpa [Nat.Partition.coeff_distinctsSeries, coeff_dsomeInnerSeries, hd0] using h

@[simp] theorem overpartitionSome_one : overpartitionSome 1 = 2 := by
  have h := congrArg (PowerSeries.coeff 1)
    overpartitionSomeSeries_eq_two_mul_overpartitionSeries_mul_oddSomeInnerSeries
  rw [coeff_overpartitionSomeSeries, two_mul (Nat.Partition.overpartitionSeries ℤ),
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one, map_add,
    Nat.Partition.coeff_overpartitionSeries, Nat.Partition.overpartitionCount_zero,
    coeff_oddSomeInnerSeries, coeff_oddSomeInnerSeries] at h
  simpa [Nat.divisors_one, Finset.filter_singleton, odd_one] using h

end Papers.arxiv_2606_31264
