module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Javaheri, "A new arrangement
   inequality (revised and extended version)", arXiv:2610.33653 (v1),
   https://arxiv.org/abs/2610.33653. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Basic Properties for the Cyclic Arrangement Inequality

This module defines the cyclic arrangement inequality
$$
\sum_{i=1}^n x_i \sum_{i=1}^n x_i^a x_{i+1}^b \le \left(\sum_{i=1}^n x_i^{(a+b+1)/2}\right)^2
$$
for nonnegative $n$-tuples $x_1, \dots, x_n \ge 0$ and exponents $a, b \ge 0$, together with the
threshold function $N(a, b) \in \mathbb{N} \cup \{\infty\}$, the second-variation upper bound
$N^*(a, b) \in \mathbb{N} \cup \{\infty\}$, the triangle parameter region
$b \le a + 1,\; a \le b + 1,\; 1 \le a + b$, and the open conjecture $N(a, b) = N^*(a, b)$ for
$a + b \ne 1$.

## Main declarations

- `Papers.«arxiv-2610.33653».cycNext`, `Papers.«arxiv-2610.33653».cycShiftPerm`: cyclic successor on
  `Fin n`.
- `Papers.«arxiv-2610.33653».exponentC`, `Papers.«arxiv-2610.33653».cyclicSum`,
  `Papers.«arxiv-2610.33653».HoldsFor`: the cyclic inequality on `Fin n → ℝ`.
- `Papers.«arxiv-2610.33653».thresholdN`, `Papers.«arxiv-2610.33653».starCond`,
  `Papers.«arxiv-2610.33653».thresholdNStar`: the threshold $N(a, b)$ and spectral bound
  $N^*(a, b)$ in `ℕ∞`.
- `Papers.«arxiv-2610.33653».InTriangleRegion`, `Papers.«arxiv-2610.33653».ArrangementConjecture`:
  the triangle parameter region and the main open conjecture.
- `Papers.«arxiv-2610.33653».holdsFor_zero`, `Papers.«arxiv-2610.33653».holdsFor_one`,
  `Papers.«arxiv-2610.33653».holdsFor_of_add_eq_one`,
  `Papers.«arxiv-2610.33653».thresholdN_eq_top_of_add_eq_one`,
  `Papers.«arxiv-2610.33653».thresholdNStar_eq_top_of_add_eq_one`: base cases for $n \le 1$ and the
  rearrangement regime $a + b = 1$.

## Source correspondence

From `arrangement_revised.tex` (`arXiv:2610.33653v1`):
- Section 1 (`\label{eq:main}`): `exponentC`, `cyclicSum`, `HoldsFor`, `thresholdN`,
  `holdsFor_of_add_eq_one`, `thresholdN_eq_top_of_add_eq_one`.
- Section 1 (`\label{eq:threshold}`, `\label{conj:main}`, `\label{eq:triangle}`): `starCond`,
  `thresholdNStar`, `thresholdNStar_eq_top_of_add_eq_one`, `ArrangementConjecture`,
  `InTriangleRegion`.

-/

@[expose] public section

namespace Papers.arxiv_2610_33653

/-- Cyclic successor `i ↦ (i + 1) mod n` on `Fin n`. -/
def cycNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩

lemma cycNext_def {n : ℕ} (i : Fin n) :
    cycNext i = ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩ := rfl

@[simp]
lemma cycNext_val {n : ℕ} (i : Fin n) : (cycNext i).val = (i.val + 1) % n := rfl

/-- `cycNext` is injective on `Fin n`. -/
lemma cycNext_injective (n : ℕ) : Function.Injective (@cycNext n) := by
  intro i j hij
  have hval : (i.val + 1) % n = (j.val + 1) % n := congrArg Fin.val hij
  rcases n with _ | _ | m
  · exact Fin.elim0 i
  · exact Fin.ext (by omega)
  · by_cases hi : i.val + 1 < m + 2 <;> by_cases hj : j.val + 1 < m + 2
    · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval
      exact Fin.ext (by omega)
    · have hj_eq : j.val = m + 1 := by omega
      rw [Nat.mod_eq_of_lt hi, hj_eq, Nat.mod_self] at hval
      omega
    · have hi_eq : i.val = m + 1 := by omega
      rw [hi_eq, Nat.mod_self, Nat.mod_eq_of_lt hj] at hval
      omega
    · exact Fin.ext (by omega)

/-- `cycNext` is surjective on `Fin n`. -/
lemma cycNext_surjective (n : ℕ) : Function.Surjective (@cycNext n) := by
  intro j
  rcases n with _ | _ | m
  · exact Fin.elim0 j
  · exact ⟨j, Fin.ext (by omega)⟩
  · by_cases hj : j.val = 0
    · refine ⟨⟨m + 1, by omega⟩, Fin.ext ?_⟩
      simp [hj]
    · refine ⟨⟨j.val - 1, by omega⟩, Fin.ext ?_⟩
      simp only [cycNext_val]
      rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt j.isLt]

/-- The cyclic shift `i ↦ (i + 1) mod n` bundled as a permutation of `Fin n`. -/
noncomputable def cycShiftPerm (n : ℕ) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective cycNext ⟨cycNext_injective n, cycNext_surjective n⟩

@[simp]
lemma cycShiftPerm_apply {n : ℕ} (i : Fin n) : cycShiftPerm n i = cycNext i := rfl

/-- Summing over `Fin n` is invariant under the cyclic shift `cycNext`. -/
lemma sum_cycNext {α : Type*} [AddCommMonoid α] {n : ℕ} (f : Fin n → α) :
    ∑ i : Fin n, f (cycNext i) = ∑ i : Fin n, f i :=
  Equiv.sum_comp (cycShiftPerm n) f

/-- The exponent `c = (a + b + 1) / 2` appearing on the right-hand side of the inequality. -/
noncomputable def exponentC (a b : ℝ) : ℝ :=
  (a + b + 1) / 2

lemma exponentC_def (a b : ℝ) : exponentC a b = (a + b + 1) / 2 := rfl

lemma two_mul_exponentC (a b : ℝ) : 2 * exponentC a b = a + b + 1 := by
  rw [exponentC_def]; ring

lemma exponentC_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 < exponentC a b := by
  rw [exponentC_def]; linarith

/-- The cyclic sum `∑_{i=1}^n x_i^a x_{i+1}^b` with indices modulo `n`. -/
noncomputable def cyclicSum {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i ^ a * x (cycNext i) ^ b

lemma cyclicSum_def {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) :
    cyclicSum a b x = ∑ i : Fin n, x i ^ a * x (cycNext i) ^ b := rfl

/-- `cyclicSum a b x` is nonnegative whenever all entries of `x` are nonnegative. -/
lemma cyclicSum_nonneg {n : ℕ} (a b : ℝ) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ cyclicSum a b x :=
  Finset.sum_nonneg fun i _ ↦
    mul_nonneg (Real.rpow_nonneg (hx i) a) (Real.rpow_nonneg (hx (cycNext i)) b)

/-- `cyclicSum a b` is positive-homogeneous of degree `a + b` on nonnegative tuples. -/
lemma cyclicSum_smul {n : ℕ} {a b r : ℝ} (hr : 0 < r) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    cyclicSum a b (fun i ↦ r * x i) = r ^ (a + b) * cyclicSum a b x := by
  simp only [cyclicSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.mul_rpow hr.le (hx i), Real.mul_rpow hr.le (hx (cycNext i)), Real.rpow_add hr]
  ring

/-- `cyclicSum a b` is invariant under cyclic shift of the tuple. -/
lemma cyclicSum_comp_cycShiftPerm {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) :
    cyclicSum a b (x ∘ cycShiftPerm n) = cyclicSum a b x := by
  simp only [cyclicSum_def, Function.comp_apply, cycShiftPerm_apply]
  exact sum_cycNext (fun i ↦ x i ^ a * x (cycNext i) ^ b)

/-- Predicate stating that the arrangement inequality holds for all nonnegative `n`-tuples `x`. -/
def HoldsFor (a b : ℝ) (n : ℕ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) →
    (∑ i : Fin n, x i) * cyclicSum a b x ≤ (∑ i : Fin n, x i ^ exponentC a b) ^ 2

lemma holdsFor_def (a b : ℝ) (n : ℕ) :
    HoldsFor a b n ↔
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) →
        (∑ i : Fin n, x i) * cyclicSum a b x ≤ (∑ i : Fin n, x i ^ exponentC a b) ^ 2 :=
  Iff.rfl

/-- The arrangement inequality holds trivially for `n = 0`. -/
theorem holdsFor_zero (a b : ℝ) : HoldsFor a b 0 := by
  intro x _
  simp [cyclicSum_def]

/-- The arrangement inequality holds for `n = 1` for all `a, b ≥ 0`. -/
theorem holdsFor_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : HoldsFor a b 1 := by
  intro x hx
  have hcyc : cycNext (0 : Fin 1) = 0 := Fin.ext (by simp)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, cyclicSum_def, hcyc]
  have hx0 : 0 ≤ x 0 := hx 0
  rcases eq_or_lt_of_le hx0 with h0 | hpos
  · rw [← h0, Real.zero_rpow (exponentC_pos ha hb).ne']
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;> simp [ha0, hb0]
  · rw [← Real.rpow_add hpos, ← Real.rpow_one_add' hx0 (by linarith), sq,
      ← Real.rpow_add hpos]
    exact le_of_eq (by congr 1; rw [exponentC_def]; ring)

/-- The rearrangement inequality special case: when `a + b = 1` and `a, b ≥ 0`,
`∑ x_i^a x_{i+1}^b ≤ ∑ x_i`, so the arrangement inequality holds for all `n`. -/
theorem holdsFor_of_add_eq_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (n : ℕ) :
    HoldsFor a b n := by
  intro x hx
  have hc : exponentC a b = 1 := by rw [exponentC_def, hab]; norm_num
  have hsum_le : cyclicSum a b x ≤ ∑ i : Fin n, x i := by
    calc cyclicSum a b x
        ≤ ∑ i : Fin n, (a * x i + b * x (cycNext i)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact Real.geom_mean_le_arith_mean2_weighted ha hb (hx i) (hx (cycNext i)) hab
      _ = a * ∑ i : Fin n, x i + b * ∑ i : Fin n, x (cycNext i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (a + b) * ∑ i : Fin n, x i := by
          rw [sum_cycNext]; ring
      _ = ∑ i : Fin n, x i := by rw [hab, one_mul]
  have hS : 0 ≤ ∑ i : Fin n, x i := Finset.sum_nonneg fun i _ ↦ hx i
  have hrhs : (∑ i : Fin n, x i ^ exponentC a b) ^ 2 = (∑ i : Fin n, x i) ^ 2 := by
    simp [hc]
  rw [hrhs, sq]
  exact mul_le_mul_of_nonneg_left hsum_le hS

/-- The threshold `N(a, b) ∈ ℕ ∪ {∞}`, defined as the supremum of all `n : ℕ` for which the
arrangement inequality holds on all nonnegative `n`-tuples. -/
noncomputable def thresholdN (a b : ℝ) : ℕ∞ :=
  sSup ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | HoldsFor a b n})

lemma thresholdN_def (a b : ℝ) :
    thresholdN a b = sSup ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | HoldsFor a b n}) := rfl

lemma natCast_le_thresholdN_of_holdsFor {a b : ℝ} {n : ℕ} (h : HoldsFor a b n) :
    (n : ℕ∞) ≤ thresholdN a b :=
  le_sSup ⟨n, h, rfl⟩

lemma one_le_thresholdN {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 ≤ thresholdN a b :=
  natCast_le_thresholdN_of_holdsFor (holdsFor_one ha hb)

/-- When `a + b = 1` and `a, b ≥ 0`, `N(a, b) = ∞`. -/
theorem thresholdN_eq_top_of_add_eq_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    thresholdN a b = ⊤ := by
  rw [eq_top_iff, ← ENat.forall_natCast_le_iff_le]
  intro n _
  exact natCast_le_thresholdN_of_holdsFor (holdsFor_of_add_eq_one ha hb hab n)

/-- The second-variation admissibility condition at size `n`: either `n = 1` or
`2 ≤ n` and `(a + b - 1)^2 ≤ 8 a b sin^2(π / n)`. -/
def starCond (a b : ℝ) (n : ℕ) : Prop :=
  n = 1 ∨ (2 ≤ n ∧ (a + b - 1) ^ 2 ≤ 8 * a * b * Real.sin (Real.pi / n) ^ 2)

lemma starCond_def (a b : ℝ) (n : ℕ) :
    starCond a b n ↔
      n = 1 ∨ (2 ≤ n ∧ (a + b - 1) ^ 2 ≤ 8 * a * b * Real.sin (Real.pi / n) ^ 2) :=
  Iff.rfl

lemma starCond_one (a b : ℝ) : starCond a b 1 := Or.inl rfl

/-- The spectral upper bound `N^*(a, b) ∈ ℕ ∪ {∞}` from the second variation at the constant
vector. -/
noncomputable def thresholdNStar (a b : ℝ) : ℕ∞ :=
  sSup ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | starCond a b n})

lemma thresholdNStar_def (a b : ℝ) :
    thresholdNStar a b = sSup ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | starCond a b n}) := rfl

lemma natCast_le_thresholdNStar_of_starCond {a b : ℝ} {n : ℕ} (h : starCond a b n) :
    (n : ℕ∞) ≤ thresholdNStar a b :=
  le_sSup ⟨n, h, rfl⟩

lemma one_le_thresholdNStar (a b : ℝ) : 1 ≤ thresholdNStar a b :=
  natCast_le_thresholdNStar_of_starCond (starCond_one a b)

/-- When `a + b = 1` and `a, b ≥ 0`, `N^*(a, b) = ∞`. -/
theorem thresholdNStar_eq_top_of_add_eq_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : thresholdNStar a b = ⊤ := by
  rw [eq_top_iff, ← ENat.forall_natCast_le_iff_le]
  intro n _
  rcases n with _ | _ | m
  · exact zero_le
  · exact one_le_thresholdNStar a b
  · refine natCast_le_thresholdNStar_of_starCond (Or.inr ⟨by omega, ?_⟩)
    have hzero : a + b - 1 = 0 := by linarith
    rw [hzero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

/-- The triangle parameter region `b ≤ a + 1`, `a ≤ b + 1`, `1 ≤ a + b`. -/
def InTriangleRegion (a b : ℝ) : Prop :=
  b ≤ a + 1 ∧ a ≤ b + 1 ∧ 1 ≤ a + b

lemma inTriangleRegion_def (a b : ℝ) :
    InTriangleRegion a b ↔ b ≤ a + 1 ∧ a ≤ b + 1 ∧ 1 ≤ a + b := Iff.rfl

lemma inTriangleRegion_nonneg {a b : ℝ} (h : InTriangleRegion a b) : 0 ≤ a ∧ 0 ≤ b := by
  rcases h with ⟨h1, h2, h3⟩
  constructor <;> linarith

lemma inTriangleRegion_iff_le_exponentC {a b : ℝ} :
    InTriangleRegion a b ↔ a ≤ exponentC a b ∧ b ≤ exponentC a b ∧ 1 ≤ exponentC a b := by
  rw [inTriangleRegion_def, exponentC_def]
  constructor
  · rintro ⟨h1, h2, h3⟩; refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; refine ⟨by linarith, by linarith, by linarith⟩

/-- Conjecture that `N(a, b) = N^*(a, b)` for all `a, b ≥ 0` with `a + b ≠ 1`. -/
def ArrangementConjecture : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≠ 1 → thresholdN a b = thresholdNStar a b

lemma arrangementConjecture_def :
    ArrangementConjecture ↔
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≠ 1 → thresholdN a b = thresholdNStar a b :=
  Iff.rfl

end Papers.arxiv_2610_33653
