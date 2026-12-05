module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risto Korhonen, Chengliang Tan, "n-th
   Tropical Nevanlinna Theory", arXiv:2602.03500, https://arxiv.org/abs/2602.03500. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03500.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Topology.Algebra.Polynomial

/-!
# The $n$-th Tropical Poisson–Jensen Formula and Counting Integral

Formalizes the remainder of the Poisson–Jensen development in Section 3 of
*n-th Tropical Nevanlinna Theory* (`arXiv:2602.03500`): explicit two-sided telescoping forms,
auxiliary functions `pjB`, `pjD`, `pjE`, the nine-region partition `pjRegion1`–`pjRegion9` of
`(-r, r)`, the jump-conversion identities for `pjOmega` and `pjGamma`, the general $n$-th tropical
Poisson–Jensen formula and its specialization at `0`, the explicit degree-`3` worked example with
all jumps verified, and the $j$-fold multiple-integral representation of `tropCounting`.

## Main declarations

* `Papers.arxiv_2602_03500.telescoping_right_eq`,
  `Papers.arxiv_2602_03500.telescoping_left_eq`: explicit two-sided telescoping formulas for
  `f r - f x` and `f x - f (-r)`.
* `Papers.arxiv_2602_03500.pjB`, `Papers.arxiv_2602_03500.pjD`,
  `Papers.arxiv_2602_03500.pjE`: auxiliary functions `B_k(r, x)`, `D_k(r, x)`, and
  `E(r, x, y)`.
* `Papers.arxiv_2602_03500.pjRegion1`–`Papers.arxiv_2602_03500.pjRegion9`,
  `Papers.arxiv_2602_03500.pjRegion`, `Papers.arxiv_2602_03500.pjRegion_pairwiseDisjoint`,
  `Papers.arxiv_2602_03500.iUnion_pjRegion`, `Papers.arxiv_2602_03500.pjOmega`,
  `Papers.arxiv_2602_03500.pjGamma`, `Papers.arxiv_2602_03500.pjOmega_eq_piecewise`,
  `Papers.arxiv_2602_03500.pjGamma_eq_piecewise`: nine-region partition and piecewise jump
  decompositions.
* `Papers.arxiv_2602_03500.tropPoissonJensenFormula`,
  `Papers.arxiv_2602_03500.tropJensenFormula_at_zero`: the $n$-th tropical Poisson–Jensen
  formula and its specialization at `x = 0`.
* `Papers.arxiv_2602_03500.example3Fun`, `Papers.arxiv_2602_03500.example3Fun_meromorphic`,
  `Papers.arxiv_2602_03500.example3Fun_jumps`, `Papers.arxiv_2602_03500.example3Fun_jensen`:
  explicit degree-`3` tropical meromorphic example verifying all Table 1 jumps and the Jensen
  identity for `2 < r < 3`.
* `Papers.arxiv_2602_03500.tropUnintegratedCounting`,
  `Papers.arxiv_2602_03500.tropCounting_eq_integral`: unintegrated $j$-th counting function and
  $j$-fold Lebesgue integral representation of `tropCounting`.

## Source correspondence

* Section 3 (, , , ,
  , , , Example 3.4 / Table ,
  and ) of `tropical_tan.tex` (`arXiv:2602.03500`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2602_03500

/-! ### 1. Explicit Two-Sided Telescoping Formulas -/

/-- Right-sided telescoping formula on `[x, r]` expressing `f r - f x` via right derivatives at `x`
and polynomial derivative jumps in `(x, r)`. -/
theorem telescoping_right_eq {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) {r x : ℝ}
    (_hr : 0 < r) (hx : x ∈ Set.Ioo (-r) r) {S : Finset ℝ}
    (hS : ∀ y ∈ Set.Ioo x r, rightPoly f y ≠ leftPoly f y → y ∈ S) :
    f r - f x = ∑ j ∈ Finset.Icc 1 n,
      ((Polynomial.derivative^[j] (rightPoly f x)).eval x / (j.factorial : ℝ) * (r - x) ^ j +
        ∑ y ∈ S.filter (fun y ↦ x < y ∧ y < r), polyDerivJump f j y * (r - y) ^ j) := by
  have htel := polyDerivJump_telescoping hf hx.2 hS
  have htay := poly_eval_sub_eq_sum_Icc (rightPoly_natDegree_le hf x) x r
  rw [rightPoly_eval hf x] at htay
  rw [show f r - f x = ((rightPoly f x).eval r - f x) + (f r - (rightPoly f x).eval r) by ring,
    htay, htel, Finset.sum_comm, ← Finset.sum_add_distrib]

/-- Left-sided telescoping formula on `[-r, x]` expressing `f x - f (-r)` via left derivatives at
`x` and polynomial derivative jumps in `(-r, x)`. -/
theorem telescoping_left_eq {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) {r x : ℝ}
    (hr : 0 < r) (hx : x ∈ Set.Ioo (-r) r) {S : Finset ℝ}
    (hS : ∀ y ∈ Set.Ioo (-r) x, rightPoly f y ≠ leftPoly f y → y ∈ S) :
    f x - f (-r) = ∑ j ∈ Finset.Icc 1 n,
      ((-1 : ℝ) ^ (j + 1) * (Polynomial.derivative^[j] (leftPoly f x)).eval x /
          (j.factorial : ℝ) * (r + x) ^ j +
        (-1 : ℝ) ^ j * ∑ y ∈ S.filter (fun y ↦ -r < y ∧ y < x),
          polyDerivJump f j y * (r + y) ^ j) := by
  classical
  have hSneg : ∀ z ∈ Set.Ioo (-x) r,
      rightPoly (fun t ↦ f (-t)) z ≠ leftPoly (fun t ↦ f (-t)) z → z ∈ S.image (-·) := by
    intro z hz hne
    have hne' : rightPoly f (-z) ≠ leftPoly f (-z) := fun heq ↦ hne <| by
      rw [rightPoly_comp_neg, leftPoly_comp_neg, heq]
    exact Finset.mem_image.mpr ⟨-z, hS (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩ hne',
      neg_neg z⟩
  have hrt := telescoping_right_eq hf.comp_neg hr ⟨by linarith [hx.2], by linarith [hx.1]⟩ hSneg
  simp only [neg_neg] at hrt
  have hflt : (S.image (-·)).filter (fun z ↦ -x < z ∧ z < r) =
      (S.filter (fun y ↦ -r < y ∧ y < x)).image (-·) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h1, h2⟩; exact ⟨y, ⟨hy, by linarith, by linarith⟩, rfl⟩
    · rintro ⟨y, ⟨hy, h1, h2⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, by linarith, by linarith⟩
  have hiter_neg : ∀ (P : ℝ[X]) (j : ℕ),
      Polynomial.derivative^[j] (P.comp (-Polynomial.X)) =
        (-1 : ℝ) ^ j • (Polynomial.derivative^[j] P).comp (-Polynomial.X) := fun P j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Polynomial.derivative_smul, Polynomial.derivative_comp,
        Polynomial.derivative_neg, Polynomial.derivative_X, neg_one_mul, smul_neg,
        ← neg_one_smul ℝ, smul_smul, Function.iterate_succ_apply', ← pow_succ']
  rw [show f x - f (-r) = -(f (-r) - f x) by ring, hrt, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hflt, Finset.sum_image fun _ _ _ _ h ↦ neg_injective h, rightPoly_comp_neg, neg_neg,
    hiter_neg]
  simp only [Polynomial.eval_smul, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
    neg_neg, smul_eq_mul, sub_neg_eq_add]
  have hjump : ∀ y : ℝ, polyDerivJump (fun t ↦ f (-t)) j (-y) =
      (-1 : ℝ) ^ (j + 1) * polyDerivJump f j y := fun y ↦ by
    rw [polyDerivJump_def, polyDerivJump_def, rightPoly_comp_neg, leftPoly_comp_neg, neg_neg,
      hiter_neg, hiter_neg]
    simp only [Polynomial.eval_smul, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
      neg_neg, smul_eq_mul, pow_succ]
    ring
  simp_rw [hjump, show ∀ y : ℝ, (-1 : ℝ) ^ (j + 1) * polyDerivJump f j y * (r + y) ^ j =
    (-1 : ℝ) ^ (j + 1) * (polyDerivJump f j y * (r + y) ^ j) from fun _ ↦ by ring,
    ← Finset.mul_sum, pow_succ]
  ring

/-! ### 2. Auxiliary Functions `pjB`, `pjD`, `pjE`, and the Nine-Region Partition -/

/-- Symmetric binomial average `B_k(r, x) = ((r + x)^k + (r - x)^k) / 2`. -/
def pjB (k : ℕ) (r x : ℝ) : ℝ := ((r + x) ^ k + (r - x) ^ k) / 2
theorem pjB_def (k : ℕ) (r x : ℝ) : pjB k r x = ((r + x) ^ k + (r - x) ^ k) / 2 := rfl
@[simp] theorem pjB_zero (r x : ℝ) : pjB 0 r x = 1 := by simp [pjB_def]
@[simp] theorem pjB_one (r x : ℝ) : pjB 1 r x = r := by rw [pjB_def]; ring
@[simp] theorem pjB_at_zero (k : ℕ) (r : ℝ) : pjB k r 0 = r ^ k := by simp [pjB_def]

/-- Antisymmetric binomial half-difference `D_k(r, x) = ((r + x)^k - (r - x)^k) / 2`. -/
def pjD (k : ℕ) (r x : ℝ) : ℝ := ((r + x) ^ k - (r - x) ^ k) / 2
theorem pjD_def (k : ℕ) (r x : ℝ) : pjD k r x = ((r + x) ^ k - (r - x) ^ k) / 2 := rfl
@[simp] theorem pjD_zero (r x : ℝ) : pjD 0 r x = 0 := by simp [pjD_def]
@[simp] theorem pjD_one (r x : ℝ) : pjD 1 r x = x := by rw [pjD_def]; ring
@[simp] theorem pjD_at_zero (k : ℕ) (r : ℝ) : pjD k r 0 = 0 := by simp [pjD_def]

theorem pjB_add_pjD (k : ℕ) (r x : ℝ) : pjB k r x + pjD k r x = (r + x) ^ k := by
  rw [pjB_def, pjD_def]; ring

theorem pjB_sub_pjD (k : ℕ) (r x : ℝ) : pjB k r x - pjD k r x = (r - x) ^ k := by
  rw [pjB_def, pjD_def]; ring

theorem pjB_pos (k : ℕ) {r x : ℝ} (hx : x ∈ Set.Ioo (-r) r) : 0 < pjB k r x := by
  rw [pjB_def]
  have h1 : 0 < (r + x) ^ k := pow_pos (by linarith [hx.1]) k
  have h2 : 0 < (r - x) ^ k := pow_pos (by linarith [hx.2]) k
  linarith

/-- Auxiliary Poisson–Jensen kernel `E(r, x, y) = r^2 - |x - y| * r - x * y`. -/
def pjE (r x y : ℝ) : ℝ := r ^ 2 - |x - y| * r - x * y
theorem pjE_def (r x y : ℝ) : pjE r x y = r ^ 2 - |x - y| * r - x * y := rfl
theorem pjE_eq_of_le {r x y : ℝ} (hxy : x ≤ y) : pjE r x y = (r - y) * (r + x) := by
  rw [pjE_def, abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
theorem pjE_eq_of_ge {r x y : ℝ} (hyx : y ≤ x) : pjE r x y = (r + y) * (r - x) := by
  rw [pjE_def, abs_of_nonneg (sub_nonneg.mpr hyx)]; ring
@[simp] theorem pjE_zero (r y : ℝ) : pjE r 0 y = r * (r - |y|) := by
  rw [pjE_def, zero_sub, abs_neg, zero_mul, sub_zero]; ring
@[simp] theorem pjE_self (r x : ℝ) : pjE r x x = r ^ 2 - x ^ 2 := by
  rw [pjE_def, sub_self, abs_zero, zero_mul, sub_zero]; ring

/-- Region `F_1(r, x) = {y ∈ (-r, r) | -r < y < min 0 x}`. -/
def pjRegion1 (r x : ℝ) : Set ℝ := {y ∈ Set.Ioo (-r) r | y < min 0 x}
/-- Region `F_2(r, x) = {y ∈ (-r, r) | max 0 x < y < r}`. -/
def pjRegion2 (r x : ℝ) : Set ℝ := {y ∈ Set.Ioo (-r) r | max 0 x < y}
/-- Region `F_3(r, x) = {y ∈ (-r, r) | y = x ∧ x = 0}`. -/
def pjRegion3 (r x : ℝ) : Set ℝ := {y ∈ Set.Ioo (-r) r | y = x ∧ x = 0}
/-- Region `F_4(r, x) = {y ∈ (-r, r) | 0 < y ∧ y < x}`. -/
def pjRegion4 (r x : ℝ) : Set ℝ := {y ∈ Set.Ioo (-r) r | 0 < y ∧ y < x}
/-- Region `F_5(r, x) = {y ∈ (-r, r) | x < y ∧ y < 0}`. -/
def pjRegion5 (r x : ℝ) : Set ℝ := {y ∈ Set.Ioo (-r) r | x < y ∧ y < 0}
/-- Region `F_6(r, x) = {y ∈ (-r, r) | x < y ∧ y = 0}`. -/
def pjRegion6 (r x : ℝ) : Set ℝ := {y ∈ Set.Ioo (-r) r | x < y ∧ y = 0}
/-- Region `F_7(r, x) = {y ∈ (-r, r) | y = 0 ∧ 0 < x}`. -/
def pjRegion7 (r x : ℝ) : Set ℝ := {y ∈ Set.Ioo (-r) r | y = 0 ∧ 0 < x}
/-- Region `F_8(r, x) = {y ∈ (-r, r) | 0 < y ∧ y = x}`. -/
def pjRegion8 (r x : ℝ) : Set ℝ := {y ∈ Set.Ioo (-r) r | 0 < y ∧ y = x}
/-- Region `F_9(r, x) = {y ∈ (-r, r) | y = x ∧ x < 0}`. -/
def pjRegion9 (r x : ℝ) : Set ℝ := {y ∈ Set.Ioo (-r) r | y = x ∧ x < 0}

theorem pjRegion1_def (r x : ℝ) : pjRegion1 r x = {y ∈ Set.Ioo (-r) r | y < min 0 x} := rfl
theorem pjRegion2_def (r x : ℝ) : pjRegion2 r x = {y ∈ Set.Ioo (-r) r | max 0 x < y} := rfl
theorem pjRegion3_def (r x : ℝ) : pjRegion3 r x = {y ∈ Set.Ioo (-r) r | y = x ∧ x = 0} := rfl
theorem pjRegion4_def (r x : ℝ) : pjRegion4 r x = {y ∈ Set.Ioo (-r) r | 0 < y ∧ y < x} := rfl
theorem pjRegion5_def (r x : ℝ) : pjRegion5 r x = {y ∈ Set.Ioo (-r) r | x < y ∧ y < 0} := rfl
theorem pjRegion6_def (r x : ℝ) : pjRegion6 r x = {y ∈ Set.Ioo (-r) r | x < y ∧ y = 0} := rfl
theorem pjRegion7_def (r x : ℝ) : pjRegion7 r x = {y ∈ Set.Ioo (-r) r | y = 0 ∧ 0 < x} := rfl
theorem pjRegion8_def (r x : ℝ) : pjRegion8 r x = {y ∈ Set.Ioo (-r) r | 0 < y ∧ y = x} := rfl
theorem pjRegion9_def (r x : ℝ) : pjRegion9 r x = {y ∈ Set.Ioo (-r) r | y = x ∧ x < 0} := rfl

/-- Indexed family `Fin 9 → Set ℝ` for the nine regions `F_1(r, x)` through `F_9(r, x)`. -/
def pjRegion (r x : ℝ) : Fin 9 → Set ℝ
  | 0 => pjRegion1 r x | 1 => pjRegion2 r x | 2 => pjRegion3 r x
  | 3 => pjRegion4 r x | 4 => pjRegion5 r x | 5 => pjRegion6 r x
  | 6 => pjRegion7 r x | 7 => pjRegion8 r x | 8 => pjRegion9 r x

/-- The nine regions `F_1(r, x)` through `F_9(r, x)` are pairwise disjoint. -/
theorem pjRegion_pairwiseDisjoint (r x : ℝ) : Set.PairwiseDisjoint Set.univ (pjRegion r x) := by
  intro i _ j _ hij
  rw [Function.onFun, Set.disjoint_left]
  intro y hyi hyj
  fin_cases i <;> fin_cases j <;>
    simp only [pjRegion, pjRegion1, pjRegion2, pjRegion3, pjRegion4, pjRegion5, pjRegion6,
      pjRegion7, pjRegion8, pjRegion9, Set.mem_ofPred_eq, lt_min_iff, max_lt_iff] at hyi hyj
  all_goals first | exact hij rfl | linarith

/-- The union of the nine regions `F_1(r, x)` through `F_9(r, x)` equals `(-r, r)`. -/
theorem iUnion_pjRegion (r x : ℝ) : ⋃ i : Fin 9, pjRegion r x i = Set.Ioo (-r) r := by
  ext y; simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩; fin_cases i <;> exact hi.1
  · intro hy
    rcases lt_trichotomy y 0 with hy0 | hy0 | hy0
    · rcases lt_trichotomy y x with hyx | hyx | hyx
      · exact ⟨0, hy, lt_min hy0 hyx⟩
      · exact ⟨8, hy, hyx, hyx ▸ hy0⟩
      · exact ⟨4, hy, hyx, hy0⟩
    · subst hy0
      rcases lt_trichotomy (0 : ℝ) x with h0x | h0x | h0x
      · exact ⟨6, hy, rfl, h0x⟩
      · exact ⟨2, hy, h0x, h0x.symm⟩
      · exact ⟨5, hy, h0x, rfl⟩
    · rcases lt_trichotomy y x with hyx | hyx | hyx
      · exact ⟨3, hy, hy0, hyx⟩
      · exact ⟨7, hy, hy0, hyx⟩
      · exact ⟨1, hy, max_lt hy0 hyx⟩

/-- Auxiliary signed derivative jump `\Omega_f^{(j)}(x, y)`. -/
def pjOmega (f : ℝ → ℝ) (j : ℕ) (x y : ℝ) : ℝ :=
  (sgnRight (y - x) ^ (j + 1) * (Polynomial.derivative^[j] (rightPoly f y)).eval y -
    sgnLeft (y - x) ^ (j + 1) * (Polynomial.derivative^[j] (leftPoly f y)).eval y) /
    (j.factorial : ℝ)

theorem pjOmega_def (f : ℝ → ℝ) (j : ℕ) (x y : ℝ) :
    pjOmega f j x y =
      (sgnRight (y - x) ^ (j + 1) * (Polynomial.derivative^[j] (rightPoly f y)).eval y -
        sgnLeft (y - x) ^ (j + 1) * (Polynomial.derivative^[j] (leftPoly f y)).eval y) /
        (j.factorial : ℝ) := rfl

@[simp] theorem pjOmega_zero_eq_tropJump (f : ℝ → ℝ) (j : ℕ) (y : ℝ) :
    pjOmega f j 0 y = tropJump f j y := by simp [pjOmega_def, tropJump_def]

/-- Companion signed derivative jump `\Gamma_f^{(j)}(x, y)`. -/
def pjGamma (f : ℝ → ℝ) (j : ℕ) (x y : ℝ) : ℝ :=
  (sgnRight (y - x) ^ j * (Polynomial.derivative^[j] (rightPoly f y)).eval y -
    sgnLeft (y - x) ^ j * (Polynomial.derivative^[j] (leftPoly f y)).eval y) /
    (j.factorial : ℝ)

theorem pjGamma_def (f : ℝ → ℝ) (j : ℕ) (x y : ℝ) :
    pjGamma f j x y =
      (sgnRight (y - x) ^ j * (Polynomial.derivative^[j] (rightPoly f y)).eval y -
        sgnLeft (y - x) ^ j * (Polynomial.derivative^[j] (leftPoly f y)).eval y) /
        (j.factorial : ℝ) := rfl

/-! ### 3. Piecewise Decomposition of `pjOmega` and `pjGamma` -/

private lemma neg_one_pow_mul_self (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

private lemma exists_mem_pjRegion {r x y : ℝ} (hy : y ∈ Set.Ioo (-r) r) :
    ∃ i : Fin 9, y ∈ pjRegion r x i :=
  Set.mem_iUnion.mp ((iUnion_pjRegion r x).symm ▸ hy)

private lemma mem_pjRegion_iff_eq {r x y : ℝ} {i : Fin 9} (hi : y ∈ pjRegion r x i) (k : Fin 9) :
    y ∈ pjRegion r x k ↔ i = k :=
  ⟨fun hk ↦ by
    by_contra hne
    exact Set.disjoint_left.mp
      (pjRegion_pairwiseDisjoint r x (Set.mem_univ k) (Set.mem_univ i) (Ne.symm hne)) hk hi,
   fun h ↦ h ▸ hi⟩

/-- Piecewise expression for `\Omega_f^{(j)}(x, y)` in terms of `\omega_f^{(j)}(y)` and the left
derivative across the nine regions `F_1` through `F_9`. -/
theorem pjOmega_eq_piecewise (f : ℝ → ℝ) (j : ℕ) {r x y : ℝ} (hy : y ∈ Set.Ioo (-r) r) :
    pjOmega f j x y = by
      classical
      exact tropJump f j y *
          (if y ∈ pjRegion1 r x ∪ pjRegion2 r x ∪ pjRegion3 r x ∪ pjRegion6 r x ∪ pjRegion8 r x
            then (1 : ℝ) else (-1 : ℝ) ^ (j + 1)) +
        (Polynomial.derivative^[j] (leftPoly f y)).eval y / (j.factorial : ℝ) *
          (if y ∈ pjRegion1 r x ∪ pjRegion2 r x ∪ pjRegion3 r x ∪ pjRegion4 r x ∪ pjRegion5 r x
            then (0 : ℝ) else if y ∈ pjRegion6 r x then (-1 : ℝ) ^ (j + 1) - 1
            else 1 - (-1 : ℝ) ^ (j + 1)) := by
  classical
  rcases exists_mem_pjRegion (r := r) (x := x) hy with ⟨i, hi⟩
  have hm := mem_pjRegion_iff_eq hi
  have hsq := neg_one_pow_mul_self (j + 1)
  change pjOmega f j x y =
    tropJump f j y *
      (if y ∈ pjRegion r x 0 ∪ pjRegion r x 1 ∪ pjRegion r x 2 ∪ pjRegion r x 5 ∪ pjRegion r x 7
        then (1 : ℝ) else (-1 : ℝ) ^ (j + 1)) +
    (Polynomial.derivative^[j] (leftPoly f y)).eval y / (j.factorial : ℝ) *
      (if y ∈ pjRegion r x 0 ∪ pjRegion r x 1 ∪ pjRegion r x 2 ∪ pjRegion r x 3 ∪ pjRegion r x 4
        then (0 : ℝ) else if y ∈ pjRegion r x 5 then (-1 : ℝ) ^ (j + 1) - 1
        else 1 - (-1 : ℝ) ^ (j + 1))
  simp only [Set.mem_union, hm, Fin.ext_iff]
  fin_cases i <;> dsimp only <;> norm_num
  · rw [pjOmega_def, tropJump_def, sgnRight_neg (lt_min_iff.mp hi.2).1,
      sgnLeft_neg (lt_min_iff.mp hi.2).1, sgnRight_neg (sub_neg.mpr (lt_min_iff.mp hi.2).2),
      sgnLeft_neg (sub_neg.mpr (lt_min_iff.mp hi.2).2)]
  · rw [pjOmega_def, tropJump_def, sgnRight_pos (max_lt_iff.mp hi.2).1,
      sgnLeft_pos (max_lt_iff.mp hi.2).1, sgnRight_pos (sub_pos.mpr (max_lt_iff.mp hi.2).2),
      sgnLeft_pos (sub_pos.mpr (max_lt_iff.mp hi.2).2)]
  · rcases hi.2 with ⟨rfl, rfl⟩; simp [pjOmega_def, tropJump_def]
  · rw [pjOmega_def, tropJump_def, sgnRight_pos hi.2.1, sgnLeft_pos hi.2.1,
      sgnRight_neg (sub_neg.mpr hi.2.2), sgnLeft_neg (sub_neg.mpr hi.2.2)]; ring
  · rw [pjOmega_def, tropJump_def, sgnRight_neg hi.2.2, sgnLeft_neg hi.2.2,
      sgnRight_pos (sub_pos.mpr hi.2.1), sgnLeft_pos (sub_pos.mpr hi.2.1)]
    linear_combination ((Polynomial.derivative^[j] (leftPoly f y)).eval y -
      (Polynomial.derivative^[j] (rightPoly f y)).eval y) / (j.factorial : ℝ) * hsq
  · rcases hi.2 with ⟨hxy, rfl⟩
    rw [pjOmega_def, tropJump_def, sgnRight_zero, sgnLeft_zero,
      sgnRight_pos (sub_pos.mpr hxy), sgnLeft_pos (sub_pos.mpr hxy)]; ring
  · rcases hi.2 with ⟨rfl, h0x⟩
    rw [pjOmega_def, tropJump_def, sgnRight_zero, sgnLeft_zero,
      sgnRight_neg (sub_neg.mpr h0x), sgnLeft_neg (sub_neg.mpr h0x)]
    linear_combination (Polynomial.derivative^[j] (leftPoly f 0)).eval 0 / (j.factorial : ℝ) * hsq
  · rcases hi.2 with ⟨hy0, rfl⟩
    rw [pjOmega_def, tropJump_def, sub_self, sgnRight_zero, sgnLeft_zero,
      sgnRight_pos hy0, sgnLeft_pos hy0]; ring
  · rcases hi.2 with ⟨rfl, hx0⟩
    rw [pjOmega_def, tropJump_def, sub_self, sgnRight_zero, sgnLeft_zero,
      sgnRight_neg hx0, sgnLeft_neg hx0]
    linear_combination ((Polynomial.derivative^[j] (leftPoly f y)).eval y -
      (Polynomial.derivative^[j] (rightPoly f y)).eval y) / (j.factorial : ℝ) * hsq

/-- Piecewise expression for `\Gamma_f^{(j)}(x, y)` in terms of `\omega_f^{(j)}(y)` and the left
derivative across the nine regions `F_1` through `F_9`. -/
theorem pjGamma_eq_piecewise (f : ℝ → ℝ) (j : ℕ) {r x y : ℝ} (hy : y ∈ Set.Ioo (-r) r) :
    pjGamma f j x y = by
      classical
      exact tropJump f j y *
          (if y ∈ pjRegion1 r x then (-1 : ℝ)
            else if y ∈ pjRegion2 r x ∪ pjRegion3 r x ∪ pjRegion6 r x ∪ pjRegion8 r x then 1
            else if y ∈ pjRegion4 r x ∪ pjRegion7 r x then (-1 : ℝ) ^ j
            else (-1 : ℝ) ^ (j + 1)) +
        (Polynomial.derivative^[j] (leftPoly f y)).eval y / (j.factorial : ℝ) *
          (if y ∈ pjRegion1 r x ∪ pjRegion2 r x ∪ pjRegion4 r x ∪ pjRegion5 r x then (0 : ℝ)
            else if y ∈ pjRegion3 r x then 2 * (-1 : ℝ) ^ (j + 1)
            else if y ∈ pjRegion6 r x ∪ pjRegion7 r x then (-1 : ℝ) ^ (j + 1) - 1
            else 1 - (-1 : ℝ) ^ j) := by
  classical
  rcases exists_mem_pjRegion (r := r) (x := x) hy with ⟨i, hi⟩
  have hm := mem_pjRegion_iff_eq hi
  have hsq := neg_one_pow_mul_self j
  change pjGamma f j x y =
    tropJump f j y *
      (if y ∈ pjRegion r x 0 then (-1 : ℝ)
        else if y ∈ pjRegion r x 1 ∪ pjRegion r x 2 ∪ pjRegion r x 5 ∪ pjRegion r x 7 then 1
        else if y ∈ pjRegion r x 3 ∪ pjRegion r x 6 then (-1 : ℝ) ^ j
        else (-1 : ℝ) ^ (j + 1)) +
    (Polynomial.derivative^[j] (leftPoly f y)).eval y / (j.factorial : ℝ) *
      (if y ∈ pjRegion r x 0 ∪ pjRegion r x 1 ∪ pjRegion r x 3 ∪ pjRegion r x 4 then (0 : ℝ)
        else if y ∈ pjRegion r x 2 then 2 * (-1 : ℝ) ^ (j + 1)
        else if y ∈ pjRegion r x 5 ∪ pjRegion r x 6 then (-1 : ℝ) ^ (j + 1) - 1
        else 1 - (-1 : ℝ) ^ j)
  simp only [Set.mem_union, hm, Fin.ext_iff]
  fin_cases i <;> dsimp only <;> norm_num
  · rw [pjGamma_def, tropJump_def, sgnRight_neg (lt_min_iff.mp hi.2).1,
      sgnLeft_neg (lt_min_iff.mp hi.2).1, sgnRight_neg (sub_neg.mpr (lt_min_iff.mp hi.2).2),
      sgnLeft_neg (sub_neg.mpr (lt_min_iff.mp hi.2).2), pow_succ]; ring
  · rw [pjGamma_def, tropJump_def, sgnRight_pos (max_lt_iff.mp hi.2).1,
      sgnLeft_pos (max_lt_iff.mp hi.2).1, sgnRight_pos (sub_pos.mpr (max_lt_iff.mp hi.2).2),
      sgnLeft_pos (sub_pos.mpr (max_lt_iff.mp hi.2).2)]; ring
  · rcases hi.2 with ⟨rfl, rfl⟩
    rw [pjGamma_def, tropJump_def, sub_self, sgnRight_zero, sgnLeft_zero, pow_succ]; ring
  · rw [pjGamma_def, tropJump_def, sgnRight_pos hi.2.1, sgnLeft_pos hi.2.1,
      sgnRight_neg (sub_neg.mpr hi.2.2), sgnLeft_neg (sub_neg.mpr hi.2.2)]; ring
  · rw [pjGamma_def, tropJump_def, sgnRight_neg hi.2.2, sgnLeft_neg hi.2.2,
      sgnRight_pos (sub_pos.mpr hi.2.1), sgnLeft_pos (sub_pos.mpr hi.2.1), pow_succ]
    linear_combination ((Polynomial.derivative^[j] (leftPoly f y)).eval y -
      (Polynomial.derivative^[j] (rightPoly f y)).eval y) / (j.factorial : ℝ) * hsq
  · rcases hi.2 with ⟨hxy, rfl⟩
    rw [pjGamma_def, tropJump_def, sgnRight_zero, sgnLeft_zero,
      sgnRight_pos (sub_pos.mpr hxy), sgnLeft_pos (sub_pos.mpr hxy)]; ring
  · rcases hi.2 with ⟨rfl, h0x⟩
    rw [pjGamma_def, tropJump_def, sgnRight_zero, sgnLeft_zero,
      sgnRight_neg (sub_neg.mpr h0x), sgnLeft_neg (sub_neg.mpr h0x), pow_succ]
    linear_combination -(Polynomial.derivative^[j] (leftPoly f 0)).eval 0 /
      (j.factorial : ℝ) * hsq
  · rcases hi.2 with ⟨hy0, rfl⟩
    rw [pjGamma_def, tropJump_def, sub_self, sgnRight_zero, sgnLeft_zero,
      sgnRight_pos hy0, sgnLeft_pos hy0]; ring
  · rcases hi.2 with ⟨rfl, hx0⟩
    rw [pjGamma_def, tropJump_def, sub_self, sgnRight_zero, sgnLeft_zero,
      sgnRight_neg hx0, sgnLeft_neg hx0, pow_succ]
    linear_combination ((Polynomial.derivative^[j] (leftPoly f y)).eval y -
      (Polynomial.derivative^[j] (rightPoly f y)).eval y) / (j.factorial : ℝ) * hsq

/-! ### 4. The $n$-th Tropical Poisson–Jensen Formula -/

private lemma pj_diff_eq_sum_omega_gamma {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    {r x : ℝ} (hr : 0 < r) (hx : x ∈ Set.Ioo (-r) r) {T : Finset ℝ}
    (hxT : x ∈ T) (hT : ∀ y ∈ Set.Ioo (-r) r, rightPoly f y ≠ leftPoly f y → y ∈ T) :
    (f r - f x) * (r + x) ^ n - (f x - f (-r)) * (r - x) ^ n =
      ∑ j ∈ Finset.Icc 1 n, ∑ y ∈ T.filter (fun y ↦ -r < y ∧ y < r),
        (pjOmega f j x y * pjE r x y ^ j * pjB (n - j) r x +
          pjGamma f j x y * pjE r x y ^ j * pjD (n - j) r x) := by
  classical
  have hR := telescoping_right_eq hf hr hx (S := T) fun y hy hne ↦
    hT y ⟨lt_trans hx.1 hy.1, hy.2⟩ hne
  have hL := telescoping_left_eq hf hr hx (S := T) fun y hy hne ↦
    hT y ⟨hy.1, lt_trans hy.2 hx.2⟩ hne
  rw [hR, hL, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
  have hpowR : (r + x) ^ n = (r + x) ^ j * (pjB (n - j) r x + pjD (n - j) r x) := by
    rw [pjB_add_pjD, ← pow_add, Nat.add_sub_of_le hjn]
  have hpowL : (r - x) ^ n = (r - x) ^ j * (pjB (n - j) r x - pjD (n - j) r x) := by
    rw [pjB_sub_pjD, ← pow_add, Nat.add_sub_of_le hjn]
  let T' := T.filter (fun y ↦ -r < y ∧ y < r)
  have hxT' : x ∈ T' := Finset.mem_filter.mpr ⟨hxT, hx⟩
  have hTR : T'.filter (fun y ↦ x < y) = T.filter (fun y ↦ x < y ∧ y < r) := by
    ext y; simp only [T', Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, _, h3⟩, h4⟩ ↦ ⟨h1, h4, h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, lt_trans hx.1 h2, h3⟩, h2⟩⟩
  have hTL : (T'.filter (fun y ↦ ¬ x < y)).filter (fun y ↦ y < x) =
      T.filter (fun y ↦ -r < y ∧ y < x) := by
    ext y; simp only [T', Finset.mem_filter]
    exact ⟨fun ⟨⟨⟨h1, h2, _⟩, _⟩, h4⟩ ↦ ⟨h1, h2, h4⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨⟨⟨h1, h2, lt_trans h3 hx.2⟩, not_lt.mpr h3.le⟩, h3⟩⟩
  have hTx : (T'.filter (fun y ↦ ¬ x < y)).filter (fun y ↦ ¬ y < x) = {x} := by
    ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ by linarith, fun h ↦ by
      subst h; exact ⟨⟨hxT', not_lt.mpr le_rfl⟩, not_lt.mpr le_rfl⟩⟩
  let g : ℝ → ℝ := fun y ↦
    pjOmega f j x y * pjE r x y ^ j * pjB (n - j) r x +
      pjGamma f j x y * pjE r x y ^ j * pjD (n - j) r x
  have hsplit : ∑ y ∈ T', g y =
      ∑ y ∈ T.filter (fun y ↦ x < y ∧ y < r), g y +
        ∑ y ∈ T.filter (fun y ↦ -r < y ∧ y < x), g y + g x := by
    rw [← Finset.sum_filter_add_sum_filter_not T' (fun y ↦ x < y), hTR,
      ← Finset.sum_filter_add_sum_filter_not (T'.filter (fun y ↦ ¬ x < y)) (fun y ↦ y < x),
      hTL, hTx, Finset.sum_singleton, add_assoc]
  rw [hsplit]
  have hgt : ∑ y ∈ T.filter (fun y ↦ x < y ∧ y < r), g y =
      (∑ y ∈ T.filter (fun y ↦ x < y ∧ y < r), polyDerivJump f j y * (r - y) ^ j) *
        (r + x) ^ n := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hxy : x < y := (Finset.mem_filter.mp hy).2.1
    simp only [g, pjOmega_def, pjGamma_def, sgnRight_pos (sub_pos.mpr hxy),
      sgnLeft_pos (sub_pos.mpr hxy), one_pow, one_mul, pjE_eq_of_le hxy.le, mul_pow, hpowR,
      polyDerivJump_def]; ring
  have hlt : ∑ y ∈ T.filter (fun y ↦ -r < y ∧ y < x), g y =
      -((-1 : ℝ) ^ j * ∑ y ∈ T.filter (fun y ↦ -r < y ∧ y < x),
          polyDerivJump f j y * (r + y) ^ j) * (r - x) ^ n := by
    rw [neg_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hyx : y < x := (Finset.mem_filter.mp hy).2.2
    simp only [g, pjOmega_def, pjGamma_def, sgnRight_neg (sub_neg.mpr hyx),
      sgnLeft_neg (sub_neg.mpr hyx), pjE_eq_of_ge hyx.le, mul_pow, hpowL, polyDerivJump_def,
      pow_succ]; ring
  have heq : g x =
      (Polynomial.derivative^[j] (rightPoly f x)).eval x / (j.factorial : ℝ) * (r - x) ^ j *
          (r + x) ^ n -
        (-1 : ℝ) ^ (j + 1) * (Polynomial.derivative^[j] (leftPoly f x)).eval x /
          (j.factorial : ℝ) * (r + x) ^ j * (r - x) ^ n := by
    simp only [g, pjOmega_def, pjGamma_def, sub_self, sgnRight_zero, sgnLeft_zero, one_pow,
      one_mul, pjE_self, hpowR, hpowL]
    rw [show (r ^ 2 - x ^ 2) ^ j = (r - x) ^ j * (r + x) ^ j by rw [← mul_pow]; congr 1; ring]
    ring
  rw [hgt, hlt, heq]; ring

private lemma pj_left_deriv_term {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    {r x : ℝ} (hx : x ∈ Set.Ioo (-r) r) {T : Finset ℝ} (hxT : x ∈ T) (h0T : (0 : ℝ) ∈ T) :
    (by
      classical
      exact ∑ j ∈ Finset.Icc 1 n, ∑ y ∈ T.filter (fun y ↦ -r < y ∧ y < r),
        ((Polynomial.derivative^[j] (leftPoly f y)).eval y / (j.factorial : ℝ) *
          (if y ∈ pjRegion1 r x ∪ pjRegion2 r x ∪ pjRegion3 r x ∪ pjRegion4 r x ∪ pjRegion5 r x
            then (0 : ℝ) else if y ∈ pjRegion6 r x then (-1 : ℝ) ^ (j + 1) - 1
            else 1 - (-1 : ℝ) ^ (j + 1)) * pjE r x y ^ j * pjB (n - j) r x +
        (Polynomial.derivative^[j] (leftPoly f y)).eval y / (j.factorial : ℝ) *
          (if y ∈ pjRegion1 r x ∪ pjRegion2 r x ∪ pjRegion4 r x ∪ pjRegion5 r x then (0 : ℝ)
            else if y ∈ pjRegion3 r x then 2 * (-1 : ℝ) ^ (j + 1)
            else if y ∈ pjRegion6 r x ∪ pjRegion7 r x then (-1 : ℝ) ^ (j + 1) - 1
            else 1 - (-1 : ℝ) ^ j) * pjE r x y ^ j * pjD (n - j) r x)) =
      (r + x) ^ n * ((leftPoly f x).eval r - f x) +
        (r - x) ^ n * ((leftPoly f x).eval (-r) - f x) +
        sgnLeft x * (r - |x|) ^ n *
          ((leftPoly f 0).eval r + (leftPoly f 0).eval (-r) - 2 * f 0) := by
  classical
  have htay_xR := poly_eval_sub_eq_sum_Icc (leftPoly_natDegree_le hf x) x r
  have htay_xL := poly_eval_sub_eq_sum_Icc (leftPoly_natDegree_le hf x) x (-r)
  have htay_0R := poly_eval_sub_eq_sum_Icc (leftPoly_natDegree_le hf 0) 0 r
  have htay_0L := poly_eval_sub_eq_sum_Icc (leftPoly_natDegree_le hf 0) 0 (-r)
  rw [leftPoly_eval hf x] at htay_xR htay_xL
  rw [leftPoly_eval hf 0, sub_zero] at htay_0R htay_0L
  have h0_comb : (leftPoly f 0).eval r + (leftPoly f 0).eval (-r) - 2 * f 0 =
      ∑ j ∈ Finset.Icc 1 n, (1 - (-1 : ℝ) ^ (j + 1)) *
        (Polynomial.derivative^[j] (leftPoly f 0)).eval 0 / (j.factorial : ℝ) * r ^ j := by
    rw [show (leftPoly f 0).eval r + (leftPoly f 0).eval (-r) - 2 * f 0 =
      ((leftPoly f 0).eval r - f 0) + ((leftPoly f 0).eval (-r) - f 0) by ring,
      htay_0R, htay_0L, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_eq_neg_one_mul r, mul_pow, pow_succ]; ring
  rw [htay_xR, htay_xL, h0_comb, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
  have hpowR : (r + x) ^ j * (pjB (n - j) r x + pjD (n - j) r x) = (r + x) ^ n := by
    rw [pjB_add_pjD, ← pow_add, Nat.add_sub_of_le hjn]
  have hpowL : (r - x) ^ j * (pjB (n - j) r x - pjD (n - j) r x) = (r - x) ^ n := by
    rw [pjB_sub_pjD, ← pow_add, Nat.add_sub_of_le hjn]
  let T' := T.filter (fun y ↦ -r < y ∧ y < r)
  have hhr : 0 < r := by linarith [hx.1, hx.2]
  have hxT' : x ∈ T' := Finset.mem_filter.mpr ⟨hxT, hx⟩
  have h0T' : (0 : ℝ) ∈ T' := Finset.mem_filter.mpr ⟨h0T, neg_lt_zero.mpr hhr, hhr⟩
  have hrx2 : (r ^ 2 - x ^ 2) ^ j = (r - x) ^ j * (r + x) ^ j := by
    rw [← mul_pow]; congr 1; ring
  have hmr : (-r - x) ^ j = (-1 : ℝ) ^ j * (r + x) ^ j := by rw [← mul_pow]; congr 1; ring
  have hzero_outside : ∀ y ∈ T', y ≠ x → y ≠ 0 →
      (Polynomial.derivative^[j] (leftPoly f y)).eval y / (j.factorial : ℝ) *
        (if y ∈ pjRegion1 r x ∪ pjRegion2 r x ∪ pjRegion3 r x ∪ pjRegion4 r x ∪ pjRegion5 r x
          then (0 : ℝ) else if y ∈ pjRegion6 r x then (-1 : ℝ) ^ (j + 1) - 1
          else 1 - (-1 : ℝ) ^ (j + 1)) * pjE r x y ^ j * pjB (n - j) r x +
      (Polynomial.derivative^[j] (leftPoly f y)).eval y / (j.factorial : ℝ) *
        (if y ∈ pjRegion1 r x ∪ pjRegion2 r x ∪ pjRegion4 r x ∪ pjRegion5 r x then (0 : ℝ)
          else if y ∈ pjRegion3 r x then 2 * (-1 : ℝ) ^ (j + 1)
          else if y ∈ pjRegion6 r x ∪ pjRegion7 r x then (-1 : ℝ) ^ (j + 1) - 1
          else 1 - (-1 : ℝ) ^ j) * pjE r x y ^ j * pjD (n - j) r x = 0 := by
    intro y hyT' hyx hy0
    rcases exists_mem_pjRegion (r := r) (x := x) (Finset.mem_filter.mp hyT').2 with ⟨i, hi⟩
    have hm := mem_pjRegion_iff_eq hi
    have hi_ne : i ≠ 2 ∧ i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
      · exact hyx hi.2.1
      · exact hy0 hi.2.2
      · exact hy0 hi.2.1
      · exact hyx hi.2.2
      · exact hyx hi.2.1
    change (Polynomial.derivative^[j] (leftPoly f y)).eval y / (j.factorial : ℝ) *
      (if y ∈ pjRegion r x 0 ∪ pjRegion r x 1 ∪ pjRegion r x 2 ∪ pjRegion r x 3 ∪ pjRegion r x 4
        then (0 : ℝ) else if y ∈ pjRegion r x 5 then (-1 : ℝ) ^ (j + 1) - 1
        else 1 - (-1 : ℝ) ^ (j + 1)) * pjE r x y ^ j * pjB (n - j) r x +
      (Polynomial.derivative^[j] (leftPoly f y)).eval y / (j.factorial : ℝ) *
      (if y ∈ pjRegion r x 0 ∪ pjRegion r x 1 ∪ pjRegion r x 3 ∪ pjRegion r x 4 then (0 : ℝ)
        else if y ∈ pjRegion r x 2 then 2 * (-1 : ℝ) ^ (j + 1)
        else if y ∈ pjRegion r x 5 ∪ pjRegion r x 6 then (-1 : ℝ) ^ (j + 1) - 1
        else 1 - (-1 : ℝ) ^ j) * pjE r x y ^ j * pjD (n - j) r x = 0
    simp only [Set.mem_union, hm]
    fin_cases i <;> simp_all
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · have hsub : ({x, (0 : ℝ)} : Finset ℝ) ⊆ T' := fun y hy ↦
      (Finset.mem_insert.mp hy).elim (fun h ↦ h ▸ hxT') (fun h ↦ (Finset.mem_singleton.mp h) ▸ h0T')
    rw [← Finset.sum_subset hsub (fun y hyT' hyn ↦ hzero_outside y hyT'
      (fun h ↦ hyn (Finset.mem_insert.mpr (Or.inl h)))
      (fun h ↦ hyn (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))))),
      Finset.sum_pair hx0.ne]
    have hmx := mem_pjRegion_iff_eq (i := 8) (show x ∈ pjRegion r x 8 from ⟨hx, rfl, hx0⟩)
    have hm0 := mem_pjRegion_iff_eq (i := 5)
      (show (0 : ℝ) ∈ pjRegion r x 5 from ⟨⟨neg_lt_zero.mpr hhr, hhr⟩, hx0, rfl⟩)
    simp only [pjRegion, Set.mem_union] at hmx hm0 ⊢
    simp only [hmx 0, hmx 1, hmx 2, hmx 3, hmx 4, hmx 5, hmx 6,
      hm0 0, hm0 1, hm0 2, hm0 3, hm0 4, hm0 5, hm0 6,
      Fin.reduceEq, or_false, ↓reduceIte,
      sgnLeft_neg hx0, abs_of_neg hx0, sub_neg_eq_add, pjE_self, pjE_eq_of_le hx0.le, sub_zero]
    rw [hrx2, hmr, mul_pow, pow_succ]
    linear_combination
      (Polynomial.derivative^[j] (leftPoly f x)).eval x / (j.factorial : ℝ) * (r - x) ^ j * hpowR +
      (-1 : ℝ) ^ j * (Polynomial.derivative^[j] (leftPoly f x)).eval x / (j.factorial : ℝ) *
        (r + x) ^ j * hpowL +
      ((-1 : ℝ) ^ (j + 1) - 1) * (Polynomial.derivative^[j] (leftPoly f 0)).eval 0 /
        (j.factorial : ℝ) * r ^ j * hpowR
  · simp only [add_zero, sub_zero, abs_zero, sgnLeft_zero, pjD_at_zero, mul_zero]
    have hsum0 : ∑ y ∈ T',
        (Polynomial.derivative^[j] (leftPoly f y)).eval y / (j.factorial : ℝ) *
          (if y ∈ pjRegion1 r 0 ∪ pjRegion2 r 0 ∪ pjRegion3 r 0 ∪ pjRegion4 r 0 ∪ pjRegion5 r 0
            then (0 : ℝ) else if y ∈ pjRegion6 r 0 then (-1 : ℝ) ^ (j + 1) - 1
            else 1 - (-1 : ℝ) ^ (j + 1)) * pjE r 0 y ^ j * pjB (n - j) r 0 = 0 := by
      refine Finset.sum_eq_zero fun y hyT' ↦ ?_
      have hyI := (Finset.mem_filter.mp hyT').2
      have hmem : y ∈ pjRegion1 r 0 ∪ pjRegion2 r 0 ∪ pjRegion3 r 0 ∪ pjRegion4 r 0 ∪
          pjRegion5 r 0 := by
        rcases lt_trichotomy y 0 with h1 | rfl | h1
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hyI, by simp [h1]⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨hyI, rfl, rfl⟩))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hyI, by simp [h1]⟩)))
      simp [hmem]
    rw [hsum0, neg_eq_neg_one_mul r, mul_pow, pow_succ]; ring
  · have hsub : ({x, (0 : ℝ)} : Finset ℝ) ⊆ T' := fun y hy ↦
      (Finset.mem_insert.mp hy).elim (fun h ↦ h ▸ hxT') (fun h ↦ (Finset.mem_singleton.mp h) ▸ h0T')
    rw [← Finset.sum_subset hsub (fun y hyT' hyn ↦ hzero_outside y hyT'
      (fun h ↦ hyn (Finset.mem_insert.mpr (Or.inl h)))
      (fun h ↦ hyn (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))))),
      Finset.sum_pair hx0.ne']
    have hmx := mem_pjRegion_iff_eq (i := 7) (show x ∈ pjRegion r x 7 from ⟨hx, hx0, rfl⟩)
    have hm0 := mem_pjRegion_iff_eq (i := 6)
      (show (0 : ℝ) ∈ pjRegion r x 6 from ⟨⟨neg_lt_zero.mpr hhr, hhr⟩, rfl, hx0⟩)
    simp only [pjRegion, Set.mem_union] at hmx hm0 ⊢
    simp only [hmx 0, hmx 1, hmx 2, hmx 3, hmx 4, hmx 5, hmx 6,
      hm0 0, hm0 1, hm0 2, hm0 3, hm0 4, hm0 5, hm0 6,
      Fin.reduceEq, or_false, or_true, ↓reduceIte,
      sgnLeft_pos hx0, abs_of_pos hx0, pjE_self, pjE_eq_of_ge hx0.le, add_zero]
    rw [hrx2, hmr, mul_pow, pow_succ]
    linear_combination
      (Polynomial.derivative^[j] (leftPoly f x)).eval x / (j.factorial : ℝ) * (r - x) ^ j * hpowR +
      (-1 : ℝ) ^ j * (Polynomial.derivative^[j] (leftPoly f x)).eval x / (j.factorial : ℝ) *
        (r + x) ^ j * hpowL +
      (1 - (-1 : ℝ) ^ (j + 1)) * (Polynomial.derivative^[j] (leftPoly f 0)).eval 0 /
        (j.factorial : ℝ) * r ^ j * hpowL

/-- The $n$-th tropical Poisson–Jensen formula for an $n$-th tropical meromorphic function `f` at
any point `x ∈ (-r, r)` (`r > 0`) and finite set `S` containing all singularities of `f` in
`(-r, r)`. -/
theorem tropPoissonJensenFormula {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) {r x : ℝ}
    (hr : 0 < r) (hx : x ∈ Set.Ioo (-r) r) {S : Finset ℝ}
    (hS : ∀ y ∈ Set.Ioo (-r) r, (∃ j ∈ Set.Icc 1 n, tropJump f j y ≠ 0) → y ∈ S) :
    f x = by
      classical
      exact (f r + f (-r)) / 2 + pjD n r x / (2 * pjB n r x) * (f r - f (-r)) -
        ∑ j ∈ Finset.Icc 1 n,
          ((∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion1 r x ∪ pjRegion2 r x ∪ pjRegion3 r x ∪
                pjRegion6 r x ∪ pjRegion8 r x),
              tropJump f j y * pjE r x y ^ j * (pjB (n - j) r x / (2 * pjB n r x))) +
            (-1 : ℝ) ^ (j + 1) *
              ∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion4 r x ∪ pjRegion5 r x ∪ pjRegion7 r x ∪
                  pjRegion9 r x),
                tropJump f j y * pjE r x y ^ j * (pjB (n - j) r x / (2 * pjB n r x))) -
        ∑ j ∈ Finset.Icc 1 n,
          (-(∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion1 r x),
              tropJump f j y * pjE r x y ^ j * (pjD (n - j) r x / (2 * pjB n r x))) +
            ∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion2 r x ∪ pjRegion6 r x ∪ pjRegion8 r x),
              tropJump f j y * pjE r x y ^ j * (pjD (n - j) r x / (2 * pjB n r x)) +
            (-1 : ℝ) ^ j * ∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion4 r x ∪ pjRegion7 r x),
              tropJump f j y * pjE r x y ^ j * (pjD (n - j) r x / (2 * pjB n r x)) +
            (-1 : ℝ) ^ (j + 1) * ∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion5 r x ∪ pjRegion9 r x),
              tropJump f j y * pjE r x y ^ j * (pjD (n - j) r x / (2 * pjB n r x))) -
        ((r + x) ^ n / (2 * pjB n r x) * ((leftPoly f x).eval r - f x) +
          (r - x) ^ n / (2 * pjB n r x) * ((leftPoly f x).eval (-r) - f x)) -
        sgnLeft x * (r - |x|) ^ n / (2 * pjB n r x) *
          ((leftPoly f 0).eval r + (leftPoly f 0).eval (-r) - 2 * f 0) := by
  classical
  let T : Finset ℝ :=
    insert x (insert 0 (S ∪ (finite_rightPoly_ne_leftPoly hf (-r) r).toFinset))
  have hxT : x ∈ T := Finset.mem_insert_self _ _
  have h0T : (0 : ℝ) ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hST : S ⊆ T := fun y hy ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hy))
  have hT_sing : ∀ y ∈ Set.Ioo (-r) r, rightPoly f y ≠ leftPoly f y → y ∈ T := fun y hy hne ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
      ((Set.Finite.mem_toFinset _).mpr ⟨⟨hy.1.le, hy.2.le⟩, hne⟩)))
  have hdiff := pj_diff_eq_sum_omega_gamma hf hr hx hxT hT_sing
  have hBne : (2 * pjB n r x) ≠ 0 := (mul_pos two_pos (pjB_pos n hx)).ne'
  have hlhs : (f r - f x) * (r + x) ^ n - (f x - f (-r)) * (r - x) ^ n =
      (f r + f (-r)) * pjB n r x + (f r - f (-r)) * pjD n r x - f x * (2 * pjB n r x) := by
    rw [pjB_def, pjD_def]; ring
  have hjump_eq : ∀ j ∈ Finset.Icc 1 n, ∀ (Q : Set ℝ) [DecidablePred (· ∈ Q)] (w : ℝ → ℝ),
      (∀ y, y ∈ Q → y ∈ Set.Ioo (-r) r) →
      ∑ y ∈ (T.filter (fun y ↦ -r < y ∧ y < r)).filter (· ∈ Q), tropJump f j y * w y =
        ∑ y ∈ S.filter (· ∈ Q), tropJump f j y * w y := fun j hj Q _ w hQ ↦ by
    have hflt : (T.filter (fun y ↦ -r < y ∧ y < r)).filter (· ∈ Q) = T.filter (· ∈ Q) := by
      ext y; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hQ y h2⟩, h2⟩⟩
    rw [hflt]
    refine (Finset.sum_subset (Finset.filter_subset_filter _ hST) fun y hyT hyS ↦ ?_).symm
    have hPy : y ∈ Q := (Finset.mem_filter.mp hyT).2
    have hj0 : tropJump f j y = 0 := by
      by_contra hne
      exact hyS (Finset.mem_filter.mpr ⟨hS y (hQ y hPy) ⟨j, Finset.mem_Icc.mp hj, hne⟩, hPy⟩)
    rw [hj0, zero_mul]
  have hBsum : ∀ j ∈ Finset.Icc 1 n,
      ∑ y ∈ T.filter (fun y ↦ -r < y ∧ y < r),
        tropJump f j y *
          (if y ∈ pjRegion1 r x ∪ pjRegion2 r x ∪ pjRegion3 r x ∪ pjRegion6 r x ∪ pjRegion8 r x
            then (1 : ℝ) else (-1 : ℝ) ^ (j + 1)) * pjE r x y ^ j * pjB (n - j) r x =
      (2 * pjB n r x) *
        ((∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion1 r x ∪ pjRegion2 r x ∪ pjRegion3 r x ∪
              pjRegion6 r x ∪ pjRegion8 r x),
            tropJump f j y * pjE r x y ^ j * (pjB (n - j) r x / (2 * pjB n r x))) +
          (-1 : ℝ) ^ (j + 1) *
            ∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion4 r x ∪ pjRegion5 r x ∪ pjRegion7 r x ∪
                pjRegion9 r x),
              tropJump f j y * pjE r x y ^ j * (pjB (n - j) r x / (2 * pjB n r x))) := by
    intro j hj
    let A := pjRegion1 r x ∪ pjRegion2 r x ∪ pjRegion3 r x ∪ pjRegion6 r x ∪ pjRegion8 r x
    let B := pjRegion4 r x ∪ pjRegion5 r x ∪ pjRegion7 r x ∪ pjRegion9 r x
    have hAIoo : ∀ y, y ∈ A → y ∈ Set.Ioo (-r) r := fun y hy ↦ by
      rcases hy with (((h | h) | h) | h) | h <;> exact h.1
    have hBIoo : ∀ y, y ∈ B → y ∈ Set.Ioo (-r) r := fun y hy ↦ by
      rcases hy with ((h | h) | h) | h <;> exact h.1
    have hterm : ∀ y ∈ T.filter (fun y ↦ -r < y ∧ y < r),
        tropJump f j y * (if y ∈ A then (1 : ℝ) else (-1 : ℝ) ^ (j + 1)) * pjE r x y ^ j *
            pjB (n - j) r x =
          (if y ∈ A then tropJump f j y * (pjE r x y ^ j * pjB (n - j) r x) else 0) +
          (if y ∈ B then (-1 : ℝ) ^ (j + 1) *
            (tropJump f j y * (pjE r x y ^ j * pjB (n - j) r x)) else 0) := by
      intro y hy
      rcases exists_mem_pjRegion (r := r) (x := x) (Finset.mem_filter.mp hy).2 with ⟨i, hi⟩
      have hm := mem_pjRegion_iff_eq hi
      change tropJump f j y *
          (if y ∈ pjRegion r x 0 ∪ pjRegion r x 1 ∪ pjRegion r x 2 ∪ pjRegion r x 5 ∪
              pjRegion r x 7 then (1 : ℝ) else (-1 : ℝ) ^ (j + 1)) * pjE r x y ^ j *
            pjB (n - j) r x =
        (if y ∈ pjRegion r x 0 ∪ pjRegion r x 1 ∪ pjRegion r x 2 ∪ pjRegion r x 5 ∪
            pjRegion r x 7 then tropJump f j y * (pjE r x y ^ j * pjB (n - j) r x) else 0) +
        (if y ∈ pjRegion r x 3 ∪ pjRegion r x 4 ∪ pjRegion r x 6 ∪ pjRegion r x 8
          then (-1 : ℝ) ^ (j + 1) * (tropJump f j y * (pjE r x y ^ j * pjB (n - j) r x)) else 0)
      simp only [Set.mem_union, hm, Fin.ext_iff]
      fin_cases i <;> dsimp only <;> norm_num <;> ring
    have hscale : ∀ (Q : Set ℝ) [DecidablePred (· ∈ Q)] (w : ℝ),
        ∑ y ∈ S.filter (· ∈ Q), tropJump f j y * (pjE r x y ^ j * w) =
          (2 * pjB n r x) *
            ∑ y ∈ S.filter (· ∈ Q), tropJump f j y * pjE r x y ^ j * (w / (2 * pjB n r x)) :=
      fun Q _ w ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by
          rw [mul_comm (2 * pjB n r x), mul_assoc _ (w / _), div_mul_cancel₀ _ hBne, mul_assoc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter, ← Finset.mul_sum, hjump_eq j hj A _ hAIoo, hjump_eq j hj B _ hBIoo,
      hscale A, hscale B]
    change (2 * pjB n r x) * _ + (-1 : ℝ) ^ (j + 1) * ((2 * pjB n r x) * _) = _; ring
  have hDsum : ∀ j ∈ Finset.Icc 1 n,
      ∑ y ∈ T.filter (fun y ↦ -r < y ∧ y < r),
        tropJump f j y *
          (if y ∈ pjRegion1 r x then (-1 : ℝ)
            else if y ∈ pjRegion2 r x ∪ pjRegion3 r x ∪ pjRegion6 r x ∪ pjRegion8 r x then 1
            else if y ∈ pjRegion4 r x ∪ pjRegion7 r x then (-1 : ℝ) ^ j
            else (-1 : ℝ) ^ (j + 1)) * pjE r x y ^ j * pjD (n - j) r x =
      (2 * pjB n r x) *
        (-(∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion1 r x),
            tropJump f j y * pjE r x y ^ j * (pjD (n - j) r x / (2 * pjB n r x))) +
          ∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion2 r x ∪ pjRegion6 r x ∪ pjRegion8 r x),
            tropJump f j y * pjE r x y ^ j * (pjD (n - j) r x / (2 * pjB n r x)) +
          (-1 : ℝ) ^ j * ∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion4 r x ∪ pjRegion7 r x),
            tropJump f j y * pjE r x y ^ j * (pjD (n - j) r x / (2 * pjB n r x)) +
          (-1 : ℝ) ^ (j + 1) * ∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion5 r x ∪ pjRegion9 r x),
            tropJump f j y * pjE r x y ^ j * (pjD (n - j) r x / (2 * pjB n r x))) := by
    intro j hj
    let R1 := pjRegion1 r x
    let R2 := pjRegion2 r x ∪ pjRegion6 r x ∪ pjRegion8 r x
    let R4 := pjRegion4 r x ∪ pjRegion7 r x
    let R5 := pjRegion5 r x ∪ pjRegion9 r x
    have hR1 : ∀ y, y ∈ R1 → y ∈ Set.Ioo (-r) r := fun _ h ↦ h.1
    have hR2 : ∀ y, y ∈ R2 → y ∈ Set.Ioo (-r) r := fun _ h ↦ by
      rcases h with (h | h) | h <;> exact h.1
    have hR4 : ∀ y, y ∈ R4 → y ∈ Set.Ioo (-r) r := fun _ h ↦ by rcases h with h | h <;> exact h.1
    have hR5 : ∀ y, y ∈ R5 → y ∈ Set.Ioo (-r) r := fun _ h ↦ by rcases h with h | h <;> exact h.1
    have hterm : ∀ y ∈ T.filter (fun y ↦ -r < y ∧ y < r),
        tropJump f j y *
          (if y ∈ pjRegion1 r x then (-1 : ℝ)
            else if y ∈ pjRegion2 r x ∪ pjRegion3 r x ∪ pjRegion6 r x ∪ pjRegion8 r x then 1
            else if y ∈ pjRegion4 r x ∪ pjRegion7 r x then (-1 : ℝ) ^ j
            else (-1 : ℝ) ^ (j + 1)) * pjE r x y ^ j * pjD (n - j) r x =
        (if y ∈ R1 then -(tropJump f j y * (pjE r x y ^ j * pjD (n - j) r x)) else 0) +
        (if y ∈ R2 then tropJump f j y * (pjE r x y ^ j * pjD (n - j) r x) else 0) +
        (if y ∈ R4 then (-1 : ℝ) ^ j * (tropJump f j y * (pjE r x y ^ j * pjD (n - j) r x))
          else 0) +
        (if y ∈ R5 then (-1 : ℝ) ^ (j + 1) *
          (tropJump f j y * (pjE r x y ^ j * pjD (n - j) r x)) else 0) := by
      intro y hy
      rcases exists_mem_pjRegion (r := r) (x := x) (Finset.mem_filter.mp hy).2 with ⟨i, hi⟩
      have hm := mem_pjRegion_iff_eq hi
      change tropJump f j y *
          (if y ∈ pjRegion r x 0 then (-1 : ℝ)
            else if y ∈ pjRegion r x 1 ∪ pjRegion r x 2 ∪ pjRegion r x 5 ∪ pjRegion r x 7 then 1
            else if y ∈ pjRegion r x 3 ∪ pjRegion r x 6 then (-1 : ℝ) ^ j
            else (-1 : ℝ) ^ (j + 1)) * pjE r x y ^ j * pjD (n - j) r x =
        (if y ∈ pjRegion r x 0 then -(tropJump f j y * (pjE r x y ^ j * pjD (n - j) r x)) else 0) +
        (if y ∈ pjRegion r x 1 ∪ pjRegion r x 5 ∪ pjRegion r x 7
          then tropJump f j y * (pjE r x y ^ j * pjD (n - j) r x) else 0) +
        (if y ∈ pjRegion r x 3 ∪ pjRegion r x 6
          then (-1 : ℝ) ^ j * (tropJump f j y * (pjE r x y ^ j * pjD (n - j) r x)) else 0) +
        (if y ∈ pjRegion r x 4 ∪ pjRegion r x 8
          then (-1 : ℝ) ^ (j + 1) * (tropJump f j y * (pjE r x y ^ j * pjD (n - j) r x)) else 0)
      simp only [Set.mem_union, hm, Fin.ext_iff]
      fin_cases i <;> dsimp only <;> norm_num
      · ring
      · ring
      · rcases hi.2 with ⟨rfl, rfl⟩; simp
      · ring
      · ring
      · ring
      · ring
      · ring
      · ring
    have hscale : ∀ (Q : Set ℝ) [DecidablePred (· ∈ Q)] (w : ℝ),
        ∑ y ∈ S.filter (· ∈ Q), tropJump f j y * (pjE r x y ^ j * w) =
          (2 * pjB n r x) *
            ∑ y ∈ S.filter (· ∈ Q), tropJump f j y * pjE r x y ^ j * (w / (2 * pjB n r x)) :=
      fun Q _ w ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by
          rw [mul_comm (2 * pjB n r x), mul_assoc _ (w / _), div_mul_cancel₀ _ hBne, mul_assoc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter,
      ← Finset.sum_filter, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hjump_eq j hj R1 _ hR1, hjump_eq j hj R2 _ hR2,
      hjump_eq j hj R4 _ hR4, hjump_eq j hj R5 _ hR5,
      hscale R1, hscale R2, hscale R4, hscale R5]
    change _ = (2 * pjB n r x) * _; ring
  have hmain :
      (f r + f (-r)) * pjB n r x + (f r - f (-r)) * pjD n r x - f x * (2 * pjB n r x) =
      (2 * pjB n r x) *
        (∑ j ∈ Finset.Icc 1 n,
          ((∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion1 r x ∪ pjRegion2 r x ∪ pjRegion3 r x ∪
                pjRegion6 r x ∪ pjRegion8 r x),
              tropJump f j y * pjE r x y ^ j * (pjB (n - j) r x / (2 * pjB n r x))) +
            (-1 : ℝ) ^ (j + 1) *
              ∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion4 r x ∪ pjRegion5 r x ∪ pjRegion7 r x ∪
                  pjRegion9 r x),
                tropJump f j y * pjE r x y ^ j * (pjB (n - j) r x / (2 * pjB n r x)))) +
      (2 * pjB n r x) *
        (∑ j ∈ Finset.Icc 1 n,
          (-(∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion1 r x),
              tropJump f j y * pjE r x y ^ j * (pjD (n - j) r x / (2 * pjB n r x))) +
            ∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion2 r x ∪ pjRegion6 r x ∪ pjRegion8 r x),
              tropJump f j y * pjE r x y ^ j * (pjD (n - j) r x / (2 * pjB n r x)) +
            (-1 : ℝ) ^ j * ∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion4 r x ∪ pjRegion7 r x),
              tropJump f j y * pjE r x y ^ j * (pjD (n - j) r x / (2 * pjB n r x)) +
            (-1 : ℝ) ^ (j + 1) * ∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion5 r x ∪ pjRegion9 r x),
              tropJump f j y * pjE r x y ^ j * (pjD (n - j) r x / (2 * pjB n r x)))) +
      ((r + x) ^ n * ((leftPoly f x).eval r - f x) +
        (r - x) ^ n * ((leftPoly f x).eval (-r) - f x) +
        sgnLeft x * (r - |x|) ^ n *
          ((leftPoly f 0).eval r + (leftPoly f 0).eval (-r) - 2 * f 0)) := by
    rw [← hlhs, hdiff, ← pj_left_deriv_term hf hx hxT h0T, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← hBsum j hj, ← hDsum j hj, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [pjOmega_eq_piecewise f j (Finset.mem_filter.mp hy).2,
      pjGamma_eq_piecewise f j (Finset.mem_filter.mp hy).2]
    ring
  apply mul_right_cancel₀ hBne
  have hdiv_mul : ∀ a b : ℝ, a / (2 * pjB n r x) * b * (2 * pjB n r x) = a * b := fun a b ↦ by
    rw [mul_right_comm, div_mul_cancel₀ _ hBne]
  have hrhs_eq :
      ((f r + f (-r)) / 2 + pjD n r x / (2 * pjB n r x) * (f r - f (-r)) -
        ∑ j ∈ Finset.Icc 1 n,
          ((∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion1 r x ∪ pjRegion2 r x ∪ pjRegion3 r x ∪
                pjRegion6 r x ∪ pjRegion8 r x),
              tropJump f j y * pjE r x y ^ j * (pjB (n - j) r x / (2 * pjB n r x))) +
            (-1 : ℝ) ^ (j + 1) *
              ∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion4 r x ∪ pjRegion5 r x ∪ pjRegion7 r x ∪
                  pjRegion9 r x),
                tropJump f j y * pjE r x y ^ j * (pjB (n - j) r x / (2 * pjB n r x))) -
        ∑ j ∈ Finset.Icc 1 n,
          (-(∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion1 r x),
              tropJump f j y * pjE r x y ^ j * (pjD (n - j) r x / (2 * pjB n r x))) +
            ∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion2 r x ∪ pjRegion6 r x ∪ pjRegion8 r x),
              tropJump f j y * pjE r x y ^ j * (pjD (n - j) r x / (2 * pjB n r x)) +
            (-1 : ℝ) ^ j * ∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion4 r x ∪ pjRegion7 r x),
              tropJump f j y * pjE r x y ^ j * (pjD (n - j) r x / (2 * pjB n r x)) +
            (-1 : ℝ) ^ (j + 1) * ∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion5 r x ∪ pjRegion9 r x),
              tropJump f j y * pjE r x y ^ j * (pjD (n - j) r x / (2 * pjB n r x))) -
        ((r + x) ^ n / (2 * pjB n r x) * ((leftPoly f x).eval r - f x) +
          (r - x) ^ n / (2 * pjB n r x) * ((leftPoly f x).eval (-r) - f x)) -
        sgnLeft x * (r - |x|) ^ n / (2 * pjB n r x) *
          ((leftPoly f 0).eval r + (leftPoly f 0).eval (-r) - 2 * f 0)) * (2 * pjB n r x) =
      (f r + f (-r)) * pjB n r x + (f r - f (-r)) * pjD n r x -
        (2 * pjB n r x) *
          (∑ j ∈ Finset.Icc 1 n,
            ((∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion1 r x ∪ pjRegion2 r x ∪ pjRegion3 r x ∪
                  pjRegion6 r x ∪ pjRegion8 r x),
                tropJump f j y * pjE r x y ^ j * (pjB (n - j) r x / (2 * pjB n r x))) +
              (-1 : ℝ) ^ (j + 1) *
                ∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion4 r x ∪ pjRegion5 r x ∪ pjRegion7 r x ∪
                    pjRegion9 r x),
                  tropJump f j y * pjE r x y ^ j * (pjB (n - j) r x / (2 * pjB n r x)))) -
        (2 * pjB n r x) *
          (∑ j ∈ Finset.Icc 1 n,
            (-(∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion1 r x),
                tropJump f j y * pjE r x y ^ j * (pjD (n - j) r x / (2 * pjB n r x))) +
              ∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion2 r x ∪ pjRegion6 r x ∪ pjRegion8 r x),
                tropJump f j y * pjE r x y ^ j * (pjD (n - j) r x / (2 * pjB n r x)) +
              (-1 : ℝ) ^ j * ∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion4 r x ∪ pjRegion7 r x),
                tropJump f j y * pjE r x y ^ j * (pjD (n - j) r x / (2 * pjB n r x)) +
              (-1 : ℝ) ^ (j + 1) * ∑ y ∈ S.filter (fun y ↦ y ∈ pjRegion5 r x ∪ pjRegion9 r x),
                tropJump f j y * pjE r x y ^ j * (pjD (n - j) r x / (2 * pjB n r x)))) -
        ((r + x) ^ n * ((leftPoly f x).eval r - f x) +
          (r - x) ^ n * ((leftPoly f x).eval (-r) - f x) +
          sgnLeft x * (r - |x|) ^ n *
            ((leftPoly f 0).eval r + (leftPoly f 0).eval (-r) - 2 * f 0)) := by
    simp only [sub_mul, add_mul, hdiv_mul]; ring
  rw [hrhs_eq]; linarith

/-- Specialization of the $n$-th tropical Poisson–Jensen formula to `x = 0`, recovering the
$n$-th tropical Jensen formula in terms of integrated root and pole counting functions. -/
theorem tropJensenFormula_at_zero {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) {r : ℝ}
    (hr : 0 < r) :
    f 0 = (f r + f (-r)) / 2 -
      (∑ j ∈ Finset.Icc 1 n, tropCounting (tropInv f) j r) +
      (∑ j ∈ Finset.Icc 1 n, tropCounting f j r) := by
  classical
  let S := (finite_tropJump_ne_zero hf (-r) r).toFinset
  have hS : ∀ y ∈ Set.Ioo (-r) r, (∃ j ∈ Set.Icc 1 n, tropJump f j y ≠ 0) → y ∈ S :=
    fun y hy hex ↦ (Set.Finite.mem_toFinset _).mpr ⟨⟨hy.1.le, hy.2.le⟩, hex⟩
  have hpj := tropPoissonJensenFormula hf hr ⟨neg_lt_zero.mpr hr, hr⟩ hS
  have hreg_empty : ∀ y, y ∉ pjRegion4 r 0 ∪ pjRegion5 r 0 ∪ pjRegion7 r 0 ∪ pjRegion9 r 0 := by
    intro y hy; rcases hy with ((h | h) | h) | h
    · exact absurd h.2.1 (not_lt.mpr h.2.2.le)
    · exact absurd h.2.1 (not_lt.mpr h.2.2.le)
    · exact lt_irrefl 0 h.2.2
    · exact lt_irrefl 0 h.2.2
  have hreg_Ioo : ∀ y, y ∈ pjRegion1 r 0 ∪ pjRegion2 r 0 ∪ pjRegion3 r 0 ∪ pjRegion6 r 0 ∪
      pjRegion8 r 0 ↔ -r < y ∧ y < r := fun y ↦
    ⟨fun hy ↦ by rcases hy with (((h | h) | h) | h) | h <;> exact h.1, fun hy ↦ by
      rcases lt_trichotomy y 0 with h | rfl | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hy, by simp [h]⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨hy, rfl, rfl⟩))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hy, by simp [h]⟩)))⟩
  have hflt1 : S.filter (fun y ↦ y ∈ pjRegion1 r 0 ∪ pjRegion2 r 0 ∪ pjRegion3 r 0 ∪
      pjRegion6 r 0 ∪ pjRegion8 r 0) = S.filter (fun y ↦ -r < y ∧ y < r) := by
    ext y; simp only [Finset.mem_filter, hreg_Ioo]
  have hflt2 : S.filter (fun y ↦ y ∈ pjRegion4 r 0 ∪ pjRegion5 r 0 ∪ pjRegion7 r 0 ∪
      pjRegion9 r 0) = ∅ := by ext y; simp [hreg_empty]
  simp only [hflt1, hflt2, mul_zero, add_zero, pjD_at_zero, zero_div, zero_mul,
    Finset.sum_const_zero, neg_zero, sub_zero, abs_zero, sgnLeft_zero, pjE_zero, pjB_at_zero,
    Finset.sum_empty] at hpj
  have hlast : (r ^ n / (2 * r ^ n) * ((leftPoly f 0).eval r - f 0) +
      r ^ n / (2 * r ^ n) * ((leftPoly f 0).eval (-r) - f 0)) +
      -1 * r ^ n / (2 * r ^ n) * ((leftPoly f 0).eval r + (leftPoly f 0).eval (-r) - 2 * f 0) =
      0 := by field_simp [pow_ne_zero n hr.ne']; ring
  have hsum_eq :
      ∑ j ∈ Finset.Icc 1 n, ∑ y ∈ S.filter (fun y ↦ -r < y ∧ y < r),
        tropJump f j y * (r * (r - |y|)) ^ j * (r ^ (n - j) / (2 * r ^ n)) =
      ∑ j ∈ Finset.Icc 1 n, tropCounting (tropInv f) j r -
        ∑ j ∈ Finset.Icc 1 n, tropCounting f j r := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_Icc.mp hj
    have hS1 : ∀ y ∈ Set.Ioo (-r) r, tropJump f j y < 0 → y ∈ S := fun y hy hlt ↦
      hS y hy ⟨j, hj', hlt.ne⟩
    have hS2 : ∀ y ∈ Set.Ioo (-r) r, tropJump (tropInv f) j y < 0 → y ∈ S := fun y hy hlt ↦
      hS y hy ⟨j, hj', fun h0 ↦ by
        change tropJump (-f) j y < 0 at hlt; rw [tropJump_neg, h0, neg_zero] at hlt
        exact lt_irrefl 0 hlt⟩
    rw [tropCounting_eq_sum hf.tropInv hj' r hS2, tropCounting_eq_sum hf hj' r hS1, ← sub_div,
      ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr.ne'
    have hrpow : r ^ j * r ^ (n - j) = r ^ n := by rw [← pow_add, Nat.add_sub_of_le hj'.2]
    have hmax : max (-tropJump (tropInv f) j y) 0 - max (-tropJump f j y) 0 = tropJump f j y := by
      change max (-tropJump (-f) j y) 0 - max (-tropJump f j y) 0 = tropJump f j y
      rw [tropJump_neg, neg_neg]
      rcases le_total (tropJump f j y) 0 with h | h <;> simp [h]
    rw [mul_pow, ← sub_mul, hmax]
    calc tropJump f j y * (r ^ j * (r - |y|) ^ j) * (r ^ (n - j) / (2 * r ^ n))
        = tropJump f j y * (r - |y|) ^ j * (r ^ j * r ^ (n - j)) / (2 * r ^ n) := by ring
      _ = tropJump f j y * (r - |y|) ^ j * r ^ n / (2 * r ^ n) := by rw [hrpow]
      _ = tropJump f j y * (r - |y|) ^ j / 2 := by field_simp [hrn]
  linarith [hpj, hlast, hsum_eq]

/-! ### 5. Explicit Degree-3 Worked Example -/

private def ex3P1 : ℝ[X] :=
  Polynomial.C (-2) * Polynomial.X ^ 3 + Polynomial.C (-17) * Polynomial.X ^ 2 +
    Polynomial.C (-46) * Polynomial.X + Polynomial.C (-40)
private def ex3P2 : ℝ[X] :=
  Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 6 * Polynomial.X + Polynomial.C 4
private def ex3P3 : ℝ[X] := Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 1
private def ex3P4 : ℝ[X] := -Polynomial.X + Polynomial.C 5
private def ex3P5 : ℝ[X] :=
  Polynomial.C 3 * Polynomial.X ^ 3 + Polynomial.C (-15) * Polynomial.X ^ 2 +
    Polynomial.C 18 * Polynomial.X + Polynomial.C 3

/-- Degree-`3` piecewise cubic tropical meromorphic example on `ℝ`, agreeing on `(-3, 3)` with
the five-piece cubic/quadratic/linear function illustrating the $3$-rd tropical Jensen formula. -/
def example3Fun (x : ℝ) : ℝ :=
  if x ≤ -2 then -2 * x ^ 3 - 17 * x ^ 2 - 46 * x - 40
  else if x ≤ -1 then 2 * x ^ 2 + 6 * x + 4
  else if x ≤ 1 then x ^ 2 + 2 * x + 1
  else if x ≤ 2 then -x + 5
  else 3 * x ^ 3 - 15 * x ^ 2 + 18 * x + 3

theorem example3Fun_eq_piece1 {x : ℝ} (hx : x ≤ -2) :
    example3Fun x = -2 * x ^ 3 - 17 * x ^ 2 - 46 * x - 40 := by simp [example3Fun, hx]

theorem example3Fun_eq_piece2 {x : ℝ} (hx1 : -2 ≤ x) (hx2 : x ≤ -1) :
    example3Fun x = 2 * x ^ 2 + 6 * x + 4 := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · simp [example3Fun]; norm_num
  · simp [example3Fun, not_le.mpr hlt, hx2]

theorem example3Fun_eq_piece3 {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    example3Fun x = x ^ 2 + 2 * x + 1 := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · simp [example3Fun]; norm_num
  · simp [example3Fun, show ¬ x ≤ -2 by linarith, not_le.mpr hlt, hx2]

theorem example3Fun_eq_piece4 {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    example3Fun x = -x + 5 := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · simp [example3Fun]; norm_num
  · simp [example3Fun, show ¬ x ≤ -2 by linarith, show ¬ x ≤ -1 by linarith, not_le.mpr hlt, hx2]

theorem example3Fun_eq_piece5 {x : ℝ} (hx : 2 ≤ x) :
    example3Fun x = 3 * x ^ 3 - 15 * x ^ 2 + 18 * x + 3 := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp [example3Fun]; norm_num
  · simp [example3Fun, show ¬ x ≤ -2 by linarith, show ¬ x ≤ -1 by linarith,
      show ¬ x ≤ 1 by linarith, not_le.mpr hlt]

private lemma ex3P_eqOn_1 (x : ℝ) (hx : x ≤ -2) : example3Fun x = ex3P1.eval x := by
  rw [example3Fun_eq_piece1 hx]; simp [ex3P1]; ring
private lemma ex3P_eqOn_2 (x : ℝ) (hx : x ∈ Set.Icc (-2 : ℝ) (-1)) :
    example3Fun x = ex3P2.eval x := by rw [example3Fun_eq_piece2 hx.1 hx.2]; simp [ex3P2]
private lemma ex3P_eqOn_3 (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    example3Fun x = ex3P3.eval x := by rw [example3Fun_eq_piece3 hx.1 hx.2]; simp [ex3P3]
private lemma ex3P_eqOn_4 (x : ℝ) (hx : x ∈ Set.Icc (1 : ℝ) 2) :
    example3Fun x = ex3P4.eval x := by rw [example3Fun_eq_piece4 hx.1 hx.2]; simp [ex3P4]
private lemma ex3P_eqOn_5 (x : ℝ) (hx : 2 ≤ x) : example3Fun x = ex3P5.eval x := by
  rw [example3Fun_eq_piece5 hx]; simp [ex3P5]; ring

private lemma isPiecewisePolyOn_of_eqOn' {n : ℕ} {f : ℝ → ℝ} {P : ℝ[X]} (hP : P.natDegree ≤ n)
    {a b : ℝ} (hEq : Set.EqOn f P.eval (Set.Icc a b)) : IsPiecewisePolyOn n f a b :=
  ⟨P.continuous.continuousOn.congr fun _ ht ↦ hEq ht, fun _ ↦
    ⟨1, fun i ↦ if i = 0 then a else b, fun _ ↦ P, rfl, rfl,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
      fun i ↦ ⟨hP, fun t ht ↦ by fin_cases i; exact hEq ht⟩⟩⟩

private lemma ex3P1_deg : ex3P1.natDegree ≤ 3 := by unfold ex3P1; compute_degree!
private lemma ex3P2_deg : ex3P2.natDegree ≤ 3 := by unfold ex3P2; compute_degree!
private lemma ex3P3_deg : ex3P3.natDegree ≤ 3 := by unfold ex3P3; compute_degree!
private lemma ex3P4_deg : ex3P4.natDegree ≤ 3 := by unfold ex3P4; compute_degree!
private lemma ex3P5_deg : ex3P5.natDegree ≤ 3 := by unfold ex3P5; compute_degree!

/-- `example3Fun` is `3`-rd tropical meromorphic on `ℝ`. -/
theorem example3Fun_meromorphic : IsTropicalMeromorphic 3 example3Fun := by
  have huniv : Set.Iic (-2 : ℝ) ∪ (Set.Icc (-2) (-1) ∪ (Set.Icc (-1) 1 ∪
      (Set.Icc 1 2 ∪ Set.Ici 2))) = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, Set.mem_univ, iff_true]
    by_cases h1 : x ≤ -2; · exact Or.inl h1
    by_cases h2 : x ≤ -1; · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
    by_cases h3 : x ≤ 1; · exact Or.inr (Or.inr (Or.inl ⟨by linarith, h3⟩))
    by_cases h4 : x ≤ 2; · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, h4⟩)))
    exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))
  have hcont : Continuous example3Fun := continuousOn_univ.mp <| by
    rw [← huniv]
    exact (ex3P1.continuous.continuousOn.congr fun x hx ↦ ex3P_eqOn_1 x hx).union_of_isClosed
      ((ex3P2.continuous.continuousOn.congr fun x hx ↦ ex3P_eqOn_2 x hx).union_of_isClosed
        ((ex3P3.continuous.continuousOn.congr fun x hx ↦ ex3P_eqOn_3 x hx).union_of_isClosed
          ((ex3P4.continuous.continuousOn.congr fun x hx ↦ ex3P_eqOn_4 x hx).union_of_isClosed
            (ex3P5.continuous.continuousOn.congr fun x hx ↦ ex3P_eqOn_5 x hx)
            isClosed_Icc isClosed_Ici) isClosed_Icc (isClosed_Icc.union isClosed_Ici))
        isClosed_Icc (isClosed_Icc.union (isClosed_Icc.union isClosed_Ici)))
      isClosed_Iic (isClosed_Icc.union (isClosed_Icc.union (isClosed_Icc.union isClosed_Ici)))
  refine ⟨hcont, fun a b _ ↦ ?_⟩
  let m := min a (-2); let M := max b 2
  have hm2 : m ≤ -2 := min_le_right a (-2)
  have h2M : 2 ≤ M := le_max_right b 2
  exact (((((isPiecewisePolyOn_of_eqOn' ex3P1_deg fun t ht ↦ ex3P_eqOn_1 t ht.2).join hm2
      (by norm_num) (isPiecewisePolyOn_of_eqOn' ex3P2_deg fun t ht ↦ ex3P_eqOn_2 t ht)).join
    (hm2.trans (by norm_num)) (by norm_num)
      (isPiecewisePolyOn_of_eqOn' ex3P3_deg fun t ht ↦ ex3P_eqOn_3 t ht)).join
    (hm2.trans (by norm_num)) (by norm_num)
      (isPiecewisePolyOn_of_eqOn' ex3P4_deg fun t ht ↦ ex3P_eqOn_4 t ht)).join
    (hm2.trans (by norm_num)) h2M
      (isPiecewisePolyOn_of_eqOn' ex3P5_deg fun t ht ↦ ex3P_eqOn_5 t ht.1)).mono
    (min_le_left a (-2)) (le_max_left b 2)

/-- All Table 1 multiplicity jumps of `example3Fun` at `-2, -1, 0, 1, 2`. -/
theorem example3Fun_jumps :
    tropJump example3Fun 1 (-2) = 0 ∧ tropJump example3Fun 2 (-2) = -7 ∧
      tropJump example3Fun 3 (-2) = 2 ∧
    tropJump example3Fun 1 (-1) = -2 ∧ tropJump example3Fun 2 (-1) = 1 ∧
      tropJump example3Fun 3 (-1) = 0 ∧
    tropJump example3Fun 1 0 = 0 ∧ tropJump example3Fun 2 0 = 2 ∧
      tropJump example3Fun 3 0 = 0 ∧
    tropJump example3Fun 1 1 = -5 ∧ tropJump example3Fun 2 1 = -1 ∧
      tropJump example3Fun 3 1 = 0 ∧
    tropJump example3Fun 1 2 = -5 ∧ tropJump example3Fun 2 2 = 3 ∧
      tropJump example3Fun 3 2 = 3 := by
  have hr_m2 : rightPoly example3Fun (-2) = ex3P2 :=
    rightPoly_eq_of_eqOn zero_lt_one fun t ht ↦ ex3P_eqOn_2 t ⟨ht.1, by linarith [ht.2]⟩
  have hl_m2 : leftPoly example3Fun (-2) = ex3P1 :=
    leftPoly_eq_of_eqOn zero_lt_one fun t ht ↦ ex3P_eqOn_1 t ht.2
  have hr_m1 : rightPoly example3Fun (-1) = ex3P3 :=
    rightPoly_eq_of_eqOn zero_lt_one fun t ht ↦ ex3P_eqOn_3 t ⟨ht.1, by linarith [ht.2]⟩
  have hl_m1 : leftPoly example3Fun (-1) = ex3P2 :=
    leftPoly_eq_of_eqOn zero_lt_one fun t ht ↦ ex3P_eqOn_2 t ⟨by linarith [ht.1], ht.2⟩
  have hr_0 : rightPoly example3Fun 0 = ex3P3 :=
    rightPoly_eq_of_eqOn zero_lt_one fun t ht ↦
      ex3P_eqOn_3 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hl_0 : leftPoly example3Fun 0 = ex3P3 :=
    leftPoly_eq_of_eqOn zero_lt_one fun t ht ↦
      ex3P_eqOn_3 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hr_1 : rightPoly example3Fun 1 = ex3P4 :=
    rightPoly_eq_of_eqOn zero_lt_one fun t ht ↦ ex3P_eqOn_4 t ⟨ht.1, by linarith [ht.2]⟩
  have hl_1 : leftPoly example3Fun 1 = ex3P3 :=
    leftPoly_eq_of_eqOn zero_lt_one fun t ht ↦ ex3P_eqOn_3 t ⟨by linarith [ht.1], ht.2⟩
  have hr_2 : rightPoly example3Fun 2 = ex3P5 :=
    rightPoly_eq_of_eqOn zero_lt_one fun t ht ↦ ex3P_eqOn_5 t ht.1
  have hl_2 : leftPoly example3Fun 2 = ex3P4 :=
    leftPoly_eq_of_eqOn zero_lt_one fun t ht ↦ ex3P_eqOn_4 t ⟨by linarith [ht.1], ht.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [tropJump_def, hr_m2, hl_m2, hr_m1, hl_m1, hr_0, hl_0, hr_1, hl_1, hr_2, hl_2,
      ex3P1, ex3P2, ex3P3, ex3P4, ex3P5, Function.iterate_succ_apply', Nat.factorial,
      sgnRight_def, sgnLeft_def] <;>
    norm_num

/-- Verification of the explicit $3$-rd tropical Jensen formula for `example3Fun` on `2 < r < 3`,
evaluating to `1 = example3Fun 0`. -/
theorem example3Fun_jensen {r : ℝ} (hr1 : 2 < r) (_hr2 : r < 3) :
    ((example3Fun r + example3Fun (-r)) / 2 -
      ((r - 1) ^ 2 + 2 * r ^ 2 + 3 * (r - 2) ^ 2 + 2 * (r - 2) ^ 3 + 3 * (r - 2) ^ 3) / 2 +
      (2 * (r - 1) + 5 * (r - 1) + 5 * (r - 2) + 7 * (r - 2) ^ 2 + (r - 1) ^ 2) / 2 =
      example3Fun 0) ∧
    example3Fun 0 = 1 := by
  have h0 : example3Fun 0 = 1 := by rw [example3Fun_eq_piece3 (by norm_num) (by norm_num)]; norm_num
  have hr_pos : example3Fun r = 3 * r ^ 3 - 15 * r ^ 2 + 18 * r + 3 :=
    example3Fun_eq_piece5 hr1.le
  have hr_neg : example3Fun (-r) = 2 * r ^ 3 - 17 * r ^ 2 + 46 * r - 40 := by
    rw [example3Fun_eq_piece1 (by linarith)]; ring
  exact ⟨by rw [h0, hr_pos, hr_neg]; ring, h0⟩

/-! ### 6. Unintegrated Counting Function and Multiple-Integral Representation -/

/-- Unintegrated $j$-th max-plus counting function `n^{(j)}(t, f)`, summing pole multiplicities
`max (-tropJump f j x) 0` over all `x ∈ (-t, t)`. -/
def tropUnintegratedCounting (f : ℝ → ℝ) (j : ℕ) (t : ℝ) : ℝ := by
  classical
  exact if h : {x : ℝ | -t < x ∧ x < t ∧ tropJump f j x < 0}.Finite then
    ∑ x ∈ h.toFinset, (-tropJump f j x) else 0

theorem tropUnintegratedCounting_def (f : ℝ → ℝ) (j : ℕ) (t : ℝ) :
    tropUnintegratedCounting f j t = by
      classical
      exact if h : {x : ℝ | -t < x ∧ x < t ∧ tropJump f j x < 0}.Finite then
        ∑ x ∈ h.toFinset, (-tropJump f j x) else 0 := rfl

theorem tropUnintegratedCounting_eq_sum {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    {j : ℕ} (hj : j ∈ Set.Icc 1 n) (t : ℝ) {S : Finset ℝ}
    (hS : ∀ x ∈ Set.Ioo (-t) t, tropJump f j x < 0 → x ∈ S) :
    tropUnintegratedCounting f j t = by
      classical
      exact ∑ x ∈ S.filter (fun x ↦ -t < x ∧ x < t), max (-tropJump f j x) 0 := by
  classical
  have hfin : {x : ℝ | -t < x ∧ x < t ∧ tropJump f j x < 0}.Finite :=
    (finite_tropJump_ne_zero hf (-t) t).subset fun x hx ↦
      ⟨⟨hx.1.le, hx.2.1.le⟩, j, hj, hx.2.2.ne⟩
  rw [tropUnintegratedCounting_def, dite_eq_left hfin]
  have hsub : hfin.toFinset ⊆ S.filter (fun x ↦ -t < x ∧ x < t) := fun x hx ↦ by
    have hm := (Set.Finite.mem_toFinset _).mp hx
    exact Finset.mem_filter.mpr ⟨hS x ⟨hm.1, hm.2.1⟩ hm.2.2, hm.1, hm.2.1⟩
  refine (Finset.sum_congr rfl fun x hx ↦ ?_).trans (Finset.sum_subset hsub fun x hxQ hxP ↦ ?_)
  · exact (max_eq_left (neg_nonneg.mpr ((Set.Finite.mem_toFinset _).mp hx).2.2.le)).symm
  · have hxI := (Finset.mem_filter.mp hxQ).2
    have hge : 0 ≤ tropJump f j x := by
      by_contra hlt
      exact hxP ((Set.Finite.mem_toFinset _).mpr ⟨hxI.1, hxI.2, not_le.mp hlt⟩)
    rw [max_eq_right (neg_nonpos.mpr hge)]

/-- Multiple-integral identity relating the $j$-th integrated max-plus counting function to the
unintegrated counting function over `(0, r]^j`. -/
theorem tropCounting_eq_integral {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) {j : ℕ}
    (hj : j ∈ Set.Icc 1 n) {r : ℝ} (_hr : 0 < r) :
    tropCounting f j r = (1 / 2 : ℝ) *
      ∫ t : Fin j → ℝ in Set.univ.pi (fun _ ↦ Set.Ioc 0 r),
        tropUnintegratedCounting f j
          (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hj.1⟩⟩) t) := by
  classical
  have : Nonempty (Fin j) := ⟨⟨0, hj.1⟩⟩
  let S : Finset ℝ := (finite_tropJump_ne_zero hf (-r) r).toFinset
  let S' : Finset ℝ := S.filter (fun x ↦ -r < x ∧ x < r)
  have hS : ∀ x ∈ Set.Ioo (-r) r, tropJump f j x < 0 → x ∈ S := fun x hx hlt ↦
    (Set.Finite.mem_toFinset _).mpr ⟨⟨hx.1.le, hx.2.le⟩, j, hj, hlt.ne⟩
  rw [tropCounting_eq_sum hf hj r hS]
  let B : Set (Fin j → ℝ) := Set.univ.pi (fun _ ↦ Set.Ioc 0 r)
  let c : ℝ → ℝ := fun x ↦ max (-tropJump f j x) 0
  let B_x : ℝ → Set (Fin j → ℝ) := fun x ↦ Set.univ.pi (fun _ ↦ Set.Ioc |x| r)
  have hEqOn : Set.EqOn
      (fun t : Fin j → ℝ ↦
        tropUnintegratedCounting f j (Finset.univ.inf' Finset.univ_nonempty t))
      (fun t : Fin j → ℝ ↦ ∑ x ∈ S', (B_x x).indicator (fun _ ↦ c x) t) B := by
    intro t ht
    change tropUnintegratedCounting f j (Finset.univ.inf' Finset.univ_nonempty t) =
      ∑ x ∈ S', (B_x x).indicator (fun _ ↦ c x) t
    let m : ℝ := Finset.univ.inf' Finset.univ_nonempty t
    have hm_le_r : m ≤ r :=
      (Finset.inf'_le t (Finset.mem_univ (⟨0, hj.1⟩ : Fin j))).trans (ht ⟨0, hj.1⟩ trivial).2
    have hSm : ∀ x ∈ Set.Ioo (-m) m, tropJump f j x < 0 → x ∈ S := fun x hx hlt ↦
      hS x ⟨by linarith [hx.1], by linarith [hx.2]⟩ hlt
    rw [show Finset.univ.inf' Finset.univ_nonempty t = m from rfl,
      tropUnintegratedCounting_eq_sum hf hj m hSm]
    have hflt : S.filter (fun x ↦ -m < x ∧ x < m) = S'.filter (fun x ↦ t ∈ B_x x) := by
      ext x
      simp only [S', B_x, Finset.mem_filter, Set.mem_pi, Set.mem_univ, Set.mem_Ioc, true_implies]
      constructor
      · rintro ⟨hxS, h1, h2⟩
        refine ⟨⟨hxS, by linarith, by linarith⟩, fun i ↦ ⟨?_, (ht i trivial).2⟩⟩
        exact lt_of_lt_of_le (abs_lt.mpr ⟨h1, h2⟩) (Finset.inf'_le t (Finset.mem_univ i))
      · rintro ⟨⟨hxS, _, _⟩, hti⟩
        exact ⟨hxS, abs_lt.mp ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hti i).1)⟩
    rw [hflt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hmem : t ∈ B_x x
    · simp [hmem, c]
    · simp [hmem]
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hBx_meas : ∀ x : ℝ, MeasurableSet (B_x x) := fun _ ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hBx_sub : ∀ x ∈ S', B_x x ⊆ B := fun x _ t ht i _ ↦
    ⟨lt_of_le_of_lt (abs_nonneg x) (ht i trivial).1, (ht i trivial).2⟩
  have hBx_vol : ∀ x ∈ S', MeasureTheory.volume.real (B_x x) = (r - |x|) ^ j := fun x hx ↦ by
    have hxlt : |x| < r := abs_lt.mpr (Finset.mem_filter.mp hx).2
    rw [MeasureTheory.Measure.real, MeasureTheory.volume_pi_pi, ENNReal.toReal_prod]
    simp only [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hxlt.le),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hint_ind : ∀ x ∈ S',
      MeasureTheory.IntegrableOn ((B_x x).indicator (fun _ ↦ c x)) B MeasureTheory.volume :=
    fun x _ ↦ MeasureTheory.IntegrableOn.indicator (MeasureTheory.integrableOn_const (hs := by
      rw [MeasureTheory.volume_pi_pi]
      exact (ENNReal.prod_lt_top fun _ _ ↦ by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top).ne))
      (hBx_meas x)
  rw [MeasureTheory.setIntegral_congr_fun hB_meas hEqOn,
    MeasureTheory.integral_finsetSum S' hint_ind]
  have hterm : ∀ x ∈ S',
      ∫ t in B, (B_x x).indicator (fun _ ↦ c x) t = c x * (r - |x|) ^ j := fun x hx ↦ by
    rw [MeasureTheory.setIntegral_indicator (hBx_meas x),
      Set.inter_eq_right.mpr (hBx_sub x hx), MeasureTheory.setIntegral_const,
      hBx_vol x hx, smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hterm]; ring

end Papers.arxiv_2602_03500
