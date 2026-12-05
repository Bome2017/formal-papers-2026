module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alois Schiessl, "A root finding method with
   arbitrary order of convergence", arXiv:2601.22187 (v2), https://arxiv.org/abs/2601.22187.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2601_22187.FixedPoint

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Derivatives of the Fixed-Point Function at `a ^ (1 / M)` (Section 2.2, Theorem (b))

Computes the first derivative `deriv (fixedPointFun a M P)` everywhere and the higher iterated
derivatives `iteratedDeriv k (fixedPointFun a M P) (a ^ ((1 : ℝ) / M))` for `1 ≤ k ≤ P + 1`:

1. `hasDerivAt_fixedPointFun` and `deriv_fixedPointFun`:
   `deriv (fixedPointFun a M P) x = normFactor M P * baseFun a M x ^ P`, vanishing at `a ^ (1 / M)`
   when `0 < P`.
2. `hasDerivAt_baseFun_root`, `baseFun_eq_sub_mul`, and `factorPoly`: derivative
   `HasDerivAt (baseFun a M) (-(M : ℝ) / a ^ (1 / M)) (a ^ (1 / M))` and algebraic factorization
   `baseFun a M x = (x - r) * factorPoly a M r x` around `r = a ^ (1 / M)` with
   `factorPoly a M r r = -M / r`.
3. `iteratedDeriv_baseFun_pow_root`: Leibniz-rule evaluation of `(baseFun a M ^ P)^{(k)}(r)` for
   `k ≤ P`.
4. `normFactor_eq_prod_div_factorial_mul_pow`: algebraic identity
   `normFactor M P = (∏ ℓ ∈ Icc 1 P, (1 + ℓ * M)) / (P ! * M ^ P)`.
5. `iteratedDeriv_fixedPointFun_root`: Theorem (b), showing `F^{(k)}(a ^ (1 / M)) = 0` for
   `1 ≤ k ≤ P` and `F^{(P + 1)}(a ^ (1 / M)) = ((-1)^P / (a^P)^(1/M)) * ∏_{ℓ=1}^P (1 + ℓ M)`.

## Main declarations

- `Papers.arxiv_2601_22187.hasDerivAt_fixedPointFun`
- `Papers.arxiv_2601_22187.deriv_fixedPointFun`
- `Papers.arxiv_2601_22187.deriv_fixedPointFun_root`
- `Papers.arxiv_2601_22187.hasDerivAt_baseFun_root`
- `Papers.arxiv_2601_22187.factorPoly`
- `Papers.arxiv_2601_22187.normFactor_eq_prod_div_factorial_mul_pow`
- `Papers.arxiv_2601_22187.iteratedDeriv_fixedPointFun_root_of_le`
- `Papers.arxiv_2601_22187.iteratedDeriv_fixedPointFun_root_succ`
- `Papers.arxiv_2601_22187.iteratedDeriv_fixedPointFun_root`
- `Papers.arxiv_2601_22187.iteratedDeriv_fixedPointFun_sec24_counterexample`
- `Papers.arxiv_2601_22187.iteratedDeriv_fixedPointFun_zero_ne_zero`

## Source correspondence

- `fp_rootfinding_by_integral.tex` (Section 1 Theorem (b),
  Section 2.2, and Section 2.4 reminder).

## Formalization notes

- Section 2.4 (`fp_rootfinding_by_integral.tex`, line 433,
  `arXiv:2601.22187v2`): the English reminder display of Theorem (b) omits `1 +` inside the
  product, writing `∏_{k=1}^P (k * M)` instead of `∏_{ℓ=1}^P (1 + ℓ * M)` (which appears
  correctly in Theorem (b) at line 97, Section 2.2 at line 377, Section 2.4 at line 489, and the
  German reminder at line 1155); formalized in `iteratedDeriv_fixedPointFun_root_succ` with
  concrete counterexample `iteratedDeriv_fixedPointFun_sec24_counterexample` (see `README.md`).
- German Section 2.4 ('Konvergenzordnung'; `fp_rootfinding_by_integral.tex`, line 1152,
  `arXiv:2601.22187v2`): the German reminder display writes `F(\sqrt[M]{a})^{(k)} = 0` for
  `0 ≤ k ≤ P` instead of `1 ≤ k ≤ P`, whereas the `0`-th derivative at `a ^ (1 / M)` is
  `a ^ (1 / M) ≠ 0`; refuted in `iteratedDeriv_fixedPointFun_zero_ne_zero` (see `README.md`).
-/

@[expose] public section

namespace Papers.arxiv_2601_22187

open scoped Nat
open Finset intervalIntegral

/-- Fundamental Theorem of Calculus derivative of `fixedPointFun a M P` at every `x : ℝ`. -/
theorem hasDerivAt_fixedPointFun (a : ℝ) (M P : ℕ) (x : ℝ) :
    HasDerivAt (fixedPointFun a M P) (normFactor M P * baseFun a M x ^ P) x := by
  have hcont : Continuous (fun t ↦ baseFun a M t ^ P) := (contDiff_baseFun_pow a M P).continuous
  have hint := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  change HasDerivAt (fun y ↦ normFactor M P * ∫ t in (0 : ℝ)..y, baseFun a M t ^ P) _ x
  exact hint.const_mul (normFactor M P)

/-- Formula for `deriv (fixedPointFun a M P)` on `ℝ`. -/
theorem deriv_fixedPointFun (a : ℝ) (M P : ℕ) :
    deriv (fixedPointFun a M P) = fun x ↦ normFactor M P * baseFun a M x ^ P := by
  ext x
  exact (hasDerivAt_fixedPointFun a M P x).deriv

/-- `baseFun a M` vanishes at the positive `M`-th root `a ^ (1 / M)`. -/
lemma baseFun_root {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M) :
    baseFun a M (a ^ ((1 : ℝ) / M)) = 0 := by
  rw [baseFun_def, rpow_inv_nat_pow ha.le hM, div_self ha.ne', sub_self]

/-- Derivative of `baseFun a M` at the root `a ^ (1 / M)` equals `-M / a ^ (1 / M)`. -/
theorem hasDerivAt_baseFun_root {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M) :
    HasDerivAt (baseFun a M) (-(M : ℝ) / a ^ ((1 : ℝ) / M)) (a ^ ((1 : ℝ) / M)) := by
  set r : ℝ := a ^ ((1 : ℝ) / M)
  have hr_ne : r ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have hr_pow : r ^ M = a := rpow_inv_nat_pow ha.le hM
  have hd : HasDerivAt (fun x : ℝ ↦ 1 - x ^ M / a) (-((M : ℝ) * r ^ (M - 1) / a)) r :=
    ((hasDerivAt_pow M r).div_const a).const_sub 1
  have hval : -((M : ℝ) * r ^ (M - 1) / a) = -(M : ℝ) / r := by
    rw [← hr_pow]
    cases M with
    | zero => omega
    | succ m =>
      simp only [Nat.succ_sub_one, pow_succ]
      field_simp
  have hfn : baseFun a M = fun x : ℝ ↦ 1 - x ^ M / a := funext (baseFun_def a M)
  rwa [hval, ← hfn] at hd

/-- First derivative of `fixedPointFun a M P` at `a ^ (1 / M)` vanishes when `0 < P`. -/
theorem deriv_fixedPointFun_root {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M) {P : ℕ} (hP : 0 < P) :
    deriv (fixedPointFun a M P) (a ^ ((1 : ℝ) / M)) = 0 := by
  rw [deriv_fixedPointFun]
  dsimp only
  rw [baseFun_root ha hM, zero_pow hP.ne', mul_zero]

/-- Smooth quotient polynomial `g(x) = -(1 / a) * ∑_{j=0}^{M-1} x ^ j * r ^ (M - 1 - j)` such that
`1 - x ^ M / a = (x - r) * g(x)` when `r ^ M = a`. -/
noncomputable def factorPoly (a : ℝ) (M : ℕ) (r x : ℝ) : ℝ :=
  -(1 / a) * ∑ j ∈ Finset.range M, x ^ j * r ^ (M - 1 - j)

lemma factorPoly_def (a : ℝ) (M : ℕ) (r x : ℝ) :
    factorPoly a M r x = -(1 / a) * ∑ j ∈ Finset.range M, x ^ j * r ^ (M - 1 - j) := rfl

lemma contDiff_factorPoly (a : ℝ) (M : ℕ) (r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (factorPoly a M r) := by
  unfold factorPoly
  fun_prop

private lemma sub_mul_geom_sum (x r : ℝ) (M : ℕ) :
    (x - r) * ∑ j ∈ Finset.range M, x ^ j * r ^ (M - 1 - j) = x ^ M - r ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hpull : (x - r) * ∑ j ∈ Finset.range M, x ^ j * r ^ (M + 1 - 1 - j) =
        ((x - r) * ∑ j ∈ Finset.range M, x ^ j * r ^ (M - 1 - j)) * r := by
      rw [mul_assoc]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < M := Finset.mem_range.mp hj
      have hpow : M - 1 - j + 1 = M + 1 - 1 - j := by omega
      rw [mul_assoc, ← pow_succ, hpow]
    rw [hpull, ih]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, pow_succ]
    ring

/-- Factorization `baseFun a M x = (x - r) * factorPoly a M r x` around `r = a ^ (1 / M)`. -/
lemma baseFun_eq_sub_mul {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M) (x : ℝ) :
    baseFun a M x = (x - a ^ ((1 : ℝ) / M)) * factorPoly a M (a ^ ((1 : ℝ) / M)) x := by
  set r : ℝ := a ^ ((1 : ℝ) / M)
  have hr_pow : r ^ M = a := rpow_inv_nat_pow ha.le hM
  have hgeom := sub_mul_geom_sum x r M
  rw [baseFun_def, factorPoly_def, ← mul_assoc, mul_comm (x - r), mul_assoc, hgeom, hr_pow]
  field_simp
  ring

/-- Evaluation of `factorPoly a M (a ^ (1 / M))` at `a ^ (1 / M)` gives `-M / a ^ (1 / M)`. -/
lemma factorPoly_root {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M) :
    factorPoly a M (a ^ ((1 : ℝ) / M)) (a ^ ((1 : ℝ) / M)) = -M / a ^ ((1 : ℝ) / M) := by
  set r : ℝ := a ^ ((1 : ℝ) / M)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos ha _
  have hr_pow : r ^ M = a := rpow_inv_nat_pow ha.le hM
  have hsum : ∑ j ∈ Finset.range M, r ^ j * r ^ (M - 1 - j) = (M : ℝ) * r ^ (M - 1) := by
    have hterm : ∀ j ∈ Finset.range M, r ^ j * r ^ (M - 1 - j) = r ^ (M - 1) := by
      intro j hj
      have hj_le : j ≤ M - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
      rw [← pow_add, Nat.add_sub_of_le hj_le]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [factorPoly_def, hsum, ← hr_pow]
  cases M with
  | zero => omega
  | succ m =>
    simp only [Nat.succ_sub_one, pow_succ]
    field_simp

/-- Iterated derivative of `(x - r) ^ P` at `x = r` for `k ≤ P`. -/
lemma iteratedDeriv_sub_const_pow (r : ℝ) {P k : ℕ} (hk : k ≤ P) :
    iteratedDeriv k (fun x ↦ (x - r) ^ P) r = if k = P then (P ! : ℝ) else 0 := by
  have hcomp : iteratedDeriv k (fun x ↦ (x - r) ^ P) r =
      iteratedDeriv k (fun y : ℝ ↦ y ^ P) (r - r) :=
    congrFun (iteratedDeriv_comp_sub_const (n := k) (f := fun y : ℝ ↦ y ^ P) r) r
  rw [hcomp, sub_self, iteratedDeriv_pow]
  rcases eq_or_lt_of_le hk with hEq | hlt
  · subst hEq
    simp [Nat.descFactorial_self]
  · have hsub : 0 < P - k := Nat.sub_pos_of_lt hlt
    simp [hlt.ne, zero_pow hsub.ne']

/-- Iterated derivatives of `baseFun a M ^ P` at `r = a ^ (1 / M)` for `k ≤ P` via the Leibniz
rule. -/
theorem iteratedDeriv_baseFun_pow_root {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    (P : ℕ) {k : ℕ} (hk : k ≤ P) :
    iteratedDeriv k (fun x ↦ baseFun a M x ^ P) (a ^ ((1 : ℝ) / M)) =
      if k = P then (P ! : ℝ) * (-(M : ℝ) / a ^ ((1 : ℝ) / M)) ^ P else 0 := by
  set r : ℝ := a ^ ((1 : ℝ) / M)
  have hfun : (fun x ↦ baseFun a M x ^ P) =
      (fun x ↦ (x - r) ^ P) * (fun x ↦ factorPoly a M r x ^ P) := by
    ext x
    dsimp only [Pi.mul_apply]
    rw [baseFun_eq_sub_mul ha hM x, mul_pow]
  have hu : ContDiffAt ℝ k (fun x ↦ (x - r) ^ P) r := by fun_prop
  have hv_top : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ factorPoly a M r x ^ P) :=
    (contDiff_factorPoly a M r).pow P
  have hv : ContDiffAt ℝ k (fun x ↦ factorPoly a M r x ^ P) r :=
    (hv_top.of_le (by exact_mod_cast le_top)).contDiffAt
  rw [hfun, iteratedDeriv_mul hu hv]
  rcases eq_or_lt_of_le hk with hEq | hlt
  · rw [hEq]
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single_of_mem P (Finset.mem_range.mpr (Nat.lt_succ_self P))]
    · have hfr : factorPoly a M r r = -(M : ℝ) / r := factorPoly_root ha hM
      simp [iteratedDeriv_sub_const_pow r le_rfl, hfr]
    · intro i hi hip
      have hi_le : i ≤ P := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp [iteratedDeriv_sub_const_pow r hi_le, hip]
  · simp only [hlt.ne, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hi_lt : i < P := lt_of_le_of_lt hi_le hlt
    simp [iteratedDeriv_sub_const_pow r hi_lt.le, hi_lt.ne]

/-- Product identity `∏_{ℓ=1}^P (1 + 1 / (ℓ * M)) = (∏_{ℓ=1}^P (1 + ℓ * M)) / (P ! * M ^ P)`. -/
theorem normFactor_eq_prod_div_factorial_mul_pow {M : ℕ} (hM : 0 < M) (P : ℕ) :
    normFactor M P =
      (∏ ℓ ∈ Finset.Icc 1 P, (1 + (ℓ : ℝ) * M)) / ((P ! : ℝ) * (M : ℝ) ^ P) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  induction P with
  | zero => simp [normFactor_zero_right]
  | succ P ih =>
    have hP1_ne : ((P + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero P)
    rw [normFactor_succ, ih, Finset.prod_Icc_succ_top (Nat.succ_pos P), Nat.factorial_succ,
      pow_succ]
    push_cast
    field_simp
    simp only [mul_comm _ (M : ℝ)]
    ring

/-- For `1 ≤ k ≤ P`, the `k`-th derivative of `fixedPointFun a M P` at `a ^ (1 / M)` is `0`. -/
theorem iteratedDeriv_fixedPointFun_root_of_le {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    (P : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkP : k ≤ P) :
    iteratedDeriv k (fixedPointFun a M P) (a ^ ((1 : ℝ) / M)) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hmP : m < P := Nat.succ_le_iff.mp hkP
  rw [iteratedDeriv_succ', deriv_fixedPointFun, iteratedDeriv_const_mul_field,
    iteratedDeriv_baseFun_pow_root ha hM P hmP.le]
  simp [hmP.ne]

/-- At `a ^ (1 / M)`,
`F^{(P + 1)}(a ^ (1 / M)) = ((-1) ^ P / (a ^ P) ^ (1 / M)) * ∏_{ℓ=1}^P (1 + ℓ * M)`. -/
theorem iteratedDeriv_fixedPointFun_root_succ {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M) (P : ℕ) :
    iteratedDeriv (P + 1) (fixedPointFun a M P) (a ^ ((1 : ℝ) / M)) =
      ((-1 : ℝ) ^ P / (a ^ P) ^ ((1 : ℝ) / M)) * ∏ ℓ ∈ Finset.Icc 1 P, (1 + (ℓ : ℝ) * M) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hfact_ne : (P ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero P)
  have hr_pos : 0 < a ^ ((1 : ℝ) / M) := Real.rpow_pos_of_pos ha _
  have hr_ne : a ^ ((1 : ℝ) / M) ≠ 0 := hr_pos.ne'
  have hpow_rpow : (a ^ ((1 : ℝ) / M)) ^ P = (a ^ P) ^ ((1 : ℝ) / M) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, mul_comm, Real.rpow_mul ha.le,
      Real.rpow_natCast]
  rw [iteratedDeriv_succ', deriv_fixedPointFun, iteratedDeriv_const_mul_field,
    iteratedDeriv_baseFun_pow_root ha hM P le_rfl]
  simp only [↓reduceIte]
  rw [normFactor_eq_prod_div_factorial_mul_pow hM P]
  have hneg : (-(M : ℝ) / a ^ ((1 : ℝ) / M)) ^ P =
      (-1 : ℝ) ^ P * (M : ℝ) ^ P / (a ^ ((1 : ℝ) / M)) ^ P := by
    rw [neg_div, neg_eq_neg_one_mul, mul_pow, div_pow, ← mul_div_assoc]
  rw [hneg, hpow_rpow]
  simp only [mul_comm _ (M : ℝ)]
  field_simp

/-- Combined piecewise formula for all derivatives of order `1 ≤ k ≤ P + 1` of
`fixedPointFun a M P` at the fixed point `a ^ (1 / M)`. -/
theorem iteratedDeriv_fixedPointFun_root {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    (P : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ P + 1) :
    iteratedDeriv k (fixedPointFun a M P) (a ^ ((1 : ℝ) / M)) =
      if k ≤ P then 0
      else ((-1 : ℝ) ^ P / (a ^ P) ^ ((1 : ℝ) / M)) * ∏ ℓ ∈ Finset.Icc 1 P, (1 + (ℓ : ℝ) * M) := by
  by_cases hle : k ≤ P
  · simp only [hle, ↓reduceIte]
    exact iteratedDeriv_fixedPointFun_root_of_le ha hM P hk1 hle
  · simp only [hle, ↓reduceIte]
    have hkeq : k = P + 1 := by omega
    subst hkeq
    exact iteratedDeriv_fixedPointFun_root_succ ha hM P

/-- Counterexample on `a = 10 > 0`, `M = 3 ≥ 1`, `P = 1 ≥ 1` showing that
`iteratedDeriv (1 + 1) (fixedPointFun 10 3 1) (10 ^ (1 / 3))` differs from
`((-1) ^ 1 / (10 ^ 1) ^ (1 / 3)) * ∏ k ∈ Finset.Icc 1 1, (k * 3)`. -/
theorem iteratedDeriv_fixedPointFun_sec24_counterexample :
    iteratedDeriv (1 + 1) (fixedPointFun 10 3 1) ((10 : ℝ) ^ ((1 : ℝ) / 3)) ≠
      ((-1 : ℝ) ^ 1 / ((10 : ℝ) ^ 1) ^ ((1 : ℝ) / 3)) *
        ∏ k ∈ Finset.Icc (1 : ℕ) 1, ((k : ℝ) * 3) := by
  have hderiv :=
    iteratedDeriv_fixedPointFun_root_succ (a := 10) (by norm_num) (M := 3) (by decide) 1
  have hr_ne : (10 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  norm_num at hderiv ⊢
  rw [hderiv]
  intro heq
  field_simp at heq
  norm_num at heq

/-- For `a > 0`, `0 < M`, and `P : ℕ`, the `0`-th derivative at `a ^ (1 / M)` is nonzero
(refuting the `0 ≤ k ≤ P` index range in the German Section 2.4 ('Konvergenzordnung') display at
line 1152 of `fp_rootfinding_by_integral.tex`). -/
theorem iteratedDeriv_fixedPointFun_zero_ne_zero {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    (P : ℕ) :
    iteratedDeriv 0 (fixedPointFun a M P) (a ^ ((1 : ℝ) / M)) ≠ 0 := by
  rw [iteratedDeriv_zero, fixedPointFun_root ha hM P]
  exact (Real.rpow_pos_of_pos ha _).ne'

end Papers.arxiv_2601_22187
