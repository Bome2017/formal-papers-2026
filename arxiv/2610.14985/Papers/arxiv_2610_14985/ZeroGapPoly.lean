module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Snellman, "Hilbert functions over the
   exterior algebra and f-vectors in higher rank II: Generalizing Linusson's count to sumsets of
   f-vectors", arXiv:2610.14985, https://arxiv.org/abs/2610.14985. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14985.Basic
public import Papers.arxiv_2610_14985.CountingTheorems
public import Papers.arxiv_2610_14985.DualityInverse
public import Papers.arxiv_2610_14985.ExteriorModules
public import Papers.arxiv_2610_14985.TransferMatrix
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Gap Polynomiality, Exact Degrees, Leading Coefficients, and Digit Structure

This module formalizes the zero-gap ($\delta = 0$) results of Jan Snellman's paper
*"Hilbert functions over the exterior algebra and $f$-vectors in higher rank II: Generalizing
Linusson's count to sumsets of f-vectors"* (`arXiv:2610.14985`):

1. Unipotence of $T_n(0)$ and of the proper principal block $T'_n(0)|_{\{1,\dots,n\}}$,
   nilpotence of $N_n = T_n(0) - I$ and $N'_n = T'_n(0)|_{\{1,\dots,n\}} - I$, and the
   terminating binomial expansion in $r$ (`prop-delta0`, `eq:delta0-expansion`).
2. Superdiagonal entries of $N_n$ and $N'_n$, corner staircase products, exact degree and
   leading coefficient formulas for $|\mathrm{FF}(n; 0^r)|$ and
   $|\mathrm{FF}_{\mathrm{pr}}(n; 0^r)|$ as polynomials in $r$ (`thm-delta0-degrees`,
   `eq:delta0-superdiag`, `eq:delta0-corner`, `eq:delta0-leading`), and their constant term $1$
   at $r = 0$ (`tab-delta0-polys`).
3. Mixed-radix digit and remainder decomposition at $\delta = 0$, the explicit clamp formula for
   $\Phi_{0^r}$, the characterization of $\mathrm{FF}(n; 0^r)$, and the $n = 2, r = 1$
   non-sufficiency witness (`rem-delta0-structure`, `eq:delta0-digits`,
   `eq:delta0-characterisation`, `eq:delta0-clamp-digits`).

## Main declarations

- `transferMatQ`, `nilpMatQ`, `uVecQ`, `onesVecQ`, `transferProperBlockQ`, `nilpProperBlockQ`,
  `uProperBlockQ`, `onesBlockQ`: rational liftings of the transfer matrices and boundary vectors.
- `transferMat_zero_eq_zero_of_gt`, `transferMat_zero_diag`, `nilpMatQ_strictUpper`,
  `nilpMatQ_pow_eq_zero`, `transferProperBlock_zero_eq_zero_of_gt`,
  `transferProperBlock_zero_diag`, `nilpProperBlockQ_strictUpper`,
  `nilpProperBlockQ_pow_eq_zero`, `card_FFSet_zeroShift_eq_sum`,
  `card_FFProper_zeroShift_eq_sum`: unipotence, nilpotence, and binomial expansion (`prop-delta0`).
- `nilpMatQ_superdiag`, `nilpProperBlockQ_superdiag`, `uProperBlock_zero`,
  `uVecQ_nilpMatQ_pow_top`, `uProperBlockQ_nilpProperBlockQ_pow_top`, `descBinomPoly`,
  `descBinomPoly_eval_zero`, `delta0Poly`, `delta0ProperPoly`, `delta0Poly_eval`,
  `delta0Poly_natDegree`, `delta0Poly_leadingCoeff`, `delta0Poly_eval_zero`,
  `delta0Poly_coeff_zero`, `delta0ProperPoly_eval`, `delta0ProperPoly_natDegree`,
  `delta0ProperPoly_leadingCoeff`, `delta0ProperPoly_eval_zero`,
  `delta0ProperPoly_coeff_zero`: exact degrees, leading coefficients (`thm-delta0-degrees`),
  and constant terms (`tab-delta0-polys`).
- `zeroGapDigit`, `zeroGapRem`, `waterFillPhi_zeroShift_eq_digits`, `mem_FFSet_zeroShift_iff`,
  `zeroGap_monotone_not_sufficient`: mixed-radix digit characterization (`rem-delta0-structure`).

## Source correspondence

- Compiled TeX: `exterior-convex_article2_arxiv.tex`
  (`arXiv:2610.14985`).
-  (`eq:delta0-expansion`): `transferMat_zero_eq_zero_of_gt`,
  `transferMat_zero_diag`, `nilpMatQ_strictUpper`, `nilpMatQ_pow_eq_zero`,
  `card_FFSet_zeroShift_eq_sum`, `card_FFProper_zeroShift_eq_sum`.
-  (`eq:delta0-superdiag`, `eq:delta0-corner`, `eq:delta0-leading`):
  `nilpMatQ_superdiag`, `nilpProperBlockQ_superdiag`, `uVecQ_nilpMatQ_pow_top`,
  `uProperBlockQ_nilpProperBlockQ_pow_top`, `delta0Poly_eval`, `delta0Poly_natDegree`,
  `delta0Poly_leadingCoeff`, `delta0ProperPoly_eval`, `delta0ProperPoly_natDegree`,
  `delta0ProperPoly_leadingCoeff`.
- : `descBinomPoly_eval_zero`, `delta0Poly_eval_zero`,
  `delta0Poly_coeff_zero`, `delta0ProperPoly_eval_zero`, `delta0ProperPoly_coeff_zero`.
-  (`eq:delta0-digits`, `eq:delta0-characterisation`,
  `eq:delta0-clamp-digits`): `zeroGapDigit`, `zeroGapRem`, `waterFillPhi_zeroShift_eq_digits`,
  `mem_FFSet_zeroShift_iff`, `zeroGap_monotone_not_sufficient`.
-/

namespace Papers.arxiv_2610_14985

open Matrix

public section

/-! ### Section 1: Unipotence, Nilpotence, and Binomial Expansion (`prop-delta0`) -/

/-- Rational lifting of the improper transfer matrix $T_n(\delta)$. -/
noncomputable def transferMatQ (n δ : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℚ :=
  (transferMat n δ).map (Nat.cast : ℕ → ℚ)

@[simp]
lemma transferMatQ_apply (n δ : ℕ) (i j : Fin (n + 2)) :
    transferMatQ n δ i j = (transferMat n δ i j : ℚ) := by rfl

/-- The nilpotent part $N_n = T_n(0) - I$ over $\mathbb{Q}$ (`prop-delta0`). -/
noncomputable def nilpMatQ (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℚ :=
  transferMatQ n 0 - 1

lemma nilpMatQ_def (n : ℕ) : nilpMatQ n = transferMatQ n 0 - 1 := by rfl

@[simp]
lemma nilpMatQ_apply (n : ℕ) (i j : Fin (n + 2)) :
    nilpMatQ n i j = (transferMat n 0 i j : ℚ) - (if i = j then 1 else 0) := by
  simp [nilpMatQ, Matrix.one_apply]

/-- Rational lifting of the initial row vector $\boldsymbol{u}_n$. -/
noncomputable def uVecQ (n : ℕ) : Fin (n + 2) → ℚ := fun i ↦ (uVec n i : ℚ)

@[simp]
lemma uVecQ_apply (n : ℕ) (i : Fin (n + 2)) : uVecQ n i = (uVec n i : ℚ) := by rfl

/-- Rational all-ones vector $\boldsymbol{1}_n$ on `Fin (n + 2)`. -/
def onesVecQ (n : ℕ) : Fin (n + 2) → ℚ := fun _ ↦ (1 : ℚ)

@[simp]
lemma onesVecQ_apply (n : ℕ) (i : Fin (n + 2)) : onesVecQ n i = 1 := by rfl

/-- Rational lifting of the proper principal block $T'_n(\delta)|_{\{1, \dots, n\}}$. -/
noncomputable def transferProperBlockQ (n δ : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  (transferProperBlock n δ).map (Nat.cast : ℕ → ℚ)

@[simp]
lemma transferProperBlockQ_apply (n δ : ℕ) (k k' : Fin n) :
    transferProperBlockQ n δ k k' = (transferProperBlock n δ k k' : ℚ) := by rfl

/-- The nilpotent part $N'_n = T'_n(0)|_{\{1, \dots, n\}} - I$ over $\mathbb{Q}$. -/
noncomputable def nilpProperBlockQ (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  transferProperBlockQ n 0 - 1

lemma nilpProperBlockQ_def (n : ℕ) : nilpProperBlockQ n = transferProperBlockQ n 0 - 1 := by rfl

@[simp]
lemma nilpProperBlockQ_apply (n : ℕ) (k k' : Fin n) :
    nilpProperBlockQ n k k' = (transferProperBlock n 0 k k' : ℚ) - (if k = k' then 1 else 0) := by
  simp [nilpProperBlockQ, Matrix.one_apply]

/-- Rational lifting of the proper principal-block initial vector $\boldsymbol{u}'_n$. -/
noncomputable def uProperBlockQ (n : ℕ) : Fin n → ℚ := fun k ↦ (uProperBlock n k : ℚ)

@[simp]
lemma uProperBlockQ_apply (n : ℕ) (k : Fin n) : uProperBlockQ n k = (uProperBlock n k : ℚ) := by rfl

/-- Rational all-ones vector on the proper principal block `Fin n`. -/
def onesBlockQ (n : ℕ) : Fin n → ℚ := fun _ ↦ (1 : ℚ)

@[simp]
lemma onesBlockQ_apply (n : ℕ) (k : Fin n) : onesBlockQ n k = 1 := by rfl

private lemma strictUpper_pow_eq_zero_of_lt {m : ℕ} {N : Matrix (Fin m) (Fin m) ℚ}
    (hN : ∀ i j : Fin m, j.val ≤ i.val → N i j = 0) :
    ∀ k : ℕ, ∀ i j : Fin m, j.val < i.val + k → (N ^ k) i j = 0
  | 0, i, j, hij => by
    rw [pow_zero, Matrix.one_apply, ite_eq_right_iff]
    intro h; subst h; omega
  | k + 1, i, j, hij => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hl : l.val < i.val + k
    · rw [strictUpper_pow_eq_zero_of_lt hN k i l hl, zero_mul]
    · rw [hN l j (by omega), mul_zero]

private lemma strictUpper_pow_eq_zero {m : ℕ} {N : Matrix (Fin m) (Fin m) ℚ}
    (hN : ∀ i j : Fin m, j.val ≤ i.val → N i j = 0) : N ^ m = 0 := by
  ext i j
  exact strictUpper_pow_eq_zero_of_lt hN m i j (by omega)

private lemma strictUpper_pow_step_eq_prod {m : ℕ} {N : Matrix (Fin m) (Fin m) ℚ}
    (hN : ∀ i j : Fin m, j.val ≤ i.val → N i j = 0) :
    ∀ k : ℕ, ∀ i j : Fin m, (hij : j.val = i.val + k) →
      (N ^ k) i j =
        ∏ t : Fin k, N ⟨i.val + t.val, by omega⟩ ⟨i.val + t.val + 1, by omega⟩
  | 0, i, j, hij => by
    have hEq : i = j := Fin.ext (by omega)
    subst hEq; simp [pow_zero]
  | k + 1, i, j, hij => by
    rw [pow_succ, Matrix.mul_apply]
    let l₀ : Fin m := ⟨i.val + k, by omega⟩
    rw [Finset.sum_eq_single l₀]
    · rw [strictUpper_pow_step_eq_prod hN k i l₀ rfl, Fin.prod_univ_castSucc]
      have hj : j = ⟨i.val + k + 1, by omega⟩ := Fin.ext hij
      exact congrArg _ (congrArg (N l₀) hj)
    · intro l _ hl
      have hne : l.val ≠ i.val + k := fun h ↦ hl (Fin.ext h)
      by_cases hlt : l.val < i.val + k
      · rw [strictUpper_pow_eq_zero_of_lt hN k i l hlt, zero_mul]
      · rw [hN l j (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma strictUpper_pow_pred_apply {m : ℕ} (hm : 1 ≤ m) {N : Matrix (Fin m) (Fin m) ℚ}
    (hN : ∀ i j : Fin m, j.val ≤ i.val → N i j = 0) (i j : Fin m) :
    (N ^ (m - 1)) i j =
      if i.val = 0 ∧ j.val = m - 1 then
        ∏ t : Fin (m - 1), N ⟨t.val, by omega⟩ ⟨t.val + 1, by omega⟩
      else 0 := by
  split_ifs with h
  · rw [strictUpper_pow_step_eq_prod hN (m - 1) i j (by omega)]
    exact Finset.prod_congr rfl fun t _ ↦ by simp [h.1]
  · exact strictUpper_pow_eq_zero_of_lt hN (m - 1) i j (by omega)

/-- Lower-triangular vanishing of $T_n(0)$ (`prop-delta0`):
$T_n(0)[\tau][\tau'] = 0$ for $\tau' < \tau$. -/
theorem transferMat_zero_eq_zero_of_gt {n : ℕ} {i i' : Fin (n + 2)} (h : i'.val < i.val) :
    transferMat n 0 i i' = 0 := by
  by_contra hne
  have hle := (transferMat_pos_iff n 0 i i').mp (Nat.pos_of_ne_zero hne)
  simp only [rowTau_apply, Nat.cast_zero, sub_zero] at hle
  omega

/-- Unit diagonal of $T_n(0)$ (`prop-delta0`): $T_n(0)[\tau][\tau] = 1$. -/
theorem transferMat_zero_diag (n : ℕ) (i : Fin (n + 2)) :
    transferMat n 0 i i = 1 := by
  rw [transferMat_apply, Finset.sum_eq_single i]
  · have hlt : rowTau i - ((0 : ℕ) : ℤ) < (i.val : ℤ) := by rw [rowTau_sub_lt_iff]; omega
    simp only [hlt, ↓reduceIte, jointDistMat_def]
    exact jointDistMatGen_diag_eq_one le_rfl i
  · intro j _ hj
    split_ifs with hlt
    · rw [rowTau_sub_lt_iff] at hlt
      have hgt : i.val < j.val := lt_of_le_of_ne (by omega) (fun h ↦ hj (Fin.ext h.symm))
      rw [jointDistMat_def]; exact jointDistMatGen_eq_zero_of_lt hgt
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- $N_n = T_n(0) - I$ is strictly upper triangular (`prop-delta0`). -/
theorem nilpMatQ_strictUpper {n : ℕ} {i i' : Fin (n + 2)} (h : i'.val ≤ i.val) :
    nilpMatQ n i i' = 0 := by
  rw [nilpMatQ_apply]
  rcases eq_or_lt_of_le h with heq | hlt
  · have hii : i = i' := Fin.ext heq.symm
    subst hii; rw [transferMat_zero_diag]; simp
  · have hne : i ≠ i' := fun heq ↦ by omega
    rw [transferMat_zero_eq_zero_of_gt hlt]; simp [hne]

/-- **Proposition `prop-delta0`** (nilpotence): $(T_n(0) - I)^{n + 2} = 0$. -/
theorem nilpMatQ_pow_eq_zero (n : ℕ) : nilpMatQ n ^ (n + 2) = 0 :=
  strictUpper_pow_eq_zero (N := nilpMatQ n) fun _ _ h ↦ nilpMatQ_strictUpper h

/-- Lower-triangular vanishing of the proper principal block at $\delta = 0$. -/
theorem transferProperBlock_zero_eq_zero_of_gt {n : ℕ} {k k' : Fin n} (h : k'.val < k.val) :
    transferProperBlock n 0 k k' = 0 := by
  by_contra hne
  have hle := (transferProperBlock_pos_iff n 0 k k').mp (Nat.pos_of_ne_zero hne)
  simp only [Nat.cast_zero, sub_zero] at hle
  omega

/-- Unit diagonal of the proper principal block at $\delta = 0$. -/
theorem transferProperBlock_zero_diag (n : ℕ) (k : Fin n) :
    transferProperBlock n 0 k k = 1 := by
  rw [transferProperBlock_apply, transferProperMat_apply, Finset.sum_eq_single (properIdx k)]
  · have hlt : rowTau (properIdx k) - ((0 : ℕ) : ℤ) < ((properIdx k).val : ℤ) := by
      rw [rowTau_sub_lt_iff]; omega
    simp only [hlt, ↓reduceIte, jointDistProperMat_apply, jointDistMat_def]
    simp only [properIdx_val, Nat.le_add_left, ↓reduceIte]
    exact jointDistMatGen_diag_eq_one le_rfl (properIdx k)
  · intro j _ hj
    split_ifs with hlt
    · rw [rowTau_sub_lt_iff] at hlt
      rw [jointDistProperMat_apply]
      split_ifs with h2
      · have hgt : (properIdx k).val < j.val :=
          lt_of_le_of_ne (by omega) (fun h ↦ hj (Fin.ext h.symm))
        rw [jointDistMat_def]; exact jointDistMatGen_eq_zero_of_lt hgt
      · rfl
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- $N'_n = T'_n(0)|_{\{1, \dots, n\}} - I$ is strictly upper triangular. -/
theorem nilpProperBlockQ_strictUpper {n : ℕ} {k k' : Fin n} (h : k'.val ≤ k.val) :
    nilpProperBlockQ n k k' = 0 := by
  rw [nilpProperBlockQ_apply]
  rcases eq_or_lt_of_le h with heq | hlt
  · have hkk : k = k' := Fin.ext heq.symm
    subst hkk; rw [transferProperBlock_zero_diag]; simp
  · have hne : k ≠ k' := fun heq ↦ by omega
    rw [transferProperBlock_zero_eq_zero_of_gt hlt]; simp [hne]

/-- Nilpotence of the proper principal block: $(T'_n(0)|_{\{1, \dots, n\}} - I)^n = 0$. -/
theorem nilpProperBlockQ_pow_eq_zero (n : ℕ) : nilpProperBlockQ n ^ n = 0 :=
  strictUpper_pow_eq_zero (N := nilpProperBlockQ n) fun _ _ h ↦ nilpProperBlockQ_strictUpper h

private lemma natMat_map_pow {m : ℕ} (M : Matrix (Fin m) (Fin m) ℕ) (k : ℕ) :
    (M ^ k).map (Nat.cast : ℕ → ℚ) = (M.map (Nat.cast : ℕ → ℚ)) ^ k := by
  simpa [RingHom.mapMatrix_apply] using
    map_pow ((Nat.castRingHom ℚ).mapMatrix (m := Fin m)) M k

private lemma nilp_binomial_pow {m : ℕ} {N : Matrix (Fin m) (Fin m) ℚ} (hpow : N ^ m = 0)
    {r : ℕ} (hr : 1 ≤ r) :
    (1 + N) ^ (r - 1) = ∑ k ∈ Finset.range m, (((r - 1).choose k : ℕ) : ℚ) • N ^ k := by
  have hcomm : Commute N (1 : Matrix (Fin m) (Fin m) ℚ) := Commute.one_right N
  rw [add_comm, hcomm.add_pow, show r - 1 + 1 = r by omega]
  have hleft :
      ∑ k ∈ Finset.range r, N ^ k * 1 ^ (r - 1 - k) * ((r - 1).choose k : Matrix (Fin m) (Fin m) ℚ)
        = ∑ k ∈ Finset.range r, (((r - 1).choose k : ℕ) : ℚ) • N ^ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ]
  rw [hleft, Finset.sum_subset (Finset.range_mono (le_max_left r m)),
    ← Finset.sum_subset (Finset.range_mono (le_max_right r m))]
  · intro k _ hk
    simp only [Finset.mem_range, not_lt] at hk
    have hNk : N ^ k = 0 := by rw [← Nat.add_sub_of_le hk, pow_add, hpow, zero_mul]
    rw [hNk, smul_zero]
  · intro k _ hk
    simp only [Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]

private lemma vecMul_sum_smul_dot_ones {m : ℕ} (u : Fin m → ℚ) (c : ℕ → ℚ)
    (A : ℕ → Matrix (Fin m) (Fin m) ℚ) (s : Finset ℕ) :
    (u ᵥ* ∑ k ∈ s, c k • A k) ⬝ᵥ (fun _ ↦ (1 : ℚ)) =
      ∑ k ∈ s, c k * ((u ᵥ* A k) ⬝ᵥ (fun _ ↦ (1 : ℚ))) := by
  simp only [dotProduct, vecMul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_one]
  calc
    ∑ j : Fin m, ∑ i : Fin m, u i * ∑ k ∈ s, c k * A k i j
      = ∑ j : Fin m, ∑ k ∈ s, ∑ i : Fin m, u i * (c k * A k i j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ k ∈ s, c k * ∑ j : Fin m, ∑ i : Fin m, u i * A k i j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Proposition `prop-delta0`** (`eq:delta0-expansion`): terminating binomial expansion for
$|\mathrm{FF}(n; 0^r)|$ ($r \ge 1$). -/
theorem card_FFSet_zeroShift_eq_sum (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ((FFSet n (zeroShift r)).card : ℚ) =
      ∑ k ∈ Finset.range (n + 2),
        (((r - 1).choose k : ℕ) : ℚ) * ((uVecQ n ᵥ* nilpMatQ n ^ k) ⬝ᵥ onesVecQ n) := by
  rw [card_FFSet_eq_transferProd n hr (zeroShift_monotone r), zeroShift_eq_constShift,
    transferProd_constShift, dotProduct_onesVec]
  have hcast :
      ((∑ j : Fin (n + 2), (uVec n ᵥ* transferMat n 0 ^ (r - 1)) j : ℕ) : ℚ) =
        (uVecQ n ᵥ* transferMatQ n 0 ^ (r - 1)) ⬝ᵥ onesVecQ n := by
    rw [transferMatQ, ← natMat_map_pow]
    simp only [dotProduct, vecMul, onesVecQ_apply, uVecQ_apply, Matrix.map_apply, mul_one,
      Nat.cast_sum, Nat.cast_mul]
  rw [hcast, show transferMatQ n 0 = 1 + nilpMatQ n by rw [nilpMatQ_def]; abel,
    nilp_binomial_pow (nilpMatQ_pow_eq_zero n) hr]
  exact vecMul_sum_smul_dot_ones (uVecQ n) (fun k ↦ (((r - 1).choose k : ℕ) : ℚ))
    (fun k ↦ nilpMatQ n ^ k) (Finset.range (n + 2))

/-- Terminating binomial expansion for the proper zero-gap count
$|\mathrm{FF}_{\mathrm{pr}}(n; 0^r)|$ ($n \ge 1$, $r \ge 1$). -/
theorem card_FFProper_zeroShift_eq_sum {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ((FFProper n (zeroShift r)).card : ℚ) =
      ∑ k ∈ Finset.range n,
        (((r - 1).choose k : ℕ) : ℚ) *
          ((uProperBlockQ n ᵥ* nilpProperBlockQ n ^ k) ⬝ᵥ onesBlockQ n) := by
  have hcard := (card_FFProper_eq_transferProperProd hn hr (zeroShift_monotone r)).1.trans
    (card_FFProper_eq_transferProperProd hn hr (zeroShift_monotone r)).2
  rw [hcard, zeroShift_eq_constShift, transferProperProd_constShift,
    uProperVec_def, transferProperMat_def, uProperVecGen_vecMul_pow_dot_ones, dotProduct_onesBlock]
  have hcast :
      ((∑ j : Fin n, (uProperBlockGen n n ᵥ* transferProperBlockGen n n 0 ^ (r - 1)) j : ℕ) : ℚ) =
        (uProperBlockQ n ᵥ* transferProperBlockQ n 0 ^ (r - 1)) ⬝ᵥ onesBlockQ n := by
    rw [transferProperBlockQ, transferProperBlock_def, ← natMat_map_pow]
    simp only [dotProduct, vecMul, onesBlockQ_apply, uProperBlockQ_apply, uProperBlock_apply,
      uProperVec_def, uProperBlockGen_apply, Matrix.map_apply, mul_one, Nat.cast_sum,
      Nat.cast_mul]
  rw [hcast, show transferProperBlockQ n 0 = 1 + nilpProperBlockQ n by
      rw [nilpProperBlockQ_def]; abel,
    nilp_binomial_pow (nilpProperBlockQ_pow_eq_zero n) hr]
  exact vecMul_sum_smul_dot_ones (uProperBlockQ n) (fun k ↦ (((r - 1).choose k : ℕ) : ℚ))
    (fun k ↦ nilpProperBlockQ n ^ k) (Finset.range n)

/-! ### Section 2: Superdiagonal, Corner Product, and Exact Degrees (`thm-delta0-degrees`) -/

/-- Superdiagonal of $N_n = T_n(0) - I$ (`eq:delta0-superdiag`):
$N_n[t, t + 1] = \binom{n}{t}$ for $0 \le t \le n$. -/
theorem nilpMatQ_superdiag (n : ℕ) (t : Fin (n + 1)) :
    nilpMatQ n ⟨t.val, by omega⟩ ⟨t.val + 1, by omega⟩ = (n.choose t.val : ℚ) := by
  let i : Fin (n + 2) := ⟨t.val, by omega⟩
  let i' : Fin (n + 2) := ⟨t.val + 1, by omega⟩
  have hne : i ≠ i' := fun h ↦ by have := congrArg Fin.val h; dsimp [i, i'] at this; omega
  change nilpMatQ n i i' = (n.choose t.val : ℚ)
  rw [nilpMatQ_apply]
  simp only [hne, ↓reduceIte, sub_zero, transferMat_apply]
  have hsum :
      (∑ j : Fin (n + 2), if rowTau i - ((0 : ℕ) : ℤ) < (j.val : ℤ) then jointDistMat n i' j else 0)
        = jointDistMat n i' i + jointDistMat n i' i' := by
    rw [← Finset.sum_subset (s₁ := {i, i'}) (Finset.subset_univ _)]
    · have h1 : rowTau i - ((0 : ℕ) : ℤ) < (i.val : ℤ) := by rw [rowTau_sub_lt_iff]; omega
      have h2 : rowTau i - ((0 : ℕ) : ℤ) < (i'.val : ℤ) := by
        rw [rowTau_sub_lt_iff]; dsimp [i, i']; omega
      rw [Finset.sum_pair hne]; simp only [h1, h2, ↓reduceIte]
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      split_ifs with hlt
      · rw [rowTau_sub_lt_iff] at hlt
        have hgt : i'.val < j.val := by
          have h1 : j.val ≠ i.val := fun h ↦ hj.1 (Fin.ext h)
          have h2 : j.val ≠ i'.val := fun h ↦ hj.2 (Fin.ext h)
          dsimp [i, i'] at hlt h1 h2 ⊢; omega
        rw [jointDistMat_def]; exact jointDistMatGen_eq_zero_of_lt hgt
      · rfl
  rw [hsum, jointDistMat_def, jointDistMatGen_subdiag le_rfl (show i'.val = i.val + 1 from rfl),
    jointDistMatGen_diag_eq_one le_rfl i']
  exact_mod_cast Nat.sub_add_cancel (Nat.choose_pos (by omega : t.val ≤ n))

/-- Superdiagonal of the proper nilpotent block $N'_n$:
$N'_n[t, t + 1] = \binom{n}{t + 2}$ for $0 \le t < n - 1$. -/
theorem nilpProperBlockQ_superdiag {n : ℕ} (t : Fin (n - 1)) :
    nilpProperBlockQ n ⟨t.val, by omega⟩ ⟨t.val + 1, by omega⟩ =
      (n.choose (t.val + 2) : ℚ) := by
  let k : Fin n := ⟨t.val, by omega⟩
  let k' : Fin n := ⟨t.val + 1, by omega⟩
  have hne : k ≠ k' := fun h ↦ by have := congrArg Fin.val h; dsimp [k, k'] at this; omega
  change nilpProperBlockQ n k k' = (n.choose (t.val + 2) : ℚ)
  rw [nilpProperBlockQ_apply]
  simp only [hne, ↓reduceIte, sub_zero, transferProperBlock_apply, transferProperMat_apply]
  have heq :
      (∑ j : Fin (n + 2),
          if rowTau (properIdx k) - ((0 : ℕ) : ℤ) < (j.val : ℤ) then
            jointDistProperMat n (properIdx k') j
          else 0) =
        transferMat n 0 (properIdx k) (properIdx k') := by
    rw [transferMat_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hlt
    · rw [rowTau_sub_lt_iff] at hlt
      have h2 : 2 ≤ j.val := by simp only [properIdx_val] at hlt; omega
      simp only [jointDistProperMat_apply, h2, ↓reduceIte]
    · rfl
  rw [heq]
  have hpk : properIdx k = (⟨t.val + 2, by omega⟩ : Fin (n + 2)) := Fin.ext (by simp [k])
  have hpk' : properIdx k' = (⟨t.val + 2 + 1, by omega⟩ : Fin (n + 2)) := Fin.ext (by simp [k'])
  rw [hpk, hpk']
  have hsup := nilpMatQ_superdiag n ⟨t.val + 2, by omega⟩
  have hne' : (⟨t.val + 2, by omega⟩ : Fin (n + 2)) ≠ ⟨t.val + 2 + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  rw [nilpMatQ_apply] at hsup
  simpa only [hne', ↓reduceIte, sub_zero] using hsup

/-- First entry of the proper principal-block initial vector: $u'_n[1] = A_n[1][2] = 1$
for all $n \ge 1$ (`thm-delta0-degrees`). -/
theorem uProperBlock_zero {n : ℕ} (hn : 1 ≤ n) : uProperBlock n ⟨0, hn⟩ = 1 := by
  rw [uProperBlock_apply, uProperVec_apply, Finset.sum_eq_single (properIdx ⟨0, hn⟩)]
  · simp only [jointDistProperMat_apply, properIdx_val, Nat.le_add_left, ↓reduceIte,
      jointDistMat_def]
    exact jointDistMatGen_diag_eq_one le_rfl (properIdx ⟨0, hn⟩)
  · intro j _ hj
    rw [jointDistProperMat_apply]
    split_ifs with h2
    · have hgt : (properIdx ⟨0, hn⟩).val < j.val := by
        have hne : j.val ≠ (properIdx ⟨0, hn⟩).val := fun h ↦ hj (Fin.ext h)
        simp only [properIdx_val, zero_add] at hne ⊢; omega
      rw [jointDistMat_def]; exact jointDistMatGen_eq_zero_of_lt hgt
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Top binomial coefficient $c_{n + 1} = \boldsymbol{u}_n N_n^{n + 1} \boldsymbol{1}_n =
\prod_{j = 0}^n \binom{n}{j}$ (`eq:delta0-corner`). -/
theorem uVecQ_nilpMatQ_pow_top (n : ℕ) :
    (uVecQ n ᵥ* nilpMatQ n ^ (n + 1)) ⬝ᵥ onesVecQ n =
      ∏ j ∈ Finset.range (n + 1), (n.choose j : ℚ) := by
  have hpow : ∀ i j : Fin (n + 2),
      (nilpMatQ n ^ (n + 1)) i j =
        if i.val = 0 ∧ j.val = n + 1 then
          ∏ t : Fin (n + 1), nilpMatQ n ⟨t.val, by omega⟩ ⟨t.val + 1, by omega⟩
        else 0 := fun i j ↦
    strictUpper_pow_pred_apply (m := n + 2) (N := nilpMatQ n) (by omega)
      (fun _ _ h ↦ nilpMatQ_strictUpper h) i j
  simp only [dotProduct, vecMul, onesVecQ_apply, mul_one]
  rw [Finset.sum_eq_single (Fin.last (n + 1))]
  · rw [Finset.sum_eq_single (0 : Fin (n + 2))]
    · rw [uVecQ_apply, uVec_zero, Nat.cast_one, one_mul, hpow]
      simp only [Fin.val_zero, Fin.val_last, and_self, ↓reduceIte]
      rw [← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun t _ ↦ nilpMatQ_superdiag n t
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      rw [hpow]; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : j.val ≠ n + 1 := fun h ↦ hj (Fin.ext (by simpa [Fin.val_last] using h))
    rw [hpow]; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Top proper binomial coefficient
$c'_{n - 1} = \boldsymbol{u}'_n (N'_n)^{n - 1} \boldsymbol{1}_n = \prod_{j = 2}^n \binom{n}{j}$
for $n \ge 1$ (`thm-delta0-degrees`). -/
theorem uProperBlockQ_nilpProperBlockQ_pow_top {n : ℕ} (hn : 1 ≤ n) :
    (uProperBlockQ n ᵥ* nilpProperBlockQ n ^ (n - 1)) ⬝ᵥ onesBlockQ n =
      ∏ j ∈ Finset.Icc 2 n, (n.choose j : ℚ) := by
  have hpow : ∀ i j : Fin n,
      (nilpProperBlockQ n ^ (n - 1)) i j =
        if i.val = 0 ∧ j.val = n - 1 then
          ∏ t : Fin (n - 1), nilpProperBlockQ n ⟨t.val, by omega⟩ ⟨t.val + 1, by omega⟩
        else 0 := fun i j ↦
    strictUpper_pow_pred_apply (m := n) (N := nilpProperBlockQ n) hn
      (fun _ _ h ↦ nilpProperBlockQ_strictUpper h) i j
  simp only [dotProduct, vecMul, onesBlockQ_apply, mul_one]
  let i₀ : Fin n := ⟨0, hn⟩
  let j₀ : Fin n := ⟨n - 1, by omega⟩
  rw [Finset.sum_eq_single j₀]
  · rw [Finset.sum_eq_single i₀]
    · rw [uProperBlockQ_apply, uProperBlock_zero hn, Nat.cast_one, one_mul, hpow]
      simp only [i₀, j₀, and_self, ↓reduceIte]
      refine Finset.prod_bij (fun (t : Fin (n - 1)) _ ↦ t.val + 2) ?_ ?_ ?_ ?_
      · intro t _; rw [Finset.mem_Icc]; omega
      · intro t₁ _ t₂ _ h; exact Fin.ext (by omega)
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact ⟨⟨j - 2, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro t _; exact nilpProperBlockQ_superdiag t
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      rw [hpow]; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : j.val ≠ n - 1 := fun h ↦ hj (Fin.ext h)
    rw [hpow]; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The binomial basis polynomial
$\binom{X - 1}{k} = \frac{1}{k!} \prod_{j = 0}^{k - 1} (X - j - 1)$ in $\mathbb{Q}[X]$. -/
noncomputable def descBinomPoly (k : ℕ) : Polynomial ℚ :=
  Polynomial.C (((k.factorial : ℕ) : ℚ)⁻¹) *
    ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C ((j + 1 : ℕ) : ℚ))

lemma descBinomPoly_def (k : ℕ) :
    descBinomPoly k =
      Polynomial.C (((k.factorial : ℕ) : ℚ)⁻¹) *
        ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C ((j + 1 : ℕ) : ℚ)) := by rfl

private lemma descBinomPoly_prod_monic (k : ℕ) :
    (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C ((j + 1 : ℕ) : ℚ))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

private lemma descBinomPoly_prod_natDegree (k : ℕ) :
    (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C ((j + 1 : ℕ) : ℚ))).natDegree = k := by
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
    mul_one]

/-- Degree of `descBinomPoly k`: $\deg \binom{X - 1}{k} = k$. -/
theorem descBinomPoly_natDegree (k : ℕ) : (descBinomPoly k).natDegree = k := by
  have hne : (((k.factorial : ℕ) : ℚ)⁻¹) ≠ 0 := by positivity
  rw [descBinomPoly_def, Polynomial.natDegree_C_mul hne, descBinomPoly_prod_natDegree]

/-- Leading coefficient of `descBinomPoly k`: $\mathrm{lc}\binom{X - 1}{k} = (k!)^{-1}$. -/
theorem descBinomPoly_leadingCoeff (k : ℕ) :
    (descBinomPoly k).leadingCoeff = ((k.factorial : ℕ) : ℚ)⁻¹ := by
  rw [descBinomPoly_def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    (descBinomPoly_prod_monic k).leadingCoeff, mul_one]

private lemma prod_sub_eq_descFactorial_cast (m k : ℕ) :
    ∏ j ∈ Finset.range k, ((m : ℚ) - (j : ℚ)) = ((m.descFactorial k : ℕ) : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, Nat.cast_mul]
    by_cases hkm : k ≤ m
    · rw [Nat.cast_sub hkm, mul_comm]
    · have h0 : m.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [h0]

/-- Evaluation of `descBinomPoly k` at integer $r \ge 1$: equals $\binom{r - 1}{k}$. -/
theorem descBinomPoly_eval (k : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (descBinomPoly k).eval (r : ℚ) = (((r - 1).choose k : ℕ) : ℚ) := by
  rw [descBinomPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  set m : ℕ := r - 1
  have hrm : (r : ℚ) = (m : ℚ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hr).symm
  have hprod :
      ∏ j ∈ Finset.range k, ((r : ℚ) - ((j + 1 : ℕ) : ℚ)) =
        ∏ j ∈ Finset.range k, ((m : ℚ) - (j : ℚ)) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [hrm]; push_cast; ring
  rw [hprod, prod_sub_eq_descFactorial_cast, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]
  have hfac : ((k.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp [hfac]

/-- Evaluation of `descBinomPoly k` at $r = 0$: $\binom{-1}{k} = (-1)^k$
(`tab-delta0-polys`). -/
theorem descBinomPoly_eval_zero (k : ℕ) : (descBinomPoly k).eval 0 = (-1 : ℚ) ^ k := by
  rw [descBinomPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
  have hprod :
      ∏ j ∈ Finset.range k, (-((j + 1 : ℕ) : ℚ)) = (-1 : ℚ) ^ k * ((k.factorial : ℕ) : ℚ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      push_cast
      ring
  rw [hprod]
  have hfac : ((k.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp [hfac]

/-- The zero-gap counting polynomial $P_n(r) = \sum_{k = 0}^{n + 1} c_k \binom{r - 1}{k}$
evaluating to $|\mathrm{FF}(n; 0^r)|$ (`prop-delta0`, `thm-delta0-degrees`). -/
noncomputable def delta0Poly (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 2),
    Polynomial.C ((uVecQ n ᵥ* nilpMatQ n ^ k) ⬝ᵥ onesVecQ n) * descBinomPoly k

lemma delta0Poly_def (n : ℕ) :
    delta0Poly n =
      ∑ k ∈ Finset.range (n + 2),
        Polynomial.C ((uVecQ n ᵥ* nilpMatQ n ^ k) ⬝ᵥ onesVecQ n) * descBinomPoly k := by rfl

/-- The proper zero-gap counting polynomial
$P'_n(r) = \sum_{k = 0}^{n - 1} c'_k \binom{r - 1}{k}$ evaluating to
$|\mathrm{FF}_{\mathrm{pr}}(n; 0^r)|$ (`thm-delta0-degrees`). -/
noncomputable def delta0ProperPoly (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range n,
    Polynomial.C ((uProperBlockQ n ᵥ* nilpProperBlockQ n ^ k) ⬝ᵥ onesBlockQ n) * descBinomPoly k

lemma delta0ProperPoly_def (n : ℕ) :
    delta0ProperPoly n =
      ∑ k ∈ Finset.range n,
        Polynomial.C ((uProperBlockQ n ᵥ* nilpProperBlockQ n ^ k) ⬝ᵥ onesBlockQ n) *
          descBinomPoly k := by rfl

private lemma sum_descBinomPoly_natDegree_leadingCoeff {d : ℕ} (c : ℕ → ℚ) (hcd : c d ≠ 0) :
    (∑ k ∈ Finset.range (d + 1), Polynomial.C (c k) * descBinomPoly k).natDegree = d ∧
    (∑ k ∈ Finset.range (d + 1), Polynomial.C (c k) * descBinomPoly k).leadingCoeff =
      c d / ((d.factorial : ℕ) : ℚ) := by
  rw [Finset.sum_range_succ]
  set p := ∑ k ∈ Finset.range d, Polynomial.C (c k) * descBinomPoly k
  set q := Polynomial.C (c d) * descBinomPoly d
  have hq_ne : q ≠ 0 := by
    refine mul_ne_zero (Polynomial.C_ne_zero.mpr hcd) fun h0 ↦ ?_
    have hl := descBinomPoly_leadingCoeff d
    rw [h0, Polynomial.leadingCoeff_zero] at hl
    exact absurd hl.symm (by positivity)
  have hq_deg : q.degree = (d : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hq_ne, Polynomial.natDegree_C_mul hcd,
      descBinomPoly_natDegree]
  have hp_lt : p.degree < q.degree := by
    rw [hq_deg]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun k hk ↦ by
      rw [Finset.mem_range] at hk
      refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      have h2 : (descBinomPoly k).degree ≤ (k : WithBot ℕ) :=
        Polynomial.degree_le_natDegree.trans_eq (congrArg _ (descBinomPoly_natDegree k))
      calc
        (Polynomial.C (c k)).degree + (descBinomPoly k).degree
          ≤ 0 + (k : WithBot ℕ) := add_le_add Polynomial.degree_C_le h2
        _ = (k : WithBot ℕ) := zero_add _
        _ < (d : WithBot ℕ) := WithBot.coe_lt_coe.mpr hk
  refine ⟨Polynomial.natDegree_eq_of_degree_eq_some
      (by rw [Polynomial.degree_add_eq_right_of_degree_lt hp_lt, hq_deg]), ?_⟩
  rw [Polynomial.leadingCoeff_add_of_degree_lt hp_lt, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, descBinomPoly_leadingCoeff, div_eq_mul_inv]

/-- Evaluation of `delta0Poly n` at $r \ge 1$ equals $|\mathrm{FF}(n; 0^r)|$
(`prop-delta0`, `thm-delta0-degrees`). -/
theorem delta0Poly_eval (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (delta0Poly n).eval (r : ℚ) = ((FFSet n (zeroShift r)).card : ℚ) := by
  rw [delta0Poly_def, card_FFSet_zeroShift_eq_sum n hr]
  change Polynomial.evalRingHom (r : ℚ) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, descBinomPoly_eval k hr,
    mul_comm]

/-- **Theorem `thm-delta0-degrees`** (exact degree, improper case): $\deg P_n = n + 1$. -/
theorem delta0Poly_natDegree (n : ℕ) : (delta0Poly n).natDegree = n + 1 := by
  have hpos : (0 : ℚ) < (uVecQ n ᵥ* nilpMatQ n ^ (n + 1)) ⬝ᵥ onesVecQ n := by
    rw [uVecQ_nilpMatQ_pow_top]
    exact Finset.prod_pos fun j hj ↦
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  exact (sum_descBinomPoly_natDegree_leadingCoeff (d := n + 1)
    (fun k ↦ (uVecQ n ᵥ* nilpMatQ n ^ k) ⬝ᵥ onesVecQ n) (ne_of_gt hpos)).1

/-- **Theorem `thm-delta0-degrees`** (`eq:delta0-leading`, improper case):
$\mathrm{lc}(P_n) = \frac{1}{(n + 1)!} \prod_{j = 0}^n \binom{n}{j}$. -/
theorem delta0Poly_leadingCoeff (n : ℕ) :
    (delta0Poly n).leadingCoeff =
      (∏ j ∈ Finset.range (n + 1), (n.choose j : ℚ)) / ((n + 1).factorial : ℚ) := by
  have hpos : (0 : ℚ) < (uVecQ n ᵥ* nilpMatQ n ^ (n + 1)) ⬝ᵥ onesVecQ n := by
    rw [uVecQ_nilpMatQ_pow_top]
    exact Finset.prod_pos fun j hj ↦
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  have hlc := (sum_descBinomPoly_natDegree_leadingCoeff (d := n + 1)
    (fun k ↦ (uVecQ n ᵥ* nilpMatQ n ^ k) ⬝ᵥ onesVecQ n) (ne_of_gt hpos)).2
  rw [delta0Poly_def, hlc, uVecQ_nilpMatQ_pow_top]

/-- Evaluation of `delta0ProperPoly n` at $r \ge 1$ equals $|\mathrm{FF}_{\mathrm{pr}}(n; 0^r)|$
for $n \ge 1$ (`thm-delta0-degrees`). -/
theorem delta0ProperPoly_eval {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (delta0ProperPoly n).eval (r : ℚ) = ((FFProper n (zeroShift r)).card : ℚ) := by
  rw [delta0ProperPoly_def, card_FFProper_zeroShift_eq_sum hn hr]
  change Polynomial.evalRingHom (r : ℚ) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, descBinomPoly_eval k hr,
    mul_comm]

/-- **Theorem `thm-delta0-degrees`** (exact degree, proper case):
$\deg P'_n = n - 1$ for $n \ge 1$. -/
theorem delta0ProperPoly_natDegree {n : ℕ} (hn : 1 ≤ n) :
    (delta0ProperPoly n).natDegree = n - 1 := by
  have hpos : (0 : ℚ) < (uProperBlockQ n ᵥ* nilpProperBlockQ n ^ (n - 1)) ⬝ᵥ onesBlockQ n := by
    rw [uProperBlockQ_nilpProperBlockQ_pow_top hn]
    exact Finset.prod_pos fun j hj ↦ Nat.cast_pos.mpr (Nat.choose_pos (Finset.mem_Icc.mp hj).2)
  have hrange : Finset.range n = Finset.range (n - 1 + 1) := by congr 1; omega
  rw [delta0ProperPoly_def, hrange]
  exact (sum_descBinomPoly_natDegree_leadingCoeff (d := n - 1)
    (fun k ↦ (uProperBlockQ n ᵥ* nilpProperBlockQ n ^ k) ⬝ᵥ onesBlockQ n) (ne_of_gt hpos)).1

/-- **Theorem `thm-delta0-degrees`** (`eq:delta0-leading`, proper case):
$\mathrm{lc}(P'_n) = \frac{1}{(n - 1)!} \prod_{j = 2}^n \binom{n}{j}$ for $n \ge 1$. -/
theorem delta0ProperPoly_leadingCoeff {n : ℕ} (hn : 1 ≤ n) :
    (delta0ProperPoly n).leadingCoeff =
      (∏ j ∈ Finset.Icc 2 n, (n.choose j : ℚ)) / ((n - 1).factorial : ℚ) := by
  have hpos : (0 : ℚ) < (uProperBlockQ n ᵥ* nilpProperBlockQ n ^ (n - 1)) ⬝ᵥ onesBlockQ n := by
    rw [uProperBlockQ_nilpProperBlockQ_pow_top hn]
    exact Finset.prod_pos fun j hj ↦ Nat.cast_pos.mpr (Nat.choose_pos (Finset.mem_Icc.mp hj).2)
  have hrange : Finset.range n = Finset.range (n - 1 + 1) := by congr 1; omega
  rw [delta0ProperPoly_def, hrange]
  rw [(sum_descBinomPoly_natDegree_leadingCoeff (d := n - 1)
    (fun k ↦ (uProperBlockQ n ᵥ* nilpProperBlockQ n ^ k) ⬝ᵥ onesBlockQ n) (ne_of_gt hpos)).2,
    uProperBlockQ_nilpProperBlockQ_pow_top hn]

private lemma one_add_mul_alt_sum_eq_sub {m : ℕ} (N : Matrix (Fin m) (Fin m) ℚ) :
    ∀ k : ℕ, (1 + N) * (∑ j ∈ Finset.range k, (-1 : ℚ) ^ j • N ^ j) =
      1 - (-1 : ℚ) ^ k • N ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, mul_add, one_add_mul_alt_sum_eq_sub N k,
      add_mul, one_mul, Algebra.mul_smul_comm, ← pow_succ', pow_succ (-1 : ℚ) k, mul_neg_one,
      neg_smul]
    abel

private lemma one_add_mul_alt_sum_eq_one {m : ℕ} {N : Matrix (Fin m) (Fin m) ℚ}
    (hpow : N ^ m = 0) :
    (1 + N) * (∑ k ∈ Finset.range m, (-1 : ℚ) ^ k • N ^ k) = 1 := by
  rw [one_add_mul_alt_sum_eq_sub N m, hpow, smul_zero, sub_zero]

private lemma uVecQ_eq_single_vecMul_one_add_nilpMatQ (n : ℕ) :
    uVecQ n = Pi.single (0 : Fin (n + 2)) (1 : ℚ) ᵥ* (1 + nilpMatQ n) := by
  have h1 : 1 + nilpMatQ n = transferMatQ n 0 := by rw [nilpMatQ_def]; abel
  rw [h1]
  ext i'
  have hu := congrFun (uVec_eq_single_vecMul_baseMat n) i'
  rw [uVecQ_apply, hu, baseMat_def]
  simp only [vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, transferMatQ_apply]

private lemma uProperBlockQ_eq_single_vecMul_one_add_nilpProperBlockQ {n : ℕ} (hn : 1 ≤ n) :
    uProperBlockQ n = Pi.single (⟨0, hn⟩ : Fin n) (1 : ℚ) ᵥ* (1 + nilpProperBlockQ n) := by
  have hmat : 1 + nilpProperBlockQ n = transferProperBlockQ n 0 := by
    rw [nilpProperBlockQ_def]; abel
  rw [hmat]
  ext k'
  rw [uProperBlockQ_apply, uProperBlock_apply, uProperVec_apply]
  simp only [vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, transferProperBlockQ_apply,
    transferProperBlock_def, transferProperBlockGen_apply, transferProperMatGen_apply]
  refine congrArg (Nat.cast : ℕ → ℚ) (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hlt : rowTau (properIdx ⟨0, hn⟩) - ((0 : ℕ) : ℤ) < (j.val : ℤ) ↔ 2 ≤ j.val := by
    rw [rowTau_sub_lt_iff, properIdx_val]; dsimp only; omega
  simp only [hlt, jointDistProperMat_apply, jointDistProperMatGen_apply, jointDistMat_def]
  split_ifs <;> rfl

/-- **Constant-term theorem (`tab-delta0-polys`)** (improper case): $P_n(0) = 1$ for all $n$. -/
theorem delta0Poly_eval_zero (n : ℕ) : (delta0Poly n).eval 0 = 1 := by
  rw [delta0Poly_def]
  change Polynomial.evalRingHom (0 : ℚ) _ = 1
  rw [map_sum]
  have hsum :
      (∑ k ∈ Finset.range (n + 2),
          Polynomial.evalRingHom (0 : ℚ)
            (Polynomial.C ((uVecQ n ᵥ* nilpMatQ n ^ k) ⬝ᵥ onesVecQ n) * descBinomPoly k)) =
        (uVecQ n ᵥ* ∑ k ∈ Finset.range (n + 2), (-1 : ℚ) ^ k • nilpMatQ n ^ k) ⬝ᵥ onesVecQ n := by
    symm
    calc
      (uVecQ n ᵥ* ∑ k ∈ Finset.range (n + 2), (-1 : ℚ) ^ k • nilpMatQ n ^ k) ⬝ᵥ onesVecQ n
        = ∑ k ∈ Finset.range (n + 2),
            (-1 : ℚ) ^ k * ((uVecQ n ᵥ* nilpMatQ n ^ k) ⬝ᵥ onesVecQ n) :=
          vecMul_sum_smul_dot_ones (uVecQ n) (fun k ↦ (-1 : ℚ) ^ k)
            (fun k ↦ nilpMatQ n ^ k) (Finset.range (n + 2))
      _ = ∑ k ∈ Finset.range (n + 2),
            Polynomial.evalRingHom (0 : ℚ)
              (Polynomial.C ((uVecQ n ᵥ* nilpMatQ n ^ k) ⬝ᵥ onesVecQ n) * descBinomPoly k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
            descBinomPoly_eval_zero, mul_comm]
  rw [hsum, uVecQ_eq_single_vecMul_one_add_nilpMatQ n, Matrix.vecMul_vecMul,
    one_add_mul_alt_sum_eq_one (nilpMatQ_pow_eq_zero n), Matrix.vecMul_one,
    single_one_dotProduct, onesVecQ_apply]

/-- Constant coefficient of `delta0Poly n` is $1$ (`tab-delta0-polys`). -/
theorem delta0Poly_coeff_zero (n : ℕ) : (delta0Poly n).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, delta0Poly_eval_zero]

/-- **Constant-term theorem (`tab-delta0-polys`)** (proper case): $P'_n(0) = 1$ for all $n \ge 1$.
-/
theorem delta0ProperPoly_eval_zero {n : ℕ} (hn : 1 ≤ n) : (delta0ProperPoly n).eval 0 = 1 := by
  rw [delta0ProperPoly_def]
  change Polynomial.evalRingHom (0 : ℚ) _ = 1
  rw [map_sum]
  have hsum :
      (∑ k ∈ Finset.range n,
          Polynomial.evalRingHom (0 : ℚ)
            (Polynomial.C ((uProperBlockQ n ᵥ* nilpProperBlockQ n ^ k) ⬝ᵥ onesBlockQ n) *
              descBinomPoly k)) =
        (uProperBlockQ n ᵥ* ∑ k ∈ Finset.range n, (-1 : ℚ) ^ k • nilpProperBlockQ n ^ k) ⬝ᵥ
          onesBlockQ n := by
    symm
    calc
      (uProperBlockQ n ᵥ* ∑ k ∈ Finset.range n, (-1 : ℚ) ^ k • nilpProperBlockQ n ^ k) ⬝ᵥ
          onesBlockQ n
        = ∑ k ∈ Finset.range n,
            (-1 : ℚ) ^ k * ((uProperBlockQ n ᵥ* nilpProperBlockQ n ^ k) ⬝ᵥ onesBlockQ n) :=
          vecMul_sum_smul_dot_ones (uProperBlockQ n) (fun k ↦ (-1 : ℚ) ^ k)
            (fun k ↦ nilpProperBlockQ n ^ k) (Finset.range n)
      _ = ∑ k ∈ Finset.range n,
            Polynomial.evalRingHom (0 : ℚ)
              (Polynomial.C ((uProperBlockQ n ᵥ* nilpProperBlockQ n ^ k) ⬝ᵥ onesBlockQ n) *
                descBinomPoly k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
            descBinomPoly_eval_zero, mul_comm]
  rw [hsum, uProperBlockQ_eq_single_vecMul_one_add_nilpProperBlockQ hn, Matrix.vecMul_vecMul,
    one_add_mul_alt_sum_eq_one (nilpProperBlockQ_pow_eq_zero n), Matrix.vecMul_one,
    single_one_dotProduct, onesBlockQ_apply]

/-- Constant coefficient of `delta0ProperPoly n` is $1$ for all $n \ge 1$ (`tab-delta0-polys`).
-/
theorem delta0ProperPoly_coeff_zero {n : ℕ} (hn : 1 ≤ n) : (delta0ProperPoly n).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, delta0ProperPoly_eval_zero hn]

/-! ### Section 3: Mixed-Radix Digit Characterization at $\delta = 0$ (`rem-delta0-structure`) -/

/-- Mixed-radix digit $q(j) = \lfloor x(j) / \binom{n}{j} \rfloor$ in degree $j$
(`eq:delta0-digits`). -/
def zeroGapDigit (n : ℕ) (x : ℤ →₀ ℤ) (j : ℕ) : ℤ :=
  x (j : ℤ) / (n.choose j : ℤ)

lemma zeroGapDigit_def (n : ℕ) (x : ℤ →₀ ℤ) (j : ℕ) :
    zeroGapDigit n x j = x (j : ℤ) / (n.choose j : ℤ) := by rfl

/-- Mixed-radix remainder $y(j) = x(j) \bmod \binom{n}{j}$ in degree $j$
(`eq:delta0-digits`). -/
def zeroGapRem (n : ℕ) (x : ℤ →₀ ℤ) (j : ℕ) : ℤ :=
  x (j : ℤ) % (n.choose j : ℤ)

lemma zeroGapRem_def (n : ℕ) (x : ℤ →₀ ℤ) (j : ℕ) :
    zeroGapRem n x j = x (j : ℤ) % (n.choose j : ℤ) := by rfl

private lemma card_filter_ge_fin {r a : ℕ} (ha : a ≤ r) :
    (Finset.univ.filter (fun k : Fin r ↦ a ≤ k.val)).card = r - a := by
  rw [← Finset.card_range (r - a)]
  refine Finset.card_bij (fun (k : Fin r) _ ↦ k.val - a) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_range.mpr (by omega)
  · intro k₁ hk₁ k₂ hk₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    exact Fin.ext (by omega)
  · intro t ht
    rw [Finset.mem_range] at ht
    exact ⟨⟨t + a, by omega⟩, by simp, by dsimp only; omega⟩

private lemma waterFillQ_zeroShift (n r : ℕ) (x : ℤ →₀ ℤ) {a : ℕ} (ha : a ≤ r) (j : ℤ) :
    waterFillQ n (zeroShift r) x a j =
      max 0 (x j - ((r - a : ℕ) : ℤ) * binomZ n j) := by
  rw [waterFillQ_def]
  congr 2
  simp only [zeroShift_apply, sub_zero, Finset.sum_const, nsmul_eq_mul, card_filter_ge_fin ha]

/-- **Remark `rem-delta0-structure`** (`eq:delta0-clamp-digits`): explicit digit-and-remainder
formula for the water-filling clamp $\Phi_{0^r}(x)_i(j)$ at $0 \le j \le n$. -/
theorem waterFillPhi_zeroShift_eq_digits (n r : ℕ) (x : ℤ →₀ ℤ) (i : Fin r) {j : ℕ}
    (hj : j ≤ n) :
    waterFillPhi n (zeroShift r) x i (j : ℤ) =
      if ((r - 1 - i.val : ℕ) : ℤ) < zeroGapDigit n x j then (n.choose j : ℤ)
      else if zeroGapDigit n x j = ((r - 1 - i.val : ℕ) : ℤ) then zeroGapRem n x j
      else 0 := by
  rw [waterFillPhi_apply, zeroShift_apply, add_zero,
    waterFillQ_zeroShift n r x i.isLt, waterFillQ_zeroShift n r x (Nat.le_of_lt i.isLt),
    binomZ_natCast]
  set B : ℤ := (n.choose j : ℤ)
  set M : ℤ := ((r - 1 - i.val : ℕ) : ℤ)
  have hB_pos : 0 < B := Nat.cast_pos.mpr (Nat.choose_pos hj)
  have h1 : ((r - (i.val + 1) : ℕ) : ℤ) = M := by dsimp [M]; congr 1; omega
  have h2 : ((r - i.val : ℕ) : ℤ) = M + 1 := by dsimp [M]; omega
  rw [h1, h2]
  have hdiv : B * zeroGapDigit n x j + zeroGapRem n x j = x (j : ℤ) :=
    Int.mul_ediv_add_emod (x (j : ℤ)) B
  have hrem0 : 0 ≤ zeroGapRem n x j := Int.emod_nonneg _ (ne_of_gt hB_pos)
  have hremB : zeroGapRem n x j < B := Int.emod_lt_of_pos _ hB_pos
  set q : ℤ := zeroGapDigit n x j
  set y : ℤ := zeroGapRem n x j
  have hx1 : x (j : ℤ) - M * B = (q - M) * B + y := by linarith
  have hx2 : x (j : ℤ) - (M + 1) * B = (q - M - 1) * B + y := by linarith
  rw [hx1, hx2]
  split_ifs with hlt heq
  · have hge1 : 1 ≤ q - M := by omega
    have hmul1 : B ≤ (q - M) * B := by nlinarith
    have hmul2 : 0 ≤ (q - M - 1) * B := by nlinarith
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rw [heq]
    simp only [sub_self, zero_mul, zero_add, zero_sub, neg_mul, one_mul]
    rw [max_eq_right hrem0, max_eq_left (by omega), sub_zero]
  · have hle1 : q - M ≤ -1 := by omega
    have hmul1 : (q - M) * B ≤ -B := by nlinarith
    have hmul2 : (q - M - 1) * B ≤ -2 * B := by nlinarith
    rw [max_eq_left (by linarith), max_eq_left (by linarith), sub_self]

private lemma sumsetMap_waterFillPhi_zeroShift {n r : ℕ} {x : ℤ →₀ ℤ}
    (hsupp : ∀ j : ℤ, j < 0 ∨ (n : ℤ) < j → x j = 0)
    (hbound : ∀ j ≤ n, 0 ≤ x (j : ℤ) ∧ x (j : ℤ) ≤ (r : ℤ) * (n.choose j : ℤ)) :
    sumsetMap (zeroShift r) (waterFillPhi n (zeroShift r) x) = x := by
  ext j
  rw [sumsetMap_apply]
  have htel :
      ∑ i : Fin r, waterFillPhi n (zeroShift r) x i (j - zeroShift r i) =
        waterFillQ n (zeroShift r) x r j - waterFillQ n (zeroShift r) x 0 j := by
    simp only [zeroShift_apply, sub_zero, waterFillPhi_apply, add_zero]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦
      waterFillQ n (zeroShift r) x (k + 1) j - waterFillQ n (zeroShift r) x k j)]
    exact Finset.sum_range_sub (fun k ↦ waterFillQ n (zeroShift r) x k j) r
  rw [htel, waterFillQ_zeroShift n r x le_rfl, waterFillQ_zeroShift n r x (Nat.zero_le r)]
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero, Nat.sub_zero]
  by_cases hj : 0 ≤ j ∧ j ≤ (n : ℤ)
  · set m : ℕ := j.toNat
    have hm : (m : ℤ) = j := Int.toNat_of_nonneg hj.1
    rw [← hm, binomZ_natCast]
    have hb := hbound m (by omega)
    rw [max_eq_right hb.1, max_eq_left (by omega), sub_zero]
  · have hout : j < 0 ∨ (n : ℤ) < j := by omega
    rw [hsupp j hout, hout.elim (binomZ_of_neg n) (binomZ_of_gt n)]; simp

private lemma fVec_full_downward {n j : ℕ} (hj : j < n) {s : ℤ →₀ ℤ} (hs : s ∈ FSet n)
    (hfull : s ((j + 1 : ℕ) : ℤ) = (n.choose (j + 1) : ℤ)) :
    s (j : ℤ) = (n.choose j : ℤ) := by
  obtain ⟨Δ, rfl⟩ := mem_FSet_iff.mp hs
  rw [fVec_apply_natCast] at hfull ⊢
  have hcard : (Δ.facesOfCard (j + 1)).card =
      ((Finset.univ : Finset (Fin n)).powersetCard (j + 1)).card := by
    rw [← LowerSet.faceCount_def, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hfull
  have hsub : Δ.facesOfCard (j + 1) ⊆ (Finset.univ : Finset (Fin n)).powersetCard (j + 1) :=
    fun σ hσ ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ σ, (LowerSet.mem_facesOfCard.mp hσ).2⟩
  have heq : Δ.facesOfCard (j + 1) = (Finset.univ : Finset (Fin n)).powersetCard (j + 1) :=
    Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hfaces : Δ.facesOfCard j = (Finset.univ : Finset (Fin n)).powersetCard j := by
    ext σ
    simp only [LowerSet.mem_facesOfCard, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨fun h ↦ h.2, fun hcard_σ ↦ ⟨?_, hcard_σ⟩⟩
    have hlt : σ.card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hins_mem : insert a σ ∈ Δ.facesOfCard (j + 1) := by
      rw [heq, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem ha, hcard_σ]⟩
    exact Δ.lower (Finset.subset_insert a σ) (LowerSet.mem_facesOfCard.mp hins_mem).1
  rw [LowerSet.faceCount_def, hfaces, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Remark `rem-delta0-structure`** (`eq:delta0-characterisation`):
a vector $x$ supported in $\{0, \dots, n\}$ with $0 \le x(j) \le r \binom{n}{j}$ lies in
$\mathrm{FF}(n; 0^r)$ if and only if its mixed-radix digit sequence $q(0) \ge \cdots \ge q(n)$ is
non-increasing and every water-filling clamp $\Phi_{0^r}(x)_i$ lies in $\mathcal{F}_n$. -/
theorem mem_FFSet_zeroShift_iff {n r : ℕ} {x : ℤ →₀ ℤ}
    (hsupp : ∀ j : ℤ, j < 0 ∨ (n : ℤ) < j → x j = 0)
    (hbound : ∀ j ≤ n, 0 ≤ x (j : ℤ) ∧ x (j : ℤ) ≤ (r : ℤ) * (n.choose j : ℤ)) :
    x ∈ FFSet n (zeroShift r) ↔
      (∀ j < n, zeroGapDigit n x (j + 1) ≤ zeroGapDigit n x j) ∧
      (∀ i : Fin r, waterFillPhi n (zeroShift r) x i ∈ FSet n) := by
  constructor
  · intro hx
    have hF : ∀ i : Fin r, waterFillPhi n (zeroShift r) x i ∈ FSet n := fun i ↦ by
      have hxG : x ∈ FFSetGen n n (zeroShift r) := by rwa [← FFSet_def]
      simpa [FSetGen_self] using waterFillPhi_mem_FSetGen (zeroShift_monotone r) hxG i
    refine ⟨fun j hj ↦ ?_, hF⟩
    by_contra hlt
    push Not at hlt
    have hBj_pos : (0 : ℤ) < (n.choose j : ℤ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hBj1_pos : (0 : ℤ) < (n.choose (j + 1) : ℤ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hq_nonneg : 0 ≤ zeroGapDigit n x j :=
      Int.ediv_nonneg (hbound j (by omega)).1 (le_of_lt hBj_pos)
    have hq1_le : zeroGapDigit n x (j + 1) ≤ (r : ℤ) := by
      have hdiv := Int.mul_ediv_add_emod (x ((j + 1 : ℕ) : ℤ)) (n.choose (j + 1) : ℤ)
      have hrem : 0 ≤ x ((j + 1 : ℕ) : ℤ) % (n.choose (j + 1) : ℤ) :=
        Int.emod_nonneg _ (ne_of_gt hBj1_pos)
      have hle := (hbound (j + 1) (by omega)).2
      rw [zeroGapDigit_def]
      nlinarith
    have hq_lt_r : zeroGapDigit n x j < (r : ℤ) := lt_of_lt_of_le hlt hq1_le
    let qNat : ℕ := (zeroGapDigit n x j).toNat
    have hqNat_eq : (qNat : ℤ) = zeroGapDigit n x j := Int.toNat_of_nonneg hq_nonneg
    let i : Fin r := ⟨r - 1 - qNat, by omega⟩
    have hi_val : ((r - 1 - i.val : ℕ) : ℤ) = zeroGapDigit n x j := by dsimp [i]; omega
    have hsi_j : waterFillPhi n (zeroShift r) x i (j : ℤ) = zeroGapRem n x j := by
      rw [waterFillPhi_zeroShift_eq_digits n r x i (by omega), hi_val]
      simp only [lt_irrefl, ↓reduceIte]
    have hsi_j1 : waterFillPhi n (zeroShift r) x i ((j + 1 : ℕ) : ℤ) = (n.choose (j + 1) : ℤ) := by
      rw [waterFillPhi_zeroShift_eq_digits n r x i (by omega), hi_val]
      simp only [hlt, ↓reduceIte]
    have hfull := fVec_full_downward hj (hF i) hsi_j1
    rw [hsi_j] at hfull
    have hrem_lt : zeroGapRem n x j < (n.choose j : ℤ) := Int.emod_lt_of_pos _ hBj_pos
    omega
  · rintro ⟨_, hF⟩
    exact mem_FFSet_iff.mpr
      ⟨waterFillPhi n (zeroShift r) x, hF, sumsetMap_waterFillPhi_zeroShift hsupp hbound⟩

/-- **Remark `rem-delta0-structure`** (non-sufficiency witness): at $n = 2, r = 1$, the vector
$x = (0, 1, 0)$ satisfies the box bounds and has non-increasing digits $(0, 0, 0)$, yet
$x \notin \mathrm{FF}(2; 0)$. -/
theorem zeroGap_monotone_not_sufficient :
    let x : ℤ →₀ ℤ := Finsupp.single (1 : ℤ) (1 : ℤ)
    (∀ j : ℤ, j < 0 ∨ (2 : ℤ) < j → x j = 0) ∧
    (∀ j : ℕ, j ≤ 2 → 0 ≤ x (j : ℤ) ∧ x (j : ℤ) ≤ (1 : ℤ) * (Nat.choose 2 j : ℤ)) ∧
    (∀ j : ℕ, j < 2 → zeroGapDigit 2 x (j + 1) ≤ zeroGapDigit 2 x j) ∧
    x ∉ FFSet 2 (zeroShift 1) := by
  intro x
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    dsimp [x]
    have hne : (1 : ℤ) ≠ j := by omega
    simp [hne]
  · intro j hj
    dsimp [x]
    interval_cases j <;> norm_num [Finsupp.single_apply]
  · intro j hj
    dsimp [x, zeroGapDigit]
    interval_cases j <;> norm_num [Finsupp.single_apply]
  · intro hx
    obtain ⟨t, ht, hsum⟩ := mem_FFSet_iff.mp hx
    have ht0 : t 0 = x := by
      ext j
      have hj := congrFun (congrArg DFunLike.coe hsum) j
      simpa [sumsetMap_apply, zeroShift_apply] using hj
    obtain ⟨Δ, hΔ⟩ := mem_FSet_iff.mp (ht0 ▸ ht 0)
    have h1 : Δ.faceCount 1 = 1 := by
      have h := congrFun (congrArg DFunLike.coe hΔ) ((1 : ℕ) : ℤ)
      rw [fVec_apply_natCast] at h
      dsimp [x] at h
      simp only [Finsupp.single_eq_same] at h
      exact_mod_cast h
    have hne : (Δ.facesOfCard 1).Nonempty :=
      Finset.card_pos.mp (by rw [← LowerSet.faceCount_def]; omega)
    obtain ⟨σ, hσ⟩ := hne
    have hempty : (∅ : Finset (Fin 2)) ∈ Δ :=
      Δ.lower (Finset.empty_subset σ) (LowerSet.mem_facesOfCard.mp hσ).1
    have h0_pos : 0 < Δ.faceCount 0 := by
      rw [LowerSet.faceCount_def]
      exact Finset.card_pos.mpr ⟨∅, LowerSet.mem_facesOfCard.mpr ⟨hempty, rfl⟩⟩
    have h0 : Δ.faceCount 0 = 0 := by
      have h := congrFun (congrArg DFunLike.coe hΔ) ((0 : ℕ) : ℤ)
      rw [fVec_apply_natCast] at h
      dsimp [x] at h
      simp only [Finsupp.single_apply, show (1 : ℤ) ≠ 0 by decide, ↓reduceIte] at h
      exact_mod_cast h
    omega

end

end Papers.arxiv_2610_14985
