module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid E. Kędzierski., Piotr Krasoń,
   "Duality for t- modules: The Difficult Cases", arXiv:2606.14399,
   https://arxiv.org/abs/2606.14399. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14399.DoubleDual
public import Papers.arxiv_2606_14399.ExplicitDual

import Mathlib.Data.Matrix.Mul
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Double-Dual Representatives, Low-Degree Base Case, Lemma 8.2, and Example 8.1

Explicit double-dual representative formulas for two-dimensional triangular $t$-modules in
`arXiv:2606.14399`: `lastColMatrix`, the LD base case (`dblDualBideriv_dualBideriv_of_deg_lt`),
the canonical $q$-th root `xiTwoRoot` (`frobPow_xiTwoRoot`), Lemma 8.2 (`lem:straszny`:
`dblDualBideriv_deltaKL_one`, `lem_straszny_one`, `dblDualBideriv_deltaKL_one_last`,
`dblDualBideriv_deltaKL_two`, `lem_straszny_two`), and Example 8.1 (`example_8_1`).
Formalized under standard Lean axioms.

## Source correspondence
* `DDC.tex:326, 1421` (LD base case): `dblDualBideriv_dualBideriv_of_lt`,
  `dblDualBideriv_dualBideriv_of_deg_lt`.
* `DDC.tex:1149, 1315` ($q$-th roots in $K$): `xiTwoRoot`, `frobPow_xiTwoRoot`.
* `DDC.tex:1391-1415, 1500-1684` (`lem:straszny`): `dblDualBideriv_deltaKL_one`,
  `lem_straszny_one`, `dblDualBideriv_deltaKL_one_last`, `dblDualBideriv_deltaKL_two`,
  `lem_straszny_two`.
* `DDC.tex:1292-1328` (Example 8.1): `example_8_1`.
-/

public section
noncomputable section
namespace Papers.arxiv_2606_14399

open Matrix DrinfeldModular TauCeti.OreExtension

universe u v w

/-! ### 1. Skew-Polynomial Helpers and Last-Column Block Matrix -/

section LastColAndHelpers

variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

private lemma evalLinearHom_X_pow (L : Type w) [CommRing L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (k : ℕ) (x : L) : evalLinearHom F K L (X ^ k) x = frobPow F L k x := by
  induction k with
  | zero => simp
  | succ m ih => rw [pow_succ', map_mul, mul_apply_eq_comp, evalLinearHom_X, ih, frobPow_apply,
      frobPow_apply, ← pow_mul, pow_succ]
private lemma evalLinearHom_C_mul_X_pow (L : Type w) [CommRing L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (a : K) (k : ℕ) (x : L) :
    evalLinearHom F K L (C a * X ^ k) x = frobPow F L k x * (Algebra.algHom F K L) a := by
  rw [map_mul, mul_apply_eq_comp, evalLinearHom_C, evalLinearHom_X_pow, mul_comm]; rfl
private lemma algHom_frobPow (L : Type w) [Field L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (k : ℕ) (a : K) :
    Algebra.algHom F K L (frobPow F K k a) = frobPow F L k (Algebra.algHom F K L a) := by
  rw [frobPow_apply, frobPow_apply, map_pow]
private lemma frobPow_frobPow_of_add {L : Type w} [Field L] [Algebra F L] {m n p : ℕ}
    (h : m + n = p) (x : L) : frobPow F L m (frobPow F L n x) = frobPow F L p x := by
  rw [← h, ← frobPow_add]
private lemma C_mul_X_pow_mul_C_mul_X_pow {L : Type w} [Field L] [Algebra F L] (a b : L)
    (k m : ℕ) : (C a * (X : FrobeniusSkewPoly F L) ^ k) * (C b * X ^ m) =
      C (a * frobPow F L k b) * X ^ (k + m) := by
  rw [mul_assoc, ← mul_assoc (X ^ k), tau_pow_mul_C, mul_assoc (C _), ← pow_add, ← mul_assoc,
    ← C_mul]
private lemma coeff_C_mul_X_pow {L : Type w} [Field L] [Algebra F L] (a : L) (k n : ℕ) :
    (C a * (X : FrobeniusSkewPoly F L) ^ k).coeff n = if n = k then a else 0 := by
  rw [C_mul_X_pow_eq_monomial, coeff_monomial]; simp only [eq_comm]
private lemma C_add {L : Type w} [Field L] [Algebra F L] (a b : L) :
    (C (a + b) : FrobeniusSkewPoly F L) = C a + C b := map_add _ a b
private lemma C_sub {L : Type w} [Field L] [Algebra F L] (a b : L) :
    (C (a - b) : FrobeniusSkewPoly F L) = C a - C b := map_sub _ a b
private lemma C_neg {L : Type w} [Field L] [Algebra F L] (a : L) :
    (C (-a) : FrobeniusSkewPoly F L) = -C a := map_neg _ a
private lemma leadCoeff_of_isMonic {θ : K} {ψ : DrinfeldModule F K θ} (hψ : ψ.IsMonic) :
    ψ.leadCoeff = 1 := by rw [DrinfeldModule.leadCoeff_def, (DrinfeldModule.isMonic_iff ψ).mp hψ]
private lemma coeff_rank_of_isMonic {θ : K} {ψ : DrinfeldModule F K θ} (hψ : ψ.IsMonic) :
    ψ.atT.coeff ψ.rank = 1 := by
  rw [DrinfeldModule.rank_def, ← leadingCoeff_def, (DrinfeldModule.isMonic_iff ψ).mp hψ]
private lemma drinfeld_atT_sum_Icc {θ : K} (ψ : DrinfeldModule F K θ) :
    ψ.atT = C θ + ∑ i ∈ Finset.Icc 1 ψ.rank, C (ψ.atT.coeff i) * X ^ i := by
  refine TauCeti.OreExtension.ext fun n ↦ ?_
  rw [coeff_add, coeff_C, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow, eq_comm (a := n)]
  simp only [Finset.sum_ite_eq', Finset.mem_Icc]
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [← diffConstAlgHom_eq_coeff_zero, ψ.diffConst_eq]; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hn0), zero_add]; split_ifs with hn
    · rfl
    · exact coeff_eq_zero_of_natDegree_lt (show ψ.atT.natDegree < n by rw [← ψ.rank_def]; omega)
private lemma skew_poly_sum_Icc {p : FrobeniusSkewPoly F K} (hp0 : diffConstAlgHom F K p = 0) :
    ∑ m ∈ Finset.Icc 1 p.natDegree, C (p.coeff m) * X ^ m = p := by
  refine TauCeti.OreExtension.ext fun n ↦ ?_
  rw [finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow, eq_comm (a := n)]
  simp only [Finset.sum_ite_eq', Finset.mem_Icc]; split_ifs with hn; · rfl
  · rcases eq_or_ne n 0 with rfl | hn0
    · rw [← diffConstAlgHom_eq_coeff_zero, hp0]
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
private lemma inDerIn_add {θ : K} {ψ₁ ψ₂ : DrinfeldModule F K θ} {δ₁ δ₂ : FrobeniusSkewPoly F K}
    (h₁ : InDerIn ψ₁ ψ₂ δ₁) (h₂ : InDerIn ψ₁ ψ₂ δ₂) : InDerIn ψ₁ ψ₂ (δ₁ + δ₂) := by
  rcases (inDerIn_iff ψ₁ ψ₂ δ₁).mp h₁ with ⟨u₁, hu₁⟩
  rcases (inDerIn_iff ψ₁ ψ₂ δ₂).mp h₂ with ⟨u₂, hu₂⟩
  exact (inDerIn_iff ψ₁ ψ₂ _).mpr ⟨u₁ + u₂, by rw [hu₁, hu₂, add_mul, mul_add]; abel⟩
private lemma sum_Icc_split_Ico {M : Type*} [AddCommMonoid M] {r l : ℕ} (hl : l < r)
    (f : ℕ → M) : ∑ k ∈ Finset.Icc 1 r, f k =
      (∑ s ∈ Finset.Ico (l + 1) r, f (s - l)) + ∑ k ∈ Finset.Icc (r - l) r, f k := by
  have hsplit : Finset.Icc 1 r = Finset.Ico 1 (r - l) ∪ Finset.Icc (r - l) r := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; simp; omega)]; congr 1
  exact Finset.sum_bij (fun k _ ↦ k + l) (fun _ hk ↦ by simp only [Finset.mem_Ico] at hk ⊢; omega)
    (fun _ _ _ _ h ↦ by omega) (fun s hs ↦ ⟨s - l, by simp only [Finset.mem_Ico] at hs ⊢; omega,
      by simp only [Finset.mem_Ico] at hs; omega⟩) (fun _ _ ↦ by simp)

/-- Place an `(r₂ - 1) × 1` column vector `col` in the last column `j.1 + 1 = ψ₁.rank - 1` of an
`(r₂ - 1) × (r₁ - 1)` skew-polynomial matrix, with zeros elsewhere. -/
def lastColMatrix {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (col : Matrix (Fin (ψ₂.rank - 1)) (Fin 1) (FrobeniusSkewPoly F K)) :
    Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K) :=
  Matrix.of fun i j ↦ if j.1 + 1 < ψ₁.rank - 1 then 0 else col i 0
@[simp, grind =] theorem lastColMatrix_apply {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (col : Matrix (Fin (ψ₂.rank - 1)) (Fin 1) (FrobeniusSkewPoly F K))
    (i : Fin (ψ₂.rank - 1)) (j : Fin (ψ₁.rank - 1)) :
    lastColMatrix ψ₁ ψ₂ col i j = if j.1 + 1 < ψ₁.rank - 1 then 0 else col i 0 := by rfl
@[simp] theorem lastColMatrix_zero {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) :
    lastColMatrix ψ₁ ψ₂ 0 = 0 := by ext i j; simp
@[simp] theorem lastColMatrix_add {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (col₁ col₂ : Matrix (Fin (ψ₂.rank - 1)) (Fin 1) (FrobeniusSkewPoly F K)) :
    lastColMatrix ψ₁ ψ₂ (col₁ + col₂) = lastColMatrix ψ₁ ψ₂ col₁ + lastColMatrix ψ₁ ψ₂ col₂ := by
  ext i j; simp only [lastColMatrix_apply, Matrix.add_apply]; split_ifs <;> simp
@[simp] theorem lastColMatrix_neg {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (col : Matrix (Fin (ψ₂.rank - 1)) (Fin 1) (FrobeniusSkewPoly F K)) :
    lastColMatrix ψ₁ ψ₂ (-col) = -lastColMatrix ψ₁ ψ₂ col := by
  ext i j; simp only [lastColMatrix_apply, Matrix.neg_apply]; split_ifs <;> simp
@[simp] theorem lastColMatrix_sub {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (col₁ col₂ : Matrix (Fin (ψ₂.rank - 1)) (Fin 1) (FrobeniusSkewPoly F K)) :
    lastColMatrix ψ₁ ψ₂ (col₁ - col₂) = lastColMatrix ψ₁ ψ₂ col₁ - lastColMatrix ψ₁ ψ₂ col₂ := by
  rw [sub_eq_add_neg, lastColMatrix_add, lastColMatrix_neg, ← sub_eq_add_neg]
@[simp] theorem lastColMatrix_smul {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (c : F)
    (col : Matrix (Fin (ψ₂.rank - 1)) (Fin 1) (FrobeniusSkewPoly F K)) :
    lastColMatrix ψ₁ ψ₂ (c • col) = c • lastColMatrix ψ₁ ψ₂ col := by
  ext i j; simp only [lastColMatrix_apply, Matrix.smul_apply]; split_ifs <;> simp
theorem lastColMatrix_sum {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) {ι : Type*} (s : Finset ι)
    (cols : ι → Matrix (Fin (ψ₂.rank - 1)) (Fin 1) (FrobeniusSkewPoly F K)) :
    lastColMatrix ψ₁ ψ₂ (∑ x ∈ s, cols x) = ∑ x ∈ s, lastColMatrix ψ₁ ψ₂ (cols x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]
theorem diffConst_lastColMatrix {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (col : Matrix (Fin (ψ₂.rank - 1)) (Fin 1) (FrobeniusSkewPoly F K))
    (hcol : ∀ i, diffConstAlgHom F K (col i 0) = 0)
    (i : Fin (ψ₂.rank - 1)) (j : Fin (ψ₁.rank - 1)) :
    diffConstAlgHom F K (lastColMatrix ψ₁ ψ₂ col i j) = 0 := by
  rw [lastColMatrix_apply]; split_ifs <;> simp [hcol]
theorem explicitDualMatrix_eq_lastColMatrix {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (d : K)
    (h : ℕ) : explicitDualMatrix ψ₁ ψ₂ d h =
      lastColMatrix ψ₁ ψ₂ (explicitDualLastCol ψ₂ d h) := by
  ext i j; rw [explicitDualMatrix_apply, lastColMatrix_apply]
theorem dualBideriv_eq_sum_deltaKL {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hψ₁ : ψ₁.IsMonic) (hψ₂ : ψ₂.IsMonic) (hr₂ : 1 < ψ₂.rank)
    {h : ℕ} (hh₂ : ψ₂.rank ≤ h) (hh₁ : h < ψ₁.rank) (d : K) :
    dualBideriv ψ₁ ψ₂ (C d * X ^ h) =
      (∑ k ∈ Finset.Icc 1 (explicitDualDeg ψ₂.rank h - 2),
        ∑ l ∈ Finset.range ψ₂.rank,
          lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ k l (xiCoeff ψ₂ d h k l))) +
      ∑ l ∈ Finset.range (explicitM ψ₂.rank h (explicitDualDeg ψ₂.rank h - 1) + 1),
        lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ (explicitDualDeg ψ₂.rank h - 1) l
          (xiCoeff ψ₂ d h (explicitDualDeg ψ₂.rank h - 1) l)) := by
  rw [dualBideriv_eq_explicitDual ψ₁ ψ₂ hψ₁ hψ₂ hr₂ hh₂ hh₁ d,
    explicitDualMatrix_eq_lastColMatrix, explicitDualLastCol_def, lastColMatrix_add,
    lastColMatrix_sum, lastColMatrix_sum]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ lastColMatrix_sum ψ₁ ψ₂ _ _
end LastColAndHelpers

/-! ### 2. Low-Degree (LD) Base Case -/

section LDBaseCase
variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

private lemma dualBideriv_C_mul_X_pow_lt {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hr₁ : 2 ≤ ψ₁.rank) (hr₂ : 2 ≤ ψ₂.rank) {m : ℕ} (hm0 : 1 ≤ m) (hm : m < ψ₂.rank)
    (d : K) (i : Fin (ψ₂.rank - 1)) :
    dualBideriv ψ₁ ψ₂ (C d * X ^ m) i ⟨ψ₁.rank - 2, by omega⟩ =
      if i.1 + 1 = m then C (-(d / ψ₁.leadCoeff)) * X else 0 := by
  let L := AlgebraicClosure K; have hinf : Infinite L := infinite_of_isAlgClosed L
  rw [← sub_eq_zero]; refine eq_zero_of_evalLinearHom_eq_zero (F := F) (K := K) L fun c ↦ ?_
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]; let f := Algebra.algHom F K L
  have hspec := dualBideriv_eval_spec ψ₁ ψ₂ (C d * X ^ m) hr₁ hr₂ (by simp [show m ≠ 0 by omega])
    L c; dsimp only at hspec
  rw [show -(C (c ^ Nat.card F / f ψ₁.leadCoeff) * baseChangeAlgHom F K f (C d * X ^ m)) =
      C (-(c ^ Nat.card F * f (d / ψ₁.leadCoeff))) * (X : FrobeniusSkewPoly F L) ^ m by
      rw [map_mul, map_pow, baseChangeAlgHom_C, baseChangeAlgHom_X, ← mul_assoc, ← C_mul,
        ← neg_mul, ← C_neg]; congr 2; rw [map_div₀, div_mul_eq_mul_div, mul_div_assoc],
    remModDrinfeld_eq_self _ _ (by
      rw [DrinfeldModule.rank_def, DrinfeldModule.baseChange_atT, natDegree_baseChangeAlgHom,
        ← DrinfeldModule.rank_def, C_mul_X_pow_eq_monomial]
      exact (natDegree_monomial_le m _).trans_lt hm)] at hspec
  have hcoeff := congrArg (fun p : FrobeniusSkewPoly F L ↦ p.coeff (i.1 + 1)) hspec
  rw [finsetSum_coeff, Finset.sum_eq_single i (fun r _ hr ↦ by rw [coeff_C_mul_X_pow,
    ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by omega)) hr]) (fun h ↦ False.elim (h
    (Finset.mem_univ i))), coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    coeff_C_mul_X_pow] at hcoeff
  rw [hcoeff]; split_ifs with him
  · rw [← pow_one (X : FrobeniusSkewPoly F K), evalLinearHom_C_mul_X_pow, frobPow_one, map_neg,
      mul_neg]
  · simp

/-- Low-degree base case on monomials: for monic $\psi_1, \psi_2$ with
$2 \le \mathrm{rk}\,\psi_2 < \mathrm{rk}\,\psi_1$ and $1 \le m < \mathrm{rk}\,\psi_2$,
$(d\tau^m)^{\vee\vee} = d\tau^m$. -/
theorem dblDualBideriv_dualBideriv_of_lt {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hψ₁ : ψ₁.IsMonic) (hψ₂ : ψ₂.IsMonic) (hr₂ : 2 ≤ ψ₂.rank) (hr : ψ₂.rank < ψ₁.rank)
    (d : K) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < ψ₂.rank) :
    dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ (C d * X ^ m)) = C d * X ^ m := by
  have hr₁ : 2 ≤ ψ₁.rank := by omega
  refine ((dblDualBideriv_unique_of_inner ψ₁ ψ₂ hr₁ hr₂ (dualBideriv ψ₁ ψ₂ (C d * X ^ m))
    (diffConst_dualBideriv ψ₁ ψ₂ _) (C d * X ^ m)).mpr fun L _ _ _ _ c ↦ ⟨0, ?_⟩).symm
  rw [Matrix.zero_mul, Matrix.mul_zero, sub_zero]; let f := Algebra.algHom F K L
  have hlc₂ : ψ₂.leadCoeff = 1 := leadCoeff_of_isMonic hψ₂
  have hlc₁ : ψ₁.leadCoeff = 1 := leadCoeff_of_isMonic hψ₁
  refine Matrix.ext fun i j ↦ ?_; obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.zero_apply, Matrix.of_apply]
  by_cases hj : j.1 + 1 < ψ₁.rank - 1
  · have hz (r : Fin (ψ₂.rank - 1)) : (dualBideriv ψ₁ ψ₂ (C d * X ^ m)).map
        (baseChangeAlgHom F K f) r j = 0 := by
      simp [dualBideriv_eq_zero_of_ne_last ψ₁ ψ₂ _ r j hj]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), sub_zero,
      Finset.sum_eq_zero fun r _ ↦ by rw [hz r, mul_zero], neg_zero]
  · have hjeq : j = ⟨ψ₁.rank - 2, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
    let r₀ : Fin (ψ₂.rank - 1) := ⟨m - 1, by omega⟩
    rw [show (∑ r : Fin (ψ₂.rank - 1), rowV F ψ₂.rank (c ^ Nat.card F *
        f (frobPow F K 1 ψ₂.leadCoeff)) 0 0 r * (dualBideriv ψ₁ ψ₂ (C d * X ^ m)).map
          (baseChangeAlgHom F K f) r j) = C (-(frobPow F L m c * f d)) * X by
      rw [Finset.sum_eq_single r₀ (fun r _ hne ↦ by
          rw [Matrix.map_apply, hjeq, dualBideriv_C_mul_X_pow_lt ψ₁ ψ₂ hr₁ hr₂ hm1 hm2 d r,
            ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp [r₀]; omega)) hne,
            map_zero, mul_zero]) (fun h ↦ False.elim (h (Finset.mem_univ r₀))),
        rowV_apply, Matrix.map_apply, hjeq, dualBideriv_C_mul_X_pow_lt ψ₁ ψ₂ hr₁ hr₂ hm1 hm2 d
          r₀, ite_eq_left_iff.mpr (fun h ↦ absurd (show r₀.1 + 1 = m by dsimp [r₀]; omega) h)]
      simp only [hlc₂, hlc₁, map_one, mul_one, div_one, pow_zero, map_mul, baseChangeAlgHom_C,
        baseChangeAlgHom_X, ← mul_assoc, ← C_mul]; congr 2
      rw [← frobPow_one (F := F) (K := L) c,
        frobPow_frobPow_of_add (by dsimp [r₀]; omega : r₀.1 + 1 = m), map_neg, mul_neg],
      ite_eq_right_iff.mpr (fun h ↦ absurd h hj), evalLinearHom_C_mul_X_pow]; simp [f, mul_comm]

/-- Low-degree (LD) base case (`DDC.tex:326, 1421`): for monic $\psi_1, \psi_2$ with
$2 \le \mathrm{rk}\,\psi_2 < \mathrm{rk}\,\psi_1$ and any $\delta \in K\{\tau\}$ with
$\partial\delta = 0$ and $\deg_\tau \delta < \mathrm{rk}\,\psi_2$,
$(\delta^\vee)^\vee = \delta$. -/
theorem dblDualBideriv_dualBideriv_of_deg_lt {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hψ₁ : ψ₁.IsMonic) (hψ₂ : ψ₂.IsMonic) (hr₂ : 2 ≤ ψ₂.rank) (hr : ψ₂.rank < ψ₁.rank)
    {δ : FrobeniusSkewPoly F K} (hδ : diffConstAlgHom F K δ = 0)
    (hdeg : δ.natDegree < ψ₂.rank) :
    dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ δ) = δ := by
  have hsum := skew_poly_sum_Icc hδ
  conv_lhs => rw [← hsum, dualBideriv_sum, dblDualBideriv_sum]
  exact (Finset.sum_congr rfl fun m hm ↦ dblDualBideriv_dualBideriv_of_lt ψ₁ ψ₂ hψ₁ hψ₂ hr₂ hr
    (δ.coeff m) (Finset.mem_Icc.mp hm).1 ((Finset.mem_Icc.mp hm).2.trans_lt hdeg)).trans hsum
end LDBaseCase

/-! ### 3. Canonical $q$-th Root `xiTwoRoot` in $K$ -/

section XiTwoRoot
variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

/-- Canonical $q$-th root $\xi_{2,l}^{(-1)} \in K$ of $\xi_{2,l}$ when
$\mathrm{rk}\,\psi_2 + (\mathrm{rk}\,\psi_2 - 1) \le h \le \mathrm{rk}\,\psi_2 +
(2\,\mathrm{rk}\,\psi_2 - 3)$, constructed directly in $K$ without field extensions. -/
def xiTwoRoot {θ : K} (ψ₂ : DrinfeldModule F K θ) (d : K) (h l : ℕ) : K :=
  let M₂ := explicitM ψ₂.rank h 2
  if _h0 : M₂ < l ∨ ψ₂.rank ≤ 1 ∨ h < ψ₂.rank then 0
  else if _hEq : l = M₂ then xiCoeff ψ₂ d h 1 (explicitM ψ₂.rank h 1)
  else
    xiCoeff ψ₂ d h 1 (l + ψ₂.rank - 1) -
      ∑ j ∈ (Finset.Icc 1 (M₂ - l)).attach,
        xiTwoRoot ψ₂ d h (l + j.1) *
          frobPow F K (l + j.1 - 1) (ψ₂.atT.coeff (ψ₂.rank - j.1))
termination_by explicitM ψ₂.rank h 2 - l
decreasing_by have := Finset.mem_Icc.mp j.2; omega

theorem xiTwoRoot_eq_top {θ : K} (ψ₂ : DrinfeldModule F K θ) (d : K) {h : ℕ}
    (hr : 2 ≤ ψ₂.rank) (hh : ψ₂.rank ≤ h) :
    xiTwoRoot ψ₂ d h (explicitM ψ₂.rank h 2) = xiCoeff ψ₂ d h 1 (explicitM ψ₂.rank h 1) := by
  rw [xiTwoRoot]; split_ifs <;> first | omega | rfl

theorem xiTwoRoot_eq_mid {θ : K} (ψ₂ : DrinfeldModule F K θ) (d : K) {h l : ℕ}
    (hr : 2 ≤ ψ₂.rank) (hh : ψ₂.rank ≤ h) (hl : l < explicitM ψ₂.rank h 2) :
    xiTwoRoot ψ₂ d h l =
      xiCoeff ψ₂ d h 1 (l + ψ₂.rank - 1) -
        ∑ j ∈ Finset.Icc 1 (explicitM ψ₂.rank h 2 - l),
          xiTwoRoot ψ₂ d h (l + j) *
            frobPow F K (l + j - 1) (ψ₂.atT.coeff (ψ₂.rank - j)) := by
  rw [xiTwoRoot]; split_ifs <;> try omega
  rw [Finset.sum_attach (Finset.Icc 1 (explicitM ψ₂.rank h 2 - l)) fun j ↦
    xiTwoRoot ψ₂ d h (l + j) * frobPow F K (l + j - 1) (ψ₂.atT.coeff (ψ₂.rank - j))]

/-- `frobPow F K 1 (xiTwoRoot ψ₂ d h l) = xiCoeff ψ₂ d h 2 l` for all $0 \le l \le M_2$
in the range $2 r_2 - 1 \le h \le 3 r_2 - 3$. -/
theorem frobPow_xiTwoRoot {θ : K} (ψ₂ : DrinfeldModule F K θ) (d : K) {h l : ℕ}
    (hr : 2 ≤ ψ₂.rank) (hh1 : ψ₂.rank + (ψ₂.rank - 1) ≤ h)
    (hh2 : h ≤ ψ₂.rank + (2 * ψ₂.rank - 3)) (hl : l ≤ explicitM ψ₂.rank h 2) :
    frobPow F K 1 (xiTwoRoot ψ₂ d h l) = xiCoeff ψ₂ d h 2 l := by
  have hh : ψ₂.rank ≤ h := by omega
  have hM : explicitM ψ₂.rank h 2 < ψ₂.rank - 1 := by rw [explicitM_def]; omega
  suffices ∀ N l, l ≤ explicitM ψ₂.rank h 2 → explicitM ψ₂.rank h 2 - l = N →
      frobPow F K 1 (xiTwoRoot ψ₂ d h l) = xiCoeff ψ₂ d h 2 l from this _ l hl rfl
  intro N; induction N using Nat.strong_induction_on with | ind N ih =>
  intro l hlM _; rcases eq_or_lt_of_le hlM with rfl | hlt
  · rw [xiTwoRoot_eq_top ψ₂ d hr hh, xiCoeff_eq_top_succ ψ₂ d hr hh le_rfl]
  · rw [xiTwoRoot_eq_mid ψ₂ d hr hh hlt, xiCoeff_eq_mid ψ₂ d hr hh (by omega) hlt (by omega)]
    simp only [show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, map_sub, map_sum, map_mul]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_; have := Finset.mem_Icc.mp hj
    rw [ih (explicitM ψ₂.rank h 2 - (l + j)) (by omega) (l + j) (by omega) rfl,
      frobPow_frobPow_of_add (by omega : 1 + (l + j - 1) = l + j)]
end XiTwoRoot

/-! ### 4. Lemma 8.2 (`lem:straszny`) -/

section Lemma82
variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

private lemma neg_rowV_mul_deltaKL {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hψ₂ : ψ₂.IsMonic) (k : ℕ) {l : ℕ} (hl : l < ψ₂.rank - 1) (ξ : K)
    (L : Type v) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] (c : L)
    (m : Fin (ψ₁.rank - 1)) :
    (-(rowV F ψ₂.rank (c ^ Nat.card F *
        Algebra.algHom F K L (frobPow F K 1 ψ₂.leadCoeff)) 0 *
        (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ k l ξ)).map
          (baseChangeAlgHom F K (Algebra.algHom F K L)))) 0 m =
      if m.1 + 1 < ψ₁.rank - 1 then 0 else
        -(C (frobPow F L (l + 1) c * Algebra.algHom F K L (frobPow F K 1 ξ)) * X ^ (k + 1)) +
          C (frobPow F L l c * Algebra.algHom F K L (ξ * (frobPow F K l θ - θ)) +
            ∑ s' ∈ Finset.Ico (l + 1) ψ₂.rank, frobPow F L s' c *
              Algebra.algHom F K L (ξ * frobPow F K l (ψ₂.atT.coeff (s' - l)))) * X ^ k := by
  set f := Algebra.algHom F K L; rw [Matrix.neg_apply, Matrix.mul_apply]
  by_cases hm : m.1 + 1 < ψ₁.rank - 1
  · simp [hm, lastColMatrix_apply]
  · simp only [hm, ↓reduceIte]; have hlc₂ : ψ₂.leadCoeff = 1 := leadCoeff_of_isMonic hψ₂
    let t₁ : FrobeniusSkewPoly F L :=
      C (frobPow F L l c * f (ξ * (frobPow F K l θ - θ))) * X ^ k
    let t₂ : FrobeniusSkewPoly F L :=
      -(C (frobPow F L (l + 1) c * f (frobPow F K 1 ξ)) * X ^ (k + 1)) +
        C (frobPow F L (l + 1) c * f (ξ * frobPow F K l (ψ₂.atT.coeff 1))) * X ^ k
    let t₃ (s' : ℕ) : FrobeniusSkewPoly F L :=
      C (frobPow F L s' c * f (ξ * frobPow F K l (ψ₂.atT.coeff (s' - l)))) * X ^ k
    have hterm (i : Fin (ψ₂.rank - 1)) :
        -(rowV F ψ₂.rank (c ^ Nat.card F * f (frobPow F K 1 ψ₂.leadCoeff)) 0 0 i *
            (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ k l ξ)).map (baseChangeAlgHom F K f) i m) =
          (if i.1 + 1 = l then t₁ else 0) + (if i.1 = l then t₂ else 0) +
            (if l < i.1 then t₃ (i.1 + 1) else 0) := by
      rw [rowV_apply, Matrix.map_apply, lastColMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd
          h hm, deltaKL_apply, hlc₂, frobPow_one, one_pow, map_one, mul_one, pow_zero, mul_one,
        ← frobPow_one, frobPow_frobPow_of_add (rfl : i.1 + 1 = i.1 + 1)]
      dsimp only [t₁, t₂, t₃]
      by_cases h1 : i.1 + 1 < l
      · simp [h1, show i.1 + 1 ≠ l by omega, show i.1 ≠ l by omega, show ¬ l < i.1 by omega]
      · simp only [h1, ↓reduceIte]; by_cases h2 : i.1 + 1 = l
        · simp only [h2, ↓reduceIte, show i.1 ≠ l by omega, show ¬ l < i.1 by omega, map_mul,
            map_pow, baseChangeAlgHom_C, baseChangeAlgHom_X, ← mul_assoc, ← C_mul, add_zero]
          rw [← neg_sub (frobPow F K l θ) θ, map_neg f, mul_neg, C_neg, neg_mul, neg_neg]
        · simp only [h2, ↓reduceIte]; by_cases h3 : i.1 = l
          · simp only [h3, ↓reduceIte, show ¬ l < l by omega, map_sub, map_mul, map_pow,
              baseChangeAlgHom_C, baseChangeAlgHom_X, mul_sub, ← mul_assoc, ← C_mul, zero_add,
              add_zero]; abel
          · simp only [h3, show l < i.1 by omega, ↓reduceIte, map_neg, map_mul, map_pow,
              baseChangeAlgHom_C, baseChangeAlgHom_X, mul_neg, ← mul_assoc, ← C_mul, zero_add]
            rw [neg_mul, neg_neg]
    have hs1 : (∑ i : Fin (ψ₂.rank - 1), if i.1 + 1 = l then t₁ else 0) = t₁ := by
      by_cases hl0 : l = 0; · subst hl0; simp [t₁]
      · rw [Finset.sum_eq_single ⟨l - 1, by omega⟩ (fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦
          absurd (Fin.ext (by dsimp; omega)) hi) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp [show l - 1 + 1 = l by omega]
    have hs2 : (∑ i : Fin (ψ₂.rank - 1), if i.1 = l then t₂ else 0) = t₂ := by
      rw [Finset.sum_eq_single ⟨l, hl⟩ (fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (Fin.ext h) hi) (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp
    have hs3 : (∑ i : Fin (ψ₂.rank - 1), if l < i.1 then t₃ (i.1 + 1) else 0) =
        ∑ s' ∈ Finset.Ico (l + 2) ψ₂.rank, t₃ s' := by
      rw [← Finset.sum_filter]; exact Finset.sum_bij (fun i _ ↦ i.1 + 1)
        (fun i hi ↦ Finset.mem_Ico.mpr (by simp only [Finset.mem_filter] at hi; omega))
        (fun _ _ _ _ h ↦ Fin.ext (by omega))
        (fun s' hs' ↦ ⟨⟨s' - 1, by simp only [Finset.mem_Ico] at hs'; omega⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hs' ⊢
          omega, by simp only [Finset.mem_Ico] at hs'; dsimp; omega⟩) (fun _ _ ↦ rfl)
    rw [← Finset.sum_neg_distrib]; simp_rw [hterm, Finset.sum_add_distrib]
    rw [hs1, hs2, hs3]; dsimp only [t₁, t₂, t₃]
    rw [show ∀ a b c' d : FrobeniusSkewPoly F L, a + (-b + c') + d = -b + (a + (c' + d)) from
      fun _ _ _ _ ↦ by abel, Finset.sum_eq_sum_Ico_succ_bot (by omega : l + 1 < ψ₂.rank),
      show l + 1 - l = 1 by omega, show l + 1 + 1 = l + 2 by omega]
    simp only [C_add, map_sum, Finset.sum_mul, add_mul]

/-- Exact double-dual formula for $\Delta_{1,l}(\xi)$ when $l < \mathrm{rk}\,\psi_2 - 1$
(`DDC.tex:1548-1549`). -/
theorem dblDualBideriv_deltaKL_one {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hψ₁ : ψ₁.IsMonic) (hψ₂ : ψ₂.IsMonic) (hr₂ : 2 ≤ ψ₂.rank) (hr : ψ₂.rank < ψ₁.rank)
    {l : ℕ} (hl : l < ψ₂.rank - 1) (ξ : K) :
    dblDualBideriv ψ₁ ψ₂ (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 1 l ξ)) =
      C (ξ * (frobPow F K l θ - θ)) * X ^ l +
        (∑ s' ∈ Finset.Ico (l + 1) ψ₂.rank,
          C (ξ * frobPow F K l (ψ₂.atT.coeff (s' - l))) * X ^ s') -
        ∑ i ∈ Finset.Icc 1 ψ₁.rank,
          C (ψ₁.atT.coeff i * frobPow F K i ξ) * X ^ (i + l) := by
  have hr₁ : 2 ≤ ψ₁.rank := by omega
  refine ((dblDualBideriv_unique_of_inner ψ₁ ψ₂ hr₁ hr₂ _ (diffConst_lastColMatrix ψ₁ ψ₂ _
    fun i ↦ diffConst_deltaKL ψ₂ le_rfl l ξ i 0) _).mpr fun L _ _ _ _ c ↦ ?_).symm
  let f := Algebra.algHom F K L; let μ : L := -(frobPow F L (l + 1) c * f (frobPow F K 1 ξ))
  refine ⟨rowV F ψ₁.rank μ 0, Matrix.ext fun i m ↦ ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have hrowW := baseChange_innerBideriv_rowW ψ₁ hr₁ f (l := 0) (by omega) μ 0 m
  rw [show rowW F ψ₁.rank 0 μ 0 = rowV F ψ₁.rank μ 0 from Matrix.ext fun _ _ ↦ by simp] at hrowW
  rw [hrowW, Matrix.sub_apply, neg_rowV_mul_deltaKL ψ₁ ψ₂ hψ₂ 1 hl ξ L c m, Matrix.of_apply]
  have hlc₁ : ψ₁.leadCoeff = 1 := leadCoeff_of_isMonic hψ₁
  by_cases hm : m.1 + 1 < ψ₁.rank - 1
  · simp [hm, show ¬ m.1 + 1 < 0 by omega]
  · simp only [hm, ↓reduceIte, show ¬ m.1 + 1 < 0 by omega, show m.1 + 1 ≠ 0 by omega,
      frobPow_zero, sub_self, zero_mul, map_zero, C.map_zero, zero_mul, zero_sub, zero_add,
      hlc₁, div_one, map_one, Nat.sub_zero, pow_zero, pow_one]
    have hμj : (∑ j ∈ Finset.Icc 1 ψ₁.rank,
        frobPow F L (j + l) c * f (ψ₁.atT.coeff j * frobPow F K j ξ)) =
        -(∑ j ∈ Finset.Icc 1 ψ₁.rank, f (ψ₁.atT.coeff j) * frobPow F L (j - 1) μ) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 := (Finset.mem_Icc.mp hj).1; dsimp only [μ]
      rw [map_neg, mul_neg, map_mul (frobPow F L (j - 1)),
        frobPow_frobPow_of_add (by omega : j - 1 + (l + 1) = j + l), algHom_frobPow,
        frobPow_frobPow_of_add (by omega : j - 1 + 1 = j), map_mul f, algHom_frobPow, neg_neg]
      ring
    simp only [map_sub (evalLinearHom F K L), map_add (evalLinearHom F K L),
      map_sum (evalLinearHom F K L), LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.sum_apply, evalLinearHom_C_mul_X_pow]
    rw [hμj, show (1 + 1 : ℕ) = 2 from rfl]
    dsimp only [f, μ]; simp only [C_add, C_sub, C_neg, add_mul, sub_mul, neg_mul]; abel

/-- Lemma 8.2 (`lem:straszny`) part `(i)` and first assertion of `(ii)`: exact congruence
identity modulo $\mathrm{Der}_{\mathrm{in}}(\psi_2, \psi_1)$ for $\Delta_{1,l}^\vee$ when
$l < \mathrm{rk}\,\psi_2 - 1$. -/
theorem lem_straszny_one {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hψ₁ : ψ₁.IsMonic) (hψ₂ : ψ₂.IsMonic) (hr₂ : 2 ≤ ψ₂.rank) (hr : ψ₂.rank < ψ₁.rank)
    {l : ℕ} (hl : l < ψ₂.rank - 1) (ξ : K) :
    dblDualBideriv ψ₁ ψ₂ (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 1 l ξ)) -
        (-∑ j ∈ Finset.range (l + 1),
          C (ξ * frobPow F K l (ψ₂.atT.coeff (ψ₂.rank - l + j))) * X ^ (ψ₂.rank + j)) =
      (C ξ * X ^ l) * ψ₂.atT - ψ₁.atT * (C ξ * X ^ l) := by
  rw [dblDualBideriv_deltaKL_one ψ₁ ψ₂ hψ₁ hψ₂ hr₂ hr hl ξ, sub_neg_eq_add]
  have hmul₂ : (C ξ * X ^ l) * ψ₂.atT = C (ξ * frobPow F K l θ) * X ^ l +
      (∑ s' ∈ Finset.Ico (l + 1) ψ₂.rank,
        C (ξ * frobPow F K l (ψ₂.atT.coeff (s' - l))) * X ^ s') +
      ∑ j ∈ Finset.range (l + 1),
        C (ξ * frobPow F K l (ψ₂.atT.coeff (ψ₂.rank - l + j))) * X ^ (ψ₂.rank + j) := by
    conv_lhs => rw [drinfeld_atT_sum_Icc ψ₂]
    rw [mul_add, Finset.mul_sum, mul_assoc, tau_pow_mul_C, ← mul_assoc, ← C_mul, add_assoc]
    congr 1; simp_rw [C_mul_X_pow_mul_C_mul_X_pow (L := K) ξ _ l _]
    rw [sum_Icc_split_Ico (by omega : l < ψ₂.rank)]; congr 1
    · refine Finset.sum_congr rfl fun s hs ↦ ?_; have := (Finset.mem_Ico.mp hs).1
      rw [Nat.add_sub_of_le (by omega)]
    · exact Finset.sum_bij (fun k _ ↦ k - (ψ₂.rank - l))
        (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; simp; omega)
        (fun a ha b hb _ ↦ by simp only [Finset.mem_Icc] at ha hb; omega)
        (fun j hj ↦ ⟨ψ₂.rank - l + j, by simp only [Finset.mem_range] at hj ⊢; simp; omega⟩)
        (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; rw [show ψ₂.rank - l + (k -
          (ψ₂.rank - l)) = k by omega, show ψ₂.rank + (k - (ψ₂.rank - l)) = l + k by omega])
  have hmul₁ : ψ₁.atT * (C ξ * X ^ l) = C (ξ * θ) * X ^ l +
      ∑ i ∈ Finset.Icc 1 ψ₁.rank, C (ψ₁.atT.coeff i * frobPow F K i ξ) * X ^ (i + l) := by
    conv_lhs => rw [drinfeld_atT_sum_Icc ψ₁]
    rw [add_mul, Finset.sum_mul, ← mul_assoc, ← C_mul, mul_comm θ ξ]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ C_mul_X_pow_mul_C_mul_X_pow (L := K) _ ξ i l
  rw [hmul₂, hmul₁, show C (ξ * (frobPow F K l θ - θ)) * (X : FrobeniusSkewPoly F K) ^ l =
    C (ξ * frobPow F K l θ) * X ^ l - C (ξ * θ) * X ^ l by simp [mul_sub, sub_mul]]; abel

/-- Corollary of Lemma 8.2 `(i)` (`InDerIn` form for $\Delta_{1,l}^\vee$,
$l < \mathrm{rk}\,\psi_2 - 1$). -/
theorem inDerIn_dblDualBideriv_deltaKL_one {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hψ₁ : ψ₁.IsMonic) (hψ₂ : ψ₂.IsMonic) (hr₂ : 2 ≤ ψ₂.rank) (hr : ψ₂.rank < ψ₁.rank)
    {l : ℕ} (hl : l < ψ₂.rank - 1) (ξ : K) :
    InDerIn ψ₁ ψ₂ (dblDualBideriv ψ₁ ψ₂ (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 1 l ξ)) -
      (-∑ j ∈ Finset.range (l + 1),
        C (ξ * frobPow F K l (ψ₂.atT.coeff (ψ₂.rank - l + j))) * X ^ (ψ₂.rank + j))) :=
  (inDerIn_iff ψ₁ ψ₂ _).mpr ⟨C ξ * X ^ l, lem_straszny_one ψ₁ ψ₂ hψ₁ hψ₂ hr₂ hr hl ξ⟩

/-- Lemma 8.2 (`lem:straszny`) middle assertion of `(ii)`: exact value of
$\Delta_{1, r_2 - 1}^\vee$. -/
theorem dblDualBideriv_deltaKL_one_last {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (_hψ₁ : ψ₁.IsMonic) (hψ₂ : ψ₂.IsMonic) (hr₂ : 2 ≤ ψ₂.rank) (hr : ψ₂.rank < ψ₁.rank)
    (ξ : K) :
    dblDualBideriv ψ₁ ψ₂ (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 1 (ψ₂.rank - 1) ξ)) =
      C (ξ * (frobPow F K (ψ₂.rank - 1) θ - θ)) * X ^ (ψ₂.rank - 1) := by
  have hr₁ : 2 ≤ ψ₁.rank := by omega
  refine ((dblDualBideriv_unique_of_inner ψ₁ ψ₂ hr₁ hr₂ _ (diffConst_lastColMatrix ψ₁ ψ₂ _ fun i ↦
    diffConst_deltaKL ψ₂ le_rfl (ψ₂.rank - 1) ξ i 0) _).mpr fun L _ _ _ _ c ↦ ⟨0, ?_⟩).symm
  rw [Matrix.zero_mul, Matrix.mul_zero, sub_zero]; let f := Algebra.algHom F K L
  have hlc₂ : ψ₂.leadCoeff = 1 := leadCoeff_of_isMonic hψ₂
  refine Matrix.ext fun i m ↦ ?_; obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.zero_apply, Matrix.of_apply]
  by_cases hm : m.1 + 1 < ψ₁.rank - 1
  · have hz (r : Fin (ψ₂.rank - 1)) : (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 1 (ψ₂.rank - 1) ξ)).map
        (baseChangeAlgHom F K f) r m = 0 := by simp [lastColMatrix_apply, hm]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), sub_zero,
      Finset.sum_eq_zero fun r _ ↦ by rw [hz r, mul_zero], neg_zero]
  · simp only [hm, ↓reduceIte]; let r₀ : Fin (ψ₂.rank - 1) := ⟨ψ₂.rank - 2, by omega⟩
    rw [show (∑ r : Fin (ψ₂.rank - 1), rowV F ψ₂.rank (c ^ Nat.card F *
        f (frobPow F K 1 ψ₂.leadCoeff)) 0 0 r * (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 1
          (ψ₂.rank - 1) ξ)).map (baseChangeAlgHom F K f) r m) = -(C (frobPow F L (ψ₂.rank - 1) c *
          f (ξ * (frobPow F K (ψ₂.rank - 1) θ - θ))) * X) by
      rw [Finset.sum_eq_single r₀ (fun r _ hne ↦ by
          have hrlt : r.1 + 1 < ψ₂.rank - 1 := by
            have := r.isLt; have : r.1 ≠ ψ₂.rank - 2 := fun h ↦ hne (Fin.ext h); omega
          rw [Matrix.map_apply]; simp only [lastColMatrix_apply, hm, ↓reduceIte, deltaKL_apply,
            hrlt, ↓reduceIte, map_zero, mul_zero]) (fun h ↦ False.elim (h (Finset.mem_univ r₀))),
        rowV_apply, Matrix.map_apply]
      simp only [lastColMatrix_apply, hm, ↓reduceIte, deltaKL_apply, hlc₂, map_one, mul_one,
        pow_zero, ← frobPow_one, frobPow_frobPow_of_add (rfl : r₀.1 + 1 = r₀.1 + 1),
        show r₀.1 + 1 = ψ₂.rank - 1 by dsimp [r₀]; omega, lt_self_iff_false, ↓reduceIte, map_mul,
        baseChangeAlgHom_C, baseChangeAlgHom_X, pow_one, ← mul_assoc, ← C_mul]
      rw [← neg_sub (frobPow F K (ψ₂.rank - 1) θ) θ, map_neg f, mul_neg, C_neg, neg_mul],
      evalLinearHom_C_mul_X_pow]; simp [f]

private lemma telescoping_frobDiff_sum {L : Type w} [Field L] [Algebra F L] (y : L) (n j : ℕ) :
    (∑ k ∈ Finset.Icc 1 n,
      if k < j then frobPow F L (j - k) y - frobPow F L (j - k - 1) y else 0) =
      if j = 0 then 0 else if n < j then frobPow F L (j - 1) y - frobPow F L (j - 1 - n) y
      else frobPow F L (j - 1) y - y := by
  induction n with
  | zero => simp only [Finset.Icc_eq_empty_of_lt Nat.one_pos, Finset.sum_empty, Nat.sub_zero,
      sub_self]; split_ifs <;> first | rfl | omega
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih]; rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · rcases lt_trichotomy (n + 1) j with hlt | rfl | _
      · simp only [hj0, ↓reduceIte, show n < j by omega, hlt, show j - 1 - n = j - (n + 1) by
          omega, show j - (n + 1) - 1 = j - 1 - (n + 1) by omega]; abel
      · simp [show n < n + 1 by omega, frobPow_zero]
      · simp [hj0, show ¬ n < j by omega, show ¬ n + 1 < j by omega]

private lemma telescoping_double_sum {L : Type w} [Field L] [Algebra F L]
    (r₁ : ℕ) (hr₁ : 2 ≤ r₁) (g : ℕ → L) (y : L) :
    (∑ k ∈ Finset.Icc 1 (r₁ - 2), ∑ j ∈ Finset.Icc (k + 1) r₁,
        g j * (frobPow F L (j - k) y - frobPow F L (j - k - 1) y)) +
      g r₁ * (frobPow F L 1 y - y) =
      ∑ i ∈ Finset.Icc 1 r₁, g i * (frobPow F L (i - 1) y - y) := by
  have h1 (k : ℕ) (hk : k ∈ Finset.Icc 1 (r₁ - 2)) :
      (∑ j ∈ Finset.Icc (k + 1) r₁,
        g j * (frobPow F L (j - k) y - frobPow F L (j - k - 1) y)) =
      ∑ j ∈ Finset.Icc 1 r₁,
        if k < j then g j * (frobPow F L (j - k) y - frobPow F L (j - k - 1) y) else 0 := by
    have := Finset.mem_Icc.mp hk
    rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext j; simp; omega) fun _ _ ↦ rfl
  have hpull (j k : ℕ) : (if k < j then g j * (frobPow F L (j - k) y -
      frobPow F L (j - k - 1) y) else 0) = g j * (if k < j then
        frobPow F L (j - k) y - frobPow F L (j - k - 1) y else 0) := by split_ifs <;> simp
  have hsplit (f : ℕ → L) :
      ∑ j ∈ Finset.Icc 1 r₁, f j = (∑ j ∈ Finset.Icc 1 (r₁ - 1), f j) + f r₁ := by
    have h := Finset.sum_Icc_succ_top (f := f) (by omega : 1 ≤ (r₁ - 1) + 1)
    rwa [Nat.sub_add_cancel (by omega)] at h
  have hinner (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ r₁ - 1) :
      (∑ k ∈ Finset.Icc 1 (r₁ - 2), if k < j then
        g j * (frobPow F L (j - k) y - frobPow F L (j - k - 1) y) else 0) =
      g j * (frobPow F L (j - 1) y - y) := by
    simp_rw [hpull, ← Finset.mul_sum, telescoping_frobDiff_sum y (r₁ - 2) j]
    by_cases hlt : r₁ - 2 < j
    · simp [show j ≠ 0 by omega, hlt, show j - 1 - (r₁ - 2) = 0 by omega, frobPow_zero]
    · simp [show j ≠ 0 by omega, hlt]
  have htop : (∑ k ∈ Finset.Icc 1 (r₁ - 2), if k < r₁ then
      g r₁ * (frobPow F L (r₁ - k) y - frobPow F L (r₁ - k - 1) y) else 0) =
      g r₁ * (frobPow F L (r₁ - 1) y - frobPow F L 1 y) := by
    simp_rw [hpull, ← Finset.mul_sum, telescoping_frobDiff_sum y (r₁ - 2) r₁]
    simp [show r₁ ≠ 0 by omega, show r₁ - 2 < r₁ by omega, show r₁ - 1 - (r₁ - 2) = 1 by omega]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, hsplit, hsplit,
    Finset.sum_congr rfl fun j hj ↦ hinner j (Finset.mem_Icc.mp hj).1
      (Finset.mem_Icc.mp hj).2, htop]; ring

/-- Exact double-dual formula for $\Delta_{2,l}(\xi)$ when $l < \mathrm{rk}\,\psi_2 - 1$
(`DDC.tex:1663-1666`). -/
theorem dblDualBideriv_deltaKL_two {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hψ₁ : ψ₁.IsMonic) (hψ₂ : ψ₂.IsMonic) (hr₂ : 2 ≤ ψ₂.rank) (hr : ψ₂.rank < ψ₁.rank)
    {l : ℕ} (hl : l < ψ₂.rank - 1) (ξ : K) :
    dblDualBideriv ψ₁ ψ₂ (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 2 l ξ)) =
      (∑ i ∈ Finset.Icc 1 ψ₁.rank, ∑ s ∈ Finset.Ico (l + 1) ψ₂.rank,
        C (ψ₁.atT.coeff i * frobPow F K (i - 1) ξ *
          frobPow F K (l + i - 1) (ψ₂.atT.coeff (s - l))) * X ^ (s + i - 1)) +
      (∑ i ∈ Finset.Icc 1 ψ₁.rank,
        C (ψ₁.atT.coeff i * frobPow F K (i - 1) ξ *
          (frobPow F K (l + i - 1) θ - θ)) * X ^ (l + i - 1)) -
      ∑ i ∈ Finset.Icc 1 ψ₁.rank, ∑ j ∈ Finset.Icc 1 ψ₁.rank,
        C (ψ₁.atT.coeff i * frobPow F K i (ψ₁.atT.coeff j) *
          frobPow F K (j + i - 1) ξ) * X ^ (l + j + i - 1) := by
  have hr₁ : 2 ≤ ψ₁.rank := by omega
  refine ((dblDualBideriv_unique_of_inner ψ₁ ψ₂ hr₁ hr₂ _ (diffConst_lastColMatrix ψ₁ ψ₂ _
    fun i ↦ diffConst_deltaKL ψ₂ (by omega) l ξ i 0) _).mpr fun L _ _ _ _ c ↦ ?_).symm
  let f := Algebra.algHom F K L; let μ : L := -(frobPow F L (l + 1) c * f (frobPow F K 1 ξ))
  let U₁ := rowV F ψ₁.rank μ 1
  let μk : ℕ → L := fun k ↦ f (frobPow F K 1 θ - θ) * frobPow F L (l + k) c * f (frobPow F K k ξ)
  let U₂ := ∑ k ∈ Finset.Icc 1 (ψ₁.rank - 2), rowW F ψ₁.rank k (μk k) 0
  let A₀ : L := frobPow F L l c * f (ξ * (frobPow F K l θ - θ)) + ∑ s' ∈ Finset.Ico (l + 1)
    ψ₂.rank, frobPow F L s' c * f (ξ * frobPow F K l (ψ₂.atT.coeff (s' - l)))
  let B₀ : L := ∑ j ∈ Finset.Icc 1 ψ₁.rank,
    f (frobPow F K 1 (ψ₁.atT.coeff j)) * frobPow F L (l + j) c * f (frobPow F K j ξ)
  let A : L := A₀ - B₀; let U₃ := rowV F ψ₁.rank A 0
  have hlc₁ : ψ₁.leadCoeff = 1 := leadCoeff_of_isMonic hψ₁
  refine ⟨U₁ + U₂ + U₃, Matrix.ext fun i m ↦ ?_⟩; obtain rfl : i = 0 := Subsingleton.elim _ _
  let M := ((dualDrinfeld ψ₁).baseChange f).atT
  let CL := (carlitzTModule F L (f θ)).toTModule.atT
  have hU1 := baseChange_innerBideriv_rowW ψ₁ hr₁ f (l := 0) (by omega) μ 1 m
  have hU3 := baseChange_innerBideriv_rowW ψ₁ hr₁ f (l := 0) (by omega) A 0 m
  rw [show rowW F ψ₁.rank 0 μ 1 = U₁ from Matrix.ext fun _ _ ↦ by simp [U₁]] at hU1
  rw [show rowW F ψ₁.rank 0 A 0 = U₃ from Matrix.ext fun _ _ ↦ by simp [U₃]] at hU3
  rw [show ((U₁ + U₂ + U₃) * M - CL * (U₁ + U₂ + U₃)) 0 m = (U₁ * M - CL * U₁) 0 m +
      (∑ k ∈ Finset.Icc 1 (ψ₁.rank - 2),
        (rowW F ψ₁.rank k (μk k) 0 * M - CL * rowW F ψ₁.rank k (μk k) 0) 0 m) +
      (U₃ * M - CL * U₃) 0 m by
    simp only [U₂, Matrix.sum_mul, Matrix.mul_sum, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Finset.sum_sub_distrib]; abel,
    hU1, hU3, Matrix.sub_apply, neg_rowV_mul_deltaKL ψ₁ ψ₂ hψ₂ 2 hl ξ L c m, Matrix.of_apply]
  by_cases hm : m.1 + 1 < ψ₁.rank - 1
  · have hW : ∀ k ∈ Finset.Icc 1 (ψ₁.rank - 2),
        (rowW F ψ₁.rank k (μk k) 0 * M - CL * rowW F ψ₁.rank k (μk k) 0) 0 m =
          if m.1 + 1 = k then C (μk k) * X else 0 := fun k hk ↦ by
      have hk' := Finset.mem_Icc.mp hk
      rw [baseChange_innerBideriv_rowW ψ₁ hr₁ f (l := k) (by omega) (μk k) 0 m]
      simp only [hm, ↓reduceIte, frobPow_zero, sub_self, zero_mul, map_zero, C.map_zero,
        zero_mul, zero_add]; split_ifs <;> first | omega | simp [pow_one]
    rw [Finset.sum_congr rfl hW, Finset.sum_eq_single (m.1 + 1)
        (fun k _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm)
        (fun hnot ↦ False.elim (hnot (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 m.1, by omega⟩)))]
    simp only [hm, ↓reduceIte, show ¬ m.1 + 1 < 0 by omega, show m.1 + 1 ≠ 0 by omega,
      frobPow_zero, sub_self, zero_mul, map_zero, C.map_zero, zero_mul, Nat.sub_zero, pow_one]
    rw [show f (frobPow F K 1 θ - θ) * frobPow F L m.1 μ = -μk (m.1 + 1) by
      dsimp [f, μ, μk]; rw [map_neg, map_mul (frobPow F L m.1),
        frobPow_frobPow_of_add (by omega : m.1 + (l + 1) = l + (m.1 + 1)), algHom_frobPow,
        frobPow_frobPow_of_add (rfl : m.1 + 1 = m.1 + 1), algHom_frobPow L (m.1 + 1) ξ]; ring,
      C_neg, neg_mul, add_zero, neg_add_cancel]
  · simp only [hm, ↓reduceIte, show ¬ m.1 + 1 < 0 by omega, show m.1 + 1 ≠ 0 by omega, hlc₁,
      frobPow_zero, map_one, div_one, sub_self, zero_mul, map_zero, C.map_zero, zero_mul,
      zero_sub, zero_add, Nat.sub_zero, pow_zero, pow_one]
    have hU1_x2 : (∑ j ∈ Finset.Icc 1 ψ₁.rank,
        f (frobPow F K 1 (ψ₁.atT.coeff j)) * frobPow F L (j - 1) μ) = -B₀ := by
      dsimp [f, B₀]; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 := (Finset.mem_Icc.mp hj).1; dsimp [μ]
      rw [map_neg, map_mul (frobPow F L (j - 1)), algHom_frobPow L 1 ξ,
        frobPow_frobPow_of_add (by omega : j - 1 + (l + 1) = l + j),
        frobPow_frobPow_of_add (by omega : j - 1 + 1 = j), algHom_frobPow L j ξ]; ring
    have hW_k : ∀ k ∈ Finset.Icc 1 (ψ₁.rank - 2),
        (rowW F ψ₁.rank k (μk k) 0 * M - CL * rowW F ψ₁.rank k (μk k) 0) 0 m =
          -(C (∑ j ∈ Finset.Icc (k + 1) ψ₁.rank,
            (f (ψ₁.atT.coeff j) * frobPow F L (l + j - 1) c * f (frobPow F K (j - 1) ξ)) *
              (frobPow F L (j - k) (f θ) - frobPow F L (j - k - 1) (f θ))) * X) := fun k hk ↦ by
      have hk' := Finset.mem_Icc.mp hk
      rw [baseChange_innerBideriv_rowW ψ₁ hr₁ f (l := k) (by omega) (μk k) 0 m]
      simp only [hm, show ¬ m.1 + 1 < k by omega, show m.1 + 1 ≠ k by omega, show k ≠ 0 by omega,
        ↓reduceIte, frobPow_zero, sub_self, zero_mul, map_zero, C.map_zero, zero_mul, zero_sub,
        add_zero, hlc₁, div_one, zero_add, pow_one]
      congr 3; refine Finset.sum_congr rfl fun j hj ↦ ?_; have hj' := Finset.mem_Icc.mp hj
      dsimp [f, μk]; rw [map_mul (frobPow F L (j - k - 1)), map_mul (frobPow F L _),
        algHom_frobPow, algHom_frobPow, map_sub, algHom_frobPow, map_sub (frobPow F L _),
        frobPow_frobPow_of_add (by omega : j - k - 1 + 1 = j - k),
        frobPow_frobPow_of_add (by omega : j - k - 1 + (l + k) = l + j - 1),
        frobPow_frobPow_of_add (by omega : j - k - 1 + k = j - 1)]; ring
    have hW_sum : (C (f (frobPow F K 1 θ - θ) * frobPow F L (ψ₁.rank - 2) μ) * X +
        ∑ k ∈ Finset.Icc 1 (ψ₁.rank - 2),
          (rowW F ψ₁.rank k (μk k) 0 * M - CL * rowW F ψ₁.rank k (μk k) 0) 0 m) =
        -(C (∑ i ∈ Finset.Icc 1 ψ₁.rank, f (ψ₁.atT.coeff i) * frobPow F L (l + i - 1) c *
          f (frobPow F K (i - 1) ξ) * (frobPow F L (i - 1) (f θ) - f θ)) * X) := by
      rw [show f (frobPow F K 1 θ - θ) * frobPow F L (ψ₁.rank - 2) μ =
          -(f (ψ₁.atT.coeff ψ₁.rank) * frobPow F L (l + ψ₁.rank - 1) c *
            f (frobPow F K (ψ₁.rank - 1) ξ) * (frobPow F L 1 (f θ) - f θ)) by
          dsimp [f, μ]; rw [coeff_rank_of_isMonic hψ₁, map_one, one_mul, map_neg,
            map_mul (frobPow F L (ψ₁.rank - 2)),
            frobPow_frobPow_of_add (by omega : ψ₁.rank - 2 + (l + 1) = l + ψ₁.rank - 1),
            algHom_frobPow, frobPow_frobPow_of_add (by omega : ψ₁.rank - 2 + 1 = ψ₁.rank - 1),
            map_sub, algHom_frobPow, algHom_frobPow L (ψ₁.rank - 1) ξ]; ring,
        Finset.sum_congr rfl hW_k, C_neg, neg_mul, Finset.sum_neg_distrib,
        ← Finset.sum_mul, ← map_sum, ← neg_add, ← add_mul, ← C_add, add_comm,
        telescoping_double_sum (F := F) (L := L) ψ₁.rank hr₁ _ (f θ)]
    have hterm : ∀ i ∈ Finset.Icc 1 ψ₁.rank, f (ψ₁.atT.coeff i) * frobPow F L (i - 1) (A₀ - B₀) =
        f (ψ₁.atT.coeff i) * frobPow F L (l + i - 1) c * f (frobPow F K (i - 1) ξ) *
          (frobPow F L (l + i - 1) (f θ) - frobPow F L (i - 1) (f θ)) +
        (∑ s ∈ Finset.Ico (l + 1) ψ₂.rank, frobPow F L (s + i - 1) c * f (ψ₁.atT.coeff i *
          frobPow F K (i - 1) ξ * frobPow F K (l + i - 1) (ψ₂.atT.coeff (s - l)))) -
        ∑ j ∈ Finset.Icc 1 ψ₁.rank, frobPow F L (l + j + i - 1) c * f (ψ₁.atT.coeff i *
          frobPow F K i (ψ₁.atT.coeff j) * frobPow F K (j + i - 1) ξ) := fun i hi ↦ by
      have hi1 := (Finset.mem_Icc.mp hi).1; dsimp only [A₀, B₀, f]
      conv_lhs => simp only [map_sub, map_add, map_sum, map_mul, mul_sub, mul_add, Finset.mul_sum]
      refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · rw [frobPow_frobPow_of_add (by omega : i - 1 + l = l + i - 1), algHom_frobPow,
          algHom_frobPow, frobPow_frobPow_of_add (by omega : i - 1 + l = l + i - 1)]; ring
      · refine Finset.sum_congr rfl fun s hs ↦ ?_; have hs1 := (Finset.mem_Ico.mp hs).1
        simp only [map_mul, algHom_frobPow, frobPow_frobPow_of_add (by omega : i - 1 + s =
          s + i - 1), frobPow_frobPow_of_add (by omega : i - 1 + l = l + i - 1)]; ring
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [map_mul, algHom_frobPow, frobPow_frobPow_of_add (by omega : i - 1 + 1 = i),
          frobPow_frobPow_of_add (by omega : i - 1 + (l + j) = l + j + i - 1),
          frobPow_frobPow_of_add (by omega : i - 1 + j = j + i - 1)]; ring
    have htheta : (∑ i ∈ Finset.Icc 1 ψ₁.rank, f (ψ₁.atT.coeff i) * frobPow F L (l + i - 1) c *
        f (frobPow F K (i - 1) ξ) * (frobPow F L (i - 1) (f θ) - f θ)) +
        ∑ i ∈ Finset.Icc 1 ψ₁.rank, f (ψ₁.atT.coeff i) * frobPow F L (l + i - 1) c *
          f (frobPow F K (i - 1) ξ) * (frobPow F L (l + i - 1) (f θ) -
            frobPow F L (i - 1) (f θ)) =
        ∑ i ∈ Finset.Icc 1 ψ₁.rank, frobPow F L (l + i - 1) c *
          f (ψ₁.atT.coeff i * frobPow F K (i - 1) ξ * (frobPow F K (l + i - 1) θ - θ)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [f]; simp only [map_mul, map_sub, algHom_frobPow]; ring
    rw [show ∀ a b c' d e g : FrobeniusSkewPoly F L, ((a - b + c') + d + (-e + g)) =
        (a + d) + (c' + g) - (b + e) from fun _ _ _ _ _ _ ↦ by abel, hW_sum, hU1_x2,
      show (2 + 1 : ℕ) = 3 from rfl, show (1 + 1 : ℕ) = 2 from rfl]
    simp only [map_sub (evalLinearHom F K L), map_add (evalLinearHom F K L),
      map_sum (evalLinearHom F K L), LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.sum_apply, evalLinearHom_C_mul_X_pow]
    dsimp only [A]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← htheta]
    dsimp only [f, μ, A₀, B₀]; simp only [C_add, C_sub, C_neg, add_mul, sub_mul, neg_mul]; abel

/-- Lemma 8.2 (`lem:straszny`) last bullet of `(ii)`: exact congruence identity modulo
$\mathrm{Der}_{\mathrm{in}}(\psi_2, \psi_1)$ for $\Delta_{2,l}^\vee$ when
$l < \mathrm{rk}\,\psi_2 - 1$, given any $q$-th root $\xi_{\mathrm{root}}$ of $\xi$. -/
theorem lem_straszny_two {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hψ₁ : ψ₁.IsMonic) (hψ₂ : ψ₂.IsMonic) (hr₂ : 2 ≤ ψ₂.rank) (hr : ψ₂.rank < ψ₁.rank)
    {l : ℕ} (hl : l < ψ₂.rank - 1) (ξ ξroot : K) (hroot : frobPow F K 1 ξroot = ξ) :
    let V : FrobeniusSkewPoly F K :=
      C ξroot * ∑ j ∈ Finset.Icc (ψ₂.rank - l) ψ₂.rank,
        C (if j = ψ₂.rank then 1 else frobPow F K (l - 1) (ψ₂.atT.coeff j)) * X ^ (j + l - 1)
    let U : FrobeniusSkewPoly F K :=
      ∑ i ∈ Finset.Icc 1 ψ₁.rank, C (ψ₁.atT.coeff i * frobPow F K (i - 1) ξ) * X ^ (l + i - 1)
    dblDualBideriv ψ₁ ψ₂ (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 2 l ξ)) - (-(V * ψ₂.atT - C θ * V)) =
      (U + V) * ψ₂.atT - ψ₁.atT * (U + V) := by
  intro V U; rw [dblDualBideriv_deltaKL_two ψ₁ ψ₂ hψ₁ hψ₂ hr₂ hr hl ξ]
  have hcr₂ : ψ₂.atT.coeff ψ₂.rank = 1 := coeff_rank_of_isMonic hψ₂
  have hV_exp : (ψ₁.atT - C θ) * V = ∑ i ∈ Finset.Icc 1 ψ₁.rank,
      ∑ k ∈ Finset.Icc (ψ₂.rank - l) ψ₂.rank, C (ψ₁.atT.coeff i * frobPow F K (i - 1) ξ *
        frobPow F K (l + i - 1) (ψ₂.atT.coeff k)) * X ^ (k + (l + i - 1)) := by
    rw [show ψ₁.atT - C θ = ∑ i ∈ Finset.Icc 1 ψ₁.rank, C (ψ₁.atT.coeff i) * X ^ i by
      conv_lhs => rw [drinfeld_atT_sum_Icc ψ₁]; abel, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_; have hi1 := (Finset.mem_Icc.mp hi).1
    dsimp [V]; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk
    rw [← mul_assoc (C ξroot), ← C_mul, C_mul_X_pow_mul_C_mul_X_pow (L := K) _ _ i (k + l - 1),
      map_mul (frobPow F K i), show frobPow F K i ξroot = frobPow F K (i - 1) ξ by
        rw [← hroot, frobPow_frobPow_of_add (by omega : (i - 1) + 1 = i)],
      show frobPow F K i (if k = ψ₂.rank then 1 else frobPow F K (l - 1) (ψ₂.atT.coeff k)) =
        frobPow F K (l + i - 1) (ψ₂.atT.coeff k) by
        by_cases hkr : k = ψ₂.rank; · simp [hkr, hcr₂]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkr,
            frobPow_frobPow_of_add (by omega : i + (l - 1) = l + i - 1)],
      mul_assoc, show i + (k + l - 1) = k + (l + i - 1) by omega]
  have hU_mul₂ : U * ψ₂.atT = (∑ i ∈ Finset.Icc 1 ψ₁.rank,
        C (ψ₁.atT.coeff i * frobPow F K (i - 1) ξ * frobPow F K (l + i - 1) θ) *
          X ^ (l + i - 1)) +
      (∑ i ∈ Finset.Icc 1 ψ₁.rank, ∑ s ∈ Finset.Ico (l + 1) ψ₂.rank,
        C (ψ₁.atT.coeff i * frobPow F K (i - 1) ξ *
          frobPow F K (l + i - 1) (ψ₂.atT.coeff (s - l))) * X ^ (s + i - 1)) +
      (ψ₁.atT - C θ) * V := by
    conv_lhs => rw [drinfeld_atT_sum_Icc ψ₂]
    rw [mul_add, hV_exp, add_assoc]; congr 1
    · dsimp [U]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_assoc, tau_pow_mul_C, ← mul_assoc, ← C_mul, mul_assoc]
    · dsimp [U]; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_; have hi1 := (Finset.mem_Icc.mp hi).1
      rw [sum_Icc_split_Ico (by omega : l < ψ₂.rank)]; congr 1
      · refine Finset.sum_congr rfl fun s hs ↦ ?_; have := (Finset.mem_Ico.mp hs).1
        rw [C_mul_X_pow_mul_C_mul_X_pow (L := K) _ _ (l + i - 1) (s - l),
          show l + i - 1 + (s - l) = s + i - 1 by omega]
      · exact Finset.sum_congr rfl fun k _ ↦ by
          rw [C_mul_X_pow_mul_C_mul_X_pow (L := K) _ _ (l + i - 1) k, add_comm (l + i - 1) k]
  have hU_mul₁ : ψ₁.atT * U = (∑ i ∈ Finset.Icc 1 ψ₁.rank,
        C (ψ₁.atT.coeff i * frobPow F K (i - 1) ξ * θ) * X ^ (l + i - 1)) +
      ∑ i ∈ Finset.Icc 1 ψ₁.rank, ∑ j ∈ Finset.Icc 1 ψ₁.rank, C (ψ₁.atT.coeff i *
        frobPow F K i (ψ₁.atT.coeff j) * frobPow F K (j + i - 1) ξ) * X ^ (l + j + i - 1) := by
    conv_lhs => rw [drinfeld_atT_sum_Icc ψ₁]
    rw [add_mul]; congr 1
    · dsimp [U]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, ← C_mul, mul_comm θ]
    · dsimp [U]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 := (Finset.mem_Icc.mp hi).1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_; have hj1 := (Finset.mem_Icc.mp hj).1
      rw [C_mul_X_pow_mul_C_mul_X_pow (L := K) _ _ i (l + j - 1), map_mul (frobPow F K i),
        frobPow_frobPow_of_add (by omega : i + (j - 1) = j + i - 1),
        show i + (l + j - 1) = l + j + i - 1 by omega, mul_assoc]
  simp only [mul_sub, C_sub, sub_mul, Finset.sum_sub_distrib]
  rw [sub_neg_eq_add, add_mul, mul_add, show (U * ψ₂.atT + V * ψ₂.atT) -
      (ψ₁.atT * U + ψ₁.atT * V) = (U * ψ₂.atT - ψ₁.atT * U - (ψ₁.atT - C θ) * V) +
        (V * ψ₂.atT - C θ * V) by rw [sub_mul]; abel]
  congr 1; rw [congrArg₂ (· - ·) hU_mul₂ hU_mul₁]; abel

/-- Corollary of Lemma 8.2 `(ii)` (`InDerIn` form for $\Delta_{2,l}^\vee$,
$l < \mathrm{rk}\,\psi_2 - 1$). -/
theorem inDerIn_dblDualBideriv_deltaKL_two {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hψ₁ : ψ₁.IsMonic) (hψ₂ : ψ₂.IsMonic) (hr₂ : 2 ≤ ψ₂.rank) (hr : ψ₂.rank < ψ₁.rank)
    {l : ℕ} (hl : l < ψ₂.rank - 1) (ξ ξroot : K) (hroot : frobPow F K 1 ξroot = ξ) :
    let V : FrobeniusSkewPoly F K :=
      C ξroot * ∑ j ∈ Finset.Icc (ψ₂.rank - l) ψ₂.rank,
        C (if j = ψ₂.rank then 1 else frobPow F K (l - 1) (ψ₂.atT.coeff j)) * X ^ (j + l - 1)
    InDerIn ψ₁ ψ₂
      (dblDualBideriv ψ₁ ψ₂ (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 2 l ξ)) -
        (-(V * ψ₂.atT - C θ * V))) :=
  (inDerIn_iff ψ₁ ψ₂ _).mpr ⟨_, lem_straszny_two ψ₁ ψ₂ hψ₁ hψ₂ hr₂ hr hl ξ ξroot hroot⟩

end Lemma82

/-! ### 5. Example 8.1 (`(r₁, r₂, h) = (7, 3, 6)`) -/

section Example81
variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

private lemma inDerIn_congr_eq {θ : K} {ψ₁ ψ₂ : DrinfeldModule F K θ}
    {a b c : FrobeniusSkewPoly F K} (h1 : InDerIn ψ₁ ψ₂ (a - b)) (h2 : b = c) :
    InDerIn ψ₁ ψ₂ (a - c) := h2 ▸ h1
private lemma X_pow_mul_C_mul_X_pow (k : ℕ) (a : K) (m : ℕ) :
    (X : FrobeniusSkewPoly F K) ^ k * (C a * X ^ m) = C (frobPow F K k a) * X ^ (k + m) := by
  rw [← mul_assoc, tau_pow_mul_C, mul_assoc, ← pow_add]
private lemma C_mul_X_pow_mul_C (a b : K) (k : ℕ) :
    C a * (X : FrobeniusSkewPoly F K) ^ k * C b = C (a * frobPow F K k b) * X ^ k := by
  rw [mul_assoc, tau_pow_mul_C, ← mul_assoc, ← C_mul]

/-- Example 8.1 (`DDC.tex:1292-1328`): explicit double-dual congruences modulo
$\mathrm{Der}_{\mathrm{in}}(\psi_2, \psi_1)$ for $(r_1, r_2, h) = (7, 3, 6)$ using
`xiTwoRoot`, together with the vanishing of all intermediate coefficients (including the full
$\tau^2$-relation $\xi_{1,2} - \xi_{2,0}^{(-1)} - \xi_{2,1}^{(-1)} b_2 = 0$) and the
double-dual isomorphism $(\delta^\vee)^\vee \equiv d\tau^6 \pmod{\mathrm{Der}_{\mathrm{in}}}$. -/
theorem example_8_1 {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hψ₁ : ψ₁.IsMonic) (hψ₂ : ψ₂.IsMonic) (hr₁ : ψ₁.rank = 7) (hr₂ : ψ₂.rank = 3) (d : K) :
    let b₁ := ψ₂.atT.coeff 1
    let b₂ := ψ₂.atT.coeff 2
    let ξ := xiCoeff ψ₂ d 6
    let ξr₀ := xiTwoRoot ψ₂ d 6 0
    let ξr₁ := xiTwoRoot ψ₂ d 6 1
    let Δvee := fun k l ↦ dblDualBideriv ψ₁ ψ₂ (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ k l (ξ k l)))
    let r₁₀ : FrobeniusSkewPoly F K := -(C (ξ 1 0) * X ^ 3)
    let r₁₁ : FrobeniusSkewPoly F K :=
      -(C (ξ 1 1) * X ^ 4 + C (ξ 1 1 * frobPow F K 1 b₂) * X ^ 3)
    let r₁₂ : FrobeniusSkewPoly F K := C (ξ 1 2 * (frobPow F K 2 θ - θ)) * X ^ 2
    let r₂₀ : FrobeniusSkewPoly F K :=
      -(C ξr₀ * (X ^ 5 + C (frobPow F K 2 b₂) * X ^ 4 + C (frobPow F K 2 b₁) * X ^ 3 +
        C (frobPow F K 2 θ - θ) * X ^ 2))
    let r₂₁ : FrobeniusSkewPoly F K :=
      -(C ξr₁ * (X ^ 6 + C (b₂ + frobPow F K 3 b₂) * X ^ 5 +
        C (frobPow F K 3 b₁ + b₂ * frobPow F K 2 b₂) * X ^ 4 +
        C (b₂ * frobPow F K 2 b₁ + frobPow F K 3 θ - θ) * X ^ 3 +
        C (b₂ * (frobPow F K 2 θ - θ)) * X ^ 2))
    (frobPow F K 1 ξr₀ = ξ 2 0 ∧ frobPow F K 1 ξr₁ = ξ 2 1) ∧
    InDerIn ψ₁ ψ₂ (Δvee 1 0 - r₁₀) ∧
    InDerIn ψ₁ ψ₂ (Δvee 1 1 - r₁₁) ∧
    Δvee 1 2 = r₁₂ ∧
    InDerIn ψ₁ ψ₂ (Δvee 2 0 - r₂₀) ∧
    InDerIn ψ₁ ψ₂ (Δvee 2 1 - r₂₁) ∧
    ξr₀ + ξr₁ * (b₂ + frobPow F K 3 b₂) = 0 ∧
    ξ 1 1 + ξr₀ * frobPow F K 2 b₂ + ξr₁ * (frobPow F K 3 b₁ + b₂ * frobPow F K 2 b₂) = 0 ∧
    ξ 1 0 + ξ 1 1 * frobPow F K 1 b₂ + ξr₀ * frobPow F K 2 b₁ +
      ξr₁ * (b₂ * frobPow F K 2 b₁ + frobPow F K 3 θ - θ) = 0 ∧
    ξ 1 2 - ξr₀ - ξr₁ * b₂ = 0 ∧
    -ξr₁ = d ∧
    InDerIn ψ₁ ψ₂ (dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ (C d * X ^ 6)) - C d * X ^ 6) := by
  intro b₁ b₂ ξ ξr₀ ξr₁ Δvee r₁₀ r₁₁ r₁₂ r₂₀ r₂₁
  have ⟨hr2', hrlt⟩ : 2 ≤ ψ₂.rank ∧ ψ₂.rank < ψ₁.rank := by omega
  have hM1 : explicitM ψ₂.rank 6 1 = 3 := by rw [hr₂, explicitM_def]
  have hM2 : explicitM ψ₂.rank 6 2 = 1 := by rw [hr₂, explicitM_def]
  have hD : explicitDualDeg ψ₂.rank 6 = 3 := by rw [hr₂, explicitDualDeg_def]; decide
  have hr₀_eq : frobPow F K 1 ξr₀ = ξ 2 0 :=
    frobPow_xiTwoRoot ψ₂ d hr2' (by omega) (by omega) (by rw [hM2]; omega)
  have hr₁_eq : frobPow F K 1 ξr₁ = ξ 2 1 :=
    frobPow_xiTwoRoot ψ₂ d hr2' (by omega) (by omega) (le_of_eq hM2.symm)
  have hcr₂ : ψ₂.atT.coeff 3 = 1 := hr₂ ▸ coeff_rank_of_isMonic hψ₂
  have hψ₂_exp : ψ₂.atT = C θ + C b₁ * X ^ 1 + C b₂ * X ^ 2 + X ^ 3 := by
    rw [drinfeld_atT_sum_Icc ψ₂, hr₂, show Finset.Icc 1 3 = {1, 2, 3} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hcr₂, TauCeti.OreExtension.C_one, one_mul]; dsimp [b₁, b₂]; abel
  have h10 := inDerIn_congr_eq (c := r₁₀) (inDerIn_dblDualBideriv_deltaKL_one ψ₁ ψ₂ hψ₁ hψ₂ hr2'
    hrlt (l := 0) (by omega) (ξ 1 0)) (by simp [r₁₀, hr₂, hcr₂])
  have h11 := inDerIn_congr_eq (c := r₁₁) (inDerIn_dblDualBideriv_deltaKL_one ψ₁ ψ₂ hψ₁ hψ₂ hr2'
    hrlt (l := 1) (by omega) (ξ 1 1)) (by
      simp only [r₁₁, hr₂, Nat.reduceSub, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        Nat.add_zero, hcr₂, map_one, mul_one]; dsimp [b₂]; abel)
  have h12 : Δvee 1 2 = r₁₂ := by
    have h := dblDualBideriv_deltaKL_one_last ψ₁ ψ₂ hψ₁ hψ₂ hr2' hrlt (ξ 1 2); rwa [hr₂] at h
  have hC_comm (a : K) (p : FrobeniusSkewPoly F K) : C θ * (C a * p) = C a * (C θ * p) := by
    rw [← mul_assoc, ← C_mul, mul_comm θ a, C_mul, mul_assoc]
  have h20 := inDerIn_congr_eq (c := r₂₀) (inDerIn_dblDualBideriv_deltaKL_two ψ₁ ψ₂ hψ₁ hψ₂ hr2'
    hrlt (l := 0) (by omega) (ξ 2 0) ξr₀ hr₀_eq) (by
      dsimp [r₂₀]; rw [show (C ξr₀ * ∑ j ∈ Finset.Icc ψ₂.rank ψ₂.rank, C (if j = ψ₂.rank then 1
          else frobPow F K 0 (ψ₂.atT.coeff j)) * (X : FrobeniusSkewPoly F K) ^ (j - 1)) =
          C ξr₀ * X ^ 2 by simp [hr₂], hψ₂_exp, mul_assoc (C ξr₀), hC_comm ξr₀, ← mul_sub,
        mul_add, mul_add, mul_add, tau_pow_mul_C, X_pow_mul_C_mul_X_pow, X_pow_mul_C_mul_X_pow,
        ← pow_add, C_sub, sub_mul]; simp only [Nat.reduceAdd]; abel)
  have h21 := inDerIn_congr_eq (c := r₂₁) (inDerIn_dblDualBideriv_deltaKL_two ψ₁ ψ₂ hψ₁ hψ₂ hr2'
    hrlt (l := 1) (by omega) (ξ 2 1) ξr₁ hr₁_eq) (by
      rw [show (C ξr₁ * ∑ j ∈ Finset.Icc (ψ₂.rank - 1) ψ₂.rank, C (if j = ψ₂.rank then 1 else
          frobPow F K (1 - 1) (ψ₂.atT.coeff j)) * (X : FrobeniusSkewPoly F K) ^ (j + 1 - 1)) =
          C ξr₁ * (C b₂ * X ^ 2 + X ^ 3) by
          rw [hr₂, show Finset.Icc (3 - 1) 3 = {2, 3} from by decide,
            Finset.sum_pair (by decide)]; simp [b₂], hψ₂_exp, mul_assoc (C ξr₁), hC_comm ξr₁,
        ← mul_sub]
      dsimp [r₂₁]; congr 1; congr 1
      rw [add_mul, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, C_mul_X_pow_mul_C,
        C_mul_X_pow_mul_C_mul_X_pow, C_mul_X_pow_mul_C_mul_X_pow, mul_assoc (C b₂), ← pow_add,
        tau_pow_mul_C, X_pow_mul_C_mul_X_pow, X_pow_mul_C_mul_X_pow, ← pow_add, mul_add,
        ← mul_assoc (C θ), ← C_mul, show θ * b₂ = b₂ * θ from mul_comm _ _,
        show b₂ * frobPow F K 2 b₁ + frobPow F K 3 θ - θ =
          b₂ * frobPow F K 2 b₁ + (frobPow F K 3 θ - θ) by ring, mul_sub b₂, C_add,
        C_sub, C_add, C_add, C_sub, add_mul, sub_mul, add_mul, add_mul, sub_mul]
      simp only [Nat.reduceAdd]; abel)
  rcases example_7_1 ψ₁ ψ₂ hψ₁ hψ₂ hr₁ hr₂ d with ⟨_, _, hξ13, hξ12, hξ11, hξ10, _, _⟩
  have hξr1_val : ξr₁ = ξ 1 3 := by
    rw [show ξr₁ = xiTwoRoot ψ₂ d 6 (explicitM ψ₂.rank 6 2) by simp [ξr₁, hM2],
      xiTwoRoot_eq_top ψ₂ d hr2' (by omega), hM1]
  have hξr0_val : ξr₀ = ξ 1 2 - ξr₁ * b₂ := by
    have hmid := xiTwoRoot_eq_mid ψ₂ d hr2' (h := 6) (by omega) (l := 0) (by rw [hM2]; decide)
    rw [hM2, hr₂, show Finset.Icc 1 (1 - 0) = {1} from rfl, Finset.sum_singleton] at hmid
    simpa [ξr₀, ξr₁, hM2, b₂] using hmid
  dsimp only [ξ, b₁, b₂] at hξr1_val hξr0_val; rw [← hξr1_val] at hξ12 hξ11 hξ10
  have hc5 : ξr₀ + ξr₁ * (b₂ + frobPow F K 3 b₂) = 0 := by dsimp [b₂]; rw [hξr0_val, hξ12]; ring
  have hc4 : ξ 1 1 + ξr₀ * frobPow F K 2 b₂ + ξr₁ * (frobPow F K 3 b₁ + b₂ * frobPow F K 2 b₂) =
      0 := by dsimp [ξ, b₁, b₂]; rw [hξ11, hξr0_val]; ring
  have hc3 : ξ 1 0 + ξ 1 1 * frobPow F K 1 b₂ + ξr₀ * frobPow F K 2 b₁ +
      ξr₁ * (b₂ * frobPow F K 2 b₁ + frobPow F K 3 θ - θ) = 0 := by
    dsimp [ξ, b₁, b₂]; rw [hξ10, hξr0_val]; ring
  have hc2 : ξ 1 2 - ξr₀ - ξr₁ * b₂ = 0 := by dsimp [ξ, b₂]; rw [hξr0_val]; ring
  have hc6 : -ξr₁ = d := by rw [hξr1_val, hξ13, neg_neg]
  refine ⟨⟨hr₀_eq, hr₁_eq⟩, h10, h11, h12, h20, h21, hc5, hc4, hc3, hc2, hc6, ?_⟩
  rw [show dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ (C d * X ^ 6)) =
      Δvee 1 0 + Δvee 1 1 + Δvee 1 2 + Δvee 2 0 + Δvee 2 1 by
      rw [dualBideriv_eq_sum_deltaKL ψ₁ ψ₂ hψ₁ hψ₂ (by omega) (by omega) (by omega) d, hD, hM2,
        congrArg Finset.range hr₂]
      simp only [Nat.reduceSub, Finset.Icc_self, Finset.sum_singleton, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add, dblDualBideriv_add, Δvee, ξ]; abel,
    ← show r₁₀ + r₁₁ + r₁₂ + r₂₀ + r₂₁ = C d * X ^ 6 by
      rw [show r₁₀ + r₁₁ + r₁₂ + r₂₀ + r₂₁ = C (-ξr₁) * X ^ 6 - C (ξr₀ + ξr₁ * (b₂ +
          frobPow F K 3 b₂)) * X ^ 5 - C (ξ 1 1 + ξr₀ * frobPow F K 2 b₂ + ξr₁ * (frobPow F K 3
          b₁ + b₂ * frobPow F K 2 b₂)) * X ^ 4 - C (ξ 1 0 + ξ 1 1 * frobPow F K 1 b₂ + ξr₀ *
          frobPow F K 2 b₁ + ξr₁ * (b₂ * frobPow F K 2 b₁ + frobPow F K 3 θ - θ)) * X ^ 3 +
          C ((ξ 1 2 - ξr₀ - ξr₁ * b₂) * (frobPow F K 2 θ - θ)) * X ^ 2 by
        dsimp [r₁₀, r₁₁, r₁₂, r₂₀, r₂₁]
        simp only [mul_add, ← mul_assoc, ← C_mul, C_add, C_sub, C_neg, add_mul, sub_mul, mul_sub,
          neg_mul]; abel, hc5, hc4, hc3, hc2, hc6]; simp,
    show (Δvee 1 0 + Δvee 1 1 + Δvee 1 2 + Δvee 2 0 + Δvee 2 1) -
        (r₁₀ + r₁₁ + r₁₂ + r₂₀ + r₂₁) = (Δvee 1 0 - r₁₀) + (Δvee 1 1 - r₁₁) +
        (Δvee 1 2 - r₁₂) + (Δvee 2 0 - r₂₀) + (Δvee 2 1 - r₂₁) by abel]
  refine inDerIn_add (inDerIn_add (inDerIn_add (inDerIn_add h10 h11) ?_) h20) h21
  rw [h12, sub_self]; exact (inDerIn_iff _ _ _).mpr ⟨0, by simp⟩

end Example81

end Papers.arxiv_2606_14399

end
