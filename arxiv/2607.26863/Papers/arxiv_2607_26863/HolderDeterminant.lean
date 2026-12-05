module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Aurèle Gilles, "Convergence rates for
   pivoted QR and LU", arXiv:2607.26863, https://arxiv.org/abs/2607.26863. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_26863.FunctionalLU
public import Papers.arxiv_2607_26863.HolderInterpolation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Hölder Determinant Bounds and Functional Pivoted LU Rates

Formalization of Section 3.2 ("Hölder continuous and differentiable functions") and Appendix A
("Proof of the Hölder determinant bound") of Marc Aurèle Gilles, *Convergence rates for pivoted
QR and LU* (`arXiv:2607.26863`).

## Main declarations

* `Papers.arxiv_2607_26863.holder_determinant_bound_oneSided_general`,
  `Papers.arxiv_2607_26863.holder_determinant_bound_oneSided`,
  `Papers.arxiv_2607_26863.holder_determinant_bound_mixed`: one-sided and mixed Hölder
  determinant bounds for sampled kernel matrices.
* `Papers.arxiv_2607_26863.func_lu_holder_rate_oneSided`,
  `Papers.arxiv_2607_26863.func_lu_holder_rate_mixed`: algebraic convergence rates for
  approximate greedy functional pivoted LU under Hölder differentiability hypotheses.
* `Papers.arxiv_2607_26863.exists_holder_determinant_witness`: concrete benchmark witness on
  `[-1, 1]^2` verifying joint satisfiability of the Hölder regularity and greedy LU hypotheses.

## Source correspondence

* `lu.tex`, Section 3.2
  and Appendix A:
  * Determinant bounds:
    `holder_determinant_bound_oneSided_general`, `holder_determinant_bound_oneSided`,
    `holder_determinant_bound_mixed`.
  * Functional LU convergence rates:
    `func_lu_holder_rate_oneSided`, `func_lu_holder_rate_mixed`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ContDiff

namespace Papers.arxiv_2607_26863

section HolderDeterminantBounds

private lemma abs_det_le_mul_sqrt_pow {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ i j : Fin n, |B i j| ≤ M) :
    |B.det| ≤ (M * √(n : ℝ)) ^ n := by
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    EuclideanSpace.basisFun (Fin n) ℝ
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 (fun i ↦ B i j)
  have hdet_eq : b.toBasis.det v = B.det := by rw [Module.Basis.det_apply]; congr 1
  have hnorm_le : ∀ j : Fin n, ‖v j‖ ≤ M * √(n : ℝ) := fun j ↦ by
    rw [EuclideanSpace.norm_eq]
    have hsum_le : ∑ i : Fin n, ‖(v j) i‖ ^ 2 ≤ (M * √(n : ℝ)) ^ 2 := calc
      ∑ i : Fin n, ‖(v j) i‖ ^ 2
          = ∑ i : Fin n, |B i j| ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ by simp [v, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin n, M ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hB i j) 2
      _ = (M * √(n : ℝ)) ^ 2 := by simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_comm]
    exact (Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq (by positivity))
  have hhad := b.norm_det_le_prod_norm v
  rw [hdet_eq, Real.norm_eq_abs] at hhad
  exact hhad.trans ((Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ hnorm_le j).trans_eq
    (by simp))

private lemma det_rpow_le_of_scale {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {C_a C_b M : ℝ} (hM : 0 ≤ M)
    (hspan_a : (∏ i : Fin n, a i) ^ (1 / (n : ℝ)) ≤ C_a)
    (hspan_b : (∏ j : Fin n, b j) ^ (1 / (n : ℝ)) ≤ C_b)
    (hA : ∀ i j : Fin n, |A i j| ≤ M * a i * b j) :
    |A.det| ^ (1 / (n : ℝ)) ≤ C_a * C_b * M * √(n : ℝ) := by
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ A i j / (a i * b j)
  have hAB : A = Matrix.diagonal a * B * Matrix.diagonal b := by
    ext i j
    simp only [B, Matrix.mul_apply, Matrix.diagonal, Matrix.of_apply, mul_ite, ite_mul, mul_zero,
      zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp [(ha i).ne', (hb j).ne']
  have hB : ∀ i j : Fin n, |B i j| ≤ M := fun i j ↦ by
    have hab : 0 < a i * b j := mul_pos (ha i) (hb j)
    dsimp [B]; rw [abs_div, abs_of_pos hab, div_le_iff₀ hab, ← mul_assoc]; exact hA i j
  have ha_pos : 0 < ∏ i : Fin n, a i := Finset.prod_pos fun i _ ↦ ha i
  have hb_pos : 0 < ∏ j : Fin n, b j := Finset.prod_pos fun j _ ↦ hb j
  have hdet_had : |A.det| ≤ (∏ i : Fin n, a i) * (M * √(n : ℝ)) ^ n * (∏ j : Fin n, b j) := by
    rw [hAB, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
      abs_mul, abs_mul, abs_of_pos ha_pos, abs_of_pos hb_pos]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_det_le_mul_sqrt_pow B hM hB) ha_pos.le) hb_pos.le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hMsqrt0 : 0 ≤ M * √(n : ℝ) := by positivity
  have hpow : ((M * √(n : ℝ)) ^ n) ^ (1 / (n : ℝ)) = M * √(n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hMsqrt0, mul_one_div_cancel hn_pos.ne', Real.rpow_one]
  have hrpow : |A.det| ^ (1 / (n : ℝ)) ≤
      (∏ i : Fin n, a i) ^ (1 / (n : ℝ)) * (∏ j : Fin n, b j) ^ (1 / (n : ℝ)) *
        (M * √(n : ℝ)) := by
    refine (Real.rpow_le_rpow (abs_nonneg _) hdet_had (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (mul_nonneg ha_pos.le (pow_nonneg hMsqrt0 n)) hb_pos.le,
      Real.mul_rpow ha_pos.le (pow_nonneg hMsqrt0 n), hpow]; ring
  exact (hrpow.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hspan_a hspan_b (Real.rpow_nonneg hb_pos.le _)
      (le_trans (Real.rpow_nonneg ha_pos.le _) hspan_a)) hMsqrt0)).trans_eq (by ring)

private noncomputable def lagrangeInterpMatrix {n : ℕ} (z : Fin n → ℝ) (q : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if h : q + 1 ≤ i.val ∧ i.val - (q + 1) ≤ j.val ∧ j.val < i.val then
      -lagrangeBasis (fun ℓ : Fin (q + 1) ↦ z ⟨i.val - (q + 1) + ℓ.val, by omega⟩)
        ⟨j.val - (i.val - (q + 1)), by omega⟩ (z i)
    else 0

private lemma det_lagrangeInterpMatrix {n : ℕ} (z : Fin n → ℝ) (q : ℕ) :
    (lagrangeInterpMatrix z q).det = 1 := by
  have hlt : (lagrangeInterpMatrix z q).IsLowerTriangular := by
    intro i j hij
    have hij_val : i.val < j.val := hij
    have hne : i ≠ j := Fin.ext_iff.not.mpr (Nat.ne_of_lt hij_val)
    have hnot : ¬ (q + 1 ≤ i.val ∧ i.val - (q + 1) ≤ j.val ∧ j.val < i.val) := by omega
    dsimp [lagrangeInterpMatrix]
    rw [ite_eq_right hne, dite_eq_right hnot]
  rw [Matrix.det_of_isLowerTriangular _ hlt]
  exact Finset.prod_eq_one fun i _ ↦ by simp [lagrangeInterpMatrix]

private lemma lagrangeInterpMatrix_mul {n m : ℕ} (z : Fin n → ℝ) (q : ℕ)
    (M : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    (lagrangeInterpMatrix z q * M) i j =
      if hi : i.val < q + 1 then M i j
      else
        M i j - ∑ ℓ : Fin (q + 1), M ⟨i.val - (q + 1) + ℓ.val, by omega⟩ j *
          lagrangeBasis (fun r : Fin (q + 1) ↦ z ⟨i.val - (q + 1) + r.val, by omega⟩) ℓ
            (z i) := by
  rw [Matrix.mul_apply]
  split_ifs with hi
  · have hterm : ∀ k : Fin n, lagrangeInterpMatrix z q i k * M k j =
        if i = k then M k j else 0 := fun k ↦ by
      dsimp [lagrangeInterpMatrix]
      rcases eq_or_ne i k with rfl | hik
      · simp
      · have hnot : ¬ (q + 1 ≤ i.val ∧ i.val - (q + 1) ≤ k.val ∧ k.val < i.val) := by omega
        rw [ite_eq_right hik, dite_eq_right hnot, zero_mul, ite_eq_right hik]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
  · have hi_ge : q + 1 ≤ i.val := Nat.le_of_not_lt hi
    let ξPrefix : Fin (q + 1) → ℝ := fun r ↦ z ⟨i.val - (q + 1) + r.val, by omega⟩
    let φ : Fin (q + 1) → Fin n := fun ℓ ↦ ⟨i.val - (q + 1) + ℓ.val, by omega⟩
    have hφ_inj : Function.Injective φ := fun a b hab ↦ by
      ext; have := congrArg Fin.val hab; dsimp [φ] at this; omega
    let e : Fin (q + 1) ↪ Fin n := ⟨φ, hφ_inj⟩
    let T : Fin n → ℝ := fun k ↦
      if hk : i.val - (q + 1) ≤ k.val ∧ k.val < i.val then
        M k j * lagrangeBasis ξPrefix ⟨k.val - (i.val - (q + 1)), by omega⟩ (z i)
      else 0
    have hsum_T : ∑ k : Fin n, T k =
        ∑ ℓ : Fin (q + 1), M ⟨i.val - (q + 1) + ℓ.val, by omega⟩ j *
          lagrangeBasis ξPrefix ℓ (z i) := by
      have hzero : ∀ k ∈ Finset.univ, k ∉ Finset.univ.map e → T k = 0 := by
        intro k _ hk_not
        dsimp [T]
        split_ifs with hk
        · exfalso; apply hk_not; rw [Finset.mem_map]
          refine ⟨⟨k.val - (i.val - (q + 1)), by omega⟩, Finset.mem_univ _, ?_⟩
          ext; dsimp [e, φ]; omega
        · rfl
      rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_map]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hk_cond : i.val - (q + 1) ≤ (e ℓ).val ∧ (e ℓ).val < i.val := by dsimp [e, φ]; omega
      dsimp [T]; rw [dite_eq_left hk_cond]
      congr 2; ext; dsimp [e, φ]; omega
    have hMi : M i j = ∑ k : Fin n, if i = k then M k j else 0 := by simp
    rw [← hsum_T]
    nth_rw 1 [hMi]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [lagrangeInterpMatrix, T]
    rcases eq_or_ne i k with rfl | hik
    · simp
    · rw [ite_eq_right hik, ite_eq_right hik, zero_sub]
      by_cases hk : i.val - (q + 1) ≤ k.val ∧ k.val < i.val
      · rw [dite_eq_left ⟨hi_ge, hk⟩, dite_eq_left hk]; ring
      · have hk' : ¬ (q + 1 ≤ i.val ∧ i.val - (q + 1) ≤ k.val ∧ k.val < i.val) :=
          fun h ↦ hk ⟨h.2.1, h.2.2⟩
        rw [dite_eq_right hk', dite_eq_right hk, zero_mul, neg_zero]

private lemma det_sampleMatrix_perm {Y : Type*} {n : ℕ} (f : ℝ → Y → ℝ)
    (x : Fin n → ℝ) (y : Fin n → Y) (σ : Equiv.Perm (Fin n)) :
    |(sampleMatrix f (x ∘ σ) y).det| = |(sampleMatrix f x y).det| := by
  have hsub : sampleMatrix f (x ∘ σ) y = (sampleMatrix f x y).submatrix σ id := by ext i j; simp
  rw [hsub, Matrix.det_permute, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma det_sampleMatrix_perm_right {n : ℕ} (f : ℝ → ℝ → ℝ)
    (x y : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) :
    |(sampleMatrix f x (y ∘ τ)).det| = |(sampleMatrix f x y).det| := by
  have hsub :
      sampleMatrix f x (y ∘ τ) = (((sampleMatrix f x y).transpose).submatrix τ id).transpose := by
    ext i j; simp
  rw [hsub, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]

private lemma abs_window_lagrangeResidual_le
    {n q : ℕ} (z : Fin n → ℝ) (hzI : ∀ k, z k ∈ Set.Icc (-1 : ℝ) 1) (hzMono : StrictMono z)
    {i : Fin n} (hi : q + 1 ≤ i.val)
    {α : ℝ} (hα0 : 0 < α)
    (g : ℝ → ℝ) (hg : ContDiffOn ℝ q g (Set.Icc (-1 : ℝ) 1))
    (hgBdd : BddAbove (holderDiffSet (iteratedDerivWithin q g (Set.Icc (-1 : ℝ) 1)) α)) :
    |g (z i) - ∑ ℓ : Fin (q + 1), g (z ⟨i.val - (q + 1) + ℓ.val, by omega⟩) *
        lagrangeBasis (fun r : Fin (q + 1) ↦ z ⟨i.val - (q + 1) + r.val, by omega⟩) ℓ (z i)| ≤
      holderSeminorm (iteratedDerivWithin q g (Set.Icc (-1 : ℝ) 1)) α *
        (z i - z ⟨i.val - (q + 1), by omega⟩) ^ ((q : ℝ) + α) := by
  let ξ : Fin (q + 2) → ℝ := fun k ↦ z ⟨i.val - (q + 1) + k.val, by omega⟩
  have hξI : ∀ k, ξ k ∈ Set.Icc (-1 : ℝ) 1 := fun k ↦ hzI _
  have hξMono : StrictMono ξ := fun k₁ k₂ hk ↦ hzMono (Fin.mk_lt_mk.mpr (by omega))
  have hlast : ξ (Fin.last (q + 1)) = z i := by
    refine congrArg z (Fin.ext ?_); simp; omega
  have h0 : ξ 0 = z ⟨i.val - (q + 1), by omega⟩ := rfl
  have hres :
      g (z i) - ∑ ℓ : Fin (q + 1), g (z ⟨i.val - (q + 1) + ℓ.val, by omega⟩) *
          lagrangeBasis (fun r : Fin (q + 1) ↦ z ⟨i.val - (q + 1) + r.val, by omega⟩) ℓ (z i) =
        lagrangeResidual (fun k : Fin (q + 1) ↦ ξ k.castSucc) g (ξ (Fin.last (q + 1))) := by
    simp only [lagrangeResidual_def, lagrangeInterp_def, hlast, ξ]
    rfl
  rw [hres, ← hlast, ← h0]
  exact holder_lagrange_interpolation_bound q α hα0 g hg hgBdd ξ hξI hξMono

/-- **One-sided Hölder determinant bound (general target `Y`)**: for `n ≥ 1`, `q_x ∈ ℕ`,
`0 < α_x`, and `f : ℝ → Y → ℝ` with `q_x` continuous within-interval `x`-derivatives and
uniformly `α_x`-Hölder `q_x`-th `x`-derivative on `[-1, 1] × Y`, any `n × n` sampled matrix at
`x₀, …, x_{n-1} ∈ [-1, 1]` and `y₀, …, y_{n-1} ∈ Y` satisfies
`|\det [f(x_i, y_j)]|^{1/n} ≤ (3(q_x + 1))^{q_x + α_x} M n^{1/2 - (q_x + α_x)}`. -/
theorem holder_determinant_bound_oneSided_general {Y : Type*}
    (n q_x : ℕ) (hn : 1 ≤ n) (α_x : ℝ) (hαx0 : 0 < α_x)
    (f : ℝ → Y → ℝ)
    (hfx : ∀ y : Y, ContDiffOn ℝ q_x (fun x ↦ f x y) (Set.Icc (-1 : ℝ) 1))
    (hfSupBdd : BddAbove {r | ∃ x ∈ Set.Icc (-1 : ℝ) 1, ∃ y : Y, r = |f x y|})
    (hfHolBdd :
      (∀ y : Y, BddAbove (holderDiffSet (fun x ↦ partialX q_x f x y) α_x)) ∧
      BddAbove {r | ∃ y : Y, r = holderSeminorm (fun x ↦ partialX q_x f x y) α_x})
    (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) (y : Fin n → Y) :
    |(sampleMatrix f x y).det| ^ (1 / (n : ℝ)) ≤
      (3 * ((q_x : ℝ) + 1)) ^ ((q_x : ℝ) + α_x) *
        max (sSup {r | ∃ x ∈ Set.Icc (-1 : ℝ) 1, ∃ y : Y, r = |f x y|})
          (sSup {r | ∃ y : Y, r = holderSeminorm (fun x ↦ partialX q_x f x y) α_x}) *
        (n : ℝ) ^ ((1 / 2 : ℝ) - ((q_x : ℝ) + α_x)) := by
  let Msup : ℝ := sSup {r | ∃ x ∈ Set.Icc (-1 : ℝ) 1, ∃ y : Y, r = |f x y|}
  let Mhol : ℝ := sSup {r | ∃ y : Y, r = holderSeminorm (fun x ↦ partialX q_x f x y) α_x}
  let M : ℝ := max Msup Mhol
  have hMsup0 : 0 ≤ Msup := Real.sSup_nonneg (by rintro _ ⟨_, _, _, rfl⟩; positivity)
  have hM0 : 0 ≤ M := le_trans hMsup0 (le_max_left _ _)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hxInj : Function.Injective x
  swap
  · obtain ⟨i₁, i₂, hxi, hi_ne⟩ := Function.not_injective_iff.mp hxInj
    have hdet0 : (sampleMatrix f x y).det = 0 :=
      Matrix.det_zero_of_row_eq hi_ne (by ext j; simp [hxi])
    rw [hdet0, abs_zero, Real.zero_rpow (by positivity)]
    positivity
  · let σ : Equiv.Perm (Fin n) := Tuple.sort x
    let x' : Fin n → ℝ := x ∘ σ
    have hx'I : ∀ i, x' i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ hx (σ i)
    have hx'Mono : StrictMono x' :=
      (Tuple.monotone_sort x).strictMono_of_injective (hxInj.comp σ.injective)
    let r_x : ℕ := q_x + 1
    let A_x : Matrix (Fin n) (Fin n) ℝ := lagrangeInterpMatrix x' q_x * sampleMatrix f x' y
    have hdet_eq : |(sampleMatrix f x y).det| = |A_x.det| := by
      rw [← det_sampleMatrix_perm f x y σ]
      have hAx_det : A_x.det = (sampleMatrix f x' y).det := by
        rw [Matrix.det_mul, det_lagrangeInterpMatrix, one_mul]
      rw [hAx_det]
    let μ_x : ℝ := (q_x : ℝ) + α_x
    have hμx_pos : 0 < μ_x := by positivity
    let a : Fin n → ℝ := fun i ↦ spanTerm x' r_x μ_x i
    have ha_pos : ∀ i : Fin n, 0 < a i := spanTerm_pos (by omega : 1 ≤ r_x) μ_x x' hx'Mono
    have hAx_bound : ∀ i j : Fin n, |A_x i j| ≤ M * a i * 1 := by
      intro i j
      rw [mul_one]
      dsimp [A_x]
      rw [lagrangeInterpMatrix_mul]
      split_ifs with hi
      · rw [show a i = 1 from dite_eq_left hi, mul_one, sampleMatrix_apply]
        exact (le_csSup hfSupBdd ⟨x' i, hx'I i, y j, rfl⟩).trans (le_max_left _ _)
      · have hi_ge : r_x ≤ i.val := Nat.le_of_not_lt hi
        rw [show a i = (x' i - x' ⟨i.val - r_x, by omega⟩) ^ μ_x from dite_eq_right hi]
        simp only [sampleMatrix_apply]
        have hinterp := abs_window_lagrangeResidual_le x' hx'I hx'Mono hi_ge hαx0
          (fun t ↦ f t (y j)) (hfx (y j)) (hfHolBdd.1 (y j))
        have hhol_le : holderSeminorm
            (iteratedDerivWithin q_x (fun t ↦ f t (y j)) (Set.Icc (-1 : ℝ) 1)) α_x ≤ M :=
          (le_csSup hfHolBdd.2 ⟨y j, rfl⟩).trans (le_max_right _ _)
        exact hinterp.trans (mul_le_mul_of_nonneg_right hhol_le (Real.rpow_nonneg
          (sub_nonneg.mpr (hx'Mono.monotone (Fin.mk_le_mk.mpr (by omega)))) _))
    have hspan_x := consecutive_span_product_le n r_x hn (by omega) μ_x hμx_pos x' hx'I hx'Mono
    have hscale := det_rpow_le_of_scale hn A_x a (fun _ ↦ 1) ha_pos (fun _ ↦ zero_lt_one)
      hM0 hspan_x (by simp : (∏ j : Fin n, (1 : ℝ)) ^ (1 / (n : ℝ)) ≤ 1) hAx_bound
    rw [hdet_eq]
    calc
      |A_x.det| ^ (1 / (n : ℝ))
          ≤ ((3 * (r_x : ℝ)) ^ μ_x * (n : ℝ) ^ (-μ_x)) * 1 * M * √(n : ℝ) := hscale
      _ = (3 * ((q_x : ℝ) + 1)) ^ μ_x * M * (n : ℝ) ^ ((1 / 2 : ℝ) - μ_x) := by
          rw [Real.sqrt_eq_rpow]
          have hpow : (n : ℝ) ^ (-μ_x) * (n : ℝ) ^ (1 / 2 : ℝ) =
              (n : ℝ) ^ ((1 / 2 : ℝ) - μ_x) := by rw [← Real.rpow_add hn_pos]; ring_nf
          simp only [r_x, Nat.cast_add, Nat.cast_one]
          linear_combination ((3 * ((q_x : ℝ) + 1)) ^ μ_x * M) * hpow

/-- **One-sided Hölder determinant bound on `[-1, 1]^2`**: for `n ≥ 1`, `q_x ∈ ℕ`, `0 < α_x`,
and `f : ℝ → ℝ → ℝ` with `HasPartialX q_x f`, `IsBoxSupBounded f`, and
`IsXHolderBounded (partialX q_x f) α_x`, any `n × n` sampled matrix at `x, y : Fin n → ℝ` in
`[-1, 1]` satisfies
`|\det [f(x_i, y_j)]|^{1/n} ≤ (3(q_x + 1))^{q_x + α_x} M n^{1/2 - (q_x + α_x)}`. -/
theorem holder_determinant_bound_oneSided
    (n q_x : ℕ) (hn : 1 ≤ n) (α_x : ℝ) (hαx0 : 0 < α_x)
    (f : ℝ → ℝ → ℝ) (hfx : HasPartialX q_x f) (hfSup : IsBoxSupBounded f)
    (hfHol : IsXHolderBounded (partialX q_x f) α_x)
    (x y : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) (hy : ∀ j, y j ∈ Set.Icc (-1 : ℝ) 1) :
    |(sampleMatrix f x y).det| ^ (1 / (n : ℝ)) ≤
      (3 * ((q_x : ℝ) + 1)) ^ ((q_x : ℝ) + α_x) *
        max (boxSupNorm f) (xHolderSeminorm (partialX q_x f) α_x) *
        (n : ℝ) ^ ((1 / 2 : ℝ) - ((q_x : ℝ) + α_x)) := by
  let Y := Set.Icc (-1 : ℝ) 1
  let fSub : ℝ → Y → ℝ := fun u v ↦ f u v.1
  let ySub : Fin n → Y := fun j ↦ ⟨y j, hy j⟩
  have hsupEq : {r | ∃ u ∈ Set.Icc (-1 : ℝ) 1, ∃ v : Y, r = |fSub u v|} =
      {r | ∃ u ∈ Set.Icc (-1 : ℝ) 1, ∃ v ∈ Set.Icc (-1 : ℝ) 1, r = |f u v|} := by
    ext r; simp [fSub, Y]
  have hholEq : {r | ∃ v : Y, r = holderSeminorm (fun u ↦ partialX q_x fSub u v) α_x} =
      {r | ∃ v ∈ Set.Icc (-1 : ℝ) 1, r = holderSeminorm (fun u ↦ partialX q_x f u v) α_x} := by
    ext r; simp only [Set.mem_ofPred_eq, Y]
    exact ⟨fun ⟨⟨v, hv⟩, hr⟩ ↦ ⟨v, hv, hr⟩, fun ⟨v, hv, hr⟩ ↦ ⟨⟨v, hv⟩, hr⟩⟩
  have hgen := holder_determinant_bound_oneSided_general n q_x hn α_x hαx0 fSub
    (fun v ↦ hfx v.1 v.2) (by rw [hsupEq]; exact hfSup)
    ⟨fun v ↦ hfHol.1 v.1 v.2, by rw [hholEq]; exact hfHol.2⟩ x hx ySub
  have hmat : sampleMatrix fSub x ySub = sampleMatrix f x y := rfl
  rw [hmat, hsupEq, hholEq] at hgen
  exact hgen

/-- **Mixed Hölder determinant bound on `[-1, 1]^2`**: for `n ≥ 1`, `q_x, q_y ∈ ℕ`,
`0 < α_x, α_y`, and `f : ℝ → ℝ → ℝ` with `HasPartialX q_x f`, `HasPartialY q_y f`,
`HasPartialY q_y (partialX q_x f)`, `IsBoxSupBounded f`, `IsXHolderBounded`, `IsYHolderBounded`,
and bounded mixed Hölder difference quotients for `∂_y^{q_y} ∂_x^{q_x} f`, any `n × n` sampled
matrix at `x, y : Fin n → ℝ` in `[-1, 1]` satisfies
`|\det [f(x_i, y_j)]|^{1/n} ≤ (3(q_x + 1))^{q_x + α_x} (3(q_y + 1))^{q_y + α_y} M n^{e}`
where `e = 1/2 - (q_x + α_x) - (q_y + α_y)`. -/
theorem holder_determinant_bound_mixed
    (n q_x q_y : ℕ) (hn : 1 ≤ n)
    (α_x α_y : ℝ) (hαx0 : 0 < α_x) (hαy0 : 0 < α_y)
    (f : ℝ → ℝ → ℝ) (hfx : HasPartialX q_x f) (hfy : HasPartialY q_y f)
    (hfxy : HasPartialY q_y (partialX q_x f)) (hfSup : IsBoxSupBounded f)
    (hfHolX : IsXHolderBounded (partialX q_x f) α_x)
    (hfHolY : IsYHolderBounded (partialY q_y f) α_y)
    (hfHolMix : BddAbove (mixHolderDiffSet (partialY q_y (partialX q_x f)) α_x α_y))
    (x y : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) (hy : ∀ j, y j ∈ Set.Icc (-1 : ℝ) 1) :
    |(sampleMatrix f x y).det| ^ (1 / (n : ℝ)) ≤
      (3 * ((q_x : ℝ) + 1)) ^ ((q_x : ℝ) + α_x) *
        (3 * ((q_y : ℝ) + 1)) ^ ((q_y : ℝ) + α_y) *
        max (max (boxSupNorm f) (xHolderSeminorm (partialX q_x f) α_x))
          (max (yHolderSeminorm (partialY q_y f) α_y)
            (mixHolderSeminorm (partialY q_y (partialX q_x f)) α_x α_y)) *
        (n : ℝ) ^ ((1 / 2 : ℝ) - ((q_x : ℝ) + α_x) - ((q_y : ℝ) + α_y)) := by
  let M : ℝ :=
    max (max (boxSupNorm f) (xHolderSeminorm (partialX q_x f) α_x))
      (max (yHolderSeminorm (partialY q_y f) α_y)
        (mixHolderSeminorm (partialY q_y (partialX q_x f)) α_x α_y))
  have hM0 : 0 ≤ M := le_trans (boxSupNorm_nonneg f) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hMsup : boxSupNorm f ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMx : xHolderSeminorm (partialX q_x f) α_x ≤ M :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hMy : yHolderSeminorm (partialY q_y f) α_y ≤ M :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hMmix : mixHolderSeminorm (partialY q_y (partialX q_x f)) α_x α_y ≤ M :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hxInj : Function.Injective x
  swap
  · obtain ⟨i₁, i₂, hxi, hi_ne⟩ := Function.not_injective_iff.mp hxInj
    have hdet0 : (sampleMatrix f x y).det = 0 :=
      Matrix.det_zero_of_row_eq hi_ne (by ext j; simp [hxi])
    rw [hdet0, abs_zero, Real.zero_rpow (by positivity)]
    positivity
  by_cases hyInj : Function.Injective y
  swap
  · obtain ⟨j₁, j₂, hyj, hj_ne⟩ := Function.not_injective_iff.mp hyInj
    have hdet0 : (sampleMatrix f x y).det = 0 :=
      Matrix.det_zero_of_column_eq hj_ne (fun i ↦ by simp [hyj])
    rw [hdet0, abs_zero, Real.zero_rpow (by positivity)]
    positivity
  · let σ : Equiv.Perm (Fin n) := Tuple.sort x
    let τ : Equiv.Perm (Fin n) := Tuple.sort y
    let x' : Fin n → ℝ := x ∘ σ
    let y' : Fin n → ℝ := y ∘ τ
    have hx'I : ∀ i, x' i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ hx (σ i)
    have hy'I : ∀ j, y' j ∈ Set.Icc (-1 : ℝ) 1 := fun j ↦ hy (τ j)
    have hx'Mono : StrictMono x' :=
      (Tuple.monotone_sort x).strictMono_of_injective (hxInj.comp σ.injective)
    have hy'Mono : StrictMono y' :=
      (Tuple.monotone_sort y).strictMono_of_injective (hyInj.comp τ.injective)
    let r_x : ℕ := q_x + 1
    let r_y : ℕ := q_y + 1
    let L_y : Matrix (Fin n) (Fin n) ℝ := lagrangeInterpMatrix y' q_y
    let A_y : Matrix (Fin n) (Fin n) ℝ := sampleMatrix f x' y' * L_y.transpose
    let A_tilde : Matrix (Fin n) (Fin n) ℝ := lagrangeInterpMatrix x' q_x * A_y
    have hdet_eq : |(sampleMatrix f x y).det| = |A_tilde.det| := by
      rw [← det_sampleMatrix_perm f x y σ, ← det_sampleMatrix_perm_right f x' y τ]
      have hAt_det : A_tilde.det = (sampleMatrix f x' y').det := by
        rw [Matrix.det_mul, Matrix.det_mul, det_lagrangeInterpMatrix, Matrix.det_transpose,
          det_lagrangeInterpMatrix, one_mul, mul_one]
      rw [hAt_det]
    let μ_x : ℝ := (q_x : ℝ) + α_x
    let μ_y : ℝ := (q_y : ℝ) + α_y
    have hAy_eq : ∀ i j : Fin n, A_y i j = if hj : j.val < r_y then f (x' i) (y' j) else
        f (x' i) (y' j) - ∑ ℓ : Fin (q_y + 1),
          f (x' i) (y' ⟨j.val - r_y + ℓ.val, by omega⟩) *
            lagrangeBasis (fun r : Fin (q_y + 1) ↦ y' ⟨j.val - r_y + r.val, by omega⟩)
              ℓ (y' j) := by
      intro i j
      have hmul : A_y i j = (L_y * (sampleMatrix f x' y').transpose) j i := by
        simp only [A_y, Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [hmul, lagrangeInterpMatrix_mul]
      split_ifs with hj <;> simp [r_y]
    have hAtilde_bound : ∀ i j : Fin n,
        |A_tilde i j| ≤ M * spanTerm x' r_x μ_x i * spanTerm y' r_y μ_y j := by
      intro i j
      dsimp [A_tilde]
      rw [lagrangeInterpMatrix_mul]
      split_ifs with hi
      · rw [show spanTerm x' r_x μ_x i = 1 from dite_eq_left hi, mul_one, hAy_eq i j]
        split_ifs with hj
        · rw [show spanTerm y' r_y μ_y j = 1 from dite_eq_left hj, mul_one]
          exact (abs_apply_le_boxSupNorm hfSup (hx'I i) (hy'I j)).trans hMsup
        · have hj_ge : r_y ≤ j.val := Nat.le_of_not_lt hj
          rw [show spanTerm y' r_y μ_y j = (y' j - y' ⟨j.val - r_y, by omega⟩) ^ μ_y
            from dite_eq_right hj]
          have hinterp := abs_window_lagrangeResidual_le y' hy'I hy'Mono hj_ge hαy0
            (fun s ↦ f (x' i) s) (hfy (x' i) (hx'I i)) (hfHolY.1 (x' i) (hx'I i))
          have hhol_le : holderSeminorm
              (iteratedDerivWithin q_y (fun s ↦ f (x' i) s) (Set.Icc (-1 : ℝ) 1)) α_y ≤ M :=
            (holderSeminorm_le_yHolderSeminorm hfHolY (hx'I i)).trans hMy
          exact hinterp.trans (mul_le_mul_of_nonneg_right hhol_le (Real.rpow_nonneg
            (sub_nonneg.mpr (hy'Mono.monotone (Fin.mk_le_mk.mpr (by omega)))) _))
      · have hi_ge : r_x ≤ i.val := Nat.le_of_not_lt hi
        rw [show spanTerm x' r_x μ_x i = (x' i - x' ⟨i.val - r_x, by omega⟩) ^ μ_x
          from dite_eq_right hi]
        by_cases hj : j.val < r_y
        · rw [show spanTerm y' r_y μ_y j = 1 from dite_eq_left hj, mul_one]
          have hAy_row : ∀ k : Fin n, A_y k j = f (x' k) (y' j) := fun k ↦ by
            rw [hAy_eq k j, dite_eq_left hj]
          simp_rw [hAy_row]
          have hinterp := abs_window_lagrangeResidual_le x' hx'I hx'Mono hi_ge hαx0
            (fun t ↦ f t (y' j)) (hfx (y' j) (hy'I j)) (hfHolX.1 (y' j) (hy'I j))
          have hhol_le : holderSeminorm
              (iteratedDerivWithin q_x (fun t ↦ f t (y' j)) (Set.Icc (-1 : ℝ) 1)) α_x ≤ M :=
            (holderSeminorm_le_xHolderSeminorm hfHolX (hy'I j)).trans hMx
          exact hinterp.trans (mul_le_mul_of_nonneg_right hhol_le (Real.rpow_nonneg
            (sub_nonneg.mpr (hx'Mono.monotone (Fin.mk_le_mk.mpr (by omega)))) _))
        · have hj_ge : r_y ≤ j.val := Nat.le_of_not_lt hj
          rw [show spanTerm y' r_y μ_y j = (y' j - y' ⟨j.val - r_y, by omega⟩) ^ μ_y
            from dite_eq_right hj]
          let ξ : Fin (q_x + 2) → ℝ := fun k ↦ x' ⟨i.val - r_x + k.val, by omega⟩
          let η : Fin (q_y + 2) → ℝ := fun k ↦ y' ⟨j.val - r_y + k.val, by omega⟩
          have hξMono : StrictMono ξ := fun k₁ k₂ hk ↦ hx'Mono (Fin.mk_lt_mk.mpr (by omega))
          have hηMono : StrictMono η := fun k₁ k₂ hk ↦ hy'Mono (Fin.mk_lt_mk.mpr (by omega))
          have hlastX : ξ (Fin.last (q_x + 1)) = x' i := by
            refine congrArg x' (Fin.ext ?_); simp [r_x]; omega
          have hlastY : η (Fin.last (q_y + 1)) = y' j := by
            refine congrArg y' (Fin.ext ?_); simp [r_y]; omega
          have h0X : ξ 0 = x' ⟨i.val - r_x, by omega⟩ := rfl
          have h0Y : η 0 = y' ⟨j.val - r_y, by omega⟩ := rfl
          have hAy_row : ∀ k : Fin n, A_y k j =
              lagrangeResidualY (fun ℓ : Fin (q_y + 1) ↦ η ℓ.castSucc) f
                (x' k) (η (Fin.last (q_y + 1))) := fun k ↦ by
            rw [hAy_eq k j, dite_eq_right hj]
            simp only [lagrangeResidualY_def, lagrangeResidual_def, lagrangeInterp_def,
              hlastY, η, r_y]
            rfl
          have hresXY :
              A_y i j - ∑ ℓ : Fin (q_x + 1),
                  A_y ⟨i.val - r_x + ℓ.val, by omega⟩ j *
                    lagrangeBasis (fun r : Fin (q_x + 1) ↦ x' ⟨i.val - r_x + r.val, by omega⟩)
                      ℓ (x' i) =
                lagrangeResidualX (fun ℓ : Fin (q_x + 1) ↦ ξ ℓ.castSucc)
                  (lagrangeResidualY (fun ℓ : Fin (q_y + 1) ↦ η ℓ.castSucc) f)
                  (ξ (Fin.last (q_x + 1))) (η (Fin.last (q_y + 1))) := by
            simp_rw [hAy_row]
            simp only [lagrangeResidualX_def, lagrangeResidual_def, lagrangeInterp_def,
              hlastX, ξ, r_x]
            rfl
          rw [hresXY, ← hlastX, ← h0X, ← hlastY, ← h0Y]
          have hinterp := bivariate_holder_interpolation_bound q_x q_y α_x α_y hαx0 hαy0
            f hfx hfxy hfHolMix ξ (fun k ↦ hx'I _) hξMono η (fun k ↦ hy'I _) hηMono
          exact hinterp.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hMmix (Real.rpow_nonneg
              (sub_nonneg.mpr (hξMono.monotone (Fin.zero_le _))) _))
            (Real.rpow_nonneg (sub_nonneg.mpr (hηMono.monotone (Fin.zero_le _))) _))
    let a : Fin n → ℝ := fun i ↦ spanTerm x' r_x μ_x i
    let b : Fin n → ℝ := fun j ↦ spanTerm y' r_y μ_y j
    have hscale := det_rpow_le_of_scale hn A_tilde a b
      (spanTerm_pos (by omega : 1 ≤ r_x) μ_x x' hx'Mono)
      (spanTerm_pos (by omega : 1 ≤ r_y) μ_y y' hy'Mono) hM0
      (consecutive_span_product_le n r_x hn (by omega) μ_x (by positivity) x' hx'I hx'Mono)
      (consecutive_span_product_le n r_y hn (by omega) μ_y (by positivity) y' hy'I hy'Mono)
      hAtilde_bound
    rw [hdet_eq]
    calc
      |A_tilde.det| ^ (1 / (n : ℝ))
          ≤ ((3 * (r_x : ℝ)) ^ μ_x * (n : ℝ) ^ (-μ_x)) *
              ((3 * (r_y : ℝ)) ^ μ_y * (n : ℝ) ^ (-μ_y)) * M * √(n : ℝ) := hscale
      _ = (3 * ((q_x : ℝ) + 1)) ^ μ_x * (3 * ((q_y : ℝ) + 1)) ^ μ_y * M *
            (n : ℝ) ^ ((1 / 2 : ℝ) - μ_x - μ_y) := by
          rw [Real.sqrt_eq_rpow]
          have hpow : ((n : ℝ) ^ (-μ_x) * (n : ℝ) ^ (-μ_y)) * (n : ℝ) ^ (1 / 2 : ℝ) =
              (n : ℝ) ^ ((1 / 2 : ℝ) - μ_x - μ_y) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; ring_nf
          simp only [r_x, r_y, Nat.cast_add, Nat.cast_one]
          linear_combination ((3 * ((q_x : ℝ) + 1)) ^ μ_x * (3 * ((q_y : ℝ) + 1)) ^ μ_y * M) * hpow

end HolderDeterminantBounds

section FunctionalHolderRates

/-- **One-sided Hölder convergence rate for functional pivoted LU**: under approximate greedy
pivoting with parameter `γ ∈ (0, 1]` and `n ≥ 1` nonzero pivots on `[-1, 1]^2`, if `∂_x^{q_x} f`
exists and is uniformly `α_x`-Hölder continuous in `x` (`0 < α_x`), then the minimum
`L^∞([-1, 1]^2)` residual norm over the first `n` steps is bounded by
`γ⁻¹ (3(q_x + 1))^{q_x + α_x} M n^{1/2 - (q_x + α_x)}`. -/
theorem func_lu_holder_rate_oneSided
    (n q_x : ℕ) (hn : 1 ≤ n) (α_x : ℝ) (hαx0 : 0 < α_x)
    (f : ℝ → ℝ → ℝ)
    (hfx : HasPartialX q_x f) (hfSup : IsBoxSupBounded f)
    (hfHol : IsXHolderBounded (partialX q_x f) α_x)
    (x y : ℕ → Set.Icc (-1 : ℝ) 1) (γ : ℝ)
    (hpiv : ∀ k < n, funcLUPivot (fun u v : Set.Icc (-1 : ℝ) 1 ↦ f u.1 v.1) x y k ≠ 0)
    (hgreedy : IsApproxGreedyFuncLU (fun u v : Set.Icc (-1 : ℝ) 1 ↦ f u.1 v.1) x y γ n) :
    Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n ↦
          funcSupNorm (funcLUResidual (fun u v : Set.Icc (-1 : ℝ) 1 ↦ f u.1 v.1) x y k)) ≤
      γ⁻¹ * (3 * ((q_x : ℝ) + 1)) ^ ((q_x : ℝ) + α_x) *
        max (boxSupNorm f) (xHolderSeminorm (partialX q_x f) α_x) *
        (n : ℝ) ^ ((1 / 2 : ℝ) - ((q_x : ℝ) + α_x)) := by
  have hγ0 : 0 < γ := hgreedy.1
  have hlu := func_lu_min_norm_le_det (fun u v : Set.Icc (-1 : ℝ) 1 ↦ f u.1 v.1)
    x y γ n hn hpiv hgreedy
  have hdet := holder_determinant_bound_oneSided n q_x hn α_x hαx0 f hfx hfSup hfHol
    (fun k : Fin n ↦ (x k).1) (fun k : Fin n ↦ (y k).1) (fun k ↦ (x k).2) (fun k ↦ (y k).2)
  exact (hlu.trans (mul_le_mul_of_nonneg_left hdet (inv_nonneg.mpr hγ0.le))).trans_eq (by ring)

/-- **Mixed Hölder convergence rate for functional pivoted LU**: under approximate greedy pivoting
with parameter `γ ∈ (0, 1]` and `n ≥ 1` nonzero pivots on `[-1, 1]^2`, if `∂_x^{q_x} f`,
`∂_y^{q_y} f`, and `∂_y^{q_y} ∂_x^{q_x} f` exist with bounded mixed `(α_x, α_y)`-Hölder
seminorm (`0 < α_x, α_y`), then the minimum `L^∞([-1, 1]^2)` residual norm over the first
`n` steps is bounded by
`γ⁻¹ (3(q_x + 1))^{q_x + α_x} (3(q_y + 1))^{q_y + α_y} M n^{1/2 - (q_x + α_x) - (q_y + α_y)}`. -/
theorem func_lu_holder_rate_mixed
    (n q_x q_y : ℕ) (hn : 1 ≤ n)
    (α_x α_y : ℝ) (hαx0 : 0 < α_x) (hαy0 : 0 < α_y)
    (f : ℝ → ℝ → ℝ)
    (hfx : HasPartialX q_x f) (hfy : HasPartialY q_y f)
    (hfxy : HasPartialY q_y (partialX q_x f)) (hfSup : IsBoxSupBounded f)
    (hfHolX : IsXHolderBounded (partialX q_x f) α_x)
    (hfHolY : IsYHolderBounded (partialY q_y f) α_y)
    (hfHolMix : BddAbove (mixHolderDiffSet (partialY q_y (partialX q_x f)) α_x α_y))
    (x y : ℕ → Set.Icc (-1 : ℝ) 1) (γ : ℝ)
    (hpiv : ∀ k < n, funcLUPivot (fun u v : Set.Icc (-1 : ℝ) 1 ↦ f u.1 v.1) x y k ≠ 0)
    (hgreedy : IsApproxGreedyFuncLU (fun u v : Set.Icc (-1 : ℝ) 1 ↦ f u.1 v.1) x y γ n) :
    Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n ↦
          funcSupNorm (funcLUResidual (fun u v : Set.Icc (-1 : ℝ) 1 ↦ f u.1 v.1) x y k)) ≤
      γ⁻¹ * (3 * ((q_x : ℝ) + 1)) ^ ((q_x : ℝ) + α_x) *
        (3 * ((q_y : ℝ) + 1)) ^ ((q_y : ℝ) + α_y) *
        max (max (boxSupNorm f) (xHolderSeminorm (partialX q_x f) α_x))
          (max (yHolderSeminorm (partialY q_y f) α_y)
            (mixHolderSeminorm (partialY q_y (partialX q_x f)) α_x α_y)) *
        (n : ℝ) ^ ((1 / 2 : ℝ) - ((q_x : ℝ) + α_x) - ((q_y : ℝ) + α_y)) := by
  have hγ0 : 0 < γ := hgreedy.1
  have hlu := func_lu_min_norm_le_det (fun u v : Set.Icc (-1 : ℝ) 1 ↦ f u.1 v.1)
    x y γ n hn hpiv hgreedy
  have hdet := holder_determinant_bound_mixed n q_x q_y hn α_x α_y hαx0 hαy0 f
    hfx hfy hfxy hfSup hfHolX hfHolY hfHolMix
    (fun k : Fin n ↦ (x k).1) (fun k : Fin n ↦ (y k).1) (fun k ↦ (x k).2) (fun k ↦ (y k).2)
  exact (hlu.trans (mul_le_mul_of_nonneg_left hdet (inv_nonneg.mpr hγ0.le))).trans_eq (by ring)

end FunctionalHolderRates

section NonVacuityWitness

private lemma compactSpace_Icc_unit : CompactSpace (Set.Icc (-1 : ℝ) 1) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

private lemma nonempty_Icc_unit : Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩

/-- Concrete benchmark witness `f(x, y) = x^2 y^2 + 2` on `[-1, 1]^2` verifying joint
satisfiability of all Hölder regularity hypotheses, strict positivity of all four seminorms, and
exact greedy functional pivoted LU with nonzero pivots. -/
theorem exists_holder_determinant_witness :
    ∃ (f : ℝ → ℝ → ℝ) (x y : ℕ → Set.Icc (-1 : ℝ) 1),
      HasPartialX 1 f ∧ HasPartialY 1 f ∧ HasPartialY 1 (partialX 1 f) ∧
      IsBoxSupBounded f ∧ IsXHolderBounded (partialX 1 f) 1 ∧
      IsYHolderBounded (partialY 1 f) 1 ∧
      BddAbove (mixHolderDiffSet (partialY 1 (partialX 1 f)) 1 1) ∧
      0 < boxSupNorm f ∧ 0 < xHolderSeminorm (partialX 1 f) 1 ∧
      0 < yHolderSeminorm (partialY 1 f) 1 ∧
      0 < mixHolderSeminorm (partialY 1 (partialX 1 f)) 1 1 ∧
      (∀ k < 2, funcLUPivot (fun u v : Set.Icc (-1 : ℝ) 1 ↦ f u.1 v.1) x y k ≠ 0) ∧
      IsApproxGreedyFuncLU (fun u v : Set.Icc (-1 : ℝ) 1 ↦ f u.1 v.1) x y 1 2 := by
  let f : ℝ → ℝ → ℝ := fun u v ↦ u ^ 2 * v ^ 2 + 2
  let p1 : Set.Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
  let p0 : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  let x : ℕ → Set.Icc (-1 : ℝ) 1 := fun k ↦ if k = 0 then p1 else p0
  let y : ℕ → Set.Icc (-1 : ℝ) 1 := fun k ↦ if k = 0 then p1 else p0
  let fBox : Set.Icc (-1 : ℝ) 1 → Set.Icc (-1 : ℝ) 1 → ℝ := fun u v ↦ f u.1 v.1
  have hcomp : CompactSpace (Set.Icc (-1 : ℝ) 1) := compactSpace_Icc_unit
  have hne : Nonempty (Set.Icc (-1 : ℝ) 1) := nonempty_Icc_unit
  have hI_unique : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hfCont : Continuous (Function.uncurry fBox) :=
    Continuous.add (Continuous.mul ((continuous_subtype_val.comp continuous_fst).pow 2)
      ((continuous_subtype_val.comp continuous_snd).pow 2)) continuous_const
  have hfx : HasPartialX 1 f := fun _ _ ↦
    ((contDiffOn_id.pow 2).mul contDiffOn_const).add contDiffOn_const
  have hfy : HasPartialY 1 f := fun _ _ ↦
    (contDiffOn_const.mul (contDiffOn_id.pow 2)).add contDiffOn_const
  have hpx_eq : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ v : ℝ,
      partialX 1 f u v = 2 * u * v ^ 2 := fun u hu v ↦ by
    rw [partialX_def, iteratedDerivWithin_one]
    have hd : HasDerivAt (fun t ↦ t ^ 2 * v ^ 2 + 2) (2 * u * v ^ 2) u := by
      simpa using ((hasDerivAt_pow 2 u).mul_const (v ^ 2)).add_const 2
    exact hd.hasDerivWithinAt.derivWithin (hI_unique u hu)
  have hpy_eq : ∀ u : ℝ, ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      partialY 1 f u v = 2 * u ^ 2 * v := fun u v hv ↦ by
    rw [partialY_def, iteratedDerivWithin_one]
    have hd : HasDerivAt (fun s ↦ u ^ 2 * s ^ 2 + 2) (2 * u ^ 2 * v) v := by
      convert ((hasDerivAt_pow 2 v).const_mul (u ^ 2)).add_const 2 using 1; ring
    exact hd.hasDerivWithinAt.derivWithin (hI_unique v hv)
  have hfxy : HasPartialY 1 (partialX 1 f) := fun u hu ↦
    (ContDiffOn.mul contDiffOn_const (contDiffOn_id.pow 2)).congr (fun v _ ↦ hpx_eq u hu v)
  have hpxy_eq : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      partialY 1 (partialX 1 f) u v = 4 * u * v := fun u hu v hv ↦ by
    rw [partialY_def, iteratedDerivWithin_one, derivWithin_congr
      (fun s _ ↦ hpx_eq u hu s : Set.EqOn (fun s ↦ partialX 1 f u s) (fun s ↦ 2 * u * s ^ 2)
        (Set.Icc (-1 : ℝ) 1)) (hpx_eq u hu v)]
    have hd : HasDerivAt (fun s ↦ 2 * u * s ^ 2) (4 * u * v) v := by
      convert (hasDerivAt_pow 2 v).const_mul (2 * u) using 1; ring
    exact hd.hasDerivWithinAt.derivWithin (hI_unique v hv)
  have hfSup : IsBoxSupBounded f := ⟨3, by
    rintro _ ⟨u, hu, v, hv, rfl⟩
    have huv : u ^ 2 * v ^ 2 ≤ 1 :=
      (mul_le_mul (by nlinarith [hu.1, hu.2]) (by nlinarith [hv.1, hv.2])
        (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
    dsimp [f]; rw [abs_of_nonneg (by positivity)]; linarith⟩
  have hmem_unit : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧ (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hbox_pos : 0 < boxSupNorm f := by
    have hmem : |f 1 1| ∈ {r | ∃ u ∈ Set.Icc (-1 : ℝ) 1, ∃ v ∈ Set.Icc (-1 : ℝ) 1, r = |f u v|} :=
      ⟨1, hmem_unit.1, 1, hmem_unit.1, rfl⟩
    have hle : (3 : ℝ) ≤ boxSupNorm f :=
      (by dsimp [f]; norm_num : |f 1 1| = 3) ▸ le_csSup hfSup hmem
    linarith
  have hlin_hol : ∀ c ∈ Set.Icc (-1 : ℝ) 1, ∀ g : ℝ → ℝ,
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, g t = 2 * c ^ 2 * t) →
      BddAbove (holderDiffSet g 1) ∧ holderSeminorm g 1 ≤ 2 := fun c hc g hg ↦
    holderDiffSet_bddAbove_and_le (by norm_num) fun u hu u' hu' ↦ by
      rw [hg u hu, hg u' hu', Real.rpow_one,
        show 2 * c ^ 2 * u - 2 * c ^ 2 * u' = (2 * c ^ 2) * (u - u') by ring,
        abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (by nlinarith [hc.1, hc.2]) (abs_nonneg _)
  have hfHolX : IsXHolderBounded (partialX 1 f) 1 :=
    ⟨fun v hv ↦ (hlin_hol v hv _ fun u hu ↦ by rw [hpx_eq u hu v]; ring).1,
      ⟨2, by
        rintro _ ⟨v, hv, rfl⟩
        exact (hlin_hol v hv _ fun u hu ↦ by rw [hpx_eq u hu v]; ring).2⟩⟩
  have hx_pos : 0 < xHolderSeminorm (partialX 1 f) 1 := by
    have hmem : |partialX 1 f 1 1 - partialX 1 f 0 1| / |(1 : ℝ) - 0| ^ (1 : ℝ) ∈
        holderDiffSet (fun u ↦ partialX 1 f u 1) 1 :=
      ⟨1, hmem_unit.1, 0, hmem_unit.2, one_ne_zero, rfl⟩
    have hval : |partialX 1 f 1 1 - partialX 1 f 0 1| / |(1 : ℝ) - 0| ^ (1 : ℝ) = 2 := by
      rw [hpx_eq 1 hmem_unit.1 1, hpx_eq 0 hmem_unit.2 1]; norm_num
    linarith [(hval ▸ le_csSup (hfHolX.1 1 hmem_unit.1) hmem).trans
      (holderSeminorm_le_xHolderSeminorm hfHolX hmem_unit.1)]
  have hfHolY : IsYHolderBounded (partialY 1 f) 1 :=
    ⟨fun u hu ↦ (hlin_hol u hu _ fun v hv ↦ hpy_eq u v hv).1,
      ⟨2, by rintro _ ⟨u, hu, rfl⟩; exact (hlin_hol u hu _ fun v hv ↦ hpy_eq u v hv).2⟩⟩
  have hy_pos : 0 < yHolderSeminorm (partialY 1 f) 1 := by
    have hmem : |partialY 1 f 1 1 - partialY 1 f 1 0| / |(1 : ℝ) - 0| ^ (1 : ℝ) ∈
        holderDiffSet (fun v ↦ partialY 1 f 1 v) 1 :=
      ⟨1, hmem_unit.1, 0, hmem_unit.2, one_ne_zero, rfl⟩
    have hval : |partialY 1 f 1 1 - partialY 1 f 1 0| / |(1 : ℝ) - 0| ^ (1 : ℝ) = 2 := by
      rw [hpy_eq 1 1 hmem_unit.1, hpy_eq 1 0 hmem_unit.2]; norm_num
    linarith [(hval ▸ le_csSup (hfHolY.1 1 hmem_unit.1) hmem).trans
      (holderSeminorm_le_yHolderSeminorm hfHolY hmem_unit.1)]
  have hfHolMix : BddAbove (mixHolderDiffSet (partialY 1 (partialX 1 f)) 1 1) := ⟨4, by
    rintro _ ⟨u, hu, u', hu', v, hv, v', hv', huu', hvv', rfl⟩
    rw [hpxy_eq u hu v hv, hpxy_eq u' hu' v hv, hpxy_eq u hu v' hv', hpxy_eq u' hu' v' hv',
      Real.rpow_one, Real.rpow_one,
      show 4 * u * v - 4 * u' * v - 4 * u * v' + 4 * u' * v' = 4 * ((u - u') * (v - v')) by ring,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      mul_div_cancel_right₀ _ (mul_pos (abs_sub_pos.mpr huu') (abs_sub_pos.mpr hvv')).ne']⟩
  have hmix_pos : 0 < mixHolderSeminorm (partialY 1 (partialX 1 f)) 1 1 := by
    let K := partialY 1 (partialX 1 f)
    have hmem : |K 1 1 - K 0 1 - K 1 0 + K 0 0| /
        (|(1 : ℝ) - 0| ^ (1 : ℝ) * |(1 : ℝ) - 0| ^ (1 : ℝ)) ∈ mixHolderDiffSet K 1 1 :=
      ⟨1, hmem_unit.1, 0, hmem_unit.2, 1, hmem_unit.1, 0, hmem_unit.2,
        one_ne_zero, one_ne_zero, rfl⟩
    have hval : |K 1 1 - K 0 1 - K 1 0 + K 0 0| /
        (|(1 : ℝ) - 0| ^ (1 : ℝ) * |(1 : ℝ) - 0| ^ (1 : ℝ)) = 4 := by
      simp only [K]
      rw [hpxy_eq 1 hmem_unit.1 1 hmem_unit.1, hpxy_eq 0 hmem_unit.2 1 hmem_unit.1,
        hpxy_eq 1 hmem_unit.1 0 hmem_unit.2, hpxy_eq 0 hmem_unit.2 0 hmem_unit.2]; norm_num
    linarith [(hval ▸ le_csSup hfHolMix hmem : (4 : ℝ) ≤ mixHolderSeminorm K 1 1)]
  have hpiv0 : funcLUPivot fBox x y 0 = 3 := by
    rw [funcLUPivot_def, funcLUResidual_zero]
    simp [fBox, f, x, y, p1]
    norm_num
  have hres1 : ∀ u v : Set.Icc (-1 : ℝ) 1,
      funcLUResidual fBox x y 1 u v = 2 / 3 * (1 - (u : ℝ) ^ 2) * (1 - (v : ℝ) ^ 2) := fun u v ↦ by
    simp only [funcLUResidual_succ, funcLUResidual_zero, fBox, f, x, y, p1]; norm_num; ring
  have hpiv1 : funcLUPivot fBox x y 1 = 2 / 3 := by rw [funcLUPivot_def, hres1]; simp [x, y, p0]
  have hpiv : ∀ k < 2, funcLUPivot fBox x y k ≠ 0 := fun k hk ↦ by
    rcases k with _ | _ | k <;> [ (rw [hpiv0]; norm_num); (rw [hpiv1]; norm_num); omega ]
  have hsup0 : funcSupNorm (funcLUResidual fBox x y 0) ≤ 3 :=
    (funcSupNorm_le_iff (bddAbove_range_abs_funcLUResidual hfCont x y 0
      (fun m hm ↦ absurd hm (Nat.not_lt_zero m)))).2 fun u v ↦ by
      have huv : (u : ℝ) ^ 2 * (v : ℝ) ^ 2 ≤ 1 :=
        (mul_le_mul (by nlinarith [u.2.1, u.2.2]) (by nlinarith [v.2.1, v.2.2])
          (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
      simp only [funcLUResidual_zero, fBox, f]; rw [abs_of_nonneg (by positivity)]; linarith
  have hsup1 : funcSupNorm (funcLUResidual fBox x y 1) ≤ 2 / 3 :=
    (funcSupNorm_le_iff (bddAbove_range_abs_funcLUResidual hfCont x y 1
      (fun m hm ↦ hpiv m (Nat.lt_succ_of_lt hm)))).2 fun u v ↦ by
      have hu0 : 0 ≤ 1 - (u : ℝ) ^ 2 := by nlinarith [u.2.1, u.2.2]
      have hv0 : 0 ≤ 1 - (v : ℝ) ^ 2 := by nlinarith [v.2.1, v.2.2]
      rw [hres1, abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg (u : ℝ), sq_nonneg (v : ℝ)]
  have hgreedy : IsApproxGreedyFuncLU fBox x y 1 2 := by
    refine ⟨zero_lt_one, le_rfl, fun k hk ↦ ?_⟩
    rcases k with _ | _ | k
    · rw [hpiv0, funcLUResidual_zero, one_mul, abs_of_pos (by norm_num)]
      rw [funcLUResidual_zero] at hsup0; linarith
    · rw [hpiv1, one_mul, abs_of_pos (by norm_num)]; linarith
    · omega
  exact ⟨f, x, y, hfx, hfy, hfxy, hfSup, hfHolX, hfHolY, hfHolMix,
    hbox_pos, hx_pos, hy_pos, hmix_pos, hpiv, hgreedy⟩

end NonVacuityWitness

end Papers.arxiv_2607_26863
