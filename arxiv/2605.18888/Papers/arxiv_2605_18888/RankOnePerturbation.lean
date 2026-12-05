/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Airat Bikchentaev, Trung Hoa Dinh, Anh Vu
   Le, Mohammad Sal Moslehian, "Spectral geometric mean and trace characterizations",
   arXiv:2605.18888 (v1), https://arxiv.org/abs/2605.18888. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_18888/README.md.
-/
module

public import Papers.arxiv_2605_18888.Preliminaries

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Rank-One Perturbation Witness for Non-Tracial Positive Linear Functionals

This module formalizes Section 3.1 ("Rank-one perturbation witness", lines 170–301) of
Bikchentaev, Dinh, Le, and Moslehian, *Spectral geometric mean and trace characterizations*
(`arXiv:2605.18888v1`):

1. The rank-one perturbation witness
   $F(S; u, v) = 2 |\langle u, v \rangle| \langle u, S u \rangle - \langle u, S u \rangle -
   \langle v, S v \rangle$ (`rankOnePerturbationWitness`) and its trace form
   (`rankOnePerturbationWitness_eq_trace`).
2. Explicit formulas for the positive operator square root of a rank-one outer product
   (`cfcSqrt_ketBra`) and of a regularized rank-one perturbation
   $\varepsilon I + t |u\rangle\langle u|$ (`cfcSqrt_smul_one_add_smul_ketBra`).
3. Proposition 3.1 (`exists_posDef_gt_half_add_of_not_scalar`): if
   $\varphi(X) = \mathrm{Tr}(SX)$ is a positive linear functional on $\mathbb{M}_n(\mathbb{C})$
   with $S > 0$ not a scalar multiple of the identity, then there exist positive definite
   matrices $A, B$ such that
   $\varphi((A^{1/2} B A^{1/2})^{1/2}) > \frac{\varphi(A) + \varphi(B)}{2}$.

## Main declarations

- `Papers.arxiv_2605_18888.rankOnePerturbationWitness`,
  `Papers.arxiv_2605_18888.rankOnePerturbationWitness_eq_trace`: Eq..
- `Papers.arxiv_2605_18888.cfcSqrt_smul_one_add_smul_ketBra`,
  `Papers.arxiv_2605_18888.cfcSqrt_ketBra`: square roots of rank-one operators.
- `Papers.arxiv_2605_18888.exists_posDef_gt_half_add_of_not_scalar`: Proposition 3.1
  (`\label{eq:target}`, lines 293–301).

## Source correspondence

- `arXiv:2605.18888v1`, Section 3.1 (`Dinh-Le-Moslehian-Bikchentaev_POS-revision1-final__1_.tex`,
  lines 204–233): `rankOnePerturbationWitness`, `rankOnePerturbationWitness_eq_trace`,
  `cfcSqrt_ketBra`, `cfcSqrt_smul_one_add_smul_ketBra`.
- `arXiv:2605.18888v1`, Section 3.1, Proposition 3.1 (`\label{eq:target}`, lines 293–301):
  `exists_posDef_gt_half_add_of_not_scalar`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2605_18888

/-! ### Rank-One Perturbation Witness and Operator Square Roots -/

section RankOneSquareRoots

/-- The rank-one perturbation witness
`2 * ‖star u ⬝ᵥ v‖ * (star u ⬝ᵥ (S *ᵥ u)) - star u ⬝ᵥ (S *ᵥ u) - star v ⬝ᵥ (S *ᵥ v)`
measuring the violation of the trace inequality on rank-one states. -/
def rankOnePerturbationWitness {n : Type*} [Fintype n] (S : Matrix n n ℂ) (u v : n → ℂ) : ℂ :=
  (2 * ‖star u ⬝ᵥ v‖ : ℂ) * (star u ⬝ᵥ (S *ᵥ u)) - (star u ⬝ᵥ (S *ᵥ u)) - (star v ⬝ᵥ (S *ᵥ v))

/-- Trace formulation of `rankOnePerturbationWitness` in terms of `ketBra u` and `ketBra v`. -/
theorem rankOnePerturbationWitness_eq_trace {n : Type*} [Fintype n]
    (S : Matrix n n ℂ) (u v : n → ℂ) :
    rankOnePerturbationWitness S u v =
      2 * (S * (‖star u ⬝ᵥ v‖ • ketBra u)).trace - (S * ketBra u).trace - (S * ketBra v).trace := by
  rw [rankOnePerturbationWitness, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
    trace_mul_ketBra, trace_mul_ketBra]
  ring

/-- Operator square root of a regularized rank-one projection `(ε : ℂ) • 1 + (t : ℂ) • ketBra u`
for a unit vector `u` (`star u ⬝ᵥ u = 1`) and `0 ≤ ε`, `0 ≤ t`. -/
theorem cfcSqrt_smul_one_add_smul_ketBra {n : Type*} [Fintype n] [DecidableEq n]
    {u : n → ℂ} (hu : star u ⬝ᵥ u = 1) {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    CFC.sqrt ((ε : ℂ) • (1 : Matrix n n ℂ) + (t : ℂ) • ketBra u) =
      (Real.sqrt ε : ℂ) • 1 + ((Real.sqrt (ε + t) - Real.sqrt ε) : ℂ) • ketBra u := by
  have hεt : 0 ≤ ε + t := add_nonneg hε ht
  have hdiff : 0 ≤ Real.sqrt (ε + t) - Real.sqrt ε :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (le_add_of_nonneg_right ht))
  have hpsd : ((Real.sqrt ε : ℂ) • (1 : Matrix n n ℂ) +
      ((Real.sqrt (ε + t) - Real.sqrt ε) : ℂ) • ketBra u).PosSemidef :=
    (Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨Real.sqrt_nonneg ε, rfl⟩)).add
      ((posSemidef_ketBra u).smul (Complex.nonneg_iff.mpr ⟨hdiff, by simp⟩))
  refine CFC.sqrt_unique ?_ (Matrix.nonneg_iff_posSemidef.mpr hpsd)
  have hsq_real : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε
  have hsq_sum : Real.sqrt (ε + t) * Real.sqrt (ε + t) = ε + t := Real.mul_self_sqrt hεt
  have hcoeff :
      (Real.sqrt ε : ℂ) * ((Real.sqrt (ε + t) - Real.sqrt ε) : ℂ) +
        ((Real.sqrt (ε + t) - Real.sqrt ε) : ℂ) * (Real.sqrt ε : ℂ) +
        ((Real.sqrt (ε + t) - Real.sqrt ε) : ℂ) * ((Real.sqrt (ε + t) - Real.sqrt ε) : ℂ) =
      (t : ℂ) := by
    norm_cast
    linear_combination hsq_sum - hsq_real
  calc ((Real.sqrt ε : ℂ) • (1 : Matrix n n ℂ) +
          ((Real.sqrt (ε + t) - Real.sqrt ε) : ℂ) • ketBra u) *
        ((Real.sqrt ε : ℂ) • (1 : Matrix n n ℂ) +
          ((Real.sqrt (ε + t) - Real.sqrt ε) : ℂ) • ketBra u)
      = ((Real.sqrt ε : ℂ) * (Real.sqrt ε : ℂ)) • (1 : Matrix n n ℂ) +
          ((Real.sqrt ε : ℂ) * ((Real.sqrt (ε + t) - Real.sqrt ε) : ℂ) +
            ((Real.sqrt (ε + t) - Real.sqrt ε) : ℂ) * (Real.sqrt ε : ℂ) +
            ((Real.sqrt (ε + t) - Real.sqrt ε) : ℂ) *
              ((Real.sqrt (ε + t) - Real.sqrt ε) : ℂ)) • ketBra u := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, ketBra_mul_self_of_dotProduct_eq_one hu, smul_add,
          add_smul, smul_smul]
        abel_nf
    _ = (ε : ℂ) • (1 : Matrix n n ℂ) + (t : ℂ) • ketBra u := by
        rw [← Complex.ofReal_mul, hsq_real, hcoeff]

/-- Operator square root of a rank-one outer product `ketBra w`. -/
theorem cfcSqrt_ketBra {n : Type*} [Fintype n] [DecidableEq n] (w : n → ℂ) :
    CFC.sqrt ((1 : Matrix n n ℂ) * ketBra w) =
      (((Real.sqrt (star w ⬝ᵥ w).re)⁻¹ : ℝ) : ℂ) • ketBra w := by
  rw [Matrix.one_mul]
  by_cases hw : w = 0
  · subst hw
    have hk0 : ketBra (0 : n → ℂ) = 0 := by ext i j; simp
    simp [hk0]
  · have hnorm_pos : 0 < (star w ⬝ᵥ w).re := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
      refine Finset.sum_pos' (fun j _ ↦ by
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add, ← sq]
        positivity) ⟨i, Finset.mem_univ i, ?_⟩
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add, ← sq]
      by_cases hre : (w i).re = 0
      · have him : (w i).im ≠ 0 := fun him ↦ hi (Complex.ext hre him)
        positivity
      · positivity
    have him : (star w ⬝ᵥ w).im = 0 := by
      simp [dotProduct, Complex.mul_im, mul_comm]
    set r : ℝ := Real.sqrt (star w ⬝ᵥ w).re
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hnorm_pos
    have hdot_eq : star w ⬝ᵥ w = ((r * r : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [r, Real.mul_self_sqrt hnorm_pos.le]
      · norm_cast
    have hpsd : ((((r⁻¹ : ℝ) : ℂ)) • ketBra w).PosSemidef :=
      (posSemidef_ketBra w).smul (Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr hr_pos.le, rfl⟩)
    refine CFC.sqrt_unique ?_ (Matrix.nonneg_iff_posSemidef.mpr hpsd)
    rw [Matrix.smul_mul, Matrix.mul_smul, ketBra_mul_ketBra, smul_smul, smul_smul, hdot_eq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, ketBra_apply, Pi.star_apply,
      smul_eq_mul]
    push_cast
    field_simp [hr_pos.ne']

end RankOneSquareRoots

/-! ### Private Helpers for Proposition 3.1 -/

section Helpers

/-- Conjugation of a rank-one outer product `ketBra v` by a Hermitian matrix `R`. -/
private lemma hermitian_mul_ketBra_mul {n : Type*} [Fintype n]
    {R : Matrix n n ℂ} (hR : R.IsHermitian) (v : n → ℂ) :
    R * ketBra v * R = ketBra (R *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, ketBra_apply, Matrix.mulVec, dotProduct, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hRkj : R k j = star (R j k) := by
    have h := congrFun (congrFun hR.eq j) k
    simpa [Matrix.conjTranspose_apply] using congrArg star h
  rw [hRkj]
  ring

/-- `ketBra u *ᵥ v = (star u ⬝ᵥ v) • u`. -/
private lemma ketBra_mulVec {n : Type*} [Fintype n] (u v : n → ℂ) :
    ketBra u *ᵥ v = (star u ⬝ᵥ v) • u := by
  ext i
  simp only [Matrix.mulVec, ketBra_apply, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Hermitian inner-product symmetry `star v ⬝ᵥ (S *ᵥ u) = star (star u ⬝ᵥ (S *ᵥ v))`. -/
private lemma hermitian_dotProduct_mulVec_symm {n : Type*} [Fintype n]
    {S : Matrix n n ℂ} (hS : S.IsHermitian) (u v : n → ℂ) :
    star v ⬝ᵥ (S *ᵥ u) = star (star u ⬝ᵥ (S *ᵥ v)) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hSkl : star (S k l) = S l k := by
    have h := congrFun (congrFun hS.eq l) k
    simpa [Matrix.conjTranspose_apply] using h
  rw [hSkl]
  ring

/-- Unitary conjugation commutes with `CFC.sqrt` on positive semidefinite matrices. -/
private lemma cfcSqrt_conj_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX : X.PosSemidef) (U : Matrix.unitaryGroup n ℂ) :
    CFC.sqrt ((U : Matrix n n ℂ) * X * star (U : Matrix n n ℂ)) =
      (U : Matrix n n ℂ) * CFC.sqrt X * star (U : Matrix n n ℂ) := by
  have hstarU : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
  have hsqrt_psd : (CFC.sqrt X).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)
  have hconj_psd : ((U : Matrix n n ℂ) * CFC.sqrt X * star (U : Matrix n n ℂ)).PosSemidef := by
    have h := hsqrt_psd.conjTranspose_mul_mul_same (star (U : Matrix n n ℂ))
    simpa [← Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using h
  refine CFC.sqrt_unique ?_ (Matrix.nonneg_iff_posSemidef.mpr hconj_psd)
  calc ((U : Matrix n n ℂ) * CFC.sqrt X * star (U : Matrix n n ℂ)) *
          ((U : Matrix n n ℂ) * CFC.sqrt X * star (U : Matrix n n ℂ))
      = (U : Matrix n n ℂ) * CFC.sqrt X *
          (star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)) * CFC.sqrt X *
          star (U : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n ℂ) * (CFC.sqrt X * CFC.sqrt X) * star (U : Matrix n n ℂ) := by
        simp only [hstarU, Matrix.mul_one, Matrix.mul_assoc]
    _ = (U : Matrix n n ℂ) * X * star (U : Matrix n n ℂ) := by
        rw [CFC.sqrt_mul_sqrt_self X hX.nonneg]

/-- Trace of `S * (U * X * star U)` equals `((star U * S * U) * X).trace`. -/
private lemma trace_mul_conj_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (S X : Matrix n n ℂ) (U : Matrix.unitaryGroup n ℂ) :
    (S * ((U : Matrix n n ℂ) * X * star (U : Matrix n n ℂ))).trace =
      ((star (U : Matrix n n ℂ) * S * (U : Matrix n n ℂ)) * X).trace := by
  calc (S * ((U : Matrix n n ℂ) * X * star (U : Matrix n n ℂ))).trace
      = ((S * (U : Matrix n n ℂ) * X) * star (U : Matrix n n ℂ)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (star (U : Matrix n n ℂ) * (S * (U : Matrix n n ℂ) * X)).trace :=
        Matrix.trace_mul_comm _ _
    _ = ((star (U : Matrix n n ℂ) * S * (U : Matrix n n ℂ)) * X).trace := by
        simp only [Matrix.mul_assoc]

/-- Two-dimensional unit vector `(cos α) e_{i₁} + (sin α) e_{i₂}` in `n → ℂ`. -/
private def twoDimVec {n : Type*} [DecidableEq n] (i₁ i₂ : n) (α : ℝ) : n → ℂ :=
  (Real.cos α : ℂ) • Pi.single i₁ 1 + (Real.sin α : ℂ) • Pi.single i₂ 1

/-- Inner product of two vectors in the `span {e_{i₁}, e_{i₂}}` plane. -/
private lemma dotProduct_twoDimVec {n : Type*} [Fintype n] [DecidableEq n]
    {i₁ i₂ : n} (hij : i₁ ≠ i₂) (α β : ℝ) :
    star (twoDimVec i₁ i₂ α) ⬝ᵥ twoDimVec i₁ i₂ β = (Real.cos (α - β) : ℂ) := by
  have hsingle : ∀ a b : n, star (Pi.single a (1 : ℂ)) ⬝ᵥ Pi.single b (1 : ℂ) =
      if a = b then 1 else 0 := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; simp [dotProduct, Pi.single_apply]
    · simp [dotProduct, Pi.single_apply, hab, Ne.symm hab]
  simp only [twoDimVec, star_add, star_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hsingle, ↓reduceIte, hij, hij.symm, mul_zero, mul_one,
    add_zero, zero_add, RCLike.star_def, Complex.conj_ofReal]
  norm_cast
  linarith [Real.cos_sub α β]

/-- Quadratic form of a diagonal matrix `Matrix.diagonal (RCLike.ofReal ∘ d)` on `twoDimVec`. -/
private lemma dotProduct_diagonal_twoDimVec {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) {i₁ i₂ : n} (hij : i₁ ≠ i₂) (α : ℝ) :
    star (twoDimVec i₁ i₂ α) ⬝ᵥ
      (Matrix.diagonal (RCLike.ofReal ∘ d) *ᵥ twoDimVec i₁ i₂ α) =
      ((d i₁ * Real.cos α ^ 2 + d i₂ * Real.sin α ^ 2 : ℝ) : ℂ) := by
  have hdiag_single : ∀ a b : n,
      star (Pi.single a (1 : ℂ)) ⬝ᵥ
        (Matrix.diagonal (RCLike.ofReal ∘ d) *ᵥ Pi.single b (1 : ℂ)) =
        if a = b then (d a : ℂ) else 0 := fun a b ↦ by
    by_cases hab : a = b
    · subst hab
      simp [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Pi.single_apply]
    · simp [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Pi.single_apply, hab, Ne.symm hab]
  simp only [twoDimVec, star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
    dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hdiag_single, ↓reduceIte, hij, hij.symm, mul_zero, add_zero, zero_add,
    RCLike.star_def, Complex.conj_ofReal]
  norm_cast
  ring

/-- Trigonometric strict positivity of the rank-one witness for `s₁ > s₂ > 0` and small `Δ > 0`. -/
private lemma exists_angle_witness_pos {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) {i₁ i₂ : n} (hij : i₁ ≠ i₂) (hs₂ : 0 < d i₂) (hs₁₂ : d i₂ < d i₁) :
    ∃ Δ : ℝ, 0 < Δ ∧ Δ ≤ 1 / 4 ∧
      0 < (rankOnePerturbationWitness (Matrix.diagonal (RCLike.ofReal ∘ d))
        (twoDimVec i₁ i₂ (Real.pi / 4)) (twoDimVec i₁ i₂ (Real.pi / 4 + Δ))).re := by
  set s₁ : ℝ := d i₁
  set s₂ : ℝ := d i₂
  have hs₁ : 0 < s₁ := lt_trans hs₂ hs₁₂
  set Δ : ℝ := min (1 / 4) ((s₁ - s₂) / (4 * (s₁ + s₂)))
  have hΔ_pos : 0 < Δ := lt_min (by norm_num) (div_pos (sub_pos.mpr hs₁₂) (by linarith))
  have hΔ_le : Δ ≤ 1 / 4 := min_le_left _ _
  have hΔ_bound : 4 * (s₁ + s₂) * Δ ≤ s₁ - s₂ := by
    have h1 : Δ ≤ (s₁ - s₂) / (4 * (s₁ + s₂)) := min_le_right _ _
    linarith [(le_div_iff₀ (by linarith)).mp h1]
  refine ⟨Δ, hΔ_pos, hΔ_le, ?_⟩
  set u := twoDimVec i₁ i₂ (Real.pi / 4)
  set v := twoDimVec i₁ i₂ (Real.pi / 4 + Δ)
  set S' : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ d)
  have huv : star u ⬝ᵥ v = (Real.cos Δ : ℂ) := by
    rw [dotProduct_twoDimVec hij]
    have hsub : Real.pi / 4 - (Real.pi / 4 + Δ) = -Δ := by ring
    rw [hsub, Real.cos_neg]
  have hcos_nonneg : 0 ≤ Real.cos Δ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.two_le_pi]⟩
  have hnorm_uv : ‖star u ⬝ᵥ v‖ = Real.cos Δ := by
    rw [huv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcos_nonneg]
  have hSu : star u ⬝ᵥ (S' *ᵥ u) = (((s₁ + s₂) / 2 : ℝ) : ℂ) := by
    rw [dotProduct_diagonal_twoDimVec d hij]
    norm_cast
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination ((s₁ + s₂) / 4) * hsq2
  have hSv : star v ⬝ᵥ (S' *ᵥ v) =
      (((s₁ + s₂) / 2 - ((s₁ - s₂) / 2) * Real.sin (2 * Δ) : ℝ) : ℂ) := by
    rw [dotProduct_diagonal_twoDimVec d hij]
    norm_cast
    rw [Real.cos_add, Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.sin_two_mul]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have htrig : Real.sin Δ ^ 2 + Real.cos Δ ^ 2 = 1 := Real.sin_sq_add_cos_sq Δ
    change s₁ * _ + s₂ * _ = _
    linear_combination
      ((s₁ * (Real.cos Δ - Real.sin Δ) ^ 2 + s₂ * (Real.cos Δ + Real.sin Δ) ^ 2) / 4) * hsq2 +
      ((s₁ + s₂) / 2) * htrig
  have hwit_re : (rankOnePerturbationWitness S' u v).re =
      ((s₁ - s₂) / 2) * Real.sin (2 * Δ) - (s₁ + s₂) * (1 - Real.cos Δ) := by
    rw [rankOnePerturbationWitness, hnorm_uv, hSu, hSv]
    norm_cast
    ring
  rw [hwit_re]
  have hsin_lb : Δ / 2 ≤ Real.sin Δ := by
    have h1 : Δ - Δ ^ 3 / 6 < Real.sin Δ := Real.sin_gt_sub_cube hΔ_pos
    have hsq : 0 ≤ Δ ^ 2 := sq_nonneg Δ
    have hcube : Δ ^ 3 ≤ Δ := by nlinarith
    linarith
  have hcos_lb : 1 / 2 ≤ Real.cos Δ := by
    have h1 : 1 - Δ ^ 2 / 2 ≤ Real.cos Δ := Real.one_sub_sq_div_two_le_cos
    nlinarith
  have h1mcos_ub : 1 - Real.cos Δ ≤ Δ ^ 2 / 2 := by
    have h1 : 1 - Δ ^ 2 / 2 ≤ Real.cos Δ := Real.one_sub_sq_div_two_le_cos
    linarith
  have hsin2_lb : Δ / 2 ≤ Real.sin (2 * Δ) := by
    rw [Real.sin_two_mul]
    nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi hΔ_pos.le (by linarith [Real.two_le_pi])]
  have hterm1 : (s₁ - s₂) * Δ / 4 ≤ ((s₁ - s₂) / 2) * Real.sin (2 * Δ) := by
    nlinarith [sub_pos.mpr hs₁₂]
  have hterm2 : (s₁ + s₂) * (1 - Real.cos Δ) ≤ (s₁ + s₂) * (Δ ^ 2 / 2) := by
    nlinarith [add_pos hs₁ hs₂]
  have hstrict : (s₁ + s₂) * (Δ ^ 2 / 2) < (s₁ - s₂) * Δ / 4 := by
    nlinarith [sub_pos.mpr hs₁₂]
  linarith

/-- Scalar real-analysis limit as `ε → 0` for the regularized rank-one perturbation difference. -/
private lemma tendsto_rankOne_perturbed_diff {c q_uu q_vv q_uv t_S : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦
      ((Real.sqrt (Real.sqrt ε ^ 2 +
          2 * Real.sqrt ε * ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) * c +
          ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) ^ 2))⁻¹) *
        (Real.sqrt ε ^ 2 * q_vv +
          2 * Real.sqrt ε * ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) * q_uv +
          ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) ^ 2 * q_uu) -
      (ε * t_S + (q_uu + q_vv) / 2))
      (nhds 0) (nhds (c * q_uu - (q_uu + q_vv) / 2)) := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (nhds 0) (nhds 0) := tendsto_id
  have ha : Tendsto (fun ε : ℝ ↦ Real.sqrt ε) (nhds 0) (nhds 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0)
  have hb : Tendsto (fun ε : ℝ ↦ (Real.sqrt (ε + 1) - Real.sqrt ε) * c) (nhds 0) (nhds c) := by
    have hadd : Tendsto (fun ε : ℝ ↦ ε + 1) (nhds 0) (nhds 1) := by
      simpa using hid.add (tendsto_const_nhds (x := (1 : ℝ)))
    have h1 : Tendsto (fun ε : ℝ ↦ Real.sqrt (ε + 1)) (nhds 0) (nhds 1) := by
      have hc1 := (Real.continuous_sqrt.tendsto 1).comp hadd
      rw [Real.sqrt_one] at hc1
      exact hc1
    simpa using (h1.sub ha).mul (tendsto_const_nhds (x := c))
  have hnsq : Tendsto (fun ε : ℝ ↦
      Real.sqrt ε ^ 2 + 2 * Real.sqrt ε * ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) * c +
        ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) ^ 2) (nhds 0) (nhds (c ^ 2)) := by
    have h := ((ha.pow 2).add
      ((((tendsto_const_nhds (x := (2 : ℝ))).mul ha).mul hb).mul
        (tendsto_const_nhds (x := c)))).add (hb.pow 2)
    simpa using h
  have hsqrt_nsq : Tendsto (fun ε : ℝ ↦ Real.sqrt (
      Real.sqrt ε ^ 2 + 2 * Real.sqrt ε * ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) * c +
        ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) ^ 2)) (nhds 0) (nhds c) := by
    have hcomp := (Real.continuous_sqrt.tendsto (c ^ 2)).comp hnsq
    rw [Real.sqrt_sq hc.le] at hcomp
    exact hcomp
  have hq : Tendsto (fun ε : ℝ ↦
      Real.sqrt ε ^ 2 * q_vv +
        2 * Real.sqrt ε * ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) * q_uv +
        ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) ^ 2 * q_uu) (nhds 0) (nhds (c ^ 2 * q_uu)) := by
    have h := (((ha.pow 2).mul (tendsto_const_nhds (x := q_vv))).add
      ((((tendsto_const_nhds (x := (2 : ℝ))).mul ha).mul hb).mul
        (tendsto_const_nhds (x := q_uv)))).add
      ((hb.pow 2).mul (tendsto_const_nhds (x := q_uu)))
    simpa using h
  have hlhs : Tendsto (fun ε : ℝ ↦
      ((Real.sqrt (Real.sqrt ε ^ 2 +
          2 * Real.sqrt ε * ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) * c +
          ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) ^ 2))⁻¹) *
        (Real.sqrt ε ^ 2 * q_vv +
          2 * Real.sqrt ε * ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) * q_uv +
          ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) ^ 2 * q_uu))
      (nhds 0) (nhds (c * q_uu)) := by
    have hprod := (hsqrt_nsq.inv₀ hc.ne').mul hq
    have hlim : c⁻¹ * (c ^ 2 * q_uu) = c * q_uu := by field_simp [hc.ne']
    rwa [hlim] at hprod
  have hrhs : Tendsto (fun ε : ℝ ↦ ε * t_S + (q_uu + q_vv) / 2)
      (nhds 0) (nhds ((q_uu + q_vv) / 2)) := by
    simpa using
      (hid.mul (tendsto_const_nhds (x := t_S))).add (tendsto_const_nhds (x := (q_uu + q_vv) / 2))
  exact hlhs.sub hrhs

/-- Perturbed combination `√ε • v + ((√(ε + 1) - √ε) * c) • u`. -/
private def perturbedVec {n : Type*} (u v : n → ℂ) (c ε : ℝ) : n → ℂ :=
  (Real.sqrt ε : ℂ) • v + (((Real.sqrt (ε + 1) - Real.sqrt ε) * c : ℝ) : ℂ) • u

/-- Regularized rank-one perturbation witness for an opaque positive semidefinite matrix `S'` and
two unit vectors `u, v` with positive real overlap and positive witness. -/
private lemma exists_posDef_gt_half_add_of_witness_pos {n : Type*} [Fintype n] [DecidableEq n]
    {S' : Matrix n n ℂ} (hS'_psd : S'.PosSemidef) {u v : n → ℂ}
    (hu_unit : star u ⬝ᵥ u = 1) (hv_unit : star v ⬝ᵥ v = 1)
    {c : ℝ} (hc_pos : 0 < c) (huv : star u ⬝ᵥ v = (c : ℂ)) (hvu : star v ⬝ᵥ u = (c : ℂ))
    (hwit : 0 < c * (star u ⬝ᵥ (S' *ᵥ u)).re -
      ((star u ⬝ᵥ (S' *ᵥ u)).re + (star v ⬝ᵥ (S' *ᵥ v)).re) / 2) :
    ∃ ε : ℝ, 0 < ε ∧
      ((S' * ((2 : ℂ)⁻¹ • (((ε : ℂ) • (1 : Matrix n n ℂ) + ketBra u) +
        ((ε : ℂ) • 1 + ketBra v)))).trace).re <
        ((S' * CFC.sqrt (CFC.sqrt ((ε : ℂ) • 1 + ketBra u) * ((ε : ℂ) • 1 + ketBra v) *
          CFC.sqrt ((ε : ℂ) • 1 + ketBra u))).trace).re := by
  have hφ'_pos : IsPositiveLinearFunctional
      { toFun := fun X ↦ (S' * X).trace
        map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun r X ↦ by
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply] } :=
    (isPositiveLinearFunctional_iff_exists_posSemidef _).mpr ⟨S', hS'_psd, fun _ ↦ rfl⟩
  have hev := (tendsto_rankOne_perturbed_diff
    (q_uu := (star u ⬝ᵥ (S' *ᵥ u)).re) (q_vv := (star v ⬝ᵥ (S' *ᵥ v)).re)
    (q_uv := (star u ⬝ᵥ (S' *ᵥ v)).re) (t_S := S'.trace.re) hc_pos).eventually
    (Ioi_mem_nhds hwit)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hev
  set ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hε_mem : ε ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact half_lt_self hδ_pos
  have hε_strict :
      ε * S'.trace.re + ((star u ⬝ᵥ (S' *ᵥ u)).re + (star v ⬝ᵥ (S' *ᵥ v)).re) / 2 <
        ((Real.sqrt (Real.sqrt ε ^ 2 +
            2 * Real.sqrt ε * ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) * c +
            ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) ^ 2))⁻¹) *
          (Real.sqrt ε ^ 2 * (star v ⬝ᵥ (S' *ᵥ v)).re +
            2 * Real.sqrt ε * ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) *
              (star u ⬝ᵥ (S' *ᵥ v)).re +
            ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) ^ 2 * (star u ⬝ᵥ (S' *ᵥ u)).re) :=
    sub_pos.mp (hδ_ball hε_mem)
  set Aε : Matrix n n ℂ := (ε : ℂ) • 1 + ketBra u
  set Bε : Matrix n n ℂ := (ε : ℂ) • 1 + ketBra v
  have hsqrtA : CFC.sqrt Aε =
      (Real.sqrt ε : ℂ) • 1 + ((Real.sqrt (ε + 1) - Real.sqrt ε) : ℂ) • ketBra u := by
    have h1 := cfcSqrt_smul_one_add_smul_ketBra hu_unit hε_pos.le zero_le_one
    simpa [Aε, Complex.ofReal_one] using h1
  have hsqrtA_v : CFC.sqrt Aε *ᵥ v = perturbedVec u v c ε := by
    rw [hsqrtA, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      ketBra_mulVec, huv, smul_smul, perturbedVec]
    push_cast
    ring_nf
  have hsand_eq : CFC.sqrt Aε * ketBra v * CFC.sqrt Aε = ketBra (perturbedVec u v c ε) := by
    have hsqrtH : (CFC.sqrt Aε).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Aε)).isHermitian
    rw [hermitian_mul_ketBra_mul hsqrtH v, hsqrtA_v]
  have hket_le_B : ketBra v ≤ Bε := by
    rw [Matrix.le_iff]
    have hsub : Bε - ketBra v = (ε : ℂ) • (1 : Matrix n n ℂ) := by simp [Bε]
    rw [hsub]
    exact Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨hε_pos.le, rfl⟩)
  have hsand_le : CFC.sqrt Aε * ketBra v * CFC.sqrt Aε ≤ CFC.sqrt Aε * Bε * CFC.sqrt Aε := by
    rw [Matrix.le_iff] at hket_le_B ⊢
    have hsqrtH : (CFC.sqrt Aε).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Aε)).isHermitian
    have hconj := hket_le_B.conjTranspose_mul_mul_same (CFC.sqrt Aε)
    rw [hsqrtH.eq] at hconj
    have hdiff : CFC.sqrt Aε * Bε * CFC.sqrt Aε - CFC.sqrt Aε * ketBra v * CFC.sqrt Aε =
        CFC.sqrt Aε * (Bε - ketBra v) * CFC.sqrt Aε := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]
    rwa [hdiff]
  have hsqrt_le : CFC.sqrt (CFC.sqrt Aε * ketBra v * CFC.sqrt Aε) ≤
      CFC.sqrt (CFC.sqrt Aε * Bε * CFC.sqrt Aε) :=
    CFC.sqrt_le_sqrt (a := CFC.sqrt Aε * ketBra v * CFC.sqrt Aε)
      (b := CFC.sqrt Aε * Bε * CFC.sqrt Aε) hsand_le
  have htrace_le :
      ((S' * CFC.sqrt (CFC.sqrt Aε * ketBra v * CFC.sqrt Aε)).trace).re ≤
        ((S' * CFC.sqrt (CFC.sqrt Aε * Bε * CFC.sqrt Aε)).trace).re :=
    (Complex.le_def.mp (hφ'_pos.le_of_le hsqrt_le)).1
  have hw_dot_re : (star (perturbedVec u v c ε) ⬝ᵥ perturbedVec u v c ε).re =
      Real.sqrt ε ^ 2 + 2 * Real.sqrt ε * ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) * c +
        ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) ^ 2 := by
    simp only [perturbedVec, star_add, star_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hu_unit, hv_unit, huv, hvu, RCLike.star_def,
      Complex.conj_ofReal]
    norm_cast
    ring
  have hw_quad_re : (star (perturbedVec u v c ε) ⬝ᵥ (S' *ᵥ perturbedVec u v c ε)).re =
      Real.sqrt ε ^ 2 * (star v ⬝ᵥ (S' *ᵥ v)).re +
        2 * Real.sqrt ε * ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) *
          (star u ⬝ᵥ (S' *ᵥ v)).re +
        ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) ^ 2 * (star u ⬝ᵥ (S' *ᵥ u)).re := by
    have hsymm := hermitian_dotProduct_mulVec_symm hS'_psd.isHermitian u v
    simp only [perturbedVec, star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, hsymm,
      RCLike.star_def, Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.conj_re]
    ring
  have hlhs_val :
      ((S' * CFC.sqrt (CFC.sqrt Aε * ketBra v * CFC.sqrt Aε)).trace).re =
        ((Real.sqrt (Real.sqrt ε ^ 2 +
            2 * Real.sqrt ε * ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) * c +
            ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) ^ 2))⁻¹) *
          (Real.sqrt ε ^ 2 * (star v ⬝ᵥ (S' *ᵥ v)).re +
            2 * Real.sqrt ε * ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) *
              (star u ⬝ᵥ (S' *ᵥ v)).re +
            ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) ^ 2 * (star u ⬝ᵥ (S' *ᵥ u)).re) := by
    have hsqrt_w := cfcSqrt_ketBra (perturbedVec u v c ε)
    rw [Matrix.one_mul] at hsqrt_w
    rw [hsand_eq, hsqrt_w, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      trace_mul_ketBra, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hw_dot_re, hw_quad_re]
  have hrhs_val :
      ((S' * ((2 : ℂ)⁻¹ • (Aε + Bε))).trace).re =
        ε * S'.trace.re + ((star u ⬝ᵥ (S' *ᵥ u)).re + (star v ⬝ᵥ (S' *ᵥ v)).re) / 2 := by
    have hmat : (2 : ℂ)⁻¹ • (Aε + Bε) =
        (ε : ℂ) • (1 : Matrix n n ℂ) + (2 : ℂ)⁻¹ • ketBra u + (2 : ℂ)⁻¹ • ketBra v := by
      simp only [Aε, Bε]
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring
    rw [hmat, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, trace_mul_ketBra, trace_mul_ketBra,
      Complex.add_re, Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hhalf : ((2 : ℂ)⁻¹).re = (2 : ℝ)⁻¹ ∧ ((2 : ℂ)⁻¹).im = 0 := by
      constructor <;> norm_num
    rw [hhalf.1, hhalf.2]
    ring
  refine ⟨ε, hε_pos, ?_⟩
  change ((S' * ((2 : ℂ)⁻¹ • (Aε + Bε))).trace).re <
    ((S' * CFC.sqrt (CFC.sqrt Aε * Bε * CFC.sqrt Aε)).trace).re
  calc ((S' * ((2 : ℂ)⁻¹ • (Aε + Bε))).trace).re
      = ε * S'.trace.re + ((star u ⬝ᵥ (S' *ᵥ u)).re + (star v ⬝ᵥ (S' *ᵥ v)).re) / 2 := hrhs_val
    _ < ((Real.sqrt (Real.sqrt ε ^ 2 +
            2 * Real.sqrt ε * ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) * c +
            ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) ^ 2))⁻¹) *
          (Real.sqrt ε ^ 2 * (star v ⬝ᵥ (S' *ᵥ v)).re +
            2 * Real.sqrt ε * ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) *
              (star u ⬝ᵥ (S' *ᵥ v)).re +
            ((Real.sqrt (ε + 1) - Real.sqrt ε) * c) ^ 2 * (star u ⬝ᵥ (S' *ᵥ u)).re) :=
        hε_strict
    _ = ((S' * CFC.sqrt (CFC.sqrt Aε * ketBra v * CFC.sqrt Aε)).trace).re := hlhs_val.symm
    _ ≤ ((S' * CFC.sqrt (CFC.sqrt Aε * Bε * CFC.sqrt Aε)).trace).re := htrace_le

/-- Diagonal case of Proposition 3.1: when `S' = Matrix.diagonal (RCLike.ofReal ∘ d)` has two
distinct positive eigenvalues `d i₂ < d i₁`, there exist `A', B' > 0` violating the inequality. -/
private lemma exists_posDef_gt_half_add_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (hd_pos : ∀ i, 0 < d i) {i₁ i₂ : n} (hij : i₁ ≠ i₂) (hs₁₂ : d i₂ < d i₁) :
    ∃ A' B' : Matrix n n ℂ, A'.PosDef ∧ B'.PosDef ∧
      ((Matrix.diagonal (RCLike.ofReal ∘ d) * ((2 : ℂ)⁻¹ • (A' + B'))).trace).re <
        ((Matrix.diagonal (RCLike.ofReal ∘ d) *
          CFC.sqrt (CFC.sqrt A' * B' * CFC.sqrt A')).trace).re := by
  obtain ⟨Δ, hΔ_pos, hΔ_le, hwit_pos⟩ := exists_angle_witness_pos d hij (hd_pos i₂) hs₁₂
  have hcos_pos : 0 < Real.cos Δ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.two_le_pi]⟩
  have hu_unit : star (twoDimVec i₁ i₂ (Real.pi / 4)) ⬝ᵥ twoDimVec i₁ i₂ (Real.pi / 4) = 1 := by
    rw [dotProduct_twoDimVec hij, sub_self, Real.cos_zero, Complex.ofReal_one]
  have hv_unit :
      star (twoDimVec i₁ i₂ (Real.pi / 4 + Δ)) ⬝ᵥ twoDimVec i₁ i₂ (Real.pi / 4 + Δ) = 1 := by
    rw [dotProduct_twoDimVec hij, sub_self, Real.cos_zero, Complex.ofReal_one]
  have huv :
      star (twoDimVec i₁ i₂ (Real.pi / 4)) ⬝ᵥ twoDimVec i₁ i₂ (Real.pi / 4 + Δ) =
        (Real.cos Δ : ℂ) := by
    rw [dotProduct_twoDimVec hij]
    have hsub : Real.pi / 4 - (Real.pi / 4 + Δ) = -Δ := by ring
    rw [hsub, Real.cos_neg]
  have hvu :
      star (twoDimVec i₁ i₂ (Real.pi / 4 + Δ)) ⬝ᵥ twoDimVec i₁ i₂ (Real.pi / 4) =
        (Real.cos Δ : ℂ) := by
    rw [dotProduct_twoDimVec hij]
    have hsub : Real.pi / 4 + Δ - Real.pi / 4 = Δ := by ring
    rw [hsub]
  have hnorm_uv :
      ‖star (twoDimVec i₁ i₂ (Real.pi / 4)) ⬝ᵥ twoDimVec i₁ i₂ (Real.pi / 4 + Δ)‖ =
        Real.cos Δ := by
    rw [huv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcos_pos.le]
  have hwit :
      0 < Real.cos Δ *
        (star (twoDimVec i₁ i₂ (Real.pi / 4)) ⬝ᵥ
          (Matrix.diagonal (RCLike.ofReal ∘ d) *ᵥ twoDimVec i₁ i₂ (Real.pi / 4))).re -
        ((star (twoDimVec i₁ i₂ (Real.pi / 4)) ⬝ᵥ
            (Matrix.diagonal (RCLike.ofReal ∘ d) *ᵥ twoDimVec i₁ i₂ (Real.pi / 4))).re +
          (star (twoDimVec i₁ i₂ (Real.pi / 4 + Δ)) ⬝ᵥ
            (Matrix.diagonal (RCLike.ofReal ∘ d) *ᵥ
              twoDimVec i₁ i₂ (Real.pi / 4 + Δ))).re) / 2 := by
    have hre : (rankOnePerturbationWitness (Matrix.diagonal (RCLike.ofReal ∘ d))
        (twoDimVec i₁ i₂ (Real.pi / 4)) (twoDimVec i₁ i₂ (Real.pi / 4 + Δ))).re =
        2 * Real.cos Δ *
          (star (twoDimVec i₁ i₂ (Real.pi / 4)) ⬝ᵥ
            (Matrix.diagonal (RCLike.ofReal ∘ d) *ᵥ twoDimVec i₁ i₂ (Real.pi / 4))).re -
          (star (twoDimVec i₁ i₂ (Real.pi / 4)) ⬝ᵥ
            (Matrix.diagonal (RCLike.ofReal ∘ d) *ᵥ twoDimVec i₁ i₂ (Real.pi / 4))).re -
          (star (twoDimVec i₁ i₂ (Real.pi / 4 + Δ)) ⬝ᵥ
            (Matrix.diagonal (RCLike.ofReal ∘ d) *ᵥ twoDimVec i₁ i₂ (Real.pi / 4 + Δ))).re := by
      rw [rankOnePerturbationWitness, hnorm_uv]
      norm_cast
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    linarith
  have hS'_psd : (Matrix.diagonal (RCLike.ofReal ∘ d) : Matrix n n ℂ).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by simp [Complex.nonneg_iff, (hd_pos i).le]
  obtain ⟨ε, hε_pos, hε_ineq⟩ :=
    exists_posDef_gt_half_add_of_witness_pos hS'_psd hu_unit hv_unit hcos_pos huv hvu hwit
  exact ⟨(ε : ℂ) • 1 + ketBra (twoDimVec i₁ i₂ (Real.pi / 4)),
    (ε : ℂ) • 1 + ketBra (twoDimVec i₁ i₂ (Real.pi / 4 + Δ)),
    (Matrix.PosDef.one.smul hε_pos).add_posSemidef (posSemidef_ketBra _),
    (Matrix.PosDef.one.smul hε_pos).add_posSemidef (posSemidef_ketBra _), hε_ineq⟩

end Helpers

/-! ### Proposition 3.1 -/

section Proposition31

/-- Proposition 3.1 (`\label{eq:target}`, lines 293–301): If `φ(X) = (S * X).trace` is a positive
linear functional on `Matrix n n ℂ` with `S` positive definite and not a scalar multiple of the
identity, then there exist positive definite `A, B : Matrix n n ℂ` such that
`φ ((2 : ℂ)⁻¹ • (A + B)) < φ (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A))` (and in particular their
real parts satisfy the strict inequality while both imaginary parts vanish). -/
theorem exists_posDef_gt_half_add_of_not_scalar
    {n : Type*} [Fintype n] [DecidableEq n]
    {φ : Matrix n n ℂ →ₗ[ℂ] ℂ} (hφ : IsPositiveLinearFunctional φ)
    {S : Matrix n n ℂ} (hS : S.PosDef) (hrep : ∀ X : Matrix n n ℂ, φ X = (S * X).trace)
    (hnotScalar : ¬∃ c : ℂ, S = c • (1 : Matrix n n ℂ)) :
    ∃ A B : Matrix n n ℂ, A.PosDef ∧ B.PosDef ∧
      φ ((2 : ℂ)⁻¹ • (A + B)) < φ (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)) := by
  have hHerm : S.IsHermitian := hS.isHermitian
  set U : Matrix.unitaryGroup n ℂ := hHerm.eigenvectorUnitary
  set d : n → ℝ := hHerm.eigenvalues
  set S' : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ d)
  have hUstar : (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self U
  have hstarU : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
  have hUunit : IsUnit (U : Matrix n n ℂ) := ⟨⟨U, star U, hUstar, hstarU⟩, rfl⟩
  have hUstarUnit : IsUnit (star (U : Matrix n n ℂ)) := ⟨⟨star U, U, hstarU, hUstar⟩, rfl⟩
  have hdiag : star (U : Matrix n n ℂ) * S * (U : Matrix n n ℂ) = S' := by
    have h := hHerm.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Unitary.conjStarAlgAut_star_apply hHerm.eigenvectorUnitary S] at h
  have hS'_pos : S'.PosDef := by
    rw [← hdiag]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hUunit).mpr hS
  have hd_pos : ∀ i : n, 0 < d i := fun i ↦
    (Complex.pos_iff.mp (Matrix.posDef_diagonal_iff.mp hS'_pos i)).1
  have hdistinct : ∃ i₁ i₂ : n, d i₂ < d i₁ := by
    by_contra hall
    push Not at hall
    have heq : ∀ i j : n, d i = d j := fun i j ↦ le_antisymm (hall i j) (hall j i)
    by_cases hn : Nonempty n
    · obtain ⟨i₀⟩ := hn
      have hS'_scalar : S' = (d i₀ : ℂ) • (1 : Matrix n n ℂ) := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp [S', heq a i₀]
        · simp [S', hab]
      refine hnotScalar ⟨(d i₀ : ℂ), ?_⟩
      calc S = ((U : Matrix n n ℂ) * star (U : Matrix n n ℂ)) * S *
              ((U : Matrix n n ℂ) * star (U : Matrix n n ℂ)) := by
            rw [hUstar, Matrix.one_mul, Matrix.mul_one]
        _ = (U : Matrix n n ℂ) * (star (U : Matrix n n ℂ) * S * (U : Matrix n n ℂ)) *
              star (U : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
        _ = (U : Matrix n n ℂ) * S' * star (U : Matrix n n ℂ) := by rw [hdiag]
        _ = (d i₀ : ℂ) • ((U : Matrix n n ℂ) * star (U : Matrix n n ℂ)) := by
            rw [hS'_scalar, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = (d i₀ : ℂ) • (1 : Matrix n n ℂ) := by rw [hUstar]
    · have : IsEmpty n := not_nonempty_iff.mp hn
      exact hnotScalar ⟨0, Subsingleton.elim S ((0 : ℂ) • (1 : Matrix n n ℂ))⟩
  obtain ⟨i₁, i₂, hs₁₂⟩ := hdistinct
  have hij : i₁ ≠ i₂ := fun h ↦ by subst h; exact lt_irrefl _ hs₁₂
  obtain ⟨A', B', hA', hB', hstrict'⟩ := exists_posDef_gt_half_add_diagonal d hd_pos hij hs₁₂
  set A : Matrix n n ℂ := (U : Matrix n n ℂ) * A' * star (U : Matrix n n ℂ)
  set B : Matrix n n ℂ := (U : Matrix n n ℂ) * B' * star (U : Matrix n n ℂ)
  have hA : A.PosDef := by
    have h := (Matrix.IsUnit.posDef_star_left_conjugate_iff hUstarUnit).mpr hA'
    simpa [A] using h
  have hB : B.PosDef := by
    have h := (Matrix.IsUnit.posDef_star_left_conjugate_iff hUstarUnit).mpr hB'
    simpa [B] using h
  have hhalf_conj : (2 : ℂ)⁻¹ • (A + B) =
      (U : Matrix n n ℂ) * ((2 : ℂ)⁻¹ • (A' + B')) * star (U : Matrix n n ℂ) := by
    simp only [A, B, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hgm_conj : CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A) =
      (U : Matrix n n ℂ) * CFC.sqrt (CFC.sqrt A' * B' * CFC.sqrt A') * star (U : Matrix n n ℂ) := by
    have hsqrtA : CFC.sqrt A = (U : Matrix n n ℂ) * CFC.sqrt A' * star (U : Matrix n n ℂ) :=
      cfcSqrt_conj_unitary hA'.posSemidef U
    have hsand_eq : CFC.sqrt A * B * CFC.sqrt A =
        (U : Matrix n n ℂ) * (CFC.sqrt A' * B' * CFC.sqrt A') * star (U : Matrix n n ℂ) := by
      rw [hsqrtA]
      calc ((U : Matrix n n ℂ) * CFC.sqrt A' * star (U : Matrix n n ℂ)) *
              ((U : Matrix n n ℂ) * B' * star (U : Matrix n n ℂ)) *
              ((U : Matrix n n ℂ) * CFC.sqrt A' * star (U : Matrix n n ℂ))
          = (U : Matrix n n ℂ) * CFC.sqrt A' *
              (star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)) * B' *
              (star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)) * CFC.sqrt A' *
              star (U : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
        _ = (U : Matrix n n ℂ) * (CFC.sqrt A' * B' * CFC.sqrt A') * star (U : Matrix n n ℂ) := by
            simp only [hstarU, Matrix.mul_one, Matrix.mul_assoc]
    have hsand'_psd : (CFC.sqrt A' * B' * CFC.sqrt A').PosSemidef := by
      have hsqrtH : (CFC.sqrt A').IsHermitian :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A')).isHermitian
      nth_rw 1 [← hsqrtH.eq]
      exact hB'.posSemidef.conjTranspose_mul_mul_same (CFC.sqrt A')
    rw [hsand_eq, cfcSqrt_conj_unitary hsand'_psd U]
  have hre_lt : (φ ((2 : ℂ)⁻¹ • (A + B))).re < (φ (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A))).re := by
    rw [hrep, hrep, hhalf_conj, hgm_conj, trace_mul_conj_unitary, trace_mul_conj_unitary, hdiag]
    exact hstrict'
  have him_half : (φ ((2 : ℂ)⁻¹ • (A + B))).im = 0 := by
    have hpsd : ((2 : ℂ)⁻¹ • (A + B)).PosSemidef :=
      (hA.posSemidef.add hB.posSemidef).smul (Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩)
    exact (Complex.nonneg_iff.mp (hφ _ hpsd)).2.symm
  have him_gm : (φ (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A))).im = 0 := by
    have hpsd : (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    exact (Complex.nonneg_iff.mp (hφ _ hpsd)).2.symm
  refine ⟨A, B, hA, hB, lt_of_le_of_ne ?_ ?_⟩
  · exact Complex.le_def.mpr ⟨hre_lt.le, him_half.trans him_gm.symm⟩
  · intro heq
    exact hre_lt.ne (congrArg Complex.re heq)

end Proposition31

end Papers.arxiv_2605_18888
