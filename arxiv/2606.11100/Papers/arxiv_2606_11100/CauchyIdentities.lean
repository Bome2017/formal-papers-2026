module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Augusto Ferrante, "On the Positivity of a Class of Cauchy-Like Matrices",
arXiv:2606.11100 (v1), https://arxiv.org/abs/2606.11100. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_11100.Preliminaries

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Cauchy-Kernel Identities for `B_n^{(r)}(x)` and Kernel Vectors

This module formalizes Section 3.1 (Proposition 3.1) of Augusto Ferrante's
*On the Positivity of a Class of Cauchy-Like Matrices* (`arXiv:2606.11100v1`):

1. Auxiliary vectors and diagonal matrices (`Papers.arxiv_2606_11100.cauchyLikeVec` for `u_r`,
   `Papers.arxiv_2606_11100.cauchyLikeDiag` for `U_r`, `Papers.arxiv_2606_11100.cauchyLikeHVec`
   for `h = X⁻¹ 1`, `Papers.arxiv_2606_11100.cauchyLikeZVec` for `z = (1 / 2) K⁻¹ h`, and
   `Papers.arxiv_2606_11100.cauchyLikeWVec` for `w = X z`), together with the decomposition
   `B_n^{(r)}(x) = X U_r K + K U_r X` (`Papers.arxiv_2606_11100.cauchyLikeAuxB_eq_mul_add_mul`).
2. Coefficient constants `α_r = (1 - (-1)^{n+r}) / 2` (`Papers.arxiv_2606_11100.cauchyLikeAlpha`)
   and `β_r = (-1)^{n+r+1} / 2` (`Papers.arxiv_2606_11100.cauchyLikeBeta`).
3. **Proposition 3.1**:
   - `u_rᵀ z = α_r e_r(x)` (`Papers.arxiv_2606_11100.cauchyLikeVec_dotProduct_zVec`)
   - `B_n^{(r)}(x) z = α_r u_r` (`Papers.arxiv_2606_11100.cauchyLikeAuxB_mulVec_zVec`)
   - `K U_r w = β_r u_r` (`Papers.arxiv_2606_11100.cauchy_mulVec_diag_mulVec_wVec`)

## Main declarations

* `Papers.arxiv_2606_11100.cauchyLikeVec`, `Papers.arxiv_2606_11100.cauchyLikeDiag`
* `Papers.arxiv_2606_11100.cauchyLikeAuxB_eq_mul_add_mul`
* `Papers.arxiv_2606_11100.cauchyLikeHVec`, `Papers.arxiv_2606_11100.cauchyLikeZVec`,
  `Papers.arxiv_2606_11100.cauchyLikeWVec`, `Papers.arxiv_2606_11100.cauchyLikeWVec_ne_zero`
* `Papers.arxiv_2606_11100.cauchyLikeAlpha`, `Papers.arxiv_2606_11100.cauchyLikeBeta`
* `Papers.arxiv_2606_11100.cauchyLikeVec_dotProduct_zVec`,
  `Papers.arxiv_2606_11100.cauchyLikeAuxB_mulVec_zVec`,
  `Papers.arxiv_2606_11100.cauchy_mulVec_diag_mulVec_wVec`

## Source correspondence

* `Cauchy-like-matrices.tex` (`arXiv:2606.11100v1`),
  Section 3.1:
  - Definition of `u_r`, `U_r`: `Papers.arxiv_2606_11100.cauchyLikeVec`,
    `Papers.arxiv_2606_11100.cauchyLikeDiag`
  - Decomposition of `B_n^{(r)}(x)`: `Papers.arxiv_2606_11100.cauchyLikeAuxB_eq_mul_add_mul`
  - Proposition 3.1 (Eqs. (3.4)–(3.6)): `Papers.arxiv_2606_11100.cauchyLikeVec_dotProduct_zVec`,
    `Papers.arxiv_2606_11100.cauchyLikeAuxB_mulVec_zVec`,
    `Papers.arxiv_2606_11100.cauchy_mulVec_diag_mulVec_wVec`
-/

@[expose] public section

namespace Papers.arxiv_2606_11100

open Matrix

/-! ### 1. Vectors, diagonal matrices, and decomposition of `B_n^{(r)}(x)` -/

section Defs

variable {ι R : Type*}

/-- The leave-one-out vector `u_r(x)` with `i`-th entry `e_r^{(i)}(x)`. -/
noncomputable def cauchyLikeVec [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (x : ι → R) (r : ℕ) : ι → R :=
  fun i ↦ esymmNodesExcept x i r

/-- Definitional equation for `cauchyLikeVec`. -/
theorem cauchyLikeVec_def [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (x : ι → R) (r : ℕ) :
    cauchyLikeVec x r = fun i ↦ esymmNodesExcept x i r :=
  rfl

/-- Entrywise evaluation of `cauchyLikeVec`. -/
@[simp, grind =]
theorem cauchyLikeVec_apply [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (x : ι → R) (r : ℕ) (i : ι) :
    cauchyLikeVec x r i = esymmNodesExcept x i r :=
  rfl

/-- The diagonal matrix `U_r(x) = diag(u_r(x))`. -/
noncomputable def cauchyLikeDiag [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (x : ι → R) (r : ℕ) : Matrix ι ι R :=
  diagonal (cauchyLikeVec x r)

/-- Definitional equation for `cauchyLikeDiag`. -/
theorem cauchyLikeDiag_def [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (x : ι → R) (r : ℕ) :
    cauchyLikeDiag x r = diagonal (cauchyLikeVec x r) :=
  rfl

/-- Entrywise decomposition `B_n^{(r)}(x) = X U_r K + K U_r X`. -/
theorem cauchyLikeAuxB_eq_mul_add_mul [Fintype ι] [DecidableEq ι] [Field R]
    (x : ι → R) (r : ℕ) :
    cauchyLikeAuxB x r =
      diagonal x * cauchyLikeDiag x r * cauchy x x +
        cauchy x x * cauchyLikeDiag x r * diagonal x := by
  ext i j
  simp only [cauchyLikeAuxB_apply, Matrix.add_apply, cauchyLikeDiag_def, diagonal_mul_diagonal,
    Matrix.diagonal_mul, Matrix.mul_diagonal, cauchy_apply, cauchyLikeVec_apply]
  rw [← one_div, div_eq_mul_inv]
  ring

/-- The vector `h = X⁻¹ 1` with `i`-th entry `x_i⁻¹`. -/
def cauchyLikeHVec [Inv R] (x : ι → R) : ι → R :=
  fun i ↦ (x i)⁻¹

/-- Definitional equation for `cauchyLikeHVec`. -/
theorem cauchyLikeHVec_def [Inv R] (x : ι → R) :
    cauchyLikeHVec x = fun i ↦ (x i)⁻¹ :=
  rfl

/-- Entrywise evaluation of `cauchyLikeHVec`. -/
@[simp, grind =]
theorem cauchyLikeHVec_apply [Inv R] (x : ι → R) (i : ι) :
    cauchyLikeHVec x i = (x i)⁻¹ :=
  rfl

/-- The vector `z = (1 / 2) • (K⁻¹ *ᵥ h)` where `K = cauchy x x`. -/
noncomputable def cauchyLikeZVec {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  (1 / 2 : ℝ) • ((cauchy x x)⁻¹ *ᵥ cauchyLikeHVec x)

/-- Definitional equation for `cauchyLikeZVec`. -/
theorem cauchyLikeZVec_def {n : ℕ} (x : Fin n → ℝ) :
    cauchyLikeZVec x = (1 / 2 : ℝ) • ((cauchy x x)⁻¹ *ᵥ cauchyLikeHVec x) :=
  rfl

/-- The vector `w = X z` (`w_i = x_i z_i`). -/
noncomputable def cauchyLikeWVec {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  diagonal x *ᵥ cauchyLikeZVec x

/-- Definitional equation for `cauchyLikeWVec`. -/
theorem cauchyLikeWVec_def {n : ℕ} (x : Fin n → ℝ) :
    cauchyLikeWVec x = diagonal x *ᵥ cauchyLikeZVec x :=
  rfl

/-- Entrywise evaluation of `cauchyLikeWVec`. -/
@[simp, grind =]
theorem cauchyLikeWVec_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    cauchyLikeWVec x i = x i * cauchyLikeZVec x i := by
  simp [cauchyLikeWVec_def, mulVec_diagonal]

/-- The parity scalar `α_r = (1 - (-1)^{n + r}) / 2`. -/
noncomputable def cauchyLikeAlpha (n r : ℕ) : ℝ :=
  (1 - (-1 : ℝ) ^ (n + r)) / 2

/-- Definitional equation for `cauchyLikeAlpha`. -/
theorem cauchyLikeAlpha_def (n r : ℕ) :
    cauchyLikeAlpha n r = (1 - (-1 : ℝ) ^ (n + r)) / 2 :=
  rfl

/-- The signed half scalar `β_r = (-1)^{n + r + 1} / 2 = α_r - 1 / 2`. -/
noncomputable def cauchyLikeBeta (n r : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + r + 1) / 2

/-- Definitional equation for `cauchyLikeBeta`. -/
theorem cauchyLikeBeta_def (n r : ℕ) :
    cauchyLikeBeta n r = (-1 : ℝ) ^ (n + r + 1) / 2 :=
  rfl

/-- Difference identity relating `β_r` and `α_r`: `β_r = α_r - 1 / 2`. -/
theorem cauchyLikeBeta_eq_sub (n r : ℕ) :
    cauchyLikeBeta n r = cauchyLikeAlpha n r - 1 / 2 := by
  rw [cauchyLikeBeta_def, cauchyLikeAlpha_def, pow_succ]
  ring

/-- Sum formula for `β_p + β_q = ((-1)^{n + p + 1} + (-1)^{n + q + 1}) / 2`. -/
theorem cauchyLikeBeta_add_cauchyLikeBeta {n p q : ℕ} :
    cauchyLikeBeta n p + cauchyLikeBeta n q =
      ((-1 : ℝ) ^ (n + p + 1) + (-1 : ℝ) ^ (n + q + 1)) / 2 := by
  rw [cauchyLikeBeta_def, cauchyLikeBeta_def, add_div]

end Defs

/-! ### 2. Polynomial generating functions and Proposition 3.1 -/

section Identities

open Polynomial

/-- The generating polynomial `∏ k ∈ S, (1 + x_k X)` over `ℝ[X]`. -/
noncomputable def cauchyLikeProdPoly {ι : Type*} (x : ι → ℝ) (S : Finset ι) : ℝ[X] :=
  ∏ k ∈ S, (1 + Polynomial.C (x k) * Polynomial.X)

/-- Definitional equation for `cauchyLikeProdPoly`. -/
theorem cauchyLikeProdPoly_def {ι : Type*} (x : ι → ℝ) (S : Finset ι) :
    cauchyLikeProdPoly x S = ∏ k ∈ S, (1 + Polynomial.C (x k) * Polynomial.X) :=
  rfl

/-- The degree-`r` coefficient of `cauchyLikeProdPoly x S` equals the elementary symmetric
polynomial `e_r(x_S)`. -/
theorem coeff_cauchyLikeProdPoly {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n)) (r : ℕ) :
    (cauchyLikeProdPoly x S).coeff r =
      ((S.val.map x).esymm r : ℝ) := by
  classical
  induction S using Finset.induction_on generalizing r with
  | empty =>
    simp only [cauchyLikeProdPoly_def, Finset.prod_empty, Finset.empty_val, Multiset.map_zero]
    cases r with
    | zero => simp only [AddMonoidAlgebra.coeff_one_zero, Multiset.esymm_zero]
    | succ m =>
      simp [Polynomial.coeff_one,
        Multiset.esymm_of_card_lt (by simp : (0 : Multiset ℝ).card < m + 1)]
  | insert i S hi ih =>
    have hprod : cauchyLikeProdPoly x (insert i S) =
        (1 + Polynomial.C (x i) * Polynomial.X) * cauchyLikeProdPoly x S := by
      simp only [cauchyLikeProdPoly_def, Finset.prod_insert hi]
    have hval : (insert i S).val = i ::ₘ S.val := Finset.insert_val_of_notMem hi
    rw [hprod, hval, Multiset.map_cons]
    cases r with
    | zero =>
      simp only [add_mul, one_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul_zero, mul_zero, add_zero, Multiset.esymm_zero]
      simpa using ih 0
    | succ m =>
      rw [add_mul, one_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul, ih (m + 1), ih m, Multiset.esymm_cons, add_comm]

/-- The degree-`r` coefficient of `cauchyLikeProdPoly x Finset.univ` equals `esymmNodes x r`. -/
theorem coeff_cauchyLikeProdPoly_univ {n : ℕ} (x : Fin n → ℝ) (r : ℕ) :
    (cauchyLikeProdPoly x Finset.univ).coeff r = esymmNodes x r := by
  rw [coeff_cauchyLikeProdPoly, esymmNodes_def]

/-- The degree-`r` coefficient of `cauchyLikeProdPoly x (Finset.univ.erase i)` equals
`esymmNodesExcept x i r`. -/
theorem coeff_cauchyLikeProdPoly_erase {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (r : ℕ) :
    (cauchyLikeProdPoly x (Finset.univ.erase i)).coeff r = esymmNodesExcept x i r := by
  rw [coeff_cauchyLikeProdPoly, esymmNodesExcept_def]

/-- Factoring out the `i`-th linear term `(1 + x_i X)` from `cauchyLikeProdPoly x Finset.univ`. -/
theorem cauchyLikeProdPoly_univ_eq_mul_erase {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (1 + Polynomial.C (x i) * Polynomial.X) *
        cauchyLikeProdPoly x (Finset.univ.erase i) =
      cauchyLikeProdPoly x Finset.univ := by
  rw [cauchyLikeProdPoly_def, cauchyLikeProdPoly_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]

private theorem coeff_comp_neg_X (p : ℝ[X]) (r : ℕ) :
    (p.comp (-Polynomial.X)).coeff r = (-1 : ℝ) ^ r * p.coeff r := by
  have hneg : (-Polynomial.X : ℝ[X]) = Polynomial.C (-1 : ℝ) * Polynomial.X := by simp
  rw [hneg]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, hp, hq]
    ring
  | monomial k a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← Polynomial.C_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hkr
    · subst hkr; ring
    · simp

/-- Negating the indeterminate in `cauchyLikeProdPoly x S` multiplies the degree-`r` coefficient by
`(-1) ^ r`. -/
theorem coeff_cauchyLikeProdPoly_comp_neg {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n)) (r : ℕ) :
    ((cauchyLikeProdPoly x S).comp (-Polynomial.X)).coeff r =
      (-1 : ℝ) ^ r * (cauchyLikeProdPoly x S).coeff r :=
  coeff_comp_neg_X (cauchyLikeProdPoly x S) r

private theorem coeff_sum_eq_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (r : ℕ) :
    (∑ i ∈ s, f i).coeff r = ∑ i ∈ s, (f i).coeff r := by
  simp

private theorem eval_sum_eq_sum_eval {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (a : ℝ) :
    (∑ i ∈ s, f i).eval a = ∑ i ∈ s, (f i).eval a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private theorem ratFunc_eval_div {Q P : ℝ[X]} {a : ℝ} (hPa : P.eval a ≠ 0) :
    (algebraMap ℝ[X] (RatFunc ℝ) Q / algebraMap ℝ[X] (RatFunc ℝ) P).eval (RingHom.id ℝ) a =
      Q.eval a / P.eval a := by
  let g : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) Q / algebraMap ℝ[X] (RatFunc ℝ) P
  have hP_ne : P ≠ 0 := fun h0 ↦ hPa (by simp [h0])
  have hdvd : g.denom ∣ P := RatFunc.denom_div_dvd Q P
  have hden_eval : g.denom.eval a ≠ 0 := fun h0 ↦ hPa <| by
    obtain ⟨d, hd⟩ := hdvd
    rw [hd, Polynomial.eval_mul, h0, zero_mul]
  have hmul : g.num * P = g.denom * Q := by
    apply RatFunc.algebraMap_injective (K := ℝ)
    have h1 : algebraMap ℝ[X] (RatFunc ℝ) g.num / algebraMap ℝ[X] (RatFunc ℝ) g.denom = g :=
      RatFunc.num_div_denom g
    dsimp only [g] at h1
    rw [map_mul, map_mul]
    rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero g.denom_ne_zero)
      (RatFunc.algebraMap_ne_zero hP_ne)] at h1
    rw [mul_comm (algebraMap ℝ[X] (RatFunc ℝ) Q) _] at h1
    exact h1
  have hev := congrArg (Polynomial.eval a) hmul
  simp only [Polynomial.eval_mul] at hev
  change g.num.eval a / g.denom.eval a = Q.eval a / P.eval a
  rw [div_eq_div_iff hden_eval hPa]
  simpa [mul_comm] using hev

private theorem cauchy_mulVec_zVec {n : ℕ} {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i)
    (hx_inj : Function.Injective x) :
    cauchy x x *ᵥ cauchyLikeZVec x = (1 / 2 : ℝ) • cauchyLikeHVec x := by
  have hunit : IsUnit (cauchy x x) := (cauchy_posDef hx_pos hx_inj).isUnit
  rw [cauchyLikeZVec_def, Matrix.mulVec_smul, mulVec_mulVec,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hunit), one_mulVec]

/-- Entrywise identity `∑ j, z_j / (x_i + x_j) = 1 / (2 x_i)` for the kernel-inverse vector `z`. -/
theorem sum_zVec_div_add {n : ℕ} {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i)
    (hx_inj : Function.Injective x) (i : Fin n) :
    ∑ j : Fin n, cauchyLikeZVec x j / (x i + x j) = 1 / (2 * x i) := by
  have h := congrFun (cauchy_mulVec_zVec hx_pos hx_inj) i
  simp only [mulVec, dotProduct, cauchy_apply, Pi.smul_apply, smul_eq_mul,
    cauchyLikeHVec_apply] at h
  rw [show (1 / 2 : ℝ) * (x i)⁻¹ = 1 / (2 * x i) by ring] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Nonvanishing of `w = X z`: `w ≠ 0` whenever `0 < n` and nodes `x` are positive and pairwise
distinct. -/
theorem cauchyLikeWVec_ne_zero {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i)
    (hx_inj : Function.Injective x) :
    cauchyLikeWVec x ≠ 0 := by
  intro hw0
  let i₀ : Fin n := ⟨0, hn⟩
  have h0 : ∀ j : Fin n, cauchyLikeZVec x j = 0 := fun j ↦ by
    have hj := congrFun hw0 j
    simp only [cauchyLikeWVec_apply, Pi.zero_apply, mul_eq_zero] at hj
    exact hj.resolve_left (hx_pos j).ne'
  have hsum := sum_zVec_div_add hx_pos hx_inj i₀
  simp only [h0, zero_div, Finset.sum_const_zero] at hsum
  have hpos : (0 : ℝ) < 1 / (2 * x i₀) := one_div_pos.mpr (mul_pos two_pos (hx_pos i₀))
  linarith

private theorem ratFunc_sum_zVec_eq_div_and_isStrictlyProper {n : ℕ} (x : Fin n → ℝ) :
    let P : ℝ[X] := ∏ k : Fin n, (Polynomial.X + Polynomial.C (x k))
    let Q₂ : ℝ[X] := ∑ j : Fin n, Polynomial.C (cauchyLikeZVec x j) *
      ∏ k ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (x k))
    let g₂ : RatFunc ℝ := ∑ j : Fin n, RatFunc.C (cauchyLikeZVec x j) /
      (RatFunc.X + RatFunc.C (x j))
    g₂ = algebraMap ℝ[X] (RatFunc ℝ) Q₂ / algebraMap ℝ[X] (RatFunc ℝ) P ∧
      IsStrictlyProper g₂ := by
  intro P Q₂ g₂
  have hj_ne (j : Fin n) : (RatFunc.X + RatFunc.C (x j) : RatFunc ℝ) ≠ 0 := by
    intro h0
    have h1 : algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X + Polynomial.C (x j)) = 0 := by
      simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using h0
    have h2 := RatFunc.algebraMap_injective (K := ℝ) (h1.trans (map_zero _).symm)
    have hdeg := congrArg Polynomial.natDegree h2
    simp at hdeg
  have hg₂_eq_div : g₂ = algebraMap ℝ[X] (RatFunc ℝ) Q₂ / algebraMap ℝ[X] (RatFunc ℝ) P := by
    rw [show algebraMap ℝ[X] (RatFunc ℝ) Q₂ / algebraMap ℝ[X] (RatFunc ℝ) P =
        ∑ j : Fin n, (RatFunc.C (cauchyLikeZVec x j) *
            algebraMap ℝ[X] (RatFunc ℝ) (∏ k ∈ Finset.univ.erase j,
              (Polynomial.X + Polynomial.C (x k)))) /
          algebraMap ℝ[X] (RatFunc ℝ) P by
      simp only [Q₂, map_sum, map_mul, Finset.sum_div, RatFunc.algebraMap_C]]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsplit : P = (Polynomial.X + Polynomial.C (x j)) *
        ∏ k ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (x k)) := by
      simpa [P] using (Finset.mul_prod_erase Finset.univ
        (fun k ↦ Polynomial.X + Polynomial.C (x k)) (Finset.mem_univ j)).symm
    have hrest_ne : (algebraMap ℝ[X] (RatFunc ℝ)
        (∏ k ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (x k)))) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦
        (Polynomial.monic_X_add_C (x k)).ne_zero)
    rw [hsplit, map_mul, map_add, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rw [div_eq_div_iff (hj_ne j) (mul_ne_zero (hj_ne j) hrest_ne)]
    ring
  refine ⟨hg₂_eq_div, ?_⟩
  refine isStrictlyProper_sum Finset.univ _ fun j _ ↦ ?_
  by_cases hzj : cauchyLikeZVec x j = 0
  · simp [hzj]
  · refine Or.inr ?_
    have hden_deg : (RatFunc.X + RatFunc.C (x j) : RatFunc ℝ).intDegree = 1 := by
      have hsum : RatFunc.X + RatFunc.C (x j) =
          algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X + Polynomial.C (x j)) := by
        simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      rw [hsum, RatFunc.intDegree_polynomial, Polynomial.natDegree_X_add_C]
      norm_cast
    have hC_ne : (RatFunc.C (cauchyLikeZVec x j) : RatFunc ℝ) ≠ 0 := by
      rw [← RatFunc.algebraMap_C]
      exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hzj)
    rw [ratFunc_intDegree_div hC_ne (hj_ne j), RatFunc.intDegree_C, hden_deg]
    omega

private theorem two_smul_sum_zVec_mul_X_add_C_eq_sub {n : ℕ} {x : Fin n → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_inj : Function.Injective x) :
    Polynomial.C (2 : ℝ) * Polynomial.X *
        (∑ j : Fin n, Polynomial.C (cauchyLikeZVec x j) *
          ∏ k ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (x k))) =
      (∏ k : Fin n, (Polynomial.X + Polynomial.C (x k))) -
        (∏ k : Fin n, (Polynomial.X + Polynomial.C (x k))).comp (-Polynomial.X) := by
  let P : ℝ[X] := ∏ k : Fin n, (Polynomial.X + Polynomial.C (x k))
  let Pneg : ℝ[X] := P.comp (-Polynomial.X)
  let Q₂ : ℝ[X] := ∑ j : Fin n, Polynomial.C (cauchyLikeZVec x j) *
    ∏ k ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (x k))
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have hP_deg : P.natDegree = n := by
    rw [Polynomial.natDegree_prod _ _ fun k _ ↦ (Polynomial.monic_X_add_C (x k)).ne_zero]
    simp
  have hPneg_eq : Pneg = ∏ k : Fin n, (-Polynomial.X + Polynomial.C (x k)) := by
    simp only [Pneg, P, Polynomial.prod_comp, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.C_comp]
  have hPneg_deg : Pneg.natDegree ≤ n := by
    rw [← hP_deg]
    exact Polynomial.natDegree_comp_le.trans (by simp)
  have hX_dvd : Polynomial.X ∣ P - Pneg := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_sub,
      show Pneg.eval 0 = P.eval 0 by simp [Pneg, Polynomial.eval_comp], sub_self]
  obtain ⟨D, hD⟩ := hX_dvd
  let Q₁ : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * D
  have hQ₁_eq : Polynomial.C (2 : ℝ) * Polynomial.X * Q₁ = P - Pneg := by
    calc Polynomial.C (2 : ℝ) * Polynomial.X * Q₁
      _ = Polynomial.X * ((Polynomial.C (2 : ℝ) * Polynomial.C (1 / 2 : ℝ)) * D) := by
          dsimp only [Q₁]; ring
      _ = Polynomial.X * D := by
          rw [← map_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, map_one, one_mul]
      _ = P - Pneg := hD.symm
  have hQ₁_deg_lt : Q₁ = 0 ∨ Q₁.natDegree < n := by
    by_cases hQ₁_0 : Q₁ = 0
    · exact Or.inl hQ₁_0
    · right
      have hD_ne : D ≠ 0 := fun hD0 ↦ hQ₁_0 (by simp [Q₁, hD0])
      have hsub_deg : (P - Pneg).natDegree ≤ n :=
        (Polynomial.natDegree_sub_le P Pneg).trans (max_le hP_deg.le hPneg_deg)
      have hmul_deg : (P - Pneg).natDegree = D.natDegree + 1 := by
        rw [hD]
        exact Polynomial.natDegree_X_mul hD_ne
      have hQ₁D_deg : Q₁.natDegree = D.natDegree :=
        Polynomial.natDegree_C_mul (by norm_num : (1 / 2 : ℝ) ≠ 0)
      omega
  let g₁ : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) Q₁ / algebraMap ℝ[X] (RatFunc ℝ) P
  let g₂ : RatFunc ℝ := ∑ j : Fin n, RatFunc.C (cauchyLikeZVec x j) /
    (RatFunc.X + RatFunc.C (x j))
  have hg₁_prop : IsStrictlyProper g₁ := by
    rcases hQ₁_deg_lt with h0 | hlt
    · simp [g₁, h0]
    · by_cases hQ₁_0 : Q₁ = 0
      · simp [g₁, hQ₁_0]
      · refine Or.inr ?_
        rw [ratFunc_intDegree_div (RatFunc.algebraMap_ne_zero hQ₁_0)
          (RatFunc.algebraMap_ne_zero hP_ne),
          RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial, hP_deg]
        omega
  have hg₁_dvd : g₁.denom ∣ P := RatFunc.denom_div_dvd Q₁ P
  obtain ⟨hg₂_eq_div, hg₂_prop⟩ := ratFunc_sum_zVec_eq_div_and_isStrictlyProper x
  have hg₂_dvd : g₂.denom ∣ P := by
    dsimp only [g₂]
    rw [hg₂_eq_div]
    exact RatFunc.denom_div_dvd Q₂ P
  have heval : ∀ i : Fin n,
      g₁.eval (RingHom.id ℝ) (x i) = g₂.eval (RingHom.id ℝ) (x i) := fun i ↦ by
    have hPi : P.eval (x i) ≠ 0 := by
      simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ (add_pos (hx_pos i) (hx_pos k)).ne'
    have hPnegi : Pneg.eval (x i) = 0 := by
      rw [hPneg_eq, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hQ₁_eval : Q₁.eval (x i) / P.eval (x i) = 1 / (2 * x i) := by
      have hev := congrArg (Polynomial.eval (x i)) hQ₁_eq
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub,
        hPnegi, sub_zero] at hev
      have hx2 : (2 : ℝ) * x i ≠ 0 := (mul_pos two_pos (hx_pos i)).ne'
      rw [div_eq_div_iff hPi hx2]
      linarith
    have hQ₂_eval : Q₂.eval (x i) / P.eval (x i) = 1 / (2 * x i) := by
      have hev : Q₂.eval (x i) = ∑ j : Fin n, cauchyLikeZVec x j *
          ∏ k ∈ Finset.univ.erase j, (x i + x k) := by
        simp only [Q₂, eval_sum_eq_sum_eval, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
      rw [hev, Finset.sum_div, ← sum_zVec_div_add hx_pos hx_inj i]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hPi_split : P.eval (x i) = (x i + x j) *
          ∏ k ∈ Finset.univ.erase j, (x i + x k) := by
        simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C]
        exact (Finset.mul_prod_erase Finset.univ (fun k ↦ x i + x k) (Finset.mem_univ j)).symm
      have hprod_ne : (∏ k ∈ Finset.univ.erase j, (x i + x k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ (add_pos (hx_pos i) (hx_pos k)).ne'
      rw [hPi_split, mul_div_mul_right _ _ hprod_ne]
    dsimp only [g₁, g₂]
    rw [ratFunc_eval_div hPi, hg₂_eq_div, ratFunc_eval_div hPi, hQ₁_eval, hQ₂_eval]
  have hg_eq : g₁ = g₂ := eq_of_isStrictlyProper_of_denom_dvd_of_eval_eq
    hx_pos hx_inj hg₁_prop hg₂_prop hg₁_dvd hg₂_dvd heval
  have hQ_eq : Q₁ = Q₂ := by
    apply RatFunc.algebraMap_injective (K := ℝ)
    dsimp only [g₁, g₂] at hg_eq
    rw [hg₂_eq_div] at hg_eq
    have hP_alg_ne : algebraMap ℝ[X] (RatFunc ℝ) P ≠ 0 := RatFunc.algebraMap_ne_zero hP_ne
    exact (div_left_inj₀ hP_alg_ne).mp hg_eq
  change Polynomial.C (2 : ℝ) * Polynomial.X * Q₂ = P - Pneg
  rw [← hQ_eq, hQ₁_eq]

/-- Polynomial generating-function identity for `z`:
`2 ∑ j, z_j ∏_{k ≠ j} (1 + x_k X) = E(X) - (-1)^n E(-X)` where `E(X) = ∏ k, (1 + x_k X)`. -/
theorem two_smul_sum_zVec_mul_cauchyLikeProdPoly {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_inj : Function.Injective x) :
    (2 : ℝ) • ∑ j : Fin n, Polynomial.C (cauchyLikeZVec x j) *
        cauchyLikeProdPoly x (Finset.univ.erase j) =
      cauchyLikeProdPoly x Finset.univ -
        (-1 : ℝ) ^ n • (cauchyLikeProdPoly x Finset.univ).comp (-X) := by
  let P : ℝ[X] := ∏ k : Fin n, (Polynomial.X + Polynomial.C (x k))
  let Pneg : ℝ[X] := P.comp (-Polynomial.X)
  let Q₂ : ℝ[X] := ∑ j : Fin n, Polynomial.C (cauchyLikeZVec x j) *
    ∏ k ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (x k))
  have hPneg_eq : Pneg = ∏ k : Fin n, (-Polynomial.X + Polynomial.C (x k)) := by
    simp only [Pneg, P, Polynomial.prod_comp, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.C_comp]
  have hpoly_eq : Polynomial.C (2 : ℝ) * Polynomial.X * Q₂ = P - Pneg :=
    two_smul_sum_zVec_mul_X_add_C_eq_sub hx_pos hx_inj
  let φ : ℝ[X] →+* RatFunc ℝ := Polynomial.eval₂RingHom RatFunc.C (RatFunc.X⁻¹ : RatFunc ℝ)
  have hφ_X : φ Polynomial.X = RatFunc.X⁻¹ := Polynomial.eval₂_X _ _
  have hφ_C (a : ℝ) : φ (Polynomial.C a) = RatFunc.C a := Polynomial.eval₂_C _ _
  have hinv := congrArg φ hpoly_eq
  have hX_inv_prod (m : ℕ) (S : Finset (Fin n)) (hm : S.card = m) :
      RatFunc.X ^ m * φ (∏ k ∈ S, (Polynomial.X + Polynomial.C (x k))) =
        algebraMap ℝ[X] (RatFunc ℝ) (cauchyLikeProdPoly x S) := by
    rw [map_prod, cauchyLikeProdPoly_def, map_prod]
    have hpow : (RatFunc.X : RatFunc ℝ) ^ m = ∏ _k ∈ S, RatFunc.X := by
      rw [Finset.prod_const, hm]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [map_add, map_one, map_mul, hφ_X, hφ_C, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rw [mul_add, mul_inv_cancel₀ RatFunc.X_ne_zero, mul_comm RatFunc.X (RatFunc.C (x k))]
  have hP_inv : RatFunc.X ^ n * φ P =
      algebraMap ℝ[X] (RatFunc ℝ) (cauchyLikeProdPoly x Finset.univ) := by
    simpa [P] using hX_inv_prod n Finset.univ (by simp)
  have hPneg_inv : RatFunc.X ^ n * φ Pneg =
      (-1 : RatFunc ℝ) ^ n *
        algebraMap ℝ[X] (RatFunc ℝ)
          ((cauchyLikeProdPoly x Finset.univ).comp (-Polynomial.X)) := by
    rw [hPneg_eq, map_prod]
    have hpow : (RatFunc.X : RatFunc ℝ) ^ n = ∏ _k ∈ (Finset.univ : Finset (Fin n)), RatFunc.X := by
      simp
    have hnegpow : (-1 : RatFunc ℝ) ^ n =
        ∏ _k ∈ (Finset.univ : Finset (Fin n)), (-1 : RatFunc ℝ) := by
      simp
    have hcomp : (cauchyLikeProdPoly x Finset.univ).comp (-Polynomial.X) =
        ∏ k : Fin n, (1 - Polynomial.C (x k) * Polynomial.X) := by
      simp only [cauchyLikeProdPoly_def, Polynomial.prod_comp, Polynomial.add_comp,
        Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, mul_neg,
        ← sub_eq_add_neg]
    rw [hpow, ← Finset.prod_mul_distrib, hcomp, map_prod, hnegpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [map_add, map_neg, map_sub, map_one, map_mul, hφ_X, hφ_C, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C]
    rw [mul_add, mul_neg, mul_inv_cancel₀ RatFunc.X_ne_zero]
    ring
  have hQ₂_inv : RatFunc.X ^ (n - 1) * φ Q₂ =
      algebraMap ℝ[X] (RatFunc ℝ)
        (∑ j : Fin n, Polynomial.C (cauchyLikeZVec x j) *
          cauchyLikeProdPoly x (Finset.univ.erase j)) := by
    simp only [Q₂, map_sum, map_mul, hφ_C, RatFunc.algebraMap_C, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcard : (Finset.univ.erase j).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    rw [mul_left_comm]
    congr 1
    exact hX_inv_prod (n - 1) (Finset.univ.erase j) hcard
  have hmul_Xn := congrArg (fun f : RatFunc ℝ ↦ RatFunc.X ^ n * f) hinv
  simp only [map_mul, map_sub, hφ_X, hφ_C,
    show RatFunc.C (2 : ℝ) = (2 : RatFunc ℝ) from map_ofNat _ 2, mul_sub] at hmul_Xn
  have hLHS : RatFunc.X ^ n * (2 * RatFunc.X⁻¹ * φ Q₂) =
      2 * (RatFunc.X ^ (n - 1) * φ Q₂) := by
    have hpow : (RatFunc.X : RatFunc ℝ) ^ n * RatFunc.X⁻¹ = RatFunc.X ^ (n - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ RatFunc.X_ne_zero, mul_one, Nat.succ_sub_one]
    calc RatFunc.X ^ n * (2 * RatFunc.X⁻¹ * φ Q₂)
      _ = 2 * ((RatFunc.X ^ n * RatFunc.X⁻¹) * φ Q₂) := by ring
      _ = 2 * (RatFunc.X ^ (n - 1) * φ Q₂) := by rw [hpow]
  rw [hLHS, hQ₂_inv, hP_inv, hPneg_inv] at hmul_Xn
  apply RatFunc.algebraMap_injective (K := ℝ)
  have hlhs_map :
      algebraMap ℝ[X] (RatFunc ℝ) ((2 : ℝ) • ∑ j : Fin n, Polynomial.C (cauchyLikeZVec x j) *
        cauchyLikeProdPoly x (Finset.univ.erase j)) =
      2 * algebraMap ℝ[X] (RatFunc ℝ) (∑ j : Fin n, Polynomial.C (cauchyLikeZVec x j) *
        cauchyLikeProdPoly x (Finset.univ.erase j)) := by
    rw [Algebra.smul_def, Polynomial.algebraMap_eq, map_mul, RatFunc.algebraMap_C,
      show RatFunc.C (2 : ℝ) = (2 : RatFunc ℝ) from map_ofNat _ 2]
  have hrhs_map :
      algebraMap ℝ[X] (RatFunc ℝ) (cauchyLikeProdPoly x Finset.univ -
        (-1 : ℝ) ^ n • (cauchyLikeProdPoly x Finset.univ).comp (-X)) =
      algebraMap ℝ[X] (RatFunc ℝ) (cauchyLikeProdPoly x Finset.univ) -
        (-1 : RatFunc ℝ) ^ n *
          algebraMap ℝ[X] (RatFunc ℝ) ((cauchyLikeProdPoly x Finset.univ).comp (-X)) := by
    rw [map_sub, Algebra.smul_def, Polynomial.algebraMap_eq, map_mul, RatFunc.algebraMap_C]
    simp
  rw [hlhs_map, hrhs_map]
  exact hmul_Xn

/-- Scalar generating-function identity `u_rᵀ z = α_r e_r(x)` for positive pairwise distinct
nodes `x : Fin n → ℝ` and every `r : ℕ`. -/
theorem cauchyLikeVec_dotProduct_zVec {n : ℕ} {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i)
    (hx_inj : Function.Injective x) (r : ℕ) :
    cauchyLikeVec x r ⬝ᵥ cauchyLikeZVec x = cauchyLikeAlpha n r * esymmNodes x r := by
  cases n with
  | zero =>
    have hlhs : cauchyLikeVec x r ⬝ᵥ cauchyLikeZVec x = 0 := by simp [dotProduct]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [cauchyLikeAlpha_def]
    · have he : esymmNodes x r = 0 := esymmNodes_eq_zero_of_lt x (by simpa using hr)
      rw [hlhs, he, mul_zero]
  | succ m =>
    have hid := congrArg (fun p : ℝ[X] ↦ p.coeff r)
      (two_smul_sum_zVec_mul_cauchyLikeProdPoly (Nat.succ_pos m) hx_pos hx_inj)
    simp only [Algebra.smul_def, Polynomial.algebraMap_eq, Polynomial.coeff_sub,
      coeff_sum_eq_sum_coeff, Polynomial.coeff_C_mul, coeff_cauchyLikeProdPoly_erase,
      coeff_cauchyLikeProdPoly_univ, coeff_comp_neg_X] at hid
    have hdot : cauchyLikeVec x r ⬝ᵥ cauchyLikeZVec x =
        ∑ j : Fin (m + 1), cauchyLikeZVec x j * esymmNodesExcept x j r := by
      simp only [dotProduct, cauchyLikeVec_apply]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hrhs : esymmNodes x r - (-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ r * esymmNodes x r) =
        2 * (cauchyLikeAlpha (m + 1) r * esymmNodes x r) := by
      rw [cauchyLikeAlpha_def, pow_add]
      ring
    rw [← hdot, hrhs] at hid
    linarith

/-- Matrix-vector identity `B_n^{(r)}(x) z = α_r u_r` for positive pairwise distinct nodes
`x : Fin n → ℝ` and every `r : ℕ`. -/
theorem cauchyLikeAuxB_mulVec_zVec {n : ℕ} {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i)
    (hx_inj : Function.Injective x) (r : ℕ) :
    cauchyLikeAuxB x r *ᵥ cauchyLikeZVec x = cauchyLikeAlpha n r • cauchyLikeVec x r := by
  cases n with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ m =>
    have hpoly_z := two_smul_sum_zVec_mul_cauchyLikeProdPoly (Nat.succ_pos m) hx_pos hx_inj
    ext i
    let E : ℝ[X] := cauchyLikeProdPoly x Finset.univ
    let U : Fin (m + 1) → ℝ[X] := fun j ↦ cauchyLikeProdPoly x (Finset.univ.erase j)
    let lin : ℝ[X] := 1 - Polynomial.C (x i) * Polynomial.X
    have hlin_ne : lin ≠ 0 := by
      intro h0
      have h1 := congrArg (Polynomial.eval 0) h0
      simp [lin] at h1
    have hsum_z : ∑ j : Fin (m + 1), Polynomial.C (cauchyLikeZVec x j) * U j =
        (1 / 2 : ℝ) • (E - (-1 : ℝ) ^ (m + 1) • E.comp (-Polynomial.X)) := by
      have h := congrArg (fun p : ℝ[X] ↦ (1 / 2 : ℝ) • p) hpoly_z
      rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h
      exact h
    have hE_comp : E.comp (-Polynomial.X) = lin * (U i).comp (-Polynomial.X) := by
      have hfac := cauchyLikeProdPoly_univ_eq_mul_erase x i
      have h1 := congrArg (fun p : ℝ[X] ↦ p.comp (-Polynomial.X)) hfac
      simpa [E, U, lin, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.one_comp,
        Polynomial.C_comp, Polynomial.X_comp, mul_neg, sub_eq_add_neg] using h1.symm
    have hsum_i : ∑ j : Fin (m + 1), Polynomial.C (cauchyLikeZVec x j / (x i + x j)) =
        Polynomial.C (1 / (2 * x i)) := by
      rw [← map_sum, sum_zVec_div_add hx_pos hx_inj i]
    have hmul_eq :
        lin * ∑ j : Fin (m + 1),
            Polynomial.C (cauchyLikeZVec x j / (x i + x j)) *
              (Polynomial.C (x i) * U i + Polynomial.C (x j) * U j) =
          lin * ((1 / 2 : ℝ) • (U i - (-1 : ℝ) ^ (m + 1) • (U i).comp (-Polynomial.X))) := by
      have hterm_j (j : Fin (m + 1)) :
          lin * (Polynomial.C (cauchyLikeZVec x j / (x i + x j)) * (Polynomial.C (x j) * U j)) =
            Polynomial.C (cauchyLikeZVec x j) * U j -
              Polynomial.C (x i) * Polynomial.C (cauchyLikeZVec x j / (x i + x j)) * E := by
        have hxi_xj : x i + x j ≠ 0 := (add_pos (hx_pos i) (hx_pos j)).ne'
        have hUj : (1 + Polynomial.C (x j) * Polynomial.X) * U j = E :=
          cauchyLikeProdPoly_univ_eq_mul_erase x j
        calc lin * (Polynomial.C (cauchyLikeZVec x j / (x i + x j)) * (Polynomial.C (x j) * U j))
          _ = Polynomial.C (cauchyLikeZVec x j / (x i + x j)) *
                ((Polynomial.C (x j) * lin) * U j) := by ring
          _ = Polynomial.C (cauchyLikeZVec x j / (x i + x j)) *
                ((Polynomial.C (x i + x j) -
                  Polynomial.C (x i) * (1 + Polynomial.C (x j) * Polynomial.X)) * U j) := by
              congr 2; simp only [lin, map_add]; ring
          _ = (Polynomial.C (cauchyLikeZVec x j / (x i + x j)) * Polynomial.C (x i + x j)) * U j -
                Polynomial.C (x i) * Polynomial.C (cauchyLikeZVec x j / (x i + x j)) *
                  ((1 + Polynomial.C (x j) * Polynomial.X) * U j) := by ring
          _ = Polynomial.C (cauchyLikeZVec x j) * U j -
                Polynomial.C (x i) * Polynomial.C (cauchyLikeZVec x j / (x i + x j)) * E := by
              rw [← map_mul, div_mul_cancel₀ _ hxi_xj, hUj]
      have hsplit :
          (lin * ∑ j : Fin (m + 1),
              Polynomial.C (cauchyLikeZVec x j / (x i + x j)) *
                (Polynomial.C (x i) * U i + Polynomial.C (x j) * U j)) =
            lin * (Polynomial.C (x i) *
              (∑ j : Fin (m + 1), Polynomial.C (cauchyLikeZVec x j / (x i + x j))) * U i) +
            ∑ j : Fin (m + 1), lin * (Polynomial.C (cauchyLikeZVec x j / (x i + x j)) *
              (Polynomial.C (x j) * U j)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [mul_add]
        congr 1
        · congr 1
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        · exact Finset.mul_sum _ _ _
      have hxi_half : x i * (1 / (2 * x i)) = 1 / 2 := by
        have hxi : x i ≠ 0 := (hx_pos i).ne'
        field_simp
      rw [hsplit, hsum_i, ← map_mul, hxi_half]
      simp_rw [hterm_j, Finset.sum_sub_distrib, hsum_z, ← Finset.sum_mul, ← Finset.mul_sum, hsum_i]
      rw [← map_mul (Polynomial.C) (x i), hxi_half, hE_comp]
      simp only [Algebra.smul_def, Polynomial.algebraMap_eq]
      ring
    have hpoly_id := mul_left_cancel₀ hlin_ne hmul_eq
    have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff r) hpoly_id
    simp only [Algebra.smul_def, Polynomial.algebraMap_eq, coeff_sum_eq_sum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_sub,
      coeff_comp_neg_X] at hcoeff
    have hcoeff' :
        ∑ j : Fin (m + 1), cauchyLikeZVec x j / (x i + x j) *
            (x i * (U i).coeff r + x j * (U j).coeff r) =
          (1 / 2 : ℝ) * ((U i).coeff r - (-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ r * (U i).coeff r)) := by
      simpa only [mul_add, ← mul_assoc] using hcoeff
    simp only [U, coeff_cauchyLikeProdPoly_erase] at hcoeff'
    have hLHS_eq : (cauchyLikeAuxB x r *ᵥ cauchyLikeZVec x) i =
        ∑ j : Fin (m + 1),
          (cauchyLikeZVec x j / (x i + x j)) *
            (x i * esymmNodesExcept x i r + x j * esymmNodesExcept x j r) := by
      simp only [mulVec, dotProduct, cauchyLikeAuxB_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hRHS_eq : (cauchyLikeAlpha (m + 1) r • cauchyLikeVec x r) i =
        (1 / 2 : ℝ) * (esymmNodesExcept x i r -
          (-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ r * esymmNodesExcept x i r)) := by
      simp only [Pi.smul_apply, smul_eq_mul, cauchyLikeVec_apply, cauchyLikeAlpha_def, pow_add]
      ring
    rw [hLHS_eq, hRHS_eq]
    exact hcoeff'

/-- Cauchy diagonal action identity `K U_r w = β_r u_r` for positive pairwise distinct nodes
`x : Fin n → ℝ` and every `r : ℕ`. -/
theorem cauchy_mulVec_diag_mulVec_wVec {n : ℕ} {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i)
    (hx_inj : Function.Injective x) (r : ℕ) :
    cauchy x x *ᵥ (cauchyLikeDiag x r *ᵥ cauchyLikeWVec x) =
      cauchyLikeBeta n r • cauchyLikeVec x r := by
  have hB := cauchyLikeAuxB_mulVec_zVec hx_pos hx_inj r
  rw [cauchyLikeAuxB_eq_mul_add_mul, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec] at hB
  rw [cauchy_mulVec_zVec hx_pos hx_inj] at hB
  have hfirst : diagonal x *ᵥ (cauchyLikeDiag x r *ᵥ ((1 / 2 : ℝ) • cauchyLikeHVec x)) =
      (1 / 2 : ℝ) • cauchyLikeVec x r := by
    ext i
    simp only [mulVec_diagonal, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      cauchyLikeDiag_def, cauchyLikeHVec_apply, cauchyLikeVec_apply]
    have hxi : x i ≠ 0 := (hx_pos i).ne'
    field_simp
  rw [hfirst, ← cauchyLikeWVec_def] at hB
  ext i
  have hi := congrFun hB i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cauchyLikeBeta_eq_sub] at hi ⊢
  linarith

end Identities

end Papers.arxiv_2606_11100
