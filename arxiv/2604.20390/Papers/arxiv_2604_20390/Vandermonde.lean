module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francis Brown, "Multivariable Vandermonde
   determinants, amalgams of matrices and Specht modules", arXiv:2604.20390v1,
   https://arxiv.org/abs/2604.20390v1, DOI: https://doi.org/10.1016/j.jalgebra.2025.03.040.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2604_20390.AmalgamDet

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Order.PiLex

/-!
# Multivariable Vandermonde Matrices and Main Determinant Formulas

Formalization of Sections 2.1--2.3, Section 4, and the degree and product-configuration identities
from Section 6 of Francis Brown, *Multivariable Vandermonde determinants, amalgams of matrices and
Specht modules* (`arXiv:2604.20390v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

We define rectangular multivariable Vandermonde matrices under the Kronecker/colexicographic
monomial ordering (which makes splitting along any variable partition an exact matrix amalgam),
compare this ordering with literal graded lexicographic ordering (establishing the sign flip at
$\underline{N} = (3, 2)$ and agreement at $\underline{N} = (2, 2)$), and deduce Brown's first and
second multivariable Vandermonde determinant formulas, together with the iterated separated-factor
expansion, from the amalgam determinant identities.

## Source correspondence

- `§2.1`: `mvMonomial`, `mvVandermondeRect`, `mvVandermonde`, `mvVandermondeDegLex`,
  `det_mvVandermondeDegLex_eq_sign_mul`
- `Example 2.1`: `mvVandermonde_one`, `det_mvVandermonde_one`
- `§2.1` / `§4` ordering comparison (`N = (2, 2)` and `N = (3, 2)`): `degLexEquiv_two_two`,
  `mvVandermondeDegLex_two_two`, `degLexEquiv_three_two`, `det_mvVandermondeDegLex_three_two`,
  `degLex_ne_colex_three_two`
- `§2.2` / `Theorem 2.3`: `first_mvVandermonde_formula`
- `§2.3` / `Theorem 2.5`: `second_mvVandermonde_formula`, `second_mvVandermonde_formula_div`
- `Remark 2.7`: `det_mvVandermonde_eq_sum_separated_factors`
- `Lemma 4.1`: `mvVandermondeRect_eq_amalgam`, `mvVandermonde_eq_amalgam`,
  `det_mvVandermonde_eq_det_amalgam`
- `§6` (degree and product-configuration identities): `mvVandermondeDegree`,
  `two_mul_mvVandermondeDegree`, `two_mul_mvVandermondeDegree_sub`,
  `two_mul_mvVandermondeDegree_const`, `mvVandermondeDegree_append`, `productPoints`,
  `det_mvVandermonde_product_config`
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2604_20390

open TauCeti YoungDiagram

/-! ### 1. Multi-Indices, Mixed-Radix Colex Ordering, and Multivariable Vandermonde Matrices -/

/-- Product of rectangular degree bounds `∏ i : Fin r, N i`. -/
def rectProd {r : ℕ} (N : Fin r → ℕ) : ℕ := ∏ i : Fin r, N i

/-- Definitional unfolding of `rectProd`. -/
theorem rectProd_def {r : ℕ} (N : Fin r → ℕ) : rectProd N = ∏ i : Fin r, N i := by rfl

/-- Product of `Fin.append N₁ N₂` factors as `(∏ N₁) * (∏ N₂)`. -/
theorem prod_fin_append {k l : ℕ} (N₁ : Fin k → ℕ) (N₂ : Fin l → ℕ) :
    (∏ i : Fin (k + l), Fin.append N₁ N₂ i) = (∏ i : Fin k, N₁ i) * (∏ j : Fin l, N₂ j) := by
  rw [Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

/-- `rectProd` on the empty tuple equals `1`. -/
@[simp, grind =]
theorem rectProd_zero (N : Fin 0 → ℕ) : rectProd N = 1 := by simp [rectProd_def]

/-- `rectProd` on a singleton tuple equals its sole entry. -/
@[simp, grind =]
theorem rectProd_one (N : Fin 1 → ℕ) : rectProd N = N 0 := by simp [rectProd_def]

/-- `rectProd` is multiplicative under `Fin.append`. -/
theorem rectProd_append {k l : ℕ} (N₁ : Fin k → ℕ) (N₂ : Fin l → ℕ) :
    rectProd (Fin.append N₁ N₂) = rectProd N₁ * rectProd N₂ :=
  prod_fin_append N₁ N₂

/-- Concatenation of two bounded multi-indices along `Fin.append N₁ N₂`. -/
def multiIndexAppend {k l : ℕ} {N₁ : Fin k → ℕ} {N₂ : Fin l → ℕ}
    (α₁ : ∀ i : Fin k, Fin (N₁ i)) (α₂ : ∀ j : Fin l, Fin (N₂ j)) :
    ∀ i : Fin (k + l), Fin (Fin.append N₁ N₂ i) :=
  Fin.addCases (motive := fun i ↦ Fin (Fin.append N₁ N₂ i))
    (fun i ↦ Fin.cast (Fin.append_left N₁ N₂ i).symm (α₁ i))
    (fun j ↦ Fin.cast (Fin.append_right N₁ N₂ j).symm (α₂ j))

/-- Left projection of a concatenated multi-index. -/
def multiIndexLeft {k l : ℕ} {N₁ : Fin k → ℕ} {N₂ : Fin l → ℕ}
    (α : ∀ i : Fin (k + l), Fin (Fin.append N₁ N₂ i)) : ∀ i : Fin k, Fin (N₁ i) :=
  fun i ↦ Fin.cast (Fin.append_left N₁ N₂ i) (α (Fin.castAdd l i))

/-- Right projection of a concatenated multi-index. -/
def multiIndexRight {k l : ℕ} {N₁ : Fin k → ℕ} {N₂ : Fin l → ℕ}
    (α : ∀ i : Fin (k + l), Fin (Fin.append N₁ N₂ i)) : ∀ j : Fin l, Fin (N₂ j) :=
  fun j ↦ Fin.cast (Fin.append_right N₁ N₂ j) (α (Fin.natAdd k j))

/-- Coordinate value of `multiIndexAppend` on the left block. -/
@[simp, grind =]
theorem val_multiIndexAppend_castAdd {k l : ℕ} {N₁ : Fin k → ℕ} {N₂ : Fin l → ℕ}
    (α₁ : ∀ i : Fin k, Fin (N₁ i)) (α₂ : ∀ j : Fin l, Fin (N₂ j)) (i : Fin k) :
    (multiIndexAppend α₁ α₂ (Fin.castAdd l i)).val = (α₁ i).val := by
  simp [multiIndexAppend]

/-- Coordinate value of `multiIndexAppend` on the right block. -/
@[simp, grind =]
theorem val_multiIndexAppend_natAdd {k l : ℕ} {N₁ : Fin k → ℕ} {N₂ : Fin l → ℕ}
    (α₁ : ∀ i : Fin k, Fin (N₁ i)) (α₂ : ∀ j : Fin l, Fin (N₂ j)) (j : Fin l) :
    (multiIndexAppend α₁ α₂ (Fin.natAdd k j)).val = (α₂ j).val := by
  simp [multiIndexAppend]

/-- Left projection recovers `α₁`. -/
@[simp]
theorem multiIndexLeft_append {k l : ℕ} {N₁ : Fin k → ℕ} {N₂ : Fin l → ℕ}
    (α₁ : ∀ i : Fin k, Fin (N₁ i)) (α₂ : ∀ j : Fin l, Fin (N₂ j)) :
    multiIndexLeft (multiIndexAppend α₁ α₂) = α₁ := by
  funext i; exact Fin.ext (by simp [multiIndexLeft])

/-- Right projection recovers `α₂`. -/
@[simp]
theorem multiIndexRight_append {k l : ℕ} {N₁ : Fin k → ℕ} {N₂ : Fin l → ℕ}
    (α₁ : ∀ i : Fin k, Fin (N₁ i)) (α₂ : ∀ j : Fin l, Fin (N₂ j)) :
    multiIndexRight (multiIndexAppend α₁ α₂) = α₂ := by
  funext j; exact Fin.ext (by simp [multiIndexRight])

private def piSnocEquiv {r : ℕ} (N : Fin (r + 1) → ℕ) :
    (∀ i : Fin (r + 1), Fin (N i)) ≃
      ((∀ i : Fin r, Fin (N i.castSucc)) × Fin (N (Fin.last r))) where
  toFun α := (fun i ↦ α i.castSucc, α (Fin.last r))
  invFun p := Fin.lastCases (motive := fun i ↦ Fin (N i)) p.2 p.1
  left_inv α := funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
  right_inv p := Prod.ext (funext fun j ↦ by simp) (by simp)

/-- Canonical mixed-radix colexicographic equivalence
`(∀ i : Fin r, Fin (N i)) ≃ Fin (∏ i : Fin r, N i)` sending `(a₀, …, a_{r-1})` to
`a₀ + N₀ a₁ + N₀ N₁ a₂ + ⋯`, compatible with `amalgamEquiv` under every split `k + l = r`. -/
def colexEquiv : {r : ℕ} → (N : Fin r → ℕ) → (∀ i : Fin r, Fin (N i)) ≃ Fin (∏ i : Fin r, N i)
  | 0, _ =>
    { toFun := fun _ ↦ ⟨0, by simp⟩
      invFun := fun _ i ↦ Fin.elim0 i
      left_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun x ↦ Fin.ext (by
        have hx : x.val < 1 := by simpa using x.isLt
        dsimp; omega) }
  | r + 1, N =>
    (piSnocEquiv N).trans <|
      (Equiv.prodCongr (colexEquiv (fun i : Fin r ↦ N i.castSucc)) (Equiv.refl _)).trans <|
        (amalgamEquiv (∏ i : Fin r, N i.castSucc) (N (Fin.last r))).trans <|
          finCongr (Fin.prod_univ_castSucc N).symm

/-- Value of `colexEquiv` for `r = 0`. -/
@[simp, grind =]
theorem val_colexEquiv_zero (N : Fin 0 → ℕ) (α : ∀ i : Fin 0, Fin (N i)) :
    (colexEquiv N α).val = 0 := by rfl

/-- Mixed-radix recurrence for `(colexEquiv N α).val`. -/
theorem val_colexEquiv_succ {r : ℕ} (N : Fin (r + 1) → ℕ) (α : ∀ i : Fin (r + 1), Fin (N i)) :
    (colexEquiv N α).val =
      (colexEquiv (fun i : Fin r ↦ N i.castSucc) (fun i ↦ α i.castSucc)).val +
        (∏ i : Fin r, N i.castSucc) * (α (Fin.last r)).val := by
  simp [colexEquiv, piSnocEquiv]

/-- For `r = 1`, `(colexEquiv N α).val` equals `(α 0).val`. -/
@[simp, grind =]
theorem val_colexEquiv_one (N : Fin 1 → ℕ) (α : ∀ i : Fin 1, Fin (N i)) :
    (colexEquiv N α).val = (α 0).val := by
  rw [val_colexEquiv_succ, val_colexEquiv_zero]; simp

/-- For `r = 1`, `((colexEquiv N).symm c 0).val` equals `c.val`. -/
@[simp, grind =]
theorem val_colexEquiv_symm_one (N : Fin 1 → ℕ) (c : Fin (∏ i : Fin 1, N i)) :
    ((colexEquiv N).symm c 0).val = c.val := by
  rw [← val_colexEquiv_one N ((colexEquiv N).symm c)]
  exact congrArg Fin.val ((colexEquiv N).apply_symm_apply c)

private lemma val_colexEquiv_congr {r : ℕ} {N N' : Fin r → ℕ} (hN : N = N')
    {α : ∀ i : Fin r, Fin (N i)} {α' : ∀ i : Fin r, Fin (N' i)}
    (hα : ∀ i, (α i).val = (α' i).val) :
    (colexEquiv N α).val = (colexEquiv N' α').val := by
  subst hN; exact congrArg (fun x ↦ (colexEquiv N x).val) (funext fun i ↦ Fin.ext (hα i))

/-- Mixed-radix associativity: splitting along any `k + l` agrees with `amalgamEquiv`. -/
theorem val_colexEquiv_append {k l : ℕ} (N₁ : Fin k → ℕ) (N₂ : Fin l → ℕ)
    (α₁ : ∀ i : Fin k, Fin (N₁ i)) (α₂ : ∀ j : Fin l, Fin (N₂ j)) :
    (colexEquiv (Fin.append N₁ N₂) (multiIndexAppend α₁ α₂)).val =
      (colexEquiv N₁ α₁).val + (∏ i : Fin k, N₁ i) * (colexEquiv N₂ α₂).val := by
  induction l with
  | zero =>
    conv_rhs => rw [val_colexEquiv_zero, Nat.mul_zero, Nat.add_zero]
    refine val_colexEquiv_congr (funext fun i ↦ ?_) fun i ↦ ?_
    · simpa using Fin.append_left N₁ N₂ i
    · simpa using val_multiIndexAppend_castAdd α₁ α₂ i
  | succ l ih =>
    let N₂' : Fin l → ℕ := fun j ↦ N₂ j.castSucc
    let α₂' : ∀ j : Fin l, Fin (N₂' j) := fun j ↦ α₂ j.castSucc
    have hN : (fun i : Fin (k + l) ↦ Fin.append N₁ N₂ i.castSucc) = Fin.append N₁ N₂' := by
      funext i
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · change Fin.append N₁ N₂ (Fin.castAdd (l + 1) a) = Fin.append N₁ N₂' (Fin.castAdd l a)
        simp [Fin.append_left]
      · change Fin.append N₁ N₂ (Fin.natAdd k b.castSucc) = Fin.append N₁ N₂' (Fin.natAdd k b)
        simp [Fin.append_right, N₂']
    have hα : ∀ i : Fin (k + l),
        (multiIndexAppend α₁ α₂ i.castSucc).val = (multiIndexAppend α₁ α₂' i).val := fun i ↦ by
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · change (multiIndexAppend α₁ α₂ (Fin.castAdd (l + 1) a)).val =
          (multiIndexAppend α₁ α₂' (Fin.castAdd l a)).val
        simp
      · change (multiIndexAppend α₁ α₂ (Fin.natAdd k b.castSucc)).val =
          (multiIndexAppend α₁ α₂' (Fin.natAdd k b)).val
        simp [α₂']
    have hlast : (multiIndexAppend α₁ α₂ (Fin.last (k + l))).val = (α₂ (Fin.last l)).val := by
      rw [show Fin.last (k + l) = Fin.natAdd k (Fin.last l) from Fin.ext (by simp),
        val_multiIndexAppend_natAdd]
    have hstep := val_colexEquiv_succ (r := k + l) (Fin.append (m := k) (n := l + 1) N₁ N₂)
      (multiIndexAppend α₁ α₂)
    rw [hstep, val_colexEquiv_succ N₂ α₂, val_colexEquiv_congr hN hα, ih N₂' α₂',
      hN, prod_fin_append, hlast]
    ring

/-- Equivalence form of `colexEquiv` compatibility with `amalgamEquiv`. -/
theorem colexEquiv_append {k l : ℕ} (N₁ : Fin k → ℕ) (N₂ : Fin l → ℕ)
    (α₁ : ∀ i : Fin k, Fin (N₁ i)) (α₂ : ∀ j : Fin l, Fin (N₂ j)) :
    colexEquiv (Fin.append N₁ N₂) (multiIndexAppend α₁ α₂) =
      Fin.cast (prod_fin_append N₁ N₂).symm
        (amalgamEquiv (∏ i, N₁ i) (∏ j, N₂ j) (colexEquiv N₁ α₁, colexEquiv N₂ α₂)) :=
  Fin.ext (by simp [val_colexEquiv_append])

/-- Inverse form of `colexEquiv` compatibility with `amalgamEquiv`. -/
theorem colexEquiv_symm_cast_append {k l : ℕ} (N₁ : Fin k → ℕ) (N₂ : Fin l → ℕ)
    (c : Fin ((∏ i, N₁ i) * (∏ j, N₂ j))) :
    (colexEquiv (Fin.append N₁ N₂)).symm (Fin.cast (prod_fin_append N₁ N₂).symm c) =
      multiIndexAppend
        ((colexEquiv N₁).symm ((amalgamEquiv (∏ i, N₁ i) (∏ j, N₂ j)).symm c).1)
        ((colexEquiv N₂).symm ((amalgamEquiv (∏ i, N₁ i) (∏ j, N₂ j)).symm c).2) := by
  rw [Equiv.symm_apply_eq, colexEquiv_append]
  simp

/-- Monomial evaluation `∏ i, (z i) ^ (α i).val`. -/
def mvMonomial {r : ℕ} {R : Type*} [CommSemiring R] (N : Fin r → ℕ)
    (α : ∀ i : Fin r, Fin (N i)) (z : Fin r → R) : R :=
  ∏ i : Fin r, z i ^ (α i).val

/-- Definitional unfolding of `mvMonomial`. -/
theorem mvMonomial_def {r : ℕ} {R : Type*} [CommSemiring R] (N : Fin r → ℕ)
    (α : ∀ i : Fin r, Fin (N i)) (z : Fin r → R) :
    mvMonomial N α z = ∏ i : Fin r, z i ^ (α i).val := by rfl

/-- Single-variable evaluation of `mvMonomial`. -/
@[simp, grind =]
theorem mvMonomial_one {R : Type*} [CommSemiring R] (N : Fin 1 → ℕ)
    (α : ∀ i : Fin 1, Fin (N i)) (z : Fin 1 → R) :
    mvMonomial N α z = z 0 ^ (α 0).val := by
  simp [mvMonomial_def]

/-- Multiplicativity of `mvMonomial` under `multiIndexAppend`. -/
theorem mvMonomial_append {k l : ℕ} {R : Type*} [CommSemiring R]
    (N₁ : Fin k → ℕ) (N₂ : Fin l → ℕ)
    (α₁ : ∀ i : Fin k, Fin (N₁ i)) (α₂ : ∀ j : Fin l, Fin (N₂ j)) (z : Fin (k + l) → R) :
    mvMonomial (Fin.append N₁ N₂) (multiIndexAppend α₁ α₂) z =
      mvMonomial N₁ α₁ (fun i ↦ z (Fin.castAdd l i)) *
        mvMonomial N₂ α₂ (fun j ↦ z (Fin.natAdd k j)) := by
  simp only [mvMonomial_def, Fin.prod_univ_add, val_multiIndexAppend_castAdd,
    val_multiIndexAppend_natAdd]

/-- Rectangular `K × (∏ N)` multivariable Vandermonde matrix in Kronecker/colex column order. -/
def mvVandermondeRect {r K : ℕ} {R : Type*} [CommSemiring R] (N : Fin r → ℕ)
    (z : Fin K → Fin r → R) : Matrix (Fin K) (Fin (∏ i : Fin r, N i)) R :=
  Matrix.of fun i j ↦ mvMonomial N ((colexEquiv N).symm j) (z i)

/-- Definitional unfolding of `mvVandermondeRect`. -/
theorem mvVandermondeRect_def {r K : ℕ} {R : Type*} [CommSemiring R] (N : Fin r → ℕ)
    (z : Fin K → Fin r → R) :
    mvVandermondeRect N z =
      Matrix.of fun i j ↦ mvMonomial N ((colexEquiv N).symm j) (z i) := by rfl

/-- Entrywise evaluation of `mvVandermondeRect`. -/
@[simp, grind =]
theorem mvVandermondeRect_apply {r K : ℕ} {R : Type*} [CommSemiring R] (N : Fin r → ℕ)
    (z : Fin K → Fin r → R) (i : Fin K) (j : Fin (∏ k : Fin r, N k)) :
    mvVandermondeRect N z i j = mvMonomial N ((colexEquiv N).symm j) (z i) := by rfl

/-- Square `(∏ N) × (∏ N)` multivariable Vandermonde matrix in Kronecker/colex column order. -/
def mvVandermonde {r : ℕ} {R : Type*} [CommSemiring R] (N : Fin r → ℕ)
    (z : Fin (∏ i : Fin r, N i) → Fin r → R) :
    Matrix (Fin (∏ i : Fin r, N i)) (Fin (∏ i : Fin r, N i)) R :=
  mvVandermondeRect N z

/-- Definitional unfolding of `mvVandermonde`. -/
theorem mvVandermonde_def {r : ℕ} {R : Type*} [CommSemiring R] (N : Fin r → ℕ)
    (z : Fin (∏ i : Fin r, N i) → Fin r → R) :
    mvVandermonde N z = mvVandermondeRect N z := by rfl

/-- Entrywise evaluation of `mvVandermonde`. -/
@[simp, grind =]
theorem mvVandermonde_apply {r : ℕ} {R : Type*} [CommSemiring R] (N : Fin r → ℕ)
    (z : Fin (∏ i : Fin r, N i) → Fin r → R) (i j : Fin (∏ k : Fin r, N k)) :
    mvVandermonde N z i j = mvMonomial N ((colexEquiv N).symm j) (z i) := by rfl

/-- For `r = 1`, `mvVandermonde N z` reindexed along `Fin.prod_univ_one` is the classical
1-variable Vandermonde matrix `Matrix.vandermonde`. -/
theorem mvVandermonde_one {R : Type*} [CommRing R] (N : Fin 1 → ℕ)
    (z : Fin (∏ i : Fin 1, N i) → Fin 1 → R) :
    (mvVandermonde N z).submatrix (finCongr (Fin.prod_univ_one N).symm)
        (finCongr (Fin.prod_univ_one N).symm) =
      Matrix.vandermonde (fun i : Fin (N 0) ↦ z (Fin.cast (Fin.prod_univ_one N).symm i) 0) := by
  ext i j
  simp [Matrix.vandermonde_apply]

/-- Classical 1-variable Vandermonde determinant formula for `r = 1`. -/
theorem det_mvVandermonde_one {R : Type*} [CommRing R] (N : Fin 1 → ℕ)
    (z : Fin (∏ i : Fin 1, N i) → Fin 1 → R) :
    (mvVandermonde N z).det =
      ∏ i : Fin (∏ k : Fin 1, N k), ∏ j ∈ Finset.Ioi i, (z j 0 - z i 0) := by
  let e : Fin (N 0) ≃ Fin (∏ i : Fin 1, N i) := finCongr (Fin.prod_univ_one N).symm
  rw [← Matrix.det_submatrix_equiv_self e, mvVandermonde_one, Matrix.det_vandermonde]
  refine Fintype.prod_equiv e _ _ fun i ↦ ?_
  refine Finset.prod_bij (fun j _ ↦ e j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun b hb ↦ ⟨e.symm b, ?_, by simp⟩) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_Ioi, e, Fin.lt_def, finCongr_apply, Fin.val_cast] at hj ⊢; exact hj
  · simp only [Finset.mem_Ioi, e, Fin.lt_def, finCongr_apply, Fin.val_cast] at hb ⊢; exact hb

/-- The multivariable Vandermonde determinant vanishes whenever two points coincide. -/
theorem det_mvVandermonde_eq_zero_of_row_eq {r : ℕ} {R : Type*} [CommRing R] (N : Fin r → ℕ)
    (z : Fin (∏ i : Fin r, N i) → Fin r → R) {i j : Fin (∏ k : Fin r, N k)}
    (hij : i ≠ j) (hz : z i = z j) :
    (mvVandermonde N z).det = 0 :=
  Matrix.det_zero_of_row_eq hij (funext fun c ↦ by simp [hz])

/-! ### 2. Graded Lexicographic Ordering and Comparison with Colex -/

/-- Literal graded lexicographic strict order on bounded multi-indices: compare total degree
`∑ i, (α i).val` ascending, then compare exponent tuples lexicographically descending
(corresponding to variable precedence `z^(1) > z^(2) > ⋯ > z^(r)`). -/
def degLexLT {r : ℕ} {N : Fin r → ℕ} (α β : ∀ i : Fin r, Fin (N i)) : Prop :=
  (∑ i : Fin r, (α i).val) < (∑ i : Fin r, (β i).val) ∨
    ((∑ i : Fin r, (α i).val) = (∑ i : Fin r, (β i).val) ∧
      ∃ i : Fin r, (∀ j : Fin r, j < i → (α j).val = (β j).val) ∧ (β i).val < (α i).val)

/-- Definitional unfolding of `degLexLT`. -/
theorem degLexLT_def {r : ℕ} {N : Fin r → ℕ} (α β : ∀ i : Fin r, Fin (N i)) :
    degLexLT α β ↔
      (∑ i : Fin r, (α i).val) < (∑ i : Fin r, (β i).val) ∨
        ((∑ i : Fin r, (α i).val) = (∑ i : Fin r, (β i).val) ∧
          ∃ i : Fin r, (∀ j : Fin r, j < i → (α j).val = (β j).val) ∧ (β i).val < (α i).val) :=
  Iff.rfl

private def degLexKey {r : ℕ} {N : Fin r → ℕ} (α : ∀ i : Fin r, Fin (N i)) :
    ℕ ×ₗ Lex (Fin r → ℕᵒᵈ) :=
  toLex (∑ i : Fin r, (α i).val, toLex fun i : Fin r ↦ OrderDual.toDual (α i).val)

private lemma degLexKey_injective {r : ℕ} {N : Fin r → ℕ} :
    Function.Injective (degLexKey (N := N)) := by
  intro α β h
  funext i
  exact Fin.ext (congrFun (congrArg (fun p : ℕ ×ₗ Lex (Fin r → ℕᵒᵈ) ↦ ofLex (ofLex p).2) h) i)

private lemma degLexLT_iff_key_lt {r : ℕ} {N : Fin r → ℕ} (α β : ∀ i : Fin r, Fin (N i)) :
    degLexLT α β ↔ degLexKey α < degLexKey β := by
  rw [degLexLT_def, degLexKey, degLexKey, Prod.Lex.toLex_lt_toLex]
  rfl

private lemma card_degLexKey_image {r : ℕ} (N : Fin r → ℕ) :
    (Finset.univ.image (degLexKey (N := N))).card = ∏ i : Fin r, N i := by
  classical
  rw [Finset.card_image_of_injective _ degLexKey_injective, Finset.card_univ, Fintype.card_pi]
  simp

/-- Canonical equivalence enumerating `(∀ i : Fin r, Fin (N i))` in literal graded
lexicographic order `degLexLT`. -/
noncomputable def degLexEquiv {r : ℕ} (N : Fin r → ℕ) :
    (∀ i : Fin r, Fin (N i)) ≃ Fin (∏ i : Fin r, N i) := by
  classical
  exact (Equiv.ofBijective (fun α ↦ (⟨degLexKey α, Finset.mem_image_of_mem _ (Finset.mem_univ α)⟩ :
      ↥(Finset.univ.image (degLexKey (N := N)))))
    ⟨fun _ _ h ↦ degLexKey_injective (congrArg Subtype.val h),
     fun ⟨_, hy⟩ ↦ by
       obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hy
       exact ⟨α, rfl⟩⟩).trans
    (Finset.orderIsoOfFin (Finset.univ.image (degLexKey (N := N)))
      (card_degLexKey_image N)).symm.toEquiv

/-- `degLexEquiv N` is strictly order-preserving for `degLexLT`. -/
theorem degLexEquiv_lt_iff {r : ℕ} (N : Fin r → ℕ) (α β : ∀ i : Fin r, Fin (N i)) :
    degLexEquiv N α < degLexEquiv N β ↔ degLexLT α β := by
  classical
  rw [degLexLT_iff_key_lt]
  let o := Finset.orderIsoOfFin (Finset.univ.image (degLexKey (N := N))) (card_degLexKey_image N)
  change o.symm ⟨degLexKey α, _⟩ < o.symm ⟨degLexKey β, _⟩ ↔ _
  exact o.symm.lt_iff_lt

/-- Uniqueness of the `degLexLT`-preserving bijection into `Fin (∏ i, N i)`. -/
theorem eq_degLexEquiv_of_lt_iff {r : ℕ} (N : Fin r → ℕ)
    (e : (∀ i : Fin r, Fin (N i)) ≃ Fin (∏ i : Fin r, N i))
    (he : ∀ α β, e α < e β ↔ degLexLT α β) :
    e = degLexEquiv N := by
  let f : Equiv.Perm (Fin (∏ i : Fin r, N i)) := (degLexEquiv N).symm.trans e
  have hf : StrictMono f := fun a b hab ↦ by
    change e ((degLexEquiv N).symm a) < e ((degLexEquiv N).symm b)
    rw [he, ← degLexEquiv_lt_iff]
    simpa using hab
  have hfs : StrictMono f.symm := fun a b hab ↦ by
    change degLexEquiv N (e.symm a) < degLexEquiv N (e.symm b)
    rw [degLexEquiv_lt_iff, ← he]
    simpa using hab
  have hfid : ∀ x, f x = x := fun x ↦
    le_antisymm (by simpa using hfs.id_le (f x)) (hf.id_le x)
  exact Equiv.ext fun α ↦ by simpa [f] using hfid (degLexEquiv N α)

/-- Square multivariable Vandermonde matrix ordered in literal graded lexicographic order. -/
noncomputable def mvVandermondeDegLex {r : ℕ} {R : Type*} [CommSemiring R] (N : Fin r → ℕ)
    (z : Fin (∏ i : Fin r, N i) → Fin r → R) :
    Matrix (Fin (∏ i : Fin r, N i)) (Fin (∏ i : Fin r, N i)) R :=
  Matrix.of fun i j ↦ mvMonomial N ((degLexEquiv N).symm j) (z i)

/-- Definitional unfolding of `mvVandermondeDegLex`. -/
theorem mvVandermondeDegLex_def {r : ℕ} {R : Type*} [CommSemiring R] (N : Fin r → ℕ)
    (z : Fin (∏ i : Fin r, N i) → Fin r → R) :
    mvVandermondeDegLex N z =
      Matrix.of fun i j ↦ mvMonomial N ((degLexEquiv N).symm j) (z i) := by rfl

/-- Entrywise evaluation of `mvVandermondeDegLex`. -/
@[simp, grind =]
theorem mvVandermondeDegLex_apply {r : ℕ} {R : Type*} [CommSemiring R] (N : Fin r → ℕ)
    (z : Fin (∏ i : Fin r, N i) → Fin r → R) (i j : Fin (∏ k : Fin r, N k)) :
    mvVandermondeDegLex N z i j = mvMonomial N ((degLexEquiv N).symm j) (z i) := by rfl

/-- `mvVandermondeDegLex N z` is a column permutation of `mvVandermonde N z`. -/
theorem mvVandermondeDegLex_eq_submatrix_mvVandermonde {r : ℕ} {R : Type*} [CommSemiring R]
    (N : Fin r → ℕ) (z : Fin (∏ i : Fin r, N i) → Fin r → R) :
    mvVandermondeDegLex N z =
      (mvVandermonde N z).submatrix id ((degLexEquiv N).symm.trans (colexEquiv N)) := by
  ext i j
  simp

/-- Relation between graded-lexicographic and colexicographic multivariable Vandermonde
determinants: they differ by the sign of the column permutation. -/
theorem det_mvVandermondeDegLex_eq_sign_mul {r : ℕ} {R : Type*} [CommRing R]
    (N : Fin r → ℕ) (z : Fin (∏ i : Fin r, N i) → Fin r → R) :
    (mvVandermondeDegLex N z).det =
      (Equiv.Perm.sign ((colexEquiv N).symm.trans (degLexEquiv N)) : R) *
        (mvVandermonde N z).det := by
  rw [mvVandermondeDegLex_eq_submatrix_mvVandermonde, Matrix.det_permute',
    show ((degLexEquiv N).symm.trans (colexEquiv N)) =
      ((colexEquiv N).symm.trans (degLexEquiv N))⁻¹ from rfl,
    Equiv.Perm.sign_inv]

private lemma degLexLT_fin2_iff {N : Fin 2 → ℕ} (α β : ∀ i : Fin 2, Fin (N i)) :
    degLexLT α β ↔
      (α 0).val + (α 1).val < (β 0).val + (β 1).val ∨
        ((α 0).val + (α 1).val = (β 0).val + (β 1).val ∧
          ((β 0).val < (α 0).val ∨ ((α 0).val = (β 0).val ∧ (β 1).val < (α 1).val))) := by
  rw [degLexLT_def, Fin.sum_univ_two, Fin.sum_univ_two]
  refine or_congr_right (and_congr_right fun _ ↦ ⟨?_, ?_⟩)
  · rintro ⟨i, hp, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr ⟨hp 0 (by decide), hi⟩
  · rintro (h0 | ⟨h0, h1⟩)
    · exact ⟨0, fun j hj ↦ (Fin.not_lt_zero j hj).elim, h0⟩
    · exact ⟨1, fun j hj ↦ by
        have : j = 0 := Fin.ext (by have := hj; omega)
        subst this; exact h0, h1⟩

/-- At `N = ![2, 2]`, graded-lexicographic order coincides with colexicographic order. -/
theorem degLexEquiv_two_two : degLexEquiv ![2, 2] = colexEquiv ![2, 2] := by
  refine (eq_degLexEquiv_of_lt_iff ![2, 2] (colexEquiv ![2, 2]) fun α β ↦ ?_).symm
  have hcolex : ∀ γ : ∀ i : Fin 2, Fin ((![2, 2] : Fin 2 → ℕ) i),
      (colexEquiv ![2, 2] γ).val = (γ 0).val + 2 * (γ 1).val := fun γ ↦ by
    rw [val_colexEquiv_succ, val_colexEquiv_one]; rfl
  rw [Fin.lt_def, hcolex α, hcolex β, degLexLT_fin2_iff]
  have ha0 : (α 0).val < 2 := (α 0).isLt
  have ha1 : (α 1).val < 2 := (α 1).isLt
  have hb0 : (β 0).val < 2 := (β 0).isLt
  have hb1 : (β 1).val < 2 := (β 1).isLt
  omega

/-- At `N = ![2, 2]`, the graded-lexicographic and colexicographic Vandermonde matrices agree. -/
theorem mvVandermondeDegLex_two_two {R : Type*} [CommSemiring R]
    (z : Fin (∏ i : Fin 2, (![2, 2] : Fin 2 → ℕ) i) → Fin 2 → R) :
    mvVandermondeDegLex ![2, 2] z = mvVandermonde ![2, 2] z := by
  ext i j
  simp [degLexEquiv_two_two]

/-- At `N = ![3, 2]`, graded-lexicographic order differs from colexicographic order by the single
transposition swapping column `2` (`x^2`) and column `3` (`y`). -/
theorem degLexEquiv_three_two :
    degLexEquiv ![3, 2] =
      (colexEquiv ![3, 2]).trans (Equiv.swap ⟨2, by decide⟩ ⟨3, by decide⟩) := by
  let τ : Equiv.Perm (Fin (∏ i : Fin 2, (![3, 2] : Fin 2 → ℕ) i)) :=
    Equiv.swap ⟨2, by decide⟩ ⟨3, by decide⟩
  refine (eq_degLexEquiv_of_lt_iff ![3, 2] ((colexEquiv ![3, 2]).trans τ) fun α β ↦ ?_).symm
  have hcolex : ∀ γ : ∀ i : Fin 2, Fin ((![3, 2] : Fin 2 → ℕ) i),
      (colexEquiv ![3, 2] γ).val = (γ 0).val + 3 * (γ 1).val := fun γ ↦ by
    rw [val_colexEquiv_succ, val_colexEquiv_one]; rfl
  have hτval : ∀ x : Fin (∏ i : Fin 2, (![3, 2] : Fin 2 → ℕ) i),
      (τ x).val = if x.val = 2 then 3 else if x.val = 3 then 2 else x.val := fun x ↦ by
    fin_cases x <;> decide
  simp only [Equiv.trans_apply, Fin.lt_def, hτval, hcolex, degLexLT_fin2_iff]
  have ha0 : (α 0).val < 3 := (α 0).isLt
  have ha1 : (α 1).val < 2 := (α 1).isLt
  have hb0 : (β 0).val < 3 := (β 0).isLt
  have hb1 : (β 1).val < 2 := (β 1).isLt
  split_ifs <;> omega

/-- At `N = ![3, 2]`, the permutation from colex to graded-lex order has sign `-1`. -/
theorem sign_colex_to_degLex_three_two :
    Equiv.Perm.sign ((colexEquiv ![3, 2]).symm.trans (degLexEquiv ![3, 2])) = -1 := by
  have h : (colexEquiv ![3, 2]).symm.trans (degLexEquiv ![3, 2]) =
      Equiv.swap ⟨2, by decide⟩ ⟨3, by decide⟩ := by
    ext x
    simp [degLexEquiv_three_two]
  rw [h, Equiv.Perm.sign_swap (by decide)]

/-- At `N = ![3, 2]`, the graded-lexicographic and colexicographic Vandermonde determinants are
negatives of each other. -/
theorem det_mvVandermondeDegLex_three_two {R : Type*} [CommRing R]
    (z : Fin (∏ i : Fin 2, (![3, 2] : Fin 2 → ℕ) i) → Fin 2 → R) :
    (mvVandermondeDegLex ![3, 2] z).det = -(mvVandermonde ![3, 2] z).det := by
  rw [det_mvVandermondeDegLex_eq_sign_mul, sign_colex_to_degLex_three_two]
  simp

/-! ### 3. Multivariable Vandermonde Matrix as Amalgamated Product -/

/-- Left coordinate projection `Fin (k + l) → R` to `Fin k → R` on a list of `K` points. -/
def splitPointsLeft {k l K : ℕ} {R : Type*} (z : Fin K → Fin (k + l) → R) :
    Fin K → Fin k → R :=
  fun p i ↦ z p (Fin.castAdd l i)

/-- Definitional unfolding of `splitPointsLeft`. -/
theorem splitPointsLeft_def {k l K : ℕ} {R : Type*} (z : Fin K → Fin (k + l) → R) :
    splitPointsLeft z = fun p i ↦ z p (Fin.castAdd l i) := by rfl

/-- Entrywise evaluation of `splitPointsLeft`. -/
@[simp, grind =]
theorem splitPointsLeft_apply {k l K : ℕ} {R : Type*} (z : Fin K → Fin (k + l) → R)
    (p : Fin K) (i : Fin k) : splitPointsLeft z p i = z p (Fin.castAdd l i) := by rfl

/-- Right coordinate projection `Fin (k + l) → R` to `Fin l → R` on a list of `K` points. -/
def splitPointsRight {k l K : ℕ} {R : Type*} (z : Fin K → Fin (k + l) → R) :
    Fin K → Fin l → R :=
  fun p j ↦ z p (Fin.natAdd k j)

/-- Definitional unfolding of `splitPointsRight`. -/
theorem splitPointsRight_def {k l K : ℕ} {R : Type*} (z : Fin K → Fin (k + l) → R) :
    splitPointsRight z = fun p j ↦ z p (Fin.natAdd k j) := by rfl

/-- Entrywise evaluation of `splitPointsRight`. -/
@[simp, grind =]
theorem splitPointsRight_apply {k l K : ℕ} {R : Type*} (z : Fin K → Fin (k + l) → R)
    (p : Fin K) (j : Fin l) : splitPointsRight z p j = z p (Fin.natAdd k j) := by rfl

/-- Rectangular multivariable Vandermonde matrix `mvVandermondeRect (Fin.append N₁ N₂) z` with
columns reindexed via `prod_fin_append` equals the matrix amalgam of the left and right Vandermonde
matrices. -/
theorem mvVandermondeRect_eq_amalgam {k l : ℕ} {R : Type*} [CommSemiring R]
    (N₁ : Fin k → ℕ) (N₂ : Fin l → ℕ)
    (z : Fin ((∏ i, N₁ i) * (∏ j, N₂ j)) → Fin (k + l) → R) :
    (mvVandermondeRect (Fin.append N₁ N₂) z).submatrix id (finCongr (prod_fin_append N₁ N₂).symm) =
      mvVandermondeRect N₁ (splitPointsLeft z) ⋆ mvVandermondeRect N₂ (splitPointsRight z) := by
  ext p c
  simp only [Matrix.submatrix_apply, id_eq, finCongr_apply, mvVandermondeRect_apply,
    amalgam_apply, colexEquiv_symm_cast_append, mvMonomial_append]
  rfl

/-- Reindexing both rows and columns of `mvVandermonde (Fin.append N₁ N₂)` along `prod_fin_append`
yields the matrix amalgam `V_{N₁}(z') ⋆ V_{N₂}(z'')`. -/
theorem mvVandermonde_eq_amalgam {k l : ℕ} {R : Type*} [CommSemiring R]
    (N₁ : Fin k → ℕ) (N₂ : Fin l → ℕ)
    (z : Fin ((∏ i, N₁ i) * (∏ j, N₂ j)) → Fin (k + l) → R) :
    (mvVandermonde (Fin.append N₁ N₂) (z ∘ finCongr (prod_fin_append N₁ N₂))).submatrix
        (finCongr (prod_fin_append N₁ N₂).symm) (finCongr (prod_fin_append N₁ N₂).symm) =
      mvVandermondeRect N₁ (splitPointsLeft z) ⋆ mvVandermondeRect N₂ (splitPointsRight z) := by
  ext p c
  simp only [Matrix.submatrix_apply, finCongr_apply, mvVandermonde_apply, Function.comp_apply,
    Fin.cast_cast, Fin.cast_eq_self, amalgam_apply, mvVandermondeRect_apply,
    colexEquiv_symm_cast_append, mvMonomial_append]
  rfl

/-- The determinant of `mvVandermonde (Fin.append N₁ N₂)` equals the determinant of the amalgam
of the left and right rectangular Vandermonde matrices. -/
theorem det_mvVandermonde_eq_det_amalgam {k l : ℕ} {R : Type*} [CommRing R]
    (N₁ : Fin k → ℕ) (N₂ : Fin l → ℕ)
    (z : Fin ((∏ i, N₁ i) * (∏ j, N₂ j)) → Fin (k + l) → R) :
    (mvVandermonde (Fin.append N₁ N₂) (z ∘ finCongr (prod_fin_append N₁ N₂))).det =
      (mvVandermondeRect N₁ (splitPointsLeft z) ⋆ mvVandermondeRect N₂ (splitPointsRight z)).det :=
  by
  rw [← mvVandermonde_eq_amalgam, Matrix.det_submatrix_equiv_self]

/-! ### 4. First and Second Multivariable Vandermonde Formulas -/

/-- The `m` left-projected points selected top-to-bottom by column `j` of a rectangular tableau
`t` of shape `m × n`. -/
def tableauColPoints {k l m n : ℕ} {R : Type*}
    (z : Fin (m * n) → Fin (k + l) → R)
    (t : YoungTableau (YoungDiagram.rectangle m n)) (j : Fin n) :
    Fin m → Fin k → R :=
  fun i ↦ splitPointsLeft z (Fin.cast (YoungDiagram.card_rectangle m n) (t ⟨(i.1, j.1),
    (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩)⟩))

/-- Definitional unfolding of `tableauColPoints`. -/
theorem tableauColPoints_def {k l m n : ℕ} {R : Type*}
    (z : Fin (m * n) → Fin (k + l) → R)
    (t : YoungTableau (YoungDiagram.rectangle m n)) (j : Fin n) :
    tableauColPoints z t j = fun i ↦ splitPointsLeft z (Fin.cast (YoungDiagram.card_rectangle m n)
      (t ⟨(i.1, j.1), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩)⟩)) := by rfl

/-- Pointwise evaluation of `tableauColPoints`. -/
@[simp, grind =]
theorem tableauColPoints_apply {k l m n : ℕ} {R : Type*}
    (z : Fin (m * n) → Fin (k + l) → R)
    (t : YoungTableau (YoungDiagram.rectangle m n)) (j : Fin n) (i : Fin m) :
    tableauColPoints z t j i = splitPointsLeft z (Fin.cast (YoungDiagram.card_rectangle m n)
      (t ⟨(i.1, j.1), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩)⟩)) := by rfl

/-- The `n` right-projected points selected left-to-right by row `i` of a rectangular tableau `t`
of shape `m × n`. -/
def tableauRowPoints {k l m n : ℕ} {R : Type*}
    (z : Fin (m * n) → Fin (k + l) → R)
    (t : YoungTableau (YoungDiagram.rectangle m n)) (i : Fin m) :
    Fin n → Fin l → R :=
  fun j ↦ splitPointsRight z (Fin.cast (YoungDiagram.card_rectangle m n) (t ⟨(i.1, j.1),
    (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩)⟩))

/-- Definitional unfolding of `tableauRowPoints`. -/
theorem tableauRowPoints_def {k l m n : ℕ} {R : Type*}
    (z : Fin (m * n) → Fin (k + l) → R)
    (t : YoungTableau (YoungDiagram.rectangle m n)) (i : Fin m) :
    tableauRowPoints z t i = fun j ↦ splitPointsRight z (Fin.cast (YoungDiagram.card_rectangle m n)
      (t ⟨(i.1, j.1), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩)⟩)) := by rfl

/-- Pointwise evaluation of `tableauRowPoints`. -/
@[simp, grind =]
theorem tableauRowPoints_apply {k l m n : ℕ} {R : Type*}
    (z : Fin (m * n) → Fin (k + l) → R)
    (t : YoungTableau (YoungDiagram.rectangle m n)) (i : Fin m) (j : Fin n) :
    tableauRowPoints z t i j = splitPointsRight z (Fin.cast (YoungDiagram.card_rectangle m n)
      (t ⟨(i.1, j.1), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩)⟩)) := by rfl

private lemma rectColSubmatrix_mvVandermondeRect {k l : ℕ} {R : Type*} [CommSemiring R]
    (N₁ : Fin k → ℕ) (N₂ : Fin l → ℕ)
    (z : Fin ((∏ i, N₁ i) * (∏ j, N₂ j)) → Fin (k + l) → R)
    (t : YoungTableau (YoungDiagram.rectangle (∏ i, N₁ i) (∏ j, N₂ j)))
    (j : Fin (∏ j, N₂ j)) :
    rectColSubmatrix (mvVandermondeRect N₁ (splitPointsLeft z)) t j =
      mvVandermonde N₁ (tableauColPoints z t j) := by
  ext i c; rfl

private lemma rectConjColSubmatrix_mvVandermondeRect_transpose {k l : ℕ} {R : Type*}
    [CommSemiring R] (N₁ : Fin k → ℕ) (N₂ : Fin l → ℕ)
    (z : Fin ((∏ i, N₁ i) * (∏ j, N₂ j)) → Fin (k + l) → R)
    (β : StandardYoungTableau (YoungDiagram.rectangle (∏ i, N₁ i) (∏ j, N₂ j)))
    (i : Fin (∏ i, N₁ i)) :
    rectConjColSubmatrix (mvVandermondeRect N₂ (splitPointsRight z)) β.transpose.toTableau i =
      mvVandermonde N₂ (tableauRowPoints z β.toTableau i) := by
  ext j c
  simp only [rectConjColSubmatrix_apply, mvVandermondeRect_apply, mvVandermonde_apply,
    tableauRowPoints_apply]
  refine congrArg (mvMonomial N₂ _) (congrArg (splitPointsRight z) (Fin.ext ?_))
  simp [StandardYoungTableau.toTableau_apply]

private lemma rectConjColSubmatrix_mvVandermondeRect_relabel_transpose {k l : ℕ} {R : Type*}
    [CommSemiring R] (N₁ : Fin k → ℕ) (N₂ : Fin l → ℕ)
    (z : Fin ((∏ i, N₁ i) * (∏ j, N₂ j)) → Fin (k + l) → R)
    (α : StandardYoungTableau (YoungDiagram.rectangle (∏ i, N₁ i) (∏ j, N₂ j)))
    (σ : Equiv.Perm (Fin (YoungDiagram.rectangle (∏ i, N₁ i) (∏ j, N₂ j)).card))
    (i : Fin (∏ i, N₁ i)) :
    rectConjColSubmatrix (mvVandermondeRect N₂ (splitPointsRight z))
        (YoungTableau.relabel
          ((finCongr (YoungDiagram.card_transpose _).symm).permCongr σ) α.transpose.toTableau) i =
      mvVandermonde N₂ (tableauRowPoints z (YoungTableau.relabel σ α.toTableau) i) := by
  ext j c
  simp only [rectConjColSubmatrix_apply, mvVandermondeRect_apply, mvVandermonde_apply,
    tableauRowPoints_apply, YoungTableau.relabel_apply, Equiv.permCongr_apply, finCongr_apply]
  refine congrArg (mvMonomial N₂ _) (congrArg (splitPointsRight z) (Fin.ext ?_))
  simp only [Fin.val_cast]
  refine congrArg (fun x ↦ (σ x).val) (Fin.ext ?_)
  simp [StandardYoungTableau.toTableau_apply]

/-- First multivariable Vandermonde determinant formula: expansion of `det V_{(N₁, …, Nᵣ)}` in
terms of lower-dimensional Vandermonde determinants indexed by pairs of standard rectangular
Young tableaux weighted by `fayersPhi`. -/
theorem first_mvVandermonde_formula {k l : ℕ} {R : Type*} [CommRing R]
    (N₁ : Fin k → ℕ) (N₂ : Fin l → ℕ)
    (z : Fin ((∏ i, N₁ i) * (∏ j, N₂ j)) → Fin (k + l) → R) :
    (mvVandermonde (Fin.append N₁ N₂) (z ∘ finCongr (prod_fin_append N₁ N₂))).det =
      ∑ α : StandardYoungTableau (YoungDiagram.rectangle (∏ i, N₁ i) (∏ j, N₂ j)),
        ∑ β : StandardYoungTableau (YoungDiagram.rectangle (∏ i, N₁ i) (∏ j, N₂ j)),
          (fayersPhi (YoungDiagram.rectangle (∏ i, N₁ i) (∏ j, N₂ j)) α β.transpose : R) *
            (∏ j : Fin (∏ j, N₂ j), (mvVandermonde N₁ (tableauColPoints z α.toTableau j)).det) *
            (∏ i : Fin (∏ i, N₁ i),
              (mvVandermonde N₂ (tableauRowPoints z β.toTableau i)).det) := by
  rw [det_mvVandermonde_eq_det_amalgam, det_amalgam_eq_sum_fayersPhi]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  refine (Fintype.sum_equiv
    (StandardYoungTableau.transposeEquiv (YoungDiagram.rectangle (∏ i, N₁ i) (∏ j, N₂ j)))
    _ _ fun β ↦ ?_).symm
  simp only [StandardYoungTableau.transposeEquiv_apply, rectColMinor_def, rectConjColMinor_def,
    rectColSubmatrix_mvVandermondeRect, rectConjColSubmatrix_mvVandermondeRect_transpose]

/-- Second multivariable Vandermonde determinant formula (integral form): symmetric expansion of
`H_{m,n} · det V_{(N₁, …, Nᵣ)}` over any commutative ring `R`. -/
theorem second_mvVandermonde_formula {k l : ℕ} {R : Type*} [CommRing R]
    (N₁ : Fin k → ℕ) (N₂ : Fin l → ℕ)
    (z : Fin ((∏ i, N₁ i) * (∏ j, N₂ j)) → Fin (k + l) → R) :
    (brownHookProd (∏ i, N₁ i) (∏ j, N₂ j) : R) *
        (mvVandermonde (Fin.append N₁ N₂) (z ∘ finCongr (prod_fin_append N₁ N₂))).det =
      ∑ σ : Equiv.Perm (Fin (YoungDiagram.rectangle (∏ i, N₁ i) (∏ j, N₂ j)).card),
        (Equiv.Perm.sign σ : R) *
          (∏ j : Fin (∏ j, N₂ j),
            (mvVandermonde N₁ (tableauColPoints z (YoungTableau.relabel σ
              (StandardYoungTableau.colSuperstandard
                (YoungDiagram.rectangle (∏ i, N₁ i) (∏ j, N₂ j))).toTableau) j)).det) *
          (∏ i : Fin (∏ i, N₁ i),
            (mvVandermonde N₂ (tableauRowPoints z (YoungTableau.relabel σ
              (StandardYoungTableau.colSuperstandard
                (YoungDiagram.rectangle (∏ i, N₁ i) (∏ j, N₂ j))).toTableau) i)).det) := by
  rw [det_mvVandermonde_eq_det_amalgam, brownHookProd_mul_det_amalgam]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [rectColMinor_def, rectConjColMinor_def, rectColSubmatrix_mvVandermondeRect,
    rectConjColSubmatrix_mvVandermondeRect_relabel_transpose]

/-- Second multivariable Vandermonde determinant formula (division form) over any field of
characteristic zero. -/
theorem second_mvVandermonde_formula_div {k l : ℕ} {K : Type*} [Field K] [CharZero K]
    (N₁ : Fin k → ℕ) (N₂ : Fin l → ℕ)
    (z : Fin ((∏ i, N₁ i) * (∏ j, N₂ j)) → Fin (k + l) → K) :
    (mvVandermonde (Fin.append N₁ N₂) (z ∘ finCongr (prod_fin_append N₁ N₂))).det =
      (brownHookProd (∏ i, N₁ i) (∏ j, N₂ j) : K)⁻¹ *
        ∑ σ : Equiv.Perm (Fin (YoungDiagram.rectangle (∏ i, N₁ i) (∏ j, N₂ j)).card),
          (Equiv.Perm.sign σ : K) *
            (∏ j : Fin (∏ j, N₂ j),
              (mvVandermonde N₁ (tableauColPoints z (YoungTableau.relabel σ
                (StandardYoungTableau.colSuperstandard
                  (YoungDiagram.rectangle (∏ i, N₁ i) (∏ j, N₂ j))).toTableau) j)).det) *
            (∏ i : Fin (∏ i, N₁ i),
              (mvVandermonde N₂ (tableauRowPoints z (YoungTableau.relabel σ
                (StandardYoungTableau.colSuperstandard
                  (YoungDiagram.rectangle (∏ i, N₁ i) (∏ j, N₂ j))).toTableau) i)).det) := by
  have hH : (brownHookProd (∏ i, N₁ i) (∏ j, N₂ j) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (brownHookProd_pos _ _).ne'
  rw [← second_mvVandermonde_formula, inv_mul_cancel_left₀ hH]

/-! ### 5. Separated-Factor Expansion -/

private lemma det_mvVandermonde_congr {r : ℕ} {R : Type*} [CommRing R] {N N' : Fin r → ℕ}
    (hN : N = N') (z : Fin (∏ i, N i) → Fin r → R) :
    (mvVandermonde N' (z ∘ finCongr (congrArg (fun f ↦ ∏ i, f i) hN.symm))).det =
      (mvVandermonde N z).det := by
  subst hN; rfl

private def rectCellFin {m n : ℕ}
    (t : YoungTableau (YoungDiagram.rectangle m n)) (i : Fin m) (j : Fin n) : Fin (m * n) :=
  Fin.cast (YoungDiagram.card_rectangle m n)
    (t ⟨(i.1, j.1), (YoungDiagram.mem_cells _).mpr
      (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩)⟩)

private lemma prod_erase_last {r : ℕ} (N : Fin (r + 1) → ℕ) :
    (∏ j ∈ Finset.univ.erase (Fin.last r), N j) = ∏ i : Fin r, N i.castSucc := by
  have h : Finset.univ.erase (Fin.last r) =
      Finset.univ.image (Fin.castSucc : Fin r → Fin (r + 1)) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    refine Fin.lastCases ?_ (fun i ↦ ?_) x
    · simp [Fin.castSucc_ne_last]
    · exact ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ Fin.castSucc_ne_last i⟩
  rw [h, Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective r h)]

private lemma prod_erase_castSucc {r : ℕ} (N : Fin (r + 1) → ℕ) (i : Fin r) :
    (∏ j ∈ Finset.univ.erase i.castSucc, N j) =
      N (Fin.last r) * ∏ j ∈ Finset.univ.erase i, N j.castSucc := by
  rw [← Finset.mul_prod_erase _ _
    (Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last i).symm, Finset.mem_univ _⟩)]
  congr 1
  have h : (Finset.univ.erase i.castSucc).erase (Fin.last r) =
      (Finset.univ.erase i).image (Fin.castSucc : Fin r → Fin (r + 1)) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
    refine Fin.lastCases ?_ (fun j ↦ ?_) x
    · simp [Fin.castSucc_ne_last]
    · constructor
      · rintro ⟨_, hne⟩
        exact ⟨j, fun hji ↦ hne (congrArg Fin.castSucc hji), rfl⟩
      · rintro ⟨k, hki, hk⟩
        have hkj : k = j := Fin.castSucc_injective r hk
        subst hkj
        exact ⟨Fin.castSucc_ne_last k, fun h ↦ hki (Fin.castSucc_injective r h)⟩
  rw [h, Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective r h)]

/-- Repeated application of the first multivariable Vandermonde formula and the one-variable
Vandermonde determinant expresses `det V_{(N₁, …, Nᵣ)}` as an integer linear combination of
completely factorizing products in which the `r` coordinate variables are separated. -/
theorem det_mvVandermonde_eq_sum_separated_factors.{u} {r : ℕ} (N : Fin r → ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℤ)
      (idx : ι → (i : Fin r) → Fin (∏ j ∈ Finset.univ.erase i, N j) →
        Fin (N i) → Fin (∏ j, N j)),
      ∀ {R : Type u} [CommRing R] (z : Fin (∏ j, N j) → Fin r → R),
        (mvVandermonde N z).det =
          ∑ t : ι, (c t : R) *
            ∏ i : Fin r, ∏ b : Fin (∏ j ∈ Finset.univ.erase i, N j),
              ∏ p : Fin (N i), ∏ q ∈ Finset.Ioi p,
                (z (idx t i b q) i - z (idx t i b p) i) := by
  induction r with
  | zero =>
    refine ⟨PUnit, inferInstance, fun _ ↦ 1, fun _ i ↦ i.elim0, fun {R} _ z ↦ ?_⟩
    have h0 : ∏ j : Fin 0, N j = 1 := Fin.prod_univ_zero N
    rw [← Matrix.det_submatrix_equiv_self (finCongr h0.symm), Matrix.det_fin_one]
    simp [mvMonomial_def]
  | succ r ih =>
    let N₁ : Fin r → ℕ := fun i ↦ N i.castSucc
    let N₂ : Fin 1 → ℕ := fun _ ↦ N (Fin.last r)
    let m : ℕ := ∏ i : Fin r, N₁ i
    let n : ℕ := ∏ j : Fin 1, N₂ j
    have hN : Fin.append N₁ N₂ = N := by
      funext i
      refine Fin.addCases (m := r) (n := 1) (fun j ↦ ?_) (fun j ↦ ?_) i
      · rw [Fin.append_left]; exact congrArg N (Fin.ext (by simp))
      · rw [Fin.append_right]; exact congrArg N (Fin.ext (by simp))
    have hprod : (∏ j : Fin (r + 1), N j) = m * n := by
      rw [← hN, prod_fin_append]
    have hn : n = N (Fin.last r) := Fin.prod_univ_one N₂
    let eAll : Fin (m * n) ≃ Fin (∏ j : Fin (r + 1), N j) := finCongr hprod.symm
    let eLastDom : Fin (N (Fin.last r)) ≃ Fin n := finCongr hn.symm
    let eEraseLast : Fin m ≃ Fin (∏ j ∈ Finset.univ.erase (Fin.last r), N j) :=
      finCongr (prod_erase_last N).symm
    let eEraseCast : (i : Fin r) →
        Fin n × Fin (∏ j ∈ Finset.univ.erase i, N₁ j) ≃
          Fin (∏ j ∈ Finset.univ.erase i.castSucc, N j) := fun i ↦
      (amalgamEquiv n (∏ j ∈ Finset.univ.erase i, N₁ j)).trans <|
        finCongr (by rw [prod_erase_castSucc, hn])
    obtain ⟨ι₁, inst₁, c₁, idx₁, hih⟩ := ih N₁
    let S := StandardYoungTableau (YoungDiagram.rectangle m n)
    let ι : Type := S × S × (Fin n → ι₁)
    let c : ι → ℤ := fun t ↦
      fayersPhi (YoungDiagram.rectangle m n) t.1 t.2.1.transpose * ∏ b : Fin n, c₁ (t.2.2 b)
    let idx : ι → (i : Fin (r + 1)) → Fin (∏ j ∈ Finset.univ.erase i, N j) →
        Fin (N i) → Fin (∏ j, N j) := fun t ↦
      Fin.lastCases
        (motive := fun i ↦ Fin (∏ j ∈ Finset.univ.erase i, N j) → Fin (N i) → Fin (∏ j, N j))
        (fun b p ↦ eAll (rectCellFin t.2.1.toTableau (eEraseLast.symm b) (eLastDom p)))
        (fun i b p ↦
          let bd := (eEraseCast i).symm b
          eAll (rectCellFin t.1.toTableau (idx₁ (t.2.2 bd.1) i bd.2 p) bd.1))
    refine ⟨ι, inferInstance, c, idx, fun {R} _ z ↦ ?_⟩
    let z_mn : Fin (m * n) → Fin (r + 1) → R := fun p ↦ z (eAll p)
    have hcast : (mvVandermonde N z).det =
        (mvVandermonde (Fin.append N₁ N₂) (z_mn ∘ finCongr (prod_fin_append N₁ N₂))).det := by
      rw [← det_mvVandermonde_congr hN.symm z]
      congr 1
    rw [hcast, first_mvVandermonde_formula N₁ N₂ z_mn]
    have hcol (α : S) :
        (∏ b : Fin n, (mvVandermonde N₁ (tableauColPoints z_mn α.toTableau b)).det) =
          ∑ f : Fin n → ι₁, (∏ b : Fin n, (c₁ (f b) : R)) *
            ∏ i : Fin r, ∏ b : Fin (∏ j ∈ Finset.univ.erase i.castSucc, N j),
              ∏ p : Fin (N i.castSucc), ∏ q ∈ Finset.Ioi p,
                (z (eAll (rectCellFin α.toTableau
                    (idx₁ (f ((eEraseCast i).symm b).1) i ((eEraseCast i).symm b).2 q)
                    ((eEraseCast i).symm b).1)) i.castSucc -
                 z (eAll (rectCellFin α.toTableau
                    (idx₁ (f ((eEraseCast i).symm b).1) i ((eEraseCast i).symm b).2 p)
                    ((eEraseCast i).symm b).1)) i.castSucc) := by
      conv_lhs =>
        arg 2; ext b
        rw [hih (tableauColPoints z_mn α.toTableau b)]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Fintype.prod_prod_type']
      refine Fintype.prod_equiv (eEraseCast i) _ _ fun bd ↦ ?_
      simp only [Equiv.symm_apply_apply]
      refine Finset.prod_congr rfl fun p _ ↦ Finset.prod_congr rfl fun q _ ↦ ?_
      have hci : Fin.castAdd 1 i = i.castSucc := Fin.ext (by simp)
      simp only [tableauColPoints_apply, splitPointsLeft_apply, z_mn, hci]
      rfl
    have hrow (β : S) :
        (∏ a : Fin m, (mvVandermonde N₂ (tableauRowPoints z_mn β.toTableau a)).det) =
          ∏ b : Fin (∏ j ∈ Finset.univ.erase (Fin.last r), N j),
            ∏ p : Fin (N (Fin.last r)), ∏ q ∈ Finset.Ioi p,
              (z (eAll (rectCellFin β.toTableau (eEraseLast.symm b) (eLastDom q))) (Fin.last r) -
               z (eAll (rectCellFin β.toTableau (eEraseLast.symm b) (eLastDom p)))
                 (Fin.last r)) := by
      refine Fintype.prod_equiv eEraseLast _ _ fun a ↦ ?_
      rw [det_mvVandermonde_one, Equiv.symm_apply_apply]
      refine (Fintype.prod_equiv eLastDom _ _ fun p ↦ ?_).symm
      refine Finset.prod_bij (fun q _ ↦ eLastDom q) (fun q hq ↦ ?_)
        (fun _ _ _ _ h ↦ eLastDom.injective h)
        (fun y hy ↦ ⟨eLastDom.symm y, ?_, by simp⟩) (fun q _ ↦ ?_)
      · simp only [Finset.mem_Ioi, eLastDom, Fin.lt_def, finCongr_apply, Fin.val_cast] at hq ⊢
        exact hq
      · simp only [Finset.mem_Ioi, eLastDom, Fin.lt_def, finCongr_apply, Fin.val_cast] at hy ⊢
        exact hy
      · have hlast : Fin.natAdd r (0 : Fin 1) = Fin.last r := Fin.ext (by simp)
        simp only [tableauRowPoints_apply, splitPointsRight_apply, z_mn, hlast]
        rfl
    symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hcol α, hrow β, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Fin.prod_univ_castSucc]
    simp only [c, idx, Fin.lastCases_castSucc, Fin.lastCases_last, Int.cast_mul, Int.cast_prod]
    ring

/-! ### 6. Total Degree Formula and Product Point Configurations -/

/-- Total polynomial degree `D_{(N₁, …, Nᵣ)} = ∑_{α} ∑_i α_i` of `det V_{(N₁, …, Nᵣ)}`. -/
def mvVandermondeDegree {r : ℕ} (N : Fin r → ℕ) : ℕ :=
  ∑ α : ∀ i : Fin r, Fin (N i), ∑ i : Fin r, (α i).val

/-- Definitional unfolding of `mvVandermondeDegree`. -/
theorem mvVandermondeDegree_def {r : ℕ} (N : Fin r → ℕ) :
    mvVandermondeDegree N = ∑ α : ∀ i : Fin r, Fin (N i), ∑ i : Fin r, (α i).val := by rfl

private lemma two_mul_sum_fin_val (n : ℕ) : 2 * (∑ a : Fin n, a.val) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.mul_add, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

/-- Closed formula `2 * D_{(N₁, …, Nᵣ)} = (∏ i, N i) * ∑ i, (N i - 1)`. -/
theorem two_mul_mvVandermondeDegree {r : ℕ} (N : Fin r → ℕ) :
    2 * mvVandermondeDegree N = (∏ i : Fin r, N i) * ∑ i : Fin r, (N i - 1) := by
  rw [mvVandermondeDegree_def, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum : (∑ α : ∀ j : Fin r, Fin (N j), (α i).val) =
      (∏ j ∈ Finset.univ.erase i, N j) * ∑ a : Fin (N i), a.val := by
    rw [Fintype.sum_equiv (Equiv.piSplitAt i (fun j ↦ Fin (N j)))
      (fun α ↦ (α i).val) (fun p ↦ p.1.val) (fun _ ↦ rfl), Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_pi, Fintype.card_fin]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.prod_subtype (Finset.univ.erase i) (p := fun j ↦ j ≠ i)
      (fun _ ↦ by simp)]
  rw [hsum, ← mul_assoc, mul_comm 2, mul_assoc, two_mul_sum_fin_val, ← mul_assoc,
    mul_comm (∏ j ∈ Finset.univ.erase i, N j), Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

/-- Alternative form `2 * D_N = (∏ N) * ((∑ N) - r)` when `∀ i, 1 ≤ N i`. -/
theorem two_mul_mvVandermondeDegree_sub {r : ℕ} (N : Fin r → ℕ) (hN : ∀ i, 1 ≤ N i) :
    2 * mvVandermondeDegree N = (∏ i : Fin r, N i) * ((∑ i : Fin r, N i) - r) := by
  rw [two_mul_mvVandermondeDegree]
  congr 1
  have h : (∑ i : Fin r, (N i - 1)) + r = ∑ i : Fin r, N i := by
    calc (∑ i : Fin r, (N i - 1)) + r
        = ∑ i : Fin r, (N i - 1) + ∑ _i : Fin r, 1 := by simp
      _ = ∑ i : Fin r, (N i - 1 + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin r, N i := Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hN i)
  omega

/-- Equal-degree formula `2 * D_{(d, …, d)} = r * d^r * (d - 1)`. -/
theorem two_mul_mvVandermondeDegree_const (r d : ℕ) :
    2 * mvVandermondeDegree (fun _ : Fin r ↦ d) = r * d ^ r * (d - 1) := by
  rw [two_mul_mvVandermondeDegree]
  simp; ring

/-- Additivity of `mvVandermondeDegree` under splitting variables into `k + l` blocks. -/
theorem mvVandermondeDegree_append {k l : ℕ} (N₁ : Fin k → ℕ) (N₂ : Fin l → ℕ) :
    mvVandermondeDegree (Fin.append N₁ N₂) =
      (∏ j : Fin l, N₂ j) * mvVandermondeDegree N₁ +
        (∏ i : Fin k, N₁ i) * mvVandermondeDegree N₂ := by
  apply Nat.mul_left_cancel (show 0 < 2 by decide)
  rw [two_mul_mvVandermondeDegree, prod_fin_append, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  have h1 := two_mul_mvVandermondeDegree N₁
  have h2 := two_mul_mvVandermondeDegree N₂
  calc (∏ i, N₁ i) * (∏ j, N₂ j) * (∑ i, (N₁ i - 1) + ∑ j, (N₂ j - 1))
      = (∏ j, N₂ j) * ((∏ i, N₁ i) * ∑ i, (N₁ i - 1)) +
          (∏ i, N₁ i) * ((∏ j, N₂ j) * ∑ j, (N₂ j - 1)) := by ring
    _ = (∏ j, N₂ j) * (2 * mvVandermondeDegree N₁) +
          (∏ i, N₁ i) * (2 * mvVandermondeDegree N₂) := by rw [h1, h2]
    _ = 2 * ((∏ j, N₂ j) * mvVandermondeDegree N₁ +
          (∏ i, N₁ i) * mvVandermondeDegree N₂) := by ring

/-- Cartesian product point configuration `z_p = (z₁_i, z₂_j)` indexed by `amalgamEquiv m n`. -/
def productPoints {k l m n : ℕ} {R : Type*}
    (z₁ : Fin m → Fin k → R) (z₂ : Fin n → Fin l → R) :
    Fin (m * n) → Fin (k + l) → R :=
  fun p ↦ Fin.append (z₁ ((amalgamEquiv m n).symm p).1) (z₂ ((amalgamEquiv m n).symm p).2)

/-- Definitional unfolding of `productPoints`. -/
theorem productPoints_def {k l m n : ℕ} {R : Type*}
    (z₁ : Fin m → Fin k → R) (z₂ : Fin n → Fin l → R) :
    productPoints z₁ z₂ = fun p ↦
      Fin.append (z₁ ((amalgamEquiv m n).symm p).1) (z₂ ((amalgamEquiv m n).symm p).2) := by rfl

/-- Left projection of `productPoints z₁ z₂`. -/
@[simp, grind =]
theorem splitPointsLeft_productPoints {k l m n : ℕ} {R : Type*}
    (z₁ : Fin m → Fin k → R) (z₂ : Fin n → Fin l → R) (p : Fin (m * n)) :
    splitPointsLeft (productPoints z₁ z₂) p = z₁ ((amalgamEquiv m n).symm p).1 := by
  funext i; simp [productPoints_def, splitPointsLeft_apply]

/-- Right projection of `productPoints z₁ z₂`. -/
@[simp, grind =]
theorem splitPointsRight_productPoints {k l m n : ℕ} {R : Type*}
    (z₁ : Fin m → Fin k → R) (z₂ : Fin n → Fin l → R) (p : Fin (m * n)) :
    splitPointsRight (productPoints z₁ z₂) p = z₂ ((amalgamEquiv m n).symm p).2 := by
  funext j; simp [productPoints_def, splitPointsRight_apply]

/-- Kronecker product identity for product point configurations:
`det V_{(N₁, N₂)}(z₁ × z₂) = (det V_{N₁}(z₁))^{∏ N₂} · (det V_{N₂}(z₂))^{∏ N₁}`. -/
theorem det_mvVandermonde_product_config {k l : ℕ} {R : Type*} [CommRing R]
    (N₁ : Fin k → ℕ) (N₂ : Fin l → ℕ)
    (z₁ : Fin (∏ i, N₁ i) → Fin k → R) (z₂ : Fin (∏ j, N₂ j) → Fin l → R) :
    (mvVandermonde (Fin.append N₁ N₂)
      (productPoints z₁ z₂ ∘ finCongr (prod_fin_append N₁ N₂))).det =
      (mvVandermonde N₁ z₁).det ^ (∏ j, N₂ j) * (mvVandermonde N₂ z₂).det ^ (∏ i, N₁ i) := by
  rw [det_mvVandermonde_eq_det_amalgam]
  have hL : mvVandermondeRect N₁ (splitPointsLeft (productPoints z₁ z₂)) =
      kroneckerLeftMatrix (∏ j, N₂ j) (mvVandermonde N₁ z₁) := by
    ext p c; simp
  have hR : mvVandermondeRect N₂ (splitPointsRight (productPoints z₁ z₂)) =
      kroneckerRightMatrix (∏ i, N₁ i) (mvVandermonde N₂ z₂) := by
    ext p c; simp
  rw [hL, hR, det_amalgam_kronecker]

private lemma det_mvVandermonde_one_nat_ne_zero (N : Fin 1 → ℕ) :
    (mvVandermonde N (fun (i : Fin (∏ k : Fin 1, N k)) _ ↦ (i.val : ℚ))).det ≠ 0 := by
  rw [det_mvVandermonde_one]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  exact sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr (Fin.lt_def.mp (Finset.mem_Ioi.mp hj))))

/-- Explicit witness at `N = ![3, 2]` showing that the literal graded-lexicographic Vandermonde
matrix differs from the amalgamated product and has opposite (nonzero) determinant. -/
theorem degLex_ne_colex_three_two :
    ∃ z : Fin (∏ i : Fin 2, (![3, 2] : Fin 2 → ℕ) i) → Fin 2 → ℚ,
      (mvVandermonde ![3, 2] z).det ≠ 0 ∧
      (mvVandermondeDegLex ![3, 2] z).det = -(mvVandermonde ![3, 2] z).det ∧
      (mvVandermondeDegLex ![3, 2] z).det ≠ (mvVandermonde ![3, 2] z).det := by
  let z₁ : Fin (∏ i : Fin 1, (![3] : Fin 1 → ℕ) i) → Fin 1 → ℚ := fun i _ ↦ (i.val : ℚ)
  let z₂ : Fin (∏ j : Fin 1, (![2] : Fin 1 → ℕ) j) → Fin 1 → ℚ := fun j _ ↦ (j.val : ℚ)
  have hN : Fin.append (![3] : Fin 1 → ℕ) (![2] : Fin 1 → ℕ) = ![3, 2] := by
    ext i; fin_cases i <;> rfl
  let z₀ := productPoints z₁ z₂ ∘ finCongr (prod_fin_append (![3] : Fin 1 → ℕ) (![2] : Fin 1 → ℕ))
  let z := z₀ ∘ finCongr (congrArg (fun f ↦ ∏ i, f i) hN.symm)
  have hdet_ne : (mvVandermonde ![3, 2] z).det ≠ 0 := by
    rw [det_mvVandermonde_congr hN z₀, det_mvVandermonde_product_config]
    exact mul_ne_zero (pow_ne_zero _ (det_mvVandermonde_one_nat_ne_zero ![3]))
      (pow_ne_zero _ (det_mvVandermonde_one_nat_ne_zero ![2]))
  refine ⟨z, hdet_ne, det_mvVandermondeDegLex_three_two z, fun h ↦ ?_⟩
  rw [det_mvVandermondeDegLex_three_two] at h
  exact hdet_ne (by linarith)

end Papers.arxiv_2604_20390
