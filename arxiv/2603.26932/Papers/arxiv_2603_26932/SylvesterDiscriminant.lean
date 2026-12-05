module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, Alexander Van Werde, "On the
   satisfaction frequency of spectral characterization conditions", arXiv:2603.26932v1,
   https://arxiv.org/abs/2603.26932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2603_26932.ProfiniteCompletion

import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Diagonal
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Sylvester Map, Polynomial Discriminant, and Cokernel Identities (`arXiv:2603.26932v1`)

This module formalizes the Sylvester `ℤ`-linear map, resultant, polynomial and matrix
discriminants, prime and exact odd-prime divisibility characterizations, and integer cokernel
cardinality identities from Section 1.1.2, Section 3.2.1, Section 3.2.2, and Section 4.4 of
Nikita Lvov and Alexander Van Werde, *On the satisfaction frequency of spectral characterization
conditions* (`arXiv:2603.26932v1`), under standard Lean axioms.

## Main declarations

- `sylvesterLinearMap`, `polyResultant`, `polyDiscriminant`, `matrixDiscriminant`,
  `polyDiscriminant_root_formula`: the Sylvester `ℤ`-linear map, resultant, polynomial
  discriminant, root-difference product formula over `ℂ`, and matrix discriminant.
- `not_dvd_polyDiscriminant_iff_squarefree_mod`: prime non-divisibility of `polyDiscriminant`
  characterized by square-freeness modulo `p`.
- `ExactPrimeDvd`, `sq_prime_dvd_det_of_two_ker_mod`, `four_dvd_polyDiscriminant_of_two_dvd`,
  `exactPrimeDvd_polyDiscriminant_iff`, `dvd_sq_eval_iff_of_sq_dvd_mod`: exact odd-prime
  divisibility of `polyDiscriminant`, mod-`p` invariance of `p ^ 2`-divisibility of evaluations,
  and divisibility by `4` whenever `2` divides `polyDiscriminant`.
- `natAbs_det_eq_card_matrixCoker`, `natAbs_polyDiscriminant_eq_card_coker_sylvester`,
  `matrixDiscriminant_eq_det_aeval_charpoly_derivative`,
  `natAbs_matrixDiscriminant_eq_card_matrixCoker_derivative`: integer matrix determinant-cokernel
  cardinality formula and alternative cokernel descriptions of `polyDiscriminant` and
  `matrixDiscriminant`.

## Source correspondence

- Root product formula (`\label{eq: DiscriminantRootFormula}`, `main.tex` lines 184–186):
  `polyDiscriminant_root_formula`, `matrixDiscriminant`.
- Sylvester map, resultant, and Definition 3.3 (`\label{eq: Def_Sylvester}`,
  `\label{eq:MoistCity}`, `\label{def: Discriminant}`, `main.tex` lines 549–571):
  `sylvesterLinearMap`, `polyResultant`, `polyDiscriminant`,
  `polyDiscriminant_eq_polyResultant`.
- Proposition 3.4 (`\label{prop: DiscriminantDivisibleP}`, `main.tex` lines 584–593):
  `not_dvd_polyDiscriminant_iff_squarefree_mod`.
- Proposition 3.5 & Remark 3.6 (`\label{prop: OddSquaredDividesDiscriminant}`, `main.tex`
  lines 596–607): `ExactPrimeDvd`, `exactPrimeDvd_polyDiscriminant_iff`,
  `dvd_sq_eval_iff_of_sq_dvd_mod`.
- Integer determinant-cokernel cardinality (`main.tex` line 680) and Remark 3.11
  (`\label{rem: CokernelDisc}`, `main.tex` lines 753–759): `natAbs_det_eq_card_matrixCoker`,
  `natAbs_polyDiscriminant_eq_card_coker_sylvester`,
  `matrixDiscriminant_eq_det_aeval_charpoly_derivative`,
  `natAbs_matrixDiscriminant_eq_card_matrixCoker_derivative`.
- Remark 4.18 (`main.tex` lines 1361–1365): `four_dvd_polyDiscriminant_of_two_dvd`.
-/

public section

namespace Papers.arxiv_2603_26932

open scoped Matrix
open Polynomial

private lemma ite_true_of {α : Sort*} {P : Prop} [Decidable P] (h : P) {a b : α} :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_false_of {α : Sort*} {P : Prop} [Decidable P] (h : ¬ P) {a b : α} :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp h

/-! ## 1. Sylvester Map, Resultant, and Discriminant -/

/-- The Sylvester `ℤ`-linear map `(f, g) ↦ f * ϕ + g * ψ` from
`degreeLT ℤ ψ.natDegree × degreeLT ℤ ϕ.natDegree` to `degreeLT ℤ (ψ.natDegree + ϕ.natDegree)`. -/
noncomputable def sylvesterLinearMap (ϕ ψ : Polynomial ℤ) :
    (↥(Polynomial.degreeLT ℤ ψ.natDegree) × ↥(Polynomial.degreeLT ℤ ϕ.natDegree)) →ₗ[ℤ]
      ↥(Polynomial.degreeLT ℤ (ψ.natDegree + ϕ.natDegree)) where
  toFun fg := ⟨fg.1.1 * ϕ + fg.2.1 * ψ, by
    rcases fg with ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
    rw [Polynomial.mem_degreeLT] at hf hg ⊢
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · by_cases hϕ0 : ϕ = 0
      · simp [hϕ0]
      · exact (Polynomial.degree_mul_le _ _).trans_lt
          (WithBot.add_lt_add_of_lt_of_le (by simp [hϕ0]) hf Polynomial.degree_le_natDegree)
    · by_cases hψ0 : ψ = 0
      · simp [hψ0]
      · exact (Polynomial.degree_mul_le _ _).trans_lt
          ((WithBot.add_lt_add_of_lt_of_le (by simp [hψ0]) hg
            Polynomial.degree_le_natDegree).trans_eq (by rw [← Nat.cast_add, add_comm]))⟩
  map_add' _ _ := by ext1; dsimp; ring
  map_smul' _ _ := by ext1; simp [Algebra.smul_def]; ring

@[simp]
lemma sylvesterLinearMap_apply_coe (ϕ ψ : Polynomial ℤ)
    (f : Polynomial.degreeLT ℤ ψ.natDegree) (g : Polynomial.degreeLT ℤ ϕ.natDegree) :
    (sylvesterLinearMap ϕ ψ (f, g) : Polynomial ℤ) = f.1 * ϕ + g.1 * ψ := by rfl

lemma sylvesterLinearMap_def (ϕ ψ : Polynomial ℤ)
    (fg : ↥(Polynomial.degreeLT ℤ ψ.natDegree) × ↥(Polynomial.degreeLT ℤ ϕ.natDegree)) :
    (sylvesterLinearMap ϕ ψ fg : Polynomial ℤ) = fg.1.1 * ϕ + fg.2.1 * ψ := by rfl

lemma sylvesterLinearMap_eq_sylvesterMap (ϕ ψ : Polynomial ℤ) :
    sylvesterLinearMap ϕ ψ = Polynomial.sylvesterMap ψ ϕ le_rfl le_rfl := by
  apply LinearMap.ext; intro fg; apply Subtype.ext
  change fg.1.1 * ϕ + fg.2.1 * ψ = ψ * fg.2.1 + ϕ * fg.1.1; ring

/-- The resultant of `ϕ` and `ψ` in `ℤ[X]`, defined as the determinant of `sylvesterLinearMap ϕ ψ`
with respect to the standard monomial bases `1, X, X^2, ...` on domain and codomain. -/
noncomputable def polyResultant (ϕ ψ : Polynomial ℤ) : ℤ :=
  (LinearMap.toMatrix
    (((Polynomial.degreeLT.basis ℤ ψ.natDegree).prod
      (Polynomial.degreeLT.basis ℤ ϕ.natDegree)).reindex finSumFinEquiv)
    (Polynomial.degreeLT.basis ℤ (ψ.natDegree + ϕ.natDegree))
    (sylvesterLinearMap ϕ ψ)).det

lemma polyResultant_def (ϕ ψ : Polynomial ℤ) :
    polyResultant ϕ ψ =
      (LinearMap.toMatrix
        (((Polynomial.degreeLT.basis ℤ ψ.natDegree).prod
          (Polynomial.degreeLT.basis ℤ ϕ.natDegree)).reindex finSumFinEquiv)
        (Polynomial.degreeLT.basis ℤ (ψ.natDegree + ϕ.natDegree))
        (sylvesterLinearMap ϕ ψ)).det := by rfl

/-- `polyResultant ϕ ψ` agrees with `Polynomial.resultant ψ ϕ ψ.natDegree ϕ.natDegree`. -/
@[simp]
theorem polyResultant_eq_resultant_swap (ϕ ψ : Polynomial ℤ) :
    polyResultant ϕ ψ = Polynomial.resultant ψ ϕ ψ.natDegree ϕ.natDegree := by
  rw [polyResultant_def, sylvesterLinearMap_eq_sylvesterMap, Polynomial.toMatrix_sylvesterMap',
    Polynomial.resultant]

/-- `polyResultant ϕ ψ` differs from `Polynomial.resultant ϕ ψ` by `(-1) ^ (deg ϕ * deg ψ)`. -/
theorem polyResultant_eq_sign_mul_resultant (ϕ ψ : Polynomial ℤ) :
    polyResultant ϕ ψ = (-1) ^ (ϕ.natDegree * ψ.natDegree) * Polynomial.resultant ϕ ψ := by
  rw [polyResultant_eq_resultant_swap, Polynomial.resultant_comm, mul_comm ψ.natDegree]

/-- The discriminant `Δ_ϕ` of an integer polynomial `ϕ`, defined as the resultant of `ϕ` and its
formal derivative `ϕ.derivative` at degree bounds `ϕ.natDegree` and `ϕ.natDegree - 1`. -/
noncomputable def polyDiscriminant (ϕ : Polynomial ℤ) : ℤ :=
  Polynomial.resultant ϕ ϕ.derivative ϕ.natDegree (ϕ.natDegree - 1)

lemma polyDiscriminant_def (ϕ : Polynomial ℤ) :
    polyDiscriminant ϕ = Polynomial.resultant ϕ ϕ.derivative ϕ.natDegree (ϕ.natDegree - 1) := by
  rfl

@[simp] lemma polyDiscriminant_one : polyDiscriminant 1 = 1 := by simp [polyDiscriminant]

private lemma natDegree_derivative_of_monic {ϕ : Polynomial ℤ} (hmon : ϕ.Monic)
    (hdeg : 1 ≤ ϕ.natDegree) : ϕ.derivative.natDegree = ϕ.natDegree - 1 := by
  refine le_antisymm (Polynomial.natDegree_derivative_le ϕ) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hdeg, hmon.coeff_natDegree, one_mul]
  exact_mod_cast (by omega : (ϕ.natDegree - 1 + 1 : ℕ) ≠ 0)

/-- For any monic polynomial `ϕ ∈ ℤ[X]` with `1 ≤ ϕ.natDegree`, `polyDiscriminant ϕ` equals the
determinant `polyResultant ϕ ϕ.derivative` of the Sylvester map `sylvesterLinearMap ϕ ϕ.derivative`
in the monomial basis. -/
theorem polyDiscriminant_eq_polyResultant {ϕ : Polynomial ℤ} (hmon : ϕ.Monic)
    (hdeg : 1 ≤ ϕ.natDegree) :
    polyDiscriminant ϕ = polyResultant ϕ ϕ.derivative := by
  rw [polyResultant_eq_sign_mul_resultant, natDegree_derivative_of_monic hmon hdeg,
    (Nat.even_mul_pred_self ϕ.natDegree).neg_one_pow, one_mul, polyDiscriminant_def]

/-- For a monic integer polynomial `ϕ`, `polyDiscriminant ϕ` equals
`(-1) ^ (n * (n - 1) / 2) * ϕ.discr`, where `n = ϕ.natDegree`. -/
theorem polyDiscriminant_eq_sign_mul_discr {ϕ : Polynomial ℤ} (hmon : ϕ.Monic) :
    polyDiscriminant ϕ = (-1) ^ (ϕ.natDegree * (ϕ.natDegree - 1) / 2) * ϕ.discr :=
  hmon.resultant_deriv

lemma dvd_polyDiscriminant_iff_dvd_discr {ϕ : Polynomial ℤ} (hmon : ϕ.Monic) (d : ℤ) :
    d ∣ polyDiscriminant ϕ ↔ d ∣ ϕ.discr := by
  rw [polyDiscriminant_eq_sign_mul_discr hmon]; exact (isUnit_one.neg.pow _).dvd_mul_left

/-- Root-difference product formula for `polyDiscriminant`: if `ϕ ∈ ℤ[X]` is monic and factors over
`ℂ` as `∏ i, (X - C (r i))`, then `(polyDiscriminant ϕ : ℂ) = ∏ i, ∏ j ≠ i, (r i - r j)`. -/
theorem polyDiscriminant_root_formula {ϕ : Polynomial ℤ} (hmon : ϕ.Monic)
    {r : Fin ϕ.natDegree → ℂ}
    (hr : ϕ.map (Int.castRingHom ℂ) = ∏ i : Fin ϕ.natDegree, (X - C (r i))) :
    (polyDiscriminant ϕ : ℂ) =
      ∏ i : Fin ϕ.natDegree, ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
  classical
  let d := ϕ.natDegree
  have hdiscr_map : ((ϕ.discr : ℤ) : ℂ) = (∏ i : Fin d, (X - C (r i))).discr := by
    simpa [hr] using (hmon.discr_map (Int.castRingHom ℂ)).symm
  rw [polyDiscriminant_eq_sign_mul_discr hmon, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, hdiscr_map, Polynomial.discr_prod_X_sub_C]
  have hoff : (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, (r i - r j)) =
      ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ((r i - r j) * (r j - r i)) := by
    refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans
      (Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag (f := fun a b : Fin d ↦ r b - r a)).symm
    congr 1; ext j; simp [Finset.mem_compl, Finset.mem_erase, eq_comm]
  rw [hoff, Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j (_ : j ∈ Finset.Ioi i) ↦
    (by ring : (r i - r j) * (r j - r i) = (-1 : ℂ) * (r i - r j) ^ 2)]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
  have hcard : ∑ i : Fin d, (Finset.Ioi i).card = d * (d - 1) / 2 := by
    simp only [Fin.card_Ioi, Fin.sum_univ_eq_sum_range fun i ↦ d - 1 - i]
    rw [Finset.sum_range_reflect (fun i ↦ i) d, Finset.sum_range_id]
  rw [hcard]

/-- The discriminant `Δ_M := Δ_{charpoly M}` of an `n × n` integer matrix `M`. -/
noncomputable def matrixDiscriminant {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  polyDiscriminant M.charpoly

lemma matrixDiscriminant_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    matrixDiscriminant M = polyDiscriminant M.charpoly := by rfl

@[simp] lemma matrixDiscriminant_zero_dim (M : Matrix (Fin 0) (Fin 0) ℤ) :
    matrixDiscriminant M = 1 := by simp [matrixDiscriminant]

lemma matrixDiscriminant_eq_of_charpoly_eq {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℤ}
    (h : M.charpoly = N.charpoly) : matrixDiscriminant M = matrixDiscriminant N := by
  rw [matrixDiscriminant_def, matrixDiscriminant_def, h]

/-! ## 2. Prime and Exact Prime Divisibility of the Discriminant -/

/-- For any prime `p` and monic integer polynomial `ϕ`, `p` does not divide `polyDiscriminant ϕ`
if and only if `ϕ mod p` is square-free over `ZMod p`. -/
theorem not_dvd_polyDiscriminant_iff_squarefree_mod {p : ℕ} (hp : p.Prime) {ϕ : Polynomial ℤ}
    (hmon : ϕ.Monic) :
    ¬ ((p : ℤ) ∣ polyDiscriminant ϕ) ↔ Squarefree (ϕ.map (Int.castRingHom (ZMod p))) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [dvd_polyDiscriminant_iff_dvd_discr hmon, ← hmon.separable_map_zmod_iff_not_dvd_discr p,
    PerfectField.separable_iff_squarefree]

/-- An integer `d` is exactly divisible by `p` (`p ∥ d`) if `p ∣ d` and `p ^ 2 ∤ d`. -/
def ExactPrimeDvd (p : ℕ) (d : ℤ) : Prop :=
  (p : ℤ) ∣ d ∧ ¬ ((p : ℤ) ^ 2 ∣ d)

lemma exactPrimeDvd_def (p : ℕ) (d : ℤ) :
    ExactPrimeDvd p d ↔ (p : ℤ) ∣ d ∧ ¬ ((p : ℤ) ^ 2 ∣ d) := by rfl

@[simp] lemma exactPrimeDvd_iff {p : ℕ} {d : ℤ} :
    ExactPrimeDvd p d ↔ (p : ℤ) ∣ d ∧ ¬ ((p : ℤ) ^ 2 ∣ d) := by rfl

private abbrev zmodSqToMod (p : ℕ) : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)

private lemma zmodSqToMod_intCast (p : ℕ) (z : ℤ) :
    zmodSqToMod p (z : ZMod (p ^ 2)) = (z : ZMod p) := by simp [zmodSqToMod]

private lemma zmodSqToMod_natCast (p : ℕ) (n : ℕ) :
    zmodSqToMod p (n : ZMod (p ^ 2)) = (n : ZMod p) := by simp [zmodSqToMod]

private lemma mul_eq_zero_of_zmodSqToMod_eq_zero {p : ℕ} (hp : p.Prime)
    {x y : ZMod (p ^ 2)} (hx : zmodSqToMod p x = 0) (hy : zmodSqToMod p y = 0) :
    x * y = 0 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hxv : p ∣ x.val := (ZMod.natCast_eq_zero_iff x.val p).mp
    (by simpa [← zmodSqToMod_natCast p x.val, ZMod.natCast_zmod_val] using hx)
  have hyv : p ∣ y.val := (ZMod.natCast_eq_zero_iff y.val p).mp
    (by simpa [← zmodSqToMod_natCast p y.val, ZMod.natCast_zmod_val] using hy)
  have hxy : p ^ 2 ∣ x.val * y.val := by have hm := mul_dvd_mul hxv hyv; rwa [← sq] at hm
  calc x * y = ((x.val * y.val : ℕ) : ZMod (p ^ 2)) := by simp
    _ = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hxy

private lemma eq_p_mul_of_zmodSqToMod_eq_zero {p : ℕ} (hp : p.Prime)
    {x : ZMod (p ^ 2)} (hx : zmodSqToMod p x = 0) :
    x = (p : ZMod (p ^ 2)) * ((x.val / p : ℕ) : ZMod (p ^ 2)) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hxv : p ∣ x.val := (ZMod.natCast_eq_zero_iff x.val p).mp
    (by simpa [← zmodSqToMod_natCast p x.val, ZMod.natCast_zmod_val] using hx)
  calc x = (x.val : ZMod (p ^ 2)) := (ZMod.natCast_zmod_val x).symm
    _ = ((p * (x.val / p) : ℕ) : ZMod (p ^ 2)) := by rw [Nat.mul_div_cancel' hxv]
    _ = (p : ZMod (p ^ 2)) * ((x.val / p : ℕ) : ZMod (p ^ 2)) := Nat.cast_mul _ _

private lemma isUnit_zmodSq_iff {p : ℕ} (hp : p.Prime) {u : ZMod (p ^ 2)} :
    IsUnit u ↔ IsUnit (zmodSqToMod p u) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨RingHom.isUnit_map (zmodSqToMod p), fun hu ↦ ?_⟩
  let v : ZMod (p ^ 2) := ((zmodSqToMod p u)⁻¹.val : ZMod (p ^ 2))
  let ε : ZMod (p ^ 2) := 1 - u * v
  have hε0 : zmodSqToMod p ε = 0 := by
    change zmodSqToMod p (1 - u * v) = 0
    rw [map_sub, map_one, map_mul, zmodSqToMod_natCast, ZMod.natCast_zmod_val,
      mul_inv_cancel₀ hu.ne_zero, sub_self]
  refine IsUnit.of_mul_eq_one (v * (1 + ε)) ?_
  calc u * (v * (1 + ε)) = 1 - ε * ε := by dsimp [ε]; ring
    _ = 1 := by rw [mul_eq_zero_of_zmodSqToMod_eq_zero hp hε0 hε0, sub_zero]

private lemma range_sum_coeff {R : Type*} [Semiring R] (n : ℕ) (g : ℕ → Polynomial R) (k : ℕ) :
    (∑ i ∈ Finset.range n, g i).coeff k = ∑ i ∈ Finset.range n, (g i).coeff k := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, coeff_add, ih, Finset.sum_range_succ]

private lemma natDegree_X_pow_add_of_degree_lt {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} {p : Polynomial R} (hp : p.degree < (n : WithBot ℕ)) :
    (X ^ n + p).natDegree = n := by
  refine (Polynomial.degree_eq_iff_natDegree_eq (Polynomial.monic_X_pow_add hp).ne_zero).mp ?_
  rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow])]
  exact Polynomial.degree_X_pow n

private noncomputable def liftPolyZModSq (p n : ℕ) (q : Polynomial (ZMod p)) :
    Polynomial (ZMod (p ^ 2)) :=
  ∑ i ∈ Finset.range n, C ((q.coeff i).val : ZMod (p ^ 2)) * X ^ i

private lemma coeff_liftPolyZModSq (p n : ℕ) (q : Polynomial (ZMod p)) (k : ℕ) :
    (liftPolyZModSq p n q).coeff k = if k < n then ((q.coeff k).val : ZMod (p ^ 2)) else 0 := by
  rw [liftPolyZModSq, range_sum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k < n
  · rw [ite_true_of hk, Finset.sum_eq_single k (fun j _ hj ↦ ite_false_of hj.symm)
      (fun h ↦ absurd (Finset.mem_range.mpr hk) h), ite_true_of rfl]
  · rw [ite_false_of hk]
    exact Finset.sum_eq_zero fun j hj ↦ ite_false_of (by have := Finset.mem_range.mp hj; omega)

private lemma map_liftPolyZModSq {p : ℕ} [Fact p.Prime] {n : ℕ} {q : Polynomial (ZMod p)}
    (hq : ∀ i ≥ n, q.coeff i = 0) :
    (liftPolyZModSq p n q).map (zmodSqToMod p) = q := by
  ext i; rw [Polynomial.coeff_map, coeff_liftPolyZModSq]
  by_cases hi : i < n
  · rw [ite_true_of hi, zmodSqToMod_natCast, ZMod.natCast_zmod_val]
  · rw [ite_false_of hi, map_zero, hq i (not_lt.mp hi)]

private lemma coeff_liftPolyZModSq_of_ge (p n : ℕ) (q : Polynomial (ZMod p)) {i : ℕ} (hi : n ≤ i) :
    (liftPolyZModSq p n q).coeff i = 0 := by
  rw [coeff_liftPolyZModSq, ite_false_of (not_lt.mpr hi)]

private noncomputable def liftMonicZModSq (p : ℕ) (q : Polynomial (ZMod p)) :
    Polynomial (ZMod (p ^ 2)) :=
  X ^ q.natDegree + liftPolyZModSq p q.natDegree q

private lemma liftMonicZModSq_spec {p : ℕ} (hp : p.Prime) {q : Polynomial (ZMod p)}
    (hq : q.Monic) :
    (liftMonicZModSq p q).Monic ∧
      (liftMonicZModSq p q).natDegree = q.natDegree ∧
      (liftMonicZModSq p q).map (zmodSqToMod p) = q := by
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial (ZMod (p ^ 2)) := ZMod.nontrivial_iff.mpr (by have := hp.two_le; nlinarith)
  have hdeg_lt : (liftPolyZModSq p q.natDegree q).degree < (q.natDegree : WithBot ℕ) :=
    (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun m hm ↦ coeff_liftPolyZModSq_of_ge _ _ _ hm
  refine ⟨Polynomial.monic_X_pow_add hdeg_lt, natDegree_X_pow_add_of_degree_lt hdeg_lt, ?_⟩
  ext i
  rw [Polynomial.coeff_map, liftMonicZModSq, coeff_add, coeff_X_pow, coeff_liftPolyZModSq]
  by_cases hi : i < q.natDegree
  · rw [ite_false_of (ne_of_lt hi), zero_add, ite_true_of hi, zmodSqToMod_natCast,
      ZMod.natCast_zmod_val]
  · by_cases heq : i = q.natDegree
    · subst heq
      rw [ite_true_of rfl, ite_false_of (lt_irrefl _), add_zero, map_one, hq.coeff_natDegree]
    · rw [ite_false_of heq, zero_add, ite_false_of hi, map_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-- Coprime monic factorization modulo `p` lifts to a monic factorization modulo `p ^ 2`. -/
private lemma exists_monic_mul_lift_zmodSq {p : ℕ} (hp : p.Prime)
    {F : Polynomial (ZMod (p ^ 2))} (hF : F.Monic)
    {g₀ h₀ : Polynomial (ZMod p)} (hg₀ : g₀.Monic) (hh₀ : h₀.Monic)
    (hcop : IsCoprime g₀ h₀) (hmap : F.map (zmodSqToMod p) = g₀ * h₀) :
    ∃ G H : Polynomial (ZMod (p ^ 2)),
      G.Monic ∧ H.Monic ∧ G.natDegree = g₀.natDegree ∧ H.natDegree = h₀.natDegree ∧
      G.map (zmodSqToMod p) = g₀ ∧ H.map (zmodSqToMod p) = h₀ ∧ F = G * H := by
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial (ZMod (p ^ 2)) := ZMod.nontrivial_iff.mpr (by have := hp.two_le; nlinarith)
  by_cases hm0 : g₀.natDegree = 0
  · obtain rfl := Polynomial.eq_one_of_monic_natDegree_zero hg₀ hm0
    exact ⟨1, F, monic_one, hF, by simp,
      by rw [← hF.natDegree_map (zmodSqToMod p), hmap, one_mul],
      by simp, by simpa using hmap, (one_mul F).symm⟩
  by_cases hn0 : h₀.natDegree = 0
  · obtain rfl := Polynomial.eq_one_of_monic_natDegree_zero hh₀ hn0
    exact ⟨F, 1, hF, monic_one,
      by rw [← hF.natDegree_map (zmodSqToMod p), hmap, mul_one],
      by simp, by simpa using hmap, by simp, (mul_one F).symm⟩
  obtain ⟨hG₀_mon, hG₀_nd, hG₀_map⟩ := liftMonicZModSq_spec hp hg₀
  obtain ⟨hH₀_mon, hH₀_nd, hH₀_map⟩ := liftMonicZModSq_spec hp hh₀
  let G₀ := liftMonicZModSq p g₀
  let H₀ := liftMonicZModSq p h₀
  have hF_nd : F.natDegree = g₀.natDegree + h₀.natDegree := by
    rw [← hF.natDegree_map (zmodSqToMod p), hmap, hg₀.natDegree_mul hh₀]
  have hGH_mon : (G₀ * H₀).Monic := hG₀_mon.mul hH₀_mon
  have hGH_nd : (G₀ * H₀).natDegree = g₀.natDegree + h₀.natDegree := by
    rw [hG₀_mon.natDegree_mul hH₀_mon, hG₀_nd, hH₀_nd]
  let E : Polynomial (ZMod (p ^ 2)) := F - G₀ * H₀
  have hE_map : E.map (zmodSqToMod p) = 0 := by
    change (F - G₀ * H₀).map (zmodSqToMod p) = 0
    rw [Polynomial.map_sub, Polynomial.map_mul, hmap, hG₀_map, hH₀_map, sub_self]
  have hE_top : ∀ k ≥ g₀.natDegree + h₀.natDegree, E.coeff k = 0 := fun k hk ↦ by
    change (F - G₀ * H₀).coeff k = 0; rw [coeff_sub]
    by_cases heq : k = g₀.natDegree + h₀.natDegree
    · subst heq
      have hcF : F.coeff (g₀.natDegree + h₀.natDegree) = 1 := hF_nd ▸ hF.coeff_natDegree
      have hcGH : (G₀ * H₀).coeff (g₀.natDegree + h₀.natDegree) = 1 :=
        hGH_nd ▸ hGH_mon.coeff_natDegree
      rw [hcF, hcGH, sub_self]
    · have hgt : g₀.natDegree + h₀.natDegree < k := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hF_nd ▸ hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hGH_nd ▸ hgt), sub_self]
  let Rpoly : Polynomial (ZMod (p ^ 2)) := ∑ k ∈ Finset.range (g₀.natDegree + h₀.natDegree),
    C (((E.coeff k).val / p : ℕ) : ZMod (p ^ 2)) * X ^ k
  have hRpoly_coeff (k : ℕ) : Rpoly.coeff k =
      if k < g₀.natDegree + h₀.natDegree then
        (((E.coeff k).val / p : ℕ) : ZMod (p ^ 2)) else 0 := by
    dsimp only [Rpoly]; rw [range_sum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hk : k < g₀.natDegree + h₀.natDegree
    · rw [ite_true_of hk, Finset.sum_eq_single k (fun j _ hj ↦ ite_false_of hj.symm)
        (fun h ↦ absurd (Finset.mem_range.mpr hk) h), ite_true_of rfl]
    · rw [ite_false_of hk]
      exact Finset.sum_eq_zero fun j hj ↦ ite_false_of (by have := Finset.mem_range.mp hj; omega)
  have hE_eq : E = C (p : ZMod (p ^ 2)) * Rpoly := by
    ext k; rw [coeff_C_mul, hRpoly_coeff]
    by_cases hk : k < g₀.natDegree + h₀.natDegree
    · rw [ite_true_of hk]
      exact eq_p_mul_of_zmodSqToMod_eq_zero hp
        (by simpa [Polynomial.coeff_map] using congr_arg (fun q ↦ q.coeff k) hE_map)
    · rw [ite_false_of hk, mul_zero, hE_top k (not_lt.mp hk)]
  let r₁ : Polynomial (ZMod p) := Rpoly.map (zmodSqToMod p)
  have hr₁_top : ∀ k ≥ g₀.natDegree + h₀.natDegree, r₁.coeff k = 0 := fun k hk ↦ by
    rw [Polynomial.coeff_map, hRpoly_coeff, ite_false_of (not_lt.mpr hk), map_zero]
  rcases hcop with ⟨a₀, b₀, hab₀⟩
  let v₁ : Polynomial (ZMod p) := (b₀ * r₁) %ₘ g₀
  let u₁ : Polynomial (ZMod p) := a₀ * r₁ + h₀ * ((b₀ * r₁) /ₘ g₀)
  have huv₁ : u₁ * g₀ + v₁ * h₀ = r₁ := by
    calc u₁ * g₀ + v₁ * h₀
        = a₀ * r₁ * g₀ + ((b₀ * r₁) %ₘ g₀ + g₀ * ((b₀ * r₁) /ₘ g₀)) * h₀ := by
            dsimp [u₁, v₁]; ring
      _ = a₀ * r₁ * g₀ + (b₀ * r₁) * h₀ := by rw [Polynomial.modByMonic_add_div]
      _ = r₁ := by linear_combination r₁ * hab₀
  have hv₁_deg : v₁.degree < (g₀.natDegree : WithBot ℕ) :=
    Polynomial.degree_eq_natDegree hg₀.ne_zero ▸ Polynomial.degree_modByMonic_lt _ hg₀
  have hv₁_top : ∀ k ≥ g₀.natDegree, v₁.coeff k = 0 :=
    (Polynomial.degree_lt_iff_coeff_zero v₁ _).mp hv₁_deg
  have hu₁_deg : u₁.degree < (h₀.natDegree : WithBot ℕ) := by
    by_cases hu0 : u₁ = 0
    · simp [hu0]
    · have hprod_deg : (u₁ * g₀).degree < ((g₀.natDegree + h₀.natDegree : ℕ) : WithBot ℕ) := by
        rw [show u₁ * g₀ = r₁ - v₁ * h₀ from eq_sub_of_add_eq huv₁]
        refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt
          ((Polynomial.degree_lt_iff_coeff_zero r₁ _).mpr hr₁_top) ?_)
        by_cases hv0 : v₁ = 0
        · simp [hv0]
        · rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hh₀.ne_zero]
          exact WithBot.add_lt_add_right WithBot.coe_ne_bot hv₁_deg
      rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hu0,
        Polynomial.degree_eq_natDegree hg₀.ne_zero, ← Nat.cast_add] at hprod_deg
      rw [Polynomial.degree_eq_natDegree hu0]
      exact WithBot.coe_lt_coe.mpr
        (Nat.lt_of_add_lt_add_left (by linarith [WithBot.coe_lt_coe.mp hprod_deg]))
  have hu₁_top : ∀ k ≥ h₀.natDegree, u₁.coeff k = 0 :=
    (Polynomial.degree_lt_iff_coeff_zero u₁ _).mp hu₁_deg
  let V := C (p : ZMod (p ^ 2)) * liftPolyZModSq p g₀.natDegree v₁
  let U := C (p : ZMod (p ^ 2)) * liftPolyZModSq p h₀.natDegree u₁
  have hV_deg : V.degree < (g₀.natDegree : WithBot ℕ) :=
    (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun k hk ↦ by
      simp [V, coeff_liftPolyZModSq_of_ge p g₀.natDegree v₁ hk]
  have hU_deg : U.degree < (h₀.natDegree : WithBot ℕ) :=
    (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun k hk ↦ by
      simp [U, coeff_liftPolyZModSq_of_ge p h₀.natDegree u₁ hk]
  let G := G₀ + V
  let H := H₀ + U
  have hG_deg_lt : (liftPolyZModSq p g₀.natDegree g₀ + V).degree < (g₀.natDegree : WithBot ℕ) :=
    (Polynomial.degree_add_le _ _).trans_lt (max_lt
      ((Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun k hk ↦
        coeff_liftPolyZModSq_of_ge _ _ _ hk) hV_deg)
  have hH_deg_lt : (liftPolyZModSq p h₀.natDegree h₀ + U).degree < (h₀.natDegree : WithBot ℕ) :=
    (Polynomial.degree_add_le _ _).trans_lt (max_lt
      ((Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun k hk ↦
        coeff_liftPolyZModSq_of_ge _ _ _ hk) hU_deg)
  have hG_eq : G = X ^ g₀.natDegree + (liftPolyZModSq p g₀.natDegree g₀ + V) := by
    dsimp [G, G₀, liftMonicZModSq]; ring
  have hH_eq : H = X ^ h₀.natDegree + (liftPolyZModSq p h₀.natDegree h₀ + U) := by
    dsimp [H, H₀, liftMonicZModSq]; ring
  have hp_map : zmodSqToMod p (p : ZMod (p ^ 2)) = 0 := by
    rw [zmodSqToMod_natCast, ZMod.natCast_self]
  have hG_map : G.map (zmodSqToMod p) = g₀ := by
    change (G₀ + V).map (zmodSqToMod p) = g₀
    rw [Polynomial.map_add, hG₀_map, show V.map (zmodSqToMod p) = 0 by
      dsimp [V]; rw [Polynomial.map_mul, Polynomial.map_C, hp_map, C_0, zero_mul], add_zero]
  have hH_map : H.map (zmodSqToMod p) = h₀ := by
    change (H₀ + U).map (zmodSqToMod p) = h₀
    rw [Polynomial.map_add, hH₀_map, show U.map (zmodSqToMod p) = 0 by
      dsimp [U]; rw [Polynomial.map_mul, Polynomial.map_C, hp_map, C_0, zero_mul], add_zero]
  refine ⟨G, H, hG_eq ▸ Polynomial.monic_X_pow_add hG_deg_lt,
    hH_eq ▸ Polynomial.monic_X_pow_add hH_deg_lt,
    hG_eq ▸ natDegree_X_pow_add_of_degree_lt hG_deg_lt,
    hH_eq ▸ natDegree_X_pow_add_of_degree_lt hH_deg_lt, hG_map, hH_map, ?_⟩
  have hVU : V * U = 0 := by
    dsimp [V, U]
    have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 :=
      mul_eq_zero_of_zmodSqToMod_eq_zero hp hp_map hp_map
    calc C (p : ZMod (p ^ 2)) * liftPolyZModSq p g₀.natDegree v₁ *
          (C (p : ZMod (p ^ 2)) * liftPolyZModSq p h₀.natDegree u₁)
        = C ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
            (liftPolyZModSq p g₀.natDegree v₁ * liftPolyZModSq p h₀.natDegree u₁) := by
              rw [C_mul]; ring
      _ = 0 := by rw [hp2, C_0, zero_mul]
  have hcross : G₀ * U + V * H₀ = E := by
    rw [hE_eq]
    let D := liftPolyZModSq p h₀.natDegree u₁ * G₀ +
      liftPolyZModSq p g₀.natDegree v₁ * H₀ - Rpoly
    have hdiff_map : D.map (zmodSqToMod p) = 0 := by
      dsimp only [D]
      rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        map_liftPolyZModSq hu₁_top, map_liftPolyZModSq hv₁_top, hG₀_map, hH₀_map, huv₁, sub_self]
    have hp_kill : C (p : ZMod (p ^ 2)) * D = 0 := by
      ext k; rw [coeff_C_mul, coeff_zero]
      exact mul_eq_zero_of_zmodSqToMod_eq_zero hp hp_map
        (by rw [← Polynomial.coeff_map, hdiff_map, coeff_zero])
    calc G₀ * U + V * H₀
        = C (p : ZMod (p ^ 2)) * D + C (p : ZMod (p ^ 2)) * Rpoly := by dsimp [U, V, D]; ring
      _ = C (p : ZMod (p ^ 2)) * Rpoly := by rw [hp_kill, zero_add]
  calc F = G₀ * H₀ + E := by dsimp [E]; ring
    _ = G₀ * H₀ + (G₀ * U + V * H₀) + V * U := by rw [hcross, hVU, add_zero]
    _ = G * H := by dsimp [G, H]; ring

/-- If a square integer matrix `S` has two `ZMod p`-linearly independent vectors in its mod-`p`
kernel, then `p ^ 2 ∣ S.det`. -/
theorem sq_prime_dvd_det_of_two_ker_mod {N : ℕ} {S : Matrix (Fin N) (Fin N) ℤ}
    {p : ℕ} (hp : p.Prime) {w₀ w₁ : Fin N → ZMod p}
    (hw₀ : S.map (Int.castRingHom (ZMod p)) *ᵥ w₀ = 0)
    (hw₁ : S.map (Int.castRingHom (ZMod p)) *ᵥ w₁ = 0)
    (hli : ∀ c₀ c₁ : ZMod p, c₀ • w₀ + c₁ • w₁ = 0 → c₀ = 0 ∧ c₁ = 0) :
    (p : ℤ) ^ 2 ∣ S.det := by
  have : Fact p.Prime := ⟨hp⟩
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ one_ne_zero ((hli 1 0 (by simp [h0])).1)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin N, w₀ j₀ ≠ 0 := Function.ne_iff.mp hw₀_ne
  let w₁' : Fin N → ZMod p := w₁ - (w₁ j₀ * (w₀ j₀)⁻¹) • w₀
  have hw₁'_ker : S.map φ *ᵥ w₁' = 0 := by
    change S.map (Int.castRingHom (ZMod p)) *ᵥ (w₁ - (w₁ j₀ * (w₀ j₀)⁻¹) • w₀) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hw₀, hw₁, smul_zero, sub_zero]
  have hw₁'_j0 : w₁' j₀ = 0 := by simp [w₁', mul_assoc, inv_mul_cancel₀ hj₀]
  have hw₁'_ne : w₁' ≠ 0 := fun h0 ↦ one_ne_zero (hli (-(w₁ j₀ * (w₀ j₀)⁻¹)) 1
    (by ext i; simpa [w₁', sub_eq_add_neg, add_comm] using congr_fun h0 i)).2
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin N, w₁' j₁ ≠ 0 := Function.ne_iff.mp hw₁'_ne
  have hj₁0 : j₁ ≠ j₀ := fun h ↦ hj₁ (h ▸ hw₁'_j0)
  let z₀ : Fin N → ℤ := fun j ↦ (w₀ j).val
  let z₁ : Fin N → ℤ := fun j ↦ (w₁' j).val
  have hz₁_j0 : z₁ j₀ = 0 := by simp [z₁, hw₁'_j0]
  have hp_not_z₀ : ¬ ((p : ℤ) ∣ z₀ j₀) := fun hdvd ↦
    hj₀ (by simpa [z₀] using (ZMod.intCast_zmod_eq_zero_iff_dvd (z₀ j₀) p).mpr hdvd)
  have hp_not_z₁ : ¬ ((p : ℤ) ∣ z₁ j₁) := fun hdvd ↦
    hj₁ (by simpa [z₁] using (ZMod.intCast_zmod_eq_zero_iff_dvd (z₁ j₁) p).mpr hdvd)
  have hp_Sz₀ (i : Fin N) : (p : ℤ) ∣ (S *ᵥ z₀) i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      (by simpa [φ, z₀, Matrix.mulVec, dotProduct] using congr_fun hw₀ i)
  have hp_Sz₁ (i : Fin N) : (p : ℤ) ∣ (S *ᵥ z₁) i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      (by simpa [φ, z₁, Matrix.mulVec, dotProduct] using congr_fun hw₁'_ker i)
  let S₁ := S.updateCol j₀ (fun i ↦ ∑ j : Fin N, z₀ j • S i j)
  have hS₁_det : S₁.det = z₀ j₀ * S.det := by
    simpa [S₁, smul_eq_mul] using Matrix.det_updateCol_sum S j₀ z₀
  have hS₁_z₁ (i : Fin N) : (∑ j : Fin N, z₁ j • S₁ i j) = (S *ᵥ z₁) i := by
    simp only [Matrix.mulVec, dotProduct, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjj₀ : j = j₀
    · subst hjj₀; simp [hz₁_j0]
    · simp [S₁, Matrix.updateCol_ne hjj₀, mul_comm]
  let S₂ := S₁.updateCol j₁ (fun i ↦ ∑ j : Fin N, z₁ j • S₁ i j)
  have hS₂_det : S₂.det = z₁ j₁ * (z₀ j₀ * S.det) := by
    rw [← hS₁_det]; simpa [S₂, smul_eq_mul] using Matrix.det_updateCol_sum S₁ j₁ z₁
  have hp2_S₂ : (p : ℤ) ^ 2 ∣ S₂.det := by
    rw [Matrix.det_apply]
    refine Finset.dvd_sum fun σ _ ↦ dvd_mul_of_dvd_right ?_ _
    have hd₀ : (p : ℤ) ∣ S₂ (σ j₀) j₀ := by
      simpa [S₂, S₁, Matrix.updateCol_ne hj₁0.symm, Matrix.mulVec, dotProduct, mul_comm] using
        hp_Sz₀ (σ j₀)
    have hd₁ : (p : ℤ) ∣ S₂ (σ j₁) j₁ := by
      simp only [S₂, Matrix.updateCol_self, hS₁_z₁]; exact hp_Sz₁ (σ j₁)
    have hsub := Finset.prod_dvd_prod_of_subset ({j₀, j₁} : Finset (Fin N)) Finset.univ
      (fun j ↦ S₂ (σ j) j) (Finset.subset_univ _)
    rw [Finset.prod_pair hj₁0.symm] at hsub
    exact sq (p : ℤ) ▸ dvd_trans (mul_dvd_mul hd₀ hd₁) hsub
  rw [hS₂_det] at hp2_S₂
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  exact ((hp_int.coprime_iff_not_dvd.mpr hp_not_z₀).pow_left).dvd_of_dvd_mul_left
    (((hp_int.coprime_iff_not_dvd.mpr hp_not_z₁).pow_left).dvd_of_dvd_mul_left hp2_S₂)

/-- If `G ∈ (ZMod (p ^ 2))[X]` is monic with `G mod p = β ^ e` (`e ≥ 2`, `β` monic,
`2 ≤ (e - 1) * β.natDegree`), then `G.discr = 0` in `ZMod (p ^ 2)`. -/
private lemma discr_eq_zero_of_pow_mod_zmodSq {p : ℕ} (hp : p.Prime)
    {G : Polynomial (ZMod (p ^ 2))} (hG : G.Monic)
    {β : Polynomial (ZMod p)} (hβ : β.Monic) {e : ℕ} (he : 2 ≤ e)
    (hdim : 2 ≤ (e - 1) * β.natDegree) (hG_map : G.map (zmodSqToMod p) = β ^ e) :
    G.discr = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hm_eq : G.natDegree = e * β.natDegree := by
    rw [← hG.natDegree_map (zmodSqToMod p), hG_map, Polynomial.natDegree_pow'
      (by rw [hβ.leadingCoeff, one_pow]; exact one_ne_zero)]
  have hd_pos : 1 ≤ β.natDegree := by
    by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hdim
  let Gℤ : Polynomial ℤ :=
    X ^ G.natDegree + ∑ i ∈ Finset.range G.natDegree, C ((G.coeff i).val : ℤ) * X ^ i
  have hlow_coeff (k : ℕ) :
      (∑ i ∈ Finset.range G.natDegree, C ((G.coeff i).val : ℤ) * X ^ i).coeff k =
        if k < G.natDegree then ((G.coeff k).val : ℤ) else 0 := by
    rw [range_sum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hk : k < G.natDegree
    · rw [ite_true_of hk, Finset.sum_eq_single k (fun j _ hj ↦ ite_false_of hj.symm)
        (fun h ↦ absurd (Finset.mem_range.mpr hk) h), ite_true_of rfl]
    · rw [ite_false_of hk]
      exact Finset.sum_eq_zero fun j hj ↦ ite_false_of (by have := Finset.mem_range.mp hj; omega)
  have hdeg_lt : (∑ i ∈ Finset.range G.natDegree, C ((G.coeff i).val : ℤ) * X ^ i).degree <
      (G.natDegree : WithBot ℕ) :=
    (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun k hk ↦ by
      rw [hlow_coeff, ite_false_of (not_lt.mpr hk)]
  have hGℤ_mon : Gℤ.Monic := Polynomial.monic_X_pow_add hdeg_lt
  have hGℤ_nd : Gℤ.natDegree = G.natDegree := natDegree_X_pow_add_of_degree_lt hdeg_lt
  have hGℤ_map2 : Gℤ.map (Int.castRingHom (ZMod (p ^ 2))) = G := by
    ext i; rw [Polynomial.coeff_map]; dsimp only [Gℤ]
    rw [coeff_add, coeff_X_pow, hlow_coeff]
    by_cases hi : i < G.natDegree
    · rw [ite_false_of (ne_of_lt hi), zero_add, ite_true_of hi]; simp
    · by_cases heq : i = G.natDegree
      · subst heq
        rw [ite_true_of rfl, ite_false_of (lt_irrefl _), add_zero, map_one, hG.coeff_natDegree]
      · rw [ite_false_of heq, zero_add, ite_false_of hi, map_zero,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hGℤ_map1 : Gℤ.map (Int.castRingHom (ZMod p)) = β ^ e := by
    have hcomp : Int.castRingHom (ZMod p) = (zmodSqToMod p).comp (Int.castRingHom (ZMod (p ^ 2))) :=
      RingHom.ext fun z ↦ (zmodSqToMod_intCast p z).symm
    rw [hcomp, ← Polynomial.map_map, hGℤ_map2, hG_map]
  suffices hp2_dvd : (p : ℤ) ^ 2 ∣ Gℤ.discr by
    rw [← hGℤ_map2, hGℤ_mon.discr_map (Int.castRingHom (ZMod (p ^ 2))), Int.coe_castRingHom]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd Gℤ.discr (p ^ 2)).mpr (by simpa using hp2_dvd)
  rw [← dvd_polyDiscriminant_iff_dvd_discr hGℤ_mon, polyDiscriminant_def, hGℤ_nd,
    Polynomial.resultant]
  let S := Gℤ.sylvester Gℤ.derivative G.natDegree (G.natDegree - 1)
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let g₀ : Polynomial (ZMod p) := β ^ e
  have hS_map : S.map φ = g₀.sylvester g₀.derivative G.natDegree (G.natDegree - 1) := by
    change φ.mapMatrix (Gℤ.sylvester Gℤ.derivative G.natDegree (G.natDegree - 1)) = _
    rw [← Polynomial.sylvester_map_map, ← Polynomial.derivative_map, hGℤ_map1]
  have hg₀_nd : g₀.natDegree ≤ G.natDegree := hm_eq ▸ Polynomial.natDegree_pow_le
  have hg₀'_nd : g₀.derivative.natDegree ≤ G.natDegree - 1 :=
    (Polynomial.natDegree_derivative_le g₀).trans (Nat.sub_le_sub_right hg₀_nd 1)
  let bDom := ((Polynomial.degreeLT.basis (ZMod p) G.natDegree).prod
    (Polynomial.degreeLT.basis (ZMod p) (G.natDegree - 1))).reindex finSumFinEquiv
  let bCod := Polynomial.degreeLT.basis (ZMod p) (G.natDegree + (G.natDegree - 1))
  have hmat_eq : LinearMap.toMatrix bDom bCod (Polynomial.sylvesterMap g₀ g₀.derivative
      hg₀_nd hg₀'_nd) = S.map φ := by
    rw [hS_map]; exact Polynomial.toMatrix_sylvesterMap' g₀ g₀.derivative hg₀_nd hg₀'_nd
  let q₂ : Polynomial (ZMod p) := C (e : ZMod p) * β.derivative
  have hg₀_fac : g₀ = β ^ (e - 1) * β := by
    dsimp [g₀]; rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hg₀'_fac : g₀.derivative = β ^ (e - 1) * q₂ := by
    dsimp [g₀, q₂]; rw [Polynomial.derivative_pow, C_eq_natCast]; ring
  have hq₂_deg : q₂.degree < (β.natDegree : WithBot ℕ) := by
    by_cases hq₂0 : q₂ = 0
    · simp [hq₂0]
    · refine Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ?_)
      dsimp [q₂]; refine Polynomial.natDegree_mul_le.trans_lt ?_
      have := Polynomial.natDegree_derivative_lt
        (mt hβ.natDegree_eq_zero.mp fun h ↦ by simp [h] at hd_pos)
      simpa only [natDegree_C, zero_add] using this
  have hpair_mem (r : ℕ) (hr : r ≤ 1) :
      (X ^ r * β).degree < (G.natDegree : WithBot ℕ) ∧
        (-(X ^ r * q₂)).degree < ((G.natDegree - 1 : ℕ) : WithBot ℕ) := by
    have h2m : 2 + β.natDegree ≤ G.natDegree := by
      rw [hm_eq]
      calc 2 + β.natDegree ≤ (e - 1) * β.natDegree + β.natDegree := Nat.add_le_add_right hdim _
        _ = ((e - 1) + 1) * β.natDegree := by ring
        _ = e * β.natDegree := by rw [Nat.sub_add_cancel (by omega)]
    have hrm_lt : r + β.natDegree < G.natDegree := by omega
    have hrm : r + β.natDegree ≤ G.natDegree - 1 := by omega
    refine ⟨?_, ?_⟩
    · rw [Polynomial.degree_mul, Polynomial.degree_X_pow,
        Polynomial.degree_eq_natDegree hβ.ne_zero, ← Nat.cast_add]
      exact WithBot.coe_lt_coe.mpr hrm_lt
    · rw [Polynomial.degree_neg]
      by_cases hq0 : q₂ = 0
      · simp [hq0]
      · rw [Polynomial.degree_mul, Polynomial.degree_X_pow]
        have hstep : (r : WithBot ℕ) + q₂.degree < (r : WithBot ℕ) + (β.natDegree : WithBot ℕ) :=
          WithBot.add_lt_add_left WithBot.coe_ne_bot hq₂_deg
        exact hstep.trans_le (by rw [← Nat.cast_add]; exact WithBot.coe_le_coe.mpr hrm)
  let pair0 : ↥(Polynomial.degreeLT (ZMod p) G.natDegree) ×
      ↥(Polynomial.degreeLT (ZMod p) (G.natDegree - 1)) :=
    (⟨β, by simpa [Polynomial.mem_degreeLT] using (hpair_mem 0 (by omega)).1⟩,
     ⟨-q₂, by simpa [Polynomial.mem_degreeLT] using (hpair_mem 0 (by omega)).2⟩)
  let pair1 : ↥(Polynomial.degreeLT (ZMod p) G.natDegree) ×
      ↥(Polynomial.degreeLT (ZMod p) (G.natDegree - 1)) :=
    (⟨X * β, by simpa [Polynomial.mem_degreeLT] using (hpair_mem 1 le_rfl).1⟩,
     ⟨-(X * q₂), by simpa [Polynomial.mem_degreeLT] using (hpair_mem 1 le_rfl).2⟩)
  have hker0 : Polynomial.sylvesterMap g₀ g₀.derivative hg₀_nd hg₀'_nd pair0 = 0 := by
    apply Subtype.ext; change g₀ * (-q₂) + g₀.derivative * β = 0; rw [hg₀'_fac, hg₀_fac]; ring
  have hker1 : Polynomial.sylvesterMap g₀ g₀.derivative hg₀_nd hg₀'_nd pair1 = 0 := by
    apply Subtype.ext
    change g₀ * (-(X * q₂)) + g₀.derivative * (X * β) = 0; rw [hg₀'_fac, hg₀_fac]; ring
  have hw_ker {pair} (hker : Polynomial.sylvesterMap g₀ g₀.derivative hg₀_nd hg₀'_nd pair = 0) :
      S.map φ *ᵥ (fun j ↦ bDom.repr pair j) = 0 := by
    rw [← hmat_eq]
    simpa [hker] using LinearMap.toMatrix_mulVec_repr bDom bCod
      (Polynomial.sylvesterMap g₀ g₀.derivative hg₀_nd hg₀'_nd) pair
  refine sq_prime_dvd_det_of_two_ker_mod hp (hw_ker hker0) (hw_ker hker1) fun c₀ c₁ hc ↦ ?_
  have hrepr0 : bDom.repr (c₀ • pair0 + c₁ • pair1) = 0 := by ext j; simpa using congr_fun hc j
  have hpair_zero : c₀ • pair0 + c₁ • pair1 = 0 :=
    bDom.repr.injective (hrepr0.trans (map_zero _).symm)
  have hfst : (C c₀ + C c₁ * X) * β = 0 := by
    simpa [pair0, pair1, Algebra.smul_def, add_mul, mul_assoc] using
      congr_arg (fun x ↦ x.1.1) hpair_zero
  have hlin0 : C c₀ + C c₁ * X = 0 := (mul_eq_zero.mp hfst).resolve_right hβ.ne_zero
  exact ⟨by simpa using congr_arg (fun q ↦ q.coeff 0) hlin0,
    by simpa using congr_arg (fun q ↦ q.coeff 1) hlin0⟩

/-- Discriminant modulo `p ^ 2` of a monic quadratic congruent to `(X - C α) ^ 2` modulo `p`. -/
private lemma discr_quad_mod_zmodSq {p : ℕ} (hp : p.Prime)
    {G : Polynomial (ZMod (p ^ 2))} (hG : G.Monic) (hG_nd : G.natDegree = 2)
    (a : ℤ) (hG_map : G.map (zmodSqToMod p) = (X - C (a : ZMod p)) ^ 2) :
    G.discr = -4 * G.eval (a : ZMod (p ^ 2)) := by
  have : Nontrivial (ZMod (p ^ 2)) := ZMod.nontrivial_iff.mpr (by have := hp.two_le; nlinarith)
  have hG_deg : G.degree = 2 := by rw [Polynomial.degree_eq_natDegree hG.ne_zero, hG_nd]; rfl
  have hc2 : G.coeff 2 = 1 := by have h1 := hG.coeff_natDegree; rwa [hG_nd] at h1
  rw [Polynomial.discr_of_degree_eq_two hG_deg, hc2, mul_one]
  let a₂ : ZMod (p ^ 2) := (a : ZMod (p ^ 2))
  have heval : G.eval a₂ = a₂ ^ 2 + G.coeff 1 * a₂ + G.coeff 0 := by
    rw [Polynomial.eval_eq_sum_range, hG_nd]; simp [Finset.sum_range_succ, hc2, pow_two]; ring
  let δ : ZMod (p ^ 2) := G.coeff 1 + 2 * a₂
  have hδ_map : zmodSqToMod p δ = 0 := by
    have hc1 : zmodSqToMod p (G.coeff 1) = -2 * (a : ZMod p) := by
      have h1 := congr_arg (fun q ↦ q.coeff 1) hG_map
      rw [Polynomial.coeff_map] at h1
      have hexp : (X - C (a : ZMod p)) ^ 2 =
          X ^ 2 - C (2 * (a : ZMod p)) * X + C ((a : ZMod p) ^ 2) := by
        rw [C_mul, C_pow, C_ofNat]; ring
      refine h1.trans ?_
      rw [hexp, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X_one,
        coeff_C_of_ne_zero one_ne_zero]
      simp [mul_comm]
    change zmodSqToMod p (G.coeff 1 + (2 : ℕ) * (a : ZMod (p ^ 2))) = 0
    rw [map_add, map_mul, zmodSqToMod_natCast, hc1, zmodSqToMod_intCast, Nat.cast_ofNat]; ring
  calc G.coeff 1 ^ 2 - 4 * G.coeff 0
      = δ * δ - 4 * (a₂ ^ 2 + G.coeff 1 * a₂ + G.coeff 0) := by dsimp [δ]; ring
    _ = -4 * G.eval a₂ := by
          rw [mul_eq_zero_of_zmodSqToMod_eq_zero hp hδ_map hδ_map, heval]; ring

/-- Every non-squarefree monic polynomial over `ZMod p` splits as `β ^ e * ξ` with `β` monic
irreducible, `e ≥ 2`, `ξ` monic, `¬ (β ∣ ξ)`, and `IsCoprime (β ^ e) ξ`. -/
private lemma exists_monic_irreducible_pow_factor {p : ℕ} [Fact p.Prime]
    {f₀ : Polynomial (ZMod p)} (hf₀_mon : f₀.Monic) (hnot_sqf : ¬ Squarefree f₀) :
    ∃ (β ξ : Polynomial (ZMod p)) (e : ℕ),
      β.Monic ∧ Irreducible β ∧ 1 ≤ β.natDegree ∧ ξ.Monic ∧ 2 ≤ e ∧ ¬ (β ∣ ξ) ∧
      IsCoprime (β ^ e) ξ ∧ f₀ = β ^ e * ξ := by
  classical
  obtain ⟨d, hdd, hd_nu⟩ : ∃ d : Polynomial (ZMod p), d * d ∣ f₀ ∧ ¬ IsUnit d := by
    by_contra hall; push Not at hall; exact hnot_sqf hall
  obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hd_nu
    (fun h0 ↦ by simp [h0, hf₀_mon.ne_zero] at hdd)
  let β : Polynomial (ZMod p) := q * C q.leadingCoeff⁻¹
  have hβ_mon : β.Monic := monic_mul_leadingCoeff_inv hq_irr.ne_zero
  have hβ_irr : Irreducible β := Associated.irreducible
    ⟨(isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hq_irr.ne_zero)).isUnit).unit, rfl⟩ hq_irr
  have hβ_pos : 1 ≤ β.natDegree := Nat.pos_of_ne_zero
    fun h0 ↦ hβ_irr.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hβ_mon h0 ▸ isUnit_one)
  have hβ2_dvd : β ^ 2 ∣ f₀ := by
    have hβd : β ∣ d := dvd_trans ⟨C q.leadingCoeff, by
      dsimp [β]; rw [mul_assoc, ← C_mul,
        inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hq_irr.ne_zero), C_1, mul_one]⟩ hq_dvd
    exact dvd_trans (sq β ▸ mul_dvd_mul hβd hβd) hdd
  let Spow := (Finset.range (f₀.natDegree + 1)).filter (fun k ↦ β ^ k ∣ f₀)
  have h2_mem : 2 ∈ Spow := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    have hle := Polynomial.natDegree_le_of_dvd hβ2_dvd hf₀_mon.ne_zero
    have hpow2 : (β ^ 2).natDegree = 2 * β.natDegree :=
      Polynomial.natDegree_pow' (by rw [hβ_mon.leadingCoeff, one_pow]; exact one_ne_zero)
    omega), hβ2_dvd⟩
  let e := Spow.max' ⟨2, h2_mem⟩
  rcases (Finset.mem_filter.mp (Finset.max'_mem Spow ⟨2, h2_mem⟩)).2 with ⟨ξ, hξ_eq⟩
  have hnot_β_ξ : ¬ (β ∣ ξ) := fun ⟨w, hw⟩ ↦ by
    have he1_dvd : β ^ (e + 1) ∣ f₀ := ⟨w, by rw [hξ_eq, hw, pow_succ]; ring⟩
    have he1_le := Polynomial.natDegree_le_of_dvd he1_dvd hf₀_mon.ne_zero
    have hpowe1 : (β ^ (e + 1)).natDegree = (e + 1) * β.natDegree :=
      Polynomial.natDegree_pow' (by rw [hβ_mon.leadingCoeff, one_pow]; exact one_ne_zero)
    exact absurd (Finset.le_max' Spow (e + 1) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by nlinarith), he1_dvd⟩)) (by omega)
  exact ⟨β, ξ, e, hβ_mon, hβ_irr, hβ_pos,
    (hβ_mon.pow e).of_mul_monic_left (hξ_eq ▸ hf₀_mon),
    Finset.le_max' Spow 2 h2_mem, hnot_β_ξ,
    (hβ_irr.coprime_iff_not_dvd.mpr hnot_β_ξ).pow_left, hξ_eq⟩

private lemma monic_deg_one_eq_X_sub_C {p : ℕ} [Fact p.Prime] {β : Polynomial (ZMod p)}
    (hβ : β.Monic) (hd1 : β.natDegree = 1) :
    ∃ a : ℤ, β = X - C (a : ZMod p) := by
  let a : ℤ := (-β.coeff 0).val
  refine ⟨a, ?_⟩; ext k; rcases k with _ | _ | k
  · simp [a]
  · change β.coeff 1 = (X - C (a : ZMod p)).coeff 1
    rw [coeff_sub, coeff_X_one, coeff_C_of_ne_zero one_ne_zero, sub_zero, ← hd1,
      hβ.coeff_natDegree]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), coeff_sub,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by compute_degree!),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by compute_degree!), sub_zero]

private lemma eq_two_and_one_of_not_two_le {e d : ℕ} (he : 2 ≤ e) (hd : 1 ≤ d)
    (hnot : ¬ (2 ≤ (e - 1) * d)) : e = 2 ∧ d = 1 := by
  have he2 : e = 2 := by
    by_contra hne
    have he3 : 2 ≤ e - 1 := by omega
    exact hnot (by nlinarith)
  subst he2; exact ⟨rfl, by omega⟩

/-- If `2` divides `polyDiscriminant ϕ` for a monic integer polynomial `ϕ`, then `4` divides
`polyDiscriminant ϕ`. -/
theorem four_dvd_polyDiscriminant_of_two_dvd {ϕ : Polynomial ℤ} (hmon : ϕ.Monic)
    (h2 : (2 : ℤ) ∣ polyDiscriminant ϕ) :
    (4 : ℤ) ∣ polyDiscriminant ϕ := by
  by_cases hdeg0 : ϕ.natDegree = 0
  · obtain rfl := Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg0; norm_num at h2
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have : Fact (Nat.Prime 2) := ⟨hp2⟩
  obtain ⟨β, ξ, e, hβ_mon, _, hβ_pos, hξ_mon, he_ge2, _, hcop, hξ_eq⟩ :=
    exists_monic_irreducible_pow_factor (hmon.map _)
      fun hsqf ↦ (not_dvd_polyDiscriminant_iff_squarefree_mod hp2 hmon).mpr hsqf h2
  let F := ϕ.map (Int.castRingHom (ZMod (2 ^ 2)))
  have hF_map : F.map (zmodSqToMod 2) = β ^ e * ξ := by
    rw [Polynomial.map_map, show (zmodSqToMod 2).comp (Int.castRingHom (ZMod (2 ^ 2))) =
      Int.castRingHom (ZMod 2) from RingHom.ext (zmodSqToMod_intCast 2)]; exact hξ_eq
  obtain ⟨G, H, hG_mon, hH_mon, hG_nd, _, hG_map, _, hF_GH⟩ :=
    exists_monic_mul_lift_zmodSq hp2 (hmon.map _) (hβ_mon.pow e) hξ_mon hcop hF_map
  have hG_discr0 : G.discr = 0 := by
    by_cases hdim : 2 ≤ (e - 1) * β.natDegree
    · exact discr_eq_zero_of_pow_mod_zmodSq hp2 hG_mon hβ_mon he_ge2 hdim hG_map
    · obtain ⟨rfl, hd1⟩ := eq_two_and_one_of_not_two_le he_ge2 hβ_pos hdim
      obtain ⟨a, hβ_lin⟩ := monic_deg_one_eq_X_sub_C hβ_mon hd1
      have hG_nd2 : G.natDegree = 2 := by
        rw [hG_nd, Polynomial.natDegree_pow'
          (by rw [hβ_mon.leadingCoeff, one_pow]; exact one_ne_zero), hd1]
      rw [hβ_lin] at hG_map
      rw [discr_quad_mod_zmodSq hp2 hG_mon hG_nd2 a hG_map,
        (by decide : (-4 : ZMod (2 ^ 2)) = 0), zero_mul]
  have hF_discr0 : F.discr = 0 := by
    change (ϕ.map (Int.castRingHom (ZMod (2 ^ 2)))).discr = 0
    rw [hF_GH, hG_mon.discr_mul hH_mon, hG_discr0, zero_mul, zero_mul]
  rw [dvd_polyDiscriminant_iff_dvd_discr hmon]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ϕ.discr 4).mp
    (by simpa [F, hmon.discr_map] using hF_discr0)

/-- Characterization of exact odd-prime divisibility `p ∥ polyDiscriminant ϕ` for monic
polynomials `ϕ ∈ ℤ[X]`. -/
theorem exactPrimeDvd_polyDiscriminant_iff {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {ϕ : Polynomial ℤ} (hmon : ϕ.Monic) :
    ExactPrimeDvd p (polyDiscriminant ϕ) ↔
      ∃ (a : ℤ) (ξ : Polynomial (ZMod p)),
        Squarefree ξ ∧ ξ.eval (a : ZMod p) ≠ 0 ∧
        ϕ.map (Int.castRingHom (ZMod p)) = (X - C (a : ZMod p)) ^ 2 * ξ ∧
        ¬ ((p : ℤ) ^ 2 ∣ ϕ.eval a) := by
  have : Fact p.Prime := ⟨hp⟩
  let R₂ := ZMod (p ^ 2)
  let F := ϕ.map (Int.castRingHom R₂)
  have hF_mon : F.Monic := hmon.map _
  have hcomp_cast : (zmodSqToMod p).comp (Int.castRingHom R₂) = Int.castRingHom (ZMod p) :=
    RingHom.ext (zmodSqToMod_intCast p)
  have hp2_discr_iff : (p : ℤ) ^ 2 ∣ polyDiscriminant ϕ ↔ F.discr = 0 := by
    rw [dvd_polyDiscriminant_iff_dvd_discr hmon, ← Nat.cast_pow,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmap : F.discr = ((ϕ.discr : ℤ) : R₂) := hmon.discr_map (Int.castRingHom R₂)
    rw [hmap]
  have hu_neg4 : IsUnit (-4 : R₂) := by
    rcases hodd with ⟨k, hk⟩
    refine IsUnit.of_mul_eq_one ((k ^ 2 + k : R₂)) ?_
    have hp2_zero : ((4 * (k ^ 2 + k) + 1 : ℕ) : R₂) = 0 :=
      (congr_arg (Nat.cast : ℕ → R₂) (by rw [hk]; ring)).symm.trans (ZMod.natCast_self (p ^ 2))
    push_cast at hp2_zero; linear_combination -hp2_zero
  have hquad_case (a : ℤ) (ξ : Polynomial (ZMod p)) (hξ_mon : ξ.Monic) (hξ_sqf : Squarefree ξ)
      (hξ_eval : ξ.eval (a : ZMod p) ≠ 0)
      (hfac : ϕ.map (Int.castRingHom (ZMod p)) = (X - C (a : ZMod p)) ^ 2 * ξ) :
      F.discr = 0 ↔ (p : ℤ) ^ 2 ∣ ϕ.eval a := by
    have hcop : IsCoprime ((X - C (a : ZMod p)) ^ 2) ξ :=
      (Polynomial.isCoprime_X_sub_C_of_isUnit_eval hξ_eval.isUnit).pow_left
    have hF_map : F.map (zmodSqToMod p) = (X - C (a : ZMod p)) ^ 2 * ξ := by
      rw [Polynomial.map_map, hcomp_cast]; exact hfac
    obtain ⟨G, H, hG_mon, hH_mon, hG_nd, _, hG_map, hH_map, hF_GH⟩ :=
      exists_monic_mul_lift_zmodSq hp hF_mon ((monic_X_sub_C _).pow 2) hξ_mon hcop hF_map
    have hG_nd2 : G.natDegree = 2 := by
      rw [hG_nd, Polynomial.natDegree_pow'
        (by rw [(monic_X_sub_C _).leadingCoeff, one_pow]; exact one_ne_zero), natDegree_X_sub_C]
    have hu_Hdiscr : IsUnit H.discr := by
      rw [isUnit_zmodSq_iff hp, ← hH_mon.discr_map, hH_map, isUnit_iff_ne_zero,
        hξ_mon.discr_ne_zero_iff, PerfectField.separable_iff_squarefree]
      exact hξ_sqf
    have hu_res : IsUnit (G.resultant H) := by
      rw [isUnit_zmodSq_iff hp, ← Polynomial.resultant_map_of_natDegree_eq (zmodSqToMod p)
        (hG_mon.natDegree_map _) (hH_mon.natDegree_map _), hG_map, hH_map,
        Polynomial.isUnit_resultant_iff_isCoprime ((monic_X_sub_C _).pow 2)]
      exact hcop
    have hu_Heval : IsUnit (H.eval (a : R₂)) := by
      rw [isUnit_zmodSq_iff hp, show zmodSqToMod p (H.eval (a : R₂)) = ξ.eval (a : ZMod p) by
        rw [← hH_map, ← zmodSqToMod_intCast p a, Polynomial.eval_map_apply]]
      exact hξ_eval.isUnit
    have hFeval : F.eval (a : R₂) = ((ϕ.eval a : ℤ) : R₂) := by
      simp [F, Polynomial.eval_map, Polynomial.eval₂_at_intCast]
    rw [hF_GH, hG_mon.discr_mul hH_mon, (hu_res.pow 2).mul_left_eq_zero,
      hu_Hdiscr.mul_left_eq_zero, discr_quad_mod_zmodSq hp hG_mon hG_nd2 a hG_map,
      hu_neg4.mul_right_eq_zero, ← hu_Heval.mul_left_eq_zero, ← eval_mul, ← hF_GH, hFeval,
      ← Nat.cast_pow, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun ⟨hp_dvd, hp2_not_dvd⟩ ↦ ?_, fun ⟨a, ξ, hξ_sqf, hξ_eval, hfac, hp2_eval⟩ ↦ ?_⟩
  · obtain ⟨β, ξ, e, hβ_mon, _, hβ_pos, hξ_mon, he_ge2, hnot_β_ξ, hcop, hξ_eq⟩ :=
      exists_monic_irreducible_pow_factor (hmon.map _)
        fun hsqf ↦ (not_dvd_polyDiscriminant_iff_squarefree_mod hp hmon).mpr hsqf hp_dvd
    have hF_map : F.map (zmodSqToMod p) = β ^ e * ξ := by
      rw [Polynomial.map_map, hcomp_cast]; exact hξ_eq
    obtain ⟨G, H, hG_mon, hH_mon, _, _, hG_map, hH_map, hF_GH⟩ :=
      exists_monic_mul_lift_zmodSq hp hF_mon (hβ_mon.pow e) hξ_mon hcop hF_map
    have hF_ne0 : F.discr ≠ 0 := mt hp2_discr_iff.mpr hp2_not_dvd
    have hdim_lt : ¬ (2 ≤ (e - 1) * β.natDegree) := fun hdim ↦ hF_ne0 (by
      rw [hF_GH, hG_mon.discr_mul hH_mon,
        discr_eq_zero_of_pow_mod_zmodSq hp hG_mon hβ_mon he_ge2 hdim hG_map, zero_mul, zero_mul])
    obtain ⟨rfl, hd1⟩ := eq_two_and_one_of_not_two_le he_ge2 hβ_pos hdim_lt
    obtain ⟨a, hβ_lin⟩ := monic_deg_one_eq_X_sub_C hβ_mon hd1
    have hξ_sqf : Squarefree ξ := by
      by_contra hnot_ξ
      have hG_mod0 : zmodSqToMod p G.discr = 0 := by
        rw [← hG_mon.discr_map, hG_map, ← not_ne_iff, (hβ_mon.pow 2).discr_ne_zero_iff,
          PerfectField.separable_iff_squarefree]
        exact fun hsqf_β2 ↦ Polynomial.not_isUnit_X_sub_C (a : ZMod p)
          (hβ_lin ▸ hsqf_β2 β ⟨1, by ring⟩)
      have hH_mod0 : zmodSqToMod p H.discr = 0 := by
        rw [← hH_mon.discr_map, hH_map, ← not_ne_iff, hξ_mon.discr_ne_zero_iff,
          PerfectField.separable_iff_squarefree]
        exact hnot_ξ
      exact hF_ne0 (by
        rw [hF_GH, hG_mon.discr_mul hH_mon, mul_eq_zero_of_zmodSqToMod_eq_zero hp hG_mod0 hH_mod0,
          zero_mul])
    have hξ_eval : ξ.eval (a : ZMod p) ≠ 0 := fun he0 ↦
      hnot_β_ξ (hβ_lin ▸ Polynomial.dvd_iff_isRoot.mpr he0)
    rw [hβ_lin] at hξ_eq
    exact ⟨a, ξ, hξ_sqf, hξ_eval, hξ_eq,
      mt (hquad_case a ξ hξ_mon hξ_sqf hξ_eval hξ_eq).mpr hF_ne0⟩
  · have hξ_mon : ξ.Monic := ((monic_X_sub_C _).pow 2).of_mul_monic_left (hfac ▸ hmon.map _)
    have hp_dvd : (p : ℤ) ∣ polyDiscriminant ϕ := by
      by_contra hndvd
      exact Polynomial.not_isUnit_X_sub_C (a : ZMod p)
        (((not_dvd_polyDiscriminant_iff_squarefree_mod hp hmon).mp hndvd)
          (X - C (a : ZMod p)) ⟨ξ, by rw [hfac]; ring⟩)
    exact ⟨hp_dvd, by
      rw [hp2_discr_iff, hquad_case a ξ hξ_mon hξ_sqf hξ_eval hfac]; exact hp2_eval⟩

/-- If `(X - C (a : ZMod p)) ^ 2` divides `ϕ mod p`, then `p ^ 2 ∣ ϕ.eval a` depends only on
`a mod p`. -/
theorem dvd_sq_eval_iff_of_sq_dvd_mod {p : ℕ} (hp : p.Prime) {ϕ : Polynomial ℤ}
    {a b : ℤ} (hab : (a : ZMod p) = (b : ZMod p))
    (hdvd : (X - C (a : ZMod p)) ^ 2 ∣ ϕ.map (Int.castRingHom (ZMod p))) :
    (p : ℤ) ^ 2 ∣ ϕ.eval a ↔ (p : ℤ) ^ 2 ∣ ϕ.eval b := by
  let R₂ := ZMod (p ^ 2)
  let F := ϕ.map (Int.castRingHom R₂)
  let a₂ : R₂ := (a : R₂)
  let b₂ : R₂ := (b : R₂)
  let δ : R₂ := b₂ - a₂
  have hδ_map : zmodSqToMod p δ = 0 := by
    change zmodSqToMod p ((b : R₂) - (a : R₂)) = 0
    rw [map_sub, zmodSqToMod_intCast, zmodSqToMod_intCast, hab, sub_self]
  have hδ_sq : δ * δ = 0 := mul_eq_zero_of_zmodSqToMod_eq_zero hp hδ_map hδ_map
  have hpow_δ (n : ℕ) : (a₂ + δ) ^ n = a₂ ^ n + (n : R₂) * a₂ ^ (n - 1) * δ := by
    induction n with
    | zero => simp
    | succ n ihn =>
      rcases n with _ | n
      · simp
      · calc (a₂ + δ) ^ (n + 2)
            = (a₂ ^ (n + 1) + ((n + 1 : ℕ) : R₂) * a₂ ^ n * δ) * (a₂ + δ) := by
                rw [pow_succ, ihn]; rfl
          _ = a₂ ^ (n + 2) + ((n + 2 : ℕ) : R₂) * a₂ ^ (n + 1) * δ +
                ((n + 1 : ℕ) : R₂) * a₂ ^ n * (δ * δ) := by push_cast; ring
          _ = a₂ ^ (n + 2) + ((n + 2 : ℕ) : R₂) * a₂ ^ (n + 1) * δ := by
                rw [hδ_sq, mul_zero, add_zero]
  have htaylor (P : Polynomial R₂) : P.eval (a₂ + δ) = P.eval a₂ + P.derivative.eval a₂ * δ := by
    induction P using Polynomial.induction_on' with
    | add P Q ihP ihQ => simp only [eval_add, derivative_add, ihP, ihQ]; ring
    | monomial n c => simp only [eval_monomial, derivative_monomial, hpow_δ]; ring
  have hderiv_map0 : zmodSqToMod p (F.derivative.eval a₂) = 0 := by
    have hev1 : F.derivative.eval a₂ = ((ϕ.derivative.eval a : ℤ) : R₂) := by
      simp [F, a₂, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_intCast]
    have hev2 : ((ϕ.derivative.eval a : ℤ) : ZMod p) =
        (ϕ.map (Int.castRingHom (ZMod p))).derivative.eval (a : ZMod p) := by
      simp [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_intCast]
    rw [hev1, zmodSqToMod_intCast, hev2]
    rcases hdvd with ⟨q, hq⟩
    rw [hq, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
      mul_one]
    simp
  have heval_eq : F.eval b₂ = F.eval a₂ := by
    rw [show b₂ = a₂ + δ by dsimp [δ]; ring, htaylor F,
      mul_eq_zero_of_zmodSqToMod_eq_zero hp hderiv_map0 hδ_map, add_zero]
  have hcast (z : ℤ) : (p : ℤ) ^ 2 ∣ ϕ.eval z ↔ F.eval (z : R₂) = 0 := by
    rw [show F.eval (z : R₂) = ((ϕ.eval z : ℤ) : R₂) by
      simp [F, Polynomial.eval_map, Polynomial.eval₂_at_intCast],
      ← Nat.cast_pow, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [hcast a, hcast b, heval_eq]

/-! ## 3. Determinant-Cokernel Cardinality and Derivative Evaluation Formulas -/

private lemma finset_prod_natAbs {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Int.natAbs_mul, ih, Finset.prod_insert ha]

/-- For any square integer matrix `N`, the absolute value of `N.det` equals the cardinality
`Nat.card (matrixCoker N)` of its cokernel (with both sides equal to `0` when `N` is singular and
`matrixCoker N` is infinite). -/
theorem natAbs_det_eq_card_matrixCoker {m : ℕ} (N : Matrix (Fin m) (Fin m) ℤ) :
    N.det.natAbs = Nat.card (matrixCoker N) := by
  obtain ⟨L, Q, d, hL, hQ, hSNF⟩ := N.exists_mul_mul_eq_diagonal
  let uL : (Matrix (Fin m) (Fin m) ℤ)ˣ := ((Matrix.isUnit_iff_isUnit_det L).mpr hL).unit
  let uQ : (Matrix (Fin m) (Fin m) ℤ)ˣ := ((Matrix.isUnit_iff_isUnit_det Q).mpr hQ).unit
  have huL_val : (uL : Matrix (Fin m) (Fin m) ℤ) = L := rfl
  have huQ_val : (uQ : Matrix (Fin m) (Fin m) ℤ) = Q := rfl
  let eL : (Fin m → ℤ) ≃ₗ[ℤ] (Fin m → ℤ) :=
    { Matrix.mulVecLin L with
      invFun := Matrix.mulVecLin (↑uL⁻¹ : Matrix (Fin m) (Fin m) ℤ)
      left_inv := fun x ↦ by
        simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, Matrix.mulVecLin_apply,
          Matrix.mulVec_mulVec, ← huL_val, Units.inv_mul, Matrix.one_mulVec]
      right_inv := fun x ↦ by
        simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, Matrix.mulVecLin_apply,
          Matrix.mulVec_mulVec, ← huL_val, Units.mul_inv, Matrix.one_mulVec] }
  have heL_apply (v : Fin m → ℤ) : eL v = L *ᵥ v := rfl
  have hmap_range :
      (LinearMap.range (Matrix.mulVecLin N)).map (eL : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ)) =
        LinearMap.range (Matrix.mulVecLin (Matrix.diagonal d)) := by
    rw [← hSNF]; ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe, heL_apply,
      Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨(↑uQ⁻¹ : Matrix (Fin m) (Fin m) ℤ) *ᵥ x, ?_⟩
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← huQ_val, Units.mul_inv, Matrix.mul_one]
    · rintro ⟨x, rfl⟩
      exact ⟨N *ᵥ (Q *ᵥ x), ⟨Q *ᵥ x, rfl⟩,
        by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩
  let eCoker₁ : matrixCoker N ≃ₗ[ℤ] matrixCoker (Matrix.diagonal d) :=
    Submodule.Quotient.equiv _ _ eL hmap_range
  let πDiag : (Fin m → ℤ) →+ ∀ i : Fin m, ZMod (d i).natAbs :=
    { toFun := fun y i ↦ (y i : ZMod (d i).natAbs)
      map_zero' := by ext i; simp
      map_add' := fun x y ↦ by ext i; simp }
  have hπ_surj : Function.Surjective πDiag := fun g ↦ by
    choose y hy using fun i ↦ ZMod.intCast_surjective (g i)
    exact ⟨y, _root_.funext hy⟩
  have hπ_ker : πDiag.ker =
      (LinearMap.range (Matrix.mulVecLin (Matrix.diagonal d))).toAddSubgroup := by
    ext y
    simp only [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, LinearMap.mem_range,
      Matrix.mulVecLin_apply, funext_iff, πDiag, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_natAbs, abs_dvd]
    refine ⟨fun hdvd ↦ ?_, fun ⟨x, hx⟩ i ↦
      ⟨x i, by simpa [Matrix.mulVec_diagonal] using (hx i).symm⟩⟩
    choose x hx using hdvd
    exact ⟨x, fun i ↦ by simpa [Matrix.mulVec_diagonal] using (hx i).symm⟩
  let eCoker₂ : matrixCoker (Matrix.diagonal d) ≃+ ∀ i : Fin m, ZMod (d i).natAbs :=
    (QuotientAddGroup.quotientAddEquivOfEq hπ_ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective πDiag hπ_surj)
  have hcard : Nat.card (matrixCoker N) = ∏ i : Fin m, (d i).natAbs := by
    rw [Nat.card_congr (eCoker₁.toAddEquiv.trans eCoker₂).toEquiv, Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ Nat.card_zmod (d i).natAbs
  have hdet_eq : (L * N * Q).det.natAbs = (∏ i : Fin m, d i).natAbs := by
    rw [hSNF, Matrix.det_diagonal]
  rw [Matrix.det_mul, Matrix.det_mul, Int.natAbs_mul, Int.natAbs_mul,
    Int.natAbs_of_isUnit hL, Int.natAbs_of_isUnit hQ, one_mul, mul_one,
    finset_prod_natAbs] at hdet_eq
  exact hdet_eq.trans hcard.symm

/-- For any monic integer polynomial `ϕ` of positive degree, the absolute value of
`polyDiscriminant ϕ` equals the cardinality of the cokernel of
`sylvesterLinearMap ϕ ϕ.derivative`. -/
theorem natAbs_polyDiscriminant_eq_card_coker_sylvester {ϕ : Polynomial ℤ}
    (hmon : ϕ.Monic) (hdeg : 1 ≤ ϕ.natDegree) :
    (polyDiscriminant ϕ).natAbs =
      Nat.card (↥(Polynomial.degreeLT ℤ (ϕ.derivative.natDegree + ϕ.natDegree)) ⧸
        LinearMap.range (sylvesterLinearMap ϕ ϕ.derivative)) := by
  let bDom := (((Polynomial.degreeLT.basis ℤ ϕ.derivative.natDegree).prod
    (Polynomial.degreeLT.basis ℤ ϕ.natDegree)).reindex finSumFinEquiv)
  let bCod := Polynomial.degreeLT.basis ℤ (ϕ.derivative.natDegree + ϕ.natDegree)
  let Msyl := LinearMap.toMatrix bDom bCod (sylvesterLinearMap ϕ ϕ.derivative)
  have hmulVec (fg) :
      Msyl *ᵥ bDom.equivFun fg = bCod.equivFun (sylvesterLinearMap ϕ ϕ.derivative fg) := by
    ext i
    exact congr_fun (LinearMap.toMatrix_mulVec_repr bDom bCod _ fg) i
  have hmap_range :
      (LinearMap.range (sylvesterLinearMap ϕ ϕ.derivative)).map
          (bCod.equivFun : _ →ₗ[ℤ] Fin (ϕ.derivative.natDegree + ϕ.natDegree) → ℤ) =
        LinearMap.range (Matrix.mulVecLin Msyl) := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨_, ⟨fg, rfl⟩, rfl⟩
      exact ⟨bDom.equivFun fg, hmulVec fg⟩
    · rintro ⟨w, rfl⟩
      refine ⟨sylvesterLinearMap ϕ ϕ.derivative (bDom.equivFun.symm w), ⟨_, rfl⟩, ?_⟩
      rw [← hmulVec (bDom.equivFun.symm w), bDom.equivFun.apply_symm_apply]
  let eQuot := Submodule.Quotient.equiv _ _ bCod.equivFun hmap_range
  rw [polyDiscriminant_eq_polyResultant hmon hdeg, polyResultant_def,
    natAbs_det_eq_card_matrixCoker Msyl]
  exact Nat.card_congr eQuot.toEquiv.symm

private lemma det_aeval_eq_prod_roots_eval {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hA : A.charpoly.Splits)
    {g : Polynomial K} (hg : g.Splits) :
    (Polynomial.aeval A g).det = (A.charpoly.roots.map (fun r ↦ g.eval r)).prod := by
  have hcard : A.charpoly.roots.card = n := by
    rw [← hA.natDegree_eq_card_roots, A.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hchar_prod : A.charpoly = (A.charpoly.roots.map (fun r ↦ X - C r)).prod :=
    hA.eq_prod_roots_of_monic A.charpoly_monic
  have hlin (μ : K) :
      (Polynomial.aeval A (X - C μ)).det =
        (A.charpoly.roots.map (fun r ↦ (X - C μ).eval r)).prod := by
    have haev : Polynomial.aeval A (X - C μ) = -(Matrix.scalar (Fin n) μ - A) := by
      rw [map_sub, aeval_X, aeval_C, neg_sub]; rfl
    have heval : A.charpoly.eval μ =
        (-1 : K) ^ n * (A.charpoly.roots.map (fun r ↦ r - μ)).prod := by
      conv_lhs => rw [hchar_prod]
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      simp only [Function.comp_apply, eval_sub, eval_X, eval_C]
      have hflip : A.charpoly.roots.map (fun r ↦ μ - r) =
          A.charpoly.roots.map (fun r ↦ (-1 : K) * (r - μ)) :=
        Multiset.map_congr rfl fun r _ ↦ by ring
      rw [hflip, Multiset.prod_map_mul, Multiset.map_const', hcard, Multiset.prod_replicate]
    rw [haev, Matrix.det_neg, Fintype.card_fin, ← Matrix.eval_charpoly, heval, ← mul_assoc,
      ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    congr 1; exact Multiset.map_congr rfl fun r _ ↦ by simp
  have hmultiset (s : Multiset K) :
      (Polynomial.aeval A (s.map (fun μ ↦ X - C μ)).prod).det =
        (A.charpoly.roots.map (fun r ↦ ((s.map (fun μ ↦ X - C μ)).prod).eval r)).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons μ s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, Matrix.det_mul, hlin μ, ih,
        ← Multiset.prod_map_mul]
      congr 1; exact Multiset.map_congr rfl fun r _ ↦ (eval_mul).symm
  have hconst (c : K) :
      (Polynomial.aeval A (C c)).det = (A.charpoly.roots.map (fun _ ↦ c)).prod := by
    rw [aeval_C, Matrix.algebraMap_eq_diagonal, Matrix.det_diagonal]
    simp [Multiset.map_const', hcard]
  conv_lhs => rw [hg.eq_prod_roots]
  rw [map_mul, Matrix.det_mul, hconst g.leadingCoeff, hmultiset g.roots, ← Multiset.prod_map_mul]
  congr 1
  exact Multiset.map_congr rfl fun r _ ↦ by
    conv_rhs => rw [hg.eq_prod_roots]
    rw [eval_mul, eval_C]

/-- The discriminant `matrixDiscriminant M` of any square integer matrix `M` equals the determinant
of `M.charpoly.derivative` evaluated at `M`. -/
theorem matrixDiscriminant_eq_det_aeval_charpoly_derivative {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ) :
    matrixDiscriminant M = (Polynomial.aeval M M.charpoly.derivative).det := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
  let φℚ : Polynomial ℚ := M.charpoly.map (Int.castRingHom ℚ)
  have hφℚ_mon : φℚ.Monic := M.charpoly_monic.map _
  have hφℚ_nd : φℚ.natDegree = n := by
    rw [M.charpoly_monic.natDegree_map, M.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let ψℚ : Polynomial ℚ := φℚ.derivative
  have hψℚ_ne : ψℚ ≠ 0 := by
    intro h0
    have hc := congr_arg (fun q ↦ q.coeff (n - 1)) h0
    rw [coeff_zero, coeff_derivative, Nat.sub_add_cancel hn_pos, ← hφℚ_nd,
      hφℚ_mon.coeff_natDegree, one_mul] at hc
    have hpos : (0 : ℚ) < ((φℚ.natDegree - 1 : ℕ) : ℚ) + 1 := by positivity
    linarith
  let K := Polynomial.SplittingField (φℚ * ψℚ)
  let ι : ℤ →+* K := (algebraMap ℚ K).comp (Int.castRingHom ℚ)
  apply (algebraMap ℚ K).injective.comp Int.cast_injective
  change ι (matrixDiscriminant M) = ι (Polynomial.aeval M M.charpoly.derivative).det
  let A : Matrix (Fin n) (Fin n) K := M.map ι
  have hA_char : A.charpoly = φℚ.map (algebraMap ℚ K) := by
    change (M.map ι).charpoly = (M.charpoly.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)
    rw [Matrix.charpoly_map, Polynomial.map_map]
  have hprod_ne : ((φℚ * ψℚ).map (algebraMap ℚ K)) ≠ 0 :=
    Polynomial.map_ne_zero (mul_ne_zero hφℚ_mon.ne_zero hψℚ_ne)
  have hprod_sp : ((φℚ * ψℚ).map (algebraMap ℚ K)).Splits :=
    Polynomial.SplittingField.splits (φℚ * ψℚ)
  have hA_sp : A.charpoly.Splits := by
    rw [hA_char]
    exact Polynomial.Splits.of_dvd hprod_sp hprod_ne
      (Polynomial.map_dvd (algebraMap ℚ K) (dvd_mul_right φℚ ψℚ))
  have hA'_eq : A.charpoly.derivative = ψℚ.map (algebraMap ℚ K) := by
    rw [hA_char, Polynomial.derivative_map]
  have hA'_sp : A.charpoly.derivative.Splits := by
    rw [hA'_eq]
    exact Polynomial.Splits.of_dvd hprod_sp hprod_ne
      (Polynomial.map_dvd (algebraMap ℚ K) (dvd_mul_left ψℚ φℚ))
  have haev_map (P : Polynomial ℤ) :
      ι.mapMatrix (Polynomial.aeval M P) = Polynomial.aeval A (P.map ι) := by
    let f₁ : Polynomial ℤ →+* Matrix (Fin n) (Fin n) K :=
      (ι.mapMatrix).comp (Polynomial.aeval M).toRingHom
    let f₂ : Polynomial ℤ →+* Matrix (Fin n) (Fin n) K :=
      ((Polynomial.aeval A).toRingHom).comp (Polynomial.mapRingHom ι)
    have hf : f₁ = f₂ := Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp [f₁, f₂, A])
    exact RingHom.congr_fun hf P
  have hrhs : ι (Polynomial.aeval M M.charpoly.derivative).det =
      (Polynomial.aeval A A.charpoly.derivative).det := by
    rw [RingHom.map_det, haev_map, ← Polynomial.derivative_map, Matrix.charpoly_map]
  have hlhs : ι (matrixDiscriminant M) =
      (-1 : K) ^ (A.charpoly.natDegree * (A.charpoly.natDegree - 1) / 2) * A.charpoly.discr := by
    rw [matrixDiscriminant_def, polyDiscriminant_eq_sign_mul_discr M.charpoly_monic,
      map_mul, map_pow, map_neg, map_one]
    have hnd : A.charpoly.natDegree = M.charpoly.natDegree := by
      rw [A.charpoly_natDegree_eq_dim, M.charpoly_natDegree_eq_dim]
    have hdiscr : A.charpoly.discr = ι M.charpoly.discr := by
      have hm := M.charpoly_monic.discr_map ι
      simpa [A, ← Matrix.charpoly_map] using hm
    rw [hnd, hdiscr]
  rw [hrhs, hlhs, det_aeval_eq_prod_roots_eval A hA_sp hA'_sp,
    A.charpoly_monic.prod_roots_eval_derivative hA_sp]

/-- For any square integer matrix `M`, the absolute value of `matrixDiscriminant M` equals the
cardinality of `matrixCoker (Polynomial.aeval M M.charpoly.derivative)`. -/
theorem natAbs_matrixDiscriminant_eq_card_matrixCoker_derivative {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ) :
    (matrixDiscriminant M).natAbs =
      Nat.card (matrixCoker (Polynomial.aeval M M.charpoly.derivative)) := by
  rw [matrixDiscriminant_eq_det_aeval_charpoly_derivative, natAbs_det_eq_card_matrixCoker]

end Papers.arxiv_2603_26932
