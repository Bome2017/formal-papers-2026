module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Math Dicker, "The Significance of
   Proposition II in Galois' Mémoire, The Origin of Galois Automorphisms", arXiv:2607.20147
   (v1), https://arxiv.org/abs/2607.20147v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Fintype.Perm
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Linear-Form Primitive Elements, Lagrange/Hurwitz Theta Functions, and Lemma I

Formalizes Sections 4–5 (`\label{sec:ct}`, `L397–509`) and Section 10 (`\label{eq:theta}`,
`L1146–1234`) of Math Dicker's paper (`arXiv:2607.20147v1`), generalized
to degree `n : ℕ` and field `K`, using standard Lean axioms (`linearFormVal`, Lemma II,
Lagrange/Hurwitz `θ_s`, Vieta/`esymmAlgEquiv` descent, `pderiv` identity `∂h/∂c_s = -num_s`,
primitivity of `V₁`, low-degree `F_p`, `φ_p`, Lemma I, and left-action `substLinearForm`).
-/

public section

namespace Papers.arxiv_2607_20147

open scoped Polynomial

section LinearForm
variable {n : ℕ} {K L : Type*} [CommSemiring K] [CommSemiring L] [Algebra K L]

/-- The permuted linear form `V_σ = ∑ i, c_i * x_{σ(i)}` associated to `c`, `x`, and `σ`. -/
def linearFormVal (c : Fin n → K) (x : Fin n → L) (σ : Equiv.Perm (Fin n)) : L :=
  ∑ i : Fin n, algebraMap K L (c i) * x (σ i)
theorem linearFormVal_def (c : Fin n → K) (x : Fin n → L) :
    linearFormVal c x = fun σ ↦ ∑ i : Fin n, algebraMap K L (c i) * x (σ i) := by rfl
@[simp] theorem linearFormVal_apply (c : Fin n → K) (x : Fin n → L) (σ : Equiv.Perm (Fin n)) :
    linearFormVal c x σ = ∑ i : Fin n, algebraMap K L (c i) * x (σ i) := by rfl
theorem linearFormVal_comp_perm (c : Fin n → K) (x : Fin n → L) (p q : Equiv.Perm (Fin n)) :
    linearFormVal c (x ∘ p) q = linearFormVal c x (p * q) := by simp [Equiv.Perm.mul_apply]

/-- The base linear form `V₁ = V = ∑ i, c_i * x_i` corresponding to the identity permutation. -/
abbrev baseLinearForm (c : Fin n → K) (x : Fin n → L) : L := linearFormVal c x 1
theorem baseLinearForm_eq (c : Fin n → K) (x : Fin n → L) :
    baseLinearForm c x = linearFormVal c x 1 := by rfl
end LinearForm

section LemmaII
open Polynomial

private theorem exists_pow_coeffs_injective_linearForm {n : ℕ} {K L α : Type*}
    [Field K] [Field L] [Algebra K L] [Infinite α] {x : Fin n → L}
    (φ : α → K) (hφ : Function.Injective φ) (hx : Function.Injective x) :
    ∃ t : α, Function.Injective (linearFormVal (fun i ↦ φ t ^ (i : ℕ)) x) := by
  classical
  let P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → L[X] := fun σ τ ↦
    ∑ i : Fin n, C (x (σ i) - x (τ i)) * X ^ (i : ℕ)
  have hP_ne : ∀ {σ τ}, σ ≠ τ → P σ τ ≠ 0 := by
    intro σ τ hne hzero
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, σ i₀ ≠ τ i₀ := by
      by_contra h; push Not at h; exact hne (Equiv.ext h)
    have hcoeff : (P σ τ).coeff (i₀ : ℕ) = 0 := by rw [hzero, coeff_zero]
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow] at hcoeff
    have hsum : (∑ i : Fin n, if (i₀ : ℕ) = (i : ℕ) then x (σ i) - x (τ i) else 0) =
        x (σ i₀) - x (τ i₀) :=
      (Finset.sum_eq_single i₀ (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm)
        hj) (fun hm ↦ absurd (Finset.mem_univ i₀) hm)).trans (ite_eq_left_iff.mpr (absurd rfl))
    rw [hsum] at hcoeff; exact hi₀ (hx (sub_eq_zero.mp hcoeff))
  let bad : Finset L := ((Finset.univ : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n))).filter
    fun p ↦ p.1 ≠ p.2).biUnion fun p ↦ (P p.1 p.2).roots.toFinset
  obtain ⟨y, ⟨t, rfl⟩, ht_bad⟩ := ((Set.infinite_range_of_injective
    ((algebraMap K L).injective.comp hφ)).sdiff bad.finite_toSet).nonempty
  refine ⟨t, fun σ τ hval ↦ ?_⟩; by_contra hne
  have heval : (P σ τ).eval (algebraMap K L (φ t)) = 0 := by
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    calc ∑ i : Fin n, (x (σ i) - x (τ i)) * (algebraMap K L (φ t)) ^ (i : ℕ)
        = ∑ i : Fin n, (algebraMap K L (φ t ^ (i : ℕ)) * x (σ i) -
            algebraMap K L (φ t ^ (i : ℕ)) * x (τ i)) :=
          Finset.sum_congr rfl fun i _ ↦ by simp only [map_pow]; ring
      _ = linearFormVal (fun i ↦ φ t ^ (i : ℕ)) x σ -
            linearFormVal (fun i ↦ φ t ^ (i : ℕ)) x τ := by rw [Finset.sum_sub_distrib]; rfl
      _ = 0 := sub_eq_zero.mpr hval
  exact ht_bad (Finset.mem_biUnion.mpr ⟨(σ, τ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
    Multiset.mem_toFinset.mpr ((mem_roots (hP_ne hne)).mpr heval)⟩)

/-- Lemma II of Galois' *Mémoire*: over a field `K` of characteristic zero, if `x : Fin n → L`
is injective, there exist integer coefficients `c : Fin n → ℤ` separating all `n!` `V_σ`. -/
theorem exists_int_coeffs_injective_linearForm {n : ℕ} {K L : Type*} [Field K] [CharZero K]
    [Field L] [Algebra K L] {x : Fin n → L} (hx : Function.Injective x) :
    ∃ c : Fin n → ℤ, Function.Injective (linearFormVal (fun i ↦ (c i : K)) x) := by
  obtain ⟨t, ht⟩ := exists_pow_coeffs_injective_linearForm (n := n) (K := K) (L := L)
    (Int.cast : ℤ → K) Int.cast_injective hx
  exact ⟨fun i ↦ t ^ (i : ℕ), by simpa only [Int.cast_pow] using ht⟩

/-- Over any infinite field `K`, if `x : Fin n → L` is injective, there exist coefficients
`c : Fin n → K` separating all `n!` permuted linear forms `V_σ`. -/
theorem exists_coeffs_injective_linearForm {n : ℕ} {K L : Type*} [Field K] [Infinite K]
    [Field L] [Algebra K L] {x : Fin n → L} (hx : Function.Injective x) :
    ∃ c : Fin n → K, Function.Injective (linearFormVal c x) := by
  obtain ⟨t, ht⟩ := exists_pow_coeffs_injective_linearForm (n := n) (K := K) (L := L)
    id Function.injective_id hx
  exact ⟨fun i ↦ t ^ (i : ℕ), ht⟩
end LemmaII

section LagrangeHurwitz
open Polynomial
variable {n : ℕ} {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The Lagrange nodal factor `P_σ(v) = ∏_{τ ≠ σ} (v - V_τ)` over `L[X]`. -/
noncomputable def lagrangeTerm (c : Fin n → K) (x : Fin n → L) (σ : Equiv.Perm (Fin n)) : L[X] :=
  ∏ τ ∈ Finset.univ.erase σ, (X - C (linearFormVal c x τ))
theorem lagrangeTerm_def (c : Fin n → K) (x : Fin n → L) (σ : Equiv.Perm (Fin n)) :
    lagrangeTerm c x σ = ∏ τ ∈ Finset.univ.erase σ, (X - C (linearFormVal c x τ)) := by rfl
theorem lagrangeTerm_eq_nodal (c : Fin n → K) (x : Fin n → L) (σ : Equiv.Perm (Fin n)) :
    lagrangeTerm c x σ = Lagrange.nodal (Finset.univ.erase σ) (linearFormVal c x) := by rfl

/-- The full permutation-root polynomial `h(v) = ∏_σ (v - V_σ)` over `L[X]`. -/
noncomputable def permRootPoly (c : Fin n → K) (x : Fin n → L) : L[X] :=
  ∏ σ : Equiv.Perm (Fin n), (X - C (linearFormVal c x σ))
theorem permRootPoly_def (c : Fin n → K) (x : Fin n → L) :
    permRootPoly c x = ∏ σ : Equiv.Perm (Fin n), (X - C (linearFormVal c x σ)) := by rfl
theorem permRootPoly_eq_nodal (c : Fin n → K) (x : Fin n → L) :
    permRootPoly c x = Lagrange.nodal Finset.univ (linearFormVal c x) := by rfl

/-- The common denominator `∑_σ P_σ(v)` in the Lagrange/Hurwitz formula for `θ_s`. -/
noncomputable def thetaDenom (c : Fin n → K) (x : Fin n → L) : L[X] :=
  ∑ σ : Equiv.Perm (Fin n), lagrangeTerm c x σ
theorem thetaDenom_def (c : Fin n → K) (x : Fin n → L) :
    thetaDenom c x = ∑ σ : Equiv.Perm (Fin n), lagrangeTerm c x σ := by rfl

/-- The `s`-th coordinate numerator `∑_σ x_{σ(s)} P_σ(v)` in the formula for `θ_s`. -/
noncomputable def thetaNum (c : Fin n → K) (x : Fin n → L) (s : Fin n) : L[X] :=
  ∑ σ : Equiv.Perm (Fin n), C (x (σ s)) * lagrangeTerm c x σ
theorem thetaNum_def (c : Fin n → K) (x : Fin n → L) (s : Fin n) :
    thetaNum c x s = ∑ σ : Equiv.Perm (Fin n), C (x (σ s)) * lagrangeTerm c x σ := by rfl

/-- Kronecker-delta evaluation property `P_σ(V_ρ) = δ_{σ,ρ} P_σ(V_σ)`. -/
theorem eval_lagrangeTerm_eq (c : Fin n → K) (x : Fin n → L) (σ ρ : Equiv.Perm (Fin n)) :
    (lagrangeTerm c x σ).eval (linearFormVal c x ρ) =
      if σ = ρ then (lagrangeTerm c x σ).eval (linearFormVal c x σ) else 0 := by
  rw [lagrangeTerm_eq_nodal]; split_ifs with h
  · subst h; rfl
  · exact Lagrange.eval_nodal_at_node (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩)

/-- At a separating linear form, `P_σ(V_σ) ≠ 0`. -/
theorem eval_lagrangeTerm_self_ne_zero (c : Fin n → K) (x : Fin n → L)
    (hinj : Function.Injective (linearFormVal c x)) (σ : Equiv.Perm (Fin n)) :
    (lagrangeTerm c x σ).eval (linearFormVal c x σ) ≠ 0 := by
  rw [lagrangeTerm_eq_nodal]
  exact Lagrange.eval_nodal_not_at_node fun τ hτ h ↦ (Finset.mem_erase.mp hτ).1 (hinj h).symm

/-- The common denominator `∑_σ P_σ(v)` equals the derivative `h'(v)`. -/
theorem thetaDenom_eq_derivative_permRootPoly (c : Fin n → K) (x : Fin n → L) :
    thetaDenom c x = derivative (permRootPoly c x) := by
  rw [permRootPoly_eq_nodal, Lagrange.derivative_nodal, thetaDenom_def]; rfl

theorem eval_thetaDenom_eq_eval_lagrangeTerm_self (c : Fin n → K) (x : Fin n → L)
    (ρ : Equiv.Perm (Fin n)) :
    (thetaDenom c x).eval (linearFormVal c x ρ) =
      (lagrangeTerm c x ρ).eval (linearFormVal c x ρ) := by
  rw [thetaDenom_eq_derivative_permRootPoly, permRootPoly_eq_nodal,
    Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ ρ), ← lagrangeTerm_eq_nodal]

/-- At a separating linear form, the common denominator `thetaDenom` is nonzero at every `V_ρ`. -/
theorem eval_thetaDenom_ne_zero (c : Fin n → K) (x : Fin n → L)
    (hinj : Function.Injective (linearFormVal c x)) (ρ : Equiv.Perm (Fin n)) :
    (thetaDenom c x).eval (linearFormVal c x ρ) ≠ 0 := by
  rw [eval_thetaDenom_eq_eval_lagrangeTerm_self]; exact eval_lagrangeTerm_self_ne_zero c x hinj ρ

theorem eval_thetaNum_eq_mul_eval_thetaDenom (c : Fin n → K) (x : Fin n → L)
    (s : Fin n) (ρ : Equiv.Perm (Fin n)) :
    (thetaNum c x s).eval (linearFormVal c x ρ) =
      x (ρ s) * (thetaDenom c x).eval (linearFormVal c x ρ) := by
  rw [thetaNum_def, eval_finsetSum, Finset.sum_congr rfl fun σ _ ↦ by
    rw [eval_mul, eval_C, eval_lagrangeTerm_eq]]
  rw [Finset.sum_eq_single ρ
    (fun σ _ hne ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero])
    (fun hm ↦ (hm (Finset.mem_univ ρ)).elim),
    ite_eq_left_iff.mpr (absurd rfl), eval_thetaDenom_eq_eval_lagrangeTerm_self]

/-- Evaluation of the rational function `θ_s` at `V_ρ` recovers `x_{ρ(s)}`. -/
theorem theta_eval_eq (c : Fin n → K) (x : Fin n → L)
    (hinj : Function.Injective (linearFormVal c x)) (s : Fin n) (ρ : Equiv.Perm (Fin n)) :
    (thetaNum c x s).eval (linearFormVal c x ρ) /
        (thetaDenom c x).eval (linearFormVal c x ρ) = x (ρ s) := by
  rw [eval_thetaNum_eq_mul_eval_thetaDenom,
    mul_div_cancel_right₀ _ (eval_thetaDenom_ne_zero c x hinj ρ)]

/-- When `V_σ` are pairwise distinct, `permRootPoly c x` is separable. -/
theorem permRootPoly_separable (c : Fin n → K) (x : Fin n → L)
    (hinj : Function.Injective (linearFormVal c x)) : (permRootPoly c x).Separable := by
  rw [permRootPoly_def]; exact separable_prod_X_sub_C_iff.mpr hinj

theorem eval_permRootPoly_eq_zero_iff (c : Fin n → K) (x : Fin n → L) (v : L) :
    (permRootPoly c x).eval v = 0 ↔ ∃ σ : Equiv.Perm (Fin n), v = linearFormVal c x σ := by
  rw [permRootPoly_def, eval_prod]
  simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, eval_sub, eval_X, eval_C,
    sub_eq_zero]
end LagrangeHurwitz

section SymmetryVietaAndPDeriv
open Polynomial
variable {n : ℕ} {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Formal linear form `∑ i, c_i X_{σ(i)}` in `MvPolynomial (Fin n) K[X]`. -/
noncomputable def formalLinearForm (c : Fin n → K) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial (Fin n) K[X] :=
  ∑ i : Fin n, MvPolynomial.C (C (c i)) * MvPolynomial.X (σ i)
theorem formalLinearForm_def (c : Fin n → K) (σ : Equiv.Perm (Fin n)) :
    formalLinearForm c σ = ∑ i : Fin n, MvPolynomial.C (C (c i)) * MvPolynomial.X (σ i) := by
  rfl
@[simp] theorem rename_formalLinearForm (e σ : Equiv.Perm (Fin n)) (c : Fin n → K) :
    MvPolynomial.rename e (formalLinearForm c σ) = formalLinearForm c (e * σ) := by
  rw [formalLinearForm_def, formalLinearForm_def]; simp [map_sum, Equiv.Perm.mul_apply]

/-- Formal Lagrange factor `∏_{τ ≠ σ} (v - V_τ)` in `MvPolynomial (Fin n) K[X]`. -/
noncomputable def formalLagrangeTerm (c : Fin n → K) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial (Fin n) K[X] :=
  ∏ τ ∈ Finset.univ.erase σ, (MvPolynomial.C X - formalLinearForm c τ)
theorem formalLagrangeTerm_def (c : Fin n → K) (σ : Equiv.Perm (Fin n)) :
    formalLagrangeTerm c σ =
      ∏ τ ∈ Finset.univ.erase σ, (MvPolynomial.C X - formalLinearForm c τ) := by rfl
@[simp] theorem rename_formalLagrangeTerm (e σ : Equiv.Perm (Fin n)) (c : Fin n → K) :
    MvPolynomial.rename e (formalLagrangeTerm c σ) = formalLagrangeTerm c (e * σ) := by
  rw [formalLagrangeTerm_def, map_prod, formalLagrangeTerm_def]
  refine Finset.prod_bij (fun τ _ ↦ e * τ) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_ ?_
  · exact fun τ hτ ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hτ).1 (mul_left_cancel h), Finset.mem_univ _⟩
  · intro τ' hτ'
    refine ⟨e⁻¹ * τ', Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hτ').1 ?_,
      Finset.mem_univ _⟩, mul_inv_cancel_left e τ'⟩
    rw [← h, mul_inv_cancel_left]
  · exact fun τ _ ↦ by simp [map_sub]

/-- Formal product `h(v) = ∏_σ (v - V_σ)` in `MvPolynomial (Fin n) K[X]`. -/
noncomputable def formalH (c : Fin n → K) : MvPolynomial (Fin n) K[X] :=
  ∏ σ : Equiv.Perm (Fin n), (MvPolynomial.C X - formalLinearForm c σ)
theorem formalH_def (c : Fin n → K) :
    formalH c = ∏ σ : Equiv.Perm (Fin n), (MvPolynomial.C X - formalLinearForm c σ) := by rfl
/-- `formalH c` is symmetric in the root variables. -/
theorem formalH_isSymmetric (c : Fin n → K) : (formalH c).IsSymmetric := fun e ↦ by
  rw [formalH_def, map_prod]
  exact Fintype.prod_equiv (Equiv.mulLeft e) _ _ fun σ ↦ by simp [map_sub]

/-- Formal coordinate numerator `∑_σ X_{σ(s)} P_σ(v)` in `MvPolynomial (Fin n) K[X]`. -/
noncomputable def formalThetaNum (c : Fin n → K) (s : Fin n) : MvPolynomial (Fin n) K[X] :=
  ∑ σ : Equiv.Perm (Fin n), MvPolynomial.X (σ s) * formalLagrangeTerm c σ
theorem formalThetaNum_def (c : Fin n → K) (s : Fin n) :
    formalThetaNum c s =
      ∑ σ : Equiv.Perm (Fin n), MvPolynomial.X (σ s) * formalLagrangeTerm c σ := by rfl
/-- `formalThetaNum c s` is symmetric in the root variables. -/
theorem formalThetaNum_isSymmetric (c : Fin n → K) (s : Fin n) :
    (formalThetaNum c s).IsSymmetric := fun e ↦ by
  rw [formalThetaNum_def, map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft e) _ _ fun σ ↦ by simp [Equiv.Perm.mul_apply]

/-- The fiber `W_k` of permutations mapping coordinate index `s` to `k`. -/
def permFiber (s k : Fin n) : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun σ ↦ σ s = k
@[simp] theorem mem_permFiber {s k : Fin n} {σ : Equiv.Perm (Fin n)} :
    σ ∈ permFiber s k ↔ σ s = k := by simp [permFiber]

/-- Fiber decomposition `∑_k X_k ∑_{σ ∈ W_k} P_σ` of the formal numerator `formalThetaNum`. -/
theorem formalThetaNum_eq_sum_fiber (c : Fin n → K) (s : Fin n) :
    formalThetaNum c s =
      ∑ k : Fin n, MvPolynomial.X k * ∑ σ ∈ permFiber s k, formalLagrangeTerm c σ := by
  rw [formalThetaNum_def]
  have hpart : (Finset.univ : Finset (Equiv.Perm (Fin n))) = Finset.univ.biUnion (permFiber s) := by
    ext σ; simp
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ hσ ↦ by rw [mem_permFiber.mp hσ]
  · exact fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun σ hi hj ↦
      hij ((mem_permFiber.mp hi).symm.trans (mem_permFiber.mp hj))

/-- Permuting variables by `e` sends `∑_{σ ∈ W_k} P_σ` to `∑_{σ ∈ W_{e(k)}} P_σ`. -/
theorem rename_sum_permFiber (e : Equiv.Perm (Fin n)) (c : Fin n → K) (s k : Fin n) :
    MvPolynomial.rename e (∑ σ ∈ permFiber s k, formalLagrangeTerm c σ) =
      ∑ σ ∈ permFiber s (e k), formalLagrangeTerm c σ := by
  rw [map_sum]
  refine Finset.sum_bij (fun σ _ ↦ e * σ) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_ ?_
  · exact fun σ hσ ↦ by rw [mem_permFiber, Equiv.Perm.mul_apply, mem_permFiber.mp hσ]
  · intro τ hτ
    refine ⟨e⁻¹ * τ, mem_permFiber.mpr ?_, mul_inv_cancel_left e τ⟩
    rw [Equiv.Perm.mul_apply, mem_permFiber.mp hτ]; exact Equiv.symm_apply_apply e k
  · exact fun σ _ ↦ rename_formalLagrangeTerm e σ c

private noncomputable def vietaInput (n : ℕ) (f : K[X]) : Fin n → K[X] :=
  fun i ↦ C ((-1) ^ (i.1 + 1) * f.coeff (n - (i.1 + 1)) / f.leadingCoeff)

private theorem eval_esymmAlgEquiv_symm_map_eq (f : K[X]) (hf : f ≠ 0) (x : Fin n → L)
    (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
    (P : MvPolynomial (Fin n) K[X]) (hP : P.IsSymmetric) :
    (MvPolynomial.eval (vietaInput n f)
      ((MvPolynomial.esymmAlgEquiv (Fin n) K[X] (Fintype.card_fin n)).symm ⟨P, hP⟩)).map
        (algebraMap K L) =
      MvPolynomial.eval₂ (mapRingHom (algebraMap K L)) (fun i ↦ C (x i)) P := by
  let φ : K[X] →+* L[X] := mapRingHom (algebraMap K L)
  let Q := (MvPolynomial.esymmAlgEquiv (Fin n) K[X] (Fintype.card_fin n)).symm ⟨P, hP⟩
  let g : Fin n → MvPolynomial (Fin n) K[X] := fun i ↦ MvPolynomial.esymm (Fin n) K[X] (i.1 + 1)
  have hP_eq : P = MvPolynomial.eval₂ MvPolynomial.C g Q := by
    have he := congrArg Subtype.val
      ((MvPolynomial.esymmAlgEquiv (Fin n) K[X] (Fintype.card_fin n)).apply_symm_apply ⟨P, hP⟩)
    rw [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply, MvPolynomial.aeval_def,
      MvPolynomial.algebraMap_eq] at he; exact he.symm
  have hQ_lhs : φ (MvPolynomial.eval (vietaInput n f) Q) =
      MvPolynomial.eval₂ φ (φ ∘ vietaInput n f) Q := by
    have h := MvPolynomial.hom_eval₂ Q (RingHom.id K[X]) φ (vietaInput n f)
    rwa [MvPolynomial.eval₂_id, RingHom.comp_id] at h
  let ψ : MvPolynomial (Fin n) K[X] →+* L[X] := MvPolynomial.eval₂Hom φ (fun i ↦ C (x i))
  have hQ_rhs : MvPolynomial.eval₂ φ (fun i ↦ C (x i)) P = MvPolynomial.eval₂ φ (ψ ∘ g) Q := by
    conv_lhs => rw [hP_eq]
    change ψ (MvPolynomial.eval₂ MvPolynomial.C g Q) = _
    rw [MvPolynomial.hom_eval₂, (show ψ.comp MvPolynomial.C = φ by ext r <;> simp [ψ])]; rfl
  have hlc : (f.map (algebraMap K L)).leadingCoeff = algebraMap K L f.leadingCoeff :=
    leadingCoeff_map_of_injective (algebraMap K L).injective _
  have hlc_ne : algebraMap K L f.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr (leadingCoeff_ne_zero.mpr hf)
  have hdeg : (f.map (algebraMap K L)).natDegree = n := by
    rw [hsplit, natDegree_C_mul hlc_ne, natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
    simp
  have hsplitL : (f.map (algebraMap K L)).Splits :=
    hsplit ▸ (Splits.C _).mul (Splits.prod fun _ _ ↦ Splits.X_sub_C _)
  have hroots : (f.map (algebraMap K L)).roots = Finset.univ.val.map x := by
    have hprod : (∏ i : Fin n, (X - C (x i))) =
        ((Finset.univ.val.map x).map (fun r ↦ X - C r)).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    rw [hsplit, roots_C_mul _ hlc_ne, hprod, roots_multiset_prod_X_sub_C]
  have heq_fn : φ ∘ vietaInput n f = ψ ∘ g := by
    funext i
    have hvieta := coeff_eq_esymm_roots_of_splits hsplitL (show
      n - (i.1 + 1) ≤ (f.map (algebraMap K L)).natDegree by rw [hdeg]; exact Nat.sub_le n _)
    rw [show (f.map (algebraMap K L)).natDegree - (n - (i.1 + 1)) = i.1 + 1 by rw [hdeg]; omega,
      hlc, hroots] at hvieta
    have hcoeff_eq : algebraMap K L ((-1) ^ (i.1 + 1) * f.coeff (n - (i.1 + 1)) / f.leadingCoeff) =
        (Finset.univ.val.map x).esymm (i.1 + 1) := by
      simp only [map_div₀, map_mul, map_pow, map_neg, map_one, ← coeff_map, hvieta]
      have hsign : (-1 : L) ^ (i.1 + 1) * (-1) ^ (i.1 + 1) = 1 := by
        rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
      rw [mul_comm (algebraMap K L f.leadingCoeff) ((-1 : L) ^ _), ← mul_assoc, ← mul_assoc,
        hsign, one_mul, mul_div_cancel_left₀ _ hlc_ne]
    have hpsi : ψ (g i) = C ((Finset.univ.val.map x).esymm (i.1 + 1)) := by
      simp only [ψ, g, MvPolynomial.coe_eval₂Hom, MvPolynomial.esymm, MvPolynomial.eval₂_sum,
        MvPolynomial.eval₂_prod, MvPolynomial.eval₂_X, Finset.esymm_map_val, ← map_prod C,
        ← map_sum C]
    rw [Function.comp_apply, Function.comp_apply, hpsi, vietaInput]
    change φ (C _) = _; simp only [φ, coe_mapRingHom, map_C, hcoeff_eq]
  change φ (MvPolynomial.eval (vietaInput n f) Q) = _; rw [hQ_lhs, hQ_rhs, heq_fn]

/-- Explicit `K[X]` polynomial descending `permRootPoly c x` via `esymmAlgEquiv` and Vieta. -/
noncomputable def permRootBasePoly (c : Fin n → K) (f : K[X]) : K[X] :=
  MvPolynomial.eval (vietaInput n f)
    ((MvPolynomial.esymmAlgEquiv (Fin n) K[X] (Fintype.card_fin n)).symm
      ⟨formalH c, formalH_isSymmetric c⟩)
/-- Explicit `K[X]` polynomial descending `thetaDenom c x`, defined as `permRootBasePoly'`. -/
noncomputable def thetaDenomBase (c : Fin n → K) (f : K[X]) : K[X] :=
  derivative (permRootBasePoly c f)
theorem thetaDenomBase_def (c : Fin n → K) (f : K[X]) :
    thetaDenomBase c f = derivative (permRootBasePoly c f) := by rfl
/-- Explicit `K[X]` polynomial descending `thetaNum c x s` via `esymmAlgEquiv` and Vieta. -/
noncomputable def thetaNumBase (c : Fin n → K) (f : K[X]) (s : Fin n) : K[X] :=
  MvPolynomial.eval (vietaInput n f)
    ((MvPolynomial.esymmAlgEquiv (Fin n) K[X] (Fintype.card_fin n)).symm
      ⟨formalThetaNum c s, formalThetaNum_isSymmetric c s⟩)

private theorem eval₂_formalLinearForm (c : Fin n → K) (x : Fin n → L) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.eval₂ (mapRingHom (algebraMap K L)) (fun i ↦ C (x i))
        (formalLinearForm c σ) = C (linearFormVal c x σ) := by
  rw [formalLinearForm_def, linearFormVal_apply, MvPolynomial.eval₂_sum]
  simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
    coe_mapRingHom, map_C, ← C_mul, ← map_sum C]
private theorem eval₂_formalLagrangeTerm (c : Fin n → K) (x : Fin n → L)
    (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.eval₂ (mapRingHom (algebraMap K L)) (fun i ↦ C (x i))
        (formalLagrangeTerm c σ) = lagrangeTerm c x σ := by
  rw [formalLagrangeTerm_def, lagrangeTerm_def, MvPolynomial.eval₂_prod]
  simp [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_C, eval₂_formalLinearForm]

section BasePolyDescent
variable (c : Fin n → K) (f : K[X]) (hf : f ≠ 0) (x : Fin n → L)
  (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
include hf hsplit

/-- `permRootBasePoly c f` maps to `permRootPoly c x` over `L`. -/
theorem permRootBasePoly_map : (permRootBasePoly c f).map (algebraMap K L) = permRootPoly c x := by
  rw [permRootBasePoly, eval_esymmAlgEquiv_symm_map_eq f hf x hsplit _ (formalH_isSymmetric c),
    formalH_def, permRootPoly_def, MvPolynomial.eval₂_prod]
  simp [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_C, eval₂_formalLinearForm]
/-- `thetaDenomBase c f` maps to `thetaDenom c x` over `L`. -/
theorem thetaDenomBase_map : (thetaDenomBase c f).map (algebraMap K L) = thetaDenom c x := by
  rw [thetaDenomBase_def, ← derivative_map, permRootBasePoly_map c f hf x hsplit,
    thetaDenom_eq_derivative_permRootPoly]
/-- `thetaNumBase c f s` maps to `thetaNum c x s` over `L`. -/
theorem thetaNumBase_map (s : Fin n) :
    (thetaNumBase c f s).map (algebraMap K L) = thetaNum c x s := by
  rw [thetaNumBase, eval_esymmAlgEquiv_symm_map_eq f hf x hsplit _ (formalThetaNum_isSymmetric c s),
    formalThetaNum_def, thetaNum_def, MvPolynomial.eval₂_sum]
  simp [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, eval₂_formalLagrangeTerm]
theorem aeval_permRootBasePoly (v : L) :
    aeval v (permRootBasePoly c f) = (permRootPoly c x).eval v := by
  rw [aeval_def, eval₂_eq_eval_map, permRootBasePoly_map c f hf x hsplit]
theorem aeval_thetaDenomBase (v : L) :
    aeval v (thetaDenomBase c f) = (thetaDenom c x).eval v := by
  rw [aeval_def, eval₂_eq_eval_map, thetaDenomBase_map c f hf x hsplit]
theorem aeval_thetaNumBase (s : Fin n) (v : L) :
    aeval v (thetaNumBase c f s) = (thetaNum c x s).eval v := by
  rw [aeval_def, eval₂_eq_eval_map, thetaNumBase_map c f hf x hsplit]
/-- `permRootBasePoly c f` is monic whenever `f` splits with indexed roots `x` over `L`. -/
theorem permRootBasePoly_monic : (permRootBasePoly c f).Monic := by
  rw [← monic_map_iff (f := algebraMap K L), permRootBasePoly_map c f hf x hsplit, permRootPoly_def]
  exact monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
/-- `permRootBasePoly c f` is nonzero whenever `f` splits with indexed roots `x` over `L`. -/
theorem permRootBasePoly_ne_zero : permRootBasePoly c f ≠ 0 :=
  (permRootBasePoly_monic c f hf x hsplit).ne_zero
/-- `permRootBasePoly c f` has degree `(n)!`. -/
theorem permRootBasePoly_natDegree : (permRootBasePoly c f).natDegree = Nat.factorial n := by
  rw [← natDegree_map (algebraMap K L), permRootBasePoly_map c f hf x hsplit, permRootPoly_def,
    natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Fintype.card_perm, Fintype.card_fin]
/-- When the permuted linear forms `V_σ` are pairwise distinct, `permRootBasePoly c f` is
separable. -/
theorem permRootBasePoly_separable (hinj : Function.Injective (linearFormVal c x)) :
    (permRootBasePoly c f).Separable := by
  rw [← separable_map (algebraMap K L), permRootBasePoly_map c f hf x hsplit]
  exact permRootPoly_separable c x hinj
/-- For injective `linearFormVal c x`, `thetaDenomBase c f` does not vanish at any `V_ρ`. -/
theorem aeval_thetaDenomBase_ne_zero (hinj : Function.Injective (linearFormVal c x))
    (ρ : Equiv.Perm (Fin n)) : aeval (linearFormVal c x ρ) (thetaDenomBase c f) ≠ 0 := by
  rw [aeval_thetaDenomBase c f hf x hsplit]; exact eval_thetaDenom_ne_zero c x hinj ρ
/-- Evaluating `thetaNumBase c f s / thetaDenomBase c f` at `V_ρ` recovers `x (ρ s)`. -/
theorem aeval_thetaNumBase_div_eq (hinj : Function.Injective (linearFormVal c x))
    (s : Fin n) (ρ : Equiv.Perm (Fin n)) :
    aeval (linearFormVal c x ρ) (thetaNumBase c f s) /
        aeval (linearFormVal c x ρ) (thetaDenomBase c f) = x (ρ s) := by
  rw [aeval_thetaNumBase c f hf x hsplit, aeval_thetaDenomBase c f hf x hsplit]
  exact theta_eval_eq c x hinj s ρ
end BasePolyDescent

private theorem pderiv_finset_prod {R σ ι : Type*} [CommRing R] [DecidableEq ι]
    (s : σ) (t : Finset ι) (g : ι → MvPolynomial σ R) :
    MvPolynomial.pderiv s (∏ i ∈ t, g i) =
      ∑ i ∈ t, MvPolynomial.pderiv s (g i) * ∏ j ∈ t.erase i, g j := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    refine congrArg (MvPolynomial.pderiv s (g a) * ∏ j ∈ t, g j + ·)
      (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hne : a ≠ i := (ne_of_mem_of_not_mem hi ha).symm
    have ha' : a ∉ t.erase i := fun h ↦ ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert ha']; ring

/-- Formal linear form in the coefficient variables `c_0, ..., c_{n-1}` over `L[X]`. -/
noncomputable def formalCoeffLinearForm (x : Fin n → L) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial (Fin n) L[X] :=
  ∑ i : Fin n, MvPolynomial.C (C (x (σ i))) * MvPolynomial.X i
/-- Formal product `h` with the coefficients `c_0, ..., c_{n-1}` as independent variables. -/
noncomputable def formalHCoeff (x : Fin n → L) : MvPolynomial (Fin n) L[X] :=
  ∏ σ : Equiv.Perm (Fin n), (MvPolynomial.C X - formalCoeffLinearForm x σ)
/-- Formal Lagrange factor with the coefficients `c_0, ..., c_{n-1}` as variables. -/
noncomputable def formalLagrangeCoeff (x : Fin n → L) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial (Fin n) L[X] :=
  ∏ τ ∈ Finset.univ.erase σ, (MvPolynomial.C X - formalCoeffLinearForm x τ)
/-- Formal coordinate numerator with the coefficients `c_0, ..., c_{n-1}` as variables. -/
noncomputable def formalThetaNumCoeff (x : Fin n → L) (s : Fin n) : MvPolynomial (Fin n) L[X] :=
  ∑ σ : Equiv.Perm (Fin n), MvPolynomial.C (C (x (σ s))) * formalLagrangeCoeff x σ

@[simp] theorem pderiv_formalCoeffLinearForm (x : Fin n → L) (σ : Equiv.Perm (Fin n)) (s : Fin n) :
    MvPolynomial.pderiv s (formalCoeffLinearForm x σ) = MvPolynomial.C (C (x (σ s))) := by
  rw [formalCoeffLinearForm, map_sum]; simp [MvPolynomial.pderiv_X, Pi.single_apply]

/-- Partial-derivative identity for the formal permutation polynomial: differentiating
`formalHCoeff x` partially with respect to coefficient variable `c_s` yields
`-formalThetaNumCoeff x s`. -/
theorem pderiv_formalHCoeff (x : Fin n → L) (s : Fin n) :
    MvPolynomial.pderiv s (formalHCoeff x) = -formalThetaNumCoeff x s := by
  rw [formalHCoeff, pderiv_finset_prod, formalThetaNumCoeff, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_sub, MvPolynomial.pderiv_C, zero_sub, pderiv_formalCoeffLinearForm]
  simp only [formalLagrangeCoeff, neg_mul]

private theorem eval_formalCoeffLinearForm (c : Fin n → K) (x : Fin n → L)
    (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.eval (fun i ↦ C (algebraMap K L (c i))) (formalCoeffLinearForm x σ) =
      C (linearFormVal c x σ) := by
  rw [formalCoeffLinearForm, linearFormVal_apply, map_sum, map_sum C]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
theorem eval_formalHCoeff (c : Fin n → K) (x : Fin n → L) :
    MvPolynomial.eval (fun i ↦ C (algebraMap K L (c i))) (formalHCoeff x) = permRootPoly c x := by
  rw [formalHCoeff, permRootPoly_def, map_prod]; simp [eval_formalCoeffLinearForm]
theorem eval_formalThetaNumCoeff (c : Fin n → K) (x : Fin n → L) (s : Fin n) :
    MvPolynomial.eval (fun i ↦ C (algebraMap K L (c i))) (formalThetaNumCoeff x s) =
      thetaNum c x s := by
  rw [formalThetaNumCoeff, thetaNum_def, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, formalLagrangeCoeff, lagrangeTerm_def, map_prod]
  simp [eval_formalCoeffLinearForm]
/-- Evaluating `∂h/∂c_s` at the chosen coefficients `c` yields `-thetaNum c x s`. -/
theorem eval_pderiv_formalHCoeff (c : Fin n → K) (x : Fin n → L) (s : Fin n) :
    MvPolynomial.eval (fun i ↦ C (algebraMap K L (c i)))
        (MvPolynomial.pderiv s (formalHCoeff x)) = -thetaNum c x s := by
  rw [pderiv_formalHCoeff, map_neg, eval_formalThetaNumCoeff]
end SymmetryVietaAndPDeriv

section SectionFour
open Polynomial
variable {n : ℕ} {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Over an intermediate field `M`, `minpoly M v` divides `(minpoly K v).map (algebraMap K M)`. -/
theorem minpoly_intermediateField_dvd_map (M : IntermediateField K L) (v : L) :
    minpoly M v ∣ (minpoly K v).map (algebraMap K M) := minpoly.dvd_map_of_isScalarTower K M v

theorem aeval_minpoly_eq_zero_of_intermediateField (M : IntermediateField K L) {v v' : L}
    (hv' : aeval v' (minpoly M v) = 0) : aeval v' (minpoly K v) = 0 := by
  obtain ⟨q, hq⟩ := minpoly_intermediateField_dvd_map M v
  have h := congrArg (aeval v') hq
  rw [aeval_map_algebraMap, map_mul, hv', zero_mul] at h; exact h

section ReprPoly
variable [FiniteDimensional K L] (v : L) (hv : IntermediateField.adjoin K {v} = ⊤)
include hv

/-- For any primitive element `v` of a finite extension `L / K`, every `y : L` is uniquely of
the form `F(v)` for `F : K[X]` with `F.degree < (minpoly K v).degree`. -/
theorem existsUnique_poly_lt_degree_aeval (y : L) :
    ∃! F : K[X], F.degree < (minpoly K v).degree ∧ aeval v F = y := by
  have hint : IsIntegral K v := Algebra.IsIntegral.isIntegral v
  let pb := PowerBasis.ofAdjoinSimpleEqTop hint hv
  obtain ⟨F, hFdeg, hy⟩ := pb.exists_eq_aeval y
  rw [PowerBasis.ofAdjoinSimpleEqTop_gen hint hv] at hy
  have hF_lt : F.degree < (minpoly K v).degree := by
    rw [degree_eq_natDegree (minpoly.ne_zero hint)]
    by_cases hF0 : F = 0
    · rw [hF0, degree_zero]; exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hF0]; exact WithBot.coe_lt_coe.mpr (by simpa [pb] using hFdeg)
  refine ⟨F, ⟨hF_lt, hy.symm⟩, fun G ⟨hG_lt, hGy⟩ ↦ ?_⟩; by_contra hne
  exact (degree_le_of_dvd (minpoly.dvd K v (by rw [map_sub, hGy, ← hy, sub_self]))
    (sub_ne_zero.mpr hne)).not_gt ((degree_sub_le G F).trans_lt (max_lt hG_lt hF_lt))

/-- Equivalent `natDegree < [L : K]` uniqueness formulation of polynomial representation. -/
theorem existsUnique_poly_lt_finrank_aeval (y : L) :
    ∃! F : K[X], F.natDegree < Module.finrank K L ∧ aeval v F = y := by
  have hint : IsIntegral K v := Algebra.IsIntegral.isIntegral v
  let pb := PowerBasis.ofAdjoinSimpleEqTop hint hv
  have hrank : Module.finrank K L = (minpoly K v).natDegree := by
    rw [pb.finrank, PowerBasis.ofAdjoinSimpleEqTop_dim hint hv]
  have hpos : 0 < (minpoly K v).natDegree :=
    PowerBasis.ofAdjoinSimpleEqTop_dim hint hv ▸ pb.dim_pos
  have hdeg_iff : ∀ F : K[X], F.degree < (minpoly K v).degree ↔ F.natDegree < Module.finrank K L :=
    fun F ↦ by
      rw [hrank, degree_eq_natDegree (minpoly.ne_zero hint)]
      by_cases hF0 : F = 0 <;> simp [hF0, hpos, degree_eq_natDegree]
  obtain ⟨F, ⟨hF1, hF2⟩, huniq⟩ := existsUnique_poly_lt_degree_aeval v hv y
  exact ⟨F, ⟨(hdeg_iff F).mp hF1, hF2⟩, fun G ⟨hG1, hG2⟩ ↦ huniq G ⟨(hdeg_iff G).mpr hG1, hG2⟩⟩

/-- Canonical polynomial `F : K[X]` of degree `< (minpoly K v).degree` representing `y : L`. -/
noncomputable def reprPoly (y : L) : K[X] :=
  Classical.choose (existsUnique_poly_lt_degree_aeval v hv y).exists
theorem reprPoly_degree_lt (y : L) : (reprPoly v hv y).degree < (minpoly K v).degree :=
  (Classical.choose_spec (existsUnique_poly_lt_degree_aeval v hv y).exists).1
theorem reprPoly_aeval (y : L) : aeval v (reprPoly v hv y) = y :=
  (Classical.choose_spec (existsUnique_poly_lt_degree_aeval v hv y).exists).2
theorem reprPoly_natDegree_lt (y : L) : (reprPoly v hv y).natDegree < Module.finrank K L := by
  have hint : IsIntegral K v := Algebra.IsIntegral.isIntegral v
  let pb := PowerBasis.ofAdjoinSimpleEqTop hint hv
  rw [pb.finrank, PowerBasis.ofAdjoinSimpleEqTop_dim hint hv]
  have hlt := reprPoly_degree_lt v hv y
  rw [degree_eq_natDegree (minpoly.ne_zero hint)] at hlt
  by_cases h0 : reprPoly v hv y = 0
  · rw [h0, natDegree_zero, ← PowerBasis.ofAdjoinSimpleEqTop_dim hint hv]; exact pb.dim_pos
  · rw [degree_eq_natDegree h0] at hlt; exact WithBot.coe_lt_coe.mp hlt
theorem reprPoly_eq_of_degree_lt {y : L} {F : K[X]} (hdeg : F.degree < (minpoly K v).degree)
    (heval : aeval v F = y) : reprPoly v hv y = F :=
  (existsUnique_poly_lt_degree_aeval v hv y).unique
    ⟨reprPoly_degree_lt v hv y, reprPoly_aeval v hv y⟩ ⟨hdeg, heval⟩
theorem reprPoly_eq_of_natDegree_lt {y : L} {F : K[X]} (hdeg : F.natDegree < Module.finrank K L)
    (heval : aeval v F = y) : reprPoly v hv y = F :=
  (existsUnique_poly_lt_finrank_aeval v hv y).unique
    ⟨reprPoly_natDegree_lt v hv y, reprPoly_aeval v hv y⟩ ⟨hdeg, heval⟩
end ReprPoly

section PermReprPoly
variable [FiniteDimensional K L] (c : Fin n → K) (x : Fin n → L)
  (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤)

/-- The representing polynomial `F_p ∈ K[X]` of degree `< [L : K]` satisfying `F_p(V₁) = V_p`. -/
noncomputable def permReprPoly (p : Equiv.Perm (Fin n)) : K[X] :=
  reprPoly (baseLinearForm c x) hv (linearFormVal c x p)
theorem permReprPoly_def (p : Equiv.Perm (Fin n)) :
    permReprPoly c x hv p = reprPoly (baseLinearForm c x) hv (linearFormVal c x p) := by rfl
theorem permReprPoly_degree_lt (p : Equiv.Perm (Fin n)) :
    (permReprPoly c x hv p).degree < (minpoly K (baseLinearForm c x)).degree :=
  reprPoly_degree_lt _ hv _
theorem permReprPoly_natDegree_lt (p : Equiv.Perm (Fin n)) :
    (permReprPoly c x hv p).natDegree < Module.finrank K L := reprPoly_natDegree_lt _ hv _
theorem permReprPoly_aeval (p : Equiv.Perm (Fin n)) :
    aeval (baseLinearForm c x) (permReprPoly c x hv p) = linearFormVal c x p :=
  reprPoly_aeval _ hv _
theorem permReprPoly_eq_of_degree_lt {p : Equiv.Perm (Fin n)} {F : K[X]}
    (hdeg : F.degree < (minpoly K (baseLinearForm c x)).degree)
    (heval : aeval (baseLinearForm c x) F = linearFormVal c x p) : permReprPoly c x hv p = F :=
  reprPoly_eq_of_degree_lt _ hv hdeg heval
end PermReprPoly

/-- Numerator polynomial of `φ_p(v) = ∑ s, c_s θ_{p(s)}(v)` over `K[X]`. -/
noncomputable def phiNumPoly (c : Fin n → K) (numBase : Fin n → K[X])
    (p : Equiv.Perm (Fin n)) : K[X] := ∑ s : Fin n, C (c s) * numBase (p s)
theorem phiNumPoly_def (c : Fin n → K) (numBase : Fin n → K[X]) :
    phiNumPoly c numBase = fun p ↦ ∑ s : Fin n, C (c s) * numBase (p s) := by rfl
@[simp] theorem phiNumPoly_apply (c : Fin n → K) (numBase : Fin n → K[X])
    (p : Equiv.Perm (Fin n)) :
    phiNumPoly c numBase p = ∑ s : Fin n, C (c s) * numBase (p s) := by rfl

/-- Lemma I of Galois' *Mémoire* (zero form): any `P : K[X]` vanishing at `v` vanishes at every
root `v'` of `minpoly K v`. -/
theorem lemma_one_aeval_eq_zero {P : K[X]} {v v' : L}
    (hv : aeval v P = 0) (hv' : aeval v' (minpoly K v) = 0) : aeval v' P = 0 := by
  obtain ⟨q, hq⟩ := minpoly.dvd K v hv; rw [hq, map_mul, hv', zero_mul]

/-- Lemma I of Galois' *Mémoire* (equality form): two polynomials in `K[X]` taking equal values
at `v` agree at every root `v'` of `minpoly K v`. -/
theorem lemma_one_aeval_eq {P Q : K[X]} {v v' : L}
    (hv : aeval v P = aeval v Q) (hv' : aeval v' (minpoly K v) = 0) :
    aeval v' P = aeval v' Q := by
  apply sub_eq_zero.mp; rw [← map_sub]
  exact lemma_one_aeval_eq_zero (by rw [map_sub, hv, sub_self]) hv'

/-- Lemma I of Galois' *Mémoire* (rational form): if `P(v) = Q(v) * D(v)` and `D(v') ≠ 0` at a
root `v'` of `minpoly K v`, then `P(v') / D(v') = Q(v')`. -/
theorem lemma_one_rational_eq {P Q D : K[X]} {v v' : L}
    (hv : aeval v P = aeval v Q * aeval v D) (hv' : aeval v' (minpoly K v) = 0)
    (hD : aeval v' D ≠ 0) : aeval v' P / aeval v' D = aeval v' Q := by
  have heq : aeval v' P = aeval v' (Q * D) :=
    lemma_one_aeval_eq (by simpa [map_mul] using hv) hv'
  rw [heq, map_mul, mul_div_cancel_right₀ _ hD]

section SplitRoots
variable (c : Fin n → K) (f : K[X]) (hf : f ≠ 0) (x : Fin n → L)
  (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
include hf hsplit

/-- The base linear form `V₁ = baseLinearForm c x` generates `L` over `K` whenever the roots `x`
generate `L` over `K` and `V_σ` are pairwise distinct. -/
theorem adjoin_baseLinearForm_eq_top (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hinj : Function.Injective (linearFormVal c x)) :
    IntermediateField.adjoin K {baseLinearForm c x} = ⊤ := by
  refine le_antisymm le_top ?_; rw [← hgen, IntermediateField.adjoin_le_iff]
  rintro _ ⟨s, rfl⟩
  have hθ := aeval_thetaNumBase_div_eq c f hf x hsplit hinj s 1
  rw [← baseLinearForm_eq, Equiv.Perm.one_apply] at hθ; rw [← hθ]
  exact div_mem
    (IntermediateField.algebra_adjoin_le_adjoin K _ (aeval_mem_adjoin_singleton K _))
    (IntermediateField.algebra_adjoin_le_adjoin K _ (aeval_mem_adjoin_singleton K _))
/-- Specialization of `adjoin_baseLinearForm_eq_top` using `Polynomial.IsSplittingField K L f`. -/
theorem adjoin_baseLinearForm_eq_top_of_isSplittingField [IsSplittingField K L f]
    (hinj : Function.Injective (linearFormVal c x)) :
    IntermediateField.adjoin K {baseLinearForm c x} = ⊤ := by
  refine adjoin_baseLinearForm_eq_top c f hf x hsplit ?_ hinj; refine le_antisymm le_top ?_
  have hsub : Algebra.adjoin K (f.rootSet L) ≤
      (IntermediateField.adjoin K (Set.range x)).toSubalgebra := by
    refine Algebra.adjoin_le fun r hr ↦ ?_
    have hroot : (f.map (algebraMap K L)).eval r = 0 := by
      have h' := (mem_rootSet'.mp hr).2; rwa [aeval_def, eval₂_eq_eval_map] at h'
    rw [hsplit, eval_mul, eval_C, eval_prod] at hroot
    have hlc : algebraMap K L f.leadingCoeff ≠ 0 :=
      (map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr
        (leadingCoeff_ne_zero.mpr hf)
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hroot).resolve_left hlc)
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
    exact IntermediateField.subset_adjoin K (Set.range x) ⟨i, hi.symm⟩
  rw [IsSplittingField.adjoin_rootSet L f] at hsub; exact fun y _ ↦ hsub trivial
/-- The base linear form `V₁ = baseLinearForm c x` is integral over `K`. -/
theorem isIntegral_baseLinearForm : IsIntegral K (baseLinearForm c x) := by
  refine IsAlgebraic.isIntegral ⟨permRootBasePoly c f, permRootBasePoly_ne_zero c f hf x hsplit, ?_⟩
  rw [aeval_permRootBasePoly c f hf x hsplit, baseLinearForm_eq, permRootPoly_def, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp only [eval_sub, eval_X, eval_C, sub_self])
/-- The `K`-subalgebra generated by `baseLinearForm c x` equals `⊤` when `x` generates `L` and
the permuted linear forms `V_σ` are pairwise distinct. -/
theorem algebra_adjoin_baseLinearForm_eq_top (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hinj : Function.Injective (linearFormVal c x)) :
    Algebra.adjoin K {baseLinearForm c x} = ⊤ :=
  (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
    (isIntegral_baseLinearForm c f hf x hsplit).isAlgebraic).mp
    (adjoin_baseLinearForm_eq_top c f hf x hsplit hgen hinj)
/-- The minimal polynomial `minpoly K V₁` divides the `K[X]` polynomial `permRootBasePoly c f`. -/
theorem minpoly_dvd_permRootBasePoly : minpoly K (baseLinearForm c x) ∣ permRootBasePoly c f := by
  refine minpoly.dvd K (baseLinearForm c x) ?_
  rw [aeval_permRootBasePoly c f hf x hsplit, baseLinearForm_eq, permRootPoly_def, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp only [eval_sub, eval_X, eval_C, sub_self])
/-- Every root of `minpoly K V₁` in `L` is of the form `V_q` for some `q : Equiv.Perm (Fin n)`. -/
theorem exists_perm_eq_of_aeval_minpoly_eq_zero {v : L}
    (hv : aeval v (minpoly K (baseLinearForm c x)) = 0) :
    ∃ q : Equiv.Perm (Fin n), v = linearFormVal c x q := by
  obtain ⟨r, hr⟩ := minpoly_dvd_permRootBasePoly c f hf x hsplit
  have heval : (permRootPoly c x).eval v = 0 := by
    rw [← aeval_permRootBasePoly c f hf x hsplit, hr, map_mul, hv, zero_mul]
  exact (eval_permRootPoly_eq_zero_iff c x v).mp heval
/-- Every root in `L` of `minpoly M V₁` over an intermediate field `M` is some `V_q`. -/
theorem exists_perm_eq_of_aeval_intermediateField_minpoly_eq_zero (M : IntermediateField K L)
    {v : L} (hv : aeval v (minpoly M (baseLinearForm c x)) = 0) :
    ∃ q : Equiv.Perm (Fin n), v = linearFormVal c x q :=
  exists_perm_eq_of_aeval_minpoly_eq_zero c f hf x hsplit
    (aeval_minpoly_eq_zero_of_intermediateField M hv)
/-- The minimal polynomial `minpoly K V₁` splits over `L`. -/
theorem minpoly_baseLinearForm_splits :
    ((minpoly K (baseLinearForm c x)).map (algebraMap K L)).Splits := by
  have hdvd : (minpoly K (baseLinearForm c x)).map (algebraMap K L) ∣ permRootPoly c x := by
    rw [← permRootBasePoly_map c f hf x hsplit]
    exact map_dvd _ (minpoly_dvd_permRootBasePoly c f hf x hsplit)
  rw [permRootPoly_def] at hdvd
  exact (Splits.prod fun _ _ ↦ Splits.X_sub_C _).of_dvd
    (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _).ne_zero hdvd
/-- The minimal polynomial `minpoly K V₁` is separable when `linearFormVal c x` is injective. -/
theorem minpoly_baseLinearForm_separable (hinj : Function.Injective (linearFormVal c x)) :
    (minpoly K (baseLinearForm c x)).Separable :=
  (permRootBasePoly_separable c f hf x hsplit hinj).of_dvd
    (minpoly_dvd_permRootBasePoly c f hf x hsplit)
/-- Rational-function evaluation `φ_p(V_q) = V_{q * p}` in cleared-denominator form for all
permutations `p, q : Equiv.Perm (Fin n)`. -/
theorem aeval_phiNumPoly_eq (p q : Equiv.Perm (Fin n)) :
    aeval (linearFormVal c x q) (phiNumPoly c (thetaNumBase c f) p) =
      linearFormVal c x (q * p) * aeval (linearFormVal c x q) (thetaDenomBase c f) := by
  simp only [phiNumPoly_apply, map_sum, map_mul, aeval_C,
    aeval_thetaNumBase c f hf x hsplit, eval_thetaNum_eq_mul_eval_thetaDenom,
    aeval_thetaDenomBase c f hf x hsplit, ← mul_assoc]
  rw [← Finset.sum_mul]; congr 1
/-- Quotient evaluation of `phiNumPoly c (thetaNumBase c f) p` divided by `thetaDenomBase c f`
at `V_q` equals `V_{q * p}` whenever `linearFormVal c x` is injective. -/
theorem aeval_phiNumPoly_div_eq (hinj : Function.Injective (linearFormVal c x))
    (p q : Equiv.Perm (Fin n)) :
    aeval (linearFormVal c x q) (phiNumPoly c (thetaNumBase c f) p) /
        aeval (linearFormVal c x q) (thetaDenomBase c f) = linearFormVal c x (q * p) := by
  rw [aeval_phiNumPoly_eq c f hf x hsplit,
    mul_div_cancel_right₀ _ (aeval_thetaDenomBase_ne_zero c f hf x hsplit hinj q)]
/-- Coordinate recovery `V_q = ∑ s, c_s θ_s(V_q)` using the rational coordinate functions
`θ_s` evaluated at `V_q`. -/
theorem linearFormVal_eq_sum_thetaBase (hinj : Function.Injective (linearFormVal c x))
    (q : Equiv.Perm (Fin n)) :
    linearFormVal c x q = ∑ s : Fin n, algebraMap K L (c s) *
      (aeval (linearFormVal c x q) (thetaNumBase c f s) /
        aeval (linearFormVal c x q) (thetaDenomBase c f)) :=
  Finset.sum_congr rfl fun s _ ↦ by rw [aeval_thetaNumBase_div_eq c f hf x hsplit hinj s q]
/-- Cleared-denominator Lemma I relation for `F_p` and `φ_p` at any root `v'` of `minpoly K V₁`. -/
theorem aeval_permReprPoly_mul_thetaDenomBase_eq [FiniteDimensional K L]
    (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤) (p : Equiv.Perm (Fin n)) {v' : L}
    (hv' : aeval v' (minpoly K (baseLinearForm c x)) = 0) :
    aeval v' (permReprPoly c x hv p) * aeval v' (thetaDenomBase c f) =
      aeval v' (phiNumPoly c (thetaNumBase c f) p) := by
  have h1 := aeval_phiNumPoly_eq c f hf x hsplit p 1
  rw [← baseLinearForm_eq, one_mul, ← permReprPoly_aeval c x hv p] at h1
  have hlem := lemma_one_aeval_eq (P := phiNumPoly c (thetaNumBase c f) p)
    (Q := permReprPoly c x hv p * thetaDenomBase c f) (by simpa [map_mul] using h1) hv'
  rw [map_mul] at hlem; exact hlem.symm
/-- Permutation composition identity (`F_p(V_q) = V_{q * p}`): for any `q` such that `V_q` is
a root of `minpoly K V₁`, evaluating `permReprPoly c x hv p` at `V_q` yields `V_{q * p}`. -/
theorem permReprPoly_aeval_root_minpoly [FiniteDimensional K L]
    (hinj : Function.Injective (linearFormVal c x))
    (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤) (p q : Equiv.Perm (Fin n))
    (hq : aeval (linearFormVal c x q) (minpoly K (baseLinearForm c x)) = 0) :
    aeval (linearFormVal c x q) (permReprPoly c x hv p) = linearFormVal c x (q * p) := by
  have hmul := aeval_permReprPoly_mul_thetaDenomBase_eq c f hf x hsplit hv p hq
  rw [aeval_phiNumPoly_eq c f hf x hsplit p q] at hmul
  exact mul_right_cancel₀ (aeval_thetaDenomBase_ne_zero c f hf x hsplit hinj q) hmul
end SplitRoots

/-- Left-multiplication action of the substitution `(p₁ / p₂)` on linear-form values `V_q`:
sending `V_{p₁}` to `V_{p₂}`, and `(1 / p)` sending `V_q` to `V_{p * q}`. -/
def substLinearForm (p₁ p₂ : Equiv.Perm (Fin n)) (c : Fin n → K) (x : Fin n → L)
    (q : Equiv.Perm (Fin n)) : L := linearFormVal c x ((p₂ * p₁⁻¹) * q)
theorem substLinearForm_def (p₁ p₂ : Equiv.Perm (Fin n)) (c : Fin n → K) (x : Fin n → L) :
    substLinearForm p₁ p₂ c x = fun q ↦ linearFormVal c x ((p₂ * p₁⁻¹) * q) := by rfl
@[simp] theorem substLinearForm_apply (p₁ p₂ : Equiv.Perm (Fin n)) (c : Fin n → K) (x : Fin n → L)
    (q : Equiv.Perm (Fin n)) :
    substLinearForm p₁ p₂ c x q = linearFormVal c x ((p₂ * p₁⁻¹) * q) := by rfl
/-- Left-multiplication action of `substLinearForm 1 p` sending `V_q` to `V_{p * q}`. -/
theorem substLinearForm_one_left (p : Equiv.Perm (Fin n)) (c : Fin n → K) (x : Fin n → L)
    (q : Equiv.Perm (Fin n)) : substLinearForm 1 p c x q = linearFormVal c x (p * q) := by simp
/-- Evaluating `substLinearForm p₁ p₂` at `p₁` yields `V_{p₂}`. -/
theorem substLinearForm_self_left (p₁ p₂ : Equiv.Perm (Fin n)) (c : Fin n → K) (x : Fin n → L) :
    substLinearForm p₁ p₂ c x p₁ = linearFormVal c x p₂ := by simp
/-- Right-multiplication invariance of `substLinearForm` on linear-form values. -/
theorem substLinearForm_mul_right (p₁ p₂ r : Equiv.Perm (Fin n)) (c : Fin n → K) (x : Fin n → L)
    (q : Equiv.Perm (Fin n)) :
    substLinearForm (p₁ * r) (p₂ * r) c x q = substLinearForm p₁ p₂ c x q := by
  simp [mul_inv_rev, mul_assoc]
end SectionFour

end Papers.arxiv_2607_20147
