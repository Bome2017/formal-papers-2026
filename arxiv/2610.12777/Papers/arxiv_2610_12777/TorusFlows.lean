module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson Porto, Marcelo Veloso, "On the
   Isotropy Groups of Locally Finite Derivations of Laurent Polynomial Algebras",
   arXiv:2610.12777, https://arxiv.org/abs/2610.12777v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12777.Automorphisms
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic.FinCases

/-!
# Section 4: Isotropy Groups and Flows on Algebraic Tori

Formalization of Section 4 of Anderson Porto and Marcelo Veloso, *"On the Isotropy Groups of
Locally Finite Derivations of Laurent Polynomial Algebras"* (`arXiv:2610.12777`, 2026-10-08):

1. **Torus evaluation & faithfulness**: `torusEval` and `eq_of_forall_torusEval_eq` over any
   infinite field `k`.
2. **Torus automorphisms & contravariance**: `torusMap`, `torusMapEquiv`,
   `torusEval_apply_eq_torusEval_torusMap` (`F_ρ^* = ρ`), `torusMap_mul`
   (`F_{ρ₁ ∘ ρ₂} = F_{ρ₂} ∘ F_{ρ₁}`), and the group isomorphism `ρ ↦ F_{ρ⁻¹}` (`torusMapInvHom`,
   `torusMapInvMulEquiv`).
3. **Diagonal flow, ODE, analyticity, linear extension, and pullback**: over `[RCLike 𝕜]`
   (covering `ℝ` and `ℂ`), `torusFlow`, `hasDerivAt_torusFlow`, `deriv_torusFlow`,
   `analyticAt_torusFlow`, `linearDiagonalFlow`, `torusFlowPullback`, and
   `torusEval_torusFlowPullback`.
4. **Isotropy–flow equivalence (`prop:flow-isotropy`)**: `prop_flow_isotropy` plus explicit
   `ℝ`/`ℂ` specializations `prop_flow_isotropy_real` and `prop_flow_isotropy_complex`.
5. **First integrals & constant subalgebra (`prop:first-integrals`)**:
   `monomial_constant_along_torusFlow_tfae`, `laurent_constant_along_torusFlow_iff`,
   `constantSubalgebra_toSubmodule_eq_span`, `constantSubalgebraLinearEquivFinsupp`,
   `constantSubalgebraMonomialBasis`, `constantSubalgebra_eq_adjoin_basis`,
   `constantSubalgebraEquivLaurent`, `prop_first_integrals`, and the `s = 0` / `r = n` case
   (`constantSubalgebraEquivFieldOfKernelBot`, `weightKernel_eq_bot_of_linearIndependent_rat`,
   `commute_torusFlow_eq_diagonal_of_linearIndependent_rat`).
6. **Domain witnesses** over `ℝ` (`μ = (1, 2)`) and `ℂ` (`μ = (1, i)`).

## Main declarations

- `Papers.arxiv_2610_12777.torusEval`, `Papers.arxiv_2610_12777.eq_of_forall_torusEval_eq`,
  `Papers.arxiv_2610_12777.torusMap`, `Papers.arxiv_2610_12777.torusMapEquiv`,
  `Papers.arxiv_2610_12777.torusMapInvHom`, `Papers.arxiv_2610_12777.torusMapInvMulEquiv`:
  torus evaluation, faithfulness over infinite fields, contravariant torus automorphisms, and
  covariant group isomorphism `ρ ↦ F_{ρ⁻¹}`.
- `Papers.arxiv_2610_12777.torusFlow`, `Papers.arxiv_2610_12777.hasDerivAt_torusFlow`,
  `Papers.arxiv_2610_12777.analyticAt_torusFlow`, `Papers.arxiv_2610_12777.linearDiagonalFlow`,
  `Papers.arxiv_2610_12777.torusFlowPullback`,
  `Papers.arxiv_2610_12777.torusEval_torusFlowPullback`: diagonal exponential flow on `(𝕜ˣ)^n`,
  its ODE, analyticity, linear extension, and coordinate-ring pullback.
- `Papers.arxiv_2610_12777.prop_flow_isotropy`,
  `Papers.arxiv_2610_12777.prop_flow_isotropy_real`,
  `Papers.arxiv_2610_12777.prop_flow_isotropy_complex`: four-way equivalence between derivation
  isotropy, `μᵀ M_ρ = μᵀ`, pullback commutation, and torus flow commutation.
- `Papers.arxiv_2610_12777.monomial_constant_along_torusFlow_tfae`,
  `Papers.arxiv_2610_12777.laurent_constant_along_torusFlow_iff`,
  `Papers.arxiv_2610_12777.constantSubalgebraEquivLaurent`,
  `Papers.arxiv_2610_12777.prop_first_integrals`,
  `Papers.arxiv_2610_12777.constantSubalgebraEquivFieldOfKernelBot`: monomial first integrals,
  direct-sum and Laurent-algebra structure of `A_n^{D_μ}`, and the `s = 0` / `r = n` case.

## Source correspondence

- `Iso-LFD-Laurent.tex` (`arXiv:2610.12777`), Section 4:
  - Flow setup (`lines 611–641`): `torusEval`, `expUnit`, `torusFlow`, `hasDerivAt_torusFlow`,
    `deriv_torusFlow`, `analyticAt_torusFlow`, `linearDiagonalFlow`, `torusFlowPullback`,
    `torusMap`, `torusMapEquiv`, `torusEval_apply_eq_torusEval_torusMap`,
    `torusEval_torusFlowPullback`.
  - Proposition `\label{prop:flow-isotropy}` (`lines 643–727`): `eq_of_forall_torusEval_eq`,
    `torusMap_mul`, `torusMapInvHom`, `torusMapInvMulEquiv`, `prop_flow_isotropy`,
    `prop_flow_isotropy_real`, `prop_flow_isotropy_complex`.
  - Proposition `\label{prop:first-integrals}` & remarks (`lines 731–771`):
    `monomial_constant_along_torusFlow_tfae`, `laurent_constant_along_torusFlow_iff`,
    `constantSubalgebra_toSubmodule_eq_ker`, `constantSubalgebra_toSubmodule_eq_span`,
    `constantSubalgebraLinearEquivFinsupp`, `constantSubalgebraMonomialBasis`,
    `constantSubalgebra_eq_adjoin_basis`, `constantSubalgebraEquivLaurent`,
    `prop_first_integrals`, `constantSubalgebraEquivFieldOfKernelBot`,
    `weightKernel_eq_bot_of_linearIndependent_rat`,
    `commute_torusFlow_eq_diagonal_of_linearIndependent_rat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_12777

open AddMonoidAlgebra
open scoped Matrix

/-! ### 4.1 Algebraic torus evaluation and coordinate-ring faithfulness -/

section TorusEvaluation

/-- Evaluation of a Laurent polynomial in `A_n = AddMonoidAlgebra k (Fin n → ℤ)` at a point
`z : Fin n → kˣ` of the split algebraic torus `(kˣ)^n`. -/
noncomputable def torusEval {k : Type*} [CommRing k] {n : ℕ} (z : Fin n → kˣ) :
    AddMonoidAlgebra k (Fin n → ℤ) →ₐ[k] k :=
  AddMonoidAlgebra.lift k k (Fin n → ℤ)
    { toFun := fun α ↦ (scalePow z (Multiplicative.toAdd α) : k)
      map_one' := by rw [toAdd_one, scalePow_zero, Units.val_one]
      map_mul' := fun α β ↦ by rw [toAdd_mul, scalePow_add, Units.val_mul] }

/-- Definitional unfolding of `torusEval`. -/
theorem torusEval_def {k : Type*} [CommRing k] {n : ℕ} (z : Fin n → kˣ) :
    torusEval z =
      AddMonoidAlgebra.lift k k (Fin n → ℤ)
        { toFun := fun α ↦ (scalePow z (Multiplicative.toAdd α) : k)
          map_one' := by rw [toAdd_one, scalePow_zero, Units.val_one]
          map_mul' := fun α β ↦ by rw [toAdd_mul, scalePow_add, Units.val_mul] } := by rfl

@[simp, grind =]
theorem torusEval_single {k : Type*} [CommRing k] {n : ℕ} (z : Fin n → kˣ)
    (α : Fin n → ℤ) (c : k) : torusEval z (single α c) = c * (scalePow z α : k) := by
  rw [torusEval_def, AddMonoidAlgebra.lift_single]; simp [smul_eq_mul]

@[simp, grind =]
theorem torusEval_laurentX {k : Type*} [CommRing k] {n : ℕ} (z : Fin n → kˣ) (i : Fin n) :
    torusEval z (laurentX k i) = (z i : k) := by
  rw [laurentX_def, torusEval_single, scalePow_pi_single, one_mul]

private lemma scalePow_cons_of_nonneg {k : Type*} [CommRing k] {n : ℕ}
    (t : kˣ) (z' : Fin n → kˣ) (α : Fin (n + 1) → ℤ) (h0 : 0 ≤ α 0) :
    (scalePow (Fin.cons t z') α : k) =
      (scalePow z' (fun i : Fin n ↦ α i.succ) : k) * (t : k) ^ (α 0).toNat := by
  rw [scalePow_def, scalePow_def, Fin.prod_univ_succ, Units.val_mul, mul_comm]
  simp only [Fin.cons_zero, Fin.cons_succ]
  congr 1
  conv_lhs => rw [← Int.toNat_of_nonneg h0]
  rw [zpow_natCast, Units.val_pow_eq_pow_val]

private lemma units_range_infinite {k : Type*} [Field k] [Infinite k] :
    Set.Infinite (Set.range (fun t : kˣ ↦ (t : k))) := by
  have hsub : Set.univ \ ({0} : Set k) ⊆ Set.range (fun t : kˣ ↦ (t : k)) :=
    fun x hx ↦ ⟨Units.mk0 x hx.2, rfl⟩
  exact ((Set.infinite_univ (α := k)).sdiff (Set.finite_singleton 0)).mono hsub

private lemma coeff_finset_sum {k ι α : Type*} [CommRing k]
    (s : Finset ι) (g : ι → AddMonoidAlgebra k α) (a : α) :
    (∑ i ∈ s, g i).coeff a = ∑ i ∈ s, (g i).coeff a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, coeff_add,
      Finsupp.add_apply, ih]

/-- Over an infinite field `k`, a Laurent polynomial vanishing at every point of the algebraic
torus `(kˣ)^n` is identically zero. -/
theorem eq_zero_of_forall_torusEval_eq_zero {k : Type*} [Field k] [Infinite k] :
    ∀ {n : ℕ} {f : AddMonoidAlgebra k (Fin n → ℤ)},
      (∀ z : Fin n → kˣ, torusEval z f = 0) → f = 0
  | 0, f, hf => by
    have hsingle : f = single (0 : Fin 0 → ℤ) (f.coeff 0) :=
      AddMonoidAlgebra.ext (Finsupp.ext fun α ↦ by rw [Subsingleton.elim α 0]; simp)
    have hc : f.coeff 0 = 0 := by
      have h0 := hf Fin.elim0
      rwa [hsingle, torusEval_single, scalePow_zero, Units.val_one, mul_one] at h0
    rw [hsingle, hc, single_zero]
  | n + 1, f, hf => by
    let m : ℕ := f.coeff.support.sup fun α ↦ (-α 0).toNat
    let shift : Fin (n + 1) → ℤ := Pi.single 0 (m : ℤ)
    let g : AddMonoidAlgebra k (Fin (n + 1) → ℤ) := single shift (1 : k) * f
    have hg_eval : ∀ z : Fin (n + 1) → kˣ, torusEval z g = 0 := fun z ↦ by
      rw [map_mul, hf z, mul_zero]
    have hg_sum : g = ∑ β ∈ f.coeff.support, single (shift + β) (f.coeff β) := by
      change single shift (1 : k) * f = _
      conv_lhs => rw [← f.sum_coeff_single, Finsupp.sum]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ ↦ by rw [single_mul_single, one_mul]
    have hg_nonneg : ∀ α ∈ g.coeff.support, 0 ≤ α 0 := by
      intro α hα; rw [Finsupp.mem_support_iff] at hα
      by_contra hlt; push Not at hlt; apply hα
      rw [hg_sum, coeff_finset_sum]
      refine Finset.sum_eq_zero fun β hβ ↦ ?_
      have hne : shift + β ≠ α := fun heq ↦ by
        have h0 := congrFun heq 0
        have hle : (-β 0).toNat ≤ m := Finset.le_sup (f := fun γ ↦ (-γ 0).toNat) hβ
        have hshift0 : shift 0 = (m : ℤ) := by simp [shift]
        rw [Pi.add_apply, hshift0] at h0; omega
      rw [coeff_single, Finsupp.single_eq_of_ne hne.symm]
    have hslice_zero : ∀ d : ℕ,
        (∑ α ∈ g.coeff.support.filter (fun α ↦ (α 0).toNat = d),
          single (fun i : Fin n ↦ α i.succ) (g.coeff α)) = 0 := fun d ↦
      eq_zero_of_forall_torusEval_eq_zero (n := n) fun z' ↦ by
        let P : Polynomial k := ∑ α ∈ g.coeff.support,
          Polynomial.C (g.coeff α * (scalePow z' (fun i : Fin n ↦ α i.succ) : k)) *
            Polynomial.X ^ (α 0).toNat
        have hP_zero : P = 0 := by
          refine Polynomial.eq_zero_of_infinite_isRoot P (units_range_infinite.mono ?_)
          rintro _ ⟨t, rfl⟩
          change Polynomial.evalRingHom (t : k) P = 0
          have h1 : Polynomial.evalRingHom (t : k) P = ∑ α ∈ g.coeff.support,
              g.coeff α * (scalePow z' (fun i : Fin n ↦ α i.succ) : k) *
                (t : k) ^ (α 0).toNat := by
            simp only [P, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
              Polynomial.eval_C, Polynomial.eval_X]
          have h2 : torusEval (Fin.cons t z') g = ∑ α ∈ g.coeff.support,
              g.coeff α * (scalePow z' (fun i : Fin n ↦ α i.succ) : k) *
                (t : k) ^ (α 0).toNat := by
            conv_lhs => rw [← g.sum_coeff_single, Finsupp.sum]
            rw [map_sum]
            exact Finset.sum_congr rfl fun α hα ↦ by
              rw [torusEval_single, scalePow_cons_of_nonneg t z' α (hg_nonneg α hα), mul_assoc]
          rw [h1, ← h2, hg_eval (Fin.cons t z')]
        have hcoeff : Polynomial.lcoeff k d P = 0 := by rw [hP_zero, map_zero]
        have hPcoeff : Polynomial.lcoeff k d P =
            ∑ α ∈ g.coeff.support.filter (fun α ↦ (α 0).toNat = d),
              g.coeff α * (scalePow z' (fun i : Fin n ↦ α i.succ) : k) := by
          simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_filter]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          by_cases h : (α 0).toNat = d
          · simp [h]
          · simp [h, Ne.symm h]
        rw [hPcoeff] at hcoeff; rw [map_sum]; convert hcoeff using 1
        exact Finset.sum_congr rfl fun α _ ↦ by rw [torusEval_single]
    have hg_zero : g = 0 := AddMonoidAlgebra.ext (Finsupp.ext fun α ↦ by
      by_contra hne
      have hα_mem : α ∈ g.coeff.support := Finsupp.mem_support_iff.mpr (by simpa using hne)
      set d := (α 0).toNat
      have hd := congrArg (fun h : AddMonoidAlgebra k (Fin n → ℤ) ↦
        h.coeff (fun i : Fin n ↦ α i.succ)) (hslice_zero d)
      rw [coeff_zero, coeff_finset_sum, Finset.sum_eq_single α] at hd
      · exact hne (by simpa using hd)
      · intro γ hγ hγα
        rw [Finset.mem_filter] at hγ
        have htail : (fun i : Fin n ↦ γ i.succ) ≠ (fun i : Fin n ↦ α i.succ) := fun heq ↦
          hγα (funext (Fin.cases (by
            have hγ0 : ((γ 0).toNat : ℤ) = γ 0 := Int.toNat_of_nonneg (hg_nonneg γ hγ.1)
            have hα0 : ((α 0).toNat : ℤ) = α 0 := Int.toNat_of_nonneg (hg_nonneg α hα_mem)
            rw [← hγ0, ← hα0, hγ.2]) (fun j ↦ congrFun heq j)))
        rw [coeff_single, Finsupp.single_eq_of_ne htail.symm]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨hα_mem, rfl⟩)))
    calc f = single (-shift) (1 : k) * g := by simp [g, ← mul_assoc, single_mul_single, ← one_def]
      _ = 0 := by rw [hg_zero, mul_zero]

/-- Over an infinite field `k`, two Laurent polynomials agreeing at every point of `(kˣ)^n` are
equal. -/
theorem eq_of_forall_torusEval_eq {k : Type*} [Field k] [Infinite k] {n : ℕ}
    {f g : AddMonoidAlgebra k (Fin n → ℤ)}
    (h : ∀ z : Fin n → kˣ, torusEval z f = torusEval z g) : f = g :=
  sub_eq_zero.mp (eq_zero_of_forall_torusEval_eq_zero fun z ↦ by rw [map_sub, h z, sub_self])

/-- Over an infinite field `k`, coordinate-ring evaluation on `(kˣ)^n` is injective. -/
theorem torusEval_injective {k : Type*} [Field k] [Infinite k] {n : ℕ} :
    Function.Injective
      (fun (f : AddMonoidAlgebra k (Fin n → ℤ)) (z : Fin n → kˣ) ↦ torusEval z f) :=
  fun _ _ h ↦ eq_of_forall_torusEval_eq (fun z ↦ congrFun h z)

end TorusEvaluation

/-! ### 4.2 Torus automorphisms `F_ρ`, pullback compatibility, and contravariance -/

section TorusAutomorphisms

variable {k : Type*} [Field k] {n : ℕ}

/-- The algebraic torus automorphism `F_ρ(z) = (λ_1 z^{m_1}, ..., λ_n z^{m_n})` associated to an
automorphism `ρ ∈ Aut_k(A_n)` acting by `ρ(x_i) = λ_i x^{m_i}`. -/
noncomputable def torusMap
    (ρ : AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ))
    (z : Fin n → kˣ) : Fin n → kˣ :=
  fun i ↦
    laurentAutScale k (Fin n) ρ i * scalePow z ((laurentAutMatrixHom k (Fin n) ρ).val.col i)

/-- Definitional unfolding of `torusMap`. -/
theorem torusMap_def
    (ρ : AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ)) :
    torusMap ρ = fun z i ↦
      laurentAutScale k (Fin n) ρ i * scalePow z ((laurentAutMatrixHom k (Fin n) ρ).val.col i) :=
  by rfl

@[simp, grind =]
theorem torusMap_apply
    (ρ : AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ))
    (z : Fin n → kˣ) (i : Fin n) :
    torusMap ρ z i =
      laurentAutScale k (Fin n) ρ i * scalePow z ((laurentAutMatrixHom k (Fin n) ρ).val.col i) :=
  by rfl

/-- Identification `F_ρ(z) = laurentAutScale ρ * pullbackScale M_ρ z`. -/
theorem torusMap_eq_mul_pullbackScale
    (ρ : AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ))
    (z : Fin n → kˣ) :
    torusMap ρ z =
      laurentAutScale k (Fin n) ρ * pullbackScale (laurentAutMatrixHom k (Fin n) ρ).val z := by
  ext i
  rw [torusMap_apply, Pi.mul_apply, scalePow_def, pullbackScale_def]
  rfl

/-- Explicit evaluation of `torusMap` on `laurentAut scale M`. -/
theorem torusMap_laurentAut (scale : Fin n → kˣ) (M : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (z : Fin n → kˣ) (i : Fin n) :
    torusMap (laurentAut scale M) z i = scale i * scalePow z (M.val.col i) := by
  rw [torusMap_apply, laurentAutScale_laurentAut, laurentAutMatrixHom_laurentAut]

/-- Pullback compatibility `F_ρ^* = ρ`: evaluating `ρ f` at `z ∈ (kˣ)^n` equals evaluating `f`
at `F_ρ(z)`. -/
theorem torusEval_apply_eq_torusEval_torusMap
    (ρ : AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ))
    (z : Fin n → kˣ) (f : AddMonoidAlgebra k (Fin n → ℤ)) :
    torusEval z (ρ f) = torusEval (torusMap ρ z) f := by
  have hρ := eq_laurentAut_scale_matrix k (Fin n) ρ
  induction f using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add α c f _ _ ih =>
    rw [map_add, map_add, map_add, ih]
    congr 1
    conv_lhs => rw [hρ, laurentAut_single]
    rw [smul_single, smul_eq_mul, mul_one, torusEval_single, torusEval_single,
      torusMap_eq_mul_pullbackScale, ← scalePow_mul_eq_pullbackScale, Units.val_mul, mul_assoc]

@[simp]
theorem torusMap_one (z : Fin n → kˣ) :
    torusMap (1 : AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ)) z = z := by
  have h1 : (1 : AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ)) =
      laurentAut (1 : Fin n → kˣ) (1 : Matrix.GeneralLinearGroup (Fin n) ℤ) :=
    laurentAut_one.symm
  rw [h1, torusMap_eq_mul_pullbackScale, laurentAutScale_laurentAut,
    laurentAutMatrixHom_laurentAut, Units.val_one, pullbackScale_one, one_mul]

/-- Contravariance of the torus morphism correspondence: `F_{ρ₁ ∘ ρ₂} = F_{ρ₂} ∘ F_{ρ₁}`. -/
theorem torusMap_mul
    (ρ₁ ρ₂ : AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ))
    (z : Fin n → kˣ) :
    torusMap (ρ₁ * ρ₂) z = torusMap ρ₂ (torusMap ρ₁ z) := by
  have hρ₁ := eq_laurentAut_scale_matrix k (Fin n) ρ₁
  have hρ₂ := eq_laurentAut_scale_matrix k (Fin n) ρ₂
  have hmul : ρ₁ * ρ₂ =
      laurentAut (laurentAutScale k (Fin n) ρ₂ *
        pullbackScale (laurentAutMatrixHom k (Fin n) ρ₂).val (laurentAutScale k (Fin n) ρ₁))
        (laurentAutMatrixHom k (Fin n) ρ₁ * laurentAutMatrixHom k (Fin n) ρ₂) := by
    conv_lhs => rw [hρ₁, hρ₂, laurentAut_mul]
  rw [hmul, torusMap_eq_mul_pullbackScale, laurentAutScale_laurentAut,
    laurentAutMatrixHom_laurentAut, Units.val_mul, ← pullbackScale_mul, mul_assoc,
    ← pullbackScale_mul_right, torusMap_eq_mul_pullbackScale, torusMap_eq_mul_pullbackScale]

/-- `F_ρ` bundled as an algebraic permutation `Equiv.Perm (Fin n → kˣ)`. -/
noncomputable def torusMapEquiv
    (ρ : AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ)) :
    Equiv.Perm (Fin n → kˣ) where
  toFun := torusMap ρ
  invFun := torusMap ρ⁻¹
  left_inv z := by rw [← torusMap_mul, mul_inv_cancel, torusMap_one]
  right_inv z := by rw [← torusMap_mul, inv_mul_cancel, torusMap_one]

@[simp, grind =]
theorem torusMapEquiv_apply
    (ρ : AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ))
    (z : Fin n → kˣ) : torusMapEquiv ρ z = torusMap ρ z := by rfl

@[simp]
theorem torusMapEquiv_symm
    (ρ : AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ)) :
    (torusMapEquiv ρ).symm = torusMapEquiv ρ⁻¹ := by rfl

/-- Over an infinite field `k`, `F_{ρ₁} = F_{ρ₂} ↔ ρ₁ = ρ₂`. -/
theorem torusMap_eq_iff [Infinite k]
    {ρ₁ ρ₂ : AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ)} :
    torusMap ρ₁ = torusMap ρ₂ ↔ ρ₁ = ρ₂ := by
  refine ⟨fun h ↦ AlgEquiv.ext fun f ↦ eq_of_forall_torusEval_eq fun z ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [torusEval_apply_eq_torusEval_torusMap, torusEval_apply_eq_torusEval_torusMap, h]

end TorusAutomorphisms

section TorusAutomorphismsHom

/-- Covariant homomorphism `ρ ↦ F_{ρ⁻¹}` from `Aut_k(A_n)` into `Equiv.Perm (Fin n → kˣ)`. -/
noncomputable def torusMapInvHom (k : Type*) (n : ℕ) [Field k] :
    (AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ)) →*
      Equiv.Perm (Fin n → kˣ) where
  toFun ρ := torusMapEquiv ρ⁻¹
  map_one' := Equiv.ext fun z ↦ by
    rw [Equiv.Perm.one_apply, inv_one, torusMapEquiv_apply, torusMap_one]
  map_mul' ρ₁ ρ₂ := Equiv.ext fun z ↦ by
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, torusMapEquiv_apply, mul_inv_rev,
      torusMap_mul]

@[simp]
theorem torusMapInvHom_apply {k : Type*} {n : ℕ} [Field k]
    (ρ : AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ))
    (z : Fin n → kˣ) : torusMapInvHom k n ρ z = torusMap ρ⁻¹ z := by rfl

/-- Over an infinite field `k`, `ρ ↦ F_{ρ⁻¹}` is injective. -/
theorem torusMapInvHom_injective {k : Type*} {n : ℕ} [Field k] [Infinite k] :
    Function.Injective (torusMapInvHom k n) :=
  fun _ _ h ↦ inv_injective
    (torusMap_eq_iff.mp (funext fun z ↦ congrFun (congrArg DFunLike.coe h) z))

/-- Over an infinite field `k`, `ρ ↦ F_{ρ⁻¹}` gives a group isomorphism from `Aut_k(A_n)` onto
the subgroup of algebraic automorphisms of `(kˣ)^n`. -/
noncomputable def torusMapInvMulEquiv (k : Type*) (n : ℕ) [Field k] [Infinite k] :
    (AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ)) ≃*
      (torusMapInvHom k n).range :=
  MulEquiv.ofBijective (torusMapInvHom k n).rangeRestrict
    ⟨fun _ _ h ↦ torusMapInvHom_injective (congrArg Subtype.val h),
      (torusMapInvHom k n).rangeRestrict_surjective⟩

end TorusAutomorphismsHom

/-! ### 4.3 Diagonal flow `Φ_t`, ODE, analyticity, linear extension, and pullback `Φ_t^*` -/

section DiagonalFlow

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The exponential `NormedSpace.exp a` bundled as a unit in `𝕜ˣ` for `𝕜 = ℝ` or `ℂ`. -/
noncomputable def expUnit (a : 𝕜) : 𝕜ˣ where
  val := NormedSpace.exp a
  inv := NormedSpace.exp (-a)
  val_inv := by rw [← NormedSpace.exp_add, add_neg_cancel, NormedSpace.exp_zero]
  inv_val := by rw [← NormedSpace.exp_add, neg_add_cancel, NormedSpace.exp_zero]

@[simp, grind =]
theorem coe_expUnit (a : 𝕜) : (expUnit a : 𝕜) = NormedSpace.exp a := by rfl

@[simp, grind =]
theorem expUnit_zero : expUnit (0 : 𝕜) = 1 :=
  Units.ext (by simp [NormedSpace.exp_zero])

@[simp, grind =]
theorem expUnit_add (a b : 𝕜) : expUnit (a + b) = expUnit a * expUnit b :=
  Units.ext (by simp [NormedSpace.exp_add])

@[simp, grind =]
theorem expUnit_neg (a : 𝕜) : expUnit (-a) = (expUnit a)⁻¹ :=
  Units.ext (by rfl)

private noncomputable def expUnitHom : Multiplicative 𝕜 →* 𝕜ˣ where
  toFun a := expUnit (Multiplicative.toAdd a)
  map_one' := by simp
  map_mul' a b := by simp

@[simp]
theorem expUnit_zpow (a : 𝕜) (m : ℤ) : expUnit a ^ m = expUnit ((m : 𝕜) * a) := by
  simpa [expUnitHom, zsmul_eq_mul] using
    ((expUnitHom (𝕜 := 𝕜)).map_zpow (Multiplicative.ofAdd a) m).symm

/-- Real specialization `(expUnit a : ℝ) = Real.exp a`. -/
theorem coe_expUnit_real (a : ℝ) : (expUnit a : ℝ) = Real.exp a := by
  rw [coe_expUnit, Real.exp_eq_exp_ℝ]

/-- Complex specialization `(expUnit a : ℂ) = Complex.exp a`. -/
theorem coe_expUnit_complex (a : ℂ) : (expUnit a : ℂ) = Complex.exp a := by
  rw [coe_expUnit, Complex.exp_eq_exp_ℂ]

/-- Diagonal exponential flow `Φ_t(z) = (e^{μ_1 t} z_1, ..., e^{μ_n t} z_n)` on `(𝕜ˣ)^n`
associated to the weighted Euler derivation `D_μ`. -/
noncomputable def torusFlow (μ : Fin n → 𝕜) (t : 𝕜) (z : Fin n → 𝕜ˣ) : Fin n → 𝕜ˣ :=
  fun i ↦ expUnit (μ i * t) * z i

/-- Definitional unfolding of `torusFlow`. -/
theorem torusFlow_def (μ : Fin n → 𝕜) (t : 𝕜) :
    torusFlow μ t = fun z i ↦ expUnit (μ i * t) * z i := by rfl

@[simp, grind =]
theorem torusFlow_apply (μ : Fin n → 𝕜) (t : 𝕜) (z : Fin n → 𝕜ˣ) (i : Fin n) :
    torusFlow μ t z i = expUnit (μ i * t) * z i := by rfl

@[simp, grind =]
theorem torusFlow_zero (μ : Fin n → 𝕜) (z : Fin n → 𝕜ˣ) : torusFlow μ 0 z = z := by ext i; simp

/-- One-parameter flow group law `Φ_{s + t}(z) = Φ_s(Φ_t(z))`. -/
theorem torusFlow_add (μ : Fin n → 𝕜) (s t : 𝕜) (z : Fin n → 𝕜ˣ) :
    torusFlow μ (s + t) z = torusFlow μ s (torusFlow μ t z) := by ext i; simp [mul_add, mul_assoc]

/-- For each fixed `t ∈ 𝕜`, `Φ_t` is an algebraic automorphism (permutation) of `(𝕜ˣ)^n`. -/
noncomputable def torusFlowEquiv (μ : Fin n → 𝕜) (t : 𝕜) : Equiv.Perm (Fin n → 𝕜ˣ) where
  toFun := torusFlow μ t
  invFun := torusFlow μ (-t)
  left_inv z := by rw [← torusFlow_add, neg_add_cancel, torusFlow_zero]
  right_inv z := by rw [← torusFlow_add, add_neg_cancel, torusFlow_zero]

@[simp, grind =]
theorem torusFlowEquiv_apply (μ : Fin n → 𝕜) (t : 𝕜) (z : Fin n → 𝕜ˣ) :
    torusFlowEquiv μ t z = torusFlow μ t z := by rfl

/-- Real specialization `(Φ_t(z))_i = Real.exp (μ_i * t) * z_i`. -/
theorem coe_torusFlow_real (μ : Fin n → ℝ) (t : ℝ) (z : Fin n → ℝˣ) (i : Fin n) :
    (torusFlow μ t z i : ℝ) = Real.exp (μ i * t) * (z i : ℝ) := by
  rw [torusFlow_apply, Units.val_mul, coe_expUnit_real]

/-- Complex specialization `(Φ_t(z))_i = Complex.exp (μ_i * t) * z_i`. -/
theorem coe_torusFlow_complex (μ : Fin n → ℂ) (t : ℂ) (z : Fin n → ℂˣ) (i : Fin n) :
    (torusFlow μ t z i : ℂ) = Complex.exp (μ i * t) * (z i : ℂ) := by
  rw [torusFlow_apply, Units.val_mul, coe_expUnit_complex]

/-- The diagonal flow `Φ_t` solves `dx_i/dt = μ_i x_i(t)` at every `t ∈ 𝕜` and `z ∈ (𝕜ˣ)^n`. -/
theorem hasDerivAt_torusFlow (μ : Fin n → 𝕜) (z : Fin n → 𝕜ˣ) (i : Fin n) (t : 𝕜) :
    HasDerivAt (fun s : 𝕜 ↦ (torusFlow μ s z i : 𝕜)) (μ i * (torusFlow μ t z i : 𝕜)) t := by
  have h1 : HasDerivAt (fun s : 𝕜 ↦ NormedSpace.exp (μ i * s))
      (μ i * NormedSpace.exp (μ i * t)) t := by
    convert hasDerivAt_exp_smul_const' (μ i) t using 1
    · funext s; simp [smul_eq_mul, mul_comm]
    · simp [smul_eq_mul, mul_comm]
  convert h1.mul_const (z i : 𝕜) using 1
  · funext s; simp
  · rw [torusFlow_apply, Units.val_mul, coe_expUnit, mul_assoc]

/-- Derivative form `deriv (fun s ↦ (Φ_s z)_i) t = μ_i * (Φ_t z)_i`. -/
theorem deriv_torusFlow (μ : Fin n → 𝕜) (z : Fin n → 𝕜ˣ) (i : Fin n) (t : 𝕜) :
    deriv (fun s : 𝕜 ↦ (torusFlow μ s z i : 𝕜)) t = μ i * (torusFlow μ t z i : 𝕜) :=
  (hasDerivAt_torusFlow μ z i t).deriv

/-- Each coordinate `s ↦ (Φ_s(z))_i` of the diagonal flow is analytic in `s ∈ 𝕜`. -/
theorem analyticAt_torusFlow (μ : Fin n → 𝕜) (z : Fin n → 𝕜ˣ) (i : Fin n) (t : 𝕜) :
    AnalyticAt 𝕜 (fun s : 𝕜 ↦ (torusFlow μ s z i : 𝕜)) t := by
  have hexp : AnalyticAt 𝕜 (NormedSpace.exp : 𝕜 → 𝕜) (μ i * t) :=
    NormedSpace.analyticAt_exp_of_mem_ball (μ i * t)
      ((NormedSpace.expSeries_radius_eq_top 𝕜 𝕜).symm ▸ edist_lt_top _ _)
  have hlin : AnalyticAt 𝕜 (fun s : 𝕜 ↦ μ i * s) t := by
    have hsm : AnalyticAt 𝕜 ((fun _ : 𝕜 ↦ μ i) • id) t := analyticAt_const.smul analyticAt_id
    convert hsm using 1; funext s; simp [smul_eq_mul]
  have hsmul : AnalyticAt 𝕜 ((fun s ↦ NormedSpace.exp (μ i * s)) • (fun _ ↦ (z i : 𝕜))) t :=
    (hexp.comp hlin).smul analyticAt_const
  convert hsmul using 1; funext s; simp [smul_eq_mul]

/-- For fixed `t ∈ 𝕜`, the diagonal flow extends to a linear diagonal automorphism of `𝕜^n`. -/
noncomputable def linearDiagonalFlow (μ : Fin n → 𝕜) (t : 𝕜) :
    (Fin n → 𝕜) ≃ₗ[𝕜] (Fin n → 𝕜) where
  toFun w i := NormedSpace.exp (μ i * t) * w i
  invFun w i := NormedSpace.exp (-(μ i * t)) * w i
  map_add' w₁ w₂ := by ext i; simp [mul_add]
  map_smul' c w := by ext i; simp [mul_left_comm]
  left_inv w := by ext i; simp [← mul_assoc, ← NormedSpace.exp_add, NormedSpace.exp_zero]
  right_inv w := by ext i; simp [← mul_assoc, ← NormedSpace.exp_add, NormedSpace.exp_zero]

@[simp, grind =]
theorem linearDiagonalFlow_apply (μ : Fin n → 𝕜) (t : 𝕜) (w : Fin n → 𝕜) (i : Fin n) :
    linearDiagonalFlow μ t w i = NormedSpace.exp (μ i * t) * w i := by rfl

/-- `linearDiagonalFlow μ t` restricts to `torusFlow μ t` on `(𝕜ˣ)^n ⊆ 𝕜^n`. -/
theorem linearDiagonalFlow_extends_torusFlow (μ : Fin n → 𝕜) (t : 𝕜)
    (z : Fin n → 𝕜ˣ) (i : Fin n) :
    linearDiagonalFlow μ t (fun j ↦ (z j : 𝕜)) i = (torusFlow μ t z i : 𝕜) := by simp

/-- Pullback `Φ_t^* : A_n ≃ₐ[𝕜] A_n` of the diagonal flow, sending `x_i ↦ e^{μ_i t} x_i`. -/
noncomputable def torusFlowPullback (μ : Fin n → 𝕜) (t : 𝕜) :
    AddMonoidAlgebra 𝕜 (Fin n → ℤ) ≃ₐ[𝕜] AddMonoidAlgebra 𝕜 (Fin n → ℤ) :=
  laurentAut (fun i ↦ expUnit (μ i * t)) 1

/-- Definitional unfolding of `torusFlowPullback`. -/
theorem torusFlowPullback_def (μ : Fin n → 𝕜) (t : 𝕜) :
    torusFlowPullback μ t = laurentAut (fun i ↦ expUnit (μ i * t)) 1 := by rfl

@[simp, grind =]
theorem torusFlowPullback_laurentX (μ : Fin n → 𝕜) (t : 𝕜) (i : Fin n) :
    torusFlowPullback μ t (laurentX 𝕜 i) = NormedSpace.exp (μ i * t) • laurentX 𝕜 i := by
  rw [torusFlowPullback_def, laurentAut_laurentX, coe_expUnit, laurentX_def]
  congr 2; ext j; simp [Matrix.col, Matrix.one_apply, Pi.single_apply, eq_comm]

private lemma scalePow_expUnit_mul (μ : Fin n → 𝕜) (t : 𝕜) (α : Fin n → ℤ) :
    scalePow (fun i : Fin n ↦ expUnit (μ i * t)) α =
      expUnit ((∑ i : Fin n, μ i * (α i : 𝕜)) * t) := by
  rw [scalePow_def, Finset.prod_congr rfl fun i _ ↦ expUnit_zpow (μ i * t) (α i)]
  have hsum : ∀ (s : Finset (Fin n)) (g : Fin n → 𝕜),
      (∏ i ∈ s, expUnit (g i)) = expUnit (∑ i ∈ s, g i) := by
    intro s g; classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, expUnit_add]
  rw [hsum, Finset.sum_mul]
  exact congrArg expUnit (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Action of `Φ_t^*` on a weighted monomial: `Φ_t^*(c x^α) = (c exp((μ^T α) t)) • x^α`. -/
theorem torusFlowPullback_single (μ : Fin n → 𝕜) (t : 𝕜) (α : Fin n → ℤ) (c : 𝕜) :
    torusFlowPullback μ t (single α c) =
      (c * NormedSpace.exp ((∑ i : Fin n, μ i * (α i : 𝕜)) * t)) • single α 1 := by
  rw [torusFlowPullback_def, laurentAut_single, scalePow_expUnit_mul, coe_expUnit,
    Units.val_one, Matrix.one_mulVec]

/-- Action of `Φ_t^*` on a monic Laurent monomial: `Φ_t^*(x^α) = exp((μ^T α) t) • x^α`. -/
theorem torusFlowPullback_single_one (μ : Fin n → 𝕜) (t : 𝕜) (α : Fin n → ℤ) :
    torusFlowPullback μ t (single α 1) =
      NormedSpace.exp ((∑ i : Fin n, μ i * (α i : 𝕜)) * t) • single α 1 := by
  rw [torusFlowPullback_single, one_mul]

/-- Real specialization of `torusFlowPullback_laurentX`. -/
theorem torusFlowPullback_laurentX_real (μ : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    torusFlowPullback μ t (laurentX ℝ i) = Real.exp (μ i * t) • laurentX ℝ i := by
  rw [torusFlowPullback_laurentX, Real.exp_eq_exp_ℝ]

/-- Complex specialization of `torusFlowPullback_laurentX`. -/
theorem torusFlowPullback_laurentX_complex (μ : Fin n → ℂ) (t : ℂ) (i : Fin n) :
    torusFlowPullback μ t (laurentX ℂ i) = Complex.exp (μ i * t) • laurentX ℂ i := by
  rw [torusFlowPullback_laurentX, Complex.exp_eq_exp_ℂ]

@[simp]
theorem torusFlowPullback_zero (μ : Fin n → 𝕜) : torusFlowPullback μ 0 = 1 := by
  rw [torusFlowPullback_def]
  have hscale : (fun i : Fin n ↦ expUnit (μ i * 0)) = 1 := funext fun i ↦ by simp
  rw [hscale, laurentAut_one]; rfl

/-- Group law for flow pullbacks: `Φ_{s + t}^* = Φ_s^* ∘ Φ_t^*`. -/
theorem torusFlowPullback_add (μ : Fin n → 𝕜) (s t : 𝕜) :
    torusFlowPullback μ (s + t) = torusFlowPullback μ s * torusFlowPullback μ t := by
  rw [torusFlowPullback_def, torusFlowPullback_def, torusFlowPullback_def, laurentAut_mul,
    Units.val_one, pullbackScale_one, mul_one]
  congr 1; ext i; simp [mul_add, mul_comm]

@[simp]
theorem torusMap_torusFlowPullback (μ : Fin n → 𝕜) (t : 𝕜) (z : Fin n → 𝕜ˣ) :
    torusMap (torusFlowPullback μ t) z = torusFlow μ t z := by
  rw [torusFlowPullback_def, torusMap_eq_mul_pullbackScale, laurentAutScale_laurentAut,
    laurentAutMatrixHom_laurentAut, Units.val_one, pullbackScale_one]; rfl

/-- Pullback identity `Φ_t^*(f)(z) = f(Φ_t(z))` on the coordinate ring `A_n`. -/
theorem torusEval_torusFlowPullback (μ : Fin n → 𝕜) (t : 𝕜) (z : Fin n → 𝕜ˣ)
    (f : AddMonoidAlgebra 𝕜 (Fin n → ℤ)) :
    torusEval z (torusFlowPullback μ t f) = torusEval (torusFlow μ t z) f := by
  rw [torusEval_apply_eq_torusEval_torusMap, torusMap_torusFlowPullback]

end DiagonalFlow

/-! ### 4.4 Proposition `prop:flow-isotropy`: isotropy–flow equivalence -/

section FlowIsotropy

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

private lemma eq_of_forall_exp_mul_eq {a b : 𝕜}
    (h : ∀ t : 𝕜, NormedSpace.exp (a * t) = NormedSpace.exp (b * t)) : a = b := by
  have hderiv : ∀ c : 𝕜, HasDerivAt (fun t : 𝕜 ↦ NormedSpace.exp (c * t)) c 0 := fun c ↦ by
    convert hasDerivAt_exp_smul_const' c (0 : 𝕜) using 1
    · funext t; simp [smul_eq_mul, mul_comm]
    · simp [NormedSpace.exp_zero]
  exact (hderiv a).unique ((funext h) ▸ hderiv b)

/-- Derivation isotropy equivalence: `ρ ∈ Aut_{D_μ}(A_n)` if and only if `μ^T M_ρ = μ^T`. -/
theorem mem_isotropySubgroup_iff_vecMul (μ : Fin n → 𝕜)
    (ρ : AddMonoidAlgebra 𝕜 (Fin n → ℤ) ≃ₐ[𝕜] AddMonoidAlgebra 𝕜 (Fin n → ℤ)) :
    ρ ∈ (laurentWeightedEulerDeriv 𝕜 μ).autIsotropySubgroup ↔
      Matrix.vecMul μ ((laurentAutMatrixHom 𝕜 (Fin n) ρ).val.map Int.cast) = μ := by
  conv_lhs => rw [eq_laurentAut_scale_matrix 𝕜 (Fin n) ρ]
  exact laurentAut_mem_autIsotropySubgroup_iff_vecMul 𝕜 _ _ μ

/-- Left-eigenvector and flow-pullback equivalence:
`μ^T M_ρ = μ^T` if and only if `ρ ∘ Φ_t^* = Φ_t^* ∘ ρ` for every `t ∈ 𝕜`. -/
theorem vecMul_eq_iff_commute_torusFlowPullback (μ : Fin n → 𝕜)
    (ρ : AddMonoidAlgebra 𝕜 (Fin n → ℤ) ≃ₐ[𝕜] AddMonoidAlgebra 𝕜 (Fin n → ℤ)) :
    Matrix.vecMul μ ((laurentAutMatrixHom 𝕜 (Fin n) ρ).val.map Int.cast) = μ ↔
      ∀ t : 𝕜, ρ * torusFlowPullback μ t = torusFlowPullback μ t * ρ := by
  set s := laurentAutScale 𝕜 (Fin n) ρ
  set M := laurentAutMatrixHom 𝕜 (Fin n) ρ
  have hρ : ρ = laurentAut s M := eq_laurentAut_scale_matrix 𝕜 (Fin n) ρ
  have hpb_eq : ∀ (t : 𝕜) (i : Fin n),
      pullbackScale M.val (fun j ↦ expUnit (μ j * t)) i =
        expUnit (Matrix.vecMul μ (M.val.map Int.cast) i * t) := fun t i ↦ by
    have hcol : pullbackScale M.val (fun j ↦ expUnit (μ j * t)) i =
        scalePow (fun j ↦ expUnit (μ j * t)) (M.val.col i) := by
      rw [pullbackScale_def, scalePow_def]; rfl
    rw [hcol, scalePow_expUnit_mul]; congr 2
  have hcomm_iff : ∀ t : 𝕜,
      ρ * torusFlowPullback μ t = torusFlowPullback μ t * ρ ↔
        ∀ i : Fin n, NormedSpace.exp (μ i * t) =
          NormedSpace.exp (Matrix.vecMul μ (M.val.map Int.cast) i * t) := fun t ↦ by
    have hL : ρ * torusFlowPullback μ t = laurentAut ((fun i ↦ expUnit (μ i * t)) * s) M := by
      rw [hρ, torusFlowPullback_def, laurentAut_mul, Units.val_one, pullbackScale_one, mul_one]
    have hR : torusFlowPullback μ t * ρ =
        laurentAut (s * pullbackScale M.val (fun i ↦ expUnit (μ i * t))) M := by
      rw [hρ, torusFlowPullback_def, laurentAut_mul, one_mul]
    rw [hL, hR]
    refine ⟨fun heq i ↦ ?_, fun hexp ↦ ?_⟩
    · have hs := congrFun (laurentAut_injective heq).1 i
      simp only [Pi.mul_apply] at hs
      rw [mul_comm (s i)] at hs
      have hunit := mul_right_cancel hs
      rw [hpb_eq t i] at hunit
      exact congrArg Units.val hunit
    · congr 1; ext i
      simp only [Pi.mul_apply, Units.val_mul, coe_expUnit]
      rw [hpb_eq t i, coe_expUnit, hexp i, mul_comm]
  refine ⟨fun hμ t ↦ (hcomm_iff t).mpr fun i ↦ by rw [hμ], fun hcomm ↦ funext fun i ↦ ?_⟩
  exact (eq_of_forall_exp_mul_eq fun t ↦ (hcomm_iff t).mp (hcomm t) i).symm

/-- Flow-pullback and torus-flow commutation equivalence:
`(∀ t, ρ ∘ Φ_t^* = Φ_t^* ∘ ρ) ↔ (∀ t, F_ρ ∘ Φ_t = Φ_t ∘ F_ρ)`. -/
theorem commute_torusFlowPullback_iff_commute_torusFlow (μ : Fin n → 𝕜)
    (ρ : AddMonoidAlgebra 𝕜 (Fin n → ℤ) ≃ₐ[𝕜] AddMonoidAlgebra 𝕜 (Fin n → ℤ)) :
    (∀ t : 𝕜, ρ * torusFlowPullback μ t = torusFlowPullback μ t * ρ) ↔
      (∀ t : 𝕜, torusMap ρ ∘ torusFlow μ t = torusFlow μ t ∘ torusMap ρ) := by
  refine ⟨fun h t ↦ funext fun z ↦ ?_, fun h t ↦ torusMap_eq_iff.mp (funext fun z ↦ ?_)⟩
  · simpa [torusMap_mul, torusMap_torusFlowPullback] using
      (congrArg (fun φ ↦ torusMap φ z) (h t)).symm
  · rw [torusMap_mul, torusMap_mul, torusMap_torusFlowPullback, torusMap_torusFlowPullback]
    exact (congrFun (h t) z).symm

/-- Four-way isotropy–flow equivalence: over `𝕜 = ℝ` or `ℂ`, for any `μ : Fin n → 𝕜` and
`ρ ∈ Aut_𝕜(A_n)`, the following four conditions are equivalent:
1. `ρ ∈ Aut_{D_μ}(A_n)` (`ρ D_μ = D_μ ρ`);
2. `μ^T M_ρ = μ^T`;
3. `ρ ∘ Φ_t^* = Φ_t^* ∘ ρ` for every `t ∈ 𝕜`;
4. `F_ρ ∘ Φ_t = Φ_t ∘ F_ρ` for every `t ∈ 𝕜`. -/
theorem prop_flow_isotropy (μ : Fin n → 𝕜)
    (ρ : AddMonoidAlgebra 𝕜 (Fin n → ℤ) ≃ₐ[𝕜] AddMonoidAlgebra 𝕜 (Fin n → ℤ)) :
    List.TFAE
      [ ρ ∈ (laurentWeightedEulerDeriv 𝕜 μ).autIsotropySubgroup,
        Matrix.vecMul μ ((laurentAutMatrixHom 𝕜 (Fin n) ρ).val.map Int.cast) = μ,
        ∀ t : 𝕜, ρ * torusFlowPullback μ t = torusFlowPullback μ t * ρ,
        ∀ t : 𝕜, torusMap ρ ∘ torusFlow μ t = torusFlow μ t ∘ torusMap ρ ] := by
  tfae_have 1 ↔ 2 := mem_isotropySubgroup_iff_vecMul μ ρ
  tfae_have 2 ↔ 3 := vecMul_eq_iff_commute_torusFlowPullback μ ρ
  tfae_have 3 ↔ 4 := commute_torusFlowPullback_iff_commute_torusFlow μ ρ
  tfae_finish

/-- An automorphism `ρ ∈ Aut_𝕜(A_n)` commutes with `D_μ` if and only if its torus map `F_ρ`
commutes with the diagonal flow `Φ_t` for all `t ∈ 𝕜`. -/
theorem mem_isotropySubgroup_iff_commute_torusFlow (μ : Fin n → 𝕜)
    (ρ : AddMonoidAlgebra 𝕜 (Fin n → ℤ) ≃ₐ[𝕜] AddMonoidAlgebra 𝕜 (Fin n → ℤ)) :
    ρ ∈ (laurentWeightedEulerDeriv 𝕜 μ).autIsotropySubgroup ↔
      ∀ t : 𝕜, torusMap ρ ∘ torusFlow μ t = torusFlow μ t ∘ torusMap ρ :=
  (prop_flow_isotropy μ ρ).out 1 4

private lemma tfae_replace_fourth {P₁ P₂ P₃ P₄ Q₄ : Prop}
    (h : List.TFAE [P₁, P₂, P₃, P₄]) (h4 : P₄ ↔ Q₄) : List.TFAE [P₁, P₂, P₃, Q₄] := by
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 2 ↔ 3 := h.out 2 3
  tfae_have 3 ↔ 4 := (h.out 3 4).trans h4
  tfae_finish

/-- Real specialization of the four-way isotropy–flow equivalence with `Real.exp` explicit. -/
theorem prop_flow_isotropy_real (μ : Fin n → ℝ)
    (ρ : AddMonoidAlgebra ℝ (Fin n → ℤ) ≃ₐ[ℝ] AddMonoidAlgebra ℝ (Fin n → ℤ)) :
    List.TFAE
      [ ρ ∈ (laurentWeightedEulerDeriv ℝ μ).autIsotropySubgroup,
        Matrix.vecMul μ ((laurentAutMatrixHom ℝ (Fin n) ρ).val.map Int.cast) = μ,
        ∀ t : ℝ, ρ * torusFlowPullback μ t = torusFlowPullback μ t * ρ,
        ∀ (t : ℝ) (z : Fin n → ℝˣ) (i : Fin n),
          (torusMap ρ (torusFlow μ t z) i : ℝ) = Real.exp (μ i * t) * (torusMap ρ z i : ℝ) ] :=
  tfae_replace_fourth (prop_flow_isotropy μ ρ)
    ⟨fun h t z i ↦ by
      have htz := congrArg (fun w : Fin n → ℝˣ ↦ (w i : ℝ)) (congrFun (h t) z)
      rwa [Function.comp_apply, Function.comp_apply, coe_torusFlow_real] at htz,
     fun h t ↦ funext fun z ↦ funext fun i ↦ Units.ext (by
      rw [Function.comp_apply, Function.comp_apply, coe_torusFlow_real]; exact h t z i)⟩

/-- Complex specialization of the four-way isotropy–flow equivalence with `Complex.exp`
explicit. -/
theorem prop_flow_isotropy_complex (μ : Fin n → ℂ)
    (ρ : AddMonoidAlgebra ℂ (Fin n → ℤ) ≃ₐ[ℂ] AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    List.TFAE
      [ ρ ∈ (laurentWeightedEulerDeriv ℂ μ).autIsotropySubgroup,
        Matrix.vecMul μ ((laurentAutMatrixHom ℂ (Fin n) ρ).val.map Int.cast) = μ,
        ∀ t : ℂ, ρ * torusFlowPullback μ t = torusFlowPullback μ t * ρ,
        ∀ (t : ℂ) (z : Fin n → ℂˣ) (i : Fin n),
          (torusMap ρ (torusFlow μ t z) i : ℂ) =
            Complex.exp (μ i * t) * (torusMap ρ z i : ℂ) ] :=
  tfae_replace_fourth (prop_flow_isotropy μ ρ)
    ⟨fun h t z i ↦ by
      have htz := congrArg (fun w : Fin n → ℂˣ ↦ (w i : ℂ)) (congrFun (h t) z)
      rwa [Function.comp_apply, Function.comp_apply, coe_torusFlow_complex] at htz,
     fun h t ↦ funext fun z ↦ funext fun i ↦ Units.ext (by
      rw [Function.comp_apply, Function.comp_apply, coe_torusFlow_complex]; exact h t z i)⟩

end FlowIsotropy

/-! ### 4.5 Proposition `prop:first-integrals` and characteristic-zero / `r = n` structure -/

section FirstIntegralsFlow

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- Flow invariance of a Laurent monomial `x^ℓ`: `x^ℓ` is constant along every trajectory of
`Φ_t` iff `Φ_t^*(x^ℓ) = x^ℓ` for all `t ∈ 𝕜`, iff `ℓ ∈ L_μ`. -/
theorem monomial_constant_along_torusFlow_tfae (μ : Fin n → 𝕜) (ℓ : Fin n → ℤ) :
    List.TFAE
      [ ∀ (t : 𝕜) (z : Fin n → 𝕜ˣ),
          torusEval (torusFlow μ t z) (single ℓ (1 : 𝕜)) = torusEval z (single ℓ 1),
        ∀ t : 𝕜, torusFlowPullback μ t (single ℓ (1 : 𝕜)) = single ℓ 1,
        ℓ ∈ laurentWeightKernel 𝕜 μ ] := by
  tfae_have 1 ↔ 2 :=
    ⟨fun h t ↦ eq_of_forall_torusEval_eq fun z ↦ by rw [torusEval_torusFlowPullback, h t z],
     fun h t z ↦ by rw [← torusEval_torusFlowPullback, h t]⟩
  tfae_have 2 ↔ 3 := by
    rw [mem_laurentWeightKernel_iff]
    refine ⟨fun h ↦ eq_of_forall_exp_mul_eq (b := 0) fun t ↦ ?_, fun h t ↦ ?_⟩
    · have ht := congrArg (fun f : AddMonoidAlgebra 𝕜 (Fin n → ℤ) ↦ f.coeff ℓ) (h t)
      rw [torusFlowPullback_single_one, coeff_smul, coeff_single, Finsupp.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one] at ht
      rw [ht, zero_mul, NormedSpace.exp_zero]
    · rw [torusFlowPullback_single_one, h, zero_mul, NormedSpace.exp_zero, one_smul]
  tfae_finish

/-- Direct characterization: `x^ℓ` is constant along `Φ_t` if and only if `ℓ ∈ L_μ`. -/
theorem monomial_constant_along_torusFlow_iff (μ : Fin n → 𝕜) (ℓ : Fin n → ℤ) :
    (∀ (t : 𝕜) (z : Fin n → 𝕜ˣ),
        torusEval (torusFlow μ t z) (single ℓ (1 : 𝕜)) = torusEval z (single ℓ 1)) ↔
      ℓ ∈ laurentWeightKernel 𝕜 μ :=
  (monomial_constant_along_torusFlow_tfae μ ℓ).out 1 3

private lemma coeff_torusFlowPullback (μ : Fin n → 𝕜) (t : 𝕜)
    (f : AddMonoidAlgebra 𝕜 (Fin n → ℤ)) (α : Fin n → ℤ) :
    (torusFlowPullback μ t f).coeff α =
      f.coeff α * NormedSpace.exp ((∑ i : Fin n, μ i * (α i : 𝕜)) * t) := by
  induction f using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add β c g _ _ ih =>
    rw [map_add, coeff_add, Finsupp.add_apply, coeff_add, Finsupp.add_apply, ih, add_mul]
    congr 1
    rw [torusFlowPullback_single, coeff_smul, Finsupp.smul_apply, coeff_single, coeff_single,
      Finsupp.single_apply, Finsupp.single_apply, smul_eq_mul]
    split_ifs with h
    · subst h; simp
    · simp

/-- General Laurent polynomial first integrals: `f ∈ A_n` is constant along every trajectory of
`Φ_t` if and only if `f ∈ A_n^{D_μ} = ker D_μ`. -/
theorem laurent_constant_along_torusFlow_iff (μ : Fin n → 𝕜)
    (f : AddMonoidAlgebra 𝕜 (Fin n → ℤ)) :
    (∀ (t : 𝕜) (z : Fin n → 𝕜ˣ), torusEval (torusFlow μ t z) f = torusEval z f) ↔
      f ∈ (laurentWeightedEulerDeriv 𝕜 μ).constantSubalgebra := by
  rw [mem_constantSubalgebra_laurentWeightedEulerDeriv_iff]
  refine ⟨fun h α hα ↦ ?_, fun h t z ↦ ?_⟩
  · rw [mem_laurentWeightKernel_iff]
    rw [Finsupp.mem_support_iff] at hα
    apply eq_of_forall_exp_mul_eq (b := 0)
    intro t
    have hpull : torusFlowPullback μ t f = f :=
      eq_of_forall_torusEval_eq fun z ↦ by rw [torusEval_torusFlowPullback, h t z]
    have hcoeff := congrArg (fun g : AddMonoidAlgebra 𝕜 (Fin n → ℤ) ↦ g.coeff α) hpull
    rw [coeff_torusFlowPullback] at hcoeff
    have h1 : NormedSpace.exp ((∑ i : Fin n, μ i * (α i : 𝕜)) * t) = 1 :=
      mul_left_cancel₀ hα (by simpa using hcoeff)
    rw [h1, zero_mul, NormedSpace.exp_zero]
  · rw [← torusEval_torusFlowPullback]
    congr 1
    refine AddMonoidAlgebra.ext (Finsupp.ext fun α ↦ ?_)
    rw [coeff_torusFlowPullback]
    by_cases hα : f.coeff α = 0
    · simp [hα]
    · have hker := mem_laurentWeightKernel_iff.mp (h α (Finsupp.mem_support_iff.mpr hα))
      rw [hker, zero_mul, NormedSpace.exp_zero, mul_one]

end FirstIntegralsFlow

section ConstantSubalgebraStructure

variable {k : Type*} [Field k] {n : ℕ}

/-- The underlying `k`-submodule of `A_n^{D_μ}` coincides with `ker D_μ`. -/
theorem constantSubalgebra_toSubmodule_eq_ker (μ : Fin n → k) :
    Subalgebra.toSubmodule (laurentWeightedEulerDeriv k μ).constantSubalgebra =
      LinearMap.ker (laurentWeightedEulerDeriv k μ).toLinearMap :=
  Derivation.toSubmodule_constantSubalgebra _

/-- Support characterization: `f ∈ A_n^{D_μ}` iff every exponent in `f.coeff.support` lies in
`L_μ`. -/
theorem mem_constantSubalgebra_iff_support_subset_weightKernel (μ : Fin n → k)
    {f : AddMonoidAlgebra k (Fin n → ℤ)} :
    f ∈ (laurentWeightedEulerDeriv k μ).constantSubalgebra ↔
      ∀ α ∈ f.coeff.support, α ∈ laurentWeightKernel k μ :=
  mem_constantSubalgebra_laurentWeightedEulerDeriv_iff k μ

private lemma eq_sum_support_smul_single (f : AddMonoidAlgebra k (Fin n → ℤ)) :
    f = ∑ α ∈ f.coeff.support, f.coeff α • single α (1 : k) := by
  conv_lhs => rw [← f.sum_coeff_single, Finsupp.sum]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [smul_single, smul_eq_mul, mul_one]

/-- Monomial span decomposition `A_n^{D_μ} = span_k { x^ℓ | ℓ ∈ L_μ }`. -/
theorem constantSubalgebra_toSubmodule_eq_span (μ : Fin n → k) :
    Subalgebra.toSubmodule (laurentWeightedEulerDeriv k μ).constantSubalgebra =
      Submodule.span k
        (Set.image (fun ℓ : laurentWeightKernel k μ ↦ single (ℓ : Fin n → ℤ) (1 : k))
          Set.univ) := by
  refine le_antisymm (fun f hf ↦ ?_) (Submodule.span_le.mpr ?_)
  · change f ∈ (laurentWeightedEulerDeriv k μ).constantSubalgebra at hf
    rw [mem_constantSubalgebra_laurentWeightedEulerDeriv_iff] at hf
    rw [eq_sum_support_smul_single f]
    exact Submodule.sum_mem _ fun α hα ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨α, hf α hα⟩, Set.mem_univ _, rfl⟩)
  · rintro _ ⟨ℓ, -, rfl⟩
    change single (ℓ : Fin n → ℤ) (1 : k) ∈ (laurentWeightedEulerDeriv k μ).constantSubalgebra
    rw [Derivation.mem_constantSubalgebra_iff, laurentWeightedEulerDeriv_single_one,
      mem_laurentWeightKernel_iff.mp ℓ.2, zero_smul]

/-- Explicit direct-sum linear equivalence `A_n^{D_μ} ≃ₗ[k] (L_μ →₀ k)` exhibiting
`A_n^{D_μ} = ⨁_{ℓ ∈ L_μ} k x^ℓ`. -/
noncomputable def constantSubalgebraLinearEquivFinsupp (μ : Fin n → k) :
    (laurentWeightedEulerDeriv k μ).constantSubalgebra ≃ₗ[k] (laurentWeightKernel k μ →₀ k) :=
  (laurentWeightKernelAlgEquivConstantSubalgebra k μ).symm.toLinearEquiv.trans
    (AddMonoidAlgebra.coeffLinearEquiv k)

@[simp]
theorem coe_constantSubalgebraLinearEquivFinsupp_symm_single (μ : Fin n → k)
    (ℓ : laurentWeightKernel k μ) (c : k) :
    (((constantSubalgebraLinearEquivFinsupp μ).symm (Finsupp.single ℓ c) :
        (laurentWeightedEulerDeriv k μ).constantSubalgebra) : AddMonoidAlgebra k (Fin n → ℤ)) =
      single (ℓ : Fin n → ℤ) c :=
  laurentWeightKernelAlgEquivConstantSubalgebra_single k μ ℓ c

/-- The monomials `{ x^ℓ | ℓ ∈ L_μ }` form a `k`-vector-space basis of `A_n^{D_μ}`. -/
noncomputable def constantSubalgebraMonomialBasis (μ : Fin n → k) :
    Module.Basis (laurentWeightKernel k μ) k
      (laurentWeightedEulerDeriv k μ).constantSubalgebra :=
  Module.Basis.ofRepr (constantSubalgebraLinearEquivFinsupp μ)

@[simp]
theorem coe_constantSubalgebraMonomialBasis (μ : Fin n → k) (ℓ : laurentWeightKernel k μ) :
    ((constantSubalgebraMonomialBasis μ ℓ :
        (laurentWeightedEulerDeriv k μ).constantSubalgebra) : AddMonoidAlgebra k (Fin n → ℤ)) =
      single (ℓ : Fin n → ℤ) 1 :=
  coe_constantSubalgebraLinearEquivFinsupp_symm_single μ ℓ 1

private lemma laurentUnit_zpow_mem_subalgebra {S : Subalgebra k (AddMonoidAlgebra k (Fin n → ℤ))}
    {β : Fin n → ℤ} (hpos : single β (1 : k) ∈ S) (hneg : single (-β) (1 : k) ∈ S) (m : ℤ) :
    ((laurentUnit k β ^ m : (AddMonoidAlgebra k (Fin n → ℤ))ˣ) :
      AddMonoidAlgebra k (Fin n → ℤ)) ∈ S := by
  cases m with
  | ofNat a =>
    change ((laurentUnit k β ^ (a : ℤ) : (AddMonoidAlgebra k (Fin n → ℤ))ˣ) :
      AddMonoidAlgebra k (Fin n → ℤ)) ∈ S
    rw [zpow_natCast, Units.val_pow_eq_pow_val, coe_laurentUnit]; exact S.pow_mem hpos a
  | negSucc a =>
    rw [zpow_negSucc, ← inv_pow, ← laurentUnit_neg, Units.val_pow_eq_pow_val, coe_laurentUnit]
    exact S.pow_mem hneg (a + 1)

/-- Given any `ℤ`-basis `v_1, ..., v_s` of `L_μ`, the constant subalgebra `A_n^{D_μ}` is generated
as a `k`-algebra by `{ x^{v_j}, x^{-v_j} | j : Fin s }`. -/
theorem constantSubalgebra_eq_adjoin_basis (μ : Fin n → k) {s : ℕ}
    (v : Module.Basis (Fin s) ℤ (laurentWeightKernel k μ)) :
    (laurentWeightedEulerDeriv k μ).constantSubalgebra =
      Algebra.adjoin k
        (Set.range (fun j ↦ single ((v j : laurentWeightKernel k μ) : Fin n → ℤ) (1 : k)) ∪
          Set.range (fun j ↦ single (-((v j : laurentWeightKernel k μ) : Fin n → ℤ)) (1 : k))) := by
  set S := Algebra.adjoin k
    (Set.range (fun j ↦ single ((v j : laurentWeightKernel k μ) : Fin n → ℤ) (1 : k)) ∪
      Set.range (fun j ↦ single (-((v j : laurentWeightKernel k μ) : Fin n → ℤ)) (1 : k)))
  refine le_antisymm (fun f hf ↦ ?_) (Algebra.adjoin_le ?_)
  · rw [mem_constantSubalgebra_laurentWeightedEulerDeriv_iff] at hf
    rw [eq_sum_support_smul_single f]
    refine S.sum_mem fun α hα ↦ S.smul_mem ?_ (f.coeff α)
    let ℓ : laurentWeightKernel k μ := ⟨α, hf α hα⟩
    have hα_eq :
        α = ∑ j : Fin s, (v.equivFun ℓ j) • ((v j : laurentWeightKernel k μ) : Fin n → ℤ) := by
      have hval := congrArg (laurentWeightKernel k μ).subtype (v.sum_equivFun ℓ)
      rw [map_sum] at hval; simpa using hval.symm
    have hunit_sum : ∀ (t : Finset (Fin s)) (g : Fin s → (Fin n → ℤ)),
        laurentUnit k (∑ j ∈ t, g j) = ∏ j ∈ t, laurentUnit k (g j) := by
      intro t g; classical
      induction t using Finset.induction with
      | empty => simp [laurentUnit_zero]
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, laurentUnit_add, ih]
    have hmon : single α (1 : k) =
        ∏ j : Fin s,
          ((laurentUnit k ((v j : laurentWeightKernel k μ) : Fin n → ℤ) ^ (v.equivFun ℓ j) :
            (AddMonoidAlgebra k (Fin n → ℤ))ˣ) : AddMonoidAlgebra k (Fin n → ℤ)) := by
      rw [← coe_laurentUnit, hα_eq, hunit_sum]
      change Units.coeHom (AddMonoidAlgebra k (Fin n → ℤ))
          (∏ j, laurentUnit k (v.equivFun ℓ j • ((v j : laurentWeightKernel k μ) : _))) = _
      rw [map_prod]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [Units.coeHom_apply, laurentUnit_zpow]
    rw [hmon]
    exact S.prod_mem fun j _ ↦ laurentUnit_zpow_mem_subalgebra
      (Algebra.subset_adjoin (Or.inl ⟨j, rfl⟩)) (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)) _
  · rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · rw [SetLike.mem_coe, Derivation.mem_constantSubalgebra_iff,
        laurentWeightedEulerDeriv_single_one, mem_laurentWeightKernel_iff.mp (v j).2, zero_smul]
    · rw [SetLike.mem_coe, Derivation.mem_constantSubalgebra_iff,
        laurentWeightedEulerDeriv_single_one,
        mem_laurentWeightKernel_iff.mp ((laurentWeightKernel k μ).neg_mem (v j).2), zero_smul]

/-- Explicit `k`-algebra isomorphism `AddMonoidAlgebra k (Fin s → ℤ) ≃ₐ[k] A_n^{D_μ}` induced by
any `ℤ`-basis `v_1, ..., v_s` of `L_μ`, sending `t_j ↦ x^{v_j}`. -/
noncomputable def constantSubalgebraEquivLaurent (μ : Fin n → k) {s : ℕ}
    (v : Module.Basis (Fin s) ℤ (laurentWeightKernel k μ)) :
    AddMonoidAlgebra k (Fin s → ℤ) ≃ₐ[k] (laurentWeightedEulerDeriv k μ).constantSubalgebra :=
  (AddMonoidAlgebra.domCongr k k v.equivFun.symm.toAddEquiv).trans
    (laurentWeightKernelAlgEquivConstantSubalgebra k μ)

@[simp]
theorem coe_constantSubalgebraEquivLaurent_single (μ : Fin n → k) {s : ℕ}
    (v : Module.Basis (Fin s) ℤ (laurentWeightKernel k μ)) (α : Fin s → ℤ) (c : k) :
    ((constantSubalgebraEquivLaurent μ v (single α c) :
        (laurentWeightedEulerDeriv k μ).constantSubalgebra) : AddMonoidAlgebra k (Fin n → ℤ)) =
      single ((v.equivFun.symm α : laurentWeightKernel k μ) : Fin n → ℤ) c := by
  change ((laurentWeightKernelAlgEquivConstantSubalgebra k μ
      (AddMonoidAlgebra.domCongr k k v.equivFun.symm.toAddEquiv (single α c)) :
        (laurentWeightedEulerDeriv k μ).constantSubalgebra) : AddMonoidAlgebra k (Fin n → ℤ)) = _
  rw [AddMonoidAlgebra.domCongr_single]
  exact laurentWeightKernelAlgEquivConstantSubalgebra_single k μ (v.equivFun.symm α) c

@[simp]
theorem coe_constantSubalgebraEquivLaurent_laurentX (μ : Fin n → k) {s : ℕ}
    (v : Module.Basis (Fin s) ℤ (laurentWeightKernel k μ)) (j : Fin s) :
    ((constantSubalgebraEquivLaurent μ v (laurentX k j) :
        (laurentWeightedEulerDeriv k μ).constantSubalgebra) : AddMonoidAlgebra k (Fin n → ℤ)) =
      single ((v j : laurentWeightKernel k μ) : Fin n → ℤ) 1 := by
  rw [laurentX_def, coe_constantSubalgebraEquivLaurent_single]
  have hv : v.equivFun.symm (Pi.single j (1 : ℤ)) = v j := v.equivFun.injective (by
    rw [LinearEquiv.apply_symm_apply]; ext i
    rw [Module.Basis.equivFun_self, Pi.single_apply]; simp [eq_comm])
  rw [hv]

/-- Boundary case `L_μ = {0}` (including `s = 0`): `A_n^{D_μ} = ⊥` (the scalar subalgebra `k`). -/
theorem constantSubalgebra_eq_bot_of_weightKernel_eq_bot (μ : Fin n → k)
    (hL : laurentWeightKernel k μ = ⊥) :
    (laurentWeightedEulerDeriv k μ).constantSubalgebra = ⊥ := by
  refine le_antisymm (fun f hf ↦ ?_) bot_le
  rw [mem_constantSubalgebra_laurentWeightedEulerDeriv_iff] at hf
  have hsingle : f = single (0 : Fin n → ℤ) (f.coeff 0) :=
    AddMonoidAlgebra.ext (Finsupp.ext fun α ↦ by
      by_cases hα : α = 0
      · subst hα; simp
      · rw [coeff_single, Finsupp.single_eq_of_ne hα]
        by_contra hne
        have hmem := hf α (Finsupp.mem_support_iff.mpr hne)
        rw [hL, Submodule.mem_bot] at hmem
        exact hα hmem)
  rw [hsingle, Algebra.mem_bot]
  exact ⟨f.coeff 0, by rw [Algebra.algebraMap_eq_smul_one, one_def, smul_single, smul_eq_mul,
    mul_one]⟩

/-- Explicit `k`-algebra isomorphism `A_n^{D_μ} ≃ₐ[k] k` whenever `L_μ = {0}` (the `s = 0`
boundary case). -/
noncomputable def constantSubalgebraEquivFieldOfKernelBot (μ : Fin n → k)
    (hL : laurentWeightKernel k μ = ⊥) :
    (laurentWeightedEulerDeriv k μ).constantSubalgebra ≃ₐ[k] k :=
  (Subalgebra.equivOfEq _ _ (constantSubalgebra_eq_bot_of_weightKernel_eq_bot μ hL)).trans
    (Algebra.botEquiv k (AddMonoidAlgebra k (Fin n → ℤ)))

/-- In characteristic zero, `ℚ`-linearly independent weights `μ` (`r = n`) have `L_μ = {0}`. -/
theorem weightKernel_eq_bot_of_linearIndependent_rat [CharZero k] (μ : Fin n → k)
    (hμ : LinearIndependent ℚ μ) :
    laurentWeightKernel k μ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ℓ hℓ
  rw [mem_laurentWeightKernel_iff] at hℓ
  have hlin : ∑ i : Fin n, (ℓ i : ℚ) • μ i = 0 := by
    have hsmul : ∀ i : Fin n, (ℓ i : ℚ) • μ i = μ i * (ℓ i : k) := fun i ↦ by
      rw [Algebra.smul_def, map_intCast, mul_comm]
    simp only [hsmul]
    exact hℓ
  ext i
  exact Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp hμ (fun j ↦ (ℓ j : ℚ)) hlin i)

/-- In characteristic zero, `ℚ`-linearly independent `μ` gives `A_n^{D_μ} = ⊥ ≃ₐ[k] k`. -/
theorem constantSubalgebra_eq_bot_of_linearIndependent_rat [CharZero k] (μ : Fin n → k)
    (hμ : LinearIndependent ℚ μ) :
    (laurentWeightedEulerDeriv k μ).constantSubalgebra = ⊥ ∧
      Nonempty ((laurentWeightedEulerDeriv k μ).constantSubalgebra ≃ₐ[k] k) :=
  have hL := weightKernel_eq_bot_of_linearIndependent_rat μ hμ
  ⟨constantSubalgebra_eq_bot_of_weightKernel_eq_bot μ hL,
    ⟨constantSubalgebraEquivFieldOfKernelBot μ hL⟩⟩

end ConstantSubalgebraStructure

section FirstIntegralsCombined

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- Combined characterization of Laurent monomial first integrals, direct-sum span decomposition
`A_n^{D_μ} = ⨁_{ℓ ∈ L_μ} 𝕜 x^ℓ`, and for any `ℤ`-basis `v_1, ..., v_s` of `L_μ`, algebra
generation `A_n^{D_μ} = 𝕜[x^{±v_1}, ..., x^{±v_s}]` and `A_s ≃ₐ[𝕜] A_n^{D_μ}`. -/
theorem prop_first_integrals (μ : Fin n → 𝕜) {s : ℕ}
    (v : Module.Basis (Fin s) ℤ (laurentWeightKernel 𝕜 μ)) :
    (∀ ℓ : Fin n → ℤ,
      (∀ (t : 𝕜) (z : Fin n → 𝕜ˣ),
        torusEval (torusFlow μ t z) (single ℓ (1 : 𝕜)) = torusEval z (single ℓ 1)) ↔
        ℓ ∈ laurentWeightKernel 𝕜 μ) ∧
      Subalgebra.toSubmodule (laurentWeightedEulerDeriv 𝕜 μ).constantSubalgebra =
        Submodule.span 𝕜
          (Set.image (fun ℓ : laurentWeightKernel 𝕜 μ ↦ single (ℓ : Fin n → ℤ) (1 : 𝕜))
            Set.univ) ∧
      (laurentWeightedEulerDeriv 𝕜 μ).constantSubalgebra =
        Algebra.adjoin 𝕜
          (Set.range (fun j ↦ single ((v j : laurentWeightKernel 𝕜 μ) : Fin n → ℤ) (1 : 𝕜)) ∪
            Set.range
              (fun j ↦ single (-((v j : laurentWeightKernel 𝕜 μ) : Fin n → ℤ)) (1 : 𝕜))) ∧
      Nonempty (AddMonoidAlgebra 𝕜 (Fin s → ℤ) ≃ₐ[𝕜]
        (laurentWeightedEulerDeriv 𝕜 μ).constantSubalgebra) :=
  ⟨monomial_constant_along_torusFlow_iff μ,
    constantSubalgebra_toSubmodule_eq_span μ,
    constantSubalgebra_eq_adjoin_basis μ v,
    ⟨constantSubalgebraEquivLaurent μ v⟩⟩

/-- When `μ : Fin n → 𝕜` is `ℚ`-linearly independent (`r = n`), the only algebraic automorphisms
commuting with the flow `Φ_t` are the diagonal scalings `F_ρ(z) = (λ_i z_i)_i`. -/
theorem commute_torusFlow_eq_diagonal_of_linearIndependent_rat (μ : Fin n → 𝕜)
    (hμ : LinearIndependent ℚ μ)
    (ρ : AddMonoidAlgebra 𝕜 (Fin n → ℤ) ≃ₐ[𝕜] AddMonoidAlgebra 𝕜 (Fin n → ℤ))
    (hcomm : ∀ t : 𝕜, torusMap ρ ∘ torusFlow μ t = torusFlow μ t ∘ torusMap ρ) :
    laurentAutMatrixHom 𝕜 (Fin n) ρ = 1 ∧
      ∃ scale : Fin n → 𝕜ˣ, ρ = laurentAut scale 1 ∧
        ∀ (z : Fin n → 𝕜ˣ) (i : Fin n), torusMap ρ z i = scale i * z i := by
  have hvec : Matrix.vecMul μ ((laurentAutMatrixHom 𝕜 (Fin n) ρ).val.map Int.cast) = μ :=
    ((prop_flow_isotropy μ ρ).out 4 2).mp hcomm
  have hL : laurentWeightKernel 𝕜 μ = ⊥ := weightKernel_eq_bot_of_linearIndependent_rat μ hμ
  have hM : laurentAutMatrixHom 𝕜 (Fin n) ρ = 1 := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    set M := laurentAutMatrixHom 𝕜 (Fin n) ρ
    let diff : Fin n → ℤ := M.val.col j - Pi.single j (1 : ℤ)
    have hdiff : diff ∈ laurentWeightKernel 𝕜 μ := by
      rw [mem_laurentWeightKernel_iff]
      have hj := congrFun hvec j
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply] at hj
      have hsum : ∑ r : Fin n, μ r * (diff r : 𝕜) =
          (∑ r : Fin n, μ r * (M.val r j : 𝕜)) - μ j := by
        simp only [diff, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib,
          Matrix.col_apply]
        congr 1; simp [Pi.single_apply]
      rw [hsum, hj, sub_self]
    rw [hL, Submodule.mem_bot] at hdiff
    have hij := congrFun (sub_eq_zero.mp hdiff) i
    simpa [Matrix.col_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using hij
  refine ⟨hM, laurentAutScale 𝕜 (Fin n) ρ, ?_, fun z i ↦ ?_⟩
  · conv_lhs => rw [eq_laurentAut_scale_matrix 𝕜 (Fin n) ρ, hM]
  · rw [torusMap_eq_mul_pullbackScale, hM, Units.val_one, pullbackScale_one, Pi.mul_apply]

end FirstIntegralsCombined

/-! ### 4.6 Concrete domain witnesses over `ℝ` and `ℂ` -/

section Witnesses

/-- Domain witness over `ℝ`: for `μ = (1, 2)`, the Laurent monomial `x_0^{-2} x_1` is constant
along the real torus flow `Φ_t`, and the unimodular shear `[[3, 4], [-1, -1]]` gives a
non-diagonal algebraic symmetry commuting with `Φ_t` for all `t ∈ ℝ`. -/
theorem witness_real_torusFlow_shear :
    let μ : Fin 2 → ℝ := ![1, 2]
    let ℓ : Fin 2 → ℤ := ![-2, 1]
    let hdet : (3 : ℤ) * (-1) - 4 * (-1) = 1 ∨ (3 : ℤ) * (-1) - 4 * (-1) = -1 := Or.inl rfl
    let M := laurentAutFinTwoMat 3 4 (-1) (-1) hdet
    let ρ := laurentAut (R := ℝ) 1 M
    ℓ ∈ laurentWeightKernel ℝ μ ∧
      (∀ (t : ℝ) (z : Fin 2 → ℝˣ),
        torusEval (torusFlow μ t z) (single ℓ (1 : ℝ)) = torusEval z (single ℓ 1)) ∧
      laurentAutMatrixHom ℝ (Fin 2) ρ ≠ 1 ∧
      ρ ∈ (laurentWeightedEulerDeriv ℝ μ).autIsotropySubgroup ∧
      (∀ t : ℝ, torusMap ρ ∘ torusFlow μ t = torusFlow μ t ∘ torusMap ρ) := by
  intro μ ℓ hdet M ρ
  have hℓ : ℓ ∈ laurentWeightKernel ℝ μ := by
    rw [mem_laurentWeightKernel_iff]; simp [μ, ℓ, Fin.sum_univ_two]
  have hvec : Matrix.vecMul μ ((laurentAutMatrixHom ℝ (Fin 2) ρ).val.map Int.cast) = μ := by
    rw [laurentAutMatrixHom_laurentAut]
    ext j; fin_cases j <;>
      · simp [μ, M, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; norm_num
  have hiso : ρ ∈ (laurentWeightedEulerDeriv ℝ μ).autIsotropySubgroup :=
    (mem_isotropySubgroup_iff_vecMul μ ρ).mpr hvec
  refine ⟨hℓ, (monomial_constant_along_torusFlow_iff μ ℓ).mpr hℓ, ?_, hiso,
    (mem_isotropySubgroup_iff_commute_torusFlow μ ρ).mp hiso⟩
  intro h1
  rw [laurentAutMatrixHom_laurentAut] at h1
  have h00 := congrArg (fun N : Matrix.GeneralLinearGroup (Fin 2) ℤ ↦ N.val 0 0) h1
  simp [M] at h00

/-- Domain witness over `ℂ`: for `μ = (1, i)`, the weights are `ℚ`-linearly independent, so
`L_μ = {0}`, `A_2^{D_μ} = ⊥`, diagonal scalings commute with the complex torus flow `Φ_t`, and
the coordinate swap does not commute with `Φ_t`. -/
theorem witness_complex_torusFlow_independent :
    let μ : Fin 2 → ℂ := ![1, Complex.I]
    let scale : Fin 2 → ℂˣ := ![Units.mk0 2 two_ne_zero, Units.mk0 3 three_ne_zero]
    let hswap : (0 : ℤ) * 0 - 1 * 1 = 1 ∨ (0 : ℤ) * 0 - 1 * 1 = -1 := Or.inr rfl
    let Mswap := laurentAutFinTwoMat 0 1 1 0 hswap
    LinearIndependent ℚ μ ∧
      laurentWeightKernel ℂ μ = ⊥ ∧
      (laurentWeightedEulerDeriv ℂ μ).constantSubalgebra = ⊥ ∧
      (∀ t : ℂ, torusMap (laurentAut scale 1) ∘ torusFlow μ t =
        torusFlow μ t ∘ torusMap (laurentAut scale 1)) ∧
      ¬ (∀ t : ℂ, torusMap (laurentAut (R := ℂ) 1 Mswap) ∘ torusFlow μ t =
        torusFlow μ t ∘ torusMap (laurentAut (R := ℂ) 1 Mswap)) := by
  intro μ scale hswap Mswap
  have hind : LinearIndependent ℚ μ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hre := congrArg Complex.re hg
    have him := congrArg Complex.im hg
    simp only [Fin.sum_univ_two, μ, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def,
      Complex.add_re, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re,
      Complex.I_im, Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im,
      mul_one, mul_zero, sub_zero, add_zero, zero_add] at hre him
    intro i; fin_cases i
    · exact Rat.cast_eq_zero.mp hre
    · exact Rat.cast_eq_zero.mp him
  have hL : laurentWeightKernel ℂ μ = ⊥ :=
    weightKernel_eq_bot_of_linearIndependent_rat μ hind
  have hdiag : ∀ t : ℂ, torusMap (laurentAut scale 1) ∘ torusFlow μ t =
      torusFlow μ t ∘ torusMap (laurentAut scale 1) :=
    ((prop_flow_isotropy μ (laurentAut scale 1)).out 2 4).mp (by
      rw [laurentAutMatrixHom_laurentAut]
      ext j; fin_cases j <;> simp [μ, Matrix.vecMul, dotProduct, Fin.sum_univ_two])
  have hnswap : ¬ (∀ t : ℂ, torusMap (laurentAut (R := ℂ) 1 Mswap) ∘ torusFlow μ t =
      torusFlow μ t ∘ torusMap (laurentAut (R := ℂ) 1 Mswap)) := by
    intro hcomm
    have hvec := ((prop_flow_isotropy μ (laurentAut (R := ℂ) 1 Mswap)).out 2 4).mpr hcomm
    rw [laurentAutMatrixHom_laurentAut] at hvec
    have h0 := congrFun hvec 0
    simp only [μ, Mswap, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      laurentAutFinTwoMat_apply_zero_zero, laurentAutFinTwoMat_apply_one_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one,
      mul_zero, mul_one, zero_add] at h0
    have him := congrArg Complex.im h0
    simp at him
  exact ⟨hind, hL, constantSubalgebra_eq_bot_of_weightKernel_eq_bot μ hL, hdiag, hnswap⟩

end Witnesses

end Papers.arxiv_2610_12777
end
