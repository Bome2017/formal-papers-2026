module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Áron Juhász, Mihály Weiner,
   "Schatten norms and determinants of linear combinations of matrix tensor powers via virtual
   representations", arXiv:2609.04341, https://arxiv.org/abs/2609.04341. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Papers.arxiv_2609_04341.Defs
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Unitary
import TauCeti.RepresentationTheory.ClassicalGroups.Standard
import TauCeti.RepresentationTheory.ClassicalGroups.UnitaryTrick
import TauCeti.RepresentationTheory.Compact.Unitarizable
import TauCeti.RepresentationTheory.Compact.UnitaryModel
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Polynomial matrix extensions, invariant inner products, and virtual functionals

This module defines the canonical polynomial continuation `polyExtension` of a polynomial
representation of `GL(d, ℂ)` to all matrices `M_d(ℂ)` (via Zariski density of `U(d)`), proves
its multiplicativity and intertwining invariance, constructs `U(d)`-invariant Hermitian inner
products (`IsUnitaryCore`, `exists_isUnitaryCore`), and defines the Schatten functional `Φ_p`
(`Phi_p`), the determinant invariant `Δ` (`Delta`), and the characteristic-polynomial invariant
(`charpolyDelta`).

## Main declarations

* `polyExtension`: canonical continuation of a polynomial `GL(d, ℂ)`-representation to `M_d(ℂ)`.
* `polyExtension_eq_of_unitary`, `polyExtension_intertwines`: uniqueness and `U(d) → M_d(ℂ)`
  intertwiner transfer.
* `IsUnitaryCore`, `exists_isUnitaryCore`: existence of `U(d)`-invariant Hermitian inner products.
* `Phi_p`, `Delta`, `charpolyDelta`: additive Schatten and multiplicative determinant invariants.
-/

public section

open Module
open scoped ComplexOrder InnerProductSpace Matrix TensorProduct

namespace Papers.arxiv_2609_04341

section PolynomialExtension

open TauCeti.Matrix.GeneralLinearGroup

private noncomputable def polyMatrix {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} (hρ : TauCeti.IsPolynomialRep ρ)
    (i j : Fin (Module.finrank ℂ V)) : MvPolynomial (Fin d × Fin d) ℂ :=
  have : Module.Finite ℂ V := hρ.finite
  Classical.choose <|
    mem_polynomialFunctions.mp
      ((TauCeti.isPolynomialRep_iff_forall_mem_polynomialFunctions
        (Module.finBasis ℂ V)).mp hρ i j)

private theorem polyMatrix_spec {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} (hρ : TauCeti.IsPolynomialRep ρ)
    (i j : Fin (Module.finrank ℂ V)) (g : GL (Fin d) ℂ) :
    have : Module.Finite ℂ V := hρ.finite
    LinearMap.toMatrix (Module.finBasis ℂ V) (Module.finBasis ℂ V) (ρ g) i j =
      MvPolynomial.eval (fun p ↦ (g : Matrix (Fin d) (Fin d) ℂ) p.1 p.2)
        (polyMatrix hρ i j) := by
  have : Module.Finite ℂ V := hρ.finite
  exact Classical.choose_spec
    (mem_polynomialFunctions.mp
      ((TauCeti.isPolynomialRep_iff_forall_mem_polynomialFunctions
        (Module.finBasis ℂ V)).mp hρ i j)) g

/-- Canonical extension of a polynomial representation `ρ` of `GL(d, ℂ)` to all matrices
`A ∈ M_d(ℂ)`. -/
noncomputable def polyExtension {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} (hρ : TauCeti.IsPolynomialRep ρ)
    (A : Matrix (Fin d) (Fin d) ℂ) : Module.End ℂ V :=
  have : Module.Finite ℂ V := hρ.finite
  let b := Module.finBasis ℂ V
  (LinearMap.toMatrix b b).symm
    (Matrix.of fun i j ↦ MvPolynomial.eval (fun p ↦ A p.1 p.2) (polyMatrix hρ i j))

/-- For invertible `g : GL (Fin d) ℂ`, `polyExtension hρ g = ρ g`. -/
@[simp]
theorem polyExtension_coe_gl {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} (hρ : TauCeti.IsPolynomialRep ρ)
    (g : GL (Fin d) ℂ) :
    polyExtension hρ (g : Matrix (Fin d) (Fin d) ℂ) = ρ g := by
  have : Module.Finite ℂ V := hρ.finite
  apply (LinearMap.toMatrix (Module.finBasis ℂ V) (Module.finBasis ℂ V)).injective
  ext i j
  rw [polyExtension, LinearEquiv.apply_symm_apply]
  exact (polyMatrix_spec hρ i j g).symm

/-- Uniqueness of polynomial extensions determined by their values on `U(d)`. -/
theorem polyExtension_eq_of_unitary {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} (hρ : TauCeti.IsPolynomialRep ρ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (c : Module.Basis ι ℂ V)
    (T : Matrix (Fin d) (Fin d) ℂ → Module.End ℂ V)
    (hT_poly : ∀ i j, ∃ Q : MvPolynomial (Fin d × Fin d) ℂ, ∀ A,
      LinearMap.toMatrix c c (T A) i j = MvPolynomial.eval (fun p ↦ A p.1 p.2) Q)
    (hT_unitary : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      T (U : Matrix (Fin d) (Fin d) ℂ) = ρ (Unitary.toUnits U))
    (A : Matrix (Fin d) (Fin d) ℂ) :
    T A = polyExtension hρ A := by
  have : Module.Finite ℂ V := hρ.finite
  let b := Module.finBasis ℂ V
  choose Q hQ using hT_poly
  ext v
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun f ↦ ?_
  rw [map_sub, sub_eq_zero]
  let P₁ : MvPolynomial (Fin d × Fin d) ℂ :=
    ∑ i : ι, ∑ j : ι, MvPolynomial.C (c.repr v j * f (c i)) * Q i j
  let P₂ : MvPolynomial (Fin d × Fin d) ℂ :=
    ∑ i, ∑ j, MvPolynomial.C (b.repr v j * f (b i)) * polyMatrix hρ i j
  have hP₁ (M : Matrix (Fin d) (Fin d) ℂ) :
      f (T M v) = MvPolynomial.eval (fun p ↦ M p.1 p.2) P₁ := by
    have hv := (c.sum_repr v).symm
    conv_lhs => rw [hv, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, P₁, map_sum, map_mul, MvPolynomial.eval_C]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum : ∀ j : ι, f (T M (c j)) =
        ∑ k : ι, LinearMap.toMatrix c c (T M) k j * f (c k) := fun j ↦ by
      conv_lhs => rw [← c.sum_repr (T M (c j))]
      rw [map_sum]
      simp only [LinearMap.toMatrix_apply, map_smul, smul_eq_mul]
    simp_rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hQ k i M]
    ring
  have hP₂ (M : Matrix (Fin d) (Fin d) ℂ) :
      f (polyExtension hρ M v) = MvPolynomial.eval (fun p ↦ M p.1 p.2) P₂ := by
    have hv := (b.sum_repr v).symm
    conv_lhs => rw [hv, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, P₂, map_sum, map_mul, MvPolynomial.eval_C]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum : ∀ j, f (polyExtension hρ M (b j)) =
        ∑ k, LinearMap.toMatrix b b (polyExtension hρ M) k j * f (b k) := fun j ↦ by
      conv_lhs => rw [← b.sum_repr (polyExtension hρ M (b j))]
      rw [map_sum]
      simp only [LinearMap.toMatrix_apply, map_smul, smul_eq_mul]
    simp_rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmat : LinearMap.toMatrix b b (polyExtension hρ M) k i =
        MvPolynomial.eval (fun p ↦ M p.1 p.2) (polyMatrix hρ k i) := by
      simp [polyExtension, b]
    rw [hmat]
    ring
  have hPeq : P₁ = P₂ := MvPolynomial.eq_of_eval_eq_on_unitaryGroup fun U hU ↦ by
    rw [← hP₁, ← hP₂]
    have hU₁ := hT_unitary ⟨U, hU⟩
    have hU₂ := polyExtension_coe_gl hρ (Unitary.toUnits ⟨U, hU⟩)
    change f (T U v) = f (polyExtension hρ U v)
    rw [hU₁, ← hU₂]
    rfl
  rw [hP₁ A, hP₂ A, hPeq]

/-- A linear map intertwining the `U(d)`-actions of two polynomial representations intertwines
their `polyExtension`s for every `A ∈ M_d(ℂ)`. -/
theorem polyExtension_intertwines {d : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} {σ : Representation ℂ (GL (Fin d) ℂ) W}
    (hρ : TauCeti.IsPolynomialRep ρ) (hσ : TauCeti.IsPolynomialRep σ)
    (φ : V →ₗ[ℂ] W)
    (hφ : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      φ ∘ₗ ρ (Unitary.toUnits U) = σ (Unitary.toUnits U) ∘ₗ φ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    φ ∘ₗ polyExtension hρ A = polyExtension hσ A ∘ₗ φ := by
  have : Module.Finite ℂ V := hρ.finite
  have : Module.Finite ℂ W := hσ.finite
  let bV := Module.finBasis ℂ V
  let bW := Module.finBasis ℂ W
  ext v
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun f ↦ ?_
  rw [map_sub, sub_eq_zero]
  let P₁ : MvPolynomial (Fin d × Fin d) ℂ :=
    ∑ i, ∑ j, MvPolynomial.C (bV.repr v j * f (φ (bV i))) * polyMatrix hρ i j
  let P₂ : MvPolynomial (Fin d × Fin d) ℂ :=
    ∑ i, ∑ j, MvPolynomial.C (bW.repr (φ v) j * f (bW i)) * polyMatrix hσ i j
  have hP₁ (M : Matrix (Fin d) (Fin d) ℂ) :
      f (φ (polyExtension hρ M v)) = MvPolynomial.eval (fun p ↦ M p.1 p.2) P₁ := by
    have hv := (bV.sum_repr v).symm
    conv_lhs => rw [hv, map_sum, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, P₁, map_sum, map_mul, MvPolynomial.eval_C]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum : ∀ j, f (φ (polyExtension hρ M (bV j))) =
        ∑ k, LinearMap.toMatrix bV bV (polyExtension hρ M) k j * f (φ (bV k)) := fun j ↦ by
      conv_lhs => rw [← bV.sum_repr (polyExtension hρ M (bV j)), map_sum, map_sum]
      simp only [LinearMap.toMatrix_apply, map_smul, smul_eq_mul]
    simp_rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmat : LinearMap.toMatrix bV bV (polyExtension hρ M) k i =
        MvPolynomial.eval (fun p ↦ M p.1 p.2) (polyMatrix hρ k i) := by
      simp [polyExtension, bV]
    rw [hmat]
    ring
  have hP₂ (M : Matrix (Fin d) (Fin d) ℂ) :
      f (polyExtension hσ M (φ v)) = MvPolynomial.eval (fun p ↦ M p.1 p.2) P₂ := by
    have hv := (bW.sum_repr (φ v)).symm
    conv_lhs => rw [hv, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, P₂, map_sum, map_mul, MvPolynomial.eval_C]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum : ∀ j, f (polyExtension hσ M (bW j)) =
        ∑ k, LinearMap.toMatrix bW bW (polyExtension hσ M) k j * f (bW k) := fun j ↦ by
      conv_lhs => rw [← bW.sum_repr (polyExtension hσ M (bW j))]
      rw [map_sum]
      simp only [LinearMap.toMatrix_apply, map_smul, smul_eq_mul]
    simp_rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmat : LinearMap.toMatrix bW bW (polyExtension hσ M) k i =
        MvPolynomial.eval (fun p ↦ M p.1 p.2) (polyMatrix hσ k i) := by
      simp [polyExtension, bW]
    rw [hmat]
    ring
  have hPeq : P₁ = P₂ := MvPolynomial.eq_of_eval_eq_on_unitaryGroup fun U hU ↦ by
    rw [← hP₁, ← hP₂]
    have hUρ := polyExtension_coe_gl hρ (Unitary.toUnits ⟨U, hU⟩)
    have hUσ := polyExtension_coe_gl hσ (Unitary.toUnits ⟨U, hU⟩)
    have hUw := LinearMap.congr_fun (hφ ⟨U, hU⟩) v
    change f (φ (polyExtension hρ U v)) = f (polyExtension hσ U (φ v))
    rw [show (U : Matrix (Fin d) (Fin d) ℂ) = (Unitary.toUnits ⟨U, hU⟩ : GL (Fin d) ℂ) from rfl,
      hUρ, hUσ]
    exact congrArg f (by simpa using hUw)
  simpa using
    (by rw [hP₁ A, hP₂ A, hPeq] : f (φ (polyExtension hρ A v)) = f (polyExtension hσ A (φ v)))

/-- `polyExtension hρ 1 = 1`. -/
@[simp]
theorem polyExtension_one {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} (hρ : TauCeti.IsPolynomialRep ρ) :
    polyExtension hρ 1 = 1 := by
  have h1 := polyExtension_coe_gl hρ (1 : GL (Fin d) ℂ)
  simpa using h1

/-- Multiplicativity of `polyExtension` on `M_d(ℂ)`. -/
@[simp]
theorem polyExtension_mul {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} (hρ : TauCeti.IsPolynomialRep ρ)
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    polyExtension hρ (A * B) = polyExtension hρ A * polyExtension hρ B := by
  have : Module.Finite ℂ V := hρ.finite
  let b := Module.finBasis ℂ V
  ext v
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun f ↦ ?_
  rw [map_sub, sub_eq_zero]
  let mulPolyRight (M : Matrix (Fin d) (Fin d) ℂ) (P : MvPolynomial (Fin d × Fin d) ℂ) :
      MvPolynomial (Fin d × Fin d) ℂ :=
    MvPolynomial.bind₁ (fun p : Fin d × Fin d ↦
      ∑ k : Fin d, MvPolynomial.C (M p.1 k) * MvPolynomial.X (k, p.2)) P
  have hbindR (M N : Matrix (Fin d) (Fin d) ℂ) (P : MvPolynomial (Fin d × Fin d) ℂ) :
      MvPolynomial.eval (fun p ↦ (M * N) p.1 p.2) P =
        MvPolynomial.eval (fun p ↦ N p.1 p.2) (mulPolyRight M P) := by
    dsimp only [mulPolyRight]
    change MvPolynomial.aeval _ P = MvPolynomial.aeval _ _
    rw [MvPolynomial.aeval_bind₁]
    refine congrArg (fun x ↦ MvPolynomial.aeval x P) (funext fun p ↦ ?_)
    simp [Matrix.mul_apply, map_sum, map_mul]
  have hf_poly (M N : Matrix (Fin d) (Fin d) ℂ) :
      f (polyExtension hρ (M * N) v) =
        MvPolynomial.eval (fun p ↦ N p.1 p.2)
          (∑ i, ∑ j, MvPolynomial.C (b.repr v j * f (b i)) *
            mulPolyRight M (polyMatrix hρ i j)) := by
    have hv := (b.sum_repr v).symm
    conv_lhs => rw [hv, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, map_sum, map_mul, MvPolynomial.eval_C]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum : ∀ j, f (polyExtension hρ (M * N) (b j)) =
        ∑ k, LinearMap.toMatrix b b (polyExtension hρ (M * N)) k j * f (b k) := fun j ↦ by
      conv_lhs => rw [← b.sum_repr (polyExtension hρ (M * N) (b j))]
      rw [map_sum]
      simp only [LinearMap.toMatrix_apply, map_smul, smul_eq_mul]
    simp_rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmat : LinearMap.toMatrix b b (polyExtension hρ (M * N)) k i =
        MvPolynomial.eval (fun p ↦ (M * N) p.1 p.2) (polyMatrix hρ k i) := by
      simp [polyExtension, b]
    rw [hmat, hbindR]
    ring
  have hf_rhs (M N : Matrix (Fin d) (Fin d) ℂ) :
      f ((polyExtension hρ M * polyExtension hρ N) v) =
        MvPolynomial.eval (fun p ↦ N p.1 p.2)
          (∑ i, ∑ j, MvPolynomial.C (b.repr v j * f ((polyExtension hρ M) (b i))) *
            polyMatrix hρ i j) := by
    have hv := (b.sum_repr v).symm
    conv_lhs => rw [mul_apply_eq_comp, hv, map_sum, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, map_sum, map_mul, MvPolynomial.eval_C]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum : ∀ j, f (polyExtension hρ M (polyExtension hρ N (b j))) =
        ∑ k, LinearMap.toMatrix b b (polyExtension hρ N) k j *
          f (polyExtension hρ M (b k)) := fun j ↦ by
      conv_lhs => rw [← b.sum_repr (polyExtension hρ N (b j)), map_sum, map_sum]
      simp only [LinearMap.toMatrix_apply, map_smul, smul_eq_mul]
    simp_rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmat : LinearMap.toMatrix b b (polyExtension hρ N) k i =
        MvPolynomial.eval (fun p ↦ N p.1 p.2) (polyMatrix hρ k i) := by
      simp [polyExtension, b]
    rw [hmat]
    ring
  have hgl (M : Matrix (Fin d) (Fin d) ℂ) (g : GL (Fin d) ℂ) :
      polyExtension hρ (M * (g : Matrix (Fin d) (Fin d) ℂ)) =
        polyExtension hρ M * polyExtension hρ (g : Matrix (Fin d) (Fin d) ℂ) := by
    ext w
    rw [← sub_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun f' ↦ ?_
    rw [map_sub, sub_eq_zero]
    let mulPolyLeft (N : Matrix (Fin d) (Fin d) ℂ) (P : MvPolynomial (Fin d × Fin d) ℂ) :
        MvPolynomial (Fin d × Fin d) ℂ :=
      MvPolynomial.bind₁ (fun p : Fin d × Fin d ↦
        ∑ k : Fin d, MvPolynomial.X (p.1, k) * MvPolynomial.C (N k p.2)) P
    have hbindL (M' N' : Matrix (Fin d) (Fin d) ℂ) (P : MvPolynomial (Fin d × Fin d) ℂ) :
        MvPolynomial.eval (fun p ↦ (M' * N') p.1 p.2) P =
          MvPolynomial.eval (fun p ↦ M' p.1 p.2) (mulPolyLeft N' P) := by
      dsimp only [mulPolyLeft]
      change MvPolynomial.aeval _ P = MvPolynomial.aeval _ _
      rw [MvPolynomial.aeval_bind₁]
      refine congrArg (fun x ↦ MvPolynomial.aeval x P) (funext fun p ↦ ?_)
      simp [Matrix.mul_apply, map_sum, map_mul]
    let Q₁ : MvPolynomial (Fin d × Fin d) ℂ :=
      ∑ i, ∑ j, MvPolynomial.C (b.repr w j * f' (b i)) * mulPolyLeft g (polyMatrix hρ i j)
    let Q₂ : MvPolynomial (Fin d × Fin d) ℂ :=
      ∑ i, ∑ j, MvPolynomial.C (b.repr (polyExtension hρ g w) j * f' (b i)) * polyMatrix hρ i j
    have hQ₁ (M' : Matrix (Fin d) (Fin d) ℂ) :
        f' (polyExtension hρ (M' * g) w) = MvPolynomial.eval (fun p ↦ M' p.1 p.2) Q₁ := by
      have hw := (b.sum_repr w).symm
      conv_lhs => rw [hw, map_sum, map_sum]
      simp only [map_smul, smul_eq_mul, Q₁, map_sum, map_mul, MvPolynomial.eval_C]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsum : ∀ j, f' (polyExtension hρ (M' * g) (b j)) =
          ∑ k, LinearMap.toMatrix b b (polyExtension hρ (M' * g)) k j * f' (b k) := fun j ↦ by
        conv_lhs => rw [← b.sum_repr (polyExtension hρ (M' * g) (b j))]
        rw [map_sum]
        simp only [LinearMap.toMatrix_apply, map_smul, smul_eq_mul]
      simp_rw [hsum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmat : LinearMap.toMatrix b b (polyExtension hρ (M' * g)) k i =
          MvPolynomial.eval (fun p ↦ (M' * g) p.1 p.2) (polyMatrix hρ k i) := by
        simp [polyExtension, b]
      rw [hmat, hbindL]
      ring
    have hQ₂ (M' : Matrix (Fin d) (Fin d) ℂ) :
        f' ((polyExtension hρ M' * polyExtension hρ g) w) =
          MvPolynomial.eval (fun p ↦ M' p.1 p.2) Q₂ := by
      have hw := (b.sum_repr (polyExtension hρ g w)).symm
      conv_lhs => rw [mul_apply_eq_comp, hw, map_sum, map_sum]
      simp only [map_smul, smul_eq_mul, Q₂, map_sum, map_mul, MvPolynomial.eval_C]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsum : ∀ j, f' (polyExtension hρ M' (b j)) =
          ∑ k, LinearMap.toMatrix b b (polyExtension hρ M') k j * f' (b k) := fun j ↦ by
        conv_lhs => rw [← b.sum_repr (polyExtension hρ M' (b j))]
        rw [map_sum]
        simp only [LinearMap.toMatrix_apply, map_smul, smul_eq_mul]
      simp_rw [hsum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmat : LinearMap.toMatrix b b (polyExtension hρ M') k i =
          MvPolynomial.eval (fun p ↦ M' p.1 p.2) (polyMatrix hρ k i) := by
        simp [polyExtension, b]
      rw [hmat]
      ring
    have hQeq : Q₁ = Q₂ := MvPolynomial.eq_of_eval_eq_on_unitaryGroup fun U hU ↦ by
      rw [← hQ₁, ← hQ₂]
      let gU : GL (Fin d) ℂ := Unitary.toUnits ⟨U, hU⟩
      change f' (polyExtension hρ (gU * g : GL (Fin d) ℂ) w) =
        f' ((polyExtension hρ (gU : Matrix (Fin d) (Fin d) ℂ) *
          polyExtension hρ (g : Matrix (Fin d) (Fin d) ℂ)) w)
      rw [polyExtension_coe_gl, polyExtension_coe_gl, polyExtension_coe_gl, map_mul]
    simpa [mul_apply_eq_comp] using (by rw [hQ₁ M, hQ₂ M, hQeq] :
      f' (polyExtension hρ (M * g) w) = f' ((polyExtension hρ M * polyExtension hρ g) w))
  have hPeq :
      (∑ i, ∑ j, MvPolynomial.C (b.repr v j * f (b i)) * mulPolyRight A (polyMatrix hρ i j)) =
      (∑ i, ∑ j, MvPolynomial.C (b.repr v j * f (polyExtension hρ A (b i))) *
        polyMatrix hρ i j) :=
    MvPolynomial.eq_of_eval_eq_on_unitaryGroup fun U hU ↦ by
      rw [← hf_poly A U, ← hf_rhs A U]
      rw [show (U : Matrix (Fin d) (Fin d) ℂ) = (Unitary.toUnits ⟨U, hU⟩ : GL (Fin d) ℂ) from rfl,
        hgl A (Unitary.toUnits ⟨U, hU⟩)]
  simpa [mul_apply_eq_comp] using (by rw [hf_poly A B, hf_rhs A B, hPeq] :
    f (polyExtension hρ (A * B) v) = f ((polyExtension hρ A * polyExtension hρ B) v))

/-- `polyExtension` of `tensorPowerRep ℂ d n` is `tensorPowerMap`. -/
@[simp]
theorem polyExtension_tensorPowerRep (d n : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    polyExtension (TauCeti.isPolynomialRep_tensorPowerRep d n) A = tensorPowerMap A n := by
  symm
  refine polyExtension_eq_of_unitary _ (TauCeti.tensorPowerBasis ℂ d n)
    (fun M ↦ tensorPowerMap M n) (fun i j ↦ ?_) (fun U ↦ ?_) A
  · refine ⟨∏ k : Fin n, MvPolynomial.X (i k, j k), fun M ↦ ?_⟩
    rw [toMatrix_tensorPowerMap, Matrix.kroneckerPower_apply]
    simp [map_prod]
  · exact tensorPowerMap_coe_gl (Unitary.toUnits U) n

/-- `polyExtension` of `weylRepOfShape ℂ d μ` is `weylModuleAction μ`. -/
@[simp]
theorem polyExtension_weylRepOfShape (d : ℕ) (μ : YoungDiagram) (A : Matrix (Fin d) (Fin d) ℂ) :
    polyExtension (TauCeti.isPolynomialRep_weylRepOfShape d μ) A = weylModuleAction μ A := by
  symm
  let S := (TauCeti.weylModuleOfShape ℂ d μ).toSubmodule
  obtain ⟨T, hST⟩ := S.exists_isCompl
  let proj : (⨂[ℂ]^μ.card (Fin d → ℂ)) →ₗ[ℂ] S := S.projectionOnto T hST
  have hproj : ∀ x : S, proj (x : ⨂[ℂ]^μ.card (Fin d → ℂ)) = x := fun x ↦
    S.projectionOnto_apply_left hST x
  let b := Module.finBasis ℂ S
  let bTen := TauCeti.tensorPowerBasis ℂ d μ.card
  refine polyExtension_eq_of_unitary _ b (fun M ↦ weylModuleAction μ M) (fun i j ↦ ?_)
    (fun U ↦ weylModuleAction_coe_gl μ (Unitary.toUnits U)) A
  refine ⟨∑ u, ∑ v, MvPolynomial.C
      (bTen.repr (b j : ⨂[ℂ]^μ.card (Fin d → ℂ)) v * b.coord i (proj (bTen u))) *
      (∏ k : Fin μ.card, MvPolynomial.X (u k, v k)), fun M ↦ ?_⟩
  have hexp : ∀ v, tensorPowerMap M μ.card (bTen v) =
      ∑ u, M.kroneckerPower (Fin μ.card) u v • bTen u := fun v ↦ by
    conv_lhs => rw [← bTen.sum_repr (tensorPowerMap M μ.card (bTen v))]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← LinearMap.toMatrix_apply, toMatrix_tensorPowerMap]
  have hact : LinearMap.toMatrix b b (weylModuleAction μ M) i j =
      b.coord i (proj (tensorPowerMap M μ.card (b j))) := by
    rw [LinearMap.toMatrix_apply, ← hproj (weylModuleAction μ M (b j)), weylModuleAction_apply_coe]
    rfl
  rw [hact]
  conv_lhs => rw [← bTen.sum_repr (b j : ⨂[ℂ]^μ.card (Fin d → ℂ)), map_sum, map_sum, map_sum]
  simp_rw [map_smul, hexp, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, map_prod]
  simp only [MvPolynomial.eval_X, ← Matrix.kroneckerPower_apply (Fin μ.card) M]
  ring

/-- `polyExtension` of `symPowerRep ℂ d k` is `SymmetricPower.map (ι := Fin k) A.mulVecLin`. -/
@[simp]
theorem polyExtension_symPowerRep (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    polyExtension (TauCeti.isPolynomialRep_symPowerRep d k) A =
      SymmetricPower.map (ι := Fin k) A.mulVecLin := by
  symm
  let b := (Pi.basisFun ℂ (Fin d)).symmetricPower k
  let bTen := TauCeti.tensorPowerBasis ℂ d k
  let mkMap : (⨂[ℂ]^k (Fin d → ℂ)) →ₗ[ℂ] Sym[ℂ]^k (Fin d → ℂ) :=
    SymmetricPower.mk ℂ (Fin k) (Fin d → ℂ)
  have hsurj : Function.Surjective mkMap :=
    LinearMap.range_eq_top.mp (SymmetricPower.range_mk ℂ (Fin k) (Fin d → ℂ))
  choose liftB hliftB using fun j ↦ hsurj (b j)
  refine polyExtension_eq_of_unitary _ b (fun M ↦ SymmetricPower.map (ι := Fin k) M.mulVecLin)
    (fun i j ↦ ?_) (fun U ↦ ?_) A
  · refine ⟨∑ u, ∑ v, MvPolynomial.C (bTen.repr (liftB j) v * b.coord i (mkMap (bTen u))) *
        (∏ l : Fin k, MvPolynomial.X (u l, v l)), fun M ↦ ?_⟩
    have hexp : ∀ v, tensorPowerMap M k (bTen v) = ∑ u, M.kroneckerPower (Fin k) u v • bTen u :=
      fun v ↦ by
        conv_lhs => rw [← bTen.sum_repr (tensorPowerMap M k (bTen v))]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← LinearMap.toMatrix_apply, toMatrix_tensorPowerMap]
    have hcomm : SymmetricPower.map (ι := Fin k) M.mulVecLin (b j) =
        mkMap (tensorPowerMap M k (liftB j)) := by
      rw [← hliftB j, tensorPowerMap_def]
      dsimp only [mkMap]
      exact SymmetricPower.map_mk M.mulVecLin (liftB j)
    rw [LinearMap.toMatrix_apply, ← b.coord_apply, hcomm]
    conv_lhs => rw [← bTen.sum_repr (liftB j), map_sum, map_sum, map_sum]
    simp_rw [map_smul, hexp, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_mul, MvPolynomial.eval_C, map_prod]
    simp only [MvPolynomial.eval_X, ← Matrix.kroneckerPower_apply (Fin k) M]
    ring
  · refine SymmetricPower.ext fun m ↦ ?_
    simp [TauCeti.stdRep_apply]

/-- `polyExtension` of `detPowerRep ℂ d (m : ℤ)` is `A.det ^ m • 1`. -/
@[simp]
theorem polyExtension_detPowerRep (d m : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    polyExtension (TauCeti.isPolynomialRep_detPowerRep_of_nonneg (n := d) (Int.natCast_nonneg m))
        A =
      A.det ^ m • (1 : Module.End ℂ ℂ) := by
  symm
  let b := Module.Basis.singleton Unit ℂ
  refine polyExtension_eq_of_unitary _ b (fun M ↦ M.det ^ m • (1 : Module.End ℂ ℂ))
    (fun _ _ ↦ ?_) (fun U ↦ ?_) A
  · refine ⟨(Matrix.mvPolynomialX (Fin d) (Fin d) ℂ).det ^ m, fun M ↦ ?_⟩
    rw [LinearMap.toMatrix_singleton, LinearMap.smul_apply, one_apply_eq_self, smul_eq_mul,
      mul_one, map_pow, Matrix.eval_det_mvPolynomialX]
    rfl
  · apply LinearMap.ext
    intro x
    simp [TauCeti.detPowerRep_apply, Units.val_pow_eq_pow_val]

/-- `polyExtension` commutes with tensor products of polynomial representations. -/
@[simp]
theorem polyExtension_tprod {d : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} {σ : Representation ℂ (GL (Fin d) ℂ) W}
    (hρ : TauCeti.IsPolynomialRep ρ) (hσ : TauCeti.IsPolynomialRep σ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    polyExtension (hρ.tprod hσ) A =
      TensorProduct.map (polyExtension hρ A) (polyExtension hσ A) := by
  symm
  have : Module.Finite ℂ V := hρ.finite
  have : Module.Finite ℂ W := hσ.finite
  let bV := Module.finBasis ℂ V
  let bW := Module.finBasis ℂ W
  refine polyExtension_eq_of_unitary _ (bV.tensorProduct bW)
    (fun M ↦ TensorProduct.map (polyExtension hρ M) (polyExtension hσ M)) (fun i j ↦ ?_)
    (fun U ↦ ?_) A
  · refine ⟨polyMatrix hρ i.1 j.1 * polyMatrix hσ i.2 j.2, fun M ↦ ?_⟩
    rw [TensorProduct.toMatrix_map, Matrix.kroneckerMap_apply, map_mul]
    simp [polyExtension, bV, bW]
  · rw [Representation.tprod_apply]
    have hUρ := polyExtension_coe_gl hρ (Unitary.toUnits U)
    have hUσ := polyExtension_coe_gl hσ (Unitary.toUnits U)
    change TensorProduct.map (polyExtension hρ (Unitary.toUnits U : GL (Fin d) ℂ))
        (polyExtension hσ (Unitary.toUnits U : GL (Fin d) ℂ)) = _
    rw [hUρ, hUσ]

end PolynomialExtension

section Functionals

/-- An `InnerProductSpace.Core ℂ V` makes `ρ` unitary on `U(d)` if every `U ∈ U(d)` preserves
`c.inner`. -/
def IsUnitaryCore {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin d) ℂ) V) (c : InnerProductSpace.Core ℂ V) : Prop :=
  ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (x y : V),
    c.inner (ρ (Unitary.toUnits U) x) (ρ (Unitary.toUnits U) y) = c.inner x y

/-- Definitional characterization of `IsUnitaryCore`. -/
theorem isUnitaryCore_iff {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin d) ℂ) V) (c : InnerProductSpace.Core ℂ V) :
    IsUnitaryCore ρ c ↔
      ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (x y : V),
        c.inner (ρ (Unitary.toUnits U) x) (ρ (Unitary.toUnits U) y) = c.inner x y :=
  Iff.rfl

/-- Every polynomial representation of `GL(d, ℂ)` admits a `U(d)`-invariant Hermitian inner
product `InnerProductSpace.Core ℂ V` via Haar averaging over the compact group `U(d)`. -/
theorem exists_isUnitaryCore {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} (hρ : TauCeti.IsPolynomialRep ρ) :
    ∃ c : InnerProductSpace.Core ℂ V, IsUnitaryCore ρ c := by
  have : Module.Finite ℂ V := hρ.finite
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
  let _ : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := ⟨rfl⟩
  let E := EuclideanSpace ℂ (Fin (Module.finrank ℂ V))
  let e : V ≃ₗ[ℂ] E :=
    (Module.finBasis ℂ V).equivFun.trans (EuclideanSpace.equiv _ ℂ).symm.toLinearEquiv
  let π : ContRepresentation ℂ (Matrix.unitaryGroup (Fin d) ℂ) E :=
    ContRepresentation.ofMonoidHom
      { toFun := fun U ↦ LinearMap.toContinuousLinearMap (e.conj (ρ (Unitary.toUnits U)))
        map_one' := by ext x; simp [LinearEquiv.conj_apply]
        map_mul' := fun U₁ U₂ ↦ by ext x; simp [LinearEquiv.conj_apply, map_mul] }
  have hπ : Continuous π := by
    refine continuous_clm_apply.mpr fun y ↦
      (EuclideanSpace.equiv _ ℂ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    have hev : (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦
        (Module.finBasis ℂ V).equivFun (ρ (Unitary.toUnits U) (e.symm y)) i) =
        fun U ↦ (Module.finBasis ℂ V).coord i (ρ (Unitary.toUnits U) (e.symm y)) := rfl
    change Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ ↦
      (Module.finBasis ℂ V).equivFun (ρ (Unitary.toUnits U) (e.symm y)) i
    rw [hev]
    exact hρ.isRationalRep.continuous_dual_apply_toUnits _ _
  let S := π.gramOperator hπ
  let B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ (innerSL ℂ (e x)).toLinearMap.comp (S.toLinearMap.comp e.toLinearMap)
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by simp }
  have hB_apply (x y : V) : B x y = ⟪e x, S (e y)⟫_ℂ := rfl
  have hsymm : B.IsSymm :=
    { eq := fun x y ↦ by
        rw [hB_apply, hB_apply, inner_conj_symm]
        dsimp [S]
        exact (π.isSymmetric_gramOperator hπ) (e y) (e x) }
  have hpos : ∀ v : V, v ≠ 0 → 0 < B v v := fun v hv ↦ by
    rw [hB_apply]
    dsimp [S]
    have heq : ⟪e v, (π.gramOperator hπ) (e v)⟫_ℂ = ⟪(π.gramOperator hπ) (e v), e v⟫_ℂ :=
      ((π.isSymmetric_gramOperator hπ) (e v) (e v)).symm
    have hre := π.re_inner_gramOperator_self_pos hπ (fun h ↦ hv (e.map_eq_zero_iff.mp h))
    rw [heq]
    rw [π.inner_gramOperator_self hπ] at hre ⊢
    rw [RCLike.ofReal_re] at hre
    exact Complex.zero_lt_real.mpr hre
  refine ⟨coreOfHermitianForm B hsymm hpos, fun U x y ↦ ?_⟩
  simp only [coreOfHermitianForm_inner, hB_apply]
  have heU : ∀ z : V, e (ρ (Unitary.toUnits U) z) = π U (e z) := fun z ↦ by
    change e (ρ (Unitary.toUnits U) z) =
      (LinearMap.toContinuousLinearMap (e.conj (ρ (Unitary.toUnits U)))) (e z)
    simp [LinearEquiv.conj_apply]
  rw [heU x, heU y]
  exact π.inner_gramOperator_map_map hπ U (e x) (e y)

/-- The additive Schatten `p`-functional `Φ_p(ρ) = ‖∑_i t_i ρ(A_i)‖_p^p` evaluated in a
`U(d)`-invariant Hermitian inner product on `ρ`. -/
noncomputable def Phi_p {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    (p : ℝ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} (hρ : TauCeti.IsPolynomialRep ρ) : ℝ :=
  have : Module.Finite ℂ V := hρ.finite
  schattenRpowWithCore p (exists_isUnitaryCore hρ).choose
    (∑ i : Fin s, t i • polyExtension hρ (A i))

/-- Definitional expansion of `Phi_p`. -/
theorem Phi_p_def {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    (p : ℝ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} (hρ : TauCeti.IsPolynomialRep ρ) :
    let _ : Module.Finite ℂ V := hρ.finite
    Phi_p A t p hρ =
      schattenRpowWithCore p (exists_isUnitaryCore hρ).choose
        (∑ i : Fin s, t i • polyExtension hρ (A i)) :=
  (rfl)

/-- The multiplicative determinant invariant `Δ(ρ) = det(∑_i t_i ρ(A_i))`. -/
noncomputable def Delta {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} (hρ : TauCeti.IsPolynomialRep ρ) : ℂ :=
  LinearMap.det (∑ i : Fin s, t i • polyExtension hρ (A i))

/-- Definitional expansion of `Delta`. -/
theorem Delta_def {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} (hρ : TauCeti.IsPolynomialRep ρ) :
    Delta A t hρ = LinearMap.det (∑ i : Fin s, t i • polyExtension hρ (A i)) :=
  (rfl)

/-- The characteristic-polynomial variant `charpoly(∑_i t_i ρ(A_i))`. -/
noncomputable def charpolyDelta {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} (hρ : TauCeti.IsPolynomialRep ρ) : Polynomial ℂ :=
  have : Module.Finite ℂ V := hρ.finite
  LinearMap.charpoly (∑ i : Fin s, t i • polyExtension hρ (A i))

/-- Definitional expansion of `charpolyDelta`. -/
theorem charpolyDelta_def {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} (hρ : TauCeti.IsPolynomialRep ρ) :
    let _ : Module.Finite ℂ V := hρ.finite
    charpolyDelta A t hρ = LinearMap.charpoly (∑ i : Fin s, t i • polyExtension hρ (A i)) :=
  (rfl)

end Functionals

end Papers.arxiv_2609_04341
