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

public import Papers.arxiv_2609_04341.PolyExtension
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.ContravariantForm
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Decomposition

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Combinatorics.Young.BetaNumbers
import TauCeti.Combinatorics.Young.HookLength.Formula
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Irreducible
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Weight.HighestWeight
import TauCeti.RepresentationTheory.ContravariantForm
import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Character

/-!
# Unitary Schur–Weyl block decomposition and Schatten norm reduction

Formalizes Section 2 of `arXiv:2609.04341`: `eq:specht-dimension`, `thm:universal-block`
(`eq:universal-block`), `cor:schurweyl-norm` (`eq:schurweyl-norm`), and the `p = ∞` operator-norm
maximum identity.

## Main declarations

* `spechtDim_mul_prod_factorial`, `cast_spechtDim_eq_factorial_mul_div`,
  `spechtDim_eq_factorial_mul_div_real`: hook-length beta-number formula `eq:specht-dimension`.
* `tensorPowerCore`, `isUnitaryCore_tensorPowerCore`, `weylCore`, `isUnitaryCore_weylCore`:
  canonical `U(d)`-invariant Hermitian inner products on `(ℂ^d)^{⊗ n}` and `𝕊_λ(ℂ^d)`.
* `opNormWithCore`, `schattenRpowWithCore_tensorPowerCore_linComb`,
  `opNormWithCore_tensorPowerCore_linComb`: Schatten `p`-th power and operator norm on core spaces.
* `ActivePartitions`, `UniversalBlockSpace`, `universalBlockForm`, `universalBlockEquiv`,
  `universalBlockEquiv_inner`, `weylBlockDiag`, `universalBlockEquiv_intertwines`: simultaneous
  unitary Schur–Weyl block decomposition `W_n` valid for every `A ∈ M_d(ℂ)`.
* `schattenRpow_linCombTensorPower_eq_sum_weyl`, `l2_opNorm_linCombTensorPower_eq_iSup_weyl`,
  `l2_opNorm_linCombTensorPower_eq_sup'_weyl`: block-sum reduction `cor:schurweyl-norm` and its
  `p = ∞` operator-norm counterpart.

## Source correspondence

Corresponds to `final_version.tex`, Section 2 (`L219–342`):
* `\label{eq:specht-dimension}`: `spechtDim_mul_prod_factorial`,
  `cast_spechtDim_eq_factorial_mul_div`, `spechtDim_eq_factorial_mul_div_real`.
* `\label{thm:universal-block}`, `\label{eq:universal-block}`: `universalBlockEquiv`,
  `universalBlockEquiv_inner`, `universalBlockEquiv_intertwines`,
  `universalBlockEquiv_tensorPowerMap`.
* `\label{cor:schurweyl-norm}`, `\label{eq:schurweyl-norm}`:
  `schattenRpow_linCombTensorPower_eq_sum_weyl`.
* Operator-norm remark (`p = ∞`, `L334–342`): `l2_opNorm_linCombTensorPower_eq_iSup_weyl`,
  `l2_opNorm_linCombTensorPower_eq_sup'_weyl`.

## Formalization Notes

None.
-/

public section

open Module
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator TensorProduct

namespace Papers.arxiv_2609_04341

section SpechtDimension

/-- A partition `lam ⊢ n` has at most `d` parts iff its Young diagram has first column `≤ d`. -/
private theorem colLen_ofPartition_zero_le_iff {n : ℕ} (lam : n.Partition) (d : ℕ) :
    (YoungDiagram.ofPartition lam).colLen 0 ≤ d ↔ lam.parts.card ≤ d := by
  rw [YoungDiagram.colLen_zero_ofPartition]

/-- Multiplicative Frobenius beta-number form of `eq:specht-dimension`. -/
theorem spechtDim_mul_prod_factorial {n d : ℕ} (lam : n.Partition)
    (hlam : (YoungDiagram.ofPartition lam).colLen 0 ≤ d) :
    spechtDim lam *
        ∏ i : Fin d, Nat.factorial ((YoungDiagram.ofPartition lam).rowLen i + d - 1 - i) =
      Nat.factorial n * ∏ i : Fin d, ∏ j ∈ Finset.Ioi i,
        ((YoungDiagram.ofPartition lam).rowLen i - (YoungDiagram.ofPartition lam).rowLen j +
          (j - i)) := by
  set μ := YoungDiagram.ofPartition lam
  have hbase := TauCeti.standardCount_mul_prod_factorial_betaNumber μ hlam
  rw [← spechtDim_eq_standardCount lam, YoungDiagram.card_ofPartition lam] at hbase
  have hlhs : ∏ i ∈ Finset.range d, Nat.factorial (μ.betaNumber d i) =
      ∏ i : Fin d, Nat.factorial (μ.rowLen i + d - 1 - i) := by
    rw [← Fin.prod_univ_eq_prod_range (fun i ↦ Nat.factorial (μ.betaNumber d i))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [YoungDiagram.betaNumber_def]; congr 2; have hi := i.isLt; omega
  have hrhs : ∏ k ∈ Finset.range d, ∏ l ∈ Finset.Ico (k + 1) d,
        (μ.betaNumber d k - μ.betaNumber d l) =
      ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (μ.rowLen i - μ.rowLen j + (j - i)) := by
    rw [← Fin.prod_univ_eq_prod_range
      (fun k ↦ ∏ l ∈ Finset.Ico (k + 1) d, (μ.betaNumber d k - μ.betaNumber d l))]
    refine Finset.prod_congr rfl fun i _ ↦ Eq.symm <| Finset.prod_bij (fun j _ ↦ (j : ℕ))
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨Fin.lt_def.mp (Finset.mem_Ioi.mp hj), j.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun l hl ↦ ⟨⟨l, (Finset.mem_Ico.mp hl).2⟩,
        Finset.mem_Ioi.mpr (Fin.lt_def.mpr (Finset.mem_Ico.mp hl).1), rfl⟩)
      fun j hj ↦ by
        have hij := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
        have hjd := j.isLt
        have hrow := μ.rowLen_anti i j hij.le
        rw [YoungDiagram.betaNumber_def, YoungDiagram.betaNumber_def]; omega
  rwa [hlhs, hrhs] at hbase

/-- Rational quotient form of `eq:specht-dimension` (`0`-indexed `i < j < d`). -/
theorem cast_spechtDim_eq_factorial_mul_div {n d : ℕ} (lam : n.Partition)
    (hlam : (YoungDiagram.ofPartition lam).colLen 0 ≤ d) :
    (spechtDim lam : ℚ) =
      (Nat.factorial n : ℚ) * (∏ i : Fin d, ∏ j ∈ Finset.Ioi i,
        (((YoungDiagram.ofPartition lam).rowLen i : ℚ) -
          (YoungDiagram.ofPartition lam).rowLen j + j - i)) /
      ∏ i : Fin d,
        (Nat.factorial ((YoungDiagram.ofPartition lam).rowLen i + d - 1 - i) : ℚ) := by
  set μ := YoungDiagram.ofPartition lam
  have hden : (∏ i : Fin d, (Nat.factorial (μ.rowLen i + d - 1 - i) : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmul := congrArg (Nat.cast : ℕ → ℚ) (spechtDim_mul_prod_factorial lam hlam)
  simp only [Nat.cast_mul, Nat.cast_prod] at hmul
  have hnum : (∏ i : Fin d, ∏ j ∈ Finset.Ioi i,
        ((μ.rowLen i - μ.rowLen j + (j - i) : ℕ) : ℚ)) =
      ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ((μ.rowLen i : ℚ) - μ.rowLen j + j - i) := by
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ ?_
    have hij : (i : ℕ) ≤ (j : ℕ) := (Fin.lt_def.mp (Finset.mem_Ioi.mp hj)).le
    rw [Nat.cast_add, Nat.cast_sub (μ.rowLen_anti i j hij), Nat.cast_sub hij]; ring
  rw [hnum] at hmul
  exact (eq_div_iff hden).mpr hmul

/-- Real quotient form of `eq:specht-dimension`. -/
theorem spechtDim_eq_factorial_mul_div_real {n d : ℕ} (lam : n.Partition)
    (hlam : (YoungDiagram.ofPartition lam).colLen 0 ≤ d) :
    (spechtDim lam : ℝ) =
      (Nat.factorial n : ℝ) * (∏ i : Fin d, ∏ j ∈ Finset.Ioi i,
        (((YoungDiagram.ofPartition lam).rowLen i : ℝ) -
          (YoungDiagram.ofPartition lam).rowLen j + j - i)) /
      ∏ i : Fin d,
        (Nat.factorial ((YoungDiagram.ofPartition lam).rowLen i + d - 1 - i) : ℝ) := by
  exact_mod_cast cast_spechtDim_eq_factorial_mul_div lam hlam

end SpechtDimension

section UnitaryCores

/-- Canonical `InnerProductSpace.Core ℂ` on `(ℂ^d)^{⊗ n}` via `TauCeti.tensorPowerForm`. -/
@[instance_reducible]
noncomputable def tensorPowerCore (d n : ℕ) : InnerProductSpace.Core ℂ (⨂[ℂ]^n (Fin d → ℂ)) :=
  coreOfHermitianForm (TauCeti.tensorPowerForm (𝕜 := ℂ) d n)
    TauCeti.isSymm_tensorPowerForm (fun _ hv ↦ TauCeti.tensorPowerForm_apply_self_pos hv)

/-- Evaluation of `tensorPowerCore` inner product. -/
theorem tensorPowerCore_inner (d n : ℕ) (x y : ⨂[ℂ]^n (Fin d → ℂ)) :
    (tensorPowerCore d n).inner x y = TauCeti.tensorPowerForm (𝕜 := ℂ) d n x y :=
  coreOfHermitianForm_inner _ _ _ x y

/-- The canonical inner product `tensorPowerCore d n` is `U(d)`-invariant. -/
theorem isUnitaryCore_tensorPowerCore (d n : ℕ) :
    IsUnitaryCore (TauCeti.tensorPowerRep ℂ d n) (tensorPowerCore d n) := by
  rw [isUnitaryCore_iff]; intro U x y
  simp only [tensorPowerCore_inner, TauCeti.tensorPowerForm_tensorPowerRep_apply]
  have hU : star (Unitary.toUnits U) * Unitary.toUnits U = 1 :=
    Units.ext (Unitary.coe_star_mul_self U)
  rw [← mul_apply_eq_comp, ← map_mul, hU, map_one, one_apply_eq_self]

/-- Canonical `InnerProductSpace.Core ℂ` on `𝕊_μ(ℂ^d)` via `TauCeti.weylForm`. -/
@[instance_reducible]
noncomputable def weylCore (d : ℕ) (μ : YoungDiagram) :
    InnerProductSpace.Core ℂ (TauCeti.weylModuleOfShape ℂ d μ).toSubmodule :=
  coreOfHermitianForm (TauCeti.weylForm (𝕜 := ℂ) d μ)
    (TauCeti.isSymm_weylForm μ) (fun _ hv ↦ TauCeti.weylForm_apply_self_pos hv)

/-- Evaluation of `weylCore` inner product. -/
theorem weylCore_inner (d : ℕ) (μ : YoungDiagram)
    (x y : (TauCeti.weylModuleOfShape ℂ d μ).toSubmodule) :
    (weylCore d μ).inner x y = TauCeti.weylForm (𝕜 := ℂ) d μ x y :=
  coreOfHermitianForm_inner _ _ _ x y

/-- Contravariance of `TauCeti.weylForm` for `TauCeti.weylRepOfShape`. -/
theorem weylForm_weylRepOfShape_apply {d : ℕ} (μ : YoungDiagram) (g : GL (Fin d) ℂ)
    (x y : (TauCeti.weylModuleOfShape ℂ d μ).toSubmodule) :
    TauCeti.weylForm (𝕜 := ℂ) d μ (TauCeti.weylRepOfShape ℂ d μ g x) y =
      TauCeti.weylForm (𝕜 := ℂ) d μ x (TauCeti.weylRepOfShape ℂ d μ (star g) y) := by
  simp only [TauCeti.weylForm_apply, TauCeti.weylRepOfShape_apply_coe,
    TauCeti.tensorPowerForm_tensorPowerRep_apply]

/-- The canonical inner product `weylCore d μ` is `U(d)`-invariant. -/
theorem isUnitaryCore_weylCore (d : ℕ) (μ : YoungDiagram) :
    IsUnitaryCore (TauCeti.weylRepOfShape ℂ d μ) (weylCore d μ) := by
  rw [isUnitaryCore_iff]; intro U x y
  simp only [weylCore_inner, weylForm_weylRepOfShape_apply]
  have hU : star (Unitary.toUnits U) * Unitary.toUnits U = 1 :=
    Units.ext (Unitary.coe_star_mul_self U)
  rw [← mul_apply_eq_comp, ← map_mul, hU, map_one, one_apply_eq_self]

/-- Operator norm (`p = ∞`) on a finite-dimensional space with `InnerProductSpace.Core ℂ V`. -/
noncomputable def opNormWithCore {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (c : InnerProductSpace.Core ℂ V) (T : V →ₗ[ℂ] V) : ℝ :=
  let _ : NormedAddCommGroup V := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
  ‖T.toContinuousLinearMap‖

/-- `opNormWithCore` is nonnegative. -/
theorem opNormWithCore_nonneg {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (c : InnerProductSpace.Core ℂ V) (T : V →ₗ[ℂ] V) :
    0 ≤ opNormWithCore c T := by
  let _ : NormedAddCommGroup V := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
  exact norm_nonneg T.toContinuousLinearMap

/-- An inner-product-preserving equivalence identifies `opNormWithCore` with the target norm. -/
theorem opNormWithCore_eq_opNorm {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (c : InnerProductSpace.Core ℂ V)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (e : V ≃ₗ[ℂ] E) (he : ∀ x y : V, ⟪e x, e y⟫_ℂ = c.inner x y) (T : V →ₗ[ℂ] V) :
    opNormWithCore c T =
      ‖((e : V →ₗ[ℂ] E) ∘ₗ T ∘ₗ (e.symm : E →ₗ[ℂ] V)).toContinuousLinearMap‖ := by
  let _ : NormedAddCommGroup V := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
  let eIso : V ≃ₗᵢ[ℂ] E :=
    { toLinearEquiv := e
      norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), he x x] }
  let S : E →L[ℂ] E := ((e : V →ₗ[ℂ] E) ∘ₗ T ∘ₗ (e.symm : E →ₗ[ℂ] V)).toContinuousLinearMap
  have hS : ∀ x : E, S x = eIso (T (eIso.symm x)) := fun _ ↦ rfl
  rw [opNormWithCore]
  refine Eq.symm (ContinuousLinearMap.opNorm_eq_of_bounds
    (norm_nonneg T.toContinuousLinearMap) (fun x ↦ ?_) (fun N hN hx ↦ ?_))
  · rw [hS, eIso.norm_map]
    simpa [eIso.symm.norm_map] using T.toContinuousLinearMap.le_opNorm (eIso.symm x)
  · refine T.toContinuousLinearMap.opNorm_le_bound hN fun y ↦ ?_
    have hy := hx (eIso y)
    rwa [hS, eIso.symm_apply_apply, eIso.norm_map, eIso.norm_map] at hy

private noncomputable def tensorPowerEuclideanEquiv (d n : ℕ) :
    (⨂[ℂ]^n (Fin d → ℂ)) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin d) :=
  (TauCeti.tensorPowerBasis ℂ d n).equivFun.trans
    (EuclideanSpace.equiv (Fin n → Fin d) ℂ).symm.toLinearEquiv

private theorem tensorPowerEuclideanEquiv_inner (d n : ℕ) (x y : ⨂[ℂ]^n (Fin d → ℂ)) :
    ⟪tensorPowerEuclideanEquiv d n x, tensorPowerEuclideanEquiv d n y⟫_ℂ =
      (tensorPowerCore d n).inner x y := by
  rw [tensorPowerCore_inner, TauCeti.tensorPowerForm_apply]
  simp only [tensorPowerEuclideanEquiv, LinearEquiv.trans_apply, PiLp.inner_apply,
    RCLike.inner_apply]
  exact Finset.sum_congr rfl fun u _ ↦ by simp [mul_comm, Module.Basis.equivFun_apply]

private theorem tensorPowerEuclideanEquiv_conj_linComb {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (n : ℕ) :
    ((tensorPowerEuclideanEquiv d n : _ →ₗ[ℂ] _) ∘ₗ linCombTensorPowerMap A t n ∘ₗ
        ((tensorPowerEuclideanEquiv d n).symm : _ →ₗ[ℂ] _)) =
      (linCombTensorPower A t n).toEuclideanLin := by
  let u := EuclideanSpace.basisFun (Fin n → Fin d) ℂ
  have he (i : Fin n → Fin d) :
      tensorPowerEuclideanEquiv d n (TauCeti.tensorPowerBasis ℂ d n i) = u.toBasis i := by
    dsimp only [tensorPowerEuclideanEquiv, LinearEquiv.trans_apply]
    rw [Module.Basis.equivFun_apply, Module.Basis.repr_self]
    ext j
    simp [u, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply,
      Finsupp.single_apply, eq_comm]
  have hsymm (i : Fin n → Fin d) :
      (tensorPowerEuclideanEquiv d n).symm (u.toBasis i) = TauCeti.tensorPowerBasis ℂ d n i :=
    (tensorPowerEuclideanEquiv d n).symm_apply_eq.mpr (he i).symm
  apply (LinearMap.toMatrix u.toBasis u.toBasis).injective
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  ext i j
  rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, hsymm j,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  change (tensorPowerEuclideanEquiv d n
    (linCombTensorPowerMap A t n (TauCeti.tensorPowerBasis ℂ d n j))) i = _
  rw [← toMatrix_linCombTensorPowerMap A t n, LinearMap.toMatrix_apply]; rfl

/-- `schattenRpowWithCore p (tensorPowerCore d n)` equals `Matrix.schattenNorm p ^ p`. -/
theorem schattenRpowWithCore_tensorPowerCore_linComb {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (n : ℕ) {p : ℝ} (hp : 0 < p) :
    schattenRpowWithCore p (tensorPowerCore d n) (linCombTensorPowerMap A t n) =
      Matrix.schattenNorm p (linCombTensorPower A t n) ^ p := by
  rw [schattenRpowWithCore_eq_opSchattenRpow p (tensorPowerCore d n)
    (tensorPowerEuclideanEquiv d n) (tensorPowerEuclideanEquiv_inner d n)
    (linCombTensorPowerMap A t n),
    tensorPowerEuclideanEquiv_conj_linComb A t n, opSchattenRpow_toEuclideanLin hp]

/-- `opNormWithCore (tensorPowerCore d n)` equals the Euclidean matrix operator norm. -/
theorem opNormWithCore_tensorPowerCore_linComb {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (n : ℕ) :
    opNormWithCore (tensorPowerCore d n) (linCombTensorPowerMap A t n) =
      ‖linCombTensorPower A t n‖ := by
  rw [opNormWithCore_eq_opNorm (tensorPowerCore d n) (tensorPowerEuclideanEquiv d n)
    (tensorPowerEuclideanEquiv_inner d n) (linCombTensorPowerMap A t n),
    tensorPowerEuclideanEquiv_conj_linComb A t n, Matrix.l2_opNorm_def]; rfl

/-- Active partitions of `n` in dimension `d`: `λ ⊢ n` with `ℓ(λ) ≤ d`. -/
abbrev ActivePartitions (d n : ℕ) : Type :=
  { lam : n.Partition // (YoungDiagram.ofPartition lam).colLen 0 ≤ d }

/-- For `1 ≤ d`, `ActivePartitions d n` is nonempty (witnessed by `(n)`). -/
theorem activePartitions_nonempty {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    Nonempty (ActivePartitions d n) :=
  ⟨⟨Nat.Partition.indiscrete n,
    (YoungDiagram.colLen_ofPartition_indiscrete_le_one n).trans hd⟩⟩

end UnitaryCores

section UniversalBlockDecomposition

private abbrev SpechtIdeal {n : ℕ} (μ : n.Partition) : Type :=
  (Ideal.span {μ.youngSymmetrizer ℂ} : Ideal (MonoidAlgebra ℂ (Equiv.Perm (Fin n))))

private abbrev WeylSub (d : ℕ) (μ : YoungDiagram) : Type :=
  (TauCeti.weylModuleOfShape ℂ d μ).toSubmodule

/-- Canonical Hilbert-space tensor-product form on `𝕊_μ(ℂ^d) ⊗ ℂ^m`. -/
noncomputable def weylTensorForm (d : ℕ) (μ : YoungDiagram) (m : ℕ) :
    ((TauCeti.weylModuleOfShape ℂ d μ).toSubmodule ⊗[ℂ] EuclideanSpace ℂ (Fin m)) →ₗ⋆[ℂ]
      ((TauCeti.weylModuleOfShape ℂ d μ).toSubmodule ⊗[ℂ] EuclideanSpace ℂ (Fin m)) →ₗ[ℂ] ℂ :=
  ((TensorProduct.lift <|
    TensorProduct.mapBilinear (.id ℂ)
      (TauCeti.weylModuleOfShape ℂ d μ).toSubmodule (EuclideanSpace ℂ (Fin m)) ℂ ℂ).compr₂
      (LinearMap.mul' ℂ ℂ)) ∘ₛₗ
    TensorProduct.map (TauCeti.weylForm (𝕜 := ℂ) d μ) (innerₛₗ ℂ)

/-- Value of `weylTensorForm` on pure tensors. -/
@[simp]
theorem weylTensorForm_tmul (d : ℕ) (μ : YoungDiagram) (m : ℕ)
    (v₁ v₂ : (TauCeti.weylModuleOfShape ℂ d μ).toSubmodule)
    (u₁ u₂ : EuclideanSpace ℂ (Fin m)) :
    weylTensorForm d μ m (v₁ ⊗ₜ u₁) (v₂ ⊗ₜ u₂) =
      TauCeti.weylForm (𝕜 := ℂ) d μ v₁ v₂ * ⟪u₁, u₂⟫_ℂ :=
  (rfl)

/-- Codomain space `⨁_{λ ⊢ n, ℓ(λ) ≤ d} 𝕊_λ(ℂ^d) ⊗ ℂ^{f^λ}` of `W_n`. -/
abbrev UniversalBlockSpace (d n : ℕ) : Type :=
  ∀ lam : ActivePartitions d n,
    (TauCeti.weylModuleOfShape ℂ d (YoungDiagram.ofPartition lam.1)).toSubmodule ⊗[ℂ]
      EuclideanSpace ℂ (Fin (spechtDim lam.1))

/-- Orthogonal direct-sum Hermitian sesquilinear form on `UniversalBlockSpace d n`. -/
noncomputable def universalBlockForm (d n : ℕ) :
    UniversalBlockSpace d n →ₗ⋆[ℂ] UniversalBlockSpace d n →ₗ[ℂ] ℂ :=
  ∑ lam : ActivePartitions d n,
    ((weylTensorForm d (YoungDiagram.ofPartition lam.1) (spechtDim lam.1)).comp
      (LinearMap.proj lam)).compl₂ (LinearMap.proj lam)

/-- Evaluation of `universalBlockForm` as a sum over active partitions. -/
theorem universalBlockForm_apply (d n : ℕ) (x y : UniversalBlockSpace d n) :
    universalBlockForm d n x y =
      ∑ lam : ActivePartitions d n,
        weylTensorForm d (YoungDiagram.ofPartition lam.1) (spechtDim lam.1) (x lam) (y lam) := by
  simp [universalBlockForm]

private theorem schurWeylEquiv_gl_lof {d n : ℕ} (g : GL (Fin d) ℂ) (μ : n.Partition)
    (a : SpechtIdeal μ) (v : WeylSub d (YoungDiagram.ofPartition μ)) :
    TauCeti.tensorPowerRep ℂ d n g
        (TauCeti.schurWeylEquiv ℂ d n (DirectSum.lof ℂ n.Partition _ μ (a ⊗ₜ v))) =
      TauCeti.schurWeylEquiv ℂ d n (DirectSum.lof ℂ n.Partition _ μ
        (a ⊗ₜ TauCeti.weylRepOfShape ℂ d (YoungDiagram.ofPartition μ) g v)) := by
  have h := LinearMap.congr_fun
    ((TauCeti.schurWeylEquiv ℂ d n).isIntertwining' ((1 : Equiv.Perm (Fin n)), g))
    (DirectSum.lof ℂ n.Partition _ μ (a ⊗ₜ v))
  have h1 : TauCeti.permTensorAction ℂ d n (1 : Equiv.Perm (Fin n)) = 1 := map_one _
  simp only [LinearMap.coe_comp, Function.comp_apply, Representation.Equiv.coe_toLinearMap,
    Representation.directSum_apply, DirectSum.lmap_lof, Representation.tprod_apply,
    TensorProduct.map_tmul, MonoidHom.coe_comp, MonoidHom.coe_fst, MonoidHom.coe_snd,
    map_one, one_apply_eq_self, TauCeti.permTensorPowerRep_apply, mul_apply_eq_comp, h1] at h
  exact h.symm

private noncomputable def schurWeylEmbed {d n : ℕ} (lam : ActivePartitions d n)
    (a : SpechtIdeal lam.1) :
    Representation.IntertwiningMap
      (TauCeti.weylRepOfShape ℂ d (YoungDiagram.ofPartition lam.1))
      (TauCeti.tensorPowerRep ℂ d n) where
  toLinearMap :=
    { toFun := fun v ↦
        TauCeti.schurWeylEquiv ℂ d n (DirectSum.lof ℂ n.Partition _ lam.1 (a ⊗ₜ v))
      map_add' := fun _ _ ↦ by simp [TensorProduct.tmul_add]
      map_smul' := fun _ _ ↦ by simp [TensorProduct.tmul_smul] }
  isIntertwining' g := LinearMap.ext fun v ↦ (schurWeylEquiv_gl_lof g lam.1 a v).symm

private noncomputable def schurWeylPairing {d n : ℕ} (lam₁ lam₂ : ActivePartitions d n)
    (a : SpechtIdeal lam₁.1) (b : SpechtIdeal lam₂.1) :
    WeylSub d (YoungDiagram.ofPartition lam₁.1) →ₗ⋆[ℂ]
      WeylSub d (YoungDiagram.ofPartition lam₂.1) →ₗ[ℂ] ℂ :=
  ((TauCeti.tensorPowerForm (𝕜 := ℂ) d n).comp (schurWeylEmbed lam₁ a).toLinearMap).compl₂
    (schurWeylEmbed lam₂ b).toLinearMap

private theorem schurWeylPairing_contravariant {d n : ℕ} (lam₁ lam₂ : ActivePartitions d n)
    (a : SpechtIdeal lam₁.1) (b : SpechtIdeal lam₂.1) (g : GL (Fin d) ℂ)
    (x : WeylSub d (YoungDiagram.ofPartition lam₁.1))
    (y : WeylSub d (YoungDiagram.ofPartition lam₂.1)) :
    schurWeylPairing lam₁ lam₂ a b
        (TauCeti.weylRepOfShape ℂ d (YoungDiagram.ofPartition lam₁.1) g x) y =
      schurWeylPairing lam₁ lam₂ a b x
        (TauCeti.weylRepOfShape ℂ d (YoungDiagram.ofPartition lam₂.1) (star g) y) := by
  simp only [schurWeylPairing, LinearMap.compl₂_apply, LinearMap.comp_apply,
    Representation.IntertwiningMap.coe_toLinearMap,
    Representation.IntertwiningMap.isIntertwining, TauCeti.tensorPowerForm_tensorPowerRep_apply]

private theorem tensorPowerForm_schurWeyl_ne {d n : ℕ}
    {lam₁ lam₂ : ActivePartitions d n} (hne : lam₁ ≠ lam₂)
    (a : SpechtIdeal lam₁.1) (b : SpechtIdeal lam₂.1)
    (v : WeylSub d (YoungDiagram.ofPartition lam₁.1))
    (w : WeylSub d (YoungDiagram.ofPartition lam₂.1)) :
    TauCeti.tensorPowerForm (𝕜 := ℂ) d n
      (schurWeylEmbed lam₁ a v) (schurWeylEmbed lam₂ b w) = 0 := by
  let _ : Representation.IsIrreducible (V := WeylSub d (YoungDiagram.ofPartition lam₁.1))
      (TauCeti.weylRepOfShape ℂ d (YoungDiagram.ofPartition lam₁.1)) :=
    (TauCeti.isIrreducible_weylRepOfShape_iff (k := ℂ) _).mpr lam₁.2
  let _ : Representation.IsIrreducible (V := WeylSub d (YoungDiagram.ofPartition lam₂.1))
      (TauCeti.weylRepOfShape ℂ d (YoungDiagram.ofPartition lam₂.1)) :=
    (TauCeti.isIrreducible_weylRepOfShape_iff (k := ℂ) _).mpr lam₂.2
  have hemp : IsEmpty ((TauCeti.weylRepOfShape ℂ d (YoungDiagram.ofPartition lam₂.1)).Equiv
      (TauCeti.weylRepOfShape ℂ d (YoungDiagram.ofPartition lam₁.1))) :=
    ⟨fun e ↦ hne (Subtype.ext (YoungDiagram.ofPartition_injective
      ((TauCeti.nonempty_equiv_weylRepOfShape_iff ℂ lam₂.2).mp ⟨e⟩).symm))⟩
  exact LinearMap.congr_fun₂ (Representation.eq_zero_of_isEmpty_equiv
    (TauCeti.weylRepOfShape ℂ d (YoungDiagram.ofPartition lam₁.1))
    (TauCeti.weylRepOfShape ℂ d (YoungDiagram.ofPartition lam₂.1))
    (TauCeti.separatingRight_weylForm _) (weylForm_weylRepOfShape_apply _)
    (schurWeylPairing_contravariant lam₁ lam₂ a b) hemp) v w

private theorem exists_multEquiv {d n : ℕ} (lam : ActivePartitions d n) :
    ∃ e : SpechtIdeal lam.1 ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (spechtDim lam.1)),
      ∀ (a b : SpechtIdeal lam.1) (v w : WeylSub d (YoungDiagram.ofPartition lam.1)),
        TauCeti.tensorPowerForm (𝕜 := ℂ) d n
            (schurWeylEmbed lam a v) (schurWeylEmbed lam b w) =
          ⟪e a, e b⟫_ℂ * TauCeti.weylForm (𝕜 := ℂ) d (YoungDiagram.ofPartition lam.1) v w := by
  have : Nontrivial (WeylSub d (YoungDiagram.ofPartition lam.1)) :=
    TauCeti.nontrivial_weylModuleOfShape ℂ d _ lam.2
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : WeylSub d (YoungDiagram.ofPartition lam.1))
  have h0 := TauCeti.weylForm_apply_self_pos hv₀
  let f : SpechtIdeal lam.1 →ₗ[ℂ] ⨂[ℂ]^n (Fin d → ℂ) :=
    { toFun := fun a ↦ schurWeylEmbed lam a v₀
      map_add' := fun _ _ ↦ by simp [schurWeylEmbed, TensorProduct.add_tmul]
      map_smul' := fun _ _ ↦ by simp [schurWeylEmbed] }
  let M : SpechtIdeal lam.1 →ₗ⋆[ℂ] SpechtIdeal lam.1 →ₗ[ℂ] ℂ :=
    (TauCeti.weylForm (𝕜 := ℂ) d (YoungDiagram.ofPartition lam.1) v₀ v₀)⁻¹ •
      (((TauCeti.tensorPowerForm (𝕜 := ℂ) d n).comp f).compl₂ f)
  have hM (a b : SpechtIdeal lam.1) : M a b =
      (TauCeti.weylForm (𝕜 := ℂ) d (YoungDiagram.ofPartition lam.1) v₀ v₀)⁻¹ *
        TauCeti.tensorPowerForm (𝕜 := ℂ) d n
          (schurWeylEmbed lam a v₀) (schurWeylEmbed lam b v₀) := rfl
  have hsymm : M.IsSymm := ⟨fun a b ↦ by
    have hd := (TauCeti.isSymm_weylForm (𝕜 := ℂ) (n := d)
      (YoungDiagram.ofPartition lam.1)).eq v₀ v₀
    have ht := (TauCeti.isSymm_tensorPowerForm (𝕜 := ℂ) (n := d) (d := n)).eq
      (schurWeylEmbed lam a v₀) (schurWeylEmbed lam b v₀)
    rw [hM, hM, map_mul, map_inv₀, hd, ht]⟩
  have hpos : ∀ a : SpechtIdeal lam.1, a ≠ 0 → 0 < M a a := fun a ha ↦ by
    have : Module.Free ℂ (SpechtIdeal lam.1) := Module.Free.of_divisionRing ℂ _
    have : Module.Free ℂ (WeylSub d (YoungDiagram.ofPartition lam.1)) :=
      Module.Free.of_divisionRing ℂ _
    have hlof : DirectSum.lof ℂ n.Partition
        (fun μ ↦ SpechtIdeal μ ⊗[ℂ] WeylSub d (YoungDiagram.ofPartition μ))
        lam.1 (a ⊗ₜ[ℂ] v₀) ≠ 0 := fun h ↦ TauCeti.tmul_ne_zero ha hv₀ <| by
      have hc := DFunLike.congr_fun h lam.1
      rwa [DirectSum.lof_apply, DirectSum.zero_apply] at hc
    have hemb : schurWeylEmbed lam a v₀ ≠ 0 := fun h ↦ hlof <|
      (TauCeti.schurWeylEquiv ℂ d n).toLinearEquiv.injective (by simpa [schurWeylEmbed] using h)
    rw [hM]
    exact mul_pos (inv_pos.mpr h0) (TauCeti.tensorPowerForm_apply_self_pos hemb)
  let c := coreOfHermitianForm M hsymm hpos
  let _ : NormedAddCommGroup (SpechtIdeal lam.1) := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ (SpechtIdeal lam.1) := InnerProductSpace.ofCore c.toCore
  have hfin : Module.finrank ℂ (SpechtIdeal lam.1) = spechtDim lam.1 := by
    rw [spechtDim_def, TauCeti.finrank_spechtModuleℂ]
    exact Nat.Partition.finrank_span_youngSymmetrizer lam.1 ℂ
  let ob := (stdOrthonormalBasis ℂ (SpechtIdeal lam.1)).reindex (finCongr hfin)
  refine ⟨ob.repr.toLinearEquiv, fun a b v w ↦ ?_⟩
  let _ : Representation.IsIrreducible (V := WeylSub d (YoungDiagram.ofPartition lam.1))
      (TauCeti.weylRepOfShape ℂ d (YoungDiagram.ofPartition lam.1)) :=
    (TauCeti.isIrreducible_weylRepOfShape_iff (k := ℂ) _).mpr lam.2
  obtain ⟨s, hs⟩ := Representation.exists_forall_apply_eq_mul_apply
    (TauCeti.weylRepOfShape ℂ d (YoungDiagram.ofPartition lam.1))
    (TauCeti.separatingRight_weylForm _) (weylForm_weylRepOfShape_apply _)
    (schurWeylPairing_contravariant lam lam a b)
  have hinner : ⟪ob.repr.toLinearEquiv a, ob.repr.toLinearEquiv b⟫_ℂ = M a b := by
    have hmap := ob.repr.inner_map_map a b
    change ⟪ob.repr.toLinearEquiv a, ob.repr.toLinearEquiv b⟫_ℂ = c.inner a b at hmap
    rw [hmap, coreOfHermitianForm_inner]
  have hs_eq : s = M a b := by
    rw [hM]
    change _ = _ * schurWeylPairing lam lam a b v₀ v₀
    rw [hs v₀ v₀, mul_left_comm, inv_mul_cancel₀ h0.ne', mul_one]
  rw [hinner, ← hs_eq]; exact hs v w

private noncomputable def multEquiv {d n : ℕ} (lam : ActivePartitions d n) :
    SpechtIdeal lam.1 ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (spechtDim lam.1)) :=
  (exists_multEquiv lam).choose

private theorem tensorPowerForm_schurWeyl_eq {d n : ℕ} (lam : ActivePartitions d n)
    (a b : SpechtIdeal lam.1) (v w : WeylSub d (YoungDiagram.ofPartition lam.1)) :
    TauCeti.tensorPowerForm (𝕜 := ℂ) d n (schurWeylEmbed lam a v) (schurWeylEmbed lam b w) =
      ⟪multEquiv lam a, multEquiv lam b⟫_ℂ *
        TauCeti.weylForm (𝕜 := ℂ) d (YoungDiagram.ofPartition lam.1) v w :=
  (exists_multEquiv lam).choose_spec a b v w

private theorem inactive_weylModule_eq_bot {d n : ℕ} {μ : n.Partition}
    (hμ : ¬(YoungDiagram.ofPartition μ).colLen 0 ≤ d)
    (z : SpechtIdeal μ ⊗[ℂ] WeylSub d (YoungDiagram.ofPartition μ)) : z = 0 := by
  have hbot : (TauCeti.weylModuleOfShape ℂ d (YoungDiagram.ofPartition μ)).toSubmodule = ⊥ := by
    rw [(TauCeti.weylModuleOfShape_eq_bot_iff ℂ d _).mpr (not_le.mp hμ),
      Subrepresentation.toSubmodule_bot]
  induction z using TensorProduct.inductionOn with
  | tmul _ v =>
    have hv : v = 0 := Subtype.ext (by
      change (v : ⨂[ℂ]^(YoungDiagram.ofPartition μ).card (Fin d → ℂ)) = 0
      rw [← Submodule.mem_bot ℂ, ← hbot]; exact v.property)
    simp [hv]
  | add _ _ hz₁ hz₂ => rw [hz₁, hz₂, add_zero]

private noncomputable def dropInactiveFunEquiv (d n : ℕ) :
    (∀ μ : n.Partition, SpechtIdeal μ ⊗[ℂ] WeylSub d (YoungDiagram.ofPartition μ)) ≃ₗ[ℂ]
    (∀ lam : ActivePartitions d n,
      SpechtIdeal lam.1 ⊗[ℂ] WeylSub d (YoungDiagram.ofPartition lam.1)) where
  toFun x lam := x lam.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y μ := if h : (YoungDiagram.ofPartition μ).colLen 0 ≤ d then y ⟨μ, h⟩ else 0
  left_inv x := by
    ext μ; dsimp only; split_ifs with h
    · rfl
    · exact (inactive_weylModule_eq_bot h (x μ)).symm
  right_inv y := by
    ext lam; dsimp only; split_ifs with h
    · rfl
    · exact absurd lam.2 h

/-- Simultaneous unitary Schur–Weyl block equivalence `W_n` (`thm:universal-block`),
independent of `A ∈ M_d(ℂ)`. -/
noncomputable def universalBlockEquiv (d n : ℕ) :
    (⨂[ℂ]^n (Fin d → ℂ)) ≃ₗ[ℂ] UniversalBlockSpace d n :=
  let eFun := DirectSum.linearEquivFunOnFintype ℂ n.Partition
    (fun μ : n.Partition ↦ SpechtIdeal μ ⊗[ℂ] WeylSub d (YoungDiagram.ofPartition μ))
  let eComp : ∀ lam : ActivePartitions d n,
      (SpechtIdeal lam.1 ⊗[ℂ] WeylSub d (YoungDiagram.ofPartition lam.1)) ≃ₗ[ℂ]
      (WeylSub d (YoungDiagram.ofPartition lam.1) ⊗[ℂ]
        EuclideanSpace ℂ (Fin (spechtDim lam.1))) :=
    fun lam ↦ (TensorProduct.congr (multEquiv lam) (LinearEquiv.refl ℂ _)).trans
      (TensorProduct.comm ℂ _ _)
  (TauCeti.schurWeylEquiv ℂ d n).toLinearEquiv.symm.trans <|
    eFun.trans <| (dropInactiveFunEquiv d n).trans <| LinearEquiv.piCongrRight eComp

private theorem universalBlockEquiv_schurWeyl_lof {d n : ℕ} (lam : ActivePartitions d n)
    (a : SpechtIdeal lam.1) (v : WeylSub d (YoungDiagram.ofPartition lam.1))
    (lam' : ActivePartitions d n) :
    universalBlockEquiv d n (TauCeti.schurWeylEquiv ℂ d n
      (DirectSum.lof ℂ n.Partition _ lam.1 (a ⊗ₜ v))) lam' =
      if h : lam' = lam then h ▸ (v ⊗ₜ multEquiv lam a) else 0 := by
  classical
  have hinv : (TauCeti.schurWeylEquiv ℂ d n).toLinearEquiv.symm
      (TauCeti.schurWeylEquiv ℂ d n (DirectSum.lof ℂ n.Partition _ lam.1 (a ⊗ₜ v))) =
      DirectSum.lof ℂ n.Partition _ lam.1 (a ⊗ₜ v) :=
    (TauCeti.schurWeylEquiv ℂ d n).toLinearEquiv.symm_apply_apply _
  dsimp only [universalBlockEquiv, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
    dropInactiveFunEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hinv, DirectSum.linearEquivFunOnFintype_apply]
  by_cases h : lam' = lam
  · subst h; rw [DirectSum.lof_apply]
    split_ifs with h'
    · simp [TensorProduct.congr_tmul, TensorProduct.comm_tmul]
    · exact absurd rfl h'
  · have hval : lam'.1 ≠ lam.1 := fun heq ↦ h (Subtype.ext heq)
    rw [dite_eq_right_iff.mpr (fun hc ↦ absurd hc h), DirectSum.lof_eq_of,
      DirectSum.of_eq_of_ne _ _ _ hval,
      (TensorProduct.congr (multEquiv lam')
        (LinearEquiv.refl ℂ (WeylSub d (YoungDiagram.ofPartition lam'.1)))).map_zero,
      (TensorProduct.comm ℂ (EuclideanSpace ℂ (Fin (spechtDim lam'.1)))
        (WeylSub d (YoungDiagram.ofPartition lam'.1))).map_zero]

/-- `universalBlockEquiv d n` is unitary: it carries `TauCeti.tensorPowerForm` to
`universalBlockForm d n` (`thm:universal-block`). -/
theorem universalBlockEquiv_inner (d n : ℕ) (x y : ⨂[ℂ]^n (Fin d → ℂ)) :
    universalBlockForm d n (universalBlockEquiv d n x) (universalBlockEquiv d n y) =
      TauCeti.tensorPowerForm (𝕜 := ℂ) d n x y := by
  set Φ := (TauCeti.schurWeylEquiv ℂ d n).toLinearEquiv
  obtain ⟨x', rfl⟩ := Φ.surjective x
  obtain ⟨y', rfl⟩ := Φ.surjective y
  induction x' using DirectSum.induction_on with
  | zero =>
    rw [Φ.map_zero, (universalBlockEquiv d n).map_zero, LinearMap.map_zero, LinearMap.zero_apply,
      LinearMap.map_zero, LinearMap.zero_apply]
  | add _ _ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
  | of μ₁ z₁ =>
    induction y' using DirectSum.induction_on with
    | zero =>
      rw [Φ.map_zero, (universalBlockEquiv d n).map_zero, LinearMap.map_zero, LinearMap.map_zero]
    | add _ _ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
    | of μ₂ z₂ =>
      by_cases h₁ : (YoungDiagram.ofPartition μ₁).colLen 0 ≤ d
      · by_cases h₂ : (YoungDiagram.ofPartition μ₂).colLen 0 ≤ d
        · induction z₁ using TensorProduct.inductionOn with
          | add _ _ hza hzb => simp only [map_add, LinearMap.add_apply, hza, hzb]
          | tmul a₁ v₁ =>
            induction z₂ using TensorProduct.inductionOn with
            | add _ _ hzb₁ hzb₂ => simp only [map_add, hzb₁, hzb₂]
            | tmul a₂ v₂ =>
              let lam₁ : ActivePartitions d n := ⟨μ₁, h₁⟩
              let lam₂ : ActivePartitions d n := ⟨μ₂, h₂⟩
              let M (i : n.Partition) :=
                ↥(Ideal.span {i.youngSymmetrizer ℂ}) ⊗[ℂ]
                  ↥(TauCeti.weylModuleOfShape ℂ d (YoungDiagram.ofPartition i)).toSubmodule
              have hof1 : ∀ lam : ActivePartitions d n,
                  universalBlockEquiv d n (Φ (DirectSum.of M μ₁ (a₁ ⊗ₜ[ℂ] v₁))) lam =
                    if h : lam = lam₁ then h ▸ (v₁ ⊗ₜ multEquiv lam₁ a₁) else 0 :=
                universalBlockEquiv_schurWeyl_lof lam₁ a₁ v₁
              have hof2 : ∀ lam : ActivePartitions d n,
                  universalBlockEquiv d n (Φ (DirectSum.of M μ₂ (a₂ ⊗ₜ[ℂ] v₂))) lam =
                    if h : lam = lam₂ then h ▸ (v₂ ⊗ₜ multEquiv lam₂ a₂) else 0 :=
                universalBlockEquiv_schurWeyl_lof lam₂ a₂ v₂
              rw [universalBlockForm_apply]
              change ∑ lam : ActivePartitions d n,
                  weylTensorForm d (YoungDiagram.ofPartition lam.1) (spechtDim lam.1)
                    (universalBlockEquiv d n (Φ (DirectSum.of M μ₁ (a₁ ⊗ₜ[ℂ] v₁))) lam)
                    (universalBlockEquiv d n (Φ (DirectSum.of M μ₂ (a₂ ⊗ₜ[ℂ] v₂))) lam) = _
              simp_rw [hof1, hof2]
              by_cases hlam : lam₁ = lam₂
              · rcases Subtype.ext_iff.mp hlam with rfl
                rw [Finset.sum_eq_single lam₁
                  (fun lam' _ hne ↦ by
                    rw [dite_eq_right_iff.mpr (fun hc ↦ absurd hc hne),
                      dite_eq_right_iff.mpr (fun hc ↦ absurd (hc.trans hlam.symm) hne),
                      LinearMap.map_zero])
                  (fun hmem ↦ absurd (Finset.mem_univ lam₁) hmem)]
                split_ifs with ha
                · have hcast : ∀ (h : lam₁ = lam₂), (h ▸ (v₂ ⊗ₜ[ℂ] multEquiv lam₂ a₂) :
                      WeylSub d (YoungDiagram.ofPartition lam₁.1) ⊗[ℂ]
                        EuclideanSpace ℂ (Fin (spechtDim lam₁.1))) =
                      v₂ ⊗ₜ[ℂ] multEquiv lam₁ a₂ := fun h ↦ by
                    rw [Subsingleton.elim h (rfl : lam₁ = lam₂)]
                  have hRHS : TauCeti.tensorPowerForm (𝕜 := ℂ) d n
                      (Φ (DirectSum.of M μ₁ (a₁ ⊗ₜ[ℂ] v₁)))
                      (Φ (DirectSum.of M (↑lam₁) (a₂ ⊗ₜ[ℂ] v₂))) =
                    TauCeti.tensorPowerForm (𝕜 := ℂ) d n
                      (schurWeylEmbed lam₁ a₁ v₁) (schurWeylEmbed lam₁ a₂ v₂) := rfl
                  rw [hcast hlam, weylTensorForm_tmul, hRHS, tensorPowerForm_schurWeyl_eq, mul_comm]
                · exact absurd rfl ha
              · have h0 : ∑ lam : ActivePartitions d n,
                    weylTensorForm d (YoungDiagram.ofPartition lam.1) (spechtDim lam.1)
                      (if h : lam = lam₁ then h ▸ (v₁ ⊗ₜ multEquiv lam₁ a₁) else 0)
                      (if h : lam = lam₂ then h ▸ (v₂ ⊗ₜ multEquiv lam₂ a₂) else 0) = 0 :=
                  Finset.sum_eq_zero fun lam _ ↦ by
                    split_ifs with h₁' h₂'
                    · exact absurd (h₁'.symm.trans h₂') hlam
                    · simp
                    · simp
                    · simp
                rw [h0]
                simpa [Φ, schurWeylEmbed, DirectSum.lof_eq_of] using
                  (tensorPowerForm_schurWeyl_ne hlam a₁ a₂ v₁ v₂).symm
        · rw [inactive_weylModule_eq_bot h₂ z₂, (DirectSum.of _ μ₂).map_zero, Φ.map_zero,
            (universalBlockEquiv d n).map_zero, LinearMap.map_zero, LinearMap.map_zero]
      · rw [inactive_weylModule_eq_bot h₁ z₁, (DirectSum.of _ μ₁).map_zero, Φ.map_zero,
          (universalBlockEquiv d n).map_zero, LinearMap.map_zero, LinearMap.zero_apply,
          LinearMap.map_zero, LinearMap.zero_apply]

/-- Block-diagonal Weyl operator `⨁_λ 𝕊_λ(A) ⊗ I_{f^λ}` on `UniversalBlockSpace d n`. -/
noncomputable def weylBlockDiag (d n : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    Module.End ℂ (UniversalBlockSpace d n) :=
  LinearMap.pi fun lam ↦
    (TensorProduct.map (weylModuleAction (YoungDiagram.ofPartition lam.1) A) 1).comp
      (LinearMap.proj lam)

@[simp]
private theorem weylBlockDiag_apply (d n : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (x : UniversalBlockSpace d n) (lam : ActivePartitions d n) :
    weylBlockDiag d n A x lam =
      TensorProduct.map (weylModuleAction (YoungDiagram.ofPartition lam.1) A) 1 (x lam) :=
  (rfl)

private theorem isPolynomialRep_trivial (d : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] :
    TauCeti.IsPolynomialRep (Representation.trivial ℂ (GL (Fin d) ℂ) V) := by
  refine (TauCeti.isPolynomialRep_iff_forall_mem_polynomialFunctions (Module.finBasis ℂ V)).mpr
    fun i j ↦ ?_
  have hentry : (fun g : GL (Fin d) ℂ ↦ LinearMap.toMatrix (Module.finBasis ℂ V)
      (Module.finBasis ℂ V) (Representation.trivial ℂ (GL (Fin d) ℂ) V g) i j) =
      fun _ ↦ if i = j then (1 : ℂ) else 0 := by
    ext g; simp [LinearMap.toMatrix_apply, Finsupp.single_apply, eq_comm]
  rw [hentry]
  by_cases hij : i = j <;> simp only [hij, ↓reduceIte]
  · exact (TauCeti.Matrix.GeneralLinearGroup.polynomialFunctions ℂ d).one_mem
  · exact (TauCeti.Matrix.GeneralLinearGroup.polynomialFunctions ℂ d).zero_mem

private theorem polyExtension_trivial (d : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (A : Matrix (Fin d) (Fin d) ℂ) :
    polyExtension (isPolynomialRep_trivial d V) A = 1 := by
  symm
  refine polyExtension_eq_of_unitary _ (Module.finBasis ℂ V) (fun _ ↦ (1 : Module.End ℂ V))
    (fun i j ↦ ⟨if i = j then 1 else 0, fun _ ↦ by
      by_cases hij : i = j <;> simp [hij, LinearMap.toMatrix_apply]⟩)
    (fun _ ↦ by ext x; simp) A

/-- **Theorem `thm:universal-block` (`eq:universal-block`)**: for EVERY `A ∈ M_d(ℂ)`,
`W_n A^{⊗ n} W_n^* = ⨁_{λ ⊢ n, ℓ(λ) ≤ d} 𝕊_λ(A) ⊗ I_{f^λ}`. -/
theorem universalBlockEquiv_intertwines (d n : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (universalBlockEquiv d n).conj (tensorPowerMap A n) = weylBlockDiag d n A := by
  refine LinearMap.ext fun x ↦ funext fun lam ↦ ?_
  let π : (⨂[ℂ]^n (Fin d → ℂ)) →ₗ[ℂ]
      WeylSub d (YoungDiagram.ofPartition lam.1) ⊗[ℂ] EuclideanSpace ℂ (Fin (spechtDim lam.1)) :=
    (LinearMap.proj lam).comp (universalBlockEquiv d n).toLinearMap
  let ρ := TauCeti.tensorPowerRep ℂ d n
  let σ₁ := TauCeti.weylRepOfShape ℂ d (YoungDiagram.ofPartition lam.1)
  let hσ₁ := TauCeti.isPolynomialRep_weylRepOfShape d (YoungDiagram.ofPartition lam.1)
  let σ₂ := Representation.trivial ℂ (GL (Fin d) ℂ) (EuclideanSpace ℂ (Fin (spechtDim lam.1)))
  let hσ₂ := isPolynomialRep_trivial d (EuclideanSpace ℂ (Fin (spechtDim lam.1)))
  have hU : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      π ∘ₗ ρ (Unitary.toUnits U) = (σ₁.tprod σ₂) (Unitary.toUnits U) ∘ₗ π := fun U ↦
    LinearMap.ext fun y ↦ by
      let g := Unitary.toUnits U
      obtain ⟨y', rfl⟩ := (TauCeti.schurWeylEquiv ℂ d n).toLinearEquiv.surjective y
      induction y' using DirectSum.induction_on with
      | zero => simp
      | add _ _ hy₁ hy₂ => simp only [map_add, LinearMap.comp_apply, hy₁, hy₂]
      | of μ z =>
        by_cases hμ : (YoungDiagram.ofPartition μ).colLen 0 ≤ d
        · induction z using TensorProduct.inductionOn with
          | add _ _ hz₁ hz₂ => simp only [map_add, LinearMap.comp_apply, hz₁, hz₂]
          | tmul a v =>
            simp only [LinearMap.comp_apply]
            change universalBlockEquiv d n (ρ g (TauCeti.schurWeylEquiv ℂ d n
              (DirectSum.lof ℂ n.Partition _ μ (a ⊗ₜ v)))) lam =
              ((σ₁.tprod σ₂) g) (universalBlockEquiv d n (TauCeti.schurWeylEquiv ℂ d n
                (DirectSum.lof ℂ n.Partition _ μ (a ⊗ₜ v))) lam)
            rw [schurWeylEquiv_gl_lof g μ a v]
            simp only [universalBlockEquiv_schurWeyl_lof ⟨μ, hμ⟩ a]
            by_cases heq : lam = ⟨μ, hμ⟩
            · subst heq; simp [Representation.tprod_apply, σ₁, σ₂]
            · simp [heq]
        · simp [inactive_weylModule_eq_bot hμ z]
  have hinter := polyExtension_intertwines (TauCeti.isPolynomialRep_tensorPowerRep d n)
    (hσ₁.tprod hσ₂) π hU A
  rw [polyExtension_tensorPowerRep, polyExtension_tprod hσ₁ hσ₂, polyExtension_weylRepOfShape,
    polyExtension_trivial] at hinter
  simpa [π, weylBlockDiag, LinearEquiv.conj_apply] using
    LinearMap.congr_fun hinter ((universalBlockEquiv d n).symm x)

/-- Pointwise form of `eq:universal-block`. -/
theorem universalBlockEquiv_tensorPowerMap (d n : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (x : ⨂[ℂ]^n (Fin d → ℂ)) :
    universalBlockEquiv d n (tensorPowerMap A n x) =
      weylBlockDiag d n A (universalBlockEquiv d n x) := by
  have h :=
    LinearMap.congr_fun (universalBlockEquiv_intertwines d n A) (universalBlockEquiv d n x)
  simpa [LinearEquiv.conj_apply] using h

end UniversalBlockDecomposition

section SchattenNormAndOpNorm

private theorem opSchattenRpow_eq_sum_of_adjoint_comp_self_eigenbasis
    {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype κ] (A : E →ₗ[ℂ] E) (e : OrthonormalBasis κ ℂ E) {μ : κ → ℝ}
    (hμ_nonneg : ∀ i, 0 ≤ μ i)
    (he : ∀ i, (LinearMap.adjoint A ∘ₗ A) (e i) = ((μ i : ℝ) : ℂ) • e i) (p : ℝ) :
    opSchattenRpow p A = ∑ i : κ, (√(μ i)) ^ p := by
  have hcard : Fintype.card κ = Module.finrank ℂ E := by
    rw [← Module.finrank_eq_card_basis e.toBasis]
  let idx := (Fintype.equivFin κ).trans (finCongr hcard)
  let ν : Fin (Module.finrank ℂ E) → ℝ := μ ∘ idx.symm
  let τ := Tuple.sortDesc ν
  let e'' := (e.reindex idx).reindex τ.symm
  have hsq := A.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e''
    (Tuple.antitone_sortDesc ν) (fun k ↦ by simp only [e'', ν, τ]; simp [he])
  have hsv : ∀ k : Fin (Module.finrank ℂ E), A.singularValues k = √((ν ∘ τ) k) := fun k ↦
    (sq_eq_sq₀ (A.singularValues_nonneg k) (Real.sqrt_nonneg _)).mp <| by
      rw [hsq k]; exact (Real.sq_sqrt (hμ_nonneg _)).symm
  rw [opSchattenRpow_def]
  simp_rw [hsv]
  exact Fintype.sum_equiv (τ.trans idx.symm) _ _ fun k ↦ by simp [ν, τ]

/-- Block-diagonal operator on a finite Hilbert direct sum `PiLp 2 E`. -/
noncomputable def piLpBlockDiag {ι : Type*} {E : ι → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
    (T : ∀ j, E j →ₗ[ℂ] E j) :
    PiLp 2 E →ₗ[ℂ] PiLp 2 E where
  toFun x := WithLp.toLp 2 fun j ↦ T j (x j)
  map_add' _ _ := by ext j; simp
  map_smul' _ _ := by ext j; simp

@[simp]
private theorem piLpBlockDiag_apply {ι : Type*} {E : ι → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
    (T : ∀ j, E j →ₗ[ℂ] E j) (x : PiLp 2 E) (j : ι) :
    piLpBlockDiag T x j = T j (x j) :=
  (rfl)

private theorem adjoint_piLpBlockDiag {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
    [∀ j, FiniteDimensional ℂ (E j)] (T : ∀ j, E j →ₗ[ℂ] E j) :
    LinearMap.adjoint (piLpBlockDiag T) = piLpBlockDiag fun j ↦ LinearMap.adjoint (T j) := by
  refine LinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
  rw [LinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, piLpBlockDiag_apply, LinearMap.adjoint_inner_left]

/-- Additivity of `opSchattenRpow` on an orthogonal direct sum of operators. -/
theorem opSchattenRpow_piLp_blockDiag {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
    [∀ j, FiniteDimensional ℂ (E j)] (T : ∀ j, E j →ₗ[ℂ] E j) (p : ℝ) :
    opSchattenRpow p (piLpBlockDiag T) = ∑ j : ι, opSchattenRpow p (T j) := by
  classical
  let e := Pi.orthonormalBasis fun j ↦ (T j).rightSingularBasis
  have he : ∀ k : (j : ι) × Fin (Module.finrank ℂ (E j)),
      (LinearMap.adjoint (piLpBlockDiag T) ∘ₗ piLpBlockDiag T) (e k) =
        (((T k.1).singularValues k.2 ^ 2 : ℝ) : ℂ) • e k := fun ⟨j, i⟩ ↦ by
    ext j'
    simp only [e, Pi.orthonormalBasis_apply, LinearMap.comp_apply, adjoint_piLpBlockDiag,
      piLpBlockDiag_apply, PiLp.smul_apply]
    by_cases hj : j = j'
    · subst hj; simpa using (T j).adjoint_comp_self_rightSingularBasis i
    · simp [hj]
  rw [opSchattenRpow_eq_sum_of_adjoint_comp_self_eigenbasis (piLpBlockDiag T) e
    (fun _ ↦ sq_nonneg _) he p, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [opSchattenRpow_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.sqrt_sq ((T j).singularValues_nonneg i)]

private theorem adjoint_tensorProduct_map {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (T : E →ₗ[ℂ] E) (S : F →ₗ[ℂ] F) :
    LinearMap.adjoint (TensorProduct.map T S) =
      TensorProduct.map (LinearMap.adjoint T) (LinearMap.adjoint S) := by
  refine LinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
  rw [LinearMap.adjoint_inner_left]
  induction x using TensorProduct.inductionOn with
  | add _ _ hx₁ hx₂ => simp only [map_add, inner_add_left, hx₁, hx₂]
  | tmul u₁ v₁ =>
    induction y using TensorProduct.inductionOn with
    | add _ _ hy₁ hy₂ => simp only [map_add, inner_add_right, hy₁, hy₂]
    | tmul u₂ v₂ =>
      simp only [TensorProduct.map_tmul, TensorProduct.inner_tmul, LinearMap.adjoint_inner_left]

/-- Multiplicity scaling of `opSchattenRpow`: `‖T ⊗ I_m‖_p^p = m * ‖T‖_p^p`. -/
theorem opSchattenRpow_tensorProduct_id {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E) (m : ℕ) (p : ℝ) :
    opSchattenRpow p (TensorProduct.map T (1 : Module.End ℂ (EuclideanSpace ℂ (Fin m)))) =
      (m : ℝ) * opSchattenRpow p T := by
  let b := T.rightSingularBasis.tensorProduct (EuclideanSpace.basisFun (Fin m) ℂ)
  have he : ∀ k : Fin (Module.finrank ℂ E) × Fin m,
      (LinearMap.adjoint (TensorProduct.map T (1 : Module.End ℂ (EuclideanSpace ℂ (Fin m)))) ∘ₗ
        TensorProduct.map T (1 : Module.End ℂ (EuclideanSpace ℂ (Fin m)))) (b k) =
        ((T.singularValues k.1 ^ 2 : ℝ) : ℂ) • b k := fun ⟨i, j⟩ ↦ by
    have hT := T.adjoint_comp_self_rightSingularBasis i
    rw [LinearMap.comp_apply] at hT
    simp only [b, OrthonormalBasis.tensorProduct_apply, LinearMap.comp_apply,
      adjoint_tensorProduct_map, LinearMap.adjoint_one, TensorProduct.map_tmul, one_apply_eq_self]
    rw [hT]
    simp [TensorProduct.smul_tmul']
  rw [opSchattenRpow_eq_sum_of_adjoint_comp_self_eigenbasis _ b (fun _ ↦ sq_nonneg _) he p,
    Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [Real.sqrt_sq (T.singularValues_nonneg _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← opSchattenRpow_def]

/-- Operator norm (`p = ∞`) of a block-diagonal operator on `PiLp 2 E`. -/
theorem opNorm_piLp_blockDiag {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
    [∀ j, FiniteDimensional ℂ (E j)] (T : ∀ j, E j →ₗ[ℂ] E j) :
    ‖(piLpBlockDiag T).toContinuousLinearMap‖ =
      ⨆ j : ι, ‖(T j).toContinuousLinearMap‖ := by
  rcases isEmpty_or_nonempty ι with h | h
  · rw [Real.iSup_of_isEmpty, norm_eq_zero]
    refine ContinuousLinearMap.ext fun _ ↦ ?_
    exact @Subsingleton.elim (PiLp 2 E) ⟨fun _ _ ↦ PiLp.ext fun j ↦ False.elim (h.false j)⟩ _ _
  have hb : BddAbove (Set.range fun j : ι ↦ ‖(T j).toContinuousLinearMap‖) :=
    Set.Finite.bddAbove (Set.finite_range _)
  have hsup_nonneg : 0 ≤ ⨆ j : ι, ‖(T j).toContinuousLinearMap‖ :=
    (norm_nonneg _).trans (le_ciSup hb (Classical.arbitrary ι))
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ hsup_nonneg fun x ↦
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    calc ‖piLpBlockDiag T x‖ ^ 2
        = ∑ j : ι, ‖T j (x j)‖ ^ 2 := by simp [PiLp.norm_sq_eq_of_L2]
      _ ≤ ∑ j : ι, (⨆ k : ι, ‖(T k).toContinuousLinearMap‖) ^ 2 * ‖x j‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ by
            have hle : ‖T j (x j)‖ ≤ (⨆ k : ι, ‖(T k).toContinuousLinearMap‖) * ‖x j‖ :=
              ((T j).toContinuousLinearMap.le_opNorm _).trans (by gcongr; exact le_ciSup hb j)
            simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = ((⨆ k : ι, ‖(T k).toContinuousLinearMap‖) * ‖x‖) ^ 2 := by
          rw [← Finset.mul_sum, mul_pow, PiLp.norm_sq_eq_of_L2]
  · refine ciSup_le fun j ↦ ?_
    classical
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have hv := (piLpBlockDiag T).toContinuousLinearMap.le_opNorm (PiLp.single 2 j v)
    have hnormL : ‖(piLpBlockDiag T) (PiLp.single 2 j v)‖ = ‖T j v‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [hj'])
          (fun hmem ↦ absurd (Finset.mem_univ j) hmem)]
        simp
    simpa [hnormL, PiLp.norm_single] using hv

/-- Operator norm (`p = ∞`) of `T ⊗ I_m` equals `‖T‖` when `0 < m`. -/
theorem opNorm_tensorProduct_id {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E) {m : ℕ} (hm : 0 < m) :
    ‖(TensorProduct.map T
        (1 : Module.End ℂ (EuclideanSpace ℂ (Fin m)))).toContinuousLinearMap‖ =
      ‖T.toContinuousLinearMap‖ := by
  have hr :
      (TensorProduct.map T
        (1 : Module.End ℂ (EuclideanSpace ℂ (Fin m)))).toContinuousLinearMap =
      T.toContinuousLinearMap.rTensor (EuclideanSpace ℂ (Fin m)) := by
    ext z
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp
    | add z₁ z₂ hz₁ hz₂ =>
      change (TensorProduct.map T 1) (z₁ + z₂) =
        (T.toContinuousLinearMap.rTensor (EuclideanSpace ℂ (Fin m))) (z₁ + z₂)
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) hz₁ hz₂
  rw [hr]
  refine le_antisymm (ContinuousLinearMap.norm_rTensor_le _ _) ?_
  refine ContinuousLinearMap.opNorm_le_bound _
    (norm_nonneg (T.toContinuousLinearMap.rTensor (EuclideanSpace ℂ (Fin m)))) fun x ↦ ?_
  let u₀ : EuclideanSpace ℂ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ 1
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀, PiLp.norm_single]
  simpa [hu₀] using
    (T.toContinuousLinearMap.rTensor (EuclideanSpace ℂ (Fin m))).le_opNorm (x ⊗ₜ[ℂ] u₀)

private theorem tensorProduct_map_sum_smul_id {ι M N : Type*} [Fintype ι] [AddCommGroup M]
    [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (t : ι → ℂ) (f : ι → M →ₗ[ℂ] M) (z : M ⊗[ℂ] N) :
    TensorProduct.map (∑ i : ι, t i • f i) (1 : N →ₗ[ℂ] N) z =
      ∑ i : ι, t i • TensorProduct.map (f i) (1 : N →ₗ[ℂ] N) z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [LinearMap.sum_apply, TensorProduct.sum_tmul, TensorProduct.smul_tmul']
  | add _ _ hz₁ hz₂ => simp only [map_add, Finset.sum_add_distrib, smul_add, hz₁, hz₂]

private theorem universalBlockEquiv_conj_linComb {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (n : ℕ) :
    (universalBlockEquiv d n).conj (linCombTensorPowerMap A t n) =
      LinearMap.pi fun lam : ActivePartitions d n ↦
        (TensorProduct.map
          (∑ i : Fin s, t i • weylModuleAction (YoungDiagram.ofPartition lam.1) (A i))
          (1 : Module.End ℂ (EuclideanSpace ℂ (Fin (spechtDim lam.1))))).comp
          (LinearMap.proj lam) := by
  have hsmul (i : Fin s) :
      (universalBlockEquiv d n).conj (t i • tensorPowerMap (A i) n) =
        t i • weylBlockDiag d n (A i) := by
    rw [LinearEquiv.conj_apply, LinearMap.comp_smul, LinearMap.smul_comp,
      ← LinearEquiv.conj_apply, universalBlockEquiv_intertwines]
  refine LinearMap.ext fun x ↦ funext fun lam ↦ ?_
  rw [linCombTensorPowerMap_def, map_sum]
  simp_rw [hsmul]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
    weylBlockDiag_apply, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  exact (tensorProduct_map_sum_smul_id t _ (x lam)).symm

private theorem linCombTensorPower_schatten_and_opNorm {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (n : ℕ) :
    (∀ {p : ℝ}, 0 < p → Matrix.schattenNorm p (linCombTensorPower A t n) ^ p =
      ∑ lam : ActivePartitions d n, (spechtDim lam.1 : ℝ) *
        schattenRpowWithCore p (weylCore d (YoungDiagram.ofPartition lam.1))
          (∑ i : Fin s, t i • weylModuleAction (YoungDiagram.ofPartition lam.1) (A i))) ∧
    (‖linCombTensorPower A t n‖ =
      ⨆ lam : ActivePartitions d n,
        opNormWithCore (weylCore d (YoungDiagram.ofPartition lam.1))
          (∑ i : Fin s, t i • weylModuleAction (YoungDiagram.ofPartition lam.1) (A i))) := by
  let _ : ∀ lam : ActivePartitions d n,
      NormedAddCommGroup (WeylSub d (YoungDiagram.ofPartition lam.1)) :=
    fun lam ↦ (weylCore d (YoungDiagram.ofPartition lam.1)).toNormedAddCommGroup
  let _ : ∀ lam : ActivePartitions d n,
      InnerProductSpace ℂ (WeylSub d (YoungDiagram.ofPartition lam.1)) :=
    fun lam ↦ InnerProductSpace.ofCore (weylCore d (YoungDiagram.ofPartition lam.1)).toCore
  let H : ActivePartitions d n → Type _ := fun lam ↦
    WeylSub d (YoungDiagram.ofPartition lam.1) ⊗[ℂ] EuclideanSpace ℂ (Fin (spechtDim lam.1))
  let eAll : (⨂[ℂ]^n (Fin d → ℂ)) ≃ₗ[ℂ] PiLp 2 H :=
    (universalBlockEquiv d n).trans (WithLp.linearEquiv 2 ℂ (UniversalBlockSpace d n)).symm
  have hwt (lam : ActivePartitions d n) (x y : H lam) :
      weylTensorForm d (YoungDiagram.ofPartition lam.1) (spechtDim lam.1) x y = ⟪x, y⟫_ℂ := by
    induction x using TensorProduct.inductionOn with
    | add _ _ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, inner_add_left, hx₁, hx₂]
    | tmul _ _ =>
      induction y using TensorProduct.inductionOn with
      | add _ _ hy₁ hy₂ => simp only [map_add, inner_add_right, hy₁, hy₂]
      | tmul _ _ => rw [weylTensorForm_tmul, TensorProduct.inner_tmul, ← weylCore_inner]
  have heAll : ∀ x y : ⨂[ℂ]^n (Fin d → ℂ), ⟪eAll x, eAll y⟫_ℂ = (tensorPowerCore d n).inner x y :=
    fun x y ↦ by
      rw [tensorPowerCore_inner, ← universalBlockEquiv_inner d n x y, universalBlockForm_apply]
      change ∑ lam : ActivePartitions d n,
          ⟪universalBlockEquiv d n x lam, universalBlockEquiv d n y lam⟫_ℂ = _
      exact Finset.sum_congr rfl fun lam _ ↦ (hwt lam _ _).symm
  let B : ∀ lam : ActivePartitions d n,
      WeylSub d (YoungDiagram.ofPartition lam.1) →ₗ[ℂ]
        WeylSub d (YoungDiagram.ofPartition lam.1) :=
    fun lam ↦ ∑ i : Fin s, t i • weylModuleAction (YoungDiagram.ofPartition lam.1) (A i)
  have hconj : (eAll : _ →ₗ[ℂ] _) ∘ₗ linCombTensorPowerMap A t n ∘ₗ (eAll.symm : _ →ₗ[ℂ] _) =
      piLpBlockDiag (E := H) (fun lam ↦ TensorProduct.map (B lam) 1) := by
    refine LinearMap.ext fun x ↦ PiLp.ext fun lam ↦ ?_
    have hc := LinearMap.congr_fun (universalBlockEquiv_conj_linComb A t n) x.ofLp
    simpa [eAll, B, LinearEquiv.conj_apply] using congrFun hc lam
  refine ⟨fun {p} hp ↦ ?_, ?_⟩
  · rw [← schattenRpowWithCore_tensorPowerCore_linComb A t n hp,
      schattenRpowWithCore_eq_opSchattenRpow p (tensorPowerCore d n) eAll heAll, hconj,
      opSchattenRpow_piLp_blockDiag]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [opSchattenRpow_tensorProduct_id,
      schattenRpowWithCore_eq_opSchattenRpow p (weylCore d (YoungDiagram.ofPartition lam.1))
        (LinearEquiv.refl ℂ _) (fun _ _ ↦ rfl) (B lam)]
    rfl
  · rw [← opNormWithCore_tensorPowerCore_linComb A t n,
      opNormWithCore_eq_opNorm (tensorPowerCore d n) eAll heAll, hconj, opNorm_piLp_blockDiag]
    refine iSup_congr fun lam ↦ ?_
    rw [opNorm_tensorProduct_id (B lam) (spechtDim_pos lam.1)]; rfl

/-- **Corollary `cor:schurweyl-norm` (`eq:schurweyl-norm`)**: for every `0 < p < ∞` and arbitrary
matrices `A_1, …, A_s ∈ M_d(ℂ)`,
`‖∑_i t_i A_i^{⊗ n}‖_p^p = ∑_{λ ⊢ n, ℓ(λ) ≤ d} f^λ ‖∑_i t_i 𝕊_λ(A_i)‖_p^p`. -/
theorem schattenRpow_linCombTensorPower_eq_sum_weyl {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (n : ℕ)
    {p : ℝ} (hp : 0 < p) :
    Matrix.schattenNorm p (linCombTensorPower A t n) ^ p =
      ∑ lam : ActivePartitions d n, (spechtDim lam.1 : ℝ) *
        schattenRpowWithCore p (weylCore d (YoungDiagram.ofPartition lam.1))
          (∑ i : Fin s, t i • weylModuleAction (YoungDiagram.ofPartition lam.1) (A i)) :=
  (linCombTensorPower_schatten_and_opNorm A t n).1 hp

/-- **Operator-norm remark (`p = ∞`)**: for `p = ∞`, the unitary Schur–Weyl block decomposition
gives `‖∑_i t_i A_i^{⊗ n}‖_∞ = sup_{λ ⊢ n, ℓ(λ) ≤ d} ‖∑_i t_i 𝕊_λ(A_i)‖_∞`. -/
theorem l2_opNorm_linCombTensorPower_eq_iSup_weyl {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (n : ℕ) :
    ‖linCombTensorPower A t n‖ =
      ⨆ lam : ActivePartitions d n,
        opNormWithCore (weylCore d (YoungDiagram.ofPartition lam.1))
          (∑ i : Fin s, t i • weylModuleAction (YoungDiagram.ofPartition lam.1) (A i)) :=
  (linCombTensorPower_schatten_and_opNorm A t n).2

/-- Finite-maximum form of the `p = ∞` operator-norm identity for `1 ≤ d`. -/
theorem l2_opNorm_linCombTensorPower_eq_sup'_weyl {d s : ℕ} (hd : 1 ≤ d)
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (n : ℕ) :
    ‖linCombTensorPower A t n‖ =
      let _ := activePartitions_nonempty hd n
      Finset.univ.sup' Finset.univ_nonempty fun lam : ActivePartitions d n ↦
        opNormWithCore (weylCore d (YoungDiagram.ofPartition lam.1))
          (∑ i : Fin s, t i • weylModuleAction (YoungDiagram.ofPartition lam.1) (A i)) := by
  have := activePartitions_nonempty hd n
  rw [l2_opNorm_linCombTensorPower_eq_iSup_weyl]
  exact (Finset.sup'_univ_eq_ciSup _).symm

end SchattenNormAndOpNorm

end Papers.arxiv_2609_04341
