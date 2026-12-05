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

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2609_04341.ElementaryTensor
public import Papers.arxiv_2609_04341.UnitaryDecomp
public import Papers.arxiv_2609_04341.VirtualFunctionals
public import TauCeti.LinearAlgebra.SymmetricPower.Basic
public import TauCeti.LinearAlgebra.SymmetricPower.Basis
public import TauCeti.RepresentationTheory.ClassicalGroups.Determinant
public import TauCeti.RepresentationTheory.ClassicalGroups.ExtremeShape
public import TauCeti.RepresentationTheory.ClassicalGroups.Rational
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.TensorPower.Form

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Finsupp.Multiset
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Data.Sym.Basic
import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic

/-!
# Explicit symmetric-power matrices and sparse coefficient tables

Formalizes Section 6 of `arXiv:2609.04341`:

1. **Occupation-number orthonormal basis** (`eq:sym-dimension`): constructs the canonical
   `U(d)`-invariant inner product `symPowerCore` on `Sym^k(ℂ^d)` and the normalized
   occupation-number orthonormal basis `symOccBasis` indexed by `occVectors d k`.
2. **Matrix entries of `Sym^k(A)`** (`prop:sym-entry`, `eq:sym-entry`): expresses the matrix of
   `SymmetricPower.map A.mulVecLin` in `symOccBasis` via contingency tables `ℰ(α, β)` with row
   sums `α` and column sums `β`.
3. **Sparse coefficient tables** (`eq:sparse-evaluation`): extracts the matrix-independent sparse
   coefficient table `sparseCoeffMatrix d k` and monomial vector `monomialVec d k A` so that
   `vec(Sym^k(A)) = C_{d,k} m_{d,k}(A)`.
4. **Tensor-product matrix bridge**: evaluates `Phi_p` and `Delta` on
   `det^m ⊗ Sym^u ⊗ Sym^v` as the Schatten `p`-norm `p`-th power and determinant of explicit
   Kronecker-product matrices, together with the `d = 3` integer key-weight aggregation.

## Main declarations

* `symEquivOccVectors`, `symDim_eq_card_occVectors`: bijection `Sym (Fin d) k ≃ occVectors d k`
  and dimension identity `eq:sym-dimension`.
* `symPowerForm`, `symPowerCore`, `isUnitaryCore_symPowerCore`: canonical `U(d)`-invariant
  Hermitian inner product on `Sym[ℂ]^k (Fin d → ℂ)`.
* `occFactorial`, `symOccBasis`: occupation-number orthonormal basis of `Sym[ℂ]^k (Fin d → ℂ)`.
* `contingencyTables`, `matrixFactorial`, `symPowerMatrix`,
  `toMatrix_symOccBasis_symPowerMap`, `symPowerMatrix_one`, `symPowerMatrix_mul`: explicit entry
  formula `prop:sym-entry` (`eq:sym-entry`) and functorial identities.
* `gammaIndices`, `card_gammaIndices`, `monomialVec`, `sparseCoeffMatrix`,
  `mulVec_sparseCoeffMatrix_monomialVec`: sparse online evaluation `eq:sparse-evaluation`.
* `tprodCore`, `isUnitaryCore_tprod`, `detPowerCore`, `isUnitaryCore_detPowerRep`,
  `detPowerSymTprodCore`, `isUnitaryCore_detPowerSymTprodCore`,
  `Phi_p_detPower_symPower_tprod_eq_matrix`, `Delta_detPower_symPower_tprod_eq_matrix`: matrix
  bridge for `Φ_p` and `Δ` on `det^m ⊗ Sym^u ⊗ Sym^v`.
* `d3AggregatedWeight`, `d3AggregatedKeys`, `sum_d3AggregatedKeys_eq`: exact integer aggregation
  of virtual keys for `d = 3`.

## Source correspondence

Corresponds to `final_version.tex`, Section 6 (`L669–808`):
* `\label{eq:sym-dimension}`: `symDim_eq_card_occVectors`.
* `\label{prop:sym-entry}`, `\label{eq:sym-entry}`: `contingencyTables`, `symPowerMatrix`,
  `toMatrix_symOccBasis_symPowerMap`.
* `\label{eq:sparse-evaluation}`: `gammaIndices`, `card_gammaIndices`, `monomialVec`,
  `sparseCoeffMatrix`, `mulVec_sparseCoeffMatrix_monomialVec`.

## Formalization Notes

None.
-/

public section

open Module
open scoped ComplexOrder InnerProductSpace Kronecker Matrix Nat TensorProduct

namespace Papers.arxiv_2609_04341

section OccupationHelpers

/-- Generalized occupation-count vector of a tuple `u : Fin k → ι`. -/
private def occCount {ι : Type*} [DecidableEq ι] {k : ℕ}
    (u : Fin k → ι) : ι → ℕ :=
  fun j ↦ (Finset.univ.filter fun i : Fin k ↦ u i = j).card

private theorem occCount_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (u : Fin k → ι) : ∑ j : ι, occCount u j = k := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k)))
    (t := (Finset.univ : Finset ι)) (f := u) (fun _ _ ↦ Finset.mem_univ _)
  simpa [occCount] using h.symm

private theorem occCount_comp_perm {ι : Type*} [DecidableEq ι] {k : ℕ}
    (u : Fin k → ι) (σ : Equiv.Perm (Fin k)) : occCount (u ∘ σ) = occCount u := by
  ext j
  dsimp only [occCount]
  refine Finset.card_bij (fun i _ ↦ σ i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun i hi ↦ ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_filter.mp hi).2⟩, by simp⟩)

private theorem prod_comp_eq_prod_pow_occCount {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommMonoid R] {k : ℕ} (β : ι → R) (u : Fin k → ι) :
    ∏ i : Fin k, β (u i) = ∏ j : ι, β j ^ occCount u j := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin k)))
    (t := (Finset.univ : Finset ι)) (g := u) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  calc
    ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ u i = j), β (u i)
      = ∏ _i ∈ Finset.univ.filter (fun i : Fin k ↦ u i = j), β j :=
        Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    _ = β j ^ occCount u j := Finset.prod_const _

private theorem card_filter_occCount_eq_multinomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {α : ι → ℕ} (hα : ∑ j : ι, α j = k) :
    (Finset.univ.filter fun u : Fin k → ι ↦ occCount u = α).card =
      Nat.multinomial Finset.univ α := by
  let e : (ι → ℕ) ≃ (ι →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  have hmon (m : ι → ℕ) :
      ∏ j : ι, (MvPolynomial.X j : MvPolynomial ι ℕ) ^ m j =
        MvPolynomial.monomial (e m) (1 : ℕ) := by
    have hX (j : ι) :
        (MvPolynomial.X j : MvPolynomial ι ℕ) ^ m j =
          MvPolynomial.monomial (Finsupp.single j (m j)) (1 : ℕ) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single,
        smul_eq_mul, mul_one]
    have he_sum : ∑ j : ι, Finsupp.single j (m j) = e m := by
      ext j
      simp [e, Finsupp.single_apply]
    simp_rw [hX]
    rw [← MvPolynomial.monomial_sum_one, he_sum]
  have h1 :
      (∑ j : ι, (MvPolynomial.X j : MvPolynomial ι ℕ)) ^ k =
        ∑ m ∈ Finset.piAntidiag Finset.univ k,
          MvPolynomial.C (Nat.multinomial Finset.univ m) *
            MvPolynomial.monomial (e m) (1 : ℕ) := by
    rw [Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hmon m, ← MvPolynomial.C_eq_natCast, Nat.cast_id]
  have h2 :
      (∑ j : ι, (MvPolynomial.X j : MvPolynomial ι ℕ)) ^ k =
        ∑ u : Fin k → ι, MvPolynomial.monomial (e (occCount u)) (1 : ℕ) := by
    calc
      (∑ j : ι, (MvPolynomial.X j : MvPolynomial ι ℕ)) ^ k
        = ∏ _i : Fin k, ∑ j : ι, MvPolynomial.X j := by simp
      _ = ∑ u : Fin k → ι, ∏ i : Fin k, MvPolynomial.X (u i) :=
          Fintype.prod_sum fun _ j ↦ MvPolynomial.X j
      _ = ∑ u : Fin k → ι, MvPolynomial.monomial (e (occCount u)) (1 : ℕ) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [prod_comp_eq_prod_pow_occCount MvPolynomial.X u, hmon (occCount u)]
  have hcoeff := congrArg (fun p : MvPolynomial ι ℕ ↦ p.coeff (e α)) (h2.symm.trans h1)
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
    e.injective.eq_iff, mul_ite, mul_one, mul_zero] at hcoeff
  have hlhs :
      (∑ u : Fin k → ι, if occCount u = α then (1 : ℕ) else 0) =
        (Finset.univ.filter fun u : Fin k → ι ↦ occCount u = α).card := by
    rw [Finset.card_filter]
  have hrhs :
      (∑ m ∈ Finset.piAntidiag Finset.univ k,
          if m = α then Nat.multinomial Finset.univ m else 0) =
        Nat.multinomial Finset.univ α := by
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_piAntidiag, hα]
  rw [hlhs, hrhs] at hcoeff
  exact hcoeff

private theorem occCount_eq_iff_sym_ofFn {ι : Type*} [DecidableEq ι] {k : ℕ}
    (u w : Fin k → ι) : occCount u = occCount w ↔ Sym.ofFn u = Sym.ofFn w := by
  constructor
  · intro h
    refine Subtype.ext (Multiset.ext.mpr fun j ↦ ?_)
    simp only [Sym.val_eq_coe, Sym.count_coe_ofFn]
    exact congr_fun h j
  · intro h
    ext j
    have hc := congrArg (fun s : Sym ι k ↦ Multiset.count j (s : Multiset ι)) h
    simpa [Sym.count_coe_ofFn, occCount] using hc

private theorem card_perm_comp_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {u w : Fin k → ι} (h : occCount u = occCount w) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ u ∘ σ = w).card =
      ∏ j : ι, (occCount u j)! := by
  obtain ⟨σ₀, hσ₀⟩ := Sym.ofFn_eq_ofFn_iff.mp ((occCount_eq_iff_sym_ofFn u w).mp h)
  let eStab :
      {σ : Equiv.Perm (Fin k) // u ∘ σ = w} ≃ {τ : Equiv.Perm (Fin k) // u ∘ τ = u} :=
    { toFun := fun ⟨σ, hσ⟩ ↦ ⟨σ * σ₀⁻¹, by
        ext i
        have h1 := congr_fun hσ (σ₀.symm i)
        have h2 := congr_fun hσ₀ (σ₀.symm i)
        simpa [Equiv.Perm.mul_apply] using h1.trans h2.symm⟩
      invFun := fun ⟨τ, hτ⟩ ↦ ⟨τ * σ₀, by
        ext i
        have h1 := congr_fun hτ (σ₀ i)
        have h2 := congr_fun hσ₀ i
        simpa [Equiv.Perm.mul_apply] using h1.trans h2⟩
      left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨τ, _⟩ ↦ Subtype.ext (by simp) }
  let eFib :
      {τ : Equiv.Perm (Fin k) // u ∘ τ = u} ≃ ∀ j : ι, Equiv.Perm {i : Fin k // u i = j} :=
    { toFun := fun ⟨τ, hτ⟩ j ↦
        { toFun := fun i ↦ ⟨τ i.1, (congr_fun hτ i.1).trans i.2⟩
          invFun := fun i ↦ ⟨τ⁻¹ i.1, by
            have h1 : u (τ (τ⁻¹ i.1)) = u (τ⁻¹ i.1) := congr_fun hτ (τ⁻¹ i.1)
            have h2 : τ (τ⁻¹ i.1) = i.1 := by simp
            rw [h2] at h1
            exact h1.symm.trans i.2⟩
          left_inv := fun i ↦ Subtype.ext (by simp)
          right_inv := fun i ↦ Subtype.ext (by simp) }
      invFun := fun f ↦
        ⟨(Equiv.sigmaFiberEquiv u).symm.trans
            ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv u)), by
          ext i
          simpa [Equiv.sigmaFiberEquiv, Equiv.sigmaCongrRight] using (f (u i) ⟨i, rfl⟩).2⟩
      left_inv := fun ⟨τ, _⟩ ↦ Subtype.ext (Equiv.ext fun i ↦ by simp [Equiv.sigmaFiberEquiv])
      right_inv := fun f ↦ funext fun j ↦ Equiv.ext fun ⟨i, hi⟩ ↦ Subtype.ext (by
        subst hi
        simp [Equiv.sigmaFiberEquiv]) }
  have hcard :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ u ∘ σ = w).card =
        Fintype.card {σ : Equiv.Perm (Fin k) // u ∘ σ = w} := by
    simp [Fintype.card_subtype]
  rw [hcard, Fintype.card_congr (eStab.trans eFib), Fintype.card_pi]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.card_perm, Fintype.card_subtype]
  rfl

end OccupationHelpers

section SymOccBasis

/-- Canonical bijection `Sym (Fin d) k ≃ occVectors d k`. -/
noncomputable def symEquivOccVectors (d k : ℕ) : Sym (Fin d) k ≃ occVectors d k :=
  (Sym.equivNatSumOfFintype (Fin d) k).trans
    (Equiv.subtypeEquivRight fun _ ↦ mem_occVectors.symm)

private theorem symEquivOccVectors_ofFn {d k : ℕ} (u : Fin k → Fin d) :
    (symEquivOccVectors d k (Sym.ofFn u) : Fin d → ℕ) = occCount u := by
  ext j
  change (Sym.equivNatSumOfFintype (Fin d) k (Sym.ofFn u) : Fin d → ℕ) j = occCount u j
  rw [Sym.coe_equivNatSumOfFintype_apply_apply, Sym.count_coe_ofFn]
  rfl

/-- Symmetric-power dimension identity `eq:sym-dimension`:
for `1 ≤ d`, `symDim d k = (occVectors d k).card`. -/
theorem symDim_eq_card_occVectors {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    symDim d k = (occVectors d k).card := by
  rw [symDim_def, card_occVectors hd k]

/-- Canonical `U(d)`-invariant Hermitian sesquilinear form on `Sym[ℂ]^k(Fin d → ℂ)`,
normalized by `(k!)⁻¹` so that the symmetrized standard basis vectors have squared norm `α!`. -/
noncomputable def symPowerForm (d k : ℕ) :
    Sym[ℂ]^k(Fin d → ℂ) →ₗ⋆[ℂ] Sym[ℂ]^k(Fin d → ℂ) →ₗ[ℂ] ℂ :=
  (k.factorial : ℂ)⁻¹ •
    (((TauCeti.tensorPowerForm (𝕜 := ℂ) d k).comp
        (SymmetricPower.toTensorPower ℂ (Fin k) (Fin d → ℂ))).compl₂
      (SymmetricPower.toTensorPower ℂ (Fin k) (Fin d → ℂ)))

/-- Evaluation of `symPowerForm`. -/
@[simp]
theorem symPowerForm_apply (d k : ℕ) (x y : Sym[ℂ]^k(Fin d → ℂ)) :
    symPowerForm d k x y =
      (k.factorial : ℂ)⁻¹ *
        TauCeti.tensorPowerForm (𝕜 := ℂ) d k
          (SymmetricPower.toTensorPower ℂ (Fin k) (Fin d → ℂ) x)
          (SymmetricPower.toTensorPower ℂ (Fin k) (Fin d → ℂ) y) :=
  (rfl)

/-- `symPowerForm d k` is Hermitian symmetric. -/
theorem isSymm_symPowerForm (d k : ℕ) : (symPowerForm d k).IsSymm where
  eq x y := by
    rw [symPowerForm_apply, symPowerForm_apply, map_mul, map_inv₀, map_natCast,
      (TauCeti.isSymm_tensorPowerForm (𝕜 := ℂ) (n := d) (d := k)).eq]

/-- `symPowerForm d k` is positive definite. -/
theorem symPowerForm_apply_self_pos (d k : ℕ) {x : Sym[ℂ]^k(Fin d → ℂ)} (hx : x ≠ 0) :
    0 < symPowerForm d k x x := by
  have hunit : IsUnit ((Fintype.card (Fin k)).factorial : ℂ) := by
    rw [Fintype.card_fin]
    exact IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hx' : SymmetricPower.toTensorPower ℂ (Fin k) (Fin d → ℂ) x ≠ 0 := by
    intro h0
    apply hx
    exact SymmetricPower.toTensorPower_injective hunit (h0.trans (map_zero _).symm)
  have hpos := TauCeti.tensorPowerForm_apply_self_pos hx'
  have hinv : (0 : ℂ) < (k.factorial : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.zero_lt_real]
    exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))
  rw [symPowerForm_apply]
  exact mul_pos hinv hpos

/-- Canonical `InnerProductSpace.Core ℂ` on `Sym[ℂ]^k(Fin d → ℂ)` induced by
`symPowerForm d k`. -/
@[instance_reducible]
noncomputable def symPowerCore (d k : ℕ) : InnerProductSpace.Core ℂ (Sym[ℂ]^k(Fin d → ℂ)) :=
  coreOfHermitianForm (symPowerForm d k) (isSymm_symPowerForm d k)
    (fun _ hx ↦ symPowerForm_apply_self_pos d k hx)

/-- Evaluation of `symPowerCore` inner product. -/
theorem symPowerCore_inner (d k : ℕ) (x y : Sym[ℂ]^k(Fin d → ℂ)) :
    (symPowerCore d k).inner x y = symPowerForm d k x y :=
  coreOfHermitianForm_inner _ _ _ x y

/-- `symPowerCore d k` is `U(d)`-invariant for `TauCeti.symPowerRep ℂ d k`. -/
theorem isUnitaryCore_symPowerCore (d k : ℕ) :
    IsUnitaryCore (TauCeti.symPowerRep ℂ d k) (symPowerCore d k) := by
  rw [isUnitaryCore_iff]
  intro U x y
  have hmap : ∀ z : Sym[ℂ]^k(Fin d → ℂ),
      SymmetricPower.toTensorPower ℂ (Fin k) (Fin d → ℂ)
          (TauCeti.symPowerRep ℂ d k (Unitary.toUnits U) z) =
        TauCeti.tensorPowerRep ℂ d k (Unitary.toUnits U)
          (SymmetricPower.toTensorPower ℂ (Fin k) (Fin d → ℂ) z) := fun z ↦ by
    have h := LinearMap.congr_fun
      ((TauCeti.symPowerToTensorPower ℂ d k).isIntertwining' (Unitary.toUnits U)) z
    simpa [TauCeti.symPowerToTensorPower_toLinearMap] using h
  simp only [symPowerCore_inner, symPowerForm_apply, hmap]
  congr 1
  rw [← tensorPowerCore_inner, ← tensorPowerCore_inner]
  exact (isUnitaryCore_iff _ (tensorPowerCore d k)).mp (isUnitaryCore_tensorPowerCore d k) U _ _

/-- Occupation-vector factorial `α! = ∏ j, (α j)!`. -/
def occFactorial {d : ℕ} (α : Fin d → ℕ) : ℕ :=
  ∏ j : Fin d, (α j)!

/-- Definitional expansion of `occFactorial`. -/
theorem occFactorial_def {d : ℕ} (α : Fin d → ℕ) :
    occFactorial α = ∏ j : Fin d, (α j)! :=
  (rfl)

/-- Every `occFactorial α` is strictly positive. -/
theorem occFactorial_pos {d : ℕ} (α : Fin d → ℕ) : 0 < occFactorial α :=
  Finset.prod_pos fun j _ ↦ Nat.factorial_pos (α j)

private theorem toTensorPower_symBasis {d k : ℕ} (α : occVectors d k) :
    SymmetricPower.toTensorPower ℂ (Fin k) (Fin d → ℂ)
        ((Pi.basisFun ℂ (Fin d)).symmetricPower k ((symEquivOccVectors d k).symm α)) =
      (occFactorial α.1 : ℂ) •
        ∑ w ∈ Finset.univ.filter (fun w : Fin k → Fin d ↦ occCount w = α.1),
          TauCeti.tensorPowerBasis ℂ d k w := by
  obtain ⟨u, hu⟩ := Sym.ofFn_surjective ((symEquivOccVectors d k).symm α)
  have hu_occ : occCount u = α.1 := by
    have h1 := symEquivOccVectors_ofFn u
    rw [hu, Equiv.apply_symm_apply] at h1
    exact h1.symm
  rw [Module.Basis.symmetricPower_apply, ← hu, SymmetricPower.tprodOfSym_ofFn,
    SymmetricPower.toTensorPower_tprod]
  have hterm (σ : Equiv.Perm (Fin k)) :
      (⨂ₜ[ℂ] i : Fin k, Pi.basisFun ℂ (Fin d) (u (σ i))) =
        TauCeti.tensorPowerBasis ℂ d k (u ∘ σ) := by
    rw [TauCeti.tensorPowerBasis_apply]
    simp [Pi.basisFun_apply]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Equiv.Perm (Fin k))))
    (t := Finset.univ.filter fun w : Fin k → Fin d ↦ occCount w = α.1)
    (g := fun σ ↦ u ∘ σ)
    (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [occCount_comp_perm, hu_occ]⟩),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw_eq : occCount u = occCount w := hu_occ.trans (Finset.mem_filter.mp hw).2.symm
  rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2],
    Finset.sum_const, card_perm_comp_eq hw_eq, ← Nat.cast_smul_eq_nsmul ℂ,
    occFactorial_def, hu_occ]

/-- Unnormalized occupation-number linear basis of `Sym[ℂ]^k(Fin d → ℂ)`, normalized by
`√(α!)⁻¹`. -/
private noncomputable def symOccLinearBasis (d k : ℕ) :
    Module.Basis (occVectors d k) ℂ (Sym[ℂ]^k(Fin d → ℂ)) :=
  (((Pi.basisFun ℂ (Fin d)).symmetricPower k).reindex (symEquivOccVectors d k)).isUnitSMul
    (fun α ↦ IsUnit.mk0 _ <| inv_ne_zero <| Complex.ofReal_ne_zero.mpr <|
      ne_of_gt <| Real.sqrt_pos.mpr <| Nat.cast_pos.mpr <| occFactorial_pos α.1)

private theorem symOccLinearBasis_apply (d k : ℕ) (α : occVectors d k) :
    symOccLinearBasis d k α =
      (Real.sqrt (occFactorial α.1 : ℝ) : ℂ)⁻¹ •
        ((Pi.basisFun ℂ (Fin d)).symmetricPower k ((symEquivOccVectors d k).symm α)) := by
  rw [symOccLinearBasis, Module.Basis.isUnitSMul_apply, Module.Basis.reindex_apply]

private lemma tensorPowerForm_tensorPowerBasis (d k : ℕ) (w₁ w₂ : Fin k → Fin d) :
    TauCeti.tensorPowerForm (𝕜 := ℂ) d k (TauCeti.tensorPowerBasis ℂ d k w₁)
        (TauCeti.tensorPowerBasis ℂ d k w₂) =
      if w₁ = w₂ then (1 : ℂ) else 0 := by
  rw [TauCeti.tensorPowerForm_apply, Module.Basis.repr_self, Module.Basis.repr_self,
    Finset.sum_eq_single w₁]
  · simp [Finsupp.single_apply, eq_comm]
  · intro x _ hx
    simp [Finsupp.single_apply, hx.symm]
  · intro h
    exact absurd (Finset.mem_univ w₁) h

section LocalInner

/-- Canonical `NormedAddCommGroup` on `Sym[ℂ]^k(Fin d → ℂ)` induced by `symPowerCore d k`. -/
@[expose, instance_reducible, local instance]
noncomputable def instNormedAddCommGroupSymPower (d k : ℕ) :
    NormedAddCommGroup (Sym[ℂ]^k(Fin d → ℂ)) :=
  (symPowerCore d k).toNormedAddCommGroup

/-- Canonical `InnerProductSpace ℂ` on `Sym[ℂ]^k(Fin d → ℂ)` induced by `symPowerCore d k`. -/
@[expose, instance_reducible, local instance]
noncomputable def instInnerProductSpaceSymPower (d k : ℕ) :
    InnerProductSpace ℂ (Sym[ℂ]^k(Fin d → ℂ)) :=
  InnerProductSpace.ofCore (symPowerCore d k).toCore

private theorem orthonormal_symOccLinearBasis (d k : ℕ) :
    Orthonormal ℂ (symOccLinearBasis d k) := by
  classical
  rw [orthonormal_iff_ite]
  intro α β
  change (symPowerCore d k).inner (symOccLinearBasis d k α) (symOccLinearBasis d k β) =
    if α = β then 1 else 0
  rw [symPowerCore_inner, symPowerForm_apply, symOccLinearBasis_apply, symOccLinearBasis_apply,
    map_smul (SymmetricPower.toTensorPower ℂ (Fin k) (Fin d → ℂ)),
    map_smul (SymmetricPower.toTensorPower ℂ (Fin k) (Fin d → ℂ)),
    toTensorPower_symBasis, toTensorPower_symBasis]
  simp only [LinearMap.map_smulₛₗ, RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul,
    map_inv₀, Complex.conj_ofReal, map_natCast]
  simp_rw [map_sum, LinearMap.sum_apply, tensorPowerForm_tensorPowerBasis]
  by_cases hαβ : α = β
  · subst hαβ
    simp only [↓reduceIte]
    let S := Finset.univ.filter (fun w : Fin k → Fin d ↦ occCount w = α.1)
    have hsum_card :
        (∑ w₂ ∈ S, ∑ w₁ ∈ S, if w₁ = w₂ then (1 : ℂ) else 0) = (S.card : ℂ) := by
      have hrow : ∀ w₂ ∈ S, (∑ w₁ ∈ S, if w₁ = w₂ then (1 : ℂ) else 0) = (1 : ℂ) := by
        intro w₂ hw₂
        rw [Finset.sum_ite_eq' S w₂ (fun _ ↦ (1 : ℂ))]
        simp [hw₂]
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : S.card = Nat.multinomial Finset.univ α.1 :=
      card_filter_occCount_eq_multinomial (mem_occVectors.mp α.2)
    have hspec : (occFactorial α.1 : ℂ) * (S.card : ℂ) = (k.factorial : ℂ) := by
      rw [hcard]
      exact_mod_cast (mul_comm (occFactorial α.1) (Nat.multinomial Finset.univ α.1)).trans
        (occVectors_multinomial_spec α)
    have hfac_ne : (occFactorial α.1 : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (occFactorial_pos α.1).ne'
    have hk_ne : (k.factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hsq : (Real.sqrt (occFactorial α.1 : ℝ) : ℂ) ^ 2 = (occFactorial α.1 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    change (k.factorial : ℂ)⁻¹ * _ = 1
    rw [show (∑ w₂ ∈ Finset.univ.filter (fun w : Fin k → Fin d ↦ occCount w = α.1),
        ∑ w₁ ∈ Finset.univ.filter (fun w : Fin k → Fin d ↦ occCount w = α.1),
          if w₁ = w₂ then (1 : ℂ) else 0) = (S.card : ℂ) from hsum_card]
    calc
      _ = ((k.factorial : ℂ)⁻¹ * ((occFactorial α.1 : ℂ) * (S.card : ℂ))) *
            (((Real.sqrt (occFactorial α.1 : ℝ) : ℂ) ^ 2)⁻¹ * (occFactorial α.1 : ℂ)) := by ring
      _ = ((k.factorial : ℂ)⁻¹ * (k.factorial : ℂ)) *
            ((occFactorial α.1 : ℂ)⁻¹ * (occFactorial α.1 : ℂ)) := by rw [hspec, hsq]
      _ = 1 := by rw [inv_mul_cancel₀ hk_ne, inv_mul_cancel₀ hfac_ne, mul_one]
  · simp only [hαβ, ↓reduceIte]
    have hzero :
        (∑ w₂ ∈ Finset.univ.filter (fun w : Fin k → Fin d ↦ occCount w = β.1),
            ∑ w₁ ∈ Finset.univ.filter (fun w : Fin k → Fin d ↦ occCount w = α.1),
              if w₁ = w₂ then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun w₂ hw₂ ↦ Finset.sum_eq_zero fun w₁ hw₁ ↦ ?_
      have hne : w₁ ≠ w₂ := fun heq ↦ hαβ <| Subtype.ext <| by
        rw [← (Finset.mem_filter.mp hw₁).2, heq, (Finset.mem_filter.mp hw₂).2]
      simp [hne]
    rw [hzero]
    simp

/-- Normalized occupation-number orthonormal basis `symOccBasis d k` of `Sym[ℂ]^k(Fin d → ℂ)`
with respect to `symPowerCore d k`. -/
noncomputable def symOccBasis (d k : ℕ) :
    OrthonormalBasis (occVectors d k) ℂ (Sym[ℂ]^k(Fin d → ℂ)) :=
  (symOccLinearBasis d k).toOrthonormalBasis (orthonormal_symOccLinearBasis d k)

/-- Evaluation of `symOccBasis d k` at an occupation vector `α`. -/
theorem symOccBasis_apply (d k : ℕ) (α : occVectors d k) :
    symOccBasis d k α =
      (Real.sqrt (occFactorial α.1 : ℝ) : ℂ)⁻¹ •
        ((Pi.basisFun ℂ (Fin d)).symmetricPower k ((symEquivOccVectors d k).symm α)) := by
  rw [symOccBasis, Module.Basis.coe_toOrthonormalBasis, symOccLinearBasis_apply]

end LocalInner

end SymOccBasis

section SymmetricPowerMatrix

/-- Set `ℰ(α, β)` of nonnegative integer `d × d` matrices with row sums `α` and column sums
`β`. -/
def contingencyTables {d : ℕ} (α β : Fin d → ℕ) : Finset (Matrix (Fin d) (Fin d) ℕ) :=
  ((Fintype.piFinset fun u ↦ Finset.finAntidiagonal d (α u)).map
      (Matrix.of : (Fin d → Fin d → ℕ) ≃ Matrix (Fin d) (Fin d) ℕ).toEmbedding).filter
    fun E ↦ ∀ v, ∑ u : Fin d, E u v = β v

/-- Membership characterization for `contingencyTables`. -/
@[simp]
theorem mem_contingencyTables {d : ℕ} {α β : Fin d → ℕ} {E : Matrix (Fin d) (Fin d) ℕ} :
    E ∈ contingencyTables α β ↔
      (∀ u : Fin d, ∑ v : Fin d, E u v = α u) ∧ (∀ v : Fin d, ∑ u : Fin d, E u v = β v) := by
  simp only [contingencyTables, Finset.mem_filter, Finset.mem_map, Fintype.mem_piFinset,
    Finset.mem_finAntidiagonal, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, hcol⟩
    exact ⟨hf, hcol⟩
  · rintro ⟨hrow, hcol⟩
    exact ⟨⟨fun u v ↦ E u v, hrow, rfl⟩, hcol⟩

/-- Entrywise factorial `E! = ∏ u v, (E u v)!` of an integer matrix `E`. -/
def matrixFactorial {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ) : ℕ :=
  ∏ u : Fin d, ∏ v : Fin d, (E u v)!

/-- Definitional expansion of `matrixFactorial`. -/
theorem matrixFactorial_def {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ) :
    matrixFactorial E = ∏ u : Fin d, ∏ v : Fin d, (E u v)! :=
  (rfl)

/-- Every `matrixFactorial E` is strictly positive. -/
theorem matrixFactorial_pos {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ) : 0 < matrixFactorial E :=
  Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

/-- Explicit matrix of `Sym^k(A)` in the normalized occupation-number basis (`eq:sym-entry`). -/
noncomputable def symPowerMatrix (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (occVectors d k) (occVectors d k) ℂ :=
  Matrix.of fun α β ↦
    (Real.sqrt ((occFactorial α.1 * occFactorial β.1 : ℕ) : ℝ) : ℂ) *
      ∑ E ∈ contingencyTables α.1 β.1,
        (∏ u : Fin d, ∏ v : Fin d, A u v ^ E u v) / (matrixFactorial E : ℂ)

/-- Entry formula for `symPowerMatrix`. -/
theorem symPowerMatrix_apply (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (α β : occVectors d k) :
    symPowerMatrix d k A α β =
      (Real.sqrt ((occFactorial α.1 * occFactorial β.1 : ℕ) : ℝ) : ℂ) *
        ∑ E ∈ contingencyTables α.1 β.1,
          (∏ u : Fin d, ∏ v : Fin d, A u v ^ E u v) / (matrixFactorial E : ℂ) :=
  (rfl)

private lemma row_sum_occCount_pair {d k : ℕ} (p : Fin k → Fin d × Fin d) (u : Fin d) :
    (∑ v : Fin d, occCount p (u, v)) = occCount (Prod.fst ∘ p) u := by
  change (∑ v : Fin d, (Finset.univ.filter fun i : Fin k ↦ p i = (u, v)).card) =
    (Finset.univ.filter fun i : Fin k ↦ (p i).1 = u).card
  have h :
      (Finset.univ.filter fun i : Fin k ↦ (p i).1 = u) =
        (Finset.univ : Finset (Fin d)).biUnion
          (fun v ↦ Finset.univ.filter fun i : Fin k ↦ p i = (u, v)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Prod.ext_iff]
    exact ⟨fun h ↦ ⟨(p i).2, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
  rw [h, Finset.card_biUnion]
  intro v₁ _ v₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  have e1 := (Finset.mem_filter.mp hi₁).2
  have e2 := (Finset.mem_filter.mp hi₂).2
  exact hne (Prod.ext_iff.mp (e1.symm.trans e2)).2

private lemma col_sum_occCount_pair {d k : ℕ} (p : Fin k → Fin d × Fin d) (v : Fin d) :
    (∑ u : Fin d, occCount p (u, v)) = occCount (Prod.snd ∘ p) v := by
  change (∑ u : Fin d, (Finset.univ.filter fun i : Fin k ↦ p i = (u, v)).card) =
    (Finset.univ.filter fun i : Fin k ↦ (p i).2 = v).card
  have h :
      (Finset.univ.filter fun i : Fin k ↦ (p i).2 = v) =
        (Finset.univ : Finset (Fin d)).biUnion
          (fun u ↦ Finset.univ.filter fun i : Fin k ↦ p i = (u, v)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Prod.ext_iff]
    exact ⟨fun h ↦ ⟨(p i).1, rfl, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  rw [h, Finset.card_biUnion]
  intro u₁ _ u₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  have e1 := (Finset.mem_filter.mp hi₁).2
  have e2 := (Finset.mem_filter.mp hi₂).2
  exact hne (Prod.ext_iff.mp (e1.symm.trans e2)).1

section MatrixEntryProof

attribute [local instance] instNormedAddCommGroupSymPower instInnerProductSpaceSymPower

/-- **Proposition `prop:sym-entry` (`eq:sym-entry`)**: in the normalized occupation-number
orthonormal basis `symOccBasis d k`, the matrix of `Sym^k(A)` is `symPowerMatrix d k A`. -/
theorem toMatrix_symOccBasis_symPowerMap (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    LinearMap.toMatrix (symOccBasis d k).toBasis (symOccBasis d k).toBasis
        (SymmetricPower.map (ι := Fin k) A.mulVecLin) =
      symPowerMatrix d k A := by
  classical
  ext α β
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
  change (symPowerCore d k).inner (symOccBasis d k α)
      (SymmetricPower.map (ι := Fin k) A.mulVecLin (symOccBasis d k β)) =
    symPowerMatrix d k A α β
  have hcomp :
      SymmetricPower.toTensorPower ℂ (Fin k) (Fin d → ℂ)
          (SymmetricPower.map (ι := Fin k) A.mulVecLin
            ((Pi.basisFun ℂ (Fin d)).symmetricPower k ((symEquivOccVectors d k).symm β))) =
        PiTensorProduct.map (fun _ : Fin k ↦ A.mulVecLin)
          (SymmetricPower.toTensorPower ℂ (Fin k) (Fin d → ℂ)
            ((Pi.basisFun ℂ (Fin d)).symmetricPower k ((symEquivOccVectors d k).symm β))) :=
    LinearMap.congr_fun
      (SymmetricPower.toTensorPower_comp_map (R := ℂ) (ι := Fin k) A.mulVecLin) _
  rw [symPowerCore_inner, symPowerForm_apply, symOccBasis_apply, symOccBasis_apply,
    map_smul (SymmetricPower.map (ι := Fin k) A.mulVecLin),
    map_smul (SymmetricPower.toTensorPower ℂ (Fin k) (Fin d → ℂ)),
    map_smul (SymmetricPower.toTensorPower ℂ (Fin k) (Fin d → ℂ)),
    hcomp, toTensorPower_symBasis, toTensorPower_symBasis,
    map_smul (PiTensorProduct.map fun _ : Fin k ↦ A.mulVecLin), map_sum]
  simp_rw [Matrix.piTensorProductMap_tensorPowerBasis]
  simp only [LinearMap.map_smulₛₗ, RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul,
    map_inv₀, Complex.conj_ofReal, map_natCast]
  simp_rw [map_sum, LinearMap.sum_apply, map_smul, smul_eq_mul, tensorPowerForm_tensorPowerBasis]
  simp only [mul_ite, mul_one, mul_zero, Matrix.kroneckerPower_apply]
  let Sα := Finset.univ.filter (fun u : Fin k → Fin d ↦ occCount u = α.1)
  let Sβ := Finset.univ.filter (fun v : Fin k → Fin d ↦ occCount v = β.1)
  let edgeMat : (Fin k → Fin d × Fin d) → Matrix (Fin d) (Fin d) ℕ :=
    fun p ↦ Matrix.of fun u v ↦ occCount p (u, v)
  have hinner_sum :
      (∑ v ∈ Sβ, ∑ w : Fin k → Fin d, ∑ u ∈ Sα,
          if u = w then ∏ l : Fin k, A (w l) (v l) else 0) =
        ∑ u ∈ Sα, ∑ v ∈ Sβ, ∏ l : Fin k, A (u l) (v l) := by
    calc
      (∑ v ∈ Sβ, ∑ w : Fin k → Fin d, ∑ u ∈ Sα,
          if u = w then ∏ l : Fin k, A (w l) (v l) else 0)
        = ∑ v ∈ Sβ, ∑ u ∈ Sα, ∑ w : Fin k → Fin d,
            if u = w then ∏ l : Fin k, A (w l) (v l) else 0 := by
          refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
      _ = ∑ v ∈ Sβ, ∑ u ∈ Sα, ∏ l : Fin k, A (u l) (v l) := by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = ∑ u ∈ Sα, ∑ v ∈ Sβ, ∏ l : Fin k, A (u l) (v l) := Finset.sum_comm
  have hS_prod :
      (∑ u ∈ Sα, ∑ v ∈ Sβ, ∏ l : Fin k, A (u l) (v l)) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin k → Fin d × Fin d ↦
            edgeMat p ∈ contingencyTables α.1 β.1),
          ∏ l : Fin k, A (p l).1 (p l).2 := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun uv _ l ↦ (uv.1 l, uv.2 l)) ?_ ?_ ?_ ?_
    · intro ⟨u, v⟩ huv
      rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
      have hu' : occCount u = α.1 := (Finset.mem_filter.mp hu).2
      have hv' : occCount v = β.1 := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_contingencyTables.mpr ⟨?_, ?_⟩⟩
      · intro r
        simpa [edgeMat, Function.comp_def] using
          (row_sum_occCount_pair (fun l ↦ (u l, v l)) r).trans (congr_fun hu' r)
      · intro c
        simpa [edgeMat, Function.comp_def] using
          (col_sum_occCount_pair (fun l ↦ (u l, v l)) c).trans (congr_fun hv' c)
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      exact Prod.ext (funext fun l ↦ congrArg Prod.fst (congrFun h l))
        (funext fun l ↦ congrArg Prod.snd (congrFun h l))
    · intro p hp
      have htab := mem_contingencyTables.mp (Finset.mem_filter.mp hp).2
      refine ⟨(Prod.fst ∘ p, Prod.snd ∘ p), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun r ↦ ?_⟩
        simpa [edgeMat] using (row_sum_occCount_pair p r).symm.trans (htab.1 r)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun c ↦ ?_⟩
        simpa [edgeMat] using (col_sum_occCount_pair p c).symm.trans (htab.2 c)
      · exact funext fun _ ↦ Prod.ext rfl rfl
    · intro ⟨u, v⟩ _
      rfl
  have hfib :
      (∑ p ∈ Finset.univ.filter (fun p : Fin k → Fin d × Fin d ↦
            edgeMat p ∈ contingencyTables α.1 β.1),
          ∏ l : Fin k, A (p l).1 (p l).2) =
        ∑ E ∈ contingencyTables α.1 β.1,
          (Nat.multinomial Finset.univ (fun rc : Fin d × Fin d ↦ E rc.1 rc.2) : ℂ) *
            ∏ u : Fin d, ∏ v : Fin d, A u v ^ E u v := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun p : Fin k → Fin d × Fin d ↦
        edgeMat p ∈ contingencyTables α.1 β.1))
      (t := contingencyTables α.1 β.1) (g := edgeMat)
      (fun _ hp ↦ (Finset.mem_filter.mp hp).2)]
    refine Finset.sum_congr rfl fun E hE ↦ ?_
    have hE_sum : ∑ rc : Fin d × Fin d, E rc.1 rc.2 = k := by
      rw [Fintype.sum_prod_type]
      simp_rw [(mem_contingencyTables.mp hE).1]
      exact mem_occVectors.mp α.2
    have hfilt :
        (Finset.univ.filter (fun p : Fin k → Fin d × Fin d ↦
            edgeMat p ∈ contingencyTables α.1 β.1)).filter (fun p ↦ edgeMat p = E) =
          Finset.univ.filter (fun p : Fin k → Fin d × Fin d ↦
            occCount p = fun rc ↦ E rc.1 rc.2) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, rfl⟩
        rfl
      · intro hp
        have hep : edgeMat p = E := by
          ext r c
          exact congr_fun hp (r, c)
        exact ⟨hep ▸ hE, hep⟩
    have hterm : ∀ p ∈ (Finset.univ.filter (fun p : Fin k → Fin d × Fin d ↦
          edgeMat p ∈ contingencyTables α.1 β.1)).filter (fun p ↦ edgeMat p = E),
        (∏ l : Fin k, A (p l).1 (p l).2) = ∏ u : Fin d, ∏ v : Fin d, A u v ^ E u v := by
      intro p hp
      have hep : edgeMat p = E := (Finset.mem_filter.mp hp).2
      rw [prod_comp_eq_prod_pow_occCount (fun rc : Fin d × Fin d ↦ A rc.1 rc.2) p,
        Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun u _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
      have heuv : occCount p (u, v) = E u v := by
        simpa [edgeMat] using congrFun (congrFun hep u) v
      rw [heuv]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hfilt,
      card_filter_occCount_eq_multinomial hE_sum, nsmul_eq_mul]
  rw [hinner_sum, hS_prod, hfib]
  have hsqrt_pos_α : (0 : ℝ) < occFactorial α.1 := Nat.cast_pos.mpr (occFactorial_pos α.1)
  have hsqrt_pos_β : (0 : ℝ) < occFactorial β.1 := Nat.cast_pos.mpr (occFactorial_pos β.1)
  have hnorm_fac :
      (Real.sqrt (occFactorial α.1 : ℝ) : ℂ)⁻¹ * (Real.sqrt (occFactorial β.1 : ℝ) : ℂ)⁻¹ *
          ((occFactorial α.1 : ℂ) * (occFactorial β.1 : ℂ)) =
        (Real.sqrt ((occFactorial α.1 * occFactorial β.1 : ℕ) : ℝ) : ℂ) := by
    have ha : (Real.sqrt (occFactorial α.1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hsqrt_pos_α).ne'
    have hb : (Real.sqrt (occFactorial β.1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hsqrt_pos_β).ne'
    have hsqa : (Real.sqrt (occFactorial α.1 : ℝ) : ℂ) ^ 2 = (occFactorial α.1 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hsqrt_pos_α.le, Complex.ofReal_natCast]
    have hsqb : (Real.sqrt (occFactorial β.1 : ℝ) : ℂ) ^ 2 = (occFactorial β.1 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hsqrt_pos_β.le, Complex.ofReal_natCast]
    rw [Nat.cast_mul, Real.sqrt_mul hsqrt_pos_α.le, Complex.ofReal_mul, ← hsqa, ← hsqb]
    field_simp [ha, hb]
  rw [symPowerMatrix_apply]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  have hE_sum : ∑ rc : Fin d × Fin d, E rc.1 rc.2 = k := by
    rw [Fintype.sum_prod_type]
    simp_rw [(mem_contingencyTables.mp hE).1]
    exact mem_occVectors.mp α.2
  have hspec :
      Nat.multinomial Finset.univ (fun rc : Fin d × Fin d ↦ E rc.1 rc.2) * matrixFactorial E =
        k.factorial := by
    rw [matrixFactorial_def,
      show (∏ u : Fin d, ∏ v : Fin d, (E u v)!) = ∏ rc : Fin d × Fin d, (E rc.1 rc.2)! from
        (Fintype.prod_prod_type fun rc : Fin d × Fin d ↦ (E rc.1 rc.2)!).symm,
      mul_comm, Nat.multinomial_spec, hE_sum]
  have hspecC :
      (Nat.multinomial Finset.univ (fun rc : Fin d × Fin d ↦ E rc.1 rc.2) : ℂ) *
          (matrixFactorial E : ℂ) =
        (k.factorial : ℂ) := by
    exact_mod_cast hspec
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hE_ne : (matrixFactorial E : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (matrixFactorial_pos E).ne'
  have hcancel :
      (k.factorial : ℂ)⁻¹ *
          (Nat.multinomial Finset.univ (fun rc : Fin d × Fin d ↦ E rc.1 rc.2) : ℂ) =
        (matrixFactorial E : ℂ)⁻¹ := by
    field_simp [hk_ne, hE_ne]
    exact hspecC
  calc
    _ = ((Real.sqrt (occFactorial α.1 : ℝ) : ℂ)⁻¹ * (Real.sqrt (occFactorial β.1 : ℝ) : ℂ)⁻¹ *
            ((occFactorial α.1 : ℂ) * (occFactorial β.1 : ℂ))) *
          (((k.factorial : ℂ)⁻¹ *
            (Nat.multinomial Finset.univ (fun rc : Fin d × Fin d ↦ E rc.1 rc.2) : ℂ)) *
            ∏ u : Fin d, ∏ v : Fin d, A u v ^ E u v) := by ring
    _ = (Real.sqrt ((occFactorial α.1 * occFactorial β.1 : ℕ) : ℝ) : ℂ) *
          ((∏ u : Fin d, ∏ v : Fin d, A u v ^ E u v) / (matrixFactorial E : ℂ)) := by
        rw [hnorm_fac, hcancel, div_eq_inv_mul]

/-- `symPowerMatrix d k 1 = 1`. -/
@[simp]
theorem symPowerMatrix_one (d k : ℕ) :
    symPowerMatrix d k 1 = 1 := by
  classical
  rw [← toMatrix_symOccBasis_symPowerMap d k 1, Matrix.mulVecLin_one, SymmetricPower.map_id,
    LinearMap.toMatrix_id]

/-- Multiplicativity of `symPowerMatrix`: `Sym^k(A * B) = Sym^k(A) * Sym^k(B)`. -/
@[simp]
theorem symPowerMatrix_mul (d k : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    symPowerMatrix d k (A * B) = symPowerMatrix d k A * symPowerMatrix d k B := by
  classical
  rw [← toMatrix_symOccBasis_symPowerMap d k (A * B),
    ← toMatrix_symOccBasis_symPowerMap d k A,
    ← toMatrix_symOccBasis_symPowerMap d k B,
    Matrix.mulVecLin_mul, SymmetricPower.map_comp,
    LinearMap.toMatrix_comp (symOccBasis d k).toBasis (symOccBasis d k).toBasis
      (symOccBasis d k).toBasis]

end MatrixEntryProof

end SymmetricPowerMatrix

section SparseEvaluation

/-- Index set `Γ_{d,k} = {γ : Fin d × Fin d → ℕ | ∑ (u,v), γ(u,v) = k}` of matrix monomial
exponents of total degree `k`. -/
def gammaIndices (d k : ℕ) : Finset (Fin d × Fin d → ℕ) :=
  Finset.piAntidiag Finset.univ k

/-- Definitional expansion of `gammaIndices`. -/
theorem gammaIndices_def (d k : ℕ) :
    gammaIndices d k = Finset.piAntidiag Finset.univ k :=
  (rfl)

/-- Membership characterization for `gammaIndices`. -/
@[simp]
theorem mem_gammaIndices {d k : ℕ} {γ : Fin d × Fin d → ℕ} :
    γ ∈ gammaIndices d k ↔ ∑ p : Fin d × Fin d, γ p = k := by
  simp [gammaIndices_def, Finset.mem_piAntidiag]

/-- Cardinality `M_{d,k} = binom(k + d^2 - 1, d^2 - 1)` of `gammaIndices d k` for `1 ≤ d`. -/
theorem card_gammaIndices {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (gammaIndices d k).card = Nat.choose (k + d * d - 1) (d * d - 1) := by
  have hd2 : 1 ≤ d * d := Nat.mul_pos hd hd
  let e : gammaIndices d k ≃ occVectors (d * d) k :=
    { toFun := fun γ ↦ ⟨γ.1 ∘ finProdFinEquiv.symm, mem_occVectors.mpr <|
        (Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ ↦ rfl).trans (mem_gammaIndices.mp γ.2)⟩
      invFun := fun α ↦ ⟨α.1 ∘ finProdFinEquiv, mem_gammaIndices.mpr <|
        (Fintype.sum_equiv finProdFinEquiv _ _ fun _ ↦ rfl).trans (mem_occVectors.mp α.2)⟩
      left_inv := fun γ ↦ Subtype.ext <| funext fun p ↦
        congrArg γ.1 (finProdFinEquiv.symm_apply_apply p)
      right_inv := fun α ↦ Subtype.ext <| funext fun i ↦
        congrArg α.1 (finProdFinEquiv.apply_symm_apply i) }
  rw [← Fintype.card_coe (gammaIndices d k), Fintype.card_congr e, Fintype.card_coe,
    card_occVectors hd2 k]

/-- Monomial vector `[m_{d,k}(A)]_γ = ∏ u v, A u v ^ γ (u, v)` indexed by `gammaIndices d k`. -/
def monomialVec (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) : gammaIndices d k → ℂ :=
  fun γ ↦ ∏ u : Fin d, ∏ v : Fin d, A u v ^ γ.1 (u, v)

/-- Evaluation of `monomialVec`. -/
theorem monomialVec_apply (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (γ : gammaIndices d k) :
    monomialVec d k A γ = ∏ u : Fin d, ∏ v : Fin d, A u v ^ γ.1 (u, v) :=
  (rfl)

/-- Matrix-independent sparse coefficient matrix `C_{d,k}` flattening `Sym^k(A)` as
`C_{d,k} m_{d,k}(A)`. -/
noncomputable def sparseCoeffMatrix (d k : ℕ) :
    Matrix (occVectors d k × occVectors d k) (gammaIndices d k) ℂ :=
  Matrix.of fun p γ ↦
    (Real.sqrt ((occFactorial p.1.1 * occFactorial p.2.1 : ℕ) : ℝ) : ℂ) *
      ∑ E ∈ contingencyTables p.1.1 p.2.1,
        if (fun rc : Fin d × Fin d ↦ E rc.1 rc.2) = γ.1 then (matrixFactorial E : ℂ)⁻¹ else 0

/-- Entry formula for `sparseCoeffMatrix`. -/
theorem sparseCoeffMatrix_apply (d k : ℕ) (α β : occVectors d k) (γ : gammaIndices d k) :
    sparseCoeffMatrix d k (α, β) γ =
      (Real.sqrt ((occFactorial α.1 * occFactorial β.1 : ℕ) : ℝ) : ℂ) *
        ∑ E ∈ contingencyTables α.1 β.1,
          if (fun rc : Fin d × Fin d ↦ E rc.1 rc.2) = γ.1 then (matrixFactorial E : ℂ)⁻¹ else 0 :=
  (rfl)

/-- **Sparse evaluation identity (`eq:sparse-evaluation`)**:
`(sparseCoeffMatrix d k).mulVec (monomialVec d k A) (α, β) = symPowerMatrix d k A α β`. -/
theorem mulVec_sparseCoeffMatrix_monomialVec (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (α β : occVectors d k) :
    (sparseCoeffMatrix d k).mulVec (monomialVec d k A) (α, β) = symPowerMatrix d k A α β := by
  classical
  simp only [Matrix.mulVec, dotProduct, sparseCoeffMatrix_apply, monomialVec_apply, mul_assoc,
    ← Finset.mul_sum]
  rw [symPowerMatrix_apply]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  have hE_mem : (fun rc : Fin d × Fin d ↦ E rc.1 rc.2) ∈ gammaIndices d k := by
    rw [mem_gammaIndices, Fintype.sum_prod_type]
    simp_rw [(mem_contingencyTables.mp hE).1]
    exact mem_occVectors.mp α.2
  let γE : gammaIndices d k := ⟨fun rc ↦ E rc.1 rc.2, hE_mem⟩
  have hterm :
      (∑ γ : gammaIndices d k,
          (if (fun rc : Fin d × Fin d ↦ E rc.1 rc.2) = γ.1 then (matrixFactorial E : ℂ)⁻¹
            else 0) *
            ∏ u : Fin d, ∏ v : Fin d, A u v ^ γ.1 (u, v)) =
        ∑ γ : gammaIndices d k,
          if γ = γE then
            (matrixFactorial E : ℂ)⁻¹ * ∏ u : Fin d, ∏ v : Fin d, A u v ^ γ.1 (u, v)
          else 0 := by
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have heq : ((fun rc : Fin d × Fin d ↦ E rc.1 rc.2) = γ.1) ↔ γ = γE := by
      simp [γE, Subtype.ext_iff, eq_comm]
    by_cases h1 : (fun rc : Fin d × Fin d ↦ E rc.1 rc.2) = γ.1
    · simp [h1, heq.mp h1]
    · simp [h1, mt heq.mpr h1]
  rw [hterm, Finset.sum_ite_eq']
  simp [γE, div_eq_inv_mul]

end SparseEvaluation

section TensorProductBridge

/-- Tensor product of two `InnerProductSpace.Core ℂ` structures on `V ⊗[ℂ] W`. -/
@[instance_reducible]
noncomputable def tprodCore {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (cV : InnerProductSpace.Core ℂ V) (cW : InnerProductSpace.Core ℂ W) :
    InnerProductSpace.Core ℂ (V ⊗[ℂ] W) :=
  let _ : NormedAddCommGroup V := cV.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore cV.toCore
  let _ : NormedAddCommGroup W := cW.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ W := InnerProductSpace.ofCore cW.toCore
  InnerProductSpace.toCore

/-- Pure-tensor evaluation of `tprodCore`. -/
@[simp]
theorem tprodCore_inner_tmul {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (cV : InnerProductSpace.Core ℂ V) (cW : InnerProductSpace.Core ℂ W)
    (v₁ v₂ : V) (w₁ w₂ : W) :
    (tprodCore cV cW).inner (v₁ ⊗ₜ[ℂ] w₁) (v₂ ⊗ₜ[ℂ] w₂) = cV.inner v₁ v₂ * cW.inner w₁ w₂ :=
  (rfl)

/-- Tensor product of two `U(d)`-invariant cores is `U(d)`-invariant for `ρ.tprod σ`. -/
theorem isUnitaryCore_tprod {d : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} {σ : Representation ℂ (GL (Fin d) ℂ) W}
    {cV : InnerProductSpace.Core ℂ V} {cW : InnerProductSpace.Core ℂ W}
    (hcV : IsUnitaryCore ρ cV) (hcW : IsUnitaryCore σ cW) :
    IsUnitaryCore (ρ.tprod σ) (tprodCore cV cW) := by
  rw [isUnitaryCore_iff]
  intro U x y
  let _ : NormedAddCommGroup V := cV.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore cV.toCore
  let _ : NormedAddCommGroup W := cW.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ W := InnerProductSpace.ofCore cW.toCore
  let f : V →ₗᵢ[ℂ] V :=
    (ρ (Unitary.toUnits U)).isometryOfInner fun a b ↦ (isUnitaryCore_iff ρ cV).mp hcV U a b
  let g : W →ₗᵢ[ℂ] W :=
    (σ (Unitary.toUnits U)).isometryOfInner fun a b ↦ (isUnitaryCore_iff σ cW).mp hcW U a b
  change ⟪TensorProduct.map f.toLinearMap g.toLinearMap x,
      TensorProduct.map f.toLinearMap g.toLinearMap y⟫_ℂ = ⟪x, y⟫_ℂ
  exact TensorProduct.inner_map_map f g x y

/-- Standard `InnerProductSpace.Core ℂ ℂ`. -/
@[instance_reducible]
noncomputable def detPowerCore : InnerProductSpace.Core ℂ ℂ :=
  InnerProductSpace.toCore

/-- `detPowerCore` is `U(d)`-invariant for `TauCeti.detPowerRep ℂ d m`. -/
theorem isUnitaryCore_detPowerRep (d : ℕ) (m : ℤ) :
    IsUnitaryCore (TauCeti.detPowerRep ℂ d m) detPowerCore := by
  rw [isUnitaryCore_iff]
  intro U x y
  change ⟪TauCeti.detPowerRep ℂ d m (Unitary.toUnits U) x,
      TauCeti.detPowerRep ℂ d m (Unitary.toUnits U) y⟫_ℂ = ⟪x, y⟫_ℂ
  rw [TauCeti.detPowerRep_apply, TauCeti.detPowerRep_apply, RCLike.inner_apply,
    RCLike.inner_apply]
  let u : ℂˣ := Matrix.GeneralLinearGroup.det (Unitary.toUnits U) ^ m
  have hu_mem : ((Matrix.GeneralLinearGroup.det (Unitary.toUnits U) : ℂˣ) : ℂ) ∈ unitary ℂ := by
    change (U : Matrix (Fin d) (Fin d) ℂ).det ∈ unitary ℂ
    exact Matrix.det_of_mem_unitary U.2
  have hu_mul : star (u : ℂ) * (u : ℂ) = 1 := by
    have hg : star ((Matrix.GeneralLinearGroup.det (Unitary.toUnits U) : ℂˣ) : ℂ) *
        ((Matrix.GeneralLinearGroup.det (Unitary.toUnits U) : ℂˣ) : ℂ) = 1 :=
      Unitary.coe_star_mul_self ⟨_, hu_mem⟩
    have hu_cast : (u : ℂ) =
        ((Matrix.GeneralLinearGroup.det (Unitary.toUnits U) : ℂˣ) : ℂ) ^ m := by
      simp [u, Units.val_zpow_eq_zpow_val]
    rw [hu_cast, show ∀ z : ℂ, star z = starRingEnd ℂ z from fun _ ↦ rfl, map_zpow₀,
      ← mul_zpow, ← show ∀ z : ℂ, star z = starRingEnd ℂ z from fun _ ↦ rfl, hg, one_zpow]
  change ((u : ℂ) * y) * star ((u : ℂ) * x) = y * star x
  rw [star_mul]
  calc
    (u : ℂ) * y * (star x * star (u : ℂ)) = (star (u : ℂ) * (u : ℂ)) * (y * star x) := by ring
    _ = y * star x := by rw [hu_mul, one_mul]

/-- Canonical `U(d)`-invariant Hermitian core on `ℂ ⊗[ℂ] (Sym[ℂ]^u(Fin d → ℂ) ⊗ Sym^v)`
combining `detPowerCore`, `symPowerCore d u`, and `symPowerCore d v`. -/
@[instance_reducible]
noncomputable def detPowerSymTprodCore (d u v : ℕ) :
    InnerProductSpace.Core ℂ (ℂ ⊗[ℂ] (Sym[ℂ]^u(Fin d → ℂ) ⊗[ℂ] Sym[ℂ]^v(Fin d → ℂ))) :=
  tprodCore detPowerCore (tprodCore (symPowerCore d u) (symPowerCore d v))

/-- `detPowerSymTprodCore d u v` is `U(d)`-invariant for `det^m ⊗ Sym^u ⊗ Sym^v`. -/
theorem isUnitaryCore_detPowerSymTprodCore (d : ℕ) (m : ℤ) (u v : ℕ) :
    IsUnitaryCore
        ((TauCeti.detPowerRep ℂ d m).tprod
          ((TauCeti.symPowerRep ℂ d u).tprod (TauCeti.symPowerRep ℂ d v)))
        (detPowerSymTprodCore d u v) :=
  isUnitaryCore_tprod (isUnitaryCore_detPowerRep d m)
    (isUnitaryCore_tprod (isUnitaryCore_symPowerCore d u) (isUnitaryCore_symPowerCore d v))

section BasisBridge

attribute [local instance] instNormedAddCommGroupSymPower instInnerProductSpaceSymPower

/-- Orthonormal basis of `ℂ ⊗[ℂ] (Sym^u ⊗[ℂ] Sym^v)` indexed by
`occVectors d u × occVectors d v`. -/
noncomputable def detPowerSymTprodBasis (d u v : ℕ) :
    OrthonormalBasis (occVectors d u × occVectors d v) ℂ
      (ℂ ⊗[ℂ] (Sym[ℂ]^u(Fin d → ℂ) ⊗[ℂ] Sym[ℂ]^v(Fin d → ℂ))) :=
  ((OrthonormalBasis.singleton Unit ℂ).tensorProduct
    ((symOccBasis d u).tensorProduct (symOccBasis d v))).reindex (Equiv.punitProd _)

private lemma core_inner_add_right {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : InnerProductSpace.Core ℂ V) (x y₁ y₂ : V) :
    c.inner x (y₁ + y₂) = c.inner x y₁ + c.inner x y₂ := by
  rw [← c.conj_inner_symm x (y₁ + y₂), c.add_left, map_add, c.conj_inner_symm,
    c.conj_inner_symm]

private lemma detPowerSymTprodCore_eq_inner (d u v : ℕ)
    (x y : ℂ ⊗[ℂ] (Sym[ℂ]^u(Fin d → ℂ) ⊗[ℂ] Sym[ℂ]^v(Fin d → ℂ))) :
    (detPowerSymTprodCore d u v).inner x y = ⟪x, y⟫_ℂ := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ =>
    rw [(detPowerSymTprodCore d u v).add_left, inner_add_left, hx₁, hx₂]
  | tmul c₁ z₁ =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ hy₁ hy₂ =>
      rw [core_inner_add_right (detPowerSymTprodCore d u v), inner_add_right, hy₁, hy₂]
    | tmul c₂ z₂ =>
      induction z₁ using TensorProduct.inductionOn with
      | add a₁ a₂ ha₁ ha₂ =>
        rw [TensorProduct.tmul_add, (detPowerSymTprodCore d u v).add_left, inner_add_left,
          ha₁, ha₂]
      | tmul p₁ q₁ =>
        induction z₂ using TensorProduct.inductionOn with
        | add b₁ b₂ hb₁ hb₂ =>
          rw [TensorProduct.tmul_add, core_inner_add_right (detPowerSymTprodCore d u v),
            inner_add_right, hb₁, hb₂]
        | tmul p₂ q₂ => rfl

private lemma detPowerSymTprod_linComb_eq {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (m u v : ℕ) :
    (∑ i : Fin s, t i • polyExtension
        ((TauCeti.isPolynomialRep_detPowerRep_of_nonneg (n := d) (Int.natCast_nonneg m)).tprod
          ((TauCeti.isPolynomialRep_symPowerRep d u).tprod
            (TauCeti.isPolynomialRep_symPowerRep d v))) (A i)) =
      ∑ i : Fin s, (t i * (A i).det ^ m) •
        TensorProduct.map (1 : Module.End ℂ ℂ)
          (TensorProduct.map (SymmetricPower.map (ι := Fin u) (A i).mulVecLin)
            (SymmetricPower.map (ι := Fin v) (A i).mulVecLin)) := by
  have hDet : TauCeti.IsPolynomialRep (TauCeti.detPowerRep ℂ d m) :=
    TauCeti.isPolynomialRep_detPowerRep_of_nonneg (Int.natCast_nonneg m)
  have hSym : TauCeti.IsPolynomialRep
      ((TauCeti.symPowerRep ℂ d u).tprod (TauCeti.symPowerRep ℂ d v)) :=
    (TauCeti.isPolynomialRep_symPowerRep d u).tprod (TauCeti.isPolynomialRep_symPowerRep d v)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [polyExtension_tprod hDet hSym,
    polyExtension_tprod (TauCeti.isPolynomialRep_symPowerRep d u)
      (TauCeti.isPolynomialRep_symPowerRep d v),
    polyExtension_detPowerRep, polyExtension_symPowerRep, polyExtension_symPowerRep,
    TensorProduct.map_smul_left, smul_smul]

private lemma toMatrix_detPowerSymTprod_linComb {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (m u v : ℕ) :
    LinearMap.toMatrix (detPowerSymTprodBasis d u v).toBasis (detPowerSymTprodBasis d u v).toBasis
        (∑ i : Fin s, t i • polyExtension
          ((TauCeti.isPolynomialRep_detPowerRep_of_nonneg (n := d) (Int.natCast_nonneg m)).tprod
            ((TauCeti.isPolynomialRep_symPowerRep d u).tprod
              (TauCeti.isPolynomialRep_symPowerRep d v))) (A i)) =
      ∑ i : Fin s, (t i * (A i).det ^ m) •
        ((symPowerMatrix d u (A i)) ⊗ₖ (symPowerMatrix d v (A i))) := by
  rw [detPowerSymTprod_linComb_eq, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]
  congr 1
  let oU := symOccBasis d u
  let oV := symOccBasis d v
  let o1 := OrthonormalBasis.singleton Unit ℂ
  let o0 := o1.tensorProduct (oU.tensorProduct oV)
  have heq : detPowerSymTprodBasis d u v = o0.reindex (Equiv.punitProd _) := rfl
  ext α β
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, heq, OrthonormalBasis.repr_reindex,
    OrthonormalBasis.coe_reindex, Function.comp_apply, Equiv.punitProd_symm_apply]
  change (o0.toBasis.repr
      ((TensorProduct.map (1 : Module.End ℂ ℂ)
        (TensorProduct.map (SymmetricPower.map (ι := Fin u) (A i).mulVecLin)
          (SymmetricPower.map (ι := Fin v) (A i).mulVecLin)))
        (o0.toBasis ((), β)))) ((), α) =
    (symPowerMatrix d u (A i) ⊗ₖ symPowerMatrix d v (A i)) α β
  rw [← LinearMap.toMatrix_apply, OrthonormalBasis.toBasis_tensorProduct,
    OrthonormalBasis.toBasis_tensorProduct,
    TensorProduct.toMatrix_map o1.toBasis (oU.toBasis.tensorProduct oV.toBasis)
      o1.toBasis (oU.toBasis.tensorProduct oV.toBasis),
    TensorProduct.toMatrix_map oU.toBasis oV.toBasis oU.toBasis oV.toBasis,
    show (1 : Module.End ℂ ℂ) = LinearMap.id from rfl, LinearMap.toMatrix_id,
    toMatrix_symOccBasis_symPowerMap, toMatrix_symOccBasis_symPowerMap]
  simp

/-- **Matrix bridge for `Phi_p` on `det^m ⊗ Sym^u ⊗ Sym^v`**:
`Φ_p(det^m ⊗ Sym^u ⊗ Sym^v) = ‖∑_i t_i det(A_i)^m (Sym^u(A_i) ⊗ Sym^v(A_i))‖_p^p`. -/
theorem Phi_p_detPower_symPower_tprod_eq_matrix {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) {p : ℝ} (hp : 0 < p)
    (m u v : ℕ) :
    Phi_p A t p
        ((TauCeti.isPolynomialRep_detPowerRep_of_nonneg (n := d) (Int.natCast_nonneg m)).tprod
          ((TauCeti.isPolynomialRep_symPowerRep d u).tprod
            (TauCeti.isPolynomialRep_symPowerRep d v))) =
      Matrix.schattenNorm p
        (∑ i : Fin s, (t i * (A i).det ^ m) •
          ((symPowerMatrix d u (A i)) ⊗ₖ (symPowerMatrix d v (A i)))) ^ p := by
  let hρ :=
    (TauCeti.isPolynomialRep_detPowerRep_of_nonneg (n := d) (Int.natCast_nonneg m)).tprod
      ((TauCeti.isPolynomialRep_symPowerRep d u).tprod
        (TauCeti.isPolynomialRep_symPowerRep d v))
  let T := ∑ i : Fin s, t i • polyExtension hρ (A i)
  let b := detPowerSymTprodBasis d u v
  let M : Matrix (occVectors d u × occVectors d v) (occVectors d u × occVectors d v) ℂ :=
    ∑ i : Fin s, (t i * (A i).det ^ m) •
      ((symPowerMatrix d u (A i)) ⊗ₖ (symPowerMatrix d v (A i)))
  rw [Phi_p_eq_schattenRpowWithCore A t p hρ (detPowerSymTprodCore d u v)
    (isUnitaryCore_detPowerSymTprodCore d m u v)]
  rw [schattenRpowWithCore_eq_opSchattenRpow p (detPowerSymTprodCore d u v)
    b.repr.toLinearEquiv (fun x y ↦ by
      change ⟪b.repr x, b.repr y⟫_ℂ = (detPowerSymTprodCore d u v).inner x y
      rw [b.repr.inner_map_map, detPowerSymTprodCore_eq_inner])]
  have hconj :
      (b.repr.toLinearEquiv : _ →ₗ[ℂ] _) ∘ₗ T ∘ₗ (b.repr.toLinearEquiv.symm : _ →ₗ[ℂ] _) =
        M.toEuclideanLin := by
    let e := EuclideanSpace.basisFun (occVectors d u × occVectors d v) ℂ
    have he (i : occVectors d u × occVectors d v) : b.repr.toLinearEquiv (b i) = e.toBasis i := by
      simp [e, b]
    have hsymm (i : occVectors d u × occVectors d v) :
        b.repr.toLinearEquiv.symm (e.toBasis i) = b i :=
      b.repr.toLinearEquiv.symm_apply_eq.mpr (he i).symm
    apply (LinearMap.toMatrix e.toBasis e.toBasis).injective
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
    ext r c
    rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, hsymm c,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    change (b.repr (T (b c))) r = M r c
    dsimp only [M]
    rw [← toMatrix_detPowerSymTprod_linComb A t m u v, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis]
  rw [hconj, opSchattenRpow_toEuclideanLin hp]

/-- **Matrix bridge for `Delta` on `det^m ⊗ Sym^u ⊗ Sym^v`**:
`Δ(det^m ⊗ Sym^u ⊗ Sym^v) = det(∑_i t_i det(A_i)^m (Sym^u(A_i) ⊗ Sym^v(A_i)))`. -/
theorem Delta_detPower_symPower_tprod_eq_matrix {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (m u v : ℕ) :
    Delta A t
        ((TauCeti.isPolynomialRep_detPowerRep_of_nonneg (n := d) (Int.natCast_nonneg m)).tprod
          ((TauCeti.isPolynomialRep_symPowerRep d u).tprod
            (TauCeti.isPolynomialRep_symPowerRep d v))) =
      (∑ i : Fin s, (t i * (A i).det ^ m) •
        ((symPowerMatrix d u (A i)) ⊗ₖ (symPowerMatrix d v (A i)))).det := by
  rw [Delta_def, ← LinearMap.det_toMatrix (detPowerSymTprodBasis d u v).toBasis,
    toMatrix_detPowerSymTprod_linComb]

end BasisBridge

end TensorProductBridge

section D3Aggregation

/-- Integer aggregated weight `c_{m,u,v}` of virtual key `(m, u, v)` for `d = 3`. -/
noncomputable def d3AggregatedWeight (n m u v : ℕ) : ℤ :=
  ∑ lam : ActivePartitions 3 n,
    let μ := YoungDiagram.ofPartition lam.1
    let m' := μ.rowLen 2
    let a := μ.rowLen 0 - m'
    let b := μ.rowLen 1 - m'
    (if (m, u, v) = (m', a, b) then (spechtDim lam.1 : ℤ) else 0) -
      if 0 < b ∧ (m, u, v) = (m', a + 1, b - 1) then (spechtDim lam.1 : ℤ) else 0

/-- Definitional expansion of `d3AggregatedWeight`. -/
theorem d3AggregatedWeight_def (n m u v : ℕ) :
    d3AggregatedWeight n m u v =
      ∑ lam : ActivePartitions 3 n,
        let μ := YoungDiagram.ofPartition lam.1
        let m' := μ.rowLen 2
        let a := μ.rowLen 0 - m'
        let b := μ.rowLen 1 - m'
        (if (m, u, v) = (m', a, b) then (spechtDim lam.1 : ℤ) else 0) -
          if 0 < b ∧ (m, u, v) = (m', a + 1, b - 1) then (spechtDim lam.1 : ℤ) else 0 :=
  (rfl)

/-- Active nonzero aggregated keys `(m, u, v)` for `d = 3` and degree `n`. -/
noncomputable def d3AggregatedKeys (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.univ : Finset (ActivePartitions 3 n)).biUnion fun lam ↦
    let μ := YoungDiagram.ofPartition lam.1
    let m := μ.rowLen 2
    let a := μ.rowLen 0 - m
    let b := μ.rowLen 1 - m
    if 0 < b then {(m, a, b), (m, a + 1, b - 1)} else {(m, a, b)}).filter
      fun k ↦ d3AggregatedWeight n k.1 k.2.1 k.2.2 ≠ 0

/-- Definitional expansion of `d3AggregatedKeys`. -/
theorem d3AggregatedKeys_def (n : ℕ) :
    d3AggregatedKeys n =
      ((Finset.univ : Finset (ActivePartitions 3 n)).biUnion fun lam ↦
        let μ := YoungDiagram.ofPartition lam.1
        let m := μ.rowLen 2
        let a := μ.rowLen 0 - m
        let b := μ.rowLen 1 - m
        if 0 < b then {(m, a, b), (m, a + 1, b - 1)} else {(m, a, b)}).filter
          fun k ↦ d3AggregatedWeight n k.1 k.2.1 k.2.2 ≠ 0 :=
  (rfl)

/-- Exact integer key-weight aggregation identity for `d = 3` (`eq:d3-aggregated`). -/
theorem sum_d3AggregatedKeys_eq {α : Type*} [AddCommGroup α]
    (n : ℕ) (f : ℕ → ℕ → ℕ → α) :
    ∑ k ∈ d3AggregatedKeys n, d3AggregatedWeight n k.1 k.2.1 k.2.2 • f k.1 k.2.1 k.2.2 =
      ∑ lam : ActivePartitions 3 n,
        let μ := YoungDiagram.ofPartition lam.1
        let m := μ.rowLen 2
        let a := μ.rowLen 0 - m
        let b := μ.rowLen 1 - m
        (spechtDim lam.1 : ℤ) • (f m a b - if 0 < b then f m (a + 1) (b - 1) else 0) := by
  classical
  let allKeys : Finset (ℕ × ℕ × ℕ) :=
    (Finset.univ : Finset (ActivePartitions 3 n)).biUnion fun lam ↦
      let μ := YoungDiagram.ofPartition lam.1
      let m := μ.rowLen 2
      let a := μ.rowLen 0 - m
      let b := μ.rowLen 1 - m
      if 0 < b then {(m, a, b), (m, a + 1, b - 1)} else {(m, a, b)}
  have hdrop :
      ∑ k ∈ d3AggregatedKeys n, d3AggregatedWeight n k.1 k.2.1 k.2.2 • f k.1 k.2.1 k.2.2 =
        ∑ k ∈ allKeys, d3AggregatedWeight n k.1 k.2.1 k.2.2 • f k.1 k.2.1 k.2.2 := by
    rw [d3AggregatedKeys]
    refine Finset.sum_filter_of_ne fun k _ hne hzero ↦ hne (by simp [hzero])
  have hswap :
      (∑ k ∈ allKeys, d3AggregatedWeight n k.1 k.2.1 k.2.2 • f k.1 k.2.1 k.2.2) =
        ∑ k ∈ allKeys, ∑ lam : ActivePartitions 3 n,
          (let μ := YoungDiagram.ofPartition lam.1
           let m' := μ.rowLen 2
           let a := μ.rowLen 0 - m'
           let b := μ.rowLen 1 - m'
           (if k = (m', a, b) then (spechtDim lam.1 : ℤ) else 0) -
             if 0 < b ∧ k = (m', a + 1, b - 1) then (spechtDim lam.1 : ℤ) else 0) •
            f k.1 k.2.1 k.2.2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [d3AggregatedWeight]
    rw [Finset.sum_smul]
  rw [hdrop, hswap, Finset.sum_comm]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  dsimp only
  set μ := YoungDiagram.ofPartition lam.1
  set m := μ.rowLen 2
  set a := μ.rowLen 0 - m
  set b := μ.rowLen 1 - m
  have h1 : (m, a, b) ∈ allKeys := by
    refine Finset.mem_biUnion.mpr ⟨lam, Finset.mem_univ _, ?_⟩
    dsimp only
    split_ifs
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact Or.inl rfl
    · simp only [Finset.mem_singleton]
      rfl
  have hterm :
      (∑ k ∈ allKeys,
          ((if k = (m, a, b) then (spechtDim lam.1 : ℤ) else 0) -
            if 0 < b ∧ k = (m, a + 1, b - 1) then (spechtDim lam.1 : ℤ) else 0) •
            f k.1 k.2.1 k.2.2) =
        (∑ k ∈ allKeys, (if k = (m, a, b) then (spechtDim lam.1 : ℤ) else 0) • f k.1 k.2.1 k.2.2) -
          ∑ k ∈ allKeys,
            (if 0 < b ∧ k = (m, a + 1, b - 1) then (spechtDim lam.1 : ℤ) else 0) •
              f k.1 k.2.1 k.2.2 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
  rw [hterm]
  have hs1 :
      (∑ k ∈ allKeys, (if k = (m, a, b) then (spechtDim lam.1 : ℤ) else 0) • f k.1 k.2.1 k.2.2) =
        (spechtDim lam.1 : ℤ) • f m a b := by
    have hif :
        (∑ k ∈ allKeys, (if k = (m, a, b) then (spechtDim lam.1 : ℤ) else 0) •
            f k.1 k.2.1 k.2.2) =
          ∑ k ∈ allKeys,
            if k = (m, a, b) then (spechtDim lam.1 : ℤ) • f k.1 k.2.1 k.2.2 else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    rw [hif, Finset.sum_ite_eq']
    simp [h1]
  have hs2 :
      (∑ k ∈ allKeys,
          (if 0 < b ∧ k = (m, a + 1, b - 1) then (spechtDim lam.1 : ℤ) else 0) •
            f k.1 k.2.1 k.2.2) =
        (spechtDim lam.1 : ℤ) • (if 0 < b then f m (a + 1) (b - 1) else 0) := by
    by_cases hb : 0 < b
    · have h2 : (m, a + 1, b - 1) ∈ allKeys := by
        refine Finset.mem_biUnion.mpr ⟨lam, Finset.mem_univ _, ?_⟩
        dsimp only
        split_ifs with h
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr rfl
        · exact absurd hb h
      have hif :
          (∑ k ∈ allKeys,
              (if 0 < b ∧ k = (m, a + 1, b - 1) then (spechtDim lam.1 : ℤ) else 0) •
                f k.1 k.2.1 k.2.2) =
            ∑ k ∈ allKeys,
              if k = (m, a + 1, b - 1) then (spechtDim lam.1 : ℤ) • f k.1 k.2.1 k.2.2 else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [hb, true_and]
        split_ifs <;> simp
      rw [hif, Finset.sum_ite_eq']
      simp [h2, hb]
    · simp [hb]
  rw [hs1, hs2, smul_sub]

end D3Aggregation

end Papers.arxiv_2609_04341
