module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius A. Zeiss, "Optimal
   entanglement-assisted source coding under a balanced-difference promise", arXiv:2609.15757
   (v1), https://arxiv.org/abs/2609.15757. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import PaperLib.LinearAlgebra.SymmetricPower.Grading
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Papers.arxiv_2609_15757.Assignments
public import Papers.arxiv_2609_15757.BalancedGraph
public import Papers.arxiv_2609_15757.FourierWaves
public import Papers.arxiv_2609_15757.GraphSpectra
public import Papers.arxiv_2609_15757.SwitchingBound
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.MvPolynomial.Monomial

/-!
# Symmetric-Power Fourier Representation, Circulant Coefficients, and Even-Parity Minimum Eigenvalue

This module formalizes Section 3.2 (`\label{sec:fourier-counts}`:
`\label{lem:symmetric-fourier}`, `\label{lem:coefficient-reduction}`), the completion of
`\label{lem:nonmonochromatic-bound}`, Section 5 (`\label{sec:spectral}`: attainment and full
`\label{thm:main}`), and Appendix D.3 (`\label{ex:coefficient-counting}`) from Julius A. Zeiss,
*"Optimal entanglement-assisted source coding under a balanced-difference promise"*
(`arXiv:2609.15757v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.15757».permTensorMat`, `Papers.«arxiv-2609.15757».symProjector`,
  `Papers.«arxiv-2609.15757».occupationVec`, `Papers.«arxiv-2609.15757».occupationKet`,
  `Papers.«arxiv-2609.15757».orthonormal_occupationKet`,
  `Papers.«arxiv-2609.15757».symProjector_mulVec_occupationVec`,
  `Papers.«arxiv-2609.15757».fourierMatrix`, `Papers.«arxiv-2609.15757».fourierTensorMat`.
* `Papers.«arxiv-2609.15757».symToPoly`, `Papers.«arxiv-2609.15757».phaseGenPoly`,
  `Papers.«arxiv-2609.15757».symToPoly_map_fourierLinMap_balanced`,
  `Papers.«arxiv-2609.15757».coeff_phaseGenPoly`,
  `Papers.«arxiv-2609.15757».normalizedEigenvalue_eq_sym_inner_and_coeff`,
  `Papers.«arxiv-2609.15757».normalizedEigenvalue_eq_symProjector_inner`.
* `Papers.«arxiv-2609.15757».circulantZMat`, `Papers.«arxiv-2609.15757».det_circulantZMat_pow`,
  `Papers.«arxiv-2609.15757».coeff_permanent_circulantZMat_pow`,
  `Papers.«arxiv-2609.15757».coeff_permanent_circulantZMat_pow_le`,
  `Papers.«arxiv-2609.15757».normalizedEigenvalue_eq_coeff_det_div`,
  `Papers.«arxiv-2609.15757».abs_normalizedEigenvalue_le_coeff_permanent_div`,
  `Papers.«arxiv-2609.15757».normalizedEigenvalue_abs_le_of_not_isMonochromatic`.
* `Papers.«arxiv-2609.15757».attainmentFreq`,
  `Papers.«arxiv-2609.15757».normalizedEigenvalue_attainmentFreq`,
  `Papers.«arxiv-2609.15757».minAdjEigenvalue_balancedHadamardGraph_of_even`,
  `Papers.«arxiv-2609.15757».minAdjEigenvalue_balancedHadamardGraph`.
* `Papers.«arxiv-2609.15757».coeff_det_circulantZMat_three`,
  `Papers.«arxiv-2609.15757».coeff_permanent_circulantZMat_three`,
  `Papers.«arxiv-2609.15757».example_normalizedEigenvalue_three_one`.

## Source correspondence

* `\label{sec:fourier-counts}` (`\label{eq:occupation-basis}`, `\label{eq:monomial-occupation}`,
  `\label{eq:phase-generating-polynomial}`, `\label{eq:balanced-phase-product}`,
  `\label{lem:symmetric-fourier}`, `\label{eq:symmetric-fourier-eigenvalue}`,
  `\label{eq:phase-coefficient-sum}`, `\label{eq:phase-circulant-determinant}`,
  `\label{lem:coefficient-reduction}`, `\label{eq:spectrum}`):
  `symProjector`, `occupationKet`, `symProjector_mulVec_occupationVec`, `symToPoly`,
  `phaseGenPoly`, `symToPoly_map_fourierLinMap_balanced`,
  `normalizedEigenvalue_eq_sym_inner_and_coeff`, `normalizedEigenvalue_eq_symProjector_inner`,
  `circulantZMat`, `det_circulantZMat_pow`, `coeff_permanent_circulantZMat_pow`,
  `normalizedEigenvalue_eq_coeff_det_div`, `abs_normalizedEigenvalue_le_coeff_permanent_div`.
* `\label{thm:permanent}` (`\label{eq:permanent}`), `\label{lem:nonmonochromatic-bound}`
  (`\label{eq:nonconstant}`):
  `coeff_permanent_circulantZMat_pow_le`, `normalizedEigenvalue_abs_le_of_not_isMonochromatic`.
* `\label{sec:spectral}`, `\label{thm:main}`: `attainmentFreq`,
  `normalizedEigenvalue_attainmentFreq`, `minAdjEigenvalue_balancedHadamardGraph_of_even`,
  `minAdjEigenvalue_balancedHadamardGraph`.
* `\label{ex:coefficient-counting}`: `coeff_det_circulantZMat_three`,
  `coeff_permanent_circulantZMat_three`, `example_normalizedEigenvalue_three_one`.
-/

@[expose] public section

open scoped Finset BigOperators Matrix TensorProduct InnerProductSpace

namespace Papers.arxiv_2609_15757

/-! ### 1. Symmetric Schur--Weyl Sector and Occupation-Number Vectors -/

/-- The coordinate-permutation matrix $U_\pi$ on $\mathbb{C}^{\mathbb{Z}_q^n}$, sending basis
vector $|y\rangle$ to $|\pi y\rangle$. -/
def permTensorMat (q n : ℕ) (π : Equiv.Perm (Fin n)) :
    Matrix (Fin n → ZMod q) (Fin n → ZMod q) ℂ :=
  Matrix.of fun x y ↦ if x = coordPermAction π y then 1 else 0

/-- Definitional expansion of `permTensorMat`. -/
theorem permTensorMat_def (q n : ℕ) (π : Equiv.Perm (Fin n)) :
    permTensorMat q n π = Matrix.of fun x y ↦ if x = coordPermAction π y then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `permTensorMat`. -/
@[simp]
theorem permTensorMat_apply (q n : ℕ) (π : Equiv.Perm (Fin n)) (x y : Fin n → ZMod q) :
    permTensorMat q n π x y = if x = coordPermAction π y then 1 else 0 :=
  rfl

/-- Action of `permTensorMat q n π` on a vector `f` evaluates `f` at `coordPermAction π⁻¹ x`. -/
theorem permTensorMat_mulVec_apply (q n : ℕ) [NeZero q] (π : Equiv.Perm (Fin n))
    (f : (Fin n → ZMod q) → ℂ) (x : Fin n → ZMod q) :
    (permTensorMat q n π *ᵥ f) x = f (coordPermAction π⁻¹ x) := by
  simp only [Matrix.mulVec, dotProduct, permTensorMat_apply]
  have hiff : ∀ y : Fin n → ZMod q, (x = coordPermAction π y) ↔ y = coordPermAction π⁻¹ x := by
    intro y
    constructor
    · intro h
      subst h
      simp [← coordPermAction_mul]
    · intro h
      subst h
      simp [← coordPermAction_mul]
  rw [Finset.sum_eq_single (coordPermAction π⁻¹ x)]
  · simp [← coordPermAction_mul]
  · intro y _ hy
    have hne : x ≠ coordPermAction π y := fun h ↦ hy ((hiff y).mp h)
    simp [hne]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- Multiplication of permutation matrices corresponds to permutation composition. -/
theorem permTensorMat_mul (q n : ℕ) [NeZero q] (π σ : Equiv.Perm (Fin n)) :
    permTensorMat q n π * permTensorMat q n σ = permTensorMat q n (π * σ) := by
  ext x y
  simp only [Matrix.mul_apply, permTensorMat_apply, coordPermAction_mul]
  rw [Finset.sum_eq_single (coordPermAction σ y)]
  · simp
  · intro z _ hz
    simp [hz]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- Conjugate transpose of `permTensorMat q n π` equals `permTensorMat q n π⁻¹`. -/
theorem permTensorMat_conjTranspose (q n : ℕ) (π : Equiv.Perm (Fin n)) :
    (permTensorMat q n π)ᴴ = permTensorMat q n π⁻¹ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, permTensorMat_apply]
  have hiff : (y = coordPermAction π x) ↔ (x = coordPermAction π⁻¹ y) := by
    constructor
    · intro h; subst h; simp [← coordPermAction_mul]
    · intro h; subst h; simp [← coordPermAction_mul]
  split_ifs with h1 h2 h2
  · simp
  · exact (h2 (hiff.mp h1)).elim
  · exact (h1 (hiff.mpr h2)).elim
  · simp

/-- The symmetric subspace averaging projector
$\Pi_{\mathrm{sym}} = \frac{1}{n!} \sum_{\pi \in \mathfrak S_n} U_\pi$. -/
noncomputable def symProjector (q n : ℕ) :
    Matrix (Fin n → ZMod q) (Fin n → ZMod q) ℂ :=
  ((n.factorial : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin n), permTensorMat q n π

/-- Definitional expansion of `symProjector`. -/
theorem symProjector_def (q n : ℕ) :
    symProjector q n = ((n.factorial : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin n), permTensorMat q n π :=
  rfl

/-- `symProjector q n` is Hermitian. -/
theorem symProjector_isHermitian (q n : ℕ) : (symProjector q n).IsHermitian := by
  rw [Matrix.IsHermitian, symProjector_def, Matrix.conjTranspose_smul, Complex.star_def,
    map_inv₀, Complex.conj_natCast, Matrix.conjTranspose_sum]
  congr 1
  simp_rw [permTensorMat_conjTranspose]
  exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun _ ↦ rfl

/-- `symProjector q n` is idempotent: `symProjector q n * symProjector q n = symProjector q n`. -/
theorem symProjector_mul_self (q n : ℕ) [NeZero q] :
    symProjector q n * symProjector q n = symProjector q n := by
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  rw [symProjector_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul]
  have hrow : ∀ π : Equiv.Perm (Fin n),
      permTensorMat q n π * ∑ σ : Equiv.Perm (Fin n), permTensorMat q n σ =
        ∑ τ : Equiv.Perm (Fin n), permTensorMat q n τ := by
    intro π
    rw [Matrix.mul_sum]
    simp_rw [permTensorMat_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun _ ↦ rfl
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  field_simp [hfac_ne]

/-- The composition orbit class $\{a \in \mathbb{Z}_q^n : \mathrm{comp}(a) = r\}$. -/
def compClass (q n : ℕ) [NeZero q] (r : ZMod q → ℕ) : Finset (Fin n → ZMod q) :=
  Finset.univ.filter fun a ↦ freqComp a = r

/-- Definitional expansion of `compClass`. -/
theorem compClass_def (q n : ℕ) [NeZero q] (r : ZMod q → ℕ) :
    compClass q n r = Finset.univ.filter fun a ↦ freqComp a = r :=
  rfl

/-- Membership characterization for `compClass`. -/
@[simp]
theorem mem_compClass {q n : ℕ} [NeZero q] {r : ZMod q → ℕ} {a : Fin n → ZMod q} :
    a ∈ compClass q n r ↔ freqComp a = r := by
  simp [compClass]

/-- Cardinality of `compClass q n r` equals `multinomialCount r` when `IsComposition n r`. -/
theorem card_compClass {q n : ℕ} [NeZero q] {r : ZMod q → ℕ} (hr : IsComposition n r) :
    (compClass q n r).card = multinomialCount r := by
  rw [compClass_def]
  exact card_freqComp_eq (by simpa [isComposition_iff] using hr)

/-- The balanced composition $\mathbf{b} = (\ell, \ldots, \ell)$ on `ZMod q`. -/
def balancedComp (q ℓ : ℕ) : ZMod q → ℕ :=
  fun _ ↦ ℓ

/-- Definitional expansion of `balancedComp`. -/
theorem balancedComp_def (q ℓ : ℕ) : balancedComp q ℓ = fun _ ↦ ℓ :=
  rfl

/-- Evaluation of `balancedComp`. -/
@[simp]
theorem balancedComp_apply (q ℓ : ℕ) (c : ZMod q) : balancedComp q ℓ c = ℓ :=
  rfl

/-- `balancedComp q ℓ` is a composition of `n` when `n = q * ℓ`. -/
theorem isComposition_balancedComp {q ℓ n : ℕ} [NeZero q] (hn : n = q * ℓ) :
    IsComposition n (balancedComp q ℓ) := by
  rw [isComposition_iff]
  simp [balancedComp, ZMod.card, hn]

/-- The composition orbit of `balancedComp q ℓ` equals `balancedShiftsFinset q ℓ n`. -/
theorem compClass_balancedComp {q ℓ n : ℕ} [NeZero q] :
    compClass q n (balancedComp q ℓ) = balancedShiftsFinset q ℓ n := by
  ext s
  simp only [mem_compClass, mem_balancedShiftsFinset_iff, isBalancedShift_iff, funext_iff,
    balancedComp_apply, freqComp_apply, letterCount_def]

/-- The normalized occupation-number vector
$|r\rangle_{\mathrm{sym}} = M_r^{-1/2} \sum_{\mathrm{comp}(a) = r} |a\rangle$
as a function `(Fin n → ZMod q) → ℂ`. -/
noncomputable def occupationVec (q n : ℕ) [NeZero q] (r : ZMod q → ℕ) :
    (Fin n → ZMod q) → ℂ :=
  fun x ↦ if freqComp x = r then ((Real.sqrt (multinomialCount r : ℝ))⁻¹ : ℂ) else 0

/-- Definitional expansion of `occupationVec`. -/
theorem occupationVec_def (q n : ℕ) [NeZero q] (r : ZMod q → ℕ) (x : Fin n → ZMod q) :
    occupationVec q n r x =
      if freqComp x = r then ((Real.sqrt (multinomialCount r : ℝ))⁻¹ : ℂ) else 0 :=
  rfl

/-- The normalized occupation-number vector $|r\rangle_{\mathrm{sym}}$ in
`EuclideanSpace ℂ (Fin n → ZMod q)`. -/
noncomputable def occupationKet (q n : ℕ) [NeZero q] (r : ZMod q → ℕ) :
    EuclideanSpace ℂ (Fin n → ZMod q) :=
  WithLp.toLp 2 (occupationVec q n r)

/-- Evaluation of `occupationKet`. -/
@[simp]
theorem occupationKet_apply (q n : ℕ) [NeZero q] (r : ZMod q → ℕ) (x : Fin n → ZMod q) :
    occupationKet q n r x = occupationVec q n r x :=
  rfl

/-- Orthonormality of the occupation-number basis vectors indexed by compositions of `n`. -/
theorem orthonormal_occupationKet (q n : ℕ) [NeZero q] :
    Orthonormal ℂ (fun r : {r : ZMod q → ℕ // IsComposition n r} ↦ occupationKet q n r.1) := by
  rw [orthonormal_iff_ite]
  rintro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  change (star (occupationVec q n r₁) ⬝ᵥ occupationVec q n r₂) =
    if (⟨r₁, hr₁⟩ : {r : ZMod q → ℕ // IsComposition n r}) = ⟨r₂, hr₂⟩ then 1 else 0
  split_ifs with hEq
  · have hr : r₁ = r₂ := congrArg Subtype.val hEq
    subst hr
    have hm_pos : (0 : ℝ) < (multinomialCount r₁ : ℝ) :=
      Nat.cast_pos.mpr (multinomialCount_pos r₁)
    have hsum : star (occupationVec q n r₁) ⬝ᵥ occupationVec q n r₁ =
        ∑ x ∈ compClass q n r₁, (((multinomialCount r₁ : ℝ)⁻¹ : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, occupationVec_def]
      rw [compClass_def, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : freqComp x = r₁
      · simp only [hx, ↓reduceIte, Complex.star_def, map_inv₀, Complex.conj_ofReal]
        exact_mod_cast (by rw [← mul_inv, Real.mul_self_sqrt hm_pos.le] :
          (Real.sqrt (multinomialCount r₁ : ℝ))⁻¹ * (Real.sqrt (multinomialCount r₁ : ℝ))⁻¹ =
            (multinomialCount r₁ : ℝ)⁻¹)
      · simp [hx]
    rw [hsum, Finset.sum_const, card_compClass hr₁, nsmul_eq_mul]
    exact_mod_cast mul_inv_cancel₀ hm_pos.ne'
  · have hne : r₁ ≠ r₂ := fun h ↦ hEq (Subtype.ext h)
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp only [Pi.star_apply, occupationVec_def]
    by_cases hx1 : freqComp x = r₁
    · simp [hx1, hne]
    · simp [hx1]

/-- Orbit-stabilizer projection identity (`\label{eq:occupation-basis}`):
$\Pi_{\mathrm{sym}} |a\rangle = M_r^{-1/2} |r\rangle_{\mathrm{sym}}$ for `r = freqComp a`. -/
theorem symProjector_mulVec_single {q n : ℕ} [NeZero q] (a : Fin n → ZMod q) :
    symProjector q n *ᵥ Pi.single a (1 : ℂ) =
      ((Real.sqrt (multinomialCount (freqComp a) : ℝ))⁻¹ : ℂ) •
        occupationVec q n (freqComp a) := by
  let r := freqComp a
  have hr : IsComposition n r := by simpa only [Fintype.card_fin] using isComposition_freqComp a
  have hfreq_perm : ∀ π : Equiv.Perm (Fin n), freqComp (coordPermAction π a) = r := by
    intro π
    have hco : coordPermAction π a = a ∘ ⇑π⁻¹ := funext fun j ↦ coordPermAction_apply π a j
    rw [hco, freqComp_comp_equiv]
  have hcount : ∀ x ∈ compClass q n r,
      #{π : Equiv.Perm (Fin n) | coordPermAction π a = x} =
        #{π : Equiv.Perm (Fin n) | coordPermAction π a = a} := by
    intro x hx
    rw [mem_compClass] at hx
    obtain ⟨σ, hσ⟩ := exists_perm_of_freqComp_eq hx.symm
    have hσ' : coordPermAction σ⁻¹ a = x := by
      ext j
      simpa [coordPermAction_apply] using (congrFun hσ j).symm
    refine Finset.card_bij (fun π _ ↦ σ * π) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      rw [coordPermAction_mul, hπ, ← hσ', ← coordPermAction_mul, mul_inv_cancel,
        coordPermAction_one]
    · intro π₁ _ π₂ _ h
      exact mul_left_cancel h
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      refine ⟨σ⁻¹ * τ, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [coordPermAction_mul, hτ, hσ']
  have hfib : (Fintype.card (Equiv.Perm (Fin n))) =
      multinomialCount r * #{π : Equiv.Perm (Fin n) | coordPermAction π a = a} := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin n) ↦
      coordPermAction π a) (s := Finset.univ) (t := compClass q n r) (fun π _ ↦ by
        rw [Finset.mem_coe, mem_compClass]
        exact hfreq_perm π)
    rw [Finset.card_univ, Finset.sum_congr rfl hcount, Finset.sum_const,
      card_compClass hr, smul_eq_mul] at hpart
    exact hpart
  have hm_pos : (0 : ℝ) < (multinomialCount r : ℝ) := Nat.cast_pos.mpr (multinomialCount_pos r)
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  have hmC : (multinomialCount r : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
  have hstab : (#{π : Equiv.Perm (Fin n) | coordPermAction π a = a} : ℂ) / (n.factorial : ℂ) =
      ((multinomialCount r : ℝ)⁻¹ : ℂ) := by
    have hnat : n.factorial =
        multinomialCount r * #{π : Equiv.Perm (Fin n) | coordPermAction π a = a} := by
      simpa [Fintype.card_perm, Fintype.card_fin] using hfib
    have hC : (n.factorial : ℂ) = (multinomialCount r : ℂ) *
        (#{π : Equiv.Perm (Fin n) | coordPermAction π a = a} : ℂ) := by
      exact_mod_cast hnat
    rw [div_eq_iff hfac_ne, hC]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ hmC, one_mul]
  ext x
  rw [symProjector_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.sum_mulVec, Finset.sum_apply]
  have hterm : ∀ π : Equiv.Perm (Fin n),
      (permTensorMat q n π *ᵥ Pi.single a (1 : ℂ)) x =
        if coordPermAction π a = x then (1 : ℂ) else 0 := by
    intro π
    simp only [Matrix.mulVec, dotProduct, permTensorMat_apply, Pi.single_apply]
    rw [Finset.sum_eq_single a]
    · simp [eq_comm]
    · intro y _ hy
      simp [hy]
    · intro hmem
      exact (hmem (Finset.mem_univ a)).elim
  simp_rw [hterm, Finset.sum_boole]
  rw [Pi.smul_apply, smul_eq_mul, occupationVec_def]
  by_cases hxr : freqComp x = r
  · have hmem : x ∈ compClass q n r := mem_compClass.mpr hxr
    have hcard_x : #{π : Equiv.Perm (Fin n) | coordPermAction π a = x} =
        #{π : Equiv.Perm (Fin n) | coordPermAction π a = a} := hcount x hmem
    rw [hcard_x, ← div_eq_inv_mul, hstab]
    simp only [r, hxr, ↓reduceIte]
    exact_mod_cast (by
      rw [← mul_inv, Real.mul_self_sqrt hm_pos.le] :
      ((multinomialCount r : ℝ)⁻¹ : ℝ) =
        (Real.sqrt (multinomialCount r : ℝ))⁻¹ * (Real.sqrt (multinomialCount r : ℝ))⁻¹)
  · have hempty : Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ coordPermAction π a = x) =
        ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro π _ hEq
      apply hxr
      rw [← hEq]
      exact hfreq_perm π
    rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]
    simp [r, hxr]

/-- Every occupation-number vector `occupationVec q n r` is fixed by the symmetric averaging
projector `symProjector q n`:
$\Pi_{\mathrm{sym}} |r\rangle_{\mathrm{sym}} = |r\rangle_{\mathrm{sym}}$. -/
theorem symProjector_mulVec_occupationVec (q n : ℕ) [NeZero q] (r : ZMod q → ℕ) :
    symProjector q n *ᵥ occupationVec q n r = occupationVec q n r := by
  ext x
  rw [symProjector_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.sum_mulVec, Finset.sum_apply]
  have hterm : ∀ π : Equiv.Perm (Fin n),
      (permTensorMat q n π *ᵥ occupationVec q n r) x = occupationVec q n r x := fun π ↦ by
    rw [permTensorMat_mulVec_apply, occupationVec_def, occupationVec_def]
    have hco : coordPermAction π⁻¹ x = x ∘ ⇑π := funext fun j ↦ coordPermAction_apply π⁻¹ x j
    rw [hco, freqComp_comp_equiv]
  rw [Finset.sum_congr rfl fun π _ ↦ hterm π, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-- The unnormalized Fourier matrix $(\mathcal F_q)_{c, t} = \zeta_q^{c t}$ on `ZMod q`. -/
noncomputable def fourierMatrix (q : ℕ) : Matrix (ZMod q) (ZMod q) ℂ :=
  Matrix.of fun c t ↦ zmodPow q (c * t)

/-- Definitional expansion of `fourierMatrix`. -/
theorem fourierMatrix_def (q : ℕ) :
    fourierMatrix q = Matrix.of fun c t ↦ zmodPow q (c * t) :=
  rfl

/-- Evaluation of `fourierMatrix`. -/
@[simp]
theorem fourierMatrix_apply (q : ℕ) (c t : ZMod q) :
    fourierMatrix q c t = zmodPow q (c * t) :=
  rfl

/-- The tensor-power Fourier operator $\mathcal F_q^{\otimes n}$ on $\mathbb{C}^{\mathbb{Z}_q^n}$,
with entries $\langle a | \mathcal F_q^{\otimes n} | x \rangle = \zeta_q^{a \cdot x}$. -/
noncomputable def fourierTensorMat (q n : ℕ) :
    Matrix (Fin n → ZMod q) (Fin n → ZMod q) ℂ :=
  Matrix.of fun a x ↦ fourierWave a x

/-- Definitional expansion of `fourierTensorMat`. -/
theorem fourierTensorMat_def (q n : ℕ) :
    fourierTensorMat q n = Matrix.of fun a x ↦ fourierWave a x :=
  rfl

/-- Evaluation of `fourierTensorMat`. -/
@[simp]
theorem fourierTensorMat_apply (q n : ℕ) (a x : Fin n → ZMod q) :
    fourierTensorMat q n a x = fourierWave a x :=
  rfl

/-! ### 2. Polynomial Representation on `Sym[ℂ]^n (ZMod q → ℂ)` and `lem:symmetric-fourier` -/

/-- Canonical multivariate-polynomial exponent vector associated to `r : ZMod q → ℕ`. -/
noncomputable def compToFinsupp {q : ℕ} [NeZero q] (r : ZMod q → ℕ) : ZMod q →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm r

/-- Pointwise evaluation of `compToFinsupp`. -/
@[simp]
theorem compToFinsupp_apply {q : ℕ} [NeZero q] (r : ZMod q → ℕ) (c : ZMod q) :
    compToFinsupp r c = r c := by
  rw [compToFinsupp]
  exact congrFun (Finsupp.coe_equivFunOnFinite_symm r) c

/-- Monomial factorization identity: `∏ j : Fin n, X (w j) = ∏ c : ZMod q, X c ^ freqComp w c`. -/
theorem prod_X_eq_prod_X_pow_freqComp {α : Type*} [Fintype α] {q : ℕ} [NeZero q]
    (w : α → ZMod q) :
    (∏ j : α, (MvPolynomial.X (w j) : MvPolynomial (ZMod q) ℂ)) =
      ∏ c : ZMod q, MvPolynomial.X c ^ freqComp w c := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := w) (t := Finset.univ)
    (fun j _ ↦ Finset.mem_univ (w j))]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  have hcongr : ∏ j ∈ Finset.univ.filter (fun j : α ↦ w j = c),
        (MvPolynomial.X (w j) : MvPolynomial (ZMod q) ℂ) =
      ∏ _j ∈ Finset.univ.filter (fun j : α ↦ w j = c), MvPolynomial.X c :=
    Finset.prod_congr rfl fun j hj ↦ congrArg MvPolynomial.X (Finset.mem_filter.mp hj).2
  rw [hcongr, Finset.prod_const, freqComp_apply]

/-- Coefficient extraction on `∏ j : α, X (w j)` selects `freqComp w = r`. -/
theorem coeff_prod_X_eq_ite {α : Type*} [Fintype α] {q : ℕ} [NeZero q] (w : α → ZMod q)
    (r : ZMod q → ℕ) :
    (∏ j : α, (MvPolynomial.X (w j) : MvPolynomial (ZMod q) ℂ)).coeff (compToFinsupp r) =
      if freqComp w = r then 1 else 0 := by
  rw [prod_X_eq_prod_X_pow_freqComp, MvPolynomial.coeff_prod_univ_X_pow]
  simp only [compToFinsupp_apply, funext_iff]

/-- The standard basis `(e_c)_{c ∈ ZMod q}` of `ZMod q → ℂ`. -/
noncomputable abbrev zmodStdBasis (q : ℕ) [NeZero q] : Module.Basis (ZMod q) ℂ (ZMod q → ℂ) :=
  Pi.basisFun ℂ (ZMod q)

/-- The linear operator on `ZMod q → ℂ` with matrix `fourierMatrix q` in `zmodStdBasis q`. -/
noncomputable def fourierLinMap (q : ℕ) [NeZero q] : (ZMod q → ℂ) →ₗ[ℂ] (ZMod q → ℂ) :=
  Matrix.toLin (zmodStdBasis q) (zmodStdBasis q) (fourierMatrix q)

/-- Action of `fourierLinMap q` on standard basis vector `zmodStdBasis q t`. -/
theorem fourierLinMap_basis (q : ℕ) [NeZero q] (t : ZMod q) :
    fourierLinMap q (zmodStdBasis q t) = ∑ c : ZMod q, zmodPow q (c * t) • zmodStdBasis q c := by
  simp only [fourierLinMap, Matrix.toLin_self, fourierMatrix_apply]

/-- Canonical identification `Sym[ℂ]^n (ZMod q → ℂ) →ₗ[ℂ] MvPolynomial (ZMod q) ℂ` sending
`⨂ₛ j, zmodStdBasis q (a j)` to `∏ j, MvPolynomial.X (a j)`. -/
noncomputable def symToPoly (q n : ℕ) [NeZero q] :
    Sym[ℂ]^n (ZMod q → ℂ) →ₗ[ℂ] MvPolynomial (ZMod q) ℂ :=
  (SymmetricAlgebra.equivMvPolynomial (zmodStdBasis q)).toLinearMap ∘ₗ
    TauCeti.SymmetricPower.toSymmetricAlgebra ℂ (ZMod q → ℂ) n

/-- Evaluation of `symToPoly q n` on a pure symmetric tensor of standard basis vectors. -/
theorem symToPoly_tprod_basis {q n : ℕ} [NeZero q] (a : Fin n → ZMod q) :
    symToPoly q n (⨂ₛ[ℂ] j, zmodStdBasis q (a j)) =
      ∏ j : Fin n, (MvPolynomial.X (a j) : MvPolynomial (ZMod q) ℂ) := by
  simp only [symToPoly, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    TauCeti.SymmetricPower.toSymmetricAlgebra_tprod, map_prod,
    SymmetricAlgebra.equivMvPolynomial_ι_apply]

/-- The phase-generating polynomial
$P(z) = \bigl(\prod_{t \in \mathbb{Z}_q} \sum_{c \in \mathbb{Z}_q} \zeta_q^{ct} z_c\bigr)^\ell$
(`eq:balanced-phase-product`). -/
noncomputable def phaseGenPoly (q ℓ : ℕ) [NeZero q] : MvPolynomial (ZMod q) ℂ :=
  (∏ t : ZMod q, ∑ c : ZMod q,
    MvPolynomial.C (zmodPow q (c * t)) * (MvPolynomial.X c : MvPolynomial (ZMod q) ℂ)) ^ ℓ

/-- Definitional expansion of `phaseGenPoly`. -/
theorem phaseGenPoly_def (q ℓ : ℕ) [NeZero q] :
    phaseGenPoly q ℓ =
      (∏ t : ZMod q, ∑ c : ZMod q,
        MvPolynomial.C (zmodPow q (c * t)) * (MvPolynomial.X c : MvPolynomial (ZMod q) ℂ)) ^ ℓ :=
  rfl

/-- Symmetric-power Fourier image (`eq:phase-generating-polynomial` and
`eq:balanced-phase-product`): for any balanced word `s ∈ balancedShiftsFinset q ℓ n` with
`n = q * ℓ`, applying `SymmetricPower.map (fourierLinMap q)` to `⨂ₛ j, zmodStdBasis q (s j)` maps
under `symToPoly q n` to `phaseGenPoly q ℓ`. -/
theorem symToPoly_map_fourierLinMap_balanced {q ℓ n : ℕ} [NeZero q] {s : Fin n → ZMod q}
    (hs : s ∈ balancedShiftsFinset q ℓ n) :
    symToPoly q n (SymmetricPower.map (ι := Fin n) (fourierLinMap q)
        (⨂ₛ[ℂ] j, zmodStdBasis q (s j))) =
      phaseGenPoly q ℓ := by
  rw [SymmetricPower.map_tprod, symToPoly]
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    TauCeti.SymmetricPower.toSymmetricAlgebra_tprod, map_prod]
  have hfac : ∀ j : Fin n,
      SymmetricAlgebra.equivMvPolynomial (zmodStdBasis q)
        (SymmetricAlgebra.ι ℂ (ZMod q → ℂ) (fourierLinMap q (zmodStdBasis q (s j)))) =
      ∑ c : ZMod q,
        MvPolynomial.C (zmodPow q (c * s j)) * (MvPolynomial.X c : MvPolynomial (ZMod q) ℂ) := by
    intro j
    rw [fourierLinMap_basis, map_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_smul, map_smul, SymmetricAlgebra.equivMvPolynomial_ι_apply, Algebra.smul_def,
      MvPolynomial.algebraMap_eq]
  simp_rw [hfac]
  rw [← Finset.prod_fiberwise_of_maps_to (g := s) (t := Finset.univ)
    (fun j _ ↦ Finset.mem_univ (s j))]
  rw [mem_balancedShiftsFinset_iff] at hs
  have hfib : ∀ t : ZMod q,
      (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ s j = t),
        ∑ c : ZMod q,
          MvPolynomial.C (zmodPow q (c * s j)) * (MvPolynomial.X c : MvPolynomial (ZMod q) ℂ)) =
      (∑ c : ZMod q,
        MvPolynomial.C (zmodPow q (c * t)) * (MvPolynomial.X c : MvPolynomial (ZMod q) ℂ)) ^ ℓ := by
    intro t
    have hcongr :
        (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ s j = t),
          ∑ c : ZMod q,
            MvPolynomial.C (zmodPow q (c * s j)) *
              (MvPolynomial.X c : MvPolynomial (ZMod q) ℂ)) =
        ∏ _j ∈ Finset.univ.filter (fun j : Fin n ↦ s j = t),
          ∑ c : ZMod q,
            MvPolynomial.C (zmodPow q (c * t)) *
              (MvPolynomial.X c : MvPolynomial (ZMod q) ℂ) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
    rw [hcongr, Finset.prod_const, ← letterCount_def, hs t]
  rw [Finset.prod_congr rfl fun t _ ↦ hfib t, Finset.prod_pow, phaseGenPoly_def]

/-- Expansion of `phaseGenPoly q ℓ` in monomials for any balanced word `s`. -/
private theorem phaseGenPoly_eq_sum_fourierWave {q ℓ n : ℕ} [NeZero q] {s : Fin n → ZMod q}
    (hs : s ∈ balancedShiftsFinset q ℓ n) :
    phaseGenPoly q ℓ =
      ∑ a : Fin n → ZMod q,
        MvPolynomial.C (fourierWave a s) *
          ∏ j : Fin n, (MvPolynomial.X (a j) : MvPolynomial (ZMod q) ℂ) := by
  have h1 := (symToPoly_map_fourierLinMap_balanced hs).symm
  rw [SymmetricPower.map_tprod, symToPoly] at h1
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    TauCeti.SymmetricPower.toSymmetricAlgebra_tprod, map_prod] at h1
  have hfac : ∀ j : Fin n,
      SymmetricAlgebra.equivMvPolynomial (zmodStdBasis q)
        (SymmetricAlgebra.ι ℂ (ZMod q → ℂ) (fourierLinMap q (zmodStdBasis q (s j)))) =
      ∑ c : ZMod q,
        MvPolynomial.C (zmodPow q (c * s j)) * (MvPolynomial.X c : MvPolynomial (ZMod q) ℂ) := by
    intro j
    rw [fourierLinMap_basis, map_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_smul, map_smul, SymmetricAlgebra.equivMvPolynomial_ι_apply, Algebra.smul_def,
      MvPolynomial.algebraMap_eq]
  simp_rw [hfac] at h1
  rw [h1, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.prod_mul_distrib, ← map_prod, fourierWave_eq_prod]

/-- Coefficient formula (`eq:phase-coefficient-sum`): for any composition `r` and any frequency
`a : Fin n → ZMod q` with `freqComp a = r`,
`[z^r] P(z) = (multinomialCount r : ℂ) * (normalizedEigenvalue q ℓ n a : ℂ)`. -/
theorem coeff_phaseGenPoly {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ) (hn : n = q * ℓ)
    [NeZero q] (r : ZMod q → ℕ) {a : Fin n → ZMod q} (ha : freqComp a = r) :
    (phaseGenPoly q ℓ).coeff (compToFinsupp r) =
      (multinomialCount r : ℂ) * (normalizedEigenvalue q ℓ n a : ℂ) := by
  have hDpos : 0 < balancedDegree q ℓ n := balancedDegree_pos hn
  have hcard_pos : 0 < (balancedShiftsFinset q ℓ n).card := by
    rw [card_balancedShiftsFinset hn]; exact hDpos
  have hcard_ne : ((balancedShiftsFinset q ℓ n).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hsingle : ∀ s ∈ balancedShiftsFinset q ℓ n,
      (phaseGenPoly q ℓ).coeff (compToFinsupp r) =
        ∑ a' ∈ compClass q n r, fourierWave a' s := by
    intro s hs
    rw [phaseGenPoly_eq_sum_fourierWave hs, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_C_mul, coeff_prod_X_eq_ite, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, compClass_def]
  have hsum_eq :
      ((balancedShiftsFinset q ℓ n).card : ℂ) * (phaseGenPoly q ℓ).coeff (compToFinsupp r) =
        ((balancedShiftsFinset q ℓ n).card : ℂ) *
          ((multinomialCount r : ℂ) * (normalizedEigenvalue q ℓ n a : ℂ)) := by
    calc ((balancedShiftsFinset q ℓ n).card : ℂ) * (phaseGenPoly q ℓ).coeff (compToFinsupp r)
      _ = ∑ s ∈ balancedShiftsFinset q ℓ n, (phaseGenPoly q ℓ).coeff (compToFinsupp r) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ s ∈ balancedShiftsFinset q ℓ n, ∑ a' ∈ compClass q n r, fourierWave a' s :=
          Finset.sum_congr rfl hsingle
      _ = ∑ a' ∈ compClass q n r, ∑ s ∈ balancedShiftsFinset q ℓ n, fourierWave a' s :=
          Finset.sum_comm
      _ = ∑ a' ∈ compClass q n r,
            ((balancedShiftsFinset q ℓ n).card : ℂ) * (normalizedEigenvalue q ℓ n a' : ℂ) := by
          refine Finset.sum_congr rfl fun a' _ ↦ ?_
          rw [coe_normalizedEigenvalue_eq_average hq hℓ hn a', ← mul_assoc,
            mul_inv_cancel₀ hcard_ne, one_mul]
      _ = ∑ _a' ∈ compClass q n r,
            ((balancedShiftsFinset q ℓ n).card : ℂ) * (normalizedEigenvalue q ℓ n a : ℂ) := by
          refine Finset.sum_congr rfl fun a' ha' ↦ ?_
          rw [mem_compClass] at ha'
          rw [normalizedEigenvalue_eq_of_freqComp_eq (ha'.trans ha.symm)]
      _ = ((compClass q n r).card : ℂ) *
            (((balancedShiftsFinset q ℓ n).card : ℂ) * (normalizedEigenvalue q ℓ n a : ℂ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((balancedShiftsFinset q ℓ n).card : ℂ) *
            ((multinomialCount r : ℂ) * (normalizedEigenvalue q ℓ n a : ℂ)) := by
          have hr : IsComposition n r := ha ▸ (by simpa using isComposition_freqComp a)
          rw [card_compClass hr]
          ring
  exact mul_left_cancel₀ hcard_ne hsum_eq

/-- Lemma `lem:symmetric-fourier` (`\label{eq:symmetric-fourier-eigenvalue}`):
for every frequency `a : Fin n → ZMod q` of composition `r = freqComp a` in the balanced regime
`n = q * ℓ`, the normalized eigenvalue equals both the normalized occupation-basis matrix element
of $\mathcal F_q^{\otimes n}$ and `[z^r] P(z) / M_r`. -/
theorem normalizedEigenvalue_eq_sym_inner_and_coeff {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) [NeZero q] (a : Fin n → ZMod q) :
    let r := freqComp a
    (normalizedEigenvalue q ℓ n a : ℂ) =
        ((Real.sqrt ((multinomialCount r * balancedDegree q ℓ n : ℕ) : ℝ))⁻¹ : ℂ) *
          inner ℂ (occupationKet q n r)
            (WithLp.toLp 2 (fourierTensorMat q n *ᵥ occupationVec q n (balancedComp q ℓ))) ∧
      (normalizedEigenvalue q ℓ n a : ℂ) =
        (phaseGenPoly q ℓ).coeff (compToFinsupp r) / (multinomialCount r : ℂ) := by
  intro r
  have hm_pos : (0 : ℝ) < (multinomialCount r : ℝ) := Nat.cast_pos.mpr (multinomialCount_pos r)
  have hD_pos : (0 : ℝ) < (balancedDegree q ℓ n : ℝ) := Nat.cast_pos.mpr (balancedDegree_pos hn)
  have hD_eq : balancedDegree q ℓ n = multinomialCount (balancedComp q ℓ) :=
    (balancedDegree_eq_multinomial hn).symm
  have hinner :
      inner ℂ (occupationKet q n r)
          (WithLp.toLp 2 (fourierTensorMat q n *ᵥ occupationVec q n (balancedComp q ℓ))) =
        (Real.sqrt ((multinomialCount r * balancedDegree q ℓ n : ℕ) : ℝ) : ℂ) *
          (normalizedEigenvalue q ℓ n a : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, WithLp.ofLp_toLp]
    change star (occupationVec q n r) ⬝ᵥ
        (fourierTensorMat q n *ᵥ occupationVec q n (balancedComp q ℓ)) = _
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, occupationVec_def,
      fourierTensorMat_apply]
    have hswap :
        (∑ a' : Fin n → ZMod q,
          star (if freqComp a' = r then ((Real.sqrt (multinomialCount r : ℝ))⁻¹ : ℂ) else 0) *
            ∑ x : Fin n → ZMod q, fourierWave a' x *
              if freqComp x = balancedComp q ℓ then
                ((Real.sqrt (multinomialCount (balancedComp q ℓ) : ℝ))⁻¹ : ℂ) else 0) =
        ((Real.sqrt (multinomialCount r : ℝ))⁻¹ : ℂ) *
          ((Real.sqrt (balancedDegree q ℓ n : ℝ))⁻¹ : ℂ) *
          ∑ a' ∈ compClass q n r, ∑ s ∈ balancedShiftsFinset q ℓ n, fourierWave a' s := by
      have hterm1 : ∀ a' : Fin n → ZMod q,
          star (if freqComp a' = r then ((Real.sqrt (multinomialCount r : ℝ))⁻¹ : ℂ) else 0) *
            (∑ x : Fin n → ZMod q, fourierWave a' x *
              if freqComp x = balancedComp q ℓ then
                ((Real.sqrt (multinomialCount (balancedComp q ℓ) : ℝ))⁻¹ : ℂ) else 0) =
          if a' ∈ compClass q n r then
            ((Real.sqrt (multinomialCount r : ℝ))⁻¹ : ℂ) *
              ((Real.sqrt (balancedDegree q ℓ n : ℝ))⁻¹ : ℂ) *
              ∑ s ∈ balancedShiftsFinset q ℓ n, fourierWave a' s
          else 0 := by
        intro a'
        by_cases ha' : freqComp a' = r
        · have hm' : a' ∈ compClass q n r := mem_compClass.mpr ha'
          simp only [ha', hm', ↓reduceIte, Complex.star_def, map_inv₀, Complex.conj_ofReal]
          have hinner_s :
              (∑ x : Fin n → ZMod q, fourierWave a' x *
                if freqComp x = balancedComp q ℓ then
                  ((Real.sqrt (multinomialCount (balancedComp q ℓ) : ℝ))⁻¹ : ℂ) else 0) =
              ((Real.sqrt (balancedDegree q ℓ n : ℝ))⁻¹ : ℂ) *
                ∑ s ∈ balancedShiftsFinset q ℓ n, fourierWave a' s := by
            rw [← compClass_balancedComp, compClass_def, Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            by_cases hs : freqComp s = balancedComp q ℓ
            · simp [hs, ← hD_eq, mul_comm]
            · simp [hs]
          rw [hinner_s, mul_assoc]
        · have hm' : a' ∉ compClass q n r := by simpa [mem_compClass] using ha'
          simp [ha', hm']
      simp_rw [hterm1, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    rw [hswap]
    have hsum_val :
        (∑ a' ∈ compClass q n r, ∑ s ∈ balancedShiftsFinset q ℓ n, fourierWave a' s) =
          (multinomialCount r : ℂ) * (balancedDegree q ℓ n : ℂ) *
            (normalizedEigenvalue q ℓ n a : ℂ) := by
      have hcard_ne : ((balancedShiftsFinset q ℓ n).card : ℂ) ≠ 0 := by
        rw [card_balancedShiftsFinset hn]; exact Nat.cast_ne_zero.mpr (balancedDegree_pos hn).ne'
      have hinner_a' : ∀ a' ∈ compClass q n r,
          ∑ s ∈ balancedShiftsFinset q ℓ n, fourierWave a' s =
            (balancedDegree q ℓ n : ℂ) * (normalizedEigenvalue q ℓ n a : ℂ) := by
        intro a' ha'
        rw [mem_compClass] at ha'
        rw [← card_balancedShiftsFinset hn, ← normalizedEigenvalue_eq_of_freqComp_eq ha',
          coe_normalizedEigenvalue_eq_average hq hℓ hn a', ← mul_assoc, mul_inv_cancel₀ hcard_ne,
          one_mul]
      have hr : IsComposition n r := by
        simpa only [Fintype.card_fin] using isComposition_freqComp a
      rw [Finset.sum_congr rfl hinner_a', Finset.sum_const, card_compClass hr, nsmul_eq_mul]
      ring
    rw [hsum_val]
    have hreal :
        (Real.sqrt (multinomialCount r : ℝ))⁻¹ * (Real.sqrt (balancedDegree q ℓ n : ℝ))⁻¹ *
          ((multinomialCount r : ℝ) * (balancedDegree q ℓ n : ℝ)) =
        Real.sqrt ((multinomialCount r * balancedDegree q ℓ n : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Real.sqrt_mul hm_pos.le]
      have hs1 : Real.sqrt (multinomialCount r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
      have hs2 : Real.sqrt (balancedDegree q ℓ n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
      have hm_sq : (multinomialCount r : ℝ) = Real.sqrt (multinomialCount r : ℝ) ^ 2 :=
        (Real.sq_sqrt hm_pos.le).symm
      have hD_sq : (balancedDegree q ℓ n : ℝ) = Real.sqrt (balancedDegree q ℓ n : ℝ) ^ 2 :=
        (Real.sq_sqrt hD_pos.le).symm
      calc (Real.sqrt (multinomialCount r : ℝ))⁻¹ * (Real.sqrt (balancedDegree q ℓ n : ℝ))⁻¹ *
            ((multinomialCount r : ℝ) * (balancedDegree q ℓ n : ℝ))
        _ = (Real.sqrt (multinomialCount r : ℝ))⁻¹ * (Real.sqrt (balancedDegree q ℓ n : ℝ))⁻¹ *
              (Real.sqrt (multinomialCount r : ℝ) ^ 2 *
                Real.sqrt (balancedDegree q ℓ n : ℝ) ^ 2) := by
            rw [← hm_sq, ← hD_sq]
        _ = Real.sqrt (multinomialCount r : ℝ) * Real.sqrt (balancedDegree q ℓ n : ℝ) := by
            field_simp
    have hrealC :
        ((Real.sqrt (multinomialCount r : ℝ))⁻¹ : ℂ) *
          ((Real.sqrt (balancedDegree q ℓ n : ℝ))⁻¹ : ℂ) *
          ((multinomialCount r : ℂ) * (balancedDegree q ℓ n : ℂ)) =
        (Real.sqrt ((multinomialCount r * balancedDegree q ℓ n : ℕ) : ℝ) : ℂ) := by
      exact_mod_cast hreal
    calc ((Real.sqrt (multinomialCount r : ℝ))⁻¹ : ℂ) *
          ((Real.sqrt (balancedDegree q ℓ n : ℝ))⁻¹ : ℂ) *
          ((multinomialCount r : ℂ) * (balancedDegree q ℓ n : ℂ) *
            (normalizedEigenvalue q ℓ n a : ℂ))
      _ = (((Real.sqrt (multinomialCount r : ℝ))⁻¹ : ℂ) *
            ((Real.sqrt (balancedDegree q ℓ n : ℝ))⁻¹ : ℂ) *
            ((multinomialCount r : ℂ) * (balancedDegree q ℓ n : ℂ))) *
            (normalizedEigenvalue q ℓ n a : ℂ) := by ring
      _ = (Real.sqrt ((multinomialCount r * balancedDegree q ℓ n : ℕ) : ℝ) : ℂ) *
            (normalizedEigenvalue q ℓ n a : ℂ) := by rw [hrealC]
  refine ⟨?_, ?_⟩
  · rw [hinner, ← mul_assoc]
    have hs_pos : (0 : ℝ) < Real.sqrt ((multinomialCount r * balancedDegree q ℓ n : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast mul_pos (multinomialCount_pos r) (balancedDegree_pos hn))
    have hsC : (Real.sqrt ((multinomialCount r * balancedDegree q ℓ n : ℕ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hs_pos.ne'
    rw [inv_mul_cancel₀ hsC, one_mul]
  · have hmC : (multinomialCount r : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
    rw [coeff_phaseGenPoly hq hℓ hn r rfl, mul_div_cancel_left₀ _ hmC]

/-- Symmetric-subspace operator form of `lem:symmetric-fourier`
(`\label{eq:symmetric-fourier-eigenvalue}`):
$\rho(a) = (M_r D_{q,n})^{-1/2} \langle r |_{\mathrm{sym}}
(\Pi_{\mathrm{sym}} \mathcal F_q^{\otimes n} \Pi_{\mathrm{sym}}) | \mathbf b
\rangle_{\mathrm{sym}}$.
-/
theorem normalizedEigenvalue_eq_symProjector_inner {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) [NeZero q] (a : Fin n → ZMod q) :
    let r := freqComp a
    (normalizedEigenvalue q ℓ n a : ℂ) =
      ((Real.sqrt ((multinomialCount r * balancedDegree q ℓ n : ℕ) : ℝ))⁻¹ : ℂ) *
        inner ℂ (occupationKet q n r)
          (WithLp.toLp 2
            ((symProjector q n * fourierTensorMat q n * symProjector q n) *ᵥ
              occupationVec q n (balancedComp q ℓ))) := by
  intro r
  rw [(normalizedEigenvalue_eq_sym_inner_and_coeff hq hℓ hn a).1]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  rw [dotProduct_comm _ (star (occupationKet q n r).ofLp)]
  nth_rw 2 [dotProduct_comm]
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, symProjector_mulVec_occupationVec]
  have hadj :
      star (occupationKet q n r).ofLp ⬝ᵥ
          (symProjector q n *ᵥ (fourierTensorMat q n *ᵥ occupationVec q n (balancedComp q ℓ))) =
        star (symProjector q n *ᵥ (occupationKet q n r).ofLp) ⬝ᵥ
          (fourierTensorMat q n *ᵥ occupationVec q n (balancedComp q ℓ)) := by
    rw [Matrix.star_mulVec, (symProjector_isHermitian q n).eq, Matrix.dotProduct_mulVec]
  rw [hadj]
  change star (occupationKet q n r).ofLp ⬝ᵥ
      (fourierTensorMat q n *ᵥ occupationVec q n (balancedComp q ℓ)) =
    star (symProjector q n *ᵥ occupationVec q n r) ⬝ᵥ
      (fourierTensorMat q n *ᵥ occupationVec q n (balancedComp q ℓ))
  rw [symProjector_mulVec_occupationVec]
  rfl

/-! ### 3. Circulant Matrix Determinant, Permanent, and `lem:nonmonochromatic-bound` -/

/-- The polynomial circulant matrix $C_q(z) = (z_{j - i})_{i, j \in \mathbb{Z}_q}$ over `Fin q`
with entries in `MvPolynomial (ZMod q) ℂ`. -/
noncomputable def circulantZMat (q : ℕ) [NeZero q] :
    Matrix (Fin q) (Fin q) (MvPolynomial (ZMod q) ℂ) :=
  Matrix.rowCirculant fun c : Fin q ↦ MvPolynomial.X (ZMod.finEquiv q c)

/-- Definitional expansion of `circulantZMat`. -/
theorem circulantZMat_def (q : ℕ) [NeZero q] :
    circulantZMat q = Matrix.rowCirculant fun c : Fin q ↦ MvPolynomial.X (ZMod.finEquiv q c) :=
  rfl

/-- Entrywise evaluation of `circulantZMat q`. -/
@[simp]
theorem circulantZMat_apply (q : ℕ) [NeZero q] (i j : Fin q) :
    circulantZMat q i j = MvPolynomial.X (ZMod.finEquiv q j - ZMod.finEquiv q i) := by
  rw [circulantZMat_def, Matrix.rowCirculant_apply, map_sub]

private lemma zmod_finEquiv_apply_val {q : ℕ} [NeZero q] (c : Fin q) :
    ZMod.finEquiv q c = (c.val : ZMod q) := by
  rcases q with _ | q
  · exact (NeZero.ne 0 rfl).elim
  · exact (Fin.cast_val_eq_self c).symm

/-- Determinant identity (`eq:phase-circulant-determinant`):
`((circulantZMat q).det) ^ ℓ = phaseGenPoly q ℓ`. -/
theorem det_circulantZMat_pow (q ℓ : ℕ) [NeZero q] :
    (circulantZMat q).det ^ ℓ = phaseGenPoly q ℓ := by
  have hprim : IsPrimitiveRoot (MvPolynomial.C (zetaQ q) : MvPolynomial (ZMod q) ℂ) q :=
    (isPrimitiveRoot_zetaQ (q := q)).map_of_injective (MvPolynomial.C_injective (ZMod q) ℂ)
  have hdet : (circulantZMat q).det =
      ∏ t : Fin q, (Matrix.circulantPoly (fun c : Fin q ↦
        (MvPolynomial.X (ZMod.finEquiv q c) : MvPolynomial (ZMod q) ℂ))).eval
          ((MvPolynomial.C (zetaQ q)) ^ (t : ℕ)) :=
    Matrix.det_rowCirculant_eq_prod_eval hprim _
  have hfactor : ∀ t : Fin q,
      (Matrix.circulantPoly (fun c : Fin q ↦
        (MvPolynomial.X (ZMod.finEquiv q c) : MvPolynomial (ZMod q) ℂ))).eval
          ((MvPolynomial.C (zetaQ q)) ^ (t : ℕ)) =
      ∑ c : ZMod q,
        MvPolynomial.C (zmodPow q (c * ZMod.finEquiv q t)) *
          (MvPolynomial.X c : MvPolynomial (ZMod q) ℂ) := by
    intro t
    rw [Matrix.eval_circulantPoly]
    refine (Fintype.sum_equiv (ZMod.finEquiv q).toEquiv _ _ fun c ↦ ?_)
    have hpow : ((MvPolynomial.C (zetaQ q) : MvPolynomial (ZMod q) ℂ) ^ (t : ℕ)) ^ (c : ℕ) =
        MvPolynomial.C (zmodPow q (ZMod.finEquiv q c * ZMod.finEquiv q t)) := by
      rw [← pow_mul, ← map_pow, zmodPow_def]
      congr 1
      have hmul : ZMod.finEquiv q c * ZMod.finEquiv q t =
          (((c : ℕ) * (t : ℕ) : ℕ) : ZMod q) := by
        rw [zmod_finEquiv_apply_val, zmod_finEquiv_apply_val]
        push_cast
        rfl
      rw [hmul, ZMod.val_natCast, zetaQ_pow_mod, mul_comm (t : ℕ) (c : ℕ)]
    rw [hpow, mul_comm]
    rfl
  rw [hdet]
  simp_rw [hfactor]
  rw [Fintype.prod_equiv (ZMod.finEquiv q).toEquiv
    (fun t : Fin q ↦ ∑ c : ZMod q,
      MvPolynomial.C (zmodPow q (c * ZMod.finEquiv q t)) *
        (MvPolynomial.X c : MvPolynomial (ZMod q) ℂ))
    (fun x : ZMod q ↦ ∑ c : ZMod q,
      MvPolynomial.C (zmodPow q (c * x)) * (MvPolynomial.X c : MvPolynomial (ZMod q) ℂ))
    (fun _ ↦ rfl), phaseGenPoly_def]

/-- Equivalence between `Equiv.Perm (Fin q)` and bijections `i ↦ i + w i` on `ZMod q`. -/
private noncomputable def validBlockToPerm {q : ℕ} [NeZero q] (w : ZMod q → ZMod q)
    (hw : Function.Bijective (fun i : ZMod q ↦ i + w i)) : Equiv.Perm (Fin q) :=
  (ZMod.finEquiv q).toEquiv.trans ((Equiv.ofBijective _ hw).trans (ZMod.finEquiv q).toEquiv.symm)

private lemma validBlockToPerm_apply {q : ℕ} [NeZero q] (w : ZMod q → ZMod q)
    (hw : Function.Bijective (fun i : ZMod q ↦ i + w i)) (i : Fin q) :
    ZMod.finEquiv q (validBlockToPerm w hw i) = ZMod.finEquiv q i + w (ZMod.finEquiv q i) := by
  simp [validBlockToPerm]

private def permToBlockWord {q : ℕ} [NeZero q] (σ : Equiv.Perm (Fin q)) : ZMod q → ZMod q :=
  fun c ↦ ZMod.finEquiv q (σ ((ZMod.finEquiv q).symm c)) - c

private lemma permToBlockWord_bijective {q : ℕ} [NeZero q] (σ : Equiv.Perm (Fin q)) :
    Function.Bijective (fun i : ZMod q ↦ i + permToBlockWord σ i) := by
  have heq : (fun i : ZMod q ↦ i + permToBlockWord σ i) =
      fun i ↦ ZMod.finEquiv q (σ ((ZMod.finEquiv q).symm i)) := by
    ext i
    simp [permToBlockWord, add_sub_cancel]
  rw [heq]
  exact (ZMod.finEquiv q).toEquiv.bijective.comp
    (σ.bijective.comp (ZMod.finEquiv q).toEquiv.symm.bijective)

private lemma blockPermSign_valid {ℓ q : ℕ} [NeZero q]
    (σ : Fin ℓ → Equiv.Perm (Fin q)) :
    (∏ b : Fin ℓ,
        ∏ i : Fin q, circulantZMat q i (σ b i)) =
      ∏ p : BlockPos ℓ q,
        (MvPolynomial.X (permToBlockWord (σ p.1) p.2) : MvPolynomial (ZMod q) ℂ) := by
  rw [← Fintype.prod_equiv (Equiv.prodCongr (Equiv.refl (Fin ℓ)) (ZMod.finEquiv q).toEquiv)
    (fun p : Fin ℓ × Fin q ↦ circulantZMat q p.2 (σ p.1 p.2))
    (fun p : BlockPos ℓ q ↦
      (MvPolynomial.X (permToBlockWord (σ p.1) p.2) : MvPolynomial (ZMod q) ℂ))
    (fun ⟨b, i⟩ ↦ by simp [circulantZMat_apply, permToBlockWord])]
  exact (Fintype.prod_prod_type (fun p : Fin ℓ × Fin q ↦
    circulantZMat q p.2 (σ p.1 p.2))).symm

/-- Bijection between `Fin ℓ → Equiv.Perm (Fin q)` and
`{w : BlockPos ℓ q → ZMod q // IsValidAssignment w}`. -/
private noncomputable def blockPermEquivValid {ℓ q : ℕ} [NeZero q] :
    (Fin ℓ → Equiv.Perm (Fin q)) ≃ {w : BlockPos ℓ q → ZMod q // IsValidAssignment w} where
  toFun σ := ⟨fun p ↦ permToBlockWord (σ p.1) p.2,
    (isValidAssignment_iff_forall_block _).mpr fun b ↦ permToBlockWord_bijective (σ b)⟩
  invFun w := fun b ↦ validBlockToPerm (fun i ↦ w.1 (b, i))
    (((isValidAssignment_iff_forall_block w.1).mp w.2) b)
  left_inv σ := by
    funext b
    apply Equiv.Perm.ext
    intro i
    apply (ZMod.finEquiv q).injective
    simp [validBlockToPerm_apply, permToBlockWord]
  right_inv w := by
    apply Subtype.ext
    ext ⟨b, i⟩
    simp [permToBlockWord, validBlockToPerm_apply]

private lemma sum_pow_eq_sum_pi_prod {α R : Type*} [Fintype α] [CommSemiring R] (ℓ : ℕ)
    (f : α → R) :
    (∑ a : α, f a) ^ ℓ = ∑ g : Fin ℓ → α, ∏ b : Fin ℓ, f (g b) := by
  have h : (∑ a : α, f a) ^ ℓ = ∏ _b : Fin ℓ, ∑ a : α, f a := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h]
  exact Fintype.prod_sum (fun (_ : Fin ℓ) a ↦ f a)

/-- Coefficient formula for `(circulantZMat q).permanent ^ ℓ` (`eq:count`):
`[z^r] (per C_q(z)) ^ ℓ = (validAssignments ℓ q r).card`. -/
theorem coeff_permanent_circulantZMat_pow (ℓ q : ℕ) [NeZero q] (r : ZMod q → ℕ) :
    ((circulantZMat q).permanent ^ ℓ).coeff (compToFinsupp r) =
      ((validAssignments ℓ q r).card : ℂ) := by
  have hperm_eq : (circulantZMat q).permanent =
      ∑ σ : Equiv.Perm (Fin q), ∏ i : Fin q, circulantZMat q i (σ i) := by
    rw [← Matrix.permanent_transpose, Matrix.permanent]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Matrix.transpose_apply]
  have hpow : (circulantZMat q).permanent ^ ℓ =
      ∑ σ : Fin ℓ → Equiv.Perm (Fin q), ∏ b : Fin ℓ, ∏ i : Fin q, circulantZMat q i (σ b i) := by
    rw [hperm_eq, sum_pow_eq_sum_pi_prod]
  rw [hpow, MvPolynomial.coeff_sum]
  simp_rw [blockPermSign_valid, coeff_prod_X_eq_ite]
  rw [Finset.sum_boole]
  norm_cast
  refine Finset.card_bij (fun σ _ p ↦ permToBlockWord (σ p.1) p.2) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact mem_validAssignments.mpr ⟨hσ,
      (isValidAssignment_iff_forall_block _).mpr fun b ↦ permToBlockWord_bijective (σ b)⟩
  · intro σ₁ _ σ₂ _ h
    exact blockPermEquivValid.injective (Subtype.ext h)
  · intro w hw
    rw [mem_validAssignments] at hw
    let σ : Fin ℓ → Equiv.Perm (Fin q) := fun b ↦
      validBlockToPerm (fun i ↦ w (b, i)) (((isValidAssignment_iff_forall_block w).mp hw.2) b)
    have heq : (fun p : BlockPos ℓ q ↦ permToBlockWord (σ p.1) p.2) = w := by
      ext ⟨b, i⟩
      simp [σ, permToBlockWord, validBlockToPerm_apply]
    refine ⟨σ, ?_, heq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [heq]
    exact hw.1

/-- Coefficient of `(circulantZMat q).det ^ ℓ` as the signed sum over `validAssignments ℓ q r`. -/
private theorem coeff_det_circulantZMat_pow_eq_sum_sign (ℓ q : ℕ) [NeZero q] (r : ZMod q → ℕ) :
    ((circulantZMat q).det ^ ℓ).coeff (compToFinsupp r) =
      ∑ σ : {σ : Fin ℓ → Equiv.Perm (Fin q) // freqComp (blockPermEquivValid σ).1 = r},
        (∏ b : Fin ℓ, ((Equiv.Perm.sign (σ.1 b) : ℤ) : ℂ)) := by
  have hdet_eq : (circulantZMat q).det =
      ∑ σ : Equiv.Perm (Fin q),
        MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin q, circulantZMat q i (σ i) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      simp [h, Matrix.transpose_apply]
  have hpow : (circulantZMat q).det ^ ℓ =
      ∑ σ : Fin ℓ → Equiv.Perm (Fin q),
        MvPolynomial.C (∏ b : Fin ℓ, ((Equiv.Perm.sign (σ b) : ℤ) : ℂ)) *
          ∏ b : Fin ℓ, ∏ i : Fin q, circulantZMat q i (σ b i) := by
    rw [hdet_eq, sum_pow_eq_sum_pi_prod ℓ (fun σ ↦
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin q, circulantZMat q i (σ i))]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.prod_mul_distrib, ← map_prod]
  rw [hpow, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_C_mul, blockPermSign_valid, coeff_prod_X_eq_ite, mul_ite, mul_one,
    mul_zero]
  change (∑ σ : Fin ℓ → Equiv.Perm (Fin q),
      if freqComp (blockPermEquivValid σ).1 = r then
        ∏ b : Fin ℓ, ((Equiv.Perm.sign (σ b) : ℤ) : ℂ)
      else 0) = _
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype
    (Finset.univ.filter fun σ : Fin ℓ → Equiv.Perm (Fin q) ↦
      freqComp (blockPermEquivValid σ).1 = r)
    (fun σ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ σ)))
    (fun σ ↦ ∏ b : Fin ℓ, ((Equiv.Perm.sign (σ b) : ℤ) : ℂ))

/-- Lemma `lem:coefficient-reduction` (`\label{eq:spectrum}`):
for every frequency `a` of composition `r`, `ρ(a) = [z^r] (det C_q)^ℓ / M_r` and
`|ρ(a)| ≤ [z^r] (per C_q)^ℓ / M_r = |E_r| / M_r`. -/
theorem normalizedEigenvalue_eq_coeff_det_div {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) [NeZero q] (a : Fin n → ZMod q) :
    (normalizedEigenvalue q ℓ n a : ℂ) =
      ((circulantZMat q).det ^ ℓ).coeff (compToFinsupp (freqComp a)) /
        (multinomialCount (freqComp a) : ℂ) := by
  rw [det_circulantZMat_pow]
  exact (normalizedEigenvalue_eq_sym_inner_and_coeff hq hℓ hn a).2

/-- Lemma `lem:coefficient-reduction` inequality:
`|\rho(a)| \le ([z^r] (\per C_q)^\ell) / M_r = |E_r| / M_r`. -/
theorem abs_normalizedEigenvalue_le_coeff_permanent_div {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) [NeZero q] (a : Fin n → ZMod q) :
    |normalizedEigenvalue q ℓ n a| ≤
      (((circulantZMat q).permanent ^ ℓ).coeff (compToFinsupp (freqComp a))).re /
        (multinomialCount (freqComp a) : ℝ) := by
  let r := freqComp a
  have hcast : |normalizedEigenvalue q ℓ n a| = ‖(normalizedEigenvalue q ℓ n a : ℂ)‖ := by
    simp [Complex.norm_real]
  have hm_pos : (0 : ℝ) < (multinomialCount r : ℝ) := Nat.cast_pos.mpr (multinomialCount_pos r)
  have hnorm_det :
      ‖((circulantZMat q).det ^ ℓ).coeff (compToFinsupp r)‖ ≤
        ((validAssignments ℓ q r).card : ℝ) := by
    rw [coeff_det_circulantZMat_pow_eq_sum_sign]
    have htri := norm_sum_le
      (Finset.univ : Finset {σ : Fin ℓ → Equiv.Perm (Fin q) //
        freqComp (blockPermEquivValid σ).1 = r})
      (fun σ ↦ ∏ b : Fin ℓ, ((Equiv.Perm.sign (σ.1 b) : ℤ) : ℂ))
    have hunit : ∀ σ : {σ : Fin ℓ → Equiv.Perm (Fin q) //
        freqComp (blockPermEquivValid σ).1 = r},
        ‖∏ b : Fin ℓ, ((Equiv.Perm.sign (σ.1 b) : ℤ) : ℂ)‖ = 1 := by
      intro σ
      rw [norm_prod]
      refine Finset.prod_eq_one fun b _ ↦ ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign (σ.1 b)) with h | h <;> simp [h]
    simp_rw [hunit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at htri
    have hcard :
        Fintype.card {σ : Fin ℓ → Equiv.Perm (Fin q) //
          freqComp (blockPermEquivValid σ).1 = r} = (validAssignments ℓ q r).card := by
      rw [Fintype.card_of_subtype (Finset.univ.filter fun σ : Fin ℓ → Equiv.Perm (Fin q) ↦
        freqComp (blockPermEquivValid σ).1 = r) (fun _ ↦ by simp)]
      refine Finset.card_bij (fun σ _ ↦ (blockPermEquivValid σ).1) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        exact mem_validAssignments.mpr ⟨hσ, (blockPermEquivValid σ).2⟩
      · intro σ₁ _ σ₂ _ h
        exact blockPermEquivValid.injective (Subtype.ext h)
      · intro w hw
        rw [mem_validAssignments] at hw
        refine ⟨blockPermEquivValid.symm ⟨w, hw.2⟩, ?_, ?_⟩
        · simp [hw.1]
        · exact congrArg Subtype.val (blockPermEquivValid.apply_symm_apply ⟨w, hw.2⟩)
    rwa [hcard] at htri
  rw [hcast, normalizedEigenvalue_eq_coeff_det_div hq hℓ hn a, norm_div, Complex.norm_natCast,
    coeff_permanent_circulantZMat_pow, Complex.natCast_re]
  exact div_le_div_of_nonneg_right hnorm_det hm_pos.le

/-- Theorem `thm:permanent` (`\label{eq:permanent}`, Uniform coefficient bound):
for every nonmonochromatic composition `r` of `n = q * ℓ` (`2 ≤ q`, `1 ≤ ℓ`,
`Even ((q - 1) * ℓ)`),
`[z^r] (per C_q(z))^ℓ ≤ (multinomialCount r : ℝ) / ((n : ℝ) - 1)`. -/
theorem coeff_permanent_circulantZMat_pow_le {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) (hpar : Even ((q - 1) * ℓ)) [NeZero q] {r : ZMod q → ℕ}
    (hr : IsComposition n r) (hmono : ¬ IsMonochromatic n r) :
    (((circulantZMat q).permanent ^ ℓ).coeff (compToFinsupp r)).re ≤
      (multinomialCount r : ℝ) / ((n : ℝ) - 1) := by
  rw [coeff_permanent_circulantZMat_pow, Complex.natCast_re]
  have hdiv := card_validAssignments_le_div_sub_one hq hℓ hpar (hn ▸ hr) (hn ▸ hmono)
  have hm_pos : (0 : ℝ) < (multinomialCount r : ℝ) := Nat.cast_pos.mpr (multinomialCount_pos r)
  have hnR : (n : ℝ) = (q : ℝ) * (ℓ : ℝ) := by exact_mod_cast hn
  rw [← hnR] at hdiv
  calc ((validAssignments ℓ q r).card : ℝ)
    _ = (((validAssignments ℓ q r).card : ℝ) / (multinomialCount r : ℝ)) *
          (multinomialCount r : ℝ) := (div_mul_cancel₀ _ hm_pos.ne').symm
    _ ≤ (1 / ((n : ℝ) - 1)) * (multinomialCount r : ℝ) :=
        mul_le_mul_of_nonneg_right hdiv hm_pos.le
    _ = (multinomialCount r : ℝ) / ((n : ℝ) - 1) := by ring

/-- Lemma `lem:nonmonochromatic-bound` (`\label{eq:nonconstant}`):
for every frequency `a` with nonmonochromatic composition in the even-parity balanced regime,
$|\rho(a)| \le 1 / (n - 1)$ and $\lambda(a) \ge -D_{q,n} / (n - 1)$. -/
theorem normalizedEigenvalue_abs_le_of_not_isMonochromatic {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) (hpar : Even ((q - 1) * ℓ)) [NeZero q] {a : Fin n → ZMod q}
    (hmono : ¬ IsMonochromatic n (freqComp a)) :
    |normalizedEigenvalue q ℓ n a| ≤ 1 / ((n : ℝ) - 1) ∧
      -(balancedDegree q ℓ n : ℝ) / ((n : ℝ) - 1) ≤ fourierEigenvalue ℓ a := by
  have h1 : |normalizedEigenvalue q ℓ n a| ≤ 1 / ((n : ℝ) - 1) := by
    have hcoef := abs_normalizedEigenvalue_le_coeff_permanent_div hq hℓ hn a
    rw [coeff_permanent_circulantZMat_pow, Complex.natCast_re] at hcoef
    have hr : IsComposition (q * ℓ) (freqComp a) := by
      simpa [hn] using isComposition_freqComp a
    have hm : ¬ IsMonochromatic (q * ℓ) (freqComp a) := by
      simpa [hn] using hmono
    have hswitch := card_validAssignments_le_div_sub_one hq hℓ hpar hr hm
    conv_rhs => rw [hn]
    push_cast
    exact hcoef.trans hswitch
  have h2 : -(balancedDegree q ℓ n : ℝ) / ((n : ℝ) - 1) ≤ fourierEigenvalue ℓ a := by
    have hDpos : (0 : ℝ) < (balancedDegree q ℓ n : ℝ) :=
      Nat.cast_pos.mpr (balancedDegree_pos hn)
    have hlow : -(1 / ((n : ℝ) - 1)) ≤ normalizedEigenvalue q ℓ n a :=
      (abs_le.mp h1).1
    have hmul := mul_le_mul_of_nonneg_left hlow hDpos.le
    rw [normalizedEigenvalue_def, mul_div_cancel₀ _ hDpos.ne'] at hmul
    linarith [show (balancedDegree q ℓ n : ℝ) * -(1 / ((n : ℝ) - 1)) =
      -(balancedDegree q ℓ n : ℝ) / ((n : ℝ) - 1) by ring]
  exact ⟨h1, h2⟩

/-! ### 4. Section 5 Attainment and Full Main Spectral Theorem (`thm:main`) -/

/-- The attaining frequency vector $a = (1, -1, 0, \ldots, 0) \in \mathbb{Z}_q^n$ from Section 5. -/
def attainmentFreq (q n : ℕ) : Fin n → ZMod q :=
  fun j ↦ if (j : ℕ) = 0 then (1 : ZMod q)
    else if (j : ℕ) = 1 then (-1 : ZMod q) else (0 : ZMod q)

/-- Definitional expansion of `attainmentFreq`. -/
theorem attainmentFreq_def (q n : ℕ) :
    attainmentFreq q n =
      fun j : Fin n ↦ if (j : ℕ) = 0 then (1 : ZMod q)
        else if (j : ℕ) = 1 then (-1 : ZMod q) else (0 : ZMod q) :=
  rfl

/-- Evaluation of `attainmentFreq` at index `j`. -/
@[simp]
theorem attainmentFreq_apply (q n : ℕ) (j : Fin n) :
    attainmentFreq q n j =
      if (j : ℕ) = 0 then (1 : ZMod q) else if (j : ℕ) = 1 then (-1 : ZMod q) else
        (0 : ZMod q) :=
  rfl

/-- In the even-parity balanced regime (`q ≥ 2`, `ℓ ≥ 1`, `(q - 1) * ℓ` even, `n = q * ℓ`), we
necessarily have `3 ≤ n`. -/
theorem three_le_of_even_balanced {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ) (hn : n = q * ℓ)
    (hpar : Even ((q - 1) * ℓ)) : 3 ≤ n := by
  by_cases hq2 : q = 2
  · subst hq2
    have hℓ_even : Even ℓ := by simpa using hpar
    rcases hℓ_even with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by omega
    nlinarith
  · have hq3 : 3 ≤ q := by omega
    nlinarith

/-- For `2 ≤ q` and `3 ≤ n`, `attainmentFreq q n` has nonmonochromatic composition. -/
theorem not_isMonochromatic_attainmentFreq {q n : ℕ} (hq : 2 ≤ q) (hn3 : 3 ≤ n) :
    ¬ IsMonochromatic n (freqComp (attainmentFreq q n)) := by
  rw [isMonochromatic_freqComp_iff]
  rintro ⟨c, hc⟩
  have h0 : attainmentFreq q n ⟨0, by omega⟩ = 1 := by simp
  have h2 : attainmentFreq q n ⟨2, by omega⟩ = 0 := by simp
  have h10 : (1 : ZMod q) = 0 := by
    have := congrFun hc ⟨0, by omega⟩
    have := congrFun hc ⟨2, by omega⟩
    simp_all
  have : Fact (1 < q) := ⟨hq⟩
  exact one_ne_zero h10

private def pairFreq (q n : ℕ) (j k : Fin n) : Fin n → ZMod q :=
  fun i ↦ if i = j then 1 else if i = k then -1 else 0

private lemma freqComp_pairFreq_eq_attainmentFreq {q n : ℕ} (hn3 : 3 ≤ n)
    {j k : Fin n} (hjk : j ≠ k) :
    freqComp (pairFreq q n j k) = freqComp (attainmentFreq q n) := by
  let p₀ : Fin n := ⟨0, by omega⟩
  let p₁ : Fin n := ⟨1, by omega⟩
  have hp01 : p₀ ≠ p₁ := fun h ↦ by
    have := congrArg Fin.val h
    simp [p₀, p₁] at this
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap p₀ j
  have hσ1_0 : σ₁ p₀ = j := Equiv.swap_apply_left p₀ j
  have hσ1_1_ne : σ₁ p₁ ≠ j := by
    intro h
    exact hp01 (σ₁.injective (hσ1_0.trans h.symm))
  let σ₂ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ p₁) k
  let π : Equiv.Perm (Fin n) := σ₁.trans σ₂
  have hπ0 : π p₀ = j := by
    simp only [π, Equiv.trans_apply, hσ1_0, σ₂]
    exact Equiv.swap_apply_of_ne_of_ne hσ1_1_ne.symm hjk
  have hπ1 : π p₁ = k := by
    simp only [π, Equiv.trans_apply, σ₂]
    exact Equiv.swap_apply_left (σ₁ p₁) k
  have hcomp : pairFreq q n j k ∘ π = attainmentFreq q n := by
    ext i
    simp only [Function.comp_apply, pairFreq, attainmentFreq_apply]
    by_cases hi0 : (i : ℕ) = 0
    · have hip0 : i = p₀ := Fin.ext hi0
      subst hip0
      simp [hπ0, hi0]
    · have hi_ne0 : i ≠ p₀ := fun h ↦ hi0 (congrArg Fin.val h)
      have hπi_j : π i ≠ j := fun h ↦ hi_ne0 (π.injective (h.trans hπ0.symm))
      by_cases hi1 : (i : ℕ) = 1
      · have hip1 : i = p₁ := Fin.ext hi1
        subst hip1
        simp [hπ1, hi1, hjk.symm]
      · have hi_ne1 : i ≠ p₁ := fun h ↦ hi1 (congrArg Fin.val h)
        have hπi_k : π i ≠ k := fun h ↦ hi_ne1 (π.injective (h.trans hπ1.symm))
        simp [hi0, hi1, hπi_j, hπi_k]
  simpa [hcomp] using (freqComp_comp_equiv π (pairFreq q n j k)).symm

/-- Attainment evaluation (Section 5):
$\rho((1, -1, 0, \ldots, 0)) = -1 / (n - 1)$ and
$\lambda((1, -1, 0, \ldots, 0)) = -D_{q,n} / (n - 1)$. -/
theorem normalizedEigenvalue_attainmentFreq {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) (hn3 : 3 ≤ n) [NeZero q] :
    normalizedEigenvalue q ℓ n (attainmentFreq q n) = -1 / ((n : ℝ) - 1) ∧
      fourierEigenvalue ℓ (attainmentFreq q n) =
        -(balancedDegree q ℓ n : ℝ) / ((n : ℝ) - 1) := by
  have hsum_zero : ∀ s ∈ balancedShiftsFinset q ℓ n,
      (∑ j : Fin n, zmodPow q (s j)) = 0 := by
    intro s hs
    rw [mem_balancedShiftsFinset_iff] at hs
    rw [← Finset.sum_fiberwise_of_maps_to (g := s) (t := Finset.univ)
      (fun j _ ↦ Finset.mem_univ (s j))]
    have hcongr : ∀ c : ZMod q,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ s j = c), zmodPow q (s j) =
          (ℓ : ℂ) * zmodPow q c := by
      intro c
      have h1 := Finset.sum_congr rfl
        fun j (hj : j ∈ Finset.univ.filter (fun j : Fin n ↦ s j = c)) ↦
          congrArg (zmodPow q) (Finset.mem_filter.mp hj).2
      rw [h1, Finset.sum_const, ← letterCount_def, hs c, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun c _ ↦ hcongr c, ← Finset.mul_sum, sum_zmodPow_univ hq, mul_zero]
  have hdouble :
      (0 : ℝ) =
        ∑ j : Fin n, ∑ k : Fin n,
          (∑ s ∈ balancedShiftsFinset q ℓ n, zmodPow q (s j - s k)).re := by
    have h0 : ∑ s ∈ balancedShiftsFinset q ℓ n,
        (∑ j : Fin n, zmodPow q (s j)) * star (∑ k : Fin n, zmodPow q (s k)) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by rw [hsum_zero s hs, zero_mul]
    have hexp : ∀ s : Fin n → ZMod q,
        ((∑ j : Fin n, zmodPow q (s j)) * star (∑ k : Fin n, zmodPow q (s k))).re =
          ∑ j : Fin n, ∑ k : Fin n, (zmodPow q (s j - s k)).re := by
      intro s
      rw [star_sum, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [star_zmodPow, ← zmodPow_add, sub_eq_add_neg]
    have hre := congrArg Complex.re h0
    rw [Complex.zero_re, Complex.re_sum] at hre
    simp_rw [hexp] at hre
    rw [Finset.sum_comm] at hre
    have hswap3 : ∀ j : Fin n,
        (∑ s ∈ balancedShiftsFinset q ℓ n, ∑ k : Fin n, (zmodPow q (s j - s k)).re) =
          ∑ k : Fin n, (∑ s ∈ balancedShiftsFinset q ℓ n, zmodPow q (s j - s k)).re := by
      intro j
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.re_sum]
    rw [Finset.sum_congr rfl fun j _ ↦ hswap3 j] at hre
    exact hre.symm
  have hpair_val : ∀ j k : Fin n,
      (∑ s ∈ balancedShiftsFinset q ℓ n, zmodPow q (s j - s k)).re =
        if j = k then (balancedDegree q ℓ n : ℝ)
        else (balancedDegree q ℓ n : ℝ) * normalizedEigenvalue q ℓ n (attainmentFreq q n) := by
    intro j k
    split_ifs with hjk
    · subst hjk
      simp [sub_self, card_balancedShiftsFinset hn]
    · have hwave : ∀ s : Fin n → ZMod q,
          zmodPow q (s j - s k) = fourierWave (pairFreq q n j k) s := by
        intro s
        rw [fourierWave_def]
        congr 1
        have hsum : (∑ i : Fin n, pairFreq q n j k i * s i) = s j + (-1 : ZMod q) * s k := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩)]
          have hzero : ∑ i ∈ (Finset.univ.erase j).erase k, pairFreq q n j k i * s i = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            rw [Finset.mem_erase, Finset.mem_erase] at hi
            simp [pairFreq, hi.2.1, hi.1]
          rw [hzero, add_zero]
          simp [pairFreq, Ne.symm hjk]
        rw [hsum]
        ring
      simp_rw [hwave]
      have hC := congrArg Complex.re (coe_fourierEigenvalue_eq_sum hq hℓ (pairFreq q n j k))
      rw [Complex.ofReal_re] at hC
      rw [← hC,
        ← normalizedEigenvalue_eq_of_freqComp_eq (freqComp_pairFreq_eq_attainmentFreq hn3 hjk),
        normalizedEigenvalue_def]
      have hDne : (balancedDegree q ℓ n : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (balancedDegree_pos hn).ne'
      rw [mul_div_cancel₀ _ hDne]
  simp_rw [hpair_val] at hdouble
  have hsum_eval :
      (∑ j : Fin n, ∑ k : Fin n,
        if j = k then (balancedDegree q ℓ n : ℝ)
        else (balancedDegree q ℓ n : ℝ) * normalizedEigenvalue q ℓ n (attainmentFreq q n)) =
      (n : ℝ) * (balancedDegree q ℓ n : ℝ) +
        (n : ℝ) * ((n : ℝ) - 1) * (balancedDegree q ℓ n : ℝ) *
          normalizedEigenvalue q ℓ n (attainmentFreq q n) := by
    have hinner_j : ∀ j : Fin n,
        (∑ k : Fin n,
          if j = k then (balancedDegree q ℓ n : ℝ)
          else (balancedDegree q ℓ n : ℝ) * normalizedEigenvalue q ℓ n (attainmentFreq q n)) =
        (balancedDegree q ℓ n : ℝ) +
          ((n : ℝ) - 1) * ((balancedDegree q ℓ n : ℝ) *
            normalizedEigenvalue q ℓ n (attainmentFreq q n)) := by
      intro j
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [↓reduceIte]
      have hrest : ∀ k ∈ Finset.univ.erase j,
          (if j = k then (balancedDegree q ℓ n : ℝ)
           else (balancedDegree q ℓ n : ℝ) * normalizedEigenvalue q ℓ n (attainmentFreq q n)) =
          (balancedDegree q ℓ n : ℝ) * normalizedEigenvalue q ℓ n (attainmentFreq q n) := by
        intro k hk
        rw [Finset.mem_erase] at hk
        simp [hk.1.symm]
      rw [Finset.sum_congr rfl hrest, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    simp_rw [hinner_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum_eval] at hdouble
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hDpos : (0 : ℝ) < (balancedDegree q ℓ n : ℝ) :=
    Nat.cast_pos.mpr (balancedDegree_pos hn)
  have hrho : normalizedEigenvalue q ℓ n (attainmentFreq q n) = -1 / ((n : ℝ) - 1) := by
    have hmul : (n : ℝ) * (balancedDegree q ℓ n : ℝ) *
        (1 + ((n : ℝ) - 1) * normalizedEigenvalue q ℓ n (attainmentFreq q n)) = 0 := by
      linarith
    have hnD_ne : (n : ℝ) * (balancedDegree q ℓ n : ℝ) ≠ 0 := (mul_pos hn_pos hDpos).ne'
    have hlin := (mul_eq_zero.mp hmul).resolve_left hnD_ne
    field_simp [hn1_pos.ne']
    linarith
  refine ⟨hrho, ?_⟩
  rw [normalizedEigenvalue_def, div_eq_iff hDpos.ne'] at hrho
  rw [hrho]
  ring

/-- Even-parity case of Theorem `thm:main`: for `q ≥ 2`, `ℓ ≥ 1`, `n = q * ℓ`, and
`Even ((q - 1) * ℓ)`, the least adjacency eigenvalue of `balancedHadamardGraph q ℓ n` equals
`-(balancedDegree q ℓ n : ℝ) / ((n : ℝ) - 1)`. -/
theorem minAdjEigenvalue_balancedHadamardGraph_of_even {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) (hpar : Even ((q - 1) * ℓ)) [NeZero q] :
    minAdjEigenvalue (balancedHadamardGraph q ℓ n) =
      -(balancedDegree q ℓ n : ℝ) / ((n : ℝ) - 1) := by
  have hn3 : 3 ≤ n := three_le_of_even_balanced hq hℓ hn hpar
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hDpos : (0 : ℝ) < (balancedDegree q ℓ n : ℝ) :=
    Nat.cast_pos.mpr (balancedDegree_pos hn)
  rw [minAdjEigenvalue_balancedHadamardGraph_eq_inf' hq hℓ]
  refine le_antisymm ?_ ?_
  · have hatt := (normalizedEigenvalue_attainmentFreq hq hℓ hn hn3).2
    rw [← hatt]
    exact Finset.inf'_le _ (Finset.mem_univ (attainmentFreq q n))
  · refine (Finset.le_inf'_iff _ _).mpr fun a _ ↦ ?_
    by_cases hmono : IsMonochromatic n (freqComp a)
    · obtain ⟨c, hc⟩ := (isMonochromatic_freqComp_iff a).mp hmono
      subst hc
      have hconst := normalizedEigenvalue_const_of_even hq hℓ hn hpar c
      rw [normalizedEigenvalue_def, div_eq_one_iff_eq hDpos.ne'] at hconst
      rw [hconst]
      have hneg : -(balancedDegree q ℓ n : ℝ) / ((n : ℝ) - 1) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hDpos.le) hn1_pos.le
      exact hneg.trans hDpos.le
    · exact (normalizedEigenvalue_abs_le_of_not_isMonochromatic hq hℓ hn hpar hmono).2

/-- Theorem `thm:main` (Least adjacency eigenvalue of $\Om$):
for all `q ≥ 2`, `ℓ ≥ 1`, and `n = q * ℓ`,
- if `(q - 1) * ℓ` is even, `minAdjEigenvalue (balancedHadamardGraph q ℓ n) = -D_{q,n} / (n - 1)`;
- if `(q - 1) * ℓ` is odd, `minAdjEigenvalue (balancedHadamardGraph q ℓ n) = -D_{q,n}`. -/
theorem minAdjEigenvalue_balancedHadamardGraph {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) [NeZero q] :
    (Even ((q - 1) * ℓ) →
      minAdjEigenvalue (balancedHadamardGraph q ℓ n) =
        -(balancedDegree q ℓ n : ℝ) / ((n : ℝ) - 1)) ∧
    (Odd ((q - 1) * ℓ) →
      minAdjEigenvalue (balancedHadamardGraph q ℓ n) = -(balancedDegree q ℓ n : ℝ)) :=
  ⟨fun hpar ↦ minAdjEigenvalue_balancedHadamardGraph_of_even hq hℓ hn hpar,
   fun hodd ↦ minAdjEigenvalue_balancedHadamardGraph_of_odd hq hℓ hn hodd⟩

/-! ### 5. Appendix D.3 Worked Example (`ex:coefficient-counting`) -/

section Examples

/-- Example `ex:coefficient-counting`: for $q = 3, \ell = 1$, and composition $r = (1, 1, 1)$,
$[z_0 z_1 z_2] \per C_3(z) = 3$. -/
theorem coeff_permanent_circulantZMat_three :
    ((circulantZMat 3).permanent ^ 1).coeff (compToFinsupp (fun _ ↦ 1)) = 3 := by
  rw [coeff_permanent_circulantZMat_pow 1 3 (fun _ ↦ 1), card_validAssignments_three_one]
  norm_num

/-- Example `ex:coefficient-counting`: for $q = 3, \ell = 1$, every valid word of composition
$(1, 1, 1)$ has column permutation sign $-1$, so $[z_0 z_1 z_2] \det C_3(z) = -3$. -/
theorem coeff_det_circulantZMat_three :
    ((circulantZMat 3).det ^ 1).coeff (compToFinsupp (fun _ ↦ 1)) = -3 := by
  rw [coeff_det_circulantZMat_pow_eq_sum_sign 1 3 (fun _ ↦ 1)]
  have hterm : ∀ σ : {σ : Fin 1 → Equiv.Perm (Fin 3) //
      freqComp (blockPermEquivValid σ).1 = fun _ ↦ 1},
      (∏ b : Fin 1, ((Equiv.Perm.sign (σ.1 b) : ℤ) : ℂ)) = -1 := by
    rintro ⟨σ, hσ⟩
    have hcomp : freqComp (permToBlockWord (σ 0)) = fun _ ↦ 1 := by
      ext c
      have h1 : freqComp (permToBlockWord (σ 0)) c =
          freqComp (blockPermEquivValid σ).1 c := by
        simp only [blockPermEquivValid, Equiv.coe_fn_mk, freqComp_apply]
        refine Finset.card_bij (fun x _ ↦ ((0 : Fin 1), x))
          (fun x hx ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hx)
          (fun x₁ _ x₂ _ h ↦ (Prod.ext_iff.mp h).2)
          (fun p hp ↦ ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨p.2, by simpa [Fin.eq_zero p.1] using hp,
          Prod.ext (Fin.eq_zero p.1).symm rfl⟩
      rw [h1]
      exact congrFun hσ c
    have hsign_all : ∀ p : Equiv.Perm (Fin 3),
        freqComp (permToBlockWord p) = (fun _ ↦ 1) → Equiv.Perm.sign p = -1 := by
      decide
    have hsign : Equiv.Perm.sign (σ 0) = -1 := hsign_all (σ 0) hcomp
    simp [hsign]
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard :
      Fintype.card {σ : Fin 1 → Equiv.Perm (Fin 3) //
        freqComp (blockPermEquivValid σ).1 = fun _ ↦ 1} = 3 := by
    trans (validAssignments 1 3 fun _ ↦ 1).card
    · rw [Fintype.card_of_subtype (Finset.univ.filter fun σ : Fin 1 → Equiv.Perm (Fin 3) ↦
        freqComp (blockPermEquivValid σ).1 = fun _ ↦ 1) (fun _ ↦ by simp)]
      refine Finset.card_bij (fun σ _ ↦ (blockPermEquivValid σ).1) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        exact mem_validAssignments.mpr ⟨hσ, (blockPermEquivValid σ).2⟩
      · intro σ₁ _ σ₂ _ h
        exact blockPermEquivValid.injective (Subtype.ext h)
      · intro w hw
        rw [mem_validAssignments] at hw
        refine ⟨blockPermEquivValid.symm ⟨w, hw.2⟩, ?_, ?_⟩
        · simp [hw.1]
        · exact congrArg Subtype.val (blockPermEquivValid.apply_symm_apply ⟨w, hw.2⟩)
    · exact card_validAssignments_three_one
  rw [hcard]
  norm_num

/-- Example `ex:coefficient-counting`: for $q = 3, \ell = 1$ and $a = (0, 1, 2)$,
$\rho(a) = -3 / 6 = -1 / 2$. -/
theorem example_normalizedEigenvalue_three_one :
    normalizedEigenvalue 3 1 3 (![0, 1, 2] : Fin 3 → ZMod 3) = -1 / 2 := by
  have hcomp : freqComp (![0, 1, 2] : Fin 3 → ZMod 3) = fun _ ↦ 1 := by
    ext c
    fin_cases c <;> decide
  have hC := normalizedEigenvalue_eq_coeff_det_div (q := 3) (ℓ := 1) (n := 3)
    (by omega) (by omega) rfl (![0, 1, 2] : Fin 3 → ZMod 3)
  rw [hcomp, coeff_det_circulantZMat_three] at hC
  have hmult : multinomialCount (fun _ : ZMod 3 ↦ 1) = 6 := by
    rw [← card_assignmentsOfComp (ℓ := 1) (q := 3) (by simp [isComposition_iff, ZMod.card])]
    exact card_assignmentsOfComp_three_one
  rw [hmult] at hC
  norm_num at hC
  exact Complex.ofReal_injective (by push_cast; rw [hC]; norm_num)

end Examples

end Papers.arxiv_2609_15757
