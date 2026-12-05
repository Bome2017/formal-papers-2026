module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayanava Dasgupta, Naqueeb Ahmad Warsi,
   Premanshu Chatterjee, "Uniqueness, Cramér-Rao Efficiency and Concentration Bounds for Quantum
   U-Statistics", arXiv:2609.08745 (v1), https://arxiv.org/abs/2609.08745. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08745.SubsystemLift
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Data.Matrix.Basis

/-!
# Marginal Kernels, Monomial Gradient Equivalence, and Classical Conditional Expectations

This module formalizes Section II-B/C and Appendix A of `arXiv:2609.08745v1`:
1. General `r`-th order marginal kernels `marginalKernel`,
   first-order marginal kernels `firstMarginalKernel`, trace duality,
   Hermitian preservation, and permutation-invariance symmetry across subsystems.
2. Hermitian trace duality (`eq_of_forall_isHermitian_trace_mul_eq`), exact analytical gradient
   `monomialGrad` for homogeneous monomials `f_B(ρ) = Tr[B ρ^m]`, directional
   differentiation of matrix powers and Kronecker powers, and **Lemma 1** (`\label{lem:grad_marg}`,
   `firstMarginalKernel_eq_monomialGrad_of_trace_eq` and
   `firstMarginalKernel_symmetrize_monoHermKernel`): `∇ f_B(ρ) = m O^{\mathrm{sym}}_{B,1}`.
3. **Appendix A**: when `O` and `ρ`
   diagonalize in a common product eigenbasis, `marginalKernel` diagonalizes with eigenvalues given
   by the classical conditional expectation over the traced-out subsystems.

## Main declarations

* `Papers.arxiv_2609_08745.splitPrefixEquiv`, `Papers.arxiv_2609_08745.padBlock`,
  `Papers.arxiv_2609_08745.marginalKernel`, `Papers.arxiv_2609_08745.firstMarginalKernel`,
  `Papers.arxiv_2609_08745.marginal_piKronecker_eq_firstMarginalKernel`.
* `Papers.arxiv_2609_08745.eq_of_forall_isHermitian_trace_mul_eq`,
  `Papers.arxiv_2609_08745.monomialGrad`,
  `Papers.arxiv_2609_08745.firstMarginalKernel_eq_monomialGrad_of_trace_eq`,
  `Papers.arxiv_2609_08745.firstMarginalKernel_symmetrize_monoHermKernel`.
* `Papers.arxiv_2609_08745.prodUnitary`, `Papers.arxiv_2609_08745.classicalCondExp`,
  `Papers.arxiv_2609_08745.marginalKernel_eq_classicalCondExp_of_product_eigenbasis`.

## Source correspondence

Source file: `main.tex` (`arXiv:2609.08745v1`, Section II-B, II-C,
and Appendix A).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2609_08745

section SplitPrefix

variable {d : Type*}

/-- Canonical index splitting `(Fin (r + s) → d) ≃ (Fin r → d) × (Fin s → d)` separating the
first `r` subsystems from the remaining `s` subsystems. -/
def splitPrefixEquiv (r s : ℕ) : (Fin (r + s) → d) ≃ (Fin r → d) × (Fin s → d) where
  toFun x := (x ∘ Fin.castAdd s, x ∘ Fin.natAdd r)
  invFun p := Fin.append p.1 p.2
  left_inv x := by
    ext i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;> simp [Fin.append_left, Fin.append_right]
  right_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]

@[simp, grind =]
theorem splitPrefixEquiv_apply (r s : ℕ) (x : Fin (r + s) → d) :
    splitPrefixEquiv (d := d) r s x = (x ∘ Fin.castAdd s, x ∘ Fin.natAdd r) :=
  rfl

@[simp, grind =]
theorem splitPrefixEquiv_symm_apply (r s : ℕ) (u : Fin r → d) (v : Fin s → d) :
    (splitPrefixEquiv (d := d) r s).symm (u, v) = Fin.append u v :=
  rfl

/-- Transport a bipartite block operator `A ⊗ₖ B` on `(Fin r → d) × (Fin s → d)` back to
`Fin (r + s) → d`. -/
def padBlock {r s : ℕ} (A : Matrix (Fin r → d) (Fin r → d) ℂ)
    (B : Matrix (Fin s → d) (Fin s → d) ℂ) :
    Matrix (Fin (r + s) → d) (Fin (r + s) → d) ℂ :=
  (A ⊗ₖ B).submatrix (splitPrefixEquiv r s) (splitPrefixEquiv r s)

theorem padBlock_apply {r s : ℕ} (A : Matrix (Fin r → d) (Fin r → d) ℂ)
    (B : Matrix (Fin s → d) (Fin s → d) ℂ) (x y : Fin (r + s) → d) :
    padBlock A B x y =
      A (x ∘ Fin.castAdd s) (y ∘ Fin.castAdd s) * B (x ∘ Fin.natAdd r) (y ∘ Fin.natAdd r) :=
  rfl

@[simp]
theorem padBlock_submatrix_symm {r s : ℕ} (A : Matrix (Fin r → d) (Fin r → d) ℂ)
    (B : Matrix (Fin s → d) (Fin s → d) ℂ) :
    (padBlock A B).submatrix (splitPrefixEquiv r s).symm (splitPrefixEquiv r s).symm = A ⊗ₖ B := by
  ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  simp [padBlock_apply, Fin.append_left, Fin.append_right, Function.comp_def]

@[simp]
theorem padBlock_conjTranspose {r s : ℕ} (A : Matrix (Fin r → d) (Fin r → d) ℂ)
    (B : Matrix (Fin s → d) (Fin s → d) ℂ) :
    (padBlock A B)ᴴ = padBlock Aᴴ Bᴴ := by
  ext x y
  simp [padBlock, star_mul']

@[simp]
theorem padBlock_one_one [DecidableEq d] (r s : ℕ) :
    padBlock (1 : Matrix (Fin r → d) (Fin r → d) ℂ) (1 : Matrix (Fin s → d) (Fin s → d) ℂ) = 1 := by
  ext x y
  simp only [padBlock_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : x ∘ Fin.castAdd s ≠ y ∘ Fin.castAdd s ∨ x ∘ Fin.natAdd r ≠ y ∘ Fin.natAdd r := by
      by_contra h
      push Not at h
      apply hxy
      ext i
      refine Fin.addCases (fun a ↦ congrFun h.1 a) (fun b ↦ congrFun h.2 b) i
    rcases hne with h | h <;> simp [hxy, h]

theorem padBlock_mul [Fintype d] {r s : ℕ} (A₁ A₂ : Matrix (Fin r → d) (Fin r → d) ℂ)
    (B₁ B₂ : Matrix (Fin s → d) (Fin s → d) ℂ) :
    padBlock A₁ B₁ * padBlock A₂ B₂ = padBlock (A₁ * A₂) (B₁ * B₂) := by
  apply Matrix.submatrix_injective (splitPrefixEquiv r s).symm.surjective
    (splitPrefixEquiv r s).symm.surjective
  dsimp only
  rw [padBlock_submatrix_symm]
  have hmul :
      (padBlock A₁ B₁ * padBlock A₂ B₂).submatrix (splitPrefixEquiv r s).symm
          (splitPrefixEquiv r s).symm =
        (padBlock A₁ B₁).submatrix (splitPrefixEquiv r s).symm (splitPrefixEquiv r s).symm *
          (padBlock A₂ B₂).submatrix (splitPrefixEquiv r s).symm (splitPrefixEquiv r s).symm := by
    ext p q
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp (splitPrefixEquiv r s).symm _).symm
  rw [hmul, padBlock_submatrix_symm, padBlock_submatrix_symm, ← Matrix.mul_kronecker_mul]

theorem padBlock_piKronecker {r s : ℕ} (M : Fin r → Matrix d d ℂ) (N : Fin s → Matrix d d ℂ) :
    padBlock (Matrix.piKronecker M) (Matrix.piKronecker N) =
      Matrix.piKronecker (Fin.append M N) := by
  ext x y
  simp only [padBlock_apply, Matrix.piKronecker_apply, Function.comp_apply]
  have hsum :
      (∏ i : Fin (r + s), Fin.append M N i (x i) (y i)) =
        (∏ a : Fin r, M a (x (Fin.castAdd s a)) (y (Fin.castAdd s a))) *
          (∏ b : Fin s, N b (x (Fin.natAdd r b)) (y (Fin.natAdd r b))) := by
    rw [← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun a _ ↦ ?_
      simp [finSumFinEquiv, Fin.append_left]
    · refine Finset.prod_congr rfl fun b _ ↦ ?_
      simp [finSumFinEquiv, Fin.append_right]
  exact hsum.symm

end SplitPrefix

section MarginalKernels

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The `r`-th order marginal kernel:
`O_{r+s, r} = Tr_{r+1..r+s}[O (I^{⊗ r} ⊗ ρ^{⊗ s})]`. -/
def marginalKernel (r s : ℕ) (O : Matrix (Fin (r + s) → d) (Fin (r + s) → d) ℂ)
    (ρ : Matrix d d ℂ) : Matrix (Fin r → d) (Fin r → d) ℂ :=
  Matrix.partialTraceRight
    ((O * padBlock (1 : Matrix (Fin r → d) (Fin r → d) ℂ)
      (ρ.kroneckerPower (Fin s))).submatrix
      (splitPrefixEquiv r s).symm (splitPrefixEquiv r s).symm)

theorem marginalKernel_def (r s : ℕ) (O : Matrix (Fin (r + s) → d) (Fin (r + s) → d) ℂ)
    (ρ : Matrix d d ℂ) :
    marginalKernel r s O ρ =
      Matrix.partialTraceRight
        ((O * padBlock (1 : Matrix (Fin r → d) (Fin r → d) ℂ)
          (ρ.kroneckerPower (Fin s))).submatrix
          (splitPrefixEquiv r s).symm (splitPrefixEquiv r s).symm) :=
  rfl

theorem marginalKernel_apply (r s : ℕ) (O : Matrix (Fin (r + s) → d) (Fin (r + s) → d) ℂ)
    (ρ : Matrix d d ℂ) (u₁ u₂ : Fin r → d) :
    marginalKernel r s O ρ u₁ u₂ =
      ∑ v : Fin s → d, ∑ w : Fin s → d,
        O (Fin.append u₁ v) (Fin.append u₂ w) * ρ.kroneckerPower (Fin s) w v := by
  simp only [marginalKernel_def, Matrix.partialTraceRight_apply, Matrix.submatrix_apply,
    splitPrefixEquiv_symm_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← (splitPrefixEquiv (d := d) r s).symm.sum_comp, Fintype.sum_prod_type]
  simp only [splitPrefixEquiv_symm_apply]
  have hsplit (u' : Fin r → d) :
      (∑ w : Fin s → d,
        O (Fin.append u₁ v) (Fin.append u' w) *
          padBlock (1 : Matrix (Fin r → d) (Fin r → d) ℂ)
            (ρ.kroneckerPower (Fin s)) (Fin.append u' w) (Fin.append u₂ v)) =
        if u' = u₂ then
          ∑ w : Fin s → d, O (Fin.append u₁ v) (Fin.append u₂ w) * ρ.kroneckerPower (Fin s) w v
        else 0 := by
    have hpad (w : Fin s → d) :
        padBlock (1 : Matrix (Fin r → d) (Fin r → d) ℂ)
            (ρ.kroneckerPower (Fin s)) (Fin.append u' w) (Fin.append u₂ v) =
          if u' = u₂ then ρ.kroneckerPower (Fin s) w v else 0 := by
      simp only [padBlock_apply, Matrix.one_apply, show Fin.append u' w ∘ Fin.castAdd s = u' from
        funext fun i ↦ Fin.append_left u' w i,
        show Fin.append u₂ v ∘ Fin.castAdd s = u₂ from funext fun i ↦ Fin.append_left u₂ v i,
        show Fin.append u' w ∘ Fin.natAdd r = w from funext fun i ↦ Fin.append_right u' w i,
        show Fin.append u₂ v ∘ Fin.natAdd r = v from funext fun i ↦ Fin.append_right u₂ v i]
      split_ifs <;> simp
    simp_rw [hpad]
    split_ifs with hu'
    · subst hu'; simp
    · simp
  simp_rw [hsplit]
  rw [Finset.sum_eq_single u₂]
  · simp
  · intro u' _ hu'; simp [hu']
  · simp

@[simp]
theorem marginalKernel_zero (r s : ℕ) (ρ : Matrix d d ℂ) :
    marginalKernel r s (0 : Matrix (Fin (r + s) → d) (Fin (r + s) → d) ℂ) ρ = 0 := by
  ext u₁ u₂; simp [marginalKernel_apply]

@[simp]
theorem marginalKernel_add (r s : ℕ) (O₁ O₂ : Matrix (Fin (r + s) → d) (Fin (r + s) → d) ℂ)
    (ρ : Matrix d d ℂ) :
    marginalKernel r s (O₁ + O₂) ρ = marginalKernel r s O₁ ρ + marginalKernel r s O₂ ρ := by
  ext u₁ u₂
  simp only [marginalKernel_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

@[simp]
theorem marginalKernel_sub (r s : ℕ) (O₁ O₂ : Matrix (Fin (r + s) → d) (Fin (r + s) → d) ℂ)
    (ρ : Matrix d d ℂ) :
    marginalKernel r s (O₁ - O₂) ρ = marginalKernel r s O₁ ρ - marginalKernel r s O₂ ρ := by
  ext u₁ u₂
  simp only [marginalKernel_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

@[simp]
theorem marginalKernel_smul (r s : ℕ) (c : ℂ)
    (O : Matrix (Fin (r + s) → d) (Fin (r + s) → d) ℂ) (ρ : Matrix d d ℂ) :
    marginalKernel r s (c • O) ρ = c • marginalKernel r s O ρ := by
  ext u₁ u₂
  simp only [marginalKernel_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem marginalKernel_one (r s : ℕ) {ρ : Matrix d d ℂ} (hρ : ρ.trace = 1) :
    marginalKernel r s (1 : Matrix (Fin (r + s) → d) (Fin (r + s) → d) ℂ) ρ = 1 := by
  have htr : (ρ.kroneckerPower (Fin s)).trace = 1 := by
    rw [kroneckerPower_eq_piKronecker, Matrix.trace_piKronecker, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, hρ, one_pow]
  rw [marginalKernel_def, Matrix.one_mul, padBlock_submatrix_symm,
    Matrix.partialTraceRight_kronecker, htr, one_smul]

theorem IsHermitian.marginalKernel (r s : ℕ) {O : Matrix (Fin (r + s) → d) (Fin (r + s) → d) ℂ}
    {ρ : Matrix d d ℂ} (hO : O.IsHermitian) (hρ : ρ.IsHermitian) :
    (marginalKernel r s O ρ).IsHermitian := by
  ext u₁ u₂
  simp only [Matrix.conjTranspose_apply, marginalKernel_apply, star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  have hO' : star (O (Fin.append u₂ w) (Fin.append u₁ v)) = O (Fin.append u₁ v) (Fin.append u₂ w) :=
    congrFun (congrFun hO.eq (Fin.append u₁ v)) (Fin.append u₂ w)
  have hρk : (ρ.kroneckerPower (Fin s)).IsHermitian := by
    rw [kroneckerPower_eq_piKronecker]
    exact Matrix.IsHermitian.piKronecker fun _ ↦ hρ
  have hρ' : star (ρ.kroneckerPower (Fin s) v w) = ρ.kroneckerPower (Fin s) w v :=
    congrFun (congrFun hρk.eq w) v
  rw [hO', hρ', mul_comm]

theorem trace_marginalKernel_mul (r s : ℕ) (O : Matrix (Fin (r + s) → d) (Fin (r + s) → d) ℂ)
    (ρ : Matrix d d ℂ) (X : Matrix (Fin r → d) (Fin r → d) ℂ) :
    (marginalKernel r s O ρ * X).trace =
      (O * padBlock X (ρ.kroneckerPower (Fin s))).trace := by
  rw [marginalKernel_def, ← Matrix.partialTraceRight_mul_kronecker_one,
    Matrix.trace_partialTraceRight]
  have hsub :
      (O * padBlock (1 : Matrix (Fin r → d) (Fin r → d) ℂ) (ρ.kroneckerPower (Fin s))).submatrix
            (splitPrefixEquiv r s).symm (splitPrefixEquiv r s).symm *
          (X ⊗ₖ (1 : Matrix (Fin s → d) (Fin s → d) ℂ)) =
        (O * padBlock X (ρ.kroneckerPower (Fin s))).submatrix
          (splitPrefixEquiv r s).symm (splitPrefixEquiv r s).symm := by
    have hmul := padBlock_mul (1 : Matrix (Fin r → d) (Fin r → d) ℂ) X
      (ρ.kroneckerPower (Fin s)) (1 : Matrix (Fin s → d) (Fin s → d) ℂ)
    rw [Matrix.one_mul, Matrix.mul_one] at hmul
    rw [← padBlock_submatrix_symm X (1 : Matrix (Fin s → d) (Fin s → d) ℂ),
      Matrix.submatrix_mul_equiv, Matrix.mul_assoc, hmul]
  rw [hsub]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp (splitPrefixEquiv (d := d) r s).symm
    (fun x ↦ (O * padBlock X (ρ.kroneckerPower (Fin s))) x x)

theorem trace_marginalKernel {r s : ℕ} (O : Matrix (Fin (r + s) → d) (Fin (r + s) → d) ℂ)
    (ρ : Matrix d d ℂ) :
    (marginalKernel r s O ρ).trace =
      (O * padBlock (1 : Matrix (Fin r → d) (Fin r → d) ℂ) (ρ.kroneckerPower (Fin s))).trace := by
  simpa using trace_marginalKernel_mul r s O ρ 1

/-- If `O` is permutation-invariant on `Fin (r + s)`, then its `r`-th order marginal kernel
`marginalKernel r s O ρ` is permutation-invariant on `Fin r`. -/
theorem IsPermInvariant.marginalKernel {r s : ℕ}
    {O : Matrix (Fin (r + s) → d) (Fin (r + s) → d) ℂ} (hO : IsPermInvariant O)
    (ρ : Matrix d d ℂ) : IsPermInvariant (marginalKernel r s O ρ) := by
  intro π
  let π' : Equiv.Perm (Fin (r + s)) :=
    { toFun := Fin.addCases (fun a ↦ Fin.castAdd s (π a)) (fun b ↦ Fin.natAdd r b)
      invFun := Fin.addCases (fun a ↦ Fin.castAdd s (π⁻¹ a)) (fun b ↦ Fin.natAdd r b)
      left_inv := fun i ↦ by
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;>
          simp [Fin.addCases_left, Fin.addCases_right]
      right_inv := fun i ↦ by
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;>
          simp [Fin.addCases_left, Fin.addCases_right] }
  have hleft_fwd (a : Fin r) : π' (Fin.castAdd s a) = Fin.castAdd s (π a) := by
    simp [π', Fin.addCases_left]
  have hright_fwd (b : Fin s) : π' (Fin.natAdd r b) = Fin.natAdd r b := by
    simp [π', Fin.addCases_right]
  have hleft (a : Fin r) : π'.symm (Fin.castAdd s a) = Fin.castAdd s (π.symm a) := by
    rw [Equiv.symm_apply_eq, hleft_fwd, Equiv.apply_symm_apply]
  have hright (b : Fin s) : π'.symm (Fin.natAdd r b) = Fin.natAdd r b := by
    rw [Equiv.symm_apply_eq, hright_fwd]
  ext u₁ u₂
  have hcomp_left (u : Fin r → d) (w : Fin s → d) :
      Fin.append u w ∘ ⇑π'.symm = Fin.append (u ∘ ⇑π.symm) w := by
    ext i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simp only [Function.comp_apply, hleft, Fin.append_left]
    · simp only [Function.comp_apply, hright, Fin.append_right]
  have hOentry (u₁ u₂ : Fin r → d) (v w : Fin s → d) :
      O (Fin.append (u₁ ∘ ⇑π.symm) v) (Fin.append (u₂ ∘ ⇑π.symm) w) =
        O (Fin.append u₁ v) (Fin.append u₂ w) := by
    have hswap (x y : Fin (r + s) → d) :
        ((permMatrix (d := d) π')ᴴ * O * permMatrix (d := d) π') x y =
          O (x ∘ ⇑π'.symm) (y ∘ ⇑π'.symm) := by
      simp only [Matrix.mul_apply, permMatrix_conjTranspose, permMatrix_apply, Equiv.Perm.inv_def]
      rw [Finset.sum_eq_single (y ∘ ⇑π'.symm)]
      · have hy : (y ∘ ⇑π'.symm) ∘ ⇑π' = y := by ext i; simp
        simp only [hy, ↓reduceIte, mul_one]
        rw [Finset.sum_eq_single (x ∘ ⇑π'.symm)]
        · simp
        · intro z _ hz; simp [Ne.symm hz]
        · simp
      · intro z _ hz
        have hne : z ∘ ⇑π' ≠ y := fun h ↦ hz (by ext i; simpa using congrFun h (π'.symm i))
        simp [hne]
      · simp
    have hfin := congrFun (congrFun (hO π') (Fin.append u₁ v)) (Fin.append u₂ w)
    rw [hswap (Fin.append u₁ v) (Fin.append u₂ w), hcomp_left, hcomp_left] at hfin
    exact hfin
  simp only [Matrix.mul_apply, permMatrix_conjTranspose, permMatrix_apply, Equiv.Perm.inv_def]
  rw [Finset.sum_eq_single (u₂ ∘ ⇑π.symm)]
  · have hu₂ : (u₂ ∘ ⇑π.symm) ∘ ⇑π = u₂ := by ext i; simp
    simp only [hu₂, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (u₁ ∘ ⇑π.symm)]
    · simp only [↓reduceIte, one_mul, marginalKernel_apply]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      rw [hOentry]
    · intro x _ hx; simp [Ne.symm hx]
    · simp
  · intro y _ hy
    have hne : y ∘ ⇑π ≠ u₂ := fun h ↦ hy (by ext i; simpa using congrFun h (π.symm i))
    simp [hne]
  · simp

/-- First-order marginal kernel:
`O_{m+1, 1} = Tr_{2..m+1}[O (I ⊗ ρ^{⊗ m})]`. -/
def firstMarginalKernel {m : ℕ} (O : Matrix (Fin (m + 1) → d) (Fin (m + 1) → d) ℂ)
    (ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  Matrix.marginal 0 (O * Matrix.piKronecker (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) 1
    fun _ ↦ ρ))

theorem firstMarginalKernel_def {m : ℕ} (O : Matrix (Fin (m + 1) → d) (Fin (m + 1) → d) ℂ)
    (ρ : Matrix d d ℂ) :
    firstMarginalKernel O ρ =
      Matrix.marginal 0 (O * Matrix.piKronecker
        (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) 1 fun _ ↦ ρ)) :=
  rfl

@[simp]
theorem firstMarginalKernel_zero {m : ℕ} (ρ : Matrix d d ℂ) :
    firstMarginalKernel (0 : Matrix (Fin (m + 1) → d) (Fin (m + 1) → d) ℂ) ρ = 0 := by
  simp [firstMarginalKernel_def]

@[simp]
theorem firstMarginalKernel_add {m : ℕ}
    (O₁ O₂ : Matrix (Fin (m + 1) → d) (Fin (m + 1) → d) ℂ) (ρ : Matrix d d ℂ) :
    firstMarginalKernel (O₁ + O₂) ρ = firstMarginalKernel O₁ ρ + firstMarginalKernel O₂ ρ := by
  simp [firstMarginalKernel_def, Matrix.add_mul]

@[simp]
theorem firstMarginalKernel_sub {m : ℕ}
    (O₁ O₂ : Matrix (Fin (m + 1) → d) (Fin (m + 1) → d) ℂ) (ρ : Matrix d d ℂ) :
    firstMarginalKernel (O₁ - O₂) ρ = firstMarginalKernel O₁ ρ - firstMarginalKernel O₂ ρ := by
  simp [firstMarginalKernel_def, Matrix.sub_mul]

@[simp]
theorem firstMarginalKernel_smul {m : ℕ} (c : ℂ)
    (O : Matrix (Fin (m + 1) → d) (Fin (m + 1) → d) ℂ) (ρ : Matrix d d ℂ) :
    firstMarginalKernel (c • O) ρ = c • firstMarginalKernel O ρ := by
  simp [firstMarginalKernel_def]

@[simp]
theorem firstMarginalKernel_one {m : ℕ} {ρ : Matrix d d ℂ} (hρ : ρ.trace = 1) :
    firstMarginalKernel (1 : Matrix (Fin (m + 1) → d) (Fin (m + 1) → d) ℂ) ρ = 1 := by
  rw [firstMarginalKernel_def, Matrix.one_mul]
  exact Matrix.marginal_piKronecker_of_trace_one _ fun j hj ↦ by
    cases j using Fin.cases with
    | zero => exact absurd rfl hj
    | succ => exact hρ

theorem IsHermitian.firstMarginalKernel {m : ℕ}
    {O : Matrix (Fin (m + 1) → d) (Fin (m + 1) → d) ℂ} {ρ : Matrix d d ℂ}
    (hO : O.IsHermitian) (hρ : ρ.IsHermitian) :
    (firstMarginalKernel O ρ).IsHermitian := by
  let Γ := Matrix.piKronecker (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) (1 : Matrix d d ℂ)
    fun _ : Fin m ↦ ρ)
  have hΓ : Γ.IsHermitian := Matrix.IsHermitian.piKronecker fun i ↦ by
    cases i using Fin.cases with
    | zero => exact Matrix.isHermitian_one
    | succ => exact hρ
  have hdual (X : Matrix d d ℂ) :
      ((arxiv_2609_08745.firstMarginalKernel O ρ)ᴴ * X).trace =
        (arxiv_2609_08745.firstMarginalKernel O ρ * X).trace := by
    have h1 : ((arxiv_2609_08745.firstMarginalKernel O ρ)ᴴ * X).trace =
        star ((Xᴴ * arxiv_2609_08745.firstMarginalKernel O ρ).trace) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    have h2 : (Xᴴ * arxiv_2609_08745.firstMarginalKernel O ρ).trace =
        (Matrix.subsystemLift (0 : Fin (m + 1)) Xᴴ * (O * Γ)).trace := by
      simpa [firstMarginalKernel_def] using Matrix.trace_mul_marginal 0 Xᴴ (O * Γ)
    have h3 : star ((Matrix.subsystemLift (0 : Fin (m + 1)) Xᴴ * (O * Γ)).trace) =
        (Γ * O * Matrix.subsystemLift (0 : Fin (m + 1)) X).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        ← Matrix.subsystemLift_conjTranspose, Matrix.conjTranspose_conjTranspose, hO.eq, hΓ.eq,
        Matrix.mul_assoc]
    have h4 : (Γ * O * Matrix.subsystemLift (0 : Fin (m + 1)) X).trace =
        (O * Matrix.subsystemLift (0 : Fin (m + 1)) X * Γ).trace := by
      rw [Matrix.mul_assoc Γ, Matrix.trace_mul_comm Γ]
    have h5 : (O * Matrix.subsystemLift (0 : Fin (m + 1)) X * Γ).trace =
        (O * Γ * Matrix.subsystemLift (0 : Fin (m + 1)) X).trace := by
      have hcomm : Commute (Matrix.subsystemLift (0 : Fin (m + 1)) X) Γ := by
        rw [subsystemLift_zero_eq_piKronecker]
        dsimp [Γ]
        rw [Commute, SemiconjBy, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
        congr 1
        funext i
        cases i using Fin.cases <;> simp
      rw [Matrix.mul_assoc O, hcomm.eq, ← Matrix.mul_assoc]
    have h6 : (O * Γ * Matrix.subsystemLift (0 : Fin (m + 1)) X).trace =
        (arxiv_2609_08745.firstMarginalKernel O ρ * X).trace := by
      simpa [firstMarginalKernel_def] using (Matrix.trace_marginal_mul 0 (O * Γ) X).symm
    rw [h1, h2, h3, h4, h5, h6]
  rw [Matrix.IsHermitian]
  exact Matrix.ext_iff_trace_mul_right.mpr hdual

theorem trace_firstMarginalKernel_mul {m : ℕ}
    (O : Matrix (Fin (m + 1) → d) (Fin (m + 1) → d) ℂ) (ρ X : Matrix d d ℂ) :
    (firstMarginalKernel O ρ * X).trace =
      (O * Matrix.piKronecker (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) X fun _ ↦ ρ)).trace := by
  rw [firstMarginalKernel_def, Matrix.trace_marginal_mul, Matrix.mul_assoc,
    subsystemLift_zero_eq_piKronecker, Matrix.piKronecker_mul]
  refine congrArg (fun M ↦ (O * Matrix.piKronecker M).trace) (funext fun i ↦ ?_)
  refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp

private lemma piKronecker_update_mul_subsystemLift {m : ℕ} (i : Fin (m + 1)) (ρ X : Matrix d d ℂ) :
    Matrix.piKronecker (Function.update (fun _ : Fin (m + 1) ↦ ρ) i 1) *
        Matrix.subsystemLift i X =
      Matrix.piKronecker (Function.update (fun _ : Fin (m + 1) ↦ ρ) i X) := by
  apply Matrix.submatrix_injective (Matrix.piSplitRight i (fun _ : Fin (m + 1) ↦ d)).symm.surjective
    (Matrix.piSplitRight i (fun _ : Fin (m + 1) ↦ d)).symm.surjective
  dsimp only
  rw [← Matrix.sitePerm_def i, ← Matrix.sitePerm_def i, Matrix.sitePerm_mul,
    Matrix.sitePerm_piKronecker, Matrix.sitePerm_subsystemLift_self, Matrix.sitePerm_piKronecker,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Function.update_self, Function.update_self,
    Matrix.one_mul]
  congr 2
  funext j
  simp [Function.update_of_ne j.2]

private lemma trace_permInvariant_mul_piKronecker_update {m : ℕ}
    {O : Matrix (Fin (m + 1) → d) (Fin (m + 1) → d) ℂ} (hO : IsPermInvariant O)
    (i : Fin (m + 1)) (ρ X : Matrix d d ℂ) :
    (O * Matrix.piKronecker (Function.update (fun _ : Fin (m + 1) ↦ ρ) i X)).trace =
      (firstMarginalKernel O ρ * X).trace := by
  let π : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i
  have hconj :
      permMatrix (d := d) π *
          Matrix.piKronecker (Function.update (fun _ : Fin (m + 1) ↦ ρ) i X) *
          (permMatrix (d := d) π)ᴴ =
        Matrix.piKronecker (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) X fun _ ↦ ρ) := by
    rw [permMatrix_conj_piKronecker]
    congr 1
    funext j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · have h0 : π⁻¹ 0 = i := by simp [π]
      rw [h0, Function.update_self, Fin.cases_zero]
    · have hk : π⁻¹ k.succ ≠ i := by
        intro h
        have hs : k.succ = π i := (Equiv.Perm.eq_inv_iff_eq.mp h.symm).symm
        have hpi : π i = 0 := by simp [π]
        exact Fin.succ_ne_zero k (hs.trans hpi)
      rw [Function.update_of_ne hk, Fin.cases_succ]
  calc
    (O * Matrix.piKronecker (Function.update (fun _ : Fin (m + 1) ↦ ρ) i X)).trace
      = ((permMatrix (d := d) π)ᴴ * O * permMatrix (d := d) π *
          Matrix.piKronecker (Function.update (fun _ : Fin (m + 1) ↦ ρ) i X)).trace := by
          rw [hO π]
    _ = (O * (permMatrix (d := d) π *
          Matrix.piKronecker (Function.update (fun _ : Fin (m + 1) ↦ ρ) i X) *
          (permMatrix (d := d) π)ᴴ)).trace := by
          rw [Matrix.mul_assoc ((permMatrix (d := d) π)ᴴ),
            Matrix.mul_assoc ((permMatrix (d := d) π)ᴴ), Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
    _ = (firstMarginalKernel O ρ * X).trace := by
          rw [hconj, ← trace_firstMarginalKernel_mul]

/-- For a permutation-invariant `O`, tracing out all copies except site `i` produces the same
reduced operator `firstMarginalKernel O ρ`. -/
theorem marginal_piKronecker_eq_firstMarginalKernel {m : ℕ}
    {O : Matrix (Fin (m + 1) → d) (Fin (m + 1) → d) ℂ} (hO : IsPermInvariant O)
    (i : Fin (m + 1)) (ρ : Matrix d d ℂ) :
    Matrix.marginal i (O * Matrix.piKronecker (Function.update (fun _ ↦ ρ) i 1)) =
      firstMarginalKernel O ρ := by
  refine Matrix.ext_iff_trace_mul_right.mpr fun X ↦ ?_
  rw [Matrix.trace_marginal_mul, Matrix.mul_assoc, piKronecker_update_mul_subsystemLift]
  exact trace_permInvariant_mul_piKronecker_update hO i ρ X

end MarginalKernels

section HermitianDuality

variable {α : Type*}

private lemma trace_mul_single [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) (i j : α) :
    (A * Matrix.single j i (1 : ℂ)).trace = A i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  · intro k _ hk
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [Ne.symm hk]
  · simp

private lemma isHermitian_single_add_symm [DecidableEq α] (i j : α) :
    (Matrix.single j i (1 : ℂ) + Matrix.single i j (1 : ℂ)).IsHermitian := by
  ext a b
  simp [Matrix.conjTranspose_apply, Matrix.single_apply, add_comm, and_comm]

private lemma isHermitian_I_smul_single_sub_symm [DecidableEq α] (i j : α) :
    (Complex.I • Matrix.single j i (1 : ℂ) -
      Complex.I • Matrix.single i j (1 : ℂ)).IsHermitian := by
  ext a b
  simp only [Matrix.sub_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.single_apply,
    smul_eq_mul, star_sub, star_mul, Complex.star_def, Complex.conj_I]
  by_cases ha : j = b <;> by_cases hb : i = a <;> by_cases hc : i = b <;>
    by_cases hd : j = a <;> simp_all

/-- **Hermitian trace duality**: if `Tr[A * X] = 0` for every Hermitian matrix `X`, then `A = 0`. -/
theorem eq_zero_of_forall_isHermitian_trace_mul_eq_zero [Fintype α] {A : Matrix α α ℂ}
    (hA : ∀ X : Matrix α α ℂ, X.IsHermitian → (A * X).trace = 0) : A = 0 := by
  classical
  ext i j
  have h1 := hA _ (isHermitian_single_add_symm i j)
  have h2 := hA _ (isHermitian_I_smul_single_sub_symm i j)
  rw [Matrix.mul_add, Matrix.trace_add, trace_mul_single, trace_mul_single] at h1
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, trace_mul_single, trace_mul_single, smul_eq_mul, smul_eq_mul] at h2
  have h2' : A i j - A j i = 0 := by
    have hmul : Complex.I * (A i j - A j i) = 0 := by linear_combination h2
    exact (mul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero
  simp only [Matrix.zero_apply]
  linear_combination (h1 + h2') / 2

/-- If `Tr[A * X] = Tr[B * X]` for every Hermitian matrix `X`, then `A = B`. -/
theorem eq_of_forall_isHermitian_trace_mul_eq [Fintype α] {A B : Matrix α α ℂ}
    (hAB : ∀ X : Matrix α α ℂ, X.IsHermitian → (A * X).trace = (B * X).trace) : A = B := by
  classical
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_isHermitian_trace_mul_eq_zero fun X hX ↦ ?_
  rw [Matrix.sub_mul, Matrix.trace_sub, hAB X hX, sub_self]

end HermitianDuality

section MonomialGradient

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Analytical matrix gradient of the homogeneous monomial `f_B(ρ) = Tr[B ρ^{m+1}]`
(`\label{grho}`, line 583):
`∇ f_B(ρ) = ∑_{k=0}^{m} ρ^{m - k} B ρ^k`. -/
def monomialGrad (m : ℕ) (B ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ k : Fin (m + 1), ρ ^ (m - k.1) * B * ρ ^ k.1

theorem monomialGrad_def (m : ℕ) (B ρ : Matrix d d ℂ) :
    monomialGrad m B ρ = ∑ k : Fin (m + 1), ρ ^ (m - k.1) * B * ρ ^ k.1 :=
  rfl

theorem IsHermitian.monomialGrad (m : ℕ) {B ρ : Matrix d d ℂ}
    (hB : B.IsHermitian) (hρ : ρ.IsHermitian) :
    (monomialGrad m B ρ).IsHermitian := by
  rw [Matrix.IsHermitian, monomialGrad_def, Matrix.conjTranspose_sum]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
    (Fintype.sum_equiv Fin.revPerm
      (fun k : Fin (m + 1) ↦ ρ ^ k.1 * B * ρ ^ (m - k.1))
      (fun k : Fin (m + 1) ↦ ρ ^ (m - k.1) * B * ρ ^ k.1) fun k ↦ ?_)
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_pow, hB.eq, hρ.eq, Matrix.mul_assoc]
  · simp only [Fin.revPerm_apply, Fin.val_rev]
    have hk1 : m + 1 - (k.1 + 1) = m - k.1 := by omega
    have hk2 : m - (m - k.1) = k.1 := by omega
    rw [hk1, hk2]

omit [Fintype d] [DecidableEq d] in
private lemma hasDerivAt_matrix_add_smul_entry (ρ X : Matrix d d ℂ) (i j : d) :
    HasDerivAt (fun t : ℝ ↦ (ρ + (t : ℂ) • X) i j) (X i j) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * X i j) (1 * X i j) 0 := h1.mul_const (X i j)
  simpa using h2.const_add (ρ i j)

omit [DecidableEq d] in
private lemma hasDerivAt_matrix_mul_entry {f g : ℝ → Matrix d d ℂ} {f' g' : Matrix d d ℂ}
    (hf : ∀ i j, HasDerivAt (fun t ↦ f t i j) (f' i j) 0)
    (hg : ∀ i j, HasDerivAt (fun t ↦ g t i j) (g' i j) 0) (i j : d) :
    HasDerivAt (fun t ↦ (f t * g t) i j) ((f' * g 0 + f 0 * g') i j) 0 := by
  simp only [Matrix.mul_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  convert HasDerivAt.fun_sum fun k _ ↦ (hf i k).fun_mul (hg k j)

omit [DecidableEq d] in
private lemma hasDerivAt_const_matrix_mul_entry {g : ℝ → Matrix d d ℂ} {g' : Matrix d d ℂ}
    (B : Matrix d d ℂ) (hg : ∀ i j, HasDerivAt (fun t ↦ g t i j) (g' i j) 0) (i j : d) :
    HasDerivAt (fun t ↦ (B * g t) i j) ((B * g') i j) 0 := by
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ ↦ (hg k j).const_mul (B i k)

private lemma hasDerivAt_matrix_pow_add_smul_entry (n : ℕ) (ρ X : Matrix d d ℂ) (i j : d) :
    HasDerivAt (fun t : ℝ ↦ ((ρ + (t : ℂ) • X) ^ n) i j)
      ((∑ k : Fin n, ρ ^ (n - 1 - k.1) * X * ρ ^ k.1) i j) 0 := by
  induction n generalizing i j with
  | zero =>
    simpa using hasDerivAt_const (0 : ℝ) ((1 : Matrix d d ℂ) i j)
  | succ n ih =>
    have hmul := hasDerivAt_matrix_mul_entry (f := fun t : ℝ ↦ (ρ + (t : ℂ) • X) ^ n)
      (g := fun t : ℝ ↦ ρ + (t : ℂ) • X) ih (hasDerivAt_matrix_add_smul_entry ρ X) i j
    simp only [Complex.ofReal_zero, zero_smul, add_zero, ← pow_succ] at hmul
    convert hmul using 2
    rw [Fin.sum_univ_succ]
    have h0 : ρ ^ (n + 1 - 1 - (0 : Fin (n + 1)).1) * X * ρ ^ (0 : Fin (n + 1)).1 =
        ρ ^ n * X := by
      simp [pow_zero]
    have htail :
        (∑ k : Fin n, ρ ^ (n + 1 - 1 - k.succ.1) * X * ρ ^ k.succ.1) =
          (∑ k : Fin n, ρ ^ (n - 1 - k.1) * X * ρ ^ k.1) * ρ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.val_succ, pow_succ, Matrix.mul_assoc (ρ ^ (n - 1 - k.1) * X)]
      have hk' : n + 1 - 1 - (k.1 + 1) = n - 1 - k.1 := by omega
      rw [hk']
    rw [h0, htail, add_comm]

theorem hasDerivAt_trace_mul_pow_add_smul (m : ℕ) (B ρ X : Matrix d d ℂ) :
    HasDerivAt (fun t : ℝ ↦ (B * (ρ + (t : ℂ) • X) ^ (m + 1)).trace)
      ((monomialGrad m B ρ * X).trace) 0 := by
  have hmul : ∀ i j,
      HasDerivAt (fun t : ℝ ↦ (B * (ρ + (t : ℂ) • X) ^ (m + 1)) i j)
        ((B * ∑ k : Fin (m + 1), ρ ^ (m - k.1) * X * ρ ^ k.1) i j) 0 := fun i j ↦
    hasDerivAt_const_matrix_mul_entry B (hasDerivAt_matrix_pow_add_smul_entry (m + 1) ρ X) i j
  have htr :
      HasDerivAt (fun t : ℝ ↦ (B * (ρ + (t : ℂ) • X) ^ (m + 1)).trace)
        ((B * ∑ k : Fin (m + 1), ρ ^ (m - k.1) * X * ρ ^ k.1).trace) 0 := by
    simpa only [Matrix.trace, Matrix.diag_apply] using HasDerivAt.fun_sum fun i _ ↦ hmul i i
  convert htr using 1
  rw [monomialGrad_def, Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  refine Fintype.sum_equiv Fin.revPerm
    (fun k : Fin (m + 1) ↦ (ρ ^ (m - k.1) * B * ρ ^ k.1 * X).trace)
    (fun k : Fin (m + 1) ↦ (B * (ρ ^ (m - k.1) * X * ρ ^ k.1)).trace) fun k ↦ ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have hk1 : m + 1 - (k.1 + 1) = m - k.1 := by omega
  have hk2 : m - (m - k.1) = k.1 := by omega
  rw [hk1, hk2]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (ρ ^ (m - k.1))]
  simp only [Matrix.mul_assoc]

omit [Fintype d] [DecidableEq d] in
theorem hasDerivAt_piKronecker_add_smul (m : ℕ) (ρ X : Matrix d d ℂ) (u v : Fin m → d) :
    HasDerivAt (fun t : ℝ ↦ ((ρ + (t : ℂ) • X).kroneckerPower (Fin m)) u v)
      ((∑ i : Fin m, Matrix.piKronecker (Function.update (fun _ ↦ ρ) i X)) u v) 0 := by
  have hprod :
      HasDerivAt (fun t : ℝ ↦ ∏ i : Fin m, (ρ + (t : ℂ) • X) (u i) (v i))
        (∑ i ∈ Finset.univ,
          (∏ j ∈ Finset.univ.erase i, (ρ + (0 : ℂ) • X) (u j) (v j)) • X (u i) (v i)) 0 :=
    HasDerivAt.fun_finsetProd (fun i _ ↦ hasDerivAt_matrix_add_smul_entry ρ X (u i) (v i))
  have hlhs :
      (fun t : ℝ ↦ ((ρ + (t : ℂ) • X).kroneckerPower (Fin m)) u v) =
        fun t : ℝ ↦ ∏ i : Fin m, (ρ + (t : ℂ) • X) (u i) (v i) := by
    funext t
    rw [kroneckerPower_eq_piKronecker, Matrix.piKronecker_apply]
  rw [hlhs]
  convert hprod using 1
  simp only [Matrix.sum_apply, Matrix.piKronecker_apply, zero_smul, add_zero, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem hasDerivAt_trace_mul_kroneckerPower_add_smul {m : ℕ}
    {O : Matrix (Fin (m + 1) → d) (Fin (m + 1) → d) ℂ} (hO : IsPermInvariant O)
    (ρ X : Matrix d d ℂ) :
    HasDerivAt (fun t : ℝ ↦ (O * (ρ + (t : ℂ) • X).kroneckerPower (Fin (m + 1))).trace)
      (((m + 1 : ℂ) • firstMarginalKernel O ρ * X).trace) 0 := by
  have hmul : ∀ u v,
      HasDerivAt (fun t : ℝ ↦ (O * (ρ + (t : ℂ) • X).kroneckerPower (Fin (m + 1))) u v)
        ((O * ∑ i : Fin (m + 1), Matrix.piKronecker (Function.update (fun _ ↦ ρ) i X)) u v)
        0 := fun u v ↦
    hasDerivAt_const_matrix_mul_entry O (hasDerivAt_piKronecker_add_smul (m + 1) ρ X) u v
  have htr :
      HasDerivAt (fun t : ℝ ↦ (O * (ρ + (t : ℂ) • X).kroneckerPower (Fin (m + 1))).trace)
        ((O * ∑ i : Fin (m + 1),
          Matrix.piKronecker (Function.update (fun _ ↦ ρ) i X)).trace) 0 := by
    simpa only [Matrix.trace, Matrix.diag_apply] using HasDerivAt.fun_sum fun u _ ↦ hmul u u
  convert htr using 1
  rw [Matrix.mul_sum, Matrix.trace_sum]
  simp_rw [trace_permInvariant_mul_piKronecker_update hO _ ρ X]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- Exact trace evaluation of `monoHermKernel m B` against any tensor power `σ^{⊗ (m+1)}`,
holding for arbitrary matrices `B, σ : Matrix d d ℂ`. -/
theorem trace_monoHermKernel_mul_kroneckerPower {m : ℕ} (B σ : Matrix d d ℂ) :
    (monoHermKernel m B * σ.kroneckerPower (Fin (m + 1))).trace = (B * σ ^ (m + 1)).trace := by
  have hpi (A : Matrix d d ℂ) :
      Matrix.subsystemLift (0 : Fin (m + 1)) B *
          Matrix.piKronecker (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) A fun _ : Fin m ↦ σ) =
        Matrix.piKronecker
          (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) (B * A) fun _ : Fin m ↦ σ) := by
    rw [subsystemLift_zero_eq_piKronecker, Matrix.piKronecker_mul]
    exact congrArg Matrix.piKronecker (funext fun i ↦ Fin.cases rfl (fun _ ↦ by simp) i)
  have hkr : σ.kroneckerPower (Fin (m + 1)) =
      Matrix.piKronecker (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) σ fun _ ↦ σ) := by
    ext x y
    simp only [Matrix.kroneckerPower_apply, Matrix.piKronecker_apply]
    exact Finset.prod_congr rfl fun i _ ↦ Fin.cases rfl (fun _ ↦ rfl) i
  have htr1 :
      (permMatrix (d := d) (backwardCycle (m + 1)) * Matrix.subsystemLift 0 B *
          σ.kroneckerPower (Fin (m + 1))).trace =
        (B * σ ^ (m + 1)).trace := by
    rw [Matrix.mul_assoc, hkr, hpi, trace_permMatrix_backwardCycle_piKronecker, finMatProd_succ,
      show Fin.tail (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) (B * σ) fun _ : Fin m ↦ σ) =
        fun _ : Fin m ↦ σ by ext; rfl,
      finMatProd_const, Fin.cases_zero, Matrix.mul_assoc, ← pow_succ']
  have hfinRev :
      (finMatProd (fun j : Fin (m + 1) ↦
        (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) (B * σ) fun _ : Fin m ↦ σ) j.rev)).trace =
      (B * σ ^ (m + 1)).trace := by
    have hsplit :
        finMatProd (fun j : Fin (m + 1) ↦
          (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) (B * σ) fun _ : Fin m ↦ σ) j.rev) =
        finMatProd (Fin.append (fun _ : Fin m ↦ σ) (fun _ : Fin 1 ↦ B * σ)) := by
      congr 1
      funext j
      by_cases hj : j.1 = m
      · have hj' : j = Fin.last m := Fin.ext hj
        subst hj'
        simp [Fin.rev_last, Fin.append, Fin.addCases]
      · have hrev : j.rev ≠ 0 := by
          intro h
          have : j = Fin.last m := by
            simpa using congrArg Fin.rev h
          exact hj (congrArg Fin.val this)
        obtain ⟨k, hk⟩ := Fin.eq_succ_of_ne_zero hrev
        have hlt : j.1 < m := by omega
        have hj' : j = Fin.castAdd 1 ⟨j.1, hlt⟩ := Fin.ext rfl
        rw [hk, Fin.cases_succ, hj', Fin.append_left]
    rw [hsplit, finMatProd_append, finMatProd_const, finMatProd_succ, finMatProd_zero,
      Matrix.mul_one, Matrix.trace_mul_comm, Matrix.mul_assoc B σ, ← pow_succ']
  have htr2 :
      (Matrix.subsystemLift (0 : Fin (m + 1)) B *
          (permMatrix (d := d) (backwardCycle (m + 1)))ᴴ *
          σ.kroneckerPower (Fin (m + 1))).trace =
        (B * σ ^ (m + 1)).trace := by
    calc
      (Matrix.subsystemLift (0 : Fin (m + 1)) B *
          (permMatrix (d := d) (backwardCycle (m + 1)))ᴴ *
          σ.kroneckerPower (Fin (m + 1))).trace
        = (Matrix.subsystemLift (0 : Fin (m + 1)) B *
            (permMatrix (d := d) (backwardCycle (m + 1))⁻¹ *
              σ.kroneckerPower (Fin (m + 1)))).trace := by
            rw [Matrix.mul_assoc, permMatrix_conjTranspose]
      _ = (Matrix.subsystemLift (0 : Fin (m + 1)) B *
            (σ.kroneckerPower (Fin (m + 1)) *
              permMatrix (d := d) (backwardCycle (m + 1))⁻¹)).trace := by
            rw [permMatrix_mul_kroneckerPower]
      _ = (permMatrix (d := d) (backwardCycle (m + 1))⁻¹ *
            (Matrix.subsystemLift (0 : Fin (m + 1)) B *
              σ.kroneckerPower (Fin (m + 1)))).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = ((permMatrix (d := d) (backwardCycle (m + 1)))ᴴ *
            (Matrix.subsystemLift (0 : Fin (m + 1)) B *
              σ.kroneckerPower (Fin (m + 1)))).trace := by
            rw [permMatrix_conjTranspose]
      _ = (B * σ ^ (m + 1)).trace := by
            rw [hkr, hpi, trace_permMatrix_backwardCycle_inv_piKronecker, hfinRev]
  rw [monoHermKernel, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
    htr1, htr2, ← two_mul, smul_eq_mul]
  ring

/-- Trace preservation of `symmetrizeKernel` on any matrix `O` and `ρ^{⊗ m}`. -/
theorem trace_symmetrizeKernel_mul_kroneckerPower {m : ℕ}
    (O : Matrix (Fin m → d) (Fin m → d) ℂ) (ρ : Matrix d d ℂ) :
    (symmetrizeKernel O * ρ.kroneckerPower (Fin m)).trace =
      (O * ρ.kroneckerPower (Fin m)).trace := by
  rw [symmetrizeKernel_def, Matrix.smul_mul, Finset.sum_mul, Matrix.trace_smul,
    Matrix.trace_sum]
  have hterm (π : Equiv.Perm (Fin m)) :
      ((permMatrix (d := d) π)ᴴ * O * permMatrix (d := d) π *
          ρ.kroneckerPower (Fin m)).trace =
        (O * ρ.kroneckerPower (Fin m)).trace := by
    rw [Matrix.mul_assoc ((permMatrix (d := d) π)ᴴ), Matrix.mul_assoc ((permMatrix (d := d) π)ᴴ),
      Matrix.trace_mul_comm, Matrix.mul_assoc O (permMatrix (d := d) π),
      permMatrix_mul_kroneckerPower, ← Matrix.mul_assoc O, Matrix.mul_assoc (O * _),
      permMatrix_mul_conjTranspose_self, Matrix.mul_one]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)),
    one_mul]

/-- **Lemma 1 (`\label{lem:grad_marg}`, abstract form)**: for any permutation-invariant
`(m+1)`-copy kernel `O` whose expectation `Tr[O σ^{⊗(m+1)}]` equals `Tr[B σ^{m+1}]` on
Hermitian `σ` (or all `σ`), its scaled first-order marginal kernel at Hermitian `ρ` equals
the matrix gradient `monomialGrad m B ρ`. -/
theorem firstMarginalKernel_eq_monomialGrad_of_trace_eq {m : ℕ}
    {O : Matrix (Fin (m + 1) → d) (Fin (m + 1) → d) ℂ} (hO : IsPermInvariant O)
    {B ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian)
    (hunb : ∀ σ : Matrix d d ℂ, σ.IsHermitian →
      (O * σ.kroneckerPower (Fin (m + 1))).trace = (B * σ ^ (m + 1)).trace) :
    ((m + 1 : ℂ) • firstMarginalKernel O ρ) = monomialGrad m B ρ := by
  refine eq_of_forall_isHermitian_trace_mul_eq fun X hX ↦ ?_
  have hEq :
      (fun t : ℝ ↦ (O * (ρ + (t : ℂ) • X).kroneckerPower (Fin (m + 1))).trace) =
        fun t : ℝ ↦ (B * (ρ + (t : ℂ) • X) ^ (m + 1)).trace := by
    funext t
    have ht : (ρ + (t : ℂ) • X).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hρ.eq, hX.eq,
        Complex.star_def, Complex.conj_ofReal]
    exact hunb _ ht
  have hd1 := hasDerivAt_trace_mul_kroneckerPower_add_smul hO ρ X
  have hd2 := hasDerivAt_trace_mul_pow_add_smul m B ρ X
  rw [hEq] at hd1
  exact hd1.unique hd2

/-- **Lemma 1 (`\label{lem:grad_marg}`, constructive form)**: for the symmetrized local monomial
kernel `symmetrizeKernel (monoHermKernel m B)` and any matrices `B, ρ : Matrix d d ℂ`,
`(m + 1) O^{\mathrm{sym}}_{B,1} = ∇ f_B(ρ)`. -/
theorem firstMarginalKernel_symmetrize_monoHermKernel (m : ℕ) (B ρ : Matrix d d ℂ) :
    ((m + 1 : ℂ) • firstMarginalKernel (symmetrizeKernel (monoHermKernel m B)) ρ) =
      monomialGrad m B ρ := by
  refine eq_of_forall_isHermitian_trace_mul_eq fun X _ ↦ ?_
  have hEq :
      (fun t : ℝ ↦ (symmetrizeKernel (monoHermKernel m B) *
          (ρ + (t : ℂ) • X).kroneckerPower (Fin (m + 1))).trace) =
        fun t : ℝ ↦ (B * (ρ + (t : ℂ) • X) ^ (m + 1)).trace := by
    funext t
    rw [trace_symmetrizeKernel_mul_kroneckerPower, trace_monoHermKernel_mul_kroneckerPower]
  have hd1 := hasDerivAt_trace_mul_kroneckerPower_add_smul
    (isPermInvariant_symmetrizeKernel (monoHermKernel m B)) ρ X
  have hd2 := hasDerivAt_trace_mul_pow_add_smul m B ρ X
  rw [hEq] at hd1
  exact hd1.unique hd2

end MonomialGradient

section ClassicalConditionalExpectation

variable {d : Type*} [Fintype d] [DecidableEq d]

omit [Fintype d] in
theorem kroneckerPower_diagonal_eq (m : ℕ) (p : d → ℂ) :
    (Matrix.diagonal p).kroneckerPower (Fin m) =
      Matrix.diagonal (fun v : Fin m → d ↦ ∏ j : Fin m, p (v j)) := by
  ext v₁ v₂
  rw [kroneckerPower_eq_piKronecker, Matrix.piKronecker_apply, Matrix.diagonal_apply]
  split_ifs with hv
  · subst hv
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

omit [DecidableEq d] in
/-- Classical conditional expectation `g_r(u) = ∑_{v} g(u, v) ∏_{j} p(v_j)` over the traced-out
subsystems. -/
def classicalCondExp (r s : ℕ) (p : d → ℂ) (g : (Fin (r + s) → d) → ℂ) : (Fin r → d) → ℂ :=
  fun u ↦ ∑ v : Fin s → d, g (Fin.append u v) * ∏ j : Fin s, p (v j)

omit [DecidableEq d] in
theorem classicalCondExp_def (r s : ℕ) (p : d → ℂ) (g : (Fin (r + s) → d) → ℂ) (u : Fin r → d) :
    classicalCondExp r s p g u = ∑ v : Fin s → d, g (Fin.append u v) * ∏ j : Fin s, p (v j) :=
  rfl

/-- Product unitary operator `U^{⊗ m}` on `Fin m → d` induced by a single-copy unitary `U`. -/
def prodUnitary (m : ℕ) (U : Matrix.unitaryGroup d ℂ) : Matrix (Fin m → d) (Fin m → d) ℂ :=
  Matrix.piKronecker (fun _ : Fin m ↦ (U : Matrix d d ℂ))

theorem prodUnitary_def (m : ℕ) (U : Matrix.unitaryGroup d ℂ) :
    prodUnitary m U = Matrix.piKronecker (fun _ : Fin m ↦ (U : Matrix d d ℂ)) :=
  rfl

@[simp]
theorem prodUnitary_conjTranspose_mul_self (m : ℕ) (U : Matrix.unitaryGroup d ℂ) :
    (prodUnitary m U)ᴴ * prodUnitary m U = 1 := by
  rw [prodUnitary_def, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
  have hid : (fun _ : Fin m ↦ (U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ)) = fun _ ↦ 1 := by
    funext _
    exact Unitary.coe_star_mul_self U
  rw [hid, Matrix.piKronecker_one]

@[simp]
theorem prodUnitary_mul_conjTranspose_self (m : ℕ) (U : Matrix.unitaryGroup d ℂ) :
    prodUnitary m U * (prodUnitary m U)ᴴ = 1 := by
  rw [prodUnitary_def, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
  have hid : (fun _ : Fin m ↦ (U : Matrix d d ℂ) * (U : Matrix d d ℂ)ᴴ) = fun _ ↦ 1 := by
    funext _
    exact Unitary.coe_mul_star_self U
  rw [hid, Matrix.piKronecker_one]

/-- If an operator `O` diagonalizes in the product eigenbasis `prodUnitary m U` with eigenvalues
`g` and is permutation-invariant, then `g` is a symmetric function (`\label{app:A}`,
line 2036). -/
theorem permInvariant_diagonal_eigenvalues {m : ℕ} (U : Matrix.unitaryGroup d ℂ)
    (g : (Fin m → d) → ℂ)
    (hO : IsPermInvariant (prodUnitary m U * Matrix.diagonal g * (prodUnitary m U)ᴴ))
    (π : Equiv.Perm (Fin m)) (x : Fin m → d) :
    g (x ∘ ⇑π) = g x := by
  have hcomm :
      permMatrix (d := d) π * prodUnitary m U = prodUnitary m U * permMatrix (d := d) π := by
    have h := permMatrix_conj_piKronecker (d := d) π (fun _ : Fin m ↦ (U : Matrix d d ℂ))
    calc
      permMatrix (d := d) π * prodUnitary m U
        = permMatrix (d := d) π * prodUnitary m U *
            ((permMatrix (d := d) π)ᴴ * permMatrix (d := d) π) := by
            rw [permMatrix_conjTranspose_mul_self, Matrix.mul_one]
      _ = (permMatrix (d := d) π * prodUnitary m U * (permMatrix (d := d) π)ᴴ) *
            permMatrix (d := d) π := by
            simp only [Matrix.mul_assoc]
      _ = prodUnitary m U * permMatrix (d := d) π := by rw [prodUnitary_def, h]
  have hcomm_inv :
      permMatrix (d := d) π⁻¹ * prodUnitary m U = prodUnitary m U * permMatrix (d := d) π⁻¹ := by
    have h := permMatrix_conj_piKronecker (d := d) π⁻¹ (fun _ : Fin m ↦ (U : Matrix d d ℂ))
    calc
      permMatrix (d := d) π⁻¹ * prodUnitary m U
        = permMatrix (d := d) π⁻¹ * prodUnitary m U *
            ((permMatrix (d := d) π⁻¹)ᴴ * permMatrix (d := d) π⁻¹) := by
            rw [permMatrix_conjTranspose_mul_self, Matrix.mul_one]
      _ = (permMatrix (d := d) π⁻¹ * prodUnitary m U * (permMatrix (d := d) π⁻¹)ᴴ) *
            permMatrix (d := d) π⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = prodUnitary m U * permMatrix (d := d) π⁻¹ := by rw [prodUnitary_def, h]
  have hD : (permMatrix (d := d) π⁻¹)ᴴ * Matrix.diagonal g * permMatrix (d := d) π⁻¹ =
      Matrix.diagonal g := by
    have h0 := hO π⁻¹
    have hconj :
        (prodUnitary m U)ᴴ *
            ((permMatrix (d := d) π⁻¹)ᴴ *
              (prodUnitary m U * Matrix.diagonal g * (prodUnitary m U)ᴴ) *
              permMatrix (d := d) π⁻¹) *
            prodUnitary m U =
          (prodUnitary m U)ᴴ *
            (prodUnitary m U * Matrix.diagonal g * (prodUnitary m U)ᴴ) *
            prodUnitary m U := by
      rw [h0]
    have hcomm' : (permMatrix (d := d) π⁻¹)ᴴ * (prodUnitary m U)ᴴ =
        (prodUnitary m U)ᴴ * (permMatrix (d := d) π⁻¹)ᴴ := by
      have h' := congrArg Matrix.conjTranspose hcomm_inv
      simp only [Matrix.conjTranspose_mul] at h'
      exact h'.symm
    calc
      (permMatrix (d := d) π⁻¹)ᴴ * Matrix.diagonal g * permMatrix (d := d) π⁻¹
        = (permMatrix (d := d) π⁻¹)ᴴ * ((prodUnitary m U)ᴴ * prodUnitary m U) *
            Matrix.diagonal g * ((prodUnitary m U)ᴴ * prodUnitary m U) *
            permMatrix (d := d) π⁻¹ := by
            simp
      _ = (prodUnitary m U)ᴴ *
            ((permMatrix (d := d) π⁻¹)ᴴ *
              (prodUnitary m U * Matrix.diagonal g * (prodUnitary m U)ᴴ) *
              permMatrix (d := d) π⁻¹) *
            prodUnitary m U := by
            rw [← Matrix.mul_assoc ((permMatrix (d := d) π⁻¹)ᴴ), hcomm']
            simp only [Matrix.mul_assoc, hcomm_inv]
      _ = (prodUnitary m U)ᴴ *
            (prodUnitary m U * Matrix.diagonal g * (prodUnitary m U)ᴴ) *
            prodUnitary m U := hconj
      _ = Matrix.diagonal g := by
            simp only [Matrix.mul_assoc]
            rw [prodUnitary_conjTranspose_mul_self, Matrix.mul_one, ← Matrix.mul_assoc,
              prodUnitary_conjTranspose_mul_self, Matrix.one_mul]
  have hdiag := congrFun (congrFun hD x) x
  simp only [Matrix.mul_apply, permMatrix_conjTranspose, inv_inv, permMatrix_apply,
    Matrix.diagonal_apply] at hdiag
  rw [Finset.sum_eq_single (x ∘ ⇑π)] at hdiag
  · have hx : (x ∘ ⇑π) ∘ ⇑π⁻¹ = x := by ext i; simp
    simp only [hx, ↓reduceIte, mul_one] at hdiag
    rw [Finset.sum_eq_single (x ∘ ⇑π)] at hdiag
    · simpa using hdiag
    · intro y _ hy; simp [hy.symm]
    · simp
  · intro y _ hy
    rw [Finset.sum_eq_single (x ∘ ⇑π)]
    · simp [hy.symm]
    · intro z _ hz; simp [hz.symm]
    · simp
  · simp

/-- **Appendix A**:
if `ρ` and `O` diagonalize in a common product eigenbasis `U` with eigenvalues `p` and `g`, then
the `r`-th order marginal kernel `marginalKernel r s O ρ` diagonalizes in `prodUnitary r U` with
eigenvalues given by the classical conditional expectation `classicalCondExp r s p g`. -/
theorem marginalKernel_eq_classicalCondExp_of_product_eigenbasis {r s : ℕ}
    (U : Matrix.unitaryGroup d ℂ) (p : d → ℂ) (g : (Fin (r + s) → d) → ℂ)
    {ρ : Matrix d d ℂ} (hρ : ρ = (U : Matrix d d ℂ) * Matrix.diagonal p * (U : Matrix d d ℂ)ᴴ)
    {O : Matrix (Fin (r + s) → d) (Fin (r + s) → d) ℂ}
    (hO : O = prodUnitary (r + s) U * Matrix.diagonal g * (prodUnitary (r + s) U)ᴴ) :
    marginalKernel r s O ρ =
      prodUnitary r U * Matrix.diagonal (classicalCondExp r s p g) * (prodUnitary r U)ᴴ := by
  let Ur := prodUnitary r U
  let Us := prodUnitary s U
  let Urs := prodUnitary (r + s) U
  have hUrs : Urs = padBlock Ur Us := by
    dsimp only [Urs, Ur, Us]
    rw [prodUnitary_def, prodUnitary_def, prodUnitary_def, padBlock_piKronecker]
    congr 1
    funext i
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;>
      simp [Fin.append_left, Fin.append_right]
  have hρk : ρ.kroneckerPower (Fin s) =
      Us * Matrix.diagonal (fun v : Fin s → d ↦ ∏ j : Fin s, p (v j)) * Usᴴ := by
    have h1 : Matrix.piKronecker (fun _ : Fin s ↦ (U : Matrix d d ℂ) * Matrix.diagonal p) =
        Us * Matrix.piKronecker (fun _ : Fin s ↦ Matrix.diagonal p) := by
      simpa [Us, prodUnitary_def] using
        (Matrix.piKronecker_mul (fun _ : Fin s ↦ (U : Matrix d d ℂ))
          (fun _ : Fin s ↦ Matrix.diagonal p)).symm
    have h2 :
        Matrix.piKronecker (fun _ : Fin s ↦ (U : Matrix d d ℂ) * Matrix.diagonal p *
            (U : Matrix d d ℂ)ᴴ) =
          Matrix.piKronecker (fun _ : Fin s ↦ (U : Matrix d d ℂ) * Matrix.diagonal p) * Usᴴ := by
      dsimp only [Us]
      rw [prodUnitary_def, Matrix.piKronecker_conjTranspose, ← Matrix.piKronecker_mul]
    rw [kroneckerPower_eq_piKronecker, hρ, h2, h1, ← kroneckerPower_eq_piKronecker,
      kroneckerPower_diagonal_eq]
  have hpad1 : padBlock (1 : Matrix (Fin r → d) (Fin r → d) ℂ) (ρ.kroneckerPower (Fin s)) =
      Urs * Matrix.diagonal (fun x : Fin (r + s) → d ↦ ∏ j : Fin s, p (x (Fin.natAdd r j))) *
        Ursᴴ := by
    let Dp : Matrix (Fin s → d) (Fin s → d) ℂ :=
      Matrix.diagonal (fun v : Fin s → d ↦ ∏ j : Fin s, p (v j))
    have hdiag_pad :
        padBlock (1 : Matrix (Fin r → d) (Fin r → d) ℂ) Dp =
          Matrix.diagonal (fun x : Fin (r + s) → d ↦ ∏ j : Fin s, p (x (Fin.natAdd r j))) := by
      ext x y
      simp only [padBlock_apply, Matrix.one_apply, Dp, Matrix.diagonal_apply]
      by_cases hxy : x = y
      · subst hxy; simp [Function.comp_def]
      · have hne : x ∘ Fin.castAdd s ≠ y ∘ Fin.castAdd s ∨
            x ∘ Fin.natAdd r ≠ y ∘ Fin.natAdd r := by
          by_contra h
          push Not at h
          apply hxy
          ext i
          exact Fin.addCases (fun a ↦ congrFun h.1 a) (fun b ↦ congrFun h.2 b) i
        rcases hne with h1 | h2
        · simp [hxy, h1]
        · simp [hxy, h2]
    calc
      padBlock (1 : Matrix (Fin r → d) (Fin r → d) ℂ) (ρ.kroneckerPower (Fin s))
        = padBlock (Ur * 1 * Urᴴ) (Us * Dp * Usᴴ) := by
          rw [Matrix.mul_one, prodUnitary_mul_conjTranspose_self, hρk]
      _ = padBlock Ur Us * padBlock (1 : Matrix (Fin r → d) (Fin r → d) ℂ) Dp *
            padBlock Urᴴ Usᴴ := by
          rw [padBlock_mul, padBlock_mul]
      _ = Urs * Matrix.diagonal
            (fun x : Fin (r + s) → d ↦ ∏ j : Fin s, p (x (Fin.natAdd r j))) * Ursᴴ := by
          rw [hUrs, padBlock_conjTranspose, hdiag_pad]
  let h : (Fin (r + s) → d) → ℂ := fun x ↦ g x * ∏ j : Fin s, p (x (Fin.natAdd r j))
  have hprod : O * padBlock (1 : Matrix (Fin r → d) (Fin r → d) ℂ) (ρ.kroneckerPower (Fin s)) =
      Urs * Matrix.diagonal h * Ursᴴ := by
    rw [hO, hpad1]
    calc
      Urs * Matrix.diagonal g * Ursᴴ *
          (Urs * Matrix.diagonal (fun x ↦ ∏ j : Fin s, p (x (Fin.natAdd r j))) * Ursᴴ)
        = Urs * Matrix.diagonal g * (Ursᴴ * Urs) *
            Matrix.diagonal (fun x ↦ ∏ j : Fin s, p (x (Fin.natAdd r j))) * Ursᴴ := by
            simp only [Matrix.mul_assoc]
      _ = Urs * (Matrix.diagonal g *
            Matrix.diagonal (fun x ↦ ∏ j : Fin s, p (x (Fin.natAdd r j)))) * Ursᴴ := by
            rw [prodUnitary_conjTranspose_mul_self, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = Urs * Matrix.diagonal h * Ursᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
  rw [marginalKernel_def, hprod]
  have hsub :
      (Urs * Matrix.diagonal h * Ursᴴ).submatrix
          (splitPrefixEquiv r s).symm (splitPrefixEquiv r s).symm =
        (Ur ⊗ₖ Us) *
          Matrix.diagonal (fun q : (Fin r → d) × (Fin s → d) ↦ h (Fin.append q.1 q.2)) *
          (Urᴴ ⊗ₖ Usᴴ) := by
    have hdiag_sub :
        (Matrix.diagonal h).submatrix (splitPrefixEquiv r s).symm (splitPrefixEquiv r s).symm =
          Matrix.diagonal (fun q : (Fin r → d) × (Fin s → d) ↦ h (Fin.append q.1 q.2)) := by
      ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
      simp only [Matrix.submatrix_apply, splitPrefixEquiv_symm_apply, Matrix.diagonal_apply]
      have happ : Fin.append u₁ v₁ = Fin.append u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
        constructor
        · intro h
          refine ⟨funext fun a ↦ ?_, funext fun b ↦ ?_⟩
          · simpa [Fin.append_left] using congrFun h (Fin.castAdd s a)
          · simpa [Fin.append_right] using congrFun h (Fin.natAdd r b)
        · rintro ⟨rfl, rfl⟩; rfl
      simp [happ]
    have hUsub : Urs.submatrix (splitPrefixEquiv r s).symm (splitPrefixEquiv r s).symm =
        Ur ⊗ₖ Us := by
      rw [hUrs, padBlock_submatrix_symm]
    have hUhsub : (Ursᴴ).submatrix (splitPrefixEquiv r s).symm (splitPrefixEquiv r s).symm =
        Urᴴ ⊗ₖ Usᴴ := by
      rw [hUrs, padBlock_conjTranspose, padBlock_submatrix_symm]
    rw [← Matrix.submatrix_mul_equiv _ _ _ (splitPrefixEquiv r s).symm,
      ← Matrix.submatrix_mul_equiv _ _ _ (splitPrefixEquiv r s).symm, hUsub, hUhsub, hdiag_sub]
  rw [hsub]
  ext u₁ u₂
  simp only [Matrix.partialTraceRight_apply, Matrix.mul_apply, Matrix.kronecker_apply,
    Matrix.diagonal_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  have hsum_left (u₁ u₂ : Fin r → d) (v : Fin s → d) :
      (∑ a : Fin r → d, ∑ b : Fin s → d,
        (∑ a' : Fin r → d, ∑ b' : Fin s → d,
          Ur u₁ a' * Us v b' *
            (if (a', b') = (a, b) then h (Fin.append a' b') else 0)) *
          (star (Ur u₂ a) * star (Us v b))) =
        ∑ a : Fin r → d, Ur u₁ a * (∑ b : Fin s → d,
          Us v b * star (Us v b) * h (Fin.append a b)) * star (Ur u₂ a) := by
    have hinner (a : Fin r → d) (b : Fin s → d) :
        (∑ a' : Fin r → d, ∑ b' : Fin s → d,
          Ur u₁ a' * Us v b' *
            (if (a', b') = (a, b) then h (Fin.append a' b') else 0)) =
          Ur u₁ a * Us v b * h (Fin.append a b) := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'
          simp [hb']
        · simp
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun b' _ ↦ ?_
        simp [ha']
      · simp
    simp_rw [hinner]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  simp_rw [hsum_left]
  rw [Finset.sum_comm]
  have hunit (b : Fin s → d) : (∑ v : Fin s → d, Us v b * star (Us v b)) = 1 := by
    have h0 := congrFun (congrFun (prodUnitary_conjTranspose_mul_self s U) b) b
    simpa [Us, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using h0
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 :
      (∑ a' : Fin r → d, Ur u₁ a' * (if a' = a then classicalCondExp r s p g a' else 0)) =
        Ur u₁ a * classicalCondExp r s p g a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'; simp [ha']
    · simp
  rw [h1]
  have h2 :
      (∑ b : Fin s → d, ∑ v : Fin s → d, Us v b * star (Us v b) * h (Fin.append a b)) =
        classicalCondExp r s p g a := by
    simp_rw [← Finset.sum_mul, hunit, one_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [h, Fin.append_right]
  calc
    (∑ v : Fin s → d,
        Ur u₁ a * (∑ b : Fin s → d, Us v b * star (Us v b) * h (Fin.append a b)) *
          star (Ur u₂ a))
      = Ur u₁ a *
          (∑ v : Fin s → d, ∑ b : Fin s → d, Us v b * star (Us v b) * h (Fin.append a b)) *
          star (Ur u₂ a) := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = Ur u₁ a * classicalCondExp r s p g a * star (Ur u₂ a) := by
          rw [Finset.sum_comm, h2]

end ClassicalConditionalExpectation

end arxiv_2609_08745

end Papers
