module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rondelli, "Z-Sigil: A Public-Key
   Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys",
   arXiv:2609.38668 (v1), https://arxiv.org/abs/2609.38668. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.ArithmeticLattice.EuclideanLattice
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2609_38668.NegacyclicAndBundle

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Augmented Public Lattice and Secret Recovery Geometry (`arXiv:2609.38668v1`)

Formalizes Section 7 (`\label{sec:lattice}`) of Andrea Rondelli, *"Z-Sigil: A Public-Key
Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys"*
(`arXiv:2609.38668v1`), inside `namespace Papers.arxiv_2609_38668`.

* **Negacyclic lift (Sec 7.1)**: `vecIntCoeff`, `vecModCoeff`, `negacyclicMulMat`,
  `coeffMatrixLift`, `IsIntMatrixLift`, `exists_isIntMatrixLift`, `exists_intLift_key_rel`.
* **Augmented lattice (`\eqref{eq:auglattice}`)**: `augVec`, `norm_sq_augVec`, `augBasisMatrix`,
  `augBasisMatrix_det`, `augLattice`, `mem_augLattice_iff`, `augLattice_eq_of_mod_eq`,
  `augBasis`, `discreteTopology_augLattice`, `isZLattice_augLattice`.
* **Planted point & minimization (`\label{prop:planted}`, `\eqref{eq:planted}`,
  `\eqref{eq:minprob}`)**: `keySqNorm`, `targetPoint`, `plantedPoint`,
  `plantedPoint_mem_augLattice`, `norm_sq_target_sub_plantedPoint`, `plantedPoint_unique_closest`,
  `minimization_objective_eq`.
* **Secret-norm necessity (Sec 7.2)**: `zero_residual_of_invertible`,
  `unaugmented_image_eq_top_of_isUnit_det`.
* **Non-vacuity**: `witness_defaultParams_planted_unique` (`q = 3329, k = 3, n = 256`).

## Source correspondence

* `Z-Sigil_version2.tex`, Section 7 (`\label{sec:lattice}`):
  Sec 7.1 (`\eqref{eq:auglattice}`, `\label{prop:planted}`, `\eqref{eq:planted}`,
  `\eqref{eq:minprob}`) and Sec 7.2 (line 735).
-/

public section

namespace Papers.arxiv_2609_38668

open PaperLib
open scoped Matrix

/-! ### Coefficient expansion and negacyclic matrix lift -/

section NegacyclicLift

/-- Flattens `v : Fin k → NegacyclicIntRing n` into `k * n` integer coefficients (Sec 7.1). -/
@[expose] noncomputable def vecIntCoeff (k n : ℕ) (hn : 1 ≤ n)
    (v : Fin k → NegacyclicIntRing n) : Fin (k * n) → ℤ :=
  fun idx ↦ intCoeffEquiv n hn (v (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2
theorem vecIntCoeff_def (k n : ℕ) (hn : 1 ≤ n) (v : Fin k → NegacyclicIntRing n) :
    vecIntCoeff k n hn v = fun idx ↦
      intCoeffEquiv n hn (v (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2 := rfl
@[simp] theorem vecIntCoeff_apply (k n : ℕ) (hn : 1 ≤ n) (v : Fin k → NegacyclicIntRing n)
    (idx : Fin (k * n)) : vecIntCoeff k n hn v idx =
      intCoeffEquiv n hn (v (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2 := rfl
/-- Subtraction compatibility for `vecIntCoeff`. -/
theorem vecIntCoeff_sub (k n : ℕ) (hn : 1 ≤ n) (u v : Fin k → NegacyclicIntRing n) :
    vecIntCoeff k n hn (u - v) = vecIntCoeff k n hn u - vecIntCoeff k n hn v := by
  ext idx; simp [intCoeffEquiv_sub]

/-- Flattens `v : Fin k → NegacyclicRing q n` into `k * n` modular coefficients (Sec 7.1). -/
@[expose] noncomputable def vecModCoeff (q k n : ℕ) (hn : 1 ≤ n)
    (v : Fin k → NegacyclicRing q n) : Fin (k * n) → ZMod q :=
  fun idx ↦ coeffEquiv q n hn (v (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2
theorem vecModCoeff_def (q k n : ℕ) (hn : 1 ≤ n) (v : Fin k → NegacyclicRing q n) :
    vecModCoeff q k n hn v = fun idx ↦
      coeffEquiv q n hn (v (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2 := rfl
@[simp] theorem vecModCoeff_apply (q k n : ℕ) (hn : 1 ≤ n) (v : Fin k → NegacyclicRing q n)
    (idx : Fin (k * n)) : vecModCoeff q k n hn v idx =
      coeffEquiv q n hn (v (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2 := rfl
/-- Reduction of `vecIntCoeff` modulo `q` equals `vecModCoeff` of `redModqVec`. -/
theorem vecModCoeff_redModqVec (q k n : ℕ) (hn : 1 ≤ n)
    (v : Fin k → NegacyclicIntRing n) (idx : Fin (k * n)) :
    vecModCoeff q k n hn (redModqVec q n v) idx = (vecIntCoeff k n hn v idx : ZMod q) := by simp

/-- Negacyclic multiplication matrix in `ℤ^{n × n}` for left multiplication by `a` (Sec 7.1). -/
@[expose] noncomputable def negacyclicMulMat (n : ℕ) (hn : 1 ≤ n) (a : NegacyclicIntRing n) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun c j ↦
    if h : j.val ≤ c.val then intCoeffEquiv n hn a ⟨c.val - j.val, by have := c.isLt; omega⟩
    else -intCoeffEquiv n hn a ⟨c.val + n - j.val, by have := c.isLt; have := j.isLt; omega⟩
theorem negacyclicMulMat_def (n : ℕ) (hn : 1 ≤ n) (a : NegacyclicIntRing n) :
    negacyclicMulMat n hn a = Matrix.of fun c j ↦
      if h : j.val ≤ c.val then intCoeffEquiv n hn a ⟨c.val - j.val, by have := c.isLt; omega⟩
      else -intCoeffEquiv n hn a
        ⟨c.val + n - j.val, by have := c.isLt; have := j.isLt; omega⟩ := rfl
@[simp] theorem negacyclicMulMat_apply (n : ℕ) (hn : 1 ≤ n) (a : NegacyclicIntRing n)
    (c j : Fin n) : negacyclicMulMat n hn a c j =
      if h : j.val ≤ c.val then intCoeffEquiv n hn a ⟨c.val - j.val, by have := c.isLt; omega⟩
      else -intCoeffEquiv n hn a
        ⟨c.val + n - j.val, by have := c.isLt; have := j.isLt; omega⟩ := rfl

/-- `negacyclicMulMat n hn a` computes coefficient multiplication `a * b` in `NegacyclicIntRing`. -/
theorem negacyclicMulMat_mulVec (n : ℕ) (hn : 1 ≤ n) (a b : NegacyclicIntRing n) :
    negacyclicMulMat n hn a *ᵥ intCoeffEquiv n hn b = intCoeffEquiv n hn (a * b) := by
  classical
  ext c
  rw [intCoeffEquiv_mul, Matrix.mulVec, dotProduct, sub_eq_add_neg,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.val ≤ c.val),
    ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_bij' (fun j _ ↦ (⟨c.val - j.val, by have := c.isLt; omega⟩, j))
      (fun ij _ ↦ ij.2)
      (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega)
      (fun ij hij ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢; omega)
      (fun _ _ ↦ rfl)
      (fun ij hij ↦ Prod.ext (Fin.ext (by
        have := (Finset.mem_filter.mp hij).2; dsimp; omega)) rfl)
      (fun j hj ↦ by rw [negacyclicMulMat_apply, dite_eq_left (Finset.mem_filter.mp hj).2])
  · refine Finset.sum_bij'
      (fun j hj ↦ (⟨c.val + n - j.val, by
        have := (Finset.mem_filter.mp hj).2; have := c.isLt; have := j.isLt; omega⟩, j))
      (fun ij _ ↦ ij.2)
      (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega)
      (fun ij hij ↦ by
        have := (Finset.mem_filter.mp hij).2; have := ij.1.isLt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun _ _ ↦ rfl)
      (fun ij hij ↦ Prod.ext (Fin.ext (by
        have := (Finset.mem_filter.mp hij).2; dsimp; omega)) rfl)
      (fun j hj ↦ by
        rw [negacyclicMulMat_apply, dite_eq_right (Finset.mem_filter.mp hj).2, neg_mul, neg_inj])

/-- Scalar integer multiplication in `NegacyclicIntRing n` lifts to `m • 1`. -/
theorem negacyclicMulMat_intCast (n : ℕ) (hn : 1 ≤ n) (m : ℤ) :
    negacyclicMulMat n hn (m : NegacyclicIntRing n) = m • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  classical
  have hm : (m : NegacyclicIntRing n) = m • (1 : NegacyclicIntRing n) := (zsmul_one m).symm
  ext c j
  rw [negacyclicMulMat_apply, hm, map_zsmul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hjc : j.val ≤ c.val
  · rw [dite_eq_left hjc, Pi.smul_apply, intCoeffEquiv_one, smul_eq_mul]
    by_cases hcj : c = j
    · subst hcj; simp
    · simp [hcj, show c.val - j.val ≠ 0 from fun h ↦ hcj (Fin.ext (by omega))]
  · rw [dite_eq_right hjc, Pi.smul_apply, intCoeffEquiv_one, smul_eq_mul]
    have hne : c ≠ j := fun h ↦ hjc (by rw [h])
    simp [hne, show c.val + n - j.val ≠ 0 by have := j.isLt; omega]

/-- Block negacyclic coefficient matrix lift `ℤ^{(kn) × (kn)}` of a matrix over `R_ℤ` (Sec 7.1). -/
@[expose] noncomputable def coeffMatrixLift (k n : ℕ) (hn : 1 ≤ n)
    (A : Matrix (Fin k) (Fin k) (NegacyclicIntRing n)) : Matrix (Fin (k * n)) (Fin (k * n)) ℤ :=
  Matrix.of fun r s ↦ negacyclicMulMat n hn
    (A (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm s).1)
    (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm s).2
theorem coeffMatrixLift_def (k n : ℕ) (hn : 1 ≤ n)
    (A : Matrix (Fin k) (Fin k) (NegacyclicIntRing n)) :
    coeffMatrixLift k n hn A = Matrix.of fun r s ↦ negacyclicMulMat n hn
      (A (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm s).1)
      (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm s).2 := rfl
@[simp] theorem coeffMatrixLift_apply (k n : ℕ) (hn : 1 ≤ n)
    (A : Matrix (Fin k) (Fin k) (NegacyclicIntRing n)) (r s : Fin (k * n)) :
    coeffMatrixLift k n hn A r s =
      negacyclicMulMat n hn (A (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm s).1)
        (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm s).2 := rfl

/-- `coeffMatrixLift` intertwines `vecIntCoeff` with module matrix-vector multiplication. -/
theorem coeffMatrixLift_mulVec (k n : ℕ) (hn : 1 ≤ n)
    (A : Matrix (Fin k) (Fin k) (NegacyclicIntRing n)) (s : Fin k → NegacyclicIntRing n) :
    coeffMatrixLift k n hn A *ᵥ vecIntCoeff k n hn s = vecIntCoeff k n hn (A *ᵥ s) := by
  ext r
  rw [Matrix.mulVec, dotProduct, vecIntCoeff_apply, Matrix.mulVec, dotProduct, map_sum,
    Finset.sum_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hmul := congrFun (negacyclicMulMat_mulVec n hn (A (finProdFinEquiv.symm r).1 l) (s l))
    (finProdFinEquiv.symm r).2
  rw [Matrix.mulVec, dotProduct] at hmul; rw [← hmul]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [coeffMatrixLift_apply, vecIntCoeff_apply, Equiv.symm_apply_apply]

/-- Scalar matrix `(m : ℤ) • 1` lifts to `m • 1` in `ℤ^{(kn) × (kn)}`. -/
theorem coeffMatrixLift_intCast_smul_one (k n : ℕ) (hn : 1 ≤ n) (m : ℤ) :
    coeffMatrixLift k n hn (m • (1 : Matrix (Fin k) (Fin k) (NegacyclicIntRing n))) =
      m • (1 : Matrix (Fin (k * n)) (Fin (k * n)) ℤ) := by
  classical
  ext r s
  rw [coeffMatrixLift_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases h1 : (finProdFinEquiv.symm r).1 = (finProdFinEquiv.symm s).1
  · rw [ite_eq_left h1, zsmul_one, negacyclicMulMat_intCast, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases h2 : (finProdFinEquiv.symm r).2 = (finProdFinEquiv.symm s).2
    · rw [ite_eq_left h2, ite_eq_left (finProdFinEquiv.symm.injective (Prod.ext h1 h2))]
    · rw [ite_eq_right h2, ite_eq_right (fun hrs ↦ h2 (by rw [hrs])), mul_zero]
  · rw [ite_eq_right h1, smul_zero, ← Int.cast_zero, negacyclicMulMat_intCast]
    simp [show r ≠ s from fun hrs ↦ h1 (by rw [hrs])]

/-- `Atilde` lifts the negacyclic coefficient matrix of `A` mod `q` (Sec 7.1). -/
@[expose] def IsIntMatrixLift (q k n : ℕ) (hn : 1 ≤ n)
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n))
    (Atilde : Matrix (Fin (k * n)) (Fin (k * n)) ℤ) : Prop :=
  ∃ A_int : Matrix (Fin k) (Fin k) (NegacyclicIntRing n), redModqMat q n A_int = A ∧
    ∀ r s : Fin (k * n), (Atilde r s : ZMod q) = (coeffMatrixLift k n hn A_int r s : ZMod q)
theorem isIntMatrixLift_def (q k n : ℕ) (hn : 1 ≤ n)
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n))
    (Atilde : Matrix (Fin (k * n)) (Fin (k * n)) ℤ) :
    IsIntMatrixLift q k n hn A Atilde =
      (∃ A_int : Matrix (Fin k) (Fin k) (NegacyclicIntRing n), redModqMat q n A_int = A ∧
        ∀ r s : Fin (k * n),
          (Atilde r s : ZMod q) = (coeffMatrixLift k n hn A_int r s : ZMod q)) := rfl

private theorem coeffMatrixLift_mod_eq_of_redModqMat_eq (q k n : ℕ) (hn : 1 ≤ n)
    {A₁ A₂ : Matrix (Fin k) (Fin k) (NegacyclicIntRing n)}
    (hA : redModqMat q n A₁ = redModqMat q n A₂) (r s : Fin (k * n)) :
    (coeffMatrixLift k n hn A₁ r s : ZMod q) = (coeffMatrixLift k n hn A₂ r s : ZMod q) := by
  have hent : redModq q n (A₁ (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm s).1) =
      redModq q n (A₂ (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm s).1) := by
    simpa only [redModqMat_apply] using
      congrFun (congrFun hA (finProdFinEquiv.symm r).1) (finProdFinEquiv.symm s).1
  have hcoeff : ∀ m : Fin n,
      (intCoeffEquiv n hn (A₁ (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm s).1) m :
          ZMod q) =
        (intCoeffEquiv n hn (A₂ (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm s).1) m :
          ZMod q) := fun m ↦ by rw [← coeffEquiv_redModq q n hn, ← coeffEquiv_redModq q n hn, hent]
  simp only [coeffMatrixLift_apply, negacyclicMulMat_apply]
  split_ifs
  · exact hcoeff _
  · rw [Int.cast_neg, Int.cast_neg, hcoeff _]

/-- Lift independence: `IsIntMatrixLift` holds iff `Atilde ≡ coeffMatrixLift A_int (mod q)` for
every integer lift `A_int` of `A`. -/
theorem isIntMatrixLift_iff_forall (q k n : ℕ) (hn : 1 ≤ n)
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n))
    (Atilde : Matrix (Fin (k * n)) (Fin (k * n)) ℤ) :
    IsIntMatrixLift q k n hn A Atilde ↔
      ∀ A_int : Matrix (Fin k) (Fin k) (NegacyclicIntRing n), redModqMat q n A_int = A →
        ∀ r s : Fin (k * n),
          (Atilde r s : ZMod q) = (coeffMatrixLift k n hn A_int r s : ZMod q) := by
  constructor
  · rintro ⟨A₁, hA₁, hmod⟩ A₂ hA₂ r s
    rw [hmod r s]; exact coeffMatrixLift_mod_eq_of_redModqMat_eq q k n hn (hA₁.trans hA₂.symm) r s
  · intro hall
    obtain ⟨A_int, hA⟩ := redModqMat_surjective q n k A; exact ⟨A_int, hA, hall A_int hA⟩

/-- Every matrix over `NegacyclicRing q n` admits an integer coefficient matrix lift. -/
theorem exists_isIntMatrixLift (q k n : ℕ) (hn : 1 ≤ n)
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n)) :
    ∃ Atilde : Matrix (Fin (k * n)) (Fin (k * n)) ℤ, IsIntMatrixLift q k n hn A Atilde := by
  obtain ⟨A_int, hA⟩ := redModqMat_surjective q n k A
  exact ⟨coeffMatrixLift k n hn A_int, A_int, hA, fun _ _ ↦ rfl⟩

/-- `coeffMatrixLift` of any preimage `A_int` of `A` satisfies `IsIntMatrixLift`. -/
theorem isIntMatrixLift_coeffMatrixLift {q k n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin k) (Fin k) (NegacyclicRing q n)}
    {A_int : Matrix (Fin k) (Fin k) (NegacyclicIntRing n)} (hA : redModqMat q n A_int = A) :
    IsIntMatrixLift q k n hn A (coeffMatrixLift k n hn A_int) := ⟨A_int, hA, fun _ _ ↦ rfl⟩

/-- Lifting `b = A s + e (mod q)` to `vecIntCoeff b - vecIntCoeff e = Atilde *ᵥ s + q • v`. -/
theorem exists_intLift_key_rel {q k n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin k) (Fin k) (NegacyclicRing q n)}
    {Atilde : Matrix (Fin (k * n)) (Fin (k * n)) ℤ} (hA : IsIntMatrixLift q k n hn A Atilde)
    {s_int e_int b_int : Fin k → NegacyclicIntRing n}
    (hkey : redModqVec q n b_int = A *ᵥ redModqVec q n s_int + redModqVec q n e_int) :
    ∃ v : Fin (k * n) → ℤ,
      vecIntCoeff k n hn b_int - vecIntCoeff k n hn e_int =
        Atilde *ᵥ vecIntCoeff k n hn s_int + (q : ℤ) • v := by
  obtain ⟨A_int, rfl, hmod⟩ := hA
  have hdiff : redModqVec q n (b_int - e_int) = redModqVec q n (A_int *ᵥ s_int) := by
    rw [redModqVec_sub, hkey, add_sub_cancel_right, redModqVec_mulVec]
  have hdvd : ∀ r : Fin (k * n),
      (q : ℤ) ∣ (vecIntCoeff k n hn b_int r - vecIntCoeff k n hn e_int r) -
        (Atilde *ᵥ vecIntCoeff k n hn s_int) r := fun r ↦ by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hc : vecModCoeff q k n hn (redModqVec q n (b_int - e_int)) r =
        vecModCoeff q k n hn (redModqVec q n (A_int *ᵥ s_int)) r := by rw [hdiff]
    rw [vecModCoeff_redModqVec, vecModCoeff_redModqVec, vecIntCoeff_sub, Pi.sub_apply,
      ← coeffMatrixLift_mulVec] at hc
    have hmat : ((coeffMatrixLift k n hn A_int *ᵥ vecIntCoeff k n hn s_int) r : ZMod q) =
        ((Atilde *ᵥ vecIntCoeff k n hn s_int) r : ZMod q) := by
      simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [hmod r s]
    rw [hmat] at hc; rw [Int.cast_sub, hc, sub_self]
  choose v hv using hdvd
  refine ⟨v, funext fun r ↦ ?_⟩
  rw [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hv r]

end NegacyclicLift

/-! ### Augmented public lattice `\eqref{eq:auglattice}` -/

section AugmentedLattice

private lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] (D : ℕ) (f : Fin (2 * D) → M) :
    ∑ j : Fin (2 * D), f j =
      (∑ i : Fin D, f ⟨i.val, by omega⟩) + (∑ i : Fin D, f ⟨D + i.val, by omega⟩) := by
  rw [← Equiv.sum_comp (finSumFinEquiv.trans (finCongr (two_mul D).symm)) f,
    Fintype.sum_sum_type]; rfl

/-- Concatenates `(x, y) ∈ ℝ^D × ℝ^D` into `EuclideanSpace ℝ (Fin (2 * D))`. -/
@[expose] def augVec {D : ℕ} (x y : Fin D → ℝ) : EuclideanSpace ℝ (Fin (2 * D)) :=
  WithLp.toLp 2 fun i : Fin (2 * D) ↦
    if h : i.val < D then x ⟨i.val, h⟩ else y ⟨i.val - D, by omega⟩
theorem augVec_def {D : ℕ} (x y : Fin D → ℝ) : augVec x y = WithLp.toLp 2 fun i : Fin (2 * D) ↦
    if h : i.val < D then x ⟨i.val, h⟩ else y ⟨i.val - D, by omega⟩ := rfl
@[simp] theorem augVec_apply {D : ℕ} (x y : Fin D → ℝ) (i : Fin (2 * D)) : augVec x y i =
    if h : i.val < D then x ⟨i.val, h⟩ else y ⟨i.val - D, by omega⟩ := rfl
/-- Left coordinate block projection of `augVec`. -/
theorem augVec_apply_left {D : ℕ} (x y : Fin D → ℝ) (i : Fin D) :
    augVec x y ⟨i.val, by omega⟩ = x i := dite_eq_left i.isLt
/-- Right coordinate block projection of `augVec`. -/
theorem augVec_apply_right {D : ℕ} (x y : Fin D → ℝ) (i : Fin D) :
    augVec x y ⟨D + i.val, by omega⟩ = y i := by
  rw [augVec_apply, dite_eq_right (by dsimp; omega)]; congr 1; exact Fin.ext (by dsimp; omega)
@[simp] theorem augVec_zero (D : ℕ) : augVec (0 : Fin D → ℝ) 0 = 0 := by
  ext i; simp only [augVec_apply, Pi.zero_apply, PiLp.zero_apply]; split_ifs <;> rfl
/-- Subtraction compatibility of `augVec`. -/
theorem augVec_sub {D : ℕ} (x₁ x₂ y₁ y₂ : Fin D → ℝ) :
    augVec (x₁ - x₂) (y₁ - y₂) = augVec x₁ y₁ - augVec x₂ y₂ := by
  ext i; simp only [augVec_apply, Pi.sub_apply, PiLp.sub_apply]; split_ifs <;> rfl
/-- Blockwise injectivity of `augVec`. -/
theorem augVec_inj {D : ℕ} {x₁ x₂ y₁ y₂ : Fin D → ℝ} :
    augVec x₁ y₁ = augVec x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h; refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · simpa only [augVec_apply_left] using congrFun (congrArg WithLp.ofLp h) ⟨i.val, by omega⟩
    · simpa only [augVec_apply_right] using
        congrFun (congrArg WithLp.ofLp h) ⟨D + i.val, by omega⟩
  · rintro ⟨rfl, rfl⟩; rfl
/-- Squared Euclidean norm of `augVec x y` splits across the two coordinate blocks. -/
theorem norm_sq_augVec {D : ℕ} (x y : Fin D → ℝ) :
    ‖augVec x y‖ ^ 2 = (∑ i : Fin D, (x i) ^ 2) + (∑ i : Fin D, (y i) ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, sum_fin_two_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Block basis matrix `B_A = [[I_D, 0], [Atilde, q I_D]]` of `\Lambda_A` (Sec 7.1). -/
@[expose] def augBasisMatrix {D : ℕ} (q : ℕ) (Atilde : Matrix (Fin D) (Fin D) ℤ) :
    Matrix (Fin (2 * D)) (Fin (2 * D)) ℤ :=
  let e : Fin D ⊕ Fin D ≃ Fin (2 * D) := finSumFinEquiv.trans (finCongr (two_mul D).symm)
  Matrix.reindex e e (Matrix.fromBlocks (1 : Matrix (Fin D) (Fin D) ℤ)
    (0 : Matrix (Fin D) (Fin D) ℤ) Atilde ((q : ℤ) • (1 : Matrix (Fin D) (Fin D) ℤ)))
theorem augBasisMatrix_def {D : ℕ} (q : ℕ) (Atilde : Matrix (Fin D) (Fin D) ℤ) :
    augBasisMatrix q Atilde =
      let e : Fin D ⊕ Fin D ≃ Fin (2 * D) := finSumFinEquiv.trans (finCongr (two_mul D).symm)
      Matrix.reindex e e (Matrix.fromBlocks (1 : Matrix (Fin D) (Fin D) ℤ)
        (0 : Matrix (Fin D) (Fin D) ℤ) Atilde ((q : ℤ) • (1 : Matrix (Fin D) (Fin D) ℤ))) := rfl
/-- Determinant formula `det B_A = q^D` (Sec 7.1). -/
theorem augBasisMatrix_det {D : ℕ} (q : ℕ) (Atilde : Matrix (Fin D) (Fin D) ℤ) :
    (augBasisMatrix q Atilde).det = (q : ℤ) ^ D := by
  rw [augBasisMatrix_def, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]

private lemma sum_augCol_eq_augVec {D : ℕ} (q : ℕ) (Atilde : Matrix (Fin D) (Fin D) ℤ)
    (c : Fin (2 * D) → ℝ) :
    (∑ j : Fin (2 * D), c j •
        WithLp.toLp 2 (fun i : Fin (2 * D) ↦ (augBasisMatrix q Atilde i j : ℝ))) =
      augVec (fun i ↦ c ⟨i.val, by omega⟩)
        (fun i ↦ ∑ l : Fin D, (Atilde i l : ℝ) * c ⟨l.val, by omega⟩ +
          (q : ℝ) * c ⟨D + i.val, by omega⟩) := by
  let e : Fin D ⊕ Fin D ≃ Fin (2 * D) := finSumFinEquiv.trans (finCongr (two_mul D).symm)
  let B : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℤ := Matrix.fromBlocks 1 0 Atilde ((q : ℤ) • 1)
  have hB : ∀ r s, augBasisMatrix q Atilde (e r) (e s) = B r s := fun r s ↦ by
    rw [augBasisMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply]
    simp only [e, Equiv.symm_apply_apply]; rfl
  ext i; obtain ⟨r, rfl⟩ := e.surjective i
  change (∑ j : Fin (2 * D), c j •
    WithLp.toLp 2 (fun i' : Fin (2 * D) ↦ (augBasisMatrix q Atilde i' j : ℝ))).ofLp (e r) = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]; simp_rw [hB]
  have hel : ∀ l : Fin D, e (Sum.inl l) = ⟨l.val, by omega⟩ := fun l ↦ Fin.ext (by simp [e])
  have her : ∀ l : Fin D, e (Sum.inr l) = ⟨D + l.val, by omega⟩ := fun l ↦
    Fin.ext (by simp [e]; omega)
  rcases r with i' | i'
  · rw [hel i', augVec_apply_left]
    simp only [B, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply,
      Matrix.zero_apply, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i' (fun _ _ h ↦ ite_eq_right h.symm)
      (fun h ↦ absurd (Finset.mem_univ i') h), hel i']; simp
  · rw [her i', augVec_apply_right]; congr 1
    · exact Finset.sum_congr rfl fun l _ ↦ by simp [B, hel l, mul_comm]
    · simp only [B, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero]
      rw [Finset.sum_eq_single i' (fun _ _ h ↦ by simp [h.symm])
        (fun h ↦ absurd (Finset.mem_univ i') h), her i']; simp [mul_comm]

private lemma sum_zsmul_augCol_eq_augVec {D : ℕ} (q : ℕ) (Atilde : Matrix (Fin D) (Fin D) ℤ)
    (c : Fin (2 * D) → ℤ) :
    (∑ j : Fin (2 * D), c j •
        WithLp.toLp 2 (fun i : Fin (2 * D) ↦ (augBasisMatrix q Atilde i j : ℝ))) =
      augVec (fun i : Fin D ↦ ((c ⟨i.val, by omega⟩ : ℤ) : ℝ))
        (fun i : Fin D ↦ ((Atilde *ᵥ (fun l : Fin D ↦ c ⟨l.val, by omega⟩) +
          (q : ℤ) • (fun l : Fin D ↦ c ⟨D + l.val, by omega⟩)) i : ℝ)) := by
  have hlhs : (∑ j : Fin (2 * D), c j •
        WithLp.toLp 2 (fun i : Fin (2 * D) ↦ (augBasisMatrix q Atilde i j : ℝ))) =
      ∑ j : Fin (2 * D), (c j : ℝ) •
        WithLp.toLp 2 (fun i : Fin (2 * D) ↦ (augBasisMatrix q Atilde i j : ℝ)) :=
    Finset.sum_congr rfl fun _ _ ↦ (Int.cast_smul_eq_zsmul ℝ _ _).symm
  rw [hlhs, sum_augCol_eq_augVec]; congr 1; ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast]

/-- Augmented lattice `Λ_A = { (z, Atilde z + q v) : z, v ∈ ℤ^D }` (`\eqref{eq:auglattice}`). -/
@[expose] def augLattice {D : ℕ} (q : ℕ) (Atilde : Matrix (Fin D) (Fin D) ℤ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin (2 * D))) :=
  Submodule.span ℤ (Set.range fun j : Fin (2 * D) ↦
    WithLp.toLp 2 fun i : Fin (2 * D) ↦ (augBasisMatrix q Atilde i j : ℝ))
theorem augLattice_def {D : ℕ} (q : ℕ) (Atilde : Matrix (Fin D) (Fin D) ℤ) :
    augLattice q Atilde = Submodule.span ℤ (Set.range fun j : Fin (2 * D) ↦
      WithLp.toLp 2 fun i : Fin (2 * D) ↦ (augBasisMatrix q Atilde i j : ℝ)) := rfl

/-- Membership `\eqref{eq:auglattice}`: `y ∈ augLattice q Atilde` iff `y = (z, Atilde z + q v)`. -/
theorem mem_augLattice_iff {D : ℕ} (q : ℕ) (Atilde : Matrix (Fin D) (Fin D) ℤ)
    (y : EuclideanSpace ℝ (Fin (2 * D))) :
    y ∈ augLattice q Atilde ↔ ∃ z v : Fin D → ℤ,
      y = augVec (fun i ↦ (z i : ℝ)) (fun i ↦ ((Atilde *ᵥ z + (q : ℤ) • v) i : ℝ)) := by
  rw [augLattice_def, Submodule.mem_span_range_iff_exists_fun]; constructor
  · rintro ⟨c, rfl⟩
    exact ⟨fun i ↦ c ⟨i.val, by omega⟩, fun i ↦ c ⟨D + i.val, by omega⟩,
      sum_zsmul_augCol_eq_augVec q Atilde c⟩
  · rintro ⟨z, v, rfl⟩
    refine ⟨fun j ↦ if h : j.val < D then z ⟨j.val, h⟩ else v ⟨j.val - D, by omega⟩, ?_⟩
    rw [sum_zsmul_augCol_eq_augVec]; congr 1
    · ext i; simp
    · ext i; dsimp only
      have hz : (fun l : Fin D ↦ if h : (⟨l.val, by omega⟩ : Fin (2 * D)).val < D then
          z ⟨l.val, h⟩ else v ⟨l.val - D, by omega⟩) = z := funext fun l ↦ dite_eq_left l.isLt
      have hv : (fun l : Fin D ↦ if h : (⟨D + l.val, by omega⟩ : Fin (2 * D)).val < D then
          z ⟨D + l.val, h⟩ else v ⟨D + l.val - D, by omega⟩) = v := funext fun l ↦ by
        rw [dite_eq_right (show ¬ D + l.val < D by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
      rw [hz, hv]

/-- Lift independence (Sec 7.1, line 711): matrices agreeing mod `q` yield the same `augLattice`. -/
theorem augLattice_eq_of_mod_eq {D : ℕ} (q : ℕ) {Atilde₁ Atilde₂ : Matrix (Fin D) (Fin D) ℤ}
    (hmod : ∀ i j : Fin D, (Atilde₁ i j : ZMod q) = (Atilde₂ i j : ZMod q)) :
    augLattice q Atilde₁ = augLattice q Atilde₂ := by
  have hsub : ∀ {M₁ M₂ : Matrix (Fin D) (Fin D) ℤ},
      (∀ i j : Fin D, (M₁ i j : ZMod q) = (M₂ i j : ZMod q)) →
      augLattice q M₁ ≤ augLattice q M₂ := fun {M₁ M₂} hm y hy ↦ by
    obtain ⟨z, v, rfl⟩ := (mem_augLattice_iff q M₁ y).mp hy
    have hdvd : ∀ i : Fin D, (q : ℤ) ∣ (M₁ *ᵥ z) i - (M₂ *ᵥ z) i := fun i ↦ by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
      have heq : ((M₁ *ᵥ z) i : ZMod q) = ((M₂ *ᵥ z) i : ZMod q) := by
        simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hm i j]
      rw [heq, sub_self]
    choose w hw using hdvd
    refine (mem_augLattice_iff q M₂ _).mpr ⟨z, v + w, ?_⟩
    congr 1; ext i
    exact congrArg (Int.cast (R := ℝ)) (by
      have := hw i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith)
  exact le_antisymm (hsub hmod) (hsub fun i j ↦ (hmod i j).symm)

private lemma linearIndependent_augCol {D : ℕ} (q : ℕ) [NeZero q]
    (Atilde : Matrix (Fin D) (Fin D) ℤ) :
    LinearIndependent ℝ (fun j : Fin (2 * D) ↦
      WithLp.toLp 2 fun i : Fin (2 * D) ↦ (augBasisMatrix q Atilde i j : ℝ)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  rw [sum_augCol_eq_augVec, ← augVec_zero D, augVec_inj] at hc
  have hz : ∀ l : Fin D, c ⟨l.val, by omega⟩ = 0 := fun l ↦ congrFun hc.1 l
  have hv : ∀ i : Fin D, c ⟨D + i.val, by omega⟩ = 0 := fun i ↦ by
    have hi := congrFun hc.2 i
    simp_rw [hz, mul_zero, Finset.sum_const_zero, zero_add] at hi
    exact (mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne q))
  intro j; by_cases hj : j.val < D
  · exact hz ⟨j.val, hj⟩
  · rw [show j = ⟨D + (j.val - D), by omega⟩ from Fin.ext (by dsimp; omega)]
    exact hv ⟨j.val - D, by omega⟩

/-- Real basis of `ℝ^{2D}` formed by columns of `augBasisMatrix q Atilde` when `q ≠ 0`. -/
noncomputable def augBasis {D : ℕ} (q : ℕ) [NeZero q] (Atilde : Matrix (Fin D) (Fin D) ℤ) :
    Module.Basis (Fin (2 * D)) ℝ (EuclideanSpace ℝ (Fin (2 * D))) :=
  basisOfLinearIndependentOfCardEqFinrank' _ (linearIndependent_augCol q Atilde) (by simp)
private lemma augLattice_eq_span_basis {D : ℕ} (q : ℕ) [NeZero q]
    (Atilde : Matrix (Fin D) (Fin D) ℤ) :
    augLattice q Atilde = Submodule.span ℤ (Set.range (augBasis q Atilde)) := by
  rw [augLattice_def, augBasis, coe_basisOfLinearIndependentOfCardEqFinrank']
/-- When `q ≠ 0`, `augLattice q Atilde` carries the discrete subspace topology. -/
theorem discreteTopology_augLattice {D : ℕ} (q : ℕ) [NeZero q]
    (Atilde : Matrix (Fin D) (Fin D) ℤ) : DiscreteTopology (augLattice q Atilde) := by
  rw [augLattice_eq_span_basis]; infer_instance
instance instDiscreteTopologyAugLattice {D : ℕ} (q : ℕ) [NeZero q]
    (Atilde : Matrix (Fin D) (Fin D) ℤ) : DiscreteTopology (augLattice q Atilde) :=
  discreteTopology_augLattice q Atilde
/-- When `q ≠ 0`, `augLattice q Atilde` is a full-rank `ℤ`-lattice in `ℝ^{2D}`. -/
theorem isZLattice_augLattice {D : ℕ} (q : ℕ) [NeZero q] (Atilde : Matrix (Fin D) (Fin D) ℤ) :
    IsZLattice ℝ (augLattice q Atilde) where
  span_top := by rw [augLattice_eq_span_basis]; exact ZSpan.span_top _
instance instIsZLatticeAugLattice {D : ℕ} (q : ℕ) [NeZero q]
    (Atilde : Matrix (Fin D) (Fin D) ℤ) : IsZLattice ℝ (augLattice q Atilde) :=
  isZLattice_augLattice q Atilde

end AugmentedLattice

/-! ### Proposition 7.1 (Planted nearby point) and minimization -/

section PlantedPoint

/-- Squared Euclidean key norm `S_t = ‖s‖₂² + ‖e‖₂²` in `ℕ` (`\eqref{eq:planted}`). -/
@[expose] noncomputable def keySqNorm (k n : ℕ) (hn : 1 ≤ n)
    (s e : Fin k → NegacyclicIntRing n) : ℕ :=
  (∑ idx : Fin (k * n), (vecIntCoeff k n hn s idx).natAbs ^ 2) +
    (∑ idx : Fin (k * n), (vecIntCoeff k n hn e idx).natAbs ^ 2)
theorem keySqNorm_def (k n : ℕ) (hn : 1 ≤ n) (s e : Fin k → NegacyclicIntRing n) :
    keySqNorm k n hn s e = (∑ idx : Fin (k * n), (vecIntCoeff k n hn s idx).natAbs ^ 2) +
      (∑ idx : Fin (k * n), (vecIntCoeff k n hn e idx).natAbs ^ 2) := rfl

/-- Public target vector `y_t = (0, \bar b_t) ∈ ℝ^{2kn}` (`\eqref{eq:auglattice}`). -/
@[expose] noncomputable def targetPoint (k n : ℕ) (hn : 1 ≤ n)
    (b_int : Fin k → NegacyclicIntRing n) : EuclideanSpace ℝ (Fin (2 * (k * n))) :=
  augVec 0 (fun idx ↦ (vecIntCoeff k n hn b_int idx : ℝ))
theorem targetPoint_def (k n : ℕ) (hn : 1 ≤ n) (b_int : Fin k → NegacyclicIntRing n) :
    targetPoint k n hn b_int = augVec 0 (fun idx ↦ (vecIntCoeff k n hn b_int idx : ℝ)) := rfl
@[simp] theorem targetPoint_apply (k n : ℕ) (hn : 1 ≤ n) (b_int : Fin k → NegacyclicIntRing n)
    (i : Fin (2 * (k * n))) : targetPoint k n hn b_int i =
      augVec 0 (fun idx ↦ (vecIntCoeff k n hn b_int idx : ℝ)) i := rfl

/-- Planted lattice point `y_t^* = (\bar s_t, \bar b_t - \bar e_t) ∈ ℝ^{2kn}` (Prop 7.1). -/
@[expose] noncomputable def plantedPoint (k n : ℕ) (hn : 1 ≤ n)
    (s_int e_int b_int : Fin k → NegacyclicIntRing n) : EuclideanSpace ℝ (Fin (2 * (k * n))) :=
  augVec (fun idx ↦ (vecIntCoeff k n hn s_int idx : ℝ))
    (fun idx ↦ ((vecIntCoeff k n hn b_int idx - vecIntCoeff k n hn e_int idx : ℤ) : ℝ))
theorem plantedPoint_def (k n : ℕ) (hn : 1 ≤ n)
    (s_int e_int b_int : Fin k → NegacyclicIntRing n) :
    plantedPoint k n hn s_int e_int b_int = augVec (fun idx ↦ (vecIntCoeff k n hn s_int idx : ℝ))
      (fun idx ↦ ((vecIntCoeff k n hn b_int idx - vecIntCoeff k n hn e_int idx : ℤ) : ℝ)) := rfl
@[simp] theorem plantedPoint_apply (k n : ℕ) (hn : 1 ≤ n)
    (s_int e_int b_int : Fin k → NegacyclicIntRing n) (i : Fin (2 * (k * n))) :
    plantedPoint k n hn s_int e_int b_int i = augVec (fun idx ↦ (vecIntCoeff k n hn s_int idx : ℝ))
      (fun idx ↦ ((vecIntCoeff k n hn b_int idx - vecIntCoeff k n hn e_int idx : ℤ) : ℝ)) i := rfl

/-- Proposition 7.1 (`\label{prop:planted}`, membership): `plantedPoint ∈ augLattice q Atilde`. -/
theorem plantedPoint_mem_augLattice {q k n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin k) (Fin k) (NegacyclicRing q n)}
    {Atilde : Matrix (Fin (k * n)) (Fin (k * n)) ℤ} (hA : IsIntMatrixLift q k n hn A Atilde)
    {s_int e_int b_int : Fin k → NegacyclicIntRing n}
    (hkey : redModqVec q n b_int = A *ᵥ redModqVec q n s_int + redModqVec q n e_int) :
    plantedPoint k n hn s_int e_int b_int ∈ augLattice q Atilde := by
  obtain ⟨v, hv⟩ := exists_intLift_key_rel hn hA hkey
  rw [plantedPoint_def, mem_augLattice_iff]
  exact ⟨vecIntCoeff k n hn s_int, v,
    by congr 1; ext idx; exact congrArg (Int.cast (R := ℝ)) (congrFun hv idx)⟩

/-- Proposition 7.1 (`\eqref{eq:planted}`): `‖y_t - y_t^*‖₂² = S_t`. -/
theorem norm_sq_target_sub_plantedPoint (k n : ℕ) (hn : 1 ≤ n)
    (s_int e_int b_int : Fin k → NegacyclicIntRing n) :
    ‖targetPoint k n hn b_int - plantedPoint k n hn s_int e_int b_int‖ ^ 2 =
      (keySqNorm k n hn s_int e_int : ℝ) := by
  rw [targetPoint_def, plantedPoint_def, ← augVec_sub, norm_sq_augVec, keySqNorm_def]
  push_cast; congr 1 <;> refine Finset.sum_congr rfl fun idx _ ↦ ?_
  · simp only [Pi.sub_apply, Pi.zero_apply, zero_sub, neg_sq]
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  · simp only [Pi.sub_apply, sub_sub_cancel]
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]

/-- Proposition 7.1 (`\label{prop:planted}`, uniqueness): if `√S_t < λ₁(Λ_A) / 2`, then
`y_t^*` is the unique closest point in `Λ_A` to `y_t`. -/
theorem plantedPoint_unique_closest {q k n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin k) (Fin k) (NegacyclicRing q n)}
    {Atilde : Matrix (Fin (k * n)) (Fin (k * n)) ℤ} (hA : IsIntMatrixLift q k n hn A Atilde)
    {s_int e_int b_int : Fin k → NegacyclicIntRing n}
    (hkey : redModqVec q n b_int = A *ᵥ redModqVec q n s_int + redModqVec q n e_int)
    (hlt : Real.sqrt (keySqNorm k n hn s_int e_int : ℝ) <
      EuclideanLattice.shortestVector (augLattice q Atilde) / 2)
    {y' : EuclideanSpace ℝ (Fin (2 * (k * n)))} (hy' : y' ∈ augLattice q Atilde)
    (hne : y' ≠ plantedPoint k n hn s_int e_int b_int) :
    ‖targetPoint k n hn b_int - plantedPoint k n hn s_int e_int b_int‖ <
      ‖targetPoint k n hn b_int - y'‖ := by
  let y_t := targetPoint k n hn b_int
  let y_star := plantedPoint k n hn s_int e_int b_int
  have hlam : EuclideanLattice.shortestVector (augLattice q Atilde) ≤ ‖y_star - y'‖ :=
    EuclideanLattice.shortestVector_le_norm
      ((augLattice q Atilde).sub_mem (plantedPoint_mem_augLattice hn hA hkey) hy')
      (sub_ne_zero.mpr hne.symm)
  have hnorm : ‖y_t - y_star‖ = Real.sqrt (keySqNorm k n hn s_int e_int : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg (y_t - y_star)), norm_sq_target_sub_plantedPoint]
  have htri : ‖y_star - y'‖ ≤ ‖y_t - y_star‖ + ‖y_t - y'‖ := by
    calc ‖y_star - y'‖ = ‖(y_t - y') - (y_t - y_star)‖ := congrArg norm (by abel)
      _ ≤ ‖y_t - y'‖ + ‖y_t - y_star‖ := norm_sub_le _ _
      _ = ‖y_t - y_star‖ + ‖y_t - y'‖ := add_comm _ _
  linarith

/-- Minimization objective `\eqref{eq:minprob}`:
`‖(0, \bar b) - (z, Atilde z + q v)‖₂² = ‖z‖₂² + ‖\bar b - Atilde z - q v‖₂²`. -/
theorem minimization_objective_eq {D : ℕ} (q : ℕ) (Atilde : Matrix (Fin D) (Fin D) ℤ)
    (b_bar z v : Fin D → ℤ) :
    ‖augVec (0 : Fin D → ℝ) (fun i ↦ (b_bar i : ℝ)) -
        augVec (fun i ↦ (z i : ℝ)) (fun i ↦ ((Atilde *ᵥ z + (q : ℤ) • v) i : ℝ))‖ ^ 2 =
      (∑ i : Fin D, (z i : ℝ) ^ 2) +
        (∑ i : Fin D, ((b_bar i - (Atilde *ᵥ z + (q : ℤ) • v) i : ℤ) : ℝ) ^ 2) := by
  rw [← augVec_sub, norm_sq_augVec]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> simp [Pi.sub_apply]

end PlantedPoint

/-! ### Why the secret norm cannot be discarded (Section 7.2) -/

section SecretNormNecessity

/-- Sec 7.2 (line 735): if `A` is invertible over `R_q` and `b = A s + e`, then `z := A⁻¹ b`
gives zero modular residual `A z = b` while `z = s + A⁻¹ e`. -/
theorem zero_residual_of_invertible {q k n : ℕ}
    {A : Matrix (Fin k) (Fin k) (NegacyclicRing q n)} [Invertible A]
    {s e b : Fin k → NegacyclicRing q n} (hb : b = A *ᵥ s + e) :
    A *ᵥ (A⁻¹ *ᵥ b) = b ∧ A⁻¹ *ᵥ b = s + A⁻¹ *ᵥ e :=
  ⟨by rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec],
   by rw [hb, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible,
     Matrix.one_mulVec]⟩

/-- Sec 7.2 (line 735): if `det Atilde (mod q)` is a unit in `ZMod q`, then
`Atilde ℤ^D + q ℤ^D = ℤ^D`, so the unaugmented image lattice contains every `b_bar`. -/
theorem unaugmented_image_eq_top_of_isUnit_det {D : ℕ} (q : ℕ)
    {Atilde : Matrix (Fin D) (Fin D) ℤ}
    (hdet : IsUnit (Atilde.map (Int.castRingHom (ZMod q))).det) (b_bar : Fin D → ℤ) :
    ∃ z v : Fin D → ℤ, Atilde *ᵥ z + (q : ℤ) • v = b_bar := by
  let A_mod : Matrix (Fin D) (Fin D) (ZMod q) := Atilde.map (Int.castRingHom (ZMod q))
  let y_mod : Fin D → ZMod q := A_mod⁻¹ *ᵥ fun i ↦ (b_bar i : ZMod q)
  choose z hz using fun i : Fin D ↦ ZMod.intCast_surjective (y_mod i)
  have hmod : ∀ i : Fin D, ((b_bar i - (Atilde *ᵥ z) i : ℤ) : ZMod q) = 0 := fun i ↦ by
    have hmul : A_mod *ᵥ y_mod = fun j ↦ (b_bar j : ZMod q) := by
      dsimp only [y_mod]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A_mod hdet, Matrix.one_mulVec]
    have hAtilde : ((Atilde *ᵥ z) i : ZMod q) = (A_mod *ᵥ y_mod) i := by
      simp only [A_mod, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
        Int.cast_sum, Int.cast_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hz j]
    rw [Int.cast_sub, hAtilde, hmul, sub_self]
  choose v hv using fun i : Fin D ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp (hmod i)
  exact ⟨z, v, funext fun i ↦ by rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hv i]⟩

end SecretNormNecessity

/-! ### Non-vacuity witness at default Z-Sigil parameters (`q = 3329`, `k = 3`, `n = 256`) -/

section NonVacuity

private lemma augLattice_hundred_mul_one_shortest_ge {D : ℕ}
    (y : EuclideanSpace ℝ (Fin (2 * D)))
    (hy : y ∈ augLattice 3329 ((100 : ℤ) • (1 : Matrix (Fin D) (Fin D) ℤ))) (hy0 : y ≠ 0) :
    (16 : ℝ) ≤ ‖y‖ := by
  classical
  obtain ⟨z, v, rfl⟩ := (mem_augLattice_iff 3329 _ y).mp hy
  have hcoord : ∀ i : Fin D,
      (((100 : ℤ) • (1 : Matrix (Fin D) (Fin D) ℤ)) *ᵥ z + ((3329 : ℕ) : ℤ) • v) i =
        100 * z i + 3329 * v i := fun i ↦ by simp
  have hne : ∃ i : Fin D, z i ≠ 0 ∨ v i ≠ 0 := by
    by_contra! h; apply hy0; rw [← augVec_zero D, augVec_inj]
    exact ⟨funext fun i ↦ by simp [(h i).1], funext fun i ↦ by
      rw [hcoord i, (h i).1, (h i).2]; simp⟩
  obtain ⟨i₀, hi₀⟩ := hne
  by_cases h16 : (16 : ℤ) ≤ |z i₀|
  · have hle := PiLp.norm_apply_le (augVec (fun i ↦ (z i : ℝ)) (fun i ↦
      ((((100 : ℤ) • (1 : Matrix (Fin D) (Fin D) ℤ)) *ᵥ z + ((3329 : ℕ) : ℤ) • v) i : ℝ)))
      ⟨i₀.val, by omega⟩
    rw [augVec_apply_left, Real.norm_eq_abs] at hle; exact le_trans (by exact_mod_cast h16) hle
  · have hr : (16 : ℤ) ≤ |100 * z i₀ + 3329 * v i₀| := by
      by_cases hvi : v i₀ = 0
      · have hz1 : (1 : ℤ) ≤ |z i₀| := Int.one_le_abs (hi₀.resolve_right (not_not.mpr hvi))
        rw [hvi, mul_zero, add_zero, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 100)]; linarith
      · have hv1 : (1 : ℤ) ≤ |v i₀| := Int.one_le_abs hvi
        have h1 : (3329 : ℤ) ≤ |3329 * v i₀| := by
          rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 3329)]; nlinarith
        have h2 : |100 * z i₀| ≤ 1500 := by
          rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 100)]; linarith
        have h3 := abs_sub_abs_le_abs_add (3329 * v i₀) (100 * z i₀)
        rw [add_comm] at h3; linarith
    have hle := PiLp.norm_apply_le (augVec (fun i ↦ (z i : ℝ)) (fun i ↦
      ((((100 : ℤ) • (1 : Matrix (Fin D) (Fin D) ℤ)) *ᵥ z + ((3329 : ℕ) : ℤ) • v) i : ℝ)))
      ⟨D + i₀.val, by omega⟩
    rw [augVec_apply_right, hcoord i₀, Real.norm_eq_abs] at hle
    exact le_trans (by exact_mod_cast hr) hle

private lemma keySqNorm_const_one_add_X (k n : ℕ) (hn2 : 2 ≤ n) :
    keySqNorm k n (by omega) (fun _ ↦ 1 + intMk n Polynomial.X) (fun _ ↦ 1) = 3 * k := by
  classical
  have hn : 1 ≤ n := by omega
  let z0 : Fin n := ⟨0, hn⟩; let z1 : Fin n := ⟨1, hn2⟩
  rw [keySqNorm_def, ← Equiv.sum_comp finProdFinEquiv, ← Equiv.sum_comp finProdFinEquiv,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hs : ∀ i : Fin k, (∑ j : Fin n, (vecIntCoeff k n hn (fun _ ↦ 1 + intMk n Polynomial.X)
      (finProdFinEquiv (i, j))).natAbs ^ 2) = 2 := fun i ↦ by
    have ht : ∀ j : Fin n, (vecIntCoeff k n hn (fun _ ↦ 1 + intMk n Polynomial.X)
        (finProdFinEquiv (i, j))).natAbs ^ 2 =
        (if j = z0 then 1 else 0) + (if j = z1 then 1 else 0) := fun j ↦ by
      simp only [vecIntCoeff_apply, Equiv.symm_apply_apply, intCoeffEquiv_add, Pi.add_apply,
        intCoeffEquiv_one, intCoeffEquiv_X n hn2, Fin.ext_iff]
      dsimp [z0, z1]
      by_cases h0 : j.val = 0 <;> by_cases h1 : j.val = 1
      · omega
      · simp [h0]
      · simp [h1]
      · simp [h0, h1]
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  have he : ∀ i : Fin k, (∑ j : Fin n, (vecIntCoeff k n hn (fun _ ↦ (1 : NegacyclicIntRing n))
      (finProdFinEquiv (i, j))).natAbs ^ 2) = 1 := fun i ↦ by
    have ht : ∀ j : Fin n, (vecIntCoeff k n hn (fun _ ↦ (1 : NegacyclicIntRing n))
        (finProdFinEquiv (i, j))).natAbs ^ 2 = if j = z0 then 1 else 0 := fun j ↦ by
      simp only [vecIntCoeff_apply, Equiv.symm_apply_apply, intCoeffEquiv_one, Fin.ext_iff]
      dsimp [z0]; split_ifs <;> rfl
    simp_rw [ht, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ z0)]
  simp_rw [hs, he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega

/-- Non-vacuity witness at default Z-Sigil parameters (`q = 3329`, `k = 3`, `n = 256`, `D = 768`):
exhibits `s_int ≠ 0`, `e_int ≠ 0`, integer lift `Atilde = 100 • I`, full-rank `IsZLattice`,
`0 < shortestVector`, `√S_t = 3 < 8 ≤ shortestVector / 2`, unique closest point, and unit
determinant modulo `q`. -/
theorem witness_defaultParams_planted_unique :
    let q : ℕ := 3329
    let k : ℕ := 3
    let n : ℕ := 256
    let hn : 1 ≤ n := by decide
    let A_int : Matrix (Fin k) (Fin k) (NegacyclicIntRing n) := (100 : ℤ) • 1
    let A : Matrix (Fin k) (Fin k) (NegacyclicRing q n) := redModqMat q n A_int
    let Atilde : Matrix (Fin (k * n)) (Fin (k * n)) ℤ := (100 : ℤ) • 1
    let s_int : Fin k → NegacyclicIntRing n := fun _ ↦ 1 + intMk n Polynomial.X
    let e_int : Fin k → NegacyclicIntRing n := fun _ ↦ 1
    let b_int : Fin k → NegacyclicIntRing n := A_int *ᵥ s_int + e_int
    s_int ≠ 0 ∧ e_int ≠ 0 ∧ IsIntMatrixLift q k n hn A Atilde ∧
      redModqVec q n b_int = A *ᵥ redModqVec q n s_int + redModqVec q n e_int ∧
      IsZLattice ℝ (augLattice q Atilde) ∧
      0 < EuclideanLattice.shortestVector (augLattice q Atilde) ∧
      keySqNorm k n hn s_int e_int = 9 ∧
      Real.sqrt (keySqNorm k n hn s_int e_int : ℝ) <
        EuclideanLattice.shortestVector (augLattice q Atilde) / 2 ∧
      (∀ y' ∈ augLattice q Atilde, y' ≠ plantedPoint k n hn s_int e_int b_int →
        ‖targetPoint k n hn b_int - plantedPoint k n hn s_int e_int b_int‖ <
          ‖targetPoint k n hn b_int - y'‖) ∧
      IsUnit (Atilde.map (Int.castRingHom (ZMod q))).det := by
  classical
  intro q k n hn A_int A Atilde s_int e_int b_int
  have hs0 : s_int ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f : Fin k → NegacyclicIntRing n ↦
      intCoeffEquiv n hn (f ⟨0, by decide⟩) ⟨0, hn⟩) h
    simp only [s_int, Pi.zero_apply, intCoeffEquiv_add, Pi.add_apply, intCoeffEquiv_zero,
      intCoeffEquiv_one, intCoeffEquiv_X n (by decide : 2 ≤ n)] at h0; norm_num at h0
  have he0 : e_int ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f : Fin k → NegacyclicIntRing n ↦
      intCoeffEquiv n hn (f ⟨0, by decide⟩) ⟨0, hn⟩) h
    simp only [e_int, Pi.zero_apply, intCoeffEquiv_zero, intCoeffEquiv_one] at h0; norm_num at h0
  have hlift : IsIntMatrixLift q k n hn A Atilde := by
    have hcoeff : coeffMatrixLift k n hn A_int = Atilde :=
      coeffMatrixLift_intCast_smul_one k n hn 100
    simpa [hcoeff] using isIntMatrixLift_coeffMatrixLift hn (A := A) (A_int := A_int) rfl
  have hkey : redModqVec q n b_int = A *ᵥ redModqVec q n s_int + redModqVec q n e_int := by
    simp [b_int, A]
  have hlam : (16 : ℝ) ≤ EuclideanLattice.shortestVector (augLattice q Atilde) :=
    (EuclideanLattice.le_shortestVector_iff (by decide)).mpr fun y hy hy0 ↦
      augLattice_hundred_mul_one_shortest_ge y hy hy0
  have hsq : keySqNorm k n hn s_int e_int = 9 := keySqNorm_const_one_add_X k n (by decide)
  have hlt : Real.sqrt (keySqNorm k n hn s_int e_int : ℝ) <
      EuclideanLattice.shortestVector (augLattice q Atilde) / 2 := by
    rw [hsq, show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; linarith
  have hdet : IsUnit (Atilde.map (Int.castRingHom (ZMod q))).det := by
    have hmap : Atilde.map (Int.castRingHom (ZMod q)) =
        (100 : ZMod q) • (1 : Matrix (Fin (k * n)) (Fin (k * n)) (ZMod q)) := by
      ext i j; dsimp [Atilde]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [hmap, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    exact (ZMod.isUnit_iff_coprime 100 q).mpr (by decide) |>.pow (k * n)
  exact ⟨hs0, he0, hlift, hkey, isZLattice_augLattice q Atilde,
    EuclideanLattice.shortestVector_pos (augLattice q Atilde) (by decide), hsq, hlt,
    fun y' hy' hne ↦ plantedPoint_unique_closest hn hlift hkey hlt hy' hne, hdet⟩

end NonVacuity

end Papers.arxiv_2609_38668
