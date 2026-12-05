module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Dannemüller, Tim Netzer, "Operator
   Systems in Duality", arXiv:2608.16395, https://arxiv.org/abs/2608.16395. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16395.FiniteDimDuality
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.StarSubalgebra
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Tracial `C^*`-Algebraic Dual Operator Systems

Formalization of Section 3.3 (Theorem 3.2 `\label{thm:trace}`, `duality.tex` lines 486–565) from
Markus Dannemüller and Tim Netzer, *Operator Systems in Duality* (`arXiv:2608.16395`), building on
`Papers.arxiv_2608_16395.FiniteDimDuality`:
- `Papers.arxiv_2608_16395.saRe`, `Papers.arxiv_2608_16395.saIm`,
  `Papers.arxiv_2608_16395.herSpaceEquivSelfAdjointMatrix`,
  `Papers.arxiv_2608_16395.cstarOpSys`: operator system structure on `selfAdjoint A`.
- `Papers.arxiv_2608_16395.IsFaithfulTracialState`, `Papers.arxiv_2608_16395.tracialPairing`,
  `Papers.arxiv_2608_16395.operatorSystemDuality_cstarAlgebra_self`: Theorem 3.2.
- `Papers.arxiv_2608_16395.operatorSystemDuality_matrixContinuous_self`,
  `Papers.arxiv_2608_16395.reducedGroupCStar`,
  `Papers.arxiv_2608_16395.operatorSystemDuality_reducedGroupCStar_self`,
  `Papers.arxiv_2608_16395.irrationalRotationCStar`,
  `Papers.arxiv_2608_16395.operatorSystemDuality_irrationalRotationCStar_self`: tracial
  `C^*`-algebra examples.

## Source correspondence

- `duality.tex`, Section 3.3 (`\label{thm:trace}`, lines 486–565).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder ENNReal InnerProductSpace Matrix Topology
open Filter Function MeasureTheory Set TensorProduct

namespace Papers.arxiv_2608_16395


section CStarAlgebraDuality

/-- Real part `(1 / 2) • (x + star x)` of an element of a complex `*`-algebra as a self-adjoint
element. -/
def saRe {A : Type*} [Ring A] [StarRing A] [Module ℝ A] [StarModule ℝ A]
    (x : A) : selfAdjoint A :=
  ⟨(1 / 2 : ℝ) • (x + star x), by
    rw [selfAdjoint.mem_iff, star_smul, star_add, star_star, add_comm, star_trivial]⟩

/-- Imaginary part `(1 / 2) • (-I • x + I • star x)` of an element of a complex `*`-algebra as a
self-adjoint element. -/
def saIm {A : Type*} [Ring A] [StarRing A] [Module ℝ A] [StarModule ℝ A] [Module ℂ A]
    [StarModule ℂ A] (x : A) : selfAdjoint A :=
  ⟨(1 / 2 : ℝ) • (-Complex.I • x + Complex.I • star x), by
    rw [selfAdjoint.mem_iff, star_smul, star_add, star_smul, star_smul, star_neg, star_star,
      Complex.star_def, Complex.conj_I, neg_neg, add_comm, star_trivial]⟩

lemma saRe_add_I_smul_saIm {A : Type*} [Ring A] [StarRing A] [Module ℝ A] [StarModule ℝ A]
    [Module ℂ A] [StarModule ℂ A] [IsScalarTower ℝ ℂ A] (x : A) :
    (saRe x : A) + Complex.I • (saIm x : A) = x := by
  dsimp [saRe, saIm]
  have hhalf : ∀ y : A, (1 / 2 : ℝ) • y = (1 / 2 : ℂ) • y := fun y ↦ by
    rw [← algebraMap_smul ℂ (1 / 2 : ℝ)]; congr 1; norm_num
  rw [hhalf, hhalf]; simp only [smul_add, smul_smul]
  have h1 : Complex.I * ((1 / 2 : ℂ) * -Complex.I) = (1 / 2 : ℂ) := by
    calc Complex.I * ((1 / 2 : ℂ) * -Complex.I) = -(1 / 2 : ℂ) * (Complex.I * Complex.I) := by ring
      _ = (1 / 2 : ℂ) := by rw [Complex.I_mul_I]; ring
  have h2 : Complex.I * ((1 / 2 : ℂ) * Complex.I) = -(1 / 2 : ℂ) := by
    calc Complex.I * ((1 / 2 : ℂ) * Complex.I) = (1 / 2 : ℂ) * (Complex.I * Complex.I) := by ring
      _ = -(1 / 2 : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [h1, h2]; module

lemma saRe_sub_I_smul_saIm {A : Type*} [Ring A] [StarRing A] [Module ℝ A] [StarModule ℝ A]
    [Module ℂ A] [StarModule ℂ A] [IsScalarTower ℝ ℂ A] (x : A) :
    (saRe x : A) - Complex.I • (saIm x : A) = star x := by
  simpa [star_add, star_smul, Complex.star_def, Complex.conj_I, neg_smul,
    sub_eq_add_neg, (saRe x).2.star_eq, (saIm x).2.star_eq] using
    congrArg star (saRe_add_I_smul_saIm x)

/-- Symmetric matrix basis element `E_{ij} + E_{ji}` in `HerMat m`. -/
def symMatPlus (m : ℕ) (i j : Fin m) : HerMat m :=
  ⟨Matrix.of fun r s ↦
    (if r = i ∧ s = j then (1 : ℂ) else 0) + (if r = j ∧ s = i then 1 else 0), by
    rw [selfAdjoint.mem_iff]; ext r s
    simp only [Matrix.star_apply, Matrix.of_apply, star_add, apply_ite star, star_one, star_zero]
    rw [add_comm]; congr 1 <;> exact if_congr and_comm rfl rfl⟩

theorem symMatPlus_coe (m : ℕ) (i j : Fin m) :
    ((symMatPlus m i j : HerMat m) : Matrix (Fin m) (Fin m) ℂ) =
      Matrix.of fun r s ↦
        (if r = i ∧ s = j then (1 : ℂ) else 0) + (if r = j ∧ s = i then 1 else 0) := rfl

/-- Skew-symmetric imaginary matrix basis element `i E_{ij} - i E_{ji}` in `HerMat m`. -/
def symMatMinus (m : ℕ) (i j : Fin m) : HerMat m :=
  ⟨Matrix.of fun r s ↦
    (if r = i ∧ s = j then Complex.I else 0) + (if r = j ∧ s = i then -Complex.I else 0), by
    rw [selfAdjoint.mem_iff]; ext r s
    simp only [Matrix.star_apply, Matrix.of_apply, star_add, apply_ite star, Complex.star_def,
      Complex.conj_I, star_neg, neg_neg, star_zero]
    rw [add_comm]; congr 1 <;> exact if_congr and_comm rfl rfl⟩

theorem symMatMinus_coe (m : ℕ) (i j : Fin m) :
    ((symMatMinus m i j : HerMat m) : Matrix (Fin m) (Fin m) ℂ) =
      Matrix.of fun r s ↦
        (if r = i ∧ s = j then Complex.I else 0) +
          (if r = j ∧ s = i then -Complex.I else 0) := rfl

private lemma sum_ite_pair_eq {M : Type*} [AddCommMonoid M] {m : ℕ} (r s : Fin m)
    (f : Fin m → Fin m → M) :
    (∑ i : Fin m, ∑ j : Fin m, if r = i ∧ s = j then f i j else 0) = f r s := by
  rw [Finset.sum_eq_single r
    (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ hi h.1.symm)
    (fun h ↦ absurd (Finset.mem_univ r) h),
    Finset.sum_eq_single s (fun j _ hj ↦ ite_eq_right fun h ↦ hj h.2.symm)
    (fun h ↦ absurd (Finset.mem_univ s) h), ite_eq_left ⟨rfl, rfl⟩]

private lemma sum_ite_pair_swap_eq {M : Type*} [AddCommMonoid M] {m : ℕ} (r s : Fin m)
    (f : Fin m → Fin m → M) :
    (∑ i : Fin m, ∑ j : Fin m, if r = j ∧ s = i then f i j else 0) = f s r := by
  rw [Finset.sum_comm]; exact sum_ite_pair_eq r s fun y x ↦ f x y

/-- Canonical `ℝ`-linear isomorphism identifying `HerSpace m (selfAdjoint A)` with
`selfAdjoint (CStarMatrix (Fin m) (Fin m) A)` (Section 3.3, lines 502–503). -/
def herSpaceEquivSelfAdjointMatrix (m : ℕ) (A : Type*) [CStarAlgebra A] :
    HerSpace m (selfAdjoint A) ≃ₗ[ℝ] selfAdjoint (CStarMatrix (Fin m) (Fin m) A) :=
  let toMat : HerSpace m (selfAdjoint A) →ₗ[ℝ] selfAdjoint (CStarMatrix (Fin m) (Fin m) A) :=
    TensorProduct.lift
      { toFun := fun M ↦
          { toFun := fun a ↦
              ⟨CStarMatrix.ofMatrix (Matrix.of fun i j ↦
                  ((M : Matrix (Fin m) (Fin m) ℂ) i j) • (a : A)), by
                rw [selfAdjoint.mem_iff]; ext i j
                simp only [CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
                  star_smul, a.2.star_eq]
                have hM : star ((M : Matrix (Fin m) (Fin m) ℂ) j i) =
                    (M : Matrix (Fin m) (Fin m) ℂ) i j := by
                  simpa [Matrix.star_apply] using congrFun (congrFun M.2.star_eq i) j
                rw [hM]⟩
            map_add' := fun _ _ ↦ Subtype.ext <| by
              ext i j; simp [CStarMatrix.ofMatrix_apply, Matrix.of_apply, smul_add]
            map_smul' := fun r a ↦ Subtype.ext <| by
              ext i j; simp only [selfAdjoint.val_smul, CStarMatrix.ofMatrix_apply,
                Matrix.of_apply, CStarMatrix.smul_apply, RingHom.id_apply]
              rw [← algebraMap_smul ℂ r (a : A), smul_smul,
                ← algebraMap_smul ℂ r (((M : Matrix (Fin m) (Fin m) ℂ) i j) • (a : A)),
                smul_smul, mul_comm] }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext <| by
          ext i j; simp [CStarMatrix.ofMatrix_apply, Matrix.of_apply, add_smul]
        map_smul' := fun r M ↦ LinearMap.ext fun a ↦ Subtype.ext <| by
          ext i j; simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
            selfAdjoint.val_smul, Matrix.smul_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
            CStarMatrix.smul_apply, RingHom.id_apply]
          rw [← algebraMap_smul ℂ r ((M : Matrix (Fin m) (Fin m) ℂ) i j),
            ← algebraMap_smul ℂ r (((M : Matrix (Fin m) (Fin m) ℂ) i j) • (a : A)),
            smul_eq_mul, smul_smul] }
  let fromMat : selfAdjoint (CStarMatrix (Fin m) (Fin m) A) →ₗ[ℝ] HerSpace m (selfAdjoint A) :=
    { toFun := fun X ↦ ∑ i : Fin m, ∑ j : Fin m, (1 / 2 : ℝ) •
          (symMatPlus m i j ⊗ₜ[ℝ] saRe ((X : CStarMatrix (Fin m) (Fin m) A) i j) +
           symMatMinus m i j ⊗ₜ[ℝ] saIm ((X : CStarMatrix (Fin m) (Fin m) A) i j))
      map_add' := fun _ _ ↦ by
        simp only [AddSubgroup.coe_add, CStarMatrix.add_apply]
        have hre : ∀ x y : A, saRe (x + y) = saRe x + saRe y := fun x y ↦ Subtype.ext <| by
          dsimp [saRe]; simp only [star_add, smul_add]; abel
        have him : ∀ x y : A, saIm (x + y) = saIm x + saIm y := fun x y ↦ Subtype.ext <| by
          dsimp [saIm]; simp only [star_add, smul_add]; abel
        simp_rw [hre, him, TensorProduct.tmul_add, smul_add, Finset.sum_add_distrib]; abel
      map_smul' := fun r X ↦ by
        simp only [selfAdjoint.val_smul, CStarMatrix.smul_apply, RingHom.id_apply]
        have hre : ∀ x : A, saRe (r • x) = r • saRe x := fun x ↦ Subtype.ext <| by
          dsimp [saRe]; simp only [star_smul, star_trivial, smul_add, smul_smul, mul_comm]
        have him : ∀ x : A, saIm (r • x) = r • saIm x := fun x ↦ Subtype.ext <| by
          dsimp [saIm]; simp only [star_smul, star_trivial]
          rw [smul_comm (-Complex.I) r x, smul_comm Complex.I r (star x), ← smul_add,
            smul_comm (1 / 2 : ℝ) r]
        have hterm : ∀ i j : Fin m,
            (1 / 2 : ℝ) • (symMatPlus m i j ⊗ₜ[ℝ] saRe (r • (X : CStarMatrix (Fin m) (Fin m) A) i
              j) +
              symMatMinus m i j ⊗ₜ[ℝ] saIm (r • (X : CStarMatrix (Fin m) (Fin m) A) i j)) =
            r • ((1 / 2 : ℝ) • (symMatPlus m i j ⊗ₜ[ℝ] saRe ((X : CStarMatrix (Fin m) (Fin m) A) i
              j) +
              symMatMinus m i j ⊗ₜ[ℝ] saIm ((X : CStarMatrix (Fin m) (Fin m) A) i j))) := fun i j ↦
                by
          rw [hre, him, TensorProduct.tmul_smul, TensorProduct.tmul_smul, ← smul_add, smul_smul,
            smul_smul, mul_comm (1 / 2 : ℝ) r]
        simp_rw [hterm, ← Finset.smul_sum] }
  have hright : ∀ X : selfAdjoint (CStarMatrix (Fin m) (Fin m) A), toMat (fromMat X) = X := by
    intro X; apply Subtype.ext; ext r s
    have hcoe_sum : ∀ f : Fin m → selfAdjoint (CStarMatrix (Fin m) (Fin m) A),
        ((∑ k : Fin m, f k : selfAdjoint (CStarMatrix (Fin m) (Fin m) A)) :
          CStarMatrix (Fin m) (Fin m) A) r s =
          ∑ k : Fin m, ((f k : selfAdjoint (CStarMatrix (Fin m) (Fin m) A)) :
            CStarMatrix (Fin m) (Fin m) A) r s := by
      intro f; induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
      | empty => simp
      | cons a t ha ih => rw [Finset.sum_cons, AddSubgroup.coe_add, CStarMatrix.add_apply, ih,
        Finset.sum_cons]
    simp only [fromMat, toMat, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, map_add,
      TensorProduct.lift.tmul]
    rw [hcoe_sum]; simp_rw [hcoe_sum]
    simp only [selfAdjoint.val_smul, AddSubgroup.coe_add, CStarMatrix.smul_apply,
      CStarMatrix.add_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply, symMatPlus, symMatMinus]
    have hterm : ∀ i j : Fin m, (1 / 2 : ℝ) •
          (((if r = i ∧ s = j then (1 : ℂ) else 0) + (if r = j ∧ s = i then 1 else 0)) •
              (saRe ((X : CStarMatrix (Fin m) (Fin m) A) i j) : A) +
            ((if r = i ∧ s = j then Complex.I else 0) + (if r = j ∧ s = i then -Complex.I else 0)) •
              (saIm ((X : CStarMatrix (Fin m) (Fin m) A) i j) : A)) =
        (if r = i ∧ s = j then (1 / 2 : ℝ) • ((X : CStarMatrix (Fin m) (Fin m) A) i j) else 0) +
        (if r = j ∧ s = i then
          (1 / 2 : ℝ) • star ((X : CStarMatrix (Fin m) (Fin m) A) i j) else 0) := fun i j ↦ by
      split_ifs with h1 h2
      · simp [saRe]; module
      · simp only [add_zero, one_smul]; rw [saRe_add_I_smul_saIm]
      · simp only [zero_add, one_smul, zero_sub, neg_smul, ← sub_eq_add_neg]
        rw [saRe_sub_I_smul_saIm]
      · simp
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j]
    simp_rw [Finset.sum_add_distrib]; simp only [sum_ite_pair_eq, sum_ite_pair_swap_eq]
    have hX : star ((X : CStarMatrix (Fin m) (Fin m) A) s r) =
        (X : CStarMatrix (Fin m) (Fin m) A) r s := by
      simpa [CStarMatrix.star_apply] using congrFun (congrFun X.2.star_eq r) s
    rw [hX, ← add_smul]; norm_num
  have hleft : ∀ z : HerSpace m (selfAdjoint A), fromMat (toMat z) = z := by
    intro z; induction z using TensorProduct.inductionOn with
    | tmul M a =>
      have hre_sa : ∀ c : ℂ, saRe (c • (a : A)) = c.re • a := fun c ↦ Subtype.ext <| by
        dsimp [saRe]; rw [star_smul, a.2.star_eq, ← add_smul, Complex.star_def, Complex.add_conj,
          show (1 / 2 : ℝ) • ((2 * c.re : ℝ) : ℂ) • (a : A) = (c.re : ℂ) • (a : A) by
            rw [← algebraMap_smul ℂ (1 / 2 : ℝ) _, smul_smul]; congr 1; push_cast; ring]
        exact algebraMap_smul ℂ c.re (a : A)
      have him_sa : ∀ c : ℂ, saIm (c • (a : A)) = c.im • a := fun c ↦ Subtype.ext <| by
        dsimp [saIm]; rw [star_smul, a.2.star_eq, smul_smul, smul_smul, ← add_smul]
        have h1 : -Complex.I * c + Complex.I * star c = ((2 * c.im : ℝ) : ℂ) := by
          apply Complex.ext <;> simp; ring
        rw [h1, show (1 / 2 : ℝ) • ((2 * c.im : ℝ) : ℂ) • (a : A) = (c.im : ℂ) • (a : A) by
          rw [← algebraMap_smul ℂ (1 / 2 : ℝ) _, smul_smul]; congr 1; push_cast; ring]
        exact algebraMap_smul ℂ c.im (a : A)
      have hto : ∀ i j : Fin m, (toMat (M ⊗ₜ[ℝ] a) : CStarMatrix (Fin m) (Fin m) A) i j =
          (M : Matrix (Fin m) (Fin m) ℂ) i j • (a : A) := fun _ _ ↦ rfl
      simp only [fromMat, LinearMap.coe_mk, AddHom.coe_mk, hto, hre_sa, him_sa,
        TensorProduct.tmul_smul]
      have hterm_t : ∀ i j : Fin m,
          (1 / 2 : ℝ) • (((M : Matrix (Fin m) (Fin m) ℂ) i j).re • symMatPlus m i j ⊗ₜ[ℝ] a +
            ((M : Matrix (Fin m) (Fin m) ℂ) i j).im • symMatMinus m i j ⊗ₜ[ℝ] a) =
          ((1 / 2 : ℝ) • (((M : Matrix (Fin m) (Fin m) ℂ) i j).re • symMatPlus m i j +
            ((M : Matrix (Fin m) (Fin m) ℂ) i j).im • symMatMinus m i j)) ⊗ₜ[ℝ] a :=
        fun i j ↦ by
          rw [← TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.add_tmul]; rfl
      simp_rw [hterm_t, ← TensorProduct.sum_tmul]; congr 1; apply Subtype.ext; ext r s
      have hmat_sum : ∀ f : Fin m → HerMat m,
          ((∑ k : Fin m, f k : HerMat m) : Matrix (Fin m) (Fin m) ℂ) r s =
            ∑ k : Fin m, ((f k : HerMat m) : Matrix (Fin m) (Fin m) ℂ) r s := by
        intro f; induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
        | empty => simp
        | cons x s' hx ih => rw [Finset.sum_cons, AddSubgroup.coe_add, Matrix.add_apply, ih,
          Finset.sum_cons]
      rw [hmat_sum]; simp_rw [hmat_sum]
      simp only [selfAdjoint.val_smul, AddSubgroup.coe_add, Matrix.smul_apply, Matrix.add_apply,
        symMatPlus, symMatMinus, Matrix.of_apply]
      have hterm : ∀ i j : Fin m, (1 / 2 : ℝ) • (((M : Matrix (Fin m) (Fin m) ℂ) i j).re •
                ((if r = i ∧ s = j then (1 : ℂ) else 0) + (if r = j ∧ s = i then 1 else 0)) +
              ((M : Matrix (Fin m) (Fin m) ℂ) i j).im • ((if r = i ∧ s = j then Complex.I else 0) +
                  (if r = j ∧ s = i then -Complex.I else 0))) =
          (if r = i ∧ s = j then (1 / 2 : ℝ) • ((M : Matrix (Fin m) (Fin m) ℂ) i j) else 0) +
          (if r = j ∧ s = i then
            (1 / 2 : ℝ) • star ((M : Matrix (Fin m) (Fin m) ℂ) i j) else 0) := fun i j ↦ by
        split_ifs <;> apply Complex.ext <;> simp
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j]
      simp_rw [Finset.sum_add_distrib]; simp only [sum_ite_pair_eq, sum_ite_pair_swap_eq]
      have hM : star ((M : Matrix (Fin m) (Fin m) ℂ) s r) =
          (M : Matrix (Fin m) (Fin m) ℂ) r s := by
        simpa [Matrix.star_apply] using congrFun (congrFun M.2.star_eq r) s
      rw [hM, ← add_smul]; norm_num
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  { toFun := toMat, map_add' := toMat.map_add', map_smul' := toMat.map_smul',
    invFun := fromMat, left_inv := hleft, right_inv := hright }

@[simp, grind =] theorem herSpaceEquivSelfAdjointMatrix_tmul {m : ℕ} {A : Type*} [CStarAlgebra A]
    (M : HerMat m) (a : selfAdjoint A) (i j : Fin m) :
    ((herSpaceEquivSelfAdjointMatrix m A (M ⊗ₜ[ℝ] a) :
      selfAdjoint (CStarMatrix (Fin m) (Fin m) A)) : CStarMatrix (Fin m) (Fin m) A) i j =
      ((M : Matrix (Fin m) (Fin m) ℂ) i j) • (a : A) := rfl

@[simp, grind =] theorem herSpaceEquivSelfAdjointMatrix_herUnit_one {m : ℕ} {A : Type*}
    [CStarAlgebra A] :
    herSpaceEquivSelfAdjointMatrix m A (herUnit m ⟨1, IsSelfAdjoint.one A⟩) = 1 := by
  apply Subtype.ext; ext i j
  simp only [herUnit_def, herSpaceEquivSelfAdjointMatrix_tmul, selfAdjoint.val_one,
    Matrix.one_apply, CStarMatrix.one_apply]
  split_ifs <;> simp

theorem herSpaceEquivSelfAdjointMatrix_conjHerSpace {m n : ℕ} {A : Type*} [CStarAlgebra A]
    (x : Matrix (Fin m) (Fin n) ℂ) (z : HerSpace m (selfAdjoint A)) (i j : Fin n) :
    ((herSpaceEquivSelfAdjointMatrix n A (conjHerSpace (selfAdjoint A) x z) :
      selfAdjoint (CStarMatrix (Fin n) (Fin n) A)) : CStarMatrix (Fin n) (Fin n) A) i j =
      ∑ k : Fin m, ∑ l : Fin m, (star (x k i) * x l j) • (((herSpaceEquivSelfAdjointMatrix m A z :
          selfAdjoint (CStarMatrix (Fin m) (Fin m) A)) : CStarMatrix (Fin m) (Fin m) A) k l) := by
  induction z using TensorProduct.inductionOn with
  | tmul M a =>
    simp only [conjHerSpace_tmul, herSpaceEquivSelfAdjointMatrix_tmul, coe_conjHerMat,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1; ring
  | add _ _ hz₁ hz₂ =>
    simp only [map_add, AddSubgroup.coe_add, CStarMatrix.add_apply, hz₁, hz₂, smul_add,
      Finset.sum_add_distrib]

attribute [irreducible] herSpaceEquivSelfAdjointMatrix

/-- The canonical `OperatorSystem` on `selfAdjoint A` for a unital `C^*`-algebra `A`
(Section 3.3, lines 493–503). -/
def cstarOpSys (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    OperatorSystem (selfAdjoint A) where
  cone m :=
    { carrier := {z | (0 : CStarMatrix (Fin m) (Fin m) A) ≤
        (herSpaceEquivSelfAdjointMatrix m A z : CStarMatrix (Fin m) (Fin m) A)}
      zero_mem' := by simp
      add_mem' {x y} hx hy := by
        change (0 : CStarMatrix (Fin m) (Fin m) A) ≤ _ at hx hy ⊢
        rw [map_add, AddSubgroup.coe_add]; exact add_nonneg hx hy
      smul_mem' c {x} hx := by
        change (0 : CStarMatrix (Fin m) (Fin m) A) ≤
          (herSpaceEquivSelfAdjointMatrix m A ((c : ℝ) • x) : CStarMatrix (Fin m) (Fin m) A)
        rw [map_smul, selfAdjoint.val_smul]; exact smul_nonneg c.2 hx }
  unit := ⟨1, IsSelfAdjoint.one A⟩
  aous m :=
    let Φ := herSpaceEquivSelfAdjointMatrix m A
    { cone :=
        { carrier := {z | (0 : CStarMatrix (Fin m) (Fin m) A) ≤ (Φ z : CStarMatrix _ _ A)}
          zero_mem' := by simp
          add_mem' {x y} hx hy := by
            change (0 : CStarMatrix (Fin m) (Fin m) A) ≤ _ at hx hy ⊢
            rw [map_add, AddSubgroup.coe_add]; exact add_nonneg hx hy
          smul_mem' c {x} hx := by
            change (0 : CStarMatrix (Fin m) (Fin m) A) ≤ (Φ ((c : ℝ) • x) : CStarMatrix _ _ A)
            rw [map_smul, selfAdjoint.val_smul]; exact smul_nonneg c.2 hx }
      unit := herUnit m ⟨1, IsSelfAdjoint.one A⟩
      unit_mem := by
        change (0 : CStarMatrix (Fin m) (Fin m) A) ≤ _
        rw [herSpaceEquivSelfAdjointMatrix_herUnit_one]; exact zero_le_one
      salient x hx hnegx := by
        apply Φ.injective; apply Subtype.ext; rw [map_zero, ZeroMemClass.coe_zero]
        exact le_antisymm (neg_nonneg.mp (by simpa using hnegx)) hx
      orderUnit x := by
        refine ⟨‖(Φ x : CStarMatrix (Fin m) (Fin m) A)‖ + 1, by positivity, ?_⟩
        change (0 : CStarMatrix (Fin m) (Fin m) A) ≤ _
        rw [map_add, map_smul, AddSubgroup.coe_add, selfAdjoint.val_smul,
          herSpaceEquivSelfAdjointMatrix_herUnit_one, selfAdjoint.val_one]
        exact selfAdjoint_add_norm_add_one_nonneg (Φ x)
      archimedean x hx := by
        change (0 : CStarMatrix (Fin m) (Fin m) A) ≤ (Φ x : CStarMatrix _ _ A)
        have hlim : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1)) •
            (1 : CStarMatrix (Fin m) (Fin m) A) + (Φ x : CStarMatrix _ _ A))) atTop
            (𝓝 ((0 : ℝ) • (1 : CStarMatrix (Fin m) (Fin m) A) + (Φ x : CStarMatrix _ _ A))) :=
          Tendsto.add (Tendsto.smul tendsto_one_div_add_atTop_nhds_zero_nat tendsto_const_nhds)
            tendsto_const_nhds
        rw [zero_smul, zero_add] at hlim
        refine isClosed_Ici.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
        have hn := hx (1 / ((n : ℝ) + 1)) (by positivity)
        change (0 : CStarMatrix (Fin m) (Fin m) A) ≤ _ at hn
        rwa [map_add, map_smul, AddSubgroup.coe_add, selfAdjoint.val_smul,
          herSpaceEquivSelfAdjointMatrix_herUnit_one, selfAdjoint.val_one] at hn }
  aous_cone _ := rfl
  aous_unit _ := rfl
  conj_mem {m n} x {z} hz := by
    change (0 : CStarMatrix (Fin n) (Fin n) A) ≤ _
    change (0 : CStarMatrix (Fin m) (Fin m) A) ≤ _ at hz
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [show ((herSpaceEquivSelfAdjointMatrix 0 A (conjHerSpace (selfAdjoint A) x z) :
        selfAdjoint (CStarMatrix (Fin 0) (Fin 0) A)) : CStarMatrix (Fin 0) (Fin 0) A) = 0 by
        ext i; exact Fin.elim0 i]
    · obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hz
      let i₀ : Fin n := ⟨0, hn⟩
      let B : Fin m → CStarMatrix (Fin n) (Fin n) A := fun r ↦
        CStarMatrix.ofMatrix (Matrix.of fun u v ↦ if u = i₀ then ∑ k : Fin m, x k v • R r k else 0)
      have hcsum : ∀ (s : Finset (Fin m)) (f : Fin m → CStarMatrix (Fin n) (Fin n) A) (i j : Fin n),
          (∑ r ∈ s, f r) i j = ∑ r ∈ s, f r i j := by
        intro s f i j; induction s using Finset.cons_induction with
        | empty => rfl
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, CStarMatrix.add_apply, ih]
      have heq : ((herSpaceEquivSelfAdjointMatrix n A (conjHerSpace (selfAdjoint A) x z) :
          selfAdjoint (CStarMatrix (Fin n) (Fin n) A)) : CStarMatrix (Fin n) (Fin n) A) =
          ∑ r : Fin m, star (B r) * B r := by
        ext i j; rw [herSpaceEquivSelfAdjointMatrix_conjHerSpace, hR, hcsum]
        have hterm : ∀ r : Fin m, (star (B r) * B r) i j =
            ∑ k : Fin m, ∑ l : Fin m, (star (x k i) * x l j) • (star (R r k) * R r l) := fun r ↦ by
          rw [CStarMatrix.mul_apply, Finset.sum_eq_single i₀
            (fun u _ hu ↦ by simp [B, CStarMatrix.ofMatrix_apply, hu])
            (fun h ↦ absurd (Finset.mem_univ i₀) h)]
          simp only [B, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
            ↓reduceIte, star_sum, Finset.sum_mul, Finset.mul_sum, star_smul, smul_mul_assoc,
            mul_smul_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [smul_smul, mul_comm]
        calc ∑ k : Fin m, ∑ l : Fin m, (star (x k i) * x l j) • (star R * R) k l
            = ∑ k : Fin m, ∑ l : Fin m, ∑ r : Fin m,
                (star (x k i) * x l j) • (star (R r k) * R r l) := by
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
              rw [CStarMatrix.mul_apply, Finset.smul_sum]
              exact Finset.sum_congr rfl fun r _ ↦ by simp [CStarMatrix.star_apply]
          _ = ∑ r : Fin m, ∑ k : Fin m, ∑ l : Fin m,
                (star (x k i) * x l j) • (star (R r k) * R r l) := by
              calc ∑ k : Fin m, ∑ l : Fin m, ∑ r : Fin m,
                    (star (x k i) * x l j) • (star (R r k) * R r l)
                  = ∑ k : Fin m, ∑ r : Fin m, ∑ l : Fin m,
                      (star (x k i) * x l j) • (star (R r k) * R r l) :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                _ = _ := Finset.sum_comm
          _ = ∑ r : Fin m, (star (B r) * B r) i j := Finset.sum_congr rfl fun r _ ↦ (hterm r).symm
      rw [heq]; exact Finset.sum_nonneg fun r _ ↦ star_mul_self_nonneg (B r)

@[simp, grind =] theorem cstarOpSys_unit (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : (cstarOpSys A).unit = ⟨1, IsSelfAdjoint.one A⟩ := rfl

/-- Predicate that a bounded linear functional `τ : A →L[ℂ] ℂ` on a unital `C^*`-algebra is a
faithful tracial state (Section 3.3, lines 488–500). -/
def IsFaithfulTracialState {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (τ : A →L[ℂ] ℂ) : Prop :=
  τ 1 = 1 ∧ (∀ a : A, 0 ≤ a → 0 ≤ (τ a).re ∧ (τ a).im = 0) ∧
  (∀ a b : A, τ (a * b) = τ (b * a)) ∧ (∀ a : A, 0 ≤ a → τ a = 0 → a = 0)

theorem isFaithfulTracialState_def {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (τ : A →L[ℂ] ℂ) :
    IsFaithfulTracialState τ = (τ 1 = 1 ∧ (∀ a : A, 0 ≤ a → 0 ≤ (τ a).re ∧ (τ a).im = 0) ∧
      (∀ a b : A, τ (a * b) = τ (b * a)) ∧ (∀ a : A, 0 ≤ a → τ a = 0 → a = 0)) := rfl

@[simp, grind =] theorem isFaithfulTracialState_iff {A : Type*} [CStarAlgebra A] [PartialOrder A]
    {τ : A →L[ℂ] ℂ} :
    IsFaithfulTracialState τ ↔ τ 1 = 1 ∧ (∀ a : A, 0 ≤ a → 0 ≤ (τ a).re ∧ (τ a).im = 0) ∧
      (∀ a b : A, τ (a * b) = τ (b * a)) ∧ (∀ a : A, 0 ≤ a → τ a = 0 → a = 0) := Iff.rfl

/-- Tracial bilinear pairing `⟨a, b⟩ = Re τ(a b)` on `selfAdjoint A` (line 495). -/
def tracialPairing {A : Type*} [CStarAlgebra A] (τ : A →L[ℂ] ℂ) :
    selfAdjoint A →ₗ[ℝ] selfAdjoint A →ₗ[ℝ] ℝ where
  toFun a :=
    { toFun := fun b ↦ (τ ((a : A) * (b : A))).re
      map_add' := fun _ _ ↦ by simp [mul_add]
      map_smul' := fun r b ↦ by
        change (τ ((a : A) * (r • (b : A)))).re = r * (τ ((a : A) * (b : A))).re
        rw [← algebraMap_smul ℂ r (b : A), mul_smul_comm, map_smul, smul_eq_mul]
        change ((r : ℂ) * τ ((a : A) * (b : A))).re = r * (τ ((a : A) * (b : A))).re
        simp [Complex.mul_re] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [add_mul]
  map_smul' r a := LinearMap.ext fun b ↦ by
    change (τ ((r • (a : A)) * (b : A))).re = r * (τ ((a : A) * (b : A))).re
    rw [← algebraMap_smul ℂ r (a : A), smul_mul_assoc, map_smul, smul_eq_mul]
    change ((r : ℂ) * τ ((a : A) * (b : A))).re = r * (τ ((a : A) * (b : A))).re
    simp [Complex.mul_re]

@[simp, grind =] theorem tracialPairing_apply {A : Type*} [CStarAlgebra A] (τ : A →L[ℂ] ℂ)
    (a b : selfAdjoint A) : tracialPairing τ a b = (τ ((a : A) * (b : A))).re := rfl

/-- Unnormalized matrix trace `τ_m([a_{ij}]) = ∑ i, τ(a_{ii})` on `CStarMatrix (Fin m) (Fin m) A`
(line 505). -/
def matrixTrace {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →L[ℂ] ℂ) (m : ℕ) : CStarMatrix (Fin m) (Fin m) A →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ ∑ i : Fin m, τ (M i i)
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
    ((m : ℝ) * ‖τ‖)
    (fun M ↦ by
      calc ‖∑ i : Fin m, τ (M i i)‖ ≤ ∑ i : Fin m, ‖τ (M i i)‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin m, ‖τ‖ * ‖M‖ := Finset.sum_le_sum fun i _ ↦
            (τ.le_opNorm (M i i)).trans (mul_le_mul_of_nonneg_left
              CStarMatrix.norm_entry_le_norm (norm_nonneg _))
        _ = (m : ℝ) * ‖τ‖ * ‖M‖ := by simp [mul_assoc])

@[simp, grind =] theorem matrixTrace_apply {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (τ : A →L[ℂ] ℂ) (m : ℕ) (M : CStarMatrix (Fin m) (Fin m) A) :
    matrixTrace τ m M = ∑ i : Fin m, τ (M i i) := rfl

lemma matrixTrace_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ : A →L[ℂ] ℂ} (hτ : IsFaithfulTracialState τ) (m : ℕ)
    {M : CStarMatrix (Fin m) (Fin m) A} (hM : 0 ≤ M) :
    0 ≤ (matrixTrace τ m M).re ∧ (matrixTrace τ m M).im = 0 := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  have hdiag : ∀ i : Fin m, 0 ≤ (star R * R) i i := fun i ↦ by
    rw [CStarMatrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ by rw [CStarMatrix.star_apply]; exact star_mul_self_nonneg _
  simp only [matrixTrace_apply, Complex.re_sum, Complex.im_sum]
  exact ⟨Finset.sum_nonneg fun i _ ↦ (hτ.2.1 _ (hdiag i)).1,
    Finset.sum_eq_zero fun i _ ↦ (hτ.2.1 _ (hdiag i)).2⟩

lemma matrixTrace_mul_comm {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ : A →L[ℂ] ℂ} (hτ : IsFaithfulTracialState τ) (m : ℕ)
    (M N : CStarMatrix (Fin m) (Fin m) A) :
    matrixTrace τ m (M * N) = matrixTrace τ m (N * M) := by
  simp only [matrixTrace_apply, CStarMatrix.mul_apply, map_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ hτ.2.2.1 _ _

lemma matrixTrace_faithful {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ : A →L[ℂ] ℂ} (hτ : IsFaithfulTracialState τ) (m : ℕ)
    {M : CStarMatrix (Fin m) (Fin m) A} (hM : 0 ≤ M) (htr : matrixTrace τ m M = 0) :
    M = 0 := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  have hdiag : ∀ i : Fin m, 0 ≤ (star R * R) i i := fun i ↦ by
    rw [CStarMatrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ by rw [CStarMatrix.star_apply]; exact star_mul_self_nonneg _
  have hre0 : ∑ i : Fin m, (τ ((star R * R) i i)).re = 0 := by
    simpa [matrixTrace_apply, Complex.re_sum] using congrArg Complex.re htr
  have hall_diag : ∀ i : Fin m, (star R * R) i i = 0 := fun i ↦ by
    have hrei := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hτ.2.1 _ (hdiag j)).1).mp hre0 i
      (Finset.mem_univ i)
    exact hτ.2.2.2 _ (hdiag i) (Complex.ext hrei (hτ.2.1 _ (hdiag i)).2)
  have hR0 : R = 0 := by
    ext k i; have hi := hall_diag i; rw [CStarMatrix.mul_apply] at hi
    exact star_mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ by
      rw [CStarMatrix.star_apply]; exact star_mul_self_nonneg _).mp hi k (Finset.mem_univ k))
  simp [hR0]

lemma matrixDualPairing_tracialPairing_eq {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {τ : A →L[ℂ] ℂ} (hτ : IsFaithfulTracialState τ) (m : ℕ)
    (x y : HerSpace m (selfAdjoint A)) :
    matrixDualPairing (tracialPairing τ) m x y = (matrixTrace τ m
        ((herSpaceEquivSelfAdjointMatrix m A x : CStarMatrix (Fin m) (Fin m) A) *
          (herSpaceEquivSelfAdjointMatrix m A y : CStarMatrix (Fin m) (Fin m) A))).re := by
  induction x using TensorProduct.inductionOn with
  | tmul M a => induction y using TensorProduct.inductionOn with
    | tmul N b =>
      have him_ab : (τ ((a : A) * (b : A))).im = 0 := by
        have him_sa : ∀ c : selfAdjoint A, (τ (c : A)).im = 0 := fun c ↦ by
          have h1 := (hτ.2.1 _ (selfAdjoint_add_norm_add_one_nonneg c)).2
          rw [map_add, ← algebraMap_smul ℂ (‖(c : A)‖ + 1) (1 : A), map_smul, Complex.add_im,
            hτ.1, smul_eq_mul] at h1
          change (((‖(c : A)‖ + 1 : ℝ) : ℂ) * 1).im + (τ (c : A)).im = 0 at h1; simpa using h1
        have htr_im : τ (saIm ((a : A) * (b : A)) : A) = 0 := by
          dsimp [saIm]
          rw [← algebraMap_smul ℂ (1 / 2 : ℝ) _, map_smul, map_add,
            show (-Complex.I : ℂ) • ((a : A) * (b : A)) = -(Complex.I • ((a : A) * (b : A))) from
              neg_smul _ _,
            map_neg, map_smul, map_smul, star_mul, a.2.star_eq, b.2.star_eq,
            hτ.2.2.1 (a : A) (b : A), neg_add_cancel, smul_zero]
        have heq_re : τ ((a : A) * (b : A)) = τ (saRe ((a : A) * (b : A)) : A) := by
          conv_lhs => rw [← saRe_add_I_smul_saIm ((a : A) * (b : A))]
          simp [map_add, map_smul, htr_im]
        rw [heq_re]; exact him_sa _
      have hmat : matrixTrace τ m ((herSpaceEquivSelfAdjointMatrix m A (M ⊗ₜ[ℝ] a) :
            CStarMatrix (Fin m) (Fin m) A) *
            (herSpaceEquivSelfAdjointMatrix m A (N ⊗ₜ[ℝ] b) : CStarMatrix (Fin m) (Fin m) A)) =
          Matrix.trace ((M : Matrix (Fin m) (Fin m) ℂ) * (N : Matrix (Fin m) (Fin m) ℂ)) *
            τ ((a : A) * (b : A)) := by
        simp only [matrixTrace_apply, CStarMatrix.mul_apply,
          herSpaceEquivSelfAdjointMatrix_tmul, smul_mul_smul, map_sum, map_smul, smul_eq_mul,
          Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
      rw [matrixDualPairing_tmul, herTracePairing_apply, tracialPairing_apply, hmat,
        Complex.mul_re, him_ab, mul_zero, sub_zero]
    | add _ _ hy₁ hy₂ =>
      simp only [map_add, AddSubgroup.coe_add, mul_add, Complex.add_re, hy₁, hy₂]
  | add _ _ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply, AddSubgroup.coe_add, add_mul, Complex.add_re,
      hx₁, hx₂]

/-- **Theorem 3.2 (`\label{thm:trace}`, lines 488–528)**: any unital `C^*`-algebra `A` equipped
with a faithful tracial state `τ` is in operator system duality with itself under
`tracialPairing τ`. -/
theorem operatorSystemDuality_cstarAlgebra_self {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {τ : A →L[ℂ] ℂ} (hτ : IsFaithfulTracialState τ) :
    Nonempty (OperatorSystemDuality (cstarOpSys A) (cstarOpSys A)) := by
  refine ⟨{ pairing := tracialPairing τ, isDualPair := ?_, levelwise_conic := fun m ↦ ?_ }⟩
  · have hsep : (tracialPairing τ).SeparatingLeft := fun a ha ↦ by
      have ha2 : (0 : A) ≤ (a : A) * (a : A) := by
        have h1 : (0 : A) ≤ star (a : A) * (a : A) := star_mul_self_nonneg (a : A)
        rwa [a.2.star_eq] at h1
      have haa0 : τ ((a : A) * (a : A)) = 0 :=
        Complex.ext (by simpa [tracialPairing_apply] using ha a) (hτ.2.1 _ ha2).2
      have hsq0 : (a : A) * (a : A) = 0 := hτ.2.2.2 _ ha2 haa0
      apply Subtype.ext; rw [ZeroMemClass.coe_zero]
      exact star_mul_self_eq_zero.mp (by rwa [a.2.star_eq])
    exact ⟨hsep, fun b hb ↦ hsep b fun a ↦ by
      rw [tracialPairing_apply, hτ.2.2.1]; simpa [tracialPairing_apply] using hb a⟩
  · let Φ := herSpaceEquivSelfAdjointMatrix m A
    have hconic_sub : ∀ x : HerSpace m (selfAdjoint A),
        x ∈ (cstarOpSys A).cone m ↔
          ∀ y ∈ ((cstarOpSys A).cone m : Set (HerSpace m (selfAdjoint A))),
            0 ≤ matrixDualPairing (tracialPairing τ) m x y := by
      intro x; simp_rw [matrixDualPairing_tracialPairing_eq hτ m]
      refine ⟨fun hx y hy ↦ ?_, fun hx ↦ ?_⟩
      · let S := CFC.sqrt (Φ y : CStarMatrix (Fin m) (Fin m) A)
        have hS_sa : IsSelfAdjoint S := by dsimp [S]; cfc_tac
        have hSS : S * S = (Φ y : CStarMatrix (Fin m) (Fin m) A) := CFC.sqrt_mul_sqrt_self _ hy
        have htr : matrixTrace τ m ((Φ x : CStarMatrix _ _ A) * (Φ y : CStarMatrix _ _ A)) =
            matrixTrace τ m (star S * (Φ x : CStarMatrix _ _ A) * S) := by
          calc matrixTrace τ m ((Φ x : CStarMatrix _ _ A) * (Φ y : CStarMatrix _ _ A))
              = matrixTrace τ m (((Φ x : CStarMatrix _ _ A) * S) * S) := by rw [← hSS, mul_assoc]
            _ = matrixTrace τ m (S * ((Φ x : CStarMatrix _ _ A) * S)) :=
                matrixTrace_mul_comm hτ m _ S
            _ = matrixTrace τ m (star S * (Φ x : CStarMatrix _ _ A) * S) := by
                rw [hS_sa.star_eq, mul_assoc]
        obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
          (show (0 : CStarMatrix (Fin m) (Fin m) A) ≤ (Φ x : CStarMatrix _ _ A) from hx)
        have hpos : 0 ≤ star S * (Φ x : CStarMatrix _ _ A) * S := by
          rw [hR]
          have hassoc : star S * (star R * R) * S = star (R * S) * (R * S) := by
            rw [star_mul, ← mul_assoc, ← mul_assoc]
          rw [hassoc]; exact star_mul_self_nonneg (R * S)
        rw [htr]; exact (matrixTrace_nonneg hτ m hpos).1
      · let X := (Φ x : CStarMatrix (Fin m) (Fin m) A)
        rw [show x ∈ (cstarOpSys A).cone m ↔ 0 ≤ X from Iff.rfl,
          CStarAlgebra.nonneg_iff_isSelfAdjoint_and_negPart_eq_zero]
        refine ⟨(Φ x).2, ?_⟩
        let Y₀ : CStarMatrix (Fin m) (Fin m) A := X⁻
        have hY₀_sa : IsSelfAdjoint Y₀ := by dsimp [Y₀]; cfc_tac
        let y₀ : HerSpace m (selfAdjoint A) := Φ.symm ⟨Y₀, hY₀_sa⟩
        have hy₀_mem : y₀ ∈ (cstarOpSys A).cone m := by
          change (0 : CStarMatrix (Fin m) (Fin m) A) ≤ (Φ y₀ : CStarMatrix _ _ A)
          simp [y₀, Y₀, CFC.negPart_nonneg X]
        have hΦy₀ : (Φ y₀ : CStarMatrix (Fin m) (Fin m) A) = Y₀ := by
          dsimp [y₀]; rw [Φ.apply_symm_apply]
        have hnonneg : 0 ≤ (matrixTrace τ m (X * Y₀)).re := by
          have h1 := hx y₀ hy₀_mem
          rwa [hΦy₀] at h1
        have hXY₀ : X * Y₀ = -(star Y₀ * Y₀) := by
          calc X * Y₀ = (X⁺ - Y₀) * Y₀ := by rw [CFC.posPart_sub_negPart X]
            _ = X⁺ * Y₀ - Y₀ * Y₀ := sub_mul _ _ _
            _ = -(Y₀ * Y₀) := by rw [CFC.posPart_mul_negPart X, zero_sub]
            _ = -(star Y₀ * Y₀) := by rw [hY₀_sa.star_eq]
        rw [hXY₀, map_neg, Complex.neg_re, Left.nonneg_neg_iff] at hnonneg
        have hpos_sq : 0 ≤ star Y₀ * Y₀ := star_mul_self_nonneg Y₀
        exact star_mul_self_eq_zero.mp (matrixTrace_faithful hτ m hpos_sq
          (Complex.ext (le_antisymm hnonneg (matrixTrace_nonneg hτ m hpos_sq).1)
            (matrixTrace_nonneg hτ m hpos_sq).2))
    have hflip : (tracialPairing τ).flip = tracialPairing τ :=
      LinearMap.ext fun b ↦ LinearMap.ext fun a ↦ by simp [tracialPairing_apply, hτ.2.2.1]
    have hdual_eq : ∀ (p : HerSpace m (selfAdjoint A) →ₗ[ℝ] HerSpace m (selfAdjoint A) →ₗ[ℝ] ℝ)
        (hp : ∀ x y, p y x = matrixDualPairing (tracialPairing τ) m x y),
        (cstarOpSys A).cone m = PointedCone.dual p ((cstarOpSys A).cone m) := fun p hp ↦
      SetLike.ext fun x ↦
        ⟨fun hx ↦ PointedCone.mem_dual.mpr fun y hy ↦ by rw [hp]; exact (hconic_sub x).mp hx y hy,
         fun hx ↦ (hconic_sub x).mpr fun y hy ↦ by rw [← hp]; exact PointedCone.mem_dual.mp hx hy⟩
    have hflip_mat : (matrixDualPairing (tracialPairing τ) m).flip =
        matrixDualPairing (tracialPairing τ) m := by
      rw [matrixDualPairing_flip, hflip]
    exact ⟨hdual_eq (matrixDualPairing (tracialPairing τ) m)
        (fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun hflip_mat x) y),
      hdual_eq (matrixDualPairing (tracialPairing τ) m).flip (fun _ _ ↦ rfl)⟩

/-! #### Concrete `C^*`-Algebra Examples (Section 3.3, lines 530–565) -/

/-- Normalized integral trace `τ(f) = d⁻¹ ∑ i, ∫ x, f i i x ∂μ` on
`CStarMatrix (Fin d) (Fin d) C(X, ℂ)` for a compact Hausdorff space `X` with a full-support
Borel probability measure `μ` (lines 530–538). -/
def matrixContinuousTrace {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsFiniteMeasure μ] (hμ : μ Set.univ = 1) (d : ℕ) :
    CStarMatrix (Fin d) (Fin d) C(X, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((d : ℂ)⁻¹) * ∑ i : Fin d, ∫ x, f i i x ∂μ
      map_add' := fun f g ↦ by
        simp only [CStarMatrix.add_apply, ContinuousMap.add_apply]
        have hint : ∀ i : Fin d,
            ∫ x, (f i i x + g i i x) ∂μ = (∫ x, f i i x ∂μ) + ∫ x, g i i x ∂μ := fun i ↦
          MeasureTheory.integral_add ((f i i).continuous.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            ((g i i).continuous.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
        simp_rw [hint, Finset.sum_add_distrib, mul_add]
      map_smul' := fun _ _ ↦ by
        simp only [CStarMatrix.smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
          MeasureTheory.integral_const_mul, ← Finset.mul_sum, RingHom.id_apply]; ring }
    1
    (fun f ↦ by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
        have hterm : ∀ i : Fin d, ‖∫ x, f i i x ∂μ‖ ≤ ‖f‖ := fun i ↦ by
          calc ‖∫ x, f i i x ∂μ‖ ≤ ∫ x, ‖f i i x‖ ∂μ :=
                MeasureTheory.norm_integral_le_integral_norm _
            _ ≤ ∫ _, ‖f i i‖ ∂μ := MeasureTheory.integral_mono_of_nonneg
                (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                (MeasureTheory.integrable_const _)
                (Filter.Eventually.of_forall fun x ↦ (f i i).norm_coe_le_norm x)
            _ = ‖f i i‖ := by simp [MeasureTheory.Measure.real, hμ]
            _ ≤ ‖f‖ := CStarMatrix.norm_entry_le_norm
        calc ‖((d : ℂ)⁻¹) * ∑ i : Fin d, ∫ x, f i i x ∂μ‖
            = (d : ℝ)⁻¹ * ‖∑ i : Fin d, ∫ x, f i i x ∂μ‖ := by simp
          _ ≤ (d : ℝ)⁻¹ * ∑ i : Fin d, ‖∫ x, f i i x ∂μ‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ ≤ (d : ℝ)⁻¹ * ∑ _ : Fin d, ‖f‖ :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
          _ = 1 * ‖f‖ := by simp [hd0])

/-- **Example 3.3(a) (lines 530–538)**: for `d ≥ 1`, compact Hausdorff `X`, and a full-support
Borel probability measure `μ`, `CStarMatrix (Fin d) (Fin d) C(X, ℂ)` is in operator system duality
with itself. -/
theorem operatorSystemDuality_matrixContinuous_self {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hμ : μ Set.univ = 1) {d : ℕ} (hd : 0 < d) :
    Nonempty (OperatorSystemDuality (cstarOpSys (CStarMatrix (Fin d) (Fin d) C(X, ℂ)))
      (cstarOpSys (CStarMatrix (Fin d) (Fin d) C(X, ℂ)))) := by
  refine operatorSystemDuality_cstarAlgebra_self (τ := matrixContinuousTrace μ hμ d) ?_
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hint_cont : ∀ h : C(X, ℂ), MeasureTheory.Integrable (fun x ↦ h x) μ := fun h ↦
    h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [matrixContinuousTrace, LinearMap.mkContinuous_apply, MeasureTheory.Measure.real, hμ,
      inv_mul_cancel₀ hd0]
  · intro f hf
    obtain ⟨g, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hf
    have hdiag : ∀ i : Fin d, 0 ≤ (∫ x, (star g * g) i i x ∂μ).re ∧
        (∫ x, (star g * g) i i x ∂μ).im = 0 := fun i ↦ by
      have hint := hint_cont ((star g * g) i i)
      change 0 ≤ RCLike.re (∫ x, (star g * g) i i x ∂μ) ∧ RCLike.im (∫ x, (star g * g) i i x ∂μ) = 0
      rw [← _root_.integral_re hint, ← _root_.integral_im hint]
      exact ⟨MeasureTheory.integral_nonneg fun x ↦ by
          simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, ContinuousMap.sum_apply,
            ContinuousMap.mul_apply, ContinuousMap.star_apply, Complex.star_def, Complex.conj_mul',
            ← Complex.ofReal_pow, ← Complex.ofReal_sum, Pi.zero_apply]
          change 0 ≤ ((∑ k : Fin d, ‖g k i x‖ ^ 2 : ℝ) : ℂ).re; rw [Complex.ofReal_re]
          exact Finset.sum_nonneg fun k _ ↦ sq_nonneg (‖g k i x‖),
        by simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, Complex.conj_mul',
            ← Complex.ofReal_pow, ← Complex.ofReal_sum]⟩
    let S : ℂ := ∑ i : Fin d, ∫ x, (star g * g) i i x ∂μ
    have hSim : S.im = 0 := by simp [S, Complex.im_sum, fun i ↦ (hdiag i).2]
    have hSre : 0 ≤ S.re := by
      simp only [S, Complex.re_sum]; exact Finset.sum_nonneg fun i _ ↦ (hdiag i).1
    have hd_inv : (d : ℂ)⁻¹ = (((d : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    have htr : matrixContinuousTrace μ hμ d (star g * g) = (((d : ℝ)⁻¹ * S.re : ℝ) : ℂ) := by
      change (d : ℂ)⁻¹ * S = _
      rw [hd_inv, show S = (S.re : ℂ) from Complex.ext rfl hSim]; push_cast; rfl
    rw [htr, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨mul_nonneg (by positivity) hSre, rfl⟩
  · intro f g
    simp only [matrixContinuousTrace, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    congr 1
    have hmul_int : ∀ a b : CStarMatrix (Fin d) (Fin d) C(X, ℂ), ∀ i : Fin d,
        ∫ x, ((a * b) i i) x ∂μ = ∑ k : Fin d, ∫ x, a i k x * b k i x ∂μ := fun a b i ↦ by
      have hsum : (fun x ↦ ((a * b) i i) x) = fun x ↦ ∑ k : Fin d, a i k x * b k i x :=
        funext fun x ↦ by simp [CStarMatrix.mul_apply]
      rw [hsum]
      exact MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hint_cont (a i k * b k i)
    calc ∑ i : Fin d, ∫ x, (f * g) i i x ∂μ
        = ∑ i : Fin d, ∑ k : Fin d, ∫ x, f i k x * g k i x ∂μ :=
          Finset.sum_congr rfl fun i _ ↦ hmul_int f g i
      _ = ∑ k : Fin d, ∑ i : Fin d, ∫ x, g k i x * f i k x ∂μ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
            MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
      _ = ∑ k : Fin d, ∫ x, (g * f) k k x ∂μ :=
          Finset.sum_congr rfl fun k _ ↦ (hmul_int g f k).symm
  · intro f hf htr0
    obtain ⟨g, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hf
    have hre0 : ∑ i : Fin d, ∫ x, ((star g * g) i i x).re ∂μ = 0 := by
      let S : ℂ := ∑ i : Fin d, ∫ x, (star g * g) i i x ∂μ
      have h1 : (((d : ℝ)⁻¹ * S.re : ℝ) : ℂ).re = 0 := by
        have h1' : (matrixContinuousTrace μ hμ d (star g * g)).re = 0 := by rw [htr0]; simp
        have hd_inv : (d : ℂ)⁻¹ = (((d : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        have hmul : (d : ℂ)⁻¹ * S = (((d : ℝ)⁻¹ : ℝ) : ℂ) * S := by rw [hd_inv]
        simpa [matrixContinuousTrace, LinearMap.mkContinuous_apply, S, hmul,
          Complex.re_ofReal_mul] using h1'
      rw [Complex.ofReal_re, mul_eq_zero] at h1
      have hSre0 : S.re = 0 := h1.resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr hd.ne'))
      have hre_int : ∀ i : Fin d,
          (∫ x, (star g * g) i i x ∂μ).re = ∫ x, ((star g * g) i i x).re ∂μ := fun i ↦ by
        change RCLike.re (∫ x, (star g * g) i i x ∂μ) = ∫ x, RCLike.re ((star g * g) i i x) ∂μ
        exact (_root_.integral_re (hint_cont ((star g * g) i i))).symm
      simp only [S, Complex.re_sum, hre_int] at hSre0; exact hSre0
    have hnorm : ∀ (l i : Fin d) (x : X),
        ((g l i) x).re * ((g l i) x).re - -((g l i) x).im * ((g l i) x).im =
          Complex.normSq ((g l i) x) := fun l i x ↦ by rw [Complex.normSq_apply]; ring
    have hre_nonneg : ∀ i : Fin d, ∀ x, 0 ≤ ((star g * g) i i x).re := fun i x ↦ by
      simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, ContinuousMap.sum_apply,
        ContinuousMap.mul_apply, ContinuousMap.star_apply, Complex.re_sum, Complex.mul_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im, hnorm]
      exact Finset.sum_nonneg fun k _ ↦ Complex.normSq_nonneg _
    have hg0 : g = 0 := by
      ext k i x
      have hint_i : MeasureTheory.Integrable (fun y ↦ ((star g * g) i i y).re) μ :=
        (Complex.continuous_re.comp ((star g * g) i i).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hae : (fun y ↦ ((star g * g) i i y).re) =ᵐ[μ] 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg (hre_nonneg i) hint_i).mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
            MeasureTheory.integral_nonneg (hre_nonneg j)).mp hre0 i (Finset.mem_univ i))
      have hpt : ((star g * g) i i x).re = 0 :=
        congrFun ((Complex.continuous_re.comp ((star g * g) i i).continuous).ae_eq_iff_eq μ
          continuous_zero |>.mp hae) x
      simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, ContinuousMap.sum_apply,
        ContinuousMap.mul_apply, ContinuousMap.star_apply, Complex.re_sum, Complex.mul_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im, hnorm] at hpt
      exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
        Complex.normSq_nonneg _).mp hpt k (Finset.mem_univ k))
    simp [hg0]

private lemma clm_mul_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A B : H →L[ℂ] H) (x : H) : (A * B) x = A (B x) := rfl

/-- Weighted permutation unitary operator `(Uf)(i) = ω(i) f(σ(i))` on `ℓ²(ι)`. -/
def l2PhasePerm {ι : Type*} (σ : ι ≃ ι) (ω : ι → ℂ) (hω : ∀ i, ‖ω i‖ = 1) :
    lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun i ↦ ω i * f (σ i), by
        change Memℓp (fun i ↦ ω i * f (σ i)) 2; rw [memℓp_gen_iff (by norm_num)]
        exact (((lp.memℓp f).summable (by norm_num)).comp_injective σ.injective).congr
          fun i ↦ by simp [hω i]⟩
      map_add' := fun f g ↦ lp.ext <| funext fun i ↦ mul_add (ω i) (f (σ i)) (g (σ i))
      map_smul' := fun c f ↦ lp.ext <| funext fun i ↦ by
        change ω i * (c * f (σ i)) = c * (ω i * f (σ i)); ring }
    1 (fun f ↦ by
      dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      have h2 : (2 : ℝ) = (2 : ℝ≥0∞).toReal := by norm_num
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← Real.rpow_natCast _ 2, ← Real.rpow_natCast ‖f‖ 2, Nat.cast_ofNat, h2,
        lp.norm_rpow_eq_tsum hp2, lp.norm_rpow_eq_tsum hp2]
      have h1 : (∑' i, ‖ω i * f (σ i)‖ ^ (2 : ℝ)) =
          ∑' i, ‖f (σ i)‖ ^ (2 : ℝ) := tsum_congr fun i ↦ by simp [hω i]
      exact (le_of_eq h1).trans (le_of_eq (σ.tsum_eq fun i ↦ ‖f i‖ ^ (2 : ℝ))))

private lemma l2PhasePerm_apply {ι : Type*} (σ : ι ≃ ι) (ω : ι → ℂ) (hω : ∀ i, ‖ω i‖ = 1)
    (f : lp (fun _ : ι ↦ ℂ) 2) (i : ι) : l2PhasePerm σ ω hω f i = ω i * f (σ i) := by
  simp [l2PhasePerm]

private lemma l2PhasePerm_single {ι : Type*} [DecidableEq ι] (σ : ι ≃ ι) (ω : ι → ℂ)
    (hω : ∀ i, ‖ω i‖ = 1) (j : ι) :
    l2PhasePerm σ ω hω (lp.single 2 j 1) = ω (σ.symm j) • lp.single 2 (σ.symm j) 1 := by
  ext i; simp only [l2PhasePerm_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single,
    Pi.single_apply, smul_eq_mul]
  by_cases hi : i = σ.symm j
  · subst hi; simp
  · rw [ite_eq_right (fun h ↦ absurd h hi),
      ite_eq_right (fun h : σ i = j ↦ hi (by rw [← h, σ.symm_apply_apply])), mul_zero, mul_zero]

private lemma l2PhasePerm_star {ι : Type*} (σ : ι ≃ ι) (ω : ι → ℂ) (hω : ∀ i, ‖ω i‖ = 1) :
    star (l2PhasePerm σ ω hω) =
      l2PhasePerm σ.symm (fun i ↦ star (ω (σ.symm i))) (fun i ↦ by simp [hω _]) := by
  rw [ContinuousLinearMap.star_eq_adjoint]; symm; rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f g; simp only [lp.inner_eq_tsum, l2PhasePerm_apply, RCLike.inner_apply]
  conv_lhs => rw [← σ.tsum_eq]
  exact tsum_congr fun i ↦ by simp; ring

private lemma l2PhasePerm_unitary {ι : Type*} (σ : ι ≃ ι) (ω : ι → ℂ) (hω : ∀ i, ‖ω i‖ = 1) :
    l2PhasePerm σ ω hω * star (l2PhasePerm σ ω hω) = 1 ∧
      star (l2PhasePerm σ ω hω) * l2PhasePerm σ ω hω = 1 := by
  rw [l2PhasePerm_star]
  refine ⟨ContinuousLinearMap.ext fun f ↦ lp.ext <| funext fun i ↦ ?_,
    ContinuousLinearMap.ext fun f ↦ lp.ext <| funext fun i ↦ ?_⟩
  · simp [l2PhasePerm_apply, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω i]
  · simp [l2PhasePerm_apply, ← mul_assoc, Complex.conj_mul', hω (σ.symm i)]

private def commutantStarSubalgebra {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    [StarModule ℂ B] (w : B)
    (hw : w * star w = 1 ∧ star w * w = 1) : StarSubalgebra ℂ B where
  carrier := {y | y * w = w * y}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [add_mul, mul_add, ha, hb]
  zero_mem' := by simp
  algebraMap_mem' _ := by simp [Algebra.algebraMap_eq_smul_one]
  star_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have h1 := congrArg star (show star w * a = a * star w from by
      calc star w * a = star w * a * (w * star w) := by rw [hw.1, mul_one]
        _ = star w * (a * w) * star w := by simp only [mul_assoc]
        _ = (star w * w) * a * star w := by rw [ha]; simp only [mul_assoc]
        _ = a * star w := by rw [hw.2, one_mul])
    simpa [star_mul] using h1

private lemma mem_topologicalClosure_commutant {B : Type*} [Ring B] [StarRing B]
    [TopologicalSpace B] [IsTopologicalRing B] [ContinuousStar B] [T2Space B] [Algebra ℂ B]
    [StarModule ℂ B] {s : Set B} (w : B)
    (hw : w * star w = 1 ∧ star w * w = 1) (hgen : ∀ g ∈ s, g * w = w * g) {x : B}
    (hx : x ∈ (StarAlgebra.adjoin ℂ s).topologicalClosure) : x * w = w * x :=
  StarSubalgebra.topologicalClosure_minimal (t := commutantStarSubalgebra w hw)
    (StarAlgebra.adjoin_le hgen) (isClosed_eq (Continuous.mul continuous_id continuous_const)
      (Continuous.mul continuous_const continuous_id)) hx

private def spanStarSubalgebra {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    [StarModule ℂ B] [SMulCommClass ℂ B B] [IsScalarTower ℂ B B] (s : Set B) (h1 : (1 : B) ∈ s)
    (hmul : ∀ x ∈ s, ∀ y ∈ s, x * y ∈ Submodule.span ℂ s)
    (hstar : ∀ x ∈ s, star x ∈ Submodule.span ℂ s) : StarSubalgebra ℂ B :=
  { Submodule.span ℂ s with
    one_mem' := Submodule.subset_span h1
    mul_mem' := fun {x y} hx hy ↦ by
      induction hx using Submodule.span_induction with
      | mem _ hu => induction hy using Submodule.span_induction with
        | mem _ hv => exact hmul _ hu _ hv
        | zero => simp
        | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact (Submodule.span ℂ s).add_mem ih₁ ih₂
        | smul c _ _ ih => rw [mul_smul_comm]; exact (Submodule.span ℂ s).smul_mem c ih
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact (Submodule.span ℂ s).add_mem ih₁ ih₂
      | smul c _ _ ih => rw [smul_mul_assoc]; exact (Submodule.span ℂ s).smul_mem c ih
    algebraMap_mem' := fun c ↦ by
      rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ c (Submodule.subset_span h1)
    star_mem' := fun {x} hx ↦ by
      induction hx using Submodule.span_induction with
      | mem _ hu => exact hstar _ hu
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [star_add]; exact (Submodule.span ℂ s).add_mem ih₁ ih₂
      | smul c _ _ ih => rw [star_smul]; exact (Submodule.span ℂ s).smul_mem (star c) ih }

/-- Vector state `a ↦ ⟪δ, a δ⟫` on a `C^*`-subalgebra `S ⊆ B(H)` for a unit vector `δ`. -/
def vectorStateCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (δ : H) (hδ : ‖δ‖ = 1) (S : StarSubalgebra ℂ (H →L[ℂ] H)) : S →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ⟪δ, (a : H →L[ℂ] H) δ⟫_ℂ
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
    1 (fun a ↦ (norm_inner_le_norm _ _).trans
        (by rw [hδ]; simpa [hδ] using (a : H →L[ℂ] H).le_opNorm δ))

private lemma vectorStateCLM_star_mul_self_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (δ : H) (hδ : ‖δ‖ = 1)
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (b : S) :
    0 ≤ (vectorStateCLM δ hδ S (star b * b)).re ∧ (vectorStateCLM δ hδ S (star b * b)).im = 0 := by
  have hval : vectorStateCLM δ hδ S (star b * b) = ((‖(b : H →L[ℂ] H) δ‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪δ, (star (b : H →L[ℂ] H)) ((b : H →L[ℂ] H) δ)⟫_ℂ = _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hval]; exact ⟨by norm_cast; exact sq_nonneg _, Complex.ofReal_im _⟩

private theorem vectorState_tracial_of_span_dense {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (δ : H) {S₀ : StarSubalgebra ℂ (H →L[ℂ] H)}
    {spanAlg : StarSubalgebra ℂ (H →L[ℂ] H)} (hS₀ : S₀ ≤ spanAlg)
    (htr : ∀ x ∈ spanAlg, ∀ y ∈ spanAlg, ⟪δ, (x * y) δ⟫_ℂ = ⟪δ, (y * x) δ⟫_ℂ)
    (a b : S₀.topologicalClosure) :
    ⟪δ, ((a : H →L[ℂ] H) * (b : H →L[ℂ] H)) δ⟫_ℂ =
      ⟪δ, ((b : H →L[ℂ] H) * (a : H →L[ℂ] H)) δ⟫_ℂ := by
  have hcontL : ∀ y : H →L[ℂ] H, Continuous fun x : H →L[ℂ] H ↦ ⟪δ, (x * y) δ⟫_ℂ := fun y ↦
    continuous_const.inner ((ContinuousLinearMap.apply ℂ _ δ).continuous.comp
      (Continuous.mul continuous_id continuous_const))
  have hcontR : ∀ y : H →L[ℂ] H, Continuous fun x : H →L[ℂ] H ↦ ⟪δ, (y * x) δ⟫_ℂ := fun y ↦
    continuous_const.inner ((ContinuousLinearMap.apply ℂ _ δ).continuous.comp
      (Continuous.mul continuous_const continuous_id))
  have h1 : ∀ x ∈ S₀, ∀ y ∈ S₀.topologicalClosure, ⟪δ, (x * y) δ⟫_ℂ = ⟪δ, (y * x) δ⟫_ℂ :=
    fun x hx y hy ↦ ((isClosed_eq (hcontR x) (hcontL x)).closure_subset_iff.mpr
      fun z hz ↦ htr x (hS₀ hx) z (hS₀ hz)) hy
  exact ((isClosed_eq (hcontL b) (hcontR b)).closure_subset_iff.mpr fun z hz ↦ h1 z hz b b.2) a.2

private lemma vectorState_star_apply_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (δ : H) {S : StarSubalgebra ℂ (H →L[ℂ] H)}
    (b : S) (hb : (b : H →L[ℂ] H) δ = 0)
    (htr_ab : ⟪δ, ((b : H →L[ℂ] H) * (star b : S).1) δ⟫_ℂ =
      ⟪δ, ((star b : S).1 * (b : H →L[ℂ] H)) δ⟫_ℂ) : (star b : S).1 δ = 0 := by
  apply (@inner_self_eq_zero ℂ).mp
  have h1 : ⟪(star b : S).1 δ, (star b : S).1 δ⟫_ℂ =
      ⟪δ, ((b : H →L[ℂ] H) * (star b : S).1) δ⟫_ℂ := by
    rw [clm_mul_apply, StarMemClass.coe_star, ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.adjoint_inner_left (b : H →L[ℂ] H)
      ((ContinuousLinearMap.adjoint (b : H →L[ℂ] H)) δ) δ
  have h2 : ⟪δ, ((star b : S).1 * (b : H →L[ℂ] H)) δ⟫_ℂ = 0 := by
    rw [clm_mul_apply, hb, map_zero, inner_zero_right]
  rw [h1, htr_ab, h2]

private theorem vectorStateCLM_isFaithfulTracialState_of_lp_basis {ι : Type*} [DecidableEq ι]
    (i₀ : ι) (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (coeOp : A →⋆ₐ[ℂ] (lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2))
    (hcoe_inj : Function.Injective coeOp) (τ : A →L[ℂ] ℂ)
    (hτ_apply : ∀ a : A, τ a = ⟪lp.single 2 i₀ 1, coeOp a (lp.single 2 i₀ 1)⟫_ℂ)
    (htr_all : ∀ a b : A, τ (a * b) = τ (b * a))
    (hcyclic : ∀ c : A, coeOp c (lp.single 2 i₀ 1) = 0 →
      ∀ i : ι, coeOp c (lp.single 2 i 1) = 0) :
    IsFaithfulTracialState τ := by
  let δ₀ : lp (fun _ : ι ↦ ℂ) 2 := lp.single 2 i₀ 1
  refine ⟨?_, fun _ ha ↦ ?_, htr_all, ?_⟩
  · rw [hτ_apply, map_one]; simp
  · obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    rw [hτ_apply, map_mul, map_star, clm_mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    exact ⟨by norm_cast; exact sq_nonneg _, by norm_cast⟩
  · intro a ha htr0; obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    have hb0_inner : ⟪coeOp b δ₀, coeOp b δ₀⟫_ℂ = 0 := by
      simpa [δ₀, hτ_apply, map_mul, map_star, clm_mul_apply, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right] using htr0
    have hb0_vec : coeOp b δ₀ = 0 := inner_self_eq_zero.mp hb0_inner
    have hsb0 : coeOp (star b) δ₀ = 0 := by
      apply (@inner_self_eq_zero ℂ).mp
      have h1 : ⟪coeOp (star b) δ₀, coeOp (star b) δ₀⟫_ℂ =
          ⟪δ₀, (coeOp b * coeOp (star b)) δ₀⟫_ℂ := by
        rw [clm_mul_apply, map_star, ContinuousLinearMap.star_eq_adjoint]
        exact ContinuousLinearMap.adjoint_inner_left (coeOp b)
          ((ContinuousLinearMap.adjoint (coeOp b)) δ₀) δ₀
      have h2 : ⟪δ₀, (coeOp (star b) * coeOp b) δ₀⟫_ℂ = 0 := by
        rw [clm_mul_apply, hb0_vec, map_zero, inner_zero_right]
      have htrb := htr_all b (star b)
      rw [hτ_apply, hτ_apply, map_mul, map_mul] at htrb
      rw [h1, htrb, h2]
    have hb_op : coeOp b = 0 := by
      ext f i
      have hinn : ⟪lp.single 2 i 1, coeOp b f⟫_ℂ = 0 := by
        rw [show ⟪lp.single 2 i 1, coeOp b f⟫_ℂ = ⟪coeOp (star b) (lp.single 2 i 1), f⟫_ℂ by
              simp [map_star, ContinuousLinearMap.star_eq_adjoint,
                ContinuousLinearMap.adjoint_inner_left],
          hcyclic (star b) hsb0 i, inner_zero_left]
      simpa [lp.inner_single_left] using hinn
    have hb0 : b = 0 := hcoe_inj (hb_op.trans (map_zero coeOp).symm)
    simp [hb0]

/-- Left regular unitary representation `λ_g` on `ℓ²(G) := lp (fun _ : G ↦ ℂ) 2`. -/
def leftRegularOp {G : Type*} [Group G] (g : G) :
    lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2 :=
  l2PhasePerm (Equiv.mulLeft g⁻¹) (fun _ ↦ 1) (fun _ ↦ norm_one)

private def rightRegularOp {G : Type*} [Group G] (g : G) :
    lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2 :=
  l2PhasePerm (Equiv.mulRight g) (fun _ ↦ 1) (fun _ ↦ norm_one)

/-- Reduced group `C^*`-algebra `C^*_r(G)` generated by the left regular representation on
`ℓ²(G)` (Section 3.3, lines 540–547). -/
def reducedGroupCStar (G : Type*) [Group G] :
    StarSubalgebra ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :=
  (StarAlgebra.adjoin ℂ (Set.range (leftRegularOp (G := G)))).topologicalClosure

instance instIsClosedReducedGroupCStar (G : Type*) [Group G] :
    IsClosed (reducedGroupCStar G : Set (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) :=
  isClosed_closure

instance instCStarAlgebraReducedGroupCStar (G : Type*) [Group G] :
    CStarAlgebra (reducedGroupCStar G) :=
  let _ : CStarAlgebra (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) := {}
  StarSubalgebra.cstarAlgebra (reducedGroupCStar G)

instance instPartialOrderReducedGroupCStar (G : Type*) [Group G] :
    PartialOrder (reducedGroupCStar G) :=
  CStarAlgebra.spectralOrder (reducedGroupCStar G)

instance instStarOrderedRingReducedGroupCStar (G : Type*) [Group G] :
    StarOrderedRing (reducedGroupCStar G) :=
  CStarAlgebra.spectralOrderedRing (reducedGroupCStar G)

/-- Canonical faithful tracial state `τ(a) = ⟪a δ_e, δ_e⟫` on `C^*_r(G)` (line 544). -/
def reducedGroupTrace (G : Type*) [Group G] [DecidableEq G] : reducedGroupCStar G →L[ℂ] ℂ :=
  vectorStateCLM (lp.single 2 (1 : G) 1)
    (by rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]; exact norm_one) (reducedGroupCStar G)

/-- **Example 3.3(b) (lines 540–547)**: for any discrete group `G`, the reduced group
`C^*`-algebra `C^*_r(G)` is in operator system duality with itself. -/
theorem operatorSystemDuality_reducedGroupCStar_self (G : Type*) [Group G] :
    Nonempty (OperatorSystemDuality
      (cstarOpSys (reducedGroupCStar G)) (cstarOpSys (reducedGroupCStar G))) := by
  classical
  refine operatorSystemDuality_cstarAlgebra_self (τ := reducedGroupTrace G) ?_
  let δ : G → lp (fun _ : G ↦ ℂ) 2 := fun g ↦ lp.single 2 g 1
  have hmul_op : ∀ g h : G, leftRegularOp g * leftRegularOp h = leftRegularOp (g * h) :=
    fun g h ↦ ContinuousLinearMap.ext fun f ↦ lp.ext <| funext fun x ↦ by
      simp [leftRegularOp, l2PhasePerm_apply]
  have hstar_op : ∀ g : G, star (leftRegularOp g) = leftRegularOp g⁻¹ := fun g ↦ by
    rw [leftRegularOp, l2PhasePerm_star]; ext f x; simp [leftRegularOp, l2PhasePerm_apply]
  have hcomm_alg : ∀ x ∈ reducedGroupCStar G, ∀ h : G,
      x * rightRegularOp h = rightRegularOp h * x := fun x hx h ↦
    mem_topologicalClosure_commutant (rightRegularOp h) (l2PhasePerm_unitary _ _ _) (by
      rintro _ ⟨g, rfl⟩; ext f y
      simp [leftRegularOp, rightRegularOp, l2PhasePerm_apply, mul_assoc]) hx
  refine vectorStateCLM_isFaithfulTracialState_of_lp_basis (1 : G) (reducedGroupCStar G)
    (reducedGroupCStar G).subtype Subtype.val_injective (reducedGroupTrace G) (fun _ ↦ rfl)
    (fun a b ↦ ?_) (fun c hc0 g ↦ ?_)
  · let spanAlg := spanStarSubalgebra (Set.range (leftRegularOp (G := G)))
      ⟨1, ContinuousLinearMap.ext fun f ↦ lp.ext <| funext fun x ↦ by
        simp [leftRegularOp, l2PhasePerm_apply]⟩
      (by rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩; rw [hmul_op]; exact Submodule.subset_span ⟨g * h, rfl⟩)
      (by rintro _ ⟨g, rfl⟩; rw [hstar_op]; exact Submodule.subset_span ⟨g⁻¹, rfl⟩)
    refine vectorState_tracial_of_span_dense (δ 1) (spanAlg := spanAlg)
      (StarAlgebra.adjoin_le fun _ hu ↦ Submodule.subset_span hu)
      (fun x hx y hy ↦ ?_) a b
    induction hx using Submodule.span_induction with
    | mem _ hu =>
      rcases hu with ⟨g, rfl⟩
      induction hy using Submodule.span_induction with
      | mem _ hv =>
        rcases hv with ⟨h, rfl⟩; rw [hmul_op, hmul_op]
        simp only [δ, leftRegularOp, l2PhasePerm_single, Equiv.mulLeft_symm, inv_inv,
          one_smul, lp.inner_single_right, lp.coeFn_single, Pi.single_apply]
        by_cases hgh : g * h = 1
        · have hhg : h * g = 1 := mul_eq_one_iff_eq_inv.mpr (eq_inv_of_mul_eq_one_right hgh)
          simp [hgh, hhg]
        · have hhg : h * g ≠ 1 := fun h1 ↦
            hgh (mul_eq_one_iff_eq_inv.mpr (eq_inv_of_mul_eq_one_right h1))
          simp [hgh, hhg]
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => simp only [mul_add, add_mul, add_apply, inner_add_right, ih₁, ih₂]
      | smul _ _ _ ih =>
        simp only [mul_smul_comm, smul_mul_assoc, smul_apply, inner_smul_right, ih]
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => simp only [add_mul, mul_add, add_apply, inner_add_right, ih₁, ih₂]
    | smul _ _ _ ih => simp only [smul_mul_assoc, mul_smul_comm, smul_apply, inner_smul_right, ih]
  · dsimp only [StarSubalgebra.coe_subtype] at hc0 ⊢
    change (c : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) (δ g) = 0
    have hδg : rightRegularOp g⁻¹ (δ 1) = δ g := by simp [δ, rightRegularOp, l2PhasePerm_single]
    have hc := hcomm_alg c c.2 g⁻¹
    rw [← hδg, ← clm_mul_apply, hc, clm_mul_apply, hc0, map_zero]

/-- Translation `(m, n) ↦ (m - p, n - q)` on `ℤ × ℤ`. -/
def shiftZ2 (p q : ℤ) : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun r := (r.1 - p, r.2 - q)
  invFun r := (r.1 + p, r.2 + q)
  left_inv r := by ext <;> simp
  right_inv r := by ext <;> simp

/-- Unit-modulus complex phase `e^{2π i t}` has norm `1`. -/
lemma norm_exp_two_pi_mul_I (t : ℝ) :
    ‖Complex.exp (2 * Real.pi * (t : ℂ) * Complex.I)‖ = 1 := by
  rw [show (2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- Weyl monomial `u^p v^q` acting on `ℓ²(ℤ × ℤ)`. -/
def rotMonom (θ : ℝ) (p q : ℤ) :
    lp (fun _ : ℤ × ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℤ ↦ ℂ) 2 :=
  l2PhasePerm (shiftZ2 p q)
    (fun r ↦ Complex.exp (2 * Real.pi * ((θ * (r.1 : ℝ) * (q : ℝ) : ℝ) : ℂ) * Complex.I))
    (fun r ↦ norm_exp_two_pi_mul_I (θ * (r.1 : ℝ) * (q : ℝ)))

/-- Unitary generator `u` of the irrational rotation algebra `A_θ` on `ℓ²(ℤ × ℤ)`. -/
def irrationalRotU : lp (fun _ : ℤ × ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℤ ↦ ℂ) 2 := rotMonom 0 1 0

/-- Unitary generator `v` of the irrational rotation algebra `A_θ` on `ℓ²(ℤ × ℤ)`. -/
def irrationalRotV (θ : ℝ) : lp (fun _ : ℤ × ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℤ ↦ ℂ) 2 :=
  rotMonom θ 0 1

/-- Weyl commutation relation `v u = e^{2π i θ} u v` (Section 3.3, line 553). -/
theorem irrationalRotV_mul_irrationalRotU (θ : ℝ) :
    irrationalRotV θ * irrationalRotU =
      Complex.exp (2 * Real.pi * θ * Complex.I) • (irrationalRotU * irrationalRotV θ) := by
  ext f r
  rw [clm_mul_apply, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, clm_mul_apply]
  simp only [irrationalRotU, irrationalRotV, rotMonom, l2PhasePerm_apply, shiftZ2,
    Equiv.coe_fn_mk, sub_zero, Int.cast_zero, mul_zero, zero_mul, Complex.ofReal_zero,
    Complex.exp_zero, one_mul, Int.cast_one, mul_one, Int.cast_sub]
  rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Irrational rotation `C^*`-algebra `A_θ` generated by `u` and `v` on `ℓ²(ℤ × ℤ)`
(Section 3.3, lines 549–565). -/
def irrationalRotationCStar (θ : ℝ) :
    StarSubalgebra ℂ (lp (fun _ : ℤ × ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℤ ↦ ℂ) 2) :=
  (StarAlgebra.adjoin ℂ {irrationalRotU, irrationalRotV θ}).topologicalClosure

instance instIsClosedIrrationalRotationCStar (θ : ℝ) :
    IsClosed (irrationalRotationCStar θ :
      Set (lp (fun _ : ℤ × ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℤ ↦ ℂ) 2)) :=
  isClosed_closure

instance instCStarAlgebraIrrationalRotationCStar (θ : ℝ) :
    CStarAlgebra (irrationalRotationCStar θ) :=
  let _ : CStarAlgebra (lp (fun _ : ℤ × ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℤ ↦ ℂ) 2) := {}
  StarSubalgebra.cstarAlgebra (irrationalRotationCStar θ)

instance instPartialOrderIrrationalRotationCStar (θ : ℝ) :
    PartialOrder (irrationalRotationCStar θ) :=
  CStarAlgebra.spectralOrder (irrationalRotationCStar θ)

instance instStarOrderedRingIrrationalRotationCStar (θ : ℝ) :
    StarOrderedRing (irrationalRotationCStar θ) :=
  CStarAlgebra.spectralOrderedRing (irrationalRotationCStar θ)

/-- Canonical faithful tracial state `τ(a) = ⟪a δ_{(0,0)}, δ_{(0,0)}⟫` on `A_θ` (lines 555–563). -/
def irrationalRotationTrace (θ : ℝ) : irrationalRotationCStar θ →L[ℂ] ℂ :=
  vectorStateCLM (lp.single 2 ((0 : ℤ), (0 : ℤ)) 1)
    (by rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]; exact norm_one)
    (irrationalRotationCStar θ)

/-- **Example 3.3(c) (lines 549–565)**: for any rotation parameter `θ : ℝ` (in particular for
irrational `θ`), the rotation `C^*`-algebra `A_θ` on `ℓ²(ℤ × ℤ)` is in operator system duality with
itself via its canonical faithful tracial vector state `irrationalRotationTrace θ`. -/
theorem operatorSystemDuality_irrationalRotationCStar_self (θ : ℝ) :
    Nonempty (OperatorSystemDuality
      (cstarOpSys (irrationalRotationCStar θ)) (cstarOpSys (irrationalRotationCStar θ))) := by
  refine operatorSystemDuality_cstarAlgebra_self (τ := irrationalRotationTrace θ) ?_
  let δ0 : lp (fun _ : ℤ × ℤ ↦ ℂ) 2 := lp.single 2 ((0 : ℤ), (0 : ℤ)) 1
  have hstar_exp : ∀ t : ℝ, star (Complex.exp (2 * Real.pi * (t : ℂ) * Complex.I)) =
      Complex.exp (2 * Real.pi * (-t : ℂ) * Complex.I) := fun t ↦ by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
  have hmonom_mul : ∀ p q r s : ℤ, rotMonom θ p q * rotMonom θ r s =
        Complex.exp (2 * Real.pi * (-θ * (p : ℝ) * (s : ℝ)) * Complex.I) •
          rotMonom θ (p + r) (q + s) := fun p q r s ↦ by
    ext f x; rw [clm_mul_apply, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    simp only [rotMonom, l2PhasePerm_apply, shiftZ2, Equiv.coe_fn_mk, Int.cast_sub,
      ← mul_assoc, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · exact congrArg (f : ℤ × ℤ → ℂ) (Prod.ext (by omega) (by omega))
  have hmonom_star : ∀ p q : ℤ, star (rotMonom θ p q) =
        Complex.exp (2 * Real.pi * (-θ * (p : ℝ) * (q : ℝ)) * Complex.I) •
          rotMonom θ (-p) (-q) := fun p q ↦ by
    rw [rotMonom, l2PhasePerm_star]; ext f x
    rw [smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    simp only [rotMonom, l2PhasePerm_apply, shiftZ2, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
      Int.cast_add, Int.cast_neg, hstar_exp, ← mul_assoc, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · exact congrArg (f : ℤ × ℤ → ℂ) (Prod.ext (by omega) (by omega))
  have hmonom_tr : ∀ p q : ℤ,
      ⟪δ0, rotMonom θ p q δ0⟫_ℂ = if p = 0 ∧ q = 0 then 1 else 0 := fun p q ↦ by
    simp only [δ0, rotMonom, l2PhasePerm_single, shiftZ2, Equiv.coe_fn_symm_mk, zero_add,
      inner_smul_right, lp.inner_single_right, lp.coeFn_single, Pi.single_apply,
      Prod.mk.injEq, eq_comm]
    by_cases h : p = 0 ∧ q = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp [h]
  let uR := l2PhasePerm (shiftZ2 1 0)
    (fun r ↦ Complex.exp (2 * Real.pi * ((θ * (r.2 : ℝ) : ℝ) : ℂ) * Complex.I))
    (fun r ↦ norm_exp_two_pi_mul_I (θ * (r.2 : ℝ)))
  let vR := l2PhasePerm (shiftZ2 0 1) (fun _ ↦ 1) (fun _ ↦ norm_one)
  have huR_inv := l2PhasePerm_unitary (shiftZ2 1 0)
    (fun r ↦ Complex.exp (2 * Real.pi * ((θ * (r.2 : ℝ) : ℝ) : ℂ) * Complex.I))
    (fun r ↦ norm_exp_two_pi_mul_I (θ * (r.2 : ℝ)))
  have hvR_inv := l2PhasePerm_unitary (shiftZ2 0 1) (fun _ ↦ (1 : ℂ)) (fun _ ↦ norm_one)
  have hcomm_R : ∀ w ∈ ({uR, star uR, vR, star vR} : Set _),
      ∀ x ∈ irrationalRotationCStar θ, x * w = w * x := fun w hw x hx ↦ by
    have hw_star : w * star w = 1 ∧ star w * w = 1 := by
      rcases hw with rfl | rfl | rfl | rfl
      · exact huR_inv
      · rw [star_star]; exact ⟨huR_inv.2, huR_inv.1⟩
      · exact hvR_inv
      · rw [star_star]; exact ⟨hvR_inv.2, hvR_inv.1⟩
    have hgen : ∀ g ∈ ({irrationalRotU, irrationalRotV θ} : Set _), g * w = w * g := fun g hg ↦ by
      rcases Set.mem_insert_iff.mp hg with rfl | hg'
      · rcases hw with rfl | rfl | rfl | rfl <;> (try rw [l2PhasePerm_star]) <;> ext f r <;>
          simp [irrationalRotU, rotMonom, uR, vR, l2PhasePerm_apply, shiftZ2]
      · rw [Set.mem_singleton_iff] at hg'; subst hg'
        rcases hw with rfl | rfl | rfl | rfl
        · ext f r; rw [clm_mul_apply, clm_mul_apply]
          simp only [irrationalRotV, rotMonom, uR, l2PhasePerm_apply, shiftZ2, Equiv.coe_fn_mk,
            sub_zero, Int.cast_one, mul_one, Int.cast_sub, ← mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
        · rw [l2PhasePerm_star]; ext f r; rw [clm_mul_apply, clm_mul_apply]
          simp only [irrationalRotV, rotMonom, l2PhasePerm_apply, shiftZ2,
            Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, sub_zero, add_zero, Int.cast_one, mul_one,
            Int.cast_add, hstar_exp, ← mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
        · ext f r; simp [irrationalRotV, rotMonom, vR, l2PhasePerm_apply, shiftZ2]
        · rw [l2PhasePerm_star]; ext f r
          simp [irrationalRotV, rotMonom, l2PhasePerm_apply, shiftZ2]
    exact mem_topologicalClosure_commutant w hw_star hgen hx
  refine vectorStateCLM_isFaithfulTracialState_of_lp_basis ((0 : ℤ), (0 : ℤ))
    (irrationalRotationCStar θ) (irrationalRotationCStar θ).subtype Subtype.val_injective
    (irrationalRotationTrace θ) (fun _ ↦ rfl) (fun a b ↦ ?_) (fun c hc0 ⟨p, q⟩ ↦ ?_)
  · let spanAlg := spanStarSubalgebra (Set.range fun pq : ℤ × ℤ ↦ rotMonom θ pq.1 pq.2)
      ⟨(0, 0), ContinuousLinearMap.ext fun f ↦ lp.ext <| funext fun x ↦ by
        simp [rotMonom, l2PhasePerm_apply, shiftZ2]⟩
      (by rintro _ ⟨⟨p, q⟩, rfl⟩ _ ⟨⟨r, s⟩, rfl⟩; rw [hmonom_mul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(p + r, q + s), rfl⟩))
      (by rintro _ ⟨⟨p, q⟩, rfl⟩; rw [hmonom_star]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(-p, -q), rfl⟩))
    have hS₀_le : StarAlgebra.adjoin ℂ {irrationalRotU, irrationalRotV θ} ≤ spanAlg :=
      StarAlgebra.adjoin_le fun g hg ↦ by
        rcases Set.mem_insert_iff.mp hg with rfl | hg'
        · have hu_eq : rotMonom θ 1 0 = irrationalRotU := by
            ext f r; simp [irrationalRotU, rotMonom, l2PhasePerm_apply]
          rw [← hu_eq]; exact Submodule.subset_span ⟨(1, 0), rfl⟩
        · rw [Set.mem_singleton_iff] at hg'; subst hg'
          exact Submodule.subset_span ⟨(0, 1), rfl⟩
    refine vectorState_tracial_of_span_dense δ0 hS₀_le (fun x hx y hy ↦ ?_) a b
    induction hx using Submodule.span_induction with
    | mem _ hu =>
      rcases hu with ⟨⟨p, q⟩, rfl⟩
      induction hy using Submodule.span_induction with
      | mem _ hv =>
        rcases hv with ⟨⟨r, s⟩, rfl⟩; rw [hmonom_mul, hmonom_mul]
        simp only [smul_apply, inner_smul_right, hmonom_tr]
        by_cases h1 : p + r = 0 ∧ q + s = 0
        · have h2 : r + p = 0 ∧ s + q = 0 := ⟨by omega, by omega⟩
          have hrp : r = -p := by omega
          have hsq : s = -q := by omega
          simp only [h1, h2]; rw [hrp, hsq]; congr 2; push_cast; ring
        · have h2 : ¬ (r + p = 0 ∧ s + q = 0) := fun h ↦ h1 ⟨by omega, by omega⟩
          simp [h1, h2]
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => simp only [mul_add, add_mul, add_apply, inner_add_right, ih₁, ih₂]
      | smul _ _ _ ih =>
        simp only [mul_smul_comm, smul_mul_assoc, smul_apply, inner_smul_right, ih]
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => simp only [add_mul, mul_add, add_apply, inner_add_right, ih₁, ih₂]
    | smul _ _ _ ih => simp only [smul_mul_assoc, mul_smul_comm, smul_apply, inner_smul_right, ih]
  · have hdir : ∀ (w : _) (_ : w ∈ ({uR, star uR, vR, star vR} : Set _)) (dx dy : ℤ),
        (∀ y : ℤ × ℤ, ∃ α : ℂ, α ≠ 0 ∧
          w (lp.single 2 y 1) = α • lp.single 2 (y.1 + dx, y.2 + dy) 1) →
        ∀ (n : ℕ) (x : ℤ × ℤ), c.1 (lp.single 2 x 1) = 0 →
          c.1 (lp.single 2 (x.1 + (n : ℤ) * dx, x.2 + (n : ℤ) * dy) 1) = 0 := by
      intro w hw dx dy hstep_w n; induction n with
      | zero => intro x hx; simpa using hx
      | succ n ih =>
        intro x hx; obtain ⟨α, hα, hαeq⟩ := hstep_w (x.1 + n * dx, x.2 + n * dy)
        have hs : c.1 (w (lp.single 2 (x.1 + n * dx, x.2 + n * dy) 1)) = 0 := by
          have hc := hcomm_R w hw c c.2
          rw [← clm_mul_apply, hc, clm_mul_apply, ih x hx, map_zero]
        rw [hαeq, map_smul] at hs
        rcases smul_eq_zero.mp hs with h0 | h0
        · exact absurd h0 hα
        · have hidx : (x.1 + (n : ℤ) * dx + dx, x.2 + (n : ℤ) * dy + dy) =
              (x.1 + ((n + 1 : ℕ) : ℤ) * dx, x.2 + ((n + 1 : ℕ) : ℤ) * dy) :=
            Prod.ext (by push_cast; ring) (by push_cast; ring)
          simpa only [hidx] using h0
    have hp : c.1 (lp.single 2 (p, 0) 1) = 0 := by
      rcases Int.eq_nat_or_neg p with ⟨n, rfl | rfl⟩
      · simpa using hdir uR (by simp) 1 0
          (fun y ↦ ⟨Complex.exp (2 * Real.pi * (θ * (y.2 : ℝ)) * Complex.I),
            Complex.exp_ne_zero _, by simp [uR, l2PhasePerm_single, shiftZ2]⟩) n (0, 0) hc0
      · simpa using hdir (star uR) (by simp) (-1) 0
          (fun y ↦ ⟨star (Complex.exp (2 * Real.pi * (θ * (y.2 : ℝ)) * Complex.I)),
            star_ne_zero.mpr (Complex.exp_ne_zero _), by
              rw [l2PhasePerm_star]
              simp [l2PhasePerm_single, shiftZ2, sub_eq_add_neg]⟩) n (0, 0) hc0
    rcases Int.eq_nat_or_neg q with ⟨k, rfl | rfl⟩
    · simpa using hdir vR (by simp) 0 1
        (fun y ↦ ⟨1, one_ne_zero, by simp [vR, l2PhasePerm_single, shiftZ2]⟩) k (p, 0) hp
    · simpa using hdir (star vR) (by simp) 0 (-1) (fun y ↦ ⟨1, one_ne_zero, by
          rw [l2PhasePerm_star]; simp [l2PhasePerm_single, shiftZ2, sub_eq_add_neg]⟩) k (p, 0) hp

end CStarAlgebraDuality

end Papers.arxiv_2608_16395
