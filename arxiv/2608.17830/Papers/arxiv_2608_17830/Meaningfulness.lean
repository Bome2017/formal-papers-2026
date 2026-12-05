module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Oliver Stein, Alain
   Zemkoho, "A single loop method for quadratic minmax optimization", arXiv:2608.17830,
   https://arxiv.org/abs/2608.17830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17830.Basic
public import Papers.arxiv_2608_17830.AuxiliaryQP
public import Papers.arxiv_2608_17830.NonDegeneracy
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Meaningfulness of Stationarity via Inner and Outer Non-Degeneracy

Formalization of Section 2.2 ("On the meaningfulness of stationarity") of Stefano Cipolla,
Oliver Stein, and Alain Zemkoho, *A single loop method for quadratic minmax optimization*
(`arXiv:2608.17830`, `MinMax.tex:480-596`):

- **Strict local optimality**: `IsStrictLocalOptimal` via `Optimization.IsStrictLocalMinOn` on
  `outerSet`, together with `euclidOptimalValue` on `EuclideanSpace ℝ (Fin n)`.
- **Local inner implicit function and `KKT_I` uniqueness (`rem:isc_suff_cond`)**: under
  inner non-degeneracy `(ILICQ)`, `(ISCS)`, and `(ISOSC)`, applying the $C^\infty$ implicit
  function theorem to `phiI` yields unique smooth local inner KKT solutions
  `(y(x), λ_I(x), s_I(x))` with constant active set `I_{y(x)} = I_{ȳ}`, global uniqueness
  `KKT_I(x) = {(y(x), λ_I(x), s_I(x))}` near `x̄`, and inner semicontinuity of `S_D`
  (`isDualSolutionInnerSemicontinuous_of_isInnerNonDegenerate`).
- **Smoothness and derivatives of `φ`**: `contDiffAt_euclidOptimalValue`, first-order
  derivative formulas `fderiv_euclidOptimalValue_of_innerKKT_near` and
  `fderiv_euclidOptimalValue_apply`, and exact Euclidean Hessian identification
  `hessianMatrix_euclidOptimalValue_eq` equaling `P.reducedHessian yBar` (`eq:D2phi`).
- **Outer critical cone, sufficiency without `OLICQ`/`OSCS`, Theorem 2.7, and Example 2.9**:
  `outerCriticalCone`, `exists_quadratic_growth_of_outerCriticalCone_pos` and
  `isStrictLocalOptimal_of_outerCriticalCone_pos` (`MinMax.tex:588-593`), Theorem 2.7
  (`the:ndmeaningfulness`, `isStrictLocalOptimal_of_isNonDegenerateLocalMinimalPt`,
  `isStrictLocalOptimal_of_jointKKT_of_nonDegenerate`), and Example 2.9 (`ex:running2`,
  `runningExample_isStrictLocalOptimal`).

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Set
open scoped Topology BigOperators ContDiff

namespace Papers.arxiv_2608_17830

namespace QuadraticMinMaxProblem

/-! ### 1. Strict Local Optimality and Euclidean Optimal Value Lift -/

section StrictLocalOpt

variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

/-- Strict local optimal solution of the outer problem `(P_O)`. -/
def IsStrictLocalOptimal (xBar : Fin n → ℝ) : Prop :=
  Optimization.IsStrictLocalMinOn P.optimalValue P.outerSet xBar

theorem isStrictLocalOptimal_def (xBar : Fin n → ℝ) :
    P.IsStrictLocalOptimal xBar =
      Optimization.IsStrictLocalMinOn P.optimalValue P.outerSet xBar := rfl

@[simp, grind =]
theorem isStrictLocalOptimal_iff {xBar : Fin n → ℝ} :
    P.IsStrictLocalOptimal xBar ↔
      Optimization.IsStrictLocalMinOn P.optimalValue P.outerSet xBar := Iff.rfl

theorem IsStrictLocalOptimal.mem {xBar : Fin n → ℝ} (h : P.IsStrictLocalOptimal xBar) :
    xBar ∈ P.outerSet :=
  Optimization.IsStrictLocalMinOn.mem h

theorem IsStrictLocalOptimal.isLocalOptimal {xBar : Fin n → ℝ}
    (h : P.IsStrictLocalOptimal xBar) : P.IsLocalOptimal xBar :=
  ⟨Optimization.IsStrictLocalMinOn.mem h, Optimization.IsStrictLocalMinOn.isLocalMinOn h⟩

/-- Optimal value function lifted to `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def euclidOptimalValue (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  P.optimalValue x.ofLp

theorem euclidOptimalValue_def (x : EuclideanSpace ℝ (Fin n)) :
    P.euclidOptimalValue x = P.optimalValue x.ofLp := rfl

@[simp, grind =]
theorem euclidOptimalValue_apply (x : EuclideanSpace ℝ (Fin n)) :
    P.euclidOptimalValue x = P.optimalValue x.ofLp := rfl

end StrictLocalOpt

/-! ### 2. Inner Implicit Function, Global `kktISet` Uniqueness, and Inner Semicontinuity -/

section InnerIFT

variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

private abbrev EOut (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev EIn (m q : ℕ) := EuclideanSpace ℝ (Fin m ⊕ Fin q ⊕ Fin m)

private lemma phiI_inl_apply (x : Fin n → ℝ) (y : Fin m → ℝ) (lamI : Fin q → ℝ)
    (sI : Fin m → ℝ) (j : Fin m) : P.phiI x y lamI sI (Sum.inl j) =
      -(P.Q22 *ᵥ y) j + (P.Q12ᵀ *ᵥ x) j + P.cy j + (P.BIᵀ *ᵥ lamI) j + sI j := rfl

private lemma phiI_inr_inl_apply (x : Fin n → ℝ) (y : Fin m → ℝ) (lamI : Fin q → ℝ)
    (sI : Fin m → ℝ) (i : Fin q) : P.phiI x y lamI sI (Sum.inr (Sum.inl i)) =
      (P.AI *ᵥ x) i + (P.BI *ᵥ y) i - P.bI i := rfl

private lemma phiI_inr_inr_apply (x : Fin n → ℝ) (y : Fin m → ℝ) (lamI : Fin q → ℝ)
    (sI : Fin m → ℝ) (j : Fin m) : P.phiI x y lamI sI (Sum.inr (Sum.inr j)) = sI j * y j := rfl

private lemma dPhiI_eq (yBar sI : Fin m → ℝ) :
    P.dPhiI yBar sI = Matrix.fromBlocks (-P.Q22)
      (Matrix.fromCols P.BIᵀ (1 : Matrix (Fin m) (Fin m) ℝ))
      (Matrix.fromRows P.BI (Matrix.diagonal sI))
      (Matrix.fromBlocks 0 0 0 (Matrix.diagonal yBar)) := rfl

private noncomputable def toIn {m q : ℕ} (y : Fin m → ℝ) (lamI : Fin q → ℝ) (sI : Fin m → ℝ) :
    EIn m q :=
  WithLp.toLp 2 (Sum.elim y (Sum.elim lamI sI))

private noncomputable def phiILift (u : EOut n × EIn m q) : EIn m q :=
  WithLp.toLp 2 (P.phiI u.1.ofLp (u.2.ofLp ∘ Sum.inl)
    (u.2.ofLp ∘ Sum.inr ∘ Sum.inl) (u.2.ofLp ∘ Sum.inr ∘ Sum.inr))

private lemma phiILift_apply_self {x : Fin n → ℝ} {y : Fin m → ℝ} {lamI : Fin q → ℝ}
    {sI : Fin m → ℝ} (hkkt : P.InnerKKT x y lamI sI) :
    P.phiILift (WithLp.toLp 2 x, toIn y lamI sI) = 0 := by
  have hphi := (P.phiI_eq_zero_iff_innerKKT hkkt.1.2 hkkt.2.1).mpr hkkt
  change WithLp.toLp 2 (P.phiI x y lamI sI) = 0; rw [hphi]; rfl

private noncomputable def phiILiftLin₁ : (EOut n × EIn m q) →L[ℝ] (Fin m → ℝ) :=
  let px := (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp (.fst ℝ _ _)
  let py := (ContinuousLinearMap.pi fun j ↦ EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j)).comp
    (.snd ℝ (EOut n) (EIn m q))
  let plam := (ContinuousLinearMap.pi fun i ↦
    EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inl i))).comp (.snd ℝ (EOut n) (EIn m q))
  let ps := (ContinuousLinearMap.pi fun j ↦
    EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inr j))).comp (.snd ℝ (EOut n) (EIn m q))
  P.Q12ᵀ.mulVecLin.toContinuousLinearMap.comp px -
    P.Q22.mulVecLin.toContinuousLinearMap.comp py +
    P.BIᵀ.mulVecLin.toContinuousLinearMap.comp plam + ps

private noncomputable def phiILiftLin₂ : (EOut n × EIn m q) →L[ℝ] (Fin q → ℝ) :=
  let px := (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp (.fst ℝ _ _)
  let py := (ContinuousLinearMap.pi fun j ↦ EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j)).comp
    (.snd ℝ (EOut n) (EIn m q))
  P.AI.mulVecLin.toContinuousLinearMap.comp px + P.BI.mulVecLin.toContinuousLinearMap.comp py

private lemma phiILift_inl_eq (j : Fin m) :
    (fun u : EOut n × EIn m q ↦ (P.phiILift u).ofLp (Sum.inl j)) =
      fun u ↦ ((ContinuousLinearMap.proj (R := ℝ) j).comp P.phiILiftLin₁) u + P.cy j := by
  ext u
  change -(P.Q22 *ᵥ fun x ↦ u.2.ofLp (Sum.inl x)) j + (P.Q12ᵀ *ᵥ u.1.ofLp) j + P.cy j +
      (P.BIᵀ *ᵥ fun x ↦ u.2.ofLp (Sum.inr (Sum.inl x))) j + u.2.ofLp (Sum.inr (Sum.inr j)) =
    (P.Q12ᵀ *ᵥ u.1.ofLp - P.Q22 *ᵥ (fun x ↦ u.2.ofLp (Sum.inl x)) +
      P.BIᵀ *ᵥ (fun x ↦ u.2.ofLp (Sum.inr (Sum.inl x))) +
      (fun x ↦ u.2.ofLp (Sum.inr (Sum.inr x)))) j + P.cy j
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

private lemma phiILift_inr_inl_eq (i : Fin q) :
    (fun u : EOut n × EIn m q ↦ (P.phiILift u).ofLp (Sum.inr (Sum.inl i))) =
      fun u ↦ ((ContinuousLinearMap.proj (R := ℝ) i).comp P.phiILiftLin₂) u - P.bI i := rfl

private lemma phiILift_inr_inr_eq (j : Fin m) :
    (fun u : EOut n × EIn m q ↦ (P.phiILift u).ofLp (Sum.inr (Sum.inr j))) =
      fun u ↦ ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inr j))).comp
        (.snd ℝ (EOut n) (EIn m q))) u *
        ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j)).comp (.snd ℝ (EOut n) (EIn m q))) u := rfl

private lemma contDiff_phiILift : ContDiff ℝ ∞ P.phiILift := by
  refine contDiff_piLp' 2 fun k ↦ ?_
  rcases k with j | i | j
  · rw [P.phiILift_inl_eq j]
    exact ((ContinuousLinearMap.proj (R := ℝ) j).comp P.phiILiftLin₁).contDiff.add contDiff_const
  · rw [P.phiILift_inr_inl_eq i]
    exact ((ContinuousLinearMap.proj (R := ℝ) i).comp P.phiILiftLin₂).contDiff.sub contDiff_const
  · rw [P.phiILift_inr_inr_eq j]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inr j))).comp
      (.snd ℝ (EOut n) (EIn m q))).contDiff.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j)).comp (.snd ℝ (EOut n) (EIn m q))).contDiff

private lemma fderiv_phiILift_comp_inr (xBar : Fin n → ℝ) (yBar : Fin m → ℝ)
    (lamIBar : Fin q → ℝ) (sIBar : Fin m → ℝ) :
    fderiv ℝ P.phiILift (WithLp.toLp 2 xBar, toIn yBar lamIBar sIBar) ∘L
        ContinuousLinearMap.inr ℝ (EOut n) (EIn m q) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (P.dPhiI yBar sIBar) := by
  let uBar : EOut n × EIn m q := (WithLp.toLp 2 xBar, toIn yBar lamIBar sIBar)
  let pY : Fin m → (EOut n × EIn m q) →L[ℝ] ℝ :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j)).comp (.snd ℝ (EOut n) (EIn m q))
  let pS : Fin m → (EOut n × EIn m q) →L[ℝ] ℝ :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inr j))).comp (.snd ℝ (EOut n) (EIn m q))
  let df : (Fin m ⊕ Fin q ⊕ Fin m) → (EOut n × EIn m q) →L[ℝ] ℝ := fun k ↦ match k with
    | Sum.inl j => (ContinuousLinearMap.proj (R := ℝ) j).comp P.phiILiftLin₁
    | Sum.inr (Sum.inl i) => (ContinuousLinearMap.proj (R := ℝ) i).comp P.phiILiftLin₂
    | Sum.inr (Sum.inr j) => sIBar j • pY j + yBar j • pS j
  have hdf : ∀ k, HasFDerivAt (fun u : EOut n × EIn m q ↦ (P.phiILift u).ofLp k) (df k) uBar := by
    rintro (j | i | j)
    · rw [P.phiILift_inl_eq j]
      exact ((ContinuousLinearMap.proj (R := ℝ) j).comp P.phiILiftLin₁).hasFDerivAt.add_const _
    · rw [P.phiILift_inr_inl_eq i]
      exact ((ContinuousLinearMap.proj (R := ℝ) i).comp P.phiILiftLin₂).hasFDerivAt.sub_const _
    · rw [P.phiILift_inr_inr_eq j]
      have hmul := ((pS j).hasFDerivAt (x := uBar)).fun_mul ((pY j).hasFDerivAt (x := uBar))
      rw [show pS j uBar = sIBar j from rfl, show pY j uBar = yBar j from rfl] at hmul
      exact hmul
  let eIn := (EuclideanSpace.equiv (Fin m ⊕ Fin q ⊕ Fin m) ℝ).symm.toContinuousLinearMap
  have hPhi : HasFDerivAt P.phiILift (eIn.comp (ContinuousLinearMap.pi df)) uBar :=
    eIn.hasFDerivAt.comp uBar (hasFDerivAt_pi.2 hdf)
  rw [hPhi.fderiv]; ext dz k
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.pi_apply, eIn, ContinuousLinearEquiv.coe_coe, EuclideanSpace.equiv,
    PiLp.coe_symm_continuousLinearEquiv, PiLp.toLp_apply, Matrix.ofLp_toEuclideanCLM]
  let dy : Fin m → ℝ := dz.ofLp ∘ Sum.inl
  let dlam : Fin q → ℝ := dz.ofLp ∘ Sum.inr ∘ Sum.inl
  let ds : Fin m → ℝ := dz.ofLp ∘ Sum.inr ∘ Sum.inr
  have hdz : dz.ofLp = Sum.elim dy (Sum.elim dlam ds) := by ext (j | i | j) <;> rfl
  rw [hdz, P.dPhiI_eq]
  rcases k with j | i | j
  · simp [df, phiILiftLin₁, dy, dlam, ds, Matrix.fromBlocks_mulVec, Matrix.fromCols_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_transpose, Matrix.neg_mulVec, Function.comp_def]; ring
  · simp [df, phiILiftLin₂, dy, Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec,
      Matrix.mulVec_zero]; rfl
  · simp [df, pY, pS, dy, ds, Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec,
      Matrix.mulVec_diagonal, Matrix.zero_mulVec]

private lemma isInvertible_toEuclideanCLM_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M) : (Matrix.toEuclideanCLM (𝕜 := ℝ) M).IsInvertible := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹) ?_ ?_
  · rw [← ContinuousLinearMap.mul_def, ← map_mul, Matrix.mul_nonsing_inv M hdet, map_one]; rfl
  · rw [← ContinuousLinearMap.mul_def, ← map_mul, Matrix.nonsing_inv_mul M hdet, map_one]; rfl

private lemma hasILICQ_of_activeY_eq {y₁ y₂ : Fin m → ℝ} (hact : activeY y₁ = activeY y₂) :
    P.HasILICQ y₁ ↔ P.HasILICQ y₂ := by
  classical
  suffices h : ∀ a b : Fin m → ℝ, activeY a = activeY b → P.HasILICQ a → P.HasILICQ b from
    ⟨h y₁ y₂ hact, h y₂ y₁ hact.symm⟩
  intro a b hab hA; rw [hasILICQ_iff_mulVec_injective] at hA ⊢; intro u₁ u₂ hu
  let mapU : (Fin q ⊕ ↥(activeY b) → ℝ) → (Fin q ⊕ ↥(activeY a) → ℝ) :=
    fun u ↦ Sum.elim (u ∘ Sum.inl) fun j ↦ u (Sum.inr ⟨j.1, hab ▸ j.2⟩)
  have heq : ∀ u, Matrix.fromCols P.BIᵀ (activeYMat a)ᵀ *ᵥ mapU u =
      Matrix.fromCols P.BIᵀ (activeYMat b)ᵀ *ᵥ u := fun u ↦ by
    ext j; rw [Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec, Pi.add_apply, Pi.add_apply,
      activeYMat_transpose_mulVec, activeYMat_transpose_mulVec]; congr 1
    by_cases hj : j ∈ activeY b
    · have hj' : j ∈ activeY a := hab ▸ hj; simp [hj, hj']
    · have hj' : j ∉ activeY a := hab ▸ hj; simp [hj, hj']
  have hinj := hA ((heq u₁).trans (hu.trans (heq u₂).symm))
  ext (i | j)
  · exact congrFun hinj (Sum.inl i)
  · exact congrFun hinj (Sum.inr ⟨j.1, hab.symm ▸ j.2⟩)

private lemma tangentI_eq_of_activeY_eq {y₁ y₂ : Fin m → ℝ} (hact : activeY y₁ = activeY y₂) :
    P.tangentI y₁ = P.tangentI y₂ := by ext η; simp [mem_tangentI_iff, hact]

private lemma unique_kktISet_at_of_isInnerNonDegenerate {x : Fin n → ℝ} {y yBar : Fin m → ℝ}
    {lamI : Fin q → ℝ} {sI : Fin m → ℝ} (hkkt : P.InnerKKT x y lamI sI)
    (hact : activeY y = activeY yBar) (hsPos : ∀ j ∈ activeY yBar, 0 < sI j)
    (hILICQ : P.HasILICQ yBar) (hISOSC : P.HasISOSC yBar) : P.kktISet x = {(y, lamI, sI)} := by
  ext ⟨y', lam', s'⟩; simp only [mem_kktISet_iff, mem_singleton_iff, Prod.mk.injEq]
  refine ⟨fun hkkt' ↦ ?_, ?_⟩
  · have hgap := P.dualObj_sub_obj_eq_of_mem_innerSet_of_mem_dualInnerSet hkkt'.1
      ⟨hkkt.2.2.2, hkkt.2.1⟩
    have hval : P.obj x y' = P.obj x y := by
      rw [← P.optimalValue_eq_of_mem_innerOptSet (P.mem_innerOptSet_of_innerKKT hkkt'),
        P.optimalValue_eq_of_mem_innerOptSet (P.mem_innerOptSet_of_innerKKT hkkt)]
    have hLHS : P.dualObj x y lamI sI - P.obj x y' = 0 := by
      rw [P.dualObj_eq_obj_of_innerKKT hkkt, hval, sub_self]
    have hquadNN : 0 ≤ (y' - y) ⬝ᵥ (P.Q22 *ᵥ (y' - y)) := by
      simpa using P.Q22_posSemidef.dotProduct_mulVec_nonneg (y' - y)
    have hcompNN : 0 ≤ y' ⬝ᵥ sI :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hkkt'.1.2 j) (hkkt.2.1 j)
    have hcompZero : y' ⬝ᵥ sI = 0 := by linarith
    have hquadZero : (y' - y) ⬝ᵥ (P.Q22 *ᵥ (y' - y)) = 0 := by linarith
    have hsum0 : ∀ j ∈ (Finset.univ : Finset (Fin m)), y' j * sI j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hkkt'.1.2 j) (hkkt.2.1 j)).mp hcompZero
    have hBI : P.BI *ᵥ (y' - y) = 0 := by
      rw [Matrix.mulVec_sub, sub_eq_zero]; ext i
      have hi1 := congrFun hkkt'.1.1 i; have hi2 := congrFun hkkt.1.1 i
      simp only [Pi.add_apply] at hi1 hi2; linarith
    have htan : y' - y ∈ P.tangentI yBar := P.mem_tangentI_iff.mpr ⟨hBI, fun j hj ↦ by
      have hy'0 : y' j = 0 :=
        (mul_eq_zero.mp (hsum0 j (Finset.mem_univ j))).resolve_right (hsPos j hj).ne'
      simp [hy'0, mem_activeY_iff.mp (hact ▸ hj)]⟩
    have hyEq : y' = y := by
      by_contra hne; have hlt := hISOSC (y' - y) htan (sub_ne_zero.mpr hne)
      rw [Matrix.neg_mulVec, dotProduct_neg, hquadZero, neg_zero] at hlt; exact lt_irrefl 0 hlt
    rw [hyEq] at hkkt'
    obtain ⟨rfl, rfl⟩ := P.unique_inner_multipliers_of_hasILICQ
      ((P.hasILICQ_of_activeY_eq hact).mpr hILICQ) hkkt' hkkt
    exact ⟨hyEq, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩; exact hkkt

/-- Under inner non-degeneracy `(ILICQ)`, `(ISCS)`, and `(ISOSC)` at `(x̄, ȳ, λ̄_I, s̄_I)`,
there exist an open neighborhood `U` of `x̄` and $C^\infty$ functions `(y(x), λ_I(x), s_I(x))`
solving `KKT_I(x)` uniquely on `U` with constant active set `I_{y(x)} = I_{ȳ}`. -/
theorem exists_smooth_innerKKT_near_isInnerNonDegenerate {xBar : Fin n → ℝ}
    {yBar : Fin m → ℝ} {lamIBar : Fin q → ℝ} {sIBar : Fin m → ℝ}
    (hInn : P.IsInnerNonDegenerate xBar yBar lamIBar sIBar) :
    ∃ U : Set (Fin n → ℝ), IsOpen U ∧ xBar ∈ U ∧
      ∃ (yFn : (Fin n → ℝ) → Fin m → ℝ) (lamIFn : (Fin n → ℝ) → Fin q → ℝ)
        (sIFn : (Fin n → ℝ) → Fin m → ℝ),
        yFn xBar = yBar ∧ lamIFn xBar = lamIBar ∧ sIFn xBar = sIBar ∧
        ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (yFn x.ofLp))
          ((EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' U) ∧
        ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (lamIFn x.ofLp))
          ((EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' U) ∧
        ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (sIFn x.ofLp))
          ((EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' U) ∧
        (∀ x ∈ U, (yFn x, lamIFn x, sIFn x) ∈ P.kktISet x ∧
          P.kktISet x = {(yFn x, lamIFn x, sIFn x)} ∧
          yFn x ∈ P.innerOptSet x ∧ P.optimalValue x = P.obj x (yFn x) ∧
          activeY (yFn x) = activeY yBar ∧ (∀ j ∈ activeY yBar, 0 < sIFn x j) ∧
          (∀ j ∉ activeY yBar, sIFn x j = 0 ∧ 0 < yFn x j) ∧
          P.HasILICQ (yFn x) ∧ P.IsInnerNonDegenerate x (yFn x) (lamIFn x) (sIFn x)) := by
  classical
  let xBarE : EOut n := WithLp.toLp 2 xBar
  let zBar : EIn m q := toIn yBar lamIBar sIBar
  have hInv : (fderiv ℝ P.phiILift (xBarE, zBar) ∘L
      ContinuousLinearMap.inr ℝ (EOut n) (EIn m q)).IsInvertible := by
    rw [P.fderiv_phiILift_comp_inr]
    exact isInvertible_toEuclideanCLM_of_isUnit
      ((P.isUnit_dPhiI_iff_isInnerNonDegenerate hInn.1).mpr hInn)
  have hOn : ContDiffOn ℝ ∞ P.phiILift Set.univ := P.contDiff_phiILift.contDiffOn
  obtain ⟨U₀, hU₀_open, hxBarU₀, hψOn⟩ := hOn.exists_isOpen_contDiffOn_implicitFunction
    isOpen_univ (Set.mem_univ (xBarE, zBar)) (by simp) hInv
  let cdf : ContDiffAt ℝ ∞ P.phiILift (xBarE, zBar) := hOn.contDiffAt Filter.univ_mem
  let ψ : EOut n → EIn m q := cdf.implicitFunction (by simp) hInv
  have hψ_self : ψ xBarE = zBar := cdf.implicitFunction_apply_self (by simp) hInv
  have hψ_ev : ∀ᶠ x in 𝓝 xBarE, P.phiILift (x, ψ x) = P.phiILift (xBarE, zBar) :=
    cdf.eventually_apply_implicitFunction (by simp) hInv
  have hψ_cont : ContinuousAt ψ xBarE :=
    hψOn.continuousOn.continuousAt (hU₀_open.mem_nhds (x := xBarE) hxBarU₀)
  have hActEv : ∀ᶠ x in 𝓝 xBarE, ∀ j : Fin m,
      (j ∈ activeY yBar → 0 < (ψ x).ofLp (Sum.inr (Sum.inr j))) ∧
      (j ∉ activeY yBar → 0 < (ψ x).ofLp (Sum.inl j)) := by
    refine Filter.eventually_all.2 fun j ↦ ?_
    by_cases hj : j ∈ activeY yBar
    · have hsPos : 0 < sIBar j := by linarith [mem_activeY_iff.mp hj, hInn.2.2.1 j]
      have hc : ContinuousAt (fun x : EOut n ↦ (ψ x).ofLp (Sum.inr (Sum.inr j))) xBarE :=
        (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inr j))).continuous.continuousAt.comp
          hψ_cont
      have hball : (fun x : EOut n ↦ (ψ x).ofLp (Sum.inr (Sum.inr j))) xBarE ∈
          Metric.ball (sIBar j) (sIBar j) := by
        have hx0 : (ψ xBarE).ofLp (Sum.inr (Sum.inr j)) = sIBar j := by rw [hψ_self]; rfl
        change (ψ xBarE).ofLp (Sum.inr (Sum.inr j)) ∈ Metric.ball (sIBar j) (sIBar j)
        rw [hx0]; exact Metric.mem_ball_self hsPos
      exact Filter.Eventually.mono (hc (Metric.isOpen_ball.mem_nhds hball)) fun x hx ↦
        ⟨fun _ ↦ by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx; linarith, fun h ↦ (h hj).elim⟩
    · have hyPos : 0 < yBar j :=
        lt_of_le_of_ne (hInn.1.1.2 j) (Ne.symm (by simpa [mem_activeY_iff] using hj))
      have hc : ContinuousAt (fun x : EOut n ↦ (ψ x).ofLp (Sum.inl j)) xBarE :=
        (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j)).continuous.continuousAt.comp hψ_cont
      have hball : (fun x : EOut n ↦ (ψ x).ofLp (Sum.inl j)) xBarE ∈
          Metric.ball (yBar j) (yBar j) := by
        have hx0 : (ψ xBarE).ofLp (Sum.inl j) = yBar j := by rw [hψ_self]; rfl
        change (ψ xBarE).ofLp (Sum.inl j) ∈ Metric.ball (yBar j) (yBar j)
        rw [hx0]; exact Metric.mem_ball_self hyPos
      exact Filter.Eventually.mono (hc (Metric.isOpen_ball.mem_nhds hball)) fun x hx ↦
        ⟨fun h ↦ (hj h).elim, fun _ ↦ by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx; linarith⟩
  obtain ⟨U₁, hU₁_sub, hU₁_open, hxBarU₁⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (hU₀_open.mem_nhds hxBarU₀) (Filter.inter_mem hψ_ev hActEv))
  let eOut := EuclideanSpace.equiv (Fin n) ℝ
  let U : Set (Fin n → ℝ) := eOut.symm ⁻¹' U₁
  have hU_eq : eOut ⁻¹' U = U₁ := by ext x; simp [U, eOut]
  let yFn : (Fin n → ℝ) → Fin m → ℝ := fun x j ↦ (ψ (WithLp.toLp 2 x)).ofLp (Sum.inl j)
  let lamIFn : (Fin n → ℝ) → Fin q → ℝ :=
    fun x i ↦ (ψ (WithLp.toLp 2 x)).ofLp (Sum.inr (Sum.inl i))
  let sIFn : (Fin n → ℝ) → Fin m → ℝ :=
    fun x j ↦ (ψ (WithLp.toLp 2 x)).ofLp (Sum.inr (Sum.inr j))
  refine ⟨U, hU₁_open.preimage eOut.symm.continuous, hxBarU₁, yFn, lamIFn, sIFn,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext j; simp only [yFn, xBarE] at *; rw [hψ_self]; rfl
  · ext i; simp only [lamIFn, xBarE] at *; rw [hψ_self]; rfl
  · ext j; simp only [sIFn, xBarE] at *; rw [hψ_self]; rfl
  · refine contDiffOn_piLp' 2 fun j ↦ ?_
    have hfun : (fun x : EOut n ↦ (WithLp.toLp 2 (yFn x.ofLp)).ofLp j) =
        fun x ↦ EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j) (ψ x) := rfl
    rw [hfun, hU_eq]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j)).contDiff.comp_contDiffOn
      (hψOn.mono fun x hx ↦ (hU₁_sub hx).1)
  · refine contDiffOn_piLp' 2 fun i ↦ ?_
    have hfun : (fun x : EOut n ↦ (WithLp.toLp 2 (lamIFn x.ofLp)).ofLp i) =
        fun x ↦ EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inl i)) (ψ x) := rfl
    rw [hfun, hU_eq]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inl i))).contDiff.comp_contDiffOn
      (hψOn.mono fun x hx ↦ (hU₁_sub hx).1)
  · refine contDiffOn_piLp' 2 fun j ↦ ?_
    have hfun : (fun x : EOut n ↦ (WithLp.toLp 2 (sIFn x.ofLp)).ofLp j) =
        fun x ↦ EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inr j)) (ψ x) := rfl
    rw [hfun, hU_eq]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inr j))).contDiff.comp_contDiffOn
      (hψOn.mono fun x hx ↦ (hU₁_sub hx).1)
  · intro x hx
    obtain ⟨_, hphiEq, hSigns⟩ := hU₁_sub (show WithLp.toLp 2 x ∈ U₁ from hx)
    rw [P.phiILift_apply_self hInn.1] at hphiEq
    have hphi0 : P.phiI x (yFn x) (lamIFn x) (sIFn x) = 0 := by
      have h' : (P.phiILift (WithLp.toLp 2 x, ψ (WithLp.toLp 2 x))).ofLp = 0 := by
        rw [hphiEq]; rfl
      exact h'
    have hSigns' : (∀ j ∈ activeY yBar, 0 < sIFn x j ∧ yFn x j = 0) ∧
        (∀ j ∉ activeY yBar, sIFn x j = 0 ∧ 0 < yFn x j) := by
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · have hs : 0 < sIFn x j := (hSigns j).1 hj
        have hc : sIFn x j * yFn x j = 0 := by
          rw [← P.phiI_inr_inr_apply x (yFn x) (lamIFn x) (sIFn x) j, hphi0]; rfl
        exact ⟨hs, (mul_eq_zero.mp hc).resolve_left hs.ne'⟩
      · have hy : 0 < yFn x j := (hSigns j).2 hj
        have hc : sIFn x j * yFn x j = 0 := by
          rw [← P.phiI_inr_inr_apply x (yFn x) (lamIFn x) (sIFn x) j, hphi0]; rfl
        exact ⟨(mul_eq_zero.mp hc).resolve_right hy.ne', hy⟩
    have hyNN : ∀ j, 0 ≤ yFn x j := fun j ↦ by
      by_cases hj : j ∈ activeY yBar
      · exact (hSigns'.1 j hj).2.ge
      · exact (hSigns'.2 j hj).2.le
    have hsNN : ∀ j, 0 ≤ sIFn x j := fun j ↦ by
      by_cases hj : j ∈ activeY yBar
      · exact (hSigns'.1 j hj).1.le
      · exact (hSigns'.2 j hj).1.ge
    have hkkt_x := (P.phiI_eq_zero_iff_innerKKT hyNN hsNN).mp hphi0
    have hact_x : activeY (yFn x) = activeY yBar := by
      ext j; simp only [mem_activeY_iff]
      by_cases hj : j ∈ activeY yBar
      · exact ⟨fun _ ↦ mem_activeY_iff.mp hj, fun _ ↦ (hSigns'.1 j hj).2⟩
      · exact ⟨fun h ↦ ((hSigns'.2 j hj).2.ne' h).elim,
          fun h ↦ (hj (mem_activeY_iff.mpr h)).elim⟩
    have hISCS_x : HasInnerStrictCompl (yFn x) (sIFn x) := fun j ↦ by
      by_cases hj : j ∈ activeY yBar
      · linarith [(hSigns'.1 j hj).1, hyNN j]
      · linarith [(hSigns'.2 j hj).2, hsNN j]
    have hILICQ_x : P.HasILICQ (yFn x) := (P.hasILICQ_of_activeY_eq hact_x).mpr hInn.2.1
    have hISOSC_x : P.HasISOSC (yFn x) := fun η hη hne ↦
      hInn.2.2.2 η ((P.tangentI_eq_of_activeY_eq hact_x) ▸ hη) hne
    have hOpt := P.mem_innerOptSet_of_innerKKT hkkt_x
    exact ⟨hkkt_x, P.unique_kktISet_at_of_isInnerNonDegenerate hkkt_x hact_x
      (fun j hj ↦ (hSigns'.1 j hj).1) hInn.2.1 hInn.2.2.2, hOpt,
      P.optimalValue_eq_of_mem_innerOptSet hOpt, hact_x, fun j hj ↦ (hSigns'.1 j hj).1,
      fun j hj ↦ hSigns'.2 j hj, hILICQ_x, ⟨hkkt_x, hILICQ_x, hISCS_x, hISOSC_x⟩⟩

/-- Global uniqueness of `KKT_I(x)` in a neighborhood of `x̄` under inner non-degeneracy
(`rem:isc_suff_cond`). -/
theorem unique_kktISet_near_isInnerNonDegenerate {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamIBar : Fin q → ℝ} {sIBar : Fin m → ℝ}
    (hInn : P.IsInnerNonDegenerate xBar yBar lamIBar sIBar) :
    ∀ᶠ x in 𝓝 xBar, ∃! t, t ∈ P.kktISet x := by
  obtain ⟨U, hU_open, hxBarU, yFn, lamIFn, sIFn, _, _, _, _, _, _, hProp⟩ :=
    P.exists_smooth_innerKKT_near_isInnerNonDegenerate hInn
  filter_upwards [hU_open.mem_nhds hxBarU] with x hx
  obtain ⟨hmem, huniq, _⟩ := hProp x hx
  exact ⟨(yFn x, lamIFn x, sIFn x), hmem, fun t ht ↦ by rwa [huniq] at ht⟩

/-- Under inner non-degeneracy at `(x̄, ȳ, λ̄_I, s̄_I)` with `x̄ ∈ X`, the Wolfe dual solution
mapping `S_D` is inner semicontinuous at `(x̄, ȳ, λ̄_I, s̄_I)` (`rem:isc_suff_cond`). -/
theorem isDualSolutionInnerSemicontinuous_of_isInnerNonDegenerate {xBar : Fin n → ℝ}
    {yBar : Fin m → ℝ} {lamIBar : Fin q → ℝ} {sIBar : Fin m → ℝ} (hxBar : xBar ∈ P.outerSet)
    (hInn : P.IsInnerNonDegenerate xBar yBar lamIBar sIBar) :
    P.IsDualSolutionInnerSemicontinuous xBar (yBar, lamIBar, sIBar) := by
  classical
  obtain ⟨U, hU_open, hxBarU, yFn, lamIFn, sIFn, hy0, hlam0, hs0, hyOn, hlamOn, hsOn, hProp⟩ :=
    P.exists_smooth_innerKKT_near_isInnerNonDegenerate hInn
  refine ⟨hxBar, P.kktISet_subset_dualInnerOptSet xBar hInn.1, fun xSeq hxSeq hxTend ↦ ?_⟩
  let tSeq : ℕ → (Fin m → ℝ) × (Fin q → ℝ) × (Fin m → ℝ) := fun k ↦
    if xSeq k ∈ U then (yFn (xSeq k), lamIFn (xSeq k), sIFn (xSeq k))
    else (P.nonempty_dualInnerOptSet (hxSeq k)).some
  refine ⟨tSeq, fun k ↦ ?_, ?_⟩
  · by_cases hk : xSeq k ∈ U
    · simp only [tSeq, hk, ↓reduceIte]
      exact P.kktISet_subset_dualInnerOptSet (xSeq k) (hProp (xSeq k) hk).1
    · simp only [tSeq, hk, ↓reduceIte]
      exact (P.nonempty_dualInnerOptSet (hxSeq k)).some_mem
  · let eOut := EuclideanSpace.equiv (Fin n) ℝ
    have hEq : tSeq =ᶠ[Filter.atTop] fun k ↦ (yFn (xSeq k), lamIFn (xSeq k), sIFn (xSeq k)) :=
      (hxTend.eventually (hU_open.mem_nhds hxBarU)).mono fun k hk ↦ by
        dsimp only [tSeq]; split_ifs with h
        · rfl
        · exact (h hk).elim
    have hU_nhds : eOut ⁻¹' U ∈ 𝓝 (WithLp.toLp 2 xBar) :=
      (hU_open.preimage eOut.continuous).mem_nhds hxBarU
    have hxE : Filter.Tendsto (fun k ↦ WithLp.toLp 2 (xSeq k)) Filter.atTop
        (𝓝 (WithLp.toLp 2 xBar)) := (eOut.symm.continuous.tendsto xBar).comp hxTend
    have hyT : Filter.Tendsto (fun k ↦ yFn (xSeq k)) Filter.atTop (𝓝 yBar) := by
      rw [← hy0]; exact ((EuclideanSpace.equiv (Fin m) ℝ).continuous.tendsto _).comp
        ((hyOn.continuousOn.continuousAt hU_nhds).tendsto.comp hxE)
    have hlamT : Filter.Tendsto (fun k ↦ lamIFn (xSeq k)) Filter.atTop (𝓝 lamIBar) := by
      rw [← hlam0]; exact ((EuclideanSpace.equiv (Fin q) ℝ).continuous.tendsto _).comp
        ((hlamOn.continuousOn.continuousAt hU_nhds).tendsto.comp hxE)
    have hsT : Filter.Tendsto (fun k ↦ sIFn (xSeq k)) Filter.atTop (𝓝 sIBar) := by
      rw [← hs0]; exact ((EuclideanSpace.equiv (Fin m) ℝ).continuous.tendsto _).comp
        ((hsOn.continuousOn.continuousAt hU_nhds).tendsto.comp hxE)
    exact (hyT.prodMk_nhds (hlamT.prodMk_nhds hsT)).congr' hEq.symm

end InnerIFT

/-! ### 3. Smoothness, First Derivative, and Reduced Hessian of `φ` -/

section ValueFunctionCalculus

variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

private lemma innerBlockMat_eq (yBar : Fin m → ℝ) : P.innerBlockMat yBar =
    Matrix.fromBlocks (-P.Q22) (Matrix.fromRows P.BI (activeYMat yBar))ᵀ
      (Matrix.fromRows P.BI (activeYMat yBar)) 0 := rfl

private lemma couplingTopBlock_eq (yBar : Fin m → ℝ) : P.couplingTopBlock yBar =
    Matrix.fromCols P.Q12 (Matrix.fromCols P.AIᵀ (0 : Matrix (Fin n) ↥(activeY yBar) ℝ)) := rfl

private lemma reducedHessian_eq (yBar : Fin m → ℝ) : P.reducedHessian yBar =
    P.Q11 - P.couplingTopBlock yBar * (P.innerBlockMat yBar)⁻¹ * (P.couplingTopBlock yBar)ᵀ :=
  rfl

private lemma fderiv_dotProduct_apply {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {f g : E → ι → ℝ} {x₀ : E} (hf : DifferentiableAt ℝ f x₀)
    (hg : DifferentiableAt ℝ g x₀) (v : E) : fderiv ℝ (fun x ↦ f x ⬝ᵥ g x) x₀ v =
      f x₀ ⬝ᵥ (fderiv ℝ g x₀ v) + (fderiv ℝ f x₀ v) ⬝ᵥ g x₀ := by
  let pr : ι → (ι → ℝ) →L[ℝ] ℝ := fun i ↦ ContinuousLinearMap.proj (R := ℝ) i
  have hsum : HasFDerivAt (fun x ↦ f x ⬝ᵥ g x)
      (∑ i : ι, (f x₀ i • ((pr i).comp (fderiv ℝ g x₀)) +
        g x₀ i • ((pr i).comp (fderiv ℝ f x₀)))) x₀ :=
    HasFDerivAt.fun_sum fun i _ ↦
      ((pr i).hasFDerivAt.comp x₀ hf.hasFDerivAt).fun_mul
        ((pr i).hasFDerivAt.comp x₀ hg.hasFDerivAt)
  rw [hsum.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, pr, dotProduct,
    Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma differentiableAt_dotProduct {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {f g : E → ι → ℝ} {x₀ : E} (hf : DifferentiableAt ℝ f x₀)
    (hg : DifferentiableAt ℝ g x₀) : DifferentiableAt ℝ (fun x ↦ f x ⬝ᵥ g x) x₀ :=
  DifferentiableAt.fun_sum fun i _ ↦
    ((differentiableAt_pi.mp hf) i).mul ((differentiableAt_pi.mp hg) i)

private lemma contDiffAt_dotProduct {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {f g : E → ι → ℝ} {k : ℕ∞ω} {x₀ : E}
    (hf : ContDiffAt ℝ k f x₀) (hg : ContDiffAt ℝ k g x₀) :
    ContDiffAt ℝ k (fun x ↦ f x ⬝ᵥ g x) x₀ :=
  ContDiffAt.sum fun i _ ↦ ((contDiffAt_pi.mp hf) i).mul ((contDiffAt_pi.mp hg) i)

private lemma contDiffAt_mulVec_comp {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [Fintype κ] (M : Matrix κ ι ℝ) {f : E → ι → ℝ} {k : ℕ∞ω} {x₀ : E}
    (hf : ContDiffAt ℝ k f x₀) : ContDiffAt ℝ k (fun x ↦ M *ᵥ f x) x₀ :=
  M.mulVecLin.toContinuousLinearMap.contDiff.contDiffAt.comp x₀ hf

private lemma hasFDerivAt_mulVec_comp {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] (M : Matrix κ ι ℝ) {f : E → ι → ℝ} {df : E →L[ℝ] (ι → ℝ)} {x₀ : E}
    (hf : HasFDerivAt f df x₀) :
    HasFDerivAt (fun x ↦ M *ᵥ f x) (M.mulVecLin.toContinuousLinearMap.comp df) x₀ :=
  M.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp x₀ hf

private lemma fderiv_mulVec_comp_apply {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] (M : Matrix κ ι ℝ) {f : E → ι → ℝ} {x₀ : E}
    (hf : DifferentiableAt ℝ f x₀) (v : E) :
    fderiv ℝ (fun x ↦ M *ᵥ f x) x₀ v = M *ᵥ (fderiv ℝ f x₀ v) :=
  DFunLike.congr_fun (hasFDerivAt_mulVec_comp M hf.hasFDerivAt).fderiv v

/-- Smoothness (`C^∞`) of the lifted optimal value function `euclidOptimalValue` at an inner
non-degenerate point `x̄`. -/
theorem contDiffAt_euclidOptimalValue {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamIBar : Fin q → ℝ} {sIBar : Fin m → ℝ}
    (hInn : P.IsInnerNonDegenerate xBar yBar lamIBar sIBar) :
    ContDiffAt ℝ ∞ P.euclidOptimalValue (WithLp.toLp 2 xBar) := by
  obtain ⟨U, hU_open, hxBarU, yFn, _, _, _, _, _, hyOn, _, _, hProp⟩ :=
    P.exists_smooth_innerKKT_near_isInnerNonDegenerate hInn
  let eOut := EuclideanSpace.equiv (Fin n) ℝ
  have hU_E_nhds : eOut ⁻¹' U ∈ 𝓝 (WithLp.toLp 2 xBar) :=
    (hU_open.preimage eOut.continuous).mem_nhds hxBarU
  have hev : P.euclidOptimalValue =ᶠ[𝓝 (WithLp.toLp 2 xBar)]
      fun x : EuclideanSpace ℝ (Fin n) ↦ P.obj x.ofLp (yFn x.ofLp) :=
    Filter.eventually_of_mem hU_E_nhds fun x hx ↦ (hProp x.ofLp hx).2.2.2.1
  have hyAt : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ yFn x.ofLp)
      (WithLp.toLp 2 xBar) :=
    (EuclideanSpace.equiv (Fin m) ℝ).contDiff.contDiffAt.comp _ (hyOn.contDiffAt hU_E_nhds)
  have hxAt : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp)
      (WithLp.toLp 2 xBar) := eOut.contDiff.contDiffAt
  have hObjAt : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ P.obj x.ofLp (yFn x.ofLp))
      (WithLp.toLp 2 xBar) := by
    simp only [obj_def]
    refine ((((contDiffAt_const.mul (contDiffAt_dotProduct hxAt
      (contDiffAt_mulVec_comp P.Q11 hxAt))).add
      (contDiffAt_dotProduct hxAt (contDiffAt_mulVec_comp P.Q12 hyAt))).sub
      (contDiffAt_const.mul (contDiffAt_dotProduct hyAt
        (contDiffAt_mulVec_comp P.Q22 hyAt)))).add
      (contDiffAt_dotProduct contDiffAt_const hxAt)).add
      (contDiffAt_dotProduct contDiffAt_const hyAt)
  exact hObjAt.congr_of_eventuallyEq hev

/-- First-order derivative formula for `euclidOptimalValue` on a neighborhood of `x̄` along any
local smooth `KKT_I` branch `(yFn, λ_I, s_I)` with constant zero pattern. -/
theorem fderiv_euclidOptimalValue_of_innerKKT_near {yFn : (Fin n → ℝ) → Fin m → ℝ}
    {lamIFn : (Fin n → ℝ) → Fin q → ℝ} {sIFn : (Fin n → ℝ) → Fin m → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hyDiff : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ yFn x.ofLp) x₀)
    (hkkt : P.InnerKKT x₀.ofLp (yFn x₀.ofLp) (lamIFn x₀.ofLp) (sIFn x₀.ofLp))
    (hVal : P.euclidOptimalValue =ᶠ[𝓝 x₀]
      fun x : EuclideanSpace ℝ (Fin n) ↦ P.obj x.ofLp (yFn x.ofLp))
    (hEq : ∀ᶠ x : EuclideanSpace ℝ (Fin n) in 𝓝 x₀,
      P.AI *ᵥ x.ofLp + P.BI *ᵥ yFn x.ofLp = P.bI)
    (hComp : ∀ j : Fin m,
      (∀ᶠ x : EuclideanSpace ℝ (Fin n) in 𝓝 x₀, yFn x.ofLp j = 0) ∨ sIFn x₀.ofLp j = 0)
    (v : EuclideanSpace ℝ (Fin n)) : fderiv ℝ P.euclidOptimalValue x₀ v =
      (P.Q11 *ᵥ x₀.ofLp + P.Q12 *ᵥ yFn x₀.ofLp + P.cx + P.AIᵀ *ᵥ lamIFn x₀.ofLp) ⬝ᵥ
        v.ofLp := by
  let xFn : EuclideanSpace ℝ (Fin n) → Fin n → ℝ := fun x ↦ x.ofLp
  let yFnE : EuclideanSpace ℝ (Fin n) → Fin m → ℝ := fun x ↦ yFn x.ofLp
  have hxDiff : DifferentiableAt ℝ xFn x₀ := (EuclideanSpace.equiv (Fin n) ℝ).differentiableAt
  have hxFderiv : ∀ w : EuclideanSpace ℝ (Fin n), fderiv ℝ xFn x₀ w = w.ofLp := fun w ↦
    DFunLike.congr_fun (EuclideanSpace.equiv (Fin n) ℝ).hasFDerivAt.fderiv w
  have hd1 : DifferentiableAt ℝ (fun x ↦ P.Q11 *ᵥ xFn x) x₀ :=
    (hasFDerivAt_mulVec_comp P.Q11 hxDiff.hasFDerivAt).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun x ↦ P.Q12 *ᵥ yFnE x) x₀ :=
    (hasFDerivAt_mulVec_comp P.Q12 hyDiff.hasFDerivAt).differentiableAt
  have hd3 : DifferentiableAt ℝ (fun x ↦ P.Q22 *ᵥ yFnE x) x₀ :=
    (hasFDerivAt_mulVec_comp P.Q22 hyDiff.hasFDerivAt).differentiableAt
  have hq11 : fderiv ℝ (fun x ↦ xFn x ⬝ᵥ (P.Q11 *ᵥ xFn x)) x₀ v =
      2 * ((P.Q11 *ᵥ x₀.ofLp) ⬝ᵥ v.ofLp) := by
    rw [fderiv_dotProduct_apply hxDiff hd1 v, fderiv_mulVec_comp_apply P.Q11 hxDiff v, hxFderiv v,
      show x₀.ofLp ⬝ᵥ (P.Q11 *ᵥ v.ofLp) = v.ofLp ⬝ᵥ (P.Q11 *ᵥ x₀.ofLp) by
        rw [dotProduct_mulVec, ← mulVec_transpose, P.Q11_isSymm.eq, dotProduct_comm],
      dotProduct_comm v.ofLp]; ring
  have hq12 : fderiv ℝ (fun x ↦ xFn x ⬝ᵥ (P.Q12 *ᵥ yFnE x)) x₀ v =
      (P.Q12 *ᵥ yFnE x₀) ⬝ᵥ v.ofLp + (P.Q12ᵀ *ᵥ x₀.ofLp) ⬝ᵥ (fderiv ℝ yFnE x₀ v) := by
    rw [fderiv_dotProduct_apply hxDiff hd2 v, fderiv_mulVec_comp_apply P.Q12 hyDiff v, hxFderiv v,
      dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm v.ofLp, add_comm]
  have hq22 : fderiv ℝ (fun x ↦ yFnE x ⬝ᵥ (P.Q22 *ᵥ yFnE x)) x₀ v =
      2 * ((P.Q22 *ᵥ yFnE x₀) ⬝ᵥ (fderiv ℝ yFnE x₀ v)) := by
    rw [fderiv_dotProduct_apply hyDiff hd3 v, fderiv_mulVec_comp_apply P.Q22 hyDiff v,
      show yFnE x₀ ⬝ᵥ (P.Q22 *ᵥ fderiv ℝ yFnE x₀ v) =
          fderiv ℝ yFnE x₀ v ⬝ᵥ (P.Q22 *ᵥ yFnE x₀) by
        rw [dotProduct_mulVec, ← mulVec_transpose, P.Q22_isSymm.eq, dotProduct_comm],
      dotProduct_comm (fderiv ℝ yFnE x₀ v)]; ring
  have hcx : fderiv ℝ (fun x ↦ P.cx ⬝ᵥ xFn x) x₀ v = P.cx ⬝ᵥ v.ofLp := by
    rw [fderiv_dotProduct_apply (differentiableAt_const _) hxDiff v, hxFderiv v,
      fderiv_const_apply, zero_apply, zero_dotProduct, add_zero]
  have hcy : fderiv ℝ (fun x ↦ P.cy ⬝ᵥ yFnE x) x₀ v = P.cy ⬝ᵥ (fderiv ℝ yFnE x₀ v) := by
    rw [fderiv_dotProduct_apply (differentiableAt_const _) hyDiff v, fderiv_const_apply,
      zero_apply, zero_dotProduct, add_zero]
  have hd_q11 : DifferentiableAt ℝ (fun x ↦ (1 / 2 : ℝ) * (xFn x ⬝ᵥ (P.Q11 *ᵥ xFn x))) x₀ :=
    (differentiableAt_const _).mul (differentiableAt_dotProduct hxDiff hd1)
  have hd_q12 := differentiableAt_dotProduct hxDiff hd2
  have hd_q22 : DifferentiableAt ℝ (fun x ↦ (1 / 2 : ℝ) * (yFnE x ⬝ᵥ (P.Q22 *ᵥ yFnE x))) x₀ :=
    (differentiableAt_const _).mul (differentiableAt_dotProduct hyDiff hd3)
  have hd_cx := differentiableAt_dotProduct (differentiableAt_const P.cx) hxDiff
  have hd_cy := differentiableAt_dotProduct (differentiableAt_const P.cy) hyDiff
  have hObj_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦ P.obj x.ofLp (yFn x.ofLp)) = fun x ↦
      (1 / 2 : ℝ) * (xFn x ⬝ᵥ (P.Q11 *ᵥ xFn x)) + xFn x ⬝ᵥ (P.Q12 *ᵥ yFnE x) -
        (1 / 2 : ℝ) * (yFnE x ⬝ᵥ (P.Q22 *ᵥ yFnE x)) + P.cx ⬝ᵥ xFn x + P.cy ⬝ᵥ yFnE x := rfl
  have hDerivObj : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ P.obj x.ofLp (yFn x.ofLp)) x₀ v =
      (P.Q11 *ᵥ x₀.ofLp + P.Q12 *ᵥ yFnE x₀ + P.cx) ⬝ᵥ v.ofLp +
      (-(P.Q22 *ᵥ yFnE x₀) + P.Q12ᵀ *ᵥ x₀.ofLp + P.cy) ⬝ᵥ (fderiv ℝ yFnE x₀ v) := by
    have hall : HasFDerivAt
        (fun x ↦ (1 / 2 : ℝ) * (xFn x ⬝ᵥ (P.Q11 *ᵥ xFn x)) + xFn x ⬝ᵥ (P.Q12 *ᵥ yFnE x) -
          (1 / 2 : ℝ) * (yFnE x ⬝ᵥ (P.Q22 *ᵥ yFnE x)) + P.cx ⬝ᵥ xFn x + P.cy ⬝ᵥ yFnE x)
        ((((fderiv ℝ (fun x ↦ (1 / 2 : ℝ) * (xFn x ⬝ᵥ (P.Q11 *ᵥ xFn x))) x₀ +
          fderiv ℝ (fun x ↦ xFn x ⬝ᵥ (P.Q12 *ᵥ yFnE x)) x₀) -
          fderiv ℝ (fun x ↦ (1 / 2 : ℝ) * (yFnE x ⬝ᵥ (P.Q22 *ᵥ yFnE x))) x₀) +
          fderiv ℝ (fun x ↦ P.cx ⬝ᵥ xFn x) x₀) +
          fderiv ℝ (fun x ↦ P.cy ⬝ᵥ yFnE x) x₀) x₀ :=
      (((hd_q11.hasFDerivAt.add hd_q12.hasFDerivAt).sub hd_q22.hasFDerivAt).add
        hd_cx.hasFDerivAt).add hd_cy.hasFDerivAt
    have hq11' : fderiv ℝ (fun x ↦ (1 / 2 : ℝ) * (xFn x ⬝ᵥ (P.Q11 *ᵥ xFn x))) x₀ v =
        (P.Q11 *ᵥ x₀.ofLp) ⬝ᵥ v.ofLp := by
      rw [fderiv_const_mul (differentiableAt_dotProduct hxDiff hd1), smul_apply,
        smul_eq_mul, hq11]; ring
    have hq22' : fderiv ℝ (fun x ↦ (1 / 2 : ℝ) * (yFnE x ⬝ᵥ (P.Q22 *ᵥ yFnE x))) x₀ v =
        (P.Q22 *ᵥ yFnE x₀) ⬝ᵥ (fderiv ℝ yFnE x₀ v) := by
      rw [fderiv_const_mul (differentiableAt_dotProduct hyDiff hd3), smul_apply,
        smul_eq_mul, hq22]; ring
    rw [hObj_eq, hall.fderiv]
    simp only [add_apply, sub_apply, hq11', hq12, hq22', hcx, hcy, add_dotProduct, neg_dotProduct]
    ring
  have hBI : P.AI *ᵥ v.ofLp + P.BI *ᵥ (fderiv ℝ yFnE x₀ v) = 0 := by
    have hf0 : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ P.AI *ᵥ xFn x + P.BI *ᵥ yFnE x) x₀ =
        0 := by rw [Filter.EventuallyEq.fderiv_eq hEq]; simp
    have hfd := DFunLike.congr_fun hf0 v
    rw [((hasFDerivAt_mulVec_comp P.AI hxDiff.hasFDerivAt).fun_add
      (hasFDerivAt_mulVec_comp P.BI hyDiff.hasFDerivAt)).fderiv] at hfd
    simpa [hxFderiv v] using hfd
  have hS_dy : sIFn x₀.ofLp ⬝ᵥ (fderiv ℝ yFnE x₀ v) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases hComp j with hyj | hsj
    · have h0 : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ yFnE x j) x₀ = 0 := by
        rw [Filter.EventuallyEq.fderiv_eq hyj]; simp
      have hpr := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).hasFDerivAt.comp
        x₀ hyDiff.hasFDerivAt).fderiv
      have hv0 := DFunLike.congr_fun h0 v
      rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ yFnE x j) =
        (ContinuousLinearMap.proj (R := ℝ) j) ∘ yFnE from rfl, hpr] at hv0
      change sIFn x₀.ofLp j *
        ((ContinuousLinearMap.proj (R := ℝ) j ∘L fderiv ℝ (fun x ↦ yFn x.ofLp) x₀) v) = 0
      rw [hv0]; simp
    · rw [hsj, zero_mul]
  have hKKT_eq : -(P.Q22 *ᵥ yFnE x₀) + P.Q12ᵀ *ᵥ x₀.ofLp + P.cy =
      -(P.BIᵀ *ᵥ lamIFn x₀.ofLp + sIFn x₀.ofLp) := by
    ext j; have hj := congrFun hkkt.2.2.2 j
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hj ⊢; linarith
  have hBI_eq : P.BI *ᵥ (fderiv ℝ yFnE x₀ v) = -(P.AI *ᵥ v.ofLp) :=
    eq_neg_of_add_eq_zero_right hBI
  have hBIs : (P.BIᵀ *ᵥ lamIFn x₀.ofLp + sIFn x₀.ofLp) ⬝ᵥ (fderiv ℝ yFnE x₀ v) =
      (P.BIᵀ *ᵥ lamIFn x₀.ofLp) ⬝ᵥ (fderiv ℝ yFnE x₀ v) := by
    rw [add_dotProduct, hS_dy, add_zero]
  have hBIs' : (P.BIᵀ *ᵥ lamIFn x₀.ofLp) ⬝ᵥ (fderiv ℝ yFnE x₀ v) =
      -(lamIFn x₀.ofLp ⬝ᵥ (P.AI *ᵥ v.ofLp)) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
      dotProduct_comm, hBI_eq, dotProduct_neg]
  rw [Filter.EventuallyEq.fderiv_eq hVal, hDerivObj, hKKT_eq, neg_dotProduct, hBIs, hBIs',
    neg_neg, show lamIFn x₀.ofLp ⬝ᵥ (P.AI *ᵥ v.ofLp) = (P.AIᵀ *ᵥ lamIFn x₀.ofLp) ⬝ᵥ v.ofLp by
      rw [dotProduct_mulVec, ← mulVec_transpose],
    ← add_dotProduct]

/-- Exact first-order Fréchet derivative of `euclidOptimalValue` at an inner non-degenerate
point `x̄`. -/
theorem fderiv_euclidOptimalValue_apply {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamIBar : Fin q → ℝ} {sIBar : Fin m → ℝ}
    (hInn : P.IsInnerNonDegenerate xBar yBar lamIBar sIBar) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ P.euclidOptimalValue (WithLp.toLp 2 xBar) v =
      (P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamIBar) ⬝ᵥ v.ofLp := by
  obtain ⟨U, hU_open, hxBarU, yFn, lamIFn, sIFn, hy0, hlam0, _, hyOn, _, _, hProp⟩ :=
    P.exists_smooth_innerKKT_near_isInnerNonDegenerate hInn
  let eOut := EuclideanSpace.equiv (Fin n) ℝ
  have hU_E_nhds : eOut ⁻¹' U ∈ 𝓝 (WithLp.toLp 2 xBar) :=
    (hU_open.preimage eOut.continuous).mem_nhds hxBarU
  have hyDiff : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ yFn x.ofLp)
      (WithLp.toLp 2 xBar) :=
    ((EuclideanSpace.equiv (Fin m) ℝ).contDiff.contDiffAt.comp _
      (hyOn.contDiffAt hU_E_nhds)).differentiableAt (by simp)
  have hf := P.fderiv_euclidOptimalValue_of_innerKKT_near hyDiff (hProp xBar hxBarU).1
    (Filter.eventually_of_mem hU_E_nhds fun x hx ↦ (hProp x.ofLp hx).2.2.2.1)
    (Filter.eventually_of_mem hU_E_nhds fun x hx ↦ (hProp x.ofLp hx).1.1.1)
    (fun j ↦ by
      by_cases hj : j ∈ activeY yBar
      · exact Or.inl <| Filter.eventually_of_mem hU_E_nhds fun x hx ↦
          mem_activeY_iff.mp ((hProp x.ofLp hx).2.2.2.2.1 ▸ hj)
      · exact Or.inr ((hProp xBar hxBarU).2.2.2.2.2.2.1 j hj).1) v
  simpa [hy0, hlam0] using hf

/-- Exact second-order Euclidean Hessian identification: under inner non-degeneracy at `x̄`,
`Optimization.hessianMatrix P.euclidOptimalValue (WithLp.toLp 2 x̄)` equals the reduced Hessian
`P.reducedHessian ȳ` (`eq:D2phi`). -/
theorem hessianMatrix_euclidOptimalValue_eq {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamIBar : Fin q → ℝ} {sIBar : Fin m → ℝ}
    (hInn : P.IsInnerNonDegenerate xBar yBar lamIBar sIBar) :
    Optimization.hessianMatrix P.euclidOptimalValue (WithLp.toLp 2 xBar) =
      P.reducedHessian yBar := by
  obtain ⟨U, hU_open, hxBarU, yFn, lamIFn, sIFn, _, _, _, hyOn, hlamOn, hsOn, hProp⟩ :=
    P.exists_smooth_innerKKT_near_isInnerNonDegenerate hInn
  let xBarE : EOut n := WithLp.toLp 2 xBar
  let eOut := EuclideanSpace.equiv (Fin n) ℝ
  let U_E := eOut ⁻¹' U
  have hU_E_nhds : U_E ∈ 𝓝 xBarE := (hU_open.preimage eOut.continuous).mem_nhds hxBarU
  have hyDiffOn : ∀ x ∈ U_E, DifferentiableAt ℝ (fun z : EOut n ↦ yFn z.ofLp) x := fun x hx ↦
    ((EuclideanSpace.equiv (Fin m) ℝ).contDiff.contDiffAt.comp _
      (hyOn.contDiffAt ((hU_open.preimage eOut.continuous).mem_nhds hx))).differentiableAt
      (by simp)
  have hlamDiff : DifferentiableAt ℝ (fun z : EOut n ↦ lamIFn z.ofLp) xBarE :=
    ((EuclideanSpace.equiv (Fin q) ℝ).contDiff.contDiffAt.comp _
      (hlamOn.contDiffAt hU_E_nhds)).differentiableAt (by simp)
  have hsDiff : DifferentiableAt ℝ (fun z : EOut n ↦ sIFn z.ofLp) xBarE :=
    ((EuclideanSpace.equiv (Fin m) ℝ).contDiff.contDiffAt.comp _
      (hsOn.contDiffAt hU_E_nhds)).differentiableAt (by simp)
  have hyDiff := hyDiffOn xBarE hxBarU
  have hxDiff : DifferentiableAt ℝ (fun z : EOut n ↦ z.ofLp) xBarE := eOut.differentiableAt
  have hcd2 : ContDiffAt ℝ 2 P.euclidOptimalValue xBarE :=
    (P.contDiffAt_euclidOptimalValue hInn).of_le (WithTop.coe_le_coe.mpr le_top)
  have hfd2 : DifferentiableAt ℝ (fderiv ℝ P.euclidOptimalValue) xBarE :=
    (hcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  ext j k; rw [Optimization.hessianMatrix_apply]
  let ej : EOut n := EuclideanSpace.single j (1 : ℝ)
  let ek : EOut n := EuclideanSpace.single k (1 : ℝ)
  have h_ev : fderiv ℝ (fderiv ℝ P.euclidOptimalValue) xBarE ej ek =
      fderiv ℝ (fun z : EOut n ↦ fderiv ℝ P.euclidOptimalValue z ek) xBarE ej :=
    (DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ ℝ ek).hasFDerivAt.comp xBarE
      hfd2.hasFDerivAt).fderiv) ej).symm
  have hFderivNear : (fun z : EOut n ↦ fderiv ℝ P.euclidOptimalValue z ek) =ᶠ[𝓝 xBarE]
      fun z ↦ (P.Q11 *ᵥ z.ofLp + P.Q12 *ᵥ yFn z.ofLp + P.cx + P.AIᵀ *ᵥ lamIFn z.ofLp) ⬝ᵥ
        ek.ofLp := by
    filter_upwards [hU_E_nhds] with z hz
    have hU_z : U_E ∈ 𝓝 z := (hU_open.preimage eOut.continuous).mem_nhds hz
    refine P.fderiv_euclidOptimalValue_of_innerKKT_near (hyDiffOn z hz) (hProp z.ofLp hz).1
      (Filter.eventually_of_mem hU_z fun w hw ↦ (hProp w.ofLp hw).2.2.2.1)
      (Filter.eventually_of_mem hU_z fun w hw ↦ (hProp w.ofLp hw).1.1.1) (fun l ↦ ?_) ek
    by_cases hl : l ∈ activeY yBar
    · exact Or.inl <| Filter.eventually_of_mem hU_z fun w hw ↦
        mem_activeY_iff.mp ((hProp w.ofLp hw).2.2.2.2.1 ▸ hl)
    · exact Or.inr ((hProp z.ofLp hz).2.2.2.2.2.2.1 l hl).1
  let dx : Fin n → ℝ := ej.ofLp
  let dy : Fin m → ℝ := fderiv ℝ (fun z : EOut n ↦ yFn z.ofLp) xBarE ej
  let dlam : Fin q → ℝ := fderiv ℝ (fun z : EOut n ↦ lamIFn z.ofLp) xBarE ej
  let ds : Fin m → ℝ := fderiv ℝ (fun z : EOut n ↦ sIFn z.ofLp) xBarE ej
  have hdx : fderiv ℝ (fun z : EOut n ↦ z.ofLp) xBarE ej = dx :=
    DFunLike.congr_fun eOut.hasFDerivAt.fderiv ej
  have hLin := (((hasFDerivAt_mulVec_comp P.Q11 hxDiff.hasFDerivAt).fun_add
    (hasFDerivAt_mulVec_comp P.Q12 hyDiff.hasFDerivAt)).add_const P.cx).fun_add
    (hasFDerivAt_mulVec_comp P.AIᵀ hlamDiff.hasFDerivAt)
  have h_second : fderiv ℝ (fderiv ℝ P.euclidOptimalValue) xBarE ej ek =
      (P.Q11 *ᵥ dx + P.Q12 *ᵥ dy + P.AIᵀ *ᵥ dlam) ⬝ᵥ ek.ofLp := by
    rw [h_ev, hFderivNear.fderiv_eq, fderiv_dotProduct_apply hLin.differentiableAt
      (differentiableAt_const ek.ofLp) ej, fderiv_const_apply, zero_apply, dotProduct_zero,
      zero_add, hLin.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply, hdx]; rfl
  have h_stat_d : -(P.Q22 *ᵥ dy) + P.Q12ᵀ *ᵥ dx + P.BIᵀ *ᵥ dlam + ds = 0 := by
    have hEq0 : (fun z : EOut n ↦ -(P.Q22 *ᵥ yFn z.ofLp) + P.Q12ᵀ *ᵥ z.ofLp + P.cy +
        P.BIᵀ *ᵥ lamIFn z.ofLp + sIFn z.ofLp) =ᶠ[𝓝 xBarE] 0 :=
      Filter.eventually_of_mem hU_E_nhds fun z hz ↦ (hProp z.ofLp hz).1.2.2.2
    have hfd0 : fderiv ℝ (fun z : EOut n ↦ -(P.Q22 *ᵥ yFn z.ofLp) + P.Q12ᵀ *ᵥ z.ofLp + P.cy +
        P.BIᵀ *ᵥ lamIFn z.ofLp + sIFn z.ofLp) xBarE = 0 := by rw [hEq0.fderiv_eq]; simp
    have hS := (((hasFDerivAt_mulVec_comp P.Q22 hyDiff.hasFDerivAt).fun_neg.fun_add
      (hasFDerivAt_mulVec_comp P.Q12ᵀ hxDiff.hasFDerivAt)).add_const P.cy).fun_add
      (hasFDerivAt_mulVec_comp P.BIᵀ hlamDiff.hasFDerivAt) |>.fun_add hsDiff.hasFDerivAt
    rw [hS.fderiv] at hfd0
    have h1 := DFunLike.congr_fun hfd0 ej
    simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, hdx] at h1
    exact h1
  have h_feas_d : P.AI *ᵥ dx + P.BI *ᵥ dy = 0 := by
    have hEq0 : (fun z : EOut n ↦ P.AI *ᵥ z.ofLp + P.BI *ᵥ yFn z.ofLp) =ᶠ[𝓝 xBarE]
        fun _ ↦ P.bI := Filter.eventually_of_mem hU_E_nhds fun z hz ↦ (hProp z.ofLp hz).1.1.1
    have hfd0 : fderiv ℝ (fun z : EOut n ↦ P.AI *ᵥ z.ofLp + P.BI *ᵥ yFn z.ofLp) xBarE = 0 := by
      rw [hEq0.fderiv_eq]; simp
    rw [((hasFDerivAt_mulVec_comp P.AI hxDiff.hasFDerivAt).fun_add
      (hasFDerivAt_mulVec_comp P.BI hyDiff.hasFDerivAt)).fderiv] at hfd0
    have h1 := DFunLike.congr_fun hfd0 ej
    simp only [add_apply, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply, hdx] at h1
    exact h1
  have h_dy_act : ∀ l ∈ activeY yBar, dy l = 0 := fun l hl ↦ by
    have hEq0 : (fun z : EOut n ↦ yFn z.ofLp l) =ᶠ[𝓝 xBarE] 0 :=
      Filter.eventually_of_mem hU_E_nhds fun z hz ↦
        mem_activeY_iff.mp ((hProp z.ofLp hz).2.2.2.2.1 ▸ hl)
    have h0 : fderiv ℝ (fun z : EOut n ↦ yFn z.ofLp l) xBarE = 0 := by rw [hEq0.fderiv_eq]; simp
    have hpr := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) l).hasFDerivAt.comp
      xBarE hyDiff.hasFDerivAt).fderiv
    have hv0 := DFunLike.congr_fun h0 ej
    rw [show (fun z : EOut n ↦ yFn z.ofLp l) =
      (ContinuousLinearMap.proj (R := ℝ) l) ∘ (fun z : EOut n ↦ yFn z.ofLp) from rfl, hpr] at hv0
    exact hv0
  have h_ds_inact : ∀ l ∉ activeY yBar, ds l = 0 := fun l hl ↦ by
    have hEq0 : (fun z : EOut n ↦ sIFn z.ofLp l) =ᶠ[𝓝 xBarE] 0 :=
      Filter.eventually_of_mem hU_E_nhds fun z hz ↦ ((hProp z.ofLp hz).2.2.2.2.2.2.1 l hl).1
    have h0 : fderiv ℝ (fun z : EOut n ↦ sIFn z.ofLp l) xBarE = 0 := by rw [hEq0.fderiv_eq]; simp
    have hpr := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) l).hasFDerivAt.comp
      xBarE hsDiff.hasFDerivAt).fderiv
    have hv0 := DFunLike.congr_fun h0 ej
    rw [show (fun z : EOut n ↦ sIFn z.ofLp l) =
      (ContinuousLinearMap.proj (R := ℝ) l) ∘ (fun z : EOut n ↦ sIFn z.ofLp) from rfl, hpr] at hv0
    exact hv0
  let du : ↥(activeY yBar) → ℝ := fun l ↦ ds l.1
  have h_ds_eq : (activeYMat yBar)ᵀ *ᵥ du = ds := by
    ext l; rw [activeYMat_transpose_mulVec]; split_ifs with hl
    · rfl
    · exact (h_ds_inact l hl).symm
  let w : (Fin m ⊕ (Fin q ⊕ ↥(activeY yBar))) → ℝ := Sum.elim dy (Sum.elim dlam du)
  have hK22_w : P.innerBlockMat yBar *ᵥ w = -((P.couplingTopBlock yBar)ᵀ *ᵥ dx) := by
    have h1 : P.innerBlockMat yBar *ᵥ w =
        Sum.elim (-P.Q22 *ᵥ dy + (P.BIᵀ *ᵥ dlam + (activeYMat yBar)ᵀ *ᵥ du))
          (Sum.elim (P.BI *ᵥ dy) (activeYMat yBar *ᵥ dy)) := by
      dsimp only [w]
      rw [P.innerBlockMat_eq, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        Matrix.transpose_fromRows, Matrix.fromCols_mulVec_sumElim, Matrix.fromRows_mulVec,
        Matrix.zero_mulVec, add_zero]
    rw [h1, h_ds_eq]; ext (l | i | l)
    · have hl := congrFun h_stat_d l
      have hr : ((P.couplingTopBlock yBar)ᵀ *ᵥ dx) (Sum.inl l) = (P.Q12ᵀ *ᵥ dx) l := rfl
      simp only [Sum.elim_inl, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Matrix.neg_mulVec,
        hr] at hl ⊢
      linarith
    · have hi := congrFun h_feas_d i
      have hr : ((P.couplingTopBlock yBar)ᵀ *ᵥ dx) (Sum.inr (Sum.inl i)) = (P.AI *ᵥ dx) i := rfl
      simp only [Sum.elim_inr, Sum.elim_inl, Pi.add_apply, Pi.neg_apply, Pi.zero_apply,
        hr] at hi ⊢
      linarith
    · have hr : ((P.couplingTopBlock yBar)ᵀ *ᵥ dx) (Sum.inr (Sum.inr l)) = 0 := by
        simp [P.couplingTopBlock_eq, Matrix.transpose_fromCols, Matrix.fromRows_mulVec,
          Matrix.transpose_zero, Matrix.zero_mulVec]
      simp [hr, activeYMat_mulVec, h_dy_act l.1 l.2]
  have hK22_det : IsUnit (P.innerBlockMat yBar).det := (Matrix.isUnit_iff_isUnit_det _).mp
    (P.isUnit_innerBlockMat_of_hasILICQ_of_hasISOSC hInn.2.1 hInn.2.2.2)
  have hw_eq : w = -((P.innerBlockMat yBar)⁻¹ *ᵥ ((P.couplingTopBlock yBar)ᵀ *ᵥ dx)) := by
    have h := congrArg ((P.innerBlockMat yBar)⁻¹ *ᵥ ·) hK22_w
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hK22_det, Matrix.one_mulVec,
      Matrix.mulVec_neg] at h
  have hCoup : P.Q12 *ᵥ dy + P.AIᵀ *ᵥ dlam = P.couplingTopBlock yBar *ᵥ w := by
    dsimp only [w]; rw [P.couplingTopBlock_eq, Matrix.fromCols_mulVec_sumElim,
      Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec, add_zero]
  rw [h_second, add_assoc, hCoup, hw_eq, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← sub_eq_add_neg, ← Matrix.sub_mulVec, ← P.reducedHessian_eq]
  have hej : dx = Pi.single j 1 := by
    ext i; simp [dx, ej, PiLp.ofLp_single]
  have hek : ek.ofLp = Pi.single k 1 := by
    ext i; simp [ek, EuclideanSpace.single, Pi.single_apply]
  rw [hej, hek, dotProduct_single, mul_one, mulVec_single_one]
  exact (congrFun (congrFun (P.reducedHessian_isSymm yBar).eq k) j).symm

end ValueFunctionCalculus

/-! ### 4. Outer Critical Cone, Remark, Theorem 2.7, and Example 2.9 -/

section Meaningfulness

variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

/-- Outer critical cone `C(x̄)` (`MinMax.tex:590-592`): directions `d` orthogonal to `∇φ(x̄)`,
tangent to `A_O x = b_O`, and nonnegative on active coordinates `I_{x̄}`. -/
def outerCriticalCone (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) (lamI : Fin q → ℝ) :
    Set (Fin n → ℝ) :=
  {d | (P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ d = 0 ∧
    P.AO *ᵥ d = 0 ∧ ∀ i ∈ activeX xBar, 0 ≤ d i}

theorem outerCriticalCone_def (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) (lamI : Fin q → ℝ) :
    P.outerCriticalCone xBar yBar lamI =
      {d | (P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ d = 0 ∧
        P.AO *ᵥ d = 0 ∧ ∀ i ∈ activeX xBar, 0 ≤ d i} := rfl

@[simp, grind =]
theorem mem_outerCriticalCone_iff {xBar : Fin n → ℝ} {yBar : Fin m → ℝ} {lamI : Fin q → ℝ}
    {d : Fin n → ℝ} : d ∈ P.outerCriticalCone xBar yBar lamI ↔
      (P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ d = 0 ∧
        P.AO *ᵥ d = 0 ∧ ∀ i ∈ activeX xBar, 0 ≤ d i := Iff.rfl

theorem zero_mem_outerCriticalCone (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) (lamI : Fin q → ℝ) :
    (0 : Fin n → ℝ) ∈ P.outerCriticalCone xBar yBar lamI := by simp

theorem smul_mem_outerCriticalCone {xBar : Fin n → ℝ} {yBar : Fin m → ℝ} {lamI : Fin q → ℝ}
    {d : Fin n → ℝ} {t : ℝ} (ht : 0 ≤ t) (hd : d ∈ P.outerCriticalCone xBar yBar lamI) :
    t • d ∈ P.outerCriticalCone xBar yBar lamI :=
  ⟨by rw [dotProduct_smul, hd.1, smul_zero],
   by rw [Matrix.mulVec_smul, hd.2.1, smul_zero], fun i hi ↦ mul_nonneg ht (hd.2.2 i hi)⟩

private lemma grad_eq_of_outerKKT {xBar : Fin n → ℝ} {yBar : Fin m → ℝ} {lamO : Fin p → ℝ}
    {sO : Fin n → ℝ} {lamI : Fin q → ℝ} (hOut : P.OuterKKT xBar yBar lamO sO lamI) :
    P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI = sO - P.AOᵀ *ᵥ lamO := by
  ext i; have hi := congrFun hOut.2.2.2 i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢; linarith

private lemma dotProduct_grad_nonneg_of_outerKKT_dir {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamO : Fin p → ℝ} {sO : Fin n → ℝ} {lamI : Fin q → ℝ}
    (hOut : P.OuterKKT xBar yBar lamO sO lamI) {d : Fin n → ℝ}
    (hAO : P.AO *ᵥ d = 0) (hact : ∀ i ∈ activeX xBar, 0 ≤ d i) :
    0 ≤ (P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ d := by
  rw [P.grad_eq_of_outerKKT hOut, sub_dotProduct,
    show (P.AOᵀ *ᵥ lamO) ⬝ᵥ d = 0 by
      rw [mulVec_transpose, ← dotProduct_mulVec, hAO, dotProduct_zero], sub_zero]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  by_cases hi : i ∈ activeX xBar
  · exact mul_nonneg (hOut.2.1 i) (hact i hi)
  · have hs0 : sO i = 0 := (mul_eq_zero.mp (hOut.2.2.1 i)).resolve_left (by simpa using hi)
    rw [hs0, zero_mul]

/-- Under outer KKT and `(OSCS)`, the outer critical cone is contained in `T(x̄, X)`. -/
theorem outerCriticalCone_subset_tangentO_of_outerKKT_of_strictCompl {xBar : Fin n → ℝ}
    {yBar : Fin m → ℝ} {lamO : Fin p → ℝ} {sO : Fin n → ℝ} {lamI : Fin q → ℝ}
    (hOut : P.OuterKKT xBar yBar lamO sO lamI) (hOSCS : HasOuterStrictCompl xBar sO) :
    P.outerCriticalCone xBar yBar lamI ⊆ (P.tangentO xBar : Set (Fin n → ℝ)) := by
  intro d hd; rw [SetLike.mem_coe, P.mem_tangentO_iff]; refine ⟨hd.2.1, fun i hi ↦ ?_⟩
  have hs_dot : sO ⬝ᵥ d = 0 := by
    have h0 := hd.1
    rw [P.grad_eq_of_outerKKT hOut, sub_dotProduct,
      show (P.AOᵀ *ᵥ lamO) ⬝ᵥ d = 0 by
        rw [mulVec_transpose, ← dotProduct_mulVec, hd.2.1, dotProduct_zero], sub_zero] at h0
    exact h0
  have hterms : ∀ l ∈ (Finset.univ : Finset (Fin n)), 0 ≤ sO l * d l := fun l _ ↦ by
    by_cases hl : l ∈ activeX xBar
    · exact mul_nonneg (hOut.2.1 l) (hd.2.2 l hl)
    · have hs0 : sO l = 0 := (mul_eq_zero.mp (hOut.2.2.1 l)).resolve_left (by simpa using hl)
      rw [hs0, zero_mul]
  have hl0 := (Finset.sum_eq_zero_iff_of_nonneg hterms).mp hs_dot i (Finset.mem_univ i)
  have hsPos : 0 < sO i := by have hx0 := mem_activeX_iff.mp hi; linarith [hOSCS i]
  exact (mul_eq_zero.mp hl0).resolve_left hsPos.ne'

private lemma second_order_taylor_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {x : E} (hdiff : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ h z)
    (hdiff2 : DifferentiableAt ℝ (fderiv ℝ h) x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, |h y - h x - fderiv ℝ h x (y - x) -
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ h) x (y - x) (y - x)| ≤ ε * ‖y - x‖ ^ 2 := by
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff.1 hdiff
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.eventually_nhds_iff.1
    (Asymptotics.isLittleO_iff.1 hdiff2.hasFDerivAt.isLittleO hε)
  refine Metric.eventually_nhds_iff.2 ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy ↦ ?_⟩
  let v := y - x; let H := fderiv ℝ (fderiv ℝ h) x
  have hvn : ‖v‖ < min r₁ r₂ := by rwa [dist_eq_norm] at hy
  let φ : ℝ → ℝ := fun t ↦ h (x + t • v) - h x - t * fderiv ℝ h x v - (t ^ 2 / 2) * H v v
  let φ' : ℝ → ℝ := fun t ↦ (fderiv ℝ h (x + t • v) - fderiv ℝ h x - H (t • v)) v
  have hdt : ∀ {t r : ℝ}, 0 ≤ t → t ≤ 1 → min r₁ r₂ ≤ r → dist (x + t • v) x < r := by
    intro t r h0 h1 hr
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg v) h1).trans_lt (hvn.trans_le hr)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
    have hlin : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ h x v) (fderiv ℝ h x v) t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const (fderiv ℝ h x v)
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert ((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).div_const 2 using 1 <;>
        [ext s; skip] <;> ring
    exact ((((hb₁ (hdt ht.1 ht.2 (min_le_left _ _))).hasFDerivAt.comp_hasDerivAt t
      hline).sub_const (h x)).fun_sub hlin).fun_sub (hsq.mul_const (H v v)) |>.congr_deriv
        (by simp [φ', map_smul])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
  have hφ1 : φ 1 - φ 0 = h y - h x - fderiv ℝ h x v - (1 / 2 : ℝ) * H v v := by simp [φ, v]
  rw [sub_zero, div_one, hφ1] at hslope
  have hbd : ‖fderiv ℝ h (x + c • v) - fderiv ℝ h x - H (c • v)‖ ≤ ε * ‖c • v‖ := by
    simpa only [add_sub_cancel_left] using hb₂ (hdt hc.1.le hc.2.le (min_le_right _ _))
  have hcv : ‖c • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.1.le]
    exact mul_le_of_le_one_left (norm_nonneg v) hc.2.le
  rw [← hslope, ← Real.norm_eq_abs]
  calc ‖φ' c‖ ≤ ‖fderiv ℝ h (x + c • v) - fderiv ℝ h x - H (c • v)‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (ε * ‖c • v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hbd (norm_nonneg v)
    _ ≤ (ε * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcv hε.le) (norm_nonneg v)
    _ = ε * ‖v‖ ^ 2 := by ring

private lemma tendsto_slope_along_seq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x u : E} {y : ℕ → E} (hg : DifferentiableAt ℝ g x)
    (hy : Filter.Tendsto y Filter.atTop (𝓝 x)) (hne : ∀ k, y k ≠ x)
    (hu : Filter.Tendsto (fun k ↦ ‖y k - x‖⁻¹ • (y k - x)) Filter.atTop (𝓝 u)) :
    Filter.Tendsto (fun k ↦ (g (y k) - g x) / ‖y k - x‖) Filter.atTop (𝓝 (fderiv ℝ g x u)) := by
  have h1 : Filter.Tendsto (fun k ↦ (g (y k) - g x - fderiv ℝ g x (y k - x)) / ‖y k - x‖)
      Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (hy.eventually (Asymptotics.isLittleO_iff.1 hg.hasFDerivAt.isLittleO (half_pos hε)))
    refine ⟨N, fun k hk ↦ ?_⟩
    have ht : 0 < ‖y k - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne k))
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos ht, div_lt_iff₀ ht]
    have := hN k hk; rw [Real.norm_eq_abs] at this
    linarith [mul_lt_mul_of_pos_right (half_lt_self hε) ht]
  simpa only [zero_add] using (h1.add (((fderiv ℝ g x).continuous.tendsto u).comp hu)).congr
    fun k ↦ by
      have ht : ‖y k - x‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hne k))
      dsimp only [Function.comp_apply]; rw [map_smul, smul_eq_mul]; field_simp [ht]; ring

/-- Local quadratic growth of `φ` on `X` under inner non-degeneracy, outer KKT, and positive
definiteness of the reduced Hessian `Q_11'` on the outer critical cone (without requiring
`OLICQ` or `OSCS`, `MinMax.tex:588-593`). -/
theorem exists_quadratic_growth_of_outerCriticalCone_pos {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamO : Fin p → ℝ} {sO : Fin n → ℝ} {lamI : Fin q → ℝ} {sI : Fin m → ℝ}
    (hInn : P.IsInnerNonDegenerate xBar yBar lamI sI)
    (hOut : P.OuterKKT xBar yBar lamO sO lamI)
    (hCC : ∀ d ∈ P.outerCriticalCone xBar yBar lamI, d ≠ 0 →
      0 < d ⬝ᵥ (P.reducedHessian yBar *ᵥ d)) :
    ∃ c > 0, ∀ᶠ x in 𝓝 (WithLp.toLp 2 xBar), x.ofLp ∈ P.outerSet →
      P.optimalValue xBar + c * ‖x - WithLp.toLp 2 xBar‖ ^ 2 ≤ P.optimalValue x.ofLp := by
  let xBarE : EOut n := WithLp.toLp 2 xBar
  by_contra hnot; push Not at hnot
  have hseq : ∀ k : ℕ, ∃ x : EOut n, dist x xBarE < 1 / ((k : ℝ) + 1) ∧
      x.ofLp ∈ P.outerSet ∧ P.optimalValue x.ofLp <
        P.optimalValue xBar + (1 / ((k : ℝ) + 1)) * ‖x - xBarE‖ ^ 2 := fun k ↦ by
    have hp : (0 : ℝ) < 1 / ((k : ℝ) + 1) := one_div_pos.mpr (Nat.cast_add_one_pos k)
    obtain ⟨x, ⟨hxX, hlt⟩, hb⟩ :=
      ((hnot _ hp).and_eventually (Metric.ball_mem_nhds xBarE hp)).exists
    exact ⟨x, Metric.mem_ball.1 hb, hxX, hlt⟩
  choose xSeq hxDist hxFeas hxLt using hseq
  have hxNe : ∀ k, xSeq k ≠ xBarE := fun k h0 ↦ by
    have := hxLt k; rw [h0, sub_self, norm_zero, sq, mul_zero, mul_zero, add_zero] at this
    exact lt_irrefl _ this
  have hxTend : Filter.Tendsto xSeq Filter.atTop (𝓝 xBarE) := tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hxDist k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  let uSeq : ℕ → EOut n := fun k ↦ ‖xSeq k - xBarE‖⁻¹ • (xSeq k - xBarE)
  obtain ⟨u, huMem, φ, hφMono, huTend⟩ := (isCompact_sphere (0 : EOut n) 1).tendsto_subseq
    (x := uSeq) fun k ↦ by
      simp [uSeq, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 (hxNe k)))]
  have huNe : u ≠ 0 := fun h0 ↦ by
    rw [Metric.mem_sphere, h0, dist_self] at huMem; norm_num at huMem
  have huOfNe : u.ofLp ≠ 0 := fun h0 ↦ huNe (by ext i; exact congrFun h0 i)
  have hxφTend : Filter.Tendsto (fun k ↦ xSeq (φ k)) Filter.atTop (𝓝 xBarE) :=
    hxTend.comp hφMono.tendsto_atTop
  have hAO_u : P.AO *ᵥ u.ofLp = 0 := by
    have hconst : (fun k ↦ P.AO *ᵥ (uSeq (φ k)).ofLp) = 0 := by
      ext k i
      have h1 : P.AO *ᵥ (xSeq (φ k)).ofLp - P.AO *ᵥ xBar = 0 := by
        rw [(hxFeas (φ k)).1, hOut.1.1, sub_self]
      have h2 := congrFun h1 i
      simp only [uSeq, WithLp.ofLp_smul, WithLp.ofLp_sub, Matrix.mulVec_smul, Matrix.mulVec_sub,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2 ⊢; rw [h2, mul_zero]
    have hcont : Continuous (fun v : EOut n ↦ P.AO *ᵥ v.ofLp) :=
      (P.AO.mulVecLin.toContinuousLinearMap.comp
        (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap).continuous
    have htend : Filter.Tendsto (fun k ↦ P.AO *ᵥ (uSeq (φ k)).ofLp) Filter.atTop
        (𝓝 (P.AO *ᵥ u.ofLp)) := (hcont.tendsto u).comp huTend
    rw [hconst] at htend; exact tendsto_nhds_unique htend tendsto_const_nhds
  have hAct_u : ∀ i ∈ activeX xBar, 0 ≤ u.ofLp i := fun i hi ↦ by
    have hc : ContinuousAt (fun v : EOut n ↦ v.ofLp i) u :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt
    refine ge_of_tendsto (hc.tendsto.comp huTend) (Filter.Eventually.of_forall fun k ↦ ?_)
    change 0 ≤ ‖xSeq (φ k) - xBarE‖⁻¹ * ((xSeq (φ k)).ofLp i - xBar i)
    rw [mem_activeX_iff.mp hi, sub_zero]
    exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) ((hxFeas (φ k)).2 i)
  have hcd : ContDiffAt ℝ 2 P.euclidOptimalValue xBarE :=
    (P.contDiffAt_euclidOptimalValue hInn).of_le (WithTop.coe_le_coe.mpr le_top)
  have hdiff1 := hcd.differentiableAt (by norm_num)
  have hGrad_u_le : (P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ u.ofLp ≤ 0 := by
    have hrhs : Filter.Tendsto (fun k ↦ (1 / ((φ k : ℝ) + 1)) * ‖xSeq (φ k) - xBarE‖)
        Filter.atTop (𝓝 0) := by
      have hA := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφMono.tendsto_atTop
      have hB : Filter.Tendsto (fun k ↦ ‖xSeq (φ k) - xBarE‖) Filter.atTop (𝓝 0) := by
        simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.1 hxφTend
      simpa only [Function.comp_apply, mul_zero] using hA.mul hB
    have hle := le_of_tendsto_of_tendsto (tendsto_slope_along_seq hdiff1 hxφTend
      (fun k ↦ hxNe (φ k)) huTend) hrhs (Filter.Eventually.of_forall fun k ↦ by
      have ht : 0 < ‖xSeq (φ k) - xBarE‖ := norm_pos_iff.2 (sub_ne_zero.2 (hxNe (φ k)))
      dsimp only; rw [div_le_iff₀ ht]; have hlt := hxLt (φ k)
      change P.euclidOptimalValue (xSeq (φ k)) <
        P.euclidOptimalValue xBarE + (1 / ((φ k : ℝ) + 1)) * ‖xSeq (φ k) - xBarE‖ ^ 2 at hlt
      nlinarith)
    rwa [P.fderiv_euclidOptimalValue_apply hInn u] at hle
  have hu_cone : u.ofLp ∈ P.outerCriticalCone xBar yBar lamI :=
    ⟨le_antisymm hGrad_u_le (P.dotProduct_grad_nonneg_of_outerKKT_dir hOut hAO_u hAct_u),
      hAO_u, hAct_u⟩
  set α : ℝ := u.ofLp ⬝ᵥ (P.reducedHessian yBar *ᵥ u.ofLp)
  have hα : 0 < α := hCC u.ofLp hu_cone huOfNe
  have hT_ev := hxφTend.eventually <| second_order_taylor_bound
    ((hcd.eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))
    ((hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    (by positivity : 0 < α / 8)
  have hH_ev : ∀ᶠ k in Filter.atTop,
      α / 2 < (uSeq (φ k)).ofLp ⬝ᵥ (P.reducedHessian yBar *ᵥ (uSeq (φ k)).ofLp) := by
    have hcont : Continuous fun v : EOut n ↦ v.ofLp ⬝ᵥ (P.reducedHessian yBar *ᵥ v.ofLp) :=
      (EuclideanSpace.equiv (Fin n) ℝ).continuous.dotProduct
        ((P.reducedHessian yBar).mulVecLin.toContinuousLinearMap.comp
          (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap).continuous
    exact ((hcont.tendsto u).comp huTend).eventually (Ioi_mem_nhds (half_lt_self hα))
  have hc_ev : ∀ᶠ k in Filter.atTop, 1 / ((φ k : ℝ) + 1) < α / 8 :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφMono.tendsto_atTop).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < α / 8))
  obtain ⟨k, hTk, hHk, hck⟩ := (hT_ev.and (hH_ev.and hc_ev)).exists
  have hgrad_nn : 0 ≤ fderiv ℝ P.euclidOptimalValue xBarE (xSeq (φ k) - xBarE) := by
    rw [P.fderiv_euclidOptimalValue_apply hInn]
    refine P.dotProduct_grad_nonneg_of_outerKKT_dir hOut ?_ fun i hi ↦ ?_
    · rw [WithLp.ofLp_sub, Matrix.mulVec_sub, (hxFeas (φ k)).1, hOut.1.1, sub_self]
    · rw [WithLp.ofLp_sub, Pi.sub_apply]; simp only [xBarE]
      rw [mem_activeX_iff.mp hi, sub_zero]; exact (hxFeas (φ k)).2 i
  have hH_quad : fderiv ℝ (fderiv ℝ P.euclidOptimalValue) xBarE
      (xSeq (φ k) - xBarE) (xSeq (φ k) - xBarE) = ‖xSeq (φ k) - xBarE‖ ^ 2 *
        ((uSeq (φ k)).ofLp ⬝ᵥ (P.reducedHessian yBar *ᵥ (uSeq (φ k)).ofLp)) := by
    have hHmat : fderiv ℝ (fderiv ℝ P.euclidOptimalValue) xBarE
        (xSeq (φ k) - xBarE) (xSeq (φ k) - xBarE) =
        (xSeq (φ k) - xBarE).ofLp ⬝ᵥ (P.reducedHessian yBar *ᵥ (xSeq (φ k) - xBarE).ofLp) := by
      rw [Optimization.fderiv_fderiv_eq_dotProduct_mulVec,
        P.hessianMatrix_euclidOptimalValue_eq hInn]
    have ht : 0 < ‖xSeq (φ k) - xBarE‖ := norm_pos_iff.2 (sub_ne_zero.2 (hxNe (φ k)))
    have hxeq : xSeq (φ k) - xBarE = ‖xSeq (φ k) - xBarE‖ • uSeq (φ k) := by
      simp only [uSeq, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    conv_lhs => rw [hHmat, hxeq, WithLp.ofLp_smul, smul_dotProduct, Matrix.mulVec_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hH_quad, abs_le] at hTk
  have hlt := hxLt (φ k)
  change P.euclidOptimalValue (xSeq (φ k)) <
    P.euclidOptimalValue xBarE + (1 / ((φ k : ℝ) + 1)) * ‖xSeq (φ k) - xBarE‖ ^ 2 at hlt
  have ht2 : 0 < ‖xSeq (φ k) - xBarE‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hxNe (φ k))))
  nlinarith [hTk.1, hgrad_nn, hHk, hck]

/-- Under inner non-degeneracy, outer KKT, and positive definiteness of `Q_11'` on the outer
critical cone (without `OLICQ` or `OSCS`), `x̄` is strictly locally optimal
(`MinMax.tex:588-593`). -/
theorem isStrictLocalOptimal_of_outerCriticalCone_pos {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamO : Fin p → ℝ} {sO : Fin n → ℝ} {lamI : Fin q → ℝ} {sI : Fin m → ℝ}
    (hInn : P.IsInnerNonDegenerate xBar yBar lamI sI)
    (hOut : P.OuterKKT xBar yBar lamO sO lamI)
    (hCC : ∀ d ∈ P.outerCriticalCone xBar yBar lamI, d ≠ 0 →
      0 < d ⬝ᵥ (P.reducedHessian yBar *ᵥ d)) : P.IsStrictLocalOptimal xBar := by
  obtain ⟨c, hc, hgrow⟩ := P.exists_quadratic_growth_of_outerCriticalCone_pos hInn hOut hCC
  refine ⟨hOut.1, ?_⟩
  have hev : ∀ᶠ x : Fin n → ℝ in 𝓝 xBar, x ∈ P.outerSet →
      P.optimalValue xBar + c * ‖WithLp.toLp 2 x - WithLp.toLp 2 xBar‖ ^ 2 ≤ P.optimalValue x :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.continuousAt.tendsto.eventually hgrow
  filter_upwards [hev] with x hx hxX hne
  have hneE : WithLp.toLp 2 x - WithLp.toLp 2 xBar ≠ 0 := fun h0 ↦
    hne (funext fun i ↦ sub_eq_zero.mp (congrFun (congrArg WithLp.ofLp h0) i))
  linarith [hx hxX, mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hneE))]

/-- Strict local optimality under inner non-degeneracy, outer KKT, `(OSCS)`, and `(OSOSC)`
without requiring `(OLICQ)`. -/
theorem isStrictLocalOptimal_of_outerKKT_of_strictCompl_of_hasOSOSC {xBar : Fin n → ℝ}
    {yBar : Fin m → ℝ} {lamO : Fin p → ℝ} {sO : Fin n → ℝ} {lamI : Fin q → ℝ} {sI : Fin m → ℝ}
    (hInn : P.IsInnerNonDegenerate xBar yBar lamI sI)
    (hOut : P.OuterKKT xBar yBar lamO sO lamI) (hOSCS : HasOuterStrictCompl xBar sO)
    (hOSOSC : P.HasOSOSC xBar yBar) : P.IsStrictLocalOptimal xBar :=
  P.isStrictLocalOptimal_of_outerCriticalCone_pos hInn hOut fun d hd hne ↦
    hOSOSC d (P.outerCriticalCone_subset_tangentO_of_outerKKT_of_strictCompl hOut hOSCS hd) hne

/-- If `(x̄, ȳ, λ̄_O, s̄_O, λ̄_I, s̄_I)` satisfies the joint KKT system together with inner
non-degeneracy (`ILICQ`, `ISCS`, `ISOSC`) and the outer local minimal point non-degeneracy
conditions (`OLICQ`, `OSCS`, `OSOSC`), then `x̄` is a strict local optimal solution of `(P_O)`
(`the:ndmeaningfulness`). -/
theorem isStrictLocalOptimal_of_isNonDegenerateLocalMinimalPt {xBar : Fin n → ℝ}
    {yBar : Fin m → ℝ} {lamO : Fin p → ℝ} {sO : Fin n → ℝ} {lamI : Fin q → ℝ} {sI : Fin m → ℝ}
    (hOut : P.OuterKKT xBar yBar lamO sO lamI)
    (hInn : P.IsInnerNonDegenerate xBar yBar lamI sI)
    (hLMP : P.IsNonDegenerateLocalMinimalPt xBar yBar sO) : P.IsStrictLocalOptimal xBar :=
  P.isStrictLocalOptimal_of_outerKKT_of_strictCompl_of_hasOSOSC hInn hOut hLMP.2.1 hLMP.2.2

/-- Joint KKT non-degeneracy form of meaningfulness: stationary `(x̄, ȳ)` satisfying
`(ILICQ)`, `(ISCS)`, `(ISOSC)`, `(OLICQ)`, `(OSCS)`, and `(OSOSC)` implies strict local
optimality (`the:ndmeaningfulness`). -/
theorem isStrictLocalOptimal_of_jointKKT_of_nonDegenerate {xBar : Fin n → ℝ}
    {yBar : Fin m → ℝ} {lamO : Fin p → ℝ} {sO : Fin n → ℝ} {lamI : Fin q → ℝ} {sI : Fin m → ℝ}
    (hJoint : P.JointKKT xBar yBar lamO sO lamI sI)
    (hILICQ : P.HasILICQ yBar) (hISCS : HasInnerStrictCompl yBar sI)
    (hISOSC : P.HasISOSC yBar) (hOLICQ : P.HasOLICQ xBar)
    (hOSCS : HasOuterStrictCompl xBar sO) (hOSOSC : P.HasOSOSC xBar yBar) :
    P.IsStrictLocalOptimal xBar :=
  P.isStrictLocalOptimal_of_isNonDegenerateLocalMinimalPt hJoint.1
    ⟨hJoint.2, hILICQ, hISCS, hISOSC⟩ ⟨hOLICQ, hOSCS, hOSOSC⟩

end Meaningfulness

/-! ### 5. Running Example Strict Local Optimality (`ex:running2`) -/

section RunningExampleStrictOpt

private lemma runningExample_Q11 (d : ℝ) : (runningExample d).Q11 = !![1, 0; 0, 0] := rfl
private lemma runningExample_Q12 (d : ℝ) : (runningExample d).Q12 = 0 := rfl
private lemma runningExample_cx (d : ℝ) : (runningExample d).cx = ![-d, 0] := rfl
private lemma runningExample_AO (d : ℝ) : (runningExample d).AO = !![1, 1] := rfl
private lemma runningExample_bO (d : ℝ) : (runningExample d).bO = fun _ ↦ 4 := rfl
private lemma runningExample_AI (d : ℝ) : (runningExample d).AI = !![1, 0; -1, 0] := rfl

/-- In the concrete running example (`ex:running2`), for any `delta > 4 / 3`, `x̄ = (4, 0)` is a
strict local optimal solution of `(P_O)`. -/
theorem runningExample_isStrictLocalOptimal {delta : ℝ} (hdelta : 4 / 3 < delta) :
    (runningExample delta).IsStrictLocalOptimal ![4, 0] := by
  let P := runningExample delta
  have hOut : P.OuterKKT ![4, 0] ![4, 0, 1] ![delta - 4 / 3] ![0, delta - 4 / 3] ![-8 / 3, 0] :=
    by
    refine ⟨⟨funext fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_, fun i ↦ ?_, funext fun i ↦ ?_⟩
    · rw [runningExample_AO, runningExample_bO]; fin_cases i
      simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    · fin_cases i <;> norm_num
    · fin_cases i
      · simp
      · simp; linarith
    · fin_cases i <;> norm_num
    · simp only [P, runningExample_Q11, runningExample_Q12, runningExample_cx, runningExample_AI,
        runningExample_AO]
      fin_cases i <;> simp only [Pi.add_apply, Pi.sub_apply, Matrix.transpose_apply,
        Matrix.zero_apply, Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two,
        Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring
  obtain ⟨hInn, _, hLMP, _⟩ := runningExample_nonDegenerate hdelta
  exact P.isStrictLocalOptimal_of_isNonDegenerateLocalMinimalPt hOut hInn hLMP

end RunningExampleStrictOpt

end QuadraticMinMaxProblem

end Papers.arxiv_2608_17830
