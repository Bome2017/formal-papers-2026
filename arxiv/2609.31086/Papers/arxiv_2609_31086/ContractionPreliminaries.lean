module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronica Centorrino, Rawan Hoteit, Efe C.
   Balta, John Lygeros, "SPPID: Saddle-Point PID for Constrained Optimization", arXiv:2609.31086
   (v1), https://arxiv.org/abs/2609.31086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.MetricEquivalence
public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Analysis.ODE.Contraction
public import PaperLib.Analysis.ODE.LogarithmicNorm
public import PaperLib.Analysis.ODE.LyapunovComparison
public import Papers.arxiv_2609_31086.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Deriv

/-!
# Contraction Theory Preliminaries and Weighted Logarithmic Norms

Contraction-theory foundation module for Veronica Centorrino, Rawan Hoteit, Efe C. Balta, and
John Lygeros, *SPPID: Saddle-Point PID for Constrained Optimization* (`arXiv:2609.31086v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Weighted log-norms & contraction**: `weightedLogNorm`, `weightedLogNorm_eq`,
  `weightedLogNorm_le_iff_lmi`, `continuous_weightedLogNorm`, `IsWeaklyContractingOn`,
  `IsStronglyInfContractingOn`, `IsWeaklyInfContractingOn`, `IsStronglyInfContractingOn.toODE`,
  `hasDerivWithinAt_weightedNorm_sq`, `hasDerivAt_weightedNorm_sq`,
  `weightedNorm_sub_le_exp_of_contracting`, `weightedNorm_sub_le_exp_of_inner_le`
  (plus general-norm bridges to `ODE.IsStronglyContractingOn`,
  `ODE.norm_sub_le_exp_mul_of_isStronglyContractingOn`,
  `ODE.existsUnique_equilibrium_of_isStronglyContractingAutonomousOn`,
  `ODE.norm_sub_equilibrium_le_exp_mul`).

## Source correspondence

From `sections/preliminaries.tex` (§2)
and supporting identities in `sections/{eq_ineq_constraints,inequality_constraints}.tex`:
Definition 2.2 (`weightedLogNorm`, `weightedLogNorm_le_iff_lmi`,
`IsWeaklyContractingOn`, `ODE.IsStronglyContractingOn`, `IsStronglyInfContractingOn`,
`IsWeaklyInfContractingOn`), Lemma 2.1
(`ODE.norm_sub_le_exp_mul_of_isStronglyContractingOn`, `norm_sub_le_of_isWeaklyContractingOn`,
`weightedNorm_sub_le_exp_of_contracting`, `weightedNorm_sub_le_exp_of_inner_le`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_31086

open Filter Metric Set Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace

noncomputable section

/-! ### 4. Weighted Logarithmic Norms and Contraction Theory -/

section ContractionTheory
variable {d : ℕ}

/-- The `P`-weighted logarithmic norm `μ_P(A)` for a positive-definite matrix `P`. -/
def weightedLogNorm (P A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  let _ := Classical.propDecidable P.PosDef
  if hP : P.PosDef then hP.weightedLogNorm A else 0
theorem weightedLogNorm_def (P A : Matrix (Fin d) (Fin d) ℝ) :
    weightedLogNorm P A =
      let _ := Classical.propDecidable P.PosDef
      if hP : P.PosDef then hP.weightedLogNorm A else 0 := rfl
theorem weightedLogNorm_eq {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef)
    (A : Matrix (Fin d) (Fin d) ℝ) : weightedLogNorm P A = hP.weightedLogNorm A := by
  rw [weightedLogNorm_def]
  exact dite_eq_left hP

theorem inner_toEuclideanLin_le_weightedLogNorm {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef)
    (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, (P * A).toEuclideanLin x⟫ ≤ weightedLogNorm P A * Matrix.weightedNorm P x ^ 2 := by
  let _ : Fact P.PosDef := ⟨hP⟩
  let y := Matrix.weightedEuclideanEquivLp P x
  have h1 : ⟪y, Matrix.toWeightedCLM P A y⟫_ℝ = ⟪x, (P * A).toEuclideanLin x⟫ := by
    rw [Matrix.inner_weightedEuclidean_apply, Matrix.ofWeightedEuclidean_toWeightedCLM,
      Matrix.ofWeightedEuclidean_weightedEuclideanEquivLp, Matrix.mulVec_mulVec]
    simp [PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, mul_comm]
  have h2 : ‖y‖ ^ 2 = Matrix.weightedNorm P x ^ 2 := by
    rw [Matrix.norm_sq_weightedEuclidean_apply, Matrix.ofWeightedEuclidean_weightedEuclideanEquivLp,
      Matrix.weightedNorm_sq_of_posSemidef hP.posSemidef]
    simp [PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, mul_comm]
  rw [weightedLogNorm_eq hP, hP.weightedLogNorm_eq_logNorm, ← h1, ← h2]
  exact ContinuousLinearMap.inner_le_logNorm_mul_norm_sq (Matrix.toWeightedCLM P A) y

theorem weightedLogNorm_le_iff_lmi [NeZero d] {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef)
    (A : Matrix (Fin d) (Fin d) ℝ) (b : ℝ) :
    weightedLogNorm P A ≤ b ↔ Aᵀ * P + P * A ≤ (2 * b) • P := by
  rw [weightedLogNorm_eq hP, hP.weightedLogNorm_le_iff, add_comm]

theorem weightedLogNorm_eq_sInf [NeZero d] {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosDef) (A : Matrix (Fin d) (Fin d) ℝ) :
    weightedLogNorm P A = sInf {b : ℝ | Aᵀ * P + P * A ≤ (2 * b) • P} := by
  simpa only [weightedLogNorm_eq hP, add_comm (Aᵀ * P) (P * A)] using
    (hP.isLeast_weightedLogNorm A).csInf_eq.symm

@[simp, grind =] theorem weightedLogNorm_one (A : Matrix (Fin d) (Fin d) ℝ) :
    weightedLogNorm (1 : Matrix (Fin d) (Fin d) ℝ) A = Matrix.lpLogNorm (2 : ℝ≥0∞) A := by
  rw [weightedLogNorm_eq Matrix.PosDef.one, Matrix.weightedLogNorm_one_eq_lpLogNorm_two]

theorem continuous_weightedLogNorm {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef) :
    Continuous (weightedLogNorm P) := by
  simpa only [funext (weightedLogNorm_eq hP)] using hP.continuous_weightedLogNorm

/-- Weak infinitesimal contraction of `f t` on `C` in an arbitrary real normed space
(`μ(Df(t, x)) ≤ 0`). -/
def IsWeaklyContractingOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (f : ℝ → E → E) : Prop :=
  IsOpen C ∧ Convex ℝ C ∧ (∀ t ≥ 0, ContDiffOn ℝ 1 (f t) C) ∧
    (∀ t ≥ 0, ∀ x ∈ C, (fderiv ℝ (f t) x).logNorm ≤ 0)
theorem isWeaklyContractingOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (f : ℝ → E → E) :
    IsWeaklyContractingOn C f = (IsOpen C ∧ Convex ℝ C ∧
      (∀ t ≥ 0, ContDiffOn ℝ 1 (f t) C) ∧
      (∀ t ≥ 0, ∀ x ∈ C, (fderiv ℝ (f t) x).logNorm ≤ 0)) := rfl
@[simp, grind =] theorem isWeaklyContractingOn_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E) (f : ℝ → E → E) :
    IsWeaklyContractingOn C f ↔ IsOpen C ∧ Convex ℝ C ∧
      (∀ t ≥ 0, ContDiffOn ℝ 1 (f t) C) ∧
      (∀ t ≥ 0, ∀ x ∈ C, (fderiv ℝ (f t) x).logNorm ≤ 0) := Iff.rfl

theorem norm_sub_le_exp_mul_of_isStronglyContractingOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {f : ℝ → E → E}
    {x y : ℝ → E} {t₀ c : ℝ} (hC : Convex ℝ C) (hf : ODE.IsStronglyContractingOn C c f)
    (ht₀ : 0 ≤ t₀) (hf_diff : ∀ t ≥ t₀, ∀ z ∈ C, DifferentiableAt ℝ (f t) z)
    (hx : ContinuousOn x (Set.Ici t₀)) (hy : ContinuousOn y (Set.Ici t₀))
    (hxC : ∀ t ≥ t₀, x t ∈ C) (hyC : ∀ t ≥ t₀, y t ∈ C)
    (hx' : ∀ t ≥ t₀, HasDerivWithinAt x (f t (x t)) (Set.Ici t) t)
    (hy' : ∀ t ≥ t₀, HasDerivWithinAt y (f t (y t)) (Set.Ici t) t) {t : ℝ} (ht : t₀ ≤ t) :
    ‖x t - y t‖ ≤ Real.exp (-c * (t - t₀)) * ‖x t₀ - y t₀‖ :=
  ODE.norm_sub_le_exp_mul_of_isStronglyContractingOn hC hf ht₀ hf_diff hx hy hxC hyC hx' hy' ht

theorem norm_sub_le_of_isWeaklyContractingOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {f : ℝ → E → E}
    {x y : ℝ → E} {t₀ : ℝ} (hw : IsWeaklyContractingOn C f) (ht₀ : 0 ≤ t₀)
    (hx : ContinuousOn x (Set.Ici t₀)) (hy : ContinuousOn y (Set.Ici t₀))
    (hxC : ∀ t ≥ t₀, x t ∈ C) (hyC : ∀ t ≥ t₀, y t ∈ C)
    (hx' : ∀ t ≥ t₀, HasDerivWithinAt x (f t (x t)) (Set.Ici t) t)
    (hy' : ∀ t ≥ t₀, HasDerivWithinAt y (f t (y t)) (Set.Ici t) t) {t : ℝ} (ht : t₀ ≤ t) :
    ‖x t - y t‖ ≤ ‖x t₀ - y t₀‖ := by
  simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul] using
    ODE.norm_sub_le_exp_mul_of_normTangentPos_le (C := C) (f := f) (c := 0)
      (fun s hs _ hu _ hv ↦ ODE.normTangentPos_sub_le_of_fderiv_logNorm_le hw.2.1
        (fun z hz ↦ ((hw.2.2.1 s (ht₀.trans hs)).contDiffAt
          (hw.1.mem_nhds hz)).differentiableAt one_ne_zero)
        (fun z hz ↦ by simpa only [neg_zero] using hw.2.2.2 s (ht₀.trans hs) z hz) hu hv)
      hx hy hxC hyC hx' hy' ht

theorem existsUnique_equilibrium_of_isStronglyContractingAutonomousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {K : ℝ≥0} {c : ℝ} (hv : LipschitzWith K F)
    (hF_diff : ∀ z : E, DifferentiableAt ℝ F z)
    (hF_con : ODE.IsStronglyContractingAutonomousOn Set.univ c F) :
    ∃ zStar : E, F zStar = 0 ∧ (∀ y : E, F y = 0 → y = zStar) ∧
      ∀ (γ w : ℝ → E) (W : ℝ), ContinuousOn γ (Set.Ici 0) →
        (∀ t ≥ 0, HasDerivWithinAt γ (F (γ t) + w t) (Set.Ici t) t) →
        (∀ t ≥ 0, ‖w t‖ ≤ W) →
        ∀ t ≥ 0, ‖γ t - zStar‖ ≤ Real.exp (-c * t) * ‖γ 0 - zStar‖ +
          (W / c) * (1 - Real.exp (-c * t)) :=
  ODE.existsUnique_equilibrium_of_isStronglyContractingAutonomousOn hv hF_diff hF_con

theorem norm_sub_equilibrium_le_exp_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E} {γ : ℝ → E} {zStar : E}
    {c : ℝ} (hcon : ∀ x y : E, NormedSpace.normTangentPos (x - y) (F x - F y) ≤ -c * ‖x - y‖)
    (hzStar : F zStar = 0) (hγ : ContinuousOn γ (Set.Ici 0))
    (hγ' : ∀ t ≥ 0, HasDerivWithinAt γ (F (γ t)) (Set.Ici t) t) {t : ℝ} (ht : 0 ≤ t) :
    ‖γ t - zStar‖ ≤ Real.exp (-c * t) * ‖γ 0 - zStar‖ :=
  ODE.norm_sub_equilibrium_le_exp_mul hcon hzStar hγ hγ' ht

/-- Strong `c`-infinitesimal contractivity of `f t` on `X` in the `P`-weighted norm (`μ_P ≤ -c`). -/
def IsStronglyInfContractingOn (P : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  P.PosDef ∧ 0 < c ∧ IsOpen X ∧ Convex ℝ X ∧ (∀ t ≥ 0, ContDiffOn ℝ 1 (f t) X) ∧
    (∀ t ≥ 0, ∀ x ∈ X, weightedLogNorm P (jacobianMatrix (f t) x) ≤ -c)
theorem isStronglyInfContractingOn_def (P : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsStronglyInfContractingOn P c X f = (P.PosDef ∧ 0 < c ∧ IsOpen X ∧ Convex ℝ X ∧
      (∀ t ≥ 0, ContDiffOn ℝ 1 (f t) X) ∧
      (∀ t ≥ 0, ∀ x ∈ X, weightedLogNorm P (jacobianMatrix (f t) x) ≤ -c)) := rfl
@[simp, grind =] theorem isStronglyInfContractingOn_iff (P : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsStronglyInfContractingOn P c X f ↔ P.PosDef ∧ 0 < c ∧ IsOpen X ∧ Convex ℝ X ∧
      (∀ t ≥ 0, ContDiffOn ℝ 1 (f t) X) ∧
      (∀ t ≥ 0, ∀ x ∈ X, weightedLogNorm P (jacobianMatrix (f t) x) ≤ -c) := Iff.rfl

theorem IsStronglyInfContractingOn.toODE (P : Matrix (Fin d) (Fin d) ℝ) [Fact P.PosDef]
    {c : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : IsStronglyInfContractingOn P c X f) :
    ODE.IsStronglyContractingOn (Matrix.weightedEuclideanEquivLp P '' X) c
      (fun t y ↦ Matrix.weightedEuclideanEquivLp P
        (f t ((Matrix.weightedEuclideanEquivLp P).symm y))) := by
  rw [ODE.isStronglyContractingOn_iff]
  refine ⟨hf.2.1, fun t ht y hy ↦ ?_⟩
  obtain ⟨x, hxX, rfl⟩ := hy
  let e := Matrix.weightedEuclideanEquivLp P
  have hfd : DifferentiableAt ℝ (f t) x :=
    ((hf.2.2.2.2.1 t ht).contDiffAt (hf.2.2.1.mem_nhds hxX)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (fun z ↦ e (f t (e.symm z)))
      (e.toContinuousLinearMap ∘L fderiv ℝ (f t) x ∘L e.symm.toContinuousLinearMap) (e x) := by
    have hfd' : HasFDerivAt (f t) (fderiv ℝ (f t) x) (e.symm (e x)) := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hfd.hasFDerivAt
    have h1 : HasFDerivAt (fun z ↦ f t (e.symm z))
        (fderiv ℝ (f t) x ∘L e.symm.toContinuousLinearMap) (e x) :=
      hfd'.comp (e x) e.symm.hasFDerivAt
    exact e.hasFDerivAt.comp (e x) h1
  have hclm : fderiv ℝ (fun z ↦ e (f t (e.symm z))) (e x) =
      Matrix.toWeightedCLM P (jacobianMatrix (f t) x) := by
    rw [hcomp.fderiv]; ext w i
    change (e (fderiv ℝ (f t) x (e.symm w))).val i =
      (Matrix.toWeightedCLM P (jacobianMatrix (f t) x) w).val i
    rw [← jacobianMatrix_toEuclideanLin_apply hfd]
    simp [e, Matrix.toWeightedCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [hclm, ← hf.1.weightedLogNorm_eq_logNorm, ← weightedLogNorm_eq hf.1]
  exact hf.2.2.2.2.2 t ht x hxX

/-- Weak infinitesimal contractivity of `f t` on `X` in the `P`-weighted norm (`μ_P ≤ 0`). -/
def IsWeaklyInfContractingOn (P : Matrix (Fin d) (Fin d) ℝ) (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  P.PosDef ∧ IsOpen X ∧ Convex ℝ X ∧ (∀ t ≥ 0, ContDiffOn ℝ 1 (f t) X) ∧
    (∀ t ≥ 0, ∀ x ∈ X, weightedLogNorm P (jacobianMatrix (f t) x) ≤ 0)
theorem isWeaklyInfContractingOn_def (P : Matrix (Fin d) (Fin d) ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsWeaklyInfContractingOn P X f = (P.PosDef ∧ IsOpen X ∧ Convex ℝ X ∧
      (∀ t ≥ 0, ContDiffOn ℝ 1 (f t) X) ∧
      (∀ t ≥ 0, ∀ x ∈ X, weightedLogNorm P (jacobianMatrix (f t) x) ≤ 0)) := rfl
@[simp, grind =] theorem isWeaklyInfContractingOn_iff (P : Matrix (Fin d) (Fin d) ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsWeaklyInfContractingOn P X f ↔ P.PosDef ∧ IsOpen X ∧ Convex ℝ X ∧
      (∀ t ≥ 0, ContDiffOn ℝ 1 (f t) X) ∧
      (∀ t ≥ 0, ∀ x ∈ X, weightedLogNorm P (jacobianMatrix (f t) x) ≤ 0) := Iff.rfl

theorem hasDerivWithinAt_weightedNorm_sq {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosSemidef)
    {z : ℝ → EuclideanSpace ℝ (Fin d)} {z' : EuclideanSpace ℝ (Fin d)} {s : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z z' s t) : HasDerivWithinAt (fun u ↦ Matrix.weightedNorm P (z u) ^ 2)
      (2 * ⟪z t, P.toEuclideanLin z'⟫) s t := by
  let P_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) P
  have hsq : (fun u ↦ Matrix.weightedNorm P (z u) ^ 2) = fun u ↦ ⟪z u, P_clm (z u)⟫ := funext
    fun u ↦ by simp only [Matrix.weightedNorm_sq_of_posSemidef hP, P_clm,
      Matrix.toEuclideanCLM_apply]
  rw [hsq]
  refine (HasDerivWithinAt.inner ℝ hz (P_clm.hasFDerivAt.comp_hasDerivWithinAt t hz)).congr_deriv
    ?_
  simp only [Function.comp_def, P_clm, Matrix.toEuclideanCLM_apply,
    Matrix.inner_toEuclideanLin_comm hP.isHermitian z' (z t),
    real_inner_comm (P.toEuclideanLin z') (z t), two_mul]

theorem hasDerivAt_weightedNorm_sq {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosSemidef)
    {z : ℝ → EuclideanSpace ℝ (Fin d)} {z' : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hz : HasDerivAt z z' t) : HasDerivAt (fun u ↦ Matrix.weightedNorm P (z u) ^ 2)
      (2 * ⟪z t, P.toEuclideanLin z'⟫) t := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_weightedNorm_sq hP hz.hasDerivWithinAt

theorem weightedNorm_sub_le_exp_of_inner_le_on
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef) (c : ℝ) {X : Set (EuclideanSpace ℝ (Fin d))}
    {F : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {z₁ z₂ : ℝ → EuclideanSpace ℝ (Fin d)} (hz₁_mem : ∀ t ≥ 0, z₁ t ∈ X)
    (hz₂_mem : ∀ t ≥ 0, z₂ t ∈ X) (hz₁ : ∀ t ≥ 0, HasDerivWithinAt z₁ (F t (z₁ t)) (Set.Ici 0) t)
    (hz₂ : ∀ t ≥ 0, HasDerivWithinAt z₂ (F t (z₂ t)) (Set.Ici 0) t)
    (hinner : ∀ t ≥ 0, ∀ u ∈ X, ∀ v ∈ X,
      ⟪u - v, P.toEuclideanLin (F t u - F t v)⟫ ≤ -c * Matrix.weightedNorm P (u - v) ^ 2) :
    ∀ t ≥ 0, Matrix.weightedNorm P (z₁ t - z₂ t) ≤
        Real.exp (-c * t) * Matrix.weightedNorm P (z₁ 0 - z₂ 0) := by
  let V : ℝ → ℝ := fun s ↦ Matrix.weightedNorm P (z₁ s - z₂ s) ^ 2
  let V' : ℝ → ℝ := fun s ↦ 2 * ⟪z₁ s - z₂ s, P.toEuclideanLin (F s (z₁ s) - F s (z₂ s))⟫
  have hdiff : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun u ↦ z₁ u - z₂ u)
      (F s (z₁ s) - F s (z₂ s)) (Set.Ici 0) s := fun s hs ↦ (hz₁ s hs).sub (hz₂ s hs)
  have hV_cont : ContinuousOn V (Set.Ici 0) := fun s hs ↦ by
    have hV_eq : V = fun u ↦ ⟪z₁ u - z₂ u, (Matrix.toEuclideanCLM (𝕜 := ℝ) P) (z₁ u - z₂ u)⟫ :=
      funext fun u ↦ by simp only [V, Matrix.weightedNorm_sq_of_posSemidef hP.posSemidef,
        Matrix.toEuclideanCLM_apply]
    rw [hV_eq]; exact (Continuous.inner continuous_id
      (Matrix.toEuclideanCLM (𝕜 := ℝ) P).continuous).continuousAt.comp_continuousWithinAt
      (hdiff s hs).continuousWithinAt
  have hV_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Set.Ici s) s := fun s hs ↦
    hasDerivWithinAt_weightedNorm_sq hP.posSemidef ((hdiff s hs).mono (Set.Ici_subset_Ici.mpr hs))
  have hV_le : ∀ s ∈ Set.Ici (0 : ℝ), V' s ≤ -(2 * c) * V s := fun s hs ↦ by
    have hi := hinner s hs (z₁ s) (hz₁_mem s hs) (z₂ s) (hz₂_mem s hs); dsimp only [V', V]; linarith
  intro t ht
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_deriv hV_le ht
  rw [sub_zero, show Real.exp (-(2 * c) * t) = Real.exp (-c * t) ^ 2 by
    rw [sq, ← Real.exp_add]; congr 1; ring] at hgron
  have hsq : Matrix.weightedNorm P (z₁ t - z₂ t) ^ 2 ≤
      (Real.exp (-c * t) * Matrix.weightedNorm P (z₁ 0 - z₂ 0)) ^ 2 := by
    rw [mul_pow, mul_comm (Real.exp (-c * t) ^ 2)]; exact hgron
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.exp_nonneg _)
    (Matrix.weightedNorm_nonneg _ _))).2

theorem weightedNorm_sub_le_exp_of_inner_le
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef) (c : ℝ)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {z₁ z₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz₁ : ∀ t ≥ 0, HasDerivWithinAt z₁ (F (z₁ t)) (Set.Ici 0) t)
    (hz₂ : ∀ t ≥ 0, HasDerivWithinAt z₂ (F (z₂ t)) (Set.Ici 0) t) (hinner : ∀ u v,
      ⟪u - v, P.toEuclideanLin (F u - F v)⟫ ≤ -c * Matrix.weightedNorm P (u - v) ^ 2) :
    ∀ t ≥ 0, Matrix.weightedNorm P (z₁ t - z₂ t) ≤
        Real.exp (-c * t) * Matrix.weightedNorm P (z₁ 0 - z₂ 0) :=
  weightedNorm_sub_le_exp_of_inner_le_on hP c (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
    hz₁ hz₂ (fun _ _ u _ v _ ↦ hinner u v)

private lemma norm_weightedEuclideanEquivLp_eq {P : Matrix (Fin d) (Fin d) ℝ} [Fact P.PosDef]
    (hP : P.PosDef) (z : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.weightedEuclideanEquivLp P z‖ = Matrix.weightedNorm P z := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Matrix.weightedNorm_nonneg _ _)).mp ?_
  rw [Matrix.norm_sq_weightedEuclidean_apply, Matrix.ofWeightedEuclidean_weightedEuclideanEquivLp,
    Matrix.weightedNorm_sq_of_posSemidef hP.posSemidef]
  simp [PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, mul_comm]

theorem weightedNorm_sub_le_exp_of_contracting {P : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hc : IsStronglyInfContractingOn P c X f) {x y : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx_mem : ∀ t ≥ 0, x t ∈ X) (hy_mem : ∀ t ≥ 0, y t ∈ X)
    (hx_sol : ∀ t ≥ 0, HasDerivWithinAt x (f t (x t)) (Set.Ici 0) t)
    (hy_sol : ∀ t ≥ 0, HasDerivWithinAt y (f t (y t)) (Set.Ici 0) t) :
    ∀ t ≥ 0, Matrix.weightedNorm P (x t - y t) ≤
        Real.exp (-c * t) * Matrix.weightedNorm P (x 0 - y 0) := by
  let _ : Fact P.PosDef := ⟨hc.1⟩
  let e := Matrix.weightedEuclideanEquivLp P
  intro t ht
  have hode := ODE.norm_sub_le_exp_mul_of_isStronglyContractingOn
    (hc.2.2.2.1.linear_image e.toLinearMap) (hc.toODE P) le_rfl
    (fun s hs z hz ↦ by
      obtain ⟨w, hw, rfl⟩ := hz
      have hfd : DifferentiableAt ℝ (f s) w :=
        ((hc.2.2.2.2.1 s hs).contDiffAt (hc.2.2.1.mem_nhds hw)).differentiableAt one_ne_zero
      have hfd' : HasFDerivAt (f s) (fderiv ℝ (f s) w) (e.symm (e w)) := by
        simpa only [ContinuousLinearEquiv.symm_apply_apply] using hfd.hasFDerivAt
      have h1 : HasFDerivAt (fun z ↦ f s (e.symm z))
          (fderiv ℝ (f s) w ∘L e.symm.toContinuousLinearMap) (e w) :=
        hfd'.comp (e w) e.symm.hasFDerivAt
      exact (e.hasFDerivAt.comp (e w) h1).differentiableAt)
    (fun s hs ↦ e.continuous.continuousAt.comp_continuousWithinAt (hx_sol s hs).continuousWithinAt)
    (fun s hs ↦ e.continuous.continuousAt.comp_continuousWithinAt (hy_sol s hs).continuousWithinAt)
    (fun s hs ↦ ⟨x s, hx_mem s hs, rfl⟩) (fun s hs ↦ ⟨y s, hy_mem s hs, rfl⟩)
    (fun s hs ↦ by
      simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearEquiv.coe_coe, e] using
        e.hasFDerivAt.comp_hasDerivWithinAt s ((hx_sol s hs).mono (Set.Ici_subset_Ici.mpr hs)))
    (fun s hs ↦ by
      simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearEquiv.coe_coe, e] using
        e.hasFDerivAt.comp_hasDerivWithinAt s ((hy_sol s hs).mono (Set.Ici_subset_Ici.mpr hs))) ht
  simpa only [sub_zero, Function.comp_def, ← map_sub, e,
    norm_weightedEuclideanEquivLp_eq hc.1] using hode

theorem weightedNorm_sub_le_of_weakly_contracting {P : Matrix (Fin d) (Fin d) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hw : IsWeaklyInfContractingOn P X f) {x y : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx_mem : ∀ t ≥ 0, x t ∈ X) (hy_mem : ∀ t ≥ 0, y t ∈ X)
    (hx_sol : ∀ t ≥ 0, HasDerivWithinAt x (f t (x t)) (Set.Ici 0) t)
    (hy_sol : ∀ t ≥ 0, HasDerivWithinAt y (f t (y t)) (Set.Ici 0) t) :
    ∀ t ≥ 0, Matrix.weightedNorm P (x t - y t) ≤ Matrix.weightedNorm P (x 0 - y 0) := by
  let _ : Fact P.PosDef := ⟨hw.1⟩
  let e := Matrix.weightedEuclideanEquivLp P
  have hw_gen : IsWeaklyContractingOn (e '' X)
      (fun t y ↦ e (f t (e.symm y))) := by
    refine ⟨e.toHomeomorph.isOpen_image.mpr hw.2.1, hw.2.2.1.linear_image e.toLinearMap,
      fun t ht ↦ ?_, fun t ht z hz ↦ ?_⟩
    · have h1 : ContDiffOn ℝ 1 (fun y ↦ f t (e.symm y)) (e '' X) :=
        (hw.2.2.2.1 t ht).comp e.symm.contDiff.contDiffOn
          (fun z ⟨w, hwX, hzw⟩ ↦ by simpa [← hzw] using hwX)
      exact e.contDiff.comp_contDiffOn h1
    · obtain ⟨w, hwX, rfl⟩ := hz
      have hfd : DifferentiableAt ℝ (f t) w :=
        ((hw.2.2.2.1 t ht).contDiffAt (hw.2.1.mem_nhds hwX)).differentiableAt one_ne_zero
      have hfd' : HasFDerivAt (f t) (fderiv ℝ (f t) w) (e.symm (e w)) := by
        simpa only [ContinuousLinearEquiv.symm_apply_apply] using hfd.hasFDerivAt
      have h1 : HasFDerivAt (fun z ↦ f t (e.symm z))
          (fderiv ℝ (f t) w ∘L e.symm.toContinuousLinearMap) (e w) :=
        hfd'.comp (e w) e.symm.hasFDerivAt
      have hcomp : HasFDerivAt (fun z ↦ e (f t (e.symm z)))
          (e.toContinuousLinearMap ∘L fderiv ℝ (f t) w ∘L e.symm.toContinuousLinearMap) (e w) :=
        e.hasFDerivAt.comp (e w) h1
      have hclm : fderiv ℝ (fun z ↦ e (f t (e.symm z))) (e w) =
          Matrix.toWeightedCLM P (jacobianMatrix (f t) w) := by
        rw [hcomp.fderiv]; ext u i
        change (e (fderiv ℝ (f t) w (e.symm u))).val i =
          (Matrix.toWeightedCLM P (jacobianMatrix (f t) w) u).val i
        rw [← jacobianMatrix_toEuclideanLin_apply hfd]
        simp [e, Matrix.toWeightedCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [hclm, ← hw.1.weightedLogNorm_eq_logNorm, ← weightedLogNorm_eq hw.1]
      exact hw.2.2.2.2 t ht w hwX
  intro t ht
  have hle := norm_sub_le_of_isWeaklyContractingOn hw_gen le_rfl
    (fun s hs ↦ e.continuous.continuousAt.comp_continuousWithinAt (hx_sol s hs).continuousWithinAt)
    (fun s hs ↦ e.continuous.continuousAt.comp_continuousWithinAt (hy_sol s hs).continuousWithinAt)
    (fun s hs ↦ ⟨x s, hx_mem s hs, rfl⟩) (fun s hs ↦ ⟨y s, hy_mem s hs, rfl⟩)
    (fun s hs ↦ by
      simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearEquiv.coe_coe, e] using
        e.hasFDerivAt.comp_hasDerivWithinAt s ((hx_sol s hs).mono (Set.Ici_subset_Ici.mpr hs)))
    (fun s hs ↦ by
      simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearEquiv.coe_coe, e] using
        e.hasFDerivAt.comp_hasDerivWithinAt s ((hy_sol s hs).mono (Set.Ici_subset_Ici.mpr hs))) ht
  simpa only [Function.comp_def, ← map_sub, e, norm_weightedEuclideanEquivLp_eq hw.1] using hle

end ContractionTheory

end
end Papers.arxiv_2609_31086
