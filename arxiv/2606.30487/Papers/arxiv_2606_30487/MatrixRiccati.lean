module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umesh Vaidya, "Discovering the
   Kalman-Bucy-Koopman Filter", arXiv:2606.30487v1, https://arxiv.org/abs/2606.30487. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.OperatorRiccati
public import Papers.arxiv_2606_30487.MatrixBridge

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Matrix.Normed

/-!
# Global Matrix Riccati Differential Equations and Linear Vector ODEs

Compact- and infinite-interval well-posedness, uniqueness, symmetry, positive-semidefiniteness,
and strict positive-definiteness preservation for continuous-time matrix Riccati differential
equations `P'(t) = R(t) + A(t) P(t) + P(t) A(t)ᵀ - P(t) S(t) P(t)` and inhomogeneous linear
Euclidean vector ODEs `z'(t) = matCLM (M t) (z t) + b t`, bridged directly to
`ODE.IsOperatorRiccatiSolOn`.

## Main declarations

* `IsMatrixRiccatiSolOn`, `isMatrixRiccatiSolOn_def`, `isMatrixRiccatiSolOn_iff`,
  `isMatrixRiccatiSolOn_iff_operator`: matrix Riccati differential equation predicate and its
  operator equivalence via `matCLMEquiv`.
* `eqOn_Icc_of_isMatrixRiccatiSolOn`, `eqOn_Ici_of_isMatrixRiccatiSolOn`,
  `isSymm_of_isMatrixRiccatiSolOn`, `posSemidef_of_isMatrixRiccatiSolOn`,
  `posDef_of_isMatrixRiccatiSolOn`, `posDef_of_isMatrixRiccatiSolOn_Ici`: uniqueness, symmetry,
  positive semidefiniteness, and strict positive definiteness invariance.
* `exists_posSemidef_matrixRiccati_Ici`, `exists_posSemidef_matrixRiccati_Icc`,
  `exists_posDef_matrixRiccati_Ici`, `exists_posDef_matrixRiccati_Icc`: global existence on
  `[t₀, ∞)` and `[t₀, T]`.
* `eqOn_Icc_of_linearVecODE`, `existsUnique_linearVecODE_Icc`: uniqueness and existence on
  `[t₀, T]` for inhomogeneous linear Euclidean vector ODEs.

## Source correspondence

Provides the global Riccati and linear vector ODE well-posedness backbone for Sections II–III of
Umesh Vaidya, *"Discovering the Kalman-Bucy-Koopman Filter"* (`arXiv:2606.30487v1`).

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped Matrix

namespace Papers.arxiv_2606_30487

section MatrixRiccati

/-- Predicate asserting that `P : ℝ → Matrix (Fin d) (Fin d) ℝ` solves the matrix Riccati
differential equation `P'(t) = R(t) + A(t) P(t) + P(t) A(t)ᵀ - P(t) S(t) P(t)` within `I`. -/
def IsMatrixRiccatiSolOn {d : ℕ} (A R S P : ℝ → Matrix (Fin d) (Fin d) ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt P (R t + A t * P t + P t * (A t)ᵀ - P t * S t * P t) I t

/-- Definitional unfolding of `IsMatrixRiccatiSolOn`. -/
theorem isMatrixRiccatiSolOn_def {d : ℕ} (A R S P : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (I : Set ℝ) :
    IsMatrixRiccatiSolOn A R S P I =
      (∀ t ∈ I, HasDerivWithinAt P
        (R t + A t * P t + P t * (A t)ᵀ - P t * S t * P t) I t) := rfl

/-- Pointwise `HasDerivWithinAt` characterization of `IsMatrixRiccatiSolOn`. -/
@[simp, grind =]
theorem isMatrixRiccatiSolOn_iff {d : ℕ} {A R S P : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {I : Set ℝ} :
    IsMatrixRiccatiSolOn A R S P I ↔
      ∀ t ∈ I, HasDerivWithinAt P
        (R t + A t * P t + P t * (A t)ᵀ - P t * S t * P t) I t := Iff.rfl

section
open scoped Matrix.Norms.Operator

/-- Every matrix Riccati solution on `I` is continuous on `I`. -/
theorem IsMatrixRiccatiSolOn.continuousOn {d : ℕ} {A R S P : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {I : Set ℝ} (hP : IsMatrixRiccatiSolOn A R S P I) :
    ContinuousOn P I :=
  fun t ht ↦ (hP t ht).continuousWithinAt

/-- Subset monotonicity for `IsMatrixRiccatiSolOn`. -/
theorem IsMatrixRiccatiSolOn.mono {d : ℕ} {A R S P : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {I J : Set ℝ} (hP : IsMatrixRiccatiSolOn A R S P J) (hIJ : I ⊆ J) :
    IsMatrixRiccatiSolOn A R S P I :=
  fun t ht ↦ (hP t (hIJ ht)).mono hIJ

/-- Exact equivalence between `IsMatrixRiccatiSolOn` and `ODE.IsOperatorRiccatiSolOn` via
`matCLM`. -/
theorem isMatrixRiccatiSolOn_iff_operator {d : ℕ}
    {A R S P : ℝ → Matrix (Fin d) (Fin d) ℝ} {I : Set ℝ} :
    IsMatrixRiccatiSolOn A R S P I ↔
      ODE.IsOperatorRiccatiSolOn (fun t ↦ matCLM (A t)) (fun t ↦ matCLM (R t))
        (fun t ↦ matCLM (S t)) (fun t ↦ matCLM (P t)) I := by
  rw [isMatrixRiccatiSolOn_iff, ODE.isOperatorRiccatiSolOn_iff]
  refine forall₂_congr fun t _ ↦ ?_
  have hRHS : matCLM (R t + A t * P t + P t * (A t)ᵀ - P t * S t * P t) =
      matCLM (R t) + matCLM (A t) ∘L matCLM (P t) +
        matCLM (P t) ∘L (matCLM (A t)).adjoint -
        matCLM (P t) ∘L matCLM (S t) ∘L matCLM (P t) := by
    simp [matCLM_sub, matCLM_add, matCLM_mul, matCLM_adjoint, ContinuousLinearMap.comp_assoc]
  rw [← hRHS]
  refine ⟨fun h ↦ (matCLMEquiv d).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t h,
    fun h ↦ ?_⟩
  have hback := (matCLMEquiv d).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t h
  change HasDerivWithinAt (fun x ↦ (matCLMEquiv d).symm (matCLM (P x)))
    ((matCLMEquiv d).symm (matCLM (R t + A t * P t + P t * (A t)ᵀ - P t * S t * P t))) I t
    at hback
  have heq1 : (fun x ↦ (matCLMEquiv d).symm (matCLM (P x))) = P :=
    funext fun x ↦ (matCLMEquiv d).symm_apply_apply (P x)
  have heq2 : (matCLMEquiv d).symm
      (matCLM (R t + A t * P t + P t * (A t)ᵀ - P t * S t * P t)) =
      R t + A t * P t + P t * (A t)ᵀ - P t * S t * P t :=
    (matCLMEquiv d).symm_apply_apply _
  rwa [heq1, heq2] at hback

/-- Uniqueness of matrix Riccati solutions on a compact interval `[t₀, T]`. -/
theorem eqOn_Icc_of_isMatrixRiccatiSolOn {d : ℕ} {t₀ T : ℝ}
    {A R S P₁ P₂ : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ContinuousOn A (Icc t₀ T)) (hS : ContinuousOn S (Icc t₀ T))
    (hP₁ : IsMatrixRiccatiSolOn A R S P₁ (Icc t₀ T))
    (hP₂ : IsMatrixRiccatiSolOn A R S P₂ (Icc t₀ T))
    (h0 : P₁ t₀ = P₂ t₀) :
    EqOn P₁ P₂ (Icc t₀ T) := by
  intro t ht
  apply matCLM_injective
  exact ODE.eqOn_Icc_of_isOperatorRiccatiSolOn
    (continuous_matCLM.comp_continuousOn hA) (continuous_matCLM.comp_continuousOn hS)
    (isMatrixRiccatiSolOn_iff_operator.mp hP₁) (isMatrixRiccatiSolOn_iff_operator.mp hP₂)
    (congrArg matCLM h0) ht

/-- Uniqueness of matrix Riccati solutions on `[t₀, ∞)`. -/
theorem eqOn_Ici_of_isMatrixRiccatiSolOn {d : ℕ} {t₀ : ℝ}
    {A R S P₁ P₂ : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ContinuousOn A (Ici t₀)) (hS : ContinuousOn S (Ici t₀))
    (hP₁ : IsMatrixRiccatiSolOn A R S P₁ (Ici t₀))
    (hP₂ : IsMatrixRiccatiSolOn A R S P₂ (Ici t₀))
    (h0 : P₁ t₀ = P₂ t₀) :
    EqOn P₁ P₂ (Ici t₀) := fun _ ht ↦
  eqOn_Icc_of_isMatrixRiccatiSolOn (hA.mono Icc_subset_Ici_self) (hS.mono Icc_subset_Ici_self)
    (hP₁.mono Icc_subset_Ici_self) (hP₂.mono Icc_subset_Ici_self) h0 ⟨ht, le_rfl⟩

/-- Symmetry preservation for matrix Riccati solutions on `[t₀, T]`. -/
theorem isSymm_of_isMatrixRiccatiSolOn {d : ℕ} {t₀ T : ℝ}
    {A R S P : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ContinuousOn A (Icc t₀ T)) (hS : ContinuousOn S (Icc t₀ T))
    (hR : ∀ t ∈ Icc t₀ T, (R t).IsSymm) (hS_symm : ∀ t ∈ Icc t₀ T, (S t).IsSymm)
    (hP : IsMatrixRiccatiSolOn A R S P (Icc t₀ T)) (h0 : (P t₀).IsSymm) :
    ∀ t ∈ Icc t₀ T, (P t).IsSymm := fun t ht ↦
  isSymm_iff_isSelfAdjoint_matCLM.mpr <|
    ODE.isSelfAdjoint_of_isOperatorRiccatiSolOn
      (continuous_matCLM.comp_continuousOn hA) (continuous_matCLM.comp_continuousOn hS)
      (fun s hs ↦ isSymm_iff_isSelfAdjoint_matCLM.mp (hR s hs))
      (fun s hs ↦ isSymm_iff_isSelfAdjoint_matCLM.mp (hS_symm s hs))
      (isMatrixRiccatiSolOn_iff_operator.mp hP)
      (isSymm_iff_isSelfAdjoint_matCLM.mp h0) t ht

/-- Positive-semidefiniteness preservation for matrix Riccati solutions on `[t₀, T]`. -/
theorem posSemidef_of_isMatrixRiccatiSolOn {d : ℕ} {t₀ T : ℝ}
    {A R S P : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ContinuousOn A (Icc t₀ T)) (hS : ContinuousOn S (Icc t₀ T))
    (hR : ∀ t ∈ Icc t₀ T, (R t).PosSemidef) (hS_psd : ∀ t ∈ Icc t₀ T, (S t).PosSemidef)
    (hP : IsMatrixRiccatiSolOn A R S P (Icc t₀ T)) (h0 : (P t₀).PosSemidef) :
    ∀ t ∈ Icc t₀ T, (P t).PosSemidef := fun t ht ↦
  posSemidef_iff_nonneg_matCLM.mpr <|
    ODE.nonneg_of_isOperatorRiccatiSolOn
      (continuous_matCLM.comp_continuousOn hA) (continuous_matCLM.comp_continuousOn hS)
      (fun s hs ↦ posSemidef_iff_nonneg_matCLM.mp (hR s hs))
      (fun s hs ↦ posSemidef_iff_nonneg_matCLM.mp (hS_psd s hs))
      (isMatrixRiccatiSolOn_iff_operator.mp hP)
      (posSemidef_iff_nonneg_matCLM.mp h0) t ht

/-- Global existence on `[t₀, ∞)` of a symmetric positive-semidefinite matrix Riccati solution. -/
theorem exists_posSemidef_matrixRiccati_Ici {d : ℕ} {t₀ : ℝ}
    {A R S : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ContinuousOn A (Ici t₀)) (hR : ContinuousOn R (Ici t₀))
    (hS : ContinuousOn S (Ici t₀))
    (hR_psd : ∀ t ∈ Ici t₀, (R t).PosSemidef) (hS_psd : ∀ t ∈ Ici t₀, (S t).PosSemidef)
    {P₀ : Matrix (Fin d) (Fin d) ℝ} (hP₀ : P₀.PosSemidef) :
    ∃ P : ℝ → Matrix (Fin d) (Fin d) ℝ,
      P t₀ = P₀ ∧
      IsMatrixRiccatiSolOn A R S P (Ici t₀) ∧
      (∀ t ∈ Ici t₀, (P t).PosSemidef) ∧
      (∀ t ∈ Ici t₀, (P t).IsSymm) := by
  obtain ⟨Y, hY0, hY_sol, hY_nn⟩ := ODE.exists_nonneg_operatorRiccati_Ici
    (continuous_matCLM.comp_continuousOn hA) (continuous_matCLM.comp_continuousOn hR)
    (continuous_matCLM.comp_continuousOn hS)
    (fun t ht ↦ posSemidef_iff_nonneg_matCLM.mp (hR_psd t ht))
    (fun t ht ↦ posSemidef_iff_nonneg_matCLM.mp (hS_psd t ht))
    (posSemidef_iff_nonneg_matCLM.mp hP₀)
  let P : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ (matCLMEquiv d).symm (Y t)
  have hYP : ∀ t, matCLM (P t) = Y t := fun t ↦ matCLM_matCLMEquiv_symm (Y t)
  have hP0_eq : P t₀ = P₀ := matCLM_injective (by rw [hYP, hY0])
  have hP_sol : IsMatrixRiccatiSolOn A R S P (Ici t₀) := by
    rw [isMatrixRiccatiSolOn_iff_operator]
    exact hY_sol.congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun t _ ↦ (hYP t).symm
  have hP_psd : ∀ t ∈ Ici t₀, (P t).PosSemidef := fun t ht ↦
    posSemidef_iff_nonneg_matCLM.mpr (by rw [hYP]; exact hY_nn t ht)
  exact ⟨P, hP0_eq, hP_sol, hP_psd,
    fun t ht ↦ Matrix.isHermitian_iff_isSymm.mp (hP_psd t ht).isHermitian⟩

/-- Existence on a compact interval `[t₀, T]` of a symmetric positive-semidefinite matrix Riccati
solution under `ContinuousOn` hypotheses restricted to `[t₀, T]`. -/
theorem exists_posSemidef_matrixRiccati_Icc {d : ℕ} {t₀ T : ℝ} (hT : t₀ ≤ T)
    {A R S : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ContinuousOn A (Icc t₀ T)) (hR : ContinuousOn R (Icc t₀ T))
    (hS : ContinuousOn S (Icc t₀ T))
    (hR_psd : ∀ t ∈ Icc t₀ T, (R t).PosSemidef) (hS_psd : ∀ t ∈ Icc t₀ T, (S t).PosSemidef)
    {P₀ : Matrix (Fin d) (Fin d) ℝ} (hP₀ : P₀.PosSemidef) :
    ∃ P : ℝ → Matrix (Fin d) (Fin d) ℝ,
      P t₀ = P₀ ∧
      IsMatrixRiccatiSolOn A R S P (Icc t₀ T) ∧
      (∀ t ∈ Icc t₀ T, (P t).PosSemidef) ∧
      (∀ t ∈ Icc t₀ T, (P t).IsSymm) := by
  let clamp : ℝ → ℝ := fun t ↦ min t T
  have hclamp_cont : ContinuousOn clamp (Ici t₀) :=
    (continuous_id.min continuous_const).continuousOn
  have hclamp_maps : MapsTo clamp (Ici t₀) (Icc t₀ T) :=
    fun t ht ↦ ⟨le_min ht hT, min_le_right t T⟩
  have hclamp_eq : ∀ t ∈ Icc t₀ T, clamp t = t := fun t ht ↦ min_eq_left ht.2
  obtain ⟨P, hP0, hP_sol, hP_psd, hP_symm⟩ := exists_posSemidef_matrixRiccati_Ici
    (hA.comp hclamp_cont hclamp_maps) (hR.comp hclamp_cont hclamp_maps)
    (hS.comp hclamp_cont hclamp_maps)
    (fun t ht ↦ hR_psd (clamp t) (hclamp_maps ht))
    (fun t ht ↦ hS_psd (clamp t) (hclamp_maps ht)) hP₀
  refine ⟨P, hP0, isMatrixRiccatiSolOn_iff_operator.mpr ?_,
    fun t ht ↦ hP_psd t ht.1, fun t ht ↦ hP_symm t ht.1⟩
  have hY := isMatrixRiccatiSolOn_iff_operator.mp hP_sol
  intro t ht
  have hd := (hY t ht.1).mono (Icc_subset_Ici_self : Icc t₀ T ⊆ Ici t₀)
  simpa only [Function.comp_apply, hclamp_eq t ht] using hd

/-- Strict positive-definiteness preservation for matrix Riccati solutions on `[t₀, T]`:
if `P(t₀)` is positive definite and `R(t), S(t)` are positive semidefinite and continuous on
`[t₀, T]`, then `(P t).PosDef` holds for every `t ∈ [t₀, T]`. -/
theorem posDef_of_isMatrixRiccatiSolOn {d : ℕ} {t₀ T : ℝ}
    {A R S P : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ContinuousOn A (Icc t₀ T)) (hR : ContinuousOn R (Icc t₀ T))
    (hS : ContinuousOn S (Icc t₀ T))
    (hR_psd : ∀ t ∈ Icc t₀ T, (R t).PosSemidef) (hS_psd : ∀ t ∈ Icc t₀ T, (S t).PosSemidef)
    (hP : IsMatrixRiccatiSolOn A R S P (Icc t₀ T)) (h0 : (P t₀).PosDef) :
    ∀ t ∈ Icc t₀ T, (P t).PosDef := by
  intro t ht
  have ht0T : t₀ ≤ T := ht.1.trans ht.2
  have hP_psd := posSemidef_of_isMatrixRiccatiSolOn hA hS hR_psd hS_psd hP h0.posSemidef
  rw [posDef_iff_posSemidef_and_isUnit]
  refine ⟨hP_psd t ht, ?_⟩
  let A_dual : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s ↦ -(A s)ᵀ
  have hA_dual : ContinuousOn A_dual (Icc t₀ T) := by
    have htr : Continuous fun M : Matrix (Fin d) (Fin d) ℝ ↦ -Mᵀ := by fun_prop
    exact htr.comp_continuousOn hA
  obtain ⟨W, hW0, hW_sol, -, -⟩ := exists_posSemidef_matrixRiccati_Icc ht0T
    hA_dual hS hR hS_psd hR_psd h0.inv.posSemidef
  let X := EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)
  let P_op : ℝ → X := fun s ↦ matCLM (P s)
  let W_op : ℝ → X := fun s ↦ matCLM (W s)
  let A_op : ℝ → X := fun s ↦ matCLM (A s)
  let R_op : ℝ → X := fun s ↦ matCLM (R s)
  let S_op : ℝ → X := fun s ↦ matCLM (S s)
  let E_op : ℝ → X := fun s ↦ P_op s ∘L W_op s - ContinuousLinearMap.id ℝ _
  let compL := ContinuousLinearMap.compL ℝ
    (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
  let L : ℝ → (X →L[ℝ] X) := fun s ↦
    compL (A_op s) - compL.flip (A_op s) -
      compL.flip (R_op s ∘L W_op s) - compL (P_op s ∘L S_op s)
  have hP_cont : ContinuousOn P_op (Icc t₀ T) :=
    continuous_matCLM.comp_continuousOn hP.continuousOn
  have hW_cont : ContinuousOn W_op (Icc t₀ T) :=
    continuous_matCLM.comp_continuousOn hW_sol.continuousOn
  have hA_cont : ContinuousOn A_op (Icc t₀ T) := continuous_matCLM.comp_continuousOn hA
  have hR_cont : ContinuousOn R_op (Icc t₀ T) := continuous_matCLM.comp_continuousOn hR
  have hS_cont : ContinuousOn S_op (Icc t₀ T) := continuous_matCLM.comp_continuousOn hS
  have hL_cont : ContinuousOn L (Icc t₀ T) := by
    have h1 : ContinuousOn (fun s ↦ compL (A_op s)) (Icc t₀ T) :=
      compL.continuous.comp_continuousOn hA_cont
    have h2 : ContinuousOn (fun s ↦ compL.flip (A_op s)) (Icc t₀ T) :=
      compL.flip.continuous.comp_continuousOn hA_cont
    have h3 : ContinuousOn (fun s ↦ compL.flip (R_op s ∘L W_op s)) (Icc t₀ T) :=
      compL.flip.continuous.comp_continuousOn (hR_cont.mul hW_cont)
    have h4 : ContinuousOn (fun s ↦ compL (P_op s ∘L S_op s)) (Icc t₀ T) :=
      compL.continuous.comp_continuousOn (hP_cont.mul hS_cont)
    exact ((h1.sub h2).sub h3).sub h4
  have hE_deriv : ∀ s ∈ Icc t₀ T,
      HasDerivWithinAt E_op (L s (E_op s) + 0) (Icc t₀ T) s := by
    intro s hs
    have hdP := isMatrixRiccatiSolOn_iff_operator.mp hP s hs
    have hdW := isMatrixRiccatiSolOn_iff_operator.mp hW_sol s hs
    have hdPW := hdP.clm_comp hdW
    have hdE := hdPW.sub (hasDerivWithinAt_const s (Icc t₀ T) (ContinuousLinearMap.id ℝ _))
    refine hdE.congr_deriv ?_
    have hAd : matCLM (A_dual s) = -(A_op s).adjoint := by
      simp [A_dual, A_op]
    have hAd_adj : (matCLM (A_dual s)).adjoint = -A_op s := by
      simp [A_dual, A_op]
    dsimp only
    rw [hAd_adj, hAd]
    have hL_apply : ∀ U V : X, compL U V = U * V := fun _ _ ↦ rfl
    have hL_flip : ∀ U V : X, compL.flip U V = V * U := fun _ _ ↦ rfl
    have hmul : ∀ U V : X, U ∘L V = U * V := fun _ _ ↦ rfl
    have hid : ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) = 1 := rfl
    dsimp only [L, E_op]
    simp only [sub_apply, map_sub, hL_apply, hL_flip, hmul, hid, A_op, P_op, W_op, R_op, S_op,
      sub_zero, add_zero]
    noncomm_ring
  have hzero_deriv : ∀ s ∈ Icc t₀ T,
      HasDerivWithinAt (fun _ : ℝ ↦ (0 : X)) (L s 0 + 0) (Icc t₀ T) s := by
    intro s _
    simpa using hasDerivWithinAt_const s (Icc t₀ T) (0 : X)
  have hE0 : E_op t₀ = 0 := by
    simp only [E_op, P_op, W_op, hW0, ← matCLM_mul,
      Matrix.mul_nonsing_inv (P t₀) ((Matrix.isUnit_iff_isUnit_det _).mp h0.isUnit),
      matCLM_one, sub_self]
  have hEq0 : E_op t = 0 :=
    ODE.eqOn_Icc_of_hasDerivWithinAt_linear hL_cont hE_deriv hzero_deriv hE0 ht
  have hPW : P t * W t = 1 := by
    apply matCLM_injective
    rw [matCLM_mul, matCLM_one]
    exact sub_eq_zero.mp hEq0
  rw [Matrix.isUnit_iff_isUnit_det]
  exact IsUnit.of_mul_eq_one (W t).det (by rw [← Matrix.det_mul, hPW, Matrix.det_one])

/-- Strict positive-definiteness preservation for matrix Riccati solutions on `[t₀, ∞)`. -/
theorem posDef_of_isMatrixRiccatiSolOn_Ici {d : ℕ} {t₀ : ℝ}
    {A R S P : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ContinuousOn A (Ici t₀)) (hR : ContinuousOn R (Ici t₀))
    (hS : ContinuousOn S (Ici t₀))
    (hR_psd : ∀ t ∈ Ici t₀, (R t).PosSemidef) (hS_psd : ∀ t ∈ Ici t₀, (S t).PosSemidef)
    (hP : IsMatrixRiccatiSolOn A R S P (Ici t₀)) (h0 : (P t₀).PosDef) :
    ∀ t ∈ Ici t₀, (P t).PosDef := fun t ht ↦
  posDef_of_isMatrixRiccatiSolOn (hA.mono Icc_subset_Ici_self) (hR.mono Icc_subset_Ici_self)
    (hS.mono Icc_subset_Ici_self) (fun s hs ↦ hR_psd s hs.1) (fun s hs ↦ hS_psd s hs.1)
    (hP.mono Icc_subset_Ici_self) h0 t ⟨ht, le_rfl⟩

/-- Global existence on `[t₀, ∞)` of a strictly positive-definite matrix Riccati solution when
`P₀.PosDef`. -/
theorem exists_posDef_matrixRiccati_Ici {d : ℕ} {t₀ : ℝ}
    {A R S : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ContinuousOn A (Ici t₀)) (hR : ContinuousOn R (Ici t₀))
    (hS : ContinuousOn S (Ici t₀))
    (hR_psd : ∀ t ∈ Ici t₀, (R t).PosSemidef) (hS_psd : ∀ t ∈ Ici t₀, (S t).PosSemidef)
    {P₀ : Matrix (Fin d) (Fin d) ℝ} (hP₀ : P₀.PosDef) :
    ∃ P : ℝ → Matrix (Fin d) (Fin d) ℝ,
      P t₀ = P₀ ∧
      IsMatrixRiccatiSolOn A R S P (Ici t₀) ∧
      (∀ t ∈ Ici t₀, (P t).PosDef) ∧
      (∀ t ∈ Ici t₀, (P t).IsSymm) := by
  obtain ⟨P, hP0, hP_sol, -, hP_symm⟩ :=
    exists_posSemidef_matrixRiccati_Ici hA hR hS hR_psd hS_psd hP₀.posSemidef
  refine ⟨P, hP0, hP_sol, ?_, hP_symm⟩
  exact posDef_of_isMatrixRiccatiSolOn_Ici hA hR hS hR_psd hS_psd hP_sol (hP0 ▸ hP₀)

/-- Existence and uniqueness on `[t₀, T]` of a strictly positive-definite matrix Riccati solution
when `P₀.PosDef`. -/
theorem exists_posDef_matrixRiccati_Icc {d : ℕ} {t₀ T : ℝ} (hT : t₀ ≤ T)
    {A R S : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ContinuousOn A (Icc t₀ T)) (hR : ContinuousOn R (Icc t₀ T))
    (hS : ContinuousOn S (Icc t₀ T))
    (hR_psd : ∀ t ∈ Icc t₀ T, (R t).PosSemidef) (hS_psd : ∀ t ∈ Icc t₀ T, (S t).PosSemidef)
    {P₀ : Matrix (Fin d) (Fin d) ℝ} (hP₀ : P₀.PosDef) :
    ∃ P : ℝ → Matrix (Fin d) (Fin d) ℝ,
      P t₀ = P₀ ∧
      IsMatrixRiccatiSolOn A R S P (Icc t₀ T) ∧
      (∀ t ∈ Icc t₀ T, (P t).PosDef) ∧
      (∀ t ∈ Icc t₀ T, (P t).IsSymm) ∧
      (∀ Q : ℝ → Matrix (Fin d) (Fin d) ℝ,
        Q t₀ = P₀ → IsMatrixRiccatiSolOn A R S Q (Icc t₀ T) → EqOn Q P (Icc t₀ T)) := by
  obtain ⟨P, hP0, hP_sol, -, hP_symm⟩ :=
    exists_posSemidef_matrixRiccati_Icc hT hA hR hS hR_psd hS_psd hP₀.posSemidef
  refine ⟨P, hP0, hP_sol,
    posDef_of_isMatrixRiccatiSolOn hA hR hS hR_psd hS_psd hP_sol (hP0 ▸ hP₀), hP_symm,
    fun Q hQ0 hQ_sol ↦ eqOn_Icc_of_isMatrixRiccatiSolOn hA hS hQ_sol hP_sol (hQ0.trans hP0.symm)⟩

/-- Uniqueness on `[t₀, T]` for the inhomogeneous linear Euclidean vector ODE
`z'(t) = matCLM (M t) (z t) + b t`. -/
theorem eqOn_Icc_of_linearVecODE {d : ℕ} {t₀ T : ℝ}
    {M : ℝ → Matrix (Fin d) (Fin d) ℝ} (hM : ContinuousOn M (Icc t₀ T))
    {b z₁ z₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz₁ : ∀ t ∈ Icc t₀ T, HasDerivWithinAt z₁ (matCLM (M t) (z₁ t) + b t) (Icc t₀ T) t)
    (hz₂ : ∀ t ∈ Icc t₀ T, HasDerivWithinAt z₂ (matCLM (M t) (z₂ t) + b t) (Icc t₀ T) t)
    (h0 : z₁ t₀ = z₂ t₀) :
    EqOn z₁ z₂ (Icc t₀ T) :=
  ODE.eqOn_Icc_of_hasDerivWithinAt_linear (continuous_matCLM.comp_continuousOn hM) hz₁ hz₂ h0

/-- Existence and uniqueness on `[t₀, T]` for the inhomogeneous linear Euclidean vector ODE
`z'(t) = matCLM (M t) (z t) + b t` with initial state `z(t₀) = z₀`. -/
theorem existsUnique_linearVecODE_Icc {d : ℕ} {t₀ T : ℝ} (hT : t₀ ≤ T)
    {M : ℝ → Matrix (Fin d) (Fin d) ℝ} (hM : ContinuousOn M (Icc t₀ T))
    {b : ℝ → EuclideanSpace ℝ (Fin d)} (hb : ContinuousOn b (Icc t₀ T))
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ z : ℝ → EuclideanSpace ℝ (Fin d),
      z t₀ = z₀ ∧
      (∀ t ∈ Icc t₀ T, HasDerivWithinAt z (matCLM (M t) (z t) + b t) (Icc t₀ T) t) ∧
      (∀ w : ℝ → EuclideanSpace ℝ (Fin d),
        w t₀ = z₀ →
        (∀ t ∈ Icc t₀ T, HasDerivWithinAt w (matCLM (M t) (w t) + b t) (Icc t₀ T) t) →
        EqOn w z (Icc t₀ T)) := by
  obtain ⟨z, hz0, hz_deriv, -⟩ := ODE.exists_hasDerivWithinAt_linear_Icc hT
    (continuous_matCLM.comp_continuousOn hM) hb z₀
  exact ⟨z, hz0, hz_deriv, fun w hw0 hw_deriv ↦
    eqOn_Icc_of_linearVecODE hM hw_deriv hz_deriv (hw0.trans hz0.symm)⟩

end

end MatrixRiccati

end Papers.arxiv_2606_30487
