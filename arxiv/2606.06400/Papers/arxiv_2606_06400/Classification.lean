module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henk Mulder, "Analytic patch trees: branch
   interface inheritance and fractal dimension fields", arXiv:2606.06400 (v1),
   https://arxiv.org/abs/2606.06400v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06400.Conformal
public import Papers.arxiv_2606_06400.Defs
public import Papers.arxiv_2606_06400.HeterogeneousClasses
public import Papers.arxiv_2606_06400.UniformClasses
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Conformal.NormedSpace
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Papers.arxiv_2606_06400.Foliation
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Canonical Conformal Patch Trees and Elementary Classification

Formalization of Subsubsection 4.3.1 (`\label{sec:conformal}`, canonical self-similar conformal
patch tree realisation) and Section 4.4 (`\label{sec:classification}`, elementary classification
hierarchy of analytic patch trees) of Henk Mulder, *Analytic patch trees: branch interface
inheritance and fractal dimension fields* (`arXiv:2606.06400v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `canonicalPatchTreeSystem`, `compatible_canonicalPatchTreeSystem`, `canonicalBranchShift`,
  `canonicalBranchTransport`, `canonicalBranchTransport_one`, `canonicalPatchState`,
  `canonicalConformalAnalyticPatchTree`: autonomous linear generator system in
  $\mathbb{R}^2 \simeq \mathbb{C}$, similarity transport maps, and genuine `AnalyticPatchTree N 2 2`
  realisation for $\phi(z) = A + k z$ ($k \neq 0$).
- `IsInterfacePreserving`, `IsInterfaceModifying`,
  `isInterfaceModifying_iff_not_isInterfacePreserving`,
  `isInterfacePreserving_or_isInterfaceModifying`: complementary translation-preserving and
  interface-modifying classes of analytic patch trees.
- `IsConformalPatchClass`, `IsConformalPatchClass.conformal_and_metric`: conformal patch tree
  class characterized by the log-polar Cauchy–Riemann equations and conformal metric scaling.
- `IsCanonicalSelfSimilarConformalClass`,
  `IsCanonicalSelfSimilarConformalClass.isConformalPatchClass`,
  `IsCanonicalSelfSimilarConformalClass.isInterfaceModifying_of_ne_one`,
  `IsCanonicalSelfSimilarConformalClass.isInterfaceModifying_of_contractive`: canonical
  self-similar conformal subclass and its inclusion in the conformal and interface-modifying
  classes.
- `uniformAnalyticPatchTree_isInterfacePreserving`,
  `uniformAnalyticPatchTree_not_isConformalPatchClass`,
  `uniformAnalyticPatchTree_conformal_not_canonical`,
  `heterogeneousAnalyticPatchTree_isInterfaceModifying`,
  `canonicalConformalAnalyticPatchTree_classification`,
  `classification_strict_hierarchy_witnesses`: complete classification theorems and concrete
  `AnalyticPatchTree 2 2 2` witnesses separating every pair of classes.

## Source correspondence

- `AG2_final.tex` (`arXiv:2606.06400v1`):
  - Subsubsection 4.3.1, Theorem 4.2, Remark 4.3, and Figure 3: `canonicalPatchTreeSystem`,
    `canonicalBranchShift`,
    `canonicalBranchTransport`, `canonicalPatchState`, `canonicalConformalAnalyticPatchTree`,
    `canonicalConformalAnalyticPatchTree_classification`.
  - Section 4.4: `IsInterfacePreserving`, `IsInterfaceModifying`,
    `IsConformalPatchClass`, `IsCanonicalSelfSimilarConformalClass`,
    `uniformAnalyticPatchTree_isInterfacePreserving`,
    `uniformAnalyticPatchTree_not_isConformalPatchClass`,
    `uniformAnalyticPatchTree_conformal_not_canonical`,
    `heterogeneousAnalyticPatchTree_isInterfaceModifying`,
    `classification_strict_hierarchy_witnesses`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_06400

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace Topology

/-! ### Section 1: Private Differential and Complex-Affine Helpers -/

section Helpers

private lemma norm_cos_sin_vec2 (α : ℝ) : ‖!₂[Real.cos α, Real.sin α]‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [Real.cos_sq_add_sin_sq]

private lemma fderiv_comp_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {p : ℝ × ℝ} {v : F} (hdiff : DifferentiableAt ℝ f p)
    (hd : HasDerivAt (fun t ↦ f (t, p.2)) v p.1) : fderiv ℝ f p (1, 0) = v :=
  (hdiff.hasFDerivAt.comp_hasDerivAt p.1
    (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))).unique hd

private lemma fderiv_comp_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {p : ℝ × ℝ} {v : F} (hdiff : DifferentiableAt ℝ f p)
    (hd : HasDerivAt (fun t ↦ f (p.1, t)) v p.2) : fderiv ℝ f p (0, 1) = v :=
  (hdiff.hasFDerivAt.comp_hasDerivAt p.2
    (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))).unique hd

private def complexMulLinear (c : ℂ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  complexToEuclidean2.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ).comp
      complexToEuclidean2.symm.toContinuousLinearEquiv.toContinuousLinearMap)

private lemma complexMulLinear_apply (c : ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    complexMulLinear c x = complexToEuclidean2 (c * complexToEuclidean2.symm x) := rfl

private lemma analyticAt_complexAffine (a b : ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    AnalyticAt ℝ (fun y ↦ complexToEuclidean2 (a * complexToEuclidean2.symm y + b)) x := by
  have hEq : (fun y ↦ complexToEuclidean2 (a * complexToEuclidean2.symm y + b)) =
      fun y ↦ complexMulLinear a y + complexToEuclidean2 b := funext fun y ↦ by
    rw [complexMulLinear_apply, ← map_add]
  rw [hEq]; exact ((complexMulLinear a).analyticAt x).add analyticAt_const

end Helpers

/-! ### Section 2: Canonical Self-Similar Conformal Analytic Patch Tree -/

section CanonicalConformalTree

/-- Autonomous linear generator system in $\mathbb{R}^2 \simeq \mathbb{C}$ corresponding to
$F'(z) = k(F(z) - F_0)$. -/
def canonicalPatchTreeSystem (k F₀ : ℂ) : PatchGeneratorSystem 2 where
  V₁ := fun _ x ↦ complexToEuclidean2 (k * (complexToEuclidean2.symm x - F₀))
  V₂ := fun _ x ↦ complexToEuclidean2 (Complex.I * k * (complexToEuclidean2.symm x - F₀))

/-- Transverse generator field of `canonicalPatchTreeSystem`. -/
@[simp, grind =] lemma canonicalPatchTreeSystem_V₁ (k F₀ : ℂ) (s : ℝ × ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (canonicalPatchTreeSystem k F₀).V₁ s x =
      complexToEuclidean2 (k * (complexToEuclidean2.symm x - F₀)) := by rfl

/-- Longitudinal generator field of `canonicalPatchTreeSystem`. -/
@[simp, grind =] lemma canonicalPatchTreeSystem_V₂ (k F₀ : ℂ) (s : ℝ × ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (canonicalPatchTreeSystem k F₀).V₂ s x =
      complexToEuclidean2 (Complex.I * k * (complexToEuclidean2.symm x - F₀)) := by rfl

/-- Frobenius commutator compatibility of `canonicalPatchTreeSystem k F₀` on `Ω`. -/
theorem compatible_canonicalPatchTreeSystem (k F₀ : ℂ)
    (Ω : Set ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 2))) :
    IsFrobeniusCompatible2DOn (canonicalPatchTreeSystem k F₀) Ω := fun p _ ↦ by
  let L₁ := complexMulLinear k; let L₂ := complexMulLinear (Complex.I * k)
  let c₁ := complexToEuclidean2 (-(k * F₀)); let c₂ := complexToEuclidean2 (-(Complex.I * k * F₀))
  have hV₁ : (fun y ↦ (canonicalPatchTreeSystem k F₀).V₁ p.1 y) = fun y ↦ L₁ y + c₁ :=
    funext fun y ↦ by
      dsimp [canonicalPatchTreeSystem]
      rw [complexMulLinear_apply, ← map_add]
      exact congrArg complexToEuclidean2 (by ring)
  have hV₂ : (fun y ↦ (canonicalPatchTreeSystem k F₀).V₂ p.1 y) = fun y ↦ L₂ y + c₂ :=
    funext fun y ↦ by
      dsimp [canonicalPatchTreeSystem]
      rw [complexMulLinear_apply, ← map_add]
      exact congrArg complexToEuclidean2 (by ring)
  have hf1 : HasFDerivAt (fun y ↦ (canonicalPatchTreeSystem k F₀).V₁ p.1 y) L₁ p.2 := by
    rw [hV₁]; exact L₁.hasFDerivAt.add_const c₁
  have hf2 : HasFDerivAt (fun y ↦ (canonicalPatchTreeSystem k F₀).V₂ p.1 y) L₂ p.2 := by
    rw [hV₂]; exact L₂.hasFDerivAt.add_const c₂
  dsimp only [canonicalPatchTreeSystem]; simp only [fderiv_const_apply, zero_apply, zero_add]
  dsimp only [canonicalPatchTreeSystem] at hf1 hf2
  rw [hf1.fderiv, hf2.fderiv]; dsimp only [L₁, L₂, complexMulLinear_apply]
  rw [complexToEuclidean2.symm_apply_apply, complexToEuclidean2.symm_apply_apply]
  exact congrArg complexToEuclidean2 (by ring)

/-- Cumulative complex branch shift $\sum_j \delta(w_j)$ along a word `w`. -/
def canonicalBranchShift {N : ℕ} (δ : Fin N → ℂ) (w : Dynamics.Word (Fin N)) : ℂ := (w.map δ).sum

/-- Definitional unfolding of `canonicalBranchShift`. -/
lemma canonicalBranchShift_def {N : ℕ} (δ : Fin N → ℂ) (w : Dynamics.Word (Fin N)) :
    canonicalBranchShift δ w = (w.map δ).sum := by rfl

/-- Pointwise evaluation of `canonicalBranchShift`. -/
@[simp, grind =] lemma canonicalBranchShift_apply {N : ℕ} (δ : Fin N → ℂ)
    (w : Dynamics.Word (Fin N)) : canonicalBranchShift δ w = (w.map δ).sum := by rfl

/-- Similarity transport map $x \mapsto F_0 + c(x - F_0)$ centered at `F₀` in $\mathbb{R}^2$. -/
def canonicalBranchTransport (F₀ c : ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := complexToEuclidean2 (F₀ + c * (complexToEuclidean2.symm x - F₀))

/-- Definitional unfolding of `canonicalBranchTransport`. -/
lemma canonicalBranchTransport_def (F₀ c : ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    canonicalBranchTransport F₀ c x =
      complexToEuclidean2 (F₀ + c * (complexToEuclidean2.symm x - F₀)) := by rfl

/-- Pointwise evaluation of `canonicalBranchTransport`. -/
@[simp, grind =] lemma canonicalBranchTransport_apply (F₀ c : ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    canonicalBranchTransport F₀ c x =
      complexToEuclidean2 (F₀ + c * (complexToEuclidean2.symm x - F₀)) := by rfl

/-- For `c = 1`, `canonicalBranchTransport F₀ 1` reduces to `transparentTransport 2`. -/
theorem canonicalBranchTransport_one (F₀ : ℂ) :
    canonicalBranchTransport F₀ 1 = transparentTransport 2 := funext fun x ↦ by
  simp only [canonicalBranchTransport_apply, one_mul, add_sub_cancel,
    complexToEuclidean2.apply_symm_apply, transparentTransport_apply]

/-- Canonical conformal patch state across words `w`. -/
def canonicalPatchState {N : ℕ} (A k F₀ : ℂ) (L : ℝ) (δ : Fin N → ℂ)
    (w : Dynamics.Word (Fin N)) (s : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  conformalPatchRealisation
    (canonicalConformalMap (A + canonicalBranchShift δ w + Complex.I * k * ((w.length : ℂ) * L))
      k F₀) s

/-- Definitional unfolding of `canonicalPatchState`. -/
lemma canonicalPatchState_def {N : ℕ} (A k F₀ : ℂ) (L : ℝ) (δ : Fin N → ℂ)
    (w : Dynamics.Word (Fin N)) (s : ℝ × ℝ) :
    canonicalPatchState A k F₀ L δ w s = conformalPatchRealisation (canonicalConformalMap
      (A + canonicalBranchShift δ w + Complex.I * k * ((w.length : ℂ) * L)) k F₀) s := by rfl

/-- Pointwise evaluation of `canonicalPatchState`. -/
@[simp, grind =] lemma canonicalPatchState_apply {N : ℕ} (A k F₀ : ℂ) (L : ℝ) (δ : Fin N → ℂ)
    (w : Dynamics.Word (Fin N)) (s : ℝ × ℝ) :
    canonicalPatchState A k F₀ L δ w s = conformalPatchRealisation (canonicalConformalMap
      (A + canonicalBranchShift δ w + Complex.I * k * ((w.length : ℂ) * L)) k F₀) s := by rfl

/-- Root patch of `canonicalPatchState` agrees with `conformalPatchRealisation`. -/
theorem canonicalPatchState_nil {N : ℕ} (A k F₀ : ℂ) (L : ℝ) (δ : Fin N → ℂ) (s : ℝ × ℝ) :
    canonicalPatchState A k F₀ L δ [] s =
      conformalPatchRealisation (canonicalConformalMap A k F₀) s := by
  simp [canonicalPatchState_apply]

private lemma sol_canonicalPatchState {N : ℕ} (A k F₀ : ℂ) (L : ℝ) (hk : k ≠ 0)
    (δ : Fin N → ℂ) (w : Dynamics.Word (Fin N)) :
    IsPatchGeneratorSolOn (canonicalPatchTreeSystem k F₀)
      (canonicalPatchState A k F₀ L δ w) Set.univ := fun s _ ↦ by
  let Aw := A + canonicalBranchShift δ w + Complex.I * k * ((w.length : ℂ) * L)
  let F := canonicalConformalMap Aw k F₀
  have hF_deriv := (thm_canonical_selfsimilar Aw k F₀ L hk).1
  have hF_eq : ∀ z : ℂ, Complex.exp (canonicalConformalField Aw k z) = k * (F z - F₀) := fun z ↦ by
    dsimp only [F]
    rw [canonicalConformalMap_apply, canonicalConformalField_apply, Complex.exp_add,
      add_sub_cancel_right]
    have hdiv : Complex.exp Aw / k * Complex.exp (k * z) =
        (Complex.exp Aw * Complex.exp (k * z)) / k := by ring
    rw [hdiv, mul_div_cancel₀ _ hk]
  have hline₁ : HasDerivAt (fun t : ℝ ↦ (⟨t, s.2⟩ : ℂ)) 1 s.1 :=
    (((hasDerivAt_id s.1).ofReal_comp).add_const (Complex.I * (s.2 : ℂ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ Complex.ext (by simp) (by simp))
  have hline₂ : HasDerivAt (fun t : ℝ ↦ (⟨s.1, t⟩ : ℂ)) Complex.I s.2 :=
    ((((hasDerivAt_id s.2).ofReal_comp.const_mul Complex.I).const_add
      (s.1 : ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ Complex.ext (by simp) (by simp))).congr_deriv
      (mul_one _)
  have hd₁_c : HasDerivAt (fun t : ℝ ↦ F ⟨t, s.2⟩) (k * (F ⟨s.1, s.2⟩ - F₀)) s.1 := by
    have h1 := ((hF_deriv ⟨s.1, s.2⟩).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s.1 hline₁
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    exact hF_eq ⟨s.1, s.2⟩
  have hd₂_c : HasDerivAt (fun t : ℝ ↦ F ⟨s.1, t⟩)
      (Complex.I * k * (F ⟨s.1, s.2⟩ - F₀)) s.2 := by
    have h2 := ((hF_deriv ⟨s.1, s.2⟩).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s.2 hline₂
    refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    rw [hF_eq ⟨s.1, s.2⟩]; ring
  dsimp only [canonicalPatchState, conformalPatchRealisation_apply, canonicalPatchTreeSystem]
  rw [complexToEuclidean2.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · convert (complexToEuclidean2.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt s.1
      hd₁_c) <;> rfl
  · convert (complexToEuclidean2.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt s.2
      hd₂_c) <;> rfl

/-- Genuine `AnalyticPatchTree N 2 2` witness for the canonical self-similar conformal patch
tree with generator $\phi(z) = A + k z$ ($k \neq 0$) and center $F_0$. -/
def canonicalConformalAnalyticPatchTree {N : ℕ} (W L : ℝ) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (A k F₀ : ℂ) (hk : k ≠ 0) (δ : Fin N → ℂ) : AnalyticPatchTree N 2 2 where
  W := W; L := L; hW := hW; hL := hL
  sys := fun _ ↦ canonicalPatchTreeSystem k F₀
  transport := fun _ j ↦ canonicalBranchTransport F₀ (Complex.exp (δ j)); proj := id
  state := canonicalPatchState A k F₀ L δ
  sol_state := fun w ↦
    (sol_canonicalPatchState A k F₀ L hk δ w).mono (Set.subset_univ _)
  inherited_state := fun w j s₁ _ ↦ by
    simp only [canonicalPatchState_apply, conformalPatchRealisation_apply,
      canonicalConformalMap_apply, canonicalBranchTransport_apply,
      complexToEuclidean2.symm_apply_apply, canonicalBranchShift_apply, List.map_append,
      List.map_singleton, List.sum_append, List.sum_singleton, List.length_append,
      List.length_singleton, Nat.cast_add, Nat.cast_one]
    congr 1
    have hmk0 : (⟨s₁, 0⟩ : ℂ) = (s₁ : ℂ) := Complex.ext rfl rfl
    have hmkL : (⟨s₁, L⟩ : ℂ) = (s₁ : ℂ) + Complex.I * (L : ℂ) :=
      Complex.ext (by simp) (by simp)
    have hexp :
        Complex.exp (A + ((w.map δ).sum + δ j) + Complex.I * k * (((w.length : ℂ) + 1) * L)) *
          Complex.exp (k * ⟨s₁, 0⟩) = Complex.exp (δ j) *
          (Complex.exp (A + (w.map δ).sum + Complex.I * k * ((w.length : ℂ) * L)) *
            Complex.exp (k * ⟨s₁, L⟩)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, hmk0, hmkL]; congr 1; ring
    calc _ = (Complex.exp (A + ((w.map δ).sum + δ j) +
          Complex.I * k * (((w.length : ℂ) + 1) * L)) * Complex.exp (k * ⟨s₁, 0⟩)) / k + F₀ := by
          ring
      _ = Complex.exp (δ j) * (Complex.exp (A + (w.map δ).sum +
            Complex.I * k * ((w.length : ℂ) * L)) * Complex.exp (k * ⟨s₁, L⟩)) / k + F₀ := by
          rw [hexp]
      _ = _ := by ring
  domNbhd := fun _ ↦ Set.univ; stateNbhd := fun _ ↦ Set.univ
  isOpen_domNbhd := fun _ ↦ isOpen_univ; patchDomain_subset := fun _ ↦ Set.subset_univ _
  isOpen_stateNbhd := fun _ ↦ isOpen_univ
  analytic_V₁ := fun _ p _ ↦
    ((analyticAt_complexAffine k (-(k * F₀)) p.2).comp_of_eq analyticAt_snd rfl).congr
      (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only [Function.comp_def, canonicalPatchTreeSystem]
        exact congrArg complexToEuclidean2 (by ring))
  analytic_V₂ := fun _ p _ ↦
    ((analyticAt_complexAffine (Complex.I * k) (-(Complex.I * k * F₀)) p.2).comp_of_eq
      analyticAt_snd rfl).congr (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only [Function.comp_def, canonicalPatchTreeSystem]
        exact congrArg complexToEuclidean2 (by ring))
  compatible := fun _ ↦ compatible_canonicalPatchTreeSystem k F₀ _
  analytic_transport := fun _ j x _ ↦
    (analyticAt_complexAffine (Complex.exp (δ j)) (F₀ - Complex.exp (δ j) * F₀) x).congr
      (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only [canonicalBranchTransport]; exact congrArg complexToEuclidean2 (by ring))
  analytic_state := fun w s _ ↦ by
    let Aw := A + canonicalBranchShift δ w + Complex.I * k * ((w.length : ℂ) * L)
    let toC : ℝ × ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (Complex.I • Complex.ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have htoC : ∀ q : ℝ × ℝ, toC q = ⟨q.1, q.2⟩ := fun q ↦
      Complex.ext (by simp [toC]) (by simp [toC])
    have hhol : AnalyticOnNhd ℂ (canonicalConformalMap Aw k F₀) Set.univ := fun z _ ↦ by
      have heq : canonicalConformalMap Aw k F₀ =
          fun w ↦ (Complex.exp Aw / k) * Complex.exp (k * w) + F₀ :=
        funext fun w ↦ canonicalConformalMap_apply Aw k F₀ w
      rw [heq]
      exact (analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).cexp)).add analyticAt_const
    have hcomp := (complexToEuclidean2.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt
      _).comp_of_eq (((hhol ⟨s.1, s.2⟩ (Set.mem_univ _)).restrictScalars).comp_of_eq
        (toC.analyticAt s) (htoC s)) rfl
    refine hcomp.congr (Filter.Eventually.of_forall fun q ↦ ?_)
    simp [canonicalPatchState_apply, conformalPatchRealisation_apply, htoC q, Aw]
  sol_state_nbhd := sol_canonicalPatchState A k F₀ L hk δ
  analytic_proj := analyticOnNhd_id

/-- Transverse width field of `canonicalConformalAnalyticPatchTree`. -/
@[simp, grind =] lemma canonicalConformalAnalyticPatchTree_W {N : ℕ} (W L : ℝ) (hW : 0 ≤ W)
    (hL : 0 ≤ L) (A k F₀ : ℂ) (hk : k ≠ 0) (δ : Fin N → ℂ) :
    (canonicalConformalAnalyticPatchTree W L hW hL A k F₀ hk δ).W = W := by rfl

/-- Longitudinal depth field of `canonicalConformalAnalyticPatchTree`. -/
@[simp, grind =] lemma canonicalConformalAnalyticPatchTree_L {N : ℕ} (W L : ℝ) (hW : 0 ≤ W)
    (hL : 0 ≤ L) (A k F₀ : ℂ) (hk : k ≠ 0) (δ : Fin N → ℂ) :
    (canonicalConformalAnalyticPatchTree W L hW hL A k F₀ hk δ).L = L := by rfl

/-- Generator system field of `canonicalConformalAnalyticPatchTree`. -/
@[simp, grind =] lemma canonicalConformalAnalyticPatchTree_sys {N : ℕ} (W L : ℝ) (hW : 0 ≤ W)
    (hL : 0 ≤ L) (A k F₀ : ℂ) (hk : k ≠ 0) (δ : Fin N → ℂ) (w : Dynamics.Word (Fin N)) :
    (canonicalConformalAnalyticPatchTree W L hW hL A k F₀ hk δ).sys w =
      canonicalPatchTreeSystem k F₀ := by rfl

/-- Branch transport field of `canonicalConformalAnalyticPatchTree`. -/
@[simp, grind =] lemma canonicalConformalAnalyticPatchTree_transport {N : ℕ} (W L : ℝ)
    (hW : 0 ≤ W) (hL : 0 ≤ L) (A k F₀ : ℂ) (hk : k ≠ 0) (δ : Fin N → ℂ)
    (w : Dynamics.Word (Fin N)) (j : Fin N) :
    (canonicalConformalAnalyticPatchTree W L hW hL A k F₀ hk δ).transport w j =
      canonicalBranchTransport F₀ (Complex.exp (δ j)) := by rfl

/-- Realisation projection field of `canonicalConformalAnalyticPatchTree`. -/
@[simp, grind =] lemma canonicalConformalAnalyticPatchTree_proj {N : ℕ} (W L : ℝ) (hW : 0 ≤ W)
    (hL : 0 ≤ L) (A k F₀ : ℂ) (hk : k ≠ 0) (δ : Fin N → ℂ) :
    (canonicalConformalAnalyticPatchTree W L hW hL A k F₀ hk δ).proj = id := by rfl

/-- Patch state field of `canonicalConformalAnalyticPatchTree`. -/
@[simp, grind =] lemma canonicalConformalAnalyticPatchTree_state {N : ℕ} (W L : ℝ) (hW : 0 ≤ W)
    (hL : 0 ≤ L) (A k F₀ : ℂ) (hk : k ≠ 0) (δ : Fin N → ℂ) (w : Dynamics.Word (Fin N)) :
    (canonicalConformalAnalyticPatchTree W L hW hL A k F₀ hk δ).state w =
      canonicalPatchState A k F₀ L δ w := by rfl

/-- Domain neighborhood field of `canonicalConformalAnalyticPatchTree`. -/
@[simp, grind =] lemma canonicalConformalAnalyticPatchTree_domNbhd {N : ℕ} (W L : ℝ) (hW : 0 ≤ W)
    (hL : 0 ≤ L) (A k F₀ : ℂ) (hk : k ≠ 0) (δ : Fin N → ℂ) (w : Dynamics.Word (Fin N)) :
    (canonicalConformalAnalyticPatchTree W L hW hL A k F₀ hk δ).domNbhd w = Set.univ := by rfl

end CanonicalConformalTree

/-! ### Section 3: Elementary Classification of Patch Trees -/

section Classification

/-- Interface-preserving patch tree class. -/
def IsInterfacePreserving {N n e : ℕ} (T : AnalyticPatchTree N n e) : Prop :=
  ∀ w : Dynamics.Word (Fin N), ∃ v : EuclideanSpace ℝ (Fin e),
    ∀ s₁ ∈ Set.Icc 0 T.W,
      interfaceEvolutionOp T.proj T.L (T.state w) s₁ = baseInterface (T.realised w) s₁ + v

/-- Definitional unfolding of `IsInterfacePreserving`. -/
lemma isInterfacePreserving_def {N n e : ℕ} (T : AnalyticPatchTree N n e) :
    IsInterfacePreserving T ↔ ∀ w : Dynamics.Word (Fin N), ∃ v : EuclideanSpace ℝ (Fin e),
      ∀ s₁ ∈ Set.Icc 0 T.W, interfaceEvolutionOp T.proj T.L (T.state w) s₁ =
        baseInterface (T.realised w) s₁ + v := by rfl

/-- Characterization of `IsInterfacePreserving`. -/
@[simp, grind =] lemma isInterfacePreserving_iff {N n e : ℕ} (T : AnalyticPatchTree N n e) :
    IsInterfacePreserving T ↔ ∀ w : Dynamics.Word (Fin N), ∃ v : EuclideanSpace ℝ (Fin e),
      ∀ s₁ ∈ Set.Icc 0 T.W, interfaceEvolutionOp T.proj T.L (T.state w) s₁ =
        baseInterface (T.realised w) s₁ + v := by rfl

/-- Strictly interface-modifying patch tree class. -/
def IsInterfaceModifying {N n e : ℕ} (T : AnalyticPatchTree N n e) : Prop :=
  ∃ w : Dynamics.Word (Fin N), ∀ v : EuclideanSpace ℝ (Fin e),
    ∃ s₁ ∈ Set.Icc 0 T.W,
      interfaceEvolutionOp T.proj T.L (T.state w) s₁ ≠ baseInterface (T.realised w) s₁ + v

/-- Definitional unfolding of `IsInterfaceModifying`. -/
lemma isInterfaceModifying_def {N n e : ℕ} (T : AnalyticPatchTree N n e) :
    IsInterfaceModifying T ↔ ∃ w : Dynamics.Word (Fin N), ∀ v : EuclideanSpace ℝ (Fin e),
      ∃ s₁ ∈ Set.Icc 0 T.W, interfaceEvolutionOp T.proj T.L (T.state w) s₁ ≠
        baseInterface (T.realised w) s₁ + v := by rfl

/-- Characterization of `IsInterfaceModifying`. -/
@[simp, grind =] lemma isInterfaceModifying_iff {N n e : ℕ} (T : AnalyticPatchTree N n e) :
    IsInterfaceModifying T ↔ ∃ w : Dynamics.Word (Fin N), ∀ v : EuclideanSpace ℝ (Fin e),
      ∃ s₁ ∈ Set.Icc 0 T.W, interfaceEvolutionOp T.proj T.L (T.state w) s₁ ≠
        baseInterface (T.realised w) s₁ + v := by rfl

/-- `IsInterfaceModifying` is the logical negation of `IsInterfacePreserving`. -/
theorem isInterfaceModifying_iff_not_isInterfacePreserving {N n e : ℕ}
    (T : AnalyticPatchTree N n e) : IsInterfaceModifying T ↔ ¬ IsInterfacePreserving T := by
  simp only [isInterfaceModifying_iff, isInterfacePreserving_iff, not_forall, not_exists, ne_eq,
    exists_prop]

/-- Exhaustive dichotomy between `IsInterfacePreserving` and `IsInterfaceModifying`. -/
theorem isInterfacePreserving_or_isInterfaceModifying {N n e : ℕ}
    (T : AnalyticPatchTree N n e) : IsInterfacePreserving T ∨ IsInterfaceModifying T :=
  (em (IsInterfacePreserving T)).imp_right
    (isInterfaceModifying_iff_not_isInterfacePreserving T).mpr

/-- Conformal patch tree class. -/
def IsConformalPatchClass {N n : ℕ} (T : AnalyticPatchTree N n 2) : Prop :=
  ∀ w : Dynamics.Word (Fin N), ∃ (ρ θ : ℝ × ℝ → ℝ) (F : ℂ → ℂ),
    SatisfiesLogPolarCR ρ θ (T.domNbhd w) ∧ (∀ p ∈ T.domNbhd w,
      HasDerivAt F (Complex.exp (conformalLogField ρ θ ⟨p.1, p.2⟩)) ⟨p.1, p.2⟩) ∧
      (∀ s ∈ T.domNbhd w, T.realised w s = conformalPatchRealisation F s)

/-- Definitional unfolding of `IsConformalPatchClass`. -/
lemma isConformalPatchClass_def {N n : ℕ} (T : AnalyticPatchTree N n 2) :
    IsConformalPatchClass T ↔ ∀ w : Dynamics.Word (Fin N), ∃ (ρ θ : ℝ × ℝ → ℝ) (F : ℂ → ℂ),
      SatisfiesLogPolarCR ρ θ (T.domNbhd w) ∧ (∀ p ∈ T.domNbhd w,
        HasDerivAt F (Complex.exp (conformalLogField ρ θ ⟨p.1, p.2⟩)) ⟨p.1, p.2⟩) ∧
        (∀ s ∈ T.domNbhd w, T.realised w s = conformalPatchRealisation F s) := by rfl

/-- Characterization of `IsConformalPatchClass`. -/
@[simp, grind =] lemma isConformalPatchClass_iff {N n : ℕ} (T : AnalyticPatchTree N n 2) :
    IsConformalPatchClass T ↔ ∀ w : Dynamics.Word (Fin N), ∃ (ρ θ : ℝ × ℝ → ℝ) (F : ℂ → ℂ),
      SatisfiesLogPolarCR ρ θ (T.domNbhd w) ∧ (∀ p ∈ T.domNbhd w,
        HasDerivAt F (Complex.exp (conformalLogField ρ θ ⟨p.1, p.2⟩)) ⟨p.1, p.2⟩) ∧
        (∀ s ∈ T.domNbhd w, T.realised w s = conformalPatchRealisation F s) := by rfl

/-- Every patch of a tree in `IsConformalPatchClass` is locally conformal on `T.domNbhd w`. -/
theorem IsConformalPatchClass.conformal_and_metric {N n : ℕ} {T : AnalyticPatchTree N n 2}
    (hT : IsConformalPatchClass T) (w : Dynamics.Word (Fin N)) :
    ∃ ρ θ : ℝ × ℝ → ℝ, SatisfiesLogPolarCR ρ θ (T.domNbhd w) ∧ ∀ p ∈ T.domNbhd w,
      ConformalAt (T.realised w ∘ WithLp.ofLp) (WithLp.toLp 2 p) ∧
      (∀ u v : ℝ × ℝ, inner ℝ (fderiv ℝ (T.realised w) p u) (fderiv ℝ (T.realised w) p v) =
        (ρ p) ^ 2 * (u.1 * v.1 + u.2 * v.2)) ∧
      inner ℝ (fderiv ℝ (T.realised w) p (1, 0)) (fderiv ℝ (T.realised w) p (0, 1)) = 0 ∧
      ‖fderiv ℝ (T.realised w) p (1, 0)‖ = ρ p ∧ ‖fderiv ℝ (T.realised w) p (0, 1)‖ = ρ p := by
  rcases hT w with ⟨ρ, θ, F, hCR, hF, hEq⟩
  refine ⟨ρ, θ, hCR, fun p hp ↦ ?_⟩
  have hfderiv_eq : fderiv ℝ (T.realised w) p =
      fderiv ℝ (fun s ↦ complexToEuclidean2 (F ⟨s.1, s.2⟩)) p :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem ((T.isOpen_domNbhd w).mem_nhds hp) hEq)
  rcases thm_conformal_patch_tree (hCR.2.2.2.1 p hp) (hF p hp) with
    ⟨_, hconf, hmet, horth, hsp1, hsp2, _, _⟩
  refine ⟨hconf.congr (x := WithLp.toLp 2 p) hp
    ((T.isOpen_domNbhd w).preimage (WithLp.prod_continuous_ofLp 2 ℝ ℝ)) fun q hq ↦ hEq _ hq,
    ?_, ?_, ?_, ?_⟩
  · simpa only [hfderiv_eq] using hmet
  · simpa only [hfderiv_eq] using horth
  · simpa only [hfderiv_eq] using hsp1
  · simpa only [hfderiv_eq] using hsp2

/-- Canonical self-similar conformal patch tree class. -/
def IsCanonicalSelfSimilarConformalClass {N n : ℕ} (T : AnalyticPatchTree N n 2) : Prop :=
  ∃ (k F₀ : ℂ) (A : Dynamics.Word (Fin N) → ℂ), k ≠ 0 ∧
    (∀ w : Dynamics.Word (Fin N), ∀ s ∈ T.domNbhd w,
      T.realised w s = conformalPatchRealisation (canonicalConformalMap (A w) k F₀) s) ∧
    (∀ w : Dynamics.Word (Fin N), ∀ s₁ ∈ Set.Icc 0 T.W,
      let a := Complex.exp (Complex.I * k * T.L); let b := (1 - a) * F₀
      complexToEuclidean2.symm (interfaceEvolutionOp T.proj T.L (T.state w) s₁) =
        complexSimilarity a b (complexToEuclidean2.symm (baseInterface (T.realised w) s₁)))

/-- Definitional unfolding of `IsCanonicalSelfSimilarConformalClass`. -/
lemma isCanonicalSelfSimilarConformalClass_def {N n : ℕ} (T : AnalyticPatchTree N n 2) :
    IsCanonicalSelfSimilarConformalClass T ↔ ∃ (k F₀ : ℂ) (A : Dynamics.Word (Fin N) → ℂ),
      k ≠ 0 ∧ (∀ w : Dynamics.Word (Fin N), ∀ s ∈ T.domNbhd w,
        T.realised w s = conformalPatchRealisation (canonicalConformalMap (A w) k F₀) s) ∧
      (∀ w : Dynamics.Word (Fin N), ∀ s₁ ∈ Set.Icc 0 T.W,
        let a := Complex.exp (Complex.I * k * T.L); let b := (1 - a) * F₀
        complexToEuclidean2.symm (interfaceEvolutionOp T.proj T.L (T.state w) s₁) =
          complexSimilarity a b (complexToEuclidean2.symm (baseInterface (T.realised w) s₁))) := by
  rfl

/-- Characterization of `IsCanonicalSelfSimilarConformalClass`. -/
@[simp, grind =] lemma isCanonicalSelfSimilarConformalClass_iff {N n : ℕ}
    (T : AnalyticPatchTree N n 2) :
    IsCanonicalSelfSimilarConformalClass T ↔ ∃ (k F₀ : ℂ) (A : Dynamics.Word (Fin N) → ℂ),
      k ≠ 0 ∧ (∀ w : Dynamics.Word (Fin N), ∀ s ∈ T.domNbhd w,
        T.realised w s = conformalPatchRealisation (canonicalConformalMap (A w) k F₀) s) ∧
      (∀ w : Dynamics.Word (Fin N), ∀ s₁ ∈ Set.Icc 0 T.W,
        let a := Complex.exp (Complex.I * k * T.L); let b := (1 - a) * F₀
        complexToEuclidean2.symm (interfaceEvolutionOp T.proj T.L (T.state w) s₁) =
          complexSimilarity a b (complexToEuclidean2.symm (baseInterface (T.realised w) s₁))) := by
  rfl

/-- Every canonical self-similar conformal patch tree belongs to `IsConformalPatchClass`. -/
theorem IsCanonicalSelfSimilarConformalClass.isConformalPatchClass {N n : ℕ}
    {T : AnalyticPatchTree N n 2} (hT : IsCanonicalSelfSimilarConformalClass T) :
    IsConformalPatchClass T := by
  rcases hT with ⟨k, F₀, A, hk, hreal, _⟩; intro w
  refine ⟨canonicalRho (A w) k, canonicalTheta (A w) k,
    canonicalConformalMap (A w) k F₀, ?_, ?_, hreal w⟩
  · obtain ⟨_, hρ_an, hθ_an, hρ_pos, hCR₁, hCR₂⟩ := satisfiesLogPolarCR_canonical (A w) k
    exact ⟨T.isOpen_domNbhd w, hρ_an.mono (Set.subset_univ _), hθ_an.mono (Set.subset_univ _),
      fun p _ ↦ hρ_pos p (Set.mem_univ _), fun p _ ↦ hCR₁ p (Set.mem_univ _),
      fun p _ ↦ hCR₂ p (Set.mem_univ _)⟩
  · intro p _; rw [conformalLogField_canonical]
    exact (thm_canonical_selfsimilar (A w) k F₀ T.L hk).1 ⟨p.1, p.2⟩

/-- If a canonical self-similar conformal tree has `0 < T.W` and `exp (i k L) ≠ 1`, then it
belongs to `IsInterfaceModifying`. -/
theorem IsCanonicalSelfSimilarConformalClass.isInterfaceModifying_of_ne_one {N n : ℕ}
    {T : AnalyticPatchTree N n 2} (hW : 0 < T.W) {k F₀ : ℂ} {A : Dynamics.Word (Fin N) → ℂ}
    (hk : k ≠ 0) (ha : Complex.exp (Complex.I * k * T.L) ≠ 1)
    (hreal : ∀ w : Dynamics.Word (Fin N), ∀ s ∈ T.domNbhd w,
      T.realised w s = conformalPatchRealisation (canonicalConformalMap (A w) k F₀) s)
    (hsim : ∀ w : Dynamics.Word (Fin N), ∀ s₁ ∈ Set.Icc 0 T.W,
      let a := Complex.exp (Complex.I * k * T.L); let b := (1 - a) * F₀
      complexToEuclidean2.symm (interfaceEvolutionOp T.proj T.L (T.state w) s₁) =
        complexSimilarity a b (complexToEuclidean2.symm (baseInterface (T.realised w) s₁))) :
    IsInterfaceModifying T := by
  rw [isInterfaceModifying_iff_not_isInterfacePreserving]; intro hpres; obtain ⟨v, hv⟩ := hpres []
  let w₀ := complexToEuclidean2.symm v; let a := Complex.exp (Complex.I * k * T.L)
  let c := (a - 1) * (Complex.exp (A []) / k)
  have hc_ne : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr ha) (div_ne_zero (Complex.exp_ne_zero _) hk)
  have hconst : ∀ s₁ ∈ Set.Icc 0 T.W, Complex.exp (k * (s₁ : ℂ)) = w₀ / c := fun s₁ hs₁ ↦ by
    have hev := congrArg complexToEuclidean2.symm (hv s₁ hs₁)
    have hbase : complexToEuclidean2.symm (baseInterface (T.realised []) s₁) =
        canonicalConformalMap (A []) k F₀ ⟨s₁, 0⟩ := by
      rw [baseInterface_apply,
        hreal [] _ (T.patchDomain_subset [] ⟨hs₁, Set.left_mem_Icc.mpr T.hL⟩),
        conformalPatchRealisation_apply, complexToEuclidean2.symm_apply_apply]
    rw [hsim [] s₁ hs₁, map_add, hbase] at hev; simp only [complexSimilarity_apply] at hev
    have hdiff : c * Complex.exp (k * (s₁ : ℂ)) = w₀ := by
      have hrearr : a * canonicalConformalMap (A []) k F₀ ⟨s₁, 0⟩ + (1 - a) * F₀ -
          canonicalConformalMap (A []) k F₀ ⟨s₁, 0⟩ = c * Complex.exp (k * (s₁ : ℂ)) := by
        have hmk : (⟨s₁, 0⟩ : ℂ) = (s₁ : ℂ) := Complex.ext rfl rfl
        dsimp only [c]; rw [canonicalConformalMap_apply, hmk]; ring
      rw [← hrearr, hev]; ring
    exact eq_div_of_mul_eq hc_ne (by simpa [mul_comm] using hdiff)
  have hd_zero := (hasDerivAt_const (T.W / 2) (w₀ / c)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds (by linarith) (by linarith)) hconst)
  have hd_exp : HasDerivAt (fun s₁ : ℝ ↦ Complex.exp (k * (s₁ : ℂ)))
      (Complex.exp (k * ((T.W / 2 : ℝ) : ℂ)) * k) (T.W / 2) :=
    (Complex.hasDerivAt_exp (k * ((T.W / 2 : ℝ) : ℂ))).comp (T.W / 2)
      (by simpa using (hasDerivAt_id (T.W / 2)).ofReal_comp.const_mul k)
  exact (mul_ne_zero (Complex.exp_ne_zero _) hk) (hd_exp.unique hd_zero)

/-- In the contractive regime `0 < T.L` and `0 < k.im` (with `0 < T.W`), any tree in
`IsCanonicalSelfSimilarConformalClass` is strictly interface-modifying. -/
theorem IsCanonicalSelfSimilarConformalClass.isInterfaceModifying_of_contractive {N n : ℕ}
    {T : AnalyticPatchTree N n 2} (hW : 0 < T.W) (hL : 0 < T.L)
    {k F₀ : ℂ} {A : Dynamics.Word (Fin N) → ℂ} (hk : k ≠ 0) (hkim : 0 < k.im)
    (hreal : ∀ w : Dynamics.Word (Fin N), ∀ s ∈ T.domNbhd w,
      T.realised w s = conformalPatchRealisation (canonicalConformalMap (A w) k F₀) s)
    (hsim : ∀ w : Dynamics.Word (Fin N), ∀ s₁ ∈ Set.Icc 0 T.W,
      let a := Complex.exp (Complex.I * k * T.L); let b := (1 - a) * F₀
      complexToEuclidean2.symm (interfaceEvolutionOp T.proj T.L (T.state w) s₁) =
        complexSimilarity a b (complexToEuclidean2.symm (baseInterface (T.realised w) s₁))) :
    IsInterfaceModifying T := by
  have ha_lt := ((thm_canonical_selfsimilar_contractive k T.L).2 hL).mpr hkim
  have ha_ne : Complex.exp (Complex.I * k * T.L) ≠ 1 := fun h1 ↦ by
    rw [h1, norm_one] at ha_lt; exact lt_irrefl 1 ha_lt
  exact IsCanonicalSelfSimilarConformalClass.isInterfaceModifying_of_ne_one hW hk ha_ne hreal hsim

/-- Every `uniformAnalyticPatchTree` is interface-preserving and not interface-modifying. -/
theorem uniformAnalyticPatchTree_isInterfacePreserving {N : ℕ} (W L : ℝ) (hW : 0 ≤ W)
    (hL : 0 ≤ L) (p₀ u : EuclideanSpace ℝ (Fin 2)) {ρ θ : ℝ → ℝ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_sub : Set.Icc 0 L ⊆ U)
    (hρ_an : AnalyticOnNhd ℝ ρ U) (hθ_an : AnalyticOnNhd ℝ θ U)
    (b : Fin N → EuclideanSpace ℝ (Fin 2)) :
    let T := uniformAnalyticPatchTree W L hW hL p₀ u hU_open hU_conv hU_sub hρ_an hθ_an b
    IsInterfacePreserving T ∧ ¬ IsInterfaceModifying T := by
  intro T
  have hpres : IsInterfacePreserving T := fun w ↦ ⟨uniformTranslationVec ρ θ L, fun s₁ _ ↦ by
    simp [T, uniformPatchState_apply, uniformTranslationVec_apply]⟩
  exact ⟨hpres, (isInterfaceModifying_iff_not_isInterfacePreserving T).not_left.mpr hpres⟩

/-- A non-orthogonal uniform patch tree fails `IsConformalPatchClass`. -/
theorem uniformAnalyticPatchTree_not_isConformalPatchClass {N : ℕ} (W L : ℝ) (hW : 0 ≤ W)
    (hL : 0 ≤ L) (p₀ : EuclideanSpace ℝ (Fin 2)) (b : Fin N → EuclideanSpace ℝ (Fin 2)) :
    let T := uniformAnalyticPatchTree W L hW hL p₀ !₂[1, 0] isOpen_univ convex_univ
      (Set.subset_univ _) (analyticOnNhd_const (v := (1 : ℝ)))
      (analyticOnNhd_const (v := (0 : ℝ))) b
    IsInterfacePreserving T ∧ ¬ IsInterfaceModifying T ∧ ¬ IsConformalPatchClass T := by
  intro T
  obtain ⟨hpres, hnotmod⟩ := uniformAnalyticPatchTree_isInterfacePreserving W L hW hL p₀ !₂[1, 0]
    isOpen_univ convex_univ (Set.subset_univ _) (analyticOnNhd_const (v := (1 : ℝ)))
    (analyticOnNhd_const (v := (0 : ℝ))) b
  refine ⟨hpres, hnotmod, fun hconf ↦ ?_⟩
  obtain ⟨ρ, θ, _, hmet⟩ := hconf.conformal_and_metric []
  have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ T.domNbhd [] := by simp [T]
  have horth := (hmet (0, 0) h0_mem).2.2.1
  have hdiff := (T.analytic_realised [] (0, 0) h0_mem).differentiableAt
  have hs := T.sol_state_nbhd [] (0, 0) h0_mem
  rw [fderiv_comp_fst hdiff (by simpa [T] using hs.1),
    fderiv_comp_snd hdiff (by simpa [T, uniformDirectionVec_apply] using hs.2)] at horth
  have hnorm1 : ‖!₂[(1 : ℝ), 0]‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp
  rw [real_inner_self_eq_norm_sq, hnorm1] at horth; norm_num at horth

/-- A constant orthogonal uniform patch tree ($F(z) = z$) is interface-preserving and conformal,
yet not in `IsCanonicalSelfSimilarConformalClass` when `0 < W`. -/
theorem uniformAnalyticPatchTree_conformal_not_canonical {N : ℕ} {W L : ℝ} (hW : 0 < W)
    (hL : 0 ≤ L) (b : Fin N → EuclideanSpace ℝ (Fin 2)) :
    let T := uniformAnalyticPatchTree W L hW.le hL 0 !₂[1, 0] isOpen_univ convex_univ
      (Set.subset_univ _) (analyticOnNhd_const (v := (1 : ℝ)))
      (analyticOnNhd_const (v := Real.pi / 2)) b
    IsInterfacePreserving T ∧ IsConformalPatchClass T ∧
      ¬ IsCanonicalSelfSimilarConformalClass T := by
  intro T
  obtain ⟨hpres, _⟩ := uniformAnalyticPatchTree_isInterfacePreserving W L hW.le hL 0 !₂[1, 0]
    isOpen_univ convex_univ (Set.subset_univ _) (analyticOnNhd_const (v := (1 : ℝ)))
    (analyticOnNhd_const (v := Real.pi / 2)) b
  have hconf : IsConformalPatchClass T := fun w ↦ by
    let Δ := (w.length : ℝ) • uniformTranslationVec (fun _ ↦ 1) (fun _ ↦ Real.pi / 2) L +
      (w.map b).sum
    let F : ℂ → ℂ := fun z ↦ z + complexToEuclidean2.symm Δ
    refine ⟨fun _ ↦ 1, fun _ ↦ 0, F, ⟨T.isOpen_domNbhd w, analyticOnNhd_const, analyticOnNhd_const,
      fun _ _ ↦ zero_lt_one, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩, fun p _ ↦ by
      simpa [F, conformalLogField_apply] using
        (hasDerivAt_id ⟨p.1, p.2⟩).add_const (complexToEuclidean2.symm Δ), fun s _ ↦ ?_⟩
    have hs_int : ∫ t in (0 : ℝ)..s.2,
        uniformDirectionVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ Real.pi / 2) t = s.2 • !₂[0, 1] := by
      simp only [uniformDirectionVec_apply, intervalIntegral.integral_const, sub_zero, one_smul,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hreal_s : T.realised w s = s.1 • !₂[1, 0] + s.2 • !₂[0, 1] + Δ := by
      simp only [T, SurfacePatchTree.realised_apply, uniformAnalyticPatchTree_proj,
        uniformAnalyticPatchTree_state, id_eq, uniformPatchState_apply, straightBaseInterface_apply,
        zero_add, Δ]; rw [hs_int]; abel
    have hF_s : conformalPatchRealisation F s = s.1 • !₂[1, 0] + s.2 • !₂[0, 1] + Δ := by
      rw [conformalPatchRealisation_apply]
      simp only [F, map_add, complexToEuclidean2.apply_symm_apply]
      congr 1; ext i; fin_cases i <;> simp
    rw [hreal_s, hF_s]
  refine ⟨hpres, hconf, fun hcan ↦ ?_⟩
  rcases hcan with ⟨k, F₀, A, hk, hreal, _⟩
  have hreal_nil : ∀ s₁ : ℝ, (s₁ : ℂ) = canonicalConformalMap (A []) k F₀ ⟨s₁, 0⟩ := fun s₁ ↦ by
    have h0 := congrArg complexToEuclidean2.symm (hreal [] (s₁, 0) (by simp [T]))
    have hT0 : T.realised [] (s₁, 0) = s₁ • !₂[1, 0] := by simp [T, uniformPatchState_apply]
    rw [hT0, conformalPatchRealisation_apply, complexToEuclidean2.symm_apply_apply] at h0
    rwa [show complexToEuclidean2.symm (s₁ • !₂[(1 : ℝ), 0]) = (s₁ : ℂ) from
      Complex.ext (by simp) (by simp)] at h0
  have hderiv1 : ∀ s₁ : ℝ, Complex.exp (A []) * Complex.exp (k * (s₁ : ℂ)) = 1 := fun s₁ ↦ by
    have hd_lhs : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 s₁ := (hasDerivAt_id s₁).ofReal_comp
    have hlin : HasDerivAt (fun t : ℝ ↦ k * (t : ℂ)) k s₁ := by
      simpa using (hasDerivAt_id s₁).ofReal_comp.const_mul k
    have hmul := (((Complex.hasDerivAt_exp (k * (s₁ : ℂ))).comp s₁ hlin).const_mul
      (Complex.exp (A []) / k)).add_const F₀
    have hEq : ∀ t : ℝ, (Complex.exp (A []) / k) * Complex.exp (k * (t : ℂ)) + F₀ =
        canonicalConformalMap (A []) k F₀ ⟨t, 0⟩ := fun t ↦ by
      have hmk : (⟨t, 0⟩ : ℂ) = (t : ℂ) := Complex.ext rfl rfl
      simp [canonicalConformalMap_apply, hmk]
    have hd_rhs := (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall hEq)).congr_deriv (by
      have hdiv : Complex.exp (A []) / k * (Complex.exp (k * (s₁ : ℂ)) * k) =
          (Complex.exp (A []) / k * k) * Complex.exp (k * (s₁ : ℂ)) := by ring
      rw [hdiv, div_mul_cancel₀ _ hk])
    rw [funext hreal_nil] at hd_lhs; exact hd_rhs.unique hd_lhs
  have hlin0 : HasDerivAt (fun t : ℝ ↦ k * (t : ℂ)) k 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul k
  have hexp0 : HasDerivAt (fun t : ℝ ↦ Complex.exp (k * (t : ℂ)))
      (Complex.exp (k * ((0 : ℝ) : ℂ)) * k) 0 :=
    HasDerivAt.comp (0 : ℝ) (Complex.hasDerivAt_exp _) hlin0
  have hd2' := (hexp0.const_mul (Complex.exp (A []))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s₁ ↦ (hderiv1 s₁).symm)
  exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (Complex.exp_ne_zero _) hk)
    (hd2'.unique (hasDerivAt_const 0 1))

/-- When `0 < W`, `0 < L`, `A ∈ (0, 1)`, `0 < ρ_min < ρ_max`, `heterogeneousAnalyticPatchTree`
is strictly interface-modifying and fails `IsConformalPatchClass`. -/
theorem heterogeneousAnalyticPatchTree_isInterfaceModifying {N : ℕ} {W L : ℝ} (hW : 0 < W)
    (hL : 0 < L) (p₀ u : EuclideanSpace ℝ (Fin 2)) {ρ_min ρ_max A : ℝ}
    (hA : A ∈ Set.Ioo 0 1) (hρ_min : 0 < ρ_min) (hρ_lt : ρ_min < ρ_max) (θ₀ ω : ℝ)
    (b : Fin N → EuclideanSpace ℝ (Fin 2)) :
    let T := heterogeneousAnalyticPatchTree W L hW.le hL.le p₀ u ρ_min ρ_max hA.1 θ₀ ω b
    IsInterfaceModifying T ∧ ¬ IsInterfacePreserving T ∧ ¬ IsConformalPatchClass T := by
  intro T
  have hdisp0 : heterogeneousDisplacementVector A 0 θ₀ ω = 0 := by
    simp [heterogeneousDisplacementVector_apply]
  have hmod : IsInterfaceModifying T := ⟨[], fun v ↦ by
    by_contra! hall
    have h0 := hall 0 (by simp [T, hW.le])
    have hmid := hall (W / 2) (by
      simp only [T, heterogeneousAnalyticPatchTree_W, Set.mem_Icc]
      exact ⟨by linarith, by linarith⟩)
    simp only [T, heterogeneousAnalyticPatchTree_proj, heterogeneousAnalyticPatchTree_L,
      heterogeneousAnalyticPatchTree_state, interfaceEvolutionOp_apply, baseInterface_apply,
      SurfacePatchTree.realised_apply, id_eq, heterogeneousPatchState_apply, hdisp0, smul_zero,
      add_zero, sinusoidalRho₀_zero, sinusoidalRho₀_half_W hW.ne'] at h0 hmid
    have hev0 : ρ_min • heterogeneousDisplacementVector A L θ₀ ω = v := add_left_cancel h0
    have hevmid : ρ_max • heterogeneousDisplacementVector A L θ₀ ω = v := add_left_cancel hmid
    have hdiff : (ρ_max - ρ_min) • heterogeneousDisplacementVector A L θ₀ ω = 0 := by
      rw [sub_smul, hevmid, hev0, sub_self]
    rcases smul_eq_zero.mp hdiff with hc | hv0
    · linarith
    · exact heterogeneousDisplacementVector_ne_zero hA hL θ₀ ω hv0⟩
  refine ⟨hmod, (isInterfaceModifying_iff_not_isInterfacePreserving T).mp hmod, fun hconf ↦ ?_⟩
  obtain ⟨ρ, _, _, hmet⟩ := hconf.conformal_and_metric []
  have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ T.domNbhd [] := by simp [T]
  have hmid_mem : (W / 2, (0 : ℝ)) ∈ T.domNbhd [] := by simp [T]
  have hs0 := T.sol_state_nbhd [] (0, 0) h0_mem
  have hsmid := T.sol_state_nbhd [] (W / 2, 0) hmid_mem
  have hderiv_0 : sinusoidalRho₀Deriv W ρ_min ρ_max 0 = 0 := by simp [sinusoidalRho₀Deriv_apply]
  have hderiv_mid : sinusoidalRho₀Deriv W ρ_min ρ_max (W / 2) = 0 := by
    have harg : Real.pi * (W / 2) / W = Real.pi / 2 := by field_simp [hW.ne']
    simp [sinusoidalRho₀Deriv_apply, harg, Real.cos_pi_div_two]
  have hf0_10 := fderiv_comp_fst (T.analytic_realised [] (0, 0) h0_mem).differentiableAt
    (by simpa [T, hderiv_0, heterogeneousDisplacementVector_apply] using hs0.1)
  have hf0_01 := fderiv_comp_snd (T.analytic_realised [] (0, 0) h0_mem).differentiableAt
    (by simpa [T, sinusoidalRho₀_zero] using hs0.2)
  have hfmid_10 := fderiv_comp_fst (T.analytic_realised [] (W / 2, 0) hmid_mem).differentiableAt
    (by simpa [T, hderiv_mid, heterogeneousDisplacementVector_apply] using hsmid.1)
  have hm_2 := hsmid.2
  simp only [T, heterogeneousAnalyticPatchTree_sys, heterogeneousGeneratorSystem_V₂,
    heterogeneousRho_apply, sinusoidalRho₀_half_W hW.ne', Real.rpow_zero, mul_one,
    heterogeneousTheta_apply, mul_zero, add_zero] at hm_2
  have hfmid_01 := fderiv_comp_snd (T.analytic_realised [] (W / 2, 0) hmid_mem).differentiableAt
    (by simpa [T] using hm_2)
  have heq0 : ‖u‖ = ρ_min := by
    have hsp := (hmet (0, 0) h0_mem).2.2.2
    rw [hf0_10, hf0_01, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_min, norm_cos_sin_vec2,
      mul_one] at hsp
    exact hsp.1.trans hsp.2.symm
  have heqmid : ‖u‖ = ρ_max := by
    have hsp := (hmet (W / 2, 0) hmid_mem).2.2.2
    rw [hfmid_10, hfmid_01, norm_smul, Real.norm_eq_abs, abs_of_pos (hρ_min.trans hρ_lt),
      norm_cos_sin_vec2, mul_one] at hsp
    exact hsp.1.trans hsp.2.symm
  linarith [heq0, heqmid, hρ_lt]

/-- Complete classification properties of `canonicalConformalAnalyticPatchTree`. -/
theorem canonicalConformalAnalyticPatchTree_classification {N : ℕ} {W L : ℝ} (hW : 0 ≤ W)
    (hL : 0 ≤ L) (A k F₀ : ℂ) (hk : k ≠ 0) (δ : Fin N → ℂ) :
    let T := canonicalConformalAnalyticPatchTree W L hW hL A k F₀ hk δ
    let a := Complex.exp (Complex.I * k * L); let b := (1 - a) * F₀
    IsCanonicalSelfSimilarConformalClass T ∧ IsConformalPatchClass T ∧
      (∀ w : Dynamics.Word (Fin N), ∀ s₁ : ℝ,
        complexToEuclidean2.symm (interfaceEvolutionOp T.proj T.L (T.state w) s₁) =
          complexSimilarity a b (complexToEuclidean2.symm (baseInterface (T.realised w) s₁))) ∧
      (δ = 0 → ∀ (j : Fin N) (n : ℕ) (s₁ : ℝ),
        complexToEuclidean2.symm (baseInterface (T.realised (List.replicate n j)) s₁) =
          complexSimilarity (a ^ n) ((1 - a ^ n) * F₀)
            (complexToEuclidean2.symm (baseInterface (T.realised []) s₁))) ∧
      (0 < W → 0 < L → 0 < k.im → IsInterfaceModifying T ∧ ¬ IsInterfacePreserving T) := by
  intro T a b
  have hreal : ∀ w : Dynamics.Word (Fin N), ∀ s ∈ T.domNbhd w,
      T.realised w s = conformalPatchRealisation
        (canonicalConformalMap (A + canonicalBranchShift δ w + Complex.I * k * ((w.length : ℂ) * L))
          k F₀) s := fun _ _ _ ↦ rfl
  have hsim : ∀ w : Dynamics.Word (Fin N), ∀ s₁ : ℝ,
      complexToEuclidean2.symm (interfaceEvolutionOp T.proj T.L (T.state w) s₁) =
        complexSimilarity a b (complexToEuclidean2.symm (baseInterface (T.realised w) s₁)) := by
    intro w s₁
    let Aw := A + canonicalBranchShift δ w + Complex.I * k * ((w.length : ℂ) * L)
    have hshift := (thm_canonical_selfsimilar Aw k F₀ L hk).2.2 ⟨s₁, 0⟩
    rw [show (⟨s₁, 0⟩ : ℂ) + Complex.I * (L : ℂ) = ⟨s₁, L⟩ from
      Complex.ext (by simp) (by simp)] at hshift
    simpa only [T, canonicalConformalAnalyticPatchTree_proj, canonicalConformalAnalyticPatchTree_L,
      canonicalConformalAnalyticPatchTree_state, interfaceEvolutionOp_apply,
      baseInterface_apply, SurfacePatchTree.realised_apply, id_eq, canonicalPatchState_apply,
      conformalPatchRealisation_apply, complexToEuclidean2.symm_apply_apply,
      complexSimilarity_apply, a, b, Aw] using hshift
  have hcan : IsCanonicalSelfSimilarConformalClass T :=
    ⟨k, F₀, fun w ↦ A + canonicalBranchShift δ w + Complex.I * k * ((w.length : ℂ) * L), hk,
      hreal, fun w s₁ _ ↦ hsim w s₁⟩
  have hiter : δ = 0 → ∀ (j : Fin N) (n : ℕ) (s₁ : ℝ),
      complexToEuclidean2.symm (baseInterface (T.realised (List.replicate n j)) s₁) =
        complexSimilarity (a ^ n) ((1 - a ^ n) * F₀)
          (complexToEuclidean2.symm (baseInterface (T.realised []) s₁)) := by
    intro hδ j n s₁
    have hsh : canonicalBranchShift δ (List.replicate n j) = 0 := by simp [hδ]
    have hmk0 : (⟨s₁, 0⟩ : ℂ) = (s₁ : ℂ) := Complex.ext rfl rfl
    have hleft : complexToEuclidean2.symm (baseInterface (T.realised (List.replicate n j)) s₁) =
        canonicalConformalMap A k F₀ ((s₁ : ℂ) + (n : ℂ) * (Complex.I * (L : ℂ))) := by
      simp only [T, canonicalConformalAnalyticPatchTree_proj,
        canonicalConformalAnalyticPatchTree_state, baseInterface_apply,
        SurfacePatchTree.realised_apply, id_eq, canonicalPatchState_apply,
        conformalPatchRealisation_apply, complexToEuclidean2.symm_apply_apply, hsh, add_zero,
        List.length_replicate, canonicalConformalMap_apply]
      have hexp :
          Complex.exp (A + Complex.I * k * ((n : ℂ) * L)) * Complex.exp (k * ⟨s₁, 0⟩) =
            Complex.exp A * Complex.exp (k * ((s₁ : ℂ) + (n : ℂ) * (Complex.I * (L : ℂ)))) := by
        rw [← Complex.exp_add, ← Complex.exp_add, hmk0]; congr 1; ring
      calc _ = (Complex.exp (A + Complex.I * k * ((n : ℂ) * L)) * Complex.exp (k * ⟨s₁, 0⟩)) / k +
              F₀ := by ring
        _ = (Complex.exp A * Complex.exp (k * ((s₁ : ℂ) + (n : ℂ) * (Complex.I * (L : ℂ))))) / k +
              F₀ := by rw [hexp]
        _ = _ := by ring
    have hright : complexToEuclidean2.symm (baseInterface (T.realised []) s₁) =
        canonicalConformalMap A k F₀ ((s₁ : ℂ) + (0 : ℂ) * (Complex.I * (L : ℂ))) := by
      simp only [T, canonicalConformalAnalyticPatchTree_proj,
        canonicalConformalAnalyticPatchTree_state, baseInterface_apply,
        SurfacePatchTree.realised_apply, id_eq, canonicalPatchState_apply,
        canonicalBranchShift_apply, conformalPatchRealisation_apply,
        complexToEuclidean2.symm_apply_apply, List.map_nil, List.sum_nil, List.length_nil,
        Nat.cast_zero, zero_mul, add_zero, mul_zero, hmk0]
    rw [hleft, hright]; dsimp only [a, b]
    simpa only [Nat.cast_zero] using (canonical_interface_evolution_similarity A k F₀ L n s₁).2
  refine ⟨hcan, hcan.isConformalPatchClass, hsim, hiter, fun hWpos hLpos hkim ↦ ?_⟩
  have hmod := IsCanonicalSelfSimilarConformalClass.isInterfaceModifying_of_contractive
    hWpos hLpos hk hkim hreal (fun w s₁ _ ↦ hsim w s₁)
  exact ⟨hmod, (isInterfaceModifying_iff_not_isInterfacePreserving T).mp hmod⟩

/-- Strict hierarchy of patch tree classes with concrete non-degenerate `AnalyticPatchTree 2 2 2`
witnesses separating every pair of classes. -/
theorem classification_strict_hierarchy_witnesses :
    (∃ T : AnalyticPatchTree 2 2 2,
      IsInterfacePreserving T ∧ ¬ IsInterfaceModifying T ∧ ¬ IsConformalPatchClass T) ∧
    (∃ T : AnalyticPatchTree 2 2 2,
      IsInterfacePreserving T ∧ IsConformalPatchClass T ∧
        ¬ IsCanonicalSelfSimilarConformalClass T) ∧
    (∃ T : AnalyticPatchTree 2 2 2,
      IsInterfaceModifying T ∧ ¬ IsInterfacePreserving T ∧ ¬ IsConformalPatchClass T) ∧
    (∃ T : AnalyticPatchTree 2 2 2,
      IsInterfaceModifying T ∧ ¬ IsInterfacePreserving T ∧ IsConformalPatchClass T ∧
        IsCanonicalSelfSimilarConformalClass T) := by
  let bshift : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j ↦ (j : ℝ) • !₂[0, 1]
  refine ⟨⟨_, uniformAnalyticPatchTree_not_isConformalPatchClass 1 1 zero_le_one zero_le_one 0
      bshift⟩,
    ⟨_, uniformAnalyticPatchTree_conformal_not_canonical zero_lt_one zero_le_one bshift⟩, ?_, ?_⟩
  · refine ⟨heterogeneousAnalyticPatchTree 1 1 zero_le_one zero_le_one 0 !₂[1, 0] (1 / 2) 1
      (by norm_num : (0 : ℝ) < 1 / 2) 0 0 bshift, ?_⟩
    exact heterogeneousAnalyticPatchTree_isInterfaceModifying zero_lt_one zero_lt_one 0 !₂[1, 0]
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) 0 0 bshift
  · refine ⟨canonicalConformalAnalyticPatchTree 1 1 zero_le_one zero_le_one 0 Complex.I 0
      Complex.I_ne_zero (fun j ↦ (j : ℂ)), ?_⟩
    obtain ⟨hcan, hconf, _, _, hmod⟩ := canonicalConformalAnalyticPatchTree_classification
      zero_le_one zero_le_one 0 Complex.I 0 Complex.I_ne_zero (fun j : Fin 2 ↦ (j : ℂ))
    obtain ⟨hm, hnp⟩ := hmod zero_lt_one zero_lt_one (by simp)
    exact ⟨hm, hnp, hconf, hcan⟩

end Classification

end

end

end Papers.arxiv_2606_06400
