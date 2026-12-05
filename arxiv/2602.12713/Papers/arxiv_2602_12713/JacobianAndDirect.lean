module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gérard Letac, Mauro Piccioni, Jacek
   Wesołowski, "GIG random matrices and a Yang-Baxter extension of the Matsumoto-Yor property",
   arXiv:2602.12713, https://arxiv.org/abs/2602.12713. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MatrixVariateGIG
public import Papers.arxiv_2602_12713.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Jacobians, Direct MGIG Property, Equivalence, and Functional Equations

This module formalizes Section 1 and Section 2.1 of Letac, Piccioni, and
Wesołowski (`arXiv:2602.12713`), proved under standard Lean axioms:

1. **Smoothness and Jacobians**: `C^2` regularity (`ContDiffOn ℝ 2`), Fréchet derivatives, and
   absolute Jacobian determinants `|det D(symPhi)(x, y)| = 1` (Lemma 5.1 of Letac–Wesołowski
   2024) and `|det D(symPsi)(x, y)| = (det v / det y) ^ (r + 1)` on `posDefCone r ×ˢ posDefCone r`
   for `0 ≤ α, 0 ≤ β`.
2. **Direct MGIG preservation (`direc_mgig`, Theorem 1.1)**: if `X` and `Y` are independent with
   laws `mgigMeasure lam (α • a) b` and `mgigMeasure lam (β • b) a` (`α, β > 0`,
   `a, b ∈ posDefCone r`), then `(U, V) = symPhi α β X Y` has independent components with laws
   `mgigMeasure lam (α • b) a` and `mgigMeasure lam (β • a) b`.
3. **Equivalence of characterizations (`chara_iff_charac`)**: equivalence between the MGIG
   characterizations under `symPhi` (Theorem 1.2) and `symPsi` (Theorem 2.1) via symmetric matrix
   inversion `TauCeti.symmetricInv`.
4. **Log-density functional equations**: derivation of `\eqref{gs}` on `posDefCone r`, the radial
   section equations `\eqref{HYPST}` and `\eqref{HYPSTR}` on `(0, ∞)`, and the univariate density
   equation `\eqref{eff}`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Pointwise Topology

namespace Papers.arxiv_2602_12713

/-! ### Conjugation Map, Smoothness, Fréchet Derivatives, and Jacobians -/

section SmoothnessAndJacobians

/-- Conjugation involution `(x, y) ↦ (x, TauCeti.symmetricInv y)` on `SymMat r × SymMat r`. -/
@[expose] def symTheta {r : ℕ} (p : SymMat r × SymMat r) : SymMat r × SymMat r :=
  (p.1, TauCeti.symmetricInv p.2)

/-- Definitional unfolding of `symTheta`. -/
theorem symTheta_def {r : ℕ} (p : SymMat r × SymMat r) :
    symTheta p = (p.1, TauCeti.symmetricInv p.2) := rfl

/-- Evaluation of `symTheta` on pairs. -/
@[simp] theorem symTheta_apply {r : ℕ} (x y : SymMat r) :
    symTheta (x, y) = (x, TauCeti.symmetricInv y) := rfl

/-- `symTheta` preserves `posDefCone r ×ˢ posDefCone r`. -/
theorem symTheta_mem_posDefCone_prod {r : ℕ} {p : SymMat r × SymMat r}
    (hp : p ∈ posDefCone r ×ˢ posDefCone r) :
    symTheta p ∈ posDefCone r ×ˢ posDefCone r := by
  refine ⟨hp.1, ?_⟩
  rw [mem_posDefCone_iff, symTheta_def, TauCeti.coe_symmetricInv]; exact hp.2.inv

/-- `symTheta` is an involution on `posDefCone r ×ˢ posDefCone r`. -/
theorem symTheta_involutive {r : ℕ} {p : SymMat r × SymMat r}
    (hp : p ∈ posDefCone r ×ˢ posDefCone r) :
    symTheta (symTheta p) = p :=
  Prod.ext rfl (TauCeti.symmetricInv_symmetricInv hp.2.det_pos.ne')

/-- `symTheta` is a bijection from `posDefCone r ×ˢ posDefCone r` onto itself. -/
theorem bijOn_symTheta (r : ℕ) :
    Set.BijOn symTheta (posDefCone r ×ˢ posDefCone r) (posDefCone r ×ˢ posDefCone r) :=
  Set.InvOn.bijOn
    ⟨fun _ hp ↦ symTheta_involutive hp, fun _ hp ↦ symTheta_involutive hp⟩
    (fun _ hp ↦ symTheta_mem_posDefCone_prod hp) (fun _ hp ↦ symTheta_mem_posDefCone_prod hp)

/-- Conjugation identity `symPsi α β x y = symTheta (symPhi α β x (symmetricInv y))` on the cone. -/
theorem symPsi_eq_conj_symPhi {r : ℕ} {α β : ℝ} {x y : SymMat r}
    (hx : x ∈ posDefCone r) (hy : y ∈ posDefCone r) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    symPsi α β x y = symTheta (symPhi α β (symTheta (x, y)).1 (symTheta (x, y)).2) := by
  have hyinv : TauCeti.symmetricInv y ∈ posDefCone r := by
    rw [mem_posDefCone_iff, TauCeti.coe_symmetricInv]; exact hy.inv
  have hconj := psiMap_eq_conj_phiMap (α := α) hx hy hβ
  rw [symTheta_apply]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [coe_symPsi_fst hx hy hα hβ, symTheta_apply, coe_symPhi_fst hx hyinv hα hβ,
      TauCeti.coe_symmetricInv]; exact congrArg (·.1) hconj
  · rw [coe_symPsi_snd hx hy hα hβ, symTheta_apply, TauCeti.coe_symmetricInv,
      coe_symPhi_snd hx hyinv hα hβ, TauCeti.coe_symmetricInv]; exact congrArg (·.2) hconj

/-- Dual conjugation identity `symPhi α β x y = symTheta (symPsi α β x (symmetricInv y))`
on the cone. -/
theorem symPhi_eq_conj_symPsi {r : ℕ} {α β : ℝ} {x y : SymMat r}
    (hx : x ∈ posDefCone r) (hy : y ∈ posDefCone r) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    symPhi α β x y = symTheta (symPsi α β (symTheta (x, y)).1 (symTheta (x, y)).2) := by
  have hyinv : TauCeti.symmetricInv y ∈ posDefCone r := by
    rw [mem_posDefCone_iff, TauCeti.coe_symmetricInv]; exact hy.inv
  have hconj := phiMap_eq_conj_psiMap hx hy hα hβ
  rw [symTheta_apply]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [coe_symPhi_fst hx hy hα hβ, symTheta_apply, coe_symPsi_fst hx hyinv hα hβ,
      TauCeti.coe_symmetricInv]; exact congrArg (·.1) hconj
  · rw [coe_symPhi_snd hx hy hα hβ, symTheta_apply, TauCeti.coe_symmetricInv,
      coe_symPsi_snd hx hyinv hα hβ, TauCeti.coe_symmetricInv]; exact congrArg (·.2) hconj

private def symIncl (r : ℕ) : SymMat r →L[ℝ] Matrix (Fin r) (Fin r) ℝ :=
  (selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)).subtypeL

private def symProjCLM (r : ℕ) : Matrix (Fin r) (Fin r) ℝ →L[ℝ] SymMat r :=
  selfAdjointPartL ℝ (Matrix (Fin r) (Fin r) ℝ)

private lemma symProjCLM_eq_symProj {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) :
    symProjCLM r M = symProj M := by
  refine Subtype.ext ?_
  have h : (symProjCLM r M : Matrix (Fin r) (Fin r) ℝ) = (⅟2 : ℝ) • (M + star M) :=
    selfAdjointPart_apply_coe ℝ M
  rw [h, symProj_def, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, invOf_eq_inv]

private lemma measurable_matrix_add {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    {A B : Ω → Matrix (Fin r) (Fin r) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun ω ↦ A ω + B ω) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).add
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hB))

private lemma measurable_symPhi_comp {Ω : Type*} [MeasurableSpace Ω] {r : ℕ} (α β : ℝ)
    {X Y : Ω → SymMat r} (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun ω ↦ symPhi α β (X ω) (Y ω)) := by
  have hx := measurable_subtype_coe.comp hX
  have hy := measurable_subtype_coe.comp hY
  have h1 : Measurable (fun ω ↦
      (phiMap α β (X ω : Matrix (Fin r) (Fin r) ℝ) (Y ω : Matrix (Fin r) (Fin r) ℝ)).1) := by
    simp only [phiMap_fst]
    exact (hy.mul (measurable_matrix_add measurable_const ((hx.mul hy).const_smul α)).inv).mul
      (measurable_matrix_add measurable_const ((hx.mul hy).const_smul β))
  have h2 : Measurable (fun ω ↦
      (phiMap α β (X ω : Matrix (Fin r) (Fin r) ℝ) (Y ω : Matrix (Fin r) (Fin r) ℝ)).2) := by
    simp only [phiMap_snd]
    exact (hx.mul (measurable_matrix_add measurable_const ((hy.mul hx).const_smul β)).inv).mul
      (measurable_matrix_add measurable_const ((hy.mul hx).const_smul α))
  have hfun : (fun ω ↦ symPhi α β (X ω) (Y ω)) = fun ω ↦
      (symProjCLM r
        (phiMap α β (X ω : Matrix (Fin r) (Fin r) ℝ) (Y ω : Matrix (Fin r) (Fin r) ℝ)).1,
       symProjCLM r
        (phiMap α β (X ω : Matrix (Fin r) (Fin r) ℝ) (Y ω : Matrix (Fin r) (Fin r) ℝ)).2) := by
    funext ω; simp [symPhi_def, symProjCLM_eq_symProj]
  rw [hfun]
  exact ((symProjCLM r).continuous.measurable.comp h1).prodMk
    ((symProjCLM r).continuous.measurable.comp h2)

private lemma measurable_symPsi_comp {Ω : Type*} [MeasurableSpace Ω] {r : ℕ} (α β : ℝ)
    {X Y : Ω → SymMat r} (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun ω ↦ symPsi α β (X ω) (Y ω)) := by
  have hx := measurable_subtype_coe.comp hX
  have hy := measurable_subtype_coe.comp hY
  have hmid := (measurable_matrix_add (hx.const_smul α) hy).inv.mul
    (measurable_matrix_add (hx.const_smul β) hy)
  have h1 : Measurable (fun ω ↦
      (psiMap α β (X ω : Matrix (Fin r) (Fin r) ℝ) (Y ω : Matrix (Fin r) (Fin r) ℝ)).1) := by
    simp only [psiMap_fst]; exact hmid.mul hy.inv
  have h2 : Measurable (fun ω ↦
      (psiMap α β (X ω : Matrix (Fin r) (Fin r) ℝ) (Y ω : Matrix (Fin r) (Fin r) ℝ)).2) := by
    simp only [psiMap_snd]; exact hmid.mul hx.inv
  have hfun : (fun ω ↦ symPsi α β (X ω) (Y ω)) = fun ω ↦
      (symProjCLM r
        (psiMap α β (X ω : Matrix (Fin r) (Fin r) ℝ) (Y ω : Matrix (Fin r) (Fin r) ℝ)).1,
       symProjCLM r
        (psiMap α β (X ω : Matrix (Fin r) (Fin r) ℝ) (Y ω : Matrix (Fin r) (Fin r) ℝ)).2) := by
    funext ω; simp [symPsi_def, symProjCLM_eq_symProj]
  rw [hfun]
  exact ((symProjCLM r).continuous.measurable.comp h1).prodMk
    ((symProjCLM r).continuous.measurable.comp h2)

private lemma measurable_symPhi {r : ℕ} (α β : ℝ) :
    Measurable (fun p : SymMat r × SymMat r ↦ symPhi α β p.1 p.2) :=
  measurable_symPhi_comp α β measurable_fst measurable_snd

private lemma measurable_symPsi {r : ℕ} (α β : ℝ) :
    Measurable (fun p : SymMat r × SymMat r ↦ symPsi α β p.1 p.2) :=
  measurable_symPsi_comp α β measurable_fst measurable_snd

open scoped Matrix.Norms.Frobenius in
private lemma contDiffAt_ringInverse_of_isUnit {r : ℕ} {n : WithTop ℕ∞}
    {M : Matrix (Fin r) (Fin r) ℝ} (hM : IsUnit M) :
    ContDiffAt ℝ n (Ring.inverse (M₀ := Matrix (Fin r) (Fin r) ℝ)) M := by
  obtain ⟨u, rfl⟩ := hM
  exact contDiffAt_ringInverse ℝ u

open scoped Matrix.Norms.Frobenius in
/-- `TauCeti.symmetricInv` is `C^2` on `posDefCone r`. -/
theorem contDiffOn_symmetricInv (r : ℕ) :
    ContDiffOn ℝ 2 (TauCeti.symmetricInv (p := r)) (posDefCone r) := by
  intro A hA
  obtain ⟨u, hu⟩ := (hA : (A : Matrix (Fin r) (Fin r) ℝ).PosDef).isUnit
  have hfun : (fun X : SymMat r ↦ symProjCLM r (Ring.inverse (symIncl r X))) =
      TauCeti.symmetricInv := by
    funext X
    apply Subtype.ext
    rw [symProjCLM_eq_symProj, symIncl, Submodule.subtypeL_apply,
      ← Matrix.nonsing_inv_eq_ringInverse, ← TauCeti.coe_symmetricInv X]
    exact coe_symProj_of_isSymm (symMat_isSymm (TauCeti.symmetricInv X))
  have hcomp : ContDiffAt ℝ 2
      (fun X : SymMat r ↦ symProjCLM r (Ring.inverse (symIncl r X))) A :=
    (symProjCLM r).contDiff.contDiffAt.comp A
      ((hu ▸ contDiffAt_ringInverse ℝ u).comp A (symIncl r).contDiff.contDiffAt)
  rw [hfun] at hcomp
  exact hcomp.contDiffWithinAt

/-- `symTheta` is `C^2` on `posDefCone r ×ˢ posDefCone r`. -/
theorem contDiffOn_symTheta (r : ℕ) :
    ContDiffOn ℝ 2 (symTheta (r := r)) (posDefCone r ×ˢ posDefCone r) := by
  intro p hp
  have h1 : ContDiffAt ℝ 2 (fun q : SymMat r × SymMat r ↦ q.1) p :=
    (ContinuousLinearMap.fst ℝ (SymMat r) (SymMat r)).contDiff.contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun q : SymMat r × SymMat r ↦ TauCeti.symmetricInv q.2) p :=
    ((contDiffOn_symmetricInv r p.2 hp.2).contDiffAt
      ((TauCeti.isOpen_posDefMatrix r).mem_nhds hp.2)).comp p
      (ContinuousLinearMap.snd ℝ (SymMat r) (SymMat r)).contDiff.contDiffAt
  exact (h1.prodMk h2).contDiffWithinAt

open scoped Matrix.Norms.Frobenius in
/-- `symPsi α β` is `C^2` on `posDefCone r ×ˢ posDefCone r` for `0 ≤ α`. -/
theorem contDiffOn_symPsi {r : ℕ} {α β : ℝ} (hα : 0 ≤ α) :
    ContDiffOn ℝ 2 (fun p : SymMat r × SymMat r ↦ symPsi α β p.1 p.2)
      (posDefCone r ×ˢ posDefCone r) := by
  intro p hp
  let ι1 : SymMat r × SymMat r →L[ℝ] Matrix (Fin r) (Fin r) ℝ :=
    (symIncl r).comp (ContinuousLinearMap.fst ℝ (SymMat r) (SymMat r))
  let ι2 : SymMat r × SymMat r →L[ℝ] Matrix (Fin r) (Fin r) ℝ :=
    (symIncl r).comp (ContinuousLinearMap.snd ℝ (SymMat r) (SymMat r))
  have hsumα : ContDiffAt ℝ 2 (fun q ↦ α • ι1 q + ι2 q) p :=
    (ι1.contDiff.contDiffAt.const_smul α).add ι2.contDiff.contDiffAt
  have hsumβ : ContDiffAt ℝ 2 (fun q ↦ β • ι1 q + ι2 q) p :=
    (ι1.contDiff.contDiffAt.const_smul β).add ι2.contDiff.contDiffAt
  have hinv_sum : ContDiffAt ℝ 2 (Ring.inverse ∘ fun q ↦ α • ι1 q + ι2 q) p :=
    (contDiffAt_ringInverse_of_isUnit (isUnit_smul_add hp.1 hp.2 hα)).comp p hsumα
  have hinv_x : ContDiffAt ℝ 2 (Ring.inverse ∘ ι1) p :=
    (contDiffAt_ringInverse_of_isUnit hp.1.isUnit).comp p ι1.contDiff.contDiffAt
  have hinv_y : ContDiffAt ℝ 2 (Ring.inverse ∘ ι2) p :=
    (contDiffAt_ringInverse_of_isUnit hp.2.isUnit).comp p ι2.contDiff.contDiffAt
  have hmul : ContDiff ℝ 2
      (fun z : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ↦ z.1 * z.2) :=
    (ContinuousLinearMap.mul ℝ (Matrix (Fin r) (Fin r) ℝ)).isBoundedBilinearMap.contDiff
  have h1 : ContDiffAt ℝ 2
      (fun q ↦ symProjCLM r
        ((Ring.inverse (α • ι1 q + ι2 q) * (β • ι1 q + ι2 q)) * Ring.inverse (ι2 q))) p :=
    (symProjCLM r).contDiff.contDiffAt.comp p
      (hmul.contDiffAt.comp p ((hmul.contDiffAt.comp p (hinv_sum.prodMk hsumβ)).prodMk hinv_y))
  have h2 : ContDiffAt ℝ 2
      (fun q ↦ symProjCLM r
        ((Ring.inverse (α • ι1 q + ι2 q) * (β • ι1 q + ι2 q)) * Ring.inverse (ι1 q))) p :=
    (symProjCLM r).contDiff.contDiffAt.comp p
      (hmul.contDiffAt.comp p ((hmul.contDiffAt.comp p (hinv_sum.prodMk hsumβ)).prodMk hinv_x))
  have hfun : (fun q : SymMat r × SymMat r ↦
      (symProjCLM r ((Ring.inverse (α • ι1 q + ι2 q) * (β • ι1 q + ι2 q)) * Ring.inverse (ι2 q)),
       symProjCLM r ((Ring.inverse (α • ι1 q + ι2 q) * (β • ι1 q + ι2 q)) * Ring.inverse (ι1 q)))) =
      (fun q : SymMat r × SymMat r ↦ symPsi α β q.1 q.2) := by
    funext q
    simp only [symPsi_def, psiMap_fst, psiMap_snd, symProjCLM_eq_symProj,
      Matrix.nonsing_inv_eq_ringInverse, ι1, ι2, symIncl, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Submodule.subtypeL_apply]
  have hprod := h1.prodMk h2
  rw [hfun] at hprod
  exact hprod.contDiffWithinAt

/-- `symPhi α β` is `C^2` on `posDefCone r ×ˢ posDefCone r` for `0 ≤ α, 0 ≤ β`. -/
theorem contDiffOn_symPhi {r : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ContDiffOn ℝ 2 (fun p : SymMat r × SymMat r ↦ symPhi α β p.1 p.2)
      (posDefCone r ×ˢ posDefCone r) := by
  have hcomp : ContDiffOn ℝ 2
      (symTheta ∘ (fun q : SymMat r × SymMat r ↦ symPsi α β q.1 q.2) ∘ symTheta)
      (posDefCone r ×ˢ posDefCone r) :=
    (contDiffOn_symTheta r).comp
      ((contDiffOn_symPsi hα).comp (contDiffOn_symTheta r)
        (fun _ hp ↦ symTheta_mem_posDefCone_prod hp))
      (fun _ hp ↦ symPsi_mem_posDefCone (symTheta_mem_posDefCone_prod hp).1
        (symTheta_mem_posDefCone_prod hp).2 hα hβ)
  refine hcomp.congr fun p hp ↦ ?_
  dsimp only [Function.comp_apply]
  have hp_eq : (p.1, p.2) = p := rfl
  have h := symPhi_eq_conj_symPsi hp.1 hp.2 hα hβ
  rwa [hp_eq] at h

/-- Fréchet derivative of `symTheta` at `p ∈ posDefCone r ×ˢ posDefCone r`. -/
theorem hasFDerivAt_symTheta {r : ℕ} {p : SymMat r × SymMat r}
    (hp : p ∈ posDefCone r ×ˢ posDefCone r) :
    HasFDerivAt (symTheta (r := r))
      ((ContinuousLinearMap.id ℝ (SymMat r)).prodMap
        (-(Matrix.symmetricCongruenceLinearMap
          ((p.2 : Matrix (Fin r) (Fin r) ℝ)⁻¹)).toContinuousLinearMap)) p := by
  have h2 := (TauCeti.hasFDerivAt_symmetricInv hp.2.det_pos.ne'.isUnit).comp p hasFDerivAt_snd
  exact (hasFDerivAt_fst (𝕜 := ℝ) (E := SymMat r) (F := SymMat r)).prodMk h2

/-- Absolute Jacobian determinant of `symTheta` on `posDefCone r ×ˢ posDefCone r`:
`|det D(symTheta)(x, y)| = (det y) ^ (-(r + 1))`. -/
theorem abs_det_fderiv_symTheta {r : ℕ} {p : SymMat r × SymMat r}
    (hp : p ∈ posDefCone r ×ˢ posDefCone r) :
    |(fderiv ℝ (symTheta (r := r)) p).det| =
      ((p.2 : Matrix (Fin r) (Fin r) ℝ).det) ^ (-((r : ℝ) + 1)) := by
  rw [(hasFDerivAt_symTheta hp).fderiv, ContinuousLinearMap.det,
    ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap,
    ContinuousLinearMap.coe_id, LinearMap.det_id, one_mul,
    ← ContinuousLinearMap.det,
    ← (TauCeti.hasFDerivAt_symmetricInv hp.2.det_pos.ne'.isUnit).fderiv,
    TauCeti.abs_det_fderiv_symmetricInv hp.2.det_pos.ne'.isUnit, abs_of_pos hp.2.det_pos]

private def invAddMap {r : ℕ} (α β : ℝ) (p : SymMat r × SymMat r) : SymMat r × SymMat r :=
  (α • p.1 + p.2, TauCeti.symmetricInv p.1 + β • TauCeti.symmetricInv p.2)

private def invAddFDeriv {r : ℕ} (α β : ℝ) (x y : SymMat r) :
    SymMat r × SymMat r →L[ℝ] SymMat r × SymMat r :=
  (α • ContinuousLinearMap.fst ℝ (SymMat r) (SymMat r) +
    ContinuousLinearMap.snd ℝ (SymMat r) (SymMat r)).prod
    ((-(Matrix.symmetricCongruenceLinearMap
        ((x : Matrix (Fin r) (Fin r) ℝ)⁻¹)).toContinuousLinearMap).comp
        (ContinuousLinearMap.fst ℝ (SymMat r) (SymMat r)) +
      (-(β • (Matrix.symmetricCongruenceLinearMap
        ((y : Matrix (Fin r) (Fin r) ℝ)⁻¹)).toContinuousLinearMap)).comp
        (ContinuousLinearMap.snd ℝ (SymMat r) (SymMat r)))

private lemma hasFDerivAt_invAddMap {r : ℕ} (α β : ℝ) {p : SymMat r × SymMat r}
    (hp : p ∈ posDefCone r ×ˢ posDefCone r) :
    HasFDerivAt (invAddMap α β) (invAddFDeriv α β p.1 p.2) p := by
  have hy := ((TauCeti.hasFDerivAt_symmetricInv hp.2.det_pos.ne'.isUnit).comp p
    hasFDerivAt_snd).const_smul β
  have hy' : HasFDerivAt (fun q : SymMat r × SymMat r ↦ β • TauCeti.symmetricInv q.2)
      ((-(β • (Matrix.symmetricCongruenceLinearMap
        ((p.2 : Matrix (Fin r) (Fin r) ℝ)⁻¹)).toContinuousLinearMap)).comp
        (ContinuousLinearMap.snd ℝ (SymMat r) (SymMat r))) p := by
    refine hy.congr_fderiv (ContinuousLinearMap.ext fun ⟨_, k⟩ ↦ ?_)
    simp
  exact (((hasFDerivAt_fst (𝕜 := ℝ) (E := SymMat r) (F := SymMat r)).const_smul α).add
    hasFDerivAt_snd).prodMk
    (((TauCeti.hasFDerivAt_symmetricInv hp.1.det_pos.ne'.isUnit).comp p hasFDerivAt_fst).add hy')

private lemma invAddMap_comp_symPsi {r : ℕ} {α β : ℝ} {p : SymMat r × SymMat r}
    (hp : p ∈ posDefCone r ×ˢ posDefCone r) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    invAddMap α β (symPsi α β p.1 p.2) = Prod.swap (invAddMap α β p) := by
  have hsumα := isUnit_smul_add hp.1 hp.2 hα
  have hsumβ := isUnit_smul_add hp.1 hp.2 hβ
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp only [invAddMap, Prod.swap_prod_mk, Submodule.coe_add, Submodule.coe_smul_of_tower,
      TauCeti.coe_symmetricInv, coe_symPsi_fst hp.1 hp.2 hα hβ, coe_symPsi_snd hp.1 hp.2 hα hβ]
    exact psiMap_smul_add (β := β) hp.1.isUnit hp.2.isUnit hsumα
  · simp only [invAddMap, Prod.swap_prod_mk, Submodule.coe_add, Submodule.coe_smul_of_tower,
      TauCeti.coe_symmetricInv, coe_symPsi_fst hp.1 hp.2 hα hβ, coe_symPsi_snd hp.1 hp.2 hα hβ]
    exact psiMap_inv_add_smul_inv hp.1.isUnit hp.2.isUnit hsumα hsumβ

private def psiPencilOp {r : ℕ} (α β : ℝ) (x y : SymMat r) : SymMat r →ₗ[ℝ] SymMat r :=
  -(Matrix.symmetricCongruenceLinearMap ((x : Matrix (Fin r) (Fin r) ℝ)⁻¹)) +
    (α * β) • Matrix.symmetricCongruenceLinearMap ((y : Matrix (Fin r) (Fin r) ℝ)⁻¹)

private lemma abs_det_invAddFDeriv {r : ℕ} (α β : ℝ) (x y : SymMat r) :
    |(invAddFDeriv α β x y).det| = |LinearMap.det (psiPencilOp α β x y)| := by
  let V := SymMat r
  let Cy : V →ₗ[ℝ] V := Matrix.symmetricCongruenceLinearMap ((y : Matrix (Fin r) (Fin r) ℝ)⁻¹)
  let L : V →ₗ[ℝ] V := psiPencilOp α β x y
  let P : V × V →ₗ[ℝ] V × V := (LinearEquiv.prodComm ℝ V V).toLinearMap
  let W : V × V →ₗ[ℝ] V × V :=
    LinearMap.prod (LinearMap.fst ℝ V V + α • LinearMap.snd ℝ V V) (L.comp (LinearMap.snd ℝ V V))
  let U : V × V →ₗ[ℝ] V × V :=
    LinearMap.prod (LinearMap.fst ℝ V V)
      (LinearMap.snd ℝ V V - (β • Cy).comp (LinearMap.fst ℝ V V))
  have hfac_lm : (invAddFDeriv α β x y).toLinearMap = U.comp (W.comp P) := by
    refine LinearMap.ext fun ⟨h, k⟩ ↦ Prod.ext ?_ ?_
    · change α • h + k = k + α • h; exact add_comm _ _
    · change -(Matrix.symmetricCongruenceLinearMap ((x : Matrix (Fin r) (Fin r) ℝ)⁻¹) h) +
          -(β • Cy k) =
        (-(Matrix.symmetricCongruenceLinearMap ((x : Matrix (Fin r) (Fin r) ℝ)⁻¹) h) +
          (α * β) • Cy h) - β • Cy (k + α • h)
      rw [map_add, map_smul, smul_add, smul_comm β α, ← mul_smul]; abel
  have hPdet : |LinearMap.det P| = 1 := by
    have hsq : (LinearMap.det P) ^ 2 = 1 := by
      rw [sq, ← LinearMap.det_comp, (LinearMap.ext fun ⟨_, _⟩ ↦ rfl : P.comp P = LinearMap.id),
        LinearMap.det_id]
    rcases sq_eq_one_iff.mp hsq with h | h <;> rw [h] <;> norm_num
  let b := Module.Free.chooseBasis ℝ V
  have hWdet : LinearMap.det W = LinearMap.det L := by
    have hmat : LinearMap.toMatrix (b.prod b) (b.prod b) W =
        Matrix.fromBlocks 1 (LinearMap.toMatrix b b (α • LinearMap.id)) 0
          (LinearMap.toMatrix b b L) := by
      ext (i | i) (j | j) <;>
        simp [W, LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]
    rw [← LinearMap.det_toMatrix (b.prod b), hmat, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, one_mul, LinearMap.det_toMatrix]
  have hUdet : LinearMap.det U = 1 := by
    have hmat : LinearMap.toMatrix (b.prod b) (b.prod b) U =
        Matrix.fromBlocks 1 0 (LinearMap.toMatrix b b (-(β • Cy))) 1 := by
      ext (i | i) (j | j) <;>
        simp [U, LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]
    rw [← LinearMap.det_toMatrix (b.prod b), hmat, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul]
  rw [ContinuousLinearMap.det, hfac_lm, LinearMap.det_comp, LinearMap.det_comp,
    hUdet, hWdet, abs_mul, abs_mul, abs_one, one_mul, hPdet, mul_one]

private lemma det_psiPencilOp_relation {r : ℕ} {α β : ℝ} {x y : SymMat r}
    (hx : x ∈ posDefCone r) (hy : y ∈ posDefCone r) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    let u := (symPsi α β x y).1
    let v := (symPsi α β x y).2
    let K : SymMat r →ₗ[ℝ] SymMat r :=
      -(Matrix.symmetricCongruenceLinearMap (y : Matrix (Fin r) (Fin r) ℝ)) +
        (α * β) • Matrix.symmetricCongruenceLinearMap (x : Matrix (Fin r) (Fin r) ℝ)
    LinearMap.det (psiPencilOp α β u v) =
      LinearMap.det K *
        (((v : Matrix (Fin r) (Fin r) ℝ).det * (x : Matrix (Fin r) (Fin r) ℝ).det)⁻¹) ^ (r + 1) ∧
    LinearMap.det (psiPencilOp α β x y) =
      ((x : Matrix (Fin r) (Fin r) ℝ).det)⁻¹ ^ (r + 1) * LinearMap.det K *
        ((y : Matrix (Fin r) (Fin r) ℝ).det)⁻¹ ^ (r + 1) := by
  intro u v K
  let M : Matrix (Fin r) (Fin r) ℝ :=
    (α • (x : Matrix (Fin r) (Fin r) ℝ) + (y : Matrix (Fin r) (Fin r) ℝ))⁻¹ *
      (β • (x : Matrix (Fin r) (Fin r) ℝ) + (y : Matrix (Fin r) (Fin r) ℝ))
  have hM_eq : M = (v : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ) := by
    rw [coe_symPsi_snd hx hy hα hβ, psiMap_snd, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hx.det_pos.ne'.isUnit, Matrix.mul_one]
  have hu_inv : (u : Matrix (Fin r) (Fin r) ℝ)⁻¹ = (y : Matrix (Fin r) (Fin r) ℝ) * M⁻¹ := by
    rw [coe_symPsi_fst hx hy hα hβ, psiMap_fst,
      Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hy.det_pos.ne'.isUnit]
  have hv_inv : (v : Matrix (Fin r) (Fin r) ℝ)⁻¹ = (x : Matrix (Fin r) (Fin r) ℝ) * M⁻¹ := by
    rw [coe_symPsi_snd hx hy hα hβ, psiMap_snd,
      Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hx.det_pos.ne'.isUnit]
  have hLuv : psiPencilOp α β u v = K.comp (Matrix.symmetricCongruenceLinearMap M⁻¹) := by
    ext Z : 1
    simp only [psiPencilOp, K, hu_inv, hv_inv, Matrix.symmetricCongruenceLinearMap_mul,
      LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  have hLxy : psiPencilOp α β x y =
      (Matrix.symmetricCongruenceLinearMap ((x : Matrix (Fin r) (Fin r) ℝ)⁻¹)).comp
        (K.comp (Matrix.symmetricCongruenceLinearMap ((y : Matrix (Fin r) (Fin r) ℝ)⁻¹))) := by
    ext Z : 1; apply Subtype.ext
    simp only [psiPencilOp, K, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, Submodule.coe_add, NegMemClass.coe_neg,
      Submodule.coe_smul_of_tower, Matrix.coe_symmetricCongruenceLinearMap_apply,
      Matrix.transpose_nonsing_inv, symMat_transpose, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_neg, Matrix.neg_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc]
    have hxx := Matrix.nonsing_inv_mul _ hx.det_pos.ne'.isUnit
    have hxx' := Matrix.mul_nonsing_inv _ hx.det_pos.ne'.isUnit
    have hyy := Matrix.nonsing_inv_mul _ hy.det_pos.ne'.isUnit
    have hyy' := Matrix.mul_nonsing_inv _ hy.det_pos.ne'.isUnit
    rw [← Matrix.mul_assoc ((y : Matrix (Fin r) (Fin r) ℝ)⁻¹) (y : Matrix (Fin r) (Fin r) ℝ),
      hyy, Matrix.one_mul,
      ← Matrix.mul_assoc (y : Matrix (Fin r) (Fin r) ℝ) ((y : Matrix (Fin r) (Fin r) ℝ)⁻¹),
      hyy', Matrix.one_mul,
      ← Matrix.mul_assoc ((x : Matrix (Fin r) (Fin r) ℝ)⁻¹) (x : Matrix (Fin r) (Fin r) ℝ),
      hxx, Matrix.one_mul, hxx', Matrix.mul_one]
  refine ⟨?_, ?_⟩
  · rw [hLuv, LinearMap.det_comp, Matrix.det_symmetricCongruenceLinearMap,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hM_eq, Matrix.det_mul]
  · rw [hLxy, LinearMap.det_comp, LinearMap.det_comp,
      Matrix.det_symmetricCongruenceLinearMap, Matrix.det_symmetricCongruenceLinearMap,
      Matrix.det_nonsing_inv, Matrix.det_nonsing_inv]
    simp only [Ring.inverse_eq_inv', mul_assoc]

private lemma abs_det_fderiv_symPsi_of_pencil_ne_zero {r : ℕ} {α β : ℝ}
    {p : SymMat r × SymMat r} (hp : p ∈ posDefCone r ×ˢ posDefCone r)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hK : LinearMap.det (psiPencilOp α β p.1 p.2) ≠ 0) :
    |(fderiv ℝ (fun q : SymMat r × SymMat r ↦ symPsi α β q.1 q.2) p).det| =
      (((symPsi α β p.1 p.2).2 : Matrix (Fin r) (Fin r) ℝ).det /
        (p.2 : Matrix (Fin r) (Fin r) ℝ).det) ^ (r + 1) := by
  set Ψ : SymMat r × SymMat r → SymMat r × SymMat r := fun q ↦ symPsi α β q.1 q.2
  have hpsi : Ψ p ∈ posDefCone r ×ˢ posDefCone r := symPsi_mem_posDefCone hp.1 hp.2 hα hβ
  have hopen : IsOpen (posDefCone r ×ˢ posDefCone r) :=
    (TauCeti.isOpen_posDefMatrix r).prod (TauCeti.isOpen_posDefMatrix r)
  have hdiff_psi : DifferentiableAt ℝ Ψ p :=
    ((contDiffOn_symPsi hα).differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hp)
  have hchain1 := (hasFDerivAt_invAddMap α β hpsi).comp p hdiff_psi.hasFDerivAt
  have hchain2 := (ContinuousLinearEquiv.prodComm ℝ (SymMat r) (SymMat r)).hasFDerivAt.comp p
    (hasFDerivAt_invAddMap α β hp)
  have heq_nhds : (invAddMap α β ∘ Ψ) =ᶠ[𝓝 p] (Prod.swap ∘ invAddMap α β) :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hp) fun _ hq ↦ invAddMap_comp_symPsi hq hα hβ
  have hfderiv_eq := (hchain1.congr_of_eventuallyEq heq_nhds.symm).unique hchain2
  have hdet_eq := congrArg ContinuousLinearMap.det hfderiv_eq
  rw [ContinuousLinearMap.det, ContinuousLinearMap.det,
    ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, LinearMap.det_comp] at hdet_eq
  have hswap_det : |LinearMap.det
      (ContinuousLinearEquiv.prodComm ℝ (SymMat r) (SymMat r) :
        SymMat r × SymMat r →L[ℝ] SymMat r × SymMat r).toLinearMap| = 1 := by
    have hsq : (LinearMap.det
        (ContinuousLinearEquiv.prodComm ℝ (SymMat r) (SymMat r) :
          SymMat r × SymMat r →L[ℝ] SymMat r × SymMat r).toLinearMap) ^ 2 = 1 := by
      rw [sq, ← LinearMap.det_comp,
        (LinearMap.ext fun ⟨_, _⟩ ↦ rfl :
          ((ContinuousLinearEquiv.prodComm ℝ (SymMat r) (SymMat r) :
            SymMat r × SymMat r →L[ℝ] SymMat r × SymMat r).toLinearMap.comp
          (ContinuousLinearEquiv.prodComm ℝ (SymMat r) (SymMat r) :
            SymMat r × SymMat r →L[ℝ] SymMat r × SymMat r).toLinearMap) = LinearMap.id),
        LinearMap.det_id]
    rcases sq_eq_one_iff.mp hsq with h | h <;> rw [h] <;> norm_num
  have habs_eq := congrArg abs hdet_eq
  rw [abs_mul, abs_mul, hswap_det, one_mul] at habs_eq
  change |(invAddFDeriv α β (Ψ p).1 (Ψ p).2).det| * |(fderiv ℝ Ψ p).det| =
    |(invAddFDeriv α β p.1 p.2).det| at habs_eq
  rw [abs_det_invAddFDeriv, abs_det_invAddFDeriv] at habs_eq
  obtain ⟨hrel1, hrel2⟩ := det_psiPencilOp_relation hp.1 hp.2 hα hβ
  change LinearMap.det (psiPencilOp α β (Ψ p).1 (Ψ p).2) = _ at hrel1
  rw [hrel1, hrel2, abs_mul, abs_mul, abs_mul] at habs_eq
  set dX := (p.1 : Matrix (Fin r) (Fin r) ℝ).det
  set dY := (p.2 : Matrix (Fin r) (Fin r) ℝ).det
  set dV := ((Ψ p).2 : Matrix (Fin r) (Fin r) ℝ).det
  set dK := LinearMap.det
    (-(Matrix.symmetricCongruenceLinearMap (p.2 : Matrix (Fin r) (Fin r) ℝ)) +
      (α * β) • Matrix.symmetricCongruenceLinearMap (p.1 : Matrix (Fin r) (Fin r) ℝ))
  have hx0 : |dX| ≠ 0 := abs_ne_zero.mpr hp.1.det_pos.ne'
  have hy0 : |dY| ≠ 0 := abs_ne_zero.mpr hp.2.det_pos.ne'
  have hv0 : |dV| ≠ 0 := abs_ne_zero.mpr hpsi.2.det_pos.ne'
  have hK0 : |dK| ≠ 0 := fun hdK ↦ hK (by rw [hrel2, abs_eq_zero.mp hdK, mul_zero, zero_mul])
  simp only [abs_pow, abs_inv, abs_mul, mul_inv, mul_pow] at habs_eq
  have h2 := mul_left_cancel₀ hK0 (show
      |dK| * (|dV|⁻¹ ^ (r + 1) * |dX|⁻¹ ^ (r + 1) * |(fderiv ℝ Ψ p).det|) =
        |dK| * (|dX|⁻¹ ^ (r + 1) * |dY|⁻¹ ^ (r + 1)) by linarith)
  have h4 := mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero hx0)) (show
      |dX|⁻¹ ^ (r + 1) * (|dV|⁻¹ ^ (r + 1) * |(fderiv ℝ Ψ p).det|) =
        |dX|⁻¹ ^ (r + 1) * |dY|⁻¹ ^ (r + 1) by linarith)
  have h5 : |dV| ^ (r + 1) * (|dV|⁻¹ ^ (r + 1) * |(fderiv ℝ Ψ p).det|) =
      |dV| ^ (r + 1) * |dY|⁻¹ ^ (r + 1) := congrArg (|dV| ^ (r + 1) * ·) h4
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hv0, one_pow, one_mul,
    ← mul_pow, ← div_eq_mul_inv, abs_of_pos hpsi.2.det_pos, abs_of_pos hp.2.det_pos] at h5
  exact h5

private lemma frequently_pencil_det_ne_zero {r : ℕ} (α β : ℝ) {p : SymMat r × SymMat r}
    (hp : p ∈ posDefCone r ×ˢ posDefCone r) :
    ∃ᶠ s : ℝ in 𝓝[>] 1, LinearMap.det (psiPencilOp α β p.1 (s • p.2)) ≠ 0 := by
  let Cy_inv : SymMat r →ₗ[ℝ] SymMat r :=
    Matrix.symmetricCongruenceLinearMap ((p.2 : Matrix (Fin r) (Fin r) ℝ)⁻¹)
  let Cx : SymMat r →ₗ[ℝ] SymMat r :=
    Matrix.symmetricCongruenceLinearMap (p.1 : Matrix (Fin r) (Fin r) ℝ)
  let A₀ : SymMat r →ₗ[ℝ] SymMat r := Cx.comp ((α * β) • Cy_inv)
  let Q : Polynomial ℝ := A₀.charpoly.comp (Polynomial.X ^ 2)
  have hQ_ne : Q ≠ 0 :=
    (A₀.charpoly_monic.comp (Polynomial.monic_X_pow 2) (by simp)).ne_zero
  let F : Set ℝ := (Q.roots.toFinset : Set ℝ) \ {1}
  have hF_compl : Fᶜ ∈ 𝓝[>] (1 : ℝ) :=
    nhdsWithin_le_nhds ((Q.roots.toFinset.finite_toSet.sdiff).isClosed.isOpen_compl.mem_nhds
      fun h1 ↦ h1.2 rfl)
  have hev1 : ∀ᶠ s : ℝ in 𝓝[>] 1, (1 : ℝ) < s := self_mem_nhdsWithin
  refine (hev1.and hF_compl).frequently.mono fun s ⟨hs1, hnotF⟩ hdet0 ↦ ?_
  have hs0 : s ≠ 0 := (zero_lt_one.trans hs1).ne'
  have hscale_inv :
      (s • (p.2 : Matrix (Fin r) (Fin r) ℝ))⁻¹ = s⁻¹ • (p.2 : Matrix (Fin r) (Fin r) ℝ)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hs0, one_smul,
      Matrix.nonsing_inv_mul _ hp.2.det_pos.ne'.isUnit]
  have hroot : s ∈ (Q.roots.toFinset : Set ℝ) := by
    simp only [Q, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots',
      ne_eq, hQ_ne, not_false_eq_true, Polynomial.IsRoot.def, Polynomial.eval_comp,
      Polynomial.eval_pow, Polynomial.eval_X, LinearMap.eval_charpoly, true_and]
    have hscale : psiPencilOp α β p.1 (s • p.2) =
        s⁻¹ ^ 2 •
          (Matrix.symmetricCongruenceLinearMap ((p.1 : Matrix (Fin r) (Fin r) ℝ)⁻¹)).comp
            (-(algebraMap ℝ (SymMat r →ₗ[ℝ] SymMat r) (s ^ 2) - A₀)) := by
      ext Z : 1; apply Subtype.ext
      simp only [psiPencilOp, Cy_inv, Cx, A₀, LinearMap.add_apply, LinearMap.neg_apply,
        LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        Module.algebraMap_end_apply, Submodule.coe_add, NegMemClass.coe_neg,
        Submodule.coe_smul_of_tower, Submodule.coe_sub,
        Matrix.coe_symmetricCongruenceLinearMap_apply, hscale_inv, Matrix.transpose_smul,
        Matrix.transpose_nonsing_inv, symMat_transpose, smul_mul_assoc, mul_smul_comm,
        Matrix.mul_sub, Matrix.sub_mul, neg_sub, Matrix.mul_assoc]
      have hxx := Matrix.nonsing_inv_mul _ hp.1.det_pos.ne'.isUnit
      have hxx' := Matrix.mul_nonsing_inv _ hp.1.det_pos.ne'.isUnit
      rw [← Matrix.mul_assoc ((p.1 : Matrix (Fin r) (Fin r) ℝ)⁻¹) (p.1 : Matrix (Fin r) (Fin r) ℝ),
        hxx, Matrix.one_mul, hxx', Matrix.mul_one]
      simp only [sq, smul_sub, smul_smul]
      rw [show s⁻¹ * s⁻¹ * (s * s) = 1 by field_simp [hs0], one_smul,
        show α * β * (s⁻¹ * s⁻¹) = s⁻¹ * s⁻¹ * (α * β) by ring, sub_eq_add_neg, add_comm]
    rw [hscale, LinearMap.det_smul, LinearMap.det_comp, ← neg_one_smul ℝ (_ - _),
      LinearMap.det_smul, Matrix.det_symmetricCongruenceLinearMap, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv'] at hdet0
    rcases mul_eq_zero.mp hdet0 with h1 | h2
    · exact absurd h1 (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero hs0)))
    · rcases mul_eq_zero.mp h2 with hcx | h3
      · exact absurd hcx (pow_ne_zero _ (inv_ne_zero hp.1.det_pos.ne'))
      · rcases mul_eq_zero.mp h3 with hsign | hval
        · exact absurd hsign (pow_ne_zero _ (by norm_num))
        · exact hval
  exact hnotF ⟨hroot, hs1.ne'⟩

private lemma continuousOn_abs_det_fderiv_symPsi {r : ℕ} {α β : ℝ} (hα : 0 ≤ α) :
    ContinuousOn
      (fun q : SymMat r × SymMat r ↦
        |(fderiv ℝ (fun z : SymMat r × SymMat r ↦ symPsi α β z.1 z.2) q).det|)
      (posDefCone r ×ˢ posDefCone r) := by
  have hopen : IsOpen (posDefCone r ×ˢ posDefCone r) :=
    (TauCeti.isOpen_posDefMatrix r).prod (TauCeti.isOpen_posDefMatrix r)
  exact continuous_abs.comp_continuousOn (ContinuousLinearMap.continuous_det.comp_continuousOn
    ((contDiffOn_symPsi (r := r) (β := β) hα).continuousOn_fderiv_of_isOpen hopen
      (by norm_num : (1 : WithTop ℕ∞) ≤ 2)))

/-- Absolute Jacobian determinant of `symPsi α β` on `posDefCone r ×ˢ posDefCone r`:
`|det D(symPsi)(x, y)| = (det v / det y) ^ (r + 1)`. -/
theorem abs_det_fderiv_symPsi {r : ℕ} {α β : ℝ} {p : SymMat r × SymMat r}
    (hp : p ∈ posDefCone r ×ˢ posDefCone r) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    |(fderiv ℝ (fun q : SymMat r × SymMat r ↦ symPsi α β q.1 q.2) p).det| =
      (((symPsi α β p.1 p.2).2 : Matrix (Fin r) (Fin r) ℝ).det /
        (p.2 : Matrix (Fin r) (Fin r) ℝ).det) ^ (r + 1) := by
  set Ψ : SymMat r × SymMat r → SymMat r × SymMat r := fun q ↦ symPsi α β q.1 q.2
  have hopen : IsOpen (posDefCone r ×ˢ posDefCone r) :=
    (TauCeti.isOpen_posDefMatrix r).prod (TauCeti.isOpen_posDefMatrix r)
  have hpsi_cont : ContinuousOn Ψ (posDefCone r ×ˢ posDefCone r) :=
    (contDiffOn_symPsi (r := r) (β := β) hα).continuousOn
  have hrhs_cont : ContinuousOn
      (fun q : SymMat r × SymMat r ↦
        (((Ψ q).2 : Matrix (Fin r) (Fin r) ℝ).det /
          (q.2 : Matrix (Fin r) (Fin r) ℝ).det) ^ (r + 1))
      (posDefCone r ×ˢ posDefCone r) :=
    (((continuous_subtype_val.matrix_det.comp continuous_snd).comp_continuousOn hpsi_cont).div
      (continuous_subtype_val.matrix_det.comp continuous_snd).continuousOn
      fun _ hq ↦ hq.2.det_pos.ne').pow (r + 1)
  have hcurve : Continuous (fun s : ℝ ↦ (p.1, s • p.2)) :=
    continuous_const.prodMk (continuous_id.smul continuous_const)
  have htend : Tendsto (fun s : ℝ ↦ (p.1, s • p.2)) (𝓝[>] 1) (𝓝 p) := by
    have h0 : Tendsto (fun s : ℝ ↦ (p.1, s • p.2)) (𝓝 1) (𝓝 p) := by
      simpa using hcurve.tendsto 1
    exact h0.mono_left nhdsWithin_le_nhds
  have hlhs_lim :=
    ((continuousOn_abs_det_fderiv_symPsi (β := β) hα).continuousAt
      (hopen.mem_nhds hp)).tendsto.comp htend
  have hrhs_lim := (hrhs_cont.continuousAt (hopen.mem_nhds hp)).tendsto.comp htend
  have heq_freq : ∃ᶠ s : ℝ in 𝓝[>] 1,
      |(fderiv ℝ Ψ (p.1, s • p.2)).det| =
        (((Ψ (p.1, s • p.2)).2 : Matrix (Fin r) (Fin r) ℝ).det /
          ((s • p.2 : SymMat r) : Matrix (Fin r) (Fin r) ℝ).det) ^ (r + 1) := by
    have hev_gt : ∀ᶠ s : ℝ in 𝓝[>] 1, 0 < s :=
      eventually_nhdsWithin_of_forall fun _ hs ↦ zero_lt_one.trans hs
    exact ((frequently_pencil_det_ne_zero α β hp).and_eventually hev_gt).mono
      fun s ⟨hK_s, hs⟩ ↦ abs_det_fderiv_symPsi_of_pencil_ne_zero ⟨hp.1, hp.2.smul hs⟩ hα hβ hK_s
  exact tendsto_nhds_unique_of_frequently_eq hlhs_lim hrhs_lim heq_freq

/-- Absolute Jacobian determinant of `symPhi α β` on `posDefCone r ×ˢ posDefCone r`:
`|det D(symPhi)(x, y)| = 1`. -/
theorem abs_det_fderiv_symPhi {r : ℕ} {α β : ℝ} {p : SymMat r × SymMat r}
    (hp : p ∈ posDefCone r ×ˢ posDefCone r) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    |(fderiv ℝ (fun q : SymMat r × SymMat r ↦ symPhi α β q.1 q.2) p).det| = 1 := by
  set Φ : SymMat r × SymMat r → SymMat r × SymMat r := fun q ↦ symPhi α β q.1 q.2
  set Ψ : SymMat r × SymMat r → SymMat r × SymMat r := fun q ↦ symPsi α β q.1 q.2
  have hopen : IsOpen (posDefCone r ×ˢ posDefCone r) :=
    (TauCeti.isOpen_posDefMatrix r).prod (TauCeti.isOpen_posDefMatrix r)
  have hθp := symTheta_mem_posDefCone_prod hp
  have hψθp : Ψ (symTheta p) ∈ posDefCone r ×ˢ posDefCone r :=
    symPsi_mem_posDefCone hθp.1 hθp.2 hα hβ
  have hd_θ1 : DifferentiableAt ℝ (symTheta (r := r)) p :=
    ((contDiffOn_symTheta r).differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hp)
  have hd_ψ : DifferentiableAt ℝ Ψ (symTheta p) :=
    ((contDiffOn_symPsi hα).differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hθp)
  have hd_θ2 : DifferentiableAt ℝ (symTheta (r := r)) (Ψ (symTheta p)) :=
    ((contDiffOn_symTheta r).differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hψθp)
  have heq_nhds : Φ =ᶠ[𝓝 p] (symTheta ∘ Ψ ∘ symTheta) :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hp) fun _ hq ↦ symPhi_eq_conj_symPsi hq.1 hq.2 hα hβ
  rw [heq_nhds.fderiv_eq, fderiv_comp p hd_θ2 (hd_ψ.comp p hd_θ1), fderiv_comp p hd_ψ hd_θ1,
    ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, LinearMap.det_comp, abs_mul, abs_mul,
    ← ContinuousLinearMap.det, ← ContinuousLinearMap.det, ← ContinuousLinearMap.det,
    Function.comp_apply,
    abs_det_fderiv_symTheta hψθp, abs_det_fderiv_symPsi hθp hα hβ, abs_det_fderiv_symTheta hp]
  have hy_pos : 0 < (p.2 : Matrix (Fin r) (Fin r) ℝ).det := hp.2.det_pos
  have hw_pos : 0 < ((Ψ (symTheta p)).2 : Matrix (Fin r) (Fin r) ℝ).det := hψθp.2.det_pos
  have hθ2_det : ((symTheta p).2 : Matrix (Fin r) (Fin r) ℝ).det =
      ((p.2 : Matrix (Fin r) (Fin r) ℝ).det)⁻¹ := by
    simp [symTheta, TauCeti.coe_symmetricInv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [hθ2_det, div_inv_eq_mul, mul_pow]
  have hexp : -((r : ℝ) + 1) = -((r + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_neg hw_pos.le, Real.rpow_natCast,
    Real.rpow_neg hy_pos.le, Real.rpow_natCast]
  have hw_pow : ((Ψ (symTheta p)).2 : Matrix (Fin r) (Fin r) ℝ).det ^ (r + 1) ≠ 0 :=
    pow_ne_zero _ hw_pos.ne'
  have hy_pow : (p.2 : Matrix (Fin r) (Fin r) ℝ).det ^ (r + 1) ≠ 0 := pow_ne_zero _ hy_pos.ne'
  change (((Ψ (symTheta p)).2 : Matrix (Fin r) (Fin r) ℝ).det ^ (r + 1))⁻¹ *
      (((Ψ (symTheta p)).2 : Matrix (Fin r) (Fin r) ℝ).det ^ (r + 1) *
        (p.2 : Matrix (Fin r) (Fin r) ℝ).det ^ (r + 1) *
        ((p.2 : Matrix (Fin r) (Fin r) ℝ).det ^ (r + 1))⁻¹) = 1
  field_simp [hw_pow, hy_pow]

end SmoothnessAndJacobians

/-! ### Direct Property: Theorem 1.1 -/

section DirectProperty

/-- Product of `MGIG` density kernels is preserved by `symPhi α β` on
`posDefCone r ×ˢ posDefCone r`. -/
theorem mgigKernel_prod_symPhi {r : ℕ} {α β : ℝ} (lam : ℝ)
    (a b : Matrix (Fin r) (Fin r) ℝ) {x y : SymMat r}
    (hx : x ∈ posDefCone r) (hy : y ∈ posDefCone r) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    mgigKernel lam (α • b) a ((symPhi α β x y).1 : Matrix (Fin r) (Fin r) ℝ) *
      mgigKernel lam (β • a) b ((symPhi α β x y).2 : Matrix (Fin r) (Fin r) ℝ) =
    mgigKernel lam (α • a) b (x : Matrix (Fin r) (Fin r) ℝ) *
      mgigKernel lam (β • b) a (y : Matrix (Fin r) (Fin r) ℝ) := by
  have hphi := symPhi_mem_posDefCone hx hy hα hβ
  rw [mgigKernel_of_posDef lam (α • b) a hphi.1, mgigKernel_of_posDef lam (β • a) b hphi.2,
    mgigKernel_of_posDef lam (α • a) b hx, mgigKernel_of_posDef lam (β • b) a hy,
    coe_symPhi_fst hx hy hα hβ, coe_symPhi_snd hx hy hα hβ]
  set X : Matrix (Fin r) (Fin r) ℝ := (x : Matrix (Fin r) (Fin r) ℝ)
  set Y : Matrix (Fin r) (Fin r) ℝ := (y : Matrix (Fin r) (Fin r) ℝ)
  have hdet : ((phiMap α β X Y).1.det * (phiMap α β X Y).2.det) ^ (lam - ((r : ℝ) + 1) / 2) =
      (X.det * Y.det) ^ (lam - ((r : ℝ) + 1) / 2) := by
    rw [det_phiMap_mul hx hy hα hβ]
  rw [Real.mul_rpow (phiMap_posDef hx hy hα hβ).1.det_pos.le
      (phiMap_posDef hx hy hα hβ).2.det_pos.le,
    Real.mul_rpow hx.det_pos.le hy.det_pos.le] at hdet
  have htr := trace_phiMap_conservation hx hy hα hβ a b
  have hexp :
      Real.exp (-((α • b) * (phiMap α β X Y).1).trace - (a * (phiMap α β X Y).1⁻¹).trace) *
        Real.exp (-((β • a) * (phiMap α β X Y).2).trace - (b * (phiMap α β X Y).2⁻¹).trace) =
      Real.exp (-((α • a) * X).trace - (b * X⁻¹).trace) *
        Real.exp (-((β • b) * Y).trace - (a * Y⁻¹).trace) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul] at htr ⊢
    linarith
  calc
    (phiMap α β X Y).1.det ^ (lam - ((r : ℝ) + 1) / 2) *
        Real.exp (-((α • b) * (phiMap α β X Y).1).trace - (a * (phiMap α β X Y).1⁻¹).trace) *
        ((phiMap α β X Y).2.det ^ (lam - ((r : ℝ) + 1) / 2) *
          Real.exp (-((β • a) * (phiMap α β X Y).2).trace - (b * (phiMap α β X Y).2⁻¹).trace))
        = ((phiMap α β X Y).1.det ^ (lam - ((r : ℝ) + 1) / 2) *
            (phiMap α β X Y).2.det ^ (lam - ((r : ℝ) + 1) / 2)) *
          (Real.exp (-((α • b) * (phiMap α β X Y).1).trace - (a * (phiMap α β X Y).1⁻¹).trace) *
            Real.exp (-((β • a) * (phiMap α β X Y).2).trace -
              (b * (phiMap α β X Y).2⁻¹).trace)) := by ring
    _ = (X.det ^ (lam - ((r : ℝ) + 1) / 2) * Y.det ^ (lam - ((r : ℝ) + 1) / 2)) *
          (Real.exp (-((α • a) * X).trace - (b * X⁻¹).trace) *
            Real.exp (-((β • b) * Y).trace - (a * Y⁻¹).trace)) := by rw [hdet, hexp]
    _ = X.det ^ (lam - ((r : ℝ) + 1) / 2) * Real.exp (-((α • a) * X).trace - (b * X⁻¹).trace) *
          (Y.det ^ (lam - ((r : ℝ) + 1) / 2) *
            Real.exp (-((β • b) * Y).trace - (a * Y⁻¹).trace)) := by ring

/-- `symPhi α β` preserves the product symmetric Lebesgue measure restricted to
`posDefCone r ×ˢ posDefCone r` for `0 ≤ α, 0 ≤ β`. -/
theorem map_symPhi_restrict_posDefCone_prod {r : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (((TauCeti.symmetricLebesgue r).prod (TauCeti.symmetricLebesgue r)).restrict
      (posDefCone r ×ˢ posDefCone r)).map
        (fun p : SymMat r × SymMat r ↦ symPhi α β p.1 p.2) =
    ((TauCeti.symmetricLebesgue r).prod (TauCeti.symmetricLebesgue r)).restrict
      (posDefCone r ×ˢ posDefCone r) := by
  set Λ := (TauCeti.symmetricLebesgue r).prod (TauCeti.symmetricLebesgue r)
  set S : Set (SymMat r × SymMat r) := posDefCone r ×ˢ posDefCone r
  have hS_open : IsOpen S := (TauCeti.isOpen_posDefMatrix r).prod (TauCeti.isOpen_posDefMatrix r)
  have hbij : Set.BijOn (fun p : SymMat r × SymMat r ↦ symPhi α β p.1 p.2) S S :=
    Set.InvOn.bijOn
      ⟨fun p hp ↦ symPhi_involutive hp.1 hp.2 hα hβ,
       fun p hp ↦ symPhi_involutive hp.1 hp.2 hα hβ⟩
      (fun p hp ↦ symPhi_mem_posDefCone hp.1 hp.2 hα hβ)
      (fun p hp ↦ symPhi_mem_posDefCone hp.1 hp.2 hα hβ)
  have hderiv : ∀ p ∈ S,
      HasFDerivWithinAt (fun q : SymMat r × SymMat r ↦ symPhi α β q.1 q.2)
        (fderiv ℝ (fun q : SymMat r × SymMat r ↦ symPhi α β q.1 q.2) p) S p := fun p hp ↦
    (((contDiffOn_symPhi hα hβ).differentiableOn (by norm_num)).differentiableAt
      (hS_open.mem_nhds hp)).hasFDerivAt.hasFDerivWithinAt
  have key := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar Λ
    hS_open.measurableSet.nullMeasurableSet hderiv hbij.injOn
  rw [hbij.image_eq] at key
  have hweight : (Λ.restrict S).withDensity
      (fun p ↦ ENNReal.ofReal
        |(fderiv ℝ (fun q : SymMat r × SymMat r ↦ symPhi α β q.1 q.2) p).det|) =
      Λ.restrict S := by
    have hcongr : (Λ.restrict S).withDensity
        (fun p ↦ ENNReal.ofReal
          |(fderiv ℝ (fun q : SymMat r × SymMat r ↦ symPhi α β q.1 q.2) p).det|) =
        (Λ.restrict S).withDensity 1 :=
      withDensity_congr_ae <| (ae_restrict_mem hS_open.measurableSet).mono fun p hp ↦ by
        simp [abs_det_fderiv_symPhi hp hα hβ]
    rwa [withDensity_one] at hcongr
  rwa [hweight] at key

/-- Product identity of `MGIG` normalizing constants under parameter swap `(α • b, a)` and
`(β • a, b)`. -/
theorem mgigNormConst_prod_symPhi {r : ℕ} {α β : ℝ} (lam : ℝ)
    (a b : Matrix (Fin r) (Fin r) ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    mgigNormConst lam (α • b) a * mgigNormConst lam (β • a) b =
      mgigNormConst lam (α • a) b * mgigNormConst lam (β • b) a := by
  set Λ := (TauCeti.symmetricLebesgue r).prod (TauCeti.symmetricLebesgue r)
  set S : Set (SymMat r × SymMat r) := posDefCone r ×ˢ posDefCone r
  have hS_meas : MeasurableSet S :=
    (TauCeti.measurableSet_posDefMatrix r).prod (TauCeti.measurableSet_posDefMatrix r)
  have hprod_int (c₁ d₁ c₂ d₂ : Matrix (Fin r) (Fin r) ℝ) :
      ∫ p in S,
        mgigKernel lam c₁ d₁ (p.1 : Matrix (Fin r) (Fin r) ℝ) *
          mgigKernel lam c₂ d₂ (p.2 : Matrix (Fin r) (Fin r) ℝ) ∂Λ =
      mgigNormConst lam c₁ d₁ * mgigNormConst lam c₂ d₂ := by
    rw [← Measure.prod_restrict,
      integral_prod_mul (fun x : SymMat r ↦ mgigKernel lam c₁ d₁ (x : Matrix (Fin r) (Fin r) ℝ))
        (fun y : SymMat r ↦ mgigKernel lam c₂ d₂ (y : Matrix (Fin r) (Fin r) ℝ))]
    rfl
  have hk_meas : Measurable (fun q : SymMat r × SymMat r ↦
      mgigKernel lam (α • b) a (q.1 : Matrix (Fin r) (Fin r) ℝ) *
        mgigKernel lam (β • a) b (q.2 : Matrix (Fin r) (Fin r) ℝ)) :=
    ((measurable_mgigKernel lam (α • b) a).comp (measurable_subtype_coe.comp measurable_fst)).mul
      ((measurable_mgigKernel lam (β • a) b).comp (measurable_subtype_coe.comp measurable_snd))
  have hchange :
      ∫ q in S,
        mgigKernel lam (α • b) a (q.1 : Matrix (Fin r) (Fin r) ℝ) *
          mgigKernel lam (β • a) b (q.2 : Matrix (Fin r) (Fin r) ℝ) ∂Λ =
      ∫ p in S,
        mgigKernel lam (α • b) a ((symPhi α β p.1 p.2).1 : Matrix (Fin r) (Fin r) ℝ) *
          mgigKernel lam (β • a) b ((symPhi α β p.1 p.2).2 : Matrix (Fin r) (Fin r) ℝ) ∂Λ := by
    have hmap := integral_map (measurable_symPhi (r := r) α β).aemeasurable
      hk_meas.aestronglyMeasurable (μ := Λ.restrict S)
    rwa [map_symPhi_restrict_posDefCone_prod hα hβ] at hmap
  rw [← hprod_int (α • b) a (β • a) b, ← hprod_int (α • a) b (β • b) a, hchange]
  exact setIntegral_congr_fun hS_meas fun p hp ↦ mgigKernel_prod_symPhi lam a b hp.1 hp.2 hα hβ

/-- Product-law invariance of `MGIG` measures under `symPhi α β`. -/
theorem map_symPhi_mgigMeasure_prod {r : ℕ} {α β : ℝ} (lam : ℝ)
    {a b : SymMat r} (ha : a ∈ posDefCone r) (hb : b ∈ posDefCone r)
    (hα : 0 < α) (hβ : 0 < β) :
    ((mgigMeasure lam (α • (a : Matrix (Fin r) (Fin r) ℝ)) b).prod
      (mgigMeasure lam (β • (b : Matrix (Fin r) (Fin r) ℝ)) a)).map
        (fun p : SymMat r × SymMat r ↦ symPhi α β p.1 p.2) =
      (mgigMeasure lam (α • (b : Matrix (Fin r) (Fin r) ℝ)) a).prod
        (mgigMeasure lam (β • (a : Matrix (Fin r) (Fin r) ℝ)) b) := by
  set A : Matrix (Fin r) (Fin r) ℝ := (a : Matrix (Fin r) (Fin r) ℝ)
  set B : Matrix (Fin r) (Fin r) ℝ := (b : Matrix (Fin r) (Fin r) ℝ)
  have ha' : A.PosDef := mem_posDefCone_iff.mp ha
  have hb' : B.PosDef := mem_posDefCone_iff.mp hb
  have hαa := ha'.smul hα; have hβb := hb'.smul hβ
  have hαb := hb'.smul hα; have hβa := ha'.smul hβ
  set Λ := (TauCeti.symmetricLebesgue r).prod (TauCeti.symmetricLebesgue r)
  set S : Set (SymMat r × SymMat r) := posDefCone r ×ˢ posDefCone r
  set Φ : SymMat r × SymMat r → SymMat r × SymMat r := fun p ↦ symPhi α β p.1 p.2
  have hS_meas := (TauCeti.measurableSet_posDefMatrix r).prod (TauCeti.measurableSet_posDefMatrix r)
  have hphi_meas : Measurable Φ := measurable_symPhi (r := r) α β
  have hpdf_eq : ∀ p ∈ S,
      mgigPDF lam (α • B) A (Φ p).1 * mgigPDF lam (β • A) B (Φ p).2 =
        mgigPDF lam (α • A) B p.1 * mgigPDF lam (β • B) A p.2 := by
    intro p hp
    rw [mgigPDF_eq_ofReal, mgigPDF_eq_ofReal, mgigPDF_eq_ofReal, mgigPDF_eq_ofReal,
      mgigPDFReal_eq_div_of_valid lam hαb ha', mgigPDFReal_eq_div_of_valid lam hβa hb',
      mgigPDFReal_eq_div_of_valid lam hαa hb', mgigPDFReal_eq_div_of_valid lam hβb ha']
    have hnn1 := div_nonneg (mgigKernel_nonneg lam (α • B) A ((Φ p).1 : Matrix (Fin r) (Fin r) ℝ))
      (mgigNormConst_pos lam hαb ha').le
    have hnn2 := div_nonneg (mgigKernel_nonneg lam (α • A) B (p.1 : Matrix (Fin r) (Fin r) ℝ))
      (mgigNormConst_pos lam hαa hb').le
    rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul hnn2]
    congr 1
    rw [div_mul_div_comm, div_mul_div_comm,
      mgigKernel_prod_symPhi lam A B hp.1 hp.2 hα.le hβ.le,
      mgigNormConst_prod_symPhi lam A B hα.le hβ.le]
  have hprod_repr (c₁ d₁ c₂ d₂ : Matrix (Fin r) (Fin r) ℝ)
      (hc₁ : c₁.PosDef) (hd₁ : d₁.PosDef) (hc₂ : c₂.PosDef) (hd₂ : d₂.PosDef) :
      (mgigMeasure lam c₁ d₁).prod (mgigMeasure lam c₂ d₂) =
        (Λ.restrict S).withDensity (fun p ↦ mgigPDF lam c₁ d₁ p.1 * mgigPDF lam c₂ d₂ p.2) := by
    rw [mgigMeasure_eq_withDensity_restrict_posDef lam hc₁ hd₁,
      mgigMeasure_eq_withDensity_restrict_posDef lam hc₂ hd₂,
      prod_withDensity (measurable_mgigPDF lam c₁ d₁) (measurable_mgigPDF lam c₂ d₂),
      Measure.prod_restrict]
    rfl
  rw [hprod_repr (α • A) B (β • B) A hαa hb' hβb ha',
    hprod_repr (α • B) A (β • A) B hαb ha' hβa hb']
  have hden_meas : Measurable (fun q : SymMat r × SymMat r ↦
      mgigPDF lam (α • B) A q.1 * mgigPDF lam (β • A) B q.2) :=
    ((measurable_mgigPDF lam (α • B) A).comp measurable_fst).mul
      ((measurable_mgigPDF lam (β • A) B).comp measurable_snd)
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply hphi_meas hE, withDensity_apply _ (hphi_meas hE), withDensity_apply _ hE,
    ← lintegral_indicator (hphi_meas hE), ← lintegral_indicator hE]
  have h1 :
      ∫⁻ p in S, Set.indicator (Φ ⁻¹' E)
          (fun p ↦ mgigPDF lam (α • A) B p.1 * mgigPDF lam (β • B) A p.2) p ∂Λ =
      ∫⁻ p in S, Set.indicator E
          (fun q ↦ mgigPDF lam (α • B) A q.1 * mgigPDF lam (β • A) B q.2) (Φ p) ∂Λ := by
    refine setLIntegral_congr_fun hS_meas fun p hp ↦ ?_
    by_cases hmem : Φ p ∈ E <;> simp [hmem, hpdf_eq p hp]
  rw [h1, ← lintegral_map (hden_meas.indicator hE) hphi_meas,
    map_symPhi_restrict_posDefCone_prod hα.le hβ.le]

/-- Direct preservation of independent `MGIG` distributions under `symPhi α β`.

If `α > 0`, `β > 0`, `a, b ∈ posDefCone r`, `X` and `Y` are independent with laws
`mgigMeasure lam (α • a) b` and `mgigMeasure lam (β • b) a`, and
`U ω = (symPhi α β (X ω) (Y ω)).1`, `V ω = (symPhi α β (X ω) (Y ω)).2`,
then `U` and `V` are independent with laws `mgigMeasure lam (α • b) a` and
`mgigMeasure lam (β • a) b`. -/
theorem direc_mgig {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℕ} {α β : ℝ} {lam : ℝ} {a b : SymMat r}
    (ha : a ∈ posDefCone r) (hb : b ∈ posDefCone r) (hα : 0 < α) (hβ : 0 < β)
    {X Y U V : Ω → SymMat r} (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hU_def : U = fun ω ↦ (symPhi α β (X ω) (Y ω)).1)
    (hV_def : V = fun ω ↦ (symPhi α β (X ω) (Y ω)).2)
    (hXY_indep : ProbabilityTheory.IndepFun X Y P)
    (hX_law : P.map X = mgigMeasure lam (α • (a : Matrix (Fin r) (Fin r) ℝ)) b)
    (hY_law : P.map Y = mgigMeasure lam (β • (b : Matrix (Fin r) (Fin r) ℝ)) a) :
    ProbabilityTheory.IndepFun U V P ∧
      P.map U = mgigMeasure lam (α • (b : Matrix (Fin r) (Fin r) ℝ)) a ∧
      P.map V = mgigMeasure lam (β • (a : Matrix (Fin r) (Fin r) ℝ)) b := by
  have ha' : (a : Matrix (Fin r) (Fin r) ℝ).PosDef := mem_posDefCone_iff.mp ha
  have hb' : (b : Matrix (Fin r) (Fin r) ℝ).PosDef := mem_posDefCone_iff.mp hb
  have hP_prob : IsProbabilityMeasure P := ⟨by
    have h1 := isProbabilityMeasure_mgigMeasure lam (ha'.smul hα) hb'
    have huniv := congrArg (· Set.univ) hX_law
    rw [Measure.map_apply hX_meas MeasurableSet.univ, Set.preimage_univ] at huniv
    exact huniv.trans h1.measure_univ⟩
  let _ : IsProbabilityMeasure (mgigMeasure lam (α • (b : Matrix (Fin r) (Fin r) ℝ)) a) :=
    isProbabilityMeasure_mgigMeasure lam (hb'.smul hα) ha'
  let _ : IsProbabilityMeasure (mgigMeasure lam (β • (a : Matrix (Fin r) (Fin r) ℝ)) b) :=
    isProbabilityMeasure_mgigMeasure lam (ha'.smul hβ) hb'
  have hUV_eq : (fun ω ↦ (U ω, V ω)) =
      (fun p : SymMat r × SymMat r ↦ symPhi α β p.1 p.2) ∘ fun ω ↦ (X ω, Y ω) :=
    funext fun ω ↦ Prod.ext (congrFun hU_def ω) (congrFun hV_def ω)
  have hUV_pair_meas : Measurable (fun ω ↦ (U ω, V ω)) := by
    rw [show (fun ω ↦ (U ω, V ω)) = fun ω ↦ symPhi α β (X ω) (Y ω) from hUV_eq]
    exact measurable_symPhi_comp α β hX_meas hY_meas
  have hU_meas : Measurable U := measurable_fst.comp hUV_pair_meas
  have hV_meas : Measurable V := measurable_snd.comp hUV_pair_meas
  have hXY_prod : P.map (fun ω ↦ (X ω, Y ω)) =
      (mgigMeasure lam (α • (a : Matrix (Fin r) (Fin r) ℝ)) b).prod
        (mgigMeasure lam (β • (b : Matrix (Fin r) (Fin r) ℝ)) a) := by
    rw [hXY_indep.map_prod_eq_prod_map_map hX_meas.aemeasurable hY_meas.aemeasurable,
      hX_law, hY_law]
  have hUV_prod : P.map (fun ω ↦ (U ω, V ω)) =
      (mgigMeasure lam (α • (b : Matrix (Fin r) (Fin r) ℝ)) a).prod
        (mgigMeasure lam (β • (a : Matrix (Fin r) (Fin r) ℝ)) b) := by
    rw [hUV_eq, ← Measure.map_map (measurable_symPhi α β) (hX_meas.prodMk hY_meas), hXY_prod,
      map_symPhi_mgigMeasure_prod lam ha hb hα hβ]
  have hU_law : P.map U = mgigMeasure lam (α • (b : Matrix (Fin r) (Fin r) ℝ)) a := by
    rw [show U = Prod.fst ∘ fun ω ↦ (U ω, V ω) from rfl,
      ← Measure.map_map measurable_fst hUV_pair_meas, hUV_prod,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hV_law : P.map V = mgigMeasure lam (β • (a : Matrix (Fin r) (Fin r) ℝ)) b := by
    rw [show V = Prod.snd ∘ fun ω ↦ (U ω, V ω) from rfl,
      ← Measure.map_map measurable_snd hUV_pair_meas, hUV_prod,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hUV_indep : ProbabilityTheory.IndepFun U V P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hU_meas.aemeasurable hV_meas.aemeasurable,
      hU_law, hV_law]
    exact hUV_prod
  exact ⟨hUV_indep, hU_law, hV_law⟩

end DirectProperty

/-! ### Equivalence of Theorem 1.2 and Theorem 2.1 -/

section CharacterizationEquivalence

/-- Law equivalence under `TauCeti.symmetricInv` for cone-valued random symmetric matrices:
`Z ~ MGIG(lam, c, d)` iff `TauCeti.symmetricInv ∘ Z ~ MGIG(-lam, d, c)`. -/
theorem map_symmetricInv_comp_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℕ} (lam : ℝ) (c d : Matrix (Fin r) (Fin r) ℝ)
    {Z : Ω → SymMat r} (hZ_meas : Measurable Z)
    (hZ_pos : ∀ᵐ ω ∂P, Z ω ∈ posDefCone r) :
    P.map Z = mgigMeasure lam c d ↔
      P.map (TauCeti.symmetricInv ∘ Z) = mgigMeasure (-lam) d c := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← Measure.map_map TauCeti.measurable_symmetricInv hZ_meas, h,
      map_symmetricInv_mgigMeasure]
  · have hinvol : TauCeti.symmetricInv ∘ (TauCeti.symmetricInv ∘ Z) =ᵐ[P] Z :=
      hZ_pos.mono fun ω hω ↦ TauCeti.symmetricInv_symmetricInv hω.det_pos.ne'
    rw [← Measure.map_congr hinvol,
      ← Measure.map_map TauCeti.measurable_symmetricInv
        (TauCeti.measurable_symmetricInv.comp hZ_meas),
      h, map_symmetricInv_mgigMeasure, neg_neg]

/-- Independence equivalence under `TauCeti.symmetricInv` on the second variable:
`IndepFun X Z P ↔ IndepFun X (TauCeti.symmetricInv ∘ Z) P`. -/
theorem indepFun_comp_symmetricInv_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℕ} {X Z : Ω → SymMat r}
    (hZ_pos : ∀ᵐ ω ∂P, Z ω ∈ posDefCone r) :
    ProbabilityTheory.IndepFun X Z P ↔
      ProbabilityTheory.IndepFun X (TauCeti.symmetricInv ∘ Z) P := by
  refine ⟨fun h ↦ h.comp measurable_id TauCeti.measurable_symmetricInv, fun h ↦ ?_⟩
  have hinvol : TauCeti.symmetricInv ∘ (TauCeti.symmetricInv ∘ Z) =ᵐ[P] Z :=
    hZ_pos.mono fun ω hω ↦ TauCeti.symmetricInv_symmetricInv hω.det_pos.ne'
  exact (h.comp measurable_id TauCeti.measurable_symmetricInv).congr EventuallyEq.rfl hinvol

/-- Equivalence between the `symPhi` and `symPsi` `MGIG` characterizations: for cone-valued
`X, Y`, `(U, V) = symPhi α β (X, Y)` (`0 ≤ α, 0 ≤ β`), `Y' = symmetricInv ∘ Y`, and
`V' = symmetricInv ∘ V`, `(U, V') = symPsi α β (X, Y')`, independence transfers, and the four
`MGIG` law identities for `(X, Y, U, V)` are equivalent to those for `(X, Y', U, V')`. -/
theorem chara_iff_charac {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {X Y U V Y' V' : Ω → SymMat r} (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_pos : ∀ᵐ ω ∂P, X ω ∈ posDefCone r) (hY_pos : ∀ᵐ ω ∂P, Y ω ∈ posDefCone r)
    (hU_def : U = fun ω ↦ (symPhi α β (X ω) (Y ω)).1)
    (hV_def : V = fun ω ↦ (symPhi α β (X ω) (Y ω)).2)
    (hY'_def : Y' = TauCeti.symmetricInv ∘ Y) (hV'_def : V' = TauCeti.symmetricInv ∘ V) :
    (∀ᵐ ω ∂P, (U ω, V' ω) = symPsi α β (X ω) (Y' ω)) ∧
    (ProbabilityTheory.IndepFun X Y P ↔ ProbabilityTheory.IndepFun X Y' P) ∧
    (ProbabilityTheory.IndepFun U V P ↔ ProbabilityTheory.IndepFun U V' P) ∧
    ∀ (lam : ℝ) (a b : Matrix (Fin r) (Fin r) ℝ),
      (P.map X = mgigMeasure lam (α • a) b ∧ P.map Y = mgigMeasure lam (β • b) a ∧
        P.map U = mgigMeasure lam (α • b) a ∧ P.map V = mgigMeasure lam (β • a) b) ↔
      (P.map X = mgigMeasure lam (α • a) b ∧ P.map Y' = mgigMeasure (-lam) a (β • b) ∧
        P.map U = mgigMeasure lam (α • b) a ∧ P.map V' = mgigMeasure (-lam) b (β • a)) := by
  have hV_meas : Measurable V := by
    rw [hV_def]; exact measurable_snd.comp (measurable_symPhi_comp α β hX_meas hY_meas)
  have hV_pos : ∀ᵐ ω ∂P, V ω ∈ posDefCone r := by
    filter_upwards [hX_pos, hY_pos] with ω hx hy
    rw [hV_def]; exact (symPhi_mem_posDefCone hx hy hα hβ).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hX_pos, hY_pos] with ω hx hy
    have hconj := symPhi_eq_conj_symPsi hx hy hα hβ
    have hyinv : TauCeti.symmetricInv (Y ω) ∈ posDefCone r := by
      rw [mem_posDefCone_iff, TauCeti.coe_symmetricInv]; exact hy.inv
    have hpsi := symPsi_mem_posDefCone hx hyinv hα hβ
    rw [hU_def, hV'_def, Function.comp_apply, hV_def, hY'_def, Function.comp_apply]; dsimp only
    refine Prod.ext (congrArg (·.1) hconj) ?_
    rw [congrArg (·.2) hconj, symTheta_def]
    exact TauCeti.symmetricInv_symmetricInv hpsi.2.det_pos.ne'
  · rw [hY'_def]; exact indepFun_comp_symmetricInv_iff hY_pos
  · rw [hV'_def]; exact indepFun_comp_symmetricInv_iff hV_pos
  · intro lam a b
    rw [hY'_def, hV'_def, map_symmetricInv_comp_iff lam (β • b) a hY_meas hY_pos,
      map_symmetricInv_comp_iff lam (β • a) b hV_meas hV_pos]

end CharacterizationEquivalence

/-! ### Log-Density Functional Equations `\eqref{gs}`, `\eqref{HYPST}`, `\eqref{HYPSTR}` -/

section FunctionalEquations

/-- Logarithmic density `g(x) = Real.log (f x)` on symmetric matrices. -/
@[expose] def logDensityG1 {r : ℕ} (f : SymMat r → ℝ) (x : SymMat r) : ℝ := Real.log (f x)

/-- Shifted logarithmic density `g(x) = log f(x) + (r + 1) log det x` for `Y` and `V`. -/
@[expose] def logDensityG2 (r : ℕ) (f : SymMat r → ℝ) (x : SymMat r) : ℝ :=
  Real.log (f x) + ((r : ℝ) + 1) * Real.log (x : Matrix (Fin r) (Fin r) ℝ).det

/-- Definitional unfolding of `logDensityG1`. -/
theorem logDensityG1_def {r : ℕ} (f : SymMat r → ℝ) (x : SymMat r) :
    logDensityG1 f x = Real.log (f x) := rfl

/-- Definitional unfolding of `logDensityG2`. -/
theorem logDensityG2_def (r : ℕ) (f : SymMat r → ℝ) (x : SymMat r) :
    logDensityG2 r f x =
      Real.log (f x) + ((r : ℝ) + 1) * Real.log (x : Matrix (Fin r) (Fin r) ℝ).det := rfl

private lemma map_symPsi_withDensity_cone {r : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {fX fY : SymMat r → ℝ}
    (hfX_cont : ContinuousOn fX (posDefCone r)) (hfY_cont : ContinuousOn fY (posDefCone r))
    (hfX_pos : ∀ x ∈ posDefCone r, 0 < fX x) (hfY_pos : ∀ y ∈ posDefCone r, 0 < fY y) :
    ((((TauCeti.symmetricLebesgue r).prod (TauCeti.symmetricLebesgue r)).restrict
      (posDefCone r ×ˢ posDefCone r)).withDensity
        (fun p : SymMat r × SymMat r ↦ ENNReal.ofReal (fX p.1 * fY p.2))).map
      (fun p : SymMat r × SymMat r ↦ symPsi α β p.1 p.2) =
    (((TauCeti.symmetricLebesgue r).prod (TauCeti.symmetricLebesgue r)).restrict
      (posDefCone r ×ˢ posDefCone r)).withDensity
        (fun q : SymMat r × SymMat r ↦ ENNReal.ofReal
          (fX (symPsi α β q.1 q.2).1 * fY (symPsi α β q.1 q.2).2 *
            |(fderiv ℝ (fun z : SymMat r × SymMat r ↦ symPsi α β z.1 z.2) q).det|)) := by
  classical
  set Λ := (TauCeti.symmetricLebesgue r).prod (TauCeti.symmetricLebesgue r)
  set S : Set (SymMat r × SymMat r) := posDefCone r ×ˢ posDefCone r
  set Ψ : SymMat r × SymMat r → SymMat r × SymMat r := fun p ↦ symPsi α β p.1 p.2
  have hS_open : IsOpen S := (TauCeti.isOpen_posDefMatrix r).prod (TauCeti.isOpen_posDefMatrix r)
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  have hcone_meas : MeasurableSet (posDefCone r) := TauCeti.measurableSet_posDefMatrix r
  have hbij : Set.BijOn Ψ S S :=
    Set.InvOn.bijOn
      ⟨fun p hp ↦ symPsi_involutive hp.1 hp.2 hα hβ,
       fun p hp ↦ symPsi_involutive hp.1 hp.2 hα hβ⟩
      (fun p hp ↦ symPsi_mem_posDefCone hp.1 hp.2 hα hβ)
      (fun p hp ↦ symPsi_mem_posDefCone hp.1 hp.2 hα hβ)
  have hderiv : ∀ p ∈ S, HasFDerivWithinAt Ψ (fderiv ℝ Ψ p) S p := fun p hp ↦
    (((contDiffOn_symPsi (r := r) hα).differentiableOn (by norm_num)).differentiableAt
      (hS_open.mem_nhds hp)).hasFDerivAt.hasFDerivWithinAt
  have hjac := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar Λ
    hS_meas.nullMeasurableSet hderiv hbij.injOn
  rw [hbij.image_eq] at hjac
  have hpsi_meas : Measurable Ψ := measurable_symPsi (r := r) α β
  let J : SymMat r × SymMat r → ℝ := fun q ↦ |(fderiv ℝ Ψ q).det|
  have hJ_meas : Measurable (S.piecewise J 0) :=
    (continuousOn_abs_det_fderiv_symPsi hα).measurable_piecewise
      continuous_zero.continuousOn hS_meas
  let rhsPiece : SymMat r × SymMat r → ℝ := fun q ↦
    (posDefCone r).piecewise fX 0 (Ψ q).1 * (posDefCone r).piecewise fY 0 (Ψ q).2 *
      S.piecewise J 0 q
  have hrhs_meas : Measurable rhsPiece :=
    (((hfX_cont.measurable_piecewise continuous_zero.continuousOn hcone_meas).comp
      (measurable_fst.comp hpsi_meas)).mul
      ((hfY_cont.measurable_piecewise continuous_zero.continuousOn hcone_meas).comp
      (measurable_snd.comp hpsi_meas))).mul hJ_meas
  have hrhs_on_S : ∀ q ∈ S, rhsPiece q = fX (Ψ q).1 * fY (Ψ q).2 * J q := by
    intro q hq
    have hψq := symPsi_mem_posDefCone hq.1 hq.2 hα hβ
    dsimp only [rhsPiece]
    rw [Set.piecewise_eq_of_mem _ _ _ hψq.1, Set.piecewise_eq_of_mem _ _ _ hψq.2,
      Set.piecewise_eq_of_mem _ _ _ hq]
  have hjac_piece :
      ((Λ.restrict S).withDensity (fun x ↦ ENNReal.ofReal (S.piecewise J 0 x))).map Ψ =
        Λ.restrict S := by
    have hcongr :
        (Λ.restrict S).withDensity (fun x ↦ ENNReal.ofReal (S.piecewise J 0 x)) =
          (Λ.restrict S).withDensity (fun x ↦ ENNReal.ofReal (J x)) := by
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_mem hS_meas] with q hq
      rw [Set.piecewise_eq_of_mem _ _ _ hq]
    rw [hcongr]; exact hjac
  have hpush_piece :
      ((Λ.restrict S).withDensity (fun p ↦ ENNReal.ofReal (fX p.1 * fY p.2))).map Ψ =
      (Λ.restrict S).withDensity (fun q ↦ ENNReal.ofReal (rhsPiece q)) := by
    refine Measure.ext fun E hE ↦ ?_
    rw [Measure.map_apply hpsi_meas hE, withDensity_apply _ (hpsi_meas hE), withDensity_apply _ hE,
      ← lintegral_indicator (hpsi_meas hE), ← lintegral_indicator hE]
    have h1 :
        ∫⁻ p in S, Set.indicator (Ψ ⁻¹' E) (fun p ↦ ENNReal.ofReal (fX p.1 * fY p.2)) p ∂Λ =
        ∫⁻ p in S,
          ((fun x ↦ ENNReal.ofReal (S.piecewise J 0 x)) *
            (Set.indicator E (fun q ↦ ENNReal.ofReal (rhsPiece q)) ∘ Ψ)) p ∂Λ := by
      refine setLIntegral_congr_fun hS_meas fun p hp ↦ ?_
      dsimp only [Pi.mul_apply, Function.comp_apply]
      rw [Set.piecewise_eq_of_mem _ _ _ hp]
      by_cases hmem : Ψ p ∈ E
      · have hinv : Ψ (Ψ p) = p := symPsi_involutive hp.1 hp.2 hα hβ
        have hψp := symPsi_mem_posDefCone hp.1 hp.2 hα hβ
        have hJp : J p =
            (((Ψ p).2 : Matrix (Fin r) (Fin r) ℝ).det /
              (p.2 : Matrix (Fin r) (Fin r) ℝ).det) ^ (r + 1) := abs_det_fderiv_symPsi hp hα hβ
        have hJψp : J (Ψ p) =
            ((p.2 : Matrix (Fin r) (Fin r) ℝ).det /
              ((Ψ p).2 : Matrix (Fin r) (Fin r) ℝ).det) ^ (r + 1) := by
          have := abs_det_fderiv_symPsi hψp hα hβ
          simpa [J, Ψ, hinv] using this
        have hJ_prod : J (Ψ p) * J p = 1 := by
          rw [hJψp, hJp, ← mul_pow, div_mul_div_cancel₀ hψp.2.det_pos.ne',
            div_self hp.2.det_pos.ne', one_pow]
        have hrhs_nn : 0 ≤ rhsPiece (Ψ p) := by
          rw [hrhs_on_S _ hψp, hinv]
          exact mul_nonneg (mul_nonneg (hfX_pos _ hp.1).le (hfY_pos _ hp.2).le) (abs_nonneg _)
        simp only [Set.mem_preimage, hmem, Set.indicator_of_mem]
        rw [mul_comm (ENNReal.ofReal (J p)), ← ENNReal.ofReal_mul hrhs_nn,
          hrhs_on_S _ hψp, mul_assoc, hJ_prod, mul_one, hinv]
      · simp [hmem]
    have hE_ind_meas : Measurable (Set.indicator E (fun q ↦ ENNReal.ofReal (rhsPiece q))) :=
      (hrhs_meas.ennreal_ofReal).indicator hE
    rw [h1, ← lintegral_withDensity_eq_lintegral_mul (Λ.restrict S) hJ_meas.ennreal_ofReal
      (hE_ind_meas.comp hpsi_meas)]
    change ∫⁻ p, Set.indicator E (fun q ↦ ENNReal.ofReal (rhsPiece q)) (Ψ p)
        ∂((Λ.restrict S).withDensity (fun x ↦ ENNReal.ofReal (S.piecewise J 0 x))) =
      ∫⁻ q, Set.indicator E (fun q ↦ ENNReal.ofReal (rhsPiece q)) q ∂(Λ.restrict S)
    rw [← lintegral_map hE_ind_meas hpsi_meas, hjac_piece]
  rw [hpush_piece]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem hS_meas] with q hq
  rw [hrhs_on_S q hq]

/-- Pointwise density identity for `(U, V) = symPsi α β (X, Y)` on `posDefCone r ×ˢ posDefCone r`:
if `fX, fY, fU, fV` are continuous and strictly positive on `posDefCone r` and `symPsi α β`
pushes forward the product density `fX x * fY y` to `fU u * fV v` with respect to
`μ = (TauCeti.symmetricLebesgue r).restrict (posDefCone r)`, then
`fU u * fV v * (det v / det y) ^ (r + 1) = fX x * fY y` everywhere on
`posDefCone r ×ˢ posDefCone r`. -/
theorem density_eq_of_map_symPsi {r : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {μ : Measure (SymMat r)} (hμ : μ = (TauCeti.symmetricLebesgue r).restrict (posDefCone r))
    {fX fY fU fV : SymMat r → ℝ}
    (hfX_cont : ContinuousOn fX (posDefCone r)) (hfY_cont : ContinuousOn fY (posDefCone r))
    (hfU_cont : ContinuousOn fU (posDefCone r)) (hfV_cont : ContinuousOn fV (posDefCone r))
    (hfX_pos : ∀ x ∈ posDefCone r, 0 < fX x) (hfY_pos : ∀ y ∈ posDefCone r, 0 < fY y)
    (hfU_pos : ∀ u ∈ posDefCone r, 0 < fU u) (hfV_pos : ∀ v ∈ posDefCone r, 0 < fV v)
    (hpush :
      ((μ.prod μ).withDensity (fun p : SymMat r × SymMat r ↦ ENNReal.ofReal (fX p.1 * fY p.2))).map
        (fun p : SymMat r × SymMat r ↦ symPsi α β p.1 p.2) =
      (μ.prod μ).withDensity (fun q : SymMat r × SymMat r ↦ ENNReal.ofReal (fU q.1 * fV q.2))) :
    ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
      fU (symPsi α β x y).1 * fV (symPsi α β x y).2 *
        (((symPsi α β x y).2 : Matrix (Fin r) (Fin r) ℝ).det /
          (y : Matrix (Fin r) (Fin r) ℝ).det) ^ (r + 1) = fX x * fY y := by
  subst hμ
  set Λ := (TauCeti.symmetricLebesgue r).prod (TauCeti.symmetricLebesgue r)
  set S : Set (SymMat r × SymMat r) := posDefCone r ×ˢ posDefCone r
  set Ψ : SymMat r × SymMat r → SymMat r × SymMat r := fun p ↦ symPsi α β p.1 p.2
  have hS_open : IsOpen S := (TauCeti.isOpen_posDefMatrix r).prod (TauCeti.isOpen_posDefMatrix r)
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  have hwd_eq :
      (Λ.restrict S).withDensity (fun q : SymMat r × SymMat r ↦ ENNReal.ofReal
        (fX (Ψ q).1 * fY (Ψ q).2 * |(fderiv ℝ Ψ q).det|)) =
      (Λ.restrict S).withDensity
        (fun q : SymMat r × SymMat r ↦ ENNReal.ofReal (fU q.1 * fV q.2)) := by
    rw [← map_symPsi_withDensity_cone hα hβ hfX_cont hfY_cont hfX_pos hfY_pos,
      ← Measure.prod_restrict, hpush, Measure.prod_restrict]
  have hlhs_cont : ContinuousOn
      (fun q : SymMat r × SymMat r ↦ fX (Ψ q).1 * fY (Ψ q).2 * |(fderiv ℝ Ψ q).det|) S := by
    have hpsi_cont := (contDiffOn_symPsi (r := r) (β := β) hα).continuousOn
    exact ((hfX_cont.comp (continuous_fst.comp_continuousOn hpsi_cont)
        fun _ hq ↦ (symPsi_mem_posDefCone hq.1 hq.2 hα hβ).1).mul
      (hfY_cont.comp (continuous_snd.comp_continuousOn hpsi_cont)
        fun _ hq ↦ (symPsi_mem_posDefCone hq.1 hq.2 hα hβ).2)).mul
      (continuousOn_abs_det_fderiv_symPsi hα)
  have hrhs_cont : ContinuousOn (fun q : SymMat r × SymMat r ↦ fU q.1 * fV q.2) S :=
    (hfU_cont.comp (continuous_fst.continuousOn (s := S)) fun _ hq ↦ hq.1).mul
      (hfV_cont.comp (continuous_snd.continuousOn (s := S)) fun _ hq ↦ hq.2)
  have hae_enn := (withDensity_eq_iff_of_sigmaFinite
    (hlhs_cont.aemeasurable hS_meas).ennreal_ofReal
    (hrhs_cont.aemeasurable hS_meas).ennreal_ofReal).mp hwd_eq
  have hae_real :
      (fun q ↦ fX (Ψ q).1 * fY (Ψ q).2 * |(fderiv ℝ Ψ q).det|) =ᵐ[Λ.restrict S]
        (fun q ↦ fU q.1 * fV q.2) := by
    filter_upwards [hae_enn, ae_restrict_mem hS_meas] with q hq hqS
    have hψq := symPsi_mem_posDefCone hqS.1 hqS.2 hα hβ
    exact (ENNReal.ofReal_eq_ofReal_iff
      (mul_nonneg (mul_nonneg (hfX_pos _ hψq.1).le (hfY_pos _ hψq.2).le) (abs_nonneg _))
      (mul_nonneg (hfU_pos _ hqS.1).le (hfV_pos _ hqS.2).le)).mp hq
  have heq_on := MeasureTheory.Measure.eqOn_open_of_ae_eq hae_real hS_open hlhs_cont hrhs_cont
  intro x hx y hy
  have hψp := symPsi_mem_posDefCone hx hy hα hβ
  have heval := heq_on hψp
  dsimp only at heval
  have hinv : Ψ (Ψ (x, y)) = (x, y) := symPsi_involutive hx hy hα hβ
  have hJψ : |(fderiv ℝ Ψ (Ψ (x, y))).det| =
      ((y : Matrix (Fin r) (Fin r) ℝ).det /
        ((Ψ (x, y)).2 : Matrix (Fin r) (Fin r) ℝ).det) ^ (r + 1) := by
    have := abs_det_fderiv_symPsi hψp hα hβ
    simpa [Ψ, hinv] using this
  rw [hinv, hJψ] at heval
  calc
    fU (symPsi α β x y).1 * fV (symPsi α β x y).2 *
        (((symPsi α β x y).2 : Matrix (Fin r) (Fin r) ℝ).det /
          (y : Matrix (Fin r) (Fin r) ℝ).det) ^ (r + 1)
        = (fX x * fY y *
            ((y : Matrix (Fin r) (Fin r) ℝ).det /
              ((symPsi α β x y).2 : Matrix (Fin r) (Fin r) ℝ).det) ^ (r + 1)) *
          (((symPsi α β x y).2 : Matrix (Fin r) (Fin r) ℝ).det /
            (y : Matrix (Fin r) (Fin r) ℝ).det) ^ (r + 1) := by rw [← heval]
    _ = fX x * fY y *
          (((y : Matrix (Fin r) (Fin r) ℝ).det /
              ((symPsi α β x y).2 : Matrix (Fin r) (Fin r) ℝ).det) *
            (((symPsi α β x y).2 : Matrix (Fin r) (Fin r) ℝ).det /
              (y : Matrix (Fin r) (Fin r) ℝ).det)) ^ (r + 1) := by rw [mul_assoc, ← mul_pow]
    _ = fX x * fY y := by
          rw [div_mul_div_cancel₀ hψp.2.det_pos.ne', div_self hy.det_pos.ne', one_pow, mul_one]

/-- Log-density functional equation on `posDefCone r`: for all `x, y ∈ posDefCone r`,
`logDensityG1 fU (symPsi α β x y).1 + logDensityG2 r fV (symPsi α β x y).2 =
logDensityG1 fX x + logDensityG2 r fY y`. -/
theorem log_density_functional_eq {r : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {μ : Measure (SymMat r)} (hμ : μ = (TauCeti.symmetricLebesgue r).restrict (posDefCone r))
    {fX fY fU fV : SymMat r → ℝ}
    (hfX_cont : ContinuousOn fX (posDefCone r)) (hfY_cont : ContinuousOn fY (posDefCone r))
    (hfU_cont : ContinuousOn fU (posDefCone r)) (hfV_cont : ContinuousOn fV (posDefCone r))
    (hfX_pos : ∀ x ∈ posDefCone r, 0 < fX x) (hfY_pos : ∀ y ∈ posDefCone r, 0 < fY y)
    (hfU_pos : ∀ u ∈ posDefCone r, 0 < fU u) (hfV_pos : ∀ v ∈ posDefCone r, 0 < fV v)
    (hpush :
      ((μ.prod μ).withDensity (fun p : SymMat r × SymMat r ↦ ENNReal.ofReal (fX p.1 * fY p.2))).map
        (fun p : SymMat r × SymMat r ↦ symPsi α β p.1 p.2) =
      (μ.prod μ).withDensity (fun q : SymMat r × SymMat r ↦ ENNReal.ofReal (fU q.1 * fV q.2))) :
    ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
      logDensityG1 fU (symPsi α β x y).1 + logDensityG2 r fV (symPsi α β x y).2 =
        logDensityG1 fX x + logDensityG2 r fY y := by
  intro x hx y hy
  have hψ := symPsi_mem_posDefCone hx hy hα hβ
  have hlog := congrArg Real.log (density_eq_of_map_symPsi hα hβ hμ hfX_cont hfY_cont
    hfU_cont hfV_cont hfX_pos hfY_pos hfU_pos hfV_pos hpush x hx y hy)
  have hdv_pos : 0 < ((symPsi α β x y).2 : Matrix (Fin r) (Fin r) ℝ).det := hψ.2.det_pos
  have hdy_pos : 0 < (y : Matrix (Fin r) (Fin r) ℝ).det := hy.det_pos
  have hratio_pos : 0 <
      (((symPsi α β x y).2 : Matrix (Fin r) (Fin r) ℝ).det /
        (y : Matrix (Fin r) (Fin r) ℝ).det) ^ (r + 1) := pow_pos (div_pos hdv_pos hdy_pos) _
  rw [Real.log_mul (mul_pos (hfU_pos _ hψ.1) (hfV_pos _ hψ.2)).ne' hratio_pos.ne',
    Real.log_mul (hfU_pos _ hψ.1).ne' (hfV_pos _ hψ.2).ne',
    Real.log_pow, Real.log_div hdv_pos.ne' hdy_pos.ne',
    Real.log_mul (hfX_pos _ hx).ne' (hfY_pos _ hy).ne'] at hlog
  simp only [logDensityG1_def, logDensityG2_def, Nat.cast_add, Nat.cast_one] at hlog ⊢
  linarith

private lemma prod_withDensity_ofReal_cone {r : ℕ} {f g : SymMat r → ℝ}
    (hf_cont : ContinuousOn f (posDefCone r)) (hg_cont : ContinuousOn g (posDefCone r))
    (hf_pos : ∀ x ∈ posDefCone r, 0 < f x) :
    (((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).withDensity
        (fun x ↦ ENNReal.ofReal (f x))).prod
      (((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).withDensity
        (fun y ↦ ENNReal.ofReal (g y))) =
    (((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).prod
      ((TauCeti.symmetricLebesgue r).restrict (posDefCone r))).withDensity
        (fun p : SymMat r × SymMat r ↦ ENNReal.ofReal (f p.1 * g p.2)) := by
  have hcone_meas : MeasurableSet (posDefCone r) := TauCeti.measurableSet_posDefMatrix r
  rw [prod_withDensity₀ ((hf_cont.aemeasurable hcone_meas).ennreal_ofReal)
    ((hg_cont.aemeasurable hcone_meas).ennreal_ofReal)]
  refine withDensity_congr_ae ?_
  have hprod_mem : ∀ᵐ p ∂(((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).prod
      ((TauCeti.symmetricLebesgue r).restrict (posDefCone r))),
      p ∈ posDefCone r ×ˢ posDefCone r := by
    rw [Measure.prod_restrict]; exact ae_restrict_mem (hcone_meas.prod hcone_meas)
  filter_upwards [hprod_mem] with p hp
  exact (ENNReal.ofReal_mul (hf_pos _ hp.1).le).symm

/-- Random-variable log-density functional equation: if `X, Y` are independent with densities
`fX, fY` supported on `posDefCone r`, and `(U, V) = symPsi α β (X, Y)` has independent components
with densities `fU, fV` supported on `posDefCone r`, then
`logDensityG1 fU u + logDensityG2 r fV v = logDensityG1 fX x + logDensityG2 r fY y` on
`posDefCone r ×ˢ posDefCone r`. -/
theorem log_density_functional_eq_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {μ : Measure (SymMat r)} (hμ : μ = (TauCeti.symmetricLebesgue r).restrict (posDefCone r))
    {X Y U V : Ω → SymMat r} (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hU_def : U = fun ω ↦ (symPsi α β (X ω) (Y ω)).1)
    (hV_def : V = fun ω ↦ (symPsi α β (X ω) (Y ω)).2)
    {fX fY fU fV : SymMat r → ℝ}
    (hfX_cont : ContinuousOn fX (posDefCone r)) (hfY_cont : ContinuousOn fY (posDefCone r))
    (hfU_cont : ContinuousOn fU (posDefCone r)) (hfV_cont : ContinuousOn fV (posDefCone r))
    (hfX_pos : ∀ x ∈ posDefCone r, 0 < fX x) (hfY_pos : ∀ y ∈ posDefCone r, 0 < fY y)
    (hfU_pos : ∀ u ∈ posDefCone r, 0 < fU u) (hfV_pos : ∀ v ∈ posDefCone r, 0 < fV v)
    (hXY_indep : ProbabilityTheory.IndepFun X Y P)
    (hX_law : P.map X = μ.withDensity (fun x ↦ ENNReal.ofReal (fX x)))
    (hY_law : P.map Y = μ.withDensity (fun y ↦ ENNReal.ofReal (fY y)))
    (hUV_indep : ProbabilityTheory.IndepFun U V P)
    (hU_law : P.map U = μ.withDensity (fun u ↦ ENNReal.ofReal (fU u)))
    (hV_law : P.map V = μ.withDensity (fun v ↦ ENNReal.ofReal (fV v))) :
    ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
      logDensityG1 fU (symPsi α β x y).1 + logDensityG2 r fV (symPsi α β x y).2 =
        logDensityG1 fX x + logDensityG2 r fY y := by
  subst hμ
  have hUV_eq : (fun ω ↦ (U ω, V ω)) = (fun p : SymMat r × SymMat r ↦ symPsi α β p.1 p.2) ∘
      fun ω ↦ (X ω, Y ω) :=
    funext fun ω ↦ Prod.ext (congrFun hU_def ω) (congrFun hV_def ω)
  have hUV_pair_meas : Measurable (fun ω ↦ (U ω, V ω)) := by
    rw [show (fun ω ↦ (U ω, V ω)) = fun ω ↦ symPsi α β (X ω) (Y ω) from hUV_eq]
    exact measurable_symPsi_comp α β hX_meas hY_meas
  have hU_meas : Measurable U := measurable_fst.comp hUV_pair_meas
  have hV_meas : Measurable V := measurable_snd.comp hUV_pair_meas
  have hXY_prod : P.map (fun ω ↦ (X ω, Y ω)) =
      (((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).prod
        ((TauCeti.symmetricLebesgue r).restrict (posDefCone r))).withDensity
          (fun p : SymMat r × SymMat r ↦ ENNReal.ofReal (fX p.1 * fY p.2)) := by
    rw [hXY_indep.map_prod_eq_prod_map_map hX_meas.aemeasurable hY_meas.aemeasurable,
      hX_law, hY_law, prod_withDensity_ofReal_cone hfX_cont hfY_cont hfX_pos]
  have hUV_prod : P.map (fun ω ↦ (U ω, V ω)) =
      (((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).prod
        ((TauCeti.symmetricLebesgue r).restrict (posDefCone r))).withDensity
          (fun q : SymMat r × SymMat r ↦ ENNReal.ofReal (fU q.1 * fV q.2)) := by
    rw [hUV_indep.map_prod_eq_prod_map_map hU_meas.aemeasurable hV_meas.aemeasurable,
      hU_law, hV_law, prod_withDensity_ofReal_cone hfU_cont hfV_cont hfU_pos]
  refine log_density_functional_eq hα hβ rfl hfX_cont hfY_cont hfU_cont hfV_cont
    hfX_pos hfY_pos hfU_pos hfV_pos ?_
  rw [← hXY_prod, Measure.map_map (measurable_symPsi α β) (hX_meas.prodMk hY_meas), ← hUV_eq]
  exact hUV_prod

/-- Radial section `ρ ↦ g (ρ • w)` along the ray through `w`. -/
@[expose] def radialSectionDirect {r : ℕ} (g : SymMat r → ℝ) (w : SymMat r) (ρ : ℝ) : ℝ := g (ρ • w)

/-- Inverse-ray radial section `ρ ↦ g (ρ • TauCeti.symmetricInv w)` along the ray through
`w⁻¹`. -/
@[expose] def radialSectionInv {r : ℕ} (g : SymMat r → ℝ) (w : SymMat r) (ρ : ℝ) : ℝ :=
  g (ρ • TauCeti.symmetricInv w)

/-- Definitional unfolding of `radialSectionDirect`. -/
theorem radialSectionDirect_def {r : ℕ} (g : SymMat r → ℝ) (w : SymMat r) (ρ : ℝ) :
    radialSectionDirect g w ρ = g (ρ • w) := rfl

/-- Definitional unfolding of `radialSectionInv`. -/
theorem radialSectionInv_def {r : ℕ} (g : SymMat r → ℝ) (w : SymMat r) (ρ : ℝ) :
    radialSectionInv g w ρ = g (ρ • TauCeti.symmetricInv w) := rfl

/-- Evaluation of `symPsi α β` along the diagonal ray `(σ • w, τ • w)` for `w ∈ posDefCone r`
and `σ, τ > 0`. -/
theorem symPsi_smul_diag {r : ℕ} {α β σ τ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hσ : 0 < σ) (hτ : 0 < τ) {w : SymMat r} (hw : w ∈ posDefCone r) :
    symPsi α β (σ • w) (τ • w) =
      (((τ + β * σ) / (τ * (τ + α * σ))) • TauCeti.symmetricInv w,
       ((τ + β * σ) / (σ * (τ + α * σ))) • TauCeti.symmetricInv w) := by
  have hw' : (w : Matrix (Fin r) (Fin r) ℝ).PosDef := mem_posDefCone_iff.mp hw
  have hσw : σ • w ∈ posDefCone r := mem_posDefCone_iff.mpr (hw'.smul hσ)
  have hτw : τ • w ∈ posDefCone r := mem_posDefCone_iff.mpr (hw'.smul hτ)
  have hdenα : τ + α * σ ≠ 0 := by positivity
  have hscale_inv (c : ℝ) (hc : c ≠ 0) :
      (c • (w : Matrix (Fin r) (Fin r) ℝ))⁻¹ = c⁻¹ • (w : Matrix (Fin r) (Fin r) ℝ)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul _ hw'.det_pos.ne'.isUnit]
  have hcomp (c : ℝ) (hc : c ≠ 0) :
      (α • ((σ • w : SymMat r) : Matrix (Fin r) (Fin r) ℝ) +
          ((τ • w : SymMat r) : Matrix (Fin r) (Fin r) ℝ))⁻¹ *
        (β • ((σ • w : SymMat r) : Matrix (Fin r) (Fin r) ℝ) +
          ((τ • w : SymMat r) : Matrix (Fin r) (Fin r) ℝ)) *
        ((c • w : SymMat r) : Matrix (Fin r) (Fin r) ℝ)⁻¹ =
      (((τ + β * σ) / (c * (τ + α * σ))) • TauCeti.symmetricInv w : Matrix (Fin r) (Fin r) ℝ) := by
    rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
      TauCeti.coe_symmetricInv, smul_smul, ← add_smul, add_comm (α * σ),
      smul_smul, ← add_smul, add_comm (β * σ),
      hscale_inv (τ + α * σ) hdenα, hscale_inv c hc]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [Matrix.nonsing_inv_mul _ hw'.det_pos.ne'.isUnit, one_mul]
    congr 1; field_simp [hdenα, hc]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [coe_symPsi_fst hσw hτw hα hβ, psiMap_fst]; exact hcomp τ hτ.ne'
  · rw [coe_symPsi_snd hσw hτw hα hβ, psiMap_snd]; exact hcomp σ hσ.ne'

/-- Radial log-density functional equation: for every `w ∈ posDefCone r`, the radial sections
`radialSectionInv gU w`, `radialSectionInv gV w`, `radialSectionDirect gX w`, and
`radialSectionDirect gY w` satisfy the univariate quadrirational log-density equation for all
`σ > 0`, `τ > 0`. -/
theorem radial_log_density_functional_eq {r : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {gU gV gX gY : SymMat r → ℝ}
    (hgs : ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
      gU (symPsi α β x y).1 + gV (symPsi α β x y).2 = gX x + gY y)
    {w : SymMat r} (hw : w ∈ posDefCone r) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    radialSectionInv gU w ((τ + β * σ) / (τ * (τ + α * σ))) +
      radialSectionInv gV w ((τ + β * σ) / (σ * (τ + α * σ))) =
    radialSectionDirect gX w σ + radialSectionDirect gY w τ := by
  have hw' : (w : Matrix (Fin r) (Fin r) ℝ).PosDef := mem_posDefCone_iff.mp hw
  have h := hgs (σ • w) (mem_posDefCone_iff.mpr (hw'.smul hσ))
    (τ • w) (mem_posDefCone_iff.mpr (hw'.smul hτ))
  rwa [symPsi_smul_diag hα hβ hσ hτ hw] at h

/-- Univariate density functional equation derived from the logarithmic functional equation on
`(0, ∞)`. -/
theorem univariate_density_functional_eq_of_log {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {mU mV mX mY dU dV dX dY : ℝ → ℝ}
    (hm : ∀ σ τ : ℝ, 0 < σ → 0 < τ →
      mU ((τ + β * σ) / (τ * (τ + α * σ))) + mV ((τ + β * σ) / (σ * (τ + α * σ))) =
        mX σ + mY τ)
    (hdU : ∀ ρ : ℝ, 0 < ρ → dU ρ = Real.exp (mU ρ))
    (hdV : ∀ ρ : ℝ, 0 < ρ → dV ρ = Real.exp (mV ρ) / ρ ^ 2)
    (hdX : ∀ ρ : ℝ, 0 < ρ → dX ρ = Real.exp (mX ρ))
    (hdY : ∀ ρ : ℝ, 0 < ρ → dY ρ = Real.exp (mY ρ) / ρ ^ 2) :
    ∀ σ τ : ℝ, 0 < σ → 0 < τ →
      dU ((τ + β * σ) / (τ * (τ + α * σ))) *
        dV ((τ + β * σ) / (σ * (τ + α * σ))) *
        ((τ + β * σ) / (τ * σ * (τ + α * σ))) ^ 2 = dX σ * dY τ := by
  intro σ τ hσ hτ
  have hu_pos : 0 < (τ + β * σ) / (τ * (τ + α * σ)) := by positivity
  have hv_pos : 0 < (τ + β * σ) / (σ * (τ + α * σ)) := by positivity
  rw [hdU _ hu_pos, hdV _ hv_pos, hdX _ hσ, hdY _ hτ]
  have hexp := congrArg Real.exp (hm σ τ hσ hτ)
  rw [Real.exp_add, Real.exp_add] at hexp
  calc
    Real.exp (mU ((τ + β * σ) / (τ * (τ + α * σ)))) *
        (Real.exp (mV ((τ + β * σ) / (σ * (τ + α * σ)))) /
          ((τ + β * σ) / (σ * (τ + α * σ))) ^ 2) *
        ((τ + β * σ) / (τ * σ * (τ + α * σ))) ^ 2
        = (Real.exp (mU ((τ + β * σ) / (τ * (τ + α * σ)))) *
            Real.exp (mV ((τ + β * σ) / (σ * (τ + α * σ))))) *
          (((τ + β * σ) / (τ * σ * (τ + α * σ))) ^ 2 /
            ((τ + β * σ) / (σ * (τ + α * σ))) ^ 2) := by ring
    _ = (Real.exp (mX σ) * Real.exp (mY τ)) * (1 / τ ^ 2) := by
          have h1 : τ + α * σ ≠ 0 := by positivity
          have h2 : τ + β * σ ≠ 0 := by positivity
          rw [hexp]; congr 1; field_simp [h1, h2, hσ.ne', hτ.ne']
    _ = Real.exp (mX σ) * (Real.exp (mY τ) / τ ^ 2) := by ring

/-- Logarithmic form of the univariate quadrirational density functional equation on `(0, ∞)`. -/
theorem log_functional_eq_of_univariate_density {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {dU dV dX dY : ℝ → ℝ}
    (hdU_pos : ∀ ρ : ℝ, 0 < ρ → 0 < dU ρ) (hdV_pos : ∀ ρ : ℝ, 0 < ρ → 0 < dV ρ)
    (hdX_pos : ∀ ρ : ℝ, 0 < ρ → 0 < dX ρ) (hdY_pos : ∀ ρ : ℝ, 0 < ρ → 0 < dY ρ)
    (heff : ∀ σ τ : ℝ, 0 < σ → 0 < τ →
      dU ((τ + β * σ) / (τ * (τ + α * σ))) *
        dV ((τ + β * σ) / (σ * (τ + α * σ))) *
        ((τ + β * σ) / (τ * σ * (τ + α * σ))) ^ 2 = dX σ * dY τ) :
    ∀ σ τ : ℝ, 0 < σ → 0 < τ →
      Real.log (dU ((τ + β * σ) / (τ * (τ + α * σ)))) +
        (Real.log (dV ((τ + β * σ) / (σ * (τ + α * σ)))) +
          2 * Real.log ((τ + β * σ) / (σ * (τ + α * σ)))) =
      Real.log (dX σ) + (Real.log (dY τ) + 2 * Real.log τ) := by
  intro σ τ hσ hτ
  have hu_pos : 0 < (τ + β * σ) / (τ * (τ + α * σ)) := by positivity
  have hv_pos : 0 < (τ + β * σ) / (σ * (τ + α * σ)) := by positivity
  have hjac_pos : 0 < ((τ + β * σ) / (τ * σ * (τ + α * σ))) ^ 2 := by positivity
  have hlog := congrArg Real.log (heff σ τ hσ hτ)
  rw [Real.log_mul (mul_pos (hdU_pos _ hu_pos) (hdV_pos _ hv_pos)).ne' hjac_pos.ne',
    Real.log_mul (hdU_pos _ hu_pos).ne' (hdV_pos _ hv_pos).ne',
    Real.log_pow, Real.log_mul (hdX_pos _ hσ).ne' (hdY_pos _ hτ).ne',
    show (τ + β * σ) / (τ * σ * (τ + α * σ)) = ((τ + β * σ) / (σ * (τ + α * σ))) / τ by
      have h1 : τ + α * σ ≠ 0 := by positivity
      have h2 : τ + β * σ ≠ 0 := by positivity
      field_simp [h1, h2, hσ.ne', hτ.ne'],
    Real.log_div hv_pos.ne' hτ.ne'] at hlog
  push_cast at hlog; linarith

end FunctionalEquations
end Papers.arxiv_2602_12713
