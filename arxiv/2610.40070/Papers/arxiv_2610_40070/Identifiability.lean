module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Naepels, Paul Freulon, Victor M.
   Panaretos, "Graphical Modeling from Marginal Information via Optimal Transport",
   arXiv:2610.40070 (v1), https://arxiv.org/abs/2610.40070v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40070.KKT
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import PaperLib.Analysis.Matrix.LogDetConcavity
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Identifiability Bijection, Component Block Decomposition, and Identifiability Radius

This module formalizes Section 3 (`sec:identifiability`) of
*Graphical Modeling from Marginal Information via Optimal Transport* (`arXiv:2610.40070v1`):

* Selection map `chiMap` and explicit inverse map `iotaMap` (`prop:identifiability`,
  `eq:chi-bijection`), establishing that `chiMap S ε` parametrizes all positive-definite
  covariances in `CovConstraintSet S` and restricts to a bijection between `G`-supported weights
  and `GraphicalModelClass G S`, with scale invariance `chiMap S ε w = chiMap S 1 (ε⁻¹ • w)`.
* Connected-component block-diagonal decomposition of `GraphicalModelClass G S`
  (`blockOffDiag_eq_zero_of_connectedComponent_ne`), membership of `blockDiagAdj S`, and upper
  and lower bounds on the identifiability radius `identifiabilityRadius G S ε` (`prop:bias-upper`,
  `eq:bias-upper`).

## Main declarations

* `chiMap`, `chiMap_def`, `iotaMap`, `iotaMap_def`, `iotaMap_val`, `iotaMap_val_of_isSymm`,
  `iotaMap_chiMap`, `chiMap_iotaMap`, `chiMap_bijOn_covConstraintSet`,
  `chiMap_bijOn_graphicalModelClass`, `chiMap_smul_inv`, `identifiability_bijection`.
* `identifiabilityRadius`, `identifiabilityRadius_def`,
  `blockDiagAdj_mem_graphicalModelClass`, `blockOffDiag_eq_zero_of_connectedComponent_ne`,
  `frobNorm_blockOffDiag_le_of_mem_cov`, `identifiabilityRadius_bounds`,
  `identifiabilityRadius_le_of_connected`.

## Source correspondence

* Section 3.1 (`multimargins_main.tex:220-244`, `appendix.tex:343-347`):
  `prop:identifiability`, `eq:chi-bijection`, `eq:model-class`.
* Section 3.2 (`multimargins_main.tex:258-274`, `appendix.tex:351-362`):
  `prop:bias-upper`, `eq:bias-upper`.
-/

namespace Papers.arxiv_2610_40070

open Matrix
open scoped Matrix.Norms.L2Operator

public section

/-! ### Selection and Inverse Maps (`prop:identifiability`) -/

/-- Solution map `\chi(\underline{w}) = C_{\underline{w}}^{\varepsilon}` assigning to a pairwise
weight tuple the unique weighted entropic covariance solution (`multimargins_main.tex:234`). -/
noncomputable def chiMap {p d : ℕ} (S : Fin p → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ)
    (w : WeightTuple p d) : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ :=
  weightedSolution w S ε

lemma chiMap_def {p d : ℕ} (S : Fin p → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ)
    (w : WeightTuple p d) :
    chiMap S ε w = weightedSolution w S ε := by rfl

/-- Explicit inverse map `\iota(C)_{ij} = -\varepsilon (C^{-1})_{ij}` (`i \neq j`), symmetrized
so that it defines an element of `\mathcal{W}_d` for every matrix `C`
(`multimargins_main.tex:236`). -/
noncomputable def iotaMap {p d : ℕ} (ε : ℝ)
    (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) : WeightTuple p d where
  val i j :=
    if i = j then 0
    else (2⁻¹ : ℝ) • ((-ε) • blockOffDiag C⁻¹ i j + (-ε) • (blockOffDiag C⁻¹ j i)ᵀ)
  diag_zero i := by simp
  symm i j := by
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte, Matrix.transpose_smul, Matrix.transpose_add,
        Matrix.transpose_transpose, add_comm]

lemma iotaMap_def {p d : ℕ} (ε : ℝ) (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) :
    iotaMap ε C =
      { val := fun i j ↦
          if i = j then 0
          else (2⁻¹ : ℝ) • ((-ε) • blockOffDiag C⁻¹ i j + (-ε) • (blockOffDiag C⁻¹ j i)ᵀ)
        diag_zero := fun i ↦ by simp
        symm := fun i j ↦ by
          by_cases hij : i = j
          · subst hij; simp
          · have hji : j ≠ i := Ne.symm hij
            simp only [hij, hji, ↓reduceIte, Matrix.transpose_smul, Matrix.transpose_add,
              Matrix.transpose_transpose, add_comm] } := by rfl

@[simp]
lemma iotaMap_val {p d : ℕ} (ε : ℝ) (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ)
    (i j : Fin p) :
    (iotaMap ε C).val i j =
      if i = j then 0
      else (2⁻¹ : ℝ) • ((-ε) • blockOffDiag C⁻¹ i j + (-ε) • (blockOffDiag C⁻¹ j i)ᵀ) := by rfl

lemma iotaMap_val_of_isSymm {p d : ℕ} (ε : ℝ)
    {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} (hC : C.IsSymm)
    {i j : Fin p} (hij : i ≠ j) :
    (iotaMap ε C).val i j = (-ε) • blockOffDiag C⁻¹ i j := by
  have hinv_symm : C⁻¹.IsSymm := by
    change (C⁻¹)ᵀ = C⁻¹
    rw [Matrix.transpose_nonsing_inv, hC.eq]
  have htr : (blockOffDiag C⁻¹ j i)ᵀ = blockOffDiag C⁻¹ i j := by
    rw [← blockOffDiag_transpose, hinv_symm.eq]
  rw [iotaMap_val, ite_eq_right hij, htr, ← two_smul ℝ ((-ε) • blockOffDiag C⁻¹ i j), smul_smul]
  norm_num

/-- `iotaMap ε` is a left inverse to `chiMap S ε` on `WeightTuple p d`. -/
theorem iotaMap_chiMap {p d : ℕ} {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ}
    (hε : 0 < ε) (hS : ∀ i, (S i).PosDef) (w : WeightTuple p d) :
    iotaMap ε (chiMap S ε w) = w := by
  ext i j a b
  by_cases hij : i = j
  · subst hij
    simp [w.diag_zero i]
  · have hsymm : (weightedSolution w S ε).IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp (weightedSolution_posDef w hε hS).isHermitian
    rw [chiMap_def, iotaMap_val_of_isSymm ε hsymm hij,
      blockOffDiag_inv_weightedSolution w hε hS hij]
    simp [hε.ne']

/-- `iotaMap ε` is a right inverse to `chiMap S ε` on positive-definite matrices in
`CovConstraintSet S`. -/
theorem chiMap_iotaMap {p d : ℕ} {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ}
    (hε : 0 < ε) (hS : ∀ i, (S i).PosDef)
    {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ}
    (hC_mem : C ∈ CovConstraintSet S) (hC_pd : C.PosDef) :
    chiMap S ε (iotaMap ε C) = C := by
  symm
  rw [chiMap_def]
  set w := iotaMap ε C
  set Λ : Fin p → Matrix (Fin d) (Fin d) ℝ := blockDiag (ε • C⁻¹ - weightedLaplacian w)
  have hCinv_symm : C⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hC_pd.inv.isHermitian
  have hC_symm : C.IsSymm := Matrix.isHermitian_iff_isSymm.mp hC_pd.isHermitian
  have hM_symm : (ε • C⁻¹ - weightedLaplacian w).IsSymm :=
    (hCinv_symm.smul ε).sub (weightedLaplacian_isSymm w)
  have hΛ_symm : ∀ i, (Λ i).IsSymm := fun i ↦ by
    rw [show Λ i = (ε • C⁻¹ - weightedLaplacian w).submatrix (Prod.mk i) (Prod.mk i) from
      blockDiag_def _ i]
    exact hM_symm.submatrix (Prod.mk i)
  refine weightedSolution_of_kkt w hε hS hC_mem hC_pd ⟨Λ, hΛ_symm, ?_⟩
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, blockDiagAdj_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Λ, blockDiag_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [hij, ↓reduceIte, weightedLaplacian_apply, add_zero]
    have hw := iotaMap_val_of_isSymm ε hC_symm hij
    have hw_ab := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M a b) hw
    simp only [Matrix.smul_apply, smul_eq_mul, blockOffDiag_apply] at hw_ab
    change ε * C⁻¹ (i, a) (j, b) = -(w.val i j a b)
    rw [hw_ab]
    ring

/-- `chiMap S ε` is a bijection from `WeightTuple p d` onto
`{C ∈ CovConstraintSet S | C.PosDef}`. -/
theorem chiMap_bijOn_covConstraintSet {p d : ℕ} {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ}
    (hε : 0 < ε) (hS : ∀ i, (S i).PosDef) :
    Set.BijOn (chiMap S ε) Set.univ {C ∈ CovConstraintSet S | C.PosDef} := by
  refine ⟨fun w _ ↦ ?_, fun w₁ _ w₂ _ h ↦ ?_, fun C ⟨hC_mem, hC_pd⟩ ↦ ?_⟩
  · rw [chiMap_def]
    exact ⟨weightedSolution_mem w hε hS, weightedSolution_posDef w hε hS⟩
  · calc
      w₁ = iotaMap ε (chiMap S ε w₁) := (iotaMap_chiMap hε hS w₁).symm
      _ = iotaMap ε (chiMap S ε w₂) := by rw [h]
      _ = w₂ := iotaMap_chiMap hε hS w₂
  · exact ⟨iotaMap ε C, Set.mem_univ _, chiMap_iotaMap hε hS hC_mem hC_pd⟩

/-- Restriction of `chiMap S ε` to `G`-supported weights is a bijection onto
`GraphicalModelClass G S` (`eq:chi-bijection`). -/
theorem chiMap_bijOn_graphicalModelClass {p d : ℕ} (G : SimpleGraph (Fin p))
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef) :
    Set.BijOn (chiMap S ε)
      {w : WeightTuple p d | ∀ i j, i ≠ j → ¬ G.Adj i j → w.val i j = 0}
      (GraphicalModelClass G S) := by
  refine ⟨fun w hw ↦ ?_, fun w₁ _ w₂ _ h ↦ ?_, fun C hC ↦ ?_⟩
  · rw [chiMap_def]
    refine mem_graphicalModelClass_iff.mpr
      ⟨weightedSolution_posDef w hε hS, weightedSolution_blockDiag w hε hS, ?_⟩
    intro i j hij hnadj
    rw [blockOffDiag_inv_weightedSolution w hε hS hij, hw i j hij hnadj, smul_zero]
  · calc
      w₁ = iotaMap ε (chiMap S ε w₁) := (iotaMap_chiMap hε hS w₁).symm
      _ = iotaMap ε (chiMap S ε w₂) := by rw [h]
      _ = w₂ := iotaMap_chiMap hε hS w₂
  · obtain ⟨hC_pd, hC_diag, hC_zero⟩ := mem_graphicalModelClass_iff.mp hC
    have hC_symm : C.IsSymm := Matrix.isHermitian_iff_isSymm.mp hC_pd.isHermitian
    have hC_mem : C ∈ CovConstraintSet S :=
      mem_covConstraintSet_iff.mpr ⟨hC_pd.posSemidef, hC_diag⟩
    refine ⟨iotaMap ε C, ?_, chiMap_iotaMap hε hS hC_mem hC_pd⟩
    intro i j hij hnadj
    rw [iotaMap_val_of_isSymm ε hC_symm hij, hC_zero i j hij hnadj, smul_zero]

/-- Scale invariance of the selection map: `chiMap S ε w = chiMap S 1 (ε⁻¹ • w)`. -/
theorem chiMap_smul_inv {p d : ℕ} {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ}
    (hε : 0 < ε) (hS : ∀ i, (S i).PosDef) (w : WeightTuple p d) :
    chiMap S ε w = chiMap S 1 (ε⁻¹ • w) := by
  simpa only [chiMap_def] using weightedSolution_smul_inv w hε hS

/-- Complete identifiability characterization (`prop:identifiability`, `eq:chi-bijection`). -/
theorem identifiability_bijection {p d : ℕ} (G : SimpleGraph (Fin p))
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef) :
    Set.BijOn (chiMap S ε) Set.univ {C ∈ CovConstraintSet S | C.PosDef} ∧
      Set.MapsTo (chiMap S ε) Set.univ {C ∈ CovConstraintSet S | C.PosDef} ∧
      (∀ w : WeightTuple p d, iotaMap ε (chiMap S ε w) = w) ∧
      (∀ C ∈ {C ∈ CovConstraintSet S | C.PosDef}, chiMap S ε (iotaMap ε C) = C) ∧
      Set.BijOn (chiMap S ε)
        {w : WeightTuple p d | ∀ i j, i ≠ j → ¬ G.Adj i j → w.val i j = 0}
        (GraphicalModelClass G S) ∧
      (∀ w : WeightTuple p d, chiMap S ε w = chiMap S 1 (ε⁻¹ • w)) :=
  ⟨chiMap_bijOn_covConstraintSet hε hS,
    (chiMap_bijOn_covConstraintSet hε hS).mapsTo,
    iotaMap_chiMap hε hS,
    fun _ hC ↦ chiMap_iotaMap hε hS hC.1 hC.2,
    chiMap_bijOn_graphicalModelClass G hε hS,
    chiMap_smul_inv hε hS⟩

/-! ### Connected-Component Decomposition and Identifiability Radius (`prop:bias-upper`) -/

/-- Worst-case bias / identifiability radius
`B_{\varepsilon}(G, \underline{\Sigma}) = \sup_{C \in \mathcal{M}(G, \underline{\Sigma})}
\|C - C^{\star}\|_{\mathrm{F}}` (`multimargins_main.tex:259-260`). -/
noncomputable def identifiabilityRadius {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (S : Fin p → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ C ∈ GraphicalModelClass G S, r = frobNorm (C - graphSolution G S ε) }

lemma identifiabilityRadius_def {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (S : Fin p → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    identifiabilityRadius G S ε =
      sSup { r : ℝ | ∃ C ∈ GraphicalModelClass G S, r = frobNorm (C - graphSolution G S ε) } := by
  rfl

/-- The block-diagonal covariance `blockDiagAdj S` (independent coupling) belongs to
`GraphicalModelClass G S` whenever every marginal `S i` is positive definite. -/
theorem blockDiagAdj_mem_graphicalModelClass {p d : ℕ} (G : SimpleGraph (Fin p))
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ i, (S i).PosDef) :
    blockDiagAdj S ∈ GraphicalModelClass G S := by
  refine mem_graphicalModelClass_iff.mpr
    ⟨(posDef_blockDiagAdj_iff S).mpr hS, blockDiag_blockDiagAdj S, ?_⟩
  intro i j hij _
  have hunit : ∀ k, IsUnit (S k).det := fun k ↦ isUnit_iff_ne_zero.mpr (hS k).det_pos.ne'
  rw [inv_blockDiagAdj S hunit, blockOffDiag_blockDiagAdj_of_ne _ hij]

/-- Any covariance `C ∈ GraphicalModelClass G S` is block-diagonal with respect to the connected
components of `G`: off-diagonal blocks `(C)_{ij}` vanish whenever `i` and `j` lie in different
connected components. -/
theorem blockOffDiag_eq_zero_of_connectedComponent_ne {p d : ℕ} {G : SimpleGraph (Fin p)}
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ}
    (hC : C ∈ GraphicalModelClass G S) {i j : Fin p}
    (hne : G.connectedComponentMk i ≠ G.connectedComponentMk j) :
    blockOffDiag C i j = 0 := by
  classical
  obtain ⟨hC_pd, -, hC_zero⟩ := mem_graphicalModelClass_iff.mp hC
  let c := G.connectedComponentMk i
  let V₁ := {k : Fin p // G.connectedComponentMk k = c}
  let V₂ := {k : Fin p // G.connectedComponentMk k ≠ c}
  let e : (V₁ × Fin d) ⊕ (V₂ × Fin d) ≃ Fin p × Fin d :=
    { toFun := fun x ↦ match x with
        | .inl (k, a) => (k.1, a)
        | .inr (k, a) => (k.1, a)
      invFun := fun q ↦
        if hq : G.connectedComponentMk q.1 = c then .inl (⟨q.1, hq⟩, q.2)
        else .inr (⟨q.1, hq⟩, q.2)
      left_inv := fun x ↦ by
        rcases x with ⟨⟨k, hk⟩, a⟩ | ⟨⟨k, hk⟩, a⟩
        · simp [hk]
        · simp [hk]
      right_inv := fun ⟨k, a⟩ ↦ by
        dsimp only
        split_ifs <;> rfl }
  let M : Matrix ((V₁ × Fin d) ⊕ (V₂ × Fin d)) ((V₁ × Fin d) ⊕ (V₂ × Fin d)) ℝ :=
    C⁻¹.submatrix e e
  have hinj₁ : Function.Injective (fun p : V₁ × Fin d ↦ (p.1.1, p.2)) := by
    rintro ⟨⟨k₁, _⟩, a₁⟩ ⟨⟨k₂, _⟩, a₂⟩ h
    obtain ⟨hk, ha⟩ := Prod.ext_iff.mp h
    exact Prod.ext (Subtype.ext hk) ha
  have hinj₂ : Function.Injective (fun p : V₂ × Fin d ↦ (p.1.1, p.2)) := by
    rintro ⟨⟨k₁, _⟩, a₁⟩ ⟨⟨k₂, _⟩, a₂⟩ h
    obtain ⟨hk, ha⟩ := Prod.ext_iff.mp h
    exact Prod.ext (Subtype.ext hk) ha
  have hΘ₁_eq : M.toBlocks₁₁ =
      C⁻¹.submatrix (fun p : V₁ × Fin d ↦ (p.1.1, p.2)) (fun p : V₁ × Fin d ↦ (p.1.1, p.2)) := by
    ext ⟨k₁, a⟩ ⟨k₂, b⟩; rfl
  have hΘ₂_eq : M.toBlocks₂₂ =
      C⁻¹.submatrix (fun p : V₂ × Fin d ↦ (p.1.1, p.2)) (fun p : V₂ × Fin d ↦ (p.1.1, p.2)) := by
    ext ⟨k₁, a⟩ ⟨k₂, b⟩; rfl
  have hΘ₁_pd : M.toBlocks₁₁.PosDef := hΘ₁_eq ▸ hC_pd.inv.submatrix hinj₁
  have hΘ₂_pd : M.toBlocks₂₂.PosDef := hΘ₂_eq ▸ hC_pd.inv.submatrix hinj₂
  have hM₁₂ : M.toBlocks₁₂ = 0 := by
    ext ⟨k₁, a⟩ ⟨k₂, b⟩
    have hcomp : G.connectedComponentMk k₁.1 ≠ G.connectedComponentMk k₂.1 := by
      rw [k₁.2]
      exact k₂.2.symm
    have hne_k : k₁.1 ≠ k₂.1 := fun heq ↦ hcomp (by rw [heq])
    have hnadj : ¬ G.Adj k₁.1 k₂.1 := fun hadj ↦
      hcomp (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj)
    simpa [M, Matrix.toBlocks₁₂, e, blockOffDiag_apply] using
      congrFun (congrFun (hC_zero k₁.1 k₂.1 hne_k hnadj) a) b
  have hM₂₁ : M.toBlocks₂₁ = 0 := by
    ext ⟨k₁, a⟩ ⟨k₂, b⟩
    have hcomp : G.connectedComponentMk k₁.1 ≠ G.connectedComponentMk k₂.1 := by
      rw [k₂.2]
      exact k₁.2
    have hne_k : k₁.1 ≠ k₂.1 := fun heq ↦ hcomp (by rw [heq])
    have hnadj : ¬ G.Adj k₁.1 k₂.1 := fun hadj ↦
      hcomp (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj)
    simpa [M, Matrix.toBlocks₂₁, e, blockOffDiag_apply] using
      congrFun (congrFun (hC_zero k₁.1 k₂.1 hne_k hnadj) a) b
  have hM_eq : M = Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M, hM₁₂, hM₂₁]
  have hM_inv : M⁻¹ = Matrix.fromBlocks M.toBlocks₁₁⁻¹ 0 0 M.toBlocks₂₂⁻¹ := by
    rw [hM_eq, Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _
      (iff_of_true hΘ₁_pd.isUnit hΘ₂_pd.isUnit)]
    simp
  have hMC : M⁻¹ = C.submatrix e e := by
    refine Matrix.inv_eq_right_inv ?_
    have hdet : IsUnit C.det := isUnit_iff_ne_zero.mpr hC_pd.det_pos.ne'
    calc
      M * C.submatrix e e = (C⁻¹ * C).submatrix e e :=
        Matrix.submatrix_mul_equiv C⁻¹ C e e e
      _ = (1 : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ).submatrix e e := by
        rw [Matrix.nonsing_inv_mul C hdet]
      _ = 1 := by ext x y; simp [Matrix.one_apply]
  ext a b
  have hentry := congrFun (congrFun (hMC.symm.trans hM_inv)
    (.inl (⟨i, rfl⟩, a))) (.inr (⟨j, hne.symm⟩, b))
  simpa [e, blockOffDiag_apply] using hentry

/-- Block off-diagonal Frobenius norm bound for any positive-semidefinite covariance matrix in
`CovConstraintSet S`: `frobNorm (blockOffDiag C i j) ≤ Real.sqrt d * σMaxSq`. -/
theorem frobNorm_blockOffDiag_le_of_mem_cov {p d : ℕ}
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ}
    (hC : C ∈ CovConstraintSet S) {σMaxSq : ℝ} (hσ : ∀ i, ‖S i‖ ≤ σMaxSq) (i j : Fin p) :
    frobNorm (blockOffDiag C i j) ≤ Real.sqrt d * σMaxSq := by
  obtain ⟨hC_psd, hC_diag⟩ := mem_covConstraintSet_iff.mp hC
  have hsub := hC_psd.frobeniusNorm_submatrix_le i j
  have hS_i : C.submatrix (Prod.mk i) (Prod.mk i) = S i := by
    rw [← blockDiag_def, hC_diag]
  have hS_j : C.submatrix (Prod.mk j) (Prod.mk j) = S j := by
    rw [← blockDiag_def, hC_diag]
  rw [hS_i, hS_j] at hsub
  have htr : (S j).trace ≤ (d : ℝ) * ‖S j‖ := by
    have h1 := le_abs_self (S j).trace
    have h2 := Matrix.norm_trace_le_card_mul_l2_opNorm (S j)
    rw [Real.norm_eq_abs, Fintype.card_fin] at h2
    exact h1.trans h2
  have hσ0 : 0 ≤ σMaxSq := (norm_nonneg (S i)).trans (hσ i)
  have hmul : ‖S i‖ * (S j).trace ≤ (d : ℝ) * σMaxSq ^ 2 := by
    calc
      ‖S i‖ * (S j).trace ≤ ‖S i‖ * ((d : ℝ) * ‖S j‖) :=
        mul_le_mul_of_nonneg_left htr (norm_nonneg _)
      _ ≤ σMaxSq * ((d : ℝ) * σMaxSq) :=
        mul_le_mul (hσ i) (mul_le_mul_of_nonneg_left (hσ j) (Nat.cast_nonneg d))
          (mul_nonneg (Nat.cast_nonneg d) (norm_nonneg _)) hσ0
      _ = (d : ℝ) * σMaxSq ^ 2 := by ring
  have hsqrt : Real.sqrt (‖S i‖ * (S j).trace) ≤ Real.sqrt d * σMaxSq := by
    calc
      Real.sqrt (‖S i‖ * (S j).trace) ≤ Real.sqrt ((d : ℝ) * σMaxSq ^ 2) :=
        Real.sqrt_le_sqrt hmul
      _ = Real.sqrt d * Real.sqrt (σMaxSq ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
      _ = Real.sqrt d * σMaxSq := by rw [Real.sqrt_sq hσ0]
  have hfrob : frobNorm (blockOffDiag C i j) =
      Real.sqrt (∑ a, ∑ b, (C.submatrix (Prod.mk i) (Prod.mk j) a b) ^ 2) := by
    rw [frobNorm_def, frobNormSq_apply, blockOffDiag_def]
  exact hfrob.symm ▸ hsub.trans hsqrt

private lemma frobNormSq_sub_le {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    frobNormSq (A - B) ≤ 2 * frobNormSq A + 2 * frobNormSq B := by
  simp only [frobNormSq_apply, Matrix.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  nlinarith [sq_nonneg (A i j + B i j)]

private lemma sum_same_component_ne {p : ℕ} (G : SimpleGraph (Fin p))
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c.supp]
    [DecidableEq G.ConnectedComponent] (f : Fin p → Fin p → ℝ) :
    (∑ i : Fin p, ∑ j : Fin p,
      if i ≠ j ∧ G.connectedComponentMk i = G.connectedComponentMk j then f i j else 0) =
      ∑ c : G.ConnectedComponent, ∑ u : c.supp, ∑ v : c.supp,
        if u.1 ≠ v.1 then f u.1 v.1 else 0 := by
  have hi := Fintype.sum_equiv G.verticesEquivSigmaConnectedComponent
    (fun i : Fin p ↦ ∑ j : Fin p,
      if i ≠ j ∧ G.connectedComponentMk i = G.connectedComponentMk j then f i j else 0)
    (fun x : Σ c : G.ConnectedComponent, c ↦ ∑ j : Fin p,
      if x.2.1 ≠ j ∧ G.connectedComponentMk x.2.1 = G.connectedComponentMk j
      then f x.2.1 j else 0)
    (fun _ ↦ rfl)
  rw [hi, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  have hj := Fintype.sum_equiv G.verticesEquivSigmaConnectedComponent
    (fun j : Fin p ↦
      if u.1 ≠ j ∧ G.connectedComponentMk u.1 = G.connectedComponentMk j then f u.1 j else 0)
    (fun y : Σ c' : G.ConnectedComponent, c' ↦
      if u.1 ≠ y.2.1 ∧ G.connectedComponentMk u.1 = G.connectedComponentMk y.2.1
      then f u.1 y.2.1 else 0)
    (fun _ ↦ rfl)
  rw [hj, Fintype.sum_sigma, Finset.sum_eq_single c]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hu : G.connectedComponentMk u.1 = c := u.2
    have hv : G.connectedComponentMk v.1 = c := v.2
    simp [hu, hv]
  · intro c' _ hc'
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hu : G.connectedComponentMk u.1 = c := u.2
    have hv : G.connectedComponentMk v.1 = c' := v.2
    simp [hu, hv, hc'.symm]
  · intro hc
    exact absurd (Finset.mem_univ c) hc

/-- Bounds on the identifiability radius `identifiabilityRadius G S ε` (`prop:bias-upper`,
`eq:bias-upper`). -/
theorem identifiabilityRadius_bounds {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c.supp]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef)
    {σMaxSq : ℝ} (hσ : ∀ i, ‖S i‖ ≤ σMaxSq) (hσ0 : 0 ≤ σMaxSq) :
    BddAbove { r : ℝ | ∃ C ∈ GraphicalModelClass G S, r = frobNorm (C - graphSolution G S ε) } ∧
      Real.sqrt (∑ i : Fin p, ∑ j : Fin p,
        if i ≠ j then frobNormSq (blockOffDiag (graphSolution G S ε) i j) else 0) ≤
        identifiabilityRadius G S ε ∧
      identifiabilityRadius G S ε ≤
        2 * σMaxSq * Real.sqrt ((d : ℝ) * ∑ c : G.ConnectedComponent,
          (Fintype.card c.supp : ℝ) * ((Fintype.card c.supp : ℝ) - 1)) := by
  classical
  let R : Set ℝ :=
    { r : ℝ | ∃ C ∈ GraphicalModelClass G S, r = frobNorm (C - graphSolution G S ε) }
  let B : ℝ := 2 * σMaxSq * Real.sqrt ((d : ℝ) * ∑ c : G.ConnectedComponent,
    (Fintype.card c.supp : ℝ) * ((Fintype.card c.supp : ℝ) - 1))
  have hCstar_mem : graphSolution G S ε ∈ GraphicalModelClass G S :=
    graphSolution_mem_graphicalModelClass G hε hS
  obtain ⟨-, hCstar_diag, -⟩ := mem_graphicalModelClass_iff.mp hCstar_mem
  have hCstar_cov : graphSolution G S ε ∈ CovConstraintSet S :=
    graphSolution_mem G hε hS
  have hcard_ge_one : ∀ c : G.ConnectedComponent, 1 ≤ Fintype.card c.supp := by
    intro c
    obtain ⟨v, hv⟩ := c.nonempty_supp
    have : Nonempty c.supp := ⟨⟨v, hv⟩⟩
    exact Fintype.card_pos
  have hbound : ∀ C ∈ GraphicalModelClass G S, frobNorm (C - graphSolution G S ε) ≤ B := by
    intro C hC
    obtain ⟨hC_pd, hC_diag, -⟩ := mem_graphicalModelClass_iff.mp hC
    have hC_cov : C ∈ CovConstraintSet S :=
      mem_covConstraintSet_iff.mpr ⟨hC_pd.posSemidef, hC_diag⟩
    have hsq_step : frobNormSq (C - graphSolution G S ε) ≤
        ∑ i : Fin p, ∑ j : Fin p,
          if i ≠ j ∧ G.connectedComponentMk i = G.connectedComponentMk j then
            4 * (d : ℝ) * σMaxSq ^ 2
          else 0 := by
      rw [frobNormSq_eq_sum_blockOffDiag]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp [blockOffDiag_self, hC_diag, hCstar_diag]
      · by_cases hcomp : G.connectedComponentMk i = G.connectedComponentMk j
        · simp only [hij, hcomp, and_self, ↓reduceIte, ne_eq, not_false_eq_true, blockOffDiag_sub]
          have h1 := frobNorm_blockOffDiag_le_of_mem_cov hC_cov hσ i j
          have h2 := frobNorm_blockOffDiag_le_of_mem_cov hCstar_cov hσ i j
          have h1sq : frobNormSq (blockOffDiag C i j) ≤ (d : ℝ) * σMaxSq ^ 2 := by
            rw [← frobNorm_sq]
            nlinarith [frobNorm_nonneg (blockOffDiag C i j),
              mul_nonneg (Real.sqrt_nonneg d) hσ0, Real.sq_sqrt (Nat.cast_nonneg d)]
          have h2sq : frobNormSq (blockOffDiag (graphSolution G S ε) i j) ≤
              (d : ℝ) * σMaxSq ^ 2 := by
            rw [← frobNorm_sq]
            nlinarith [frobNorm_nonneg (blockOffDiag (graphSolution G S ε) i j),
              mul_nonneg (Real.sqrt_nonneg d) hσ0, Real.sq_sqrt (Nat.cast_nonneg d)]
          have htri := frobNormSq_sub_le (blockOffDiag C i j)
            (blockOffDiag (graphSolution G S ε) i j)
          linarith
        · have hC0 := blockOffDiag_eq_zero_of_connectedComponent_ne hC hcomp
          have hS0 := blockOffDiag_eq_zero_of_connectedComponent_ne hCstar_mem hcomp
          simp [hcomp, hC0, hS0]
    have hsum_eq : (∑ i : Fin p, ∑ j : Fin p,
        if i ≠ j ∧ G.connectedComponentMk i = G.connectedComponentMk j then
          4 * (d : ℝ) * σMaxSq ^ 2
        else 0) =
        (2 * σMaxSq) ^ 2 * ((d : ℝ) * ∑ c : G.ConnectedComponent,
          (Fintype.card c.supp : ℝ) * ((Fintype.card c.supp : ℝ) - 1)) := by
      rw [sum_same_component_ne G (fun _ _ ↦ 4 * (d : ℝ) * σMaxSq ^ 2)]
      have hconst : ∀ c : G.ConnectedComponent,
          (∑ u : c.supp, ∑ v : c.supp,
            if u.1 ≠ v.1 then (4 * (d : ℝ) * σMaxSq ^ 2) else 0) =
            (4 * (d : ℝ) * σMaxSq ^ 2) *
              ((Fintype.card c.supp : ℝ) * ((Fintype.card c.supp : ℝ) - 1)) := by
        intro c
        have hinner : ∀ u : c.supp,
            (∑ v : c.supp, if u.1 ≠ v.1 then (4 * (d : ℝ) * σMaxSq ^ 2) else 0) =
              ((Fintype.card c.supp : ℝ) - 1) * (4 * (d : ℝ) * σMaxSq ^ 2) := by
          intro u
          have hcard_ne : (Finset.univ.filter fun v : c.supp ↦ u.1 ≠ v.1).card =
              Fintype.card c.supp - 1 := by
            have hfilt : (Finset.univ.filter fun v : c.supp ↦ u.1 ≠ v.1) =
                Finset.univ.erase u := by
              ext v
              simp [Subtype.ext_iff, eq_comm]
            rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
          rw [← Finset.sum_filter, Finset.sum_const, hcard_ne, nsmul_eq_mul,
            Nat.cast_sub (hcard_ge_one c), Nat.cast_one]
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      simp_rw [hconst, ← Finset.mul_sum]
      ring
    rw [frobNorm_def]
    calc
      Real.sqrt (frobNormSq (C - graphSolution G S ε)) ≤
          Real.sqrt ((2 * σMaxSq) ^ 2 * ((d : ℝ) * ∑ c : G.ConnectedComponent,
            (Fintype.card c.supp : ℝ) * ((Fintype.card c.supp : ℝ) - 1))) :=
        Real.sqrt_le_sqrt (hsq_step.trans_eq hsum_eq)
      _ = Real.sqrt ((2 * σMaxSq) ^ 2) * Real.sqrt ((d : ℝ) * ∑ c : G.ConnectedComponent,
            (Fintype.card c.supp : ℝ) * ((Fintype.card c.supp : ℝ) - 1)) :=
        Real.sqrt_mul (sq_nonneg _) _
      _ = B := by rw [Real.sqrt_sq (by linarith)]
  have hBdd : BddAbove R := ⟨B, by rintro r ⟨C, hC, rfl⟩; exact hbound C hC⟩
  refine ⟨hBdd, ?_, ?_⟩
  · have hmem : frobNorm (blockDiagAdj S - graphSolution G S ε) ∈ R :=
      ⟨blockDiagAdj S, blockDiagAdj_mem_graphicalModelClass G hS, rfl⟩
    have hle := le_csSup hBdd hmem
    have hnorm_eq : frobNorm (blockDiagAdj S - graphSolution G S ε) =
        Real.sqrt (∑ i : Fin p, ∑ j : Fin p,
          if i ≠ j then frobNormSq (blockOffDiag (graphSolution G S ε) i j) else 0) := by
      rw [frobNorm_def, frobNormSq_eq_sum_blockOffDiag]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp [blockOffDiag_self, hCstar_diag]
      · simp [hij, blockOffDiag_blockDiagAdj_of_ne S hij]
    exact hnorm_eq ▸ hle
  · have hne : R.Nonempty := ⟨0, graphSolution G S ε, hCstar_mem, by simp⟩
    exact csSup_le hne (by rintro r ⟨C, hC, rfl⟩; exact hbound C hC)

/-- Connected-graph specialization of the identifiability radius upper bound
(`prop:bias-upper`). -/
theorem identifiabilityRadius_le_of_connected {p d : ℕ} (G : SimpleGraph (Fin p))
    [DecidableRel G.Adj] (hG : G.Connected) {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ}
    (hε : 0 < ε) (hS : ∀ i, (S i).PosDef) {σMaxSq : ℝ} (hσ : ∀ i, ‖S i‖ ≤ σMaxSq)
    (hσ0 : 0 ≤ σMaxSq) :
    identifiabilityRadius G S ε ≤
      2 * σMaxSq * Real.sqrt ((d : ℝ) * (p : ℝ) * ((p : ℝ) - 1)) := by
  let instComp : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let instSupp : ∀ c : G.ConnectedComponent, Fintype c.supp := fun _ ↦ Fintype.ofFinite _
  have hupper := (@identifiabilityRadius_bounds p d G _ instComp instSupp S ε hε hS
    σMaxSq hσ hσ0).2.2
  have hsub : Subsingleton G.ConnectedComponent := hG.preconnected.subsingleton_connectedComponent
  obtain ⟨v₀⟩ := hG.nonempty
  let c₀ : G.ConnectedComponent := G.connectedComponentMk v₀
  have huniq : ∀ c : G.ConnectedComponent, c = c₀ := fun c ↦ Subsingleton.elim c c₀
  have hsupp : c₀.supp = Set.univ := by
    ext v
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
    exact huniq (G.connectedComponentMk v)
  have hcard : Fintype.card c₀.supp = p := by
    have heq : Fintype.card c₀.supp = Fintype.card (Fin p) := by
      rw [Fintype.card_of_subtype (Finset.univ) (fun v ↦ by simp [hsupp])]
      simp
    simpa using heq
  have hsum : (∑ c : G.ConnectedComponent,
      (Fintype.card c.supp : ℝ) * ((Fintype.card c.supp : ℝ) - 1)) =
      (p : ℝ) * ((p : ℝ) - 1) := by
    rw [Finset.sum_eq_single c₀]
    · rw [hcard]
    · intro c _ hc
      exact absurd (huniq c) hc
    · intro hc
      exact absurd (Finset.mem_univ c₀) hc
  rw [hsum, ← mul_assoc (d : ℝ)] at hupper
  exact hupper

end

end Papers.arxiv_2610_40070
