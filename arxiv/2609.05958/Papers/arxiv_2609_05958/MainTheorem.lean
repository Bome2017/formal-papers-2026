/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Zeng, "Single Lie Brackets on Closed
   Manifolds", arXiv:2609.05958, https://arxiv.org/abs/2609.05958. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Papers.arxiv_2609_05958.EquatorialBelt

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Papers.arxiv_2609_05958.CircleManifold
import Papers.arxiv_2609_05958.FiniteTransport
import Papers.arxiv_2609_05958.FlowBoxChart
import Papers.arxiv_2609_05958.GraphConnector
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.ConnectedComponents

/-!
# Two-Cap Completion and Main Theorem on Closed Manifolds

Formalization of Section 6 (`\section{Completion of the proof by two caps}\label{sec:completion}`,
lines 815–850) and Theorem 1.1 (`\label{thm:main}`, lines 43–51 and 79–117) of Zeyu Zeng,
*Single Lie Brackets on Closed Manifolds* (`arXiv:2609.05958`,
`main.tex`).

Main declarations:
- `exists_mlieBracket_eq_of_connectedSpace`: Theorem 1.1 on a closed connected smooth manifold,
  gluing the exterior solution (`VectorField.exists_exterior_solution`), reference pair on the
  equatorial wedge and middle core, and two graph-connector shells
  (`VectorField.exists_graphConnector`).
- `exists_mlieBracket_eq`: Main Theorem 1.1 (`\label{thm:main}`) for every closed smooth manifold.
-/

public section

noncomputable section

open Bundle Filter Function Manifold Metric Set Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2609_05958

open _root_.Manifold _root_.VectorField

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-! ### Section 1: Chart transport and open-cover gluing helpers -/

section ChartTransport

private lemma fderiv_chart_symm_comp_mfderiv_chart
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {m : ℕ} (ψ : OpenPartialHomeomorph M (ℝ × Euc m))
    (hψ : ContMDiffOn I 𝓘(ℝ, ℝ × Euc m) ∞ ψ ψ.source)
    (hψ_inv : ContMDiffOn 𝓘(ℝ, ℝ × Euc m) I ∞ ψ.symm ψ.target)
    {p : ℝ × Euc m} (hp : p ∈ ψ.target) :
    (mfderiv 𝓘(ℝ, ℝ × Euc m) I ψ.symm p).comp
      (mfderiv I 𝓘(ℝ, ℝ × Euc m) ψ (ψ.symm p)) =
      ContinuousLinearMap.id ℝ (TangentSpace I (ψ.symm p)) := by
  have hy : ψ.symm p ∈ ψ.source := ψ.map_target hp
  have hmd1 : MDifferentiableAt I 𝓘(ℝ, ℝ × Euc m) ψ (ψ.symm p) :=
    (hψ.contMDiffAt (ψ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, ℝ × Euc m) I ψ.symm (ψ (ψ.symm p)) := by
    rw [ψ.right_inv hp]
    exact (hψ_inv.contMDiffAt (ψ.open_target.mem_nhds hp)).mdifferentiableAt (by simp)
  have hev : ψ.symm ∘ ψ =ᶠ[𝓝 (ψ.symm p)] id :=
    eventuallyEq_of_mem (ψ.open_source.mem_nhds hy) fun y hy' ↦ ψ.left_inv hy'
  ext v
  have h1 := DFunLike.congr_fun (mfderiv_comp (ψ.symm p) hmd2 hmd1) v
  rw [ψ.right_inv hp] at h1
  have h2 := DFunLike.congr_fun (hev.mfderiv_eq (I := I) (I' := I)) v
  have hid : mfderiv I I (id : M → M) (ψ.symm p) =
      ContinuousLinearMap.id ℝ (TangentSpace I (ψ.symm p)) := mfderiv_id (x := ψ.symm p)
  have h3 : (tangentSpaceCast I ((ψ.symm ∘ ψ) (ψ.symm p)) (id (ψ.symm p)))
      (mfderiv I I (id : M → M) (ψ.symm p) v) =
      (ContinuousLinearMap.id ℝ (TangentSpace I (ψ.symm p))) v := by
    rw [hid]; rfl
  exact (h1.symm.trans h2).trans h3

private lemma mfderiv_chart_comp_fderiv_chart_symm
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {m : ℕ} (ψ : OpenPartialHomeomorph M (ℝ × Euc m))
    (hψ : ContMDiffOn I 𝓘(ℝ, ℝ × Euc m) ∞ ψ ψ.source)
    (hψ_inv : ContMDiffOn 𝓘(ℝ, ℝ × Euc m) I ∞ ψ.symm ψ.target)
    {p : ℝ × Euc m} (hp : p ∈ ψ.target) :
    (mfderiv I 𝓘(ℝ, ℝ × Euc m) ψ (ψ.symm p)).comp
      (mfderiv 𝓘(ℝ, ℝ × Euc m) I ψ.symm p) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ × Euc m) p) := by
  have hy : ψ.symm p ∈ ψ.source := ψ.map_target hp
  have hmd1 : MDifferentiableAt I 𝓘(ℝ, ℝ × Euc m) ψ (ψ.symm p) :=
    (hψ.contMDiffAt (ψ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, ℝ × Euc m) I ψ.symm p :=
    (hψ_inv.contMDiffAt (ψ.open_target.mem_nhds hp)).mdifferentiableAt (by simp)
  have hev : ψ ∘ ψ.symm =ᶠ[𝓝 p] id :=
    eventuallyEq_of_mem (ψ.open_target.mem_nhds hp) fun q hq ↦ ψ.right_inv hq
  ext v
  have h1 := DFunLike.congr_fun (mfderiv_comp p hmd1 hmd2) v
  have h2 := DFunLike.congr_fun
    (hev.mfderiv_eq (I := 𝓘(ℝ, ℝ × Euc m)) (I' := 𝓘(ℝ, ℝ × Euc m))) v
  have hid : mfderiv 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) (id : ℝ × Euc m → ℝ × Euc m) p =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ × Euc m) p) := mfderiv_id (x := p)
  have h3 : (tangentSpaceCast 𝓘(ℝ, ℝ × Euc m) ((ψ ∘ ψ.symm) p) (id p))
      (mfderiv 𝓘(ℝ, ℝ × Euc m) 𝓘(ℝ, ℝ × Euc m) (id : ℝ × Euc m → ℝ × Euc m) p v) =
      (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ × Euc m) p)) v := by
    rw [hid]; rfl
  exact (h1.symm.trans h2).trans h3

private lemma mpullback_chart_symm_apply
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {m : ℕ} (ψ : OpenPartialHomeomorph M (ℝ × Euc m))
    (hψ : ContMDiffOn I 𝓘(ℝ, ℝ × Euc m) ∞ ψ ψ.source)
    (hψ_inv : ContMDiffOn 𝓘(ℝ, ℝ × Euc m) I ∞ ψ.symm ψ.target)
    (V : ∀ x : M, TangentSpace I x) {p : ℝ × Euc m} (hp : p ∈ ψ.target) :
    VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) I ψ.symm V p =
      mfderiv I 𝓘(ℝ, ℝ × Euc m) ψ (ψ.symm p) (V (ψ.symm p)) := by
  rw [VectorField.mpullback_apply]
  have hinv : (mfderiv 𝓘(ℝ, ℝ × Euc m) I ψ.symm p).inverse =
      mfderiv I 𝓘(ℝ, ℝ × Euc m) ψ (ψ.symm p) :=
    ContinuousLinearMap.inverse_eq
      (fderiv_chart_symm_comp_mfderiv_chart ψ hψ hψ_inv hp)
      (mfderiv_chart_comp_fderiv_chart_symm ψ hψ hψ_inv hp)
  rw [hinv]; rfl

private lemma mpullback_chart_apply
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {m : ℕ} (ψ : OpenPartialHomeomorph M (ℝ × Euc m))
    (hψ : ContMDiffOn I 𝓘(ℝ, ℝ × Euc m) ∞ ψ ψ.source)
    (hψ_inv : ContMDiffOn 𝓘(ℝ, ℝ × Euc m) I ∞ ψ.symm ψ.target)
    (V : ℝ × Euc m → ℝ × Euc m) {x : M} (hx : x ∈ ψ.source) :
    VectorField.mpullback I 𝓘(ℝ, ℝ × Euc m) ψ V x =
      mfderiv 𝓘(ℝ, ℝ × Euc m) I ψ.symm (ψ x) (V (ψ x)) := by
  have hp : ψ x ∈ ψ.target := ψ.map_source hx
  let V' : ∀ p : ℝ × Euc m, TangentSpace 𝓘(ℝ, ℝ × Euc m) p := V
  change VectorField.mpullback I 𝓘(ℝ, ℝ × Euc m) ψ V' x =
    mfderiv 𝓘(ℝ, ℝ × Euc m) I ψ.symm (ψ x) (V' (ψ x))
  rw [VectorField.mpullback_apply]
  have hinv : (mfderiv I 𝓘(ℝ, ℝ × Euc m) ψ x).inverse =
      mfderiv 𝓘(ℝ, ℝ × Euc m) I ψ.symm (ψ x) := by
    have hL := fderiv_chart_symm_comp_mfderiv_chart ψ hψ hψ_inv hp
    have hR := mfderiv_chart_comp_fderiv_chart_symm ψ hψ hψ_inv hp
    rw [ψ.left_inv hx] at hL hR
    exact ContinuousLinearMap.inverse_eq hR hL
  rw [hinv]; rfl

private lemma contDiffOn_mpullback_chart_symm
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {m : ℕ} (ψ : OpenPartialHomeomorph M (ℝ × Euc m))
    (hψ : ContMDiffOn I 𝓘(ℝ, ℝ × Euc m) ∞ ψ ψ.source)
    (hψ_inv : ContMDiffOn 𝓘(ℝ, ℝ × Euc m) I ∞ ψ.symm ψ.target)
    (V : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × Euc m ↦ VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) I ψ.symm V p) ψ.target := by
  rw [← contMDiffOn_vectorSpace_iff_contDiffOn]
  intro p hp
  have hp_nhds : ψ.target ∈ 𝓝 p := ψ.open_target.mem_nhds hp
  have hy_nhds : ψ.source ∈ 𝓝 (ψ.symm p) := ψ.open_source.mem_nhds (ψ.map_target hp)
  have htan : ContMDiffAt 𝓘(ℝ, ℝ × Euc m) (𝓘(ℝ, ℝ × Euc m)).tangent ∞
      (fun q ↦ tangentMap I 𝓘(ℝ, ℝ × Euc m) ψ ⟨ψ.symm q, V (ψ.symm q)⟩) p :=
    ((hψ.contMDiffAt hy_nhds).contMDiffAt_tangentMap le_rfl).comp p
      ((V.contMDiff (ψ.symm p)).comp p (hψ_inv.contMDiffAt hp_nhds))
  refine (htan.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hp_nhds] with q hq
  rw [mpullback_chart_symm_apply ψ hψ hψ_inv V hq]
  exact TotalSpace.ext (ψ.right_inv hq).symm (heq_of_eq rfl)

private lemma contMDiffOn_mpullback_chart
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {m : ℕ} (ψ : OpenPartialHomeomorph M (ℝ × Euc m))
    (hψ : ContMDiffOn I 𝓘(ℝ, ℝ × Euc m) ∞ ψ ψ.source)
    (hψ_inv : ContMDiffOn 𝓘(ℝ, ℝ × Euc m) I ∞ ψ.symm ψ.target)
    {O : Set (ℝ × Euc m)} (hO_open : IsOpen O) (hO_tgt : O ⊆ ψ.target)
    {V : ℝ × Euc m → ℝ × Euc m} (hV : ContDiffOn ℝ ∞ V O) :
    ContMDiffOn I I.tangent ∞
      (fun x : M ↦ (⟨x, VectorField.mpullback I 𝓘(ℝ, ℝ × Euc m) ψ V x⟩ : TangentBundle I M))
      (ψ.source ∩ ψ ⁻¹' O) := by
  intro x hx
  have hU_open : IsOpen (ψ.source ∩ ψ ⁻¹' O) :=
    hψ.continuousOn.isOpen_inter_preimage ψ.open_source hO_open
  have hV_at : ContMDiffAt 𝓘(ℝ, ℝ × Euc m) (𝓘(ℝ, ℝ × Euc m)).tangent ∞
      (fun q ↦ (⟨q, V q⟩ : TangentBundle 𝓘(ℝ, ℝ × Euc m) (ℝ × Euc m))) (ψ x) :=
    ((contMDiffOn_vectorSpace_iff_contDiffOn (V := V)).2 hV).contMDiffAt (hO_open.mem_nhds hx.2)
  have htan : ContMDiffAt I I.tangent ∞
      (fun y : M ↦ tangentMap 𝓘(ℝ, ℝ × Euc m) I ψ.symm ⟨ψ y, V (ψ y)⟩) x :=
    ((hψ_inv.contMDiffAt (ψ.open_target.mem_nhds (hO_tgt hx.2))).contMDiffAt_tangentMap
      le_rfl).comp x (hV_at.comp x (hψ.contMDiffAt (ψ.open_source.mem_nhds hx.1)))
  refine (htan.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hU_open.mem_nhds hx] with y hy
  rw [mpullback_chart_apply ψ hψ hψ_inv V hy.1]
  exact TotalSpace.ext (ψ.left_inv hy.1).symm (heq_of_eq rfl)

private lemma mlieBracket_mpullback_chart_symm
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {m : ℕ} (ψ : OpenPartialHomeomorph M (ℝ × Euc m))
    (hψ : ContMDiffOn I 𝓘(ℝ, ℝ × Euc m) ∞ ψ ψ.source)
    (hψ_inv : ContMDiffOn 𝓘(ℝ, ℝ × Euc m) I ∞ ψ.symm ψ.target)
    (Y Z : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    {p : ℝ × Euc m} (hp : p ∈ ψ.target) :
    VectorField.mlieBracket 𝓘(ℝ, ℝ × Euc m)
      (VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) I ψ.symm Y)
      (VectorField.mpullback 𝓘(ℝ, ℝ × Euc m) I ψ.symm Z) p =
      mfderiv I 𝓘(ℝ, ℝ × Euc m) ψ (ψ.symm p) (VectorField.mlieBracket I Y Z (ψ.symm p)) := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hbr := VectorField.mpullback_mlieBracket (n := ∞) Y.mdifferentiableAt Z.mdifferentiableAt
    (hψ_inv.contMDiffAt (ψ.open_target.mem_nhds hp)) (by simp)
  exact hbr.symm.trans
    (mpullback_chart_symm_apply ψ hψ hψ_inv (VectorField.mlieBracket I Y Z) hp)

private lemma mlieBracket_mpullback_chart
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {m : ℕ} (ψ : OpenPartialHomeomorph M (ℝ × Euc m))
    (hψ : ContMDiffOn I 𝓘(ℝ, ℝ × Euc m) ∞ ψ ψ.source)
    (hψ_inv : ContMDiffOn 𝓘(ℝ, ℝ × Euc m) I ∞ ψ.symm ψ.target)
    {O : Set (ℝ × Euc m)} (hO_open : IsOpen O)
    {Y Z : ℝ × Euc m → ℝ × Euc m} (hY : ContDiffOn ℝ ∞ Y O) (hZ : ContDiffOn ℝ ∞ Z O)
    {x : M} (hx : x ∈ ψ.source ∩ ψ ⁻¹' O) :
    VectorField.mlieBracket I
      (VectorField.mpullback I 𝓘(ℝ, ℝ × Euc m) ψ Y)
      (VectorField.mpullback I 𝓘(ℝ, ℝ × Euc m) ψ Z) x =
      mfderiv 𝓘(ℝ, ℝ × Euc m) I ψ.symm (ψ x)
        (VectorField.mlieBracket 𝓘(ℝ, ℝ × Euc m) Y Z (ψ x)) := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hY_at : MDifferentiableAt 𝓘(ℝ, ℝ × Euc m) (𝓘(ℝ, ℝ × Euc m)).tangent
      (fun q ↦ (⟨q, Y q⟩ : TangentBundle 𝓘(ℝ, ℝ × Euc m) (ℝ × Euc m))) (ψ x) :=
    (((contMDiffOn_vectorSpace_iff_contDiffOn (V := Y)).2 hY).contMDiffAt
      (hO_open.mem_nhds hx.2)).mdifferentiableAt (by simp)
  have hZ_at : MDifferentiableAt 𝓘(ℝ, ℝ × Euc m) (𝓘(ℝ, ℝ × Euc m)).tangent
      (fun q ↦ (⟨q, Z q⟩ : TangentBundle 𝓘(ℝ, ℝ × Euc m) (ℝ × Euc m))) (ψ x) :=
    (((contMDiffOn_vectorSpace_iff_contDiffOn (V := Z)).2 hZ).contMDiffAt
      (hO_open.mem_nhds hx.2)).mdifferentiableAt (by simp)
  have hbr := VectorField.mpullback_mlieBracket (n := ∞) hY_at hZ_at
    (hψ.contMDiffAt (ψ.open_source.mem_nhds hx.1)) (by simp)
  exact hbr.symm.trans
    (mpullback_chart_apply ψ hψ hψ_inv (VectorField.mlieBracket 𝓘(ℝ, ℝ × Euc m) Y Z) hx.1)

private lemma mlieBracket_refPair_chart {m : ℕ} (p : ℝ × Euc m) :
    VectorField.mlieBracket 𝓘(ℝ, ℝ × Euc m)
      (fun _ : ℝ × Euc m ↦ ((1 : ℝ), (0 : Euc m))) (fun q : ℝ × Euc m ↦ (q.1, (0 : Euc m))) p =
      (1, 0) := by
  rw [congrFun (VectorField.mlieBracket_eq_lieBracket (F := ℝ × Euc m)
    (V := fun _ ↦ ((1 : ℝ), (0 : Euc m))) (W := fun q ↦ (q.1, (0 : Euc m)))) p]
  change fderiv ℝ (fun q : ℝ × Euc m ↦ (q.1, (0 : Euc m))) p (1, 0) -
    fderiv ℝ (fun _ : ℝ × Euc m ↦ ((1 : ℝ), (0 : Euc m))) p (p.1, 0) = (1, 0)
  have hd : HasFDerivAt (fun q : ℝ × Euc m ↦ (q.1, (0 : Euc m)))
      ((ContinuousLinearMap.fst ℝ ℝ (Euc m)).prod 0) p :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_const (0 : Euc m) p)
  rw [hd.fderiv, fderiv_const_apply]
  simp

private lemma isOpen_band_between {m : ℕ} (r : ℝ) {f g : Euc m → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    IsOpen {p : ℝ × Euc m | ‖p.2‖ < r ∧ f p.2 < p.1 ∧ p.1 < g p.2} := by
  have heq : {p : ℝ × Euc m | ‖p.2‖ < r ∧ f p.2 < p.1 ∧ p.1 < g p.2} =
      {p : ℝ × Euc m | ‖p.2‖ < r} ∩
        ({p : ℝ × Euc m | f p.2 < p.1} ∩ {p : ℝ × Euc m | p.1 < g p.2}) := by
    ext p; simp
  rw [heq]
  exact (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).inter
    ((isOpen_lt (hf.comp continuous_snd) continuous_fst).inter
      (isOpen_lt continuous_fst (hg.comp continuous_snd)))

private lemma isOpen_band_eq {m : ℕ} (r : ℝ) {f₀ f g₀ g : Euc m → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf_eq : ∀ u, ‖u‖ < r → f u = f₀ u) (hg_eq : ∀ u, ‖u‖ < r → g u = g₀ u) :
    IsOpen {p : ℝ × Euc m | ‖p.2‖ < r ∧ f₀ p.2 < p.1 ∧ p.1 < g₀ p.2} := by
  have heq : {p : ℝ × Euc m | ‖p.2‖ < r ∧ f₀ p.2 < p.1 ∧ p.1 < g₀ p.2} =
      {p : ℝ × Euc m | ‖p.2‖ < r ∧ f p.2 < p.1 ∧ p.1 < g p.2} := by
    ext p; simp only [mem_ofPred_eq]
    exact and_congr_right fun h1 ↦ by rw [hf_eq p.2 h1, hg_eq p.2 h1]
  rw [heq]
  exact isOpen_band_between r hf hg

private lemma contDiffOn_of_open_cover_four {m : ℕ}
    {U₁ U₂ U₃ U₄ : Set (ℝ × Euc m)}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hU₃ : IsOpen U₃) (hU₄ : IsOpen U₄)
    {F F₁ F₂ F₃ F₄ : ℝ × Euc m → ℝ × Euc m}
    (hF₁ : ContDiffOn ℝ ∞ F₁ U₁) (hF₂ : ContDiffOn ℝ ∞ F₂ U₂)
    (hF₃ : ContDiffOn ℝ ∞ F₃ U₃) (hF₄ : ContDiffOn ℝ ∞ F₄ U₄)
    (heq₁ : EqOn F F₁ U₁) (heq₂ : EqOn F F₂ U₂)
    (heq₃ : EqOn F F₃ U₃) (heq₄ : EqOn F F₄ U₄) :
    ContDiffOn ℝ ∞ F (U₁ ∪ U₂ ∪ U₃ ∪ U₄) := by
  intro p hp
  rcases hp with ((hp₁ | hp₂) | hp₃) | hp₄
  · exact ((hF₁.contDiffAt (hU₁.mem_nhds hp₁)).congr_of_eventuallyEq
      (eventually_of_mem (hU₁.mem_nhds hp₁) fun _ hq ↦ heq₁ hq)).contDiffWithinAt
  · exact ((hF₂.contDiffAt (hU₂.mem_nhds hp₂)).congr_of_eventuallyEq
      (eventually_of_mem (hU₂.mem_nhds hp₂) fun _ hq ↦ heq₂ hq)).contDiffWithinAt
  · exact ((hF₃.contDiffAt (hU₃.mem_nhds hp₃)).congr_of_eventuallyEq
      (eventually_of_mem (hU₃.mem_nhds hp₃) fun _ hq ↦ heq₃ hq)).contDiffWithinAt
  · exact ((hF₄.contDiffAt (hU₄.mem_nhds hp₄)).congr_of_eventuallyEq
      (eventually_of_mem (hU₄.mem_nhds hp₄) fun _ hq ↦ heq₄ hq)).contDiffWithinAt

end ChartTransport

/-! ### Section 3: Section 6 two-cap completion on connected closed manifolds -/

section TwoCapCompletion

private lemma exists_chart_twoCap_glue {d : ℕ} (hd : 1 ≤ d)
    {R ε τ : ℝ} (hR : 0 < R) (hε_pos : 0 < ε) (hε_R : ε < R)
    (hτ_pos : 0 < τ) (hτ_R : τ ≤ R / 4) (hτ_ε : τ ≤ ε / 4)
    {N₀ : Set (ℝ × Euc d)} (hN₀_open : IsOpen N₀)
    (hN₀_ball : N₀ ⊆ Manifold.euclidBall d (2 * R))
    (hN₀_caps : {p : ℝ × Euc d |
      p.2 ∈ Metric.closedBall (0 : Euc d) (Real.sqrt (R ^ 2 - τ ^ 2)) ∧
      (p.1 = Real.sqrt (R ^ 2 - ‖p.2‖ ^ 2) ∨ p.1 = -Real.sqrt (R ^ 2 - ‖p.2‖ ^ 2))} ⊆ N₀)
    {Y_chart Z_chart : ℝ × Euc d → ℝ × Euc d}
    (hYchart_cd : ContDiffOn ℝ ∞ Y_chart N₀) (hZchart_cd : ContDiffOn ℝ ∞ Z_chart N₀)
    (hN₀_br : ∀ p ∈ N₀,
      VectorField.mlieBracket 𝓘(ℝ, ℝ × Euc d) Y_chart Z_chart p = (1, 0))
    {U_wedge : Set (ℝ × Euc d)} (hUwedge_open : IsOpen U_wedge)
    (hUwedge_N₀ : U_wedge ⊆ N₀)
    (hUwedge_def : U_wedge =
      {p : ℝ × Euc d | |p.1| < ε ∧ R - ε < ‖p.2‖ ∧ ‖p.2‖ < R + ε} ∩ Manifold.euclidBall d (2 * R))
    (hUwedge_ref : ∀ p ∈ U_wedge, Y_chart p = (1, 0) ∧ Z_chart p = (p.1, 0)) :
    ∃ (O_in : Set (ℝ × Euc d)) (Y_in Z_in : ℝ × Euc d → ℝ × Euc d),
      IsOpen O_in ∧
      O_in ⊆ Manifold.euclidBall d (2 * R) ∧
      Manifold.euclidClosedBall d R ⊆ O_in ∧
      ContDiffOn ℝ ∞ Y_in O_in ∧
      ContDiffOn ℝ ∞ Z_in O_in ∧
      (∀ p ∈ O_in, VectorField.mlieBracket 𝓘(ℝ, ℝ × Euc d) Y_in Z_in p = (1, 0)) ∧
      (∀ p ∈ O_in, R ^ 2 < p.1 ^ 2 + ‖p.2‖ ^ 2 →
        Y_in p = Y_chart p ∧ Z_in p = Z_chart p) := by
  let a : ℝ := Real.sqrt (R ^ 2 - τ ^ 2)
  have ha_sq : a ^ 2 = R ^ 2 - τ ^ 2 := Real.sq_sqrt (by nlinarith)
  have ha_pos : 0 < a := Real.sqrt_pos.2 (by nlinarith)
  have ha_lt_R : a < R := by
    have hsq : a ^ 2 < R ^ 2 := by linarith [sq_pos_of_pos hτ_pos]
    nlinarith
  have hR_sub_a_lt_τ : R - a < τ := by
    have hsq : (R - τ) ^ 2 < a ^ 2 := by nlinarith
    nlinarith
  let U_g : Set (Euc d) := Metric.ball 0 R
  let q : Euc d → ℝ := fun u ↦ Real.sqrt (R ^ 2 - ‖u‖ ^ 2)
  have hq_cont : Continuous q :=
    Real.continuous_sqrt.comp (continuous_const.sub ((continuous_norm).pow 2))
  have hnorm_sum : ∀ u : Euc d, ‖u‖ ^ 2 = ∑ i : Fin d, (EuclideanSpace.proj i u) ^ 2 := fun u ↦ by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]; rfl
  have hq_cd : ContDiffOn ℝ ∞ q U_g := by
    have hfn : ContDiff ℝ ∞ (fun u : Euc d ↦ R ^ 2 - ∑ i : Fin d, (EuclideanSpace.proj i u) ^ 2) :=
      contDiff_const.sub
        (ContDiff.sum fun i _ ↦ (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).contDiff.pow 2)
    have hq_eq : q = fun u : Euc d ↦
        Real.sqrt (R ^ 2 - ∑ i : Fin d, (EuclideanSpace.proj i u) ^ 2) := by
      funext u; dsimp [q]; rw [hnorm_sum u]; rfl
    rw [hq_eq]
    refine ContDiffOn.sqrt hfn.contDiffOn fun u hu ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hu
    rw [← hnorm_sum u]
    have hsq : ‖u‖ ^ 2 < R ^ 2 := by nlinarith only [hu, norm_nonneg u]
    linarith
  have hq_sq : ∀ u : Euc d, ‖u‖ ≤ R → (q u) ^ 2 = R ^ 2 - ‖u‖ ^ 2 := fun u hu ↦
    Real.sq_sqrt (by nlinarith only [hu, norm_nonneg u])
  have hq_le_R : ∀ u : Euc d, ‖u‖ ≤ R → q u ≤ R := fun u hu ↦ by
    have hsq : (q u) ^ 2 ≤ R ^ 2 := by
      rw [hq_sq u hu]; nlinarith only [norm_nonneg u]
    nlinarith only [hsq, hR, Real.sqrt_nonneg (R ^ 2 - ‖u‖ ^ 2)]
  have hball_a_Ug : Metric.closedBall (0 : Euc d) a ⊆ U_g :=
    Metric.closedBall_subset_ball ha_lt_R
  have hΓ_N_N₀ : {p : ℝ × Euc d | p.2 ∈ Metric.closedBall (0 : Euc d) a ∧ p.1 = q p.2} ⊆ N₀ :=
    fun p hp ↦ hN₀_caps ⟨hp.1, Or.inl hp.2⟩
  have hΓ_S_N₀ : {p : ℝ × Euc d | p.2 ∈ Metric.closedBall (0 : Euc d) a ∧ p.1 = -q p.2} ⊆ N₀ :=
    fun p hp ↦ hN₀_caps ⟨hp.1, Or.inr hp.2⟩
  have hRim_W : ∀ p : ℝ × Euc d, p.2 ∈ Metric.sphere (0 : Euc d) a →
      (p.1 = q p.2 ∨ p.1 = -q p.2) → p ∈ U_wedge := by
    intro p hp2 hp1
    rw [Metric.mem_sphere, dist_zero_right] at hp2
    have hq_val : q p.2 = τ := by
      have hsq : (q p.2) ^ 2 = τ ^ 2 := by rw [hq_sq p.2 (hp2 ▸ ha_lt_R.le), hp2, ha_sq]; ring
      nlinarith only [hsq, hτ_pos, Real.sqrt_nonneg (R ^ 2 - ‖p.2‖ ^ 2)]
    have hp1_abs : |p.1| = τ := by
      rcases hp1 with h | h <;> rw [h, hq_val]
      · exact abs_of_pos hτ_pos
      · rw [abs_neg]; exact abs_of_pos hτ_pos
    rw [hUwedge_def]
    refine ⟨⟨by linarith, by linarith, by linarith⟩, ?_⟩
    rw [Manifold.mem_euclidBall_iff]
    have hnorm_sq : p.1 ^ 2 + ‖p.2‖ ^ 2 = R ^ 2 := by
      rcases hp1 with h | h <;> rw [h, hq_val, hp2, ha_sq] <;> ring
    nlinarith only [hnorm_sq, hR]
  let H_cap : ℝ := τ / 4
  have hH_cap : 0 < H_cap := by dsimp [H_cap]; linarith
  obtain ⟨Y_N, Z_N, U_cyl_N, δ_r_N, δ_u_N, hδrN_pos, hδrN_H, hδuN_pos, hδuN_a,
      hballN_Ug, _, _, _, hYN_cd, hZN_cd, hBr_N, hN_bot, hN_top, hN_lat⟩ :=
    VectorField.exists_graphConnector hd ha_pos Metric.isOpen_ball hball_a_Ug hq_cd hN₀_open hΓ_N_N₀
      hYchart_cd hZchart_cd hN₀_br hUwedge_open
      (fun p hp ↦ hRim_W p hp.1 (Or.inl hp.2)) hUwedge_ref (Or.inr rfl) hH_cap
  obtain ⟨Y_S, Z_S, U_cyl_S, δ_r_S, δ_u_S, hδrS_pos, hδrS_H, hδuS_pos, hδuS_a,
      hballS_Ug, _, _, _, hYS_cd, hZS_cd, hBr_S, hS_bot, hS_top, hS_lat⟩ :=
    VectorField.exists_graphConnector hd ha_pos Metric.isOpen_ball hball_a_Ug hq_cd.neg hN₀_open
      hΓ_S_N₀ hYchart_cd hZchart_cd hN₀_br hUwedge_open
      (fun p hp ↦ hRim_W p hp.1 (Or.inr hp.2)) hUwedge_ref (Or.inl rfl) hH_cap
  let r_half : ℝ := Real.sqrt (R ^ 2 - (τ / 2) ^ 2)
  have hrhalf_sq : r_half ^ 2 = R ^ 2 - (τ / 2) ^ 2 :=
    Real.sq_sqrt (by nlinarith only [hτ_pos, hτ_R])
  have ha_lt_rhalf : a < r_half := by
    have hsq : a ^ 2 < r_half ^ 2 := by
      rw [ha_sq, hrhalf_sq]; nlinarith only [hτ_pos]
    nlinarith only [hsq, Real.sqrt_nonneg (R ^ 2 - (τ / 2) ^ 2)]
  have hrhalf_lt_R : r_half < R := by
    have hsq : r_half ^ 2 < R ^ 2 := by
      rw [hrhalf_sq]; nlinarith only [hτ_pos]
    nlinarith only [hsq, hR, Real.sqrt_nonneg (R ^ 2 - (τ / 2) ^ 2)]
  let r_cap : ℝ := min (min (a + δ_u_N) (a + δ_u_S)) r_half
  have ha_lt_rcap : a < r_cap :=
    lt_min (lt_min (by linarith) (by linarith)) ha_lt_rhalf
  have hrcap_le_N : r_cap ≤ a + δ_u_N := (min_le_left _ _).trans (min_le_left _ _)
  have hrcap_le_S : r_cap ≤ a + δ_u_S := (min_le_left _ _).trans (min_le_right _ _)
  have hrcap_lt_rhalf : r_cap ≤ r_half := min_le_right _ _
  have hrcap_lt_R : r_cap < R := lt_of_le_of_lt hrcap_lt_rhalf hrhalf_lt_R
  have hq_gt_half_τ : ∀ u : Euc d, ‖u‖ < r_cap → τ / 2 < q u := by
    intro u hu
    have huR : ‖u‖ ≤ R := (hu.trans hrcap_lt_R).le
    have hsq : (τ / 2) ^ 2 < (q u) ^ 2 := by
      rw [hq_sq u huR]
      have hu_rh : ‖u‖ ^ 2 < r_half ^ 2 := by
        nlinarith only [hu, hrcap_lt_rhalf, norm_nonneg u]
      linarith
    nlinarith only [hsq, hτ_pos, Real.sqrt_nonneg (R ^ 2 - ‖u‖ ^ 2)]
  let O_N : Set (ℝ × Euc d) :=
    {p | ‖p.2‖ < r_cap ∧ q p.2 - H_cap - δ_r_N < p.1 ∧ p.1 < q p.2 + δ_r_N}
  let O_S : Set (ℝ × Euc d) :=
    {p | ‖p.2‖ < r_cap ∧ -q p.2 - δ_r_S < p.1 ∧ p.1 < -q p.2 + H_cap + δ_r_S}
  let O_C : Set (ℝ × Euc d) :=
    {p | ‖p.2‖ < r_cap ∧
      -(q p.2 - H_cap + δ_r_S / 2) < p.1 ∧ p.1 < q p.2 - H_cap + δ_r_N / 2}
  let δ_min : ℝ := min δ_r_N δ_r_S
  let δ_u_min : ℝ := min δ_u_N δ_u_S
  have hδmin_pos : 0 < δ_min := lt_min hδrN_pos hδrS_pos
  have hδumin_pos : 0 < δ_u_min := lt_min hδuN_pos hδuS_pos
  let O_W : Set (ℝ × Euc d) :=
    {p | a - δ_u_min < ‖p.2‖ ∧ p.1 ^ 2 + ‖p.2‖ ^ 2 < (R + δ_min / 2) ^ 2} ∩ U_wedge
  have hON_open : IsOpen O_N :=
    isOpen_band_between r_cap ((hq_cont.sub continuous_const).sub continuous_const)
      (hq_cont.add continuous_const)
  have hOS_open : IsOpen O_S :=
    isOpen_band_between r_cap (hq_cont.neg.sub continuous_const)
      ((hq_cont.neg.add continuous_const).add continuous_const)
  have hOC_open : IsOpen O_C :=
    isOpen_band_between r_cap ((hq_cont.sub continuous_const).add continuous_const).neg
      ((hq_cont.sub continuous_const).add continuous_const)
  have hOW_open : IsOpen O_W :=
    ((isOpen_lt continuous_const (continuous_norm.comp continuous_snd)).inter
      (isOpen_lt ((continuous_fst.pow 2).add ((continuous_norm.comp continuous_snd).pow 2))
        continuous_const)).inter hUwedge_open
  have hON_sub_cyl : O_N ⊆ U_cyl_N := by
    intro p ⟨hu, hlo, hhi⟩
    apply ‹{p : ℝ × Euc d | p.2 ∈ Metric.ball 0 (a + δ_u_N) ∧
      (-1 : ℝ) * (p.1 - q p.2) ∈ Set.Ioo (-δ_r_N) (H_cap + δ_r_N)} ⊆ U_cyl_N›
    refine ⟨Metric.mem_ball.2 (by rw [dist_zero_right]; exact hu.trans_le hrcap_le_N), ?_⟩
    exact ⟨by linarith, by linarith⟩
  have hOS_sub_cyl : O_S ⊆ U_cyl_S := by
    intro p ⟨hu, hlo, hhi⟩
    apply ‹{p : ℝ × Euc d | p.2 ∈ Metric.ball 0 (a + δ_u_S) ∧
      (1 : ℝ) * (p.1 - (-q p.2)) ∈ Set.Ioo (-δ_r_S) (H_cap + δ_r_S)} ⊆ U_cyl_S›
    refine ⟨Metric.mem_ball.2 (by rw [dist_zero_right]; exact hu.trans_le hrcap_le_S), ?_⟩
    exact ⟨by linarith, by linarith⟩
  have hON_OS_disj : ∀ p, p ∈ O_N → p ∈ O_S → False := by
    intro p ⟨hu_N, hlo_N, _⟩ ⟨_, _, hhi_S⟩
    have hq := hq_gt_half_τ p.2 hu_N
    have hH_eq : H_cap = τ / 4 := rfl
    linarith
  have hON_OC_agree : ∀ p, p ∈ O_N → p ∈ O_C → Y_N p = (1, 0) ∧ Z_N p = (p.1, 0) := by
    intro p hpN hpC
    refine hN_top p
      (Metric.mem_ball.2 (by rw [dist_zero_right]; exact hpN.1.trans_le hrcap_le_N)) ?_
    exact ⟨by linarith [hpC.2.2], by linarith [hpN.2.1]⟩
  have hOS_OC_agree : ∀ p, p ∈ O_S → p ∈ O_C → Y_S p = (1, 0) ∧ Z_S p = (p.1, 0) := by
    intro p hpS hpC
    refine hS_top p
      (Metric.mem_ball.2 (by rw [dist_zero_right]; exact hpS.1.trans_le hrcap_le_S)) ?_
    exact ⟨by linarith [hpC.2.1], by linarith [hpS.2.2]⟩
  have hON_OW_agree : ∀ p, p ∈ O_N → p ∈ O_W →
      Y_N p = Y_chart p ∧ Z_N p = Z_chart p := by
    intro p hpN hpW
    have hlat := hN_lat p (by rw [dist_zero_right]; linarith [hpW.1.1, min_le_left δ_u_N δ_u_S])
      (Metric.mem_ball.2 (by rw [dist_zero_right]; exact hpN.1.trans_le hrcap_le_N))
      ⟨by linarith [hpN.2.2], by linarith [hpN.2.1]⟩
    obtain ⟨hYc, hZc⟩ := hUwedge_ref p hpW.2
    exact ⟨hlat.1.trans hYc.symm, hlat.2.trans hZc.symm⟩
  have hOS_OW_agree : ∀ p, p ∈ O_S → p ∈ O_W →
      Y_S p = Y_chart p ∧ Z_S p = Z_chart p := by
    intro p hpS hpW
    have hlat := hS_lat p (by rw [dist_zero_right]; linarith [hpW.1.1, min_le_right δ_u_N δ_u_S])
      (Metric.mem_ball.2 (by rw [dist_zero_right]; exact hpS.1.trans_le hrcap_le_S))
      ⟨by linarith [hpS.2.1], by linarith [hpS.2.2]⟩
    obtain ⟨hYc, hZc⟩ := hUwedge_ref p hpW.2
    exact ⟨hlat.1.trans hYc.symm, hlat.2.trans hZc.symm⟩
  let O_in : Set (ℝ × Euc d) := O_N ∪ O_S ∪ O_C ∪ O_W
  let Y_in : ℝ × Euc d → ℝ × Euc d := fun p ↦
    if p ∈ O_N then Y_N p else if p ∈ O_S then Y_S p else if p ∈ O_C then (1, 0) else Y_chart p
  let Z_in : ℝ × Euc d → ℝ × Euc d := fun p ↦
    if p ∈ O_N then Z_N p else if p ∈ O_S then Z_S p else if p ∈ O_C then (p.1, 0) else Z_chart p
  have hEq_ON : EqOn Y_in Y_N O_N ∧ EqOn Z_in Z_N O_N :=
    ⟨fun _ hp ↦ ite_eq_left_iff.mpr fun h ↦ (h hp).elim,
     fun _ hp ↦ ite_eq_left_iff.mpr fun h ↦ (h hp).elim⟩
  have hEq_OS : EqOn Y_in Y_S O_S ∧ EqOn Z_in Z_S O_S := by
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · dsimp [Y_in]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hON_OS_disj p h hp).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hp).elim)]
    · dsimp [Z_in]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hON_OS_disj p h hp).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hp).elim)]
  have hEq_OC : EqOn Y_in (fun _ ↦ (1, 0)) O_C ∧ EqOn Z_in (fun p ↦ (p.1, 0)) O_C := by
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · dsimp [Y_in]; split_ifs with hN hS
      · exact (hON_OC_agree p hN hp).1
      · exact (hOS_OC_agree p hS hp).1
      · rfl
    · dsimp [Z_in]; split_ifs with hN hS
      · exact (hON_OC_agree p hN hp).2
      · exact (hOS_OC_agree p hS hp).2
      · rfl
  have hEq_OW : EqOn Y_in Y_chart O_W ∧ EqOn Z_in Z_chart O_W := by
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · dsimp [Y_in]; split_ifs with hN hS hC
      · exact (hON_OW_agree p hN hp).1
      · exact (hOS_OW_agree p hS hp).1
      · exact (hUwedge_ref p hp.2).1.symm
      · rfl
    · dsimp [Z_in]; split_ifs with hN hS hC
      · exact (hON_OW_agree p hN hp).2
      · exact (hOS_OW_agree p hS hp).2
      · exact (hUwedge_ref p hp.2).2.symm
      · rfl
  have hOW_N₀ : O_W ⊆ N₀ := inter_subset_right.trans hUwedge_N₀
  refine ⟨O_in, Y_in, Z_in, ((hON_open.union hOS_open).union hOC_open).union hOW_open,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases hp with ((hpN | hpS) | hpC) | hpW
    · obtain ⟨hu_N, hlo_N, hhi_N⟩ := hpN
      rw [Manifold.mem_euclidBall_iff]
      have huR : ‖p.2‖ ≤ R := (hu_N.trans hrcap_lt_R).le
      have hqR := hq_le_R p.2 huR
      have hqτ := hq_gt_half_τ p.2 hu_N
      have hH_eq : H_cap = τ / 4 := rfl
      have hδN_lt : δ_r_N < τ / 8 := by linarith
      have hp1_pos : 0 < p.1 := by linarith
      have hp1_lt : p.1 < 5 * R / 4 := by linarith
      nlinarith only [hR, hp1_pos, hp1_lt, huR, norm_nonneg p.2]
    · obtain ⟨hu_S, hlo_S, hhi_S⟩ := hpS
      rw [Manifold.mem_euclidBall_iff]
      have huR : ‖p.2‖ ≤ R := (hu_S.trans hrcap_lt_R).le
      have hqR := hq_le_R p.2 huR
      have hqτ := hq_gt_half_τ p.2 hu_S
      have hH_eq : H_cap = τ / 4 := rfl
      have hδS_lt : δ_r_S < τ / 8 := by linarith
      have hp1_neg : p.1 < 0 := by linarith
      have hp1_gt : -(5 * R / 4) < p.1 := by linarith
      nlinarith only [hR, hp1_neg, hp1_gt, huR, norm_nonneg p.2]
    · obtain ⟨hu_C, hlo_C, hhi_C⟩ := hpC
      rw [Manifold.mem_euclidBall_iff]
      have huR : ‖p.2‖ ≤ R := (hu_C.trans hrcap_lt_R).le
      have hqR := hq_le_R p.2 huR
      have hH_eq : H_cap = τ / 4 := rfl
      have hδN_lt : δ_r_N < τ / 8 := by linarith
      have hδS_lt : δ_r_S < τ / 8 := by linarith
      have hp1_lo : -R < p.1 := by linarith
      have hp1_hi : p.1 < R := by linarith
      nlinarith only [hR, hp1_lo, hp1_hi, huR, norm_nonneg p.2]
    · exact hN₀_ball (hOW_N₀ hpW)
  · intro p hp
    have hp_le : p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2 := (Manifold.mem_euclidClosedBall_iff d R p).1 hp
    by_cases hua : ‖p.2‖ ≤ a
    · have hu_rcap : ‖p.2‖ < r_cap := hua.trans_lt ha_lt_rcap
      have huR : ‖p.2‖ ≤ R := hua.trans ha_lt_R.le
      have hq_nonneg : 0 ≤ q p.2 := Real.sqrt_nonneg _
      have hp1_sq : p.1 ^ 2 ≤ (q p.2) ^ 2 := by rw [hq_sq p.2 huR]; linarith
      have hp1_lo : -q p.2 ≤ p.1 := by nlinarith only [hp1_sq, hq_nonneg]
      have hp1_hi : p.1 ≤ q p.2 := by nlinarith only [hp1_sq, hq_nonneg]
      by_cases htop : q p.2 - H_cap < p.1
      · exact Or.inl (Or.inl (Or.inl ⟨hu_rcap, by linarith, by linarith⟩))
      · by_cases hbot : p.1 < -q p.2 + H_cap
        · exact Or.inl (Or.inl (Or.inr ⟨hu_rcap, by linarith, by linarith⟩))
        · exact Or.inl (Or.inr ⟨hu_rcap, by linarith, by linarith⟩)
    · push Not at hua
      have huR : ‖p.2‖ ≤ R := by nlinarith only [hp_le, hR, norm_nonneg p.2]
      have hp1_sq : p.1 ^ 2 < τ ^ 2 := by nlinarith only [hp_le, hua, ha_pos, ha_sq]
      have hp1_abs : |p.1| < τ :=
        abs_lt.2 ⟨by nlinarith only [hp1_sq, hτ_pos], by nlinarith only [hp1_sq, hτ_pos]⟩
      have hpW : p ∈ U_wedge := hUwedge_def.symm ▸
        ⟨⟨by linarith, by linarith, by linarith⟩,
         (Manifold.mem_euclidBall_iff d (2 * R) p).2 (by nlinarith only [hp_le, hR])⟩
      exact Or.inr ⟨⟨by linarith, by nlinarith only [hp_le, hR, hδmin_pos]⟩, hpW⟩
  · exact contDiffOn_of_open_cover_four hON_open hOS_open hOC_open hOW_open
      (hYN_cd.mono hON_sub_cyl) (hYS_cd.mono hOS_sub_cyl) contDiffOn_const
      (hYchart_cd.mono hOW_N₀) hEq_ON.1 hEq_OS.1 hEq_OC.1 hEq_OW.1
  · exact contDiffOn_of_open_cover_four hON_open hOS_open hOC_open hOW_open
      (hZN_cd.mono hON_sub_cyl) (hZS_cd.mono hOS_sub_cyl)
      (((contDiff_fst : ContDiff ℝ ∞ (fun p : ℝ × Euc d ↦ p.1)).contDiffOn).prodMk
        contDiffOn_const)
      (hZchart_cd.mono hOW_N₀) hEq_ON.2 hEq_OS.2 hEq_OC.2 hEq_OW.2
  · intro p hp
    rcases hp with ((hpN | hpS) | hpC) | hpW
    · have hevY : Y_in =ᶠ[𝓝 p] Y_N :=
        eventuallyEq_of_mem (hON_open.mem_nhds hpN) hEq_ON.1
      have hevZ : Z_in =ᶠ[𝓝 p] Z_N :=
        eventuallyEq_of_mem (hON_open.mem_nhds hpN) hEq_ON.2
      rw [hevY.mlieBracket_vectorField_eq hevZ]
      exact hBr_N p (hON_sub_cyl hpN)
    · have hevY : Y_in =ᶠ[𝓝 p] Y_S :=
        eventuallyEq_of_mem (hOS_open.mem_nhds hpS) hEq_OS.1
      have hevZ : Z_in =ᶠ[𝓝 p] Z_S :=
        eventuallyEq_of_mem (hOS_open.mem_nhds hpS) hEq_OS.2
      rw [hevY.mlieBracket_vectorField_eq hevZ]
      exact hBr_S p (hOS_sub_cyl hpS)
    · have hevY : Y_in =ᶠ[𝓝 p] fun _ ↦ (1, 0) :=
        eventuallyEq_of_mem (hOC_open.mem_nhds hpC) hEq_OC.1
      have hevZ : Z_in =ᶠ[𝓝 p] fun q ↦ (q.1, 0) :=
        eventuallyEq_of_mem (hOC_open.mem_nhds hpC) hEq_OC.2
      rw [hevY.mlieBracket_vectorField_eq hevZ]
      exact mlieBracket_refPair_chart p
    · have hevY : Y_in =ᶠ[𝓝 p] Y_chart :=
        eventuallyEq_of_mem (hOW_open.mem_nhds hpW) hEq_OW.1
      have hevZ : Z_in =ᶠ[𝓝 p] Z_chart :=
        eventuallyEq_of_mem (hOW_open.mem_nhds hpW) hEq_OW.2
      rw [hevY.mlieBracket_vectorField_eq hevZ]
      exact hN₀_br p (hOW_N₀ hpW)
  · intro p hp hgt
    rcases hp with ((hpN | hpS) | hpC) | hpW
    · obtain ⟨hu_N, hlo_N, hhi_N⟩ := hpN
      have huR : ‖p.2‖ ≤ R := (hu_N.trans hrcap_lt_R).le
      have hqτ := hq_gt_half_τ p.2 hu_N
      have hH_eq : H_cap = τ / 4 := rfl
      have hδN_lt : δ_r_N < τ / 8 := by linarith
      have hp1_pos : 0 < p.1 := by linarith
      have hq_pos : 0 < q p.2 := by linarith
      have hq_lt_p1 : q p.2 < p.1 := by
        have hsq : (q p.2) ^ 2 < p.1 ^ 2 := by rw [hq_sq p.2 huR]; linarith
        nlinarith only [hsq, hp1_pos, hq_pos]
      obtain ⟨_, hYN, hZN⟩ := hN_bot p
        (Metric.mem_ball.2 (by rw [dist_zero_right]; exact hu_N.trans_le hrcap_le_N))
        ⟨by linarith, by linarith⟩
      exact ⟨(hEq_ON.1 ⟨hu_N, hlo_N, hhi_N⟩).trans hYN,
        (hEq_ON.2 ⟨hu_N, hlo_N, hhi_N⟩).trans hZN⟩
    · obtain ⟨hu_S, hlo_S, hhi_S⟩ := hpS
      have huR : ‖p.2‖ ≤ R := (hu_S.trans hrcap_lt_R).le
      have hqτ := hq_gt_half_τ p.2 hu_S
      have hH_eq : H_cap = τ / 4 := rfl
      have hδS_lt : δ_r_S < τ / 8 := by linarith
      have hp1_neg : p.1 < 0 := by linarith
      have hq_pos : 0 < q p.2 := by linarith
      have hp1_lt_negq : p.1 < -q p.2 := by
        have hsq : (q p.2) ^ 2 < p.1 ^ 2 := by rw [hq_sq p.2 huR]; linarith
        nlinarith only [hsq, hp1_neg, hq_pos]
      obtain ⟨_, hYS, hZS⟩ := hS_bot p
        (Metric.mem_ball.2 (by rw [dist_zero_right]; exact hu_S.trans_le hrcap_le_S))
        ⟨by linarith, by linarith⟩
      exact ⟨(hEq_OS.1 ⟨hu_S, hlo_S, hhi_S⟩).trans hYS,
        (hEq_OS.2 ⟨hu_S, hlo_S, hhi_S⟩).trans hZS⟩
    · exfalso
      obtain ⟨hu_C, hlo_C, hhi_C⟩ := hpC
      have huR : ‖p.2‖ ≤ R := (hu_C.trans hrcap_lt_R).le
      have hqτ := hq_gt_half_τ p.2 hu_C
      have hH_eq : H_cap = τ / 4 := rfl
      have hδN_lt : δ_r_N < τ / 8 := by linarith
      have hδS_lt : δ_r_S < τ / 8 := by linarith
      have hp1_lo : -q p.2 < p.1 := by linarith
      have hp1_hi : p.1 < q p.2 := by linarith
      have hq_pos : 0 < q p.2 := by linarith
      have hp1_sq : p.1 ^ 2 < (q p.2) ^ 2 := by nlinarith only [hp1_lo, hp1_hi, hq_pos]
      rw [hq_sq p.2 huR] at hp1_sq
      linarith
    · exact ⟨hEq_OW.1 hpW, hEq_OW.2 hpW⟩

private lemma exists_mlieBracket_eq_of_connected_of_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {d : ℕ} (hd : 1 ≤ d) (hdim : Module.finrank ℝ E = d + 1)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    {x₀ : M} (hx₀ : X x₀ ≠ 0) :
    ∃ Y Z : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯,
      VectorField.mlieBracket I Y Z = ⇑X := by
  classical
  have : FiniteDimensional ℝ E := Manifold.finiteDimensional_of_compact_boundaryless I M
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨R, ψ, hR, hψ_smooth, hψ_inv, hψ_ball, hX_chart⟩ :=
    exists_flowBox_chart hd hdim X (x₀ := x₀) hx₀
  obtain ⟨Y₀, Z₀, hExt_br, hExt_ref⟩ :=
    VectorField.exists_exterior_solution hd hR ψ hψ_smooth hψ_inv hψ_ball X hX_chart
  obtain ⟨U_ext, hUext_open, hCompl_Uext, hY₀Z₀_br⟩ := mem_nhdsSet_iff_exists.1 hExt_br
  obtain ⟨V_ref, hVref_open, hEq_Vref, hY₀Z₀_ref⟩ := mem_nhdsSet_iff_exists.1 hExt_ref
  have hBall2R_tgt : Manifold.euclidBall d (2 * R) ⊆ ψ.target := fun p hp ↦ by
    apply hψ_ball
    rw [Manifold.mem_euclidBall_iff] at hp
    rw [Manifold.mem_euclidClosedBall_iff]
    exact hp.le
  let N₀ : Set (ℝ × Euc d) := Manifold.euclidBall d (2 * R) ∩ ψ '' (ψ.source ∩ U_ext)
  have hN₀_open : IsOpen N₀ :=
    (Manifold.isOpen_euclidBall d (2 * R)).inter
      (ψ.isOpen_image_of_subset_source (ψ.open_source.inter hUext_open) inter_subset_left)
  have hN₀_symm : ∀ p ∈ N₀, ψ.symm p ∈ ψ.source ∩ U_ext := by
    rintro p ⟨_, y, ⟨hy_src, hy_ext⟩, rfl⟩
    rw [ψ.left_inv hy_src]
    exact ⟨hy_src, hy_ext⟩
  have hmem_N₀ : ∀ p ∈ Manifold.euclidBall d (2 * R), ψ.symm p ∈ U_ext → p ∈ N₀ := by
    intro p hp hsymm
    have hp_tgt := hBall2R_tgt hp
    exact ⟨hp, ψ.symm p, ⟨ψ.map_target hp_tgt, hsymm⟩, ψ.right_inv hp_tgt⟩
  let Y_chart : ℝ × Euc d → ℝ × Euc d :=
    VectorField.mpullback 𝓘(ℝ, ℝ × Euc d) I ψ.symm Y₀
  let Z_chart : ℝ × Euc d → ℝ × Euc d :=
    VectorField.mpullback 𝓘(ℝ, ℝ × Euc d) I ψ.symm Z₀
  have hYchart_cd : ContDiffOn ℝ ∞ Y_chart N₀ :=
    (contDiffOn_mpullback_chart_symm ψ hψ_smooth hψ_inv Y₀).mono
      (inter_subset_left.trans hBall2R_tgt)
  have hZchart_cd : ContDiffOn ℝ ∞ Z_chart N₀ :=
    (contDiffOn_mpullback_chart_symm ψ hψ_smooth hψ_inv Z₀).mono
      (inter_subset_left.trans hBall2R_tgt)
  have hN₀_br : ∀ p ∈ N₀,
      VectorField.mlieBracket 𝓘(ℝ, ℝ × Euc d) Y_chart Z_chart p = (1, 0) := by
    intro p hp
    have hp_tgt := hBall2R_tgt hp.1
    have hsymm := hN₀_symm p hp
    rw [mlieBracket_mpullback_chart_symm ψ hψ_smooth hψ_inv Y₀ Z₀ hp_tgt,
      hY₀Z₀_br hsymm.2, hX_chart (ψ.symm p) hsymm.1]
  let W_A : Set (ℝ × Euc d) :=
    Manifold.euclidBall d (2 * R) ∩ ψ '' (ψ.source ∩ (V_ref ∩ U_ext))
  have hWA_open : IsOpen W_A :=
    (Manifold.isOpen_euclidBall d (2 * R)).inter
      (ψ.isOpen_image_of_subset_source
        (ψ.open_source.inter (hVref_open.inter hUext_open)) inter_subset_left)
  have hWA_N₀ : W_A ⊆ N₀ := by
    rintro p ⟨hp_ball, y, ⟨hy_src, _, hy_ext⟩, rfl⟩
    exact ⟨hp_ball, y, ⟨hy_src, hy_ext⟩, rfl⟩
  have hNot_ball_half : ∀ p : ℝ × Euc d, p ∈ ψ.target →
      R ^ 2 ≤ p.1 ^ 2 + ‖p.2‖ ^ 2 → ψ.symm p ∈ U_ext := by
    intro p hp_tgt hpR
    apply hCompl_Uext
    rintro ⟨q, hq_ball, hq_eq⟩
    have hq_ball' : q.1 ^ 2 + ‖q.2‖ ^ 2 < (R / 2) ^ 2 :=
      (Manifold.mem_euclidBall_iff d (R / 2) q).1 hq_ball
    have hq_tgt : q ∈ ψ.target := hBall2R_tgt <|
      (Manifold.mem_euclidBall_iff d (2 * R) q).2 (by nlinarith)
    have hpq : p = q := by
      calc p = ψ (ψ.symm p) := (ψ.right_inv hp_tgt).symm
        _ = ψ (ψ.symm q) := congrArg ψ hq_eq.symm
        _ = q := ψ.right_inv hq_tgt
    subst hpq
    nlinarith
  have hEq_WA : Manifold.equatorSet d R ⊆ W_A := by
    intro p hp
    rw [Manifold.mem_equatorSet_iff] at hp
    have hp_ball : p ∈ Manifold.euclidBall d (2 * R) := by
      rw [Manifold.mem_euclidBall_iff, hp.1, hp.2]; nlinarith
    have hp_tgt : p ∈ ψ.target := hBall2R_tgt hp_ball
    have hsymm_V : ψ.symm p ∈ V_ref := hEq_Vref ⟨p, (Manifold.mem_equatorSet_iff d R p).2 hp, rfl⟩
    have hsymm_ext : ψ.symm p ∈ U_ext := hNot_ball_half p hp_tgt (by rw [hp.1, hp.2]; nlinarith)
    exact ⟨hp_ball, ψ.symm p, ⟨ψ.map_target hp_tgt, hsymm_V, hsymm_ext⟩, ψ.right_inv hp_tgt⟩
  have hEq_prod : ({0} : Set ℝ) ×ˢ Metric.sphere (0 : Euc d) R = Manifold.equatorSet d R := by
    ext p
    simp only [mem_prod, mem_singleton_iff, Metric.mem_sphere, dist_zero_right,
      Manifold.mem_equatorSet_iff]
  obtain ⟨U₁, U₂, hU₁_open, hU₂_open, h0_U₁, hSph_U₂, hProd_WA⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere (0 : Euc d) R) hWA_open
      (hEq_prod.symm ▸ hEq_WA)
  obtain ⟨ε₁, hε₁_pos, hBall_U₁⟩ := Metric.isOpen_iff.1 hU₁_open 0 (h0_U₁ rfl)
  obtain ⟨ε₂, hε₂_pos, hThick_U₂⟩ :=
    (isCompact_sphere (0 : Euc d) R).exists_thickening_subset_open hU₂_open hSph_U₂
  let ε : ℝ := min (min ε₁ ε₂) (R / 2)
  have hε_pos : 0 < ε := lt_min (lt_min hε₁_pos hε₂_pos) (by linarith)
  have hε_le_1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε_le_2 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hε_R : ε < R := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let U_wedge : Set (ℝ × Euc d) :=
    {p : ℝ × Euc d | |p.1| < ε ∧ R - ε < ‖p.2‖ ∧ ‖p.2‖ < R + ε} ∩ Manifold.euclidBall d (2 * R)
  have hUwedge_open : IsOpen U_wedge :=
    ((isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_norm.comp continuous_snd)).inter
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const))).inter
      (Manifold.isOpen_euclidBall d (2 * R))
  have hUwedge_WA : U_wedge ⊆ W_A := by
    intro p ⟨⟨hp1, hp2_lo, hp2_hi⟩, _⟩
    apply hProd_WA
    refine ⟨hBall_U₁ (Metric.mem_ball.2 ?_), hThick_U₂ (Metric.mem_thickening_iff.2 ?_)⟩
    · rw [Real.dist_eq, sub_zero]; exact hp1.trans_le hε_le_1
    · by_cases hu0 : p.2 = 0
      · let e₀ : Euc d := EuclideanSpace.single ⟨0, by omega⟩ 1
        have he₀ : ‖e₀‖ = 1 := by simp [e₀]
        refine ⟨R • e₀, ?_, ?_⟩
        · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le, he₀,
            mul_one]
        · rw [hu0, dist_zero_left, norm_smul, Real.norm_of_nonneg hR.le, he₀, mul_one]
          rw [hu0, norm_zero] at hp2_lo
          linarith
      · have hu_pos : 0 < ‖p.2‖ := norm_pos_iff.2 hu0
        refine ⟨(R / ‖p.2‖) • p.2, ?_, ?_⟩
        · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
            div_mul_cancel₀ _ hu_pos.ne']
        · have hsub : p.2 - (R / ‖p.2‖) • p.2 = (1 - R / ‖p.2‖) • p.2 := by
            rw [sub_smul, one_smul]
          rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs]
          have h1 : (1 - R / ‖p.2‖) * ‖p.2‖ = ‖p.2‖ - R := by
            rw [sub_mul, one_mul, div_mul_cancel₀ _ hu_pos.ne']
          have habs : |1 - R / ‖p.2‖| * ‖p.2‖ = |‖p.2‖ - R| := by
            calc |1 - R / ‖p.2‖| * ‖p.2‖
                = |1 - R / ‖p.2‖| * |‖p.2‖| := by rw [abs_of_pos hu_pos]
              _ = |(1 - R / ‖p.2‖) * ‖p.2‖| := (abs_mul _ _).symm
              _ = |‖p.2‖ - R| := by rw [h1]
          rw [habs, abs_lt]
          exact ⟨by linarith, by linarith⟩
  have hUwedge_ref : ∀ p ∈ U_wedge, Y_chart p = (1, 0) ∧ Z_chart p = (p.1, 0) := by
    intro p hp
    obtain ⟨hp_ball, y, ⟨hy_src, hy_V, _⟩, hy_eq⟩ := hUwedge_WA hp
    have hp_tgt := hBall2R_tgt hp_ball
    have hsymm_eq : ψ.symm p = y := by rw [← hy_eq, ψ.left_inv hy_src]
    obtain ⟨hY0, hZ0⟩ := hY₀Z₀_ref hy_V
    dsimp [Y_chart, Z_chart]
    rw [mpullback_chart_symm_apply ψ hψ_smooth hψ_inv Y₀ hp_tgt,
      mpullback_chart_symm_apply ψ hψ_smooth hψ_inv Z₀ hp_tgt,
      hsymm_eq, hY0, hZ0, hX_chart y hy_src]
    refine ⟨rfl, ?_⟩
    rw [map_smul, hX_chart y hy_src, hy_eq]
    change (p.1 • ((1 : ℝ), (0 : Euc d)) : ℝ × Euc d) = (p.1, (0 : Euc d))
    rw [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero]
  let τ : ℝ := min (R / 4) (ε / 4)
  have hτ_pos : 0 < τ := lt_min (by linarith) (by linarith)
  have hτ_R : τ ≤ R / 4 := min_le_left _ _
  have hτ_ε : τ ≤ ε / 4 := min_le_right _ _
  have hN₀_caps : {p : ℝ × Euc d |
      p.2 ∈ Metric.closedBall (0 : Euc d) (Real.sqrt (R ^ 2 - τ ^ 2)) ∧
      (p.1 = Real.sqrt (R ^ 2 - ‖p.2‖ ^ 2) ∨ p.1 = -Real.sqrt (R ^ 2 - ‖p.2‖ ^ 2))} ⊆ N₀ := by
    rintro p ⟨hp2, hp1⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hp2
    have ha_le_R : Real.sqrt (R ^ 2 - τ ^ 2) ≤ R := by
      have hsq : (Real.sqrt (R ^ 2 - τ ^ 2)) ^ 2 ≤ R ^ 2 := by
        rw [Real.sq_sqrt (by nlinarith)]; nlinarith
      nlinarith [Real.sqrt_nonneg (R ^ 2 - τ ^ 2)]
    have huR : ‖p.2‖ ≤ R := hp2.trans ha_le_R
    have hnorm_sq : p.1 ^ 2 + ‖p.2‖ ^ 2 = R ^ 2 := by
      rcases hp1 with h | h <;> rw [h]
      · rw [Real.sq_sqrt (by nlinarith [norm_nonneg p.2])]; ring
      · rw [neg_sq, Real.sq_sqrt (by nlinarith [norm_nonneg p.2])]; ring
    have hp_ball : p ∈ Manifold.euclidBall d (2 * R) := by
      rw [Manifold.mem_euclidBall_iff]; nlinarith
    exact hmem_N₀ p hp_ball (hNot_ball_half p (hBall2R_tgt hp_ball) (by linarith))
  obtain ⟨O_in, Y_in, Z_in, hOin_open, hOin_ball, hBallR_Oin, hYin_cd, hZin_cd,
      hOin_br, hOin_match⟩ :=
    exists_chart_twoCap_glue hd hR hε_pos hε_R hτ_pos hτ_R hτ_ε hN₀_open inter_subset_left
      hN₀_caps hYchart_cd hZchart_cd hN₀_br hUwedge_open (hUwedge_WA.trans hWA_N₀) rfl hUwedge_ref
  let U_ball : Set M := ψ.source ∩ ψ ⁻¹' O_in
  let U_out : Set M := (ψ.symm '' Manifold.euclidClosedBall d R)ᶜ
  have hUball_open : IsOpen U_ball :=
    ψ.continuousOn.isOpen_inter_preimage ψ.open_source hOin_open
  have hBallR_tgt : Manifold.euclidClosedBall d R ⊆ ψ.target := fun p hp ↦ by
    apply hψ_ball
    rw [Manifold.mem_euclidClosedBall_iff] at hp ⊢
    nlinarith
  have hUout_open : IsOpen U_out :=
    ((Manifold.isCompact_euclidClosedBall d R).image_of_continuousOn
      (ψ.continuousOn_symm.mono hBallR_tgt)).isClosed.isOpen_compl
  have hCover : U_ball ∪ U_out = Set.univ := by
    ext x
    simp only [mem_union, mem_univ, iff_true]
    by_cases hx : x ∈ ψ.symm '' Manifold.euclidClosedBall d R
    · obtain ⟨p, hpR, rfl⟩ := hx
      left
      have hp_tgt := hBallR_tgt hpR
      refine ⟨ψ.map_target hp_tgt, ?_⟩
      change ψ (ψ.symm p) ∈ O_in
      rw [ψ.right_inv hp_tgt]
      exact hBallR_Oin hpR
    · right; exact hx
  let Y_in_M : ∀ x : M, TangentSpace I x := VectorField.mpullback I 𝓘(ℝ, ℝ × Euc d) ψ Y_in
  let Z_in_M : ∀ x : M, TangentSpace I x := VectorField.mpullback I 𝓘(ℝ, ℝ × Euc d) ψ Z_in
  have hOverlap : ∀ x ∈ U_ball ∩ U_out, Y_in_M x = Y₀ x ∧ Z_in_M x = Z₀ x := by
    rintro x ⟨⟨hx_src, hx_O⟩, hx_out⟩
    have hgt : R ^ 2 < (ψ x).1 ^ 2 + ‖(ψ x).2‖ ^ 2 := by
      by_contra hle
      push Not at hle
      exact hx_out ⟨ψ x, (Manifold.mem_euclidClosedBall_iff d R (ψ x)).2 hle, ψ.left_inv hx_src⟩
    obtain ⟨hY_eq, hZ_eq⟩ := hOin_match (ψ x) hx_O hgt
    have hp_tgt : ψ x ∈ ψ.target := hBall2R_tgt (hOin_ball hx_O)
    refine ⟨?_, ?_⟩
    · dsimp [Y_in_M]
      rw [mpullback_chart_apply ψ hψ_smooth hψ_inv Y_in hx_src, hY_eq]
      dsimp [Y_chart]
      rw [mpullback_chart_symm_apply ψ hψ_smooth hψ_inv Y₀ hp_tgt, ψ.left_inv hx_src]
      have hid := DFunLike.congr_fun
        (fderiv_chart_symm_comp_mfderiv_chart ψ hψ_smooth hψ_inv hp_tgt) (Y₀ (ψ.symm (ψ x)))
      rw [ψ.left_inv hx_src] at hid; exact hid
    · dsimp [Z_in_M]
      rw [mpullback_chart_apply ψ hψ_smooth hψ_inv Z_in hx_src, hZ_eq]
      dsimp [Z_chart]
      rw [mpullback_chart_symm_apply ψ hψ_smooth hψ_inv Z₀ hp_tgt, ψ.left_inv hx_src]
      have hid := DFunLike.congr_fun
        (fderiv_chart_symm_comp_mfderiv_chart ψ hψ_smooth hψ_inv hp_tgt) (Z₀ (ψ.symm (ψ x)))
      rw [ψ.left_inv hx_src] at hid; exact hid
  let Y_fn : ∀ x : M, TangentSpace I x := fun x ↦ if x ∈ U_ball then Y_in_M x else Y₀ x
  let Z_fn : ∀ x : M, TangentSpace I x := fun x ↦ if x ∈ U_ball then Z_in_M x else Z₀ x
  have hY_cont : ContMDiff I I.tangent ∞ (fun x : M ↦ (⟨x, Y_fn x⟩ : TangentBundle I M)) := by
    intro x
    rcases (hCover.symm ▸ mem_univ x : x ∈ U_ball ∪ U_out) with hx_b | hx_o
    · have hcd : ContMDiffOn I I.tangent ∞
          (fun z : M ↦ (⟨z, Y_in_M z⟩ : TangentBundle I M)) U_ball :=
        contMDiffOn_mpullback_chart ψ hψ_smooth hψ_inv hOin_open
          (hOin_ball.trans hBall2R_tgt) hYin_cd
      refine (hcd.contMDiffAt (hUball_open.mem_nhds hx_b)).congr_of_eventuallyEq ?_
      filter_upwards [hUball_open.mem_nhds hx_b] with z hz
      exact TotalSpace.ext rfl (heq_of_eq (ite_eq_left_iff.mpr fun h ↦ (h hz).elim))
    · refine (Y₀.contMDiff x).congr_of_eventuallyEq ?_
      filter_upwards [hUout_open.mem_nhds hx_o] with z hz
      refine TotalSpace.ext rfl (heq_of_eq ?_)
      dsimp [Y_fn]; split_ifs with hz_b
      · exact (hOverlap z ⟨hz_b, hz⟩).1
      · rfl
  have hZ_cont : ContMDiff I I.tangent ∞ (fun x : M ↦ (⟨x, Z_fn x⟩ : TangentBundle I M)) := by
    intro x
    rcases (hCover.symm ▸ mem_univ x : x ∈ U_ball ∪ U_out) with hx_b | hx_o
    · have hcd : ContMDiffOn I I.tangent ∞
          (fun z : M ↦ (⟨z, Z_in_M z⟩ : TangentBundle I M)) U_ball :=
        contMDiffOn_mpullback_chart ψ hψ_smooth hψ_inv hOin_open
          (hOin_ball.trans hBall2R_tgt) hZin_cd
      refine (hcd.contMDiffAt (hUball_open.mem_nhds hx_b)).congr_of_eventuallyEq ?_
      filter_upwards [hUball_open.mem_nhds hx_b] with z hz
      exact TotalSpace.ext rfl (heq_of_eq (ite_eq_left_iff.mpr fun h ↦ (h hz).elim))
    · refine (Z₀.contMDiff x).congr_of_eventuallyEq ?_
      filter_upwards [hUout_open.mem_nhds hx_o] with z hz
      refine TotalSpace.ext rfl (heq_of_eq ?_)
      dsimp [Z_fn]; split_ifs with hz_b
      · exact (hOverlap z ⟨hz_b, hz⟩).2
      · rfl
  let Y : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ := ⟨Y_fn, hY_cont⟩
  let Z : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ := ⟨Z_fn, hZ_cont⟩
  refine ⟨Y, Z, ?_⟩
  funext x
  rcases (hCover.symm ▸ mem_univ x : x ∈ U_ball ∪ U_out) with hx_b | hx_o
  · have hevY : (⇑Y) =ᶠ[𝓝 x] Y_in_M :=
      eventuallyEq_of_mem (hUball_open.mem_nhds hx_b) fun z hz ↦
        ite_eq_left_iff.mpr fun h ↦ (h hz).elim
    have hevZ : (⇑Z) =ᶠ[𝓝 x] Z_in_M :=
      eventuallyEq_of_mem (hUball_open.mem_nhds hx_b) fun z hz ↦
        ite_eq_left_iff.mpr fun h ↦ (h hz).elim
    rw [hevY.mlieBracket_vectorField_eq hevZ]
    obtain ⟨hx_src, hx_O⟩ := hx_b
    rw [mlieBracket_mpullback_chart ψ hψ_smooth hψ_inv hOin_open hYin_cd hZin_cd
      (hx := ⟨hx_src, hx_O⟩), hOin_br (ψ x) hx_O]
    have hp_tgt := hBall2R_tgt (hOin_ball hx_O)
    have hX_eq : mfderiv I 𝓘(ℝ, ℝ × Euc d) ψ (ψ.symm (ψ x)) (X (ψ.symm (ψ x))) = (1, 0) := by
      rw [ψ.left_inv hx_src]; exact hX_chart x hx_src
    rw [← hX_eq]
    have hcomp_id := congrArg (fun y ↦ mfderiv 𝓘(ℝ, ℝ × Euc d) I ψ.symm (ψ x)
      (mfderiv I 𝓘(ℝ, ℝ × Euc d) ψ y (X y))) (ψ.left_inv hx_src)
    have hid := DFunLike.congr_fun
      (fderiv_chart_symm_comp_mfderiv_chart ψ hψ_smooth hψ_inv hp_tgt) (X (ψ.symm (ψ x)))
    rw [ψ.left_inv hx_src] at hid
    exact hcomp_id.trans hid
  · have hevY : (⇑Y) =ᶠ[𝓝 x] (⇑Y₀) := by
      filter_upwards [hUout_open.mem_nhds hx_o] with z hz
      dsimp [Y, Y_fn]; split_ifs with hz_b
      · exact (hOverlap z ⟨hz_b, hz⟩).1
      · rfl
    have hevZ : (⇑Z) =ᶠ[𝓝 x] (⇑Z₀) := by
      filter_upwards [hUout_open.mem_nhds hx_o] with z hz
      dsimp [Z, Z_fn]; split_ifs with hz_b
      · exact (hOverlap z ⟨hz_b, hz⟩).2
      · rfl
    rw [hevY.mlieBracket_vectorField_eq hevZ]
    apply hY₀Z₀_br
    apply hCompl_Uext
    rintro ⟨p, hp_ball, rfl⟩
    apply hx_o
    refine ⟨p, ?_, rfl⟩
    rw [Manifold.mem_euclidBall_iff] at hp_ball
    rw [Manifold.mem_euclidClosedBall_iff]
    nlinarith

/-- **Theorem 1.1 on a closed connected manifold:** Every smooth vector field `X` on a closed
connected smooth boundaryless manifold `M` (without assuming orientability) is a single Lie
bracket `[Y, Z]` of smooth vector fields. -/
theorem exists_mlieBracket_eq_of_connectedSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) :
    ∃ Y Z : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯,
      VectorField.mlieBracket I Y Z = ⇑X := by
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨0, 0, ?_⟩; funext x; exact IsEmpty.elim hM x
  have : FiniteDimensional ℝ E := Manifold.finiteDimensional_of_compact_boundaryless I M
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  cases hdim : Module.finrank ℝ E with
  | zero =>
    have hsub : Subsingleton E := Module.finrank_zero_iff.1 hdim
    refine ⟨0, 0, ?_⟩; funext x; exact @Subsingleton.elim (TangentSpace I x) hsub _ _
  | succ n =>
    cases n with
    | zero => exact Manifold.exists_mlieBracket_eq_of_finrank_eq_one hdim X
    | succ m =>
      by_cases hX : ∀ x : M, X x = 0
      · refine ⟨0, 0, ?_⟩; funext x; rw [hX x]
        exact congrFun
          (VectorField.mlieBracket_zero_left (I := I) (W := (0 : ∀ y : M, TangentSpace I y))) x
      · push Not at hX
        obtain ⟨x₀, hx₀⟩ := hX
        exact exists_mlieBracket_eq_of_connected_of_ne_zero (by omega : 1 ≤ m + 1) hdim X hx₀

end TwoCapCompletion

/-! ### Section 4: Main Theorem 1.1 on arbitrary closed manifolds -/

section MainTheorem

private lemma contMDiff_opens_coe
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (U : TopologicalSpace.Opens M) :
    ContMDiff I I ∞ (Subtype.val : U → M) :=
  (Manifold.IsSmoothEmbedding.of_opens (I := I) (n := ∞) U).contMDiff

private lemma writtenInExtChartAt_opens_coe_eventuallyEq_id
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M]
    (U : TopologicalSpace.Opens M) (u : U) :
    writtenInExtChartAt I I u (Subtype.val : U → M) =ᶠ[𝓝 (extChartAt I u u)] id := by
  have hev_chart := TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq (H := H) U (x := u)
  have hI_cont : ContinuousAt I.symm (extChartAt I u u) := I.continuous_symm.continuousAt
  have hI_val : I.symm (extChartAt I u u) = chartAt H u.1 u.1 := I.left_inv _
  have htgt : (chartAt H u.1).target ∈ 𝓝 (chartAt H u.1 u.1) :=
    (chartAt H u.1).open_target.mem_nhds (mem_chart_target H u.1)
  filter_upwards [hI_cont.preimage_mem_nhds (hI_val ▸ hev_chart),
    hI_cont.preimage_mem_nhds (hI_val ▸ htgt)] with v hv_eq hv_tgt
  change I (chartAt H u.1 (Subtype.val ((chartAt H u).symm (I.symm v)))) = v
  have hv_eq' : Subtype.val ((chartAt H u).symm (I.symm v)) = (chartAt H u.1).symm (I.symm v) :=
    hv_eq.symm
  rw [hv_eq', (chartAt H u.1).right_inv hv_tgt, I.right_inv (I.range_eq_univ ▸ mem_univ v)]

private lemma mfderiv_opens_coe_eq_id
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (U : TopologicalSpace.Opens M) (u : U) :
    mfderiv I I (Subtype.val : U → M) u =
      (ContinuousLinearEquiv.refl ℝ (TangentSpace I u)).toContinuousLinearMap := by
  have hmd : MDifferentiableAt I I (Subtype.val : U → M) u :=
    (contMDiff_opens_coe U u).mdifferentiableAt (by simp)
  ext v
  rw [hmd.mfderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [((writtenInExtChartAt_opens_coe_eventuallyEq_id U u).filter_mono
      nhdsWithin_le_nhds).fderivWithin_eq,
    fderivWithin_id (I.uniqueMDiffOn (extChartAt I u u) (mem_range_self _)).uniqueDiffWithinAt]
  · rfl
  · exact
      (writtenInExtChartAt_opens_coe_eventuallyEq_id (I := I) (H := H) (M := M) U u).self_of_nhds

private lemma isLocalDiffeomorphAt_opens_coe
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (U : TopologicalSpace.Opens M) (u : U) :
    IsLocalDiffeomorphAt I I ∞ (Subtype.val : U → M) u :=
  TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq (contMDiff_opens_coe U).contMDiffOn isOpen_univ
    (mem_univ u) (BoundarylessManifold.isInteriorPoint (I := I) (x := u)) (by simp)
    (e := ContinuousLinearEquiv.refl ℝ (TangentSpace I u)) (mfderiv_opens_coe_eq_id U u).symm

private lemma mlieBracket_opens_coe
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (U : TopologicalSpace.Opens M)
    (Y Z : Cₛ^∞⟮I; E, TangentSpace I (M := U)⟯)
    (Y' Z' : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (hY : ∀ u : U, Y' u.1 = Y u) (hZ : ∀ u : U, Z' u.1 = Z u) (u : U) :
    VectorField.mlieBracket I Y' Z' u.1 = VectorField.mlieBracket I Y Z u := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (minSmoothness ℝ 2) U := IsManifold.of_le (n := ∞) (by simp)
  have hbr := VectorField.mpullback_mlieBracket (n := ∞)
    Y'.mdifferentiableAt Z'.mdifferentiableAt (contMDiff_opens_coe U u) (by simp)
  have hinv : ∀ w : U, (mfderiv I I (Subtype.val : U → M) w).inverse =
      (ContinuousLinearEquiv.refl ℝ (TangentSpace I w)).toContinuousLinearMap := fun w ↦ by
    rw [mfderiv_opens_coe_eq_id U w]; exact ContinuousLinearMap.inverse_id
  have hL : VectorField.mpullback I I (Subtype.val : U → M)
      (VectorField.mlieBracket I Y' Z') u = VectorField.mlieBracket I Y' Z' u.1 := by
    rw [VectorField.mpullback_apply, hinv u]; rfl
  have hpbY : VectorField.mpullback I I (Subtype.val : U → M) Y' = ⇑Y := by
    funext w; rw [VectorField.mpullback_apply, hinv w]; exact hY w
  have hpbZ : VectorField.mpullback I I (Subtype.val : U → M) Z' = ⇑Z := by
    funext w; rw [VectorField.mpullback_apply, hinv w]; exact hZ w
  rw [← hL, hbr, hpbY, hpbZ]

private lemma contMDiff_restrict_section_opens
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (U : TopologicalSpace.Opens M) (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) :
    ContMDiff I I.tangent ∞ (fun u : U ↦ (⟨u, X u.1⟩ : TangentBundle I U)) := by
  intro u
  have hcomp : ContMDiffAt I I.tangent ∞
      (fun w : U ↦ (⟨w.1, X w.1⟩ : TangentBundle I M)) u :=
    (X.contMDiff u.1).comp u (contMDiff_opens_coe U u)
  rw [Bundle.contMDiffAt_totalSpace_iff] at hcomp ⊢
  refine ⟨contMDiffAt_id, hcomp.2.congr_of_eventuallyEq ?_⟩
  have hnhds : {w : U | w.1 ∈ (extChartAt I u.1).source} ∈ 𝓝 u :=
    U.2.isOpenEmbedding_subtypeVal.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source u.1).mem_nhds (mem_extChartAt_source u.1))
  filter_upwards [hnhds] with w _
  simp only [TangentBundle.trivializationAt_apply]
  have hev : (extChartAt I u ∘ (extChartAt I w).symm) =ᶠ[𝓝 (extChartAt I w w)]
      (extChartAt I u.1 ∘ (extChartAt I w.1).symm) := by
    have hev_w :=
      TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq (H := H) U (x := w)
    have hI_cont : ContinuousAt I.symm (extChartAt I w w) := I.continuous_symm.continuousAt
    have hI_val : I.symm (extChartAt I w w) = chartAt H w.1 w.1 := I.left_inv _
    filter_upwards [hI_cont.preimage_mem_nhds (hI_val ▸ hev_w)] with v hv
    simp only [Function.comp_apply]
    have hv' : Subtype.val ((chartAt H w).symm (I.symm v)) = (chartAt H w.1).symm (I.symm v) :=
      hv.symm
    change extChartAt I u.1 (Subtype.val ((chartAt H w).symm (I.symm v))) =
      extChartAt I u.1 ((chartAt H w.1).symm (I.symm v))
    rw [hv']
  have hpt : ((chartAt H w).extend I) w = ((chartAt H w.1).extend I) w.1 := rfl
  have hval_eq : (extChartAt I u ∘ (extChartAt I w).symm) (((chartAt H w).extend I) w) =
      (extChartAt I u.1 ∘ (extChartAt I w.1).symm) (((chartAt H w).extend I) w) := by
    simp only [Function.comp_apply]
    change extChartAt I u ((extChartAt I w).symm (extChartAt I w w)) =
      extChartAt I u.1 ((extChartAt I w.1).symm (extChartAt I w.1 w.1))
    rw [(extChartAt I w).left_inv (mem_extChartAt_source w),
      (extChartAt I w.1).left_inv (mem_extChartAt_source w.1)]
    rfl
  have hfdev :
      fderivWithin ℝ (↑((chartAt H u).extend I) ∘ ↑((chartAt H w).extend I).symm) (Set.range I)
        (((chartAt H w).extend I) w) =
      fderivWithin ℝ (↑((chartAt H u.1).extend I) ∘ ↑((chartAt H w.1).extend I).symm) (Set.range I)
        (((chartAt H w.1).extend I) w.1) := by
    rw [← hpt]; exact (hev.filter_mono nhdsWithin_le_nhds).fderivWithin_eq hval_eq
  exact congrArg (fun f : E →L[ℝ] E ↦ f (X w.1 : E)) hfdev

private lemma contMDiff_extend_section_opens
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (U : TopologicalSpace.Opens M) (Y : Cₛ^∞⟮I; E, TangentSpace I (M := U)⟯)
    (Y' : ∀ x : M, TangentSpace I x) (hY : ∀ u : U, Y' u.1 = Y u)
    {x₀ : M} (hx₀ : x₀ ∈ U) :
    ContMDiffAt I I.tangent ∞ (fun x : M ↦ (⟨x, Y' x⟩ : TangentBundle I M)) x₀ := by
  let u₀ : U := ⟨x₀, hx₀⟩
  have hloc := isLocalDiffeomorphAt_opens_coe (I := I) U u₀
  let g := hloc.localInverse
  have hY_comp : ContMDiffAt I I.tangent ∞
      (fun x : M ↦ (⟨g x, Y (g x)⟩ : TangentBundle I U)) x₀ :=
    (Y.contMDiff (g x₀)).comp x₀ hloc.contMDiffAt_localInverse
  have htan : ContMDiffAt I I.tangent ∞
      (fun x : M ↦ tangentMap I I (Subtype.val : U → M) ⟨g x, Y (g x)⟩) x₀ :=
    ((contMDiff_opens_coe U (g x₀)).contMDiffAt_tangentMap le_rfl).comp x₀ hY_comp
  refine htan.congr_of_eventuallyEq ?_
  filter_upwards [hloc.localInverse_eventuallyEq_right] with x hx
  have hgx : (g x).1 = x := hx
  have hY_eq : Y' x = Y (g x) := by have := hY (g x); rwa [hgx] at this
  have hmf : mfderiv I I (Subtype.val : U → M) (g x) (Y (g x)) = Y (g x) := by
    rw [mfderiv_opens_coe_eq_id]; rfl
  exact TotalSpace.ext hgx.symm (heq_of_eq (hmf.trans hY_eq.symm).symm)

/-- **Main Theorem 1.1 (`\label{thm:main}`):** Let `M` be a closed smooth manifold (compact and
without boundary, with no orientability or connectedness assumption). For every smooth vector
field `X` on `M`, there exist smooth vector fields `Y, Z` on `M` such that `[Y, Z] = X`. -/
theorem exists_mlieBracket_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) :
    ∃ Y Z : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯,
      VectorField.mlieBracket I Y Z = ⇑X := by
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨0, 0, ?_⟩; funext x; exact IsEmpty.elim hM x
  have : FiniteDimensional ℝ E := Manifold.finiteDimensional_of_compact_boundaryless I M
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  have comp_exists : ∀ C : ConnectedComponents M,
      ∃ p : Cₛ^∞⟮I; E, TangentSpace I (M := C.opens)⟯ ×
        Cₛ^∞⟮I; E, TangentSpace I (M := C.opens)⟯,
        VectorField.mlieBracket I p.1 p.2 = fun u : C.opens ↦ (X u.1 : TangentSpace I u) := by
    intro C
    obtain ⟨x₀, rfl⟩ := ConnectedComponents.surjective_coe C
    have : ConnectedSpace (ConnectedComponents.mk x₀).opens := Subtype.connectedSpace
      (by rw [ConnectedComponents.coe_opens_mk x₀]; exact isConnected_connectedComponent)
    have : CompactSpace (ConnectedComponents.mk x₀).opens :=
      isCompact_iff_compactSpace.mp (ConnectedComponents.mk x₀).isClopen_opens.isClosed.isCompact
    let X_U : Cₛ^∞⟮I; E, TangentSpace I (M := (ConnectedComponents.mk x₀).opens)⟯ :=
      ⟨fun u ↦ X u.1, contMDiff_restrict_section_opens _ X⟩
    obtain ⟨Y_U, Z_U, hYZ_U⟩ := exists_mlieBracket_eq_of_connectedSpace X_U
    exact ⟨(Y_U, Z_U), hYZ_U⟩
  let Y_fn : ∀ x : M, TangentSpace I x := fun x ↦
    (Classical.choose (comp_exists (ConnectedComponents.mk x))).1
      ⟨x, ConnectedComponents.mem_opens.2 rfl⟩
  let Z_fn : ∀ x : M, TangentSpace I x := fun x ↦
    (Classical.choose (comp_exists (ConnectedComponents.mk x))).2
      ⟨x, ConnectedComponents.mem_opens.2 rfl⟩
  have hY_comp : ∀ (C : ConnectedComponents M) (u : C.opens),
      Y_fn u.1 = (Classical.choose (comp_exists C)).1 u := by
    intro C ⟨x, hx⟩; rw [ConnectedComponents.mem_opens] at hx; subst hx; rfl
  have hZ_comp : ∀ (C : ConnectedComponents M) (u : C.opens),
      Z_fn u.1 = (Classical.choose (comp_exists C)).2 u := by
    intro C ⟨x, hx⟩; rw [ConnectedComponents.mem_opens] at hx; subst hx; rfl
  let Y : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ :=
    ⟨Y_fn, fun x ↦ contMDiff_extend_section_opens (ConnectedComponents.mk x).opens
      (Classical.choose (comp_exists (ConnectedComponents.mk x))).1 Y_fn
      (hY_comp (ConnectedComponents.mk x)) (ConnectedComponents.mem_opens.2 rfl)⟩
  let Z : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ :=
    ⟨Z_fn, fun x ↦ contMDiff_extend_section_opens (ConnectedComponents.mk x).opens
      (Classical.choose (comp_exists (ConnectedComponents.mk x))).2 Z_fn
      (hZ_comp (ConnectedComponents.mk x)) (ConnectedComponents.mem_opens.2 rfl)⟩
  refine ⟨Y, Z, ?_⟩
  funext x
  let C := ConnectedComponents.mk x
  let u : C.opens := ⟨x, ConnectedComponents.mem_opens.2 rfl⟩
  have h1 := mlieBracket_opens_coe C.opens
    (Classical.choose (comp_exists C)).1 (Classical.choose (comp_exists C)).2
    Y Z (hY_comp C) (hZ_comp C) u
  have h2 := congrFun (Classical.choose_spec (comp_exists C)) u
  exact h1.trans h2

end MainTheorem

end Papers.arxiv_2609_05958
