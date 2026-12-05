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

public import PaperLib.Analysis.PDE.FrobeniusSystem.Integrability
public import Papers.arxiv_2606_06400.Defs
public import Papers.arxiv_2606_06400.Foliation
public import Papers.arxiv_2606_06400.HigherDimRealisation
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import PaperLib.Analysis.PDE.FrobeniusSystem.GlobalExtension
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Real

/-!
# Generator System Integrability, Global Extension, Recursive Uniqueness, and Junction Geometry

Formalization of Theorem 2.1 (`\label{thm:integrability}`, `\eqref{eq:integrability}`:
integrability, local well-posedness, connected uniqueness, and global analytic extension across
$D = [0, W] \times [0, L]$), Cauchy boundary admissibility and recursive patch-tree uniqueness
(Definition 2.2(4) and Definition 3.1), slice-foliation decomposition of `patchUnion`, and
Remark 3.2 (`\label{rem:junction}`: layered junction geometry versus planar projection overlaps) of
Henk Mulder, *Analytic patch trees: branch interface inheritance and fractal dimension fields*
(`arXiv:2606.06400v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `PatchGeneratorSystem.toHigherDim`, `isPatchGeneratorSolOn_iff_higherDim`,
  `isFrobeniusCompatible2DOn_iff_higherDim`: unconditional bridge between two-dimensional
  `PatchGeneratorSystem` and `HigherDimGeneratorSystem 2` via `finTwoCLE`.
- `isFrobeniusCompatible2DOn_graph_of_contDiffOn`,
  `isFrobeniusCompatible2DOn_graph_of_analyticOnNhd`, `eqOn_patchGeneratorSolOn_of_connected`,
  `eqOn_higherDimGeneratorSolOn_hyperrectDomain`, `eqOn_patchGeneratorSolOn_patchDomain`,
  `thm_integrability_iff`: necessity of Frobenius compatibility along $C^2$/analytic solution
  graphs, connected and coordinate-rectangle solution uniqueness, and exact equivalence between
  Frobenius compatibility and local real-analytic well-posedness (Theorem 2.1).
- `higherDim_frobenius_global_raySol_extension`, `higherDim_frobenius_global_radial_extension`,
  `thm_integrability_global_raySol_extension`, `thm_integrability_global_radial_extension`,
  `integrability_blowup_without_finiteness`: global real-analytic extension across convex
  generator domains `patchDomain W L` and `hyperrectDomain W`, paired with a Riccati blow-up
  sharpness witness showing necessity of Theorem 2.1's finiteness hypothesis.
- `IsAdmissibleBaseState`, `IsPatchGeneratorSolOn.isAdmissibleBaseState`,
  `isAdmissibleBaseState_transport_of_intertwining`, `AnalyticPatchTree.state_eqOn_of_root_eq`,
  `AnalyticPatchTree.patchUnion_eq_of_root_eq`,
  `HigherDimAnalyticPatchTree.state_eqOn_of_root_eq`: Cauchy boundary admissibility along
  $s_2 = 0$, preservation under intertwining interface transport, and recursive uniqueness of
  patch-tree states and embedded unions from the root corner state.
- `SurfacePatchTree.patchUnion_eq_biUnion_slices`,
  `HigherDimPatchTree.patchUnion_eq_biUnion_slices`,
  `AnalyticPatchTree.foliation_by_sliceCurveTrees`, `SurfacePatchTree.layeredPatch`,
  `SurfacePatchTree.layeredPatchUnion`, `SurfacePatchTree.image_snd_layeredPatchUnion`,
  `SurfacePatchTree.disjoint_layeredPatch_of_ne`, `rem_junction_layered_vs_planar_overlap`:
  exact slice-curve-tree foliation of `patchUnion` and layered junction resolution of planar
  branch overlaps (Remark 3.2).

## Source correspondence

- `AG2_final.tex` (`arXiv:2606.06400v1`):
  - Section 2, Theorem 2.1 and
    `\eqref{eq:integrability}`: `PatchGeneratorSystem.toHigherDim`,
    `isPatchGeneratorSolOn_iff_higherDim`, `isFrobeniusCompatible2DOn_iff_higherDim`,
    `isFrobeniusCompatible2DOn_graph_of_contDiffOn`,
    `isFrobeniusCompatible2DOn_graph_of_analyticOnNhd`, `eqOn_patchGeneratorSolOn_of_connected`,
    `thm_integrability_iff`, `thm_integrability_global_raySol_extension`,
    `thm_integrability_global_radial_extension`, `integrability_blowup_without_finiteness`.
  - Section 2, Definition 2.2(4) & Section 3.1, Definition 3.1:
    `IsAdmissibleBaseState`, `IsPatchGeneratorSolOn.isAdmissibleBaseState`,
    `isAdmissibleBaseState_transport_of_intertwining`, `AnalyticPatchTree.state_eqOn_of_root_eq`,
    `AnalyticPatchTree.patchUnion_eq_of_root_eq`,
    `HigherDimAnalyticPatchTree.state_eqOn_of_root_eq`.
  - Section 2, Theorem 2.3 & Section 5.1:
    `SurfacePatchTree.patchUnion_eq_biUnion_slices`,
    `HigherDimPatchTree.patchUnion_eq_biUnion_slices`,
    `AnalyticPatchTree.foliation_by_sliceCurveTrees`, `higherDim_frobenius_global_raySol_extension`,
    `higherDim_frobenius_global_radial_extension`.
  - Section 3.1, Remark 3.2: `SurfacePatchTree.layeredPatch`,
    `SurfacePatchTree.layeredPatchUnion`, `SurfacePatchTree.image_snd_layeredPatchUnion`,
    `SurfacePatchTree.disjoint_layeredPatch_of_ne`, `rem_junction_layered_vs_planar_overlap`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_06400

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology

/-! ### Section 1: Two-Dimensional ↔ Higher-Dimensional Frobenius System Bridge -/

section TwoDimBridge

/-- Canonical lifting of a two-dimensional `PatchGeneratorSystem n` on
$\mathbb{R} \times \mathbb{R}$ to a `HigherDimGeneratorSystem 2 n` via `finTwoCLE`. -/
def PatchGeneratorSystem.toHigherDim {n : ℕ} (sys : PatchGeneratorSystem n) :
    HigherDimGeneratorSystem 2 n where
  V i s x := if i = 0 then sys.V₁ (finTwoCLE s) x else sys.V₂ (finTwoCLE s) x

/-- Explicit unfolding of `PatchGeneratorSystem.toHigherDim`. -/
lemma PatchGeneratorSystem.toHigherDim_def {n : ℕ} (sys : PatchGeneratorSystem n) :
    sys.toHigherDim =
      ⟨fun i s x ↦ if i = 0 then sys.V₁ (finTwoCLE s) x else sys.V₂ (finTwoCLE s) x⟩ := by
  rfl

/-- Evaluation of `sys.toHigherDim.V` at coordinate `0`. -/
@[simp, grind =]
lemma PatchGeneratorSystem.toHigherDim_V_zero {n : ℕ} (sys : PatchGeneratorSystem n)
    (s : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sys.toHigherDim.V 0 s x = sys.V₁ (finTwoCLE s) x := by
  simp [PatchGeneratorSystem.toHigherDim]

/-- Evaluation of `sys.toHigherDim.V` at coordinate `1`. -/
@[simp, grind =]
lemma PatchGeneratorSystem.toHigherDim_V_one {n : ℕ} (sys : PatchGeneratorSystem n)
    (s : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sys.toHigherDim.V 1 s x = sys.V₂ (finTwoCLE s) x := by
  simp [PatchGeneratorSystem.toHigherDim]

private lemma finTwoCLE_update_zero (s : Fin 2 → ℝ) (t : ℝ) :
    finTwoCLE (Function.update s 0 t) = (t, (finTwoCLE s).2) := by
  simp [finTwoCLE_apply]

private lemma finTwoCLE_update_one (s : Fin 2 → ℝ) (t : ℝ) :
    finTwoCLE (Function.update s 1 t) = ((finTwoCLE s).1, t) := by
  simp [finTwoCLE_apply]

private lemma analyticOnNhd_toHigherDim_V {n : ℕ} {sys : PatchGeneratorSystem n}
    {Ω : Set ((ℝ × ℝ) × EuclideanSpace ℝ (Fin n))}
    (hV₁ : AnalyticOnNhd ℝ (Function.uncurry sys.V₁) Ω)
    (hV₂ : AnalyticOnNhd ℝ (Function.uncurry sys.V₂) Ω) (i : Fin 2) :
    AnalyticOnNhd ℝ (Function.uncurry (sys.toHigherDim.V i)) (Prod.map finTwoCLE id ⁻¹' Ω) := by
  let e : ((Fin 2 → ℝ) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] ((ℝ × ℝ) × EuclideanSpace ℝ (Fin n)) :=
    finTwoCLE.prodCongr (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)))
  have he_an : AnalyticOnNhd ℝ e (Prod.map finTwoCLE id ⁻¹' Ω) :=
    e.toContinuousLinearMap.analyticOnNhd _
  have he_maps : Set.MapsTo e (Prod.map finTwoCLE id ⁻¹' Ω) Ω := fun _ hp ↦ hp
  fin_cases i
  · exact fun q hq ↦ AnalyticAt.congr (hV₁.comp he_an he_maps q hq)
      (Filter.Eventually.of_forall fun p ↦ by
        simp [e, PatchGeneratorSystem.toHigherDim, Function.uncurry])
  · exact fun q hq ↦ AnalyticAt.congr (hV₂.comp he_an he_maps q hq)
      (Filter.Eventually.of_forall fun p ↦ by
        simp [e, PatchGeneratorSystem.toHigherDim, Function.uncurry])

/-- Unconditional equivalence between `IsPatchGeneratorSolOn` on $U \subseteq \mathbb{R} \times
\mathbb{R}$ and `IsHigherDimGeneratorSolOn` for `sys.toHigherDim` on `finTwoCLE ⁻¹' U`. -/
theorem isPatchGeneratorSolOn_iff_higherDim {n : ℕ} (sys : PatchGeneratorSystem n)
    (X : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) (U : Set (ℝ × ℝ)) :
    IsPatchGeneratorSolOn sys X U ↔
      IsHigherDimGeneratorSolOn sys.toHigherDim (X ∘ finTwoCLE) (finTwoCLE ⁻¹' U) := by
  rw [isPatchGeneratorSolOn_iff, isHigherDimGeneratorSolOn_iff]
  refine ⟨fun h s hs i ↦ ?_, fun h p hp ↦ ?_⟩
  · fin_cases i
    · simpa [Function.comp_def, finTwoCLE_update_zero, finTwoCLE_apply] using (h (finTwoCLE s) hs).1
    · simpa [Function.comp_def, finTwoCLE_update_one, finTwoCLE_apply] using (h (finTwoCLE s) hs).2
  · have hs : finTwoCLE.symm p ∈ finTwoCLE ⁻¹' U := by simp [hp]
    have h0 := h (finTwoCLE.symm p) hs 0
    have h1 := h (finTwoCLE.symm p) hs 1
    refine ⟨?_, ?_⟩
    · simpa [Function.comp_def, finTwoCLE_update_zero] using h0
    · simpa [Function.comp_def, finTwoCLE_update_one] using h1

/-- Unconditional equivalence between `IsFrobeniusCompatible2DOn` on $\Omega$ and
`IsHigherDimFrobeniusCompatibleOn` for `sys.toHigherDim` on `Prod.map finTwoCLE id ⁻¹' Ω`. -/
theorem isFrobeniusCompatible2DOn_iff_higherDim {n : ℕ} (sys : PatchGeneratorSystem n)
    (Ω : Set ((ℝ × ℝ) × EuclideanSpace ℝ (Fin n))) :
    IsFrobeniusCompatible2DOn sys Ω ↔
      IsHigherDimFrobeniusCompatibleOn sys.toHigherDim (Prod.map finTwoCLE id ⁻¹' Ω) := by
  rw [isFrobeniusCompatible2DOn_iff, isHigherDimFrobeniusCompatibleOn_iff]
  refine ⟨fun h q hq i j ↦ ?_, fun h p hp ↦ ?_⟩
  · have hp : (finTwoCLE q.1, q.2) ∈ Ω := hq
    have h01 := h (finTwoCLE q.1, q.2) hp
    fin_cases i <;> fin_cases j
    · rfl
    · simpa [finTwoCLE_update_one, finTwoCLE_update_zero, finTwoCLE_apply] using h01
    · simpa [finTwoCLE_update_one, finTwoCLE_update_zero, finTwoCLE_apply] using h01.symm
    · rfl
  · let q : (Fin 2 → ℝ) × EuclideanSpace ℝ (Fin n) := (finTwoCLE.symm p.1, p.2)
    have hq : q ∈ Prod.map finTwoCLE id ⁻¹' Ω := by simp [q, hp]
    have h01 := h q hq 0 1
    simpa [q, finTwoCLE_update_one, finTwoCLE_update_zero] using h01

end TwoDimBridge

/-! ### Section 2: Theorem 2.1 — Integrability, Well-Posedness, Uniqueness & Global Extension -/

section IntegrabilityAndExtension

/-- Necessity of Frobenius compatibility along the graph of any $C^2$ solution of a two-dimensional
`PatchGeneratorSystem` on an open subset $U \subseteq \mathbb{R} \times \mathbb{R}$. -/
theorem isFrobeniusCompatible2DOn_graph_of_contDiffOn {n : ℕ}
    {sys : PatchGeneratorSystem n} {X : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hX_C2 : ContDiffOn ℝ 2 X U) (hX_sol : IsPatchGeneratorSolOn sys X U)
    (hV₁_diff : ∀ s ∈ U, DifferentiableAt ℝ (Function.uncurry sys.V₁) (s, X s))
    (hV₂_diff : ∀ s ∈ U, DifferentiableAt ℝ (Function.uncurry sys.V₂) (s, X s)) :
    IsFrobeniusCompatible2DOn sys ((fun s ↦ (s, X s)) '' U) := by
  rw [isFrobeniusCompatible2DOn_iff_higherDim]
  let e : ((Fin 2 → ℝ) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] ((ℝ × ℝ) × EuclideanSpace ℝ (Fin n)) :=
    finTwoCLE.prodCongr (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)))
  have hU' : IsOpen (finTwoCLE ⁻¹' U) := hU.preimage finTwoCLE.continuous
  have hX'_C2 : ContDiffOn ℝ 2 (X ∘ finTwoCLE) (finTwoCLE ⁻¹' U) :=
    hX_C2.comp finTwoCLE.contDiff.contDiffOn (fun _ hs ↦ hs)
  have hX'_sol : IsHigherDimGeneratorSolOn sys.toHigherDim (X ∘ finTwoCLE) (finTwoCLE ⁻¹' U) :=
    (isPatchGeneratorSolOn_iff_higherDim sys X U).mp hX_sol
  have hV'_diff : ∀ i : Fin 2, ∀ s ∈ finTwoCLE ⁻¹' U,
      DifferentiableAt ℝ (Function.uncurry (sys.toHigherDim.V i)) (s, (X ∘ finTwoCLE) s) := by
    intro i s hs
    fin_cases i
    · exact (hV₁_diff (finTwoCLE s) hs).comp (s, X (finTwoCLE s)) e.differentiableAt
    · exact (hV₂_diff (finTwoCLE s) hs).comp (s, X (finTwoCLE s)) e.differentiableAt
  have hgr := isHigherDimFrobeniusCompatibleOn_graph_of_contDiffOn hU' hX'_C2 hX'_sol hV'_diff
  refine hgr.mono ?_
  rintro ⟨s, x⟩ ⟨p, hp, hpx⟩
  have hpx' := Prod.ext_iff.mp hpx
  have hs_eq : p = finTwoCLE s := hpx'.1
  have hx_eq : X p = x := hpx'.2
  exact ⟨s, by simpa [hs_eq] using hp, Prod.ext rfl (by simp [← hs_eq, hx_eq])⟩

/-- Necessity of Frobenius compatibility along the graph of any real-analytic solution of a
two-dimensional `PatchGeneratorSystem` on an open subset $U \subseteq \mathbb{R} \times
\mathbb{R}$. -/
theorem isFrobeniusCompatible2DOn_graph_of_analyticOnNhd {n : ℕ}
    {sys : PatchGeneratorSystem n} {X : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {U : Set (ℝ × ℝ)}
    {Ω : Set ((ℝ × ℝ) × EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hX_an : AnalyticOnNhd ℝ X U) (hX_sol : IsPatchGeneratorSolOn sys X U)
    (hmap : ∀ s ∈ U, (s, X s) ∈ Ω)
    (hV₁_an : AnalyticOnNhd ℝ (Function.uncurry sys.V₁) Ω)
    (hV₂_an : AnalyticOnNhd ℝ (Function.uncurry sys.V₂) Ω) :
    IsFrobeniusCompatible2DOn sys ((fun s ↦ (s, X s)) '' U) :=
  isFrobeniusCompatible2DOn_graph_of_contDiffOn hU
    (hX_an.contDiffOn_of_completeSpace.of_le le_top) hX_sol
    (fun s hs ↦ (hV₁_an (s, X s) (hmap s hs)).differentiableAt)
    (fun s hs ↦ (hV₂_an (s, X s) (hmap s hs)).differentiableAt)

/-- Connected-open-domain uniqueness for real-analytic solutions of a two-dimensional
`PatchGeneratorSystem` agreeing at a single point $s_0 \in U$. -/
theorem eqOn_patchGeneratorSolOn_of_connected {n : ℕ}
    {sys : PatchGeneratorSystem n} {Ω : Set ((ℝ × ℝ) × EuclideanSpace ℝ (Fin n))}
    {U : Set (ℝ × ℝ)} {X₁ X₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {s₀ : ℝ × ℝ}
    (hΩ : IsOpen Ω)
    (hV₁ : AnalyticOnNhd ℝ (Function.uncurry sys.V₁) Ω)
    (hV₂ : AnalyticOnNhd ℝ (Function.uncurry sys.V₂) Ω)
    (hU_open : IsOpen U) (hU_conn : IsConnected U) (hs₀ : s₀ ∈ U)
    (hX₁_an : AnalyticOnNhd ℝ X₁ U) (hX₂_an : AnalyticOnNhd ℝ X₂ U)
    (hmap₁ : ∀ s ∈ U, (s, X₁ s) ∈ Ω) (hmap₂ : ∀ s ∈ U, (s, X₂ s) ∈ Ω)
    (hX₁_sol : IsPatchGeneratorSolOn sys X₁ U) (hX₂_sol : IsPatchGeneratorSolOn sys X₂ U)
    (h0 : X₁ s₀ = X₂ s₀) : Set.EqOn X₁ X₂ U := by
  have hΩ' : IsOpen (Prod.map finTwoCLE id ⁻¹' Ω) :=
    hΩ.preimage (finTwoCLE.continuous.prodMap continuous_id)
  have hU'_eq : finTwoCLE ⁻¹' U = finTwoCLE.symm '' U := by
    ext s; exact ⟨fun hs ↦ ⟨finTwoCLE s, hs, finTwoCLE.left_inv s⟩,
      by rintro ⟨p, hp, rfl⟩; simpa using hp⟩
  have hU'_open : IsOpen (finTwoCLE ⁻¹' U) := hU_open.preimage finTwoCLE.continuous
  have hU'_conn : IsConnected (finTwoCLE ⁻¹' U) := by
    rw [hU'_eq]; exact hU_conn.image _ finTwoCLE.symm.continuous.continuousOn
  have hs₀' : finTwoCLE.symm s₀ ∈ finTwoCLE ⁻¹' U := by simp [hs₀]
  have heq' := eqOn_higherDimGeneratorSolOn_of_connected hΩ' (analyticOnNhd_toHigherDim_V hV₁ hV₂)
    hU'_open hU'_conn hs₀'
    (hX₁_an.comp (finTwoCLE.toContinuousLinearMap.analyticOnNhd _) fun _ h ↦ h)
    (hX₂_an.comp (finTwoCLE.toContinuousLinearMap.analyticOnNhd _) fun _ h ↦ h)
    (fun s hs ↦ hmap₁ (finTwoCLE s) hs) (fun s hs ↦ hmap₂ (finTwoCLE s) hs)
    ((isPatchGeneratorSolOn_iff_higherDim sys X₁ U).mp hX₁_sol)
    ((isPatchGeneratorSolOn_iff_higherDim sys X₂ U).mp hX₂_sol)
    (by simpa [Function.comp_def] using h0)
  intro p hp
  simpa [Function.comp_def] using heq' (x := finTwoCLE.symm p) (by simpa using hp)

private def coordStep {d : ℕ} (s₀ s : Fin d → ℝ) (k : ℕ) : Fin d → ℝ :=
  fun i ↦ if (i : ℕ) < k then s i else s₀ i

/-- Coordinate-box uniqueness on `hyperrectDomain W`: any two solutions $X_1, X_2$ of
`IsHigherDimGeneratorSolOn sys · (hyperrectDomain W)` whose first graph lies in an open analyticity
domain $\Omega$ and that agree at a point $s_0 \in \mathrm{hyperrectDomain}\,W$ agree everywhere on
`hyperrectDomain W`. -/
theorem eqOn_higherDimGeneratorSolOn_hyperrectDomain {d m : ℕ}
    {sys : HigherDimGeneratorSystem d m}
    {Ω : Set ((Fin d → ℝ) × EuclideanSpace ℝ (Fin m))}
    {W s₀ : Fin d → ℝ} {X₁ X₂ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin m)}
    (hΩ : IsOpen Ω) (hV : ∀ i : Fin d, AnalyticOnNhd ℝ (Function.uncurry (sys.V i)) Ω)
    (hs₀ : s₀ ∈ hyperrectDomain W)
    (hmap₁ : ∀ s ∈ hyperrectDomain W, (s, X₁ s) ∈ Ω)
    (hX₁ : IsHigherDimGeneratorSolOn sys X₁ (hyperrectDomain W))
    (hX₂ : IsHigherDimGeneratorSolOn sys X₂ (hyperrectDomain W))
    (h0 : X₁ s₀ = X₂ s₀) : Set.EqOn X₁ X₂ (hyperrectDomain W) := by
  intro s hs
  have hstep_mem : ∀ k : ℕ, coordStep s₀ s k ∈ hyperrectDomain W := fun k ↦ by
    rw [mem_hyperrectDomain_iff] at hs₀ hs ⊢
    intro i; dsimp [coordStep]; split_ifs <;> [exact hs i; exact hs₀ i]
  have hstep_eq : ∀ k ≤ d, X₁ (coordStep s₀ s k) = X₂ (coordStep s₀ s k) := by
    intro k hk
    induction k with
    | zero =>
      have hzero : coordStep s₀ s 0 = s₀ := by ext i; simp [coordStep]
      rwa [hzero]
    | succ k ih =>
      let ik : Fin d := ⟨k, hk⟩
      let pk := coordStep s₀ s k
      let a := min (s₀ ik) (s ik)
      let b := max (s₀ ik) (s ik)
      have ha_mem : 0 ≤ a := le_min (mem_hyperrectDomain_iff.mp hs₀ ik).1
        (mem_hyperrectDomain_iff.mp hs ik).1
      have hb_mem : b ≤ W ik := max_le (mem_hyperrectDomain_iff.mp hs₀ ik).2
        (mem_hyperrectDomain_iff.mp hs ik).2
      have hupd_mem : ∀ t ∈ Set.Icc a b, Function.update pk ik t ∈ hyperrectDomain W := by
        intro t ht
        rw [mem_hyperrectDomain_iff]
        intro j
        by_cases hj : j = ik
        · subst hj; simp [ha_mem.trans ht.1, ht.2.trans hb_mem]
        · simpa [hj] using mem_hyperrectDomain_iff.mp (hstep_mem k) j
      let U_t : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
        {q | (Function.update pk ik q.1, q.2) ∈ Ω}
      let G_t : ℝ × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
        fun q ↦ sys.V ik (Function.update pk ik q.1) q.2
      have haff_eq : (fun t : ℝ ↦ Function.update pk ik t) =
          fun t : ℝ ↦ Function.update pk ik 0 + t • Pi.single ik (1 : ℝ) := by
        ext t j; by_cases hj : j = ik <;> simp [hj]
      have hU_t : IsOpen U_t := by
        refine hΩ.preimage ?_
        have hc : Continuous (fun t : ℝ ↦ Function.update pk ik t) := by rw [haff_eq]; fun_prop
        exact (hc.comp continuous_fst).prodMk continuous_snd
      have hG_t : AnalyticOnNhd ℝ G_t U_t := by
        intro q hq
        have hmap : AnalyticAt ℝ
            (fun w : ℝ × EuclideanSpace ℝ (Fin m) ↦ (Function.update pk ik w.1, w.2)) q := by
          have h1 : AnalyticAt ℝ (fun t : ℝ ↦ Function.update pk ik t) q.1 := by
            rw [haff_eq]
            exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
          exact (h1.comp analyticAt_fst).prod analyticAt_snd
        exact (hV ik _ hq).comp_of_eq hmap rfl
      have hd₁ : ∀ t ∈ Set.Icc a b,
          HasDerivAt (fun τ ↦ X₁ (Function.update pk ik τ))
            (G_t (t, X₁ (Function.update pk ik t))) t := by
        intro t ht
        have h := hX₁.hasDerivAt (hupd_mem t ht) ik
        simpa [G_t] using h
      have hd₂ : ∀ t ∈ Set.Icc a b,
          HasDerivAt (fun τ ↦ X₂ (Function.update pk ik τ))
            (G_t (t, X₂ (Function.update pk ik t))) t := by
        intro t ht
        have h := hX₂.hasDerivAt (hupd_mem t ht) ik
        simpa [G_t] using h
      have hpk_s₀ : Function.update pk ik (s₀ ik) = pk := by
        ext j; by_cases hj : j = ik
        · subst hj; simp [pk, coordStep, ik]
        · simp [hj]
      have hpk_s : Function.update pk ik (s ik) = coordStep s₀ s (k + 1) := by
        ext j; by_cases hj : j = ik
        · subst hj; simp [coordStep, ik]
        · rw [Function.update_of_ne hj]
          have hjk : (j : ℕ) ≠ k := fun heq ↦ hj (Fin.ext heq)
          by_cases hlt : (j : ℕ) < k
          · have hlt' : (j : ℕ) < k + 1 := Nat.lt_succ_of_lt hlt
            simp [pk, coordStep, hlt, hlt']
          · have hlt' : ¬ (j : ℕ) < k + 1 := fun h' ↦ hjk (Nat.le_antisymm
              (Nat.le_of_lt_succ h') (Nat.not_lt.mp hlt))
            simp [pk, coordStep, hlt, hlt']
      have heq_Icc := PDE.eqOn_Icc_of_hasDerivWithinAt_analyticOnNhd
        (a := a) (b := b) (t₀ := s₀ ik)
        ⟨min_le_left _ _, le_max_left _ _⟩ hU_t hG_t
        (fun t ht ↦ (hd₁ t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hd₂ t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ hmap₁ _ (hupd_mem t ht))
        (by rw [hpk_s₀]; exact ih (Nat.le_of_succ_le hk))
        (fun t ht ↦ (hd₁ t ht).hasDerivWithinAt)
        (fun t ht ↦ (hd₂ t ht).hasDerivWithinAt)
        ⟨min_le_right _ _, le_max_right _ _⟩
      simpa [hpk_s] using heq_Icc
  have hfull : coordStep s₀ s d = s := by ext i; simp [coordStep, i.isLt]
  simpa [hfull] using hstep_eq d le_rfl

/-- Rectangular-domain uniqueness on `patchDomain W L`: any two solutions $X_1, X_2$ of
`IsPatchGeneratorSolOn sys · (patchDomain W L)` whose first graph lies in an open analyticity
domain $\Omega$ and that agree at $s_0 \in \mathrm{patchDomain}\,W\,L$ agree everywhere on
`patchDomain W L`. -/
theorem eqOn_patchGeneratorSolOn_patchDomain {n : ℕ}
    {sys : PatchGeneratorSystem n} {Ω : Set ((ℝ × ℝ) × EuclideanSpace ℝ (Fin n))}
    {W L : ℝ} {s₀ : ℝ × ℝ} {X₁ X₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin n)}
    (hΩ : IsOpen Ω)
    (hV₁ : AnalyticOnNhd ℝ (Function.uncurry sys.V₁) Ω)
    (hV₂ : AnalyticOnNhd ℝ (Function.uncurry sys.V₂) Ω)
    (hs₀ : s₀ ∈ patchDomain W L)
    (hmap₁ : ∀ s ∈ patchDomain W L, (s, X₁ s) ∈ Ω)
    (hX₁ : IsPatchGeneratorSolOn sys X₁ (patchDomain W L))
    (hX₂ : IsPatchGeneratorSolOn sys X₂ (patchDomain W L))
    (h0 : X₁ s₀ = X₂ s₀) : Set.EqOn X₁ X₂ (patchDomain W L) := by
  have hΩ' : IsOpen (Prod.map finTwoCLE id ⁻¹' Ω) :=
    hΩ.preimage (finTwoCLE.continuous.prodMap continuous_id)
  have hs₀' : finTwoCLE.symm s₀ ∈ hyperrectDomain ![W, L] := by
    rw [← preimage_finTwoCLE_patchDomain]; simpa using hs₀
  have hX₁' : IsHigherDimGeneratorSolOn sys.toHigherDim (X₁ ∘ finTwoCLE)
      (hyperrectDomain ![W, L]) := by
    rw [← preimage_finTwoCLE_patchDomain]
    exact (isPatchGeneratorSolOn_iff_higherDim sys X₁ (patchDomain W L)).mp hX₁
  have hX₂' : IsHigherDimGeneratorSolOn sys.toHigherDim (X₂ ∘ finTwoCLE)
      (hyperrectDomain ![W, L]) := by
    rw [← preimage_finTwoCLE_patchDomain]
    exact (isPatchGeneratorSolOn_iff_higherDim sys X₂ (patchDomain W L)).mp hX₂
  have heq' := eqOn_higherDimGeneratorSolOn_hyperrectDomain hΩ'
    (analyticOnNhd_toHigherDim_V hV₁ hV₂) hs₀'
    (fun s hs ↦ hmap₁ (finTwoCLE s) (by rwa [← preimage_finTwoCLE_patchDomain] at hs))
    hX₁' hX₂' (by simpa [Function.comp_def] using h0)
  intro p hp
  have hp' : finTwoCLE.symm p ∈ hyperrectDomain ![W, L] := by
    rw [← preimage_finTwoCLE_patchDomain]; simpa using hp
  simpa [Function.comp_def] using heq' hp'

/-- **Theorem 2.1 (Integrability and Local Well-Posedness).** For an open domain
$\Omega \subseteq (\mathbb{R} \times \mathbb{R}) \times \mathbb{R}^n$ and jointly real-analytic
generator fields $V_1, V_2$ on $\Omega$, Frobenius commutator compatibility
$\partial_{s_2} V_1 + (V_2 \cdot \nabla_X) V_1 = \partial_{s_1} V_2 + (V_1 \cdot \nabla_X) V_2$
holds on $\Omega$ if and only if through every $(s_0, x_0) \in \Omega$ there exist a connected open
neighborhood $U$ of $s_0$ and a real-analytic solution $X$ on $U$ with graph in $\Omega$ and
$X(s_0) = x_0$, uniquely determined on every connected open neighborhood $U' \subseteq U$ of $s_0$.
-/
theorem thm_integrability_iff {n : ℕ}
    {sys : PatchGeneratorSystem n} {Ω : Set ((ℝ × ℝ) × EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω)
    (hV₁ : AnalyticOnNhd ℝ (Function.uncurry sys.V₁) Ω)
    (hV₂ : AnalyticOnNhd ℝ (Function.uncurry sys.V₂) Ω) :
    IsFrobeniusCompatible2DOn sys Ω ↔
      ∀ s₀ x₀, (s₀, x₀) ∈ Ω →
        ∃ U : Set (ℝ × ℝ), ∃ X : ℝ × ℝ → EuclideanSpace ℝ (Fin n),
          IsOpen U ∧ IsConnected U ∧ s₀ ∈ U ∧
          AnalyticOnNhd ℝ X U ∧
          (∀ s ∈ U, (s, X s) ∈ Ω) ∧
          IsPatchGeneratorSolOn sys X U ∧
          X s₀ = x₀ ∧
          ∀ ⦃U' : Set (ℝ × ℝ)⦄ ⦃Y : ℝ × ℝ → EuclideanSpace ℝ (Fin n)⦄,
            IsOpen U' → IsConnected U' → U' ⊆ U → s₀ ∈ U' →
            AnalyticOnNhd ℝ Y U' → (∀ s ∈ U', (s, Y s) ∈ Ω) →
            IsPatchGeneratorSolOn sys Y U' → Y s₀ = x₀ → Set.EqOn Y X U' := by
  refine ⟨fun hcomp s₀ x₀ hp₀ ↦ ?_, fun hex ↦ ?_⟩
  · have hΩ' : IsOpen (Prod.map finTwoCLE id ⁻¹' Ω) :=
      hΩ.preimage (finTwoCLE.continuous.prodMap continuous_id)
    have hcomp' := (isFrobeniusCompatible2DOn_iff_higherDim sys Ω).mp hcomp
    have hp₀' : (finTwoCLE.symm s₀, x₀) ∈ Prod.map finTwoCLE id ⁻¹' Ω := by simp [hp₀]
    obtain ⟨δ, hδ, X', hX'_an, hmap', hX'_sol, hX'0⟩ :=
      (higherDim_frobenius_local_integrability_iff hΩ' (analyticOnNhd_toHigherDim_V hV₁ hV₂)).mp
        hcomp' (finTwoCLE.symm s₀) x₀ hp₀'
    let B := Metric.ball (finTwoCLE.symm s₀) δ
    let U : Set (ℝ × ℝ) := finTwoCLE.symm ⁻¹' B
    let X : ℝ × ℝ → EuclideanSpace ℝ (Fin n) := X' ∘ finTwoCLE.symm
    have hB_eq : finTwoCLE ⁻¹' U = B := by ext s; simp [U]
    have hU_img : U = finTwoCLE '' B := by
      ext p; refine ⟨fun hp ↦ ⟨finTwoCLE.symm p, hp, finTwoCLE.right_inv p⟩, ?_⟩
      rintro ⟨s, hs, rfl⟩
      simpa only [U, Set.mem_preimage, finTwoCLE.symm_apply_apply s] using hs
    have hU_open : IsOpen U := Metric.isOpen_ball.preimage finTwoCLE.symm.continuous
    have hU_conn : IsConnected U := by
      rw [hU_img]
      exact ((convex_ball _ δ).isConnected (Metric.nonempty_ball.mpr hδ)).image
        _ finTwoCLE.continuous.continuousOn
    have hs₀_mem : s₀ ∈ U := Metric.mem_ball_self hδ
    have hX_an : AnalyticOnNhd ℝ X U :=
      hX'_an.comp (finTwoCLE.symm.toContinuousLinearMap.analyticOnNhd _) fun _ hs ↦ hs
    have hX_map : ∀ s ∈ U, (s, X s) ∈ Ω := fun s hs ↦ by
      simpa [X] using hmap' (finTwoCLE.symm s) hs
    have hX_sol : IsPatchGeneratorSolOn sys X U := by
      rw [isPatchGeneratorSolOn_iff_higherDim]
      have hcomp_eq : X ∘ finTwoCLE = X' := by
        funext s
        exact congrArg X' (finTwoCLE.left_inv s)
      rwa [hcomp_eq, hB_eq]
    refine ⟨U, X, hU_open, hU_conn, hs₀_mem, hX_an, hX_map, hX_sol, hX'0, ?_⟩
    intro U' Y hU'_open hU'_conn hU'U hs₀' hY_an hY_map hY_sol hY0
    exact eqOn_patchGeneratorSolOn_of_connected hΩ hV₁ hV₂ hU'_open hU'_conn hs₀'
      hY_an (hX_an.mono hU'U) hY_map (fun s hs ↦ hX_map s (hU'U hs))
      hY_sol (hX_sol.mono hU'U) (hY0.trans hX'0.symm)
  · rw [isFrobeniusCompatible2DOn_iff]
    rintro ⟨s₀, x₀⟩ hp₀
    obtain ⟨U, X, hU_open, _, hs₀, hX_an, hX_map, hX_sol, hX0, _⟩ := hex s₀ x₀ hp₀
    have hgr := isFrobeniusCompatible2DOn_graph_of_analyticOnNhd hU_open hX_an hX_sol hX_map
      hV₁ hV₂
    exact (isFrobeniusCompatible2DOn_iff sys _).mp hgr (s₀, x₀)
      ⟨s₀, hs₀, Prod.ext rfl hX0⟩

/-- Higher-dimensional global real-analytic extension across `hyperrectDomain W` for any
ray-differentiable solution `X₀`. -/
theorem higherDim_frobenius_global_raySol_extension {d m : ℕ}
    {sys : HigherDimGeneratorSystem d m}
    {Ω : Set ((Fin d → ℝ) × EuclideanSpace ℝ (Fin m))}
    {W : Fin d → ℝ} {X₀ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin m)}
    (hΩ : IsOpen Ω) (hV : ∀ i : Fin d, AnalyticOnNhd ℝ (Function.uncurry (sys.V i)) Ω)
    (hcomp : IsHigherDimFrobeniusCompatibleOn sys Ω) (hW : ∀ i : Fin d, 0 ≤ W i)
    (hX₀ : PDE.IsFrobeniusSystemRaySolOn Ω (fun i ↦ Function.uncurry (sys.V i)) X₀
      (hyperrectDomain W)) :
    ∃ U : Set (Fin d → ℝ), ∃ X : (Fin d → ℝ) → EuclideanSpace ℝ (Fin m),
      IsOpen U ∧ hyperrectDomain W ⊆ U ∧ IsConnected U ∧
      AnalyticOnNhd ℝ X U ∧
      (∀ s ∈ U, (s, X s) ∈ Ω) ∧
      IsHigherDimGeneratorSolOn sys X U ∧
      IsHigherDimGeneratorSolOn sys X (hyperrectDomain W) ∧
      Set.EqOn X X₀ (hyperrectDomain W) ∧
      ∀ ⦃Y : (Fin d → ℝ) → EuclideanSpace ℝ (Fin m)⦄ ⦃s₀ : Fin d → ℝ⦄,
        PDE.IsFrobeniusSystemRaySolOn Ω (fun i ↦ Function.uncurry (sys.V i)) Y
          (hyperrectDomain W) →
        s₀ ∈ hyperrectDomain W → Y s₀ = X₀ s₀ → Set.EqOn Y X (hyperrectDomain W) := by
  have hcomp_pde := (isHigherDimFrobeniusCompatibleOn_iff_isFrobeniusCompatibleOn hV).mp hcomp
  obtain ⟨U, X, hU_open, hSU, hU_conn, hX_an, hX_pde, hX_eq, huniq⟩ :=
    PDE.exists_analyticOnNhd_frobenius_of_raySolOn_convex hΩ hV hcomp_pde
      (convex_hyperrectDomain W) hX₀
  have hmap : ∀ s ∈ U, (s, X s) ∈ Ω := fun _ hs ↦ hX_pde.mem_domain hs
  have hX_sol : IsHigherDimGeneratorSolOn sys X U :=
    (isHigherDimGeneratorSolOn_iff_isFrobeniusSystemSolOn hX_an hmap).mpr hX_pde
  exact ⟨U, X, hU_open, hSU, hU_conn (nonempty_hyperrectDomain hW), hX_an, hmap, hX_sol,
    hX_sol.mono hSU, hX_eq, huniq⟩

/-- Higher-dimensional global real-analytic extension across `hyperrectDomain W` from finite radial
ODE trajectories on $[0, 1]$ emanating from $(s_0, x_0) \in \Omega$. -/
theorem higherDim_frobenius_global_radial_extension {d m : ℕ}
    {sys : HigherDimGeneratorSystem d m}
    {Ω : Set ((Fin d → ℝ) × EuclideanSpace ℝ (Fin m))}
    {W s₀ : Fin d → ℝ} {x₀ : EuclideanSpace ℝ (Fin m)}
    (hΩ : IsOpen Ω) (hV : ∀ i : Fin d, AnalyticOnNhd ℝ (Function.uncurry (sys.V i)) Ω)
    (hcomp : IsHigherDimFrobeniusCompatibleOn sys Ω)
    (hs₀ : s₀ ∈ hyperrectDomain W) (hp₀ : (s₀, x₀) ∈ Ω)
    (hrad : ∀ s ∈ hyperrectDomain W, ∃ y : ℝ → EuclideanSpace ℝ (Fin m),
      ContinuousOn y (Set.Icc 0 1) ∧ y 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 1, ((1 - t) • s₀ + t • s, y t) ∈ Ω) ∧
      (∀ t ∈ Set.Icc 0 1,
        HasDerivWithinAt y
          (∑ i : Fin d, (s i - s₀ i) • sys.V i ((1 - t) • s₀ + t • s) (y t))
          (Set.Icc 0 1) t)) :
    ∃ U : Set (Fin d → ℝ), ∃ X : (Fin d → ℝ) → EuclideanSpace ℝ (Fin m),
      IsOpen U ∧ hyperrectDomain W ⊆ U ∧ IsConnected U ∧
      AnalyticOnNhd ℝ X U ∧
      (∀ s ∈ U, (s, X s) ∈ Ω) ∧
      IsHigherDimGeneratorSolOn sys X U ∧
      IsHigherDimGeneratorSolOn sys X (hyperrectDomain W) ∧
      X s₀ = x₀ ∧
      (∀ ⦃s : Fin d → ℝ⦄ ⦃y : ℝ → EuclideanSpace ℝ (Fin m)⦄, s ∈ hyperrectDomain W →
        ContinuousOn y (Set.Icc 0 1) → y 0 = x₀ →
        (∀ t ∈ Set.Icc 0 1,
          HasDerivWithinAt y
            (∑ i : Fin d, (s i - s₀ i) • sys.V i ((1 - t) • s₀ + t • s) (y t))
            (Set.Icc 0 1) t) →
        X s = y 1) ∧
      (∀ ⦃Y : (Fin d → ℝ) → EuclideanSpace ℝ (Fin m)⦄,
        IsHigherDimGeneratorSolOn sys Y (hyperrectDomain W) → Y s₀ = x₀ →
        Set.EqOn Y X (hyperrectDomain W)) := by
  have hcomp_pde := (isHigherDimFrobeniusCompatibleOn_iff_isFrobeniusCompatibleOn hV).mp hcomp
  obtain ⟨U, X, hU_open, hSU, hU_conn, hX_an, hX_pde, hXs₀, hterm⟩ :=
    PDE.exists_analyticOnNhd_frobenius_of_radial_ode_convex hΩ hV hcomp_pde
      (convex_hyperrectDomain W) hs₀ hp₀ hrad
  have hmap : ∀ s ∈ U, (s, X s) ∈ Ω := fun _ hs ↦ hX_pde.mem_domain hs
  have hX_sol : IsHigherDimGeneratorSolOn sys X U :=
    (isHigherDimGeneratorSolOn_iff_isFrobeniusSystemSolOn hX_an hmap).mpr hX_pde
  refine ⟨U, X, hU_open, hSU, hU_conn, hX_an, hmap, hX_sol, hX_sol.mono hSU, hXs₀, hterm, ?_⟩
  intro Y hY hY0
  exact (eqOn_higherDimGeneratorSolOn_hyperrectDomain hΩ hV hs₀
    (fun s hs ↦ hmap s (hSU hs)) (hX_sol.mono hSU) hY (hXs₀.trans hY0.symm)).symm

/-- **Theorem 2.1 (Global Analytic Extension of Ray Solutions to $D = [0, W] \times [0, L]$).** Any
continuous ray-differentiable solution on `patchDomain W L` extends to a real-analytic solution on
a connected open neighborhood $U \supseteq D$, uniquely determined on $D$ by any basepoint value. -/
theorem thm_integrability_global_raySol_extension {n : ℕ}
    {sys : PatchGeneratorSystem n} {Ω : Set ((ℝ × ℝ) × EuclideanSpace ℝ (Fin n))}
    {W L : ℝ} {X₀ : ℝ × ℝ → EuclideanSpace ℝ (Fin n)}
    (hΩ : IsOpen Ω)
    (hV₁ : AnalyticOnNhd ℝ (Function.uncurry sys.V₁) Ω)
    (hV₂ : AnalyticOnNhd ℝ (Function.uncurry sys.V₂) Ω)
    (hcomp : IsFrobeniusCompatible2DOn sys Ω) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (hX₀ : PDE.IsFrobeniusSystemRaySolOn (Prod.map finTwoCLE id ⁻¹' Ω)
      (fun i ↦ Function.uncurry (sys.toHigherDim.V i)) (X₀ ∘ finTwoCLE)
      (finTwoCLE ⁻¹' patchDomain W L)) :
    ∃ U : Set (ℝ × ℝ), ∃ X : ℝ × ℝ → EuclideanSpace ℝ (Fin n),
      IsOpen U ∧ patchDomain W L ⊆ U ∧ IsConnected U ∧
      AnalyticOnNhd ℝ X U ∧
      (∀ s ∈ U, (s, X s) ∈ Ω) ∧
      IsPatchGeneratorSolOn sys X U ∧
      IsPatchGeneratorSolOn sys X (patchDomain W L) ∧
      Set.EqOn X X₀ (patchDomain W L) ∧
      ∀ ⦃Y : ℝ × ℝ → EuclideanSpace ℝ (Fin n)⦄ ⦃s₀ : ℝ × ℝ⦄,
        PDE.IsFrobeniusSystemRaySolOn (Prod.map finTwoCLE id ⁻¹' Ω)
          (fun i ↦ Function.uncurry (sys.toHigherDim.V i)) (Y ∘ finTwoCLE)
          (finTwoCLE ⁻¹' patchDomain W L) →
        s₀ ∈ patchDomain W L → Y s₀ = X₀ s₀ → Set.EqOn Y X (patchDomain W L) := by
  have hΩ' : IsOpen (Prod.map finTwoCLE id ⁻¹' Ω) :=
    hΩ.preimage (finTwoCLE.continuous.prodMap continuous_id)
  have hWL : ∀ i : Fin 2, 0 ≤ (![W, L] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> [exact hW; exact hL]
  rw [preimage_finTwoCLE_patchDomain] at hX₀
  obtain ⟨U', X', hU'_open, hSU', hU'_conn, hX'_an, hmap', hX'_sol, _, hX'_eq, huniq'⟩ :=
    higherDim_frobenius_global_raySol_extension hΩ' (analyticOnNhd_toHigherDim_V hV₁ hV₂)
      ((isFrobeniusCompatible2DOn_iff_higherDim sys Ω).mp hcomp) hWL hX₀
  let U : Set (ℝ × ℝ) := finTwoCLE.symm ⁻¹' U'
  let X : ℝ × ℝ → EuclideanSpace ℝ (Fin n) := X' ∘ finTwoCLE.symm
  have hU_img : U = finTwoCLE '' U' := by
    ext p; refine ⟨fun hp ↦ ⟨finTwoCLE.symm p, hp, finTwoCLE.right_inv p⟩, ?_⟩
    rintro ⟨s, hs, rfl⟩
    simpa only [U, Set.mem_preimage, finTwoCLE.symm_apply_apply s] using hs
  have hSU : patchDomain W L ⊆ U := fun p hp ↦ by
    refine hSU' ?_
    rw [← preimage_finTwoCLE_patchDomain]; simpa using hp
  have hX_sol : IsPatchGeneratorSolOn sys X U := by
    rw [isPatchGeneratorSolOn_iff_higherDim]
    have hcomp_eq : X ∘ finTwoCLE = X' := by
      funext s
      exact congrArg X' (finTwoCLE.left_inv s)
    have hpre_eq : finTwoCLE ⁻¹' U = U' := by ext s; simp [U]
    rwa [hcomp_eq, hpre_eq]
  refine ⟨U, X, hU'_open.preimage finTwoCLE.symm.continuous, hSU,
    hU_img ▸ hU'_conn.image _ finTwoCLE.continuous.continuousOn,
    hX'_an.comp (finTwoCLE.symm.toContinuousLinearMap.analyticOnNhd _) (fun _ hs ↦ hs),
    fun s hs ↦ by simpa [X] using hmap' (finTwoCLE.symm s) hs,
    hX_sol, hX_sol.mono hSU,
    fun p hp ↦ by
      have hp' : finTwoCLE.symm p ∈ hyperrectDomain ![W, L] := by
        rw [← preimage_finTwoCLE_patchDomain]; simpa using hp
      simpa [X] using hX'_eq hp',
    ?_⟩
  intro Y s₀ hY hs₀ hY0 p hp
  rw [preimage_finTwoCLE_patchDomain] at hY
  have hs₀' : finTwoCLE.symm s₀ ∈ hyperrectDomain ![W, L] := by
    rw [← preimage_finTwoCLE_patchDomain]; simpa using hs₀
  have hp' : finTwoCLE.symm p ∈ hyperrectDomain ![W, L] := by
    rw [← preimage_finTwoCLE_patchDomain]; simpa using hp
  simpa [X, Function.comp_def] using huniq' hY hs₀' (by simpa [Function.comp_def] using hY0) hp'

/-- **Theorem 2.1 (Global Analytic Extension from Finite Radial Trajectories to
$D = [0, W] \times [0, L]$).** When radial integration from $(s_0, x_0) \in \Omega$ (`s₀ ∈ D`)
remains finite in $\Omega$ along $[0, 1]$ to every point of $D = [0, W] \times [0, L]$, the
solution extends analytically to a connected open neighborhood $U \supseteq D$ and is the unique
solution on $D$ taking value $x_0$ at $s_0$. -/
theorem thm_integrability_global_radial_extension {n : ℕ}
    {sys : PatchGeneratorSystem n} {Ω : Set ((ℝ × ℝ) × EuclideanSpace ℝ (Fin n))}
    {W L : ℝ} {s₀ : ℝ × ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hΩ : IsOpen Ω)
    (hV₁ : AnalyticOnNhd ℝ (Function.uncurry sys.V₁) Ω)
    (hV₂ : AnalyticOnNhd ℝ (Function.uncurry sys.V₂) Ω)
    (hcomp : IsFrobeniusCompatible2DOn sys Ω)
    (hs₀ : s₀ ∈ patchDomain W L) (hp₀ : (s₀, x₀) ∈ Ω)
    (hrad : ∀ s ∈ patchDomain W L, ∃ y : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn y (Set.Icc 0 1) ∧ y 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 1, ((1 - t) • s₀ + t • s, y t) ∈ Ω) ∧
      (∀ t ∈ Set.Icc 0 1,
        HasDerivWithinAt y
          ((s.1 - s₀.1) • sys.V₁ ((1 - t) • s₀ + t • s) (y t) +
            (s.2 - s₀.2) • sys.V₂ ((1 - t) • s₀ + t • s) (y t))
          (Set.Icc 0 1) t)) :
    ∃ U : Set (ℝ × ℝ), ∃ X : ℝ × ℝ → EuclideanSpace ℝ (Fin n),
      IsOpen U ∧ patchDomain W L ⊆ U ∧ IsConnected U ∧
      AnalyticOnNhd ℝ X U ∧
      (∀ s ∈ U, (s, X s) ∈ Ω) ∧
      IsPatchGeneratorSolOn sys X U ∧
      IsPatchGeneratorSolOn sys X (patchDomain W L) ∧
      X s₀ = x₀ ∧
      (∀ ⦃s : ℝ × ℝ⦄ ⦃y : ℝ → EuclideanSpace ℝ (Fin n)⦄, s ∈ patchDomain W L →
        ContinuousOn y (Set.Icc 0 1) → y 0 = x₀ →
        (∀ t ∈ Set.Icc 0 1,
          HasDerivWithinAt y
            ((s.1 - s₀.1) • sys.V₁ ((1 - t) • s₀ + t • s) (y t) +
              (s.2 - s₀.2) • sys.V₂ ((1 - t) • s₀ + t • s) (y t))
            (Set.Icc 0 1) t) →
        X s = y 1) ∧
      (∀ ⦃Y : ℝ × ℝ → EuclideanSpace ℝ (Fin n)⦄,
        IsPatchGeneratorSolOn sys Y (patchDomain W L) → Y s₀ = x₀ →
        Set.EqOn Y X (patchDomain W L)) := by
  have hΩ' : IsOpen (Prod.map finTwoCLE id ⁻¹' Ω) :=
    hΩ.preimage (finTwoCLE.continuous.prodMap continuous_id)
  have hs₀' : finTwoCLE.symm s₀ ∈ hyperrectDomain ![W, L] := by
    rw [← preimage_finTwoCLE_patchDomain]; simpa using hs₀
  have hp₀' : (finTwoCLE.symm s₀, x₀) ∈ Prod.map finTwoCLE id ⁻¹' Ω := by simp [hp₀]
  have hrad' : ∀ s' ∈ hyperrectDomain ![W, L], ∃ y : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn y (Set.Icc 0 1) ∧ y 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 1, ((1 - t) • finTwoCLE.symm s₀ + t • s', y t) ∈
        Prod.map finTwoCLE id ⁻¹' Ω) ∧
      (∀ t ∈ Set.Icc 0 1,
        HasDerivWithinAt y
          (∑ i : Fin 2, (s' i - (finTwoCLE.symm s₀) i) •
            sys.toHigherDim.V i ((1 - t) • finTwoCLE.symm s₀ + t • s') (y t))
          (Set.Icc 0 1) t) := by
    intro s' hs'
    have hs_mem : finTwoCLE s' ∈ patchDomain W L := by
      rwa [← preimage_finTwoCLE_patchDomain] at hs'
    obtain ⟨y, hy_c, hy0, hy_m, hy_d⟩ := hrad (finTwoCLE s') hs_mem
    have hpt : ∀ t : ℝ,
        finTwoCLE ((1 - t) • finTwoCLE.symm s₀ + t • s') =
          (1 - t) • s₀ + t • finTwoCLE s' := fun t ↦ by
      rw [map_add, map_smul, map_smul, finTwoCLE.apply_symm_apply]
    refine ⟨y, hy_c, hy0, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · change (finTwoCLE ((1 - t) • finTwoCLE.symm s₀ + t • s'), y t) ∈ Ω
      rw [hpt t]
      exact hy_m t ht
    · have hd := hy_d t ht
      have hvec : (∑ i : Fin 2, (s' i - finTwoCLE.symm s₀ i) •
            sys.toHigherDim.V i ((1 - t) • finTwoCLE.symm s₀ + t • s') (y t)) =
          ((finTwoCLE s').1 - s₀.1) • sys.V₁ ((1 - t) • s₀ + t • finTwoCLE s') (y t) +
            ((finTwoCLE s').2 - s₀.2) • sys.V₂ ((1 - t) • s₀ + t • finTwoCLE s') (y t) := by
        rw [Fin.sum_univ_two, sys.toHigherDim_V_zero, sys.toHigherDim_V_one, hpt t]
        simp
      rw [hvec]
      exact hd
  obtain ⟨U', X', hU'_open, hSU', hU'_conn, hX'_an, hmap', hX'_sol, _, hXs₀', hterm', _⟩ :=
    higherDim_frobenius_global_radial_extension hΩ' (analyticOnNhd_toHigherDim_V hV₁ hV₂)
      ((isFrobeniusCompatible2DOn_iff_higherDim sys Ω).mp hcomp) hs₀' hp₀' hrad'
  let U : Set (ℝ × ℝ) := finTwoCLE.symm ⁻¹' U'
  let X : ℝ × ℝ → EuclideanSpace ℝ (Fin n) := X' ∘ finTwoCLE.symm
  have hU_img : U = finTwoCLE '' U' := by
    ext p; refine ⟨fun hp ↦ ⟨finTwoCLE.symm p, hp, finTwoCLE.right_inv p⟩, ?_⟩
    rintro ⟨s, hs, rfl⟩
    simpa only [U, Set.mem_preimage, finTwoCLE.symm_apply_apply s] using hs
  have hSU : patchDomain W L ⊆ U := fun p hp ↦ by
    refine hSU' ?_
    rw [← preimage_finTwoCLE_patchDomain]; simpa using hp
  have hmap : ∀ s ∈ U, (s, X s) ∈ Ω := fun s hs ↦ by
    simpa [X] using hmap' (finTwoCLE.symm s) hs
  have hX_sol : IsPatchGeneratorSolOn sys X U := by
    rw [isPatchGeneratorSolOn_iff_higherDim]
    have hcomp_eq : X ∘ finTwoCLE = X' := by
      funext s
      exact congrArg X' (finTwoCLE.left_inv s)
    have hpre_eq : finTwoCLE ⁻¹' U = U' := by ext s; simp [U]
    rwa [hcomp_eq, hpre_eq]
  refine ⟨U, X, hU'_open.preimage finTwoCLE.symm.continuous, hSU,
    hU_img ▸ hU'_conn.image _ finTwoCLE.continuous.continuousOn,
    hX'_an.comp (finTwoCLE.symm.toContinuousLinearMap.analyticOnNhd _) (fun _ hs ↦ hs),
    hmap, hX_sol, hX_sol.mono hSU, hXs₀', ?_, ?_⟩
  · intro s y hs hy_c hy0 hy_d
    have hs' : finTwoCLE.symm s ∈ hyperrectDomain ![W, L] := by
      rw [← preimage_finTwoCLE_patchDomain]; simpa using hs
    have hpt : ∀ t : ℝ,
        finTwoCLE ((1 - t) • finTwoCLE.symm s₀ + t • finTwoCLE.symm s) =
          (1 - t) • s₀ + t • s := fun t ↦ by
      rw [map_add, map_smul, map_smul, finTwoCLE.apply_symm_apply, finTwoCLE.apply_symm_apply]
    refine hterm' hs' hy_c hy0 fun t ht ↦ ?_
    have hvec : (∑ i : Fin 2, (finTwoCLE.symm s i - finTwoCLE.symm s₀ i) •
          sys.toHigherDim.V i ((1 - t) • finTwoCLE.symm s₀ + t • finTwoCLE.symm s) (y t)) =
        (s.1 - s₀.1) • sys.V₁ ((1 - t) • s₀ + t • s) (y t) +
          (s.2 - s₀.2) • sys.V₂ ((1 - t) • s₀ + t • s) (y t) := by
      rw [Fin.sum_univ_two, sys.toHigherDim_V_zero, sys.toHigherDim_V_one, hpt t]
      simp
    rw [hvec]
    exact hy_d t ht
  · intro Y hY hY0
    exact (eqOn_patchGeneratorSolOn_patchDomain hΩ hV₁ hV₂ hs₀
      (fun s hs ↦ hmap s (hSU hs)) (hX_sol.mono hSU) hY (hXs₀'.trans hY0.symm)).symm

/-- **Sharpness of the finiteness hypothesis in Theorem 2.1.** The polynomial generator system
$V_1(s, x) = 0$, $V_2(s, x) = x_0^2 e_0$ on $(\mathbb{R} \times \mathbb{R}) \times \mathbb{R}^1$ is
globally real-analytic and Frobenius compatible everywhere, and admits the local real-analytic
solution $X_{\mathrm{loc}}(s) = (1 - s_2)^{-1} e_0$ on $\{s_2 < 1\}$ with $X_{\mathrm{loc}}(0, 0) =
e_0$, yet admits **no** solution on $D = [0, 1] \times [0, 2]$ satisfying $X(0, 0) = e_0$. -/
theorem integrability_blowup_without_finiteness :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let sys : PatchGeneratorSystem 1 :=
      ⟨fun _ _ ↦ 0, fun _ x ↦ (x 0 ^ 2) • EuclideanSpace.single 0 (1 : ℝ)⟩
    let X_loc : ℝ × ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ (1 - s.2)⁻¹ • e₀
    AnalyticOnNhd ℝ (Function.uncurry sys.V₁) Set.univ ∧
      AnalyticOnNhd ℝ (Function.uncurry sys.V₂) Set.univ ∧
      IsFrobeniusCompatible2DOn sys Set.univ ∧
      IsOpen {s : ℝ × ℝ | s.2 < 1} ∧
      (0, 0) ∈ {s : ℝ × ℝ | s.2 < 1} ∧
      AnalyticOnNhd ℝ X_loc {s : ℝ × ℝ | s.2 < 1} ∧
      IsPatchGeneratorSolOn sys X_loc {s : ℝ × ℝ | s.2 < 1} ∧
      X_loc (0, 0) = e₀ ∧
      ¬ ∃ X : ℝ × ℝ → EuclideanSpace ℝ (Fin 1),
        IsPatchGeneratorSolOn sys X (patchDomain 1 2) ∧ X (0, 0) = e₀ := by
  intro e₀ sys X_loc
  have hV₁_an : AnalyticOnNhd ℝ (Function.uncurry sys.V₁) Set.univ := by
    change AnalyticOnNhd ℝ
      (fun _ : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1))) Set.univ
    exact analyticOnNhd_const
  have hV₂_an : AnalyticOnNhd ℝ (Function.uncurry sys.V₂) Set.univ := by
    let coord0 : ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap).comp
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 1)))
    have hsq : AnalyticOnNhd ℝ (fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 1) ↦ (coord0 p) ^ 2)
        Set.univ := (coord0.analyticOnNhd Set.univ).pow 2
    exact AnalyticOnNhd.congr isOpen_univ (hsq.smul analyticOnNhd_const) (fun _ _ ↦ rfl)
  have hcomp : IsFrobeniusCompatible2DOn sys Set.univ := by
    rw [isFrobeniusCompatible2DOn_iff]
    intro p _
    dsimp [sys]
    simp [fderiv_const_apply]
  have hU_open : IsOpen {s : ℝ × ℝ | s.2 < 1} := isOpen_lt continuous_snd continuous_const
  have h00_mem : ((0 : ℝ), (0 : ℝ)) ∈ {s : ℝ × ℝ | s.2 < 1} := by simp
  have hX_loc_an : AnalyticOnNhd ℝ X_loc {s : ℝ × ℝ | s.2 < 1} := by
    have hsnd : AnalyticOnNhd ℝ (fun s : ℝ × ℝ ↦ 1 - s.2) {s : ℝ × ℝ | s.2 < 1} :=
      analyticOnNhd_const.sub ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticOnNhd _)
    exact (hsnd.inv fun s (hs : s.2 < 1) ↦ sub_ne_zero.mpr hs.ne').smul analyticOnNhd_const
  have hX_loc_sol : IsPatchGeneratorSolOn sys X_loc {s : ℝ × ℝ | s.2 < 1} := by
    rw [isPatchGeneratorSolOn_iff]
    intro s (hs : s.2 < 1)
    have hne : 1 - s.2 ≠ 0 := sub_ne_zero.mpr hs.ne'
    refine ⟨?_, ?_⟩
    · simpa [X_loc, sys] using hasDerivAt_const s.1 ((1 - s.2)⁻¹ • e₀)
    · have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s.2 := by
        simpa using ((hasDerivAt_const s.2 (1 : ℝ)).fun_sub (hasDerivAt_id s.2))
      have hinv : HasDerivAt (fun t : ℝ ↦ (1 - t)⁻¹) (- (-1) / (1 - s.2) ^ 2) s.2 :=
        hsub.inv hne
      have hd := hinv.smul_const e₀
      refine hd.congr_deriv ?_
      dsimp [sys, X_loc, e₀]
      congr 1
      simp only [Pi.single_apply, ↓reduceIte, mul_one]
      field_simp [hne]
  refine ⟨hV₁_an, hV₂_an, hcomp, hU_open, h00_mem, hX_loc_an, hX_loc_sol, by simp [X_loc], ?_⟩
  rintro ⟨X, hX_sol, hX0⟩
  have h01_mem : ((0 : ℝ), (1 : ℝ)) ∈ patchDomain 1 2 := by
    rw [mem_patchDomain_iff]; norm_num
  have hcont_at : ContinuousAt (fun t : ℝ ↦ X (0, t) 0) 1 := by
    let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap
    exact proj0.continuous.continuousAt.comp (hX_sol.hasDerivAt_snd h01_mem).continuousAt
  have heq_seq : ∀ m : ℕ, X (0, 1 - ((m : ℝ) + 2)⁻¹) 0 = (m : ℝ) + 2 := by
    intro m
    let ε : ℝ := ((m : ℝ) + 2)⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr (by positivity)
    have hε_lt : ε < 1 := inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < (m : ℝ) + 2)
    have h00_sub : ((0 : ℝ), (0 : ℝ)) ∈ patchDomain 1 (1 - ε) := by
      rw [mem_patchDomain_iff]; exact ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by linarith⟩⟩
    have hsub_D : patchDomain 1 (1 - ε) ⊆ patchDomain 1 2 := fun s hs ↦ by
      rw [mem_patchDomain_iff] at hs ⊢
      exact ⟨hs.1, hs.2.1, hs.2.2.trans (by linarith)⟩
    have hsub_loc : patchDomain 1 (1 - ε) ⊆ {s : ℝ × ℝ | s.2 < 1} := fun s hs ↦ by
      rw [mem_patchDomain_iff] at hs
      exact hs.2.2.trans_lt (by linarith)
    have heq := eqOn_patchGeneratorSolOn_patchDomain isOpen_univ hV₁_an hV₂_an h00_sub
      (fun _ _ ↦ Set.mem_univ _) (hX_sol.mono hsub_D) (hX_loc_sol.mono hsub_loc)
      (by simpa [X_loc] using hX0)
    have hpt_mem : ((0 : ℝ), 1 - ε) ∈ patchDomain 1 (1 - ε) := by
      rw [mem_patchDomain_iff]; exact ⟨⟨le_rfl, zero_le_one⟩, ⟨by linarith, le_rfl⟩⟩
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (heq hpt_mem)
    simpa [X_loc, e₀, ε] using hval
  have htend_arg : Tendsto (fun m : ℕ ↦ 1 - ((m : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
    have hinv0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hinv0
  have htend_nhds : Tendsto (fun m : ℕ ↦ (m : ℝ) + 2) atTop (𝓝 (X (0, 1) 0)) :=
    (hcont_at.tendsto.comp htend_arg).congr fun m ↦ heq_seq m
  have htend_top : Tendsto (fun m : ℕ ↦ (m : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact not_tendsto_nhds_of_tendsto_atTop htend_top _ htend_nhds

end IntegrabilityAndExtension

/-! ### Section 3: Cauchy Boundary Admissibility & Recursive Patch-Tree Uniqueness -/

section BoundaryAdmissibilityAndTreeUniqueness

/-- Admissibility of a base-interface state curve $X_0 : [0, W] \to \mathbb{R}^n$ for a generator
system `sys` along $s_2 = 0$: $X_0'(s_1) = V_1(s_1, 0, X_0(s_1))$ for all $s_1 \in [0, W]$
(Definition 2.2(4)). -/
def IsAdmissibleBaseState {n : ℕ} (sys : PatchGeneratorSystem n) (W : ℝ)
    (X₀ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ s₁ ∈ Set.Icc 0 W, HasDerivAt X₀ (sys.V₁ (s₁, 0) (X₀ s₁)) s₁

/-- Explicit unfolding of `IsAdmissibleBaseState`. -/
lemma isAdmissibleBaseState_def {n : ℕ} (sys : PatchGeneratorSystem n) (W : ℝ)
    (X₀ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsAdmissibleBaseState sys W X₀ ↔
      ∀ s₁ ∈ Set.Icc 0 W, HasDerivAt X₀ (sys.V₁ (s₁, 0) (X₀ s₁)) s₁ :=
  Iff.rfl

/-- Pointwise derivative characterization of `IsAdmissibleBaseState`. -/
@[simp, grind =]
lemma isAdmissibleBaseState_iff {n : ℕ} (sys : PatchGeneratorSystem n) (W : ℝ)
    (X₀ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsAdmissibleBaseState sys W X₀ ↔
      ∀ s₁ ∈ Set.Icc 0 W, HasDerivAt X₀ (sys.V₁ (s₁, 0) (X₀ s₁)) s₁ :=
  Iff.rfl

/-- Restricting any patch generator solution on `patchDomain W L` ($L \ge 0$) to the base edge
$s_2 = 0$ yields an admissible base state `IsAdmissibleBaseState sys W`. -/
theorem IsPatchGeneratorSolOn.isAdmissibleBaseState {n : ℕ} {sys : PatchGeneratorSystem n}
    {X : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {W L : ℝ}
    (hX : IsPatchGeneratorSolOn sys X (patchDomain W L)) (hL : 0 ≤ L) :
    IsAdmissibleBaseState sys W (fun s₁ ↦ X (s₁, 0)) := by
  rw [isAdmissibleBaseState_iff]
  intro s₁ hs₁
  exact hX.hasDerivAt_fst (s := (s₁, 0))
    (mem_patchDomain_iff.mpr ⟨Set.mem_Icc.mp hs₁, ⟨le_rfl, hL⟩⟩)

/-- **Preservation of boundary admissibility under intertwining interface transport
(Definition 2.2(4) & Definition 3.1).** If $X_p$ solves `sys_p` on `patchDomain W L` ($L \ge 0$)
and $T$ intertwines `sys_p.V₁ (s₁, L)` with `sys_c.V₁ (s₁, 0)` along $s_1 \in [0, W]$, then the
inherited child base state $s_1 \mapsto T(X_p(s_1, L))$ satisfies `IsAdmissibleBaseState sys_c W`
(and is real-analytic on $[0, W]$ whenever $X_p$ and $T$ are real-analytic). -/
theorem isAdmissibleBaseState_transport_of_intertwining {n : ℕ}
    {sys_p sys_c : PatchGeneratorSystem n}
    {Xp : ℝ × ℝ → EuclideanSpace ℝ (Fin n)}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {W L : ℝ} {U : Set (ℝ × ℝ)}
    (hL : 0 ≤ L) (hSU : patchDomain W L ⊆ U)
    (hXp_sol : IsPatchGeneratorSolOn sys_p Xp (patchDomain W L))
    (hXp_an : AnalyticOnNhd ℝ Xp U) (hT_an : AnalyticOnNhd ℝ T Set.univ)
    (hintertwine : ∀ s₁ ∈ Set.Icc 0 W,
      fderiv ℝ T (Xp (s₁, L)) (sys_p.V₁ (s₁, L) (Xp (s₁, L))) =
        sys_c.V₁ (s₁, 0) (T (Xp (s₁, L)))) :
    IsAdmissibleBaseState sys_c W (fun s₁ ↦ T (Xp (s₁, L))) ∧
      AnalyticOnNhd ℝ (fun s₁ ↦ T (Xp (s₁, L))) (Set.Icc 0 W) := by
  refine ⟨?_, ?_⟩
  · rw [isAdmissibleBaseState_iff]
    intro s₁ hs₁
    have hmem : (s₁, L) ∈ patchDomain W L :=
      mem_patchDomain_iff.mpr ⟨Set.mem_Icc.mp hs₁, ⟨hL, le_rfl⟩⟩
    have hT_diff : DifferentiableAt ℝ T (Xp (s₁, L)) :=
      (hT_an (Xp (s₁, L)) (Set.mem_univ _)).differentiableAt
    have hcomp := hT_diff.hasFDerivAt.comp_hasDerivAt s₁ (hXp_sol.hasDerivAt_fst hmem)
    simpa [Function.comp_def, hintertwine s₁ hs₁] using hcomp
  · have htip_an : AnalyticOnNhd ℝ (fun s₁ : ℝ ↦ Xp (s₁, L)) (Set.Icc 0 W) :=
      hXp_an.curry_left.mono fun s₁ hs₁ ↦
        hSU (mem_patchDomain_iff.mpr ⟨Set.mem_Icc.mp hs₁, ⟨hL, le_rfl⟩⟩)
    exact hT_an.comp htip_an (Set.mapsTo_univ _ _)

/-- **Recursive state uniqueness for `AnalyticPatchTree`s.** Two `AnalyticPatchTree`s sharing
`(W, L, sys, transport)` whose generator fields are real-analytic on open domains $\Omega_w$
containing the first tree's patch graphs and agreeing at the root corner `(0, 0)` agree on
`patchDomain W L` at every branch word `w`. -/
theorem AnalyticPatchTree.state_eqOn_of_root_eq {N n e : ℕ}
    (T₁ T₂ : AnalyticPatchTree N n e)
    {Ω : Dynamics.Word (Fin N) → Set ((ℝ × ℝ) × EuclideanSpace ℝ (Fin n))}
    (hΩ : ∀ w, IsOpen (Ω w))
    (hV₁ : ∀ w, AnalyticOnNhd ℝ (Function.uncurry (T₁.sys w).V₁) (Ω w))
    (hV₂ : ∀ w, AnalyticOnNhd ℝ (Function.uncurry (T₁.sys w).V₂) (Ω w))
    (hgraph : ∀ w, ∀ s ∈ patchDomain T₁.W T₁.L, (s, T₁.state w s) ∈ Ω w)
    (hW : T₁.W = T₂.W) (hL : T₁.L = T₂.L)
    (hsys : T₁.sys = T₂.sys) (htrans : T₁.transport = T₂.transport)
    (hroot : T₁.state [] (0, 0) = T₂.state [] (0, 0))
    (w : Dynamics.Word (Fin N)) :
    Set.EqOn (T₁.state w) (T₂.state w) (patchDomain T₁.W T₁.L) := by
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ patchDomain T₁.W T₁.L :=
    mem_patchDomain_iff.mpr ⟨⟨le_rfl, T₁.hW⟩, ⟨le_rfl, T₁.hL⟩⟩
  have h0L : ((0 : ℝ), T₁.L) ∈ patchDomain T₁.W T₁.L :=
    mem_patchDomain_iff.mpr ⟨⟨le_rfl, T₁.hW⟩, ⟨T₁.hL, le_rfl⟩⟩
  refine List.reverseRecOn w ?_ ?_
  · have hsol₂ : IsPatchGeneratorSolOn (T₁.sys []) (T₂.state []) (patchDomain T₁.W T₁.L) := by
      simpa [hW, hL, hsys] using T₂.sol_state []
    exact eqOn_patchGeneratorSolOn_patchDomain (hΩ []) (hV₁ []) (hV₂ []) h00 (hgraph [])
      (T₁.sol_state []) hsol₂ hroot
  · intro u k ih
    have hsol₂ : IsPatchGeneratorSolOn (T₁.sys (u ++ [k])) (T₂.state (u ++ [k]))
        (patchDomain T₁.W T₁.L) := by
      simpa [hW, hL, hsys] using T₂.sol_state (u ++ [k])
    have hinh₁ := (isInheritedBoundaryData_iff _ _ _ _ _).mp (T₁.inherited_state u k) 0
      ⟨le_rfl, T₁.hW⟩
    have hinh₂ := (isInheritedBoundaryData_iff _ _ _ _ _).mp (T₂.inherited_state u k) 0
      ⟨le_rfl, hW ▸ T₁.hW⟩
    have hcorner : T₁.state (u ++ [k]) (0, 0) = T₂.state (u ++ [k]) (0, 0) := by
      rw [hinh₁, hinh₂, ← hL, ← htrans, ih h0L]
    exact eqOn_patchGeneratorSolOn_patchDomain (hΩ (u ++ [k])) (hV₁ (u ++ [k])) (hV₂ (u ++ [k]))
      h00 (hgraph (u ++ [k])) (T₁.sol_state (u ++ [k])) hsol₂ hcorner

/-- **Recursive geometric uniqueness (`realised` and `patchUnion`) for `AnalyticPatchTree`s.** -/
theorem AnalyticPatchTree.patchUnion_eq_of_root_eq {N n e : ℕ}
    (T₁ T₂ : AnalyticPatchTree N n e)
    {Ω : Dynamics.Word (Fin N) → Set ((ℝ × ℝ) × EuclideanSpace ℝ (Fin n))}
    (hΩ : ∀ w, IsOpen (Ω w))
    (hV₁ : ∀ w, AnalyticOnNhd ℝ (Function.uncurry (T₁.sys w).V₁) (Ω w))
    (hV₂ : ∀ w, AnalyticOnNhd ℝ (Function.uncurry (T₁.sys w).V₂) (Ω w))
    (hgraph : ∀ w, ∀ s ∈ patchDomain T₁.W T₁.L, (s, T₁.state w s) ∈ Ω w)
    (hW : T₁.W = T₂.W) (hL : T₁.L = T₂.L)
    (hsys : T₁.sys = T₂.sys) (htrans : T₁.transport = T₂.transport) (hproj : T₁.proj = T₂.proj)
    (hroot : T₁.state [] (0, 0) = T₂.state [] (0, 0)) :
    (∀ w, Set.EqOn (T₁.realised w) (T₂.realised w) (patchDomain T₁.W T₁.L)) ∧
      T₁.patchUnion = T₂.patchUnion := by
  have hreal : ∀ w, Set.EqOn (T₁.realised w) (T₂.realised w) (patchDomain T₁.W T₁.L) := by
    intro w s hs
    have hst := T₁.state_eqOn_of_root_eq T₂ hΩ hV₁ hV₂ hgraph hW hL hsys htrans hroot w hs
    simp [SurfacePatchTree.realised_apply, hproj, hst]
  refine ⟨hreal, ?_⟩
  rw [SurfacePatchTree.patchUnion_def, SurfacePatchTree.patchUnion_def, ← hW, ← hL]
  exact Set.iUnion_congr fun w ↦ Set.image_congr (hreal w)

/-- **Higher-dimensional recursive uniqueness for `HigherDimAnalyticPatchTree`s.** -/
theorem HigherDimAnalyticPatchTree.state_eqOn_of_root_eq {N n m e : ℕ}
    (T₁ T₂ : HigherDimAnalyticPatchTree N n m e)
    {Ω : Dynamics.Word (Fin N) → Set ((Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin m))}
    (hΩ : ∀ w, IsOpen (Ω w))
    (hV : ∀ w i, AnalyticOnNhd ℝ (Function.uncurry ((T₁.sys w).V i)) (Ω w))
    (hgraph : ∀ w, ∀ s ∈ hyperrectDomain (Fin.snoc T₁.W T₁.L), (s, T₁.state w s) ∈ Ω w)
    (hW : T₁.W = T₂.W) (hL : T₁.L = T₂.L)
    (hsys : T₁.sys = T₂.sys) (htrans : T₁.transport = T₂.transport) (hproj : T₁.proj = T₂.proj)
    (hroot : T₁.state [] 0 = T₂.state [] 0) :
    (∀ w, Set.EqOn (T₁.state w) (T₂.state w) (hyperrectDomain (Fin.snoc T₁.W T₁.L))) ∧
      (∀ w, Set.EqOn (T₁.realised w) (T₂.realised w) (hyperrectDomain (Fin.snoc T₁.W T₁.L))) ∧
      T₁.patchUnion = T₂.patchUnion := by
  have hsnoc0 : Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin n → ℝ) (0 : ℝ) = 0 := by
    ext i; refine Fin.lastCases ?_ ?_ i <;> simp
  have h0_W : (0 : Fin n → ℝ) ∈ hyperrectDomain T₁.W :=
    mem_hyperrectDomain_iff.mpr fun i ↦ ⟨le_rfl, T₁.hW i⟩
  have h0_dom : (0 : Fin (n + 1) → ℝ) ∈ hyperrectDomain (Fin.snoc T₁.W T₁.L) := by
    rw [← hsnoc0, mem_hyperrectDomain_snoc_iff]; exact ⟨h0_W, le_rfl, T₁.hL⟩
  have h0L_dom : Fin.snoc (0 : Fin n → ℝ) T₁.L ∈ hyperrectDomain (Fin.snoc T₁.W T₁.L) :=
    mem_hyperrectDomain_snoc_iff.mpr ⟨h0_W, T₁.hL, le_rfl⟩
  have hst : ∀ w, Set.EqOn (T₁.state w) (T₂.state w) (hyperrectDomain (Fin.snoc T₁.W T₁.L)) := by
    intro w
    refine List.reverseRecOn w ?_ ?_
    · have hsol₂ : IsHigherDimGeneratorSolOn (T₁.sys []) (T₂.state [])
          (hyperrectDomain (Fin.snoc T₁.W T₁.L)) := by
        simpa [hW, hL, hsys] using T₂.sol_state []
      exact eqOn_higherDimGeneratorSolOn_hyperrectDomain (hΩ []) (hV []) h0_dom (hgraph [])
        (T₁.sol_state []) hsol₂ hroot
    · intro u k ih
      have hsol₂ : IsHigherDimGeneratorSolOn (T₁.sys (u ++ [k])) (T₂.state (u ++ [k]))
          (hyperrectDomain (Fin.snoc T₁.W T₁.L)) := by
        simpa [hW, hL, hsys] using T₂.sol_state (u ++ [k])
      have hinh₁ := (isHigherDimInheritedBoundaryData_iff _ _ _ _ _).mp
        (T₁.inherited_state u k) 0 h0_W
      have hinh₂ := (isHigherDimInheritedBoundaryData_iff _ _ _ _ _).mp
        (T₂.inherited_state u k) 0 (hW ▸ h0_W)
      have hcorner : T₁.state (u ++ [k]) 0 = T₂.state (u ++ [k]) 0 := by
        rw [← hsnoc0, hinh₁, hinh₂, ← hL, ← htrans, ih h0L_dom]
      exact eqOn_higherDimGeneratorSolOn_hyperrectDomain (hΩ (u ++ [k])) (hV (u ++ [k])) h0_dom
        (hgraph (u ++ [k])) (T₁.sol_state (u ++ [k])) hsol₂ hcorner
  have hreal : ∀ w, Set.EqOn (T₁.realised w) (T₂.realised w)
      (hyperrectDomain (Fin.snoc T₁.W T₁.L)) := fun w s hs ↦ by
    simp [HigherDimPatchTree.realised_apply, hproj, hst w hs]
  refine ⟨hst, hreal, ?_⟩
  rw [HigherDimPatchTree.patchUnion_def, HigherDimPatchTree.patchUnion_def, ← hW, ← hL]
  exact Set.iUnion_congr fun w ↦ Set.image_congr (hreal w)

end BoundaryAdmissibilityAndTreeUniqueness

/-! ### Section 4: Patch-Union Slice Foliation Bridge & Remark 3.2 Layered Junction Geometry -/

section SliceFoliationAndJunctionGeometry

/-- Exact decomposition of a two-dimensional `SurfacePatchTree.patchUnion` into the union over
transverse coordinates $c \in [0, W]$ of one-dimensional longitudinal slice curve trees. -/
theorem SurfacePatchTree.patchUnion_eq_biUnion_slices {N n e : ℕ}
    (T : SurfacePatchTree N n e) :
    T.patchUnion =
      ⋃ c ∈ Set.Icc 0 T.W, ⋃ w : Dynamics.Word (Fin N),
        (fun s₂ : ℝ ↦ T.realised w (c, s₂)) '' Set.Icc 0 T.L := by
  ext x
  simp only [SurfacePatchTree.mem_patchUnion_iff, mem_patchDomain_iff, Set.mem_iUnion,
    Set.mem_image, Set.mem_Icc, Prod.exists]
  exact ⟨fun ⟨w, c, s₂, ⟨hc, hs₂⟩, hx⟩ ↦ ⟨c, hc, w, s₂, hs₂, hx⟩,
    fun ⟨c, hc, w, s₂, hs₂, hx⟩ ↦ ⟨w, c, s₂, ⟨hc, hs₂⟩, hx⟩⟩

/-- Exact decomposition of a `HigherDimPatchTree.patchUnion` into the union over $n$-dimensional
transverse coordinates $c \in \mathrm{hyperrectDomain}\,W$ of longitudinal slice curve trees. -/
theorem HigherDimPatchTree.patchUnion_eq_biUnion_slices {N n m e : ℕ}
    (T : HigherDimPatchTree N n m e) :
    T.patchUnion =
      ⋃ c ∈ hyperrectDomain T.W, ⋃ w : Dynamics.Word (Fin N),
        (fun s_last : ℝ ↦ T.realised w (Fin.snoc c s_last)) '' Set.Icc 0 T.L := by
  ext x
  simp only [HigherDimPatchTree.mem_patchUnion_iff, Set.mem_iUnion, Set.mem_image]
  refine ⟨fun ⟨w, s, hs, hx⟩ ↦ ?_, fun ⟨c, hc, w, s_last, hsl, hx⟩ ↦ ?_⟩
  · have hsnoc : Fin.snoc (Fin.init s) (s (Fin.last n)) = s := Fin.snoc_init_self s
    rw [← hsnoc, mem_hyperrectDomain_snoc_iff] at hs
    exact ⟨Fin.init s, hs.1, w, s (Fin.last n), hs.2, by rwa [hsnoc]⟩
  · exact ⟨w, Fin.snoc c s_last, mem_hyperrectDomain_snoc_iff.mpr ⟨hc, hsl⟩, hx⟩

/-- Bridge connecting `AnalyticPatchTree.patchUnion` directly to `sliceCurveTree` and
`thm_foliation_by_fractal_curve_trees_attractor`, deriving smooth root slice curves automatically
from real-analyticity of the root patch realisation. -/
theorem AnalyticPatchTree.foliation_by_sliceCurveTrees {N n e : ℕ}
    (T : AnalyticPatchTree N n e) (hN : 2 ≤ N) (he : 1 ≤ e)
    (hW : 0 < T.W) (hL : 0 < T.L) {A : ℝ} (hA : A ∈ Set.Ioo 0 1)
    {ρ₀ : ℝ → ℝ} (hρ₀ : ContDiffOn ℝ ⊤ ρ₀ (Set.Icc 0 T.W))
    (hr : ∀ c ∈ Set.Icc 0 T.W, sliceContraction ρ₀ A T.L c ∈ Set.Ioo 0 1)
    {branchMap : ℝ → Fin N → EuclideanSpace ℝ (Fin e) → EuclideanSpace ℝ (Fin e)}
    {X V : ℝ → Set (EuclideanSpace ℝ (Fin e))}
    (hslice : ∀ c ∈ Set.Icc 0 T.W, ∀ w : Dynamics.Word (Fin N), ∀ s₂ ∈ Set.Icc 0 T.L,
      T.realised w (c, s₂) = Dynamics.wordMap (branchMap c) w (T.realised [] (c, s₂)))
    (hbranch_smooth : ∀ c ∈ Set.Icc 0 T.W, ∀ k : Fin N, ContDiff ℝ ⊤ (branchMap c k))
    (hlip : ∀ c ∈ Set.Icc 0 T.W, ∀ (k : Fin N), ∀ x y : EuclideanSpace ℝ (Fin e),
      dist (branchMap c k x) (branchMap c k y) ≤ sliceContraction ρ₀ A T.L c * dist x y)
    (hcifs : ∀ c ∈ Set.Icc 0 T.W, Dynamics.IsConformalIFS (branchMap c) (X c) (V c))
    (hsim : ∀ c ∈ Set.Icc 0 T.W, ∀ (k : Fin N), ∀ x ∈ V c,
      ‖fderiv ℝ (branchMap c k) x‖ = sliceContraction ρ₀ A T.L c) :
    T.patchUnion =
      (⋃ c ∈ Set.Icc 0 T.W,
        sliceCurveTree branchMap (fun c s₂ ↦ T.realised [] (c, s₂)) c T.L) ∧
    (∀ (c : ℝ) (hc : c ∈ Set.Icc 0 T.W),
      (∀ w : Dynamics.Word (Fin N),
        ContDiffOn ℝ ⊤ (fun s₂ ↦ T.realised w (c, s₂)) (Set.Icc 0 T.L)) ∧
      dimH (sliceAttractor (by omega : 1 ≤ N) (hr c hc).1 (hr c hc).2 (hlip c hc) :
        Set (EuclideanSpace ℝ (Fin e))) =
        ENNReal.ofReal (sliceDim N ρ₀ A T.L c) ∧
      0 < sliceDim N ρ₀ A T.L c) ∧
    ContDiffOn ℝ ⊤ (sliceDim N ρ₀ A T.L) (Set.Icc 0 T.W) := by
  let e0 : Fin e := ⟨0, he⟩
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin e)) :=
    ⟨0, EuclideanSpace.single e0 (1 : ℝ), fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin e) ↦ v e0) h
      simp at h0⟩
  have hslice_an : ∀ c ∈ Set.Icc 0 T.W, ∀ w : Dynamics.Word (Fin N),
      ContDiffOn ℝ ⊤ (fun s₂ ↦ T.realised w (c, s₂)) (Set.Icc 0 T.L) := by
    intro c hc w
    have han : AnalyticOnNhd ℝ (fun s₂ : ℝ ↦ T.realised w (c, s₂)) (Set.Icc 0 T.L) :=
      (T.analytic_realised w).curry_right.mono fun s₂ hs₂ ↦
        T.patchDomain_subset w (mem_patchDomain_iff.mpr ⟨hc, hs₂⟩)
    exact han.contDiffOn_of_completeSpace.of_le le_top
  have hfol := thm_foliation_by_fractal_curve_trees_attractor (E := EuclideanSpace ℝ (Fin e))
    hN hW hL hA hρ₀ hr (rootCurve := fun c s₂ ↦ T.realised [] (c, s₂))
    hbranch_smooth (fun c hc ↦ hslice_an c hc []) hlip hcifs hsim
  refine ⟨?_, fun c hc ↦ ?_, hfol.2⟩
  · rw [T.patchUnion_eq_biUnion_slices]
    refine Set.iUnion₂_congr fun c hc ↦ ?_
    rw [sliceCurveTree_apply]
    refine Set.iUnion_congr fun w ↦ Set.image_congr fun s₂ hs₂ ↦ ?_
    rw [sliceBranchCurve_apply]
    exact hslice c hc w s₂ hs₂
  · rcases hfol.1 c hc with ⟨_, _, hdim, hpos⟩
    exact ⟨hslice_an c hc, hdim, hpos⟩

/-- Geometric layer $\{w\} \times \gamma_w(D)$ associated with branch word $w$ of a
`SurfacePatchTree` (Remark 3.2). -/
def SurfacePatchTree.layeredPatch {N n e : ℕ} (T : SurfacePatchTree N n e)
    (w : Dynamics.Word (Fin N)) :
    Set (Dynamics.Word (Fin N) × EuclideanSpace ℝ (Fin e)) :=
  ({w} : Set (Dynamics.Word (Fin N))) ×ˢ (T.realised w '' patchDomain T.W T.L)

/-- Explicit unfolding of `SurfacePatchTree.layeredPatch`. -/
lemma SurfacePatchTree.layeredPatch_def {N n e : ℕ} (T : SurfacePatchTree N n e)
    (w : Dynamics.Word (Fin N)) :
    T.layeredPatch w =
      ({w} : Set (Dynamics.Word (Fin N))) ×ˢ (T.realised w '' patchDomain T.W T.L) := by
  rw [SurfacePatchTree.layeredPatch]

/-- Membership characterization for `SurfacePatchTree.layeredPatch`. -/
@[simp, grind =]
lemma SurfacePatchTree.mem_layeredPatch_iff {N n e : ℕ} (T : SurfacePatchTree N n e)
    (w : Dynamics.Word (Fin N)) {p : Dynamics.Word (Fin N) × EuclideanSpace ℝ (Fin e)} :
    p ∈ T.layeredPatch w ↔ p.1 = w ∧ p.2 ∈ T.realised w '' patchDomain T.W T.L := by
  simp [SurfacePatchTree.layeredPatch]

/-- Layered patch-tree union $\bigcup_w (\{w\} \times \gamma_w(D))$ attaching each branch patch on
its own word-indexed geometric layer. -/
def SurfacePatchTree.layeredPatchUnion {N n e : ℕ} (T : SurfacePatchTree N n e) :
    Set (Dynamics.Word (Fin N) × EuclideanSpace ℝ (Fin e)) :=
  ⋃ w : Dynamics.Word (Fin N), T.layeredPatch w

/-- Explicit unfolding of `SurfacePatchTree.layeredPatchUnion`. -/
lemma SurfacePatchTree.layeredPatchUnion_def {N n e : ℕ} (T : SurfacePatchTree N n e) :
    T.layeredPatchUnion = ⋃ w : Dynamics.Word (Fin N), T.layeredPatch w := by
  rw [SurfacePatchTree.layeredPatchUnion]

/-- Membership characterization for `SurfacePatchTree.layeredPatchUnion`. -/
@[simp, grind =]
lemma SurfacePatchTree.mem_layeredPatchUnion_iff {N n e : ℕ} (T : SurfacePatchTree N n e)
    {p : Dynamics.Word (Fin N) × EuclideanSpace ℝ (Fin e)} :
    p ∈ T.layeredPatchUnion ↔ p.2 ∈ T.realised p.1 '' patchDomain T.W T.L := by
  simp only [SurfacePatchTree.layeredPatchUnion, Set.mem_iUnion,
    SurfacePatchTree.mem_layeredPatch_iff]
  exact ⟨fun ⟨w, hw, hp⟩ ↦ hw ▸ hp, fun hp ↦ ⟨p.1, rfl, hp⟩⟩

/-- Projecting `T.layeredPatchUnion` to the ambient Euclidean space via `Prod.snd` recovers the
embedded planar union `T.patchUnion`. -/
theorem SurfacePatchTree.image_snd_layeredPatchUnion {N n e : ℕ} (T : SurfacePatchTree N n e) :
    Prod.snd '' T.layeredPatchUnion = T.patchUnion := by
  ext x
  simp [SurfacePatchTree.mem_layeredPatchUnion_iff, SurfacePatchTree.patchUnion_def, Prod.exists]

/-- Distinct branch words $w_1 \neq w_2$ occupy pairwise disjoint geometric layers
`T.layeredPatch w₁` and `T.layeredPatch w₂`. -/
theorem SurfacePatchTree.disjoint_layeredPatch_of_ne {N n e : ℕ} (T : SurfacePatchTree N n e)
    {w₁ w₂ : Dynamics.Word (Fin N)} (hne : w₁ ≠ w₂) :
    Disjoint (T.layeredPatch w₁) (T.layeredPatch w₂) :=
  Set.disjoint_left.mpr fun _ hp₁ hp₂ ↦ hne (hp₁.1.symm.trans hp₂.1)

private def overlapPatchState (w : Dynamics.Word (Fin 2)) (s : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  s.1 • EuclideanSpace.single 0 (1 : ℝ) +
    Real.exp (s.2 + (w.length : ℝ)) • EuclideanSpace.single 1 (1 : ℝ)

private def overlapAnalyticPatchTree : AnalyticPatchTree 2 2 2 where
  W := 1
  L := 1
  hW := zero_le_one
  hL := zero_le_one
  sys := fun _ ↦ exampleGeneratorSystem
  transport := fun _ _ ↦ transparentTransport 2
  proj := id
  state := overlapPatchState
  sol_state := fun w ↦ by
    rw [isPatchGeneratorSolOn_iff]
    intro s _
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    refine ⟨?_, ?_⟩
    · have h₁ : HasDerivAt (fun t : ℝ ↦ t • e₀) ((1 : ℝ) • e₀) s.1 :=
        (hasDerivAt_id s.1).smul_const e₀
      have h₂ : HasDerivAt (fun _ : ℝ ↦ Real.exp (s.2 + (w.length : ℝ)) • e₁) 0 s.1 :=
        hasDerivAt_const s.1 _
      have hsum := h₁.add h₂
      rw [one_smul, add_zero] at hsum
      have hv₁ : exampleGeneratorSystem.V₁ s (overlapPatchState w s) = e₀ := rfl
      rw [hv₁]
      exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    · have h₁ : HasDerivAt (fun _ : ℝ ↦ s.1 • e₀) 0 s.2 := hasDerivAt_const s.2 _
      have hexp0 : HasDerivAt (fun t : ℝ ↦ Real.exp (t + (w.length : ℝ)))
          (Real.exp (s.2 + (w.length : ℝ))) s.2 := by
        have hid : HasDerivAt (fun t : ℝ ↦ t + (w.length : ℝ)) 1 s.2 := by
          simpa using (hasDerivAt_id (𝕜 := ℝ) s.2).add_const (w.length : ℝ)
        have hcomp := (Real.hasDerivAt_exp (s.2 + (w.length : ℝ))).comp s.2 hid
        simpa [Function.comp_def] using hcomp
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (t + (w.length : ℝ)) • e₁)
          (Real.exp (s.2 + (w.length : ℝ)) • e₁) s.2 := hexp0.smul_const e₁
      have hsum := h₁.add hexp
      rw [zero_add] at hsum
      have hv₂ : exampleGeneratorSystem.V₂ s (overlapPatchState w s) =
          Real.exp (s.2 + (w.length : ℝ)) • e₁ := by
        change (overlapPatchState w s 1) • e₁ = _
        simp [overlapPatchState, e₁]
      rw [hv₂]
      exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  inherited_state := fun w k ↦ by
    rw [isInheritedBoundaryData_iff]
    intro s₁ _
    simp only [overlapPatchState, transparentTransport_apply, List.length_append,
      List.length_singleton, Nat.cast_add, Nat.cast_one, zero_add]
    rw [add_comm (1 : ℝ) (w.length : ℝ)]
  domNbhd := fun _ ↦ Set.univ
  stateNbhd := fun _ ↦ Set.univ
  isOpen_domNbhd := fun _ ↦ isOpen_univ
  patchDomain_subset := fun _ ↦ Set.subset_univ _
  isOpen_stateNbhd := fun _ ↦ isOpen_univ
  analytic_V₁ := fun _ ↦ analytic_exampleGeneratorSystem_V₁
  analytic_V₂ := fun _ ↦ analytic_exampleGeneratorSystem_V₂
  compatible := fun _ ↦ compatible_exampleGeneratorSystem
  analytic_transport := fun _ _ ↦ by
    rw [transparentTransport_def]; exact analyticOnNhd_id
  analytic_state := fun w s _ ↦ by
    have hfst : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ q.1) s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt s
    have hsnd : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ q.2 + (w.length : ℝ)) s :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt s).add analyticAt_const
    exact (hfst.smul analyticAt_const).add (hsnd.rexp'.smul analyticAt_const)
  sol_state_nbhd := fun w ↦ by
    rw [isPatchGeneratorSolOn_iff]
    intro s _
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    refine ⟨?_, ?_⟩
    · have h₁ : HasDerivAt (fun t : ℝ ↦ t • e₀) ((1 : ℝ) • e₀) s.1 :=
        (hasDerivAt_id s.1).smul_const e₀
      have h₂ : HasDerivAt (fun _ : ℝ ↦ Real.exp (s.2 + (w.length : ℝ)) • e₁) 0 s.1 :=
        hasDerivAt_const s.1 _
      have hsum := h₁.add h₂
      rw [one_smul, add_zero] at hsum
      have hv₁ : exampleGeneratorSystem.V₁ s (overlapPatchState w s) = e₀ := rfl
      rw [hv₁]
      exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    · have h₁ : HasDerivAt (fun _ : ℝ ↦ s.1 • e₀) 0 s.2 := hasDerivAt_const s.2 _
      have hexp0 : HasDerivAt (fun t : ℝ ↦ Real.exp (t + (w.length : ℝ)))
          (Real.exp (s.2 + (w.length : ℝ))) s.2 := by
        have hid : HasDerivAt (fun t : ℝ ↦ t + (w.length : ℝ)) 1 s.2 := by
          simpa using (hasDerivAt_id (𝕜 := ℝ) s.2).add_const (w.length : ℝ)
        have hcomp := (Real.hasDerivAt_exp (s.2 + (w.length : ℝ))).comp s.2 hid
        simpa [Function.comp_def] using hcomp
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (t + (w.length : ℝ)) • e₁)
          (Real.exp (s.2 + (w.length : ℝ)) • e₁) s.2 := hexp0.smul_const e₁
      have hsum := h₁.add hexp
      rw [zero_add] at hsum
      have hv₂ : exampleGeneratorSystem.V₂ s (overlapPatchState w s) =
          Real.exp (s.2 + (w.length : ℝ)) • e₁ := by
        change (overlapPatchState w s 1) • e₁ = _
        simp [overlapPatchState, e₁]
      rw [hv₂]
      exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  analytic_proj := analyticOnNhd_id

/-- **Remark 3.2 (Junction Geometry: Layered Disjointness vs. Planar Overlap).** There exists a
non-degenerate binary `AnalyticPatchTree 2 2 2` in $\mathbb{R}^2$ whose child branches `[0]` and
`[1]` share the parent branch interface and have identically overlapping nonempty planar
realisations, while occupying pairwise disjoint geometric layers whose ambient projection
`Prod.snd '' T.layeredPatchUnion` equals `T.patchUnion`. -/
theorem rem_junction_layered_vs_planar_overlap :
    ∃ T : AnalyticPatchTree 2 2 2,
      0 < T.W ∧ 0 < T.L ∧
      (T.realised [0] '' patchDomain T.W T.L).Nonempty ∧
      T.realised [0] '' patchDomain T.W T.L = T.realised [1] '' patchDomain T.W T.L ∧
      (∀ s₁ ∈ Set.Icc 0 T.W,
        baseInterface (T.realised [0]) s₁ = branchInterface (T.realised []) T.L s₁ ∧
        baseInterface (T.realised [1]) s₁ = branchInterface (T.realised []) T.L s₁) ∧
      Disjoint (T.layeredPatch [0]) (T.layeredPatch [1]) ∧
      (∀ ⦃w₁ w₂ : Dynamics.Word (Fin 2)⦄, w₁ ≠ w₂ →
        Disjoint (T.layeredPatch w₁) (T.layeredPatch w₂)) ∧
      Prod.snd '' T.layeredPatchUnion = T.patchUnion := by
  let T := overlapAnalyticPatchTree
  refine ⟨T, zero_lt_one, zero_lt_one, ?_, ?_, ?_,
    T.disjoint_layeredPatch_of_ne (by decide),
    fun _ _ hne ↦ T.disjoint_layeredPatch_of_ne hne,
    T.image_snd_layeredPatchUnion⟩
  · exact (nonempty_patchDomain T.hW T.hL).image _
  · refine Set.image_congr fun s _ ↦ ?_
    change overlapPatchState [0] s = overlapPatchState [1] s
    simp [overlapPatchState]
  · intro s₁ hs₁
    exact ⟨(T.transparent_inheritance (w := []) (k := 0) rfl hs₁).2,
      (T.transparent_inheritance (w := []) (k := 1) rfl hs₁).2⟩

end SliceFoliationAndJunctionGeometry

end

end

end Papers.arxiv_2606_06400
