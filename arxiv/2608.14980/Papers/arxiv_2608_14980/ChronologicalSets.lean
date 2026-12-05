module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lin Niu, Yi Wang, and Yufeng Zhang, "Birkhoff center and recurrent behavior of differentially
positive systems on a homogeneous space", arXiv:2608.14980 (v1), https://arxiv.org/abs/2608.14980.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Geometry.Manifold.ConalOrder.DifferentialPositivity
public import Papers.arxiv_2608_14980.HomogeneousConeField
public import Papers.arxiv_2608_14980.FlowRecurrence
public import Papers.arxiv_2608_14980.HomogeneousSpace

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.Compactness.LocallyCompact
import TauCeti.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Homogeneous Cone Fields, Chronological Sets, and Strongly Differentially Positive Flows

This module establishes the cone-field, chronological-set, and strongly differentially positive
flow foundations on homogeneous spaces inside `Papers.«arxiv-2608.14980»`:

1. **Homogeneous cone fields and order invariance**:
   continuity of every pointed solid (or fibrewise closed) homogeneous cone field on a
   homogeneous space via smooth local sections of the orbit map.
2. **Chronological and causal sets**:
   causal future/past $J^\pm(p)$, chronological future/past $I^\pm(p)$, chronological boundaries
   $\partial I^\pm(p)$, openness of $I^\pm(p)$ and closedness of $\partial I^\pm(p)$,
   $G$-equivariance of $J^\pm$, $I^\pm$, $\overline{I^\pm}$, $\partial I^\pm$, and metric balls
   $I^\pm(p) \cap B_r(p)$, inner and outer continuity (`IsInnerContinuousAt`,
   `IsOuterContinuousAt`, `HasContinuousChronologicalSets`), automatic inner continuity of
   $I^\pm$, causal-closure consequences of quasi-closedness, and self-boundary dichotomy at every
   point $p \in M$.
3. **Strongly differentially positive flows and standing assumptions**:
   nontrivial closed conal curves (`IsNontrivialClosedConalCurve`), strong monotonicity along
   strictly ordered pairs and nontrivial closed conal curves, flow-closure contrapositives,
   uniform openness of the strict flow relation, and the standing assumptions bundle
   `IsHomogeneousSDPSystem` for hypotheses **(H1)–(H4)**.

## Main declarations

* `IsHomogeneousConeField.isContinuous`, `IsHomogeneousConeField.isLowerSemicontinuous`,
  `IsHomogeneousConeField.isUpperSemicontinuous`.
* `causalFuture`, `causalPast`, `chronologicalFuture`, `chronologicalPast`,
  `chronologicalFutureBoundary`, `chronologicalPastBoundary`.
* `isOpen_chronologicalFuture`, `isOpen_chronologicalPast`, `causalFuture_smul`,
  `chronologicalFuture_smul`, `image_smul_chronologicalFuture_inter_ball`.
* `IsInnerContinuousAt`, `IsOuterContinuousAt`, `IsChronologicalContinuousAt`,
  `IsChronologicalContinuous`, `HasContinuousChronologicalSets`,
  `isInnerContinuousAt_chronologicalFuture`, `isInnerContinuousAt_chronologicalPast`,
  `chronologicalFutureBoundary_subset_causalFuture_sdiff`,
  `chronologicalPastBoundary_subset_causalPast_sdiff`,
  `mem_closure_chronologicalFuture_inter_past`,
  `mem_chronologicalFuture_inter_past_of_mem_union`,
  `mem_chronologicalFutureBoundary_inter_past_of_mem_union`.
* `IsNontrivialClosedConalCurve`, `conalSLe_self_of_isNontrivialClosedConalCurve`,
  `flow_neg_notMem_closure_chronologicalFuture`, `exists_nhds_forall_ge_conalSLe_flow`,
  `IsHomogeneousSDPSystem`.

## Source correspondence

* `arXiv:2608.14980v1` (`NWZ-SDP-Birk.tex`):
  * Subsection 2.1: homogeneous cone field definition, Proposition
    `\ref{homogeneousconecontinuous}`, Definition `\ref{conal-curve}`, Proposition
    `\ref{groupkeepsorder}`, Definition `\ref{def-order}`.
  * Subsection 2.2: chronological/causal sets, Proposition `\ref{openness}`, Proposition
    `\ref{homogeneous-prop}`, Definition `\ref{continuity-for-chronological sets}`, Proposition
    `\ref{innercontinuous}`, Definition `\ref{quasi-closed}`, Proposition `\ref{quasi-closed-prop}`,
    Proposition `\ref{chronological boundary}`.
  * Subsection 3.1–3.2: Definition `\ref{differential positive}`, Proposition
    `\ref{monotone property}`, Proposition `\ref{strong flow open relation}`, and standing
    hypotheses **(H1)–(H4)**.
-/

@[expose] public section

namespace Papers.arxiv_2608_14980

open Bundle Filter Function Manifold Metric Set Topology
open scoped ContDiff Manifold Topology

/-! ### 1. Continuity of homogeneous cone fields -/

section HomogeneousContinuity

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [FiniteDimensional ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] (I_G : ModelWithCorners ℝ E_G H_G) [I_G.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H_G G] [LieGroup I_G ∞ G]
  [ConnectedSpace G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MulAction G M] [ContMDiffSMul I_G I ∞ G M] [MulAction.IsPretransitive G M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private lemma symmL_continuousLinearMapAt_mem_iff {x₀ y₀ y : M}
    (S : ∀ z : M, Set (TangentSpace I z)) (hy₀ : y₀ = x₀) (hy : y = x₀)
    (w : TangentSpace I y) :
    (trivializationAt E (TangentSpace I) x₀).symmL ℝ x₀
      ((trivializationAt E (TangentSpace I) y₀).continuousLinearMapAt ℝ y w) ∈ S x₀ ↔
      w ∈ S y := by
  subst hy₀; subst hy
  rw [(trivializationAt E (TangentSpace I) y).symmL_continuousLinearMapAt
    (FiberBundle.mem_baseSet_trivializationAt' y)]

include I_G in
private lemma exists_continuousAt_pullback_cone_nhds {C : ConeField I M}
    (hC : IsHomogeneousConeField G C) (p₀ : TangentBundle I M) :
    ∃ (W : Set (TangentBundle I M)) (Φ : TangentBundle I M → E),
      IsOpen W ∧ p₀ ∈ W ∧ ContinuousAt Φ p₀ ∧
      let tr := trivializationAt E (TangentSpace I) p₀.1
      ∀ p ∈ W,
        (tr.symmL ℝ p₀.1 (Φ p) ∈ C.cone p₀.1 ↔ p.2 ∈ C.cone p.1) ∧
        (tr.symmL ℝ p₀.1 (Φ p) ∈ interior (C.cone p₀.1) ↔
          p.2 ∈ interior (C.cone p.1)) := by
  let x₀ : M := p₀.1
  let tr := trivializationAt E (TangentSpace I) x₀
  let _ : ContMDiffConstSMul I ∞ G M :=
    ⟨fun k ↦ ContMDiffSMul.contMDiff_const_smul (I := I_G) (I' := I) k⟩
  obtain ⟨U, s, hU, hx₀U, hs, hsx₀, hsec⟩ :=
    exists_contMDiffOn_localSection_smul_const (I_G := I_G) (I := I) (G := G) x₀
  let f : M → M → M := fun y z ↦ (s y)⁻¹ • z
  let L : M → E →L[ℝ] E :=
    inTangentCoordinates I I id (fun y ↦ f y y) (fun y ↦ mfderiv I I (f y) y) x₀
  let Φ : TangentBundle I M → E := fun p ↦ L p.1 (tr p).2
  let W : Set (TangentBundle I M) :=
    TotalSpace.proj ⁻¹' (U ∩ (chartAt H x₀).source)
  have hW_open : IsOpen W :=
    (hU.inter (chartAt H x₀).open_source).preimage (FiberBundle.continuous_proj E (TangentSpace I))
  have hp₀_W : p₀ ∈ W := ⟨hx₀U, mem_chart_source H x₀⟩
  have hs_at : ContMDiffAt I I_G ∞ s x₀ := hs.contMDiffAt (hU.mem_nhds hx₀U)
  have hf_at : ContMDiffAt (I.prod I) I ∞ (Function.uncurry f) (x₀, id x₀) :=
    (hs_at.comp (x₀, x₀) contMDiffAt_fst).inv.smul contMDiffAt_snd
  have hL_cmd : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) 0 L x₀ :=
    hf_at.mfderiv f id contMDiffAt_id (by simp)
  have hL_p0 : ContinuousAt (fun p : TangentBundle I M ↦ L p.1) p₀ :=
    hL_cmd.continuousAt.comp (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt
  have hp₀_src : p₀ ∈ tr.source := by
    rw [tr.source_eq, mem_preimage]
    exact FiberBundle.mem_baseSet_trivializationAt' x₀
  have htr_cont : ContinuousAt (fun p : TangentBundle I M ↦ (tr p).2) p₀ :=
    continuousAt_snd.comp (tr.continuousOn.continuousAt (tr.open_source.mem_nhds hp₀_src))
  refine ⟨W, Φ, hW_open, hp₀_W, hL_p0.clm_apply htr_cont, fun p ⟨hpU, hpchart⟩ ↦ ?_⟩
  have hfx : f p.1 p.1 = x₀ := by
    dsimp only [f]
    nth_rw 2 [← hsec p.1 hpU]
    exact inv_smul_smul (s p.1) x₀
  have hfx₀ : f x₀ x₀ = x₀ := by
    dsimp only [f]; rw [hsx₀, inv_one, one_smul]
  have hpbase : p.1 ∈ tr.baseSet := by
    simpa only [tr, TangentBundle.trivializationAt_baseSet] using hpchart
  have hinner : tr.symmL ℝ p.1 (tr p).2 = p.2 := by
    rw [tr.symmL_apply (R := ℝ) hpbase (tr p).2, tr.symm_proj_apply p hpbase]
  have hΦ_eq : Φ p =
      (trivializationAt E (TangentSpace I) (f x₀ x₀)).continuousLinearMapAt ℝ (f p.1 p.1)
        (mfderiv I I (f p.1) p.1 p.2) := by
    change (trivializationAt E (TangentSpace I) (f x₀ x₀)).continuousLinearMapAt ℝ (f p.1 p.1)
      (mfderiv I I (f p.1) p.1 (tr.symmL ℝ p.1 (tr p).2)) = _
    rw [hinner]
  refine ⟨?_, ?_⟩
  · rw [hΦ_eq, symmL_continuousLinearMapAt_mem_iff C.cone hfx₀ hfx
      (mfderiv I I (f p.1) p.1 p.2)]
    exact hC.mfderiv_mem_iff (s p.1)⁻¹ p.2
  · rw [hΦ_eq, symmL_continuousLinearMapAt_mem_iff (fun z ↦ interior (C.cone z)) hfx₀ hfx
      (mfderiv I I (f p.1) p.1 p.2)]
    exact hC.mfderiv_mem_interior_iff (s p.1)⁻¹ p.2

include I_G in
/-- Any homogeneous cone field on a homogeneous space of a connected finite-dimensional Lie group
is lower semicontinuous. -/
theorem IsHomogeneousConeField.isLowerSemicontinuous {C : ConeField I M}
    (hC : IsHomogeneousConeField G C) : C.IsLowerSemicontinuous := by
  rw [ConeField.isLowerSemicontinuous_iff, isOpen_iff_mem_nhds]
  intro p₀ hp₀
  obtain ⟨W, Φ, hW_open, hp₀_W, hΦ_cont, hmem⟩ :=
    exists_continuousAt_pullback_cone_nhds I_G hC p₀
  let tr := trivializationAt E (TangentSpace I) p₀.1
  let U_E : Set E := tr.symmL ℝ p₀.1 ⁻¹' interior (C.cone p₀.1)
  have hU_open : IsOpen U_E := isOpen_interior.preimage (tr.symmL ℝ p₀.1).continuous
  have hΦ₀ : Φ p₀ ∈ U_E := (hmem p₀ hp₀_W).2.mpr (C.mem_interiorTotalSet_iff p₀ |>.mp hp₀)
  refine mem_of_superset (Filter.inter_mem (hW_open.mem_nhds hp₀_W)
    (hΦ_cont.preimage_mem_nhds (hU_open.mem_nhds hΦ₀))) fun p ⟨hpW, hpU⟩ ↦ ?_
  rw [C.mem_interiorTotalSet_iff]
  exact (hmem p hpW).2.mp hpU

include I_G in
/-- Any fibrewise closed homogeneous cone field on a homogeneous space of a connected
finite-dimensional Lie group is upper semicontinuous. -/
theorem IsHomogeneousConeField.isUpperSemicontinuous {C : ConeField I M}
    (hC : IsHomogeneousConeField G C) (hclosed : ∀ x : M, IsClosed (C.cone x)) :
    C.IsUpperSemicontinuous := by
  rw [ConeField.isUpperSemicontinuous_iff, ← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p₀ hp₀
  obtain ⟨W, Φ, hW_open, hp₀_W, hΦ_cont, hmem⟩ :=
    exists_continuousAt_pullback_cone_nhds I_G hC p₀
  let tr := trivializationAt E (TangentSpace I) p₀.1
  let V_E : Set E := (tr.symmL ℝ p₀.1 ⁻¹' C.cone p₀.1)ᶜ
  have hV_open : IsOpen V_E := ((hclosed p₀.1).preimage (tr.symmL ℝ p₀.1).continuous).isOpen_compl
  have hΦ₀ : Φ p₀ ∈ V_E := fun h ↦ hp₀ ((hmem p₀ hp₀_W).1.mp h)
  refine mem_of_superset (Filter.inter_mem (hW_open.mem_nhds hp₀_W)
    (hΦ_cont.preimage_mem_nhds (hV_open.mem_nhds hΦ₀))) fun p ⟨hpW, hpV⟩ ↦ ?_
  rw [mem_compl_iff, C.mem_totalSet_iff]
  exact fun h ↦ hpV ((hmem p hpW).1.mpr h)

include I_G in
/-- Any fibrewise closed homogeneous cone field on a homogeneous space of a connected
finite-dimensional Lie group is continuous. -/
theorem IsHomogeneousConeField.isContinuous_of_isClosed {C : ConeField I M}
    (hC : IsHomogeneousConeField G C) (hclosed : ∀ x : M, IsClosed (C.cone x)) :
    C.IsContinuous :=
  ⟨hC.isUpperSemicontinuous I_G hclosed, hC.isLowerSemicontinuous I_G⟩

include I_G in
/-- **Continuity of homogeneous cone fields**: every pointed solid homogeneous cone field on a
homogeneous space of a connected finite-dimensional Lie group is continuous. -/
theorem IsHomogeneousConeField.isContinuous {C : ConeField I M} (hC : IsHomogeneousConeField G C)
    (hsolid : C.IsPointedSolid) : C.IsContinuous :=
  hC.isContinuous_of_isClosed I_G fun x ↦ (hsolid x).1.isClosed

end HomogeneousContinuity

/-! ### 2. Chronological and causal sets -/

section ChronologicalSets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The *causal future* $J^+(p) = \{q \in M \mid p \le_M q\}$ of a point `p : M`. -/
def causalFuture (C : ConeField I M) (p : M) : Set M := {q : M | ConalLe C p q}
theorem causalFuture_def (C : ConeField I M) (p : M) :
    causalFuture C p = {q : M | ConalLe C p q} := rfl
@[simp, grind =] theorem mem_causalFuture_iff {C : ConeField I M} {p q : M} :
    q ∈ causalFuture C p ↔ ConalLe C p q := Iff.rfl

/-- The *causal past* $J^-(p) = \{q \in M \mid q \le_M p\}$ of a point `p : M`. -/
def causalPast (C : ConeField I M) (p : M) : Set M := {q : M | ConalLe C q p}
theorem causalPast_def (C : ConeField I M) (p : M) :
    causalPast C p = {q : M | ConalLe C q p} := rfl
@[simp, grind =] theorem mem_causalPast_iff {C : ConeField I M} {p q : M} :
    q ∈ causalPast C p ↔ ConalLe C q p := Iff.rfl

/-- The *chronological future* $I^+(p) = \{q \in M \mid p \ll_M q\}$ of a point `p : M`. -/
def chronologicalFuture (C : ConeField I M) (p : M) : Set M := {q : M | ConalSLe C p q}
theorem chronologicalFuture_def (C : ConeField I M) (p : M) :
    chronologicalFuture C p = {q : M | ConalSLe C p q} := rfl
@[simp, grind =] theorem mem_chronologicalFuture_iff {C : ConeField I M} {p q : M} :
    q ∈ chronologicalFuture C p ↔ ConalSLe C p q := Iff.rfl

/-- The *chronological past* $I^-(p) = \{q \in M \mid q \ll_M p\}$ of a point `p : M`. -/
def chronologicalPast (C : ConeField I M) (p : M) : Set M := {q : M | ConalSLe C q p}
theorem chronologicalPast_def (C : ConeField I M) (p : M) :
    chronologicalPast C p = {q : M | ConalSLe C q p} := rfl
@[simp, grind =] theorem mem_chronologicalPast_iff {C : ConeField I M} {p q : M} :
    q ∈ chronologicalPast C p ↔ ConalSLe C q p := Iff.rfl

/-- The *future chronological boundary* $\partial I^+(p) = \overline{I^+(p)} \setminus I^+(p)$
of a point `p : M`. -/
def chronologicalFutureBoundary (C : ConeField I M) (p : M) : Set M :=
  closure (chronologicalFuture C p) \ chronologicalFuture C p
theorem chronologicalFutureBoundary_def (C : ConeField I M) (p : M) :
    chronologicalFutureBoundary C p =
      closure (chronologicalFuture C p) \ chronologicalFuture C p := rfl
@[simp, grind =] theorem mem_chronologicalFutureBoundary_iff {C : ConeField I M} {p q : M} :
    q ∈ chronologicalFutureBoundary C p ↔
      q ∈ closure (chronologicalFuture C p) ∧ q ∉ chronologicalFuture C p := Iff.rfl

/-- The *past chronological boundary* $\partial I^-(p) = \overline{I^-(p)} \setminus I^-(p)$
of a point `p : M`. -/
def chronologicalPastBoundary (C : ConeField I M) (p : M) : Set M :=
  closure (chronologicalPast C p) \ chronologicalPast C p
theorem chronologicalPastBoundary_def (C : ConeField I M) (p : M) :
    chronologicalPastBoundary C p =
      closure (chronologicalPast C p) \ chronologicalPast C p := rfl
@[simp, grind =] theorem mem_chronologicalPastBoundary_iff {C : ConeField I M} {p q : M} :
    q ∈ chronologicalPastBoundary C p ↔
      q ∈ closure (chronologicalPast C p) ∧ q ∉ chronologicalPast C p := Iff.rfl

theorem mem_causalFuture_self {C : ConeField I M} (hC : C.IsPointedSolid) (p : M) :
    p ∈ causalFuture C p := conalLe_refl hC p
theorem mem_causalPast_self {C : ConeField I M} (hC : C.IsPointedSolid) (p : M) :
    p ∈ causalPast C p := conalLe_refl hC p
theorem mem_causalPast_iff_mem_causalFuture {C : ConeField I M} {p q : M} :
    q ∈ causalPast C p ↔ p ∈ causalFuture C q := Iff.rfl
theorem mem_chronologicalPast_iff_mem_chronologicalFuture {C : ConeField I M} {p q : M} :
    q ∈ chronologicalPast C p ↔ p ∈ chronologicalFuture C q := Iff.rfl
theorem chronologicalFuture_subset_causalFuture (C : ConeField I M) (p : M) :
    chronologicalFuture C p ⊆ causalFuture C p := fun _ h ↦ h.conalLe
theorem chronologicalPast_subset_causalPast (C : ConeField I M) (p : M) :
    chronologicalPast C p ⊆ causalPast C p := fun _ h ↦ h.conalLe
theorem closure_chronologicalFuture_eq_union_boundary (C : ConeField I M) (p : M) :
    closure (chronologicalFuture C p) =
      chronologicalFuture C p ∪ chronologicalFutureBoundary C p :=
  (Set.union_sdiff_cancel subset_closure).symm
theorem closure_chronologicalPast_eq_union_boundary (C : ConeField I M) (p : M) :
    closure (chronologicalPast C p) =
      chronologicalPast C p ∪ chronologicalPastBoundary C p :=
  (Set.union_sdiff_cancel subset_closure).symm
theorem disjoint_chronologicalFuture_boundary (C : ConeField I M) (p : M) :
    Disjoint (chronologicalFuture C p) (chronologicalFutureBoundary C p) :=
  disjoint_sdiff_self_right
theorem disjoint_chronologicalPast_boundary (C : ConeField I M) (p : M) :
    Disjoint (chronologicalPast C p) (chronologicalPastBoundary C p) :=
  disjoint_sdiff_self_right
theorem chronologicalFutureBoundary_subset_closure (C : ConeField I M) (p : M) :
    chronologicalFutureBoundary C p ⊆ closure (chronologicalFuture C p) := Set.sdiff_subset
theorem chronologicalPastBoundary_subset_closure (C : ConeField I M) (p : M) :
    chronologicalPastBoundary C p ⊆ closure (chronologicalPast C p) := Set.sdiff_subset

theorem areStronglyConalOrdered_iff_mem_chronologicalFuture_union_past {C : ConeField I M}
    {x y : M} :
    AreStronglyConalOrdered C x y ↔
      y ∈ chronologicalFuture C x ∪ chronologicalPast C x := Iff.rfl

theorem areConalOrdered_iff_mem_causalFuture_union_past {C : ConeField I M} {x y : M} :
    AreConalOrdered C x y ↔ y ∈ causalFuture C x ∪ causalPast C x := Iff.rfl

theorem areConalUnordered_iff_notMem_causalFuture_union_past {C : ConeField I M} {x y : M} :
    AreConalUnordered C x y ↔ y ∉ causalFuture C x ∪ causalPast C x := by simp [not_or]

section Openness

variable [IsManifold I 1 M] [I.Boundaryless]

/-- For a pointed solid lower semicontinuous cone field `C`, the chronological future
`chronologicalFuture C p` is open for every `p : M`. -/
theorem isOpen_chronologicalFuture {C : ConeField I M} (hsolid : C.IsPointedSolid)
    (hLSC : C.IsLowerSemicontinuous) (p : M) : IsOpen (chronologicalFuture C p) :=
  (isOpen_conalSLe_of_isLowerSemicontinuous hsolid hLSC).preimage
    (continuous_const.prodMk continuous_id)

/-- For a pointed solid lower semicontinuous cone field `C`, the chronological past
`chronologicalPast C p` is open for every `p : M`. -/
theorem isOpen_chronologicalPast {C : ConeField I M} (hsolid : C.IsPointedSolid)
    (hLSC : C.IsLowerSemicontinuous) (p : M) : IsOpen (chronologicalPast C p) :=
  (isOpen_conalSLe_of_isLowerSemicontinuous hsolid hLSC).preimage
    (continuous_id.prodMk continuous_const)

/-- The topological frontier of `chronologicalFuture C p` equals `chronologicalFutureBoundary C p`.
-/
theorem frontier_chronologicalFuture_eq {C : ConeField I M} (hsolid : C.IsPointedSolid)
    (hLSC : C.IsLowerSemicontinuous) (p : M) :
    frontier (chronologicalFuture C p) = chronologicalFutureBoundary C p :=
  (isOpen_chronologicalFuture hsolid hLSC p).frontier_eq

/-- The topological frontier of `chronologicalPast C p` equals `chronologicalPastBoundary C p`. -/
theorem frontier_chronologicalPast_eq {C : ConeField I M} (hsolid : C.IsPointedSolid)
    (hLSC : C.IsLowerSemicontinuous) (p : M) :
    frontier (chronologicalPast C p) = chronologicalPastBoundary C p :=
  (isOpen_chronologicalPast hsolid hLSC p).frontier_eq

/-- The future chronological boundary `chronologicalFutureBoundary C p` is closed. -/
theorem isClosed_chronologicalFutureBoundary {C : ConeField I M} (hsolid : C.IsPointedSolid)
    (hLSC : C.IsLowerSemicontinuous) (p : M) : IsClosed (chronologicalFutureBoundary C p) :=
  isClosed_closure.sdiff (isOpen_chronologicalFuture hsolid hLSC p)

/-- The past chronological boundary `chronologicalPastBoundary C p` is closed. -/
theorem isClosed_chronologicalPastBoundary {C : ConeField I M} (hsolid : C.IsPointedSolid)
    (hLSC : C.IsLowerSemicontinuous) (p : M) : IsClosed (chronologicalPastBoundary C p) :=
  isClosed_closure.sdiff (isOpen_chronologicalPast hsolid hLSC p)

/-- Joint openness of chronological future membership: if `q ∈ chronologicalFuture C p`, there
exist neighborhoods `U` of `p` and `V` of `q` with `∀ p' ∈ U, ∀ q' ∈ V, q' ∈ I^+(p')`. -/
theorem exists_nhds_mem_chronologicalFuture {C : ConeField I M} (hsolid : C.IsPointedSolid)
    (hLSC : C.IsLowerSemicontinuous) {p q : M} (hq : q ∈ chronologicalFuture C p) :
    ∃ U ∈ 𝓝 p, ∃ V ∈ 𝓝 q, ∀ p' ∈ U, ∀ q' ∈ V, q' ∈ chronologicalFuture C p' := by
  have hopen := isOpen_conalSLe_of_isLowerSemicontinuous hsolid hLSC
  rw [isOpen_prod_iff] at hopen
  obtain ⟨U, V, hUo, hVo, hpU, hqV, hsub⟩ := hopen p q hq
  exact ⟨U, hUo.mem_nhds hpU, V, hVo.mem_nhds hqV,
    fun p' hp' q' hq' ↦ hsub (mk_mem_prod hp' hq')⟩

/-- Joint openness of chronological past membership: if `q ∈ chronologicalPast C p`, there exist
neighborhoods `U` of `p` and `V` of `q` with `∀ p' ∈ U, ∀ q' ∈ V, q' ∈ I^-(p')`. -/
theorem exists_nhds_mem_chronologicalPast {C : ConeField I M} (hsolid : C.IsPointedSolid)
    (hLSC : C.IsLowerSemicontinuous) {p q : M} (hq : q ∈ chronologicalPast C p) :
    ∃ U ∈ 𝓝 p, ∃ V ∈ 𝓝 q, ∀ p' ∈ U, ∀ q' ∈ V, q' ∈ chronologicalPast C p' := by
  obtain ⟨V, hV, U, hU, hsub⟩ := exists_nhds_mem_chronologicalFuture hsolid hLSC hq
  exact ⟨U, hU, V, hV, fun p' hp' q' hq' ↦ hsub q' hq' p' hp'⟩

/-- Filter limit preservation of `chronologicalFuture`: if `u → p` and `v → q` with
`q ∈ chronologicalFuture C p`, then eventually `v i ∈ chronologicalFuture C (u i)`. -/
theorem tendsto_mem_chronologicalFuture {C : ConeField I M} (hsolid : C.IsPointedSolid)
    (hLSC : C.IsLowerSemicontinuous) {ι : Type*} {l : Filter ι} {u v : ι → M} {p q : M}
    (hu : Tendsto u l (𝓝 p)) (hv : Tendsto v l (𝓝 q)) (hq : q ∈ chronologicalFuture C p) :
    ∀ᶠ i in l, v i ∈ chronologicalFuture C (u i) := by
  obtain ⟨U, hU, V, hV, hsub⟩ := exists_nhds_mem_chronologicalFuture hsolid hLSC hq
  filter_upwards [hu hU, hv hV] with i hiU hiV
  exact hsub (u i) hiU (v i) hiV

/-- Filter limit preservation of `chronologicalPast`: if `u → p` and `v → q` with
`q ∈ chronologicalPast C p`, then eventually `v i ∈ chronologicalPast C (u i)`. -/
theorem tendsto_mem_chronologicalPast {C : ConeField I M} (hsolid : C.IsPointedSolid)
    (hLSC : C.IsLowerSemicontinuous) {ι : Type*} {l : Filter ι} {u v : ι → M} {p q : M}
    (hu : Tendsto u l (𝓝 p)) (hv : Tendsto v l (𝓝 q)) (hq : q ∈ chronologicalPast C p) :
    ∀ᶠ i in l, v i ∈ chronologicalPast C (u i) :=
  tendsto_mem_chronologicalFuture hsolid hLSC hv hu hq

end Openness

section HomogeneousAction

variable {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul I 1 G M]

omit [TopologicalSpace M] in
private lemma image_smul_of_iff_aux (g : G) {S₀ S₁ : Set M}
    (hiff : ∀ y : M, g • y ∈ S₁ ↔ y ∈ S₀) : S₁ = (g • ·) '' S₀ := by
  ext z
  refine ⟨fun hz ↦ ⟨g⁻¹ • z, (hiff (g⁻¹ • z)).mp (by simpa [smul_inv_smul] using hz),
    smul_inv_smul g z⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  exact (hiff y).mpr hy

/-- Group translation transports `causalFuture`:
`causalFuture C (g • x) = (g • ·) '' causalFuture C x`. -/
theorem causalFuture_smul {C : ConeField I M} (hC : IsHomogeneousConeField G C) (g : G) (x : M) :
    causalFuture C (g • x) = (g • ·) '' causalFuture C x :=
  image_smul_of_iff_aux g fun y ↦ conalLe_smul_iff hC g x y
/-- Group translation transports `causalPast`:
`causalPast C (g • x) = (g • ·) '' causalPast C x`. -/
theorem causalPast_smul {C : ConeField I M} (hC : IsHomogeneousConeField G C) (g : G) (x : M) :
    causalPast C (g • x) = (g • ·) '' causalPast C x :=
  image_smul_of_iff_aux g fun y ↦ conalLe_smul_iff hC g y x
/-- Group translation transports `chronologicalFuture`. -/
theorem chronologicalFuture_smul {C : ConeField I M} (hC : IsHomogeneousConeField G C) (g : G)
    (x : M) :
    chronologicalFuture C (g • x) = (g • ·) '' chronologicalFuture C x :=
  image_smul_of_iff_aux g fun y ↦ conalSLe_smul_iff hC g x y
/-- Group translation transports `chronologicalPast`. -/
theorem chronologicalPast_smul {C : ConeField I M} (hC : IsHomogeneousConeField G C) (g : G)
    (x : M) :
    chronologicalPast C (g • x) = (g • ·) '' chronologicalPast C x :=
  image_smul_of_iff_aux g fun y ↦ conalSLe_smul_iff hC g y x
/-- Group translation commutes with taking the closure of `chronologicalFuture C x`. -/
theorem closure_chronologicalFuture_smul {C : ConeField I M} (hC : IsHomogeneousConeField G C)
    (g : G) (x : M) :
    closure (chronologicalFuture C (g • x)) = (g • ·) '' closure (chronologicalFuture C x) := by
  have _ : ContinuousConstSMul G M := ContMDiffConstSMul.continuousConstSMul (I := I) 1
  rw [chronologicalFuture_smul hC g x]
  exact ((Homeomorph.smul g : M ≃ₜ M).image_closure (chronologicalFuture C x)).symm
/-- Group translation commutes with taking the closure of `chronologicalPast C x`. -/
theorem closure_chronologicalPast_smul {C : ConeField I M} (hC : IsHomogeneousConeField G C)
    (g : G) (x : M) :
    closure (chronologicalPast C (g • x)) = (g • ·) '' closure (chronologicalPast C x) := by
  have _ : ContinuousConstSMul G M := ContMDiffConstSMul.continuousConstSMul (I := I) 1
  rw [chronologicalPast_smul hC g x]
  exact ((Homeomorph.smul g : M ≃ₜ M).image_closure (chronologicalPast C x)).symm
/-- Group translation commutes with `chronologicalFutureBoundary`. -/
theorem chronologicalFutureBoundary_smul {C : ConeField I M} (hC : IsHomogeneousConeField G C)
    (g : G) (x : M) :
    chronologicalFutureBoundary C (g • x) = (g • ·) '' chronologicalFutureBoundary C x := by
  rw [chronologicalFutureBoundary_def, closure_chronologicalFuture_smul hC g x,
    chronologicalFuture_smul hC g x, ← Set.image_sdiff (MulAction.injective g)]
  rfl
/-- Group translation commutes with `chronologicalPastBoundary`. -/
theorem chronologicalPastBoundary_smul {C : ConeField I M} (hC : IsHomogeneousConeField G C)
    (g : G) (x : M) :
    chronologicalPastBoundary C (g • x) = (g • ·) '' chronologicalPastBoundary C x := by
  rw [chronologicalPastBoundary_def, closure_chronologicalPast_smul hC g x,
    chronologicalPast_smul hC g x, ← Set.image_sdiff (MulAction.injective g)]
  rfl

end HomogeneousAction

end ChronologicalSets

section HomogeneousMetricBalls

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul I 1 G M]

private lemma image_smul_inter_ball_of_eq {S : M → Set M} {g : G}
    (hg : Isometry (g • · : M → M)) (x : M) (r : ℝ) (hS : S (g • x) = (g • ·) '' S x) :
    (g • ·) '' (S x ∩ Metric.ball x r) = S (g • x) ∩ Metric.ball (g • x) r := by
  have hball : (g • ·) '' Metric.ball x r = Metric.ball (g • x) r := by
    ext z
    simp only [mem_image, Metric.mem_ball]
    exact ⟨fun ⟨y, hy, hyz⟩ ↦ hyz ▸ (by rwa [hg.dist_eq]), fun hz ↦
      ⟨g⁻¹ • z, by simpa only [← hg.dist_eq (g⁻¹ • z) x, smul_inv_smul] using hz,
        smul_inv_smul g z⟩⟩
  rw [Set.image_inter (MulAction.injective g), hS, hball]

/-- An isometric group translation preserving a homogeneous cone field `C` maps
`chronologicalFuture C x ∩ Metric.ball x r` onto
`chronologicalFuture C (g • x) ∩ Metric.ball (g • x) r`. -/
theorem image_smul_chronologicalFuture_inter_ball {C : ConeField I M}
    (hC : IsHomogeneousConeField G C) {g : G} (hg : Isometry (g • · : M → M)) (x : M) (r : ℝ) :
    (g • ·) '' (chronologicalFuture C x ∩ Metric.ball x r) =
      chronologicalFuture C (g • x) ∩ Metric.ball (g • x) r :=
  image_smul_inter_ball_of_eq hg x r (chronologicalFuture_smul hC g x)

/-- An isometric group translation preserving a homogeneous cone field `C` maps
`chronologicalPast C x ∩ Metric.ball x r` onto
`chronologicalPast C (g • x) ∩ Metric.ball (g • x) r`. -/
theorem image_smul_chronologicalPast_inter_ball {C : ConeField I M}
    (hC : IsHomogeneousConeField G C) {g : G} (hg : Isometry (g • · : M → M)) (x : M) (r : ℝ) :
    (g • ·) '' (chronologicalPast C x ∩ Metric.ball x r) =
      chronologicalPast C (g • x) ∩ Metric.ball (g • x) r :=
  image_smul_inter_ball_of_eq hg x r (chronologicalPast_smul hC g x)

end HomogeneousMetricBalls

section ChronologicalContinuity

variable {M : Type*} [TopologicalSpace M]

/-- A set-valued map `F : M → Set M` is *inner continuous* at `p : M` if every compact subset
`K ⊆ F p` remains contained in `F q` for all `q` in a neighborhood of `p`. -/
def IsInnerContinuousAt (F : M → Set M) (p : M) : Prop :=
  ∀ K : Set M, IsCompact K → K ⊆ F p → ∀ᶠ q in 𝓝 p, K ⊆ F q
theorem isInnerContinuousAt_def (F : M → Set M) (p : M) :
    IsInnerContinuousAt F p =
      (∀ K : Set M, IsCompact K → K ⊆ F p → ∀ᶠ q in 𝓝 p, K ⊆ F q) := rfl
@[simp, grind =] theorem isInnerContinuousAt_iff {F : M → Set M} {p : M} :
    IsInnerContinuousAt F p ↔
      ∀ K : Set M, IsCompact K → K ⊆ F p → ∀ᶠ q in 𝓝 p, K ⊆ F q := Iff.rfl

/-- A set-valued map `F : M → Set M` is *outer continuous* at `p : M` if every compact subset
`K ⊆ (closure (F p))ᶜ` remains disjoint from `closure (F q)` for all `q` in a neighborhood of
`p`. -/
def IsOuterContinuousAt (F : M → Set M) (p : M) : Prop :=
  ∀ K : Set M, IsCompact K → K ⊆ (closure (F p))ᶜ → ∀ᶠ q in 𝓝 p, K ⊆ (closure (F q))ᶜ
theorem isOuterContinuousAt_def (F : M → Set M) (p : M) :
    IsOuterContinuousAt F p =
      (∀ K : Set M, IsCompact K → K ⊆ (closure (F p))ᶜ → ∀ᶠ q in 𝓝 p, K ⊆ (closure (F q))ᶜ) :=
  rfl
@[simp, grind =] theorem isOuterContinuousAt_iff {F : M → Set M} {p : M} :
    IsOuterContinuousAt F p ↔
      ∀ K : Set M, IsCompact K → K ⊆ (closure (F p))ᶜ → ∀ᶠ q in 𝓝 p, K ⊆ (closure (F q))ᶜ :=
  Iff.rfl

/-- A set-valued map `F : M → Set M` is *chronologically continuous at `p`* if it is both inner
and outer continuous at `p`. -/
def IsChronologicalContinuousAt (F : M → Set M) (p : M) : Prop :=
  IsInnerContinuousAt F p ∧ IsOuterContinuousAt F p
theorem isChronologicalContinuousAt_def (F : M → Set M) (p : M) :
    IsChronologicalContinuousAt F p =
      (IsInnerContinuousAt F p ∧ IsOuterContinuousAt F p) := rfl
@[simp, grind =] theorem isChronologicalContinuousAt_iff {F : M → Set M} {p : M} :
    IsChronologicalContinuousAt F p ↔
      IsInnerContinuousAt F p ∧ IsOuterContinuousAt F p := Iff.rfl

/-- A set-valued map `F : M → Set M` is *chronologically continuous* if it is both inner and outer
continuous at every `p : M`. -/
def IsChronologicalContinuous (F : M → Set M) : Prop := ∀ p : M, IsChronologicalContinuousAt F p
theorem isChronologicalContinuous_def (F : M → Set M) :
    IsChronologicalContinuous F = ∀ p : M, IsChronologicalContinuousAt F p := rfl
@[simp, grind =] theorem isChronologicalContinuous_iff {F : M → Set M} :
    IsChronologicalContinuous F ↔ ∀ p : M, IsChronologicalContinuousAt F p := Iff.rfl

/-- Inner continuity at `p` preserves membership of a fixed point `y ∈ F p` near `p`. -/
theorem IsInnerContinuousAt.eventually_mem_singleton {F : M → Set M} {p y : M}
    (hF : IsInnerContinuousAt F p) (hy : y ∈ F p) :
    ∀ᶠ q in 𝓝 p, y ∈ F q := by
  filter_upwards [hF {y} isCompact_singleton (singleton_subset_iff.mpr hy)] with q hq
  exact hq (mem_singleton y)

/-- On a locally compact space, outer continuity at `p` yields open neighborhoods separating
`p` and any `y ∉ closure (F p)` so that `y' ∉ closure (F p')` jointly. -/
theorem IsOuterContinuousAt.eventually_notMem_closure [LocallyCompactSpace M] {F : M → Set M}
    {p y : M} (hF : IsOuterContinuousAt F p) (hy : y ∉ closure (F p)) :
    ∃ U ∈ 𝓝 p, ∃ V ∈ 𝓝 y, ∀ p' ∈ U, ∀ y' ∈ V, y' ∉ closure (F p') := by
  obtain ⟨K, hKc, hy_int, hK_sub⟩ := exists_compact_subset isClosed_closure.isOpen_compl hy
  exact ⟨{q | K ⊆ (closure (F q))ᶜ}, hF K hKc hK_sub, interior K,
    isOpen_interior.mem_nhds hy_int, fun _ hp' _ hy' ↦ hp' (interior_subset hy')⟩

/-- Filter limit preservation of non-membership in `closure (F p)` under outer continuity. -/
theorem IsOuterContinuousAt.tendsto_notMem_closure [LocallyCompactSpace M] {F : M → Set M}
    {p y : M} (hF : IsOuterContinuousAt F p) {ι : Type*} {l : Filter ι} {u v : ι → M}
    (hu : Tendsto u l (𝓝 p)) (hv : Tendsto v l (𝓝 y)) (hy : y ∉ closure (F p)) :
    ∀ᶠ i in l, v i ∉ closure (F (u i)) := by
  obtain ⟨U, hU, V, hV, hsub⟩ := hF.eventually_notMem_closure hy
  filter_upwards [hu hU, hv hV] with i hiU hiV
  exact hsub (u i) hiU (v i) hiV

end ChronologicalContinuity

section ConeFieldChronologicalContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Hypothesis **(H3)**: both chronological future `chronologicalFuture C` and chronological past
`chronologicalPast C` are chronologically continuous (inner and outer continuous everywhere). -/
def HasContinuousChronologicalSets (C : ConeField I M) : Prop :=
  IsChronologicalContinuous (chronologicalFuture C) ∧
    IsChronologicalContinuous (chronologicalPast C)
theorem hasContinuousChronologicalSets_def (C : ConeField I M) :
    HasContinuousChronologicalSets C =
      (IsChronologicalContinuous (chronologicalFuture C) ∧
        IsChronologicalContinuous (chronologicalPast C)) := rfl
@[simp, grind =] theorem hasContinuousChronologicalSets_iff {C : ConeField I M} :
    HasContinuousChronologicalSets C ↔
      IsChronologicalContinuous (chronologicalFuture C) ∧
        IsChronologicalContinuous (chronologicalPast C) := Iff.rfl

/-- Joint neighborhood separation outside `closure (chronologicalFuture C p)` under **(H3)**. -/
theorem HasContinuousChronologicalSets.eventually_notMem_closure_chronologicalFuture
    [LocallyCompactSpace M] {C : ConeField I M} (hC : HasContinuousChronologicalSets C)
    {p y : M} (hy : y ∉ closure (chronologicalFuture C p)) :
    ∃ U ∈ 𝓝 p, ∃ V ∈ 𝓝 y, ∀ p' ∈ U, ∀ y' ∈ V, y' ∉ closure (chronologicalFuture C p') :=
  (hC.1 p).2.eventually_notMem_closure hy
/-- Joint neighborhood separation outside `closure (chronologicalPast C p)` under **(H3)**. -/
theorem HasContinuousChronologicalSets.eventually_notMem_closure_chronologicalPast
    [LocallyCompactSpace M] {C : ConeField I M} (hC : HasContinuousChronologicalSets C)
    {p y : M} (hy : y ∉ closure (chronologicalPast C p)) :
    ∃ U ∈ 𝓝 p, ∃ V ∈ 𝓝 y, ∀ p' ∈ U, ∀ y' ∈ V, y' ∉ closure (chronologicalPast C p') :=
  (hC.2 p).2.eventually_notMem_closure hy
/-- Filter limit separation outside `closure (chronologicalFuture C p)` under **(H3)**. -/
theorem HasContinuousChronologicalSets.tendsto_notMem_closure_chronologicalFuture
    [LocallyCompactSpace M] {C : ConeField I M} (hC : HasContinuousChronologicalSets C)
    {ι : Type*} {l : Filter ι} {u v : ι → M} {p y : M}
    (hu : Tendsto u l (𝓝 p)) (hv : Tendsto v l (𝓝 y))
    (hy : y ∉ closure (chronologicalFuture C p)) :
    ∀ᶠ i in l, v i ∉ closure (chronologicalFuture C (u i)) :=
  (hC.1 p).2.tendsto_notMem_closure hu hv hy
/-- Filter limit separation outside `closure (chronologicalPast C p)` under **(H3)**. -/
theorem HasContinuousChronologicalSets.tendsto_notMem_closure_chronologicalPast
    [LocallyCompactSpace M] {C : ConeField I M} (hC : HasContinuousChronologicalSets C)
    {ι : Type*} {l : Filter ι} {u v : ι → M} {p y : M}
    (hu : Tendsto u l (𝓝 p)) (hv : Tendsto v l (𝓝 y))
    (hy : y ∉ closure (chronologicalPast C p)) :
    ∀ᶠ i in l, v i ∉ closure (chronologicalPast C (u i)) :=
  (hC.2 p).2.tendsto_notMem_closure hu hv hy

private lemma isInnerContinuousAt_of_jointNhds {F : M → Set M}
    (hopen : ∀ {p q : M}, q ∈ F p →
      ∃ U ∈ 𝓝 p, ∃ V ∈ 𝓝 q, ∀ p' ∈ U, ∀ q' ∈ V, q' ∈ F p') (p : M) :
    IsInnerContinuousAt F p := by
  classical
  intro K hK hKp
  have hcover : ∀ x : M, ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧
      (x ∈ K → p ∈ U ∧ x ∈ V ∧ ∀ p' ∈ U, ∀ x' ∈ V, x' ∈ F p') := fun x ↦ by
    by_cases hx : x ∈ K
    · obtain ⟨U, hU, V, hV, hsub⟩ := hopen (hKp hx)
      obtain ⟨U', hU'sub, hU'open, hpU'⟩ := mem_nhds_iff.mp hU
      obtain ⟨V', hV'sub, hV'open, hxV'⟩ := mem_nhds_iff.mp hV
      exact ⟨U', V', hU'open, hV'open, fun _ ↦ ⟨hpU', hxV',
        fun p' hp' x' hx' ↦ hsub p' (hU'sub hp') x' (hV'sub hx')⟩⟩
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, fun h ↦ absurd h hx⟩
  choose U V hUopen hVopen hUV using hcover
  obtain ⟨t, ht_mem, ht_cover⟩ := hK.elim_nhds_subcover V
    fun x hx ↦ (hVopen x).mem_nhds (hUV x hx).2.1
  have hU_nhds : (⋂ x ∈ t, U x) ∈ 𝓝 p :=
    (Filter.biInter_finset_mem t).mpr fun x hx ↦
      (hUopen x).mem_nhds (hUV x (ht_mem x hx)).1
  filter_upwards [hU_nhds] with q hq y hy
  obtain ⟨x, hxt, hyV⟩ := mem_iUnion₂.mp (ht_cover hy)
  exact (hUV x (ht_mem x hxt)).2.2 q (mem_iInter₂.mp hq x hxt) y hyV

/-- **Automatic inner continuity of chronological futures**: for any pointed solid lower
semicontinuous cone field `C` on a boundaryless `C^1` manifold, `chronologicalFuture C` is inner
continuous at every point `p : M`. -/
theorem isInnerContinuousAt_chronologicalFuture [IsManifold I 1 M] [I.Boundaryless]
    {C : ConeField I M} (hsolid : C.IsPointedSolid) (hLSC : C.IsLowerSemicontinuous) (p : M) :
    IsInnerContinuousAt (chronologicalFuture C) p :=
  isInnerContinuousAt_of_jointNhds (exists_nhds_mem_chronologicalFuture hsolid hLSC) p

/-- **Automatic inner continuity of chronological pasts**: for any pointed solid lower
semicontinuous cone field `C` on a boundaryless `C^1` manifold, `chronologicalPast C` is inner
continuous at every point `p : M`. -/
theorem isInnerContinuousAt_chronologicalPast [IsManifold I 1 M] [I.Boundaryless]
    {C : ConeField I M} (hsolid : C.IsPointedSolid) (hLSC : C.IsLowerSemicontinuous) (p : M) :
    IsInnerContinuousAt (chronologicalPast C) p :=
  isInnerContinuousAt_of_jointNhds (exists_nhds_mem_chronologicalPast hsolid hLSC) p

end ConeFieldChronologicalContinuity

section QuasiClosedAndBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- If `C` has a quasi-closed conal order on a first-countable space `M`, then
`closure (chronologicalFuture C p) ⊆ causalFuture C p`. -/
theorem closure_chronologicalFuture_subset_causalFuture [FirstCountableTopology M]
    {C : ConeField I M} (hqc : C.IsQuasiClosedConalOrder) (p : M) :
    closure (chronologicalFuture C p) ⊆ causalFuture C p := by
  intro q hq
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hq
  exact hqc.conalLe_of_tendsto_right hu_tend hu_mem

/-- If `C` has a quasi-closed conal order on a first-countable space `M`, then
`closure (chronologicalPast C p) ⊆ causalPast C p`. -/
theorem closure_chronologicalPast_subset_causalPast [FirstCountableTopology M]
    {C : ConeField I M} (hqc : C.IsQuasiClosedConalOrder) (p : M) :
    closure (chronologicalPast C p) ⊆ causalPast C p := by
  intro q hq
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hq
  exact hqc.conalLe_of_tendsto_left hu_tend hu_mem

/-- **Quasi-closed future boundary inclusion**: under quasi-closedness of the conal order,
`chronologicalFutureBoundary C p ⊆ causalFuture C p \ chronologicalFuture C p`. -/
theorem chronologicalFutureBoundary_subset_causalFuture_sdiff [FirstCountableTopology M]
    {C : ConeField I M} (hqc : C.IsQuasiClosedConalOrder) (p : M) :
    chronologicalFutureBoundary C p ⊆ causalFuture C p \ chronologicalFuture C p :=
  Set.sdiff_subset_sdiff_left (closure_chronologicalFuture_subset_causalFuture hqc p)

/-- **Quasi-closed past boundary inclusion**: under quasi-closedness of the conal order,
`chronologicalPastBoundary C p ⊆ causalPast C p \ chronologicalPast C p`. -/
theorem chronologicalPastBoundary_subset_causalPast_sdiff [FirstCountableTopology M]
    {C : ConeField I M} (hqc : C.IsQuasiClosedConalOrder) (p : M) :
    chronologicalPastBoundary C p ⊆ causalPast C p \ chronologicalPast C p :=
  Set.sdiff_subset_sdiff_left (closure_chronologicalPast_subset_causalPast hqc p)

/-- Every point `q ≠ p` in `chronologicalFutureBoundary C p` satisfies `ConalLt C p q`. -/
theorem conalLt_of_mem_chronologicalFutureBoundary [FirstCountableTopology M]
    {C : ConeField I M} (hqc : C.IsQuasiClosedConalOrder) {p q : M}
    (hq : q ∈ chronologicalFutureBoundary C p) (hne : q ≠ p) : ConalLt C p q :=
  ⟨closure_chronologicalFuture_subset_causalFuture hqc p hq.1, hne.symm⟩

/-- Every point `q ≠ p` in `chronologicalPastBoundary C p` satisfies `ConalLt C q p`. -/
theorem conalLt_of_mem_chronologicalPastBoundary [FirstCountableTopology M]
    {C : ConeField I M} (hqc : C.IsQuasiClosedConalOrder) {p q : M}
    (hq : q ∈ chronologicalPastBoundary C p) (hne : q ≠ p) : ConalLt C q p :=
  ⟨closure_chronologicalPast_subset_causalPast hqc p hq.1, hne⟩

/-- For any pointed solid lower semicontinuous cone field `C` on a boundaryless `C^1` manifold,
every `p : M` lies in `closure (chronologicalFuture C p) ∩ closure (chronologicalPast C p)`. -/
theorem mem_closure_chronologicalFuture_inter_past [IsManifold I 1 M] [I.Boundaryless]
    {C : ConeField I M} (hsolid : C.IsPointedSolid) (hLSC : C.IsLowerSemicontinuous) (p : M) :
    p ∈ closure (chronologicalFuture C p) ∩ closure (chronologicalPast C p) := by
  obtain ⟨xs, ys, hxs, hys, _, hx0, hy0, _⟩ :=
    exists_conalSLe_seq_tendsto_of_isLowerSemicontinuous hsolid hLSC p
  exact ⟨mem_closure_of_tendsto hys (Eventually.of_forall hy0),
    mem_closure_of_tendsto hxs (Eventually.of_forall hx0)⟩

/-- If `p ∈ chronologicalFuture C p ∪ chronologicalPast C p`, then
`p ∈ chronologicalFuture C p ∩ chronologicalPast C p`. -/
theorem mem_chronologicalFuture_inter_past_of_mem_union {C : ConeField I M} {p : M}
    (hp : p ∈ chronologicalFuture C p ∪ chronologicalPast C p) :
    p ∈ chronologicalFuture C p ∩ chronologicalPast C p := by
  rcases hp with hp | hp <;> exact ⟨hp, hp⟩

/-- If `p ∈ chronologicalFutureBoundary C p ∪ chronologicalPastBoundary C p`, then
`p ∈ chronologicalFutureBoundary C p ∩ chronologicalPastBoundary C p`. -/
theorem mem_chronologicalFutureBoundary_inter_past_of_mem_union [IsManifold I 1 M]
    [I.Boundaryless] {C : ConeField I M} (hsolid : C.IsPointedSolid)
    (hLSC : C.IsLowerSemicontinuous) {p : M}
    (hp : p ∈ chronologicalFutureBoundary C p ∪ chronologicalPastBoundary C p) :
    p ∈ chronologicalFutureBoundary C p ∩ chronologicalPastBoundary C p := by
  obtain ⟨hp_cl_f, hp_cl_p⟩ := mem_closure_chronologicalFuture_inter_past hsolid hLSC p
  rcases hp with ⟨_, hp_not⟩ | ⟨_, hp_not⟩ <;> exact ⟨⟨hp_cl_f, hp_not⟩, ⟨hp_cl_p, hp_not⟩⟩

/-- Every point `p : M` satisfies either `p ∈ chronologicalFuture C p ∩ chronologicalPast C p` or
`p ∈ chronologicalFutureBoundary C p ∩ chronologicalPastBoundary C p`. -/
theorem mem_chronological_self_dichotomy [IsManifold I 1 M] [I.Boundaryless]
    {C : ConeField I M} (hsolid : C.IsPointedSolid) (hLSC : C.IsLowerSemicontinuous) (p : M) :
    p ∈ chronologicalFuture C p ∩ chronologicalPast C p ∨
      p ∈ chronologicalFutureBoundary C p ∩ chronologicalPastBoundary C p := by
  by_cases hp : ConalSLe C p p
  · exact Or.inl ⟨hp, hp⟩
  · obtain ⟨hp_cl_f, hp_cl_p⟩ := mem_closure_chronologicalFuture_inter_past hsolid hLSC p
    exact Or.inr ⟨⟨hp_cl_f, hp⟩, ⟨hp_cl_p, hp⟩⟩

end QuasiClosedAndBoundary

/-! ### 3. Strongly differentially positive flows and standing assumptions (H1)–(H4) -/

section StronglyDiffPositiveFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A curve `γ : ℝ → M` is a *nontrivial closed conal curve* based at `x : M` if `γ` is a conal
curve on `[0, 1]` with `γ 0 = x`, `γ 1 = x`, and `γ s ≠ x` for some `s ∈ [0, 1]`. -/
def IsNontrivialClosedConalCurve (C : ConeField I M) (γ : ℝ → M) (x : M) : Prop :=
  IsConalCurveOn C γ 0 1 ∧ γ 0 = x ∧ γ 1 = x ∧ ∃ s ∈ Icc (0 : ℝ) 1, γ s ≠ x
theorem isNontrivialClosedConalCurve_def (C : ConeField I M) (γ : ℝ → M) (x : M) :
    IsNontrivialClosedConalCurve C γ x =
      (IsConalCurveOn C γ 0 1 ∧ γ 0 = x ∧ γ 1 = x ∧ ∃ s ∈ Icc (0 : ℝ) 1, γ s ≠ x) := rfl
@[simp, grind =] theorem isNontrivialClosedConalCurve_iff {C : ConeField I M} {γ : ℝ → M}
    {x : M} :
    IsNontrivialClosedConalCurve C γ x ↔
      IsConalCurveOn C γ 0 1 ∧ γ 0 = x ∧ γ 1 = x ∧ ∃ s ∈ Icc (0 : ℝ) 1, γ s ≠ x := Iff.rfl

private lemma conalLe_closed_curve_pair {C : ConeField I M} (hsolid : C.IsPointedSolid)
    {γ : ℝ → M} {a b r u : ℝ} (hγ : IsConalCurveOn C γ a b) (hclosed : γ a = γ b)
    (hr : r ∈ Icc a b) (hu : u ∈ Icc a b) (hne : γ u ≠ γ r) : ConalLe C (γ r) (γ u) := by
  rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg γ h.symm)) with hlt | hlt
  · exact (conalLe_iff_exists_isConalCurveOn hsolid).mpr
      ⟨r, u, γ, hlt, hγ.mono hr.1 hlt hu.2, rfl, rfl⟩
  · have hrb : ConalLe C (γ r) (γ b) := by
      rcases eq_or_lt_of_le hr.2 with heq | hlt_rb
      · rw [heq]; exact conalLe_refl hsolid (γ b)
      · exact (conalLe_iff_exists_isConalCurveOn hsolid).mpr
          ⟨r, b, γ, hlt_rb, hγ.mono hr.1 hlt_rb le_rfl, rfl, rfl⟩
    have hau : ConalLe C (γ a) (γ u) := by
      rcases eq_or_lt_of_le hu.1 with heq | hlt_au
      · rw [← heq]; exact conalLe_refl hsolid (γ a)
      · exact (conalLe_iff_exists_isConalCurveOn hsolid).mpr
          ⟨a, u, γ, hlt_au, hγ.mono le_rfl hlt_au hu.2, rfl, rfl⟩
    exact hrb.trans hsolid (hclosed ▸ hau)

section FlowInvariance

/-- Forward-time invariance of chronological futures under a strongly differentially positive `C^1`
flow for `t ≥ 0`. -/
theorem mem_chronologicalFuture_flow_of_mem
    {C : ConeField I M} (hsolid : C.IsPointedSolid)
    {φ : Flow ℝ M} (hφ : IsStronglyDiffPositive C φ)
    (hcont : ∀ t : ℝ, 0 < t → ContMDiff I I 1 (φ t))
    {p q : M} (hq : q ∈ chronologicalFuture C p) {t : ℝ} (ht : 0 ≤ t) :
    φ t q ∈ chronologicalFuture C (φ t p) := by
  rcases eq_or_lt_of_le ht with rfl | ht'
  · simpa [φ.map_zero_apply] using hq
  · rcases subsingleton_or_nontrivial E with _ | _
    · refine hq.map (hcont t ht') fun z _ _ ↦ ?_
      have : Subsingleton (TangentSpace I (φ t z)) :=
        (tangentSpaceCastModel I (φ t z)).injective.subsingleton
      obtain ⟨u, hu⟩ := (hsolid (φ t z)).nonempty_interior
      rwa [Subsingleton.elim (mfderiv I I (φ t) z _) u]
    · exact (hφ.isStrictlyConePreservingMap ht').conalSLe_of_conalSLe hsolid (hcont t ht') hq

/-- Forward-time invariance of chronological pasts under a strongly differentially positive `C^1`
flow for `t ≥ 0`. -/
theorem mem_chronologicalPast_flow_of_mem
    {C : ConeField I M} (hsolid : C.IsPointedSolid)
    {φ : Flow ℝ M} (hφ : IsStronglyDiffPositive C φ)
    (hcont : ∀ t : ℝ, 0 < t → ContMDiff I I 1 (φ t))
    {p q : M} (hq : q ∈ chronologicalPast C p) {t : ℝ} (ht : 0 ≤ t) :
    φ t q ∈ chronologicalPast C (φ t p) :=
  mem_chronologicalFuture_flow_of_mem hsolid hφ hcont hq ht

end FlowInvariance

section FlowMonotonicity

variable [FiniteDimensional ℝ E] [IsManifold I 1 M] [I.Boundaryless]

/-- **Strong monotonicity along nontrivial closed conal curves**: if `x` lies on a nontrivial
closed conal curve `γ` and `φ` is a strongly differentially positive `C^1` flow, then
`ConalSLe C (φ t x) (φ t x)` holds for all `t > 0`. -/
theorem conalSLe_self_of_isNontrivialClosedConalCurve
    {C : ConeField I M} (hsolid : C.IsPointedSolid) (hC : C.IsContinuous)
    {φ : Flow ℝ M} (hφ : IsStronglyDiffPositive C φ)
    (hcont : ∀ t : ℝ, 0 < t → ContMDiff I I 1 (φ t))
    {γ : ℝ → M} {x : M} (hγ : IsNontrivialClosedConalCurve C γ x) {t : ℝ} (ht : 0 < t) :
    ConalSLe C (φ t x) (φ t x) := by
  obtain ⟨hcurve, hγ0, hγ1, s, hsIcc, hne⟩ := hγ
  have hs0 : 0 < s := lt_of_le_of_ne hsIcc.1 fun h ↦ hne (h ▸ hγ0)
  have hs1 : s < 1 := lt_of_le_of_ne hsIcc.2 fun h ↦ hne (h.symm ▸ hγ1)
  have hxγ : ConalLt C x (γ s) :=
    ⟨(conalLe_iff_exists_isConalCurveOn hsolid).mpr
      ⟨0, s, γ, hs0, hcurve.mono le_rfl hs0 hs1.le, hγ0, rfl⟩, hne.symm⟩
  have hγx : ConalLt C (γ s) x :=
    ⟨(conalLe_iff_exists_isConalCurveOn hsolid).mpr
      ⟨s, 1, γ, hs1, hcurve.mono hs0.le hs1 le_rfl, rfl, hγ1⟩, hne⟩
  exact (hφ.conalSLe_flow hsolid hC hcont hxγ ht).trans hsolid
    (hφ.conalSLe_flow hsolid hC hcont hγx ht)

/-- General-interval version of strong monotonicity along nontrivial closed conal curves: if `γ` is
a conal curve on `[a, b]` with `γ a = γ b`, `x = γ r` for `r ∈ [a, b]`, and `γ u ≠ x` for some
`u ∈ [a, b]`, then `ConalSLe C (φ t x) (φ t x)` for all `t > 0`. -/
theorem conalSLe_self_of_closed_conalCurve
    {C : ConeField I M} (hsolid : C.IsPointedSolid) (hC : C.IsContinuous)
    {φ : Flow ℝ M} (hφ : IsStronglyDiffPositive C φ)
    (hcont : ∀ t : ℝ, 0 < t → ContMDiff I I 1 (φ t))
    {γ : ℝ → M} {a b r u : ℝ} (hγ : IsConalCurveOn C γ a b) (hclosed : γ a = γ b)
    (hr : r ∈ Icc a b) (hu : u ∈ Icc a b) (hne : γ u ≠ γ r) {t : ℝ} (ht : 0 < t) :
    ConalSLe C (φ t (γ r)) (φ t (γ r)) :=
  (hφ.conalSLe_flow hsolid hC hcont
    ⟨conalLe_closed_curve_pair hsolid hγ hclosed hr hu hne, hne.symm⟩ ht).trans hsolid
    (hφ.conalSLe_flow hsolid hC hcont
      ⟨conalLe_closed_curve_pair hsolid hγ hclosed hu hr hne.symm, hne⟩ ht)

/-- Under quasi-closedness and strong differential positivity, any point `q ≠ p` in
`closure (chronologicalFuture C p)` is strictly ordered after `p` under `φ t` for all `t > 0`. -/
theorem conalSLe_apply_of_mem_closure_chronologicalFuture
    [FirstCountableTopology M] {C : ConeField I M} (hsolid : C.IsPointedSolid)
    (hC : C.IsContinuous) (hqc : C.IsQuasiClosedConalOrder) {φ : Flow ℝ M}
    (hφ : IsStronglyDiffPositive C φ) (hcont : ∀ t : ℝ, 0 < t → ContMDiff I I 1 (φ t))
    {p q : M} (hq : q ∈ closure (chronologicalFuture C p)) (hne : q ≠ p) {t : ℝ} (ht : 0 < t) :
    φ t q ∈ chronologicalFuture C (φ t p) :=
  hφ.conalSLe_flow hsolid hC hcont
    ⟨closure_chronologicalFuture_subset_causalFuture hqc p hq, hne.symm⟩ ht

/-- Under quasi-closedness and strong differential positivity, any point `q ≠ p` in
`closure (chronologicalPast C p)` is strictly ordered before `p` under `φ t` for all `t > 0`. -/
theorem conalSLe_apply_of_mem_closure_chronologicalPast
    [FirstCountableTopology M] {C : ConeField I M} (hsolid : C.IsPointedSolid)
    (hC : C.IsContinuous) (hqc : C.IsQuasiClosedConalOrder) {φ : Flow ℝ M}
    (hφ : IsStronglyDiffPositive C φ) (hcont : ∀ t : ℝ, 0 < t → ContMDiff I I 1 (φ t))
    {p q : M} (hq : q ∈ closure (chronologicalPast C p)) (hne : q ≠ p) {t : ℝ} (ht : 0 < t) :
    φ t q ∈ chronologicalPast C (φ t p) :=
  hφ.conalSLe_flow hsolid hC hcont
    ⟨closure_chronologicalPast_subset_causalPast hqc p hq, hne⟩ ht

/-- Backward-time separation of chronological futures: if `q ≠ p` and
`q ∉ chronologicalFuture C p`, then `φ (-t) q ∉ closure (chronologicalFuture C (φ (-t) p))` for
every `t > 0`. -/
theorem sdp_flow_neg_notMem_closure_chronologicalFuture
    [FirstCountableTopology M] {C : ConeField I M} (hsolid : C.IsPointedSolid)
    (hC : C.IsContinuous) (hqc : C.IsQuasiClosedConalOrder) {φ : Flow ℝ M}
    (hφ : IsStronglyDiffPositive C φ) (hcont : ∀ t : ℝ, 0 < t → ContMDiff I I 1 (φ t))
    {p q : M} (hq : q ∉ chronologicalFuture C p) (hne : q ≠ p) {t : ℝ} (ht : 0 < t) :
    φ (-t) q ∉ closure (chronologicalFuture C (φ (-t) p)) := by
  intro hmem
  have hne' : φ (-t) q ≠ φ (-t) p := (φ.toHomeomorph (-t)).injective.ne hne
  have hfwd := conalSLe_apply_of_mem_closure_chronologicalFuture
    hsolid hC hqc hφ hcont hmem hne' ht
  change φ t (φ (-t) q) ∈ chronologicalFuture C (φ t (φ (-t) p)) at hfwd
  simp only [← φ.map_add, add_neg_cancel, φ.map_zero_apply] at hfwd
  exact hq hfwd

/-- Backward-time separation of chronological pasts: if `q ≠ p` and `q ∉ chronologicalPast C p`,
then `φ (-t) q ∉ closure (chronologicalPast C (φ (-t) p))` for every `t > 0`. -/
theorem sdp_flow_neg_notMem_closure_chronologicalPast
    [FirstCountableTopology M] {C : ConeField I M} (hsolid : C.IsPointedSolid)
    (hC : C.IsContinuous) (hqc : C.IsQuasiClosedConalOrder) {φ : Flow ℝ M}
    (hφ : IsStronglyDiffPositive C φ) (hcont : ∀ t : ℝ, 0 < t → ContMDiff I I 1 (φ t))
    {p q : M} (hq : q ∉ chronologicalPast C p) (hne : q ≠ p) {t : ℝ} (ht : 0 < t) :
    φ (-t) q ∉ closure (chronologicalPast C (φ (-t) p)) := by
  intro hmem
  have hne' : φ (-t) q ≠ φ (-t) p := (φ.toHomeomorph (-t)).injective.ne hne
  have hfwd := conalSLe_apply_of_mem_closure_chronologicalPast
    hsolid hC hqc hφ hcont hmem hne' ht
  change φ t (φ (-t) q) ∈ chronologicalPast C (φ t (φ (-t) p)) at hfwd
  simp only [← φ.map_add, add_neg_cancel, φ.map_zero_apply] at hfwd
  exact hq hfwd

/-- Backward-time separation of the combined chronological future/past: if `q ≠ p` and
`q ∉ chronologicalFuture C p ∪ chronologicalPast C p`, then for all `t > 0`,
`φ (-t) q ∉ closure (chronologicalFuture C (φ (-t) p) ∪ chronologicalPast C (φ (-t) p))`. -/
theorem sdp_flow_neg_notMem_closure_union
    [FirstCountableTopology M] {C : ConeField I M} (hsolid : C.IsPointedSolid)
    (hC : C.IsContinuous) (hqc : C.IsQuasiClosedConalOrder) {φ : Flow ℝ M}
    (hφ : IsStronglyDiffPositive C φ) (hcont : ∀ t : ℝ, 0 < t → ContMDiff I I 1 (φ t))
    {p q : M} (hq : q ∉ chronologicalFuture C p ∪ chronologicalPast C p) (hne : q ≠ p)
    {t : ℝ} (ht : 0 < t) :
    φ (-t) q ∉
      closure (chronologicalFuture C (φ (-t) p) ∪ chronologicalPast C (φ (-t) p)) := by
  rw [closure_union, mem_union, not_or]
  rw [mem_union, not_or] at hq
  exact ⟨sdp_flow_neg_notMem_closure_chronologicalFuture hsolid hC hqc hφ hcont hq.1 hne ht,
    sdp_flow_neg_notMem_closure_chronologicalPast hsolid hC hqc hφ hcont hq.2 hne ht⟩

/-- **Uniform openness of the strict flow relation** (`Flow ℝ M` wrapper): if `ConalLt C x y` and
`t₀ > 0`, there exist open neighborhoods `U` of `x` and `V` of `y` such that
`ConalSLe C (φ t x') (φ t y')` for all `t ≥ t₀`, `x' ∈ U`, and `y' ∈ V`. -/
theorem exists_nhds_forall_ge_conalSLe_flow
    {C : ConeField I M} (hsolid : C.IsPointedSolid) (hC : C.IsContinuous)
    {φ : Flow ℝ M} (hφ : IsStronglyDiffPositive C φ)
    (hcont : ∀ s : ℝ, 0 < s → ContMDiff I I 1 (φ s))
    {x y : M} (hxy : ConalLt C x y) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
      ∀ t : ℝ, t₀ ≤ t → ∀ x' ∈ U, ∀ y' ∈ V, ConalSLe C (φ t x') (φ t y') :=
  hφ.exists_nhds_forall_ge_conalSLe hsolid hC hcont
    (fun s z ↦ by rw [← φ.map_add, neg_add_cancel, φ.map_zero_apply])
    (fun s t _ _ z ↦ φ.map_add s t z) hxy ht₀

end FlowMonotonicity

end StronglyDiffPositiveFlows

/-! ### 4. Standing hypotheses bundle (H1)–(H4) -/

/-- Standing hypotheses **(H1)–(H4)** for a strongly differentially positive `C^1` flow `φ` on a
homogeneous Riemannian `G`-manifold `(M, C)` with left-invariant Riemannian metric on `G` and
`G`-invariant Riemannian metric on `M`. -/
class IsHomogeneousSDPSystem
    {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [FiniteDimensional ℝ E_G]
    {H_G : Type*} [TopologicalSpace H_G] (I_G : ModelWithCorners ℝ E_G H_G) [I_G.Boundaryless]
    (G : Type*) [Group G] [PseudoMetricSpace G] [ChartedSpace H_G G] [LieGroup I_G ∞ G]
    [ConnectedSpace G]
    [RiemannianBundle (fun g : G ↦ TangentSpace I_G g)] [IsRiemannianManifold I_G G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MulAction G M] [ContMDiffSMul I_G I ∞ G M] [MulAction.IsPretransitive G M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    (C : ConeField I M) (φ : Flow ℝ M) : Prop where
  /-- The Riemannian metric on `G` is left-invariant. -/
  hMetricG : IsLeftInvariantRiemannianMetric I_G G
  /-- The Riemannian metric on `M` is `G`-invariant. -/
  hMetricM : IsInvariantRiemannianMetric I G M
  /-- Hypothesis **(H1a)**: `C` is a pointed solid cone field. -/
  hSolid : C.IsPointedSolid
  /-- Hypothesis **(H1b)**: `C` is homogeneous under the action of `G`. -/
  hHomog : IsHomogeneousConeField G C
  /-- Hypothesis **(H2)**: the conal order induced by `C` is quasi-closed. -/
  hQuasiClosed : C.IsQuasiClosedConalOrder
  /-- Hypothesis **(H3)**: the chronological future and past sets of `C` are continuous. -/
  hChronoCont : HasContinuousChronologicalSets C
  /-- Every time-`t` map of the flow `φ` is `C^1`. -/
  hFlowC1 : ∀ t : ℝ, ContMDiff I I 1 (φ t)
  /-- Hypothesis **(H4a)**: the flow `φ` is strongly differentially positive with respect to `C`.
  -/
  hSDP : IsStronglyDiffPositive C φ
  /-- Hypothesis **(H4b)**: every positive semiorbit under `φ` has compact closure. -/
  hCompactOrbit : ∀ x : M, IsCompact (closure (posSemiorbit φ x))

namespace IsHomogeneousSDPSystem

private lemma contMDiffConstSMul
    {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
    {H_G : Type*} [TopologicalSpace H_G] (I_G : ModelWithCorners ℝ E_G H_G)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H_G G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [SMul G M] [ContMDiffSMul I_G I ∞ G M] :
    ContMDiffConstSMul I ∞ G M :=
  ⟨fun k ↦ ContMDiffSMul.contMDiff_const_smul (I := I_G) (I' := I) k⟩

section Accessors

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [FiniteDimensional ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G} [I_G.Boundaryless]
  {G : Type*} [Group G] [PseudoMetricSpace G] [ChartedSpace H_G G] [LieGroup I_G ∞ G]
  [ConnectedSpace G]
  [RiemannianBundle (fun g : G ↦ TangentSpace I_G g)] [IsRiemannianManifold I_G G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MulAction G M] [ContMDiffSMul I_G I ∞ G M] [MulAction.IsPretransitive G M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {C : ConeField I M} {φ : Flow ℝ M}

/-- Continuity of the cone field `C` under `IsHomogeneousSDPSystem`. -/
theorem isContinuous (hs : IsHomogeneousSDPSystem I_G G I M C φ) : C.IsContinuous :=
  hs.hHomog.isContinuous I_G hs.hSolid
/-- Openness of `chronologicalFuture C p` under `IsHomogeneousSDPSystem`. -/
theorem isOpen_chronologicalFuture (hs : IsHomogeneousSDPSystem I_G G I M C φ) (p : M) :
    IsOpen (chronologicalFuture C p) :=
  Papers.arxiv_2608_14980.isOpen_chronologicalFuture
    hs.hSolid hs.isContinuous.isLowerSemicontinuous p
/-- Openness of `chronologicalPast C p` under `IsHomogeneousSDPSystem`. -/
theorem isOpen_chronologicalPast (hs : IsHomogeneousSDPSystem I_G G I M C φ) (p : M) :
    IsOpen (chronologicalPast C p) :=
  Papers.arxiv_2608_14980.isOpen_chronologicalPast
    hs.hSolid hs.isContinuous.isLowerSemicontinuous p
/-- Closedness of `chronologicalFutureBoundary C p` under `IsHomogeneousSDPSystem`. -/
theorem isClosed_chronologicalFutureBoundary (hs : IsHomogeneousSDPSystem I_G G I M C φ) (p : M) :
    IsClosed (chronologicalFutureBoundary C p) :=
  Papers.arxiv_2608_14980.isClosed_chronologicalFutureBoundary
    hs.hSolid hs.isContinuous.isLowerSemicontinuous p
/-- Closedness of `chronologicalPastBoundary C p` under `IsHomogeneousSDPSystem`. -/
theorem isClosed_chronologicalPastBoundary (hs : IsHomogeneousSDPSystem I_G G I M C φ) (p : M) :
    IsClosed (chronologicalPastBoundary C p) :=
  Papers.arxiv_2608_14980.isClosed_chronologicalPastBoundary
    hs.hSolid hs.isContinuous.isLowerSemicontinuous p
/-- Equivalence of `ConalSLe` under `G`-translation for `IsHomogeneousSDPSystem`. -/
theorem conalSLe_smul_iff (hs : IsHomogeneousSDPSystem I_G G I M C φ) (g : G) (x y : M) :
    ConalSLe C (g • x) (g • y) ↔ ConalSLe C x y := by
  let _ := contMDiffConstSMul (I := I) (G := G) (M := M) I_G
  exact Papers.arxiv_2608_14980.conalSLe_smul_iff hs.hHomog g x y
/-- Equivariance of `chronologicalFuture` under `G`-translation for `IsHomogeneousSDPSystem`. -/
theorem chronologicalFuture_smul (hs : IsHomogeneousSDPSystem I_G G I M C φ) (g : G) (x : M) :
    chronologicalFuture C (g • x) = (g • ·) '' chronologicalFuture C x := by
  let _ := contMDiffConstSMul (I := I) (G := G) (M := M) I_G
  exact Papers.arxiv_2608_14980.chronologicalFuture_smul hs.hHomog g x
/-- Equivariance of `chronologicalPast` under `G`-translation for `IsHomogeneousSDPSystem`. -/
theorem chronologicalPast_smul (hs : IsHomogeneousSDPSystem I_G G I M C φ) (g : G) (x : M) :
    chronologicalPast C (g • x) = (g • ·) '' chronologicalPast C x := by
  let _ := contMDiffConstSMul (I := I) (G := G) (M := M) I_G
  exact Papers.arxiv_2608_14980.chronologicalPast_smul hs.hHomog g x
/-- Equivariance of `closure (chronologicalFuture C x)` under `IsHomogeneousSDPSystem`. -/
theorem closure_chronologicalFuture_smul (hs : IsHomogeneousSDPSystem I_G G I M C φ)
    (g : G) (x : M) :
    closure (chronologicalFuture C (g • x)) = (g • ·) '' closure (chronologicalFuture C x) := by
  let _ := contMDiffConstSMul (I := I) (G := G) (M := M) I_G
  exact Papers.arxiv_2608_14980.closure_chronologicalFuture_smul hs.hHomog g x
/-- Equivariance of `closure (chronologicalPast C x)` under `IsHomogeneousSDPSystem`. -/
theorem closure_chronologicalPast_smul (hs : IsHomogeneousSDPSystem I_G G I M C φ)
    (g : G) (x : M) :
    closure (chronologicalPast C (g • x)) = (g • ·) '' closure (chronologicalPast C x) := by
  let _ := contMDiffConstSMul (I := I) (G := G) (M := M) I_G
  exact Papers.arxiv_2608_14980.closure_chronologicalPast_smul hs.hHomog g x
/-- Equivariance of `chronologicalFutureBoundary` under `IsHomogeneousSDPSystem`. -/
theorem chronologicalFutureBoundary_smul (hs : IsHomogeneousSDPSystem I_G G I M C φ)
    (g : G) (x : M) :
    chronologicalFutureBoundary C (g • x) = (g • ·) '' chronologicalFutureBoundary C x := by
  let _ := contMDiffConstSMul (I := I) (G := G) (M := M) I_G
  exact Papers.arxiv_2608_14980.chronologicalFutureBoundary_smul hs.hHomog g x
/-- Equivariance of `chronologicalPastBoundary` under `IsHomogeneousSDPSystem`. -/
theorem chronologicalPastBoundary_smul (hs : IsHomogeneousSDPSystem I_G G I M C φ)
    (g : G) (x : M) :
    chronologicalPastBoundary C (g • x) = (g • ·) '' chronologicalPastBoundary C x := by
  let _ := contMDiffConstSMul (I := I) (G := G) (M := M) I_G
  exact Papers.arxiv_2608_14980.chronologicalPastBoundary_smul hs.hHomog g x
/-- Equivariance of `chronologicalFuture C x ∩ Metric.ball x r` under `IsHomogeneousSDPSystem`. -/
theorem image_smul_chronologicalFuture_inter_ball
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) (g : G) (x : M) (r : ℝ) :
    (g • ·) '' (chronologicalFuture C x ∩ Metric.ball x r) =
      chronologicalFuture C (g • x) ∩ Metric.ball (g • x) r := by
  let _ := contMDiffConstSMul (I := I) (G := G) (M := M) I_G
  exact Papers.arxiv_2608_14980.image_smul_chronologicalFuture_inter_ball hs.hHomog
    (hs.hMetricM.isometry_smul I_G g) x r
/-- Equivariance of `chronologicalPast C x ∩ Metric.ball x r` under `IsHomogeneousSDPSystem`. -/
theorem image_smul_chronologicalPast_inter_ball
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) (g : G) (x : M) (r : ℝ) :
    (g • ·) '' (chronologicalPast C x ∩ Metric.ball x r) =
      chronologicalPast C (g • x) ∩ Metric.ball (g • x) r := by
  let _ := contMDiffConstSMul (I := I) (G := G) (M := M) I_G
  exact Papers.arxiv_2608_14980.image_smul_chronologicalPast_inter_ball hs.hHomog
    (hs.hMetricM.isometry_smul I_G g) x r
/-- Joint separation outside `closure (chronologicalFuture C p)` under
`IsHomogeneousSDPSystem`. -/
theorem eventually_notMem_closure_chronologicalFuture
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {p y : M}
    (hy : y ∉ closure (chronologicalFuture C p)) :
    ∃ U ∈ 𝓝 p, ∃ V ∈ 𝓝 y, ∀ p' ∈ U, ∀ y' ∈ V, y' ∉ closure (chronologicalFuture C p') := by
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  exact hs.hChronoCont.eventually_notMem_closure_chronologicalFuture hy
/-- Joint separation outside `closure (chronologicalPast C p)` under `IsHomogeneousSDPSystem`. -/
theorem eventually_notMem_closure_chronologicalPast
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {p y : M}
    (hy : y ∉ closure (chronologicalPast C p)) :
    ∃ U ∈ 𝓝 p, ∃ V ∈ 𝓝 y, ∀ p' ∈ U, ∀ y' ∈ V, y' ∉ closure (chronologicalPast C p') := by
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  exact hs.hChronoCont.eventually_notMem_closure_chronologicalPast hy
/-- Forward-time invariance of chronological futures under `IsHomogeneousSDPSystem`. -/
theorem mem_chronologicalFuture_flow_of_mem (hs : IsHomogeneousSDPSystem I_G G I M C φ)
    {p q : M} (hq : q ∈ chronologicalFuture C p) {t : ℝ} (ht : 0 ≤ t) :
    φ t q ∈ chronologicalFuture C (φ t p) :=
  Papers.arxiv_2608_14980.mem_chronologicalFuture_flow_of_mem
    hs.hSolid hs.hSDP (fun s _ ↦ hs.hFlowC1 s) hq ht
/-- Forward-time invariance of chronological pasts under `IsHomogeneousSDPSystem`. -/
theorem mem_chronologicalPast_flow_of_mem (hs : IsHomogeneousSDPSystem I_G G I M C φ)
    {p q : M} (hq : q ∈ chronologicalPast C p) {t : ℝ} (ht : 0 ≤ t) :
    φ t q ∈ chronologicalPast C (φ t p) :=
  Papers.arxiv_2608_14980.mem_chronologicalPast_flow_of_mem
    hs.hSolid hs.hSDP (fun s _ ↦ hs.hFlowC1 s) hq ht
/-- Strong monotonicity along `ConalLt` for `IsHomogeneousSDPSystem`. -/
theorem conalSLe_flow (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x y : M}
    (hxy : ConalLt C x y) {t : ℝ} (ht : 0 < t) : ConalSLe C (φ t x) (φ t y) :=
  hs.hSDP.conalSLe_flow hs.hSolid hs.isContinuous (fun s _ ↦ hs.hFlowC1 s) hxy ht
/-- Backward-time separation of chronological futures under `IsHomogeneousSDPSystem`. -/
theorem flow_neg_notMem_closure_chronologicalFuture
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {p q : M}
    (hq : q ∉ chronologicalFuture C p) (hne : q ≠ p) {t : ℝ} (ht : 0 < t) :
    φ (-t) q ∉ closure (chronologicalFuture C (φ (-t) p)) :=
  sdp_flow_neg_notMem_closure_chronologicalFuture hs.hSolid hs.isContinuous hs.hQuasiClosed
    hs.hSDP (fun s _ ↦ hs.hFlowC1 s) hq hne ht
/-- Backward-time separation of chronological pasts under `IsHomogeneousSDPSystem`. -/
theorem flow_neg_notMem_closure_chronologicalPast
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {p q : M}
    (hq : q ∉ chronologicalPast C p) (hne : q ≠ p) {t : ℝ} (ht : 0 < t) :
    φ (-t) q ∉ closure (chronologicalPast C (φ (-t) p)) :=
  sdp_flow_neg_notMem_closure_chronologicalPast hs.hSolid hs.isContinuous hs.hQuasiClosed
    hs.hSDP (fun s _ ↦ hs.hFlowC1 s) hq hne ht
/-- Backward-time separation of `chronologicalFuture C p ∪ chronologicalPast C p` under
`IsHomogeneousSDPSystem`. -/
theorem flow_neg_notMem_closure_union
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {p q : M}
    (hq : q ∉ chronologicalFuture C p ∪ chronologicalPast C p) (hne : q ≠ p) {t : ℝ} (ht : 0 < t) :
    φ (-t) q ∉ closure (chronologicalFuture C (φ (-t) p) ∪ chronologicalPast C (φ (-t) p)) :=
  sdp_flow_neg_notMem_closure_union hs.hSolid hs.isContinuous hs.hQuasiClosed
    hs.hSDP (fun s _ ↦ hs.hFlowC1 s) hq hne ht
/-- Uniform openness of the strict flow relation under `IsHomogeneousSDPSystem`. -/
theorem exists_nhds_forall_ge_conalSLe
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x y : M} (hxy : ConalLt C x y)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
      ∀ t : ℝ, t₀ ≤ t → ∀ x' ∈ U, ∀ y' ∈ V, ConalSLe C (φ t x') (φ t y') :=
  exists_nhds_forall_ge_conalSLe_flow hs.hSolid hs.isContinuous
    hs.hSDP (fun s _ ↦ hs.hFlowC1 s) hxy ht₀
/-- Self-boundary dichotomy for any point `p : M` under `IsHomogeneousSDPSystem`. -/
theorem mem_chronological_self_dichotomy
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) (p : M) :
    p ∈ chronologicalFuture C p ∩ chronologicalPast C p ∨
      p ∈ chronologicalFutureBoundary C p ∩ chronologicalPastBoundary C p :=
  Papers.arxiv_2608_14980.mem_chronological_self_dichotomy
    hs.hSolid hs.isContinuous.isLowerSemicontinuous p

end Accessors

end IsHomogeneousSDPSystem

end Papers.arxiv_2608_14980

end
