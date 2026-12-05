module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. V. Semenov, A. A. Tuzhilin, "Classical
   and continuous Gromov-Hausdorff distances", arXiv:2603.26428,
   https://arxiv.org/abs/2603.26428. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2603.26428/README.md.
-/

public import PaperLib.Topology.MetricSpace.Correspondence
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Preliminaries and Modified Gromov–Hausdorff Pseudometrics

This module formalizes Section 1 and the generalized pseudometric theorems of Section 2 from
K. V. Semenov and A. A. Tuzhilin, "Classical and continuous Gromov–Hausdorff distances"
(`arXiv:2603.26428`).

## Main declarations

- `setEDist`, `hausdorffEDist_eq_max_iSup_setEDist`, `hausdorffEDist_eq_iInf_thickening`,
  `hausdorffEDist_eq_iInf_cthickening`: set-to-set distance $|AB|$ and supremum and open/closed
  neighborhood infimum formulas for Hausdorff distance.
- `IsIsometric`, `ghEDist`, `ghEDist_eq_iInf_subsets`, `ghEDist_le_hausdorffEDist`,
  `ghEDist_eq_iInf_univ`: isometric equivalence $X \approx Y$ and classical Gromov–Hausdorff
  distance $d_{\mathrm{GH}}(X, Y)$ via isometric embeddings and subsets, with universe invariance.
- `relMap`, `relInv`, `relComp`, `relGraph`, `correspondences`, `closedCorrespondences`:
  relational fibers, inverses, compositions $\tau \circ \sigma$, graphs, and correspondence sets
  $\mathcal{R}(X, Y)$ and $\overline{\mathcal{R}}(X, Y)$.
- `ghEDist_eq_correspondenceEGHDist`, `ghEDist_eq_half_iInf_edistortion`,
  `ghEDist_eq_ofReal_ghDist`: Burago–Burago–Ivanov correspondence realization of `ghEDist` on
  nonempty metric spaces and compact bridge to `GromovHausdorff.ghDist`.
- `IsContinuousSetValuedAt`, `IsContinuousSetValued`, `setValuedComp`: continuity and composition
  of set-valued maps, single-valued equivalence, domain restriction, and counterexamples on
  $[0, 1]$ to literal codomain intersection.
- `usCorrespondences`, `lsCorrespondences`, `rcCorrespondences`, `GHVariant`,
  `genCorrespondences`, `usGHEDist`, `lsGHEDist`, `rcGHEDist`, `genGHEDist`: modified
  correspondence families and Gromov–Hausdorff distances $d_{\mathrm{GH}}^{\mathrm{us}},
  d_{\mathrm{GH}}^{\mathrm{ls}}, d_{\mathrm{GH}}^{\mathrm{rc}}, d_{\mathrm{GH}}^{\mathrm{gen}}$.
- `genGHEDist_self`, `genGHEDist_comm`, `genGHEDist_triangle`,
  `genGHEDist_eq_zero_of_isIsometric`, `genGHEDist_congr`: generalized pseudometric axioms and
  isometry invariance for all four Gromov–Hausdorff variants.

## Source correspondence

- `\label{dfn:H}`: `setEDist`, `setEDist_def`, `setEDist_comm`, `setEDist_singleton_left`,
  `hausdorffEDist_eq_max_iSup_setEDist`, `hausdorffEDist_eq_iInf_thickening`,
  `hausdorffEDist_eq_iInf_cthickening`
- `\label{dfn:GH}`: `IsIsometric`, `isIsometric_def`, `isIsometric_iff`, `IsIsometric.refl`,
  `IsIsometric.symm`, `IsIsometric.trans`, `ghEDist`, `ghEDist_def`, `ghEDist_le_hausdorffEDist`,
  `ghEDist_eq_iInf_subsets`, `ghEDist_eq_iInf_univ`
- `\label{prop:DisSubset}`: `edistortion_mono_subset`
- `\label{prop:DisCompose}`: `relMap`, `relMap_def`, `mem_relMap_iff`, `relInv`, `relInv_def`,
  `mem_relInv_iff`, `relInv_relInv`, `isOpen_relInv_iff`, `isClosed_relInv_iff`,
  `edistortion_relInv`, `relComp`, `relComp_def`, `mem_relComp_iff`, `relInv_relComp`, `relGraph`,
  `relGraph_def`, `mem_relGraph_iff`, `relMap_relGraph`, `relGraph_id_eq_diagonal`,
  `relInv_relGraph_equiv`, `isCorrespondence_relGraph_surjective`, `correspondences`,
  `correspondences_def`, `mem_correspondences_iff`, `closedCorrespondences`,
  `closedCorrespondences_def`, `mem_closedCorrespondences_iff`,
  `closedCorrespondences_subset_correspondences`, `edistortion_relComp_le`
- `\label{thm:GH-metri-and-relations}`: `ghEDist_eq_correspondenceEGHDist`,
  `ghEDist_eq_half_iInf_edistortion`, `ghEDist_eq_ofReal_ghDist`
- `\label{prop:IsomZeroDis}`: `isIsometric_iff_exists_correspondence_edistortion_zero`,
  `correspondence_edistortion_zero_iff_exists_isometryEquiv`
- `\label{prop:ClosedCorresp}`: `closure_mem_closedCorrespondences`, `edistortion_closure`
- `\label{cor:ClosedCorresp}`: `ghEDist_eq_half_iInf_closedCorrespondences`
- `\label{prop:EpsNeigToDis}`: `thickening_mem_correspondences`, `edistortion_eq_iInf_thickening`,
  `tendsto_edistortion_thickening`
- `\label{rk:SingleValuedContAsMulti}`: `IsContinuousSetValuedAt`, `isContinuousSetValuedAt_def`,
  `isContinuousSetValuedAt_iff`, `IsContinuousSetValued`, `isContinuousSetValued_def`,
  `isContinuousSetValued_iff`, `isContinuousSetValued_iff_forall_at`,
  `upperHemicontinuousAt_singleton_iff_continuousAt`,
  `lowerHemicontinuousAt_singleton_iff_continuousAt`,
  `isContinuousSetValuedAt_singleton_iff_continuousAt`,
  `upperHemicontinuous_singleton_iff_continuous`, `lowerHemicontinuous_singleton_iff_continuous`,
  `isContinuousSetValued_singleton_iff_continuous`, `isContinuousSetValued_singleton_id`
- `\label{prop:ContComposMult}`: `setValuedComp`, `setValuedComp_def`, `mem_setValuedComp_iff`,
  `relMap_relComp`, `UpperHemicontinuous.setValuedComp`, `LowerHemicontinuous.setValuedComp`,
  `IsContinuousSetValued.setValuedComp`
- `\label{prop:RestrictSemicont}`: `upperHemicontinuous_restrict_iff_on`,
  `lowerHemicontinuous_restrict_iff_on`, `UpperHemicontinuous.restrict_domain`,
  `LowerHemicontinuous.restrict_domain`, `IsContinuousSetValued.restrict_domain`,
  `exists_continuousSetValued_codomain_inter_not_upperHemicontinuous`,
  `exists_continuousSetValued_codomain_inter_not_lowerHemicontinuous`
- `\label{eq:RInclusions}`: `usCorrespondences`, `usCorrespondences_def`,
  `mem_usCorrespondences_iff`, `lsCorrespondences`, `lsCorrespondences_def`,
  `mem_lsCorrespondences_iff`, `rcCorrespondences`, `rcCorrespondences_def`,
  `mem_rcCorrespondences_iff`, `GHVariant`, `genCorrespondences`, `genCorrespondences_def`,
  `genCorrespondences_classical`, `genCorrespondences_upperSemicontinuous`,
  `genCorrespondences_lowerSemicontinuous`, `genCorrespondences_continuous`,
  `usCorrespondences_union_lsCorrespondences_subset`,
  `usCorrespondences_inter_lsCorrespondences_subset_union`,
  `usCorrespondences_inter_lsCorrespondences_eq_rcCorrespondences`,
  `rcCorrespondences_subset_genCorrespondences`, `genCorrespondences_subset_correspondences`
- `\label{prop:NonEmptyCorresp}`: `univ_mem_rcCorrespondences`, `univ_mem_genCorrespondences`,
  `genCorrespondences_nonempty`
- `\label{cor:PreserveCompose}`: `relGraph_homeomorph_mem_inter`,
  `relGraph_homeomorph_mem_genCorrespondences`, `relGraph_isometryEquiv_mem_genCorrespondences`,
  `relComp_mem_genCorrespondences`, `relInv_mem_genCorrespondences_iff`
- `\label{examp:DiscBoth}`: `usGHEDist`, `usGHEDist_def`, `lsGHEDist`, `lsGHEDist_def`,
  `rcGHEDist`, `rcGHEDist_def`, `genGHEDist`, `genGHEDist_def`, `genGHEDist_classical`,
  `genGHEDist_upperSemicontinuous`, `genGHEDist_lowerSemicontinuous`, `genGHEDist_continuous`,
  `genGHEDist_eq_half_iInf_edistortion`, `isContinuousSetValued_of_discreteTopology`,
  `genCorrespondences_eq_correspondences_of_discrete`, `genGHEDist_eq_ghEDist_of_discrete`
- `\label{prop:GHleCGH}`: `ghEDist_le_min`, `ghEDist_le_genGHEDist`, `max_le_rcGHEDist`,
  `genGHEDist_le_rcGHEDist`
- `\label{thm:AllGenPseudometrics}`: `genGHEDist_self`, `genGHEDist_comm`, `genGHEDist_triangle`
- `\label{cor:IsomZedoGH}`: `genGHEDist_eq_zero_of_isIsometric`, `genGHEDist_congr`
-/

@[expose] public section

open scoped ENNReal NNReal Topology

universe u v w

namespace Papers.arxiv_2603_26428

section SetAndHausdorff

/-- Extended infimum distance $|AB| = \inf \{ \mathrm{edist}(a, b) : a \in A, b \in B \}$. -/
noncomputable def setEDist {X : Type*} [PseudoEMetricSpace X] (A B : Set X) : ℝ≥0∞ :=
  ⨅ a ∈ A, ⨅ b ∈ B, edist a b

/-- Equational unfolding of `setEDist`. -/
theorem setEDist_def {X : Type*} [PseudoEMetricSpace X] (A B : Set X) :
    setEDist A B = ⨅ a ∈ A, ⨅ b ∈ B, edist a b := rfl

/-- Symmetry of the extended set-to-set distance $|AB| = |BA|$. -/
theorem setEDist_comm {X : Type*} [PseudoEMetricSpace X] (A B : Set X) :
    setEDist A B = setEDist B A := by
  have h {U V : Set X} : setEDist U V ≤ setEDist V U :=
    le_iInf₂ fun x hx ↦ le_iInf₂ fun y hy ↦
      iInf₂_le_of_le y hy (iInf₂_le_of_le x hx (edist_comm y x).le)
  exact le_antisymm h h

/-- The extended distance from $\{x\}$ to $A$ equals `Metric.infEDist x A`. -/
@[simp] theorem setEDist_singleton_left {X : Type*} [PseudoEMetricSpace X] (x : X) (A : Set X) :
    setEDist {x} A = Metric.infEDist x A := by simp [setEDist_def, Metric.infEDist]

/-- Characterization of `Metric.hausdorffEDist A B` as the maximum of point-to-set suprema
$\max\{\sup_{a \in A} |\{a\}B|, \sup_{b \in B} |A\{b\}|\}$. -/
theorem hausdorffEDist_eq_max_iSup_setEDist {X : Type*} [PseudoEMetricSpace X] (A B : Set X) :
    Metric.hausdorffEDist A B = (⨆ a ∈ A, setEDist {a} B) ⊔ (⨆ b ∈ B, setEDist A {b}) := by
  simp only [Metric.hausdorffEDist_def, setEDist_comm A, setEDist_singleton_left]

/-- Characterization of `Metric.hausdorffEDist A B` as the infimum over $r > 0$ with
$A \subseteq U_r(B)$ and $B \subseteq U_r(A)$. -/
theorem hausdorffEDist_eq_iInf_thickening {X : Type*} [PseudoMetricSpace X] (A B : Set X) :
    Metric.hausdorffEDist A B =
      ⨅ (r : ℝ) (_ : 0 < r) (_ : A ⊆ Metric.thickening r B ∧ B ⊆ Metric.thickening r A),
        ENNReal.ofReal r := by
  refine le_antisymm (le_iInf₂ fun r _ ↦ le_iInf fun hAB ↦
    Metric.hausdorffEDist_le_of_infEDist
      (fun a ha ↦ (Metric.mem_thickening_iff_infEDist_lt.mp (hAB.1 ha)).le)
      (fun b hb ↦ (Metric.mem_thickening_iff_infEDist_lt.mp (hAB.2 hb)).le)) ?_
  by_cases hH : Metric.hausdorffEDist A B = ⊤
  · rw [hH]; exact le_top
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let d : ℝ := (Metric.hausdorffEDist A B).toReal
    have hd : 0 ≤ d := ENNReal.toReal_nonneg
    have hεr : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
    let r : ℝ := d + (ε : ℝ)
    have hr : 0 < r := add_pos_of_nonneg_of_pos hd hεr
    have hHd : Metric.hausdorffEDist A B = ENNReal.ofReal d := (ENNReal.ofReal_toReal hH).symm
    have hlt : ENNReal.ofReal d < ENNReal.ofReal r :=
      (ENNReal.ofReal_lt_ofReal_iff hr).mpr (lt_add_of_pos_right d hεr)
    have hsub : A ⊆ Metric.thickening r B ∧ B ⊆ Metric.thickening r A := by
      refine ⟨fun a ha ↦ Metric.mem_thickening_iff_infEDist_lt.mpr
        ((Metric.infEDist_le_hausdorffEDist_of_mem ha).trans_lt (hHd ▸ hlt)),
        fun b hb ↦ Metric.mem_thickening_iff_infEDist_lt.mpr ?_⟩
      have hBA : Metric.hausdorffEDist B A = ENNReal.ofReal d := by rwa [Metric.hausdorffEDist_comm]
      exact (Metric.infEDist_le_hausdorffEDist_of_mem hb).trans_lt (hBA ▸ hlt)
    calc
      (⨅ (t : ℝ) (_ : 0 < t) (_ : A ⊆ Metric.thickening t B ∧ B ⊆ Metric.thickening t A),
          ENNReal.ofReal t) ≤ ENNReal.ofReal r := iInf₂_le_of_le r hr (iInf_le _ hsub)
      _ = ENNReal.ofReal d + ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_add hd hεr.le
      _ = Metric.hausdorffEDist A B + ε := by rw [← hHd, ENNReal.ofReal_coe_nnreal]

/-- Characterization of `Metric.hausdorffEDist A B` as the infimum over $s \ge 0$ with
$A \subseteq B_s(B)$ and $B \subseteq B_s(A)$. -/
theorem hausdorffEDist_eq_iInf_cthickening {X : Type*} [PseudoMetricSpace X] (A B : Set X) :
    Metric.hausdorffEDist A B =
      ⨅ (s : ℝ) (_ : 0 ≤ s) (_ : A ⊆ Metric.cthickening s B ∧ B ⊆ Metric.cthickening s A),
        ENNReal.ofReal s := by
  refine le_antisymm (le_iInf₂ fun s _ ↦ le_iInf fun hAB ↦
    Metric.hausdorffEDist_le_of_infEDist (fun a ha ↦ Metric.mem_cthickening_iff.mp (hAB.1 ha))
      (fun b hb ↦ Metric.mem_cthickening_iff.mp (hAB.2 hb))) ?_
  by_cases hfin : Metric.hausdorffEDist A B = ⊤
  · rw [hfin]; exact le_top
  · let s : ℝ := (Metric.hausdorffEDist A B).toReal
    have hs : 0 ≤ s := ENNReal.toReal_nonneg
    have hHs : Metric.hausdorffEDist A B = ENNReal.ofReal s := (ENNReal.ofReal_toReal hfin).symm
    have hsub : A ⊆ Metric.cthickening s B ∧ B ⊆ Metric.cthickening s A := by
      refine ⟨fun a ha ↦ Metric.mem_cthickening_iff.mpr
        (hHs ▸ Metric.infEDist_le_hausdorffEDist_of_mem ha),
        fun b hb ↦ Metric.mem_cthickening_iff.mpr ?_⟩
      have hcomm : Metric.hausdorffEDist B A = ENNReal.ofReal s := by
        rwa [Metric.hausdorffEDist_comm]
      exact hcomm ▸ Metric.infEDist_le_hausdorffEDist_of_mem hb
    exact (iInf₂_le_of_le s hs (iInf_le _ hsub)).trans hHs.symm.le

end SetAndHausdorff

section ClassicalGromovHausdorff

/-- Predicate $X \approx Y$ asserting that metric spaces $X$ and $Y$ are isometric. -/
def IsIsometric (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] : Prop :=
  Nonempty (X ≃ᵢ Y)

/-- Equational unfolding of `IsIsometric`. -/
theorem isIsometric_def (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    IsIsometric X Y = Nonempty (X ≃ᵢ Y) := rfl

/-- Logical characterization of `IsIsometric` via `Nonempty (X ≃ᵢ Y)`. -/
@[simp, grind =] theorem isIsometric_iff {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] :
    IsIsometric X Y ↔ Nonempty (X ≃ᵢ Y) := Iff.rfl

/-- Reflexivity of isometric equivalence $X \approx X$. -/
theorem IsIsometric.refl (X : Type u) [MetricSpace X] : IsIsometric X X := ⟨IsometryEquiv.refl X⟩

/-- Symmetry of isometric equivalence: $X \approx Y \implies Y \approx X$. -/
theorem IsIsometric.symm {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (h : IsIsometric X Y) : IsIsometric Y X := let ⟨e⟩ := h; ⟨e.symm⟩

/-- Transitivity of isometric equivalence: $X \approx Y$ and $Y \approx Z$ imply $X \approx Z$. -/
theorem IsIsometric.trans {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    (hXY : IsIsometric X Y) (hYZ : IsIsometric Y Z) : IsIsometric X Z :=
  let ⟨e₁⟩ := hXY; let ⟨e₂⟩ := hYZ; ⟨e₁.trans e₂⟩

/-- Classical extended Gromov–Hausdorff distance $d_{\mathrm{GH}}(X, Y) \in [0, \infty]$ via
isometric embeddings into ambient metric spaces. -/
noncomputable def ghEDist (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] : ℝ≥0∞ :=
  ⨅ (Z : Type (max u v)) (_ : MetricSpace Z) (i : X → Z) (j : Y → Z)
    (_ : Isometry i) (_ : Isometry j), Metric.hausdorffEDist (Set.range i) (Set.range j)

/-- Equational unfolding of `ghEDist`. -/
theorem ghEDist_def (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    ghEDist X Y = ⨅ (Z : Type (max u v)) (_ : MetricSpace Z) (i : X → Z) (j : Y → Z)
      (_ : Isometry i) (_ : Isometry j), Metric.hausdorffEDist (Set.range i) (Set.range j) := rfl

/-- Universe-polymorphic upper bound: for any ambient metric space $Z$ and isometric embeddings
$i : X \to Z$ and $j : Y \to Z$, `ghEDist X Y` is at most the Hausdorff distance of their ranges. -/
theorem ghEDist_le_hausdorffEDist {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace X] [MetricSpace Y] [mZ : MetricSpace Z] {i : X → Z} {j : Y → Z}
    (hi : Isometry i) (hj : Isometry j) :
    ghEDist X Y ≤ Metric.hausdorffEDist (Set.range i) (Set.range j) := by
  let f : ULift.{v} X ⊕ ULift.{u} Y → Z := Sum.elim (fun x ↦ i x.down) (fun y ↦ j y.down)
  let s : Setoid (ULift.{v} X ⊕ ULift.{u} Y) := Setoid.ker f
  let Q : Type (max u v) := Quotient s
  let φ : Q → Z := Quotient.lift f (fun _ _ h ↦ h)
  have hφ_inj : Function.Injective φ := fun p q hpq ↦ by
    induction p using Quotient.ind with | _ a => ?_
    induction q using Quotient.ind with | _ b => ?_
    exact Quotient.sound hpq
  let mQ : MetricSpace Q := MetricSpace.induced φ hφ_inj mZ
  have hφ_isom : @Isometry Q Z mQ.toPseudoEMetricSpace mZ.toPseudoEMetricSpace φ :=
    Isometry.of_dist_eq fun _ _ ↦ rfl
  let iQ : X → Q := fun x ↦ Quotient.mk s (Sum.inl (ULift.up x))
  let jQ : Y → Q := fun y ↦ Quotient.mk s (Sum.inr (ULift.up y))
  have hiQ : @Isometry X Q _ mQ.toPseudoEMetricSpace iQ :=
    Isometry.of_dist_eq fun x x' ↦ hi.dist_eq x x'
  have hjQ : @Isometry Y Q _ mQ.toPseudoEMetricSpace jQ :=
    Isometry.of_dist_eq fun y y' ↦ hj.dist_eq y y'
  have hri : φ '' Set.range iQ = Set.range i := by rw [← Set.range_comp]; rfl
  have hrj : φ '' Set.range jQ = Set.range j := by rw [← Set.range_comp]; rfl
  rw [ghEDist_def]
  refine iInf_le_of_le Q (iInf_le_of_le mQ (iInf_le_of_le iQ (iInf_le_of_le jQ
    (iInf_le_of_le hiQ (iInf_le_of_le hjQ ?_)))))
  have himg := @Metric.hausdorffEDist_image Q Z mQ.toPseudoEMetricSpace mZ.toPseudoEMetricSpace
    (Set.range iQ) (Set.range jQ) φ hφ_isom
  rw [hri, hrj] at himg
  exact himg.symm.le

/-- Characterization of `ghEDist X Y` as the infimum of `Metric.hausdorffEDist X' Y'` over subsets
$X', Y' \subseteq Z$ isometric to $X$ and $Y$. -/
theorem ghEDist_eq_iInf_subsets (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    ghEDist X Y = ⨅ (Z : Type (max u v)) (_ : MetricSpace Z) (X' : Set Z) (Y' : Set Z)
      (_ : IsIsometric X' X) (_ : IsIsometric Y' Y), Metric.hausdorffEDist X' Y' := by
  refine le_antisymm (le_iInf₂ fun Z mZ ↦ ?_) ?_
  · let _ : MetricSpace Z := mZ
    refine le_iInf₂ fun X' Y' ↦ le_iInf₂ fun ⟨eX⟩ ⟨eY⟩ ↦ ?_
    have hi : Isometry ((Subtype.val : X' → Z) ∘ eX.symm) :=
      isometry_subtype_coe.comp eX.symm.isometry
    have hj : Isometry ((Subtype.val : Y' → Z) ∘ eY.symm) :=
      isometry_subtype_coe.comp eY.symm.isometry
    have hX' : Set.range ((Subtype.val : X' → Z) ∘ eX.symm) = X' := by
      rw [Set.range_comp, eX.symm.surjective.range_eq, Set.image_univ, Subtype.range_coe]
    have hY' : Set.range ((Subtype.val : Y' → Z) ∘ eY.symm) = Y' := by
      rw [Set.range_comp, eY.symm.surjective.range_eq, Set.image_univ, Subtype.range_coe]
    exact (ghEDist_le_hausdorffEDist hi hj).trans_eq (by rw [hX', hY'])
  · rw [ghEDist_def]
    refine le_iInf₂ fun Z mZ ↦ ?_
    let _ : MetricSpace Z := mZ
    exact le_iInf₂ fun i j ↦ le_iInf₂ fun hi hj ↦
      iInf_le_of_le Z (iInf_le_of_le mZ (iInf_le_of_le (Set.range i)
        (iInf_le_of_le (Set.range j) (iInf_le_of_le ⟨hi.isometryEquivOnRange.symm⟩
          (iInf_le_of_le ⟨hj.isometryEquivOnRange.symm⟩ le_rfl)))))

/-- Universe invariance of `ghEDist` across ambient universes `Type (max u v w)`. -/
theorem ghEDist_eq_iInf_univ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] :
    (⨅ (Z : Type (max u v w)) (_ : MetricSpace Z) (i : X → Z) (j : Y → Z)
      (_ : Isometry i) (_ : Isometry j),
      Metric.hausdorffEDist (Set.range i) (Set.range j)) = ghEDist X Y := by
  refine le_antisymm ?_
    (le_iInf₂ fun Z mZ ↦ le_iInf₂ fun i j ↦ le_iInf₂ fun hi hj ↦ ghEDist_le_hausdorffEDist hi hj)
  rw [ghEDist_def]
  refine le_iInf₂ fun Z mZ ↦ le_iInf₂ fun i j ↦ le_iInf₂ fun hi hj ↦ ?_
  let upZ : Z → ULift.{w} Z := ULift.up
  have hup : Isometry upZ := Isometry.of_dist_eq fun _ _ ↦ rfl
  refine iInf_le_of_le (ULift.{w} Z) (iInf_le_of_le inferInstance (iInf_le_of_le (upZ ∘ i)
    (iInf_le_of_le (upZ ∘ j) (iInf_le_of_le (hup.comp hi) (iInf_le_of_le (hup.comp hj) ?_)))))
  rw [Set.range_comp upZ i, Set.range_comp upZ j, Metric.hausdorffEDist_image hup]

end ClassicalGromovHausdorff

section RelationsAndCorrespondences

/-- Set-valued fiber $R(x) = \{y \in Y : (x, y) \in R\}$ of a relation $R \subseteq X \times Y$. -/
def relMap {X Y : Type*} (R : Set (X × Y)) (x : X) : Set Y := {y | (x, y) ∈ R}

/-- Equational unfolding of `relMap`. -/
theorem relMap_def {X Y : Type*} (R : Set (X × Y)) (x : X) : relMap R x = {y | (x, y) ∈ R} := rfl

/-- Membership characterization for `relMap`. -/
@[simp, grind =] theorem mem_relMap_iff {X Y : Type*} {R : Set (X × Y)} {x : X} {y : Y} :
    y ∈ relMap R x ↔ (x, y) ∈ R := Iff.rfl

/-- Relational inverse $R^{-1} = \{(y, x) \in Y \times X : (x, y) \in R\}$. -/
def relInv {X Y : Type*} (R : Set (X × Y)) : Set (Y × X) := SetRel.inv R

/-- Equational unfolding of `relInv`. -/
theorem relInv_def {X Y : Type*} (R : Set (X × Y)) : relInv R = SetRel.inv R := rfl

/-- Membership characterization for `relInv`. -/
@[simp, grind =] theorem mem_relInv_iff {X Y : Type*} {R : Set (X × Y)} {p : Y × X} :
    p ∈ relInv R ↔ (p.2, p.1) ∈ R := Iff.rfl

/-- Involution property $(R^{-1})^{-1} = R$ for `relInv`. -/
@[simp] theorem relInv_relInv {X Y : Type*} (R : Set (X × Y)) : relInv (relInv R) = R := rfl

/-- `relInv R` is open in $Y \times X$ if and only if $R$ is open in $X \times Y$. -/
theorem isOpen_relInv_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {R : Set (X × Y)} : IsOpen (relInv R) ↔ IsOpen R :=
  ⟨fun h ↦ h.preimage continuous_swap, fun h ↦ h.preimage continuous_swap⟩

/-- `relInv R` is closed in $Y \times X$ if and only if $R$ is closed in $X \times Y$. -/
theorem isClosed_relInv_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {R : Set (X × Y)} : IsClosed (relInv R) ↔ IsClosed R :=
  ⟨fun h ↦ h.preimage continuous_swap, fun h ↦ h.preimage continuous_swap⟩

/-- Relational inversion preserves extended metric distortion. -/
@[simp] theorem edistortion_relInv {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : Set (X × Y)) : Metric.edistortion (relInv R) = Metric.edistortion R :=
  Metric.edistortion_inv R

/-- Composition $\tau \circ \sigma \subseteq X \times Z$ of $\sigma \subseteq X \times Y$ and
$\tau \subseteq Y \times Z$. -/
def relComp {X Y Z : Type*} (τ : Set (Y × Z)) (σ : Set (X × Y)) : Set (X × Z) := SetRel.comp σ τ

/-- Equational unfolding of `relComp`. -/
theorem relComp_def {X Y Z : Type*} (τ : Set (Y × Z)) (σ : Set (X × Y)) :
    relComp τ σ = SetRel.comp σ τ := rfl

/-- Membership characterization for `relComp`. -/
@[simp, grind =] theorem mem_relComp_iff {X Y Z : Type*} {τ : Set (Y × Z)} {σ : Set (X × Y)}
    {p : X × Z} : p ∈ relComp τ σ ↔ ∃ y : Y, (p.1, y) ∈ σ ∧ (y, p.2) ∈ τ := Iff.rfl

/-- Contravariance of relational inversion:
$(\tau \circ \sigma)^{-1} = \sigma^{-1} \circ \tau^{-1}$. -/
theorem relInv_relComp {X Y Z : Type*} (τ : Set (Y × Z)) (σ : Set (X × Y)) :
    relInv (relComp τ σ) = relComp (relInv σ) (relInv τ) := SetRel.inv_comp σ τ

/-- Graph $\{(x, f(x)) : x \in X\} \subseteq X \times Y$ of a map $f : X \to Y$. -/
def relGraph {X Y : Type*} (f : X → Y) : Set (X × Y) := {p | p.2 = f p.1}

/-- Equational unfolding of `relGraph`. -/
theorem relGraph_def {X Y : Type*} (f : X → Y) : relGraph f = {p | p.2 = f p.1} := rfl

/-- Membership characterization for `relGraph`. -/
@[simp, grind =] theorem mem_relGraph_iff {X Y : Type*} {f : X → Y} {p : X × Y} :
    p ∈ relGraph f ↔ p.2 = f p.1 := Iff.rfl

/-- The relational fiber of `relGraph f` at $x$ is $\{f(x)\}$. -/
@[simp] theorem relMap_relGraph {X Y : Type*} (f : X → Y) (x : X) :
    relMap (relGraph f) x = {f x} := by ext y; simp [relMap_def, relGraph_def]

/-- The graph of the identity map on $X$ equals `Set.diagonal X`. -/
theorem relGraph_id_eq_diagonal (X : Type*) : relGraph (id : X → X) = Set.diagonal X := by
  ext ⟨x, y⟩; simp [relGraph_def, Set.mem_diagonal_iff, eq_comm]

/-- The relational inverse of the graph of `e : X ≃ Y` is the graph of `e.symm`. -/
theorem relInv_relGraph_equiv {X Y : Type*} (e : X ≃ Y) :
    relInv (relGraph e) = relGraph e.symm := by
  ext ⟨y, x⟩; simp only [mem_relInv_iff, mem_relGraph_iff]
  exact ⟨fun h ↦ e.eq_symm_apply.mpr h.symm, fun h ↦ (e.eq_symm_apply.mp h).symm⟩

/-- If $f : X \to Y$ is surjective, then `relGraph f` is a correspondence. -/
theorem isCorrespondence_relGraph_surjective {X Y : Type*} {f : X → Y}
    (hf : Function.Surjective f) : Metric.IsCorrespondence (relGraph f) :=
  ⟨fun x ↦ ⟨f x, rfl⟩, fun y ↦ let ⟨x, hx⟩ := hf y; ⟨x, hx.symm⟩⟩

/-- Family $\mathcal{R}(X, Y)$ of all correspondences between $X$ and $Y$. -/
def correspondences (X Y : Type*) : Set (Set (X × Y)) := {R | Metric.IsCorrespondence R}

/-- Equational unfolding of `correspondences`. -/
theorem correspondences_def (X Y : Type*) :
    correspondences X Y = {R | Metric.IsCorrespondence R} := rfl

/-- Membership characterization for `correspondences`. -/
@[simp, grind =] theorem mem_correspondences_iff {X Y : Type*} {R : Set (X × Y)} :
    R ∈ correspondences X Y ↔ Metric.IsCorrespondence R := Iff.rfl

/-- Family $\overline{\mathcal{R}}(X, Y)$ of all closed correspondences between $X$ and $Y$. -/
def closedCorrespondences (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    Set (Set (X × Y)) := {R | Metric.IsCorrespondence R ∧ IsClosed R}

/-- Equational unfolding of `closedCorrespondences`. -/
theorem closedCorrespondences_def (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    closedCorrespondences X Y = {R | Metric.IsCorrespondence R ∧ IsClosed R} := rfl

/-- Membership characterization for `closedCorrespondences`. -/
@[simp, grind =] theorem mem_closedCorrespondences_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {R : Set (X × Y)} :
    R ∈ closedCorrespondences X Y ↔ Metric.IsCorrespondence R ∧ IsClosed R := Iff.rfl

/-- Inclusion $\overline{\mathcal{R}}(X, Y) \subseteq \mathcal{R}(X, Y)$. -/
theorem closedCorrespondences_subset_correspondences {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] :
    closedCorrespondences X Y ⊆ correspondences X Y := fun _ hR ↦ hR.1

/-- Monotonicity of extended distortion under inclusion of relations. -/
theorem edistortion_mono_subset {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {τ σ : Set (X × Y)} (h : τ ⊆ σ) :
    Metric.edistortion τ ≤ Metric.edistortion σ := Metric.edistortion_mono h

/-- Subadditivity of extended distortion under relational composition $\tau \circ \sigma$. -/
theorem edistortion_relComp_le {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] (τ : Set (Y × Z)) (σ : Set (X × Y)) :
    Metric.edistortion (relComp τ σ) ≤ Metric.edistortion σ + Metric.edistortion τ :=
  Metric.edistortion_comp_le σ τ

private lemma ghEDist_le_half_edistortion {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] [Nonempty X] {R : Set (X × Y)}
    (hR : Metric.IsCorrespondence R) : ghEDist X Y ≤ Metric.edistortion R / 2 := by
  by_cases hfin : Metric.edistortion R = ⊤
  · rw [hfin, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top]; exact le_top
  · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨y₀, hxy₀⟩ := hR.1 x₀
    let _ : Nonempty R := ⟨⟨(x₀, y₀), hxy₀⟩⟩
    have hD : 0 ≤ Metric.distortion R := Metric.distortion_nonneg R
    have hδr : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
    let ε : ℝ := Metric.distortion R / 2 + (δ : ℝ)
    have hε : 0 < ε := by positivity
    let Φ : R → X := fun p ↦ p.1.1
    let Ψ : R → Y := fun p ↦ p.1.2
    have H : ∀ p q : R, |dist (Φ p) (Φ q) - dist (Ψ p) (Ψ q)| ≤ 2 * ε := fun p q ↦ by
      have hpq := Metric.abs_dist_sub_le_distortion hfin p.2 q.2
      dsimp only [Φ, Ψ, ε]; linarith
    let mSum : MetricSpace (X ⊕ Y) := Metric.glueMetricApprox Φ Ψ ε hε H
    let Fl : X → X ⊕ Y := Sum.inl
    let Fr : Y → X ⊕ Y := Sum.inr
    have hIl : @Isometry X (X ⊕ Y) _ mSum.toPseudoEMetricSpace Fl :=
      Isometry.of_dist_eq fun _ _ ↦ rfl
    have hIr : @Isometry Y (X ⊕ Y) _ mSum.toPseudoEMetricSpace Fr :=
      Isometry.of_dist_eq fun _ _ ↦ rfl
    have hHle : @Metric.hausdorffEDist (X ⊕ Y) mSum.toPseudoEMetricSpace
        (Set.range Fl) (Set.range Fr) ≤ ENNReal.ofReal ε := by
      refine @Metric.hausdorffEDist_le_of_mem_edist (X ⊕ Y) mSum.toPseudoEMetricSpace
        (Set.range Fl) (Set.range Fr) (ENNReal.ofReal ε) ?_ ?_
      · rintro _ ⟨x, rfl⟩; obtain ⟨y, hxy⟩ := hR.1 x
        refine ⟨Fr y, Set.mem_range_self y, ?_⟩
        have hgd : @dist (X ⊕ Y) mSum.toDist (Fl x) (Fr y) = ε :=
          Metric.glueDist_glued_points Φ Ψ ε ⟨(x, y), hxy⟩
        rw [@edist_dist (X ⊕ Y) mSum.toPseudoMetricSpace, hgd]
      · rintro _ ⟨y, rfl⟩; obtain ⟨x, hxy⟩ := hR.2 y
        refine ⟨Fl x, Set.mem_range_self x, ?_⟩
        have hgd : @dist (X ⊕ Y) mSum.toDist (Fr y) (Fl x) = ε := by
          rw [@dist_comm (X ⊕ Y) mSum.toPseudoMetricSpace]
          exact Metric.glueDist_glued_points Φ Ψ ε ⟨(x, y), hxy⟩
        rw [@edist_dist (X ⊕ Y) mSum.toPseudoMetricSpace, hgd]
    calc
      ghEDist X Y ≤ @Metric.hausdorffEDist (X ⊕ Y) mSum.toPseudoEMetricSpace
          (Set.range Fl) (Set.range Fr) :=
        @ghEDist_le_hausdorffEDist X Y (X ⊕ Y) _ _ mSum Fl Fr hIl hIr
      _ ≤ ENNReal.ofReal ε := hHle
      _ = ENNReal.ofReal (Metric.distortion R / 2) + ENNReal.ofReal (δ : ℝ) :=
        ENNReal.ofReal_add (by positivity) hδr.le
      _ = Metric.edistortion R / 2 + δ := by
        rw [ENNReal.ofReal_div_of_pos zero_lt_two, Metric.ofReal_distortion hfin,
          ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]

private lemma correspondenceEGHDist_le_hausdorffEDist {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] {i : X → Z} {j : Y → Z}
    (hi : Isometry i) (hj : Isometry j) :
    Metric.correspondenceEGHDist X Y ≤ Metric.hausdorffEDist (Set.range i) (Set.range j) := by
  by_cases htop : Metric.hausdorffEDist (Set.range i) (Set.range j) = ⊤
  · rw [htop]; exact le_top
  · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    let d : ℝ := (Metric.hausdorffEDist (Set.range i) (Set.range j)).toReal
    have hd : 0 ≤ d := ENNReal.toReal_nonneg
    have hδr : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
    let r : ℝ := d + (δ : ℝ)
    have hr : 0 < r := add_pos_of_nonneg_of_pos hd hδr
    have hHd : Metric.hausdorffEDist (Set.range i) (Set.range j) = ENNReal.ofReal d :=
      (ENNReal.ofReal_toReal htop).symm
    have hlt : Metric.hausdorffEDist (Set.range i) (Set.range j) < ENNReal.ofReal r := by
      rw [hHd]; exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (lt_add_of_pos_right d hδr)
    let R : Set (X × Y) := {p | edist (i p.1) (j p.2) < ENNReal.ofReal r}
    have hR : Metric.IsCorrespondence R := by
      refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
      · obtain ⟨_, ⟨y, rfl⟩, hxy⟩ :=
          Metric.exists_edist_lt_of_hausdorffEDist_lt (Set.mem_range_self x) hlt
        exact ⟨y, hxy⟩
      · rw [Metric.hausdorffEDist_comm] at hlt
        obtain ⟨_, ⟨x, rfl⟩, hyx⟩ :=
          Metric.exists_edist_lt_of_hausdorffEDist_lt (Set.mem_range_self y) hlt
        rw [edist_comm] at hyx; exact ⟨x, hyx⟩
    have hdis : Metric.edistortion R ≤ ENNReal.ofReal (2 * r) := by
      rw [Metric.edistortion_le_iff]
      rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq
      change edist (i x) (j y) < ENNReal.ofReal r at hp
      change edist (i x') (j y') < ENNReal.ofReal r at hq
      rw [edist_dist] at hp hq
      have hp' : dist (i x) (j y) < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp hp
      have hq' : dist (i x') (j y') < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp hq
      have hix := hi.dist_eq x x'; have hjy := hj.dist_eq y y'
      rw [edist_dist, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨?_, ?_⟩)
      · linarith [dist_triangle4 (i x) (j y) (j y') (i x'), dist_comm (j y') (i x')]
      · linarith [dist_triangle4 (j y) (i x) (i x') (j y'), dist_comm (j y) (i x)]
    calc
      Metric.correspondenceEGHDist X Y ≤ Metric.edistortion R / 2 := by
        rw [Metric.correspondenceEGHDist_def]; gcongr; exact iInf₂_le R hR
      _ ≤ ENNReal.ofReal (2 * r) / 2 := by gcongr
      _ = ENNReal.ofReal r := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm,
          ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
      _ = ENNReal.ofReal d + ENNReal.ofReal (δ : ℝ) := ENNReal.ofReal_add hd hδr.le
      _ = Metric.hausdorffEDist (Set.range i) (Set.range j) + δ := by
        rw [← hHd, ENNReal.ofReal_coe_nnreal]

/-- Burago–Burago–Ivanov correspondence realization: on nonempty metric spaces $X$ and $Y$,
`ghEDist X Y` equals `Metric.correspondenceEGHDist X Y`. -/
theorem ghEDist_eq_correspondenceEGHDist (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] :
    ghEDist X Y = Metric.correspondenceEGHDist X Y := by
  refine le_antisymm ?_ ?_
  · rw [Metric.correspondenceEGHDist_def, div_eq_mul_inv]
    let _ : Nonempty {R : Set (X × Y) // Metric.IsCorrespondence R} :=
      ⟨⟨Set.univ, ⟨fun _ ↦ ⟨Classical.arbitrary Y, trivial⟩,
        fun _ ↦ ⟨Classical.arbitrary X, trivial⟩⟩⟩⟩
    have hsub : (⨅ (R : Set (X × Y)) (_ : Metric.IsCorrespondence R), Metric.edistortion R) =
        ⨅ R : {R : Set (X × Y) // Metric.IsCorrespondence R}, Metric.edistortion R.1 :=
      le_antisymm (le_iInf fun R ↦ iInf₂_le R.1 R.2) (le_iInf₂ fun R hR ↦
        iInf_le (fun S : {R : Set (X × Y) // Metric.IsCorrespondence R} ↦
          Metric.edistortion S.1) ⟨R, hR⟩)
    rw [hsub, ENNReal.iInf_mul (fun h ↦ absurd h (ENNReal.inv_ne_top.mpr two_ne_zero))]
    exact le_iInf fun R ↦ (div_eq_mul_inv (Metric.edistortion R.1) 2) ▸
      ghEDist_le_half_edistortion R.2
  · rw [ghEDist_def]
    exact le_iInf₂ fun Z mZ ↦ le_iInf₂ fun i j ↦ le_iInf₂ fun hi hj ↦
      @correspondenceEGHDist_le_hausdorffEDist X Y Z _ _ mZ i j hi hj

/-- Explicit correspondence formula for `ghEDist` on nonempty metric spaces. -/
theorem ghEDist_eq_half_iInf_edistortion (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] :
    ghEDist X Y = (⨅ R ∈ correspondences X Y, Metric.edistortion R) / 2 := by
  rw [ghEDist_eq_correspondenceEGHDist, Metric.correspondenceEGHDist_def]; rfl

/-- On nonempty compact metric spaces, `ghEDist X Y` equals
`ENNReal.ofReal (GromovHausdorff.ghDist X Y)`. -/
theorem ghEDist_eq_ofReal_ghDist (X : Type u) (Y : Type v)
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    ghEDist X Y = ENNReal.ofReal (GromovHausdorff.ghDist X Y) := by
  rw [ghEDist_eq_correspondenceEGHDist, GromovHausdorff.correspondenceEGHDist_eq_ofReal_ghDist]

/-- Zero-distortion correspondences are precisely graphs of isometric equivalences. -/
theorem correspondence_edistortion_zero_iff_exists_isometryEquiv {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] {R : Set (X × Y)} :
    R ∈ correspondences X Y ∧ Metric.edistortion R = 0 ↔ ∃ e : X ≃ᵢ Y, R = relGraph e := by
  constructor
  · rintro ⟨hR, h0⟩
    rw [mem_correspondences_iff] at hR
    have hdist : ∀ {x x' : X} {y y' : Y}, (x, y) ∈ R → (x', y') ∈ R → dist x x' = dist y y' :=
      fun hp hq ↦ edist_le_zero.mp
        (h0 ▸ Metric.edist_dist_le_edistortion (p := (_, _)) (q := (_, _)) hp hq)
    let f : X → Y := fun x ↦ (hR.1 x).choose
    have hf : ∀ x : X, (x, f x) ∈ R := fun x ↦ (hR.1 x).choose_spec
    let g : Y → X := fun y ↦ (hR.2 y).choose
    have hg : ∀ y : Y, (g y, y) ∈ R := fun y ↦ (hR.2 y).choose_spec
    let e : X ≃ᵢ Y :=
      { toFun := f, invFun := g
        left_inv := fun x ↦ dist_eq_zero.mp (by rw [hdist (hg (f x)) (hf x), dist_self])
        right_inv := fun y ↦ dist_eq_zero.mp (by rw [← hdist (hf (g y)) (hg y), dist_self])
        isometry_toFun := Isometry.of_dist_eq fun x x' ↦ (hdist (hf x) (hf x')).symm }
    refine ⟨e, Set.ext fun ⟨x, y⟩ ↦ ?_⟩
    rw [mem_relGraph_iff]; change (x, y) ∈ R ↔ y = f x
    exact ⟨fun hxy ↦ dist_eq_zero.mp (by rw [← hdist hxy (hf x), dist_self]), fun hy ↦ hy ▸ hf x⟩
  · rintro ⟨e, rfl⟩
    refine ⟨isCorrespondence_relGraph_surjective e.surjective, ?_⟩
    rw [← nonpos_iff_eq_zero, Metric.edistortion_le_iff]
    rintro ⟨x, y⟩ (rfl : y = e x) ⟨x', y'⟩ (rfl : y' = e x')
    rw [e.dist_eq x x', edist_self]

/-- Metric spaces are isometric if and only if they admit a correspondence of zero distortion. -/
theorem isIsometric_iff_exists_correspondence_edistortion_zero {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] :
    IsIsometric X Y ↔ ∃ R ∈ correspondences X Y, Metric.edistortion R = 0 := by
  rw [isIsometric_iff]
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨R, hR, h0⟩ ↦
    let ⟨e, _⟩ := correspondence_edistortion_zero_iff_exists_isometryEquiv.mp ⟨hR, h0⟩; ⟨e⟩⟩
  have h :=
    (correspondence_edistortion_zero_iff_exists_isometryEquiv (R := relGraph e)).mpr ⟨e, rfl⟩
  exact ⟨relGraph e, h.1, h.2⟩

/-- The closure of any correspondence is a closed correspondence. -/
theorem closure_mem_closedCorrespondences {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {R : Set (X × Y)} (hR : R ∈ correspondences X Y) :
    closure R ∈ closedCorrespondences X Y :=
  ⟨⟨fun x ↦ let ⟨y, hxy⟩ := hR.1 x; ⟨y, subset_closure hxy⟩,
    fun y ↦ let ⟨x, hxy⟩ := hR.2 y; ⟨x, subset_closure hxy⟩⟩, isClosed_closure⟩

private lemma abs_dist_sub_four_point {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {x x₁ x' x₁' : X} {y y₁ y' y₁' : Y} {ε : ℝ}
    (hx : dist x x₁ < ε) (hy : dist y y₁ < ε) (hx' : dist x' x₁' < ε) (hy' : dist y' y₁' < ε) :
    |dist x x' - dist y y'| ≤ |dist x₁ x₁' - dist y₁ y₁'| + 4 * ε := by
  have hx_le : dist x x' ≤ dist x₁ x₁' + 2 * ε := by
    linarith [dist_triangle4 x x₁ x₁' x', dist_comm x' x₁']
  have hx_ge : dist x₁ x₁' - 2 * ε ≤ dist x x' := by
    linarith [dist_triangle4 x₁ x x' x₁', dist_comm x₁ x]
  have hy_le : dist y y' ≤ dist y₁ y₁' + 2 * ε := by
    linarith [dist_triangle4 y y₁ y₁' y', dist_comm y' y₁']
  have hy_ge : dist y₁ y₁' - 2 * ε ≤ dist y y' := by
    linarith [dist_triangle4 y₁ y y' y₁', dist_comm y₁ y]
  rw [abs_le]
  exact ⟨by linarith [le_abs_self (dist y₁ y₁' - dist x₁ x₁'),
      abs_sub_comm (dist x₁ x₁') (dist y₁ y₁')],
    by linarith [le_abs_self (dist x₁ x₁' - dist y₁ y₁')]⟩

/-- Taking the topological closure of a relation preserves its extended distortion. -/
@[simp] theorem edistortion_closure {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : Set (X × Y)) : Metric.edistortion (closure R) = Metric.edistortion R := by
  refine le_antisymm ?_ (Metric.edistortion_mono subset_closure)
  by_cases htop : Metric.edistortion R = ⊤
  · rw [htop]; exact le_top
  · rw [Metric.edistortion_le_iff]
    rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hδr : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
    let ε : ℝ := (δ : ℝ) / 4
    have hε : 0 < ε := by positivity
    obtain ⟨⟨x₁, y₁⟩, hp₁, hdist₁⟩ := Metric.mem_closure_iff.mp hp ε hε
    obtain ⟨⟨x₁', y₁'⟩, hq₁, hdist₁'⟩ := Metric.mem_closure_iff.mp hq ε hε
    rw [Prod.dist_eq, max_lt_iff] at hdist₁ hdist₁'
    have hstep := abs_dist_sub_four_point hdist₁.1 hdist₁.2 hdist₁'.1 hdist₁'.2
    have hpq₁ := Metric.abs_dist_sub_le_distortion htop hp₁ hq₁
    calc
      edist (dist x x') (dist y y') = ENNReal.ofReal |dist x x' - dist y y'| := by
        rw [edist_dist, Real.dist_eq]
      _ ≤ ENNReal.ofReal (Metric.distortion R + (δ : ℝ)) :=
        ENNReal.ofReal_le_ofReal (by dsimp only [ε] at hstep; linarith)
      _ = ENNReal.ofReal (Metric.distortion R) + ENNReal.ofReal (δ : ℝ) :=
        ENNReal.ofReal_add (Metric.distortion_nonneg R) hδr.le
      _ = Metric.edistortion R + δ := by
        rw [Metric.ofReal_distortion htop, ENNReal.ofReal_coe_nnreal]

/-- Realization of `ghEDist` via closed correspondences. -/
theorem ghEDist_eq_half_iInf_closedCorrespondences (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] :
    ghEDist X Y = (⨅ R ∈ closedCorrespondences X Y, Metric.edistortion R) / 2 := by
  rw [ghEDist_eq_half_iInf_edistortion]
  congr 1
  exact le_antisymm
    (le_iInf₂ fun R hR ↦ iInf₂_le R (closedCorrespondences_subset_correspondences hR))
    (le_iInf₂ fun R hR ↦
      iInf₂_le_of_le (closure R) (closure_mem_closedCorrespondences hR) (edistortion_closure R).le)

/-- For $\varepsilon > 0$, `Metric.thickening ε R` of a correspondence is a correspondence. -/
theorem thickening_mem_correspondences {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ε : ℝ} (hε : 0 < ε) {R : Set (X × Y)} (hR : R ∈ correspondences X Y) :
    Metric.thickening ε R ∈ correspondences X Y := by
  have hsub : R ⊆ Metric.thickening ε R := Metric.self_subset_thickening hε R
  exact ⟨fun x ↦ let ⟨y, hxy⟩ := hR.1 x; ⟨y, hsub hxy⟩,
    fun y ↦ let ⟨x, hxy⟩ := hR.2 y; ⟨x, hsub hxy⟩⟩

private lemma edistortion_thickening_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {R : Set (X × Y)} (htop : Metric.edistortion R ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    Metric.edistortion (Metric.thickening ε R) ≤
      Metric.edistortion R + ENNReal.ofReal (4 * ε) := by
  rw [Metric.edistortion_le_iff]
  rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq
  obtain ⟨⟨x₁, y₁⟩, hp₁, hdist₁⟩ := Metric.mem_thickening_iff.mp hp
  obtain ⟨⟨x₁', y₁'⟩, hq₁, hdist₁'⟩ := Metric.mem_thickening_iff.mp hq
  rw [Prod.dist_eq, max_lt_iff] at hdist₁ hdist₁'
  have hstep := abs_dist_sub_four_point hdist₁.1 hdist₁.2 hdist₁'.1 hdist₁'.2
  have hpq₁ := Metric.abs_dist_sub_le_distortion htop hp₁ hq₁
  calc
    edist (dist x x') (dist y y') = ENNReal.ofReal |dist x x' - dist y y'| := by
      rw [edist_dist, Real.dist_eq]
    _ ≤ ENNReal.ofReal (Metric.distortion R + 4 * ε) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal (Metric.distortion R) + ENNReal.ofReal (4 * ε) :=
      ENNReal.ofReal_add (Metric.distortion_nonneg R) (by positivity)
    _ = Metric.edistortion R + ENNReal.ofReal (4 * ε) := by rw [Metric.ofReal_distortion htop]

/-- Extended distortion equals the infimum of the distortions of open $\varepsilon$-thickenings. -/
theorem edistortion_eq_iInf_thickening {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : Set (X × Y)) :
    Metric.edistortion R = ⨅ (ε : ℝ) (_ : 0 < ε), Metric.edistortion (Metric.thickening ε R) := by
  refine le_antisymm (le_iInf₂ fun ε hε ↦ Metric.edistortion_mono
    (Metric.self_subset_thickening hε R)) ?_
  by_cases htop : Metric.edistortion R = ⊤
  · rw [htop]; exact le_top
  · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    let ε : ℝ := (δ : ℝ) / 4
    have hε : 0 < ε := div_pos (NNReal.coe_pos.mpr hδ) (by norm_num)
    calc
      (⨅ (t : ℝ) (_ : 0 < t), Metric.edistortion (Metric.thickening t R))
        ≤ Metric.edistortion (Metric.thickening ε R) := iInf₂_le ε hε
      _ ≤ Metric.edistortion R + ENNReal.ofReal (4 * ε) := edistortion_thickening_le htop hε
      _ = Metric.edistortion R + δ := by
        have h4 : 4 * ε = (δ : ℝ) := by dsimp only [ε]; ring
        rw [h4, ENNReal.ofReal_coe_nnreal]

/-- As $\varepsilon \to 0^+$, `Metric.edistortion (Metric.thickening ε R)` tends to
`Metric.edistortion R`. -/
theorem tendsto_edistortion_thickening {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : Set (X × Y)) :
    Filter.Tendsto (fun ε : ℝ ↦ Metric.edistortion (Metric.thickening ε R))
      (𝓝[>] 0) (𝓝 (Metric.edistortion R)) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ha.trans_le (Metric.edistortion_mono (Metric.self_subset_thickening hε R))
  · have hb' : (⨅ (ε : ℝ) (_ : 0 < ε), Metric.edistortion (Metric.thickening ε R)) < b := by
      rwa [← edistortion_eq_iInf_thickening R]
    obtain ⟨ε₀, hb'⟩ := iInf_lt_iff.mp hb'
    obtain ⟨hε₀, hlt⟩ := iInf_lt_iff.mp hb'
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    exact (Metric.edistortion_mono (Metric.thickening_mono hε.2.le R)).trans_lt hlt

end RelationsAndCorrespondences

section SetValuedMaps

/-- Pointwise continuity of a set-valued map $f : X \to \mathrm{Set}\,Y$ at $x \in X$. -/
def IsContinuousSetValuedAt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Set Y) (x : X) : Prop :=
  UpperHemicontinuousAt f x ∧ LowerHemicontinuousAt f x

/-- Equational unfolding of `IsContinuousSetValuedAt`. -/
theorem isContinuousSetValuedAt_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Set Y) (x : X) :
    IsContinuousSetValuedAt f x = (UpperHemicontinuousAt f x ∧ LowerHemicontinuousAt f x) := rfl

/-- Logical characterization of `IsContinuousSetValuedAt`. -/
@[simp, grind =] theorem isContinuousSetValuedAt_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Set Y} {x : X} :
    IsContinuousSetValuedAt f x ↔ UpperHemicontinuousAt f x ∧ LowerHemicontinuousAt f x := Iff.rfl

/-- Global continuity of a set-valued map $f : X \to \mathrm{Set}\,Y$. -/
def IsContinuousSetValued {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Set Y) : Prop :=
  UpperHemicontinuous f ∧ LowerHemicontinuous f

/-- Equational unfolding of `IsContinuousSetValued`. -/
theorem isContinuousSetValued_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Set Y) :
    IsContinuousSetValued f = (UpperHemicontinuous f ∧ LowerHemicontinuous f) := rfl

/-- Logical characterization of `IsContinuousSetValued`. -/
@[simp, grind =] theorem isContinuousSetValued_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Set Y} :
    IsContinuousSetValued f ↔ UpperHemicontinuous f ∧ LowerHemicontinuous f := Iff.rfl

/-- Global set-valued continuity holds iff pointwise set-valued continuity holds everywhere. -/
theorem isContinuousSetValued_iff_forall_at {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Set Y} : IsContinuousSetValued f ↔ ∀ x : X, IsContinuousSetValuedAt f x := by
  simp [isContinuousSetValued_iff, isContinuousSetValuedAt_iff, upperHemicontinuous_iff,
    lowerHemicontinuous_iff, forall_and]

/-- Composition $(g \circ f)(x) = \bigcup_{y \in f(x)} g(y)$ of set-valued maps. -/
def setValuedComp {X Y Z : Type*} (g : Y → Set Z) (f : X → Set Y) (x : X) : Set Z :=
  ⋃ y ∈ f x, g y

/-- Equational unfolding of `setValuedComp`. -/
theorem setValuedComp_def {X Y Z : Type*} (g : Y → Set Z) (f : X → Set Y) (x : X) :
    setValuedComp g f x = ⋃ y ∈ f x, g y := rfl

/-- Membership characterization for `setValuedComp`. -/
@[simp, grind =] theorem mem_setValuedComp_iff {X Y Z : Type*}
    {g : Y → Set Z} {f : X → Set Y} {x : X} {z : Z} :
    z ∈ setValuedComp g f x ↔ ∃ y ∈ f x, z ∈ g y := by simp [setValuedComp_def]

/-- Compatibility between relational composition and set-valued composition. -/
theorem relMap_relComp {X Y Z : Type*} (τ : Set (Y × Z)) (σ : Set (X × Y)) :
    relMap (relComp τ σ) = setValuedComp (relMap τ) (relMap σ) := by
  ext x z; simp [mem_relMap_iff, mem_relComp_iff, mem_setValuedComp_iff]

/-- Pointwise upper hemicontinuity of $x' \mapsto \{f(x')\}$ coincides with `ContinuousAt f x`. -/
theorem upperHemicontinuousAt_singleton_iff_continuousAt {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {x : X} :
    UpperHemicontinuousAt (fun x' ↦ ({f x'} : Set Y)) x ↔ ContinuousAt f x :=
  upperHemicontinuousAt_singleton_iff

/-- Pointwise lower hemicontinuity of $x' \mapsto \{f(x')\}$ coincides with `ContinuousAt f x`. -/
theorem lowerHemicontinuousAt_singleton_iff_continuousAt {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {x : X} :
    LowerHemicontinuousAt (fun x' ↦ ({f x'} : Set Y)) x ↔ ContinuousAt f x :=
  lowerHemicontinuousAt_singleton_iff

/-- Pointwise set-valued continuity of $x' \mapsto \{f(x')\}$ coincides with `ContinuousAt f x`. -/
theorem isContinuousSetValuedAt_singleton_iff_continuousAt {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {x : X} :
    IsContinuousSetValuedAt (fun x' ↦ ({f x'} : Set Y)) x ↔ ContinuousAt f x := by
  simp [isContinuousSetValuedAt_iff]

/-- Global upper hemicontinuity of $x \mapsto \{f(x)\}$ coincides with `Continuous f`. -/
theorem upperHemicontinuous_singleton_iff_continuous {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} :
    UpperHemicontinuous (fun x ↦ ({f x} : Set Y)) ↔ Continuous f :=
  upperHemicontinuous_singleton_iff

/-- Global lower hemicontinuity of $x \mapsto \{f(x)\}$ coincides with `Continuous f`. -/
theorem lowerHemicontinuous_singleton_iff_continuous {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} :
    LowerHemicontinuous (fun x ↦ ({f x} : Set Y)) ↔ Continuous f :=
  lowerHemicontinuous_singleton_iff

/-- Global set-valued continuity of $x \mapsto \{f(x)\}$ coincides with `Continuous f`. -/
theorem isContinuousSetValued_singleton_iff_continuous {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} :
    IsContinuousSetValued (fun x ↦ ({f x} : Set Y)) ↔ Continuous f := by
  simp [isContinuousSetValued_iff]

/-- The singleton identity map $x \mapsto \{x\}$ is continuous as a set-valued map. -/
theorem isContinuousSetValued_singleton_id (X : Type*) [TopologicalSpace X] :
    IsContinuousSetValued (fun x : X ↦ ({x} : Set X)) :=
  isContinuousSetValued_singleton_iff_continuous.mpr continuous_id

/-- Composition of upper hemicontinuous set-valued maps is upper hemicontinuous. -/
theorem UpperHemicontinuous.setValuedComp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {g : Y → Set Z} {f : X → Set Y}
    (hg : UpperHemicontinuous g) (hf : UpperHemicontinuous f) :
    UpperHemicontinuous (Papers.arxiv_2603_26428.setValuedComp g f) := by
  rw [upperHemicontinuous_iff_isOpen_preimage_Iic] at hg hf ⊢
  intro u hu
  have hpre : Papers.arxiv_2603_26428.setValuedComp g f ⁻¹' Set.Iic u =
      f ⁻¹' Set.Iic (g ⁻¹' Set.Iic u) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.subset_def, mem_setValuedComp_iff]
    exact ⟨fun h y hy z hz ↦ h z ⟨y, hy, hz⟩, fun h z ⟨y, hy, hz⟩ ↦ h y hy z hz⟩
  rw [hpre]; exact hf _ (hg u hu)

/-- Composition of lower hemicontinuous set-valued maps is lower hemicontinuous. -/
theorem LowerHemicontinuous.setValuedComp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {g : Y → Set Z} {f : X → Set Y}
    (hg : LowerHemicontinuous g) (hf : LowerHemicontinuous f) :
    LowerHemicontinuous (Papers.arxiv_2603_26428.setValuedComp g f) := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty] at hg hf ⊢
  intro u hu
  have hset : {x : X | (Papers.arxiv_2603_26428.setValuedComp g f x ∩ u).Nonempty} =
      {x : X | (f x ∩ {y : Y | (g y ∩ u).Nonempty}).Nonempty} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff, mem_setValuedComp_iff]
    exact ⟨fun ⟨z, ⟨y, hyf, hzg⟩, hzu⟩ ↦ ⟨y, hyf, z, hzg, hzu⟩,
      fun ⟨y, hyf, z, hzg, hzu⟩ ↦ ⟨z, ⟨y, hyf, hzg⟩, hzu⟩⟩
  rw [hset]; exact hf {y : Y | (g y ∩ u).Nonempty} (hg u hu)

/-- Composition of continuous set-valued maps is continuous. -/
theorem IsContinuousSetValued.setValuedComp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {g : Y → Set Z} {f : X → Set Y}
    (hg : IsContinuousSetValued g) (hf : IsContinuousSetValued f) :
    IsContinuousSetValued (Papers.arxiv_2603_26428.setValuedComp g f) :=
  ⟨UpperHemicontinuous.setValuedComp hg.1 hf.1, LowerHemicontinuous.setValuedComp hg.2 hf.2⟩

/-- Upper hemicontinuity of `Z.domRestrict f` coincides with `UpperHemicontinuousOn f Z`. -/
theorem upperHemicontinuous_restrict_iff_on {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Set Y} {Z : Set X} :
    UpperHemicontinuous (Z.domRestrict f) ↔ UpperHemicontinuousOn f Z :=
  upperHemicontinuousOn_iff_restrict

/-- Lower hemicontinuity of `Z.domRestrict f` coincides with `LowerHemicontinuousOn f Z`. -/
theorem lowerHemicontinuous_restrict_iff_on {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Set Y} {Z : Set X} :
    LowerHemicontinuous (Z.domRestrict f) ↔ LowerHemicontinuousOn f Z :=
  lowerHemicontinuous_restrict_iff

/-- Domain restriction of an upper hemicontinuous set-valued map to $Z \subseteq X$. -/
theorem UpperHemicontinuous.restrict_domain {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Set Y} (hf : UpperHemicontinuous f)
    (Z : Set X) : UpperHemicontinuous (Z.domRestrict f) := hf.comp continuous_subtype_val

/-- Domain restriction of a lower hemicontinuous set-valued map to $Z \subseteq X$. -/
theorem LowerHemicontinuous.restrict_domain {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Set Y} (hf : LowerHemicontinuous f)
    (Z : Set X) : LowerHemicontinuous (Z.domRestrict f) := hf.comp continuous_subtype_val

/-- Domain restriction of a continuous set-valued map to $Z \subseteq X$. -/
theorem IsContinuousSetValued.restrict_domain {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Set Y} (hf : IsContinuousSetValued f)
    (Z : Set X) : IsContinuousSetValued (Z.domRestrict f) :=
  ⟨UpperHemicontinuous.restrict_domain hf.1 Z, LowerHemicontinuous.restrict_domain hf.2 Z⟩

private lemma isContinuousSetValued_pair_const {X : Type*} [TopologicalSpace X] (c : X) :
    IsContinuousSetValued (fun x : X ↦ ({c} : Set X) ∪ {x}) := by
  refine ⟨continuous_const.upperHemicontinuous.union continuous_id.upperHemicontinuous,
    lowerHemicontinuous_iff.mpr fun x ↦ lowerHemicontinuousAt_iff.mpr fun u hu ⟨y, hyf, hyu⟩ ↦ ?_⟩
  rcases hyf with hyc | hyx
  · rw [Set.mem_singleton_iff.mp hyc] at hyu
    exact Filter.Eventually.of_forall fun _ ↦ ⟨c, Or.inl rfl, hyu⟩
  · rw [Set.mem_singleton_iff.mp hyx] at hyu
    filter_upwards [hu.mem_nhds hyu] with x' hx' using ⟨x', Or.inr rfl, hx'⟩

/-- Counterexample on $X = Y = [0, 1]$ showing that literal codomain intersection $Z \subseteq Y$
with $Z = [0, 1)$ fails to preserve upper hemicontinuity for $f(x) = \{0, x\}$, both into $Y$ and
into the subspace $Z$, despite $(f(x) \cap Z) \neq \emptyset$ for all $x \in X$. -/
theorem exists_continuousSetValued_codomain_inter_not_upperHemicontinuous :
    ∃ (Z : Set (Set.Icc (0 : ℝ) 1)) (f : Set.Icc (0 : ℝ) 1 → Set (Set.Icc (0 : ℝ) 1)),
      Z.Nonempty ∧ IsContinuousSetValued f ∧
      (∀ x, (f x).Nonempty) ∧ (∀ x, (f x ∩ Z).Nonempty) ∧
      ¬ UpperHemicontinuous (fun x ↦ f x ∩ Z) ∧
      ¬ UpperHemicontinuous (fun x ↦ (Subtype.val : Z → Set.Icc (0 : ℝ) 1) ⁻¹' f x) := by
  let p₀ : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let p₁ : Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  let Z : Set (Set.Icc (0 : ℝ) 1) := {y | (y : ℝ) < 1}
  let f : Set.Icc (0 : ℝ) 1 → Set (Set.Icc (0 : ℝ) 1) := fun x ↦ {p₀} ∪ {x}
  have hp₀Z : p₀ ∈ Z := by change (0 : ℝ) < 1; exact zero_lt_one
  have hp₁Z : p₁ ∉ Z := by change ¬ ((1 : ℝ) < 1); exact lt_irrefl 1
  have hpoint : ∀ ε : ℝ, 0 < ε →
      ∃ x' : Set.Icc (0 : ℝ) 1, dist x' p₁ < ε ∧ (x' : ℝ) < 1 ∧ 1 / 2 ≤ (x' : ℝ) := fun ε hε ↦ by
    let r : ℝ := max (1 / 2 : ℝ) (1 - ε / 2)
    have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
    refine ⟨⟨r, ⟨le_trans (by norm_num) (le_max_left _ _), hr1.le⟩⟩, ?_, hr1, le_max_left _ _⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    change |r - 1| < ε
    rw [abs_of_neg (by linarith)]
    linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 2)]
  refine ⟨Z, f, ⟨p₀, hp₀Z⟩, isContinuousSetValued_pair_const p₀, fun _ ↦ ⟨p₀, Or.inl rfl⟩,
    fun _ ↦ ⟨p₀, Or.inl rfl, hp₀Z⟩, fun hU ↦ ?_, fun hUZ ↦ ?_⟩
  · let u : Set (Set.Icc (0 : ℝ) 1) := {y | (y : ℝ) < 1 / 2}
    have hsub : f p₁ ∩ Z ⊆ u := by
      rintro y ⟨rfl | rfl, hyZ⟩; · change (0 : ℝ) < 1 / 2; norm_num
      · exact (hp₁Z hyZ).elim
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
      ((upperHemicontinuous_iff_forall_isOpen.mp hU) p₁ u
        (isOpen_Iio.preimage continuous_subtype_val) hsub)
    obtain ⟨x', hdist, hx'Z, hge⟩ := hpoint ε hε
    have hx'u : (x' : ℝ) < 1 / 2 := hball hdist ⟨Or.inr rfl, hx'Z⟩
    linarith
  · let uZ : Set Z := {z : Z | ((z : Set.Icc (0 : ℝ) 1) : ℝ) < 1 / 2}
    have hsub : (Subtype.val : Z → Set.Icc (0 : ℝ) 1) ⁻¹' f p₁ ⊆ uZ := by
      rintro ⟨y, hyZ⟩ (rfl | rfl); · change (0 : ℝ) < 1 / 2; norm_num
      · exact (hp₁Z hyZ).elim
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
      ((upperHemicontinuous_iff_forall_isOpen.mp hUZ) p₁ uZ
        (isOpen_Iio.preimage (continuous_subtype_val.comp continuous_subtype_val)) hsub)
    obtain ⟨x', hdist, hx'Z, hge⟩ := hpoint ε hε
    have hx'u : (⟨x', hx'Z⟩ : Z) ∈ uZ := hball hdist (Or.inr rfl)
    change (x' : ℝ) < 1 / 2 at hx'u; linarith

/-- Counterexample on $X = Y = [0, 1]$ showing that literal codomain intersection $Z \subseteq Y$
with $Z = \{0, 1\}$ fails to preserve lower hemicontinuity for $f(x) = \{x, 1\}$, both into $Y$ and
into the subspace $Z$, despite $(f(x) \cap Z) \neq \emptyset$ for all $x \in X$. -/
theorem exists_continuousSetValued_codomain_inter_not_lowerHemicontinuous :
    ∃ (Z : Set (Set.Icc (0 : ℝ) 1)) (f : Set.Icc (0 : ℝ) 1 → Set (Set.Icc (0 : ℝ) 1)),
      Z.Nonempty ∧ IsContinuousSetValued f ∧
      (∀ x, (f x).Nonempty) ∧ (∀ x, (f x ∩ Z).Nonempty) ∧
      ¬ LowerHemicontinuous (fun x ↦ f x ∩ Z) ∧
      ¬ LowerHemicontinuous (fun x ↦ (Subtype.val : Z → Set.Icc (0 : ℝ) 1) ⁻¹' f x) := by
  let p₀ : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let p₁ : Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  let Z : Set (Set.Icc (0 : ℝ) 1) := {p₀, p₁}
  let f : Set.Icc (0 : ℝ) 1 → Set (Set.Icc (0 : ℝ) 1) := fun x ↦ {p₁} ∪ {x}
  have hp₀Z : p₀ ∈ Z := Or.inl rfl
  have hp₁Z : p₁ ∈ Z := Or.inr rfl
  have hpoint : ∀ ε : ℝ, 0 < ε →
      ∃ x' : Set.Icc (0 : ℝ) 1, dist x' p₀ < ε ∧ 0 < (x' : ℝ) := fun ε hε ↦ by
    let r : ℝ := min (1 / 2 : ℝ) (ε / 2)
    have hr : 0 < r := lt_min (by norm_num) (by positivity)
    refine ⟨⟨r, ⟨hr.le, le_trans (min_le_left _ _) (by norm_num)⟩⟩, ?_, hr⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    change |r - 0| < ε
    rw [sub_zero, abs_of_pos hr]
    linarith [min_le_right (1 / 2 : ℝ) (ε / 2)]
  refine ⟨Z, f, ⟨p₁, hp₁Z⟩, isContinuousSetValued_pair_const p₁, fun _ ↦ ⟨p₁, Or.inl rfl⟩,
    fun _ ↦ ⟨p₁, Or.inl rfl, hp₁Z⟩, fun hL ↦ ?_, fun hLZ ↦ ?_⟩
  · let u : Set (Set.Icc (0 : ℝ) 1) := {y | (y : ℝ) < 1 / 2}
    have hmeet : ((f p₀ ∩ Z) ∩ u).Nonempty :=
      ⟨p₀, ⟨Or.inr rfl, hp₀Z⟩, by change (0 : ℝ) < 1 / 2; norm_num⟩
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
      ((lowerHemicontinuousAt_iff.mp (hL p₀)) u (isOpen_Iio.preimage continuous_subtype_val) hmeet)
    obtain ⟨x', hdist, hx'pos⟩ := hpoint ε hε
    obtain ⟨y, ⟨hyf, rfl | rfl⟩, hyu⟩ := hball hdist
    · rcases hyf with hp01 | hxp
      · exact absurd (congrArg Subtype.val (Set.mem_singleton_iff.mp hp01)) (by norm_num)
      · linarith [congrArg Subtype.val (Set.mem_singleton_iff.mp hxp)]
    · change (1 : ℝ) < 1 / 2 at hyu; norm_num at hyu
  · let uZ : Set Z := {z : Z | ((z : Set.Icc (0 : ℝ) 1) : ℝ) < 1 / 2}
    have hmeet : (((Subtype.val : Z → Set.Icc (0 : ℝ) 1) ⁻¹' f p₀) ∩ uZ).Nonempty :=
      ⟨⟨p₀, hp₀Z⟩, Or.inr rfl, by change (0 : ℝ) < 1 / 2; norm_num⟩
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
      ((lowerHemicontinuousAt_iff.mp (hLZ p₀)) uZ
        (isOpen_Iio.preimage (continuous_subtype_val.comp continuous_subtype_val)) hmeet)
    obtain ⟨x', hdist, hx'pos⟩ := hpoint ε hε
    obtain ⟨⟨y, rfl | rfl⟩, hyf, hyu⟩ := hball hdist
    · rcases hyf with hp01 | hxp
      · exact absurd (congrArg Subtype.val (Set.mem_singleton_iff.mp hp01)) (by norm_num)
      · linarith [congrArg Subtype.val (Set.mem_singleton_iff.mp hxp)]
    · change (1 : ℝ) < 1 / 2 at hyu; norm_num at hyu

end SetValuedMaps

section ModifiedGHDistances

/-- Family $\mathcal{R}_{\mathrm{us}}(X, Y)$ of correspondences with $R$ and $R^{-1}$ upper
hemicontinuous. -/
def usCorrespondences (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    Set (Set (X × Y)) :=
  {R | Metric.IsCorrespondence R ∧ UpperHemicontinuous (relMap R) ∧
    UpperHemicontinuous (relMap (relInv R))}

/-- Equational unfolding of `usCorrespondences`. -/
theorem usCorrespondences_def (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    usCorrespondences X Y = {R | Metric.IsCorrespondence R ∧ UpperHemicontinuous (relMap R) ∧
      UpperHemicontinuous (relMap (relInv R))} := rfl

/-- Membership characterization for `usCorrespondences`. -/
@[simp, grind =] theorem mem_usCorrespondences_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {R : Set (X × Y)} :
    R ∈ usCorrespondences X Y ↔ Metric.IsCorrespondence R ∧
      UpperHemicontinuous (relMap R) ∧ UpperHemicontinuous (relMap (relInv R)) := Iff.rfl

/-- Family $\mathcal{R}_{\mathrm{ls}}(X, Y)$ of correspondences with $R$ and $R^{-1}$ lower
hemicontinuous. -/
def lsCorrespondences (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    Set (Set (X × Y)) :=
  {R | Metric.IsCorrespondence R ∧ LowerHemicontinuous (relMap R) ∧
    LowerHemicontinuous (relMap (relInv R))}

/-- Equational unfolding of `lsCorrespondences`. -/
theorem lsCorrespondences_def (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    lsCorrespondences X Y = {R | Metric.IsCorrespondence R ∧ LowerHemicontinuous (relMap R) ∧
      LowerHemicontinuous (relMap (relInv R))} := rfl

/-- Membership characterization for `lsCorrespondences`. -/
@[simp, grind =] theorem mem_lsCorrespondences_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {R : Set (X × Y)} :
    R ∈ lsCorrespondences X Y ↔ Metric.IsCorrespondence R ∧
      LowerHemicontinuous (relMap R) ∧ LowerHemicontinuous (relMap (relInv R)) := Iff.rfl

/-- Family $\mathcal{R}_{\mathrm{rc}}(X, Y)$ of correspondences with $R$ and $R^{-1}$ continuous. -/
def rcCorrespondences (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    Set (Set (X × Y)) :=
  {R | Metric.IsCorrespondence R ∧ IsContinuousSetValued (relMap R) ∧
    IsContinuousSetValued (relMap (relInv R))}

/-- Equational unfolding of `rcCorrespondences`. -/
theorem rcCorrespondences_def (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    rcCorrespondences X Y = {R | Metric.IsCorrespondence R ∧ IsContinuousSetValued (relMap R) ∧
      IsContinuousSetValued (relMap (relInv R))} := rfl

/-- Membership characterization for `rcCorrespondences`. -/
@[simp, grind =] theorem mem_rcCorrespondences_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {R : Set (X × Y)} :
    R ∈ rcCorrespondences X Y ↔ Metric.IsCorrespondence R ∧
      IsContinuousSetValued (relMap R) ∧ IsContinuousSetValued (relMap (relInv R)) := Iff.rfl

/-- Enumeration of the four Gromov–Hausdorff correspondence and distance variants. -/
inductive GHVariant
  | classical | upperSemicontinuous | lowerSemicontinuous | continuous
  deriving DecidableEq, Repr

/-- Unified correspondence family $\mathcal{R}_{\mathrm{gen}}(X, Y)$ indexed by `GHVariant`. -/
def genCorrespondences (v : GHVariant) (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    Set (Set (X × Y)) :=
  match v with
  | .classical => correspondences X Y | .upperSemicontinuous => usCorrespondences X Y
  | .lowerSemicontinuous => lsCorrespondences X Y | .continuous => rcCorrespondences X Y

/-- Equational unfolding of `genCorrespondences`. -/
theorem genCorrespondences_def (v : GHVariant) (X Y : Type*)
    [TopologicalSpace X] [TopologicalSpace Y] :
    genCorrespondences v X Y = match v with
      | .classical => correspondences X Y | .upperSemicontinuous => usCorrespondences X Y
      | .lowerSemicontinuous => lsCorrespondences X Y | .continuous => rcCorrespondences X Y := rfl

/-- `genCorrespondences` for `.classical` equals `correspondences`. -/
@[simp] theorem genCorrespondences_classical (X Y : Type*)
    [TopologicalSpace X] [TopologicalSpace Y] :
    genCorrespondences .classical X Y = correspondences X Y := rfl

/-- `genCorrespondences` for `.upperSemicontinuous` equals `usCorrespondences`. -/
@[simp] theorem genCorrespondences_upperSemicontinuous (X Y : Type*)
    [TopologicalSpace X] [TopologicalSpace Y] :
    genCorrespondences .upperSemicontinuous X Y = usCorrespondences X Y := rfl

/-- `genCorrespondences` for `.lowerSemicontinuous` equals `lsCorrespondences`. -/
@[simp] theorem genCorrespondences_lowerSemicontinuous (X Y : Type*)
    [TopologicalSpace X] [TopologicalSpace Y] :
    genCorrespondences .lowerSemicontinuous X Y = lsCorrespondences X Y := rfl

/-- `genCorrespondences` for `.continuous` equals `rcCorrespondences`. -/
@[simp] theorem genCorrespondences_continuous (X Y : Type*)
    [TopologicalSpace X] [TopologicalSpace Y] :
    genCorrespondences .continuous X Y = rcCorrespondences X Y := rfl

/-- Inclusion $\mathcal{R}_{\mathrm{us}}(X, Y) \cup \mathcal{R}_{\mathrm{ls}}(X, Y) \subseteq
\mathcal{R}(X, Y)$. -/
theorem usCorrespondences_union_lsCorrespondences_subset {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] :
    usCorrespondences X Y ∪ lsCorrespondences X Y ⊆ correspondences X Y := by
  rintro R (hR | hR) <;> exact hR.1

/-- Inclusion $\mathcal{R}_{\mathrm{us}}(X, Y) \cap \mathcal{R}_{\mathrm{ls}}(X, Y) \subseteq
\mathcal{R}_{\mathrm{us}}(X, Y) \cup \mathcal{R}_{\mathrm{ls}}(X, Y)$. -/
theorem usCorrespondences_inter_lsCorrespondences_subset_union {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] :
    usCorrespondences X Y ∩ lsCorrespondences X Y ⊆
      usCorrespondences X Y ∪ lsCorrespondences X Y := fun _ h ↦ Or.inl h.1

/-- Identity $\mathcal{R}_{\mathrm{us}}(X, Y) \cap \mathcal{R}_{\mathrm{ls}}(X, Y) =
\mathcal{R}_{\mathrm{rc}}(X, Y)$. -/
theorem usCorrespondences_inter_lsCorrespondences_eq_rcCorrespondences {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] :
    usCorrespondences X Y ∩ lsCorrespondences X Y = rcCorrespondences X Y := by
  ext R; simp only [Set.mem_inter_iff, mem_usCorrespondences_iff, mem_lsCorrespondences_iff,
    mem_rcCorrespondences_iff, isContinuousSetValued_iff]; tauto

/-- Inclusion $\mathcal{R}_{\mathrm{rc}}(X, Y) \subseteq \mathcal{R}_{\mathrm{gen}}(X, Y)$. -/
theorem rcCorrespondences_subset_genCorrespondences (v : GHVariant) {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] :
    rcCorrespondences X Y ⊆ genCorrespondences v X Y := by
  rintro R ⟨hcorr, ⟨hu₁, hl₁⟩, ⟨hu₂, hl₂⟩⟩
  cases v <;> first | exact hcorr | exact ⟨hcorr, hu₁, hu₂⟩ | exact ⟨hcorr, hl₁, hl₂⟩ |
    exact ⟨hcorr, ⟨hu₁, hl₁⟩, ⟨hu₂, hl₂⟩⟩

/-- Inclusion $\mathcal{R}_{\mathrm{gen}}(X, Y) \subseteq \mathcal{R}(X, Y)$. -/
theorem genCorrespondences_subset_correspondences (v : GHVariant) {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] :
    genCorrespondences v X Y ⊆ correspondences X Y := fun _ hR ↦ by
  cases v <;> first | exact hR | exact hR.1

/-- On nonempty spaces, `Set.univ` belongs to $\mathcal{R}_{\mathrm{rc}}(X, Y)$. -/
theorem univ_mem_rcCorrespondences (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] [Nonempty Y] : (Set.univ : Set (X × Y)) ∈ rcCorrespondences X Y := by
  have hcorr : Metric.IsCorrespondence (Set.univ : Set (X × Y)) :=
    ⟨fun _ ↦ ⟨Classical.arbitrary Y, trivial⟩, fun _ ↦ ⟨Classical.arbitrary X, trivial⟩⟩
  have hmap₁ : relMap (Set.univ : Set (X × Y)) = fun _ : X ↦ (Set.univ : Set Y) := rfl
  have hmap₂ : relMap (relInv (Set.univ : Set (X × Y))) = fun _ : Y ↦ (Set.univ : Set X) := rfl
  rw [mem_rcCorrespondences_iff, hmap₁, hmap₂]
  exact ⟨hcorr, ⟨UpperHemicontinuous.const, LowerHemicontinuous.const⟩,
    ⟨UpperHemicontinuous.const, LowerHemicontinuous.const⟩⟩

/-- On nonempty spaces, `Set.univ` belongs to $\mathcal{R}_{\mathrm{gen}}(X, Y)$. -/
theorem univ_mem_genCorrespondences (v : GHVariant) (X Y : Type*)
    [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (Set.univ : Set (X × Y)) ∈ genCorrespondences v X Y :=
  rcCorrespondences_subset_genCorrespondences v (univ_mem_rcCorrespondences X Y)

/-- Each correspondence family $\mathcal{R}_{\mathrm{gen}}(X, Y)$ is nonempty on nonempty spaces. -/
theorem genCorrespondences_nonempty (v : GHVariant) (X Y : Type*)
    [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (genCorrespondences v X Y).Nonempty := ⟨Set.univ, univ_mem_genCorrespondences v X Y⟩

/-- The graph of a homeomorphism $\nu : X \simeq_t Y$ lies in the intersection of all four
correspondence families. -/
theorem relGraph_homeomorph_mem_inter {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (ν : X ≃ₜ Y) : relGraph ν ∈ correspondences X Y ∩ usCorrespondences X Y ∩
      lsCorrespondences X Y ∩ rcCorrespondences X Y := by
  have hcorr : Metric.IsCorrespondence (relGraph ν) :=
    isCorrespondence_relGraph_surjective ν.surjective
  have hmap : relMap (relGraph ν) = fun x : X ↦ ({ν x} : Set Y) := by ext x y; simp
  have hinv : relMap (relInv (relGraph ν)) = fun y : Y ↦ ({ν.symm y} : Set X) := by
    ext y x; simp only [mem_relMap_iff, mem_relInv_iff, mem_relGraph_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ν.toEquiv.eq_symm_apply.mpr h.symm, fun h ↦ (ν.toEquiv.eq_symm_apply.mp h).symm⟩
  have hcont₁ : IsContinuousSetValued (relMap (relGraph ν)) :=
    hmap ▸ isContinuousSetValued_singleton_iff_continuous.mpr ν.continuous
  have hcont₂ : IsContinuousSetValued (relMap (relInv (relGraph ν))) :=
    hinv ▸ isContinuousSetValued_singleton_iff_continuous.mpr ν.continuous_symm
  exact ⟨⟨⟨hcorr, ⟨hcorr, hcont₁.1, hcont₂.1⟩⟩, ⟨hcorr, hcont₁.2, hcont₂.2⟩⟩,
    ⟨hcorr, hcont₁, hcont₂⟩⟩

/-- The graph of a homeomorphism $\nu : X \simeq_t Y$ belongs to `genCorrespondences v X Y`. -/
theorem relGraph_homeomorph_mem_genCorrespondences (v : GHVariant) {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (ν : X ≃ₜ Y) :
    relGraph ν ∈ genCorrespondences v X Y :=
  rcCorrespondences_subset_genCorrespondences v (relGraph_homeomorph_mem_inter ν).2

/-- The graph of an isometric equivalence $e : X \simeq_i Y$ lies in `genCorrespondences v X Y`. -/
theorem relGraph_isometryEquiv_mem_genCorrespondences (v : GHVariant) {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] (e : X ≃ᵢ Y) : relGraph e ∈ genCorrespondences v X Y :=
  relGraph_homeomorph_mem_genCorrespondences v e.toHomeomorph

/-- Closure of `genCorrespondences v` under relational composition `relComp`. -/
theorem relComp_mem_genCorrespondences {v : GHVariant} {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {S : Set (Y × Z)} {R : Set (X × Y)}
    (hS : S ∈ genCorrespondences v Y Z) (hR : R ∈ genCorrespondences v X Y) :
    relComp S R ∈ genCorrespondences v X Z := by
  cases v with
  | classical => exact hR.comp hS
  | upperSemicontinuous =>
    exact ⟨hR.1.comp hS.1, relMap_relComp S R ▸ UpperHemicontinuous.setValuedComp hS.2.1 hR.2.1,
      by rw [relInv_relComp, relMap_relComp]; exact UpperHemicontinuous.setValuedComp hR.2.2 hS.2.2⟩
  | lowerSemicontinuous =>
    exact ⟨hR.1.comp hS.1, relMap_relComp S R ▸ LowerHemicontinuous.setValuedComp hS.2.1 hR.2.1,
      by rw [relInv_relComp, relMap_relComp]; exact LowerHemicontinuous.setValuedComp hR.2.2 hS.2.2⟩
  | continuous =>
    exact ⟨hR.1.comp hS.1, relMap_relComp S R ▸ IsContinuousSetValued.setValuedComp hS.2.1 hR.2.1,
      (relInv_relComp S R).symm ▸ (relMap_relComp (relInv R) (relInv S)).symm ▸
        IsContinuousSetValued.setValuedComp hR.2.2 hS.2.2⟩

/-- Symmetry of `genCorrespondences v` under relational inversion `relInv`. -/
@[simp] theorem relInv_mem_genCorrespondences_iff {v : GHVariant} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {R : Set (X × Y)} :
    relInv R ∈ genCorrespondences v Y X ↔ R ∈ genCorrespondences v X Y := by
  have hinv_corr : Metric.IsCorrespondence (relInv R) ↔ Metric.IsCorrespondence R :=
    ⟨fun h ↦ h.inv, fun h ↦ h.inv⟩
  cases v <;> simp only [genCorrespondences_classical, genCorrespondences_upperSemicontinuous,
    genCorrespondences_lowerSemicontinuous, genCorrespondences_continuous, mem_correspondences_iff,
    mem_usCorrespondences_iff, mem_lsCorrespondences_iff, mem_rcCorrespondences_iff, relInv_relInv,
    hinv_corr] <;> tauto

/-- Upper semicontinuous Gromov–Hausdorff distance $d_{\mathrm{GH}}^{\mathrm{us}}(X, Y)$. -/
noncomputable def usGHEDist (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] : ℝ≥0∞ :=
  (⨅ R ∈ usCorrespondences X Y, Metric.edistortion R) / 2

/-- Equational unfolding of `usGHEDist`. -/
theorem usGHEDist_def (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    usGHEDist X Y = (⨅ R ∈ usCorrespondences X Y, Metric.edistortion R) / 2 := rfl

/-- Lower semicontinuous Gromov–Hausdorff distance $d_{\mathrm{GH}}^{\mathrm{ls}}(X, Y)$. -/
noncomputable def lsGHEDist (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] : ℝ≥0∞ :=
  (⨅ R ∈ lsCorrespondences X Y, Metric.edistortion R) / 2

/-- Equational unfolding of `lsGHEDist`. -/
theorem lsGHEDist_def (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    lsGHEDist X Y = (⨅ R ∈ lsCorrespondences X Y, Metric.edistortion R) / 2 := rfl

/-- $R$-continuous Gromov–Hausdorff distance $d_{\mathrm{GH}}^{\mathrm{rc}}(X, Y)$. -/
noncomputable def rcGHEDist (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] : ℝ≥0∞ :=
  (⨅ R ∈ rcCorrespondences X Y, Metric.edistortion R) / 2

/-- Equational unfolding of `rcGHEDist`. -/
theorem rcGHEDist_def (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    rcGHEDist X Y = (⨅ R ∈ rcCorrespondences X Y, Metric.edistortion R) / 2 := rfl

/-- Unified Gromov–Hausdorff distance $d_{\mathrm{GH}}^{\mathrm{gen}}(X, Y)$ indexed by
`GHVariant`. -/
noncomputable def genGHEDist (v : GHVariant) (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] : ℝ≥0∞ :=
  match v with
  | .classical => ghEDist X Y | .upperSemicontinuous => usGHEDist X Y
  | .lowerSemicontinuous => lsGHEDist X Y | .continuous => rcGHEDist X Y

/-- Equational unfolding of `genGHEDist`. -/
theorem genGHEDist_def (v : GHVariant) (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    genGHEDist v X Y = match v with
      | .classical => ghEDist X Y | .upperSemicontinuous => usGHEDist X Y
      | .lowerSemicontinuous => lsGHEDist X Y | .continuous => rcGHEDist X Y := rfl

/-- `genGHEDist` for `.classical` equals `ghEDist`. -/
@[simp] theorem genGHEDist_classical (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    genGHEDist .classical X Y = ghEDist X Y := rfl

/-- `genGHEDist` for `.upperSemicontinuous` equals `usGHEDist`. -/
@[simp] theorem genGHEDist_upperSemicontinuous (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] : genGHEDist .upperSemicontinuous X Y = usGHEDist X Y := rfl

/-- `genGHEDist` for `.lowerSemicontinuous` equals `lsGHEDist`. -/
@[simp] theorem genGHEDist_lowerSemicontinuous (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] : genGHEDist .lowerSemicontinuous X Y = lsGHEDist X Y := rfl

/-- `genGHEDist` for `.continuous` equals `rcGHEDist`. -/
@[simp] theorem genGHEDist_continuous (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    genGHEDist .continuous X Y = rcGHEDist X Y := rfl

/-- On nonempty metric spaces, `genGHEDist v X Y` equals half the infimum of `Metric.edistortion R`
over `R ∈ genCorrespondences v X Y`. -/
theorem genGHEDist_eq_half_iInf_edistortion (v : GHVariant) (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] :
    genGHEDist v X Y = (⨅ R ∈ genCorrespondences v X Y, Metric.edistortion R) / 2 := by
  cases v with
  | classical => exact ghEDist_eq_half_iInf_edistortion X Y
  | upperSemicontinuous | lowerSemicontinuous | continuous => rfl

/-- Every set-valued map out of a discrete topological space is continuous. -/
theorem isContinuousSetValued_of_discreteTopology {X Y : Type*}
    [TopologicalSpace X] [DiscreteTopology X] [TopologicalSpace Y] (f : X → Set Y) :
    IsContinuousSetValued f :=
  ⟨upperHemicontinuous_iff_isOpen_preimage_Iic.mpr fun _ _ ↦ isOpen_discrete _,
   lowerHemicontinuous_iff_isOpen_inter_nonempty.mpr fun _ _ ↦ isOpen_discrete _⟩

/-- When $X$ and $Y$ are discrete, `genCorrespondences v X Y = correspondences X Y`. -/
theorem genCorrespondences_eq_correspondences_of_discrete (v : GHVariant) (X Y : Type*)
    [TopologicalSpace X] [DiscreteTopology X] [TopologicalSpace Y] [DiscreteTopology Y] :
    genCorrespondences v X Y = correspondences X Y :=
  Set.Subset.antisymm (genCorrespondences_subset_correspondences v) fun R hR ↦
    rcCorrespondences_subset_genCorrespondences v
      ⟨hR, isContinuousSetValued_of_discreteTopology (relMap R),
        isContinuousSetValued_of_discreteTopology (relMap (relInv R))⟩

/-- On nonempty discrete metric spaces, all four Gromov–Hausdorff variants equal `ghEDist`. -/
theorem genGHEDist_eq_ghEDist_of_discrete (v : GHVariant) (X : Type u) (Y : Type v)
    [MetricSpace X] [DiscreteTopology X] [Nonempty X]
    [MetricSpace Y] [DiscreteTopology Y] [Nonempty Y] : genGHEDist v X Y = ghEDist X Y := by
  rw [genGHEDist_eq_half_iInf_edistortion, ghEDist_eq_half_iInf_edistortion,
    genCorrespondences_eq_correspondences_of_discrete]

/-- `ghEDist X Y` is bounded above by every variant `genGHEDist v X Y` on nonempty metric spaces. -/
theorem ghEDist_le_genGHEDist (v : GHVariant) (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] : ghEDist X Y ≤ genGHEDist v X Y := by
  rw [ghEDist_eq_half_iInf_edistortion, genGHEDist_eq_half_iInf_edistortion]
  exact ENNReal.div_le_div_right
    (le_iInf₂ fun R hR ↦ iInf₂_le R (genCorrespondences_subset_correspondences v hR)) 2

/-- Lower bound $d_{\mathrm{GH}}(X, Y) \le \min\{d_{\mathrm{GH}}^{\mathrm{us}}(X, Y),
d_{\mathrm{GH}}^{\mathrm{ls}}(X, Y), d_{\mathrm{GH}}^{\mathrm{rc}}(X, Y)\}$. -/
theorem ghEDist_le_min (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] :
    ghEDist X Y ≤ min (usGHEDist X Y) (min (lsGHEDist X Y) (rcGHEDist X Y)) :=
  le_min (ghEDist_le_genGHEDist .upperSemicontinuous X Y)
    (le_min (ghEDist_le_genGHEDist .lowerSemicontinuous X Y)
      (ghEDist_le_genGHEDist .continuous X Y))

/-- Upper bound $\max\{d_{\mathrm{GH}}^{\mathrm{us}}(X, Y), d_{\mathrm{GH}}^{\mathrm{ls}}(X, Y)\}
\le d_{\mathrm{GH}}^{\mathrm{rc}}(X, Y)$. -/
theorem max_le_rcGHEDist (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    max (usGHEDist X Y) (lsGHEDist X Y) ≤ rcGHEDist X Y :=
  max_le
    (ENNReal.div_le_div_right (le_iInf₂ fun R hR ↦
      iInf₂_le R (rcCorrespondences_subset_genCorrespondences .upperSemicontinuous hR)) 2)
    (ENNReal.div_le_div_right (le_iInf₂ fun R hR ↦
      iInf₂_le R (rcCorrespondences_subset_genCorrespondences .lowerSemicontinuous hR)) 2)

/-- `rcGHEDist X Y` bounds every variant `genGHEDist v X Y` from above on nonempty metric spaces. -/
theorem genGHEDist_le_rcGHEDist (v : GHVariant) (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] :
    genGHEDist v X Y ≤ rcGHEDist X Y := by
  rw [genGHEDist_eq_half_iInf_edistortion, rcGHEDist_def]
  exact ENNReal.div_le_div_right
    (le_iInf₂ fun R hR ↦ iInf₂_le R (rcCorrespondences_subset_genCorrespondences v hR)) 2

/-- Self-distance vanishes for all four Gromov–Hausdorff distance variants. -/
@[simp] theorem genGHEDist_self (v : GHVariant) (X : Type u) [MetricSpace X] [Nonempty X] :
    genGHEDist v X X = 0 := by
  rw [genGHEDist_eq_half_iInf_edistortion]
  have hmem : Set.diagonal X ∈ genCorrespondences v X X :=
    relGraph_id_eq_diagonal X ▸ relGraph_isometryEquiv_mem_genCorrespondences v (.refl X)
  have h0 : (⨅ R ∈ genCorrespondences v X X, Metric.edistortion R) ≤ 0 :=
    iInf₂_le_of_le (Set.diagonal X) hmem Metric.edistortion_diagonal.le
  rw [nonpos_iff_eq_zero.mp h0, ENNReal.zero_div]

private lemma genGHEDist_comm_le (v : GHVariant) (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] :
    genGHEDist v Y X ≤ genGHEDist v X Y := by
  rw [genGHEDist_eq_half_iInf_edistortion, genGHEDist_eq_half_iInf_edistortion]
  exact ENNReal.div_le_div_right (le_iInf₂ fun R hR ↦
    iInf₂_le_of_le (relInv R) (relInv_mem_genCorrespondences_iff.mpr hR)
      (edistortion_relInv R).le) 2

/-- Symmetry of `genGHEDist v` on nonempty metric spaces. -/
theorem genGHEDist_comm (v : GHVariant) (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] :
    genGHEDist v X Y = genGHEDist v Y X :=
  le_antisymm (genGHEDist_comm_le v Y X) (genGHEDist_comm_le v X Y)

/-- Triangle inequality for all four Gromov–Hausdorff variants on nonempty metric spaces. -/
theorem genGHEDist_triangle (v : GHVariant) (X : Type u) (Y : Type v) (Z : Type w)
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [Nonempty X] [Nonempty Y] [Nonempty Z] :
    genGHEDist v X Z ≤ genGHEDist v X Y + genGHEDist v Y Z := by
  rw [genGHEDist_eq_half_iInf_edistortion, genGHEDist_eq_half_iInf_edistortion,
    genGHEDist_eq_half_iInf_edistortion, ← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ 2
  let _ : Nonempty (genCorrespondences v X Y) := (genCorrespondences_nonempty v X Y).to_subtype
  let _ : Nonempty (genCorrespondences v Y Z) := (genCorrespondences_nonempty v Y Z).to_subtype
  have hsub₁ : (⨅ R ∈ genCorrespondences v X Y, Metric.edistortion R) =
      ⨅ R : genCorrespondences v X Y, Metric.edistortion R.1 :=
    le_antisymm (le_iInf fun R ↦ iInf₂_le R.1 R.2) (le_iInf₂ fun R hR ↦
      iInf_le (fun S : genCorrespondences v X Y ↦ Metric.edistortion S.1) ⟨R, hR⟩)
  have hsub₂ : (⨅ S ∈ genCorrespondences v Y Z, Metric.edistortion S) =
      ⨅ S : genCorrespondences v Y Z, Metric.edistortion S.1 :=
    le_antisymm (le_iInf fun S ↦ iInf₂_le S.1 S.2) (le_iInf₂ fun S hS ↦
      iInf_le (fun T : genCorrespondences v Y Z ↦ Metric.edistortion T.1) ⟨S, hS⟩)
  rw [hsub₁, hsub₂, ENNReal.iInf_add]
  refine le_iInf fun R ↦ ?_
  rw [ENNReal.add_iInf]
  exact le_iInf fun S ↦ iInf₂_le_of_le (relComp S.1 R.1)
    (relComp_mem_genCorrespondences S.2 R.2) (edistortion_relComp_le S.1 R.1)

/-- Isometric nonempty metric spaces have zero distance under all four Gromov–Hausdorff variants. -/
theorem genGHEDist_eq_zero_of_isIsometric (v : GHVariant) {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] (hXY : IsIsometric X Y) :
    genGHEDist v X Y = 0 := by
  obtain ⟨e⟩ := hXY
  rw [genGHEDist_eq_half_iInf_edistortion]
  have hdis : Metric.edistortion (relGraph e) = 0 :=
    ((correspondence_edistortion_zero_iff_exists_isometryEquiv (R := relGraph e)).mpr ⟨e, rfl⟩).2
  have h0 : (⨅ R ∈ genCorrespondences v X Y, Metric.edistortion R) ≤ 0 :=
    iInf₂_le_of_le (relGraph e) (relGraph_isometryEquiv_mem_genCorrespondences v e) hdis.le
  rw [nonpos_iff_eq_zero.mp h0, ENNReal.zero_div]

private lemma genGHEDist_congr_le (v : GHVariant)
    {X : Type u} {X' : Type v} {Y : Type w} {Y' : Type*}
    [MetricSpace X] [MetricSpace X'] [MetricSpace Y] [MetricSpace Y']
    [Nonempty X] [Nonempty X'] [Nonempty Y] [Nonempty Y']
    (hX : IsIsometric X X') (hY : IsIsometric Y Y') :
    genGHEDist v X Y ≤ genGHEDist v X' Y' :=
  (genGHEDist_triangle v X X' Y).trans <|
    (add_le_add_right (genGHEDist_triangle v X' Y' Y) _).trans_eq <| by
      rw [genGHEDist_eq_zero_of_isIsometric v hX,
        genGHEDist_eq_zero_of_isIsometric v hY.symm, zero_add, add_zero]

/-- Well-definedness of `genGHEDist v` up to isometry. -/
theorem genGHEDist_congr (v : GHVariant)
    {X : Type u} {X' : Type v} {Y : Type w} {Y' : Type*}
    [MetricSpace X] [MetricSpace X'] [MetricSpace Y] [MetricSpace Y']
    [Nonempty X] [Nonempty X'] [Nonempty Y] [Nonempty Y']
    (hX : IsIsometric X X') (hY : IsIsometric Y Y') :
    genGHEDist v X Y = genGHEDist v X' Y' :=
  le_antisymm (genGHEDist_congr_le v hX hY) (genGHEDist_congr_le v hX.symm hY.symm)

end ModifiedGHDistances

end Papers.arxiv_2603_26428
