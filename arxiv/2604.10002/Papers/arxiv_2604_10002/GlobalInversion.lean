module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Lakzian, "A generalization of the
   inverse mapping theorem in infinite dimensions", arXiv:2604.10002 (v1),
   https://arxiv.org/abs/2604.10002. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Papers.arxiv_2604_10002.GeneralizedIMT

import PaperLib.Topology.Covering.ProperHomeomorph
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Papers.arxiv_2604_10002.PropertyAScales

/-!
# Global Inversion, Covering Maps, and Plastock–Hadamard–Lévy Criteria

This module formalizes under standard Lean axioms global diffeomorphisms, proper and
compact-domain covering-map upgrades, and the infinite-dimensional Plastock–Hadamard–Lévy global
inverse theorem for `arXiv:2604.10002v1`. (Global non-$C^1$ Hilbert-space witnesses and sharp
counterexamples live in `Papers.«arxiv-2604.10002».GlobalWitnesses`.)

## Main declarations

- **Global diffeomorphism predicates**:
  `IsGlobalDiffeomorphOnto`, `isGlobalDiffeomorphOnto_def`, `isGlobalDiffeomorphOnto_iff`,
  `IsGlobalDiffeomorphOnto.isLocalDiffeomorphOn`, `IsGlobalDiffeomorphOnto.bijOn`,
  `IsGlobalDiffeomorph`, `isGlobalDiffeomorph_def`, `isGlobalDiffeomorph_iff`,
  `isGlobalDiffeomorph_iff_isGlobalDiffeomorphOnto_univ`,
  `IsLocalDiffeomorphOn.isGlobalDiffeomorphOnto_of_injOn`.
- **Proper and compact-domain covering maps and global diffeomorphisms**:
  `isCoveringMap_and_finite_fibers_of_isLocalDiffeomorphOn_of_isProperMap`,
  `isCoveringMap_and_finite_fibers_image_of_isProperMap`,
  `isCoveringMap_and_finite_fibers_univ_of_isProperMap`,
  `isCoveringMap_and_finite_fibers_of_generalizedIMT`,
  `isGlobalDiffeomorphOnto_of_isLocalDiffeomorphOn_of_isProperMap`,
  `isGlobalDiffeomorph_of_isLocalDiffeomorphOn_univ_of_isProperMap`,
  `isGlobalDiffeomorph_of_generalizedIMT_of_isProperMap`,
  `not_isCompact_of_isOpen_nonempty`,
  `isProperMap_and_isCoveringMap_of_compactSpace_of_isLocalHomeomorph`.
- **Infinite-dimensional Plastock–Hadamard–Lévy global inverse theorem**:
  `invDerivModulus`, `invDerivModulus_def`, `invDerivModulus_zero`,
  `invDerivModulus_of_nonneg`, `invDerivModulus_of_neg`, `antitoneOn_invDerivModulus`,
  `isGlobalDiffeomorph_of_plastock_integral`,
  `isGlobalDiffeomorph_of_generalizedIMT_of_plastock_integral`,
  `isGlobalDiffeomorph_of_norm_symm_le`.

## Source correspondence

Anchored to `BanachEDIMTarxivApril2026.tex` (`arXiv:2604.10002v1`):
- Corollary 1 (`\label{corol:main-1}`, lines 651–660) and Proof of Corollary 1 (lines 887–894):
  `isCoveringMap_and_finite_fibers_of_isLocalDiffeomorphOn_of_isProperMap`,
  `isCoveringMap_and_finite_fibers_of_generalizedIMT`,
  `isGlobalDiffeomorphOnto_of_isLocalDiffeomorphOn_of_isProperMap`,
  `isGlobalDiffeomorph_of_isLocalDiffeomorphOn_univ_of_isProperMap`,
  `isProperMap_and_isCoveringMap_of_compactSpace_of_isLocalHomeomorph`.
- Corollary 2 (`\label{corol:main-2}`, lines 661–667) and Proof of Corollary 2 (lines 895–897):
  `invDerivModulus`, `isGlobalDiffeomorph_of_plastock_integral`,
  `isGlobalDiffeomorph_of_generalizedIMT_of_plastock_integral`,
  `isGlobalDiffeomorph_of_norm_symm_le`.

## Statement adjustments

- Corollary 1 (`\label{corol:main-1}`): global diffeomorphism upgrades require connectedness of $U$,
  and compact domains require genuine `IsLocalHomeomorph` on the compact Hausdorff space; see
  `Papers.«arxiv-2604.10002».GlobalWitnesses` for counterexamples.
- Corollary 2 (`\label{corol:main-2}`): Plastock's global inverse criterion uses the inverse
  co-norm modulus `invDerivModulus` ($\inf_{\|x\| \le s} \|(f'_x)^{-1}\|^{-1}$) rather than the
  forward norm $\|f'_x\|$ on sublevel sets $\{x \mid \|f(x)\| \le s\}$; see
  `exists_counterexample_hadamardLevy_operator_norm` in `Papers.«arxiv-2604.10002».GlobalWitnesses`.
-/

public section

open Bornology Filter Function MeasureTheory Metric Set
open scoped Topology NNReal ENNReal ContDiff

namespace Papers.arxiv_2604_10002

/-! ### Global diffeomorphism predicates -/

section GlobalDiffeomorphDefs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map $f : E \to F$ is a global diffeomorphism from $U \subseteq E$ onto $V \subseteq F$ if $U$
and $V$ are open and there exists an open partial homeomorphism $e$ with source $U$ and target $V$
agreeing with $f$ on $U$ such that $f$ is Fréchet differentiable on $U$ and $e.\mathrm{symm}$ is
Fréchet differentiable on $V$. -/
def IsGlobalDiffeomorphOnto (U : Set E) (V : Set F) (f : E → F) : Prop :=
  IsOpen U ∧ IsOpen V ∧ ∃ e : OpenPartialHomeomorph E F,
    e.source = U ∧ e.target = V ∧ EqOn f e U ∧
      (∀ x ∈ U, DifferentiableAt ℝ f x) ∧
      ∀ y ∈ V, DifferentiableAt ℝ e.symm y

/-- Definitional equality for `IsGlobalDiffeomorphOnto`. -/
theorem isGlobalDiffeomorphOnto_def (U : Set E) (V : Set F) (f : E → F) :
    IsGlobalDiffeomorphOnto U V f =
      (IsOpen U ∧ IsOpen V ∧ ∃ e : OpenPartialHomeomorph E F,
        e.source = U ∧ e.target = V ∧ EqOn f e U ∧
          (∀ x ∈ U, DifferentiableAt ℝ f x) ∧
          ∀ y ∈ V, DifferentiableAt ℝ e.symm y) := by rfl

/-- Unfolding equivalence for `IsGlobalDiffeomorphOnto`. -/
@[simp, grind =]
theorem isGlobalDiffeomorphOnto_iff {U : Set E} {V : Set F} {f : E → F} :
    IsGlobalDiffeomorphOnto U V f ↔
      IsOpen U ∧ IsOpen V ∧ ∃ e : OpenPartialHomeomorph E F,
        e.source = U ∧ e.target = V ∧ EqOn f e U ∧
          (∀ x ∈ U, DifferentiableAt ℝ f x) ∧
          ∀ y ∈ V, DifferentiableAt ℝ e.symm y := by rfl

/-- Every global diffeomorphism from $U$ onto $V$ is a local diffeomorphism on $U$. -/
theorem IsGlobalDiffeomorphOnto.isLocalDiffeomorphOn {U : Set E} {V : Set F} {f : E → F}
    (hf : IsGlobalDiffeomorphOnto U V f) : IsLocalDiffeomorphOn U f := by
  rcases isGlobalDiffeomorphOnto_iff.mp hf with ⟨hU, _, e, heU, heV, hfe, hdf, hdsymm⟩
  exact isLocalDiffeomorphOn_iff.mpr ⟨hU, fun x hxU ↦
    ⟨e, heU.symm ▸ hxU, heU.subset, heU ▸ hfe, heU ▸ hdf, heV ▸ hdsymm⟩⟩

/-- Every global diffeomorphism from $U$ onto $V$ maps $U$ bijectively onto $V$. -/
theorem IsGlobalDiffeomorphOnto.bijOn {U : Set E} {V : Set F} {f : E → F}
    (hf : IsGlobalDiffeomorphOnto U V f) : BijOn f U V := by
  rcases isGlobalDiffeomorphOnto_iff.mp hf with ⟨_, _, e, heU, heV, hfe, _, _⟩
  have hebij : BijOn e U V := heU ▸ heV ▸ e.bijOn
  exact hebij.congr hfe.symm

/-- A map $f : E \to F$ between real normed spaces is a global diffeomorphism if it underlies a
homeomorphism $e : E \simeq_t F$ such that both $f$ and $e.\mathrm{symm}$ are everywhere Fréchet
differentiable. -/
def IsGlobalDiffeomorph (f : E → F) : Prop :=
  ∃ e : E ≃ₜ F, (e : E → F) = f ∧ Differentiable ℝ f ∧ Differentiable ℝ e.symm

/-- Definitional equality for `IsGlobalDiffeomorph`. -/
theorem isGlobalDiffeomorph_def (f : E → F) :
    IsGlobalDiffeomorph f =
      (∃ e : E ≃ₜ F, (e : E → F) = f ∧ Differentiable ℝ f ∧ Differentiable ℝ e.symm) := by rfl

/-- Unfolding equivalence for `IsGlobalDiffeomorph`. -/
@[simp, grind =]
theorem isGlobalDiffeomorph_iff {f : E → F} :
    IsGlobalDiffeomorph f ↔
      ∃ e : E ≃ₜ F, (e : E → F) = f ∧ Differentiable ℝ f ∧ Differentiable ℝ e.symm := by rfl

/-- Every global diffeomorphism $f : E \to F$ is bijective. -/
theorem IsGlobalDiffeomorph.bijective {f : E → F} (hf : IsGlobalDiffeomorph f) : Bijective f := by
  rcases isGlobalDiffeomorph_iff.mp hf with ⟨e, rfl, _, _⟩
  exact e.bijective

/-- `IsGlobalDiffeomorph f` is equivalent to `IsGlobalDiffeomorphOnto univ univ f`. -/
theorem isGlobalDiffeomorph_iff_isGlobalDiffeomorphOnto_univ {f : E → F} :
    IsGlobalDiffeomorph f ↔ IsGlobalDiffeomorphOnto univ univ f := by
  rw [isGlobalDiffeomorph_iff, isGlobalDiffeomorphOnto_iff]
  constructor
  · rintro ⟨e, rfl, hdf, hdsymm⟩
    exact ⟨isOpen_univ, isOpen_univ, e.toOpenPartialHomeomorph, rfl, rfl,
      fun _ _ ↦ rfl, fun x _ ↦ hdf x, fun y _ ↦ hdsymm y⟩
  · rintro ⟨_, _, e', heU, heV, hfe, hdf, hdsymm⟩
    let e : E ≃ₜ F := e'.toHomeomorphOfSourceEqUnivTargetEqUniv heU heV
    have hef : (e : E → F) = f := funext fun x ↦ (hfe (mem_univ x)).symm
    have hesymm : (e.symm : F → E) = e'.symm := rfl
    exact ⟨e, hef, fun x ↦ hdf x (mem_univ x), hesymm ▸ fun y ↦ hdsymm y (mem_univ y)⟩

/-- Any local diffeomorphism on a nonempty open set $U$ that is injective on $U$ is a global
diffeomorphism from $U$ onto $f(U)$. -/
theorem IsLocalDiffeomorphOn.isGlobalDiffeomorphOnto_of_injOn {U : Set E} {f : E → F}
    (hf : IsLocalDiffeomorphOn U f) (hne : U.Nonempty) (hinj : InjOn f U) :
    IsGlobalDiffeomorphOnto U (f '' U) f := by
  have : Nonempty E := ⟨hne.some⟩
  have hU : IsOpen U := hf.isOpen
  have hV : IsOpen (f '' U) := hf.isOpen_image Subset.rfl hU
  let pe : PartialEquiv E F := hinj.toPartialEquiv
  have hpe_src : pe.source = U := rfl
  have hpe_coe : (pe : E → F) = f := rfl
  let e : OpenPartialHomeomorph E F :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict pe
      (hpe_src ▸ hpe_coe ▸ hf.isLocalHomeomorphOn.continuousOn)
      (hpe_src ▸ hpe_coe ▸ hf.isOpenMap_restrict) (hpe_src ▸ hU)
  refine isGlobalDiffeomorphOnto_iff.mpr ⟨hU, hV, e, rfl, rfl, fun _ _ ↦ rfl,
    fun x hxU ↦ ?_, fun y hyV ↦ ?_⟩
  · obtain ⟨ex, hxe, _, _, hdx, _⟩ := (isLocalDiffeomorphOn_iff.mp hf).2 x hxU
    exact hdx x hxe
  · have hy_tgt : y ∈ e.target := hyV
    let x : E := e.symm y
    have hxU : x ∈ U := e.map_target hy_tgt
    obtain ⟨ex, hxe, hexU, hfex, _, hdex⟩ := (isLocalDiffeomorphOn_iff.mp hf).2 x hxU
    have hy_ex_eq : ex x = y := (hfex hxe).symm.trans (e.right_inv hy_tgt)
    have hy_ex : y ∈ ex.target := hy_ex_eq ▸ ex.map_source hxe
    have hev : e.symm =ᶠ[𝓝 y] ex.symm := by
      filter_upwards [(ex.open_target.inter e.open_target).mem_nhds ⟨hy_ex, hy_tgt⟩] with z hz
      have hw : ex.symm z ∈ ex.source := ex.map_target hz.1
      have hwU : ex.symm z ∈ e.source := hexU hw
      have hew : e (ex.symm z) = z := (hfex hw).trans (ex.right_inv hz.1)
      calc
        e.symm z = e.symm (e (ex.symm z)) := by rw [hew]
        _ = ex.symm z := e.left_inv hwU
    exact (hdex y hy_ex).congr_of_eventuallyEq hev

end GlobalDiffeomorphDefs

/-! ### Proper and compact-domain covering maps and global diffeomorphisms -/

section ProperAndCompactCovering

private lemma isLocalHomeomorph_restrict_of_isLocalHomeomorphOn {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] {U : Set E} {V : Set F} {f : E → F}
    (hU : IsOpen U) (hlh : IsLocalHomeomorphOn f U) (hUV : MapsTo f U V) :
    IsLocalHomeomorph (hUV.restrict f U V) := by
  let g : U → V := hUV.restrict f U V
  have hg_cont : Continuous g := hlh.continuousOn.mapsToRestrict hUV
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun x ↦ ?_
  obtain ⟨e, hxe, rfl⟩ := hlh x.1 x.2
  let O : Set E := e.source ∩ U
  have hO_open : IsOpen O := e.open_source.inter hU
  let W : Set U := Subtype.val ⁻¹' O
  have hW_open : IsOpen W := hO_open.preimage continuous_subtype_val
  refine ⟨W, hW_open.mem_nhds ⟨hxe, x.2⟩,
    Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨hg_cont.comp continuous_subtype_val, fun a b hab ↦ ?_, fun u hu ↦ ?_⟩⟩
  · apply Subtype.ext; apply Subtype.ext
    exact e.injOn a.2.1 b.2.1 (congrArg Subtype.val hab)
  · let u' : Set E := Subtype.val '' (Subtype.val '' u)
    have hu'_open : IsOpen u' := hU.isOpenMap_subtype_val _ (hW_open.isOpenMap_subtype_val u hu)
    have hu'_src : u' ⊆ e.source := by
      rintro _ ⟨b, ⟨a, _, rfl⟩, rfl⟩
      exact (a.2 : a.1.1 ∈ O).1
    have himg_open : IsOpen (e '' u') := e.isOpen_image_of_subset_source hu'_open hu'_src
    have hpre_eq : W.domRestrict g '' u = Subtype.val ⁻¹' (e '' u') := by
      ext y
      constructor
      · rintro ⟨a, hau, rfl⟩
        exact ⟨a.1.1, ⟨a.1, ⟨a, hau, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨z, ⟨b, ⟨a, hau, rfl⟩, rfl⟩, hzy⟩
        exact ⟨a, hau, Subtype.ext hzy⟩
    rw [hpre_eq]
    exact himg_open.preimage continuous_subtype_val

private lemma finite_fibers_of_isLocalHomeomorph_of_isProperMap {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y} (hlh : IsLocalHomeomorph p)
    (hp : IsProperMap p) (y : Y) : (p ⁻¹' {y}).Finite :=
  (hp.isCompact_preimage isCompact_singleton).finite <|
    hlh.isLocalHomeomorphOn.isDiscrete_of_image
      (subsingleton_singleton.anti (image_preimage_subset p {y})).isDiscrete

/-- If `IsLocalDiffeomorphOn U f` holds, $f$ maps $U$ into $V \subseteq F$, and the restricted map
$U \to V$ is proper, then $U \to V$ is a covering map with finite fibers. -/
theorem isCoveringMap_and_finite_fibers_of_isLocalDiffeomorphOn_of_isProperMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {V : Set F} {f : E → F} (hf : IsLocalDiffeomorphOn U f) (hUV : MapsTo f U V)
    (hp : IsProperMap (hUV.restrict f U V)) :
    IsCoveringMap (hUV.restrict f U V) ∧ ∀ y : V, (hUV.restrict f U V ⁻¹' {y}).Finite := by
  have hlh : IsLocalHomeomorph (hUV.restrict f U V) :=
    isLocalHomeomorph_restrict_of_isLocalHomeomorphOn hf.isOpen hf.isLocalHomeomorphOn hUV
  exact ⟨hlh.isCoveringMap_of_isProperMap hp,
    finite_fibers_of_isLocalHomeomorph_of_isProperMap hlh hp⟩

/-- Specialization of proper finite-sheeted covering maps to $V = f(U)$ (which is open in $F$). -/
theorem isCoveringMap_and_finite_fibers_image_of_isProperMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} (hf : IsLocalDiffeomorphOn U f)
    (hp : IsProperMap ((mapsTo_image f U).restrict f U (f '' U))) :
    IsOpen (f '' U) ∧ IsCoveringMap ((mapsTo_image f U).restrict f U (f '' U)) ∧
      ∀ y : f '' U, ((mapsTo_image f U).restrict f U (f '' U) ⁻¹' {y}).Finite :=
  ⟨hf.isOpen_image Subset.rfl hf.isOpen,
    isCoveringMap_and_finite_fibers_of_isLocalDiffeomorphOn_of_isProperMap hf (mapsTo_image f U) hp⟩

/-- Whole-space proper local diffeomorphism covering theorem: if `IsLocalDiffeomorphOn univ f` and
`IsProperMap f` hold, then $f : E \to F$ is a covering map with finite fibers. -/
theorem isCoveringMap_and_finite_fibers_univ_of_isProperMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : IsLocalDiffeomorphOn univ f) (hp : IsProperMap f) :
    IsCoveringMap f ∧ ∀ y : F, (f ⁻¹' {y}).Finite := by
  have hlh : IsLocalHomeomorph f :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr hf.isLocalHomeomorphOn
  exact ⟨hlh.isCoveringMap_of_isProperMap hp,
    finite_fibers_of_isLocalHomeomorph_of_isProperMap hlh hp⟩

/-- Direct combination of the four-case generalized inverse mapping theorem with properness: under
any of the four hypotheses on an open set $U$, if $U \to V$ is proper, then $U \to V$ is a
finite-sheeted covering map. -/
theorem isCoveringMap_and_finite_fibers_of_generalizedIMT {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {V : Set F} {f : E → F}
    (hderiv : ∀ x ∈ U, ∃ f' : E ≃L[ℝ] F, HasFDerivAt f (f' : E →L[ℝ] F) x)
    (hcases :
      (CompleteSpace E ∧ HasStrongPropAOnAllScales U U f) ∨
        (IsLocallyWeaklyCompact E ∧ IsWeakWeakContinuousOn U f ∧
          HasWeaklyContPropAOnAllScales U U f) ∨
        (IsLocallyWeaklyCompact E ∧ HasFixedPointProperty E ∧ HasPropAOnAllScales U U f) ∨
        (StrictConvexSpace ℝ E ∧ HasQNEPropAOnAllScales U U f))
    (hUV : MapsTo f U V) (hp : IsProperMap (hUV.restrict f U V)) :
    IsCoveringMap (hUV.restrict f U V) ∧ ∀ y : V, (hUV.restrict f U V ⁻¹' {y}).Finite :=
  isCoveringMap_and_finite_fibers_of_isLocalDiffeomorphOn_of_isProperMap
    (isLocalDiffeomorphOn_generalizedIMT hU hderiv hcases) hUV hp

private lemma isPathConnected_of_isOpen_isConnected {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U) (hconn : IsConnected U) :
    IsPathConnected U :=
  hU.isConnected_iff_isPathConnected.mp hconn

/-- Simply connected target upgrade on a nonempty connected open set $U$: if
`IsLocalDiffeomorphOn U f` holds, $U \to f(U)$ is proper, and $f(U)$ is simply connected, then $f$
is a global diffeomorphism from $U$ onto $f(U)$. -/
theorem isGlobalDiffeomorphOnto_of_isLocalDiffeomorphOn_of_isProperMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} (hf : IsLocalDiffeomorphOn U f) (hconn : IsConnected U)
    (hp : IsProperMap ((mapsTo_image f U).restrict f U (f '' U)))
    [SimplyConnectedSpace (f '' U)] :
    IsGlobalDiffeomorphOnto U (f '' U) f := by
  have hpath : IsPathConnected U := isPathConnected_of_isOpen_isConnected hf.isOpen hconn
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp hpath
  have hlh : IsLocalHomeomorph ((mapsTo_image f U).restrict f U (f '' U)) :=
    isLocalHomeomorph_restrict_of_isLocalHomeomorphOn hf.isOpen hf.isLocalHomeomorphOn
      (mapsTo_image f U)
  have hbij : Bijective ((mapsTo_image f U).restrict f U (f '' U)) :=
    hlh.bijective_of_isProperMap hp
  have hinj : InjOn f U := fun x₁ hx₁ x₂ hx₂ hfx ↦
    congrArg Subtype.val (hbij.1 (Subtype.ext hfx) : (⟨x₁, hx₁⟩ : U) = ⟨x₂, hx₂⟩)
  exact hf.isGlobalDiffeomorphOnto_of_injOn hconn.1 hinj

/-- Whole-space proper local diffeomorphism global inverse theorem: since every real normed space is
path-connected and simply connected, any proper map $f : E \to F$ satisfying
`IsLocalDiffeomorphOn univ f` is a global diffeomorphism `IsGlobalDiffeomorph f`. -/
theorem isGlobalDiffeomorph_of_isLocalDiffeomorphOn_univ_of_isProperMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : IsLocalDiffeomorphOn univ f) (hp : IsProperMap f) :
    IsGlobalDiffeomorph f := by
  have hlh : IsLocalHomeomorph f :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr hf.isLocalHomeomorphOn
  have hbij : Bijective f := hlh.bijective_of_isProperMap hp
  have himg : f '' univ = univ := image_univ.trans hbij.2.range_eq
  have honto : IsGlobalDiffeomorphOnto univ (f '' univ) f :=
    hf.isGlobalDiffeomorphOnto_of_injOn univ_nonempty (injOn_of_injective hbij.1)
  rw [himg] at honto
  exact isGlobalDiffeomorph_iff_isGlobalDiffeomorphOnto_univ.mpr honto

/-- Direct combination of the four-case generalized inverse mapping theorem on `univ` with
`IsProperMap f`, yielding `IsGlobalDiffeomorph f`. -/
theorem isGlobalDiffeomorph_of_generalizedIMT_of_isProperMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hderiv : ∀ x : E, ∃ f' : E ≃L[ℝ] F, HasFDerivAt f (f' : E →L[ℝ] F) x)
    (hcases :
      (CompleteSpace E ∧ HasStrongPropAOnAllScales univ univ f) ∨
        (IsLocallyWeaklyCompact E ∧ IsWeakWeakContinuousOn univ f ∧
          HasWeaklyContPropAOnAllScales univ univ f) ∨
        (IsLocallyWeaklyCompact E ∧ HasFixedPointProperty E ∧ HasPropAOnAllScales univ univ f) ∨
        (StrictConvexSpace ℝ E ∧ HasQNEPropAOnAllScales univ univ f))
    (hp : IsProperMap f) :
    IsGlobalDiffeomorph f :=
  isGlobalDiffeomorph_of_isLocalDiffeomorphOn_univ_of_isProperMap
    (isLocalDiffeomorphOn_generalizedIMT isOpen_univ (fun x _ ↦ hderiv x) hcases) hp

/-- In any nontrivial real normed space $E$, no nonempty open subset $U \subseteq E$ is compact. -/
theorem not_isCompact_of_isOpen_nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) : ¬ IsCompact U := by
  intro hK
  have hclopen : IsClopen U := ⟨hK.isClosed, hU⟩
  have hU_univ : U = univ := hclopen.eq_univ hne
  have hbdd : IsBounded (univ : Set E) := hU_univ ▸ hK.isBounded
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let c : ℝ := (max R 0 + 1) / ‖v‖
  have hcv_norm : ‖c • v‖ = max R 0 + 1 := by
    dsimp [c]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by positivity) hv_pos),
      div_mul_cancel₀ _ hv_pos.ne']
  have hle : ‖c • v‖ ≤ R := mem_closedBall_zero_iff.mp (hR (mem_univ (c • v)))
  linarith [le_max_left R 0]

/-- Compact Hausdorff topological covering theorem: every local homeomorphism $f : X \to Y$ from a
compact Hausdorff space to a Hausdorff space is proper, a covering map, and finite-sheeted. -/
theorem isProperMap_and_isCoveringMap_of_compactSpace_of_isLocalHomeomorph {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} (hf : IsLocalHomeomorph f) :
    IsProperMap f ∧ IsCoveringMap f ∧ ∀ y : Y, (f ⁻¹' {y}).Finite := by
  have hp : IsProperMap f := hf.continuous.isProperMap
  exact ⟨hp, hf.isCoveringMap_of_isProperMap hp,
    finite_fibers_of_isLocalHomeomorph_of_isProperMap hf hp⟩

end ProperAndCompactCovering

/-! ### Infinite-dimensional Plastock–Hadamard–Lévy global inverse theorem and witnesses -/

section PlastockGlobalInverse

/-- Inverse-derivative co-norm modulus
$\omega(s) = \inf_{x \in \overline{B}_s(0)} \|(f'(x))^{-1}\|^{-1}$ for $s \ge 0$ (and $0$ for
$s < 0$). Since $0 \in \overline{B}_s(0)$ whenever $s \ge 0$, the infimum is always taken over a
nonempty set bounded below by $0$. -/
noncomputable def invDerivModulus {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f' : E → E ≃L[ℝ] F) (s : ℝ) : ℝ :=
  if 0 ≤ s then sInf ((fun x : E ↦ ‖((f' x).symm : F →L[ℝ] E)‖⁻¹) '' closedBall 0 s) else 0

/-- Definitional equality for `invDerivModulus`. -/
theorem invDerivModulus_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f' : E → E ≃L[ℝ] F) (s : ℝ) :
    invDerivModulus f' s =
      if 0 ≤ s then sInf ((fun x : E ↦ ‖((f' x).symm : F →L[ℝ] E)‖⁻¹) '' closedBall 0 s)
      else 0 := by rfl

/-- Formula for `invDerivModulus` when $0 \le s$. -/
theorem invDerivModulus_of_nonneg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f' : E → E ≃L[ℝ] F) {s : ℝ} (hs : 0 ≤ s) :
    invDerivModulus f' s =
      sInf ((fun x : E ↦ ‖((f' x).symm : F →L[ℝ] E)‖⁻¹) '' closedBall 0 s) := by
  rw [invDerivModulus_def, ite_eq_left hs]

/-- Formula for `invDerivModulus` when $s < 0$. -/
@[simp, grind =]
theorem invDerivModulus_of_neg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f' : E → E ≃L[ℝ] F) {s : ℝ} (hs : s < 0) :
    invDerivModulus f' s = 0 := by
  rw [invDerivModulus_def, ite_eq_right (not_le.mpr hs)]

/-- Evaluation of `invDerivModulus` at $s = 0$. -/
@[simp, grind =]
theorem invDerivModulus_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f' : E → E ≃L[ℝ] F) :
    invDerivModulus f' 0 = ‖((f' 0).symm : F →L[ℝ] E)‖⁻¹ := by
  rw [invDerivModulus_of_nonneg f' le_rfl, closedBall_zero, image_singleton, csInf_singleton]

private lemma bddBelow_invDerivModulus_image {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f' : E → E ≃L[ℝ] F) (S : Set E) :
    BddBelow ((fun x : E ↦ ‖((f' x).symm : F →L[ℝ] E)‖⁻¹) '' S) :=
  ⟨0, by rintro _ ⟨x, _, rfl⟩; positivity⟩

/-- `invDerivModulus f' s` is nonnegative for every $s \in \mathbb{R}$. -/
theorem invDerivModulus_nonneg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f' : E → E ≃L[ℝ] F) (s : ℝ) :
    0 ≤ invDerivModulus f' s := by
  rw [invDerivModulus_def]
  split_ifs with hs
  · exact Real.sInf_nonneg (by rintro _ ⟨x, _, rfl⟩; positivity)
  · exact le_rfl

/-- Pointwise bound `invDerivModulus f' s ≤ ‖(f' x).symm‖⁻¹` for $x \in \overline{B}_s(0)$ and
$0 \le s$. -/
theorem invDerivModulus_le_inv_norm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f' : E → E ≃L[ℝ] F) {s : ℝ} (hs : 0 ≤ s)
    {x : E} (hx : x ∈ closedBall 0 s) :
    invDerivModulus f' s ≤ ‖((f' x).symm : F →L[ℝ] E)‖⁻¹ := by
  rw [invDerivModulus_of_nonneg f' hs]
  exact csInf_le (bddBelow_invDerivModulus_image f' (closedBall 0 s)) ⟨x, hx, rfl⟩

/-- `invDerivModulus f'` is antitone on $[0, \infty)$. -/
theorem antitoneOn_invDerivModulus {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f' : E → E ≃L[ℝ] F) :
    AntitoneOn (invDerivModulus f') (Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hs₁₂
  rw [invDerivModulus_of_nonneg f' hs₁, invDerivModulus_of_nonneg f' hs₂]
  have hne : ((fun x : E ↦ ‖((f' x).symm : F →L[ℝ] E)‖⁻¹) '' closedBall 0 s₁).Nonempty :=
    ⟨‖((f' 0).symm : F →L[ℝ] E)‖⁻¹, 0, mem_closedBall_self hs₁, rfl⟩
  exact csInf_le_csInf (bddBelow_invDerivModulus_image f' (closedBall 0 s₂)) hne
    (image_mono (closedBall_subset_closedBall hs₁₂))

private lemma setLIntegral_Ico_zero_le_top {ωf : ℝ → ℝ} (hanti : AntitoneOn ωf (Ici 0)) (R : ℝ) :
    ∫⁻ s in Ico (0 : ℝ) R, ENNReal.ofReal (ωf s) < ⊤ := by
  have hle : ∫⁻ s in Ico (0 : ℝ) R, ENNReal.ofReal (ωf s) ≤
      ∫⁻ _ in Ico (0 : ℝ) R, ENNReal.ofReal (ωf 0) :=
    setLIntegral_mono' measurableSet_Ico fun s hs ↦
      ENNReal.ofReal_le_ofReal (hanti (mem_Ici.mpr le_rfl) hs.1 hs.1)
  have hconst : ∫⁻ _ in Ico (0 : ℝ) R, ENNReal.ofReal (ωf 0) =
      ENNReal.ofReal (ωf 0) * ENNReal.ofReal R := by
    rw [setLIntegral_const, Real.volume_Ico, sub_zero]
  exact lt_of_le_of_lt hle (hconst ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

private lemma pos_of_lintegral_Ici_eq_top {ωf : ℝ → ℝ} (hnn : ∀ s, 0 ≤ ωf s)
    (hanti : AntitoneOn ωf (Ici 0))
    (htop : ∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (ωf s) = ⊤) {R : ℝ} (hR : 0 ≤ R) :
    0 < ωf R := by
  by_contra! hle0
  have htail : ∫⁻ s in Ici R, ENNReal.ofReal (ωf s) = 0 := by
    have hzero : EqOn (fun s ↦ ENNReal.ofReal (ωf s)) 0 (Ici R) := fun s hs ↦ by
      have hωs : ωf s ≤ 0 := (hanti hR (hR.trans hs) hs).trans hle0
      simp [le_antisymm hωs (hnn s)]
    exact setLIntegral_eq_zero measurableSet_Ici hzero
  have hcov : Ici (0 : ℝ) ⊆ Ico 0 R ∪ Ici R := fun s hs ↦
    if hlt : s < R then Or.inl ⟨hs, hlt⟩ else Or.inr (not_lt.mp hlt)
  have htot : ∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (ωf s) ≤
      (∫⁻ s in Ico 0 R, ENNReal.ofReal (ωf s)) + ∫⁻ s in Ici R, ENNReal.ofReal (ωf s) :=
    (lintegral_mono_set hcov).trans (lintegral_union_le _ _ _)
  rw [htail, add_zero, htop] at htot
  exact (lt_of_lt_of_le (setLIntegral_Ico_zero_le_top hanti R) htot).false

private lemma exists_sum_Ico_gt_of_lintegral_Ici_eq_top {ωf : ℝ → ℝ} (hnn : ∀ s, 0 ≤ ωf s)
    (hanti : AntitoneOn ωf (Ici 0))
    (htop : ∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (ωf s) = ⊤) (N₀ : ℕ) (L : ℝ) :
    ∃ M : ℕ, N₀ < M ∧ L < ∑ n ∈ Finset.Ico N₀ M, ωf (n + 1) := by
  let B : ℝ := max L 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  by_contra! hbd
  have hrange_le (K : ℕ) : ∑ k ∈ Finset.range K, ωf ((N₀ + k : ℕ) + 1) ≤ B := by
    rcases K.eq_zero_or_pos with rfl | hKpos
    · simp [hB_nn]
    · have hlt : N₀ < N₀ + K := Nat.lt_add_of_pos_right hKpos
      have h1 := hbd (N₀ + K) hlt
      have hsum_eq : ∑ n ∈ Finset.Ico N₀ (N₀ + K), ωf (n + 1) =
          ∑ k ∈ Finset.range K, ωf ((N₀ + k : ℕ) + 1) := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      rw [hsum_eq] at h1
      exact h1.trans (le_max_left _ _)
  let J : ℕ → Set ℝ := fun k ↦ Ico ((N₀ + k + 1 : ℕ) : ℝ) ((N₀ + k + 2 : ℕ) : ℝ)
  have hcov : Ici (0 : ℝ) ⊆ Ico 0 ((N₀ + 1 : ℕ) : ℝ) ∪ ⋃ k : ℕ, J k := by
    intro s hs
    by_cases hlt : s < ((N₀ + 1 : ℕ) : ℝ)
    · exact Or.inl ⟨hs, hlt⟩
    · right
      rw [mem_iUnion]
      have hsub_nn : 0 ≤ s - ((N₀ + 1 : ℕ) : ℝ) := sub_nonneg.mpr (not_lt.mp hlt)
      let k : ℕ := ⌊s - ((N₀ + 1 : ℕ) : ℝ)⌋₊
      refine ⟨k, ?_, ?_⟩
      · have hfl : (k : ℝ) ≤ s - ((N₀ + 1 : ℕ) : ℝ) := Nat.floor_le hsub_nn
        have hcast : ((N₀ + k + 1 : ℕ) : ℝ) = ((N₀ + 1 : ℕ) : ℝ) + (k : ℝ) := by
          push_cast; ring
        change ((N₀ + k + 1 : ℕ) : ℝ) ≤ s
        linarith
      · have hfl : s - ((N₀ + 1 : ℕ) : ℝ) < (k : ℝ) + 1 :=
          Nat.lt_floor_add_one (s - ((N₀ + 1 : ℕ) : ℝ))
        have hcast : ((N₀ + k + 2 : ℕ) : ℝ) = ((N₀ + 1 : ℕ) : ℝ) + ((k : ℝ) + 1) := by
          push_cast; ring
        change s < ((N₀ + k + 2 : ℕ) : ℝ)
        linarith
  have hJk_le (k : ℕ) : ∫⁻ s in J k, ENNReal.ofReal (ωf s) ≤
      ENNReal.ofReal (ωf ((N₀ + k : ℕ) + 1)) := by
    have h1 : ∫⁻ s in J k, ENNReal.ofReal (ωf s) ≤
        ∫⁻ _ in J k, ENNReal.ofReal (ωf ((N₀ + k : ℕ) + 1)) := by
      refine setLIntegral_mono' measurableSet_Ico fun s hs ↦ ENNReal.ofReal_le_ofReal ?_
      have ha : (0 : ℝ) ≤ (N₀ + k : ℕ) + 1 := by positivity
      have hs1 : ((N₀ + k : ℕ) + 1 : ℝ) ≤ s := by
        have h : ((N₀ + k + 1 : ℕ) : ℝ) ≤ s := hs.1
        push_cast at h ⊢; linarith
      exact hanti ha (ha.trans hs1) hs1
    have h2 : ∫⁻ _ in J k, ENNReal.ofReal (ωf ((N₀ + k : ℕ) + 1)) =
        ENNReal.ofReal (ωf ((N₀ + k : ℕ) + 1)) := by
      rw [setLIntegral_const, Real.volume_Ico]
      have hlen : ((N₀ + k + 2 : ℕ) : ℝ) - ((N₀ + k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
      rw [hlen, ENNReal.ofReal_one, mul_one]
    exact h1.trans_eq h2
  have htsum_le : (∑' k : ℕ, ∫⁻ s in J k, ENNReal.ofReal (ωf s)) ≤ ENNReal.ofReal B := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun F ↦ ?_
    let K : ℕ := F.sup id + 1
    have hF_sub : F ⊆ Finset.range K := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
    calc
      ∑ k ∈ F, ∫⁻ s in J k, ENNReal.ofReal (ωf s)
        ≤ ∑ k ∈ F, ENNReal.ofReal (ωf ((N₀ + k : ℕ) + 1)) := Finset.sum_le_sum fun k _ ↦ hJk_le k
      _ ≤ ∑ k ∈ Finset.range K, ENNReal.ofReal (ωf ((N₀ + k : ℕ) + 1)) :=
          Finset.sum_le_sum_of_subset hF_sub
      _ = ENNReal.ofReal (∑ k ∈ Finset.range K, ωf ((N₀ + k : ℕ) + 1)) :=
          (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hnn _).symm
      _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (hrange_le K)
  have htot : ∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (ωf s) ≤
      (∫⁻ s in Ico 0 ((N₀ + 1 : ℕ) : ℝ), ENNReal.ofReal (ωf s)) + ENNReal.ofReal B := by
    calc
      ∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (ωf s)
        ≤ (∫⁻ s in Ico 0 ((N₀ + 1 : ℕ) : ℝ), ENNReal.ofReal (ωf s)) +
            ∫⁻ s in ⋃ k : ℕ, J k, ENNReal.ofReal (ωf s) :=
          (lintegral_mono_set hcov).trans (lintegral_union_le _ _ _)
      _ ≤ (∫⁻ s in Ico 0 ((N₀ + 1 : ℕ) : ℝ), ENNReal.ofReal (ωf s)) +
            ∑' k : ℕ, ∫⁻ s in J k, ENNReal.ofReal (ωf s) :=
          add_le_add le_rfl (lintegral_iUnion_le _ _)
      _ ≤ (∫⁻ s in Ico 0 ((N₀ + 1 : ℕ) : ℝ), ENNReal.ofReal (ωf s)) + ENNReal.ofReal B :=
          add_le_add le_rfl htsum_le
  have hfin : (∫⁻ s in Ico 0 ((N₀ + 1 : ℕ) : ℝ), ENNReal.ofReal (ωf s)) + ENNReal.ofReal B < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨setLIntegral_Ico_zero_le_top hanti _,
      ENNReal.ofReal_lt_top⟩
  rw [htop] at htot
  exact (lt_of_lt_of_le hfin htot).false

private def plastockSegTarget {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (y₀ y : F) (s : ℝ) : F :=
  (1 - s) • y₀ + s • y

private def IsPlastockSegLiftOn {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E → F) (x₀ : E) (y : F) (τ : ℝ) (γ : ℝ → E) : Prop :=
  ContinuousOn γ (Icc 0 τ) ∧ γ 0 = x₀ ∧ ∀ s ∈ Icc 0 τ, f (γ s) = plastockSegTarget (f x₀) y s

private lemma continuous_plastockSegTarget {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (y₀ y : F) : Continuous (plastockSegTarget y₀ y) := by
  unfold plastockSegTarget; fun_prop

private lemma norm_plastockSegTarget_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (y₀ y₁ y₂ : F) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖plastockSegTarget y₀ y₁ s - plastockSegTarget y₀ y₂ s‖ ≤ ‖y₁ - y₂‖ := by
  have hdiff : plastockSegTarget y₀ y₁ s - plastockSegTarget y₀ y₂ s = s • (y₁ - y₂) := by
    unfold plastockSegTarget; module
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hs.2

private lemma hasDerivWithinAt_plastockSegTarget {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (y₀ y : F) (s : ℝ) (t : Set ℝ) :
    HasDerivWithinAt (plastockSegTarget y₀ y) (y - y₀) t s := by
  have hfun : plastockSegTarget y₀ y = AffineMap.lineMap y₀ y := by
    ext r; simp [plastockSegTarget, AffineMap.lineMap_apply_module, sub_smul]
  exact hfun ▸ AffineMap.hasDerivWithinAt_lineMap

private lemma eqOn_lifts_of_isLocalHomeomorph_plastock {X Y : Type*} [TopologicalSpace X]
    [T2Space X] [TopologicalSpace Y] {f : X → Y} (hloc : IsLocalHomeomorph f)
    {I : Set ℝ} (hI : IsPreconnected I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {γ₁ γ₂ : ℝ → X}
    (hγ₁ : ContinuousOn γ₁ I) (hγ₂ : ContinuousOn γ₂ I) (h0 : γ₁ t₀ = γ₂ t₀)
    (heq : ∀ t ∈ I, f (γ₁ t) = f (γ₂ t)) : EqOn γ₁ γ₂ I :=
  (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hloc.isLocallyInjective hI hγ₁ hγ₂ heq ht₀ h0

private lemma hasDerivWithinAt_plastockSegLift {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hd : IsLocalDiffeomorphOn univ f) {f' : E → E ≃L[ℝ] F}
    (hf' : ∀ x : E, HasFDerivAt f (f' x : E →L[ℝ] F) x) {x₀ : E} {y : F} {τ : ℝ} {γ : ℝ → E}
    (hγ : IsPlastockSegLiftOn f x₀ y τ γ) {s : ℝ} (hs : s ∈ Icc 0 τ) :
    HasDerivWithinAt γ (((f' (γ s)).symm : F →L[ℝ] E) (y - f x₀)) (Icc 0 τ) s := by
  have hloc : IsLocalHomeomorph f :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr hd.isLocalHomeomorphOn
  obtain ⟨e, hse, _, hfe, _, _⟩ := (isLocalDiffeomorphOn_iff.mp hd).2 (γ s) (mem_univ _)
  obtain ⟨hf_tgt, he_symm_deriv⟩ := hasFDerivAt_localInverse_of_eqOn e hfe hse (hf' (γ s))
  have hℓ_cont : Continuous (plastockSegTarget (f x₀) y) := continuous_plastockSegTarget (f x₀) y
  have hs_tgt : plastockSegTarget (f x₀) y s ∈ e.target := (hγ.2.2 s hs) ▸ hf_tgt
  obtain ⟨δ, _, hball⟩ := Metric.isOpen_iff.mp (e.open_target.preimage hℓ_cont) s hs_tgt
  let J : Set ℝ := Icc 0 τ ∩ Ioo (s - δ) (s + δ)
  have hJ_pre : IsPreconnected J := ((convex_Icc 0 τ).inter (convex_Ioo _ _)).isPreconnected
  have hsJ : s ∈ J := ⟨hs, by linarith, by linarith⟩
  have hJ_tgt : ∀ u ∈ J, plastockSegTarget (f x₀) y u ∈ e.target := fun u hu ↦
    hball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩))
  have hfg_s : e (γ s) = plastockSegTarget (f x₀) y s := (hfe hse).symm.trans (hγ.2.2 s hs)
  have hcoincide : EqOn γ (fun u ↦ e.symm (plastockSegTarget (f x₀) y u)) J :=
    eqOn_lifts_of_isLocalHomeomorph_plastock hloc hJ_pre hsJ (hγ.1.mono inter_subset_left)
      (e.continuousOn_symm.comp hℓ_cont.continuousOn hJ_tgt) (by rw [← hfg_s, e.left_inv hse])
      fun u hu ↦ (hγ.2.2 u hu.1).trans
        ((e.right_inv (hJ_tgt u hu)).symm.trans (hfe (e.map_target (hJ_tgt u hu))).symm)
  have hJ_nhds : J ∈ 𝓝[Icc 0 τ] s :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith)))
  have he_symm_at : HasFDerivAt e.symm ((f' (γ s)).symm : F →L[ℝ] E)
      (plastockSegTarget (f x₀) y s) := by
    rwa [← hγ.2.2 s hs]
  exact (he_symm_at.comp_hasDerivWithinAt s
    (hasDerivWithinAt_plastockSegTarget (f x₀) y s (Icc 0 τ))).congr_of_eventuallyEq
    (eventually_of_mem hJ_nhds hcoincide) (hcoincide hsJ)

private lemma opNorm_symm_le_inv_modulus {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f' : E → E ≃L[ℝ] F} {R : ℝ} (hR : 0 ≤ R)
    (hω_pos : 0 < invDerivModulus f' R) {x : E} (hx : x ∈ closedBall 0 R) :
    ‖((f' x).symm : F →L[ℝ] E)‖ ≤ (invDerivModulus f' R)⁻¹ := by
  have hle : invDerivModulus f' R ≤ ‖((f' x).symm : F →L[ℝ] E)‖⁻¹ :=
    invDerivModulus_le_inv_norm f' hR hx
  have hinv_pos : 0 < ‖((f' x).symm : F →L[ℝ] E)‖⁻¹ := lt_of_lt_of_le hω_pos hle
  have hnorm_pos : 0 < ‖((f' x).symm : F →L[ℝ] E)‖ := inv_pos.mp hinv_pos
  exact (le_inv_comm₀ hω_pos hnorm_pos).mp hle

private lemma first_hit_ge {g : ℝ → ℝ} {t₀ v : ℝ} (ht₀ : 0 < t₀)
    (hg_cont : ContinuousOn g (Icc 0 t₀)) (hg0 : g 0 < v) (hgt₀ : v ≤ g t₀) :
    let b := sInf (Icc 0 t₀ ∩ g ⁻¹' Ici v)
    b ∈ Ioc 0 t₀ ∧ g b = v ∧ ∀ t ∈ Icc 0 b, g t ≤ v := by
  let S : Set ℝ := Icc 0 t₀ ∩ g ⁻¹' Ici v
  have hS_cl : IsClosed S := hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_ne : S.Nonempty := ⟨t₀, ⟨ht₀.le, le_rfl⟩, hgt₀⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  let b : ℝ := sInf S
  have hb_mem : b ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
  have hb_pos : 0 < b := by
    rcases hb_mem.1.1.eq_or_lt with h0 | hpos
    · have : v ≤ g 0 := h0 ▸ hb_mem.2
      exact absurd this (not_le.mpr hg0)
    · exact hpos
  have hlt_before : ∀ t ∈ Ico 0 b, g t < v := fun t ht ↦ by
    by_contra! hge
    exact ht.2.not_ge (csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans hb_mem.1.2⟩, hge⟩)
  have hle_b : g b ≤ v := by
    have hnhds : (𝓝[Ico 0 b] b).NeBot :=
      nhdsWithin_Ico_eq_nhdsLT hb_pos ▸ nhdsLT_neBot_of_exists_lt ⟨0, hb_pos⟩
    have htend : Tendsto g (𝓝[Ico 0 b] b) (𝓝 (g b)) :=
      (hg_cont b hb_mem.1).tendsto.mono_left
        (nhdsWithin_mono b (fun t ht ↦ ⟨ht.1, ht.2.le.trans hb_mem.1.2⟩))
    exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht ↦ (hlt_before t ht).le)
  refine ⟨⟨hb_pos, hb_mem.1.2⟩, le_antisymm hle_b hb_mem.2, fun t ht ↦ ?_⟩
  rcases ht.2.eq_or_lt with rfl | hlt
  · exact hle_b
  · exact (hlt_before t ⟨ht.1, hlt⟩).le

private lemma last_hit_le {g : ℝ → ℝ} {b u : ℝ} (hb : 0 < b)
    (hg_cont : ContinuousOn g (Icc 0 b)) (hg0 : g 0 ≤ u) (hgb : u < g b) :
    let a := sSup (Icc 0 b ∩ g ⁻¹' Iic u)
    a ∈ Ico 0 b ∧ g a = u ∧ ∀ t ∈ Icc a b, u ≤ g t := by
  let S : Set ℝ := Icc 0 b ∩ g ⁻¹' Iic u
  have hS_cl : IsClosed S := hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, hb.le⟩, hg0⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ ht ↦ ht.1.2⟩
  let a : ℝ := sSup S
  have ha_mem : a ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
  have ha_lt : a < b := by
    rcases ha_mem.1.2.eq_or_lt with h0 | hlt
    · have : g b ≤ u := h0 ▸ ha_mem.2
      exact absurd this (not_le.mpr hgb)
    · exact hlt
  have hgt_after : ∀ t ∈ Ioc a b, u < g t := fun t ht ↦ by
    by_contra! hle
    exact ht.1.not_ge (le_csSup hS_bdd ⟨⟨ha_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩)
  have hge_a : u ≤ g a := by
    have hnhds : (𝓝[Ioc a b] a).NeBot :=
      nhdsWithin_Ioc_eq_nhdsGT ha_lt ▸ nhdsGT_neBot_of_exists_gt ⟨b, ha_lt⟩
    have htend : Tendsto g (𝓝[Ioc a b] a) (𝓝 (g a)) :=
      (hg_cont a ha_mem.1).tendsto.mono_left
        (nhdsWithin_mono a (fun t ht ↦ ⟨ha_mem.1.1.trans ht.1.le, ht.2⟩))
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht ↦ (hgt_after t ht).le)
  refine ⟨⟨ha_mem.1.1, ha_lt⟩, le_antisymm ha_mem.2 hge_a, fun t ht ↦ ?_⟩
  rcases ht.1.eq_or_lt with rfl | hlt
  · exact hge_a
  · exact (hgt_after t ⟨hlt, ht.2⟩).le

private lemma plastock_apriori_norm_lt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hd : IsLocalDiffeomorphOn univ f)
    {f' : E → E ≃L[ℝ] F} (hf' : ∀ x : E, HasFDerivAt f (f' x : E →L[ℝ] F) x)
    (hω_pos : ∀ R : ℝ, 0 ≤ R → 0 < invDerivModulus f' R)
    {x₀ : E} {N₀ : ℕ} (hx₀ : ‖x₀‖ ≤ N₀) {y : F} {L : ℝ} (hL_nn : 0 ≤ L) (hy : ‖y - f x₀‖ ≤ L)
    {M : ℕ} (hN₀M : N₀ < M) (hsum : L < ∑ n ∈ Finset.Ico N₀ M, invDerivModulus f' (n + 1))
    {τ : ℝ} (hτ1 : τ ≤ 1) {γ : ℝ → E} (hγ : IsPlastockSegLiftOn f x₀ y τ γ) :
    ∀ t ∈ Icc 0 τ, ‖γ t‖ < M := by
  intro t₀ ht₀
  by_contra! hgeM
  let g : ℝ → ℝ := fun t ↦ ‖γ t‖
  have hg_cont : ContinuousOn g (Icc 0 t₀) :=
    (continuous_norm.comp_continuousOn hγ.1).mono (Icc_subset_Icc_right ht₀.2)
  have hg0 : g 0 ≤ N₀ := by simpa [g, hγ.2.1] using hx₀
  have ht₀_pos : 0 < t₀ := by
    rcases ht₀.1.eq_or_lt with rfl | hpos
    · have : (M : ℝ) ≤ N₀ := hgeM.trans hg0
      exact (not_le.mpr (Nat.cast_lt.mpr hN₀M) this).elim
    · exact hpos
  let b : ℕ → ℝ := fun n ↦ sInf (Icc 0 t₀ ∩ g ⁻¹' Ici ((n : ℝ) + 1))
  have hb_prop (n : ℕ) (hnN₀ : N₀ ≤ n) (hnM : n < M) :
      b n ∈ Ioc 0 t₀ ∧ g (b n) = (n : ℝ) + 1 ∧ ∀ t ∈ Icc 0 (b n), g t ≤ (n : ℝ) + 1 :=
    first_hit_ge ht₀_pos hg_cont
      (hg0.trans_lt (by exact_mod_cast (by omega : N₀ < n + 1) : (N₀ : ℝ) < (n : ℝ) + 1))
      ((by exact_mod_cast (by omega : n + 1 ≤ M) : (n : ℝ) + 1 ≤ M).trans hgeM)
  let a : ℕ → ℝ := fun n ↦ sSup (Icc 0 (b n) ∩ g ⁻¹' Iic (n : ℝ))
  have ha_prop (n : ℕ) (hnN₀ : N₀ ≤ n) (hnM : n < M) :
      a n ∈ Ico 0 (b n) ∧ g (a n) = n ∧ ∀ t ∈ Icc (a n) (b n), (n : ℝ) ≤ g t := by
    obtain ⟨hbI, hgb, _⟩ := hb_prop n hnN₀ hnM
    exact last_hit_le hbI.1 (hg_cont.mono (Icc_subset_Icc_right hbI.2))
      (hg0.trans (by exact_mod_cast hnN₀)) (by rw [hgb]; linarith)
  have hshell_le (n : ℕ) (hnN₀ : N₀ ≤ n) (hnM : n < M) :
      invDerivModulus f' ((n : ℝ) + 1) ≤ L * (b n - a n) := by
    obtain ⟨hbI, hgb, hble⟩ := hb_prop n hnN₀ hnM
    obtain ⟨haI, hga, _⟩ := ha_prop n hnN₀ hnM
    have hIsub : Icc (a n) (b n) ⊆ Icc 0 τ :=
      Icc_subset_Icc haI.1 (hbI.2.trans ht₀.2)
    have hω_pos_n : 0 < invDerivModulus f' ((n : ℝ) + 1) := hω_pos ((n : ℝ) + 1) (by positivity)
    let C : ℝ := (invDerivModulus f' ((n : ℝ) + 1))⁻¹ * L
    have hderiv_ab : ∀ s ∈ Icc (a n) (b n),
        HasDerivWithinAt γ (((f' (γ s)).symm : F →L[ℝ] E) (y - f x₀))
          (Icc (a n) (b n)) s := fun s hs ↦
      (hasDerivWithinAt_plastockSegLift hd hf' hγ (hIsub hs)).mono hIsub
    have hbd_ab : ∀ s ∈ Icc (a n) (b n),
        ‖((f' (γ s)).symm : F →L[ℝ] E) (y - f x₀)‖ ≤ C := fun s hs ↦ by
      have hs0b : s ∈ Icc 0 (b n) := ⟨haI.1.trans hs.1, hs.2⟩
      have hmem : γ s ∈ closedBall (0 : E) ((n : ℝ) + 1) :=
        mem_closedBall_zero_iff.mpr (hble s hs0b)
      have hop := opNorm_symm_le_inv_modulus (by positivity) hω_pos_n hmem
      calc
        ‖((f' (γ s)).symm : F →L[ℝ] E) (y - f x₀)‖
          ≤ ‖((f' (γ s)).symm : F →L[ℝ] E)‖ * ‖y - f x₀‖ :=
              ((f' (γ s)).symm : F →L[ℝ] E).le_opNorm (y - f x₀)
        _ ≤ (invDerivModulus f' ((n : ℝ) + 1))⁻¹ * L :=
          mul_le_mul hop hy (norm_nonneg _) (by positivity)
    have hmv := (convex_Icc (a n) (b n)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv_ab hbd_ab ⟨haI.2.le, le_rfl⟩ ⟨le_rfl, haI.2.le⟩
    have h1_le : (1 : ℝ) ≤ ‖γ (a n) - γ (b n)‖ := by
      rw [norm_sub_rev]
      have hsub : ‖γ (b n)‖ - ‖γ (a n)‖ ≤ ‖γ (b n) - γ (a n)‖ :=
        norm_sub_norm_le (γ (b n)) (γ (a n))
      have hga' : ‖γ (a n)‖ = n := hga
      have hgb' : ‖γ (b n)‖ = (n : ℝ) + 1 := hgb
      linarith
    have hab_norm : ‖a n - b n‖ = b n - a n := by
      rw [norm_sub_rev, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr haI.2.le)]
    rw [hab_norm] at hmv
    have hC_le : 1 ≤ (invDerivModulus f' ((n : ℝ) + 1))⁻¹ * L * (b n - a n) := h1_le.trans hmv
    have hmul := mul_le_mul_of_nonneg_left hC_le hω_pos_n.le
    rw [mul_one, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hω_pos_n.ne', one_mul] at hmul
    exact hmul
  have hb_le_b_succ (n : ℕ) (hnN₀ : N₀ ≤ n) (hnsuccM : n + 1 < M) : b n ≤ b (n + 1) := by
    refine le_csInf ⟨t₀, ⟨ht₀_pos.le, le_rfl⟩, ?_⟩ ?_
    · change ((n + 1 : ℕ) : ℝ) + 1 ≤ g t₀
      have h1 : (n + 2 : ℕ) ≤ M := hnsuccM
      exact (by exact_mod_cast h1 : ((n + 1 : ℕ) : ℝ) + 1 ≤ M).trans hgeM
    · rintro t ⟨htI, hgt⟩
      refine csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨htI, ?_⟩
      change (n : ℝ) + 1 ≤ g t
      have hle : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
      exact hle.trans hgt
  have hb_le_a_succ (n : ℕ) (hnN₀ : N₀ ≤ n) (hnsuccM : n + 1 < M) : b n ≤ a (n + 1) := by
    obtain ⟨hbI, hgb, _⟩ := hb_prop n hnN₀ (Nat.lt_of_succ_lt hnsuccM)
    refine le_csSup ⟨b (n + 1), fun _ h ↦ h.1.2⟩ ⟨⟨hbI.1.le, hb_le_b_succ n hnN₀ hnsuccM⟩, ?_⟩
    change g (b n) ≤ (n + 1 : ℕ)
    rw [hgb]; push_cast; rfl
  have hsum_shells_le : ∑ n ∈ Finset.Ico N₀ M, (b n - a n) ≤ 1 := by
    have htele (m : ℕ) (hm : m < M - N₀) :
        ∑ n ∈ Finset.Ico N₀ (N₀ + (m + 1)), (b n - a n) ≤ b (N₀ + m) := by
      induction m with
      | zero =>
        simp only [Nat.add_zero, zero_add]
        have hsing : Finset.Ico N₀ (N₀ + 1) = {N₀} := Nat.Ico_succ_singleton N₀
        rw [hsing, Finset.sum_singleton]
        have ha0 : 0 ≤ a N₀ := (ha_prop N₀ le_rfl hN₀M).1.1
        linarith
      | succ k ih =>
        have hsucc_eq : N₀ + (k + 1 + 1) = (N₀ + k + 1) + 1 := by ring
        have hprev_eq : N₀ + (k + 1) = N₀ + k + 1 := by ring
        rw [hsucc_eq, Finset.sum_Ico_succ_top (by omega)]
        have ihk := ih (by omega)
        rw [hprev_eq] at ihk
        have hle_a := hb_le_a_succ (N₀ + k) (by omega) (by omega)
        rw [hprev_eq]
        linarith
    have hMsub : M = N₀ + ((M - N₀ - 1) + 1) := by omega
    have htM := htele (M - N₀ - 1) (by omega)
    rw [← hMsub] at htM
    have hlast_le : b (N₀ + (M - N₀ - 1)) ≤ 1 := by
      have hidx : N₀ + (M - N₀ - 1) = M - 1 := by omega
      rw [hidx]
      exact (hb_prop (M - 1) (by omega) (by omega)).1.2.trans (ht₀.2.trans hτ1)
    exact htM.trans hlast_le
  have hsum_mod_le : ∑ n ∈ Finset.Ico N₀ M, invDerivModulus f' (n + 1) ≤ L := by
    calc
      ∑ n ∈ Finset.Ico N₀ M, invDerivModulus f' (n + 1)
        ≤ ∑ n ∈ Finset.Ico N₀ M, L * (b n - a n) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [Finset.mem_Ico] at hn
          exact hshell_le n hn.1 hn.2
      _ = L * ∑ n ∈ Finset.Ico N₀ M, (b n - a n) := (Finset.mul_sum _ _ _).symm
      _ ≤ L * 1 := mul_le_mul_of_nonneg_left hsum_shells_le hL_nn
      _ = L := mul_one L
  exact absurd hsum_mod_le (not_le.mpr hsum)

private lemma exists_continuousOn_Icc_of_lipschitzOnWith_Ico_plastock {E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E] {τ : ℝ} (hτ : 0 < τ) {γ : ℝ → E} {C : ℝ≥0}
    (hlip : LipschitzOnWith C γ (Ico 0 τ)) :
    ∃ γ' : ℝ → E, ContinuousOn γ' (Icc 0 τ) ∧ EqOn γ' γ (Ico 0 τ) ∧
      Tendsto γ (𝓝[<] τ) (𝓝 (γ' τ)) := by
  classical
  have hle : 𝓝[<] τ ≤ 𝓟 (Ico 0 τ) := le_principal_iff.2 (Ico_mem_nhdsLT hτ)
  have hne : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hτ⟩
  obtain ⟨z, hz⟩ : ∃ z : E, Tendsto γ (𝓝[<] τ) (𝓝 z) :=
    CompleteSpace.complete ((cauchy_nhds.mono' hne inf_le_left).map_of_le
      hlip.uniformContinuousOn hle)
  refine ⟨Function.update γ τ z, fun s hs ↦ ?_,
    fun s hs ↦ Function.update_of_ne hs.2.ne z γ, by simpa using hz⟩
  rcases hs.2.lt_or_eq with hlt | rfl
  · have hnhds : Ico 0 τ =ᶠ[𝓝 s] Icc 0 τ := by
      filter_upwards [Iio_mem_nhds hlt] with u (hu : u < τ)
      exact ⟨fun h ↦ ⟨h.1, h.2.le⟩, fun h ↦ ⟨h.1, hu⟩⟩
    have hmem : Ico 0 τ ∈ 𝓝[Icc 0 τ] s :=
      mem_nhdsWithin.2 ⟨Iio τ, isOpen_Iio, hlt, fun u hu ↦ ⟨hu.2.1, hu.1⟩⟩
    have hc := (continuousWithinAt_congr_set hnhds).1 (hlip.continuousOn s ⟨hs.1, hlt⟩)
    exact hc.congr_of_eventuallyEq
      (eventually_of_mem hmem fun u hu ↦ Function.update_of_ne hu.2.ne z γ)
      (Function.update_of_ne hlt.ne z γ)
  · rw [ContinuousWithinAt, ← insert_right_Ico hτ.le, nhdsWithin_insert, tendsto_sup]
    refine ⟨tendsto_pure_nhds _ _, ?_⟩
    rw [Function.update_self, nhdsWithin_Ico_eq_nhdsLT hτ]
    exact hz.congr' (eventually_of_mem (Ioo_mem_nhdsLT hτ) fun u hu ↦
      (Function.update_of_ne hu.2.ne z γ).symm)

private lemma norm_plastockSegLift_sub_le_of_bound {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hd : IsLocalDiffeomorphOn univ f) {f' : E → E ≃L[ℝ] F}
    (hf' : ∀ x : E, HasFDerivAt f (f' x : E →L[ℝ] F) x) {R : ℝ} (hR : 0 ≤ R)
    (hω_pos : 0 < invDerivModulus f' R) {x₀ : E} {y : F} {τ : ℝ} {γ : ℝ → E}
    (hγ : IsPlastockSegLiftOn f x₀ y τ γ) (hγR : ∀ t ∈ Icc 0 τ, ‖γ t‖ ≤ R)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc 0 τ) (hs₂ : s₂ ∈ Icc 0 τ) :
    ‖γ s₁ - γ s₂‖ ≤ ((invDerivModulus f' R)⁻¹ * ‖y - f x₀‖) * ‖s₁ - s₂‖ := by
  have hderiv : ∀ s ∈ Icc 0 τ,
      HasDerivWithinAt γ (((f' (γ s)).symm : F →L[ℝ] E) (y - f x₀)) (Icc 0 τ) s :=
    fun s hs ↦ hasDerivWithinAt_plastockSegLift hd hf' hγ hs
  have hbound : ∀ s ∈ Icc 0 τ,
      ‖((f' (γ s)).symm : F →L[ℝ] E) (y - f x₀)‖ ≤ (invDerivModulus f' R)⁻¹ * ‖y - f x₀‖ := by
    intro s hs
    have hop := opNorm_symm_le_inv_modulus hR hω_pos (mem_closedBall_zero_iff.mpr (hγR s hs))
    exact ((f' (γ s)).symm : F →L[ℝ] E).le_opNorm (y - f x₀) |>.trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
  exact (convex_Icc 0 τ).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hs₂ hs₁

private lemma exists_plastockSegLift_step {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hd : IsLocalDiffeomorphOn univ f)
    {x₀ : E} {y : F} {τs : ℝ} (hτs_nn : 0 ≤ τs) (hlt : τs < 1) {γs : ℝ → E}
    (hγs : IsPlastockSegLiftOn f x₀ y τs γs) :
    ∃ τ' ∈ Icc (0 : ℝ) 1, τs < τ' ∧ ∃ γext : ℝ → E, IsPlastockSegLiftOn f x₀ y τ' γext := by
  obtain ⟨e, hτse, _, hfe, _, _⟩ := (isLocalDiffeomorphOn_iff.mp hd).2 (γs τs) (mem_univ _)
  have hℓ_cont : Continuous (plastockSegTarget (f x₀) y) := continuous_plastockSegTarget (f x₀) y
  have he_τs : e (γs τs) = plastockSegTarget (f x₀) y τs :=
    (hfe hτse).symm.trans (hγs.2.2 τs ⟨hτs_nn, le_rfl⟩)
  have hτs_tgt : plastockSegTarget (f x₀) y τs ∈ e.target := he_τs ▸ e.map_source hτse
  obtain ⟨δ, hδ_pos, hball⟩ :=
    Metric.isOpen_iff.mp (e.open_target.preimage hℓ_cont) τs hτs_tgt
  let τ' : ℝ := min 1 (τs + δ / 2)
  have hτs_lt_τ' : τs < τ' := lt_min hlt (by linarith)
  have hIcc_tgt : ∀ u ∈ Icc τs τ', plastockSegTarget (f x₀) y u ∈ e.target := fun u hu ↦
    hball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]
      have hu2 : u ≤ τs + δ / 2 := hu.2.trans (min_le_right _ _)
      exact ⟨by linarith [hu.1], by linarith⟩))
  classical
  let γext : ℝ → E := fun u ↦ if u ≤ τs then γs u else e.symm (plastockSegTarget (f x₀) y u)
  have hagree_τs : γs τs = e.symm (plastockSegTarget (f x₀) y τs) := by
    rw [← he_τs, e.left_inv hτse]
  have hγext_cont : ContinuousOn γext (Icc 0 τ') := by
    rw [(Icc_union_Icc_eq_Icc hτs_nn hτs_lt_τ'.le).symm,
      continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
    refine ⟨hγs.1.congr fun u hu ↦ by simp [γext, hu.2],
      (e.continuousOn_symm.comp hℓ_cont.continuousOn hIcc_tgt).congr fun u hu ↦ ?_⟩
    by_cases hle : u ≤ τs
    · have hueq : u = τs := le_antisymm hle hu.1
      subst hueq; simp [γext, hagree_τs]
    · simp [γext, hle]
  refine ⟨τ', ⟨hτs_nn.trans hτs_lt_τ'.le, min_le_left _ _⟩, hτs_lt_τ', γext, hγext_cont,
    by simp [γext, hτs_nn, hγs.2.1], fun u hu ↦ ?_⟩
  by_cases hle : u ≤ τs
  · simp only [γext, hle, ↓reduceIte]; exact hγs.2.2 u ⟨hu.1, hle⟩
  · simp only [γext, hle, ↓reduceIte]
    exact (hfe (e.map_target (hIcc_tgt u ⟨le_of_not_ge hle, hu.2⟩))).trans
      (e.right_inv (hIcc_tgt u ⟨le_of_not_ge hle, hu.2⟩))

private lemma exists_global_plastockSegLift {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hd : IsLocalDiffeomorphOn univ f) {f' : E → E ≃L[ℝ] F}
    (hf' : ∀ x : E, HasFDerivAt f (f' x : E →L[ℝ] F) x)
    (htop : ∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (invDerivModulus f' s) = ⊤) (x₀ : E) (y : F) :
    ∃ γ : ℝ → E, IsPlastockSegLiftOn f x₀ y 1 γ := by
  have hloc : IsLocalHomeomorph f :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr hd.isLocalHomeomorphOn
  have hf_cont : Continuous f := hloc.continuous
  have hω_pos : ∀ R : ℝ, 0 ≤ R → 0 < invDerivModulus f' R := fun R hR ↦
    pos_of_lintegral_Ici_eq_top (invDerivModulus_nonneg f') (antitoneOn_invDerivModulus f') htop hR
  let N₀ : ℕ := Nat.ceil ‖x₀‖
  have hx₀ : ‖x₀‖ ≤ N₀ := Nat.le_ceil ‖x₀‖
  let L : ℝ := ‖y - f x₀‖
  obtain ⟨M, hN₀M, hsum⟩ := exists_sum_Ico_gt_of_lintegral_Ici_eq_top
    (invDerivModulus_nonneg f') (antitoneOn_invDerivModulus f') htop N₀ L
  have hωM_pos : 0 < invDerivModulus f' M := hω_pos M (by positivity)
  let S : Set ℝ := {τ ∈ Icc (0 : ℝ) 1 | ∃ γ : ℝ → E, IsPlastockSegLiftOn f x₀ y τ γ}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, fun _ ↦ x₀, continuousOn_const, rfl,
    fun s hs ↦ by rw [le_antisymm hs.2 hs.1]; simp [plastockSegTarget]⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ hτ ↦ hτ.1.2⟩
  let τs : ℝ := sSup S
  have hτs_nonneg : 0 ≤ τs := le_csSup hS_bdd h0S
  have hτs_le_one : τs ≤ 1 := csSup_le ⟨0, h0S⟩ fun _ hτ ↦ hτ.1.2
  have hτs_mem : τs ∈ S := by
    rcases hτs_nonneg.eq_or_lt with h0 | hpos
    · exact h0 ▸ h0S
    · classical
      have hex_gt : ∀ s ∈ Ico 0 τs, ∃ τ ∈ S, s ≤ τ := fun s hs ↦ by
        by_contra! hlt
        exact hs.2.not_ge (csSup_le ⟨0, h0S⟩ fun τ hτ ↦ (hlt τ hτ).le)
      let τOf : ∀ s : ℝ, s ∈ Ico 0 τs → ℝ := fun s hs ↦ (hex_gt s hs).choose
      let γOf : ∀ s : ℝ, ∀ hs : s ∈ Ico 0 τs, ℝ → E :=
        fun s hs ↦ (hex_gt s hs).choose_spec.1.2.choose
      let γ₀ : ℝ → E := fun s ↦ if hs : s ∈ Ico 0 τs then γOf s hs s else x₀
      have hγ₀_agree : ∀ (τ : ℝ) (γ : ℝ → E) (hτ : 0 ≤ τ) (hγ : IsPlastockSegLiftOn f x₀ y τ γ)
          (s : ℝ) (hs_lt : s ∈ Ico 0 τs) (hs_τ : s ∈ Icc 0 τ), γ₀ s = γ s := by
        intro τ γ hτ hγ s hs_lt hs_τ
        have hspec := (hex_gt s hs_lt).choose_spec
        have hγOf : IsPlastockSegLiftOn f x₀ y (τOf s hs_lt) (γOf s hs_lt) :=
          hspec.1.2.choose_spec
        let m := min (τOf s hs_lt) τ
        have hm1 : Icc 0 m ⊆ Icc 0 (τOf s hs_lt) := Icc_subset_Icc_right (min_le_left _ _)
        have hm2 : Icc 0 m ⊆ Icc 0 τ := Icc_subset_Icc_right (min_le_right _ _)
        have heq_m := eqOn_lifts_of_isLocalHomeomorph_plastock hloc
          (convex_Icc 0 m).isPreconnected ⟨le_rfl, le_min hspec.1.1.1 hτ⟩
          (hγOf.1.mono hm1) (hγ.1.mono hm2) (hγOf.2.1.trans hγ.2.1.symm)
          fun u hu ↦ (hγOf.2.2 u (hm1 hu)).trans (hγ.2.2 u (hm2 hu)).symm
        change (if hs : s ∈ Ico 0 τs then γOf s hs s else x₀) = γ s
        simp only [hs_lt]
        exact heq_m ⟨hs_τ.1, le_min hspec.2 hs_τ.2⟩
      let C : ℝ≥0 := ⟨(invDerivModulus f' M)⁻¹ * L,
        mul_nonneg (inv_nonneg.mpr hωM_pos.le) (norm_nonneg _)⟩
      have hlip_Ico : LipschitzOnWith C γ₀ (Ico 0 τs) := by
        rw [lipschitzOnWith_iff_norm_sub_le]
        intro s₁ hs₁ s₂ hs₂
        obtain ⟨τ₁, hτ₁S, hs₁τ₁⟩ := hex_gt s₁ hs₁
        obtain ⟨τ₂, hτ₂S, hs₂τ₂⟩ := hex_gt s₂ hs₂
        rcases le_total τ₁ τ₂ with h12 | h21
        · obtain ⟨γ₂, hγ₂⟩ := hτ₂S.2
          have hγ₂_bd : ∀ t ∈ Icc 0 τ₂, ‖γ₂ t‖ ≤ M := fun t ht ↦
            (plastock_apriori_norm_lt hd hf' hω_pos hx₀ (norm_nonneg _) le_rfl hN₀M hsum
              hτ₂S.1.2 hγ₂ t ht).le
          rw [hγ₀_agree τ₂ γ₂ hτ₂S.1.1 hγ₂ s₁ hs₁ ⟨hs₁.1, hs₁τ₁.trans h12⟩,
            hγ₀_agree τ₂ γ₂ hτ₂S.1.1 hγ₂ s₂ hs₂ ⟨hs₂.1, hs₂τ₂⟩]
          exact norm_plastockSegLift_sub_le_of_bound hd hf' (by positivity) hωM_pos hγ₂ hγ₂_bd
            ⟨hs₁.1, hs₁τ₁.trans h12⟩ ⟨hs₂.1, hs₂τ₂⟩
        · obtain ⟨γ₁, hγ₁⟩ := hτ₁S.2
          have hγ₁_bd : ∀ t ∈ Icc 0 τ₁, ‖γ₁ t‖ ≤ M := fun t ht ↦
            (plastock_apriori_norm_lt hd hf' hω_pos hx₀ (norm_nonneg _) le_rfl hN₀M hsum
              hτ₁S.1.2 hγ₁ t ht).le
          rw [hγ₀_agree τ₁ γ₁ hτ₁S.1.1 hγ₁ s₁ hs₁ ⟨hs₁.1, hs₁τ₁⟩,
            hγ₀_agree τ₁ γ₁ hτ₁S.1.1 hγ₁ s₂ hs₂ ⟨hs₂.1, hs₂τ₂.trans h21⟩]
          exact norm_plastockSegLift_sub_le_of_bound hd hf' (by positivity) hωM_pos hγ₁ hγ₁_bd
            ⟨hs₁.1, hs₁τ₁⟩ ⟨hs₂.1, hs₂τ₂.trans h21⟩
      obtain ⟨γ', hγ'_cont, hγ'_eq, hγ'_lim⟩ :=
        exists_continuousOn_Icc_of_lipschitzOnWith_Ico_plastock hpos hlip_Ico
      refine ⟨⟨hτs_nonneg, hτs_le_one⟩, γ', hγ'_cont, ?_, fun s hs ↦ ?_⟩
      · obtain ⟨γz, hγz⟩ := h0S.2
        rw [hγ'_eq ⟨le_rfl, hpos⟩, hγ₀_agree 0 γz le_rfl hγz 0 ⟨le_rfl, hpos⟩ ⟨le_rfl, le_rfl⟩,
          hγz.2.1]
      · rcases hs.2.lt_or_eq with hlt | rfl
        · obtain ⟨τ, hτS, hsτ⟩ := hex_gt s ⟨hs.1, hlt⟩
          obtain ⟨γτ, hγτ⟩ := hτS.2
          rw [hγ'_eq ⟨hs.1, hlt⟩, hγ₀_agree τ γτ hτS.1.1 hγτ s ⟨hs.1, hlt⟩ ⟨hs.1, hsτ⟩]
          exact hγτ.2.2 s ⟨hs.1, hsτ⟩
        · have hf_lim : Tendsto (f ∘ γ₀) (𝓝[<] τs) (𝓝 (f (γ' τs))) :=
            (hf_cont.tendsto (γ' τs)).comp hγ'_lim
          have hℓ_lim : Tendsto (plastockSegTarget (f x₀) y) (𝓝[<] τs)
              (𝓝 (plastockSegTarget (f x₀) y τs)) :=
            ((continuous_plastockSegTarget (f x₀) y).tendsto τs).mono_left inf_le_left
          have hfeq_ev : f ∘ γ₀ =ᶠ[𝓝[<] τs] plastockSegTarget (f x₀) y := by
            filter_upwards [Ico_mem_nhdsLT hpos] with u hu
            obtain ⟨τ, hτS, huτ⟩ := hex_gt u hu
            obtain ⟨γτ, hγτ⟩ := hτS.2
            change f (γ₀ u) = plastockSegTarget (f x₀) y u
            rw [hγ₀_agree τ γτ hτS.1.1 hγτ u hu ⟨hu.1, huτ⟩]
            exact hγτ.2.2 u ⟨hu.1, huτ⟩
          have : (𝓝[<] τs).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
          exact tendsto_nhds_unique hf_lim (hℓ_lim.congr' hfeq_ev.symm)
  have hτs_eq_one : τs = 1 := by
    by_contra hne
    obtain ⟨γs, hγs⟩ := hτs_mem.2
    obtain ⟨τ', hτ'I, hlt', γext, hγext⟩ :=
      exists_plastockSegLift_step hd hτs_nonneg (lt_of_le_of_ne hτs_le_one hne) hγs
    exact hlt'.not_ge (le_csSup hS_bdd ⟨hτ'I, γext, hγext⟩)
  exact (hτs_eq_one ▸ hτs_mem).2

private lemma continuousAt_endpoint_of_plastockSegLiftFamily {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hd : IsLocalDiffeomorphOn univ f) {f' : E → E ≃L[ℝ] F}
    (hf' : ∀ x : E, HasFDerivAt f (f' x : E →L[ℝ] F) x)
    (htop : ∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (invDerivModulus f' s) = ⊤)
    {Γ₀ : F → ℝ → E} (hΓ₀ : ∀ y : F, IsPlastockSegLiftOn f 0 y 1 (Γ₀ y)) (y₀ : F) :
    ContinuousAt (fun y : F ↦ Γ₀ y 1) y₀ := by
  have hloc : IsLocalHomeomorph f :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr hd.isLocalHomeomorphOn
  have hω_pos : ∀ R : ℝ, 0 ≤ R → 0 < invDerivModulus f' R := fun R hR ↦
    pos_of_lintegral_Ici_eq_top (invDerivModulus_nonneg f') (antitoneOn_invDerivModulus f') htop hR
  let L : ℝ := ‖y₀ - f 0‖ + 1
  have hL_nn : 0 ≤ L := by positivity
  obtain ⟨M, hMpos, hsum⟩ := exists_sum_Ico_gt_of_lintegral_Ici_eq_top
    (invDerivModulus_nonneg f') (antitoneOn_invDerivModulus f') htop 0 L
  have hωM_pos : 0 < invDerivModulus f' M := hω_pos M (by positivity)
  let K : ℝ := (invDerivModulus f' M)⁻¹ * L
  have hK_nn : 0 ≤ K := mul_nonneg (inv_nonneg.mpr hωM_pos.le) hL_nn
  let I1 : Set ℝ := Icc (0 : ℝ) 1
  have : PreconnectedSpace I1 :=
    isPreconnected_iff_preconnectedSpace.mp (convex_Icc 0 1).isPreconnected
  let T : Set I1 := {t : I1 | ContinuousAt (fun y : F ↦ Γ₀ y t.1) y₀}
  have h0T : (⟨0, le_rfl, zero_le_one⟩ : I1) ∈ T := by
    change ContinuousAt (fun y : F ↦ Γ₀ y 0) y₀
    rw [show (fun y : F ↦ Γ₀ y 0) = fun _ ↦ (0 : E) from funext fun y ↦ (hΓ₀ y).2.1]
    exact continuousAt_const
  have hT_closed : IsClosed T := isClosed_iff_clusterPt.mpr fun t ht_cl ↦ by
    change ContinuousAt (fun y : F ↦ Γ₀ y t.1) y₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hK1_pos : 0 < K + 1 := by positivity
    let η : ℝ := ε / (4 * (K + 1))
    obtain ⟨s, hs_ball, hsT⟩ :=
      clusterPt_principal_iff.mp ht_cl (Metric.ball t η)
        (Metric.ball_mem_nhds t (div_pos hε (by positivity)))
    have hst : ‖(t : ℝ) - s‖ < η := by
      rw [norm_sub_rev]
      simpa [Subtype.dist_eq, dist_eq_norm] using Metric.mem_ball.mp hs_ball
    have hsT_cont : ContinuousAt (fun y : F ↦ Γ₀ y s.1) y₀ := hsT
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hsT_cont (ε / 2) (half_pos hε)
    refine ⟨min δ₁ 1, lt_min hδ₁_pos zero_lt_one, fun y hy ↦ ?_⟩
    have hy_1 : ‖y - y₀‖ < 1 := by simpa [dist_eq_norm] using hy.trans_le (min_le_right _ _)
    have hy_L : ‖y - f 0‖ ≤ L :=
      calc
        ‖y - f 0‖ = ‖(y - y₀) + (y₀ - f 0)‖ := by congr 1; abel
        _ ≤ ‖y - y₀‖ + ‖y₀ - f 0‖ := norm_add_le _ _
        _ ≤ L := by dsimp [L]; linarith
    have hy₀_L : ‖y₀ - f 0‖ ≤ L := by simp [L]
    have hbd_y : ∀ u ∈ Icc 0 1, ‖Γ₀ y u‖ ≤ M := fun u hu ↦
      (plastock_apriori_norm_lt hd hf' hω_pos (by simp : ‖(0 : E)‖ ≤ (0 : ℕ)) hL_nn hy_L
        hMpos hsum le_rfl (hΓ₀ y) u hu).le
    have hbd_y₀ : ∀ u ∈ Icc 0 1, ‖Γ₀ y₀ u‖ ≤ M := fun u hu ↦
      (plastock_apriori_norm_lt hd hf' hω_pos (by simp : ‖(0 : E)‖ ≤ (0 : ℕ)) hL_nn hy₀_L
        hMpos hsum le_rfl (hΓ₀ y₀) u hu).le
    have hlip_y : ‖Γ₀ y t.1 - Γ₀ y s.1‖ ≤ ε / 4 :=
      calc
        ‖Γ₀ y t.1 - Γ₀ y s.1‖
          ≤ ((invDerivModulus f' M)⁻¹ * ‖y - f 0‖) * ‖(t : ℝ) - s‖ :=
            norm_plastockSegLift_sub_le_of_bound hd hf' (by positivity) hωM_pos
              (hΓ₀ y) hbd_y t.2 s.2
        _ ≤ K * η := by
            have h1 : (invDerivModulus f' M)⁻¹ * ‖y - f 0‖ ≤ K :=
              mul_le_mul_of_nonneg_left hy_L (inv_nonneg.mpr hωM_pos.le)
            exact mul_le_mul h1 hst.le (norm_nonneg _) hK_nn
        _ ≤ (K + 1) * η := by gcongr; linarith
        _ = ε / 4 := by simp only [η]; field_simp [hK1_pos.ne']
    have hlip_y₀ : ‖Γ₀ y₀ s.1 - Γ₀ y₀ t.1‖ ≤ ε / 4 :=
      calc
        ‖Γ₀ y₀ s.1 - Γ₀ y₀ t.1‖
          ≤ ((invDerivModulus f' M)⁻¹ * ‖y₀ - f 0‖) * ‖(s : ℝ) - t‖ :=
            norm_plastockSegLift_sub_le_of_bound hd hf' (by positivity) hωM_pos
              (hΓ₀ y₀) hbd_y₀ s.2 t.2
        _ = ((invDerivModulus f' M)⁻¹ * ‖y₀ - f 0‖) * ‖(t : ℝ) - s‖ := by
            rw [norm_sub_rev (s : ℝ) t]
        _ ≤ K * η := by
            have h1 : (invDerivModulus f' M)⁻¹ * ‖y₀ - f 0‖ ≤ K :=
              mul_le_mul_of_nonneg_left hy₀_L (inv_nonneg.mpr hωM_pos.le)
            exact mul_le_mul h1 hst.le (norm_nonneg _) hK_nn
        _ ≤ (K + 1) * η := by gcongr; linarith
        _ = ε / 4 := by simp only [η]; field_simp [hK1_pos.ne']
    have hmid : ‖Γ₀ y s.1 - Γ₀ y₀ s.1‖ < ε / 2 := by
      simpa [dist_eq_norm] using hδ₁ (hy.trans_le (min_le_left _ _))
    rw [dist_eq_norm]
    calc
      ‖Γ₀ y t.1 - Γ₀ y₀ t.1‖ =
          ‖(Γ₀ y t.1 - Γ₀ y s.1) + (Γ₀ y s.1 - Γ₀ y₀ s.1) + (Γ₀ y₀ s.1 - Γ₀ y₀ t.1)‖ := by
        congr 1; abel
      _ ≤ ‖Γ₀ y t.1 - Γ₀ y s.1‖ + ‖Γ₀ y s.1 - Γ₀ y₀ s.1‖ + ‖Γ₀ y₀ s.1 - Γ₀ y₀ t.1‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ < ε / 4 + ε / 2 + ε / 4 := by linarith
      _ = ε := by ring
  have hT_open : IsOpen T := isOpen_iff_mem_nhds.mpr fun t htT ↦ by
    obtain ⟨e, hte, _, hfe, _, _⟩ := (isLocalDiffeomorphOn_iff.mp hd).2 (Γ₀ y₀ t.1) (mem_univ _)
    have he_t : e (Γ₀ y₀ t.1) = plastockSegTarget (f 0) y₀ t.1 :=
      (hfe hte).symm.trans ((hΓ₀ y₀).2.2 t.1 t.2)
    obtain ⟨ρ, hρ_pos, hρ_tgt⟩ :=
      Metric.isOpen_iff.mp e.open_target _ (he_t ▸ e.map_source hte)
    obtain ⟨δs, hδs_pos, hδs⟩ :=
      Metric.continuousAt_iff.mp
        ((continuous_plastockSegTarget (f 0) y₀).continuousAt (x := t.1)) (ρ / 2)
        (half_pos hρ_pos)
    have hVy_src : (fun y : F ↦ Γ₀ y t.1) ⁻¹' e.source ∈ 𝓝 y₀ :=
      htT.preimage_mem_nhds (e.open_source.mem_nhds hte)
    refine Filter.mem_of_superset (Metric.ball_mem_nhds t hδs_pos) fun s hs_ball ↦ ?_
    have hst_lt : ‖(s : ℝ) - t.1‖ < δs := by
      simpa [Subtype.dist_eq, dist_eq_norm] using Metric.mem_ball.mp hs_ball
    have huIcc_sub : uIcc t.1 s.1 ⊆ Icc 0 1 := uIcc_subset_Icc t.2 s.2
    have hV_eq : (fun y : F ↦ Γ₀ y s.1) =ᶠ[𝓝 y₀]
        fun y : F ↦ e.symm (plastockSegTarget (f 0) y s.1) := by
      filter_upwards [hVy_src, Metric.ball_mem_nhds y₀ (half_pos hρ_pos)] with y hy_src hy_ball
      have huIcc_tgt : ∀ u ∈ uIcc t.1 s.1, plastockSegTarget (f 0) y u ∈ e.target := fun u hu ↦ by
        apply hρ_tgt; rw [Metric.mem_ball, dist_eq_norm]
        have hut : dist u t.1 < δs := by
          rw [Real.dist_eq]
          have hle : |u - t.1| ≤ |s.1 - t.1| := by
            rcases mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
              linarith
            · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
              linarith
          exact hle.trans_lt (by simpa [Real.dist_eq] using hst_lt)
        have h1 := norm_plastockSegTarget_sub_le (f 0) y y₀ (huIcc_sub hu)
        have h2 : ‖plastockSegTarget (f 0) y₀ u - plastockSegTarget (f 0) y₀ t.1‖ < ρ / 2 := by
          simpa [dist_eq_norm] using hδs hut
        have hy_lt : ‖y - y₀‖ < ρ / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hy_ball
        calc
          ‖plastockSegTarget (f 0) y u - plastockSegTarget (f 0) y₀ t.1‖
            ≤ ‖plastockSegTarget (f 0) y u - plastockSegTarget (f 0) y₀ u‖ +
                ‖plastockSegTarget (f 0) y₀ u - plastockSegTarget (f 0) y₀ t.1‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < ρ := by linarith
      have hcoinc : EqOn (Γ₀ y) (fun u ↦ e.symm (plastockSegTarget (f 0) y u)) (uIcc t.1 s.1) := by
        refine eqOn_lifts_of_isLocalHomeomorph_plastock hloc isPreconnected_uIcc left_mem_uIcc
          ((hΓ₀ y).1.mono huIcc_sub) ?_ ?_ ?_
        · exact e.continuousOn_symm.comp
            (continuous_plastockSegTarget (f 0) y).continuousOn huIcc_tgt
        · have hft : e (Γ₀ y t.1) = plastockSegTarget (f 0) y t.1 :=
            (hfe hy_src).symm.trans ((hΓ₀ y).2.2 t.1 t.2)
          rw [← hft, e.left_inv hy_src]
        · intro u hu
          exact ((hΓ₀ y).2.2 u (huIcc_sub hu)).trans
            ((e.right_inv (huIcc_tgt u hu)).symm.trans
              (hfe (e.map_target (huIcc_tgt u hu))).symm)
      exact hcoinc right_mem_uIcc
    have hcont_seg_y : Continuous (fun y : F ↦ plastockSegTarget (f 0) y s.1) := by
      simp only [plastockSegTarget]; fun_prop
    have hmem_s : plastockSegTarget (f 0) y₀ s.1 ∈ e.target :=
      hρ_tgt (Metric.mem_ball.mpr ((hδs hst_lt).trans (half_lt_self hρ_pos)))
    have hc_symm : ContinuousAt e.symm (plastockSegTarget (f 0) y₀ s.1) :=
      e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hmem_s)
    exact (ContinuousAt.comp (f := fun y : F ↦ plastockSegTarget (f 0) y s.1)
      hc_symm hcont_seg_y.continuousAt).congr hV_eq.symm
  exact isPreconnected_univ.subset_isClopen ⟨hT_closed, hT_open⟩
    ⟨⟨0, le_rfl, zero_le_one⟩, trivial, h0T⟩ (mem_univ (⟨1, zero_le_one, le_rfl⟩ : I1))

/-- **Plastock–Hadamard–Lévy global inverse theorem**: on an arbitrary complete real normed space
$E$, if $f : E \to F$ satisfies `IsLocalDiffeomorphOn univ f` with Fréchet derivatives
$f'(x) \in E \simeq_L F$ everywhere and the inverse-derivative co-norm modulus diverges in integral,
$\int_0^\infty \omega(s)\,\mathrm{d}s = \infty$, then $f$ is a global diffeomorphism. -/
theorem isGlobalDiffeomorph_of_plastock_integral {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hd : IsLocalDiffeomorphOn univ f) {f' : E → E ≃L[ℝ] F}
    (hf' : ∀ x : E, HasFDerivAt f (f' x : E →L[ℝ] F) x)
    (htop : ∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (invDerivModulus f' s) = ⊤) :
    IsGlobalDiffeomorph f := by
  have hloc : IsLocalHomeomorph f :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr hd.isLocalHomeomorphOn
  have hf_cont : Continuous f := hloc.continuous
  let Γ₀ : F → ℝ → E := fun y ↦
    (exists_global_plastockSegLift hd hf' htop 0 y).choose
  have hΓ₀ : ∀ y : F, IsPlastockSegLiftOn f 0 y 1 (Γ₀ y) := fun y ↦
    (exists_global_plastockSegLift hd hf' htop 0 y).choose_spec
  let g : F → E := fun y ↦ Γ₀ y 1
  have hright : RightInverse g f := fun y ↦ by
    simpa [g, plastockSegTarget] using (hΓ₀ y).2.2 1 ⟨zero_le_one, le_rfl⟩
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun y₀ ↦
    continuousAt_endpoint_of_plastockSegLiftFamily hd hf' htop hΓ₀ y₀
  have hleft : LeftInverse g f := by
    have hg_f0 : g (f 0) = 0 :=
      eqOn_lifts_of_isLocalHomeomorph_plastock hloc (convex_Icc 0 1).isPreconnected
        ⟨le_rfl, zero_le_one⟩ (hΓ₀ (f 0)).1 continuousOn_const (hΓ₀ (f 0)).2.1
        (fun s hs ↦ ((hΓ₀ (f 0)).2.2 s hs).trans (by simp [plastockSegTarget, sub_smul]))
        ⟨zero_le_one, le_rfl⟩
    intro x₁
    let α : ℝ → E := fun r ↦ (1 - r) • (0 : E) + r • x₁
    have hα_cont : Continuous α := by fun_prop
    have heq_α := eqOn_lifts_of_isLocalHomeomorph_plastock hloc (convex_Icc 0 1).isPreconnected
      ⟨le_rfl, zero_le_one⟩ (hg_cont.comp (hf_cont.comp hα_cont)).continuousOn
      hα_cont.continuousOn (by simp [α, hg_f0]) fun r _ ↦ hright (f (α r))
    simpa [α] using heq_α ⟨zero_le_one, le_rfl⟩
  let e_hom : E ≃ₜ F :=
    { toFun := f, invFun := g, left_inv := hleft, right_inv := hright,
      continuous_toFun := hf_cont, continuous_invFun := hg_cont }
  refine isGlobalDiffeomorph_iff.mpr ⟨e_hom, rfl, fun x ↦ (hf' x).differentiableAt, fun y ↦ ?_⟩
  obtain ⟨ex, hxe, _, hfex, _, hdex⟩ := (isLocalDiffeomorphOn_iff.mp hd).2 (g y) (mem_univ _)
  have hgy : ex (g y) = y := (hfex hxe).symm.trans (hright y)
  have hy_tgt : y ∈ ex.target := hgy ▸ ex.map_source hxe
  have hev : (e_hom.symm : F → E) =ᶠ[𝓝 y] ex.symm := by
    filter_upwards [ex.open_target.mem_nhds hy_tgt] with z hz
    have hw_src : ex.symm z ∈ ex.source := ex.map_target hz
    have hfw : f (ex.symm z) = z := (hfex hw_src).trans (ex.right_inv hz)
    calc
      (e_hom.symm : F → E) z = e_hom.symm (f (ex.symm z)) := by rw [hfw]
      _ = ex.symm z := e_hom.left_inv (ex.symm z)
  exact (hdex y hy_tgt).congr_of_eventuallyEq hev

/-- Direct combination of the four-case generalized inverse mapping theorem on `univ` with the
Plastock integral divergence hypothesis. -/
theorem isGlobalDiffeomorph_of_generalizedIMT_of_plastock_integral {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {f' : E → E ≃L[ℝ] F}
    (hf' : ∀ x : E, HasFDerivAt f (f' x : E →L[ℝ] F) x)
    (hcases :
      HasStrongPropAOnAllScales univ univ f ∨
        (IsLocallyWeaklyCompact E ∧ IsWeakWeakContinuousOn univ f ∧
          HasWeaklyContPropAOnAllScales univ univ f) ∨
        (IsLocallyWeaklyCompact E ∧ HasFixedPointProperty E ∧ HasPropAOnAllScales univ univ f) ∨
        (StrictConvexSpace ℝ E ∧ HasQNEPropAOnAllScales univ univ f))
    (htop : ∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (invDerivModulus f' s) = ⊤) :
    IsGlobalDiffeomorph f := by
  have hd : IsLocalDiffeomorphOn univ f :=
    isLocalDiffeomorphOn_generalizedIMT isOpen_univ (fun x _ ↦ ⟨f' x, hf' x⟩)
      (by rcases hcases with h1 | h2 | h3 | h4
          · exact Or.inl ⟨inferInstance, h1⟩
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr h4)))
  exact isGlobalDiffeomorph_of_plastock_integral hd hf' htop

/-- Uniform inverse-derivative bound corollary (Hadamard–Lévy): if $E$ is complete,
`IsLocalDiffeomorphOn univ f` holds with derivatives $f'(x) \in E \simeq_L F$, and
$\|(f'(x))^{-1}\| \le M$ uniformly for some $M > 0$, then the Plastock integral diverges and $f$ is
a global diffeomorphism. -/
theorem isGlobalDiffeomorph_of_norm_symm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hd : IsLocalDiffeomorphOn univ f) {f' : E → E ≃L[ℝ] F}
    (hf' : ∀ x : E, HasFDerivAt f (f' x : E →L[ℝ] F) x) {M : ℝ} (hM : 0 < M)
    (hbd : ∀ x : E, ‖((f' x).symm : F →L[ℝ] E)‖ ≤ M) :
    IsGlobalDiffeomorph f := by
  by_cases hnt : Nontrivial E
  · have hω_ge (s : ℝ) (hs : 0 ≤ s) : M⁻¹ ≤ invDerivModulus f' s := by
      rw [invDerivModulus_of_nonneg f' hs]
      refine le_csInf ⟨_, 0, mem_closedBall_self hs, rfl⟩ ?_
      rintro _ ⟨x, _, rfl⟩
      have hne : ((f' x).symm : F →L[ℝ] E) ≠ 0 := by
        intro h0
        obtain ⟨u, v, huv⟩ := exists_pair_ne E
        have hu := congrArg (fun L : F →L[ℝ] E ↦ L (f' x u)) h0
        have hv := congrArg (fun L : F →L[ℝ] E ↦ L (f' x v)) h0
        change (f' x).symm (f' x u) = 0 at hu
        change (f' x).symm (f' x v) = 0 at hv
        rw [ContinuousLinearEquiv.symm_apply_apply] at hu hv
        exact huv (hu.trans hv.symm)
      exact inv_anti₀ (norm_pos_iff.mpr hne) (hbd x)
    have htop : ∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (invDerivModulus f' s) = ⊤ := by
      rw [eq_top_iff]
      calc
        ⊤ = ENNReal.ofReal M⁻¹ * volume (Ici (0 : ℝ)) := by
          rw [Real.volume_Ici, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hM)).ne']
        _ = ∫⁻ _ in Ici (0 : ℝ), ENNReal.ofReal M⁻¹ := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (invDerivModulus f' s) :=
          setLIntegral_mono' measurableSet_Ici fun s hs ↦
            ENNReal.ofReal_le_ofReal (hω_ge s hs)
    exact isGlobalDiffeomorph_of_plastock_integral hd hf' htop
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hsubF : Subsingleton F := (f' 0).symm.injective.subsingleton
    let e : E ≃ₜ F :=
      { toFun := f, invFun := fun _ ↦ 0,
        left_inv := fun _ ↦ Subsingleton.elim _ _,
        right_inv := fun _ ↦ Subsingleton.elim _ _,
        continuous_toFun := continuous_of_discreteTopology,
        continuous_invFun := continuous_of_discreteTopology }
    exact isGlobalDiffeomorph_iff.mpr ⟨e, rfl, fun x ↦ (hf' x).differentiableAt,
      fun y ↦ differentiableAt_const _⟩

end PlastockGlobalInverse

end Papers.arxiv_2604_10002
