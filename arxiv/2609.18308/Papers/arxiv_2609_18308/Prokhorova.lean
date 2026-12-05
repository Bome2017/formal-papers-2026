module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yicun Zhen, Shouxian Zhu, Shipeng Mao, "An
   efficient and rigorous criterion for the admissible time step of deforming grids in
   generalized Lagrangian and ALE methods", arXiv:2609.18308, https://arxiv.org/abs/2609.18308.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18308.BoundaryReflection
import PaperLib.Analysis.BrouwerDegree.Basic
import Mathlib.Topology.ContinuousOn
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Prokhorova's Covering Criteria and Boundary-Preserving Homotopy Corollary

This module formalizes Prokhorova's finite-fold covering and global homeomorphism criteria for
topological manifolds with boundary, together with their
specialization to boundary-preserving grid deformations
$\phi : [0, s_0] \times \Omega \to \Omega$ that are local homeomorphisms at $s_0$.

## Main declarations

- `Papers.arxiv_2609_18308.prokhorova_isLocalHomeomorph`,
  `Papers.arxiv_2609_18308.prokhorova_mapsTo_interior`,
  `Papers.arxiv_2609_18308.prokhorova_isCoveringMap`,
  `Papers.arxiv_2609_18308.prokhorova_isFiniteCover`,
  `Papers.arxiv_2609_18308.prokhorova_isHomeomorph_of_exists_unique_preimage`,
  `Papers.arxiv_2609_18308.prokhorova_isHomeomorph_of_injOn_boundary`: Theorem (Prokhorova).
- `Papers.arxiv_2609_18308.localHomeomorph_mapsTo_interior_of_mapsTo_frontier`,
  `Papers.arxiv_2609_18308.cor_prokhorova_isHomeomorph`: Corollary 1.

## Source correspondence

Corresponds to `cas-sc-sample.tex` (`arXiv:2609.18308`):

- Section 2, Theorem (`\label{thm: Prokhorova}`, lines 145–154): `prokhorova_isLocalHomeomorph`,
  `prokhorova_isCoveringMap`, `prokhorova_isFiniteCover`,
  `prokhorova_isHomeomorph_of_exists_unique_preimage`,
  `prokhorova_isHomeomorph_of_injOn_boundary`. (Bullet 3 is written informally in the source as
  `(some other conditions that are more complicated and hard to verify)` and is unused in the
  paper; only conditions (1) and (2) are formalized. See `Papers/arxiv_2609_18308/README.md`.)
- Section 2, Corollary 1 (`\label{thm: cor Prokhorova}`, lines 157–170):
  `localHomeomorph_mapsTo_interior_of_mapsTo_frontier`, `cor_prokhorova_isHomeomorph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18308

open Filter Metric Module Set TopologicalSpace Topology
open scoped Manifold

section ProkhorovaTheorem

/-- **Theorem (Prokhorova) — Local homeomorphism step** (`\label{thm: Prokhorova}`, lines
145–154): a continuous boundary-preserving map between `n`-dimensional topological manifolds with
boundary (`n ≠ 0`) that is locally injective on `∂X` and on `X \ ∂X` is a local homeomorphism. -/
theorem prokhorova_isLocalHomeomorph {n : ℕ} [NeZero n]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace n) X] [ChartedSpace (EuclideanHalfSpace n) Y]
    {f : X → Y} (hf_cont : Continuous f)
    (hf_bdry : Set.MapsTo f ((modelWithCornersEuclideanHalfSpace n).boundary X)
      ((modelWithCornersEuclideanHalfSpace n).boundary Y))
    (hf_inj_bdry : IsLocallyInjective
      (((modelWithCornersEuclideanHalfSpace n).boundary X).domRestrict f))
    (hf_inj_int : IsLocallyInjective
      ((Set.univ \ (modelWithCornersEuclideanHalfSpace n).boundary X).domRestrict f)) :
    IsLocalHomeomorph f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  by_cases hx : x ∈ (modelWithCornersEuclideanHalfSpace (m + 1)).boundary X
  · obtain ⟨U, hU_open, hxU, hemb⟩ :=
      exists_openEmbedding_of_boundary hf_cont hf_bdry hf_inj_bdry hf_inj_int hx
    exact ⟨U, hU_open.mem_nhds hxU, hemb⟩
  · obtain ⟨U, hU_open, hxU, hemb⟩ :=
      exists_openEmbedding_of_interior hf_cont hf_inj_int hx
    exact ⟨U, hU_open.mem_nhds hxU, hemb⟩

/-- Under the hypotheses of `prokhorova_isLocalHomeomorph`, `f` maps the manifold interior
`X \ ∂X` into the manifold interior `Y \ ∂Y`. -/
theorem prokhorova_mapsTo_interior {n : ℕ} [NeZero n]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace n) X] [ChartedSpace (EuclideanHalfSpace n) Y]
    {f : X → Y} (hf_cont : Continuous f)
    (hf_bdry : Set.MapsTo f ((modelWithCornersEuclideanHalfSpace n).boundary X)
      ((modelWithCornersEuclideanHalfSpace n).boundary Y))
    (hf_inj_bdry : IsLocallyInjective
      (((modelWithCornersEuclideanHalfSpace n).boundary X).domRestrict f))
    (hf_inj_int : IsLocallyInjective
      ((Set.univ \ (modelWithCornersEuclideanHalfSpace n).boundary X).domRestrict f)) :
    Set.MapsTo f (Set.univ \ (modelWithCornersEuclideanHalfSpace n).boundary X)
      (Set.univ \ (modelWithCornersEuclideanHalfSpace n).boundary Y) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  intro x hx
  refine ⟨Set.mem_univ (f x), ?_⟩
  exact notMem_boundary_of_exists_openEmbedding hf_cont hx.2
    (exists_openEmbedding_of_interior hf_cont hf_inj_int hx.2)

/-- **Theorem (Prokhorova) — Covering map conclusion**: under compact
Hausdorff source and Hausdorff target, `f` is a covering map. -/
theorem prokhorova_isCoveringMap {n : ℕ} [NeZero n]
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanHalfSpace n) X] [ChartedSpace (EuclideanHalfSpace n) Y]
    {f : X → Y} (hf_cont : Continuous f)
    (hf_bdry : Set.MapsTo f ((modelWithCornersEuclideanHalfSpace n).boundary X)
      ((modelWithCornersEuclideanHalfSpace n).boundary Y))
    (hf_inj_bdry : IsLocallyInjective
      (((modelWithCornersEuclideanHalfSpace n).boundary X).domRestrict f))
    (hf_inj_int : IsLocallyInjective
      ((Set.univ \ (modelWithCornersEuclideanHalfSpace n).boundary X).domRestrict f)) :
    IsCoveringMap f :=
  isCoveringMap_of_isLocalHomeomorph_compact
    (prokhorova_isLocalHomeomorph hf_cont hf_bdry hf_inj_bdry hf_inj_int)

/-- **Theorem (Prokhorova) — Finite-fold covering** (`\label{thm: Prokhorova}`, lines 145–147):
if `X` is compact connected, `Y` is connected, and `f` satisfies the boundary-preserving local
injectivity hypotheses, then `f` is a surjective finite-fold covering (`TauCeti.IsFiniteCover f`).
-/
theorem prokhorova_isFiniteCover {n : ℕ} [NeZero n]
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
    [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanHalfSpace n) X] [ChartedSpace (EuclideanHalfSpace n) Y]
    {f : X → Y} (hf_cont : Continuous f)
    (hf_bdry : Set.MapsTo f ((modelWithCornersEuclideanHalfSpace n).boundary X)
      ((modelWithCornersEuclideanHalfSpace n).boundary Y))
    (hf_inj_bdry : IsLocallyInjective
      (((modelWithCornersEuclideanHalfSpace n).boundary X).domRestrict f))
    (hf_inj_int : IsLocallyInjective
      ((Set.univ \ (modelWithCornersEuclideanHalfSpace n).boundary X).domRestrict f)) :
    TauCeti.IsFiniteCover f :=
  isFiniteCover_of_isLocalHomeomorph_compact
    (prokhorova_isLocalHomeomorph hf_cont hf_bdry hf_inj_bdry hf_inj_int)

/-- **Theorem (Prokhorova), condition (1)** (`\label{thm: Prokhorova}`, line 150): if in
addition there exists `y ∈ Y` such that `Nat.card (f ⁻¹' {y}) = 1`, then `f` is a global
homeomorphism. -/
theorem prokhorova_isHomeomorph_of_exists_unique_preimage {n : ℕ} [NeZero n]
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanHalfSpace n) X] [ChartedSpace (EuclideanHalfSpace n) Y]
    {f : X → Y} (hf_cont : Continuous f)
    (hf_bdry : Set.MapsTo f ((modelWithCornersEuclideanHalfSpace n).boundary X)
      ((modelWithCornersEuclideanHalfSpace n).boundary Y))
    (hf_inj_bdry : IsLocallyInjective
      (((modelWithCornersEuclideanHalfSpace n).boundary X).domRestrict f))
    (hf_inj_int : IsLocallyInjective
      ((Set.univ \ (modelWithCornersEuclideanHalfSpace n).boundary X).domRestrict f))
    (h1 : ∃ y : Y, Nat.card (f ⁻¹' {y}) = 1) :
    IsHomeomorph f :=
  isHomeomorph_of_isLocalHomeomorph_of_exists_unique_preimage
    (prokhorova_isLocalHomeomorph hf_cont hf_bdry hf_inj_bdry hf_inj_int) h1

/-- **Theorem (Prokhorova), condition (2)** (`\label{thm: Prokhorova}`, line 151): if in
addition `∂X` is nonempty (hence `∂Y` is nonempty via `hf_bdry`) and `f` is injective on `∂X`,
then `f` is a global homeomorphism. -/
theorem prokhorova_isHomeomorph_of_injOn_boundary {n : ℕ} [NeZero n]
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanHalfSpace n) X] [ChartedSpace (EuclideanHalfSpace n) Y]
    {f : X → Y} (hf_cont : Continuous f)
    (hf_bdry : Set.MapsTo f ((modelWithCornersEuclideanHalfSpace n).boundary X)
      ((modelWithCornersEuclideanHalfSpace n).boundary Y))
    (hf_inj_bdry : IsLocallyInjective
      (((modelWithCornersEuclideanHalfSpace n).boundary X).domRestrict f))
    (hf_inj_int : IsLocallyInjective
      ((Set.univ \ (modelWithCornersEuclideanHalfSpace n).boundary X).domRestrict f))
    (hbdry_ne : ((modelWithCornersEuclideanHalfSpace n).boundary X).Nonempty)
    (hinj_bdry : Set.InjOn f ((modelWithCornersEuclideanHalfSpace n).boundary X)) :
    IsHomeomorph f := by
  obtain ⟨x₀, hx₀⟩ := hbdry_ne
  have hy₀ : f x₀ ∈ (modelWithCornersEuclideanHalfSpace n).boundary Y := hf_bdry hx₀
  have hmaps_int := prokhorova_mapsTo_interior hf_cont hf_bdry hf_inj_bdry hf_inj_int
  have hfib_eq : f ⁻¹' {f x₀} = {x₀} := by
    ext x
    constructor
    · intro hfx
      have hx_bdry : x ∈ (modelWithCornersEuclideanHalfSpace n).boundary X := by
        by_contra hx_nint
        exact (hmaps_int ⟨Set.mem_univ x, hx_nint⟩).2 (hfx ▸ hy₀)
      exact hinj_bdry hx_bdry hx₀ hfx
    · intro hxeq
      exact hxeq ▸ rfl
  refine prokhorova_isHomeomorph_of_exists_unique_preimage hf_cont hf_bdry hf_inj_bdry hf_inj_int
    ⟨f x₀, ?_⟩
  rw [hfib_eq]
  exact Nat.card_unique

end ProkhorovaTheorem

section CorollaryOne

/-- Any local homeomorphism `g : Ω → Ω` preserves `interior Ω` (by Invariance of Domain). -/
theorem localHomeomorph_mapsTo_interior_of_mapsTo_frontier {d : ℕ} {Ω : Set (Euc d)}
    {f : Euc d → Euc d} (hmaps : Set.MapsTo f Ω Ω)
    (hloc : IsLocalHomeomorph (hmaps.restrict f Ω Ω)) :
    Set.MapsTo f (interior Ω) (interior Ω) := by
  intro x hx
  let g := hmaps.restrict f Ω Ω
  obtain ⟨e, hx_src, he_eq⟩ := hloc ⟨x, interior_subset hx⟩
  obtain ⟨O, hO_open, hO_eq⟩ := isOpen_induced_iff.mp e.open_source
  let B : Set (Euc d) := O ∩ interior Ω
  have hB_open : IsOpen B := hO_open.inter isOpen_interior
  have hB_sub_int : B ⊆ interior Ω := inter_subset_right
  have hxB : x ∈ B := by
    refine ⟨?_, hx⟩
    change (⟨x, interior_subset hx⟩ : Ω) ∈ Subtype.val ⁻¹' O
    rwa [hO_eq]
  have hfB_cont : ContinuousOn f B := by
    have hg_cont : Continuous g := hloc.continuous
    rw [continuousOn_iff_continuous_domRestrict]
    let j : B → Ω := fun z ↦ ⟨z.1, interior_subset (hB_sub_int z.2)⟩
    have hj_cont : Continuous j := continuous_subtype_val.subtype_mk _
    exact continuous_subtype_val.comp (hg_cont.comp hj_cont)
  have hfB_inj : Set.InjOn f B := by
    intro a ha b hb hab
    have ha_src : (⟨a, interior_subset (hB_sub_int ha)⟩ : Ω) ∈ e.source := hO_eq ▸ ha.1
    have hb_src : (⟨b, interior_subset (hB_sub_int hb)⟩ : Ω) ∈ e.source := hO_eq ▸ hb.1
    have hg_eq : g ⟨a, interior_subset (hB_sub_int ha)⟩ =
        g ⟨b, interior_subset (hB_sub_int hb)⟩ := Subtype.ext hab
    have he1 := congrFun he_eq ⟨a, interior_subset (hB_sub_int ha)⟩
    have he2 := congrFun he_eq ⟨b, interior_subset (hB_sub_int hb)⟩
    have he_inj := e.injOn ha_src hb_src (he1.symm.trans (hg_eq.trans he2))
    exact congrArg Subtype.val he_inj
  have himg_open : IsOpen (f '' B) :=
    hB_open.image_of_continuousOn_of_injOn (E := Euc d) (F := Euc d) hfB_cont hfB_inj rfl
  have himg_sub : f '' B ⊆ Ω := by
    rintro _ ⟨z, hz, rfl⟩
    exact hmaps (interior_subset (hB_sub_int hz))
  exact interior_maximal himg_sub himg_open ⟨x, hxB, rfl⟩

/-- **Corollary 1** (`\label{thm: cor Prokhorova}`, lines 157–170): if `Ω` is a compact domain and
`ϕ : ℝ → Euc d → Euc d` is a continuous boundary-preserving deformation on `[0, s₀] × Ω` with
`ϕ 0 = id` on `Ω` whose time-`s₀` map `Ω → Ω` is a local homeomorphism, then `ϕ s₀ : Ω → Ω` is a
global homeomorphism. -/
theorem cor_prokhorova_isHomeomorph {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsCompactDomain Ω)
    {s₀ : ℝ} (hs₀ : 0 < s₀) {ϕ : ℝ → Euc d → Euc d}
    (hcont : ContinuousOn (Function.uncurry ϕ) (Set.Icc 0 s₀ ×ˢ Ω))
    (hmaps : ∀ s ∈ Set.Icc 0 s₀, Set.MapsTo (ϕ s) Ω Ω)
    (hfr : ∀ s ∈ Set.Icc 0 s₀, Set.MapsTo (ϕ s) (frontier Ω) (frontier Ω))
    (hid : ∀ x ∈ Ω, ϕ 0 x = x)
    (hloc : IsLocalHomeomorph ((hmaps s₀ (Set.right_mem_Icc.mpr hs₀.le)).restrict (ϕ s₀) Ω Ω)) :
    IsHomeomorph ((hmaps s₀ (Set.right_mem_Icc.mpr hs₀.le)).restrict (ϕ s₀) Ω Ω) := by
  have : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ.isCompact
  have : ConnectedSpace Ω := isConnected_iff_connectedSpace.mp hΩ.isConnected
  let hmaps₀ := hmaps s₀ (Set.right_mem_Icc.mpr hs₀.le)
  let g := hmaps₀.restrict (ϕ s₀) Ω Ω
  refine isHomeomorph_of_isLocalHomeomorph_of_exists_unique_preimage hloc ?_
  obtain ⟨y₀, hy₀⟩ := hΩ.nonempty_interior
  let W : Opens (Euc d) := ⟨interior Ω, isOpen_interior⟩
  have hW_bdd : Bornology.IsBounded (W : Set (Euc d)) :=
    hΩ.isCompact.isBounded.subset interior_subset
  have hclW : closure (W : Set (Euc d)) = Ω := hΩ.closure_interior
  have hfrW : frontier (W : Set (Euc d)) = frontier Ω := by
    change frontier (interior Ω) = frontier Ω
    rw [frontier, hΩ.closure_interior, interior_interior, ← hΩ.frontier_eq_diff_interior]
  have hy₀_nfr : y₀ ∉ frontier Ω := by
    rw [hΩ.frontier_eq_diff_interior]
    exact fun h ↦ h.2 hy₀
  let H : ℝ × Euc d → Euc d := fun p ↦ ϕ (p.1 * s₀) p.2
  have hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ closure (W : Set (Euc d))) := by
    rw [hclW]
    refine hcont.comp ((continuousOn_fst.mul continuousOn_const).prodMk continuousOn_snd) ?_
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨⟨mul_nonneg ht.1 hs₀.le, mul_le_of_le_one_left hs₀.le ht.2⟩, hx⟩
  have hH_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier (W : Set (Euc d)), H (t, x) ≠ y₀ := by
    intro t ht x hx heq
    rw [hfrW] at hx
    have hts : t * s₀ ∈ Set.Icc 0 s₀ := ⟨mul_nonneg ht.1 hs₀.le, mul_le_of_le_one_left hs₀.le ht.2⟩
    exact hy₀_nfr (heq ▸ hfr (t * s₀) hts hx)
  have hhom := TauCeti.brouwerDegree_eq_of_homotopyOn W.isOpen hW_bdd hH_cont hH_ne
  have h0_deg : TauCeti.brouwerDegree (fun x ↦ H (0, x)) W y₀ = 1 := by
    have h0_eq : Set.EqOn (fun x ↦ H (0, x)) id (W : Set (Euc d)) := fun x hx ↦ by
      simp [H, hid x (interior_subset hx)]
    rw [TauCeti.brouwerDegree_congr_on h0_eq]
    exact TauCeti.brouwerDegree_id_of_mem W.isOpen hy₀
  have h1_eq : Set.EqOn (fun x ↦ H (1, x)) (ϕ s₀) (W : Set (Euc d)) := fun x _ ↦ by
    simp [H]
  have hdeg_total : TauCeti.brouwerDegree (ϕ s₀) W y₀ = 1 := by
    rw [← TauCeti.brouwerDegree_congr_on h1_eq, ← hhom, h0_deg]
  have hf_cl : ContinuousOn (ϕ s₀) (closure (W : Set (Euc d))) := by
    rw [hclW]
    exact hcont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨Set.right_mem_Icc.mpr hs₀.le, hx⟩
  have hy₀_nfr_img : y₀ ∉ ϕ s₀ '' frontier (W : Set (Euc d)) := by
    rintro ⟨x, hx, rfl⟩
    rw [hfrW] at hx
    exact hy₀_nfr (hfr s₀ (Set.right_mem_Icc.mpr hs₀.le) hx)
  have hlocW : IsLocalHomeomorphOn ((W : Set (Euc d)).domRestrict (ϕ s₀)) Set.univ := by
    refine (isLocalHomeomorph_domRestrict_of_forall_openEmbedding fun z hz ↦ ?_).isLocalHomeomorphOn
    obtain ⟨e, hz_src, he_eq⟩ := hloc ⟨z, interior_subset hz⟩
    obtain ⟨O, hO_open, hO_eq⟩ := isOpen_induced_iff.mp e.open_source
    let B : Set (Euc d) := O ∩ interior Ω
    have hB_open : IsOpen B := hO_open.inter isOpen_interior
    have hB_sub : B ⊆ (W : Set (Euc d)) := inter_subset_right
    have hzB : z ∈ B := by
      refine ⟨?_, hz⟩
      change (⟨z, interior_subset hz⟩ : Ω) ∈ Subtype.val ⁻¹' O
      rwa [hO_eq]
    have hB_cont : ContinuousOn (ϕ s₀) B := hf_cl.mono (hB_sub.trans subset_closure)
    have hB_inj : Set.InjOn (ϕ s₀) B := by
      intro a ha b hb hab
      have ha_src : (⟨a, interior_subset (hB_sub ha)⟩ : Ω) ∈ e.source := hO_eq ▸ ha.1
      have hb_src : (⟨b, interior_subset (hB_sub hb)⟩ : Ω) ∈ e.source := hO_eq ▸ hb.1
      have hg_eq : g ⟨a, interior_subset (hB_sub ha)⟩ =
          g ⟨b, interior_subset (hB_sub hb)⟩ := Subtype.ext hab
      exact congrArg Subtype.val
        (e.injOn ha_src hb_src
          ((congrFun he_eq _).symm.trans (hg_eq.trans (congrFun he_eq _))))
    exact ⟨B, hB_open, hzB, hB_sub,
      hB_open.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn
        (E := Euc d) (F := Euc d) hB_cont hB_inj rfl⟩
  have hsub := subsingleton_zeros_of_abs_brouwerDegree_eq_one hW_bdd hf_cl hy₀_nfr_img
    (Or.inl hdeg_total) (fun _ hz _ ↦ hz) hΩ.isConnected_interior.isPreconnected
    (hf_cl.mono subset_closure) hlocW
  obtain ⟨x₀, hx₀W, hx₀_eq⟩ :=
    TauCeti.exists_mem_and_eq_of_brouwerDegree_ne_zero (by rw [hdeg_total]; exact one_ne_zero)
  refine ⟨⟨y₀, interior_subset hy₀⟩, ?_⟩
  have hfib_eq : g ⁻¹' {⟨y₀, interior_subset hy₀⟩} = {⟨x₀, interior_subset hx₀W⟩} := by
    ext ⟨z, hzΩ⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
    constructor
    · intro hfz
      have hz_int : z ∈ (W : Set (Euc d)) := by
        by_contra hz_nint
        have hz_fr : z ∈ frontier Ω := by
          rw [hΩ.frontier_eq_diff_interior]
          exact ⟨hzΩ, hz_nint⟩
        exact hy₀_nfr (hfz ▸ hfr s₀ (Set.right_mem_Icc.mpr hs₀.le) hz_fr)
      exact hsub ⟨hz_int, hfz⟩ ⟨hx₀W, hx₀_eq⟩
    · intro hzx
      exact hzx ▸ hx₀_eq
  rw [hfib_eq]
  exact Nat.card_unique

end CorollaryOne

end Papers.arxiv_2609_18308
