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

public import Papers.arxiv_2609_18308.Defs
public import PaperLib.Analysis.BrouwerDegree.Basic
public import Mathlib.Topology.IsLocalHomeomorph
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding
public import TauCeti.Topology.Covering.IsFiniteCover
import PaperLib.Topology.Covering.Degree
import Mathlib.Topology.ContinuousOn
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Covering Degree Helpers, Odd Reflection, and Local Index Constancy

This module provides the topological covering, boundary odd-reflection, and homological local-index
constancy machinery used in the proof of Prokhorova's covering criteria and Corollary 1 in
`arXiv:2609.18308`:

1. Compact-domain local homeomorphisms are covering maps, finite covers when target is connected,
   and global homeomorphisms when some fiber has cardinality `1`.
2. Odd reflection across `{u : Euc (m + 1) | u 0 = 0}` extends a continuous injective half-ball
   map preserving the boundary hyperplane to an open embedding on `Metric.ball 0 δ`.
3. On a preconnected open subset of `Euc d` where `f` is locally a homeomorphism, the homological
   local index is constant in `{1, -1}`, forcing uniqueness of preimages when `|brouwerDegree| = 1`.

## Main declarations

- `Papers.arxiv_2609_18308.isCoveringMap_of_isLocalHomeomorph_compact`
- `Papers.arxiv_2609_18308.isFiniteCover_of_isLocalHomeomorph_compact`
- `Papers.arxiv_2609_18308.isHomeomorph_of_isLocalHomeomorph_of_exists_unique_preimage`
- `Papers.arxiv_2609_18308.isLocalHomeomorph_domRestrict_of_forall_openEmbedding`
- `Papers.arxiv_2609_18308.reflectCoordZero`,
  `Papers.arxiv_2609_18308.oddReflectMap`,
  `Papers.arxiv_2609_18308.halfBall_oddReflection_isOpenEmbedding`
- `Papers.arxiv_2609_18308.stdEucOrientation`,
  `Papers.arxiv_2609_18308.opensRestrictMap`,
  `Papers.arxiv_2609_18308.exists_const_localIndex_eq_one_or_neg_one_of_isPreconnected`,
  `Papers.arxiv_2609_18308.subsingleton_zeros_of_abs_brouwerDegree_eq_one`

## Source correspondence

Corresponds to the topological degree and covering ingredients used in Section 2
(`\label{thm: Prokhorova}` and `\label{thm: cor Prokhorova}`, lines 145–170) of
`cas-sc-sample.tex` (`arXiv:2609.18308`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18308

open Filter Metric Module Set TopologicalSpace Topology

section CoveringHelpers

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y]

/-- A local homeomorphism `f : X → Y` from a compact Hausdorff space into a Hausdorff space is a
covering map. -/
theorem isCoveringMap_of_isLocalHomeomorph_compact {f : X → Y} (hf : IsLocalHomeomorph f) :
    IsCoveringMap f :=
  isLocalHomeomorph_iff_isCoveringMap.mp hf

/-- If `X` is nonempty compact Hausdorff, `Y` is connected Hausdorff, and `f : X → Y` is a local
homeomorphism, then `f` is a surjective finite-fold covering (`TauCeti.IsFiniteCover f`). -/
theorem isFiniteCover_of_isLocalHomeomorph_compact [Nonempty X] [ConnectedSpace Y] {f : X → Y}
    (hf : IsLocalHomeomorph f) :
    TauCeti.IsFiniteCover f where
  isCoveringMap := isCoveringMap_of_isLocalHomeomorph_compact hf
  surjective := by
    have hclopen : IsClopen (Set.range f) :=
      ⟨(isCompact_range hf.continuous).isClosed, hf.isOpenMap.isOpen_range⟩
    rw [← Set.range_eq_univ]
    exact hclopen.eq_univ (Set.range_nonempty f)
  finite_fiber y := by
    have hcomp : IsCompact (f ⁻¹' {y}) :=
      (isClosed_singleton.preimage hf.continuous).isCompact
    have hdisc : DiscreteTopology (f ⁻¹' {y}) := by
      refine discreteTopology_iff_isOpen_singleton.mpr ?_
      rintro ⟨x, rfl⟩
      obtain ⟨e, hxU, rfl_e⟩ := hf x
      have heq : (Subtype.val ⁻¹' e.source : Set (f ⁻¹' {f x})) = {⟨x, rfl⟩} := by
        ext ⟨z, hz⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
        refine ⟨fun hzU ↦ e.injOn hzU hxU ?_, fun hzx ↦ hzx ▸ hxU⟩
        have h1 : f z = e z := congrFun rfl_e z
        have h2 : f x = e x := congrFun rfl_e x
        exact h1.symm.trans (hz.trans h2)
      rw [← heq]
      exact e.open_source.preimage continuous_subtype_val
    exact hcomp.finite (isDiscrete_iff_discreteTopology.mpr hdisc)

/-- If `X` is compact Hausdorff, `Y` is connected Hausdorff, `f : X → Y` is a local homeomorphism,
and some fiber `f ⁻¹' {y}` has cardinality `1`, then `f` is a global homeomorphism. -/
theorem isHomeomorph_of_isLocalHomeomorph_of_exists_unique_preimage [ConnectedSpace Y]
    {f : X → Y} (hf : IsLocalHomeomorph f) (h1 : ∃ y : Y, Nat.card (f ⁻¹' {y}) = 1) :
    IsHomeomorph f := by
  obtain ⟨y₀, hy₀⟩ := h1
  have hcov : IsCoveringMap f := isCoveringMap_of_isLocalHomeomorph_compact hf
  refine (hcov.isHomeomorph_iff_degree_eq_one_of_preconnected y₀).mpr ?_
  rw [hcov.degree_apply]
  exact hy₀

end CoveringHelpers

/-- If every point `z ∈ U` admits an open neighborhood `B ⊆ U` on which `f` restricts to an open
embedding, then `U.domRestrict f` is a local homeomorphism. -/
theorem isLocalHomeomorph_domRestrict_of_forall_openEmbedding {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {U : Set X} {f : X → Y}
    (h : ∀ z ∈ U, ∃ B : Set X, IsOpen B ∧ z ∈ B ∧ B ⊆ U ∧ IsOpenEmbedding (B.domRestrict f)) :
    IsLocalHomeomorph (U.domRestrict f) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  rintro ⟨z, hz⟩
  obtain ⟨B, hB_open, hzB, hBU, hemb⟩ := h z hz
  let S : Set U := Subtype.val ⁻¹' B
  refine ⟨S, (hB_open.preimage continuous_subtype_val).mem_nhds hzB, ?_⟩
  let φ : S ≃ₜ B :=
    { toFun := fun p ↦ ⟨p.1.1, p.2⟩
      invFun := fun q ↦ ⟨⟨q.1, hBU q.2⟩, q.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hcomp : S.domRestrict (U.domRestrict f) = (B.domRestrict f) ∘ φ := rfl
  rw [hcomp]
  exact hemb.comp φ.isOpenEmbedding

section OddReflection

/-- Reflection across the zeroth coordinate hyperplane `{u : Euc (m + 1) | u 0 = 0}`. -/
@[expose] noncomputable def reflectCoordZero (m : ℕ) (u : Euc (m + 1)) : Euc (m + 1) :=
  WithLp.toLp 2 fun j : Fin (m + 1) ↦ if j = 0 then -u 0 else u j

/-- Definitional unfolding of `reflectCoordZero`. -/
theorem reflectCoordZero_def (m : ℕ) (u : Euc (m + 1)) :
    reflectCoordZero m u = WithLp.toLp 2 fun j : Fin (m + 1) ↦ if j = 0 then -u 0 else u j :=
  rfl

@[simp]
theorem reflectCoordZero_apply_zero (m : ℕ) (u : Euc (m + 1)) :
    reflectCoordZero m u 0 = -u 0 := by
  simp [reflectCoordZero]

@[simp]
theorem reflectCoordZero_apply_succ (m : ℕ) (u : Euc (m + 1)) (j : Fin m) :
    reflectCoordZero m u j.succ = u j.succ := by
  simp [reflectCoordZero]

@[simp]
theorem reflectCoordZero_involutive (m : ℕ) (u : Euc (m + 1)) :
    reflectCoordZero m (reflectCoordZero m u) = u := by
  ext j
  refine Fin.cases ?_ (fun k ↦ ?_) j <;> simp

@[simp]
theorem reflectCoordZero_eq_self_of_zero {m : ℕ} {u : Euc (m + 1)} (hu : u 0 = 0) :
    reflectCoordZero m u = u := by
  ext j
  refine Fin.cases ?_ (fun k ↦ ?_) j <;> simp [hu]

theorem continuous_reflectCoordZero (m : ℕ) : Continuous (reflectCoordZero m) := by
  rw [continuous_iff_continuousAt]
  intro u
  have hpi : Continuous fun v : Euc (m + 1) ↦ fun j : Fin (m + 1) ↦
      if j = 0 then -v 0 else v j :=
    continuous_pi fun j ↦ by
      by_cases hj : j = 0
      · simp only [hj, ↓reduceIte]
        exact ((PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) 0)).neg
      · simp only [hj, ↓reduceIte]
        exact PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) j
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).comp hpi).continuousAt

theorem norm_reflectCoordZero (m : ℕ) (u : Euc (m + 1)) :
    ‖reflectCoordZero m u‖ = ‖u‖ := by
  have hsq : ‖reflectCoordZero m u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [reflectCoordZero_apply_zero, reflectCoordZero_apply_succ, Real.norm_eq_abs,
      sq_abs, neg_sq]
  nlinarith [norm_nonneg (reflectCoordZero m u), norm_nonneg u]

/-- Odd reflection extension of a map `g : Euc (m + 1) → Euc (m + 1)` across `{u | u 0 = 0}`. -/
noncomputable def oddReflectMap (m : ℕ) (g : Euc (m + 1) → Euc (m + 1)) (u : Euc (m + 1)) :
    Euc (m + 1) :=
  if 0 ≤ u 0 then g u else reflectCoordZero m (g (reflectCoordZero m u))

theorem oddReflectMap_of_nonneg {m : ℕ} {g : Euc (m + 1) → Euc (m + 1)} {u : Euc (m + 1)}
    (hu : 0 ≤ u 0) : oddReflectMap m g u = g u := by
  simp [oddReflectMap, hu]

theorem oddReflectMap_of_neg {m : ℕ} {g : Euc (m + 1) → Euc (m + 1)} {u : Euc (m + 1)}
    (hu : u 0 < 0) :
    oddReflectMap m g u = reflectCoordZero m (g (reflectCoordZero m u)) := by
  simp [oddReflectMap, not_le.mpr hu]

theorem continuousOn_oddReflectMap_of_continuousOn {m : ℕ} {g : Euc (m + 1) → Euc (m + 1)}
    {U : Set (Euc (m + 1))} (hU : ∀ u ∈ U, reflectCoordZero m u ∈ U)
    (hg : ContinuousOn g {u ∈ U | 0 ≤ u 0})
    (hbdry : ∀ u ∈ U, u 0 = 0 → g u 0 = 0) :
    ContinuousOn (oddReflectMap m g) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  let S₁ : Set U := {p : U | 0 ≤ p.1 0}
  let S₂ : Set U := {p : U | p.1 0 ≤ 0}
  have hS₁ : IsClosed S₁ := isClosed_le continuous_const
    ((PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) 0).comp continuous_subtype_val)
  have hS₂ : IsClosed S₂ := isClosed_le
    ((PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) 0).comp continuous_subtype_val)
    continuous_const
  have hcov : S₁ ∪ S₂ = Set.univ := by
    ext p
    simp [S₁, S₂, le_total]
  rw [← continuousOn_univ, ← hcov, continuousOn_union_iff_of_isClosed hS₁ hS₂]
  constructor
  · have hsub : ContinuousOn (fun p : U ↦ g p.1) S₁ :=
      hg.comp continuous_subtype_val.continuousOn fun p hp ↦ ⟨p.2, hp⟩
    refine hsub.congr fun p hp ↦ ?_
    exact oddReflectMap_of_nonneg hp
  · have href :
        ContinuousOn (fun p : U ↦ reflectCoordZero m (g (reflectCoordZero m p.1))) S₂ := by
      refine (continuous_reflectCoordZero m).continuousOn.comp ?_ (Set.mapsTo_univ _ _)
      refine hg.comp ((continuous_reflectCoordZero m).comp continuous_subtype_val).continuousOn ?_
      intro p hp
      refine ⟨hU p.1 p.2, ?_⟩
      change 0 ≤ reflectCoordZero m p.1 0
      rw [reflectCoordZero_apply_zero]
      exact neg_nonneg.mpr hp
    refine href.congr fun p hp ↦ ?_
    change oddReflectMap m g p.1 = reflectCoordZero m (g (reflectCoordZero m p.1))
    have hp_le : p.1 0 ≤ 0 := hp
    rcases eq_or_lt_of_le hp_le with h0 | hneg
    · rw [oddReflectMap_of_nonneg h0.ge, reflectCoordZero_eq_self_of_zero h0,
        reflectCoordZero_eq_self_of_zero (hbdry p.1 p.2 h0)]
    · exact oddReflectMap_of_neg hneg

/-- Odd reflection turns a continuous injective half-ball map preserving the boundary hyperplane and
nonnegative half-space into an ambient open embedding on `Metric.ball 0 δ`. -/
theorem halfBall_oddReflection_isOpenEmbedding {m : ℕ} {g : Euc (m + 1) → Euc (m + 1)}
    {δ : ℝ} (hg : ContinuousOn g {u ∈ Metric.ball 0 δ | 0 ≤ u 0})
    (hnonneg : ∀ u ∈ Metric.ball 0 δ, 0 ≤ u 0 → 0 ≤ g u 0)
    (hbdry : ∀ u ∈ Metric.ball 0 δ, 0 ≤ u 0 → (u 0 = 0 ↔ g u 0 = 0))
    (hinj : Set.InjOn g {u ∈ Metric.ball 0 δ | 0 ≤ u 0}) :
    IsOpenEmbedding ((Metric.ball (0 : Euc (m + 1)) δ).domRestrict (oddReflectMap m g)) := by
  have hU_ref : ∀ u ∈ Metric.ball (0 : Euc (m + 1)) δ, reflectCoordZero m u ∈ Metric.ball 0 δ := by
    intro u hu
    simpa [Metric.mem_ball, dist_zero_right, norm_reflectCoordZero] using hu
  have hG_cont : ContinuousOn (oddReflectMap m g) (Metric.ball 0 δ) :=
    continuousOn_oddReflectMap_of_continuousOn hU_ref hg
      fun u hu hu0 ↦ (hbdry u hu hu0.ge).mp hu0
  have hG_pos : ∀ u ∈ Metric.ball 0 δ, 0 < u 0 → 0 < oddReflectMap m g u 0 := by
    intro u hu hu_pos
    rw [oddReflectMap_of_nonneg hu_pos.le]
    have hge := hnonneg u hu hu_pos.le
    have hne : g u 0 ≠ 0 := fun h0 ↦ hu_pos.ne' ((hbdry u hu hu_pos.le).mpr h0)
    exact lt_of_le_of_ne hge hne.symm
  have hG_neg : ∀ u ∈ Metric.ball 0 δ, u 0 < 0 → oddReflectMap m g u 0 < 0 := by
    intro u hu hu_neg
    rw [oddReflectMap_of_neg hu_neg, reflectCoordZero_apply_zero]
    have hru_pos : 0 < reflectCoordZero m u 0 := by simp; linarith
    have hge := hnonneg (reflectCoordZero m u) (hU_ref u hu) hru_pos.le
    have hne : g (reflectCoordZero m u) 0 ≠ 0 := fun h0 ↦
      hru_pos.ne' ((hbdry (reflectCoordZero m u) (hU_ref u hu) hru_pos.le).mpr h0)
    linarith [lt_of_le_of_ne hge hne.symm]
  have hG_zero : ∀ u ∈ Metric.ball 0 δ, u 0 = 0 → oddReflectMap m g u 0 = 0 := by
    intro u hu hu0
    rw [oddReflectMap_of_nonneg hu0.ge]
    exact (hbdry u hu hu0.ge).mp hu0
  have hG_inj : Set.InjOn (oddReflectMap m g) (Metric.ball 0 δ) := by
    intro u hu v hv heq
    rcases lt_trichotomy (u 0) 0 with hu_neg | hu0 | hu_pos
    · have hGu_neg : oddReflectMap m g u 0 < 0 := hG_neg u hu hu_neg
      have hGv_neg : oddReflectMap m g v 0 < 0 := by simpa [heq] using hGu_neg
      have hv_neg : v 0 < 0 := by
        by_contra hv_ge
        rcases eq_or_lt_of_le (not_lt.mp hv_ge) with hv0 | hv_pos
        · linarith [hG_zero v hv hv0.symm]
        · linarith [hG_pos v hv hv_pos]
      rw [oddReflectMap_of_neg hu_neg, oddReflectMap_of_neg hv_neg] at heq
      have hgeq : g (reflectCoordZero m u) = g (reflectCoordZero m v) := by
        have h := congrArg (reflectCoordZero m) heq
        simpa using h
      have hreq :=
        hinj ⟨hU_ref u hu, by simp; linarith⟩ ⟨hU_ref v hv, by simp; linarith⟩ hgeq
      have h := congrArg (reflectCoordZero m) hreq
      simpa using h
    · have hGu0 : oddReflectMap m g u 0 = 0 := hG_zero u hu hu0
      have hGv0 : oddReflectMap m g v 0 = 0 := by simpa [heq] using hGu0
      have hv0 : v 0 = 0 := by
        by_contra hv_ne
        rcases lt_or_gt_of_ne hv_ne with hv_neg | hv_pos
        · linarith [hG_neg v hv hv_neg]
        · linarith [hG_pos v hv hv_pos]
      rw [oddReflectMap_of_nonneg hu0.ge, oddReflectMap_of_nonneg hv0.ge] at heq
      exact hinj ⟨hu, hu0.ge⟩ ⟨hv, hv0.ge⟩ heq
    · have hGu_pos : 0 < oddReflectMap m g u 0 := hG_pos u hu hu_pos
      have hGv_pos : 0 < oddReflectMap m g v 0 := by simpa [heq] using hGu_pos
      have hv_pos : 0 < v 0 := by
        by_contra hv_le
        rcases eq_or_lt_of_le (not_lt.mp hv_le) with hv0 | hv_neg
        · linarith [hG_zero v hv hv0]
        · linarith [hG_neg v hv hv_neg]
      rw [oddReflectMap_of_nonneg hu_pos.le, oddReflectMap_of_nonneg hv_pos.le] at heq
      exact hinj ⟨hu, hu_pos.le⟩ ⟨hv, hv_pos.le⟩ heq
  exact Metric.isOpen_ball.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn
    (E := Euc (m + 1)) (F := Euc (m + 1)) hG_cont hG_inj rfl

end OddReflection

section LocalIndexConstancy

/-- Canonical choice of homological orientation on `Euc d`. -/
noncomputable def stdEucOrientation (d : ℕ) :
    TauCeti.HomologicalOrientation (Euc d) (Euc d) d :=
  (TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := Euc d) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))).some

/-- Bundled continuous map restricting `f : Euc d → Euc d` to an open set `U`. -/
@[expose] noncomputable def opensRestrictMap {d : ℕ} (U : Opens (Euc d)) {f : Euc d → Euc d}
    (hf : ContinuousOn f U) : C(U, Euc d) :=
  ⟨fun x ↦ f x.1, hf.comp_continuous continuous_subtype_val fun x ↦ x.2⟩

private lemma localOrientationEquiv_congr_eq {M N : Type} [TopologicalSpace M]
    [TopologicalSpace N] [T1Space N] {j₁ j₂ : M → N} (h : j₁ = j₂)
    (hj₁ : IsOpenEmbedding j₁) (hj₂ : IsOpenEmbedding j₂) (x : M) (d : ℕ)
    (z : TauCeti.LocalOrientation M x d) :
    HEq (hj₁.localOrientationEquiv x d z) (hj₂.localOrientationEquiv x d z) := by
  subst h
  rfl

private lemma horient_opens_ball {d : ℕ}
    (o : TauCeti.HomologicalOrientation (Euc d) (Euc d) d)
    {U B : Opens (Euc d)} (hBU : (B : Set (Euc d)) ⊆ U)
    {x' : Euc d} (hx'B : x' ∈ (B : Set (Euc d)))
    {W_U : Set U} (hW_U : IsOpen W_U) (hW_U_eq : W_U = Subtype.val ⁻¹' (B : Set (Euc d)))
    (φ : W_U ≃ₜ (Set.univ : Set B))
    (hφ_coe : ∀ p : W_U, (φ p).1.1 = p.1.1) :
    let hx'W : (⟨x', hBU hx'B⟩ : U) ∈ W_U := hW_U_eq ▸ hx'B
    let y : (Set.univ : Set B) := φ ⟨⟨x', hBU hx'B⟩, hx'W⟩
    φ.isOpenEmbedding.localOrientationEquiv ⟨⟨x', hBU hx'B⟩, hx'W⟩ d
      ((hW_U.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨⟨x', hBU hx'B⟩, hx'W⟩ d).symm
        ((o.comap U.isOpenEmbedding') ⟨x', hBU hx'B⟩)) =
      (isOpen_univ.isOpenEmbedding_subtypeVal.localOrientationEquiv y d).symm
        ((o.comap B.isOpenEmbedding') y.1) := by
  intro hx'W y
  let z₀ := (hW_U.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨⟨x', hBU hx'B⟩, hx'W⟩ d).symm
    ((o.comap U.isOpenEmbedding') ⟨x', hBU hx'B⟩)
  apply ((B.isOpenEmbedding'.comp isOpen_univ.isOpenEmbedding_subtypeVal).localOrientationEquiv
    y d).injective
  have hrhs_apply :
      ((B.isOpenEmbedding'.comp isOpen_univ.isOpenEmbedding_subtypeVal).localOrientationEquiv
          y d)
        ((isOpen_univ.isOpenEmbedding_subtypeVal.localOrientationEquiv y d).symm
          ((o.comap B.isOpenEmbedding') y.1)) = o y.1.1 := by
    rw [← Topology.IsOpenEmbedding.localOrientationEquiv_trans
        isOpen_univ.isOpenEmbedding_subtypeVal B.isOpenEmbedding',
      Equiv.trans_apply, Equiv.apply_symm_apply,
      TauCeti.HomologicalOrientation.localOrientationEquiv_comap_apply]
  have htrans := congrArg (fun e ↦ e z₀)
    (Topology.IsOpenEmbedding.localOrientationEquiv_trans φ.isOpenEmbedding
      (B.isOpenEmbedding'.comp isOpen_univ.isOpenEmbedding_subtypeVal)
      ⟨⟨x', hBU hx'B⟩, hx'W⟩ d)
  have hfun_eq :
      ((Subtype.val : B → Euc d) ∘ (Subtype.val : ↥(Set.univ : Set B) → B)) ∘ φ =
        (Subtype.val : U → Euc d) ∘ (Subtype.val : W_U → U) :=
    funext fun p ↦ hφ_coe p
  have hirrel :
      HEq (((B.isOpenEmbedding'.comp isOpen_univ.isOpenEmbedding_subtypeVal).comp
          φ.isOpenEmbedding).localOrientationEquiv ⟨⟨x', hBU hx'B⟩, hx'W⟩ d z₀)
        ((U.isOpenEmbedding'.comp hW_U.isOpenEmbedding_subtypeVal).localOrientationEquiv
          ⟨⟨x', hBU hx'B⟩, hx'W⟩ d z₀) :=
    localOrientationEquiv_congr_eq hfun_eq
      ((B.isOpenEmbedding'.comp isOpen_univ.isOpenEmbedding_subtypeVal).comp φ.isOpenEmbedding)
      (U.isOpenEmbedding'.comp hW_U.isOpenEmbedding_subtypeVal) ⟨⟨x', hBU hx'B⟩, hx'W⟩ d z₀
  have hL : (U.isOpenEmbedding'.comp hW_U.isOpenEmbedding_subtypeVal).localOrientationEquiv
      ⟨⟨x', hBU hx'B⟩, hx'W⟩ d z₀ = o x' := by
    rw [← Topology.IsOpenEmbedding.localOrientationEquiv_trans
        hW_U.isOpenEmbedding_subtypeVal U.isOpenEmbedding', Equiv.trans_apply,
      Equiv.apply_symm_apply, TauCeti.HomologicalOrientation.localOrientationEquiv_comap_apply]
  have hy1 : y.1.1 = x' := hφ_coe ⟨⟨x', hBU hx'B⟩, hx'W⟩
  have ho_eq : HEq (o x') (o y.1.1) := by
    have hcongr : ∀ a b : Euc d, a = b → HEq (o a) (o b) := by
      rintro a b rfl
      rfl
    exact hcongr x' y.1.1 hy1.symm
  have h_total :
      ((B.isOpenEmbedding'.comp isOpen_univ.isOpenEmbedding_subtypeVal).localOrientationEquiv
          y d) (φ.isOpenEmbedding.localOrientationEquiv ⟨⟨x', hBU hx'B⟩, hx'W⟩ d z₀) =
        o y.1.1 :=
    eq_of_heq (((heq_of_eq htrans).trans hirrel).trans ((heq_of_eq hL).trans ho_eq))
  exact h_total.trans hrhs_apply.symm

private lemma localHomologyMap_restrict_univ_congr {d : ℕ}
    (o : TauCeti.HomologicalOrientation (Euc d) (Euc d) d)
    (B : Opens (Euc d)) (g_B : C(B, Euc d)) {v : Euc d}
    {y₁ y₂ : (Set.univ : Set B)} (hy : y₁ = y₂)
    (h₁ : (g_B.restrict Set.univ) ⁻¹' {v} ⊆ {y₁})
    (h₂ : (g_B.restrict Set.univ) ⁻¹' {v} ⊆ {y₂}) :
    TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (g_B.restrict Set.univ) h₁ d
        ((isOpen_univ.isOpenEmbedding_subtypeVal.localOrientationEquiv y₁ d).symm
          ((o.comap B.isOpenEmbedding') y₁.1)).val =
      TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (g_B.restrict Set.univ) h₂ d
        ((isOpen_univ.isOpenEmbedding_subtypeVal.localOrientationEquiv y₂ d).symm
          ((o.comap B.isOpenEmbedding') y₂.1)).val := by
  subst hy
  rfl

private lemma localIndex_opensRestrictMap_eq_brouwerDegree {d : ℕ}
    (o : TauCeti.HomologicalOrientation (Euc d) (Euc d) d)
    {U : Opens (Euc d)} {f : Euc d → Euc d} (hf : ContinuousOn f U)
    {x x' : Euc d} {r : ℝ} (hBU : Metric.ball x r ⊆ U) (hx'B : x' ∈ Metric.ball x r)
    (hinj : Set.InjOn f (Metric.ball x r)) :
    (o.comap U.isOpenEmbedding').localIndex o (opensRestrictMap U hf) ⟨x', hBU hx'B⟩ =
      TauCeti.brouwerDegree f (Metric.ball x r) (f x') := by
  have hd : finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)
  let B : Opens (Euc d) := ⟨Metric.ball x r, Metric.isOpen_ball⟩
  let g_B := opensRestrictMap B (hf.mono hBU)
  have hfib_B : g_B ⁻¹' {f x'} = {⟨x', hx'B⟩} := by
    ext ⟨z, hz⟩
    simp only [g_B, opensRestrictMap, Set.mem_preimage, ContinuousMap.coe_mk,
      Set.mem_singleton_iff, Subtype.ext_iff]
    exact ⟨fun hfz ↦ hinj hz hx'B hfz, fun hzx ↦ hzx ▸ rfl⟩
  rw [TauCeti.brouwerDegree_euclideanSpace_eq_localDegree o Metric.isOpen_ball (hf.mono hBU)]
  change _ = (o.comap B.isOpenEmbedding').localDegree o hd g_B (f x')
  rw [(o.comap B.isOpenEmbedding').localDegree_eq_localIndex o hd hd g_B hfib_B]
  let W_U : Set U := Subtype.val ⁻¹' (B : Set (Euc d))
  have hW_U : IsOpen W_U := B.isOpen.preimage continuous_subtype_val
  have hx'W : (⟨x', hBU hx'B⟩ : U) ∈ W_U := hx'B
  have hW_U_iso : ∀ z ∈ W_U, opensRestrictMap U hf z = f x' → z = ⟨x', hBU hx'B⟩ :=
    fun z hz hfz ↦ Subtype.ext (hinj hz hx'B hfz)
  rw [(o.comap U.isOpenEmbedding').localIndex_eq_iff o hd (opensRestrictMap U hf)
    (y := f x') rfl hW_U hx'W hW_U_iso]
  have hB_iso : ∀ z ∈ (Set.univ : Set B), g_B z = f x' → z = ⟨x', hx'B⟩ :=
    fun z _ hfz ↦ Subtype.ext (hinj z.2 hx'B hfz)
  have hrhs_idx :=
    (o.comap B.isOpenEmbedding').localHomologyMap_restrict_localOrientationEquiv_symm o g_B
      (y := f x') rfl isOpen_univ (Set.mem_univ ⟨x', hx'B⟩) hB_iso
  rw [← hrhs_idx]
  let φ : W_U ≃ₜ (Set.univ : Set B) :=
    { toFun := fun p ↦ ⟨⟨p.1.1, p.2⟩, trivial⟩
      invFun := fun q ↦ ⟨⟨q.1.1, hBU q.1.2⟩, q.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  let jφ : C(W_U, (Set.univ : Set B)) := ⟨φ, φ.isOpenEmbedding.continuous⟩
  have hcomp_map : (opensRestrictMap U hf).restrict W_U = (g_B.restrict Set.univ).comp jφ :=
    ContinuousMap.ext fun _ ↦ rfl
  let y : (Set.univ : Set B) := φ ⟨⟨x', hBU hx'B⟩, hx'W⟩
  have hy_eq : y = ⟨⟨x', hx'B⟩, Set.mem_univ _⟩ := Subtype.ext (Subtype.ext rfl)
  have horient : φ.isOpenEmbedding.localOrientationEquiv ⟨⟨x', hBU hx'B⟩, hx'W⟩ d
      ((hW_U.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨⟨x', hBU hx'B⟩, hx'W⟩ d).symm
        ((o.comap U.isOpenEmbedding') ⟨x', hBU hx'B⟩)) =
      (isOpen_univ.isOpenEmbedding_subtypeVal.localOrientationEquiv y d).symm
        ((o.comap B.isOpenEmbedding') y.1) :=
    horient_opens_ball o hBU hx'B hW_U rfl φ fun _ ↦ rfl
  have hjφ_pre : jφ ⁻¹' {y} ⊆ {⟨⟨x', hBU hx'B⟩, hx'W⟩} := by
    intro p hp
    apply Subtype.ext; apply Subtype.ext
    have hq : φ p = y := Set.mem_singleton_iff.mp hp
    exact congrArg (fun q : (Set.univ : Set B) ↦ q.1.1) hq
  have hmap_iso := φ.isOpenEmbedding.localHomologyMap_localOrientationEquiv_symm
    ⟨⟨x', hBU hx'B⟩, hx'W⟩
    ((isOpen_univ.isOpenEmbedding_subtypeVal.localOrientationEquiv y d).symm
      ((o.comap B.isOpenEmbedding') y.1))
    hjφ_pre
  have hsymm_eq : (φ.isOpenEmbedding.localOrientationEquiv ⟨⟨x', hBU hx'B⟩, hx'W⟩ d).symm
      ((isOpen_univ.isOpenEmbedding_subtypeVal.localOrientationEquiv y d).symm
        ((o.comap B.isOpenEmbedding') y.1)) =
      (hW_U.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨⟨x', hBU hx'B⟩, hx'W⟩ d).symm
        ((o.comap U.isOpenEmbedding') ⟨x', hBU hx'B⟩) :=
    (Equiv.symm_apply_eq _).mpr horient.symm
  rw [hsymm_eq] at hmap_iso
  have hgB_pre_y : (g_B.restrict Set.univ) ⁻¹' {f x'} ⊆ {y} := by
    intro z hz
    rw [hy_eq]
    exact Set.mem_singleton_iff.mpr (Subtype.ext (hB_iso z.1 z.2 (by simpa using hz)))
  have hgB_pre_pt : (g_B.restrict Set.univ) ⁻¹' {f x'} ⊆ {⟨⟨x', hx'B⟩, Set.mem_univ _⟩} :=
    fun z hz ↦ Set.mem_singleton_iff.mpr (Subtype.ext (hB_iso z.1 z.2 (by simpa using hz)))
  have h2 := TauCeti.localHomologyMap_comp (R := ModuleCat.of ℤ (ULift.{0} ℤ)) jφ
    (g_B.restrict Set.univ) hjφ_pre hgB_pre_y d
  have hpre_U : ((opensRestrictMap U hf).restrict W_U) ⁻¹' {f x'} ⊆ {⟨⟨x', hBU hx'B⟩, hx'W⟩} :=
    fun z hz ↦ Subtype.ext (Subtype.ext (hinj z.2 hx'B (by simpa [opensRestrictMap] using hz)))
  have hcomp_eq :=
    (TauCeti.localHomologyMap_congr (ModuleCat.of ℤ (ULift.{0} ℤ)) hcomp_map hpre_U d).trans h2.symm
  have h1 : TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) jφ hjφ_pre d
      ((hW_U.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨⟨x', hBU hx'B⟩, hx'W⟩ d).symm
        ((o.comap U.isOpenEmbedding') ⟨x', hBU hx'B⟩)).val =
      ((isOpen_univ.isOpenEmbedding_subtypeVal.localOrientationEquiv y d).symm
        ((o.comap B.isOpenEmbedding') y.1)).val :=
    hmap_iso
  have h3 := localHomologyMap_restrict_univ_congr o B g_B hy_eq hgB_pre_y hgB_pre_pt
  rw [hcomp_eq, CategoryTheory.ConcreteCategory.comp_apply, h1, h3]

private lemma localIndex_opensRestrictMap_eq_of_mem_inter {d : ℕ}
    (o : TauCeti.HomologicalOrientation (Euc d) (Euc d) d)
    {U V : Opens (Euc d)} {f : Euc d → Euc d} (hfU : ContinuousOn f U) (hfV : ContinuousOn f V)
    {x : Euc d} (hxU : x ∈ (U : Set (Euc d))) (hxV : x ∈ (V : Set (Euc d)))
    {r : ℝ} (hr : 0 < r) (hBU : Metric.ball x r ⊆ U) (hBV : Metric.ball x r ⊆ V)
    (hinj : Set.InjOn f (Metric.ball x r)) :
    (o.comap U.isOpenEmbedding').localIndex o (opensRestrictMap U hfU) ⟨x, hxU⟩ =
      (o.comap V.isOpenEmbedding').localIndex o (opensRestrictMap V hfV) ⟨x, hxV⟩ := by
  have hxB : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  exact (localIndex_opensRestrictMap_eq_brouwerDegree o hfU hBU hxB hinj).trans
    (localIndex_opensRestrictMap_eq_brouwerDegree o hfV hBV hxB hinj).symm

/-- On a preconnected open subset `U ⊆ Euc d` where `f` is locally a homeomorphism,
the homological local index is constant in `{1, -1}`. -/
theorem exists_const_localIndex_eq_one_or_neg_one_of_isPreconnected {d : ℕ}
    (o : TauCeti.HomologicalOrientation (Euc d) (Euc d) d)
    {U : Opens (Euc d)} (hU_conn : IsPreconnected (U : Set (Euc d)))
    {f : Euc d → Euc d} (hf : ContinuousOn f U)
    (hloc : IsLocalHomeomorphOn ((U : Set (Euc d)).domRestrict f) Set.univ) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧
      ∀ x : U, (o.comap U.isOpenEmbedding').localIndex o (opensRestrictMap U hf) x = c := by
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU_conn
  let idx : U → ℤ := fun x ↦
    (o.comap U.isOpenEmbedding').localIndex o (opensRestrictMap U hf) x
  have hlc : IsLocallyConstant idx := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    obtain ⟨e, hxe, rfl_e⟩ := hloc x (Set.mem_univ _)
    obtain ⟨V, hV_open, hUV⟩ := isOpen_induced_iff.mp e.open_source
    have hxV : x.1 ∈ V := by
      have hxe' : x ∈ e.source := hxe
      rw [← hUV] at hxe'
      exact hxe'
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (hV_open.inter U.isOpen) x.1 ⟨hxV, x.2⟩
    have hcb_sub : Metric.closedBall x.1 (r / 2) ⊆ (U : Set (Euc d)) :=
      (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans (hr_sub.trans inter_subset_right)
    have hball_sub_U : Metric.ball x.1 (r / 2) ⊆ (U : Set (Euc d)) :=
      Metric.ball_subset_closedBall.trans hcb_sub
    have hcb_inj : Set.InjOn f (Metric.closedBall x.1 (r / 2)) := by
      intro a ha b hb hab
      have ha_sub : a ∈ V ∩ U := hr_sub (Metric.closedBall_subset_ball (half_lt_self hr_pos) ha)
      have hb_sub : b ∈ V ∩ U := hr_sub (Metric.closedBall_subset_ball (half_lt_self hr_pos) hb)
      have ha_src : (⟨a, ha_sub.2⟩ : U) ∈ e.source := hUV ▸ ha_sub.1
      have hb_src : (⟨b, hb_sub.2⟩ : U) ∈ e.source := hUV ▸ hb_sub.1
      have h1 : f a = e ⟨a, ha_sub.2⟩ := congrArg (fun p ↦ p ⟨a, ha_sub.2⟩) rfl_e
      have h2 : f b = e ⟨b, hb_sub.2⟩ := congrArg (fun p ↦ p ⟨b, hb_sub.2⟩) rfl_e
      exact congrArg Subtype.val (e.injOn ha_src hb_src (h1.symm.trans (hab.trans h2)))
    have hball_inj : Set.InjOn f (Metric.ball x.1 (r / 2)) :=
      hcb_inj.mono Metric.ball_subset_closedBall
    refine ⟨Subtype.val ⁻¹' Metric.ball x.1 (r / 2),
      Metric.isOpen_ball.preimage continuous_subtype_val,
      Metric.mem_ball_self (half_pos hr_pos), fun y hy ↦ ?_⟩
    have hy' : y.1 ∈ Metric.ball x.1 (r / 2) := hy
    have hx' : x.1 ∈ Metric.ball x.1 (r / 2) := Metric.mem_ball_self (half_pos hr_pos)
    have hidy : idx y = TauCeti.brouwerDegree f (Metric.ball x.1 (r / 2)) (f y.1) :=
      localIndex_opensRestrictMap_eq_brouwerDegree o hf hball_sub_U hy' hball_inj
    have hidx : idx x = TauCeti.brouwerDegree f (Metric.ball x.1 (r / 2)) (f x.1) :=
      localIndex_opensRestrictMap_eq_brouwerDegree o hf hball_sub_U hx' hball_inj
    rw [hidy, hidx]
    have hcont_cb : ContinuousOn f (closure (Metric.ball x.1 (r / 2))) :=
      hf.mono (Metric.closure_ball_subset_closedBall.trans hcb_sub)
    let γ : ℝ → Euc d := fun t ↦ (1 - t) • x.1 + t • y.1
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball x.1 (r / 2) := by
      intro t ht
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : γ t - x.1 = t • (y.1 - x.1) := by
        dsimp [γ]
        ext j
        simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      rw [hdiff, norm_smul, Real.norm_of_nonneg ht.1]
      rw [Metric.mem_ball, dist_eq_norm] at hy'
      calc t * ‖y.1 - x.1‖ ≤ 1 * ‖y.1 - x.1‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ = ‖y.1 - x.1‖ := one_mul _
        _ < r / 2 := hy'
    let H : ℝ × Euc d → Euc d := fun p ↦ f p.2 - f (γ p.1)
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hH_cont : ContinuousOn H (Set.Icc 0 1 ×ˢ closure (Metric.ball x.1 (r / 2))) := by
      refine (hcont_cb.comp ((continuous_snd (X := ℝ) (Y := Euc d)).continuousOn
        (s := Set.Icc (0 : ℝ) 1 ×ˢ closure (Metric.ball x.1 (r / 2))))
        fun _ hp ↦ hp.2).sub ?_
      have hγ_fst : ContinuousOn (fun p : ℝ × Euc d ↦ γ p.1)
          (Set.Icc 0 1 ×ˢ closure (Metric.ball x.1 (r / 2))) :=
        (hγ_cont.comp continuous_fst).continuousOn
      exact hcont_cb.comp hγ_fst fun p hp ↦ subset_closure (hγ_mem p.1 hp.1)
    have hH_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ frontier (Metric.ball x.1 (r / 2)),
        H (t, z) ≠ 0 := by
      intro t ht z hz h0
      have hz_cb : z ∈ Metric.closedBall x.1 (r / 2) :=
        Metric.closure_ball_subset_closedBall hz.1
      have hzeq : z = γ t :=
        hcb_inj hz_cb (Metric.ball_subset_closedBall (hγ_mem t ht)) (sub_eq_zero.mp h0)
      rw [hzeq, frontier, Metric.isOpen_ball.interior_eq] at hz
      exact hz.2 (hγ_mem t ht)
    have hhom := TauCeti.brouwerDegree_eq_of_homotopyOn Metric.isOpen_ball Metric.isBounded_ball
      hH_cont hH_ne
    have h0_eq : (fun z ↦ H (0, z)) = fun z ↦ f z - f x.1 := by
      ext z
      have hγ0 : γ 0 = x.1 := by
        dsimp [γ]
        ext j
        simp
      simp [H, hγ0]
    have h1_eq : (fun z ↦ H (1, z)) = fun z ↦ f z - f y.1 := by
      ext z
      have hγ1 : γ 1 = y.1 := by
        dsimp [γ]
        ext j
        simp
      simp [H, hγ1]
    rw [h0_eq, h1_eq, TauCeti.brouwerDegree_sub_const, TauCeti.brouwerDegree_sub_const] at hhom
    exact hhom.symm
  rcases isEmpty_or_nonempty U with h_empty | h_ne
  · exact ⟨1, Or.inl rfl, fun x ↦ (IsEmpty.false x).elim⟩
  · obtain ⟨x₀⟩ := h_ne
    refine ⟨idx x₀, ?_, fun x ↦ hlc.apply_eq_of_preconnectedSpace x x₀⟩
    exact (o.comap U.isOpenEmbedding').localIndex_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn o
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)) (f := opensRestrictMap U hf) hloc
      (Set.mem_univ x₀)

/-- If `W` is bounded open in `Euc d`, `f` is continuous on `closure W` with
`TauCeti.brouwerDegree f W v = ±1`, and every `z ∈ W` with `f z = v` lies in a preconnected open
set `C` on which `f` is locally a homeomorphism, then `{z ∈ W | f z = v}` has at most one element.
-/
theorem subsingleton_zeros_of_abs_brouwerDegree_eq_one {d : ℕ}
    {W C : Opens (Euc d)} (hW_bdd : Bornology.IsBounded (W : Set (Euc d)))
    {f : Euc d → Euc d} (hf_cl : ContinuousOn f (closure W))
    {v : Euc d} (hv_nfr : v ∉ f '' frontier (W : Set (Euc d)))
    (hdeg : TauCeti.brouwerDegree f W v = 1 ∨ TauCeti.brouwerDegree f W v = -1)
    (hzeros_sub : ∀ z ∈ (W : Set (Euc d)), f z = v → z ∈ (C : Set (Euc d)))
    (hC_conn : IsPreconnected (C : Set (Euc d)))
    (hfC : ContinuousOn f C)
    (hlocC : IsLocalHomeomorphOn ((C : Set (Euc d)).domRestrict f) Set.univ) :
    ({z ∈ (W : Set (Euc d)) | f z = v} : Set (Euc d)).Subsingleton := by
  classical
  let o := stdEucOrientation d
  have hd : finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)
  have hfW : ContinuousOn f W := hf_cl.mono subset_closure
  let g_W := opensRestrictMap W hfW
  have hcomp_zeros : IsCompact {z ∈ (W : Set (Euc d)) | f z = v} :=
    TauCeti.isCompact_zeros_of_notMem_image_frontier W.isOpen hW_bdd hf_cl hv_nfr
  have hdisc_zeros : DiscreteTopology {z ∈ (W : Set (Euc d)) | f z = v} := by
    refine discreteTopology_iff_isOpen_singleton.mpr ?_
    rintro ⟨z, hzW, hfz⟩
    obtain ⟨e, hze, rfl_e⟩ := hlocC ⟨z, hzeros_sub z hzW hfz⟩ (Set.mem_univ _)
    obtain ⟨V, hV_open, hUV⟩ := isOpen_induced_iff.mp e.open_source
    have hzV : z ∈ V := by
      have hze' : (⟨z, hzeros_sub z hzW hfz⟩ : C) ∈ e.source := hze
      rw [← hUV] at hze'
      exact hze'
    have heq : (Subtype.val ⁻¹' V : Set {z ∈ (W : Set (Euc d)) | f z = v}) =
        {⟨z, hzW, hfz⟩} := by
      ext ⟨w, hwW, hfw⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
      refine ⟨fun hwV ↦ ?_, fun hwz ↦ hwz ▸ hzV⟩
      have hwC : w ∈ (C : Set (Euc d)) := hzeros_sub w hwW hfw
      have hzC : z ∈ (C : Set (Euc d)) := hzeros_sub z hzW hfz
      have hw_src : (⟨w, hwC⟩ : C) ∈ e.source := hUV ▸ hwV
      have h1 : f w = e ⟨w, hwC⟩ := congrArg (fun p ↦ p ⟨w, hwC⟩) rfl_e
      have h2 : f z = e ⟨z, hzC⟩ := congrArg (fun p ↦ p ⟨z, hzC⟩) rfl_e
      exact congrArg Subtype.val
        (e.injOn hw_src hze (h1.symm.trans (hfw.trans (hfz.symm.trans h2))))
    rw [← heq]
    exact hV_open.preimage continuous_subtype_val
  have hfin_zeros : {z ∈ (W : Set (Euc d)) | f z = v}.Finite :=
    hcomp_zeros.finite (isDiscrete_iff_discreteTopology.mpr hdisc_zeros)
  have hfin_fib : (g_W ⁻¹' {v}).Finite := by
    refine (hfin_zeros.preimage (fun a _ b _ hab ↦ Subtype.ext hab)).subset ?_
    intro z hz
    exact ⟨z.2, hz⟩
  obtain ⟨c, hc_sign, hidxC⟩ :=
    exists_const_localIndex_eq_one_or_neg_one_of_isPreconnected o hC_conn hfC hlocC
  have hsum : TauCeti.brouwerDegree f W v =
      ∑ z ∈ hfin_fib.toFinset,
        (o.comap W.isOpenEmbedding').localIndex o g_W z := by
    rw [TauCeti.brouwerDegree_euclideanSpace_eq_localDegree o W.isOpen hfW v]
    change (o.comap W.isOpenEmbedding').localDegree o hd g_W v = _
    rw [(o.comap W.isOpenEmbedding').localDegree_eq_sum_localIndex o hd hd g_W hfin_fib]
  have hconst_W : ∀ z ∈ hfin_fib.toFinset,
      (o.comap W.isOpenEmbedding').localIndex o g_W z = c := by
    intro z hz
    have hfz : f z.1 = v := (hfin_fib.mem_toFinset.mp hz : g_W z = v)
    have hzC : z.1 ∈ (C : Set (Euc d)) := hzeros_sub z.1 z.2 hfz
    obtain ⟨e, hze, rfl_e⟩ := hlocC ⟨z.1, hzC⟩ (Set.mem_univ _)
    obtain ⟨V, hV_open, hUV⟩ := isOpen_induced_iff.mp e.open_source
    have hzV : z.1 ∈ V := by
      have hze' : (⟨z.1, hzC⟩ : C) ∈ e.source := hze
      rw [← hUV] at hze'
      exact hze'
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.isOpen_iff.mp (hV_open.inter (W.isOpen.inter C.isOpen)) z.1 ⟨hzV, z.2, hzC⟩
    have hBW : Metric.ball z.1 r ⊆ (W : Set (Euc d)) :=
      hr_sub.trans (inter_subset_right.trans inter_subset_left)
    have hBC : Metric.ball z.1 r ⊆ (C : Set (Euc d)) :=
      hr_sub.trans (inter_subset_right.trans inter_subset_right)
    have hB_inj : Set.InjOn f (Metric.ball z.1 r) := by
      intro a ha b hb hab
      have ha_sub := hr_sub ha
      have hb_sub := hr_sub hb
      have ha_src : (⟨a, ha_sub.2.2⟩ : C) ∈ e.source := hUV ▸ ha_sub.1
      have hb_src : (⟨b, hb_sub.2.2⟩ : C) ∈ e.source := hUV ▸ hb_sub.1
      have h1 : f a = e ⟨a, ha_sub.2.2⟩ := congrArg (fun p ↦ p ⟨a, ha_sub.2.2⟩) rfl_e
      have h2 : f b = e ⟨b, hb_sub.2.2⟩ := congrArg (fun p ↦ p ⟨b, hb_sub.2.2⟩) rfl_e
      exact congrArg Subtype.val (e.injOn ha_src hb_src (h1.symm.trans (hab.trans h2)))
    exact (localIndex_opensRestrictMap_eq_of_mem_inter o hfW hfC
      z.2 hzC hr_pos hBW hBC hB_inj).trans (hidxC ⟨z.1, hzC⟩)
  rw [Finset.sum_congr rfl hconst_W, Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard_one : hfin_fib.toFinset.card = 1 := by
    rcases hdeg with h1 | hm1 <;> rcases hc_sign with hc1 | hcm1
    · rw [h1, hc1, mul_one] at hsum; omega
    · rw [h1, hcm1, mul_neg_one] at hsum; omega
    · rw [hm1, hc1, mul_one] at hsum; omega
    · rw [hm1, hcm1, mul_neg_one] at hsum; omega
  obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hcard_one
  intro a ha b hb
  have ha_mem : (⟨a, ha.1⟩ : W) ∈ hfin_fib.toFinset := hfin_fib.mem_toFinset.mpr ha.2
  have hb_mem : (⟨b, hb.1⟩ : W) ∈ hfin_fib.toFinset := hfin_fib.mem_toFinset.mpr hb.2
  rw [hz₀, Finset.mem_singleton] at ha_mem hb_mem
  exact congrArg Subtype.val (ha_mem.trans hb_mem.symm)

end LocalIndexConstancy

end Papers.arxiv_2609_18308
