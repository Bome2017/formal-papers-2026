module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Yang, C. A. Morales, "Topological
   shadowing for linear operators", arXiv:2608.12862 (v1), https://arxiv.org/abs/2608.12862v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Topological.TopologicalShadowing

import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Section 2 Definitions and Metric-Space Lemmas for Topological Shadowing

This module formalizes the metric-space definitions and preliminary lemmas from Section 2 of
Y. Yang and C. A. Morales, *"Topological shadowing for linear operators"* (`arXiv:2608.12862v1`),
on top of `PaperLib.Dynamics.Topological.TopologicalShadowing`:

1. **Continuous tolerance rescaling (`exists_posContinuousMap_dist_lt_of_metric`)**:
   given `α : PositiveContinuousMap X` on a metric space `X`, constructs
   `β : PositiveContinuousMap X` via Lee–Nguyen–Yang Lemma 2.8
   (`Dynamics.exists_posContinuousMap_lt_sInf_ball`) so that `dist x y < β x → dist x y < α y`.
2. **Topological bounded shadowing and bounded-orbit restriction
   (`HasTopologicalBoundedShadowing`, `boundedOrbitSet`, `boundedOrbitRestrict`,
   `HasTopologicalBoundedShadowing.restrict_boundedOrbitSet`)**:
   $\delta$-shadowing of bounded $\delta$-pseudo-orbits, two-sided bounded-orbit locus $E^c_g$,
   and inheritance of topological bounded shadowing by $g|_{E^c}$ when $E^c$ is closed.
3. **Lipeomorphism conjugacy invariance and inverse symmetry
   (`HasTopologicalBoundedShadowing.conj_of_isLipeomorphism`,
   `hasTopologicalBoundedShadowing_conj_iff_of_isLipeomorphism`,
   `HasTopologicalBoundedShadowing.symm`, `hasTopologicalBoundedShadowing_symm_iff`)**:
   conjugacy invariance of topological bounded shadowing under Lipeomorphisms and symmetry under
   passing to the inverse homeomorphism.

## Main declarations

- `Papers.arxiv_2608_12862.exists_posContinuousMap_dist_lt_of_metric`: continuous rescaling
  `dist x y < β x → dist x y < α y` deduced from `β x < sInf (α '' Metric.ball x (β x))`.
- `Papers.arxiv_2608_12862.HasTopologicalBoundedShadowing`: topological bounded shadowing
  property for bijections `X ≃ X`, with `_def`, `@[simp, grind =] _iff`, and `symm`.
- `Papers.arxiv_2608_12862.boundedOrbitSet`, `Papers.arxiv_2608_12862.boundedOrbitRestrict`:
  two-sided bounded-orbit locus `E^c` and restricted self-homeomorphism.
- `Papers.arxiv_2608_12862.HasTopologicalBoundedShadowing.restrict_boundedOrbitSet`: restriction
  of topological bounded shadowing to closed `E^c`.
- `Papers.arxiv_2608_12862.HasTopologicalBoundedShadowing.conj_of_isLipeomorphism`,
  `Papers.arxiv_2608_12862.hasTopologicalBoundedShadowing_conj_iff_of_isLipeomorphism`:
  Lipeomorphism conjugacy invariance of topological bounded shadowing.

## Source correspondence

Corresponds to Section 2 of
`topological_shadowing_for_linear_operators_arxiv1.tex`
(`arXiv:2608.12862v1`):
- `\label{landru}` (lines 199–211):
  `Papers.arxiv_2608_12862.exists_posContinuousMap_dist_lt_of_metric`.
- `\label{preparada}` (lines 232–235, cited from Cousillas Lemma 3.2):
  `Dynamics.hasTopologicalShadowing_iff_hasTopologicalPositiveShadowing`.
- Definition 3 & $E^c_g$ (lines 240–253):
  `Papers.arxiv_2608_12862.HasTopologicalBoundedShadowing`,
  `Papers.arxiv_2608_12862.boundedOrbitSet`,
  `Papers.arxiv_2608_12862.boundedOrbitRestrict`.
- `\label{viva}` (lines 258–296):
  `Papers.arxiv_2608_12862.HasTopologicalBoundedShadowing.restrict_boundedOrbitSet`.
- `\label{horizon}` (lines 307–311):
  `Papers.arxiv_2608_12862.HasTopologicalBoundedShadowing.conj_of_isLipeomorphism`,
  `Papers.arxiv_2608_12862.hasTopologicalBoundedShadowing_conj_iff_of_isLipeomorphism`.

## Formalization Notes

See `README.md#formalization-notes` (Item 1) regarding the intermediate step in the proof of
`\label{viva}` (lines 269–272), where applying $\log$ to $h(y) := \min(\epsilon^c(y), 1)$ need not
produce a bounded function on $E^c$; the proof here uses bounded positive Tietze extension directly
into $(0, \infty)$ (`Dynamics.PositiveContinuousMap.exists_bounded_extension_of_isClosed`), so the
statement holds unchanged.
-/

public section

namespace Papers.arxiv_2608_12862

open Dynamics Filter Function Metric Set Topology
open scoped NNReal Topology

/-! ### 1. Continuous rescaling -/

/-- For every metric space `X` and `α : PositiveContinuousMap X`, there exists
`β : PositiveContinuousMap X` such that `dist x y < β x` implies `dist x y < α y`. -/
theorem exists_posContinuousMap_dist_lt_of_metric {X : Type*} [MetricSpace X]
    (α : PositiveContinuousMap X) :
    ∃ β : PositiveContinuousMap X, ∀ x y : X, dist x y < β x → dist x y < α y := by
  obtain ⟨β, hβ⟩ := exists_posContinuousMap_lt_sInf_ball α
  refine ⟨β, fun x y hxy ↦ ?_⟩
  obtain ⟨_, hbdd, hlt⟩ := hβ x
  have hy_ball : y ∈ Metric.ball x (β x) := by
    rwa [Metric.mem_ball, dist_comm]
  have hle : sInf (α '' Metric.ball x (β x)) ≤ α y :=
    csInf_le hbdd ⟨y, hy_ball, rfl⟩
  exact hxy.trans (hlt.trans_le hle)

/-! ### 2. Topological bounded shadowing and bounded-orbit set (Definition 3 & $E^c_g$) -/

section BoundedShadowingDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- A bijective map `f : X ≃ X` has the topological bounded shadowing property if for every
`ε : PositiveContinuousMap X` there exists `δ : PositiveContinuousMap X` such that every bounded
`δ`-pseudo-orbit of `f` can be `ε`-shadowed by some point of `X`. -/
def HasTopologicalBoundedShadowing (f : X ≃ X) : Prop :=
  ∀ ε : PositiveContinuousMap X, ∃ δ : PositiveContinuousMap X,
    ∀ x : ℤ → X, Bornology.IsBounded (Set.range x) → IsTopologicalPseudoOrbit f δ x →
      ∃ z : X, TopologicalShadows f ε z x

/-- Definitional unfolding of `HasTopologicalBoundedShadowing`. -/
theorem hasTopologicalBoundedShadowing_def (f : X ≃ X) :
    HasTopologicalBoundedShadowing f =
      (∀ ε : PositiveContinuousMap X, ∃ δ : PositiveContinuousMap X,
        ∀ x : ℤ → X, Bornology.IsBounded (Set.range x) → IsTopologicalPseudoOrbit f δ x →
          ∃ z : X, TopologicalShadows f ε z x) := by
  rfl

/-- Characterization of `HasTopologicalBoundedShadowing`. -/
@[simp, grind =]
theorem hasTopologicalBoundedShadowing_iff {f : X ≃ X} :
    HasTopologicalBoundedShadowing f ↔
      ∀ ε : PositiveContinuousMap X, ∃ δ : PositiveContinuousMap X,
        ∀ x : ℤ → X, Bornology.IsBounded (Set.range x) → IsTopologicalPseudoOrbit f δ x →
          ∃ z : X, TopologicalShadows f ε z x := by
  rfl

/-- Topological shadowing implies topological bounded shadowing. -/
theorem HasTopologicalShadowing.hasTopologicalBoundedShadowing {f : X ≃ X}
    (hf : HasTopologicalShadowing f) : HasTopologicalBoundedShadowing f := by
  rw [hasTopologicalShadowing_iff] at hf
  rw [hasTopologicalBoundedShadowing_iff]
  intro ε
  obtain ⟨δ, hδ⟩ := hf ε
  exact ⟨δ, fun x _ hx ↦ hδ x hx⟩

/-- If a self-homeomorphism `f : X ≃ₜ X` has the topological bounded shadowing property, then
`f.symm` also has the topological bounded shadowing property. -/
theorem HasTopologicalBoundedShadowing.symm {f : X ≃ₜ X}
    (hf : HasTopologicalBoundedShadowing f.toEquiv) :
    HasTopologicalBoundedShadowing f.symm.toEquiv := by
  rw [hasTopologicalBoundedShadowing_iff] at hf ⊢
  intro ε
  obtain ⟨δ₁, hδ₁⟩ := hf ε
  obtain ⟨δ₂, hδ₂⟩ := exists_posContinuousMap_dist_lt δ₁
  let fCont : C(X, X) := ⟨f, f.continuous⟩
  obtain ⟨δ, hδ⟩ := exists_posContinuousMap_dist_map_lt fCont (δ₂.comp fCont)
  refine ⟨δ, fun y hy_bdd hy ↦ ?_⟩
  rw [isTopologicalPseudoOrbit_iff] at hy
  have hx_bdd : Bornology.IsBounded (Set.range fun m : ℤ ↦ y (-m)) := by
    refine hy_bdd.subset ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨-m, rfl⟩
  have hx : IsTopologicalPseudoOrbit f.toEquiv δ₁ (fun m ↦ y (-m)) := by
    rw [isTopologicalPseudoOrbit_iff]
    intro m
    let u : X := f.symm (y (-(m + 1)))
    let v : X := y (-m)
    have huv : dist u v < δ u := by
      have hm := hy (-(m + 1))
      have hidx : -(m + 1) + 1 = -m := by omega
      rwa [hidx] at hm
    have hfu : f u = y (-(m + 1)) := f.apply_symm_apply _
    have hfv : f v = f (y (-m)) := rfl
    have h2 : dist (f u) (f v) < δ₂ (f u) := by
      simpa only [fCont, PositiveContinuousMap.comp_apply, ContinuousMap.coe_mk] using hδ u v huv
    have h1 : dist (f u) (f v) < δ₁ (f v) := hδ₂ (f u) (f v) h2
    simpa only [hfu, hfv, dist_comm, Homeomorph.coe_toEquiv] using h1
  obtain ⟨w, hw⟩ := hδ₁ (fun m ↦ y (-m)) hx_bdd hx
  rw [topologicalShadows_iff] at hw
  refine ⟨w, ?_⟩
  rw [topologicalShadows_iff]
  intro n
  have hpow : (f.symm.toEquiv ^ n) w = (f.toEquiv ^ (-n)) w := by
    let φ : (X ≃ₜ X) →* (X ≃ X) :=
      { toFun := Homeomorph.toEquiv
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    have h1 : (f.symm.toEquiv ^ n) w = (f.symm ^ n) w :=
      DFunLike.congr_fun (map_zpow φ f.symm n).symm w
    have h2 : (f.toEquiv ^ (-n)) w = (f ^ (-n)) w :=
      DFunLike.congr_fun (map_zpow φ f (-n)).symm w
    rw [h1, h2, homeomorph_symm_zpow_apply]
  rw [hpow]
  simpa only [neg_neg] using hw (-n)

/-- Inverse symmetry of `HasTopologicalBoundedShadowing` for self-homeomorphisms. -/
theorem hasTopologicalBoundedShadowing_symm_iff (f : X ≃ₜ X) :
    HasTopologicalBoundedShadowing f.symm.toEquiv ↔ HasTopologicalBoundedShadowing f.toEquiv :=
  ⟨fun h ↦ h.symm, HasTopologicalBoundedShadowing.symm⟩

/-- The set `E^c` of points whose two-sided `f`-orbit is bounded in `X`. -/
def boundedOrbitSet (f : X ≃ X) : Set X :=
  {y : X | Bornology.IsBounded (Set.range fun n : ℤ ↦ (f ^ n) y)}

/-- Definitional unfolding of `boundedOrbitSet`. -/
theorem boundedOrbitSet_def (f : X ≃ X) :
    boundedOrbitSet f = {y : X | Bornology.IsBounded (Set.range fun n : ℤ ↦ (f ^ n) y)} := by
  rfl

/-- Characterization of membership in `boundedOrbitSet`. -/
@[simp, grind =]
theorem mem_boundedOrbitSet_iff {f : X ≃ X} {y : X} :
    y ∈ boundedOrbitSet f ↔ Bornology.IsBounded (Set.range fun n : ℤ ↦ (f ^ n) y) := by
  rfl

/-- `boundedOrbitSet f` is forward-invariant under `f`. -/
theorem mapsTo_boundedOrbitSet (f : X ≃ X) :
    Set.MapsTo f (boundedOrbitSet f) (boundedOrbitSet f) := by
  intro y hy
  rw [mem_boundedOrbitSet_iff] at hy ⊢
  refine hy.subset ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨n + 1, ?_⟩
  dsimp only
  rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]

/-- `boundedOrbitSet f` is backward-invariant under `f.symm`. -/
theorem mapsTo_symm_boundedOrbitSet (f : X ≃ X) :
    Set.MapsTo f.symm (boundedOrbitSet f) (boundedOrbitSet f) := by
  intro y hy
  rw [mem_boundedOrbitSet_iff] at hy ⊢
  refine hy.subset ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨n - 1, ?_⟩
  have hsub : n - 1 + 1 = n := by omega
  dsimp only
  conv_rhs => rw [← hsub, zpow_add, zpow_one, Equiv.Perm.mul_apply, f.apply_symm_apply]

/-- Restriction of a self-homeomorphism `g : X ≃ₜ X` to its bounded-orbit set `E^c`. -/
def boundedOrbitRestrict (g : X ≃ₜ X) :
    boundedOrbitSet g.toEquiv ≃ₜ boundedOrbitSet g.toEquiv where
  toFun y := ⟨g y.1, mapsTo_boundedOrbitSet g.toEquiv y.2⟩
  invFun y := ⟨g.symm y.1, mapsTo_symm_boundedOrbitSet g.toEquiv y.2⟩
  left_inv y := Subtype.ext (g.symm_apply_apply y.1)
  right_inv y := Subtype.ext (g.apply_symm_apply y.1)
  continuous_toFun := (g.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (g.symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp, grind =]
theorem coe_boundedOrbitRestrict_apply (g : X ≃ₜ X) (y : boundedOrbitSet g.toEquiv) :
    (boundedOrbitRestrict g y : X) = g y.1 := by
  rfl

@[simp, grind =]
theorem coe_boundedOrbitRestrict_symm_apply (g : X ≃ₜ X) (y : boundedOrbitSet g.toEquiv) :
    ((boundedOrbitRestrict g).symm y : X) = g.symm y.1 := by
  rfl

private lemma coe_boundedOrbitRestrict_zpow_apply (g : X ≃ₜ X) (n : ℤ)
    (y : boundedOrbitSet g.toEquiv) :
    (((boundedOrbitRestrict g).toEquiv ^ n) y : X) = (g.toEquiv ^ n) y.1 := by
  induction n using Int.induction_on generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact ih ((boundedOrbitRestrict g).toEquiv y)
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, zpow_add, zpow_neg_one,
      Equiv.Perm.mul_apply]
    exact ih ((boundedOrbitRestrict g).toEquiv⁻¹ y)

end BoundedShadowingDefs

/-! ### 3. Restriction to closed $E^c$ and Lipeomorphism conjugacy -/

section BoundedShadowingTheorems

private lemma posContinuousMap_rescale_lip_const {Z Y : Type*} [PseudoMetricSpace Z]
    [PseudoMetricSpace Y] {H : Z → Y} (hH : ∃ K : ℝ≥0, LipschitzWith K H) :
    ∃ K : ℝ, 0 < K ∧ ∀ z₁ z₂ : Z, dist (H z₁) (H z₂) ≤ K * dist z₁ z₂ := by
  obtain ⟨K₀, hK₀⟩ := hH
  refine ⟨Max.max (K₀ : ℝ) 1, lt_max_of_lt_right zero_lt_one, fun z₁ z₂ ↦ ?_⟩
  exact (hK₀.dist_le_mul z₁ z₂).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)

private lemma equiv_conj_zpow_apply {Z Y : Type*} (H : Z ≃ Y) (P : Z ≃ Z) (n : ℤ) (y : Y) :
    (((H.symm.trans P).trans H) ^ n) y = H ((P ^ n) (H.symm y)) := by
  let φ : (Z ≃ Z) →* (Y ≃ Y) :=
    { toFun := fun Q ↦ (H.symm.trans Q).trans H
      map_one' := by ext z; simp
      map_mul' := fun Q₁ Q₂ ↦ by ext z; simp }
  change ((φ P) ^ n) y = H ((P ^ n) (H.symm y))
  rw [← map_zpow φ P n]
  rfl

/-- If `g : X ≃ₜ X` is a self-homeomorphism of a pseudometric space with the topological bounded
shadowing property and `boundedOrbitSet g.toEquiv` is closed in `X`, then the restricted
homeomorphism `boundedOrbitRestrict g` also has the topological bounded shadowing property. -/
theorem HasTopologicalBoundedShadowing.restrict_boundedOrbitSet {X : Type*} [PseudoMetricSpace X]
    {g : X ≃ₜ X} (hg : HasTopologicalBoundedShadowing g.toEquiv)
    (hcl : IsClosed (boundedOrbitSet g.toEquiv)) :
    HasTopologicalBoundedShadowing (boundedOrbitRestrict g).toEquiv := by
  rw [hasTopologicalBoundedShadowing_iff] at hg ⊢
  intro εc
  let εc' : PositiveContinuousMap (boundedOrbitSet g.toEquiv) :=
    εc.min (PositiveContinuousMap.const 1 zero_lt_one)
  have hεc'_bdd : Bornology.IsBounded (Set.range εc') := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, ?_⟩
    rintro _ ⟨y, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (εc'.pos y)]
    dsimp only [εc']
    rw [PositiveContinuousMap.min_apply, PositiveContinuousMap.const_apply]
    exact min_le_right _ _
  obtain ⟨ε, hε_bdd, hε_ext⟩ :=
    PositiveContinuousMap.exists_bounded_extension_of_isClosed hcl εc' hεc'_bdd
  obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hε_bdd
  obtain ⟨δ, hδ⟩ := hg ε
  refine ⟨δ.restrict (boundedOrbitSet g.toEquiv), fun yc hyc_bdd hyc_po ↦ ?_⟩
  rw [isTopologicalPseudoOrbit_iff] at hyc_po
  let y : ℤ → X := fun n ↦ (yc n : X)
  have hy_bdd : Bornology.IsBounded (Set.range y) := by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (yc 0) |>.mp hyc_bdd
    rw [Metric.isBounded_iff_subset_closedBall (yc 0 : X)]
    refine ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hC ⟨n, rfl⟩
  have hy_po : IsTopologicalPseudoOrbit g.toEquiv δ y := by
    rw [isTopologicalPseudoOrbit_iff]
    intro n
    simpa only [Subtype.dist_eq, Homeomorph.coe_toEquiv, coe_boundedOrbitRestrict_apply,
      PositiveContinuousMap.restrict_apply] using hyc_po n
  obtain ⟨z, hz⟩ := hδ y hy_bdd hy_po
  rw [topologicalShadows_iff] at hz
  obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (yc 0 : X) |>.mp hy_bdd
  have hz_mem : z ∈ boundedOrbitSet g.toEquiv := by
    rw [mem_boundedOrbitSet_iff, Metric.isBounded_iff_subset_closedBall (yc 0 : X)]
    refine ⟨M + C, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall]
    have hzn : dist ((g.toEquiv ^ n) z) (yc n : X) < ε ((g.toEquiv ^ n) z) := hz n
    have hεn : ε ((g.toEquiv ^ n) z) ≤ M := by
      have hmem := hM ⟨(g.toEquiv ^ n) z, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (ε.pos _)] at hmem
      exact hmem
    have hyn : dist (yc n : X) (yc 0 : X) ≤ C := hC ⟨n, rfl⟩
    linarith [dist_triangle ((g.toEquiv ^ n) z) (yc n : X) (yc 0 : X)]
  refine ⟨⟨z, hz_mem⟩, ?_⟩
  rw [topologicalShadows_iff]
  intro n
  rw [Subtype.dist_eq, coe_boundedOrbitRestrict_zpow_apply]
  have hzn : dist ((g.toEquiv ^ n) z) (yc n : X) < ε ((g.toEquiv ^ n) z) := hz n
  have hzn_mem : (g.toEquiv ^ n) z ∈ boundedOrbitSet g.toEquiv := by
    rw [mem_boundedOrbitSet_iff] at hz_mem ⊢
    refine hz_mem.subset ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨m + n, by dsimp only; rw [zpow_add, Equiv.Perm.mul_apply]⟩
  have hsub_eq : (⟨(g.toEquiv ^ n) z, hzn_mem⟩ : boundedOrbitSet g.toEquiv) =
      ((boundedOrbitRestrict g).toEquiv ^ n) ⟨z, hz_mem⟩ :=
    Subtype.ext (coe_boundedOrbitRestrict_zpow_apply g n ⟨z, hz_mem⟩).symm
  have hε_eq : ε ((g.toEquiv ^ n) z) =
      εc' (((boundedOrbitRestrict g).toEquiv ^ n) ⟨z, hz_mem⟩) := by
    rw [← hsub_eq]
    exact hε_ext ⟨(g.toEquiv ^ n) z, hzn_mem⟩
  rw [hε_eq] at hzn
  have hmin_le : εc' (((boundedOrbitRestrict g).toEquiv ^ n) ⟨z, hz_mem⟩) ≤
      εc (((boundedOrbitRestrict g).toEquiv ^ n) ⟨z, hz_mem⟩) := by
    dsimp only [εc']
    rw [PositiveContinuousMap.min_apply]
    exact min_le_left _ _
  exact lt_of_lt_of_le hzn hmin_le

/-- If `H : Z ≃ Y` is a Lipeomorphism and `P : Z ≃ Z` has the topological bounded shadowing
property, then `H ∘ P ∘ H⁻¹` also has the topological bounded shadowing property. -/
theorem HasTopologicalBoundedShadowing.conj_of_isLipeomorphism {Z Y : Type*}
    [PseudoMetricSpace Z] [PseudoMetricSpace Y] {H : Z ≃ Y} (hH : IsLipeomorphism H)
    {P : Z ≃ Z} (hP : HasTopologicalBoundedShadowing P) :
    HasTopologicalBoundedShadowing ((H.symm.trans P).trans H) := by
  rw [isLipeomorphism_iff] at hH
  rw [hasTopologicalBoundedShadowing_iff] at hP ⊢
  intro ε
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := posContinuousMap_rescale_lip_const hH.1
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := posContinuousMap_rescale_lip_const hH.2
  let Hcont : C(Z, Y) := ⟨H, hH.1.choose_spec.continuous⟩
  let HinvCont : C(Y, Z) := ⟨H.symm, hH.2.choose_spec.continuous⟩
  obtain ⟨δZ, hδZ⟩ := hP ((ε.comp Hcont).divConst K₁ hK₁_pos)
  refine ⟨(δZ.comp HinvCont).divConst K₂ hK₂_pos, fun y hy_bdd hy ↦ ?_⟩
  rw [isTopologicalPseudoOrbit_iff] at hy
  have hy'_bdd : Bornology.IsBounded (Set.range fun n ↦ H.symm (y n)) := by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (y 0) |>.mp hy_bdd
    rw [Metric.isBounded_iff_subset_closedBall (H.symm (y 0))]
    refine ⟨K₂ * C, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall]
    exact (hK₂ (y n) (y 0)).trans (mul_le_mul_of_nonneg_left (hC ⟨n, rfl⟩) hK₂_pos.le)
  have hy' : IsTopologicalPseudoOrbit P δZ (fun n ↦ H.symm (y n)) := by
    rw [isTopologicalPseudoOrbit_iff]
    intro n
    have hstep : H.symm (((H.symm.trans P).trans H) (y n)) = P (H.symm (y n)) := by simp
    calc dist (P (H.symm (y n))) (H.symm (y (n + 1)))
        = dist (H.symm (((H.symm.trans P).trans H) (y n))) (H.symm (y (n + 1))) := by rw [hstep]
      _ ≤ K₂ * dist (((H.symm.trans P).trans H) (y n)) (y (n + 1)) := hK₂ _ _
      _ < K₂ * ((δZ.comp HinvCont).divConst K₂ hK₂_pos) (((H.symm.trans P).trans H) (y n)) :=
          mul_lt_mul_of_pos_left (hy n) hK₂_pos
      _ = δZ (P (H.symm (y n))) := by
          simp [HinvCont, mul_div_cancel₀ _ hK₂_pos.ne']
  obtain ⟨z₀, hz₀⟩ := hδZ (fun n ↦ H.symm (y n)) hy'_bdd hy'
  rw [topologicalShadows_iff] at hz₀
  refine ⟨H z₀, ?_⟩
  rw [topologicalShadows_iff]
  intro n
  rw [equiv_conj_zpow_apply H P n (H z₀), H.symm_apply_apply]
  calc dist (H ((P ^ n) z₀)) (y n)
      = dist (H ((P ^ n) z₀)) (H (H.symm (y n))) := by rw [H.apply_symm_apply]
    _ ≤ K₁ * dist ((P ^ n) z₀) (H.symm (y n)) := hK₁ _ _
    _ < K₁ * ((ε.comp Hcont).divConst K₁ hK₁_pos) ((P ^ n) z₀) :=
        mul_lt_mul_of_pos_left (hz₀ n) hK₁_pos
    _ = ε (H ((P ^ n) z₀)) := by
        simp [Hcont, mul_div_cancel₀ _ hK₁_pos.ne']

/-- Lipeomorphism conjugacy invariance of `HasTopologicalBoundedShadowing`. -/
theorem hasTopologicalBoundedShadowing_conj_iff_of_isLipeomorphism {Z Y : Type*}
    [PseudoMetricSpace Z] [PseudoMetricSpace Y] {H : Z ≃ Y} (hH : IsLipeomorphism H)
    (P : Z ≃ Z) :
    HasTopologicalBoundedShadowing ((H.symm.trans P).trans H) ↔
      HasTopologicalBoundedShadowing P := by
  refine ⟨fun hQ ↦ ?_, fun hP ↦ hP.conj_of_isLipeomorphism hH⟩
  have heq : (H.symm.symm.trans ((H.symm.trans P).trans H)).trans H.symm = P := by
    ext z
    simp
  rw [← heq]
  exact hQ.conj_of_isLipeomorphism hH.symm

end BoundedShadowingTheorems

end Papers.arxiv_2608_12862
