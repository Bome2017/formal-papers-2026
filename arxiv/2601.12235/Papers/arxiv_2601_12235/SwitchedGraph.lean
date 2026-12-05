module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koichi Inoue, "An alternative construction
   of the $G_2(2)$-graph", arXiv:2601.12235, https://arxiv.org/abs/2601.12235. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_12235/README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.TwoGraph
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2601_12235.HyperovalPartition
public import Papers.arxiv_2601_12235.Preliminaries
public import Papers.arxiv_2601_12235.UnitarySpace
public import Papers.arxiv_2601_12235.UnitarySymplecticGraph

import Mathlib.Tactic.FinCases

/-!
# The switched graph $\Gamma'$ and its standard model symmetries

This module introduces the Seidel-switched graph `switchedGraph h H₀` ($\Gamma'$) from Section 4 of
`arXiv:2601.12235` (`G2_2_graph_Construction.tex`, lines 135–146):

1. `switchedGraph h H₀ := (unitarySymplecticGraph h).seidelSwitch (partW h H₀)`.
2. Explicit edge characterizations `switchedGraph_adj_iff` and `switchedGraph_compl_adj_iff`.
3. Isometric transport `switchedGraphIsoStd` to the standard coordinate model
   `stdSwitchedGraph := switchedGraph stdHermForm (stdT₀ ∪ stdT 1)`.
4. Part-preserving symmetries of `stdSwitchedGraph` (`stdPermAut`, `stdDiagAut`, `stdFrobAut`,
   `stdU₀Aut`) sending every vertex to either `u₁Std ∈ W` or `u₃Std ∈ W̃`
   (`exists_stdSwitchedAut_to_u₁_or_u₃`).
-/

public section

namespace Papers.arxiv_2601_12235

open SimpleGraph
open scoped LinearAlgebra.Projectivization

/-! ### Definition, transport, and edge characterizations -/

/-- The Seidel-switched graph `Γ'`, obtained by switching `unitarySymplecticGraph h` with respect
to the half-set `partW h H₀`. -/
def switchedGraph {V : Type*} [AddCommGroup V] [Module F4 V]
    (h : V →ₛₗ[σF4] V →ₗ[F4] F4) (H₀ : Set (ℙ F4 V)) : SimpleGraph (UnitaryVertex h) :=
  (unitarySymplecticGraph h).seidelSwitch (partW h H₀)

/-- Definitional unfolding of `switchedGraph`. -/
theorem switchedGraph_def {V : Type*} [AddCommGroup V] [Module F4 V]
    (h : V →ₛₗ[σF4] V →ₗ[F4] F4) (H₀ : Set (ℙ F4 V)) :
    switchedGraph h H₀ = (unitarySymplecticGraph h).seidelSwitch (partW h H₀) := by
  rfl

noncomputable instance instDecidableRelSwitchedGraphAdj {V : Type*} [AddCommGroup V]
    [Module F4 V] (h : V →ₛₗ[σF4] V →ₗ[F4] F4) (H₀ : Set (ℙ F4 V)) :
    DecidableRel (switchedGraph h H₀).Adj :=
  Classical.decRel _

private lemma h_not_zero_one_iff_omega (a : F4) :
    ¬ (a = 0 ∨ a = 1) ↔ a = ωF4 ∨ a = ωF4 + 1 := by
  obtain ⟨_, h0w, h0w1, h1w, h1w1, _⟩ := F4_four_distinct
  rcases mem_F4_cases a with rfl | rfl | rfl | rfl
  · simp [h0w, h0w1]
  · simp [h1w, h1w1]
  · simp [h0w.symm, h1w.symm]
  · simp [h0w1.symm, h1w1.symm]

/-- Explicit adjacency characterization of `switchedGraph h H₀` for a hyperoval partition
`(H₀, H₁)`: edges within `partW` or `partWtilde` satisfy `h u v ∈ {0, 1}`, while edges across
satisfy `h u v ∈ {ωF4, ωF4 + 1}`. -/
theorem switchedGraph_adj_iff {V : Type*} [AddCommGroup V] [Module F4 V]
    {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    {H₀ H₁ : Set (ℙ F4 V)}
    (hp : IsNonIsoHyperovalPartition h H₀ H₁) (u v : UnitaryVertex h) :
    (switchedGraph h H₀).Adj u v ↔
      u ≠ v ∧
        ((u ∈ partW h H₀ ∧ v ∈ partW h H₀ ∧ (h u.val v.val = 0 ∨ h u.val v.val = 1)) ∨
         (u ∈ partWtilde h H₁ ∧ v ∈ partWtilde h H₁ ∧
           (h u.val v.val = 0 ∨ h u.val v.val = 1)) ∨
         (((u ∈ partW h H₀ ∧ v ∈ partWtilde h H₁) ∨
             (u ∈ partWtilde h H₁ ∧ v ∈ partW h H₀)) ∧
           (h u.val v.val = ωF4 ∨ h u.val v.val = ωF4 + 1))) := by
  have hpart : ∀ x : UnitaryVertex h, x ∈ partW h H₀ ∨ x ∈ partWtilde h H₁ := fun x ↦ by
    have hmem : x ∈ partW h H₀ ∪ partWtilde h H₁ := by
      rw [hp.partW_union_partWtilde_eq_univ]; trivial
    exact hmem
  have hdisj := hp.partW_disjoint_partWtilde
  rw [switchedGraph_def, SimpleGraph.seidelSwitch_adj, unitarySymplecticGraph_adj,
    altForm_eq_zero_iff hh]
  by_cases huv : u = v
  · subst huv; simp
  · rcases hpart u with hu | hu <;> rcases hpart v with hv | hv
    · have hu' : u ∉ partWtilde h H₁ := fun h2 ↦ Set.disjoint_left.mp hdisj hu h2
      have hv' : v ∉ partWtilde h H₁ := fun h2 ↦ Set.disjoint_left.mp hdisj hv h2
      simp [huv, hu, hv, hu', hv']
    · have hu' : u ∉ partWtilde h H₁ := fun h2 ↦ Set.disjoint_left.mp hdisj hu h2
      have hv' : v ∉ partW h H₀ := fun h2 ↦ Set.disjoint_left.mp hdisj h2 hv
      have hlhs : ((u ∈ partW h H₀ ↔ v ∈ partW h H₀) ↔
          (h u.val v.val = 0 ∨ h u.val v.val = 1)) ↔
          (h u.val v.val = ωF4 ∨ h u.val v.val = ωF4 + 1) := by
        rw [eq_true hu, eq_false hv', true_iff, false_iff]
        exact h_not_zero_one_iff_omega _
      have hrhs : ((u ∈ partW h H₀ ∧ v ∈ partW h H₀ ∧ (h u.val v.val = 0 ∨ h u.val v.val = 1)) ∨
          (u ∈ partWtilde h H₁ ∧ v ∈ partWtilde h H₁ ∧
            (h u.val v.val = 0 ∨ h u.val v.val = 1)) ∨
          (((u ∈ partW h H₀ ∧ v ∈ partWtilde h H₁) ∨
              (u ∈ partWtilde h H₁ ∧ v ∈ partW h H₀)) ∧
            (h u.val v.val = ωF4 ∨ h u.val v.val = ωF4 + 1))) ↔
          (h u.val v.val = ωF4 ∨ h u.val v.val = ωF4 + 1) := by
        simp [hu, hv, hu', hv']
      simp only [huv, ne_eq, not_false_eq_true, true_and, hlhs, hrhs]
    · have hu' : u ∉ partW h H₀ := fun h2 ↦ Set.disjoint_left.mp hdisj h2 hu
      have hv' : v ∉ partWtilde h H₁ := fun h2 ↦ Set.disjoint_left.mp hdisj hv h2
      have hlhs : ((u ∈ partW h H₀ ↔ v ∈ partW h H₀) ↔
          (h u.val v.val = 0 ∨ h u.val v.val = 1)) ↔
          (h u.val v.val = ωF4 ∨ h u.val v.val = ωF4 + 1) := by
        rw [eq_false hu', eq_true hv, iff_true, false_iff]
        exact h_not_zero_one_iff_omega _
      have hrhs : ((u ∈ partW h H₀ ∧ v ∈ partW h H₀ ∧ (h u.val v.val = 0 ∨ h u.val v.val = 1)) ∨
          (u ∈ partWtilde h H₁ ∧ v ∈ partWtilde h H₁ ∧
            (h u.val v.val = 0 ∨ h u.val v.val = 1)) ∨
          (((u ∈ partW h H₀ ∧ v ∈ partWtilde h H₁) ∨
              (u ∈ partWtilde h H₁ ∧ v ∈ partW h H₀)) ∧
            (h u.val v.val = ωF4 ∨ h u.val v.val = ωF4 + 1))) ↔
          (h u.val v.val = ωF4 ∨ h u.val v.val = ωF4 + 1) := by
        simp [hu, hv, hu', hv']
      simp only [huv, ne_eq, not_false_eq_true, true_and, hlhs, hrhs]
    · have hu' : u ∉ partW h H₀ := fun h2 ↦ Set.disjoint_left.mp hdisj h2 hu
      have hv' : v ∉ partW h H₀ := fun h2 ↦ Set.disjoint_left.mp hdisj h2 hv
      simp [huv, hu, hv, hu', hv']

/-- Exact three-type edge characterization of the complementary graph `(switchedGraph h H₀)ᶜ`:
`{u, v}` is an edge iff `u, v ∈ W` with `h u v ∈ {ω, ω̄}`, or `u, v ∈ W̃` with
`h u v ∈ {ω, ω̄}`, or `u ∈ W, v ∈ W̃` (in either order) with `h u v = 1`. -/
theorem switchedGraph_compl_adj_iff {V : Type*} [AddCommGroup V] [Module F4 V]
    [FiniteDimensional F4 V] {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    (hdim : Module.finrank F4 V = 3) {H₀ H₁ : Set (ℙ F4 V)}
    (hp : IsNonIsoHyperovalPartition h H₀ H₁) (u v : UnitaryVertex h) :
    (switchedGraph h H₀)ᶜ.Adj u v ↔
      u ≠ v ∧
        ((u ∈ partW h H₀ ∧ v ∈ partW h H₀ ∧ (h u.val v.val = ωF4 ∨ h u.val v.val = ωF4 + 1)) ∨
         (u ∈ partWtilde h H₁ ∧ v ∈ partWtilde h H₁ ∧
           (h u.val v.val = ωF4 ∨ h u.val v.val = ωF4 + 1)) ∨
         (((u ∈ partW h H₀ ∧ v ∈ partWtilde h H₁) ∨
             (u ∈ partWtilde h H₁ ∧ v ∈ partW h H₀)) ∧
           h u.val v.val = 1)) := by
  have hpart : ∀ x : UnitaryVertex h, x ∈ partW h H₀ ∨ x ∈ partWtilde h H₁ := fun x ↦ by
    have hmem : x ∈ partW h H₀ ∪ partWtilde h H₁ := by
      rw [hp.partW_union_partWtilde_eq_univ]; trivial
    exact hmem
  have hdisj := hp.partW_disjoint_partWtilde
  rw [SimpleGraph.compl_adj, switchedGraph_adj_iff hh hp]
  by_cases huv : u = v
  · subst huv; simp
  · rcases hpart u with hu | hu <;> rcases hpart v with hv | hv
    · have hu' : u ∉ partWtilde h H₁ := fun h2 ↦ Set.disjoint_left.mp hdisj hu h2
      have hv' : v ∉ partWtilde h H₁ := fun h2 ↦ Set.disjoint_left.mp hdisj hv h2
      simp only [huv, ne_eq, not_false_eq_true, hu, hv, hu', hv', true_and, false_and, and_false,
        or_false, and_true, h_not_zero_one_iff_omega]
    · have hu' : u ∉ partWtilde h H₁ := fun h2 ↦ Set.disjoint_left.mp hdisj hu h2
      have hv' : v ∉ partW h H₀ := fun h2 ↦ Set.disjoint_left.mp hdisj h2 hv
      have hne0 := hp.h_ne_zero_across hh hdim hu hv
      have hiff : ¬ (h u.val v.val = ωF4 ∨ h u.val v.val = ωF4 + 1) ↔ h u.val v.val = 1 := by
        rw [← h_not_zero_one_iff_omega, not_not, or_iff_right hne0]
      simp only [huv, ne_eq, not_false_eq_true, hu, hv, hu', hv', true_and, false_and, and_false,
        false_or, or_false, and_true, hiff]
    · have hu' : u ∉ partW h H₀ := fun h2 ↦ Set.disjoint_left.mp hdisj h2 hu
      have hv' : v ∉ partWtilde h H₁ := fun h2 ↦ Set.disjoint_left.mp hdisj hv h2
      have hne0 : h u.val v.val ≠ 0 := fun h0 ↦ hp.h_ne_zero_across hh hdim hv hu (hh.eq_iff.mp h0)
      have hiff : ¬ (h u.val v.val = ωF4 ∨ h u.val v.val = ωF4 + 1) ↔ h u.val v.val = 1 := by
        rw [← h_not_zero_one_iff_omega, not_not, or_iff_right hne0]
      simp only [huv, ne_eq, not_false_eq_true, hu, hv, hu', hv', true_and, false_and, and_false,
        false_or, and_true, hiff]
    · have hu' : u ∉ partW h H₀ := fun h2 ↦ Set.disjoint_left.mp hdisj h2 hu
      have hv' : v ∉ partW h H₀ := fun h2 ↦ Set.disjoint_left.mp hdisj h2 hv
      simp only [huv, ne_eq, not_false_eq_true, hu, hv, hu', hv', true_and, false_and, and_false,
        false_or, or_false, and_true, h_not_zero_one_iff_omega]

private noncomputable def partitionEquiv {V : Type*} [AddCommGroup V] [Module F4 V]
    [FiniteDimensional F4 V] {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁) :
    V ≃ₗ[F4] (Fin 3 → F4) :=
  Classical.choose (exists_hermitian_equiv_fin3_of_partition hh hnd hdim hp)

private lemma partitionEquiv_herm {V : Type*} [AddCommGroup V] [Module F4 V]
    [FiniteDimensional F4 V] {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁) (x y : V) :
    stdHermForm (partitionEquiv hh hnd hdim hp x) (partitionEquiv hh hnd hdim hp y) = h x y :=
  (Classical.choose_spec (exists_hermitian_equiv_fin3_of_partition hh hnd hdim hp)).1 x y

private lemma partitionEquiv_part {V : Type*} [AddCommGroup V] [Module F4 V]
    [FiniteDimensional F4 V] {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁) (x : UnitaryVertex h) :
    x.projPoint ∈ H₀ ↔
      partitionEquiv hh hnd hdim hp x.val 0 * partitionEquiv hh hnd hdim hp x.val 1 *
          partitionEquiv hh hnd hdim hp x.val 2 = 0 ∨
        partitionEquiv hh hnd hdim hp x.val 0 * partitionEquiv hh hnd hdim hp x.val 1 *
          partitionEquiv hh hnd hdim hp x.val 2 = 1 :=
  (Classical.choose_spec (exists_hermitian_equiv_fin3_of_partition hh hnd hdim hp)).2 x

/-- The complementary standard hyperoval `H₁` for `isNonIsoHyperovalPartition_std`. -/
noncomputable def stdH₁ : Set (ℙ F4 (Fin 3 → F4)) :=
  stdT (Units.mk0 ωF4 ωF4_ne_zero) ∪ stdT (Units.mk0 (ωF4 + 1) F4_four_distinct.2.2.1.symm)

/-- Transport of `switchedGraph` along an isometry sending `H₀` onto `stdT₀ ∪ stdT 1`. -/
noncomputable def switchedGraphIsoStd {V : Type*} [AddCommGroup V] [Module F4 V]
    [FiniteDimensional F4 V] {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁) :
    switchedGraph h H₀ ≃g switchedGraph stdHermForm (stdT₀ ∪ stdT 1) where
  toEquiv := (unitarySymplecticGraph_iso_of_isometry (partitionEquiv hh hnd hdim hp)
    (partitionEquiv_herm hh hnd hdim hp)).toEquiv
  map_rel_iff' {u v} := by
    let hIso := unitarySymplecticGraph_iso_of_isometry (partitionEquiv hh hnd hdim hp)
      (partitionEquiv_herm hh hnd hdim hp)
    have hW_iff : ∀ x : UnitaryVertex h,
        hIso x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ↔ x ∈ partW h H₀ := fun x ↦ by
      rw [mem_stdPartW_iff, unitarySymplecticGraph_iso_of_isometry_apply,
        ← partitionEquiv_part hh hnd hdim hp x, mem_partW]
    change (switchedGraph stdHermForm (stdT₀ ∪ stdT 1)).Adj (hIso u) (hIso v) ↔
      (switchedGraph h H₀).Adj u v
    simp only [switchedGraph_def, SimpleGraph.seidelSwitch_adj]
    rw [hIso.injective.ne_iff, hIso.map_rel_iff, hW_iff u, hW_iff v]

private lemma switchedGraphIsoStd_apply {V : Type*} [AddCommGroup V] [Module F4 V]
    [FiniteDimensional F4 V] {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁) (x : UnitaryVertex h) :
    (switchedGraphIsoStd hh hnd hdim hp x).val = partitionEquiv hh hnd hdim hp x.val :=
  unitarySymplecticGraph_iso_of_isometry_apply _ _ x

/-- `switchedGraphIsoStd` preserves the Hermitian form. -/
theorem switchedGraphIsoStd_herm {V : Type*} [AddCommGroup V] [Module F4 V]
    [FiniteDimensional F4 V] {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁)
    (x y : UnitaryVertex h) :
    stdHermForm (switchedGraphIsoStd hh hnd hdim hp x).val
        (switchedGraphIsoStd hh hnd hdim hp y).val = h x.val y.val := by
  rw [switchedGraphIsoStd_apply, switchedGraphIsoStd_apply]
  exact partitionEquiv_herm hh hnd hdim hp x.val y.val

/-- `switchedGraphIsoStd` preserves `partW`. -/
theorem switchedGraphIsoStd_mem_partW {V : Type*} [AddCommGroup V] [Module F4 V]
    [FiniteDimensional F4 V] {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁) (x : UnitaryVertex h) :
    switchedGraphIsoStd hh hnd hdim hp x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ↔
      x ∈ partW h H₀ := by
  rw [mem_stdPartW_iff, switchedGraphIsoStd_apply,
    ← partitionEquiv_part hh hnd hdim hp x, mem_partW]

/-- `switchedGraphIsoStd` preserves `partWtilde`. -/
theorem switchedGraphIsoStd_mem_partWtilde {V : Type*} [AddCommGroup V] [Module F4 V]
    [FiniteDimensional F4 V] {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁) (x : UnitaryVertex h) :
    switchedGraphIsoStd hh hnd hdim hp x ∈ partWtilde stdHermForm stdH₁ ↔
      x ∈ partWtilde h H₁ := by
  have h1 : ∀ y : UnitaryVertex stdHermForm,
      y ∈ partWtilde stdHermForm stdH₁ ↔ y ∉ partW stdHermForm (stdT₀ ∪ stdT 1) := fun y ↦ by
    refine ⟨fun hWt hW ↦ Set.disjoint_left.mp
        isNonIsoHyperovalPartition_std.partW_disjoint_partWtilde hW hWt, fun hnW ↦ ?_⟩
    have hmem : y ∈ (Set.univ : Set (UnitaryVertex stdHermForm)) := Set.mem_univ y
    rw [← isNonIsoHyperovalPartition_std.partW_union_partWtilde_eq_univ] at hmem
    change y ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ∪ partWtilde stdHermForm stdH₁ at hmem
    exact hmem.resolve_left hnW
  have h2 : x ∈ partWtilde h H₁ ↔ x ∉ partW h H₀ := by
    refine ⟨fun hWt hW ↦ Set.disjoint_left.mp hp.partW_disjoint_partWtilde hW hWt,
      fun hnW ↦ ?_⟩
    have huniv : x ∈ partW h H₀ ∪ partWtilde h H₁ := by
      rw [hp.partW_union_partWtilde_eq_univ]; trivial
    exact huniv.resolve_left hnW
  rw [h1, h2, not_iff_not, switchedGraphIsoStd_mem_partW hh hnd hdim hp x]

/-! ### Standard symmetries of `stdSwitchedGraph` -/

/-- The canonical switched graph on `UnitaryVertex stdHermForm` with respect to
`stdT₀ ∪ stdT 1`. -/
noncomputable def stdSwitchedGraph : SimpleGraph (UnitaryVertex stdHermForm) :=
  switchedGraph stdHermForm (stdT₀ ∪ stdT 1)

/-- Definitional unfolding of `stdSwitchedGraph`. -/
theorem stdSwitchedGraph_def :
    stdSwitchedGraph = switchedGraph stdHermForm (stdT₀ ∪ stdT 1) := by
  rfl

private noncomputable def stdIsoOfPreserving (e : (Fin 3 → F4) ≃ₗ[F4] (Fin 3 → F4))
    (he : ∀ x y, stdHermForm (e x) (e y) = stdHermForm x y)
    (hW : ∀ x : UnitaryVertex stdHermForm,
      x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ↔
        ⟨e x.val, by rw [he, x.norm_eq_one]⟩ ∈ partW stdHermForm (stdT₀ ∪ stdT 1)) :
    stdSwitchedGraph ≃g stdSwitchedGraph where
  toEquiv := (unitarySymplecticGraph_iso_of_isometry e he).toEquiv
  map_rel_iff' {u v} := by
    let hIso := unitarySymplecticGraph_iso_of_isometry e he
    change (switchedGraph stdHermForm (stdT₀ ∪ stdT 1)).Adj (hIso u) (hIso v) ↔
      (switchedGraph stdHermForm (stdT₀ ∪ stdT 1)).Adj u v
    simp only [switchedGraph_def, SimpleGraph.seidelSwitch_adj]
    rw [hIso.injective.ne_iff, hIso.map_rel_iff]
    have hu : hIso u ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ↔
        u ∈ partW stdHermForm (stdT₀ ∪ stdT 1) := by
      have hval : hIso u = ⟨e u.val, by rw [he, u.norm_eq_one]⟩ :=
        UnitaryVertex.ext (unitarySymplecticGraph_iso_of_isometry_apply e he u)
      rw [hval]
      exact (hW u).symm
    have hv : hIso v ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ↔
        v ∈ partW stdHermForm (stdT₀ ∪ stdT 1) := by
      have hval : hIso v = ⟨e v.val, by rw [he, v.norm_eq_one]⟩ :=
        UnitaryVertex.ext (unitarySymplecticGraph_iso_of_isometry_apply e he v)
      rw [hval]
      exact (hW v).symm
    exact and_congr_right fun _ ↦ by rw [hu, hv]

private lemma stdIsoOfPreserving_val (e : (Fin 3 → F4) ≃ₗ[F4] (Fin 3 → F4))
    (he : ∀ x y, stdHermForm (e x) (e y) = stdHermForm x y)
    (hW : ∀ x : UnitaryVertex stdHermForm,
      x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ↔
        ⟨e x.val, by rw [he, x.norm_eq_one]⟩ ∈ partW stdHermForm (stdT₀ ∪ stdT 1))
    (x : UnitaryVertex stdHermForm) :
    (stdIsoOfPreserving e he hW x).val = e x.val :=
  unitarySymplecticGraph_iso_of_isometry_apply e he x

private lemma stdIsoOfPreserving_mem_partW (e : (Fin 3 → F4) ≃ₗ[F4] (Fin 3 → F4))
    (he : ∀ x y, stdHermForm (e x) (e y) = stdHermForm x y)
    (hW : ∀ x : UnitaryVertex stdHermForm,
      x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ↔
        ⟨e x.val, by rw [he, x.norm_eq_one]⟩ ∈ partW stdHermForm (stdT₀ ∪ stdT 1))
    (x : UnitaryVertex stdHermForm) :
    stdIsoOfPreserving e he hW x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ↔
      x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) := by
  have hEq : stdIsoOfPreserving e he hW x = ⟨e x.val, by rw [he, x.norm_eq_one]⟩ :=
    UnitaryVertex.ext (stdIsoOfPreserving_val e he hW x)
  rw [hEq]
  exact (hW x).symm

/-- Coordinate permutation linear equivalence on `Fin 3 → F4`. -/
noncomputable def stdPermEquiv (σ : Equiv.Perm (Fin 3)) :
    (Fin 3 → F4) ≃ₗ[F4] (Fin 3 → F4) where
  toFun x i := x (σ.symm i)
  invFun y i := y (σ i)
  left_inv x := funext fun i ↦ by simp
  right_inv y := funext fun i ↦ by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem stdPermEquiv_apply (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → F4) (i : Fin 3) :
    stdPermEquiv σ x i = x (σ.symm i) := by rfl

private lemma stdPermEquiv_herm (σ : Equiv.Perm (Fin 3)) (x y : Fin 3 → F4) :
    stdHermForm (stdPermEquiv σ x) (stdPermEquiv σ y) = stdHermForm x y := by
  simp only [stdPermEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    stdHermForm_apply]
  exact Equiv.sum_comp σ.symm fun i ↦ σF4 (x i) * y i

/-- Coordinate-permutation automorphism of `stdSwitchedGraph`. -/
noncomputable def stdPermAut (σ : Equiv.Perm (Fin 3)) :
    stdSwitchedGraph ≃g stdSwitchedGraph :=
  stdIsoOfPreserving (stdPermEquiv σ) (stdPermEquiv_herm σ) fun x ↦ by
    rw [mem_stdPartW_iff, mem_stdPartW_iff]
    simp only [stdPermEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    have hprod : (∏ i : Fin 3, x.val (σ.symm i)) = ∏ i : Fin 3, x.val i :=
      Equiv.prod_comp σ.symm fun i ↦ x.val i
    simp only [Fin.prod_univ_three] at hprod
    rw [mul_assoc, hprod, ← mul_assoc]

@[simp]
theorem stdPermAut_val (σ : Equiv.Perm (Fin 3)) (x : UnitaryVertex stdHermForm) :
    (stdPermAut σ x).val = stdPermEquiv σ x.val :=
  stdIsoOfPreserving_val _ _ _ x

private lemma stdPermAut_mem_partW (σ : Equiv.Perm (Fin 3)) (x : UnitaryVertex stdHermForm) :
    stdPermAut σ x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ↔
      x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) :=
  stdIsoOfPreserving_mem_partW _ _ _ x

/-- Diagonal scaling linear equivalence on `Fin 3 → F4` by units `d : Fin 3 → F4ˣ`. -/
noncomputable def stdDiagEquiv (d : Fin 3 → F4ˣ) :
    (Fin 3 → F4) ≃ₗ[F4] (Fin 3 → F4) where
  toFun x i := (d i : F4) * x i
  invFun y i := ((d i)⁻¹ : F4ˣ) * y i
  left_inv x := by ext i; simp
  right_inv y := by ext i; simp
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [smul_eq_mul]; ring

@[simp]
theorem stdDiagEquiv_apply (d : Fin 3 → F4ˣ) (x : Fin 3 → F4) (i : Fin 3) :
    stdDiagEquiv d x i = (d i : F4) * x i := by rfl

private lemma stdDiagEquiv_herm (d : Fin 3 → F4ˣ) (x y : Fin 3 → F4) :
    stdHermForm (stdDiagEquiv d x) (stdDiagEquiv d y) = stdHermForm x y := by
  simp only [stdDiagEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, stdHermForm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul]
  calc σF4 (d i : F4) * σF4 (x i) * ((d i : F4) * y i)
      = (σF4 (d i : F4) * (d i : F4)) * (σF4 (x i) * y i) := by ring
    _ = σF4 (x i) * y i := by rw [σF4_mul_self_eq_one (d i).ne_zero, one_mul]

/-- Determinant-1 diagonal automorphism of `stdSwitchedGraph`. -/
noncomputable def stdDiagAut (d : Fin 3 → F4ˣ) (hdet : d 0 * d 1 * d 2 = 1) :
    stdSwitchedGraph ≃g stdSwitchedGraph :=
  stdIsoOfPreserving (stdDiagEquiv d) (stdDiagEquiv_herm d)
    (fun x ↦ by
      rw [mem_stdPartW_iff, mem_stdPartW_iff]
      simp only [stdDiagEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      have hval : (d 0 : F4) * x.val 0 * ((d 1 : F4) * x.val 1) * ((d 2 : F4) * x.val 2) =
          ((d 0 * d 1 * d 2 : F4ˣ) : F4) * (x.val 0 * x.val 1 * x.val 2) := by
        push_cast; ring
      rw [hval, hdet, Units.val_one, one_mul])

@[simp]
theorem stdDiagAut_val (d : Fin 3 → F4ˣ) (hdet : d 0 * d 1 * d 2 = 1)
    (x : UnitaryVertex stdHermForm) :
    (stdDiagAut d hdet x).val = stdDiagEquiv d x.val :=
  stdIsoOfPreserving_val _ _ _ x

private lemma stdDiagAut_mem_partW (d : Fin 3 → F4ˣ) (hdet : d 0 * d 1 * d 2 = 1)
    (x : UnitaryVertex stdHermForm) :
    stdDiagAut d hdet x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ↔
      x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) :=
  stdIsoOfPreserving_mem_partW _ _ _ x

private lemma stdFrobAut_mem_partW_aux (z : UnitaryVertex stdHermForm) :
    (⟨fun i ↦ σF4 (z.val i), by
      have hn := congrArg σF4 z.norm_eq_one
      rw [stdHermForm_apply, map_sum, map_one] at hn
      rw [stdHermForm_apply, ← hn]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, σF4_involutive]⟩ :
        UnitaryVertex stdHermForm) ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ↔
      z ∈ partW stdHermForm (stdT₀ ∪ stdT 1) := by
  rw [mem_stdPartW_iff, mem_stdPartW_iff]
  change σF4 (z.val 0) * σF4 (z.val 1) * σF4 (z.val 2) = 0 ∨
      σF4 (z.val 0) * σF4 (z.val 1) * σF4 (z.val 2) = 1 ↔ _
  rw [← map_mul, ← map_mul]
  have h0 : ∀ a : F4, σF4 a = 0 ↔ a = 0 := fun a ↦ map_eq_zero σF4
  have h1 : ∀ a : F4, σF4 a = 1 ↔ a = 1 := fun a ↦
    ⟨fun ha ↦ (RingHom.injective σF4) (ha.trans (map_one σF4).symm),
     fun ha ↦ by rw [ha, map_one]⟩
  rw [h0, h1]

/-- Coordinatewise Frobenius automorphism of `stdSwitchedGraph`. -/
noncomputable def stdFrobAut : stdSwitchedGraph ≃g stdSwitchedGraph where
  toFun x := ⟨fun i ↦ σF4 (x.val i), by
    have hnorm := congrArg σF4 x.norm_eq_one
    rw [stdHermForm_apply, map_sum, map_one] at hnorm
    rw [stdHermForm_apply, ← hnorm]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, σF4_involutive]⟩
  invFun x := ⟨fun i ↦ σF4 (x.val i), by
    have hnorm := congrArg σF4 x.norm_eq_one
    rw [stdHermForm_apply, map_sum, map_one] at hnorm
    rw [stdHermForm_apply, ← hnorm]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, σF4_involutive]⟩
  left_inv x := UnitaryVertex.ext (funext fun i ↦ σF4_involutive (x.val i))
  right_inv x := UnitaryVertex.ext (funext fun i ↦ σF4_involutive (x.val i))
  map_rel_iff' {x y} := by
    have hinj : (fun i ↦ σF4 (x.val i)) = (fun i ↦ σF4 (y.val i)) ↔ x.val = y.val :=
      ⟨fun h ↦ funext fun i ↦ σF4.injective (congrFun h i), fun h ↦ by rw [h]⟩
    have halt : altForm stdHermForm (fun i ↦ σF4 (x.val i)) (fun i ↦ σF4 (y.val i)) =
        σF4 (altForm stdHermForm x.val y.val) := by
      simp only [altForm_apply, map_add, stdHermForm_apply, map_sum, map_mul]
    simp only [Equiv.coe_fn_mk, stdSwitchedGraph, switchedGraph_def,
      SimpleGraph.seidelSwitch_adj, unitarySymplecticGraph_adj, ne_eq, UnitaryVertex.ext_iff]
    rw [hinj, halt, map_eq_zero]
    rw [stdFrobAut_mem_partW_aux x, stdFrobAut_mem_partW_aux y]

@[simp]
theorem stdFrobAut_val (x : UnitaryVertex stdHermForm) (i : Fin 3) :
    (stdFrobAut x).val i = σF4 (x.val i) := by rfl

private lemma stdFrobAut_mem_partW (x : UnitaryVertex stdHermForm) :
    stdFrobAut x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ↔
      x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) :=
  stdFrobAut_mem_partW_aux x

private lemma U₀_aux_identities :
    ωF4 * (ωF4 + 1) = 1 ∧ (ωF4 + 1) * ωF4 = 1 ∧
      ωF4 ^ 2 = ωF4 + 1 ∧ (ωF4 + 1) ^ 2 = ωF4 ∧
      (1 : F4) + ωF4 + (ωF4 + 1) = 0 := by
  have h4 : ωF4 * (ωF4 + 1) = 1 := by
    calc ωF4 * (ωF4 + 1) = ωF4 ^ 2 + ωF4 := by ring
      _ = (ωF4 + 1) + ωF4 := by rw [ωF4_sq]
      _ = 1 := by rw [add_comm ωF4 1, add_assoc, add_self_F4, add_zero]
  have hw1 : (ωF4 + 1) ^ 2 = ωF4 := by
    calc (ωF4 + 1) ^ 2 = ωF4 ^ 2 + (1 + 1) * ωF4 + 1 := by ring
      _ = ωF4 := by rw [ωF4_sq, add_self_F4, zero_mul, add_zero, add_assoc, add_self_F4, add_zero]
  have hsum : (1 : F4) + ωF4 + (ωF4 + 1) = 0 := by
    calc (1 : F4) + ωF4 + (ωF4 + 1) = (ωF4 + ωF4) + (1 + 1) := by ring
      _ = 0 := by rw [add_self_F4, add_self_F4, add_zero]
  exact ⟨h4, mul_comm ωF4 (ωF4 + 1) ▸ h4, ωF4_sq, hw1, hsum⟩

/-- Coordinate formula for the unitary involution `U₀` on `Fin 3 → F4`. -/
noncomputable def stdU₀Fun (x : Fin 3 → F4) : Fin 3 → F4 :=
  ![x 0 + x 1 + x 2,
    x 0 + ωF4 * x 1 + (ωF4 + 1) * x 2,
    x 0 + (ωF4 + 1) * x 1 + ωF4 * x 2]

/-- Definitional unfolding of `stdU₀Fun`. -/
theorem stdU₀Fun_def (x : Fin 3 → F4) :
    stdU₀Fun x = ![x 0 + x 1 + x 2,
      x 0 + ωF4 * x 1 + (ωF4 + 1) * x 2,
      x 0 + (ωF4 + 1) * x 1 + ωF4 * x 2] := by rfl

private noncomputable def stdU₀InvFun (y : Fin 3 → F4) : Fin 3 → F4 :=
  ![y 0 + y 1 + y 2,
    y 0 + (ωF4 + 1) * y 1 + ωF4 * y 2,
    y 0 + ωF4 * y 1 + (ωF4 + 1) * y 2]

private lemma vec3_0 {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl
private lemma vec3_1 {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl
private lemma vec3_2 {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl

private lemma stdU₀_left_inv (x : Fin 3 → F4) : stdU₀InvFun (stdU₀Fun x) = x := by
  obtain ⟨h4, h4', hw2, hw12, hsum⟩ := U₀_aux_identities
  have hsum' : (1 : F4) + (ωF4 + 1) + ωF4 = 0 := by
    rw [add_right_comm (1 : F4) (ωF4 + 1) ωF4]; exact hsum
  ext i; fin_cases i <;>
    simp only [stdU₀InvFun, stdU₀Fun, vec3_0, vec3_1, vec3_2]
  · calc (x 0 + x 1 + x 2) + (x 0 + ωF4 * x 1 + (ωF4 + 1) * x 2) +
          (x 0 + (ωF4 + 1) * x 1 + ωF4 * x 2)
        = (x 0 + x 0 + x 0) + ((1 : F4) + ωF4 + (ωF4 + 1)) * x 1 +
          ((1 : F4) + ωF4 + (ωF4 + 1)) * x 2 := by ring
      _ = x 0 := by rw [hsum, zero_mul, zero_mul, add_zero, add_zero, add_self_F4, zero_add]
  · calc (x 0 + x 1 + x 2) + (ωF4 + 1) * (x 0 + ωF4 * x 1 + (ωF4 + 1) * x 2) +
          ωF4 * (x 0 + (ωF4 + 1) * x 1 + ωF4 * x 2)
        = ((1 : F4) + ωF4 + (ωF4 + 1)) * x 0 +
          (1 + (ωF4 + 1) * ωF4 + ωF4 * (ωF4 + 1)) * x 1 +
          (1 + (ωF4 + 1) ^ 2 + ωF4 ^ 2) * x 2 := by ring
      _ = x 1 := by
          rw [hsum, zero_mul, zero_add, h4, h4', hw12, hw2, add_self_F4, zero_add,
            hsum, zero_mul, add_zero, one_mul]
  · calc (x 0 + x 1 + x 2) + ωF4 * (x 0 + ωF4 * x 1 + (ωF4 + 1) * x 2) +
          (ωF4 + 1) * (x 0 + (ωF4 + 1) * x 1 + ωF4 * x 2)
        = ((1 : F4) + ωF4 + (ωF4 + 1)) * x 0 +
          (1 + ωF4 ^ 2 + (ωF4 + 1) ^ 2) * x 1 +
          (1 + ωF4 * (ωF4 + 1) + (ωF4 + 1) * ωF4) * x 2 := by ring
      _ = x 2 := by
          rw [hsum, zero_mul, zero_add, hw2, hw12, h4, h4', add_self_F4, zero_add,
            hsum', zero_mul, zero_add, one_mul]

private lemma stdU₀_right_inv (y : Fin 3 → F4) : stdU₀Fun (stdU₀InvFun y) = y := by
  obtain ⟨h4, h4', hw2, hw12, hsum⟩ := U₀_aux_identities
  have hsum' : (1 : F4) + (ωF4 + 1) + ωF4 = 0 := by
    rw [add_right_comm (1 : F4) (ωF4 + 1) ωF4]; exact hsum
  ext i; fin_cases i <;>
    simp only [stdU₀Fun, stdU₀InvFun, vec3_0, vec3_1, vec3_2]
  · calc (y 0 + y 1 + y 2) + (y 0 + (ωF4 + 1) * y 1 + ωF4 * y 2) +
          (y 0 + ωF4 * y 1 + (ωF4 + 1) * y 2)
        = (y 0 + y 0 + y 0) + ((1 : F4) + ωF4 + (ωF4 + 1)) * y 1 +
          ((1 : F4) + ωF4 + (ωF4 + 1)) * y 2 := by ring
      _ = y 0 := by rw [hsum, zero_mul, zero_mul, add_zero, add_zero, add_self_F4, zero_add]
  · calc (y 0 + y 1 + y 2) + ωF4 * (y 0 + (ωF4 + 1) * y 1 + ωF4 * y 2) +
          (ωF4 + 1) * (y 0 + ωF4 * y 1 + (ωF4 + 1) * y 2)
        = ((1 : F4) + ωF4 + (ωF4 + 1)) * y 0 +
          (1 + ωF4 * (ωF4 + 1) + (ωF4 + 1) * ωF4) * y 1 +
          (1 + ωF4 ^ 2 + (ωF4 + 1) ^ 2) * y 2 := by ring
      _ = y 1 := by
          rw [hsum, zero_mul, zero_add, h4, h4', hw2, hw12, add_self_F4, zero_add,
            hsum', zero_mul, add_zero, one_mul]
  · calc (y 0 + y 1 + y 2) + (ωF4 + 1) * (y 0 + (ωF4 + 1) * y 1 + ωF4 * y 2) +
          ωF4 * (y 0 + ωF4 * y 1 + (ωF4 + 1) * y 2)
        = ((1 : F4) + ωF4 + (ωF4 + 1)) * y 0 +
          (1 + (ωF4 + 1) ^ 2 + ωF4 ^ 2) * y 1 +
          (1 + (ωF4 + 1) * ωF4 + ωF4 * (ωF4 + 1)) * y 2 := by ring
      _ = y 2 := by
          rw [hsum, zero_mul, zero_add, hw12, hw2, h4, h4', add_self_F4, zero_add,
            hsum, zero_mul, zero_add, one_mul]

/-- The unitary linear equivalence `U₀` on `Fin 3 → F4` permuting the standard hyperoval `H₀`. -/
noncomputable def stdU₀Equiv : (Fin 3 → F4) ≃ₗ[F4] (Fin 3 → F4) where
  toFun := stdU₀Fun
  invFun := stdU₀InvFun
  left_inv := stdU₀_left_inv
  right_inv := stdU₀_right_inv
  map_add' x y := by ext i; fin_cases i <;> simp [stdU₀Fun] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [stdU₀Fun, smul_eq_mul] <;> ring

@[simp]
theorem stdU₀Equiv_apply (x : Fin 3 → F4) : stdU₀Equiv x = stdU₀Fun x := by rfl

private lemma stdHermForm_stdU₀Equiv (x y : Fin 3 → F4) :
    stdHermForm (stdU₀Equiv x) (stdU₀Equiv y) = stdHermForm x y := by
  simp only [stdHermForm_apply, Fin.sum_univ_three, stdU₀Equiv, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, stdU₀Fun, vec3_0, vec3_1, vec3_2,
    map_add, map_mul, map_one, σF4_ωF4]
  have h11 : ωF4 + (1 : F4) + 1 = ωF4 := by rw [add_assoc, add_self_F4, add_zero]
  rw [h11]
  refine sub_eq_zero.mp ?_
  calc (σF4 (x 0) + σF4 (x 1) + σF4 (x 2)) * (y 0 + y 1 + y 2) +
        (σF4 (x 0) + (ωF4 + 1) * σF4 (x 1) + ωF4 * σF4 (x 2)) *
          (y 0 + ωF4 * y 1 + (ωF4 + 1) * y 2) +
        (σF4 (x 0) + ωF4 * σF4 (x 1) + (ωF4 + 1) * σF4 (x 2)) *
          (y 0 + (ωF4 + 1) * y 1 + ωF4 * y 2) -
        (σF4 (x 0) * y 0 + σF4 (x 1) * y 1 + σF4 (x 2) * y 2)
      = (2 : F4) * (σF4 (x 0) * y 0 +
          (ωF4 + 1) * (σF4 (x 0) * y 1 + σF4 (x 0) * y 2 +
            σF4 (x 1) * y 0 + σF4 (x 2) * y 0) +
          (ωF4 ^ 2 + ωF4) * (σF4 (x 1) * y 1 + σF4 (x 2) * y 2) +
          (ωF4 ^ 2 + ωF4 + 1) * (σF4 (x 1) * y 2 + σF4 (x 2) * y 1)) := by ring
    _ = 0 := by rw [two_eq_zero_F4, zero_mul]

private lemma swap12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide

/-- Graph automorphism of `stdSwitchedGraph` induced by `stdU₀Equiv`. -/
noncomputable def stdU₀Aut : stdSwitchedGraph ≃g stdSwitchedGraph :=
  stdIsoOfPreserving stdU₀Equiv stdHermForm_stdU₀Equiv fun x ↦ by
    obtain ⟨h4, h4', hw2, hw12, hsum⟩ := U₀_aux_identities
    have chk : ∀ (u : Fin 3 → F4), stdHermForm u u = 1 →
        (u 0 * u 1 * u 2 = 0 ∨ u 0 * u 1 * u 2 = 1) →
        (stdU₀Fun u 0 * stdU₀Fun u 1 * stdU₀Fun u 2 = 0 ∨
          stdU₀Fun u 0 * stdU₀Fun u 1 * stdU₀Fun u 2 = 1) := by
      intro u hu1 hprod
      have hsub : ∃ (c : F4ˣ) (v : Fin 3 → F4), u = c.1 • v ∧
          (v = ![1, 0, 0] ∨ v = ![0, 1, 0] ∨ v = ![0, 0, 1] ∨
           v = ![1, 1, 1] ∨ v = ![1, ωF4, ωF4 + 1] ∨ v = ![1, ωF4 + 1, ωF4]) := by
        rcases (stdHermForm_self_eq_one_iff u).mp hu1 with ⟨i, c, rfl⟩ | hall
        · fin_cases i
          · exact ⟨c, ![1, 0, 0], by ext k; fin_cases k <;> simp, Or.inl rfl⟩
          · exact ⟨c, ![0, 1, 0], by ext k; fin_cases k <;> simp, Or.inr (Or.inl rfl)⟩
          · exact ⟨c, ![0, 0, 1], by ext k; fin_cases k <;> simp, Or.inr (Or.inr (Or.inl rfl))⟩
        · have hu0 : u 0 ≠ 0 := hall 0
          let c := Units.mk0 (u 0) hu0
          let c₁ := c⁻¹ * Units.mk0 (u 1) (hall 1)
          let c₂ := c⁻¹ * Units.mk0 (u 2) (hall 2)
          have h12 : (c₁ : F4) * (c₂ : F4) = 1 := by
            have hp1 : u 0 * u 1 * u 2 = 1 := hprod.resolve_left fun h0 ↦
              mul_ne_zero (mul_ne_zero (hall 0) (hall 1)) (hall 2) h0
            change (u 0)⁻¹ * u 1 * ((u 0)⁻¹ * u 2) = 1
            calc (u 0)⁻¹ * u 1 * ((u 0)⁻¹ * u 2) = (u 0 * u 1 * u 2) * ((u 0) ^ 3)⁻¹ := by
                  field_simp [hu0]
              _ = 1 := by rw [hp1, pow_three_eq_one_F4 hu0, inv_one, mul_one]
          have hv : u = c.1 • ![1, (c₁ : F4), (c₂ : F4)] := by
            ext k; fin_cases k <;>
              simp [c, c₁, c₂, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hu0]
          rcases mem_F4_cases (c₁ : F4) with hc1 | hc1 | hc1 | hc1
          · exact (c₁.ne_zero hc1).elim
          · rw [hc1, one_mul] at h12
            exact ⟨c, ![1, 1, 1], by rwa [hc1, h12] at hv, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
          · have hc2 : (c₂ : F4) = ωF4 + 1 := by
              rw [hc1] at h12
              calc (c₂ : F4) = (ωF4 * (c₂ : F4)) * (ωF4 + 1) := by
                    rw [mul_assoc, mul_comm (c₂ : F4), ← mul_assoc, h4, one_mul]
                _ = ωF4 + 1 := by rw [h12, one_mul]
            exact ⟨c, ![1, ωF4, ωF4 + 1], by rwa [hc1, hc2] at hv,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
          · have hc2 : (c₂ : F4) = ωF4 := by
              rw [hc1] at h12
              calc (c₂ : F4) = ((ωF4 + 1) * (c₂ : F4)) * ωF4 := by
                    rw [mul_assoc, mul_comm (c₂ : F4), ← mul_assoc, h4', one_mul]
                _ = ωF4 := by rw [h12, one_mul]
            exact ⟨c, ![1, ωF4 + 1, ωF4], by rwa [hc1, hc2] at hv,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
      obtain ⟨c, v, rfl, hv⟩ := hsub
      have hsc : stdU₀Fun (c.1 • v) 0 * stdU₀Fun (c.1 • v) 1 * stdU₀Fun (c.1 • v) 2 =
          stdU₀Fun v 0 * stdU₀Fun v 1 * stdU₀Fun v 2 := by
        have hlin : ∀ i, stdU₀Fun (c.1 • v) i = c.1 * stdU₀Fun v i := fun i ↦ by
          fin_cases i <;> simp [stdU₀Fun, smul_eq_mul] <;> ring
        rw [hlin 0, hlin 1, hlin 2]
        calc c.1 * stdU₀Fun v 0 * (c.1 * stdU₀Fun v 1) * (c.1 * stdU₀Fun v 2)
            = c.1 ^ 3 * (stdU₀Fun v 0 * stdU₀Fun v 1 * stdU₀Fun v 2) := by ring
          _ = stdU₀Fun v 0 * stdU₀Fun v 1 * stdU₀Fun v 2 := by
              rw [pow_three_eq_one_F4 c.ne_zero, one_mul]
      rw [hsc]
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · right; simp [stdU₀Fun]
      · right; simp [stdU₀Fun, h4]
      · right; simp [stdU₀Fun, h4']
      · left; simp [stdU₀Fun, hsum, add_self_F4]
      · left; simp [stdU₀Fun, hsum]
      · left; simp only [stdU₀Fun, vec3_0, vec3_1, vec3_2]
        rw [mul_eq_zero, mul_eq_zero]; left; left
        calc (1 : F4) + (ωF4 + 1) + ωF4 = 1 + ωF4 + (ωF4 + 1) := by ring
          _ = 0 := hsum
    have hinv_eq : ∀ u : Fin 3 → F4,
        stdU₀InvFun u = stdU₀Fun (fun i ↦ u (Equiv.swap (1 : Fin 3) 2 i)) := fun u ↦ by
      ext i; fin_cases i <;> simp [stdU₀InvFun, stdU₀Fun, swap12_0] <;> ring
    rw [mem_stdPartW_iff, mem_stdPartW_iff]
    refine ⟨fun h ↦ chk x.val x.norm_eq_one h, fun h ↦ ?_⟩
    let y : UnitaryVertex stdHermForm := ⟨stdU₀Fun x.val, by
      change stdHermForm (stdU₀Equiv x.val) (stdU₀Equiv x.val) = 1
      exact (stdHermForm_stdU₀Equiv x.val x.val).trans x.norm_eq_one⟩
    have hperm_norm : stdHermForm (fun j ↦ y.val (Equiv.swap (1 : Fin 3) 2 j))
        (fun j ↦ y.val (Equiv.swap (1 : Fin 3) 2 j)) = 1 := by
      have hn := y.norm_eq_one
      rw [stdHermForm_apply, Fin.sum_univ_three] at hn ⊢
      rw [swap12_0]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [← hn]; ring
    have hperm_prod :
        y.val (Equiv.swap (1 : Fin 3) 2 0) * y.val (Equiv.swap (1 : Fin 3) 2 1) *
          y.val (Equiv.swap (1 : Fin 3) 2 2) = 0 ∨
        y.val (Equiv.swap (1 : Fin 3) 2 0) * y.val (Equiv.swap (1 : Fin 3) 2 1) *
          y.val (Equiv.swap (1 : Fin 3) 2 2) = 1 := by
      rw [swap12_0]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      have hp : y.val 0 * y.val 2 * y.val 1 = y.val 0 * y.val 1 * y.val 2 := by ring
      rw [hp]
      exact h
    have hfinal := chk (fun j ↦ y.val (Equiv.swap (1 : Fin 3) 2 j)) hperm_norm hperm_prod
    have heq_x : stdU₀Fun (fun j ↦ y.val (Equiv.swap (1 : Fin 3) 2 j)) = x.val := by
      rw [← hinv_eq y.val]; exact stdU₀_left_inv x.val
    simpa [heq_x] using hfinal

@[simp]
theorem stdU₀Aut_val (x : UnitaryVertex stdHermForm) :
    (stdU₀Aut x).val = stdU₀Fun x.val :=
  (stdIsoOfPreserving_val _ _ _ x).trans (stdU₀Equiv_apply x.val)

private lemma stdU₀Aut_mem_partW (x : UnitaryVertex stdHermForm) :
    stdU₀Aut x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ↔
      x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) :=
  stdIsoOfPreserving_mem_partW _ _ _ x

/-- Standard representative `![1, 0, 0] ∈ partW`. -/
noncomputable def u₁Std : UnitaryVertex stdHermForm :=
  ⟨![1, 0, 0], by rw [stdHermForm_fin3]; simp⟩

/-- Standard representative `![1, 1, ωF4] ∈ partWtilde`. -/
noncomputable def u₃Std : UnitaryVertex stdHermForm :=
  ⟨![1, 1, ωF4], (stdHermForm_self_eq_one_iff _).mpr (Or.inr fun i ↦ by
    fin_cases i <;> [exact one_ne_zero; exact one_ne_zero; exact ωF4_ne_zero])⟩

/-- `u₁Std` lies in the standard half-set `partW`. -/
theorem u₁Std_mem_partW : u₁Std ∈ partW stdHermForm (stdT₀ ∪ stdT 1) := by
  rw [mem_stdPartW_iff]; simp [u₁Std]

/-- `u₃Std` lies in the complementary half-set `partWtilde`. -/
theorem u₃Std_mem_partWtilde : u₃Std ∈ partWtilde stdHermForm stdH₁ := by
  have hnot : u₃Std ∉ partW stdHermForm (stdT₀ ∪ stdT 1) := by
    obtain ⟨_, h0w, _, h1w, _, _⟩ := F4_four_distinct
    rw [mem_stdPartW_iff]; simp [u₃Std, h0w.symm, h1w.symm]
  have hmem : u₃Std ∈ (Set.univ : Set (UnitaryVertex stdHermForm)) := Set.mem_univ u₃Std
  rw [← isNonIsoHyperovalPartition_std.partW_union_partWtilde_eq_univ] at hmem
  change u₃Std ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ∪ partWtilde stdHermForm stdH₁ at hmem
  exact hmem.resolve_left hnot

/-- Explicit word decomposition of the orbit reduction: every vertex of `stdSwitchedGraph` is
sent to `u₁Std` or `u₃Std` by an explicit composition of `stdPermAut`, `stdDiagAut`, `stdU₀Aut`,
and `stdFrobAut`. -/
theorem exists_stdSwitchedWord_to_u₁_or_u₃ (u : UnitaryVertex stdHermForm) :
    (∃ σ : Equiv.Perm (Fin 3), ∃ d : Fin 3 → F4ˣ, ∃ hdet : d 0 * d 1 * d 2 = 1,
      ((stdPermAut σ).trans (stdDiagAut d hdet)) u = u₁Std) ∨
    (∃ d : Fin 3 → F4ˣ, ∃ hdet : d 0 * d 1 * d 2 = 1,
      ((stdDiagAut d hdet).trans stdU₀Aut) u = u₁Std) ∨
    (∃ d : Fin 3 → F4ˣ, ∃ hdet : d 0 * d 1 * d 2 = 1,
      stdDiagAut d hdet u = u₃Std) ∨
    (∃ d : Fin 3 → F4ˣ, ∃ hdet : d 0 * d 1 * d 2 = 1,
      ((stdDiagAut d hdet).trans stdFrobAut) u = u₃Std) := by
  have hu_cases := (stdHermForm_self_eq_one_iff u.val).mp u.norm_eq_one
  rcases hu_cases with ⟨i, c, hi⟩ | hall
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 i
    let u' := stdPermAut σ u
    have hu' : u'.val = Pi.single (0 : Fin 3) (c : F4) := by
      ext k
      have hk : u'.val k = u.val (σ.symm k) := by
        change (stdPermAut σ u).val k = _
        rw [stdPermAut_val]; rfl
      rw [hk, show σ.symm = σ from Equiv.swap_inv 0 i, hi]
      by_cases hk0 : k = 0
      · subst hk0; simp [σ]
      · have hne : σ k ≠ i := fun h ↦ hk0 (σ.injective (by simpa [σ] using h))
        simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hk0]
    let d : Fin 3 → F4ˣ := ![c⁻¹, c, 1]
    have hdet : d 0 * d 1 * d 2 = 1 := by simp [d]
    refine Or.inl ⟨σ, d, hdet, ?_⟩
    apply UnitaryVertex.ext; ext k
    change ((stdDiagAut d hdet) u').val k = u₁Std.val k
    rw [stdDiagAut_val]
    change (d k : F4) * u'.val k = u₁Std.val k
    rw [hu']
    fin_cases k <;> simp [d, u₁Std]
  · let c₀ := Units.mk0 (u.val 0) (hall 0)
    let c₁ := Units.mk0 (u.val 1) (hall 1)
    let c₂ := Units.mk0 (u.val 2) (hall 2)
    let p : F4ˣ := c₀ * c₁ * c₂
    rcases mem_F4_cases (p : F4) with hp0 | hp1 | hpw | hpw1
    · exact (p.ne_zero hp0).elim
    · let d : Fin 3 → F4ˣ := ![c₀⁻¹, c₁⁻¹, c₂⁻¹]
      have hdet : d 0 * d 1 * d 2 = 1 := by
        have hp_eq : p = 1 := Units.ext hp1
        calc d 0 * d 1 * d 2 = c₀⁻¹ * c₁⁻¹ * c₂⁻¹ := by
              simp only [d, vec3_0, vec3_1, vec3_2]
          _ = (c₂ * c₁ * c₀)⁻¹ := by simp [mul_inv_rev, mul_assoc]
          _ = (c₀ * c₁ * c₂)⁻¹ := by congr 1; ac_rfl
          _ = 1 := by rw [show c₀ * c₁ * c₂ = p from rfl, hp_eq, inv_one]
      refine Or.inr (Or.inl ⟨d, hdet, ?_⟩)
      apply UnitaryVertex.ext; ext k
      change (stdU₀Aut ((stdDiagAut d hdet) u)).val k = u₁Std.val k
      have hdiag : ((stdDiagAut d hdet) u).val = ![1, 1, 1] := by
        ext j
        rw [stdDiagAut_val]
        fin_cases j <;> simp [stdDiagEquiv, d, c₀, c₁, c₂, inv_mul_cancel₀ (hall _)]
      rw [stdU₀Aut_val]
      change stdU₀Equiv ((stdDiagAut d hdet) u).val k = u₁Std.val k
      rw [hdiag]
      have hsum' : (1 : F4) + (ωF4 + 1) + ωF4 = 0 := by
        rw [add_right_comm (1 : F4) (ωF4 + 1) ωF4]; exact U₀_aux_identities.2.2.2.2
      fin_cases k <;>
        simp [stdU₀Equiv, stdU₀Fun, u₁Std, add_self_F4, U₀_aux_identities.2.2.2.2, hsum']
    · let uω := Units.mk0 ωF4 ωF4_ne_zero
      let d : Fin 3 → F4ˣ := ![c₀⁻¹, c₁⁻¹, uω * c₂⁻¹]
      have hdet : d 0 * d 1 * d 2 = 1 := by
        have hp_eq : p = uω := Units.ext hpw
        calc d 0 * d 1 * d 2 = uω * (c₀⁻¹ * c₁⁻¹ * c₂⁻¹) := by
              simp only [d, vec3_0, vec3_1, vec3_2]
              rw [mul_left_comm (c₀⁻¹ * c₁⁻¹) uω c₂⁻¹]
          _ = uω * (c₀ * c₁ * c₂)⁻¹ := by congr 1; simp only [mul_inv_rev]; ac_rfl
          _ = uω * uω⁻¹ := by rw [show c₀ * c₁ * c₂ = p from rfl, hp_eq]
          _ = 1 := mul_inv_cancel uω
      refine Or.inr (Or.inr (Or.inl ⟨d, hdet, ?_⟩))
      apply UnitaryVertex.ext; ext k
      rw [stdDiagAut_val]
      fin_cases k <;>
        simp [stdDiagEquiv, d, c₀, c₁, c₂, uω, u₃Std, mul_assoc, inv_mul_cancel₀ (hall _)]
    · let uω1 := Units.mk0 (ωF4 + 1) F4_four_distinct.2.2.1.symm
      let d : Fin 3 → F4ˣ := ![c₀⁻¹, c₁⁻¹, uω1 * c₂⁻¹]
      have hdet : d 0 * d 1 * d 2 = 1 := by
        have hp_eq : p = uω1 := Units.ext hpw1
        calc d 0 * d 1 * d 2 = uω1 * (c₀⁻¹ * c₁⁻¹ * c₂⁻¹) := by
              simp only [d, vec3_0, vec3_1, vec3_2]
              rw [mul_left_comm (c₀⁻¹ * c₁⁻¹) uω1 c₂⁻¹]
          _ = uω1 * (c₀ * c₁ * c₂)⁻¹ := by congr 1; simp only [mul_inv_rev]; ac_rfl
          _ = uω1 * uω1⁻¹ := by rw [show c₀ * c₁ * c₂ = p from rfl, hp_eq]
          _ = 1 := mul_inv_cancel uω1
      refine Or.inr (Or.inr (Or.inr ⟨d, hdet, ?_⟩))
      apply UnitaryVertex.ext; ext k
      change σF4 (((stdDiagAut d hdet) u).val k) = u₃Std.val k
      rw [stdDiagAut_val]
      fin_cases k <;>
        simp [stdDiagEquiv, d, c₀, c₁, c₂, uω1, u₃Std, mul_assoc, inv_mul_cancel₀ (hall _),
          σF4_ωF4_add_one]

/-- Every vertex of `stdSwitchedGraph` is mapped to `u₁Std` or `u₃Std` by a `partW`-preserving
graph automorphism of `stdSwitchedGraph`. -/
theorem exists_stdSwitchedAut_to_u₁_or_u₃ (u : UnitaryVertex stdHermForm) :
    ∃ φ : stdSwitchedGraph ≃g stdSwitchedGraph,
      (∀ x, φ x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ↔
        x ∈ partW stdHermForm (stdT₀ ∪ stdT 1)) ∧
      (φ u = u₁Std ∨ φ u = u₃Std) := by
  rcases exists_stdSwitchedWord_to_u₁_or_u₃ u with
    ⟨σ, d, hdet, h⟩ | ⟨d, hdet, h⟩ | ⟨d, hdet, h⟩ | ⟨d, hdet, h⟩
  · refine ⟨(stdPermAut σ).trans (stdDiagAut d hdet), fun x ↦ ?_, Or.inl h⟩
    simp only [RelIso.trans_apply]
    rw [stdDiagAut_mem_partW, stdPermAut_mem_partW]
  · refine ⟨(stdDiagAut d hdet).trans stdU₀Aut, fun x ↦ ?_, Or.inl h⟩
    simp only [RelIso.trans_apply]
    rw [stdU₀Aut_mem_partW, stdDiagAut_mem_partW]
  · exact ⟨stdDiagAut d hdet, fun x ↦ stdDiagAut_mem_partW d hdet x, Or.inr h⟩
  · refine ⟨(stdDiagAut d hdet).trans stdFrobAut, fun x ↦ ?_, Or.inr h⟩
    simp only [RelIso.trans_apply]
    rw [stdFrobAut_mem_partW, stdDiagAut_mem_partW]

end Papers.arxiv_2601_12235
