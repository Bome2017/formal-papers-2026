module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Schachermayer, Josef Teichmann,
   Valentin Tissot-Daguette, "An Elementary Proof of the Hambly-Lyons Uniqueness Theorem",
   arXiv:2609.12283, https://arxiv.org/abs/2609.12283. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Connected.TopologicalArc
public import TauCeti.Topology.JordanCurve.Basic

import PaperLib.Topology.Path.ArcConnected
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.Complex.ContinuousLog.Basic

/-!
# Compact Metric Trees, Tree-Like Paths, and Zero Logarithm Monodromy

This module formalizes compact metric trees, tree-like paths, quotient continuity and Tietze
extension of loop factorizations, and zero complex-logarithm monodromy for loops in circle-free
Hausdorff spaces and compact trees, under standard Lean axioms.

In a compact metric space `T`, the unique-arc condition defining a compact tree (`IsCompactTree`) is
shown to be equivalent both to uniqueness of injective continuous curves up to monotone
reparametrization and to path-connectedness together with absence of embedded Jordan curves
(`TauCeti.IsJordanCurve`). Consequently, every continuous image of a compact path-connected space in
a compact tree is again a compact tree, and any loop factoring through a compact tree has zero
complex-logarithm monodromy around points outside its trace.

## Main declarations

- `IsCompactTree`: compact connected metric spaces in which any two distinct points
  are joined by a unique embedded arc (`TopologicalSpace.IsArcBetween`).
- `compactTreeArc`: the canonical segment `[a, b]` in a compact tree (`{a}` when
  `a = b`, and the unique arc between `a` and `b` when `a ≠ b`), with endpoint, symmetry,
  compactness, connectedness, and uniqueness lemmas.
- `range_eq_iff_existsUnique_orderIso_comp`,
  `isCompactTree_iff_unique_injective_curve`,
  `isCompactTree_iff_unique_injective_curve_orderIso`: equivalence between unique
  embedded arcs and uniqueness of continuous injective curves up to order-preserving
  reparametrization.
- `IsCompactTree.not_isJordanCurve`,
  `isCompactTree_of_no_isJordanCurve`,
  `isCompactTree_iff_no_isJordanCurve`,
  `isCompactTree_range`: circle-free characterization of compact trees and closure
  under continuous images of compact path-connected spaces, together with concrete instances on
  `PUnit`, `unitInterval`, and `Set.Icc a b` and the negative benchmark
  `not_isCompactTree_circle`.
- `IsTreeLikePath`, `unitIntervalTent`: tree-like paths
  `γ : unitInterval → E` factoring over a continuous loop in a compact metric tree, with endpoint
  coincidence, continuity, post-composition, topological-group translation, time-reversal,
  reparametrization, and folded tent-excursion witnesses.
- `continuousOn_range_of_comp_loop`,
  `exists_continuousOn_range_factor_of_eq_on_fibers`,
  `exists_continuous_factor_of_eq_on_fibers`,
  `exists_continuous_factor_of_continuousLinearEquiv`,
  `IsTreeLikePath.of_eq_on_fibers`: automatic continuity on `Set.range τ` via
  compactness quotient maps and global continuous extension to `T` via the Tietze extension theorem.
- `exp_lift_eq_endpoints_of_no_isJordanCurve`,
  `exp_lift_eq_endpoints_of_isTreeLikePath_continuousOn`,
  `exp_lift_eq_endpoints_of_isTreeLikePath`: vanishing complex-logarithm monodromy
  (`u 1 = u 0`) for continuous exponential lifts along loops in circle-free Hausdorff spaces and
  along tree-like paths.

## Source correspondence

Citing Walter Schachermayer, Josef Teichmann, and Valentin Tissot-Daguette, *An Elementary Proof of
the Hambly--Lyons Uniqueness Theorem* (`arXiv:2609.12283`,
`hambly_lyons_20260528.tex`):
- Section 3, Definition of compact tree: `IsCompactTree`,
  `isCompactTree_iff`, `compactTreeArc`, `compactTreeArc_def`, `compactTreeArc_self`,
  `isArcBetween_compactTreeArc_of_ne`, `isArcBetween_compactTreeArc_iff`,
  `eq_compactTreeArc_of_isArcBetween`, `isArcBetween_iff_eq_compactTreeArc`, `compactTreeArc_comm`,
  `left_mem_compactTreeArc`, `right_mem_compactTreeArc`, `compactTreeArc_nonempty`,
  `isCompact_compactTreeArc`, `isClosed_compactTreeArc`, `isConnected_compactTreeArc`,
  `IsCompactTree.pathConnectedSpace`, `range_eq_iff_existsUnique_orderIso_comp`,
  `isCompactTree_iff_unique_injective_curve`,
  `isCompactTree_iff_unique_injective_curve_orderIso`, `IsCompactTree.of_homeomorph`,
  `isCompactTree_of_subsingleton`, `instIsCompactTreePUnit`, `instIsCompactTreeUnitInterval`,
  `isCompactTree_Icc`, `not_isCompactTree_circle`.
- Section 3 and Section 4, circle-free
  compact-tree criterion: `IsCompactTree.not_isJordanCurve`, `isCompactTree_of_no_isJordanCurve`,
  `isCompactTree_iff_no_isJordanCurve`, `isCompactTree_range`.
- Section 3, Definition of tree-like path: `IsTreeLikePath`,
  `isTreeLikePath_def`, `isTreeLikePath_iff`, `IsTreeLikePath.of_compactTree`,
  `IsTreeLikePath.endpoints_eq`, `IsTreeLikePath.continuous`, `IsTreeLikePath.comp_continuous`,
  `IsTreeLikePath.comp_continuousOn`, `IsTreeLikePath_const`, `IsTreeLikePath.add_const`,
  `IsTreeLikePath.const_add`, `IsTreeLikePath.sub_const`, `IsTreeLikePath.neg`,
  `isTreeLikePath_add_const_iff`, `isTreeLikePath_const_add_iff`, `isTreeLikePath_sub_const_iff`,
  `isTreeLikePath_neg_iff`, `IsTreeLikePath.symm`, `isTreeLikePath_symm_iff`,
  `IsTreeLikePath.comp_reparam`, `tent_mem_unitInterval`, `unitIntervalTent`,
  `unitIntervalTent_def`, `coe_unitIntervalTent`, `unitIntervalTent_zero`, `unitIntervalTent_one`,
  `continuous_unitIntervalTent`, `isTreeLikePath_comp_unitIntervalTent`, `isTreeLikePath_tent`.
- Section 3, Remark `\label{openmap}` and Proposition `\label{prop:lifts-tree-like}`:
  `continuousOn_range_of_comp_loop`, `exists_continuousOn_range_factor_of_eq_on_fibers`,
  `exists_continuous_factor_of_eq_on_fibers`, `exists_continuous_factor_of_continuousLinearEquiv`,
  `IsTreeLikePath.of_eq_on_fibers`.
- Section 3, topological core of Lemma `\label{lem:2DTreeLikeLemma}`:
  `exp_lift_eq_endpoints_of_no_isJordanCurve`,
  `exp_lift_eq_endpoints_of_isTreeLikePath_continuousOn`,
  `exp_lift_eq_endpoints_of_isTreeLikePath`.

## Formalization Notes

None.
-/

@[expose] public section

open Function Set Topology
open scoped unitInterval

namespace Papers.arxiv_2609_12283

open TopologicalSpace

/-! ### Compact metric trees and canonical segments -/

section CompactTree

/-- A metric space `T` is a *compact tree* if it is compact and connected and any two distinct
points `a ≠ b` in `T` are joined by a unique embedded arc. -/
class IsCompactTree (T : Type*) [MetricSpace T] : Prop extends
    CompactSpace T, ConnectedSpace T where
  /-- Any two distinct points `a ≠ b` in `T` are connected by a unique embedded arc. -/
  existsUnique_isArcBetween : ∀ a b : T, a ≠ b →
    ∃! A : Set T, TopologicalSpace.IsArcBetween A a b

/-- Unfolded characterization of `IsCompactTree`. -/
theorem isCompactTree_iff (T : Type*) [MetricSpace T] :
    IsCompactTree T ↔
      CompactSpace T ∧ ConnectedSpace T ∧
        ∀ a b : T, a ≠ b → ∃! A : Set T, IsArcBetween A a b :=
  ⟨fun h ↦ ⟨h.toCompactSpace, h.toConnectedSpace, h.existsUnique_isArcBetween⟩,
    fun ⟨hc, hconn, hu⟩ ↦
      { toCompactSpace := hc, toConnectedSpace := hconn, existsUnique_isArcBetween := hu }⟩

section CanonicalArc

variable {T : Type*} [MetricSpace T] [IsCompactTree T]

/-- The canonical segment `[a, b]` joining `a` and `b` in a compact tree `T`: the singleton `{a}`
when `a = b`, and the unique embedded arc between `a` and `b` when `a ≠ b`. -/
noncomputable def compactTreeArc (a b : T) : Set T := by
  classical
  exact if h : a = b then {a} else (IsCompactTree.existsUnique_isArcBetween a b h).choose

/-- Explicit characterization of `compactTreeArc` under any `Decidable (a = b)` instance. -/
theorem compactTreeArc_def (a b : T) [Decidable (a = b)] :
    compactTreeArc a b =
      if h : a = b then {a} else (IsCompactTree.existsUnique_isArcBetween a b h).choose := by
  unfold compactTreeArc
  split_ifs <;> rfl

@[simp, grind =]
theorem compactTreeArc_self (a : T) : compactTreeArc a a = {a} := by
  classical
  rw [compactTreeArc_def, dite_eq_left rfl]

/-- For distinct points `a ≠ b` in a compact tree, `compactTreeArc a b` is an embedded arc between
`a` and `b`. -/
theorem isArcBetween_compactTreeArc_of_ne {a b : T} (h : a ≠ b) :
    IsArcBetween (compactTreeArc a b) a b := by
  classical
  rw [compactTreeArc_def, dite_eq_right h]
  exact (IsCompactTree.existsUnique_isArcBetween a b h).choose_spec.1

/-- `compactTreeArc a b` is an embedded arc between `a` and `b` if and only if `a ≠ b`. -/
theorem isArcBetween_compactTreeArc_iff {a b : T} :
    IsArcBetween (compactTreeArc a b) a b ↔ a ≠ b :=
  ⟨IsArcBetween.ne, isArcBetween_compactTreeArc_of_ne⟩

/-- Any embedded arc between `a` and `b` in a compact tree coincides with `compactTreeArc a b`. -/
theorem eq_compactTreeArc_of_isArcBetween {A : Set T} {a b : T} (h : IsArcBetween A a b) :
    A = compactTreeArc a b := by
  classical
  have hne : a ≠ b := h.ne
  rw [compactTreeArc_def, dite_eq_right hne]
  exact (IsCompactTree.existsUnique_isArcBetween a b hne).choose_spec.2 A h

/-- Characterization of `IsArcBetween A a b` in a compact tree via `compactTreeArc a b`. -/
theorem isArcBetween_iff_eq_compactTreeArc {A : Set T} {a b : T} :
    IsArcBetween A a b ↔ a ≠ b ∧ A = compactTreeArc a b :=
  ⟨fun h ↦ ⟨h.ne, eq_compactTreeArc_of_isArcBetween h⟩,
    fun ⟨hne, hA⟩ ↦ hA ▸ isArcBetween_compactTreeArc_of_ne hne⟩

/-- Symmetry of the canonical segment `[a, b] = [b, a]` in a compact tree. -/
theorem compactTreeArc_comm (a b : T) : compactTreeArc a b = compactTreeArc b a := by
  rcases eq_or_ne a b with rfl | hne
  · rfl
  · exact eq_compactTreeArc_of_isArcBetween (isArcBetween_compactTreeArc_of_ne hne).symm

@[simp]
theorem left_mem_compactTreeArc (a b : T) : a ∈ compactTreeArc a b := by
  rcases eq_or_ne a b with rfl | hne
  · simp
  · exact (isArcBetween_compactTreeArc_of_ne hne).fst_mem

@[simp]
theorem right_mem_compactTreeArc (a b : T) : b ∈ compactTreeArc a b := by
  rcases eq_or_ne a b with rfl | hne
  · simp
  · exact (isArcBetween_compactTreeArc_of_ne hne).snd_mem

@[simp]
theorem compactTreeArc_nonempty (a b : T) : (compactTreeArc a b).Nonempty :=
  ⟨a, left_mem_compactTreeArc a b⟩

@[simp]
theorem isCompact_compactTreeArc (a b : T) : IsCompact (compactTreeArc a b) := by
  rcases eq_or_ne a b with rfl | hne
  · rw [compactTreeArc_self]
    exact isCompact_singleton
  · exact (isArcBetween_compactTreeArc_of_ne hne).isContinuum.isCompact

@[simp]
theorem isClosed_compactTreeArc (a b : T) : IsClosed (compactTreeArc a b) :=
  (isCompact_compactTreeArc a b).isClosed

@[simp]
theorem isConnected_compactTreeArc (a b : T) : IsConnected (compactTreeArc a b) := by
  rcases eq_or_ne a b with rfl | hne
  · rw [compactTreeArc_self]
    exact isConnected_singleton
  · exact (isArcBetween_compactTreeArc_of_ne hne).isContinuum.isConnected

/-- Every compact tree is path-connected: distinct points are joined by an embedded arc. -/
instance IsCompactTree.pathConnectedSpace : PathConnectedSpace T := by
  refine PathConnectedSpace.mk inferInstance fun a b ↦ ?_
  rcases eq_or_ne a b with rfl | hne
  · exact Joined.refl a
  · obtain ⟨f, hf, -, hf0, hf1⟩ := isArcBetween_iff.mp (isArcBetween_compactTreeArc_of_ne hne)
    exact ⟨⟨⟨f, hf.continuous⟩, hf0, hf1⟩⟩

end CanonicalArc

/-! ### Curve-uniqueness and circle-free characterizations -/

/-- Two continuous injective curves `α, β : unitInterval → X` into a Hausdorff space sharing both
endpoints have the same range if and only if `β = α ∘ φ` for a unique order isomorphism
`φ : unitInterval ≃o unitInterval`. -/
theorem range_eq_iff_existsUnique_orderIso_comp {X : Type*} [TopologicalSpace X] [T2Space X]
    {α β : unitInterval → X} (hα_cont : Continuous α) (hα_inj : Injective α)
    (hβ_cont : Continuous β) (hβ_inj : Injective β) (h0 : α 0 = β 0) (h1 : α 1 = β 1) :
    range α = range β ↔ ∃! φ : unitInterval ≃o unitInterval, β = α ∘ φ := by
  constructor
  · intro hrange
    let γ₁ : Path (α 0) (α 1) := ⟨⟨α, hα_cont⟩, rfl, rfl⟩
    let γ₂ : Path (α 0) (α 1) := ⟨⟨β, hβ_cont⟩, h0.symm, h1.symm⟩
    have hγ₁ : Injective γ₁ := hα_inj
    have hγ₂ : Injective γ₂ := hβ_inj
    let ψ : unitInterval ≃ₜ unitInterval := Path.arcReparamHomeomorph hγ₁ hγ₂ hrange
    have hψ_mono : StrictMono ψ := Path.strictMono_arcReparamHomeomorph hγ₁ hγ₂ hrange
    let φ : unitInterval ≃o unitInterval := hψ_mono.orderIsoOfSurjective ψ ψ.surjective
    have hφ_comp : β = α ∘ φ := (Path.comp_arcReparamHomeomorph hγ₁ hγ₂ hrange).symm
    refine ⟨φ, hφ_comp, fun φ' hφ' ↦ ?_⟩
    ext t
    have heq : α (φ' t) = α (φ t) := by
      calc α (φ' t) = β t := (congrFun hφ' t).symm
        _ = α (φ t) := congrFun hφ_comp t
    exact congrArg Subtype.val (hα_inj heq)
  · rintro ⟨φ, rfl, -⟩
    rw [range_comp, φ.surjective.range_eq, image_univ]

/-- Characterization of `IsCompactTree` via existence and trace-uniqueness of continuous injective
curves joining any two distinct points. -/
theorem isCompactTree_iff_unique_injective_curve (T : Type*) [MetricSpace T] :
    IsCompactTree T ↔
      CompactSpace T ∧ ConnectedSpace T ∧
        ∀ a b : T, a ≠ b →
          (∃ α : unitInterval → T, Continuous α ∧ Injective α ∧ α 0 = a ∧ α 1 = b) ∧
          ∀ α β : unitInterval → T,
            Continuous α → Injective α → α 0 = a → α 1 = b →
            Continuous β → Injective β → β 0 = a → β 1 = b →
            range α = range β := by
  rw [isCompactTree_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun a ↦
    forall_congr' fun b ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨A, hA, huniq⟩
    obtain ⟨f, hf, rfl, hf0, hf1⟩ := isArcBetween_iff.mp hA
    refine ⟨⟨f, hf.continuous, hf.injective, hf0, hf1⟩,
      fun α β hαc hαi hα0 hα1 hβc hβi hβ0 hβ1 ↦ ?_⟩
    have hαA : IsArcBetween (range α) a b :=
      isArcBetween_iff.mpr ⟨α, (hαc.isClosedEmbedding hαi).isEmbedding, rfl, hα0, hα1⟩
    have hβA : IsArcBetween (range β) a b :=
      isArcBetween_iff.mpr ⟨β, (hβc.isClosedEmbedding hβi).isEmbedding, rfl, hβ0, hβ1⟩
    exact (huniq (range α) hαA).trans (huniq (range β) hβA).symm
  · rintro ⟨⟨α, hαc, hαi, hα0, hα1⟩, huniq⟩
    refine ⟨range α,
      isArcBetween_iff.mpr ⟨α, (hαc.isClosedEmbedding hαi).isEmbedding, rfl, hα0, hα1⟩,
      fun B hB ↦ ?_⟩
    obtain ⟨β, hβ, rfl, hβ0, hβ1⟩ := isArcBetween_iff.mp hB
    exact huniq β α hβ.continuous hβ.injective hβ0 hβ1 hαc hαi hα0 hα1

/-- Characterization of `IsCompactTree` via existence and uniqueness up to order-preserving
reparametrization `unitInterval ≃o unitInterval` of continuous injective curves between distinct
points. -/
theorem isCompactTree_iff_unique_injective_curve_orderIso (T : Type*) [MetricSpace T] :
    IsCompactTree T ↔
      CompactSpace T ∧ ConnectedSpace T ∧
        ∀ a b : T, a ≠ b →
          (∃ α : unitInterval → T, Continuous α ∧ Injective α ∧ α 0 = a ∧ α 1 = b) ∧
          ∀ α β : unitInterval → T,
            Continuous α → Injective α → α 0 = a → α 1 = b →
            Continuous β → Injective β → β 0 = a → β 1 = b →
            ∃! φ : unitInterval ≃o unitInterval, β = α ∘ φ := by
  rw [isCompactTree_iff_unique_injective_curve]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun a ↦
    forall_congr' fun b ↦ imp_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun α ↦ forall_congr' fun β ↦ imp_congr_right fun hαc ↦
    imp_congr_right fun hαi ↦ imp_congr_right fun hα0 ↦ imp_congr_right fun hα1 ↦
    imp_congr_right fun hβc ↦ imp_congr_right fun hβi ↦ imp_congr_right fun hβ0 ↦
    imp_congr_right fun hβ1 ↦ ?_
  exact range_eq_iff_existsUnique_orderIso_comp hαc hαi hβc hβi
    (hα0.trans hβ0.symm) (hα1.trans hβ1.symm)

/-- A compact tree contains no Jordan curve (`TauCeti.IsJordanCurve`). -/
theorem IsCompactTree.not_isJordanCurve {T : Type*} [MetricSpace T] [IsCompactTree T]
    (C : Set T) : ¬ TauCeti.IsJordanCurve C := by
  intro hC
  obtain ⟨e⟩ := TauCeti.isJordanCurve_iff.mp hC
  obtain ⟨_, ⟨α₁, α₂, hα₁, hα₂, hne_rng⟩, _⟩ := Path.exists_distinct_arcs_circle
  let f : Circle → T := TauCeti.jordanParam e
  have hf_cont : Continuous f := TauCeti.continuous_jordanParam e
  have hf_inj : Injective f := TauCeti.jordanParam_injective e
  have hf_emb : IsEmbedding f := (hf_cont.isClosedEmbedding hf_inj).isEmbedding
  have h1 : IsArcBetween (range (f ∘ α₁)) (f 1) (f (-1)) :=
    isArcBetween_iff.mpr
      ⟨f ∘ α₁, hf_emb.comp (α₁.isClosedEmbedding_of_injective hα₁).isEmbedding, rfl,
        by simp [α₁.source], by simp [α₁.target]⟩
  have h2 : IsArcBetween (range (f ∘ α₂)) (f 1) (f (-1)) :=
    isArcBetween_iff.mpr
      ⟨f ∘ α₂, hf_emb.comp (α₂.isClosedEmbedding_of_injective hα₂).isEmbedding, rfl,
        by simp [α₂.source], by simp [α₂.target]⟩
  have heq : f '' range α₁ = f '' range α₂ := by
    rw [← range_comp, ← range_comp]
    exact (eq_compactTreeArc_of_isArcBetween h1).trans (eq_compactTreeArc_of_isArcBetween h2).symm
  exact hne_rng (hf_inj.image_injective heq)

/-- Any compact path-connected metric space containing no Jordan curve is a compact tree. -/
theorem isCompactTree_of_no_isJordanCurve {T : Type*} [MetricSpace T] [CompactSpace T]
    [PathConnectedSpace T] (hno : ∀ C : Set T, ¬ TauCeti.IsJordanCurve C) :
    IsCompactTree T where
  existsUnique_isArcBetween a b hab := by
    obtain ⟨α, hα_inj, -⟩ :=
      isPathConnected_univ.exists_injective_path (mem_univ a) (mem_univ b) hab
    refine ⟨range α,
      isArcBetween_iff.mpr
        ⟨α, (α.isClosedEmbedding_of_injective hα_inj).isEmbedding, rfl, α.source, α.target⟩,
      fun B hB ↦ ?_⟩
    obtain ⟨f, hf, rfl, hf0, hf1⟩ := isArcBetween_iff.mp hB
    let β : Path a b := ⟨⟨f, hf.continuous⟩, hf0, hf1⟩
    exact Path.range_eq_of_no_isJordanCurve (Y := univ) (fun C _ ↦ hno C)
      (show Injective β from hf.injective) hα_inj (subset_univ _) (subset_univ _)

/-- A metric space `T` is a compact tree if and only if `T` is compact, path-connected, and contains
no Jordan curve. -/
theorem isCompactTree_iff_no_isJordanCurve (T : Type*) [MetricSpace T] :
    IsCompactTree T ↔
      CompactSpace T ∧ PathConnectedSpace T ∧ ∀ C : Set T, ¬ TauCeti.IsJordanCurve C :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance, IsCompactTree.not_isJordanCurve⟩,
    fun ⟨_, _, hno⟩ ↦ isCompactTree_of_no_isJordanCurve hno⟩

/-- Homeomorphism invariance of `IsCompactTree` between metric spaces. -/
theorem IsCompactTree.of_homeomorph {T S : Type*} [MetricSpace T] [MetricSpace S]
    [IsCompactTree T] (e : T ≃ₜ S) : IsCompactTree S := by
  have : CompactSpace S := e.compactSpace
  have : PathConnectedSpace S := e.surjective.pathConnectedSpace e.continuous
  refine isCompactTree_of_no_isJordanCurve fun C hC ↦ ?_
  exact IsCompactTree.not_isJordanCurve (e.symm '' C) (hC.image_homeomorph e.symm)

/-- In a compact tree `T`, the continuous image `Set.range τ` of any compact path-connected space
is again a compact tree in the subspace metric. -/
theorem isCompactTree_range {X T : Type*} [TopologicalSpace X] [CompactSpace X]
    [PathConnectedSpace X] [MetricSpace T] [IsCompactTree T] {τ : X → T} (hτ : Continuous τ) :
    IsCompactTree (range τ) := by
  have : CompactSpace (range τ) := isCompact_iff_compactSpace.mp (isCompact_range hτ)
  have : PathConnectedSpace (range τ) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_range hτ)
  refine isCompactTree_of_no_isJordanCurve fun C hC ↦ ?_
  exact IsCompactTree.not_isJordanCurve (Subtype.val '' C)
    (hC.image continuous_subtype_val.continuousOn Subtype.val_injective.injOn)

/-! ### Concrete compact-tree instances and negative benchmark -/

/-- Every nonempty subsingleton metric space is a compact tree. -/
theorem isCompactTree_of_subsingleton (T : Type*) [MetricSpace T] [Nonempty T] [Subsingleton T] :
    IsCompactTree T where
  existsUnique_isArcBetween a b hab := (hab (Subsingleton.elim a b)).elim

/-- `PUnit` is a compact tree. -/
instance instIsCompactTreePUnit : IsCompactTree PUnit :=
  isCompactTree_of_subsingleton PUnit

/-- Every nonempty compact real interval `Set.Icc a b` (`a ≤ b`) is a compact tree. -/
theorem isCompactTree_Icc {a b : ℝ} (hab : a ≤ b) : IsCompactTree (Icc a b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have : Nonempty (Icc a a) := ⟨⟨a, left_mem_Icc.mpr le_rfl⟩⟩
    have : Subsingleton (Icc a a) :=
      ⟨fun x y ↦ Subtype.ext (by linarith [x.2.1, x.2.2, y.2.1, y.2.2])⟩
    exact isCompactTree_of_subsingleton (Icc a a)
  · have : CompactSpace (Icc (0 : ℝ) 1) := inferInstance
    have : PathConnectedSpace (Icc (0 : ℝ) 1) :=
      isPathConnected_iff_pathConnectedSpace.mp
        ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, left_mem_Icc.mpr zero_le_one⟩)
    have hI : IsCompactTree unitInterval := by
      refine isCompactTree_of_no_isJordanCurve fun C hC ↦ ?_
      exact Path.no_isJordanCurve_Icc_and_unique_arc_real.1 (Subtype.val '' C)
        (by rintro _ ⟨x, -, rfl⟩; exact x.2)
        (hC.image continuous_subtype_val.continuousOn Subtype.val_injective.injOn)
    exact @IsCompactTree.of_homeomorph unitInterval (Icc a b) _ _ hI
      (iccHomeomorphUnitInterval hlt).symm

/-- The unit interval `[0, 1]` is a compact tree. -/
instance instIsCompactTreeUnitInterval : IsCompactTree unitInterval :=
  isCompactTree_Icc zero_le_one

/-- Negative benchmark: the unit circle `Circle` is not a compact tree. -/
theorem not_isCompactTree_circle : ¬ IsCompactTree Circle := fun h ↦
  @IsCompactTree.not_isJordanCurve Circle _ h univ Path.exists_distinct_arcs_circle.2.2

end CompactTree

/-! ### Tree-like paths -/

section TreeLikePath

/-- A path `γ : unitInterval → E` in a topological space `E` is *tree-like* if there exist a
compact metric tree `T`, a continuous loop `τ : unitInterval → T` (`τ 0 = τ 1`), and a continuous
map `ψ : T → E` such that `γ = ψ ∘ τ`. -/
def IsTreeLikePath {E : Type*} [TopologicalSpace E] (γ : unitInterval → E) : Prop :=
  ∃ (T : Type) (_ : MetricSpace T) (_ : IsCompactTree T)
    (τ : unitInterval → T) (ψ : T → E),
    Continuous τ ∧ τ 0 = τ 1 ∧ Continuous ψ ∧ γ = ψ ∘ τ

/-- Explicit unfolding of `IsTreeLikePath`. -/
theorem isTreeLikePath_def {E : Type*} [TopologicalSpace E] (γ : unitInterval → E) :
    IsTreeLikePath γ =
      ∃ (T : Type) (_ : MetricSpace T) (_ : IsCompactTree T)
        (τ : unitInterval → T) (ψ : T → E),
        Continuous τ ∧ τ 0 = τ 1 ∧ Continuous ψ ∧ γ = ψ ∘ τ :=
  rfl

/-- Equivalence form of `IsTreeLikePath`. -/
theorem isTreeLikePath_iff {E : Type*} [TopologicalSpace E] {γ : unitInterval → E} :
    IsTreeLikePath γ ↔
      ∃ (T : Type) (_ : MetricSpace T) (_ : IsCompactTree T)
        (τ : unitInterval → T) (ψ : T → E),
        Continuous τ ∧ τ 0 = τ 1 ∧ Continuous ψ ∧ γ = ψ ∘ τ :=
  Iff.rfl

/-- Constructor for `IsTreeLikePath` from an explicit compact metric tree `T : Type`. -/
theorem IsTreeLikePath.of_compactTree {T : Type} [MetricSpace T] [IsCompactTree T]
    {E : Type*} [TopologicalSpace E] {τ : unitInterval → T} {ψ : T → E} {γ : unitInterval → E}
    (hτ : Continuous τ) (hloop : τ 0 = τ 1) (hψ : Continuous ψ) (hγ : γ = ψ ∘ τ) :
    IsTreeLikePath γ :=
  ⟨T, inferInstance, inferInstance, τ, ψ, hτ, hloop, hψ, hγ⟩

/-- Every tree-like path is a closed loop (`γ 0 = γ 1`). -/
theorem IsTreeLikePath.endpoints_eq {E : Type*} [TopologicalSpace E] {γ : unitInterval → E}
    (h : IsTreeLikePath γ) : γ 0 = γ 1 := by
  obtain ⟨T, _, _, τ, ψ, _, hloop, _, rfl⟩ := h
  exact congrArg ψ hloop

/-- Every tree-like path is continuous. -/
theorem IsTreeLikePath.continuous {E : Type*} [TopologicalSpace E] {γ : unitInterval → E}
    (h : IsTreeLikePath γ) : Continuous γ := by
  obtain ⟨T, _, _, τ, ψ, hτ, _, hψ, rfl⟩ := h
  exact hψ.comp hτ

/-- Post-composing a tree-like path with a continuous map preserves `IsTreeLikePath`. -/
theorem IsTreeLikePath.comp_continuous {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {γ : unitInterval → E} (h : IsTreeLikePath γ) {g : E → F} (hg : Continuous g) :
    IsTreeLikePath (g ∘ γ) := by
  obtain ⟨T, hM, hTree, τ, ψ, hτ, hloop, hψ, rfl⟩ := h
  exact ⟨T, hM, hTree, τ, g ∘ ψ, hτ, hloop, hg.comp hψ, rfl⟩

/-- Post-composing a tree-like path `γ` with a map continuous on `Set.range γ` preserves
`IsTreeLikePath`, obtained by restricting the factoring compact tree to `Set.range τ`. -/
theorem IsTreeLikePath.comp_continuousOn {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {γ : unitInterval → E} (h : IsTreeLikePath γ) {g : E → F}
    (hg : ContinuousOn g (range γ)) :
    IsTreeLikePath (g ∘ γ) := by
  obtain ⟨T, hM, hTree, τ, ψ, hτ, hloop, hψ, rfl⟩ := h
  let _ : MetricSpace T := hM
  let _ : IsCompactTree T := hTree
  have hSubTree : IsCompactTree (range τ) := isCompactTree_range hτ
  let τ' : unitInterval → range τ := rangeFactorization τ
  have hτ'_cont : Continuous τ' := hτ.rangeFactorization
  have hτ'_loop : τ' 0 = τ' 1 := Subtype.ext hloop
  let ψ' : range τ → F := fun y ↦ g (ψ y.1)
  have hψ'_cont : Continuous ψ' := by
    refine hg.comp_continuous (hψ.comp continuous_subtype_val) fun y ↦ ?_
    obtain ⟨t, ht⟩ := y.2
    exact ⟨t, congrArg ψ ht⟩
  exact ⟨range τ, inferInstance, hSubTree, τ', ψ', hτ'_cont, hτ'_loop, hψ'_cont, rfl⟩

/-- Every constant path is tree-like. -/
@[simp]
theorem isTreeLikePath_const {E : Type*} [TopologicalSpace E] (x : E) :
    IsTreeLikePath (fun _ ↦ x) :=
  ⟨PUnit, inferInstance, inferInstance, fun _ ↦ PUnit.unit, fun _ ↦ x,
    continuous_const, rfl, continuous_const, rfl⟩

/-- Right translation by a constant preserves `IsTreeLikePath`. -/
theorem IsTreeLikePath.add_const {G : Type*} [TopologicalSpace G] [Add G] [ContinuousAdd G]
    {γ : unitInterval → G} (h : IsTreeLikePath γ) (c : G) :
    IsTreeLikePath (fun t ↦ γ t + c) :=
  h.comp_continuous (continuous_id.add continuous_const)

/-- Left translation by a constant preserves `IsTreeLikePath`. -/
theorem IsTreeLikePath.const_add {G : Type*} [TopologicalSpace G] [Add G] [ContinuousAdd G]
    {γ : unitInterval → G} (h : IsTreeLikePath γ) (c : G) :
    IsTreeLikePath (fun t ↦ c + γ t) :=
  h.comp_continuous (continuous_const.add continuous_id)

/-- Negation in a topological additive group preserves `IsTreeLikePath`. -/
theorem IsTreeLikePath.neg {G : Type*} [TopologicalSpace G] [Neg G] [ContinuousNeg G]
    {γ : unitInterval → G} (h : IsTreeLikePath γ) :
    IsTreeLikePath (fun t ↦ -γ t) :=
  h.comp_continuous continuous_neg

/-- Subtracting a constant in a topological additive group preserves `IsTreeLikePath`. -/
theorem IsTreeLikePath.sub_const {G : Type*} [TopologicalSpace G] [Sub G] [ContinuousSub G]
    {γ : unitInterval → G} (h : IsTreeLikePath γ) (c : G) :
    IsTreeLikePath (fun t ↦ γ t - c) :=
  h.comp_continuous (continuous_id.sub continuous_const)

@[simp]
theorem isTreeLikePath_add_const_iff {G : Type*} [TopologicalSpace G] [AddGroup G]
    [IsTopologicalAddGroup G] {γ : unitInterval → G} {c : G} :
    IsTreeLikePath (fun t ↦ γ t + c) ↔ IsTreeLikePath γ :=
  ⟨fun h ↦ by simpa using h.add_const (-c), fun h ↦ h.add_const c⟩

@[simp]
theorem isTreeLikePath_const_add_iff {G : Type*} [TopologicalSpace G] [AddGroup G]
    [IsTopologicalAddGroup G] {γ : unitInterval → G} {c : G} :
    IsTreeLikePath (fun t ↦ c + γ t) ↔ IsTreeLikePath γ :=
  ⟨fun h ↦ by simpa using h.const_add (-c), fun h ↦ h.const_add c⟩

@[simp]
theorem isTreeLikePath_sub_const_iff {G : Type*} [TopologicalSpace G] [AddGroup G]
    [IsTopologicalAddGroup G] {γ : unitInterval → G} {c : G} :
    IsTreeLikePath (fun t ↦ γ t - c) ↔ IsTreeLikePath γ :=
  ⟨fun h ↦ by simpa using h.add_const c, fun h ↦ h.sub_const c⟩

@[simp]
theorem isTreeLikePath_neg_iff {G : Type*} [TopologicalSpace G] [AddGroup G]
    [IsTopologicalAddGroup G] {γ : unitInterval → G} :
    IsTreeLikePath (fun t ↦ -γ t) ↔ IsTreeLikePath γ :=
  ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

/-- Pre-composing a tree-like path with a continuous map `φ : unitInterval → unitInterval` that
preserves, swaps, or collapses `{0, 1}` yields a tree-like path. -/
theorem IsTreeLikePath.comp_reparam {E : Type*} [TopologicalSpace E] {γ : unitInterval → E}
    (h : IsTreeLikePath γ) {φ : unitInterval → unitInterval} (hφ : Continuous φ)
    (hend : (φ 0 = 0 ∧ φ 1 = 1) ∨ (φ 0 = 1 ∧ φ 1 = 0) ∨ φ 0 = φ 1) :
    IsTreeLikePath (γ ∘ φ) := by
  obtain ⟨T, hM, hTree, τ, ψ, hτ, hloop, hψ, rfl⟩ := h
  refine ⟨T, hM, hTree, τ ∘ φ, ψ, hτ.comp hφ, ?_, hψ, rfl⟩
  rcases hend with ⟨h0, h1⟩ | ⟨h0, h1⟩ | h01
  · simp [h0, h1, hloop]
  · simp [h0, h1, hloop.symm]
  · exact congrArg τ h01

/-- Reversing time (`t ↦ γ (σ t)` with `σ t = 1 - t`) preserves `IsTreeLikePath`. -/
theorem IsTreeLikePath.symm {E : Type*} [TopologicalSpace E] {γ : unitInterval → E}
    (h : IsTreeLikePath γ) : IsTreeLikePath (fun t ↦ γ (σ t)) :=
  h.comp_reparam unitInterval.continuous_symm
    (Or.inr (Or.inl ⟨unitInterval.symm_zero, unitInterval.symm_one⟩))

@[simp]
theorem isTreeLikePath_symm_iff {E : Type*} [TopologicalSpace E] {γ : unitInterval → E} :
    IsTreeLikePath (fun t ↦ γ (σ t)) ↔ IsTreeLikePath γ :=
  ⟨fun h ↦ by simpa using h.symm, fun h ↦ h.symm⟩

/-- For every `t ∈ [0, 1]`, the tent coordinate `min (2t) (2 - 2t)` lies in `[0, 1]`. -/
lemma tent_mem_unitInterval (t : unitInterval) :
    min (2 * (t : ℝ)) (2 - 2 * (t : ℝ)) ∈ unitInterval := by
  refine ⟨le_min (mul_nonneg zero_le_two t.2.1) (by linarith [t.2.2]), ?_⟩
  rcases le_total (t : ℝ) (1 / 2) with ht | ht
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

/-- The canonical tent loop `t ↦ min (2t) (2 - 2t)` on `unitInterval`, traversing `[0, 1]` forward
on `[0, 1/2]` and backward on `[1/2, 1]`. -/
def unitIntervalTent (t : unitInterval) : unitInterval :=
  ⟨min (2 * (t : ℝ)) (2 - 2 * (t : ℝ)), tent_mem_unitInterval t⟩

/-- Explicit definition of `unitIntervalTent`. -/
theorem unitIntervalTent_def (t : unitInterval) :
    unitIntervalTent t = ⟨min (2 * (t : ℝ)) (2 - 2 * (t : ℝ)), tent_mem_unitInterval t⟩ :=
  rfl

@[simp, grind =]
theorem coe_unitIntervalTent (t : unitInterval) :
    (unitIntervalTent t : ℝ) = min (2 * (t : ℝ)) (2 - 2 * (t : ℝ)) :=
  rfl

@[simp]
theorem unitIntervalTent_zero : unitIntervalTent 0 = 0 := by
  ext
  simp

@[simp]
theorem unitIntervalTent_one : unitIntervalTent 1 = 0 := by
  ext
  simp

/-- Continuity of the canonical tent loop `unitIntervalTent`. -/
theorem continuous_unitIntervalTent : Continuous unitIntervalTent :=
  Continuous.subtype_mk
    ((continuous_const.mul continuous_subtype_val).min
      (continuous_const.sub (continuous_const.mul continuous_subtype_val))) _

/-- For any continuous curve `α : unitInterval → E`, the out-and-back excursion
`α ∘ unitIntervalTent` is tree-like (factoring over the compact tree `unitInterval`). -/
theorem isTreeLikePath_comp_unitIntervalTent {E : Type*} [TopologicalSpace E]
    {α : unitInterval → E} (hα : Continuous α) :
    IsTreeLikePath (α ∘ unitIntervalTent) :=
  IsTreeLikePath.of_compactTree continuous_unitIntervalTent
    (unitIntervalTent_zero.trans unitIntervalTent_one.symm) hα rfl

/-- Explicit coordinate form of the tent-excursion tree-like witness: for any continuous
`α : unitInterval → E`, `t ↦ α ⟨min (2t) (2 - 2t), ...⟩` satisfies `IsTreeLikePath`. -/
theorem isTreeLikePath_tent {E : Type*} [TopologicalSpace E] {α : unitInterval → E}
    (hα : Continuous α) :
    IsTreeLikePath (fun t : unitInterval ↦
      α ⟨min (2 * (t : ℝ)) (2 - 2 * (t : ℝ)), tent_mem_unitInterval t⟩) :=
  isTreeLikePath_comp_unitIntervalTent hα

end TreeLikePath

/-! ### Quotient continuity and Tietze extension of loop factorizations -/

section LoopFactorization

/-- If a continuous path `γ : unitInterval → E` factors through a continuous map
`τ : unitInterval → Y` into a Hausdorff space `Y` as `γ = ψ ∘ τ`, then `ψ` is automatically
continuous on `Set.range τ`. -/
theorem continuousOn_range_of_comp_loop {Y E : Type*} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace E] {τ : unitInterval → Y} (hτ : Continuous τ)
    {ψ : Y → E} {γ : unitInterval → E} (hγ_cont : Continuous γ) (hγ : γ = ψ ∘ τ) :
    ContinuousOn ψ (range τ) := by
  let q : unitInterval → range τ := rangeFactorization τ
  have hq_cont : Continuous q := hτ.rangeFactorization
  have hq_surj : Surjective q := fun ⟨_, t, rfl⟩ ↦ ⟨t, rfl⟩
  have hq_quot : IsQuotientMap q :=
    hq_cont.isClosedMap.isQuotientMap hq_cont hq_surj
  rw [continuousOn_iff_continuous_domRestrict, hq_quot.continuous_iff]
  have hcomp : (range τ).domRestrict ψ ∘ q = γ := funext fun t ↦ (congrFun hγ t).symm
  rwa [hcomp]

/-- If `τ : unitInterval → Y` is continuous into a Hausdorff space `Y` and `F : unitInterval → E`
is continuous and constant on the fibers of `τ`, then `F` descends to a continuous map
`ψ₀ : Set.range τ → E`. -/
theorem exists_continuousOn_range_factor_of_eq_on_fibers {Y E : Type*} [TopologicalSpace Y]
    [T2Space Y] [TopologicalSpace E] {τ : unitInterval → Y} (hτ : Continuous τ)
    {F : unitInterval → E} (hF : Continuous F)
    (hfibers : ∀ s t : unitInterval, τ s = τ t → F s = F t) :
    ∃ ψ₀ : range τ → E, Continuous ψ₀ ∧ ∀ t : unitInterval, ψ₀ (rangeFactorization τ t) = F t := by
  let q : unitInterval → range τ := rangeFactorization τ
  have hq_cont : Continuous q := hτ.rangeFactorization
  have hq_surj : Surjective q := fun ⟨_, t, rfl⟩ ↦ ⟨t, rfl⟩
  have hq_quot : IsQuotientMap q :=
    hq_cont.isClosedMap.isQuotientMap hq_cont hq_surj
  let ψ₀ : range τ → E := fun y ↦ F y.2.choose
  have hψ₀_eq : ∀ t : unitInterval, ψ₀ (q t) = F t := fun t ↦ hfibers _ t (q t).2.choose_spec
  have hψ₀_cont : Continuous ψ₀ := by
    rw [hq_quot.continuous_iff]
    exact hF.congr fun t ↦ (hψ₀_eq t).symm
  exact ⟨ψ₀, hψ₀_cont, hψ₀_eq⟩

/-- Global continuous factorization via Tietze extension: if `T` is a metric space, `E` is
homeomorphic to a real product `ι → ℝ`, `τ : unitInterval → T` is continuous, and
`F : unitInterval → E` is continuous and constant on the fibers of `τ`, then `F` extends to a
globally continuous factorization `F = ψ ∘ τ` with `ψ : T → E`. -/
theorem exists_continuous_factor_of_eq_on_fibers {T E ι : Type*} [MetricSpace T]
    [TopologicalSpace E] (e : E ≃ₜ (ι → ℝ)) {τ : unitInterval → T} (hτ : Continuous τ)
    {F : unitInterval → E} (hF : Continuous F)
    (hfibers : ∀ s t : unitInterval, τ s = τ t → F s = F t) :
    ∃ ψ : T → E, Continuous ψ ∧ F = ψ ∘ τ := by
  obtain ⟨ψ₀, hψ₀_cont, hψ₀_eq⟩ :=
    exists_continuousOn_range_factor_of_eq_on_fibers hτ hF hfibers
  have hs : IsClosed (range τ) := (isCompact_range hτ).isClosed
  let f₁ : C(range τ, ι → ℝ) := ⟨e ∘ ψ₀, e.continuous.comp hψ₀_cont⟩
  obtain ⟨g₁, hg₁⟩ := ContinuousMap.exists_restrict_eq hs f₁
  refine ⟨fun x ↦ e.symm (g₁ x), e.symm.continuous.comp g₁.continuous, ?_⟩
  funext t
  have hval : g₁ (τ t) = e (ψ₀ (rangeFactorization τ t)) := by
    have := congrArg (fun h : C(range τ, ι → ℝ) ↦ h (rangeFactorization τ t)) hg₁
    simpa [f₁] using this
  rw [comp_apply, hval, e.symm_apply_apply, hψ₀_eq]

/-- Continuous-linear-equivalence specialization of `exists_continuous_factor_of_eq_on_fibers` for
any topological real module `E ≃L[ℝ] (ι → ℝ)` (such as Euclidean spaces, truncated tensor
algebras, or extended tensor algebras). -/
theorem exists_continuous_factor_of_continuousLinearEquiv {T E ι : Type*} [MetricSpace T]
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] (e : E ≃L[ℝ] (ι → ℝ))
    {τ : unitInterval → T} (hτ : Continuous τ) {F : unitInterval → E} (hF : Continuous F)
    (hfibers : ∀ s t : unitInterval, τ s = τ t → F s = F t) :
    ∃ ψ : T → E, Continuous ψ ∧ F = ψ ∘ τ :=
  exists_continuous_factor_of_eq_on_fibers e.toHomeomorph hτ hF hfibers

/-- Any continuous path `F : unitInterval → E` constant on the fibers of a continuous loop
`τ : unitInterval → T` in a compact metric tree `T : Type` is tree-like (factoring continuously
through the compact subtree `Set.range τ`). -/
theorem IsTreeLikePath.of_eq_on_fibers {T : Type} [MetricSpace T] [IsCompactTree T]
    {E : Type*} [TopologicalSpace E] {τ : unitInterval → T} (hτ : Continuous τ)
    (hloop : τ 0 = τ 1) {F : unitInterval → E} (hF : Continuous F)
    (hfibers : ∀ s t : unitInterval, τ s = τ t → F s = F t) :
    IsTreeLikePath F := by
  have hSubTree : IsCompactTree (range τ) := isCompactTree_range hτ
  obtain ⟨ψ₀, hψ₀_cont, hψ₀_eq⟩ :=
    exists_continuousOn_range_factor_of_eq_on_fibers hτ hF hfibers
  exact ⟨range τ, inferInstance, hSubTree, rangeFactorization τ, ψ₀, hτ.rangeFactorization,
    Subtype.ext hloop, hψ₀_cont, funext fun t ↦ (hψ₀_eq t).symm⟩

end LoopFactorization

/-! ### Zero complex-logarithm monodromy in circle-free spaces and compact trees -/

section LogarithmMonodromy

/-- In a circle-free Hausdorff space, the intersection of any path-connected subset `S` with the
trace of any injective path `α` is preconnected. -/
private lemma isPreconnected_inter_range_of_no_isJordanCurve {X : Type*} [TopologicalSpace X]
    [T2Space X] (hno : ∀ C : Set X, ¬ TauCeti.IsJordanCurve C) {S : Set X}
    (hS : IsPathConnected S) {p q : X} {α : Path p q} (hα : Injective α) :
    IsPreconnected (S ∩ range α) := by
  have heq : S ∩ range α = α '' (α ⁻¹' S) := by
    ext x
    simp only [mem_inter_iff, mem_range, mem_image, mem_preimage]
    exact ⟨fun ⟨hxS, t, ht⟩ ↦ ⟨t, ht.symm ▸ hxS, ht⟩, fun ⟨t, htS, ht⟩ ↦ ⟨ht ▸ htS, t, ht⟩⟩
  rw [heq]
  refine IsPreconnected.image (Set.OrdConnected.isPreconnected ⟨fun t₁ ht₁ t₂ ht₂ u hu ↦ ?_⟩)
    α α.continuous.continuousOn
  rcases eq_or_lt_of_le (hu.1.trans hu.2) with rfl | hlt
  · obtain rfl : u = t₁ := le_antisymm hu.2 hu.1
    exact ht₁
  · obtain ⟨β, hβ_inj, hβ_sub⟩ := hS.exists_injective_path ht₁ ht₂ (hα.ne hlt.ne)
    have hsub_inj : Injective (α.subpath t₁ t₂) := (α.injective_subpath_iff hα t₁ t₂).mpr hlt.ne
    have hrng : range (α.subpath t₁ t₂) = range β :=
      Path.range_eq_of_no_isJordanCurve (Y := univ) (fun C _ ↦ hno C) hsub_inj hβ_inj
        (subset_univ _) (subset_univ _)
    rw [α.range_subpath_of_le t₁ t₂ hlt.le] at hrng
    exact hβ_sub (hrng ▸ mem_image_of_mem α hu)

private lemma div_mem_slitPlane_of_norm_sub_lt {w c : ℂ} (hc : c ≠ 0) (hlt : ‖w - c‖ < ‖c‖) :
    w / c ∈ Complex.slitPlane := by
  refine Complex.ball_one_subset_slitPlane ?_
  rw [Metric.mem_ball, dist_eq_norm, div_sub_one hc, norm_div]
  exact (div_lt_one (norm_pos_iff.mpr hc)).mpr hlt

private lemma hasContinuousLogOn_of_norm_sub_lt {Y : Type*} [TopologicalSpace Y] {S : Set Y}
    {g : Y → ℂ} {c : ℂ} (hc : c ≠ 0) (hg : ContinuousOn g S)
    (hlt : ∀ y ∈ S, ‖g y - c‖ < ‖c‖) :
    TauCeti.HasContinuousLogOn g S := by
  have hdiv : TauCeti.HasContinuousLogOn (fun y ↦ g y / c) S :=
    TauCeti.hasContinuousLogOn_of_mapsTo_slitPlane (hg.div_const c) fun y hy ↦
      div_mem_slitPlane_of_norm_sub_lt hc (hlt y hy)
  exact (hdiv.mul (TauCeti.hasContinuousLogOn_const hc)).congr fun y _ ↦ div_mul_cancel₀ (g y) hc

/-- On a preconnected set `S` mapped into `Metric.ball (g y₀) ‖g y₀‖` (`g y₀ ≠ 0`), the increment
`v y₁ - v y₀` of any continuous exponential lift `exp ∘ v = g` equals `Complex.log (g y₁ / g y₀)`.
-/
private lemma exp_lift_sub_eq_clog_div {Y : Type*} [TopologicalSpace Y] {S : Set Y}
    (hS : IsPreconnected S) {y₀ y₁ : Y} (hy₀ : y₀ ∈ S) (hy₁ : y₁ ∈ S) {g : Y → ℂ}
    (hg : ContinuousOn g S) (hc : g y₀ ≠ 0) (hlt : ∀ y ∈ S, ‖g y - g y₀‖ < ‖g y₀‖)
    {v : Y → ℂ} (hv : ContinuousOn v S) (hexp : ∀ y ∈ S, Complex.exp (v y) = g y) :
    v y₁ - v y₀ = Complex.log (g y₁ / g y₀) := by
  have hslit : ∀ y ∈ S, g y / g y₀ ∈ Complex.slitPlane := fun y hy ↦
    div_mem_slitPlane_of_norm_sub_lt hc (hlt y hy)
  let d : Y → ℂ := fun y ↦ (v y - v y₀) - Complex.log (g y / g y₀)
  have hd_cont : ContinuousOn d S :=
    (hv.sub continuousOn_const).sub ((hg.div_const (g y₀)).clog hslit)
  have hd_exp : ∀ w ∈ d '' S, Complex.exp w = 1 := by
    rintro _ ⟨y, hy, rfl⟩
    have hne : g y / g y₀ ≠ 0 := Complex.slitPlane_ne_zero (hslit y hy)
    dsimp only [d]
    rw [Complex.exp_sub, Complex.exp_sub, hexp y hy, hexp y₀ hy₀,
      Complex.exp_log hne, div_self hne]
  have hd_eq : d y₁ = d y₀ :=
    TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one (hS.image d hd_cont) hd_exp
      (mem_image_of_mem d hy₁) (mem_image_of_mem d hy₀)
  have hd0 : d y₀ = 0 := by
    dsimp only [d]
    rw [sub_self, div_self hc, Complex.log_one, sub_zero]
  exact sub_eq_zero.mp (hd_eq.trans hd0)

/-- **Zero logarithm monodromy on circle-free Hausdorff spaces.** Let `X` be a Hausdorff space
containing no Jordan curve (`TauCeti.IsJordanCurve`). For any continuous loop `τ : unitInterval → X`
(`τ 0 = τ 1`), any map `f : X → ℂ` continuous and nonvanishing on `Set.range τ`, and any continuous
exponential lift `u : unitInterval → ℂ` satisfying `Complex.exp (u t) = f (τ t)`, the endpoint
values agree: `u 1 = u 0`. -/
theorem exp_lift_eq_endpoints_of_no_isJordanCurve {X : Type*} [TopologicalSpace X] [T2Space X]
    (hno : ∀ C : Set X, ¬ TauCeti.IsJordanCurve C)
    {τ : unitInterval → X} (hτ : Continuous τ) (hloop : τ 0 = τ 1)
    {f : X → ℂ} (hf_cont : ContinuousOn f (range τ)) (hf_ne : ∀ x ∈ range τ, f x ≠ 0)
    {u : unitInterval → ℂ} (hu_cont : Continuous u)
    (hu_exp : ∀ t : unitInterval, Complex.exp (u t) = f (τ t)) :
    u 1 = u 0 := by
  classical
  let g : unitInterval → ℂ := f ∘ τ
  have hg_cont : Continuous g := hf_cont.comp_continuous hτ mem_range_self
  have hg_ne : ∀ s : unitInterval, g s ≠ 0 := fun s ↦ hf_ne (τ s) (mem_range_self s)
  obtain ⟨ρ, ⟨s_min, rfl⟩, hs_min⟩ :=
    (isCompact_range (continuous_norm.comp hg_cont)).exists_isLeast (range_nonempty _)
  have hρ_pos : 0 < ‖g s_min‖ := norm_pos_iff.mpr (hg_ne s_min)
  have hρ_le : ∀ s : unitInterval, ‖g s_min‖ ≤ ‖g s‖ := fun s ↦ hs_min ⟨s, rfl⟩
  obtain ⟨δ, hδ_pos, hδ_unif⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hg_cont)
      ‖g s_min‖ hρ_pos
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    have h0 : (0 : ℝ) < N := (div_pos zero_lt_one hδ_pos).trans hN_gt
    exact_mod_cast h0
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hmesh : (1 : ℝ) / N < δ := (div_lt_comm₀ hδ_pos (by positivity)).mp hN_gt
  let node : ℕ → unitInterval := fun k ↦
    ⟨min ((k : ℝ) / N) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hnode_zero : node 0 = 0 := by ext; simp [node]
  have hnode_N : node N = 1 := by ext; simp [node, div_self hN_ne]
  have hnode_mono : Monotone node := fun i j hij ↦ by
    change min ((i : ℝ) / N) 1 ≤ min ((j : ℝ) / N) 1
    gcongr
  have hseg_ball : ∀ k < N, ∀ s ∈ Icc (node k) (node (k + 1)),
      ‖f (τ s) - f (τ (node k))‖ < ‖f (τ (node k))‖ := by
    intro k hk s hs
    have hk_le : (k : ℝ) / N ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk.le)
    have hk1_le : ((k + 1 : ℕ) : ℝ) / N ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
    have hnk : (node k : ℝ) = (k : ℝ) / N := min_eq_left hk_le
    have hnk1 : (node (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) / N := min_eq_left hk1_le
    have hdist : dist s (node k) < δ := by
      rw [Subtype.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hs.1))]
      have hhi : (s : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N := hnk1 ▸ Subtype.coe_le_coe.mpr hs.2
      calc (s : ℝ) - (node k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N := by linarith
        _ = 1 / N := by push_cast; ring
        _ < δ := hmesh
    have hlt_ρ : ‖g s - g (node k)‖ < ‖g s_min‖ := by simpa [dist_eq_norm] using hδ_unif hdist
    exact hlt_ρ.trans_le (hρ_le (node k))
  let τPath : Path (τ 0) (τ 1) := ⟨⟨τ, hτ⟩, rfl, rfl⟩
  let segArc : ∀ k : ℕ,
      {A : Set X // IsClosed A ∧ IsPathConnected A ∧ τ (node k) ∈ A ∧ τ (node (k + 1)) ∈ A ∧
        A ⊆ τ '' Icc (node k) (node (k + 1)) ∧
        ∀ S : Set X, IsPathConnected S → IsPreconnected (S ∩ A)} := fun k ↦
    if h : τ (node k) = τ (node (k + 1)) then
      ⟨{τ (node k)}, isClosed_singleton, isPathConnected_singleton _, mem_singleton _,
        h ▸ mem_singleton _,
        singleton_subset_iff.mpr (mem_image_of_mem τ ⟨le_rfl, hnode_mono k.le_succ⟩),
        fun S _ ↦
          (show (S ∩ {τ (node k)}).Subsingleton from
            fun _ h₁ _ h₂ ↦ h₁.2.trans h₂.2.symm).isPreconnected⟩
    else
      let γk := τPath.subpath (node k) (node (k + 1))
      let hex := γk.exists_injective_of_ne h
      let σk := hex.choose
      have hσk_inj : Injective σk := hex.choose_spec.1
      have hσk_sub : range σk ⊆ τ '' Icc (node k) (node (k + 1)) :=
        hex.choose_spec.2.trans
          (τPath.range_subpath_of_le (node k) (node (k + 1)) (hnode_mono k.le_succ)).subset
      ⟨range σk, (σk.isClosedEmbedding_of_injective hσk_inj).isClosed_range,
        isPathConnected_range σk.continuous, σk.source_mem_range, σk.target_mem_range, hσk_sub,
        fun S hS ↦ isPreconnected_inter_range_of_no_isJordanCurve hno hS hσk_inj⟩
  let A : ℕ → Set X := fun k ↦ (segArc k).1
  have hA_closed : ∀ k, IsClosed (A k) := fun k ↦ (segArc k).2.1
  have hA_path : ∀ k, IsPathConnected (A k) := fun k ↦ (segArc k).2.2.1
  have hA_left : ∀ k, τ (node k) ∈ A k := fun k ↦ (segArc k).2.2.2.1
  have hA_right : ∀ k, τ (node (k + 1)) ∈ A k := fun k ↦ (segArc k).2.2.2.2.1
  have hA_sub : ∀ k, A k ⊆ τ '' Icc (node k) (node (k + 1)) := fun k ↦ (segArc k).2.2.2.2.2.1
  have hA_inter : ∀ k (S : Set X), IsPathConnected S → IsPreconnected (S ∩ A k) :=
    fun k ↦ (segArc k).2.2.2.2.2.2
  have hA_log : ∀ k < N, TauCeti.HasContinuousLogOn f (A k) := fun k hk ↦ by
    refine hasContinuousLogOn_of_norm_sub_lt (hg_ne (node k))
      (hf_cont.mono ((hA_sub k).trans (image_subset_range τ _))) fun x hx ↦ ?_
    obtain ⟨s, hs, rfl⟩ := hA_sub k hx
    exact hseg_ball k hk s hs
  let B : ℕ → Set X := Nat.rec (A 0) fun m Bm ↦ Bm ∪ A (m + 1)
  have hA_sub_B : ∀ m j, j ≤ m → A j ⊆ B m := by
    intro m
    induction m with
    | zero =>
      intro j hj
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      exact Subset.rfl
    | succ m ih =>
      intro j hj
      rcases Nat.of_le_succ hj with hjm | rfl
      · exact (ih j hjm).trans subset_union_left
      · exact subset_union_right
  have hB_props : ∀ m < N, IsClosed (B m) ∧ IsPathConnected (B m) ∧
      TauCeti.HasContinuousLogOn f (B m) := by
    intro m
    induction m with
    | zero =>
      intro hm
      exact ⟨hA_closed 0, hA_path 0, hA_log 0 hm⟩
    | succ m ih =>
      intro hm
      obtain ⟨hBc, hBp, hBlog⟩ := ih (Nat.lt_of_succ_lt hm)
      have hmeet : (B m ∩ A (m + 1)).Nonempty :=
        ⟨τ (node (m + 1)), hA_sub_B m m le_rfl (hA_right m), hA_left (m + 1)⟩
      exact ⟨hBc.union (hA_closed (m + 1)), hBp.union (hA_path (m + 1)) hmeet,
        hBlog.union hBc (hA_closed (m + 1)) (hA_inter (m + 1) (B m) hBp) (hA_log (m + 1) hm)⟩
  obtain ⟨L, hL_cont, hL_exp⟩ :=
    TauCeti.hasContinuousLogOn_iff.mp (hB_props (N - 1) (Nat.sub_lt hN_pos zero_lt_one)).2.2
  have hinc_eq : ∀ k ∈ Finset.range N,
      u (node (k + 1)) - u (node k) = L (τ (node (k + 1))) - L (τ (node k)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hAB : A k ⊆ B (N - 1) := hA_sub_B (N - 1) k (Nat.le_sub_one_of_lt hk)
    have hu_seg : u (node (k + 1)) - u (node k) =
        Complex.log (f (τ (node (k + 1))) / f (τ (node k))) :=
      exp_lift_sub_eq_clog_div isPreconnected_Icc ⟨le_rfl, hnode_mono k.le_succ⟩
        ⟨hnode_mono k.le_succ, le_rfl⟩ hg_cont.continuousOn (hg_ne (node k)) (hseg_ball k hk)
        hu_cont.continuousOn fun s _ ↦ hu_exp s
    have hL_seg : L (τ (node (k + 1))) - L (τ (node k)) =
        Complex.log (f (τ (node (k + 1))) / f (τ (node k))) :=
      exp_lift_sub_eq_clog_div (hA_path k).isConnected.isPreconnected (hA_left k) (hA_right k)
        (hf_cont.mono ((hA_sub k).trans (image_subset_range τ _))) (hg_ne (node k))
        (fun x hx ↦ by obtain ⟨s, hs, rfl⟩ := hA_sub k hx; exact hseg_ball k hk s hs)
        (hL_cont.mono hAB) fun x hx ↦ hL_exp x (hAB hx)
    exact hu_seg.trans hL_seg.symm
  have hsum : u (node N) - u (node 0) = L (τ (node N)) - L (τ (node 0)) := by
    rw [← Finset.sum_range_sub (fun k ↦ u (node k)) N,
      Finset.sum_congr rfl hinc_eq,
      Finset.sum_range_sub (fun k ↦ L (τ (node k))) N]
  rw [hnode_zero, hnode_N, hloop, sub_self] at hsum
  exact sub_eq_zero.mp hsum

/-- **Zero logarithm monodromy along tree-like paths (`ContinuousOn` form).** If `β` is a tree-like
path in a topological space `E`, `g : E → ℂ` is continuous and nonvanishing on `Set.range β`, and
`u : unitInterval → ℂ` is continuous with `Complex.exp (u t) = g (β t)`, then `u 1 = u 0`. -/
theorem exp_lift_eq_endpoints_of_isTreeLikePath_continuousOn {E : Type*} [TopologicalSpace E]
    {β : unitInterval → E} (hβ : IsTreeLikePath β) {g : E → ℂ}
    (hg_cont : ContinuousOn g (range β)) (hg_ne : ∀ t : unitInterval, g (β t) ≠ 0)
    {u : unitInterval → ℂ} (hu_cont : Continuous u)
    (hu_exp : ∀ t : unitInterval, Complex.exp (u t) = g (β t)) :
    u 1 = u 0 := by
  obtain ⟨T, hM, hTree, τ, ψ, hτ, hloop, hψ, rfl⟩ := hβ
  let _ : MetricSpace T := hM
  let _ : IsCompactTree T := hTree
  have hf_cont : ContinuousOn (g ∘ ψ) (range τ) := by
    refine hg_cont.comp hψ.continuousOn ?_
    rintro _ ⟨t, rfl⟩
    exact mem_range_self t
  have hf_ne : ∀ x ∈ range τ, (g ∘ ψ) x ≠ 0 := by
    rintro _ ⟨t, rfl⟩
    exact hg_ne t
  exact exp_lift_eq_endpoints_of_no_isJordanCurve IsCompactTree.not_isJordanCurve
    hτ hloop hf_cont hf_ne hu_cont hu_exp

/-- **Zero logarithm monodromy along tree-like paths.** If `β : unitInterval → E` satisfies
`IsTreeLikePath β`, `g : E → ℂ` is continuous with `∀ t, g (β t) ≠ 0`, and `u : unitInterval → ℂ`
is continuous with `∀ t, Complex.exp (u t) = g (β t)`, then `u 1 = u 0`. -/
theorem exp_lift_eq_endpoints_of_isTreeLikePath {E : Type*} [TopologicalSpace E]
    {β : unitInterval → E} (hβ : IsTreeLikePath β) {g : E → ℂ} (hg_cont : Continuous g)
    (hg_ne : ∀ t : unitInterval, g (β t) ≠ 0) {u : unitInterval → ℂ} (hu_cont : Continuous u)
    (hu_exp : ∀ t : unitInterval, Complex.exp (u t) = g (β t)) :
    u 1 = u 0 :=
  exp_lift_eq_endpoints_of_isTreeLikePath_continuousOn hβ hg_cont.continuousOn hg_ne hu_cont hu_exp

end LogarithmMonodromy

end Papers.arxiv_2609_12283

end
