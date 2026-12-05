module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Dementiev, Fedor Pribytkov, Danil
   Sagunov, "Subexponential Algorithm for High Multiplicity Fair Division of Mixed Instances via
   Stereometry", arXiv:2607.09327, https://arxiv.org/abs/2607.09327. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Geometry.Polyhedra.Polytope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fair Division of Three Item Types: Core Definitions and Envy-Free Polyhedron

This module formalizes the mathematical model of Section 2 (Preliminaries and Notation) of
Dementiev, Pribytkov, and Sagunov, *Subexponential Algorithm for High Multiplicity Fair Division
of Mixed Instances via Stereometry* (`arXiv:2607.09327`).

## Main definitions

- `Papers.arxiv_2607_09327.Bundle`: a multiplicity vector `Fin 3 → ℕ` over three item types.
- `Papers.arxiv_2607_09327.bundleToVec`: embeds a bundle into `EuclideanSpace ℝ (Fin 3)`.
- `Papers.arxiv_2607_09327.utility`: additive linear utility `⟪v i, bundleToVec x⟫_ℝ`.
- `Papers.arxiv_2607_09327.IsNonDegenerate`, `IsNonNegValuation`, `IsPosValuation`:
  valuation non-degeneracy (`v i ≠ 0`), non-negativity, and strict positivity on an agent set.
- `Papers.arxiv_2607_09327.IsFeasible`, `IsFeasibleLe`, `IsEnvyFree`, `IsStrictlyEnvyFree`,
  `AgreesOn`, `mergeAlloc`: feasibility, envy-freeness, partial-allocation agreement, and merging.
- `Papers.arxiv_2607_09327.boundingBox`, `efPolyhedron`: the bounding box
  `[0, k 0] × [0, k 1] × [0, k 2]` and bounded envy-free convex polyhedron in `ℝ³`.

## Main results

- `Papers.arxiv_2607_09327.efPolyhedron_isConvexPolyhedron`: `efPolyhedron` is a convex
  polyhedron (`TauCeti.IsConvexPolyhedron`).
- `Papers.arxiv_2607_09327.efPolyhedron_isPolytope`: `efPolyhedron` is a compact convex
  polytope (`Cslib.Polyhedra.IsPolytope`).
- `Papers.arxiv_2607_09327.bundleToVec_mem_efPolyhedron`: every allocated bundle in a feasible
  envy-free allocation lies in `efPolyhedron`.
- `Papers.arxiv_2607_09327.efPolyhedron_interior_nonempty`: for strictly positive valuations
  and positive item counts, `efPolyhedron` has nonempty interior in `ℝ³`.
- `Papers.arxiv_2607_09327.exists_nondegenerate_ef_instance`: non-vacuity witness for the
  Section 2 model.
-/

public section

namespace Papers.arxiv_2607_09327

open scoped RealInnerProductSpace

/-- Ambient three-dimensional Euclidean space `ℝ³` with standard inner product. -/
public abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A bundle (or item-count vector) specifying non-negative integer counts for three item types. -/
public abbrev Bundle : Type := Fin 3 → ℕ

/-- Embed a discrete bundle `x : Fin 3 → ℕ` into `ℝ³`. -/
@[expose] public def bundleToVec (x : Bundle) : Vec3 :=
  WithLp.toLp 2 (fun t : Fin 3 ↦ (x t : ℝ))

@[simp]
public theorem bundleToVec_ofLp (x : Bundle) (t : Fin 3) :
    (bundleToVec x).ofLp t = (x t : ℝ) := rfl

/-- Additive linear utility `u_i(x) = ∑ t, v_i(t) * x_t = ⟪v_i, x⟫` of agent `i` for bundle `x`. -/
@[expose] public noncomputable def utility {α : Type*} (v : α → Vec3) (i : α) (x : Bundle) : ℝ :=
  ⟪v i, bundleToVec x⟫

public theorem utility_eq_inner {α : Type*} (v : α → Vec3) (i : α) (x : Bundle) :
    utility v i x = ⟪v i, bundleToVec x⟫ := rfl

public theorem utility_eq_sum {α : Type*} (v : α → Vec3) (i : α) (x : Bundle) :
    utility v i x = ∑ t : Fin 3, (v i).ofLp t * (x t : ℝ) := by
  simp [utility, PiLp.inner_apply, mul_comm]

/-- Non-degenerate valuation profile on agent set `A`: every `i ∈ A` has `v i ≠ 0`. -/
public def IsNonDegenerate {α : Type*} (v : α → Vec3) (A : Finset α) : Prop :=
  ∀ i ∈ A, v i ≠ 0

public theorem isNonDegenerate_iff {α : Type*} {v : α → Vec3} {A : Finset α} :
    IsNonDegenerate v A ↔ ∀ i ∈ A, v i ≠ 0 := Iff.rfl

/-- Non-negative (goods) non-degenerate valuation profile on `A`: `v i ∈ ℝ_{≥ 0}³ \ {0}`. -/
public def IsNonNegValuation {α : Type*} (v : α → Vec3) (A : Finset α) : Prop :=
  IsNonDegenerate v A ∧ ∀ i ∈ A, ∀ t : Fin 3, 0 ≤ (v i).ofLp t

public theorem isNonNegValuation_iff {α : Type*} {v : α → Vec3} {A : Finset α} :
    IsNonNegValuation v A ↔ IsNonDegenerate v A ∧ ∀ i ∈ A, ∀ t : Fin 3, 0 ≤ (v i).ofLp t := Iff.rfl

/-- Strictly positive valuation profile on `A`: `v i ∈ ℝ_{> 0}³`. -/
public def IsPosValuation {α : Type*} (v : α → Vec3) (A : Finset α) : Prop :=
  ∀ i ∈ A, ∀ t : Fin 3, 0 < (v i).ofLp t

public theorem isPosValuation_iff {α : Type*} {v : α → Vec3} {A : Finset α} :
    IsPosValuation v A ↔ ∀ i ∈ A, ∀ t : Fin 3, 0 < (v i).ofLp t := Iff.rfl

public theorem IsPosValuation.isNonNegValuation {α : Type*} {v : α → Vec3} {A : Finset α}
    (hv : IsPosValuation v A) : IsNonNegValuation v A := by
  refine ⟨fun i hi h0 ↦ ?_, fun i hi t ↦ (hv i hi t).le⟩
  have hpos := hv i hi 0
  rw [h0] at hpos
  exact lt_irrefl 0 hpos

public theorem IsPosValuation.isNonDegenerate {α : Type*} {v : α → Vec3} {A : Finset α}
    (hv : IsPosValuation v A) : IsNonDegenerate v A :=
  hv.isNonNegValuation.1

/-- An allocation `X` for agent set `A` is feasible for item counts `k` if the allocated bundles
sum to `k` in each item type. -/
public def IsFeasible {α : Type*} (A : Finset α) (k : Bundle) (X : α → Bundle) : Prop :=
  ∀ t : Fin 3, ∑ i ∈ A, X i t = k t

public theorem isFeasible_iff {α : Type*} {A : Finset α} {k : Bundle} {X : α → Bundle} :
    IsFeasible A k X ↔ ∀ t : Fin 3, ∑ i ∈ A, X i t = k t := Iff.rfl

/-- Partial resource feasibility: the allocated bundles on `A` use at most `k` items of each
type. -/
public def IsFeasibleLe {α : Type*} (A : Finset α) (k : Bundle) (X : α → Bundle) : Prop :=
  ∀ t : Fin 3, ∑ i ∈ A, X i t ≤ k t

public theorem isFeasibleLe_iff {α : Type*} {A : Finset α} {k : Bundle} {X : α → Bundle} :
    IsFeasibleLe A k X ↔ ∀ t : Fin 3, ∑ i ∈ A, X i t ≤ k t := Iff.rfl

public theorem IsFeasible.isFeasibleLe {α : Type*} {A : Finset α} {k : Bundle} {X : α → Bundle}
    (h : IsFeasible A k X) : IsFeasibleLe A k X :=
  fun t ↦ (h t).le

public theorem IsFeasibleLe.coord_le {α : Type*} {A : Finset α} {k : Bundle} {X : α → Bundle}
    (h : IsFeasibleLe A k X) {i : α} (hi : i ∈ A) (t : Fin 3) : X i t ≤ k t :=
  le_trans (Finset.single_le_sum (f := fun j ↦ X j t) (fun _ _ ↦ Nat.zero_le _) hi) (h t)

/-- Envy-freeness (`EF`) of an allocation `X` on agent set `A`. -/
public def IsEnvyFree {α : Type*} (v : α → Vec3) (A : Finset α) (X : α → Bundle) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, utility v i (X j) ≤ utility v i (X i)

public theorem isEnvyFree_iff {α : Type*} {v : α → Vec3} {A : Finset α} {X : α → Bundle} :
    IsEnvyFree v A X ↔ ∀ i ∈ A, ∀ j ∈ A, utility v i (X j) ≤ utility v i (X i) := Iff.rfl

/-- Strict envy-freeness of `X` on `A`: every agent strictly prefers its own bundle to any other
agent's bundle. -/
public def IsStrictlyEnvyFree {α : Type*} (v : α → Vec3) (A : Finset α) (X : α → Bundle) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → utility v i (X j) < utility v i (X i)

public theorem isStrictlyEnvyFree_iff {α : Type*} {v : α → Vec3} {A : Finset α}
    {X : α → Bundle} :
    IsStrictlyEnvyFree v A X ↔ ∀ i ∈ A, ∀ j ∈ A, i ≠ j → utility v i (X j) < utility v i (X i) :=
  Iff.rfl

public theorem IsStrictlyEnvyFree.isEnvyFree {α : Type*} {v : α → Vec3} {A : Finset α}
    {X : α → Bundle} (h : IsStrictlyEnvyFree v A X) : IsEnvyFree v A X := by
  intro i hi j hj
  by_cases hij : i = j
  · subst hij; exact le_rfl
  · exact (h i hi j hj hij).le

public theorem IsEnvyFree.mono {α : Type*} {v : α → Vec3} {A B : Finset α} {X : α → Bundle}
    (h : IsEnvyFree v B X) (hAB : A ⊆ B) : IsEnvyFree v A X :=
  fun i hi j hj ↦ h i (hAB hi) j (hAB hj)

/-- Two (partial) allocations agree on a subset `S` of agents if they assign the exact same bundle
to every `i ∈ S`. -/
public def AgreesOn {α : Type*} (S : Finset α) (X Y : α → Bundle) : Prop :=
  ∀ i ∈ S, X i = Y i

public theorem agreesOn_iff {α : Type*} {S : Finset α} {X Y : α → Bundle} :
    AgreesOn S X Y ↔ ∀ i ∈ S, X i = Y i := Iff.rfl

public theorem AgreesOn.refl {α : Type*} (S : Finset α) (X : α → Bundle) : AgreesOn S X X :=
  fun _ _ ↦ rfl

public theorem AgreesOn.symm {α : Type*} {S : Finset α} {X Y : α → Bundle}
    (h : AgreesOn S X Y) : AgreesOn S Y X :=
  fun i hi ↦ (h i hi).symm

public theorem AgreesOn.trans {α : Type*} {S : Finset α} {X Y Z : α → Bundle}
    (h1 : AgreesOn S X Y) (h2 : AgreesOn S Y Z) : AgreesOn S X Z :=
  fun i hi ↦ (h1 i hi).trans (h2 i hi)

/-- Combine allocations `X_L` (used on `L`) and `X_R` (used outside `L`). When `X_L` and `X_R`
agree on `L ∩ R`, this equals `X_L ∪ X_R` on `L ∪ R`. -/
@[expose] public def mergeAlloc {α : Type*} [DecidableEq α]
    (L : Finset α) (X_L X_R : α → Bundle) (i : α) : Bundle :=
  if i ∈ L then X_L i else X_R i

public theorem mergeAlloc_of_mem_left {α : Type*} [DecidableEq α]
    {L : Finset α} {X_L X_R : α → Bundle} {i : α} (hi : i ∈ L) :
    mergeAlloc L X_L X_R i = X_L i := by
  simp [mergeAlloc, hi]

public theorem mergeAlloc_of_notMem_left {α : Type*} [DecidableEq α]
    {L : Finset α} {X_L X_R : α → Bundle} {i : α} (hi : i ∉ L) :
    mergeAlloc L X_L X_R i = X_R i := by
  simp [mergeAlloc, hi]

public theorem mergeAlloc_of_mem_right {α : Type*} [DecidableEq α]
    {L R : Finset α} {X_L X_R : α → Bundle}
    (hagree : AgreesOn (L ∩ R) X_L X_R) {i : α} (hi : i ∈ R) :
    mergeAlloc L X_L X_R i = X_R i := by
  by_cases hL : i ∈ L
  · rw [mergeAlloc_of_mem_left hL]
    exact hagree i (Finset.mem_inter.mpr ⟨hL, hi⟩)
  · exact mergeAlloc_of_notMem_left hL

/-- The bounding box `[0, k 0] × [0, k 1] × [0, k 2]` in `ℝ³`. -/
public def boundingBox (k : Bundle) : Set Vec3 :=
  {x : Vec3 | ∀ t : Fin 3, 0 ≤ x.ofLp t ∧ x.ofLp t ≤ (k t : ℝ)}

public theorem mem_boundingBox_iff {k : Bundle} {x : Vec3} :
    x ∈ boundingBox k ↔ ∀ t : Fin 3, 0 ≤ x.ofLp t ∧ x.ofLp t ≤ (k t : ℝ) := Iff.rfl

/-- The bounded convex polyhedron representing an allocation `X` for agent set `A` with item
counts `k`: the intersection of `[0, k 0] × [0, k 1] × [0, k 2]` with the agent half-spaces
`⟪v i, x⟫ ≤ ⟪v i, X i⟫` for all `i ∈ A`. -/
public def efPolyhedron {α : Type*} (v : α → Vec3) (A : Finset α) (k : Bundle)
    (X : α → Bundle) : Set Vec3 :=
  boundingBox k ∩ {x : Vec3 | ∀ i ∈ A, ⟪v i, x⟫ ≤ utility v i (X i)}

public theorem mem_efPolyhedron_iff {α : Type*} {v : α → Vec3} {A : Finset α} {k : Bundle}
    {X : α → Bundle} {x : Vec3} :
    x ∈ efPolyhedron v A k X ↔
      (∀ t : Fin 3, 0 ≤ x.ofLp t ∧ x.ofLp t ≤ (k t : ℝ)) ∧
        ∀ i ∈ A, ⟪v i, x⟫ ≤ utility v i (X i) := Iff.rfl

public theorem efPolyhedron_subset_boundingBox {α : Type*} (v : α → Vec3) (A : Finset α)
    (k : Bundle) (X : α → Bundle) : efPolyhedron v A k X ⊆ boundingBox k :=
  Set.inter_subset_left

private noncomputable def coordLowerAffine (t : Fin 3) : Vec3 →ᴬ[ℝ] ℝ where
  toFun x := -x.ofLp t
  linear := -(EuclideanSpace.proj t : Vec3 →L[ℝ] ℝ)
  map_vadd' p v := by simp [add_comm]
  cont := (EuclideanSpace.proj t).continuous.neg

private noncomputable def coordUpperAffine (k : Bundle) (t : Fin 3) : Vec3 →ᴬ[ℝ] ℝ where
  toFun x := x.ofLp t - (k t : ℝ)
  linear := (EuclideanSpace.proj t : Vec3 →L[ℝ] ℝ)
  map_vadd' p v := by simp; ring
  cont := (EuclideanSpace.proj t).continuous.sub continuous_const

private noncomputable def agentAffine {α : Type*} (v : α → Vec3) (X : α → Bundle) (i : α) :
    Vec3 →ᴬ[ℝ] ℝ where
  toFun x := ⟪v i, x⟫ - utility v i (X i)
  linear := innerSL ℝ (v i)
  map_vadd' p w := by
    simp only [vadd_eq_add, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_add_right]
    ring
  cont := (innerSL ℝ (v i)).continuous.sub continuous_const

public theorem boundingBox_isConvexPolyhedron (k : Bundle) :
    TauCeti.IsConvexPolyhedron (boundingBox k) := by
  let g : Fin 3 ⊕ Fin 3 → (Vec3 →ᴬ[ℝ] ℝ) :=
    Sum.elim coordLowerAffine (coordUpperAffine k)
  have hEq : boundingBox k = {x : Vec3 | ∀ s, g s x ≤ 0} := by
    ext x
    simp only [mem_boundingBox_iff, Set.mem_ofPred_eq, Sum.forall, g, Sum.elim_inl, Sum.elim_inr]
    constructor
    · intro h
      refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
      · change -x.ofLp t ≤ 0; linarith [(h t).1]
      · change x.ofLp t - (k t : ℝ) ≤ 0; linarith [(h t).2]
    · rintro ⟨h1, h2⟩ t
      have h1' : -x.ofLp t ≤ 0 := h1 t
      have h2' : x.ofLp t - (k t : ℝ) ≤ 0 := h2 t
      constructor <;> linarith
  rw [hEq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

public theorem efPolyhedron_isConvexPolyhedron {α : Type*} (v : α → Vec3) (A : Finset α)
    (k : Bundle) (X : α → Bundle) :
    TauCeti.IsConvexPolyhedron (efPolyhedron v A k X) := by
  refine (boundingBox_isConvexPolyhedron k).inter ?_
  let g : A → (Vec3 →ᴬ[ℝ] ℝ) := fun i ↦ agentAffine v X i.1
  have hEq : {x : Vec3 | ∀ i ∈ A, ⟪v i, x⟫ ≤ utility v i (X i)} =
      {x : Vec3 | ∀ i : A, g i x ≤ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Subtype.forall, g]
    refine forall₂_congr fun i _ ↦ ?_
    change ⟪v i, x⟫ ≤ utility v i (X i) ↔ ⟪v i, x⟫ - utility v i (X i) ≤ 0
    exact sub_nonpos.symm
  rw [hEq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

private lemma vec3_norm_le_sum (x : Vec3) : ‖x‖ ≤ ∑ t : Fin 3, |x.ofLp t| := by
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ t : Fin 3, ‖x.ofLp t‖ ^ 2 ≤ (∑ t : Fin 3, |x.ofLp t|) ^ 2 := by
    simp only [Real.norm_eq_abs, Fin.sum_univ_three]
    nlinarith [abs_nonneg (x.ofLp 0), abs_nonneg (x.ofLp 1), abs_nonneg (x.ofLp 2)]
  calc √(∑ t : Fin 3, ‖x.ofLp t‖ ^ 2)
      ≤ √((∑ t : Fin 3, |x.ofLp t|) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ∑ t : Fin 3, |x.ofLp t| :=
        Real.sqrt_sq (Finset.sum_nonneg fun t _ ↦ abs_nonneg _)

public theorem boundingBox_isBounded (k : Bundle) : Bornology.IsBounded (boundingBox k) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Vec3)]
  refine ⟨∑ t : Fin 3, (k t : ℝ), fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (vec3_norm_le_sum x).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  rw [abs_of_nonneg (hx t).1]
  exact (hx t).2

public theorem boundingBox_isPolytope (k : Bundle) :
    Cslib.Polyhedra.IsPolytope (boundingBox k) := by
  rw [Cslib.Polyhedra.isPolytope_iff_isHPolytope]
  let L : Set (Vec3 →ᵃ[ℝ] ℝ) :=
    Set.range (fun t : Fin 3 ↦ (coordLowerAffine t).toAffineMap) ∪
    Set.range (fun t : Fin 3 ↦ (coordUpperAffine k t).toAffineMap)
  refine ⟨boundingBox_isBounded k, L, (Set.finite_range _).union (Set.finite_range _), ?_⟩
  ext x
  simp only [mem_boundingBox_iff, Set.mem_ofPred_eq, L, Set.mem_union, Set.mem_range]
  constructor
  · rintro hx ℓ (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · change -x.ofLp t ≤ 0; linarith [(hx t).1]
    · change x.ofLp t - (k t : ℝ) ≤ 0; linarith [(hx t).2]
  · intro h t
    have h1 : -x.ofLp t ≤ 0 := h _ (Or.inl ⟨t, rfl⟩)
    have h2 : x.ofLp t - (k t : ℝ) ≤ 0 := h _ (Or.inr ⟨t, rfl⟩)
    constructor <;> linarith

public theorem efPolyhedron_isPolytope {α : Type*} (v : α → Vec3) (A : Finset α)
    (k : Bundle) (X : α → Bundle) :
    Cslib.Polyhedra.IsPolytope (efPolyhedron v A k X) := by
  let L : Set (Vec3 →ᵃ[ℝ] ℝ) :=
    (fun i : α ↦ (agentAffine v X i).toAffineMap) '' (A : Set α)
  have hEq : efPolyhedron v A k X = boundingBox k ∩ {x : Vec3 | ∀ ℓ ∈ L, ℓ x ≤ 0} := by
    ext x
    simp only [efPolyhedron, Set.mem_inter_iff, Set.mem_ofPred_eq, L, Set.mem_image,
      Finset.mem_coe, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine and_congr_right fun _ ↦ forall₂_congr fun i _ ↦ ?_
    change ⟪v i, x⟫ ≤ utility v i (X i) ↔ ⟪v i, x⟫ - utility v i (X i) ≤ 0
    exact sub_nonpos.symm
  rw [hEq]
  exact (boundingBox_isPolytope k).inter_setOf_le (A.finite_toSet.image _)

public theorem efPolyhedron_convex {α : Type*} (v : α → Vec3) (A : Finset α)
    (k : Bundle) (X : α → Bundle) : Convex ℝ (efPolyhedron v A k X) :=
  (efPolyhedron_isPolytope v A k X).convex

public theorem efPolyhedron_isCompact {α : Type*} (v : α → Vec3) (A : Finset α)
    (k : Bundle) (X : α → Bundle) : IsCompact (efPolyhedron v A k X) :=
  (efPolyhedron_isPolytope v A k X).isCompact

/-- Every agent's bundle in a feasible envy-free allocation lies in the EF polyhedron. -/
public theorem bundleToVec_mem_efPolyhedron {α : Type*} {v : α → Vec3} {A : Finset α}
    {k : Bundle} {X : α → Bundle} (hfeas : IsFeasibleLe A k X) (hef : IsEnvyFree v A X)
    {j : α} (hj : j ∈ A) :
    bundleToVec (X j) ∈ efPolyhedron v A k X := by
  rw [mem_efPolyhedron_iff]
  refine ⟨fun t ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (hfeas.coord_le hj t)⟩, ?_⟩
  intro i hi
  exact hef i hi j hj

/-- Every point of `efPolyhedron` satisfies `⟪v i, x⟫ ≤ ⟪v i, X i⟫` for all `i ∈ A`. -/
public theorem efPolyhedron_inner_le {α : Type*} {v : α → Vec3} {A : Finset α}
    {k : Bundle} {X : α → Bundle} {x : Vec3} (hx : x ∈ efPolyhedron v A k X)
    {i : α} (hi : i ∈ A) : ⟪v i, x⟫ ≤ utility v i (X i) :=
  hx.2 i hi

/-- When valuations are strictly positive, item counts are positive, and `X` is a feasible
envy-free allocation on a nonempty agent set, `efPolyhedron v A k X` has nonempty interior in
`ℝ³` (hence is a full-dimensional 3D convex polytope). -/
public theorem efPolyhedron_interior_nonempty {α : Type*} {v : α → Vec3} {A : Finset α}
    {k : Bundle} {X : α → Bundle} (hA : A.Nonempty) (hv : IsPosValuation v A)
    (hk : ∀ t : Fin 3, 0 < k t) (hfeas : IsFeasible A k X) (hef : IsEnvyFree v A X) :
    (interior (efPolyhedron v A k X)).Nonempty := by
  have hutil_pos : ∀ i ∈ A, 0 < utility v i (X i) := by
    intro i hi
    have hsum_pos : 0 < ∑ j ∈ A, X j 0 := by
      rw [hfeas 0]
      exact hk 0
    obtain ⟨j, hj, hjpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
    have hlt : 0 < utility v i (X j) := by
      rw [utility_eq_sum]
      refine Finset.sum_pos' (fun t _ ↦ mul_nonneg (hv i hi t).le (Nat.cast_nonneg _)) ?_
      exact ⟨0, Finset.mem_univ _,
        mul_pos (hv i hi 0) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hjpos))⟩
    exact hlt.trans_le (hef i hi j hj)
  have hnorm_pos : ∀ i ∈ A, 0 < ‖v i‖ := fun i hi ↦ norm_pos_iff.mpr (hv.isNonDegenerate i hi)
  let r₀ : ℝ := A.inf' hA (fun i ↦ utility v i (X i) / (2 * ‖v i‖))
  have hr₀ : 0 < r₀ := by
    rw [Finset.lt_inf'_iff]
    intro i hi
    exact div_pos (hutil_pos i hi) (by linarith [hnorm_pos i hi])
  let δ : ℝ := min (1 / 4) (r₀ / 4)
  have hδ : 0 < δ := by positivity
  let c : Vec3 := WithLp.toLp 2 (fun _ : Fin 3 ↦ δ)
  refine ⟨c, mem_interior.mpr ⟨Metric.ball c (δ / 2), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by linarith)⟩⟩
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hcoord : ∀ t : Fin 3, |x.ofLp t - δ| < δ / 2 := by
    intro t
    have hle : ‖x.ofLp t - c.ofLp t‖ ≤ ‖x - c‖ := PiLp.norm_apply_le (x - c) t
    exact hle.trans_lt hx
  rw [mem_efPolyhedron_iff]
  refine ⟨fun t ↦ ?_, fun i hi ↦ ?_⟩
  · have h1 := abs_lt.mp (hcoord t)
    have hkt : (1 : ℝ) ≤ (k t : ℝ) := Nat.one_le_cast.mpr (hk t)
    have hδle : δ ≤ 1 / 4 := min_le_left _ _
    constructor <;> linarith
  · have hnorm_c : ‖c‖ ≤ 3 * δ := by
      have h := vec3_norm_le_sum c
      have hsum : (∑ t : Fin 3, |c.ofLp t|) = 3 * δ := by
        simp [c, abs_of_nonneg hδ.le]
      linarith
    have hnorm_x : ‖x‖ ≤ 4 * δ := by
      calc ‖x‖ = ‖(x - c) + c‖ := by abel_nf
        _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ δ / 2 + 3 * δ := by linarith
        _ ≤ 4 * δ := by linarith
    have hδr : δ ≤ r₀ / 4 := min_le_right _ _
    have hrle : r₀ ≤ utility v i (X i) / (2 * ‖v i‖) := Finset.inf'_le _ hi
    have h4δ : 4 * δ ≤ utility v i (X i) / (2 * ‖v i‖) := by linarith
    calc ⟪v i, x⟫ ≤ ‖v i‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ ‖v i‖ * (4 * δ) := mul_le_mul_of_nonneg_left hnorm_x (norm_nonneg _)
      _ ≤ ‖v i‖ * (utility v i (X i) / (2 * ‖v i‖)) :=
          mul_le_mul_of_nonneg_left h4δ (norm_nonneg _)
      _ = utility v i (X i) / 2 := by
          have hn : ‖v i‖ ≠ 0 := (hnorm_pos i hi).ne'
          field_simp
      _ ≤ utility v i (X i) := by linarith [hutil_pos i hi]

/-- Joint non-vacuity witness for the Section 2 fair division model: two agents with distinct
strictly positive valuations and a strictly envy-free feasible allocation whose EF polyhedron
has nonempty interior. -/
public theorem exists_nondegenerate_ef_instance :
    ∃ (v : Fin 2 → Vec3) (k : Bundle) (X : Fin 2 → Bundle),
      IsPosValuation v Finset.univ ∧
      IsFeasible Finset.univ k X ∧
      IsStrictlyEnvyFree v Finset.univ X ∧
      (interior (efPolyhedron v Finset.univ k X)).Nonempty := by
  let v : Fin 2 → Vec3 := ![WithLp.toLp 2 ![3, 1, 1], WithLp.toLp 2 ![1, 3, 1]]
  let X : Fin 2 → Bundle := ![![2, 1, 1], ![1, 2, 1]]
  let k : Bundle := ![3, 3, 2]
  have hv : IsPosValuation v Finset.univ := by
    intro i _ t
    fin_cases i <;> fin_cases t <;> simp [v]
  have hfeas : IsFeasible Finset.univ k X := by
    intro t
    fin_cases t <;> simp [X, k, Fin.sum_univ_two]
  have hsef : IsStrictlyEnvyFree v Finset.univ X := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp_all [utility_eq_sum, Fin.sum_univ_three, v, X] <;> norm_num
  refine ⟨v, k, X, hv, hfeas, hsef,
    efPolyhedron_interior_nonempty Finset.univ_nonempty hv ?_ hfeas hsef.isEnvyFree⟩
  intro t
  fin_cases t <;> simp [k]

end Papers.arxiv_2607_09327
