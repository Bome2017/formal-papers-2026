module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Saugata Basu, Hamidreza Amini Khorasgani,
Hemanta K. Maji, and Hai H. Nguyen, "Solving polynomial inequalities over spaces of convex sets and
applications", arXiv:2608.07794 (v1), https://arxiv.org/abs/2608.07794v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Join
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Order.FixedPoints
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Formal Set Algebra, Convex-Hull Equivalence, and Systems of Set Inequalities

Set operations on real vector spaces centered on the positive geometric join, compatibility with
convex hulls, formal set polynomials and inequality systems, evaluation in the complete lattice of
convex subsets, and smallest solutions via intersections, Knaster--Tarski, and Kleene iteration.

## Main declarations
- `Convex.posGeomJoin`, `Convex.finsetPosGeomJoin`, `Convex.iteratedPosGeomJoin`,
  `Convex.convexJoin_eq_union_posGeomJoin`, `Convex.iteratedPosGeomJoin_eq_convexHull`.
- `Convex.SameConvexHull`, `Convex.posGeomJoin_convexHull_subset`,
  `Convex.finsetPosGeomJoin_convexHull_subset`, `Convex.subset_smul_add_iff_posGeomJoin`,
  `Convex.subset_smul_add_posGeomJoin_iff`.
- `Convex.FormalCL`, `Convex.SetMonomial`, `Convex.SetPoly`, `Convex.IneqSystem`,
  `Convex.ConvexSubset`, `Convex.evalCL`, `Convex.evalMonomial`, `Convex.evalPoly`.
- `Convex.IsSolution`, `Convex.solutions`, `Convex.smallestSol`, `Convex.knasterTarskiOp`,
  `Convex.itr`, `Convex.itrLim`, `Convex.itrLimFromEmpty_eq_smallestSol`.

## Source correspondence
Corresponds to `arxiv-intro.tex` and
`arxiv-system-algebra.tex` (`arXiv:2608.07794v1`):
- `\label{subsec:formal-algebra}`: `Convex.posGeomJoin`,
  `Convex.finsetPosGeomJoin`, `Convex.iteratedPosGeomJoin`,
  `Convex.convexJoin_eq_union_posGeomJoin`, `Convex.iteratedPosGeomJoin_eq_convexHull`
- `\label{subsec:formal-systems}`:
  `Convex.FormalCL`, `Convex.SetMonomial`, `Convex.SetPoly`,
  `Convex.SetPoly.canonical_decomposition`, `Convex.IneqSystem`
- `\label{subsec:eval-map}`:
  `Convex.ConvexSubset`, `Convex.evalCL`, `Convex.evalMonomial`, `Convex.evalPoly`,
  `Convex.evalCL_example_zero_var`, `Convex.evalCL_example_half_empty`
- `\label{subsec:solutions}`, `\label{not:ss}`: `Convex.IsSolution`, `Convex.solutions`,
  `Convex.ofHull_iUnion_mem_solutions`, `Convex.solutions_nonempty`, `Convex.evalPoly_mono`,
  `Convex.evalPoly_sameConvexHull`, `Convex.sInf_mem_solutions`, `Convex.smallestSol`,
  `Convex.smallestSol_of_liftVars_empty`
- `\label{lem:convOfconvo-contains-convoOfconv}`, `\label{lem:compatiblity}`:
  `Convex.posGeomJoin_convexHull_subset`, `Convex.finsetPosGeomJoin_convexHull_subset`,
  `Convex.SameConvexHull`, `Convex.SameConvexHull.smul`, `Convex.SameConvexHull.union`,
  `Convex.SameConvexHull.add`, `Convex.SameConvexHull.posGeomJoin`, `Convex.SameConvexHull.biUnion`,
  `Convex.SameConvexHull.sum`, `Convex.SameConvexHull.finsetPosGeomJoin`,
  `Convex.finsetPosGeomJoin_union_sameConvexHull`, `Convex.subset_iff_of_sameConvexHull`
- `\label{lem:prop-set-ops}`
  (`\label{eqn:idempotent-cmult}`--`\label{eqn:dist-minkowski-cmult-general}`):
  `Convex.posGeomJoin_self_sameConvexHull`, `Convex.iteratedPosGeomJoin_sameConvexHull`,
  `Convex.finsetPosGeomJoin_const_sameConvexHull`, `Convex.posGeomJoin_assoc`,
  `Convex.posGeomJoin_union_right`, `Convex.posGeomJoin_union_left`,
  `Convex.posGeomJoin_biUnion_right`, `Convex.posGeomJoin_biUnion_left`,
  `Convex.finsetPosGeomJoin_biUnion`, `Convex.smul_set_union`, `Convex.smul_set_biUnion`,
  `Convex.smul_posGeomJoin`, `Convex.smul_finsetPosGeomJoin`,
  `Convex.posGeomJoin_add_sameConvexHull`, `Convex.finsetPosGeomJoin_add_sameConvexHull`
- `\label{lem:pullout-X}`, `\label{subsec:op-real}`:
  `Convex.subset_smul_add_iff_posGeomJoin`, `Convex.subset_smul_add_posGeomJoin_iff`,
  `Convex.knasterTarskiOp`, `Convex.knasterTarskiOp_eq_self_iff`, `Convex.lfp_knasterTarskiOp`,
  `Convex.itr`, `Convex.itrFromEmpty`, `Convex.itr_le_succ`, `Convex.itr_monotone`,
  `Convex.itrLim`, `Convex.itrLimFromEmpty`, `Convex.evalPoly_iUnion_of_monotone`,
  `Convex.itrLim_mem_solutions`, `Convex.le_itrLim_base`, `Convex.itrLim_le_of_mem_solutions`,
  `Convex.itrLimFromEmpty_eq_smallestSol`

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2608_07794
open Set _root_.Convex
open scoped Pointwise
namespace Convex
/-! ### Positive Geometric Join and Finite Iterates -/
section PosGeomJoin
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
/-- Positive geometric join of `A, B ⊆ V`: strict convex combinations `t • a + (1 - t) • b` with
`0 < t < 1`, `a ∈ A`, and `b ∈ B`. -/
def posGeomJoin (A B : Set V) : Set V :=
  {x | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ a ∈ A, ∃ b ∈ B, t • a + (1 - t) • b = x}
theorem posGeomJoin_def (A B : Set V) : posGeomJoin A B =
      {x | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ a ∈ A, ∃ b ∈ B, t • a + (1 - t) • b = x} := by rfl
@[simp, grind =] theorem mem_posGeomJoin_iff {A B : Set V} {x : V} : x ∈ posGeomJoin A B ↔
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ a ∈ A, ∃ b ∈ B, t • a + (1 - t) • b = x := Iff.rfl
/-- `posGeomJoin A B` is the union of all open line segments joining `A` and `B`. -/
theorem posGeomJoin_eq_biUnion_openSegment (A B : Set V) :
    posGeomJoin A B = ⋃ a ∈ A, ⋃ b ∈ B, openSegment ℝ a b := by
  ext x; simp only [mem_posGeomJoin_iff, mem_iUnion, exists_prop, openSegment]
  refine ⟨fun ⟨t, ht0, ht1, a, ha, b, hb, hx⟩ ↦
    ⟨a, ha, b, hb, t, 1 - t, ht0, sub_pos.mpr ht1, add_sub_cancel _ _, hx⟩, ?_⟩
  rintro ⟨a, ha, b, hb, u, v, hu, hv, huv, rfl⟩; obtain rfl : v = 1 - u := eq_sub_of_add_eq' huv
  exact ⟨u, hu, sub_pos.mp hv, a, ha, b, hb, rfl⟩
@[simp] theorem posGeomJoin_empty_left (B : Set V) : posGeomJoin (∅ : Set V) B = ∅ := by ext; simp
@[simp] theorem posGeomJoin_empty_right (A : Set V) : posGeomJoin A (∅ : Set V) = ∅ := by ext; simp
@[simp] theorem posGeomJoin_nonempty_iff {A B : Set V} :
    (posGeomJoin A B).Nonempty ↔ A.Nonempty ∧ B.Nonempty :=
  ⟨fun ⟨_, _, _, _, a, ha, b, hb, _⟩ ↦ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩,
    fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨_, 1 / 2, by norm_num, by norm_num, a, ha, b, hb, rfl⟩⟩
/-- Commutativity of `posGeomJoin`. -/
theorem posGeomJoin_comm (A B : Set V) : posGeomJoin A B = posGeomJoin B A := by
  simp_rw [posGeomJoin_eq_biUnion_openSegment]; rw [iUnion₂_comm]; simp_rw [openSegment_symm]
/-- Monotonicity of `posGeomJoin` in both arguments. -/
@[gcongr] theorem posGeomJoin_mono {A₁ A₂ B₁ B₂ : Set V} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    posGeomJoin A₁ B₁ ⊆ posGeomJoin A₂ B₂ :=
  fun _ ⟨t, ht0, ht1, a, ha, b, hb, hx⟩ ↦ ⟨t, ht0, ht1, a, hA ha, b, hB hb, hx⟩
/-- Every subset `A ⊆ V` satisfies `A ⊆ posGeomJoin A A`. -/
theorem subset_posGeomJoin_self (A : Set V) : A ⊆ posGeomJoin A A :=
  fun a ha ↦ ⟨1 / 2, by norm_num, by norm_num, a, ha, a, ha, by module⟩
/-- For convex `A`, `posGeomJoin A A = A`. -/
theorem posGeomJoin_self_of_convex {A : Set V} (hA : Convex ℝ A) : posGeomJoin A A = A :=
  Subset.antisymm
    (fun _ ⟨_, ht0, ht1, _, ha, _, hb, hx⟩ ↦
      hx ▸ hA ha hb ht0.le (sub_nonneg.mpr ht1.le) (add_sub_cancel _ _))
    (subset_posGeomJoin_self A)
/-- `posGeomJoin A B` is contained in `convexHull ℝ (A ∪ B)`. -/
theorem posGeomJoin_subset_convexHull_union (A B : Set V) :
    posGeomJoin A B ⊆ convexHull ℝ (A ∪ B) :=
  fun _ ⟨_, ht0, ht1, _, ha, _, hb, hx⟩ ↦ hx ▸ (convex_convexHull ℝ (A ∪ B))
    (subset_convexHull ℝ _ (mem_union_left _ ha)) (subset_convexHull ℝ _ (mem_union_right _ hb))
    ht0.le (sub_nonneg.mpr ht1.le) (add_sub_cancel _ _)
/-- Positive geometric join preserves convexity. -/
theorem convex_posGeomJoin {A B : Set V} (hA : Convex ℝ A) (hB : Convex ℝ B) :
    Convex ℝ (posGeomJoin A B) := by
  rw [convex_iff_openSegment_subset]
  rintro _ ⟨t₁, ht₁0, ht₁1, a₁, ha₁, b₁, hb₁, rfl⟩
    _ ⟨t₂, ht₂0, ht₂1, a₂, ha₂, b₂, hb₂, rfl⟩ _ ⟨p, q, hp, hq, hpq, rfl⟩
  have h1t₁ : 0 < 1 - t₁ := sub_pos.mpr ht₁1; have h1t₂ : 0 < 1 - t₂ := sub_pos.mpr ht₂1
  set t := p * t₁ + q * t₂; have ht0 : 0 < t := by positivity
  have h1t : 1 - t = p * (1 - t₁) + q * (1 - t₂) := by linear_combination -hpq
  have ht1 : t < 1 := sub_pos.mp (by rw [h1t]; positivity)
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  refine ⟨t, ht0, ht1, (p * t₁ / t) • a₁ + (q * t₂ / t) • a₂,
    hA ha₁ ha₂ (by positivity) (by positivity) (by rw [← add_div, div_self ht0.ne']),
    (p * (1 - t₁) / (1 - t)) • b₁ + (q * (1 - t₂) / (1 - t)) • b₂,
    hB hb₁ hb₂ (by positivity) (by positivity) (by rw [← add_div, ← h1t, div_self h1t_pos.ne']),
    ?_⟩
  simp only [smul_add, smul_smul, mul_div_cancel₀ _ ht0.ne', mul_div_cancel₀ _ h1t_pos.ne']; module
/-- Positive geometric join of singletons equals their open segment. -/
@[simp] theorem posGeomJoin_singleton_singleton (a b : V) :
    posGeomJoin ({a} : Set V) {b} = openSegment ℝ a b := by
  simp [posGeomJoin_eq_biUnion_openSegment]
/-- Associativity of `posGeomJoin`. -/
theorem posGeomJoin_assoc (A B C : Set V) :
    posGeomJoin A (posGeomJoin B C) = posGeomJoin (posGeomJoin A B) C := by
  have haux : ∀ X Y Z : Set V,
      posGeomJoin X (posGeomJoin Y Z) ⊆ posGeomJoin (posGeomJoin X Y) Z := by
    rintro X Y Z _ ⟨u, hu0, hu1, a, ha, _, ⟨v, hv0, hv1, b, hb, c, hc, rfl⟩, rfl⟩
    have h1u : 0 < 1 - u := sub_pos.mpr hu1; have h1v : 0 < 1 - v := sub_pos.mpr hv1
    set s := u + (1 - u) * v; have hs0 : 0 < s := by positivity
    have h1s : 1 - s = (1 - u) * (1 - v) := by ring
    refine ⟨s, hs0, sub_pos.mp (by rw [h1s]; positivity), (u / s) • a + ((1 - u) * v / s) • b,
      ⟨u / s, by positivity, (div_lt_one hs0).mpr (by linarith [mul_pos h1u hv0]), a, ha, b, hb,
        by congr 2; field_simp [hs0.ne']; ring⟩, c, hc, ?_⟩
    simp only [smul_add, smul_smul, mul_div_cancel₀ _ hs0.ne', h1s]; module
  refine Subset.antisymm (haux A B C) ?_
  rw [posGeomJoin_comm (posGeomJoin A B) C, posGeomJoin_comm A B,
    posGeomJoin_comm A (posGeomJoin B C), posGeomJoin_comm B C]; exact haux C B A
/-- Standard geometric join of nonempty sets `A, B` equals `A ∪ posGeomJoin A B ∪ B`. -/
theorem convexJoin_eq_union_posGeomJoin {A B : Set V} (hA : A.Nonempty) (hB : B.Nonempty) :
    convexJoin ℝ A B = A ∪ posGeomJoin A B ∪ B := by
  refine Subset.antisymm ?_ (union_subset (union_subset (subset_convexJoin_left hB) ?_)
    (subset_convexJoin_right hA))
  · intro x hx; rcases mem_convexJoin.mp hx with ⟨a, ha, b, hb, hxseg⟩
    rw [← insert_endpoints_openSegment] at hxseg; rcases hxseg with rfl | rfl | hxopen
    · exact mem_union_left _ (mem_union_left _ ha)
    · exact mem_union_right _ hb
    · rw [posGeomJoin_eq_biUnion_openSegment]
      exact mem_union_left _ (mem_union_right _ (mem_biUnion ha (mem_biUnion hb hxopen)))
  · rw [posGeomJoin_eq_biUnion_openSegment]
    exact iUnion₂_subset fun a ha ↦ iUnion₂_subset fun b hb ↦
      (openSegment_subset_segment ℝ a b).trans (segment_subset_convexJoin ha hb)
/-- Finite positive geometric join of a family `A : ι → Set V` over `s : Finset ι`. -/
def finsetPosGeomJoin {ι : Type*} (s : Finset ι) (A : ι → Set V) : Set V :=
  {x | s.Nonempty ∧ ∃ w : ι → ℝ, (∀ i ∈ s, 0 < w i) ∧ ∑ i ∈ s, w i = 1 ∧
    ∃ a : ι → V, (∀ i ∈ s, a i ∈ A i) ∧ ∑ i ∈ s, w i • a i = x}
theorem finsetPosGeomJoin_def {ι : Type*} (s : Finset ι) (A : ι → Set V) : finsetPosGeomJoin s A =
      {x | s.Nonempty ∧ ∃ w : ι → ℝ, (∀ i ∈ s, 0 < w i) ∧ ∑ i ∈ s, w i = 1 ∧
        ∃ a : ι → V, (∀ i ∈ s, a i ∈ A i) ∧ ∑ i ∈ s, w i • a i = x} := by rfl
@[simp, grind =] theorem mem_finsetPosGeomJoin_iff {ι : Type*} {s : Finset ι} {A : ι → Set V}
    {x : V} : x ∈ finsetPosGeomJoin s A ↔
      s.Nonempty ∧ ∃ w : ι → ℝ, (∀ i ∈ s, 0 < w i) ∧ ∑ i ∈ s, w i = 1 ∧
        ∃ a : ι → V, (∀ i ∈ s, a i ∈ A i) ∧ ∑ i ∈ s, w i • a i = x := Iff.rfl
@[simp] theorem finsetPosGeomJoin_empty {ι : Type*} (A : ι → Set V) :
    finsetPosGeomJoin (∅ : Finset ι) A = ∅ := by ext; simp
@[simp] theorem finsetPosGeomJoin_singleton {ι : Type*} (i : ι) (A : ι → Set V) :
    finsetPosGeomJoin ({i} : Finset ι) A = A i := by
  ext x; simp only [mem_finsetPosGeomJoin_iff, Finset.singleton_nonempty, Finset.mem_singleton,
    forall_eq, Finset.sum_singleton, true_and]
  exact ⟨fun ⟨w, _, hw1, a, ha, hx⟩ ↦ by simpa [hw1, ← hx] using ha,
    fun hx ↦ ⟨fun _ ↦ 1, zero_lt_one, rfl, fun _ ↦ x, hx, one_smul ℝ x⟩⟩
theorem finsetPosGeomJoin_congr {ι : Type*} {s : Finset ι} {A B : ι → Set V}
    (h : ∀ i ∈ s, A i = B i) : finsetPosGeomJoin s A = finsetPosGeomJoin s B := by
  ext x; simp only [mem_finsetPosGeomJoin_iff]
  exact and_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_left fun _ ↦
      forall₂_congr fun i hi ↦ by rw [h i hi]
/-- Monotonicity of `finsetPosGeomJoin`. -/
@[gcongr] theorem finsetPosGeomJoin_mono {ι : Type*} {s : Finset ι} {A B : ι → Set V}
    (h : ∀ i ∈ s, A i ⊆ B i) : finsetPosGeomJoin s A ⊆ finsetPosGeomJoin s B :=
  fun _ ⟨hs, w, hw0, hw1, a, ha, hx⟩ ↦ ⟨hs, w, hw0, hw1, a, fun i hi ↦ h i hi (ha i hi), hx⟩
/-- Reindexing `finsetPosGeomJoin` along an embedding. -/
theorem finsetPosGeomJoin_map {ι₁ ι₂ : Type*} (e : ι₁ ↪ ι₂) (s : Finset ι₁) (A : ι₂ → Set V) :
    finsetPosGeomJoin (s.map e) A = finsetPosGeomJoin s (A ∘ e) := by
  ext x; simp only [mem_finsetPosGeomJoin_iff, Finset.map_nonempty, Finset.mem_map, Finset.sum_map,
    Function.comp_apply]
  refine ⟨fun ⟨hs, w, hw0, hw1, a, ha, hx⟩ ↦
    ⟨hs, w ∘ e, fun i hi ↦ hw0 (e i) ⟨i, hi, rfl⟩, hw1,
      a ∘ e, fun i hi ↦ ha (e i) ⟨i, hi, rfl⟩, hx⟩, fun ⟨hs, w, hw0, hw1, a, ha, hx⟩ ↦
    ⟨hs, Function.extend e w 0, ?_, by simpa [e.injective.extend_apply] using hw1,
      Function.extend e a 0, ?_, by simpa [e.injective.extend_apply] using hx⟩⟩
  · rintro _ ⟨i, hi, rfl⟩; simpa [e.injective.extend_apply] using hw0 i hi
  · rintro _ ⟨i, hi, rfl⟩; simpa [e.injective.extend_apply] using ha i hi
/-- Inserting a fresh index into a nonempty `Finset` splits off a binary `posGeomJoin`. -/
theorem finsetPosGeomJoin_insert_of_notMem {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι}
    (hs : s.Nonempty) (hi : i ∉ s) (A : ι → Set V) :
    finsetPosGeomJoin (insert i s) A = posGeomJoin (A i) (finsetPosGeomJoin s A) := by
  ext x; simp only [mem_finsetPosGeomJoin_iff, mem_posGeomJoin_iff]; constructor
  · rintro ⟨_, w, hw0, hw1, a, ha, rfl⟩
    rw [Finset.sum_insert hi] at hw1 ⊢; have hwi : 0 < w i := hw0 i (Finset.mem_insert_self i s)
    have hsum_s : ∑ j ∈ s, w j = 1 - w i := eq_sub_of_add_eq' hw1
    have hwi1 : w i < 1 := sub_pos.mp (hsum_s ▸
      Finset.sum_pos (fun j hj ↦ hw0 j (Finset.mem_insert_of_mem hj)) hs)
    have h1wi : 0 < 1 - w i := sub_pos.mpr hwi1
    refine ⟨w i, hwi, hwi1, a i, ha i (Finset.mem_insert_self i s),
      ∑ j ∈ s, (w j / (1 - w i)) • a j, ⟨hs, fun j ↦ w j / (1 - w i),
        fun j hj ↦ div_pos (hw0 j (Finset.mem_insert_of_mem hj)) h1wi,
        by simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hsum_s, mul_inv_cancel₀ h1wi.ne'],
        a, fun j hj ↦ ha j (Finset.mem_insert_of_mem hj), rfl⟩, ?_⟩
    rw [Finset.smul_sum]; exact congrArg (w i • a i + ·) (Finset.sum_congr rfl fun j _ ↦ by
      rw [smul_smul, mul_div_cancel₀ _ h1wi.ne'])
  · rintro ⟨t, ht0, ht1, y₀, hy₀, _, ⟨_, w, hw0, hw1, a, ha, rfl⟩, rfl⟩
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    refine ⟨Finset.insert_nonempty i s, Function.update (fun j ↦ (1 - t) * w j) i t, ?_, ?_,
      Function.update a i y₀, ?_, ?_⟩
    · intro j hj; rcases Finset.mem_insert.mp hj with rfl | hjs
      · simpa using ht0
      · simpa [Function.update_of_ne (fun h : j = i ↦ hi (h ▸ hjs))] using mul_pos h1t (hw0 j hjs)
    · rw [Finset.sum_insert hi, Function.update_self, show
        ∑ j ∈ s, Function.update (fun j ↦ (1 - t) * w j) i t j = (1 - t) * ∑ j ∈ s, w j from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦
            Function.update_of_ne (fun h : j = i ↦ hi (h ▸ hj)) _ _,
        hw1, mul_one, add_sub_cancel]
    · intro j hj; rcases Finset.mem_insert.mp hj with rfl | hjs
      · simpa using hy₀
      · simpa [Function.update_of_ne (fun h : j = i ↦ hi (h ▸ hjs))] using ha j hjs
    · rw [Finset.sum_insert hi, Function.update_self, Function.update_self, Finset.smul_sum]
      exact congrArg (t • y₀ + ·) (Finset.sum_congr rfl fun j hj ↦ by
        simp [Function.update_of_ne (fun h : j = i ↦ hi (h ▸ hj)), mul_smul])
/-- Finite positive geometric join over `{i, j}` (`i ≠ j`) equals `posGeomJoin (A i) (A j)`. -/
theorem finsetPosGeomJoin_pair {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (A : ι → Set V) : finsetPosGeomJoin ({i, j} : Finset ι) A = posGeomJoin (A i) (A j) := by
  rw [finsetPosGeomJoin_insert_of_notMem (Finset.singleton_nonempty j)
    (Finset.notMem_singleton.mpr hij), finsetPosGeomJoin_singleton]
/-- Disjoint union of nonempty `Finset`s splits `finsetPosGeomJoin` into `posGeomJoin`. -/
theorem finsetPosGeomJoin_union_disjoint {ι : Type*} [DecidableEq ι] {s₁ s₂ : Finset ι}
    (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty) (hdisj : Disjoint s₁ s₂) (A : ι → Set V) :
    finsetPosGeomJoin (s₁ ∪ s₂) A =
      posGeomJoin (finsetPosGeomJoin s₁ A) (finsetPosGeomJoin s₂ A) := by
  induction hs₁ using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp [Finset.singleton_union,
      finsetPosGeomJoin_insert_of_notMem hs₂ (Finset.disjoint_singleton_left.mp hdisj)]
  | cons a s₁ ha₁ hs₁ ih =>
    rw [Finset.cons_eq_insert] at hdisj ⊢
    rcases Finset.disjoint_insert_left.mp hdisj with ⟨ha₂, hdisj'⟩
    rw [Finset.insert_union, finsetPosGeomJoin_insert_of_notMem (hs₁.mono Finset.subset_union_left)
      (Finset.notMem_union.mpr ⟨ha₁, ha₂⟩), ih hdisj', posGeomJoin_assoc,
      finsetPosGeomJoin_insert_of_notMem hs₁ ha₁]
/-- Finite positive geometric join preserves convexity. -/
theorem convex_finsetPosGeomJoin {ι : Type*} {s : Finset ι} {A : ι → Set V}
    (hA : ∀ i ∈ s, Convex ℝ (A i)) : Convex ℝ (finsetPosGeomJoin s A) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [convex_empty]
  · induction hs using Finset.Nonempty.cons_induction with
    | singleton i => simpa using hA i (Finset.mem_singleton_self i)
    | cons i s hi hs ih =>
      rw [Finset.cons_eq_insert, finsetPosGeomJoin_insert_of_notMem hs hi]
      exact convex_posGeomJoin (hA i (Finset.mem_cons_self i s))
        (ih fun j hj ↦ hA j (Finset.mem_cons_of_mem hj))
/-- The `k`-fold iterated positive geometric join of `A` (`0 ↦ ∅`, `1 ↦ A`,
`k + 2 ↦ posGeomJoin (iteratedPosGeomJoin (k + 1) A) A`). -/
def iteratedPosGeomJoin : ℕ → Set V → Set V
  | 0, _ => ∅
  | 1, A => A
  | k + 2, A => posGeomJoin (iteratedPosGeomJoin (k + 1) A) A
theorem iteratedPosGeomJoin_def (k : ℕ) (A : Set V) : iteratedPosGeomJoin k A = match k with
      | 0 => ∅ | 1 => A | m + 2 => posGeomJoin (iteratedPosGeomJoin (m + 1) A) A := by
  cases k with | zero => rfl | succ n => cases n <;> rfl
@[simp, grind =] theorem iteratedPosGeomJoin_zero (A : Set V) : iteratedPosGeomJoin 0 A = ∅ := by
  rfl
@[simp, grind =] theorem iteratedPosGeomJoin_one (A : Set V) : iteratedPosGeomJoin 1 A = A := by rfl
@[simp, grind =] theorem iteratedPosGeomJoin_add_two (k : ℕ) (A : Set V) :
    iteratedPosGeomJoin (k + 2) A = posGeomJoin (iteratedPosGeomJoin (k + 1) A) A := by rfl
theorem iteratedPosGeomJoin_succ_of_pos {k : ℕ} (hk : 1 ≤ k) (A : Set V) :
    iteratedPosGeomJoin (k + 1) A = posGeomJoin (iteratedPosGeomJoin k A) A := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl
/-- For `k ≥ 1`, `iteratedPosGeomJoin k A` equals `finsetPosGeomJoin` over `Fin k`. -/
theorem iteratedPosGeomJoin_eq_finsetPosGeomJoin {k : ℕ} (hk : 1 ≤ k) (A : Set V) :
    iteratedPosGeomJoin k A = finsetPosGeomJoin (Finset.univ : Finset (Fin k)) (fun _ ↦ A) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by ext i; simp [Fin.eq_zero i]
    rw [huniv, finsetPosGeomJoin_singleton, iteratedPosGeomJoin_one]
  | succ k hk ih =>
    rw [iteratedPosGeomJoin_succ_of_pos hk, ih]
    have huniv : (Finset.univ : Finset (Fin (k + 1))) =
        insert (0 : Fin (k + 1)) (Finset.univ.map (Fin.succEmb k)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
      exact Fin.cases (.inl rfl) (fun m ↦ .inr ⟨m, rfl⟩) j
    have hne : (Finset.univ.map (Fin.succEmb k)).Nonempty := by
      have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk; exact Finset.univ_nonempty.map
    rw [huniv, finsetPosGeomJoin_insert_of_notMem hne (by simp [Fin.succ_ne_zero]),
      finsetPosGeomJoin_map, posGeomJoin_comm]; rfl
private lemma iteratedPosGeomJoin_le_succ {m : ℕ} (hm : 1 ≤ m) (A : Set V) :
    iteratedPosGeomJoin m A ⊆ iteratedPosGeomJoin (m + 1) A := by
  induction m, hm using Nat.le_induction with
  | base => exact subset_posGeomJoin_self A
  | succ m hm ih =>
    rw [iteratedPosGeomJoin_succ_of_pos hm, iteratedPosGeomJoin_succ_of_pos (by omega)]
    exact posGeomJoin_mono ih Subset.rfl
private lemma iteratedPosGeomJoin_mono_nat {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (A : Set V) :
    iteratedPosGeomJoin m A ⊆ iteratedPosGeomJoin n A := by
  induction n, hmn using Nat.le_induction with
  | base => exact Subset.rfl
  | succ n hmn ih => exact ih.trans (iteratedPosGeomJoin_le_succ (hm.trans hmn) A)
private lemma iteratedPosGeomJoin_subset_convexHull (k : ℕ) (A : Set V) :
    iteratedPosGeomJoin k A ⊆ convexHull ℝ A := by
  cases k with
  | zero => simp
  | succ k =>
    induction k with
    | zero => exact subset_convexHull ℝ A
    | succ k ih =>
      exact fun _ ⟨_, ht0, ht1, _, ha, _, hb, hx⟩ ↦ hx ▸ (convex_convexHull ℝ A) (ih ha)
        (subset_convexHull ℝ A hb) ht0.le (sub_nonneg.mpr ht1.le) (add_sub_cancel _ _)
/-- In finite dimensions, `convexHull ℝ A` equals the `(r + 1)`-fold positive geometric join of
`A`, where `r = Module.finrank ℝ (vectorSpan ℝ A)`. -/
theorem iteratedPosGeomJoin_eq_convexHull [FiniteDimensional ℝ V] (A : Set V) :
    iteratedPosGeomJoin (Module.finrank ℝ (vectorSpan ℝ A) + 1) A = convexHull ℝ A := by
  refine Subset.antisymm (iteratedPosGeomJoin_subset_convexHull _ A) fun x hx ↦ ?_
  obtain ⟨ι, hfin, z, w, hzA, hAff, hw0, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hx
  let _ : Fintype ι := hfin
  have hne : Nonempty ι := by
    by_contra! hemp; have hzero : (∑ i : ι, w i) = 0 := by simp
    linarith
  have hm_pos : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hm_le : Fintype.card ι ≤ Module.finrank ℝ (vectorSpan ℝ A) + 1 :=
    hAff.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_mono (vectorSpan_mono ℝ hzA)) 1)
  have hx_univ : x ∈ finsetPosGeomJoin (Finset.univ : Finset ι) (fun _ ↦ A) :=
    ⟨Finset.univ_nonempty, w, fun i _ ↦ hw0 i, hw1, z, fun i _ ↦ hzA (mem_range_self i), hsum⟩
  let e := (Fintype.equivFin ι).symm.toEmbedding
  have hmap : (Finset.univ : Finset (Fin (Fintype.card ι))).map e = Finset.univ := by ext; simp [e]
  have hset : finsetPosGeomJoin (Finset.univ : Finset ι) (fun _ ↦ A) =
      iteratedPosGeomJoin (Fintype.card ι) A := by
    rw [← hmap, finsetPosGeomJoin_map, iteratedPosGeomJoin_eq_finsetPosGeomJoin hm_pos]; rfl
  exact iteratedPosGeomJoin_mono_nat hm_pos hm_le A (hset ▸ hx_univ)
end PosGeomJoin

/-! ### Convex-Hull Equivalence and Set-Algebraic Identities -/

section SameConvexHull
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
/-- Compatibility of `posGeomJoin` with `convexHull`. -/
theorem posGeomJoin_convexHull_subset (A B : Set V) :
    posGeomJoin (convexHull ℝ A) (convexHull ℝ B) ⊆ convexHull ℝ (posGeomJoin A B) := by
  rintro _ ⟨t, ht0, ht1, x, hx, y, hy, rfl⟩
  set C := convexHull ℝ (posGeomJoin A B); have hC : Convex ℝ C := convex_convexHull ℝ _
  have step1 : ∀ a ∈ A, convexHull ℝ B ⊆ {z : V | t • a + (1 - t) • z ∈ C} := fun a ha ↦
    convexHull_min (fun b hb ↦ subset_convexHull ℝ _ ⟨t, ht0, ht1, a, ha, b, hb, rfl⟩)
      fun z₁ hz₁ z₂ hz₂ u v hu hv huv ↦ by
        change t • a + (1 - t) • (u • z₁ + v • z₂) ∈ C
        rw [show t • a + (1 - t) • (u • z₁ + v • z₂) =
          u • (t • a + (1 - t) • z₁) + v • (t • a + (1 - t) • z₂) by
          linear_combination (norm := module) -huv • (t • a)]
        exact hC hz₁ hz₂ hu hv huv
  have step2 : convexHull ℝ A ⊆ {z : V | t • z + (1 - t) • y ∈ C} :=
    convexHull_min (fun a ha ↦ step1 a ha hy) fun z₁ hz₁ z₂ hz₂ u v hu hv huv ↦ by
      change t • (u • z₁ + v • z₂) + (1 - t) • y ∈ C
      rw [show t • (u • z₁ + v • z₂) + (1 - t) • y =
        u • (t • z₁ + (1 - t) • y) + v • (t • z₂ + (1 - t) • y) by
        linear_combination (norm := module) -huv • ((1 - t) • y)]
      exact hC hz₁ hz₂ hu hv huv
  exact step2 hx
/-- Compatibility of `finsetPosGeomJoin` with `convexHull`. -/
theorem finsetPosGeomJoin_convexHull_subset {ι : Type*} (s : Finset ι) (A : ι → Set V) :
    finsetPosGeomJoin s (fun i ↦ convexHull ℝ (A i)) ⊆ convexHull ℝ (finsetPosGeomJoin s A) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · induction hs using Finset.Nonempty.cons_induction with
    | singleton _ => simp
    | cons i s hi hs ih =>
      rw [Finset.cons_eq_insert, finsetPosGeomJoin_insert_of_notMem hs hi,
        finsetPosGeomJoin_insert_of_notMem hs hi]
      exact (posGeomJoin_mono Subset.rfl ih).trans
        ((posGeomJoin_convexHull_subset _ _).trans (by simp))
/-- Equivalence relation `A ~ B` stating `convexHull ℝ A = convexHull ℝ B`. -/
def SameConvexHull (A B : Set V) : Prop := convexHull ℝ A = convexHull ℝ B
theorem sameConvexHull_def (A B : Set V) :
    SameConvexHull A B = (convexHull ℝ A = convexHull ℝ B) := by rfl
@[simp, grind =] theorem sameConvexHull_iff {A B : Set V} :
    SameConvexHull A B ↔ convexHull ℝ A = convexHull ℝ B := Iff.rfl
@[refl] theorem SameConvexHull.refl (A : Set V) : SameConvexHull A A := sameConvexHull_iff.mpr rfl
@[symm] theorem SameConvexHull.symm {A B : Set V} (h : SameConvexHull A B) : SameConvexHull B A :=
  Eq.symm h
@[trans] theorem SameConvexHull.trans {A B C : Set V} (h₁ : SameConvexHull A B)
    (h₂ : SameConvexHull B C) : SameConvexHull A C := Eq.trans h₁ h₂
theorem sameConvexHull_convexHull_left (A : Set V) : SameConvexHull (convexHull ℝ A) A := by simp
theorem sameConvexHull_convexHull_right (A : Set V) : SameConvexHull A (convexHull ℝ A) := by simp
/-- Scaling preserves `SameConvexHull`. -/
theorem SameConvexHull.smul {A A' : Set V} (hA : SameConvexHull A A') (ρ : ℝ) :
    SameConvexHull (ρ • A) (ρ • A') := by
  rw [sameConvexHull_iff, convexHull_smul, convexHull_smul, hA]
/-- Binary union preserves `SameConvexHull`. -/
theorem SameConvexHull.union {A A' B B' : Set V} (hA : SameConvexHull A A')
    (hB : SameConvexHull B B') : SameConvexHull (A ∪ B) (A' ∪ B') := by
  rw [sameConvexHull_iff, ← convexHull_convexHull_union_left, ← convexHull_convexHull_union_right,
    hA, hB, convexHull_convexHull_union_left, convexHull_convexHull_union_right]
/-- Minkowski addition preserves `SameConvexHull`. -/
theorem SameConvexHull.add {A A' B B' : Set V} (hA : SameConvexHull A A')
    (hB : SameConvexHull B B') : SameConvexHull (A + B) (A' + B') := by
  rw [sameConvexHull_iff, convexHull_add, convexHull_add, hA, hB]
private lemma convexHull_posGeomJoin_convexHull (A B : Set V) :
    convexHull ℝ (posGeomJoin (convexHull ℝ A) (convexHull ℝ B)) = convexHull ℝ (posGeomJoin A B) :=
  Subset.antisymm (convexHull_min (posGeomJoin_convexHull_subset A B) (convex_convexHull ℝ _))
    (convexHull_mono (posGeomJoin_mono (subset_convexHull ℝ A) (subset_convexHull ℝ B)))
/-- Positive geometric join preserves `SameConvexHull`. -/
theorem SameConvexHull.posGeomJoin {A A' B B' : Set V} (hA : SameConvexHull A A')
    (hB : SameConvexHull B B') : SameConvexHull (posGeomJoin A B) (posGeomJoin A' B') := by
  rw [sameConvexHull_iff, ← convexHull_posGeomJoin_convexHull A B,
    ← convexHull_posGeomJoin_convexHull A' B', hA, hB]
/-- Finite union preserves `SameConvexHull`. -/
theorem SameConvexHull.biUnion {ι : Type*} {s : Finset ι} {A A' : ι → Set V}
    (h : ∀ i ∈ s, SameConvexHull (A i) (A' i)) : SameConvexHull (⋃ i ∈ s, A i) (⋃ i ∈ s, A' i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
    exact (h i (Finset.mem_insert_self i s)).union
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
/-- Finite Minkowski sum preserves `SameConvexHull`. -/
theorem SameConvexHull.sum {ι : Type*} {s : Finset ι} {A A' : ι → Set V}
    (h : ∀ i ∈ s, SameConvexHull (A i) (A' i)) : SameConvexHull (∑ i ∈ s, A i) (∑ i ∈ s, A' i) := by
  rw [sameConvexHull_iff, convexHull_sum, convexHull_sum]; exact Finset.sum_congr rfl h
/-- Finite positive geometric join preserves `SameConvexHull`. -/
theorem SameConvexHull.finsetPosGeomJoin {ι : Type*} {s : Finset ι} {A A' : ι → Set V}
    (h : ∀ i ∈ s, SameConvexHull (A i) (A' i)) :
    SameConvexHull (finsetPosGeomJoin s A) (finsetPosGeomJoin s A') := by
  have hconv : ∀ B : ι → Set V,
      convexHull ℝ (Convex.finsetPosGeomJoin s (fun i ↦ convexHull ℝ (B i))) =
        convexHull ℝ (Convex.finsetPosGeomJoin s B) := fun B ↦
    Subset.antisymm
      (convexHull_min (finsetPosGeomJoin_convexHull_subset s B) (convex_convexHull ℝ _))
      (convexHull_mono (finsetPosGeomJoin_mono fun i _ ↦ subset_convexHull ℝ (B i)))
  rw [sameConvexHull_iff, ← hconv A, ← hconv A', finsetPosGeomJoin_congr h]
/-- Containment in a convex set `C` is invariant under `SameConvexHull`. -/
theorem subset_iff_of_sameConvexHull {C A A' : Set V} (hC : Convex ℝ C)
    (hAA' : SameConvexHull A A') : A ⊆ C ↔ A' ⊆ C := by
  rw [← hC.convexHull_subset_iff, hAA', hC.convexHull_subset_iff]
/-- Idempotence of `posGeomJoin` up to `SameConvexHull`: `posGeomJoin A A ~ A`. -/
theorem posGeomJoin_self_sameConvexHull (A : Set V) : SameConvexHull (posGeomJoin A A) A := by
  rw [sameConvexHull_iff]
  refine Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ A))
    (convexHull_mono (subset_posGeomJoin_self A))
  exact fun _ ⟨_, ht0, ht1, _, ha, _, hb, hx⟩ ↦ hx ▸ (convex_convexHull ℝ A)
    (subset_convexHull ℝ A ha) (subset_convexHull ℝ A hb)
    ht0.le (sub_nonneg.mpr ht1.le) (add_sub_cancel _ _)
/-- Iterated positive geometric join of `A` (`m ≥ 1`) satisfies `iteratedPosGeomJoin m A ~ A`. -/
theorem iteratedPosGeomJoin_sameConvexHull {m : ℕ} (hm : 1 ≤ m) (A : Set V) :
    SameConvexHull (iteratedPosGeomJoin m A) A := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [iteratedPosGeomJoin_succ_of_pos hm]
    exact (ih.posGeomJoin (.refl A)).trans (posGeomJoin_self_sameConvexHull A)
/-- Finite positive geometric join of a constant family over nonempty `s` is equivalent to `A`. -/
theorem finsetPosGeomJoin_const_sameConvexHull {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (A : Set V) : SameConvexHull (finsetPosGeomJoin s (fun _ ↦ A)) A := by
  classical induction hs using Finset.Nonempty.cons_induction with
  | singleton _ => simp
  | cons i s hi hs ih =>
    rw [Finset.cons_eq_insert, finsetPosGeomJoin_insert_of_notMem hs hi]
    exact ((SameConvexHull.refl A).posGeomJoin ih).trans (posGeomJoin_self_sameConvexHull A)
/-- Finite positive geometric join over a union of nonempty `Finset`s is convex-hull equivalent to
the binary `posGeomJoin` of the two pieces. -/
theorem finsetPosGeomJoin_union_sameConvexHull {ι : Type*} [DecidableEq ι] {s₁ s₂ : Finset ι}
    (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty) (A : ι → Set V) :
    SameConvexHull (finsetPosGeomJoin (s₁ ∪ s₂) A)
      (posGeomJoin (finsetPosGeomJoin s₁ A) (finsetPosGeomJoin s₂ A)) := by
  have hsingle : ∀ (a : ι) {t : Finset ι} (ht : t.Nonempty),
      SameConvexHull (finsetPosGeomJoin (insert a t) A)
        (posGeomJoin (A a) (finsetPosGeomJoin t A)) := fun a {t} ht ↦ by
    by_cases hat : a ∈ t
    · rw [Finset.insert_eq_of_mem hat]
      rcases (t.erase a).eq_empty_or_nonempty with her | her
      · have hta : t = {a} := by
          ext x; simp only [Finset.mem_singleton]
          exact ⟨fun hx ↦ by_contra fun hxa ↦ Finset.notMem_empty x
            (her ▸ Finset.mem_erase.mpr ⟨hxa, hx⟩), fun h ↦ h ▸ hat⟩
        simpa [hta] using (posGeomJoin_self_sameConvexHull (A a)).symm
      · conv_lhs => rw [← Finset.insert_erase hat]
        conv_rhs => rw [← Finset.insert_erase hat]
        rw [finsetPosGeomJoin_insert_of_notMem her (Finset.notMem_erase a t), posGeomJoin_assoc]
        exact (posGeomJoin_self_sameConvexHull (A a)).symm.posGeomJoin (.refl _)
    · rw [finsetPosGeomJoin_insert_of_notMem ht hat]
  induction hs₁ using Finset.Nonempty.cons_induction with
  | singleton a => rw [Finset.singleton_union, finsetPosGeomJoin_singleton]; exact hsingle a hs₂
  | cons a s₁ ha₁ hs₁ ih =>
    rw [Finset.cons_eq_insert, Finset.insert_union,
      finsetPosGeomJoin_insert_of_notMem hs₁ ha₁, ← posGeomJoin_assoc]
    exact (hsingle a (hs₁.mono Finset.subset_union_left)).trans
      ((SameConvexHull.refl (A a)).posGeomJoin ih)
/-- Right distributivity of `posGeomJoin` over binary union. -/
theorem posGeomJoin_union_right (A B C : Set V) :
    posGeomJoin A (B ∪ C) = posGeomJoin A B ∪ posGeomJoin A C := by
  ext; simp only [mem_union, mem_posGeomJoin_iff]; grind
/-- Left distributivity of `posGeomJoin` over binary union. -/
theorem posGeomJoin_union_left (A B C : Set V) :
    posGeomJoin (A ∪ B) C = posGeomJoin A C ∪ posGeomJoin B C := by
  rw [posGeomJoin_comm, posGeomJoin_union_right, posGeomJoin_comm C A, posGeomJoin_comm C B]
/-- Right distributivity of `posGeomJoin` over finite indexed union. -/
theorem posGeomJoin_biUnion_right {ι : Type*} (A : Set V) (s : Finset ι) (B : ι → Set V) :
    posGeomJoin A (⋃ i ∈ s, B i) = ⋃ i ∈ s, posGeomJoin A (B i) := by
  ext; simp only [mem_iUnion, exists_prop, mem_posGeomJoin_iff]; grind
/-- Left distributivity of `posGeomJoin` over finite indexed union. -/
theorem posGeomJoin_biUnion_left {ι : Type*} (s : Finset ι) (A : ι → Set V) (B : Set V) :
    posGeomJoin (⋃ i ∈ s, A i) B = ⋃ i ∈ s, posGeomJoin (A i) B := by
  rw [posGeomJoin_comm, posGeomJoin_biUnion_right]; simp_rw [posGeomJoin_comm B]
/-- Distributivity of `finsetPosGeomJoin` over finite unions indexed by `t i : Finset (κ i)`. -/
theorem finsetPosGeomJoin_biUnion {ι : Type*} {κ : ι → Type*} (s : Finset ι)
    (t : ∀ i, Finset (κ i)) (B : ∀ i, κ i → Set V) :
    finsetPosGeomJoin s (fun i ↦ ⋃ j ∈ t i, B i j) =
      ⋃ f : ∀ i : s, t i, finsetPosGeomJoin s.attach (fun i ↦ B i.1 (f i).1) := by
  ext x; simp only [mem_iUnion, mem_finsetPosGeomJoin_iff]; constructor
  · rintro ⟨hs, w, hw0, hw1, a, ha, rfl⟩
    have hchoice : ∀ i : s, ∃ j : t i, a i.1 ∈ B i.1 j.1 := fun i ↦ by
      rcases ha i.1 i.2 with ⟨j, hj, hij⟩; exact ⟨⟨j, hj⟩, hij⟩
    choose f hf using hchoice
    exact ⟨f, Finset.attach_nonempty_iff.mpr hs, fun i ↦ w i.1, fun i _ ↦ hw0 i.1 i.2,
      (Finset.sum_attach s w).trans hw1, fun i ↦ a i.1, fun i _ ↦ hf i,
      Finset.sum_attach s fun j ↦ w j • a j⟩
  · rintro ⟨f, hs, w, hw0, hw1, a, ha, rfl⟩; classical
    refine ⟨Finset.attach_nonempty_iff.mp hs, fun i ↦ if hi : i ∈ s then w ⟨i, hi⟩ else 0,
      fun i hi ↦ by simpa [hi] using hw0 ⟨i, hi⟩ (Finset.mem_attach _ _),
      by rw [← hw1, ← Finset.sum_attach s]; exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2],
      fun i ↦ if hi : i ∈ s then a ⟨i, hi⟩ else 0,
      fun i hi ↦ ⟨(f ⟨i, hi⟩).1, (f ⟨i, hi⟩).2,
        by simpa [hi] using ha ⟨i, hi⟩ (Finset.mem_attach _ _)⟩,
      by rw [← Finset.sum_attach s]; exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]⟩
/-- Scalar multiplication distributes over binary set union. -/
theorem smul_set_union (ρ : ℝ) (A B : Set V) : ρ • (A ∪ B) = ρ • A ∪ ρ • B := Set.smul_set_union
/-- Scalar multiplication distributes over finite indexed set union. -/
theorem smul_set_biUnion {ι : Type*} (ρ : ℝ) (s : Finset ι) (A : ι → Set V) :
    ρ • (⋃ i ∈ s, A i) = ⋃ i ∈ s, ρ • A i := Set.smul_set_iUnion₂ ρ fun i (_ : i ∈ s) ↦ A i
/-- Scalar multiplication distributes over `posGeomJoin`. -/
theorem smul_posGeomJoin (ρ : ℝ) (A B : Set V) :
    ρ • posGeomJoin A B = posGeomJoin (ρ • A) (ρ • B) := by
  ext x; simp only [Set.mem_smul_set, mem_posGeomJoin_iff]; constructor
  · rintro ⟨_, ⟨t, ht0, ht1, a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨t, ht0, ht1, ρ • a, ⟨a, ha, rfl⟩, ρ • b, ⟨b, hb, rfl⟩, by module⟩
  · rintro ⟨t, ht0, ht1, _, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨t • a + (1 - t) • b, ⟨t, ht0, ht1, a, ha, b, hb, rfl⟩, by module⟩
/-- Scalar multiplication distributes over `finsetPosGeomJoin`. -/
theorem smul_finsetPosGeomJoin {ι : Type*} (ρ : ℝ) (s : Finset ι) (A : ι → Set V) :
    ρ • finsetPosGeomJoin s A = finsetPosGeomJoin s (fun i ↦ ρ • A i) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · induction hs using Finset.Nonempty.cons_induction with
    | singleton _ => simp
    | cons i s hi hs ih =>
      rw [Finset.cons_eq_insert, finsetPosGeomJoin_insert_of_notMem hs hi,
        finsetPosGeomJoin_insert_of_notMem hs hi, smul_posGeomJoin, ih]
/-- Minkowski addition distributes over `posGeomJoin` up to `SameConvexHull`. -/
theorem posGeomJoin_add_sameConvexHull (A B C : Set V) :
    SameConvexHull (posGeomJoin A B + C) (posGeomJoin (A + C) (B + C)) := by
  rw [sameConvexHull_iff]
  refine Subset.antisymm (convexHull_mono fun z hz ↦ ?_) (convexHull_min (fun z hz ↦ ?_)
    (convex_convexHull ℝ _))
  · rcases Set.mem_add.mp hz with ⟨_, ⟨t, ht0, ht1, a, ha, b, hb, rfl⟩, c, hc, rfl⟩
    exact ⟨t, ht0, ht1, a + c, Set.add_mem_add ha hc, b + c, Set.add_mem_add hb hc, by module⟩
  · rcases hz with ⟨t, ht0, ht1, u₁, hu₁, u₂, hu₂, rfl⟩
    rcases Set.mem_add.mp hu₁ with ⟨a, ha, c₁, hc₁, rfl⟩
    rcases Set.mem_add.mp hu₂ with ⟨b, hb, c₂, hc₂, rfl⟩
    set p := t • a + (1 - t) • b; have hp : p ∈ posGeomJoin A B := ⟨t, ht0, ht1, a, ha, b, hb, rfl⟩
    rw [show t • (a + c₁) + (1 - t) • (b + c₂) = t • (p + c₁) + (1 - t) • (p + c₂) by
      simp only [p]; module]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Set.add_mem_add hp hc₁))
      (subset_convexHull ℝ _ (Set.add_mem_add hp hc₂))
      ht0.le (sub_nonneg.mpr ht1.le) (add_sub_cancel _ _)
/-- Minkowski addition distributes over `finsetPosGeomJoin` up to `SameConvexHull`. -/
theorem finsetPosGeomJoin_add_sameConvexHull {ι : Type*} (s : Finset ι) (A : ι → Set V)
    (C : Set V) :
    SameConvexHull (finsetPosGeomJoin s A + C) (finsetPosGeomJoin s (fun i ↦ A i + C)) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · induction hs using Finset.Nonempty.cons_induction with
    | singleton _ => simp
    | cons i s hi hs ih =>
      rw [Finset.cons_eq_insert, finsetPosGeomJoin_insert_of_notMem hs hi,
        finsetPosGeomJoin_insert_of_notMem hs hi]
      exact (posGeomJoin_add_sameConvexHull (A i) (finsetPosGeomJoin s A) C).trans
        ((SameConvexHull.refl (A i + C)).posGeomJoin ih)
/-- For convex `X` and `0 < ρ < 1`, `ρ • X + (1 - ρ) • A ⊆ X` iff `posGeomJoin X A ⊆ X`. -/
theorem subset_smul_add_iff_posGeomJoin {X A : Set V} (hX : Convex ℝ X) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : ρ • X + (1 - ρ) • A ⊆ X ↔ posGeomJoin X A ⊆ X := by
  constructor
  · rintro hsub _ ⟨t, ht0, ht1, x, hx, a, ha, rfl⟩
    have hseq : ∀ n : ℕ, (ρ ^ n) • x + (1 - ρ ^ n) • a ∈ X := fun n ↦ by
      induction n with
      | zero => simpa using hx
      | succ n ih =>
        have hstep := hsub (Set.add_mem_add (Set.smul_mem_smul_set ih) (Set.smul_mem_smul_set ha))
        rwa [show ρ • ((ρ ^ n) • x + (1 - ρ ^ n) • a) + (1 - ρ) • a =
          (ρ ^ (n + 1)) • x + (1 - ρ ^ (n + 1)) • a by rw [pow_succ']; module] at hstep
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ht0 hρ1
    have h1pow : 0 < 1 - ρ ^ n := sub_pos.mpr (hn.trans ht1)
    set u := (t - ρ ^ n) / (1 - ρ ^ n); set v := (1 - t) / (1 - ρ ^ n)
    have huv : u + v = 1 := by
      simp only [u, v, ← add_div]
      rw [show t - ρ ^ n + (1 - t) = 1 - ρ ^ n by ring, div_self h1pow.ne']
    have hcomb : u • x + v • ((ρ ^ n) • x + (1 - ρ ^ n) • a) = t • x + (1 - t) • a := by
      simp only [u, v, smul_add, smul_smul, div_mul_cancel₀ _ h1pow.ne', ← add_assoc, ← add_smul]
      congr 2; field_simp [h1pow.ne']; ring
    rw [← hcomb]
    exact hX hx (hseq n) (div_nonneg (sub_nonneg.mpr hn.le) h1pow.le)
      (div_nonneg (sub_nonneg.mpr ht1.le) h1pow.le) huv
  · intro hsub z hz; rcases Set.mem_add.mp hz with ⟨_, ⟨x, hx, rfl⟩, _, ⟨a, ha, rfl⟩, rfl⟩
    exact hsub ⟨ρ, hρ0, hρ1, x, hx, a, ha, rfl⟩
/-- For convex `X` and `0 < ρ < 1`, `posGeomJoin (ρ • X + (1 - ρ) • A) B ⊆ X` holds iff
`posGeomJoin (posGeomJoin X A) B ⊆ X`. -/
theorem subset_smul_add_posGeomJoin_iff {X A B : Set V} (hX : Convex ℝ X) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    posGeomJoin (ρ • X + (1 - ρ) • A) B ⊆ X ↔ posGeomJoin (posGeomJoin X A) B ⊆ X := by
  constructor
  · intro hsub; rw [← posGeomJoin_assoc]
    rintro _ ⟨u, hu0, hu1, x, hx, _, ⟨v, hv0, hv1, a, ha, b, hb, rfl⟩, rfl⟩
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1; have h1v : 0 < 1 - v := sub_pos.mpr hv1
    set D := v * ρ + (1 - ρ); have hD0 : 0 < D := by positivity
    set μ := v * ρ / D; have hμ0 : 0 < μ := by positivity
    have hμ1 : μ < 1 := (div_lt_one hD0).mpr (by linarith)
    have hμ_sub : μ • X + (1 - μ) • ({v • a + (1 - v) • b} : Set V) ⊆ X := fun z hz ↦ by
      rcases Set.mem_add.mp hz with ⟨_, ⟨y, hy, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
      rw [mem_singleton_iff] at hw; subst hw; set α := v / D
      have hD_eq : D = v + (1 - v) * (1 - ρ) := by simp only [D]; ring
      have hα1 : α < 1 := (div_lt_one hD0).mpr (by rw [hD_eq]; linarith [mul_pos h1v h1ρ])
      have h1α : 1 - α = (1 - v) * (1 - ρ) / D := by
        simp only [α, hD_eq]; field_simp [hD0.ne']; ring
      have h1μ : 1 - μ = (1 - ρ) / D := by simp only [μ, D]; field_simp [hD0.ne']; ring
      rw [show μ • y + (1 - μ) • (v • a + (1 - v) • b) =
          α • (ρ • y + (1 - ρ) • a) + (1 - α) • b by
        simp only [μ, α, h1μ, h1α, smul_add, smul_smul]
        rw [show v * ρ / D = v / D * ρ by ring, show (1 - ρ) / D * v = v / D * (1 - ρ) by ring,
          show (1 - ρ) / D * (1 - v) = (1 - v) * (1 - ρ) / D by ring]; abel]
      exact hsub ⟨α, by positivity, hα1, ρ • y + (1 - ρ) • a,
        Set.add_mem_add (Set.smul_mem_smul_set hy) (Set.smul_mem_smul_set ha), b, hb, rfl⟩
    exact (subset_smul_add_iff_posGeomJoin hX hμ0 hμ1).mp hμ_sub
      ⟨u, hu0, hu1, x, hx, v • a + (1 - v) • b, rfl, rfl⟩
  · intro hsub; refine (posGeomJoin_mono (fun z hz ↦ ?_) Subset.rfl).trans hsub
    rcases Set.mem_add.mp hz with ⟨_, ⟨x, hx, rfl⟩, _, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨ρ, hρ0, hρ1, x, hx, a, ha, rfl⟩
end SameConvexHull

/-! ### Formal Convex Linear Combinations, Monomials, Polynomials, and Systems -/

/-- Formal convex linear combinations `\mathrm{CL}(\Omega)` over finite variable and parameter
symbol alphabets `Ω_v` and `Ω_p`. -/
@[ext] structure FormalCL (Ω_v Ω_p : Type*) [Fintype Ω_v] [Fintype Ω_p] where
  /-- Nonnegative weight assigned to each symbol in `Ω_v ⊕ Ω_p`. -/
  coeff : Ω_v ⊕ Ω_p → ℝ
  /-- Every coefficient is nonnegative. -/
  coeff_nonneg : ∀ ω, 0 ≤ coeff ω
  /-- Coefficients across `Ω_v ⊕ Ω_p` sum to `1`. -/
  sum_coeff : ∑ ω, coeff ω = 1

namespace FormalCL
variable {Ω_v Ω_p : Type*} [Fintype Ω_v] [Fintype Ω_p]
theorem coeff_le_one (E : FormalCL Ω_v Ω_p) (ω : Ω_v ⊕ Ω_p) : E.coeff ω ≤ 1 :=
  E.sum_coeff ▸ Finset.single_le_sum (fun x _ ↦ E.coeff_nonneg x) (Finset.mem_univ ω)
/-- Basis formal convex combination `1 · v` associated to a variable `v : Ω_v`. -/
noncomputable def ofVar (v : Ω_v) : FormalCL Ω_v Ω_p where
  coeff ω := by classical exact if ω = .inl v then 1 else 0
  coeff_nonneg ω := by classical split_ifs <;> norm_num
  sum_coeff := by classical rw [Fintype.sum_eq_single (.inl v)] <;> simp +contextual
@[simp, grind =] theorem coeff_ofVar_inl_self (v : Ω_v) :
    (ofVar v : FormalCL Ω_v Ω_p).coeff (.inl v) = 1 := by unfold ofVar; dsimp only; simp
theorem coeff_ofVar_inl_of_ne {v w : Ω_v} (h : w ≠ v) :
    (ofVar v : FormalCL Ω_v Ω_p).coeff (.inl w) = 0 := by unfold ofVar; dsimp only; simp [h]
@[simp, grind =] theorem coeff_ofVar_inr (v : Ω_v) (p : Ω_p) :
    (ofVar v : FormalCL Ω_v Ω_p).coeff (.inr p) = 0 := by unfold ofVar; dsimp only; simp
@[simp, grind =] theorem coeff_ofVar_pos_iff {v : Ω_v} {ω : Ω_v ⊕ Ω_p} :
    0 < (ofVar v : FormalCL Ω_v Ω_p).coeff ω ↔ ω = .inl v := by
  unfold ofVar; dsimp only; split_ifs with h <;> simp [h]
/-- Basis formal convex combination `1 · p` associated to a parameter `p : Ω_p`. -/
noncomputable def ofParam (p : Ω_p) : FormalCL Ω_v Ω_p where
  coeff ω := by classical exact if ω = .inr p then 1 else 0
  coeff_nonneg ω := by classical split_ifs <;> norm_num
  sum_coeff := by classical rw [Fintype.sum_eq_single (.inr p)] <;> simp +contextual
@[simp, grind =] theorem coeff_ofParam_inr_self (p : Ω_p) :
    (ofParam p : FormalCL Ω_v Ω_p).coeff (.inr p) = 1 := by unfold ofParam; dsimp only; simp
theorem coeff_ofParam_inr_of_ne {p q : Ω_p} (h : q ≠ p) :
    (ofParam p : FormalCL Ω_v Ω_p).coeff (.inr q) = 0 := by unfold ofParam; dsimp only; simp [h]
@[simp, grind =] theorem coeff_ofParam_inl (p : Ω_p) (v : Ω_v) :
    (ofParam p : FormalCL Ω_v Ω_p).coeff (.inl v) = 0 := by unfold ofParam; dsimp only; simp
@[simp, grind =] theorem coeff_ofParam_pos_iff {p : Ω_p} {ω : Ω_v ⊕ Ω_p} :
    0 < (ofParam p : FormalCL Ω_v Ω_p).coeff ω ↔ ω = .inr p := by
  unfold ofParam; dsimp only; split_ifs with h <;> simp [h]
/-- Convex combination `ρ · E₁ + (1 - ρ) · E₂` of two formal convex combinations. -/
def convexComb (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (E₁ E₂ : FormalCL Ω_v Ω_p) :
    FormalCL Ω_v Ω_p where
  coeff ω := ρ * E₁.coeff ω + (1 - ρ) * E₂.coeff ω
  coeff_nonneg ω := add_nonneg (mul_nonneg hρ0 (E₁.coeff_nonneg ω))
    (mul_nonneg (sub_nonneg.mpr hρ1) (E₂.coeff_nonneg ω))
  sum_coeff := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, E₁.sum_coeff, E₂.sum_coeff]; ring
@[simp, grind =] theorem coeff_convexComb (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (E₁ E₂ : FormalCL Ω_v Ω_p) (ω : Ω_v ⊕ Ω_p) :
    (convexComb ρ hρ0 hρ1 E₁ E₂).coeff ω = ρ * E₁.coeff ω + (1 - ρ) * E₂.coeff ω := by rfl
/-- Pushforward of variable symbols along `f : Ω_v' → Ω_v`, summing weights over fibers. -/
noncomputable def liftVars {Ω_v' : Type*} [Fintype Ω_v'] (f : Ω_v' → Ω_v)
    (E : FormalCL Ω_v' Ω_p) : FormalCL Ω_v Ω_p where
  coeff
    | .inl v => by classical exact ∑ v' ∈ Finset.univ.filter (fun v' ↦ f v' = v), E.coeff (.inl v')
    | .inr p => E.coeff (.inr p)
  coeff_nonneg
    | .inl _ => by classical exact Finset.sum_nonneg fun v' _ ↦ E.coeff_nonneg (.inl v')
    | .inr p => E.coeff_nonneg (.inr p)
  sum_coeff := by
    classical
    rw [Fintype.sum_sum_type, Finset.sum_fiberwise Finset.univ f (fun v' ↦ E.coeff (.inl v')),
      ← Fintype.sum_sum_type, E.sum_coeff]
@[simp, grind =] theorem coeff_liftVars_inr {Ω_v' : Type*} [Fintype Ω_v'] (f : Ω_v' → Ω_v)
    (E : FormalCL Ω_v' Ω_p) (p : Ω_p) :
    (E.liftVars f).coeff (.inr p) = E.coeff (.inr p) := by rfl
theorem coeff_liftVars_inl_apply_of_injective {Ω_v' : Type*} [Fintype Ω_v'] {f : Ω_v' → Ω_v}
    (hf : Function.Injective f) (E : FormalCL Ω_v' Ω_p) (v' : Ω_v') :
    (E.liftVars f).coeff (.inl (f v')) = E.coeff (.inl v') := by
  classical
  change ∑ w ∈ Finset.univ.filter (fun w ↦ f w = f v'), E.coeff (.inl w) = E.coeff (.inl v')
  have hflt : Finset.univ.filter (fun w ↦ f w = f v') = {v'} := by ext w; simp [hf.eq_iff]
  rw [hflt, Finset.sum_singleton]
theorem coeff_liftVars_inl_of_notMem_range {Ω_v' : Type*} [Fintype Ω_v'] {f : Ω_v' → Ω_v}
    {v : Ω_v} (hv : v ∉ Set.range f) (E : FormalCL Ω_v' Ω_p) :
    (E.liftVars f).coeff (.inl v) = 0 := by
  classical
  change ∑ w ∈ Finset.univ.filter (fun w ↦ f w = v), E.coeff (.inl w) = 0
  exact Finset.sum_eq_zero fun w hw ↦ (hv ⟨w, (Finset.mem_filter.mp hw).2⟩).elim
@[simp, grind =] theorem coeff_liftVars_empty_inl (E : FormalCL Empty Ω_p) (v : Ω_v) :
    (E.liftVars Empty.elim).coeff (.inl v) = 0 :=
  coeff_liftVars_inl_of_notMem_range (by rintro ⟨x, _⟩; exact x.elim) E
theorem liftVars_injective {Ω_v' : Type*} [Fintype Ω_v'] {f : Ω_v' → Ω_v}
    (hf : Function.Injective f) :
    Function.Injective (liftVars f : FormalCL Ω_v' Ω_p → FormalCL Ω_v Ω_p) := by
  intro E₁ E₂ h; ext (v' | p)
  · simpa [coeff_liftVars_inl_apply_of_injective hf] using
      congrArg (fun E ↦ E.coeff (.inl (f v'))) h
  · simpa using congrArg (fun E ↦ E.coeff (.inr p)) h
end FormalCL

/-- Formal set monomial in `\mathbb{M}[\Omega]`, represented by its nonempty finite support. -/
@[ext] structure SetMonomial (Ω_v Ω_p : Type*) [Fintype Ω_v] [Fintype Ω_p] where
  /-- Nonempty finite support `\mathrm{supp}(M) \subseteq \mathrm{CL}(\Omega)`. -/
  supp : Finset (FormalCL Ω_v Ω_p)
  /-- Every monomial has nonempty support. -/
  supp_nonempty : supp.Nonempty

namespace SetMonomial
variable {Ω_v Ω_p : Type*} [Fintype Ω_v] [Fintype Ω_p]
/-- Degree `\deg(M) = |\mathrm{supp}(M)|` of a formal set monomial. -/
def deg (M : SetMonomial Ω_v Ω_p) : ℕ := M.supp.card
theorem deg_def (M : SetMonomial Ω_v Ω_p) : M.deg = M.supp.card := by rfl
theorem deg_pos (M : SetMonomial Ω_v Ω_p) : 0 < M.deg := M.supp_nonempty.card_pos
/-- Degree-one monomial consisting of a single factor `E`. -/
def single (E : FormalCL Ω_v Ω_p) : SetMonomial Ω_v Ω_p := ⟨{E}, Finset.singleton_nonempty E⟩
theorem single_def (E : FormalCL Ω_v Ω_p) : single E = ⟨{E}, Finset.singleton_nonempty E⟩ := by rfl
@[simp, grind =] theorem supp_single (E : FormalCL Ω_v Ω_p) : (single E).supp = {E} := by rfl
@[simp, grind =] theorem deg_single (E : FormalCL Ω_v Ω_p) : (single E).deg = 1 :=
  Finset.card_singleton E
/-- Idempotent commutative multiplication `M₁ \mathring{\star} M₂` of formal monomials. -/
noncomputable def mul (M₁ M₂ : SetMonomial Ω_v Ω_p) : SetMonomial Ω_v Ω_p := by
  classical exact ⟨M₁.supp ∪ M₂.supp, M₁.supp_nonempty.mono Finset.subset_union_left⟩
@[simp, grind =] theorem mem_supp_mul {M₁ M₂ : SetMonomial Ω_v Ω_p} {E : FormalCL Ω_v Ω_p} :
    E ∈ (M₁.mul M₂).supp ↔ E ∈ M₁.supp ∨ E ∈ M₂.supp := by
  classical change E ∈ M₁.supp ∪ M₂.supp ↔ _; exact Finset.mem_union
theorem mul_assoc (M₁ M₂ M₃ : SetMonomial Ω_v Ω_p) :
    (M₁.mul M₂).mul M₃ = M₁.mul (M₂.mul M₃) := by ext E; simp [or_assoc]
theorem mul_comm (M₁ M₂ : SetMonomial Ω_v Ω_p) : M₁.mul M₂ = M₂.mul M₁ := by ext E; simp [or_comm]
@[simp, grind =] theorem mul_self (M : SetMonomial Ω_v Ω_p) : M.mul M = M := by ext E; simp
/-- Finite product of formal monomials over a nonempty `Finset`. -/
noncomputable def finsetMul {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → SetMonomial Ω_v Ω_p) : SetMonomial Ω_v Ω_p := by
  classical
  refine ⟨s.biUnion (fun i ↦ (f i).supp), ?_⟩
  rcases hs with ⟨i, hi⟩; rcases (f i).supp_nonempty with ⟨E, hE⟩
  exact ⟨E, Finset.mem_biUnion.mpr ⟨i, hi, hE⟩⟩
@[simp, grind =] theorem mem_supp_finsetMul {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → SetMonomial Ω_v Ω_p} {E : FormalCL Ω_v Ω_p} :
    E ∈ (finsetMul s hs f).supp ↔ ∃ i ∈ s, E ∈ (f i).supp := by
  classical change E ∈ s.biUnion (fun i ↦ (f i).supp) ↔ _; exact Finset.mem_biUnion
@[simp] theorem finsetMul_singleton {ι : Type*} (i : ι) (f : ι → SetMonomial Ω_v Ω_p) :
    finsetMul {i} (Finset.singleton_nonempty i) f = f i := by ext E; simp
theorem finsetMul_supp_single (M : SetMonomial Ω_v Ω_p) :
    finsetMul M.supp M.supp_nonempty single = M := by ext E; simp
/-- Variable pushforward of a formal monomial along `f : Ω_v' → Ω_v`. -/
noncomputable def liftVars {Ω_v' : Type*} [Fintype Ω_v'] (f : Ω_v' → Ω_v)
    (M : SetMonomial Ω_v' Ω_p) : SetMonomial Ω_v Ω_p := by
  classical exact ⟨M.supp.image (FormalCL.liftVars f), M.supp_nonempty.image _⟩
@[simp, grind =] theorem mem_supp_liftVars {Ω_v' : Type*} [Fintype Ω_v'] {f : Ω_v' → Ω_v}
    {M : SetMonomial Ω_v' Ω_p} {E : FormalCL Ω_v Ω_p} :
    E ∈ (M.liftVars f).supp ↔ ∃ E' ∈ M.supp, E'.liftVars f = E := by
  classical change E ∈ M.supp.image (FormalCL.liftVars f) ↔ _; exact Finset.mem_image
@[simp] theorem liftVars_single {Ω_v' : Type*} [Fintype Ω_v'] (f : Ω_v' → Ω_v)
    (E : FormalCL Ω_v' Ω_p) : (single E).liftVars f = single (E.liftVars f) := by
  ext F; simp [eq_comm]
@[simp] theorem liftVars_mul {Ω_v' : Type*} [Fintype Ω_v'] (f : Ω_v' → Ω_v)
    (M₁ M₂ : SetMonomial Ω_v' Ω_p) :
    (M₁.mul M₂).liftVars f = (M₁.liftVars f).mul (M₂.liftVars f) := by
  ext F; simp [or_and_right, exists_or]
end SetMonomial

/-- Formal set polynomial in `\mathbb{P}[\Omega]`, represented by its finite set of monomials. -/
@[ext] structure SetPoly (Ω_v Ω_p : Type*) [Fintype Ω_v] [Fintype Ω_p] where
  /-- Finite set `\mathrm{mono}(\varphi)` of constituent monomials. -/
  mono : Finset (SetMonomial Ω_v Ω_p)

namespace SetPoly
variable {Ω_v Ω_p : Type*} [Fintype Ω_v] [Fintype Ω_p]
/-- The zero polynomial `\mathbb{0}` with empty monomial set. -/
instance : Zero (SetPoly Ω_v Ω_p) := ⟨⟨∅⟩⟩
@[simp, grind =] theorem mono_zero : (0 : SetPoly Ω_v Ω_p).mono = ∅ := rfl
/-- Polynomial consisting of a single monomial `M`. -/
def ofMonomial (M : SetMonomial Ω_v Ω_p) : SetPoly Ω_v Ω_p := ⟨{M}⟩
theorem ofMonomial_def (M : SetMonomial Ω_v Ω_p) : ofMonomial M = ⟨{M}⟩ := by rfl
@[simp, grind =] theorem mono_ofMonomial (M : SetMonomial Ω_v Ω_p) :
    (ofMonomial M).mono = {M} := by rfl
/-- Degree-one single-term polynomial associated to `E ∈ FormalCL Ω_v Ω_p`. -/
def ofCL (E : FormalCL Ω_v Ω_p) : SetPoly Ω_v Ω_p := ofMonomial (SetMonomial.single E)
theorem ofCL_def (E : FormalCL Ω_v Ω_p) : ofCL E = ofMonomial (SetMonomial.single E) := by rfl
@[simp, grind =] theorem mono_ofCL (E : FormalCL Ω_v Ω_p) :
    (ofCL E).mono = {SetMonomial.single E} := by rfl
/-- Idempotent commutative formal union `\varphi_1 \oplus \varphi_2` of set polynomials. -/
noncomputable def cplus (φ₁ φ₂ : SetPoly Ω_v Ω_p) : SetPoly Ω_v Ω_p := by
  classical exact ⟨φ₁.mono ∪ φ₂.mono⟩
@[simp, grind =] theorem mem_mono_cplus {φ₁ φ₂ : SetPoly Ω_v Ω_p} {M : SetMonomial Ω_v Ω_p} :
    M ∈ (φ₁.cplus φ₂).mono ↔ M ∈ φ₁.mono ∨ M ∈ φ₂.mono := by
  classical change M ∈ φ₁.mono ∪ φ₂.mono ↔ _; exact Finset.mem_union
@[simp] theorem zero_cplus (φ : SetPoly Ω_v Ω_p) : (0 : SetPoly Ω_v Ω_p).cplus φ = φ := by
  ext M; simp
@[simp] theorem cplus_zero (φ : SetPoly Ω_v Ω_p) : φ.cplus 0 = φ := by ext M; simp
theorem cplus_assoc (φ₁ φ₂ φ₃ : SetPoly Ω_v Ω_p) :
    (φ₁.cplus φ₂).cplus φ₃ = φ₁.cplus (φ₂.cplus φ₃) := by ext M; simp [or_assoc]
theorem cplus_comm (φ₁ φ₂ : SetPoly Ω_v Ω_p) : φ₁.cplus φ₂ = φ₂.cplus φ₁ := by ext M; simp [or_comm]
@[simp, grind =] theorem cplus_self (φ : SetPoly Ω_v Ω_p) : φ.cplus φ = φ := by ext M; simp
/-- Finite formal sum `\bigoplus_{i \in s} f(i)` of set polynomials. -/
noncomputable def finsetCplus {ι : Type*} (s : Finset ι) (f : ι → SetPoly Ω_v Ω_p) :
    SetPoly Ω_v Ω_p := by classical exact ⟨s.biUnion (fun i ↦ (f i).mono)⟩
@[simp, grind =] theorem mem_mono_finsetCplus {ι : Type*} {s : Finset ι}
    {f : ι → SetPoly Ω_v Ω_p} {M : SetMonomial Ω_v Ω_p} :
    M ∈ (finsetCplus s f).mono ↔ ∃ i ∈ s, M ∈ (f i).mono := by
  classical change M ∈ s.biUnion (fun i ↦ (f i).mono) ↔ _; exact Finset.mem_biUnion
@[simp] theorem finsetCplus_empty {ι : Type*} (f : ι → SetPoly Ω_v Ω_p) :
    finsetCplus (∅ : Finset ι) f = 0 := by ext M; simp
@[simp] theorem finsetCplus_singleton {ι : Type*} (i : ι) (f : ι → SetPoly Ω_v Ω_p) :
    finsetCplus {i} f = f i := by ext M; simp
/-- Canonical decomposition of any formal set polynomial into its monomials and linear factors. -/
theorem canonical_decomposition (φ : SetPoly Ω_v Ω_p) : finsetCplus φ.mono
      (fun M ↦ ofMonomial (SetMonomial.finsetMul M.supp M.supp_nonempty SetMonomial.single)) =
      φ := by ext M; simp [SetMonomial.finsetMul_supp_single]
/-- Variable pushforward of a formal set polynomial along `f : Ω_v' → Ω_v`. -/
noncomputable def liftVars {Ω_v' : Type*} [Fintype Ω_v'] (f : Ω_v' → Ω_v)
    (φ : SetPoly Ω_v' Ω_p) : SetPoly Ω_v Ω_p := by
  classical exact ⟨φ.mono.image (SetMonomial.liftVars f)⟩
@[simp, grind =] theorem mem_mono_liftVars {Ω_v' : Type*} [Fintype Ω_v'] {f : Ω_v' → Ω_v}
    {φ : SetPoly Ω_v' Ω_p} {M : SetMonomial Ω_v Ω_p} :
    M ∈ (φ.liftVars f).mono ↔ ∃ M' ∈ φ.mono, M'.liftVars f = M := by
  classical change M ∈ φ.mono.image (SetMonomial.liftVars f) ↔ _; exact Finset.mem_image
@[simp] theorem liftVars_zero {Ω_v' : Type*} [Fintype Ω_v'] (f : Ω_v' → Ω_v) :
    (0 : SetPoly Ω_v' Ω_p).liftVars f = 0 := by ext M; simp
@[simp] theorem liftVars_ofMonomial {Ω_v' : Type*} [Fintype Ω_v'] (f : Ω_v' → Ω_v)
    (M : SetMonomial Ω_v' Ω_p) : (ofMonomial M).liftVars f = ofMonomial (M.liftVars f) := by
  ext N; simp [eq_comm]
@[simp] theorem liftVars_ofCL {Ω_v' : Type*} [Fintype Ω_v'] (f : Ω_v' → Ω_v)
    (E : FormalCL Ω_v' Ω_p) : (ofCL E).liftVars f = ofCL (E.liftVars f) := by ext N; simp [ofCL_def]
@[simp] theorem liftVars_cplus {Ω_v' : Type*} [Fintype Ω_v'] (f : Ω_v' → Ω_v)
    (φ₁ φ₂ : SetPoly Ω_v' Ω_p) :
    (φ₁.cplus φ₂).liftVars f = (φ₁.liftVars f).cplus (φ₂.liftVars f) := by
  ext N; simp [or_and_right, exists_or]
@[simp] theorem liftVars_finsetCplus {Ω_v' ι : Type*} [Fintype Ω_v'] (f : Ω_v' → Ω_v)
    (s : Finset ι) (g : ι → SetPoly Ω_v' Ω_p) :
    (finsetCplus s g).liftVars f = finsetCplus s (fun i ↦ (g i).liftVars f) := by
  ext N; simp only [mem_mono_liftVars, mem_mono_finsetCplus]
  exact ⟨fun ⟨M', ⟨i, hi, hM'⟩, hEq⟩ ↦ ⟨i, hi, M', hM', hEq⟩,
    fun ⟨i, hi, M', hM', hEq⟩ ↦ ⟨M', ⟨i, hi, hM'⟩, hEq⟩⟩
end SetPoly

/-- System of set inequalities `(X_v \supseteq \varphi_v)_{v \in \Omega_v}` over `(Ω_v, Ω_p)`. -/
abbrev IneqSystem (Ω_v Ω_p : Type*) [Fintype Ω_v] [Fintype Ω_p] : Type _ := Ω_v → SetPoly Ω_v Ω_p

/-! ### Complete Lattice of Convex Subsets and Evaluation Map -/

/-- The type `\mathrm{Conv}(V)` of convex subsets of a real vector space `V`. -/
@[ext] structure ConvexSubset (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The underlying subset of `V`. -/
  carrier : Set V
  /-- Proof that `carrier` is convex over `ℝ`. -/
  convex' : Convex ℝ carrier

namespace ConvexSubset
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
/-- Set membership and coercion to `Set V` for convex subsets. -/
instance : SetLike (ConvexSubset V) V where
  coe := ConvexSubset.carrier
  coe_injective A B h := by cases A; cases B; congr
theorem convex (C : ConvexSubset V) : Convex ℝ (C : Set V) := C.convex'
@[simp, grind =] theorem coe_mk (S : Set V) (hS : Convex ℝ S) :
    ((⟨S, hS⟩ : ConvexSubset V) : Set V) = S := rfl
@[simp, grind =] theorem mem_mk {S : Set V} {hS : Convex ℝ S} {x : V} :
    x ∈ (⟨S, hS⟩ : ConvexSubset V) ↔ x ∈ S := Iff.rfl
/-- Convex hull of an arbitrary subset `S ⊆ V` bundled as a `ConvexSubset V`. -/
@[expose] def ofHull (S : Set V) : ConvexSubset V := ⟨convexHull ℝ S, convex_convexHull ℝ S⟩
theorem ofHull_def (S : Set V) : ofHull S = ⟨convexHull ℝ S, convex_convexHull ℝ S⟩ := rfl
@[simp, grind =] theorem coe_ofHull (S : Set V) :
    ((ofHull S : ConvexSubset V) : Set V) = convexHull ℝ S := rfl
/-- Complete lattice on `ConvexSubset V` ordered by inclusion, with intersection as `sInf` and
convex hull of the union as `sSup`. -/
instance : CompleteLattice (ConvexSubset V) where
  le A B := (A : Set V) ⊆ (B : Set V)
  lt A B := (A : Set V) ⊂ (B : Set V)
  le_refl _ := Subset.rfl
  le_trans _ _ _ := Subset.trans
  lt_iff_le_not_ge _ _ := ssubset_iff_subset_not_subset
  le_antisymm _ _ h₁ h₂ := SetLike.coe_injective (Subset.antisymm h₁ h₂)
  sup A B := ofHull ((A : Set V) ∪ (B : Set V))
  le_sup_left _ _ := subset_union_left.trans (subset_convexHull ℝ _)
  le_sup_right _ _ := subset_union_right.trans (subset_convexHull ℝ _)
  sup_le _ _ C hAC hBC := convexHull_min (union_subset hAC hBC) C.convex'
  inf A B := ⟨(A : Set V) ∩ (B : Set V), A.convex'.inter B.convex'⟩
  inf_le_left _ _ := inter_subset_left
  inf_le_right _ _ := inter_subset_right
  le_inf _ _ _ := subset_inter
  sSup S := ofHull (⋃ A ∈ S, (A : Set V))
  isLUB_sSup _ := ⟨fun _ hA ↦ (subset_biUnion_of_mem hA).trans (subset_convexHull ℝ _),
    fun B hB ↦ convexHull_min (iUnion₂_subset hB) B.convex'⟩
  sInf S := ⟨⋂ A ∈ S, (A : Set V), convex_iInter₂ fun A _ ↦ A.convex'⟩
  isGLB_sInf _ := ⟨fun _ hA ↦ biInter_subset_of_mem hA, fun _ hB ↦ subset_iInter₂ hB⟩
  top := ⟨univ, convex_univ⟩
  le_top _ := subset_univ _
  bot := ⟨∅, convex_empty⟩
  bot_le _ := empty_subset _
@[simp, grind =] theorem le_iff_subset {A B : ConvexSubset V} :
    A ≤ B ↔ (A : Set V) ⊆ (B : Set V) := Iff.rfl
@[simp, grind =] theorem coe_bot : ((⊥ : ConvexSubset V) : Set V) = ∅ := rfl
@[simp, grind =] theorem coe_top : ((⊤ : ConvexSubset V) : Set V) = univ := rfl
@[simp, grind =] theorem coe_inf (A B : ConvexSubset V) :
    ((A ⊓ B : ConvexSubset V) : Set V) = (A : Set V) ∩ (B : Set V) := rfl
@[simp, grind =] theorem coe_sup (A B : ConvexSubset V) :
    ((A ⊔ B : ConvexSubset V) : Set V) = convexHull ℝ ((A : Set V) ∪ (B : Set V)) := rfl
@[simp, grind =] theorem coe_sInf (S : Set (ConvexSubset V)) :
    ((sInf S : ConvexSubset V) : Set V) = ⋂ A ∈ S, (A : Set V) := rfl
@[simp, grind =] theorem coe_iInf {ι : Type*} (f : ι → ConvexSubset V) :
    ((⨅ i, f i : ConvexSubset V) : Set V) = ⋂ i, (f i : Set V) := by simp [iInf]
@[simp, grind =] theorem coe_sSup (S : Set (ConvexSubset V)) :
    ((sSup S : ConvexSubset V) : Set V) = convexHull ℝ (⋃ A ∈ S, (A : Set V)) := rfl
@[simp, grind =] theorem coe_iSup {ι : Type*} (f : ι → ConvexSubset V) :
    ((⨆ i, f i : ConvexSubset V) : Set V) = convexHull ℝ (⋃ i, (f i : Set V)) := by simp [iSup]
end ConvexSubset

section Eval
variable {V Ω_v Ω_p : Type*} [AddCommGroup V] [Module ℝ V] [Fintype Ω_v] [Fintype Ω_p]
/-- Evaluation of `E : FormalCL Ω_v Ω_p` under set assignments `X` and `P`, summing strictly
positive-coefficient terms via Minkowski addition. -/
noncomputable def evalCL (E : FormalCL Ω_v Ω_p) (X : Ω_v → Set V) (P : Ω_p → Set V) : Set V := by
  classical
  exact (∑ v ∈ Finset.univ.filter (fun v ↦ 0 < E.coeff (.inl v)), E.coeff (.inl v) • X v) +
    (∑ p ∈ Finset.univ.filter (fun p ↦ 0 < E.coeff (.inr p)), E.coeff (.inr p) • P p)
theorem evalCL_def {E : FormalCL Ω_v Ω_p} [DecidablePred (fun v : Ω_v ↦ 0 < E.coeff (.inl v))]
    [DecidablePred (fun p : Ω_p ↦ 0 < E.coeff (.inr p))] (X : Ω_v → Set V) (P : Ω_p → Set V) :
    evalCL E X P =
      (∑ v ∈ Finset.univ.filter (fun v ↦ 0 < E.coeff (.inl v)), E.coeff (.inl v) • X v) +
        (∑ p ∈ Finset.univ.filter (fun p ↦ 0 < E.coeff (.inr p)), E.coeff (.inr p) • P p) := by
  unfold evalCL; congr 2 <;> apply Finset.filter_congr_decidable
@[simp, grind =] theorem evalCL_ofVar (v : Ω_v) (X : Ω_v → Set V) (P : Ω_p → Set V) :
    evalCL (FormalCL.ofVar v : FormalCL Ω_v Ω_p) X P = X v := by
  classical rw [evalCL_def, show Finset.univ.filter
      (fun w : Ω_v ↦ 0 < (FormalCL.ofVar v : FormalCL Ω_v Ω_p).coeff (.inl w)) = {v} by ext; simp,
    show Finset.univ.filter
      (fun p : Ω_p ↦ 0 < (FormalCL.ofVar v : FormalCL Ω_v Ω_p).coeff (.inr p)) = ∅ by ext; simp,
    Finset.sum_singleton, FormalCL.coeff_ofVar_inl_self, one_smul, Finset.sum_empty, add_zero]
@[simp, grind =] theorem evalCL_ofParam (p : Ω_p) (X : Ω_v → Set V) (P : Ω_p → Set V) :
    evalCL (FormalCL.ofParam p : FormalCL Ω_v Ω_p) X P = P p := by
  classical rw [evalCL_def, show Finset.univ.filter
      (fun v : Ω_v ↦ 0 < (FormalCL.ofParam p : FormalCL Ω_v Ω_p).coeff (.inl v)) = ∅ by ext; simp,
    show Finset.univ.filter
      (fun q : Ω_p ↦ 0 < (FormalCL.ofParam p : FormalCL Ω_v Ω_p).coeff (.inr q)) = {p} by ext; simp,
    Finset.sum_empty, zero_add, Finset.sum_singleton, FormalCL.coeff_ofParam_inr_self, one_smul]
private lemma smul_set_add_distrib (ρ : ℝ) (A B : Set V) : ρ • (A + B) = ρ • A + ρ • B := by
  ext x; simp only [Set.mem_smul_set, Set.mem_add]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨ρ • a, ⟨a, ha, rfl⟩, ρ • b, ⟨b, hb, rfl⟩, (smul_add ρ a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, smul_add ρ a b⟩
private lemma smul_set_finset_sum {ι : Type*} (ρ : ℝ) (s : Finset ι) (f : ι → Set V) :
    ρ • (∑ i ∈ s, f i) = ∑ i ∈ s, ρ • f i := by
  classical induction s using Finset.induction_on with
  | empty => change ρ • ({0} : Set V) = {0}; simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, smul_set_add_distrib, ih]
private lemma sum_filter_convexComb_eq {α : Type*} [Fintype α] {c₁ c₂ : α → ℝ}
    (hc₁ : ∀ a, 0 ≤ c₁ a) (hc₂ : ∀ a, 0 ≤ c₂ a) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    [DecidablePred (fun a ↦ 0 < ρ * c₁ a + (1 - ρ) * c₂ a)]
    [DecidablePred (fun a ↦ 0 < c₁ a)] [DecidablePred (fun a ↦ 0 < c₂ a)] (f : α → Set V)
    (hinter : ∀ a, 0 < c₁ a → 0 < c₂ a →
      (ρ * c₁ a + (1 - ρ) * c₂ a) • f a = (ρ * c₁ a) • f a + ((1 - ρ) * c₂ a) • f a) :
    (∑ a ∈ Finset.univ.filter (fun a ↦ 0 < ρ * c₁ a + (1 - ρ) * c₂ a),
      (ρ * c₁ a + (1 - ρ) * c₂ a) • f a) =
      ρ • (∑ a ∈ Finset.univ.filter (fun a ↦ 0 < c₁ a), c₁ a • f a) +
        (1 - ρ) • (∑ a ∈ Finset.univ.filter (fun a ↦ 0 < c₂ a), c₂ a • f a) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hsmul0 : ∀ r : ℝ, r • (0 : Set V) = 0 := fun r ↦ by change r • ({0} : Set V) = {0}; simp
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, smul_set_finset_sum,
    smul_set_finset_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rcases (hc₁ a).eq_or_lt with h1 | h1 <;> rcases (hc₂ a).eq_or_lt with h2 | h2
  · simp [← h1, ← h2, hsmul0]
  · have hpos : 0 < (1 - ρ) * c₂ a := by positivity
    simp [← h1, h2, hpos, hsmul0, smul_smul]
  · have hpos : 0 < ρ * c₁ a := by positivity
    simp [h1, ← h2, hpos, hsmul0, smul_smul]
  · have hpos : 0 < ρ * c₁ a + (1 - ρ) * c₂ a := by positivity
    simp [h1, h2, hpos, smul_smul, hinter a h1 h2]
/-- Evaluation of `ρ · E₁ + (1 - ρ) · E₂` (`0 < ρ < 1`) when `X` and `P` take convex values. -/
@[simp] theorem evalCL_convexComb {ρ : ℝ} {hρ0 : 0 ≤ ρ} {hρ1 : ρ ≤ 1}
    (hρ0' : 0 < ρ) (hρ1' : ρ < 1) (E₁ E₂ : FormalCL Ω_v Ω_p) {X : Ω_v → Set V} {P : Ω_p → Set V}
    (hX : ∀ v, Convex ℝ (X v)) (hP : ∀ p, Convex ℝ (P p)) :
    evalCL (FormalCL.convexComb ρ hρ0 hρ1 E₁ E₂) X P =
      ρ • evalCL E₁ X P + (1 - ρ) • evalCL E₂ X P := by
  classical
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  rw [evalCL_def, evalCL_def, evalCL_def, smul_set_add_distrib, smul_set_add_distrib]
  simp only [FormalCL.coeff_convexComb]
  rw [sum_filter_convexComb_eq (fun v ↦ E₁.coeff_nonneg (.inl v))
      (fun v ↦ E₂.coeff_nonneg (.inl v)) hρ0' hρ1' X
      (fun v _ _ ↦ (hX v).add_smul (mul_nonneg hρ0 (E₁.coeff_nonneg _))
        (mul_nonneg h1ρ (E₂.coeff_nonneg _))),
    sum_filter_convexComb_eq (fun p ↦ E₁.coeff_nonneg (.inr p))
      (fun p ↦ E₂.coeff_nonneg (.inr p)) hρ0' hρ1' P
      (fun p _ _ ↦ (hP p).add_smul (mul_nonneg hρ0 (E₁.coeff_nonneg _))
        (mul_nonneg h1ρ (E₂.coeff_nonneg _)))]; abel
/-- Evaluation of `ρ · E₁ + (1 - ρ) · E₂` (`0 < ρ < 1`) with disjoint coefficient supports splits
exactly for arbitrary `X` and `P`. -/
theorem evalCL_convexComb_of_disjoint {ρ : ℝ} {hρ0 : 0 ≤ ρ} {hρ1 : ρ ≤ 1}
    (hρ0' : 0 < ρ) (hρ1' : ρ < 1) {E₁ E₂ : FormalCL Ω_v Ω_p}
    (hdisj : ∀ ω, E₁.coeff ω = 0 ∨ E₂.coeff ω = 0) (X : Ω_v → Set V) (P : Ω_p → Set V) :
    evalCL (FormalCL.convexComb ρ hρ0 hρ1 E₁ E₂) X P =
      ρ • evalCL E₁ X P + (1 - ρ) • evalCL E₂ X P := by
  classical rw [evalCL_def, evalCL_def, evalCL_def, smul_set_add_distrib, smul_set_add_distrib]
  simp only [FormalCL.coeff_convexComb]
  rw [sum_filter_convexComb_eq (fun v ↦ E₁.coeff_nonneg (.inl v))
      (fun v ↦ E₂.coeff_nonneg (.inl v)) hρ0' hρ1' X
      (fun v h1 h2 ↦ by rcases hdisj (.inl v) with h | h <;> linarith),
    sum_filter_convexComb_eq (fun p ↦ E₁.coeff_nonneg (.inr p))
      (fun p ↦ E₂.coeff_nonneg (.inr p)) hρ0' hρ1' P
      (fun p h1 h2 ↦ by rcases hdisj (.inr p) with h | h <;> linarith)]; abel
/-- For arbitrary `X` and `P` and `0 < ρ < 1`, evaluating `ρ · E₁ + (1 - ρ) · E₂` is convex-hull
equivalent to `ρ • evalCL E₁ X P + (1 - ρ) • evalCL E₂ X P`. -/
theorem evalCL_convexComb_sameConvexHull {ρ : ℝ} {hρ0 : 0 ≤ ρ} {hρ1 : ρ ≤ 1}
    (hρ0' : 0 < ρ) (hρ1' : ρ < 1) (E₁ E₂ : FormalCL Ω_v Ω_p)
    (X : Ω_v → Set V) (P : Ω_p → Set V) :
    SameConvexHull (evalCL (FormalCL.convexComb ρ hρ0 hρ1 E₁ E₂) X P)
      (ρ • evalCL E₁ X P + (1 - ρ) • evalCL E₂ X P) := by
  classical
  have hconv : ∀ E : FormalCL Ω_v Ω_p,
      convexHull ℝ (evalCL E X P) =
        evalCL E (fun v ↦ convexHull ℝ (X v)) (fun p ↦ convexHull ℝ (P p)) := fun E ↦ by
    rw [evalCL_def, evalCL_def, convexHull_add, convexHull_sum, convexHull_sum]
    simp_rw [convexHull_smul]
  rw [sameConvexHull_iff, hconv, convexHull_add, convexHull_smul, convexHull_smul, hconv, hconv,
    evalCL_convexComb hρ0' hρ1' E₁ E₂ (fun v ↦ convex_convexHull ℝ (X v))
      (fun p ↦ convex_convexHull ℝ (P p))]
/-- Evaluating `E.liftVars f` along injective `f` equals evaluating `E` against `X ∘ f`. -/
@[simp] theorem evalCL_liftVars {Ω_v' : Type*} [Fintype Ω_v'] {f : Ω_v' → Ω_v}
    (hf : Function.Injective f) (E : FormalCL Ω_v' Ω_p) (X : Ω_v → Set V) (P : Ω_p → Set V) :
    evalCL (E.liftVars f) X P = evalCL E (X ∘ f) P := by
  classical rw [evalCL_def, evalCL_def]; congr 1
  have hflt : Finset.univ.filter (fun v : Ω_v ↦ 0 < (E.liftVars f).coeff (.inl v)) =
      (Finset.univ.filter (fun v' : Ω_v' ↦ 0 < E.coeff (.inl v'))).map ⟨f, hf⟩ := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    refine ⟨fun hpos ↦ ?_, ?_⟩
    · by_cases hv : v ∈ Set.range f
      · rcases hv with ⟨v', rfl⟩
        rw [FormalCL.coeff_liftVars_inl_apply_of_injective hf] at hpos; exact ⟨v', hpos, rfl⟩
      · rw [FormalCL.coeff_liftVars_inl_of_notMem_range hv] at hpos; exact absurd hpos (lt_irrefl 0)
    · rintro ⟨v', hpos, rfl⟩; rwa [FormalCL.coeff_liftVars_inl_apply_of_injective hf]
  rw [hflt, Finset.sum_map]
  exact Finset.sum_congr rfl fun v' _ ↦ by simp [FormalCL.coeff_liftVars_inl_apply_of_injective hf]
/-- Example: `0 · X + 1 · P` evaluates to `{p}` even when `X` is assigned `∅`. -/
theorem evalCL_example_zero_var (p : V) : evalCL (FormalCL.ofParam () : FormalCL Unit Unit)
      (fun _ ↦ (∅ : Set V)) (fun _ ↦ ({p} : Set V)) = {p} := by simp
/-- Example: `(1/2) · X + (1/2) · P` evaluates to `∅` when `X` is assigned `∅`. -/
theorem evalCL_example_half_empty (p : V) :
    evalCL (FormalCL.convexComb (1 / 2) (by norm_num) (by norm_num)
      (FormalCL.ofVar ()) (FormalCL.ofParam ()) : FormalCL Unit Unit)
      (fun _ ↦ (∅ : Set V)) (fun _ ↦ ({p} : Set V)) = ∅ := by
  rw [evalCL_convexComb (by norm_num) (by norm_num) _ _
    (fun _ ↦ convex_empty) (fun _ ↦ convex_singleton p)]; simp
/-- Evaluation of a formal monomial `M` as the finite positive geometric join of its factors. -/
noncomputable def evalMonomial (M : SetMonomial Ω_v Ω_p) (X : Ω_v → Set V)
    (P : Ω_p → Set V) : Set V := finsetPosGeomJoin M.supp (fun E ↦ evalCL E X P)
theorem evalMonomial_def (M : SetMonomial Ω_v Ω_p) (X : Ω_v → Set V) (P : Ω_p → Set V) :
    evalMonomial M X P = finsetPosGeomJoin M.supp (fun E ↦ evalCL E X P) := by rfl
@[simp, grind =] theorem evalMonomial_single (E : FormalCL Ω_v Ω_p) (X : Ω_v → Set V)
    (P : Ω_p → Set V) : evalMonomial (SetMonomial.single E) X P = evalCL E X P := by
  rw [evalMonomial_def, SetMonomial.supp_single, finsetPosGeomJoin_singleton]
/-- Evaluating `M₁.mul M₂` is convex-hull equivalent to `posGeomJoin` of the two evaluations. -/
theorem evalMonomial_mul_sameConvexHull (M₁ M₂ : SetMonomial Ω_v Ω_p) (X : Ω_v → Set V)
    (P : Ω_p → Set V) :
    SameConvexHull (evalMonomial (M₁.mul M₂) X P)
      (posGeomJoin (evalMonomial M₁ X P) (evalMonomial M₂ X P)) := by
  classical
  have hsupp : (M₁.mul M₂).supp = M₁.supp ∪ M₂.supp := by ext E; simp
  rw [evalMonomial_def, evalMonomial_def, evalMonomial_def, hsupp]
  exact finsetPosGeomJoin_union_sameConvexHull M₁.supp_nonempty M₂.supp_nonempty _
/-- Evaluating `M₁.mul M₂` for support-disjoint monomials equals `posGeomJoin` of evaluations. -/
theorem evalMonomial_mul_disjoint {M₁ M₂ : SetMonomial Ω_v Ω_p} (h : Disjoint M₁.supp M₂.supp)
    (X : Ω_v → Set V) (P : Ω_p → Set V) :
    evalMonomial (M₁.mul M₂) X P = posGeomJoin (evalMonomial M₁ X P) (evalMonomial M₂ X P) := by
  classical
  have hsupp : (M₁.mul M₂).supp = M₁.supp ∪ M₂.supp := by ext E; simp
  rw [evalMonomial_def, evalMonomial_def, evalMonomial_def, hsupp]
  exact finsetPosGeomJoin_union_disjoint M₁.supp_nonempty M₂.supp_nonempty h _
/-- Evaluating `M.liftVars f` along injective `f` equals evaluating `M` against `X ∘ f`. -/
@[simp] theorem evalMonomial_liftVars {Ω_v' : Type*} [Fintype Ω_v'] {f : Ω_v' → Ω_v}
    (hf : Function.Injective f) (M : SetMonomial Ω_v' Ω_p) (X : Ω_v → Set V) (P : Ω_p → Set V) :
    evalMonomial (M.liftVars f) X P = evalMonomial M (X ∘ f) P := by
  have hsupp : (M.liftVars f).supp =
      M.supp.map ⟨FormalCL.liftVars f, FormalCL.liftVars_injective hf⟩ := by ext E; simp
  rw [evalMonomial_def, evalMonomial_def, hsupp, finsetPosGeomJoin_map]
  exact finsetPosGeomJoin_congr fun E _ ↦ evalCL_liftVars hf E X P
/-- Evaluation of a formal set polynomial `φ` as the union of evaluations of its monomials. -/
noncomputable def evalPoly (φ : SetPoly Ω_v Ω_p) (X : Ω_v → Set V) (P : Ω_p → Set V) : Set V :=
  ⋃ M ∈ φ.mono, evalMonomial M X P
theorem evalPoly_def (φ : SetPoly Ω_v Ω_p) (X : Ω_v → Set V) (P : Ω_p → Set V) :
    evalPoly φ X P = ⋃ M ∈ φ.mono, evalMonomial M X P := by rfl
@[simp, grind =] theorem evalPoly_zero (X : Ω_v → Set V) (P : Ω_p → Set V) :
    evalPoly (0 : SetPoly Ω_v Ω_p) X P = ∅ := by simp [evalPoly_def]
@[simp, grind =] theorem evalPoly_ofMonomial (M : SetMonomial Ω_v Ω_p) (X : Ω_v → Set V)
    (P : Ω_p → Set V) : evalPoly (SetPoly.ofMonomial M) X P = evalMonomial M X P := by
  simp [evalPoly_def]
@[simp, grind =] theorem evalPoly_ofCL (E : FormalCL Ω_v Ω_p) (X : Ω_v → Set V)
    (P : Ω_p → Set V) : evalPoly (SetPoly.ofCL E) X P = evalCL E X P := by simp [evalPoly_def]
@[simp, grind =] theorem evalPoly_cplus (φ₁ φ₂ : SetPoly Ω_v Ω_p) (X : Ω_v → Set V)
    (P : Ω_p → Set V) : evalPoly (φ₁.cplus φ₂) X P = evalPoly φ₁ X P ∪ evalPoly φ₂ X P := by
  ext x; simp [evalPoly_def, or_and_right, exists_or]
@[simp, grind =] theorem evalPoly_finsetCplus {ι : Type*} (s : Finset ι)
    (f : ι → SetPoly Ω_v Ω_p) (X : Ω_v → Set V) (P : Ω_p → Set V) :
    evalPoly (SetPoly.finsetCplus s f) X P = ⋃ i ∈ s, evalPoly (f i) X P := by
  ext x; simp only [evalPoly_def, SetPoly.mem_mono_finsetCplus, mem_iUnion, exists_prop]
  exact ⟨fun ⟨M, ⟨i, hi, hM⟩, hx⟩ ↦ ⟨i, hi, M, hM, hx⟩,
    fun ⟨i, hi, M, hM, hx⟩ ↦ ⟨M, ⟨i, hi, hM⟩, hx⟩⟩
/-- Evaluating `φ.liftVars f` along injective `f` equals evaluating `φ` against `X ∘ f`. -/
@[simp] theorem evalPoly_liftVars {Ω_v' : Type*} [Fintype Ω_v'] {f : Ω_v' → Ω_v}
    (hf : Function.Injective f) (φ : SetPoly Ω_v' Ω_p) (X : Ω_v → Set V) (P : Ω_p → Set V) :
    evalPoly (φ.liftVars f) X P = evalPoly φ (X ∘ f) P := by
  ext x; simp only [evalPoly_def, SetPoly.mem_mono_liftVars, mem_iUnion, exists_prop]
  exact ⟨fun ⟨_, ⟨M, hM, rfl⟩, hx⟩ ↦ ⟨M, hM, by simpa [evalMonomial_liftVars hf] using hx⟩,
    fun ⟨M, hM, hx⟩ ↦ ⟨M.liftVars f, ⟨M, hM, rfl⟩, by simpa [evalMonomial_liftVars hf] using hx⟩⟩
end Eval

/-! ### Solutions, Smallest Solution, Knaster--Tarski, and Iterative Realization -/

section SumHelpers
private lemma finset_sum_subset_finset_sum {V ι : Type*} [AddCommGroup V] {s : Finset ι}
    {f g : ι → Set V} (h : ∀ i ∈ s, f i ⊆ g i) : ∑ i ∈ s, f i ⊆ ∑ i ∈ s, g i := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact Set.add_subset_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
private lemma finset_sum_smul_iUnion_subset {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    {X : ℕ → ι → Set V} (hX : Monotone X) (s : Finset ι) (c : ι → ℝ) :
    (∑ v ∈ s, c v • ⋃ i : ℕ, X i v) ⊆ ⋃ i : ℕ, ∑ v ∈ s, c v • X i v := by
  classical induction s using Finset.induction_on with
  | empty => exact fun _ hx ↦ mem_iUnion_of_mem 0 (by simpa using hx)
  | insert v s hv ih =>
    intro x hx; rw [Finset.sum_insert hv] at hx
    rcases Set.mem_add.mp hx with ⟨_, ⟨y, hy, rfl⟩, z, hz, rfl⟩
    rcases mem_iUnion.mp hy with ⟨i₁, hi₁⟩; rcases mem_iUnion.mp (ih hz) with ⟨i₂, hi₂⟩
    refine mem_iUnion_of_mem (max i₁ i₂) ?_; rw [Finset.sum_insert hv]
    exact Set.add_mem_add (Set.smul_mem_smul_set (hX (le_max_left i₁ i₂) v hi₁))
      (finset_sum_subset_finset_sum (fun w _ ↦ Set.smul_set_mono (hX (le_max_right i₁ i₂) w)) hi₂)
end SumHelpers

section Solutions
variable {V Ω_v Ω_p : Type*} [AddCommGroup V] [Module ℝ V] [Fintype Ω_v] [Fintype Ω_p]
/-- Solution predicate `evalPoly (I v) X P ⊆ X v` for every `v : Ω_v`. -/
def IsSolution (I : IneqSystem Ω_v Ω_p) (P : Ω_p → Set V) (X : Ω_v → ConvexSubset V) : Prop :=
  ∀ v, evalPoly (I v) (fun w ↦ (X w : Set V)) P ⊆ (X v : Set V)
theorem isSolution_def (I : IneqSystem Ω_v Ω_p) (P : Ω_p → Set V) (X : Ω_v → ConvexSubset V) :
    IsSolution I P X = ∀ v, evalPoly (I v) (fun w ↦ (X w : Set V)) P ⊆ (X v : Set V) := by rfl
@[simp, grind =] theorem isSolution_iff {I : IneqSystem Ω_v Ω_p} {P : Ω_p → Set V}
    {X : Ω_v → ConvexSubset V} :
    IsSolution I P X ↔ ∀ v, evalPoly (I v) (fun w ↦ (X w : Set V)) P ⊆ (X v : Set V) := Iff.rfl
/-- The set `\mathrm{sol}(I; \mathbf{P})` of all solutions of `I` under parameter assignment `P`. -/
def solutions (I : IneqSystem Ω_v Ω_p) (P : Ω_p → Set V) : Set (Ω_v → ConvexSubset V) :=
  {X | IsSolution I P X}
theorem solutions_def (I : IneqSystem Ω_v Ω_p) (P : Ω_p → Set V) :
    solutions I P = {X | IsSolution I P X} := by rfl
@[simp, grind =] theorem mem_solutions_iff {I : IneqSystem Ω_v Ω_p} {P : Ω_p → Set V}
    {X : Ω_v → ConvexSubset V} : X ∈ solutions I P ↔ IsSolution I P X := Iff.rfl
theorem evalCL_mono {E : FormalCL Ω_v Ω_p} {X Y : Ω_v → Set V} {P Q : Ω_p → Set V}
    (hXY : ∀ v, X v ⊆ Y v) (hPQ : ∀ p, P p ⊆ Q p) : evalCL E X P ⊆ evalCL E Y Q := by
  classical rw [evalCL_def, evalCL_def]
  exact Set.add_subset_add (finset_sum_subset_finset_sum fun v _ ↦ Set.smul_set_mono (hXY v))
    (finset_sum_subset_finset_sum fun p _ ↦ Set.smul_set_mono (hPQ p))
theorem evalMonomial_mono {M : SetMonomial Ω_v Ω_p} {X Y : Ω_v → Set V} {P Q : Ω_p → Set V}
    (hXY : ∀ v, X v ⊆ Y v) (hPQ : ∀ p, P p ⊆ Q p) :
    evalMonomial M X P ⊆ evalMonomial M Y Q := finsetPosGeomJoin_mono fun _ _ ↦ evalCL_mono hXY hPQ
/-- Monotonicity of polynomial evaluation in both variable and parameter assignments. -/
theorem evalPoly_mono {φ : SetPoly Ω_v Ω_p} {X Y : Ω_v → Set V} {P Q : Ω_p → Set V}
    (hXY : ∀ v, X v ⊆ Y v) (hPQ : ∀ p, P p ⊆ Q p) : evalPoly φ X P ⊆ evalPoly φ Y Q :=
  iUnion₂_subset fun _ hM ↦
    (evalMonomial_mono hXY hPQ).trans (subset_biUnion_of_mem (u := fun N ↦ evalMonomial N Y Q) hM)
theorem evalCL_sameConvexHull (E : FormalCL Ω_v Ω_p) {X Y : Ω_v → Set V} {P Q : Ω_p → Set V}
    (hXY : ∀ v, SameConvexHull (X v) (Y v)) (hPQ : ∀ p, SameConvexHull (P p) (Q p)) :
    SameConvexHull (evalCL E X P) (evalCL E Y Q) := by
  classical rw [evalCL_def, evalCL_def]
  exact (SameConvexHull.sum fun v _ ↦ (hXY v).smul _).add
    (SameConvexHull.sum fun p _ ↦ (hPQ p).smul _)
theorem evalMonomial_sameConvexHull (M : SetMonomial Ω_v Ω_p) {X Y : Ω_v → Set V}
    {P Q : Ω_p → Set V} (hXY : ∀ v, SameConvexHull (X v) (Y v))
    (hPQ : ∀ p, SameConvexHull (P p) (Q p)) :
    SameConvexHull (evalMonomial M X P) (evalMonomial M Y Q) :=
  SameConvexHull.finsetPosGeomJoin fun E _ ↦ evalCL_sameConvexHull E hXY hPQ
/-- Polynomial evaluation respects convex-hull equivalence on variables and parameters. -/
theorem evalPoly_sameConvexHull (φ : SetPoly Ω_v Ω_p) {X Y : Ω_v → Set V} {P Q : Ω_p → Set V}
    (hXY : ∀ v, SameConvexHull (X v) (Y v)) (hPQ : ∀ p, SameConvexHull (P p) (Q p)) :
    SameConvexHull (evalPoly φ X P) (evalPoly φ Y Q) :=
  SameConvexHull.biUnion fun M _ ↦ evalMonomial_sameConvexHull M hXY hPQ
private lemma mem_finset_sum_smul {ι : Type*} {s : Finset ι} {c : ι → ℝ} {A : ι → Set V}
    {x : V} (hx : x ∈ ∑ i ∈ s, c i • A i) :
    ∃ a : ι → V, (∀ i ∈ s, a i ∈ A i) ∧ ∑ i ∈ s, c i • a i = x := by
  classical induction s using Finset.induction_on generalizing x with
  | empty =>
    rw [Finset.sum_empty] at hx; rcases mem_singleton_iff.mp hx with rfl
    exact ⟨fun _ ↦ 0, by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi] at hx
    rcases Set.mem_add.mp hx with ⟨_, ⟨y, hy, rfl⟩, z, hz, rfl⟩; obtain ⟨a, ha, rfl⟩ := ih hz
    refine ⟨Function.update a i y, fun j hj ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hj with rfl | hjs
      · simpa using hy
      · simpa [Function.update_of_ne (fun h : j = i ↦ hi (h ▸ hjs))] using ha j hjs
    · rw [Finset.sum_insert hi, Function.update_self]
      exact congrArg (c i • y + ·) (Finset.sum_congr rfl fun j hj ↦
        Function.update_of_ne (fun h : j = i ↦ hi (h ▸ hj)) _ _ ▸ rfl)
/-- Assigning every variable to `ConvexSubset.ofHull (⋃ p, P p)` yields a solution of `I`. -/
theorem ofHull_iUnion_mem_solutions (I : IneqSystem Ω_v Ω_p) (P : Ω_p → Set V) :
    (fun _ ↦ ConvexSubset.ofHull (⋃ p, P p)) ∈ solutions I P := by
  classical rw [mem_solutions_iff, isSolution_iff]
  set U := convexHull ℝ (⋃ p, P p); have hU : Convex ℝ U := convex_convexHull ℝ _
  have hCL : ∀ E : FormalCL Ω_v Ω_p, evalCL E (fun _ ↦ U) P ⊆ U := fun E x hx ↦ by
    rw [evalCL_def] at hx; rcases Set.mem_add.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    obtain ⟨a₁, ha₁, rfl⟩ := mem_finset_sum_smul hx₁
    obtain ⟨a₂, ha₂, rfl⟩ := mem_finset_sum_smul hx₂
    let Sv := Finset.univ.filter (fun v : Ω_v ↦ 0 < E.coeff (.inl v))
    let Sp := Finset.univ.filter (fun p : Ω_p ↦ 0 < E.coeff (.inr p))
    let S : Finset (Ω_v ⊕ Ω_p) := Sv.disjSum Sp
    have hsum1 : ∑ ω ∈ S, E.coeff ω = 1 := by
      rw [Finset.sum_disjSum,
        Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦
          le_antisymm (not_lt.mp (by simpa [Sv] using hv)) (E.coeff_nonneg (.inl v)),
        Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦
          le_antisymm (not_lt.mp (by simpa [Sp] using hp)) (E.coeff_nonneg (.inr p)),
        ← Fintype.sum_sum_type E.coeff, E.sum_coeff]
    have hcomb := hU.sum_mem (t := S) (w := E.coeff)
      (z := Sum.elim a₁ a₂) (fun ω _ ↦ E.coeff_nonneg ω) hsum1 fun ω hmem ↦ by
        rcases Finset.mem_disjSum.mp hmem with ⟨v, hv, rfl⟩ | ⟨p, hp, rfl⟩
        · exact ha₁ v hv
        · exact subset_convexHull ℝ _ (mem_iUnion_of_mem p (ha₂ p hp))
    simpa [S, Finset.sum_disjSum] using hcomb
  intro v; simp only [ConvexSubset.coe_ofHull]
  refine iUnion₂_subset fun M _ ↦ (finsetPosGeomJoin_mono fun E _ ↦ hCL E).trans ?_
  have hsame := (finsetPosGeomJoin_const_sameConvexHull M.supp_nonempty U).subset
  exact (subset_convexHull ℝ _).trans (hsame.trans hU.convexHull_eq.subset)
/-- Every system of set inequalities admits at least one convex-set solution. -/
theorem solutions_nonempty (I : IneqSystem Ω_v Ω_p) (P : Ω_p → Set V) : (solutions I P).Nonempty :=
  ⟨fun _ ↦ ConvexSubset.ofHull (⋃ p, P p), ofHull_iUnion_mem_solutions I P⟩
/-- Arbitrary componentwise intersections of solutions remain solutions. -/
theorem sInf_mem_solutions {I : IneqSystem Ω_v Ω_p} {P : Ω_p → Set V}
    {𝒳 : Set (Ω_v → ConvexSubset V)} (h𝒳 : 𝒳 ⊆ solutions I P) : sInf 𝒳 ∈ solutions I P := by
  let F : Ω_v → ConvexSubset V :=
    fun v ↦ ConvexSubset.ofHull (evalPoly (I v) (fun w ↦ (sInf 𝒳 w : Set V)) P)
  have hF : F ≤ sInf 𝒳 := le_sInf fun X hX v ↦ convexHull_min
    ((evalPoly_mono (fun w ↦ (sInf_le hX : sInf 𝒳 ≤ X) w) (fun _ ↦ Subset.rfl)).trans (h𝒳 hX v))
    (X v).convex
  exact fun v ↦ (subset_convexHull ℝ _).trans (hF v)
/-- The smallest solution `\mathrm{ss}(I; \mathbf{P})` of `I` under parameter assignment `P`. -/
noncomputable def smallestSol (I : IneqSystem Ω_v Ω_p) (P : Ω_p → Set V) :
    Ω_v → ConvexSubset V := sInf (solutions I P)
theorem smallestSol_def (I : IneqSystem Ω_v Ω_p) (P : Ω_p → Set V) :
    smallestSol I P = sInf (solutions I P) := by rfl
/-- `smallestSol I P` is a solution of `I` under `P`. -/
theorem smallestSol_mem_solutions (I : IneqSystem Ω_v Ω_p) (P : Ω_p → Set V) :
    smallestSol I P ∈ solutions I P := sInf_mem_solutions Subset.rfl
/-- Every solution of `I` under `P` contains `smallestSol I P` componentwise. -/
theorem smallestSol_le {I : IneqSystem Ω_v Ω_p} {P : Ω_p → Set V} {X : Ω_v → ConvexSubset V}
    (hX : X ∈ solutions I P) : smallestSol I P ≤ X := sInf_le hX
@[simp, grind =] theorem coe_smallestSol_apply (I : IneqSystem Ω_v Ω_p) (P : Ω_p → Set V)
    (v : Ω_v) : ((smallestSol I P v : ConvexSubset V) : Set V) =
      ⋂ X ∈ solutions I P, (X v : Set V) := by simp [smallestSol_def, sInf_apply]
/-- Parameter-only systems lifted via `Empty.elim` have convex-hull evaluation as smallest
solution. -/
theorem smallestSol_of_liftVars_empty (I : IneqSystem Ω_v Ω_p) (φ₀ : Ω_v → SetPoly Empty Ω_p)
    (hI : ∀ v, I v = (φ₀ v).liftVars Empty.elim) (P : Ω_p → Set V) (v : Ω_v) :
    ((smallestSol I P v : ConvexSubset V) : Set V) =
      convexHull ℝ (evalPoly (φ₀ v) Empty.elim P) := by
  have heval : ∀ (w : Ω_v) (X : Ω_v → ConvexSubset V),
      evalPoly (I w) (fun u ↦ (X u : Set V)) P = evalPoly (φ₀ w) Empty.elim P := fun w X ↦ by
    rw [hI w, evalPoly_liftVars (Function.injective_of_subsingleton Empty.elim)]
    congr 1; ext x; exact x.elim
  refine Subset.antisymm ?_
    (convexHull_min (heval v (smallestSol I P) ▸ smallestSol_mem_solutions I P v)
      (smallestSol I P v).convex')
  let Xstar : Ω_v → ConvexSubset V := fun w ↦ ConvexSubset.ofHull (evalPoly (φ₀ w) Empty.elim P)
  exact smallestSol_le (fun w ↦ by rw [heval w Xstar]; exact subset_convexHull ℝ _) v
/-- Monotone Knaster--Tarski operator `X ↦ (v ↦ convexHull (X v ∪ evalPoly (I v) X P))`. -/
noncomputable def knasterTarskiOp (I : IneqSystem Ω_v Ω_p) (P : Ω_p → Set V) :
    (Ω_v → ConvexSubset V) →o (Ω_v → ConvexSubset V) where
  toFun X v := ConvexSubset.ofHull ((X v : Set V) ∪ evalPoly (I v) (fun w ↦ (X w : Set V)) P)
  monotone' _ _ hXY v := convexHull_mono
    (union_subset_union (hXY v) (evalPoly_mono hXY (fun _ ↦ Subset.rfl)))
theorem knasterTarskiOp_def (I : IneqSystem Ω_v Ω_p) (P : Ω_p → Set V)
    (X : Ω_v → ConvexSubset V) (v : Ω_v) : knasterTarskiOp I P X v =
      ConvexSubset.ofHull ((X v : Set V) ∪ evalPoly (I v) (fun w ↦ (X w : Set V)) P) := by
  unfold knasterTarskiOp; rfl
@[simp, grind =] theorem coe_knasterTarskiOp_apply (I : IneqSystem Ω_v Ω_p) (P : Ω_p → Set V)
    (X : Ω_v → ConvexSubset V) (v : Ω_v) : ((knasterTarskiOp I P X v : ConvexSubset V) : Set V) =
      convexHull ℝ ((X v : Set V) ∪ evalPoly (I v) (fun w ↦ (X w : Set V)) P) := by
  rw [knasterTarskiOp_def]; rfl
theorem le_knasterTarskiOp (I : IneqSystem Ω_v Ω_p) (P : Ω_p → Set V)
    (X : Ω_v → ConvexSubset V) : X ≤ knasterTarskiOp I P X := fun v ↦ by
  rw [ConvexSubset.le_iff_subset, coe_knasterTarskiOp_apply]
  exact subset_union_left.trans (subset_convexHull ℝ _)
/-- Fixed points of `knasterTarskiOp I P` are precisely the solutions of `I` under `P`. -/
theorem knasterTarskiOp_eq_self_iff {I : IneqSystem Ω_v Ω_p} {P : Ω_p → Set V}
    {X : Ω_v → ConvexSubset V} : knasterTarskiOp I P X = X ↔ X ∈ solutions I P := by
  have hle_iff : knasterTarskiOp I P X ≤ X ↔ X ∈ solutions I P := by
    simp only [Pi.le_def, ConvexSubset.le_iff_subset, coe_knasterTarskiOp_apply,
      mem_solutions_iff, isSolution_iff]
    refine forall_congr' fun v ↦ ?_
    rw [(X v).convex.convexHull_subset_iff, union_subset_iff]
    exact ⟨And.right, fun h ↦ ⟨Subset.rfl, h⟩⟩
  exact ⟨fun h ↦ hle_iff.mp h.le, fun h ↦ le_antisymm (hle_iff.mpr h) (le_knasterTarskiOp I P X)⟩
/-- The least fixed point of `knasterTarskiOp I P` equals `smallestSol I P`. -/
theorem lfp_knasterTarskiOp (I : IneqSystem Ω_v Ω_p) (P : Ω_p → Set V) :
    (knasterTarskiOp I P).lfp = smallestSol I P :=
  le_antisymm
    (le_sInf fun _ hX ↦ (knasterTarskiOp I P).lfp_le_fixed (knasterTarskiOp_eq_self_iff.mpr hX))
    (smallestSol_le (knasterTarskiOp_eq_self_iff.mp (knasterTarskiOp I P).map_lfp))
/-- Finite Kleene iterates `\mathrm{itr}(i, I; \mathbf{X}^{(0)}, \mathbf{P})` starting from `X₀`. -/
noncomputable def itr : ℕ → IneqSystem Ω_v Ω_p → (Ω_v → ConvexSubset V) → (Ω_p → Set V) →
    (Ω_v → ConvexSubset V)
  | 0, _, X₀, _ => X₀
  | i + 1, I, X₀, P => knasterTarskiOp I P (itr i I X₀ P)
theorem itr_def (i : ℕ) (I : IneqSystem Ω_v Ω_p) (X₀ : Ω_v → ConvexSubset V) (P : Ω_p → Set V) :
    itr i I X₀ P = match i with
      | 0 => X₀ | j + 1 => knasterTarskiOp I P (itr j I X₀ P) := by cases i <;> rfl
@[simp, grind =] theorem itr_zero (I : IneqSystem Ω_v Ω_p) (X₀ : Ω_v → ConvexSubset V)
    (P : Ω_p → Set V) : itr 0 I X₀ P = X₀ := by rfl
@[simp, grind =] theorem itr_succ (i : ℕ) (I : IneqSystem Ω_v Ω_p) (X₀ : Ω_v → ConvexSubset V)
    (P : Ω_p → Set V) : itr (i + 1) I X₀ P = knasterTarskiOp I P (itr i I X₀ P) := by rfl
/-- Finite Kleene iterates `\mathrm{itr}(i, I; \mathbf{P})` starting from `(∅, ..., ∅)`. -/
noncomputable def itrFromEmpty (i : ℕ) (I : IneqSystem Ω_v Ω_p) (P : Ω_p → Set V) :
    Ω_v → ConvexSubset V := itr i I ⊥ P
theorem itrFromEmpty_def (i : ℕ) (I : IneqSystem Ω_v Ω_p) (P : Ω_p → Set V) :
    itrFromEmpty i I P = itr i I ⊥ P := by rfl
@[simp, grind =] theorem itrFromEmpty_zero (I : IneqSystem Ω_v Ω_p) (P : Ω_p → Set V) :
    itrFromEmpty 0 I P = ⊥ := by rfl
/-- Each Kleene iterate contains the previous iterate componentwise. -/
theorem itr_le_succ (i : ℕ) (I : IneqSystem Ω_v Ω_p) (X₀ : Ω_v → ConvexSubset V)
    (P : Ω_p → Set V) : itr i I X₀ P ≤ itr (i + 1) I X₀ P := le_knasterTarskiOp I P (itr i I X₀ P)
/-- Monotonicity of `i ↦ itr i I X₀ P`. -/
theorem itr_monotone (I : IneqSystem Ω_v Ω_p) (X₀ : Ω_v → ConvexSubset V) (P : Ω_p → Set V) :
    Monotone (fun i ↦ itr i I X₀ P) := monotone_nat_of_le_succ fun i ↦ itr_le_succ i I X₀ P
/-- Limit `\mathrm{itr}(I; \mathbf{X}^{(0)}, \mathbf{P})` of the Kleene iteration. -/
noncomputable def itrLim (I : IneqSystem Ω_v Ω_p) (X₀ : Ω_v → ConvexSubset V)
    (P : Ω_p → Set V) : Ω_v → ConvexSubset V :=
  fun v ↦ ⟨⋃ i : ℕ, (itr i I X₀ P v : Set V), fun _ hx₁ _ hx₂ _ _ ha hb hab ↦ by
    rcases mem_iUnion.mp hx₁ with ⟨i₁, hi₁⟩; rcases mem_iUnion.mp hx₂ with ⟨i₂, hi₂⟩
    exact mem_iUnion_of_mem (max i₁ i₂) ((itr (max i₁ i₂) I X₀ P v).convex'
      (itr_monotone I X₀ P (le_max_left i₁ i₂) v hi₁)
      (itr_monotone I X₀ P (le_max_right i₁ i₂) v hi₂) ha hb hab)⟩
theorem itrLim_def (I : IneqSystem Ω_v Ω_p) (X₀ : Ω_v → ConvexSubset V) (P : Ω_p → Set V)
    (v : Ω_v) : ((itrLim I X₀ P v : ConvexSubset V) : Set V) =
      ⋃ i : ℕ, (itr i I X₀ P v : Set V) := by unfold itrLim; rfl
@[simp, grind =] theorem coe_itrLim_apply (I : IneqSystem Ω_v Ω_p) (X₀ : Ω_v → ConvexSubset V)
    (P : Ω_p → Set V) (v : Ω_v) :
    ((itrLim I X₀ P v : ConvexSubset V) : Set V) = ⋃ i : ℕ, (itr i I X₀ P v : Set V) :=
  itrLim_def I X₀ P v
/-- Limit `\mathrm{itr}(I; \mathbf{P})` of the Kleene iteration starting from `(∅, ..., ∅)`. -/
noncomputable def itrLimFromEmpty (I : IneqSystem Ω_v Ω_p) (P : Ω_p → Set V) :
    Ω_v → ConvexSubset V := itrLim I ⊥ P
theorem itrLimFromEmpty_def (I : IneqSystem Ω_v Ω_p) (P : Ω_p → Set V) :
    itrLimFromEmpty I P = itrLim I ⊥ P := by rfl
@[simp, grind =] theorem coe_itrLimFromEmpty_apply (I : IneqSystem Ω_v Ω_p) (P : Ω_p → Set V)
    (v : Ω_v) : ((itrLimFromEmpty I P v : ConvexSubset V) : Set V) =
      ⋃ i : ℕ, (itrFromEmpty i I P v : Set V) := by rw [itrLimFromEmpty_def, coe_itrLim_apply]; rfl
private lemma evalCL_iUnion_of_monotone {X : ℕ → Ω_v → Set V} (hX : Monotone X)
    (E : FormalCL Ω_v Ω_p) (P : Ω_p → Set V) :
    evalCL E (fun v ↦ ⋃ i : ℕ, X i v) P = ⋃ i : ℕ, evalCL E (X i) P := by
  refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun i ↦
    evalCL_mono (fun v ↦ subset_iUnion (fun j ↦ X j v) i) (fun _ ↦ Subset.rfl))
  classical rw [evalCL_def] at hx; rcases Set.mem_add.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  rcases mem_iUnion.mp (finset_sum_smul_iUnion_subset hX _ _ hx₁) with ⟨i, hi⟩
  refine mem_iUnion_of_mem i ?_; rw [evalCL_def]; exact Set.add_mem_add hi hx₂
private lemma evalMonomial_iUnion_of_monotone {X : ℕ → Ω_v → Set V} (hX : Monotone X)
    (M : SetMonomial Ω_v Ω_p) (P : Ω_p → Set V) :
    evalMonomial M (fun v ↦ ⋃ i : ℕ, X i v) P = ⋃ i : ℕ, evalMonomial M (X i) P := by
  refine Subset.antisymm ?_ (iUnion_subset fun i ↦
    evalMonomial_mono (fun v ↦ subset_iUnion (fun j ↦ X j v) i) (fun _ ↦ Subset.rfl))
  rintro x ⟨hs, w, hw0, hw1, a, ha, rfl⟩
  have hchoice : ∀ E : M.supp, ∃ i : ℕ, a E.1 ∈ evalCL E.1 (X i) P := fun E ↦ by
    have hmem : a E.1 ∈ evalCL E.1 (fun v ↦ ⋃ i : ℕ, X i v) P := ha E.1 E.2
    rw [evalCL_iUnion_of_monotone hX] at hmem; exact mem_iUnion.mp hmem
  choose idx hidx using hchoice
  exact mem_iUnion_of_mem (M.supp.attach.sup idx) ⟨hs, w, hw0, hw1, a, fun E hE ↦
    evalCL_mono (fun v ↦ hX (Finset.le_sup (f := idx) (Finset.mem_attach _ ⟨E, hE⟩)) v)
      (fun _ ↦ Subset.rfl) (hidx ⟨E, hE⟩), rfl⟩
/-- Finitary continuity of polynomial evaluation along an increasing sequence of assignments. -/
theorem evalPoly_iUnion_of_monotone {X : ℕ → Ω_v → Set V} (hX : Monotone X)
    (φ : SetPoly Ω_v Ω_p) (P : Ω_p → Set V) :
    evalPoly φ (fun v ↦ ⋃ i : ℕ, X i v) P = ⋃ i : ℕ, evalPoly φ (X i) P := by
  simp_rw [evalPoly_def, evalMonomial_iUnion_of_monotone hX]
  ext x; simp only [mem_iUnion, exists_prop]
  exact ⟨fun ⟨M, hM, i, hx⟩ ↦ ⟨i, M, hM, hx⟩, fun ⟨i, M, hM, hx⟩ ↦ ⟨M, hM, i, hx⟩⟩
/-- The Kleene limit `itrLim I X₀ P` is a solution of `I` under `P`. -/
theorem itrLim_mem_solutions (I : IneqSystem Ω_v Ω_p) (X₀ : Ω_v → ConvexSubset V)
    (P : Ω_p → Set V) : itrLim I X₀ P ∈ solutions I P := by
  rw [mem_solutions_iff, isSolution_iff]; intro v
  have hmono : Monotone (fun i w ↦ ((itr i I X₀ P w : ConvexSubset V) : Set V)) :=
    fun _ _ hij w ↦ itr_monotone I X₀ P hij w
  simp_rw [coe_itrLim_apply]; rw [evalPoly_iUnion_of_monotone hmono]
  refine iUnion_subset fun i ↦ Subset.trans ?_
    (subset_iUnion (fun j ↦ (itr j I X₀ P v : Set V)) (i + 1))
  rw [itr_succ, coe_knasterTarskiOp_apply]; exact subset_union_right.trans (subset_convexHull ℝ _)
/-- The Kleene limit `itrLim I X₀ P` contains `X₀`. -/
theorem le_itrLim_base (I : IneqSystem Ω_v Ω_p) (X₀ : Ω_v → ConvexSubset V) (P : Ω_p → Set V) :
    X₀ ≤ itrLim I X₀ P := fun v ↦ by
  rw [ConvexSubset.le_iff_subset, coe_itrLim_apply, ← itr_zero I X₀ P]
  exact subset_iUnion (fun i ↦ (itr i I X₀ P v : Set V)) 0
/-- Every solution `Y` of `I` containing `X₀` also contains `itrLim I X₀ P`. -/
theorem itrLim_le_of_mem_solutions {I : IneqSystem Ω_v Ω_p} {X₀ Y : Ω_v → ConvexSubset V}
    {P : Ω_p → Set V} (hY : Y ∈ solutions I P) (hX₀ : X₀ ≤ Y) : itrLim I X₀ P ≤ Y := by
  have hitr : ∀ i : ℕ, itr i I X₀ P ≤ Y := fun i ↦ by
    induction i with
    | zero => exact hX₀
    | succ i ih =>
      intro v; rw [itr_succ, ConvexSubset.le_iff_subset, coe_knasterTarskiOp_apply]
      exact convexHull_min
        (union_subset (ih v) ((evalPoly_mono ih (fun _ ↦ Subset.rfl)).trans (hY v))) (Y v).convex'
  intro v; rw [ConvexSubset.le_iff_subset, coe_itrLim_apply]; exact iUnion_subset fun i ↦ hitr i v
/-- Kleene iteration starting from `(∅, ..., ∅)` realizes `smallestSol I P`. -/
theorem itrLimFromEmpty_eq_smallestSol (I : IneqSystem Ω_v Ω_p) (P : Ω_p → Set V) :
    itrLimFromEmpty I P = smallestSol I P :=
  le_antisymm (itrLim_le_of_mem_solutions (smallestSol_mem_solutions I P) bot_le)
    (smallestSol_le (itrLim_mem_solutions I ⊥ P))
end Solutions
end Convex
end Papers.arxiv_2608_07794
