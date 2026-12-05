module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna B. Romanowska, Jonathan D. H. Smith,
   Anna Zamojska-Dzienio, "On the intrinsic geometry of polyhedra: Convex polygon coordinates",
   arXiv:2603.08757, https://arxiv.org/abs/2603.08757v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Universal.Barycentric.Models
public import PaperLib.Geometry.Polygon.Convex.WeylMinkowski

/-!
# Standard Vertex Orderings, Signed Triangle Areas, and Polygon Areal Functions

Formalization of combinatorial vertex orderings, planar signed triangle areas, simplicial areal
coordinates, and polygon areal functions from Section 4.1 (`\S 4.1.1`, `\S 4.1.3`, `\S 4.1.4`) of
Romanowska, Smith, and Zamojska-Dzienio (`arXiv:2603.08757v1`).

## Main declarations

* `Papers.arxiv_2603_08757.extremePairSet`, `Papers.arxiv_2603_08757.StdOrderRel`,
  `Papers.arxiv_2603_08757.StdPair`, `Papers.arxiv_2603_08757.stdPair_finRotate`.
* `Papers.arxiv_2603_08757.signedArea3`, `Papers.arxiv_2603_08757.signedArea3_eq_det3`,
  `Papers.arxiv_2603_08757.signedArea3_eq_laplace_row0`,
  `Papers.arxiv_2603_08757.signedArea3_affine_first`.
* `Papers.arxiv_2603_08757.triangleArealCoord`, `Papers.arxiv_2603_08757.triangleAffineBasis`,
  `Papers.arxiv_2603_08757.triangleArealCoord_eq_affineBasis_coord`,
  `Papers.arxiv_2603_08757.mem_convexHull_range_iff_triangleArealCoord_nonneg`.
* `Papers.arxiv_2603_08757.arealFun`, `Papers.arxiv_2603_08757.reverseArealFun`,
  `Papers.arxiv_2603_08757.IsExternalBoundaryPair`, `Papers.arxiv_2603_08757.arealFunHom`,
  `Papers.arxiv_2603_08757.mem_directedLine_iff_arealFun_eq_zero`,
  `Papers.arxiv_2603_08757.liesLeftOfLine_iff_arealFun_pos`,
  `Papers.arxiv_2603_08757.liesRightOfLine_iff_arealFun_neg`,
  `Papers.arxiv_2603_08757.external_arealFun_nonneg`,
  `Papers.arxiv_2603_08757.forall_external_arealFun_pos_iff_mem_interior`,
  `Papers.arxiv_2603_08757.vertex_external_arealFun_pos`.

## Source correspondence

* `arXiv:2603.08757v1` (`BACPCem_4.tex`, Section 4.1):
  - `\label{D:OrdSbSet}`: `extremePairSet`, `StdOrderRel`, `stdOrderRel_of_two_lt_card`,
    `stdOrderRel_extremePairSet`, `stdOrderRel_of_card_eq_two`, `StdPair`, `stdPair_iff`.
  - `\label{L:AdVxPair}`: `stdPair_finRotate`.
  - `\label{E:Aov0v1v2}`: `signedArea3`, `signedArea3_eq_half_areaForm`, `signedArea3_eq_coord`,
    `signedArea3_eq_det2`, `signedArea3_eq_det3`.
  - `\label{P:Aov0v1v2}`: `signedArea3_eq_laplace_row0`, `signedArea3_affine_first`.
  - `\label{P:ArCordFn}`, `\label{E:ArCordFn}`: `triangleArealCoord`, `triangleAffineBasis`,
    `triangleArealCoord_vertex`, `sum_triangleArealCoord`, `sum_triangleArealCoord_smul`,
    `triangleArealCoord_eq_affineBasis_coord`, `mem_convexHull_range_iff_triangleArealCoord_nonneg`.
  - `\label{D:ArealFun}`, `\label{E:ArealFun}`: `arealFun`, `reverseArealFun`, `arealFun_swap`,
    `IsExternalBoundaryPair`.
  - `\label{L:ArFuBaHo}`: `arealFunHom`.
  - `\label{L:ArealFun}`: `directedLine`, `LiesLeftOfLine`, `LiesRightOfLine`,
    `arealFun_eq_zero_of_mem_directedLine`, `mem_directedLine_iff_arealFun_eq_zero`,
    `liesLeftOfLine_iff_arealFun_pos`, `liesRightOfLine_iff_arealFun_neg`.
  - `\label{L:aiiplus1}`: `external_arealFun_nonneg`,
    `forall_external_arealFun_pos_iff_mem_interior`, `vertex_external_arealFun_pos`.

## Formalization Notes

* Standing polygon assumptions from Section 4.1 (`3 ≤ n` in `\label{L:AdVxPair}` and
  `poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation` in `\label{L:aiiplus1}`) are
  stated explicitly as hypotheses.
-/

public section

namespace Papers.arxiv_2603_08757

open EuclideanGeometry Set
open scoped EuclideanGeometry

/-- Standard two-dimensional Euclidean plane carrier `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

private theorem plane_ext {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private theorem forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := fun i ↦ by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ### Combinatorial Vertex Subsets and Standard Ordering -/

section StandardOrdering

/-- The extreme two-vertex subset `{0, n - 1}` of `Fin n` (`{1, n}` in 1-based vertex notation). -/
def extremePairSet (n : ℕ) [NeZero n] : Finset (Fin n) :=
  {0, ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩}

/-- Definitional unfolding of `extremePairSet`. -/
theorem extremePairSet_def (n : ℕ) [NeZero n] :
    extremePairSet n = {0, ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩} := by rfl

/-- Membership criterion for `extremePairSet n`. -/
@[simp] theorem mem_extremePairSet {n : ℕ} [NeZero n] {i : Fin n} :
    i ∈ extremePairSet n ↔ i = 0 ∨ i = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
  simp [extremePairSet]

/-- For `2 ≤ n`, the extreme pair `{0, n - 1}` has cardinality `2`. -/
theorem card_extremePairSet {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (extremePairSet n).card = 2 := by
  rw [extremePairSet, Finset.card_pair]
  intro h; have hval : (0 : ℕ) = n - 1 := congrArg Fin.val h; omega

/-- Standard ordering relation on `S : Finset (Fin n)`: induced `<` for `2 < S.card`, reversed
`(n - 1) ≺ 0` on `extremePairSet n` (`2 ≤ n`), and induced `<` on all other 2-element subsets. -/
def StdOrderRel {n : ℕ} [NeZero n] (S : Finset (Fin n)) (i j : Fin n) : Prop :=
  if 2 < S.card then i ∈ S ∧ j ∈ S ∧ i < j
  else if 2 ≤ n ∧ S = extremePairSet n then
    i = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ∧ j = 0
  else if S.card = 2 then i ∈ S ∧ j ∈ S ∧ i < j
  else False

/-- Definitional unfolding of `StdOrderRel`. -/
theorem stdOrderRel_def {n : ℕ} [NeZero n] (S : Finset (Fin n)) (i j : Fin n) :
    StdOrderRel S i j =
      if 2 < S.card then i ∈ S ∧ j ∈ S ∧ i < j
      else if 2 ≤ n ∧ S = extremePairSet n then
        i = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ∧ j = 0
      else if S.card = 2 then i ∈ S ∧ j ∈ S ∧ i < j
      else False := by rfl

/-- On any subset `S` with `2 < S.card`, the standard order agrees with the induced order `<`. -/
theorem stdOrderRel_of_two_lt_card {n : ℕ} [NeZero n] {S : Finset (Fin n)} (hS : 2 < S.card)
    (i j : Fin n) : StdOrderRel S i j ↔ i ∈ S ∧ j ∈ S ∧ i < j := by
  rw [stdOrderRel_def]; simp [hS]

/-- On `extremePairSet n` (`2 ≤ n`), the standard order places `n - 1` strictly before `0`. -/
theorem stdOrderRel_extremePairSet {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i j : Fin n) :
    StdOrderRel (extremePairSet n) i j ↔
      i = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ∧ j = 0 := by
  have hcard : ¬ 2 < (extremePairSet n).card := by rw [card_extremePairSet hn]; omega
  rw [stdOrderRel_def]; simp [hcard, hn]

/-- On any 2-element subset `S ≠ extremePairSet n`, the standard order agrees with `<` on `S`. -/
theorem stdOrderRel_of_card_eq_two {n : ℕ} [NeZero n] {S : Finset (Fin n)}
    (hS : S ≠ extremePairSet n) (hcard : S.card = 2) (i j : Fin n) :
    StdOrderRel S i j ↔ i ∈ S ∧ j ∈ S ∧ i < j := by
  rw [stdOrderRel_def]; simp [hS, hcard]

private theorem stdOrderRel_mem_pair {n : ℕ} [NeZero n] {S : Finset (Fin n)} {i j : Fin n}
    (h : StdOrderRel S i j) : i ∈ S ∧ j ∈ S ∧ i ≠ j := by
  rw [stdOrderRel_def] at h; split_ifs at h with h1 h2 h3
  · exact ⟨h.1, h.2.1, h.2.2.ne⟩
  · refine ⟨by rw [h2.2, h.1]; simp, by rw [h2.2, h.2]; simp, fun heq ↦ ?_⟩
    have hval : n - 1 = 0 := congrArg Fin.val (h.1.symm.trans (heq.trans h.2)); omega
  · exact ⟨h.1, h.2.1, h.2.2.ne⟩

/-- Irreflexivity of `StdOrderRel`. -/
theorem stdOrderRel_irrefl {n : ℕ} [NeZero n] (S : Finset (Fin n)) (i : Fin n) :
    ¬ StdOrderRel S i i := fun h ↦ (stdOrderRel_mem_pair h).2.2 rfl

/-- Asymmetry of `StdOrderRel`. -/
theorem stdOrderRel_asymm {n : ℕ} [NeZero n] {S : Finset (Fin n)} {i j : Fin n}
    (h : StdOrderRel S i j) : ¬ StdOrderRel S j i := by
  intro hji; rw [stdOrderRel_def] at h hji; split_ifs at h hji with h1 h2 h3
  · exact lt_asymm h.2.2 hji.2.2
  · have hval : n - 1 = 0 := congrArg Fin.val (h.1.symm.trans hji.2); omega
  · exact lt_asymm h.2.2 hji.2.2

/-- Transitivity of `StdOrderRel` on every vertex subset `S`. -/
theorem stdOrderRel_trans {n : ℕ} [NeZero n] {S : Finset (Fin n)} {i j k : Fin n}
    (hij : StdOrderRel S i j) (hjk : StdOrderRel S j k) : StdOrderRel S i k := by
  by_cases hgt : 2 < S.card
  · rw [stdOrderRel_of_two_lt_card hgt] at hij hjk ⊢
    exact ⟨hij.1, hjk.2.1, hij.2.2.trans hjk.2.2⟩
  · obtain ⟨hi, hj, hij_ne⟩ := stdOrderRel_mem_pair hij
    obtain ⟨_, hk, hjk_ne⟩ := stdOrderRel_mem_pair hjk
    have hik_ne : i ≠ k := fun hik ↦ stdOrderRel_asymm hij (hik ▸ hjk)
    have hsub : ({i, j, k} : Finset (Fin n)) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard3 : ({i, j, k} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hij_ne, hik_ne]), Finset.card_pair hjk_ne]
    have hle := Finset.card_le_card hsub; omega

/-- Standard-order predicate stating that `j` precedes `k` in the standard order on `{j, k}`. -/
def StdPair {n : ℕ} [NeZero n] (j k : Fin n) : Prop :=
  StdOrderRel ({j, k} : Finset (Fin n)) j k

/-- Definitional unfolding of `StdPair`. -/
theorem stdPair_def {n : ℕ} [NeZero n] (j k : Fin n) :
    StdPair j k = StdOrderRel ({j, k} : Finset (Fin n)) j k := by rfl

/-- Any pair `StdPair j k` consists of distinct vertices `j ≠ k`. -/
theorem stdPair_ne {n : ℕ} [NeZero n] {j k : Fin n} (h : StdPair j k) : j ≠ k :=
  (stdOrderRel_mem_pair h).2.2

/-- Irreflexivity of `StdPair`. -/
@[simp] theorem stdPair_irrefl {n : ℕ} [NeZero n] (j : Fin n) : ¬ StdPair j j :=
  stdOrderRel_irrefl _ j

/-- Asymmetry of `StdPair`: at most one of `(j, k)` and `(k, j)` is in standard order. -/
theorem stdPair_asymm {n : ℕ} [NeZero n] {j k : Fin n} (h : StdPair j k) : ¬ StdPair k j := by
  rw [StdPair, Finset.pair_comm k j]; exact stdOrderRel_asymm h

/-- Explicit case characterization of `StdPair j k` for `2 ≤ n`: either `(j, k) = (n - 1, 0)` or
`{j, k} ≠ extremePairSet n` and `j < k`. -/
theorem stdPair_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n) (j k : Fin n) :
    StdPair j k ↔
      (j = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ∧ k = 0) ∨
        (({j, k} : Finset (Fin n)) ≠ extremePairSet n ∧ j < k) := by
  by_cases hjk : j = k
  · subst hjk; simp only [stdPair_irrefl, lt_irrefl, and_false, or_false, false_iff, not_and]
    intro hj hk; have hval : n - 1 = 0 := congrArg Fin.val (hj.symm.trans hk); omega
  · have hcard : ({j, k} : Finset (Fin n)).card = 2 := Finset.card_pair hjk
    by_cases hext : ({j, k} : Finset (Fin n)) = extremePairSet n
    · rw [StdPair, hext, stdOrderRel_extremePairSet hn]; simp
    · rw [StdPair, stdOrderRel_of_card_eq_two hext hcard]
      refine ⟨fun h ↦ Or.inr ⟨hext, h.2.2⟩, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨_, hlt⟩)
      · exact False.elim (hext (Finset.pair_comm _ _))
      · exact ⟨by simp, by simp, hlt⟩

/-- Explicit characterization of `StdPair j k` for any distinct vertices `j ≠ k`. -/
theorem stdPair_iff_of_ne {n : ℕ} [NeZero n] {j k : Fin n} (hjk : j ≠ k) :
    StdPair j k ↔
      (j = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ∧ k = 0) ∨
        (({j, k} : Finset (Fin n)) ≠ extremePairSet n ∧ j < k) := by
  have hn : 2 ≤ n := by have := Fin.val_ne_of_ne hjk; omega
  exact stdPair_iff hn j k

/-- Totality of `StdPair` on distinct vertices: either `StdPair j k` or `StdPair k j`. -/
theorem stdPair_or_symm {n : ℕ} [NeZero n] {j k : Fin n} (hjk : j ≠ k) :
    StdPair j k ∨ StdPair k j := by
  have hn : 2 ≤ n := by have := Fin.val_ne_of_ne hjk; omega
  by_cases hext : ({j, k} : Finset (Fin n)) = extremePairSet n
  · have hj_mem : j ∈ extremePairSet n := hext ▸ Finset.mem_insert_self j {k}
    have hk_mem : k ∈ extremePairSet n :=
      hext ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
    rw [mem_extremePairSet] at hj_mem hk_mem
    rcases hj_mem with rfl | rfl <;> rcases hk_mem with rfl | rfl
    · exact False.elim (hjk rfl)
    · exact Or.inr ((stdPair_iff hn _ _).mpr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inl ((stdPair_iff hn _ _).mpr (Or.inl ⟨rfl, rfl⟩))
    · exact False.elim (hjk rfl)
  · rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact Or.inl ((stdPair_iff hn j k).mpr (Or.inr ⟨hext, hlt⟩))
    · have hext' : ({k, j} : Finset (Fin n)) ≠ extremePairSet n := by rwa [Finset.pair_comm]
      exact Or.inr ((stdPair_iff hn k j).mpr (Or.inr ⟨hext', hgt⟩))

/-- The wrap-around boundary pair `(n - 1, 0)` is in standard order for `2 ≤ n`. -/
theorem stdPair_last_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    StdPair ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ (0 : Fin n) :=
  (stdPair_iff hn _ _).mpr (Or.inl ⟨rfl, rfl⟩)

/-- Any pair `j < k` distinct from `(0, n - 1)` is in standard order. -/
theorem stdPair_of_lt {n : ℕ} [NeZero n] {j k : Fin n} (hjk : j < k)
    (hext : ¬ (j = 0 ∧ k = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)) : StdPair j k := by
  have hn : 2 ≤ n := by omega
  refine (stdPair_iff hn j k).mpr (Or.inr ⟨?_, hjk⟩); intro hset
  have hj : j ∈ extremePairSet n := hset ▸ Finset.mem_insert_self j {k}
  have hk : k ∈ extremePairSet n := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
  rw [mem_extremePairSet] at hj hk
  rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
  · exact lt_irrefl 0 hjk
  · exact hext ⟨rfl, rfl⟩
  · exact (Fin.not_lt_zero _ hjk).elim
  · exact lt_irrefl _ hjk

/-- Cyclic consecutive vertex pairs `(i, finRotate n i)` lie in standard order for `3 ≤ n`. -/
theorem stdPair_finRotate {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    StdPair i (finRotate n i) := by
  cases n with
  | zero => omega
  | succ m =>
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · rw [finRotate_last]; exact stdPair_last_zero (by omega)
    · rw [Fin.finRotate_castSucc]
      refine stdPair_of_lt Fin.castSucc_lt_succ ?_; rintro ⟨hk0, hklast⟩
      have hkval : k.val = 0 := by simpa [Fin.val_castSucc] using congrArg Fin.val hk0
      have hsval : k.val + 1 = m := by simpa [Fin.val_succ] using congrArg Fin.val hklast
      omega

end StandardOrdering

/-! ### Signed Area of Planar Triangles and Laplace Expansion -/

section SignedTriangleArea

/-- Signed area $A(\mathbf{v}_0, \mathbf{v}_1, \mathbf{v}_2)$ of the oriented planar triangle with
vertices `v₀, v₁, v₂ : Plane`. -/
noncomputable def signedArea3 (v₀ v₁ v₂ : Plane) : ℝ :=
  (⟨![v₀, v₁, v₂]⟩ : Polygon Plane 3).signedArea stdPlaneOrientation

/-- Definitional unfolding of `signedArea3`. -/
theorem signedArea3_def (v₀ v₁ v₂ : Plane) :
    signedArea3 v₀ v₁ v₂ = (⟨![v₀, v₁, v₂]⟩ : Polygon Plane 3).signedArea stdPlaneOrientation := by
  rfl

/-- Expression of `signedArea3` in terms of `stdPlaneOrientation.areaForm`. -/
theorem signedArea3_eq_half_areaForm (v₀ v₁ v₂ : Plane) :
    signedArea3 v₀ v₁ v₂ = 2⁻¹ * stdPlaneOrientation.areaForm (v₁ - v₀) (v₂ - v₀) := by
  rw [signedArea3_def, Polygon.signedArea_three]; rfl

/-- Explicit Cartesian coordinate formula for `signedArea3`. -/
theorem signedArea3_eq_coord (v₀ v₁ v₂ : Plane) :
    signedArea3 v₀ v₁ v₂ =
      2⁻¹ * ((v₁ 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (v₂ 0 - v₀ 0)) := by
  rw [signedArea3_eq_half_areaForm, stdPlaneOrientation_areaForm_apply]; rfl

/-- Formula for `signedArea3` as half the $2 \times 2$ determinant of `v₁ - v₀` and `v₂ - v₀`. -/
theorem signedArea3_eq_det2 (v₀ v₁ v₂ : Plane) :
    signedArea3 v₀ v₁ v₂ = 2⁻¹ * (Matrix.of fun i j : Fin 2 ↦ (![v₁ - v₀, v₂ - v₀] i) j).det := by
  rw [signedArea3_eq_coord, Matrix.det_fin_two]; rfl

/-- Homogeneous $3 \times 3$ determinant formula for `signedArea3`. -/
theorem signedArea3_eq_det3 (v₀ v₁ v₂ : Plane) :
    signedArea3 v₀ v₁ v₂ =
      2⁻¹ * (Matrix.of fun i j : Fin 3 ↦
        match j with
        | 0 => 1
        | 1 => ![v₀, v₁, v₂] i 0
        | 2 => ![v₀, v₁, v₂] i 1).det := by
  rw [signedArea3_eq_coord, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- First-row Laplace cofactor expansion of `signedArea3` into $2 \times 2$ subdeterminants. -/
theorem signedArea3_eq_laplace_row0 (v₀ v₁ v₂ : Plane) :
    signedArea3 v₀ v₁ v₂ =
      2⁻¹ *
        ((Matrix.of fun i j : Fin 2 ↦ ![v₁, v₂] i j).det -
          v₀ 0 * (Matrix.of fun i j : Fin 2 ↦ match j with | 0 => 1 | 1 => ![v₁, v₂] i 1).det +
          v₀ 1 * (Matrix.of fun i j : Fin 2 ↦ match j with | 0 => 1 | 1 => ![v₁, v₂] i 0).det) := by
  rw [signedArea3_eq_coord, Matrix.det_fin_two, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Cyclic permutation invariance of `signedArea3`. -/
theorem signedArea3_rotate (v₀ v₁ v₂ : Plane) : signedArea3 v₁ v₂ v₀ = signedArea3 v₀ v₁ v₂ := by
  rw [signedArea3_eq_coord, signedArea3_eq_coord]; ring

/-- Double cyclic permutation invariance of `signedArea3`. -/
theorem signedArea3_rotate_twice (v₀ v₁ v₂ : Plane) :
    signedArea3 v₂ v₀ v₁ = signedArea3 v₀ v₁ v₂ := by rw [signedArea3_rotate, signedArea3_rotate]

/-- Swapping the second and third vertices negates `signedArea3`. -/
theorem signedArea3_swap_12 (v₀ v₁ v₂ : Plane) : signedArea3 v₀ v₂ v₁ = -signedArea3 v₀ v₁ v₂ := by
  rw [signedArea3_eq_coord, signedArea3_eq_coord]; ring

/-- Degeneracy of `signedArea3` when the first two vertices coincide. -/
@[simp] theorem signedArea3_self_01 (v v₂ : Plane) : signedArea3 v v v₂ = 0 := by
  rw [signedArea3_eq_coord]; ring

/-- Degeneracy of `signedArea3` when the first and third vertices coincide. -/
@[simp] theorem signedArea3_self_02 (v v₁ : Plane) : signedArea3 v v₁ v = 0 := by
  rw [signedArea3_eq_coord]; ring

/-- Degeneracy of `signedArea3` when the last two vertices coincide. -/
@[simp] theorem signedArea3_self_12 (v₀ v : Plane) : signedArea3 v₀ v v = 0 := by
  rw [signedArea3_eq_coord]; ring

/-- Signed-area partition identity around an arbitrary planar point `x`. -/
theorem signedArea3_sum_point (x v₀ v₁ v₂ : Plane) :
    signedArea3 v₂ x v₁ + signedArea3 v₀ x v₂ + signedArea3 v₁ x v₀ = signedArea3 v₀ v₁ v₂ := by
  simp only [signedArea3_eq_coord]; ring

/-- Affine linearity of `signedArea3` with respect to variation `(1 - p) • v₀ + p • v₀'` of the
first vertex, proved via the first-row Laplace expansion `signedArea3_eq_laplace_row0`. -/
theorem signedArea3_affine_first (v₀ v₀' v₁ v₂ : Plane) (p : ℝ) :
    signedArea3 ((1 - p) • v₀ + p • v₀') v₁ v₂ =
      (1 - p) * signedArea3 v₀ v₁ v₂ + p * signedArea3 v₀' v₁ v₂ := by
  rw [signedArea3_eq_laplace_row0, signedArea3_eq_laplace_row0, signedArea3_eq_laplace_row0]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

end SignedTriangleArea

/-! ### Simplicial Areal Coordinates of an Oriented Triangle -/

section TriangleArealCoordinates

/-- The `i`-th areal coordinate $A(\mathbf{v}_{i-1}, \mathbf{x}, \mathbf{v}_{i+1}) /
A(\mathbf{v}_0, \mathbf{v}_1, \mathbf{v}_2)$ of `x` with respect to `τ`, with indices mod `3`. -/
noncomputable def triangleArealCoord (τ : Fin 3 → Plane) (i : Fin 3) (x : Plane) : ℝ :=
  signedArea3 (τ (i - 1)) x (τ (i + 1)) / signedArea3 (τ 0) (τ 1) (τ 2)

/-- Definitional unfolding of `triangleArealCoord`. -/
theorem triangleArealCoord_def (τ : Fin 3 → Plane) (i : Fin 3) (x : Plane) :
    triangleArealCoord τ i x =
      signedArea3 (τ (i - 1)) x (τ (i + 1)) / signedArea3 (τ 0) (τ 1) (τ 2) := by rfl

private theorem triangleArealCoord_zero (τ : Fin 3 → Plane) (x : Plane) :
    triangleArealCoord τ 0 x = signedArea3 (τ 2) x (τ 1) / signedArea3 (τ 0) (τ 1) (τ 2) := by rfl

private theorem triangleArealCoord_one (τ : Fin 3 → Plane) (x : Plane) :
    triangleArealCoord τ 1 x = signedArea3 (τ 0) x (τ 2) / signedArea3 (τ 0) (τ 1) (τ 2) := by rfl

private theorem triangleArealCoord_two (τ : Fin 3 → Plane) (x : Plane) :
    triangleArealCoord τ 2 x = signedArea3 (τ 1) x (τ 0) / signedArea3 (τ 0) (τ 1) (τ 2) := by rfl

/-- Strictly positive signed area of `τ` implies affine independence of `τ`. -/
theorem affineIndependent_of_signedArea3_pos {τ : Fin 3 → Plane}
    (hτ : 0 < signedArea3 (τ 0) (τ 1) (τ 2)) : AffineIndependent ℝ τ := by
  have hne := hτ.ne'
  rw [signedArea3_eq_half_areaForm, mul_ne_zero_iff] at hne
  have hind := (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent
    (τ 0) (τ 1) (τ 2)).mp hne.2
  have hfn : (![τ 0, τ 1, τ 2] : Fin 3 → Plane) = τ := funext (forall_fin3 rfl rfl rfl)
  rwa [hfn] at hind

/-- Canonical planar `AffineBasis` induced by a positively oriented triangle `τ`. -/
noncomputable def triangleAffineBasis {τ : Fin 3 → Plane}
    (hτ : 0 < signedArea3 (τ 0) (τ 1) (τ 2)) : AffineBasis (Fin 3) ℝ Plane :=
  ⟨τ, affineIndependent_of_signedArea3_pos hτ,
    (affineIndependent_of_signedArea3_pos hτ).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by simp)⟩

/-- Evaluation of `triangleAffineBasis` at index `i`. -/
@[simp] theorem triangleAffineBasis_apply {τ : Fin 3 → Plane}
    (hτ : 0 < signedArea3 (τ 0) (τ 1) (τ 2)) (i : Fin 3) : triangleAffineBasis hτ i = τ i := by rfl

/-- Kronecker-delta evaluation of `triangleArealCoord` at the vertices of `τ`. -/
theorem triangleArealCoord_vertex {τ : Fin 3 → Plane}
    (hτ : 0 < signedArea3 (τ 0) (τ 1) (τ 2)) (i j : Fin 3) :
    triangleArealCoord τ i (τ j) = if j = i then 1 else 0 := by
  have hne : signedArea3 (τ 0) (τ 1) (τ 2) ≠ 0 := hτ.ne'
  revert i j
  refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
    simp [triangleArealCoord_zero, triangleArealCoord_one, triangleArealCoord_two,
      signedArea3_rotate, hne]

/-- Partition of unity for `triangleArealCoord` across `Fin 3` on the entire Euclidean plane. -/
theorem sum_triangleArealCoord {τ : Fin 3 → Plane}
    (hτ : 0 < signedArea3 (τ 0) (τ 1) (τ 2)) (x : Plane) :
    ∑ i : Fin 3, triangleArealCoord τ i x = 1 := by
  rw [Fin.sum_univ_three, triangleArealCoord_zero, triangleArealCoord_one, triangleArealCoord_two,
    ← add_div, ← add_div, signedArea3_sum_point x (τ 0) (τ 1) (τ 2), div_self hτ.ne']

/-- Linear precision for `triangleArealCoord`: `∑ i, triangleArealCoord τ i x • τ i = x`. -/
theorem sum_triangleArealCoord_smul {τ : Fin 3 → Plane}
    (hτ : 0 < signedArea3 (τ 0) (τ 1) (τ 2)) (x : Plane) :
    ∑ i : Fin 3, triangleArealCoord τ i x • τ i = x := by
  have hne : signedArea3 (τ 0) (τ 1) (τ 2) ≠ 0 := hτ.ne'
  refine plane_ext ?_ ?_ <;>
  · rw [Fin.sum_univ_three]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      triangleArealCoord_zero, triangleArealCoord_one, triangleArealCoord_two]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div,
      div_eq_iff hne]
    simp only [signedArea3_eq_coord]; ring

/-- Identification of `triangleArealCoord τ i` with `(triangleAffineBasis hτ).coord i`. -/
theorem triangleArealCoord_eq_affineBasis_coord {τ : Fin 3 → Plane}
    (hτ : 0 < signedArea3 (τ 0) (τ 1) (τ 2)) (i : Fin 3) (x : Plane) :
    triangleArealCoord τ i x = (triangleAffineBasis hτ).coord i x := by
  let b := triangleAffineBasis hτ
  have hcomb : Finset.univ.affineCombination ℝ b (fun j ↦ triangleArealCoord τ j x) = x := by
    rw [Finset.univ.affineCombination_eq_linear_combination b _ (sum_triangleArealCoord hτ x)]
    exact sum_triangleArealCoord_smul hτ x
  conv_rhs => rw [← hcomb]
  exact (b.coord_apply_combination_of_mem (Finset.mem_univ i) (sum_triangleArealCoord hτ x)).symm

/-- A point `x` belongs to `convexHull ℝ (Set.range τ)` if and only if all three areal coordinates
`triangleArealCoord τ i x` are nonnegative. -/
theorem mem_convexHull_range_iff_triangleArealCoord_nonneg {τ : Fin 3 → Plane}
    (hτ : 0 < signedArea3 (τ 0) (τ 1) (τ 2)) (x : Plane) :
    x ∈ convexHull ℝ (Set.range τ) ↔ ∀ i : Fin 3, 0 ≤ triangleArealCoord τ i x := by
  rw [convexHull_range_eq_exists_affineCombination]
  refine ⟨?_, fun hnonneg ↦ ⟨Finset.univ, fun i ↦ triangleArealCoord τ i x,
    fun i _ ↦ hnonneg i, sum_triangleArealCoord hτ x, ?_⟩⟩
  · rintro ⟨s, w, hw_nonneg, hw_sum, rfl⟩ i
    rw [triangleArealCoord_eq_affineBasis_coord hτ]
    change 0 ≤ (triangleAffineBasis hτ).coord i
      (s.affineCombination ℝ (triangleAffineBasis hτ) w)
    by_cases hi : i ∈ s
    · rw [(triangleAffineBasis hτ).coord_apply_combination_of_mem hi hw_sum]; exact hw_nonneg i hi
    · rw [(triangleAffineBasis hτ).coord_apply_combination_of_notMem hi hw_sum]
  · rw [Finset.univ.affineCombination_eq_linear_combination τ _ (sum_triangleArealCoord hτ x)]
    exact sum_triangleArealCoord_smul hτ x

/-- For `x ∈ convexHull ℝ (Set.range τ)`, each areal coordinate lies in `unitInterval = [0, 1]`. -/
theorem triangleArealCoord_mem_unitInterval {τ : Fin 3 → Plane}
    (hτ : 0 < signedArea3 (τ 0) (τ 1) (τ 2)) {x : Plane}
    (hx : x ∈ convexHull ℝ (Set.range τ)) (i : Fin 3) :
    triangleArealCoord τ i x ∈ unitInterval := by
  have hnonneg := (mem_convexHull_range_iff_triangleArealCoord_nonneg hτ x).mp hx
  exact ⟨hnonneg i, sum_triangleArealCoord hτ x ▸
    Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)⟩

end TriangleArealCoordinates

/-! ### Polygon Areal Functions, Barycentric Homomorphisms, and Half-Plane Criteria -/

section PolygonArealFunctions

variable {n : ℕ}

/-- The areal function $|j \wedge k\rangle : \Pi \to \mathbb{R}$ sending `x : poly.hull ℝ` to
$A(\mathbf{x}, \mathbf{v}_j, \mathbf{v}_k)$. -/
noncomputable def arealFun (poly : Polygon Plane n) (j k : Fin n) (x : poly.hull ℝ) : ℝ :=
  signedArea3 x.1 (poly j) (poly k)

/-- Definitional unfolding of `arealFun`. -/
theorem arealFun_def (poly : Polygon Plane n) (j k : Fin n) (x : poly.hull ℝ) :
    arealFun poly j k x = signedArea3 x.1 (poly j) (poly k) := by rfl

/-- Vanishing of `arealFun poly j k` at the initial vertex `poly j`. -/
@[simp] theorem arealFun_vertex_left (poly : Polygon Plane n) (j k : Fin n) :
    arealFun poly j k ⟨poly j, poly.apply_mem_hull ℝ j⟩ = 0 :=
  signedArea3_self_01 (poly j) (poly k)

/-- Vanishing of `arealFun poly j k` at the terminal vertex `poly k`. -/
@[simp] theorem arealFun_vertex_right (poly : Polygon Plane n) (j k : Fin n) :
    arealFun poly j k ⟨poly k, poly.apply_mem_hull ℝ k⟩ = 0 :=
  signedArea3_self_02 (poly k) (poly j)

/-- Reverse areal function $|k \wedge j\rangle : \Pi \to \mathbb{R}$ for vertex pair `(j, k)`. -/
noncomputable def reverseArealFun (poly : Polygon Plane n) (j k : Fin n) (x : poly.hull ℝ) : ℝ :=
  arealFun poly k j x

/-- Definitional unfolding of `reverseArealFun`. -/
theorem reverseArealFun_def (poly : Polygon Plane n) (j k : Fin n) (x : poly.hull ℝ) :
    reverseArealFun poly j k x = arealFun poly k j x := by rfl

/-- Skew-symmetry of `arealFun` under swapping `j` and `k`. -/
theorem arealFun_swap (poly : Polygon Plane n) (j k : Fin n) (x : poly.hull ℝ) :
    arealFun poly k j x = -arealFun poly j k x :=
  signedArea3_swap_12 x.1 (poly j) (poly k)

/-- Pointwise negation identity for `reverseArealFun`. -/
@[simp] theorem reverseArealFun_eq_neg (poly : Polygon Plane n) (j k : Fin n) (x : poly.hull ℝ) :
    reverseArealFun poly j k x = -arealFun poly j k x :=
  arealFun_swap poly j k x

/-- Predicate identifying an external boundary index pair `(j, k)` with `k = finRotate n j`. -/
def IsExternalBoundaryPair (n : ℕ) (j k : Fin n) : Prop :=
  ∃ i : Fin n, j = i ∧ k = finRotate n i

/-- Definitional unfolding of `IsExternalBoundaryPair`. -/
theorem isExternalBoundaryPair_def (n : ℕ) (j k : Fin n) :
    IsExternalBoundaryPair n j k = ∃ i : Fin n, j = i ∧ k = finRotate n i := by rfl

/-- Simplification of `IsExternalBoundaryPair n j k` to `k = finRotate n j`. -/
@[simp] theorem isExternalBoundaryPair_iff {j k : Fin n} :
    IsExternalBoundaryPair n j k ↔ k = finRotate n j :=
  ⟨fun ⟨_, hj, hk⟩ ↦ hj ▸ hk, fun hk ↦ ⟨j, rfl, hk⟩⟩

/-- Every external boundary pair `(j, k)` on an `n`-gon with `3 ≤ n` lies in standard order. -/
theorem IsExternalBoundaryPair.stdPair [NeZero n] (hn : 3 ≤ n) {j k : Fin n}
    (h : IsExternalBoundaryPair n j k) : StdPair j k := by
  rw [isExternalBoundaryPair_iff.mp h]; exact stdPair_finRotate hn j

/-- Twice `arealFun poly j k x` equals `stdPlaneOrientation.areaForm` on `poly k - poly j` and
`x.1 - poly j`. -/
theorem two_mul_arealFun_eq_areaForm (poly : Polygon Plane n) (j k : Fin n) (x : poly.hull ℝ) :
    2 * arealFun poly j k x = stdPlaneOrientation.areaForm (poly k - poly j) (x.1 - poly j) := by
  rw [arealFun_def, signedArea3_rotate_twice (poly j) (poly k) x.1, signedArea3_eq_half_areaForm]
  ring

/-- Explicit Cartesian coordinate formula for `2 * arealFun poly j k x`. -/
theorem two_mul_arealFun_eq_coord (poly : Polygon Plane n) (j k : Fin n) (x : poly.hull ℝ) :
    2 * arealFun poly j k x =
      (poly k 0 - poly j 0) * (x.1 1 - poly j 1) -
        (poly k 1 - poly j 1) * (x.1 0 - poly j 0) := by
  rw [two_mul_arealFun_eq_areaForm, stdPlaneOrientation_areaForm_apply]; rfl

/-- Every areal function `arealFun poly j k` is a barycentric algebra homomorphism from the convex
polygon hull `poly.hull ℝ` to `ℝ`. -/
noncomputable def arealFunHom (poly : Polygon Plane n) (j k : Fin n) :
    @Barycentric.Hom (poly.hull ℝ) ℝ
      (Convex.toBarycentricAlgebra (poly.convex_hull ℝ)) Real.instBarycentricAlgebra :=
  @Barycentric.Hom.mk (poly.hull ℝ) ℝ
    (Convex.toBarycentricAlgebra (poly.convex_hull ℝ)) Real.instBarycentricAlgebra
    (arealFun poly j k) fun p x y ↦ by
      rw [Real.barycentricAlgebra_op, arealFun_def, arealFun_def, arealFun_def,
        Convex.toBarycentricAlgebra_op_coe]
      exact signedArea3_affine_first x.1 y.1 (poly j) (poly k) p.1

/-- Underlying function of `arealFunHom`. -/
@[simp] theorem arealFunHom_toFun (poly : Polygon Plane n) (j k : Fin n) :
    @Barycentric.Hom.toFun (poly.hull ℝ) ℝ
      (Convex.toBarycentricAlgebra (poly.convex_hull ℝ)) Real.instBarycentricAlgebra
      (arealFunHom poly j k) = arealFun poly j k := by rfl

/-- The affine line $\mathcal{L}_{jk}$ spanned by vertices `poly j` and `poly k`. -/
noncomputable def directedLine (poly : Polygon Plane n) (j k : Fin n) : AffineSubspace ℝ Plane :=
  affineSpan ℝ ({poly j, poly k} : Set Plane)

/-- Definitional unfolding of `directedLine`. -/
theorem directedLine_def (poly : Polygon Plane n) (j k : Fin n) :
    directedLine poly j k = affineSpan ℝ ({poly j, poly k} : Set Plane) := by rfl

/-- Predicate stating that `a` lies strictly to the left of the directed line from `poly j` to
`poly k` under `stdPlaneOrientation`. -/
def LiesLeftOfLine (poly : Polygon Plane n) (j k : Fin n) (a : Plane) : Prop :=
  0 < stdPlaneOrientation.areaForm (poly k - poly j) (a - poly j)

/-- Definitional unfolding of `LiesLeftOfLine`. -/
theorem liesLeftOfLine_def (poly : Polygon Plane n) (j k : Fin n) (a : Plane) :
    LiesLeftOfLine poly j k a =
      (0 < stdPlaneOrientation.areaForm (poly k - poly j) (a - poly j)) := by rfl

/-- Leftward-normal inner-product characterization of `LiesLeftOfLine`. -/
theorem liesLeftOfLine_iff_inner_rightAngleRotation
    (poly : Polygon Plane n) (j k : Fin n) (a : Plane) :
    LiesLeftOfLine poly j k a ↔
      0 < @inner ℝ _ _ (stdPlaneOrientation.rightAngleRotation (poly k - poly j))
        (a - poly j) := by
  rw [LiesLeftOfLine, Orientation.inner_rightAngleRotation_left]

/-- Predicate stating that `a` lies strictly to the right of the directed line from `poly j` to
`poly k` under `stdPlaneOrientation`. -/
def LiesRightOfLine (poly : Polygon Plane n) (j k : Fin n) (a : Plane) : Prop :=
  stdPlaneOrientation.areaForm (poly k - poly j) (a - poly j) < 0

/-- Definitional unfolding of `LiesRightOfLine`. -/
theorem liesRightOfLine_def (poly : Polygon Plane n) (j k : Fin n) (a : Plane) :
    LiesRightOfLine poly j k a =
      (stdPlaneOrientation.areaForm (poly k - poly j) (a - poly j) < 0) := by rfl

/-- Leftward-normal inner-product characterization of `LiesRightOfLine`. -/
theorem liesRightOfLine_iff_inner_rightAngleRotation
    (poly : Polygon Plane n) (j k : Fin n) (a : Plane) :
    LiesRightOfLine poly j k a ↔
      @inner ℝ _ _ (stdPlaneOrientation.rightAngleRotation (poly k - poly j))
        (a - poly j) < 0 := by
  rw [LiesRightOfLine, Orientation.inner_rightAngleRotation_left]

/-- Every point `a` on `directedLine poly j k` satisfies `arealFun poly j k a = 0`. -/
theorem arealFun_eq_zero_of_mem_directedLine {poly : Polygon Plane n}
    {j k : Fin n} {a : poly.hull ℝ} (ha : a.1 ∈ directedLine poly j k) :
    arealFun poly j k a = 0 := by
  have hmem : (a.1 - poly j) +ᵥ poly j ∈ line[ℝ, poly j, poly k] := by
    rw [vadd_eq_add, sub_add_cancel]; exact ha
  obtain ⟨r, hr⟩ := vadd_left_mem_affineSpan_pair.mp hmem
  rw [vsub_eq_sub] at hr
  have h0 : a.1 0 - poly j 0 = r * (poly k 0 - poly j 0) := by
    simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using (congrArg (fun v ↦ v 0) hr).symm
  have h1 : a.1 1 - poly j 1 = r * (poly k 1 - poly j 1) := by
    simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using (congrArg (fun v ↦ v 1) hr).symm
  have htwo := two_mul_arealFun_eq_coord poly j k a
  rw [h0, h1] at htwo
  linarith [show (poly k 0 - poly j 0) * (r * (poly k 1 - poly j 1)) -
    (poly k 1 - poly j 1) * (r * (poly k 0 - poly j 0)) = 0 by ring]

/-- When `poly j ≠ poly k`, `a.1 ∈ directedLine poly j k` holds iff `arealFun poly j k a = 0`. -/
theorem mem_directedLine_iff_arealFun_eq_zero {poly : Polygon Plane n}
    {j k : Fin n} (hne : poly j ≠ poly k) (a : poly.hull ℝ) :
    a.1 ∈ directedLine poly j k ↔ arealFun poly j k a = 0 := by
  refine ⟨arealFun_eq_zero_of_mem_directedLine, fun hz ↦ ?_⟩
  have hdet :
      (poly k 0 - poly j 0) * (a.1 1 - poly j 1) -
        (poly k 1 - poly j 1) * (a.1 0 - poly j 0) = 0 := by
    linarith [two_mul_arealFun_eq_coord poly j k a]
  have hu : poly k 0 - poly j 0 ≠ 0 ∨ poly k 1 - poly j 1 ≠ 0 := by
    by_contra! h0; exact hne (plane_ext (by linarith [h0.1]) (by linarith [h0.2]))
  have hspan : ∃ r : ℝ, r • (poly k -ᵥ poly j) = a.1 -ᵥ poly j := by
    rw [vsub_eq_sub, vsub_eq_sub]
    rcases hu with hu0 | hu1
    · refine ⟨(a.1 0 - poly j 0) / (poly k 0 - poly j 0), plane_ext ?_ ?_⟩
      · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; exact div_mul_cancel₀ _ hu0
      · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, div_eq_iff hu0]; linarith
    · refine ⟨(a.1 1 - poly j 1) / (poly k 1 - poly j 1), plane_ext ?_ ?_⟩
      · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, div_eq_iff hu1]; linarith
      · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; exact div_mul_cancel₀ _ hu1
  have hmem := vadd_left_mem_affineSpan_pair.mpr hspan
  rwa [vsub_vadd] at hmem

/-- Specialization of `mem_directedLine_iff_arealFun_eq_zero` to strictly positively convex
polygons and standard-order vertex pairs. -/
theorem mem_directedLine_iff_arealFun_eq_zero_of_stdPair [NeZero n] {poly : Polygon Plane n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    {j k : Fin n} (hjk : StdPair j k) (a : poly.hull ℝ) :
    a.1 ∈ directedLine poly j k ↔ arealFun poly j k a = 0 :=
  mem_directedLine_iff_arealFun_eq_zero (hpoly.injective.ne (stdPair_ne hjk)) a

/-- Criterion `LiesLeftOfLine poly j k a.1 ↔ 0 < arealFun poly j k a`. -/
theorem liesLeftOfLine_iff_arealFun_pos (poly : Polygon Plane n) (j k : Fin n) (a : poly.hull ℝ) :
    LiesLeftOfLine poly j k a.1 ↔ 0 < arealFun poly j k a := by
  rw [LiesLeftOfLine, ← two_mul_arealFun_eq_areaForm]; constructor <;> intro h <;> linarith

/-- Criterion `LiesRightOfLine poly j k a.1 ↔ arealFun poly j k a < 0`. -/
theorem liesRightOfLine_iff_arealFun_neg (poly : Polygon Plane n) (j k : Fin n) (a : poly.hull ℝ) :
    LiesRightOfLine poly j k a.1 ↔ arealFun poly j k a < 0 := by
  rw [LiesRightOfLine, ← two_mul_arealFun_eq_areaForm]; constructor <;> intro h <;> linarith

/-- Every external boundary areal function is nonnegative across the hull of a strictly positively
convex polygon. -/
theorem external_arealFun_nonneg {poly : Polygon Plane n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (a : poly.hull ℝ) (i : Fin n) :
    0 ≤ arealFun poly i (finRotate n i) a := by
  have hmem : a.1 ∈ poly.closedEdgeHalfPlane stdPlaneOrientation i :=
    Set.mem_iInter.mp (Polygon.hull_subset_iInter_closedEdgeHalfPlane hpoly.isWeaklyPosConvex a.2) i
  rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def] at hmem
  have htwo := two_mul_arealFun_eq_areaForm poly i (finRotate n i) a
  change 0 ≤ stdPlaneOrientation.areaForm (poly (finRotate n i) - poly i) (a.1 - poly i) at hmem
  linarith

/-- All external boundary areal functions are strictly positive at `a` if and only if `a.1` lies in
`interior (poly.hull ℝ)`. -/
theorem forall_external_arealFun_pos_iff_mem_interior {poly : Polygon Plane n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (a : poly.hull ℝ) :
    (∀ i : Fin n, 0 < arealFun poly i (finRotate n i) a) ↔ a.1 ∈ interior (poly.hull ℝ) := by
  rw [hpoly.interior_hull_eq_iInter_openEdgeHalfPlane, Set.mem_iInter]
  refine forall_congr' fun i ↦ ?_
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def]
  change (0 < arealFun poly i (finRotate n i) a) ↔
    0 < stdPlaneOrientation.areaForm (poly (finRotate n i) - poly i) (a.1 - poly i)
  rw [← two_mul_arealFun_eq_areaForm]; constructor <;> intro h <;> linarith

/-- Every vertex `poly j` distinct from `i` and `finRotate n i` has strictly positive external
boundary areal value along edge `i`. -/
theorem vertex_external_arealFun_pos {poly : Polygon Plane n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (i j : Fin n)
    (hji : j ≠ i) (hjn : j ≠ finRotate n i) :
    0 < arealFun poly i (finRotate n i) ⟨poly j, poly.apply_mem_hull ℝ j⟩ := by
  have hopen : poly j ∈ poly.openEdgeHalfPlane stdPlaneOrientation i :=
    (Polygon.isStrictlyPosConvex_iff.mp hpoly).2 i j hji hjn
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def] at hopen
  change 0 < stdPlaneOrientation.areaForm (poly (finRotate n i) - poly i) (poly j - poly i)
    at hopen
  have htwo :=
    two_mul_arealFun_eq_areaForm poly i (finRotate n i) ⟨poly j, poly.apply_mem_hull ℝ j⟩
  linarith

end PolygonArealFunctions

end Papers.arxiv_2603_08757

end
