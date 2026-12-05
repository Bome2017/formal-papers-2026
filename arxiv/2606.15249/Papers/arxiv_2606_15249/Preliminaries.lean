module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ng Ze-An (Ze-An Ng), "A universal support theorem for 1-Wasserstein optimal transport",
arXiv:2606.15249 (2026-06-16), https://arxiv.org/abs/2606.15249. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Geometry.MeasureTheory.ApproximateTangent.Basic
public import PaperLib.Topology.MetricSpace.LipschitzSeminorm
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Preliminaries for the Universal Support Theorem in 1-Wasserstein Optimal Transport

This module formalizes the preliminary definitions and foundational lemmas from Section 2 of
Ng Ze-An's *A universal support theorem for 1-Wasserstein optimal transport* (`arXiv:2606.15249`),
together with closedness of the stretch set on arbitrary pseudometric spaces:

1. **Line segments and best Lipschitz constant**: parameterization of Mathlib's `segment ℝ a b` as
   `{t • a + (1 - t) • b | t ∈ Set.Icc (0 : ℝ) 1}` (`MeasureTheory.mem_segment_iff_exists_Icc`,
   `MeasureTheory.segment_eq_setOf_Icc`), and identification of `Metric.lipschitzSeminorm u` with
   the infimum over strictly positive Lipschitz constants `L > 0`
   (`MeasureTheory.lipschitzSeminorm_eq_sInf_pos`).
2. **Stretch set and stretch projection**: the stretch set `MeasureTheory.stretchSet u` of pairs
   realizing the optimal Lipschitz constant, its diagonal inclusion, coordinate-swap symmetry,
   nonzero scaling invariance, closedness for Lipschitz functions on arbitrary pseudometric spaces
   (`MeasureTheory.isClosed_stretchSet`), and its off-diagonal projection
   `MeasureTheory.stretchProj u`.
3. **Global countable Lipschitz covers and Hausdorff dimension bounds**: the global
   `k`-rectifiability predicate `MeasureTheory.IsGlobalLipschitzCover`, its equivalence on
   finite-dimensional real normed spaces with `MeasureTheory.IsCountableLipschitzImage` via
   `LipschitzOnWith.extend_finite_dimension`, and the Hausdorff dimension upper bound `dimH ≤ k`.

## Main declarations

- `MeasureTheory.mem_segment_iff_exists_Icc`, `MeasureTheory.segment_eq_setOf_Icc`: convex
  parameterization of real closed line segments.
- `MeasureTheory.lipschitzSeminorm_eq_sInf_pos`,
  `MeasureTheory.abs_sub_le_lipschitzSeminorm_mul_dist`: strictly positive infimum characterization
  and attainment of `Metric.lipschitzSeminorm`.
- `MeasureTheory.stretchSet`, `MeasureTheory.stretchSet_def`, `MeasureTheory.mem_stretchSet_iff`,
  `MeasureTheory.diagonal_subset_stretchSet`, `MeasureTheory.preimage_swap_stretchSet`,
  `MeasureTheory.stretchSet_swap`, `MeasureTheory.mem_stretchSet_comm`,
  `MeasureTheory.stretchSet_smul`, `MeasureTheory.stretchSet_neg`,
  `MeasureTheory.stretchSet_eq_univ_of_lipschitzSeminorm_eq_zero`,
  `MeasureTheory.isClosed_stretchSet`: stretch set and its structural and topological API.
- `MeasureTheory.stretchProj`, `MeasureTheory.stretchProj_def`, `MeasureTheory.mem_stretchProj_iff`,
  `MeasureTheory.mem_stretchProj_iff_exists_ne`, `MeasureTheory.stretchProj_eq_image_fst`,
  `MeasureTheory.stretchProj_smul`, `MeasureTheory.stretchProj_neg`: off-diagonal projection of
  the stretch set.
- `MeasureTheory.IsGlobalLipschitzCover`, `MeasureTheory.isGlobalLipschitzCover_def`,
  `MeasureTheory.isGlobalLipschitzCover_iff`,
  `MeasureTheory.IsGlobalLipschitzCover.isCountableLipschitzImage`,
  `MeasureTheory.isGlobalLipschitzCover_iff_isCountableLipschitzImage`,
  `MeasureTheory.IsGlobalLipschitzCover.countablyRectifiable`,
  `MeasureTheory.IsGlobalLipschitzCover.empty`, `MeasureTheory.IsGlobalLipschitzCover.singleton`,
  `MeasureTheory.IsGlobalLipschitzCover.euclidean`,
  `MeasureTheory.IsGlobalLipschitzCover.mono`, `MeasureTheory.IsGlobalLipschitzCover.sUnion`,
  `MeasureTheory.IsGlobalLipschitzCover.iUnion`, `MeasureTheory.IsGlobalLipschitzCover.union`,
  `MeasureTheory.IsGlobalLipschitzCover.of_lipschitzWith`,
  `MeasureTheory.IsGlobalLipschitzCover.image`,
  `MeasureTheory.IsCountableLipschitzImage.dimH_le`,
  `MeasureTheory.IsGlobalLipschitzCover.dimH_le`: global countable Lipschitz covers and Hausdorff
  dimension bounds.

## Source correspondence

- `main.tex`:
  - Section 2 (`lines 68–69`, line segment `[a, b]`):
    `MeasureTheory.mem_segment_iff_exists_Icc`, `MeasureTheory.segment_eq_setOf_Icc`.
  - Section 2 (`lines 71–72`, best Lipschitz constant `\mathrm{Lip}(u)`):
    `MeasureTheory.lipschitzSeminorm_eq_sInf_pos`.
  - Section 2, Definition 1 (`lines 74–78`, stretch set and diagonal):
    `MeasureTheory.stretchSet`, `MeasureTheory.stretchSet_def`, `MeasureTheory.mem_stretchSet_iff`,
    `MeasureTheory.diagonal_subset_stretchSet`, `MeasureTheory.stretchSet_swap`,
    `MeasureTheory.stretchSet_smul`.
  - Section 2 (`lines 79–81`, stretch projection):
    `MeasureTheory.stretchProj`, `MeasureTheory.stretchProj_def`,
    `MeasureTheory.mem_stretchProj_iff`,
    `MeasureTheory.mem_stretchProj_iff_exists_ne`, `MeasureTheory.stretchProj_eq_image_fst`.
  - Section 2, Definition 2 and Remark (`lines 83–86`, global Lipschitz `k`-rectifiability and
    Kirszbraun–Valentine extension):
    `MeasureTheory.IsGlobalLipschitzCover`, `MeasureTheory.isGlobalLipschitzCover_def`,
    `MeasureTheory.isGlobalLipschitzCover_iff`,
    `MeasureTheory.isGlobalLipschitzCover_iff_isCountableLipschitzImage`,
    `MeasureTheory.IsCountableLipschitzImage.dimH_le`,
    `MeasureTheory.IsGlobalLipschitzCover.dimH_le`.
  - Section 3, Lemma 3 (`line 119`, proof `lines 172–180`):
    `Papers.arxiv_2606_15249.isClosed_stretchSet`.
-/

@[expose] public section

open MeasureTheory Set Metric Module Topology
open scoped NNReal

namespace Papers.arxiv_2606_15249

section LineSegmentAndLipschitzConstant

/-- Characterization of membership in Mathlib's real closed line segment `segment ℝ a b` via the
convex combination parameterization `t • a + (1 - t) • b` with `t ∈ Set.Icc (0 : ℝ) 1`. -/
theorem mem_segment_iff_exists_Icc {E : Type*} [AddCommMonoid E] [Module ℝ E] {a b x : E} :
    x ∈ segment ℝ a b ↔ ∃ t ∈ Icc (0 : ℝ) 1, t • a + (1 - t) • b = x := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨s, ⟨hs, by linarith⟩, ?_⟩
    rw [show 1 - s = t by linarith]
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨t, 1 - t, ht0, sub_nonneg.mpr ht1, add_sub_cancel t 1, rfl⟩

/-- Set equality identifying Mathlib's closed line segment `segment ℝ a b` with
`{t • a + (1 - t) • b | t ∈ Set.Icc (0 : ℝ) 1}`. -/
theorem segment_eq_setOf_Icc {E : Type*} [AddCommMonoid E] [Module ℝ E] (a b : E) :
    segment ℝ a b = {t • a + (1 - t) • b | t ∈ Icc (0 : ℝ) 1} := by
  ext x
  exact mem_segment_iff_exists_Icc

/-- Real absolute-difference bound attaining `Metric.lipschitzSeminorm u` for any Lipschitz map
`u : X → ℝ` on a pseudometric space. -/
theorem abs_sub_le_lipschitzSeminorm_mul_dist {X : Type*} [PseudoMetricSpace X] {u : X → ℝ}
    (hu : IsLipschitz u) (x y : X) :
    |u x - u y| ≤ lipschitzSeminorm u * dist x y := by
  simpa only [Real.dist_eq] using dist_le_lipschitzSeminorm_mul_dist hu x y

/-- For any real-valued Lipschitz map `u : X → ℝ` on a pseudometric space,
`Metric.lipschitzSeminorm u` equals the infimum of all strictly positive real Lipschitz constants
`L > 0` satisfying `|u x - u y| ≤ L * dist x y` for all `x, y : X`. -/
theorem lipschitzSeminorm_eq_sInf_pos {X : Type*} [PseudoMetricSpace X] {u : X → ℝ}
    (hu : IsLipschitz u) :
    lipschitzSeminorm u =
      sInf {L : ℝ | 0 < L ∧ ∀ x y : X, |u x - u y| ≤ L * dist x y} := by
  let Spos : Set ℝ := {L : ℝ | 0 < L ∧ ∀ x y : X, |u x - u y| ≤ L * dist x y}
  obtain ⟨L₀, hL₀_nonneg, hL₀⟩ := isLipschitz_iff_exists_real.mp hu
  have hSpos_ne : Spos.Nonempty := by
    refine ⟨L₀ + 1, by linarith, fun x y ↦ ?_⟩
    calc |u x - u y|
        = dist (u x) (u y) := (Real.dist_eq (u x) (u y)).symm
      _ ≤ L₀ * dist x y := hL₀ x y
      _ ≤ (L₀ + 1) * dist x y := by gcongr; linarith
  have hSpos_bdd : BddBelow Spos := ⟨0, fun _ hL ↦ hL.1.le⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hSpos_ne fun L hL ↦ ?_
    refine lipschitzSeminorm_le_of_forall hL.1.le fun x y ↦ ?_
    simpa only [Real.dist_eq] using hL.2 x y
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    refine csInf_le hSpos_bdd ⟨add_pos_of_nonneg_of_pos (lipschitzSeminorm_nonneg u) hε,
      fun x y ↦ ?_⟩
    calc |u x - u y|
        ≤ lipschitzSeminorm u * dist x y := abs_sub_le_lipschitzSeminorm_mul_dist hu x y
      _ ≤ (lipschitzSeminorm u + ε) * dist x y := by gcongr; linarith

end LineSegmentAndLipschitzConstant

section StretchSet

variable {X : Type*} [PseudoMetricSpace X]

/-- The *stretch set* of a real-valued function `u : X → ℝ` on a pseudometric space, consisting of
all pairs `p ∈ X × X` where `|u p.1 - u p.2| = Metric.lipschitzSeminorm u * dist p.1 p.2`. -/
def stretchSet (u : X → ℝ) : Set (X × X) :=
  {p | |u p.1 - u p.2| = lipschitzSeminorm u * dist p.1 p.2}

/-- Explicit equational unfolding of `MeasureTheory.stretchSet`. -/
theorem stretchSet_def (u : X → ℝ) :
    stretchSet u = {p | |u p.1 - u p.2| = lipschitzSeminorm u * dist p.1 p.2} :=
  rfl

/-- Membership characterization for `MeasureTheory.stretchSet`. -/
@[simp, grind =]
theorem mem_stretchSet_iff {u : X → ℝ} {p : X × X} :
    p ∈ stretchSet u ↔ |u p.1 - u p.2| = lipschitzSeminorm u * dist p.1 p.2 :=
  Iff.rfl

/-- Every diagonal pair `(x, x)` belongs to `MeasureTheory.stretchSet u`. -/
theorem diagonal_subset_stretchSet (u : X → ℝ) : diagonal X ⊆ stretchSet u := by
  rintro ⟨x, y⟩ hxy
  obtain rfl : x = y := mem_diagonal_iff.mp hxy
  simp

/-- Preimage invariance of `MeasureTheory.stretchSet` under `Prod.swap`. -/
@[simp]
theorem preimage_swap_stretchSet (u : X → ℝ) :
    Prod.swap ⁻¹' stretchSet u = stretchSet u := by
  ext ⟨x, y⟩
  simp [abs_sub_comm, dist_comm]

/-- Symmetry of `MeasureTheory.stretchSet` under swapping coordinates. -/
@[simp]
theorem stretchSet_swap (u : X → ℝ) :
    Prod.swap '' stretchSet u = stretchSet u := by
  rw [congrFun image_swap_eq_preimage_swap (stretchSet u), preimage_swap_stretchSet]

/-- Coordinate symmetry for membership in `MeasureTheory.stretchSet`. -/
theorem mem_stretchSet_comm {u : X → ℝ} {x y : X} :
    (x, y) ∈ stretchSet u ↔ (y, x) ∈ stretchSet u := by
  simp only [mem_stretchSet_iff, abs_sub_comm, dist_comm]

/-- Nonzero scalar multiplication preserves `MeasureTheory.stretchSet`. -/
@[simp]
theorem stretchSet_smul {c : ℝ} (hc : c ≠ 0) (u : X → ℝ) :
    stretchSet (c • u) = stretchSet u := by
  ext ⟨x, y⟩
  simp only [mem_stretchSet_iff, Pi.smul_apply, smul_eq_mul, lipschitzSeminorm_smul]
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_left_cancel_iff_of_pos (abs_pos.mpr hc)

/-- Negation preserves `MeasureTheory.stretchSet`. -/
@[simp]
theorem stretchSet_neg (u : X → ℝ) : stretchSet (-u) = stretchSet u := by
  simpa only [neg_one_smul] using stretchSet_smul (by norm_num : (-1 : ℝ) ≠ 0) u

/-- If a Lipschitz function `u : X → ℝ` has optimal Lipschitz seminorm `0`, then its stretch set is
all of `Set.univ`. -/
theorem stretchSet_eq_univ_of_lipschitzSeminorm_eq_zero {u : X → ℝ} (hu : IsLipschitz u)
    (h0 : lipschitzSeminorm u = 0) : stretchSet u = univ := by
  refine eq_univ_iff_forall.mpr fun ⟨x, y⟩ ↦ ?_
  have hle := abs_sub_le_lipschitzSeminorm_mul_dist hu x y
  rw [h0, zero_mul] at hle
  simp [h0, le_antisymm hle (abs_nonneg _)]

/-- On any pseudometric space, the stretch set of a real-valued Lipschitz function `u : X → ℝ` is
closed in `X × X`. -/
theorem isClosed_stretchSet {u : X → ℝ} (hu : IsLipschitz u) : IsClosed (stretchSet u) := by
  have hlhs : Continuous fun p : X × X ↦ |u p.1 - u p.2| :=
    ((hu.continuous.comp continuous_fst).sub (hu.continuous.comp continuous_snd)).abs
  have hrhs : Continuous fun p : X × X ↦ lipschitzSeminorm u * dist p.1 p.2 :=
    continuous_const.mul (continuous_fst.dist continuous_snd)
  simpa only [stretchSet_def] using isClosed_eq hlhs hrhs

/-- The *stretch projection* of a real-valued function `u : X → ℝ` on a pseudometric space, defined
as the first-coordinate projection of the off-diagonal stretch set
`MeasureTheory.stretchSet u \ Set.diagonal X`. -/
def stretchProj (u : X → ℝ) : Set X :=
  {x | ∃ y, (x, y) ∈ stretchSet u \ diagonal X}

/-- Explicit equational unfolding of `MeasureTheory.stretchProj`. -/
theorem stretchProj_def (u : X → ℝ) :
    stretchProj u = {x | ∃ y, (x, y) ∈ stretchSet u \ diagonal X} :=
  rfl

/-- Membership characterization for `MeasureTheory.stretchProj`. -/
@[simp, grind =]
theorem mem_stretchProj_iff {u : X → ℝ} {x : X} :
    x ∈ stretchProj u ↔ ∃ y : X, (x, y) ∈ stretchSet u \ diagonal X :=
  Iff.rfl

/-- Membership in `MeasureTheory.stretchProj u` expressed via a distinct partner `y ≠ x`. -/
theorem mem_stretchProj_iff_exists_ne {u : X → ℝ} {x : X} :
    x ∈ stretchProj u ↔ ∃ y : X, (x, y) ∈ stretchSet u ∧ x ≠ y := by
  simp only [mem_stretchProj_iff, mem_sdiff, mem_diagonal_iff]

/-- Characterization of `MeasureTheory.stretchProj u` as the direct image of the off-diagonal
stretch set under `Prod.fst`. -/
theorem stretchProj_eq_image_fst (u : X → ℝ) :
    stretchProj u = Prod.fst '' (stretchSet u \ diagonal X) := by
  ext x
  simp

/-- Nonzero scalar multiplication preserves `MeasureTheory.stretchProj`. -/
@[simp]
theorem stretchProj_smul {c : ℝ} (hc : c ≠ 0) (u : X → ℝ) :
    stretchProj (c • u) = stretchProj u := by
  ext x
  simp only [mem_stretchProj_iff, mem_sdiff, stretchSet_smul hc]

/-- Negation preserves `MeasureTheory.stretchProj`. -/
@[simp]
theorem stretchProj_neg (u : X → ℝ) : stretchProj (-u) = stretchProj u := by
  simpa only [neg_one_smul] using stretchProj_smul (by norm_num : (-1 : ℝ) ≠ 0) u

end StretchSet

section GlobalLipschitzCover

/-- A subset `E` of an extended metric space `V` admits a *global countable Lipschitz `k`-cover*
if there exists a countable family `ψ : ℕ → EuclideanSpace ℝ (Fin k) → V` of globally Lipschitz
maps whose ranges cover `E`. -/
def IsGlobalLipschitzCover (k : ℕ) {V : Type*} [EMetricSpace V] (E : Set V) : Prop :=
  ∃ ψ : ℕ → EuclideanSpace ℝ (Fin k) → V,
    (∀ i, ∃ K : ℝ≥0, LipschitzWith K (ψ i)) ∧ E ⊆ ⋃ i, range (ψ i)

/-- Explicit equational unfolding of `MeasureTheory.IsGlobalLipschitzCover`. -/
theorem isGlobalLipschitzCover_def (k : ℕ) {V : Type*} [EMetricSpace V] (E : Set V) :
    IsGlobalLipschitzCover k E =
      (∃ ψ : ℕ → EuclideanSpace ℝ (Fin k) → V,
        (∀ i, ∃ K : ℝ≥0, LipschitzWith K (ψ i)) ∧ E ⊆ ⋃ i, range (ψ i)) :=
  rfl

/-- Characterization of `MeasureTheory.IsGlobalLipschitzCover` via countable covers by ranges of
globally Lipschitz maps on `EuclideanSpace ℝ (Fin k)`. -/
@[simp, grind =]
theorem isGlobalLipschitzCover_iff {V : Type*} [EMetricSpace V] {k : ℕ} {E : Set V} :
    IsGlobalLipschitzCover k E ↔
      ∃ ψ : ℕ → EuclideanSpace ℝ (Fin k) → V,
        (∀ i, ∃ K : ℝ≥0, LipschitzWith K (ψ i)) ∧ E ⊆ ⋃ i, range (ψ i) :=
  Iff.rfl

/-- Every set admitting a global countable Lipschitz `k`-cover is strictly countably `k`-rectifiable
in the sense of `MeasureTheory.IsCountableLipschitzImage`. -/
theorem IsGlobalLipschitzCover.isCountableLipschitzImage {V : Type*} [EMetricSpace V]
    {k : ℕ} {E : Set V} (hE : IsGlobalLipschitzCover k E) :
    IsCountableLipschitzImage k E := by
  obtain ⟨ψ, hψ, hcov⟩ := isGlobalLipschitzCover_iff.mp hE
  refine isCountableLipschitzImage_iff.mpr ⟨fun _ ↦ univ, fun i u ↦ ψ i u, ?_, ?_⟩
  · intro i
    obtain ⟨K, hK⟩ := hψ i
    exact ⟨K * 1, hK.comp (LipschitzWith.subtype_val univ)⟩
  · refine hcov.trans (iUnion_mono fun i y hy ↦ ?_)
    obtain ⟨x, rfl⟩ := hy
    exact ⟨⟨x, mem_univ x⟩, rfl⟩

/-- On a finite-dimensional real normed vector space, a subset admits a global countable Lipschitz
`k`-cover if and only if it is strictly countably `k`-rectifiable
(`MeasureTheory.IsCountableLipschitzImage`), via `LipschitzOnWith.extend_finite_dimension`. -/
theorem isGlobalLipschitzCover_iff_isCountableLipschitzImage
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {k : ℕ} {E : Set V} :
    IsGlobalLipschitzCover k E ↔ IsCountableLipschitzImage k E := by
  classical
  refine ⟨IsGlobalLipschitzCover.isCountableLipschitzImage, fun hE ↦ ?_⟩
  obtain ⟨A, f, hf, hcov⟩ := isCountableLipschitzImage_iff.mp hE
  choose K hK using hf
  have hext (i : ℕ) : ∃ ψ : EuclideanSpace ℝ (Fin k) → V,
      (∃ K' : ℝ≥0, LipschitzWith K' ψ) ∧ ∀ x : A i, ψ x = f i x := by
    let g : EuclideanSpace ℝ (Fin k) → V := Function.extend Subtype.val (f i) (fun _ ↦ 0)
    have hg (x : A i) : g x = f i x := Subtype.val_injective.extend_apply (f i) (fun _ ↦ 0) x
    have hlip : LipschitzOnWith (K i) g (A i) := fun x hx y hy ↦ by
      simpa only [hg ⟨x, hx⟩, hg ⟨y, hy⟩, Subtype.edist_eq] using hK i ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨ψ, hψ, hEq⟩ := hlip.extend_finite_dimension
    exact ⟨ψ, ⟨_, hψ⟩, fun x ↦ (hEq x.property).symm.trans (hg x)⟩
  choose ψ hψ hψeq using hext
  refine isGlobalLipschitzCover_iff.mpr ⟨ψ, hψ, hcov.trans (iUnion_mono fun i y hy ↦ ?_)⟩
  obtain ⟨x, rfl⟩ := hy
  exact ⟨x, hψeq i x⟩

/-- Every set admitting a global countable Lipschitz `k`-cover is countably `k`-rectifiable in the
sense of `TauCeti.CountablyRectifiable`. -/
theorem IsGlobalLipschitzCover.countablyRectifiable {V : Type*} [EMetricSpace V]
    [MeasurableSpace V] [BorelSpace V] {k : ℕ} {E : Set V} (hE : IsGlobalLipschitzCover k E) :
    TauCeti.CountablyRectifiable k E :=
  hE.isCountableLipschitzImage.countablyRectifiable

/-- In a nonempty extended metric space, the empty set admits a global countable Lipschitz
`k`-cover in every dimension `k`. -/
theorem IsGlobalLipschitzCover.empty {V : Type*} [EMetricSpace V] [Nonempty V] {k : ℕ} :
    IsGlobalLipschitzCover k (∅ : Set V) :=
  let v₀ : V := Classical.arbitrary V
  ⟨fun _ _ ↦ v₀, fun _ ↦ ⟨0, LipschitzWith.const v₀⟩, empty_subset _⟩

/-- Every singleton admits a global countable Lipschitz `k`-cover in every dimension `k`. -/
theorem IsGlobalLipschitzCover.singleton {V : Type*} [EMetricSpace V] {k : ℕ} (x : V) :
    IsGlobalLipschitzCover k ({x} : Set V) :=
  ⟨fun _ _ ↦ x, fun _ ↦ ⟨0, LipschitzWith.const x⟩,
    singleton_subset_iff.mpr (mem_iUnion.mpr ⟨0, 0, rfl⟩)⟩

/-- Every subset of `EuclideanSpace ℝ (Fin k)` admits a global countable Lipschitz `k`-cover. -/
theorem IsGlobalLipschitzCover.euclidean {k : ℕ} (A : Set (EuclideanSpace ℝ (Fin k))) :
    IsGlobalLipschitzCover k A :=
  ⟨fun _ ↦ id, fun _ ↦ ⟨1, LipschitzWith.id⟩,
    (subset_univ A).trans (by simp only [range_id, iUnion_const, subset_rfl])⟩

/-- Monotonicity of `MeasureTheory.IsGlobalLipschitzCover` under set inclusion. -/
theorem IsGlobalLipschitzCover.mono {V : Type*} [EMetricSpace V] {k : ℕ} {E F : Set V}
    (hE : IsGlobalLipschitzCover k E) (hFE : F ⊆ E) : IsGlobalLipschitzCover k F :=
  let ⟨ψ, hψ, hcov⟩ := isGlobalLipschitzCover_iff.mp hE
  ⟨ψ, hψ, hFE.trans hcov⟩

/-- The range of a single globally Lipschitz map from `EuclideanSpace ℝ (Fin k)` admits a global
countable Lipschitz `k`-cover. -/
theorem IsGlobalLipschitzCover.of_lipschitzWith {V : Type*} [EMetricSpace V] {k : ℕ}
    {ψ : EuclideanSpace ℝ (Fin k) → V} {K : ℝ≥0} (hψ : LipschitzWith K ψ) :
    IsGlobalLipschitzCover k (range ψ) :=
  ⟨fun _ ↦ ψ, fun _ ↦ ⟨K, hψ⟩, subset_iUnion (fun _ : ℕ ↦ range ψ) 0⟩

private theorem IsGlobalLipschitzCover.iUnion_nat {V : Type*} [EMetricSpace V] {k : ℕ}
    {E : ℕ → Set V} (hE : ∀ n, IsGlobalLipschitzCover k (E n)) :
    IsGlobalLipschitzCover k (⋃ n, E n) := by
  classical
  choose ψ hψ hcov using fun n ↦ isGlobalLipschitzCover_iff.mp (hE n)
  refine isGlobalLipschitzCover_iff.mpr
    ⟨fun m ↦ ψ (Nat.unpair m).1 (Nat.unpair m).2,
      fun m ↦ hψ (Nat.unpair m).1 (Nat.unpair m).2, ?_⟩
  rw [iUnion_unpair (fun n i ↦ range (ψ n i))]
  exact iUnion_mono hcov

/-- Countable set-system unions preserve `MeasureTheory.IsGlobalLipschitzCover` when the ambient
extended metric space is nonempty. -/
theorem IsGlobalLipschitzCover.sUnion {V : Type*} [EMetricSpace V] [Nonempty V] {k : ℕ}
    {S : Set (Set V)} (hS : S.Countable) (hE : ∀ E ∈ S, IsGlobalLipschitzCover k E) :
    IsGlobalLipschitzCover k (⋃₀ S) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [sUnion_empty]
    exact empty
  obtain ⟨u, rfl⟩ := hS.exists_eq_range hne
  simpa only [sUnion_range] using iUnion_nat fun n ↦ hE (u n) (mem_range_self n)

/-- Countably indexed unions preserve `MeasureTheory.IsGlobalLipschitzCover` when the ambient
extended metric space is nonempty. -/
theorem IsGlobalLipschitzCover.iUnion {V : Type*} [EMetricSpace V] [Nonempty V] {k : ℕ}
    {ι : Type*} [Countable ι] {E : ι → Set V} (hE : ∀ i, IsGlobalLipschitzCover k (E i)) :
    IsGlobalLipschitzCover k (⋃ i, E i) := by
  simpa only [sUnion_range] using
    sUnion (countable_range E) (by rintro _ ⟨i, rfl⟩; exact hE i)

/-- Binary unions preserve `MeasureTheory.IsGlobalLipschitzCover`. -/
theorem IsGlobalLipschitzCover.union {V : Type*} [EMetricSpace V] {k : ℕ} {E F : Set V}
    (hE : IsGlobalLipschitzCover k E) (hF : IsGlobalLipschitzCover k F) :
    IsGlobalLipschitzCover k (E ∪ F) := by
  have hcov : IsGlobalLipschitzCover k (⋃ n : ℕ, if n = 0 then E else F) :=
    iUnion_nat fun n ↦ by
      by_cases hn : n = 0
      · simpa only [hn, ↓reduceIte] using hE
      · simpa only [hn, ↓reduceIte] using hF
  refine hcov.mono (union_subset ?_ ?_)
  · exact subset_iUnion_of_subset 0 (by simp)
  · exact subset_iUnion_of_subset 1 (by simp)

/-- Images under globally Lipschitz maps preserve `MeasureTheory.IsGlobalLipschitzCover`. -/
theorem IsGlobalLipschitzCover.image {V W : Type*} [EMetricSpace V] [EMetricSpace W] {k : ℕ}
    {E : Set V} {g : V → W} {K : ℝ≥0} (hE : IsGlobalLipschitzCover k E) (hg : LipschitzWith K g) :
    IsGlobalLipschitzCover k (g '' E) := by
  obtain ⟨ψ, hψ, hcov⟩ := isGlobalLipschitzCover_iff.mp hE
  refine isGlobalLipschitzCover_iff.mpr ⟨fun i ↦ g ∘ ψ i, fun i ↦ ?_, ?_⟩
  · obtain ⟨L, hL⟩ := hψ i
    exact ⟨K * L, hg.comp hL⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, u, rfl⟩ := mem_iUnion.mp (hcov hx)
    exact mem_iUnion.mpr ⟨i, u, rfl⟩

/-- Any strictly countably `k`-rectifiable subset of an extended metric space has Hausdorff
dimension at most `k`. -/
theorem IsCountableLipschitzImage.dimH_le {X : Type*} [EMetricSpace X] {k : ℕ} {s : Set X}
    (hs : IsCountableLipschitzImage k s) : dimH s ≤ k := by
  obtain ⟨A, f, hf, hcov⟩ := isCountableLipschitzImage_iff.mp hs
  refine (dimH_mono hcov).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun i ↦ ?_
  obtain ⟨K, hK⟩ := hf i
  calc dimH (range (f i))
      ≤ dimH (univ : Set (A i)) := hK.dimH_range_le
    _ = dimH (A i) := by
        simpa only [image_univ, Subtype.range_coe_subtype, ofPred_mem_eq] using
          ((isometry_subtype_coe (s := A i)).dimH_image univ).symm
    _ ≤ dimH (univ : Set (EuclideanSpace ℝ (Fin k))) := dimH_mono (subset_univ _)
    _ = k := by rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]

/-- Any subset of an extended metric space admitting a global countable Lipschitz `k`-cover has
Hausdorff dimension at most `k`. -/
theorem IsGlobalLipschitzCover.dimH_le {V : Type*} [EMetricSpace V] {k : ℕ} {E : Set V}
    (hE : IsGlobalLipschitzCover k E) : dimH E ≤ k :=
  IsCountableLipschitzImage.dimH_le hE.isCountableLipschitzImage

end GlobalLipschitzCover

end Papers.arxiv_2606_15249
