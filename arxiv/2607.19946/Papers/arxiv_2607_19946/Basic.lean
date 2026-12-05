module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Didin, Vsevolod Voronov, "The
   chromatic number of Euclidean space with dense color classes", arXiv:2607.19946,
   https://arxiv.org/abs/2607.19946. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SmallUnitDistance.DenseColoring
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.Analysis.Real.Cardinality
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.SetTheory.Cardinal.Continuum
import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental

/-!
# Shared Foundations, Dense Color Classes, and Algebraically Independent Nets

Paper-level foundational bridges and technical infrastructure for the formalization of
Didin and Voronov (2026), *"The chromatic number of Euclidean space with dense color classes"*
(`arXiv:2607.19946`):

1. **Color classes, unit spheres, and metric-subset coloring bridges**: `colorClass`,
   `unitSphereAt`, `everywhereDenseColoring_iff_dense_colorClass`, and
   `chromaticNumber_subset_le_denseUnitChromaticNumber`.
2. **Open-infinite separability lemmas**: `isOpen_infinite_piLp`, `isOpen_infinite_euclidean`,
   `isOpen_infinite_pi`, and direct cover-to-chromatic-number corollaries on `EuclideanSpace` and
   `PiLp`.
3. **Coordinate algebraic independence and dense algebraically independent nets**:
   `coordUnion`, `CoordAlgIndep`, `IndexedCoordsAlgIndep`, countability of algebraic elements over
   countable subfields of `ℝ`, existence of countable dense subsets `X ⊂ ℝ^n` with algebraically
   independent coordinates (`exists_countable_dense_indexedCoordsAlgIndep`), and finite dense
   partitioning (`exists_partition_dense_subsets`).

## Main declarations

- `Papers.arxiv_2607_19946.colorClass`, `Papers.arxiv_2607_19946.unitSphereAt`,
  `Papers.arxiv_2607_19946.everywhereDenseColoring_iff_dense_colorClass`,
  `Papers.arxiv_2607_19946.chromaticNumber_subset_le_denseUnitChromaticNumber`
- `Papers.arxiv_2607_19946.isOpen_infinite_piLp`,
  `Papers.arxiv_2607_19946.isOpen_infinite_euclidean`,
  `Papers.arxiv_2607_19946.isOpen_infinite_pi`
- `Papers.arxiv_2607_19946.coordUnion`, `Papers.arxiv_2607_19946.CoordAlgIndep`,
  `Papers.arxiv_2607_19946.IndexedCoordsAlgIndep`,
  `Papers.arxiv_2607_19946.exists_transcendental_in_Ioo`,
  `Papers.arxiv_2607_19946.exists_countable_dense_indexedCoordsAlgIndep`,
  `Papers.arxiv_2607_19946.exists_partition_dense_subsets`

## Source correspondence

- `main.tex:51-90`: color classes, properness, everywhere density, `χ_ed(M)`, and `χ(M) ≤ χ_ed(M)`.
- `main.tex:157-170`: coordinate algebraic independence over `ℚ` and existence of countable
  everywhere-dense (and `ε`-net) sets in `ℝ^n` with algebraically independent coordinates.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_19946

open SimpleGraph
open scoped ENNReal Cardinal IntermediateField

/-! ### 1. Color Classes, Unit Spheres, and Chromatic Bridges -/

section ColorClasses

/-- The color class `{x : M | c x = i}` determined by a coloring `c : M → α` and color `i`. -/
def colorClass {M α : Type*} (c : M → α) (i : α) : Set M :=
  {x : M | c x = i}

/-- Definitional expansion of `colorClass`. -/
theorem colorClass_def {M α : Type*} (c : M → α) (i : α) :
    colorClass c i = {x : M | c x = i} := rfl

/-- Membership in `colorClass`. -/
@[simp, grind =]
theorem mem_colorClass_iff {M α : Type*} {c : M → α} {i : α} {x : M} :
    x ∈ colorClass c i ↔ c x = i := Iff.rfl

/-- Everywhere density of `c` in `X` holds iff every color class `colorClass c i` is dense. -/
theorem everywhereDenseColoring_iff_dense_colorClass {X α : Type*} [TopologicalSpace X]
    (c : X → α) :
    IsEverywhereDenseColoring c ↔ ∀ i : α, Dense (colorClass c i) := Iff.rfl

/-- The unit sphere `{y : E | Dist.dist x y = 1}` centered at `x` in a metric space `E`. -/
def unitSphereAt {E : Type*} [MetricSpace E] (x : E) : Set E :=
  {y : E | Dist.dist x y = 1}

/-- Definitional expansion of `unitSphereAt`. -/
theorem unitSphereAt_def {E : Type*} [MetricSpace E] (x : E) :
    unitSphereAt x = {y : E | Dist.dist x y = 1} := rfl

/-- Membership in `unitSphereAt`. -/
@[simp, grind =]
theorem mem_unitSphereAt_iff {E : Type*} [MetricSpace E] {x y : E} :
    y ∈ unitSphereAt x ↔ Dist.dist x y = 1 := Iff.rfl

/-- Symmetry of unit-sphere membership. -/
theorem mem_unitSphereAt_comm {E : Type*} [MetricSpace E] {x y : E} :
    y ∈ unitSphereAt x ↔ x ∈ unitSphereAt y := by
  simp only [mem_unitSphereAt_iff]
  rw [_root_.dist_comm]

/-- For every subset `M ⊆ E` of a metric space (with induced metric), `χ(G(M)) ≤ χ_ed(M)`. -/
theorem chromaticNumber_subset_le_denseUnitChromaticNumber {E : Type*} [MetricSpace E] (M : Set E) :
    (unitDistGraph M).chromaticNumber ≤ denseUnitChromaticNumber M :=
  chromaticNumber_unitDistGraph_le_denseUnitChromaticNumber M

end ColorClasses

/-! ### 2. Open-Infinite Lemmas for Normed Coordinate Spaces -/

section OpenInfinite

/-- Every nonempty open subset of `PiLp p (fun _ : Fin n ↦ ℝ)` (`1 ≤ p`, `0 < n`) is infinite. -/
theorem isOpen_infinite_piLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} (hn : 0 < n)
    {U : Set (PiLp p (fun _ : Fin n ↦ ℝ))} (hUo : IsOpen U) (hUne : U.Nonempty) :
    U.Infinite := by
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo x hx
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : PiLp p (fun _ : Fin n ↦ ℝ) := (WithLp.equiv p (Fin n → ℝ)).symm (Pi.single i₀ 1)
  have he₀ : e₀ ≠ 0 := by
    intro hzero
    have h0 := congrArg (fun v : PiLp p (fun _ : Fin n ↦ ℝ) ↦ v i₀) hzero
    simp [e₀] at h0
  have he₀_pos : 0 < ‖e₀‖ := norm_pos_iff.mpr he₀
  let φ : ℝ → PiLp p (fun _ : Fin n ↦ ℝ) := fun t ↦ x + t • e₀
  have hφ_inj : Function.Injective φ := by
    intro t₁ t₂ h
    have hsub : (t₁ - t₂) • e₀ = 0 := by
      have h'' := add_left_cancel h
      rw [sub_smul, h'', sub_self]
    rcases smul_eq_zero.mp hsub with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 he₀
  have hsub : φ '' Set.Ioo 0 (r / ‖e₀‖) ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    refine hball ?_
    dsimp only [φ]
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht.1]
    exact (lt_div_iff₀ he₀_pos).mp ht.2
  exact ((Set.Ioo_infinite (div_pos hr he₀_pos)).image hφ_inj.injOn).mono hsub

/-- Every nonempty open subset of `EuclideanSpace ℝ (Fin n)` with `0 < n` is infinite. -/
theorem isOpen_infinite_euclidean {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUne : U.Nonempty) :
    U.Infinite :=
  isOpen_infinite_piLp (p := 2) hn hUo hUne

/-- Every nonempty open subset of `Fin n → ℝ` with `0 < n` is infinite. -/
theorem isOpen_infinite_pi {n : ℕ} (hn : 0 < n)
    {U : Set (Fin n → ℝ)} (hUo : IsOpen U) (hUne : U.Nonempty) :
    U.Infinite := by
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo x hx
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : Fin n → ℝ := Pi.single i₀ 1
  have he₀ : e₀ ≠ 0 := by
    intro hzero
    have h0 := congrFun hzero i₀
    simp [e₀] at h0
  have he₀_pos : 0 < ‖e₀‖ := norm_pos_iff.mpr he₀
  let φ : ℝ → (Fin n → ℝ) := fun t ↦ x + t • e₀
  have hφ_inj : Function.Injective φ := by
    intro t₁ t₂ h
    have hsub : (t₁ - t₂) • e₀ = 0 := by
      have h'' := add_left_cancel h
      rw [sub_smul, h'', sub_self]
    rcases smul_eq_zero.mp hsub with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 he₀
  have hsub : φ '' Set.Ioo 0 (r / ‖e₀‖) ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    refine hball ?_
    dsimp only [φ]
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht.1]
    exact (lt_div_iff₀ he₀_pos).mp ht.2
  exact ((Set.Ioo_infinite (div_pos hr he₀_pos)).image hφ_inj.injOn).mono hsub

/-- Dense unit-distance-free covers in `EuclideanSpace ℝ (Fin n)` (`0 < n`) yield upper bounds on
`denseUnitChromaticNumber (EuclideanSpace ℝ (Fin n))`. -/
theorem denseUnitChromaticNumber_euclidean_le_of_dense_cover {n m : ℕ} (hn : 0 < n)
    (B : Fin m → Set (EuclideanSpace ℝ (Fin n))) (hcov : ⋃ i : Fin m, B i = Set.univ)
    (hdense : ∀ i : Fin m, Dense (B i))
    (hfree : ∀ i : Fin m, ∀ ⦃x y : EuclideanSpace ℝ (Fin n)⦄,
      x ∈ B i → y ∈ B i → Dist.dist x y ≠ 1) :
    denseUnitChromaticNumber (EuclideanSpace ℝ (Fin n)) ≤ m :=
  denseUnitChromaticNumber_le_of_dense_cover
    (fun _ hUo hUne ↦ isOpen_infinite_euclidean hn hUo hUne) B hcov hdense hfree

/-- Dense unit-distance-free covers in `PiLp p (fun _ : Fin n ↦ ℝ)` (`1 ≤ p`, `0 < n`) yield
upper bounds on `denseUnitChromaticNumber (PiLp p (fun _ : Fin n ↦ ℝ))`. -/
theorem denseUnitChromaticNumber_piLp_le_of_dense_cover {p : ℝ≥0∞} [Fact (1 ≤ p)] {n m : ℕ}
    (hn : 0 < n) (B : Fin m → Set (PiLp p (fun _ : Fin n ↦ ℝ)))
    (hcov : ⋃ i : Fin m, B i = Set.univ) (hdense : ∀ i : Fin m, Dense (B i))
    (hfree : ∀ i : Fin m, ∀ ⦃x y : PiLp p (fun _ : Fin n ↦ ℝ)⦄,
      x ∈ B i → y ∈ B i → Dist.dist x y ≠ 1) :
    denseUnitChromaticNumber (PiLp p (fun _ : Fin n ↦ ℝ)) ≤ m :=
  denseUnitChromaticNumber_le_of_dense_cover (fun _ hUo hUne ↦ isOpen_infinite_piLp hn hUo hUne)
    B hcov hdense hfree

end OpenInfinite

/-! ### 3. Coordinate Algebraic Independence and Dense Nets -/

section AlgebraicIndependence

/-- The union of coordinate projections of a subset `X ⊆ Fin n → ℝ`. -/
def coordUnion {n : ℕ} (X : Set (Fin n → ℝ)) : Set ℝ :=
  ⋃ i : Fin n, (fun x : Fin n → ℝ ↦ x i) '' X

/-- Definitional expansion of `coordUnion`. -/
theorem coordUnion_def {n : ℕ} (X : Set (Fin n → ℝ)) :
    coordUnion X = ⋃ i : Fin n, (fun x : Fin n → ℝ ↦ x i) '' X := rfl

/-- Membership in `coordUnion`. -/
@[simp, grind =]
theorem mem_coordUnion_iff {n : ℕ} {X : Set (Fin n → ℝ)} {r : ℝ} :
    r ∈ coordUnion X ↔ ∃ x ∈ X, ∃ i : Fin n, x i = r := by
  simp only [coordUnion, Set.mem_iUnion, Set.mem_image]
  exact ⟨fun ⟨i, x, hx, hxi⟩ ↦ ⟨x, hx, i, hxi⟩, fun ⟨x, hx, i, hxi⟩ ↦ ⟨i, x, hx, hxi⟩⟩

/-- Coordinate algebraic independence over `ℚ` as defined via the union of projections of `X`. -/
def CoordAlgIndep {n : ℕ} (X : Set (Fin n → ℝ)) : Prop :=
  AlgebraicIndependent ℚ ((↑) : coordUnion X → ℝ)

/-- Definitional expansion of `CoordAlgIndep`. -/
theorem coordAlgIndep_def {n : ℕ} (X : Set (Fin n → ℝ)) :
    CoordAlgIndep X = AlgebraicIndependent ℚ ((↑) : coordUnion X → ℝ) := rfl

/-- Indexed coordinate algebraic independence over `ℚ`, requiring all pairs `(x, i) ∈ X × Fin n`
to yield pairwise distinct algebraically independent coordinates. -/
def IndexedCoordsAlgIndep {n : ℕ} (X : Set (Fin n → ℝ)) : Prop :=
  AlgebraicIndependent ℚ (fun p : X × Fin n ↦ (p.1 : Fin n → ℝ) p.2)

/-- Definitional expansion of `IndexedCoordsAlgIndep`. -/
theorem indexedCoordsAlgIndep_def {n : ℕ} (X : Set (Fin n → ℝ)) :
    IndexedCoordsAlgIndep X =
      AlgebraicIndependent ℚ (fun p : X × Fin n ↦ (p.1 : Fin n → ℝ) p.2) := rfl

/-- Indexed coordinate algebraic independence passes downward to subsets. -/
theorem IndexedCoordsAlgIndep.mono {n : ℕ} {X Y : Set (Fin n → ℝ)}
    (hX : IndexedCoordsAlgIndep X) (hYX : Y ⊆ X) :
    IndexedCoordsAlgIndep Y := by
  let incl : Y × Fin n → X × Fin n := fun p ↦ (⟨p.1.1, hYX p.1.2⟩, p.2)
  have hinj : Function.Injective incl := by
    rintro ⟨⟨y₁, hy₁⟩, i₁⟩ ⟨⟨y₂, hy₂⟩, i₂⟩ h
    simp only [incl, Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) h.2
  exact hX.comp incl hinj

/-- Indexed coordinate algebraic independence implies `CoordAlgIndep`. -/
theorem IndexedCoordsAlgIndep.coordAlgIndep {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IndexedCoordsAlgIndep X) : CoordAlgIndep X := by
  let f : X × Fin n → ℝ := fun p ↦ (p.1 : Fin n → ℝ) p.2
  have hrange : Set.range f = coordUnion X := by
    ext r
    simp only [Set.mem_range, Prod.exists, Subtype.exists, f, mem_coordUnion_iff]
    exact ⟨fun ⟨x, hx, i, hxi⟩ ↦ ⟨x, hx, i, hxi⟩, fun ⟨x, hx, i, hxi⟩ ↦ ⟨x, hx, i, hxi⟩⟩
  rw [coordAlgIndep_def, ← hrange]
  exact (algebraicIndependent_subtype_range hX.injective).mpr hX

private noncomputable def closureStep (s : Set ℝ) : ℕ → Set ℝ
  | 0 => s ∪ {0, 1}
  | k + 1 =>
      let prev := closureStep s k
      prev ∪ Set.image2 (· + ·) prev prev ∪ Set.image2 (· * ·) prev prev ∪
        ((fun x ↦ -x) '' prev) ∪ ((fun x ↦ x⁻¹) '' prev)

private theorem closureStep_mono (s : Set ℝ) {m k : ℕ} (hmk : m ≤ k) :
    closureStep s m ⊆ closureStep s k := by
  induction hmk with
  | refl => exact Set.Subset.rfl
  | step _ ih =>
      intro x hx
      exact Or.inl (Or.inl (Or.inl (Or.inl (ih hx))))

private theorem closureStep_countable {s : Set ℝ} (hs : s.Countable) (k : ℕ) :
    (closureStep s k).Countable := by
  induction k with
  | zero => exact hs.union (Set.toFinite ({0, 1} : Set ℝ)).countable
  | succ k ih =>
      exact (((ih.union (Set.Countable.image2 ih ih (· + ·))).union
        (Set.Countable.image2 ih ih (· * ·))).union (ih.image _)).union (ih.image _)

/-- The subfield of `ℝ` generated by a countable subset is countable. -/
theorem countable_subfieldClosure {s : Set ℝ} (hs : s.Countable) :
    Countable (Subfield.closure s) := by
  let U : Set ℝ := ⋃ k : ℕ, closureStep s k
  have hU_count : U.Countable := Set.countable_iUnion (closureStep_countable hs)
  let K : Subfield ℝ :=
    { carrier := U
      zero_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Set.mem_insert 0 _)⟩
      one_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Set.mem_insert_of_mem 0 rfl)⟩
      add_mem' := by
        rintro x y hx hy
        obtain ⟨kx, hkx⟩ := Set.mem_iUnion.mp hx
        obtain ⟨ky, hky⟩ := Set.mem_iUnion.mp hy
        let k := max kx ky
        have hx' : x ∈ closureStep s k := closureStep_mono s (le_max_left kx ky) hkx
        have hy' : y ∈ closureStep s k := closureStep_mono s (le_max_right kx ky) hky
        refine Set.mem_iUnion.mpr ⟨k + 1, ?_⟩
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx', y, hy', rfl⟩)))
      neg_mem' := by
        rintro x hx
        obtain ⟨kx, hkx⟩ := Set.mem_iUnion.mp hx
        refine Set.mem_iUnion.mpr ⟨kx + 1, ?_⟩
        exact Or.inl (Or.inr ⟨x, hkx, rfl⟩)
      mul_mem' := by
        rintro x y hx hy
        obtain ⟨kx, hkx⟩ := Set.mem_iUnion.mp hx
        obtain ⟨ky, hky⟩ := Set.mem_iUnion.mp hy
        let k := max kx ky
        have hx' : x ∈ closureStep s k := closureStep_mono s (le_max_left kx ky) hkx
        have hy' : y ∈ closureStep s k := closureStep_mono s (le_max_right kx ky) hky
        refine Set.mem_iUnion.mpr ⟨k + 1, ?_⟩
        exact Or.inl (Or.inl (Or.inr ⟨x, hx', y, hy', rfl⟩))
      inv_mem' := by
        rintro x hx
        obtain ⟨kx, hkx⟩ := Set.mem_iUnion.mp hx
        refine Set.mem_iUnion.mpr ⟨kx + 1, ?_⟩
        exact Or.inr ⟨x, hkx, rfl⟩ }
  have hsK : s ⊆ K := fun x hx ↦ Set.mem_iUnion.mpr ⟨0, Or.inl hx⟩
  have hsub : (Subfield.closure s : Set ℝ) ⊆ U := Subfield.closure_le.mpr hsK
  exact (hU_count.mono hsub).to_subtype

/-- For any countable field `K` with a `K`-algebra structure on `ℝ` and any nonempty open interval
`(a, b)`, there exists `x ∈ Set.Ioo a b` transcendental over `K`. -/
theorem exists_transcendental_in_Ioo (K : Type*) [Field K] [Countable K] [Algebra K ℝ]
    {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Set.Ioo a b, Transcendental K x := by
  classical
  let A : Set ℝ := {x : ℝ | ¬ Transcendental K x}
  have hpoly_count : Countable (Polynomial K) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact Polynomial.cardinalMk_le_max.trans
      (max_le (Cardinal.mk_le_aleph0_iff.mpr ‹Countable K›) le_rfl)
  have hA_sub : A ⊆ ⋃ p ∈ {p : Polynomial K | p ≠ 0},
      ((p.map (algebraMap K ℝ)).roots.toFinset : Set ℝ) := by
    intro x hx
    have hnot : ¬ ∀ p : Polynomial K, Polynomial.aeval x p = 0 → p = 0 := by
      simpa [A, transcendental_iff] using hx
    push Not at hnot
    obtain ⟨p, hpeval, hp0⟩ := hnot
    refine Set.mem_iUnion₂.mpr ⟨p, hp0, ?_⟩
    have hmap0 : p.map (algebraMap K ℝ) ≠ 0 :=
      Polynomial.map_ne_zero (f := algebraMap K ℝ) hp0
    have hroot : (p.map (algebraMap K ℝ)).IsRoot x := by
      simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using hpeval
    exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hmap0).mpr hroot))
  have hA_count : A.Countable := by
    refine Set.Countable.mono hA_sub ?_
    exact (Set.countable_univ.mono (Set.subset_univ _)).biUnion fun p _ ↦
      (Finset.finite_toSet _).countable
  have hIoo_uncount : ¬ (Set.Ioo a b).Countable := by
    intro hc
    have hle : #(Set.Ioo a b) ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.mpr hc
    rw [Cardinal.mk_Ioo_real hab] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
  by_contra hnone
  push Not at hnone
  exact hIoo_uncount (hA_count.mono fun x hx ↦ hnone x hx)

private noncomputable def algIndepPrefix (n : ℕ) (hn : 0 < n)
    (enum : ℕ → (Fin n → ℚ) × ℕ) :
    ∀ m : ℕ, {f : Fin m → ℝ //
      AlgebraicIndependent ℚ f ∧
      ∀ j : Fin m,
        let p := enum (j.1 / n)
        let i : Fin n := ⟨j.1 % n, Nat.mod_lt j.1 hn⟩
        f j ∈ Set.Ioo ((p.1 i : ℝ) - 1 / ((p.2 : ℝ) + 1))
                      ((p.1 i : ℝ) + 1 / ((p.2 : ℝ) + 1))}
  | 0 => ⟨Fin.elim0,
      by
        have heq : (Fin.elim0 : Fin 0 → ℝ) = ((↑) : (∅ : Set ℝ) → ℝ) ∘
            (Equiv.equivOfIsEmpty (Fin 0) (∅ : Set ℝ)) := funext fun j ↦ Fin.elim0 j
        rw [heq, algebraicIndependent_equiv]
        exact algebraicIndependent_empty,
      fun j ↦ Fin.elim0 j⟩
  | m + 1 =>
      let prev := algIndepPrefix n hn enum m
      let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range prev.1)
      have hK_count : Countable K := by
        let s : Set ℝ := Set.range (algebraMap ℚ ℝ) ∪ Set.range prev.1
        have hs : s.Countable := (Set.countable_range _).union (Set.countable_range _)
        have hcs := countable_subfieldClosure hs
        have hsub : (K : Set ℝ) = (Subfield.closure s : Set ℝ) := by
          change (K.toSubfield : Set ℝ) = _
          rw [IntermediateField.adjoin_toSubfield]
        exact (hcs.to_set.mono hsub.le).to_subtype
      let p := enum (m / n)
      let i : Fin n := ⟨m % n, Nat.mod_lt m hn⟩
      let r : ℝ := 1 / ((p.2 : ℝ) + 1)
      have hr : 0 < r := by positivity
      have hab : (p.1 i : ℝ) - r < (p.1 i : ℝ) + r := by linarith
      let hex := exists_transcendental_in_Ioo K hab
      let x : ℝ := hex.choose
      have hx_mem : x ∈ Set.Ioo ((p.1 i : ℝ) - r) ((p.1 i : ℝ) + r) := hex.choose_spec.1
      have hx_tr : Transcendental K x := hex.choose_spec.2
      ⟨Fin.snoc (α := fun _ ↦ ℝ) prev.1 x,
        by
          have hx_alg : Transcendental (Algebra.adjoin ℚ (Set.range prev.1)) x :=
            (IntermediateField.transcendental_adjoin_iff).mp hx_tr
          have hopt : AlgebraicIndependent ℚ (fun o : Option (Fin m) ↦ o.elim x prev.1) :=
            (AlgebraicIndependent.option_iff_transcendental prev.2.1 x).mpr hx_alg
          let e : Fin (m + 1) ≃ Option (Fin m) :=
            { toFun := Fin.lastCases none some
              invFun := fun o ↦ o.elim (Fin.last m) Fin.castSucc
              left_inv := fun j ↦ by
                refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;> simp
              right_inv := fun o ↦ by
                rcases o with _ | j₀ <;> simp }
          have hcomp : Fin.snoc (α := fun _ ↦ ℝ) prev.1 x =
              (fun o : Option (Fin m) ↦ o.elim x prev.1) ∘ e := by
            ext j
            refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;> simp [e]
          rw [hcomp]
          exact (algebraicIndependent_equiv e).mpr hopt,
        fun j ↦ by
          refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simpa [r] using hx_mem
          · simpa using prev.2.2 j₀⟩

private theorem algIndepPrefix_le (n : ℕ) (hn : 0 < n)
    (enum : ℕ → (Fin n → ℚ) × ℕ) {M N : ℕ} (hMN : M ≤ N) (j : ℕ) (hjM : j < M) :
    (algIndepPrefix n hn enum N).1 ⟨j, lt_of_lt_of_le hjM hMN⟩ =
      (algIndepPrefix n hn enum M).1 ⟨j, hjM⟩ := by
  induction hMN with
  | refl => rfl
  | @step K hMK ih =>
      have hjK : j < K := lt_of_lt_of_le hjM hMK
      have hcast : (⟨j, Nat.lt_succ_of_lt hjK⟩ : Fin (K + 1)) =
          (⟨j, hjK⟩ : Fin K).castSucc := rfl
      change Fin.snoc (α := fun _ ↦ ℝ) (algIndepPrefix n hn enum K).1 _
        ⟨j, Nat.lt_succ_of_lt hjK⟩ = _
      rw [hcast, Fin.snoc_castSucc, ih]

/-- There exists a countable everywhere-dense subset `X ⊆ Fin n → ℝ` whose indexed coordinates
`X × Fin n → ℝ` are algebraically independent over `ℚ`. -/
theorem exists_countable_dense_indexedCoordsAlgIndep (n : ℕ) :
    ∃ X : Set (Fin n → ℝ), X.Countable ∧ Dense X ∧ IndexedCoordsAlgIndep X := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let U0 : Set (Fin 0 → ℝ) := Set.univ
    refine ⟨U0, Set.finite_univ.countable, dense_univ, ?_⟩
    have heq : (fun p : U0 × Fin 0 ↦ (p.1 : Fin 0 → ℝ) p.2) =
        ((↑) : (∅ : Set ℝ) → ℝ) ∘ (Equiv.equivOfIsEmpty _ (∅ : Set ℝ)) :=
      funext fun ⟨_, i⟩ ↦ Fin.elim0 i
    rw [indexedCoordsAlgIndep_def, heq, algebraicIndependent_equiv]
    exact algebraicIndependent_empty
  obtain ⟨enum, henum⟩ := exists_surjective_nat ((Fin n → ℚ) × ℕ)
  let seq : ℕ → ℝ := fun t ↦ (algIndepPrefix n hn enum (t + 1)).1 ⟨t, Nat.lt_succ_self t⟩
  have hseq_indep : AlgebraicIndependent ℚ seq := by
    rw [algebraicIndependent_iff]
    intro p hp
    let M : ℕ := p.vars.sup id + 1
    let f : ℕ → MvPolynomial (Fin M) ℚ := fun v ↦
      if hv : v < M then MvPolynomial.X ⟨v, hv⟩ else 0
    have hpre : ∃ q : MvPolynomial (Fin M) ℚ, MvPolynomial.rename Fin.val q = p := by
      refine ⟨MvPolynomial.bind₁ f p, ?_⟩
      have hcomp : ∀ r : MvPolynomial ℕ ℚ,
          MvPolynomial.rename Fin.val (MvPolynomial.bind₁ f r) =
            MvPolynomial.eval₂ MvPolynomial.C (fun v ↦ MvPolynomial.rename Fin.val (f v)) r := by
        intro r
        induction r using MvPolynomial.induction_on with
        | C a => rw [MvPolynomial.bind₁_C_right, MvPolynomial.rename_C, MvPolynomial.eval₂_C]
        | add a b iha ihb => simp [iha, ihb]
        | mul_X a v iha => simp [iha, MvPolynomial.bind₁_X_right]
      rw [hcomp p]
      have hcongr : MvPolynomial.eval₂ MvPolynomial.C
          (fun v ↦ MvPolynomial.rename Fin.val (f v)) p =
          MvPolynomial.eval₂ MvPolynomial.C MvPolynomial.X p := by
        refine MvPolynomial.eval₂_congr MvPolynomial.C
          (fun v ↦ MvPolynomial.rename Fin.val (f v)) MvPolynomial.X fun {v c} hv hc ↦ ?_
        have hv_vars : v ∈ p.vars := by
          rw [MvPolynomial.mem_vars_iff_mem_support]
          exact ⟨c, MvPolynomial.mem_support_iff.mpr hc, hv⟩
        have hv_lt : v < M := Nat.lt_succ_of_le (Finset.le_sup (f := id) hv_vars)
        simp [f, hv_lt]
      rw [hcongr, MvPolynomial.eval₂_eta]
    obtain ⟨q, hq_ren⟩ := hpre
    have hseqM : (seq ∘ Fin.val) = (algIndepPrefix n hn enum M).1 := by
      ext j
      exact (algIndepPrefix_le n hn enum (Nat.succ_le_of_lt j.2) j.1 (Nat.lt_succ_self j.1)).symm
    have hq0 : MvPolynomial.aeval (algIndepPrefix n hn enum M).1 q = 0 := by
      rw [← hseqM]
      rw [← hq_ren, MvPolynomial.aeval_rename] at hp
      exact hp
    have hq_eq : q = 0 :=
      algebraicIndependent_iff.mp (algIndepPrefix n hn enum M).2.1 q hq0
    rw [← hq_ren, hq_eq, map_zero]
  let pt : ℕ → (Fin n → ℝ) := fun k i ↦ seq (k * n + i.1)
  have hpair_inj : Function.Injective (fun p : ℕ × Fin n ↦ p.1 * n + p.2.1) := by
    rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ heq
    have hdiv : (k₁ * n + i₁.1) / n = (k₂ * n + i₂.1) / n := congrArg (· / n) heq
    have hmod : (k₁ * n + i₁.1) % n = (k₂ * n + i₂.1) % n := congrArg (· % n) heq
    rw [mul_comm k₁ n, Nat.mul_add_div hn, Nat.div_eq_of_lt i₁.2, Nat.add_zero,
        mul_comm k₂ n, Nat.mul_add_div hn, Nat.div_eq_of_lt i₂.2, Nat.add_zero] at hdiv
    rw [mul_comm k₁ n, Nat.mul_add_mod, Nat.mod_eq_of_lt i₁.2,
        mul_comm k₂ n, Nat.mul_add_mod, Nat.mod_eq_of_lt i₂.2] at hmod
    exact Prod.ext hdiv (Fin.ext hmod)
  have hpt_alg : AlgebraicIndependent ℚ (fun p : ℕ × Fin n ↦ pt p.1 p.2) :=
    hseq_indep.comp (fun p : ℕ × Fin n ↦ p.1 * n + p.2.1) hpair_inj
  have hpt_inj : Function.Injective pt := by
    intro k₁ k₂ heq
    have hi : (fun p : ℕ × Fin n ↦ pt p.1 p.2) (k₁, ⟨0, hn⟩) =
        (fun p : ℕ × Fin n ↦ pt p.1 p.2) (k₂, ⟨0, hn⟩) := congrFun heq ⟨0, hn⟩
    exact congrArg Prod.fst (hpt_alg.injective hi)
  let X : Set (Fin n → ℝ) := Set.range pt
  refine ⟨X, Set.countable_range pt, ?_, ?_⟩
  · refine Metric.dense_iff.mpr fun y ε hε ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 2)
    have hrat_i : ∀ i : Fin n, ∃ q : ℚ, |y i - (q : ℝ)| < ε / 2 := fun i ↦ by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (y i) (by positivity : 0 < ε / 2))
      obtain ⟨q', hq1', hq2'⟩ := exists_rat_btwn (by linarith : y i - ε / 2 < y i + ε / 2)
      exact ⟨q', abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
    let q : Fin n → ℚ := fun i ↦ (hrat_i i).choose
    have hq_bound : ∀ i : Fin n, |y i - (q i : ℝ)| < ε / 2 := fun i ↦ (hrat_i i).choose_spec
    obtain ⟨k, hk⟩ := henum (q, m)
    have hmemX : pt k ∈ X := ⟨k, rfl⟩
    refine ⟨pt k, ?_, hmemX⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    have hmem := (algIndepPrefix n hn enum (k * n + i.1 + 1)).2.2
      ⟨k * n + i.1, Nat.lt_succ_self _⟩
    have hdiv : (k * n + i.1) / n = k := by
      rw [mul_comm k n, Nat.mul_add_div hn, Nat.div_eq_of_lt i.2, Nat.add_zero]
    have hmod : ⟨(k * n + i.1) % n, Nat.mod_lt _ hn⟩ = i := by
      ext; simp [mul_comm k n, Nat.mod_eq_of_lt i.2]
    dsimp only at hmem
    rw [hdiv, hmod, hk] at hmem
    have hpt_mem : |pt k i - (q i : ℝ)| < 1 / ((m : ℝ) + 1) := by
      rw [abs_sub_lt_iff]
      exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    rw [Real.dist_eq, abs_sub_comm]
    calc |y i - pt k i| ≤ |y i - (q i : ℝ)| + |(q i : ℝ) - pt k i| := abs_sub_le _ _ _
      _ = |y i - (q i : ℝ)| + |pt k i - (q i : ℝ)| := by rw [abs_sub_comm (q i : ℝ)]
      _ < ε / 2 + 1 / ((m : ℝ) + 1) := add_lt_add (hq_bound i) hpt_mem
      _ < ε / 2 + ε / 2 := by gcongr
      _ = ε := add_halves ε
  · let fwd : ℕ → ↥X := fun k ↦ ⟨pt k, k, rfl⟩
    let eX : (↥X × Fin n) ≃ (ℕ × Fin n) :=
      Equiv.prodCongr (Equiv.ofBijective fwd
        ⟨fun k₁ k₂ h ↦ hpt_inj (congrArg Subtype.val h),
         fun ⟨_, k, rfl⟩ ↦ ⟨k, rfl⟩⟩).symm (Equiv.refl _)
    have hfun : (fun p : X × Fin n ↦ (p.1 : Fin n → ℝ) p.2) =
        (fun p : ℕ × Fin n ↦ pt p.1 p.2) ∘ eX := by
      ext p
      rcases p with ⟨⟨x, k, rfl⟩, i⟩
      have heq : (Equiv.ofBijective fwd
          ⟨fun k₁ k₂ h ↦ hpt_inj (congrArg Subtype.val h),
           fun ⟨_, k, rfl⟩ ↦ ⟨k, rfl⟩⟩).symm ⟨pt k, k, rfl⟩ = k :=
        (Equiv.ofBijective fwd _).symm_apply_apply k
      simp [eX, heq]
    rw [indexedCoordsAlgIndep_def, hfun]
    exact (algebraicIndependent_equiv eX).mpr hpt_alg

/-- Transport `exists_countable_dense_indexedCoordsAlgIndep` along `WithLp.ofLp` to obtain a
countable everywhere-dense subset of `PiLp p (fun _ : Fin n ↦ ℝ)` whose underlying vectors have
indexed algebraically independent coordinates over `ℚ`. -/
theorem exists_countable_dense_piLp_algIndep (p : ℝ≥0∞) (n : ℕ) :
    ∃ X : Set (PiLp p (fun _ : Fin n ↦ ℝ)),
      X.Countable ∧ Dense X ∧ IndexedCoordsAlgIndep (WithLp.ofLp '' X) := by
  obtain ⟨X₀, hXc, hXd, hXi⟩ := exists_countable_dense_indexedCoordsAlgIndep n
  let e : PiLp p (fun _ : Fin n ↦ ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    PiLp.continuousLinearEquiv p ℝ (fun _ : Fin n ↦ ℝ)
  let X : Set (PiLp p (fun _ : Fin n ↦ ℝ)) := e.symm '' X₀
  refine ⟨X, hXc.image _, ?_, ?_⟩
  · have : X = e ⁻¹' X₀ := by
      ext x
      simp [X, e.symm_apply_eq]
    rw [this]
    exact hXd.preimage e.toHomeomorph.isOpenMap
  · have himg : WithLp.ofLp '' X = X₀ := by
      ext x
      simp [X, e]
    rwa [himg]

private noncomputable def disjointDensePrefix {E : Type*}
    (S : ℕ → Set E) (hS : ∀ N : ℕ, (S N).Infinite) :
    ∀ N : ℕ, {f : Fin N → E // Function.Injective f ∧ ∀ j : Fin N, f j ∈ S j.1}
  | 0 => ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  | N + 1 =>
      let prev := disjointDensePrefix S hS N
      let x : E := ((hS N).sdiff (Set.finite_range prev.1)).nonempty.some
      have hx_mem : x ∈ S N \ Set.range prev.1 :=
        ((hS N).sdiff (Set.finite_range prev.1)).nonempty.some_mem
      ⟨Fin.snoc (α := fun _ ↦ E) prev.1 x, by
        intro i j
        refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
        · refine Fin.lastCases (fun _ ↦ rfl) (fun j₀ hij' ↦ ?_) j
          rw [Fin.snoc_last, Fin.snoc_castSucc] at hij'
          exact absurd ⟨j₀, hij'.symm⟩ hx_mem.2
        · refine Fin.lastCases (fun hij' ↦ ?_) (fun j₀ hij' ↦ ?_) j
          · rw [Fin.snoc_castSucc, Fin.snoc_last] at hij'
            exact absurd ⟨i₀, hij'⟩ hx_mem.2
          · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij'
            exact congrArg Fin.castSucc (prev.2.1 hij'),
        fun j ↦ by
          refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · rw [Fin.snoc_last, Fin.val_last]
            exact hx_mem.1
          · rw [Fin.snoc_castSucc, Fin.val_castSucc]
            exact prev.2.2 j₀⟩

private theorem disjointDensePrefix_le {E : Type*}
    (S : ℕ → Set E) (hS : ∀ N : ℕ, (S N).Infinite) {M N : ℕ} (hMN : M ≤ N)
    (j : ℕ) (hjM : j < M) :
    (disjointDensePrefix S hS N).1 ⟨j, lt_of_lt_of_le hjM hMN⟩ =
      (disjointDensePrefix S hS M).1 ⟨j, hjM⟩ := by
  induction hMN with
  | refl => rfl
  | @step K hMK ih =>
      have hjK : j < K := lt_of_lt_of_le hjM hMK
      have hcast : (⟨j, Nat.lt_succ_of_lt hjK⟩ : Fin (K + 1)) =
          (⟨j, hjK⟩ : Fin K).castSucc := rfl
      change Fin.snoc (α := fun _ ↦ E) (disjointDensePrefix S hS K).1 _
        ⟨j, Nat.lt_succ_of_lt hjK⟩ = _
      rw [hcast, Fin.snoc_castSucc, ih]

/-- Any dense subset `X` of a separable metric space `E` in which every nonempty open subset is
infinite can be partitioned into `m` (`0 < m`) pairwise disjoint dense subsets `Y j ⊆ X`. -/
theorem exists_partition_dense_subsets {E : Type*} [MetricSpace E]
    [TopologicalSpace.SeparableSpace E]
    (hinf : ∀ U : Set E, IsOpen U → U.Nonempty → U.Infinite)
    {X : Set E} (hXd : Dense X) {m : ℕ} (hm : 0 < m) :
    ∃ Y : Fin m → Set E,
      (∀ j : Fin m, Y j ⊆ X) ∧
      (∀ j : Fin m, Dense (Y j)) ∧
      Pairwise (fun i j : Fin m ↦ Disjoint (Y i) (Y j)) := by
  classical
  by_cases hE : IsEmpty E
  · refine ⟨fun _ ↦ ∅, fun _ ↦ Set.empty_subset X, fun _ x ↦ isEmptyElim x, fun _ _ _ ↦ by simp⟩
  rw [not_isEmpty_iff] at hE
  obtain ⟨x₀⟩ := hE
  have : NeZero m := ⟨hm.ne'⟩
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  obtain ⟨b, hb_count, hb_empty, hb_basis⟩ := TopologicalSpace.exists_countable_basis E
  rcases b.eq_empty_or_nonempty with hb_eq | hb_ne
  · exfalso
    obtain ⟨t, ht, _, _⟩ := hb_basis.exists_subset_of_mem_open (Set.mem_univ x₀) isOpen_univ
    rw [hb_eq] at ht
    exact ht
  obtain ⟨W, hW_eq⟩ := hb_count.exists_eq_range hb_ne
  have hW_mem : ∀ k : ℕ, W k ∈ b := fun k ↦ hW_eq ▸ Set.mem_range_self k
  have hW_open : ∀ k : ℕ, IsOpen (W k) := fun k ↦ hb_basis.isOpen (hW_mem k)
  have hW_nonempty : ∀ k : ℕ, (W k).Nonempty := fun k ↦
    Set.nonempty_iff_ne_empty.mpr fun he ↦ hb_empty (he ▸ hW_mem k)
  have hinter_inf : ∀ k : ℕ, (W k ∩ X).Infinite := fun k ↦ by
    intro hfin
    have hcl : IsClosed (W k ∩ X) := hfin.isClosed
    let V : Set E := W k \ (W k ∩ X)
    have hVo : IsOpen V := (hW_open k).sdiff hcl
    have hVinf : V.Infinite := (hinf (W k) (hW_open k) (hW_nonempty k)).sdiff hfin
    obtain ⟨z, hzV, hzX⟩ := hXd.inter_open_nonempty V hVo hVinf.nonempty
    exact hzV.2 ⟨hzV.1, hzX⟩
  let decodePair : ℕ → ℕ × Fin m := fun N ↦ (N.unpair.1, Fin.ofNat m N.unpair.2)
  have hdecode_surj : Function.Surjective decodePair := by
    rintro ⟨k, i⟩
    refine ⟨Nat.pair k i.val, ?_⟩
    simp [decodePair, Nat.unpair_pair, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  let S : ℕ → Set E := fun N ↦ W (decodePair N).1 ∩ X
  have hS_inf : ∀ N : ℕ, (S N).Infinite := fun N ↦ hinter_inf (decodePair N).1
  let p : ℕ → E := fun N ↦ (disjointDensePrefix S hS_inf (N + 1)).1 ⟨N, Nat.lt_succ_self N⟩
  have hp_mem : ∀ N : ℕ, p N ∈ S N := fun N ↦
    (disjointDensePrefix S hS_inf (N + 1)).2.2 ⟨N, Nat.lt_succ_self N⟩
  have hp_inj : Function.Injective p := by
    intro N₁ N₂ heq
    wlog hle : N₁ ≤ N₂ generalizing N₁ N₂
    · exact (this heq.symm (le_of_not_ge hle)).symm
    let pre := disjointDensePrefix S hS_inf (N₂ + 1)
    have h1 : pre.1 ⟨N₁, Nat.lt_succ_of_le hle⟩ = p N₁ :=
      disjointDensePrefix_le S hS_inf (Nat.succ_le_succ hle) N₁ (Nat.lt_succ_self N₁)
    have h2 : pre.1 ⟨N₂, Nat.lt_succ_self N₂⟩ = p N₂ := rfl
    exact congrArg Fin.val (pre.2.1 (h1.trans (heq.trans h2.symm)))
  let Y : Fin m → Set E := fun j ↦ {x : E | ∃ N : ℕ, p N = x ∧ (decodePair N).2 = j}
  refine ⟨Y, ?_, ?_, ?_⟩
  · rintro j x ⟨N, hN, _⟩
    rw [← hN]
    exact (hp_mem N).2
  · intro j
    refine dense_iff_inter_open.mpr fun U hUo ⟨x, hxU⟩ ↦ ?_
    obtain ⟨t, ht_b, _, ht_sub⟩ := hb_basis.exists_subset_of_mem_open hxU hUo
    have ht_range : t ∈ Set.range W := hW_eq ▸ ht_b
    obtain ⟨k, rfl⟩ := ht_range
    obtain ⟨N, hN⟩ := hdecode_surj (k, j)
    refine ⟨p N, ht_sub ?_, ⟨N, rfl, congrArg Prod.snd hN⟩⟩
    have hpW := (hp_mem N).1
    rwa [congrArg Prod.fst hN] at hpW
  · intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨N₁, rfl, hN₁⟩ ⟨N₂, hp₂, hN₂⟩
    obtain rfl : N₂ = N₁ := hp_inj hp₂
    exact hij (hN₁.symm.trans hN₂)

/-- Lower bound on `Algebra.trdeg ℚ K` from an algebraically independent finite family inside an
intermediate field `K : IntermediateField ℚ ℝ`. -/
theorem natCard_le_trdeg_of_mem_intermediateField {ι : Type} [Finite ι]
    {y : ι → ℝ} (hy : AlgebraicIndependent ℚ y) {K : IntermediateField ℚ ℝ}
    (hmem : ∀ i : ι, y i ∈ K) :
    (Nat.card ι : Cardinal) ≤ Algebra.trdeg ℚ K := by
  cases nonempty_fintype ι
  let yK : ι → K := fun i ↦ ⟨y i, hmem i⟩
  have hyK : AlgebraicIndependent ℚ yK := by
    rw [← AlgHom.algebraicIndependent_iff K.val Subtype.val_injective]
    exact hy
  simpa [Cardinal.mk_fintype] using hyK.cardinalMk_le_trdeg

private theorem trdeg_intermediateField_adjoin_le (T : Finset ℝ) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (T : Set ℝ)) ≤ (T.card : Cardinal) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      simp only [Finset.card_empty, Nat.cast_zero]
      have : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ ((∅ : Finset ℝ) : Set ℝ)) := by
        rw [Finset.coe_empty, IntermediateField.adjoin_empty]
        infer_instance
      exact le_of_eq trdeg_eq_zero
  | @insert a T' ha ih =>
      let L : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (T' : Set ℝ)
      let L' : IntermediateField L ℝ := L⟮a⟯
      have hL'_eq : L'.restrictScalars ℚ =
          IntermediateField.adjoin ℚ ((insert a T' : Finset ℝ) : Set ℝ) := by
        rw [IntermediateField.restrictScalars_adjoin_eq_sup, sup_comm,
          ← IntermediateField.adjoin_union, Finset.coe_insert, Set.singleton_union]
      have htr_eq : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
          ((insert a T' : Finset ℝ) : Set ℝ)) = Algebra.trdeg ℚ L' := by
        rw [← hL'_eq]
        rfl
      have hstep : Algebra.trdeg L L' ≤ 1 := by
        by_cases htr : Transcendental L a
        · exact le_of_eq htr.trdeg_adjoin_eq_one
        · have halg : IsAlgebraic L a := not_not.mp htr
          have : FiniteDimensional L L' := IntermediateField.adjoin.finiteDimensional
            (isAlgebraic_iff_isIntegral.mp halg)
          have : Algebra.IsAlgebraic L L' := Algebra.IsAlgebraic.of_finite L L'
          have h0 : Algebra.trdeg L L' = 0 := trdeg_eq_zero
          rw [h0]
          exact zero_le_one
      have hadd := trdeg_add_eq ℚ L (A := L')
      rw [htr_eq, ← hadd, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      exact add_le_add ih hstep

/-- Upper bound on `Algebra.trdeg ℚ` of `IntermediateField.adjoin ℚ ((T ∪ S : Finset ℝ) : Set ℝ)`
when every element of `S` is algebraic over `IntermediateField.adjoin ℚ (T : Set ℝ)`. -/
theorem trdeg_intermediateField_adjoin_union_le (T S : Finset ℝ)
    (halg : ∀ x ∈ S, IsAlgebraic (IntermediateField.adjoin ℚ (T : Set ℝ)) x) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ((T ∪ S : Finset ℝ) : Set ℝ)) ≤
      (T.card : Cardinal) := by
  let K₀ : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (T : Set ℝ)
  let K₁ : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ((T ∪ S : Finset ℝ) : Set ℝ)
  let M : IntermediateField K₀ ℝ := IntermediateField.adjoin K₀ (S : Set ℝ)
  have hfin : FiniteDimensional K₀ M := by
    refine IntermediateField.finiteDimensional_adjoin fun x hx ↦ ?_
    exact isAlgebraic_iff_isIntegral.mp (halg x (Finset.mem_coe.mp hx))
  have halg_K₀_M : Algebra.IsAlgebraic K₀ M := Algebra.IsAlgebraic.of_finite K₀ M
  have htr_K₀_M : Algebra.trdeg K₀ M = 0 := trdeg_eq_zero
  have hM_eq : M.restrictScalars ℚ = K₁ := by
    rw [IntermediateField.restrictScalars_adjoin_eq_sup, ← IntermediateField.adjoin_union]
    simp [K₁, Finset.coe_union]
  have htr_eq : Algebra.trdeg ℚ K₁ = Algebra.trdeg ℚ M := by
    rw [← hM_eq]
    rfl
  have hadd := trdeg_add_eq ℚ K₀ (A := M)
  rw [htr_eq, ← hadd, htr_K₀_M, add_zero]
  exact trdeg_intermediateField_adjoin_le T

end AlgebraicIndependence

end Papers.arxiv_2607_19946
