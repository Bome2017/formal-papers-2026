module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Su Gao, Tianhao Wang, "Strong Marker Sets for Arbitrary Generating Sets", arXiv:2606.15627,
https://arxiv.org/abs/2606.15627. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2606_15627.Prelims

import TauCeti.Analysis.Convex.Intrinsic

/-!
# Convex Polyhedra, Extensions, Cores, Packages, and Lattice Bridges

Core definitions and foundational API for convex polyhedra in $\mathbb{R}^n$
(`EuclideanSpace ℝ (Fin n)`), integer-normal half-spaces, primitive integer vectors, generalized
integer rectangle hulls, $\delta$-extensions, $\delta$-cores, polyhedral packages, line-crossing
predicates, and `ℝ≥0∞`-valued Euclidean set distances.

## Main declarations

- **Integer vector primitivity**: `Papers.arxiv_2606_15627.IsPrimitiveIntVec`,
  `Papers.arxiv_2606_15627.normalizeIntVec`,
  `Papers.arxiv_2606_15627.isPrimitiveIntVec_normalizeIntVec`.
- **Half-space specifications & polyhedra**: `Papers.arxiv_2606_15627.HalfSpaceSpec`,
  `Papers.arxiv_2606_15627.HalfSpaceSpec.toSet`,
  `Papers.arxiv_2606_15627.HalfSpaceSpec.hyperplane`,
  `Papers.arxiv_2606_15627.HalfSpaceSpec.IsIntNormal`,
  `Papers.arxiv_2606_15627.HalfSpaceSpec.neg`,
  `Papers.arxiv_2606_15627.HalfSpaceSpec.translateOutward`,
  `Papers.arxiv_2606_15627.polyhedronOfSpecs`,
  `Papers.arxiv_2606_15627.isConvexPolyhedron_polyhedronOfSpecs`.
- **Bounded polyhedron predicates**: `Papers.arxiv_2606_15627.IsLeMHedron`,
  `Papers.arxiv_2606_15627.IsNDimLeMHedron`,
  `Papers.arxiv_2606_15627.isNDimLeMHedron_iff_nonempty_interior`,
  `Papers.arxiv_2606_15627.IsPolyhedronDim`,
  `Papers.arxiv_2606_15627.IsIntPolyhedronDim`,
  `Papers.arxiv_2606_15627.isNDimLeMHedron_rectHull`.
- **Extensions, cores, packages, and crossing**:
  `Papers.arxiv_2606_15627.polyExtension`, `Papers.arxiv_2606_15627.polyCore`,
  `Papers.arxiv_2606_15627.polyPackage`, `Papers.arxiv_2606_15627.infPolyPackage`,
  `Papers.arxiv_2606_15627.Crosses`, `Papers.arxiv_2606_15627.CrossesPoly`.

## Source correspondence

- `SMLAG.tex` (Section 2.3, lines 301–357):
  - Hyperplanes, half-spaces, and integer normals (lines 303–309):
    `HalfSpaceSpec`, `HalfSpaceSpec.toSet`, `HalfSpaceSpec.hyperplane`,
    `HalfSpaceSpec.IsIntNormal`.
  - Convex polyhedra and $\le m$-hedra (lines 311–323):
    `polyhedronOfSpecs`, `isConvexPolyhedron_polyhedronOfSpecs`,
    `IsLeMHedron`, `IsNDimLeMHedron`, `IsLeMHedron.face`,
    `IsPolyhedronDim`, `IsIntPolyhedronDim`.
  - $\delta$-extension and $\delta$-core (lines 324–335):
    `polyExtension`, `polyCore`, `setEuclidDist` (`Prelims`).
  - Packages and line crossing (lines 336–354):
    `polyPackage`, `infPolyPackage`, `Crosses`, `CrossesPoly`.
  - Polyhedra in $\mathbb{Z}^n$ and $\mathrm{Hull}$ (lines 355–357):
    `intToEuclid`, `rectHull` (`Prelims`), `isNDimLeMHedron_rectHull`.

## Formalization Notes

None.
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace Papers.arxiv_2606_15627

/-! ### 1. Integer Vectors, Primitivity, and Lattice Box Bridges -/

section IntVectors

/-- Inner product with the `i`-th standard unit vector in `EuclideanSpace ℝ (Fin n)`. -/
private lemma inner_single_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪x, EuclideanSpace.single i (1 : ℝ)⟫ = x i := by
  simpa using EuclideanSpace.inner_single_right (𝕜 := ℝ) i (1 : ℝ) x

/-- An integer vector `u : Fin n → ℤ` is **primitive** if it is nonzero and the gcd of its
coordinate absolute values is `1`. -/
def IsPrimitiveIntVec {n : ℕ} (u : Fin n → ℤ) : Prop :=
  u ≠ 0 ∧ Finset.univ.gcd (fun i : Fin n ↦ (u i).natAbs) = 1

lemma isPrimitiveIntVec_def {n : ℕ} (u : Fin n → ℤ) :
    IsPrimitiveIntVec u = (u ≠ 0 ∧ Finset.univ.gcd (fun i : Fin n ↦ (u i).natAbs) = 1) := by
  unfold IsPrimitiveIntVec; rfl

@[simp, grind =] lemma isPrimitiveIntVec_iff {n : ℕ} {u : Fin n → ℤ} :
    IsPrimitiveIntVec u ↔ u ≠ 0 ∧ Finset.univ.gcd (fun i : Fin n ↦ (u i).natAbs) = 1 :=
  Iff.rfl

/-- Negating a primitive integer vector yields a primitive integer vector. -/
lemma IsPrimitiveIntVec.neg {n : ℕ} {u : Fin n → ℤ} (hu : IsPrimitiveIntVec u) :
    IsPrimitiveIntVec (-u) :=
  ⟨neg_ne_zero.mpr hu.1, by simpa only [Pi.neg_apply, Int.natAbs_neg] using hu.2⟩

/-- Normalize an integer vector `u : Fin n → ℤ` by dividing by the gcd of its coordinates. -/
def normalizeIntVec {n : ℕ} (u : Fin n → ℤ) : Fin n → ℤ :=
  fun i ↦ u i / ((Finset.univ.gcd (fun j : Fin n ↦ (u j).natAbs) : ℕ) : ℤ)

lemma normalizeIntVec_def {n : ℕ} (u : Fin n → ℤ) :
    normalizeIntVec u =
      fun i ↦ u i / ((Finset.univ.gcd (fun j : Fin n ↦ (u j).natAbs) : ℕ) : ℤ) := by
  unfold normalizeIntVec; rfl

/-- The coordinate gcd of a nonzero integer vector is strictly positive. -/
lemma gcd_natAbs_pos_of_ne_zero {n : ℕ} {u : Fin n → ℤ} (hu : u ≠ 0) :
    0 < Finset.univ.gcd (fun i : Fin n ↦ (u i).natAbs) := by
  have hne : ∃ i : Fin n, u i ≠ 0 := by
    by_contra hall; push Not at hall; exact hu (funext hall)
  obtain ⟨i, hi⟩ := hne
  exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd (Finset.mem_univ i)) (Int.natAbs_pos.mpr hi)

/-- Multiplying `normalizeIntVec u` by the coordinate gcd recovers `u`. -/
lemma gcd_smul_normalizeIntVec {n : ℕ} (u : Fin n → ℤ) :
    ((Finset.univ.gcd (fun i : Fin n ↦ (u i).natAbs) : ℕ) : ℤ) • normalizeIntVec u = u := by
  ext i
  rw [Pi.smul_apply, smul_eq_mul, normalizeIntVec_def]
  have hdvd : ((Finset.univ.gcd (fun j : Fin n ↦ (u j).natAbs) : ℕ) : ℤ) ∣ u i :=
    Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  exact Int.mul_ediv_cancel' hdvd

/-- Normalizing a nonzero integer vector yields a primitive integer vector. -/
lemma isPrimitiveIntVec_normalizeIntVec {n : ℕ} {u : Fin n → ℤ} (hu : u ≠ 0) :
    IsPrimitiveIntVec (normalizeIntVec u) := by
  let g : ℕ := Finset.univ.gcd (fun i : Fin n ↦ (u i).natAbs)
  have hg : 0 < g := gcd_natAbs_pos_of_ne_zero hu
  have hne : normalizeIntVec u ≠ 0 := fun h0 ↦
    hu (by simpa [h0] using (gcd_smul_normalizeIntVec u).symm)
  refine ⟨hne, Nat.eq_one_of_dvd_one ?_⟩
  have hdiv : ∀ i : Fin n,
      g * Finset.univ.gcd (fun j : Fin n ↦ (normalizeIntVec u j).natAbs) ∣ (u i).natAbs := by
    intro i
    have hmul : u i = (g : ℤ) * normalizeIntVec u i := by
      have := congrFun (gcd_smul_normalizeIntVec u) i
      exact (this.trans rfl).symm
    have hnat : (u i).natAbs = g * (normalizeIntVec u i).natAbs := by
      rw [hmul, Int.natAbs_mul, Int.natAbs_natCast]
    rw [hnat]
    exact Nat.mul_dvd_mul_left g (Finset.gcd_dvd (Finset.mem_univ i))
  obtain ⟨k, hk⟩ := Finset.dvd_gcd fun i _ ↦ hdiv i
  have h1 : Finset.univ.gcd (fun j : Fin n ↦ (normalizeIntVec u j).natAbs) * k = 1 :=
    (Nat.mul_left_cancel hg (by
      calc g * 1 = g := mul_one g
        _ = g * (Finset.univ.gcd (fun j : Fin n ↦ (normalizeIntVec u j).natAbs) * k) := by
          rw [← mul_assoc]; exact hk)).symm
  exact ⟨k, h1.symm⟩

/-- Two primitive integer vectors whose Euclidean embeddings are nonzero scalar multiples agree up
to sign `± 1`. -/
lemma eq_or_eq_neg_of_isPrimitiveIntVec_of_parallel {n : ℕ} {u u' : Fin n → ℤ}
    (hu : IsPrimitiveIntVec u) (hu' : IsPrimitiveIntVec u') {c : ℝ}
    (_ : c ≠ 0) (hpar : intToEuclid u' = c • intToEuclid u) :
    u' = u ∨ u' = -u := by
  have hex : ∃ i₀ : Fin n, u i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hu.1 (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hcoord : ∀ i : Fin n, (u' i : ℝ) = c * (u i : ℝ) := fun i ↦ by
    simpa [intToEuclid_apply] using congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) hpar
  let r : ℚ := (u' i₀ : ℚ) / (u i₀ : ℚ)
  have hr_cast : (r : ℝ) = c := by
    have hu_ne : (u i₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi₀
    simp only [r, Rat.cast_div, Rat.cast_intCast]
    exact (div_eq_iff hu_ne).mpr (hcoord i₀)
  have hq : ∀ i : Fin n, (u' i : ℚ) = r * (u i : ℚ) := fun i ↦ by
    apply Rat.cast_injective (α := ℝ); push_cast; rw [hr_cast]; exact hcoord i
  have hz : ∀ i : Fin n, (r.den : ℤ) * u' i = r.num * u i := fun i ↦ by
    apply Int.cast_injective (α := ℚ); push_cast
    have h1 := congrArg (· * (r.den : ℚ)) (hq i)
    have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
    have hnum_den : r * (r.den : ℚ) = (r.num : ℚ) := by
      nth_rw 1 [← Rat.num_div_den r]
      exact div_mul_cancel₀ _ hden_ne
    calc (r.den : ℚ) * (u' i : ℚ) = (u' i : ℚ) * (r.den : ℚ) := mul_comm _ _
      _ = r * (u i : ℚ) * (r.den : ℚ) := h1
      _ = r * (r.den : ℚ) * (u i : ℚ) := by ring
      _ = (r.num : ℚ) * (u i : ℚ) := by rw [hnum_den]
  have hden_dvd : ∀ i : Fin n, r.den ∣ (u i).natAbs := fun i ↦ by
    have hd2 : r.den ∣ (r.num * u i).natAbs := by
      simpa [Int.natAbs_natCast] using Int.natCast_dvd.mp ⟨u' i, (hz i).symm⟩
    rw [Int.natAbs_mul] at hd2
    exact r.reduced.symm.dvd_of_dvd_mul_left hd2
  have hden_one : r.den = 1 := by
    have h1 : r.den ∣ Finset.univ.gcd (fun i : Fin n ↦ (u i).natAbs) :=
      Finset.dvd_gcd fun i _ ↦ hden_dvd i
    rw [hu.2] at h1; exact Nat.dvd_one.mp h1
  have hnum_abs : r.num.natAbs = 1 := by
    have hnum_dvd : ∀ i : Fin n, r.num.natAbs ∣ (u' i).natAbs := fun i ↦
      Int.natAbs_dvd_natAbs.mpr ⟨u i, by simpa [hden_one] using hz i⟩
    have h1 : r.num.natAbs ∣ Finset.univ.gcd (fun i : Fin n ↦ (u' i).natAbs) :=
      Finset.dvd_gcd fun i _ ↦ hnum_dvd i
    rw [hu'.2] at h1; exact Nat.dvd_one.mp h1
  rcases Int.natAbs_eq_iff.mp hnum_abs with hpos | hneg
  · left; ext i; simpa [hden_one, hpos] using hz i
  · right; ext i; simpa [hden_one, hneg] using hz i

end IntVectors

/-! ### 2. Half-Space Specifications and Polyhedra -/

section HalfSpaceAndPolyhedron

/-- Specification of a closed affine half-space `{x | ⟪x - point, normal⟫ ≤ 0}` in
`EuclideanSpace ℝ (Fin n)` with nonzero outward normal vector. -/
@[ext]
structure HalfSpaceSpec (n : ℕ) where
  /-- A base point lying on the bounding hyperplane. -/
  point : EuclideanSpace ℝ (Fin n)
  /-- The outward normal vector of the half-space. -/
  normal : EuclideanSpace ℝ (Fin n)
  /-- Nondegeneracy condition ensuring the normal vector is nonzero. -/
  normal_ne : normal ≠ 0

/-- The closed half-space cut out by a `HalfSpaceSpec`. -/
def HalfSpaceSpec.toSet {n : ℕ} (h : HalfSpaceSpec n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ⟪x - h.point, h.normal⟫ ≤ 0}

lemma HalfSpaceSpec.toSet_def {n : ℕ} (h : HalfSpaceSpec n) :
    h.toSet = {x | ⟪x - h.point, h.normal⟫ ≤ 0} := by unfold HalfSpaceSpec.toSet; rfl

@[simp, grind =] lemma HalfSpaceSpec.mem_toSet {n : ℕ} {h : HalfSpaceSpec n}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ h.toSet ↔ ⟪x - h.point, h.normal⟫ ≤ 0 := Iff.rfl

/-- The bounding hyperplane `{x | ⟪x - point, normal⟫ = 0}` of a `HalfSpaceSpec`. -/
def HalfSpaceSpec.hyperplane {n : ℕ} (h : HalfSpaceSpec n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ⟪x - h.point, h.normal⟫ = 0}

lemma HalfSpaceSpec.hyperplane_def {n : ℕ} (h : HalfSpaceSpec n) :
    h.hyperplane = {x | ⟪x - h.point, h.normal⟫ = 0} := by unfold HalfSpaceSpec.hyperplane; rfl

@[simp, grind =] lemma HalfSpaceSpec.mem_hyperplane {n : ℕ} {h : HalfSpaceSpec n}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ h.hyperplane ↔ ⟪x - h.point, h.normal⟫ = 0 := Iff.rfl

lemma HalfSpaceSpec.point_mem_hyperplane {n : ℕ} (h : HalfSpaceSpec n) :
    h.point ∈ h.hyperplane := by simp

lemma HalfSpaceSpec.hyperplane_subset_toSet {n : ℕ} (h : HalfSpaceSpec n) :
    h.hyperplane ⊆ h.toSet := fun _ hx ↦ le_of_eq hx

/-- Predicate asserting that the normal vector of a `HalfSpaceSpec` has integer coordinates. -/
def HalfSpaceSpec.IsIntNormal {n : ℕ} (h : HalfSpaceSpec n) : Prop :=
  ∃ v : Fin n → ℤ, ∀ i : Fin n, h.normal i = (v i : ℝ)

lemma HalfSpaceSpec.isIntNormal_def {n : ℕ} (h : HalfSpaceSpec n) :
    h.IsIntNormal = ∃ v : Fin n → ℤ, ∀ i : Fin n, h.normal i = (v i : ℝ) := by
  unfold HalfSpaceSpec.IsIntNormal; rfl

@[simp, grind =] lemma HalfSpaceSpec.isIntNormal_iff {n : ℕ} {h : HalfSpaceSpec n} :
    h.IsIntNormal ↔ ∃ v : Fin n → ℤ, ∀ i : Fin n, h.normal i = (v i : ℝ) := Iff.rfl

lemma HalfSpaceSpec.isIntNormal_iff_eq_intToEuclid {n : ℕ} {h : HalfSpaceSpec n} :
    h.IsIntNormal ↔ ∃ v : Fin n → ℤ, h.normal = intToEuclid v :=
  exists_congr fun v ↦
    ⟨fun hv ↦ by ext i; simpa [intToEuclid_apply] using hv i,
     fun hv i ↦ by rw [hv, intToEuclid_apply]⟩

/-- Reversing the normal vector of a `HalfSpaceSpec` gives the opposite closed half-space. -/
def HalfSpaceSpec.neg {n : ℕ} (h : HalfSpaceSpec n) : HalfSpaceSpec n where
  point := h.point
  normal := -h.normal
  normal_ne := neg_ne_zero.mpr h.normal_ne

@[simp, grind =] lemma HalfSpaceSpec.neg_point {n : ℕ} (h : HalfSpaceSpec n) :
    h.neg.point = h.point := by unfold HalfSpaceSpec.neg; rfl

@[simp, grind =] lemma HalfSpaceSpec.neg_normal {n : ℕ} (h : HalfSpaceSpec n) :
    h.neg.normal = -h.normal := by unfold HalfSpaceSpec.neg; rfl

lemma HalfSpaceSpec.mem_neg_toSet {n : ℕ} {h : HalfSpaceSpec n}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ h.neg.toSet ↔ 0 ≤ ⟪x - h.point, h.normal⟫ := by
  simp [HalfSpaceSpec.mem_toSet, inner_neg_right]

@[simp, grind =] lemma HalfSpaceSpec.neg_hyperplane {n : ℕ} (h : HalfSpaceSpec n) :
    h.neg.hyperplane = h.hyperplane := by ext x; simp

lemma HalfSpaceSpec.IsIntNormal.neg {n : ℕ} {h : HalfSpaceSpec n} (hh : h.IsIntNormal) :
    h.neg.IsIntNormal := by obtain ⟨v, hv⟩ := hh; exact ⟨-v, fun i ↦ by simp [hv i]⟩

lemma HalfSpaceSpec.toSet_inter_neg_toSet {n : ℕ} (h : HalfSpaceSpec n) :
    h.toSet ∩ h.neg.toSet = h.hyperplane := by
  ext x
  rw [Set.mem_inter_iff, HalfSpaceSpec.mem_toSet, HalfSpaceSpec.mem_neg_toSet,
    HalfSpaceSpec.mem_hyperplane]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₁ h₂, fun h₀ ↦ ⟨h₀.le, h₀.ge⟩⟩

/-- Translating a half-space outward along its normal by Euclidean distance `δ`. -/
noncomputable def HalfSpaceSpec.translateOutward {n : ℕ} (δ : ℝ) (h : HalfSpaceSpec n) :
    HalfSpaceSpec n where
  point := h.point + (δ / ‖h.normal‖) • h.normal
  normal := h.normal
  normal_ne := h.normal_ne

@[simp, grind =] lemma HalfSpaceSpec.translateOutward_normal {n : ℕ} (δ : ℝ)
    (h : HalfSpaceSpec n) :
    (h.translateOutward δ).normal = h.normal := by unfold HalfSpaceSpec.translateOutward; rfl

lemma HalfSpaceSpec.mem_translateOutward_toSet {n : ℕ} {δ : ℝ} {h : HalfSpaceSpec n}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ (h.translateOutward δ).toSet ↔ ⟪x - h.point, h.normal⟫ ≤ δ * ‖h.normal‖ := by
  have hnorm_ne : ‖h.normal‖ ≠ 0 := norm_ne_zero_iff.mpr h.normal_ne
  have hsub : x - (h.translateOutward δ).point = (x - h.point) - (δ / ‖h.normal‖) • h.normal := by
    simp [HalfSpaceSpec.translateOutward, sub_add_eq_sub_sub]
  have hcalc : δ / ‖h.normal‖ * ‖h.normal‖ ^ 2 = δ * ‖h.normal‖ := by field_simp
  rw [HalfSpaceSpec.mem_toSet, HalfSpaceSpec.translateOutward_normal, hsub, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hcalc, sub_nonpos]

/-- Continuous affine functional `x ↦ ⟪x - h.point, h.normal⟫` associated to `h`. -/
noncomputable def HalfSpaceSpec.toContinuousAffineMap {n : ℕ} (h : HalfSpaceSpec n) :
    EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ where
  toFun x := ⟪x - h.point, h.normal⟫
  linear := (innerSL ℝ h.normal).toLinearMap
  map_vadd' p v := by
    simp only [vadd_eq_add, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
    rw [add_comm v p, add_sub_right_comm, inner_add_left, real_inner_comm h.normal v]
    ring
  cont := (continuous_id.sub continuous_const).inner continuous_const

@[simp, grind =] lemma HalfSpaceSpec.toContinuousAffineMap_apply {n : ℕ} (h : HalfSpaceSpec n)
    (x : EuclideanSpace ℝ (Fin n)) : h.toContinuousAffineMap x = ⟪x - h.point, h.normal⟫ := by
  unfold HalfSpaceSpec.toContinuousAffineMap; rfl

lemma HalfSpaceSpec.isClosed_toSet {n : ℕ} (h : HalfSpaceSpec n) : IsClosed h.toSet := by
  have heq : h.toSet = (fun x ↦ h.toContinuousAffineMap x) ⁻¹' Iic 0 := by ext; simp
  rw [heq]; exact isClosed_Iic.preimage h.toContinuousAffineMap.continuous

lemma HalfSpaceSpec.convex_toSet {n : ℕ} (h : HalfSpaceSpec n) : Convex ℝ h.toSet := by
  have heq : h.toSet = h.toContinuousAffineMap.toAffineMap ⁻¹' Iic 0 := by ext; simp
  rw [heq]; exact (convex_Iic 0).affine_preimage h.toContinuousAffineMap.toAffineMap

lemma HalfSpaceSpec.isClosed_hyperplane {n : ℕ} (h : HalfSpaceSpec n) : IsClosed h.hyperplane := by
  have heq : h.hyperplane = (fun x ↦ h.toContinuousAffineMap x) ⁻¹' {0} := by ext; simp
  rw [heq]; exact isClosed_singleton.preimage h.toContinuousAffineMap.continuous

lemma HalfSpaceSpec.convex_hyperplane {n : ℕ} (h : HalfSpaceSpec n) : Convex ℝ h.hyperplane := by
  rw [← h.toSet_inter_neg_toSet]; exact h.convex_toSet.inter h.neg.convex_toSet

lemma HalfSpaceSpec.interior_toSet {n : ℕ} (h : HalfSpaceSpec n) :
    interior h.toSet = {x | ⟪x - h.point, h.normal⟫ < 0} := by
  refine Subset.antisymm ?_ (interior_maximal (fun _ hx ↦ HalfSpaceSpec.mem_toSet.mpr (le_of_lt hx))
    (isOpen_lt h.toContinuousAffineMap.continuous continuous_const))
  intro x hx
  refine lt_of_le_of_ne (HalfSpaceSpec.mem_toSet.mp (interior_subset hx)) fun heq ↦ ?_
  have htend : Tendsto (fun t : ℝ ↦ x + t • h.normal) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hcont : Continuous (fun t : ℝ ↦ x + t • h.normal) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa [zero_smul, add_zero] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨t, ht_pos, ht_mem⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
    (htend.eventually (mem_interior_iff_mem_nhds.mp hx))).exists
  have hle : ⟪x + t • h.normal - h.point, h.normal⟫ ≤ 0 := ht_mem
  rw [add_sub_right_comm, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    heq, zero_add] at hle
  linarith [mul_pos (mem_Ioi.mp ht_pos) (sq_pos_of_pos (norm_pos_iff.mpr h.normal_ne))]

lemma HalfSpaceSpec.frontier_toSet {n : ℕ} (h : HalfSpaceSpec n) :
    frontier h.toSet = h.hyperplane := by
  rw [frontier, h.isClosed_toSet.closure_eq, h.interior_toSet]
  ext x
  simp only [Set.mem_sdiff, HalfSpaceSpec.mem_toSet, Set.mem_ofPred_eq, not_lt,
    HalfSpaceSpec.mem_hyperplane]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₁ h₂, fun h₀ ↦ ⟨h₀.le, h₀.ge⟩⟩

lemma HalfSpaceSpec.interior_hyperplane {n : ℕ} (h : HalfSpaceSpec n) :
    interior h.hyperplane = ∅ := by
  rw [← h.toSet_inter_neg_toSet, interior_inter, h.interior_toSet, h.neg.interior_toSet]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, HalfSpaceSpec.neg_point,
    HalfSpaceSpec.neg_normal, inner_neg_right, Left.neg_neg_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h₁, h₂⟩; linarith

lemma HalfSpaceSpec.vectorSpan_hyperplane {n : ℕ} (h : HalfSpaceSpec n) :
    vectorSpan ℝ h.hyperplane = (Submodule.span ℝ {h.normal})ᗮ := by
  refine le_antisymm ?_ ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    change ⟪h.normal, x -ᵥ y⟫ = 0
    rw [vsub_eq_sub, real_inner_comm, show x - y = (x - h.point) - (y - h.point) by abel,
      inner_sub_left, hx, hy, sub_zero]
  · intro w hw
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm] at hw
    have hp : h.point ∈ h.hyperplane := h.point_mem_hyperplane
    have hpw : h.point + w ∈ h.hyperplane := by simp [HalfSpaceSpec.mem_hyperplane, hw]
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hpw hp

lemma HalfSpaceSpec.finrank_vectorSpan_hyperplane {n : ℕ} (h : HalfSpaceSpec n) :
    Module.finrank ℝ (vectorSpan ℝ h.hyperplane) = n - 1 := by
  rw [h.vectorSpan_hyperplane]
  have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {h.normal})
  rw [finrank_span_singleton h.normal_ne, finrank_euclideanSpace_fin] at hsum
  omega

/-- The convex polyhedron cut out by a finite family `specs : Fin m → HalfSpaceSpec n`. -/
def polyhedronOfSpecs {m n : ℕ} (specs : Fin m → HalfSpaceSpec n) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋂ j : Fin m, (specs j).toSet

lemma polyhedronOfSpecs_def {m n : ℕ} (specs : Fin m → HalfSpaceSpec n) :
    polyhedronOfSpecs specs = ⋂ j : Fin m, (specs j).toSet := by unfold polyhedronOfSpecs; rfl

@[simp, grind =] lemma mem_polyhedronOfSpecs {m n : ℕ} {specs : Fin m → HalfSpaceSpec n}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ polyhedronOfSpecs specs ↔ ∀ j : Fin m, ⟪x - (specs j).point, (specs j).normal⟫ ≤ 0 := by
  simp [polyhedronOfSpecs]

/-- Every `polyhedronOfSpecs specs` is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_polyhedronOfSpecs {m n : ℕ} (specs : Fin m → HalfSpaceSpec n) :
    TauCeti.IsConvexPolyhedron (polyhedronOfSpecs specs) := by
  rw [TauCeti.isConvexPolyhedron_iff]
  refine ⟨m, fun j ↦ (specs j).toContinuousAffineMap, ?_⟩
  ext x; simp [mem_polyhedronOfSpecs]

lemma isClosed_polyhedronOfSpecs {m n : ℕ} (specs : Fin m → HalfSpaceSpec n) :
    IsClosed (polyhedronOfSpecs specs) := (isConvexPolyhedron_polyhedronOfSpecs specs).isClosed

lemma convex_polyhedronOfSpecs {m n : ℕ} (specs : Fin m → HalfSpaceSpec n) :
    Convex ℝ (polyhedronOfSpecs specs) := (isConvexPolyhedron_polyhedronOfSpecs specs).convex

lemma interior_polyhedronOfSpecs {m n : ℕ} (specs : Fin m → HalfSpaceSpec n) :
    interior (polyhedronOfSpecs specs) =
      {x | ∀ j : Fin m, ⟪x - (specs j).point, (specs j).normal⟫ < 0} := by
  rw [polyhedronOfSpecs_def, interior_iInter_of_finite]
  ext x; simp [HalfSpaceSpec.interior_toSet]

lemma polyhedronOfSpecs_inter {m₁ m₂ n : ℕ} (specs₁ : Fin m₁ → HalfSpaceSpec n)
    (specs₂ : Fin m₂ → HalfSpaceSpec n) :
    polyhedronOfSpecs specs₁ ∩ polyhedronOfSpecs specs₂ =
      polyhedronOfSpecs (Fin.append specs₁ specs₂) := by
  ext x
  simp only [Set.mem_inter_iff, mem_polyhedronOfSpecs]
  rw [Fin.forall_fin_add]
  simp only [Fin.append_left, Fin.append_right]

end HalfSpaceAndPolyhedron

/-! ### 3. Dimension-Restricted and Integer-Normal Polyhedra -/

section PolyhedronClasses

/-- A subset `P` of `EuclideanSpace ℝ (Fin n)` is a **$\le m$-hedron** if it is nonempty, bounded,
and expressible as the intersection of `m` closed half-spaces. -/
def IsLeMHedron {n : ℕ} (m : ℕ) (P : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  P.Nonempty ∧ Bornology.IsBounded P ∧
    ∃ specs : Fin m → HalfSpaceSpec n, P = polyhedronOfSpecs specs

lemma isLeMHedron_def {n : ℕ} (m : ℕ) (P : Set (EuclideanSpace ℝ (Fin n))) :
    IsLeMHedron m P = (P.Nonempty ∧ Bornology.IsBounded P ∧
      ∃ specs : Fin m → HalfSpaceSpec n, P = polyhedronOfSpecs specs) := by
  unfold IsLeMHedron; rfl

@[simp, grind =] lemma isLeMHedron_iff {n m : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))} :
    IsLeMHedron m P ↔ P.Nonempty ∧ Bornology.IsBounded P ∧
      ∃ specs : Fin m → HalfSpaceSpec n, P = polyhedronOfSpecs specs := Iff.rfl

lemma IsLeMHedron.nonempty {n m : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsLeMHedron m P) : P.Nonempty := hP.1

lemma IsLeMHedron.isBounded {n m : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsLeMHedron m P) : Bornology.IsBounded P := hP.2.1

lemma IsLeMHedron.isConvexPolyhedron {n m : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsLeMHedron m P) : TauCeti.IsConvexPolyhedron P := by
  obtain ⟨_, _, specs, rfl⟩ := hP; exact isConvexPolyhedron_polyhedronOfSpecs specs

lemma IsLeMHedron.isClosed {n m : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsLeMHedron m P) : IsClosed P := hP.isConvexPolyhedron.isClosed

lemma IsLeMHedron.convex {n m : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsLeMHedron m P) : Convex ℝ P := hP.isConvexPolyhedron.convex

lemma IsLeMHedron.isCompact {n m : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsLeMHedron m P) : IsCompact P :=
  Metric.isCompact_of_isClosed_isBounded hP.isClosed hP.isBounded

lemma IsLeMHedron.mono {n m m' : ℕ} (hm : 1 ≤ m) (hmm' : m ≤ m')
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : IsLeMHedron m P) : IsLeMHedron m' P := by
  obtain ⟨hne, hbd, specs, rfl⟩ := hP
  let specs' : Fin m' → HalfSpaceSpec n := fun j ↦
    if h : j.1 < m then specs ⟨j.1, h⟩ else specs ⟨0, hm⟩
  refine ⟨hne, hbd, specs', ?_⟩
  ext x; simp only [mem_polyhedronOfSpecs]
  refine ⟨fun hx j ↦ by dsimp only [specs']; split_ifs <;> exact hx _, fun hx j ↦ ?_⟩
  have hlt : j.1 < m' := lt_of_lt_of_le j.isLt hmm'
  simpa only [specs', j.isLt, dite_true, Fin.eta] using hx ⟨j.1, hlt⟩

/-- A nonempty face `(specs j).hyperplane ∩ polyhedronOfSpecs specs` of a $\le m$-hedron is a
$\le (m + 1)$-hedron. -/
lemma IsLeMHedron.face {n m : ℕ} {specs : Fin m → HalfSpaceSpec n}
    (hP : IsLeMHedron m (polyhedronOfSpecs specs)) (j : Fin m)
    (hne : ((specs j).hyperplane ∩ polyhedronOfSpecs specs).Nonempty) :
    IsLeMHedron (m + 1) ((specs j).hyperplane ∩ polyhedronOfSpecs specs) := by
  refine ⟨hne, hP.isBounded.subset inter_subset_right, Fin.snoc specs (specs j).neg, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, HalfSpaceSpec.mem_hyperplane, mem_polyhedronOfSpecs]
  rw [Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, HalfSpaceSpec.neg_point, HalfSpaceSpec.neg_normal,
    inner_neg_right, neg_nonpos]
  exact ⟨fun ⟨heq, hx⟩ ↦ ⟨hx, heq.ge⟩, fun ⟨hx, hge⟩ ↦ ⟨le_antisymm (hx j) hge, hx⟩⟩

/-- An **$n$-dimensional $\le m$-hedron** is a $\le m$-hedron whose affine direction has full
rank `n`. -/
def IsNDimLeMHedron {n : ℕ} (m : ℕ) (P : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsLeMHedron m P ∧ Module.finrank ℝ (vectorSpan ℝ P) = n

lemma isNDimLeMHedron_def {n : ℕ} (m : ℕ) (P : Set (EuclideanSpace ℝ (Fin n))) :
    IsNDimLeMHedron m P = (IsLeMHedron m P ∧ Module.finrank ℝ (vectorSpan ℝ P) = n) := by
  unfold IsNDimLeMHedron; rfl

@[simp, grind =] lemma isNDimLeMHedron_iff {n m : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))} :
    IsNDimLeMHedron m P ↔ IsLeMHedron m P ∧ Module.finrank ℝ (vectorSpan ℝ P) = n := Iff.rfl

lemma IsNDimLeMHedron.isLeMHedron {n m : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsNDimLeMHedron m P) : IsLeMHedron m P := hP.1
lemma IsNDimLeMHedron.nonempty {n m : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsNDimLeMHedron m P) : P.Nonempty := hP.1.nonempty
lemma IsNDimLeMHedron.isBounded {n m : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsNDimLeMHedron m P) : Bornology.IsBounded P := hP.1.isBounded
lemma IsNDimLeMHedron.isClosed {n m : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsNDimLeMHedron m P) : IsClosed P := hP.1.isClosed
lemma IsNDimLeMHedron.convex {n m : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsNDimLeMHedron m P) : Convex ℝ P := hP.1.convex
lemma IsNDimLeMHedron.isCompact {n m : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsNDimLeMHedron m P) : IsCompact P := hP.1.isCompact
lemma IsNDimLeMHedron.isConvexPolyhedron {n m : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsNDimLeMHedron m P) : TauCeti.IsConvexPolyhedron P := hP.1.isConvexPolyhedron

/-- Equivalence between full-dimensionality and nonempty interior for any $\le m$-hedron. -/
theorem isNDimLeMHedron_iff_nonempty_interior_aux {n m : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} :
    IsNDimLeMHedron m P ↔ IsLeMHedron m P ∧ (interior P).Nonempty := by
  refine ⟨fun ⟨hP, hdim⟩ ↦ ⟨hP, ?_⟩, fun ⟨hP, hint⟩ ↦ ⟨hP, ?_⟩⟩
  · have htop : vectorSpan ℝ P = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by simpa [finrank_euclideanSpace_fin] using hdim)
    have haff : affineSpan ℝ P = ⊤ := by
      obtain ⟨p₀, hp₀⟩ := hP.nonempty
      refine (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨p₀, subset_affineSpan ℝ P hp₀⟩).mp ?_
      rwa [direction_affineSpan]
    obtain ⟨x, hx⟩ := hP.nonempty.intrinsicInterior hP.convex
    rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hx
    exact ⟨x, mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset hx.2 fun y hy ↦ hy (haff ▸ AffineSubspace.mem_top ℝ _ y))⟩
  · have haff : affineSpan ℝ P = ⊤ :=
      top_unique (isOpen_interior.affineSpan_eq_top hint ▸ affineSpan_mono ℝ interior_subset)
    rw [← direction_affineSpan, haff, AffineSubspace.direction_top, finrank_top,
      finrank_euclideanSpace_fin]

/-- For `1 ≤ n`, a $\le m$-hedron in `EuclideanSpace ℝ (Fin n)` is $n$-dimensional iff it has
nonempty interior. -/
theorem isNDimLeMHedron_iff_nonempty_interior {n m : ℕ} (_ : 1 ≤ n)
    {P : Set (EuclideanSpace ℝ (Fin n))} :
    IsNDimLeMHedron m P ↔ IsLeMHedron m P ∧ (interior P).Nonempty :=
  isNDimLeMHedron_iff_nonempty_interior_aux

lemma IsNDimLeMHedron.nonempty_interior {n m : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsNDimLeMHedron m P) : (interior P).Nonempty :=
  (isNDimLeMHedron_iff_nonempty_interior_aux.mp hP).2

lemma IsNDimLeMHedron.closure_interior_eq {n m : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsNDimLeMHedron m P) : closure (interior P) = P := by
  rw [hP.convex.closure_interior_eq_closure_of_nonempty_interior hP.nonempty_interior,
    hP.isClosed.closure_eq]

/-- A **$k$-dimensional polyhedron** in `EuclideanSpace ℝ (Fin n)` is a $\le m$-hedron (for some
`m : ℕ`) whose affine direction has rank `k`. -/
def IsPolyhedronDim {n : ℕ} (k : ℕ) (P : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∃ m : ℕ, IsLeMHedron m P) ∧ Module.finrank ℝ (vectorSpan ℝ P) = k

lemma isPolyhedronDim_def {n : ℕ} (k : ℕ) (P : Set (EuclideanSpace ℝ (Fin n))) :
    IsPolyhedronDim k P =
      ((∃ m : ℕ, IsLeMHedron m P) ∧ Module.finrank ℝ (vectorSpan ℝ P) = k) := by
  unfold IsPolyhedronDim; rfl

@[simp, grind =] lemma isPolyhedronDim_iff {n k : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))} :
    IsPolyhedronDim k P ↔
      (∃ m : ℕ, IsLeMHedron m P) ∧ Module.finrank ℝ (vectorSpan ℝ P) = k := Iff.rfl

lemma IsPolyhedronDim.nonempty {n k : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsPolyhedronDim k P) : P.Nonempty := hP.1.choose_spec.nonempty

lemma IsPolyhedronDim.isBounded {n k : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsPolyhedronDim k P) : Bornology.IsBounded P := hP.1.choose_spec.isBounded

lemma IsPolyhedronDim.isClosed {n k : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsPolyhedronDim k P) : IsClosed P := hP.1.choose_spec.isClosed

lemma IsPolyhedronDim.convex {n k : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsPolyhedronDim k P) : Convex ℝ P := hP.1.choose_spec.convex

lemma IsPolyhedronDim.isCompact {n k : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsPolyhedronDim k P) : IsCompact P := hP.1.choose_spec.isCompact

lemma IsNDimLeMHedron.isPolyhedronDim {n m : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsNDimLeMHedron m P) : IsPolyhedronDim n P := ⟨⟨m, hP.1⟩, hP.2⟩

/-- A **$k$-dimensional integer-normal polyhedron** is a nonempty bounded polyhedron cut out by
finitely many half-spaces with integer normal vectors, whose affine direction has rank `k`. -/
def IsIntPolyhedronDim {n : ℕ} (k : ℕ) (P : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  P.Nonempty ∧ Bornology.IsBounded P ∧
    (∃ (m : ℕ) (specs : Fin m → HalfSpaceSpec n),
      (∀ j : Fin m, (specs j).IsIntNormal) ∧ P = polyhedronOfSpecs specs) ∧
    Module.finrank ℝ (vectorSpan ℝ P) = k

lemma isIntPolyhedronDim_def {n : ℕ} (k : ℕ) (P : Set (EuclideanSpace ℝ (Fin n))) :
    IsIntPolyhedronDim k P = (P.Nonempty ∧ Bornology.IsBounded P ∧
      (∃ (m : ℕ) (specs : Fin m → HalfSpaceSpec n),
        (∀ j : Fin m, (specs j).IsIntNormal) ∧ P = polyhedronOfSpecs specs) ∧
      Module.finrank ℝ (vectorSpan ℝ P) = k) := by
  unfold IsIntPolyhedronDim; rfl

@[simp, grind =] lemma isIntPolyhedronDim_iff {n k : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))} :
    IsIntPolyhedronDim k P ↔ P.Nonempty ∧ Bornology.IsBounded P ∧
      (∃ (m : ℕ) (specs : Fin m → HalfSpaceSpec n),
        (∀ j : Fin m, (specs j).IsIntNormal) ∧ P = polyhedronOfSpecs specs) ∧
      Module.finrank ℝ (vectorSpan ℝ P) = k := Iff.rfl

lemma IsIntPolyhedronDim.isPolyhedronDim {n k : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsIntPolyhedronDim k P) : IsPolyhedronDim k P :=
  let ⟨hne, hbd, ⟨m, specs, _, hEq⟩, hdim⟩ := hP; ⟨⟨m, hne, hbd, specs, hEq⟩, hdim⟩

/-- The `2 * n` coordinate half-space specs cutting out `rectHull R`. -/
noncomputable def genIntRectSpecs {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) :
    Fin (2 * n) → HalfSpaceSpec n := fun r ↦
  if hr : r.1 < n then
    let i : Fin n := ⟨r.1, hr⟩
    { point := (R.upper i : ℝ) • EuclideanSpace.single i (1 : ℝ)
      normal := EuclideanSpace.single i (1 : ℝ)
      normal_ne := fun h0 ↦ by
        have := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) h0; simp at this }
  else
    let i : Fin n := ⟨r.1 - n, by omega⟩
    { point := (R.lower i : ℝ) • EuclideanSpace.single i (1 : ℝ)
      normal := -EuclideanSpace.single i (1 : ℝ)
      normal_ne := fun h0 ↦ by
        have := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) h0; simp at this }

lemma isIntNormal_genIntRectSpecs {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) (r : Fin (2 * n)) :
    (genIntRectSpecs R r).IsIntNormal := by
  dsimp only [genIntRectSpecs]
  split_ifs with hr
  · refine ⟨Combinatorics.Grid.stdBasisVec n ⟨r.1, hr⟩, fun k ↦ ?_⟩
    change (EuclideanSpace.single (⟨r.1, hr⟩ : Fin n) (1 : ℝ)) k = _
    rw [← intToEuclid_stdBasisVec ⟨r.1, hr⟩, intToEuclid_apply]
  · refine ⟨-Combinatorics.Grid.stdBasisVec n ⟨r.1 - n, by omega⟩, fun k ↦ ?_⟩
    change (-EuclideanSpace.single (⟨r.1 - n, by omega⟩ : Fin n) (1 : ℝ)) k = _
    rw [← intToEuclid_stdBasisVec ⟨r.1 - n, by omega⟩, ← intToEuclid_neg, intToEuclid_apply]

lemma rectHull_eq_polyhedronOfSpecs {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) :
    rectHull R = polyhedronOfSpecs (genIntRectSpecs R) := by
  ext x; simp only [mem_rectHull_iff, mem_polyhedronOfSpecs]; constructor
  · intro hx r; dsimp only [genIntRectSpecs]; split_ifs with hr
    · let i : Fin n := ⟨r.1, hr⟩
      rw [inner_sub_left, inner_single_one, real_inner_smul_left, inner_single_one,
        PiLp.single_eq_same, mul_one, sub_nonpos]
      exact (hx i).2
    · let i : Fin n := ⟨r.1 - n, by omega⟩
      rw [inner_sub_left, inner_neg_right, inner_neg_right, inner_single_one,
        real_inner_smul_left, inner_single_one, PiLp.single_eq_same, mul_one,
        neg_sub_neg, sub_nonpos]
      exact (hx i).1
  · intro hx i
    have hup := hx ⟨i.1, by omega⟩
    have hlo' : ⟪x - (genIntRectSpecs R ⟨n + i.1, by omega⟩).point,
        (genIntRectSpecs R ⟨n + i.1, by omega⟩).normal⟫ ≤ 0 := hx ⟨n + i.1, by omega⟩
    dsimp only [genIntRectSpecs] at hup hlo'
    simp only [i.isLt, dite_true] at hup
    have hlt_false : ¬ (n + i.1 < n) := by omega
    simp only [hlt_false, dite_false] at hlo'
    have hsub : (⟨n + i.1 - n, by omega⟩ : Fin n) = i := Fin.ext (Nat.add_sub_cancel_left n i.1)
    rw [inner_sub_left, inner_single_one, real_inner_smul_left, inner_single_one,
      PiLp.single_eq_same, mul_one, sub_nonpos] at hup
    rw [inner_sub_left, inner_neg_right, inner_neg_right, inner_single_one, real_inner_smul_left,
      inner_single_one, PiLp.single_eq_same, mul_one, neg_sub_neg, sub_nonpos, hsub] at hlo'
    exact ⟨hlo', hup⟩

lemma isLeMHedron_rectHull {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) :
    IsLeMHedron (2 * n) (rectHull R) := by
  refine ⟨⟨intToEuclid R.lower, intToEuclid_mem_rectHull_iff.mpr
    R.lower_mem_toSet⟩, ?_, genIntRectSpecs R, rectHull_eq_polyhedronOfSpecs R⟩
  let B : Fin n → ℝ := fun i ↦ max |((R.lower i : ℤ) : ℝ)| |((R.upper i : ℤ) : ℝ)|
  refine (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mpr
    ⟨√(∑ i : Fin n, (B i) ^ 2), fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hxi := mem_rectHull_iff.mp hx i
  have hle : |((R.lower i : ℤ) : ℝ)| ≤ B i := le_max_left _ _
  have hge : |((R.upper i : ℤ) : ℝ)| ≤ B i := le_max_right _ _
  have hB : |x i| ≤ B i := abs_le.mpr
    ⟨by linarith [neg_abs_le ((R.lower i : ℤ) : ℝ)],
     by linarith [le_abs_self ((R.upper i : ℤ) : ℝ)]⟩
  rw [Real.norm_eq_abs]
  exact sq_le_sq' (by linarith [abs_nonneg (x i)]) hB

/-- Nondegenerate generalized integer rectangles span $n$-dimensional $\le (2n)$-hedra. -/
lemma isNDimLeMHedron_rectHull {n : ℕ} {R : Combinatorics.Grid.GenIntRect n}
    (hR : R.IsNondegen) : IsNDimLeMHedron (2 * n) (rectHull R) := by
  refine isNDimLeMHedron_iff_nonempty_interior_aux.mpr ⟨isLeMHedron_rectHull R, ?_⟩
  let c : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i ↦ ((R.lower i : ℝ) + (R.upper i : ℝ)) / 2)
  refine ⟨c, ?_⟩
  rw [rectHull_eq_polyhedronOfSpecs, interior_polyhedronOfSpecs]
  intro r; dsimp only [genIntRectSpecs]; split_ifs with hr
  · let i : Fin n := ⟨r.1, hr⟩
    have hlt : (R.lower i : ℝ) < (R.upper i : ℝ) := Int.cast_lt.mpr (hR i)
    rw [inner_sub_left, inner_single_one, real_inner_smul_left, inner_single_one,
      PiLp.single_eq_same, mul_one, sub_neg]
    change ((R.lower i : ℝ) + (R.upper i : ℝ)) / 2 < (R.upper i : ℝ); linarith
  · let i : Fin n := ⟨r.1 - n, by omega⟩
    have hlt : (R.lower i : ℝ) < (R.upper i : ℝ) := Int.cast_lt.mpr (hR i)
    rw [inner_sub_left, inner_neg_right, inner_neg_right, inner_single_one, real_inner_smul_left,
      inner_single_one, PiLp.single_eq_same, mul_one, neg_sub_neg, sub_neg]
    change (R.lower i : ℝ) < ((R.lower i : ℝ) + (R.upper i : ℝ)) / 2; linarith

end PolyhedronClasses

/-! ### 4. Extensions, Cores, Packages, and Line Crossing -/

section ExtensionsCoresPackages

/-- The **$\delta$-extension** of the polyhedron presented by `specs`. -/
noncomputable def polyExtension {m n : ℕ} (δ : ℝ) (specs : Fin m → HalfSpaceSpec n) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ j : Fin m, ⟪x - (specs j).point, (specs j).normal⟫ ≤ δ * ‖(specs j).normal‖}

lemma polyExtension_def {m n : ℕ} (δ : ℝ) (specs : Fin m → HalfSpaceSpec n) :
    polyExtension δ specs =
      {x | ∀ j : Fin m, ⟪x - (specs j).point, (specs j).normal⟫ ≤ δ * ‖(specs j).normal‖} := by
  unfold polyExtension; rfl

@[simp, grind =] lemma mem_polyExtension {m n : ℕ} {δ : ℝ} {specs : Fin m → HalfSpaceSpec n}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ polyExtension δ specs ↔
      ∀ j : Fin m, ⟪x - (specs j).point, (specs j).normal⟫ ≤ δ * ‖(specs j).normal‖ := Iff.rfl

lemma polyExtension_eq_polyhedronOfSpecs {m n : ℕ} (δ : ℝ) (specs : Fin m → HalfSpaceSpec n) :
    polyExtension δ specs = polyhedronOfSpecs (fun j ↦ (specs j).translateOutward δ) := by
  ext x; simp only [mem_polyExtension, mem_polyhedronOfSpecs]
  exact forall_congr' fun j ↦ HalfSpaceSpec.mem_translateOutward_toSet.symm

lemma polyhedronOfSpecs_subset_polyExtension {m n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (specs : Fin m → HalfSpaceSpec n) : polyhedronOfSpecs specs ⊆ polyExtension δ specs :=
  fun _ hx j ↦ (mem_polyhedronOfSpecs.mp hx j).trans (mul_nonneg hδ (norm_nonneg _))

lemma isConvexPolyhedron_polyExtension {m n : ℕ} (δ : ℝ) (specs : Fin m → HalfSpaceSpec n) :
    TauCeti.IsConvexPolyhedron (polyExtension δ specs) := by
  rw [polyExtension_eq_polyhedronOfSpecs]; exact isConvexPolyhedron_polyhedronOfSpecs _

lemma isClosed_polyExtension {m n : ℕ} (δ : ℝ) (specs : Fin m → HalfSpaceSpec n) :
    IsClosed (polyExtension δ specs) := (isConvexPolyhedron_polyExtension δ specs).isClosed

lemma convex_polyExtension {m n : ℕ} (δ : ℝ) (specs : Fin m → HalfSpaceSpec n) :
    Convex ℝ (polyExtension δ specs) := (isConvexPolyhedron_polyExtension δ specs).convex

/-- The **$\delta$-core** of a set `P`: `{x ∈ P | ENNReal.ofReal δ < setEuclidDist {x} Pᶜ}`. -/
noncomputable def polyCore {n : ℕ} (δ : ℝ) (P : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ P | ENNReal.ofReal δ < setEuclidDist {x} Pᶜ}

lemma polyCore_def {n : ℕ} (δ : ℝ) (P : Set (EuclideanSpace ℝ (Fin n))) :
    polyCore δ P = {x ∈ P | ENNReal.ofReal δ < setEuclidDist {x} Pᶜ} := by unfold polyCore; rfl

@[simp, grind =] lemma mem_polyCore {n : ℕ} {δ : ℝ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ polyCore δ P ↔ x ∈ P ∧ ENNReal.ofReal δ < setEuclidDist {x} Pᶜ := Iff.rfl

lemma polyCore_subset {n : ℕ} (δ : ℝ) (P : Set (EuclideanSpace ℝ (Fin n))) :
    polyCore δ P ⊆ P := fun _ hx ↦ hx.1

lemma closedBall_subset_of_mem_polyCore {n : ℕ} {δ : ℝ}
    {P : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ polyCore δ P) : Metric.closedBall x δ ⊆ P := by
  intro y hy; by_contra hyP
  have hle := setEuclidDist_le_ofReal_dist_of_mem (Set.mem_singleton x) (Set.mem_compl hyP)
  have hdist : ENNReal.ofReal (dist x y) ≤ ENNReal.ofReal δ :=
    ENNReal.ofReal_le_ofReal (by simpa [Metric.mem_closedBall, dist_comm] using hy)
  exact (not_lt_of_ge (hle.trans hdist)) hx.2

/-- The **polyhedral package** $P(B, v, i, h) = \bigcup_{0 \le t \le h / |v_i|} (B + t v)$. -/
def polyPackage {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (h : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ (t : ℝ) (_ : 0 ≤ t ∧ t ≤ h / |v i|), (fun x ↦ x + t • v) '' B

lemma polyPackage_def {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (h : ℝ) : polyPackage B v i h =
      ⋃ (t : ℝ) (_ : 0 ≤ t ∧ t ≤ h / |v i|), (fun x ↦ x + t • v) '' B := by
  unfold polyPackage; rfl

@[simp, grind =] lemma mem_polyPackage {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n)} {i : Fin n} {h : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ polyPackage B v i h ↔
      ∃ t : ℝ, (0 ≤ t ∧ t ≤ h / |v i|) ∧ ∃ b ∈ B, b + t • v = x := by
  simp only [polyPackage_def, Set.mem_iUnion, Set.mem_image, exists_prop]

lemma convex_polyPackage {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))} (hB : Convex ℝ B)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) (h : ℝ) :
    Convex ℝ (polyPackage B v i h) := by
  intro x hx y hy a b ha hb hab
  rcases mem_polyPackage.mp hx with ⟨t₁, ⟨ht₁0, ht₁h⟩, b₁, hb₁, rfl⟩
  rcases mem_polyPackage.mp hy with ⟨t₂, ⟨ht₂0, ht₂h⟩, b₂, hb₂, rfl⟩
  refine mem_polyPackage.mpr ⟨a * t₁ + b * t₂, ⟨by positivity, ?_⟩,
    a • b₁ + b • b₂, hB hb₁ hb₂ ha hb hab, ?_⟩
  · calc a * t₁ + b * t₂ ≤ a * (h / |v i|) + b * (h / |v i|) := by gcongr
      _ = h / |v i| := by rw [← add_mul, hab, one_mul]
  · simp only [smul_add, smul_smul, add_smul]; abel

lemma isCompact_polyPackage {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))} (hB : IsCompact B)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) (h : ℝ) :
    IsCompact (polyPackage B v i h) := by
  have heq : polyPackage B v i h =
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ p.2 + p.1 • v) '' (Icc 0 (h / |v i|) ×ˢ B) := by
    ext x; simp only [mem_polyPackage, Set.mem_image, Set.mem_prod, Set.mem_Icc, Prod.exists]
    exact ⟨fun ⟨t, ht, b, hb, hEq⟩ ↦ ⟨t, b, ⟨ht, hb⟩, hEq⟩,
      fun ⟨t, b, ⟨ht, hb⟩, hEq⟩ ↦ ⟨t, ht, b, hb, hEq⟩⟩
  rw [heq]; exact (isCompact_Icc.prod hB).image (by fun_prop)

lemma isClosed_polyPackage {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))} (hB : IsCompact B)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) (h : ℝ) :
    IsClosed (polyPackage B v i h) := (isCompact_polyPackage hB v i h).isClosed

/-- The **infinite generalized polyhedron** $P(B, v) = B + \mathbb{R} v$. -/
def infPolyPackage {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) := ⋃ t : ℝ, (fun x ↦ x + t • v) '' B

lemma infPolyPackage_def {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    infPolyPackage B v = ⋃ t : ℝ, (fun x ↦ x + t • v) '' B := by
  unfold infPolyPackage; rfl

@[simp, grind =] lemma mem_infPolyPackage {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    {v x : EuclideanSpace ℝ (Fin n)} :
    x ∈ infPolyPackage B v ↔ ∃ t : ℝ, ∃ b ∈ B, b + t • v = x := by
  simp only [infPolyPackage_def, Set.mem_iUnion, Set.mem_image]

lemma polyPackage_subset_infPolyPackage {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) (h : ℝ) :
    polyPackage B v i h ⊆ infPolyPackage B v := fun _ hx ↦ by
  rcases mem_polyPackage.mp hx with ⟨t, _, b, hb, rfl⟩
  exact mem_infPolyPackage.mpr ⟨t, b, hb, rfl⟩

/-- A point `x` **crosses** `B` **in direction `v`** if `{x + a • v | a ∈ ℝ}` meets `B`. -/
def Crosses {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n)))
    (v x : EuclideanSpace ℝ (Fin n)) : Prop := ∃ a : ℝ, x + a • v ∈ B

lemma crosses_def {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n)))
    (v x : EuclideanSpace ℝ (Fin n)) : Crosses B v x = ∃ a : ℝ, x + a • v ∈ B := by
  unfold Crosses; rfl

@[simp, grind =] lemma crosses_iff {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    {v x : EuclideanSpace ℝ (Fin n)} : Crosses B v x ↔ ∃ a : ℝ, x + a • v ∈ B := Iff.rfl

lemma crosses_iff_subset_infPolyPackage {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    {v x : EuclideanSpace ℝ (Fin n)} :
    Crosses B v x ↔ ∀ a : ℝ, x + a • v ∈ infPolyPackage B v := by
  constructor
  · rintro ⟨a₀, ha₀⟩ a
    refine mem_infPolyPackage.mpr ⟨a - a₀, x + a₀ • v, ha₀, ?_⟩
    rw [add_assoc, ← add_smul, add_sub_cancel]
  · intro h; rcases mem_infPolyPackage.mp (h 0) with ⟨t, b, hb, hEq⟩
    rw [zero_smul, add_zero] at hEq
    exact ⟨-t, by simpa [← hEq, add_assoc, ← add_smul] using hb⟩

lemma crosses_add_smul {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n)))
    (v x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : Crosses B v (x + t • v) ↔ Crosses B v x :=
  ⟨fun ⟨a, ha⟩ ↦ ⟨t + a, by simpa [add_assoc, add_smul] using ha⟩,
   fun ⟨a, ha⟩ ↦ ⟨a - t, by simpa [add_assoc, ← add_smul] using ha⟩⟩

lemma crosses_translate_image {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n)))
    (v x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Crosses ((fun y ↦ y + t • v) '' B) v x ↔ Crosses B v x := by
  constructor
  · rintro ⟨a, y, hyB, hyEq⟩; refine ⟨a - t, ?_⟩
    have hEq : x + (a - t) • v = y := by
      calc x + (a - t) • v = (x + a • v) - t • v := by rw [sub_smul]; abel
        _ = (y + t • v) - t • v := by rw [← hyEq]
        _ = y := add_sub_cancel_right y (t • v)
    rwa [hEq]
  · rintro ⟨a, ha⟩
    refine ⟨a + t, x + a • v, ha, ?_⟩
    calc (fun y ↦ y + t • v) (x + a • v) = (x + a • v) + t • v := rfl
      _ = x + (a + t) • v := by rw [add_assoc, ← add_smul]

/-- A point `x` **crosses the presented polyhedron** `polyhedronOfSpecs specs` **in direction
`v`** if `x` crosses some face `(specs j).hyperplane ∩ polyhedronOfSpecs specs` in direction
`v`. -/
def CrossesPoly {m n : ℕ} (specs : Fin m → HalfSpaceSpec n)
    (v x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ j : Fin m, Crosses ((specs j).hyperplane ∩ polyhedronOfSpecs specs) v x

lemma crossesPoly_def {m n : ℕ} (specs : Fin m → HalfSpaceSpec n)
    (v x : EuclideanSpace ℝ (Fin n)) : CrossesPoly specs v x =
      ∃ j : Fin m, Crosses ((specs j).hyperplane ∩ polyhedronOfSpecs specs) v x := by
  unfold CrossesPoly; rfl

@[simp, grind =] lemma crossesPoly_iff {m n : ℕ} {specs : Fin m → HalfSpaceSpec n}
    {v x : EuclideanSpace ℝ (Fin n)} : CrossesPoly specs v x ↔
      ∃ j : Fin m, Crosses ((specs j).hyperplane ∩ polyhedronOfSpecs specs) v x := Iff.rfl

lemma CrossesPoly.crosses {m n : ℕ} {specs : Fin m → HalfSpaceSpec n}
    {v x : EuclideanSpace ℝ (Fin n)} (hx : CrossesPoly specs v x) :
    Crosses (polyhedronOfSpecs specs) v x := by obtain ⟨_, a, ha⟩ := hx; exact ⟨a, ha.2⟩

end ExtensionsCoresPackages

end Papers.arxiv_2606_15627
