module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kei Funano, "A note on the distribution of
   Neumann eigenvalues of the Laplacian on a Euclidean convex domain", arXiv:2603.16135,
   https://arxiv.org/abs/2603.16135. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.OrthotopeSandwich
public import PaperLib.Analysis.Spectral.NeumannSpectrum.Partition
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Euclidean Convex Domains, Orthotopes, and Convex Partitions (`arXiv:2603.16135`)

Core geometric and domain-partition definitions for Kei Funano's *A note on the distribution of
Neumann eigenvalues of the Laplacian on a Euclidean convex domain* (`arXiv:2603.16135`), built on
canonical `TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))`, `Convex.orthotopeOpen`,
`Spectral.IsMeasurePartition`, and `TauCeti.PDE.neumannEigenvalue` carriers under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2603_16135.IsBoundedDomain`: nonempty, preconnected, bounded open subset of
  `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2603_16135.IsBoundedConvexDomain`: nonempty, convex, bounded open subset of
  `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2603_16135.IsBoundedLipschitzDomain`: bounded domain in `ℝ^n` whose boundary is
  locally the graph of a Lipschitz function over `ℝ^{n - 1}`.
* `Papers.arxiv_2603_16135.IsOrthotope`: open Euclidean orthotope (any affine-isometric image of
  an axis-aligned symmetric open box `Convex.orthotopeOpen a` with positive half-side-lengths),
  together with coordinate-axis sorting `IsOrthotope.exists_sorted_orthotopeOpen`.
* `Papers.arxiv_2603_16135.IsDomainPartition`, `Papers.arxiv_2603_16135.IsConvexPartition`:
  finite measure-exhausting partitions of an open domain into connected (resp. convex) open
  subdomains with null pairwise overlaps.
* `Papers.arxiv_2603_16135.erodedSet`, `Papers.arxiv_2603_16135.openVoronoiCell`,
  `Papers.arxiv_2603_16135.closedVoronoiCell`: boundary-eroded subset
  `{x ∈ Ω | d(x, ∂Ω) ≥ r}` and Voronoi partition cells used in Section 3.

## Source correspondence

* `main.tex`, Section 1 (lines 125–135), Section 2 (lines 154–188),
  and Section 3 (lines 199–208, 242, 254–258, 270–272).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_16135

open MeasureTheory Metric Set TopologicalSpace Bornology
open scoped Pointwise

/-! ### Bounded, Lipschitz, and Convex Euclidean Domains -/

/-- A bounded domain in `ℝ^n`: a nonempty, preconnected, bounded open subset of
`EuclideanSpace ℝ (Fin n)`. -/
def IsBoundedDomain {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) : Prop :=
  (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
    IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
    IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))

theorem isBoundedDomain_def {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    IsBoundedDomain Ω =
      ((Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
        IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
        IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  rfl

@[simp, grind =]
theorem isBoundedDomain_iff {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} :
    IsBoundedDomain Ω ↔
      (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
        IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
        IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  rfl

/-- A bounded convex domain in `ℝ^n`: a nonempty, convex, bounded open subset of
`EuclideanSpace ℝ (Fin n)`. -/
def IsBoundedConvexDomain {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) : Prop :=
  (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
    Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
    IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))

theorem isBoundedConvexDomain_def {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    IsBoundedConvexDomain Ω =
      ((Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
        Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
        IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  rfl

@[simp, grind =]
theorem isBoundedConvexDomain_iff {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} :
    IsBoundedConvexDomain Ω ↔
      (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
        Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
        IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  rfl

/-- Every bounded convex domain is a bounded connected domain. -/
theorem IsBoundedConvexDomain.isBoundedDomain {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedConvexDomain Ω) :
    IsBoundedDomain Ω :=
  ⟨hΩ.1, hΩ.2.1.isPreconnected, hΩ.2.2⟩

/-- A bounded domain in `ℝ^n` is preserved under any Euclidean affine isometry. -/
theorem IsBoundedDomain.mapOpen {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedDomain Ω)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsBoundedDomain (TauCeti.PDE.mapOpen e Ω) := by
  rw [isBoundedDomain_iff, TauCeti.PDE.coe_mapOpen]
  exact ⟨hΩ.1.image e, hΩ.2.1.image e e.continuous.continuousOn,
    e.lipschitzWith.isBounded_image hΩ.2.2⟩

/-- A bounded convex domain in `ℝ^n` is preserved under any Euclidean affine isometry. -/
theorem IsBoundedConvexDomain.mapOpen {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedConvexDomain Ω)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsBoundedConvexDomain (TauCeti.PDE.mapOpen e Ω) := by
  rw [isBoundedConvexDomain_iff, TauCeti.PDE.coe_mapOpen]
  exact ⟨hΩ.1.image e, hΩ.2.1.affine_image e.toAffineMap,
    e.lipschitzWith.isBounded_image hΩ.2.2⟩

/-- A bounded convex domain in `ℝ^n` is preserved under positive scaling. -/
theorem IsBoundedConvexDomain.scaleOpen {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedConvexDomain Ω)
    {c : ℝ} (hc : 0 < c) :
    IsBoundedConvexDomain (TauCeti.PDE.scaleOpen c hc Ω) := by
  rw [isBoundedConvexDomain_iff, TauCeti.PDE.coe_scaleOpen]
  have hlin : (fun x : EuclideanSpace ℝ (Fin n) ↦ c • x) =
      (c • LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
    ext x i
    simp
  refine ⟨hΩ.1.image _, ?_, ?_⟩
  · rw [hlin]
    exact hΩ.2.1.linear_image _
  · obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hΩ.2.2
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨c * max R 0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left
      ((mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0)) hc.le

/-- A bounded domain in `ℝ^n` with Lipschitz boundary over `ℝ^{n - 1}`. -/
def IsBoundedLipschitzDomain {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsBoundedDomain Ω ∧
    (Ω : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzDomain (EuclideanSpace ℝ (Fin (n - 1)))

theorem isBoundedLipschitzDomain_def {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    IsBoundedLipschitzDomain Ω =
      (IsBoundedDomain Ω ∧
        (Ω : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzDomain
          (EuclideanSpace ℝ (Fin (n - 1)))) := by
  rfl

@[simp, grind =]
theorem isBoundedLipschitzDomain_iff {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} :
    IsBoundedLipschitzDomain Ω ↔
      IsBoundedDomain Ω ∧
        (Ω : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzDomain
          (EuclideanSpace ℝ (Fin (n - 1))) := by
  rfl

private def finOneEquivReal : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x.ofLp 0
  invFun r := WithLp.toLp 2 (fun _ ↦ r)
  left_inv x := by
    ext i
    fin_cases i
    simp
  right_inv r := by simp
  map_add' x y := by simp
  map_smul' c x := by simp
  norm_map' x := by
    dsimp only
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    rfl

private def finCastEquiv {a b : ℕ} (h : a = b) :
    EuclideanSpace ℝ (Fin a) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin b) := by
  subst h
  exact LinearIsometryEquiv.refl ℝ _

private def euclidSplitEquiv {n : ℕ} (hn : 1 ≤ n) :
    EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) :=
  ((finCastEquiv (Nat.add_sub_cancel' hn).symm).trans
    ((TauCeti.PDE.euclideanAppendEquiv 1 (n - 1)).symm.trans
      (LinearIsometryEquiv.withLpProdCongr 2 finOneEquivReal
        (LinearIsometryEquiv.refl ℝ _)))).toAffineIsometryEquiv

/-- Every bounded convex domain in `ℝ^n` (`1 ≤ n`) is a bounded Lipschitz domain. -/
theorem IsBoundedConvexDomain.isBoundedLipschitzDomain {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedConvexDomain Ω) :
    IsBoundedLipschitzDomain Ω :=
  ⟨hΩ.isBoundedDomain,
    Convex.isLipschitzDomain_of_affineIsometryEquiv hΩ.2.1 Ω.isOpen (euclidSplitEquiv hn)⟩

/-! ### Euclidean Orthotopes and Coordinate-Axis Sorting -/

/-- An open orthotope in `ℝ^n`: an open set isometric via a Euclidean affine isometry to an
axis-aligned open box `Convex.orthotopeOpen a` with positive half-side-lengths `0 < a i`. -/
def IsOrthotope {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ),
    (∀ i, 0 < a i) ∧ TauCeti.PDE.mapOpen e Ω = Convex.orthotopeOpen a

theorem isOrthotope_def {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    IsOrthotope Ω =
      (∃ (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ),
        (∀ i, 0 < a i) ∧ TauCeti.PDE.mapOpen e Ω = Convex.orthotopeOpen a) := by
  rfl

@[simp, grind =]
theorem isOrthotope_iff {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} :
    IsOrthotope Ω ↔
      ∃ (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ),
        (∀ i, 0 < a i) ∧ TauCeti.PDE.mapOpen e Ω = Convex.orthotopeOpen a := by
  rfl

/-- Every axis-aligned box `Convex.orthotopeOpen a` with positive half-side-lengths is an
orthotope. -/
theorem isOrthotope_orthotopeOpen {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    IsOrthotope (Convex.orthotopeOpen a) := by
  refine ⟨AffineIsometryEquiv.refl ℝ _, a, ha, ?_⟩
  ext x
  simp [TauCeti.PDE.coe_mapOpen]

/-- Orthotopes are preserved under Euclidean affine isometries. -/
theorem IsOrthotope.mapOpen {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOrthotope Ω)
    (g : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsOrthotope (TauCeti.PDE.mapOpen g Ω) := by
  rcases hΩ with ⟨e, a, ha, heq⟩
  refine ⟨g.symm.trans e, a, ha, ?_⟩
  ext x
  have h1 : (TauCeti.PDE.mapOpen (g.symm.trans e) (TauCeti.PDE.mapOpen g Ω) :
      Set (EuclideanSpace ℝ (Fin n))) = (TauCeti.PDE.mapOpen e Ω : Set _) := by
    simp [TauCeti.PDE.coe_mapOpen, Set.image_image]
  exact Set.ext_iff.mp (h1.trans (congrArg SetLike.coe heq)) x

/-- Orthotopes are preserved under positive scaling. -/
theorem IsOrthotope.scaleOpen {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOrthotope Ω) {c : ℝ} (hc : 0 < c) :
    IsOrthotope (TauCeti.PDE.scaleOpen c hc Ω) := by
  rcases hΩ with ⟨e, a, ha, heq⟩
  let v : EuclideanSpace ℝ (Fin n) := (c - 1) • e 0
  let e' : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) :=
    e.trans (AffineIsometryEquiv.constVAdd ℝ _ v)
  refine ⟨e', fun i ↦ c * a i, fun i ↦ mul_pos hc (ha i), ?_⟩
  have hlin : ∀ y : EuclideanSpace ℝ (Fin n), e' (c • y) = c • e y := by
    intro y
    have h1 : e (c • y) - e 0 = e.linear (c • y) := by
      simpa [vsub_eq_sub] using (e.toAffineMap.linear_apply_vsub (c • y) 0).symm
    have h2 : e y - e 0 = e.linear y := by
      simpa [vsub_eq_sub] using (e.toAffineMap.linear_apply_vsub y 0).symm
    have h3 : e (c • y) - e 0 = c • (e y - e 0) := by
      rw [h1, map_smul, ← h2]
    change v +ᵥ e (c • y) = c • e y
    rw [vadd_eq_add]
    calc
      (c - 1) • e 0 + e (c • y) = (c - 1) • e 0 + (c • (e y - e 0) + e 0) := by
        rw [← h3, sub_add_cancel]
      _ = c • e y := by module
  ext z
  change z ∈ (TauCeti.PDE.mapOpen e' (TauCeti.PDE.scaleOpen c hc Ω) : Set _) ↔
    z ∈ Convex.orthotopeOpen (fun i ↦ c * a i)
  rw [← Convex.scaleOpen_orthotopeOpen c hc a, ← heq]
  simp only [SetLike.mem_coe, TauCeti.PDE.coe_mapOpen, TauCeti.PDE.coe_scaleOpen, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨e y, ⟨y, hy, rfl⟩, (hlin y).symm⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨c • y, ⟨y, hy, rfl⟩, hlin y⟩

/-- Every orthotope in `ℝ^n` is a bounded convex domain. -/
theorem IsOrthotope.isBoundedConvexDomain {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsOrthotope Ω) :
    IsBoundedConvexDomain Ω := by
  rcases hΩ with ⟨e, a, ha, heq⟩
  have hbox : IsBoundedConvexDomain (Convex.orthotopeOpen a) :=
    ⟨Convex.nonempty_orthotopeOpen ha, Convex.convex_orthotopeOpen a,
      Convex.isBounded_orthotopeOpen a⟩
  have himg : TauCeti.PDE.mapOpen e.symm (Convex.orthotopeOpen a) = Ω := by
    rw [← heq]
    ext x
    simp [TauCeti.PDE.coe_mapOpen, Set.image_image]
  rw [← himg]
  exact hbox.mapOpen e.symm

/-- Coordinate-axis normalization of an orthotope: for any orthotope `Ω` in `ℝ^n`, there exist an
affine isometry `e` and nondecreasing positive half-side-lengths `a₁ ≤ a₂ ≤ ⋯ ≤ aₙ` such that
`mapOpen e Ω = Convex.orthotopeOpen a`. -/
theorem IsOrthotope.exists_sorted_orthotopeOpen {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsOrthotope Ω) :
    ∃ (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ),
      (∀ i, 0 < a i) ∧ Monotone a ∧ TauCeti.PDE.mapOpen e Ω = Convex.orthotopeOpen a := by
  rcases hΩ with ⟨e₀, a₀, ha₀, heq₀⟩
  let σ : Equiv.Perm (Fin n) := Tuple.sort a₀
  let P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm
  let e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) :=
    e₀.trans P.toAffineIsometryEquiv
  refine ⟨e, a₀ ∘ σ, fun i ↦ ha₀ (σ i), Tuple.monotone_sort a₀, ?_⟩
  ext x
  change x ∈ (TauCeti.PDE.mapOpen e Ω : Set _) ↔ x ∈ Convex.orthotopeOpen (a₀ ∘ σ)
  have hmap : (TauCeti.PDE.mapOpen e Ω : Set _) = P '' (Convex.orthotopeOpen a₀ : Set _) := by
    have h1 : (TauCeti.PDE.mapOpen e Ω : Set _) = P '' (TauCeti.PDE.mapOpen e₀ Ω : Set _) := by
      simp [e, TauCeti.PDE.coe_mapOpen, Set.image_image]
    rw [h1, heq₀]
  rw [hmap]
  simp only [Set.mem_image, SetLike.mem_coe, Convex.mem_orthotopeOpen_iff]
  have hP_eval : ∀ (y : EuclideanSpace ℝ (Fin n)) (i : Fin n), (P y) i = y (σ i) := fun y i ↦ by
    simp [P, LinearIsometryEquiv.piLpCongrLeft_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    rw [hP_eval]
    exact hy (σ i)
  · intro hx
    refine ⟨P.symm x, fun j ↦ ?_, P.apply_symm_apply x⟩
    have hPsymm : (P.symm x) j = x (σ.symm j) := by
      have h1 := hP_eval (P.symm x) (σ.symm j)
      rw [P.apply_symm_apply, σ.apply_symm_apply] at h1
      exact h1.symm
    rw [hPsymm]
    simpa [Function.comp_apply] using hx (σ.symm j)

/-! ### Domain Partitions and Convex Partitions -/

/-- A finite partition of an open domain `Ω` into nonempty preconnected open subdomains `Ωi` with
null pairwise intersections and null uncovered remainder. -/
def IsDomainPartition {n m : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (Ωi : Fin m → Opens (EuclideanSpace ℝ (Fin n))) : Prop :=
  Spectral.IsMeasurePartition Ω Ωi ∧
    ∀ i, IsPreconnected (Ωi i : Set (EuclideanSpace ℝ (Fin n)))

theorem isDomainPartition_def {n m : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (Ωi : Fin m → Opens (EuclideanSpace ℝ (Fin n))) :
    IsDomainPartition Ω Ωi =
      (Spectral.IsMeasurePartition Ω Ωi ∧
        ∀ i, IsPreconnected (Ωi i : Set (EuclideanSpace ℝ (Fin n)))) := by
  rfl

@[simp, grind =]
theorem isDomainPartition_iff {n m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {Ωi : Fin m → Opens (EuclideanSpace ℝ (Fin n))} :
    IsDomainPartition Ω Ωi ↔
      Spectral.IsMeasurePartition Ω Ωi ∧
        ∀ i, IsPreconnected (Ωi i : Set (EuclideanSpace ℝ (Fin n))) := by
  rfl

/-- A finite convex partition of an open domain `Ω` into nonempty convex open subdomains `Ωi` with
null pairwise intersections and null uncovered remainder. -/
def IsConvexPartition {n m : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (Ωi : Fin m → Opens (EuclideanSpace ℝ (Fin n))) : Prop :=
  Spectral.IsMeasurePartition Ω Ωi ∧
    ∀ i, Convex ℝ (Ωi i : Set (EuclideanSpace ℝ (Fin n)))

theorem isConvexPartition_def {n m : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (Ωi : Fin m → Opens (EuclideanSpace ℝ (Fin n))) :
    IsConvexPartition Ω Ωi =
      (Spectral.IsMeasurePartition Ω Ωi ∧
        ∀ i, Convex ℝ (Ωi i : Set (EuclideanSpace ℝ (Fin n)))) := by
  rfl

@[simp, grind =]
theorem isConvexPartition_iff {n m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {Ωi : Fin m → Opens (EuclideanSpace ℝ (Fin n))} :
    IsConvexPartition Ω Ωi ↔
      Spectral.IsMeasurePartition Ω Ωi ∧
        ∀ i, Convex ℝ (Ωi i : Set (EuclideanSpace ℝ (Fin n))) := by
  rfl

/-- Every convex partition is a connected-subdomain partition. -/
theorem IsConvexPartition.isDomainPartition {n m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {Ωi : Fin m → Opens (EuclideanSpace ℝ (Fin n))}
    (hP : IsConvexPartition Ω Ωi) :
    IsDomainPartition Ω Ωi :=
  ⟨hP.1, fun i ↦ (hP.2 i).isPreconnected⟩

/-- Every piece of a convex partition of a bounded domain is itself a bounded convex domain. -/
theorem IsConvexPartition.part_isBoundedConvexDomain {n m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {Ωi : Fin m → Opens (EuclideanSpace ℝ (Fin n))}
    (hP : IsConvexPartition Ω Ωi)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (i : Fin m) :
    IsBoundedConvexDomain (Ωi i) := by
  rcases hP with ⟨hM, hconv⟩
  rw [Spectral.isMeasurePartition_iff] at hM
  exact ⟨hM.2.1 i, hconv i, hb.subset (hM.2.2.1 i)⟩

/-- Convex partitions are preserved under Euclidean affine isometries. -/
theorem IsConvexPartition.mapOpen {n m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {Ωi : Fin m → Opens (EuclideanSpace ℝ (Fin n))}
    (hP : IsConvexPartition Ω Ωi)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsConvexPartition (TauCeti.PDE.mapOpen e Ω) (fun i ↦ TauCeti.PDE.mapOpen e (Ωi i)) := by
  rcases hP with ⟨hM, hconv⟩
  rw [Spectral.isMeasurePartition_iff] at hM
  rcases hM with ⟨hm, hne, hsub, hinter, hrem⟩
  have hmp : MeasurePreserving e.symm volume volume := e.symm.measurePreserving
  have himg_pre : ∀ s : Set (EuclideanSpace ℝ (Fin n)), e '' s = e.symm ⁻¹' s := fun s ↦ by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hz
      exact ⟨e.symm z, hz, e.apply_symm_apply z⟩
  rw [isConvexPartition_iff, Spectral.isMeasurePartition_iff]
  refine ⟨⟨hm, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    rw [TauCeti.PDE.coe_mapOpen]
    exact (hne i).image e
  · intro i x hx
    change x ∈ (TauCeti.PDE.mapOpen e (Ωi i) : Set _) at hx
    change x ∈ (TauCeti.PDE.mapOpen e Ω : Set _)
    rw [TauCeti.PDE.coe_mapOpen] at hx ⊢
    rcases hx with ⟨y, hy, rfl⟩
    exact ⟨y, hsub i hy, rfl⟩
  · intro i j hij
    rw [TauCeti.PDE.coe_mapOpen, TauCeti.PDE.coe_mapOpen, ← Set.image_inter e.injective,
      himg_pre, hmp.measure_preimage
        (((Ωi i).isOpen.inter (Ωi j).isOpen).measurableSet.nullMeasurableSet)]
    exact hinter i j hij
  · rw [TauCeti.PDE.coe_mapOpen]
    have hdiff : (e '' (Ω : Set _)) \ (⋃ i, (TauCeti.PDE.mapOpen e (Ωi i) : Set _)) =
        e.symm ⁻¹' ((Ω : Set _) \ ⋃ i, (Ωi i : Set _)) := by
      have hu : (⋃ i, (TauCeti.PDE.mapOpen e (Ωi i) : Set _)) =
          e '' (⋃ i, (Ωi i : Set _)) := by
        simp [TauCeti.PDE.coe_mapOpen, Set.image_iUnion]
      rw [hu, ← Set.image_sdiff e.injective, himg_pre]
    rw [hdiff, hmp.measure_preimage
      ((Ω.isOpen.measurableSet.diff
        (MeasurableSet.iUnion fun i ↦ (Ωi i).isOpen.measurableSet)).nullMeasurableSet)]
    exact hrem
  · intro i
    rw [TauCeti.PDE.coe_mapOpen]
    exact (hconv i).affine_image e.toAffineMap

/-! ### Eroded Domains and Voronoi Cells -/

/-- The inner `r`-eroded subset `{x ∈ Ω | r ≤ infDist x (frontier Ω)}` of an open domain `Ω`. -/
def erodedSet {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
    r ≤ infDist x (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))}

theorem erodedSet_def {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    erodedSet Ω r =
      {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        r ≤ infDist x (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))} := by
  rfl

@[simp, grind =]
theorem mem_erodedSet_iff {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ erodedSet Ω r ↔
      x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
        r ≤ infDist x (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  rfl

/-- The open Voronoi cell `{x ∈ Ω | ∀ j ≠ i, ‖x - pts i‖ < ‖x - pts j‖}` associated with centers
`pts : Fin m → ℝ^n` inside an open domain `Ω`. -/
def openVoronoiCell {n m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (pts : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) ∩
      ⋂ j : Fin m,
        {x : EuclideanSpace ℝ (Fin n) | j ≠ i → ‖x - pts i‖ < ‖x - pts j‖},
    Ω.isOpen.inter <| isOpen_iInter_of_finite fun j ↦ by
      by_cases hij : j = i
      · subst hij
        simp
      · have heq : {x : EuclideanSpace ℝ (Fin n) | j ≠ i → ‖x - pts i‖ < ‖x - pts j‖} =
            {x : EuclideanSpace ℝ (Fin n) | ‖x - pts i‖ < ‖x - pts j‖} := by
          ext x
          simp [hij]
        rw [heq]
        exact isOpen_lt ((continuous_id.sub continuous_const).norm)
          ((continuous_id.sub continuous_const).norm)⟩

theorem openVoronoiCell_def {n m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (pts : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (openVoronoiCell Ω pts i : Set (EuclideanSpace ℝ (Fin n))) =
      {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        ∀ j : Fin m, j ≠ i → ‖x - pts i‖ < ‖x - pts j‖} := by
  ext x
  simp [openVoronoiCell]

@[simp, grind =]
theorem mem_openVoronoiCell_iff {n m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {pts : Fin m → EuclideanSpace ℝ (Fin n)} {i : Fin m}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ openVoronoiCell Ω pts i ↔
      x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
        ∀ j : Fin m, j ≠ i → ‖x - pts i‖ < ‖x - pts j‖ := by
  change x ∈ (openVoronoiCell Ω pts i : Set _) ↔ _
  rw [openVoronoiCell_def]
  rfl

/-- The closed-inequality Voronoi cell `{x ∈ Ω | ∀ j ≠ i, ‖x - pts i‖ ≤ ‖x - pts j‖}` inside `Ω`. -/
def closedVoronoiCell {n m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (pts : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
    ∀ j : Fin m, j ≠ i → ‖x - pts i‖ ≤ ‖x - pts j‖}

theorem closedVoronoiCell_def {n m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (pts : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    closedVoronoiCell Ω pts i =
      {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        ∀ j : Fin m, j ≠ i → ‖x - pts i‖ ≤ ‖x - pts j‖} := by
  rfl

@[simp, grind =]
theorem mem_closedVoronoiCell_iff {n m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {pts : Fin m → EuclideanSpace ℝ (Fin n)} {i : Fin m}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ closedVoronoiCell Ω pts i ↔
      x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
        ∀ j : Fin m, j ≠ i → ‖x - pts i‖ ≤ ‖x - pts j‖ := by
  rfl

theorem openVoronoiCell_subset_closedVoronoiCell {n m : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (pts : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (openVoronoiCell Ω pts i : Set (EuclideanSpace ℝ (Fin n))) ⊆
      closedVoronoiCell Ω pts i :=
  fun _ hx ↦ ⟨(mem_openVoronoiCell_iff.mp hx).1,
    fun j hj ↦ ((mem_openVoronoiCell_iff.mp hx).2 j hj).le⟩

/-! ### Canonical Domain Witnesses -/

/-- The open unit Euclidean ball in `ℝ^n` as an open domain. -/
def unitBallDomain (n : ℕ) : Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

theorem unitBallDomain_def (n : ℕ) :
    (unitBallDomain n : Set (EuclideanSpace ℝ (Fin n))) = Metric.ball 0 1 := by
  rfl

@[simp, grind =]
theorem mem_unitBallDomain_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitBallDomain n ↔ ‖x‖ < 1 := by
  simp [unitBallDomain]

/-- The open unit Euclidean ball in `ℝ^n` is a bounded convex domain. -/
theorem isBoundedConvexDomain_unitBallDomain (n : ℕ) :
    IsBoundedConvexDomain (unitBallDomain n) :=
  ⟨⟨0, by simp [unitBallDomain]⟩, convex_ball 0 1, Metric.isBounded_ball⟩

end Papers.arxiv_2603_16135

end
