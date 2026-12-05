module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changkai Li, "First-Order Geometry,
   Spectral Compression, and Structural Compatibility under Bounded Computation",
   arXiv:2603.08494, https://arxiv.org/abs/2603.08494. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import PaperLib.Optimization.Conic.SphereProjection
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2603_08494.GeometricSetting

/-!
# Structural Compatibility Threshold

Formalization of Section 6 (Principle 3) of Changkai Li, *First-Order Geometry, Spectral
Compression, and Structural Compatibility under Bounded Computation* (`arXiv:2603.08494`).

## Main declarations

* `Papers.arxiv_2603_08494.properConeOfClosedConvexCone`: lifts any closed, nonempty convex cone
  in a normed real vector space to `ProperCone ℝ W` (bridging assumptions `(C1)`–`(C3)`).
* `Papers.arxiv_2603_08494.IsAdmissibleConeFamily`: family `{K_i}` of closed convex cones
  contained in the reachable subspace `V` (`(C1)`–`(C3)`), with
  `Papers.arxiv_2603_08494.isAdmissibleConeFamily_def`,
  `Papers.arxiv_2603_08494.isAdmissibleConeFamily_iff`, and
  `Papers.arxiv_2603_08494.IsAdmissibleConeFamily.subset`.
* `Papers.arxiv_2603_08494.IsCouplingFamily`: coupling family `{L_γ}_{γ ≥ 0}` satisfying
  `(D1)` (`L_0 = id` on `V`), `(D2)` (monotonicity on `K_i`), and `(D3)` (`L_γ(K_i)` is a closed
  convex cone in `V`), with `Papers.arxiv_2603_08494.isCouplingFamily_def`,
  `Papers.arxiv_2603_08494.isCouplingFamily_iff`,
  `Papers.arxiv_2603_08494.IsCouplingFamily.coupledCone`, and
  `Papers.arxiv_2603_08494.IsCouplingFamily.coupledIntersectionProperCone`.
* `Papers.arxiv_2603_08494.coupledIntersection`: the `γ`-coupled intersection
  `⋂ i, L γ '' (K i : Set W)`, with `Papers.arxiv_2603_08494.coupledIntersection_def`,
  `Papers.arxiv_2603_08494.mem_coupledIntersection_iff`, and
  `Papers.arxiv_2603_08494.coupledIntersection_mono`.
* `Papers.arxiv_2603_08494.reachableUnitSphere`: the unit sphere `𝕊 = V ∩ Metric.sphere 0 1`
  inside the reachable subspace `V`, with `Papers.arxiv_2603_08494.reachableUnitSphere_def`,
  `Papers.arxiv_2603_08494.mem_reachableUnitSphere_iff`, and
  `Papers.arxiv_2603_08494.coupledIntersection_inter_reachableUnitSphere_eq`.
* `Papers.arxiv_2603_08494.compatibilityFunctional`,
  `Papers.arxiv_2603_08494.compatibilityFunctionalReal`, and
  `Papers.arxiv_2603_08494.sphericalCompatibilityFunctional`: spherical measure
  `Φ(γ) := S(K_int(γ) ∩ 𝕊)` and its monotonicity under `γ₁ ≤ γ₂` (Section 6.3 Proposition:
  `Papers.arxiv_2603_08494.compatibilityFunctional_mono`,
  `Papers.arxiv_2603_08494.compatibilityFunctionalReal_mono`,
  `Papers.arxiv_2603_08494.sphericalCompatibilityFunctional_eq_compatibilityFunctional`, and
  `Papers.arxiv_2603_08494.sphericalCompatibilityFunctional_mono`).
* `Papers.arxiv_2603_08494.compatibilityThreshold`,
  `Papers.arxiv_2603_08494.structuralCompatibilityThreshold`, and
  `Papers.arxiv_2603_08494.structuralCompatibilityThreshold_closed`: Principle 3 and its closed
  threshold remark, together with `Papers.arxiv_2603_08494.sphereCompatibilityThreshold` and
  `Papers.arxiv_2603_08494.sphereStructuralCompatibilityThreshold` for nonzero unit-sphere
  directions and `Papers.arxiv_2603_08494.manifoldCompatibilityThreshold` on Riemannian manifolds.

## Source correspondence

Corresponds to `main.tex` (lines 519–624):
* Section 6.1 ("Family of Admissible Rule Cones", lines 521–534, assumptions `(C1)`–`(C3)`):
  `properConeOfClosedConvexCone` and `IsAdmissibleConeFamily`.
* Section 6.2 ("Coupling Family", lines 535–568, assumptions `(D1)`–`(D3)`):
  `IsCouplingFamily` and `coupledIntersection`.
* Section 6.3 ("Compatibility Functional", lines 569–579): `reachableUnitSphere`,
  `compatibilityFunctional`, `compatibilityFunctionalReal`, and `sphericalCompatibilityFunctional`.
* Section 6.4 ("Monotonicity", Proposition, lines 580–599): `compatibilityFunctional_mono`,
  `compatibilityFunctionalReal_mono`, and `sphericalCompatibilityFunctional_mono`.
* Section 6.5 ("Compatibility Threshold", Principle 3 and Remark, lines 601–624):
  `compatibilityThreshold`, `structuralCompatibilityThreshold`,
  `structuralCompatibilityThreshold_closed`, `sphereCompatibilityThreshold`,
  `sphereStructuralCompatibilityThreshold`, and `manifoldCompatibilityThreshold`.
-/

@[expose] public section

namespace Papers.arxiv_2603_08494

open Bundle Filter MeasureTheory
open scoped Manifold Topology ENNReal Pointwise

section ConeFamily

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Every closed, nonempty convex cone in a normed real vector space contains `0` and therefore
defines a canonical `ProperCone ℝ W` (bridging assumptions `(C1)`–`(C3)`). -/
noncomputable def properConeOfClosedConvexCone (C : ConvexCone ℝ W)
    (hClosed : IsClosed (C : Set W)) (hNonempty : (C : Set W).Nonempty) : ProperCone ℝ W := by
  have hzero : (0 : W) ∈ C := by
    obtain ⟨x, hx⟩ := hNonempty
    have ht : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • x) atTop (𝓝 ((0 : ℝ) • x)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.smul_const x
    rw [zero_smul] at ht
    refine hClosed.mem_of_tendsto ht (Eventually.of_forall fun n ↦ ?_)
    exact C.smul_mem (by positivity) hx
  exact ⟨C.toPointedCone hzero, hClosed⟩

/-- Coercion of `properConeOfClosedConvexCone` recovers the underlying set of `C`. -/
@[simp]
theorem coe_properConeOfClosedConvexCone (C : ConvexCone ℝ W)
    (hClosed : IsClosed (C : Set W)) (hNonempty : (C : Set W).Nonempty) :
    (properConeOfClosedConvexCone C hClosed hNonempty : Set W) = (C : Set W) :=
  rfl

/-- Assumptions `(C1)`–`(C3)` for a family `{K_i}_{i : ι}` of closed convex cones inside a
reachable subspace `V : Submodule ℝ W`. Properties `(C1)` (closed, convex) and `(C3)` (nonempty)
are encoded directly by `ProperCone ℝ W` (`ProperCone.isClosed`, `ProperCone.convex`,
`ProperCone.nonempty`, `ProperCone.zero_mem`), while `(C2)` is `∀ i, (K i : Set W) ⊆ (V : Set W)`.
-/
def IsAdmissibleConeFamily {ι : Type*} (V : Submodule ℝ W) (K : ι → ProperCone ℝ W) : Prop :=
  ∀ i : ι, (K i : Set W) ⊆ (V : Set W)

/-- Unfolding lemma for `IsAdmissibleConeFamily`. -/
theorem isAdmissibleConeFamily_def {ι : Type*} (V : Submodule ℝ W) (K : ι → ProperCone ℝ W) :
    IsAdmissibleConeFamily V K ↔ ∀ i : ι, (K i : Set W) ⊆ (V : Set W) :=
  Iff.rfl

/-- Membership characterization for `IsAdmissibleConeFamily`. -/
@[simp, grind =]
theorem isAdmissibleConeFamily_iff {ι : Type*} (V : Submodule ℝ W) (K : ι → ProperCone ℝ W) :
    IsAdmissibleConeFamily V K ↔ ∀ i : ι, (K i : Set W) ⊆ (V : Set W) :=
  Iff.rfl

namespace IsAdmissibleConeFamily

variable {ι : Type*} {V : Submodule ℝ W} {K : ι → ProperCone ℝ W}

/-- `(C2)` (inclusion in reachable subspace): `(K i : Set W) ⊆ (V : Set W)`. -/
theorem subset (hK : IsAdmissibleConeFamily V K) (i : ι) : (K i : Set W) ⊆ (V : Set W) :=
  hK i

end IsAdmissibleConeFamily

end ConeFamily

section CouplingFamily

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Axioms `(D1)`–`(D3)` for a coupling family `L : ℝ → W → W` acting on a family of cones
`K : ι → ProperCone ℝ W` inside `V`:
* `(D1)`: `L 0` acts as the identity on `V`;
* `(D2)`: `L γ₁ '' K i ⊆ L γ₂ '' K i` whenever `0 ≤ γ₁ ≤ γ₂`;
* `(D3)`: for every `0 ≤ γ` and `i`, `L γ '' K i` is a closed convex cone contained in `V`. -/
structure IsCouplingFamily {ι : Type*} (V : Submodule ℝ W) (K : ι → ProperCone ℝ W)
    (L : ℝ → W → W) : Prop where
  /-- `(D1)`: `L 0` is the identity on `V`. -/
  apply_zero : ∀ v ∈ V, L 0 v = v
  /-- `(D2)`: monotonicity of the coupled cones `L_γ(K_i)` in `γ ≥ 0`. -/
  image_mono : ∀ ⦃γ₁ γ₂ : ℝ⦄, 0 ≤ γ₁ → γ₁ ≤ γ₂ → ∀ i : ι,
    L γ₁ '' (K i : Set W) ⊆ L γ₂ '' (K i : Set W)
  /-- `(D3)`: for each `γ ≥ 0` and `i`, `L_γ(K_i)` is a closed convex cone in `V`. -/
  image_properCone : ∀ ⦃γ : ℝ⦄, 0 ≤ γ → ∀ i : ι,
    ∃ C : ProperCone ℝ W, (C : Set W) ⊆ (V : Set W) ∧ (C : Set W) = L γ '' (K i : Set W)

/-- Unfolding lemma for `IsCouplingFamily`. -/
theorem isCouplingFamily_def {ι : Type*} (V : Submodule ℝ W) (K : ι → ProperCone ℝ W)
    (L : ℝ → W → W) :
    IsCouplingFamily V K L ↔
      (∀ v ∈ V, L 0 v = v) ∧
      (∀ ⦃γ₁ γ₂ : ℝ⦄, 0 ≤ γ₁ → γ₁ ≤ γ₂ → ∀ i : ι,
        L γ₁ '' (K i : Set W) ⊆ L γ₂ '' (K i : Set W)) ∧
      (∀ ⦃γ : ℝ⦄, 0 ≤ γ → ∀ i : ι,
        ∃ C : ProperCone ℝ W, (C : Set W) ⊆ (V : Set W) ∧ (C : Set W) = L γ '' (K i : Set W)) :=
  ⟨fun h ↦ ⟨h.apply_zero, h.image_mono, h.image_properCone⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Equivalence characterization for `IsCouplingFamily`. -/
@[simp, grind =]
theorem isCouplingFamily_iff {ι : Type*} (V : Submodule ℝ W) (K : ι → ProperCone ℝ W)
    (L : ℝ → W → W) :
    IsCouplingFamily V K L ↔
      (∀ v ∈ V, L 0 v = v) ∧
      (∀ ⦃γ₁ γ₂ : ℝ⦄, 0 ≤ γ₁ → γ₁ ≤ γ₂ → ∀ i : ι,
        L γ₁ '' (K i : Set W) ⊆ L γ₂ '' (K i : Set W)) ∧
      (∀ ⦃γ : ℝ⦄, 0 ≤ γ → ∀ i : ι,
        ∃ C : ProperCone ℝ W, (C : Set W) ⊆ (V : Set W) ∧ (C : Set W) = L γ '' (K i : Set W)) :=
  isCouplingFamily_def V K L

/-- The `γ`-coupled intersection `K_int(γ) := ⋂ i, L_γ(K_i)`. -/
def coupledIntersection {ι : Type*} (K : ι → ProperCone ℝ W) (L : ℝ → W → W) (γ : ℝ) :
    Set W :=
  ⋂ i : ι, L γ '' (K i : Set W)

/-- Unfolding lemma for `coupledIntersection`. -/
theorem coupledIntersection_def {ι : Type*} (K : ι → ProperCone ℝ W) (L : ℝ → W → W) (γ : ℝ) :
    coupledIntersection K L γ = ⋂ i : ι, L γ '' (K i : Set W) :=
  rfl

/-- Membership characterization for `coupledIntersection`. -/
@[simp, grind =]
theorem mem_coupledIntersection_iff {ι : Type*} (K : ι → ProperCone ℝ W) (L : ℝ → W → W)
    (γ : ℝ) (v : W) :
    v ∈ coupledIntersection K L γ ↔ ∀ i : ι, v ∈ L γ '' (K i : Set W) :=
  Set.mem_iInter

/-- At `γ = 0`, `coupledIntersection K L 0` equals the uncoupled intersection `⋂ i, K i`. -/
theorem coupledIntersection_zero_of_isCouplingFamily {ι : Type*} {V : Submodule ℝ W}
    {K : ι → ProperCone ℝ W} {L : ℝ → W → W} (hK : IsAdmissibleConeFamily V K)
    (hL : IsCouplingFamily V K L) :
    coupledIntersection K L 0 = ⋂ i : ι, (K i : Set W) := by
  ext v
  simp only [mem_coupledIntersection_iff, Set.mem_iInter, Set.mem_image]
  refine forall_congr' fun i ↦ ?_
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [hL.apply_zero x (hK i hx)]
  · intro hv
    exact ⟨v, hv, hL.apply_zero v (hK i hv)⟩

/-- Monotonicity of `coupledIntersection K L γ` for `0 ≤ γ₁ ≤ γ₂`. -/
theorem coupledIntersection_mono {ι : Type*} {K : ι → ProperCone ℝ W} {L : ℝ → W → W}
    (hD2 : ∀ ⦃γ₁ γ₂ : ℝ⦄, 0 ≤ γ₁ → γ₁ ≤ γ₂ → ∀ i : ι,
      L γ₁ '' (K i : Set W) ⊆ L γ₂ '' (K i : Set W))
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hle : γ₁ ≤ γ₂) :
    coupledIntersection K L γ₁ ⊆ coupledIntersection K L γ₂ := by
  intro v hv
  rw [mem_coupledIntersection_iff] at hv ⊢
  exact fun i ↦ hD2 hγ₁ hle i (hv i)

namespace IsCouplingFamily

variable {ι : Type*} {V : Submodule ℝ W} {K : ι → ProperCone ℝ W} {L : ℝ → W → W}

/-- The `γ`-coupled cone `L_γ(K_i)` bundled as a `ProperCone ℝ W` for `0 ≤ γ`. -/
noncomputable def coupledCone (hL : IsCouplingFamily V K L) {γ : ℝ} (hγ : 0 ≤ γ) (i : ι) :
    ProperCone ℝ W :=
  Classical.choose (hL.image_properCone hγ i)

/-- The underlying set of `hL.coupledCone hγ i` equals `L γ '' (K i : Set W)`. -/
@[simp]
theorem coe_coupledCone (hL : IsCouplingFamily V K L) {γ : ℝ} (hγ : 0 ≤ γ) (i : ι) :
    (hL.coupledCone hγ i : Set W) = L γ '' (K i : Set W) :=
  (Classical.choose_spec (hL.image_properCone hγ i)).2

/-- Each `hL.coupledCone hγ i` is contained in the reachable subspace `V`. -/
theorem coupledCone_subset (hL : IsCouplingFamily V K L) {γ : ℝ} (hγ : 0 ≤ γ) (i : ι) :
    (hL.coupledCone hγ i : Set W) ⊆ (V : Set W) :=
  (Classical.choose_spec (hL.image_properCone hγ i)).1

/-- The `γ`-coupled intersection `K_int(γ)` bundled as a `ProperCone ℝ W` for `0 ≤ γ`. -/
noncomputable def coupledIntersectionProperCone (hL : IsCouplingFamily V K L) {γ : ℝ}
    (hγ : 0 ≤ γ) : ProperCone ℝ W :=
  ⨅ i : ι, hL.coupledCone hγ i

/-- The underlying set of `hL.coupledIntersectionProperCone hγ` equals
`coupledIntersection K L γ`. -/
@[simp]
theorem coe_coupledIntersectionProperCone (hL : IsCouplingFamily V K L) {γ : ℝ}
    (hγ : 0 ≤ γ) :
    (hL.coupledIntersectionProperCone hγ : Set W) = coupledIntersection K L γ := by
  ext v
  simp [coupledIntersectionProperCone, mem_coupledIntersection_iff]

/-- When `ι` is nonempty, `coupledIntersection K L γ` is contained in `V`. -/
theorem coupledIntersection_subset [Nonempty ι] (hL : IsCouplingFamily V K L) {γ : ℝ}
    (hγ : 0 ≤ γ) :
    coupledIntersection K L γ ⊆ (V : Set W) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  intro v hv
  rw [mem_coupledIntersection_iff] at hv
  have hvi := hv i₀
  rw [← hL.coe_coupledCone hγ i₀] at hvi
  exact hL.coupledCone_subset hγ i₀ hvi

/-- Every `γ`-coupled intersection (`0 ≤ γ`) of proper cones contains `0`. -/
theorem zero_mem_coupledIntersection (hL : IsCouplingFamily V K L) {γ : ℝ} (hγ : 0 ≤ γ) :
    (0 : W) ∈ coupledIntersection K L γ := by
  rw [← hL.coe_coupledIntersectionProperCone hγ]
  exact (hL.coupledIntersectionProperCone hγ).zero_mem

end IsCouplingFamily

end CouplingFamily

section CompatibilityFunctional

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The unit sphere `𝕊 := V ∩ Metric.sphere (0 : W) 1` inside the reachable subspace `V`. -/
def reachableUnitSphere (V : Submodule ℝ W) : Set W :=
  (V : Set W) ∩ Metric.sphere (0 : W) 1

/-- Unfolding lemma for `reachableUnitSphere`. -/
theorem reachableUnitSphere_def (V : Submodule ℝ W) :
    reachableUnitSphere V = (V : Set W) ∩ Metric.sphere (0 : W) 1 :=
  rfl

/-- Membership characterization for `reachableUnitSphere`. -/
@[simp, grind =]
theorem mem_reachableUnitSphere_iff (V : Submodule ℝ W) (v : W) :
    v ∈ reachableUnitSphere V ↔ v ∈ V ∧ ‖v‖ = 1 := by
  rw [reachableUnitSphere_def, Set.mem_inter_iff, SetLike.mem_coe, mem_sphere_zero_iff_norm]

/-- When `ι` is nonempty and `0 ≤ γ`, intersecting `K_int(γ)` with the reachable unit sphere
`reachableUnitSphere V` agrees with intersecting `K_int(γ)` with `Metric.sphere (0 : W) 1`. -/
theorem coupledIntersection_inter_reachableUnitSphere_eq {ι : Type*} [Nonempty ι]
    {V : Submodule ℝ W} {K : ι → ProperCone ℝ W} {L : ℝ → W → W}
    (hL : IsCouplingFamily V K L) {γ : ℝ} (hγ : 0 ≤ γ) :
    coupledIntersection K L γ ∩ reachableUnitSphere V =
      coupledIntersection K L γ ∩ Metric.sphere (0 : W) 1 := by
  ext v
  simp only [Set.mem_inter_iff, mem_reachableUnitSphere_iff, mem_sphere_zero_iff_norm]
  exact ⟨fun ⟨hv, _, hnorm⟩ ↦ ⟨hv, hnorm⟩,
    fun ⟨hv, hnorm⟩ ↦ ⟨hv, hL.coupledIntersection_subset hγ hv, hnorm⟩⟩

/-- The `ℝ≥0∞`-valued compatibility functional `Φ(γ) := S(K_int(γ) ∩ S)`, measuring the
intersection of `K_int(γ)` with the unit sphere `Metric.sphere (0 : W) 1`. -/
noncomputable def compatibilityFunctional [MeasurableSpace W] {ι : Type*}
    (S : MeasureTheory.Measure W) (K : ι → ProperCone ℝ W) (L : ℝ → W → W) (γ : ℝ) : ℝ≥0∞ :=
  S (coupledIntersection K L γ ∩ Metric.sphere (0 : W) 1)

/-- Unfolding lemma for `compatibilityFunctional`. -/
theorem compatibilityFunctional_def [MeasurableSpace W] {ι : Type*}
    (S : MeasureTheory.Measure W) (K : ι → ProperCone ℝ W) (L : ℝ → W → W) (γ : ℝ) :
    compatibilityFunctional S K L γ =
      S (coupledIntersection K L γ ∩ Metric.sphere (0 : W) 1) :=
  rfl

/-- Evaluation formula for `compatibilityFunctional`. -/
@[simp, grind =]
theorem compatibilityFunctional_apply [MeasurableSpace W] {ι : Type*}
    (S : MeasureTheory.Measure W) (K : ι → ProperCone ℝ W) (L : ℝ → W → W) (γ : ℝ) :
    compatibilityFunctional S K L γ =
      S (coupledIntersection K L γ ∩ Metric.sphere (0 : W) 1) :=
  rfl

/-- Real-valued compatibility functional `Φ(γ).toReal` (taking value `0` when
`K_int(γ) ∩ S = ∅`). -/
noncomputable def compatibilityFunctionalReal [MeasurableSpace W] {ι : Type*}
    (S : MeasureTheory.Measure W) (K : ι → ProperCone ℝ W) (L : ℝ → W → W) (γ : ℝ) : ℝ :=
  (compatibilityFunctional S K L γ).toReal

/-- Unfolding lemma for `compatibilityFunctionalReal`. -/
theorem compatibilityFunctionalReal_def [MeasurableSpace W] {ι : Type*}
    (S : MeasureTheory.Measure W) (K : ι → ProperCone ℝ W) (L : ℝ → W → W) (γ : ℝ) :
    compatibilityFunctionalReal S K L γ = (compatibilityFunctional S K L γ).toReal :=
  rfl

/-- Evaluation formula for `compatibilityFunctionalReal`. -/
@[simp, grind =]
theorem compatibilityFunctionalReal_apply [MeasurableSpace W] {ι : Type*}
    (S : MeasureTheory.Measure W) (K : ι → ProperCone ℝ W) (L : ℝ → W → W) (γ : ℝ) :
    compatibilityFunctionalReal S K L γ = (compatibilityFunctional S K L γ).toReal :=
  rfl

/-- When `K_int(γ) ∩ S = ∅`, both `compatibilityFunctional` and `compatibilityFunctionalReal`
vanish (`S(∅) = 0`). -/
theorem compatibilityFunctional_eq_zero_of_disjoint [MeasurableSpace W] {ι : Type*}
    (S : MeasureTheory.Measure W) {K : ι → ProperCone ℝ W} {L : ℝ → W → W} {γ : ℝ}
    (hdisj : coupledIntersection K L γ ∩ Metric.sphere (0 : W) 1 = ∅) :
    compatibilityFunctional S K L γ = 0 ∧ compatibilityFunctionalReal S K L γ = 0 := by
  simp [compatibilityFunctional_apply, compatibilityFunctionalReal_apply, hdisj]

/-- Connection to `ProperCone.unitSection`: for `0 ≤ γ`, `compatibilityFunctional` is the
measure of `(hL.coupledIntersectionProperCone hγ).unitSection`. -/
theorem compatibilityFunctional_eq_unitSection [MeasurableSpace W] {ι : Type*}
    {V : Submodule ℝ W} {K : ι → ProperCone ℝ W} {L : ℝ → W → W}
    (S : MeasureTheory.Measure W) (hL : IsCouplingFamily V K L) {γ : ℝ} (hγ : 0 ≤ γ) :
    compatibilityFunctional S K L γ =
      S ((hL.coupledIntersectionProperCone hγ).unitSection) := by
  rw [compatibilityFunctional_apply, ProperCone.unitSection_def]
  rw [hL.coe_coupledIntersectionProperCone hγ]

/-- **Section 6.3 Proposition (monotonicity of `Φ`)**: if `0 ≤ γ₁ ≤ γ₂`, then
`Φ(γ₁) ≤ Φ(γ₂)` in `ℝ≥0∞`. -/
theorem compatibilityFunctional_mono [MeasurableSpace W] {ι : Type*}
    (S : MeasureTheory.Measure W) {K : ι → ProperCone ℝ W} {L : ℝ → W → W}
    (hD2 : ∀ ⦃γ₁ γ₂ : ℝ⦄, 0 ≤ γ₁ → γ₁ ≤ γ₂ → ∀ i : ι,
      L γ₁ '' (K i : Set W) ⊆ L γ₂ '' (K i : Set W))
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hle : γ₁ ≤ γ₂) :
    compatibilityFunctional S K L γ₁ ≤ compatibilityFunctional S K L γ₂ := by
  rw [compatibilityFunctional_apply, compatibilityFunctional_apply]
  exact measure_mono (Set.inter_subset_inter_left _ (coupledIntersection_mono hD2 hγ₁ hle))

/-- **Section 6.3 Proposition (real-valued monotonicity of `Φ`)**: when `Φ(γ₂) ≠ ⊤`,
`0 ≤ γ₁ ≤ γ₂` implies `Φ(γ₁).toReal ≤ Φ(γ₂).toReal`. -/
theorem compatibilityFunctionalReal_mono [MeasurableSpace W] {ι : Type*}
    (S : MeasureTheory.Measure W) {K : ι → ProperCone ℝ W} {L : ℝ → W → W}
    (hD2 : ∀ ⦃γ₁ γ₂ : ℝ⦄, 0 ≤ γ₁ → γ₁ ≤ γ₂ → ∀ i : ι,
      L γ₁ '' (K i : Set W) ⊆ L γ₂ '' (K i : Set W))
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hle : γ₁ ≤ γ₂)
    (hfin : compatibilityFunctional S K L γ₂ ≠ ⊤) :
    compatibilityFunctionalReal S K L γ₁ ≤ compatibilityFunctionalReal S K L γ₂ := by
  rw [compatibilityFunctionalReal_apply, compatibilityFunctionalReal_apply]
  exact ENNReal.toReal_mono hfin (compatibilityFunctional_mono S hD2 hγ₁ hle)

/-- Spherical Hausdorff compatibility functional on a finite-dimensional subspace `V` of dimension
`r ≥ 1`, measuring `K_int(γ) ∩ 𝕊` with the `(r - 1)`-dimensional Hausdorff measure
`μH[(Module.finrank ℝ V : ℝ) - 1]`, where `𝕊 = reachableUnitSphere V`. -/
noncomputable def sphericalCompatibilityFunctional [MeasurableSpace W] [BorelSpace W]
    {ι : Type*} (V : Submodule ℝ W) (K : ι → ProperCone ℝ W) (L : ℝ → W → W) (γ : ℝ) : ℝ≥0∞ :=
  MeasureTheory.Measure.hausdorffMeasure ((Module.finrank ℝ V : ℝ) - 1)
    (coupledIntersection K L γ ∩ reachableUnitSphere V)

/-- Unfolding lemma for `sphericalCompatibilityFunctional`. -/
theorem sphericalCompatibilityFunctional_def [MeasurableSpace W] [BorelSpace W]
    {ι : Type*} (V : Submodule ℝ W) (K : ι → ProperCone ℝ W) (L : ℝ → W → W) (γ : ℝ) :
    sphericalCompatibilityFunctional V K L γ =
      MeasureTheory.Measure.hausdorffMeasure ((Module.finrank ℝ V : ℝ) - 1)
        (coupledIntersection K L γ ∩ reachableUnitSphere V) :=
  rfl

/-- Evaluation formula for `sphericalCompatibilityFunctional`. -/
@[simp, grind =]
theorem sphericalCompatibilityFunctional_apply [MeasurableSpace W] [BorelSpace W]
    {ι : Type*} (V : Submodule ℝ W) (K : ι → ProperCone ℝ W) (L : ℝ → W → W) (γ : ℝ) :
    sphericalCompatibilityFunctional V K L γ =
      MeasureTheory.Measure.hausdorffMeasure ((Module.finrank ℝ V : ℝ) - 1)
        (coupledIntersection K L γ ∩ reachableUnitSphere V) :=
  rfl

/-- When `ι` is nonempty and `0 ≤ γ`, `sphericalCompatibilityFunctional V K L γ` equals
`compatibilityFunctional` for the `(finrank ℝ V - 1)`-dimensional Hausdorff measure. -/
theorem sphericalCompatibilityFunctional_eq_compatibilityFunctional [MeasurableSpace W]
    [BorelSpace W] {ι : Type*} [Nonempty ι] (V : Submodule ℝ W) {K : ι → ProperCone ℝ W}
    {L : ℝ → W → W} (hL : IsCouplingFamily V K L) {γ : ℝ} (hγ : 0 ≤ γ) :
    sphericalCompatibilityFunctional V K L γ =
      compatibilityFunctional
        (MeasureTheory.Measure.hausdorffMeasure ((Module.finrank ℝ V : ℝ) - 1)) K L γ := by
  rw [sphericalCompatibilityFunctional_apply, compatibilityFunctional_apply,
    coupledIntersection_inter_reachableUnitSphere_eq hL hγ]

/-- Monotonicity of `sphericalCompatibilityFunctional` for `0 ≤ γ₁ ≤ γ₂`. -/
theorem sphericalCompatibilityFunctional_mono [MeasurableSpace W] [BorelSpace W]
    {ι : Type*} (V : Submodule ℝ W) {K : ι → ProperCone ℝ W} {L : ℝ → W → W}
    (hD2 : ∀ ⦃γ₁ γ₂ : ℝ⦄, 0 ≤ γ₁ → γ₁ ≤ γ₂ → ∀ i : ι,
      L γ₁ '' (K i : Set W) ⊆ L γ₂ '' (K i : Set W))
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hle : γ₁ ≤ γ₂) :
    sphericalCompatibilityFunctional V K L γ₁ ≤ sphericalCompatibilityFunctional V K L γ₂ := by
  rw [sphericalCompatibilityFunctional_apply, sphericalCompatibilityFunctional_apply]
  exact measure_mono (Set.inter_subset_inter_left _ (coupledIntersection_mono hD2 hγ₁ hle))

end CompatibilityFunctional

section CompatibilityThreshold

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The set of nonnegative coupling parameters `{γ ≥ 0 | K_int(γ).Nonempty}`. -/
def feasibleCouplingSet {ι : Type*} (K : ι → ProperCone ℝ W) (L : ℝ → W → W) : Set ℝ :=
  {γ : ℝ | 0 ≤ γ ∧ (coupledIntersection K L γ).Nonempty}

/-- Unfolding lemma for `feasibleCouplingSet`. -/
theorem feasibleCouplingSet_def {ι : Type*} (K : ι → ProperCone ℝ W) (L : ℝ → W → W) :
    feasibleCouplingSet K L = {γ : ℝ | 0 ≤ γ ∧ (coupledIntersection K L γ).Nonempty} :=
  rfl

/-- Membership characterization for `feasibleCouplingSet`. -/
@[simp, grind =]
theorem mem_feasibleCouplingSet_iff {ι : Type*} (K : ι → ProperCone ℝ W) (L : ℝ → W → W)
    (γ : ℝ) :
    γ ∈ feasibleCouplingSet K L ↔ 0 ≤ γ ∧ (coupledIntersection K L γ).Nonempty :=
  Iff.rfl

/-- `feasibleCouplingSet K L` is bounded below by `0`. -/
theorem bddBelow_feasibleCouplingSet {ι : Type*} (K : ι → ProperCone ℝ W) (L : ℝ → W → W) :
    BddBelow (feasibleCouplingSet K L) :=
  ⟨0, fun _ hγ ↦ hγ.1⟩

/-- The structural compatibility threshold `γ* := inf {γ ≥ 0 | K_int(γ) ≠ ∅}`. -/
noncomputable def compatibilityThreshold {ι : Type*} (K : ι → ProperCone ℝ W) (L : ℝ → W → W) :
    ℝ :=
  sInf (feasibleCouplingSet K L)

/-- Unfolding lemma for `compatibilityThreshold`. -/
theorem compatibilityThreshold_def {ι : Type*} (K : ι → ProperCone ℝ W) (L : ℝ → W → W) :
    compatibilityThreshold K L = sInf (feasibleCouplingSet K L) :=
  rfl

/-- `compatibilityThreshold K L` is always nonnegative. -/
theorem compatibilityThreshold_nonneg {ι : Type*} (K : ι → ProperCone ℝ W) (L : ℝ → W → W) :
    0 ≤ compatibilityThreshold K L := by
  by_cases hne : (feasibleCouplingSet K L).Nonempty
  · exact le_csInf hne fun _ hγ ↦ hγ.1
  · simp [compatibilityThreshold_def, Set.not_nonempty_iff_eq_empty.mp hne]

/-- **Principle 3 (Structural Compatibility Threshold)**: when `feasibleCouplingSet K L` is
nonempty and `L_γ(K_i)` is monotone in `γ ≥ 0`:
1. for every `0 ≤ γ < γ*`, `K_int(γ) = ∅`;
2. for every `γ > γ*`, `K_int(γ) ≠ ∅`. -/
theorem structuralCompatibilityThreshold {ι : Type*} {K : ι → ProperCone ℝ W} {L : ℝ → W → W}
    (hD2 : ∀ ⦃γ₁ γ₂ : ℝ⦄, 0 ≤ γ₁ → γ₁ ≤ γ₂ → ∀ i : ι,
      L γ₁ '' (K i : Set W) ⊆ L γ₂ '' (K i : Set W))
    (hne : (feasibleCouplingSet K L).Nonempty) :
    (∀ ⦃γ : ℝ⦄, 0 ≤ γ → γ < compatibilityThreshold K L → coupledIntersection K L γ = ∅) ∧
      (∀ ⦃γ : ℝ⦄, compatibilityThreshold K L < γ → (coupledIntersection K L γ).Nonempty) := by
  refine ⟨?_, ?_⟩
  · intro γ hγ hlt
    by_contra hne_γ
    have hmem : γ ∈ feasibleCouplingSet K L :=
      ⟨hγ, Set.nonempty_iff_ne_empty.mpr hne_γ⟩
    exact not_lt_of_ge (csInf_le (bddBelow_feasibleCouplingSet K L) hmem) hlt
  · intro γ hgt
    obtain ⟨γ₀, hγ₀, hγ₀_lt⟩ := exists_lt_of_csInf_lt hne hgt
    exact hγ₀.2.mono (coupledIntersection_mono hD2 hγ₀.1 hγ₀_lt.le)

/-- **Remark after Principle 3**: if `feasibleCouplingSet K L` is nonempty and closed, then
`K_int(γ*) ≠ ∅` and `K_int(γ) ≠ ∅` for all `γ ≥ γ*`. -/
theorem structuralCompatibilityThreshold_closed {ι : Type*} {K : ι → ProperCone ℝ W}
    {L : ℝ → W → W}
    (hD2 : ∀ ⦃γ₁ γ₂ : ℝ⦄, 0 ≤ γ₁ → γ₁ ≤ γ₂ → ∀ i : ι,
      L γ₁ '' (K i : Set W) ⊆ L γ₂ '' (K i : Set W))
    (hne : (feasibleCouplingSet K L).Nonempty) (hClosed : IsClosed (feasibleCouplingSet K L)) :
    (coupledIntersection K L (compatibilityThreshold K L)).Nonempty ∧
      ∀ ⦃γ : ℝ⦄, compatibilityThreshold K L ≤ γ → (coupledIntersection K L γ).Nonempty := by
  have hmem : compatibilityThreshold K L ∈ feasibleCouplingSet K L :=
    hClosed.csInf_mem hne (bddBelow_feasibleCouplingSet K L)
  refine ⟨hmem.2, fun γ hle ↦ ?_⟩
  exact hmem.2.mono (coupledIntersection_mono hD2 hmem.1 hle)

/-- Under `(D3)`, every `K_int(γ)` (`0 ≤ γ`) contains `0`, so `feasibleCouplingSet K L = Set.Ici 0`
and `compatibilityThreshold K L = 0`. -/
theorem compatibilityThreshold_eq_zero_of_isCouplingFamily {ι : Type*} {V : Submodule ℝ W}
    {K : ι → ProperCone ℝ W} {L : ℝ → W → W} (hL : IsCouplingFamily V K L) :
    feasibleCouplingSet K L = Set.Ici 0 ∧ compatibilityThreshold K L = 0 := by
  have hset : feasibleCouplingSet K L = Set.Ici 0 := by
    ext γ
    simp only [mem_feasibleCouplingSet_iff, Set.mem_Ici, and_iff_left_iff_imp]
    intro hγ
    exact ⟨0, hL.zero_mem_coupledIntersection hγ⟩
  refine ⟨hset, ?_⟩
  rw [compatibilityThreshold_def, hset, csInf_Ici]

/-- The set of nonnegative coupling parameters `{γ ≥ 0 | (K_int(γ) ∩ S).Nonempty}` for which a
nonzero common admissible tangent direction exists on the unit sphere `Metric.sphere (0 : W) 1`. -/
def sphereFeasibleCouplingSet {ι : Type*} (K : ι → ProperCone ℝ W) (L : ℝ → W → W) : Set ℝ :=
  {γ : ℝ | 0 ≤ γ ∧ (coupledIntersection K L γ ∩ Metric.sphere (0 : W) 1).Nonempty}

/-- Unfolding lemma for `sphereFeasibleCouplingSet`. -/
theorem sphereFeasibleCouplingSet_def {ι : Type*} (K : ι → ProperCone ℝ W) (L : ℝ → W → W) :
    sphereFeasibleCouplingSet K L =
      {γ : ℝ | 0 ≤ γ ∧ (coupledIntersection K L γ ∩ Metric.sphere (0 : W) 1).Nonempty} :=
  rfl

/-- Membership characterization for `sphereFeasibleCouplingSet`. -/
@[simp, grind =]
theorem mem_sphereFeasibleCouplingSet_iff {ι : Type*} (K : ι → ProperCone ℝ W)
    (L : ℝ → W → W) (γ : ℝ) :
    γ ∈ sphereFeasibleCouplingSet K L ↔
      0 ≤ γ ∧ (coupledIntersection K L γ ∩ Metric.sphere (0 : W) 1).Nonempty :=
  Iff.rfl

/-- Equivalence between `γ ∈ sphereFeasibleCouplingSet K L` and non-triviality
`hL.coupledIntersectionProperCone hγ ≠ ⊥`. -/
theorem mem_sphereFeasibleCouplingSet_iff_ne_bot {ι : Type*} {V : Submodule ℝ W}
    {K : ι → ProperCone ℝ W} {L : ℝ → W → W} (hL : IsCouplingFamily V K L) {γ : ℝ}
    (hγ : 0 ≤ γ) :
    γ ∈ sphereFeasibleCouplingSet K L ↔ hL.coupledIntersectionProperCone hγ ≠ ⊥ := by
  rw [mem_sphereFeasibleCouplingSet_iff, ← ProperCone.nonempty_unitSection_iff,
    ProperCone.unitSection_def, hL.coe_coupledIntersectionProperCone hγ]
  exact and_iff_right hγ

/-- `sphereFeasibleCouplingSet K L` is bounded below by `0`. -/
theorem bddBelow_sphereFeasibleCouplingSet {ι : Type*} (K : ι → ProperCone ℝ W)
    (L : ℝ → W → W) :
    BddBelow (sphereFeasibleCouplingSet K L) :=
  ⟨0, fun _ hγ ↦ hγ.1⟩

/-- The nontrivial unit-sphere compatibility threshold
`γ*_S := inf {γ ≥ 0 | K_int(γ) ∩ S ≠ ∅}`. -/
noncomputable def sphereCompatibilityThreshold {ι : Type*} (K : ι → ProperCone ℝ W)
    (L : ℝ → W → W) : ℝ :=
  sInf (sphereFeasibleCouplingSet K L)

/-- Unfolding lemma for `sphereCompatibilityThreshold`. -/
theorem sphereCompatibilityThreshold_def {ι : Type*} (K : ι → ProperCone ℝ W)
    (L : ℝ → W → W) :
    sphereCompatibilityThreshold K L = sInf (sphereFeasibleCouplingSet K L) :=
  rfl

/-- `sphereCompatibilityThreshold K L` is always nonnegative. -/
theorem sphereCompatibilityThreshold_nonneg {ι : Type*} (K : ι → ProperCone ℝ W)
    (L : ℝ → W → W) :
    0 ≤ sphereCompatibilityThreshold K L := by
  by_cases hne : (sphereFeasibleCouplingSet K L).Nonempty
  · exact le_csInf hne fun _ hγ ↦ hγ.1
  · simp [sphereCompatibilityThreshold_def, Set.not_nonempty_iff_eq_empty.mp hne]

/-- **Principle 3 (unit-sphere nontrivial direction form)**: when `sphereFeasibleCouplingSet K L`
is nonempty and `L_γ(K_i)` is monotone in `γ ≥ 0`:
1. for every `0 ≤ γ < γ*_S`, `K_int(γ) ∩ S = ∅` (no nonzero common tangent direction exists);
2. for every `γ > γ*_S`, `K_int(γ) ∩ S ≠ ∅`. -/
theorem sphereStructuralCompatibilityThreshold {ι : Type*} {K : ι → ProperCone ℝ W}
    {L : ℝ → W → W}
    (hD2 : ∀ ⦃γ₁ γ₂ : ℝ⦄, 0 ≤ γ₁ → γ₁ ≤ γ₂ → ∀ i : ι,
      L γ₁ '' (K i : Set W) ⊆ L γ₂ '' (K i : Set W))
    (hne : (sphereFeasibleCouplingSet K L).Nonempty) :
    (∀ ⦃γ : ℝ⦄, 0 ≤ γ → γ < sphereCompatibilityThreshold K L →
      coupledIntersection K L γ ∩ Metric.sphere (0 : W) 1 = ∅) ∧
    (∀ ⦃γ : ℝ⦄, sphereCompatibilityThreshold K L < γ →
      (coupledIntersection K L γ ∩ Metric.sphere (0 : W) 1).Nonempty) := by
  refine ⟨?_, ?_⟩
  · intro γ hγ hlt
    by_contra hne_γ
    have hmem : γ ∈ sphereFeasibleCouplingSet K L :=
      ⟨hγ, Set.nonempty_iff_ne_empty.mpr hne_γ⟩
    exact not_lt_of_ge (csInf_le (bddBelow_sphereFeasibleCouplingSet K L) hmem) hlt
  · intro γ hgt
    obtain ⟨γ₀, hγ₀, hγ₀_lt⟩ := exists_lt_of_csInf_lt hne hgt
    exact hγ₀.2.mono
      (Set.inter_subset_inter_left _ (coupledIntersection_mono hD2 hγ₀.1 hγ₀_lt.le))

/-- **Remark after Principle 3 (unit-sphere form)**: if `sphereFeasibleCouplingSet K L` is
nonempty and closed, then `K_int(γ*_S) ∩ S ≠ ∅` and `K_int(γ) ∩ S ≠ ∅` for all `γ ≥ γ*_S`. -/
theorem sphereStructuralCompatibilityThreshold_closed {ι : Type*} {K : ι → ProperCone ℝ W}
    {L : ℝ → W → W}
    (hD2 : ∀ ⦃γ₁ γ₂ : ℝ⦄, 0 ≤ γ₁ → γ₁ ≤ γ₂ → ∀ i : ι,
      L γ₁ '' (K i : Set W) ⊆ L γ₂ '' (K i : Set W))
    (hne : (sphereFeasibleCouplingSet K L).Nonempty)
    (hClosed : IsClosed (sphereFeasibleCouplingSet K L)) :
    (coupledIntersection K L (sphereCompatibilityThreshold K L) ∩
        Metric.sphere (0 : W) 1).Nonempty ∧
      ∀ ⦃γ : ℝ⦄, sphereCompatibilityThreshold K L ≤ γ →
        (coupledIntersection K L γ ∩ Metric.sphere (0 : W) 1).Nonempty := by
  have hmem : sphereCompatibilityThreshold K L ∈ sphereFeasibleCouplingSet K L :=
    hClosed.csInf_mem hne (bddBelow_sphereFeasibleCouplingSet K L)
  refine ⟨hmem.2, fun γ hle ↦ ?_⟩
  exact hmem.2.mono (Set.inter_subset_inter_left _ (coupledIntersection_mono hD2 hmem.1 hle))

end CompatibilityThreshold

section ManifoldPrinciple3

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Θ : Type*} [TopologicalSpace Θ] [ChartedSpace H Θ] [IsManifold I 1 Θ]
  [Bundle.RiemannianBundle (fun θ : Θ ↦ TangentSpace I θ)]

omit [FiniteDimensional ℝ E] [IsManifold I 1 Θ] in
/-- **Principle 3 and Section 6.3 Proposition (Riemannian manifold form)**: at a strategy
profile `θ ∈ Θ` with reachable subspace `V : Submodule ℝ (TangentSpace I θ)` and admissible
rule cones `{K_i}_{i : ι}` coupled by `L`, `K_int(0)` recovers the uncoupled intersection
`⋂ i, K_i`, the spherical Hausdorff compatibility functional `Φ(γ)` is monotone on `[0, ∞)`,
and the compatibility thresholds `γ*` and `γ*_S` govern nonemptiness of `K_int(γ)` and
`K_int(γ) ∩ S`. -/
theorem manifoldCompatibilityThreshold {ι : Type*} (θ : Θ)
    [MeasurableSpace (TangentSpace I θ)] [BorelSpace (TangentSpace I θ)]
    (V : Submodule ℝ (TangentSpace I θ)) {K : ι → ProperCone ℝ (TangentSpace I θ)}
    {L : ℝ → TangentSpace I θ → TangentSpace I θ} (hK : IsAdmissibleConeFamily V K)
    (hL : IsCouplingFamily V K L)
    (hneS : (sphereFeasibleCouplingSet K L).Nonempty) :
    coupledIntersection K L 0 = ⋂ i : ι, (K i : Set (TangentSpace I θ)) ∧
    (∀ ⦃γ₁ γ₂ : ℝ⦄, 0 ≤ γ₁ → γ₁ ≤ γ₂ →
      sphericalCompatibilityFunctional V K L γ₁ ≤ sphericalCompatibilityFunctional V K L γ₂) ∧
    ((∀ ⦃γ : ℝ⦄, 0 ≤ γ → γ < compatibilityThreshold K L → coupledIntersection K L γ = ∅) ∧
      (∀ ⦃γ : ℝ⦄, compatibilityThreshold K L < γ → (coupledIntersection K L γ).Nonempty)) ∧
    ((∀ ⦃γ : ℝ⦄, 0 ≤ γ → γ < sphereCompatibilityThreshold K L →
        coupledIntersection K L γ ∩ Metric.sphere (0 : TangentSpace I θ) 1 = ∅) ∧
      (∀ ⦃γ : ℝ⦄, sphereCompatibilityThreshold K L < γ →
        (coupledIntersection K L γ ∩ Metric.sphere (0 : TangentSpace I θ) 1).Nonempty)) :=
  ⟨coupledIntersection_zero_of_isCouplingFamily hK hL,
   fun _ _ hγ₁ hle ↦ sphericalCompatibilityFunctional_mono V hL.image_mono hγ₁ hle,
   structuralCompatibilityThreshold hL.image_mono
     ⟨0, (compatibilityThreshold_eq_zero_of_isCouplingFamily hL).1 ▸ Set.mem_Ici.mpr le_rfl⟩,
   sphereStructuralCompatibilityThreshold hL.image_mono hneS⟩

end ManifoldPrinciple3

end Papers.arxiv_2603_08494
