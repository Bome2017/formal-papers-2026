module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "Closing in on the
   kernel of an operator between Banach spaces", arXiv:2604.26259,
   https://arxiv.org/abs/2604.26259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Core Definitions for Z-Stability and Kernel Distance Bounds

Foundational definitions and basic API lemmas for Douglas S. Bridges,
*Closing in on the kernel of an operator between Banach spaces* (`arXiv:2604.26259`).

## Main declarations

* `Papers.arxiv_2604_26259.metricComplement`: metric complement `~S` of a subset `S`.
* `Papers.arxiv_2604_26259.IsZStableAt`, `IsZStableOn`, `IsZStable`: pointwise and global
  Z-stability of a map from a metric space to a normed space.
* `Papers.arxiv_2604_26259.IsUniformlyZStableOn`, `IsUniformlyZStable`: uniform Z-stability.
* `Papers.arxiv_2604_26259.IsWellBehaved`: well-behaved maps sending points outside `~f⁻¹(0)`
  to elements of strictly positive norm.
* `Papers.arxiv_2604_26259.IsLocated`: subsets `S` for which `inf { dist x z | z ∈ S }` exists
  for every `x`.
* `Papers.arxiv_2604_26259.IsNormable`, `opNormOfLinear`: normability and operator norm of a
  linear map `T : X →ₗ[𝕜] Y`.
* `Papers.arxiv_2604_26259.hasInfNormPreimageLower`, `hasPosInfNormPreimageLower`,
  `hasInfNormImageOuter`, `hasInfKernelDistOuter`: infimum existence predicates for the sets
  `δ_r` appearing in the paper.

## Source correspondence

* `metricComplement`, `IsZStableAt`, `IsZStableOn`, `IsUniformlyZStableOn`, `IsWellBehaved`:
  opening definitions and footnotes (`close_to_the_kernel_010526.tex`, lines 90–129).
* `IsLocated`: footnote on `apr17p1` (`close_to_the_kernel_010526.tex`, lines 135–141).
* `IsNormable`, `opNormOfLinear`, `hasInfNormPreimageLower`: `apr20p1` and footnote
  (`close_to_the_kernel_010526.tex`, lines 207–225).
* `hasInfNormImageOuter`: `apr21p1` (`close_to_the_kernel_010526.tex`, lines 384–393).
* `hasInfKernelDistOuter`: `apr21c1` (`close_to_the_kernel_010526.tex`, lines 490–495).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for statement discrepancies in
`apr20p1` and `apr21p1`.
-/

namespace Papers.arxiv_2604_26259

@[expose] public section

section MetricDefinitions

variable {X : Type*} {Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]

/-- The metric complement `~S` of a subset `S ⊆ X`, consisting of all points `x ∈ X` having
strictly positive distance to every point of `S`. -/
def metricComplement (S : Set X) : Set X :=
  { x : X | ∀ s ∈ S, 0 < dist x s }

/-- Unfolding lemma for `metricComplement`. -/
theorem metricComplement_def (S : Set X) :
    metricComplement S = { x : X | ∀ s ∈ S, 0 < dist x s } :=
  rfl

/-- Membership characterization for `metricComplement`. -/
@[simp]
theorem mem_metricComplement_iff {S : Set X} {x : X} :
    x ∈ metricComplement S ↔ ∀ s ∈ S, 0 < dist x s :=
  Iff.rfl

/-- A mapping `f : X → Y` from a metric space to a normed space is *Z-stable at `x ∈ X`* if for
every `ε > 0` there exists `δ > 0` such that `‖f x‖ < δ` implies `dist x z < ε` for some
`z ∈ f ⁻¹' {0}`. -/
def IsZStableAt (f : X → Y) (x : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ‖f x‖ < δ → ∃ z ∈ f ⁻¹' {0}, dist x z < ε

/-- Unfolding lemma for `IsZStableAt`. -/
theorem isZStableAt_def (f : X → Y) (x : X) :
    IsZStableAt f x ↔ ∀ ε > 0, ∃ δ > 0, ‖f x‖ < δ → ∃ z ∈ f ⁻¹' {0}, dist x z < ε :=
  Iff.rfl

/-- A mapping `f : X → Y` is *Z-stable on `S ⊆ X`* if it is Z-stable at each point of `S`. -/
def IsZStableOn (f : X → Y) (S : Set X) : Prop :=
  ∀ x ∈ S, IsZStableAt f x

/-- Unfolding lemma for `IsZStableOn`. -/
theorem isZStableOn_def (f : X → Y) (S : Set X) :
    IsZStableOn f S ↔ ∀ x ∈ S, IsZStableAt f x :=
  Iff.rfl

/-- A mapping `f : X → Y` is *Z-stable* if it is Z-stable at every point of `X`. -/
def IsZStable (f : X → Y) : Prop :=
  ∀ x : X, IsZStableAt f x

/-- Unfolding lemma for `IsZStable`. -/
theorem isZStable_def (f : X → Y) :
    IsZStable f ↔ ∀ x : X, IsZStableAt f x :=
  Iff.rfl

/-- Equivalence between `IsZStable` and `IsZStableOn _ Set.univ`. -/
@[simp]
theorem isZStable_iff_isZStableOn_univ (f : X → Y) :
    IsZStable f ↔ IsZStableOn f Set.univ := by
  simp [IsZStable, IsZStableOn]

/-- A mapping `f : X → Y` is *uniformly Z-stable on `S ⊆ X`* if for every `ε > 0` there exists
`δ > 0` such that for all `x ∈ S`, `‖f x‖ < δ` implies `dist x z < ε` for some
`z ∈ f ⁻¹' {0}`. -/
def IsUniformlyZStableOn (f : X → Y) (S : Set X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ S, ‖f x‖ < δ → ∃ z ∈ f ⁻¹' {0}, dist x z < ε

/-- Unfolding lemma for `IsUniformlyZStableOn`. -/
theorem isUniformlyZStableOn_def (f : X → Y) (S : Set X) :
    IsUniformlyZStableOn f S ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x ∈ S, ‖f x‖ < δ → ∃ z ∈ f ⁻¹' {0}, dist x z < ε :=
  Iff.rfl

/-- A mapping `f : X → Y` is *uniformly Z-stable* if it is uniformly Z-stable on all of `X`. -/
def IsUniformlyZStable (f : X → Y) : Prop :=
  IsUniformlyZStableOn f Set.univ

/-- Unfolding lemma for `IsUniformlyZStable`. -/
theorem isUniformlyZStable_def (f : X → Y) :
    IsUniformlyZStable f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : X, ‖f x‖ < δ → ∃ z ∈ f ⁻¹' {0}, dist x z < ε := by
  simp [IsUniformlyZStable, IsUniformlyZStableOn]

/-- Uniform Z-stability on `S` implies pointwise Z-stability on `S`. -/
theorem IsUniformlyZStableOn.isZStableOn {f : X → Y} {S : Set X}
    (hf : IsUniformlyZStableOn f S) : IsZStableOn f S := by
  intro x hx ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  exact ⟨δ, hδ, h x hx⟩

/-- Global uniform Z-stability implies global pointwise Z-stability. -/
theorem IsUniformlyZStable.isZStable {f : X → Y} (hf : IsUniformlyZStable f) :
    IsZStable f := by
  rw [isZStable_iff_isZStableOn_univ]
  exact hf.isZStableOn

/-- A mapping `f : X → Y` is *well behaved* if `0 < ‖f x‖` whenever
`x ∈ metricComplement (f ⁻¹' {0})`. -/
def IsWellBehaved (f : X → Y) : Prop :=
  ∀ x : X, x ∈ metricComplement (f ⁻¹' {0}) → 0 < ‖f x‖

/-- Unfolding lemma for `IsWellBehaved`. -/
theorem isWellBehaved_def (f : X → Y) :
    IsWellBehaved f ↔ ∀ x : X, x ∈ metricComplement (f ⁻¹' {0}) → 0 < ‖f x‖ :=
  Iff.rfl

/-- A subset `S ⊆ X` of a metric space is *located* if for every `x ∈ X`, the infimum
`inf { dist x z | z ∈ S }` exists in `ℝ`. -/
def IsLocated (S : Set X) : Prop :=
  ∀ x : X, ∃ d : ℝ, IsGLB (dist x '' S) d

/-- Unfolding lemma for `IsLocated`. -/
theorem isLocated_def (S : Set X) :
    IsLocated S ↔ ∀ x : X, ∃ d : ℝ, IsGLB (dist x '' S) d :=
  Iff.rfl

/-- Every located subset of a metric space is nonempty (inhabited), since the empty set has no
greatest lower bound in `ℝ`. -/
theorem IsLocated.nonempty [Nonempty X] {S : Set X} (hS : IsLocated S) : S.Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨d, hd⟩ := hS x₀
  have h1 : d + 1 ∈ lowerBounds (dist x₀ '' S) := by
    simp [hempty]
  have hle : d + 1 ≤ d := hd.2 h1
  linarith

/-- If `S` is located, then for every `x ∈ X`, `Metric.infDist x S` is the greatest lower bound of
`dist x '' S`. -/
theorem IsLocated.isGLB_infDist {S : Set X} (hS : IsLocated S) (x : X) :
    IsGLB (dist x '' S) (Metric.infDist x S) := by
  obtain ⟨d, hd⟩ := hS x
  have hne : (dist x '' S).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h1 : d + 1 ∈ lowerBounds (dist x '' S) := by
      simp [hempty]
    linarith [hd.2 h1]
  have heq : Metric.infDist x S = d := by
    rw [Metric.infDist_eq_iInf]
    have hrange : Set.range (fun y : S ↦ dist x y) = dist x '' S := (Set.image_eq_range _ _).symm
    have hci : (⨅ y : S, dist x y) = sInf (dist x '' S) := by
      rw [iInf, hrange]
    rw [hci]
    exact hd.csInf_eq hne
  rwa [heq]

/-- Every nonempty subset of a metric space is located in classical `ℝ`. -/
theorem isLocated_of_nonempty {S : Set X} (hS : S.Nonempty) : IsLocated S := by
  intro x
  refine ⟨sInf (dist x '' S), isGLB_csInf (hS.image _) ⟨0, ?_⟩⟩
  rintro _ ⟨y, _, rfl⟩
  exact dist_nonneg

end MetricDefinitions

section NormedLinearDefinitions

variable {𝕜 : Type*} {X : Type*} {Y : Type*}
  [NormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The set `{ ‖T x‖ | x ∈ X, ‖x‖ ≤ 1 }` whose supremum defines the operator norm of a linear
mapping `T : X →ₗ[𝕜] Y`. -/
def unitBallImageNorms (T : X →ₗ[𝕜] Y) : Set ℝ :=
  { r : ℝ | ∃ x : X, ‖x‖ ≤ 1 ∧ ‖T x‖ = r }

/-- Unfolding lemma for `unitBallImageNorms`. -/
theorem unitBallImageNorms_def (T : X →ₗ[𝕜] Y) :
    unitBallImageNorms T = { r : ℝ | ∃ x : X, ‖x‖ ≤ 1 ∧ ‖T x‖ = r } :=
  rfl

/-- Membership characterization for `unitBallImageNorms`. -/
@[simp]
theorem mem_unitBallImageNorms_iff {T : X →ₗ[𝕜] Y} {r : ℝ} :
    r ∈ unitBallImageNorms T ↔ ∃ x : X, ‖x‖ ≤ 1 ∧ ‖T x‖ = r :=
  Iff.rfl

/-- `unitBallImageNorms T` is always nonempty since `0` has norm `0 ≤ 1`. -/
theorem unitBallImageNorms_nonempty (T : X →ₗ[𝕜] Y) : (unitBallImageNorms T).Nonempty :=
  ⟨0, 0, by simp, by simp⟩

/-- A linear mapping `T : X →ₗ[𝕜] Y` between normed spaces is *normable* if the supremum
`sup { ‖T x‖ | x ∈ X, ‖x‖ ≤ 1 }` exists in `ℝ`. -/
def IsNormable (T : X →ₗ[𝕜] Y) : Prop :=
  ∃ M : ℝ, IsLUB (unitBallImageNorms T) M

/-- Unfolding lemma for `IsNormable`. -/
theorem isNormable_def (T : X →ₗ[𝕜] Y) :
    IsNormable T ↔ ∃ M : ℝ, IsLUB (unitBallImageNorms T) M :=
  Iff.rfl

/-- The operator norm `‖T‖ = sup { ‖T x‖ | x ∈ X, ‖x‖ ≤ 1 }` of a linear mapping `T : X →ₗ[𝕜] Y`. -/
noncomputable def opNormOfLinear (T : X →ₗ[𝕜] Y) : ℝ :=
  sSup (unitBallImageNorms T)

/-- Unfolding lemma for `opNormOfLinear`. -/
theorem opNormOfLinear_def (T : X →ₗ[𝕜] Y) :
    opNormOfLinear T = sSup (unitBallImageNorms T) :=
  rfl

/-- If `T` is normable, then `opNormOfLinear T` is the least upper bound of
`unitBallImageNorms T`. -/
theorem IsNormable.isLUB_opNormOfLinear {T : X →ₗ[𝕜] Y} (hT : IsNormable T) :
    IsLUB (unitBallImageNorms T) (opNormOfLinear T) := by
  obtain ⟨M, hM⟩ := hT
  have heq : opNormOfLinear T = M := hM.csSup_eq (unitBallImageNorms_nonempty T)
  rwa [heq]

/-- The operator norm of a normable linear map is nonnegative. -/
theorem IsNormable.opNormOfLinear_nonneg {T : X →ₗ[𝕜] Y} (hT : IsNormable T) :
    0 ≤ opNormOfLinear T := by
  have h0 : (0 : ℝ) ∈ unitBallImageNorms T := ⟨0, by simp, by simp⟩
  exact hT.isLUB_opNormOfLinear.1 h0

/-- For a normable linear map `T`, `‖T x‖ ≤ opNormOfLinear T` whenever `‖x‖ ≤ 1`. -/
theorem IsNormable.le_opNormOfLinear {T : X →ₗ[𝕜] Y} (hT : IsNormable T)
    {x : X} (hx : ‖x‖ ≤ 1) : ‖T x‖ ≤ opNormOfLinear T :=
  hT.isLUB_opNormOfLinear.1 ⟨x, hx, rfl⟩

/-- If `M` is an upper bound for `‖T x‖` on the closed unit ball, then `opNormOfLinear T ≤ M`. -/
theorem IsNormable.opNormOfLinear_le {T : X →ₗ[𝕜] Y} (hT : IsNormable T) {M : ℝ}
    (hM : ∀ x : X, ‖x‖ ≤ 1 → ‖T x‖ ≤ M) : opNormOfLinear T ≤ M := by
  refine hT.isLUB_opNormOfLinear.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hM x hx

end NormedLinearDefinitions

section RCLikeNormedLinear

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} {Y : Type*}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- For a normable linear map `T` over an `RCLike` field, `‖T x‖ ≤ opNormOfLinear T * ‖x‖`
for all `x ∈ X`. -/
theorem IsNormable.norm_apply_le {T : X →ₗ[𝕜] Y} (hT : IsNormable T) (x : X) :
    ‖T x‖ ≤ opNormOfLinear T * ‖x‖ := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set c : 𝕜 := (‖x‖ : 𝕜)⁻¹
    have hc_norm : ‖c‖ = ‖x‖⁻¹ := by
      simp [c]
    have hunit : ‖c • x‖ ≤ 1 := by
      rw [norm_smul, hc_norm, inv_mul_cancel₀ hpos.ne']
    have h1 : ‖T (c • x)‖ ≤ opNormOfLinear T := hT.le_opNormOfLinear hunit
    rw [map_smul, norm_smul, hc_norm, inv_mul_le_iff₀ hpos] at h1
    linarith

/-- Every normable linear map over an `RCLike` field is a bounded linear map. -/
theorem IsNormable.isBoundedLinearMap {T : X →ₗ[𝕜] Y} (hT : IsNormable T) :
    IsBoundedLinearMap 𝕜 T := by
  refine ⟨⟨T.map_add, T.map_smul⟩, opNormOfLinear T + 1, by linarith [hT.opNormOfLinear_nonneg], ?_⟩
  intro x
  have h1 := hT.norm_apply_le x
  have h2 : opNormOfLinear T * ‖x‖ ≤ (opNormOfLinear T + 1) * ‖x‖ := by
    nlinarith [norm_nonneg x]
  exact h1.trans h2

/-- Every bounded linear map over an `RCLike` field is normable, with `opNormOfLinear` equal to
`‖f‖`. -/
theorem isNormable_of_continuousLinearMap (f : X →L[𝕜] Y) :
    IsNormable f.toLinearMap ∧ opNormOfLinear f.toLinearMap = ‖f‖ := by
  have hlub : IsLUB (unitBallImageNorms f.toLinearMap) ‖f‖ := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      calc
        ‖f x‖ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
        _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg f)
        _ = ‖f‖ := mul_one _
    · intro M hM
      have hM0 : 0 ≤ M := by
        have h0 : (0 : ℝ) ∈ unitBallImageNorms f.toLinearMap := ⟨0, by simp, by simp⟩
        exact hM h0
      refine ContinuousLinearMap.opNorm_le_bound f hM0 ?_
      intro x
      by_cases hx0 : x = 0
      · subst hx0
        simp
      · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        set c : 𝕜 := (‖x‖ : 𝕜)⁻¹
        have hc_norm : ‖c‖ = ‖x‖⁻¹ := by
          simp [c]
        have hunit : ‖c • x‖ ≤ 1 := by
          rw [norm_smul, hc_norm, inv_mul_cancel₀ hpos.ne']
        have h1 : ‖f (c • x)‖ ≤ M := hM ⟨c • x, hunit, rfl⟩
        rw [map_smul, norm_smul, hc_norm, inv_mul_le_iff₀ hpos] at h1
        linarith
  refine ⟨⟨‖f‖, hlub⟩, ?_⟩
  rw [opNormOfLinear_def]
  exact hlub.csSup_eq (unitBallImageNorms_nonempty f.toLinearMap)

end RCLikeNormedLinear

section InfimumSets

variable {𝕜 : Type*} {X : Type*} {Y : Type*}
  [NormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The set `{ ‖x‖ | x ∈ X, r ≤ ‖T x‖ }` whose infimum defines `δ_r` in Proposition `apr20p1`. -/
def normPreimageLowerSet (T : X →ₗ[𝕜] Y) (r : ℝ) : Set ℝ :=
  { s : ℝ | ∃ x : X, r ≤ ‖T x‖ ∧ ‖x‖ = s }

/-- Unfolding lemma for `normPreimageLowerSet`. -/
theorem normPreimageLowerSet_def (T : X →ₗ[𝕜] Y) (r : ℝ) :
    normPreimageLowerSet T r = { s : ℝ | ∃ x : X, r ≤ ‖T x‖ ∧ ‖x‖ = s } :=
  rfl

/-- Membership characterization for `normPreimageLowerSet`. -/
@[simp]
theorem mem_normPreimageLowerSet_iff {T : X →ₗ[𝕜] Y} {r s : ℝ} :
    s ∈ normPreimageLowerSet T r ↔ ∃ x : X, r ≤ ‖T x‖ ∧ ‖x‖ = s :=
  Iff.rfl

/-- `hasInfNormPreimageLower T r` asserts that `δ_r = inf { ‖x‖ | x ∈ X, r ≤ ‖T x‖ }` exists. -/
def hasInfNormPreimageLower (T : X →ₗ[𝕜] Y) (r : ℝ) : Prop :=
  ∃ d : ℝ, IsGLB (normPreimageLowerSet T r) d

/-- `hasPosInfNormPreimageLower T r` asserts that `δ_r = inf { ‖x‖ | x ∈ X, r ≤ ‖T x‖ }` exists
and is strictly positive. -/
def hasPosInfNormPreimageLower (T : X →ₗ[𝕜] Y) (r : ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ IsGLB (normPreimageLowerSet T r) d

/-- The set `C_r = { ‖T x‖ | x ∈ X, r ≤ ‖x‖ }` in Proposition `apr21p1`. -/
def normImageOuterSet (T : X →ₗ[𝕜] Y) (r : ℝ) : Set ℝ :=
  { s : ℝ | ∃ x : X, r ≤ ‖x‖ ∧ ‖T x‖ = s }

/-- Unfolding lemma for `normImageOuterSet`. -/
theorem normImageOuterSet_def (T : X →ₗ[𝕜] Y) (r : ℝ) :
    normImageOuterSet T r = { s : ℝ | ∃ x : X, r ≤ ‖x‖ ∧ ‖T x‖ = s } :=
  rfl

/-- Membership characterization for `normImageOuterSet`. -/
@[simp]
theorem mem_normImageOuterSet_iff {T : X →ₗ[𝕜] Y} {r s : ℝ} :
    s ∈ normImageOuterSet T r ↔ ∃ x : X, r ≤ ‖x‖ ∧ ‖T x‖ = s :=
  Iff.rfl

/-- `hasInfNormImageOuter T r` asserts that `δ_r = inf C_r` exists. -/
def hasInfNormImageOuter (T : X →ₗ[𝕜] Y) (r : ℝ) : Prop :=
  ∃ d : ℝ, IsGLB (normImageOuterSet T r) d

/-- The set `{ ‖T x‖ | x ∈ X, r ≤ dist(x, ker T) }` in Theorem `apr21c1`. -/
def kernelDistOuterSet (T : X →ₗ[𝕜] Y) (r : ℝ) : Set ℝ :=
  { s : ℝ | ∃ x : X, r ≤ Metric.infDist x (LinearMap.ker T : Set X) ∧ ‖T x‖ = s }

/-- Unfolding lemma for `kernelDistOuterSet`. -/
theorem kernelDistOuterSet_def (T : X →ₗ[𝕜] Y) (r : ℝ) :
    kernelDistOuterSet T r =
      { s : ℝ | ∃ x : X, r ≤ Metric.infDist x (LinearMap.ker T : Set X) ∧ ‖T x‖ = s } :=
  rfl

/-- Membership characterization for `kernelDistOuterSet`. -/
@[simp]
theorem mem_kernelDistOuterSet_iff {T : X →ₗ[𝕜] Y} {r s : ℝ} :
    s ∈ kernelDistOuterSet T r ↔
      ∃ x : X, r ≤ Metric.infDist x (LinearMap.ker T : Set X) ∧ ‖T x‖ = s :=
  Iff.rfl

/-- `hasInfKernelDistOuter T r` asserts that `δ_r = inf { ‖T x‖ | r ≤ dist(x, ker T) }` exists. -/
def hasInfKernelDistOuter (T : X →ₗ[𝕜] Y) (r : ℝ) : Prop :=
  ∃ d : ℝ, IsGLB (kernelDistOuterSet T r) d

end InfimumSets

end

end Papers.arxiv_2604_26259
