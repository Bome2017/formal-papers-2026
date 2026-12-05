module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykhailo Koreshkov, Maryna Nesterenko,
   "Interactive Torus Parametrization of the One-Dimensional Fibonacci Quasicrystal",
   arXiv:2609.33863, https://arxiv.org/abs/2609.33863. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Sequences

/-!
# Delone Sets, Local Topology, and Local Hull

Formalization of Delone sets, finite local complexity, repetitivity, local indistinguishability,
the local topology on `(r, R)`-Delone sets, compactness and continuous translation action on the
local hull, the patch-occurrence and LI-class characterizations of the local hull, and the local
hull of the standard integer lattice `ℤ^d` in `EuclideanSpace ℝ (Fin d)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsUniformlyDiscrete`, `IsRelativelyDense`, `IsDeloneWith`, `IsDeloneSet`,
  `isDeloneSet_iff_strict`, `isDeloneWith_iff_sInf`, `isDeloneSet_iff_sInf`.
- `patch`, `LocallyIndistinguishable`, `equivalence_locallyIndistinguishable`,
  `HasFiniteLocalComplexity`, `IsRepetitive`.
- `localClose`, `localNbhd`, `localClose_refl`, `localClose_symm`, `localClose_mono`,
  `localClose_triangle`.
- `DeloneSpace`, `deloneEmbed`, `nhds_hasBasis_localClose`, `continuous_vadd_deloneSpace`.
- `localHull`, `isCompact_localHull`, `vadd_mem_localHull`, `mem_localHull_iff_patches_occur`,
  `mem_localHull_iff_locallyIndistinguishable`, `intGridSet`, `isDeloneWith_intGridSet`,
  `intGridDelone`, `localHull_intGridDelone`.

## Source correspondence

- `main.tex`, Section 1 (`sec:intro`, lines 156, 174–180):
  `IsUniformlyDiscrete`, `IsRelativelyDense`, `IsDeloneWith`, `IsDeloneSet`,
  `isDeloneSet_iff_strict`.
- `main.tex`, Section 3 (`sec:hull`, lines 270–319):
  `isDeloneWith_iff_sInf`, `isDeloneSet_iff_sInf`, `patch`, `LocallyIndistinguishable`,
  `equivalence_locallyIndistinguishable`, `HasFiniteLocalComplexity`, `IsRepetitive`, `localClose`,
  `localNbhd`, `DeloneSpace`, `nhds_hasBasis_localClose`, `localHull`, `isCompact_localHull`,
  `vadd_mem_localHull`, `mem_localHull_iff_patches_occur`,
  `mem_localHull_iff_locallyIndistinguishable`, `localHull_intGridDelone`.

## Formalization Notes

- `main.tex` lines 286–294 describe `{U_{R,\varepsilon}(A)}` as a base of open sets; mathematically
  they form a fundamental neighborhood basis `(𝓝 A).HasBasis` (`nhds_hasBasis_localClose`).
- `main.tex` line 314 asserts LI-class equality without explicitly stating repetitivity
  (`IsRepetitive`), which is included in `mem_localHull_iff_locallyIndistinguishable`.
-/

@[expose] public section

open Metric Set Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2609_33863

section DeloneSets

variable {d : ℕ} {r R : ℝ} {Λ : Set (EuclideanSpace ℝ (Fin d))}

/-- `r`-uniform discreteness: `0 < r` and distinct points of `Λ` are at distance `≥ r`. -/
def IsUniformlyDiscrete (r : ℝ) (Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 < r ∧ ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → r ≤ dist x y

lemma isUniformlyDiscrete_def (r : ℝ) (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsUniformlyDiscrete r Λ = (0 < r ∧ ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → r ≤ dist x y) := rfl

@[simp] theorem isUniformlyDiscrete_iff :
    IsUniformlyDiscrete r Λ ↔ 0 < r ∧ ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → r ≤ dist x y := Iff.rfl

/-- `R`-relative density: `0 < R` and every point lies within distance `R` of `Λ`. -/
def IsRelativelyDense (R : ℝ) (Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 < R ∧ ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ Λ, dist x y ≤ R

lemma isRelativelyDense_def (R : ℝ) (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsRelativelyDense R Λ = (0 < R ∧ ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ Λ, dist x y ≤ R) :=
  rfl

@[simp] theorem isRelativelyDense_iff :
    IsRelativelyDense R Λ ↔ 0 < R ∧ ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ Λ, dist x y ≤ R :=
  Iff.rfl

/-- `(r, R)`-Delone set: `r`-uniformly discrete and `R`-relatively dense. -/
def IsDeloneWith (r R : ℝ) (Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsUniformlyDiscrete r Λ ∧ IsRelativelyDense R Λ

lemma isDeloneWith_def (r R : ℝ) (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsDeloneWith r R Λ = (IsUniformlyDiscrete r Λ ∧ IsRelativelyDense R Λ) := rfl

@[simp] theorem isDeloneWith_iff :
    IsDeloneWith r R Λ ↔ IsUniformlyDiscrete r Λ ∧ IsRelativelyDense R Λ := Iff.rfl

/-- Delone set: `(r, R)`-Delone for some `r, R > 0`. -/
def IsDeloneSet (Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop := ∃ r R : ℝ, IsDeloneWith r R Λ

lemma isDeloneSet_def (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsDeloneSet Λ = (∃ r R : ℝ, IsDeloneWith r R Λ) := rfl

@[simp] theorem isDeloneSet_iff : IsDeloneSet Λ ↔ ∃ r R : ℝ, IsDeloneWith r R Λ := Iff.rfl

theorem IsRelativelyDense.nonempty (hΛ : IsRelativelyDense R Λ) : Λ.Nonempty :=
  let ⟨y, hy, _⟩ := hΛ.2 0; ⟨y, hy⟩

theorem IsDeloneWith.nonempty (hΛ : IsDeloneWith r R Λ) : Λ.Nonempty := hΛ.2.nonempty
theorem IsDeloneWith.pos_left (hΛ : IsDeloneWith r R Λ) : 0 < r := hΛ.1.1
theorem IsDeloneWith.pos_right (hΛ : IsDeloneWith r R Λ) : 0 < R := hΛ.2.1

/-- Equivalence between `IsDeloneSet` and the strict-inequality formulation in Section 1. -/
theorem isDeloneSet_iff_strict :
    IsDeloneSet Λ ↔ ∃ r > 0, ∃ R > 0,
      (∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ Λ, dist x y < R) ∧
        (∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → r < dist x y) :=
  ⟨fun ⟨r, R, ⟨hr, hsep⟩, ⟨hR, hcov⟩⟩ ↦ ⟨r / 2, half_pos hr, R + 1, by linarith,
      fun x ↦ let ⟨y, hy, hxy⟩ := hcov x; ⟨y, hy, hxy.trans_lt (lt_add_one R)⟩,
      fun x hx y hy hne ↦ (half_lt_self hr).trans_le (hsep x hx y hy hne)⟩,
   fun ⟨r, hr, R, hR, hcov, hsep⟩ ↦ ⟨r, R, ⟨hr, fun x hx y hy hne ↦ (hsep x hx y hy hne).le⟩,
      ⟨hR, fun x ↦ let ⟨y, hy, hxy⟩ := hcov x; ⟨y, hy, hxy.le⟩⟩⟩⟩

/-- An `r`-uniformly discrete set meets every closed ball in finitely many points. -/
theorem IsUniformlyDiscrete.finite_inter_closedBall (hΛ : IsUniformlyDiscrete r Λ)
    (x : EuclideanSpace ℝ (Fin d)) (R₀ : ℝ) : (Λ ∩ Metric.closedBall x R₀).Finite := by
  obtain ⟨t, ht⟩ := (isCompact_closedBall x R₀).elim_finite_subcover
    (fun y ↦ Metric.ball y (r / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self (half_pos hΛ.1)⟩)
  have hsub : Λ ∩ Metric.closedBall x R₀ ⊆ ⋃ y ∈ t, Λ ∩ Metric.ball y (r / 2) :=
    fun z ⟨hzΛ, hzC⟩ ↦ let ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.mp (ht hzC)
      Set.mem_iUnion₂.mpr ⟨y, hy, hzΛ, hzy⟩
  refine (t.finite_toSet.biUnion (t := fun y ↦ Λ ∩ Metric.ball y (r / 2)) fun y _ ↦
      Set.Subsingleton.finite fun a ⟨haΛ, haB⟩ b ⟨hbΛ, hbB⟩ ↦ by
        by_contra hne
        linarith [hΛ.2 a haΛ b hbΛ hne, dist_triangle a y b,
          Metric.mem_ball.mp haB, Metric.mem_ball'.mp hbB]).subset hsub

/-- An `r`-uniformly discrete set meets every open ball in finitely many points. -/
theorem IsUniformlyDiscrete.finite_inter_ball (hΛ : IsUniformlyDiscrete r Λ)
    (x : EuclideanSpace ℝ (Fin d)) (R₀ : ℝ) : (Λ ∩ Metric.ball x R₀).Finite :=
  (hΛ.finite_inter_closedBall x R₀).subset (inter_subset_inter_right _ ball_subset_closedBall)

/-- Every `r`-uniformly discrete set in Euclidean space is closed. -/
theorem IsUniformlyDiscrete.isClosed (hΛ : IsUniformlyDiscrete r Λ) : IsClosed Λ := by
  rw [← closure_eq_iff_isClosed]
  refine Subset.antisymm (fun x hx ↦ ?_) subset_closure
  obtain ⟨y₀, hy₀, _⟩ := Metric.mem_closure_iff.mp hx (r / 2) (half_pos hΛ.1)
  by_cases heq : x = y₀
  · exact heq ▸ hy₀
  · obtain ⟨y₁, hy₁, hxy₁⟩ := Metric.mem_closure_iff.mp hx
      (min (r / 2) (dist x y₀)) (lt_min (half_pos hΛ.1) (dist_pos.mpr heq))
    have hne : y₁ ≠ y₀ := fun h ↦ by subst h; exact (lt_min_iff.mp hxy₁).2.false
    linarith [hΛ.2 y₀ hy₀ y₁ hy₁ hne.symm, dist_triangle y₀ x y₁, dist_comm x y₀,
      (lt_min_iff.mp hxy₁).1]

/-- Every `r`-uniformly discrete set in Euclidean space is topologically discrete. -/
theorem IsUniformlyDiscrete.isDiscrete (hΛ : IsUniformlyDiscrete r Λ) : IsDiscrete Λ := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  refine fun y hy ↦ ⟨Metric.ball y r, Metric.isOpen_ball, ?_⟩
  ext z; simp only [mem_inter_iff, Metric.mem_ball, mem_singleton_iff]
  refine ⟨fun ⟨hzy, hzΛ⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨mem_ball_self hΛ.1, hy⟩⟩
  by_contra hne; exact (hΛ.2 z hzΛ y hy hne).not_gt hzy

private lemma exists_min_dist_ball (hud : IsUniformlyDiscrete r Λ) (hΛne : Λ.Nonempty)
    {x : EuclideanSpace ℝ (Fin d)} {M : ℝ} (hex : ∃ y₀ ∈ Λ, dist x y₀ < M) :
    ∃ y ∈ Λ, dist x y = Metric.infDist x Λ := by
  classical
  obtain ⟨y₀, hy₀, hy₀lt⟩ := hex
  have hfin := hud.finite_inter_closedBall x M
  obtain ⟨y, hy, hymin⟩ := hfin.toFinset.exists_min_image (dist x ·)
    ⟨y₀, hfin.mem_toFinset.mpr ⟨hy₀, Metric.mem_closedBall'.mpr hy₀lt.le⟩⟩
  have hyΛ : y ∈ Λ := (hfin.mem_toFinset.mp hy).1
  refine ⟨y, hyΛ, le_antisymm ?_ (Metric.infDist_le_dist_of_mem hyΛ)⟩
  refine (Metric.le_infDist hΛne).mpr fun z hz ↦ ?_
  by_cases hzB : z ∈ Metric.closedBall x M
  · exact hymin z (hfin.mem_toFinset.mpr ⟨hz, hzB⟩)
  · rw [Metric.mem_closedBall, dist_comm, not_le] at hzB
    exact (hymin y₀ (hfin.mem_toFinset.mpr ⟨hy₀,
      Metric.mem_closedBall'.mpr hy₀lt.le⟩)).trans (hy₀lt.trans hzB).le

/-- Equivalence with the infimum/supremum formulation in Section 3 for `[NeZero d]`. -/
theorem isDeloneWith_iff_sInf [NeZero d] :
    IsDeloneWith r R Λ ↔ 0 < r ∧ 0 < R ∧
      r ≤ sInf {t : ℝ | ∃ x ∈ Λ, ∃ y ∈ Λ, x ≠ y ∧ t = dist x y} ∧
        ∀ x : EuclideanSpace ℝ (Fin d), sInf ((dist x ·) '' Λ) ≤ R := by
  let S : Set ℝ := {t : ℝ | ∃ x ∈ Λ, ∃ y ∈ Λ, x ≠ y ∧ t = dist x y}
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨_, -, _, -, -, rfl⟩; exact dist_nonneg⟩
  constructor
  · rintro ⟨⟨hr, hsep⟩, ⟨hR, hcov⟩⟩
    refine ⟨hr, hR, ?_, fun x ↦ ?_⟩
    · obtain ⟨y₀, hy₀, _⟩ := hcov 0
      let i₀ : Fin d := ⟨0, NeZero.pos d⟩
      let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
      have he : ‖e‖ = 1 := by simp [e]
      obtain ⟨y₁, hy₁, hy₁d⟩ := hcov (y₀ + (2 * R + 1) • e)
      have hne : y₀ ≠ y₁ := fun h ↦ by
        have h1 : dist y₀ (y₀ + (2 * R + 1) • e) = 2 * R + 1 := by
          rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg (by linarith), he, mul_one]
        have hle : dist (y₀ + (2 * R + 1) • e) y₀ ≤ R := by simpa [h] using hy₁d
        rw [dist_comm, h1] at hle; linarith
      exact le_csInf ⟨dist y₀ y₁, ⟨y₀, hy₀, y₁, hy₁, hne, rfl⟩⟩
        (by rintro _ ⟨x, hx, y, hy, hxy, rfl⟩; exact hsep x hx y hy hxy)
    · obtain ⟨y, hy, hxy⟩ := hcov x
      exact (csInf_le (s := (dist x ·) '' Λ) ⟨0, by rintro _ ⟨_, -, rfl⟩; exact dist_nonneg⟩
        ⟨y, hy, rfl⟩).trans hxy
  · rintro ⟨hr, hR, hinf, hsup⟩
    change r ≤ sInf S at hinf
    have hSne : S.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp, Real.sInf_empty] at hinf; linarith
    have hud : IsUniformlyDiscrete r Λ :=
      ⟨hr, fun x hx y hy hne ↦ hinf.trans (csInf_le hS_bdd ⟨x, hx, y, hy, hne, rfl⟩)⟩
    obtain ⟨_, u, hu, _, -, -, -⟩ := hSne
    have hΛne : Λ.Nonempty := ⟨u, hu⟩
    refine ⟨hud, hR, fun x ↦ ?_⟩
    have hex : ∃ y₀ ∈ Λ, dist x y₀ < R + 1 := by
      by_contra hno; push Not at hno
      have := le_csInf (hΛne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hno y hy)
      linarith [hsup x]
    obtain ⟨y, hy, hyd⟩ := exists_min_dist_ball hud hΛne hex
    refine ⟨y, hy, hyd.symm ▸ ?_⟩
    exact ((Metric.infDist_eq_iInf (x := x) (s := Λ)) ▸ by simpa [sInf_image'] using hsup x)

/-- Existential equivalence with the infimum/supremum formulation for `[NeZero d]`. -/
theorem isDeloneSet_iff_sInf [NeZero d] :
    IsDeloneSet Λ ↔ ∃ r > 0, ∃ R > 0,
      r ≤ sInf {t : ℝ | ∃ x ∈ Λ, ∃ y ∈ Λ, x ≠ y ∧ t = dist x y} ∧
        ∀ x : EuclideanSpace ℝ (Fin d), sInf ((dist x ·) '' Λ) ≤ R := by
  simp only [IsDeloneSet, isDeloneWith_iff_sInf]
  exact ⟨fun ⟨r, R, h⟩ ↦ ⟨r, h.1, R, h.2⟩, fun ⟨r, hr, R, hR⟩ ↦ ⟨r, R, hr, hR⟩⟩

theorem IsUniformlyDiscrete.vadd (hΛ : IsUniformlyDiscrete r Λ) (t : EuclideanSpace ℝ (Fin d)) :
    IsUniformlyDiscrete r (t +ᵥ Λ) := by
  refine ⟨hΛ.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  dsimp only; rw [vadd_eq_add, vadd_eq_add, dist_add_left]
  exact hΛ.2 x hx y hy fun h ↦ hne (by subst h; rfl)

theorem IsRelativelyDense.vadd (hΛ : IsRelativelyDense R Λ) (t : EuclideanSpace ℝ (Fin d)) :
    IsRelativelyDense R (t +ᵥ Λ) := by
  refine ⟨hΛ.1, fun x ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := hΛ.2 (x - t)
  exact ⟨t +ᵥ y, Set.vadd_mem_vadd_set hy,
    by simpa [vadd_eq_add, dist_eq_norm, sub_add_eq_sub_sub] using hxy⟩

theorem IsDeloneWith.vadd (hΛ : IsDeloneWith r R Λ) (t : EuclideanSpace ℝ (Fin d)) :
    IsDeloneWith r R (t +ᵥ Λ) := ⟨hΛ.1.vadd t, hΛ.2.vadd t⟩

theorem IsDeloneSet.vadd (hΛ : IsDeloneSet Λ) (t : EuclideanSpace ℝ (Fin d)) :
    IsDeloneSet (t +ᵥ Λ) := let ⟨r, R, h⟩ := hΛ; ⟨r, R, h.vadd t⟩

theorem IsDeloneWith.isClosed (hΛ : IsDeloneWith r R Λ) : IsClosed Λ := hΛ.1.isClosed
theorem IsDeloneWith.isDiscrete (hΛ : IsDeloneWith r R Λ) : IsDiscrete Λ := hΛ.1.isDiscrete
theorem IsDeloneWith.finite_inter_ball (hΛ : IsDeloneWith r R Λ)
    (x : EuclideanSpace ℝ (Fin d)) (R₀ : ℝ) : (Λ ∩ Metric.ball x R₀).Finite :=
  hΛ.1.finite_inter_ball x R₀

end DeloneSets

section PatchesAndSymmetry

variable {d : ℕ}

/-- Open-ball patch of radius `r` centered at `x` in `Λ`. -/
noncomputable def patch (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Λ ∩ Metric.ball x r

lemma patch_def (Λ : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    patch Λ x r = Λ ∩ Metric.ball x r := rfl

@[simp] theorem mem_patch_iff {Λ : Set (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    y ∈ patch Λ x r ↔ y ∈ Λ ∧ dist y x < r := Iff.rfl

theorem vadd_patch (t x : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    t +ᵥ patch Λ x r = patch (t +ᵥ Λ) (t + x) r := by
  rw [patch, Set.vadd_set_inter, Metric.vadd_ball, vadd_eq_add, patch]

theorem IsUniformlyDiscrete.finite_patch {r₀ : ℝ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsUniformlyDiscrete r₀ Λ) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (patch Λ x r).Finite := hΛ.finite_inter_ball x r

/-- Local indistinguishability: every patch of `A` occurs in `B` up to shift, and vice versa. -/
def LocallyIndistinguishable (A B : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ x ∈ A, ∀ r > 0, ∃ t : EuclideanSpace ℝ (Fin d), t +ᵥ patch A x r = patch B (t + x) r) ∧
    (∀ y ∈ B, ∀ r > 0, ∃ t : EuclideanSpace ℝ (Fin d), t +ᵥ patch B y r = patch A (t + y) r)

lemma locallyIndistinguishable_def (A B : Set (EuclideanSpace ℝ (Fin d))) :
    LocallyIndistinguishable A B =
      ((∀ x ∈ A, ∀ r > 0, ∃ t : EuclideanSpace ℝ (Fin d), t +ᵥ patch A x r = patch B (t + x) r) ∧
        (∀ y ∈ B, ∀ r > 0, ∃ t : EuclideanSpace ℝ (Fin d), t +ᵥ patch B y r = patch A (t + y) r)) :=
  rfl

theorem locallyIndistinguishable_iff {A B : Set (EuclideanSpace ℝ (Fin d))} :
    LocallyIndistinguishable A B ↔
      (∀ x ∈ A, ∀ r > 0, ∃ t : EuclideanSpace ℝ (Fin d), t +ᵥ patch A x r = patch B (t + x) r) ∧
        (∀ y ∈ B, ∀ r > 0, ∃ t : EuclideanSpace ℝ (Fin d), t +ᵥ patch B y r = patch A (t + y) r) :=
  Iff.rfl

/-- Local indistinguishability is an equivalence relation. -/
theorem equivalence_locallyIndistinguishable :
    Equivalence (LocallyIndistinguishable (d := d)) := by
  refine ⟨fun _ ↦ ⟨fun _ _ _ _ ↦ ⟨0, by simp⟩, fun _ _ _ _ ↦ ⟨0, by simp⟩⟩,
    fun h ↦ ⟨h.2, h.1⟩, fun hAB hBC ↦ ?_⟩
  have step : ∀ {P Q S : Set (EuclideanSpace ℝ (Fin d))},
      (∀ x ∈ P, ∀ r > 0, ∃ t, t +ᵥ patch P x r = patch Q (t + x) r) →
      (∀ y ∈ Q, ∀ r > 0, ∃ t, t +ᵥ patch Q y r = patch S (t + y) r) →
      ∀ x ∈ P, ∀ r > 0, ∃ t, t +ᵥ patch P x r = patch S (t + x) r :=
    fun {P Q S} hPQ hQR x hx r hr ↦ by
      obtain ⟨t₁, ht₁⟩ := hPQ x hx r hr
      have hx_patch : x ∈ patch P x r := ⟨hx, mem_ball_self hr⟩
      have htx_patch := ht₁ ▸ (Set.vadd_mem_vadd_set (a := t₁) hx_patch)
      obtain ⟨t₂, ht₂⟩ := hQR (t₁ + x) htx_patch.1 r hr
      exact ⟨t₂ + t₁, by rw [add_vadd, ht₁, ht₂, add_assoc]⟩
  exact ⟨step hAB.1 hBC.1, step hBC.2 hAB.2⟩

/-- Finite local complexity: for every `r > 0`, `Λ` has finitely many centered `r`-patches. -/
def HasFiniteLocalComplexity (Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ r > 0, Set.Finite {P : Set (EuclideanSpace ℝ (Fin d)) | ∃ x ∈ Λ, P = (-x) +ᵥ patch Λ x r}

lemma hasFiniteLocalComplexity_def (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    HasFiniteLocalComplexity Λ = (∀ r > 0,
      Set.Finite {P : Set (EuclideanSpace ℝ (Fin d)) | ∃ x ∈ Λ, P = (-x) +ᵥ patch Λ x r}) := rfl

@[simp] theorem hasFiniteLocalComplexity_iff {Λ : Set (EuclideanSpace ℝ (Fin d))} :
    HasFiniteLocalComplexity Λ ↔ ∀ r > 0,
      Set.Finite {P : Set (EuclideanSpace ℝ (Fin d)) | ∃ x ∈ Λ, P = (-x) +ᵥ patch Λ x r} :=
  Iff.rfl

/-- Repetitivity: every patch `patch Λ x r` recurs within bounded distance of any point `z`. -/
def IsRepetitive (Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x ∈ Λ, ∀ r > 0, ∃ R_rep > 0, ∀ z : EuclideanSpace ℝ (Fin d),
    ∃ y ∈ Λ ∩ Metric.ball z R_rep, (y - x) +ᵥ patch Λ x r = patch Λ y r

lemma isRepetitive_def (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsRepetitive Λ = (∀ x ∈ Λ, ∀ r > 0, ∃ R_rep > 0, ∀ z : EuclideanSpace ℝ (Fin d),
      ∃ y ∈ Λ ∩ Metric.ball z R_rep, (y - x) +ᵥ patch Λ x r = patch Λ y r) := rfl

@[simp] theorem isRepetitive_iff {Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsRepetitive Λ ↔ ∀ x ∈ Λ, ∀ r > 0, ∃ R_rep > 0, ∀ z : EuclideanSpace ℝ (Fin d),
      ∃ y ∈ Λ ∩ Metric.ball z R_rep, (y - x) +ᵥ patch Λ x r = patch Λ y r := Iff.rfl

end PatchesAndSymmetry

section LocalCloseness

variable {d : ℕ}

/-- `(R, ε)`-closeness: `B ∩ B_R(0) ⊆ A + B_ε(0)` and `A ∩ B_R(0) ⊆ B + B_ε(0)`. -/
def localClose (R ε : ℝ) (A B : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  B ∩ Metric.ball 0 R ⊆ A + Metric.ball 0 ε ∧ A ∩ Metric.ball 0 R ⊆ B + Metric.ball 0 ε

lemma localClose_def (R ε : ℝ) (A B : Set (EuclideanSpace ℝ (Fin d))) :
    localClose R ε A B =
      (B ∩ Metric.ball 0 R ⊆ A + Metric.ball 0 ε ∧ A ∩ Metric.ball 0 R ⊆ B + Metric.ball 0 ε) :=
  rfl

@[simp] theorem localClose_iff {R ε : ℝ} {A B : Set (EuclideanSpace ℝ (Fin d))} :
    localClose R ε A B ↔
      B ∩ Metric.ball 0 R ⊆ A + Metric.ball 0 ε ∧ A ∩ Metric.ball 0 R ⊆ B + Metric.ball 0 ε :=
  Iff.rfl

/-- The `(R, ε)`-neighborhood `U_{R,ε}(A)`. -/
def localNbhd (R ε : ℝ) (A : Set (EuclideanSpace ℝ (Fin d))) :
    Set (Set (EuclideanSpace ℝ (Fin d))) := {B | localClose R ε A B}

lemma localNbhd_def (R ε : ℝ) (A : Set (EuclideanSpace ℝ (Fin d))) :
    localNbhd R ε A = {B | localClose R ε A B} := rfl

@[simp] theorem mem_localNbhd_iff {R ε : ℝ} {A B : Set (EuclideanSpace ℝ (Fin d))} :
    B ∈ localNbhd R ε A ↔ localClose R ε A B := Iff.rfl

theorem mem_add_ball_zero_iff {A : Set (EuclideanSpace ℝ (Fin d))}
    {y : EuclideanSpace ℝ (Fin d)} {ε : ℝ} :
    y ∈ A + Metric.ball 0 ε ↔ ∃ a ∈ A, dist y a < ε :=
  ⟨fun ⟨a, ha, δ, hδ, heq⟩ ↦ ⟨a, ha, by simpa [← heq, dist_eq_norm] using Metric.mem_ball.mp hδ⟩,
   fun ⟨a, ha, hya⟩ ↦ ⟨a, ha, y - a,
      by simpa [Metric.mem_ball, dist_zero_right, ← dist_eq_norm] using hya, add_sub_cancel a y⟩⟩

theorem localClose_refl {R ε : ℝ} (hε : 0 < ε) (A : Set (EuclideanSpace ℝ (Fin d))) :
    localClose R ε A A :=
  ⟨fun y hy ↦ mem_add_ball_zero_iff.mpr ⟨y, hy.1, by simpa⟩,
   fun y hy ↦ mem_add_ball_zero_iff.mpr ⟨y, hy.1, by simpa⟩⟩

theorem localClose_symm {R ε : ℝ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    (h : localClose R ε A B) : localClose R ε B A := ⟨h.2, h.1⟩

theorem localClose_mono {R₁ R₂ ε₁ ε₂ : ℝ} (hR : R₁ ≤ R₂) (hε : ε₂ ≤ ε₁)
    {A B : Set (EuclideanSpace ℝ (Fin d))} (h : localClose R₂ ε₂ A B) :
    localClose R₁ ε₁ A B := by
  have sub : ∀ {P Q : Set (EuclideanSpace ℝ (Fin d))},
      P ∩ Metric.ball 0 R₂ ⊆ Q + Metric.ball 0 ε₂ →
      P ∩ Metric.ball 0 R₁ ⊆ Q + Metric.ball 0 ε₁ := fun hPQ x hx ↦
    let ⟨q, hq, hxq⟩ := mem_add_ball_zero_iff.mp (hPQ ⟨hx.1, Metric.ball_subset_ball hR hx.2⟩)
    mem_add_ball_zero_iff.mpr ⟨q, hq, hxq.trans_le hε⟩
  exact ⟨sub h.1, sub h.2⟩

theorem localClose_triangle {R ε : ℝ} (hε : 0 ≤ ε) {A B C : Set (EuclideanSpace ℝ (Fin d))}
    (hAB : localClose (R + ε) (ε / 2) A B) (hBC : localClose (R + ε) (ε / 2) B C) :
    localClose R ε A C := by
  have step : ∀ {P Q S : Set (EuclideanSpace ℝ (Fin d))},
      P ∩ Metric.ball 0 (R + ε) ⊆ Q + Metric.ball 0 (ε / 2) →
      Q ∩ Metric.ball 0 (R + ε) ⊆ S + Metric.ball 0 (ε / 2) →
      P ∩ Metric.ball 0 R ⊆ S + Metric.ball 0 ε := fun hPQ hQS x ⟨hxP, hxR⟩ ↦ by
    obtain ⟨q, hqQ, hxq⟩ := mem_add_ball_zero_iff.mp
      (hPQ ⟨hxP, Metric.ball_subset_ball (by linarith) hxR⟩)
    have hqR : q ∈ Metric.ball 0 (R + ε) := by
      rw [Metric.mem_ball] at hxR ⊢; linarith [dist_triangle q x 0, dist_comm x q]
    obtain ⟨s, hsS, hqs⟩ := mem_add_ball_zero_iff.mp (hQS ⟨hqQ, hqR⟩)
    exact mem_add_ball_zero_iff.mpr ⟨s, hsS, (dist_triangle x q s).trans_lt (by linarith)⟩
  exact ⟨step hBC.1 hAB.1, step hAB.2 hBC.2⟩

end LocalCloseness

section DeloneSpaceTopology

/-- The space of `(r, R)`-Delone subsets of `EuclideanSpace ℝ (Fin d)`. -/
def DeloneSpace (d : ℕ) (r R : ℝ) : Type :=
  {Λ : Set (EuclideanSpace ℝ (Fin d)) // IsDeloneWith r R Λ}

@[ext] theorem DeloneSpace.ext {d : ℕ} {r R : ℝ} {A B : DeloneSpace d r R} (h : A.1 = B.1) :
    A = B := Subtype.ext h

/-- Embedding of rational vectors `Fin d → ℚ` into `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def ratToEuclid {d : ℕ} (q : Fin d → ℚ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (q i : ℝ)

theorem denseRange_ratToEuclid {d : ℕ} : DenseRange (ratToEuclid (d := d)) := by
  rw [Metric.denseRange_iff]; intro x ε hε
  have hpos : 0 < ε / ((d : ℝ) + 1) := by positivity
  have hex : ∀ i : Fin d, ∃ q : ℚ, |(q : ℝ) - x.ofLp i| < ε / ((d : ℝ) + 1) := fun i ↦
    let ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (x.ofLp i) hpos)
    ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hex
  refine ⟨q, ?_⟩
  rw [dist_comm, PiLp.dist_eq_of_L2]
  refine Real.sqrt_lt' hε |>.mpr ?_
  calc
    ∑ i : Fin d, dist ((ratToEuclid q).ofLp i) (x.ofLp i) ^ 2
        ≤ ∑ _i : Fin d, (ε / ((d : ℝ) + 1)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.dist_eq, sq_abs]
          exact sq_le_sq' (abs_lt.mp (hq i)).1.le (abs_lt.mp (hq i)).2.le
    _ = (d : ℝ) * (ε / ((d : ℝ) + 1)) ^ 2 := by simp
    _ < ((d : ℝ) + 1) ^ 2 * (ε / ((d : ℝ) + 1)) ^ 2 :=
          mul_lt_mul_of_pos_right (by nlinarith [Nat.cast_nonneg (α := ℝ) d]) (sq_pos_of_pos hpos)
    _ = ε ^ 2 := by field_simp

lemma infDist_le_of_isRelativelyDense {d : ℕ} {R : ℝ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsRelativelyDense R Λ)
    (x : EuclideanSpace ℝ (Fin d)) : Metric.infDist x Λ ≤ R :=
  let ⟨_, hy, hxy⟩ := hΛ.2 x; (Metric.infDist_le_dist_of_mem hy).trans hxy

/-- Embedding of `DeloneSpace d r R` into `(Fin d → ℚ) → Set.Icc (0 : ℝ) R`. -/
noncomputable def deloneEmbed {d : ℕ} {r R : ℝ} (Λ : DeloneSpace d r R) (q : Fin d → ℚ) :
    Set.Icc (0 : ℝ) R :=
  ⟨Metric.infDist (ratToEuclid q) Λ.1, Metric.infDist_nonneg,
    infDist_le_of_isRelativelyDense Λ.2.2 _⟩

noncomputable instance instTopologicalSpaceDeloneSpace {d : ℕ} {r R : ℝ} :
    TopologicalSpace (DeloneSpace d r R) := TopologicalSpace.induced deloneEmbed inferInstance

theorem isInducing_deloneEmbed {d : ℕ} {r R : ℝ} :
    IsInducing (deloneEmbed (d := d) (r := r) (R := R)) := ⟨rfl⟩

theorem injective_deloneEmbed {d : ℕ} {r R : ℝ} :
    Function.Injective (deloneEmbed (d := d) (r := r) (R := R)) := by
  intro A B hAB
  have hfun : ∀ q : Fin d → ℚ,
      Metric.infDist (ratToEuclid q) A.1 = Metric.infDist (ratToEuclid q) B.1 := fun q ↦
    congrArg (fun x : Set.Icc (0 : ℝ) R ↦ (x : ℝ)) (congrFun hAB q)
  have heq : (fun x ↦ Metric.infDist x A.1) = (fun x ↦ Metric.infDist x B.1) :=
    denseRange_ratToEuclid.equalizer (Metric.continuous_infDist_pt A.1)
      (Metric.continuous_infDist_pt B.1) (funext hfun)
  ext x
  rw [A.2.isClosed.mem_iff_infDist_zero A.2.nonempty,
    B.2.isClosed.mem_iff_infDist_zero B.2.nonempty, congrFun heq x]

private lemma infDist_attained {d : ℕ} {r R : ℝ} (Λ : DeloneSpace d r R)
    (x : EuclideanSpace ℝ (Fin d)) : ∃ y ∈ Λ.1, dist x y = Metric.infDist x Λ.1 :=
  exists_min_dist_ball Λ.2.1 Λ.2.nonempty ((Metric.infDist_lt_iff Λ.2.nonempty).mp
    ((infDist_le_of_isRelativelyDense Λ.2.2 x).trans_lt (lt_add_one R)))

theorem isClosed_range_deloneEmbed {d : ℕ} {r R : ℝ} :
    IsClosed (Set.range (deloneEmbed (d := d) (r := r) (R := R))) := by
  classical
  refine IsSeqClosed.isClosed fun u g hu hlim ↦ ?_
  choose Λ hΛ using hu
  have hval : ∀ q : Fin d → ℚ, Tendsto (fun n ↦ Metric.infDist (ratToEuclid q) (Λ n).1)
      atTop (𝓝 (g q : ℝ)) := fun q ↦ by
    have hq := (continuous_subtype_val.comp (continuous_apply q)).continuousAt.tendsto.comp hlim
    simpa [Function.comp_def, ← hΛ, deloneEmbed] using hq
  have hf_cauchy : ∀ x : EuclideanSpace ℝ (Fin d),
      CauchySeq fun n ↦ Metric.infDist x (Λ n).1 := fun x ↦ Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨q, hqx⟩ := Metric.denseRange_iff.mp denseRange_ratToEuclid x (ε / 3) (by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hval q).cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h1 := (Metric.lipschitz_infDist_pt (Λ m).1).dist_le_mul x (ratToEuclid q)
    have h2 := (Metric.lipschitz_infDist_pt (Λ n).1).dist_le_mul (ratToEuclid q) x
    have h3 := hN m hm n hn
    rw [NNReal.coe_one, one_mul] at h1 h2; rw [dist_comm] at hqx
    exact (dist_triangle4 _ _ _ _).trans_lt (by linarith [dist_comm (ratToEuclid q) x])
  choose f hf_lim using fun x ↦ cauchySeq_tendsto_of_complete (hf_cauchy x)
  have hf_rat : ∀ q : Fin d → ℚ, f (ratToEuclid q) = (g q : ℝ) :=
    fun q ↦ tendsto_nhds_unique (hf_lim _) (hval q)
  have hf_lip : ∀ x y : EuclideanSpace ℝ (Fin d), |f x - f y| ≤ dist x y := fun x y ↦
    le_of_tendsto ((hf_lim x).sub (hf_lim y) |>.abs) (Eventually.of_forall fun n ↦ by
      simpa [Real.dist_eq] using (Metric.lipschitz_infDist_pt (Λ n).1).dist_le_mul x y)
  let Z : Set (EuclideanSpace ℝ (Fin d)) := {x | f x = 0}
  have hZ_att : ∀ x, ∃ y ∈ Z, dist x y = f x := fun x ↦ by
    choose y hy using fun n ↦ infDist_attained (Λ n) x
    obtain ⟨y₀, -, ψ, hψ, hψy⟩ := (isCompact_closedBall x R).tendsto_subseq fun n ↦ by
      rw [Metric.mem_closedBall', (hy n).2]; exact infDist_le_of_isRelativelyDense (Λ n).2.2 x
    have hfy0 : f y₀ = 0 := tendsto_nhds_unique ((hf_lim y₀).comp hψ.tendsto_atTop)
      (Metric.tendsto_atTop.mpr fun ε hε ↦ let ⟨N, hN⟩ := Metric.tendsto_atTop.mp hψy ε hε
        ⟨N, fun k hk ↦ by
          dsimp only [Function.comp_def]; rw [Real.dist_eq, sub_zero,
            abs_of_nonneg Metric.infDist_nonneg]
          exact (Metric.infDist_le_dist_of_mem (hy (ψ k)).1).trans_lt
            (by simpa [Real.dist_eq, dist_comm] using hN k hk)⟩)
    exact ⟨y₀, hfy0, tendsto_nhds_unique
      ((continuous_const.dist continuous_id).continuousAt.tendsto.comp hψy)
      (by simpa [Function.comp_def, (hy _).2] using (hf_lim x).comp hψ.tendsto_atTop)⟩
  have hZ_rd : IsRelativelyDense R Z := ⟨(Λ 0).2.pos_right, fun x ↦
    let ⟨y, hyZ, hxy⟩ := hZ_att x
    ⟨y, hyZ, hxy ▸ le_of_tendsto (hf_lim x) (Eventually.of_forall fun n ↦
      infDist_le_of_isRelativelyDense (Λ n).2.2 x)⟩⟩
  have hZ_ud : IsUniformlyDiscrete r Z := by
    refine ⟨(Λ 0).2.pos_left, fun a ha b hb hab ↦ ?_⟩
    choose aseq ha_mem ha_dist using fun n ↦ infDist_attained (Λ n) a
    choose bseq hb_mem hb_dist using fun n ↦ infDist_attained (Λ n) b
    have tend_pt : ∀ (p : EuclideanSpace ℝ (Fin d)) (seq : ℕ → EuclideanSpace ℝ (Fin d)),
        p ∈ Z → (∀ n, dist p (seq n) = Metric.infDist p (Λ n).1) →
        Tendsto seq atTop (𝓝 p) := fun p seq hp hdist ↦ Metric.tendsto_atTop.mpr fun ε hε ↦
      let ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hf_lim p) ε hε
      ⟨N, fun n hn ↦ by
        have h := hN n hn
        rwa [show f p = 0 from hp, Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg,
          ← hdist n, dist_comm] at h⟩
    have ha_tend := tend_pt a aseq ha ha_dist
    have hb_tend := tend_pt b bseq hb hb_dist
    obtain ⟨Na, hNa⟩ := Metric.tendsto_atTop.mp ha_tend (dist a b / 2) (half_pos (dist_pos.mpr hab))
    obtain ⟨Nb, hNb⟩ := Metric.tendsto_atTop.mp hb_tend (dist a b / 2) (half_pos (dist_pos.mpr hab))
    refine ge_of_tendsto (ha_tend.dist hb_tend) (eventually_atTop.mpr ⟨max Na Nb, fun n hn ↦ ?_⟩)
    have hne : aseq n ≠ bseq n := fun heq ↦ by
      have hda := hNa n (le_trans (le_max_left _ _) hn)
      have hdb := hNb n (le_trans (le_max_right _ _) hn)
      rw [heq] at hda; linarith [dist_triangle a (bseq n) b, dist_comm a (bseq n)]
    exact (Λ n).2.1.2 (aseq n) (ha_mem n) (bseq n) (hb_mem n) hne
  refine ⟨⟨Z, hZ_ud, hZ_rd⟩, funext fun q ↦ Subtype.ext ?_⟩
  change Metric.infDist (ratToEuclid q) Z = (g q : ℝ)
  obtain ⟨y, hyZ, hxy⟩ := hZ_att (ratToEuclid q)
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hyZ).trans (hxy.trans (hf_rat q)).le)
    ((Metric.le_infDist hZ_rd.nonempty).mpr fun z hzZ ↦ ?_)
  have h1 := hf_lip (ratToEuclid q) z
  rwa [hf_rat q, show f z = 0 from hzZ, sub_zero, abs_of_nonneg (g q).2.1] at h1

theorem isClosedEmbedding_deloneEmbed {d : ℕ} {r R : ℝ} :
    Topology.IsClosedEmbedding (deloneEmbed (d := d) (r := r) (R := R)) where
  toIsEmbedding := ⟨isInducing_deloneEmbed, injective_deloneEmbed⟩
  isClosed_range := isClosed_range_deloneEmbed

instance instT2SpaceDeloneSpace {d : ℕ} {r R : ℝ} : T2Space (DeloneSpace d r R) :=
  isClosedEmbedding_deloneEmbed.toIsEmbedding.t2Space

instance instCompactSpaceDeloneSpace {d : ℕ} {r R : ℝ} : CompactSpace (DeloneSpace d r R) := by
  let _ : CompactSpace (Set.Icc (0 : ℝ) R) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact isClosedEmbedding_deloneEmbed.compactSpace

/-- Fundamental neighborhood basis of the local topology at `A : DeloneSpace d r R` given by
`localClose R₀ ε A.1 B.1` (`R₀ > 0`, `ε > 0`). -/
theorem nhds_hasBasis_localClose {d : ℕ} {r R : ℝ} (A : DeloneSpace d r R) :
    (𝓝 A).HasBasis (fun p : ℝ × ℝ ↦ 0 < p.1 ∧ 0 < p.2)
      (fun p ↦ {B : DeloneSpace d r R | localClose p.1 p.2 A.1 B.1}) := by
  classical
  rw [Filter.hasBasis_iff]
  refine fun U ↦ ⟨fun hU ↦ ?_, fun ⟨⟨R₀, ε⟩, ⟨hR₀, hε⟩, hsub⟩ ↦ ?_⟩
  · rw [isInducing_deloneEmbed.nhds_eq_comap, nhds_pi, Filter.mem_comap] at hU
    obtain ⟨V, hV, hVU⟩ := hU; obtain ⟨I, hI, t, ht, htV⟩ := Filter.mem_pi.mp hV
    let F : Finset (Fin d → ℚ) := hI.toFinset
    by_cases hF : F.Nonempty
    · choose δ₀ hδ₀_pos hδ₀_sub using fun q (_ : q ∈ F) ↦ Metric.mem_nhds_iff.mp (ht q)
      let δ : ℝ := F.attach.inf' (Finset.Nonempty.attach hF) (fun q ↦ δ₀ q.1 q.2)
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun q _ ↦ hδ₀_pos q.1 q.2
      let M : ℝ := F.sup' hF (fun q ↦ ‖ratToEuclid q‖)
      have hM : 0 ≤ M := let ⟨q₀, hq₀⟩ := hF
        (norm_nonneg _).trans (Finset.le_sup' (fun q ↦ ‖ratToEuclid q‖) hq₀)
      refine ⟨(M + R + 1, δ / 2), ⟨by linarith [A.2.pos_right], half_pos hδ_pos⟩,
        fun B hB ↦ hVU (htV fun q hqI ↦ ?_)⟩
      have hqF : q ∈ F := (hI.mem_toFinset).mpr hqI
      refine hδ₀_sub q hqF ?_
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      refine lt_of_lt_of_le ?_ (Finset.inf'_le (fun q' : F ↦ δ₀ q'.1 q'.2)
        (Finset.mem_attach F ⟨q, hqF⟩))
      have hqM : ‖ratToEuclid q‖ ≤ M := Finset.le_sup' (fun q ↦ ‖ratToEuclid q‖) hqF
      have hside : ∀ P Q : DeloneSpace d r R,
          P.1 ∩ Metric.ball 0 (M + R + 1) ⊆ Q.1 + Metric.ball 0 (δ / 2) →
          Metric.infDist (ratToEuclid q) Q.1 < Metric.infDist (ratToEuclid q) P.1 + δ :=
        fun P Q hPQ ↦ by
          obtain ⟨p, hpP, hpdist⟩ := (Metric.infDist_lt_iff P.2.nonempty).mp
            (lt_add_of_pos_right (Metric.infDist (ratToEuclid q) P.1)
              (lt_min (by positivity : (0 : ℝ) < 1 / 2) (half_pos hδ_pos)))
          have hp_le : dist (ratToEuclid q) p < R + 1 := hpdist.trans_le (add_le_add
            (infDist_le_of_isRelativelyDense P.2.2 _) ((min_le_left _ _).trans (by norm_num)))
          have hpB : p ∈ Metric.ball 0 (M + R + 1) := by
            rw [Metric.mem_ball, dist_zero_right]
            have htri : ‖p‖ ≤ dist (ratToEuclid q) p + ‖ratToEuclid q‖ := by
              simpa [dist_comm, dist_eq_norm] using
                norm_add_le (p - ratToEuclid q) (ratToEuclid q)
            linarith
          obtain ⟨q', hq'Q, hpq'⟩ := mem_add_ball_zero_iff.mp (hPQ ⟨hpP, hpB⟩)
          have hqd := Metric.infDist_le_dist_of_mem (x := ratToEuclid q) hq'Q
          linarith [dist_triangle (ratToEuclid q) p q', min_le_right (1 / 2 : ℝ) (δ / 2)]
      change |(deloneEmbed B q : ℝ) - (deloneEmbed A q : ℝ)| < δ; dsimp [deloneEmbed]
      exact abs_sub_lt_iff.mpr ⟨by linarith [hside A B hB.2], by linarith [hside B A hB.1]⟩
    · exact ⟨(1, 1), ⟨zero_lt_one, zero_lt_one⟩, fun _ _ ↦
        hVU (htV fun q hqI ↦ False.elim (hF ⟨q, (hI.mem_toFinset).mpr hqI⟩))⟩
  · have hcov : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀ ⊆
        ⋃ q : Fin d → ℚ, Metric.ball (ratToEuclid q) (ε / 4) := fun x _ ↦
      let ⟨q, hq⟩ := Metric.denseRange_iff.mp denseRange_ratToEuclid x (ε / 4) (by positivity)
      Set.mem_iUnion.mpr ⟨q, by simpa [Metric.mem_ball, dist_comm] using hq⟩
    obtain ⟨F, hF⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀).elim_finite_subcover
      (fun q : Fin d → ℚ ↦ Metric.ball (ratToEuclid q) (ε / 4)) (fun _ ↦ Metric.isOpen_ball) hcov
    let W : Set (DeloneSpace d r R) := ⋂ q ∈ F, (fun B : DeloneSpace d r R ↦
      (deloneEmbed B q : ℝ)) ⁻¹' Metric.ball (deloneEmbed A q : ℝ) (ε / 4)
    have hW_open : IsOpen W := isOpen_biInter_finset fun q _ ↦ Metric.isOpen_ball.preimage
      (continuous_subtype_val.comp ((continuous_apply q).comp isInducing_deloneEmbed.continuous))
    refine Filter.mem_of_superset
      (hW_open.mem_nhds (Set.mem_iInter₂.mpr fun q _ ↦ Metric.mem_ball_self (by positivity)))
      fun B hB ↦ hsub ?_
    have hside : ∀ P Q : DeloneSpace d r R,
        (∀ q ∈ F, |(deloneEmbed P q : ℝ) - (deloneEmbed Q q : ℝ)| < ε / 4) →
        P.1 ∩ Metric.ball 0 R₀ ⊆ Q.1 + Metric.ball 0 ε := fun P Q hPQ x ⟨hxP, hxR⟩ ↦ by
      obtain ⟨q, hqF, hxq⟩ := Set.mem_iUnion₂.mp (hF (Metric.ball_subset_closedBall hxR))
      rw [Metric.mem_ball] at hxq
      have hP_lt : Metric.infDist (ratToEuclid q) P.1 < ε / 4 :=
        (Metric.infDist_le_dist_of_mem hxP).trans_lt (by rwa [dist_comm])
      have hdiff := (abs_lt.mp (hPQ q hqF)).1; dsimp [deloneEmbed] at hdiff
      have htri := Metric.infDist_le_infDist_add_dist (x := x) (y := ratToEuclid q) (s := Q.1)
      obtain ⟨y, hyQ, hxy⟩ := (Metric.infDist_lt_iff Q.2.nonempty).mp
        (by linarith : Metric.infDist x Q.1 < ε)
      exact mem_add_ball_zero_iff.mpr ⟨y, hyQ, hxy⟩
    have hB_abs : ∀ q ∈ F, |(deloneEmbed B q : ℝ) - (deloneEmbed A q : ℝ)| < ε / 4 :=
      fun q hqF ↦ by simpa [Real.dist_eq] using Metric.mem_ball.mp (Set.mem_iInter₂.mp hB q hqF)
    exact ⟨hside B A hB_abs, hside A B fun q hqF ↦ by rw [abs_sub_comm]; exact hB_abs q hqF⟩

theorem mem_nhds_localClose {d : ℕ} {r R : ℝ} (A : DeloneSpace d r R)
    {R₀ ε : ℝ} (hR₀ : 0 < R₀) (hε : 0 < ε) :
    {B : DeloneSpace d r R | localClose R₀ ε A.1 B.1} ∈ 𝓝 A :=
  (nhds_hasBasis_localClose A).mem_of_mem (i := (R₀, ε)) ⟨hR₀, hε⟩

noncomputable instance instVAddDeloneSpace {d : ℕ} {r R : ℝ} :
    VAdd (EuclideanSpace ℝ (Fin d)) (DeloneSpace d r R) where
  vadd t Λ := ⟨t +ᵥ Λ.1, Λ.2.vadd t⟩

noncomputable instance instAddActionDeloneSpace {d : ℕ} {r R : ℝ} :
    AddAction (EuclideanSpace ℝ (Fin d)) (DeloneSpace d r R) where
  zero_vadd Λ := DeloneSpace.ext (zero_vadd _ Λ.1)
  add_vadd t₁ t₂ Λ := DeloneSpace.ext (add_vadd t₁ t₂ Λ.1)

@[simp] theorem coe_vadd_deloneSpace {d : ℕ} {r R : ℝ}
    (t : EuclideanSpace ℝ (Fin d)) (Λ : DeloneSpace d r R) : (t +ᵥ Λ).1 = t +ᵥ Λ.1 := rfl

theorem infDist_vadd_eq {d : ℕ} (x t : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    Metric.infDist x (t +ᵥ A) = Metric.infDist (x - t) A := by
  have hisom : Isometry (fun y : EuclideanSpace ℝ (Fin d) ↦ t + y) :=
    fun y₁ y₂ ↦ by simp [edist_dist, dist_add_left]
  have himg : t +ᵥ A = (fun y : EuclideanSpace ℝ (Fin d) ↦ t + y) '' A := by
    ext z; simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_image]
  rw [himg, ← Metric.infDist_image hisom (x := x - t) (t := A), add_sub_cancel]

private lemma deloneEmbed_dist_vadd_le {d : ℕ} {r R : ℝ}
    (t t₀ : EuclideanSpace ℝ (Fin d)) (A A₀ : DeloneSpace d r R) (q q₀ : Fin d → ℚ) :
    dist (deloneEmbed (t +ᵥ A) q) (deloneEmbed (t₀ +ᵥ A₀) q) ≤
      dist t t₀ + 2 * dist (ratToEuclid q - t₀) (ratToEuclid q₀) +
        dist (deloneEmbed A q₀) (deloneEmbed A₀ q₀) := by
  have hL1 : dist (Metric.infDist (ratToEuclid q - t) A.1)
      (Metric.infDist (ratToEuclid q - t₀) A.1) ≤ dist t t₀ := by
    have h := (Metric.lipschitz_infDist_pt A.1).dist_le_mul (ratToEuclid q - t) (ratToEuclid q - t₀)
    rw [NNReal.coe_one, one_mul, dist_eq_norm (ratToEuclid q - t),
      show (ratToEuclid q - t) - (ratToEuclid q - t₀) = t₀ - t by abel,
      norm_sub_rev, ← dist_eq_norm] at h
    exact h
  have hL2 : dist (Metric.infDist (ratToEuclid q - t₀) A.1)
      (Metric.infDist (ratToEuclid q₀) A.1) ≤ dist (ratToEuclid q - t₀) (ratToEuclid q₀) := by
    have h := (Metric.lipschitz_infDist_pt A.1).dist_le_mul (ratToEuclid q - t₀) (ratToEuclid q₀)
    rwa [NNReal.coe_one, one_mul] at h
  have hL3 : dist (Metric.infDist (ratToEuclid q₀) A₀.1)
      (Metric.infDist (ratToEuclid q - t₀) A₀.1) ≤ dist (ratToEuclid q - t₀) (ratToEuclid q₀) := by
    have h := (Metric.lipschitz_infDist_pt A₀.1).dist_le_mul (ratToEuclid q₀) (ratToEuclid q - t₀)
    rwa [NNReal.coe_one, one_mul, dist_comm (ratToEuclid q₀)] at h
  rw [Subtype.dist_eq, Subtype.dist_eq]
  dsimp only [deloneEmbed, coe_vadd_deloneSpace]
  rw [infDist_vadd_eq, infDist_vadd_eq]
  generalize Metric.infDist (ratToEuclid q - t) A.1 = d₁ at hL1 ⊢
  generalize Metric.infDist (ratToEuclid q - t₀) A.1 = d₂ at hL1 hL2
  generalize Metric.infDist (ratToEuclid q₀) A.1 = d₃ at hL2 ⊢
  generalize Metric.infDist (ratToEuclid q₀) A₀.1 = d₄ at hL3 ⊢
  generalize Metric.infDist (ratToEuclid q - t₀) A₀.1 = d₅ at hL3 ⊢
  have h13 : dist d₁ d₃ ≤ dist d₁ d₂ + dist d₂ d₃ := dist_triangle d₁ d₂ d₃
  have h14 : dist d₁ d₄ ≤ dist d₁ d₃ + dist d₃ d₄ := dist_triangle d₁ d₃ d₄
  have h15 : dist d₁ d₅ ≤ dist d₁ d₄ + dist d₄ d₅ := dist_triangle d₁ d₄ d₅
  linarith

theorem continuous_vadd_deloneSpace {d : ℕ} {r R : ℝ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × DeloneSpace d r R ↦ p.1 +ᵥ p.2) := by
  classical
  rw [continuous_iff_continuousAt]
  intro p U hU
  rw [isInducing_deloneEmbed.nhds_eq_comap, nhds_pi, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨I, hI, t, ht, htV⟩ := Filter.mem_pi.mp hV
  let F : Finset (Fin d → ℚ) := hI.toFinset
  have hq_ev : ∀ q ∈ F, ∀ᶠ p' : EuclideanSpace ℝ (Fin d) × DeloneSpace d r R in 𝓝 p,
      deloneEmbed (p'.1 +ᵥ p'.2) q ∈ t q := by
    intro q hqF
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (ht q)
    have hε4 : 0 < ε / 4 := div_pos hε (by norm_num)
    obtain ⟨q₀, hq₀⟩ := Metric.denseRange_iff.mp denseRange_ratToEuclid
      (ratToEuclid q - p.1) (ε / 4) hε4
    have h1 : ∀ᶠ p' : EuclideanSpace ℝ (Fin d) × DeloneSpace d r R in 𝓝 p,
        p'.1 ∈ Metric.ball p.1 (ε / 4) :=
      ((Metric.isOpen_ball (x := p.1) (ε := ε / 4)).preimage continuous_fst).mem_nhds
        (Metric.mem_ball_self hε4)
    have hW_open : IsOpen ((fun p' : EuclideanSpace ℝ (Fin d) × DeloneSpace d r R ↦
        deloneEmbed p'.2 q₀) ⁻¹' Metric.ball (deloneEmbed p.2 q₀) (ε / 4)) :=
      (Metric.isOpen_ball.preimage
        ((continuous_apply q₀).comp isInducing_deloneEmbed.continuous)).preimage continuous_snd
    have hself : deloneEmbed p.2 q₀ ∈ Metric.ball (deloneEmbed p.2 q₀) (ε / 4) := by
      simp [Metric.mem_ball, hε4]
    have h2 : ∀ᶠ p' : EuclideanSpace ℝ (Fin d) × DeloneSpace d r R in 𝓝 p,
        deloneEmbed p'.2 q₀ ∈ Metric.ball (deloneEmbed p.2 q₀) (ε / 4) :=
      hW_open.mem_nhds hself
    refine (h1.and h2).mono fun p' ⟨hs, hA⟩ ↦ hball ?_
    rw [Metric.mem_ball] at hs hA ⊢
    dsimp only
    have hbound := deloneEmbed_dist_vadd_le p'.1 p.1 p'.2 p.2 q q₀
    linarith
  have hall : ∀ᶠ p' : EuclideanSpace ℝ (Fin d) × DeloneSpace d r R in 𝓝 p,
      ∀ q ∈ F, deloneEmbed (p'.1 +ᵥ p'.2) q ∈ t q :=
    (Filter.eventually_all_finset F).mpr hq_ev
  exact hall.mono fun p' hp ↦ hVU (htV fun q hqI ↦ hp q (hI.mem_toFinset.mpr hqI))

noncomputable instance instContinuousVAddDeloneSpace {d : ℕ} {r R : ℝ} :
    ContinuousVAdd (EuclideanSpace ℝ (Fin d)) (DeloneSpace d r R) :=
  ⟨continuous_vadd_deloneSpace⟩

end DeloneSpaceTopology

section LocalHull

variable {d : ℕ} {r R : ℝ}

/-- The local hull `X(Λ)` of `Λ : DeloneSpace d r R` is the closure of its translation orbit. -/
noncomputable def localHull (Λ : DeloneSpace d r R) : Set (DeloneSpace d r R) :=
  closure (Set.range fun t : EuclideanSpace ℝ (Fin d) ↦ t +ᵥ Λ)

lemma localHull_def (Λ : DeloneSpace d r R) :
    localHull Λ = closure (Set.range fun t : EuclideanSpace ℝ (Fin d) ↦ t +ᵥ Λ) := rfl

theorem mem_localHull_iff_forall_localClose {Λ B : DeloneSpace d r R} :
    B ∈ localHull Λ ↔
      ∀ R₀ > 0, ∀ ε > 0, ∃ t : EuclideanSpace ℝ (Fin d), localClose R₀ ε B.1 (t +ᵥ Λ.1) := by
  rw [localHull, mem_closure_iff_nhds]
  refine ⟨fun h R₀ hR₀ ε hε ↦ ?_, fun h U hU ↦ ?_⟩
  · obtain ⟨_, htB, t, rfl⟩ := h _ (mem_nhds_localClose B hR₀ hε); exact ⟨t, htB⟩
  · obtain ⟨⟨R₀, ε⟩, ⟨hR₀, hε⟩, hsub⟩ := (nhds_hasBasis_localClose B).mem_iff.mp hU
    obtain ⟨t, ht⟩ := h R₀ hR₀ ε hε; exact ⟨t +ᵥ Λ, hsub ht, t, rfl⟩

/-- Proposition 2 (compactness): the local hull of any `(r, R)`-Delone set is compact. -/
theorem isCompact_localHull (Λ : DeloneSpace d r R) : IsCompact (localHull Λ) :=
  isClosed_closure.isCompact

/-- Proposition 2 (translation invariance): the local hull is closed under `ℝ^d`-translations. -/
theorem vadd_mem_localHull {Λ B : DeloneSpace d r R} (hB : B ∈ localHull Λ)
    (t : EuclideanSpace ℝ (Fin d)) : t +ᵥ B ∈ localHull Λ := by
  have himg : (t +ᵥ ·) '' Set.range (fun s : EuclideanSpace ℝ (Fin d) ↦ s +ᵥ Λ) ⊆
      Set.range (fun s : EuclideanSpace ℝ (Fin d) ↦ s +ᵥ Λ) := by
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨t + s, by simp [add_vadd]⟩
  exact closure_mono himg (image_closure_subset_closure_image (continuous_const_vadd t)
    ⟨B, hB, rfl⟩)

private lemma localClose_vadd_shift {d : ℕ} {R ε : ℝ} (hε : 0 < ε)
    {B A : Set (EuclideanSpace ℝ (Fin d))} {t₁ t₂ : EuclideanSpace ℝ (Fin d)}
    (ht : ‖t₁ - t₂‖ < ε) (hB : localClose (R + ε) ε B (t₂ +ᵥ A)) :
    localClose R (2 * ε) B (t₁ +ᵥ A) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨⟨w, hwA, rfl⟩, huR⟩
    have htw_B : t₂ +ᵥ w ∈ (t₂ +ᵥ A) ∩ Metric.ball 0 (R + ε) := by
      refine ⟨Set.vadd_mem_vadd_set hwA, ?_⟩
      rw [Metric.mem_ball, dist_zero_right] at huR ⊢
      have hdiff : t₂ + w = (t₁ + w) - (t₁ - t₂) := by abel
      rw [vadd_eq_add, hdiff]
      have huR' : ‖t₁ + w‖ < R := by simpa [vadd_eq_add] using huR
      exact (norm_sub_le _ _).trans_lt (by linarith)
    obtain ⟨b, hbB, hdist⟩ := mem_add_ball_zero_iff.mp (hB.1 htw_B)
    have h12 : dist (t₁ + w) (t₂ + w) < ε := by
      rw [dist_eq_norm, show (t₁ + w) - (t₂ + w) = t₁ - t₂ by abel]; exact ht
    refine mem_add_ball_zero_iff.mpr ⟨b, hbB, ?_⟩
    dsimp only; rw [vadd_eq_add]; rw [vadd_eq_add] at hdist
    exact (dist_triangle (t₁ + w) (t₂ + w) b).trans_lt (by linarith)
  · rintro b ⟨hb, hbR⟩
    obtain ⟨_, ⟨w, hwA, rfl⟩, hbu⟩ := mem_add_ball_zero_iff.mp
      (hB.2 ⟨hb, Metric.ball_subset_ball (by linarith) hbR⟩)
    have h21 : dist (t₂ + w) (t₁ + w) < ε := by
      rw [dist_eq_norm, show (t₂ + w) - (t₁ + w) = -(t₁ - t₂) by abel, norm_neg]; exact ht
    refine mem_add_ball_zero_iff.mpr ⟨t₁ +ᵥ w, Set.vadd_mem_vadd_set hwA, ?_⟩
    dsimp only [vadd_eq_add] at hbu ⊢
    exact (dist_triangle b (t₂ + w) (t₁ + w)).trans_lt (by linarith)

/-- Proposition 1 (patch characterization): under finite local complexity, `B ∈ localHull Λ`
holds iff every open-ball patch of `B` occurs in `Λ` up to translation. -/
theorem mem_localHull_iff_patches_occur {Λ B : DeloneSpace d r R}
    (hFLC : HasFiniteLocalComplexity Λ.1) :
    B ∈ localHull Λ ↔
      ∀ x ∈ B.1, ∀ ρ > 0, ∃ y ∈ Λ.1, (x - y) +ᵥ patch Λ.1 y ρ = patch B.1 x ρ := by
  classical
  constructor
  · intro hB x hx ρ hρ
    let B' : DeloneSpace d r R := (-x) +ᵥ B
    have hB' : B' ∈ localHull Λ := vadd_mem_localHull hB (-x)
    have h0B' : (0 : EuclideanSpace ℝ (Fin d)) ∈ B'.1 := ⟨x, hx, by simp [vadd_eq_add]⟩
    let Pset : Set (Set (EuclideanSpace ℝ (Fin d))) :=
      {P | ∃ y ∈ Λ.1, P = (-y) +ᵥ patch Λ.1 y (ρ + 1)}
    have hex_n : ∀ n : ℕ, ∃ y ∈ Λ.1,
        localClose (ρ + 1) (2 * (1 / ((n : ℝ) + 2))) B'.1 ((-y) +ᵥ Λ.1) := fun n ↦ by
      let εn : ℝ := 1 / ((n : ℝ) + 2)
      have hεn : 0 < εn := by positivity
      have hεn_lt : εn < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      obtain ⟨t, ht⟩ := mem_localHull_iff_forall_localClose.mp hB' (ρ + 2) (by positivity) εn hεn
      obtain ⟨z, ⟨y, hyΛ, rfl⟩, h0z⟩ := mem_add_ball_zero_iff.mp
        (ht.2 ⟨h0B', Metric.mem_ball_self (by positivity)⟩)
      have hty : ‖(-y) - t‖ < εn := by
        rw [show (-y) - t = -(t + y) by abel, norm_neg]
        simpa [vadd_eq_add, dist_zero_left] using h0z
      exact ⟨y, hyΛ, localClose_vadd_shift hεn hty
        (localClose_mono (by linarith) (le_refl _) ht)⟩
    choose yn hyn_mem hyn_close using hex_n
    let Pseq : ℕ → Pset := fun n ↦ ⟨(-yn n) +ᵥ patch Λ.1 (yn n) (ρ + 1), yn n, hyn_mem n, rfl⟩
    have _ : Finite Pset := (hFLC (ρ + 1) (by positivity)).to_subtype
    obtain ⟨P₀, hP₀_inf⟩ := Finite.exists_infinite_fiber Pseq
    obtain ⟨y, hyΛ, hyP₀⟩ := P₀.2
    refine ⟨y, hyΛ, ?_⟩
    have hex_large : ∀ δ > 0, ∃ n : ℕ,
        2 * (1 / ((n : ℝ) + 2)) < δ ∧ (-yn n) +ᵥ patch Λ.1 (yn n) (ρ + 1) = P₀.1 :=
      fun δ hδ ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
        obtain ⟨n, hnP, _⟩ := (Set.infinite_iff_exists_gt.mp (Set.infinite_coe_iff.mp hP₀_inf)) N
        have hnR : 2 / δ < (n : ℝ) + 2 := hN.trans_le (by exact_mod_cast (by omega : N ≤ n + 2))
        rw [div_lt_iff₀ hδ] at hnR
        refine ⟨n, ?_, congrArg (fun p : Pset ↦ p.1) hnP⟩
        rw [mul_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]; linarith
    have hP₀_closed : IsClosed P₀.1 := by
      rw [hyP₀]; exact ((Λ.2.1.finite_patch y (ρ + 1)).image _).isClosed
    have hP₀_sub : ∀ {b}, b ∈ B'.1 ∩ Metric.ball 0 ρ → b ∈ P₀.1 := fun {b} ⟨hbB', hbρ⟩ ↦ by
      rw [← hP₀_closed.closure_eq, Metric.mem_closure_iff]; intro δ hδ
      have hgap : 0 < min δ (ρ + 1 - ‖b‖) :=
        lt_min hδ (by rw [Metric.mem_ball, dist_zero_right] at hbρ; linarith)
      obtain ⟨n, hε_lt, hn_eq⟩ := hex_large _ hgap
      obtain ⟨p, hp_mem, hbp⟩ := mem_add_ball_zero_iff.mp
        ((hyn_close n).2 ⟨hbB', Metric.ball_subset_ball (by linarith) hbρ⟩)
      have hp_norm : ‖p‖ < ρ + 1 := by
        have hlt := hbp.trans (hε_lt.trans_le (min_le_right _ _))
        have htri : ‖p‖ ≤ ‖b‖ + dist b p := by
          rw [dist_comm, dist_eq_norm]; simpa [add_sub_cancel] using norm_add_le b (p - b)
        linarith
      exact ⟨p, by rw [← hn_eq, vadd_patch]; exact ⟨hp_mem, by simpa [Metric.mem_ball] using
        hp_norm⟩, hbp.trans (hε_lt.trans_le (min_le_left _ _))⟩
    have hB'_sub : ∀ {p}, p ∈ P₀.1 ∩ Metric.ball 0 ρ → p ∈ B'.1 := fun {p} ⟨hpP₀, hpρ⟩ ↦ by
      rw [← B'.2.isClosed.closure_eq, Metric.mem_closure_iff]; intro δ hδ
      obtain ⟨n, hε_lt, hn_eq⟩ := hex_large δ hδ
      have hp_mem : p ∈ ((-yn n) +ᵥ Λ.1) ∩ Metric.ball 0 (ρ + 1) := by
        have hp' : p ∈ (-yn n) +ᵥ patch Λ.1 (yn n) (ρ + 1) := hn_eq.symm ▸ hpP₀
        rw [vadd_patch] at hp'; exact ⟨hp'.1, Metric.ball_subset_ball (by linarith) hpρ⟩
      obtain ⟨b, hbB', hpb⟩ := mem_add_ball_zero_iff.mp ((hyn_close n).1 hp_mem)
      exact ⟨b, hbB', hpb.trans hε_lt⟩
    have hpatch_eq : (-y) +ᵥ patch Λ.1 y ρ = patch B'.1 0 ρ := by
      ext z; rw [vadd_patch]; simp only [coe_vadd_deloneSpace, mem_patch_iff, neg_add_cancel, B']
      refine ⟨fun ⟨hz, hzρ⟩ ↦ ⟨hB'_sub ⟨?_, hzρ⟩, hzρ⟩, fun ⟨hzB', hzρ⟩ ↦ ⟨?_, hzρ⟩⟩
      · rw [hyP₀, vadd_patch]
        exact ⟨hz, by simpa [Metric.mem_ball, dist_zero_right] using
          (show dist z 0 < ρ from hzρ).trans (lt_add_one ρ)⟩
      · have hzP₀ := hP₀_sub ⟨hzB', hzρ⟩; rw [hyP₀, vadd_patch] at hzP₀; exact hzP₀.1
    calc
      (x - y) +ᵥ patch Λ.1 y ρ = x +ᵥ ((-y) +ᵥ patch Λ.1 y ρ) := by rw [← add_vadd, sub_eq_add_neg]
      _ = patch B.1 x ρ := by
        rw [hpatch_eq, vadd_patch, coe_vadd_deloneSpace, ← add_vadd, add_neg_cancel, zero_vadd,
          add_zero]
  · intro hpatch
    rw [mem_localHull_iff_forall_localClose]
    intro R₀ hR₀ ε hε
    let R₁ : ℝ := max R₀ (R + 1)
    have hR₁ : 0 < R₁ := lt_of_lt_of_le (by linarith [B.2.pos_right]) (le_max_right _ _)
    obtain ⟨b₀, hb₀, hb₀d⟩ := B.2.2.2 0
    have hb₀_ball : b₀ ∈ Metric.ball 0 R₁ := by
      rw [Metric.mem_ball, dist_zero_right, ← dist_zero_left b₀]
      exact hb₀d.trans_lt (lt_of_lt_of_le (lt_add_one R) (le_max_right _ _))
    obtain ⟨y, _, hy⟩ := hpatch b₀ hb₀ (2 * R₁) (by positivity)
    refine ⟨b₀ - y, localClose_mono (R₂ := R₁) (le_max_left _ _) (le_refl _) ?_⟩
    have heq : ((b₀ - y) +ᵥ Λ.1) ∩ Metric.ball 0 R₁ = B.1 ∩ Metric.ball 0 R₁ := by
      ext z; simp only [mem_inter_iff, Metric.mem_ball, dist_zero_right]
      have hsub : ∀ w, ‖w‖ < R₁ → dist w b₀ < 2 * R₁ := fun w hw ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hb₀_ball
        rw [dist_eq_norm]; exact (norm_sub_le w b₀).trans_lt (by linarith)
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨u, huΛ, rfl⟩, hzR₁⟩
        have hu_patch : u ∈ patch Λ.1 y (2 * R₁) := ⟨huΛ, by
          have : dist ((b₀ - y) + u) b₀ = dist u y := by
            rw [dist_eq_norm, dist_eq_norm, show b₀ - y + u - b₀ = u - y by abel_nf]
          simpa [vadd_eq_add, ← this] using hsub _ hzR₁⟩
        exact ⟨(hy ▸ Set.vadd_mem_vadd_set hu_patch).1, hzR₁⟩
      · rintro ⟨hzB, hzR₁⟩
        have hz_patch : z ∈ (b₀ - y) +ᵥ patch Λ.1 y (2 * R₁) :=
          hy.symm ▸ (⟨hzB, hsub z hzR₁⟩ : z ∈ patch B.1 b₀ (2 * R₁))
        obtain ⟨u, hu, rfl⟩ := hz_patch
        exact ⟨Set.vadd_mem_vadd_set hu.1, hzR₁⟩
    exact ⟨by rw [heq]; exact (localClose_refl hε B.1).1,
      by rw [← heq]; exact (localClose_refl hε ((b₀ - y) +ᵥ Λ.1)).2⟩

/-- Proposition 1 (LI-class characterization): under finite local complexity and repetitivity,
`B ∈ localHull Λ` holds iff `LocallyIndistinguishable Λ.1 B.1`. -/
theorem mem_localHull_iff_locallyIndistinguishable {Λ B : DeloneSpace d r R}
    (hFLC : HasFiniteLocalComplexity Λ.1) (hRep : IsRepetitive Λ.1) :
    B ∈ localHull Λ ↔ LocallyIndistinguishable Λ.1 B.1 := by
  rw [mem_localHull_iff_patches_occur hFLC]
  refine ⟨fun hocc ↦ ⟨fun x hx ρ hρ ↦ ?_, fun y hy ρ hρ ↦ ?_⟩, fun hLI x hx ρ hρ ↦ ?_⟩
  · obtain ⟨R_rep, hR_rep, hrecur⟩ := hRep x hx ρ hρ
    obtain ⟨b₀, hb₀⟩ := B.2.nonempty
    obtain ⟨y₀, _, hy₀_eq⟩ := hocc b₀ hb₀ (R_rep + ρ) (by positivity)
    obtain ⟨y, ⟨_, hy_ball⟩, hy_eq⟩ := hrecur y₀
    let t : EuclideanSpace ℝ (Fin d) := (b₀ - y₀) + (y - x)
    refine ⟨t, ?_⟩
    have htx : t + x = (b₀ - y₀) + y := by dsimp [t]; abel_nf
    have hy_dist : dist y y₀ < R_rep := by simpa [Metric.mem_ball] using hy_ball
    have hball_y : Metric.ball y ρ ⊆ Metric.ball y₀ (R_rep + ρ) := fun z hz ↦
      (dist_triangle z y y₀).trans_lt (by linarith [Metric.mem_ball.mp hz])
    have hball_tx : Metric.ball (t + x) ρ ⊆ Metric.ball b₀ (R_rep + ρ) := fun z hz ↦ by
      have hdb : dist (t + x) b₀ < R_rep := by
        simpa [htx, dist_eq_norm, show b₀ - y₀ + y - b₀ = y - y₀ by abel_nf] using hy_dist
      exact (dist_triangle z (t + x) b₀).trans_lt (by linarith [Metric.mem_ball.mp hz])
    calc
      t +ᵥ patch Λ.1 x ρ = (b₀ - y₀) +ᵥ ((y - x) +ᵥ patch Λ.1 x ρ) := add_vadd _ _ _
      _ = (b₀ - y₀) +ᵥ patch Λ.1 y ρ := by rw [hy_eq]
      _ = (b₀ - y₀) +ᵥ (patch Λ.1 y₀ (R_rep + ρ) ∩ Metric.ball y ρ) := by
            congr 1; ext z; simp only [patch, mem_inter_iff]
            exact ⟨fun ⟨hz, hzr⟩ ↦ ⟨⟨hz, hball_y hzr⟩, hzr⟩, fun ⟨⟨hz, _⟩, hzr⟩ ↦ ⟨hz, hzr⟩⟩
      _ = ((b₀ - y₀) +ᵥ patch Λ.1 y₀ (R_rep + ρ)) ∩ ((b₀ - y₀) +ᵥ Metric.ball y ρ) :=
            Set.vadd_set_inter
      _ = patch B.1 b₀ (R_rep + ρ) ∩ Metric.ball (t + x) ρ := by
            rw [hy₀_eq, Metric.vadd_ball, vadd_eq_add, htx]
      _ = patch B.1 (t + x) ρ := by
            ext z; simp only [patch, mem_inter_iff]
            exact ⟨fun ⟨⟨hz, _⟩, hzr⟩ ↦ ⟨hz, hzr⟩, fun ⟨hz, hzr⟩ ↦ ⟨⟨hz, hball_tx hzr⟩, hzr⟩⟩
  · obtain ⟨x, _, hx_eq⟩ := hocc y hy ρ hρ
    refine ⟨x - y, ?_⟩
    rw [← hx_eq, ← add_vadd, show (x - y) + (y - x) = 0 by abel_nf, zero_vadd,
      show x - y + y = x by abel_nf]
  · obtain ⟨t, ht⟩ := hLI.2 x hx ρ hρ
    have hx_patch : x ∈ patch B.1 x ρ := ⟨hx, mem_ball_self hρ⟩
    have htx_patch := ht ▸ (Set.vadd_mem_vadd_set (a := t) hx_patch)
    exact ⟨t + x, htx_patch.1, by rw [← ht, ← add_vadd, show (x - (t + x)) + t = 0 by abel_nf,
      zero_vadd]⟩

/-- The standard integer lattice `ℤ^d` embedded in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def intGridSet (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Set.range fun k : Fin d → ℤ ↦ WithLp.toLp 2 fun i ↦ (k i : ℝ)

lemma intGridSet_def (d : ℕ) :
    intGridSet d = Set.range fun k : Fin d → ℤ ↦ WithLp.toLp 2 fun i ↦ (k i : ℝ) := rfl

@[simp] theorem mem_intGridSet_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ intGridSet d ↔ ∃ k : Fin d → ℤ, (WithLp.toLp 2 fun i ↦ (k i : ℝ)) = x := Iff.rfl

theorem isDeloneWith_intGridSet (d : ℕ) : IsDeloneWith 1 ((d : ℝ) + 1) (intGridSet d) := by
  refine ⟨⟨zero_lt_one, ?_⟩, ⟨by positivity, fun x ↦ ?_⟩⟩
  · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h : k₁ = k₂ ↦ hne (by subst h; rfl))
    have h1 : (1 : ℝ) ≤ |(k₁ i : ℝ) - (k₂ i : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
    have h2 : |(k₁ i : ℝ) - (k₂ i : ℝ)| ≤
        dist (WithLp.toLp 2 fun j ↦ (k₁ j : ℝ)) (WithLp.toLp 2 fun j ↦ (k₂ j : ℝ)) := by
      simpa [dist_eq_norm, Real.norm_eq_abs] using
        PiLp.norm_apply_le (WithLp.toLp 2 (fun j ↦ (k₁ j : ℝ)) -
          WithLp.toLp 2 (fun j ↦ (k₂ j : ℝ))) i
    exact h1.trans h2
  · let k : Fin d → ℤ := fun i ↦ ⌊x.ofLp i⌋
    refine ⟨WithLp.toLp 2 fun i ↦ (k i : ℝ), ⟨k, rfl⟩, ?_⟩
    rw [PiLp.dist_eq_of_L2]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc
      ∑ i : Fin d, dist (x.ofLp i) (k i : ℝ) ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [Real.dist_eq, abs_sub_comm, sq_abs]
          have h0 : 0 ≤ x.ofLp i - (k i : ℝ) := sub_nonneg.mpr (Int.floor_le _)
          have h1 : x.ofLp i - (k i : ℝ) ≤ 1 := (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le
          nlinarith
      _ = (d : ℝ) := by simp
      _ ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]

/-- The standard integer lattice `ℤ^d` as a point of `DeloneSpace d 1 (d + 1)`. -/
noncomputable def intGridDelone (d : ℕ) : DeloneSpace d 1 ((d : ℝ) + 1) :=
  ⟨intGridSet d, isDeloneWith_intGridSet d⟩

/-- The local hull of the integer lattice `ℤ^d` consists solely of its translates. -/
theorem localHull_intGridDelone (d : ℕ) :
    localHull (intGridDelone d) =
      Set.range fun t : EuclideanSpace ℝ (Fin d) ↦ t +ᵥ intGridDelone d := by
  refine Subset.antisymm (fun B hB ↦ ?_) subset_closure
  choose t ht using fun n : ℕ ↦ mem_localHull_iff_forall_localClose.mp hB ((n : ℝ) + 1)
    (by positivity) (1 / ((n : ℝ) + 2)) (by positivity)
  let s : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦
    WithLp.toLp 2 fun i ↦ Int.fract ((t n).ofLp i)
  have hs_vadd : ∀ n, s n +ᵥ intGridSet d = t n +ᵥ intGridSet d := fun n ↦ by
    ext x; simp only [Set.mem_vadd_set, vadd_eq_add, mem_intGridSet_iff]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      refine ⟨WithLp.toLp 2 fun i ↦ ((k i - ⌊(t n).ofLp i⌋ : ℤ) : ℝ),
        ⟨fun i ↦ k i - ⌊(t n).ofLp i⌋, rfl⟩, ?_⟩
      ext i; simp only [PiLp.add_apply]
      have hfr := Int.floor_add_fract ((t n).ofLp i); push_cast; linarith
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      refine ⟨WithLp.toLp 2 fun i ↦ ((k i + ⌊(t n).ofLp i⌋ : ℤ) : ℝ),
        ⟨fun i ↦ k i + ⌊(t n).ofLp i⌋, rfl⟩, ?_⟩
      ext i; simp only [PiLp.add_apply]
      have hfr := Int.floor_add_fract ((t n).ofLp i); push_cast; linarith
  have hs_mem : ∀ n, s n ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((d : ℝ) + 1) :=
    fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      calc
        ∑ i : Fin d, ‖(s n).ofLp i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
          nlinarith [Int.fract_nonneg ((t n).ofLp i), Int.fract_lt_one ((t n).ofLp i)]
        _ = (d : ℝ) := by simp
        _ ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨s₀, -, φ, hφ, hφ_lim⟩ := (isCompact_closedBall 0 ((d : ℝ) + 1)).tendsto_subseq hs_mem
  have h1 : Tendsto (fun k ↦ s (φ k) +ᵥ intGridDelone d) atTop (𝓝 (s₀ +ᵥ intGridDelone d)) :=
    (continuous_vadd.comp (Continuous.prodMk_left _)).continuousAt.tendsto.comp hφ_lim
  have h2 : Tendsto (fun k ↦ s (φ k) +ᵥ intGridDelone d) atTop (𝓝 B) := by
    rw [(nhds_hasBasis_localClose B).tendsto_right_iff]
    rintro ⟨R₀, ε⟩ ⟨hR₀, hε⟩
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge R₀
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / ε)
    refine eventually_atTop.mpr ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have hφk : max N₁ N₂ ≤ φ k := hk.trans (hφ.id_le k)
    have h1' : N₁ ≤ φ k := le_trans (le_max_left _ _) hφk
    have h2' : N₂ ≤ φ k := le_trans (le_max_right _ _) hφk
    have hRle : R₀ ≤ (φ k : ℝ) + 1 := hN₁.trans (by exact_mod_cast (by omega : N₁ ≤ φ k + 1))
    have hεle : 1 / ((φ k : ℝ) + 2) ≤ ε := by
      have hlt : 1 / ε < (φ k : ℝ) + 2 := hN₂.trans_le (by exact_mod_cast (by omega : N₂ ≤ φ k + 2))
      rw [div_lt_iff₀ hε] at hlt
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (φ k : ℝ) + 2)]; linarith
    change localClose R₀ ε B.1 (s (φ k) +ᵥ intGridSet d)
    rw [hs_vadd]; exact localClose_mono hRle hεle (ht (φ k))
  exact ⟨s₀, tendsto_nhds_unique h1 h2⟩

end LocalHull

end Papers.arxiv_2609_33863
