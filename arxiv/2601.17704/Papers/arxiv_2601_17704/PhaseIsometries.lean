module

/- Source paper attribution (adapted work):
Title: A variant of Tingley's problem for positive unit spheres of continuous functions
that vanish at infinity
Authors: Kazuki Ezumi, Min-Ruei Lin, Takeshi Miura
Source: arXiv:2601.17704 (https://arxiv.org/abs/2601.17704)
Journal/DOI: J. Math. Anal. Appl. (2026-11-01), https://doi.org/10.1016/j.jmaa.2026.130766
Copyright: Copyright © 2026 Kazuki Ezumi, Min-Ruei Lin, Takeshi Miura
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The authors do not endorse this adapted work or its maintainers. -/

public import PaperLib.Topology.ContinuousMap.Cocompact.Density
public import Papers.arxiv_2601_17704.Isometries

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Surjective Phase-Isometries on Positive Unit Spheres of $C_0(X, \mathbb{R})$

This module defines phase-isometries between subsets of real seminormed additive groups, proves
that every phase-isometry between the canonical positive unit spheres
`NormedSpace.positiveUnitSphere C₀(X, ℝ)` and `NormedSpace.positiveUnitSphere C₀(Y, ℝ)` is an
isometry, deduces the composition representation and unique linear isometric extension for
surjective phase-isometries on $S(C_0(X))^+$, formalizes Bauer's characterization of strictly
positive functions in $C_0(X, \mathbb{R})$ via $\sigma$-compactness, and records concrete
non-vacuity and sharpness witnesses on the noncompact locally compact Hausdorff space $\mathbb{R}$
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_17704.IsPhaseIsometry`: phase-isometry predicate
  $\{\|T(a) + T(b)\|, \|T(a) - T(b)\|\} = \{\|a + b\|, \|a - b\|\}$ on subsets of seminormed
  additive commutative groups.
- `Papers.arxiv_2601_17704.isometry_of_isPhaseIsometry`: every phase-isometry
  $T \colon S(C_0(X))^+ \to S(C_0(Y))^+$ is an isometry.
- `Papers.arxiv_2601_17704.exists_homeomorph_comp_of_phaseIsometry`,
  `Papers.arxiv_2601_17704.existsUnique_linearIsometryEquiv_of_phaseIsometry`,
  `Papers.arxiv_2601_17704.exists_homeomorph_and_linearIsometryEquiv_of_phaseIsometry`:
  every surjective phase-isometry $T \colon S(C_0(X))^+ \to S(C_0(Y))^+$ is a composition
  operator $T(f) = f \circ \sigma$ for a homeomorphism $\sigma \colon Y \simeq_t X$ and extends
  uniquely to a surjective real-linear isometry
  $C_0(X, \mathbb{R}) \simeq_{\ell i} C_0(Y, \mathbb{R})$.
- `Papers.arxiv_2601_17704.exists_strictly_pos_iff_sigmaCompact`: Bauer's characterization
  that $C_0(X, \mathbb{R})$ admits a strictly positive function if and only if $X$ is
  $\sigma$-compact.
- `Papers.arxiv_2601_17704.invOneAddSq_mem_positiveUnitSphere`,
  `Papers.arxiv_2601_17704.shiftPositiveUnitSphere_isPhaseIsometry`,
  `Papers.arxiv_2601_17704.neg_fullSphere_not_comp_real`: concrete intended-domain witnesses on
  $C_0(\mathbb{R}, \mathbb{R})$ demonstrating joint hypothesis satisfiability on a noncompact
  locally compact Hausdorff space and sharpness of restricting to the positive unit sphere.

## Source correspondence

- Source file: `2508v16.tex` (`arXiv:2601.17704v1`)
- Section 4: `Papers.arxiv_2601_17704.IsPhaseIsometry`,
  `Papers.arxiv_2601_17704.IsPhaseIsometry.min_eq_min`.
- Theorem 4.1: `Papers.arxiv_2601_17704.isometry_of_isPhaseIsometry`,
  `Papers.arxiv_2601_17704.exists_homeomorph_comp_of_phaseIsometry`,
  `Papers.arxiv_2601_17704.existsUnique_linearIsometryEquiv_of_phaseIsometry`,
  `Papers.arxiv_2601_17704.exists_homeomorph_and_linearIsometryEquiv_of_phaseIsometry`.
- Section 4 Remark: `Papers.arxiv_2601_17704.exists_strictly_pos_iff_sigmaCompact`.
-/

public section

namespace Papers.arxiv_2601_17704

open Filter Metric Set ZeroAtInftyContinuousMap
open scoped Topology ZeroAtInfty

section GeneralPhaseIsometry

/-- A map `T : A → B` between subsets `A : Set E` and `B : Set F` of seminormed additive
commutative groups is a **phase-isometry** if
`{‖(T a : F) + (T b : F)‖, ‖(T a : F) - (T b : F)‖}` equals
`{‖(a : E) + (b : E)‖, ‖(a : E) - (b : E)‖}` for all `a, b : A`. -/
def IsPhaseIsometry {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {A : Set E} {B : Set F} (T : A → B) : Prop :=
  ∀ a b : A, ({‖(T a : F) + (T b : F)‖, ‖(T a : F) - (T b : F)‖} : Set ℝ) =
    {‖(a : E) + (b : E)‖, ‖(a : E) - (b : E)‖}

/-- Definitional unfolding of `Papers.arxiv_2601_17704.IsPhaseIsometry`. -/
lemma isPhaseIsometry_def {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {A : Set E} {B : Set F} (T : A → B) :
    IsPhaseIsometry T ↔
      ∀ a b : A, ({‖(T a : F) + (T b : F)‖, ‖(T a : F) - (T b : F)‖} : Set ℝ) =
        {‖(a : E) + (b : E)‖, ‖(a : E) - (b : E)‖} :=
  Iff.rfl

private lemma min_eq_min_of_pair_eq {α : Type*} [LinearOrder α] {x y u v : α}
    (h : ({x, y} : Set α) = {u, v}) : min x y = min u v := by
  have hxy_sub : ∀ z : α, z ∈ ({x, y} : Set α) ↔ z ∈ ({u, v} : Set α) := fun z ↦ by rw [h]
  rcases (hxy_sub x).mp (Or.inl rfl) with rfl | rfl
  · rcases (hxy_sub y).mp (Or.inr rfl) with rfl | rfl
    · have hv := (hxy_sub v).mpr (Or.inr rfl)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hv
      simp [hv]
    · rfl
  · rcases (hxy_sub y).mp (Or.inr rfl) with rfl | rfl
    · exact min_comm _ _
    · have hu := (hxy_sub u).mpr (Or.inl rfl)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hu
      simp [hu]

/-- Every phase-isometry preserves `min ‖a + b‖ ‖a - b‖`. -/
theorem IsPhaseIsometry.min_eq_min {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {A : Set E} {B : Set F} {T : A → B}
    (hT : IsPhaseIsometry T) (a b : A) :
    min ‖(T a : F) + (T b : F)‖ ‖(T a : F) - (T b : F)‖ =
      min ‖(a : E) + (b : E)‖ ‖(a : E) - (b : E)‖ :=
  min_eq_min_of_pair_eq (hT a b)

end GeneralPhaseIsometry

section PhaseIsometries

/-- For any two elements `f, g : NormedSpace.positiveUnitSphere C₀(K, ℝ)`,
`‖f - g‖ ≤ ‖f + g‖`. -/
theorem norm_sub_le_norm_add_of_mem_positiveUnitSphere {K : Type*} [TopologicalSpace K]
    (f g : NormedSpace.positiveUnitSphere C₀(K, ℝ)) :
    ‖(f : C₀(K, ℝ)) - (g : C₀(K, ℝ))‖ ≤ ‖(f : C₀(K, ℝ)) + (g : C₀(K, ℝ))‖ := by
  refine (norm_le (norm_nonneg _)).mpr fun t ↦ ?_
  have hf_nonneg : 0 ≤ (f : C₀(K, ℝ)) t := apply_nonneg_of_mem_positiveUnitSphere f.2 t
  have hg_nonneg : 0 ≤ (g : C₀(K, ℝ)) t := apply_nonneg_of_mem_positiveUnitSphere g.2 t
  have habs : |(f : C₀(K, ℝ)) t - (g : C₀(K, ℝ)) t| ≤ |(f : C₀(K, ℝ)) t + (g : C₀(K, ℝ)) t| := by
    rw [abs_of_nonneg (add_nonneg hf_nonneg hg_nonneg), abs_le]
    exact ⟨by linarith, by linarith⟩
  have hpt : |(f : C₀(K, ℝ)) t + (g : C₀(K, ℝ)) t| ≤ ‖(f : C₀(K, ℝ)) + (g : C₀(K, ℝ))‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_coe_le_norm ((f : C₀(K, ℝ)) + (g : C₀(K, ℝ))) t
  rw [Real.norm_eq_abs]
  exact habs.trans hpt

/-- Every phase-isometry
`T : NormedSpace.positiveUnitSphere C₀(X, ℝ) → NormedSpace.positiveUnitSphere C₀(Y, ℝ)` is an
isometry. -/
theorem isometry_of_isPhaseIsometry {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {T : NormedSpace.positiveUnitSphere C₀(X, ℝ) → NormedSpace.positiveUnitSphere C₀(Y, ℝ)}
    (hT : IsPhaseIsometry T) :
    Isometry T := by
  refine Isometry.of_dist_eq fun f g ↦ ?_
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  have h1 := norm_sub_le_norm_add_of_mem_positiveUnitSphere (T f) (T g)
  have h2 := norm_sub_le_norm_add_of_mem_positiveUnitSphere f g
  calc
    ‖(T f : C₀(Y, ℝ)) - (T g : C₀(Y, ℝ))‖
      = min ‖(T f : C₀(Y, ℝ)) + (T g : C₀(Y, ℝ))‖ ‖(T f : C₀(Y, ℝ)) - (T g : C₀(Y, ℝ))‖ :=
        (min_eq_right h1).symm
    _ = min ‖(f : C₀(X, ℝ)) + (g : C₀(X, ℝ))‖ ‖(f : C₀(X, ℝ)) - (g : C₀(X, ℝ))‖ :=
        hT.min_eq_min f g
    _ = ‖(f : C₀(X, ℝ)) - (g : C₀(X, ℝ))‖ := min_eq_right h2

/-- Every surjective phase-isometry
`T : NormedSpace.positiveUnitSphere C₀(X, ℝ) → NormedSpace.positiveUnitSphere C₀(Y, ℝ)` between
locally compact Hausdorff spaces is a composition operator `T f = f ∘ σ` induced by a
homeomorphism `σ : Y ≃ₜ X`. -/
theorem exists_homeomorph_comp_of_phaseIsometry
    {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    (T : NormedSpace.positiveUnitSphere C₀(X, ℝ) → NormedSpace.positiveUnitSphere C₀(Y, ℝ))
    (hT_phase : IsPhaseIsometry T) (hT_surj : Function.Surjective T) :
    ∃ σ : Y ≃ₜ X, ∀ f : NormedSpace.positiveUnitSphere C₀(X, ℝ),
      (T f : C₀(Y, ℝ)) = (f : C₀(X, ℝ)).comp σ.toCocompactMap :=
  exists_homeomorph_comp_of_surjective_isometry T (isometry_of_isPhaseIsometry hT_phase) hT_surj

/-- Every surjective phase-isometry
`T : NormedSpace.positiveUnitSphere C₀(X, ℝ) → NormedSpace.positiveUnitSphere C₀(Y, ℝ)` between
locally compact Hausdorff spaces extends uniquely to a surjective real-linear isometry
`C₀(X, ℝ) ≃ₗᵢ[ℝ] C₀(Y, ℝ)`. -/
theorem existsUnique_linearIsometryEquiv_of_phaseIsometry
    {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    (T : NormedSpace.positiveUnitSphere C₀(X, ℝ) → NormedSpace.positiveUnitSphere C₀(Y, ℝ))
    (hT_phase : IsPhaseIsometry T) (hT_surj : Function.Surjective T) :
    ∃! Ttilde : C₀(X, ℝ) ≃ₗᵢ[ℝ] C₀(Y, ℝ),
      ∀ f : NormedSpace.positiveUnitSphere C₀(X, ℝ),
        Ttilde (f : C₀(X, ℝ)) = (T f : C₀(Y, ℝ)) :=
  existsUnique_linearIsometryEquiv_of_isometry T (isometry_of_isPhaseIsometry hT_phase) hT_surj

/-- Every surjective phase-isometry
`T : NormedSpace.positiveUnitSphere C₀(X, ℝ) → NormedSpace.positiveUnitSphere C₀(Y, ℝ)` between
locally compact Hausdorff spaces is given by composition with a homeomorphism `σ : Y ≃ₜ X` and
extends uniquely to a surjective real-linear isometry `C₀(X, ℝ) ≃ₗᵢ[ℝ] C₀(Y, ℝ)`. -/
theorem exists_homeomorph_and_linearIsometryEquiv_of_phaseIsometry
    {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    (T : NormedSpace.positiveUnitSphere C₀(X, ℝ) → NormedSpace.positiveUnitSphere C₀(Y, ℝ))
    (hT_phase : IsPhaseIsometry T) (hT_surj : Function.Surjective T) :
    (∃ σ : Y ≃ₜ X, ∀ f : NormedSpace.positiveUnitSphere C₀(X, ℝ),
        (T f : C₀(Y, ℝ)) = (f : C₀(X, ℝ)).comp σ.toCocompactMap) ∧
      ∃! Ttilde : C₀(X, ℝ) ≃ₗᵢ[ℝ] C₀(Y, ℝ),
        ∀ f : NormedSpace.positiveUnitSphere C₀(X, ℝ),
          Ttilde (f : C₀(X, ℝ)) = (T f : C₀(Y, ℝ)) :=
  ⟨exists_homeomorph_comp_of_phaseIsometry T hT_phase hT_surj,
    existsUnique_linearIsometryEquiv_of_phaseIsometry T hT_phase hT_surj⟩

/-- Bauer's characterization: for a locally compact Hausdorff space `X`, `C₀(X, ℝ)` contains a
strictly positive function if and only if `X` is `σ`-compact. -/
theorem exists_strictly_pos_iff_sigmaCompact
    {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] :
    (∃ f : C₀(X, ℝ), ∀ x : X, 0 < f x) ↔ SigmaCompactSpace X := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun _ ↦ ?_⟩
  · let K : ℕ → Set X := fun n ↦ {x : X | (1 : ℝ) / ((n : ℝ) + 1) ≤ f x}
    have hK_comp : ∀ n : ℕ, IsCompact (K n) := by
      intro n
      set r : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
      have hr_pos : 0 < r := by positivity
      obtain ⟨L, hL_comp, hL_ball⟩ :=
        mem_cocompact.mp (zero_at_infty f (Metric.ball_mem_nhds 0 hr_pos))
      have hsub : K n ⊆ L := by
        intro x hx
        by_contra hxL
        have hlt : ‖f x‖ < r := by
          simpa only [mem_preimage, Metric.mem_ball, dist_zero_right] using hL_ball hxL
        have hle : r ≤ f x := hx
        have habs : f x ≤ ‖f x‖ := by
          rw [Real.norm_eq_abs]
          exact le_abs_self (f x)
        linarith
      exact hL_comp.of_isClosed_subset (isClosed_le continuous_const (map_continuous f)) hsub
    have hK_union : ⋃ n : ℕ, K n = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hf x)
      exact Set.mem_iUnion.mpr ⟨n, hn.le⟩
    exact SigmaCompactSpace.mk ⟨K, hK_comp, hK_union⟩
  · have hex_u : ∀ n : ℕ, ∃ u : C₀(X, ℝ),
        Set.EqOn u 1 (compactCovering X n) ∧ ∀ x : X, u x ∈ Icc (0 : ℝ) 1 := by
      intro n
      obtain ⟨u, hu_one, -, hu_Icc⟩ :=
        exists_eqOn_one_of_isCompact_subset_isOpen
          (isCompact_compactCovering X n) isOpen_univ (Set.subset_univ _)
      exact ⟨u, hu_one, hu_Icc⟩
    let u : ℕ → C₀(X, ℝ) := fun n ↦ (hex_u n).choose
    have hu_one : ∀ n : ℕ, Set.EqOn (u n) 1 (compactCovering X n) :=
      fun n ↦ (hex_u n).choose_spec.1
    have hu_Icc : ∀ n : ℕ, ∀ x : X, u n x ∈ Icc (0 : ℝ) 1 :=
      fun n ↦ (hex_u n).choose_spec.2
    have hu_norm : ∀ n : ℕ, ‖u n‖ ≤ 1 := fun n ↦
      (norm_le zero_le_one).mpr fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hu_Icc n x).1]
        exact (hu_Icc n x).2
    have hsum : Summable (fun n : ℕ ↦ (1 / 2 / 2 ^ n : ℝ) • u n) := by
      refine Summable.of_norm_bounded (summable_geometric_two' 1) fun n ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (hu_norm n)
    let f : C₀(X, ℝ) := ∑' n : ℕ, (1 / 2 / 2 ^ n : ℝ) • u n
    have hf_apply : ∀ x : X, f x = ∑' n : ℕ, (1 / 2 / 2 ^ n : ℝ) * u n x := by
      intro x
      have hev := (evalCLM (α := X) (β := ℝ) ℝ x).map_tsum hsum
      simpa only [evalCLM_apply, _root_.smul_apply, smul_eq_mul] using hev
    refine ⟨f, fun x ↦ ?_⟩
    have hx_univ : x ∈ ⋃ n : ℕ, compactCovering X n := by
      rw [iUnion_compactCovering]
      exact Set.mem_univ x
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx_univ
    have hsum_x : Summable (fun m : ℕ ↦ (1 / 2 / 2 ^ m : ℝ) * u m x) := by
      refine Summable.of_nonneg_of_le
        (fun m ↦ mul_nonneg (by positivity) (hu_Icc m x).1)
        (fun m ↦ mul_le_of_le_one_right (by positivity) (hu_Icc m x).2)
        (summable_geometric_two' 1)
    have hpos : (0 : ℝ) < (1 / 2 / 2 ^ n : ℝ) * u n x := by
      rw [hu_one n hn, Pi.one_apply, mul_one]
      positivity
    have hle : (1 / 2 / 2 ^ n : ℝ) * u n x ≤ f x := by
      rw [hf_apply x]
      exact hsum_x.le_tsum n fun m _ ↦ mul_nonneg (by positivity) (hu_Icc m x).1
    exact hpos.trans_le hle

end PhaseIsometries

section Witnesses

/-- The function `invOneAddSq : C₀(ℝ, ℝ)` (`x ↦ (1 + x^2)⁻¹`) belongs to
`NormedSpace.positiveUnitSphere C₀(ℝ, ℝ)`, witnessing nonemptiness on a noncompact locally compact
Hausdorff space. -/
theorem invOneAddSq_mem_positiveUnitSphere :
    invOneAddSq ∈ NormedSpace.positiveUnitSphere C₀(ℝ, ℝ) := by
  refine mem_positiveUnitSphere_of_mem_Icc (t₀ := (0 : ℝ)) (fun x ↦ ?_) (by simp)
  rw [invOneAddSq_apply]
  have hpos : 0 < 1 + x ^ 2 := by positivity
  exact ⟨(inv_pos.mpr hpos).le, inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])⟩

/-- Zero is not in `NormedSpace.positiveUnitSphere C₀(ℝ, ℝ)`. -/
theorem zero_notMem_positiveUnitSphere_real :
    (0 : C₀(ℝ, ℝ)) ∉ NormedSpace.positiveUnitSphere C₀(ℝ, ℝ) := by
  intro h
  have h1 : (1 : ℝ) = 0 := by rw [← norm_eq_one_of_mem_positiveUnitSphere h, norm_zero]
  exact one_ne_zero h1

/-- Translation by `1` on `ℝ` induces a non-identity map
`NormedSpace.positiveUnitSphere C₀(ℝ, ℝ) → NormedSpace.positiveUnitSphere C₀(ℝ, ℝ)` which is
simultaneously a surjective isometry and a surjective phase-isometry. -/
noncomputable def shiftPositiveUnitSphere :
    NormedSpace.positiveUnitSphere C₀(ℝ, ℝ) → NormedSpace.positiveUnitSphere C₀(ℝ, ℝ) :=
  fun f ↦
    ⟨(f : C₀(ℝ, ℝ)).comp (Homeomorph.addRight (1 : ℝ)).toCocompactMap, by
      refine (NormedSpace.mem_positiveUnitSphere_iff C₀(ℝ, ℝ)).mpr ⟨?_, ?_⟩
      · rw [norm_comp_toCocompactMap]
        exact norm_eq_one_of_mem_positiveUnitSphere f.2
      · exact ZeroAtInftyContinuousMap.le_def.mpr fun x ↦
          apply_nonneg_of_mem_positiveUnitSphere f.2 (x + 1)⟩

/-- Pointwise evaluation of `shiftPositiveUnitSphere`. -/
@[simp, grind =]
theorem shiftPositiveUnitSphere_apply
    (f : NormedSpace.positiveUnitSphere C₀(ℝ, ℝ)) (x : ℝ) :
    ((shiftPositiveUnitSphere f : NormedSpace.positiveUnitSphere C₀(ℝ, ℝ)) : C₀(ℝ, ℝ)) x =
      (f : C₀(ℝ, ℝ)) (x + 1) := by
  rfl

/-- Intended-domain joint-satisfiability witness: `shiftPositiveUnitSphere` is a non-identity
surjective isometry and surjective phase-isometry on `NormedSpace.positiveUnitSphere C₀(ℝ, ℝ)`
(where `ℝ` is noncompact, locally compact, and Hausdorff, so `C₀(ℝ, ℝ)` lacks a constant unit
function). -/
theorem shiftPositiveUnitSphere_isPhaseIsometry :
    Isometry shiftPositiveUnitSphere ∧
      Function.Surjective shiftPositiveUnitSphere ∧
      IsPhaseIsometry shiftPositiveUnitSphere ∧
      shiftPositiveUnitSphere ⟨invOneAddSq, invOneAddSq_mem_positiveUnitSphere⟩ ≠
        ⟨invOneAddSq, invOneAddSq_mem_positiveUnitSphere⟩ := by
  have hnorm_eq : ∀ g : C₀(ℝ, ℝ),
      ‖g.comp (Homeomorph.addRight (1 : ℝ)).toCocompactMap‖ = ‖g‖ :=
    fun g ↦ norm_comp_toCocompactMap g (Homeomorph.addRight (1 : ℝ))
  have hiso : Isometry shiftPositiveUnitSphere := by
    refine Isometry.of_dist_eq fun f g ↦ ?_
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have hsub : (shiftPositiveUnitSphere f : C₀(ℝ, ℝ)) - (shiftPositiveUnitSphere g : C₀(ℝ, ℝ)) =
        ((f : C₀(ℝ, ℝ)) - (g : C₀(ℝ, ℝ))).comp (Homeomorph.addRight (1 : ℝ)).toCocompactMap := by
      ext x
      rfl
    rw [hsub, hnorm_eq]
  have hsurj : Function.Surjective shiftPositiveUnitSphere := by
    intro g
    refine ⟨⟨(g : C₀(ℝ, ℝ)).comp (Homeomorph.addRight (-1 : ℝ)).toCocompactMap, by
      refine (NormedSpace.mem_positiveUnitSphere_iff C₀(ℝ, ℝ)).mpr ⟨?_, ?_⟩
      · rw [norm_comp_toCocompactMap]
        exact norm_eq_one_of_mem_positiveUnitSphere g.2
      · exact ZeroAtInftyContinuousMap.le_def.mpr fun x ↦
          apply_nonneg_of_mem_positiveUnitSphere g.2 (x + -1)⟩, ?_⟩
    ext x
    change (g : C₀(ℝ, ℝ)) (x + 1 + -1) = (g : C₀(ℝ, ℝ)) x
    simp
  have hphase : IsPhaseIsometry shiftPositiveUnitSphere := by
    intro f g
    have hadd : (shiftPositiveUnitSphere f : C₀(ℝ, ℝ)) + (shiftPositiveUnitSphere g : C₀(ℝ, ℝ)) =
        ((f : C₀(ℝ, ℝ)) + (g : C₀(ℝ, ℝ))).comp (Homeomorph.addRight (1 : ℝ)).toCocompactMap := by
      ext x
      rfl
    have hsub : (shiftPositiveUnitSphere f : C₀(ℝ, ℝ)) - (shiftPositiveUnitSphere g : C₀(ℝ, ℝ)) =
        ((f : C₀(ℝ, ℝ)) - (g : C₀(ℝ, ℝ))).comp (Homeomorph.addRight (1 : ℝ)).toCocompactMap := by
      ext x
      rfl
    rw [hadd, hsub, hnorm_eq, hnorm_eq]
  have hne : shiftPositiveUnitSphere ⟨invOneAddSq, invOneAddSq_mem_positiveUnitSphere⟩ ≠
      ⟨invOneAddSq, invOneAddSq_mem_positiveUnitSphere⟩ := by
    intro heq
    have hval := DFunLike.congr_fun (congrArg Subtype.val heq) 0
    change invOneAddSq (0 + 1) = invOneAddSq 0 at hval
    simp [invOneAddSq_apply] at hval
  exact ⟨hiso, hsurj, hphase, hne⟩

/-- Sharpness of restricting to the positive unit sphere: on the full unit sphere
`Metric.sphere (0 : C₀(ℝ, ℝ)) 1`, negation `f ↦ -f` is a surjective isometry and phase-isometry
that is not a composition operator `f ↦ f ∘ σ` for any homeomorphism `σ : ℝ ≃ₜ ℝ`. -/
theorem neg_fullSphere_not_comp_real :
    ¬ ∃ σ : ℝ ≃ₜ ℝ, ∀ f : C₀(ℝ, ℝ), ‖f‖ = 1 → -f = f.comp σ.toCocompactMap := by
  rintro ⟨σ, hσ⟩
  have hnorm : ‖invOneAddSq‖ = 1 :=
    norm_eq_one_of_mem_positiveUnitSphere invOneAddSq_mem_positiveUnitSphere
  have hval := DFunLike.congr_fun (hσ invOneAddSq hnorm) 0
  change -invOneAddSq 0 = invOneAddSq (σ 0) at hval
  have hpos : 0 < invOneAddSq (σ 0) := by
    rw [invOneAddSq_apply]
    positivity
  have hneg : (-invOneAddSq 0) = -1 := by simp [invOneAddSq_apply]
  linarith

end Witnesses

end Papers.arxiv_2601_17704
