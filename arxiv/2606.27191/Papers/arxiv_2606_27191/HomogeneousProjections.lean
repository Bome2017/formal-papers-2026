module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terence L. J. Harris, Pertti Mattila, "On
   the parabolic Hausdorff dimension of orthogonal projections", arXiv:2606.27191,
   https://arxiv.org/abs/2606.27191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27191.GrassmannianLemmas
public import Papers.arxiv_2606_27191.ParabolicFrostman

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Orthogonal Projections onto Parabolic Homogeneous Subspaces

Formalization of the main theorems of Section 4 (`main.tex`, lines 370–421) of Harris–Mattila
under standard Lean axioms (sharpness examples live in `HomogeneousSharpness`):

1. Characterization of parabolic dilation-invariant subspaces as horizontal or vertical planes.
2. `1`-Lipschitz continuity and deterministic covering lower bounds for homogeneous projections.
3. Horizontal-plane Marstrand projection theorem (`\label{projhom1}`, `main.tex:385–393`).
4. Vertical-plane parabolic projection theorem (`\label{projhom2}`, `main.tex:397–421`).

## Source correspondence

- `main.tex` (`arXiv:2606.27191`): Section 4 (`\label{Projections
  onto homogeneous subspaces}`, `lines 370–421`), and `\label{projhom2}`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2606_27191

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal InnerProductSpace

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma le_of_sq_le_sq_hp {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans (abs_of_nonneg hb ▸ sq_le_sq.mp h)

private lemma not_isHorizontalSubspace_of_isVerticalSubspace {n : ℕ}
    {V : Submodule ℝ (Euc (n + 1))} (hV : IsVerticalSubspace V) : ¬ IsHorizontalSubspace V :=
  fun hH ↦ by
    have ht := isHorizontalSubspace_iff.mp hH (verticalUnit n) (isVerticalSubspace_iff.mp hV)
    simp at ht

/-! ### 1. Parabolic Homogeneous Subspaces and Orthogonal Complements -/
section HomogeneousSubspaces

/-- A subspace of $\mathbb{P}^n$ is parabolic dilation-invariant iff it is horizontal or
vertical. -/
theorem isParabolicHomogeneous_iff_horizontal_or_vertical {n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsParabolicHomogeneous V ↔ IsHorizontalSubspace V ∨ IsVerticalSubspace V := by
  rw [isParabolicHomogeneous_iff]; refine ⟨fun hhom ↦ ?_, ?_⟩
  · by_cases hH : IsHorizontalSubspace V; · exact Or.inl hH
    right; rw [isHorizontalSubspace_iff] at hH; push Not at hH; obtain ⟨p, hpV, htp⟩ := hH
    have hdiff := V.sub_mem (hhom 2 zero_lt_two p hpV) (V.smul_mem 2 hpV)
    have hvec : parabolicDilate 2 p - (2 : ℝ) • p = (2 * timePart p) • verticalUnit n := by
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
        simp [parabolicDilate_def, mkSpaceTime_def, timePart_apply]
      ring
    have hmem := V.smul_mem (2 * timePart p)⁻¹ (hvec ▸ hdiff)
    rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero htp), one_smul] at hmem
    exact isVerticalSubspace_iff.mpr hmem
  · rintro (hH | hV) r _ p hpV
    · have htp := isHorizontalSubspace_iff.mp hH p hpV
      have hsp : parabolicDilate r p = r • p := by
        conv_rhs => rw [← mkSpaceTime_spatialPart_timePart p, htp]
        simp [parabolicDilate_def, mkSpaceTime_def, htp]
      exact hsp ▸ V.smul_mem r hpV
    · have hv := isVerticalSubspace_iff.mp hV
      have hsp : spatialIncl (spatialPart p) ∈ V := by
        have hsub := V.sub_mem hpV (V.smul_mem (timePart p) hv)
        rwa [show p - timePart p • verticalUnit n = spatialIncl (spatialPart p) by
          conv_lhs => arg 1; rw [← mkSpaceTime_spatialPart_timePart p, mkSpaceTime_def]
          exact add_sub_cancel_right _ _] at hsub
      rw [parabolicDilate_def, mkSpaceTime_def, map_smul]
      exact V.add_mem (V.smul_mem r hsp) (V.smul_mem _ hv)

/-- `Vᗮ` is horizontal iff `V` is vertical. -/
theorem isHorizontalSubspace_orthCompl_iff_isVerticalSubspace {n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsHorizontalSubspace Vᗮ ↔ IsVerticalSubspace V := by
  rw [isHorizontalSubspace_iff, isVerticalSubspace_iff]; simp_rw [← inner_verticalUnit_right]
  rw [← Submodule.mem_orthogonal (K := Vᗮ), Submodule.orthogonal_orthogonal]

/-- The orthogonal complement of any vertical subspace is horizontal. -/
theorem isHorizontalSubspace_orthCompl_of_isVerticalSubspace {n : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))} (hV : IsVerticalSubspace V) :
    IsHorizontalSubspace Vᗮ :=
  (isHorizontalSubspace_orthCompl_iff_isVerticalSubspace V).mpr hV

/-- `Vᗮ` is vertical iff `V` is horizontal. -/
theorem isVerticalSubspace_orthCompl_iff_isHorizontalSubspace {n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsVerticalSubspace Vᗮ ↔ IsHorizontalSubspace V := by
  simpa only [Submodule.orthogonal_orthogonal] using
    (isHorizontalSubspace_orthCompl_iff_isVerticalSubspace Vᗮ).symm

/-- The orthogonal complement of any horizontal subspace is vertical. -/
theorem isVerticalSubspace_orthCompl_of_isHorizontalSubspace {n : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))} (hV : IsHorizontalSubspace V) :
    IsVerticalSubspace Vᗮ :=
  (isVerticalSubspace_orthCompl_iff_isHorizontalSubspace V).mpr hV

/-- Orthogonal complementation preserves parabolic homogeneity. -/
theorem isParabolicHomogeneous_orthCompl_iff {n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsParabolicHomogeneous Vᗮ ↔ IsParabolicHomogeneous V := by
  simp only [isParabolicHomogeneous_iff_horizontal_or_vertical,
    isHorizontalSubspace_orthCompl_iff_isVerticalSubspace,
    isVerticalSubspace_orthCompl_iff_isHorizontalSubspace, or_comm]

/-- `horizontalProj n` belongs to `projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) n`. -/
theorem horizontalProj_mem_projectionGrassmannian (n : ℕ) :
    horizontalProj n ∈ projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) n := by
  rw [← horizontalPlane_starProjection_eq n, starProjection_mem_projectionGrassmannian_iff,
    ← range_spatialIncl_eq_horizontalPlane n,
    LinearMap.finrank_range_of_inj spatialIncl.injective, finrank_euclideanSpace_fin]

/-- The range of `liftHorizontalProj P` is horizontal. -/
theorem isHorizontalSubspace_range_liftHorizontalProj {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    IsHorizontalSubspace (LinearMap.range (liftHorizontalProj P).1.toLinearMap) := by
  rw [isHorizontalSubspace_iff]; rintro _ ⟨q, rfl⟩; simp [liftHorizontalProj_apply]

/-- The range of `verticalLiftProj P` is vertical. -/
theorem isVerticalSubspace_range_verticalLiftProj {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    IsVerticalSubspace (LinearMap.range (verticalLiftProj P).1.toLinearMap) := by
  rw [isVerticalSubspace_iff]; refine ⟨verticalUnit n, ?_⟩
  change (verticalLiftProj P).1 (verticalUnit n) = verticalUnit n
  simp [verticalLiftProj_apply, mkSpaceTime_def]

/-- `range (verticalLiftProj P) = range (liftHorizontalProj P) ⊔ verticalAxis n`. -/
theorem range_verticalLiftProj_eq_range_liftHorizontalProj_sup_verticalAxis {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    LinearMap.range (verticalLiftProj P).1.toLinearMap =
      LinearMap.range (liftHorizontalProj P).1.toLinearMap ⊔ verticalAxis n := by
  ext p; rw [Submodule.mem_sup]; constructor
  · rintro ⟨q, rfl⟩
    refine ⟨(liftHorizontalProj P).1 q, ⟨q, rfl⟩, timePart q • verticalUnit n,
      verticalAxis_def n ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl), ?_⟩
    change (liftHorizontalProj P).1 q + timePart q • verticalUnit n = (verticalLiftProj P).1 q
    simp [liftHorizontalProj_apply, verticalLiftProj_apply, mkSpaceTime_def]
  · rintro ⟨_, ⟨q, rfl⟩, w, hw, rfl⟩
    rw [verticalAxis_def, Submodule.mem_span_singleton] at hw; obtain ⟨c, rfl⟩ := hw
    refine ⟨mkSpaceTime (spatialPart q) c, ?_⟩
    change (verticalLiftProj P).1 (mkSpaceTime (spatialPart q) c) =
      (liftHorizontalProj P).1 q + c • verticalUnit n
    simp [verticalLiftProj_apply, liftHorizontalProj_apply, mkSpaceTime_def]

/-- The parabolic Hausdorff dimension of `range (verticalLiftProj P)` is $m + 2$. -/
theorem parabolicDim_range_verticalLiftProj {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    parabolicDim (LinearMap.range (verticalLiftProj P).1.toLinearMap :
      Set (EuclideanSpace ℝ (Fin (n + 1)))) = m + 2 := by
  have hnh := not_isHorizontalSubspace_of_isVerticalSubspace
    (isVerticalSubspace_range_verticalLiftProj P)
  rw [parabolicDim_range_of_not_isHorizontalSubspace (verticalLiftProj P) hnh,
    Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]

/-- The range of `liftHorizontalProj P` is parabolic homogeneous. -/
theorem isParabolicHomogeneous_range_liftHorizontalProj {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    IsParabolicHomogeneous (LinearMap.range (liftHorizontalProj P).1.toLinearMap) :=
  (isParabolicHomogeneous_iff_horizontal_or_vertical _).mpr
    (Or.inl (isHorizontalSubspace_range_liftHorizontalProj P))

/-- The range of `verticalLiftProj P` is parabolic homogeneous. -/
theorem isParabolicHomogeneous_range_verticalLiftProj {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    IsParabolicHomogeneous (LinearMap.range (verticalLiftProj P).1.toLinearMap) :=
  (isParabolicHomogeneous_iff_horizontal_or_vertical _).mpr
    (Or.inr (isVerticalSubspace_range_verticalLiftProj P))

/-- Orthogonal complementation sends `liftHorizontalProj P` to `verticalLiftProj P⊥`. -/
theorem orthCompl_liftHorizontalProj_eq_verticalLiftProj {n m : ℕ} (hm : m ≤ n)
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    (liftHorizontalProj P).1.orthCompl =
      (verticalLiftProj (orthComplProjEquiv n m hm P)).1 := by
  ext p : 1; rw [ContinuousLinearMap.orthCompl_apply, liftHorizontalProj_apply,
    verticalLiftProj_apply, coe_orthComplProjEquiv, ContinuousLinearMap.orthCompl_apply]
  conv_lhs => rw [← mkSpaceTime_spatialPart_timePart p, ← mkSpaceTime_sub]; simp

/-- Orthogonal complementation sends `verticalLiftProj P` to `liftHorizontalProj P⊥`. -/
theorem orthCompl_verticalLiftProj_eq_liftHorizontalProj {n m : ℕ} (hm : m ≤ n)
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    (verticalLiftProj P).1.orthCompl =
      (liftHorizontalProj (orthComplProjEquiv n m hm P)).1 := by
  ext p : 1; rw [ContinuousLinearMap.orthCompl_apply, verticalLiftProj_apply,
    liftHorizontalProj_apply, coe_orthComplProjEquiv, ContinuousLinearMap.orthCompl_apply]
  conv_lhs => rw [← mkSpaceTime_spatialPart_timePart p, ← mkSpaceTime_sub]; simp
end HomogeneousSubspaces

/-! ### 2. Lipschitz Continuity and Deterministic Projection Lower Bounds -/
section LipschitzAndDeterministic

private lemma parabolicNorm_starProjection_le_of_isParabolicHomogeneous {n : ℕ}
    {V : Submodule ℝ (Euc (n + 1))} (hV : IsParabolicHomogeneous V) (q : Euc (n + 1)) :
    parabolicNorm (V.starProjection q) ≤ parabolicNorm q := by
  have hq : q = spatialIncl (spatialPart q) + timePart q • verticalUnit n := by
    rw [← mkSpaceTime_def, mkSpaceTime_spatialPart_timePart]
  rcases (isParabolicHomogeneous_iff_horizontal_or_vertical V).mp hV with hH | hVert
  · have hPv : V.starProjection (verticalUnit n) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff V).mpr
        (isVerticalSubspace_iff.mp (isVerticalSubspace_orthCompl_of_isHorizontalSubspace hH))
    have hPq : V.starProjection q = V.starProjection (spatialIncl (spatialPart q)) := by
      conv_lhs => rw [hq, map_add, map_smul, hPv, smul_zero, add_zero]
    calc parabolicNorm (V.starProjection q) = ‖spatialPart (V.starProjection q)‖ := by
          rw [parabolicNorm_def, isHorizontalSubspace_iff.mp hH _ (V.starProjection_apply_mem q),
            abs_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
      _ ≤ ‖V.starProjection q‖ := norm_spatialPart_le _
      _ ≤ ‖spatialIncl (spatialPart q)‖ := hPq ▸ V.norm_starProjection_apply_le _
      _ ≤ parabolicNorm q := (spatialIncl.norm_map _).symm ▸ norm_spatialPart_le_parabolicNorm _
  · have hPv : V.starProjection (verticalUnit n) = verticalUnit n :=
      Submodule.starProjection_eq_self_iff.mpr (isVerticalSubspace_iff.mp hVert)
    have hPt : timePart (V.starProjection (spatialIncl (spatialPart q))) = 0 := by
      rw [← inner_verticalUnit_right, ← ContinuousLinearMap.adjoint_inner_right,
        (isSelfAdjoint_starProjection V).adjoint_eq, hPv, inner_verticalUnit_right,
        timePart_spatialIncl]
    have hPq : V.starProjection q =
        V.starProjection (spatialIncl (spatialPart q)) + timePart q • verticalUnit n := by
      conv_lhs => rw [hq, map_add, map_smul, hPv]
    have htime : timePart (V.starProjection q) = timePart q := by
      rw [hPq, map_add, map_smul, smul_eq_mul, hPt, timePart_verticalUnit, zero_add, mul_one]
    have hsp : ‖spatialPart (V.starProjection q)‖ ≤ ‖spatialPart q‖ := by
      rw [hPq, map_add, map_smul, spatialPart_verticalUnit, smul_zero, add_zero]
      exact (norm_spatialPart_le _).trans
        ((V.norm_starProjection_apply_le _).trans_eq (spatialIncl.norm_map _))
    refine le_of_sq_le_sq_hp (parabolicNorm_nonneg q) ?_
    rw [parabolicNorm_sq, parabolicNorm_sq, htime]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hsp 2]

/-- Orthogonal projection onto a parabolic homogeneous subspace is `1`-Lipschitz. -/
theorem lipschitz_toParabolic_starProjection_of_isParabolicHomogeneous {n : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))} (hV : IsParabolicHomogeneous V) :
    LipschitzWith 1 (fun p : ParabolicSpace n ↦ toParabolic n (V.starProjection p.toEuclid)) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    simpa only [NNReal.coe_one, one_mul, dist_parabolicSpace_def, toEuclid_toParabolic, ← map_sub]
      using parabolicNorm_starProjection_le_of_isParabolicHomogeneous hV (p.toEuclid - q.toEuclid)

/-- Any projection $U \in G(n + 1, k)$ with parabolic homogeneous range is `1`-Lipschitz. -/
theorem lipschitz_toParabolic_of_isParabolicHomogeneous {n k : ℕ}
    (U : projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) k)
    (hU : IsParabolicHomogeneous (LinearMap.range U.1.toLinearMap)) :
    LipschitzWith 1 (fun p : ParabolicSpace n ↦ toParabolic n (U.1 p.toEuclid)) := by
  have h := lipschitz_toParabolic_starProjection_of_isParabolicHomogeneous hU
  rwa [starProjection_range_eq_self_of_mem_projectionGrassmannian U.2] at h

/-- Any parabolic homogeneous orthogonal projection does not increase `parabolicDim`. -/
theorem parabolicDim_image_le_of_isParabolicHomogeneous {n k : ℕ}
    (U : projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) k)
    (hU : IsParabolicHomogeneous (LinearMap.range U.1.toLinearMap))
    (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    parabolicDim (U.1 '' A) ≤ parabolicDim A := by
  rw [parabolicDim_def, parabolicDim_def, show toParabolic n '' (U.1 '' A) =
    (fun p : ParabolicSpace n ↦ toParabolic n (U.1 p.toEuclid)) '' (toParabolic n '' A) by
    ext y; simp [toParabolic_def]]
  exact (lipschitz_toParabolic_of_isParabolicHomogeneous U hU).dimH_image_le _

private def hProj (n : ℕ) : projectionGrassmannian (Euc (n + 1)) n :=
  ⟨horizontalProj n, horizontalProj_mem_projectionGrassmannian n⟩

private lemma isParabolicHomogeneous_hProj (n : ℕ) :
    IsParabolicHomogeneous (LinearMap.range (hProj n).1.toLinearMap) := by
  rw [show (hProj n).1 = (horizontalPlane n).starProjection from
    (horizontalPlane_starProjection_eq n).symm, Submodule.range_starProjection]
  exact (isParabolicHomogeneous_iff_horizontal_or_vertical _).mpr
    (Or.inl ((isHorizontalSubspace_def _).mpr le_rfl))

/-- `horizontalProj n` is `1`-Lipschitz in `ParabolicSpace n`. -/
theorem lipschitz_toParabolic_horizontalProj (n : ℕ) :
    LipschitzWith 1 (fun p : ParabolicSpace n ↦ toParabolic n (horizontalProj n p.toEuclid)) :=
  lipschitz_toParabolic_of_isParabolicHomogeneous (hProj n) (isParabolicHomogeneous_hProj n)

/-- `horizontalProj n` does not increase `parabolicDim`. -/
theorem parabolicDim_horizontalProj_le {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    parabolicDim (horizontalProj n '' A) ≤ parabolicDim A :=
  parabolicDim_image_le_of_isParabolicHomogeneous (hProj n) (isParabolicHomogeneous_hProj n) A

/-- `liftHorizontalProj P` is `1`-Lipschitz in `ParabolicSpace n`. -/
theorem lipschitz_toParabolic_liftHorizontalProj {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    LipschitzWith 1
      (fun p : ParabolicSpace n ↦ toParabolic n ((liftHorizontalProj P).1 p.toEuclid)) :=
  lipschitz_toParabolic_of_isParabolicHomogeneous (liftHorizontalProj P)
    (isParabolicHomogeneous_range_liftHorizontalProj P)

/-- `liftHorizontalProj P` does not increase `parabolicDim`. -/
theorem parabolicDim_liftHorizontalProj_le {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m)
    (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    parabolicDim ((liftHorizontalProj P).1 '' A) ≤ parabolicDim A :=
  parabolicDim_image_le_of_isParabolicHomogeneous (liftHorizontalProj P)
    (isParabolicHomogeneous_range_liftHorizontalProj P) A

/-- `verticalLiftProj P` is `1`-Lipschitz in `ParabolicSpace n`. -/
theorem lipschitz_toParabolic_verticalLiftProj {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    LipschitzWith 1
      (fun p : ParabolicSpace n ↦ toParabolic n ((verticalLiftProj P).1 p.toEuclid)) :=
  lipschitz_toParabolic_of_isParabolicHomogeneous (verticalLiftProj P)
    (isParabolicHomogeneous_range_verticalLiftProj P)

/-- `verticalLiftProj P` does not increase `parabolicDim`. -/
theorem parabolicDim_verticalLiftProj_le {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m)
    (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    parabolicDim ((verticalLiftProj P).1 '' A) ≤ parabolicDim A :=
  parabolicDim_image_le_of_isParabolicHomogeneous (verticalLiftProj P)
    (isParabolicHomogeneous_range_verticalLiftProj P) A

private lemma boxIdx_bounds {M : ℕ} {δ u : ℝ} (hδ0 : 0 < δ) (hu : |u| ≤ M) :
    ⌊(u + M) / δ⌋₊ < ⌊2 * (M : ℝ) / δ⌋₊ + 1 ∧
      ∀ v : ℝ, |v| ≤ M → ⌊(v + M) / δ⌋₊ = ⌊(u + M) / δ⌋₊ → |u - v| ≤ δ := by
  have hu0 : 0 ≤ u + M := by linarith [(abs_le.mp hu).1]
  refine ⟨(Nat.floor_lt (div_nonneg hu0 hδ0.le)).mpr ?_, fun v hv heq ↦ ?_⟩
  · calc (u + M) / δ ≤ (2 * (M : ℝ)) / δ :=
          div_le_div_of_nonneg_right (by linarith [(abs_le.mp hu).2]) hδ0.le
      _ < ((⌊2 * (M : ℝ) / δ⌋₊ : ℝ) + 1) := Nat.lt_floor_add_one (2 * (M : ℝ) / δ)
      _ = ((⌊2 * (M : ℝ) / δ⌋₊ + 1 : ℕ) : ℝ) := by norm_cast
  · have hv0 : 0 ≤ v + M := by linarith [(abs_le.mp hv).1]
    have := (le_div_iff₀ hδ0).mp (Nat.floor_le (div_nonneg hu0 hδ0.le))
    have := ((div_lt_iff₀ hδ0).mp (Nat.lt_floor_add_one ((u + M) / δ))).le
    have := (le_div_iff₀ hδ0).mp (heq ▸ Nat.floor_le (div_nonneg hv0 hδ0.le))
    have := ((div_lt_iff₀ hδ0).mp (heq ▸ Nat.lt_floor_add_one ((v + M) / δ))).le
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma parabolicDim_le_add_of_boxBound {n r₀ dt M : ℕ} {C_Q : ℝ} (hCQ : 0 ≤ C_Q)
    (hdt : dt = 0 ∨ dt = 1) (U Q : Euc (n + 1) →L[ℝ] Euc (n + 1)) (hUQ : ∀ p, U p + Q p = p)
    (coords : Fin r₀ → Euc (n + 1) → ℝ)
    (hQ_bd : ∀ (δ : ℝ) (p q : Euc (n + 1)), 0 < δ → (∀ ℓ, |coords ℓ (Q (p - q))| ≤ δ) →
      (dt = 1 → |timePart (Q (p - q))| ≤ δ ^ 2) → parabolicNorm (Q (p - q)) ≤ C_Q * δ)
    (hc_lin : ∀ ℓ p q, coords ℓ (Q (p - q)) = coords ℓ (Q p) - coords ℓ (Q q))
    (A A_M : Set (Euc (n + 1))) (hAM_sub : A_M ⊆ A)
    (hAM_bd : ∀ p ∈ A_M, (∀ ℓ, |coords ℓ (Q p)| ≤ M) ∧ |timePart (Q p)| ≤ M) :
    parabolicDim A_M ≤ parabolicDim (U '' A) + ((r₀ + 2 * dt : ℕ) : ℝ≥0∞) := by
  classical
  let d := r₀ + 2 * dt
  refine tsub_le_iff_right.mp ?_; rw [parabolicDim_eq_iInf_covering (U '' A)]
  refine le_iInf₂ fun s hs_cov ↦ tsub_le_iff_right.mpr ?_
  have hsd_pos : 0 < s.1 + d := add_pos_of_pos_of_nonneg s.2 (Nat.cast_nonneg d)
  refine (parabolicDim_eq_iInf_covering A_M).trans_le ?_
  rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_add s.2.le (Nat.cast_nonneg d)]
  refine iInf₂_le (⟨s.1 + d, hsd_pos⟩ : {t : ℝ // 0 < t}) fun ε hε ↦ ?_
  let C_B := (2 * (M : ℝ) + 1) ^ (r₀ + dt) * (1 + C_Q) ^ (s.1 + d)
  have hCB_pos : 0 < C_B := by positivity
  let ε₀ := min (1 / 2) (ε / (4 * C_B)); have hε₀_pos : 0 < ε₀ := by positivity
  obtain ⟨B, hB_cov, hB_sum⟩ := hs_cov ε₀ hε₀_pos
  have hB_diam : ∀ i, parabolicEDiam (B i) ≤ 1 := fun i ↦ by
    have hi : parabolicEDiam (B i) ^ s.1 < 1 := (le_tsum _ i).trans_lt (hB_sum.trans
      (ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
        ((min_le_left _ _).trans_lt (by norm_num))))
    have h1 := ENNReal.rpow_le_rpow hi.le (inv_nonneg.mpr s.2.le)
    rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ s.2.ne', ENNReal.rpow_one, ENNReal.one_rpow] at h1
  let q := (1 / 2 : ℝ) ^ s.1; have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) s.2
  let K_geo := (1 - q)⁻¹; have hK_pos : 0 < K_geo := inv_pos.mpr (sub_pos.mpr hq1)
  let η := min 1 ((ε₀ / (2 * K_geo)) ^ (s.1)⁻¹); have hη_pos : 0 < η := by positivity
  have hη_pow : η ^ s.1 ≤ ε₀ / (2 * K_geo) :=
    (Real.rpow_le_rpow hη_pos.le (min_le_right _ _) s.2.le).trans_eq
      (by rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ s.2.ne', Real.rpow_one])
  let δ (i : ℕ) := max (parabolicEDiam (B i)).toReal (η * (1 / 2 : ℝ) ^ i)
  have hδ_pos : ∀ i, 0 < δ i := fun i ↦ lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hδ_le1 : ∀ i, δ i ≤ 1 := fun i ↦ max_le
    (((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hB_diam i))
      ENNReal.one_ne_top).mpr (hB_diam i)).trans_eq ENNReal.toReal_one)
    ((mul_le_mul (min_le_left _ _) (pow_le_one₀ (by norm_num) (by norm_num))
      (by positivity) zero_le_one).trans_eq (one_mul 1))
  let N₁ (i : ℕ) := ⌊2 * (M : ℝ) / δ i⌋₊ + 1
  let N₂ (i : ℕ) := if dt = 0 then 1 else ⌊2 * (M : ℝ) / (δ i) ^ 2⌋₊ + 1
  let Idx (i : ℕ) := (Fin r₀ → Fin (N₁ i)) × Fin (N₂ i)
  let N_tot (i : ℕ) := Fintype.card (Idx i)
  let eqv (i : ℕ) : Fin (N_tot i) ≃ Idx i := (Fintype.equivFin (Idx i)).symm
  let piece (i : ℕ) (g : Fin r₀ → Fin (N₁ i)) (j : Fin (N₂ i)) : Set (Euc (n + 1)) :=
    {p ∈ A_M | U p ∈ B i ∧ (∀ ℓ, ⌊(coords ℓ (Q p) + M) / δ i⌋₊ = (g ℓ).1) ∧
      (dt = 1 → ⌊(timePart (Q p) + M) / (δ i) ^ 2⌋₊ = j.1)}
  let B' : ℕ → Set (Euc (n + 1)) := fun k ↦ let p := Nat.unpair k
    if h : p.2 < N_tot p.1 then piece p.1 (eqv p.1 ⟨p.2, h⟩).1 (eqv p.1 ⟨p.2, h⟩).2 else ∅
  refine ⟨B', fun p hpAM ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (hB_cov ⟨p, hAM_sub hpAM, rfl⟩)
    let g : Fin r₀ → Fin (N₁ i) := fun ℓ ↦
      ⟨⌊(coords ℓ (Q p) + M) / δ i⌋₊, (boxIdx_bounds (hδ_pos i) ((hAM_bd p hpAM).1 ℓ)).1⟩
    let j : Fin (N₂ i) :=
      if h0 : dt = 0 then ⟨0, by simp [N₂, h0]⟩
      else ⟨⌊(timePart (Q p) + M) / (δ i) ^ 2⌋₊, by
        simpa [N₂, h0] using (boxIdx_bounds (sq_pos_of_pos (hδ_pos i)) (hAM_bd p hpAM).2).1⟩
    let j₀ := (eqv i).symm (g, j)
    refine mem_iUnion.mpr ⟨Nat.pair i j₀.1, ?_⟩
    have hj1 : dt = 1 → ⌊(timePart (Q p) + M) / (δ i) ^ 2⌋₊ = j.1 := fun h1 ↦ by
      dsimp only [j]; split_ifs with h0
      · exfalso; omega
      · rfl
    have hmem : p ∈ piece i g j := ⟨hpAM, hi, fun _ ↦ rfl, hj1⟩
    have hlt : j₀.1 < N_tot i := j₀.2
    have hpe : B' (Nat.pair i j₀.1) = piece i g j := by
      dsimp only [B']
      rw [Nat.unpair_pair, dite_eq_left hlt]
      change piece i ((eqv i) ((eqv i).symm (g, j))).1
        ((eqv i) ((eqv i).symm (g, j))).2 = _
      rw [Equiv.apply_symm_apply]
    rwa [hpe]
  · have hpiece_diam : ∀ i g j,
        parabolicEDiam (piece i g j) ≤ ENNReal.ofReal ((1 + C_Q) * δ i) := fun i g j ↦ by
      simp only [parabolicEDiam_def]; refine Metric.ediam_le_of_forall_dist_le ?_
      rintro _ ⟨p, ⟨hpAM, hpB, hpg, hpj⟩, rfl⟩ _ ⟨q, ⟨hqAM, hqB, hqg, hqj⟩, rfl⟩
      rw [dist_toParabolic]
      have hU_dist : parabolicNorm (U (p - q)) ≤ δ i := by
        rw [map_sub]
        have hed := parabolicEDiam_def (B i) ▸
          Metric.edist_le_ediam_of_mem (mem_image_of_mem _ hpB) (mem_image_of_mem _ hqB)
        rw [edist_dist, dist_toParabolic] at hed
        have hto := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top
          (ne_top_of_le_ne_top ENNReal.one_ne_top (hB_diam i))).mpr hed
        rw [ENNReal.toReal_ofReal (parabolicNorm_nonneg _)] at hto
        exact hto.trans (le_max_left _ _)
      have hQ_dist : parabolicNorm (Q (p - q)) ≤ C_Q * δ i := by
        refine hQ_bd (δ i) p q (hδ_pos i)
          (fun ℓ ↦ hc_lin ℓ p q ▸ (boxIdx_bounds (hδ_pos i) ((hAM_bd p hpAM).1 ℓ)).2 _
            ((hAM_bd q hqAM).1 ℓ) ((hqg ℓ).trans (hpg ℓ).symm)) fun h1 ↦ ?_
        rw [map_sub, map_sub]
        exact (boxIdx_bounds (sq_pos_of_pos (hδ_pos i)) (hAM_bd p hpAM).2).2 (timePart (Q q))
          (hAM_bd q hqAM).2 ((hqj h1).trans (hpj h1).symm)
      exact ((hUQ (p - q)).symm ▸ parabolicNorm_add_le _ _).trans
        ((add_le_add hU_dist hQ_dist).trans_eq (by ring))
    have hcard_box : ∀ r : ℝ, 0 < r → r ≤ 1 →
        ((⌊2 * (M : ℝ) / r⌋₊ + 1 : ℕ) : ℝ) ≤ (2 * (M : ℝ) + 1) / r := fun r hr0 hr1 ↦ by
      have := Nat.floor_le (show 0 ≤ 2 * (M : ℝ) / r by positivity)
      have : (1 : ℝ) ≤ 1 / r := (le_div_iff₀ hr0).mpr (by linarith)
      rw [Nat.cast_add, Nat.cast_one]
      linarith [show 2 * (M : ℝ) / r + 1 / r = (2 * (M : ℝ) + 1) / r by ring]
    have hcard_bd : ∀ i, (N_tot i : ℝ) ≤ (2 * (M : ℝ) + 1) ^ (r₀ + dt) *
        (δ i) ^ (-(d : ℝ)) := fun i ↦ by
      have hN1 : (N₁ i : ℝ) ^ r₀ ≤ (2 * (M : ℝ) + 1) ^ r₀ * (δ i) ^ (-(r₀ : ℝ)) :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (hcard_box _ (hδ_pos i) (hδ_le1 i)) r₀).trans_eq
          (by rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast (δ i) r₀,
            Real.rpow_neg (hδ_pos i).le])
      have hN2 : (N₂ i : ℝ) ≤ (2 * (M : ℝ) + 1) ^ dt * (δ i) ^ (-(2 * dt : ℝ)) := by
        rcases hdt with h0 | h1; · simp [N₂, h0]
        · have h2 := hcard_box ((δ i) ^ 2) (sq_pos_of_pos (hδ_pos i))
            (pow_le_one₀ (hδ_pos i).le (hδ_le1 i))
          simp only [N₂, h1, one_ne_zero, ↓reduceIte, pow_one, Nat.cast_one]
          refine h2.trans_eq ?_
          rw [div_eq_mul_inv, ← Real.rpow_natCast (δ i) 2, Real.rpow_neg (hδ_pos i).le]; norm_num
      have hNtot : (N_tot i : ℝ) = (N₁ i : ℝ) ^ r₀ * (N₂ i : ℝ) := by
        simp only [N_tot, Idx, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
          Nat.cast_mul, Nat.cast_pow]
      rw [hNtot]; refine (mul_le_mul hN1 hN2 (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
      rw [pow_add, mul_mul_mul_comm, ← Real.rpow_add (hδ_pos i)]; congr 2
      dsimp only [d]; push_cast; ring
    have hrow_le : ∀ i, (∑' j, parabolicEDiam (B' (Nat.pair i j)) ^ (s.1 + d)) ≤
        ENNReal.ofReal C_B * (parabolicEDiam (B i) ^ s.1 +
          ENNReal.ofReal ((η * (1 / 2 : ℝ) ^ i) ^ s.1)) := fun i ↦ by
      have hfin_sum : (∑' j, parabolicEDiam (B' (Nat.pair i j)) ^ (s.1 + d)) =
          ∑ k : Fin (N_tot i), parabolicEDiam (piece i (eqv i k).1 (eqv i k).2) ^ (s.1 + d) := by
        rw [tsum_eq_sum (s := Finset.range (N_tot i)) fun j hj ↦ by
          have hnlt : ¬ j < N_tot i := by simpa [Finset.mem_range] using hj
          simp [B', Nat.unpair_pair, hnlt, ENNReal.zero_rpow_of_pos hsd_pos],
          ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hkB : B' (Nat.pair i k.1) = piece i (eqv i k).1 (eqv i k).2 := by
          dsimp only [B']; rw [Nat.unpair_pair, dite_eq_left k.isLt]
        rw [hkB]
      rw [hfin_sum]
      calc ∑ k : Fin (N_tot i),
              parabolicEDiam (piece i (eqv i k).1 (eqv i k).2) ^ (s.1 + d)
          ≤ ∑ _ : Fin (N_tot i), (ENNReal.ofReal ((1 + C_Q) * δ i)) ^ (s.1 + d) :=
            Finset.sum_le_sum fun k _ ↦ ENNReal.rpow_le_rpow (hpiece_diam i _ _) hsd_pos.le
        _ = ENNReal.ofReal ((N_tot i : ℝ) * ((1 + C_Q) * δ i) ^ (s.1 + d)) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_natCast,
              ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal C_B * ENNReal.ofReal ((δ i) ^ s.1) := by
            rw [← ENNReal.ofReal_mul hCB_pos.le]; refine ENNReal.ofReal_le_ofReal ?_
            rw [Real.mul_rpow (by positivity) (hδ_pos i).le]
            have h1 := mul_le_mul_of_nonneg_right (hcard_bd i) (by positivity :
              0 ≤ (1 + C_Q) ^ (s.1 + d) * (δ i) ^ (s.1 + d))
            have hadd : (δ i) ^ (-(d : ℝ)) * (δ i) ^ (s.1 + d) = (δ i) ^ s.1 := by
              rw [← Real.rpow_add (hδ_pos i)]; ring_nf
            exact h1.trans_eq (by dsimp [C_B]; rw [← hadd]; ring)
        _ ≤ ENNReal.ofReal C_B * (parabolicEDiam (B i) ^ s.1 +
              ENNReal.ofReal ((η * (1 / 2 : ℝ) ^ i) ^ s.1)) := by
            gcongr
            have hmax : (δ i) ^ s.1 ≤
                (parabolicEDiam (B i)).toReal ^ s.1 + (η * (1 / 2 : ℝ) ^ i) ^ s.1 := by
              rcases le_total (parabolicEDiam (B i)).toReal (η * (1 / 2 : ℝ) ^ i) with h | h
              · calc (δ i) ^ s.1 = (η * (1 / 2 : ℝ) ^ i) ^ s.1 := by
                      rw [show δ i = η * (1 / 2 : ℝ) ^ i from max_eq_right h]
                  _ ≤ (parabolicEDiam (B i)).toReal ^ s.1 + (η * (1 / 2 : ℝ) ^ i) ^ s.1 :=
                      le_add_of_nonneg_left (by positivity)
              · calc (δ i) ^ s.1 = (parabolicEDiam (B i)).toReal ^ s.1 := by
                      rw [show δ i = (parabolicEDiam (B i)).toReal from max_eq_left h]
                  _ ≤ (parabolicEDiam (B i)).toReal ^ s.1 + (η * (1 / 2 : ℝ) ^ i) ^ s.1 :=
                      le_add_of_nonneg_right (by positivity)
            refine (ENNReal.ofReal_le_ofReal hmax).trans ?_
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg s.2.le,
              ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hB_diam i))]
    have hη_sum :
        (∑' i, ENNReal.ofReal ((η * (1 / 2 : ℝ) ^ i) ^ s.1)) ≤ ENNReal.ofReal (ε₀ / 2) := by
      have hterm : ∀ i, (η * (1 / 2 : ℝ) ^ i) ^ s.1 = η ^ s.1 * q ^ i := fun i ↦ by
        rw [Real.mul_rpow hη_pos.le (by positivity), ← Real.rpow_natCast (1 / 2 : ℝ) i,
          ← Real.rpow_mul (by norm_num), mul_comm (i : ℝ) s.1, Real.rpow_mul (by norm_num),
          Real.rpow_natCast]
      simp_rw [hterm, ENNReal.ofReal_mul (Real.rpow_nonneg hη_pos.le _), ENNReal.tsum_mul_left,
        ← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ pow_nonneg hq0.le i)
          (summable_geometric_of_lt_one hq0.le hq1), tsum_geometric_of_lt_one hq0.le hq1,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hη_pos.le _)]
      exact ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_right hη_pow hK_pos.le).trans_eq (by field_simp [hK_pos.ne']))
    calc ∑' k, parabolicEDiam (B' k) ^ (s.1 + d)
        = ∑' i, ∑' j, parabolicEDiam (B' (Nat.pair i j)) ^ (s.1 + d) := by
          rw [← Equiv.tsum_eq Nat.pairEquiv (fun k ↦ parabolicEDiam (B' k) ^ (s.1 + d)),
            tsum_prod']
          rfl
      _ ≤ ∑' i, ENNReal.ofReal C_B * (parabolicEDiam (B i) ^ s.1 +
            ENNReal.ofReal ((η * (1 / 2 : ℝ) ^ i) ^ s.1)) := tsum_le_tsum hrow_le
      _ = ENNReal.ofReal C_B * ((∑' i, parabolicEDiam (B i) ^ s.1) +
            ∑' i, ENNReal.ofReal ((η * (1 / 2 : ℝ) ^ i) ^ s.1)) := by
          simp_rw [ENNReal.tsum_mul_left, tsum_add]
      _ ≤ ENNReal.ofReal (C_B * (ε₀ + ε₀ / 2)) := by
          rw [ENNReal.ofReal_mul hCB_pos.le, ENNReal.ofReal_add hε₀_pos.le (by positivity)]
          exact mul_le_mul_right (add_le_add hB_sum.le hη_sum) _
      _ < ENNReal.ofReal ε := by
          refine (ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_
          have hε₀_le : ε₀ ≤ ε / (4 * C_B) := min_le_right _ _
          have hmul : C_B * ε₀ ≤ ε / 4 := by
            calc C_B * ε₀ ≤ C_B * (ε / (4 * C_B)) := mul_le_mul_of_nonneg_left hε₀_le hCB_pos.le
              _ = ε / 4 := by field_simp [hCB_pos.ne']
          linarith

/-- Deterministic covering lower bound for projections onto any parabolic homogeneous subspace. -/
theorem parabolicDim_image_ge_of_isParabolicHomogeneous {n k : ℕ}
    (U : projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) k)
    (hU : IsParabolicHomogeneous (LinearMap.range U.1.toLinearMap))
    (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    parabolicDim A ≤ parabolicDim (U.1 '' A) +
      parabolicDim ((LinearMap.range U.1.toLinearMap)ᗮ :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  classical
  let V := LinearMap.range U.1.toLinearMap; let Q := U.1.orthCompl
  have hQ_mem : ∀ p, Q p ∈ Vᗮ := fun p ↦ by
    rw [show Q = U.1.orthCompl from rfl,
      ← starProjection_range_eq_self_of_mem_projectionGrassmannian U.2,
      ContinuousLinearMap.starProjection_orthCompl]
    exact Vᗮ.starProjection_apply_mem p
  let A_M : ℕ → Set (Euc (n + 1)) := fun M ↦ {p ∈ A | ‖Q p‖ ≤ M}
  have hcov : A = ⋃ M : ℕ, A_M M := by
    ext p; exact ⟨fun hp ↦ mem_iUnion.mpr ⟨⌈‖Q p‖⌉₊, hp, Nat.le_ceil _⟩,
      fun h ↦ (mem_iUnion.mp h).choose_spec.1⟩
  conv_lhs => rw [hcov, parabolicDim_iUnion]
  refine iSup_le fun M ↦ ?_
  have hV_hom := (isParabolicHomogeneous_orthCompl_iff V).mpr hU
  let W := Vᗮ ⊓ horizontalPlane n; let r₀ := Module.finrank ℝ W
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr rfl)
  let coords : Fin r₀ → Euc (n + 1) → ℝ := fun ℓ v ↦ ⟪(b ℓ : Euc (n + 1)), v⟫_ℝ
  let dt : ℕ := if IsHorizontalSubspace Vᗮ then 0 else 1
  have hdt : dt = 0 ∨ dt = 1 := by dsimp [dt]; split_ifs <;> simp
  have hV_dim : parabolicDim (Vᗮ : Set (Euc (n + 1))) = ((r₀ + 2 * dt : ℕ) : ℝ≥0∞) := by
    by_cases hH : IsHorizontalSubspace Vᗮ
    · have hW : W = Vᗮ := inf_of_le_left ((isHorizontalSubspace_def _).mp hH)
      rw [parabolicDim_submodule_of_isHorizontalSubspace hH]; dsimp only [dt]
      rw [ite_eq_left hH, mul_zero, add_zero]; dsimp only [r₀]; rw [hW]
    · have := one_le_finrank_of_not_isHorizontalSubspace hH
      have : r₀ = Module.finrank ℝ Vᗮ - 1 :=
        finrank_inf_horizontalPlane_of_not_isHorizontalSubspace hH
      rw [parabolicDim_submodule_of_not_isHorizontalSubspace hH]; dsimp only [dt]
      rw [ite_eq_right hH, mul_one]; norm_cast; omega
  rw [hV_dim]
  refine parabolicDim_le_add_of_boxBound (r₀ := r₀) (dt := dt) (M := M)
    (C_Q := √((r₀ : ℝ) + 1)) (Real.sqrt_nonneg _) hdt U.1 Q (fun p ↦ by simp [Q])
    coords (fun δ p q hδ hc ht ↦ ?_)
    (fun ℓ p q ↦ by simp [coords, map_sub, inner_sub_right])
    A (A_M M) (fun _ hp ↦ hp.1) (fun p hp ↦ ⟨fun ℓ ↦ ?_, (abs_timePart_le (Q p)).trans hp.2⟩)
  · let x := Q (p - q) - ((dt : ℝ) * timePart (Q (p - q))) • verticalUnit n
    have hxW : x ∈ W := by
      refine ⟨?_, mem_horizontalPlane_iff.mpr ?_⟩
      · by_cases hH : IsHorizontalSubspace Vᗮ
        · dsimp only [x, dt]; rw [ite_eq_left hH, Nat.cast_zero, zero_mul, zero_smul, sub_zero]
          exact hQ_mem _
        · have hv := isVerticalSubspace_iff.mp
            (((isParabolicHomogeneous_iff_horizontal_or_vertical Vᗮ).mp hV_hom).resolve_left hH)
          exact Vᗮ.sub_mem (hQ_mem _) (Vᗮ.smul_mem _ hv)
      · by_cases hH : IsHorizontalSubspace Vᗮ
        · dsimp only [x, dt]
          rw [ite_eq_left hH]; simp [isHorizontalSubspace_iff.mp hH _ (hQ_mem _)]
        · dsimp only [x, dt]; rw [ite_eq_right hH]; simp
    have hx_norm : ‖x‖ ^ 2 = ∑ ℓ : Fin r₀, (coords ℓ (Q (p - q))) ^ 2 := by
      let w : ↥W := ⟨x, hxW⟩
      have hw : ‖w‖ ^ 2 = ∑ ℓ : Fin r₀, (b.repr w).ofLp ℓ ^ 2 := by
        rw [← b.repr.norm_map w, EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simp_rw [Real.norm_eq_abs, sq_abs]
        rfl
      have hrep : ∀ ℓ, (b.repr w).ofLp ℓ = coords ℓ (Q (p - q)) := fun ℓ ↦ by
        rw [b.repr_apply_apply, Submodule.coe_inner]
        have hbt : timePart (b ℓ : Euc (n + 1)) = 0 := mem_horizontalPlane_iff.mp (b ℓ).2.2
        change ⟪(b ℓ : Euc (n + 1)), Q (p - q) - _ • verticalUnit n⟫_ℝ = _
        rw [inner_sub_right, inner_smul_right, inner_verticalUnit_right, hbt, mul_zero, sub_zero]
      simpa [w, hrep] using hw
    have hsp_le : ‖spatialPart (Q (p - q))‖ ^ 2 ≤ (r₀ : ℝ) * δ ^ 2 := by
      rw [show spatialPart (Q (p - q)) = spatialPart x by simp [x, map_sub, map_smul]]
      calc ‖spatialPart x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_spatialPart_le x) 2
        _ = ∑ ℓ, (coords ℓ (Q (p - q))) ^ 2 := hx_norm
        _ ≤ ∑ _ : Fin r₀, δ ^ 2 := Finset.sum_le_sum fun ℓ _ ↦
            sq_abs (coords ℓ (Q (p - q))) ▸ pow_le_pow_left₀ (abs_nonneg _) (hc ℓ) 2
        _ = (r₀ : ℝ) * δ ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have htm_le : |timePart (Q (p - q))| ≤ δ ^ 2 := by
      by_cases hH : IsHorizontalSubspace Vᗮ
      · rw [isHorizontalSubspace_iff.mp hH _ (hQ_mem _), abs_zero]; positivity
      · exact ht (by dsimp only [dt]; rw [ite_eq_right hH])
    refine le_of_sq_le_sq_hp (by positivity) ?_
    rw [parabolicNorm_sq, mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
  · exact (abs_real_inner_le_norm _ _).trans
      (by simpa [show ‖(b ℓ : Euc (n + 1))‖ = ‖b ℓ‖ from rfl, b.orthonormal.1 ℓ] using hp.2)

/-- Subtraction form of the deterministic lower bound for homogeneous projections. -/
theorem parabolicDim_sub_orthCompl_le_of_isParabolicHomogeneous {n k : ℕ}
    (U : projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) k)
    (hU : IsParabolicHomogeneous (LinearMap.range U.1.toLinearMap))
    (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    parabolicDim A - parabolicDim ((LinearMap.range U.1.toLinearMap)ᗮ :
      Set (EuclideanSpace ℝ (Fin (n + 1)))) ≤ parabolicDim (U.1 '' A) :=
  tsub_le_iff_right.mpr (parabolicDim_image_ge_of_isParabolicHomogeneous U hU A)

private lemma ennreal_add_sub_eq_sub_sub {a : ℝ≥0∞} {n m : ℕ} (hm : m ≤ n) :
    a + (m : ℝ≥0∞) - (n : ℝ≥0∞) = a - ((n - m : ℕ) : ℝ≥0∞) := by
  have hn : (n : ℝ≥0∞) = ((n - m : ℕ) : ℝ≥0∞) + m := by rw [← Nat.cast_add, Nat.sub_add_cancel hm]
  refine le_antisymm (tsub_le_iff_right.mpr ?_) (tsub_le_iff_right.mpr ?_)
  · calc a + m ≤ (a - ((n - m : ℕ) : ℝ≥0∞) + ((n - m : ℕ) : ℝ≥0∞)) + m :=
          add_le_add_left le_tsub_add _
      _ = (a - ((n - m : ℕ) : ℝ≥0∞)) + n := by rw [add_assoc, ← hn]
  · have h1 : a + m ≤ (a + m - n) + (((n - m : ℕ) : ℝ≥0∞) + m) := by rw [← hn]; exact le_tsub_add
    rw [← add_assoc] at h1
    exact (ENNReal.add_le_add_iff_right (ENNReal.natCast_ne_top m)).mp h1

private lemma range_orthCompl_eq_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}
    (P : projectionGrassmannian E k) :
    (LinearMap.range P.1.toLinearMap)ᗮ = LinearMap.range P.1.orthCompl.toLinearMap := by
  rw [← Submodule.range_starProjection (LinearMap.range P.1.toLinearMap)ᗮ,
    ← ContinuousLinearMap.starProjection_orthCompl,
    starProjection_range_eq_self_of_mem_projectionGrassmannian P.2]

/-- Deterministic lower bound for `horizontalProj n`. -/
theorem parabolicDim_horizontalProj_ge {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    parabolicDim A ≤ parabolicDim (horizontalProj n '' A) + 2 := by
  have hrange : LinearMap.range (hProj n).1.toLinearMap = horizontalPlane n := by
    rw [show (hProj n).1 = (horizontalPlane n).starProjection from
      (horizontalPlane_starProjection_eq n).symm, Submodule.range_starProjection]
  have hvert : (LinearMap.range (hProj n).1.toLinearMap)ᗮ = verticalAxis n := by
    rw [hrange]; ext p
    simp only [Submodule.mem_orthogonal, mem_horizontalPlane_iff, mem_verticalAxis_iff]
    refine ⟨fun hp ↦ ?_, fun hp q hq ↦ by
      rw [inner_eq_spatial_add_time, hp, hq, inner_zero_right, zero_mul, add_zero]⟩
    have h0 := hp (spatialIncl (spatialPart p)) (timePart_spatialIncl _)
    rwa [inner_eq_spatial_add_time, spatialPart_spatialIncl, timePart_spatialIncl, zero_mul,
      add_zero, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
  have hnh :=
    not_isHorizontalSubspace_of_isVerticalSubspace (V := verticalAxis n)
      ((isVerticalSubspace_def _).mpr le_rfl)
  have hdim_vert : parabolicDim (verticalAxis n : Set (Euc (n + 1))) = 2 := by
    rw [parabolicDim_submodule_of_not_isHorizontalSubspace hnh, verticalAxis_def,
      finrank_span_singleton (fun h0 ↦ by simpa using congrArg norm h0)]
    norm_num
  have h := parabolicDim_image_ge_of_isParabolicHomogeneous (hProj n)
    (isParabolicHomogeneous_hProj n) A
  rwa [hvert, hdim_vert] at h

/-- Subtraction form of the deterministic lower bound for `horizontalProj n`. -/
theorem parabolicDim_sub_two_le_parabolicDim_horizontalProj {n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    parabolicDim A - 2 ≤ parabolicDim (horizontalProj n '' A) :=
  tsub_le_iff_right.mpr (parabolicDim_horizontalProj_ge A)

/-- Deterministic lower bound for horizontal $m$-plane projections. -/
theorem parabolicDim_liftHorizontalProj_ge {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m)
    (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    parabolicDim A ≤ parabolicDim ((liftHorizontalProj P).1 '' A) + ((n - m + 2 : ℕ) : ℝ≥0∞) := by
  have hm : m ≤ n := by simpa using le_finrank_of_mem_projectionGrassmannian P.2
  let Q := (orthComplProjEquiv n m hm) P
  have hQ_range : (LinearMap.range (liftHorizontalProj P).1.toLinearMap)ᗮ =
      LinearMap.range (verticalLiftProj Q).1.toLinearMap := by
    rw [range_orthCompl_eq_of_mem, orthCompl_liftHorizontalProj_eq_verticalLiftProj hm P]
  have hdimQ : parabolicDim (LinearMap.range (verticalLiftProj Q).1.toLinearMap :
      Set (Euc (n + 1))) = ((n - m + 2 : ℕ) : ℝ≥0∞) := by
    rw [parabolicDim_range_verticalLiftProj Q]; push_cast; rfl
  have h := parabolicDim_image_ge_of_isParabolicHomogeneous (liftHorizontalProj P)
    (isParabolicHomogeneous_range_liftHorizontalProj P) A
  rwa [hQ_range, hdimQ] at h

/-- Subtraction form of the deterministic lower bound for `liftHorizontalProj P`. -/
theorem parabolicDim_add_sub_le_parabolicDim_liftHorizontalProj {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m)
    (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    parabolicDim A + m - n - 2 ≤ parabolicDim ((liftHorizontalProj P).1 '' A) := by
  have hm : m ≤ n := by simpa using le_finrank_of_mem_projectionGrassmannian P.2
  rw [ennreal_add_sub_eq_sub_sub hm, tsub_tsub]
  exact tsub_le_iff_right.mpr
    (by simpa [Nat.cast_add] using parabolicDim_liftHorizontalProj_ge P A)

/-- Deterministic lower bound for vertical $(m + 1)$-plane projections. -/
theorem parabolicDim_verticalLiftProj_ge {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m)
    (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    parabolicDim A ≤ parabolicDim ((verticalLiftProj P).1 '' A) + ((n - m : ℕ) : ℝ≥0∞) := by
  have hm : m ≤ n := by simpa using le_finrank_of_mem_projectionGrassmannian P.2
  let Q := (orthComplProjEquiv n m hm) P
  have hQ_range : (LinearMap.range (verticalLiftProj P).1.toLinearMap)ᗮ =
      LinearMap.range (liftHorizontalProj Q).1.toLinearMap := by
    rw [range_orthCompl_eq_of_mem, orthCompl_verticalLiftProj_eq_liftHorizontalProj hm P]
  have hdimQ : parabolicDim (LinearMap.range (liftHorizontalProj Q).1.toLinearMap :
      Set (Euc (n + 1))) = ((n - m : ℕ) : ℝ≥0∞) :=
    parabolicDim_range_of_isHorizontalSubspace (liftHorizontalProj Q)
      (isHorizontalSubspace_range_liftHorizontalProj Q)
  have h := parabolicDim_image_ge_of_isParabolicHomogeneous (verticalLiftProj P)
    (isParabolicHomogeneous_range_verticalLiftProj P) A
  rwa [hQ_range, hdimQ] at h

/-- Subtraction form of the deterministic lower bound for `verticalLiftProj P`. -/
theorem parabolicDim_add_sub_le_parabolicDim_verticalLiftProj {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m)
    (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    parabolicDim A + m - n ≤ parabolicDim ((verticalLiftProj P).1 '' A) := by
  have hm : m ≤ n := by simpa using le_finrank_of_mem_projectionGrassmannian P.2
  rw [ennreal_add_sub_eq_sub_sub hm]
  exact tsub_le_iff_right.mpr (parabolicDim_verticalLiftProj_ge P A)
end LipschitzAndDeterministic

/-! ### 3. Horizontal-Plane Marstrand Projection Theorem -/
section HorizontalProjections

/-- On `horizontalProj n '' A`, `parabolicDim` equals `dimH (spatialPart '' A)`. -/
theorem parabolicDim_horizontalProj_eq_dimH_spatialPart {n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    parabolicDim (horizontalProj n '' A) = dimH (spatialPart '' A) := by
  have himg : horizontalProj n '' A = spatialIncl '' (spatialPart '' A) := by
    ext p; simp only [mem_image, horizontalProj_def]
    exact ⟨fun ⟨q, hq, hqp⟩ ↦ ⟨spatialPart q, ⟨q, hq, rfl⟩, hqp⟩,
      fun ⟨_, ⟨q, hq, rfl⟩, hqp⟩ ↦ ⟨q, hq, hqp⟩⟩
  have hsub : horizontalProj n '' A ⊆ (horizontalPlane n : Set (Euc (n + 1))) := by
    rw [himg]; rintro _ ⟨x, _, rfl⟩; exact mem_horizontalPlane_iff.mpr (timePart_spatialIncl x)
  rw [parabolicDim_eq_dimH_of_isHorizontalSubspace ((isHorizontalSubspace_def _).mpr le_rfl) hsub,
    himg, spatialIncl.isometry.dimH_image]

/-- On `(liftHorizontalProj P).1 '' A`, `parabolicDim` and `μH[m]` reduce to
`P.1 '' (spatialPart '' A)`. -/
theorem parabolicDim_liftHorizontalProj_eq {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m)
    (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    parabolicDim ((liftHorizontalProj P).1 '' A) = dimH (P.1 '' (spatialPart '' A)) ∧
      μH[(m : ℝ)] ((liftHorizontalProj P).1 '' A) = μH[(m : ℝ)] (P.1 '' (spatialPart '' A)) := by
  have himg : (liftHorizontalProj P).1 '' A = spatialIncl '' (P.1 '' (spatialPart '' A)) := by
    ext p; simp only [mem_image, liftHorizontalProj_apply, mkSpaceTime_def, zero_smul, add_zero]
    exact ⟨fun ⟨q, hq, hqp⟩ ↦ ⟨P.1 (spatialPart q), ⟨spatialPart q, ⟨q, hq, rfl⟩, rfl⟩, hqp⟩,
      fun ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, hqp⟩ ↦ ⟨q, hq, hqp⟩⟩
  have hsub : (liftHorizontalProj P).1 '' A ⊆
      (LinearMap.range (liftHorizontalProj P).1.toLinearMap : Set (Euc (n + 1))) := by
    rintro _ ⟨q, _, rfl⟩; exact LinearMap.mem_range_self _ q
  rw [parabolicDim_eq_dimH_of_isHorizontalSubspace
      (isHorizontalSubspace_range_liftHorizontalProj P) hsub,
    himg, spatialIncl.isometry.dimH_image,
    spatialIncl.isometry.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg m))]
  exact ⟨rfl, rfl⟩

/-- Horizontal-plane Marstrand projection theorem (dimension bound). -/
theorem projhom1_parabolicDim_ge {n m : ℕ} (hm : m ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hA : MeasurableSet A)
    (hdim : parabolicDim A ≤ m + 2) :
    ∀ᵐ P ∂(grassmannianMeasure n m hm),
      parabolicDim A - 2 ≤ parabolicDim ((liftHorizontalProj P).1 '' A) := by
  have hpi_anal : AnalyticSet (spatialPart '' A) :=
    hA.analyticSet.image_of_continuous spatialPart.continuous
  have hpi_ge : parabolicDim A - 2 ≤ dimH (spatialPart '' A) := by
    rw [← parabolicDim_horizontalProj_eq_dimH_spatialPart]
    exact parabolicDim_sub_two_le_parabolicDim_horizontalProj A
  by_cases hle : dimH (spatialPart '' A) ≤ m
  · filter_upwards [marstrand_projection_dimH_of_analyticSet hm hpi_anal hle] with P hP
    rw [(parabolicDim_liftHorizontalProj_eq P A).1, hP]; exact hpi_ge
  · push Not at hle
    filter_upwards [marstrand_projection_hausdorffMeasure_pos_of_analyticSet hm hpi_anal hle]
      with P hP
    have hm_le : (m : ℝ≥0∞) ≤ dimH (P.1 '' (spatialPart '' A)) := by
      simpa using le_dimH_of_hausdorffMeasure_ne_zero (d := (m : ℝ≥0)) (by simpa using hP.ne')
    rw [(parabolicDim_liftHorizontalProj_eq P A).1]
    exact (tsub_le_iff_right.mpr hdim).trans hm_le

/-- Horizontal-plane Marstrand projection theorem (positive Hausdorff measure). -/
theorem projhom1_hausdorffMeasure_pos {n m : ℕ} (hm : m ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hA : MeasurableSet A)
    (hdim : ((m + 2 : ℕ) : ℝ≥0∞) < parabolicDim A) :
    ∀ᵐ P ∂(grassmannianMeasure n m hm),
      0 < μH[(m : ℝ)] ((liftHorizontalProj P).1 '' A) := by
  have hpi_anal : AnalyticSet (spatialPart '' A) :=
    hA.analyticSet.image_of_continuous spatialPart.continuous
  have hpi_gt : (m : ℝ≥0∞) < dimH (spatialPart '' A) := by
    have hlt2 : (m : ℝ≥0∞) < parabolicDim A - 2 := by
      by_contra hle; push Not at hle
      have h2le : (2 : ℝ≥0∞) ≤ parabolicDim A :=
        ((le_add_self : (2 : ℝ≥0∞) ≤ (m : ℝ≥0∞) + 2).trans_eq
          (Nat.cast_add m 2).symm).trans hdim.le
      have hcontra := (tsub_add_cancel_of_le h2le).symm.trans_le (add_le_add hle le_rfl)
      exact hdim.not_ge (by simpa [Nat.cast_add] using hcontra)
    refine hlt2.trans_le ?_
    rw [← parabolicDim_horizontalProj_eq_dimH_spatialPart]
    exact parabolicDim_sub_two_le_parabolicDim_horizontalProj A
  filter_upwards [marstrand_projection_hausdorffMeasure_pos_of_analyticSet hm hpi_anal hpi_gt]
    with P hP
  rwa [(parabolicDim_liftHorizontalProj_eq P A).2]

/-- Horizontal-plane Marstrand projection theorem (positive Lebesgue measure on the range). -/
theorem projhom1_volume_pos {n m : ℕ} (hm : m ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hA : MeasurableSet A)
    (hdim : ((m + 2 : ℕ) : ℝ≥0∞) < parabolicDim A) :
    ∀ᵐ P ∂(grassmannianMeasure n m hm),
      0 < (volume : Measure (LinearMap.range (liftHorizontalProj P).1.toLinearMap))
        ((liftHorizontalProj P).1.toLinearMap.rangeRestrict '' A) := by
  filter_upwards [projhom1_hausdorffMeasure_pos hm hA hdim] with P hP
  exact (volume_range_proj_pos_iff_hausdorffMeasure_pos (liftHorizontalProj P) A).mpr hP
end HorizontalProjections

/-! ### 4. Vertical-Plane Parabolic Projection Theorem -/
section VerticalProjections

private lemma lintegral_parabolicKernel_verticalLiftProj_le {n m : ℕ} (hm : m ≤ n) {s : ℝ}
    (hs0 : 0 < s) (hsm : s < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Euc (n + 1),
      ∫⁻ P, parabolicKernel s ((verticalLiftProj P).1 p) ∂(grassmannianMeasure n m hm) ≤
        ENNReal.ofReal C * parabolicKernel s p := by
  obtain ⟨C₁, hC₁, hnorm⟩ := lintegral_grassmannian_norm_proj_rpow_neg_le hm hs0 hsm
  refine ⟨max C₁ 1 * (√2) ^ s, by positivity, fun p ↦ ?_⟩
  let γ := grassmannianMeasure n m hm; let x := spatialPart p; let t := timePart p
  have hpt : ∀ P : projectionGrassmannian (Euc n) m,
      parabolicKernel s ((verticalLiftProj P).1 p) ≤
        min (ENNReal.ofReal ‖P.1 x‖ ^ (-s)) (ENNReal.ofReal (√|t|) ^ (-s)) := fun P ↦ by
    rw [parabolicKernel_def, parabolicNorm_verticalLiftProj]
    exact le_min
      (ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal
        (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (abs_nonneg _)))) (neg_nonpos.mpr hs0.le))
      (ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))) (neg_nonpos.mpr hs0.le))
  have hle_x := (lintegral_mono fun P ↦ (hpt P).trans (min_le_left _ _)).trans (hnorm x)
  have hle_t : ∫⁻ P, parabolicKernel s ((verticalLiftProj P).1 p) ∂γ ≤
      ENNReal.ofReal (√|t|) ^ (-s) :=
    (lintegral_mono fun P ↦ (hpt P).trans (min_le_right _ _)).trans_eq
      (by rw [lintegral_const, measure_univ, mul_one])
  have hmin_le : min (ENNReal.ofReal C₁ * ENNReal.ofReal ‖x‖ ^ (-s))
        (ENNReal.ofReal (√|t|) ^ (-s)) ≤
      ENNReal.ofReal (max C₁ 1) * ENNReal.ofReal (max ‖x‖ (√|t|)) ^ (-s) := by
    have hC₁_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (max C₁ 1) :=
      ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (le_max_right _ _)
    rcases le_total ‖x‖ (√|t|) with h | h
    · rw [max_eq_right h]; exact (min_le_right _ _).trans (le_mul_of_one_le_left zero_le hC₁_le)
    · rw [max_eq_left h]
      exact (min_le_left _ _).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
  have hnorm_le : parabolicNorm p ≤ √2 * max ‖x‖ (√|t|) := by
    refine le_of_sq_le_sq_hp (by positivity) ?_
    rw [parabolicNorm_sq, mul_pow, Real.sq_sqrt zero_le_two]
    have h1 : ‖x‖ ^ 2 ≤ (max ‖x‖ (√|t|)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
    have h2 : |t| ≤ (max ‖x‖ (√|t|)) ^ 2 := (Real.sq_sqrt (abs_nonneg t)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right ‖x‖ (√|t|)) 2)
    linarith
  have hs2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hc_pos : ENNReal.ofReal ((√2) ^ s) * ENNReal.ofReal (√2) ^ (-s) = 1 := by
    rw [← ENNReal.ofReal_rpow_of_pos hs2_pos,
      ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hs2_pos).ne' ENNReal.ofReal_ne_top,
      add_neg_cancel, ENNReal.rpow_zero]
  have hrpow_le : (ENNReal.ofReal (√2) * ENNReal.ofReal (max ‖x‖ (√|t|))) ^ (-s) ≤
      parabolicKernel s p := by
    rw [← ENNReal.ofReal_mul hs2_pos.le, parabolicKernel_def]
    exact ENNReal.rpow_le_rpow_of_nonpos
      (ENNReal.ofReal_le_ofReal hnorm_le) (neg_nonpos.mpr hs0.le)
  have hmax_par : ENNReal.ofReal (max ‖x‖ (√|t|)) ^ (-s) ≤
      ENNReal.ofReal ((√2) ^ s) * parabolicKernel s p := by
    calc ENNReal.ofReal (max ‖x‖ (√|t|)) ^ (-s)
        = ENNReal.ofReal ((√2) ^ s) *
            (ENNReal.ofReal (√2) ^ (-s) * ENNReal.ofReal (max ‖x‖ (√|t|)) ^ (-s)) := by
          rw [← mul_assoc, hc_pos, one_mul]
      _ = ENNReal.ofReal ((√2) ^ s) *
            (ENNReal.ofReal (√2) * ENNReal.ofReal (max ‖x‖ (√|t|))) ^ (-s) := by
          congr 1; rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.rpow_neg,
            ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ENNReal.mul_inv (Or.inl (ENNReal.rpow_pos
              (ENNReal.ofReal_pos.mpr hs2_pos) ENNReal.ofReal_ne_top).ne')
              (Or.inl (ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofReal_ne_top))]
      _ ≤ ENNReal.ofReal ((√2) ^ s) * parabolicKernel s p := mul_le_mul_right hrpow_le _
  calc ∫⁻ P, parabolicKernel s ((verticalLiftProj P).1 p) ∂γ
      ≤ min (ENNReal.ofReal C₁ * ENNReal.ofReal ‖x‖ ^ (-s)) (ENNReal.ofReal (√|t|) ^ (-s)) :=
        le_min hle_x hle_t
    _ ≤ ENNReal.ofReal (max C₁ 1) * ENNReal.ofReal (max ‖x‖ (√|t|)) ^ (-s) := hmin_le
    _ ≤ ENNReal.ofReal (max C₁ 1) * (ENNReal.ofReal ((√2) ^ s) * parabolicKernel s p) :=
        mul_le_mul_right hmax_par _
    _ = ENNReal.ofReal (max C₁ 1 * (√2) ^ s) * parabolicKernel s p := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (le_trans zero_le_one (le_max_right _ _))]

private lemma isSupportedFiniteMeasure_map_continuous {d : ℕ}
    {A : Set (Euc d)} {μ : Measure (Euc d)} (hμ : IsSupportedFiniteMeasure A μ)
    {f : Euc d →L[ℝ] Euc d} : IsSupportedFiniteMeasure (f '' A) (μ.map f) := by
  obtain ⟨hK_comp, hKA, hA_pos, hμ_univ⟩ := isSupportedFiniteMeasure_iff.mp hμ
  have hKc : μ (Measure.support μ)ᶜ = 0 := Measure.measure_compl_support
  have hK_pos : 0 < μ (Measure.support μ) := by
    have heq : μ (Measure.support μ) = μ Set.univ := by
      conv_rhs => rw [← measure_add_measure_compl hK_comp.isClosed.measurableSet]
      rw [hKc, add_zero]
    exact hA_pos.trans_le ((measure_mono (subset_univ A)).trans_eq heq.symm)
  let K' := f '' Measure.support μ; have hK'_comp : IsCompact K' := hK_comp.image f.continuous
  have hK'c : (μ.map f) K'ᶜ = 0 := by
    rw [Measure.map_apply f.continuous.measurable hK'_comp.isClosed.measurableSet.compl]
    have hsub : f ⁻¹' K'ᶜ ⊆ (Measure.support μ)ᶜ := fun x hx hxm ↦ hx ⟨x, hxm, rfl⟩
    exact measure_mono_null hsub hKc
  have hK'_pos : 0 < (μ.map f) K' := by
    rw [Measure.map_apply f.continuous.measurable hK'_comp.isClosed.measurableSet]
    exact hK_pos.trans_le (measure_mono (subset_preimage_image f _))
  have hsupp : Measure.support (μ.map f) ⊆ K' :=
    Measure.support_subset_of_isClosed hK'_comp.isClosed (mem_ae_iff.mpr hK'c)
  exact isSupportedFiniteMeasure_iff.mpr
    ⟨hK'_comp.of_isClosed_subset Measure.isClosed_support hsupp, hsupp.trans (image_mono hKA),
      hK'_pos.trans_le (measure_mono (image_mono hKA)),
      by have : IsFiniteMeasure μ := ⟨hμ_univ⟩; exact measure_lt_top (μ.map f) Set.univ⟩

private lemma ae_ofReal_le_parabolicDim_verticalLiftProj {n m : ℕ} (hm : m ≤ n)
    {A : Set (Euc (n + 1))} (hA : MeasurableSet A) {s : ℝ} (hs0 : 0 < s) (hsm : s < m)
    (hlt : ENNReal.ofReal s < parabolicDim A) :
    ∀ᵐ P ∂(grassmannianMeasure n m hm),
      ENNReal.ofReal s ≤ parabolicDim ((verticalLiftProj P).1 '' A) := by
  have hfin : parabolicDim A ≠ ⊤ := ne_top_of_le_ne_top (parabolicDim_univ n ▸
    ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.ofNat_ne_top⟩)
    (parabolicDim_mono (subset_univ A))
  have hs_lt : s < (parabolicDim A).toReal :=
    ENNReal.toReal_ofReal hs0.le ▸ ENNReal.toReal_strict_mono hfin hlt
  let α := (s + (parabolicDim A).toReal) / 2; have hsα : s < α := by dsimp [α]; linarith
  have hα_lt : ENNReal.ofReal α < parabolicDim A := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff (hs0.trans hs_lt)).mpr (by dsimp [α]; linarith)
  obtain ⟨μ, hμ, hgrowth⟩ :=
    exists_isSupportedFiniteMeasure_parabolicGrowth_lt_top hA (hs0.trans hsα) hα_lt
  have hI_fin := parabolicEnergy_lt_top_of_parabolicGrowth_lt_top hμ hgrowth hs0 hsα
  have _ : IsFiniteMeasure μ := ⟨(isSupportedFiniteMeasure_iff.mp hμ).2.2.2⟩
  obtain ⟨C, _, hker_le⟩ := lintegral_parabolicKernel_verticalLiftProj_le hm hs0 hsm
  let γ := grassmannianMeasure n m hm; let Grass := projectionGrassmannian (Euc n) m
  have hevalV_cont : Continuous fun q : Grass × Euc (n + 1) ↦ (verticalLiftProj q.1).1 q.2 := by
    have hsp := isBoundedBilinearMap_apply.continuous.comp
      (((continuous_subtype_val : Continuous fun P : Grass ↦ P.1).comp continuous_fst).prodMk
        (spatialPart.continuous.comp continuous_snd))
    exact ((spatialIncl.continuous.comp hsp).add
      ((timePart.continuous.comp continuous_snd).smul
        (continuous_const : Continuous fun _ : Grass × Euc (n + 1) ↦ verticalUnit n))).congr
      fun q ↦ (mkSpaceTime_def _ _).symm.trans (verticalLiftProj_apply q.1 q.2).symm
  have hker_cont : Continuous (parabolicKernel (n := n) s) :=
    (ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp
      (continuous_parabolicNorm n))).congr fun _ ↦ (parabolicKernel_def _ _).symm
  let Φ (P : Grass) (p q : Euc (n + 1)) := parabolicKernel s ((verticalLiftProj P).1 (p - q))
  have hΦ_meas : Measurable fun z : (Grass × Euc (n + 1)) × Euc (n + 1) ↦ Φ z.1.1 z.1.2 z.2 :=
    hker_cont.measurable.comp (hevalV_cont.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).sub continuous_snd))).measurable
  have hΦ_meas2 : Measurable fun z : Grass × Euc (n + 1) ↦ ∫⁻ q, Φ z.1 z.2 q ∂μ :=
    hΦ_meas.lintegral_prod_right'
  have hker_sub : Measurable fun z : Euc (n + 1) × Euc (n + 1) ↦ parabolicKernel s (z.1 - z.2) :=
    hker_cont.measurable.comp (continuous_fst.sub continuous_snd).measurable
  have hq_meas : ∀ p : Euc (n + 1), Measurable fun q ↦ parabolicKernel s (p - q) := fun p ↦
    hker_cont.measurable.comp (measurable_const.sub measurable_id)
  have hswap2 : ∀ p, ∫⁻ P, ∫⁻ q, Φ P p q ∂μ ∂γ = ∫⁻ q, ∫⁻ P, Φ P p q ∂γ ∂μ := fun p ↦
    lintegral_lintegral_swap (f := fun P q ↦ Φ P p q) (hΦ_meas.comp
      ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).measurable).aemeasurable
  have hint_γ : ∫⁻ P, ∫⁻ p, ∫⁻ q, Φ P p q ∂μ ∂μ ∂γ < ⊤ := by
    rw [lintegral_lintegral_swap hΦ_meas2.aemeasurable]; simp_rw [hswap2]
    calc ∫⁻ p, ∫⁻ q, ∫⁻ P, Φ P p q ∂γ ∂μ ∂μ
        ≤ ∫⁻ p, ∫⁻ q, ENNReal.ofReal C * parabolicKernel s (p - q) ∂μ ∂μ :=
          lintegral_mono fun p ↦ lintegral_mono fun q ↦ hker_le (p - q)
      _ = ENNReal.ofReal C * parabolicEnergy s μ := by
          have h1 : ∀ p, (∫⁻ q, ENNReal.ofReal C * parabolicKernel s (p - q) ∂μ) =
              ENNReal.ofReal C * ∫⁻ q, parabolicKernel s (p - q) ∂μ := fun p ↦
            lintegral_const_mul _ (hq_meas p)
          simp_rw [h1]
          rw [lintegral_const_mul _ hker_sub.lintegral_prod_right', parabolicEnergy_def]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI_fin
  filter_upwards [ae_lt_top hΦ_meas2.lintegral_prod_right' hint_γ.ne] with P hP_fin
  have hE_map : parabolicEnergy s (μ.map (verticalLiftProj P).1) < ⊤ := by
    rw [parabolicEnergy_def, lintegral_map hker_sub.lintegral_prod_right'
      (verticalLiftProj P).1.continuous.measurable]
    have hcongr : ∀ p, (∫⁻ v, parabolicKernel s ((verticalLiftProj P).1 p - v)
          ∂(μ.map (verticalLiftProj P).1)) = ∫⁻ q, Φ P p q ∂μ := fun p ↦ by
      rw [lintegral_map (f := fun v ↦ parabolicKernel s ((verticalLiftProj P).1 p - v))
        (hq_meas _) (verticalLiftProj P).1.continuous.measurable]
      exact lintegral_congr fun q ↦ by dsimp only [Φ]; rw [← (verticalLiftProj P).1.map_sub]
    simpa only [hcongr] using hP_fin
  exact le_parabolicDim_of_parabolicEnergy_lt_top
    (isSupportedFiniteMeasure_map_continuous hμ) hs0.le hE_map

/-- Vertical-plane parabolic projection theorem (Part 1). -/
theorem projhom2_part1 {n m : ℕ} (hm : m ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hA : MeasurableSet A)
    (hdim : parabolicDim A ≤ m) :
    ∀ᵐ P ∂(grassmannianMeasure n m hm),
      parabolicDim A ≤ parabolicDim ((verticalLiftProj P).1 '' A) := by
  rcases Nat.eq_or_lt_of_le (Nat.zero_le m) with rfl | hm1
  · refine Eventually.of_forall fun _ ↦ ?_
    rw [show parabolicDim A = 0 by simpa using hdim]; exact zero_le
  · have hae_rat : ∀ᵐ P ∂(grassmannianMeasure n m hm),
        ∀ q : ℚ, 0 < (q : ℝ) → ENNReal.ofReal (q : ℝ) < parabolicDim A →
          ENNReal.ofReal (q : ℝ) ≤ parabolicDim ((verticalLiftProj P).1 '' A) := by
      rw [ae_all_iff]; intro q
      by_cases hq : 0 < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < parabolicDim A
      · have hqm : (q : ℝ) < m :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (by simpa using hq.2.trans_le hdim)
        filter_upwards [ae_ofReal_le_parabolicDim_verticalLiftProj hm hA hq.1 hqm hq.2]
          with P hP _ _; exact hP
      · exact Eventually.of_forall fun _ h1 h2 ↦ (hq ⟨h1, h2⟩).elim
    filter_upwards [hae_rat] with P hP
    by_contra hlt; push Not at hlt
    have hA_top : parabolicDim A ≠ ⊤ := (lt_of_le_of_lt hdim (ENNReal.natCast_lt_top m)).ne
    have hPA_top : parabolicDim ((verticalLiftProj P).1 '' A) ≠ ⊤ :=
      (hlt.trans (lt_of_le_of_lt hdim (ENNReal.natCast_lt_top m))).ne
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (ENNReal.toReal_strict_mono hA_top hlt)
    have hq_pos : 0 < (q : ℝ) := lt_of_le_of_lt ENNReal.toReal_nonneg hq_lo
    have hcontra := ENNReal.toReal_mono hPA_top
      (hP q hq_pos ((ENNReal.ofReal_lt_iff_lt_toReal hq_pos.le hA_top).mpr hq_hi))
    rw [ENNReal.toReal_ofReal hq_pos.le] at hcontra; linarith

/-- Vertical-plane parabolic projection theorem (Part 1, equality form). -/
theorem projhom2_part1_eq {n m : ℕ} (hm : m ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hA : MeasurableSet A)
    (hdim : parabolicDim A ≤ m) :
    ∀ᵐ P ∂(grassmannianMeasure n m hm),
      parabolicDim ((verticalLiftProj P).1 '' A) = parabolicDim A := by
  filter_upwards [projhom2_part1 hm hA hdim] with P hP
  exact le_antisymm (parabolicDim_verticalLiftProj_le P A) hP

/-- Vertical-plane parabolic projection theorem (Part 2). -/
theorem projhom2_part2 {n m : ℕ} (hm : m ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hA : MeasurableSet A)
    (hm_le : (m : ℝ≥0∞) ≤ parabolicDim A) :
    ∀ᵐ P ∂(grassmannianMeasure n m hm),
      (m : ℝ≥0∞) ≤ parabolicDim ((verticalLiftProj P).1 '' A) := by
  rcases Nat.eq_or_lt_of_le (Nat.zero_le m) with rfl | hm1
  · exact Eventually.of_forall fun _ ↦ (Nat.cast_zero (R := ℝ≥0∞)) ▸ zero_le
  · have hae_k : ∀ᵐ P ∂(grassmannianMeasure n m hm), ∀ k : ℕ, 0 < (m : ℝ) - 1 / ((k : ℝ) + 1) →
        ENNReal.ofReal ((m : ℝ) - 1 / ((k : ℝ) + 1)) ≤
          parabolicDim ((verticalLiftProj P).1 '' A) := by
      rw [ae_all_iff]; intro k
      by_cases hk : 0 < (m : ℝ) - 1 / ((k : ℝ) + 1)
      · have hsm : (m : ℝ) - 1 / ((k : ℝ) + 1) < m := by
          linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
        have hlt : ENNReal.ofReal ((m : ℝ) - 1 / ((k : ℝ) + 1)) < parabolicDim A := by
          rw [← ENNReal.ofReal_natCast m] at hm_le
          exact ((ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr hm1)).mpr hsm).trans_le hm_le
        filter_upwards [ae_ofReal_le_parabolicDim_verticalLiftProj hm hA hk hsm hlt]
          with P hP _; exact hP
      · exact Eventually.of_forall fun _ h ↦ (hk h).elim
    filter_upwards [hae_k] with P hP
    have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (by simpa [Function.comp_def] using
        tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
    have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((m : ℝ) - 1 / ((k : ℝ) + 1)))
        atTop (𝓝 (m : ℝ≥0∞)) := by
      rw [← ENNReal.ofReal_natCast m]
      exact (ENNReal.continuous_ofReal.tendsto (m : ℝ)).comp
        (by simpa using tendsto_const_nhds.sub h0)
    refine le_of_tendsto htend ?_
    filter_upwards [h0.eventually (gt_mem_nhds (Nat.cast_pos.mpr hm1))] with k hk
    exact hP k (by linarith)

/-- Vertical-plane parabolic projection theorem (Part 3). -/
theorem projhom2_part3 {n m : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    parabolicDim A + m - n ≤ parabolicDim ((verticalLiftProj P).1 '' A) :=
  parabolicDim_add_sub_le_parabolicDim_verticalLiftProj P A
end VerticalProjections

end Papers.arxiv_2606_27191
