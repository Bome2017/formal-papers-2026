module

/-
Source paper attribution (adapted work):
This Lean 4 module is an AI-generated formalization adapted from
Sarang Sutavani and Umesh Vaidya,
"A Data-Driven Koopman-Behavioral Distance for Nonlinear Dynamical Systems",
arXiv:2609.06875 (v1, 2026), https://arxiv.org/abs/2609.06875v1.
Copyright © 2026 Sarang Sutavani, Umesh Vaidya; licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranties (see Section 5 of CC BY 4.0, Disclaimer of Warranties).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2609_06875/README.md.
-/

public import Papers.arxiv_2609_06875.Setting

/-!
# Basic Invariance Properties of Koopman-Behavioral Distances (Section III-A)

This module formalizes Section III-A, Proposition 1, truncated-SVD orthogonal invariance, and
Remark 1 of
`arXiv:2609.06875v1`, *"A Data-Driven Koopman-Behavioral Distance for Nonlinear Dynamical Systems"*
by Sarang Sutavani and Umesh Vaidya. Basic metric properties of Definition 2 are established in
`Setting`.

We prove:
* Column-reordering (`RolloutDataset.reindex`, `reindexLinearIsometryEquiv`) and invertible
  right-reparameterization invariance of empirical lifted behaviors and full-space
  Koopman-behavioral distances (`range_comp_linearEquiv`, `empiricalBehavior_reindex`,
  `koopmanBehavioralDistance_reindex`, `grassmannDistance_range_comp_linearEquiv`).
* General ambient left-orthogonal and right-orthogonal invariance of ranges, singular values,
  dominant left singular subspaces, energy-threshold ranks, and Grassmannian distances on any
  finite-dimensional real inner product space and on `LiftedSegmentSpace L N`
  (`dominantLeftSingularSubspace_linearIsometryEquiv_comp`,
  `dominantLeftSingularSubspace_comp_linearIsometryEquiv`,
  `grassmannDistance_liftedHankelMap_left_orth`, `grassmannDistance_liftedHankelMap_right_orth`).
* Block-diagonal orthogonal invariance under common orthogonal observable-dictionary changes
  `Θ : ℝ^N ≃ₗᵢ[ℝ] ℝ^{N'}` for full, rank-`r` truncated, and energy-threshold distances
  (`blockDiagonalIsometryEquiv`, `koopmanBehavioralDistance_comp_linearIsometryEquiv`,
  `truncatedKoopmanBehavioralDistance_comp_linearIsometryEquiv`,
  `energyThresholdKoopmanBehavioralDistance_comp_linearIsometryEquiv`).
* Non-invariance witnesses for non-orthogonal invertible right and ambient coordinate changes
  (Section III-A and Remark 1: `exists_dominantLeftSingularSubspace_comp_linearEquiv_ne`,
  `exists_principalAngle_map_linearEquiv_ne`, `exists_grassmannDistance_map_linearEquiv_ne`).

All declarations reside in `namespace Papers.arxiv_2609_06875`.
-/

public section

namespace Papers.arxiv_2609_06875

open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Column Reordering and Invertible Right Reparameterization (Proposition 1) -/

section ColumnReindexing

variable {n n₁ n₂ N : ℕ} {ι ι' ι₁ ι₁' ι₂ ι₂' : Type*}
  [Fintype ι] [Fintype ι'] [Fintype ι₁] [Fintype ι₁'] [Fintype ι₂] [Fintype ι₂']

/-- Reindex the columns of a rollout dataset along an equivalence `e : ι' ≃ ι`. -/
def RolloutDataset.reindex (e : ι' ≃ ι) (D : RolloutDataset n ι) : RolloutDataset n ι' :=
  ⟨fun s' ↦ D.segment (e s')⟩

/-- Unfolding lemma for `RolloutDataset.reindex`. -/
theorem RolloutDataset.reindex_def (e : ι' ≃ ι) (D : RolloutDataset n ι) :
    D.reindex e = ⟨fun s' ↦ D.segment (e s')⟩ := (rfl)

@[simp, grind =]
theorem RolloutDataset.reindex_segment (e : ι' ≃ ι) (D : RolloutDataset n ι) (s' : ι') :
    (D.reindex e).segment s' = D.segment (e s') := (rfl)

/-- Orthogonal coordinate permutation equivalence `ℝ^{ι'} ≃ₗᵢ[ℝ] ℝ^ι` induced by `e : ι' ≃ ι`. -/
noncomputable def reindexLinearIsometryEquiv (e : ι' ≃ ι) :
    EuclideanSpace ℝ ι' ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e

/-- Unfolding lemma for `reindexLinearIsometryEquiv`. -/
theorem reindexLinearIsometryEquiv_def (e : ι' ≃ ι) :
    reindexLinearIsometryEquiv e = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e := (rfl)

@[simp, grind =]
theorem reindexLinearIsometryEquiv_apply (e : ι' ≃ ι) (w : EuclideanSpace ℝ ι') (s : ι) :
    reindexLinearIsometryEquiv e w s = w (e.symm s) := (rfl)

@[simp, grind =]
theorem reindexLinearIsometryEquiv_symm_apply (e : ι' ≃ ι) (w : EuclideanSpace ℝ ι) (s' : ι') :
    (reindexLinearIsometryEquiv e).symm w s' = w (e s') := by
  rw [reindexLinearIsometryEquiv_def, LinearIsometryEquiv.piLpCongrLeft_symm]; rfl

/-- Column reordering acts on the multi-rollout lifted Hankel operator by right composition with
the corresponding permutation isometry `reindexLinearIsometryEquiv e`. -/
theorem liftedHankelMap_reindex (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (L : ℕ) (e : ι' ≃ ι) :
    liftedHankelMap (D.reindex e) ψ L =
      (liftedHankelMap D ψ L).comp (reindexLinearIsometryEquiv e).toLinearEquiv.toLinearMap := by
  ext w p
  rw [LinearMap.comp_apply, liftedHankelMap_apply, liftedHankelMap_apply]
  dsimp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
  have hsum :
      (∑ s' : ι', w s' • stackedSegment ψ L ((D.reindex e).segment s') 0) =
        ∑ s : ι, (reindexLinearIsometryEquiv e w s) • stackedSegment ψ L (D.segment s) 0 :=
    Fintype.sum_equiv e _ _ fun s' ↦ by simp
  rw [hsum]

/-- Right composition with a linear equivalence preserves the range of a linear map
(Proposition 1). -/
theorem range_comp_linearEquiv {E E' F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid E'] [Module ℝ E'] [AddCommMonoid F] [Module ℝ F]
    (H : E →ₗ[ℝ] F) (R : E' ≃ₗ[ℝ] E) :
    LinearMap.range (H.comp R.toLinearMap) = LinearMap.range H := by
  rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]

/-- Column reordering preserves the empirical lifted finite-horizon behavior subspace
(Proposition 1). -/
@[simp, grind =]
theorem empiricalBehavior_reindex (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (L : ℕ) (e : ι' ≃ ι) :
    empiricalBehavior (D.reindex e) ψ L = empiricalBehavior D ψ L := by
  rw [empiricalBehavior_def, liftedHankelMap_reindex, range_comp_linearEquiv,
    empiricalBehavior_def]

/-- Column reordering of both datasets leaves the full-space Koopman-behavioral distance invariant
(Proposition 1). -/
@[simp, grind =]
theorem koopmanBehavioralDistance_reindex (kind : GrassmannDistanceKind)
    (D₁ : RolloutDataset n₁ ι₁) (e₁ : ι₁' ≃ ι₁)
    (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (D₂ : RolloutDataset n₂ ι₂) (e₂ : ι₂' ≃ ι₂)
    (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N)) (L : ℕ) :
    koopmanBehavioralDistance kind (D₁.reindex e₁) ψ₁ (D₂.reindex e₂) ψ₂ L =
      koopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L := by
  rw [koopmanBehavioralDistance_def, empiricalBehavior_reindex, empiricalBehavior_reindex,
    ← koopmanBehavioralDistance_def]

/-- Invertible column reparameterizations leave the Grassmannian distance between operator ranges
invariant (Proposition 1). -/
theorem grassmannDistance_range_comp_linearEquiv {E₁ E₁' E₂ E₂' F : Type*}
    [AddCommMonoid E₁] [Module ℝ E₁] [AddCommMonoid E₁'] [Module ℝ E₁']
    [AddCommMonoid E₂] [Module ℝ E₂] [AddCommMonoid E₂'] [Module ℝ E₂']
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (kind : GrassmannDistanceKind)
    (H₁ : E₁ →ₗ[ℝ] F) (R₁ : E₁' ≃ₗ[ℝ] E₁) (H₂ : E₂ →ₗ[ℝ] F) (R₂ : E₂' ≃ₗ[ℝ] E₂) :
    grassmannDistance kind (LinearMap.range (H₁.comp R₁.toLinearMap))
        (LinearMap.range (H₂.comp R₂.toLinearMap)) =
      grassmannDistance kind (LinearMap.range H₁) (LinearMap.range H₂) := by
  rw [range_comp_linearEquiv, range_comp_linearEquiv]

end ColumnReindexing

/-! ### 2. General Left- and Right-Orthogonal Invariance (Proposition 1 & SVD Truncation) -/

section RangeOrthogonalInvariance

/-- Left composition with a linear isometric equivalence maps the range of an operator along `Φ`.
-/
theorem range_linearIsometryEquiv_comp {E F F' : Type*} [AddCommMonoid E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
    (Φ : F ≃ₗᵢ[ℝ] F') (H : E →ₗ[ℝ] F) :
    LinearMap.range (Φ.toLinearEquiv.toLinearMap.comp H) =
      (LinearMap.range H).map Φ.toLinearMap := by
  rw [LinearMap.range_comp]

/-- Common ambient left-orthogonal transformations preserve the Grassmannian distance between
operator ranges (Proposition 1). -/
@[simp, grind =]
theorem grassmannDistance_range_linearIsometryEquiv_comp {E₁ E₂ F F' : Type*}
    [AddCommMonoid E₁] [Module ℝ E₁] [AddCommMonoid E₂] [Module ℝ E₂]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F']
    (kind : GrassmannDistanceKind) (Φ : F ≃ₗᵢ[ℝ] F') (H₁ : E₁ →ₗ[ℝ] F) (H₂ : E₂ →ₗ[ℝ] F) :
    grassmannDistance kind (LinearMap.range (Φ.toLinearEquiv.toLinearMap.comp H₁))
        (LinearMap.range (Φ.toLinearEquiv.toLinearMap.comp H₂)) =
      grassmannDistance kind (LinearMap.range H₁) (LinearMap.range H₂) := by
  rw [range_linearIsometryEquiv_comp, range_linearIsometryEquiv_comp,
    grassmannDistance_map_linearIsometryEquiv]

end RangeOrthogonalInvariance

section GeneralOrthogonalInvariance

variable {E E' E₁ E₁' E₂ E₂' F F' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₁'] [InnerProductSpace ℝ E₁'] [FiniteDimensional ℝ E₁']
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [NormedAddCommGroup E₂'] [InnerProductSpace ℝ E₂'] [FiniteDimensional ℝ E₂']
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F']

/-- Right composition with `V : E' ≃ₗᵢ[ℝ] E` preserves the target Gram operator `H ∘ₗ H.adjoint`.
-/
theorem comp_linearIsometryEquiv_comp_adjoint (H : E →ₗ[ℝ] F) (V : E' ≃ₗᵢ[ℝ] E) :
    (H.comp V.toLinearEquiv.toLinearMap) ∘ₗ (H.comp V.toLinearEquiv.toLinearMap).adjoint =
      H ∘ₗ H.adjoint := by
  have hVcoe : V.toLinearEquiv.toLinearMap = (V : E' →ₗ[ℝ] E) := rfl
  rw [LinearMap.adjoint_comp, hVcoe, LinearIsometryEquiv.adjoint_coe_eq_symm]
  ext x; simp

/-- Right composition with a linear isometric equivalence preserves singular values. -/
@[simp, grind =]
theorem singularValues_comp_linearIsometryEquiv_toLinearMap (H : E →ₗ[ℝ] F) (V : E' ≃ₗᵢ[ℝ] E) :
    (H.comp V.toLinearEquiv.toLinearMap).singularValues = H.singularValues := by
  change (H ∘ₗ (V : E' →ₗ[ℝ] E)).singularValues = H.singularValues
  exact LinearMap.singularValues_comp_linearIsometryEquiv H V

/-- Left composition with a linear isometric equivalence preserves singular values. -/
@[simp, grind =]
theorem singularValues_linearIsometryEquiv_toLinearMap_comp (Φ : F ≃ₗᵢ[ℝ] F') (H : E →ₗ[ℝ] F) :
    (Φ.toLinearEquiv.toLinearMap.comp H).singularValues = H.singularValues := by
  change ((Φ : F →ₗ[ℝ] F') ∘ₗ H).singularValues = H.singularValues
  exact LinearMap.singularValues_linearIsometryEquiv_comp Φ H

/-- Right orthogonal transformation preserves the dominant `r`-dimensional left singular subspace
(Section III-A). -/
theorem dominantLeftSingularSubspace_comp_linearIsometryEquiv (H : E →ₗ[ℝ] F) (V : E' ≃ₗᵢ[ℝ] E)
    (r : ℕ) :
    dominantLeftSingularSubspace (H.comp V.toLinearEquiv.toLinearMap) r =
      dominantLeftSingularSubspace H r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · rcases le_or_gt (Module.finrank ℝ F) r with hr | hr
    · rw [dominantLeftSingularSubspace_of_finrank_le _ hr0 hr,
        dominantLeftSingularSubspace_of_finrank_le _ hr0 hr]
    · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      rw [dominantLeftSingularSubspace_pos_of_lt _ hrpos hr,
        dominantLeftSingularSubspace_pos_of_lt _ hrpos hr,
        LinearMap.leftSingularSubspace_eq_pointSpectralSubspace,
        LinearMap.leftSingularSubspace_eq_pointSpectralSubspace,
        comp_linearIsometryEquiv_comp_adjoint, singularValues_comp_linearIsometryEquiv_toLinearMap]

/-- Left orthogonal transformation maps the dominant `r`-dimensional left singular subspace
equivariantly along `Φ` (Proposition 1 & Section III-A). -/
theorem dominantLeftSingularSubspace_linearIsometryEquiv_comp (Φ : F ≃ₗᵢ[ℝ] F') (H : E →ₗ[ℝ] F)
    (r : ℕ) :
    dominantLeftSingularSubspace (Φ.toLinearEquiv.toLinearMap.comp H) r =
      (dominantLeftSingularSubspace H r).map Φ.toLinearMap := by
  have hfinrank : Module.finrank ℝ F' = Module.finrank ℝ F := Φ.toLinearEquiv.finrank_eq.symm
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · rcases le_or_gt (Module.finrank ℝ F) r with hr | hr
    · rw [dominantLeftSingularSubspace_of_finrank_le _ hr0 (hfinrank ▸ hr),
        dominantLeftSingularSubspace_of_finrank_le _ hr0 hr,
        Submodule.map_top, LinearMap.range_eq_top.mpr Φ.surjective]
    · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      rw [dominantLeftSingularSubspace_pos_of_lt _ hrpos (hfinrank ▸ hr),
        dominantLeftSingularSubspace_pos_of_lt _ hrpos hr,
        LinearMap.leftSingularSubspace_eq_pointSpectralSubspace,
        LinearMap.leftSingularSubspace_eq_pointSpectralSubspace,
        singularValues_linearIsometryEquiv_toLinearMap_comp]
      have hΦcoe : Φ.toLinearEquiv.toLinearMap = (Φ : F →ₗ[ℝ] F') := rfl
      have hΦadj : LinearMap.adjoint (Φ.toLinearEquiv.toLinearMap.comp H) =
          H.adjoint.comp Φ.symm.toLinearEquiv.toLinearMap := by
        rw [LinearMap.adjoint_comp, hΦcoe, LinearIsometryEquiv.adjoint_coe_eq_symm]; rfl
      have hcomp :
          ((Φ.toLinearEquiv.toLinearMap.comp H) ∘ₗ
            LinearMap.adjoint (Φ.toLinearEquiv.toLinearMap.comp H)) ∘ₗ
            (Φ.toLinearEquiv : F →ₗ[ℝ] F') =
          (Φ.toLinearEquiv : F →ₗ[ℝ] F') ∘ₗ (H ∘ₗ H.adjoint) := by
        rw [hΦadj]; ext x; simp
      exact (Module.End.map_pointSpectralSubspace_of_comp_eq Φ.toLinearEquiv hcomp
        (Set.Ici (H.singularValues (r - 1) ^ 2))).symm

/-- Right orthogonal transformation preserves the deterministic energy-threshold rank. -/
@[simp, grind =]
theorem energyThresholdRank_comp_linearIsometryEquiv_right (H : E →ₗ[ℝ] F) (V : E' ≃ₗᵢ[ℝ] E)
    (ρ : ℝ) :
    energyThresholdRank (H.comp V.toLinearEquiv.toLinearMap) ρ = energyThresholdRank H ρ :=
  energyThresholdRank_eq_of_singularValues_eq
    (singularValues_comp_linearIsometryEquiv_toLinearMap H V) ρ

/-- Left orthogonal transformation preserves the deterministic energy-threshold rank. -/
@[simp, grind =]
theorem energyThresholdRank_linearIsometryEquiv_comp_left (Φ : F ≃ₗᵢ[ℝ] F') (H : E →ₗ[ℝ] F)
    (ρ : ℝ) :
    energyThresholdRank (Φ.toLinearEquiv.toLinearMap.comp H) ρ = energyThresholdRank H ρ :=
  energyThresholdRank_eq_of_finrank_eq_of_singularValues_eq Φ.toLinearEquiv.finrank_eq.symm
    (singularValues_linearIsometryEquiv_toLinearMap_comp Φ H) ρ

/-- Independent right-orthogonal transformations preserve Grassmannian distances between dominant
left singular subspaces (Section III-A). -/
@[simp, grind =]
theorem grassmannDistance_dominantLeftSingularSubspace_comp_linearIsometryEquiv
    (kind : GrassmannDistanceKind) (H₁ : E₁ →ₗ[ℝ] F) (V₁ : E₁' ≃ₗᵢ[ℝ] E₁)
    (H₂ : E₂ →ₗ[ℝ] F) (V₂ : E₂' ≃ₗᵢ[ℝ] E₂) (r₁ r₂ : ℕ) :
    grassmannDistance kind
        (dominantLeftSingularSubspace (H₁.comp V₁.toLinearEquiv.toLinearMap) r₁)
        (dominantLeftSingularSubspace (H₂.comp V₂.toLinearEquiv.toLinearMap) r₂) =
      grassmannDistance kind (dominantLeftSingularSubspace H₁ r₁)
        (dominantLeftSingularSubspace H₂ r₂) := by
  rw [dominantLeftSingularSubspace_comp_linearIsometryEquiv,
    dominantLeftSingularSubspace_comp_linearIsometryEquiv]

/-- A common left-orthogonal ambient transformation preserves Grassmannian distances between
dominant left singular subspaces (Proposition 1 & Section III-A). -/
@[simp, grind =]
theorem grassmannDistance_dominantLeftSingularSubspace_linearIsometryEquiv_comp
    (kind : GrassmannDistanceKind) (Φ : F ≃ₗᵢ[ℝ] F')
    (H₁ : E₁ →ₗ[ℝ] F) (H₂ : E₂ →ₗ[ℝ] F) (r₁ r₂ : ℕ) :
    grassmannDistance kind
        (dominantLeftSingularSubspace (Φ.toLinearEquiv.toLinearMap.comp H₁) r₁)
        (dominantLeftSingularSubspace (Φ.toLinearEquiv.toLinearMap.comp H₂) r₂) =
      grassmannDistance kind (dominantLeftSingularSubspace H₁ r₁)
        (dominantLeftSingularSubspace H₂ r₂) := by
  rw [dominantLeftSingularSubspace_linearIsometryEquiv_comp,
    dominantLeftSingularSubspace_linearIsometryEquiv_comp,
    grassmannDistance_map_linearIsometryEquiv]

end GeneralOrthogonalInvariance

section AmbientLiftedHankelOrthogonal

variable {n n₁ n₂ N : ℕ} {ι ι' ι₁ ι₁' ι₂ ι₂' : Type*}
  [Fintype ι] [Fintype ι'] [Fintype ι₁] [Fintype ι₁'] [Fintype ι₂] [Fintype ι₂']

/-- Any ambient orthogonal transformation `Q` on `LiftedSegmentSpace L N` left-multiplied onto
`H_L(D; ψ)` maps `dominantBehavior D ψ L r` equivariantly along `Q`
(Proposition 1). -/
theorem dominantLeftSingularSubspace_liftedHankelMap_left_orth
    (D : RolloutDataset n ι) (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (L r : ℕ) (Q : LiftedSegmentSpace L N ≃ₗᵢ[ℝ] LiftedSegmentSpace L N) :
    dominantLeftSingularSubspace (Q.toLinearEquiv.toLinearMap.comp (liftedHankelMap D ψ L)) r =
      (dominantBehavior D ψ L r).map Q.toLinearMap := by
  rw [dominantLeftSingularSubspace_linearIsometryEquiv_comp, ← dominantBehavior_def]

/-- Any common ambient orthogonal transformation `Q` on `LiftedSegmentSpace L N` preserves the
full-space, rank-`r` truncated, and energy-threshold Grassmannian distances between lifted Hankel
operators `Q ∘ₗ H_L` (Proposition 1). -/
theorem grassmannDistance_liftedHankelMap_left_orth (kind : GrassmannDistanceKind)
    (D₁ : RolloutDataset n₁ ι₁) (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (D₂ : RolloutDataset n₂ ι₂) (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N))
    (L r : ℕ) (ρ : ℝ) (Q : LiftedSegmentSpace L N ≃ₗᵢ[ℝ] LiftedSegmentSpace L N) :
    let H₁' := Q.toLinearEquiv.toLinearMap.comp (liftedHankelMap D₁ ψ₁ L)
    let H₂' := Q.toLinearEquiv.toLinearMap.comp (liftedHankelMap D₂ ψ₂ L)
    grassmannDistance kind (LinearMap.range H₁') (LinearMap.range H₂') =
      koopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L ∧
    grassmannDistance kind (dominantLeftSingularSubspace H₁' r)
        (dominantLeftSingularSubspace H₂' r) =
      truncatedKoopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L r ∧
    grassmannDistance kind (dominantLeftSingularSubspace H₁' (energyThresholdRank H₁' ρ))
        (dominantLeftSingularSubspace H₂' (energyThresholdRank H₂' ρ)) =
      energyThresholdKoopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L ρ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [grassmannDistance_range_linearIsometryEquiv_comp, koopmanBehavioralDistance_def,
      empiricalBehavior_def, empiricalBehavior_def]
  · rw [grassmannDistance_dominantLeftSingularSubspace_linearIsometryEquiv_comp,
      truncatedKoopmanBehavioralDistance_def, dominantBehavior_def, dominantBehavior_def]
  · rw [energyThresholdRank_linearIsometryEquiv_comp_left,
      energyThresholdRank_linearIsometryEquiv_comp_left,
      grassmannDistance_dominantLeftSingularSubspace_linearIsometryEquiv_comp,
      energyThresholdKoopmanBehavioralDistance_def, energyThresholdBehavior_def,
      energyThresholdBehavior_def, dominantBehavior_def, dominantBehavior_def]

/-- Any right-orthogonal transformation `V : ℝ^{ι'} ≃ₗᵢ[ℝ] ℝ^ι` applied to `H_L(D; ψ)` preserves
its dominant left singular subspace and energy-threshold rank (Section III-A). -/
theorem dominantLeftSingularSubspace_liftedHankelMap_right_orth
    (D : RolloutDataset n ι) (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (L r : ℕ) (ρ : ℝ) (V : EuclideanSpace ℝ ι' ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    dominantLeftSingularSubspace ((liftedHankelMap D ψ L).comp V.toLinearEquiv.toLinearMap) r =
      dominantBehavior D ψ L r ∧
    energyThresholdRank ((liftedHankelMap D ψ L).comp V.toLinearEquiv.toLinearMap) ρ =
      energyThresholdRank (liftedHankelMap D ψ L) ρ := by
  refine ⟨?_, energyThresholdRank_comp_linearIsometryEquiv_right _ V ρ⟩
  rw [dominantBehavior_def, dominantLeftSingularSubspace_comp_linearIsometryEquiv]

/-- Independent right-orthogonal transformations `V₁, V₂` on the column spaces of `H_L(D₁; ψ₁)` and
`H_L(D₂; ψ₂)` preserve full-space, rank-`r` truncated, and energy-threshold Grassmannian distances
(Section III-A). -/
theorem grassmannDistance_liftedHankelMap_right_orth (kind : GrassmannDistanceKind)
    (D₁ : RolloutDataset n₁ ι₁) (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (V₁ : EuclideanSpace ℝ ι₁' ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι₁)
    (D₂ : RolloutDataset n₂ ι₂) (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N))
    (V₂ : EuclideanSpace ℝ ι₂' ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι₂) (L r : ℕ) (ρ : ℝ) :
    let H₁' := (liftedHankelMap D₁ ψ₁ L).comp V₁.toLinearEquiv.toLinearMap
    let H₂' := (liftedHankelMap D₂ ψ₂ L).comp V₂.toLinearEquiv.toLinearMap
    grassmannDistance kind (LinearMap.range H₁') (LinearMap.range H₂') =
      koopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L ∧
    grassmannDistance kind (dominantLeftSingularSubspace H₁' r)
        (dominantLeftSingularSubspace H₂' r) =
      truncatedKoopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L r ∧
    grassmannDistance kind (dominantLeftSingularSubspace H₁' (energyThresholdRank H₁' ρ))
        (dominantLeftSingularSubspace H₂' (energyThresholdRank H₂' ρ)) =
      energyThresholdKoopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L ρ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [grassmannDistance_range_comp_linearEquiv, koopmanBehavioralDistance_def,
      empiricalBehavior_def, empiricalBehavior_def]
  · rw [grassmannDistance_dominantLeftSingularSubspace_comp_linearIsometryEquiv,
      truncatedKoopmanBehavioralDistance_def, dominantBehavior_def, dominantBehavior_def]
  · rw [energyThresholdRank_comp_linearIsometryEquiv_right,
      energyThresholdRank_comp_linearIsometryEquiv_right,
      grassmannDistance_dominantLeftSingularSubspace_comp_linearIsometryEquiv,
      energyThresholdKoopmanBehavioralDistance_def, energyThresholdBehavior_def,
      energyThresholdBehavior_def, dominantBehavior_def, dominantBehavior_def]

end AmbientLiftedHankelOrthogonal

/-! ### 3. Block-Diagonal Orthogonal Dictionary & Dataset Reindexing Invariance -/

section BlockDiagonalAndDatasetInvariance

variable {n n₁ n₂ N N' : ℕ} {ι ι' ι₁ ι₁' ι₂ ι₂' : Type*}
  [Fintype ι] [Fintype ι'] [Fintype ι₁] [Fintype ι₁'] [Fintype ι₂] [Fintype ι₂']

/-- Block-diagonal orthogonal transformation `I_L ⊗ Θ` on `LiftedSegmentSpace L N` induced by an
orthogonal dictionary transformation `Θ : ℝ^N ≃ₗᵢ[ℝ] ℝ^{N'}`. -/
noncomputable def blockDiagonalIsometryEquiv (L : ℕ)
    (Θ : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N')) :
    LiftedSegmentSpace L N ≃ₗᵢ[ℝ] LiftedSegmentSpace L N' where
  toFun v := WithLp.toLp 2 fun p : Fin L × Fin N' ↦
    Θ (WithLp.toLp 2 fun i : Fin N ↦ v (p.1, i)) p.2
  invFun w := WithLp.toLp 2 fun p : Fin L × Fin N ↦
    Θ.symm (WithLp.toLp 2 fun j : Fin N' ↦ w (p.1, j)) p.2
  left_inv v := by
    ext ⟨k, i⟩; change Θ.symm (Θ (WithLp.toLp 2 fun m : Fin N ↦ v (k, m))) i = v (k, i)
    rw [Θ.symm_apply_apply]
  right_inv w := by
    ext ⟨k, j⟩; change Θ (Θ.symm (WithLp.toLp 2 fun m : Fin N' ↦ w (k, m))) j = w (k, j)
    rw [Θ.apply_symm_apply]
  map_add' u v := by
    ext ⟨k, j⟩
    have hadd : (WithLp.toLp 2 fun i : Fin N ↦ u (k, i) + v (k, i)) =
        (WithLp.toLp 2 fun i ↦ u (k, i)) + (WithLp.toLp 2 fun i ↦ v (k, i)) := rfl
    change Θ (WithLp.toLp 2 fun i ↦ u (k, i) + v (k, i)) j = _
    rw [hadd, map_add]; rfl
  map_smul' c v := by
    ext ⟨k, j⟩
    have hsmul : (WithLp.toLp 2 fun i : Fin N ↦ c * v (k, i)) =
        c • (WithLp.toLp 2 fun i ↦ v (k, i)) := rfl
    change Θ (WithLp.toLp 2 fun i ↦ c * v (k, i)) j = _
    rw [hsmul, map_smul]; rfl
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let sk : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i : Fin N ↦ v (k, i)
    change ∑ j : Fin N', (Θ sk j) ^ 2 = ∑ i : Fin N, (v (k, i)) ^ 2
    rw [← EuclideanSpace.real_norm_sq_eq (Θ sk), ← EuclideanSpace.real_norm_sq_eq sk, Θ.norm_map]

/-- Unfolding lemma for `blockDiagonalIsometryEquiv`. -/
theorem blockDiagonalIsometryEquiv_def (L : ℕ)
    (Θ : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N')) (v : LiftedSegmentSpace L N) :
    blockDiagonalIsometryEquiv L Θ v =
      WithLp.toLp 2 fun p : Fin L × Fin N' ↦
        Θ (WithLp.toLp 2 fun i : Fin N ↦ v (p.1, i)) p.2 := (rfl)

@[simp, grind =]
theorem blockDiagonalIsometryEquiv_apply (L : ℕ)
    (Θ : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N'))
    (v : LiftedSegmentSpace L N) (p : Fin L × Fin N') :
    blockDiagonalIsometryEquiv L Θ v p = Θ (WithLp.toLp 2 fun i : Fin N ↦ v (p.1, i)) p.2 := (rfl)

@[simp, grind =]
theorem blockDiagonalIsometryEquiv_symm (L : ℕ)
    (Θ : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N')) :
    (blockDiagonalIsometryEquiv L Θ).symm = blockDiagonalIsometryEquiv L Θ.symm := (rfl)

@[grind =]
theorem blockDiagonalIsometryEquiv_symm_apply (L : ℕ)
    (Θ : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N'))
    (w : LiftedSegmentSpace L N') (p : Fin L × Fin N) :
    (blockDiagonalIsometryEquiv L Θ).symm w p =
      Θ.symm (WithLp.toLp 2 fun j : Fin N' ↦ w (p.1, j)) p.2 := (rfl)

/-- Composing an observable dictionary with `Θ` transforms stacked length-`L` segments via
`blockDiagonalIsometryEquiv L Θ`. -/
@[simp, grind =]
theorem stackedSegment_comp_linearIsometryEquiv
    (Θ : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N'))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    stackedSegment (Θ ∘ ψ) L x t = blockDiagonalIsometryEquiv L Θ (stackedSegment ψ L x t) := by
  ext p
  rw [stackedSegment_apply, blockDiagonalIsometryEquiv_apply, Function.comp_apply]
  exact congrArg (fun z ↦ Θ z p.2) (by ext i; exact (stackedSegment_apply ψ L x t (p.1, i)).symm)

/-- Composing an observable dictionary with `Θ` left-composes `H_L` with `I_L ⊗ Θ`. -/
theorem liftedHankelMap_comp_linearIsometryEquiv (D : RolloutDataset n ι)
    (Θ : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N'))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (L : ℕ) :
    liftedHankelMap D (Θ ∘ ψ) L =
      (blockDiagonalIsometryEquiv L Θ).toLinearEquiv.toLinearMap.comp (liftedHankelMap D ψ L) := by
  ext w p
  rw [LinearMap.comp_apply, liftedHankelMap_apply, liftedHankelMap_apply]
  simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, map_sum, map_smul,
    stackedSegment_comp_linearIsometryEquiv]

/-- Composing an observable dictionary with `Θ` maps the empirical behavior along `I_L ⊗ Θ`. -/
theorem empiricalBehavior_comp_linearIsometryEquiv (D : RolloutDataset n ι)
    (Θ : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N'))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (L : ℕ) :
    empiricalBehavior D (Θ ∘ ψ) L =
      (empiricalBehavior D ψ L).map (blockDiagonalIsometryEquiv L Θ).toLinearMap := by
  rw [empiricalBehavior_def, liftedHankelMap_comp_linearIsometryEquiv,
    range_linearIsometryEquiv_comp, ← empiricalBehavior_def]

/-- A common orthogonal transformation of lifted observable coordinates leaves the full-space
Koopman-behavioral distance invariant (Proposition 1). -/
@[simp, grind =]
theorem koopmanBehavioralDistance_comp_linearIsometryEquiv (kind : GrassmannDistanceKind)
    (D₁ : RolloutDataset n₁ ι₁) (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (D₂ : RolloutDataset n₂ ι₂) (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N))
    (Θ : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N')) (L : ℕ) :
    koopmanBehavioralDistance kind D₁ (Θ ∘ ψ₁) D₂ (Θ ∘ ψ₂) L =
      koopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L := by
  rw [koopmanBehavioralDistance_def, empiricalBehavior_comp_linearIsometryEquiv,
    empiricalBehavior_comp_linearIsometryEquiv, grassmannDistance_map_linearIsometryEquiv,
    ← koopmanBehavioralDistance_def]

/-- Column permutation preserves the dominant `r`-dimensional lifted behavior. -/
@[simp, grind =]
theorem dominantBehavior_reindex (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (L r : ℕ) (e : ι' ≃ ι) :
    dominantBehavior (D.reindex e) ψ L r = dominantBehavior D ψ L r := by
  rw [dominantBehavior_def, liftedHankelMap_reindex,
    dominantLeftSingularSubspace_comp_linearIsometryEquiv, ← dominantBehavior_def]

/-- Column permutation of both datasets leaves the rank-`r` truncated distance invariant. -/
@[simp, grind =]
theorem truncatedKoopmanBehavioralDistance_reindex (kind : GrassmannDistanceKind)
    (D₁ : RolloutDataset n₁ ι₁) (e₁ : ι₁' ≃ ι₁)
    (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (D₂ : RolloutDataset n₂ ι₂) (e₂ : ι₂' ≃ ι₂)
    (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N)) (L r : ℕ) :
    truncatedKoopmanBehavioralDistance kind (D₁.reindex e₁) ψ₁ (D₂.reindex e₂) ψ₂ L r =
      truncatedKoopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L r := by
  rw [truncatedKoopmanBehavioralDistance_def, dominantBehavior_reindex, dominantBehavior_reindex,
    ← truncatedKoopmanBehavioralDistance_def]

/-- Column permutation preserves the deterministic energy-threshold rank. -/
@[simp, grind =]
theorem energyThresholdRank_reindex (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (L : ℕ) (ρ : ℝ) (e : ι' ≃ ι) :
    energyThresholdRank (liftedHankelMap (D.reindex e) ψ L) ρ =
      energyThresholdRank (liftedHankelMap D ψ L) ρ := by
  rw [liftedHankelMap_reindex, energyThresholdRank_comp_linearIsometryEquiv_right]

/-- Column permutation preserves the deterministic energy-threshold lifted behavior. -/
@[simp, grind =]
theorem energyThresholdBehavior_reindex (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (L : ℕ) (ρ : ℝ) (e : ι' ≃ ι) :
    energyThresholdBehavior (D.reindex e) ψ L ρ = energyThresholdBehavior D ψ L ρ := by
  rw [energyThresholdBehavior_def, energyThresholdRank_reindex, dominantBehavior_reindex,
    ← energyThresholdBehavior_def]

/-- Column permutation of both datasets leaves the energy-threshold distance invariant. -/
@[simp, grind =]
theorem energyThresholdKoopmanBehavioralDistance_reindex (kind : GrassmannDistanceKind)
    (D₁ : RolloutDataset n₁ ι₁) (e₁ : ι₁' ≃ ι₁)
    (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (D₂ : RolloutDataset n₂ ι₂) (e₂ : ι₂' ≃ ι₂)
    (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N)) (L : ℕ) (ρ : ℝ) :
    energyThresholdKoopmanBehavioralDistance kind (D₁.reindex e₁) ψ₁ (D₂.reindex e₂) ψ₂ L ρ =
      energyThresholdKoopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L ρ := by
  rw [energyThresholdKoopmanBehavioralDistance_def, energyThresholdBehavior_reindex,
    energyThresholdBehavior_reindex, ← energyThresholdKoopmanBehavioralDistance_def]

/-- Orthogonal transformation of the observable dictionary maps the dominant `r`-dimensional
behavior equivariantly along `blockDiagonalIsometryEquiv L Θ`. -/
theorem dominantBehavior_comp_linearIsometryEquiv (D : RolloutDataset n ι)
    (Θ : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N'))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (L r : ℕ) :
    dominantBehavior D (Θ ∘ ψ) L r =
      (dominantBehavior D ψ L r).map (blockDiagonalIsometryEquiv L Θ).toLinearMap := by
  rw [dominantBehavior_def, liftedHankelMap_comp_linearIsometryEquiv,
    dominantLeftSingularSubspace_linearIsometryEquiv_comp, ← dominantBehavior_def]

/-- Orthogonal transformation of the observable dictionary preserves the energy-threshold rank. -/
@[simp, grind =]
theorem energyThresholdRank_comp_linearIsometryEquiv (D : RolloutDataset n ι)
    (Θ : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N'))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (L : ℕ) (ρ : ℝ) :
    energyThresholdRank (liftedHankelMap D (Θ ∘ ψ) L) ρ =
      energyThresholdRank (liftedHankelMap D ψ L) ρ := by
  rw [liftedHankelMap_comp_linearIsometryEquiv, energyThresholdRank_linearIsometryEquiv_comp_left]

/-- Orthogonal transformation of the observable dictionary maps the energy-threshold behavior
equivariantly along `blockDiagonalIsometryEquiv L Θ`. -/
theorem energyThresholdBehavior_comp_linearIsometryEquiv (D : RolloutDataset n ι)
    (Θ : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N'))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (L : ℕ) (ρ : ℝ) :
    energyThresholdBehavior D (Θ ∘ ψ) L ρ =
      (energyThresholdBehavior D ψ L ρ).map (blockDiagonalIsometryEquiv L Θ).toLinearMap := by
  rw [energyThresholdBehavior_def, energyThresholdRank_comp_linearIsometryEquiv,
    dominantBehavior_comp_linearIsometryEquiv, ← energyThresholdBehavior_def]

/-- A common orthogonal transformation of lifted observable coordinates leaves the rank-`r`
truncated Koopman-behavioral distance invariant (Section III-A). -/
@[simp, grind =]
theorem truncatedKoopmanBehavioralDistance_comp_linearIsometryEquiv (kind : GrassmannDistanceKind)
    (D₁ : RolloutDataset n₁ ι₁) (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (D₂ : RolloutDataset n₂ ι₂) (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N))
    (Θ : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N')) (L r : ℕ) :
    truncatedKoopmanBehavioralDistance kind D₁ (Θ ∘ ψ₁) D₂ (Θ ∘ ψ₂) L r =
      truncatedKoopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L r := by
  rw [truncatedKoopmanBehavioralDistance_def, dominantBehavior_comp_linearIsometryEquiv,
    dominantBehavior_comp_linearIsometryEquiv, grassmannDistance_map_linearIsometryEquiv,
    ← truncatedKoopmanBehavioralDistance_def]

/-- A common orthogonal transformation of lifted observable coordinates leaves the energy-threshold
Koopman-behavioral distance invariant (Section III-A). -/
@[simp, grind =]
theorem energyThresholdKoopmanBehavioralDistance_comp_linearIsometryEquiv
    (kind : GrassmannDistanceKind)
    (D₁ : RolloutDataset n₁ ι₁) (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (D₂ : RolloutDataset n₂ ι₂) (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N))
    (Θ : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N')) (L : ℕ) (ρ : ℝ) :
    energyThresholdKoopmanBehavioralDistance kind D₁ (Θ ∘ ψ₁) D₂ (Θ ∘ ψ₂) L ρ =
      energyThresholdKoopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L ρ := by
  rw [energyThresholdKoopmanBehavioralDistance_def,
    energyThresholdBehavior_comp_linearIsometryEquiv,
    energyThresholdBehavior_comp_linearIsometryEquiv, grassmannDistance_map_linearIsometryEquiv,
    ← energyThresholdKoopmanBehavioralDistance_def]

end BlockDiagonalAndDatasetInvariance

/-! ### 4. Non-Invariance Witnesses for Non-Orthogonal Transformations (Remark 1) -/

section NonOrthogonalCounterexamples

/-- Concrete witness showing that a general invertible non-orthogonal right transformation `R` need
not preserve `dominantLeftSingularSubspace H r` (Section III-A). -/
theorem exists_dominantLeftSingularSubspace_comp_linearEquiv_ne :
    ∃ (H : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (R : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      dominantLeftSingularSubspace (H.comp R.toLinearMap) 1 ≠
        dominantLeftSingularSubspace H 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let dH : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
  let dR : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 3
  let dRinv : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else (3 : ℝ)⁻¹
  let dHR : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 3
  let H := Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal dH)
  let R : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofLinearMap (Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal dR))
      (Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal dRinv))
      (by
        rw [← Matrix.toLin_mul, Matrix.diagonal_mul_diagonal]
        rw [show (fun i : Fin 2 ↦ dR i * dRinv i) = fun _ ↦ 1 from by
          ext i; fin_cases i <;> norm_num [dR, dRinv], Matrix.diagonal_one, Matrix.toLin_one])
      (by
        rw [← Matrix.toLin_mul, Matrix.diagonal_mul_diagonal]
        rw [show (fun i : Fin 2 ↦ dRinv i * dR i) = fun _ ↦ 1 from by
          ext i; fin_cases i <;> norm_num [dR, dRinv], Matrix.diagonal_one, Matrix.toLin_one])
  have hHR : H.comp R.toLinearMap = Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal dHR) := by
    change Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal dH) ∘ₗ
        Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal dR) = _
    rw [← Matrix.toLin_mul, Matrix.diagonal_mul_diagonal]
    rw [show (fun i : Fin 2 ↦ dH i * dR i) = dHR from by
      ext i; fin_cases i <;> norm_num [dH, dR, dHR]]
  have hσH : H.singularValues 0 = 2 := by
    simpa [dH] using Matrix.singularValues_toLin_diagonal b dH (Equiv.refl (Fin 2))
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [dH]) 0
  have hσHR : (H.comp R.toLinearMap).singularValues 0 = 3 := by
    rw [hHR]
    simpa [dHR] using Matrix.singularValues_toLin_diagonal b dHR (Equiv.swap (0 : Fin 2) 1)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [dHR] at hij ⊢; norm_num) 0
  have hHadj : LinearMap.adjoint H = H := by
    rw [← Matrix.toLin_conjTranspose b b, Matrix.diagonal_conjTranspose]; rfl
  have hHRadj : LinearMap.adjoint (H.comp R.toLinearMap) = H.comp R.toLinearMap := by
    rw [hHR, ← Matrix.toLin_conjTranspose b b, Matrix.diagonal_conjTranspose]; rfl
  have heigH : (H ∘ₗ LinearMap.adjoint H) (b 0) = (4 : ℝ) • b 0 := by
    rw [hHadj, LinearMap.comp_apply]; dsimp only [H]
    rw [Matrix.toLin_diagonal_apply_self, map_smul, Matrix.toLin_diagonal_apply_self, smul_smul]
    norm_num [dH]
  have heigHR :
      ((H.comp R.toLinearMap) ∘ₗ LinearMap.adjoint (H.comp R.toLinearMap)) (b 0) =
        (4 : ℝ) • b 0 := by
    rw [hHRadj, hHR, LinearMap.comp_apply, Matrix.toLin_diagonal_apply_self, map_smul,
      Matrix.toLin_diagonal_apply_self, smul_smul]; norm_num [dHR]
  have hmemH : b 0 ∈ dominantLeftSingularSubspace H 1 := by
    rw [dominantLeftSingularSubspace_pos_of_lt H Nat.zero_lt_one (by simp),
      LinearMap.leftSingularSubspace_eq_pointSpectralSubspace]
    exact Module.End.eigenspace_le_pointSpectralSubspace (by norm_num [hσH])
      (Module.End.mem_eigenspace_iff.mpr heigH)
  refine ⟨H, R, fun hne ↦ ?_⟩
  have hmemHR : b 0 ∈ dominantLeftSingularSubspace (H.comp R.toLinearMap) 1 := by rwa [hne]
  rw [dominantLeftSingularSubspace_pos_of_lt (H.comp R.toLinearMap) Nat.zero_lt_one (by simp),
    LinearMap.leftSingularSubspace_eq_pointSpectralSubspace] at hmemHR
  have hspec := LinearMap.pointSpectrumIn_leftSingularSubspace (H.comp R.toLinearMap)
    (Set.Ici ((H.comp R.toLinearMap).singularValues (1 - 1) ^ 2))
  rw [LinearMap.leftSingularSubspace_eq_pointSpectralSubspace] at hspec
  have h4mem : (4 : ℝ) ∈ Set.Ici ((H.comp R.toLinearMap).singularValues (1 - 1) ^ 2) :=
    (Module.End.pointSpectrumIn_iff_restrictedPointSpectrum_subset.mp hspec)
      (Module.End.mem_restrictedPointSpectrum hmemHR (b.orthonormal.ne_zero 0) heigHR)
  simp only [Nat.sub_self, hσHR, Set.mem_Ici] at h4mem; norm_num at h4mem

/-- Shear transformation witness showing non-invariance under non-orthogonal ambient maps. -/
private def linearShear2 : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x 0 + x 1 else x 1
  invFun y := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then y 0 - y 1 else y 1
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_assoc, add_left_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp [mul_add]

private lemma principalAngleCos_shear_witness :
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e 0
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e 1
    principalAngleCos U V 0 = 0 ∧
      0 < principalAngleCos (U.map linearShear2.toLinearMap)
        (V.map linearShear2.toLinearMap) 0 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e 0
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e 1
  have he0 : ‖e 0‖ = 1 := e.norm_eq_one 0
  have hS0 : linearShear2 (e 0) = e 0 := by ext i; fin_cases i <;> simp [linearShear2, e]
  have hS1 : linearShear2 (e 1) = e 0 + e 1 := by ext i; fin_cases i <;> simp [linearShear2, e]
  have hcosUV : principalAngleCos U V 0 = 0 := by
    rw [principalAngleCos_def, Submodule.principalCosines_span_singleton he0 (e.norm_eq_one 1)]
    simp [e.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)]
  have hUmap : U.map linearShear2.toLinearMap = ℝ ∙ e 0 := by
    rw [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, hS0]
  let v : EuclideanSpace ℝ (Fin 2) := e 0 + e 1
  have hv0 : v ≠ 0 := fun hv ↦ by
    have hv' := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hv; simp [v, e] at hv'
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  let w : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ hvn]
  have hVmap : V.map linearShear2.toLinearMap = ℝ ∙ w := by
    rw [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, hS1]
    exact (Submodule.span_singleton_smul_eq (inv_ne_zero hvn).isUnit v).symm
  have hinner : ⟪e 0, w⟫_ℝ = ‖v‖⁻¹ := by
    simp [w, v, inner_smul_right, inner_add_right, e.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)]
  have hcosUV' : principalAngleCos (U.map linearShear2.toLinearMap)
      (V.map linearShear2.toLinearMap) 0 = ‖v‖⁻¹ := by
    rw [principalAngleCos_def, hUmap, hVmap, Submodule.principalCosines_span_singleton he0 hw,
      Finsupp.single_eq_same, hinner, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact ⟨hcosUV, by rw [hcosUV']; exact inv_pos.mpr (norm_pos_iff.mpr hv0)⟩

/-- **Remark 1**: Concrete witness on `EuclideanSpace ℝ (Fin 2)` showing that an invertible
non-orthogonal change of ambient coordinates does not preserve principal angles. -/
theorem exists_principalAngle_map_linearEquiv_ne :
    ∃ (T : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (U V : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      principalAngle (U.map T.toLinearMap) (V.map T.toLinearMap) 0 ≠ principalAngle U V 0 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  obtain ⟨h0, hpos⟩ := principalAngleCos_shear_witness
  refine ⟨linearShear2, ℝ ∙ e 0, ℝ ∙ e 1, fun heq ↦ ?_⟩
  have hcos := congrArg Real.cos heq
  rw [cos_principalAngle, cos_principalAngle, h0] at hcos
  exact hpos.ne' hcos

/-- **Remark 1**: Concrete witness on `EuclideanSpace ℝ (Fin 2)` showing that an invertible
non-orthogonal change of ambient coordinates does not preserve `grassmannDistance` for any of the
three distance kinds. -/
theorem exists_grassmannDistance_map_linearEquiv_ne :
    ∃ (T : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (U V : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      ∀ kind : GrassmannDistanceKind,
        grassmannDistance kind (U.map T.toLinearMap) (V.map T.toLinearMap) ≠
          grassmannDistance kind U V := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e 0
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e 1
  let U' := U.map linearShear2.toLinearMap; let V' := V.map linearShear2.toLinearMap
  obtain ⟨h0, hpos⟩ := principalAngleCos_shear_witness
  have hdimU : Module.finrank ℝ U = 1 := finrank_span_singleton (e.orthonormal.ne_zero 0)
  have hdimV : Module.finrank ℝ V = 1 := finrank_span_singleton (e.orthonormal.ne_zero 1)
  have hdimUV : Module.finrank ℝ U = Module.finrank ℝ V := hdimU.trans hdimV.symm
  have hdimU' : Module.finrank ℝ U' = 1 :=
    ((U.equivMapOfInjective linearShear2.toLinearMap
      linearShear2.injective).finrank_eq.symm).trans hdimU
  have hdimV' : Module.finrank ℝ V' = 1 :=
    ((V.equivMapOfInjective linearShear2.toLinearMap
      linearShear2.injective).finrank_eq.symm).trans hdimV
  have hdimUV' : Module.finrank ℝ U' = Module.finrank ℝ V' := hdimU'.trans hdimV'.symm
  have hθ : principalAngle U V 0 = Real.pi / 2 := by
    rw [principalAngle_def, ← principalAngleCos_def, h0, Real.arccos_zero]
  have hθ'lt : principalAngle U' V' 0 < Real.pi / 2 := by
    rw [principalAngle_def, ← principalAngleCos_def]; exact Real.arccos_lt_pi_div_two.mpr hpos
  refine ⟨linearShear2, U, V, fun kind heq ↦ ?_⟩
  have hsq := congrArg (· ^ 2) heq
  cases kind
  · simp only [grassmannDistance_chordal] at hsq
    rw [sq_chordalDistance_of_finrank_eq hdimUV', sq_chordalDistance_of_finrank_eq hdimUV,
      hdimU', hdimU, Finset.range_one, Finset.sum_singleton, Finset.sum_singleton,
      sin_principalAngle_sq, sin_principalAngle_sq, h0] at hsq
    nlinarith [sq_pos_of_pos hpos]
  · simp only [grassmannDistance_geodesic] at hsq
    rw [sq_geodesicDistance_of_finrank_eq hdimUV', sq_geodesicDistance_of_finrank_eq hdimUV,
      hdimU', hdimU, Finset.range_one, Finset.sum_singleton, Finset.sum_singleton, hθ] at hsq
    nlinarith [principalAngle_nonneg U' V' 0]
  · simp only [grassmannDistance_procrustes] at hsq
    rw [sq_procrustesDistance_of_finrank_eq hdimUV', sq_procrustesDistance_of_finrank_eq hdimUV,
      hdimU', hdimU, Finset.range_one, Finset.sum_singleton, Finset.sum_singleton,
      two_mul_sin_half_principalAngle_sq, two_mul_sin_half_principalAngle_sq, h0] at hsq
    linarith

end NonOrthogonalCounterexamples

end Papers.arxiv_2609_06875
