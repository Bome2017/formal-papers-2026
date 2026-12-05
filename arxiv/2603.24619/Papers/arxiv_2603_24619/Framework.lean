module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Lela, "The Born Rule as the Unique
   Refinement-Stable Induced Weight on Robust Record Sectors", arXiv:2603.24619 (v1),
   https://arxiv.org/abs/2603.24619. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule

/-!
# Admissible Hilbert Record Layer and Continuation Partition

This module formalizes the mathematical framework of Section 2 of Marko Lela, *"The Born Rule as
the Unique Refinement-Stable Induced Weight on Robust Record Sectors"* (`arXiv:2603.24619v1`).

## Main declarations

- `projectedComponent`: Orthogonal projection of a state vector onto a closed subspace
  `ClosedSubmodule 𝕜 H`, together with linearity, orthogonality characterization, binary orthogonal
  splitting (`projectedComponent_sup_of_isOrtho`, `norm_sq_projectedComponent_sup_of_isOrtho`), and
  finite-indexed orthogonal family splitting (`projectedComponent_iSup_of_pairwise_isOrtho`,
  `norm_sq_projectedComponent_iSup_of_pairwise_isOrtho`,
  `norm_sq_projectedComponent_univ_of_iSup_eq_top`).
- `RecordLayer`: Admissible Hilbert record layer over a Hilbert space `H` and continuation
  carrier `Ω`, equipping a positively homogeneous state set, robust record sectors, state-relative
  continuation bundles, an extensive (finitely additive on disjoint admissible bundles) non-negative
  bundle valuation, and admissible next-step splittings.
- `RecordLayer.inducedWeight`: Induced record weight `W_Ψ(R) = μ(C_Ψ(R))`.
- `RecordLayer.IsAdmissibleRefinement`: Admissible orthogonal refinement `R = R₁ ⊕ R₂` relative
  to a state `Ψ`.
- `RecordLayer.continuation_partition_of_isAdmissibleRefinement`: Continuation partition lemma
  `C_Ψ(R) = C_Ψ(R₁) ∪ C_Ψ(R₂)` with disjoint parts.
- `RecordLayer.IsRefinementStable` and `RecordLayer.isRefinementStable`: Refinement stability of
  every induced weight arising from an extensive bundle valuation.

## Source correspondence

- `\label{def:robust-record-sector}`: `RecordLayer.IsRobustSector`
- Induced record weight: `RecordLayer.inducedWeight`
- `\label{def:admissible-refinement}`: `RecordLayer.IsAdmissibleRefinement`
- Continuation partition lemma: `RecordLayer.continuation_partition_of_isAdmissibleRefinement`
- `\label{def:refinement-stability}`: `RecordLayer.IsRefinementStable` and
  `RecordLayer.isRefinementStable`
-/

public section

namespace Papers.arxiv_2603_24619

open scoped InnerProductSpace

section Projections

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Orthogonal projection of a vector `Ψ : H` onto a closed subspace `R : ClosedSubmodule 𝕜 H`. -/
noncomputable def projectedComponent (R : ClosedSubmodule 𝕜 H) (Ψ : H) : H :=
  (R : Submodule 𝕜 H).starProjection Ψ

/-- Unfolding lemma for `projectedComponent` in terms of `Submodule.starProjection`. -/
theorem projectedComponent_def (R : ClosedSubmodule 𝕜 H) (Ψ : H) :
    projectedComponent R Ψ = (R : Submodule 𝕜 H).starProjection Ψ := by
  rfl

/-- The orthogonal projection `projectedComponent R Ψ` lies in `R`. -/
@[simp]
theorem projectedComponent_mem (R : ClosedSubmodule 𝕜 H) (Ψ : H) :
    projectedComponent R Ψ ∈ R :=
  Submodule.starProjection_apply_mem (R : Submodule 𝕜 H) Ψ

/-- If `Ψ ∈ R`, then `projectedComponent R Ψ = Ψ`. -/
@[simp]
theorem projectedComponent_eq_self_of_mem {R : ClosedSubmodule 𝕜 H} {Ψ : H} (hΨ : Ψ ∈ R) :
    projectedComponent R Ψ = Ψ :=
  (R : Submodule 𝕜 H).starProjection_eq_self_iff.mpr hΨ

/-- Orthogonal projection onto a closed subspace does not increase norm. -/
theorem norm_projectedComponent_le (R : ClosedSubmodule 𝕜 H) (Ψ : H) :
    ‖projectedComponent R Ψ‖ ≤ ‖Ψ‖ :=
  (R : Submodule 𝕜 H).norm_starProjection_apply_le Ψ

/-- The orthogonal projection onto the trivial closed subspace `⊥` is `0`. -/
@[simp]
theorem projectedComponent_bot (Ψ : H) :
    projectedComponent (⊥ : ClosedSubmodule 𝕜 H) Ψ = 0 := by
  simp [projectedComponent]

/-- The orthogonal projection onto the full space `⊤` is the identity. -/
theorem projectedComponent_top (Ψ : H) :
    projectedComponent (⊤ : ClosedSubmodule 𝕜 H) Ψ = Ψ :=
  projectedComponent_eq_self_of_mem trivial

/-- `projectedComponent R` commutes with scalar multiplication. -/
@[simp]
theorem projectedComponent_smul (R : ClosedSubmodule 𝕜 H) (c : 𝕜) (Ψ : H) :
    projectedComponent R (c • Ψ) = c • projectedComponent R Ψ :=
  map_smul ((R : Submodule 𝕜 H).starProjection) c Ψ

/-- `projectedComponent R` distributes over vector addition. -/
@[simp]
theorem projectedComponent_add (R : ClosedSubmodule 𝕜 H) (Ψ₁ Ψ₂ : H) :
    projectedComponent R (Ψ₁ + Ψ₂) = projectedComponent R Ψ₁ + projectedComponent R Ψ₂ :=
  map_add ((R : Submodule 𝕜 H).starProjection) Ψ₁ Ψ₂

/-- The residual `Ψ - projectedComponent R Ψ` is orthogonal to every vector in `R`. -/
theorem projectedComponent_inner_eq_zero (R : ClosedSubmodule 𝕜 H) (Ψ : H) {w : H}
    (hw : w ∈ R) :
    ⟪Ψ - projectedComponent R Ψ, w⟫_𝕜 = 0 :=
  (R : Submodule 𝕜 H).starProjection_inner_eq_zero Ψ w hw

/-- Characterization of `projectedComponent R Ψ` as the unique element of `R` whose residual
from `Ψ` is orthogonal to `R`. -/
theorem eq_projectedComponent_of_mem_of_inner_eq_zero {R : ClosedSubmodule 𝕜 H} {Ψ φ : H}
    (hφ : φ ∈ R) (hOrtho : ∀ w ∈ R, ⟪Ψ - φ, w⟫_𝕜 = 0) :
    projectedComponent R Ψ = φ :=
  (R : Submodule 𝕜 H).eq_starProjection_of_mem_of_inner_eq_zero hφ hOrtho

/-- Orthogonal projection splits additively across an orthogonal closed-subspace join
`R = R₁ ⊔ R₂`. -/
theorem projectedComponent_sup_of_isOrtho {R R₁ R₂ : ClosedSubmodule 𝕜 H}
    (hSup : R₁ ⊔ R₂ = R) (hOrtho : (R₁ : Submodule 𝕜 H) ⟂ (R₂ : Submodule 𝕜 H)) (Ψ : H) :
    projectedComponent R Ψ = projectedComponent R₁ Ψ + projectedComponent R₂ Ψ := by
  have hR₁ : R₁ ≤ R := hSup ▸ le_sup_left
  have hR₂ : R₂ ≤ R := hSup ▸ le_sup_right
  have hMem : projectedComponent R₁ Ψ + projectedComponent R₂ Ψ ∈ (R : Submodule 𝕜 H) :=
    (R : Submodule 𝕜 H).add_mem (hR₁ (projectedComponent_mem R₁ Ψ))
      (hR₂ (projectedComponent_mem R₂ Ψ))
  refine (R : Submodule 𝕜 H).eq_starProjection_of_mem_orthogonal hMem ?_
  rw [← hSup, ClosedSubmodule.toSubmodule_sup, ClosedSubmodule.orthogonal_closure,
    ← Submodule.inf_orthogonal, Submodule.mem_inf]
  refine ⟨?_, ?_⟩
  · rw [sub_add_eq_sub_sub]
    exact R₁.toSubmoduleᗮ.sub_mem (R₁.toSubmodule.sub_starProjection_mem_orthogonal Ψ)
      (hOrtho.symm (projectedComponent_mem R₂ Ψ))
  · rw [add_comm, sub_add_eq_sub_sub]
    exact R₂.toSubmoduleᗮ.sub_mem (R₂.toSubmodule.sub_starProjection_mem_orthogonal Ψ)
      (hOrtho (projectedComponent_mem R₁ Ψ))

/-- Projections of the same vector `Ψ` onto orthogonal closed subspaces `R₁` and `R₂` are
orthogonal. -/
theorem inner_projectedComponent_of_isOrtho {R₁ R₂ : ClosedSubmodule 𝕜 H}
    (hOrtho : (R₁ : Submodule 𝕜 H) ⟂ (R₂ : Submodule 𝕜 H)) (Ψ : H) :
    ⟪projectedComponent R₁ Ψ, projectedComponent R₂ Ψ⟫_𝕜 = 0 :=
  hOrtho.inner_eq (projectedComponent_mem R₁ Ψ) (projectedComponent_mem R₂ Ψ)

/-- Pythagorean identity for the orthogonal projection onto an orthogonal closed-subspace join
`R = R₁ ⊔ R₂`. -/
theorem norm_sq_projectedComponent_sup_of_isOrtho {R R₁ R₂ : ClosedSubmodule 𝕜 H}
    (hSup : R₁ ⊔ R₂ = R) (hOrtho : (R₁ : Submodule 𝕜 H) ⟂ (R₂ : Submodule 𝕜 H)) (Ψ : H) :
    ‖projectedComponent R Ψ‖ ^ 2 =
      ‖projectedComponent R₁ Ψ‖ ^ 2 + ‖projectedComponent R₂ Ψ‖ ^ 2 := by
  rw [projectedComponent_sup_of_isOrtho hSup hOrtho Ψ]
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (inner_projectedComponent_of_isOrtho hOrtho Ψ)

/-- Orthogonal projection onto a finite supremum of pairwise orthogonal closed subspaces equals
the sum of the individual orthogonal projections. -/
theorem projectedComponent_iSup_of_pairwise_isOrtho {ι : Type*}
    (S : ι → ClosedSubmodule 𝕜 H)
    (hS : Pairwise fun i j ↦ (S i : Submodule 𝕜 H) ⟂ (S j : Submodule 𝕜 H))
    (A : Finset ι) (Ψ : H) :
    projectedComponent (⨆ i ∈ A, S i) Ψ = ∑ i ∈ A, projectedComponent (S i) Ψ := by
  have hMem :
      ∑ i ∈ A, projectedComponent (S i) Ψ ∈ (⨆ i ∈ A, S i : ClosedSubmodule 𝕜 H).toSubmodule :=
    Submodule.sum_mem _ fun i hi ↦ (le_biSup S hi) (projectedComponent_mem (S i) Ψ)
  refine eq_projectedComponent_of_mem_of_inner_eq_zero hMem ?_
  let v := Ψ - ∑ i ∈ A, projectedComponent (S i) Ψ
  let K : ClosedSubmodule 𝕜 H :=
    ⟨LinearMap.ker (innerSL 𝕜 v).toLinearMap, (innerSL 𝕜 v).isClosed_ker⟩
  change (⨆ i ∈ A, S i : ClosedSubmodule 𝕜 H) ≤ K
  refine iSup₂_le fun i hi w hw ↦ ?_
  classical
  have hv : v = (Ψ - projectedComponent (S i) Ψ) -
      ∑ j ∈ A.erase i, projectedComponent (S j) Ψ := by
    dsimp only [v]
    rw [← Finset.add_sum_erase A (fun j ↦ projectedComponent (S j) Ψ) hi, sub_add_eq_sub_sub]
  change ⟪v, w⟫_𝕜 = 0
  rw [hv, inner_sub_left, projectedComponent_inner_eq_zero (S i) Ψ hw, zero_sub, neg_eq_zero,
    sum_inner (𝕜 := 𝕜)]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  exact (hS (Finset.ne_of_mem_erase hj)).inner_eq (projectedComponent_mem (S j) Ψ) hw

/-- Finite Pythagorean identity for the orthogonal projection onto a finite supremum of pairwise
orthogonal closed subspaces. -/
theorem norm_sq_projectedComponent_iSup_of_pairwise_isOrtho {ι : Type*}
    (S : ι → ClosedSubmodule 𝕜 H)
    (hS : Pairwise fun i j ↦ (S i : Submodule 𝕜 H) ⟂ (S j : Submodule 𝕜 H))
    (A : Finset ι) (Ψ : H) :
    ‖projectedComponent (⨆ i ∈ A, S i) Ψ‖ ^ 2 =
      ∑ i ∈ A, ‖projectedComponent (S i) Ψ‖ ^ 2 := by
  rw [projectedComponent_iSup_of_pairwise_isOrtho S hS A Ψ]
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (by
      rw [inner_sum (𝕜 := 𝕜)]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      exact inner_projectedComponent_of_isOrtho (hS (ne_of_mem_of_not_mem hj ha).symm) Ψ)

/-- Parseval identity for a finite family of pairwise orthogonal closed subspaces whose supremum
is the whole Hilbert space `⊤`. -/
theorem norm_sq_projectedComponent_univ_of_iSup_eq_top {ι : Type*} [Fintype ι]
    (S : ι → ClosedSubmodule 𝕜 H)
    (hS : Pairwise fun i j ↦ (S i : Submodule 𝕜 H) ⟂ (S j : Submodule 𝕜 H))
    (hTop : (⨆ i : ι, S i) = ⊤) (Ψ : H) :
    ∑ i : ι, ‖projectedComponent (S i) Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
  rw [← norm_sq_projectedComponent_iSup_of_pairwise_isOrtho S hS Finset.univ Ψ]
  have hUniv : (⨆ i ∈ (Finset.univ : Finset ι), S i) = ⊤ := by simpa using hTop
  rw [hUniv, projectedComponent_top]

end Projections

/-- An admissible Hilbert record layer over a Hilbert space `H` and continuation space `Ω`,
specifying representational states closed under non-negative scaling, robust record sectors,
state-relative continuation bundles, a non-negative finitely additive bundle valuation, and
admissible next-step splittings. -/
@[ext]
structure RecordLayer (𝕜 H Ω : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] where
  /-- Set of representational states in the admissible Hilbert record layer. -/
  states : Set H
  /-- Closure of `states` under non-negative real scalar multiplication. -/
  smul_mem_states : ∀ ⦃Ψ : H⦄, Ψ ∈ states → ∀ ⦃r : ℝ⦄, 0 ≤ r → (r : 𝕜) • Ψ ∈ states
  /-- Predicate identifying robust record sectors among closed subspaces of `H`. -/
  IsRobustSector : ClosedSubmodule 𝕜 H → Prop
  /-- Family of experientially admissible continuation bundles. -/
  admissibleBundles : Set (Set Ω)
  /-- State-relative continuation bundle `C_Ψ(R)` associated to a state `Ψ` and sector `R`. -/
  bundle : H → ClosedSubmodule 𝕜 H → Set Ω
  /-- Every robust record sector has an admissible continuation bundle for any state in the
  layer. -/
  bundle_mem : ∀ ⦃Ψ : H⦄, Ψ ∈ states → ∀ ⦃R : ClosedSubmodule 𝕜 H⦄,
    IsRobustSector R → bundle Ψ R ∈ admissibleBundles
  /-- Extensive bundle valuation `μ` on admissible continuation bundles. -/
  valuation : Set Ω → ℝ
  /-- Non-negativity of the extensive bundle valuation on admissible continuation bundles. -/
  valuation_nonneg : ∀ ⦃B : Set Ω⦄, B ∈ admissibleBundles → 0 ≤ valuation B
  /-- Finite additivity of the extensive bundle valuation on disjoint admissible bundles. -/
  valuation_union : ∀ ⦃B₁ B₂ : Set Ω⦄, B₁ ∈ admissibleBundles → B₂ ∈ admissibleBundles →
    B₁ ∪ B₂ ∈ admissibleBundles → Disjoint B₁ B₂ →
    valuation (B₁ ∪ B₂) = valuation B₁ + valuation B₂
  /-- State-relative admissibility predicate for a next-step binary splitting of `R` into `R₁`
  and `R₂`. -/
  IsAdmissibleSplit : H → ClosedSubmodule 𝕜 H → ClosedSubmodule 𝕜 H → ClosedSubmodule 𝕜 H → Prop
  /-- Monotonicity of continuation bundles under inclusion of robust record sectors. -/
  bundle_subset_of_le : ∀ ⦃Ψ : H⦄, Ψ ∈ states → ∀ ⦃R₁ R : ClosedSubmodule 𝕜 H⦄,
    IsRobustSector R₁ → IsRobustSector R → R₁ ≤ R → bundle Ψ R₁ ⊆ bundle Ψ R
  /-- Mutual exclusivity of continuation bundles under an admissible split. -/
  disjoint_of_isAdmissibleSplit : ∀ ⦃Ψ : H⦄, Ψ ∈ states →
    ∀ ⦃R R₁ R₂ : ClosedSubmodule 𝕜 H⦄, IsRobustSector R → IsAdmissibleSplit Ψ R R₁ R₂ →
      Disjoint (bundle Ψ R₁) (bundle Ψ R₂)
  /-- Exhaustiveness of continuation bundles under an admissible split. -/
  subset_union_of_isAdmissibleSplit : ∀ ⦃Ψ : H⦄, Ψ ∈ states →
    ∀ ⦃R R₁ R₂ : ClosedSubmodule 𝕜 H⦄, IsRobustSector R → IsAdmissibleSplit Ψ R R₁ R₂ →
      bundle Ψ R ⊆ bundle Ψ R₁ ∪ bundle Ψ R₂

section Layer

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Induced record weight `W_Ψ(R) := μ(C_Ψ(R))` of a sector `R` relative to `Ψ`. -/
def RecordLayer.inducedWeight (L : RecordLayer 𝕜 H Ω) (Ψ : H)
    (R : ClosedSubmodule 𝕜 H) : ℝ :=
  L.valuation (L.bundle Ψ R)

/-- Unfolding lemma for `RecordLayer.inducedWeight`. -/
theorem RecordLayer.inducedWeight_def (L : RecordLayer 𝕜 H Ω) (Ψ : H)
    (R : ClosedSubmodule 𝕜 H) :
    L.inducedWeight Ψ R = L.valuation (L.bundle Ψ R) := by
  rfl

/-- The induced weight of any robust record sector relative to a state in `L.states` is
non-negative. -/
theorem RecordLayer.inducedWeight_nonneg (L : RecordLayer 𝕜 H Ω) {Ψ : H}
    (hΨ : Ψ ∈ L.states) {R : ClosedSubmodule 𝕜 H} (hR : L.IsRobustSector R) :
    0 ≤ L.inducedWeight Ψ R :=
  L.valuation_nonneg (L.bundle_mem hΨ hR)

/-- An admissible orthogonal refinement of a record sector `R` relative to a global state `Ψ`
into mutually orthogonal robust sub-sectors `R₁` and `R₂` spanning `R` and forming an admissible
split. -/
def RecordLayer.IsAdmissibleRefinement (L : RecordLayer 𝕜 H Ω) (Ψ : H)
    (R R₁ R₂ : ClosedSubmodule 𝕜 H) : Prop :=
  R₁ ⊔ R₂ = R ∧ (R₁ : Submodule 𝕜 H) ⟂ (R₂ : Submodule 𝕜 H) ∧
    L.IsRobustSector R₁ ∧ L.IsRobustSector R₂ ∧ L.IsAdmissibleSplit Ψ R R₁ R₂

/-- Unfolding lemma for `RecordLayer.IsAdmissibleRefinement`. -/
theorem RecordLayer.isAdmissibleRefinement_def (L : RecordLayer 𝕜 H Ω) (Ψ : H)
    (R R₁ R₂ : ClosedSubmodule 𝕜 H) :
    L.IsAdmissibleRefinement Ψ R R₁ R₂ ↔
      R₁ ⊔ R₂ = R ∧ (R₁ : Submodule 𝕜 H) ⟂ (R₂ : Submodule 𝕜 H) ∧
        L.IsRobustSector R₁ ∧ L.IsRobustSector R₂ ∧ L.IsAdmissibleSplit Ψ R R₁ R₂ := by
  rfl

/-- Simp characterization of `RecordLayer.IsAdmissibleRefinement`. -/
@[simp]
theorem RecordLayer.isAdmissibleRefinement_iff (L : RecordLayer 𝕜 H Ω) (Ψ : H)
    (R R₁ R₂ : ClosedSubmodule 𝕜 H) :
    L.IsAdmissibleRefinement Ψ R R₁ R₂ ↔
      R₁ ⊔ R₂ = R ∧ (R₁ : Submodule 𝕜 H) ⟂ (R₂ : Submodule 𝕜 H) ∧
        L.IsRobustSector R₁ ∧ L.IsRobustSector R₂ ∧ L.IsAdmissibleSplit Ψ R R₁ R₂ := by
  rfl

/-- Under an admissible orthogonal refinement `R = R₁ ⊕ R₂`, `R₁ ⊔ R₂ = R`. -/
theorem RecordLayer.IsAdmissibleRefinement.sup_eq {L : RecordLayer 𝕜 H Ω} {Ψ : H}
    {R R₁ R₂ : ClosedSubmodule 𝕜 H} (hRef : L.IsAdmissibleRefinement Ψ R R₁ R₂) :
    R₁ ⊔ R₂ = R := by
  exact hRef.1

/-- Under an admissible orthogonal refinement `R = R₁ ⊕ R₂`, `R₁` and `R₂` are orthogonal. -/
theorem RecordLayer.IsAdmissibleRefinement.isOrtho {L : RecordLayer 𝕜 H Ω} {Ψ : H}
    {R R₁ R₂ : ClosedSubmodule 𝕜 H} (hRef : L.IsAdmissibleRefinement Ψ R R₁ R₂) :
    (R₁ : Submodule 𝕜 H) ⟂ (R₂ : Submodule 𝕜 H) := by
  exact hRef.2.1

/-- Under an admissible orthogonal refinement `R = R₁ ⊕ R₂`, `R₁` is a robust record sector. -/
theorem RecordLayer.IsAdmissibleRefinement.isRobustSector_left {L : RecordLayer 𝕜 H Ω} {Ψ : H}
    {R R₁ R₂ : ClosedSubmodule 𝕜 H} (hRef : L.IsAdmissibleRefinement Ψ R R₁ R₂) :
    L.IsRobustSector R₁ := by
  exact hRef.2.2.1

/-- Under an admissible orthogonal refinement `R = R₁ ⊕ R₂`, `R₂` is a robust record sector. -/
theorem RecordLayer.IsAdmissibleRefinement.isRobustSector_right {L : RecordLayer 𝕜 H Ω} {Ψ : H}
    {R R₁ R₂ : ClosedSubmodule 𝕜 H} (hRef : L.IsAdmissibleRefinement Ψ R R₁ R₂) :
    L.IsRobustSector R₂ := by
  exact hRef.2.2.2.1

/-- Under an admissible orthogonal refinement `R = R₁ ⊕ R₂`, `IsAdmissibleSplit Ψ R R₁ R₂` holds. -/
theorem RecordLayer.IsAdmissibleRefinement.isAdmissibleSplit {L : RecordLayer 𝕜 H Ω} {Ψ : H}
    {R R₁ R₂ : ClosedSubmodule 𝕜 H} (hRef : L.IsAdmissibleRefinement Ψ R R₁ R₂) :
    L.IsAdmissibleSplit Ψ R R₁ R₂ := by
  exact hRef.2.2.2.2

/-- Projected components split additively under an admissible orthogonal refinement. -/
theorem projectedComponent_add_of_isAdmissibleRefinement (L : RecordLayer 𝕜 H Ω) {Ψ : H}
    {R R₁ R₂ : ClosedSubmodule 𝕜 H} (hRef : L.IsAdmissibleRefinement Ψ R R₁ R₂) :
    projectedComponent R Ψ = projectedComponent R₁ Ψ + projectedComponent R₂ Ψ :=
  projectedComponent_sup_of_isOrtho hRef.sup_eq hRef.isOrtho Ψ

/-- Projected components of sub-sectors in an admissible orthogonal refinement are orthogonal. -/
theorem inner_projectedComponent_of_isAdmissibleRefinement (L : RecordLayer 𝕜 H Ω) {Ψ : H}
    {R R₁ R₂ : ClosedSubmodule 𝕜 H} (hRef : L.IsAdmissibleRefinement Ψ R R₁ R₂) :
    ⟪projectedComponent R₁ Ψ, projectedComponent R₂ Ψ⟫_𝕜 = 0 :=
  inner_projectedComponent_of_isOrtho hRef.isOrtho Ψ

/-- Pythagorean relation for the squared norms of projected components under an admissible
orthogonal refinement. -/
theorem norm_sq_projectedComponent_of_isAdmissibleRefinement (L : RecordLayer 𝕜 H Ω) {Ψ : H}
    {R R₁ R₂ : ClosedSubmodule 𝕜 H} (hRef : L.IsAdmissibleRefinement Ψ R R₁ R₂) :
    ‖projectedComponent R Ψ‖ ^ 2 =
      ‖projectedComponent R₁ Ψ‖ ^ 2 + ‖projectedComponent R₂ Ψ‖ ^ 2 :=
  norm_sq_projectedComponent_sup_of_isOrtho hRef.sup_eq hRef.isOrtho Ψ

/-- Continuation partition under admissible refinement: the continuation bundle `C_Ψ(R)` is the
disjoint union of `C_Ψ(R₁)` and `C_Ψ(R₂)`. -/
theorem RecordLayer.continuation_partition_of_isAdmissibleRefinement (L : RecordLayer 𝕜 H Ω)
    {Ψ : H} (hΨ : Ψ ∈ L.states) {R R₁ R₂ : ClosedSubmodule 𝕜 H} (hR : L.IsRobustSector R)
    (hRef : L.IsAdmissibleRefinement Ψ R R₁ R₂) :
    L.bundle Ψ R = L.bundle Ψ R₁ ∪ L.bundle Ψ R₂ ∧
      Disjoint (L.bundle Ψ R₁) (L.bundle Ψ R₂) := by
  rcases hRef with ⟨hSup, _, hR₁, hR₂, hSplit⟩
  have hSub₁ : L.bundle Ψ R₁ ⊆ L.bundle Ψ R :=
    L.bundle_subset_of_le hΨ hR₁ hR (hSup ▸ le_sup_left)
  have hSub₂ : L.bundle Ψ R₂ ⊆ L.bundle Ψ R :=
    L.bundle_subset_of_le hΨ hR₂ hR (hSup ▸ le_sup_right)
  have hSubUnion : L.bundle Ψ R ⊆ L.bundle Ψ R₁ ∪ L.bundle Ψ R₂ :=
    L.subset_union_of_isAdmissibleSplit hΨ hR hSplit
  have hDisj : Disjoint (L.bundle Ψ R₁) (L.bundle Ψ R₂) :=
    L.disjoint_of_isAdmissibleSplit hΨ hR hSplit
  exact ⟨Set.Subset.antisymm hSubUnion (Set.union_subset hSub₁ hSub₂), hDisj⟩

/-- Induced record weight is additive across any admissible orthogonal refinement. -/
theorem RecordLayer.inducedWeight_add_of_isAdmissibleRefinement (L : RecordLayer 𝕜 H Ω)
    {Ψ : H} (hΨ : Ψ ∈ L.states) {R R₁ R₂ : ClosedSubmodule 𝕜 H} (hR : L.IsRobustSector R)
    (hRef : L.IsAdmissibleRefinement Ψ R R₁ R₂) :
    L.inducedWeight Ψ R = L.inducedWeight Ψ R₁ + L.inducedWeight Ψ R₂ := by
  rw [RecordLayer.isAdmissibleRefinement_iff] at hRef
  obtain ⟨hEq, hDisj⟩ := L.continuation_partition_of_isAdmissibleRefinement hΨ hR
    ((RecordLayer.isAdmissibleRefinement_iff L Ψ R R₁ R₂).mpr hRef)
  have hB : L.bundle Ψ R ∈ L.admissibleBundles := L.bundle_mem hΨ hR
  have hB₁ : L.bundle Ψ R₁ ∈ L.admissibleBundles := L.bundle_mem hΨ hRef.2.2.1
  have hB₂ : L.bundle Ψ R₂ ∈ L.admissibleBundles := L.bundle_mem hΨ hRef.2.2.2.1
  have hUnion : L.bundle Ψ R₁ ∪ L.bundle Ψ R₂ ∈ L.admissibleBundles := hEq ▸ hB
  rw [RecordLayer.inducedWeight_def, RecordLayer.inducedWeight_def,
    RecordLayer.inducedWeight_def, hEq]
  exact L.valuation_union hB₁ hB₂ hUnion hDisj

/-- Refinement stability of the induced record weight on robust record sectors across all
admissible orthogonal refinements. -/
def RecordLayer.IsRefinementStable (L : RecordLayer 𝕜 H Ω) : Prop :=
  ∀ ⦃Ψ : H⦄, Ψ ∈ L.states → ∀ ⦃R R₁ R₂ : ClosedSubmodule 𝕜 H⦄,
    L.IsRobustSector R → L.IsAdmissibleRefinement Ψ R R₁ R₂ →
    L.inducedWeight Ψ R = L.inducedWeight Ψ R₁ + L.inducedWeight Ψ R₂

/-- Characterization of `RecordLayer.IsRefinementStable`. -/
theorem RecordLayer.isRefinementStable_iff (L : RecordLayer 𝕜 H Ω) :
    L.IsRefinementStable ↔
      ∀ ⦃Ψ : H⦄, Ψ ∈ L.states → ∀ ⦃R R₁ R₂ : ClosedSubmodule 𝕜 H⦄,
        L.IsRobustSector R → L.IsAdmissibleRefinement Ψ R R₁ R₂ →
        L.inducedWeight Ψ R = L.inducedWeight Ψ R₁ + L.inducedWeight Ψ R₂ := by
  rfl

/-- Every induced record weight derived from an extensive bundle valuation on an admissible
Hilbert record layer is automatically refinement-stable. -/
theorem RecordLayer.isRefinementStable (L : RecordLayer 𝕜 H Ω) : L.IsRefinementStable := by
  exact fun _ hΨ _ _ _ hR hRef ↦ L.inducedWeight_add_of_isAdmissibleRefinement hΨ hR hRef

end Layer

end Papers.arxiv_2603_24619
