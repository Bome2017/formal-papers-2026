module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domonkos Czifra, Ákos Dúcz, Péter Madarasi,
   Dániel Varga, Pál Zsámboki, "New bounds on simplex-avoiding sets in two dimensions",
   arXiv:2611.23097, https://arxiv.org/abs/2611.23097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.MeasureTheory.Measure.Haar.Unique
public import TauCeti.Topology.Algebra.UnitaryGroup
public import TauCeti.Topology.Instances.Matrix

/-!
# Gram-Matrix Congruence, Orthogonal Haar Probability, and Moser Lattice Coordinates

This module provides geometric, measure-theoretic, and algebraic infrastructure used for the
planar unit-equilateral-triangle bound in `arXiv:2611.23097v1`:

* **Linear and affine Gram-matrix congruence**: any two finite indexed families of vectors with
  equal Gram matrices in a finite-dimensional real inner product space are related by a linear
  isometry equivalence (`EuclideanGeometry.exists_linearIsometryEquiv_of_inner_eq`); specializing to
  `EuclideanSpace ℝ (Fin n)` yields an orthogonal matrix in $O(n)$
  (`EuclideanGeometry.exists_orthogonalGroup_map_eq_of_inner_eq`) and, for families with equal
  pairwise squared distances, a Euclidean rigid motion in $O(n) \ltimes \mathbb{R}^n$
  (`EuclideanGeometry.exists_euclidean_congruence_of_dist_sq_eq`).
* **Normalized Haar probability measure on $O(n)$**: topological and Borel measurability instances
  on `Matrix.orthogonalGroup (Fin n) ℝ` and the normalized Haar probability measure
  `Matrix.OrthogonalGroup.haarProbMeasure`.
* **Exact algebraic coordinates in $\frac{1}{12}\mathbb{Z}[\sqrt{3}, \sqrt{11}]$**: exact
  four-integer representation `EuclideanGeometry.MoserQuartic`, planar coordinates
  `EuclideanGeometry.MoserPoint`, Moser lattice encoding `EuclideanGeometry.moserCoord` for
  $\omega = (1 + i\sqrt{3})/2$ and $\eta = (5 + i\sqrt{11})/6$, and the integer squared-distance
  evaluator `EuclideanGeometry.MoserPoint.distSqNum` for exact unit-distance and congruence
  verification.

## Main declarations

* `EuclideanGeometry.exists_linearIsometryEquiv_of_inner_eq`,
  `EuclideanGeometry.exists_orthogonalGroup_map_eq_of_inner_eq`,
  `EuclideanGeometry.exists_euclidean_congruence_of_dist_sq_eq`.
* `Matrix.OrthogonalGroup.haarProbMeasure`, `Matrix.OrthogonalGroup.haarProbMeasure_def`,
  `Matrix.OrthogonalGroup.eq_haarProbMeasure_of_isMulLeftInvariant`.
* `EuclideanGeometry.MoserQuartic`, `EuclideanGeometry.MoserQuartic.toReal`,
  `EuclideanGeometry.MoserPoint`, `EuclideanGeometry.MoserPoint.toPlane`,
  `EuclideanGeometry.moserCoord`, `EuclideanGeometry.MoserPoint.distSqNum`,
  `EuclideanGeometry.moserPoint_dist_sq_eq`,
  `EuclideanGeometry.moserPoint_dist_eq_one_of_distSqNum`,
  `EuclideanGeometry.moserPoint_dist_sq_eq_of_distSqNum_eq`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2611_23097

/-! ### 1. Linear and Affine Gram-Matrix Congruence -/

namespace EuclideanGeometry

section GramCongruence

private lemma norm_sq_linearCombination_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (u : Fin k → E) (c : Fin k → ℝ) :
    ‖Fintype.linearCombination ℝ u c‖ ^ 2 =
      ∑ i : Fin k, ∑ j : Fin k, c i * c j * ⟪u i, u j⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, Fintype.linearCombination_apply]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm (u j) (u i)]
  ring

private lemma norm_linearCombination_eq_of_inner_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (u v : Fin k → E)
    (huv : ∀ i j : Fin k, ⟪u i, u j⟫_ℝ = ⟪v i, v j⟫_ℝ) (c : Fin k → ℝ) :
    ‖Fintype.linearCombination ℝ u c‖ = ‖Fintype.linearCombination ℝ v c‖ := by
  have hsq : ‖Fintype.linearCombination ℝ u c‖ ^ 2 =
      ‖Fintype.linearCombination ℝ v c‖ ^ 2 := by
    rw [norm_sq_linearCombination_eq, norm_sq_linearCombination_eq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [huv i j]
  nlinarith [norm_nonneg (Fintype.linearCombination ℝ u c),
    norm_nonneg (Fintype.linearCombination ℝ v c)]

private lemma exists_spanLinearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (u v : Fin k → E)
    (huv : ∀ i j : Fin k, ⟪u i, u j⟫_ℝ = ⟪v i, v j⟫_ℝ) :
    ∃ g : Submodule.span ℝ (Set.range u) ≃ₗᵢ[ℝ] Submodule.span ℝ (Set.range v),
      ∀ i : Fin k, (g ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩ : E) = v i := by
  classical
  let S := Submodule.span ℝ (Set.range u)
  let T := Submodule.span ℝ (Set.range v)
  let Fu := Fintype.linearCombination ℝ u
  let Fv := Fintype.linearCombination ℝ v
  have hrangeU : LinearMap.range Fu = S := by simp [Fu, S, Fintype.range_linearCombination]
  have hrangeV : LinearMap.range Fv = T := by simp [Fv, T, Fintype.range_linearCombination]
  let FuR : (Fin k → ℝ) →ₗ[ℝ] S := Fu.codRestrict S fun c ↦ by
    rw [← hrangeU]; exact LinearMap.mem_range_self Fu c
  let FvR : (Fin k → ℝ) →ₗ[ℝ] T := Fv.codRestrict T fun c ↦ by
    rw [← hrangeV]; exact LinearMap.mem_range_self Fv c
  have hker : LinearMap.ker FuR ≤ LinearMap.ker FvR := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    have h0 : ‖Fv c‖ = 0 := by
      rw [← norm_linearCombination_eq_of_inner_eq u v huv c]
      have hFu0 : Fu c = 0 := congrArg Subtype.val hc
      simp [Fu, hFu0]
    exact Subtype.ext (norm_eq_zero.mp h0)
  have hsurjU : Function.Surjective FuR := by
    rintro ⟨x, hx⟩
    rw [← hrangeU] at hx
    obtain ⟨c, rfl⟩ := hx
    exact ⟨c, rfl⟩
  let eU : ((Fin k → ℝ) ⧸ LinearMap.ker FuR) ≃ₗ[ℝ] S :=
    FuR.quotKerEquivOfSurjective hsurjU
  let fLin : S →ₗ[ℝ] T := ((LinearMap.ker FuR).liftQ FvR hker).comp eU.symm.toLinearMap
  have hf_apply : ∀ c : Fin k → ℝ, fLin (FuR c) = FvR c := by
    intro c
    have he : eU.symm (FuR c) = Submodule.Quotient.mk c := eU.symm_apply_eq.mpr rfl
    change ((LinearMap.ker FuR).liftQ FvR hker) (eU.symm (FuR c)) = FvR c
    rw [he, Submodule.liftQ_apply]
  have hf_norm : ∀ x : S, ‖fLin x‖ = ‖x‖ := by
    intro x
    obtain ⟨c, rfl⟩ := hsurjU x
    rw [hf_apply c]
    exact (norm_linearCombination_eq_of_inner_eq u v huv c).symm
  have hf_surj : Function.Surjective fLin := by
    rintro ⟨y, hy⟩
    rw [← hrangeV] at hy
    obtain ⟨c, rfl⟩ := hy
    exact ⟨FuR c, hf_apply c⟩
  refine ⟨LinearIsometryEquiv.ofSurjective { toLinearMap := fLin, norm_map' := hf_norm } hf_surj,
    fun i ↦ ?_⟩
  let c : Fin k → ℝ := Pi.single i 1
  have huc : Fu c = u i := by simp [Fu, c, Fintype.linearCombination_apply]
  have hvc : Fv c = v i := by simp [Fv, c, Fintype.linearCombination_apply]
  have hx : (⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩ : S) = FuR c := Subtype.ext huc.symm
  change (fLin ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩ : E) = v i
  rw [hx, hf_apply c]
  exact hvc

/-- **Linear Gram-matrix congruence**: if two finite families `u, v : Fin k → E` in a
finite-dimensional real inner product space have identical Gram matrices
`⟪u i, u j⟫_ℝ = ⟪v i, v j⟫_ℝ`, then there exists a linear isometry equivalence
`g : E ≃ₗᵢ[ℝ] E` mapping `u i` to `v i` for every `i`. -/
theorem exists_linearIsometryEquiv_of_inner_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} (u v : Fin k → E)
    (huv : ∀ i j : Fin k, ⟪u i, u j⟫_ℝ = ⟪v i, v j⟫_ℝ) :
    ∃ g : E ≃ₗᵢ[ℝ] E, ∀ i : Fin k, g (u i) = v i := by
  let S := Submodule.span ℝ (Set.range u)
  let T := Submodule.span ℝ (Set.range v)
  obtain ⟨gST, hgST⟩ := exists_spanLinearIsometryEquiv u v huv
  have hdim_ST : Module.finrank ℝ S = Module.finrank ℝ T := gST.toLinearEquiv.finrank_eq
  have hdim_orth : Module.finrank ℝ Sᗮ = Module.finrank ℝ Tᗮ := by
    have hS := Submodule.finrank_add_finrank_orthogonal S
    have hT := Submodule.finrank_add_finrank_orthogonal T
    omega
  let bS := stdOrthonormalBasis ℝ Sᗮ
  let bT := (stdOrthonormalBasis ℝ Tᗮ).reindex (finCongr hdim_orth.symm)
  let gOrth : Sᗮ ≃ₗᵢ[ℝ] Tᗮ := bS.repr.trans bT.repr.symm
  let pS : E →ₗ[ℝ] S := S.starProjection.toLinearMap.codRestrict S S.starProjection_apply_mem
  let pOrth : E →ₗ[ℝ] Sᗮ :=
    Sᗮ.starProjection.toLinearMap.codRestrict Sᗮ Sᗮ.starProjection_apply_mem
  let gLin : E →ₗ[ℝ] E :=
    (T.subtype.comp (gST.toLinearEquiv.toLinearMap.comp pS)) +
      (Tᗮ.subtype.comp (gOrth.toLinearEquiv.toLinearMap.comp pOrth))
  have hg_norm : ∀ x : E, ‖gLin x‖ = ‖x‖ := by
    intro x
    have horthT : ⟪(gST (pS x) : E), (gOrth (pOrth x) : E)⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (gST (pS x)).2 (gOrth (pOrth x)).2
    have horthS : ⟪(pS x : E), (pOrth x : E)⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (pS x).2 (pOrth x).2
    have hsq : ‖gLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      have hsum : gLin x = (gST (pS x) : E) + (gOrth (pOrth x) : E) := rfl
      rw [hsum, norm_add_sq_real, horthT, mul_zero, add_zero]
      have hxsum : x = (pS x : E) + (pOrth x : E) :=
        (S.starProjection_add_starProjection_orthogonal x).symm
      calc ‖(gST (pS x) : E)‖ ^ 2 + ‖(gOrth (pOrth x) : E)‖ ^ 2
          = ‖gST (pS x)‖ ^ 2 + ‖gOrth (pOrth x)‖ ^ 2 := rfl
        _ = ‖pS x‖ ^ 2 + ‖pOrth x‖ ^ 2 := by rw [gST.norm_map, gOrth.norm_map]
        _ = ‖(pS x : E)‖ ^ 2 + ‖(pOrth x : E)‖ ^ 2 := rfl
        _ = ‖(pS x : E) + (pOrth x : E)‖ ^ 2 := by
            rw [norm_add_sq_real, horthS, mul_zero, add_zero]
        _ = ‖x‖ ^ 2 := by rw [← hxsum]
    nlinarith [norm_nonneg (gLin x), norm_nonneg x]
  let gIso : E →ₗᵢ[ℝ] E := { toLinearMap := gLin, norm_map' := hg_norm }
  have hg_surj : Function.Surjective gIso :=
    gLin.surjective_of_injective gIso.injective
  refine ⟨LinearIsometryEquiv.ofSurjective gIso hg_surj, fun i ↦ ?_⟩
  have hui : u i ∈ S := Submodule.subset_span ⟨i, rfl⟩
  have hpS_val : (pS (u i) : E) = u i := Submodule.starProjection_eq_self_iff.mpr hui
  have hpS_eq : pS (u i) = ⟨u i, hui⟩ := Subtype.ext hpS_val
  have hpOrth_val : (pOrth (u i) : E) = 0 := by
    have hsum := S.starProjection_add_starProjection_orthogonal (u i)
    change (pS (u i) : E) + (pOrth (u i) : E) = u i at hsum
    rw [hpS_val] at hsum
    have h0 : u i + (pOrth (u i) : E) = u i + 0 := by simpa using hsum
    exact add_left_cancel h0
  have hpOrth_eq : pOrth (u i) = 0 := Subtype.ext hpOrth_val
  change gLin (u i) = v i
  have hsum : gLin (u i) = (gST (pS (u i)) : E) + (gOrth (pOrth (u i)) : E) := rfl
  rw [hsum, hpS_eq, hpOrth_eq, map_zero, Submodule.coe_zero, add_zero]
  exact hgST i

/-- **Orthogonal matrix Gram congruence**: two finite families
`u, v : Fin k → EuclideanSpace ℝ (Fin n)` with identical Gram matrices
`⟪u i, u j⟫_ℝ = ⟪v i, v j⟫_ℝ` are mapped to each other by an orthogonal matrix
`R : Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem exists_orthogonalGroup_map_eq_of_inner_eq {n k : ℕ}
    (u v : Fin k → EuclideanSpace ℝ (Fin n))
    (huv : ∀ i j : Fin k, ⟪u i, u j⟫_ℝ = ⟪v i, v j⟫_ℝ) :
    ∃ R : Matrix.orthogonalGroup (Fin n) ℝ,
      ∀ i : Fin k, Matrix.UnitaryGroup.toLinearIsometryEquiv R (u i) = v i := by
  obtain ⟨g, hg⟩ := exists_linearIsometryEquiv_of_inner_eq u v huv
  obtain ⟨R, hR⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective g
  exact ⟨R, fun i ↦ by rw [hR, hg i]⟩

/-- **Euclidean congruence from squared distances**: if two nonempty finite point configurations
`a, b : Fin (k + 1) → EuclideanSpace ℝ (Fin n)` have equal pairwise squared distances, then
there exist an orthogonal matrix `R : Matrix.orthogonalGroup (Fin n) ℝ` and a translation vector
`v : EuclideanSpace ℝ (Fin n)` such that `R (a i) + v = b i` for every `i`. -/
theorem exists_euclidean_congruence_of_dist_sq_eq {n k : ℕ}
    (a b : Fin (k + 1) → EuclideanSpace ℝ (Fin n))
    (hab : ∀ i j : Fin (k + 1), dist (a i) (a j) ^ 2 = dist (b i) (b j) ^ 2) :
    ∃ (R : Matrix.orthogonalGroup (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)),
      ∀ i : Fin (k + 1), Matrix.UnitaryGroup.toLinearIsometryEquiv R (a i) + v = b i := by
  let u : Fin (k + 1) → EuclideanSpace ℝ (Fin n) := fun i ↦ a i - a 0
  let w : Fin (k + 1) → EuclideanSpace ℝ (Fin n) := fun i ↦ b i - b 0
  have huv : ∀ i j : Fin (k + 1), ⟪u i, u j⟫_ℝ = ⟪w i, w j⟫_ℝ := by
    intro i j
    have hnorm_u : ∀ x y : EuclideanSpace ℝ (Fin n),
        2 * ⟪x, y⟫_ℝ = ‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x - y‖ ^ 2 := fun x y ↦ by
      rw [norm_sub_sq_real]
      ring
    have h1 : ‖u i‖ ^ 2 = dist (a i) (a 0) ^ 2 := by rw [dist_eq_norm]
    have h2 : ‖u j‖ ^ 2 = dist (a j) (a 0) ^ 2 := by rw [dist_eq_norm]
    have h3 : ‖u i - u j‖ ^ 2 = dist (a i) (a j) ^ 2 := by
      have : u i - u j = a i - a j := by simp only [u]; abel
      rw [this, dist_eq_norm]
    have k1 : ‖w i‖ ^ 2 = dist (b i) (b 0) ^ 2 := by rw [dist_eq_norm]
    have k2 : ‖w j‖ ^ 2 = dist (b j) (b 0) ^ 2 := by rw [dist_eq_norm]
    have k3 : ‖w i - w j‖ ^ 2 = dist (b i) (b j) ^ 2 := by
      have : w i - w j = b i - b j := by simp only [w]; abel
      rw [this, dist_eq_norm]
    have hpol := hnorm_u (u i) (u j)
    have kpol := hnorm_u (w i) (w j)
    rw [h1, h2, h3, hab i 0, hab j 0, hab i j, ← k1, ← k2, ← k3] at hpol
    linarith
  obtain ⟨R, hR⟩ := exists_orthogonalGroup_map_eq_of_inner_eq u w huv
  refine ⟨R, b 0 - Matrix.UnitaryGroup.toLinearIsometryEquiv R (a 0), fun i ↦ ?_⟩
  have hi := hR i
  simp only [u, w, map_sub] at hi
  calc Matrix.UnitaryGroup.toLinearIsometryEquiv R (a i) +
        (b 0 - Matrix.UnitaryGroup.toLinearIsometryEquiv R (a 0))
      = (Matrix.UnitaryGroup.toLinearIsometryEquiv R (a i) -
          Matrix.UnitaryGroup.toLinearIsometryEquiv R (a 0)) + b 0 := by abel
    _ = (b i - b 0) + b 0 := by rw [hi]
    _ = b i := sub_add_cancel (b i) (b 0)

end GramCongruence

end EuclideanGeometry

/-! ### 2. Normalized Haar Probability Measure on $O(n)$ -/

namespace Matrix.OrthogonalGroup

section HaarMeasure

open MeasureTheory

instance instSecondCountableTopology (n : ℕ) :
    SecondCountableTopology (Matrix.orthogonalGroup (Fin n) ℝ) :=
  TopologicalSpace.secondCountableTopology_induced _ (Matrix (Fin n) (Fin n) ℝ) Subtype.val

instance instBorelSpace (n : ℕ) :
    BorelSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
  Subtype.borelSpace _

instance instMeasurableMul₂ (n : ℕ) :
    MeasurableMul₂ (Matrix.orthogonalGroup (Fin n) ℝ) :=
  ContinuousMul.measurableMul₂

instance instMeasurableInv (n : ℕ) :
    MeasurableInv (Matrix.orthogonalGroup (Fin n) ℝ) :=
  ⟨continuous_inv.measurable⟩

/-- The normalized Haar probability measure on `Matrix.orthogonalGroup (Fin n) ℝ`, defined as
`MeasureTheory.Measure.haarMeasure ⊤` on the compact group $O(n)$. -/
noncomputable def haarProbMeasure (n : ℕ) : Measure (Matrix.orthogonalGroup (Fin n) ℝ) :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts
    (Matrix.orthogonalGroup (Fin n) ℝ))

/-- Definitional characterization of `Matrix.OrthogonalGroup.haarProbMeasure`. -/
theorem haarProbMeasure_def (n : ℕ) :
    haarProbMeasure n = Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts
      (Matrix.orthogonalGroup (Fin n) ℝ)) := rfl

instance instIsHaarMeasureHaarProbMeasure (n : ℕ) :
    (haarProbMeasure n).IsHaarMeasure := by rw [haarProbMeasure_def]; infer_instance

instance instIsProbabilityMeasureHaarProbMeasure (n : ℕ) :
    IsProbabilityMeasure (haarProbMeasure n) where
  measure_univ := by
    rw [haarProbMeasure_def, ← TopologicalSpace.PositiveCompacts.coe_top
      (α := Matrix.orthogonalGroup (Fin n) ℝ)]
    exact Measure.haarMeasure_self

instance instIsMulLeftInvariantHaarProbMeasure (n : ℕ) :
    (haarProbMeasure n).IsMulLeftInvariant := inferInstance

instance instIsMulRightInvariantHaarProbMeasure (n : ℕ) :
    (haarProbMeasure n).IsMulRightInvariant :=
  Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure (haarProbMeasure n)

instance instIsInvInvariantHaarProbMeasure (n : ℕ) :
    (haarProbMeasure n).IsInvInvariant :=
  Measure.isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure (haarProbMeasure n)

/-- Any left-invariant probability measure on $O(n)$ coincides with `haarProbMeasure n`. -/
theorem eq_haarProbMeasure_of_isMulLeftInvariant (n : ℕ)
    (ν : Measure (Matrix.orthogonalGroup (Fin n) ℝ))
    [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] :
    ν = haarProbMeasure n :=
  Measure.isMulLeftInvariant_eq_of_measure_univ_eq ν (haarProbMeasure n) (by simp)

end HaarMeasure

end Matrix.OrthogonalGroup

/-! ### 3. Exact Algebraic Coordinates in $\mathbb{Q}(\sqrt{3}, \sqrt{11})$ -/

namespace EuclideanGeometry

section MoserCoordinates

/-- Exact real number in $\frac{1}{12} \mathbb{Z}[\sqrt{3}, \sqrt{11}]$ encoded by the integer
quadruple `(c0, c3, c11, c33)` representing `(c0 + c3 * √3 + c11 * √11 + c33 * √33) / 12`. -/
@[ext]
structure MoserQuartic where
  /-- Rational numerator coefficient of `1 / 12`. -/
  c0 : ℤ
  /-- Numerator coefficient of `√3 / 12`. -/
  c3 : ℤ
  /-- Numerator coefficient of `√11 / 12`. -/
  c11 : ℤ
  /-- Numerator coefficient of `√33 / 12`. -/
  c33 : ℤ
  deriving DecidableEq

/-- Real value `(c0 + c3 * √3 + c11 * √11 + c33 * √33) / 12` represented by a
`MoserQuartic`. -/
noncomputable def MoserQuartic.toReal (x : MoserQuartic) : ℝ :=
  ((x.c0 : ℝ) + (x.c3 : ℝ) * Real.sqrt 3 + (x.c11 : ℝ) * Real.sqrt 11 +
    (x.c33 : ℝ) * Real.sqrt 33) / 12

/-- Definitional unfolding of `MoserQuartic.toReal`. -/
theorem MoserQuartic.toReal_def (x : MoserQuartic) :
    x.toReal = ((x.c0 : ℝ) + (x.c3 : ℝ) * Real.sqrt 3 + (x.c11 : ℝ) * Real.sqrt 11 +
      (x.c33 : ℝ) * Real.sqrt 33) / 12 := rfl

/-- Exact planar coordinate pair in
$\left(\frac{1}{12} \mathbb{Z}[\sqrt{3}, \sqrt{11}]\right)^2$. -/
abbrev MoserPoint := MoserQuartic × MoserQuartic

/-- Point in `EuclideanSpace ℝ (Fin 2)` represented by a `MoserPoint`. -/
noncomputable def MoserPoint.toPlane (p : MoserPoint) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1.toReal, p.2.toReal]

/-- Definitional unfolding of `MoserPoint.toPlane`. -/
theorem MoserPoint.toPlane_def (p : MoserPoint) :
    p.toPlane = WithLp.toLp 2 ![p.1.toReal, p.2.toReal] := rfl

/-- Coordinate evaluation of `MoserPoint.toPlane`. -/
@[simp, grind =]
theorem MoserPoint.toPlane_apply (p : MoserPoint) (i : Fin 2) :
    p.toPlane i = ![p.1.toReal, p.2.toReal] i := rfl

/-- Exact planar point $a + b\omega + c\eta + d\omega\eta$ in the Moser lattice, where
$\omega = (1 + i\sqrt{3})/2$ and $\eta = (5 + i\sqrt{11})/6$. -/
def moserCoord (a b c d : ℤ) : MoserPoint :=
  (⟨12 * a + 6 * b + 10 * c + 5 * d, 0, 0, -d⟩,
   ⟨0, 6 * b + 5 * d, 2 * c + d, 0⟩)

/-- Definitional unfolding of `moserCoord`. -/
theorem moserCoord_def (a b c d : ℤ) :
    moserCoord a b c d =
      (⟨12 * a + 6 * b + 10 * c + 5 * d, 0, 0, -d⟩,
       ⟨0, 6 * b + 5 * d, 2 * c + d, 0⟩) := rfl

/-- First coordinate of `moserCoord a b c d` in `ℝ`. -/
theorem moserCoord_fst_toReal (a b c d : ℤ) :
    (moserCoord a b c d).1.toReal =
      (a : ℝ) + (b : ℝ) / 2 + 5 * (c : ℝ) / 6 + (5 - Real.sqrt 33) * (d : ℝ) / 12 := by
  simp only [moserCoord_def, MoserQuartic.toReal_def]
  push_cast
  ring

/-- Second coordinate of `moserCoord a b c d` in `ℝ`. -/
theorem moserCoord_snd_toReal (a b c d : ℤ) :
    (moserCoord a b c d).2.toReal =
      Real.sqrt 3 * (b : ℝ) / 2 + Real.sqrt 11 * (c : ℝ) / 6 +
        (Real.sqrt 11 + 5 * Real.sqrt 3) * (d : ℝ) / 12 := by
  simp only [moserCoord_def, MoserQuartic.toReal_def]
  push_cast
  ring

/-- Exact integer four-tuple `(n0, n3, n11, n33)` such that
`144 * dist p.toPlane q.toPlane ^ 2 = n0 + n3 * √3 + n11 * √11 + n33 * √33`. -/
def MoserPoint.distSqNum (p q : MoserPoint) : ℤ × ℤ × ℤ × ℤ :=
  let dx0 := p.1.c0 - q.1.c0
  let dx3 := p.1.c3 - q.1.c3
  let dx11 := p.1.c11 - q.1.c11
  let dx33 := p.1.c33 - q.1.c33
  let dy0 := p.2.c0 - q.2.c0
  let dy3 := p.2.c3 - q.2.c3
  let dy11 := p.2.c11 - q.2.c11
  let dy33 := p.2.c33 - q.2.c33
  ( dx0 * dx0 + 3 * (dx3 * dx3) + 11 * (dx11 * dx11) + 33 * (dx33 * dx33) +
      (dy0 * dy0 + 3 * (dy3 * dy3) + 11 * (dy11 * dy11) + 33 * (dy33 * dy33)),
    2 * (dx0 * dx3 + 11 * (dx11 * dx33) + (dy0 * dy3 + 11 * (dy11 * dy33))),
    2 * (dx0 * dx11 + 3 * (dx3 * dx33) + (dy0 * dy11 + 3 * (dy3 * dy33))),
    2 * (dx0 * dx33 + dx3 * dx11 + (dy0 * dy33 + dy3 * dy11)) )

/-- Definitional unfolding of `MoserPoint.distSqNum`. -/
theorem MoserPoint.distSqNum_def (p q : MoserPoint) :
    p.distSqNum q =
      let dx0 := p.1.c0 - q.1.c0
      let dx3 := p.1.c3 - q.1.c3
      let dx11 := p.1.c11 - q.1.c11
      let dx33 := p.1.c33 - q.1.c33
      let dy0 := p.2.c0 - q.2.c0
      let dy3 := p.2.c3 - q.2.c3
      let dy11 := p.2.c11 - q.2.c11
      let dy33 := p.2.c33 - q.2.c33
      ( dx0 * dx0 + 3 * (dx3 * dx3) + 11 * (dx11 * dx11) + 33 * (dx33 * dx33) +
          (dy0 * dy0 + 3 * (dy3 * dy3) + 11 * (dy11 * dy11) + 33 * (dy33 * dy33)),
        2 * (dx0 * dx3 + 11 * (dx11 * dx33) + (dy0 * dy3 + 11 * (dy11 * dy33))),
        2 * (dx0 * dx11 + 3 * (dx3 * dx33) + (dy0 * dy11 + 3 * (dy3 * dy33))),
        2 * (dx0 * dx33 + dx3 * dx11 + (dy0 * dy33 + dy3 * dy11)) ) := rfl

private lemma quartic_sq_identity (a b c d : ℝ) :
    (a + b * Real.sqrt 3 + c * Real.sqrt 11 + d * Real.sqrt 33) ^ 2 =
      (a * a + 3 * (b * b) + 11 * (c * c) + 33 * (d * d)) +
        2 * (a * b + 11 * (c * d)) * Real.sqrt 3 +
        2 * (a * c + 3 * (b * d)) * Real.sqrt 11 +
        2 * (a * d + b * c) * Real.sqrt 33 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have h33 : Real.sqrt 33 = Real.sqrt 3 * Real.sqrt 11 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  rw [h33]
  ring_nf
  rw [h3, h11]
  ring

/-- Exact algebraic formula for `144 * dist p.toPlane q.toPlane ^ 2` in terms of `p.distSqNum q`. -/
theorem moserPoint_dist_sq_eq (p q : MoserPoint) :
    let t := p.distSqNum q
    144 * dist p.toPlane q.toPlane ^ 2 =
      (t.1 : ℝ) + (t.2.1 : ℝ) * Real.sqrt 3 + (t.2.2.1 : ℝ) * Real.sqrt 11 +
        (t.2.2.2 : ℝ) * Real.sqrt 33 := by
  have hdist : dist p.toPlane q.toPlane ^ 2 =
      (p.1.toReal - q.1.toReal) ^ 2 + (p.2.toReal - q.2.toReal) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp [MoserPoint.toPlane_def, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have hx : 12 * (p.1.toReal - q.1.toReal) =
      ((p.1.c0 - q.1.c0 : ℤ) : ℝ) + ((p.1.c3 - q.1.c3 : ℤ) : ℝ) * Real.sqrt 3 +
        ((p.1.c11 - q.1.c11 : ℤ) : ℝ) * Real.sqrt 11 +
        ((p.1.c33 - q.1.c33 : ℤ) : ℝ) * Real.sqrt 33 := by
    simp only [MoserQuartic.toReal_def]
    push_cast
    ring
  have hy : 12 * (p.2.toReal - q.2.toReal) =
      ((p.2.c0 - q.2.c0 : ℤ) : ℝ) + ((p.2.c3 - q.2.c3 : ℤ) : ℝ) * Real.sqrt 3 +
        ((p.2.c11 - q.2.c11 : ℤ) : ℝ) * Real.sqrt 11 +
        ((p.2.c33 - q.2.c33 : ℤ) : ℝ) * Real.sqrt 33 := by
    simp only [MoserQuartic.toReal_def]
    push_cast
    ring
  have h144 : 144 * dist p.toPlane q.toPlane ^ 2 =
      (12 * (p.1.toReal - q.1.toReal)) ^ 2 + (12 * (p.2.toReal - q.2.toReal)) ^ 2 := by
    rw [hdist]
    ring
  rw [h144, hx, hy, quartic_sq_identity, quartic_sq_identity]
  simp only [MoserPoint.distSqNum_def]
  push_cast
  ring

/-- Unit-distance certificate in `MoserPoint`: if `p.distSqNum q = (144, 0, 0, 0)`, then
`dist p.toPlane q.toPlane = 1`. -/
theorem moserPoint_dist_eq_one_of_distSqNum {p q : MoserPoint}
    (h : p.distSqNum q = (144, 0, 0, 0)) :
    dist p.toPlane q.toPlane = 1 := by
  have hsq := moserPoint_dist_sq_eq p q
  rw [h] at hsq
  dsimp only at hsq
  norm_num at hsq
  rcases hsq with h1 | h2
  · exact h1
  · linarith [dist_nonneg (x := p.toPlane) (y := q.toPlane)]

/-- Congruence certificate in `MoserPoint`: equal `distSqNum` tuples imply equal squared Euclidean
distances. -/
theorem moserPoint_dist_sq_eq_of_distSqNum_eq {p₁ q₁ p₂ q₂ : MoserPoint}
    (h : p₁.distSqNum q₁ = p₂.distSqNum q₂) :
    dist p₁.toPlane q₁.toPlane ^ 2 = dist p₂.toPlane q₂.toPlane ^ 2 := by
  have h1 := moserPoint_dist_sq_eq p₁ q₁
  have h2 := moserPoint_dist_sq_eq p₂ q₂
  rw [h] at h1
  linarith

end MoserCoordinates

end EuclideanGeometry

end Papers.arxiv_2611_23097

