module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Jun Ge and Zixiang Xu,
   "The sharp asymptotic density of zero-sum-free spherical sets", arXiv:2607.05099 (v2),
   https://arxiv.org/abs/2607.05099v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Geometry.Sphere.RotationAveraging
public import Papers.arxiv_2607_05099.Defs

/-!
# Finite Configuration Averaging and Dimensional Monotonicity

Formalizes Katona finite-configuration averaging and Grassmannian/isometric-slice dimensional
monotonicity for Hong-Jun Ge and Zixiang Xu, *The sharp asymptotic density of zero-sum-free
spherical sets* (`arXiv:2607.05099v2`):

1. **Finite zero-sum-free configuration averaging**:
   averaging over `O(d)` and `SO(d)` yields $\sigma_{d-1}(A) \le M / |F|$ for any nonempty finite
   configuration $F \subseteq \mathbb{S}^{d-1}$ whose zero-sum-free subsets have size at most $M$.
2. **Dimensional monotonicity**:
   the canonical linear isometric coordinate inclusion `coordIsometry` and subspace-slice averaging
   yield $m_d \le m_r$ for $1 \le r \le d$ (and in particular $m_d \le m_{d-1}$ for $d \ge 2$),
   together with domain-boundary sharpness at $r = 0$.

## Main declarations

* `Papers.arxiv_2607_05099.isZeroSumFreeSphere_hitSet_toHomeomorphSphere`,
  `Papers.arxiv_2607_05099.ncard_hitSet_specialOrthogonal_le_of_isZeroSumFreeSphere`,
  `Papers.arxiv_2607_05099.integral_specialOrthogonalHaarMeasure_ncard_hitSet`,
  `Papers.arxiv_2607_05099.uniformSphereMeasure_real_le_of_finite_zeroSumFree_specialOrthogonal`,
  `Papers.arxiv_2607_05099.uniformSphereMeasure_real_le_of_finite_zeroSumFree`,
  `Papers.arxiv_2607_05099.maxZeroSumFreeSphereDensity_le_of_finite_zeroSumFree`:
  finite zero-sum-free configuration averaging on $\mathbb{S}^{d-1}$.
* `Papers.arxiv_2607_05099.coordIsometry`,
  `Papers.arxiv_2607_05099.uniformSphereMeasure_real_le_maxZeroSumFreeSphereDensity_of_le`,
  `Papers.arxiv_2607_05099.maxZeroSumFreeSphereDensity_anti`,
  `Papers.arxiv_2607_05099.maxZeroSumFreeSphereDensity_le_pred`,
  `Papers.arxiv_2607_05099.maxZeroSumFreeSphereDensity_le_of_le`,
  `Papers.arxiv_2607_05099.antitoneOn_maxZeroSumFreeSphereDensity`,
  `Papers.arxiv_2607_05099.maxZeroSumFreeSphereDensity_zero`,
  `Papers.arxiv_2607_05099.not_antitone_maxZeroSumFreeSphereDensity`:
  coordinate isometric embedding, dimensional monotonicity $m_d \le m_r$ ($1 \le r \le d$),
  and sharpness at $r = 0$.

## Source correspondence

* `v2v2.tex` (`arXiv:2607.05099v2`):
  - Section 3 (`\label{lem:finite-averaging}` and `\label{lem:monotonicity}`):
    `isZeroSumFreeSphere_hitSet_toHomeomorphSphere`,
    `ncard_hitSet_specialOrthogonal_le_of_isZeroSumFreeSphere`,
    `integral_specialOrthogonalHaarMeasure_ncard_hitSet`,
    `uniformSphereMeasure_real_le_of_finite_zeroSumFree_specialOrthogonal`,
    `uniformSphereMeasure_real_le_of_finite_zeroSumFree`,
    `maxZeroSumFreeSphereDensity_le_of_finite_zeroSumFree`, `coordIsometry`,
    `uniformSphereMeasure_real_le_maxZeroSumFreeSphereDensity_of_le`,
    `maxZeroSumFreeSphereDensity_anti`, `maxZeroSumFreeSphereDensity_le_pred`,
    `maxZeroSumFreeSphereDensity_le_of_le`, `antitoneOn_maxZeroSumFreeSphereDensity`,
    `maxZeroSumFreeSphereDensity_zero`, `not_antitone_maxZeroSumFreeSphereDensity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_05099

open MeasureTheory Metric Set

/-! ### 1. Finite Configuration Averaging on $\mathbb{S}^{d-1}$ -/

section FiniteAveraging

/-- For any zero-sum-free spherical set `A` and any linear isometric equivalence `g`, the
configuration hit-set `{v ∈ F | Convex.toHomeomorphSphere g v ∈ A}` is zero-sum-free. -/
theorem isZeroSumFreeSphere_hitSet_toHomeomorphSphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F A : Set (sphere (0 : E) 1)} (hA_zsf : IsZeroSumFreeSphere A)
    (g : E ≃ₗᵢ[ℝ] E) :
    IsZeroSumFreeSphere {v ∈ F | Convex.toHomeomorphSphere g v ∈ A} :=
  ((isZeroSumFreeSphere_preimage_toHomeomorphSphere_iff g).mpr hA_zsf).mono
    (fun _ hv ↦ hv.2)

/-- Under the hypotheses of finite zero-sum-free averaging, for every special orthogonal rotation
`R : Convex.specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin d))`, the hit-set
`{v ∈ F | Convex.toHomeomorphSphere R.1 v ∈ A}` has cardinality at most `M`. -/
theorem ncard_hitSet_specialOrthogonal_le_of_isZeroSumFreeSphere {d M : ℕ}
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hF_zsf : ∀ S ⊆ F, IsZeroSumFreeSphere S → S.ncard ≤ M)
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hA_zsf : IsZeroSumFreeSphere A)
    (R : Convex.specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin d))) :
    {v ∈ F | Convex.toHomeomorphSphere R.1 v ∈ A}.ncard ≤ M :=
  hF_zsf _ (sep_subset _ _) (isZeroSumFreeSphere_hitSet_toHomeomorphSphere hA_zsf R.1)

/-- For `2 ≤ d`, any finite subset `F` of `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`, and any
Borel measurable set `A`, the Haar expectation of `{v ∈ F | R(v) ∈ A}.ncard` over
`Convex.specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin d))` equals `|F| * σ_{d-1}(A)`. -/
theorem integral_specialOrthogonalHaarMeasure_ncard_hitSet {d : ℕ} (hd : 2 ≤ d)
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hF_fin : F.Finite)
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hA_meas : MeasurableSet A) :
    ∫ R : Convex.specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin d)),
        ({v ∈ F | Convex.toHomeomorphSphere R.1 v ∈ A}.ncard : ℝ)
        ∂Convex.specialOrthogonalHaarMeasure (EuclideanSpace ℝ (Fin d)) =
      (F.ncard : ℝ) *
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A := by
  let _ : Fintype F := hF_fin.fintype
  have hfinrank : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using hd
  have hhit : ∀ R : Convex.specialOrthogonalSubgroup (EuclideanSpace ℝ (Fin d)),
      {x : F | Convex.toHomeomorphSphere R.1 x.1 ∈ A}.ncard =
        {v ∈ F | Convex.toHomeomorphSphere R.1 v ∈ A}.ncard := fun R ↦ by
    have himg : ((↑) : F → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ''
        {x : F | Convex.toHomeomorphSphere R.1 x.1 ∈ A} =
        {v ∈ F | Convex.toHomeomorphSphere R.1 v ∈ A} := by
      ext v
      exact ⟨fun ⟨x, hx, hxv⟩ ↦ hxv ▸ ⟨x.2, hx⟩, fun ⟨hvF, hvA⟩ ↦ ⟨⟨v, hvF⟩, hvA, rfl⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hcard : Fintype.card F = F.ncard := by
    rw [← Nat.card_eq_fintype_card]
    rfl
  simp_rw [← hhit]
  rw [Convex.integral_specialOrthogonalHaarMeasure_ncard_toHomeomorphSphere_mem hfinrank
    Subtype.val hA_meas, hcard]

/-- Special-orthogonal (`SO(d)`, `2 ≤ d`) finite zero-sum-free configuration averaging: if `F` is a
nonempty finite subset of `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` whose zero-sum-free
subsets have cardinality at most `M`, then every Borel measurable zero-sum-free subset `A` satisfies
`σ_{d-1}(A) ≤ M / |F|`. -/
theorem uniformSphereMeasure_real_le_of_finite_zeroSumFree_specialOrthogonal {d M : ℕ}
    (hd : 2 ≤ d) {F : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hF_fin : F.Finite) (hF_ne : F.Nonempty)
    (hF_zsf : ∀ S ⊆ F, IsZeroSumFreeSphere S → S.ncard ≤ M)
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hA_meas : MeasurableSet A) (hA_zsf : IsZeroSumFreeSphere A) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A ≤
      (M : ℝ) / (F.ncard : ℝ) := by
  have hfinrank : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using hd
  exact Convex.uniformSphereMeasure_real_le_of_forall_specialOrthogonal_ncard_le
    hfinrank hF_fin hF_ne hA_meas fun g hg ↦
      ncard_hitSet_specialOrthogonal_le_of_isZeroSumFreeSphere hF_zsf hA_zsf ⟨g, hg⟩

/-- **Finite zero-sum-free configuration averaging**: if `F` is a nonempty finite subset of
`Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` such that every zero-sum-free subset of `F` has
cardinality at most `M`, then every Borel measurable zero-sum-free subset `A` satisfies
`(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A ≤ M / F.ncard`. -/
theorem uniformSphereMeasure_real_le_of_finite_zeroSumFree {d M : ℕ}
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hF_fin : F.Finite) (hF_ne : F.Nonempty)
    (hF_zsf : ∀ S ⊆ F, IsZeroSumFreeSphere S → S.ncard ≤ M)
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hA_meas : MeasurableSet A) (hA_zsf : IsZeroSumFreeSphere A) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A ≤
      (M : ℝ) / (F.ncard : ℝ) :=
  Convex.uniformSphereMeasure_real_le_of_forall_orthogonal_ncard_le hF_fin hF_ne hA_meas fun g ↦
    hF_zsf _ (sep_subset _ _) (isZeroSumFreeSphere_hitSet_toHomeomorphSphere hA_zsf g)

/-- Supremum form of finite zero-sum-free configuration averaging: if `F` is a nonempty finite
subset of `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` whose zero-sum-free subsets have
cardinality at most `M`, then `maxZeroSumFreeSphereDensity d ≤ M / F.ncard`. -/
theorem maxZeroSumFreeSphereDensity_le_of_finite_zeroSumFree {d M : ℕ}
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hF_fin : F.Finite) (hF_ne : F.Nonempty)
    (hF_zsf : ∀ S ⊆ F, IsZeroSumFreeSphere S → S.ncard ≤ M) :
    maxZeroSumFreeSphereDensity d ≤ (M : ℝ) / (F.ncard : ℝ) :=
  maxZeroSumFreeSphereDensity_le_iff.mpr fun _ hA_meas hA_zsf ↦
    uniformSphereMeasure_real_le_of_finite_zeroSumFree hF_fin hF_ne hF_zsf hA_meas hA_zsf

end FiniteAveraging

/-! ### 2. Isometric Coordinate Inclusion and Dimensional Monotonicity -/

section CoordIsometry

/-- Canonical linear isometric coordinate inclusion
`EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)` for `r ≤ d`, extending vectors by zero
outside the first `r` coordinates along `Fin.castLEEmb hrd`. -/
noncomputable def coordIsometry {r d : ℕ} (hrd : r ≤ d) :
    EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hrd)

/-- Definitional unfolding of `coordIsometry`. -/
theorem coordIsometry_def {r d : ℕ} (hrd : r ≤ d) :
    coordIsometry hrd = LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hrd) := by
  rfl

/-- Evaluating `coordIsometry hrd x` at `Fin.castLE hrd i` recovers `x i`. -/
@[simp, grind =]
theorem coordIsometry_apply_castLE {r d : ℕ} (hrd : r ≤ d)
    (x : EuclideanSpace ℝ (Fin r)) (i : Fin r) :
    coordIsometry hrd x (Fin.castLE hrd i) = x i := by
  change Function.extend (Fin.castLEEmb hrd) x.ofLp 0 (Fin.castLEEmb hrd i) = x i
  exact (Fin.castLEEmb hrd).injective.extend_apply x.ofLp 0 i

/-- Evaluating `coordIsometry hrd x` at any index `j` with `r ≤ j.1` yields `0`. -/
theorem coordIsometry_apply_of_le {r d : ℕ} (hrd : r ≤ d)
    (x : EuclideanSpace ℝ (Fin r)) {j : Fin d} (hj : r ≤ j.1) :
    coordIsometry hrd x j = 0 := by
  rw [coordIsometry_def]
  refine LinearIsometry.piLpExtendByZero_apply_eq_zero (p := 2) (𝕜 := ℝ) (E := ℝ) ?_ x
  rintro ⟨i, hi⟩
  have hij : i.1 = j.1 := congrArg Fin.val hi
  omega

/-- `coordIsometry hrd` maps standard basis multiples `EuclideanSpace.single i c` to
`EuclideanSpace.single (Fin.castLE hrd i) c`. -/
@[simp, grind =]
theorem coordIsometry_single {r d : ℕ} (hrd : r ≤ d) (i : Fin r) (c : ℝ) :
    coordIsometry hrd (EuclideanSpace.single i c) =
      EuclideanSpace.single (Fin.castLE hrd i) c := by
  simp [coordIsometry_def]

end CoordIsometry

section Monotonicity

/-- **Subspace-slice zero-sum-free measure bound**: for `1 ≤ r ≤ d` and every Borel measurable
zero-sum-free subset `A ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`,
`(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A ≤ maxZeroSumFreeSphereDensity r`. -/
theorem uniformSphereMeasure_real_le_maxZeroSumFreeSphereDensity_of_le {r d : ℕ}
    (hr : 1 ≤ r) (hrd : r ≤ d)
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hA_meas : MeasurableSet A) (hA_zsf : IsZeroSumFreeSphere A) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A ≤
      maxZeroSumFreeSphereDensity r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin r)) := by
    let i₀ : Fin r := ⟨0, hr⟩
    refine ⟨⟨EuclideanSpace.single i₀ (1 : ℝ), 0, fun h ↦ ?_⟩⟩
    have h0 : (EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin r)) i₀ = 0 := by simp [h]
    simp at h0
  refine Convex.uniformSphereMeasure_real_le_of_forall_isometry_preimage_le
    (coordIsometry hrd) hA_meas fun g ↦ ?_
  let ι_g : EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    g.toLinearIsometry.comp (coordIsometry hrd)
  exact le_maxZeroSumFreeSphereDensity
    (ι_g.continuous_unitSphereMap.measurable hA_meas)
    (hA_zsf.preimage_unitSphereMap ι_g)

/-- **Dimensional monotonicity of `maxZeroSumFreeSphereDensity`**: for `1 ≤ r` and `r ≤ d`,
`maxZeroSumFreeSphereDensity d ≤ maxZeroSumFreeSphereDensity r`. -/
theorem maxZeroSumFreeSphereDensity_anti {r d : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d) :
    maxZeroSumFreeSphereDensity d ≤ maxZeroSumFreeSphereDensity r :=
  maxZeroSumFreeSphereDensity_le_iff.mpr fun _ hA_meas hA_zsf ↦
    uniformSphereMeasure_real_le_maxZeroSumFreeSphereDensity_of_le hr hrd hA_meas hA_zsf

/-- Step-down monotonicity $m_d \le m_{d-1}$ for every dimension `d ≥ 2`. -/
theorem maxZeroSumFreeSphereDensity_le_pred {d : ℕ} (hd : 2 ≤ d) :
    maxZeroSumFreeSphereDensity d ≤ maxZeroSumFreeSphereDensity (d - 1) :=
  maxZeroSumFreeSphereDensity_anti (by omega) (Nat.sub_le d 1)

/-- **Propagation of upper bounds across dimensions**: if `1 ≤ r`,
`maxZeroSumFreeSphereDensity r ≤ β`, and `r ≤ d`, then
`maxZeroSumFreeSphereDensity d ≤ β`. -/
theorem maxZeroSumFreeSphereDensity_le_of_le {r d : ℕ} {β : ℝ} (hr : 1 ≤ r)
    (hβ : maxZeroSumFreeSphereDensity r ≤ β) (hrd : r ≤ d) :
    maxZeroSumFreeSphereDensity d ≤ β :=
  (maxZeroSumFreeSphereDensity_anti hr hrd).trans hβ

/-- `maxZeroSumFreeSphereDensity` is antitone on `Set.Ici 1`. -/
theorem antitoneOn_maxZeroSumFreeSphereDensity :
    AntitoneOn maxZeroSumFreeSphereDensity (Set.Ici 1) :=
  fun _ hr _ _ hrd ↦ maxZeroSumFreeSphereDensity_anti hr hrd

/-- In ambient dimension `0`, the unit sphere is empty and `maxZeroSumFreeSphereDensity 0`
equals `0`. -/
@[simp]
theorem maxZeroSumFreeSphereDensity_zero : maxZeroSumFreeSphereDensity 0 = 0 := by
  refine le_antisymm (maxZeroSumFreeSphereDensity_le_iff.mpr fun A _ _ ↦ ?_)
    (maxZeroSumFreeSphereDensity_nonneg 0)
  have : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
    ⟨fun x ↦ by simpa [Subsingleton.elim (x : EuclideanSpace ℝ (Fin 0)) 0] using x.2⟩
  simp [Set.eq_empty_of_isEmpty A]

/-- Domain-boundary sharpness witness: `maxZeroSumFreeSphereDensity` is not antitone on all
of `ℕ` because `maxZeroSumFreeSphereDensity 0 = 0 < 1 / 2 ≤ maxZeroSumFreeSphereDensity 2`,
confirming that the hypothesis `1 ≤ r` in `maxZeroSumFreeSphereDensity_anti` cannot be omitted. -/
theorem not_antitone_maxZeroSumFreeSphereDensity :
    ¬ Antitone maxZeroSumFreeSphereDensity := by
  intro hanti
  have h02 : maxZeroSumFreeSphereDensity 2 ≤ maxZeroSumFreeSphereDensity 0 :=
    hanti (by decide : 0 ≤ 2)
  have hhalf : (1 / 2 : ℝ) ≤ maxZeroSumFreeSphereDensity 2 :=
    one_half_le_maxZeroSumFreeSphereDensity (by decide)
  rw [maxZeroSumFreeSphereDensity_zero] at h02
  linarith

end Monotonicity

end Papers.arxiv_2607_05099
