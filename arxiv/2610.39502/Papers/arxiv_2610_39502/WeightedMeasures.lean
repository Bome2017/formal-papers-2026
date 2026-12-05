module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratyay Datta, Aniruddha Deshmukh, Ashisha
   Kumar, "On certain mapping properties of a weighted totally geodesic $k$-plane transform on
   the real hyperbolic space", arXiv:2610.39502, https://arxiv.org/abs/2610.39502v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.LorentzSpace
public import Papers.arxiv_2610_39502.SubmanifoldMeasure

/-!
# Invariant Polar Measure on `Ξ_k(ℍ^{m+1})` and Hyperbolic Weighted Spaces

This module completes the Section 2 preliminaries of Datta, Deshmukh, and Kumar
(`arXiv:2610.39502v1`), constructing in Lean with standard axioms:

1. **Standard `k`-plane orbit and invariant polar measure on `Ξ_k(ℍ^{m+1})`**:
   `stdSubspace`, `stdXiK`, `stdNormalDir`, `stdXiKAt`, `xiKMeasure m k hk` (normalized by
   `sphereArea (m - k + 1)` matching Eq. `(2.2)` of the source paper), `O(m + 1)`-invariance, and
   Lebesgue/Bochner polar integration formulas (`lintegral_xiKMeasure`, `integral_xiKMeasure`).
2. **Hyperbolic radial weighted Lebesgue and Lorentz spaces**:
   `hypWeight`, `hypWeightMeasure`, `MemWeightedLpHyp`, `weightedLpNormHyp`,
   `weightedELpNormHyp`, `xiKWeight`, `xiKWeightMeasure`, `MemWeightedLpXiK`, `weightedLpNormXiK`,
   `weightedELpNormXiK`, `weightedLinftyNormXiK`, `MemWeightedLorentzHyp`,
   `weightedLorentzNormHyp`, and `weightedELorentzNormHyp`.

## Main declarations

* `Papers.arxiv_2610_39502.stdSubspace`, `Papers.arxiv_2610_39502.stdXiK`,
  `Papers.arxiv_2610_39502.stdNormalDir`, `Papers.arxiv_2610_39502.stdXiKAt`,
  `Papers.arxiv_2610_39502.xiKMeasure`, `Papers.arxiv_2610_39502.measurePreserving_orthActXiK`,
  `Papers.arxiv_2610_39502.lintegral_xiKMeasure`,
  `Papers.arxiv_2610_39502.integral_xiKMeasure`.
* `Papers.arxiv_2610_39502.hypWeight`, `Papers.arxiv_2610_39502.hypWeightMeasure`,
  `Papers.arxiv_2610_39502.MemWeightedLpHyp`, `Papers.arxiv_2610_39502.weightedLpNormHyp`,
  `Papers.arxiv_2610_39502.xiKWeight`, `Papers.arxiv_2610_39502.xiKWeightMeasure`,
  `Papers.arxiv_2610_39502.MemWeightedLpXiK`, `Papers.arxiv_2610_39502.weightedLpNormXiK`,
  `Papers.arxiv_2610_39502.weightedLinftyNormXiK`,
  `Papers.arxiv_2610_39502.MemWeightedLorentzHyp`,
  `Papers.arxiv_2610_39502.weightedLorentzNormHyp`.

## Source correspondence

* Section 2 (`\label{HyperbolicSpacePreliminariesSection}`, lines 173–217):
  * Eq. `(2.2)`: `stdXiK`, `stdXiKAt`, `xiKMeasure`,
    `lintegral_xiKMeasure`, `integral_xiKMeasure`.
  * Eqs. `(2.3)`–`(2.6)` (`\label{WeightedLPSPace}`–`\label{WeightedLPNormXik}`) and weighted
    Lorentz space `L^{p,1}_{μ₁,μ₂}(ℍ^n)`: `hypWeightMeasure`, `MemWeightedLpHyp`,
    `weightedLpNormHyp`, `xiKWeightMeasure`, `MemWeightedLpXiK`, `weightedLpNormXiK`,
    `weightedLinftyNormXiK`, `MemWeightedLorentzHyp`, `weightedLorentzNormHyp`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Metric Set Filter Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow
open scoped ENNReal InnerProductSpace Manifold Matrix Real

namespace Papers.arxiv_2610_39502

/-! ### 1. Standard `k`-Plane Orbit and Invariant Measure on `Ξ_k(ℍ^{m+1})` -/

/-- Standard `k`-dimensional coordinate subspace `ℝ^k ≤ ℝ^{m+1}` (first `k` coordinates). -/
abbrev stdSubspace (m k : ℕ) (hk : k ≤ m) : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))) :=
  MeasureTheory.stdCoordSubspace (m + 1) k (Nat.le_succ_of_le hk)

/-- The standard `k`-dimensional totally geodesic submanifold `ℍ^k ∈ Ξ_k(ℍ^{m+1})` passing through
`hypOrigin m` along the first `k` coordinates of `ℝ^{m+1}`. -/
def stdXiK (m k : ℕ) (hk : k ≤ m) : XiK m k :=
  ⟨(ℝ ∙ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (m + 1))))) ⊔
      (stdSubspace m k hk).map (LinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin (m + 1)))),
    by
      have hdisj : Disjoint (ℝ ∙ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (m + 1)))))
          ((stdSubspace m k hk).map (LinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin (m + 1))))) := by
        refine Submodule.disjoint_def.mpr fun w hw1 hw2 ↦ ?_
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw1
        obtain ⟨v, _, hv⟩ := hw2
        have ha : a = 0 := by simpa using (congrArg Prod.fst hv).symm
        subst ha; simp
      have hdim_V : Module.finrank ℝ (stdSubspace m k hk) = k :=
        MeasureTheory.finrank_stdCoordSubspace (m + 1) k (Nat.le_succ_of_le hk)
      have hVmap : Module.finrank ℝ
          ((stdSubspace m k hk).map (LinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin (m + 1))))) = k := by
        rw [← (Submodule.equivMapOfInjective
          (LinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin (m + 1))))
          (LinearMap.inr_injective (R := ℝ) (M := ℝ)
            (M₂ := EuclideanSpace ℝ (Fin (m + 1)))) (stdSubspace m k hk)).finrank_eq, hdim_V]
      have hfin := Submodule.finrank_sup_add_finrank_inf_eq
        (ℝ ∙ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (m + 1)))))
        ((stdSubspace m k hk).map (LinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin (m + 1)))))
      have hne : ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (m + 1)))) ≠ 0 := by simp
      rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hne, hVmap] at hfin
      exact hfin.trans (Nat.add_comm 1 k),
    TauCeti.Hyperboloid.isTimelikeSubspace_iff.mpr
      ⟨((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (m + 1)))),
        Submodule.mem_sup_left (Submodule.mem_span_singleton_self _),
        by rw [lorentzForm_apply]; norm_num⟩⟩

/-- Normal direction `e_k = EuclideanSpace.single ⟨k, hk⟩ 1 ∈ (stdSubspace m k hk)ᗮ`. -/
def stdNormalDir (m k : ℕ) (hk : k ≤ m) : EuclideanSpace ℝ (Fin (m + 1)) :=
  EuclideanSpace.single ⟨k, Nat.lt_succ_of_le hk⟩ (1 : ℝ)

theorem stdNormalDir_norm (m k : ℕ) (hk : k ≤ m) : ‖stdNormalDir m k hk‖ = 1 := by
  simp [stdNormalDir]

theorem stdNormalDir_mem_orth (m k : ℕ) (hk : k ≤ m) :
    stdNormalDir m k hk ∈ (stdSubspace m k hk)ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro v hv
  have hv' : (MeasureTheory.stdCoordProj (m + 1) k (Nat.le_succ_of_le hk)).1 v = v := by
    rw [MeasureTheory.coe_stdCoordProj, Submodule.starProjection_eq_self_iff]
    exact hv
  have hsingle := MeasureTheory.stdCoordProj_apply_ofLp (m + 1) k (Nat.le_succ_of_le hk) v
    ⟨k, Nat.lt_succ_of_le hk⟩
  have h0 : v.ofLp ⟨k, Nat.lt_succ_of_le hk⟩ = 0 := by
    have hk_eq : ((MeasureTheory.stdCoordProj (m + 1) k (Nat.le_succ_of_le hk)).1 v).ofLp
        ⟨k, Nat.lt_succ_of_le hk⟩ = v.ofLp ⟨k, Nat.lt_succ_of_le hk⟩ :=
      congrArg (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x.ofLp ⟨k, Nat.lt_succ_of_le hk⟩) hv'
    rw [hk_eq] at hsingle
    simpa [lt_irrefl] using hsingle
  rw [stdNormalDir, EuclideanSpace.inner_single_left, h0, mul_zero]

private lemma mem_orthogonal_range_iff_proj_eq_zero' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {W : Submodule ℝ E} {u : E} :
    u ∈ Wᗮ ↔ W.starProjection u = 0 := by
  constructor
  · intro hu
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem W) ?_
    intro w hw
    rw [sub_zero]
    exact (Submodule.mem_orthogonal' W u).mp hu w hw
  · intro hu
    rw [Submodule.mem_orthogonal']
    intro w hw
    have hmem : u - W.starProjection u ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal u
    rw [hu, sub_zero] at hmem
    exact (Submodule.mem_orthogonal' W u).mp hmem w hw

/-- Translated standard `k`-plane `stdXiKAt m k hk θ` at signed hyperbolic distance `|θ|` from
`hypOrigin m` along normal direction `stdNormalDir m k hk`, corresponding in the normal bundle to
`(stdCoordProj (m + 1) k _, θ • stdNormalDir m k hk)`. -/
def stdXiKAt (m k : ℕ) (hk : k ≤ m) (θ : ℝ) : XiK m k :=
  (xiKNormalBundleEquiv m k).symm
    ⟨(MeasureTheory.stdCoordProj (m + 1) k (Nat.le_succ_of_le hk), θ • stdNormalDir m k hk),
      by
        rw [MeasureTheory.coe_stdCoordProj]
        exact mem_orthogonal_range_iff_proj_eq_zero'.mp
          ((stdSubspace m k hk)ᗮ.smul_mem θ (stdNormalDir_mem_orth m k hk))⟩

/-- Normal bundle coordinates of `stdXiKAt m k hk θ`. -/
@[simp]
theorem xiKNormalBundleEquiv_stdXiKAt (m k : ℕ) (hk : k ≤ m) (θ : ℝ) :
    (xiKNormalBundleEquiv m k (stdXiKAt m k hk θ)).1 =
      (MeasureTheory.stdCoordProj (m + 1) k (Nat.le_succ_of_le hk), θ • stdNormalDir m k hk) :=
  congrArg Subtype.val ((xiKNormalBundleEquiv m k).apply_symm_apply _)

@[simp]
theorem stdXiKAt_zero (m k : ℕ) (hk : k ≤ m) : stdXiKAt m k hk 0 = stdXiK m k hk := by
  apply eq_of_xiKSlice_eq_of_originFoot_eq
  · have heq := congrArg Prod.fst (xiKNormalBundleEquiv_stdXiKAt m k hk 0)
    rw [xiKNormalBundleEquiv_apply_fst] at heq
    have hproj := congrArg (fun p : projectionGrassmannian (EuclideanSpace ℝ (Fin (m + 1))) k ↦
      LinearMap.range p.1.toLinearMap) heq
    dsimp only at hproj
    rw [Submodule.range_starProjection, MeasureTheory.range_stdCoordProj] at hproj
    rw [hproj]
    ext v; rw [mem_xiKSlice_iff]
    change v ∈ stdSubspace m k hk ↔
      ((0 : ℝ), v) ∈ (ℝ ∙ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (m + 1))))) ⊔
        (stdSubspace m k hk).map (LinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin (m + 1))))
    constructor
    · intro hv; exact Submodule.mem_sup_right ⟨v, hv, rfl⟩
    · intro hv
      obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ := Submodule.mem_sup.mp hv
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
      obtain ⟨v', hv', rfl⟩ := hw₂
      have ha : a = 0 := by simpa using congrArg Prod.fst hsum
      subst ha
      have hv_eq : v' = v := by simpa using congrArg Prod.snd hsum
      exact hv_eq ▸ hv'
  · have heq := congrArg Prod.snd (xiKNormalBundleEquiv_stdXiKAt m k hk 0)
    rw [xiKNormalBundleEquiv_apply_snd, zero_smul] at heq
    have hdist : distOriginXiK (stdXiKAt m k hk 0) = 0 := by
      rw [← norm_xiKNormalVec, heq, norm_zero]
    rw [distOriginXiK_def] at hdist
    have hfoot1 : originFoot (stdXiKAt m k hk 0) = hypOrigin m :=
      (hypDist_eq_zero.mp hdist).symm
    have h0_mem : hypOrigin m ∈ xiKSet (stdXiK m k hk) := by
      rw [mem_xiKSet_iff, ofWithMetric_hypOrigin, hypLift_zero]
      exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
    have hfoot2 : originFoot (stdXiK m k hk) = hypOrigin m :=
      (hypDist_eq_zero.mp (by
        rw [← distOriginXiK_def]; exact distOriginXiK_eq_zero_iff.mpr h0_mem)).symm
    rw [hfoot1, hfoot2]

@[simp]
theorem distOriginXiK_stdXiKAt (m k : ℕ) (hk : k ≤ m) {θ : ℝ} (hθ : 0 ≤ θ) :
    distOriginXiK (stdXiKAt m k hk θ) = θ := by
  have heq : (xiKNormalBundleEquiv m k (stdXiKAt m k hk θ)).1.2 = θ • stdNormalDir m k hk :=
    congrArg (fun p : XiKNormalBundle m k ↦ p.1.2)
      ((xiKNormalBundleEquiv m k).apply_symm_apply _)
  rw [xiKNormalBundleEquiv_apply_snd] at heq
  rw [← norm_xiKNormalVec, heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ,
    stdNormalDir_norm, mul_one]

/-- The canonical `O(m + 1)`-invariant polar measure `dξ` on `Ξ_k(ℍ^{m+1})`: pushforward of
`orthogonalHaarProbMeasure (m + 1) × ((volume.restrict (Ioi 0)).withDensity (|S^{m-k}| sinh^{m-k} θ
cosh^k θ))` along `(Q, θ) ↦ orthActXiK Q (stdXiKAt m k hk θ)`. -/
def xiKMeasure (m k : ℕ) (hk : k ≤ m) : Measure (XiK m k) :=
  ((MeasureTheory.orthogonalHaarProbMeasure (m + 1)).prod
    (((volume : Measure ℝ).restrict (Set.Ioi 0)).withDensity
      (fun θ ↦ ENNReal.ofReal
        (sphereArea (m - k + 1) * Real.sinh θ ^ (m - k) * Real.cosh θ ^ k)))).map
    (fun p : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × ℝ ↦
      orthActXiK p.1 (stdXiKAt m k hk p.2))

theorem xiKMeasure_def (m k : ℕ) (hk : k ≤ m) :
    xiKMeasure m k hk =
      ((MeasureTheory.orthogonalHaarProbMeasure (m + 1)).prod
        (((volume : Measure ℝ).restrict (Set.Ioi 0)).withDensity
          (fun θ ↦ ENNReal.ofReal
            (sphereArea (m - k + 1) * Real.sinh θ ^ (m - k) * Real.cosh θ ^ k)))).map
        (fun p : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × ℝ ↦
          orthActXiK p.1 (stdXiKAt m k hk p.2)) := by rfl

@[continuity, fun_prop]
theorem continuous_stdXiKAt (m k : ℕ) (hk : k ≤ m) : Continuous (stdXiKAt m k hk) := by
  rw [continuous_induced_rng]
  refine Continuous.subtype_mk ?_ _
  have heq : (fun θ : ℝ ↦ (xiKNormalBundleEquiv m k (stdXiKAt m k hk θ)).1) =
      fun θ ↦ (MeasureTheory.stdCoordProj (m + 1) k (Nat.le_succ_of_le hk),
        θ • stdNormalDir m k hk) := by
    funext θ
    change ((xiKNormalBundleEquiv m k ((xiKNormalBundleEquiv m k).symm _)).1) = _
    rw [(xiKNormalBundleEquiv m k).apply_symm_apply]
  change Continuous (fun θ ↦ (xiKNormalBundleEquiv m k (stdXiKAt m k hk θ)).1)
  rw [heq]
  exact continuous_const.prodMk (continuous_id.smul continuous_const)

private lemma measurable_xiKParam (m k : ℕ) (hk : k ≤ m) :
    Measurable (fun p : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × ℝ ↦
      orthActXiK p.1 (stdXiKAt m k hk p.2)) :=
  ((continuous_orthActXiK m k).comp
    (continuous_fst.prodMk ((continuous_stdXiKAt m k hk).comp continuous_snd))).measurable

/-- `O(m + 1)`-invariance of `xiKMeasure m k hk`. -/
theorem measurePreserving_orthActXiK (m k : ℕ) (hk : k ≤ m)
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :
    MeasurePreserving (orthActXiK (k := k) Q) (xiKMeasure m k hk) (xiKMeasure m k hk) where
  measurable := (continuous_orthActXiK_right Q).measurable
  map_eq := by
    let Φ : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × ℝ → XiK m k :=
      fun p ↦ orthActXiK p.1 (stdXiKAt m k hk p.2)
    have hΦ : Measurable Φ := measurable_xiKParam m k hk
    rw [xiKMeasure_def, Measure.map_map (continuous_orthActXiK_right Q).measurable hΦ]
    have hcomp : orthActXiK Q ∘ Φ = Φ ∘ (fun p ↦ (Q * p.1, p.2)) := by
      funext ⟨R, θ⟩
      simp only [Function.comp_apply, Φ, orthActXiK_def]
      rw [← lorentzActXiK_mul, map_mul]
      congr 1
      apply LorentzGroup.ext
      apply LinearEquiv.ext
      intro p
      rw [← Prod.mk.eta (p := p)]
      change (LorentzGroup.ofOrthogonal (orthToLinearIsometryEquiv Q)).toLinearEquiv
        ((LorentzGroup.ofOrthogonal (orthToLinearIsometryEquiv R)).toLinearEquiv (p.1, p.2)) =
        (LorentzGroup.ofOrthogonal (orthToLinearIsometryEquiv Q *
          orthToLinearIsometryEquiv R)).toLinearEquiv (p.1, p.2)
      rw [LorentzGroup.ofOrthogonal_apply, LorentzGroup.ofOrthogonal_apply,
        LorentzGroup.ofOrthogonal_apply]
      rfl
    rw [hcomp]
    let μθ := ((volume : Measure ℝ).restrict (Set.Ioi 0)).withDensity
      (fun θ ↦ ENNReal.ofReal
        (sphereArea (m - k + 1) * Real.sinh θ ^ (m - k) * Real.cosh θ ^ k))
    have hmp_left : MeasurePreserving (fun R : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦ Q * R)
        (MeasureTheory.orthogonalHaarProbMeasure (m + 1))
        (MeasureTheory.orthogonalHaarProbMeasure (m + 1)) :=
      ⟨measurable_const_mul Q, map_mul_left_eq_self _ Q⟩
    have hmp_prod : MeasurePreserving
        (fun p : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × ℝ ↦ (Q * p.1, p.2))
        ((MeasureTheory.orthogonalHaarProbMeasure (m + 1)).prod μθ)
        ((MeasureTheory.orthogonalHaarProbMeasure (m + 1)).prod μθ) :=
      hmp_left.prod (MeasurePreserving.id μθ)
    rw [← Measure.map_map hΦ hmp_prod.measurable, hmp_prod.map_eq]

/-- Lebesgue integration formula for `xiKMeasure m k hk`. -/
theorem lintegral_xiKMeasure (m k : ℕ) (hk : k ≤ m) {φ : XiK m k → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ ξ, φ ξ ∂xiKMeasure m k hk =
      ENNReal.ofReal (sphereArea (m - k + 1)) *
        ∫⁻ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
          (∫⁻ θ in Set.Ioi (0 : ℝ),
            φ (orthActXiK Q (stdXiKAt m k hk θ)) *
              ENNReal.ofReal (Real.sinh θ ^ (m - k) * Real.cosh θ ^ k))
          ∂MeasureTheory.orthogonalHaarProbMeasure (m + 1) := by
  let hd : ℝ → ℝ≥0∞ := fun θ ↦ ENNReal.ofReal
    (sphereArea (m - k + 1) * Real.sinh θ ^ (m - k) * Real.cosh θ ^ k)
  let μθ := ((volume : Measure ℝ).restrict (Set.Ioi 0)).withDensity hd
  have : SFinite μθ := inferInstance
  have hd_meas : Measurable hd :=
    (ENNReal.continuous_ofReal.comp
      (((continuous_const.mul (Real.continuous_sinh.pow (m - k))).mul
        (Real.continuous_cosh.pow k)))).measurable
  rw [xiKMeasure_def, lintegral_map hφ (measurable_xiKParam m k hk),
    lintegral_prod (fun p : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × ℝ ↦
      φ (orthActXiK p.1 (stdXiKAt m k hk p.2)))
      (hφ.comp (measurable_xiKParam m k hk)).aemeasurable]
  have h_inner : ∀ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
      (∫⁻ θ, φ (orthActXiK Q (stdXiKAt m k hk θ)) ∂μθ) =
        ENNReal.ofReal (sphereArea (m - k + 1)) *
          ∫⁻ θ in Set.Ioi (0 : ℝ),
            φ (orthActXiK Q (stdXiKAt m k hk θ)) *
              ENNReal.ofReal (Real.sinh θ ^ (m - k) * Real.cosh θ ^ k) := fun Q ↦ by
    have hφQ : Measurable (fun θ : ℝ ↦ φ (orthActXiK Q (stdXiKAt m k hk θ))) :=
      (hφ.comp (measurable_xiKParam m k hk)).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_withDensity_eq_lintegral_mul₀' hd_meas.aemeasurable hφQ.aemeasurable]
    trans ∫⁻ θ in Set.Ioi (0 : ℝ), ENNReal.ofReal (sphereArea (m - k + 1)) *
        (φ (orthActXiK Q (stdXiKAt m k hk θ)) *
          ENNReal.ofReal (Real.sinh θ ^ (m - k) * Real.cosh θ ^ k))
    · refine setLIntegral_congr_fun measurableSet_Ioi fun θ (hθ : 0 < θ) ↦ ?_
      have hs_nn : 0 ≤ Real.sinh θ ^ (m - k) * Real.cosh θ ^ k :=
        mul_nonneg (pow_nonneg (Real.sinh_pos_iff.mpr hθ).le _)
          (pow_nonneg (Real.cosh_pos θ).le _)
      rw [Pi.mul_apply]
      dsimp only [hd]
      rw [show sphereArea (m - k + 1) * Real.sinh θ ^ (m - k) * Real.cosh θ ^ k =
          sphereArea (m - k + 1) * (Real.sinh θ ^ (m - k) * Real.cosh θ ^ k) by ring,
        ENNReal.ofReal_mul (sphereArea_nonneg _)]
      ring
    · exact lintegral_const_mul _ (hφQ.mul ((ENNReal.continuous_ofReal.comp
        ((Real.continuous_sinh.pow (m - k)).mul (Real.continuous_cosh.pow k))).measurable))
  have h_prod_eq :
      (∫⁻ Q, ∫⁻ θ, φ (orthActXiK Q (stdXiKAt m k hk θ)) ∂μθ
        ∂MeasureTheory.orthogonalHaarProbMeasure (m + 1)) =
      ∫⁻ Q, ENNReal.ofReal (sphereArea (m - k + 1)) *
        (∫⁻ θ in Set.Ioi (0 : ℝ),
          φ (orthActXiK Q (stdXiKAt m k hk θ)) *
            ENNReal.ofReal (Real.sinh θ ^ (m - k) * Real.cosh θ ^ k))
        ∂MeasureTheory.orthogonalHaarProbMeasure (m + 1) :=
    lintegral_congr h_inner
  change (∫⁻ Q, ∫⁻ θ, φ (orthActXiK Q (stdXiKAt m k hk θ)) ∂μθ
    ∂MeasureTheory.orthogonalHaarProbMeasure (m + 1)) = _
  have hmeas_prod : Measurable (fun p : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × ℝ ↦
      φ (orthActXiK p.1 (stdXiKAt m k hk p.2)) *
        ENNReal.ofReal (Real.sinh p.2 ^ (m - k) * Real.cosh p.2 ^ k)) :=
    (hφ.comp (measurable_xiKParam m k hk)).mul
      ((ENNReal.continuous_ofReal.comp
        ((Real.continuous_sinh.pow (m - k)).mul (Real.continuous_cosh.pow k))).measurable.comp
        continuous_snd.measurable)
  have hmeas_int : Measurable (fun Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
      ∫⁻ θ in Set.Ioi (0 : ℝ),
        φ (orthActXiK Q (stdXiKAt m k hk θ)) *
          ENNReal.ofReal (Real.sinh θ ^ (m - k) * Real.cosh θ ^ k)) :=
    hmeas_prod.lintegral_prod_right'
  refine h_prod_eq.trans (lintegral_const_mul _ hmeas_int)

/-- Bochner integration formula for `xiKMeasure m k hk`. -/
theorem integral_xiKMeasure (m k : ℕ) (hk : k ≤ m) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : XiK m k → E} (hφ : Integrable φ (xiKMeasure m k hk)) :
    ∫ ξ, φ ξ ∂xiKMeasure m k hk =
      sphereArea (m - k + 1) •
        ∫ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
          (∫ θ in Set.Ioi (0 : ℝ),
            (Real.sinh θ ^ (m - k) * Real.cosh θ ^ k) •
              φ (orthActXiK Q (stdXiKAt m k hk θ)))
          ∂MeasureTheory.orthogonalHaarProbMeasure (m + 1) := by
  let hd : ℝ → ℝ≥0∞ := fun θ ↦ ENNReal.ofReal
    (sphereArea (m - k + 1) * Real.sinh θ ^ (m - k) * Real.cosh θ ^ k)
  let μθ := ((volume : Measure ℝ).restrict (Set.Ioi 0)).withDensity hd
  have : SFinite μθ := inferInstance
  have hd_meas : Measurable hd :=
    (ENNReal.continuous_ofReal.comp
      (((continuous_const.mul (Real.continuous_sinh.pow (m - k))).mul
        (Real.continuous_cosh.pow k)))).measurable
  have hΦ := measurable_xiKParam m k hk
  rw [xiKMeasure_def] at hφ ⊢
  rw [integral_map hΦ.aemeasurable hφ.aestronglyMeasurable,
    integral_prod (fun p ↦ φ (orthActXiK p.1 (stdXiKAt m k hk p.2)))
      ((integrable_map_measure hφ.aestronglyMeasurable hΦ.aemeasurable).1 hφ),
    ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Q ↦ ?_)
  dsimp only
  rw [integral_withDensity_eq_integral_toReal_smul hd_meas
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun θ (hθ : 0 < θ) ↦ ?_
  have hnn : 0 ≤ sphereArea (m - k + 1) * Real.sinh θ ^ (m - k) * Real.cosh θ ^ k :=
    mul_nonneg (mul_nonneg (sphereArea_nonneg _) (pow_nonneg (Real.sinh_pos_iff.mpr hθ).le _))
      (pow_nonneg (Real.cosh_pos θ).le _)
  rw [ENNReal.toReal_ofReal hnn, smul_smul, mul_assoc]

/-! ### 2. Radial Hyperbolic Weighted Lebesgue and Lorentz Spaces -/

/-- Hyperbolic radial weight `x ↦ sinh^{μ₁} d(0, x) * cosh^{μ₂} d(0, x)` on `HypSpace m`. -/
def hypWeight (m : ℕ) (μ₁ μ₂ : ℝ) (x : HypSpace m) : ℝ :=
  Real.sinh (hypDist (hypOrigin m) x) ^ μ₁ * Real.cosh (hypDist (hypOrigin m) x) ^ μ₂

theorem hypWeight_def (m : ℕ) (μ₁ μ₂ : ℝ) (x : HypSpace m) :
    hypWeight m μ₁ μ₂ x =
      Real.sinh (hypDist (hypOrigin m) x) ^ μ₁ * Real.cosh (hypDist (hypOrigin m) x) ^ μ₂ := by rfl

theorem hypWeight_nonneg (m : ℕ) (μ₁ μ₂ : ℝ) (x : HypSpace m) : 0 ≤ hypWeight m μ₁ μ₂ x :=
  mul_nonneg (Real.rpow_nonneg (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _)) _)
    (Real.rpow_nonneg (Real.cosh_pos _).le _)

theorem hypWeight_pos_of_ne (m : ℕ) (μ₁ μ₂ : ℝ) {x : HypSpace m} (hx : x ≠ hypOrigin m) :
    0 < hypWeight m μ₁ μ₂ x := by
  have hd : 0 < hypDist (hypOrigin m) x :=
    lt_of_le_of_ne (hypDist_nonneg _ _) fun h ↦ hx (hypDist_eq_zero.mp h.symm).symm
  exact mul_pos (Real.rpow_pos_of_pos (Real.sinh_pos_iff.mpr hd) _)
    (Real.rpow_pos_of_pos (Real.cosh_pos _) _)

@[fun_prop]
theorem measurable_hypWeight (m : ℕ) (μ₁ μ₂ : ℝ) : Measurable (hypWeight m μ₁ μ₂) := by
  have hc : Continuous (fun x : HypSpace m ↦ hypDist (hypOrigin m) x) := by
    have heq : (fun x : HypSpace m ↦ hypDist (hypOrigin m) x) =
        fun x ↦ Real.arsinh ‖x.ofWithMetric‖ := funext fun x ↦ hypDist_hypOrigin x
    rw [heq]
    exact Real.continuous_arsinh.comp WithMetric.continuous_ofWithMetric.norm
  exact ((Real.continuous_sinh.measurable.comp hc.measurable).pow_const μ₁).mul
    ((Real.continuous_cosh.measurable.comp hc.measurable).pow_const μ₂)

/-- Weighted hyperbolic measure `sinh^{μ₁} d(0, x) cosh^{μ₂} d(0, x) dx` on `HypSpace m`. -/
def hypWeightMeasure (m : ℕ) (μ₁ μ₂ : ℝ) : Measure (HypSpace m) :=
  (riemannianVolume (𝓡 (m + 1)) (HypSpace m)).withDensity
    (fun x ↦ ENNReal.ofReal (hypWeight m μ₁ μ₂ x))

theorem hypWeightMeasure_def (m : ℕ) (μ₁ μ₂ : ℝ) :
    hypWeightMeasure m μ₁ μ₂ =
      (riemannianVolume (𝓡 (m + 1)) (HypSpace m)).withDensity
        (fun x ↦ ENNReal.ofReal (hypWeight m μ₁ μ₂ x)) := by rfl

/-- Membership in the weighted hyperbolic Lebesgue space `L^p_{μ₁, μ₂}(ℍ^{m+1})`. -/
abbrev MemWeightedLpHyp {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    (m : ℕ) (p : ℝ≥0∞) (μ₁ μ₂ : ℝ) (f : HypSpace m → E) : Prop :=
  MemLp f p (hypWeightMeasure m μ₁ μ₂)

/-- Weighted hyperbolic `L^p_{μ₁, μ₂}(ℍ^{m+1})` norm. -/
def weightedLpNormHyp {E : Type*} [TopologicalSpace E] [ENorm E]
    (m : ℕ) (p : ℝ≥0∞) (μ₁ μ₂ : ℝ) (f : HypSpace m → E) : ℝ :=
  (eLpNorm f p (hypWeightMeasure m μ₁ μ₂)).toReal

/-- Extended `L^p_{μ₁, μ₂}(ℍ^{m+1})` norm in `ℝ≥0∞`. -/
abbrev weightedELpNormHyp {E : Type*} [TopologicalSpace E] [ENorm E]
    (m : ℕ) (p : ℝ≥0∞) (μ₁ μ₂ : ℝ) (f : HypSpace m → E) : ℝ≥0∞ :=
  eLpNorm f p (hypWeightMeasure m μ₁ μ₂)

/-- Hyperbolic radial weight `ξ ↦ sinh^{ν₁} d(0, ξ) * cosh^{ν₂} d(0, ξ)` on `XiK m k`. -/
def xiKWeight {m k : ℕ} (ν₁ ν₂ : ℝ) (ξ : XiK m k) : ℝ :=
  Real.sinh (distOriginXiK ξ) ^ ν₁ * Real.cosh (distOriginXiK ξ) ^ ν₂

theorem xiKWeight_def {m k : ℕ} (ν₁ ν₂ : ℝ) (ξ : XiK m k) :
    xiKWeight ν₁ ν₂ ξ =
      Real.sinh (distOriginXiK ξ) ^ ν₁ * Real.cosh (distOriginXiK ξ) ^ ν₂ := by rfl

theorem xiKWeight_nonneg {m k : ℕ} (ν₁ ν₂ : ℝ) (ξ : XiK m k) : 0 ≤ xiKWeight ν₁ ν₂ ξ :=
  mul_nonneg (Real.rpow_nonneg (Real.sinh_nonneg_iff.mpr (distOriginXiK_nonneg ξ)) _)
    (Real.rpow_nonneg (Real.cosh_pos _).le _)

@[fun_prop]
theorem measurable_xiKWeight (m k : ℕ) (ν₁ ν₂ : ℝ) :
    Measurable (xiKWeight (m := m) (k := k) ν₁ ν₂) :=
  ((Real.continuous_sinh.measurable.comp (measurable_distOriginXiK m k)).pow_const ν₁).mul
    ((Real.continuous_cosh.measurable.comp (measurable_distOriginXiK m k)).pow_const ν₂)

/-- Weighted measure `sinh^{ν₁} d(0, ξ) cosh^{ν₂} d(0, ξ) dξ` on `XiK m k`. -/
def xiKWeightMeasure (m k : ℕ) (hk : k ≤ m) (ν₁ ν₂ : ℝ) : Measure (XiK m k) :=
  (xiKMeasure m k hk).withDensity (fun ξ ↦ ENNReal.ofReal (xiKWeight ν₁ ν₂ ξ))

theorem xiKWeightMeasure_def (m k : ℕ) (hk : k ≤ m) (ν₁ ν₂ : ℝ) :
    xiKWeightMeasure m k hk ν₁ ν₂ =
      (xiKMeasure m k hk).withDensity (fun ξ ↦ ENNReal.ofReal (xiKWeight ν₁ ν₂ ξ)) := by rfl

/-- Membership in the weighted Lebesgue space `L^r_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}))`. -/
abbrev MemWeightedLpXiK {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    (m k : ℕ) (hk : k ≤ m) (r : ℝ≥0∞) (ν₁ ν₂ : ℝ) (φ : XiK m k → E) : Prop :=
  MemLp φ r (xiKWeightMeasure m k hk ν₁ ν₂)

/-- Weighted `L^r_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}))` norm. -/
def weightedLpNormXiK {E : Type*} [TopologicalSpace E] [ENorm E]
    (m k : ℕ) (hk : k ≤ m) (r : ℝ≥0∞) (ν₁ ν₂ : ℝ) (φ : XiK m k → E) : ℝ :=
  (eLpNorm φ r (xiKWeightMeasure m k hk ν₁ ν₂)).toReal

/-- Extended `L^r_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}))` norm in `ℝ≥0∞`. -/
abbrev weightedELpNormXiK {E : Type*} [TopologicalSpace E] [ENorm E]
    (m k : ℕ) (hk : k ≤ m) (r : ℝ≥0∞) (ν₁ ν₂ : ℝ) (φ : XiK m k → E) : ℝ≥0∞ :=
  eLpNorm φ r (xiKWeightMeasure m k hk ν₁ ν₂)

/-- Weighted `L^∞_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}))` norm
`‖sinh^{ν₁} d(0, ξ) cosh^{ν₂} d(0, ξ) φ(ξ)‖_{L^∞}`. -/
def weightedLinftyNormXiK {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m k : ℕ) (hk : k ≤ m) (ν₁ ν₂ : ℝ) (φ : XiK m k → E) : ℝ :=
  (eLpNorm (fun ξ ↦ xiKWeight ν₁ ν₂ ξ • φ ξ) ∞ (xiKMeasure m k hk)).toReal

/-- Membership in the weighted Lorentz space `L^{p, q}_{μ₁, μ₂}(ℍ^{m+1})`, in particular `q = 1`. -/
abbrev MemWeightedLorentzHyp {E : Type*} [TopologicalSpace E] [ENorm E]
    (m : ℕ) (p q : ℝ≥0∞) (μ₁ μ₂ : ℝ) (f : HypSpace m → E) : Prop :=
  MemLorentz f p q (hypWeightMeasure m μ₁ μ₂)

/-- Weighted Lorentz functional `‖f‖_{L^{p, q}_{μ₁, μ₂}(ℍ^{m+1})}` in `ℝ`. -/
def weightedLorentzNormHyp {E : Type*} [ENorm E]
    (m : ℕ) (p q : ℝ≥0∞) (μ₁ μ₂ : ℝ) (f : HypSpace m → E) : ℝ :=
  (eLorentzNorm f p q (hypWeightMeasure m μ₁ μ₂)).toReal

/-- Extended weighted Lorentz functional `‖f‖_{L^{p, q}_{μ₁, μ₂}(ℍ^{m+1})}` in `ℝ≥0∞`. -/
abbrev weightedELorentzNormHyp {E : Type*} [ENorm E]
    (m : ℕ) (p q : ℝ≥0∞) (μ₁ μ₂ : ℝ) (f : HypSpace m → E) : ℝ≥0∞ :=
  eLorentzNorm f p q (hypWeightMeasure m μ₁ μ₂)

end Papers.arxiv_2610_39502
