module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Alexander Lohse,
   "Design of Hierarchical Excitable Networks", arXiv:2603.06157 (v2),
   https://arxiv.org/abs/2603.06157v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06157.HeteroclinicModCopies

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Section 5.2: Superstructure Non-Connection and Two-Plane Realization Theorems

Formalizes superstructure 2-plane non-connection, `IsHeteroclinicHierarchicalTwoPlaneRealization`,
the main Section 5.2 realization theorem (`paper1_revision.tex:870-878`), and the Section 4.1 and
Section 4.2 concrete witnesses (`ex1_heteroclinicMod_realizes`, `ex2_heteroclinicMod_realizes`) at
`ε = 0.2` for `simplexSimplexHeteroclinicVF` in *Design of Hierarchical Excitable Networks*
(`arXiv:2603.06157v2`).

## Main declarations

* `simplexSimplexHeteroclinicVF_no_super_slice_conn`,
  `simplexSimplexHeteroclinicVF_not_heteroclinic_in_twoPlane_of_neg`: superstructure 2-plane
  non-connection and heteroclinic obstruction when `a j k < 0`.
* `IsHeteroclinicHierarchicalTwoPlaneRealization`,
  `isHeteroclinicHierarchicalTwoPlaneRealization_def`,
  `isHeteroclinicHierarchicalTwoPlaneRealization_iff`: two-plane heteroclinic hierarchical
  realization predicate and its unfolding/characterization API.
* `simplexSimplexHeteroclinicVF_realizes_twoPlane`: full Section 5.2 two-plane heteroclinic
  realization theorem under `IsSimplexCoeff`.
* `ex1_heteroclinicMod_realizes`, `ex2_heteroclinicMod_realizes`: concrete Section 4.1
  (`cycleDigraph 3`, `ex1SubDigraphs`) and Section 4.2 (`kirkSilberDigraph`, `ex2SubDigraphs`)
  witnesses at `ε = 0.2`.
-/

@[expose] public section

namespace Papers.arxiv_2603_06157

open Filter Metric Set Topology

section SuperstructureNonConnection

private noncomputable def superProjCLM_het (N : ℕ) (n : Fin N → ℕ) :
    HierSpace N n →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := superProj, map_add' := fun _ _ ↦ by ext l; simp
      map_smul' := fun _ _ ↦ by ext l; simp }

private lemma dist_superProj_le_het {N : ℕ} {n : Fin N → ℕ} (x y : HierSpace N n) :
    dist (superProj x) (superProj y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  exact le_add_of_le_of_nonneg (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by simp))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma simplexSimplexHeteroclinicVF_super_coord_zero {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} {α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ}
    (ε : ℝ) {J : Set ℝ} {γ : ℝ → HierSpace N n}
    (hγ : IsIntegralCurve (simplexSimplexHeteroclinicVF a α ε) J γ)
    {j : Fin N} (h0 : γ 0 (Sum.inl j) = 0) : ∀ t ∈ J, γ t (Sum.inl j) = 0 := by
  have hcont : ContinuousOn γ J := fun t ht ↦ (hγ.2.2.2 t ht).continuousAt.continuousWithinAt
  have hsup := (superProj_contDiff (m := 1)).continuous.comp_continuousOn hcont
  let g : ℝ → ℝ := fun t ↦ 1 - ‖superProj (γ t)‖ ^ 2 +
    ∑ k : Fin N, a k j * (superProj (γ t) k) ^ 2
  have hg : ContinuousOn g J := (continuousOn_const.sub ((continuous_norm.pow 2).comp_continuousOn
    hsup)).add (continuousOn_finsetSum Finset.univ fun k _ ↦ continuousOn_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) k).continuous.comp_continuousOn hsup).pow 2))
  refine eq_zero_of_hasDerivAt_eq_mul hγ.2.1 hγ.2.2.1 hg (fun t ht ↦ ?_) h0
  have hd := (EuclideanSpace.proj (𝕜 := ℝ) (ι :=
    HierIdx N n) (Sum.inl j)).hasFDerivAt.comp_hasDerivAt
    t (hγ.2.2.2 t ht)
  refine hd.congr_deriv ?_
  change simplexSimplexHeteroclinicVF a α ε (γ t) (Sum.inl j) = g t * γ t (Sum.inl j)
  simp only [simplexSimplexHeteroclinicVF_inl, simplexVF_apply, superProj_apply, g]; ring

private lemma simplexVF_hasFDerivAt_basisVec_het {N : ℕ} {a : Matrix (Fin N) (Fin N) ℝ} (j : Fin N)
    (hjj : a j j = 0) :
    let A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun h ↦ WithLp.toLp 2 fun l ↦ if l = j then -2 * h j else a j l * h l
          map_add' := fun _ _ ↦ by ext l; simp only [PiLp.add_apply]; split_ifs <;> ring
          map_smul' := fun _ _ ↦ by
            ext l; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
    HasFDerivAt (simplexVF a) A (basisVec j) := by
  intro A
  let x₀ : EuclideanSpace ℝ (Fin N) := basisVec j
  have hg_deriv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ 1 - ‖x‖ ^ 2)
      (-(2 • innerSL ℝ x₀)) x₀ := by
    have hn : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2) (2 • innerSL ℝ x₀) x₀ := by
      refine (((hasFDerivAt_id x₀).inner ℝ (hasFDerivAt_id x₀)).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ (real_inner_self_eq_norm_sq x).symm)).congr_fderiv ?_
      ext v; simp [innerSL_apply_apply, real_inner_comm, two_smul]
    exact hn.const_sub 1
  have hf_coord : ∀ l : Fin N,
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ simplexVF a x l)
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) l).comp A) x₀ := fun l ↦ by
    have hsum_deriv : HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin N) ↦ ∑ m : Fin N, a m l * (x m) ^ 2)
        (∑ m : Fin N, (2 * a m l * x₀ m) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) m)) x₀ :=
      HasFDerivAt.fun_sum fun m _ ↦ (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) m).hasFDerivAt.pow
        2).const_mul (a m l)).congr_fderiv (by ext v; simp [mul_assoc, mul_left_comm, mul_comm])
    refine ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) l).hasFDerivAt.mul
      (hg_deriv.add hsum_deriv)).congr_fderiv ?_
    ext v
    have hsum_v : (∑ m : Fin N, 2 * a m l * (if m = j then (1 : ℝ) else 0) * v m) =
        2 * a j l * v j := by
      rw [Finset.sum_eq_single j (fun _ _ hmj ↦ by simp [hmj])
        (fun hj ↦ False.elim (hj (Finset.mem_univ _)))]
      simp
    have hinner : innerSL ℝ x₀ v = v j := by
      rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, x₀, basisVec_apply]
      rw [Finset.sum_eq_single j (fun _ _ hmj ↦ by simp [hmj])
        (fun hj ↦ False.elim (hj (Finset.mem_univ _)))]
      simp
    have hfac : 1 - ‖x₀‖ ^ 2 + ∑ m : Fin N, a m l * (x₀ m) ^ 2 =
        if l = j then 0 else a j l := by
      have hsm : ∑ m : Fin N, a m l * (x₀ m) ^ 2 = a j l := by
        rw [Finset.sum_eq_single j (fun _ _ hmj ↦ by simp [x₀, hmj])
          (fun hj ↦ False.elim (hj (Finset.mem_univ _)))]
        simp [x₀]
      rw [norm_sq_basisVec j, sub_self, zero_add, hsm]
      by_cases hlj : l = j <;> simp [hlj, hjj]
    simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
      FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, x₀, basisVec_apply, PiLp.proj_apply,
      Pi.add_apply]
    rw [hinner, nsmul_eq_mul]; push_cast
    change (if l = j then (1 : ℝ) else 0) *
        (-(2 * v j) + ∑ m : Fin N, 2 * a m l * (if m = j then (1 : ℝ) else 0) * v m) +
        (1 - ‖basisVec j‖ ^ 2 +
          ∑ m : Fin N, a m l * (if m = j then (1 : ℝ) else 0) ^ 2) * v l = (A v) l
    have hAv : (A v) l = if l = j then -2 * v j else a j l * v l := rfl
    rw [hsum_v, show 1 - ‖basisVec j‖ ^ 2 +
      ∑ m : Fin N, a m l * (if m = j then (1 : ℝ) else 0) ^ 2 =
      if l = j then 0 else a j l from by simpa [x₀] using hfac, hAv]
    by_cases hlj : l = j <;> simp [hlj, hjj]
  refine ((WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp x₀
    (hasFDerivAt_pi.mpr hf_coord)).congr_fderiv ?_
  ext v l; simp [ContinuousLinearMap.comp_apply]

/-- **Superstructure 2-plane non-connection (`paper1_revision.tex:877`,
`paper1_revision.tex:351`)**: for `j ≠ k` with `∀ l, a l l = 0` and `a j k < 0`, there exists
`δ₀ > 0` such that no maximal integral curve `γ` of `simplexSimplexHeteroclinicVF a α ε`
initialized in `{X_l = 0 | l ≠ j, k}` within `δ₀` of `extSubNetwork a α ε j` satisfies
`(trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ extSubNetwork a α ε k`. -/
theorem simplexSimplexHeteroclinicVF_no_super_slice_conn {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (ha_diag : ∀ l, a l l = 0)
    (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ) (ε : ℝ)
    {j k : Fin N} (hjk : j ≠ k) (hjk_neg : a j k < 0) :
    ∃ δ₀ > 0, ∀ J γ, IsMaximalIntegralCurve (simplexSimplexHeteroclinicVF a α ε) J γ →
      (∀ l, l ≠ j → l ≠ k → γ 0 (Sum.inl l) = 0) →
      γ 0 ∈ Metric.thickening δ₀ (extSubNetwork a α ε j) →
      ¬ ((trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ extSubNetwork a α ε k) := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
    { carrier := {X | ∀ l, l ≠ j → l ≠ k → X l = 0}, zero_mem' := fun _ _ _ ↦ rfl
      add_mem' := fun hx hy l hlj hlk ↦ by simp [hx l hlj hlk, hy l hlj hlk]
      smul_mem' := fun _ x hx l hlj hlk ↦ by simp [hx l hlj hlk] }
  let A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun h ↦ WithLp.toLp 2 fun l ↦ if l = j then -2 * h j else a j l * h l
        map_add' := fun _ _ ↦ by ext l; simp only [PiLp.add_apply]; split_ifs <;> ring
        map_smul' := fun _ _ ↦ by
          ext l; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  let c : ℝ := min 2 (-a j k)
  have hc : 0 < c := lt_min (by norm_num) (neg_pos.mpr hjk_neg)
  have hneg : ∀ h ∈ V, inner ℝ (A h) h ≤ -c * ‖h‖ ^ 2 := fun h hh ↦ by
    have hnorm : ‖h‖ ^ 2 = (h j) ^ 2 + (h k) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have ht : ∀ l : Fin N, ‖h l‖ ^ 2 =
          (if l = j then (h j) ^ 2 else 0) + (if l = k then (h k) ^ 2 else 0) := fun l ↦ by
        by_cases hlj : l = j
        · subst hlj; simp [hjk]
        · by_cases hlk : l = k
          · subst hlk; simp [hlj]
          · simp [hlj, hlk, hh l hlj hlk]
      rw [Finset.sum_congr rfl fun l _ ↦ ht l, Finset.sum_add_distrib]
      simp
    have hinner : inner ℝ (A h) h = -2 * (h j) ^ 2 + a j k * (h k) ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct]
      have ht : ∀ l : Fin N, h l * (A h) l =
          (if l = j then -2 * (h j) ^ 2 else 0) + (if l = k then a j k * (h k) ^ 2 else 0) :=
        fun l ↦ by
          by_cases hlj : l = j
          · subst hlj
            simp only [A, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
              ↓reduceIte, hjk, add_zero]; ring
          · by_cases hlk : l = k
            · subst hlk
              simp only [A, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
                hlj, ↓reduceIte, zero_add]; ring
            · simp only [A, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
                hlj, hlk, ↓reduceIte, add_zero]
              rw [hh l hlj hlk]; ring
      simp [ht, Finset.sum_add_distrib]
    rw [hinner, hnorm]
    nlinarith [min_le_left 2 (-a j k), min_le_right 2 (-a j k), sq_nonneg (h j), sq_nonneg (h k)]
  obtain ⟨δ₁, hδ₁, hexp⟩ := expConv_of_hasFDerivAt_negDef_of_solution (xbar := basisVec j)
    hc (simplexVF_basisVec ha_diag j) (simplexVF_hasFDerivAt_basisVec_het j (ha_diag j)) hneg
  let δ₀ : ℝ := min δ₁ (1 / 2)
  refine ⟨δ₀, lt_min hδ₁ (by norm_num), fun J γ hmax hplane hthick ⟨⟨z, hz⟩, hsub⟩ ↦ ?_⟩
  have hIci : Ici (0 : ℝ) ⊆ J := by
    by_contra hnot
    rw [trajOmegaLimit_def] at hz
    classical
    simp [hnot] at hz
  have hsuper_ic : IsIntegralCurve (simplexVF a) J (fun t ↦ superProj (γ t)) :=
    ⟨hmax.1.1, hmax.1.2.1, hmax.1.2.2.1, fun t ht ↦
      ((superProjCLM_het N n).hasFDerivAt.comp_hasDerivAt t
        (hmax.1.2.2.2 t ht)).congr_deriv (by ext l; simp [superProjCLM_het])⟩
  have hsup0_dist : dist (superProj (γ 0)) (basisVec j) < δ₀ := by
    rcases Metric.mem_thickening_iff.mp hthick with ⟨w, hw, hdw⟩
    rw [← (mem_extSubNetwork_iff.mp hw).1]
    exact (dist_superProj_le_het (γ 0) w).trans_lt hdw
  have hdecay := hexp (fun t ↦ superProj (γ t))
    (fun l hlj hlk ↦ by simp [hplane l hlj hlk, hlj])
    (by rw [← dist_eq_norm]; exact hsup0_dist.trans_le (min_le_left _ _))
    (fun t ht l hlj hlk ↦ by
      have h0 : (γ t).ofLp (Sum.inl l) = 0 :=
        simplexSimplexHeteroclinicVF_super_coord_zero ε hmax.1 (hplane l hlj hlk) t (hIci ht)
      simp [hlj, h0])
    (fun t ht ↦ (hsuper_ic.2.2.2 t (hIci ht)).hasDerivWithinAt)
  have hz_sup : MapClusterPt (basisVec k) atTop (fun t ↦ superProj (γ t)) := by
    have hzk : superProj z = basisVec k := (mem_extSubNetwork_iff.mp (hsub hz)).1
    rw [trajOmegaLimit_of_Ici_subset hIci, mem_omegaLimit_singleton_iff_mapClusterPt] at hz
    rw [← hzk]
    exact mapClusterPt_iff_frequently.mpr fun V hV ↦
      (mapClusterPt_iff_frequently.mp hz) _
        ((superProjCLM_het N n).continuous.continuousAt.preimage_mem_nhds hV)
  obtain ⟨t, ht_ball, ht0⟩ := (((mapClusterPt_iff_frequently.mp hz_sup)
    (Metric.ball (basisVec k) (1 / 4)) (Metric.ball_mem_nhds _ (by norm_num))).and_eventually
      (eventually_ge_atTop (0 : ℝ))).exists
  have hexp_le : Real.exp (-(c / 2) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht0)
  have hdist_j : dist (superProj (γ t)) (basisVec j) < 1 / 2 := by
    rw [dist_eq_norm]
    have h2 : ‖superProj (γ 0) - basisVec j‖ * Real.exp (-(c / 2) * t) ≤
        ‖superProj (γ 0) - basisVec j‖ := by
      simpa using mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
    exact ((hdecay t ht0).trans h2).trans_lt
      (by rw [← dist_eq_norm]; exact hsup0_dist.trans_le (min_le_right _ _))
  have hdist_jk : dist (basisVec j) (basisVec k) < 1 :=
    (dist_triangle _ (superProj (γ t)) _).trans_lt
      (by linarith [show dist (basisVec j) (superProj (γ t)) < 1 / 2 by rwa [dist_comm],
        Metric.mem_ball.mp ht_ball])
  have hsq : dist (basisVec j) (basisVec k) ^ 2 < 1 ^ 2 :=
    sq_lt_sq' (by linarith [dist_nonneg (x := basisVec j) (y := basisVec k)]) hdist_jk
  rw [dist_eq_norm, norm_sq_basisVec_sub_basisVec hjk] at hsq
  norm_num at hsq

/-- **Non-existence of heteroclinic connections in `{X_l = 0 | l ≠ j, k}` when `a j k < 0`
(`paper1_revision.tex:877`)**: for `j ≠ k` with `∀ l, a l l = 0` and `a j k < 0`, no maximal
integral curve `γ` of `simplexSimplexHeteroclinicVF a α ε` in `{X_l = 0 | l ≠ j, k}` satisfies
`(trajAlphaLimit J γ).Nonempty ∧ trajAlphaLimit J γ ⊆ extSubNetwork a α ε j ∧
  (trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ extSubNetwork a α ε k`. -/
theorem simplexSimplexHeteroclinicVF_not_heteroclinic_in_twoPlane_of_neg {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (ha_diag : ∀ l, a l l = 0)
    (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ) (ε : ℝ)
    {j k : Fin N} (hjk : j ≠ k) (hjk_neg : a j k < 0) :
    ∀ J γ, IsMaximalIntegralCurve (simplexSimplexHeteroclinicVF a α ε) J γ →
      (∀ l, l ≠ j → l ≠ k → γ 0 (Sum.inl l) = 0) →
      ¬ ((trajAlphaLimit J γ).Nonempty ∧ trajAlphaLimit J γ ⊆ extSubNetwork a α ε j ∧
        (trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ extSubNetwork a α ε k) := by
  intro J γ hmax hplane ⟨⟨z, hz⟩, ha_sub, ho_ne, ho_sub⟩
  have hIic : Iic (0 : ℝ) ⊆ J := by
    by_contra hnot
    rw [trajAlphaLimit_def] at hz
    classical
    simp [hnot] at hz
  have hIci : Ici (0 : ℝ) ⊆ J := by
    by_contra hnot
    rw [trajOmegaLimit_def] at ho_ne
    classical
    simp [hnot] at ho_ne
  have hJ_univ : J = univ := by
    ext t; exact ⟨fun _ ↦ mem_univ t, fun _ ↦ (le_total 0 t).elim (fun h ↦ hIci h) (fun h ↦ hIic h)⟩
  obtain ⟨δ₀, hδ₀, hno⟩ :=
    simplexSimplexHeteroclinicVF_no_super_slice_conn ha_diag α ε hjk hjk_neg
  have hz_sub : z ∈ extSubNetwork a α ε j := ha_sub hz
  rw [trajAlphaLimit_of_Iic_subset hIic, mem_omegaLimit_singleton_iff_mapClusterPt] at hz
  obtain ⟨s, hs_ball⟩ := ((mapClusterPt_iff_frequently.mp hz) (Metric.ball z δ₀)
    (Metric.ball_mem_nhds z hδ₀)).exists
  let γ' : ℝ → HierSpace N n := fun t ↦ γ (s + t)
  have hmax' : IsMaximalIntegralCurve (simplexSimplexHeteroclinicVF a α ε) univ γ' := by
    have hsh := isIntegralCurve_shift hmax.1 (hJ_univ ▸ mem_univ s)
    rw [show ((fun t ↦ s + t) ⁻¹' J) = univ by simp [hJ_univ]] at hsh
    exact ⟨hsh, fun _ _ _ _ ↦ subset_univ _⟩
  have hplane' : ∀ l, l ≠ j → l ≠ k → γ' 0 (Sum.inl l) = 0 := fun l hlj hlk ↦ by
    simpa [γ'] using simplexSimplexHeteroclinicVF_super_coord_zero ε hmax.1
      (hplane l hlj hlk) s (hJ_univ ▸ mem_univ s)
  have hthick' : γ' 0 ∈ Metric.thickening δ₀ (extSubNetwork a α ε j) :=
    Metric.mem_thickening_iff.mpr ⟨z, hz_sub, by simpa [γ'] using Metric.mem_ball.mp hs_ball⟩
  have hom_eq : trajOmegaLimit univ γ' = trajOmegaLimit J γ := by
    rw [trajOmegaLimit_of_Ici_subset (subset_univ _), trajOmegaLimit_of_Ici_subset hIci]
    ext w; simp only [mem_omegaLimit_singleton_iff_mapClusterPt, γ', mapClusterPt_iff_frequently,
      Filter.Frequently]
    have hshift : Tendsto (fun t : ℝ ↦ s + t) atTop atTop :=
      tendsto_atTop_add_const_left atTop s tendsto_id
    have hshift_inv : Tendsto (fun t : ℝ ↦ t - s) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-s) tendsto_id
    exact ⟨fun hw U hU hev ↦ hw U hU (hshift.eventually hev),
      fun hw U hU hev ↦ hw U hU ((hshift_inv.eventually hev).mono fun t ht ↦ by
        have h1 : γ (s + (t - s)) ∉ U := ht; rwa [add_sub_cancel] at h1)⟩
  exact hno univ γ' hmax' hplane' hthick' ⟨hom_eq ▸ ho_ne, hom_eq ▸ ho_sub⟩

end SuperstructureNonConnection

section HeteroclinicModRealization

/-- Two-plane heteroclinic hierarchical realization predicate for Section 5.2
(`paper1_revision.tex:870-878`):
1. `Nset j` are non-empty, flow-invariant, contained in `{x | superProj x = basisVec j}`, and
   pairwise disjoint;
2. For every `{0, 1}`-copy assignment `c : ∀ l, Fin (n l) → ℝ`, each `G j` is realized on
   `S j c` inside `Nset j` with heteroclinic (and hence arbitrary-`δ` excitable) connections on
   edges, 2-plane forward non-connection on non-edges inside the `c`-slice, and no heteroclinic
   connections on non-edges inside the `c`-slice;
3. Every superstructure edge `Γ.Adj j k` gives a heteroclinic (and hence arbitrary-`δ` excitable)
   connection `[Nset j → Nset k]`, while every non-edge `¬ Γ.Adj j k` rules out both small-`δ₀`
   forward connections and heteroclinic connections in `{X_l = 0 | l ≠ j, k}`. -/
def IsHeteroclinicHierarchicalTwoPlaneRealization {N : ℕ} {n : Fin N → ℕ}
    (f : HierSpace N n → HierSpace N n) (Γ : Digraph (Fin N))
    (G : ∀ j : Fin N, Digraph (Fin (n j)))
    (S : ∀ j : Fin N, (∀ l : Fin N, Fin (n l) → ℝ) → Fin (n j) → Set (HierSpace N n))
    (Nset : Fin N → Set (HierSpace N n)) : Prop :=
  (∀ j, (Nset j).Nonempty ∧ IsFlowInvariant f (Nset j) ∧
      ∀ x ∈ Nset j, superProj x = basisVec j) ∧
    Pairwise (fun j k ↦ Disjoint (Nset j) (Nset k)) ∧
    (∀ j c, (∀ l q, c l q = 0 ∨ c l q = 1) →
      (∀ i, (S j c i).Nonempty ∧ IsFlowInvariant f (S j c i) ∧ S j c i ⊆ Nset j) ∧
        Pairwise (fun i m : Fin (n j) ↦ Disjoint (S j c i) (S j c m)) ∧
        (∀ i m, i ≠ m → (G j).Adj i m → HasHeteroclinicConn f (S j c i) (S j c m) ∧
          ∀ {δ : ℝ}, 0 < δ → HasExcitableConn f δ (S j c i) (S j c m)) ∧
        (∀ i m, i ≠ m → ¬ (G j).Adj i m →
          (∃ δ > 0, ∀ J γ, IsMaximalIntegralCurve f J γ → superProj (γ 0) = basisVec j →
            (∀ l ≠ j, ∀ q, γ 0 (Sum.inr ⟨l, q⟩) = c l q) →
            (∀ q, q ≠ i → q ≠ m → subProj (γ 0) j q = 0) →
            γ 0 ∈ Metric.thickening δ (S j c i) →
            ¬ ((trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ S j c m)) ∧
          ∀ J γ, IsMaximalIntegralCurve f J γ → superProj (γ 0) = basisVec j →
            (∀ l ≠ j, ∀ q, γ 0 (Sum.inr ⟨l, q⟩) = c l q) →
            ¬ ((trajAlphaLimit J γ).Nonempty ∧ trajAlphaLimit J γ ⊆ S j c i ∧
              (trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ S j c m))) ∧
    (∀ j k, j ≠ k → Γ.Adj j k → HasHeteroclinicConn f (Nset j) (Nset k) ∧
      ∀ {δ : ℝ}, 0 < δ → HasExcitableConn f δ (Nset j) (Nset k)) ∧
    (∀ j k, j ≠ k → ¬ Γ.Adj j k →
      (∃ δ₀ > 0, ∀ J γ, IsMaximalIntegralCurve f J γ →
        (∀ l, l ≠ j → l ≠ k → γ 0 (Sum.inl l) = 0) →
        γ 0 ∈ Metric.thickening δ₀ (Nset j) →
        ¬ ((trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ Nset k)) ∧
      ∀ J γ, IsMaximalIntegralCurve f J γ →
        (∀ l, l ≠ j → l ≠ k → γ 0 (Sum.inl l) = 0) →
        ¬ ((trajAlphaLimit J γ).Nonempty ∧ trajAlphaLimit J γ ⊆ Nset j ∧
          (trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ Nset k))

/-- Definitional unfolding of `IsHeteroclinicHierarchicalTwoPlaneRealization`. -/
lemma isHeteroclinicHierarchicalTwoPlaneRealization_def {N : ℕ} {n : Fin N → ℕ}
    (f : HierSpace N n → HierSpace N n) (Γ : Digraph (Fin N))
    (G : ∀ j : Fin N, Digraph (Fin (n j)))
    (S : ∀ j : Fin N, (∀ l : Fin N, Fin (n l) → ℝ) → Fin (n j) → Set (HierSpace N n))
    (Nset : Fin N → Set (HierSpace N n)) :
    IsHeteroclinicHierarchicalTwoPlaneRealization f Γ G S Nset =
      ((∀ j, (Nset j).Nonempty ∧ IsFlowInvariant f (Nset j) ∧
          ∀ x ∈ Nset j, superProj x = basisVec j) ∧
        Pairwise (fun j k ↦ Disjoint (Nset j) (Nset k)) ∧
        (∀ j c, (∀ l q, c l q = 0 ∨ c l q = 1) →
          (∀ i, (S j c i).Nonempty ∧ IsFlowInvariant f (S j c i) ∧ S j c i ⊆ Nset j) ∧
            Pairwise (fun i m : Fin (n j) ↦ Disjoint (S j c i) (S j c m)) ∧
            (∀ i m, i ≠ m → (G j).Adj i m → HasHeteroclinicConn f (S j c i) (S j c m) ∧
              ∀ {δ : ℝ}, 0 < δ → HasExcitableConn f δ (S j c i) (S j c m)) ∧
            (∀ i m, i ≠ m → ¬ (G j).Adj i m →
              (∃ δ > 0, ∀ J γ, IsMaximalIntegralCurve f J γ → superProj (γ 0) = basisVec j →
                (∀ l ≠ j, ∀ q, γ 0 (Sum.inr ⟨l, q⟩) = c l q) →
                (∀ q, q ≠ i → q ≠ m → subProj (γ 0) j q = 0) →
                γ 0 ∈ Metric.thickening δ (S j c i) →
                ¬ ((trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ S j c m)) ∧
              ∀ J γ, IsMaximalIntegralCurve f J γ → superProj (γ 0) = basisVec j →
                (∀ l ≠ j, ∀ q, γ 0 (Sum.inr ⟨l, q⟩) = c l q) →
                ¬ ((trajAlphaLimit J γ).Nonempty ∧ trajAlphaLimit J γ ⊆ S j c i ∧
                  (trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ S j c m))) ∧
        (∀ j k, j ≠ k → Γ.Adj j k → HasHeteroclinicConn f (Nset j) (Nset k) ∧
          ∀ {δ : ℝ}, 0 < δ → HasExcitableConn f δ (Nset j) (Nset k)) ∧
        (∀ j k, j ≠ k → ¬ Γ.Adj j k →
          (∃ δ₀ > 0, ∀ J γ, IsMaximalIntegralCurve f J γ →
            (∀ l, l ≠ j → l ≠ k → γ 0 (Sum.inl l) = 0) →
            γ 0 ∈ Metric.thickening δ₀ (Nset j) →
            ¬ ((trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ Nset k)) ∧
          ∀ J γ, IsMaximalIntegralCurve f J γ →
            (∀ l, l ≠ j → l ≠ k → γ 0 (Sum.inl l) = 0) →
            ¬ ((trajAlphaLimit J γ).Nonempty ∧ trajAlphaLimit J γ ⊆ Nset j ∧
              (trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ Nset k))) :=
  rfl

/-- Characterization of `IsHeteroclinicHierarchicalTwoPlaneRealization`. -/
@[simp]
theorem isHeteroclinicHierarchicalTwoPlaneRealization_iff {N : ℕ} {n : Fin N → ℕ}
    {f : HierSpace N n → HierSpace N n} {Γ : Digraph (Fin N)}
    {G : ∀ j : Fin N, Digraph (Fin (n j))}
    {S : ∀ j : Fin N, (∀ l : Fin N, Fin (n l) → ℝ) → Fin (n j) → Set (HierSpace N n)}
    {Nset : Fin N → Set (HierSpace N n)} :
    IsHeteroclinicHierarchicalTwoPlaneRealization f Γ G S Nset ↔
      (∀ j, (Nset j).Nonempty ∧ IsFlowInvariant f (Nset j) ∧
          ∀ x ∈ Nset j, superProj x = basisVec j) ∧
        Pairwise (fun j k ↦ Disjoint (Nset j) (Nset k)) ∧
        (∀ j c, (∀ l q, c l q = 0 ∨ c l q = 1) →
          (∀ i, (S j c i).Nonempty ∧ IsFlowInvariant f (S j c i) ∧ S j c i ⊆ Nset j) ∧
            Pairwise (fun i m : Fin (n j) ↦ Disjoint (S j c i) (S j c m)) ∧
            (∀ i m, i ≠ m → (G j).Adj i m → HasHeteroclinicConn f (S j c i) (S j c m) ∧
              ∀ {δ : ℝ}, 0 < δ → HasExcitableConn f δ (S j c i) (S j c m)) ∧
            (∀ i m, i ≠ m → ¬ (G j).Adj i m →
              (∃ δ > 0, ∀ J γ, IsMaximalIntegralCurve f J γ → superProj (γ 0) = basisVec j →
                (∀ l ≠ j, ∀ q, γ 0 (Sum.inr ⟨l, q⟩) = c l q) →
                (∀ q, q ≠ i → q ≠ m → subProj (γ 0) j q = 0) →
                γ 0 ∈ Metric.thickening δ (S j c i) →
                ¬ ((trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ S j c m)) ∧
              ∀ J γ, IsMaximalIntegralCurve f J γ → superProj (γ 0) = basisVec j →
                (∀ l ≠ j, ∀ q, γ 0 (Sum.inr ⟨l, q⟩) = c l q) →
                ¬ ((trajAlphaLimit J γ).Nonempty ∧ trajAlphaLimit J γ ⊆ S j c i ∧
                  (trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ S j c m))) ∧
        (∀ j k, j ≠ k → Γ.Adj j k → HasHeteroclinicConn f (Nset j) (Nset k) ∧
          ∀ {δ : ℝ}, 0 < δ → HasExcitableConn f δ (Nset j) (Nset k)) ∧
        (∀ j k, j ≠ k → ¬ Γ.Adj j k →
          (∃ δ₀ > 0, ∀ J γ, IsMaximalIntegralCurve f J γ →
            (∀ l, l ≠ j → l ≠ k → γ 0 (Sum.inl l) = 0) →
            γ 0 ∈ Metric.thickening δ₀ (Nset j) →
            ¬ ((trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ Nset k)) ∧
          ∀ J γ, IsMaximalIntegralCurve f J γ →
            (∀ l, l ≠ j → l ≠ k → γ 0 (Sum.inl l) = 0) →
            ¬ ((trajAlphaLimit J γ).Nonempty ∧ trajAlphaLimit J γ ⊆ Nset j ∧
              (trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ Nset k)) :=
  .rfl

/-- **Main Section 5.2 two-level heteroclinic realization theorem (`paper1_revision.tex:870-878`)**:
for any oriented digraphs `Γ` and `G j` (`0 < n j`), sign matrices `IsSimplexCoeff Γ a` and
`IsSimplexCoeff (G j) (α j)`, and `0 < ε < 2`, `simplexSimplexHeteroclinicVF a α ε` realizes
`(Γ, G)` in the two-plane heteroclinic sense on every `{0, 1}`-copy `extSubEqSet j c` and extended
invariant subnetwork `extSubNetwork a α ε j`. -/
theorem simplexSimplexHeteroclinicVF_realizes_twoPlane {N : ℕ} {n : Fin N → ℕ}
    (hn : ∀ j, 0 < n j)
    {Γ : Digraph (Fin N)} (hΓ : Γ.IsOriented)
    {G : ∀ j : Fin N, Digraph (Fin (n j))} (hG : ∀ j, (G j).IsOriented)
    {a : Matrix (Fin N) (Fin N) ℝ} (ha : IsSimplexCoeff Γ a)
    {α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ} (hα : ∀ j, IsSimplexCoeff (G j) (α j))
    {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) :
    IsHeteroclinicHierarchicalTwoPlaneRealization (simplexSimplexHeteroclinicVF a α ε)
      Γ G (extSubEqSet (N := N) (n := n)) (extSubNetwork a α ε) := by
  have hf_cont : ContDiff ℝ 1 (simplexSimplexHeteroclinicVF a α ε) :=
    simplexSimplexHeteroclinicVF_contDiff a α hε0
  refine ⟨fun j ↦ ⟨extSubNetwork_nonempty a α ε j (hn j),
      simplexSimplexHeteroclinicVF_extSubNetwork_invariant ha.1 (fun i ↦ (hα j).1 i) hε0 hε2.le,
      fun x hx ↦ (mem_extSubNetwork_iff.mp hx).1⟩,
    extSubNetwork_pairwise_disjoint a α ε, ?_, ?_, ?_⟩
  · intro j c hc
    refine ⟨fun i ↦ ⟨extSubEqSet_nonempty j c i,
        extSubEqSet_invariant ha.1 hε0 hε2.le j c hc i ((hα j).1 i),
        extSubEqSet_subset_extSubNetwork a α ε j c hc i⟩,
      extSubEqSet_pairwise_disjoint j c, ?_, ?_⟩
    · intro i m him hadj
      have hconn := simplexSimplexHeteroclinicVF_sub_conn_copy ha.1 hε0 hε2.le j c hc him
        ((hα j).1 i) ((hα j).1 m) ((hα j).2.1 i m him hadj)
        ((hα j).2.2 m i him.symm (hG j hadj))
      exact ⟨hconn, fun hδ ↦ hasExcitableConn_of_hasHeteroclinicConn hf_cont hconn hδ⟩
    · intro i m him hnot
      exact ⟨simplexSimplexHeteroclinicVF_no_sub_slice_conn_copy ha.1 hε0 hε2.le j c hc him
          ((hα j).1 i) ((hα j).2.2 i m him hnot),
        simplexSimplexHeteroclinicVF_not_sub_heteroclinic_in_slice_copy ha.1 hε0 hε2.le j c hc him
          ((hα j).2.2 i m him hnot)⟩
  · intro j k hjk hadj
    have hconn := simplexSimplexHeteroclinicVF_hasHeteroclinicConn_of_adj hn hΓ ha
      (fun l i ↦ (hα l).1 i) hε0 hε2 hjk hadj
    exact ⟨hconn, fun hδ ↦ hasExcitableConn_of_hasHeteroclinicConn hf_cont hconn hδ⟩
  · intro j k hjk hnot
    have hjk_neg : a j k < 0 := ha.2.2 j k hjk hnot
    exact ⟨simplexSimplexHeteroclinicVF_no_super_slice_conn ha.1 α ε hjk hjk_neg,
      simplexSimplexHeteroclinicVF_not_heteroclinic_in_twoPlane_of_neg ha.1 α ε hjk hjk_neg⟩

/-- **Concrete Section 4.1 witness for Section 5.2**: `simplexSimplexHeteroclinicVF` with
`ex1SuperMat`, `ex1SubMats`, and `ε = 0.2` realizes `(cycleDigraph 3, ex1SubDigraphs)` in the
two-plane heteroclinic sense (`IsHeteroclinicHierarchicalTwoPlaneRealization`). -/
theorem ex1_heteroclinicMod_realizes :
    IsHeteroclinicHierarchicalTwoPlaneRealization
      (simplexSimplexHeteroclinicVF ex1SuperMat ex1SubMats (0.2 : ℝ))
      (cycleDigraph 3) ex1SubDigraphs (extSubEqSet (N := 3) (n := ex1Dim))
      (extSubNetwork ex1SuperMat ex1SubMats (0.2 : ℝ)) := by
  have hn : ∀ j : Fin 3, 0 < ex1Dim j := fun j ↦ by fin_cases j <;> decide
  have hΓ : (cycleDigraph 3).IsOriented := cycleDigraph_isOriented (by norm_num)
  have hG : ∀ j : Fin 3, (ex1SubDigraphs j).IsOriented := fun j ↦ by
    fin_cases j
    · exact cycleDigraph_isOriented (by norm_num)
    · exact cycleDigraph_reverse_isOriented (by norm_num)
    · exact kirkSilberDigraph_isOriented
  have hα : ∀ j : Fin 3, IsSimplexCoeff (ex1SubDigraphs j) (ex1SubMats j) := fun j ↦ by
    fin_cases j
    · exact ex1Sub1Mat_isSimplexCoeff
    · exact ex1Sub2Mat_isSimplexCoeff
    · exact ex1Sub3Mat_isSimplexCoeff
  exact simplexSimplexHeteroclinicVF_realizes_twoPlane hn hΓ hG
    ex1SuperMat_isSimplexCoeff hα ex1_eps_bounds.1 ex1_eps_bounds.2.2.2

/-- **Concrete Section 4.2 witness for Section 5.2**: `simplexSimplexHeteroclinicVF` with
`ex2SuperMat`, `ex2SubMats`, and `ε = 0.2` realizes `(kirkSilberDigraph, ex2SubDigraphs)` in the
two-plane heteroclinic sense (`IsHeteroclinicHierarchicalTwoPlaneRealization`). -/
theorem ex2_heteroclinicMod_realizes :
    IsHeteroclinicHierarchicalTwoPlaneRealization
      (simplexSimplexHeteroclinicVF ex2SuperMat ex2SubMats (0.2 : ℝ))
      kirkSilberDigraph ex2SubDigraphs (extSubEqSet (N := 4) (n := ex2Dim))
      (extSubNetwork ex2SuperMat ex2SubMats (0.2 : ℝ)) := by
  have hn : ∀ j : Fin 4, 0 < ex2Dim j := fun j ↦ by fin_cases j <;> decide
  have hG : ∀ j : Fin 4, (ex2SubDigraphs j).IsOriented := fun j ↦ by
    fin_cases j
    · exact cycleDigraph_isOriented (by norm_num)
    · exact cycleDigraph_reverse_isOriented (by norm_num)
    · exact cycleDigraph_isOriented (by norm_num)
    · exact cycleDigraph_reverse_isOriented (by norm_num)
  have hα : ∀ j : Fin 4, IsSimplexCoeff (ex2SubDigraphs j) (ex2SubMats j) := fun j ↦ by
    fin_cases j
    · exact ex1Sub1Mat_isSimplexCoeff
    · exact ex1Sub2Mat_isSimplexCoeff
    · exact ex2Sub3Mat_isSimplexCoeff
    · exact ex2Sub4Mat_isSimplexCoeff
  exact simplexSimplexHeteroclinicVF_realizes_twoPlane hn kirkSilberDigraph_isOriented hG
    ex2SuperMat_isSimplexCoeff hα ex1_eps_bounds.1 ex1_eps_bounds.2.2.2

end HeteroclinicModRealization

end Papers.arxiv_2603_06157
