module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Del Grande, Christoph Brune,
   Marcello Carioni, "A Dual Certificate Approach to Sparsity in Infinite-Width Shallow Neural
   Networks", arXiv:2603.17785, https://arxiv.org/abs/2603.17785. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17785.Uniqueness

/-!
# Sparse Stability and Exact Support Recovery in the Low-Noise Regime

Formalizes Section 4.0 and Remark `rem:ND_not_needed` of *A Dual Certificate Approach to Sparsity
in Infinite-Width Shallow Neural Networks* (`arXiv:2603.17785`): the admissible noise regime
`N_{α, λ₀}` (`eq:noise_set`), extended support `Ext(μ₀)` / `Ext^ε(μ₀)`, support localization
(`le:local_support`), compatible strata `F_π^{J^k}` (`eq:higher_reg`), boundary non-degeneracy
`(ND)`, and sparse stability with unique atom locations and uniform convergence (`unique_loc`).

## Main declarations

- `noiseRegime`, `noiseRegime_mono`, `extendedSupport`, `extendedSupportNhds`,
  `radonSupport_subset_extendedSupport_of_isHardDualCertificate`,
  `radonSupport_subset_extendedSupport_of_isSoftDualCertificate`, `local_support_of_noiseRegime`
- `compatibleStrata`, `mem_closure_of_mem_compatibleStrata`,
  `one_le_norm_projGatedVector_of_mem_compatibleStrata`,
  `projGatedVector_ne_zero_of_mem_compatibleStrata`, `activeSet_mem_compatibleStrata_near`,
  `SatisfiesND`, `satisfiesND_of_interior`
- `sparse_stability_unique_locations`

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2603_17785

section NoiseRegimeAndExtendedSupport

variable {d n : ℕ}

/-- Admissible noise regime `N_{α, λ₀} = {(λ, ζ) | 0 < λ ≤ λ₀ ∧ ‖ζ‖ ≤ α λ}` (`eq:noise_set`). -/
def noiseRegime (n : ℕ) (α lam₀ : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
  {p | 0 < p.1 ∧ p.1 ≤ lam₀ ∧ ‖p.2‖ ≤ α * p.1}

theorem noiseRegime_def (n : ℕ) (α lam₀ : ℝ) :
    noiseRegime n α lam₀ = {p | 0 < p.1 ∧ p.1 ≤ lam₀ ∧ ‖p.2‖ ≤ α * p.1} := by rw [noiseRegime]

@[simp]
theorem mem_noiseRegime_iff {α lam₀ : ℝ} {p : ℝ × EuclideanSpace ℝ (Fin n)} :
    p ∈ noiseRegime n α lam₀ ↔ 0 < p.1 ∧ p.1 ≤ lam₀ ∧ ‖p.2‖ ≤ α * p.1 := by rw [noiseRegime]; rfl

/-- Monotonicity of `N_{α, λ₀}` in `α` and `λ₀`. -/
theorem noiseRegime_mono {α₁ α₂ lam₁ lam₂ : ℝ} (hα : α₁ ≤ α₂) (hlam : lam₁ ≤ lam₂) :
    noiseRegime n α₁ lam₁ ⊆ noiseRegime n α₂ lam₂ := fun _ hp ↦
  ⟨hp.1, hp.2.1.trans hlam, hp.2.2.trans (mul_le_mul_of_nonneg_right hα hp.1.le)⟩

/-- Extended support `Ext(μ₀) = {w ∈ 𝕊^{d-1} | |K_* p₀(w)| = 1}` (Section 4.0). -/
def extendedSupport (x : Fin n → EuclideanSpace ℝ (Fin d)) (p₀ : EuclideanSpace ℝ (Fin n)) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := extremeSet x p₀

theorem extendedSupport_def (x : Fin n → EuclideanSpace ℝ (Fin d)) (p₀ : EuclideanSpace ℝ (Fin n)) :
    extendedSupport x p₀ = extremeSet x p₀ := by rw [extendedSupport]

@[simp]
theorem mem_extendedSupport_iff {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {p₀ : EuclideanSpace ℝ (Fin n)} {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    w ∈ extendedSupport x p₀ ↔ |reluNetPreAdjoint x p₀ w| = 1 := by
  rw [extendedSupport_def, mem_extremeSet_iff]

/-- Every measure certified by a hard dual certificate `p₀` has support contained in `Ext(μ₀)`. -/
theorem radonSupport_subset_extendedSupport_of_isHardDualCertificate
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y₀ p₀ : EuclideanSpace ℝ (Fin n)}
    {μ₀ : RadonSignedMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hcert : IsHardDualCertificate (reluNetOp x) (reluNetPreAdjoint x) y₀ μ₀ p₀) :
    radonSupport μ₀ ⊆ extendedSupport x p₀ := fun _ hw ↦ mem_extendedSupport_iff.mpr <|
  (radonSupport_subset_of_isHardDualCertificate (isWeakStarToStrongContinuous_reluNetOp x)
    (isPreAdjoint_reluNetOp x) hcert).2 hw

/-- Every measure certified by a soft dual certificate `p` has support in `extendedSupport x p`. -/
theorem radonSupport_subset_extendedSupport_of_isSoftDualCertificate
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {lam : ℝ} (hlam : 0 < lam)
    {y p : EuclideanSpace ℝ (Fin n)}
    {μ : RadonSignedMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hcert : IsSoftDualCertificate (reluNetOp x) (reluNetPreAdjoint x) lam y μ p) :
    radonSupport μ ⊆ extendedSupport x p := fun _ hw ↦ mem_extendedSupport_iff.mpr <|
  (radonSupport_subset_of_isSoftDualCertificate (isPreAdjoint_reluNetOp x) hlam hcert).2 hw

/-- Open `ε`-neighborhood `Ext^ε(μ₀) = ⋃_{w ∈ Ext(μ₀)} B_ε(w)` of the extended support. -/
def extendedSupportNhds (x : Fin n → EuclideanSpace ℝ (Fin d)) (p₀ : EuclideanSpace ℝ (Fin n))
    (ε : ℝ) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ⋃ w ∈ extendedSupport x p₀, Metric.ball w ε

theorem extendedSupportNhds_def (x : Fin n → EuclideanSpace ℝ (Fin d))
    (p₀ : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    extendedSupportNhds x p₀ ε = ⋃ w ∈ extendedSupport x p₀, Metric.ball w ε := by
  rw [extendedSupportNhds]

@[simp]
theorem mem_extendedSupportNhds_iff {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {p₀ : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    u ∈ extendedSupportNhds x p₀ ε ↔ ∃ w ∈ extendedSupport x p₀, u ∈ Metric.ball w ε := by
  rw [extendedSupportNhds_def]; simp only [Set.mem_iUnion, exists_prop]

private lemma abs_reluNetPreAdjoint_sub_le (x : Fin n → EuclideanSpace ℝ (Fin d))
    (p q : EuclideanSpace ℝ (Fin n)) (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    |reluNetPreAdjoint x p w - reluNetPreAdjoint x q w| ≤ (∑ j : Fin n, ‖x j‖) * ‖p - q‖ := by
  have h := ContinuousMap.norm_coe_le_norm (reluNetPreAdjoint x p - reluNetPreAdjoint x q) w
  rw [Real.norm_eq_abs, ContinuousMap.sub_apply, ← map_sub] at h
  exact h.trans (norm_reluNetPreAdjoint_le x (p - q))

/-- **Lemma `le:local_support`**: let `p₀` be the minimal-norm dual solution to `D_0(y₀)`. For any
`ε > 0` and `δ > 0`, there exist `α > 0` and `λ₀ > 0` such that for every `(λ, ζ) ∈ N_{α, λ₀}`,
the dual soft maximizer `p_{λ,ζ}` satisfies `‖p_{λ,ζ} - p₀‖ ≤ δ`, and every soft minimizer
`μ_{λ,ζ}` of `P_λ(y₀ + ζ)` has support contained in `Ext^ε(μ₀)`. -/
theorem local_support_of_noiseRegime {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y₀ p₀ : EuclideanSpace ℝ (Fin n)}
    (hp₀ : IsMinimalNormDualSolution (reluNetPreAdjoint x) y₀ p₀)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ α > 0, ∃ lam₀ > 0,
      ∀ (lam : ℝ) (ζ : EuclideanSpace ℝ (Fin n)), (lam, ζ) ∈ noiseRegime n α lam₀ →
        let p := dualSoftMaximizer (isPreAdjoint_reluNetOp x) lam (y₀ + ζ)
        ‖p - p₀‖ ≤ δ ∧
        ∀ μ : RadonSignedMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
          IsSoftMinimizer (reluNetOp x) lam (y₀ + ζ) μ →
          radonSupport μ ⊆ extendedSupportNhds x p₀ ε := by
  let K := (extendedSupportNhds x p₀ ε)ᶜ
  have hp₀_feas := ((isDualHardMaximizer_def ..).mp ((isMinimalNormDualSolution_def ..).mp hp₀).1).1
  have hK_lt : ∀ w ∈ K, |reluNetPreAdjoint x p₀ w| < 1 := fun w hw ↦ lt_of_le_of_ne
    ((Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm _ w).trans
      (mem_dualFeasibleSet_iff.mp hp₀_feas)) fun heq ↦ hw <|
    mem_extendedSupportNhds_iff.mpr ⟨w, mem_extendedSupport_iff.mpr heq, Metric.mem_ball_self hε⟩
  obtain ⟨γ, hγ_pos, hγ_le⟩ : ∃ γ > 0, ∀ w ∈ K, |reluNetPreAdjoint x p₀ w| ≤ 1 - γ := by
    by_cases hKne : K.Nonempty
    · have hK_cmp : IsCompact K := (extendedSupportNhds_def x p₀ ε ▸
        isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).isClosed_compl.isCompact
      obtain ⟨w_max, hw_max, hmax⟩ := hK_cmp.exists_isMaxOn hKne
        (continuous_abs.comp (reluNetPreAdjoint x p₀).continuous).continuousOn
      refine ⟨1 - |reluNetPreAdjoint x p₀ w_max|, sub_pos.mpr (hK_lt w_max hw_max), fun w hw ↦ ?_⟩
      have hle : |reluNetPreAdjoint x p₀ w| ≤ |reluNetPreAdjoint x p₀ w_max| := hmax hw; linarith
    · exact ⟨1, zero_lt_one, fun w hw ↦ by simp [Set.not_nonempty_iff_eq_empty.mp hKne] at hw⟩
  let C : ℝ := (∑ j : Fin n, ‖x j‖) + 1; have hC_pos : 0 < C := by positivity
  let δ' : ℝ := min δ (γ / (2 * C)); have hδ'_pos : 0 < δ' := lt_min hδ (by positivity)
  obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_dualSoftMaximizer_minimalNorm (isPreAdjoint_reluNetOp x) hp₀) (δ' / 2)
    (half_pos hδ'_pos)
  refine ⟨δ' / 2, half_pos hδ'_pos, r / 2, half_pos hr_pos, fun lam ζ hreg ↦ ?_⟩
  rcases mem_noiseRegime_iff.mp hreg with ⟨hlam_pos, hlam_le, hζ_le⟩; dsimp only
  set p := dualSoftMaximizer (isPreAdjoint_reluNetOp x) lam (y₀ + ζ)
  set p_lam := dualSoftMaximizer (isPreAdjoint_reluNetOp x) lam y₀
  have hp_lip : ‖p - p_lam‖ ≤ δ' / 2 :=
    (add_sub_cancel_left y₀ ζ ▸ norm_dualSoftMaximizer_sub_le (isPreAdjoint_reluNetOp x)
      hlam_pos (y₀ + ζ) y₀).trans ((div_le_iff₀ hlam_pos).mpr hζ_le)
  have hp_lam : ‖p_lam - p₀‖ ≤ δ' / 2 := (dist_eq_norm p_lam p₀ ▸
    hr hlam_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos]; linarith)).le
  have hp_close : ‖p - p₀‖ ≤ δ' := by
    linarith [sub_add_sub_cancel p p_lam p₀ ▸ norm_add_le (p - p_lam) (p_lam - p₀)]
  refine ⟨hp_close.trans (min_le_left _ _), fun μ hμ w hw ↦ by_contra fun hnot ↦ ?_⟩
  have hw_ext : |reluNetPreAdjoint x p w| = 1 := mem_extendedSupport_iff.mp <|
    radonSupport_subset_extendedSupport_of_isSoftDualCertificate hlam_pos
      (isSoftDualCertificate_of_isSoftMinimizer (isPreAdjoint_reluNetOp x) hlam_pos hμ) hw
  have h1 := (abs_reluNetPreAdjoint_sub_le x p p₀ w).trans (mul_le_mul (by dsimp [C]; linarith)
    (hp_close.trans (min_le_right _ _)) (norm_nonneg _) hC_pos.le)
  have h2 : C * (γ / (2 * C)) = γ / 2 := by field_simp [hC_pos.ne']
  linarith [add_sub_cancel (reluNetPreAdjoint x p₀ w) (reluNetPreAdjoint x p w) ▸
    abs_add_le (reluNetPreAdjoint x p₀ w) (reluNetPreAdjoint x p w - reluNetPreAdjoint x p₀ w),
    hγ_le w hnot]

end NoiseRegimeAndExtendedSupport

section CompatibleStrataAndND

variable {d n N : ℕ}

/-- Compatible family of strata `F_{π₀}^{J₀}` (`eq:higher_reg`): pairs `(J, π)` with nonempty
stratum `R_π^J`, `J₀ ⊆ J`, and `π j = π₀ j` for all `j ∈ J₀`. -/
def compatibleStrata (x : Fin n → EuclideanSpace ℝ (Fin d)) (J₀ : Finset (Fin n))
    (π₀ : Fin n → Bool) : Set (Finset (Fin n) × (Fin n → Bool)) :=
  {q | (dualStratum x q.1 q.2).Nonempty ∧ J₀ ⊆ q.1 ∧ ∀ j ∈ J₀, q.2 j = π₀ j}

theorem compatibleStrata_def (x : Fin n → EuclideanSpace ℝ (Fin d)) (J₀ : Finset (Fin n))
    (π₀ : Fin n → Bool) :
    compatibleStrata x J₀ π₀ =
      {q | (dualStratum x q.1 q.2).Nonempty ∧ J₀ ⊆ q.1 ∧ ∀ j ∈ J₀, q.2 j = π₀ j} := by
  rw [compatibleStrata]

@[simp]
theorem mem_compatibleStrata_iff {x : Fin n → EuclideanSpace ℝ (Fin d)} {J₀ : Finset (Fin n)}
    {π₀ : Fin n → Bool} {q : Finset (Fin n) × (Fin n → Bool)} :
    q ∈ compatibleStrata x J₀ π₀ ↔
      (dualStratum x q.1 q.2).Nonempty ∧ J₀ ⊆ q.1 ∧ ∀ j ∈ J₀, q.2 j = π₀ j := by
  rw [compatibleStrata]; rfl

private lemma inner_ne_zero_of_mem_openHalfSpace {u v : EuclideanSpace ℝ (Fin d)} {b : Bool}
    (h : u ∈ openHalfSpace v b) : ⟪u, v⟫ ≠ 0 := by
  rw [openHalfSpace_def] at h
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at h
  · exact h.ne
  · exact h.ne'

/-- Every point `w₀ ∈ R_{π₀}^{J₀}` lies in the closure of every compatible stratum
`R_π^J ∈ F_{π₀}^{J₀}`. -/
theorem mem_closure_of_mem_compatibleStrata {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {J₀ J : Finset (Fin n)} {π₀ π : Fin n → Bool} {w₀ : EuclideanSpace ℝ (Fin d)}
    (hw₀ : w₀ ∈ dualStratum x J₀ π₀) (hq : (J, π) ∈ compatibleStrata x J₀ π₀) :
    w₀ ∈ closure (dualStratum x J π) := by
  rcases mem_compatibleStrata_iff.mp hq with ⟨⟨v, hv⟩, hsub, hagree⟩; dsimp only at hv hsub hagree
  have hw₀L := dualStratum_subset_stratumSubspace x J₀ π₀ hw₀
  have hvL := dualStratum_subset_stratumSubspace x J π hv
  have hcont : Continuous fun t : ℝ ↦ w₀ + t • v := by fun_prop
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp <| (hcont.continuousAt (x := (0 : ℝ)))
    |>.preimage_mem_nhds ((J₀.finite_toSet.isOpen_biInter fun j _ ↦
      isOpen_openHalfSpace (x j) (π₀ j)).mem_nhds
      (by rw [zero_smul, add_zero]; exact (dualStratum_def x J₀ π₀ ▸ hw₀).1))
  rw [Metric.mem_closure_iff]; intro ε hε
  let t : ℝ := min (δ / 2) (ε / (2 * (‖v‖ + 1)))
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by positivity)
  have ht_lt : t < δ := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨w₀ + t • v, (dualStratum_def x J π).symm ▸ ⟨Set.mem_iInter₂.mpr fun j hj ↦ ?_, ?_⟩, ?_⟩
  · by_cases hj₀ : j ∈ J₀
    · rw [hagree j hj₀]
      exact Set.mem_iInter₂.mp
        (hδ (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos])) j hj₀
    · have hvj := Set.mem_iInter₂.mp ((dualStratum_def x J π ▸ hv).1) j hj
      rw [openHalfSpace_def] at hvj ⊢
      cases hπj : π j <;>
        simp only [hπj, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hvj ⊢ <;>
        rw [inner_add_left, inner_smul_left, (mem_stratumSubspace_iff.mp hw₀L) j hj₀, zero_add]
      · exact mul_neg_of_pos_of_neg ht_pos hvj
      · exact mul_pos ht_pos hvj
  · rw [SetLike.mem_coe, mem_stratumSubspace_iff]; intro j hj
    rw [inner_add_left, inner_smul_left, (mem_stratumSubspace_iff.mp hw₀L) j (fun h ↦ hj (hsub h)),
      (mem_stratumSubspace_iff.mp hvL) j hj, mul_zero, add_zero]
  · rw [dist_eq_norm, show w₀ - (w₀ + t • v) = -(t • v) by abel, norm_neg, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have h1 := mul_le_mul (min_le_right (δ / 2) (ε / (2 * (‖v‖ + 1))))
      (le_add_of_nonneg_right zero_le_one : ‖v‖ ≤ ‖v‖ + 1) (norm_nonneg v) (by positivity)
    have h2 : (ε / (2 * (‖v‖ + 1))) * (‖v‖ + 1) = ε / 2 := by
      field_simp [(by positivity : (0 : ℝ) < ‖v‖ + 1).ne']
    linarith

/-- If `w₀ ∈ R_{π₀}^{J₀} ∩ 𝕊^{d-1}` satisfies `|K_* p₀(w₀)| = 1`, then for every compatible stratum
`(J, π) ∈ F_{π₀}^{J₀}`, `1 ≤ ‖tilde z(p₀; J, π)‖`. -/
theorem one_le_norm_projGatedVector_of_mem_compatibleStrata {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {p₀ : EuclideanSpace ℝ (Fin n)} {J₀ J : Finset (Fin n)} {π₀ π : Fin n → Bool}
    {w₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hw₀ : w₀.1 ∈ dualStratum x J₀ π₀) (hext : |reluNetPreAdjoint x p₀ w₀| = 1)
    (hq : (J, π) ∈ compatibleStrata x J₀ π₀) : 1 ≤ ‖projGatedVector x p₀ J π‖ := by
  have hcs := abs_real_inner_le_norm (projGatedVector x p₀ J π) w₀.1
  rwa [← reluNetPreAdjoint_eq_inner_projGatedVector p₀ (mem_closure_of_mem_compatibleStrata hw₀ hq),
    hext, show ‖w₀.1‖ = 1 by simp, mul_one] at hcs

/-- If `w₀ ∈ R_{π₀}^{J₀} ∩ 𝕊^{d-1}` satisfies `|K_* p₀(w₀)| = 1`, then every compatible stratum
`(J, π) ∈ F_{π₀}^{J₀}` has nonzero projected gated vector `tilde z(p₀; J, π) ≠ 0`. -/
theorem projGatedVector_ne_zero_of_mem_compatibleStrata {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {p₀ : EuclideanSpace ℝ (Fin n)} {J₀ J : Finset (Fin n)} {π₀ π : Fin n → Bool}
    {w₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hw₀ : w₀.1 ∈ dualStratum x J₀ π₀) (hext : |reluNetPreAdjoint x p₀ w₀| = 1)
    (hq : (J, π) ∈ compatibleStrata x J₀ π₀) : projGatedVector x p₀ J π ≠ 0 := fun h0 ↦ by
  have hle := one_le_norm_projGatedVector_of_mem_compatibleStrata hw₀ hext hq
  rw [h0, norm_zero] at hle; norm_num at hle

/-- Sufficiently small neighborhoods of `w₀ ∈ R_{π₀}^{J₀}` only meet strata in `F_{π₀}^{J₀}`. -/
theorem activeSet_mem_compatibleStrata_near {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {J₀ : Finset (Fin n)} {π₀ : Fin n → Bool} {w₀ : EuclideanSpace ℝ (Fin d)}
    (hw₀ : w₀ ∈ dualStratum x J₀ π₀) :
    ∃ r > 0, ∀ w : EuclideanSpace ℝ (Fin d), ‖w - w₀‖ < r →
      (activeSet x w, signPattern x w) ∈ compatibleStrata x J₀ π₀ := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp
    (J₀.finite_toSet.isOpen_biInter fun j _ ↦ isOpen_openHalfSpace (x j) (π₀ j)) w₀
    (dualStratum_def x J₀ π₀ ▸ hw₀).1
  refine ⟨r, hr_pos, fun w hw ↦ ?_⟩
  have hmem := Set.mem_iInter₂.mp (hr (by rwa [Metric.mem_ball, dist_eq_norm]))
  refine mem_compatibleStrata_iff.mpr ⟨⟨w, mem_dualStratum_activeSet x w⟩,
    fun j hj ↦ (activeSet_def x w ▸ Finset.mem_filter).mpr
      ⟨Finset.mem_univ j, inner_ne_zero_of_mem_openHalfSpace (hmem j hj)⟩, fun j hj ↦ ?_⟩
  have hwj := hmem j hj; dsimp only; rw [signPattern_def]; rw [openHalfSpace_def] at hwj
  cases hπj : π₀ j <;> simp only [hπj, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hwj
  · exact decide_eq_false (not_lt.mpr hwj.le)
  · exact decide_eq_true hwj

/-- **Boundary non-degeneracy condition `(ND)`** (Section 4.0): for each atom `w₀^i` lying in its
stratum `R_{π₀}^{J₀}`, any two distinct strata `R_{π¹}^{J₁} ≠ R_{π²}^{J²}` in `F_{π₀}^{J₀}` with
nonzero projected gated vectors have distinct unit directions. -/
def SatisfiesND (x : Fin n → EuclideanSpace ℝ (Fin d)) (p₀ : EuclideanSpace ℝ (Fin n))
    (w₀ : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : Prop :=
  ∀ i : Fin N, let J₀ := activeSet x (w₀ i).1; let π₀ := signPattern x (w₀ i).1
    ∀ q₁ ∈ compatibleStrata x J₀ π₀, ∀ q₂ ∈ compatibleStrata x J₀ π₀,
      dualStratum x q₁.1 q₁.2 ≠ dualStratum x q₂.1 q₂.2 →
      projGatedVector x p₀ q₁.1 q₁.2 ≠ 0 → projGatedVector x p₀ q₂.1 q₂.2 ≠ 0 →
      ‖projGatedVector x p₀ q₁.1 q₁.2‖⁻¹ • projGatedVector x p₀ q₁.1 q₁.2 ≠
        ‖projGatedVector x p₀ q₂.1 q₂.2‖⁻¹ • projGatedVector x p₀ q₂.1 q₂.2

theorem satisfiesND_def (x : Fin n → EuclideanSpace ℝ (Fin d)) (p₀ : EuclideanSpace ℝ (Fin n))
    (w₀ : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    SatisfiesND x p₀ w₀ =
      ∀ i : Fin N, let J₀ := activeSet x (w₀ i).1; let π₀ := signPattern x (w₀ i).1
        ∀ q₁ ∈ compatibleStrata x J₀ π₀, ∀ q₂ ∈ compatibleStrata x J₀ π₀,
          dualStratum x q₁.1 q₁.2 ≠ dualStratum x q₂.1 q₂.2 →
          projGatedVector x p₀ q₁.1 q₁.2 ≠ 0 → projGatedVector x p₀ q₂.1 q₂.2 ≠ 0 →
          ‖projGatedVector x p₀ q₁.1 q₁.2‖⁻¹ • projGatedVector x p₀ q₁.1 q₁.2 ≠
            ‖projGatedVector x p₀ q₂.1 q₂.2‖⁻¹ • projGatedVector x p₀ q₂.1 q₂.2 := by
  rw [SatisfiesND]

/-- **Remark `rem:ND_not_needed`**: whenever every atom `w₀^i` lies in the interior of a dual
region `R_{π^i}`, the boundary non-degeneracy condition `(ND)` holds automatically. -/
theorem satisfiesND_of_interior {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {p₀ : EuclideanSpace ℝ (Fin n)} {w₀ : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hint : ∀ i : Fin N, ∃ π : Fin n → Bool, (w₀ i).1 ∈ dualRegion x π) :
    SatisfiesND x p₀ w₀ := by
  rw [satisfiesND_def]; intro i J₀ π₀ q₁ hq₁ q₂ hq₂ hne; exfalso; obtain ⟨π, hπ⟩ := hint i
  have hJ₀ : J₀ = Finset.univ := Finset.eq_univ_of_forall fun j ↦
    (activeSet_def x (w₀ i).1 ▸ Finset.mem_filter).mpr ⟨Finset.mem_univ j,
      inner_ne_zero_of_mem_openHalfSpace (Set.mem_iInter.mp (dualRegion_def x π ▸ hπ) j)⟩
  rcases mem_compatibleStrata_iff.mp hq₁ with ⟨_, hs₁, ha₁⟩
  rcases mem_compatibleStrata_iff.mp hq₂ with ⟨_, hs₂, ha₂⟩
  exact hne (by
    rw [Finset.eq_univ_of_forall fun j ↦ hs₁ (hJ₀ ▸ Finset.mem_univ j),
      Finset.eq_univ_of_forall fun j ↦ hs₂ (hJ₀ ▸ Finset.mem_univ j),
      show q₁.2 = π₀ from funext fun j ↦ ha₁ j (hJ₀ ▸ Finset.mem_univ j),
      show q₂.2 = π₀ from funext fun j ↦ ha₂ j (hJ₀ ▸ Finset.mem_univ j)])

end CompatibleStrataAndND

section SparseStability

variable {d n N : ℕ}

private lemma abs_of_sign {s : ℝ} (hs : s = 1 ∨ s = -1) : |s| = 1 := by
  rcases hs with rfl | rfl <;> norm_num

private lemma eq_mul_of_sign {a b s : ℝ} (hs : s = 1 ∨ s = -1) (h : a = b * s) : b = s * a := by
  rcases hs with rfl | rfl <;> linarith

private lemma exists_pos_forall_le {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ r > 0, ∀ i, r ≤ f i := by
  have : Fintype ι := Fintype.ofFinite ι
  by_cases h : (Finset.univ : Finset ι).Nonempty
  · exact ⟨Finset.univ.inf' h f, (Finset.lt_inf'_iff h).mpr fun i _ ↦ hf i,
      fun i ↦ Finset.inf'_le f (Finset.mem_univ i)⟩
  · exact ⟨1, zero_lt_one, fun i ↦ absurd (Finset.mem_univ i)
      (by rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp)⟩

private lemma apply_eq_sign_of_sum_dirac {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin n)} {w : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {c σ : Fin N → ℝ} (hinj : Function.Injective w) (hc : ∀ i, 0 < c i)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    {μ : RadonSignedMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hsub : reluNetPreAdjoint x p ∈ tvSubdiff μ)
    (hμ : μ = ∑ i : Fin N, (c i * σ i) • RadonSignedMeasure.dirac (w i)) (i : Fin N) :
    reluNetPreAdjoint x p (w i) = σ i := by
  have hcomp := apply_eq_sign_of_singleton_ne_zero hsub (x := w i)
  rw [hμ, sum_dirac_apply_singleton Finset.univ _ w hinj.injOn (Finset.mem_univ i)] at hcomp
  rcases hσ i with h | h
  · rw [h, mul_one] at hcomp; rw [h]; exact hcomp.1 (hc i)
  · rw [h, mul_neg_one] at hcomp; rw [h]; exact hcomp.2 (by linarith [hc i])

private lemma at_most_one_extreme_near {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {w₀ : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {σ : Fin N → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) {y₀ p₀ : EuclideanSpace ℝ (Fin n)}
    (hp₀ : IsMinimalNormDualSolution (reluNetPreAdjoint x) y₀ p₀) (hinj₀ : Function.Injective w₀)
    (hη₀ : ∀ i, reluNetPreAdjoint x p₀ (w₀ i) = σ i)
    (hlc : SatisfiesLC x p₀ w₀) (hnd : SatisfiesND x p₀ w₀) :
    ∃ α₁ > 0, ∃ lam₁ > 0, ∃ ε₀ > 0,
      (∀ i j, i ≠ j → Disjoint (Metric.ball (w₀ i) ε₀) (Metric.ball (w₀ j) ε₀)) ∧
      ∀ (lam : ℝ) (ζ : EuclideanSpace ℝ (Fin n)), (lam, ζ) ∈ noiseRegime n α₁ lam₁ →
        let p := dualSoftMaximizer (isPreAdjoint_reluNetOp x) lam (y₀ + ζ)
        (∀ μ, IsSoftMinimizer (reluNetOp x) lam (y₀ + ζ) μ →
          radonSupport μ ⊆ ⋃ i, Metric.ball (w₀ i) ε₀) ∧
        (∀ i, ∀ w ∈ extremeSet x p ∩ Metric.ball (w₀ i) ε₀, reluNetPreAdjoint x p w = σ i) ∧
        (∀ i, (extremeSet x p ∩ Metric.ball (w₀ i) ε₀).Subsingleton) := by
  classical
  have hη₀_abs : ∀ i, |reluNetPreAdjoint x p₀ (w₀ i)| = 1 := fun i ↦ hη₀ i ▸ abs_of_sign (hσ i)
  have hext_eq : extendedSupport x p₀ = Set.range w₀ := Set.ext fun u ↦
    ⟨fun hu ↦ by_contra fun hn ↦ by
        linarith [mem_extendedSupport_iff.mp hu, (satisfiesLC_def x p₀ w₀ ▸ hlc) u hn],
      fun ⟨i, hi⟩ ↦ hi ▸ mem_extendedSupport_iff.mpr (hη₀_abs i)⟩
  obtain ⟨r_sep, hr_sep_pos, hr_sep⟩ := exists_pos_forall_le
    (ι := {p : Fin N × Fin N // p.1 ≠ p.2}) (fun p ↦ dist (w₀ p.1.1) (w₀ p.1.2))
    (fun p ↦ dist_pos.mpr fun h ↦ p.2 (hinj₀ h))
  choose r_cont hr_cont_pos hr_cont using fun i : Fin N ↦ Metric.continuousAt_iff.mp
    (reluNetPreAdjoint x p₀).continuous.continuousAt (1 / 2) (by norm_num)
  obtain ⟨r_sign, hr_sign_pos, hr_sign⟩ := exists_pos_forall_le r_cont hr_cont_pos
  choose r_strat hr_strat_pos hr_strat using
    fun i : Fin N ↦ activeSet_mem_compatibleStrata_near (mem_dualStratum_activeSet x (w₀ i).1)
  obtain ⟨r_comp, hr_comp_pos, hr_comp⟩ := exists_pos_forall_le r_strat hr_strat_pos
  let S (i : Fin N) := compatibleStrata x (activeSet x (w₀ i).1) (signPattern x (w₀ i).1)
  let unitProj (q : Finset (Fin n) × (Fin n → Bool)) (p : EuclideanSpace ℝ (Fin n)) :=
    ‖projGatedVector x p q.1 q.2‖⁻¹ • projGatedVector x p q.1 q.2
  have hproj_ne : ∀ i q, q ∈ S i → projGatedVector x p₀ q.1 q.2 ≠ 0 := fun i _ hq ↦
    projGatedVector_ne_zero_of_mem_compatibleStrata (mem_dualStratum_activeSet x (w₀ i).1)
      (hη₀_abs i) hq
  let P_nd := {t : Fin N × (Finset (Fin n) × (Fin n → Bool)) × (Finset (Fin n) × (Fin n → Bool)) //
    t.2.1 ∈ S t.1 ∧ t.2.2 ∈ S t.1 ∧ dualStratum x t.2.1.1 t.2.1.2 ≠ dualStratum x t.2.2.1 t.2.2.2}
  obtain ⟨c_nd, hc_nd_pos, hc_nd⟩ := exists_pos_forall_le (ι := P_nd)
    (fun t ↦ ‖unitProj t.1.2.1 p₀ - unitProj t.1.2.2 p₀‖) fun t ↦ norm_sub_pos_iff.mpr <|
      (satisfiesND_def x p₀ w₀ ▸ hnd) t.1.1 t.1.2.1 t.2.1 t.1.2.2 t.2.2.1 t.2.2.2
        (hproj_ne t.1.1 _ t.2.1) (hproj_ne t.1.1 _ t.2.2.1)
  let ε₀ : ℝ := min (min (r_sep / 2) r_sign) (min r_comp (c_nd / 5))
  have hε₀_pos : 0 < ε₀ :=
    lt_min (lt_min (half_pos hr_sep_pos) hr_sign_pos) (lt_min hr_comp_pos (by positivity))
  let C : ℝ := (∑ j : Fin n, ‖x j‖) + 1; have hC_pos : 0 < C := by positivity
  let δ_K : ℝ := 1 / (2 * C)
  choose δ_q hδ_q_pos hδ_q using fun t : {t : Fin N × (Finset (Fin n) × (Fin n → Bool)) //
      t.2 ∈ S t.1} ↦ Metric.continuousAt_iff.mp
    (((continuous_projGatedVector x t.1.2.1 t.1.2.2).norm.continuousAt.inv₀
        (norm_ne_zero_iff.mpr <| hproj_ne t.1.1 _ t.2)).smul
      (continuous_projGatedVector x t.1.2.1 t.1.2.2).continuousAt) ε₀ hε₀_pos
  obtain ⟨δ_z, hδ_z_pos, hδ_z⟩ := exists_pos_forall_le δ_q hδ_q_pos
  obtain ⟨α₁, hα₁_pos, lam₁, hlam₁_pos, hloc⟩ :=
    local_support_of_noiseRegime hp₀ hε₀_pos (lt_min (by positivity : 0 < δ_K) (half_pos hδ_z_pos))
  refine ⟨α₁, hα₁_pos, lam₁, hlam₁_pos, ε₀, hε₀_pos, fun i j hij ↦ Set.disjoint_left.mpr
    fun u hui huj ↦ ?_, fun lam ζ hreg ↦ ?_⟩
  · have h3 : ε₀ ≤ r_sep / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith [hr_sep ⟨(i, j), hij⟩, dist_triangle (w₀ i) u (w₀ j),
      dist_comm (w₀ i) u ▸ Metric.mem_ball.mp hui, Metric.mem_ball.mp huj]
  · dsimp only; set p := dualSoftMaximizer (isPreAdjoint_reluNetOp x) lam (y₀ + ζ)
    obtain ⟨hp_close, hsupp_loc⟩ := hloc lam ζ hreg
    have hp_feas := ((isDualSoftMaximizer_def ..).mp
      (dualSoftMaximizer_spec (isPreAdjoint_reluNetOp x) (mem_noiseRegime_iff.mp hreg).1
        (y₀ + ζ))).1
    have hη_close : ∀ w, |reluNetPreAdjoint x p w - reluNetPreAdjoint x p₀ w| < 1 / 2 := fun w ↦ by
      have h1 := (abs_reluNetPreAdjoint_sub_le x p p₀ w).trans (mul_le_mul_of_nonneg_left
        (hp_close.trans (min_le_left _ _)) (by positivity))
      have h2 : (∑ j : Fin n, ‖x j‖) * δ_K < C * δ_K :=
        mul_lt_mul_of_pos_right (by dsimp [C]; linarith) (by positivity)
      have h3 : C * δ_K = 1 / 2 := by dsimp [δ_K]; field_simp [hC_pos.ne']
      linarith
    have hsign_eq : ∀ i, ∀ w ∈ extremeSet x p ∩ Metric.ball (w₀ i) ε₀,
        reluNetPreAdjoint x p w = σ i := fun i w ⟨hw_ext, hw_ball⟩ ↦ by
      have h2 := Real.dist_eq .. ▸ hη₀ i ▸ hr_cont i ((Metric.mem_ball.mp hw_ball).trans_le
        (((min_le_left _ _).trans (min_le_right _ _)).trans (hr_sign i)))
      have hdiff : |reluNetPreAdjoint x p w - σ i| < 1 := by
        linarith [sub_add_sub_cancel (reluNetPreAdjoint x p w) (reluNetPreAdjoint x p₀ w) (σ i) ▸
          abs_add_le (reluNetPreAdjoint x p w - reluNetPreAdjoint x p₀ w)
            (reluNetPreAdjoint x p₀ w - σ i), hη_close w]
      rcases eq_or_eq_neg_of_abs_eq (mem_extremeSet_iff.mp hw_ext) with h1 | h1 <;>
        rcases hσ i with h3 | h3 <;> rw [h1, h3] at hdiff ⊢
      all_goals norm_num at hdiff
    refine ⟨fun μ hμ ↦ by
      have h := hsupp_loc μ hμ; rwa [extendedSupportNhds_def, hext_eq, Set.biUnion_range] at h,
      hsign_eq, fun i w₁ hw₁ w₂ hw₂ ↦ by_contra fun hne ↦ ?_⟩
    let q₁ := (activeSet x w₁.1, signPattern x w₁.1)
    let q₂ := (activeSet x w₂.1, signPattern x w₂.1)
    have hq_mem : ∀ w ∈ Metric.ball (w₀ i) ε₀, (activeSet x w.1, signPattern x w.1) ∈ S i :=
      fun w hw ↦ hr_strat i w.1 <| (dist_eq_norm w.1 (w₀ i).1 ▸ Subtype.dist_eq w (w₀ i) ▸
        Metric.mem_ball.mp hw).trans_le
          (((min_le_right _ _).trans (min_le_left _ _)).trans (hr_comp i))
    have hq₁ := hq_mem w₁ hw₁.2; have hq₂ := hq_mem w₂ hw₂.2
    have hstr_ne : dualStratum x q₁.1 q₁.2 ≠ dualStratum x q₂.1 q₂.2 := fun hEq ↦ by
      linarith [(unique_extreme_in_dualStratum hp_feas (mem_dualStratum_activeSet x w₁.1)
        (mem_extremeSet_iff.mp hw₁.1)).2.2.2 w₂
        (hEq ▸ subset_closure (mem_dualStratum_activeSet x w₂.1)) (Ne.symm hne),
        mem_extremeSet_iff.mp hw₂.1]
    have hw_repr : ∀ w, w ∈ extremeSet x p ∩ Metric.ball (w₀ i) ε₀ →
        w.1 = σ i • unitProj (activeSet x w.1, signPattern x w.1) p := fun w hw ↦ by
      have h := (unique_extreme_in_dualStratum hp_feas (mem_dualStratum_activeSet x w.1)
        (mem_extremeSet_iff.mp hw.1)).2.2.1
      have hsign : Real.sign (σ i) = σ i := by
        rcases hσ i with h1 | h1 <;> simp [h1, Real.sign_one, Real.sign_neg]
      rwa [hsign_eq i w hw, hsign] at h
    have hu_dist : ‖unitProj q₁ p - unitProj q₂ p‖ < 2 * ε₀ := by
      have hsm := norm_smul (σ i) (unitProj q₁ p - unitProj q₂ p)
      rw [Real.norm_eq_abs, abs_of_sign (hσ i), one_mul, smul_sub, ← hw_repr w₁ hw₁,
        ← hw_repr w₂ hw₂] at hsm
      rw [← hsm, ← dist_eq_norm, ← Subtype.dist_eq]
      linarith [dist_triangle w₁ (w₀ i) w₂, dist_comm (w₀ i) w₂ ▸ Metric.mem_ball.mp hw₂.2,
        Metric.mem_ball.mp hw₁.2]
    have hp_lt_z : dist p p₀ < δ_z :=
      (dist_eq_norm p p₀ ▸ hp_close.trans (min_le_right _ _)).trans_lt (half_lt_self hδ_z_pos)
    have hu₁ : ‖unitProj q₁ p₀ - unitProj q₁ p‖ < ε₀ := by
      rw [norm_sub_rev, ← dist_eq_norm]; exact hδ_q ⟨(i, q₁), hq₁⟩ (hp_lt_z.trans_le (hδ_z _))
    have hu₂ : ‖unitProj q₂ p - unitProj q₂ p₀‖ < ε₀ := by
      rw [← dist_eq_norm]; exact hδ_q ⟨(i, q₂), hq₂⟩ (hp_lt_z.trans_le (hδ_z _))
    have h1 := norm_add_le (unitProj q₁ p₀ - unitProj q₁ p) (unitProj q₁ p - unitProj q₂ p)
    have h2 := norm_add_le (unitProj q₁ p₀ - unitProj q₂ p) (unitProj q₂ p - unitProj q₂ p₀)
    rw [sub_add_sub_cancel] at h1 h2
    have hε_bound : ε₀ ≤ c_nd / 5 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hc_nd ⟨(i, q₁, q₂), hq₁, hq₂, hstr_ne⟩]

private lemma uniform_atom_approx_of_noiseRegime {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {w₀ : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {c₀ σ : Fin N → ℝ} (hc₀ : ∀ i, 0 < c₀ i) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    {μ₀ : RadonSignedMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hμ₀ : μ₀ = ∑ i : Fin N, (c₀ i * σ i) • RadonSignedMeasure.dirac (w₀ i))
    {y₀ : EuclideanSpace ℝ (Fin n)} (huniq₀ : ∀ μ, IsHardMinimizer (reluNetOp x) y₀ μ ↔ μ = μ₀)
    {α₁ lam₁ ε₀ : ℝ} (hlam₁ : 0 < lam₁) (hε₀ : 0 < ε₀)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Metric.ball (w₀ i) ε₀) (Metric.ball (w₀ j) ε₀))
    (hsubsing : ∀ lam ζ, (lam, ζ) ∈ noiseRegime n α₁ lam₁ → ∀ i,
      (extremeSet x (dualSoftMaximizer (isPreAdjoint_reluNetOp x) lam (y₀ + ζ)) ∩
        Metric.ball (w₀ i) ε₀).Subsingleton) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, δ ≤ lam₁ ∧ ∀ lam ζ, (lam, ζ) ∈ noiseRegime n α₁ δ →
      ∀ μ, IsSoftMinimizer (reluNetOp x) lam (y₀ + ζ) μ →
        ∀ i, ∃ u ∈ radonSupport μ ∩ Metric.ball (w₀ i) (min (ε₀ / 2) r),
          |σ i * μ {u} - c₀ i| < r := by
  classical
  by_contra hnot; push Not at hnot
  choose lam ζ hreg μ hmin idx hbad using fun k : ℕ ↦
    hnot (min lam₁ (1 / ((k : ℝ) + 1))) (lt_min hlam₁ (by positivity)) (min_le_left _ _)
  have hlam_pos : ∀ k, 0 < lam k := fun k ↦ (mem_noiseRegime_iff.mp (hreg k)).1
  have hlam_lim : Tendsto lam atTop (𝓝 0) := squeeze_zero (fun k ↦ (hlam_pos k).le)
    (fun k ↦ (mem_noiseRegime_iff.mp (hreg k)).2.1.trans (min_le_right _ _))
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hζ_lim : Tendsto (fun k ↦ ‖ζ k‖) atTop (𝓝 0) := squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ (mem_noiseRegime_iff.mp (hreg k)).2.2) (by simpa using hlam_lim.const_mul α₁)
  have hratio_lim : Tendsto (fun k ↦ ‖ζ k‖ ^ 2 / lam k) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ div_nonneg (sq_nonneg _) (hlam_pos k).le) (fun k ↦ ?_)
      (by simpa using hlam_lim.const_mul (α₁ ^ 2))
    have h := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (mem_noiseRegime_iff.mp (hreg k)).2.2 2) (hlam_pos k).le
    have heq : (α₁ * lam k) ^ 2 / lam k = α₁ ^ 2 * lam k := by field_simp [(hlam_pos k).ne']
    linarith
  have hws := hofmann_tendsto_of_unique (isWeakStarToStrongContinuous_reluNetOp x) huniq₀ hlam_pos
    hζ_lim hlam_lim hratio_lim hmin
  let r' : ℝ := min (ε₀ / 2) r; have hr'_pos : 0 < r' := lt_min (half_pos hε₀) hr
  have heach : ∀ i : Fin N, ∃ K : ℕ, ∀ k ≥ K,
      ∃ u ∈ radonSupport (μ k) ∩ Metric.ball (w₀ i) r', |σ i * (μ k) {u} - c₀ i| < r := fun i ↦ by
    let φ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ) :=
      ⟨fun w ↦ max 0 (1 - dist w (w₀ i) / r'), by fun_prop⟩
    let ψ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ) :=
      ⟨fun w ↦ max 0 (min 1 (2 - 2 * dist w (w₀ i) / ε₀)), by fun_prop⟩
    have hφ_out : ∀ w ∉ Metric.ball (w₀ i) r', φ w = 0 := fun w hw ↦
      max_eq_left (by linarith [(one_le_div hr'_pos).mpr (not_lt.mp (Metric.mem_ball.not.mp hw))])
    have hψ_in : ∀ w ∈ Metric.ball (w₀ i) (ε₀ / 2), ψ w = 1 := fun w hw ↦ by
      have h1 : 2 * dist w (w₀ i) / ε₀ < 1 :=
        (div_lt_one hε₀).mpr (by linarith [Metric.mem_ball.mp hw])
      dsimp [ψ]; rw [min_eq_left (by linarith)]; norm_num
    have hψ_out : ∀ w ∉ Metric.ball (w₀ i) ε₀, ψ w = 0 := fun w hw ↦ by
      have h1 : 2 ≤ 2 * dist w (w₀ i) / ε₀ :=
        (le_div_iff₀ hε₀).mpr (by linarith [not_lt.mp (Metric.mem_ball.not.mp hw)])
      exact max_eq_left (min_le_of_right_le (by linarith))
    have hw₀_out : ∀ j ≠ i, w₀ j ∉ Metric.ball (w₀ i) ε₀ := fun j hji hm ↦
      Set.disjoint_left.mp (hdisj j i hji) (Metric.mem_ball_self hε₀) hm
    have hμ₀_eval : ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ),
        f (w₀ i) = 1 → (∀ j ≠ i, f (w₀ j) = 0) → μ₀.toContinuousMapDual f = c₀ i * σ i :=
      fun f h1 h0 ↦ by
        rw [hμ₀, toContinuousMapDual_sum_dirac, Finset.sum_eq_single i]
        · rw [h1, mul_one]
        · exact fun j _ hji ↦ by rw [h0 j hji, mul_zero]
        · exact fun h ↦ absurd (Finset.mem_univ i) h
    have hμ₀_φ := hμ₀_eval φ (by simp [φ]) fun j hji ↦ hφ_out (w₀ j) fun hm ↦
      hw₀_out j hji (Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hε₀.le)) hm)
    have hμ₀_ψ := hμ₀_eval ψ (hψ_in (w₀ i) (Metric.mem_ball_self (half_pos hε₀)))
      fun j hji ↦ hψ_out (w₀ j) (hw₀_out j hji)
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp (weakStarTendsto_iff.mp hws φ) (c₀ i) (hc₀ i)
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp (weakStarTendsto_iff.mp hws ψ) r hr
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have hcert_k := isSoftDualCertificate_of_isSoftMinimizer (isPreAdjoint_reluNetOp x)
      (hlam_pos k) (hmin k)
    have hfin_k := finite_extremeSet_of_mem_dualFeasibleSet ((isDualSoftMaximizer_def ..).mp
      (dualSoftMaximizer_spec (isPreAdjoint_reluNetOp x) (hlam_pos k) (y₀ + ζ k))).1
    let S_k := hfin_k.toFinset.filter (· ∈ radonSupport (μ k))
    have hμk_repr := eq_sum_dirac_of_radonSupport_subset (μ k) S_k fun u hu ↦ by
      rw [Finset.mem_coe, Finset.mem_filter, hfin_k.mem_toFinset]
      exact ⟨radonSupport_subset_extendedSupport_of_isSoftDualCertificate (hlam_pos k) hcert_k hu,
        hu⟩
    obtain ⟨u, hu_Sk, hφu_ne⟩ : ∃ u ∈ S_k, φ u ≠ 0 := by
      by_contra hall; push Not at hall
      have h1 := hK₁ k ((le_max_left K₁ K₂).trans hk)
      have h0 : (μ k).toContinuousMapDual φ = 0 := by
        rw [hμk_repr, toContinuousMapDual_sum_dirac]
        exact Finset.sum_eq_zero fun u hu ↦ by rw [hall u hu, mul_zero]
      rw [h0, hμ₀_φ, Real.dist_eq, zero_sub, abs_neg, abs_mul, abs_of_pos (hc₀ i),
        abs_of_sign (hσ i), mul_one] at h1
      exact lt_irrefl _ h1
    have hu_in : u ∈ Metric.ball (w₀ i) r' := by_contra fun hn ↦ hφu_ne (hφ_out u hn)
    have hψ_val : (μ k).toContinuousMapDual ψ = (μ k) {u} := by
      conv_lhs => rw [hμk_repr]
      rw [toContinuousMapDual_sum_dirac, Finset.sum_eq_single u]
      · rw [hψ_in u (Metric.ball_subset_ball (min_le_left _ _) hu_in), mul_one]
      · exact fun v hv_Sk hvu ↦ by rw [hψ_out v fun hv_ball ↦ hvu <|
          hsubsing (lam k) (ζ k) (noiseRegime_mono le_rfl (min_le_left _ _) (hreg k)) i
            ⟨hfin_k.mem_toFinset.mp (Finset.mem_filter.mp hv_Sk).1, hv_ball⟩
            ⟨hfin_k.mem_toFinset.mp (Finset.mem_filter.mp hu_Sk).1,
              Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hε₀.le)) hu_in⟩,
          mul_zero]
      · exact fun h ↦ absurd hu_Sk h
    have hψ_close := hK₂ k ((le_max_right K₁ K₂).trans hk)
    rw [hψ_val, hμ₀_ψ, Real.dist_eq] at hψ_close
    refine ⟨u, ⟨(Finset.mem_filter.mp hu_Sk).2, hu_in⟩, ?_⟩
    have hmul : |σ i * (μ k) {u} - c₀ i| = |(μ k) {u} - c₀ i * σ i| := by
      rcases hσ i with h | h <;> rw [h]
      · simp
      · rw [← abs_neg]; congr 1; ring
    linarith
  choose K_of hK_of using heach
  obtain ⟨u, hu, hlt⟩ := hK_of (idx (Finset.univ.sup K_of)) (Finset.univ.sup K_of)
    (Finset.le_sup (Finset.mem_univ _))
  linarith [hbad (Finset.univ.sup K_of) u hu]

/-- **Proposition `unique_loc` (Sparse stability and unique atom locations)**: under `(LC)`,
`(ND)`, and linear independence of `{K δ_{w₀^i}}_{i=1}^N`, there exist `α > 0`, `λ₀ > 0`, and
`ε₀ > 0` such that the balls `B_{ε₀}(w₀^i)` are pairwise disjoint, for every `(λ, ζ) ∈ N_{α, λ₀}`
the dual certificate `K_* p_{λ,ζ}` attains `σ^i` at a unique atom `w_{λ,ζ}^i ∈ B_{ε₀}(w₀^i)` for
each `i`, every soft minimizer `μ_{λ,ζ}` of `P_λ(y₀ + ζ)` has support `{w_{λ,ζ}^i}_{i=1}^N` and a
unique representation `μ_{λ,ζ} = ∑ i, c_{λ,ζ}^i σ^i δ_{w_{λ,ζ}^i}` with `c_{λ,ζ}^i > 0`, and
`(w_{λ,ζ}^i, c_{λ,ζ}^i) → (w₀^i, c₀^i)` uniformly as `λ → 0⁺` within `N_{α, λ₀}`. -/
theorem sparse_stability_unique_locations {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {w₀ : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {c₀ σ : Fin N → ℝ} (hc₀ : ∀ i, 0 < c₀ i) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    {μ₀ : RadonSignedMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hμ₀ : μ₀ = ∑ i : Fin N, (c₀ i * σ i) • RadonSignedMeasure.dirac (w₀ i))
    {y₀ p₀ : EuclideanSpace ℝ (Fin n)}
    (hp₀ : IsMinimalNormDualSolution (reluNetPreAdjoint x) y₀ p₀)
    (hcert : IsHardDualCertificate (reluNetOp x) (reluNetPreAdjoint x) y₀ μ₀ p₀)
    (hind : LinearIndependent ℝ (fun i : Fin N ↦ reluNetOp x (RadonSignedMeasure.dirac (w₀ i))))
    (hlc : SatisfiesLC x p₀ w₀) (hnd : SatisfiesND x p₀ w₀) :
    ∃ α > 0, ∃ lam₀ > 0, ∃ ε₀ > 0,
      (∀ i j : Fin N, i ≠ j → Disjoint (Metric.ball (w₀ i) ε₀) (Metric.ball (w₀ j) ε₀)) ∧
      (∀ (lam : ℝ) (ζ : EuclideanSpace ℝ (Fin n)), (lam, ζ) ∈ noiseRegime n α lam₀ →
        let p := dualSoftMaximizer (isPreAdjoint_reluNetOp x) lam (y₀ + ζ)
        ∃ w : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∀ i, w i ∈ Metric.ball (w₀ i) ε₀ ∧ reluNetPreAdjoint x p (w i) = σ i) ∧
          (∀ w' : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (∀ i, w' i ∈ Metric.ball (w₀ i) ε₀ ∧ reluNetPreAdjoint x p (w' i) = σ i) → w' = w) ∧
          ∀ μ : RadonSignedMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
            IsSoftMinimizer (reluNetOp x) lam (y₀ + ζ) μ →
            radonSupport μ = Set.range w ∧
            ∃ c : Fin N → ℝ, (∀ i, 0 < c i) ∧
              μ = ∑ i : Fin N, (c i * σ i) • RadonSignedMeasure.dirac (w i) ∧
              ∀ (w' : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (c' : Fin N → ℝ),
                (∀ i, 0 < c' i) → (∀ i, w' i ∈ Metric.ball (w₀ i) ε₀) →
                μ = ∑ i : Fin N, (c' i * σ i) • RadonSignedMeasure.dirac (w' i) →
                w' = w ∧ c' = c) ∧
      (∀ ε > 0, ∃ δ > 0,
        ∀ (lam : ℝ) (ζ : EuclideanSpace ℝ (Fin n)),
          (lam, ζ) ∈ noiseRegime n α lam₀ → lam < δ →
          ∀ (μ : RadonSignedMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
            (w : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (c : Fin N → ℝ),
            IsSoftMinimizer (reluNetOp x) lam (y₀ + ζ) μ →
            (∀ i, 0 < c i) → (∀ i, w i ∈ Metric.ball (w₀ i) ε₀) →
            μ = ∑ i : Fin N, (c i * σ i) • RadonSignedMeasure.dirac (w i) →
            ∀ i : Fin N, ‖(w i).1 - (w₀ i).1‖ < ε ∧ |c i - c₀ i| < ε) := by
  classical
  have hinj₀ : Function.Injective w₀ := fun i j hij ↦
    hind.injective (congrArg (fun u ↦ reluNetOp x (RadonSignedMeasure.dirac u)) hij)
  have huniq₀ := uniqueness_hard_minimizer hμ₀ hcert hind hlc
  have hη₀ := apply_eq_sign_of_sum_dirac hinj₀ hc₀ hσ
    ((isHardDualCertificate_def ..).mp hcert).2 hμ₀
  obtain ⟨α₁, hα₁_pos, lam₁, hlam₁_pos, ε₀, hε₀_pos, hdisj, hstep1⟩ :=
    at_most_one_extreme_near hσ hp₀ hinj₀ hη₀ hlc hnd
  have hsubsing := fun lam ζ hreg ↦ (hstep1 lam ζ hreg).2.2
  obtain ⟨r₀, hr₀_pos, hr₀_le⟩ :=
    exists_pos_forall_le (fun i : Fin N ↦ c₀ i / 2) (fun i ↦ half_pos (hc₀ i))
  obtain ⟨lam₀, hlam₀_pos, hlam₀_le, hpos_mass⟩ :=
    uniform_atom_approx_of_noiseRegime hc₀ hσ hμ₀ huniq₀ hlam₁_pos hε₀_pos hdisj hsubsing hr₀_pos
  have hball_inj : ∀ w : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (∀ i, w i ∈ Metric.ball (w₀ i) ε₀) → Function.Injective w := fun w hw i j hij ↦
    by_contra fun hne ↦ Set.disjoint_left.mp (hdisj i j hne) (hw i) (hij ▸ hw j)
  have hsubB : ∀ {r : ℝ} {i u}, u ∈ Metric.ball (w₀ i) (min (ε₀ / 2) r) →
      u ∈ Metric.ball (w₀ i) ε₀ := fun h ↦
    Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hε₀_pos.le)) h
  refine ⟨α₁, hα₁_pos, lam₀, hlam₀_pos, ε₀, hε₀_pos, hdisj, fun lam ζ hreg ↦ ?_, fun ε hε ↦ ?_⟩
  · dsimp only; set p := dualSoftMaximizer (isPreAdjoint_reluNetOp x) lam (y₀ + ζ)
    have hlam_pos : 0 < lam := (mem_noiseRegime_iff.mp hreg).1
    obtain ⟨hsupp_balls, hsign_eq, hsub_i⟩ := hstep1 lam ζ (noiseRegime_mono le_rfl hlam₀_le hreg)
    obtain ⟨μ_ex, hμ_ex⟩ :=
      exists_isSoftMinimizer (isWeakStarToStrongContinuous_reluNetOp x) hlam_pos (y₀ + ζ)
    have hcert_ex := isSoftDualCertificate_of_isSoftMinimizer (isPreAdjoint_reluNetOp x)
      hlam_pos hμ_ex
    have hex_w : ∀ i, ∃ u, u ∈ Metric.ball (w₀ i) ε₀ ∧ reluNetPreAdjoint x p u = σ i := fun i ↦ by
      obtain ⟨u, ⟨hu_s, hu_b⟩, _⟩ := hpos_mass lam ζ hreg μ_ex hμ_ex i
      have hu_e := radonSupport_subset_extendedSupport_of_isSoftDualCertificate hlam_pos
        hcert_ex hu_s
      exact ⟨u, hsubB hu_b, hsign_eq i u ⟨hu_e, hsubB hu_b⟩⟩
    choose w hw using hex_w
    have hw_ext : ∀ i, w i ∈ extremeSet x p := fun i ↦
      mem_extremeSet_iff.mpr ((hw i).2 ▸ abs_of_sign (hσ i))
    have hw_uniq : ∀ w' : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∀ i, w' i ∈ Metric.ball (w₀ i) ε₀ ∧ reluNetPreAdjoint x p (w' i) = σ i) → w' = w :=
      fun w' hw' ↦ funext fun i ↦ hsub_i i
        ⟨mem_extremeSet_iff.mpr ((hw' i).2 ▸ abs_of_sign (hσ i)), (hw' i).1⟩ ⟨hw_ext i, (hw i).1⟩
    refine ⟨w, hw, hw_uniq, fun μ hμ ↦ ?_⟩
    have hcert_μ := isSoftDualCertificate_of_isSoftMinimizer (isPreAdjoint_reluNetOp x) hlam_pos hμ
    have hsupp_ext := radonSupport_subset_extendedSupport_of_isSoftDualCertificate hlam_pos hcert_μ
    have hsupp_sub : radonSupport μ ⊆ Set.range w := fun u hu ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsupp_balls μ hμ hu)
      exact ⟨i, (hsub_i i ⟨hsupp_ext hu, hi⟩ ⟨hw_ext i, (hw i).1⟩).symm⟩
    have hw_in : ∀ i, w i ∈ radonSupport μ ∧ |σ i * μ {w i} - c₀ i| < r₀ := fun i ↦ by
      obtain ⟨u, ⟨hu_s, hu_b⟩, hc⟩ := hpos_mass lam ζ hreg μ hμ i
      exact (hsub_i i ⟨hsupp_ext hu_s, hsubB hu_b⟩ ⟨hw_ext i, (hw i).1⟩) ▸ ⟨hu_s, hc⟩
    have hinj_w := hball_inj w (fun i ↦ (hw i).1)
    let c : Fin N → ℝ := fun i ↦ σ i * μ {w i}
    have hμ_eq : μ = ∑ i : Fin N, (c i * σ i) • RadonSignedMeasure.dirac (w i) := by
      conv_lhs =>
        rw [eq_sum_dirac_of_radonSupport_subset μ (Finset.univ.image w)
              (by simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hsupp_sub),
          Finset.sum_image (fun i _ j _ hij ↦ hinj_w hij)]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg (· • _)
        (by dsimp [c]; rcases hσ i with h | h <;> rw [h] <;> ring)
    refine ⟨Set.Subset.antisymm hsupp_sub (Set.range_subset_iff.mpr fun i ↦ (hw_in i).1),
      c, fun i ↦ by linarith [(abs_lt.mp (hw_in i).2).1, hr₀_le i], hμ_eq,
      fun w' c' hc' hw' hμ' ↦ ?_⟩
    have hw'_eq : w' = w := hw_uniq w' fun i ↦ ⟨hw' i, apply_eq_sign_of_sum_dirac (hball_inj w' hw')
      hc' hσ ((isSoftDualCertificate_def ..).mp hcert_μ).2 hμ' i⟩
    refine ⟨hw'_eq, funext fun i ↦ ?_⟩
    rw [hw'_eq] at hμ'
    exact eq_mul_of_sign (hσ i) (hμ' ▸ sum_dirac_apply_singleton Finset.univ
      (fun j ↦ c' j * σ j) w hinj_w.injOn (Finset.mem_univ i))
  · obtain ⟨δ, hδ_pos, hδ_le, happrox⟩ :=
      uniform_atom_approx_of_noiseRegime hc₀ hσ hμ₀ huniq₀ hlam₁_pos hε₀_pos hdisj hsubsing hε
    refine ⟨δ, hδ_pos, fun lam ζ hreg hlam_lt μ w c hμ hc hw hμ_eq i ↦ ?_⟩
    have hlam_pos : 0 < lam := (mem_noiseRegime_iff.mp hreg).1
    have hreg_δ : (lam, ζ) ∈ noiseRegime n α₁ δ :=
      ⟨hlam_pos, hlam_lt.le, (mem_noiseRegime_iff.mp hreg).2.2⟩
    obtain ⟨u, ⟨hu_s, hu_b⟩, hclose⟩ := happrox lam ζ hreg_δ μ hμ i
    have hcert_μ := isSoftDualCertificate_of_isSoftMinimizer (isPreAdjoint_reluNetOp x) hlam_pos hμ
    have hinj_w := hball_inj w hw
    have hw_ext := mem_extremeSet_iff.mpr <|
      apply_eq_sign_of_sum_dirac hinj_w hc hσ ((isSoftDualCertificate_def ..).mp hcert_μ).2
        hμ_eq i ▸ abs_of_sign (hσ i)
    have hu_eq : u = w i := hsubsing lam ζ (noiseRegime_mono le_rfl hδ_le hreg_δ) i
      ⟨radonSupport_subset_extendedSupport_of_isSoftDualCertificate hlam_pos hcert_μ hu_s,
        hsubB hu_b⟩ ⟨hw_ext, hw i⟩
    have hci_eq : c i = σ i * μ {w i} := eq_mul_of_sign (hσ i) (hμ_eq ▸
      sum_dirac_apply_singleton Finset.univ (fun j ↦ c j * σ j) w hinj_w.injOn (Finset.mem_univ i))
    exact ⟨by rw [← dist_eq_norm, ← Subtype.dist_eq, ← hu_eq]
              exact (Metric.mem_ball.mp hu_b).trans_le (min_le_right _ _),
      hci_eq ▸ hu_eq ▸ hclose⟩

end SparseStability

end Papers.arxiv_2603_17785
