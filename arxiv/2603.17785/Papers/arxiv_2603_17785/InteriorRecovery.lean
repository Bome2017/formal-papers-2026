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

public import Papers.arxiv_2603_17785.SparseStability
public import Papers.arxiv_2603_17785.SphereCalculus

/-!
# Interior Recovery Theorem and Non-Vacuity Witnesses

Formalizes Theorem `thm:int_rec` (Interior Recovery: uniqueness of the regularized minimizer
`μ_{λ,ζ}` and quantitative `O(λ)` Lipschitz convergence rates for both atom weights and atom
locations on the admissible noise regime `N_{α, λ₀}`) from Section 4.1 of *A Dual Certificate
Approach to Sparsity in Infinite-Width Shallow Neural Networks* (`arXiv:2603.17785`), together with
concrete intended-domain non-vacuity witnesses for both the interior recovery theorem and the
boundary sparse-stability proposition (`unique_loc` with nontrivial boundary `(ND)`).

## Main declarations

- **Interior recovery (`thm:int_rec`)**: `interior_recovery`, `interior_recovery_of_finrank`.
- **Concrete intended-domain non-vacuity witnesses**:
  - `interiorWitnessX`, `interiorWitnessW`, `interiorWitnessP`, `interiorWitnessMu`,
    `interior_recovery_nonvacuity_witness` (2D interior-atom instance jointly satisfying every
    hypothesis of `interior_recovery`, including full rank of `stackedEvalMap`).
  - `boundary_sparse_stability_nonvacuity_witness` (2D two-atom boundary instance on
    `counterexampleX`/`counterexampleW`/`counterexampleP` where both atoms lie on distinct
    hyperplanes and boundary non-degeneracy `(ND)` holds nontrivially across all 3 compatible
    strata at each atom).

## Source correspondence

Source: `main.tex` (`arXiv:2603.17785`, Section 4.1).

- Theorem `thm:int_rec` — `interior_recovery`, `interior_recovery_of_finrank`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2603_17785

section InteriorRecovery

variable {d n N : ℕ}

private lemma exists_pos_forall_le_fin {m : ℕ} (f : Fin m → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ r > 0, ∀ i, r ≤ f i := by
  by_cases hm : m = 0
  · subst hm; exact ⟨1, zero_lt_one, fun i ↦ Fin.elim0 i⟩
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.inf' hne f, ?_, fun i ↦ Finset.inf'_le f (Finset.mem_univ i)⟩
    exact (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hf i

private lemma disjoint_dualRegion_of_ne {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {π₁ π₂ : Fin n → Bool} (hne : π₁ ≠ π₂) :
    Disjoint (dualRegion x π₁) (dualRegion x π₂) := by
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  have hex : ∃ j : Fin n, π₁ j ≠ π₂ j := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨j, hj⟩ := hex
  have h1 := Set.mem_iInter.mp (dualRegion_def x π₁ ▸ hw₁) j
  have h2 := Set.mem_iInter.mp (dualRegion_def x π₂ ▸ hw₂) j
  rw [openHalfSpace_def] at h1 h2
  cases hπ₁ : π₁ j <;> cases hπ₂ : π₂ j <;> simp only [hπ₁, hπ₂] at hj h1 h2
  · exact hj rfl
  · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at h1 h2; linarith
  · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at h1 h2; linarith
  · exact hj rfl

private lemma abs_apply_le_totalVariation_toReal {K : Type*} [MeasurableSpace K]
    (μ : RadonSignedMeasure K) {s : Set K} (hs : MeasurableSet s) :
    |μ s| ≤ (μ.toSignedMeasure.totalVariation s).toReal := by
  have hsplit : μ s =
      μ.toSignedMeasure.toJordanDecomposition.posPart.real s -
        μ.toSignedMeasure.toJordanDecomposition.negPart.real s := by
    conv_lhs =>
      rw [← RadonSignedMeasure.coe_toSignedMeasure,
        ← μ.toSignedMeasure.toSignedMeasure_toJordanDecomposition]
    change (μ.toSignedMeasure.toJordanDecomposition.posPart.toSignedMeasure -
      μ.toSignedMeasure.toJordanDecomposition.negPart.toSignedMeasure) s = _
    rw [sub_apply, Measure.toSignedMeasure_apply_measurable hs,
      Measure.toSignedMeasure_apply_measurable hs]
  have htv : (μ.toSignedMeasure.totalVariation s).toReal =
      μ.toSignedMeasure.toJordanDecomposition.posPart.real s +
        μ.toSignedMeasure.toJordanDecomposition.negPart.real s := by
    rw [totalVariation_eq_add_parts, ← measureReal_def, measureReal_add_apply]
  rw [hsplit, htv]
  have hp := measureReal_nonneg (μ := μ.toSignedMeasure.toJordanDecomposition.posPart) (s := s)
  have hn := measureReal_nonneg (μ := μ.toSignedMeasure.toJordanDecomposition.negPart) (s := s)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma radonSupport_sum_dirac_eq_range
    {w : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {a : Fin N → ℝ} (hinj : Function.Injective w) (ha : ∀ i, a i ≠ 0) :
    radonSupport (∑ i : Fin N, a i • RadonSignedMeasure.dirac (w i)) = Set.range w := by
  set μ := ∑ i : Fin N, a i • RadonSignedMeasure.dirac (w i)
  have hsub : radonSupport μ ⊆ Set.range w := by
    intro u hu
    by_contra hu_not
    have hclosed : IsClosed (Set.range w) := (Set.finite_range w).isClosed
    have hpos : 0 < μ.toSignedMeasure.totalVariation (Set.range w)ᶜ :=
      (Measure.mem_support_iff_forall u).mp (radonSupport_def μ ▸ hu) _
        (hclosed.isOpen_compl.mem_nhds hu_not)
    have hnorm : ‖μ‖ = ∑ i : Fin N, |a i| :=
      norm_sum_dirac_of_injOn Finset.univ a w hinj.injOn
    have htot : (μ.toSignedMeasure.totalVariation Set.univ).toReal = ∑ i : Fin N, |a i| := by
      rw [← hnorm, RadonSignedMeasure.norm_def, SignedMeasure.radonNorm_def, measureReal_def]
    have hrange_eq : Set.range w = ⋃ i ∈ (Finset.univ : Finset (Fin N)), {w i} := by
      ext z; simp
    have hge : ∑ i : Fin N, |a i| ≤ (μ.toSignedMeasure.totalVariation (Set.range w)).toReal := by
      rw [hrange_eq, measure_biUnion_finset
        (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr (fun h ↦ hij (hinj h)))
        (fun i _ ↦ measurableSet_singleton (w i)),
        ENNReal.toReal_sum (fun i _ ↦ measure_ne_top _ _)]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hval := sum_dirac_apply_singleton Finset.univ a w hinj.injOn (Finset.mem_univ i)
      have hle := abs_apply_le_totalVariation_toReal μ (measurableSet_singleton (w i))
      rwa [show μ {w i} = a i from hval] at hle
    have hsplit := measure_add_measure_compl (μ := μ.toSignedMeasure.totalVariation)
      hclosed.measurableSet
    have hfin1 : μ.toSignedMeasure.totalVariation (Set.range w) ≠ ⊤ := measure_ne_top _ _
    have hfin2 : μ.toSignedMeasure.totalVariation (Set.range w)ᶜ ≠ ⊤ := measure_ne_top _ _
    have hreal : (μ.toSignedMeasure.totalVariation (Set.range w)).toReal +
        (μ.toSignedMeasure.totalVariation (Set.range w)ᶜ).toReal = ∑ i : Fin N, |a i| := by
      rw [← ENNReal.toReal_add hfin1 hfin2, hsplit, htot]
    have hzero_real : (μ.toSignedMeasure.totalVariation (Set.range w)ᶜ).toReal = 0 :=
      le_antisymm (by linarith) ENNReal.toReal_nonneg
    exact hpos.ne' (((ENNReal.toReal_eq_zero_iff _).mp hzero_real).resolve_right hfin2)
  refine Set.Subset.antisymm hsub (Set.range_subset_iff.mpr fun i ↦ ?_)
  rw [radonSupport_def, Measure.mem_support_iff_forall]
  intro U hU
  have hle := abs_apply_le_totalVariation_toReal μ (measurableSet_singleton (w i))
  rw [show μ {w i} = a i from sum_dirac_apply_singleton Finset.univ a w hinj.injOn
    (Finset.mem_univ i)] at hle
  have hpos_single : 0 < μ.toSignedMeasure.totalVariation {w i} := by
    by_contra h0; push Not at h0
    have h0' := nonpos_iff_eq_zero.mp h0
    rw [h0', ENNReal.toReal_zero] at hle
    exact ha i (abs_nonpos_iff.mp hle)
  exact hpos_single.trans_le
    (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)))

/-- **Theorem `thm:int_rec` (Interior Recovery)**: if `μ₀ = ∑ i, c₀^i σ^i δ_{w₀^i}` has all atoms
in the interior of open dual regions `R_{π^i} ∩ 𝕊^{d-1}`, satisfies `(LC)`, linear independence of
`{K δ_{w₀^i}}`, and the full-rank Jacobian condition `Function.Surjective (stackedEvalMap x w₀)`
(`eq:fullrank`), then there exist `α > 0`, `λ₀ > 0`, and `C > 0` such that for every
`(λ, ζ) ∈ N_{α, λ₀}`, problem `P_λ(y₀ + ζ)` admits a **unique** minimizer `μ_{λ,ζ}`, which has a
unique sparse representation `μ_{λ,ζ} = ∑ i, c_{λ,ζ}^i σ^i δ_{w_{λ,ζ}^i}` with
`w_{λ,ζ}^i ∈ R_{π^i} ∩ 𝕊^{d-1}`, `η_{λ,ζ}(w_{λ,ζ}^i) = σ^i`, `c_{λ,ζ}^i > 0`, and Lipschitz
convergence rates `|c_{λ,ζ}^i - c₀^i| ≤ C λ` and `‖w_{λ,ζ}^i - w₀^i‖ ≤ C λ`. -/
theorem interior_recovery {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {w₀ : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {π : Fin N → Fin n → Bool} (hw₀ : ∀ i, (w₀ i).1 ∈ dualRegion x (π i))
    {c₀ σ : Fin N → ℝ} (hc₀ : ∀ i, 0 < c₀ i) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    {μ₀ : RadonSignedMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hμ₀ : μ₀ = ∑ i : Fin N, (c₀ i * σ i) • RadonSignedMeasure.dirac (w₀ i))
    {y₀ p₀ : EuclideanSpace ℝ (Fin n)}
    (hp₀ : IsMinimalNormDualSolution (reluNetPreAdjoint x) y₀ p₀)
    (hcert : IsHardDualCertificate (reluNetOp x) (reluNetPreAdjoint x) y₀ μ₀ p₀)
    (hind : LinearIndependent ℝ (fun i : Fin N ↦ reluNetOp x (RadonSignedMeasure.dirac (w₀ i))))
    (hlc : SatisfiesLC x p₀ w₀)
    (hfull : Function.Surjective (stackedEvalMap x w₀)) :
    ∃ α > 0, ∃ lam₀ > 0, ∃ C > 0,
      ∀ (lam : ℝ) (ζ : EuclideanSpace ℝ (Fin n)), (lam, ζ) ∈ noiseRegime n α lam₀ →
        let p := dualSoftMaximizer (isPreAdjoint_reluNetOp x) lam (y₀ + ζ)
        ∃ μ : RadonSignedMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
          (∀ ν, IsSoftMinimizer (reluNetOp x) lam (y₀ + ζ) ν ↔ ν = μ) ∧
          ∃ (w : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (c : Fin N → ℝ),
            (∀ i, (w i).1 ∈ dualRegion x (π i) ∧ reluNetPreAdjoint x p (w i) = σ i ∧ 0 < c i) ∧
            μ = ∑ i : Fin N, (c i * σ i) • RadonSignedMeasure.dirac (w i) ∧
            (∀ (w' : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (c' : Fin N → ℝ),
              (∀ i, (w' i).1 ∈ dualRegion x (π i) ∧ 0 < c' i) →
              μ = ∑ i : Fin N, (c' i * σ i) • RadonSignedMeasure.dirac (w' i) →
              w' = w ∧ c' = c) ∧
            (∀ i : Fin N, |c i - c₀ i| ≤ C * lam ∧ ‖(w i).1 - (w₀ i).1‖ ≤ C * lam) := by
  have hnd : SatisfiesND x p₀ w₀ := satisfiesND_of_interior fun i ↦ ⟨π i, hw₀ i⟩
  obtain ⟨α₁, hα₁_pos, lam₁, hlam₁_pos, ε₀, hε₀_pos, _, hstab, hconv⟩ :=
    sparse_stability_unique_locations hc₀ hσ hμ₀ hp₀ hcert hind hlc hnd
  obtain ⟨r_ift, s_ift, C_ift, g, hr_pos, hs_pos, hC_pos, hift⟩ :=
    interior_ift_uniqueness_and_lipschitz hw₀ hc₀ hσ hfull
  have hr_open_ex : ∀ i : Fin N, ∃ ρ > 0, Metric.ball (w₀ i).1 ρ ⊆ dualRegion x (π i) :=
    fun i ↦ Metric.isOpen_iff.mp (isOpen_dualRegion x (π i)) (w₀ i).1 (hw₀ i)
  choose ρ_reg hρ_pos hρ_sub using hr_open_ex
  obtain ⟨ρ_min, hρ_min_pos, hρ_min_le⟩ := exists_pos_forall_le_fin ρ_reg hρ_pos
  set ε₁ : ℝ := min r_ift ρ_min
  have hε₁_pos : 0 < ε₁ := lt_min hr_pos hρ_min_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hconv ε₁ hε₁_pos
  have hπ_inj : Function.Injective π := by
    intro i j hij
    by_contra hne
    have hp₀_feas : p₀ ∈ dualFeasibleSet (reluNetPreAdjoint x) :=
      ((isDualHardMaximizer_def (reluNetPreAdjoint x) y₀ p₀).mp
        ((isMinimalNormDualSolution_def (reluNetPreAdjoint x) y₀ p₀).mp hp₀).1).1
    have hinj₀ : Function.Injective w₀ := fun a b hab ↦
      hind.injective (congrArg (fun u ↦ reluNetOp x (RadonSignedMeasure.dirac u)) hab)
    have hsub₀ := ((isHardDualCertificate_def (reluNetOp x) (reluNetPreAdjoint x)
      y₀ μ₀ p₀).mp hcert).2
    have hη_abs : ∀ k, |reluNetPreAdjoint x p₀ (w₀ k)| = 1 := fun k ↦ by
      have hk := (mem_tvSubdiff_sum_dirac_iff hinj₀ hc₀ hσ).mp (hμ₀ ▸ hsub₀)
      rw [hk.2 k]; rcases hσ k with h | h <;> simp [h]
    have hwi : (w₀ i).1 ∈ dualStratum x Finset.univ (π i) := (dualStratum_univ x (π i)).symm ▸ hw₀ i
    have hwj : (w₀ j).1 ∈ dualStratum x Finset.univ (π i) :=
      (dualStratum_univ x (π i)).symm ▸ (hij ▸ hw₀ j)
    have hlt := (unique_extreme_in_dualStratum hp₀_feas hwi (hη_abs i)).2.2.2 (w₀ j)
      (subset_closure hwj) (fun h ↦ hne (hinj₀ h.symm))
    linarith [hη_abs j]
  have hy₀_eq : y₀ = reluNetOp x (∑ i : Fin N, (c₀ i * σ i) • RadonSignedMeasure.dirac (w₀ i)) := by
    rw [← hμ₀, ((isHardDualCertificate_def (reluNetOp x) (reluNetPreAdjoint x)
      y₀ μ₀ p₀).mp hcert).1]
  set lam₀ : ℝ := min (min lam₁ (δ₁ / 2)) (min (s_ift / 2) (s_ift / (2 * α₁)))
  have hlam₀_pos : 0 < lam₀ := lt_min (lt_min hlam₁_pos (half_pos hδ₁_pos))
    (lt_min (half_pos hs_pos) (div_pos hs_pos (by positivity)))
  refine ⟨α₁, hα₁_pos, lam₀, hlam₀_pos, C_ift * (1 + α₁), by positivity, fun lam ζ hreg ↦ ?_⟩
  dsimp only
  set p := dualSoftMaximizer (isPreAdjoint_reluNetOp x) lam (y₀ + ζ)
  have hreg_mem := mem_noiseRegime_iff.mp hreg
  have hlam_pos : 0 < lam := hreg_mem.1
  have hlam_lt_δ₁ : lam < δ₁ := (hreg_mem.2.1.trans
    ((min_le_left _ _).trans (min_le_right _ _))).trans_lt (half_lt_self hδ₁_pos)
  have hlam_lt_s : |lam| < s_ift := by
    rw [abs_of_pos hlam_pos]
    exact (hreg_mem.2.1.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt
      (half_lt_self hs_pos)
  have hζ_lt_s : ‖ζ‖ < s_ift := by
    have h1 : lam ≤ s_ift / (2 * α₁) :=
      hreg_mem.2.1.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : α₁ * lam ≤ s_ift / 2 := by
      have := mul_le_mul_of_nonneg_left h1 hα₁_pos.le
      have heq : α₁ * (s_ift / (2 * α₁)) = s_ift / 2 := by field_simp [hα₁_pos.ne']
      linarith
    linarith [hreg_mem.2.2, half_lt_self hs_pos]
  have hreg₁ : (lam, ζ) ∈ noiseRegime n α₁ lam₁ := noiseRegime_mono le_rfl
    ((min_le_left _ _).trans (min_le_left _ _)) hreg
  obtain ⟨w_u, hw_u, _, hstab_μ⟩ := hstab lam ζ hreg₁
  have hp_feas : p ∈ dualFeasibleSet (reluNetPreAdjoint x) :=
    ((isDualSoftMaximizer_def (reluNetPreAdjoint x) lam (y₀ + ζ) p).mp
      (dualSoftMaximizer_spec (isPreAdjoint_reluNetOp x) hlam_pos (y₀ + ζ))).1
  have hift_any : ∀ ν, IsSoftMinimizer (reluNetOp x) lam (y₀ + ζ) ν →
      ∃ c : Fin N → ℝ, (∀ i, (w_u i).1 ∈ dualRegion x (π i) ∧ 0 < c i) ∧
        ν = ∑ i : Fin N, (c i * σ i) • RadonSignedMeasure.dirac (w_u i) ∧
        c = (g (lam, ζ)).1 ∧ w_u = (g (lam, ζ)).2 ∧
        ∀ i : Fin N, |c i - c₀ i| ≤ C_ift * (1 + α₁) * lam ∧
          ‖(w_u i).1 - (w₀ i).1‖ ≤ C_ift * (1 + α₁) * lam := by
    intro ν hν
    obtain ⟨_, c, hc_pos, hν_eq, _⟩ := hstab_μ ν hν
    have hclose := hδ₁ lam ζ hreg₁ hlam_lt_δ₁ ν w_u c hν hc_pos (fun i ↦ (hw_u i).1) hν_eq
    have hw_reg : ∀ i, (w_u i).1 ∈ dualRegion x (π i) := fun i ↦
      hρ_sub i (by
        rw [Metric.mem_ball, dist_eq_norm]
        exact (hclose i).1.trans_le ((min_le_right _ _).trans (hρ_min_le i)))
    have hoc := isSoftDualCertificate_of_isSoftMinimizer (isPreAdjoint_reluNetOp x) hlam_pos hν
    have hres_eq : (-lam) • p = reluNetOp x (∑ i : Fin N,
        (c i * σ i) • RadonSignedMeasure.dirac (w_u i)) -
        (reluNetOp x (∑ i : Fin N, (c₀ i * σ i) • RadonSignedMeasure.dirac (w₀ i)) + ζ) := by
      have h1 := ((isSoftDualCertificate_def (reluNetOp x) (reluNetPreAdjoint x)
        lam (y₀ + ζ) ν p).mp hoc).1
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ lam • v) h1
      simp only [smul_neg, smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul] at h2
      rw [neg_smul, ← hν_eq, ← hy₀_eq]
      exact h2
    obtain ⟨hc_g, hw_g, hrate⟩ := hift lam ζ c w_u p hlam_lt_s hζ_lt_s
      (fun i ↦ (hclose i).2.trans_le (min_le_left _ _))
      (fun i ↦ (hclose i).1.trans_le (min_le_left _ _))
      hw_reg hp_feas hres_eq (fun i ↦ (hw_u i).2)
    refine ⟨c, fun i ↦ ⟨hw_reg i, hc_pos i⟩, hν_eq, hc_g, hw_g, fun i ↦ ?_⟩
    have hsum_le : |c i - c₀ i| + ‖(w_u i).1 - (w₀ i).1‖ ≤ C_ift * (1 + α₁) * lam := by
      have h1 := hrate i
      rw [abs_of_pos hlam_pos] at h1
      have h2 : lam + ‖ζ‖ ≤ (1 + α₁) * lam := by linarith [hreg_mem.2.2]
      have h3 := mul_le_mul_of_nonneg_left h2 hC_pos.le
      linarith
    exact ⟨by linarith [norm_nonneg ((w_u i).1 - (w₀ i).1)], by linarith [abs_nonneg (c i - c₀ i)]⟩
  obtain ⟨μ, hμ⟩ :=
    exists_isSoftMinimizer (isWeakStarToStrongContinuous_reluNetOp x) hlam_pos (y₀ + ζ)
  obtain ⟨c, hc_reg, hμ_eq, hc_g, _, hrate⟩ := hift_any μ hμ
  refine ⟨μ, fun ν ↦ ⟨fun hν ↦ ?_, fun hEq ↦ hEq ▸ hμ⟩, w_u, c,
    fun i ↦ ⟨(hc_reg i).1, (hw_u i).2, (hc_reg i).2⟩, hμ_eq, ?_, hrate⟩
  · obtain ⟨c', _, hν_eq, hc'_g, _, _⟩ := hift_any ν hν
    rw [hν_eq, hμ_eq, hc'_g, hc_g]
  · intro w' c' hw' hμ'
    have hinj_w' : Function.Injective w' := by
      intro i j hij
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_dualRegion_of_ne (fun h ↦ hne (hπ_inj h)))
        (hw' i).1 (hij ▸ (hw' j).1)
    have ha_ne : ∀ i, c' i * σ i ≠ 0 := fun i ↦
      mul_ne_zero (hw' i).2.ne' (by rcases hσ i with h | h <;> simp [h])
    have hsupp_w' : radonSupport μ = Set.range w' :=
      hμ' ▸ radonSupport_sum_dirac_eq_range hinj_w' ha_ne
    have hsupp_eq : Set.range w' = Set.range w_u := hsupp_w'.symm.trans (hstab_μ μ hμ).1
    have hw'_eq : w' = w_u := by
      funext i
      obtain ⟨j, hj⟩ : w' i ∈ Set.range w_u := hsupp_eq ▸ ⟨i, rfl⟩
      have hji : j = i := by
        by_contra hne
        exact Set.disjoint_left.mp (disjoint_dualRegion_of_ne (fun h ↦ hne (hπ_inj h)))
          (hc_reg j).1 (hj ▸ (hw' i).1)
      rw [← hj, hji]
    refine ⟨hw'_eq, funext fun i ↦ ?_⟩
    have h1 := sum_dirac_apply_singleton Finset.univ (fun j ↦ c' j * σ j) w_u
      (hw'_eq ▸ hinj_w').injOn (Finset.mem_univ i)
    have h2 := sum_dirac_apply_singleton Finset.univ (fun j ↦ c j * σ j) w_u
      (hw'_eq ▸ hinj_w').injOn (Finset.mem_univ i)
    rw [hw'_eq] at hμ'
    have heq : c' i * σ i = c i * σ i := by rw [← h1, ← hμ', hμ_eq, h2]
    rcases hσ i with h | h <;> rw [h] at heq <;> linarith

/-- **Theorem `thm:int_rec` (dimension-rank formulation)**: states the full-rank Jacobian condition
`eq:fullrank` directly as `Module.finrank ℝ (LinearMap.range (stackedEvalMap x w₀)) = N * d`. -/
theorem interior_recovery_of_finrank {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {w₀ : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {π : Fin N → Fin n → Bool} (hw₀ : ∀ i, (w₀ i).1 ∈ dualRegion x (π i))
    {c₀ σ : Fin N → ℝ} (hc₀ : ∀ i, 0 < c₀ i) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    {μ₀ : RadonSignedMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hμ₀ : μ₀ = ∑ i : Fin N, (c₀ i * σ i) • RadonSignedMeasure.dirac (w₀ i))
    {y₀ p₀ : EuclideanSpace ℝ (Fin n)}
    (hp₀ : IsMinimalNormDualSolution (reluNetPreAdjoint x) y₀ p₀)
    (hcert : IsHardDualCertificate (reluNetOp x) (reluNetPreAdjoint x) y₀ μ₀ p₀)
    (hind : LinearIndependent ℝ (fun i : Fin N ↦ reluNetOp x (RadonSignedMeasure.dirac (w₀ i))))
    (hlc : SatisfiesLC x p₀ w₀)
    (hrank : Module.finrank ℝ (LinearMap.range (stackedEvalMap x w₀)) = N * d) :
    ∃ α > 0, ∃ lam₀ > 0, ∃ C > 0,
      ∀ (lam : ℝ) (ζ : EuclideanSpace ℝ (Fin n)), (lam, ζ) ∈ noiseRegime n α lam₀ →
        let p := dualSoftMaximizer (isPreAdjoint_reluNetOp x) lam (y₀ + ζ)
        ∃ μ : RadonSignedMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
          (∀ ν, IsSoftMinimizer (reluNetOp x) lam (y₀ + ζ) ν ↔ ν = μ) ∧
          ∃ (w : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (c : Fin N → ℝ),
            (∀ i, (w i).1 ∈ dualRegion x (π i) ∧ reluNetPreAdjoint x p (w i) = σ i ∧ 0 < c i) ∧
            μ = ∑ i : Fin N, (c i * σ i) • RadonSignedMeasure.dirac (w i) ∧
            (∀ (w' : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (c' : Fin N → ℝ),
              (∀ i, (w' i).1 ∈ dualRegion x (π i) ∧ 0 < c' i) →
              μ = ∑ i : Fin N, (c' i * σ i) • RadonSignedMeasure.dirac (w' i) →
              w' = w ∧ c' = c) ∧
            (∀ i : Fin N, |c i - c₀ i| ≤ C * lam ∧ ‖(w i).1 - (w₀ i).1‖ ≤ C * lam) :=
  interior_recovery hw₀ hc₀ hσ hμ₀ hp₀ hcert hind hlc
    ((surjective_stackedEvalMap_iff_finrank_range x w₀).mpr hrank)

end InteriorRecovery

section NonVacuityWitnesses

/-- Orthonormal 2D inputs `x⁰ = (1, 0)`, `x¹ = (0, 1)` for the interior recovery witness. -/
def interiorWitnessX : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(0 : ℝ), 1]]

/-- Single interior unit weight `w₀⁰ = (1/√2, 1/√2) ∈ R_{(1, 1)} ∩ 𝕊¹`. -/
def interiorWitnessW : Fin 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  fun _ ↦ ⟨WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    simp [Fin.sum_univ_two, Real.sq_sqrt h2]
    norm_num⟩

/-- Minimal-norm dual solution `p₀ = (1/√2, 1/√2)` for the interior recovery witness. -/
def interiorWitnessP : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹]

/-- Ground-truth sparse measure `μ₀ = δ_{w₀⁰}` for the interior recovery witness. -/
def interiorWitnessMu : RadonSignedMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  RadonSignedMeasure.dirac (interiorWitnessW 0)

/-- **Intended-domain non-vacuity witness for Theorem `thm:int_rec` (`interior_recovery`)**:
all hypotheses of `interior_recovery` (interior membership, `(LC)`, linear independence of
`{K δ_{w₀^i}}`, minimal-norm dual certificate, and full rank `N * d = 2` of `[K(w₀); K'(w₀)]`) are
jointly satisfied on the non-degenerate 2D ReLU network `(interiorWitnessX, interiorWitnessW,
interiorWitnessP, interiorWitnessMu)`. -/
theorem interior_recovery_nonvacuity_witness :
    let π : Fin 1 → Fin 2 → Bool := fun _ _ ↦ true
    let c₀ : Fin 1 → ℝ := fun _ ↦ 1
    let σ : Fin 1 → ℝ := fun _ ↦ 1
    let y₀ := reluNetOp interiorWitnessX interiorWitnessMu
    (∀ i, (interiorWitnessW i).1 ∈ dualRegion interiorWitnessX (π i)) ∧
      interiorWitnessMu =
        ∑ i : Fin 1, (c₀ i * σ i) • RadonSignedMeasure.dirac (interiorWitnessW i) ∧
      IsMinimalNormDualSolution (reluNetPreAdjoint interiorWitnessX) y₀ interiorWitnessP ∧
      IsHardDualCertificate (reluNetOp interiorWitnessX) (reluNetPreAdjoint interiorWitnessX)
        y₀ interiorWitnessMu interiorWitnessP ∧
      LinearIndependent ℝ (fun i : Fin 1 ↦
        reluNetOp interiorWitnessX (RadonSignedMeasure.dirac (interiorWitnessW i))) ∧
      SatisfiesLC interiorWitnessX interiorWitnessP interiorWitnessW ∧
      Module.finrank ℝ
        (LinearMap.range (stackedEvalMap interiorWitnessX interiorWitnessW)) = 2 := by
  intro π c₀ σ y₀
  have hμ₀_eq : interiorWitnessMu =
      ∑ i : Fin 1, (c₀ i * σ i) • RadonSignedMeasure.dirac (interiorWitnessW i) := by
    simp [interiorWitnessMu, c₀, σ]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv_sq : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, hsq2]; norm_num
  have hinner_x0 (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, interiorWitnessX 0⟫ = v.ofLp 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, interiorWitnessX]
  have hinner_x1 (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, interiorWitnessX 1⟫ = v.ofLp 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, interiorWitnessX]
  have hw₀_reg : ∀ i, (interiorWitnessW i).1 ∈ dualRegion interiorWitnessX (π i) := by
    intro i; fin_cases i
    rw [dualRegion_def]; refine Set.mem_iInter.mpr fun j ↦ ?_
    fin_cases j <;> simp [openHalfSpace_def, π, hinner_x0, hinner_x1, interiorWitnessW, hs2]
  have hη_val (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
      reluNetPreAdjoint interiorWitnessX interiorWitnessP w =
        (Real.sqrt 2)⁻¹ * (Real.relu (w.1.ofLp 0) + Real.relu (w.1.ofLp 1)) := by
    rw [reluNetPreAdjoint_apply, Fin.sum_univ_two]
    simp [interiorWitnessP, hinner_x0, hinner_x1, mul_add]
  have hη_w0 : reluNetPreAdjoint interiorWitnessX interiorWitnessP (interiorWitnessW 0) = 1 := by
    rw [hη_val]
    have h0 : (interiorWitnessW 0).1.ofLp 0 = (Real.sqrt 2)⁻¹ := rfl
    have h1 : (interiorWitnessW 0).1.ofLp 1 = (Real.sqrt 2)⁻¹ := rfl
    rw [h0, h1, Real.relu_of_nonneg (inv_nonneg.mpr hs2.le)]
    field_simp [hs2.ne']; nlinarith [hsq2]
  have hη_le (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
      |reluNetPreAdjoint interiorWitnessX interiorWitnessP w| ≤ 1 := by
    rw [hη_val, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hs2.le)
      (add_nonneg (Real.relu_nonneg _) (Real.relu_nonneg _)))]
    have hnorm : w.1.ofLp 0 ^ 2 + w.1.ofLp 1 ^ 2 = 1 := by
      have h : ‖w.1‖ ^ 2 = 1 := by simp
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hr0 : Real.relu (w.1.ofLp 0) ^ 2 ≤ w.1.ofLp 0 ^ 2 := by
      have h := Real.relu_le_abs (w.1.ofLp 0)
      nlinarith [Real.relu_nonneg (w.1.ofLp 0), sq_abs (w.1.ofLp 0)]
    have hr1 : Real.relu (w.1.ofLp 1) ^ 2 ≤ w.1.ofLp 1 ^ 2 := by
      have h := Real.relu_le_abs (w.1.ofLp 1)
      nlinarith [Real.relu_nonneg (w.1.ofLp 1), sq_abs (w.1.ofLp 1)]
    have hsq : ((Real.sqrt 2)⁻¹ * (Real.relu (w.1.ofLp 0) + Real.relu (w.1.ofLp 1))) ^ 2 ≤ 1 := by
      rw [mul_pow, hinv_sq]
      nlinarith [sq_nonneg (Real.relu (w.1.ofLp 0) - Real.relu (w.1.ofLp 1))]
    nlinarith [mul_nonneg (inv_nonneg.mpr hs2.le)
      (add_nonneg (Real.relu_nonneg (w.1.ofLp 0)) (Real.relu_nonneg (w.1.ofLp 1)))]
  have hp₀_feas : interiorWitnessP ∈ dualFeasibleSet (reluNetPreAdjoint interiorWitnessX) := by
    rw [mem_dualFeasibleSet_iff, ContinuousMap.norm_le _ zero_le_one]
    intro w; rw [Real.norm_eq_abs]; exact hη_le w
  have hcert : IsHardDualCertificate (reluNetOp interiorWitnessX)
      (reluNetPreAdjoint interiorWitnessX) y₀ interiorWitnessMu interiorWitnessP := by
    rw [isHardDualCertificate_def, mem_tvSubdiff_iff]
    refine ⟨rfl, mem_dualFeasibleSet_iff.mp hp₀_feas, ?_⟩
    rw [interiorWitnessMu, RadonSignedMeasure.toContinuousMapDual_dirac,
      RadonSignedMeasure.norm_dirac, hη_w0]
  have hp₀_min : IsMinimalNormDualSolution (reluNetPreAdjoint interiorWitnessX)
      y₀ interiorWitnessP := by
    rw [isMinimalNormDualSolution_def]
    have hboth := (isHardMinimizer_and_dual_iff_oc
      (isWeakStarToStrongContinuous_reluNetOp interiorWitnessX)
      (isPreAdjoint_reluNetOp interiorWitnessX) y₀ interiorWitnessMu interiorWitnessP).mpr hcert
    refine ⟨hboth.2, fun q hq ↦ ?_⟩
    have hq_cert := (isHardMinimizer_and_dual_iff_oc
      (isWeakStarToStrongContinuous_reluNetOp interiorWitnessX)
      (isPreAdjoint_reluNetOp interiorWitnessX) y₀ interiorWitnessMu q).mp ⟨hboth.1, hq⟩
    have hq_eq : reluNetPreAdjoint interiorWitnessX q (interiorWitnessW 0) = 1 := by
      have h2 := (mem_tvSubdiff_iff.mp ((isHardDualCertificate_def ..).mp hq_cert).2).2
      simpa [interiorWitnessMu, RadonSignedMeasure.toContinuousMapDual_dirac,
        RadonSignedMeasure.norm_dirac] using h2
    rw [reluNetPreAdjoint_apply, Fin.sum_univ_two, hinner_x0, hinner_x1] at hq_eq
    have h0 : (interiorWitnessW 0).1.ofLp 0 = (Real.sqrt 2)⁻¹ := rfl
    have h1 : (interiorWitnessW 0).1.ofLp 1 = (Real.sqrt 2)⁻¹ := rfl
    rw [h0, h1, Real.relu_of_nonneg (inv_nonneg.mpr hs2.le)] at hq_eq
    have hsum : q.ofLp 0 + q.ofLp 1 = Real.sqrt 2 := by
      have hmul : (q.ofLp 0 + q.ofLp 1) * (Real.sqrt 2)⁻¹ = 1 := by linarith
      have := congrArg (· * Real.sqrt 2) hmul
      simpa [mul_assoc, inv_mul_cancel₀ hs2.ne'] using this
    have hp_norm : ‖interiorWitnessP‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [interiorWitnessP, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hq_sq : 1 ≤ ‖q‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (q.ofLp 0 - q.ofLp 1), hsq2]
    rw [hp_norm]
    nlinarith [norm_nonneg q]
  have hind : LinearIndependent ℝ (fun i : Fin 1 ↦
      reluNetOp interiorWitnessX (RadonSignedMeasure.dirac (interiorWitnessW i))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i; fin_cases i
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hg
    simp only [Fin.sum_univ_one, PiLp.smul_apply, smul_eq_mul, reluNetOp_dirac_apply,
      hinner_x0, WithLp.ofLp_zero, Pi.zero_apply] at h0
    have hval : (interiorWitnessW 0).1.ofLp 0 = (Real.sqrt 2)⁻¹ := rfl
    rw [hval, Real.relu_of_nonneg (inv_nonneg.mpr hs2.le)] at h0
    exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero hs2.ne')
  have hlc : SatisfiesLC interiorWitnessX interiorWitnessP interiorWitnessW := by
    rw [satisfiesLC_def]
    intro u hu
    refine lt_of_le_of_ne (hη_le u) fun heq ↦ hu ⟨0, ?_⟩
    rw [hη_val, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hs2.le)
      (add_nonneg (Real.relu_nonneg _) (Real.relu_nonneg _)))] at heq
    have hnorm : u.1.ofLp 0 ^ 2 + u.1.ofLp 1 ^ 2 = 1 := by
      have h : ‖u.1‖ ^ 2 = 1 := by simp
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hr0 : Real.relu (u.1.ofLp 0) ^ 2 ≤ u.1.ofLp 0 ^ 2 := by
      have h := Real.relu_le_abs (u.1.ofLp 0)
      nlinarith [Real.relu_nonneg (u.1.ofLp 0), sq_abs (u.1.ofLp 0)]
    have hr1 : Real.relu (u.1.ofLp 1) ^ 2 ≤ u.1.ofLp 1 ^ 2 := by
      have h := Real.relu_le_abs (u.1.ofLp 1)
      nlinarith [Real.relu_nonneg (u.1.ofLp 1), sq_abs (u.1.ofLp 1)]
    have hsum : Real.relu (u.1.ofLp 0) + Real.relu (u.1.ofLp 1) = Real.sqrt 2 := by
      have := congrArg (Real.sqrt 2 * ·) heq
      simpa [mul_inv_cancel_left₀ hs2.ne'] using this
    have heq_r : Real.relu (u.1.ofLp 0) = Real.relu (u.1.ofLp 1) := by
      nlinarith [sq_nonneg (Real.relu (u.1.ofLp 0) - Real.relu (u.1.ofLp 1)), hsq2]
    have hpos0 : 0 < u.1.ofLp 0 := by
      by_contra hle; push Not at hle
      have h0 : Real.relu (u.1.ofLp 0) = 0 := Real.relu_of_nonpos hle
      linarith [hs2]
    have hpos1 : 0 < u.1.ofLp 1 := by
      by_contra hle; push Not at hle
      have h1 : Real.relu (u.1.ofLp 1) = 0 := Real.relu_of_nonpos hle
      linarith [hs2]
    rw [Real.relu_of_nonneg hpos0.le, Real.relu_of_nonneg hpos1.le] at hsum heq_r
    apply Subtype.ext; ext k; fin_cases k
    · change (Real.sqrt 2)⁻¹ = u.1.ofLp 0
      field_simp [hs2.ne']; nlinarith [hsq2]
    · change (Real.sqrt 2)⁻¹ = u.1.ofLp 1
      field_simp [hs2.ne']; nlinarith [hsq2]
  have hsurj : Function.Surjective (stackedEvalMap interiorWitnessX interiorWitnessW) := by
    rintro ⟨a, v⟩
    let p : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![a.ofLp 0 * (Real.sqrt 2)⁻¹ + (v 0).1.ofLp 0,
        a.ofLp 0 * (Real.sqrt 2)⁻¹ + (v 0).1.ofLp 1]
    have hv_orth : (v 0).1.ofLp 0 + (v 0).1.ofLp 1 = 0 := by
      have h := (mem_tangentSubspace_iff (w := (interiorWitnessW 0).1)).mp (v 0).2
      rw [PiLp.inner_apply, Fin.sum_univ_two] at h
      have h0 : (interiorWitnessW 0).1.ofLp 0 = (Real.sqrt 2)⁻¹ := rfl
      have h1 : (interiorWitnessW 0).1.ofLp 1 = (Real.sqrt 2)⁻¹ := rfl
      simp only [RCLike.inner_apply, conj_trivial, h0, h1] at h
      have hmul : (Real.sqrt 2)⁻¹ * ((v 0).1.ofLp 0 + (v 0).1.ofLp 1) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (inv_ne_zero hs2.ne')
    refine ⟨p, Prod.ext ?_ ?_⟩
    · ext i; fin_cases i
      simp only [stackedEvalMap_apply]
      change reluNetPreAdjoint interiorWitnessX p (interiorWitnessW 0) = a.ofLp 0
      rw [reluNetPreAdjoint_apply, Fin.sum_univ_two, hinner_x0, hinner_x1]
      have h0 : (interiorWitnessW 0).1.ofLp 0 = (Real.sqrt 2)⁻¹ := rfl
      have h1 : (interiorWitnessW 0).1.ofLp 1 = (Real.sqrt 2)⁻¹ := rfl
      rw [h0, h1, Real.relu_of_nonneg (inv_nonneg.mpr hs2.le)]
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
      have : (a.ofLp 0 * (Real.sqrt 2)⁻¹ + (v 0).1.ofLp 0) * (Real.sqrt 2)⁻¹ +
          (a.ofLp 0 * (Real.sqrt 2)⁻¹ + (v 0).1.ofLp 1) * (Real.sqrt 2)⁻¹ =
          a.ofLp 0 * (2 * (Real.sqrt 2)⁻¹ ^ 2) +
            ((v 0).1.ofLp 0 + (v 0).1.ofLp 1) * (Real.sqrt 2)⁻¹ := by ring
      rw [this, hinv_sq, hv_orth]; ring
    · funext i; fin_cases i
      apply Subtype.ext
      simp only [stackedEvalMap_apply]
      change (reluNetPreAdjointDeriv interiorWitnessX (interiorWitnessW 0) p).1 = (v 0).1
      rw [reluNetPreAdjointDeriv_coe_eq_starProjection_gatedVector (hw₀_reg 0) p,
        starProjection_tangentSubspace_apply]
      have hgp : gatedVector interiorWitnessX p Finset.univ (π 0) = p := by
        ext k; fin_cases k <;>
          simp [gatedVector_def, Fin.sum_univ_two, π, interiorWitnessX]
      rw [hgp]
      have hinner_pw : ⟪p, (interiorWitnessW 0).1⟫ = a.ofLp 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        have h0 : (interiorWitnessW 0).1.ofLp 0 = (Real.sqrt 2)⁻¹ := rfl
        have h1 : (interiorWitnessW 0).1.ofLp 1 = (Real.sqrt 2)⁻¹ := rfl
        simp only [RCLike.inner_apply, conj_trivial, h0, h1, p, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        have : (Real.sqrt 2)⁻¹ * (a.ofLp 0 * (Real.sqrt 2)⁻¹ + (v 0).1.ofLp 0) +
            (Real.sqrt 2)⁻¹ * (a.ofLp 0 * (Real.sqrt 2)⁻¹ + (v 0).1.ofLp 1) =
            a.ofLp 0 * (2 * (Real.sqrt 2)⁻¹ ^ 2) +
              (Real.sqrt 2)⁻¹ * ((v 0).1.ofLp 0 + (v 0).1.ofLp 1) := by ring
        rw [this, hinv_sq, hv_orth]; ring
      rw [hinner_pw]
      ext k; fin_cases k <;>
        simp [p, interiorWitnessW, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨hw₀_reg, hμ₀_eq, hp₀_min, hcert, hind, hlc,
    (surjective_stackedEvalMap_iff_finrank_range interiorWitnessX interiorWitnessW).mp hsurj⟩

private lemma counterexample_gatedVector_coords (J : Finset (Fin 2)) (π : Fin 2 → Bool) :
    (gatedVector counterexampleX counterexampleP J π).ofLp 0 =
      (if (0 : Fin 2) ∈ J ∧ π 0 = true then -Real.sqrt 2 else 0) +
        (if (1 : Fin 2) ∈ J ∧ π 1 = true then 1 else 0) ∧
    (gatedVector counterexampleX counterexampleP J π).ofLp 1 =
      (if (1 : Fin 2) ∈ J ∧ π 1 = true then 1 else 0) := by
  have hcoord : ∀ k : Fin 2, (gatedVector counterexampleX counterexampleP J π).ofLp k =
      (if (0 : Fin 2) ∈ J ∧ π 0 = true then
          counterexampleP.ofLp 0 * (counterexampleX 0).ofLp k else 0) +
      (if (1 : Fin 2) ∈ J ∧ π 1 = true then
          counterexampleP.ofLp 1 * (counterexampleX 1).ofLp k else 0) := fun k ↦ by
    rw [gatedVector_def, WithLp.ofLp_sum, Finset.sum_apply,
      show J = Finset.univ.filter (· ∈ J) by ext; simp, Finset.sum_filter, Fin.sum_univ_two]
    by_cases h0 : (0 : Fin 2) ∈ J <;> [skip; skip] <;>
      by_cases h1 : (1 : Fin 2) ∈ J <;>
      rcases Bool.eq_false_or_eq_true (π 0) with hπ0 | hπ0 <;>
      rcases Bool.eq_false_or_eq_true (π 1) with hπ1 | hπ1
    all_goals rw [hπ0, hπ1]; simp [h0, h1]
  rw [hcoord 0, hcoord 1, counterexampleP_def, counterexampleX_zero, counterexampleX_one]
  by_cases h0 : (0 : Fin 2) ∈ J <;>
    by_cases h1 : (1 : Fin 2) ∈ J <;>
    rcases Bool.eq_false_or_eq_true (π 0) with hπ0 | hπ0 <;>
    rcases Bool.eq_false_or_eq_true (π 1) with hπ1 | hπ1
  all_goals rw [hπ0, hπ1]; simp [h0, h1]

private lemma counterexample_starProjection_J1 (v : EuclideanSpace ℝ (Fin 2)) :
    ((stratumSubspace counterexampleX ({1} : Finset (Fin 2))).starProjection v).ofLp 0 = 0 ∧
    ((stratumSubspace counterexampleX ({1} : Finset (Fin 2))).starProjection v).ofLp 1 =
      v.ofLp 1 := by
  have hinner0 (u : EuclideanSpace ℝ (Fin 2)) : ⟪u, counterexampleX 0⟫ = u.ofLp 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, counterexampleX_zero]
  set u := (stratumSubspace counterexampleX ({1} : Finset (Fin 2))).starProjection v
  have hu_mem : u ∈ stratumSubspace counterexampleX ({1} : Finset (Fin 2)) :=
    Submodule.starProjection_apply_mem _ _
  have hu0 : u.ofLp 0 = 0 := by
    simpa [hinner0] using (mem_stratumSubspace_iff.mp hu_mem) 0 (by decide)
  have he1 : WithLp.toLp 2 ![(0 : ℝ), 1] ∈
      stratumSubspace counterexampleX ({1} : Finset (Fin 2)) := by
    rw [mem_stratumSubspace_iff]; intro k hk
    have hk0 : k = 0 := by fin_cases k <;> simp_all
    subst hk0; simp [hinner0]
  have horth := Submodule.starProjection_inner_eq_zero v _ he1
  simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, RCLike.inner_apply,
    conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add] at horth
  exact ⟨hu0, by linarith⟩

private lemma counterexample_starProjection_J0 (v : EuclideanSpace ℝ (Fin 2)) :
    ((stratumSubspace counterexampleX ({0} : Finset (Fin 2))).starProjection v).ofLp 0 =
      (v.ofLp 0 - v.ofLp 1) / 2 ∧
    ((stratumSubspace counterexampleX ({0} : Finset (Fin 2))).starProjection v).ofLp 1 =
      -(v.ofLp 0 - v.ofLp 1) / 2 := by
  have hinner1 (u : EuclideanSpace ℝ (Fin 2)) : ⟪u, counterexampleX 1⟫ = u.ofLp 0 + u.ofLp 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, counterexampleX_one]
  set u := (stratumSubspace counterexampleX ({0} : Finset (Fin 2))).starProjection v
  have hu_mem : u ∈ stratumSubspace counterexampleX ({0} : Finset (Fin 2)) :=
    Submodule.starProjection_apply_mem _ _
  have hu_sum : u.ofLp 0 + u.ofLp 1 = 0 := by
    simpa [hinner1] using (mem_stratumSubspace_iff.mp hu_mem) 1 (by decide)
  have he1 : WithLp.toLp 2 ![(1 : ℝ), -1] ∈
      stratumSubspace counterexampleX ({0} : Finset (Fin 2)) := by
    rw [mem_stratumSubspace_iff]; intro k hk
    have hk1 : k = 1 := by fin_cases k <;> simp_all
    subst hk1; simp [hinner1]
  have horth := Submodule.starProjection_inner_eq_zero v _ he1
  simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, RCLike.inner_apply,
    conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one] at horth
  exact ⟨by linarith, by linarith⟩

private lemma counterexample_nd_atom_zero
    {q₁ q₂ : Finset (Fin 2) × (Fin 2 → Bool)}
    (hq₁ : q₁ ∈ compatibleStrata counterexampleX
      (activeSet counterexampleX (counterexampleW 0).1)
      (signPattern counterexampleX (counterexampleW 0).1))
    (hq₂ : q₂ ∈ compatibleStrata counterexampleX
      (activeSet counterexampleX (counterexampleW 0).1)
      (signPattern counterexampleX (counterexampleW 0).1))
    (hstr_ne : dualStratum counterexampleX q₁.1 q₁.2 ≠ dualStratum counterexampleX q₂.1 q₂.2)
    {t : ℝ} (ht_pos : 0 < t)
    (ht_eq : projGatedVector counterexampleX counterexampleP q₁.1 q₁.2 =
      t • projGatedVector counterexampleX counterexampleP q₂.1 q₂.2) : False := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hgt1 : 1 < Real.sqrt 2 := by nlinarith
  have hinner0 (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, counterexampleX 0⟫ = v.ofLp 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, counterexampleX_zero]
  have hinner1 (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, counterexampleX 1⟫ = v.ofLp 0 + v.ofLp 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, counterexampleX_one]
  have hact : activeSet counterexampleX (counterexampleW 0).1 = {1} := by
    ext k; fin_cases k <;> simp [activeSet_def, hinner0, hinner1, counterexampleW_zero_coe]
  have hpat : signPattern counterexampleX (counterexampleW 0).1 1 = true := by
    simp [signPattern_def, hinner1, counterexampleW_zero_coe]
  rw [hact] at hq₁ hq₂
  have hclass (q : Finset (Fin 2) × (Fin 2 → Bool))
      (hq : q ∈ compatibleStrata counterexampleX {1}
        (signPattern counterexampleX (counterexampleW 0).1)) :
      (q.1 = {1} ∧ (projGatedVector counterexampleX counterexampleP q.1 q.2).ofLp 0 = 0 ∧
        (projGatedVector counterexampleX counterexampleP q.1 q.2).ofLp 1 = 1) ∨
      (q.1 = Finset.univ ∧ q.2 0 = false ∧ q.2 1 = true ∧
        (projGatedVector counterexampleX counterexampleP q.1 q.2).ofLp 0 = 1 ∧
        (projGatedVector counterexampleX counterexampleP q.1 q.2).ofLp 1 = 1) ∨
      (q.1 = Finset.univ ∧ q.2 0 = true ∧ q.2 1 = true ∧
        (projGatedVector counterexampleX counterexampleP q.1 q.2).ofLp 0 = 1 - Real.sqrt 2 ∧
        (projGatedVector counterexampleX counterexampleP q.1 q.2).ofLp 1 = 1) := by
    obtain ⟨_, hsub, hag⟩ := mem_compatibleStrata_iff.mp hq
    have h1_mem : (1 : Fin 2) ∈ q.1 := hsub (by simp)
    have hπ1 : q.2 1 = true := (hag 1 (by simp)).trans hpat
    by_cases h0_mem : (0 : Fin 2) ∈ q.1
    · have hJu : q.1 = Finset.univ := by ext k; fin_cases k <;> simp [h0_mem, h1_mem]
      cases hπ0 : q.2 0
      · right; left; refine ⟨hJu, rfl, hπ1, ?_⟩
        rw [hJu, projGatedVector_univ]
        simpa [hπ0, hπ1] using counterexample_gatedVector_coords Finset.univ q.2
      · right; right; refine ⟨hJu, rfl, hπ1, ?_⟩
        rw [hJu, projGatedVector_univ]
        have hg := counterexample_gatedVector_coords Finset.univ q.2
        have h0' : (gatedVector counterexampleX counterexampleP Finset.univ q.2).ofLp 0 =
            -Real.sqrt 2 + 1 := by simpa [hπ0, hπ1] using hg.1
        have h1' : (gatedVector counterexampleX counterexampleP Finset.univ q.2).ofLp 1 = 1 := by
          simpa [hπ0, hπ1] using hg.2
        exact ⟨by linarith, h1'⟩
    · left
      have hJ1 : q.1 = {1} := by ext k; fin_cases k <;> simp [h0_mem, h1_mem]
      refine ⟨hJ1, ?_⟩
      rw [hJ1, projGatedVector_def]
      have hp :=
        counterexample_starProjection_J1 (gatedVector counterexampleX counterexampleP {1} q.2)
      have hg := counterexample_gatedVector_coords {1} q.2
      simp only [Finset.mem_singleton, Fin.zero_ne_one, false_and, ↓reduceIte, true_and, hπ1] at hg
      exact ⟨hp.1, hp.2.trans hg.2⟩
  have h0eq := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) ht_eq
  simp only [PiLp.smul_apply, smul_eq_mul] at h0eq
  have hstr_eq_J1 : ∀ π₁ π₂ : Fin 2 → Bool, π₁ 1 = true → π₂ 1 = true →
      dualStratum counterexampleX {1} π₁ = dualStratum counterexampleX {1} π₂ := by
    intro π₁ π₂ h1 h2; ext w; simp [dualStratum_def, h1, h2]
  rcases hclass q₁ hq₁ with
    ⟨hJ1, hx1, _⟩ | ⟨hJ1, hb1, hc1, hx1, _⟩ | ⟨hJ1, hb1, hc1, hx1, _⟩ <;>
    rcases hclass q₂ hq₂ with
      ⟨hJ2, hx2, _⟩ | ⟨hJ2, hb2, hc2, hx2, _⟩ | ⟨hJ2, hb2, hc2, hx2, _⟩
  · exact hstr_ne (by
      rw [hJ1, hJ2]
      exact hstr_eq_J1 q₁.2 q₂.2
        (((mem_compatibleStrata_iff.mp hq₁).2.2 1 (by simp)).trans hpat)
        (((mem_compatibleStrata_iff.mp hq₂).2.2 1 (by simp)).trans hpat))
  · rw [hx1, hx2] at h0eq; nlinarith
  · rw [hx1, hx2] at h0eq; nlinarith
  · rw [hx1, hx2] at h0eq; nlinarith
  · exact hstr_ne (by rw [hJ1, hJ2]; congr 1; funext k; fin_cases k <;> simp [hb1, hb2, hc1, hc2])
  · rw [hx1, hx2] at h0eq; nlinarith
  · rw [hx1, hx2] at h0eq; nlinarith
  · rw [hx1, hx2] at h0eq; nlinarith
  · exact hstr_ne (by rw [hJ1, hJ2]; congr 1; funext k; fin_cases k <;> simp [hb1, hb2, hc1, hc2])

private lemma counterexample_nd_atom_one
    {q₁ q₂ : Finset (Fin 2) × (Fin 2 → Bool)}
    (hq₁ : q₁ ∈ compatibleStrata counterexampleX
      (activeSet counterexampleX (counterexampleW 1).1)
      (signPattern counterexampleX (counterexampleW 1).1))
    (hq₂ : q₂ ∈ compatibleStrata counterexampleX
      (activeSet counterexampleX (counterexampleW 1).1)
      (signPattern counterexampleX (counterexampleW 1).1))
    (hstr_ne : dualStratum counterexampleX q₁.1 q₁.2 ≠ dualStratum counterexampleX q₂.1 q₂.2)
    {t : ℝ} (ht_pos : 0 < t)
    (ht_eq : projGatedVector counterexampleX counterexampleP q₁.1 q₁.2 =
      t • projGatedVector counterexampleX counterexampleP q₂.1 q₂.2) : False := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt2 : Real.sqrt 2 < 2 := by nlinarith
  have hinner0 (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, counterexampleX 0⟫ = v.ofLp 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, counterexampleX_zero]
  have hinner1 (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, counterexampleX 1⟫ = v.ofLp 0 + v.ofLp 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, counterexampleX_one]
  have hact : activeSet counterexampleX (counterexampleW 1).1 = {0} := by
    ext k; fin_cases k
    · simp [activeSet_def, hinner0, counterexampleW_one_coe, hs2.ne']
    · simp [activeSet_def, hinner1, counterexampleW_one_coe]
  have hpat : signPattern counterexampleX (counterexampleW 1).1 0 = true := by
    simp [signPattern_def, hinner0, counterexampleW_one_coe, hs2]
  rw [hact] at hq₁ hq₂
  have hclass (q : Finset (Fin 2) × (Fin 2 → Bool))
      (hq : q ∈ compatibleStrata counterexampleX {0}
        (signPattern counterexampleX (counterexampleW 1).1)) :
      (q.1 = {0} ∧
        (projGatedVector counterexampleX counterexampleP q.1 q.2).ofLp 0 = -Real.sqrt 2 / 2 ∧
        (projGatedVector counterexampleX counterexampleP q.1 q.2).ofLp 1 = Real.sqrt 2 / 2) ∨
      (q.1 = Finset.univ ∧ q.2 0 = true ∧ q.2 1 = false ∧
        (projGatedVector counterexampleX counterexampleP q.1 q.2).ofLp 0 = -Real.sqrt 2 ∧
        (projGatedVector counterexampleX counterexampleP q.1 q.2).ofLp 1 = 0) ∨
      (q.1 = Finset.univ ∧ q.2 0 = true ∧ q.2 1 = true ∧
        (projGatedVector counterexampleX counterexampleP q.1 q.2).ofLp 0 = 1 - Real.sqrt 2 ∧
        (projGatedVector counterexampleX counterexampleP q.1 q.2).ofLp 1 = 1) := by
    obtain ⟨_, hsub, hag⟩ := mem_compatibleStrata_iff.mp hq
    have h0_mem : (0 : Fin 2) ∈ q.1 := hsub (by simp)
    have hπ0 : q.2 0 = true := (hag 0 (by simp)).trans hpat
    by_cases h1_mem : (1 : Fin 2) ∈ q.1
    · have hJu : q.1 = Finset.univ := by ext k; fin_cases k <;> simp [h0_mem, h1_mem]
      cases hπ1 : q.2 1
      · right; left; refine ⟨hJu, hπ0, rfl, ?_⟩
        rw [hJu, projGatedVector_univ]
        simpa [hπ0, hπ1] using counterexample_gatedVector_coords Finset.univ q.2
      · right; right; refine ⟨hJu, hπ0, rfl, ?_⟩
        rw [hJu, projGatedVector_univ]
        have hg := counterexample_gatedVector_coords Finset.univ q.2
        have h0' : (gatedVector counterexampleX counterexampleP Finset.univ q.2).ofLp 0 =
            -Real.sqrt 2 + 1 := by simpa [hπ0, hπ1] using hg.1
        have h1' : (gatedVector counterexampleX counterexampleP Finset.univ q.2).ofLp 1 = 1 := by
          simpa [hπ0, hπ1] using hg.2
        exact ⟨by linarith, h1'⟩
    · left
      have hJ0 : q.1 = {0} := by ext k; fin_cases k <;> simp [h0_mem, h1_mem]
      refine ⟨hJ0, ?_⟩
      rw [hJ0, projGatedVector_def]
      have hp :=
        counterexample_starProjection_J0 (gatedVector counterexampleX counterexampleP {0} q.2)
      have hg := counterexample_gatedVector_coords {0} q.2
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Finset.mem_singleton, h10, false_and, ↓reduceIte, true_and, hπ0, add_zero] at hg
      exact ⟨by linarith [hp.1, hg.1, hg.2], by linarith [hp.2, hg.1, hg.2]⟩
  have h0eq := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) ht_eq
  have h1eq := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) ht_eq
  simp only [PiLp.smul_apply, smul_eq_mul] at h0eq h1eq
  have hstr_eq_J0 : ∀ π₁ π₂ : Fin 2 → Bool, π₁ 0 = true → π₂ 0 = true →
      dualStratum counterexampleX {0} π₁ = dualStratum counterexampleX {0} π₂ := by
    intro π₁ π₂ h1 h2; ext w; simp [dualStratum_def, h1, h2]
  rcases hclass q₁ hq₁ with
    ⟨hJ1, hx1, hy1⟩ | ⟨hJ1, hb1, hc1, hx1, hy1⟩ | ⟨hJ1, hb1, hc1, hx1, hy1⟩ <;>
    rcases hclass q₂ hq₂ with
      ⟨hJ2, hx2, hy2⟩ | ⟨hJ2, hb2, hc2, hx2, hy2⟩ | ⟨hJ2, hb2, hc2, hx2, hy2⟩
  · exact hstr_ne (by
      rw [hJ1, hJ2]
      exact hstr_eq_J0 q₁.2 q₂.2
        (((mem_compatibleStrata_iff.mp hq₁).2.2 0 (by simp)).trans hpat)
        (((mem_compatibleStrata_iff.mp hq₂).2.2 0 (by simp)).trans hpat))
  · rw [hy1, hy2] at h1eq; nlinarith
  · rw [hx1, hx2] at h0eq; rw [hy1, hy2] at h1eq; nlinarith
  · rw [hy1, hy2] at h1eq; nlinarith
  · exact hstr_ne (by rw [hJ1, hJ2]; congr 1; funext k; fin_cases k <;> simp [hb1, hb2, hc1, hc2])
  · rw [hy1, hy2] at h1eq; nlinarith
  · rw [hx1, hx2] at h0eq; rw [hy1, hy2] at h1eq; nlinarith
  · rw [hy1, hy2] at h1eq; nlinarith
  · exact hstr_ne (by rw [hJ1, hJ2]; congr 1; funext k; fin_cases k <;> simp [hb1, hb2, hc1, hc2])

/-- **Intended-domain boundary non-vacuity witness for Proposition `unique_loc`
(`sparse_stability_unique_locations`)**: on the 2D two-atom boundary instance
`(counterexampleX, counterexampleW, counterexampleMu, counterexampleP)` from `Uniqueness.lean`,
both atoms lie on distinct separating hyperplanes (`H₀` and `H₁`), and every hypothesis of
`sparse_stability_unique_locations` — including nontrivial boundary non-degeneracy `(ND)` across
all three compatible strata at each atom — holds jointly. -/
theorem boundary_sparse_stability_nonvacuity_witness :
    let c₀ : Fin 2 → ℝ := fun _ ↦ 1
    let σ : Fin 2 → ℝ := ![1, -1]
    counterexampleMu = ∑ i : Fin 2, (c₀ i * σ i) • RadonSignedMeasure.dirac (counterexampleW i) ∧
      IsMinimalNormDualSolution (reluNetPreAdjoint counterexampleX)
        counterexampleY counterexampleP ∧
      IsHardDualCertificate (reluNetOp counterexampleX) (reluNetPreAdjoint counterexampleX)
        counterexampleY counterexampleMu counterexampleP ∧
      LinearIndependent ℝ (fun i : Fin 2 ↦
        reluNetOp counterexampleX (RadonSignedMeasure.dirac (counterexampleW i))) ∧
      SatisfiesLC counterexampleX counterexampleP counterexampleW ∧
      SatisfiesND counterexampleX counterexampleP counterexampleW := by
  intro c₀ σ
  have hce := cor_exactreconstruction_unprojected_counterexample
  have hμ_eq : counterexampleMu =
      ∑ i : Fin 2, (c₀ i * σ i) • RadonSignedMeasure.dirac (counterexampleW i) := by
    rw [counterexampleMu_def, Fin.sum_univ_two]; simp [c₀, σ, sub_eq_add_neg]
  have hp_min : IsMinimalNormDualSolution (reluNetPreAdjoint counterexampleX)
      counterexampleY counterexampleP := by
    rw [isMinimalNormDualSolution_def]
    refine ⟨(hce.2.2.2.2.2.1 counterexampleP).mpr rfl, fun q hq ↦ ?_⟩
    rw [(hce.2.2.2.2.2.1 q).mp hq]
  have hnd : SatisfiesND counterexampleX counterexampleP counterexampleW := by
    rw [satisfiesND_def]
    intro i; dsimp only
    intro q₁ hq₁ q₂ hq₂ hstr_ne hz₁ hz₂ heq
    have h1 := congrArg (‖projGatedVector counterexampleX counterexampleP q₁.1 q₁.2‖ • ·) heq
    simp only [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz₁), one_smul] at h1
    have ht_pos : 0 < ‖projGatedVector counterexampleX counterexampleP q₁.1 q₁.2‖ *
        ‖projGatedVector counterexampleX counterexampleP q₂.1 q₂.2‖⁻¹ :=
      mul_pos (norm_pos_iff.mpr hz₁) (inv_pos.mpr (norm_pos_iff.mpr hz₂))
    fin_cases i
    · exact counterexample_nd_atom_zero hq₁ hq₂ hstr_ne ht_pos h1
    · exact counterexample_nd_atom_one hq₁ hq₂ hstr_ne ht_pos h1
  exact ⟨hμ_eq, hp_min, hce.2.1, hce.2.2.2.1, hce.2.2.1, hnd⟩

end NonVacuityWitnesses

end Papers.arxiv_2603_17785
