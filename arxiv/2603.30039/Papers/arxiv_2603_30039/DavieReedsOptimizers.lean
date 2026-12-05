module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Giulio Malavolta, "The
   Grothendieck Constant is Strictly Larger than Davie-Reeds' Bound", arXiv:2603.30039v2,
   https://arxiv.org/abs/2603.30039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_30039.Stability

/-!
# Davie–Reeds Value Bound and Optimizer Characterization

This file proves the exact Davie–Reeds game value (Lemma 4.3) and the
characterization of all Davie–Reeds optimizers (Lemma 3.2):

* `Papers.arxiv_2603_30039.operatorVal_davieReedsOp_le`,
  `Papers.arxiv_2603_30039.operatorVal_davieReedsOp_eq` (Lemma 4.3):
  `val(A_{DR}) = 4 φ(C*)^2 - λ* (4 Φ(-C*) - 1) = davieReedsVal`.
* `Papers.arxiv_2603_30039.isDrOptimal_iff` (Lemma 3.2): `f̃, g̃ : ℝ^n → {±1}`
  are Davie–Reeds optimal iff there exists `T ∈ O(n)` such that `(f̃ ∘ T, g̃ ∘ T)` is an
  axis-aligned Davie–Reeds strip pair whose closed-strip restriction `h` satisfies `Π_1 h = 0`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2603_30039

section DavieReedsValueAndOptimizers

/-- Reflection orthogonal matrix `diag(-1, 1, ..., 1) ∈ O(m + 1)` flipping coordinate `0`. -/
noncomputable def reflectZeroOrthogonal (m : ℕ) :
    Matrix.orthogonalGroup (Fin (m + 1)) ℝ :=
  ⟨Matrix.diagonal (Fin.cases (-1 : ℝ) (fun _ ↦ 1)), by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij
      cases i using Fin.cases <;> norm_num
    · rfl⟩

theorem reflectZeroOrthogonal_apply_zero (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    orthogonalToLinearIsometryEquiv (reflectZeroOrthogonal m) x 0 = -(x 0) := by
  simp only [orthogonalToLinearIsometryEquiv_apply, reflectZeroOrthogonal,
    Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem reflectZeroOrthogonal_apply_succ (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1)))
    (i : Fin m) :
    orthogonalToLinearIsometryEquiv (reflectZeroOrthogonal m) x i.succ = x i.succ := by
  simp only [orthogonalToLinearIsometryEquiv_apply, reflectZeroOrthogonal,
    Matrix.diagonal_apply]
  rw [Finset.sum_eq_single i.succ]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem orthogonalToLinearIsometryEquiv_mul {n : ℕ}
    (T S : Matrix.orthogonalGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    orthogonalToLinearIsometryEquiv (T * S) x =
      orthogonalToLinearIsometryEquiv T (orthogonalToLinearIsometryEquiv S x) := by
  ext i
  simp only [orthogonalToLinearIsometryEquiv_apply, Submonoid.coe_mul, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

theorem exists_nonneg_two_mul_Phi_neg_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ 2 * Phi (-C) = α := by
  have hanti : Antitone (fun k : ℕ ↦ Set.Iic (-(k : ℝ))) := fun m n hmn ↦
    Set.Iic_subset_Iic.2 (neg_le_neg (Nat.cast_le.2 hmn))
  have hinter : (⋂ k : ℕ, Set.Iic (-(k : ℝ))) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_forall,
      not_le]
    obtain ⟨k, hk⟩ := exists_nat_gt (-x)
    exact ⟨k, by linarith⟩
  have htend : Tendsto (fun k : ℕ ↦ (gaussianReal 0 1) (Set.Iic (-(k : ℝ))))
      atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := gaussianReal 0 1)
      (fun _ ↦ measurableSet_Iic.nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    rw [hinter, measure_empty] at h
    exact h
  have htend_real : Tendsto (fun k : ℕ ↦ 2 * Phi (-(k : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (gaussianReal 0 1).real (Set.Iic (-(k : ℝ))))
        atTop (𝓝 (0 : ENNReal).toReal) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
    simp only [ENNReal.toReal_zero, gaussianReal_Iic_eq_Phi] at h1
    simpa using h1.const_mul 2
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 htend_real).2 (α / 2) (by linarith))
  have hN_le : 2 * Phi (-(N : ℝ)) ≤ α := by linarith [hN N le_rfl]
  have h0_ge : α ≤ 2 * Phi (-(0 : ℝ)) := by
    simp only [neg_zero, Phi_zero]
    linarith
  have hcont : Continuous (fun C : ℝ ↦ 2 * Phi (-C)) :=
    continuous_const.mul (continuous_Phi.comp continuous_neg)
  obtain ⟨C, hC_mem, hC_eq⟩ := intermediate_value_Icc' (Nat.cast_nonneg N) hcont.continuousOn
    ⟨hN_le, h0_ge⟩
  exact ⟨C, hC_mem.1, hC_eq⟩

theorem davieReeds_quad_chain (m : ℕ)
    {f g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf : IsSignFunction (m + 1) f) (hg : IsSignFunction (m + 1) g)
    (horth : ∀ i : Fin m, hermiteOneCoeff (m + 1)
      (boundedMeasurableToLpTwo (m + 1) f hf.1 hf.abs_le_one) i.succ = 0) :
    let fLp := boundedMeasurableToLpTwo (m + 1) f hf.1 hf.abs_le_one
    let gLp := boundedMeasurableToLpTwo (m + 1) g hg.1 hg.abs_le_one
    let σ := hermiteOneCoeff (m + 1) fLp 0
    let μ := hermiteOneCoeff (m + 1) gLp 0
    let S := {x : EuclideanSpace ℝ (Fin (m + 1)) | f x = g x}
    operatorBilin (davieReedsOp (m + 1)) f g hf.1 hf.abs_le_one =
      σ * μ -
        lambdaStar * (2 * (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).real S - 1) ∧
    σ * μ -
        lambdaStar * (2 * (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).real S - 1) ≤
      ((σ + μ) / 2) ^ 2 -
        lambdaStar * (2 * (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).real S - 1) ∧
    |(σ + μ) / 2| ≤ ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
      |x 0| * S.indicator (fun _ ↦ (1 : ℝ)) x
      ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) := by
  intro fLp gLp σ μ S
  let γ := stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))
  have hS_meas : MeasurableSet S := measurableSet_eq_fun hf.1 hg.1
  have hval : operatorBilin (davieReedsOp (m + 1)) f g hf.1 hf.abs_le_one =
      1 * ⟪hermiteProj (m + 1) 1 fLp, hermiteProj (m + 1) 1 gLp⟫_ℝ -
        lambdaStar * ⟪fLp, gLp⟫_ℝ := by
    rw [davieReedsOp_def, operatorBilin_hermiteGameOp_eq_hermiteGameVal (m + 1) drCoeffs
      bddAbove_abs_drCoeffs hf.1 hf.abs_le_one hg.1 hg.abs_le_one, hermiteGameVal_def]
    have hsum := hasSum_inner_hermiteGame (m + 1) drCoeffs bddAbove_abs_drCoeffs fLp gLp
    have hinner := hasSum_inner_hermiteProj (m + 1) fLp gLp
    have h1term : HasSum
        (fun k : ℕ ↦ (if k = 1 then (1 : ℝ) else 0) *
          ⟪hermiteProj (m + 1) k fLp, hermiteProj (m + 1) k gLp⟫_ℝ)
        (1 * ⟪hermiteProj (m + 1) 1 fLp, hermiteProj (m + 1) 1 gLp⟫_ℝ) := by
      simpa using (hasSum_single (1 : ℕ)
        (f := fun k : ℕ ↦ (if k = 1 then (1 : ℝ) else 0) *
          ⟪hermiteProj (m + 1) k fLp, hermiteProj (m + 1) k gLp⟫_ℝ)
        (fun k hk ↦ by simp [hk]))
    have hcomb := h1term.sub (hinner.mul_left lambdaStar)
    have hfun :
        (fun k : ℕ ↦ drCoeffs k * ⟪hermiteProj (m + 1) k fLp, hermiteProj (m + 1) k gLp⟫_ℝ) =
        fun k : ℕ ↦ (if k = 1 then (1 : ℝ) else 0) *
          ⟪hermiteProj (m + 1) k fLp, hermiteProj (m + 1) k gLp⟫_ℝ -
          lambdaStar * ⟪hermiteProj (m + 1) k fLp, hermiteProj (m + 1) k gLp⟫_ℝ := by
      ext k
      rw [drCoeffs_def]
      split_ifs <;> ring
    rw [hfun] at hsum
    exact hsum.unique hcomb
  have hp1 : ⟪hermiteProj (m + 1) 1 fLp, hermiteProj (m + 1) 1 gLp⟫_ℝ = σ * μ := by
    rw [inner_hermiteProj_one, Fin.sum_univ_succ]
    dsimp only [fLp, gLp, σ, μ]
    simp [horth]
  have hfg : ⟪fLp, gLp⟫_ℝ = 2 * γ.real S - 1 := by
    rw [L2.inner_def]
    have hcongr : ∫ x : EuclideanSpace ℝ (Fin (m + 1)), ⟪fLp x, gLp x⟫_ℝ ∂γ =
        ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
          (2 * S.indicator (fun _ ↦ (1 : ℝ)) x - 1) ∂γ := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_boundedMeasurableToLpTwo (m + 1) f hf.1 hf.abs_le_one,
        coeFn_boundedMeasurableToLpTwo (m + 1) g hg.1 hg.abs_le_one] with x hfx hgx
      rw [hfx, hgx]
      simp only [RCLike.inner_apply, conj_trivial, S, Set.mem_ofPred_eq, Set.indicator_apply]
      rcases hf.2 x with hf1 | hf1 <;> rcases hg.2 x with hg1 | hg1 <;>
        simp [hf1, hg1] <;> norm_num
    rw [hcongr, integral_sub (((integrable_const (1 : ℝ)).indicator hS_meas).const_mul 2)
      (integrable_const (1 : ℝ)), integral_const_mul, integral_indicator hS_meas,
      setIntegral_const, smul_eq_mul, mul_one, integral_const]
    simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hcs : σ * μ - lambdaStar * (2 * γ.real S - 1) ≤
      ((σ + μ) / 2) ^ 2 - lambdaStar * (2 * γ.real S - 1) := by
    have h2 : σ * μ ≤ ((σ + μ) / 2) ^ 2 := by nlinarith [sq_nonneg (σ - μ)]
    linarith
  have hσ_int : σ = ∫ x : EuclideanSpace ℝ (Fin (m + 1)), x 0 * f x ∂γ := by
    dsimp only [σ]
    rw [hermiteOneCoeff_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_boundedMeasurableToLpTwo (m + 1) f hf.1 hf.abs_le_one] with x hfx
    rw [hfx]
  have hμ_int : μ = ∫ x : EuclideanSpace ℝ (Fin (m + 1)), x 0 * g x ∂γ := by
    dsimp only [μ]
    rw [hermiteOneCoeff_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_boundedMeasurableToLpTwo (m + 1) g hg.1 hg.abs_le_one] with x hgx
    rw [hgx]
  have hi0 : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ |x 0|) γ := by
    have h1 : Integrable (fun t : ℝ ↦ |t|) (gaussianReal 0 1) :=
      (by simpa using TauCeti.integrable_pow_gaussianReal 0 1 1 :
        Integrable (fun t : ℝ ↦ t) (gaussianReal 0 1)).abs
    exact (measurePreserving_coord_zero m).integrable_comp_of_integrable h1
  have hi_f : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x 0 * f x) γ := by
    refine hi0.mono'
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.measurable.mul
        hf.1).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf.abs_le_one x)
  have hi_g : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x 0 * g x) γ := by
    refine hi0.mono'
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.measurable.mul
        hg.1).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg.abs_le_one x)
  have havg : (σ + μ) / 2 =
      ∫ x : EuclideanSpace ℝ (Fin (m + 1)), x 0 * ((f x + g x) / 2) ∂γ := by
    rw [hσ_int, hμ_int, ← integral_add hi_f hi_g, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    ring
  have habs_bound : |(σ + μ) / 2| ≤
      ∫ x : EuclideanSpace ℝ (Fin (m + 1)), |x 0| * S.indicator (fun _ ↦ (1 : ℝ)) x ∂γ := by
    rw [havg, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi_avg : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        x 0 * ((f x + g x) / 2)) γ :=
      ((hi_f.add hi_g).div_const 2).congr (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply]; ring)
    refine integral_mono hi_avg.norm
      (by
        have hcomp : (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
            |x 0| * S.indicator (fun _ ↦ (1 : ℝ)) x) =
            S.indicator (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ |x 0|) := by
          ext x; by_cases hx : x ∈ S <;> simp [hx]
        rw [hcomp]; exact hi0.indicator hS_meas) fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    simp only [S, Set.mem_ofPred_eq, Set.indicator_apply]
    rcases hf.2 x with hf1 | hf1 <;> rcases hg.2 x with hg1 | hg1 <;>
      simp [hf1, hg1] <;> norm_num
  refine ⟨?_, hcs, habs_bound⟩
  rw [hval, hp1, hfg]
  ring

private theorem operatorBilin_davieReedsOp_le_of_isSignFunction (n : ℕ)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsSignFunction n f) (hg : IsSignFunction n g) :
    operatorBilin (davieReedsOp n) f g hf.1 hf.abs_le_one ≤ davieReedsVal := by
  cases n with
  | zero =>
    let fLp := boundedMeasurableToLpTwo 0 f hf.1 hf.abs_le_one
    let gLp := boundedMeasurableToLpTwo 0 g hg.1 hg.abs_le_one
    rw [davieReedsOp_def, operatorBilin_hermiteGameOp_eq_hermiteGameVal 0 drCoeffs
      bddAbove_abs_drCoeffs hf.1 hf.abs_le_one hg.1 hg.abs_le_one, hermiteGameVal_def]
    have hsum := hasSum_inner_hermiteGame 0 drCoeffs bddAbove_abs_drCoeffs fLp gLp
    have hinner := hasSum_inner_hermiteProj 0 fLp gLp
    have hp1 : hermiteProj 0 1 fLp = 0 := by
      refine norm_eq_zero.1 ?_
      have hsq : ‖hermiteProj 0 1 fLp‖ ^ 2 = 0 := by
        rw [norm_hermiteProj_one_sq]
        simp
      nlinarith [norm_nonneg (hermiteProj 0 1 fLp)]
    have hfun : (fun k : ℕ ↦ drCoeffs k * ⟪hermiteProj 0 k fLp, hermiteProj 0 k gLp⟫_ℝ) =
        fun k : ℕ ↦ -lambdaStar * ⟪hermiteProj 0 k fLp, hermiteProj 0 k gLp⟫_ℝ := by
      ext k
      by_cases hk : k = 1
      · subst hk; simp [hp1]
      · rw [drCoeffs_of_ne_one hk]
    rw [hfun] at hsum
    have hval := hsum.unique (hinner.mul_left (-lambdaStar))
    have hf1 : ‖fLp‖ ≤ 1 := norm_boundedMeasurableToLpTwo_le_one 0 hf.1 hf.abs_le_one
    have hg1 : ‖gLp‖ ≤ 1 := norm_boundedMeasurableToLpTwo_le_one 0 hg.1 hg.abs_le_one
    have hcs : |⟪fLp, gLp⟫_ℝ| ≤ 1 := by
      have h0 := norm_nonneg fLp
      have h1 := norm_nonneg gLp
      have h2 := abs_real_inner_le_norm fLp gLp
      nlinarith
    have habs := (abs_le.1 hcs).1
    have hlam : lambdaStar ≤ 0.1976 := lambdaStar_le
    have hlam0 : 0 ≤ lambdaStar := lambdaStar_pos.le
    nlinarith [davieReedsVal_ge]
  | succ m =>
    let fLp := boundedMeasurableToLpTwo (m + 1) f hf.1 hf.abs_le_one
    obtain ⟨T, hT⟩ := exists_orthogonal_hermiteProj_one_eq_smul_coord (m + 1) fLp
    let f₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      fun x ↦ f (orthogonalToLinearIsometryEquiv T x)
    let g₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      fun x ↦ g (orthogonalToLinearIsometryEquiv T x)
    have hf₁ : IsSignFunction (m + 1) f₁ := hf.comp_orthogonal T
    have hg₁ : IsSignFunction (m + 1) g₁ := hg.comp_orthogonal T
    have hrot_f : boundedMeasurableToLpTwo (m + 1) f₁ hf₁.1 hf₁.abs_le_one =
        rotateLp (orthogonalToLinearIsometryEquiv T) fLp :=
      (rotateLp_boundedMeasurableToLpTwo (m + 1) (orthogonalToLinearIsometryEquiv T)
        hf.1 hf.abs_le_one).symm
    have horth : ∀ i : Fin m, hermiteOneCoeff (m + 1)
        (boundedMeasurableToLpTwo (m + 1) f₁ hf₁.1 hf₁.abs_le_one) i.succ = 0 := by
      intro i
      rw [hrot_f]
      exact hT.2 i.succ (Fin.succ_ne_zero i)
    have hval_rot : operatorBilin (davieReedsOp (m + 1)) f g hf.1 hf.abs_le_one =
        operatorBilin (davieReedsOp (m + 1)) f₁ g₁ hf₁.1 hf₁.abs_le_one := by
      rw [davieReedsOp_def,
        operatorBilin_hermiteGameOp_eq_hermiteGameVal (m + 1) drCoeffs bddAbove_abs_drCoeffs
          hf.1 hf.abs_le_one hg.1 hg.abs_le_one,
        operatorBilin_hermiteGameOp_eq_hermiteGameVal (m + 1) drCoeffs bddAbove_abs_drCoeffs
          hf₁.1 hf₁.abs_le_one hg₁.1 hg₁.abs_le_one]
      exact (hermiteGameVal_comp_orthogonal_fn (m + 1) drCoeffs bddAbove_abs_drCoeffs T
        hf.1 hf.abs_le_one hg.1 hg.abs_le_one).symm
    obtain ⟨h1, h2, h3⟩ := davieReeds_quad_chain m hf₁ hg₁ horth
    let S := {x : EuclideanSpace ℝ (Fin (m + 1)) | f₁ x = g₁ x}
    let γ := stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))
    have hS_meas : MeasurableSet S := measurableSet_eq_fun hf₁.1 hg₁.1
    have hγS0 : 0 ≤ γ.real S := measureReal_nonneg
    have hγS1 : γ.real S ≤ 1 := by
      have h := measureReal_mono (μ := γ) (Set.subset_univ S) (measure_ne_top γ _)
      simpa [Measure.real_def, measure_univ] using h
    rcases eq_or_lt_of_le hγS0 with hzero | hpos
    · have hS_null : γ S = 0 :=
        (measureReal_eq_zero_iff (measure_ne_top γ S)).1 hzero.symm
      have hint0 : ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
          |x 0| * S.indicator (fun _ ↦ (1 : ℝ)) x ∂γ = 0 := by
        have hae0 : (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
            |x 0| * S.indicator (fun _ ↦ (1 : ℝ)) x) =ᵐ[γ] 0 := by
          have hnot : ∀ᵐ x ∂γ, x ∉ S := ae_iff.2 (by simpa using hS_null)
          filter_upwards [hnot] with x hx
          simp [hx]
        rw [integral_congr_ae hae0]
        simp
      have havg0 : (hermiteOneCoeff (m + 1)
          (boundedMeasurableToLpTwo (m + 1) f₁ hf₁.1 hf₁.abs_le_one) 0 +
          hermiteOneCoeff (m + 1)
          (boundedMeasurableToLpTwo (m + 1) g₁ hg₁.1 hg₁.abs_le_one) 0) / 2 = 0 := by
        rw [hint0] at h3
        exact abs_nonpos_iff.1 h3
      rw [hval_rot, h1]
      have hsq0 : ((hermiteOneCoeff (m + 1)
          (boundedMeasurableToLpTwo (m + 1) f₁ hf₁.1 hf₁.abs_le_one) 0 +
          hermiteOneCoeff (m + 1)
          (boundedMeasurableToLpTwo (m + 1) g₁ hg₁.1 hg₁.abs_le_one) 0) / 2) ^ 2 = 0 := by
        rw [havg0]; ring
      dsimp only [S, γ] at hzero
      rw [← hzero] at h1 ⊢
      rw [← hzero, hsq0] at h2
      linarith only [h1, h2, lambdaStar_le, davieReedsVal_ge]
    · obtain ⟨C, hC0, hC_eq⟩ := exists_nonneg_two_mul_Phi_neg_eq hpos hγS1
      have hmeas_eq : γ.real S = γ.real (drStripSet (m + 1) C) := by
        rw [stdGaussian_real_drStripSet m hC0, hC_eq]
      have hexp_le : ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
          |x 0| * S.indicator (fun _ ↦ (1 : ℝ)) x ∂γ ≤ 2 * phi C := by
        have hbt := bathtub_identity m C hS_meas
        have hnonneg : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
            |C - (|x 0|)| * (symmDiff S (drStripSet (m + 1) C)).indicator
              (fun _ ↦ (1 : ℝ)) x ∂γ :=
          integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _)
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
        rw [hmeas_eq, integral_abs_coord_zero_mul_drStripSet m hC0] at hbt
        linarith
      have hsq_le : ((hermiteOneCoeff (m + 1)
          (boundedMeasurableToLpTwo (m + 1) f₁ hf₁.1 hf₁.abs_le_one) 0 +
          hermiteOneCoeff (m + 1)
          (boundedMeasurableToLpTwo (m + 1) g₁ hg₁.1 hg₁.abs_le_one) 0) / 2) ^ 2 ≤
          (2 * phi C) ^ 2 := by
        have h0 : 0 ≤ |(hermiteOneCoeff (m + 1)
            (boundedMeasurableToLpTwo (m + 1) f₁ hf₁.1 hf₁.abs_le_one) 0 +
            hermiteOneCoeff (m + 1)
            (boundedMeasurableToLpTwo (m + 1) g₁ hg₁.1 hg₁.abs_le_one) 0) / 2| := abs_nonneg _
        have htot := h3.trans hexp_le
        rw [← sq_abs]
        nlinarith
      have hF_bound : ((hermiteOneCoeff (m + 1)
          (boundedMeasurableToLpTwo (m + 1) f₁ hf₁.1 hf₁.abs_le_one) 0 +
          hermiteOneCoeff (m + 1)
          (boundedMeasurableToLpTwo (m + 1) g₁ hg₁.1 hg₁.abs_le_one) 0) / 2) ^ 2 -
          lambdaStar * (2 * γ.real S - 1) ≤ drOptFn C := by
        rw [← hC_eq, drOptFn_def]
        linarith
      rw [hval_rot, h1]
      exact (h2.trans hF_bound).trans (drOptFn_le_davieReedsVal hC0)

/-- **Lemma 4.3 (upper bound)**:
`val(A_{DR}) ≤ 4 φ(C*)^2 - λ* (4 Φ(-C*) - 1)` for every dimension `n`. -/
theorem operatorVal_davieReedsOp_le (n : ℕ) :
    operatorVal (davieReedsOp n) ≤ davieReedsVal := by
  refine csSup_le (operatorVal_set_nonempty (davieReedsOp n)) ?_
  rintro r ⟨f, g, hf, hg, hf1, hg1, rfl⟩
  exact operatorBilin_davieReedsOp_le_of_isSignFunction n ⟨hf, hf1⟩ ⟨hg, hg1⟩

/-- **Lemma 4.3 (exact value)**: For every `n ≥ 1`,
`val(A_{DR}) = 4 φ(C*)^2 - λ* (4 Φ(-C*) - 1) = davieReedsVal`. -/
theorem operatorVal_davieReedsOp_eq (n : ℕ) [NeZero n] :
    operatorVal (davieReedsOp n) = davieReedsVal :=
  le_antisymm (operatorVal_davieReedsOp_le n) (davieReedsVal_le_operatorVal_davieReedsOp n)

private theorem ae_sign_of_abs_hermiteOneCoeff_eq (m : ℕ)
    {f₁ g₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf₁ : IsSignFunction (m + 1) f₁) (hg₁ : IsSignFunction (m + 1) g₁)
    {σ₁ : ℝ}
    (hσ_def : σ₁ = hermiteOneCoeff (m + 1)
      (boundedMeasurableToLpTwo (m + 1) f₁ hf₁.1 hf₁.abs_le_one) 0)
    (hμ_def : σ₁ = hermiteOneCoeff (m + 1)
      (boundedMeasurableToLpTwo (m + 1) g₁ hg₁.1 hg₁.abs_le_one) 0)
    (habs_σ : |σ₁| = 2 * phi cStar)
    (hexp_eq : ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
      |x 0| * {x | f₁ x = g₁ x}.indicator (fun _ ↦ (1 : ℝ)) x
      ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) = 2 * phi cStar)
    (hae_S₁ : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))),
      x ∈ {x : EuclideanSpace ℝ (Fin (m + 1)) | f₁ x = g₁ x} ↔ cStar ≤ |x 0|) :
    ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))),
      cStar ≤ |x 0| →
        f₁ x = (if 0 ≤ σ₁ then (1 : ℝ) else -1) * (if 0 ≤ x 0 then 1 else -1) ∧
        g₁ x = (if 0 ≤ σ₁ then (1 : ℝ) else -1) * (if 0 ≤ x 0 then 1 else -1) := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))
  let S₁ := {x : EuclideanSpace ℝ (Fin (m + 1)) | f₁ x = g₁ x}
  let signVal : ℝ := if 0 ≤ σ₁ then 1 else -1
  have hS₁_meas : MeasurableSet S₁ := measurableSet_eq_fun hf₁.1 hg₁.1
  have hi0 : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ |x 0|) γ := by
    have h1 : Integrable (fun t : ℝ ↦ |t|) (gaussianReal 0 1) :=
      (by simpa using TauCeti.integrable_pow_gaussianReal 0 1 1 :
        Integrable (fun t : ℝ ↦ t) (gaussianReal 0 1)).abs
    exact (measurePreserving_coord_zero m).integrable_comp_of_integrable h1
  have hσ_int : σ₁ = ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
      x 0 * ((f₁ x + g₁ x) / 2) ∂γ := by
    have hσf : σ₁ = ∫ x : EuclideanSpace ℝ (Fin (m + 1)), x 0 * f₁ x ∂γ := by
      rw [hσ_def, hermiteOneCoeff_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_boundedMeasurableToLpTwo (m + 1) f₁ hf₁.1 hf₁.abs_le_one]
        with x hfx
      rw [hfx]
    have hμg : σ₁ = ∫ x : EuclideanSpace ℝ (Fin (m + 1)), x 0 * g₁ x ∂γ := by
      rw [hμ_def, hermiteOneCoeff_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_boundedMeasurableToLpTwo (m + 1) g₁ hg₁.1 hg₁.abs_le_one]
        with x hgx
      rw [hgx]
    have hi_f : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x 0 * f₁ x) γ :=
      hi0.mono' (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.measurable.mul
        hf₁.1).aestronglyMeasurable) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hf₁.abs_le_one x))
    have hi_g : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x 0 * g₁ x) γ :=
      hi0.mono' (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.measurable.mul
        hg₁.1).aestronglyMeasurable) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hg₁.abs_le_one x))
    have hσf' : σ₁ / 2 = (∫ x : EuclideanSpace ℝ (Fin (m + 1)), x 0 * f₁ x ∂γ) / 2 :=
      congrArg (· / 2) hσf
    have hμg' : σ₁ / 2 = (∫ x : EuclideanSpace ℝ (Fin (m + 1)), x 0 * g₁ x ∂γ) / 2 :=
      congrArg (· / 2) hμg
    calc σ₁ = σ₁ / 2 + σ₁ / 2 := (add_halves σ₁).symm
      _ = (∫ x : EuclideanSpace ℝ (Fin (m + 1)), x 0 * f₁ x ∂γ) / 2 +
          (∫ x : EuclideanSpace ℝ (Fin (m + 1)), x 0 * g₁ x ∂γ) / 2 :=
        congrArg₂ (· + ·) hσf' hμg'
      _ = ((∫ x : EuclideanSpace ℝ (Fin (m + 1)), x 0 * f₁ x ∂γ) +
          (∫ x : EuclideanSpace ℝ (Fin (m + 1)), x 0 * g₁ x ∂γ)) / 2 := (add_div _ _ _).symm
      _ = ∫ x : EuclideanSpace ℝ (Fin (m + 1)), x 0 * ((f₁ x + g₁ x) / 2) ∂γ := by
        rw [← integral_add hi_f hi_g, ← integral_div]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        ring
  have hi1 : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x) γ := by
    have hcomp : (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x) =
        S₁.indicator (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ |x 0|) := by
      ext x; simp [Set.indicator_apply]
    rw [hcomp]; exact hi0.indicator hS₁_meas
  have hi2 : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      signVal * (x 0 * ((f₁ x + g₁ x) / 2))) γ := by
    refine (hi0.const_mul |signVal|).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact (measurable_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.measurable.mul
          ((hf₁.1.add hg₁.1).div_const 2))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hfg1 : |(f₁ x + g₁ x) / 2| ≤ 1 := by
        rcases hf₁.2 x with hf' | hf' <;> rcases hg₁.2 x with hg' | hg' <;>
          simp [hf', hg']
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) hfg1)
        (abs_nonneg signVal)
  have hdiff_zero : ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
      (|x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x -
        signVal * (x 0 * ((f₁ x + g₁ x) / 2))) ∂γ = 0 := by
    rw [integral_sub hi1 hi2, integral_const_mul, hexp_eq, ← hσ_int]
    dsimp only [signVal]
    by_cases hσ0 : 0 ≤ σ₁
    · rw [abs_of_nonneg hσ0] at habs_σ
      simp only [hσ0, ↓reduceIte, one_mul]
      exact sub_eq_zero.2 habs_σ.symm
    · push Not at hσ0
      rw [abs_of_neg hσ0] at habs_σ
      simp only [not_le.2 hσ0, ↓reduceIte, neg_mul, one_mul, sub_neg_eq_add]
      rw [← habs_σ]
      exact neg_add_cancel σ₁
  have hnonneg_pt : ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
      0 ≤ |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x -
        signVal * (x 0 * ((f₁ x + g₁ x) / 2)) := by
    intro x
    have habs_s : |signVal| = 1 := by dsimp only [signVal]; split_ifs <;> norm_num
    have hle_rhs : signVal * (x 0 * ((f₁ x + g₁ x) / 2)) ≤
        |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x := by
      by_cases hxS : x ∈ S₁
      · have hfg : (f₁ x + g₁ x) / 2 = f₁ x := by
          have h := hxS
          dsimp only [S₁] at h
          rw [Set.mem_ofPred_eq] at h
          rw [h, add_self_div_two]
        have habs_f : |f₁ x| = 1 := by rcases hf₁.2 x with h | h <;> simp [h]
        calc signVal * (x 0 * ((f₁ x + g₁ x) / 2))
            ≤ |signVal * (x 0 * ((f₁ x + g₁ x) / 2))| := le_abs_self _
          _ = |signVal| * (|x 0| * |(f₁ x + g₁ x) / 2|) := by rw [abs_mul, abs_mul]
          _ = |x 0| := by rw [habs_s, hfg, habs_f, one_mul, mul_one]
          _ = |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x := by simp [hxS]
      · have hneq : f₁ x ≠ g₁ x := hxS
        have havg0 : (f₁ x + g₁ x) / 2 = 0 := by
          rcases hf₁.2 x with h1 | h1 <;> rcases hg₁.2 x with h2 | h2
          · exact absurd (h1.trans h2.symm) hneq
          · rw [h1, h2]; norm_num
          · rw [h1, h2]; norm_num
          · exact absurd (h1.trans h2.symm) hneq
        simp [hxS, havg0]
    exact sub_nonneg.2 hle_rhs
  have hae_zero := (integral_eq_zero_iff_of_nonneg hnonneg_pt (hi1.sub hi2)).1 hdiff_zero
  filter_upwards [hae_zero, hae_S₁] with x hzx hSx hc_le
  have hxS : f₁ x = g₁ x := hSx.2 hc_le
  have hc_pos : 0 < cStar := cStar_pos
  have hx0_ne : x 0 ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hc_le
    exact not_lt_of_ge hc_le hc_pos
  simp only [S₁, Set.mem_ofPred_eq, hxS, Set.indicator_of_mem, mul_one, Pi.zero_apply,
    sub_eq_zero] at hzx
  have havg_fg : (g₁ x + g₁ x) / 2 = f₁ x := (add_self_div_two (g₁ x)).trans hxS.symm
  rw [havg_fg] at hzx
  dsimp only [signVal] at hzx ⊢
  by_cases hx0_pos : 0 ≤ x 0
  · rw [abs_of_nonneg hx0_pos] at hzx
    by_cases hσ0 : 0 ≤ σ₁
    · simp only [hσ0, hx0_pos, ↓reduceIte, one_mul] at hzx ⊢
      have hf_eq1 : f₁ x = 1 :=
        mul_left_cancel₀ hx0_ne (hzx.symm.trans (mul_one (x 0)).symm)
      exact ⟨hf_eq1, hxS.symm.trans hf_eq1⟩
    · simp only [hσ0, hx0_pos, ↓reduceIte, neg_mul, one_mul] at hzx ⊢
      have hmul : x 0 * f₁ x = x 0 * (-1) := by
        calc x 0 * f₁ x = -(-(x 0 * f₁ x)) := (neg_neg _).symm
          _ = -(x 0) := by rw [← hzx]
          _ = x 0 * (-1) := (mul_neg_one (x 0)).symm
      have hf_eqm1 : f₁ x = -1 := mul_left_cancel₀ hx0_ne hmul
      exact ⟨hf_eqm1, hxS.symm.trans hf_eqm1⟩
  · have hx0_neg : x 0 < 0 := lt_of_not_ge hx0_pos
    rw [abs_of_neg hx0_neg] at hzx
    by_cases hσ0 : 0 ≤ σ₁
    · simp only [hσ0, hx0_pos, ↓reduceIte, one_mul, mul_neg_one] at hzx ⊢
      have hf_eqm1 : f₁ x = -1 :=
        mul_left_cancel₀ hx0_ne (hzx.symm.trans (mul_neg_one (x 0)).symm)
      exact ⟨hf_eqm1, hxS.symm.trans hf_eqm1⟩
    · simp only [hσ0, hx0_pos, ↓reduceIte, neg_mul, one_mul, mul_neg_one, neg_neg] at hzx ⊢
      have hf_eq1 : f₁ x = 1 :=
        mul_left_cancel₀ hx0_ne ((neg_inj.1 hzx).symm.trans (mul_one (x 0)).symm)
      exact ⟨hf_eq1, hxS.symm.trans hf_eq1⟩

private theorem isDrAlignedStripPair_of_ae_pos (m : ℕ)
    {f g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {σ : ℝ}
    (hf : IsSignFunction (m + 1) f) (hg : IsSignFunction (m + 1) g)
    (hσ0 : 0 ≤ σ)
    (hae_S : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))),
      x ∈ {x : EuclideanSpace ℝ (Fin (m + 1)) | f x = g x} ↔ cStar ≤ |x 0|)
    (hae_st : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))),
      cStar ≤ |x 0| →
        f x = (if 0 ≤ σ then (1 : ℝ) else -1) * (if 0 ≤ x 0 then 1 else -1) ∧
        g x = (if 0 ≤ σ then (1 : ℝ) else -1) * (if 0 ≤ x 0 then 1 else -1)) :
    IsDrAlignedStripPair (m + 1) f g := by
  refine ⟨hf, hg, ?_⟩
  filter_upwards [hae_st, hae_S] with x hst hSx
  have hc : 0 < cStar := cStar_pos
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 h4 ↦ ?_⟩
  · have habs : cStar ≤ |x 0| := h1.trans (le_abs_self _)
    have h := hst habs
    have hx0_nonneg : 0 ≤ x 0 := hc.le.trans h1
    simp only [hσ0, hx0_nonneg, ↓reduceIte, one_mul] at h
    exact h
  · have habs : cStar ≤ |x 0| := le_abs.2 (Or.inr (by linarith only [h2]))
    have h := hst habs
    have hx0_not_nonneg : ¬(0 ≤ x 0) := not_le.2 (by linarith only [h2, hc])
    simp only [hσ0, hx0_not_nonneg, ↓reduceIte, one_mul] at h
    exact h
  · have habs : ¬(cStar ≤ |x 0|) := not_le.2 (abs_lt.2 ⟨h3, h4⟩)
    have hneq : f x ≠ g x := fun heq ↦ habs (hSx.1 heq)
    rcases hf.2 x with hfx | hfx <;> rcases hg.2 x with hgx | hgx
    · exact absurd (hfx.trans hgx.symm) hneq
    · rw [hfx, hgx]; norm_num
    · rw [hfx, hgx]
    · exact absurd (hfx.trans hgx.symm) hneq

private theorem isDrAlignedStripPair_of_ae_neg (m : ℕ)
    {f g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {σ : ℝ}
    (hf : IsSignFunction (m + 1) f) (hg : IsSignFunction (m + 1) g)
    (hσ0 : ¬(0 ≤ σ))
    (hae_S : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))),
      x ∈ {x : EuclideanSpace ℝ (Fin (m + 1)) | f x = g x} ↔ cStar ≤ |x 0|)
    (hae_st : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))),
      cStar ≤ |x 0| →
        f x = (if 0 ≤ σ then (1 : ℝ) else -1) * (if 0 ≤ x 0 then 1 else -1) ∧
        g x = (if 0 ≤ σ then (1 : ℝ) else -1) * (if 0 ≤ x 0 then 1 else -1)) :
    IsDrAlignedStripPair (m + 1)
      (fun x ↦ f (orthogonalToLinearIsometryEquiv (reflectZeroOrthogonal m) x))
      (fun x ↦ g (orthogonalToLinearIsometryEquiv (reflectZeroOrthogonal m) x)) := by
  let R := reflectZeroOrthogonal m
  refine ⟨hf.comp_orthogonal R, hg.comp_orthogonal R, ?_⟩
  have hrefl_mp := measurePreserving_stdGaussian_equiv (orthogonalToLinearIsometryEquiv R)
  have hae_set : ∀ᵐ y ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))),
      y ∈ {x : EuclideanSpace ℝ (Fin (m + 1)) | f x = g x} ↔ y ∈ drStripSet (m + 1) cStar := by
    filter_upwards [hae_S] with y hy
    rw [mem_drStripSet]
    exact hy
  filter_upwards [hrefl_mp.quasiMeasurePreserving.ae hae_set,
    hrefl_mp.quasiMeasurePreserving.ae hae_st] with x hnot hst
  let y := orthogonalToLinearIsometryEquiv R x
  have hy0 : y 0 = -(x 0) := reflectZeroOrthogonal_apply_zero m x
  have hSy : y ∈ {x : EuclideanSpace ℝ (Fin (m + 1)) | f x = g x} ↔ cStar ≤ |y 0| := by
    have h : y ∈ {x : EuclideanSpace ℝ (Fin (m + 1)) | f x = g x} ↔
        y ∈ drStripSet (m + 1) cStar := hnot
    rw [mem_drStripSet] at h
    exact h
  have hc : 0 < cStar := cStar_pos
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 h4 ↦ ?_⟩
  · have habs : cStar ≤ |y 0| := by rw [hy0, abs_neg]; exact h1.trans (le_abs_self _)
    have h := hst habs
    rw [hy0] at h
    simp only [hσ0, show ¬(0 ≤ -(x 0)) by linarith only [h1, hc], ↓reduceIte,
      neg_mul, one_mul, neg_neg] at h
    exact h
  · have habs : cStar ≤ |y 0| := by
      rw [hy0, abs_neg]; exact le_abs.2 (Or.inr (by linarith only [h2]))
    have h := hst habs
    rw [hy0] at h
    simp only [hσ0, show 0 ≤ -(x 0) by linarith only [h2, hc], ↓reduceIte,
      mul_one] at h
    exact h
  · have habs : ¬(cStar ≤ |y 0|) := by
      rw [hy0, abs_neg]
      exact not_le.2 (abs_lt.2 ⟨h3, h4⟩)
    have hneq : f y ≠ g y := fun heq ↦ habs (hSy.1 heq)
    rcases hf.2 y with hfy | hfy <;> rcases hg.2 y with hgy | hgy
    · exact absurd (hfy.trans hgy.symm) hneq
    · rw [hfy, hgy]; norm_num
    · rw [hfy, hgy]
    · exact absurd (hfy.trans hgy.symm) hneq

private theorem dr_optimal_aligned_params (m : ℕ)
    {f₁ g₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf₁ : IsSignFunction (m + 1) f₁) (hg₁ : IsSignFunction (m + 1) g₁)
    (horth₁ : ∀ i : Fin m, hermiteOneCoeff (m + 1)
      (boundedMeasurableToLpTwo (m + 1) f₁ hf₁.1 hf₁.abs_le_one) i.succ = 0)
    (hval₁ : operatorBilin (davieReedsOp (m + 1)) f₁ g₁ hf₁.1 hf₁.abs_le_one =
      davieReedsVal) :
    let σ₁ := hermiteOneCoeff (m + 1)
      (boundedMeasurableToLpTwo (m + 1) f₁ hf₁.1 hf₁.abs_le_one) 0
    let μ₁ := hermiteOneCoeff (m + 1)
      (boundedMeasurableToLpTwo (m + 1) g₁ hg₁.1 hg₁.abs_le_one) 0
    let S₁ := {x : EuclideanSpace ℝ (Fin (m + 1)) | f₁ x = g₁ x}
    σ₁ = μ₁ ∧
    |σ₁| = 2 * phi cStar ∧
    (∫ x : EuclideanSpace ℝ (Fin (m + 1)),
      |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x
      ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) = 2 * phi cStar) ∧
    (∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))),
      x ∈ S₁ ↔ cStar ≤ |x 0|) := by
  intro σ₁ μ₁ S₁
  let γ := stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))
  obtain ⟨h1, h2, h3⟩ := davieReeds_quad_chain m hf₁ hg₁ horth₁
  have hS₁_meas : MeasurableSet S₁ := measurableSet_eq_fun hf₁.1 hg₁.1
  have hγS₁_pos : 0 < γ.real S₁ := by
    by_contra hle
    have hzero : γ.real S₁ = 0 := le_antisymm (not_lt.1 hle) measureReal_nonneg
    have hS₁_null : γ S₁ = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top γ S₁)).1 hzero
    have hint0 : ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
        |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x ∂γ = 0 := by
      have hae0 : (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
          |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x) =ᵐ[γ] 0 := by
        have hnot : ∀ᵐ x ∂γ, x ∉ S₁ := ae_iff.2 (by simpa using hS₁_null)
        filter_upwards [hnot] with x hx
        simp [hx]
      rw [integral_congr_ae hae0]
      simp
    rw [hint0] at h3
    have havg0 : (σ₁ + μ₁) / 2 = 0 := abs_nonpos_iff.1 h3
    have hsq0 : ((σ₁ + μ₁) / 2) ^ 2 = 0 := by rw [havg0]; ring
    rw [hval₁] at h1
    rw [← h1, hzero, hsq0] at h2
    linarith [h2, lambdaStar_le, davieReedsVal_ge]
  have hγS₁_le1 : γ.real S₁ ≤ 1 := by
    have h := measureReal_mono (μ := γ) (Set.subset_univ S₁) (measure_ne_top γ _)
    simpa [Measure.real_def, measure_univ] using h
  obtain ⟨C, hC0, hC_eq⟩ := exists_nonneg_two_mul_Phi_neg_eq hγS₁_pos hγS₁_le1
  have hmeas_eq : γ.real S₁ = γ.real (drStripSet (m + 1) C) := by
    rw [stdGaussian_real_drStripSet m hC0, hC_eq]
  have hexp_le : ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
      |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x ∂γ ≤ 2 * phi C := by
    have hbt := bathtub_identity m C hS₁_meas
    have hnonneg : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
        |C - (|x 0|)| * (symmDiff S₁ (drStripSet (m + 1) C)).indicator
          (fun _ ↦ (1 : ℝ)) x ∂γ :=
      integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    rw [hmeas_eq, integral_abs_coord_zero_mul_drStripSet m hC0] at hbt
    linarith
  have hsq_le : ((σ₁ + μ₁) / 2) ^ 2 ≤ (2 * phi C) ^ 2 := by
    have htot := h3.trans hexp_le
    rw [← sq_abs]
    nlinarith [abs_nonneg ((σ₁ + μ₁) / 2)]
  have hF_bound : ((σ₁ + μ₁) / 2) ^ 2 -
      lambdaStar * (2 * γ.real S₁ - 1) ≤ drOptFn C := by
    rw [← hC_eq, drOptFn_def]
    linarith
  have hF_eq : drOptFn C = davieReedsVal :=
    le_antisymm (drOptFn_le_davieReedsVal hC0) (by rw [← hval₁, h1]; exact h2.trans hF_bound)
  have hC_eq_cStar : C = cStar := by
    have hstab := calculus_stability hC0 le_rfl (by norm_num)
      (by rw [sub_zero, drOptFn_cStar, ← hF_eq])
    simpa [sub_eq_zero] using hstab
  subst hC_eq_cStar
  have h1_fold : operatorBilin (davieReedsOp (m + 1)) f₁ g₁ hf₁.1 hf₁.abs_le_one =
      σ₁ * μ₁ - lambdaStar * (2 * γ.real S₁ - 1) := h1
  have hprod_eq : σ₁ * μ₁ = 4 * phi cStar ^ 2 := by
    rw [← hval₁, h1_fold, ← hC_eq, drOptFn_def] at hF_eq
    linarith
  have hσ_eq_μ : σ₁ = μ₁ := by
    have hcs_eq : σ₁ * μ₁ = ((σ₁ + μ₁) / 2) ^ 2 := by
      have hle : σ₁ * μ₁ ≤ ((σ₁ + μ₁) / 2) ^ 2 := by nlinarith [sq_nonneg (σ₁ - μ₁)]
      have hge : ((σ₁ + μ₁) / 2) ^ 2 ≤ σ₁ * μ₁ := by
        linarith [hsq_le, hprod_eq, show (2 * phi cStar) ^ 2 = 4 * phi cStar ^ 2 by ring]
      exact le_antisymm hle hge
    nlinarith [sq_nonneg (σ₁ - μ₁)]
  have hexp_eq : ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
      |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x ∂γ = 2 * phi cStar := by
    have hge : 2 * phi cStar ≤ ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
        |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x ∂γ := by
      have hsq_eq : ((σ₁ + μ₁) / 2) ^ 2 = (2 * phi cStar) ^ 2 := by
        rw [← hσ_eq_μ] at hprod_eq ⊢
        linarith [show (2 * phi cStar) ^ 2 = 4 * phi cStar ^ 2 by ring]
      have habs_eq : |(σ₁ + μ₁) / 2| = 2 * phi cStar := by
        have hp : 0 ≤ 2 * phi cStar := mul_nonneg (by norm_num) (phi_nonneg cStar)
        have ha : 0 ≤ |(σ₁ + μ₁) / 2| := abs_nonneg _
        nlinarith [sq_abs ((σ₁ + μ₁) / 2)]
      linarith
    exact le_antisymm hexp_le hge
  have hsymm_zero : γ.real (symmDiff S₁ (drStripSet (m + 1) cStar)) = 0 := by
    have hbt := bathtub_stability m cStar_pos.le le_rfl hS₁_meas hmeas_eq (by linarith)
    simp only [Real.sqrt_zero, mul_zero] at hbt
    exact le_antisymm hbt measureReal_nonneg
  have hsymm_null : γ (symmDiff S₁ (drStripSet (m + 1) cStar)) = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top γ _)).1 hsymm_zero
  have hae_S₁ : ∀ᵐ x ∂γ, x ∈ S₁ ↔ cStar ≤ |x 0| := by
    have hnot : ∀ᵐ x ∂γ, x ∉ symmDiff S₁ (drStripSet (m + 1) cStar) :=
      ae_iff.2 (by simpa using hsymm_null)
    filter_upwards [hnot] with x hx
    simp only [symmDiff_def, Set.mem_union, Set.mem_sdiff, not_or, not_and, not_not] at hx
    rw [mem_drStripSet] at hx
    exact ⟨hx.1, hx.2⟩
  have habs_σ : |σ₁| = 2 * phi cStar := by
    have hsq_eq : |σ₁| ^ 2 = (2 * phi cStar) ^ 2 := by
      rw [← hσ_eq_μ] at hprod_eq
      rw [sq_abs]
      linarith [hprod_eq, show (2 * phi cStar) ^ 2 = 4 * phi cStar ^ 2 by ring]
    have hp : 0 ≤ 2 * phi cStar := mul_nonneg (by norm_num) (phi_nonneg cStar)
    have ha : 0 ≤ |σ₁| := abs_nonneg σ₁
    nlinarith
  exact ⟨hσ_eq_μ, habs_σ, hexp_eq, hae_S₁⟩

private theorem exists_aligned_dr_strip_of_optimal (m : ℕ)
    {f g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf : IsSignFunction (m + 1) f) (hg : IsSignFunction (m + 1) g)
    (hopt : operatorBilin (davieReedsOp (m + 1)) f g hf.1 hf.abs_le_one = davieReedsVal) :
    ∃ (T₂ : Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
      (hf₂ : IsSignFunction (m + 1) (fun x ↦ f (orthogonalToLinearIsometryEquiv T₂ x))),
      IsDrAlignedStripPair (m + 1)
        (fun x ↦ f (orthogonalToLinearIsometryEquiv T₂ x))
        (fun x ↦ g (orthogonalToLinearIsometryEquiv T₂ x)) ∧
      ∀ i : Fin m,
        hermiteOneCoeff (m + 1)
          (boundedMeasurableToLpTwo (m + 1)
            (fun x ↦ f (orthogonalToLinearIsometryEquiv T₂ x)) hf₂.1 hf₂.abs_le_one)
          i.succ = 0 := by
  let fLp := boundedMeasurableToLpTwo (m + 1) f hf.1 hf.abs_le_one
  obtain ⟨T₁, hT₁⟩ := exists_orthogonal_hermiteProj_one_eq_smul_coord (m + 1) fLp
  let f₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun x ↦ f (orthogonalToLinearIsometryEquiv T₁ x)
  let g₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun x ↦ g (orthogonalToLinearIsometryEquiv T₁ x)
  have hf₁ : IsSignFunction (m + 1) f₁ := hf.comp_orthogonal T₁
  have hg₁ : IsSignFunction (m + 1) g₁ := hg.comp_orthogonal T₁
  let f₁Lp := boundedMeasurableToLpTwo (m + 1) f₁ hf₁.1 hf₁.abs_le_one
  have hrot_f₁ : f₁Lp = rotateLp (orthogonalToLinearIsometryEquiv T₁) fLp :=
    (rotateLp_boundedMeasurableToLpTwo (m + 1) (orthogonalToLinearIsometryEquiv T₁)
      hf.1 hf.abs_le_one).symm
  have horth₁ : ∀ i : Fin m, hermiteOneCoeff (m + 1) f₁Lp i.succ = 0 := by
    intro i
    rw [hrot_f₁]
    exact hT₁.2 i.succ (Fin.succ_ne_zero i)
  have hval₁ : operatorBilin (davieReedsOp (m + 1)) f₁ g₁ hf₁.1 hf₁.abs_le_one =
      davieReedsVal := by
    rw [← hopt, davieReedsOp_def,
      operatorBilin_hermiteGameOp_eq_hermiteGameVal (m + 1) drCoeffs bddAbove_abs_drCoeffs
        hf.1 hf.abs_le_one hg.1 hg.abs_le_one,
      operatorBilin_hermiteGameOp_eq_hermiteGameVal (m + 1) drCoeffs bddAbove_abs_drCoeffs
        hf₁.1 hf₁.abs_le_one hg₁.1 hg₁.abs_le_one]
    exact hermiteGameVal_comp_orthogonal_fn (m + 1) drCoeffs bddAbove_abs_drCoeffs T₁
      hf.1 hf.abs_le_one hg.1 hg.abs_le_one
  obtain ⟨hσ_eq_μ, habs_σ, hexp_eq, hae_S₁_std⟩ :=
    dr_optimal_aligned_params m hf₁ hg₁ horth₁ hval₁
  let σ₁ := hermiteOneCoeff (m + 1) f₁Lp 0
  have hae_f₁_strip :=
    ae_sign_of_abs_hermiteOneCoeff_eq m hf₁ hg₁ rfl hσ_eq_μ habs_σ hexp_eq hae_S₁_std
  by_cases hσ0 : 0 ≤ σ₁
  · have hstrip₁ : IsDrAlignedStripPair (m + 1) f₁ g₁ :=
      isDrAlignedStripPair_of_ae_pos m hf₁ hg₁ hσ0 hae_S₁_std hae_f₁_strip
    refine ⟨T₁, hf₁, ?_, ?_⟩
    · exact hstrip₁
    · exact horth₁
  · let R := reflectZeroOrthogonal m
    let T₂ := T₁ * R
    let f₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      fun x ↦ f (orthogonalToLinearIsometryEquiv T₂ x)
    let g₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      fun x ↦ g (orthogonalToLinearIsometryEquiv T₂ x)
    have hf₂ : IsSignFunction (m + 1) f₂ := hf.comp_orthogonal T₂
    have hg₂ : IsSignFunction (m + 1) g₂ := hg.comp_orthogonal T₂
    have hf₂_eq : f₂ = fun x ↦ f₁ (orthogonalToLinearIsometryEquiv R x) := funext fun x ↦ by
      simp [f₂, T₂, f₁, orthogonalToLinearIsometryEquiv_mul]
    have hg₂_eq : g₂ = fun x ↦ g₁ (orthogonalToLinearIsometryEquiv R x) := funext fun x ↦ by
      simp [g₂, T₂, g₁, orthogonalToLinearIsometryEquiv_mul]
    have hstrip₂ : IsDrAlignedStripPair (m + 1) f₂ g₂ := by
      rw [hf₂_eq, hg₂_eq]
      exact isDrAlignedStripPair_of_ae_neg m hf₁ hg₁ hσ0 hae_S₁_std hae_f₁_strip
    let f₂Lp := boundedMeasurableToLpTwo (m + 1) f₂ hf₂.1 hf₂.abs_le_one
    have horth₂ : ∀ i : Fin m, hermiteOneCoeff (m + 1) f₂Lp i.succ = 0 := by
      intro i
      have hrot_refl : f₂Lp = rotateLp (orthogonalToLinearIsometryEquiv R) f₁Lp := by
        dsimp only [f₁Lp]
        rw [rotateLp_boundedMeasurableToLpTwo (m + 1)
          (orthogonalToLinearIsometryEquiv R) hf₁.1 hf₁.abs_le_one]
        refine Lp.ext ?_
        filter_upwards [coeFn_boundedMeasurableToLpTwo (m + 1) f₂ hf₂.1 hf₂.abs_le_one,
          coeFn_boundedMeasurableToLpTwo (m + 1)
            (f₁ ∘ orthogonalToLinearIsometryEquiv R)
            (hf₁.1.comp (orthogonalToLinearIsometryEquiv R).continuous.measurable)
            (fun x ↦ hf₁.abs_le_one _)] with x ha hb
        rw [ha, hb]
        simp [hf₂_eq]
      let γ := stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))
      have hrefl_mp := measurePreserving_stdGaussian_equiv (orthogonalToLinearIsometryEquiv R)
      rw [hrot_refl, hermiteOneCoeff_def,
        ← hrefl_mp.integral_comp
          (orthogonalToLinearIsometryEquiv R).toHomeomorph.measurableEmbedding
          (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
            z i.succ * (rotateLp (orthogonalToLinearIsometryEquiv R) f₁Lp) z)]
      have hcongr : ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
          (orthogonalToLinearIsometryEquiv R x) i.succ *
            (rotateLp (orthogonalToLinearIsometryEquiv R) f₁Lp)
              (orthogonalToLinearIsometryEquiv R x) ∂γ =
          ∫ x : EuclideanSpace ℝ (Fin (m + 1)), x i.succ * f₁Lp x ∂γ := by
        refine integral_congr_ae ?_
        have hinv : ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
            orthogonalToLinearIsometryEquiv R (orthogonalToLinearIsometryEquiv R x) = x := by
          intro x
          ext j
          cases j using Fin.cases with
          | zero =>
            rw [reflectZeroOrthogonal_apply_zero, reflectZeroOrthogonal_apply_zero, neg_neg]
          | succ k =>
            rw [reflectZeroOrthogonal_apply_succ, reflectZeroOrthogonal_apply_succ]
        filter_upwards [hrefl_mp.quasiMeasurePreserving.ae_eq_comp
          (coeFn_rotateLp (orthogonalToLinearIsometryEquiv R) f₁Lp)] with x hx
        have hx' : (rotateLp (orthogonalToLinearIsometryEquiv R) f₁Lp)
            (orthogonalToLinearIsometryEquiv R x) =
            f₁Lp (orthogonalToLinearIsometryEquiv R
              (orthogonalToLinearIsometryEquiv R x)) := hx
        rw [hx', hinv, reflectZeroOrthogonal_apply_succ]
      rw [hcongr, ← hermiteOneCoeff_def]
      exact horth₁ i
    exact ⟨T₂, hf₂, hstrip₂, horth₂⟩

/-- **Lemma 3.2**: `f̃, g̃ : ℝ^n → {±1}` are Davie–Reeds optimal
if and only if there exists `T ∈ O(n)` such that `(f̃ ∘ T, g̃ ∘ T)` is an axis-aligned
Davie–Reeds strip pair whose closed-strip restriction `h(x) = (f̃ ∘ T)(x) 1_{|x_0| ≤ C*}`
satisfies `Π_1 h = 0`. -/
theorem isDrOptimal_iff (n : ℕ) [NeZero n]
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsDrOptimal n f g ↔
      ∃ (T : Matrix.orthogonalGroup (Fin n) ℝ)
        (hfT : IsSignFunction n (fun x ↦ f (orthogonalToLinearIsometryEquiv T x))),
        IsDrAlignedStripPair n
          (fun x ↦ f (orthogonalToLinearIsometryEquiv T x))
          (fun x ↦ g (orthogonalToLinearIsometryEquiv T x)) ∧
        hermiteProj n 1
          (boundedMeasurableToLpTwo n
            (drStripInnerClosed n (fun x ↦ f (orthogonalToLinearIsometryEquiv T x)))
            (measurable_drStripInnerClosed hfT.1)
            (abs_drStripInnerClosed_le_one hfT.abs_le_one)) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  let γ := stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))
  have hnull_pos : γ {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 = cStar} = 0 := by
    have h1d : (gaussianReal 0 1) {cStar} = 0 := by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ (measurableSet_singleton cStar), lintegral_singleton]
      simp
    have hpre : {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 = cStar} =
        (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x 0) ⁻¹' {cStar} := rfl
    rw [hpre, (measurePreserving_coord_zero m).measure_preimage
      (measurableSet_singleton cStar).nullMeasurableSet, h1d]
  have hnull_neg : γ {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 = -cStar} = 0 := by
    have h1d : (gaussianReal 0 1) {-cStar} = 0 := by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ (measurableSet_singleton (-cStar)), lintegral_singleton]
      simp
    have hpre : {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 = -cStar} =
        (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x 0) ⁻¹' {-cStar} := rfl
    rw [hpre, (measurePreserving_coord_zero m).measure_preimage
      (measurableSet_singleton (-cStar)).nullMeasurableSet, h1d]
  have hae_ne_pos : ∀ᵐ x ∂γ, x 0 ≠ cStar :=
    ae_iff.2 (by simpa [not_not] using hnull_pos)
  have hae_ne_neg : ∀ᵐ x ∂γ, x 0 ≠ -cStar :=
    ae_iff.2 (by simpa [not_not] using hnull_neg)
  constructor
  · rintro ⟨hf, hg, hopt⟩
    rw [operatorVal_davieReedsOp_eq (m + 1)] at hopt
    obtain ⟨T₂, hf₂, hstrip₂, horth₂⟩ := exists_aligned_dr_strip_of_optimal m hf hg hopt
    let f₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      fun x ↦ f (orthogonalToLinearIsometryEquiv T₂ x)
    let g₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      fun x ↦ g (orthogonalToLinearIsometryEquiv T₂ x)
    have hg₂ : IsSignFunction (m + 1) g₂ := hg.comp_orthogonal T₂
    let f₂Lp := boundedMeasurableToLpTwo (m + 1) f₂ hf₂.1 hf₂.abs_le_one
    let g₂Lp := boundedMeasurableToLpTwo (m + 1) g₂ hg₂.1 hg₂.abs_le_one
    let uLp := boundedMeasurableToLpTwo (m + 1) (drStripOuter (m + 1))
      (measurable_drStripOuter (m + 1)) (abs_drStripOuter_le_one (m + 1))
    let hLp := boundedMeasurableToLpTwo (m + 1) (drStripInnerClosed (m + 1) f₂)
      (measurable_drStripInnerClosed hf₂.1) (abs_drStripInnerClosed_le_one hf₂.abs_le_one)
    have hf₂_decomp : f₂Lp = uLp + hLp := by
      ext1
      filter_upwards [coeFn_boundedMeasurableToLpTwo (m + 1) f₂ hf₂.1 hf₂.abs_le_one,
        coeFn_boundedMeasurableToLpTwo (m + 1) (drStripOuter (m + 1))
          (measurable_drStripOuter (m + 1)) (abs_drStripOuter_le_one (m + 1)),
        coeFn_boundedMeasurableToLpTwo (m + 1) (drStripInnerClosed (m + 1) f₂)
          (measurable_drStripInnerClosed hf₂.1) (abs_drStripInnerClosed_le_one hf₂.abs_le_one),
        Lp.coeFn_add uLp hLp, hstrip₂.2.2, hae_ne_pos, hae_ne_neg]
        with x hfx hux hhx hadd hst hnep hnen
      rw [hadd, Pi.add_apply, hfx, hux, hhx, drStripOuter_def, drStripInnerClosed_def]
      have hc : 0 < cStar := cStar_pos
      by_cases h1 : cStar ≤ x 0
      · have hgt : cStar < x 0 := lt_of_le_of_ne h1 hnep.symm
        simp only [h1, not_le.2 (hgt.trans_le (le_abs_self _)), ↓reduceIte, add_zero]
        exact (hst.1 h1).1
      · by_cases h2 : x 0 ≤ -cStar
        · have hlt : x 0 < -cStar := lt_of_le_of_ne h2 hnen
          have habs : cStar < |x 0| := lt_abs.2 (Or.inr (by linarith))
          simp only [h1, h2, not_le.2 habs, ↓reduceIte, add_zero]
          exact (hst.2.1 h2).1
        · have hlt1 : -cStar < x 0 := lt_of_not_ge h2
          have hlt2 : x 0 < cStar := lt_of_not_ge h1
          have habs : |x 0| ≤ cStar := (abs_lt.2 ⟨hlt1, hlt2⟩).le
          simp only [h1, h2, habs, ↓reduceIte, zero_add]
    have hg₂_decomp : g₂Lp = uLp - hLp := by
      ext1
      filter_upwards [coeFn_boundedMeasurableToLpTwo (m + 1) g₂ hg₂.1 hg₂.abs_le_one,
        coeFn_boundedMeasurableToLpTwo (m + 1) (drStripOuter (m + 1))
          (measurable_drStripOuter (m + 1)) (abs_drStripOuter_le_one (m + 1)),
        coeFn_boundedMeasurableToLpTwo (m + 1) (drStripInnerClosed (m + 1) f₂)
          (measurable_drStripInnerClosed hf₂.1) (abs_drStripInnerClosed_le_one hf₂.abs_le_one),
        Lp.coeFn_sub uLp hLp, hstrip₂.2.2, hae_ne_pos, hae_ne_neg]
        with x hgx hux hhx hsub hst hnep hnen
      rw [hsub, Pi.sub_apply, hgx, hux, hhx, drStripOuter_def, drStripInnerClosed_def]
      have hc : 0 < cStar := cStar_pos
      by_cases h1 : cStar ≤ x 0
      · have hgt : cStar < x 0 := lt_of_le_of_ne h1 hnep.symm
        simp only [h1, not_le.2 (hgt.trans_le (le_abs_self _)), ↓reduceIte, sub_zero]
        exact (hst.1 h1).2
      · by_cases h2 : x 0 ≤ -cStar
        · have hlt : x 0 < -cStar := lt_of_le_of_ne h2 hnen
          have habs : cStar < |x 0| := lt_abs.2 (Or.inr (by linarith))
          simp only [h1, h2, not_le.2 habs, ↓reduceIte, sub_zero]
          exact (hst.2.1 h2).2
        · have hlt1 : -cStar < x 0 := lt_of_not_ge h2
          have hlt2 : x 0 < cStar := lt_of_not_ge h1
          have habs : |x 0| ≤ cStar := (abs_lt.2 ⟨hlt1, hlt2⟩).le
          simp only [h1, h2, habs, ↓reduceIte, zero_sub]
          linarith [hst.2.2 hlt1 hlt2]
    have hval₂ : operatorBilin (davieReedsOp (m + 1)) f₂ g₂ hf₂.1 hf₂.abs_le_one =
        davieReedsVal := by
      rw [← hopt, davieReedsOp_def,
        operatorBilin_hermiteGameOp_eq_hermiteGameVal (m + 1) drCoeffs bddAbove_abs_drCoeffs
          hf.1 hf.abs_le_one hg.1 hg.abs_le_one,
        operatorBilin_hermiteGameOp_eq_hermiteGameVal (m + 1) drCoeffs bddAbove_abs_drCoeffs
          hf₂.1 hf₂.abs_le_one hg₂.1 hg₂.abs_le_one]
      exact hermiteGameVal_comp_orthogonal_fn (m + 1) drCoeffs bddAbove_abs_drCoeffs T₂
        hf.1 hf.abs_le_one hg.1 hg.abs_le_one
    obtain ⟨h1₂, h2₂, _⟩ := davieReeds_quad_chain m hf₂ hg₂ horth₂
    let σ₂ := hermiteOneCoeff (m + 1) f₂Lp 0
    let μ₂ := hermiteOneCoeff (m + 1) g₂Lp 0
    let S₂ := {x : EuclideanSpace ℝ (Fin (m + 1)) | f₂ x = g₂ x}
    have hS₂_ae : ∀ᵐ x ∂γ, x ∈ S₂ ↔ cStar ≤ |x 0| := by
      filter_upwards [hstrip₂.2.2, hae_ne_pos, hae_ne_neg] with x hst hnep hnen
      simp only [S₂, Set.mem_ofPred_eq]
      constructor
      · intro heq
        by_contra hlt
        push Not at hlt
        obtain ⟨hlt1, hlt2⟩ := abs_lt.1 hlt
        have hneg := hst.2.2 hlt1 hlt2
        change f₂ x = -g₂ x at hneg
        rcases (hf₂.2 x : f₂ x = 1 ∨ f₂ x = -1) with hfx | hfx <;> rcases hg₂.2 x with hgx | hgx
        · change f₂ x = 1 at hfx; rw [hfx, hgx] at hneg; norm_num at hneg
        · change f₂ x = 1 at hfx; rw [hfx, hgx] at heq; norm_num at heq
        · change f₂ x = -1 at hfx; rw [hfx, hgx] at heq; norm_num at heq
        · change f₂ x = -1 at hfx; rw [hfx, hgx] at hneg; norm_num at hneg
      · intro hc_le
        dsimp only [f₂, g₂]
        by_cases h1 : cStar ≤ x 0
        · rw [(hst.1 h1).1, (hst.1 h1).2]
        · have h2 : x 0 ≤ -cStar := by
            rcases le_abs.1 hc_le with ha | hb
            · exact absurd ha h1
            · linarith
          rw [(hst.2.1 h2).1, (hst.2.1 h2).2]
    have hγS₂ : γ.real S₂ = 2 * Phi (-cStar) := by
      rw [← stdGaussian_real_drStripSet m cStar_pos.le]
      refine measureReal_congr ?_
      filter_upwards [hS₂_ae] with x hx
      rw [mem_drStripSet]
      exact hx
    have hσ₂_eq_μ₂ : σ₂ = μ₂ := by
      have hle : σ₂ * μ₂ ≤ ((σ₂ + μ₂) / 2) ^ 2 := by nlinarith [sq_nonneg (σ₂ - μ₂)]
      have hge : ((σ₂ + μ₂) / 2) ^ 2 ≤ σ₂ * μ₂ := by
        have hsum_le : |(σ₂ + μ₂) / 2| ≤ 2 * phi cStar := by
          have h3₂ := (davieReeds_quad_chain m hf₂ hg₂ horth₂).2.2
          have hint_eq : ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
              |x 0| * S₂.indicator (fun _ ↦ (1 : ℝ)) x ∂γ =
              ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
              |x 0| * (drStripSet (m + 1) cStar).indicator (fun _ ↦ (1 : ℝ)) x ∂γ := by
            refine integral_congr_ae ?_
            filter_upwards [hS₂_ae] with x hx
            by_cases hc_le : cStar ≤ |x 0|
            · have hmem : x ∈ drStripSet (m + 1) cStar := (mem_drStripSet _ _ _).2 hc_le
              simp [hx.2 hc_le, hmem]
            · have hnotS : x ∉ S₂ := fun hm ↦ hc_le (hx.1 hm)
              have hnotD : x ∉ drStripSet (m + 1) cStar :=
                fun hm ↦ hc_le ((mem_drStripSet _ _ _).1 hm)
              simp [hnotS, hnotD]
          rw [hint_eq, integral_abs_coord_zero_mul_drStripSet m cStar_pos.le] at h3₂
          exact h3₂
        have hsq_le : ((σ₂ + μ₂) / 2) ^ 2 ≤ (2 * phi cStar) ^ 2 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg ((σ₂ + μ₂) / 2)]
        have h1₂' : operatorBilin (davieReedsOp (m + 1)) f₂ g₂ hf₂.1 hf₂.abs_le_one =
            σ₂ * μ₂ - lambdaStar * (2 * γ.real S₂ - 1) := h1₂
        have h2₂' : σ₂ * μ₂ - lambdaStar * (2 * γ.real S₂ - 1) ≤
            ((σ₂ + μ₂) / 2) ^ 2 - lambdaStar * (2 * γ.real S₂ - 1) := h2₂
        rw [hval₂] at h1₂'
        rw [← h1₂', hγS₂] at h2₂'
        rw [davieReedsVal_def] at h2₂'
        have hpoly : ((σ₂ + μ₂) / 2) ^ 2 = (2 * phi cStar) ^ 2 := by
          have h2₂'' : (2 * phi cStar) ^ 2 - lambdaStar * (4 * Phi (-cStar) - 1) ≤
              ((σ₂ + μ₂) / 2) ^ 2 - lambdaStar * (4 * Phi (-cStar) - 1) := by
            linear_combination h2₂'
          linarith
        have h1₂'' : 4 * phi cStar ^ 2 - lambdaStar * (4 * Phi (-cStar) - 1) =
            σ₂ * μ₂ - lambdaStar * (4 * Phi (-cStar) - 1) := by
          rw [davieReedsVal_def, hγS₂] at h1₂'
          linear_combination h1₂'
        linarith [show (2 * phi cStar) ^ 2 = 4 * phi cStar ^ 2 by ring]
      nlinarith [sq_nonneg (σ₂ - μ₂)]
    have hh_zero : hermiteProj (m + 1) 1 hLp = 0 := by
      have hnorm_sq : ‖hermiteProj (m + 1) 1 hLp‖ ^ 2 = 0 := by
        rw [norm_hermiteProj_one_sq, Fin.sum_univ_succ]
        have hsucc : ∀ i : Fin m, hermiteOneCoeff (m + 1) hLp i.succ = 0 := by
          intro i
          have hsub : hLp = f₂Lp - uLp := by
            rw [hf₂_decomp]
            abel
          rw [hsub, hermiteOneCoeff_def]
          have hcongr : ∫ x : EuclideanSpace ℝ (Fin (m + 1)), x i.succ * (f₂Lp - uLp) x ∂γ =
              (∫ x : EuclideanSpace ℝ (Fin (m + 1)), x i.succ * f₂Lp x ∂γ) -
              (∫ x : EuclideanSpace ℝ (Fin (m + 1)), x i.succ * uLp x ∂γ) := by
            have hLp1 : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x i.succ) γ :=
              ((measurePreserving_eval (fun _ : Fin (m + 1) ↦ (gaussianReal 0 1 : Measure ℝ))
                i.succ).comp (measurePreserving_toLp (m + 1)).symm).integrable_comp_of_integrable
                (by simpa using TauCeti.integrable_pow_gaussianReal 0 1 1 :
                  Integrable (fun t : ℝ ↦ t) (gaussianReal 0 1))
            have hi_f : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
                x i.succ * f₂Lp x) γ := by
              have hb : ∀ᵐ x ∂γ, ‖f₂Lp x‖ ≤ 1 := by
                filter_upwards [coeFn_boundedMeasurableToLpTwo (m + 1) f₂ hf₂.1 hf₂.abs_le_one]
                  with x hx
                rw [hx, Real.norm_eq_abs]
                exact hf₂.abs_le_one x
              exact (hLp1.bdd_mul (c := 1) (Lp.aestronglyMeasurable f₂Lp) hb).congr
                (ae_of_all _ fun x ↦ mul_comm _ _)
            have hi_u : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
                x i.succ * uLp x) γ := by
              have hb : ∀ᵐ x ∂γ, ‖uLp x‖ ≤ 1 := by
                filter_upwards [coeFn_boundedMeasurableToLpTwo (m + 1) (drStripOuter (m + 1))
                  (measurable_drStripOuter (m + 1)) (abs_drStripOuter_le_one (m + 1))]
                  with x hx
                rw [hx, Real.norm_eq_abs]
                exact abs_drStripOuter_le_one (m + 1) x
              exact (hLp1.bdd_mul (c := 1) (Lp.aestronglyMeasurable uLp) hb).congr
                (ae_of_all _ fun x ↦ mul_comm _ _)
            rw [← integral_sub hi_f hi_u]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_sub f₂Lp uLp] with x hx
            rw [hx, Pi.sub_apply, mul_sub]
          rw [hcongr, ← hermiteOneCoeff_def, ← hermiteOneCoeff_def, horth₂ i,
            hermiteOneCoeff_succ_eq_zero_of_eq_coord_zero m uLp
              (φ := fun t ↦ if cStar ≤ t then 1 else if t ≤ -cStar then -1 else 0)
              (coeFn_boundedMeasurableToLpTwo (m + 1) (drStripOuter (m + 1))
                (measurable_drStripOuter (m + 1)) (abs_drStripOuter_le_one (m + 1))) i,
            sub_zero]
        have h0 : hermiteOneCoeff (m + 1) hLp 0 = 0 := by
          have hsub : (2 : ℝ) • hLp = f₂Lp - g₂Lp := by
            rw [hf₂_decomp, hg₂_decomp]
            module
          have h2 : 2 * hermiteOneCoeff (m + 1) hLp 0 = σ₂ - μ₂ := by
            dsimp only [σ₂, μ₂]
            rw [hermiteOneCoeff_def, hermiteOneCoeff_def, hermiteOneCoeff_def]
            have hi0 : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x 0) γ :=
              ((measurePreserving_eval (fun _ : Fin (m + 1) ↦ (gaussianReal 0 1 : Measure ℝ))
                (0 : Fin (m + 1))).comp
                (measurePreserving_toLp (m + 1)).symm).integrable_comp_of_integrable
                (by simpa using TauCeti.integrable_pow_gaussianReal 0 1 1 :
                  Integrable (fun t : ℝ ↦ t) (gaussianReal 0 1))
            have hi_f : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
                x 0 * f₂Lp x) γ := by
              have hb : ∀ᵐ x ∂γ, ‖f₂Lp x‖ ≤ 1 := by
                filter_upwards [coeFn_boundedMeasurableToLpTwo (m + 1) f₂ hf₂.1 hf₂.abs_le_one]
                  with x hx
                rw [hx, Real.norm_eq_abs]
                exact hf₂.abs_le_one x
              exact (hi0.bdd_mul (c := 1) (Lp.aestronglyMeasurable f₂Lp) hb).congr
                (ae_of_all _ fun x ↦ mul_comm _ _)
            have hi_g : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
                x 0 * g₂Lp x) γ := by
              have hb : ∀ᵐ x ∂γ, ‖g₂Lp x‖ ≤ 1 := by
                filter_upwards [coeFn_boundedMeasurableToLpTwo (m + 1) g₂ hg₂.1 hg₂.abs_le_one]
                  with x hx
                rw [hx, Real.norm_eq_abs]
                exact hg₂.abs_le_one x
              exact (hi0.bdd_mul (c := 1) (Lp.aestronglyMeasurable g₂Lp) hb).congr
                (ae_of_all _ fun x ↦ mul_comm _ _)
            rw [← integral_const_mul, ← integral_sub hi_f hi_g]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_smul (2 : ℝ) hLp, Lp.coeFn_sub f₂Lp g₂Lp,
              Filter.EventuallyEq.of_eq (congrArg (⇑) hsub)] with x h1x h2x heq_x
            rw [h1x, Pi.smul_apply, smul_eq_mul, h2x, Pi.sub_apply] at heq_x
            calc 2 * (x 0 * hLp x) = x 0 * (2 * hLp x) := by ring
              _ = x 0 * (f₂Lp x - g₂Lp x) := by rw [heq_x]
              _ = x 0 * f₂Lp x - x 0 * g₂Lp x := mul_sub _ _ _
          linarith
        simp [h0, hsucc]
      have h0' : ‖hermiteProj (m + 1) 1 hLp‖ = 0 := by
        nlinarith [norm_nonneg (hermiteProj (m + 1) 1 hLp)]
      exact norm_eq_zero.1 h0'
    exact ⟨T₂, hf₂, hstrip₂, hh_zero⟩
  · rintro ⟨T, hfT, hstrip, hh_zero⟩
    let f' : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      fun x ↦ f (orthogonalToLinearIsometryEquiv T x)
    let g' : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      fun x ↦ g (orthogonalToLinearIsometryEquiv T x)
    have hf' : IsSignFunction (m + 1) f' := hstrip.1
    have hg' : IsSignFunction (m + 1) g' := hstrip.2.1
    have hf : IsSignFunction (m + 1) f := by
      have heq : f = fun x ↦ f' (orthogonalToLinearIsometryEquiv T⁻¹ x) := by
        ext x
        dsimp only [f']
        rw [← orthogonalToLinearIsometryEquiv_mul, mul_inv_cancel]
        congr 1
        ext j
        simp [orthogonalToLinearIsometryEquiv_apply, Matrix.one_apply]
      rw [heq]
      exact hf'.comp_orthogonal T⁻¹
    have hg : IsSignFunction (m + 1) g := by
      have heq : g = fun x ↦ g' (orthogonalToLinearIsometryEquiv T⁻¹ x) := by
        ext x
        dsimp only [g']
        rw [← orthogonalToLinearIsometryEquiv_mul, mul_inv_cancel]
        congr 1
        ext j
        simp [orthogonalToLinearIsometryEquiv_apply, Matrix.one_apply]
      rw [heq]
      exact hg'.comp_orthogonal T⁻¹
    refine ⟨hf, hg, ?_⟩
    have horth_eq : hermiteGameVal (m + 1) drCoeffs bddAbove_abs_drCoeffs
        (boundedMeasurableToLpTwo (m + 1) f hf.1 hf.abs_le_one)
        (boundedMeasurableToLpTwo (m + 1) g hg.1 hg.abs_le_one) =
        hermiteGameVal (m + 1) drCoeffs bddAbove_abs_drCoeffs
          (boundedMeasurableToLpTwo (m + 1) f' hf'.1 hf'.abs_le_one)
          (boundedMeasurableToLpTwo (m + 1) g' hg'.1 hg'.abs_le_one) :=
      (hermiteGameVal_comp_orthogonal_fn (m + 1) drCoeffs bddAbove_abs_drCoeffs T
        hf.1 hf.abs_le_one hg.1 hg.abs_le_one).symm
    rw [operatorVal_davieReedsOp_eq (m + 1), davieReedsOp_def,
      operatorBilin_hermiteGameOp_eq_hermiteGameVal (m + 1) drCoeffs bddAbove_abs_drCoeffs
        hf.1 hf.abs_le_one hg.1 hg.abs_le_one, horth_eq]
    let f'Lp := boundedMeasurableToLpTwo (m + 1) f' hf'.1 hf'.abs_le_one
    let g'Lp := boundedMeasurableToLpTwo (m + 1) g' hg'.1 hg'.abs_le_one
    let uLp := boundedMeasurableToLpTwo (m + 1) (drStripOuter (m + 1))
      (measurable_drStripOuter (m + 1)) (abs_drStripOuter_le_one (m + 1))
    let hLp := boundedMeasurableToLpTwo (m + 1) (drStripInnerClosed (m + 1) f')
      (measurable_drStripInnerClosed hf'.1) (abs_drStripInnerClosed_le_one hf'.abs_le_one)
    have hf'_decomp : f'Lp = uLp + hLp := by
      ext1
      filter_upwards [coeFn_boundedMeasurableToLpTwo (m + 1) f' hf'.1 hf'.abs_le_one,
        coeFn_boundedMeasurableToLpTwo (m + 1) (drStripOuter (m + 1))
          (measurable_drStripOuter (m + 1)) (abs_drStripOuter_le_one (m + 1)),
        coeFn_boundedMeasurableToLpTwo (m + 1) (drStripInnerClosed (m + 1) f')
          (measurable_drStripInnerClosed hf'.1) (abs_drStripInnerClosed_le_one hf'.abs_le_one),
        Lp.coeFn_add uLp hLp, hstrip.2.2, hae_ne_pos, hae_ne_neg]
        with x hfx hux hhx hadd hst hnep hnen
      rw [hadd, Pi.add_apply, hfx, hux, hhx, drStripOuter_def, drStripInnerClosed_def]
      have hc : 0 < cStar := cStar_pos
      by_cases h1 : cStar ≤ x 0
      · have hgt : cStar < x 0 := lt_of_le_of_ne h1 hnep.symm
        simp only [h1, not_le.2 (hgt.trans_le (le_abs_self _)), ↓reduceIte, add_zero]
        exact (hst.1 h1).1
      · by_cases h2 : x 0 ≤ -cStar
        · have hlt : x 0 < -cStar := lt_of_le_of_ne h2 hnen
          have habs : cStar < |x 0| := lt_abs.2 (Or.inr (by linarith))
          simp only [h1, h2, not_le.2 habs, ↓reduceIte, add_zero]
          exact (hst.2.1 h2).1
        · have hlt1 : -cStar < x 0 := lt_of_not_ge h2
          have hlt2 : x 0 < cStar := lt_of_not_ge h1
          have habs : |x 0| ≤ cStar := (abs_lt.2 ⟨hlt1, hlt2⟩).le
          simp only [h1, h2, habs, ↓reduceIte, zero_add]
    have hg'_decomp : g'Lp = uLp - hLp := by
      ext1
      filter_upwards [coeFn_boundedMeasurableToLpTwo (m + 1) g' hg'.1 hg'.abs_le_one,
        coeFn_boundedMeasurableToLpTwo (m + 1) (drStripOuter (m + 1))
          (measurable_drStripOuter (m + 1)) (abs_drStripOuter_le_one (m + 1)),
        coeFn_boundedMeasurableToLpTwo (m + 1) (drStripInnerClosed (m + 1) f')
          (measurable_drStripInnerClosed hf'.1) (abs_drStripInnerClosed_le_one hf'.abs_le_one),
        Lp.coeFn_sub uLp hLp, hstrip.2.2, hae_ne_pos, hae_ne_neg]
        with x hgx hux hhx hsub hst hnep hnen
      rw [hsub, Pi.sub_apply, hgx, hux, hhx, drStripOuter_def, drStripInnerClosed_def]
      have hc : 0 < cStar := cStar_pos
      by_cases h1 : cStar ≤ x 0
      · have hgt : cStar < x 0 := lt_of_le_of_ne h1 hnep.symm
        simp only [h1, not_le.2 (hgt.trans_le (le_abs_self _)), ↓reduceIte, sub_zero]
        exact (hst.1 h1).2
      · by_cases h2 : x 0 ≤ -cStar
        · have hlt : x 0 < -cStar := lt_of_le_of_ne h2 hnen
          have habs : cStar < |x 0| := lt_abs.2 (Or.inr (by linarith))
          simp only [h1, h2, not_le.2 habs, ↓reduceIte, sub_zero]
          exact (hst.2.1 h2).2
        · have hlt1 : -cStar < x 0 := lt_of_not_ge h2
          have hlt2 : x 0 < cStar := lt_of_not_ge h1
          have habs : |x 0| ≤ cStar := (abs_lt.2 ⟨hlt1, hlt2⟩).le
          simp only [h1, h2, habs, ↓reduceIte, zero_sub]
          linarith [hst.2.2 hlt1 hlt2]
    have hp1_f' : hermiteProj (m + 1) 1 f'Lp = hermiteProj (m + 1) 1 uLp := by
      rw [hf'_decomp, map_add, hh_zero, add_zero]
    have hp1_g' : hermiteProj (m + 1) 1 g'Lp = hermiteProj (m + 1) 1 uLp := by
      rw [hg'_decomp, map_sub, hh_zero, sub_zero]
    have hu_sq : ‖hermiteProj (m + 1) 1 uLp‖ ^ 2 = 4 * phi cStar ^ 2 := by
      rw [norm_hermiteProj_one_sq, Fin.sum_univ_succ]
      let φu : ℝ → ℝ := fun t ↦ if cStar ≤ t then (1 : ℝ) else if t ≤ -cStar then -1 else 0
      have hae_u : (⇑uLp : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[γ] fun x ↦ φu (x 0) :=
        coeFn_boundedMeasurableToLpTwo (m + 1) (drStripOuter (m + 1))
          (measurable_drStripOuter (m + 1)) (abs_drStripOuter_le_one (m + 1))
      have hsucc : ∀ i : Fin m, hermiteOneCoeff (m + 1) uLp i.succ = 0 := fun i ↦
        hermiteOneCoeff_succ_eq_zero_of_eq_coord_zero m uLp (φ := φu) hae_u i
      have hu0 : hermiteOneCoeff (m + 1) uLp 0 = 2 * phi cStar := by
        rw [hermiteOneCoeff_def]
        have hcongr : ∫ x : EuclideanSpace ℝ (Fin (m + 1)), x 0 * uLp x ∂γ =
            ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
              |x 0| * (drStripSet (m + 1) cStar).indicator (fun _ ↦ (1 : ℝ)) x ∂γ := by
          refine integral_congr_ae ?_
          filter_upwards [hae_u] with x hx
          rw [hx]
          dsimp only [φu]
          have hc : 0 < cStar := cStar_pos
          by_cases h1 : cStar ≤ x 0
          · have hmem : x ∈ drStripSet (m + 1) cStar :=
              (mem_drStripSet _ _ _).2 (h1.trans (le_abs_self _))
            rw [abs_of_nonneg (by linarith)]
            simp [h1, hmem]
          · by_cases h2 : x 0 ≤ -cStar
            · have hmem : x ∈ drStripSet (m + 1) cStar :=
                (mem_drStripSet _ _ _).2 (le_abs.2 (Or.inr (by linarith)))
              rw [abs_of_neg (by linarith)]
              simp [h1, h2, hmem]
            · have hlt1 : -cStar < x 0 := lt_of_not_ge h2
              have hlt2 : x 0 < cStar := lt_of_not_ge h1
              have hnotD : x ∉ drStripSet (m + 1) cStar :=
                fun hm ↦ not_le.2 (abs_lt.2 ⟨hlt1, hlt2⟩) ((mem_drStripSet _ _ _).1 hm)
              simp [h1, h2, hnotD]
        rw [hcongr, integral_abs_coord_zero_mul_drStripSet m cStar_pos.le]
      simp [hsucc, hu0]
      ring
    have hfg_eq : ⟪f'Lp, g'Lp⟫_ℝ = 4 * Phi (-cStar) - 1 := by
      let fSw := boundedMeasurableToLpTwo (m + 1) (drSquareWaveF (m + 1))
        (isSignFunction_drSquareWaveF (m + 1)).1
        (isSignFunction_drSquareWaveF (m + 1)).abs_le_one
      let gSw := boundedMeasurableToLpTwo (m + 1) (drSquareWaveG (m + 1))
        (isSignFunction_drSquareWaveG (m + 1)).1
        (isSignFunction_drSquareWaveG (m + 1)).abs_le_one
      have hinner_eq : ⟪f'Lp, g'Lp⟫_ℝ = ⟪fSw, gSw⟫_ℝ := by
        rw [L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_boundedMeasurableToLpTwo (m + 1) f' hf'.1 hf'.abs_le_one,
          coeFn_boundedMeasurableToLpTwo (m + 1) g' hg'.1 hg'.abs_le_one,
          coeFn_boundedMeasurableToLpTwo (m + 1) (drSquareWaveF (m + 1))
            (isSignFunction_drSquareWaveF (m + 1)).1
            (isSignFunction_drSquareWaveF (m + 1)).abs_le_one,
          coeFn_boundedMeasurableToLpTwo (m + 1) (drSquareWaveG (m + 1))
            (isSignFunction_drSquareWaveG (m + 1)).1
            (isSignFunction_drSquareWaveG (m + 1)).abs_le_one,
          hstrip.2.2, hae_ne_neg] with x hfx hgx hfsw hgsw hst hnen
        simp only [RCLike.inner_apply, conj_trivial]
        rw [hfx, hgx, hfsw, hgsw]
        dsimp only [f', g']
        rw [drSquareWaveF_def, drSquareWaveG_def]
        have hc : 0 < cStar := cStar_pos
        by_cases h1 : cStar ≤ x 0
        · rw [(hst.1 h1).1, (hst.1 h1).2]
          simp [show -cStar ≤ x 0 by linarith, h1]
        · by_cases h2 : x 0 ≤ -cStar
          · have hlt : x 0 < -cStar := lt_of_le_of_ne h2 hnen
            rw [(hst.2.1 h2).1, (hst.2.1 h2).2]
            simp [not_le.2 hlt, show ¬(cStar ≤ x 0) by linarith]
          · have hlt1 : -cStar < x 0 := lt_of_not_ge h2
            have hlt2 : x 0 < cStar := lt_of_not_ge h1
            rw [hst.2.2 hlt1 hlt2]
            simp only [hlt1.le, not_le.2 hlt2, ↓reduceIte]
            rcases hg.2 (orthogonalToLinearIsometryEquiv T x) with hgx' | hgx' <;> simp [hgx']
      rw [hinner_eq]
      exact inner_drSquareWave_eq m
    have hsum := hasSum_inner_hermiteGame (m + 1) drCoeffs bddAbove_abs_drCoeffs f'Lp g'Lp
    have hinner := hasSum_inner_hermiteProj (m + 1) f'Lp g'Lp
    have h1term : HasSum
        (fun k : ℕ ↦ (if k = 1 then (1 : ℝ) else 0) *
          ⟪hermiteProj (m + 1) k f'Lp, hermiteProj (m + 1) k g'Lp⟫_ℝ)
        (1 * ⟪hermiteProj (m + 1) 1 f'Lp, hermiteProj (m + 1) 1 g'Lp⟫_ℝ) := by
      simpa using (hasSum_single (1 : ℕ)
        (f := fun k : ℕ ↦ (if k = 1 then (1 : ℝ) else 0) *
          ⟪hermiteProj (m + 1) k f'Lp, hermiteProj (m + 1) k g'Lp⟫_ℝ)
        (fun k hk ↦ by simp [hk]))
    have hcomb := h1term.sub (hinner.mul_left lambdaStar)
    have hfun :
        (fun k : ℕ ↦ drCoeffs k * ⟪hermiteProj (m + 1) k f'Lp, hermiteProj (m + 1) k g'Lp⟫_ℝ) =
        fun k : ℕ ↦ (if k = 1 then (1 : ℝ) else 0) *
          ⟪hermiteProj (m + 1) k f'Lp, hermiteProj (m + 1) k g'Lp⟫_ℝ -
          lambdaStar * ⟪hermiteProj (m + 1) k f'Lp, hermiteProj (m + 1) k g'Lp⟫_ℝ := by
      ext k; rw [drCoeffs_def]; split_ifs <;> ring
    rw [hfun] at hsum
    rw [hermiteGameVal_def, hsum.unique hcomb, hp1_f', hp1_g', real_inner_self_eq_norm_sq,
      hu_sq, hfg_eq, davieReedsVal_def]
    ring

end DavieReedsValueAndOptimizers

end Papers.arxiv_2603_30039
