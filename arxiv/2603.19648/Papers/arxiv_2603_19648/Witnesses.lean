module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Chandak, Anuj Yadav, Ayfer Ozgur,
   Nicholas Bambos, "Heavy-Tailed and Long-Range Dependent Noise in Stochastic Approximation: A
   Finite-Time Analysis", arXiv:2603.19648 (v1), https://arxiv.org/abs/2603.19648. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19648.Applications

/-!
# Joint Intended-Domain Non-Vacuity Witnesses

Joint non-vacuity witnesses on nontrivial planar inner product spaces (`EuclideanSpace ℝ (Fin 2)`
and `PiLp 2 (fun _ : Fin 2 ↦ ℝ)`) verifying that all hypotheses of Theorems 1, 2, and 3 and
both Section 5 applications (SGD and gradient play) are simultaneously satisfied on genuine,
non-symmetric, anisotropic, non-potential instances with `0 < μ < L`, `0 < contractionFactor μ L`,
non-zero noise (`η 0 ≠ 0`), and non-zero initial error (`x₀ ≠ xStar`).

## Main declarations

* `Papers.arxiv_2603_19648.IsHeavyTailedNoise.smul_unit`,
  `Papers.arxiv_2603_19648.IsLRDNoise.smul_unit`: unit-vector embedding preserving
  heavy-tailed and long-range dependent noise into arbitrary real Hilbert spaces.
* `Papers.arxiv_2603_19648.witnessOp`, `Papers.arxiv_2603_19648.witnessRoot`,
  `Papers.arxiv_2603_19648.exists_nontrivial_sa_standard_witness`,
  `Papers.arxiv_2603_19648.exists_nontrivial_sa_heavy_witness`,
  `Papers.arxiv_2603_19648.exists_nontrivial_sa_lrd_witness`: joint non-vacuity witnesses for
  Theorems 1, 2, and 3 on a non-symmetric planar operator (`μ = 2 < L = 4`, `x^* = (1, -1)`).
* `Papers.arxiv_2603_19648.sgdObj`, `Papers.arxiv_2603_19648.sgdGrad`,
  `Papers.arxiv_2603_19648.sgdMin`,
  `Papers.arxiv_2603_19648.exists_nontrivial_sgd_witness`: joint non-vacuity witness for
  Section 5.1 SGD on an anisotropic `2`-strongly convex `3`-smooth quadratic objective with both
  heavy-tailed and LRD gradient noise.
* `Papers.arxiv_2603_19648.exists_nontrivial_gradientPlay_witness`: joint non-vacuity witness
  for Section 5.2 gradient play on `GameTheory.skewQuadraticPayoff` (`μ = 1 < L = √5 / 2`) with
  both heavy-tailed and LRD payoff-gradient noise.
-/

public section

namespace Papers.arxiv_2603_19648

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

/-! ### Unit-Vector Noise Lifting and Planar Helpers -/

section LiftingHelpers

/-- Scaling a real-valued `IsHeavyTailedNoise` sequence by a unit vector `e : H` (`‖e‖ = 1`)
produces an `H`-valued `IsHeavyTailedNoise` sequence with identical parameters `(p, σ)`. -/
theorem IsHeavyTailedNoise.smul_unit {Ω H : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace H]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [BorelSpace H]
    {η : ℕ → Ω → ℝ} {P : Measure Ω} {p σ : ℝ}
    (hη : IsHeavyTailedNoise η P p σ) {e : H} (he : ‖e‖ = 1) :
    IsHeavyTailedNoise (fun k ω ↦ η k ω • e) P p σ := by
  rcases isHeavyTailedNoise_iff.mp hη with ⟨hp₁, hp₂, hσ, hindep, hmeas, hmean, hinf, hmom⟩
  have he_nn : ‖e‖₊ = 1 :=
    NNReal.coe_inj.mp (by simpa only [NNReal.coe_one, coe_nnNorm] using he)
  have hnorm_eq : ∀ (k : ℕ) (ω : Ω), ‖η k ω • e‖ = ‖η k ω‖ := fun k ω ↦ by
    rw [norm_smul, he, mul_one]
  have hnnnorm_eq : ∀ (k : ℕ) (ω : Ω), ‖η k ω • e‖₊ = ‖η k ω‖₊ := fun k ω ↦ by
    rw [nnNorm_smul, he_nn, mul_one]
  rw [isHeavyTailedNoise_iff]
  refine ⟨hp₁, hp₂, hσ,
    hindep.comp (fun _ r ↦ r • e) (fun _ ↦ (continuous_id.smul continuous_const).measurable),
    fun k ↦ (hmeas k).smul_const e,
    fun k ↦ by rw [integral_smul_const, hmean k, zero_smul],
    fun k ↦ by simp_rw [hnnnorm_eq]; exact hinf k,
    fun k ↦ by simp_rw [hnorm_eq]; exact hmom k⟩

/-- Scaling a real-valued `IsLRDNoise` sequence by a unit vector `e : H` (`‖e‖ = 1`) produces an
`H`-valued `IsLRDNoise` sequence with identical parameters `(σ, δ)` and identical inner-product
autocovariance. -/
theorem IsLRDNoise.smul_unit {Ω H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {η : ℕ → Ω → ℝ} {P : Measure Ω} {σ δ : ℝ}
    (hη : IsLRDNoise η P σ δ) {e : H} (he : ‖e‖ = 1) :
    IsLRDNoise (fun k ω ↦ η k ω • e) P σ δ := by
  rcases isLRDNoise_iff.mp hη with ⟨hσ, hδ₀, hδ₁, hL2, hmean, hcov, hnsum, hbd⟩
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hinner_eq : ∀ (i j : ℕ) (ω : Ω),
      ⟪η i ω • e, η j ω • e⟫_ℝ = ⟪η i ω, η j ω⟫_ℝ := fun i j ω ↦ by
    rw [real_inner_smul_left, real_inner_smul_right, hee, mul_one]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  have hac : ∀ h : ℕ, innerAutocov (fun k ω ↦ η k ω • e) P h = innerAutocov η P h := fun h ↦ by
    simp only [innerAutocov_apply, hinner_eq]
  rw [isLRDNoise_iff]
  refine ⟨hσ, hδ₀, hδ₁, fun k ↦ ?_,
    fun k ↦ by rw [integral_smul_const, hmean k, zero_smul],
    fun i j hij ↦ by simp_rw [hinner_eq, hac]; exact hcov i j hij,
    by simpa only [hac] using hnsum,
    fun h ↦ by simpa only [hac] using hbd h⟩
  have haesm : AEStronglyMeasurable (fun ω ↦ η k ω • e) P :=
    (hL2 k).aestronglyMeasurable.smul_const e
  rw [memLp_two_iff_integrable_sq_norm haesm]
  have hsq : (fun ω ↦ ‖η k ω • e‖ ^ 2) = fun ω ↦ ‖η k ω‖ ^ 2 := funext fun ω ↦ by
    rw [norm_smul, he, mul_one]
  rw [hsq]
  exact (memLp_two_iff_integrable_sq_norm (hL2 k).aestronglyMeasurable).mp (hL2 k)

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_single_zero_fin2 :
    ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp

private lemma single_zero_fin2_ne_zero :
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by
  intro h
  have hnorm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 0 := by rw [h, norm_zero]
  linarith [norm_single_zero_fin2]

end LiftingHelpers

/-! ### Planar Operator and Joint Non-Vacuity Witnesses for Theorems 1–3 -/

section TheoremsWitnesses

/-- Non-symmetric `2`-strongly monotone `4`-Lipschitz affine operator on
`EuclideanSpace ℝ (Fin 2)` with unique root `witnessRoot = (1, -1)`. -/
def witnessOp (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * x 0 + x 1 - 1, -x 0 + 3 * x 1 + 4]

/-- Definitional equality for `witnessOp`. -/
theorem witnessOp_def (x : EuclideanSpace ℝ (Fin 2)) :
    witnessOp x = WithLp.toLp 2 ![2 * x 0 + x 1 - 1, -x 0 + 3 * x 1 + 4] := by rfl

/-- Unique root `(1, -1)` of `witnessOp` on `EuclideanSpace ℝ (Fin 2)`. -/
def witnessRoot : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), (-1 : ℝ)]

/-- Definitional equality for `witnessRoot`. -/
theorem witnessRoot_def :
    witnessRoot = WithLp.toLp 2 ![(1 : ℝ), (-1 : ℝ)] := by rfl

private lemma witnessOp_root : witnessOp witnessRoot = 0 := by
  ext i; fin_cases i <;> simp [witnessOp, witnessRoot] <;> norm_num

private lemma witnessRoot_ne_zero : witnessRoot ≠ 0 := by
  intro h
  have h0 : witnessRoot 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun z ↦ z 0) h
  simp [witnessRoot] at h0

private lemma isStronglyMonotoneLipschitz_witnessOp :
    IsStronglyMonotoneLipschitz witnessOp 2 4 := by
  rw [isStronglyMonotoneLipschitz_iff]
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [norm_sq_fin2, inner_fin2]
    have h0 : (witnessOp x - witnessOp y) 0 = 2 * (x 0 - y 0) + (x 1 - y 1) := by
      simp [witnessOp]; ring
    have h1 : (witnessOp x - witnessOp y) 1 = -(x 0 - y 0) + 3 * (x 1 - y 1) := by
      simp [witnessOp]; ring
    rw [h0, h1]
    simp only [PiLp.sub_apply]
    nlinarith [sq_nonneg (x 1 - y 1)]
  · refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (norm_nonneg _))
    rw [mul_pow, norm_sq_fin2, norm_sq_fin2]
    have h0 : (witnessOp x - witnessOp y) 0 = 2 * (x 0 - y 0) + (x 1 - y 1) := by
      simp [witnessOp]; ring
    have h1 : (witnessOp x - witnessOp y) 1 = -(x 0 - y 0) + 3 * (x 1 - y 1) := by
      simp [witnessOp]; ring
    rw [h0, h1]
    simp only [PiLp.sub_apply]
    nlinarith [sq_nonneg (x 0 - y 0 + (x 1 - y 1)), sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

private lemma contractionFactor_two_four_pos : 0 < contractionFactor 2 4 := by
  rw [contractionFactor_def, Real.sqrt_pos]; norm_num

/-- Joint non-vacuity witness for Theorem 1 (`sa_standard_mse_bound`) on
`EuclideanSpace ℝ (Fin 2)` with the non-symmetric operator `witnessOp` (`μ = 2 < L = 4`,
`contractionFactor 2 4 > 0`, unique root `witnessRoot ≠ 0`) and nontrivial Rademacher noise. -/
theorem exists_nontrivial_sa_standard_witness :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (η : ℕ → Bool → EuclideanSpace ℝ (Fin 2)) (xStar : EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧
      IsStronglyMonotoneLipschitz witnessOp 2 4 ∧
      0 < contractionFactor 2 4 ∧
      IsBoundedSecondMomentMDS η ℱ P 1 ∧
      witnessOp xStar = 0 ∧ (0 : EuclideanSpace ℝ (Fin 2)) ≠ xStar ∧ η 0 ≠ 0 ∧
      constC1 2 ≤ 2 ∧ constC2 2 2 4 ≤ 20 ∧
      ∀ k : ℕ, ∫ ω, ‖saIter witnessOp 2 20 (fun j ↦ η j ω) 0 k - xStar‖ ^ 2 ∂P ≤
        constC3 (0 : EuclideanSpace ℝ (Fin 2)) xStar 2 20 2 1 / ((k : ℝ) + 20) := by
  obtain ⟨P, ℱ, d, hP, hd, hd0f, hd0t, hdn, _⟩ := exists_nontrivial_isMartingaleDifference_bool
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let η : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun k b ↦ d k b • e₀
  have hd_abs_le : ∀ k b, |d k b| ≤ 1 := fun k b ↦ by
    cases k with
    | zero => cases b <;> [rw [hd0f]; rw [hd0t]] <;> norm_num
    | succ k => rw [hdn k b]; norm_num
  have hη_norm_le : ∀ k b, ‖η k b‖ ≤ 1 := fun k b ↦ by
    dsimp only [η]; rw [norm_smul, Real.norm_eq_abs, norm_single_zero_fin2, mul_one]
    exact hd_abs_le k b
  have hη_mds : IsMartingaleDifference η ℱ P := by
    rw [isMartingaleDifference_iff]
    refine ⟨fun k ↦ (hd.stronglyMeasurable_succ k).smul stronglyMeasurable_const,
      fun k ↦ (hd.integrable k).smul_const e₀, fun k ↦ ?_⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) ((hd.integrable k).smul_const e₀)
      (fun _ _ _ ↦ (integrable_zero _ _ _).integrableOn) ?_
      stronglyMeasurable_zero.aestronglyMeasurable).symm
    intro s hs _
    have hs_meas : MeasurableSet s := ℱ.le k s hs
    have hset : ∫ b in s, d k b • e₀ ∂P = (∫ b in s, d k b ∂P) • e₀ :=
      integral_smul_const (μ := P.restrict s) (d k) e₀
    have hce := setIntegral_condExp (ℱ.le k) (hd.integrable k) hs
    have hce_zero : ∫ b in s, P[d k | ℱ k] b ∂P = 0 := by
      have hcongr : ∫ b in s, P[d k | ℱ k] b ∂P = ∫ _b in s, (0 : ℝ) ∂P :=
        setIntegral_congr_ae hs_meas ((hd.condExp_ae_eq_zero k).mono fun _ hb _ ↦ hb)
      simp [hcongr]
    rw [hset, ← hce, hce_zero, zero_smul]; simp
  have hη_L2 : ∀ k, MemLp (η k) 2 P := fun k ↦
    MemLp.of_bound ((hd.integrable k).smul_const e₀).aestronglyMeasurable 1
      (ae_of_all _ (hη_norm_le k))
  have hη_ce : ∀ k, P[fun b ↦ ‖η k b‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ (1 : ℝ) ^ 2 := fun k ↦ by
    have hint : Integrable (fun b ↦ ‖η k b‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm (hη_L2 k).aestronglyMeasurable).mp (hη_L2 k)
    have hmono := condExp_mono (m := ℱ k) hint (integrable_const ((1 : ℝ) ^ 2))
      (ae_of_all _ fun b ↦ pow_le_pow_left₀ (norm_nonneg _) (hη_norm_le k b) 2)
    rwa [condExp_const (ℱ.le k) ((1 : ℝ) ^ 2)] at hmono
  have hη_bm : IsBoundedSecondMomentMDS η ℱ P 1 :=
    isBoundedSecondMomentMDS_iff.mpr ⟨hη_mds, hη_L2, hη_ce⟩
  have hη0_ne : η 0 ≠ 0 := fun h0 ↦ by
    have hval : d 0 true • e₀ = 0 := congrFun h0 true
    rw [hd0t, one_smul] at hval; exact single_zero_fin2_ne_zero hval
  have hC1 : constC1 2 ≤ 2 := by rw [constC1_def]; norm_num
  have hC2 : constC2 2 2 4 ≤ 20 := by rw [constC2_def]; norm_num
  exact ⟨P, ℱ, η, witnessRoot, hP, isStronglyMonotoneLipschitz_witnessOp,
    contractionFactor_two_four_pos, hη_bm, witnessOp_root, witnessRoot_ne_zero.symm, hη0_ne,
    hC1, hC2, fun k ↦ sa_standard_mse_bound isStronglyMonotoneLipschitz_witnessOp hη_bm
      (x₀ := 0) witnessOp_root hC1 hC2 k⟩

private lemma constC4_two_four_le : constC4 (3 / 2) 2 4 ≤ 4 := by
  rw [constC4_def, contractionFactor_def]
  have hsqrt : (1 - (2 : ℝ) ^ 2 / 4 ^ 2) ^ (1 / 2 : ℝ) ≤ 7 / 8 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hsq : Real.sqrt (1 - (2 : ℝ) ^ 2 / 4 ^ 2) ≤ 7 / 8 := by
    rwa [Real.sqrt_eq_rpow]
  have h1 : (1 : ℝ) / 8 ≤ 1 - Real.sqrt (1 - (2 : ℝ) ^ 2 / 4 ^ 2) := by linarith
  have hdiv : (2 + 4 * ((3 / 2 : ℝ) - 1)) / (1 - Real.sqrt (1 - (2 : ℝ) ^ 2 / 4 ^ 2)) ≤ 32 :=
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1).trans (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right hdiv (by norm_num : (0 : ℝ) ≤ 2 / 4 ^ 2)
  linarith

private lemma constC7_two_four_le : constC7 (1 / 2) 2 4 ≤ 4 := by
  have h := constC4_two_four_le
  rw [constC7_def]; rw [constC4_def] at h
  linarith

private lemma heavyNoise2D_ne_zero :
    (fun k ω ↦ dyadicHeavyTailedNoise 1 k ω • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 ≠
      0 := by
  intro h
  have hval := congrFun h (fun _ ↦ (0, true))
  dsimp only at hval
  simp [dyadicHeavyTailedNoise_apply] at hval

private lemma lrdNoise2D_ne_zero :
    (fun k ω ↦ gaussianLRDNoise k ω • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 ≠ 0 := by
  intro h
  have h0 : ∀ ω, gaussianLRDNoise 0 ω = 0 := fun ω ↦ by
    have hsm : gaussianLRDNoise 0 ω • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = 0 :=
      congrFun h ω
    exact (smul_eq_zero.mp hsm).resolve_right single_zero_fin2_ne_zero
  have hint : innerAutocov gaussianLRDNoise stdGaussianSeqMeasure 0 = 0 := by
    rw [innerAutocov_apply]
    simp only [h0, real_inner_self_eq_norm_sq, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, integral_zero]
  linarith [one_le_innerAutocov_gaussianLRDNoise_zero]

/-- Joint non-vacuity witness for Theorem 2 (`sa_heavy_rpow_bound` and
`sa_heavy_mean_norm_bound`) on `EuclideanSpace ℝ (Fin 2)` with `witnessOp` (`μ = 2 < L = 4`)
and heavy-tailed dyadic noise `dyadicHeavyTailedNoise 1` (`p = 3 / 2`, `σ = 6`). -/
theorem exists_nontrivial_sa_heavy_witness :
    ∃ η : ℕ → (ℕ → ℕ × Bool) → EuclideanSpace ℝ (Fin 2),
      IsProbabilityMeasure dyadicHeavyTailedMeasure ∧
      IsStronglyMonotoneLipschitz witnessOp 2 4 ∧
      0 < contractionFactor 2 4 ∧
      IsHeavyTailedNoise η dyadicHeavyTailedMeasure (3 / 2) 6 ∧
      witnessOp witnessRoot = 0 ∧ (0 : EuclideanSpace ℝ (Fin 2)) ≠ witnessRoot ∧ η 0 ≠ 0 ∧
      constC4 (3 / 2) 2 4 ≤ 4 ∧ constC5 4 2 4 ≤ 32 ∧
      (∀ k : ℕ,
        ∫ ω, ‖saIter witnessOp 4 32 (fun j ↦ η j ω) 0 k - witnessRoot‖ ^ (3 / 2 : ℝ)
            ∂dyadicHeavyTailedMeasure ≤
          constC6 (0 : EuclideanSpace ℝ (Fin 2)) witnessRoot (3 / 2) 4 32 2 4 6 /
            ((k : ℝ) + 32) ^ ((3 / 2 : ℝ) - 1)) ∧
      (∀ k : ℕ,
        ∫ ω, ‖saIter witnessOp 4 32 (fun j ↦ η j ω) 0 k - witnessRoot‖
            ∂dyadicHeavyTailedMeasure ≤
          (constC6 (0 : EuclideanSpace ℝ (Fin 2)) witnessRoot (3 / 2) 4 32 2 4 6) ^
              (1 / (3 / 2 : ℝ)) /
            ((k : ℝ) + 32) ^ (((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ))) := by
  have _ : IsProbabilityMeasure dyadicHeavyTailedMeasure :=
    isProbabilityMeasure_dyadicHeavyTailedMeasure
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let η : ℕ → (ℕ → ℕ × Bool) → EuclideanSpace ℝ (Fin 2) :=
    fun k ω ↦ dyadicHeavyTailedNoise 1 k ω • e₀
  have hη : IsHeavyTailedNoise η dyadicHeavyTailedMeasure (3 / 2) 6 := by
    simpa only [mul_one] using
      (isHeavyTailedNoise_dyadic zero_lt_one).smul_unit norm_single_zero_fin2
  have hC4 : constC4 (3 / 2) 2 4 ≤ 4 := constC4_two_four_le
  have hC5 : constC5 4 2 4 ≤ 32 := by rw [constC5_def]; norm_num
  exact ⟨η, isProbabilityMeasure_dyadicHeavyTailedMeasure, isStronglyMonotoneLipschitz_witnessOp,
    contractionFactor_two_four_pos, hη, witnessOp_root, witnessRoot_ne_zero.symm,
    heavyNoise2D_ne_zero, hC4, hC5,
    fun k ↦ sa_heavy_rpow_bound isStronglyMonotoneLipschitz_witnessOp hη hC4 hC5 0
      witnessOp_root k,
    fun k ↦ sa_heavy_mean_norm_bound isStronglyMonotoneLipschitz_witnessOp hη hC4 hC5 0
      witnessOp_root k⟩

/-- Joint non-vacuity witness for Theorem 3 (`sa_lrd_mse_bound`) on `EuclideanSpace ℝ (Fin 2)`
with `witnessOp` (`μ = 2 < L = 4`) and stationary Gaussian LRD noise `gaussianLRDNoise`
(`σ = √7`, `δ = 1 / 2`). -/
theorem exists_nontrivial_sa_lrd_witness :
    ∃ η : ℕ → (ℤ → ℝ) → EuclideanSpace ℝ (Fin 2),
      IsProbabilityMeasure stdGaussianSeqMeasure ∧
      IsStronglyMonotoneLipschitz witnessOp 2 4 ∧
      0 < contractionFactor 2 4 ∧
      IsLRDNoise η stdGaussianSeqMeasure √7 (1 / 2) ∧
      witnessOp witnessRoot = 0 ∧ (0 : EuclideanSpace ℝ (Fin 2)) ≠ witnessRoot ∧ η 0 ≠ 0 ∧
      constC7 (1 / 2) 2 4 ≤ 4 ∧ constC8 4 2 4 ≤ 32 ∧
      ∀ k : ℕ,
        ∫ ω, ‖saIter witnessOp 4 32 (fun j ↦ η j ω) 0 k - witnessRoot‖ ^ 2
            ∂stdGaussianSeqMeasure ≤
          constC9 (0 : EuclideanSpace ℝ (Fin 2)) witnessRoot (1 / 2) 4 32 2 4 √7 /
            ((k : ℝ) + 32) ^ (1 / 2 : ℝ) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let η : ℕ → (ℤ → ℝ) → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ gaussianLRDNoise k ω • e₀
  have hη : IsLRDNoise η stdGaussianSeqMeasure √7 (1 / 2) :=
    isLRDNoise_gaussianLinear.smul_unit norm_single_zero_fin2
  have hC7 : constC7 (1 / 2) 2 4 ≤ 4 := constC7_two_four_le
  have hC8 : constC8 4 2 4 ≤ 32 := by rw [constC8_def]; norm_num
  exact ⟨η, inferInstance, isStronglyMonotoneLipschitz_witnessOp, contractionFactor_two_four_pos,
    hη, witnessOp_root, witnessRoot_ne_zero.symm, lrdNoise2D_ne_zero, hC7, hC8,
    fun k ↦ sa_lrd_mse_bound isStronglyMonotoneLipschitz_witnessOp hη hC7 hC8 0 witnessOp_root k⟩

end TheoremsWitnesses

/-! ### Section 5.1 (SGD) and Section 5.2 (Gradient Play) Joint Witnesses -/

section ApplicationWitnesses

/-- Anisotropic `2`-strongly convex `3`-smooth quadratic objective on `EuclideanSpace ℝ (Fin 2)`
attaining its global minimum at `sgdMin = (1, -2)`. -/
noncomputable def sgdObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0 - 1) ^ 2 + (3 / 2 : ℝ) * (x 1 + 2) ^ 2

/-- Definitional equality for `sgdObj`. -/
theorem sgdObj_def (x : EuclideanSpace ℝ (Fin 2)) :
    sgdObj x = (x 0 - 1) ^ 2 + (3 / 2 : ℝ) * (x 1 + 2) ^ 2 := by rfl

/-- Exact gradient map of `sgdObj` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def sgdGrad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * (x 0 - 1), 3 * (x 1 + 2)]

/-- Definitional equality for `sgdGrad`. -/
theorem sgdGrad_def (x : EuclideanSpace ℝ (Fin 2)) :
    sgdGrad x = WithLp.toLp 2 ![2 * (x 0 - 1), 3 * (x 1 + 2)] := by rfl

/-- Unique global minimizer `(1, -2)` of `sgdObj`. -/
noncomputable def sgdMin : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), (-2 : ℝ)]

/-- Definitional equality for `sgdMin`. -/
theorem sgdMin_def : sgdMin = WithLp.toLp 2 ![(1 : ℝ), (-2 : ℝ)] := by rfl

private lemma sgdGrad_zero_coord (x : EuclideanSpace ℝ (Fin 2)) :
    sgdGrad x 0 = 2 * (x 0 - 1) := rfl

private lemma sgdGrad_one_coord (x : EuclideanSpace ℝ (Fin 2)) :
    sgdGrad x 1 = 3 * (x 1 + 2) := rfl

private lemma hasGradientAt_sgdObj (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt sgdObj (sgdGrad x) x := by
  rw [PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL,
    hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff_ball]
  refine ⟨2 * c / 3, by positivity, fun h hh ↦ ?_⟩
  rw [mem_ball_zero_iff] at hh
  have hdiff : sgdObj (x + h) - sgdObj x - (innerSL ℝ (sgdGrad x)) h =
      h 0 ^ 2 + (3 / 2 : ℝ) * h 1 ^ 2 := by
    rw [innerSL_apply_apply, inner_fin2, sgdGrad_zero_coord, sgdGrad_one_coord]
    simp only [sgdObj, PiLp.add_apply]
    ring
  rw [hdiff, Real.norm_of_nonneg (by positivity)]
  have hbound : h 0 ^ 2 + (3 / 2 : ℝ) * h 1 ^ 2 ≤ (3 / 2 : ℝ) * ‖h‖ ^ 2 := by
    rw [norm_sq_fin2]; nlinarith [sq_nonneg (h 0)]
  have hc_bound : (3 / 2 : ℝ) * ‖h‖ ≤ c := by linarith
  calc
    h 0 ^ 2 + (3 / 2 : ℝ) * h 1 ^ 2 ≤ (3 / 2 : ℝ) * ‖h‖ ^ 2 := hbound
    _ = ((3 / 2 : ℝ) * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hc_bound (norm_nonneg h)

private lemma strongConvexOn_sgdObj : StrongConvexOn Set.univ 2 sgdObj := by
  rw [PaperLib.Optimization.FirstOrder.strongConvexOn_iff_inner_sub_le_of_hasGradientAt
    convex_univ (fun x _ ↦ hasGradientAt_sgdObj x)]
  intro x _ y _
  rw [norm_sq_fin2, inner_fin2]
  have h0 : (sgdGrad y - sgdGrad x) 0 = 2 * (y 0 - x 0) := by
    simp only [PiLp.sub_apply, sgdGrad_zero_coord]; ring
  have h1 : (sgdGrad y - sgdGrad x) 1 = 3 * (y 1 - x 1) := by
    simp only [PiLp.sub_apply, sgdGrad_one_coord]; ring
  rw [h0, h1]
  simp only [PiLp.sub_apply]
  nlinarith [sq_nonneg (y 1 - x 1)]

private lemma lipschitz_sgdGrad :
    ∀ x y : EuclideanSpace ℝ (Fin 2), ‖sgdGrad x - sgdGrad y‖ ≤ 3 * ‖x - y‖ := by
  intro x y
  refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (norm_nonneg _))
  rw [mul_pow, norm_sq_fin2, norm_sq_fin2]
  have h0 : (sgdGrad x - sgdGrad y) 0 = 2 * (x 0 - y 0) := by
    simp only [PiLp.sub_apply, sgdGrad_zero_coord]; ring
  have h1 : (sgdGrad x - sgdGrad y) 1 = 3 * (x 1 - y 1) := by
    simp only [PiLp.sub_apply, sgdGrad_one_coord]; ring
  rw [h0, h1]
  simp only [PiLp.sub_apply]
  nlinarith [sq_nonneg (x 0 - y 0)]

private lemma sgdMin_isMinOn : IsMinOn sgdObj Set.univ sgdMin := by
  intro y _
  have hzero : sgdObj sgdMin = 0 := by
    have h0 : sgdMin 0 = 1 := rfl
    have h1 : sgdMin 1 = -2 := rfl
    dsimp only [sgdObj]
    rw [h0, h1]
    norm_num
  change sgdObj sgdMin ≤ sgdObj y
  rw [hzero]
  dsimp only [sgdObj]
  positivity

/-- Joint non-vacuity witness for Section 5.1 SGD (`sgd_heavy_rpow_bound`,
`sgd_heavy_mean_norm_bound`, and `sgd_lrd_mse_bound`) on an anisotropic `2`-strongly convex
`3`-smooth quadratic objective on `EuclideanSpace ℝ (Fin 2)` with `xStar = (1, -2) ≠ 0`,
`contractionFactor 2 3 > 0`, and nontrivial heavy-tailed and LRD gradient noise. -/
theorem exists_nontrivial_sgd_witness :
    ∃ (ηH : ℕ → (ℕ → ℕ × Bool) → EuclideanSpace ℝ (Fin 2))
      (ηL : ℕ → (ℤ → ℝ) → EuclideanSpace ℝ (Fin 2)),
      StrongConvexOn Set.univ 2 sgdObj ∧
      (∀ x, HasGradientAt sgdObj (sgdGrad x) x) ∧
      (∀ x y, ‖sgdGrad x - sgdGrad y‖ ≤ 3 * ‖x - y‖) ∧
      0 < contractionFactor 2 3 ∧
      IsMinOn sgdObj Set.univ sgdMin ∧ (0 : EuclideanSpace ℝ (Fin 2)) ≠ sgdMin ∧
      IsHeavyTailedNoise ηH dyadicHeavyTailedMeasure (3 / 2) 6 ∧ ηH 0 ≠ 0 ∧
      IsLRDNoise ηL stdGaussianSeqMeasure √7 (1 / 2) ∧ ηL 0 ≠ 0 ∧
      constC4 (3 / 2) 2 3 ≤ 4 ∧ constC5 4 2 3 ≤ 18 ∧
      constC7 (1 / 2) 2 3 ≤ 4 ∧ constC8 4 2 3 ≤ 18 ∧
      (∀ k : ℕ,
        ∫ ω, ‖sgdIter sgdGrad 4 18 (fun j ↦ ηH j ω) 0 k - sgdMin‖ ^ (3 / 2 : ℝ)
            ∂dyadicHeavyTailedMeasure ≤
          constC6 (0 : EuclideanSpace ℝ (Fin 2)) sgdMin (3 / 2) 4 18 2 3 6 /
            ((k : ℝ) + 18) ^ ((3 / 2 : ℝ) - 1)) ∧
      (∀ k : ℕ,
        ∫ ω, ‖sgdIter sgdGrad 4 18 (fun j ↦ ηL j ω) 0 k - sgdMin‖ ^ 2
            ∂stdGaussianSeqMeasure ≤
          constC9 (0 : EuclideanSpace ℝ (Fin 2)) sgdMin (1 / 2) 4 18 2 3 √7 /
            ((k : ℝ) + 18) ^ (1 / 2 : ℝ)) := by
  have _ : IsProbabilityMeasure dyadicHeavyTailedMeasure :=
    isProbabilityMeasure_dyadicHeavyTailedMeasure
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let ηH : ℕ → (ℕ → ℕ × Bool) → EuclideanSpace ℝ (Fin 2) :=
    fun k ω ↦ dyadicHeavyTailedNoise 1 k ω • e₀
  let ηL : ℕ → (ℤ → ℝ) → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ gaussianLRDNoise k ω • e₀
  have hηH : IsHeavyTailedNoise ηH dyadicHeavyTailedMeasure (3 / 2) 6 := by
    simpa only [mul_one] using
      (isHeavyTailedNoise_dyadic zero_lt_one).smul_unit norm_single_zero_fin2
  have hηL : IsLRDNoise ηL stdGaussianSeqMeasure √7 (1 / 2) :=
    isLRDNoise_gaussianLinear.smul_unit norm_single_zero_fin2
  have hcf : 0 < contractionFactor 2 3 := by rw [contractionFactor_def, Real.sqrt_pos]; norm_num
  have hne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ sgdMin := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    have hs0 : sgdMin 0 = 1 := rfl
    rw [PiLp.zero_apply, hs0] at h0
    norm_num at h0
  have hC4 : constC4 (3 / 2) 2 3 ≤ 4 := by
    rw [constC4_def, contractionFactor_def]
    have hsq : Real.sqrt (1 - (2 : ℝ) ^ 2 / 3 ^ 2) ≤ 3 / 4 := by
      rw [Real.sqrt_eq_rpow]
      refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h1 : (1 : ℝ) / 4 ≤ 1 - Real.sqrt (1 - (2 : ℝ) ^ 2 / 3 ^ 2) := by linarith
    have hdiv : (2 + 4 * ((3 / 2 : ℝ) - 1)) / (1 - Real.sqrt (1 - (2 : ℝ) ^ 2 / 3 ^ 2)) ≤ 16 :=
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1).trans (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hdiv (by norm_num : (0 : ℝ) ≤ 2 / 3 ^ 2)]
  have hC7 : constC7 (1 / 2) 2 3 ≤ 4 := by
    rw [constC7_def]; rw [constC4_def] at hC4; linarith
  have hC5 : constC5 4 2 3 ≤ 18 := by rw [constC5_def]; norm_num
  have hC8 : constC8 4 2 3 ≤ 18 := by rw [constC8_def]; norm_num
  exact ⟨ηH, ηL, strongConvexOn_sgdObj, hasGradientAt_sgdObj, lipschitz_sgdGrad, hcf,
    sgdMin_isMinOn, hne, hηH, heavyNoise2D_ne_zero, hηL, lrdNoise2D_ne_zero, hC4, hC5, hC7, hC8,
    fun k ↦ sgd_heavy_rpow_bound (by norm_num) (by norm_num) strongConvexOn_sgdObj
      hasGradientAt_sgdObj lipschitz_sgdGrad hηH hC4 hC5 0 sgdMin_isMinOn k,
    fun k ↦ sgd_lrd_mse_bound (by norm_num) (by norm_num) strongConvexOn_sgdObj
      hasGradientAt_sgdObj lipschitz_sgdGrad hηL hC7 hC8 0 sgdMin_isMinOn k⟩

/-- Joint non-vacuity witness for Section 5.2 gradient play (`gradientPlay_heavy_rpow_bound`
and `gradientPlay_lrd_mse_bound`) on `GameTheory.skewQuadraticPayoff` (`μ = 1 < L = √5 / 2`,
`contractionFactor 1 (√5 / 2) > 0`, unique equilibrium `0 ≠ x₀`), under both heavy-tailed and
LRD payoff-gradient noise. -/
theorem exists_nontrivial_gradientPlay_witness :
    ∃ (ηH : ℕ → (ℕ → ℕ × Bool) → PiLp 2 (fun _ : Fin 2 ↦ ℝ))
      (ηL : ℕ → (ℤ → ℝ) → PiLp 2 (fun _ : Fin 2 ↦ ℝ))
      (x₀ : PiLp 2 (fun _ : Fin 2 ↦ ℝ)),
      GameTheory.IsDiagonallyStronglyConcaveOn (fun _ ↦ Set.univ) (fun _ ↦ 1) 1
        GameTheory.skewQuadraticPayoff ∧
      (∀ x y : PiLp 2 (fun _ : Fin 2 ↦ ℝ),
        ‖gameGradientOp GameTheory.skewQuadraticPayoff x -
            gameGradientOp GameTheory.skewQuadraticPayoff y‖ ≤
          (Real.sqrt 5 / 2) * ‖x - y‖) ∧
      0 < contractionFactor 1 (Real.sqrt 5 / 2) ∧
      GameTheory.IsNashEquilibrium GameTheory.skewQuadraticPayoff (WithLp.ofLp (0 :
        PiLp 2 (fun _ : Fin 2 ↦ ℝ))) ∧
      x₀ ≠ 0 ∧
      IsHeavyTailedNoise ηH dyadicHeavyTailedMeasure (3 / 2) 6 ∧ ηH 0 ≠ 0 ∧
      IsLRDNoise ηL stdGaussianSeqMeasure √7 (1 / 2) ∧ ηL 0 ≠ 0 ∧
      constC4 (3 / 2) 1 (Real.sqrt 5 / 2) ≤ 25 ∧
      constC5 25 1 (Real.sqrt 5 / 2) ≤ 32 ∧
      constC7 (1 / 2) 1 (Real.sqrt 5 / 2) ≤ 25 ∧
      constC8 25 1 (Real.sqrt 5 / 2) ≤ 32 ∧
      (∀ k : ℕ,
        ∫ ω, ‖gradientPlayIter GameTheory.skewQuadraticPayoff 25 32
              (fun j ↦ ηH j ω) x₀ k - 0‖ ^ (3 / 2 : ℝ) ∂dyadicHeavyTailedMeasure ≤
          constC6 x₀ (0 : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) (3 / 2) 25 32 1 (Real.sqrt 5 / 2) 6 /
            ((k : ℝ) + 32) ^ ((3 / 2 : ℝ) - 1)) ∧
      (∀ k : ℕ,
        ∫ ω, ‖gradientPlayIter GameTheory.skewQuadraticPayoff 25 32
              (fun j ↦ ηL j ω) x₀ k - 0‖ ^ 2 ∂stdGaussianSeqMeasure ≤
          constC9 x₀ (0 : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) (1 / 2) 25 32 1 (Real.sqrt 5 / 2) √7 /
            ((k : ℝ) + 32) ^ (1 / 2 : ℝ)) := by
  have _ : IsProbabilityMeasure dyadicHeavyTailedMeasure :=
    isProbabilityMeasure_dyadicHeavyTailedMeasure
  let e₀ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := EuclideanSpace.single 0 1
  let ηH : ℕ → (ℕ → ℕ × Bool) → PiLp 2 (fun _ : Fin 2 ↦ ℝ) :=
    fun k ω ↦ dyadicHeavyTailedNoise 1 k ω • e₀
  let ηL : ℕ → (ℤ → ℝ) → PiLp 2 (fun _ : Fin 2 ↦ ℝ) := fun k ω ↦ gaussianLRDNoise k ω • e₀
  have hηH : IsHeavyTailedNoise ηH dyadicHeavyTailedMeasure (3 / 2) 6 := by
    simpa only [mul_one] using
      (isHeavyTailedNoise_dyadic zero_lt_one).smul_unit norm_single_zero_fin2
  have hηL : IsLRDNoise ηL stdGaussianSeqMeasure √7 (1 / 2) :=
    isLRDNoise_gaussianLinear.smul_unit norm_single_zero_fin2
  have hL_pos : 0 < Real.sqrt 5 / 2 := by positivity
  have hdsc := GameTheory.isDiagonallyStronglyConcaveOn_skewQuadraticPayoff (fun _ ↦ Set.univ)
  have hconc : ∀ (i : Fin 2) (x : Fin 2 → ℝ),
      ConcaveOn ℝ Set.univ (fun y ↦ GameTheory.skewQuadraticPayoff i (Function.update x i y)) :=
    fun i x ↦ (GameTheory.strictConcaveOn_skewQuadraticPayoff i x convex_univ).concaveOn
  have hdiff : ∀ (i : Fin 2) (x : Fin 2 → ℝ),
      DifferentiableAt ℝ (fun y ↦ GameTheory.skewQuadraticPayoff i (Function.update x i y))
        (x i) :=
    fun i x ↦ GameTheory.differentiableAt_skewQuadraticPayoff i x (x i)
  have hlip : ∀ x y : PiLp 2 (fun _ : Fin 2 ↦ ℝ),
      ‖gameGradientOp GameTheory.skewQuadraticPayoff x -
          gameGradientOp GameTheory.skewQuadraticPayoff y‖ ≤
        (Real.sqrt 5 / 2) * ‖x - y‖ := fun x y ↦ by
    rw [gameGradientOp_def, neg_sub_neg, norm_sub_rev]
    exact (GameTheory.norm_weightedNegPseudogradient_skewQuadraticPayoff_sub x y).le
  have hne : GameTheory.IsNashEquilibrium GameTheory.skewQuadraticPayoff
      (WithLp.ofLp (0 : PiLp 2 (fun _ : Fin 2 ↦ ℝ))) :=
    (GameTheory.isNashEquilibrium_skewQuadraticPayoff_iff _).mpr rfl
  have hsq5 : (Real.sqrt 5 / 2) ^ 2 = 5 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcf_pos : 0 < contractionFactor 1 (Real.sqrt 5 / 2) := by
    rw [contractionFactor_def, one_pow, div_eq_mul_inv, ← one_div, hsq5]; norm_num
  have hcf_le : contractionFactor 1 (Real.sqrt 5 / 2) ≤ 1 / 2 := by
    rw [contractionFactor_def, one_pow, div_eq_mul_inv, ← one_div, hsq5]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h1lam : (1 / 2 : ℝ) ≤ 1 - contractionFactor 1 (Real.sqrt 5 / 2) := by linarith
  have hζ_le : (1 : ℝ) / (Real.sqrt 5 / 2) ^ 2 = 4 / 5 := by rw [hsq5]; norm_num
  have hC4 : constC4 (3 / 2) 1 (Real.sqrt 5 / 2) ≤ 25 := by
    rw [constC4_def, hζ_le]
    have hdiv : (2 + 4 * ((3 / 2 : ℝ) - 1)) / (1 - contractionFactor 1 (Real.sqrt 5 / 2)) ≤ 8 :=
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1lam).trans (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hdiv (by norm_num : (0 : ℝ) ≤ 4 / 5)]
  have hC7 : constC7 (1 / 2) 1 (Real.sqrt 5 / 2) ≤ 25 := by
    rw [constC7_def]; rw [constC4_def] at hC4; linarith
  have hC5 : constC5 25 1 (Real.sqrt 5 / 2) ≤ 32 := by
    rw [constC5_def, hsq5]; norm_num
  have hC8 : constC8 25 1 (Real.sqrt 5 / 2) ≤ 32 := by
    rw [constC8_def]; rw [constC5_def] at hC5; exact hC5
  exact ⟨ηH, ηL, e₀, hdsc, hlip, hcf_pos, hne, single_zero_fin2_ne_zero,
    hηH, heavyNoise2D_ne_zero, hηL, lrdNoise2D_ne_zero, hC4, hC5, hC7, hC8,
    fun k ↦ gradientPlay_heavy_rpow_bound zero_lt_one hL_pos hconc hdiff hdsc hlip
      hηH hC4 hC5 e₀ hne k,
    fun k ↦ gradientPlay_lrd_mse_bound zero_lt_one hL_pos hconc hdiff hdsc hlip
      hηL hC7 hC8 e₀ hne k⟩

end ApplicationWitnesses

end Papers.arxiv_2603_19648
