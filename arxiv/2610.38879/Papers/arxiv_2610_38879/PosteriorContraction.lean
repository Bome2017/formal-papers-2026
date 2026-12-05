module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Enrique Aguilar, David Kohns,
   Eric Yanchenko, Shonosuke Sugasawa, Kaoru Irie, Aki Vehtari, and Paul-Christian Bürkner,
   "Proximal R2 Priors for Structured Variance Allocation", arXiv:2610.38879 (v1),
   https://arxiv.org/abs/2610.38879. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38879.GaussianRegressionTests
public import Papers.arxiv_2610_38879.ProximalGeometry
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Posterior Contraction Rate and Joint Non-Vacuous Triangular-Array Witness

Formalizes the contraction rate (`eq:rate`) and main posterior contraction theorem
(`thm:contraction`) of *Proximal R2 Priors for Structured Variance Allocation*
(`arXiv:2610.38879v1`, Section 4.2 and Appendix C.3), together with a concrete growing-dimension
interaction regression witness jointly satisfying all five regularity assumptions
`asmp:dimension`--`asmp:feasibility`.

## Main results

- `Papers.«arxiv-2610.38879».contractionRate`: rate sequence `εₙ = √(dₙ log n / n)`.
- `Papers.«arxiv-2610.38879».proxR2_posterior_contraction` (`thm:contraction`): posterior
  contraction at rate `M εₙ` in both Euclidean norm `‖β - βₙ*‖₂` and prediction norm
  `‖β - βₙ*‖ₙ`, with `M` independent of any positive smoothing sequence `λₙ > 0`.
- `Papers.«arxiv-2610.38879».witness_joint_assumptions`,
  `Papers.«arxiv-2610.38879».witness_strong_consistency`, and
  `Papers.«arxiv-2610.38879».witness_posterior_contraction`: joint intended-domain non-vacuity
  witness on `MainOrInter pₙ` (`pₙ = 2 + ⌊n^(1/4)⌋`) under full strong-heredity constraints.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2610_38879

section PosteriorContractionRate

/-- Posterior contraction rate `εₙ = √(dₙ log n / n)` (`04_theory.tex`, `eq:rate`). -/
def contractionRate (d : ℕ → ℕ) (n : ℕ) : ℝ :=
  Real.sqrt ((d n : ℝ) * Real.log n / n)

/-- Definitional unfolding of `contractionRate`. -/
theorem contractionRate_def (d : ℕ → ℕ) (n : ℕ) :
    contractionRate d n = Real.sqrt ((d n : ℝ) * Real.log n / n) := (rfl)

/-- Under `DimAsmp d`, `contractionRate d n` is eventually strictly positive. -/
theorem contractionRate_pos_eventually {d : ℕ → ℕ} (hdim : DimAsmp d) :
    ∀ᶠ n : ℕ in atTop, 0 < contractionRate d n := by
  filter_upwards [eventually_dim_lt_of_dimAsmp hdim, eventually_ge_atTop 1] with
    n ⟨hd1, _hdn, hlog1, _hlogd⟩ hn1
  have hd_pos : (0 : ℝ) < d n := Nat.cast_pos.mpr hd1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog1
  exact Real.sqrt_pos.mpr (div_pos (mul_pos hd_pos hlog_pos) hn_pos)

/-- Under `DimAsmp d`, `contractionRate d n → 0`. -/
theorem tendsto_contractionRate {d : ℕ → ℕ} (hdim : DimAsmp d) :
    Tendsto (contractionRate d) atTop (nhds 0) := by
  have hcomp : contractionRate d = (fun x ↦ Real.sqrt x) ∘
      (fun n : ℕ ↦ (d n : ℝ) * Real.log n / n) := rfl
  rw [hcomp]
  simpa only [Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hdim.2

/-- Under `DimAsmp d`, `n * (contractionRate d n)^2 → ∞`. -/
theorem tendsto_mul_sq_contractionRate {d : ℕ → ℕ} (hdim : DimAsmp d) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * contractionRate d n ^ 2) atTop atTop := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ hlog
  filter_upwards [eventually_dim_lt_of_dimAsmp hdim, eventually_ge_atTop 1] with
    n ⟨hd1, _hdn, hlog1, _hlogd⟩ hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hd_ge1 : (1 : ℝ) ≤ d n := by exact_mod_cast hd1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := le_trans zero_le_one hlog1
  have hsq : contractionRate d n ^ 2 = (d n : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by
    rw [contractionRate_def, Real.sq_sqrt (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog_nn)
      hn_pos.le)]
  rw [hsq, mul_div_cancel₀ _ hn_pos.ne']
  exact le_mul_of_one_le_left hlog_nn hd_ge1

/-- Under `DimAsmp d`, `d n / (n * (contractionRate d n)^2) → 0`. -/
theorem tendsto_dim_div_mul_sq_contractionRate {d : ℕ → ℕ} (hdim : DimAsmp d) :
    Tendsto (fun n : ℕ ↦ (d n : ℝ) / ((n : ℝ) * contractionRate d n ^ 2)) atTop (nhds 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine hinv.congr' ?_
  filter_upwards [eventually_dim_lt_of_dimAsmp hdim, eventually_ge_atTop 1] with
    n ⟨hd1, _hdn, hlog1, _hlogd⟩ hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hd_pos : (0 : ℝ) < d n := Nat.cast_pos.mpr hd1
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog1
  have hsq : contractionRate d n ^ 2 = (d n : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by
    rw [contractionRate_def, Real.sq_sqrt (div_nonneg (mul_nonneg hd_pos.le hlog_pos.le)
      hn_pos.le)]
  rw [hsq, mul_div_cancel₀ _ hn_pos.ne', div_mul_eq_div_div, div_self hd_pos.ne', one_div]

/-- **Posterior contraction theorem (`thm:contraction`)**: under
`DimAsmp`--`StrictFeasibilityAsmp` and `0 < σ²`, there exists a constant `M > 0`, independent of
any positive smoothing sequence `λₙ > 0`, such that the marginal Prox-R2 posterior concentrates
within `M √(dₙ log n / n)` balls around `βₙ*` in both Euclidean norm and prediction norm in
`P`-probability. -/
theorem proxR2_posterior_contraction
    {d m : ℕ → ℕ} {Z : ∀ n, Matrix (Fin n) (Fin (d n)) ℝ}
    {βStar μEta : ∀ n, EuclideanSpace ℝ (Fin (d n))}
    {SigmaEta : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ}
    {G : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin (d n))}
    {Λmin Λmax Mβ a b Mμ σL σU Mη σSq : ℝ}
    (hdim : DimAsmp d) (hdes : DesignAsmp d Z Λmin Λmax)
    (htruth : BoundedTruthAsmp d βStar Mβ)
    (hhyper : HyperAsmp d μEta SigmaEta a b Mμ σL σU)
    (hfeas : StrictFeasibilityAsmp d m G Mη)
    (hσ : 0 < σSq)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ∀ n, Ω → EuclideanSpace ℝ (Fin n)}
    (hε : ∀ n, HasLaw (ε n) (multivariateGaussian 0 (σSq • (1 : Matrix (Fin n) (Fin n) ℝ))) P) :
    ∃ M : ℝ, 0 < M ∧
      ∀ lam : ℕ → ℝ, (∀ n, 0 < lam n) → ∀ η₀ > 0,
        Tendsto
          (fun n : ℕ ↦ P.real {ω | η₀ < (gaussianRegPosterior (Z n)
            ((Z n).toEuclideanLin (βStar n) + ε n ω) σSq
            (proxR2ArrayPrior d m Z μEta SigmaEta G a b σSq lam n)).real
              {β | M * contractionRate d n < ‖β - βStar n‖}})
          atTop (nhds 0) ∧
        Tendsto
          (fun n : ℕ ↦ P.real {ω | η₀ < (gaussianRegPosterior (Z n)
            ((Z n).toEuclideanLin (βStar n) + ε n ω) σSq
            (proxR2ArrayPrior d m Z μEta SigmaEta G a b σSq lam n)).real
              {β | M * contractionRate d n < predNorm (Z n) (β - βStar n)}})
          atTop (nhds 0) := by
  let σ : ℝ := Real.sqrt σSq
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ
  have hσ_sq : σ ^ 2 = σSq := Real.sq_sqrt hσ.le
  have hΛmin : 0 < Λmin := hdes.1
  have hΛmax : 0 < Λmax := lt_of_lt_of_le hΛmin hdes.2.1
  have hε' : ∀ n, HasLaw (ε n) (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)))
      P := by
    simpa only [hσ_sq] using hε
  obtain ⟨C₁, hC₁⟩ :=
    proxR2ArrayPrior_smallBall_lower_bound hdim hdes htruth hhyper hfeas hσ one_pos
  let C : ℝ := max 1 C₁
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 C₁)
  have hC₁_le : C₁ ≤ C := le_max_right 1 C₁
  obtain ⟨M₁, hM₁_pos, hunif⟩ :=
    gaussian_regression_contraction_uniform hdes hσ_pos hC_pos hε'
      (contractionRate_pos_eventually hdim) (tendsto_mul_sq_contractionRate hdim)
      (tendsto_dim_div_mul_sq_contractionRate hdim)
  let M : ℝ := max M₁ (Λmax * M₁)
  have hM_pos : 0 < M := lt_of_lt_of_le hM₁_pos (le_max_left M₁ _)
  have hM₁_le : M₁ ≤ M := le_max_left M₁ _
  have hΛM₁_le : Λmax * M₁ ≤ M := le_max_right M₁ _
  refine ⟨M, hM_pos, fun lam hlam η₀ hη₀ ↦ ?_⟩
  let Q : ∀ n, Measure (EuclideanSpace ℝ (Fin (d n))) :=
    fun n ↦ proxR2ArrayPrior d m Z μEta SigmaEta G a b σSq lam n
  have hQ_prob : ∀ n, IsProbabilityMeasure (Q n) := fun n ↦
    isProbabilityMeasure_proxR2ArrayPrior d m Z μEta SigmaEta G hhyper.1 hhyper.2.1 σSq n (hlam n)
  have hrad_ev : ∀ᶠ n : ℕ in atTop,
      1 * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (σ / Λmax) * contractionRate d n := by
    have hdlog : Tendsto (fun n : ℕ ↦ (σ / Λmax) * Real.sqrt ((d n : ℝ) * Real.log (n : ℝ)))
        atTop atTop := by
      have hlog : Tendsto (fun n : ℕ ↦ (d n : ℝ) * Real.log (n : ℝ)) atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
        filter_upwards [eventually_dim_lt_of_dimAsmp hdim] with n ⟨hd1, _hdn, hlog1, _hlogd⟩
        have hd_ge1 : (1 : ℝ) ≤ d n := by exact_mod_cast hd1
        exact le_mul_of_one_le_left (le_trans zero_le_one hlog1) hd_ge1
      exact (tendsto_sqrt_atTop.comp hlog).const_mul_atTop (div_pos hσ_pos hΛmax)
    filter_upwards [eventually_dim_lt_of_dimAsmp hdim, eventually_ge_atTop 1,
      hdlog.eventually_ge_atTop 1] with n ⟨hd1, _hdn, hlog1, _hlogd⟩ hn1 hge1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsqrt_nn : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg n)
    have hrhs : (σ / Λmax) * contractionRate d n =
        ((σ / Λmax) * Real.sqrt ((d n : ℝ) * Real.log (n : ℝ))) * (Real.sqrt (n : ℝ))⁻¹ := by
      rw [contractionRate_def, Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _)
        (le_trans zero_le_one hlog1)), div_eq_mul_inv]
      ring
    have hlhs : 1 * (n : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (n : ℝ))⁻¹ := by
      rw [one_mul, Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]
    rw [hlhs, hrhs]
    exact le_mul_of_one_le_left hsqrt_nn hge1
  have hQ_mass : ∀ᶠ n : ℕ in atTop,
      Real.exp (-C * (n : ℝ) * contractionRate d n ^ 2) ≤
        (Q n).real {β | ‖β - βStar n‖ ≤ (σ / Λmax) * contractionRate d n} := by
    filter_upwards [hC₁, hrad_ev, eventually_dim_lt_of_dimAsmp hdim, eventually_ge_atTop 1] with
      n hC₁_n hrad ⟨hd1, _hdn, hlog1, _hlogd⟩ hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := le_trans zero_le_one hlog1
    obtain ⟨hpos, hlog_le⟩ := hC₁_n lam hlam
    let smallBall : Set (EuclideanSpace ℝ (Fin (d n))) :=
      {β | ‖β - βStar n‖ < 1 * (n : ℝ) ^ (-(1 / 2 : ℝ))}
    let bigBall : Set (EuclideanSpace ℝ (Fin (d n))) :=
      {β | ‖β - βStar n‖ ≤ (σ / Λmax) * contractionRate d n}
    have hsub : smallBall ⊆ bigBall := fun β hβ ↦ hβ.le.trans hrad
    have hlog_le' : C₁ * (d n : ℝ) * Real.log (n : ℝ) ≤ C * (d n : ℝ) * Real.log (n : ℝ) := by
      have hdlog_nn : 0 ≤ (d n : ℝ) * Real.log (n : ℝ) :=
        mul_nonneg (Nat.cast_nonneg _) hlog_nn
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hC₁_le hdlog_nn
    have hsq : contractionRate d n ^ 2 = (d n : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by
      rw [contractionRate_def, Real.sq_sqrt (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog_nn)
        hn_pos.le)]
    have hexp_eq : -C * (n : ℝ) * contractionRate d n ^ 2 =
        -(C * (d n : ℝ) * Real.log (n : ℝ)) := by
      rw [hsq]; field_simp [hn_pos.ne']
    have hsmall_ge : Real.exp (-C * (n : ℝ) * contractionRate d n ^ 2) ≤ (Q n).real smallBall := by
      rw [← Real.exp_log hpos, hexp_eq, Real.exp_le_exp]
      linarith
    have _ := hQ_prob n
    exact hsmall_ge.trans (measureReal_mono hsub)
  have hmain := hunif Q hQ_prob hQ_mass η₀ hη₀
  simp_rw [hσ_sq] at hmain
  refine ⟨?_, ?_⟩
  · refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hmain
    refine Eventually.of_forall fun n ↦ measureReal_mono fun ω hω ↦ ?_
    have _ := isProbabilityMeasure_gaussianRegPosterior (Z n)
      ((Z n).toEuclideanLin (βStar n) + ε n ω) hσ (Q n)
    have hsub : {β | M * contractionRate d n < ‖β - βStar n‖} ⊆
        {β | M₁ * contractionRate d n < ‖β - βStar n‖} := fun β hβ ↦ by
      have hmul : M₁ * contractionRate d n ≤ M * contractionRate d n :=
        mul_le_mul_of_nonneg_right hM₁_le (Real.sqrt_nonneg _)
      exact hmul.trans_lt hβ
    exact lt_of_lt_of_le hω (measureReal_mono hsub)
  · refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hmain
    filter_upwards [hdes.2.2, eventually_ge_atTop 1] with n hray hn1
    refine measureReal_mono fun ω hω ↦ ?_
    have _ := isProbabilityMeasure_gaussianRegPosterior (Z n)
      ((Z n).toEuclideanLin (βStar n) + ε n ω) hσ (Q n)
    have hsub : {β | M * contractionRate d n < predNorm (Z n) (β - βStar n)} ⊆
        {β | M₁ * contractionRate d n < ‖β - βStar n‖} := fun β hβ ↦ by
      have hpred := (predNorm_bounds_of_rayleigh (Z n) hn1 hray (β - βStar n)).2
      have hmul : Λmax * (M₁ * contractionRate d n) ≤ M * contractionRate d n := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hΛM₁_le (Real.sqrt_nonneg _)
      exact lt_of_mul_lt_mul_left ((hmul.trans_lt hβ).trans_le hpred) hΛmax.le
    exact lt_of_lt_of_le hω (measureReal_mono hsub)

end PosteriorContractionRate

section JointNonVacuityWitness

/-- Growing interaction-model covariate count `pₙ = 2 + ⌊n^(1/4)⌋` for the joint witness. -/
def witnessP (n : ℕ) : ℕ :=
  2 + Nat.sqrt (Nat.sqrt n)

/-- Parameter dimension `dₙ = pₙ + pₙ(pₙ - 1)/2` of the `MainOrInter (witnessP n)` witness. -/
def witnessD (n : ℕ) : ℕ :=
  Fintype.card (MainOrInter (witnessP n))

/-- Number of strong-heredity constraints `mₙ = pₙ(pₙ - 1)/2` in the joint witness. -/
def witnessM (n : ℕ) : ℕ :=
  Fintype.card {jk : Fin (witnessP n) × Fin (witnessP n) // jk.1 < jk.2}

/-- Coordinate equivalence identifying `MainOrInter (witnessP n)` with `Fin (witnessD n)`. -/
def witnessEquivD (n : ℕ) : MainOrInter (witnessP n) ≃ Fin (witnessD n) :=
  Fintype.equivFin (MainOrInter (witnessP n))

/-- Coordinate equivalence identifying ordered interaction pairs with `Fin (witnessM n)`. -/
def witnessEquivM (n : ℕ) :
    {jk : Fin (witnessP n) × Fin (witnessP n) // jk.1 < jk.2} ≃ Fin (witnessM n) :=
  Fintype.equivFin {jk : Fin (witnessP n) × Fin (witnessP n) // jk.1 < jk.2}

/-- Orthogonal-column triangular-array design `Zₙ` with `Zₙᵀ Zₙ = n I_{dₙ}` for `n ≥ dₙ`. -/
def witnessZ (n : ℕ) : Matrix (Fin n) (Fin (witnessD n)) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then Real.sqrt n else 0

/-- True coefficient vector `βₙ*` equal to `1/2` on main effects and `0` on interactions. -/
def witnessBetaStar (n : ℕ) : EuclideanSpace ℝ (Fin (witnessD n)) :=
  WithLp.toLp 2 fun j : Fin (witnessD n) ↦ match (witnessEquivD n).symm j with
    | Sum.inl _ => (1 / 2 : ℝ)
    | Sum.inr _ => 0

/-- Strong-heredity constraint vectors `gₙᵢ` transported from `heredityConstraintVec`. -/
def witnessG (n : ℕ) (i : Fin (witnessM n)) : EuclideanSpace ℝ (Fin (witnessD n)) :=
  WithLp.toLp 2 fun j : Fin (witnessD n) ↦
    heredityConstraintVec ((witnessEquivM n).symm i) ((witnessEquivD n).symm j)

private lemma witnessD_ge_two (n : ℕ) : 2 ≤ witnessD n := by
  have hp : 2 ≤ witnessP n := Nat.le_add_right 2 _
  have hcard : witnessD n = witnessP n + witnessP n * (witnessP n - 1) / 2 :=
    card_mainOrInter (witnessP n)
  omega

private lemma witnessD_le_nine_sqrt {n : ℕ} (hn : 1 ≤ n) :
    witnessD n ≤ 9 * Nat.sqrt n := by
  have hs1 : 1 ≤ Nat.sqrt n := (Nat.le_sqrt.mpr (by simpa)).trans (le_refl _)
  have hs2 : 1 ≤ Nat.sqrt (Nat.sqrt n) := (Nat.le_sqrt.mpr (by simpa)).trans (le_refl _)
  have hp_le : witnessP n ≤ 3 * Nat.sqrt (Nat.sqrt n) := by
    simp only [witnessP]; omega
  have hquad : witnessP n + witnessP n * (witnessP n - 1) / 2 ≤ witnessP n * witnessP n := by
    have hdiv : witnessP n * (witnessP n - 1) / 2 ≤ witnessP n * (witnessP n - 1) :=
      Nat.div_le_self _ _
    have hmul : witnessP n + witnessP n * (witnessP n - 1) = witnessP n * witnessP n := by
      have hp1 : 1 ≤ witnessP n := by simp only [witnessP]; omega
      calc witnessP n + witnessP n * (witnessP n - 1)
          = witnessP n * 1 + witnessP n * (witnessP n - 1) := by ring
        _ = witnessP n * (1 + (witnessP n - 1)) := (Nat.mul_add _ _ _).symm
        _ = witnessP n * witnessP n := by congr 1; omega
    exact Nat.le_trans (Nat.add_le_add_left hdiv _) hmul.le
  calc witnessD n = witnessP n + witnessP n * (witnessP n - 1) / 2 :=
        card_mainOrInter (witnessP n)
    _ ≤ witnessP n * witnessP n := hquad
    _ ≤ (3 * Nat.sqrt (Nat.sqrt n)) * (3 * Nat.sqrt (Nat.sqrt n)) :=
        Nat.mul_le_mul hp_le hp_le
    _ = 9 * (Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n)) := by ring
    _ ≤ 9 * Nat.sqrt n := Nat.mul_le_mul_left 9 (Nat.sqrt_le (Nat.sqrt n))

private lemma witnessD_le_self {n : ℕ} (hn : 81 ≤ n) : witnessD n ≤ n := by
  have hn1 : 1 ≤ n := by omega
  have h9 : 9 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  calc witnessD n ≤ 9 * Nat.sqrt n := witnessD_le_nine_sqrt hn1
    _ ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul_right _ h9
    _ ≤ n := Nat.sqrt_le n

private lemma heredityConstraintVec_coord {p : ℕ}
    (jk : {jk : Fin p × Fin p // jk.1 < jk.2}) (r : MainOrInter p) :
    heredityConstraintVec jk r = match r with
      | Sum.inl j => if j = jk.1.1 then -1 else if j = jk.1.2 then -1 else 0
      | Sum.inr jk' => if jk' = jk then 2 else 0 := by
  have h := (heredityConstraintVec_properties jk (EuclideanSpace.single r (1 : ℝ))).1
  rw [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] at h
  rw [h]
  rcases r with j | jk'
  · simp only [EuclideanSpace.single, PiLp.single_apply]
    by_cases hj1 : j = jk.1.1
    · subst hj1
      simp [jk.2.ne.symm]
    · by_cases hj2 : j = jk.1.2
      · subst hj2
        simp [hj1, Ne.symm hj1]
      · simp [hj1, hj2, Ne.symm hj1, Ne.symm hj2]
  · simp only [EuclideanSpace.single, PiLp.single_apply]
    by_cases hjk : jk' = jk
    · subst hjk; simp
    · simp [Ne.symm hjk, hjk]

private lemma sum_abs_heredityConstraintVec {p : ℕ}
    (jk : {jk : Fin p × Fin p // jk.1 < jk.2}) :
    ∑ r : MainOrInter p, |heredityConstraintVec jk r| = 4 := by
  simp only [Fintype.sum_sum_type, heredityConstraintVec_coord]
  rw [show (∑ j : Fin p, |if j = jk.1.1 then (-1 : ℝ) else if j = jk.1.2 then -1 else 0|) = 2 by
      have hne : jk.1.1 ≠ jk.1.2 := jk.2.ne
      have hite : ∀ j : Fin p,
          |if j = jk.1.1 then (-1 : ℝ) else if j = jk.1.2 then -1 else 0| =
            (if j = jk.1.1 then (1 : ℝ) else 0) + (if j = jk.1.2 then 1 else 0) := fun j ↦ by
        by_cases hj1 : j = jk.1.1
        · subst hj1; simp [hne]
        · by_cases hj2 : j = jk.1.2
          · subst hj2; simp [hj1]
          · simp [hj1, hj2]
      simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num,
    show (∑ jk' : {jk : Fin p × Fin p // jk.1 < jk.2},
        |if jk' = jk then (2 : ℝ) else 0|) = 2 by
      have hite : ∀ jk' : {jk : Fin p × Fin p // jk.1 < jk.2},
          |if jk' = jk then (2 : ℝ) else 0| = if jk' = jk then (2 : ℝ) else 0 := fun jk' ↦ by
        split_ifs <;> norm_num
      simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]]
  norm_num

/-- Joint verification of all five regularity assumptions `asmp:dimension`--`asmp:feasibility`
for the growing-dimension interaction witness `(witnessD, witnessM, witnessZ, witnessBetaStar,
witnessG)`. -/
theorem witness_joint_assumptions :
    DimAsmp witnessD ∧
      DesignAsmp witnessD witnessZ 1 1 ∧
      BoundedTruthAsmp witnessD witnessBetaStar (1 / 2) ∧
      HyperAsmp witnessD (fun _ ↦ 0) (fun _ ↦ 1) (1 / 4) 1 0 1 1 ∧
      StrictFeasibilityAsmp witnessD witnessM witnessG 1 := by
  refine ⟨⟨?_, ?_⟩, ⟨zero_lt_one, le_rfl, ?_⟩, ?_, ?_, ?_⟩
  · exact Eventually.of_forall fun n ↦ le_trans (by norm_num) (witnessD_ge_two n)
  · have hhalf : Tendsto (fun n : ℕ ↦ 9 * (Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)))
        atTop (nhds 0) := by
      have ho : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
        (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
      simpa only [Function.comp_apply, mul_zero] using
        (ho.comp tendsto_natCast_atTop_atTop).const_mul 9
    refine squeeze_zero' ?_ ?_ hhalf
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast hn1))) (Nat.cast_nonneg _)
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      have hle_sqrt : (witnessD n : ℝ) ≤ 9 * Real.sqrt (n : ℝ) := by
        have hnat : (witnessD n : ℝ) ≤ ((9 * Nat.sqrt n : ℕ) : ℝ) := by
          exact_mod_cast witnessD_le_nine_sqrt hn1
        have hsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) :=
          Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
        push_cast at hnat
        linarith
      calc (witnessD n : ℝ) * Real.log (n : ℝ) / (n : ℝ)
          ≤ (9 * Real.sqrt (n : ℝ)) * Real.log (n : ℝ) / (n : ℝ) := by
            gcongr
        _ = 9 * (Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) := by
            have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
            rw [← Real.sqrt_eq_rpow (n : ℝ)]
            calc (9 * Real.sqrt (n : ℝ)) * Real.log (n : ℝ) / (n : ℝ)
                = (9 * Real.sqrt (n : ℝ)) * Real.log (n : ℝ) /
                    (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
                  rw [Real.mul_self_sqrt hn_pos.le]
              _ = 9 * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
                  field_simp [hsqrt_pos.ne']
  · filter_upwards [eventually_ge_atTop 81] with n hn81 v
    have hdn : witnessD n ≤ n := witnessD_le_self hn81
    have hnorm_sq : ‖(witnessZ n).toEuclideanLin v‖ ^ 2 = (1 * Real.sqrt n * ‖v‖) ^ 2 := by
      have hcoord : ∀ i : Fin n, (witnessZ n).toEuclideanLin v i =
          if h : (i : ℕ) < witnessD n then Real.sqrt n * v ⟨i, h⟩ else 0 := fun i ↦ by
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, witnessZ, Matrix.of_apply,
          ite_mul, zero_mul]
        by_cases hi : (i : ℕ) < witnessD n
        · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i, hi⟩]
          · simp
          · intro j _ hj
            have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
            simp [hne]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        · rw [dite_eq_right hi, Finset.sum_eq_zero]
          intro j _
          have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hi (h ▸ j.isLt)
          simp [hne]
      have hsq_coord : ∀ i : Fin n, ((witnessZ n).toEuclideanLin v i) ^ 2 =
          ∑ j : Fin (witnessD n), if (i : ℕ) = (j : ℕ) then (Real.sqrt n * v j) ^ 2 else 0 :=
        fun i ↦ by
          rw [hcoord i]
          by_cases hi : (i : ℕ) < witnessD n
          · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i, hi⟩]
            · simp
            · intro j _ hj
              have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
              simp [hne]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
          · rw [dite_eq_right hi, sq, mul_zero, Finset.sum_eq_zero]
            intro j _
            have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hi (h ▸ j.isLt)
            simp [hne]
      rw [EuclideanSpace.real_norm_sq_eq]
      simp_rw [hsq_coord]
      rw [Finset.sum_comm]
      have hsum_j : ∀ j : Fin (witnessD n),
          (∑ i : Fin n, if (i : ℕ) = (j : ℕ) then (Real.sqrt n * v j) ^ 2 else 0) =
            (Real.sqrt n * v j) ^ 2 := fun j ↦ by
        rw [Finset.sum_eq_single ⟨j, Nat.lt_of_lt_of_le j.isLt hdn⟩]
        · simp
        · intro i _ hi
          have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hi (Fin.ext h)
          simp [hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      simp_rw [hsum_j, mul_pow, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
      ring
    have heq_norm : ‖(witnessZ n).toEuclideanLin v‖ = 1 * Real.sqrt n * ‖v‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_sq
    exact ⟨heq_norm.ge, heq_norm.le⟩
  · intro n j
    simp only [witnessBetaStar]
    cases (witnessEquivD n).symm j <;> norm_num
  · refine ⟨by norm_num, zero_lt_one, zero_lt_one, le_rfl, fun n j ↦ by simp, fun n ↦
      ⟨Matrix.isHermitian_one, fun v ↦ ?_⟩⟩
    have h1 : (1 : Matrix (Fin (witnessD n)) (Fin (witnessD n)) ℝ).toEuclideanLin v = v := by
      apply WithLp.ofLp_injective 2
      rw [Matrix.toLpLin_apply, Matrix.one_mulVec]
    rw [h1, real_inner_self_eq_norm_sq, one_pow, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  · intro n
    let ηProto : EuclideanSpace ℝ (MainOrInter (witnessP n)) :=
      WithLp.toLp 2 fun r : MainOrInter (witnessP n) ↦ match r with
        | Sum.inl _ => 1
        | Sum.inr _ => -1
    let ηStar : EuclideanSpace ℝ (Fin (witnessD n)) :=
      WithLp.toLp 2 fun j : Fin (witnessD n) ↦ ηProto ((witnessEquivD n).symm j)
    refine ⟨ηStar, fun j ↦ ?_, fun i ↦ ?_⟩
    · simp only [ηStar, ηProto]
      cases (witnessEquivD n).symm j <;> norm_num
    · have hinner_eq : ⟪witnessG n i, ηStar⟫ =
          ⟪heredityConstraintVec ((witnessEquivM n).symm i), ηProto⟫ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, witnessG, ηStar]
        exact Equiv.sum_comp (witnessEquivD n).symm
          (fun r ↦ ηProto r * heredityConstraintVec ((witnessEquivM n).symm i) r)
      have hsum_eq : ∑ j : Fin (witnessD n), |witnessG n i j| =
          ∑ r : MainOrInter (witnessP n), |heredityConstraintVec ((witnessEquivM n).symm i) r| := by
        simp only [witnessG]
        exact Equiv.sum_comp (witnessEquivD n).symm
          (fun r ↦ |heredityConstraintVec ((witnessEquivM n).symm i) r|)
      rw [hinner_eq, hsum_eq,
        (heredityConstraintVec_properties ((witnessEquivM n).symm i) ηProto).1,
        sum_abs_heredityConstraintVec]
      simp only [ηProto]
      norm_num

/-- Product Gaussian noise probability measure on the sequence of Euclidean spaces `ℝⁿ`. -/
def witnessOmegaMeasure : Measure (∀ n : ℕ, EuclideanSpace ℝ (Fin n)) :=
  Measure.infinitePi fun n : ℕ ↦
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ)

private lemma isProbabilityMeasure_witnessOmegaMeasure :
    IsProbabilityMeasure witnessOmegaMeasure := by
  rw [witnessOmegaMeasure]
  infer_instance

private lemma hasLaw_witnessNoise (n : ℕ) :
    HasLaw (fun ω : (∀ k : ℕ, EuclideanSpace ℝ (Fin k)) ↦ ω n)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        ((1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)))
      witnessOmegaMeasure := by
  refine ⟨(measurable_pi_apply n).aemeasurable, ?_⟩
  rw [witnessOmegaMeasure]
  simpa only [one_smul] using
    Measure.infinitePi_map_eval
      (fun k : ℕ ↦
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) (1 : Matrix (Fin k) (Fin k) ℝ)) n

/-- Concrete instantiation of `strong_posterior_consistency` (`thm:consistency`) on the
non-vacuous growing-dimension strong-heredity witness with `λₙ = (n + 1)⁻¹`. -/
theorem witness_strong_consistency {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∀ᵐ ω ∂witnessOmegaMeasure, Tendsto
      (fun n : ℕ ↦ (gaussianRegPosterior (witnessZ n)
        ((witnessZ n).toEuclideanLin (witnessBetaStar n) + ω n) 1
        (proxR2ArrayPrior witnessD witnessM witnessZ (fun _ ↦ 0) (fun _ ↦ 1) witnessG
          (1 / 4) 1 1 (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) n)).real
          {β | ε₀ < ‖β - witnessBetaStar n‖})
      atTop (nhds 0) := by
  have _ := isProbabilityMeasure_witnessOmegaMeasure
  obtain ⟨hdim, hdes, htruth, hhyper, hfeas⟩ := witness_joint_assumptions
  exact strong_posterior_consistency hdim hdes htruth hhyper hfeas zero_lt_one
    hasLaw_witnessNoise (fun _k ↦ by positivity) hε₀

/-- Concrete instantiation of `proxR2_posterior_contraction` (`thm:contraction`) on the
non-vacuous growing-dimension strong-heredity witness with `λₙ = (n + 1)⁻¹`. -/
theorem witness_posterior_contraction :
    ∃ M : ℝ, 0 < M ∧ ∀ η₀ > 0,
      Tendsto
        (fun n : ℕ ↦ witnessOmegaMeasure.real {ω | η₀ < (gaussianRegPosterior (witnessZ n)
          ((witnessZ n).toEuclideanLin (witnessBetaStar n) + ω n) 1
          (proxR2ArrayPrior witnessD witnessM witnessZ (fun _ ↦ 0) (fun _ ↦ 1) witnessG
            (1 / 4) 1 1 (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) n)).real
            {β | M * contractionRate witnessD n < ‖β - witnessBetaStar n‖}})
        atTop (nhds 0) ∧
      Tendsto
        (fun n : ℕ ↦ witnessOmegaMeasure.real {ω | η₀ < (gaussianRegPosterior (witnessZ n)
          ((witnessZ n).toEuclideanLin (witnessBetaStar n) + ω n) 1
          (proxR2ArrayPrior witnessD witnessM witnessZ (fun _ ↦ 0) (fun _ ↦ 1) witnessG
            (1 / 4) 1 1 (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) n)).real
            {β | M * contractionRate witnessD n <
              predNorm (witnessZ n) (β - witnessBetaStar n)}})
        atTop (nhds 0) := by
  have _ := isProbabilityMeasure_witnessOmegaMeasure
  obtain ⟨hdim, hdes, htruth, hhyper, hfeas⟩ := witness_joint_assumptions
  obtain ⟨M, hM, hrun⟩ := proxR2_posterior_contraction hdim hdes htruth hhyper hfeas zero_lt_one
    hasLaw_witnessNoise
  exact ⟨M, hM, hrun (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) (fun _k ↦ by positivity)⟩

end JointNonVacuityWitness

end Papers.arxiv_2610_38879
