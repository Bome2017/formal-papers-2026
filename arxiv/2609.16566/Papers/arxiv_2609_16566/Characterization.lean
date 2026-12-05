module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sichen Wang, Zhipeng Lu, "On Completion
   Times under Memoryless Catastrophe", arXiv:2609.16566, https://arxiv.org/abs/2609.16566.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16566.HazardFramework
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.TFAE

/-!
# Characterization of Geometric-Tail Catastrophe and Full Memorylessness

This module formalizes the four-way characterization theorem for discrete age-based catastrophe
mechanisms (`Theorem 1.2` / `Theorem 3.6`), the `k = 1` Möbius rigidity reduction (`Remark 3.7`),
the characterization of full memorylessness via literal PGF evaluation (`Corollary 3.8`), the
canonical non-memoryless geometric-tail example (`Example 3.9`), and the necessity of
proportionality in single-point sufficiency (`Remark 3.10`) under standard Lean axioms
(`arXiv:2609.16566`, §§1.3, 3.3–3.4).

## Main declarations

* `Papers.arxiv_2609_16566.IsFinitelySupportedPosLaw`, `twoPointPosLaw`,
  `exists_pos_integrable_exp_discGenCompletionLaw`, `iteratedDeriv_pgf_discGenCompletionLaw_one` —
  finitely-supported positive base laws, two-point mixtures, and exponential / factorial moments.
* `Papers.arxiv_2609_16566.HasDiscreteDerivativeReduction`,
  `HasProportionalSinglePointSufficiency`, `isGeomTailHazard_of_mean_singlePoint`,
  `discreteHazardMech_geomTail_tfae` — Theorem 1.2 / Theorem 3.6 and Remark 3.7.
* `Papers.arxiv_2609_16566.full_memoryless_iff_singlePoint_pgf`,
  `geomTail_full_memoryless_tfae` — Corollary 3.8.
* `Papers.arxiv_2609_16566.exampleGeomTailHazard`, `exampleGeomTailHazard_properties`,
  `functional_singlePoint_forces_affine`, `affineSurvivalHazard`,
  `affineSurvivalHazard_counterexample` — Example 3.9 and Remark 3.10.

## Source correspondence

* `arXiv:2609.16566`, §1.3, §3.3, §3.4.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2609_16566

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Finitely-Supported Positive Base Laws, Moments, and Two-Point Mixtures -/

/-- A probability measure `π` on `ℕ` is a finitely-supported positive base law if `π {0} = 0` and
`π (Set.Ioi M) = 0` for some `M : ℕ`. -/
def IsFinitelySupportedPosLaw (π : Measure ℕ) : Prop :=
  IsProbabilityMeasure π ∧ π {0} = 0 ∧ ∃ M : ℕ, π (Set.Ioi M) = 0

/-- Unapplied defining equation for `IsFinitelySupportedPosLaw`. -/
theorem isFinitelySupportedPosLaw_def :
    IsFinitelySupportedPosLaw = fun π : Measure ℕ ↦
      IsProbabilityMeasure π ∧ π {0} = 0 ∧ ∃ M : ℕ, π (Set.Ioi M) = 0 := by rfl

@[simp]
theorem isFinitelySupportedPosLaw_iff (π : Measure ℕ) :
    IsFinitelySupportedPosLaw π ↔
      IsProbabilityMeasure π ∧ π {0} = 0 ∧ ∃ M : ℕ, π (Set.Ioi M) = 0 := by rfl

private lemma discGenSuccLaw_Ioi_eq_zero (h : ℕ → ℝ) {π : Measure ℕ} {M : ℕ}
    (hM : π (Set.Ioi M) = 0) : discGenSuccLaw h π (Set.Ioi M) = 0 := by
  rw [discGenSuccLaw_def, Measure.sum_apply _ .of_discrete, tsum_eq_zero_iff]
  intro j; simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ .of_discrete]
  by_cases hj : j ≤ M
  · simp [Set.indicator_of_notMem (show j ∉ Set.Ioi M by simp [hj])]
  · have hsub : ({j} : Set ℕ) ⊆ Set.Ioi M := fun x hx ↦ by
      simp only [Set.mem_singleton_iff] at hx; simp [hx, lt_of_not_ge hj]
    simp [measureReal_def, measure_mono_null hsub hM]

private lemma discGenFailLaw_Ioi_eq_zero (h : ℕ → ℝ) {π : Measure ℕ} {M : ℕ}
    (hM : π (Set.Ioi M) = 0) : discGenFailLaw h π (Set.Ioi M) = 0 := by
  rw [discGenFailLaw_def, Measure.sum_apply _ .of_discrete, tsum_eq_zero_iff]
  intro t; simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ .of_discrete]
  by_cases ht : t ≤ M
  · simp [Set.indicator_of_notMem (show t ∉ Set.Ioi M by simp [ht])]
  · have hsub : Set.Ici t ⊆ Set.Ioi M := fun x hx ↦
      Set.mem_Ioi.mpr (lt_of_lt_of_le (lt_of_not_ge ht) (Set.mem_Ici.mp hx))
    simp [measureReal_def, measure_mono_null hsub hM]

private lemma integrable_and_pgf_le_pow_of_Ioi_eq_zero {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {M : ℕ} (hM : μ (Set.Ioi M) = 0) {r : ℝ} (hr : 1 ≤ r) :
    Integrable (fun m : ℕ ↦ |r| ^ m) μ ∧ pgf id μ |r| ≤ r ^ M := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hae : ∀ᵐ m ∂μ, m ≤ M := by rw [ae_iff]; convert hM using 2; ext m; simp
  have hae_pow : ∀ᵐ m ∂μ, |r| ^ m ≤ r ^ M := by
    filter_upwards [hae] with m hm; rw [abs_of_pos hr_pos]; exact pow_le_pow_right₀ hr hm
  have hint : Integrable (fun m : ℕ ↦ |r| ^ m) μ := by
    refine (integrable_const (r ^ M)).mono' .of_discrete ?_
    filter_upwards [hae_pow] with m hm; rwa [Real.norm_of_nonneg (pow_nonneg (abs_nonneg r) m)]
  refine ⟨hint, ?_⟩
  rw [pgf_def]
  exact (integral_mono_ae hint (integrable_const (r ^ M)) hae_pow).trans_eq (by simp)

/-- For every age-based hazard mechanism `h` and finitely-supported positive base law `π`, the
completion-time law `discGenCompletionLaw h π` has a strictly positive exponential moment. -/
theorem exists_pos_integrable_exp_discGenCompletionLaw {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h)
    {π : Measure ℕ} (hπ : IsFinitelySupportedPosLaw π) :
    ∃ δ > 0, Integrable (fun n : ℕ ↦ Real.exp (δ * (n : ℝ))) (discGenCompletionLaw h π) := by
  rcases hπ with ⟨hprob, hπ0, M, hM⟩
  let _ : IsProbabilityMeasure π := hprob
  let _ := isProbabilityMeasure_discGenFailLaw hh hπ0
  let _ := isProbabilityMeasure_discGenSuccLaw hh hπ0
  let p := discGenSuccessProb h π
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := discGenSuccessProb_mem_Ioo hh hπ0
  have hcont : ContinuousAt (fun x : ℝ ↦ (1 - p) * x ^ M) 1 :=
    continuousAt_const.mul (continuousAt_id.pow M)
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.eventually_nhds_iff.mp
    (hcont.eventually (gt_mem_nhds (show (1 - p) * (1 : ℝ) ^ M < 1 by simp; linarith [hp.1])))
  let r : ℝ := 1 + ε / 2
  have hr_gt : 1 < r := by dsimp [r]; linarith
  have hr_pos : 0 < r := by linarith
  have hr_lt : (1 - p) * r ^ M < 1 := hε_ball (by
    rw [Real.dist_eq, show r - 1 = ε / 2 by dsimp [r]; ring, abs_of_pos (by linarith)]; linarith)
  have hfail := integrable_and_pgf_le_pow_of_Ioi_eq_zero (discGenFailLaw_Ioi_eq_zero h hM) hr_gt.le
  have hsucc := integrable_and_pgf_le_pow_of_Ioi_eq_zero (discGenSuccLaw_Ioi_eq_zero h hM) hr_gt.le
  have hgeom : (1 - p) * pgf id (discGenFailLaw h π) |r| < 1 :=
    (mul_le_mul_of_nonneg_left hfail.2 (sub_nonneg.mpr hp.2.le)).trans_lt hr_lt
  have hint_pow := (integrable_and_pgf_discGenCompletionLaw hh hπ0 hfail.1 hsucc.1 hgeom).1
  refine ⟨Real.log r, Real.log_pos hr_gt, hint_pow.congr (Filter.Eventually.of_forall fun n ↦ ?_)⟩
  change r ^ n = Real.exp (Real.log r * (n : ℝ))
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr_pos]

/-- Under `IsDiscreteHazardMech h` and `IsFinitelySupportedPosLaw π`, all factorial moments of
`discGenCompletionLaw h π` are integrable and equal the iterated derivatives of its PGF at `1`. -/
theorem iteratedDeriv_pgf_discGenCompletionLaw_one {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h)
    {π : Measure ℕ} (hπ : IsFinitelySupportedPosLaw π) (k : ℕ) :
    Integrable (fun n : ℕ ↦ (n.descFactorial k : ℝ)) (discGenCompletionLaw h π) ∧
      iteratedDeriv k (pgf id (discGenCompletionLaw h π)) 1 =
        ∫ n : ℕ, (n.descFactorial k : ℝ) ∂(discGenCompletionLaw h π) := by
  obtain ⟨δ, hδ, hexp⟩ := exists_pos_integrable_exp_discGenCompletionLaw hh hπ
  rcases hπ with ⟨hprob, hπ0, _⟩
  let _ : IsProbabilityMeasure π := hprob
  let _ := isProbabilityMeasure_discGenCompletionLaw hh hπ0
  exact ⟨integrable_descFactorial_of_integrable_exp_mul_natCast hδ hexp k,
    iteratedDeriv_pgf_one hδ hexp k⟩

/-- For any finitely-supported positive base law `π`, `j ↦ F(j) * π_j` is summable. -/
theorem summable_discCumSurvival_of_finitelySupported (h : ℕ → ℝ) {π : Measure ℕ}
    (hπ : IsFinitelySupportedPosLaw π) :
    Summable (fun j : ℕ ↦ discCumSurvival h j * π.real {j}) := by
  rcases hπ with ⟨_, _, M, hM⟩
  refine summable_of_ne_finset_zero (s := Finset.Iic M) fun j hj ↦ ?_
  have hj_gt : M < j := lt_of_not_ge (by simpa using hj)
  have hsub : ({j} : Set ℕ) ⊆ Set.Ioi M := fun x hx ↦ by
    simp only [Set.mem_singleton_iff] at hx; simp [hx, hj_gt]
  simp [measureReal_def, measure_mono_null hsub hM]

/-- Every Dirac mass `δ_j` at `j ≥ 1` is a finitely-supported positive base law. -/
theorem isFinitelySupportedPosLaw_dirac {j : ℕ} (hj : 1 ≤ j) :
    IsFinitelySupportedPosLaw (Measure.dirac j) :=
  ⟨inferInstance, by simp [Nat.ne_of_gt hj], j, by simp⟩

/-- Single-attempt success probability for a Dirac base law `δ_j` equals `S(j)`. -/
theorem discGenSuccessProb_dirac (h : ℕ → ℝ) (j : ℕ) :
    discGenSuccessProb h (Measure.dirac j) = discSurvival h j := by
  rw [discGenSuccessProb_apply, tsum_eq_single j (fun i hij ↦ by simp [measureReal_def, hij])]
  simp [measureReal_def]

/-- Expected completion time for a Dirac base law `δ_j` (`j ≥ 1`) equals `F(j) / S(j)`
(`\label{sec:char-thm}`, Step 1). -/
theorem integral_discGenCompletionLaw_dirac {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h)
    {j : ℕ} (hj : 1 ≤ j) :
    ∫ n : ℕ, (n : ℝ) ∂(discGenCompletionLaw h (Measure.dirac j)) =
      discCumSurvival h j / discSurvival h j := by
  have hfin := isFinitelySupportedPosLaw_dirac hj
  rw [integral_discGenCompletionLaw hh hfin.2.1
    (summable_discCumSurvival_of_finitelySupported h hfin), discGenSuccessProb_dirac]
  congr 1
  rw [tsum_eq_single j (fun i hij ↦ by simp [measureReal_def, hij])]
  simp [measureReal_def]

/-- Two-point positive-integer mixture `α δ_a + (1 - α) δ_b`. -/
def twoPointPosLaw (a b : ℕ) (α : ℝ) : Measure ℕ :=
  ENNReal.ofReal α • Measure.dirac a + ENNReal.ofReal (1 - α) • Measure.dirac b

/-- Unapplied defining equation for `twoPointPosLaw`. -/
theorem twoPointPosLaw_def :
    twoPointPosLaw = fun (a b : ℕ) (α : ℝ) ↦
      ENNReal.ofReal α • Measure.dirac a + ENNReal.ofReal (1 - α) • Measure.dirac b := by rfl

/-- Set evaluation of `twoPointPosLaw a b α`. -/
theorem twoPointPosLaw_apply (a b : ℕ) (α : ℝ) (s : Set ℕ) :
    twoPointPosLaw a b α s =
      ENNReal.ofReal α * Measure.dirac a s + ENNReal.ofReal (1 - α) * Measure.dirac b s := by
  simp [twoPointPosLaw]

/-- `twoPointPosLaw a b α` is a probability measure for `α ∈ [0, 1]`. -/
theorem isProbabilityMeasure_twoPointPosLaw {a b : ℕ} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (twoPointPosLaw a b α) := by
  refine ⟨?_⟩
  rw [twoPointPosLaw_apply, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add hα.1 (sub_nonneg.mpr hα.2)]
  ring_nf; exact ENNReal.ofReal_one

/-- For `a, b ≥ 1` and `α ∈ [0, 1]`, `twoPointPosLaw a b α` is a finitely-supported positive law. -/
theorem isFinitelySupportedPosLaw_twoPointPosLaw {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsFinitelySupportedPosLaw (twoPointPosLaw a b α) :=
  ⟨isProbabilityMeasure_twoPointPosLaw hα,
    by rw [twoPointPosLaw_apply]; simp [Nat.ne_of_gt ha, Nat.ne_of_gt hb], max a b,
    by rw [twoPointPosLaw_apply]; simp [Measure.dirac_apply' _ .of_discrete]⟩

/-- PGF of `twoPointPosLaw a b α` at any `z : ℝ`. -/
theorem pgf_twoPointPosLaw {a b : ℕ} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (z : ℝ) :
    pgf id (twoPointPosLaw a b α) z = α * z ^ a + (1 - α) * z ^ b := by
  rw [pgf_def, twoPointPosLaw_def,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hα.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hα.2)]; simp

private lemma tsum_mul_twoPointPosLaw_real (f : ℕ → ℝ) (a b : ℕ) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∑' j : ℕ, f j * (twoPointPosLaw a b α).real {j}) = α * f a + (1 - α) * f b := by
  have hreal : ∀ j : ℕ, (twoPointPosLaw a b α).real {j} =
      α * (Measure.dirac a).real {j} + (1 - α) * (Measure.dirac b).real {j} := fun j ↦ by
    rw [measureReal_def, measureReal_def, measureReal_def, twoPointPosLaw_apply,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hα.2)]
  have hdir : ∀ c : ℕ, HasSum (fun j : ℕ ↦ f j * (Measure.dirac c).real {j}) (f c) := fun c ↦ by
    simpa [measureReal_def] using hasSum_single (f := fun j ↦ f j * (Measure.dirac c).real {j}) c
      fun j hj ↦ by simp [measureReal_def, hj]
  refine ((((hdir a).mul_left α).add ((hdir b).mul_left (1 - α))).congr_fun fun j ↦ ?_).tsum_eq
  rw [hreal j]; ring

/-- Single-attempt success probability for `twoPointPosLaw a b α` (`α ∈ [0, 1]`). -/
theorem discGenSuccessProb_twoPointPosLaw (h : ℕ → ℝ) (a b : ℕ) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    discGenSuccessProb h (twoPointPosLaw a b α) =
      α * discSurvival h a + (1 - α) * discSurvival h b := by
  rw [discGenSuccessProb_apply, tsum_mul_twoPointPosLaw_real (discSurvival h) a b hα]

/-- Expected completion time for `twoPointPosLaw a b α` (`a, b ≥ 1`, `α ∈ [0, 1]`). -/
theorem integral_discGenCompletionLaw_twoPointPosLaw {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∫ n : ℕ, (n : ℝ) ∂(discGenCompletionLaw h (twoPointPosLaw a b α)) =
      (α * discCumSurvival h a + (1 - α) * discCumSurvival h b) /
        (α * discSurvival h a + (1 - α) * discSurvival h b) := by
  have hfin := isFinitelySupportedPosLaw_twoPointPosLaw ha hb hα
  let _ : IsProbabilityMeasure (twoPointPosLaw a b α) := hfin.1
  rw [integral_discGenCompletionLaw hh hfin.2.1
    (summable_discCumSurvival_of_finitelySupported h hfin),
    tsum_mul_twoPointPosLaw_real (discCumSurvival h) a b hα,
    discGenSuccessProb_twoPointPosLaw h a b hα]

/-! ### Characterization Predicates and Möbius Rigidity -/

/-- Condition (C): there exists `z₀ ∈ (0, 1)` such that for
all `k ≥ 1` and finitely-supported positive laws `π₁, π₂` with matching `(k - 1)`-jets at `z₀`, the
`k`-th factorial moments of `discGenCompletionLaw h π₁` and `discGenCompletionLaw h π₂` agree. -/
def HasDiscreteDerivativeReduction (h : ℕ → ℝ) : Prop :=
  ∃ z₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ k ≥ 1, ∀ π₁ π₂ : Measure ℕ,
    IsFinitelySupportedPosLaw π₁ → IsFinitelySupportedPosLaw π₂ →
    (∀ j < k, iteratedDeriv j (pgf id π₁) z₀ = iteratedDeriv j (pgf id π₂) z₀) →
    ∫ n : ℕ, (n.descFactorial k : ℝ) ∂(discGenCompletionLaw h π₁) =
      ∫ n : ℕ, (n.descFactorial k : ℝ) ∂(discGenCompletionLaw h π₂)

/-- Unapplied defining equation for `HasDiscreteDerivativeReduction`. -/
theorem hasDiscreteDerivativeReduction_def :
    HasDiscreteDerivativeReduction = fun h : ℕ → ℝ ↦
      ∃ z₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ k ≥ 1, ∀ π₁ π₂ : Measure ℕ,
        IsFinitelySupportedPosLaw π₁ → IsFinitelySupportedPosLaw π₂ →
        (∀ j < k, iteratedDeriv j (pgf id π₁) z₀ = iteratedDeriv j (pgf id π₂) z₀) →
        ∫ n : ℕ, (n.descFactorial k : ℝ) ∂(discGenCompletionLaw h π₁) =
          ∫ n : ℕ, (n.descFactorial k : ℝ) ∂(discGenCompletionLaw h π₂) := by rfl

@[simp]
theorem hasDiscreteDerivativeReduction_iff (h : ℕ → ℝ) :
    HasDiscreteDerivativeReduction h ↔
      ∃ z₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ k ≥ 1, ∀ π₁ π₂ : Measure ℕ,
        IsFinitelySupportedPosLaw π₁ → IsFinitelySupportedPosLaw π₂ →
        (∀ j < k, iteratedDeriv j (pgf id π₁) z₀ = iteratedDeriv j (pgf id π₂) z₀) →
        ∫ n : ℕ, (n.descFactorial k : ℝ) ∂(discGenCompletionLaw h π₁) =
          ∫ n : ℕ, (n.descFactorial k : ℝ) ∂(discGenCompletionLaw h π₂) := by rfl

/-- Condition (D): `discGenSuccessProb h π = λ * g(z₀)` for
some `z₀ ∈ (0, 1)`, `λ > 0`, and all finitely-supported positive base laws `π`. -/
def HasProportionalSinglePointSufficiency (h : ℕ → ℝ) : Prop :=
  ∃ z₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ lam > 0,
    ∀ π : Measure ℕ, IsFinitelySupportedPosLaw π → discGenSuccessProb h π = lam * pgf id π z₀

/-- Unapplied defining equation for `HasProportionalSinglePointSufficiency`. -/
theorem hasProportionalSinglePointSufficiency_def :
    HasProportionalSinglePointSufficiency = fun h : ℕ → ℝ ↦
      ∃ z₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ lam > 0, ∀ π : Measure ℕ,
        IsFinitelySupportedPosLaw π → discGenSuccessProb h π = lam * pgf id π z₀ := by rfl

@[simp]
theorem hasProportionalSinglePointSufficiency_iff (h : ℕ → ℝ) :
    HasProportionalSinglePointSufficiency h ↔
      ∃ z₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ lam > 0, ∀ π : Measure ℕ,
        IsFinitelySupportedPosLaw π → discGenSuccessProb h π = lam * pgf id π z₀ := by rfl

/-- Strict monotonicity of the Dirac expected completion time `j ↦ F(j) / S(j)` on `ℕ`, confirming
non-degeneracy of the local Möbius transformations in Step 3. -/
theorem discCumSurvival_div_discSurvival_strictMono {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h) :
    StrictMono (fun j : ℕ ↦ discCumSurvival h j / discSurvival h j) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  rw [div_lt_div_iff₀ (discSurvival_pos hh j) (discSurvival_pos hh (j + 1))]
  have hdiff : discCumSurvival h (j + 1) * discSurvival h j -
      discCumSurvival h j * discSurvival h (j + 1) =
      discSurvival h j * (discSurvival h j + h (j + 1) * discCumSurvival h j) := by
    rw [discCumSurvival_succ, discSurvival_succ]; ring
  linarith [mul_pos (discSurvival_pos hh j) (add_pos_of_pos_of_nonneg (discSurvival_pos hh j)
    (mul_nonneg (hh.rate_mem (j + 1) (by omega)).1.le (discCumSurvival_nonneg hh j)))]

private lemma mobius_slope_ratio_eq_of_eq_on_Icc (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ u₁ u₂ : ℝ)
    (hu : u₁ < u₂) (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0)
    (hden₁ : ∀ v ∈ Set.Icc u₁ u₂, C₁ * v + D₁ ≠ 0)
    (hden₂ : ∀ v ∈ Set.Icc u₁ u₂, C₂ * v + D₂ ≠ 0)
    (heq : ∀ v ∈ Set.Icc u₁ u₂, (A₁ * v + B₁) / (C₁ * v + D₁) = (A₂ * v + B₂) / (C₂ * v + D₂)) :
    A₁ / C₁ = A₂ / C₂ := by
  let P := A₁ * C₂ - A₂ * C₁; let Q := A₁ * D₂ + B₁ * C₂ - A₂ * D₁ - B₂ * C₁
  let R := B₁ * D₂ - B₂ * D₁; let v₂ := (u₁ + u₂) / 2
  have hquad : ∀ v ∈ Set.Icc u₁ u₂, P * v ^ 2 + Q * v + R = 0 := fun v hv ↦ by
    have hmul := (div_eq_div_iff (hden₁ v hv) (hden₂ v hv)).mp (heq v hv)
    dsimp [P, Q, R]
    linarith [show (A₁ * v + B₁) * (C₂ * v + D₂) - (A₂ * v + B₂) * (C₁ * v + D₁) =
      (A₁ * C₂ - A₂ * C₁) * v ^ 2 + (A₁ * D₂ + B₁ * C₂ - A₂ * D₁ - B₂ * C₁) * v +
        (B₁ * D₂ - B₂ * D₁) by ring]
  have h1 := hquad u₁ ⟨le_rfl, hu.le⟩
  have h2 := hquad v₂ ⟨by dsimp [v₂]; linarith, by dsimp [v₂]; linarith⟩
  have h3 := hquad u₂ ⟨hu.le, le_rfl⟩
  have hvand : P * ((u₂ - u₁) ^ 3 / 4) =
      ((u₂ - u₁) / 2) * (P * u₁ ^ 2 + Q * u₁ + R) -
        (u₂ - u₁) * (P * v₂ ^ 2 + Q * v₂ + R) +
        ((u₂ - u₁) / 2) * (P * u₂ ^ 2 + Q * u₂ + R) := by dsimp [v₂]; ring
  rw [h1, h2, h3] at hvand
  have hP0 : P * ((u₂ - u₁) ^ 3 / 4) = 0 := by linarith
  have hcube_pos : 0 < (u₂ - u₁) ^ 3 / 4 := by have := sub_pos.mpr hu; positivity
  exact (div_eq_div_iff hC₁ hC₂).mpr (sub_eq_zero.mp ((mul_eq_zero.mp hP0).resolve_right
    hcube_pos.ne'))

private lemma exists_twoPoint_mobius_eval {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h)
    {z₀ : ℝ} (hz₀ : z₀ ∈ Set.Ioo (0 : ℝ) 1) {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    {v : ℝ} (hv : v ∈ Set.Icc (z₀ ^ b) (z₀ ^ a)) :
    (discSurvival h a - discSurvival h b) * v +
        (discSurvival h b * z₀ ^ a - discSurvival h a * z₀ ^ b) ≠ 0 ∧
      ∃ π : Measure ℕ, IsFinitelySupportedPosLaw π ∧ pgf id π z₀ = v ∧
        ∫ n : ℕ, (n : ℝ) ∂(discGenCompletionLaw h π) =
          ((discCumSurvival h a - discCumSurvival h b) * v +
            (discCumSurvival h b * z₀ ^ a - discCumSurvival h a * z₀ ^ b)) /
          ((discSurvival h a - discSurvival h b) * v +
            (discSurvival h b * z₀ ^ a - discSurvival h a * z₀ ^ b)) := by
  have hza_pos : 0 < z₀ ^ a - z₀ ^ b := sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ hz₀.1 hz₀.2 hab)
  let α := (v - z₀ ^ b) / (z₀ ^ a - z₀ ^ b)
  have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hv.1) hza_pos.le,
      (div_le_one hza_pos).mpr (sub_le_sub_right hv.2 _)⟩
  have hb : 1 ≤ b := by omega
  have hcomb_pos : 0 < α * discSurvival h a + (1 - α) * discSurvival h b := by
    linarith [mul_nonneg hα.1 (sub_pos.mpr (discSurvival_strictAnti hh hab)).le,
      discSurvival_pos hh b]
  have hden_eq : (discSurvival h a - discSurvival h b) * v +
      (discSurvival h b * z₀ ^ a - discSurvival h a * z₀ ^ b) =
      (z₀ ^ a - z₀ ^ b) * (α * discSurvival h a + (1 - α) * discSurvival h b) := by
    dsimp [α]; field_simp [hza_pos.ne']; ring
  have hnum_eq : (discCumSurvival h a - discCumSurvival h b) * v +
      (discCumSurvival h b * z₀ ^ a - discCumSurvival h a * z₀ ^ b) =
      (z₀ ^ a - z₀ ^ b) * (α * discCumSurvival h a + (1 - α) * discCumSurvival h b) := by
    dsimp [α]; field_simp [hza_pos.ne']; ring
  refine ⟨by rw [hden_eq]; exact mul_ne_zero hza_pos.ne' hcomb_pos.ne',
    twoPointPosLaw a b α, isFinitelySupportedPosLaw_twoPointPosLaw ha hb hα,
    by rw [pgf_twoPointPosLaw hα z₀]; dsimp [α]; field_simp [hza_pos.ne']; ring,
    by rw [integral_discGenCompletionLaw_twoPointPosLaw hh ha hb hα, hnum_eq, hden_eq,
      mul_div_mul_left _ _ hza_pos.ne']⟩

/-- Remark 3.7 and the `k = 1` core of `(C) ⇒ (A)` in Theorem 3.6: if
`E[T]` depends on finitely-supported `T₀` solely through a single PGF evaluation `g(z₀)` for some
`z₀ ∈ (0, 1)`, Möbius rigidity forces `h` to have geometric tail. -/
theorem isGeomTailHazard_of_mean_singlePoint {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h)
    {z₀ : ℝ} (hz₀ : z₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hmean : ∀ π₁ π₂ : Measure ℕ, IsFinitelySupportedPosLaw π₁ → IsFinitelySupportedPosLaw π₂ →
      pgf id π₁ z₀ = pgf id π₂ z₀ →
      ∫ n : ℕ, (n : ℝ) ∂(discGenCompletionLaw h π₁) =
        ∫ n : ℕ, (n : ℝ) ∂(discGenCompletionLaw h π₂)) :
    IsGeomTailHazard h := by
  have hpair_eq : ∀ {a₁ b₁ a₂ b₂ : ℕ}, 1 ≤ a₁ → a₁ < b₁ → 1 ≤ a₂ → a₂ < b₂ →
      Set.Icc (z₀ ^ b₁) (z₀ ^ a₁) ⊆ Set.Icc (z₀ ^ b₂) (z₀ ^ a₂) →
      (discCumSurvival h a₁ - discCumSurvival h b₁) / (discSurvival h a₁ - discSurvival h b₁) =
        (discCumSurvival h a₂ - discCumSurvival h b₂) /
          (discSurvival h a₂ - discSurvival h b₂) := by
    intro a₁ b₁ a₂ b₂ ha₁ hab₁ ha₂ hab₂ hsub
    refine mobius_slope_ratio_eq_of_eq_on_Icc
      (discCumSurvival h a₁ - discCumSurvival h b₁)
      (discCumSurvival h b₁ * z₀ ^ a₁ - discCumSurvival h a₁ * z₀ ^ b₁)
      (discSurvival h a₁ - discSurvival h b₁)
      (discSurvival h b₁ * z₀ ^ a₁ - discSurvival h a₁ * z₀ ^ b₁)
      (discCumSurvival h a₂ - discCumSurvival h b₂)
      (discCumSurvival h b₂ * z₀ ^ a₂ - discCumSurvival h a₂ * z₀ ^ b₂)
      (discSurvival h a₂ - discSurvival h b₂)
      (discSurvival h b₂ * z₀ ^ a₂ - discSurvival h a₂ * z₀ ^ b₂)
      (z₀ ^ b₁) (z₀ ^ a₁) (pow_lt_pow_right_of_lt_one₀ hz₀.1 hz₀.2 hab₁)
      (sub_pos.mpr (discSurvival_strictAnti hh hab₁)).ne'
      (sub_pos.mpr (discSurvival_strictAnti hh hab₂)).ne'
      (fun v hv ↦ (exists_twoPoint_mobius_eval hh hz₀ ha₁ hab₁ hv).1)
      (fun v hv ↦ (exists_twoPoint_mobius_eval hh hz₀ ha₂ hab₂ (hsub hv)).1) fun v hv ↦ ?_
    obtain ⟨_, π₁, hπ₁, hg₁, hE₁⟩ := exists_twoPoint_mobius_eval hh hz₀ ha₁ hab₁ hv
    obtain ⟨_, π₂, hπ₂, hg₂, hE₂⟩ := exists_twoPoint_mobius_eval hh hz₀ ha₂ hab₂ (hsub hv)
    rw [← hE₁, ← hE₂]; exact hmean π₁ π₂ hπ₁ hπ₂ (hg₁.trans hg₂.symm)
  have hratio_const : ∀ j ≥ 1,
      (discCumSurvival h j - discCumSurvival h (j + 1)) /
          (discSurvival h j - discSurvival h (j + 1)) =
        (discCumSurvival h 1 - discCumSurvival h 2) / (discSurvival h 1 - discSurvival h 2) := by
    intro j hj
    have hsub₁ : Set.Icc (z₀ ^ (j + 1)) (z₀ ^ j) ⊆ Set.Icc (z₀ ^ (j + 1)) (z₀ ^ 1) :=
      Set.Icc_subset_Icc_right (pow_le_pow_of_le_one hz₀.1.le hz₀.2.le hj)
    have hsub₂ : Set.Icc (z₀ ^ 2) (z₀ ^ 1) ⊆ Set.Icc (z₀ ^ (j + 1)) (z₀ ^ 1) :=
      Set.Icc_subset_Icc_left (pow_le_pow_of_le_one hz₀.1.le hz₀.2.le (by omega))
    exact (hpair_eq hj (by omega) le_rfl (by omega) hsub₁).trans
      (hpair_eq le_rfl (by omega) le_rfl (by omega) hsub₂).symm
  have hstep_eval : ∀ j ≥ 1,
      (discCumSurvival h j - discCumSurvival h (j + 1)) /
        (discSurvival h j - discSurvival h (j + 1)) = -1 / h (j + 1) := fun j _ ↦ by
    have hSj : discSurvival h j ≠ 0 := (discSurvival_pos hh j).ne'
    have hhj : h (j + 1) ≠ 0 := (hh.rate_mem (j + 1) (by omega)).1.ne'
    rw [discCumSurvival_succ, discSurvival_sub_succ]; field_simp [hSj, hhj]; ring
  have h1_mem := hh.rate_mem 1 le_rfl
  have h2_mem := hh.rate_mem 2 (by omega)
  rw [isGeomTailHazard_iff]
  refine ⟨1 - h 1, ⟨by linarith [h1_mem.2], by linarith [h1_mem.1]⟩, h 2, h2_mem, by ring,
    fun t ht ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hj1 : 1 ≤ j + 1 := by omega
  have heq := hratio_const (j + 1) hj1
  rw [hstep_eval (j + 1) hj1, show (2 : ℕ) = 1 + 1 from rfl, hstep_eval 1 le_rfl] at heq
  have hhj : h (j + 1 + 1) ≠ 0 := (hh.rate_mem (j + 1 + 1) (by omega)).1.ne'
  linarith [(div_eq_div_iff hhj h2_mem.1.ne').mp heq]

/-! ### Proof of the Four-Way Characterization Theorem -/

/-- Implication `(B) ⇒ (C)` of Theorem 3.6: uniform affine PGF structure implies discrete
derivative reduction for all factorial moments `k ≥ 1`. -/
theorem hasDiscreteDerivativeReduction_of_hasUniformAffinePGF {h : ℕ → ℝ}
    (hh : IsDiscreteHazardMech h) (haff : HasUniformAffinePGF (discGenCompletionLaw h)) :
    HasDiscreteDerivativeReduction h := by
  rw [hasUniformAffinePGF_iff] at haff
  rcases haff with ⟨a, b, c, d, u₀, κ, hu₀, ha, hb, hc, hd, _, _, hrep⟩
  have hmatch : b 1 = d 1 ∧ a 1 = c 1 := by
    refine affinePGF_coeff_match_at_one (κ := κ) hu₀
      (fun n ↦ (hrep (Measure.dirac (n + 1)) inferInstance (by simp)).1) fun n ↦ ?_
    have hprob_dir : IsProbabilityMeasure (Measure.dirac (n + 1)) := inferInstance
    have h0_dir : (Measure.dirac (n + 1) : Measure ℕ) {0} = 0 := by simp
    let _ := isProbabilityMeasure_discGenCompletionLaw hh h0_dir
    have hev := (hrep (Measure.dirac (n + 1)) hprob_dir h0_dir).2.eq_of_nhds
    rw [pgf_one, probReal_univ] at hev; exact hev.symm
  refine ⟨u₀, hu₀, fun k hk π₁ π₂ hπ₁ hπ₂ hjet ↦ ?_⟩
  let _ : IsProbabilityMeasure π₁ := hπ₁.1
  let _ : IsProbabilityMeasure π₂ := hπ₂.1
  rw [← (iteratedDeriv_pgf_discGenCompletionLaw_one hh hπ₁ k).2,
    ← (iteratedDeriv_pgf_discGenCompletionLaw_one hh hπ₂ k).2,
    (hrep π₁ hπ₁.1 hπ₁.2.1).2.iteratedDeriv_eq k,
    (hrep π₂ hπ₂.1 hπ₂.2.1).2.iteratedDeriv_eq k]
  have hu₀_nhd : u₀ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hu₀.1], hu₀.2⟩
  exact iteratedDeriv_affineRatio_eq_of_jet_eq hk ha.contDiffAt hb.contDiffAt hc.contDiffAt
    hd.contDiffAt (analyticOnNhd_pgf π₁ u₀ hu₀_nhd).contDiffAt
    (analyticOnNhd_pgf π₂ u₀ hu₀_nhd).contDiffAt hmatch.2 hmatch.1
    (by simpa [affineDen_apply] using (hrep π₁ hπ₁.1 hπ₁.2.1).1) hjet

/-- Implication `(C) ⇒ (A)` of Theorem 3.6: discrete derivative reduction implies geometric-tail
catastrophe via its `k = 1` specialization (`isGeomTailHazard_of_mean_singlePoint`). -/
theorem isGeomTailHazard_of_hasDiscreteDerivativeReduction {h : ℕ → ℝ}
    (hh : IsDiscreteHazardMech h) (hdrp : HasDiscreteDerivativeReduction h) :
    IsGeomTailHazard h := by
  rcases hdrp with ⟨z₀, hz₀, hred⟩
  refine isGeomTailHazard_of_mean_singlePoint hh hz₀ fun π₁ π₂ hπ₁ hπ₂ hg ↦ ?_
  have hk1 := hred 1 le_rfl π₁ π₂ hπ₁ hπ₂ fun j hj ↦ by
    obtain rfl : j = 0 := by omega
    simpa using hg
  simpa [Nat.descFactorial_one] using hk1

/-- Equivalence `(A) ⇔ (D)` of Theorem 3.6: geometric-tail catastrophe is equivalent to
proportional single-point sufficiency among age-based hazard mechanisms. -/
theorem isGeomTailHazard_iff_proportionalSinglePoint {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h) :
    IsGeomTailHazard h ↔ HasProportionalSinglePointSufficiency h := by
  refine ⟨fun hg ↦ ?_, fun ⟨z₀, hz₀, lam, hlam, hprop⟩ ↦ ?_⟩
  · rcases (isGeomTailHazard_iff h).mp hg with ⟨a, ha, q, hq, h1, htail⟩
    refine ⟨1 - q, ⟨by linarith [hq.2], by linarith [hq.1]⟩, a / (1 - q),
      div_pos ha.1 (sub_pos.mpr hq.2), fun π hπ ↦ ?_⟩
    let _ : IsProbabilityMeasure π := hπ.1
    exact discGenSuccessProb_of_geomTail hq h1 htail hπ.2.1
  · have hS : ∀ t ≥ 1, discSurvival h t = lam * z₀ ^ t := fun t ht ↦ by
      have hd := hprop (Measure.dirac t) (isFinitelySupportedPosLaw_dirac ht)
      rw [discGenSuccessProb_dirac] at hd; simpa [pgf_def] using hd
    have hS1 : lam * z₀ = 1 - h 1 := by
      have h1 := hS 1 le_rfl
      rw [discSurvival_apply, show Finset.Icc 1 1 = {1} by decide, Finset.prod_singleton,
        pow_one] at h1; exact h1.symm
    have h1_mem := hh.rate_mem 1 le_rfl
    refine (isGeomTailHazard_iff_discSurvival h).mpr
      ⟨lam * z₀, ⟨by linarith [h1_mem.2], by linarith [h1_mem.1]⟩,
        1 - z₀, ⟨by linarith [hz₀.2], by linarith [hz₀.1]⟩, fun t ht ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [hS (m + 1) (by omega), Nat.add_sub_cancel, show 1 - (1 - z₀) = z₀ by ring, pow_succ]; ring

/-- Theorem 1.2 / Theorem 3.6: among discrete age-based
catastrophe mechanisms `h` (`h_t ∈ (0, 1)` for `t ≥ 1`), geometric-tail catastrophe, uniform affine
PGF structure, derivative reduction, and proportional single-point sufficiency are equivalent. -/
theorem discreteHazardMech_geomTail_tfae {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h) :
    [IsGeomTailHazard h,
     HasUniformAffinePGF (discGenCompletionLaw h),
     HasDiscreteDerivativeReduction h,
     HasProportionalSinglePointSufficiency h].TFAE := by
  tfae_have 1 → 2 := hasUniformAffinePGF_discGenCompletionLaw_of_geomTail
  tfae_have 2 → 3 := hasDiscreteDerivativeReduction_of_hasUniformAffinePGF hh
  tfae_have 3 → 1 := isGeomTailHazard_of_hasDiscreteDerivativeReduction hh
  tfae_have 1 ↔ 4 := isGeomTailHazard_iff_proportionalSinglePoint hh
  tfae_finish

/-! ### Full Memorylessness, Example, and Proportionality -/

/-- Corollary 3.8: full memorylessness
(`h_t ≡ q ∈ (0, 1)` for `t ≥ 1`) is equivalent to literal single-point PGF evaluation `p = g(z₀)`
for all finitely-supported positive base laws (`λ = 1` in condition (D)). -/
theorem full_memoryless_iff_singlePoint_pgf (h : ℕ → ℝ) :
    (∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ 1, h t = q) ↔
      (∃ z₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ π : Measure ℕ,
        IsFinitelySupportedPosLaw π → discGenSuccessProb h π = pgf id π z₀) := by
  refine ⟨fun ⟨q, hq, hconst⟩ ↦ ?_, fun ⟨z₀, hz₀, heval⟩ ↦ ?_⟩
  · refine ⟨1 - q, ⟨by linarith [hq.2], by linarith [hq.1]⟩, fun π hπ ↦ ?_⟩
    let _ : IsProbabilityMeasure π := hπ.1
    have h1 : h 1 = 1 - (1 - q) := by rw [hconst 1 le_rfl]; ring
    rw [discGenSuccessProb_of_geomTail hq h1 (fun t ht ↦ hconst t (by omega)) hπ.2.1,
      div_self (sub_pos.mpr hq.2).ne', one_mul]
  · have hS : ∀ t ≥ 1, discSurvival h t = z₀ ^ t := fun t ht ↦ by
      have hd := heval (Measure.dirac t) (isFinitelySupportedPosLaw_dirac ht)
      rw [discGenSuccessProb_dirac] at hd; simpa [pgf_def] using hd
    refine ⟨1 - z₀, ⟨by linarith [hz₀.2], by linarith [hz₀.1]⟩, fun t ht ↦ ?_⟩
    rcases eq_or_ne t 1 with rfl | ht1
    · have h1 := hS 1 le_rfl
      rw [discSurvival_apply, show Finset.Icc 1 1 = {1} by decide, Finset.prod_singleton,
        pow_one] at h1; linarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ t by omega)
      have hm1 := hS (m + 1) (by omega)
      have hm2 := hS (m + 1 + 1) (by omega)
      rw [discSurvival_succ, hm1, pow_succ z₀ (m + 1)] at hm2
      linarith [mul_left_cancel₀ (pow_pos hz₀.1 (m + 1)).ne' hm2]

/-- Parameter form of Corollary 3.8: for a geometric-tail mechanism
with parameters `(a, q)` (`s = 1 - q`), full memorylessness (`h_t = q` for `t ≥ 1`), `a = 1 - q`
(`λ = a / s = 1`), and `p = g(1 - q)` are equivalent. -/
theorem geomTail_full_memoryless_tfae {h : ℕ → ℝ} {a q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (h1 : h 1 = 1 - a) (htail : ∀ t ≥ 2, h t = q) :
    [∀ t ≥ 1, h t = q,
     a / (1 - q) = 1,
     ∀ π : Measure ℕ, IsFinitelySupportedPosLaw π →
       discGenSuccessProb h π = pgf id π (1 - q)].TFAE := by
  have hs : 1 - q ≠ 0 := (sub_pos.mpr hq.2).ne'
  tfae_have 1 → 2 := fun hconst ↦ by
    have ha_eq : a = 1 - q := by linarith [hconst 1 le_rfl]
    rw [ha_eq, div_self hs]
  tfae_have 2 → 3 := fun hdiv π hπ ↦ by
    let _ : IsProbabilityMeasure π := hπ.1
    rw [discGenSuccessProb_of_geomTail hq h1 htail hπ.2.1, hdiv, one_mul]
  tfae_have 3 → 1 := fun heval t ht ↦ by
    rcases eq_or_ne t 1 with rfl | ht1
    · have hd := heval (Measure.dirac 1) (isFinitelySupportedPosLaw_dirac le_rfl)
      let _ : IsProbabilityMeasure (Measure.dirac 1) := inferInstance
      rw [discGenSuccessProb_of_geomTail hq h1 htail (by simp)] at hd
      simp only [pgf_def, id_eq, integral_dirac, pow_one] at hd
      have hdiv : a / (1 - q) = 1 := mul_right_cancel₀ hs (by linarith)
      have ha_eq : a = 1 - q := (div_eq_one_iff_eq hs).mp hdiv
      linarith
    · exact htail t (by omega)
  tfae_finish

/-- Canonical non-memoryless geometric-tail hazard mechanism from Example 3.9: `h_1 = 1 / 2` and
`h_t = 1 / 4` for `t ≥ 2`. -/
def exampleGeomTailHazard (t : ℕ) : ℝ := if t = 1 then 1 / 2 else 1 / 4

/-- Unapplied defining equation for `exampleGeomTailHazard`. -/
theorem exampleGeomTailHazard_def :
    exampleGeomTailHazard = fun t : ℕ ↦ if t = 1 then 1 / 2 else 1 / 4 := by rfl

@[simp]
theorem exampleGeomTailHazard_apply (t : ℕ) :
    exampleGeomTailHazard t = if t = 1 then 1 / 2 else 1 / 4 := by rfl

/-- Example 3.9: `exampleGeomTailHazard` is a valid geometric-tail hazard
mechanism (`a = 1 / 2`, `q = 1 / 4`, `s = 3 / 4`) with `S(t) = (1 / 2) * (3 / 4) ^ (t - 1)`,
`p = (2 / 3) * g(3 / 4)`, uniform affine PGF structure (`α_N(1) = α_D(1) = 1 / 8`), and is strictly
not memoryless. -/
theorem exampleGeomTailHazard_properties :
    IsGeomTailHazard exampleGeomTailHazard ∧
    IsDiscreteHazardMech exampleGeomTailHazard ∧
    (∀ t ≥ 1, discSurvival exampleGeomTailHazard t = (1 / 2 : ℝ) * (3 / 4) ^ (t - 1)) ∧
    (∀ π : Measure ℕ, IsProbabilityMeasure π → π {0} = 0 →
      discGenSuccessProb exampleGeomTailHazard π = (2 / 3 : ℝ) * pgf id π (3 / 4)) ∧
    HasUniformAffinePGF (discGenCompletionLaw exampleGeomTailHazard) ∧
    ((fun w : ℝ ↦ (1 / 2 : ℝ) * (1 - w * (3 / 4))) 1 = 1 / 8 ∧
      (fun w : ℝ ↦ (1 / 2 : ℝ) * (1 / 4) * w) 1 = 1 / 8) ∧
    ¬ ∃ q : ℝ, ∀ t ≥ 1, exampleGeomTailHazard t = q := by
  have ha : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hq : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have h1 : exampleGeomTailHazard 1 = 1 - 1 / 2 := by norm_num
  have htail : ∀ t ≥ 2, exampleGeomTailHazard t = 1 / 4 := fun t ht ↦ by simp [show t ≠ 1 by omega]
  have hg := (isGeomTailHazard_iff exampleGeomTailHazard).mpr ⟨1 / 2, ha, 1 / 4, hq, h1, htail⟩
  refine ⟨hg, hg.isDiscreteHazardMech, ?_, ?_,
    hasUniformAffinePGF_discGenCompletionLaw_of_geomTail hg, ⟨by norm_num, by norm_num⟩, ?_⟩
  · intro t ht; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
    induction m with
    | zero =>
      rw [zero_add, discSurvival_apply, show Finset.Icc 1 1 = {1} by decide,
        Finset.prod_singleton]; norm_num
    | succ m ih =>
      rw [discSurvival_succ, ih (by omega), htail (m + 1 + 1) (by omega)]
      simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
  · intro π hprob hπ0; let _ : IsProbabilityMeasure π := hprob
    rw [discGenSuccessProb_of_geomTail hq h1 htail hπ0]; norm_num
  · rintro ⟨q, hconst⟩
    have h_one := hconst 1 le_rfl; have h_two := hconst 2 (by omega)
    simp only [exampleGeomTailHazard_apply] at h_one h_two; norm_num at h_one h_two; linarith

private lemma discGenSuccessProb_of_affine_survival {h : ℕ → ℝ} {z₀ lam μ : ℝ}
    (hz₀ : z₀ ∈ Set.Ioo (0 : ℝ) 1) (hS : ∀ j ≥ 1, discSurvival h j = lam * z₀ ^ j + μ)
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ0 : π {0} = 0) :
    discGenSuccessProb h π = lam * pgf id π z₀ + μ := by
  have hsum_z : HasSum (fun j : ℕ ↦ lam * (π.real {j} * z₀ ^ j)) (lam * pgf id π z₀) :=
    (hasSum_pgf π (t := z₀) (abs_le.mpr ⟨by linarith [hz₀.1], hz₀.2.le⟩)).mul_left lam
  have hsum_1 : HasSum (fun j : ℕ ↦ μ * (π.real {j} * (1 : ℝ) ^ j)) μ := by
    simpa [pgf_one] using (hasSum_pgf π (t := 1) (by norm_num)).mul_left μ
  rw [discGenSuccessProb_apply]
  refine ((hsum_z.add hsum_1).congr_fun fun j ↦ ?_).tsum_eq
  rcases eq_or_ne j 0 with rfl | hj0
  · simp [measureReal_def, hπ0]
  · rw [hS j (Nat.one_le_iff_ne_zero.mpr hj0), one_pow]; ring

/-- Remark 3.10, part 1: weakening proportional single-point
sufficiency to arbitrary functional dependence `p = φ(g(z₀))` on finitely-supported positive base
laws forces `S(j) = λ * z₀ ^ j + μ` (`j ≥ 1`) and `p = λ * g(z₀) + μ` with `λ > 0`. -/
theorem functional_singlePoint_forces_affine {h : ℕ → ℝ} (hh : IsDiscreteHazardMech h)
    {z₀ : ℝ} (hz₀ : z₀ ∈ Set.Ioo (0 : ℝ) 1) {φ : ℝ → ℝ}
    (hφ : ∀ π : Measure ℕ, IsFinitelySupportedPosLaw π →
      discGenSuccessProb h π = φ (pgf id π z₀)) :
    ∃ lam > 0, ∃ μ : ℝ,
      (∀ j ≥ 1, discSurvival h j = lam * z₀ ^ j + μ) ∧
      (∀ π : Measure ℕ, IsFinitelySupportedPosLaw π →
        discGenSuccessProb h π = lam * pgf id π z₀ + μ) := by
  have hz12 : z₀ ^ 2 < z₀ := by
    simpa [pow_one] using pow_lt_pow_right_of_lt_one₀ hz₀.1 hz₀.2 (by omega : 1 < 2)
  have hdz12 : 0 < z₀ - z₀ ^ 2 := sub_pos.mpr hz12
  let lam := (discSurvival h 1 - discSurvival h 2) / (z₀ - z₀ ^ 2)
  let μ := discSurvival h 1 - lam * z₀
  have hlam : 0 < lam := div_pos (sub_pos.mpr (discSurvival_strictAnti hh (by omega))) hdz12
  have hlam_mul : lam * (z₀ - z₀ ^ 2) = discSurvival h 1 - discSurvival h 2 :=
    div_mul_cancel₀ _ hdz12.ne'
  have hS2 : discSurvival h 2 = lam * z₀ ^ 2 + μ := by dsimp [μ]; linarith
  have hS : ∀ j ≥ 1, discSurvival h j = lam * z₀ ^ j + μ := by
    intro j hj
    rcases lt_trichotomy j 2 with hj1 | rfl | hj3
    · obtain rfl : j = 1 := by omega
      dsimp [μ]; ring
    · exact hS2
    · have hzj : z₀ ^ j < z₀ ^ 2 := pow_lt_pow_right_of_lt_one₀ hz₀.1 hz₀.2 hj3
      have hdz1j : 0 < z₀ - z₀ ^ j := by linarith
      let α := (z₀ ^ 2 - z₀ ^ j) / (z₀ - z₀ ^ j)
      have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hzj.le) hdz1j.le, (div_le_one hdz1j).mpr (by linarith)⟩
      have hg_eq : pgf id (twoPointPosLaw 1 j α) z₀ = pgf id (Measure.dirac 2) z₀ := by
        rw [pgf_twoPointPosLaw hα z₀, show pgf id (Measure.dirac 2) z₀ = z₀ ^ 2 by simp [pgf_def]]
        dsimp [α]; field_simp [hdz1j.ne']; ring
      have hp_eq : discGenSuccessProb h (twoPointPosLaw 1 j α) =
          discGenSuccessProb h (Measure.dirac 2) := by
        rw [hφ _ (isFinitelySupportedPosLaw_twoPointPosLaw le_rfl hj hα),
          hφ _ (isFinitelySupportedPosLaw_dirac (by omega)), hg_eq]
      rw [discGenSuccessProb_twoPointPosLaw h 1 j hα, discGenSuccessProb_dirac] at hp_eq
      have h1_α : 1 - α = (z₀ - z₀ ^ 2) / (z₀ - z₀ ^ j) := by
        dsimp [α]; field_simp [hdz1j.ne']; ring
      have h1_α_pos : 0 < 1 - α := by rw [h1_α]; exact div_pos hdz12 hdz1j
      have hlin : (1 - α) * (discSurvival h j - (lam * z₀ ^ j + μ)) = 0 := by
        have hS1 : discSurvival h 1 = lam * z₀ + μ := by dsimp [μ]; ring
        have hcomb : α * (lam * z₀ + μ) + (1 - α) * (lam * z₀ ^ j + μ) = lam * z₀ ^ 2 + μ := by
          dsimp [α]; field_simp [hdz1j.ne']; ring
        linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left h1_α_pos.ne')
  refine ⟨lam, hlam, μ, hS, fun π hπ ↦ ?_⟩
  let _ : IsProbabilityMeasure π := hπ.1
  exact discGenSuccessProb_of_affine_survival hz₀ hS hπ.2.1

/-- Hazard sequence realizing the affine-shifted geometric survival `S(t) = λ * z₀ ^ t + μ`
(`t ≥ 1`) from Remark 3.10. -/
def affineSurvivalHazard (z₀ lam μ : ℝ) (t : ℕ) : ℝ :=
  if t = 1 then 1 - (lam * z₀ + μ)
  else lam * z₀ ^ (t - 1) * (1 - z₀) / (lam * z₀ ^ (t - 1) + μ)

/-- Unapplied defining equation for `affineSurvivalHazard`. -/
theorem affineSurvivalHazard_def :
    affineSurvivalHazard = fun (z₀ lam μ : ℝ) (t : ℕ) ↦
      if t = 1 then 1 - (lam * z₀ + μ)
      else lam * z₀ ^ (t - 1) * (1 - z₀) / (lam * z₀ ^ (t - 1) + μ) := by rfl

@[simp]
theorem affineSurvivalHazard_apply (z₀ lam μ : ℝ) (t : ℕ) :
    affineSurvivalHazard z₀ lam μ t =
      if t = 1 then 1 - (lam * z₀ + μ)
      else lam * z₀ ^ (t - 1) * (1 - z₀) / (lam * z₀ ^ (t - 1) + μ) := by rfl

/-- For `z₀ ∈ (0, 1)`, `λ > 0`, `μ > 0` with `λ * z₀ + μ < 1`, `affineSurvivalHazard z₀ lam μ` is a
valid age-based hazard mechanism with survival `S(t) = λ * z₀ ^ t + μ` (`t ≥ 1`). -/
theorem isDiscreteHazardMech_and_survival_affineSurvivalHazard {z₀ lam μ : ℝ}
    (hz₀ : z₀ ∈ Set.Ioo (0 : ℝ) 1) (hlam : 0 < lam) (hμ : 0 < μ)
    (hsum : lam * z₀ + μ < 1) :
    IsDiscreteHazardMech (affineSurvivalHazard z₀ lam μ) ∧
      ∀ t ≥ 1, discSurvival (affineSurvivalHazard z₀ lam μ) t = lam * z₀ ^ t + μ := by
  have hh : IsDiscreteHazardMech (affineSurvivalHazard z₀ lam μ) := ⟨fun t ht ↦ by
    rcases eq_or_ne t 1 with rfl | ht1
    · simp only [affineSurvivalHazard_apply, ↓reduceIte]
      exact ⟨by linarith, by nlinarith [hz₀.1]⟩
    · simp only [affineSurvivalHazard_apply, ht1, ↓reduceIte]
      have hpow : 0 < z₀ ^ (t - 1) := pow_pos hz₀.1 (t - 1)
      have h1z : 0 < 1 - z₀ := sub_pos.mpr hz₀.2
      have hden : 0 < lam * z₀ ^ (t - 1) + μ := by positivity
      exact ⟨div_pos (by positivity) hden, (div_lt_one hden).mpr (by nlinarith [hz₀.1])⟩⟩
  refine ⟨hh, fun t ht ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction m with
  | zero =>
    rw [zero_add, discSurvival_apply, show Finset.Icc 1 1 = {1} by decide, Finset.prod_singleton,
      affineSurvivalHazard_apply]; simp
  | succ m ih =>
    have hne : m + 1 + 1 ≠ 1 := by omega
    have hden : 0 < lam * z₀ ^ (m + 1) + μ := add_pos (mul_pos hlam (pow_pos hz₀.1 (m + 1))) hμ
    rw [discSurvival_succ, ih (by omega), affineSurvivalHazard_apply]
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel]; field_simp [hden.ne']
    rw [pow_succ z₀ (m + 1)]; ring

/-- Remark 3.10, part 2: when `μ > 0`, `affineSurvivalHazard` has
affine single-point success probability `p = λ * g(z₀) + μ` and `h_t → 0` as `t → ∞`, hence
violates geometric-tail catastrophe, uniform affine PGF structure, discrete derivative reduction,
and proportional single-point sufficiency. -/
theorem affineSurvivalHazard_counterexample {z₀ lam μ : ℝ}
    (hz₀ : z₀ ∈ Set.Ioo (0 : ℝ) 1) (hlam : 0 < lam) (hμ : 0 < μ) (hsum : lam * z₀ + μ < 1) :
    (∀ π : Measure ℕ, IsProbabilityMeasure π → π {0} = 0 →
      discGenSuccessProb (affineSurvivalHazard z₀ lam μ) π = lam * pgf id π z₀ + μ) ∧
    Tendsto (affineSurvivalHazard z₀ lam μ) atTop (𝓝 0) ∧
    ¬ IsGeomTailHazard (affineSurvivalHazard z₀ lam μ) ∧
    ¬ HasUniformAffinePGF (discGenCompletionLaw (affineSurvivalHazard z₀ lam μ)) ∧
    ¬ HasDiscreteDerivativeReduction (affineSurvivalHazard z₀ lam μ) ∧
    ¬ HasProportionalSinglePointSufficiency (affineSurvivalHazard z₀ lam μ) := by
  obtain ⟨hh, hS⟩ := isDiscreteHazardMech_and_survival_affineSurvivalHazard hz₀ hlam hμ hsum
  have hp_eval : ∀ π : Measure ℕ, IsProbabilityMeasure π → π {0} = 0 →
      discGenSuccessProb (affineSurvivalHazard z₀ lam μ) π = lam * pgf id π z₀ + μ :=
    fun π hprob hπ0 ↦ by
      let _ : IsProbabilityMeasure π := hprob
      exact discGenSuccessProb_of_affine_survival hz₀ hS hπ0
  have htend : Tendsto (affineSurvivalHazard z₀ lam μ) atTop (𝓝 0) := by
    have hz_pow : Tendsto (fun t : ℕ ↦ z₀⁻¹ * z₀ ^ t) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hz₀.1.le hz₀.2).const_mul z₀⁻¹
    have hnum : Tendsto (fun t : ℕ ↦ lam * (z₀⁻¹ * z₀ ^ t) * (1 - z₀)) atTop (𝓝 0) := by
      simpa using (hz_pow.const_mul lam).mul_const (1 - z₀)
    have hden : Tendsto (fun t : ℕ ↦ lam * (z₀⁻¹ * z₀ ^ t) + μ) atTop (𝓝 μ) := by
      simpa using (hz_pow.const_mul lam).add tendsto_const_nhds
    have hdiv := hnum.div hden hμ.ne'
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
    have hne : m + 2 ≠ 1 := by omega
    simp only [Pi.div_apply, affineSurvivalHazard_apply, hne, ↓reduceIte,
      show m + 2 - 1 = m + 1 by omega]
    rw [show m + 2 = (m + 1) + 1 from rfl, pow_succ z₀ (m + 1),
      show z₀⁻¹ * (z₀ ^ (m + 1) * z₀) = z₀ ^ (m + 1) by field_simp [hz₀.1.ne']]
  have hnot_geom : ¬ IsGeomTailHazard (affineSurvivalHazard z₀ lam μ) := fun hg ↦ by
    rcases (isGeomTailHazard_iff _).mp hg with ⟨_, _, q, hq, _, htail⟩
    have hq_lim : Tendsto (affineSurvivalHazard z₀ lam μ) atTop (𝓝 q) :=
      tendsto_const_nhds.congr'
        (by filter_upwards [eventually_ge_atTop 2] with t ht; exact (htail t ht).symm)
    linarith [tendsto_nhds_unique htend hq_lim, hq.1]
  have hnot_drp := mt (isGeomTailHazard_of_hasDiscreteDerivativeReduction hh) hnot_geom
  exact ⟨hp_eval, htend, hnot_geom, mt (hasDiscreteDerivativeReduction_of_hasUniformAffinePGF hh)
    hnot_drp, hnot_drp, mt (isGeomTailHazard_iff_proportionalSinglePoint hh).mpr hnot_geom⟩

end Papers.arxiv_2609_16566
