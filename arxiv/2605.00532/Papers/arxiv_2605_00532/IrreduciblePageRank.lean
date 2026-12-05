module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Lorenzo Gregoris,
   Nelly Litvak, "Linking PageRank, Time Reversal, and Policy Evaluation", arXiv:2605.00532,
   https://arxiv.org/abs/2605.00532. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00532.PolicyEvaluation
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Irreducible Discounted Policy Evaluation, Undiscounted Limit, and Resolvent Duality

Formalization of Sections 3.1 and 3.2 (`conference_final.tex`, `arXiv:2605.00532v2`) of
Konstantin Avrachenkov, Lorenzo Gregoris, and Nelly Litvak, *Linking PageRank, Time Reversal, and
Policy Evaluation*.

## Main declarations

- **Section 3.1 (`\label{thm:value_pagerank}`, `\label{eq:vf_pr}`,
  `\label{lem:undiscounted_limit}`)**:
  `valueFunction_eq_pageRankVector` (algebraic proof), `mdpValueFunction_eq_pageRankVector`,
  `markovChainLaw_dirac_timeRevMatrix_eq` (`\label{eq:telescopic}`),
  `valueFunction_eq_pageRankVector_probabilistic` (probabilistic proof),
  `not_isProbVec_rewardRestartVec_zero`, `tendsto_one_sub_mul_valueFunction_nhdsWithin_Iio_one`,
  `tendsto_one_sub_mul_mdpValueFunction_nhdsWithin_Iio_one`.
- **Section 3.2 (`\label{thm:resolvent_conjugacy}`)**: `l2Inner`, `canonicalPairing`,
  `phiDensity`, `toLpOfVec`, `l2Inner_stationaryDist_eq_lp_inner`, `toSignedMeasure`,
  `phiSignedMeasure`, `phiSignedMeasure_absolutelyContinuous`,
  `phiSignedMeasure_stationaryPMF_eq`, `canonicalPairing_eq_integral_toSignedMeasure`,
  `forwardResolvent`, `backwardResolventMeas`, `backwardResolventL2`,
  `inv_one_sub_smul_timeRevMatrix`, `canonicalPairing_mulVec`, `l2Inner_mulVec_timeRevMatrix`,
  `l2Inner_forwardResolvent_eq`, `lpMatrixCLM`, `adjoint_lpMatrixCLM`,
  `adjoint_lpForwardResolvent`, `backwardResolventMeas_phiDensity`,
  `backwardResolventSignedMeasure`, `backwardResolventSignedMeasure_absolutelyContinuous`,
  `backwardResolventSignedMeasure_phiSignedMeasure`.
- **Concrete `Fin 3` 3-cycle witnesses & pairing distinctions**:
  `cycleThreePureMatrix`, `valueFunction_cycleThreePureMatrix_witness`,
  `not_canonicalPairing_mulVec_timeRevMatrix`,
  `not_l2Inner_forwardResolvent_backwardResolventMeas`,
  `not_l2Inner_right_eq_canonicalPairing_phiDensity`.

## Source correspondence

- `conference_final.tex`, Sections 3.1–3.2 (`\label{thm:value_pagerank}`, `\label{eq:vf_pr}`,
  `\label{lem:undiscounted_limit}`, `\label{eq:telescopic}`, `\label{prop:resolvent_adjointness}`,
  `\label{thm:resolvent_conjugacy}`).
-/

public section

namespace Papers.arxiv_2605_00532

open Filter Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace InnerProduct

/-! ### 1. Irreducible discounted PageRank representation (`\label{thm:value_pagerank}`) -/

section IrreducibleValuePageRank

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Irreducible discounted PageRank representation (`\label{thm:value_pagerank}`, algebraic
proof)**: for irreducible row-stochastic `P` on nonempty finite `S`, `0 ≤ γ < 1`, and nonzero
nonnegative `r`, `u = rewardRestartVec r μ` and `w = pageRankVector (timeRevMatrix P μ) γ u` are
probability vectors satisfying
`valueFunction P γ r s = ((∑ x, r x * μ x) / (1 - γ)) * (w s / μ s)` (`\label{eq:vf_pr}`). -/
theorem valueFunction_eq_pageRankVector [Nonempty S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {r : S → ℝ}
    (hr_nn : ∀ s, 0 ≤ r s) (hr_ne : ∃ s, 0 < r s) :
    let μ := stationaryDist P
    let Pstar := timeRevMatrix P μ
    let u := rewardRestartVec r μ
    let w := pageRankVector Pstar γ u
    Matrix.IsProbVec u ∧ Matrix.IsProbVec w ∧
      ∀ s : S, valueFunction P γ r s = ((∑ x, r x * μ x) / (1 - γ)) * (w s / μ s) := by
  intro μ Pstar u w
  have hμ_pos : ∀ s, 0 < μ s := stationaryDist_pos hP hirr
  have hPstar : Pstar ∈ Matrix.rowStochastic ℝ S :=
    timeRevMatrix_mem_rowStochastic hP hμ_pos (vecMul_stationaryDist hP hirr)
  have hu : Matrix.IsProbVec u := isProbVec_rewardRestartVec hr_nn hr_ne hμ_pos
  have hw : Matrix.IsProbVec w := isProbVec_pageRankVector hPstar hγ0 hγ1 hu
  refine ⟨hu, hw, ?_⟩
  let rmu : ℝ := ∑ x : S, r x * μ x
  have hrmu_pos : 0 < rmu := sum_mul_pos_of_nonneg_of_exists_pos hr_nn hr_ne hμ_pos
  have h1γ_ne : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ1.ne'
  let v := valueFunction P γ r
  let w' : S → ℝ := ((1 - γ) / rmu) • fun s ↦ v s * μ s
  have hbell : v = γ • (P *ᵥ v) + r :=
    isBellmanSolution_iff.mp (valueFunction_bellman hP hγ0 hγ1 r)
  have hvm_mul : (fun s ↦ v s * μ s) ᵥ* Pstar = fun x ↦ (P *ᵥ v) x * μ x := by
    ext x
    calc ((fun s ↦ v s * μ s) ᵥ* Pstar) x
        = ∑ s : S, (v s * μ s) * ((μ x / μ s) * P x s) := by
          simp only [Matrix.vecMul, dotProduct, Pstar, timeRevMatrix_apply]
      _ = ∑ s : S, (P x s * v s) * μ x := Finset.sum_congr rfl fun s _ ↦ by
          have hμs : μ s ≠ 0 := (hμ_pos s).ne'; field_simp [hμs]
      _ = (P *ᵥ v) x * μ x := by simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  have hw'_pr : IsPageRankVector Pstar γ u w' := by
    rw [isPageRankVector_iff]; ext x
    have hbell_x : v x = γ * (P *ᵥ v) x + r x := congrFun hbell x
    have hmul_x : (w' ᵥ* Pstar) x = ((1 - γ) / rmu) * ((P *ᵥ v) x * μ x) := by
      rw [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, hvm_mul]
    simp only [w', u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rewardRestartVec_apply, hmul_x]
    rw [hbell_x]; ring
  have hw'_eq : w' = w := (isPageRankVector_iff_eq_pageRankVector hPstar hγ0 hγ1 u w').mp hw'_pr
  intro s; have hs := congrFun hw'_eq s; simp only [w', Pi.smul_apply, smul_eq_mul] at hs
  change v s = (rmu / (1 - γ)) * (w s / μ s); rw [← hs]
  have hμs : μ s ≠ 0 := (hμ_pos s).ne'; field_simp [h1γ_ne, hrmu_pos.ne', hμs]

/-- Specialization of `valueFunction_eq_pageRankVector` (`\label{thm:value_pagerank}`) to
`mdpValueFunction M π γ`. -/
theorem mdpValueFunction_eq_pageRankVector [Nonempty S] {A : Type*} [Fintype A]
    (M : FiniteMDP S A) (π : S → A) (hirr : (M.inducedTransition π).IsIrreducible)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr_nn : ∀ s, 0 ≤ M.inducedReward π s) (hr_ne : ∃ s, 0 < M.inducedReward π s) :
    let μ := stationaryDist (M.inducedTransition π)
    let Pstar := timeRevMatrix (M.inducedTransition π) μ
    let u := rewardRestartVec (M.inducedReward π) μ
    let w := pageRankVector Pstar γ u
    Matrix.IsProbVec u ∧ Matrix.IsProbVec w ∧
      ∀ s : S, mdpValueFunction M π γ s =
        ((∑ x, M.inducedReward π x * μ x) / (1 - γ)) * (w s / μ s) := by
  simpa only [mdpValueFunction_def] using
    valueFunction_eq_pageRankVector (M.inducedTransition_mem_rowStochastic π) hirr hγ0 hγ1
      hr_nn hr_ne

private lemma markovChainLaw_dirac_setOf_eval_eq_real [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    (t : ℕ) (x s : S) :
    (markovChainLaw (Measure.dirac x)
      (Matrix.rowStochastic.toKernel (rowStochasticNNReal hP))).real {ω | ω t = s} =
      (P ^ t) x s := by
  let δ : S → ℝ := Pi.single x 1
  have hδ : Matrix.IsProbVec δ := Matrix.isProbVec_iff.mpr
    ⟨fun y ↦ by by_cases h : y = x <;> simp [δ, h], by simp [δ]⟩
  have hdirac : (probVecPMF hδ).toMeasure = Measure.dirac x := by
    refine Measure.ext_of_singleton fun y ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), probVecPMF_apply,
      Measure.dirac_apply' _ (measurableSet_singleton y)]
    by_cases h : y = x <;> simp [δ, h]
  rw [← hdirac, markovChainLaw_setOf_eval_eq_real hP hδ t s]
  simp [δ, Matrix.vecMul, dotProduct, Pi.single_apply]

/-- **Telescoping conditional probability identity (`\label{eq:telescopic}`)**:
`P^*(X_t = s ∣ X_0 = x) = (μ s / μ x) * P(X_t = x ∣ X_0 = s)`. -/
theorem markovChainLaw_dirac_timeRevMatrix_eq [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hirr : P.IsIrreducible) (t : ℕ) (x s : S) :
    let μ := stationaryDist P
    let hPstar := timeRevMatrix_mem_rowStochastic hP (stationaryDist_pos hP hirr)
      (vecMul_stationaryDist hP hirr)
    (markovChainLaw (Measure.dirac x)
      (Matrix.rowStochastic.toKernel (rowStochasticNNReal hPstar))).real {ω | ω t = s} =
      (μ s / μ x) * (markovChainLaw (Measure.dirac s)
        (Matrix.rowStochastic.toKernel (rowStochasticNNReal hP))).real {ω | ω t = x} := by
  intro μ hPstar
  rw [markovChainLaw_dirac_setOf_eval_eq_real hPstar t x s,
    markovChainLaw_dirac_setOf_eval_eq_real hP t s x]
  exact pow_timeRevMatrix_apply P (fun a ↦ (stationaryDist_pos hP hirr a).ne') t x s

/-- **Irreducible discounted PageRank representation (`\label{thm:value_pagerank}`, probabilistic
proof)**: proves `\label{eq:vf_pr}` via `pageRankVector_eq_tsum_geometricMeasure`,
`markovChainLaw_dirac_timeRevMatrix_eq`, and `hasSum_valueFunction`. -/
theorem valueFunction_eq_pageRankVector_probabilistic [Nonempty S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {r : S → ℝ}
    (hr_nn : ∀ s, 0 ≤ r s) (hr_ne : ∃ s, 0 < r s) :
    let μ := stationaryDist P
    let Pstar := timeRevMatrix P μ
    let u := rewardRestartVec r μ
    let w := pageRankVector Pstar γ u
    Matrix.IsProbVec u ∧ Matrix.IsProbVec w ∧
      ∀ s : S, valueFunction P γ r s = ((∑ x, r x * μ x) / (1 - γ)) * (w s / μ s) := by
  intro μ Pstar u w
  let _ : MeasurableSpace S := ⊤; have : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have hμ_pos : ∀ s, 0 < μ s := stationaryDist_pos hP hirr
  have hPstar : Pstar ∈ Matrix.rowStochastic ℝ S :=
    timeRevMatrix_mem_rowStochastic hP hμ_pos (vecMul_stationaryDist hP hirr)
  have hu : Matrix.IsProbVec u := isProbVec_rewardRestartVec hr_nn hr_ne hμ_pos
  have hw : Matrix.IsProbVec w := isProbVec_pageRankVector hPstar hγ0 hγ1 hu
  refine ⟨hu, hw, fun s ↦ ?_⟩
  let rmu : ℝ := ∑ x : S, r x * μ x
  have hrmu_pos : 0 < rmu := sum_mul_pos_of_nonneg_of_exists_pos hr_nn hr_ne hμ_pos
  have h1γ_ne : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ1.ne'
  let p : unitInterval := ⟨1 - γ, by linarith, by linarith⟩
  have hp0 : p ≠ 0 := fun hp ↦ h1γ_ne (congrArg Subtype.val hp)
  have hw_tsum : w s = ∑' t : ℕ, (geometricMeasure p).real {t} *
      (markovChainLaw (probVecPMF hu).toMeasure
        (Matrix.rowStochastic.toKernel (rowStochasticNNReal hPstar))).real {ω | ω t = s} :=
    pageRankVector_eq_tsum_geometricMeasure hPstar hγ0 hγ1 hu s
  have hterm : ∀ t : ℕ, (geometricMeasure p).real {t} *
      (markovChainLaw (probVecPMF hu).toMeasure
        (Matrix.rowStochastic.toKernel (rowStochasticNNReal hPstar))).real {ω | ω t = s} =
      ((μ s * (1 - γ)) / rmu) * (γ ^ t * (P ^ t *ᵥ r) s) := fun t ↦ by
    rw [geometricMeasure_real_singleton hp0 t, markovChainLaw_setOf_eval_eq_real hPstar hu t s]
    have hp_val : (p : ℝ) = 1 - γ := rfl
    rw [hp_val, sub_sub_cancel]
    have hvec : (u ᵥ* Pstar ^ t) s = (μ s / rmu) * (P ^ t *ᵥ r) s := by
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, u, rewardRestartVec_apply]
      calc ∑ x : S, (r x * μ x / rmu) * (Pstar ^ t) x s
          = ∑ x : S, (r x * μ x / rmu) * ((μ s / μ x) * (P ^ t) s x) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have htel := markovChainLaw_dirac_timeRevMatrix_eq hP hirr t x s
            dsimp only at htel
            rw [markovChainLaw_dirac_setOf_eval_eq_real hPstar t x s,
              markovChainLaw_dirac_setOf_eval_eq_real hP t s x] at htel
            rw [htel]
        _ = ∑ x : S, (μ s / rmu) * ((P ^ t) s x * r x) := Finset.sum_congr rfl fun x _ ↦ by
            have hμx : μ x ≠ 0 := (hμ_pos x).ne'; field_simp [hμx, hrmu_pos.ne']
        _ = (μ s / rmu) * ∑ x : S, (P ^ t) s x * r x := (Finset.mul_sum _ _ _).symm
    rw [hvec]; ring
  let ev : (S → ℝ) →+ ℝ := ⟨⟨fun f ↦ f s, rfl⟩, fun _ _ ↦ rfl⟩
  have hval_hasSum : HasSum (fun t : ℕ ↦ γ ^ t * (P ^ t *ᵥ r) s) (valueFunction P γ r s) := by
    have hs := (hasSum_valueFunction hP hγ0 hγ1 r).map ev (continuous_apply s)
    simpa only [ev, Function.comp_def, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply,
      smul_eq_mul] using hs
  have hw_eq : w s = ((μ s * (1 - γ)) / rmu) * valueFunction P γ r s := by
    rw [hw_tsum, tsum_congr hterm, hval_hasSum.summable.tsum_mul_left, hval_hasSum.tsum_eq]
  have hμs : μ s ≠ 0 := (hμ_pos s).ne'; have hrmu_ne : (∑ x : S, r x * μ x) ≠ 0 := hrmu_pos.ne'
  dsimp only [rmu] at hw_eq; rw [hw_eq]; field_simp [h1γ_ne, hrmu_ne, hμs]

/-- Zero-reward companion to `valueFunction_zero`: when `r = 0`, `rewardRestartVec 0
(stationaryDist P)` vanishes identically and is not a probability vector. -/
theorem not_isProbVec_rewardRestartVec_zero (P : Matrix S S ℝ) :
    ¬ Matrix.IsProbVec (rewardRestartVec (0 : S → ℝ) (stationaryDist P)) := by
  intro hu; have hsum := hu.sum_eq_one; simp [rewardRestartVec_apply] at hsum

end IrreducibleValuePageRank

/-! ### 2. Undiscounted limit (`\label{lem:undiscounted_limit}`, `main.tex:398–408`) -/

section UndiscountedLimit

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Undiscounted value-function limit (`\label{lem:undiscounted_limit}`)**: for irreducible
row-stochastic `P` on nonempty finite `S` and arbitrary `r : S → ℝ`,
`(1 - γ) * valueFunction P γ r s → ∑ x, r x * stationaryDist P x` as `γ → 1⁻`. -/
theorem tendsto_one_sub_mul_valueFunction_nhdsWithin_Iio_one [Nonempty S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible) (r : S → ℝ) (s : S) :
    Tendsto (fun γ : ℝ ↦ (1 - γ) * valueFunction P γ r s) (𝓝[<] (1 : ℝ))
      (𝓝 (∑ x : S, r x * stationaryDist P x)) := by
  let μ := stationaryDist P; let Pstar := timeRevMatrix P μ
  let c : ℝ := 1 + ∑ x : S, |r x|
  let r' : S → ℝ := r + c • (fun _ ↦ 1)
  have hr'_pos : ∀ x : S, 0 < r' x := fun x ↦ by
    have hle : -r x ≤ ∑ y : S, |r y| := (neg_le_abs (r x)).trans
      (Finset.single_le_sum (fun y _ ↦ abs_nonneg (r y)) (Finset.mem_univ x))
    simp only [r', Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, c]; linarith
  have hr'_nn : ∀ x : S, 0 ≤ r' x := fun x ↦ (hr'_pos x).le
  have hr'_ne : ∃ x : S, 0 < r' x := ⟨Classical.arbitrary S, hr'_pos _⟩
  let u' := rewardRestartVec r' μ
  have hu' : Matrix.IsProbVec u' :=
    isProbVec_rewardRestartVec hr'_nn hr'_ne (stationaryDist_pos hP hirr)
  have hPstar : Pstar ∈ Matrix.rowStochastic ℝ S :=
    timeRevMatrix_mem_rowStochastic hP (stationaryDist_pos hP hirr)
      (vecMul_stationaryDist hP hirr)
  have hPstar_irr : Pstar.IsIrreducible :=
    timeRevMatrix_isIrreducible hirr (stationaryDist_pos hP hirr)
  have htend_w : Tendsto (fun γ : ℝ ↦ pageRankVector Pstar γ u' s) (𝓝[<] (1 : ℝ)) (𝓝 (μ s)) := by
    have hvec := tendsto_pageRankVector_nhdsWithin_Iio_one hPstar hPstar_irr hu'
    rw [stationaryDist_timeRevMatrix hP hirr] at hvec
    exact (continuous_apply s).continuousAt.tendsto.comp hvec
  have hsum_r' : (∑ x : S, r' x * μ x) - c = ∑ x : S, r x * μ x := by
    calc (∑ x : S, r' x * μ x) - c
        = (∑ x : S, (r x * μ x + c * μ x)) - c := by
          congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [r', Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]; ring
      _ = (∑ x : S, r x * μ x) + c * (∑ x : S, μ x) - c := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = ∑ x : S, r x * μ x := by
          rw [sum_stationaryDist_eq_one hP hirr, mul_one, add_sub_cancel_right]
  have hlim : Tendsto
      (fun γ : ℝ ↦ (∑ x : S, r' x * μ x) * (pageRankVector Pstar γ u' s / μ s) - c)
      (𝓝[<] (1 : ℝ)) (𝓝 (∑ x : S, r x * μ x)) := by
    have hμs : μ s ≠ 0 := (stationaryDist_pos hP hirr s).ne'
    have hdiv : Tendsto (fun γ : ℝ ↦ pageRankVector Pstar γ u' s / μ s) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      simpa only [div_self hμs] using htend_w.div_const (μ s)
    simpa only [mul_one, hsum_r'] using
      ((tendsto_const_nhds (x := ∑ x : S, r' x * μ x)).mul hdiv).sub
        (tendsto_const_nhds (x := c))
  have hIco : ∀ᶠ γ in 𝓝[<] (1 : ℝ), γ ∈ Set.Ico (0 : ℝ) 1 := by
    rw [← Set.Ici_inter_Iio]
    exact inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds zero_lt_one)) self_mem_nhdsWithin
  refine hlim.congr' ?_
  filter_upwards [hIco] with γ ⟨hγ0, hγ1⟩
  have hshift := congrFun (valueFunction_add_const hP hγ0 hγ1 r c) s
  have hth1 := (valueFunction_eq_pageRankVector hP hirr hγ0 hγ1 hr'_nn hr'_ne).2.2 s
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ1.ne'
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one] at hshift
  change valueFunction P γ r' s = valueFunction P γ r s + c / (1 - γ) at hshift
  rw [hth1] at hshift
  calc (∑ x : S, r' x * μ x) * (pageRankVector Pstar γ u' s / μ s) - c
      = (1 - γ) * (((∑ x : S, r' x * μ x) / (1 - γ)) * (pageRankVector Pstar γ u' s / μ s) -
          c / (1 - γ)) := by field_simp [h1γ]
    _ = (1 - γ) * valueFunction P γ r s := by rw [hshift, add_sub_cancel_right]

/-- Specialization of `tendsto_one_sub_mul_valueFunction_nhdsWithin_Iio_one`
(`\label{lem:undiscounted_limit}`) to `mdpValueFunction M π γ`. -/
theorem tendsto_one_sub_mul_mdpValueFunction_nhdsWithin_Iio_one [Nonempty S] {A : Type*}
    [Fintype A] (M : FiniteMDP S A) (π : S → A) (hirr : (M.inducedTransition π).IsIrreducible)
    (s : S) :
    Tendsto (fun γ : ℝ ↦ (1 - γ) * mdpValueFunction M π γ s) (𝓝[<] (1 : ℝ))
      (𝓝 (∑ x : S, M.inducedReward π x * stationaryDist (M.inducedTransition π) x)) := by
  simpa only [mdpValueFunction_def] using
    tendsto_one_sub_mul_valueFunction_nhdsWithin_Iio_one
      (M.inducedTransition_mem_rowStochastic π) hirr (M.inducedReward π) s

end UndiscountedLimit

/-! ### 3. $L^2(S, \mu)$ and `SignedMeasure S` duality (`Section 3.2`, `main.tex:475–569`) -/

section DualityPairings

/-- Riesz density map `(φ f)(s) = f(s) * μ(s)`. -/
@[expose] def phiDensity {S : Type*} (μ f : S → ℝ) (s : S) : ℝ := f s * μ s

/-- Definitional formula for `phiDensity`. -/
theorem phiDensity_def {S : Type*} (μ f : S → ℝ) : phiDensity μ f = fun s ↦ f s * μ s := rfl

/-- Pointwise evaluation of `phiDensity`. -/
@[simp, grind =]
theorem phiDensity_apply {S : Type*} (μ f : S → ℝ) (s : S) : phiDensity μ f s = f s * μ s := rfl

variable {S : Type*} [Fintype S]

/-- Weighted `L²(S, μ)` inner product `⟨f, g⟩_μ = ∑ s, f s * g s * μ s`. -/
@[expose] def l2Inner (μ f g : S → ℝ) : ℝ := ∑ s : S, f s * g s * μ s

/-- Definitional formula for `l2Inner`. -/
theorem l2Inner_def (μ : S → ℝ) : l2Inner μ = fun f g ↦ ∑ s : S, f s * g s * μ s := rfl

/-- Pointwise evaluation of `l2Inner`. -/
@[simp, grind =]
theorem l2Inner_apply (μ f g : S → ℝ) : l2Inner μ f g = ∑ s : S, f s * g s * μ s := rfl

/-- Symmetry of `l2Inner`. -/
theorem l2Inner_comm (μ f g : S → ℝ) : l2Inner μ f g = l2Inner μ g f :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Canonical unweighted pairing `⟨f, ν⟩ = ∑ s, f s * ν s`. -/
@[expose] def canonicalPairing (f ν : S → ℝ) : ℝ := ∑ s : S, f s * ν s

/-- Definitional formula for `canonicalPairing`. -/
theorem canonicalPairing_def : canonicalPairing (S := S) = fun f ν ↦ ∑ s : S, f s * ν s := rfl

/-- Pointwise evaluation of `canonicalPairing`. -/
@[simp, grind =]
theorem canonicalPairing_apply (f ν : S → ℝ) : canonicalPairing f ν = ∑ s : S, f s * ν s := rfl

/-- `l2Inner μ f g = canonicalPairing (phiDensity μ f) g`. -/
theorem l2Inner_eq_canonicalPairing_phiDensity (μ f g : S → ℝ) :
    l2Inner μ f g = canonicalPairing (phiDensity μ f) g :=
  Finset.sum_congr rfl fun _ _ ↦ mul_right_comm _ _ _

/-- `l2Inner μ f g = canonicalPairing f (phiDensity μ g)`. -/
theorem l2Inner_eq_canonicalPairing_phiDensity_right (μ f g : S → ℝ) :
    l2Inner μ f g = canonicalPairing f (phiDensity μ g) :=
  Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

end DualityPairings

section SignedMeasureBridge

variable {S : Type*} [MeasurableSpace S]

/-- Canonical `SignedMeasure S` associated with a weight function `ν : S → ℝ`. -/
@[expose] noncomputable def toSignedMeasure (ν : S → ℝ) : SignedMeasure S :=
  Measure.count.withDensityᵥ ν

/-- Definitional formula for `toSignedMeasure`. -/
theorem toSignedMeasure_def (ν : S → ℝ) :
    toSignedMeasure ν = Measure.count.withDensityᵥ ν := rfl

/-- Riesz identification `φ(f) = μMeas.withDensityᵥ f : SignedMeasure S`. -/
@[expose] noncomputable def phiSignedMeasure (μMeas : Measure S) (f : S → ℝ) : SignedMeasure S :=
  μMeas.withDensityᵥ f

/-- Definitional formula for `phiSignedMeasure`. -/
theorem phiSignedMeasure_def (μMeas : Measure S) (f : S → ℝ) :
    phiSignedMeasure μMeas f = μMeas.withDensityᵥ f := rfl

/-- `phiSignedMeasure μMeas f` belongs to `ℳ(S, μ)` (`≪ᵥ μMeas.toENNRealVectorMeasure`). -/
theorem phiSignedMeasure_absolutelyContinuous (μMeas : Measure S) (f : S → ℝ) :
    phiSignedMeasure μMeas f ≪ᵥ μMeas.toENNRealVectorMeasure :=
  Measure.withDensityᵥ_absolutelyContinuous μMeas f

end SignedMeasureBridge

section MeasureAndLpBridge

variable {S : Type*} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Every real-valued function on a finite space with finite measure belongs to `L²`. -/
theorem memLp_two_of_isFiniteMeasure (μMeas : Measure S) [IsFiniteMeasure μMeas] (f : S → ℝ) :
    MemLp f 2 μMeas := by
  have := Fintype.ofFinite S
  exact MemLp.of_bound (measurable_of_countable f).aestronglyMeasurable (∑ s : S, ‖f s‖)
    (Eventually.of_forall fun s ↦
      Finset.single_le_sum (fun x _ ↦ norm_nonneg (f x)) (Finset.mem_univ s))

/-- Embedding of `f : S → ℝ` into Mathlib's `Lp ℝ 2 μMeas` (`S →₂[μMeas] ℝ`). -/
@[expose] noncomputable def toLpOfVec (μMeas : Measure S) [IsFiniteMeasure μMeas] (f : S → ℝ) :
    S →₂[μMeas] ℝ :=
  MemLp.toLp f (memLp_two_of_isFiniteMeasure μMeas f)

/-- Definitional formula for `toLpOfVec`. -/
theorem toLpOfVec_def (μMeas : Measure S) [IsFiniteMeasure μMeas] (f : S → ℝ) :
    toLpOfVec μMeas f = (memLp_two_of_isFiniteMeasure μMeas f).toLp f := rfl

/-- `toLpOfVec μMeas 0 = 0`. -/
@[simp] theorem toLpOfVec_zero (μMeas : Measure S) [IsFiniteMeasure μMeas] :
    toLpOfVec μMeas 0 = 0 := MemLp.toLp_zero _

/-- Additivity of `toLpOfVec`. -/
@[simp] theorem toLpOfVec_add (μMeas : Measure S) [IsFiniteMeasure μMeas] (f g : S → ℝ) :
    toLpOfVec μMeas (f + g) = toLpOfVec μMeas f + toLpOfVec μMeas g :=
  MemLp.toLp_add (memLp_two_of_isFiniteMeasure μMeas f) (memLp_two_of_isFiniteMeasure μMeas g)

/-- Scalar linearity of `toLpOfVec`. -/
@[simp] theorem toLpOfVec_smul (μMeas : Measure S) [IsFiniteMeasure μMeas] (c : ℝ) (f : S → ℝ) :
    toLpOfVec μMeas (c • f) = c • toLpOfVec μMeas f := by
  apply Lp.ext
  have h1 : ⇑(toLpOfVec μMeas (c • f)) =ᵐ[μMeas] c • f :=
    MemLp.coeFn_toLp (memLp_two_of_isFiniteMeasure μMeas (c • f))
  have h3 : ⇑(toLpOfVec μMeas f) =ᵐ[μMeas] f :=
    MemLp.coeFn_toLp (memLp_two_of_isFiniteMeasure μMeas f)
  filter_upwards [h1, Lp.coeFn_smul c (toLpOfVec μMeas f), h3] with x hx1 hx2 hx3
  simp only [hx1, hx2, hx3, Pi.smul_apply]

/-- Reconstructing any `f : S →₂[μMeas] ℝ` from its underlying function via `toLpOfVec`. -/
@[simp] theorem toLpOfVec_coeFn (μMeas : Measure S) [IsFiniteMeasure μMeas] (f : S →₂[μMeas] ℝ) :
    toLpOfVec μMeas (⇑f) = f :=
  Lp.toLp_coeFn f (memLp_two_of_isFiniteMeasure μMeas (⇑f))

/-- When `μMeas` charges every singleton positively, `⇑(toLpOfVec μMeas f) = f` everywhere. -/
theorem coeFn_toLpOfVec_of_pos {μMeas : Measure S} [IsFiniteMeasure μMeas]
    (hpos : ∀ s, 0 < μMeas {s}) (f : S → ℝ) : ⇑(toLpOfVec μMeas f) = f := by
  ext s
  have hae : ⇑(toLpOfVec μMeas f) =ᵐ[μMeas] f :=
    MemLp.coeFn_toLp (memLp_two_of_isFiniteMeasure μMeas f)
  by_contra hne
  have hle : μMeas {s} ≤ μMeas {x | (toLpOfVec μMeas f) x ≠ f x} :=
    measure_mono (Set.singleton_subset_iff.mpr hne)
  rw [ae_iff.mp hae] at hle; exact (hpos s).not_ge hle

/-- Evaluation of `toSignedMeasure ν` on a singleton `{s}`. -/
@[simp, grind =]
theorem toSignedMeasure_apply_singleton (ν : S → ℝ) (s : S) : toSignedMeasure ν {s} = ν s := by
  rw [toSignedMeasure_def, withDensityᵥ_apply Integrable.of_finite (measurableSet_singleton s),
    ← Finset.coe_singleton s, setIntegral_finset {s}
      (Integrable.integrableOn Integrable.of_finite)]
  simp [Measure.real]

/-- Injectivity of `toSignedMeasure`. -/
theorem toSignedMeasure_injective : Function.Injective (toSignedMeasure (S := S)) := by
  intro ν₁ ν₂ h; ext s
  rw [← toSignedMeasure_apply_singleton ν₁ s, ← toSignedMeasure_apply_singleton ν₂ s, h]

end MeasureAndLpBridge

section FintypeMeasureBridge

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Exact identification of `l2Inner (stationaryDist P) f g` with the Hilbert-space inner product
on Mathlib's `Lp ℝ 2 (stationaryPMF hP hirr).toMeasure`. -/
theorem l2Inner_stationaryDist_eq_lp_inner [Nonempty S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible) (f g : S → ℝ) :
    l2Inner (stationaryDist P) f g =
      ⟪toLpOfVec (stationaryPMF hP hirr).toMeasure f,
        toLpOfVec (stationaryPMF hP hirr).toMeasure g⟫_ℝ := by
  let μMeas := (stationaryPMF hP hirr).toMeasure
  change l2Inner (stationaryDist P) f g = ⟪toLpOfVec μMeas f, toLpOfVec μMeas g⟫_ℝ
  have hpos : ∀ s : S, 0 < μMeas {s} := fun s ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s), stationaryPMF_apply,
      ENNReal.ofReal_pos]
    exact stationaryDist_pos hP hirr s
  rw [L2.inner_def, integral_fintype Integrable.of_finite]
  simp only [coeFn_toLpOfVec_of_pos hpos, RCLike.inner_apply, conj_trivial, smul_eq_mul,
    l2Inner_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hreal : μMeas.real {s} = stationaryDist P s := by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s),
      stationaryPMF_apply, ENNReal.toReal_ofReal (stationaryDist_pos hP hirr s).le]
  rw [hreal]; ring

/-- Agreement of `phiSignedMeasure (stationaryPMF hP hirr).toMeasure f` with
`toSignedMeasure (phiDensity (stationaryDist P) f)`. -/
theorem phiSignedMeasure_stationaryPMF_eq [Nonempty S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible) (f : S → ℝ) :
    phiSignedMeasure (stationaryPMF hP hirr).toMeasure f =
      toSignedMeasure (phiDensity (stationaryDist P) f) := by
  let μMeas := (stationaryPMF hP hirr).toMeasure
  refine VectorMeasure.ext fun A hA ↦ ?_
  let F := (Set.toFinite A).toFinset
  have hF : (F : Set S) = A := Set.Finite.coe_toFinset (Set.toFinite A)
  have h1 : μMeas.withDensityᵥ f A = ∑ s ∈ F, f s * stationaryDist P s := by
    rw [withDensityᵥ_apply Integrable.of_finite hA, ← hF,
      setIntegral_finset F (Integrable.integrableOn Integrable.of_finite)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hreal : μMeas.real {s} = stationaryDist P s := by
      rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s),
        stationaryPMF_apply, ENNReal.toReal_ofReal (stationaryDist_pos hP hirr s).le]
    rw [smul_eq_mul, hreal, mul_comm]
  have h2 : (toSignedMeasure (phiDensity (stationaryDist P) f)) A =
      ∑ s ∈ F, f s * stationaryDist P s := by
    rw [toSignedMeasure_def, withDensityᵥ_apply Integrable.of_finite hA, ← hF,
      setIntegral_finset F (Integrable.integrableOn Integrable.of_finite)]
    simp [Measure.real, phiDensity_apply]
  rw [phiSignedMeasure_def, h1, h2]

/-- Identification of `canonicalPairing f ν` with `∫ᵛ x, f x ∂<•(toSignedMeasure ν)`. -/
theorem canonicalPairing_eq_integral_toSignedMeasure (f ν : S → ℝ) :
    canonicalPairing f ν = ∫ᵛ x, f x ∂<•(toSignedMeasure ν) := by
  have huniv : (⋃ s : S, ({s} : Set S)) = Set.univ := by ext x; simp
  have hsum := VectorMeasure.setIntegral_iUnion_fintype
    (μ := toSignedMeasure ν) (B := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip)
    (f := f) (s := fun s : S ↦ ({s} : Set S))
    (fun s ↦ measurableSet_singleton s)
    (fun s t hst ↦ Set.disjoint_singleton.mpr hst) (fun _ ↦ Integrable.of_finite)
  rw [huniv, VectorMeasure.setIntegral_univ] at hsum
  rw [hsum, canonicalPairing_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [VectorMeasure.integral_singleton, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lsmul_apply, smul_eq_mul, toSignedMeasure_apply_singleton, mul_comm]

end FintypeMeasureBridge

section ResolventDuality

variable {S : Type*} [Fintype S]

/-- Adjointness of `P *ᵥ ·` and `· ᵥ* P` under the unweighted pairing `canonicalPairing`. -/
theorem canonicalPairing_mulVec (P : Matrix S S ℝ) (f ν : S → ℝ) :
    canonicalPairing (P *ᵥ f) ν = canonicalPairing f (ν ᵥ* P) := by
  simp only [canonicalPairing_apply, Matrix.mulVec, Matrix.vecMul, dotProduct]
  calc ∑ s : S, (∑ x : S, P s x * f x) * ν s
      = ∑ s : S, ∑ x : S, f x * (ν s * P s x) := Finset.sum_congr rfl fun s _ ↦ by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    _ = ∑ x : S, ∑ s : S, f x * (ν s * P s x) := Finset.sum_comm
    _ = ∑ x : S, f x * ∑ s : S, ν s * P s x :=
        Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm

section MatrixResolvents

variable [DecidableEq S]

/-- Forward resolvent `R_γ f = (I - γ P)⁻¹ f`. -/
@[expose] noncomputable def forwardResolvent (P : Matrix S S ℝ) (γ : ℝ) (f : S → ℝ) : S → ℝ :=
  ((1 : Matrix S S ℝ) - γ • P)⁻¹ *ᵥ f

/-- Definitional formula for `forwardResolvent`. -/
theorem forwardResolvent_def (P : Matrix S S ℝ) (γ : ℝ) (f : S → ℝ) :
    forwardResolvent P γ f = ((1 : Matrix S S ℝ) - γ • P)⁻¹ *ᵥ f := rfl

/-- Entrywise evaluation of `forwardResolvent`. -/
@[simp, grind =]
theorem forwardResolvent_apply (P : Matrix S S ℝ) (γ : ℝ) (f : S → ℝ) (s : S) :
    forwardResolvent P γ f s = (((1 : Matrix S S ℝ) - γ • P)⁻¹ *ᵥ f) s := rfl

/-- `forwardResolvent P γ r` coincides with `valueFunction P γ r`. -/
theorem forwardResolvent_eq_valueFunction (P : Matrix S S ℝ) (γ : ℝ) (r : S → ℝ) :
    forwardResolvent P γ r = valueFunction P γ r := rfl

/-- Backward resolvent acting on measures on the right: `R_γ^* ν = ν (I - γ P^*)⁻¹`. -/
@[expose] noncomputable def backwardResolventMeas (P : Matrix S S ℝ) (μ : S → ℝ) (γ : ℝ)
    (ν : S → ℝ) : S → ℝ :=
  ν ᵥ* ((1 : Matrix S S ℝ) - γ • timeRevMatrix P μ)⁻¹

/-- Definitional formula for `backwardResolventMeas`. -/
theorem backwardResolventMeas_def (P : Matrix S S ℝ) (μ : S → ℝ) (γ : ℝ) (ν : S → ℝ) :
    backwardResolventMeas P μ γ ν = ν ᵥ* ((1 : Matrix S S ℝ) - γ • timeRevMatrix P μ)⁻¹ := rfl

/-- Entrywise evaluation of `backwardResolventMeas`. -/
@[simp, grind =]
theorem backwardResolventMeas_apply (P : Matrix S S ℝ) (μ : S → ℝ) (γ : ℝ) (ν : S → ℝ) (s : S) :
    backwardResolventMeas P μ γ ν s =
      (ν ᵥ* ((1 : Matrix S S ℝ) - γ • timeRevMatrix P μ)⁻¹) s := rfl

/-- `(1 - γ) • backwardResolventMeas P μ γ u = pageRankVector (timeRevMatrix P μ) γ u`. -/
theorem smul_backwardResolventMeas_eq_pageRankVector (P : Matrix S S ℝ) (μ : S → ℝ) (γ : ℝ)
    (u : S → ℝ) :
    (1 - γ) • backwardResolventMeas P μ γ u = pageRankVector (timeRevMatrix P μ) γ u := by
  rw [backwardResolventMeas_def, pageRankVector_eq_vecMul_inv]

/-- Genuine `L²(S, μ)`-adjoint of `forwardResolvent`: left-multiplication `(I - γ P^*)⁻¹ g`. -/
@[expose] noncomputable def backwardResolventL2 (P : Matrix S S ℝ) (μ : S → ℝ) (γ : ℝ)
    (g : S → ℝ) : S → ℝ :=
  ((1 : Matrix S S ℝ) - γ • timeRevMatrix P μ)⁻¹ *ᵥ g

/-- Definitional formula for `backwardResolventL2`. -/
theorem backwardResolventL2_def (P : Matrix S S ℝ) (μ : S → ℝ) (γ : ℝ) (g : S → ℝ) :
    backwardResolventL2 P μ γ g = ((1 : Matrix S S ℝ) - γ • timeRevMatrix P μ)⁻¹ *ᵥ g := rfl

/-- Entrywise evaluation of `backwardResolventL2`. -/
@[simp, grind =]
theorem backwardResolventL2_apply (P : Matrix S S ℝ) (μ : S → ℝ) (γ : ℝ) (g : S → ℝ) (s : S) :
    backwardResolventL2 P μ γ g s =
      (((1 : Matrix S S ℝ) - γ • timeRevMatrix P μ)⁻¹ *ᵥ g) s := rfl

/-- Commutation of time reversal with the damped resolvent inverse:
`(I - γ P^*)⁻¹ = timeRevMatrix ((I - γ P)⁻¹) μ` whenever `∀ s, μ s ≠ 0` and `IsUnit (I - γ P)`. -/
theorem inv_one_sub_smul_timeRevMatrix (P : Matrix S S ℝ) {μ : S → ℝ} (hμ : ∀ s, μ s ≠ 0)
    (γ : ℝ) (hunit : IsUnit ((1 : Matrix S S ℝ) - γ • P)) :
    ((1 : Matrix S S ℝ) - γ • timeRevMatrix P μ)⁻¹ =
      timeRevMatrix (((1 : Matrix S S ℝ) - γ • P)⁻¹) μ := by
  let A : Matrix S S ℝ := (1 : Matrix S S ℝ) - γ • P
  let D : Matrix S S ℝ := Matrix.diagonal μ
  let Dinv : Matrix S S ℝ := Matrix.diagonal (fun s ↦ (μ s)⁻¹)
  have hDD : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h, mul_inv_cancel₀ (hμ _)]
  have hDD' : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h, inv_mul_cancel₀ (hμ _)]
  have hconj : (1 : Matrix S S ℝ) - γ • timeRevMatrix P μ = Dinv * Aᵀ * D := by
    rw [timeRevMatrix_def]
    simp only [A, D, Dinv, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hDD', Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hunit
  have hAA : Aᵀ * A⁻¹ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul A hdet, Matrix.transpose_one]
  refine Matrix.inv_eq_right_inv ?_
  calc ((1 : Matrix S S ℝ) - γ • timeRevMatrix P μ) * timeRevMatrix A⁻¹ μ
      = (Dinv * Aᵀ * D) * (Dinv * A⁻¹ᵀ * D) := by rw [hconj, timeRevMatrix_def]
    _ = Dinv * (Aᵀ * (D * Dinv) * A⁻¹ᵀ) * D := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hDD, Matrix.mul_one, hAA, Matrix.mul_one, hDD']

/-- Adjointness of `A *ᵥ ·` and `timeRevMatrix A μ *ᵥ ·` in `l2Inner μ` when `∀ s, μ s ≠ 0`. -/
theorem l2Inner_mulVec_timeRevMatrix (A : Matrix S S ℝ) {μ : S → ℝ} (hμ : ∀ s, μ s ≠ 0)
    (f g : S → ℝ) :
    l2Inner μ (A *ᵥ f) g = l2Inner μ f (timeRevMatrix A μ *ᵥ g) := by
  simp only [l2Inner_apply, Matrix.mulVec, dotProduct, timeRevMatrix_apply]
  calc ∑ x : S, (∑ y : S, A x y * f y) * g x * μ x
      = ∑ x : S, ∑ y : S, A x y * f y * g x * μ x :=
        Finset.sum_congr rfl fun x _ ↦ by simp only [Finset.sum_mul]
    _ = ∑ y : S, ∑ x : S, A x y * f y * g x * μ x := Finset.sum_comm
    _ = ∑ y : S, f y * (∑ x : S, ((μ x / μ y) * A x y) * g x) * μ y := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hμy : μ y ≠ 0 := hμ y; field_simp [hμy]

/-- **Resolvent adjointness in `L²(S, μ)`**: when `∀ s, μ s ≠ 0` and `IsUnit (I - γ P)`, the
adjoint of `forwardResolvent P γ` in `l2Inner μ` is `backwardResolventL2 P μ γ`. -/
theorem l2Inner_forwardResolvent_eq (P : Matrix S S ℝ) {μ : S → ℝ} (hμ : ∀ s, μ s ≠ 0)
    {γ : ℝ} (hunit : IsUnit ((1 : Matrix S S ℝ) - γ • P)) (f g : S → ℝ) :
    l2Inner μ (forwardResolvent P γ f) g = l2Inner μ f (backwardResolventL2 P μ γ g) := by
  rw [forwardResolvent_def, backwardResolventL2_def,
    inv_one_sub_smul_timeRevMatrix P hμ γ hunit]
  exact l2Inner_mulVec_timeRevMatrix (((1 : Matrix S S ℝ) - γ • P)⁻¹) hμ f g

/-- **Resolvent conjugacy (`\label{thm:resolvent_conjugacy}`, general density form)**:
`R_γ^* (φ f) = φ (R_γ f)` whenever `∀ s, μ s ≠ 0` and `IsUnit (I - γ P)`. -/
theorem backwardResolventMeas_phiDensity_of_isUnit (P : Matrix S S ℝ) {μ : S → ℝ}
    (hμ : ∀ s, μ s ≠ 0) {γ : ℝ} (hunit : IsUnit ((1 : Matrix S S ℝ) - γ • P)) (f : S → ℝ) :
    backwardResolventMeas P μ γ (phiDensity μ f) =
      phiDensity μ (forwardResolvent P γ f) := by
  rw [backwardResolventMeas_def, inv_one_sub_smul_timeRevMatrix P hμ γ hunit]
  ext s
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, phiDensity_apply, timeRevMatrix_apply,
    forwardResolvent_apply]
  calc ∑ x : S, (f x * μ x) * ((μ s / μ x) * ((1 : Matrix S S ℝ) - γ • P)⁻¹ s x)
      = ∑ x : S, (((1 : Matrix S S ℝ) - γ • P)⁻¹ s x * f x) * μ s := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hμx : μ x ≠ 0 := hμ x; field_simp [hμx]
    _ = (∑ x : S, ((1 : Matrix S S ℝ) - γ • P)⁻¹ s x * f x) * μ s :=
        (Finset.sum_mul _ _ _).symm

/-- **Resolvent conjugacy (`\label{thm:resolvent_conjugacy}`)**:
`R_γ^* (φ f) = φ (R_γ f)` for `μ = stationaryDist P`. -/
theorem backwardResolventMeas_phiDensity [Nonempty S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (f : S → ℝ) :
    backwardResolventMeas P (stationaryDist P) γ (phiDensity (stationaryDist P) f) =
      phiDensity (stationaryDist P) (forwardResolvent P γ f) :=
  backwardResolventMeas_phiDensity_of_isUnit P
    (fun s ↦ (stationaryDist_pos hP hirr s).ne')
    (isUnit_one_sub_smul_of_mem_rowStochastic hP hγ0 hγ1) f

end MatrixResolvents

section SignedMeasureResolvent

variable [DecidableEq S] [MeasurableSpace S]

/-- Backward resolvent acting on `SignedMeasure S`. -/
@[expose] noncomputable def backwardResolventSignedMeasure (P : Matrix S S ℝ) (μ : S → ℝ)
    (γ : ℝ) (σ : SignedMeasure S) : SignedMeasure S :=
  toSignedMeasure (backwardResolventMeas P μ γ fun s ↦ σ {s})

/-- Definitional formula for `backwardResolventSignedMeasure`. -/
theorem backwardResolventSignedMeasure_def (P : Matrix S S ℝ) (μ : S → ℝ) (γ : ℝ)
    (σ : SignedMeasure S) :
    backwardResolventSignedMeasure P μ γ σ =
      toSignedMeasure (backwardResolventMeas P μ γ fun s ↦ σ {s}) := rfl

variable [MeasurableSingletonClass S]

/-- Action of `backwardResolventSignedMeasure` on `toSignedMeasure ν`. -/
@[simp] theorem backwardResolventSignedMeasure_toSignedMeasure (P : Matrix S S ℝ) (μ : S → ℝ)
    (γ : ℝ) (ν : S → ℝ) :
    backwardResolventSignedMeasure P μ γ (toSignedMeasure ν) =
      toSignedMeasure (backwardResolventMeas P μ γ ν) := by
  simp [backwardResolventSignedMeasure_def]

/-- `backwardResolventSignedMeasure` preserves absolute continuity w.r.t.
`(stationaryPMF hP hirr).toMeasure.toENNRealVectorMeasure`. -/
theorem backwardResolventSignedMeasure_absolutelyContinuous [Nonempty S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible) (γ : ℝ) (σ : SignedMeasure S) :
    backwardResolventSignedMeasure P (stationaryDist P) γ σ ≪ᵥ
      (stationaryPMF hP hirr).toMeasure.toENNRealVectorMeasure := by
  intro A hA
  by_cases hmeas : MeasurableSet A
  · rw [Measure.toENNRealVectorMeasure_apply_measurable hmeas] at hA
    have hA_empty : A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have hpos : 0 < (stationaryPMF hP hirr).toMeasure {x} := by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), stationaryPMF_apply,
          ENNReal.ofReal_pos]
        exact stationaryDist_pos hP hirr x
      exact hpos.not_ge ((measure_mono (Set.singleton_subset_iff.mpr hx)).trans_eq hA)
    rw [hA_empty, VectorMeasure.empty]
  · exact VectorMeasure.not_measurable _ hmeas

/-- **Resolvent conjugacy (`\label{thm:resolvent_conjugacy}`, `SignedMeasure S` commutative
diagram)**: `R_γ^* (φ f) = φ (R_γ f)` in `SignedMeasure S`. -/
theorem backwardResolventSignedMeasure_phiSignedMeasure [Nonempty S]
    {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (f : S → ℝ) :
    backwardResolventSignedMeasure P (stationaryDist P) γ
        (phiSignedMeasure (stationaryPMF hP hirr).toMeasure f) =
      phiSignedMeasure (stationaryPMF hP hirr).toMeasure (forwardResolvent P γ f) := by
  rw [phiSignedMeasure_stationaryPMF_eq hP hirr f,
    backwardResolventSignedMeasure_toSignedMeasure,
    backwardResolventMeas_phiDensity hP hirr hγ0 hγ1 f,
    phiSignedMeasure_stationaryPMF_eq hP hirr]

end SignedMeasureResolvent

section HilbertSpaceAdjoint

variable [MeasurableSpace S] [MeasurableSingletonClass S]

private noncomputable def toLpLinearEquiv {μMeas : Measure S} [IsFiniteMeasure μMeas]
    (hpos : ∀ s, 0 < μMeas {s}) : (S → ℝ) ≃ₗ[ℝ] (S →₂[μMeas] ℝ) where
  toFun := toLpOfVec μMeas; invFun := fun g ↦ ⇑g
  left_inv := coeFn_toLpOfVec_of_pos hpos; right_inv := toLpOfVec_coeFn μMeas
  map_add' := toLpOfVec_add μMeas
  map_smul' c f := by simpa only [RingHom.id_apply] using toLpOfVec_smul μMeas c f

/-- Bounded linear operator on `Lp ℝ 2 μMeas` induced by `A : Matrix S S ℝ`. -/
noncomputable def lpMatrixCLM {μMeas : Measure S} [IsFiniteMeasure μMeas]
    (hpos : ∀ s, 0 < μMeas {s}) (A : Matrix S S ℝ) :
    (S →₂[μMeas] ℝ) →L[ℝ] (S →₂[μMeas] ℝ) :=
  let e := toLpLinearEquiv hpos
  have : Module.Finite ℝ (S →₂[μMeas] ℝ) := Module.Finite.equiv e
  LinearMap.toContinuousLinearMap
    (e.toLinearMap.comp ((Matrix.mulVecLin A).comp e.symm.toLinearMap))

/-- Action of `lpMatrixCLM hpos A` on `toLpOfVec μMeas f`. -/
@[simp] theorem lpMatrixCLM_toLpOfVec {μMeas : Measure S} [IsFiniteMeasure μMeas]
    (hpos : ∀ s, 0 < μMeas {s}) (A : Matrix S S ℝ) (f : S → ℝ) :
    lpMatrixCLM hpos A (toLpOfVec μMeas f) = toLpOfVec μMeas (A *ᵥ f) := by
  simp [lpMatrixCLM, toLpLinearEquiv, coeFn_toLpOfVec_of_pos hpos]

/-- Hilbert-space adjoint of `lpMatrixCLM` for `P` on `Lp ℝ 2 (stationaryPMF hP hirr).toMeasure`
is `lpMatrixCLM` for `timeRevMatrix P (stationaryDist P)`. -/
theorem adjoint_lpMatrixCLM [Nonempty S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hpos : ∀ s, 0 < (stationaryPMF hP hirr).toMeasure {s}) :
    (lpMatrixCLM hpos P)† = lpMatrixCLM hpos (timeRevMatrix P (stationaryDist P)) := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
  rw [← toLpOfVec_coeFn (stationaryPMF hP hirr).toMeasure x,
    ← toLpOfVec_coeFn (stationaryPMF hP hirr).toMeasure y,
    lpMatrixCLM_toLpOfVec, lpMatrixCLM_toLpOfVec,
    ← l2Inner_stationaryDist_eq_lp_inner hP hirr,
    ← l2Inner_stationaryDist_eq_lp_inner hP hirr, l2Inner_comm]
  exact (l2Inner_mulVec_timeRevMatrix P (fun s ↦ (stationaryDist_pos hP hirr s).ne')
    ⇑y ⇑x).symm.trans (l2Inner_comm _ _ _)

/-- Hilbert-space adjoint of the forward resolvent operator on
`Lp ℝ 2 (stationaryPMF hP hirr).toMeasure` is left-multiplication by `(I - γ P^*)⁻¹`. -/
theorem adjoint_lpForwardResolvent [Nonempty S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hpos : ∀ s, 0 < (stationaryPMF hP hirr).toMeasure {s})
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (lpMatrixCLM hpos ((1 : Matrix S S ℝ) - γ • P)⁻¹)† =
      lpMatrixCLM hpos ((1 : Matrix S S ℝ) - γ • timeRevMatrix P (stationaryDist P))⁻¹ := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
  rw [← toLpOfVec_coeFn (stationaryPMF hP hirr).toMeasure x,
    ← toLpOfVec_coeFn (stationaryPMF hP hirr).toMeasure y,
    lpMatrixCLM_toLpOfVec, lpMatrixCLM_toLpOfVec,
    ← l2Inner_stationaryDist_eq_lp_inner hP hirr,
    ← l2Inner_stationaryDist_eq_lp_inner hP hirr, l2Inner_comm]
  exact (l2Inner_forwardResolvent_eq P (fun s ↦ (stationaryDist_pos hP hirr s).ne')
    (isUnit_one_sub_smul_of_mem_rowStochastic hP hγ0 hγ1) ⇑y ⇑x).symm.trans
    (l2Inner_comm _ _ _)

end HilbertSpaceAdjoint

end ResolventDuality

/-! ### 4. Concrete `Fin 3` 3-cycle witnesses & Section 3.2 errata counterexamples -/

section CycleThreeCounterexamples

/-- Pure `3`-cycle transition matrix `0 → 1 → 2 → 0` on `Fin 3`:
`!![0, 1, 0; 0, 0, 1; 1, 0, 0]`, a periodic non-reversible irreducible Markov chain with
stationary distribution `![1 / 3, 1 / 3, 1 / 3]`. -/
@[expose] noncomputable def cycleThreePureMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(0 : ℝ), 1, 0], ![0, 0, 1], ![1, 0, 0]]

/-- Definitional formula for `cycleThreePureMatrix`. -/
theorem cycleThreePureMatrix_def :
    cycleThreePureMatrix = Matrix.of ![![(0 : ℝ), 1, 0], ![0, 0, 1], ![1, 0, 0]] := rfl

/-- Entrywise evaluation of `cycleThreePureMatrix`. -/
@[simp, grind =]
theorem cycleThreePureMatrix_apply (i j : Fin 3) :
    cycleThreePureMatrix i j = ![![(0 : ℝ), 1, 0], ![0, 0, 1], ![1, 0, 0]] i j := rfl

/-- `cycleThreePureMatrix` is row-stochastic. -/
theorem cycleThreePureMatrix_mem_rowStochastic :
    cycleThreePureMatrix ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [cycleThreePureMatrix_apply]
  · fin_cases i <;> norm_num [Fin.sum_univ_three, cycleThreePureMatrix_apply]

/-- `cycleThreePureMatrix` is irreducible (periodic of period `3`). -/
theorem cycleThreePureMatrix_isIrreducible : cycleThreePureMatrix.IsIrreducible := by
  have hnn : ∀ i j : Fin 3, 0 ≤ cycleThreePureMatrix i j := fun i j ↦
    Matrix.nonneg_of_mem_rowStochastic cycleThreePureMatrix_mem_rowStochastic
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]; intro i j
  fin_cases i <;> fin_cases j <;>
    first
    | (refine ⟨1, by norm_num, ?_⟩; norm_num [pow_one, cycleThreePureMatrix_apply]; done)
    | (refine ⟨2, by norm_num, ?_⟩;
        norm_num [pow_succ, pow_zero, Matrix.one_apply, Matrix.mul_apply,
          Fin.sum_univ_three, cycleThreePureMatrix_apply]; done)
    | (refine ⟨3, by norm_num, ?_⟩;
        norm_num [pow_succ, pow_zero, Matrix.one_apply, Matrix.mul_apply,
          Fin.sum_univ_three, cycleThreePureMatrix_apply])

/-- Unique stationary distribution `![1 / 3, 1 / 3, 1 / 3]` of `cycleThreePureMatrix`. -/
theorem stationaryDist_cycleThreePureMatrix :
    stationaryDist cycleThreePureMatrix = ![(1 / 3 : ℝ), 1 / 3, 1 / 3] := by
  let μ : Fin 3 → ℝ := ![(1 / 3 : ℝ), 1 / 3, 1 / 3]
  have hpos : ∀ s : Fin 3, 0 < μ s := fun s ↦ by fin_cases s <;> norm_num [μ]
  have hsum : ∑ s : Fin 3, μ s = 1 := by norm_num [Fin.sum_univ_three, μ]
  have hvm : μ ᵥ* cycleThreePureMatrix = μ := by
    ext j; fin_cases j <;>
      norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_three, μ, cycleThreePureMatrix_apply]
  exact (eq_stationaryDist_of_vecMul cycleThreePureMatrix_mem_rowStochastic
    cycleThreePureMatrix_isIrreducible hpos hsum hvm).symm

/-- Time reversal of `cycleThreePureMatrix` equals `cycleThreePureMatrixᵀ`. -/
theorem timeRevMatrix_cycleThreePureMatrix :
    timeRevMatrix cycleThreePureMatrix (stationaryDist cycleThreePureMatrix) =
      cycleThreePureMatrixᵀ := by
  rw [stationaryDist_cycleThreePureMatrix]; ext i j
  fin_cases i <;> fin_cases j <;> norm_num [timeRevMatrix_apply, cycleThreePureMatrix_apply]

/-- Concrete witness for `valueFunction_eq_pageRankVector` (`\label{thm:value_pagerank}`) and
`tendsto_one_sub_mul_valueFunction_nhdsWithin_Iio_one` (`\label{lem:undiscounted_limit}`) on the
periodic `3`-cycle `cycleThreePureMatrix` with `γ = 1 / 2` and reward `![1, 0, 0]`. -/
theorem valueFunction_cycleThreePureMatrix_witness :
    let P := cycleThreePureMatrix
    let μ := stationaryDist P
    let Pstar := timeRevMatrix P μ
    let r : Fin 3 → ℝ := ![(1 : ℝ), 0, 0]
    let w := pageRankVector Pstar (1 / 2) (rewardRestartVec r μ)
    valueFunction P (1 / 2) r = ![(8 / 7 : ℝ), 2 / 7, 4 / 7] ∧
      w = ![(4 / 7 : ℝ), 1 / 7, 2 / 7] ∧
      Tendsto (fun γ : ℝ ↦ (1 - γ) * valueFunction P γ r 0) (𝓝[<] (1 : ℝ)) (𝓝 (1 / 3)) := by
  intro P μ Pstar r w
  have hv : valueFunction P (1 / 2) r = ![(8 / 7 : ℝ), 2 / 7, 4 / 7] := by
    let v : Fin 3 → ℝ := ![(8 / 7 : ℝ), 2 / 7, 4 / 7]
    have hbell : IsBellmanSolution P (1 / 2) r v := by
      rw [isBellmanSolution_iff]; ext i
      fin_cases i <;> norm_num [v, r, P, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        cycleThreePureMatrix_apply]
    exact ((isBellmanSolution_iff_eq_valueFunction cycleThreePureMatrix_mem_rowStochastic
      (by norm_num) (by norm_num) r v).mp hbell).symm
  have hw : w = ![(4 / 7 : ℝ), 1 / 7, 2 / 7] := by
    have hth1 := (valueFunction_eq_pageRankVector cycleThreePureMatrix_mem_rowStochastic
      cycleThreePureMatrix_isIrreducible (γ := 1 / 2) (by norm_num) (by norm_num) (r := r)
      (fun s ↦ by fin_cases s <;> norm_num [r]) ⟨0, by norm_num [r]⟩).2.2
    ext s; have hs := hth1 s
    rw [hv, stationaryDist_cycleThreePureMatrix] at hs
    dsimp only [w, Pstar, μ]; rw [stationaryDist_cycleThreePureMatrix]
    rw [Fin.sum_univ_three] at hs
    fin_cases s <;> norm_num [r] at hs ⊢ <;> linarith
  refine ⟨hv, hw, ?_⟩
  have hlim := tendsto_one_sub_mul_valueFunction_nhdsWithin_Iio_one
    cycleThreePureMatrix_mem_rowStochastic cycleThreePureMatrix_isIrreducible r 0
  rw [stationaryDist_cycleThreePureMatrix] at hlim
  simpa [Fin.sum_univ_three, r] using hlim

private lemma inv_one_sub_half_cycleThreePureMatrix :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (1 / 2 : ℝ) • cycleThreePureMatrix)⁻¹ =
      Matrix.of ![![(8 / 7 : ℝ), 4 / 7, 2 / 7],
        ![2 / 7, 8 / 7, 4 / 7], ![4 / 7, 2 / 7, 8 / 7]] := by
  refine Matrix.inv_eq_right_inv ?_; ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, cycleThreePureMatrix_apply]

/-- **Unweighted pairing counterexample**: on `cycleThreePureMatrix`,
`canonicalPairing (P *ᵥ e₀) e₁ = 0 ≠ 1 = canonicalPairing e₀ (e₁ ᵥ* P^*)`. -/
theorem not_canonicalPairing_mulVec_timeRevMatrix :
    let P := cycleThreePureMatrix; let μ := stationaryDist P
    let e₀ : Fin 3 → ℝ := ![(1 : ℝ), 0, 0]; let e₁ : Fin 3 → ℝ := ![(0 : ℝ), 1, 0]
    canonicalPairing (P *ᵥ e₀) e₁ ≠ canonicalPairing e₀ (e₁ ᵥ* timeRevMatrix P μ) := by
  intro P μ e₀ e₁; rw [timeRevMatrix_cycleThreePureMatrix]
  norm_num [canonicalPairing_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
    e₀, e₁, P, cycleThreePureMatrix_apply]

/-- **Right-acting backward resolvent counterexample**: on `cycleThreePureMatrix` at `γ = 1 / 2`,
`l2Inner μ (forwardResolvent P (1 / 2) e₀) e₁ ≠
l2Inner μ e₀ (backwardResolventMeas P μ (1 / 2) e₁)`. -/
theorem not_l2Inner_forwardResolvent_backwardResolventMeas :
    let P := cycleThreePureMatrix; let μ := stationaryDist P
    let e₀ : Fin 3 → ℝ := ![(1 : ℝ), 0, 0]; let e₁ : Fin 3 → ℝ := ![(0 : ℝ), 1, 0]
    l2Inner μ (forwardResolvent P (1 / 2) e₀) e₁ ≠
      l2Inner μ e₀ (backwardResolventMeas P μ (1 / 2) e₁) := by
  intro P μ e₀ e₁
  have hinv_star :
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (1 / 2 : ℝ) • timeRevMatrix P μ)⁻¹ =
        (((1 : Matrix (Fin 3) (Fin 3) ℝ) - (1 / 2 : ℝ) • P)⁻¹)ᵀ := by
    rw [inv_one_sub_smul_timeRevMatrix P
      (fun s ↦ (stationaryDist_pos cycleThreePureMatrix_mem_rowStochastic
        cycleThreePureMatrix_isIrreducible s).ne') (1 / 2)
      (isUnit_one_sub_smul_of_mem_rowStochastic cycleThreePureMatrix_mem_rowStochastic
        (by norm_num) (by norm_num)), stationaryDist_cycleThreePureMatrix]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [timeRevMatrix_apply]
  dsimp only [μ, P]
  rw [l2Inner_apply, l2Inner_apply, forwardResolvent_def, backwardResolventMeas_def, hinv_star,
    inv_one_sub_half_cycleThreePureMatrix, stationaryDist_cycleThreePureMatrix]
  norm_num [Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_three, e₀, e₁]

/-- **Right-argument `l2Inner` vs `canonicalPairing` counterexample**: on `cycleThreePureMatrix`
at `γ = 1 / 2`, `l2Inner μ e₀ (forwardResolvent P (1 / 2) e₁) ≠
canonicalPairing (phiDensity μ (forwardResolvent P (1 / 2) e₀)) e₁`. -/
theorem not_l2Inner_right_eq_canonicalPairing_phiDensity :
    let P := cycleThreePureMatrix; let μ := stationaryDist P
    let e₀ : Fin 3 → ℝ := ![(1 : ℝ), 0, 0]; let e₁ : Fin 3 → ℝ := ![(0 : ℝ), 1, 0]
    l2Inner μ e₀ (forwardResolvent P (1 / 2) e₁) ≠
      canonicalPairing (phiDensity μ (forwardResolvent P (1 / 2) e₀)) e₁ := by
  intro P μ e₀ e₁; dsimp only [μ, P]
  simp only [l2Inner_apply, canonicalPairing_apply, phiDensity_apply, forwardResolvent_def,
    inv_one_sub_half_cycleThreePureMatrix, stationaryDist_cycleThreePureMatrix]
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, e₀, e₁]

end CycleThreeCounterexamples

end Papers.arxiv_2605_00532
