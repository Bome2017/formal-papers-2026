module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghyun Lee, Sanghwa Kim, Yassir Jedra,
   Alexandre Proutière, Se-Young Yun, "Instance-Optimal Estimation with Multiple LLM Judges on a
   Budget", arXiv:2605.23362 (v1), https://arxiv.org/abs/2605.23362v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.SampleStdDev
public import Papers.arxiv_2605_23362.TwoPhase

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Probability.Moments.Variance

/-!
# Phase-I Empirical Bernstein Concentration and Variance-Mismatch Algebra for Est-IVWE

Section 4 (`004UnknownUpper.tex`) and Appendix B (`902Proof-Unknown.tex`) foundations for
**Est-IVWE** (`arXiv:2605.23362v1`):

1. **Empirical Bernstein concentration**:
   `empirical_bernstein_prefix` and `empirical_bernstein_phaseOne`.
2. **Easy/hard optimistic sandwich**:
   `easy_hard_sandwich_pointwise`, `easy_hard_phaseOne_sandwich`, and
   `estIvwe_phaseOne_good_compl_le`.
3. **Variance-mismatch error algebra (`902Proof-Unknown.tex:58-118`)**:
   `estIvweConst1`, `estIvweConst2`, and `estIvwe_error_algebra`.

## Source correspondence

- `902Proof-Unknown.tex`: `empirical_bernstein_phaseOne`.
- `902Proof-Unknown.tex`: `easy_hard_phaseOne_sandwich`.
- `902Proof-Unknown.tex` (§B.2–B.3): `estIvweConst1`, `estIvweConst2`, `estIvwe_error_algebra`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_23362

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

/-! ### 1. Lemma B.1 and Lemma B.2 -/

private lemma measurable_prefixPhaseOneStdDev_coord {K J N₀ : ℕ} (k : Fin K) (j : Fin J) :
    Measurable fun h₁ : Hist K J (K * J * N₀) ↦ prefixPhaseOneStdDev le_rfl h₁ k j :=
  (measurable_pi_apply j).comp
    ((measurable_pi_apply k).comp (measurable_prefixPhaseOneStdDev le_rfl))

private lemma measurableSet_phaseOne_abs_le {K J N₀ : ℕ} (σ : Fin K → Fin J → ℝ) (r : ℝ) :
    MeasurableSet {h₁ : Hist K J (K * J * N₀) |
      ∀ (k : Fin K) (j : Fin J), |prefixPhaseOneStdDev le_rfl h₁ k j - σ k j| ≤ r} := by
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun j ↦ measurableSet_le
    (continuous_abs.measurable.comp ((measurable_prefixPhaseOneStdDev_coord k j).sub
      measurable_const)) measurable_const

/-- Measurability of the Phase-I optimistic-sandwich event `G₁`. -/
lemma measurableSet_phaseOne_sandwich {K J N₀ : ℕ} (σ : Fin K → Fin J → ℝ) (τ : ℝ) :
    MeasurableSet {h₁ : Hist K J (K * J * N₀) | ∀ (k : Fin K) (j : Fin J),
      σ k j ≤ τ + prefixPhaseOneStdDev le_rfl h₁ k j ∧
        τ + prefixPhaseOneStdDev le_rfl h₁ k j ≤ σ k j + 2 * τ} := by
  simp only [ofPred_forall, ofPred_and]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun j ↦ ?_
  have hm := measurable_prefixPhaseOneStdDev_coord (K := K) (J := J) (N₀ := N₀) k j
  exact (measurableSet_le measurable_const (measurable_const.add hm)).inter
    (measurableSet_le (measurable_const.add hm) measurable_const)

/-- **Phase-I Empirical Bernstein Concentration (prefix form)**: under the
forced-exploration prefix law `μ₁` of `N₀ ≥ 2` uniform pulls per `(k, j)` pair, all empirical
standard deviations `prefixPhaseOneStdDev` simultaneously stay within the Maurer--Pontil
confidence radius with probability at least `1 - δ`. -/
theorem empirical_bernstein_prefix {K J N₀ : ℕ} [NeZero K] [NeZero J] {R δ : ℝ}
    {s : Fin K → ℝ} {σ : Fin K → Fin J → ℝ} {ν : Fin K → Fin J → Measure ℝ}
    (hR : 0 ≤ R) (hN₀ : 2 ≤ N₀) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (hσ : ∀ k j, 0 ≤ σ k j) (hν : IsBoundedScoreEnv R s σ ν) :
    let T₁ := K * J * N₀
    let μ₁ := trajPrefixMeasure (ivweAlgorithm (K := K) (J := J) (fun _ _ ↦ N₀) (fun _ _ ↦ 1) T₁)
      ν T₁ le_rfl
    1 - δ ≤ μ₁.real {h₁ | ∀ (k : Fin K) (j : Fin J),
      |prefixPhaseOneStdDev le_rfl h₁ k j - σ k j| ≤
        R * √(2 * Real.log (2 * (K : ℝ) * (J : ℝ) / δ) / ((N₀ : ℝ) - 1))} := by
  intro T₁ μ₁; have : ∀ k j, IsProbabilityMeasure (ν k j) := hν.isProbabilityMeasure
  let P₁ : Measure (Fin T₁ → ℝ) :=
    Measure.pi fun i : Fin T₁ ↦ obsKernel ν (scheduledAction (K := K) (J := J) (fun _ _ ↦ N₀) i.1)
  let emb : (Fin T₁ → ℝ) → Hist K J T₁ := fun x i ↦
    (scheduledAction (K := K) (J := J) (fun _ _ ↦ N₀) i.1, x i)
  have hemb : Measurable emb :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.prodMk (measurable_pi_apply i)
  let r := R * √(2 * Real.log (2 * (K : ℝ) * (J : ℝ) / δ) / ((N₀ : ℝ) - 1))
  let G₁ : Set (Hist K J T₁) :=
    {h₁ | ∀ (k : Fin K) (j : Fin J), |prefixPhaseOneStdDev le_rfl h₁ k j - σ k j| ≤ r}
  let X : Fin K → Fin J → Fin N₀ → (Fin T₁ → ℝ) → ℝ := fun k j n x ↦ x (phaseOneIdx k j n)
  let n₀ : Fin N₀ := ⟨0, lt_of_lt_of_le (by norm_num) hN₀⟩
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr (NeZero.pos J)
  let δ' := δ / ((K : ℝ) * (J : ℝ))
  have hδ'_pos : 0 < δ' := div_pos hδ.1 (mul_pos hK_pos hJ_pos)
  have hδ'_le1 : δ' ≤ 1 := (div_le_one (mul_pos hK_pos hJ_pos)).mpr (hδ.2.trans
    (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne K)))
      (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne J)))))
  have hpair_le : ∀ p : Fin K × Fin J,
      P₁.real {x | r <
        |√(sampleSumSqDev (fun n ↦ X p.1 p.2 n x) / ((N₀ : ℝ) - 1)) - σ p.1 p.2|} ≤ δ' := by
    rintro ⟨k, j⟩
    have hind : iIndepFun (X k j) P₁ := (iIndepFun_pi fun _ ↦ aemeasurable_id).precomp
      fun _ _ hn ↦ congrArg Prod.snd (@phaseOne_idx_inj K J N₀ ((k, j), _) ((k, j), _) hn)
    have hlaw : ∀ n : Fin N₀, HasLaw (X k j n) (ν k j) P₁ := fun n ↦ by
      simpa [X, phaseOneIdx_val, scheduledAction_const_block] using (measurePreserving_eval
        (fun i : Fin T₁ ↦ obsKernel ν (scheduledAction (K := K) (J := J) (fun _ _ ↦ N₀) i.1))
        (phaseOneIdx k j n)).hasLaw
    have hident : ∀ n : Fin N₀, IdentDistrib (X k j n) (X k j n₀) P₁ P₁ := fun n ↦
      ⟨(hlaw n).aemeasurable, (hlaw n₀).aemeasurable, by rw [(hlaw n).map_eq, (hlaw n₀).map_eq]⟩
    have hmem : ∀ᵐ x ∂P₁, X k j n₀ x ∈ Icc 0 R := (ae_map_iff (hlaw n₀).aemeasurable
      measurableSet_Icc).mp ((hlaw n₀).map_eq.symm ▸ hν.ae_mem_Icc k j)
    have hvar : √(variance (X k j n₀) P₁) = σ k j := by
      have hid : IdentDistrib (X k j n₀) id P₁ (ν k j) :=
        ⟨(hlaw n₀).aemeasurable, aemeasurable_id, by rw [Measure.map_id, (hlaw n₀).map_eq]⟩
      rw [hid.variance_eq, hν.variance_eq k j, Real.sqrt_sq (hσ k j)]
    have hq := measureReal_abs_sqrt_sampleSumSqDev_div_sub_sqrt_variance_gt_quantile_le
      (ι := Fin N₀) (μ := P₁) (Y := X k j) (a := 0) (b := R) (δ := δ')
      (by simpa using hN₀) n₀ hR hδ'_pos hδ'_le1 hind hident hmem
    rwa [hvar, Fintype.card_fin,
      show (R - 0) * √(2 * Real.log (2 / δ') / ((N₀ : ℝ) - 1)) = r by
        rw [sub_zero, show 2 / δ' = 2 * (K : ℝ) * (J : ℝ) / δ by
          dsimp [δ']; field_simp [hK_pos.ne', hJ_pos.ne', hδ.1.ne']]] at hq
  have hstd_eq : ∀ x k j, prefixPhaseOneStdDev le_rfl (emb x) k j =
      √(sampleSumSqDev (fun n ↦ X k j n x) / ((N₀ : ℝ) - 1)) := fun x k j ↦ by
    rw [prefixPhaseOneStdDev_apply]; congr 3; funext n
    exact congrArg (fun idx ↦ (emb x idx).2) (Fin.ext (phaseOneIdx_val k j n).symm)
  have hcompl_le : P₁.real (emb ⁻¹' G₁)ᶜ ≤ δ := by
    rw [show (emb ⁻¹' G₁)ᶜ = ⋃ p : Fin K × Fin J,
        {x : Fin T₁ → ℝ |
          r < |√(sampleSumSqDev (fun n ↦ X p.1 p.2 n x) / ((N₀ : ℝ) - 1)) - σ p.1 p.2|} by
      ext x; simp only [mem_compl_iff, mem_preimage, G₁, mem_ofPred_eq, not_forall, not_le,
        mem_iUnion, Prod.exists, hstd_eq]]
    refine (measureReal_iUnion_fintype_le _).trans <|
      (Finset.sum_le_sum fun p _ ↦ hpair_le p).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, δ']; field_simp [hK_pos.ne', hJ_pos.ne']
  have hsum :=
    measureReal_add_measureReal_compl (μ := P₁) (hemb (measurableSet_phaseOne_abs_le σ r))
  rw [probReal_univ] at hsum; change 1 - δ ≤ μ₁.real G₁; dsimp only [μ₁]
  rw [trajPrefixMeasure_ivweAlgorithm,
    map_measureReal_apply hemb (measurableSet_phaseOne_abs_le σ r)]; linarith

/-- **Lemma B.1 (`\label{lem:empirical-bernstein}`, `902Proof-Unknown.tex:27-33`)**:
under `trajMeasure (estIvweAlgorithm p c B N₀ τ) ν`, with probability at least `1 - δ`,
simultaneously for all `(k, j) ∈ [K] × [J]`,
`|phaseOneStdDev h k j - σ k j| ≤ R * √(2 * Real.log (2 * K * J / δ) / (N₀ - 1))`. -/
theorem empirical_bernstein_phaseOne {K J N₀ : ℕ} [NeZero K] [NeZero J]
    (p : ℝ≥0∞) (c : Fin J → ℝ) (B τ : ℝ) {R δ : ℝ} {s : Fin K → ℝ}
    {σ : Fin K → Fin J → ℝ} {ν : Fin K → Fin J → Measure ℝ}
    (hR : 0 ≤ R) (hN₀ : 2 ≤ N₀) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (hσ : ∀ k j, 0 ≤ σ k j) (hν : IsBoundedScoreEnv R s σ ν) :
    1 - δ ≤ (trajMeasure (estIvweAlgorithm p c B N₀ τ) ν).real
      {h | ∀ (k : Fin K) (j : Fin J),
        |phaseOneStdDev h k j - σ k j| ≤
          R * √(2 * Real.log (2 * (K : ℝ) * (J : ℝ) / δ) / ((N₀ : ℝ) - 1))} := by
  have : ∀ k j, IsProbabilityMeasure (ν k j) := hν.isProbabilityMeasure
  let T₁ := K * J * N₀; let T₂ := phaseTwoHorizon K c B N₀
  let r := R * √(2 * Real.log (2 * (K : ℝ) * (J : ℝ) / δ) / ((N₀ : ℝ) - 1))
  let S : Set (Hist K J (T₁ + T₂)) :=
    {h | ∀ (k : Fin K) (j : Fin J), |phaseOneStdDev h k j - σ k j| ≤ r}
  have hS_meas : MeasurableSet S := by
    simp only [S, ofPred_forall]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun j ↦ measurableSet_le
      (continuous_abs.measurable.comp ((measurable_phaseOneStdDev k j).sub measurable_const))
      measurable_const
  let G₁ : Set (Hist K J T₁) :=
    {h₁ | ∀ (k : Fin K) (j : Fin J), |prefixPhaseOneStdDev le_rfl h₁ k j - σ k j| ≤ r}
  have hpre : Function.uncurry (@joinHist K J T₁ T₂) ⁻¹' S = G₁ ×ˢ Set.univ := by
    ext ⟨h₁, h₂⟩; simp only [mem_preimage, Function.uncurry, mem_prod, mem_univ, and_true,
      S, G₁, mem_ofPred_eq, phaseOneStdDev_joinHist]
  change 1 - δ ≤ (trajMeasure (estIvweAlgorithm p c B N₀ τ) ν).real S
  rw [trajMeasure_estIvweAlgorithm, map_measureReal_apply measurable_joinHist hS_meas, hpre,
    measureReal_def, Measure.compProd_apply_prod (measurableSet_phaseOne_abs_le σ r)
      MeasurableSet.univ]
  simp only [measure_univ, setLIntegral_one, ← measureReal_def]
  exact empirical_bernstein_prefix hR hN₀ hδ hσ hν

/-- Pointwise easy/hard sandwich lemma (`902Proof-Unknown.tex:43-54`): splitting on `σ ≤ τ` vs
`τ < σ`, any empirical estimate `σ_hat ≥ 0` satisfying `|σ_hat - σ| ≤ τ` obeys
`σ ≤ τ + σ_hat ≤ σ + 2 * τ` (and `τ ≤ τ + σ_hat`). -/
lemma easy_hard_sandwich_pointwise {σ σ_hat τ : ℝ} (hσ_hat : 0 ≤ σ_hat)
    (habs : |σ_hat - σ| ≤ τ) :
    σ ≤ τ + σ_hat ∧ τ + σ_hat ≤ σ + 2 * τ ∧ τ ≤ τ + σ_hat := by
  have h := abs_sub_le_iff.mp habs
  by_cases heasy : σ ≤ τ <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- **Lemma B.2 (`\label{lem:easy-hard}`, `902Proof-Unknown.tex:36-54`)**:
when `τ ≥ R * √(2 * Real.log (2 * K * J / δ) / (N₀ - 1))`, with probability at least `1 - δ` under
`trajMeasure (estIvweAlgorithm p c B N₀ τ) ν`, simultaneously for all `(k, j) ∈ [K] × [J]`,
`σ k j ≤ τ + phaseOneStdDev h k j ≤ σ k j + 2 * τ`. -/
theorem easy_hard_phaseOne_sandwich {K J N₀ : ℕ} [NeZero K] [NeZero J]
    (p : ℝ≥0∞) (c : Fin J → ℝ) (B τ : ℝ) {R δ : ℝ} {s : Fin K → ℝ}
    {σ : Fin K → Fin J → ℝ} {ν : Fin K → Fin J → Measure ℝ}
    (hR : 0 ≤ R) (hN₀ : 2 ≤ N₀) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (hσ : ∀ k j, 0 ≤ σ k j) (hν : IsBoundedScoreEnv R s σ ν)
    (hτ : R * √(2 * Real.log (2 * (K : ℝ) * (J : ℝ) / δ) / ((N₀ : ℝ) - 1)) ≤ τ) :
    1 - δ ≤ (trajMeasure (estIvweAlgorithm p c B N₀ τ) ν).real
      {h | ∀ (k : Fin K) (j : Fin J),
        σ k j ≤ τ + phaseOneStdDev h k j ∧ τ + phaseOneStdDev h k j ≤ σ k j + 2 * τ} := by
  have : ∀ k j, IsProbabilityMeasure (ν k j) := hν.isProbabilityMeasure
  refine (empirical_bernstein_phaseOne p c B τ hR hN₀ hδ hσ hν).trans (measureReal_mono ?_)
  intro h hh k j
  have hsw := easy_hard_sandwich_pointwise
    ((phaseOneStdDev_def h k j).symm ▸ Real.sqrt_nonneg _) ((hh k j).trans hτ)
  exact ⟨hsw.1, hsw.2.1⟩

/-- Phase-I bad-event measure bound `μ₁ G₁ᶜ ≤ ENNReal.ofReal (δ / 2)` for the good sandwich
event `G₁` at confidence level `δ / 2`. -/
theorem estIvwe_phaseOne_good_compl_le {K J N₀ : ℕ} [NeZero K] [NeZero J]
    {R δ τ : ℝ} {s : Fin K → ℝ} {σ : Fin K → Fin J → ℝ} {ν : Fin K → Fin J → Measure ℝ}
    (hR : 0 ≤ R) (hN₀ : 2 ≤ N₀) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hσ : ∀ k j, 0 ≤ σ k j) (hν : IsBoundedScoreEnv R s σ ν)
    (hτ : R * √(2 * Real.log (4 * (K : ℝ) * (J : ℝ) / δ) / ((N₀ : ℝ) - 1)) ≤ τ) :
    let T₁ := K * J * N₀
    let μ₁ := trajPrefixMeasure (ivweAlgorithm (K := K) (J := J) (fun _ _ ↦ N₀) (fun _ _ ↦ 1) T₁)
      ν T₁ le_rfl
    let G₁ : Set (Hist K J T₁) := {h₁ | ∀ (k : Fin K) (j : Fin J),
      σ k j ≤ τ + prefixPhaseOneStdDev le_rfl h₁ k j ∧
        τ + prefixPhaseOneStdDev le_rfl h₁ k j ≤ σ k j + 2 * τ}
    μ₁ G₁ᶜ ≤ ENNReal.ofReal (δ / 2) := by
  intro T₁ μ₁ G₁; have : ∀ k j, IsProbabilityMeasure (ν k j) := hν.isProbabilityMeasure
  have hlog : Real.log (2 * (K : ℝ) * (J : ℝ) / (δ / 2)) =
      Real.log (4 * (K : ℝ) * (J : ℝ) / δ) := by congr 1; ring
  have hconc := empirical_bernstein_prefix hR hN₀ ⟨half_pos hδ.1, by linarith [hδ.2]⟩ hσ hν
  rw [hlog] at hconc
  have hmono : μ₁.real {h₁ | ∀ k j, |prefixPhaseOneStdDev le_rfl h₁ k j - σ k j| ≤
      R * √(2 * Real.log (4 * (K : ℝ) * (J : ℝ) / δ) / ((N₀ : ℝ) - 1))} ≤ μ₁.real G₁ :=
    measureReal_mono fun h₁ hh₁ k j ↦ by
      have hsw := easy_hard_sandwich_pointwise
        ((prefixPhaseOneStdDev_apply le_rfl h₁ k j).symm ▸ Real.sqrt_nonneg _)
        ((hh₁ k j).trans hτ)
      exact ⟨hsw.1, hsw.2.1⟩
  have hsum := measureReal_add_measureReal_compl (measurableSet_phaseOne_sandwich σ τ) (μ := μ₁)
  rw [probReal_univ] at hsum; rw [← ofReal_measureReal (measure_ne_top μ₁ G₁ᶜ)]
  exact ENNReal.ofReal_le_ofReal (by linarith [hconc, hmono])

/-! ### 2. Variance-mismatch error algebra (`902Proof-Unknown.tex:58-118`) -/

/-- First variance-mismatch constant `C*_{p,1}` (`902Proof-Unknown.tex:90-92`). -/
noncomputable def estIvweConst1 {K J : ℕ} [NeZero J] (p : ℝ≥0∞)
    (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ) : ℝ :=
  let q := 2 * allocExp p
  let cnorm := (∑ k : Fin K, (√(c (optimalJudge σ c k))) ^ q) ^ (1 / q)
  if 2 ≤ p then 2 * cnorm else 2 * cnorm / q

lemma estIvweConst1_def {K J : ℕ} [NeZero J] (p : ℝ≥0∞) (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ) :
    estIvweConst1 p σ c = let q := 2 * allocExp p
      let cnorm := (∑ k : Fin K, (√(c (optimalJudge σ c k))) ^ q) ^ (1 / q)
      if 2 ≤ p then 2 * cnorm else 2 * cnorm / q := by rfl

lemma estIvweConst1_nonneg {K J : ℕ} [NeZero J] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ) : 0 ≤ estIvweConst1 p σ c := by
  rw [estIvweConst1_def]; have hq : 0 < 2 * allocExp p := mul_pos two_pos (allocExp_pos hp)
  split_ifs <;> positivity

/-- Second variance-mismatch constant `C*_{p,2}` (`902Proof-Unknown.tex:90`), set to `0` when
`2 ≤ p`. -/
noncomputable def estIvweConst2 {K J : ℕ} [NeZero J] (p : ℝ≥0∞)
    (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ) : ℝ :=
  let q := 2 * allocExp p
  let cnorm := (∑ k : Fin K, (√(c (optimalJudge σ c k))) ^ q) ^ (1 / q)
  if 2 ≤ p then 0 else (√(optimalAllocObj p σ c)) ^ (1 - q) * 2 ^ q * cnorm ^ q / q

lemma estIvweConst2_def {K J : ℕ} [NeZero J] (p : ℝ≥0∞) (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ) :
    estIvweConst2 p σ c = let q := 2 * allocExp p
      let cnorm := (∑ k : Fin K, (√(c (optimalJudge σ c k))) ^ q) ^ (1 / q)
      if 2 ≤ p then 0 else (√(optimalAllocObj p σ c)) ^ (1 - q) * 2 ^ q * cnorm ^ q / q := by rfl

lemma estIvweConst2_nonneg {K J : ℕ} [NeZero J] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ) : 0 ≤ estIvweConst2 p σ c := by
  rw [estIvweConst2_def]; have hq : 0 < 2 * allocExp p := mul_pos two_pos (allocExp_pos hp)
  split_ifs
  · exact le_rfl
  · exact div_nonneg (by positivity) hq.le

private lemma rpow_add_le_add_rpow_of_le_one {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hq0 : 0 < q) (hq1 : q ≤ 1) : (x + y) ^ q ≤ x ^ q + y ^ q := by
  rcases (add_nonneg hx hy).eq_or_lt with h0 | hpos
  · simp [show x = 0 by linarith, show y = 0 by linarith, hq0.ne']
  · have hstep : ∀ z, 0 ≤ z → z ≤ x + y → z / (x + y) ≤ (z / (x + y)) ^ q := fun z hz hle ↦ by
      rcases hz.eq_or_lt with rfl | hz_pos
      · simp [hq0.ne']
      · simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge (div_pos hz_pos hpos) ((div_le_one hpos).mpr hle) hq1
    have h1 := hstep x hx (le_add_of_nonneg_right hy)
    have h2 := hstep y hy (le_add_of_nonneg_left hx)
    rw [Real.div_rpow hx hpos.le] at h1; rw [Real.div_rpow hy hpos.le] at h2
    have hsum : 1 ≤ (x ^ q + y ^ q) / (x + y) ^ q := by
      rw [← div_self hpos.ne']
      linarith [add_div x y (x + y), add_div (x ^ q) (y ^ q) ((x + y) ^ q)]
    rwa [one_le_div (Real.rpow_pos_of_pos hpos q)] at hsum

private lemma rpow_add_le_add_mul_rpow_of_one_lt {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 1 < r) : (x + y) ^ r ≤ x ^ r + r * (x + y) ^ (r - 1) * y := by
  rcases hy.eq_or_lt with rfl | hy_pos
  · simp
  · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ r) (Icc x (x + y)) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn
    have hderiv : ∀ t ∈ Ioo x (x + y), HasDerivAt (fun u : ℝ ↦ u ^ r) (r * t ^ (r - 1)) t :=
      fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt hx ht.1).ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ r) _
      (by linarith : x < x + y) hcont hderiv
    have hmono := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hx.trans hξ.1.le) hξ.2.le (by linarith : 0 ≤ r - 1)) (by linarith : 0 ≤ r)
    rw [hslope, show x + y - x = y by ring, div_le_iff₀ hy_pos] at hmono; linarith

private lemma two_mul_allocExp_bounds {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (2 ≤ p → 1 ≤ 2 * allocExp p) ∧ (¬ 2 ≤ p → 2 / 3 ≤ 2 * allocExp p ∧ 2 * allocExp p < 1) := by
  refine ⟨fun hp2 ↦ ?_, fun hnot ↦ ?_⟩
  · by_cases htop : p = ⊤
    · subst htop; simp
    · rw [allocExp_of_ne_top htop]
      have hp2R : (2 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp2
      rw [mul_div_assoc', le_div_iff₀ (by linarith)]; linarith
  · have hlt2 : p < 2 := lt_of_not_ge hnot; have htop : p ≠ ⊤ := ne_top_of_lt hlt2
    rw [allocExp_of_ne_top htop]
    have hp1R : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp
    have hp2R : p.toReal < 2 := by simpa using ENNReal.toReal_strict_mono (by norm_num) hlt2
    rw [mul_div_assoc', div_le_div_iff₀ (by norm_num) (by linarith), div_lt_one (by linarith)]
    exact ⟨by linarith, by linarith⟩

private lemma empirical_Shat_rpow_le {K J : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {σ σ_bar : Fin K → Fin J → ℝ} {c : Fin J → ℝ} {τ : ℝ}
    (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j) (hτ : 0 ≤ τ)
    (hsand : ∀ k j, σ k j ≤ σ_bar k j ∧ σ_bar k j ≤ σ k j + 2 * τ) :
    (∑ k : Fin K, (minCostVar σ_bar c k) ^ allocExp p) ^ (1 / (2 * allocExp p)) ≤
      √(optimalAllocObj p σ c) + estIvweConst1 p σ c * τ +
        estIvweConst2 p σ c * τ ^ (2 * allocExp p) := by
  have hp : 1 ≤ p := Fact.out; let α := allocExp p; have hα : 0 < α := allocExp_pos hp
  let q := 2 * α; have hq_pos : 0 < q := mul_pos two_pos hα
  let jstar := optimalJudge σ c; let m := minCostVar σ c; let mhat := minCostVar σ_bar c
  have hm_pos := minCostVar_pos hσ hc
  have hmhat_nn := minCostVar_nonneg (σ := σ_bar) (fun j ↦ (hc j).le)
  let cstar : Fin K → ℝ := fun k ↦ c (jstar k)
  let cnorm := (∑ k : Fin K, (√(cstar k)) ^ q) ^ (1 / q)
  have hcnorm_nn : 0 ≤ cnorm := by positivity
  have hmhat_sqrt : ∀ k, √(mhat k) ≤ √(m k) + 2 * τ * √(cstar k) := fun k ↦ by
    have h2 := Real.sqrt_le_sqrt (minCostVar_le σ_bar c k (jstar k))
    rw [Real.sqrt_mul (hc _).le, Real.sqrt_sq ((hσ k _).le.trans (hsand k _).1)] at h2
    have h3 := mul_le_mul_of_nonneg_left (hsand k (jstar k)).2 (Real.sqrt_nonneg (cstar k))
    have hm_eq : √(m k) = √(cstar k) * σ k (jstar k) := by
      rw [show m k = minCostVar σ c k from rfl, minCostVar_def, Real.sqrt_mul (hc _).le,
        Real.sqrt_sq (hσ k _).le]
    linarith
  have hsum_le : (∑ k : Fin K, (mhat k) ^ α) ^ (1 / q) ≤
      (∑ k : Fin K, (√(m k) + 2 * τ * √(cstar k)) ^ q) ^ (1 / q) :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hmhat_nn k) _)
      (Finset.sum_le_sum fun k _ ↦ by
        have h1 := Real.rpow_le_rpow (Real.sqrt_nonneg _) (hmhat_sqrt k) hq_pos.le
        rwa [Real.sqrt_eq_rpow, ← Real.rpow_mul (hmhat_nn k), show (1 / 2 : ℝ) * q = α by
          dsimp [q]; ring] at h1) (by positivity)
  have hX_eq : (∑ k : Fin K, (√(m k)) ^ q) ^ (1 / q) = √(optimalAllocObj p σ c) := by
    simp_rw [fun k ↦ show (√(m k)) ^ q = (m k) ^ α by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hm_pos k).le]; congr 1; dsimp [q]; ring]
    rw [optimalAllocObj_def, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hm_pos k).le _)]
    congr 1; dsimp [q]; ring
  have hY_eq : (∑ k : Fin K, (2 * τ * √(cstar k)) ^ q) = (2 * τ) ^ q * cnorm ^ q := by
    calc ∑ k : Fin K, (2 * τ * √(cstar k)) ^ q
        = ∑ k : Fin K, (2 * τ) ^ q * √(cstar k) ^ q :=
          Finset.sum_congr rfl fun k _ ↦ Real.mul_rpow (by positivity) (Real.sqrt_nonneg _)
      _ = (2 * τ) ^ q * ∑ k : Fin K, √(cstar k) ^ q := (Finset.mul_sum _ _ _).symm
      _ = (2 * τ) ^ q * cnorm ^ q := by
          rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
            one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  refine hsum_le.trans ?_
  by_cases hp2 : 2 ≤ p
  · have htri := Real.Lp_add_le (s := (Finset.univ : Finset (Fin K)))
      (f := fun k ↦ √(m k)) (g := fun k ↦ 2 * τ * √(cstar k)) ((two_mul_allocExp_bounds hp).1 hp2)
    simp_rw [abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * τ) (Real.sqrt_nonneg _)),
      abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (by positivity : 0 ≤ 2 * τ) (Real.sqrt_nonneg _)))] at htri
    rw [show (∑ i ∈ Finset.univ, √(m i) ^ q) ^ (1 / q) = √(optimalAllocObj p σ c) from hX_eq,
      show (∑ i ∈ Finset.univ, (2 * τ * √(cstar i)) ^ q) ^ (1 / q) = 2 * τ * cnorm by
        rw [hY_eq, ← Real.mul_rpow (by positivity) hcnorm_nn, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hq_pos.ne', Real.rpow_one]] at htri
    rw [estIvweConst1_def, estIvweConst2_def]; simp only [hp2, ↓reduceIte, zero_mul, add_zero]
    exact htri.trans_eq (by dsimp [q, α, cnorm, cstar, jstar]; ring)
  · obtain ⟨hq_ge, hq_lt1⟩ := (two_mul_allocExp_bounds hp).2 hp2
    let X := ∑ k : Fin K, (√(m k)) ^ q; let Y := ∑ k : Fin K, (2 * τ * √(cstar k)) ^ q
    have hX_pos : 0 < X := Finset.sum_pos
      (fun k _ ↦ Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (hm_pos k)) _) Finset.univ_nonempty
    have hY_nn : 0 ≤ Y := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hsub1 : ∑ k : Fin K, (√(m k) + 2 * τ * √(cstar k)) ^ q ≤ X + Y := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ rpow_add_le_add_rpow_of_le_one
        (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) hq_pos hq_lt1.le
    have h1q_gt1 : 1 < 1 / q := (one_lt_div hq_pos).mpr hq_lt1
    have h1q_sub_le1 : 1 / q - 1 ≤ 1 := by
      have : 1 / q ≤ 3 / 2 := (div_le_iff₀ hq_pos).mpr (by linarith); linarith
    have hconv := (Real.rpow_le_rpow (by positivity) hsub1 (by positivity)).trans
      (rpow_add_le_add_mul_rpow_of_one_lt hX_pos.le hY_nn h1q_gt1)
    have hsub2 := rpow_add_le_add_rpow_of_le_one hX_pos.le hY_nn (sub_pos.mpr h1q_gt1) h1q_sub_le1
    have hX2 : X ^ (1 / q - 1) = (√(optimalAllocObj p σ c)) ^ (1 - q) := by
      rw [← hX_eq, ← Real.rpow_mul hX_pos.le]; congr 1; field_simp [hq_pos.ne']
    have hY1 : Y ^ (1 / q - 1) * Y = 2 * τ * cnorm := by
      nth_rw 2 [← Real.rpow_one Y]
      rw [← Real.rpow_add' hY_nn (by positivity), show (1 / q - 1) + 1 = 1 / q by ring]
      dsimp only [Y]; rw [hY_eq, ← Real.mul_rpow (by positivity) hcnorm_nn,
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    have hY2 : Y = 2 ^ q * cnorm ^ q * τ ^ q := by
      dsimp only [Y]; rw [hY_eq, Real.mul_rpow zero_le_two hτ]; ring
    have hstep := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsub2 (by positivity : 0 ≤ 1 / q)) hY_nn
    have hcomb : (1 / q) * (X ^ (1 / q - 1) + Y ^ (1 / q - 1)) * Y = (2 * cnorm / q) * τ +
        ((√(optimalAllocObj p σ c)) ^ (1 - q) * 2 ^ q * cnorm ^ q / q) * τ ^ q := by
      rw [mul_add, add_mul, mul_assoc (1 / q) (Y ^ (1 / q - 1)) Y, hY1, hX2, hY2]; ring
    calc (∑ k : Fin K, (√(m k) + 2 * τ * √(cstar k)) ^ q) ^ (1 / q)
        ≤ X ^ (1 / q) + (1 / q) * (X + Y) ^ (1 / q - 1) * Y := hconv
      _ ≤ √(optimalAllocObj p σ c) + (1 / q) * (X ^ (1 / q - 1) + Y ^ (1 / q - 1)) * Y := by
          rw [show X ^ (1 / q) = √(optimalAllocObj p σ c) from hX_eq]; exact add_le_add le_rfl hstep
      _ = _ := by
          rw [hcomb, estIvweConst1_def, estIvweConst2_def]; simp only [hp2, ↓reduceIte]; ring

private lemma norm_mhat_mul_sqrt_Shat {K J : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {σ_bar : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    (hσ_bar : ∀ k j, 0 < σ_bar k j) (hc : ∀ j, 0 < c j) :
    let α := allocExp p; let mhat := minCostVar σ_bar c; let Shat := ∑ k : Fin K, (mhat k) ^ α
    √Shat * ‖WithLp.toLp p (fun k : Fin K ↦ (mhat k) ^ ((1 - α) / 2))‖ = Shat ^ (1 / (2 * α)) := by
  intro α mhat Shat; have hmhat_pos := minCostVar_pos hσ_bar hc
  have hShat_pos : 0 < Shat :=
    Finset.sum_pos (fun k _ ↦ Real.rpow_pos_of_pos (hmhat_pos k) α) Finset.univ_nonempty
  rcases eq_or_ne p ⊤ with rfl | hp
  · have hα1 : α = 1 := by simp [α]
    rw [show (fun k : Fin K ↦ (mhat k) ^ ((1 - α) / 2)) = fun _ ↦ 1 from
        funext fun _ ↦ by simp [hα1], PiLp.norm_eq_ciSup,
      show (⨆ _ : Fin K, ‖(1 : ℝ)‖) = 1 by simp, mul_one, Real.sqrt_eq_rpow, hα1]; norm_num
  · have hr_pos : 0 < p.toReal :=
      zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p))
    have hα_eq : α = p.toReal / (p.toReal + 2) := allocExp_of_ne_top hp
    rw [PiLp.norm_eq_sum hr_pos, show (∑ k : Fin K, ‖(mhat k) ^ ((1 - α) / 2)‖ ^ p.toReal) = Shat by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hmhat_pos k).le _),
          ← Real.rpow_mul (hmhat_pos k).le]
        congr 1; rw [hα_eq]; field_simp [(by positivity : p.toReal + 2 ≠ 0)]; ring,
      Real.sqrt_eq_rpow, ← Real.rpow_add hShat_pos, show (1 / 2 : ℝ) + 1 / p.toReal = 1 / (2 * α) by
        rw [hα_eq]; field_simp [hr_pos.ne', (by positivity : p.toReal + 2 ≠ 0)]]

private lemma norm_mhat_one_sub_allocExp_le {K J : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {σ_bar : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    (hσ_bar : ∀ k j, 0 < σ_bar k j) (hc : ∀ j, 0 < c j) :
    let α := allocExp p; let mhat := minCostVar σ_bar c; let Shat := ∑ k : Fin K, (mhat k) ^ α
    Shat * ‖WithLp.toLp p (fun k : Fin K ↦ (mhat k) ^ (1 - α))‖ ≤ (Shat ^ (1 / (2 * α))) ^ 2 := by
  intro α mhat Shat; have hmhat_pos := minCostVar_pos hσ_bar hc
  have hShat_pos : 0 < Shat :=
    Finset.sum_pos (fun k _ ↦ Real.rpow_pos_of_pos (hmhat_pos k) α) Finset.univ_nonempty
  rcases eq_or_ne p ⊤ with rfl | hp
  · have hα1 : α = 1 := by simp [α]
    rw [show (fun k : Fin K ↦ (mhat k) ^ (1 - α)) = fun _ ↦ 1 from
        funext fun _ ↦ by simp [hα1], PiLp.norm_eq_ciSup,
      show (⨆ _ : Fin K, ‖(1 : ℝ)‖) = 1 by simp, mul_one, hα1, mul_one,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hShat_pos.le]; norm_num
  · have hr_pos : 0 < p.toReal :=
      zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p))
    have hα_eq : α = p.toReal / (p.toReal + 2) := allocExp_of_ne_top hp
    have hsum_sq : ∑ k : Fin K, ‖(mhat k) ^ (1 - α)‖ ^ p.toReal ≤ Shat ^ 2 := by
      have hterm : ∀ k, ‖(mhat k) ^ (1 - α)‖ ^ p.toReal = ((mhat k) ^ α) ^ 2 := fun k ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hmhat_pos k).le _),
          ← Real.rpow_mul (hmhat_pos k).le, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (hmhat_pos k).le]
        congr 1; rw [hα_eq]; field_simp [(by positivity : p.toReal + 2 ≠ 0)]; ring
      simp_rw [hterm, sq]
      exact (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun k' _ ↦
        Real.rpow_nonneg (hmhat_pos k').le _) (Finset.mem_univ k))
        (Real.rpow_nonneg (hmhat_pos k).le _)).trans_eq (Finset.sum_mul _ _ _).symm
    rw [PiLp.norm_eq_sum hr_pos]
    have h1 := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_sq
      (by positivity : 0 ≤ 1 / p.toReal)
    have h2 : Shat * (Shat ^ 2) ^ (1 / p.toReal) = (Shat ^ (1 / (2 * α))) ^ 2 := by
      nth_rw 1 [← Real.rpow_one Shat]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hShat_pos.le, ← Real.rpow_add hShat_pos,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul hShat_pos.le]
      congr 1; rw [hα_eq]; field_simp [hr_pos.ne', (by positivity : p.toReal + 2 ≠ 0)]; ring
    exact (mul_le_mul_of_nonneg_left h1 hShat_pos.le).trans_eq h2

/-- **Deterministic Error-Norm Algebra for Est-IVWE (`902Proof-Unknown.tex:58-118`)**:
given the Phase-I sandwich `σ ≤ σ_bar ≤ σ + 2 * τ`, `τ ≤ σ_bar`, and rounding slack
`η ∈ [0, 1 / 2]` for `N₂ = phaseTwoPulls p c B' σ_bar`, bounds both the `PiLp` variance-error
vector `(a)` and the `PiLp` Bernstein-error vector `(b)` for every `p ∈ [1, ∞]`. -/
theorem estIvwe_error_algebra {K J : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {σ σ_bar : Fin K → Fin J → ℝ} {c : Fin J → ℝ} {B B' η τ : ℝ}
    (hB : 0 < B) (hB' : 0 < B') (hB'_le : B' ≤ B) (hB_half : B - B' ≤ B / 2)
    (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j) (hτ : 0 < τ)
    (hτ_le : ∀ k j, τ ≤ σ_bar k j)
    (hsand : ∀ k j, σ k j ≤ σ_bar k j ∧ σ_bar k j ≤ σ k j + 2 * τ)
    (hη : η ∈ Icc (0 : ℝ) (1 / 2))
    (hfloor : ∀ k : Fin K,
      (1 - η) * (B' * oracleAlloc p σ_bar c k (optimalJudge σ_bar c k) /
          c (optimalJudge σ_bar c k)) ≤
        (phaseTwoPulls p c B' σ_bar k (optimalJudge σ_bar c k) : ℝ)) :
    let N₂ := phaseTwoPulls p c B' σ_bar
    let jhat := optimalJudge σ_bar c
    let q := 2 * allocExp p
    ‖WithLp.toLp p (fun k : Fin K ↦ σ k (jhat k) / √(N₂ k (jhat k) : ℝ))‖ ≤
        (1 + η) * (1 + (B - B') / B) / √B * (√(optimalAllocObj p σ c) +
          estIvweConst1 p σ c * τ + estIvweConst2 p σ c * τ ^ q) ∧
      ‖WithLp.toLp p (fun k : Fin K ↦ (N₂ k (jhat k) : ℝ)⁻¹)‖ ≤
        6 / B' * (optimalAllocObj p σ c * τ ^ (-2 : ℝ) + (estIvweConst1 p σ c) ^ 2 +
          (estIvweConst2 p σ c) ^ 2 * τ ^ (2 * q - 2)) := by
  intro N₂ jhat q; let α := allocExp p; let mhat := minCostVar σ_bar c
  have hσ_bar_pos : ∀ k j, 0 < σ_bar k j := fun k j ↦ (hσ k j).trans_le (hsand k j).1
  have hmhat_pos : ∀ k, 0 < mhat k := minCostVar_pos hσ_bar_pos hc
  let Shat := ∑ k : Fin K, (mhat k) ^ α
  have hShat_pos : 0 < Shat :=
    Finset.sum_pos (fun k _ ↦ Real.rpow_pos_of_pos (hmhat_pos k) α) Finset.univ_nonempty
  have h1η : 0 < 1 - η := by linarith [hη.2]
  have h1η_nn : 0 ≤ 1 + η := by linarith [hη.1]
  have hShat_bound := empirical_Shat_rpow_le (p := p) hσ hc hτ.le hsand
  have hB'_inv : 1 / √B' ≤ (1 + (B - B') / B) / √B := by
    have h2 := rpow_neg_half_one_sub_le (x := (B - B') / B)
      ⟨div_nonneg (by linarith) hB.le, (div_le_iff₀ hB).mpr (by linarith)⟩
    rw [show 1 - (B - B') / B = B' / B by field_simp [hB.ne']; ring, Real.div_rpow hB'.le hB.le,
      Real.rpow_neg hB'.le, Real.rpow_neg hB.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      show (√B')⁻¹ / (√B)⁻¹ = √B / √B' by
        field_simp [(Real.sqrt_pos.mpr hB').ne', (Real.sqrt_pos.mpr hB).ne'],
      div_le_iff₀ (Real.sqrt_pos.mpr hB')] at h2
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hB') (Real.sqrt_pos.mpr hB)]; linarith
  have hω_pos : ∀ k, 0 < oracleAlloc p σ_bar c k (jhat k) := fun k ↦ by
    simp only [oracleAlloc_apply, jhat, ↓reduceIte]
    exact div_pos (Real.rpow_pos_of_pos (hmhat_pos k) α) hShat_pos
  have h_alloc_div : ∀ k, oracleAlloc p σ_bar c k (jhat k) / c (jhat k) =
      (σ_bar k (jhat k)) ^ 2 * (mhat k) ^ (α - 1) / Shat := fun k ↦ by
    simp only [oracleAlloc_apply, jhat, ↓reduceIte]
    change mhat k ^ α / Shat / c (optimalJudge σ_bar c k) = _
    rw [Real.rpow_sub (hmhat_pos k), Real.rpow_one]
    have hdiv : mhat k / c (optimalJudge σ_bar c k) = (σ_bar k (optimalJudge σ_bar c k)) ^ 2 := by
      rw [show mhat k = c (optimalJudge σ_bar c k) * (σ_bar k (optimalJudge σ_bar c k)) ^ 2 from
        minCostVar_def σ_bar c k]; field_simp [(hc _).ne']
    rw [← hdiv]; field_simp [hShat_pos.ne', (hc _).ne', (hmhat_pos k).ne']
  have hpart1 : ‖WithLp.toLp p (fun k : Fin K ↦ σ k (jhat k) / √(N₂ k (jhat k) : ℝ))‖ ≤
      (1 + η) * (1 + (B - B') / B) / √B * (√(optimalAllocObj p σ c) +
        estIvweConst1 p σ c * τ + estIvweConst2 p σ c * τ ^ q) := by
    have hcoord : ∀ k, |σ k (jhat k) / √(N₂ k (jhat k) : ℝ)| ≤
        ((1 + η) / √B') * √Shat * (mhat k) ^ ((1 - α) / 2) := fun k ↦ by
      rw [abs_of_nonneg (div_nonneg (hσ k (jhat k)).le (Real.sqrt_nonneg _))]
      have hN_sqrt : √(1 - η) * √(B' * oracleAlloc p σ_bar c k (jhat k) / c (jhat k)) ≤
          √(N₂ k (jhat k) : ℝ) := by rw [← Real.sqrt_mul h1η.le]; exact Real.sqrt_le_sqrt (hfloor k)
      have h_ratio : σ_bar k (jhat k) / √(B' * oracleAlloc p σ_bar c k (jhat k) / c (jhat k)) =
          (1 / √B') * √Shat * (mhat k) ^ ((1 - α) / 2) := by
        rw [mul_div_assoc, h_alloc_div, show B' * ((σ_bar k (jhat k)) ^ 2 * (mhat k) ^ (α - 1) /
            Shat) = (B' / Shat) * (σ_bar k (jhat k)) ^ 2 * (mhat k) ^ (α - 1) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_div hB'.le,
          Real.sqrt_sq (hσ_bar_pos k (jhat k)).le]
        simp_rw [Real.sqrt_eq_rpow]
        rw [← Real.rpow_mul (hmhat_pos k).le, ← show ((mhat k) ^ ((α - 1) * (1 / 2)))⁻¹ =
          (mhat k) ^ ((1 - α) / 2) by rw [← Real.rpow_neg (hmhat_pos k).le]; congr 1; ring]
        field_simp [(Real.rpow_pos_of_pos hB' _).ne', (Real.rpow_pos_of_pos hShat_pos _).ne',
          (hσ_bar_pos k (jhat k)).ne', (Real.rpow_pos_of_pos (hmhat_pos k) _).ne']
      have hη_sqrt : (√(1 - η))⁻¹ ≤ 1 + η := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1η.le]; exact rpow_neg_half_one_sub_le hη
      calc σ k (jhat k) / √(N₂ k (jhat k) : ℝ)
          ≤ σ_bar k (jhat k) /
              (√(1 - η) * √(B' * oracleAlloc p σ_bar c k (jhat k) / c (jhat k))) :=
            div_le_div₀ (hσ_bar_pos k (jhat k)).le (hsand k (jhat k)).1 (mul_pos
              (Real.sqrt_pos.mpr h1η) (Real.sqrt_pos.mpr (div_pos (mul_pos hB' (hω_pos k))
                (hc (jhat k))))) hN_sqrt
        _ = (√(1 - η))⁻¹ * ((1 / √B') * √Shat * (mhat k) ^ ((1 - α) / 2)) := by
            rw [← h_ratio]; ring
        _ ≤ ((1 + η) / √B') * √Shat * (mhat k) ^ ((1 - α) / 2) :=
            (mul_le_mul_of_nonneg_right hη_sqrt (mul_nonneg (by positivity)
              (Real.rpow_nonneg (hmhat_pos k).le _))).trans_eq (by ring)
    have hfac_nn : 0 ≤ (1 + η) * (1 + (B - B') / B) / √B := by
      have : 0 ≤ 1 + (B - B') / B := add_nonneg zero_le_one (div_nonneg (by linarith) hB.le)
      positivity
    calc ‖WithLp.toLp p (fun k : Fin K ↦ σ k (jhat k) / √(N₂ k (jhat k) : ℝ))‖
        ≤ ‖WithLp.toLp p (fun k : Fin K ↦ (((1 + η) / √B') * √Shat) *
            (mhat k) ^ ((1 - α) / 2))‖ := piLp_norm_mono hcoord
      _ = ((1 + η) * (1 / √B')) * Shat ^ (1 / (2 * α)) := by
          rw [piLp_norm_const_mul (by positivity), mul_assoc, norm_mhat_mul_sqrt_Shat hσ_bar_pos hc]
          ring
      _ ≤ ((1 + η) * (1 + (B - B') / B) / √B) * Shat ^ (1 / (2 * α)) := by
          rw [show (1 + η) * (1 + (B - B') / B) / √B =
            (1 + η) * ((1 + (B - B') / B) / √B) by ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hB'_inv h1η_nn) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hShat_bound hfac_nn
  have hpart2 : ‖WithLp.toLp p (fun k : Fin K ↦ (N₂ k (jhat k) : ℝ)⁻¹)‖ ≤
      6 / B' * (optimalAllocObj p σ c * τ ^ (-2 : ℝ) + (estIvweConst1 p σ c) ^ 2 +
        (estIvweConst2 p σ c) ^ 2 * τ ^ (2 * q - 2)) := by
    have hcoord2 : ∀ k, |(N₂ k (jhat k) : ℝ)⁻¹| ≤
        (2 / (B' * τ ^ 2)) * (Shat * (mhat k) ^ (1 - α)) := fun k ↦ by
      rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      have h1 := inv_anti₀ (mul_pos h1η (div_pos (mul_pos hB' (hω_pos k)) (hc (jhat k)))) (hfloor k)
      have h_ratio2 : (B' * oracleAlloc p σ_bar c k (jhat k) / c (jhat k))⁻¹ =
          (B' * (σ_bar k (jhat k)) ^ 2)⁻¹ * (Shat * (mhat k) ^ (1 - α)) := by
        rw [mul_div_assoc, h_alloc_div, show 1 - α = -(α - 1) by ring,
          Real.rpow_neg (hmhat_pos k).le]
        field_simp [hB'.ne', (hσ_bar_pos k _).ne', hShat_pos.ne',
          (Real.rpow_pos_of_pos (hmhat_pos k) (α - 1)).ne']
      have hShat_nn := mul_nonneg hShat_pos.le (Real.rpow_nonneg (hmhat_pos k).le (1 - α))
      calc (N₂ k (jhat k) : ℝ)⁻¹
          ≤ (1 - η)⁻¹ * ((B' * (σ_bar k (jhat k)) ^ 2)⁻¹ * (Shat * (mhat k) ^ (1 - α))) := by
            rw [mul_inv, h_ratio2] at h1; exact h1
        _ ≤ 2 * ((B' * τ ^ 2)⁻¹ * (Shat * (mhat k) ^ (1 - α))) := mul_le_mul
            ((inv_le_iff_one_le_mul₀ h1η).mpr (by linarith [hη.2]))
            (mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos hB' (sq_pos_of_pos hτ))
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ.le (hτ_le k (jhat k)) 2) hB'.le))
              hShat_nn) (mul_nonneg (by positivity) hShat_nn) (by norm_num)
        _ = (2 / (B' * τ ^ 2)) * (Shat * (mhat k) ^ (1 - α)) := by ring
    let A1 := √(optimalAllocObj p σ c); let A2 := estIvweConst1 p σ c * τ
    let A3 := estIvweConst2 p σ c * τ ^ q
    have hopt_nn : 0 ≤ optimalAllocObj p σ c := by
      rw [optimalAllocObj_def]
      exact Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦
        Real.rpow_nonneg (minCostVar_nonneg (fun j ↦ (hc j).le) k) _) _
    have hsq_3 : (Shat ^ (1 / (2 * α))) ^ 2 ≤ 3 * (optimalAllocObj p σ c + A2 ^ 2 + A3 ^ 2) := by
      have h3 : (A1 + A2 + A3) ^ 2 ≤ 3 * (A1 ^ 2 + A2 ^ 2 + A3 ^ 2) := by
        nlinarith [sq_nonneg (A1 - A2), sq_nonneg (A2 - A3), sq_nonneg (A3 - A1)]
      exact (pow_le_pow_left₀ (by positivity) hShat_bound 2).trans
        (h3.trans_eq (by rw [show A1 ^ 2 = optimalAllocObj p σ c from Real.sq_sqrt hopt_nn]))
    have hτ2 : τ ^ (-2 : ℝ) * τ ^ 2 = 1 := by
      rw [← Real.rpow_natCast τ 2, ← Real.rpow_add hτ]; simp
    have hτq : τ ^ (-2 : ℝ) * (τ ^ q) ^ 2 = τ ^ (2 * q - 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hτ.le, ← Real.rpow_add hτ]; congr 1; ring
    have hcoeff : 2 / (B' * τ ^ 2) = 2 / B' * τ ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hτ.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hB'.ne', hτ.ne']
    calc ‖WithLp.toLp p (fun k : Fin K ↦ (N₂ k (jhat k) : ℝ)⁻¹)‖
        ≤ ‖WithLp.toLp p (fun k : Fin K ↦ ((2 / (B' * τ ^ 2)) * Shat) *
            (mhat k) ^ (1 - α))‖ := piLp_norm_mono fun k ↦ (hcoord2 k).trans_eq (by ring)
      _ ≤ (2 / (B' * τ ^ 2)) * (Shat ^ (1 / (2 * α))) ^ 2 := by
          rw [piLp_norm_const_mul (by positivity), mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (norm_mhat_one_sub_allocExp_le hσ_bar_pos hc) (by positivity)
      _ ≤ (2 / B' * τ ^ (-2 : ℝ)) * (3 * (optimalAllocObj p σ c + A2 ^ 2 + A3 ^ 2)) :=
          hcoeff ▸ mul_le_mul_of_nonneg_left hsq_3 (by positivity)
      _ = 6 / B' * (optimalAllocObj p σ c * τ ^ (-2 : ℝ) + (estIvweConst1 p σ c) ^ 2 *
            (τ ^ (-2 : ℝ) * τ ^ 2) + (estIvweConst2 p σ c) ^ 2 *
            (τ ^ (-2 : ℝ) * (τ ^ q) ^ 2)) := by
          dsimp only [A2, A3]; rw [mul_pow, mul_pow]; ring
      _ = _ := by rw [hτ2, mul_one, hτq]
  exact ⟨hpart1, hpart2⟩

end Papers.arxiv_2605_23362
