module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.ExponentialFamily.SingleParameter
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2603_27718.SemiparametricExpFamilyDefs
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Semiparametric Exponential-Family Conditioning, Cumulant Expansions, and KL Approximation

Formalizes Section 5 (`secExpFamilyReg`, `eqCondExp`, `eqCumExp`, `propReverse`, `eqLikApprox`)
and Appendix C (`inducedRepl20261115.tex:390-495, 964-1036`) of H. S. Battey and N. Reid,
*Induced replication and the assessment of models* (`arXiv:2603.27718v3`), under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

/-! ### Exact exponential-family conditioning factorization (`eqCondExp`) -/

/-- Conditional log-normalizer `κ̄(β; s) = log ∫ v, exp (v * β) * f₀ v s ∂μ_V` in `eqCondExp`. -/
noncomputable def expFamilyCondLogNorm {m : ℕ} (μ_V : Measure ℝ)
    (f₀ : ℝ → (Fin m → ℝ) → ℝ) (β : ℝ) (s : Fin m → ℝ) : ℝ :=
  Real.log (∫ v, Real.exp (v * β) * f₀ v s ∂μ_V)

theorem expFamilyCondLogNorm_def {m : ℕ} (μ_V : Measure ℝ) (f₀ : ℝ → (Fin m → ℝ) → ℝ) (β : ℝ) :
    expFamilyCondLogNorm μ_V f₀ β = fun s ↦ Real.log (∫ v, Real.exp (v * β) * f₀ v s ∂μ_V) := by
  rfl

@[simp] theorem expFamilyCondLogNorm_apply {m : ℕ} (μ_V : Measure ℝ)
    (f₀ : ℝ → (Fin m → ℝ) → ℝ) (β : ℝ) (s : Fin m → ℝ) :
    expFamilyCondLogNorm μ_V f₀ β s = Real.log (∫ v, Real.exp (v * β) * f₀ v s ∂μ_V) := by rfl

private lemma expFamilyCond_den_eq {m : ℕ} (μ_V : Measure ℝ) (c : (Fin m → ℝ) → ℝ → ℝ)
    (h₀ : ℝ → (Fin m → ℝ) → ℝ) (γ : Fin m → ℝ) (β : ℝ) (s : Fin m → ℝ) :
    (∫ w, c γ β * Real.exp (β * w + ∑ j : Fin m, γ j * s j) * h₀ w s ∂μ_V) =
      (c γ β * Real.exp (∑ j : Fin m, γ j * s j)) * ∫ w, Real.exp (w * β) * h₀ w s ∂μ_V := by
  rw [← integral_const_mul]
  exact integral_congr_ae <| ae_of_all _ fun w ↦ by dsimp only; rw [Real.exp_add]; ring

/-- Exact exponential-family conditioning factorization (`eqCondExp`): normalizing out `S` from
`c γ β * exp (β * v + ∑ j, γ j * s j) * h₀ v s` eliminates `γ` and yields
`exp (v * β - κ̄(β; s)) * f₀ v s` (`f₀ v s = h₀ v s / normS s`), integrating to `1` wrt `μ_V`. -/
theorem eqCondExp_condDensity {m : ℕ} {μ_V : Measure ℝ} {c : (Fin m → ℝ) → ℝ → ℝ}
    {h₀ f₀ : ℝ → (Fin m → ℝ) → ℝ} {normS : (Fin m → ℝ) → ℝ} {γ : Fin m → ℝ} {β : ℝ}
    {s : Fin m → ℝ} (hc : c γ β ≠ 0) (hnormS : 0 < normS s)
    (hf₀ : ∀ v, f₀ v s = h₀ v s / normS s) (hpos : 0 < ∫ w, Real.exp (w * β) * h₀ w s ∂μ_V) :
    (∀ v, (c γ β * Real.exp (β * v + ∑ j : Fin m, γ j * s j) * h₀ v s) /
        (∫ w, c γ β * Real.exp (β * w + ∑ j : Fin m, γ j * s j) * h₀ w s ∂μ_V) =
        Real.exp (v * β - expFamilyCondLogNorm μ_V f₀ β s) * f₀ v s) ∧
      (∫ v, Real.exp (v * β - expFamilyCondLogNorm μ_V f₀ β s) * f₀ v s ∂μ_V = 1) := by
  have hK : c γ β * Real.exp (∑ j : Fin m, γ j * s j) ≠ 0 := mul_ne_zero hc (Real.exp_ne_zero _)
  have hI₀ : ∫ w, Real.exp (w * β) * f₀ w s ∂μ_V =
      (normS s)⁻¹ * ∫ w, Real.exp (w * β) * h₀ w s ∂μ_V := by
    rw [show (fun w ↦ Real.exp (w * β) * f₀ w s) = fun w ↦ (normS s)⁻¹ *
      (Real.exp (w * β) * h₀ w s) from funext fun w ↦ by rw [hf₀ w]; ring, integral_const_mul]
  have hI₀_pos : 0 < ∫ w, Real.exp (w * β) * f₀ w s ∂μ_V := hI₀ ▸ mul_pos (inv_pos.mpr hnormS) hpos
  refine ⟨fun v ↦ ?_, ?_⟩
  · rw [show c γ β * Real.exp (β * v + ∑ j : Fin m, γ j * s j) * h₀ v s =
        (c γ β * Real.exp (∑ j : Fin m, γ j * s j)) * (Real.exp (v * β) * h₀ v s) by
      rw [Real.exp_add]; ring, expFamilyCond_den_eq, mul_div_mul_left _ _ hK,
      expFamilyCondLogNorm_apply, Real.exp_sub, Real.exp_log hI₀_pos, hI₀, hf₀ v]
    field_simp [hnormS.ne', hpos.ne']
  · rw [show (fun v ↦ Real.exp (v * β - expFamilyCondLogNorm μ_V f₀ β s) * f₀ v s) =
        fun v ↦ (∫ w, Real.exp (w * β) * f₀ w s ∂μ_V)⁻¹ * (Real.exp (v * β) * f₀ v s) from
      funext fun v ↦ by rw [expFamilyCondLogNorm_apply, Real.exp_sub, Real.exp_log hI₀_pos]; ring,
      integral_const_mul, inv_mul_cancel₀ hI₀_pos.ne']

/-- Product-measure Fubini disintegration of `eqCondExp` wrt `μ_V.prod μ_S`. -/
theorem eqCondExp_prod_integral {m : ℕ} {μ_V : Measure ℝ} {μ_S : Measure (Fin m → ℝ)}
    [SigmaFinite μ_V] [SigmaFinite μ_S] {c : (Fin m → ℝ) → ℝ → ℝ}
    {h₀ f₀ : ℝ → (Fin m → ℝ) → ℝ} {normS : (Fin m → ℝ) → ℝ} {γ : Fin m → ℝ} {β : ℝ}
    (hc : c γ β ≠ 0) (hnormS : ∀ s, 0 < normS s) (hf₀ : ∀ v s, f₀ v s = h₀ v s / normS s)
    (hposV : ∀ s, 0 < ∫ w, Real.exp (w * β) * h₀ w s ∂μ_V) {g : ℝ × (Fin m → ℝ) → ℝ}
    (hg : Integrable (fun p : ℝ × (Fin m → ℝ) ↦
      g p * (c γ β * Real.exp (β * p.1 + ∑ j : Fin m, γ j * p.2 j) * h₀ p.1 p.2))
      (μ_V.prod μ_S)) :
    ∫ p : ℝ × (Fin m → ℝ),
      g p * (c γ β * Real.exp (β * p.1 + ∑ j : Fin m, γ j * p.2 j) * h₀ p.1 p.2)
        ∂(μ_V.prod μ_S) =
      ∫ s, (∫ v, g (v, s) *
          (Real.exp (v * β - expFamilyCondLogNorm μ_V f₀ β s) * f₀ v s) ∂μ_V) *
        (∫ w, c γ β * Real.exp (β * w + ∑ j : Fin m, γ j * s j) * h₀ w s ∂μ_V) ∂μ_S := by
  rw [MeasureTheory.integral_prod_symm _ hg]
  refine integral_congr_ae <| ae_of_all _ fun s ↦ ?_
  have hcond := (eqCondExp_condDensity hc (hnormS s) (fun v ↦ hf₀ v s) (hposV s)).1
  have hden : (∫ w, c γ β * Real.exp (β * w + ∑ j : Fin m, γ j * s j) * h₀ w s ∂μ_V) ≠ 0 := by
    rw [expFamilyCond_den_eq]; exact mul_ne_zero (mul_ne_zero hc (Real.exp_ne_zero _)) (hposV s).ne'
  simp_rw [show ∀ v, g (v, s) * (c γ β * Real.exp (β * v + ∑ j : Fin m, γ j * s j) * h₀ v s) =
      (g (v, s) * (Real.exp (v * β - expFamilyCondLogNorm μ_V f₀ β s) * f₀ v s)) *
        (∫ w, c γ β * Real.exp (β * w + ∑ j : Fin m, γ j * s j) * h₀ w s ∂μ_V) from
    fun v ↦ by rw [← hcond v]; field_simp [hden], integral_mul_const]

/-- Exact sufficient-statistic factorization of `localConstJointPDF` (`eqLocalConstant`). -/
theorem localConstJointPDF_eq_exp_factorization {n m : ℕ} (ν : Measure ℝ) (a : ℝ → ℝ)
    (t : Fin n → ℝ) (block : Fin n → Fin m) (γ : Fin m → ℝ) (β : ℝ) (y : Fin n → ℝ) :
    localConstJointPDF ν a t block γ β y =
      Real.exp (-∑ i : Fin n, spefLogPartition ν a (localConstNatParam t block γ β i)) *
        Real.exp (β * (∑ i : Fin n, t i * y i) +
          ∑ j : Fin m, γ j * gaussBlockStatS (partBlock block j) y) *
        ∏ i : Fin n, a (y i) := by
  have hS : ∑ j : Fin m, γ j * gaussBlockStatS (partBlock block j) y =
      ∑ i : Fin n, γ (block i) * y i := by
    simp_rw [show ∀ j : Fin m, γ j * gaussBlockStatS (partBlock block j) y =
        ∑ i ∈ Finset.univ with block i = j, γ (block i) * y i from fun j ↦ by
      rw [gaussBlockStatS_apply, show partBlock block j = Finset.univ.filter (block · = j) by
        ext i; simp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]]
    exact Finset.sum_fiberwise Finset.univ block (fun i ↦ γ (block i) * y i)
  have hsplit (i : Fin n) :
      expFamilyPDFReal ν a spefStat (fun _ ↦ localConstNatParam t block γ β i) (y i) =
        (Real.exp (-spefLogPartition ν a (localConstNatParam t block γ β i)) *
          Real.exp (β * (t i * y i) + γ (block i) * y i)) * a (y i) := by
    simp only [expFamilyPDFReal_apply, Fin.sum_univ_one, spefStat_apply, localConstNatParam_apply,
      spefLogPartition_apply]; rw [mul_comm (a (y i))]; congr 1; rw [← Real.exp_add]; congr 1; ring
  rw [localConstJointPDF_apply, hS]; simp_rw [hsplit, Finset.prod_mul_distrib, ← Real.exp_sum]
  rw [← Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-! ### Analytic cumulant Taylor expansion (`eqCumExp`) and joint density ratio power series -/

/-- If `κ : ℝ → ℝ` admits a power series on `Metric.eball θ r`, then so does `iteratedDeriv k κ`.
-/
theorem hasFPowerSeriesOnBall_iteratedDeriv {κ : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    {θ : ℝ} {r : ℝ≥0∞} (hκ : HasFPowerSeriesOnBall κ p θ r) (k : ℕ) :
    ∃ p_k : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (iteratedDeriv k κ) p_k θ r := by
  induction k with
  | zero => exact ⟨p, by simpa using hκ⟩
  | succ k ih =>
      obtain ⟨p_k, hk⟩ := ih
      exact ⟨(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compFormalMultilinearSeries p_k.derivSeries,
        by simpa only [Function.comp_def, ContinuousLinearMap.apply_apply,
          fderiv_apply_one_eq_deriv, iteratedDeriv_succ] using
          (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp_hasFPowerSeriesOnBall hk.fderiv⟩

/-- Analytic Taylor expansion (`HasSum`) for `iteratedDeriv k κ (θ + δ)` from
`HasFPowerSeriesOnBall`. -/
theorem iteratedDeriv_add_hasSum_of_hasFPowerSeriesOnBall {κ : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {θ δ : ℝ} {r : ℝ≥0∞}
    (hκ : HasFPowerSeriesOnBall κ p θ r) (hδ : δ ∈ Metric.eball (0 : ℝ) r) (k : ℕ) :
    HasSum (fun t : ℕ ↦ (δ ^ t / (t.factorial : ℝ)) * iteratedDeriv (k + t) κ θ)
      (iteratedDeriv k κ (θ + δ)) := by
  obtain ⟨p_k, hk⟩ := hasFPowerSeriesOnBall_iteratedDeriv hκ k
  refine (hk.hasSum_iteratedFDeriv hδ).congr_fun fun t ↦ ?_
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const, Finset.card_fin,
    show iteratedDeriv t (iteratedDeriv k κ) θ = iteratedDeriv (k + t) κ θ by
      simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply, add_comm t k],
    smul_eq_mul, smul_eq_mul, div_eq_mul_inv]; ring

/-- Analytic Taylor expansion (`HasSum`) for `iteratedDeriv k κ (θ + δ)` from `AnalyticOnNhd`. -/
theorem iteratedDeriv_add_hasSum_of_analyticOnNhd {κ : ℝ → ℝ} {θ δ : ℝ} {r : ℝ≥0∞}
    (hr_pos : 0 < r) (hκ : AnalyticOnNhd ℝ κ (Metric.eball θ r))
    (hr_le : r ≤ (FormalMultilinearSeries.ofScalars ℝ
      (fun n ↦ iteratedDeriv n κ θ / (n.factorial : ℝ))).radius)
    (hδ : δ ∈ Metric.eball (0 : ℝ) r) (k : ℕ) :
    HasSum (fun t : ℕ ↦ (δ ^ t / (t.factorial : ℝ)) * iteratedDeriv (k + t) κ θ)
      (iteratedDeriv k κ (θ + δ)) :=
  iteratedDeriv_add_hasSum_of_hasFPowerSeriesOnBall
    (AnalyticOn.hasFPowerSeriesOnSubball hr_pos hκ.analyticOn hr_le) hδ k

/-- Cumulant Taylor difference identity (`eqCumExp`, `inducedRepl20261115.tex:435-437`). -/
theorem iteratedDeriv_sub_eq_tsum_of_hasFPowerSeriesOnBall {κ : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {θ δ : ℝ} {r : ℝ≥0∞}
    (hκ : HasFPowerSeriesOnBall κ p θ r) (hδ : δ ∈ Metric.eball (0 : ℝ) r) (k : ℕ) :
    iteratedDeriv k κ (θ + δ) - iteratedDeriv k κ θ =
      ∑' t : ℕ, (δ ^ (t + 1) / ((t + 1).factorial : ℝ)) * iteratedDeriv (k + (t + 1)) κ θ := by
  have hs := iteratedDeriv_add_hasSum_of_hasFPowerSeriesOnBall hκ hδ k
  have hts := hs.tsum_eq; rw [hs.summable.tsum_eq_zero_add] at hts
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
    add_zero] at hts; linarith

/-- Global power series expansion of `spefLogPartition volume gaussianLocCarrier` (`θ^2 / 2`). -/
theorem hasFPowerSeriesOnBall_spefLogPartition_gaussianLoc (θ : ℝ) :
    HasFPowerSeriesOnBall (spefLogPartition volume gaussianLocCarrier)
      (FormalMultilinearSeries.ofScalars ℝ
        (fun n ↦ if n = 0 then θ ^ 2 / 2 else if n = 1 then θ
          else if n = 2 then (2 : ℝ)⁻¹ else 0)) θ ⊤ := by
  let p := FormalMultilinearSeries.ofScalars ℝ
    (fun n ↦ if n = 0 then θ ^ 2 / 2 else if n = 1 then θ else if n = 2 then (2 : ℝ)⁻¹ else 0)
  have hrad : p.radius = ⊤ := ENNReal.eq_top_of_forall_nnreal_le fun _ ↦
    FormalMultilinearSeries.le_radius_of_tendsto p (l := 0) <|
      tendsto_atTop_of_eventually_const (i₀ := 3) fun n hn ↦ by
        have hp0 : p n = 0 := by
          ext; simp only [p, FormalMultilinearSeries.apply_eq_prod_smul_coeff,
            FormalMultilinearSeries.coeff_ofScalars]; split_ifs <;> simp_all
        rw [hp0, norm_zero, zero_mul]
  refine ⟨hrad ▸ le_rfl, by simp, fun {y} _ ↦ ?_⟩
  have hsum : HasSum (fun n ↦ p n (fun _ ↦ y)) (∑ n ∈ ({0, 1, 2} : Finset ℕ), p n (fun _ ↦ y)) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; simp [p, hn.1, hn.2.1,
        hn.2.2]
  rwa [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_singleton,
    show p 0 (fun _ ↦ y) + (p 1 (fun _ ↦ y) + p 2 (fun _ ↦ y)) =
        spefLogPartition volume gaussianLocCarrier (θ + y) by
      simp only [p, FormalMultilinearSeries.apply_eq_prod_smul_coeff,
        FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, spefLogPartition_gaussianLoc]
      norm_num; ring] at hsum

/-- Exact iterated derivatives of `spefLogPartition volume gaussianLocCarrier`. -/
theorem iteratedDeriv_spefLogPartition_gaussianLoc (k : ℕ) (θ : ℝ) :
    iteratedDeriv k (spefLogPartition volume gaussianLocCarrier) θ =
      if k = 0 then θ ^ 2 / 2 else if k = 1 then θ else if k = 2 then 1 else 0 := by
  rw [show spefLogPartition volume gaussianLocCarrier = fun t ↦ t ^ 2 / 2 from
    funext spefLogPartition_gaussianLoc]
  have hd1 : deriv (fun t : ℝ ↦ t ^ 2 / 2) = fun t ↦ t := funext fun t ↦
    ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring) |>.deriv
  have hd2 : deriv (fun t : ℝ ↦ t) = fun _ ↦ (1 : ℝ) := funext fun t ↦ (hasDerivAt_id t).deriv
  match k with
  | 0 => simp
  | 1 => simp
  | 2 => rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]; simp
  | m + 3 =>
    rw [show m + 3 = m + 1 + 1 + 1 from by omega, iteratedDeriv_succ', hd1, iteratedDeriv_succ',
      hd2, iteratedDeriv_succ', show deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ (0 : ℝ) from
        funext fun t ↦ (hasDerivAt_const t (1 : ℝ)).deriv, iteratedDeriv_fun_const_zero]; simp

/-- Instantiation of `eqCumExp` on `spefLogPartition volume gaussianLocCarrier`. -/
theorem eqCumExp_gaussianLoc (k : ℕ) (θ δ : ℝ) :
    iteratedDeriv k (spefLogPartition volume gaussianLocCarrier) (θ + δ) -
        iteratedDeriv k (spefLogPartition volume gaussianLocCarrier) θ =
      ∑' t : ℕ, (δ ^ (t + 1) / ((t + 1).factorial : ℝ)) *
        iteratedDeriv (k + (t + 1)) (spefLogPartition volume gaussianLocCarrier) θ :=
  iteratedDeriv_sub_eq_tsum_of_hasFPowerSeriesOnBall
    (hasFPowerSeriesOnBall_spefLogPartition_gaussianLoc θ) (by simp) k

/-- Joint density ratio power-series representation combining
`trueRegJointPDF_div_localConstJointPDF_eq` with `eqCumExp`. -/
theorem trueRegJointPDF_div_localConstJointPDF_eq_tsum {n m : ℕ} (ν : Measure ℝ) (a : ℝ → ℝ)
    (t x : Fin n → ℝ) (h : ℝ → ℝ) (block : Fin n → Fin m) (γ : Fin m → ℝ) (β : ℝ)
    {p : Fin n → FormalMultilinearSeries ℝ ℝ ℝ} {r : Fin n → ℝ≥0∞}
    (hκ : ∀ i, HasFPowerSeriesOnBall (spefLogPartition ν a) (p i)
      (localConstNatParam t block γ β i) (r i))
    (hδ : ∀ i, h (x i) - γ (block i) ∈ Metric.eball (0 : ℝ) (r i))
    {y : Fin n → ℝ} (ha : ∀ i, a (y i) ≠ 0) :
    trueRegJointPDF ν a t x h β y / localConstJointPDF ν a t block γ β y =
      Real.exp (∑ i : Fin n, (h (x i) - γ (block i)) * y i -
        ∑ i : Fin n, ∑' k : ℕ,
          ((h (x i) - γ (block i)) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
            iteratedDeriv (k + 1) (spefLogPartition ν a) (localConstNatParam t block γ β i)) := by
  rw [trueRegJointPDF_div_localConstJointPDF_eq ν a t x h block γ β ha, Finset.sum_sub_distrib]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hts := iteratedDeriv_sub_eq_tsum_of_hasFPowerSeriesOnBall (hκ i) (hδ i) 0
  simp only [iteratedDeriv_zero, zero_add] at hts
  rw [show semiparamRegNatParam t h x β i =
    localConstNatParam t block γ β i + (h (x i) - γ (block i)) by
      simp only [semiparamRegNatParam_apply, localConstNatParam_apply]; ring, hts]

/-! ### General canonical SPEF Proposition 5.2 (`propReverse_spef`, `eqLikApprox`) -/

/-- Tensorization of KL divergence over finite product probability measures. -/
theorem klDiv_pi_eq_sum {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ ν : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    InformationTheory.klDiv (Measure.pi μ) (Measure.pi ν) =
      ∑ i : ι, InformationTheory.klDiv (μ i) (ν i) := by
  rw [InformationTheory.klDiv_pi_eq_multiInfo_add_sum (Measure.pi μ) ν,
    InformationTheory.multiInfo_pi, zero_add]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [(measurePreserving_eval μ i).map_eq]

private lemma sq_le_two_div_sq_mul_exp_add_exp_neg {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    u ^ 2 ≤ (2 / δ ^ 2) * (Real.exp (δ * u) + Real.exp (-δ * u)) := by
  have h1 : 1 + (δ * |u|) + (δ * |u|) ^ 2 / 2 ≤ Real.exp (δ * |u|) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      Real.sum_le_exp_of_nonneg (mul_nonneg hδ.le (abs_nonneg u)) 3
  have h2 : Real.exp (δ * |u|) ≤ Real.exp (δ * u) + Real.exp (-δ * u) := by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-δ * u)]
    · rw [abs_of_nonpos hu, mul_neg, ← neg_mul]; linarith [Real.exp_pos (δ * u)]
  have := mul_nonneg hδ.le (abs_nonneg u)
  have h3 : δ ^ 2 * u ^ 2 / 2 ≤ Real.exp (δ * u) + Real.exp (-δ * u) :=
    calc δ ^ 2 * u ^ 2 / 2 = (δ * |u|) ^ 2 / 2 := by rw [mul_pow, sq_abs]
      _ ≤ Real.exp (δ * u) + Real.exp (-δ * u) := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hδ)]; nlinarith

private lemma integral_exp_mul_spefMeasure {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ u, 0 ≤ a u) {θ δ : ℝ} (hθ : θ ∈ spefNaturalDomain ν a)
    (hθδ : θ + δ ∈ spefNaturalDomain ν a) :
    Integrable (fun u : ℝ ↦ Real.exp (δ * u)) (spefMeasure ν a θ) ∧
      ∫ u : ℝ, Real.exp (δ * u) ∂(spefMeasure ν a θ) =
        Real.exp (spefLogPartition ν a (θ + δ) - spefLogPartition ν a θ) := by
  have hd {t} (ht : t ∈ spefNaturalDomain ν a) :=
    (mem_naturalParamDomain_iff _ _ _ _).mp ((mem_spefNaturalDomain_iff _ _ _).mp ht)
  refine ⟨?_, ?_⟩
  · rw [spefMeasure_apply, integrable_expFamilyMeasure_iff ha_meas ha_nn measurable_spefStat,
      show (fun u ↦ expFamilyPDFReal ν a spefStat (fun _ ↦ θ) u * Real.exp (δ * u)) =
        fun u ↦ (spefPartitionFn ν a θ)⁻¹ * expFamilyIntegrand a spefStat (fun _ ↦ θ + δ) u from
      funext fun u ↦ by
        rw [expFamilyPDFReal_eq_div ((mem_spefNaturalDomain_iff _ _ _).mp hθ) u,
          expFamilyIntegrand_apply, expFamilyIntegrand_apply]
        simp only [Fin.sum_univ_one, spefStat_apply, spefPartitionFn_apply]
        rw [div_eq_inv_mul, mul_assoc, mul_assoc (a u), ← Real.exp_add, ← add_mul]]
    exact (hd hθδ).1.const_mul _
  · rw [spefMeasure_apply, integral_expFamilyMeasure_eq_div ha_meas ha_nn measurable_spefStat
      ((mem_spefNaturalDomain_iff _ _ _).mp hθ),
      show (fun u ↦ expFamilyIntegrand a spefStat (fun _ ↦ θ) u * Real.exp (δ * u)) =
        expFamilyIntegrand a spefStat (fun _ ↦ θ + δ) from funext fun u ↦ by
        simp only [expFamilyIntegrand_apply, Fin.sum_univ_one, spefStat_apply]
        rw [mul_assoc, ← Real.exp_add, ← add_mul],
      ← partitionFn_apply, Real.exp_sub, spefLogPartition_apply, spefLogPartition_apply,
      logPartition_apply, logPartition_apply, Real.exp_log (hd hθδ).2, Real.exp_log (hd hθ).2,
      inv_mul_eq_div]

/-- Uniform upper bound on `spefVar ν a` over any compact interval `[A, B] ⊆ Θ`. -/
theorem spefVar_bddAbove_on_Icc {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ u, 0 ≤ a u) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) {A B : ℝ} (hAB : Icc A B ⊆ Θ) :
    ∃ M : ℝ, 0 < M ∧ ∀ θ ∈ Icc A B, spefVar ν a θ ≤ M := by
  rcases lt_or_ge B A with hBA | hAB_le
  · exact ⟨1, zero_lt_one, fun θ hθ ↦ absurd (hθ.1.trans hθ.2) hBA.not_ge⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := isCompact_Icc.exists_thickening_subset_open hΘ_open hAB
  set δ : ℝ := r / 2; have hδ : 0 < δ := half_pos hr_pos; have hδ_lt : δ < r := half_lt_self hr_pos
  have hIcc_δ : Icc (A - δ) (B + δ) ⊆ Θ := fun u hu ↦ hr_sub <| Metric.mem_thickening_iff.mpr <| by
    rcases lt_or_ge u A with huA | huA
    · exact ⟨A, left_mem_Icc.mpr hAB_le, by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr huA.le)]; linarith [hu.1]⟩
    · rcases le_or_gt u B with huB | huB
      · exact ⟨u, ⟨huA, huB⟩, by simpa using hr_pos⟩
      · exact ⟨B, right_mem_Icc.mpr hAB_le, by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr huB.le)]; linarith [hu.2]⟩
  have hcont : ContinuousOn (spefLogPartition ν a) (Icc (A - δ) (B + δ)) := fun t ht ↦
    (hasDerivAt_spefLogPartition ha_meas ha_nn hΘ_open hΘ_sub
      (hIcc_δ ht)).continuousAt.continuousWithinAt
  obtain ⟨tU, _, htU⟩ := isCompact_Icc.exists_isMaxOn ⟨A - δ, left_mem_Icc.mpr (by linarith)⟩ hcont
  obtain ⟨tL, _, htL⟩ := isCompact_Icc.exists_isMinOn ⟨A - δ, left_mem_Icc.mpr (by linarith)⟩ hcont
  set U := spefLogPartition ν a tU; set L := spefLogPartition ν a tL
  set M := (4 / δ ^ 2) * Real.exp (U - L)
  refine ⟨M, by positivity, fun θ hθ ↦ ?_⟩
  have hθm : θ ∈ Icc (A - δ) (B + δ) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hθp : θ + δ ∈ Icc (A - δ) (B + δ) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hθn : θ + (-δ) ∈ Icc (A - δ) (B + δ) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have _ := isProbabilityMeasure_spefMeasure ha_nn (hΘ_sub (hAB hθ))
  have hlift : {η : Fin 1 → ℝ | η 0 ∈ Θ} ⊆ naturalParamDomain ν a spefStat := fun η hη ↦ by
    rw [show η = fun _ ↦ η 0 from funext fun j ↦ congrArg η (Fin.eq_zero j)]
    exact (mem_spefNaturalDomain_iff _ _ _).mp (hΘ_sub hη)
  have hcov := expFamilyCovMatrix_eq_integral_mul_sub ha_meas ha_nn measurable_spefStat
    (hΘ_open.preimage (continuous_apply 0)) hlift (η := fun _ ↦ θ) (hAB hθ) 0 0
  have hint_sq : Integrable (fun u : ℝ ↦ u ^ 2) (spefMeasure ν a θ) := by
    simpa only [spefStat_apply, sq, spefMeasure_apply] using
      integrable_coord_mul_coord_expFamilyMeasure ha_meas ha_nn measurable_spefStat
        (hΘ_open.preimage (continuous_apply 0)) hlift (η := fun _ ↦ θ) (hAB hθ) 0 0
  have hp := integral_exp_mul_spefMeasure ha_meas ha_nn (hΘ_sub (hAB hθ)) (hΘ_sub (hIcc_δ hθp))
  have hm := integral_exp_mul_spefMeasure ha_meas ha_nn (hΘ_sub (hAB hθ)) (hΘ_sub (hIcc_δ hθn))
  calc spefVar ν a θ ≤ ∫ u : ℝ, u ^ 2 ∂(spefMeasure ν a θ) := by
        simp only [spefVar_apply, spefStat_apply, spefMeasure_apply] at hcov ⊢
        simp_rw [sq]
        linarith [hcov, mul_self_nonneg (expFamilyMeanParam ν a spefStat (fun _ ↦ θ) 0)]
    _ ≤ (2 / δ ^ 2) * (Real.exp (spefLogPartition ν a (θ + δ) - spefLogPartition ν a θ) +
          Real.exp (spefLogPartition ν a (θ + (-δ)) - spefLogPartition ν a θ)) := by
        rw [← hp.2, ← hm.2, ← integral_add hp.1 hm.1, ← integral_const_mul]
        exact integral_mono hint_sq ((hp.1.add hm.1).const_mul _)
          fun u ↦ sq_le_two_div_sq_mul_exp_add_exp_neg hδ u
    _ ≤ (2 / δ ^ 2) * (Real.exp (U - L) + Real.exp (U - L)) := by
        gcongr
        · exact htU hθp
        · exact htL hθm
        · exact htU hθn
        · exact htL hθm
    _ = M := by dsimp only [M]; ring

/-- Quadratic Taylor/MVT upper bound for canonical SPEF KL divergence. -/
theorem spefKLParam_le_half_mul_sq {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ u, 0 ≤ a u) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) {θ₁ θ₂ M : ℝ} (hIcc : uIcc θ₁ θ₂ ⊆ Θ)
    (hM : ∀ θ ∈ uIcc θ₁ θ₂, spefVar ν a θ ≤ M) :
    spefKLParam ν a θ₁ θ₂ ≤ (M / 2) * (θ₁ - θ₂) ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ M * t - spefMean ν a t
  let h : ℝ → ℝ := fun t ↦ (M / 2) * (t - θ₁) ^ 2 - spefKLParam ν a θ₁ t
  have hf_deriv : ∀ t ∈ uIcc θ₁ θ₂, HasDerivAt f (M - spefVar ν a t) t := fun t ht ↦
    (((hasDerivAt_id' t).const_mul M).fun_sub
      (hasDerivAt_spefMean ha_meas ha_nn hΘ_open hΘ_sub (hIcc ht))).congr_deriv (by ring)
  have hh_deriv : ∀ t ∈ uIcc θ₁ θ₂,
      HasDerivAt h (M * (t - θ₁) - (spefMean ν a t - spefMean ν a θ₁)) t := fun t ht ↦ by
    have hp : HasDerivAt (fun s ↦ (M / 2) * (s - θ₁) ^ 2) (M * (t - θ₁)) t :=
      ((((hasDerivAt_id' t).sub_const θ₁).fun_pow 2).const_mul (M / 2)).congr_deriv (by ring)
    have hl : HasDerivAt (fun s ↦ (θ₁ - s) * spefMean ν a θ₁ - spefLogPartition ν a θ₁)
        (-spefMean ν a θ₁) t :=
      ((((hasDerivAt_const t θ₁).fun_sub (hasDerivAt_id' t)).mul_const
        (spefMean ν a θ₁)).sub_const (spefLogPartition ν a θ₁)).congr_deriv (by ring)
    exact hp.fun_sub (((hl.fun_add (hasDerivAt_spefLogPartition ha_meas ha_nn hΘ_open hΘ_sub
      (hIcc ht))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp only [spefKLParam_apply])).congr_deriv (by ring))
  have hf_mono : MonotoneOn f (uIcc θ₁ θ₂) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [(hf_deriv t (interior_subset ht)).deriv]; exact sub_nonneg.mpr (hM t (interior_subset ht))
  have hh_c : ContinuousOn h (uIcc θ₁ θ₂) := fun t ht ↦
    (hh_deriv t ht).continuousAt.continuousWithinAt
  have hh_d : DifferentiableOn ℝ h (uIcc θ₁ θ₂) := fun t ht ↦
    (hh_deriv t ht).differentiableAt.differentiableWithinAt
  have hh_ge : 0 ≤ h θ₂ := by
    have hh₁ : h θ₁ = 0 := by simp [h]
    rw [← hh₁]
    rcases le_total θ₁ θ₂ with hle | hge
    · have hu := uIcc_of_le hle
      exact (monotoneOn_of_deriv_nonneg (convex_Icc θ₁ θ₂) (hu ▸ hh_c)
        ((hu ▸ hh_d).mono interior_subset) fun t ht ↦ by
          rw [interior_Icc] at ht; rw [(hh_deriv t (hu ▸ Ioo_subset_Icc_self ht)).deriv]
          have := hf_mono (hu ▸ left_mem_Icc.mpr hle) (hu ▸ Ioo_subset_Icc_self ht) ht.1.le
          dsimp only [f] at this; linarith) (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
    · have hu := uIcc_of_ge hge
      exact (antitoneOn_of_deriv_nonpos (convex_Icc θ₂ θ₁) (hu ▸ hh_c)
        ((hu ▸ hh_d).mono interior_subset) fun t ht ↦ by
          rw [interior_Icc] at ht; rw [(hh_deriv t (hu ▸ Ioo_subset_Icc_self ht)).deriv]
          have := hf_mono (hu ▸ Ioo_subset_Icc_self ht) (hu ▸ right_mem_Icc.mpr hge) ht.2.le
          dsimp only [f] at this; linarith) (left_mem_Icc.mpr hge) (right_mem_Icc.mpr hge) hge
  dsimp only [h] at hh_ge; linarith [show (θ₂ - θ₁) ^ 2 = (θ₁ - θ₂) ^ 2 by ring]

/-- Joint pushforward law of `(S_j, V_j)` on partition block `partBlock block j`. -/
noncomputable def blockStatJointLaw {n m : ℕ} (P : Measure (Fin n → ℝ)) (t : Fin n → ℝ)
    (block : Fin n → Fin m) (j : Fin m) : Measure (ℝ × ℝ) :=
  P.map (fun y ↦ (gaussBlockStatS (partBlock block j) y, gaussBlockStatV t (partBlock block j) y))

@[simp] theorem blockStatJointLaw_apply {n m : ℕ} (P : Measure (Fin n → ℝ)) (t : Fin n → ℝ)
    (block : Fin n → Fin m) (j : Fin m) :
    blockStatJointLaw P t block j = P.map (fun y ↦
      (gaussBlockStatS (partBlock block j) y, gaussBlockStatV t (partBlock block j) y)) := by rfl

private lemma measurable_subBlockStatPair {n : ℕ} (t : Fin n → ℝ) (I_j : Finset (Fin n)) :
    Measurable (fun z : I_j → ℝ ↦ (∑ i : I_j, z i, ∑ i : I_j, t i.1 * z i)) :=
  (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).prodMk
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i))

private lemma isProbabilityMeasure_blockStatJointLaw_pi {n m : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (t : Fin n → ℝ) (block : Fin n → Fin m) (j : Fin m) :
    IsProbabilityMeasure (blockStatJointLaw (Measure.pi μ) t block j) := by
  have hmS : Measurable (fun y ↦ gaussBlockStatS (partBlock block j) y) := by
    simp_rw [gaussBlockStatS_apply]
    exact Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hmV : Measurable (fun y ↦ gaussBlockStatV t (partBlock block j) y) := by
    simp_rw [gaussBlockStatV_apply]
    exact Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
  exact ⟨by rw [blockStatJointLaw_apply, Measure.map_apply (hmS.prodMk hmV) .univ,
    preimage_univ, measure_univ]⟩

private lemma map_blockStatPair_pi_eq {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (t : Fin n → ℝ) (I_j : Finset (Fin n)) :
    (Measure.pi μ).map (fun y ↦ (gaussBlockStatS I_j y, gaussBlockStatV t I_j y)) =
      (Measure.pi (fun i : I_j ↦ μ i.1)).map
        (fun z : I_j → ℝ ↦ (∑ i : I_j, z i, ∑ i : I_j, t i.1 * z i)) := by
  classical
  have hm_proj : Measurable (fun (y : Fin n → ℝ) (i : I_j) ↦ y i.1) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hproj : (Measure.pi μ).map (fun (y : Fin n → ℝ) (i : I_j) ↦ y i.1) =
      Measure.pi (fun i : I_j ↦ μ i.1) := by
    symm; refine Measure.pi_eq fun E hE ↦ ?_
    rw [Measure.map_apply hm_proj (MeasurableSet.univ_pi hE)]
    have hpre : (fun (y : Fin n → ℝ) (i : I_j) ↦ y i.1) ⁻¹' Set.univ.pi E =
        Set.univ.pi (fun k : Fin n ↦ if hk : k ∈ I_j then E ⟨k, hk⟩ else Set.univ) := by
      ext y; simp only [mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Subtype.forall]
      exact ⟨fun hy k ↦ by by_cases hk : k ∈ I_j <;> simp [hk, hy],
        fun hy k hk ↦ by simpa [hk] using hy k⟩
    rw [hpre, Measure.pi_pi, show ∏ k : Fin n, μ k (if hk : k ∈ I_j then E ⟨k, hk⟩ else Set.univ) =
        ∏ k ∈ I_j, μ k (if hk : k ∈ I_j then E ⟨k, hk⟩ else Set.univ) from
      (Finset.prod_subset (Finset.subset_univ I_j) fun k _ hk ↦ by simp [hk, measure_univ]).symm]
    exact Finset.prod_bij (fun k hk ↦ (⟨k, hk⟩ : I_j)) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun i _ ↦ ⟨i.1, i.2, Subtype.eta i i.2⟩)
      fun k hk ↦ by simp [hk]
  rw [← hproj, Measure.map_map (measurable_subBlockStatPair t I_j) hm_proj]; congr 1; ext y
  · simp only [Function.comp_apply, gaussBlockStatS_apply]; exact (Finset.sum_coe_sort I_j y).symm
  · simp only [Function.comp_apply, gaussBlockStatV_apply]
    exact (Finset.sum_coe_sort I_j fun i ↦ t i * y i).symm

private lemma avgCondKL_holder_rates {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ u, 0 ≤ a u) {Θ : Set ℝ} (hΘ_open : IsOpen Θ) (hΘ_sub : Θ ⊆ spefNaturalDomain ν a)
    {C α : ℝ≥0} (hα_le : (α : ℝ) ≤ 1) {m n : ℕ} (hm : 1 ≤ m) (t : Fin n → ℝ)
    (block : Fin n → Fin m) (θ₁ θ₂ : Fin n → ℝ) {M : ℝ} (hM_nn : 0 ≤ M)
    (hdom₁ : ∀ i, θ₁ i ∈ Θ) (hdom₂ : ∀ i, θ₂ i ∈ Θ)
    (hkl : ∀ i, spefKLParam ν a (θ₁ i) (θ₂ i) ≤ (M / 2) * (θ₁ i - θ₂ i) ^ 2)
    (hdiff : ∀ i, |θ₁ i - θ₂ i| ≤ (C : ℝ) * (m : ℝ) ^ (-(α : ℝ)))
    (hQ₁ : ∀ j : Fin m, IsFiniteMeasure
      (blockStatJointLaw (Measure.pi fun i ↦ spefMeasure ν a (θ₁ i)) t block j))
    (hQ₂ : ∀ j : Fin m, IsFiniteMeasure
      (blockStatJointLaw (Measure.pi fun i ↦ spefMeasure ν a (θ₂ i)) t block j)) :
    let Q₁ := fun j ↦ blockStatJointLaw (Measure.pi fun i ↦ spefMeasure ν a (θ₁ i)) t block j
    let Q₂ := fun j ↦ blockStatJointLaw (Measure.pi fun i ↦ spefMeasure ν a (θ₂ i)) t block j
    (m : ℝ)⁻¹ * ∑ j : Fin m, (∫⁻ s, InformationTheory.klDiv ((Q₁ j).condKernel s)
      ((Q₂ j).condKernel s) ∂(Q₁ j).fst).toReal ≤
      (M * (C : ℝ) ^ 2 / 2) * (m : ℝ) ^ (-(2 * (α : ℝ) + 1)) * n ∧
    (m : ℝ)⁻¹ * ∑ j : Fin m, (∫⁻ s, InformationTheory.klDiv ((Q₁ j).condKernel s)
      ((Q₂ j).condKernel s) ∂(Q₁ j).fst).toReal ≤
        (M * (C : ℝ) ^ 2 / 2) * (m : ℝ) ^ (-3 * (α : ℝ)) * n := by
  intro Q₁ Q₂
  have _ (i) : IsProbabilityMeasure (spefMeasure ν a (θ₁ i)) :=
    isProbabilityMeasure_spefMeasure ha_nn (hΘ_sub (hdom₁ i))
  have _ (i) : IsProbabilityMeasure (spefMeasure ν a (θ₂ i)) :=
    isProbabilityMeasure_spefMeasure ha_nn (hΘ_sub (hdom₂ i))
  let δ_err : ℝ := (C : ℝ) * (m : ℝ) ^ (-(α : ℝ))
  have hblock (j : Fin m) : (∫⁻ s, InformationTheory.klDiv ((Q₁ j).condKernel s)
      ((Q₂ j).condKernel s) ∂(Q₁ j).fst).toReal ≤
        ∑ _i ∈ partBlock block j, (M / 2) * δ_err ^ 2 := by
    let P₁ := Measure.pi (fun i : partBlock block j ↦ spefMeasure ν a (θ₁ i.1))
    let P₂ := Measure.pi (fun i : partBlock block j ↦ spefMeasure ν a (θ₂ i.1))
    have hdpi : InformationTheory.klDiv (Q₁ j) (Q₂ j) ≤ InformationTheory.klDiv P₁ P₂ := by
      have h := InformationTheory.klDiv_map_le (μ := P₁) (ν := P₂)
        (measurable_subBlockStatPair t (partBlock block j))
      rw [show Measure.map (fun z : partBlock block j → ℝ ↦
            (∑ i, z i, ∑ i, t i.1 * z i)) P₁ = Q₁ j from
          (map_blockStatPair_pi_eq (fun i ↦ spefMeasure ν a (θ₁ i)) t (partBlock block j)).symm,
        show Measure.map (fun z : partBlock block j → ℝ ↦
            (∑ i, z i, ∑ i, t i.1 * z i)) P₂ = Q₂ j from
          (map_blockStatPair_pi_eq (fun i ↦ spefMeasure ν a (θ₂ i)) t
            (partBlock block j)).symm] at h
      exact h
    have hnn (i : Fin n) := spefKLParam_nonneg ha_meas ha_nn hΘ_open hΘ_sub (hdom₁ i) (hdom₂ i)
    have hle : ∫⁻ s, InformationTheory.klDiv ((Q₁ j).condKernel s) ((Q₂ j).condKernel s)
        ∂(Q₁ j).fst ≤ ENNReal.ofReal (∑ i : partBlock block j, spefKLParam ν a (θ₁ i.1) (θ₂ i.1)) :=
      calc _ ≤ InformationTheory.klDiv (Q₁ j) (Q₂ j) := by
            rw [TauCeti.klDiv_eq_klDiv_fst_add_lintegral_condKernel]; exact le_add_self
        _ ≤ InformationTheory.klDiv P₁ P₂ := hdpi
        _ = _ := by
            rw [klDiv_pi_eq_sum, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnn i.1]
            exact Finset.sum_congr rfl fun i _ ↦
              klDiv_spefMeasure_eq ha_meas ha_nn hΘ_open hΘ_sub (hdom₁ i.1) (hdom₂ i.1)
    have hreal := (ENNReal.toReal_le_toReal
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle) ENNReal.ofReal_ne_top).mpr hle
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ hnn i.1),
      Finset.sum_coe_sort (partBlock block j) (fun i ↦ spefKLParam ν a (θ₁ i) (θ₂ i))] at hreal
    exact hreal.trans <| Finset.sum_le_sum fun i _ ↦ (hkl i).trans <| mul_le_mul_of_nonneg_left
      (sq_abs (θ₁ i - θ₂ i) ▸ pow_le_pow_left₀ (abs_nonneg _) (hdiff i) 2) (by positivity)
  have hfib : ∑ j : Fin m, ∑ _i ∈ partBlock block j, (M / 2) * δ_err ^ 2 =
      (n : ℝ) * ((M / 2) * δ_err ^ 2) := by
    simp_rw [show ∀ j : Fin m, ∑ _i ∈ partBlock block j, (M / 2) * δ_err ^ 2 =
        ∑ _i ∈ (Finset.univ : Finset (Fin n)) with block _i = j, (M / 2) * δ_err ^ 2 from
      fun j ↦ by rw [show partBlock block j = Finset.univ.filter (block · = j) by ext i; simp]]
    rw [Finset.sum_fiberwise Finset.univ block _, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpow : (m : ℝ)⁻¹ * (((m : ℝ) ^ (-(α : ℝ))) ^ 2) = (m : ℝ) ^ (-(2 * (α : ℝ) + 1)) := by
    rw [← Real.rpow_natCast ((m : ℝ) ^ (-(α : ℝ))) 2, ← Real.rpow_mul hm_pos.le,
      ← Real.rpow_neg_one, ← Real.rpow_add hm_pos]; congr 1; push_cast; ring
  have hbase : (m : ℝ)⁻¹ * ∑ j : Fin m, (∫⁻ s, InformationTheory.klDiv ((Q₁ j).condKernel s)
      ((Q₂ j).condKernel s) ∂(Q₁ j).fst).toReal ≤
      (M * (C : ℝ) ^ 2 / 2) * (m : ℝ) ^ (-(2 * (α : ℝ) + 1)) * n :=
    calc (m : ℝ)⁻¹ * ∑ j : Fin m, _ ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, ∑ _i ∈ partBlock block j,
            (M / 2) * δ_err ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hblock j) (by positivity)
      _ = (m : ℝ)⁻¹ * (M / 2 * δ_err ^ 2) * n := by rw [hfib]; ring
      _ = (M * (C : ℝ) ^ 2 / 2) * (m : ℝ) ^ (-(2 * (α : ℝ) + 1)) * n := by
          dsimp only [δ_err]; rw [mul_pow, ← hpow]; ring
  refine ⟨hbase, hbase.trans ?_⟩
  have hrpow_le : (m : ℝ) ^ (-(2 * (α : ℝ) + 1)) ≤ (m : ℝ) ^ (-3 * (α : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (by linarith)
  gcongr

private lemma holder_natParam_diff_le {C α : ℝ≥0} {h : ℝ → ℝ} (hh : HolderOnWith C α h (Icc 0 1))
    {m n : ℕ} (hm : 1 ≤ m) {t x : Fin n → ℝ} (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) (β : ℝ) (i : Fin n) :
    |semiparamRegNatParam t h x β i - localConstNatParam t (fun i ↦ eqSpacedBlock m hm (x i))
      (fun j ↦ h ((j : ℝ) / m)) β i| ≤ (C : ℝ) * (m : ℝ) ^ (-(α : ℝ)) := by
  rw [show semiparamRegNatParam t h x β i - localConstNatParam t
    (fun i ↦ eqSpacedBlock m hm (x i)) (fun j ↦ h ((j : ℝ) / m)) β i =
    h (x i) - h ((eqSpacedBlock m hm (x i) : ℝ) / m) by
    simp only [semiparamRegNatParam_apply, localConstNatParam_apply]; ring]
  exact holderApproxError_le hm hh (isEquallySpacedPartition_eqSpacedBlock hm hx) i

/-- **Proposition 5.2** (`propReverse`, `inducedRepl20261115.tex:462-468`) for general canonical
SPEF regression. -/
theorem propReverse_spef {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ u, 0 ≤ a u) {Θ : Set ℝ} (hΘ_open : IsOpen Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) {C α : ℝ≥0} {h : ℝ → ℝ}
    (hh : HolderOnWith C α h (Icc 0 1)) (hα : (α : ℝ) ∈ Ioc (0 : ℝ) 1)
    {ℬ : Set ℝ} (hℬ : IsCompact ℬ)
    (hΘ_mem : ∀ β ∈ ℬ, ∀ u ∈ Icc (0 : ℝ) 1, h u ∈ Θ ∧ β + h u ∈ Θ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {m n : ℕ} (hm : 1 ≤ m) {t x : Fin n → ℝ},
      IsBinaryTreatment t → (∀ i, x i ∈ Icc (0 : ℝ) 1) →
      ∀ β ∈ ℬ,
        let block := fun i ↦ eqSpacedBlock m hm (x i)
        let γ : Fin m → ℝ := fun j ↦ h ((j : ℝ) / m)
        let Qstar := fun j : Fin m ↦ blockStatJointLaw (trueRegJointMeasure ν a t x h β) t block j
        let Qapprox := fun j : Fin m ↦
          blockStatJointLaw (localConstJointMeasure ν a t block γ β) t block j
        ∀ [∀ j, IsFiniteMeasure (Qstar j)] [∀ j, IsFiniteMeasure (Qapprox j)],
          (m : ℝ)⁻¹ * ∑ j : Fin m,
            (∫⁻ s, InformationTheory.klDiv ((Qstar j).condKernel s) ((Qapprox j).condKernel s)
              ∂(Qstar j).fst).toReal ≤ K * (m : ℝ) ^ (-(2 * (α : ℝ) + 1)) * n ∧
          (m : ℝ)⁻¹ * ∑ j : Fin m,
            (∫⁻ s, InformationTheory.klDiv ((Qstar j).condKernel s) ((Qapprox j).condKernel s)
              ∂(Qstar j).fst).toReal ≤ K * (m : ℝ) ^ (-3 * (α : ℝ)) * n := by
  rcases ℬ.eq_empty_or_nonempty with rfl | hℬ_ne
  · exact ⟨0, le_rfl, fun hm t x ht hx β hβ ↦ False.elim (Set.notMem_empty β hβ)⟩
  have hh_cont : ContinuousOn h (Icc (0 : ℝ) 1) := hh.continuousOn hα.1
  let S₁ := (fun p : ℝ × ℝ ↦ p.1 + h p.2) '' (ℬ ×ˢ Icc (0 : ℝ) 1); let S₂ := h '' Icc (0 : ℝ) 1
  have hS_cpt : IsCompact (S₁ ∪ S₂) := ((hℬ.prod isCompact_Icc).image_of_continuousOn
    (continuousOn_fst.add (hh_cont.comp continuousOn_snd fun _ hp ↦ hp.2))).union
    (isCompact_Icc.image_of_continuousOn hh_cont)
  have hS_ne : (S₁ ∪ S₂).Nonempty := ⟨h 0, Or.inr ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩⟩
  have hS_sub : S₁ ∪ S₂ ⊆ Θ := by
    rintro z (⟨⟨β, u⟩, ⟨hβ, hu⟩, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact (hΘ_mem β hβ u hu).2
    · obtain ⟨β₀, hβ₀⟩ := hℬ_ne; exact (hΘ_mem β₀ hβ₀ u hu).1
  set A := sInf (S₁ ∪ S₂); set B := sSup (S₁ ∪ S₂)
  have hAB : Icc A B ⊆ Θ :=
    hΘ_conv.ordConnected.out (hS_sub (hS_cpt.sInf_mem hS_ne)) (hS_sub (hS_cpt.sSup_mem hS_ne))
  obtain ⟨M, hM_pos, hM⟩ := spefVar_bddAbove_on_Icc ha_meas ha_nn hΘ_open hΘ_sub hAB
  refine ⟨M * (C : ℝ) ^ 2 / 2, by positivity, ?_⟩
  intro m n hm t x ht hx β hβ block γ Qstar Qapprox hQstar hQapprox
  rw [isBinaryTreatment_iff] at ht
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmem_Icc : ∀ z ∈ S₁ ∪ S₂, z ∈ Icc A B := fun z hz ↦
    ⟨csInf_le hS_cpt.bddBelow hz, le_csSup hS_cpt.bddAbove hz⟩
  have hIcc₁ (i : Fin n) : semiparamRegNatParam t h x β i ∈ Icc A B := by
    rcases ht i with hti | hti
    · exact hmem_Icc _ (Or.inr ⟨x i, hx i, by simp [semiparamRegNatParam_apply, hti]⟩)
    · exact hmem_Icc _ (Or.inl ⟨(β, x i), ⟨hβ, hx i⟩, by simp [semiparamRegNatParam_apply, hti]⟩)
  have hIcc₂ (i : Fin n) : localConstNatParam t block γ β i ∈ Icc A B := by
    have hj : ((block i : ℝ) / m) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hm_pos.le,
        (div_le_one hm_pos).mpr (by exact_mod_cast (block i).isLt.le)⟩
    rcases ht i with hti | hti
    · exact hmem_Icc _ (Or.inr ⟨_, hj, by simp [localConstNatParam_apply, hti, γ]⟩)
    · exact hmem_Icc _ (Or.inl ⟨(β, _), ⟨hβ, hj⟩, by simp [localConstNatParam_apply, hti, γ]⟩)
  have hres := avgCondKL_holder_rates ha_meas ha_nn hΘ_open hΘ_sub hα.2 hm t block
    (semiparamRegNatParam t h x β) (localConstNatParam t block γ β) hM_pos.le
    (fun i ↦ hAB (hIcc₁ i)) (fun i ↦ hAB (hIcc₂ i)) (fun i ↦
      spefKLParam_le_half_mul_sq ha_meas ha_nn hΘ_open hΘ_sub
        ((uIcc_subset_Icc (hIcc₁ i) (hIcc₂ i)).trans hAB)
        fun θ hθ ↦ hM θ (uIcc_subset_Icc (hIcc₁ i) (hIcc₂ i) hθ))
    (holder_natParam_diff_le hh hm hx β) (fun j ↦ by rw [← trueRegJointMeasure_def]; exact hQstar j)
    (fun j ↦ by rw [← localConstJointMeasure_def]; exact hQapprox j)
  dsimp only at hres; simp_rw [← trueRegJointMeasure_def, ← localConstJointMeasure_def] at hres
  exact hres

/-- Uniform supremum formulation (`eqLikApprox`, `inducedRepl20261115.tex:466`) over `ℬ`. -/
theorem eqLikApprox_spef {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ u, 0 ≤ a u) {Θ : Set ℝ} (hΘ_open : IsOpen Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) {C α : ℝ≥0} {h : ℝ → ℝ}
    (hh : HolderOnWith C α h (Icc 0 1)) (hα : (α : ℝ) ∈ Ioc (0 : ℝ) 1)
    {ℬ : Set ℝ} (hℬ : IsCompact ℬ)
    (hΘ_mem : ∀ β ∈ ℬ, ∀ u ∈ Icc (0 : ℝ) 1, h u ∈ Θ ∧ β + h u ∈ Θ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {m n : ℕ} (hm : 1 ≤ m) {t x : Fin n → ℝ},
      IsBinaryTreatment t → (∀ i, x i ∈ Icc (0 : ℝ) 1) →
      sSup {r : ℝ | ∃ (β : ℝ) (_ : β ∈ ℬ),
        let block := fun i ↦ eqSpacedBlock m hm (x i)
        let γ : Fin m → ℝ := fun j ↦ h ((j : ℝ) / m)
        let Qstar := fun j : Fin m ↦ blockStatJointLaw (trueRegJointMeasure ν a t x h β) t block j
        let Qapprox := fun j : Fin m ↦
          blockStatJointLaw (localConstJointMeasure ν a t block γ β) t block j
        ∃ (_ : ∀ j, IsFiniteMeasure (Qstar j)) (_ : ∀ j, IsFiniteMeasure (Qapprox j)),
          r = (m : ℝ)⁻¹ * ∑ j : Fin m,
            (∫⁻ s, InformationTheory.klDiv ((Qstar j).condKernel s) ((Qapprox j).condKernel s)
              ∂(Qstar j).fst).toReal} ≤ K * (m : ℝ) ^ (-3 * (α : ℝ)) * n := by
  obtain ⟨K, hK_nn, hK⟩ := propReverse_spef ha_meas ha_nn hΘ_open hΘ_conv hΘ_sub hh hα hℬ hΘ_mem
  refine ⟨K, hK_nn, fun {m n} hm {t x} ht hx ↦ Real.sSup_le ?_ (by positivity)⟩
  rintro r ⟨β, hβ, hQstar, hQapprox, rfl⟩; exact (hK hm ht hx β hβ).2

private lemma gaussianLoc_carrier_hyp :
    Measurable gaussianLocCarrier ∧ (∀ u, 0 ≤ gaussianLocCarrier u) ∧
      Set.univ ⊆ spefNaturalDomain volume gaussianLocCarrier :=
  ⟨measurable_const.mul (Real.continuous_exp.measurable.comp (by fun_prop)),
    fun u ↦ by rw [gaussianLocCarrier_apply]; positivity, by rw [spefNaturalDomain_gaussianLoc]⟩

/-- Explicit-constant specialization of `Proposition 5.2` to `gaussianLocCarrier` (`K = C^2/2`).
-/
theorem propReverse_gaussianLoc {C α : ℝ≥0} {h : ℝ → ℝ} (hh : HolderOnWith C α h (Icc 0 1))
    (hα_le : (α : ℝ) ≤ 1) {m n : ℕ} (hm : 1 ≤ m) {t x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) (β : ℝ) :
    let block := fun i ↦ eqSpacedBlock m hm (x i)
    let γ : Fin m → ℝ := fun j ↦ h ((j : ℝ) / m)
    let Qstar := fun j : Fin m ↦
      blockStatJointLaw (trueRegJointMeasure volume gaussianLocCarrier t x h β) t block j
    let Qapprox := fun j : Fin m ↦
      blockStatJointLaw (localConstJointMeasure volume gaussianLocCarrier t block γ β) t block j
    ∀ [∀ j, IsFiniteMeasure (Qstar j)] [∀ j, IsFiniteMeasure (Qapprox j)],
      (m : ℝ)⁻¹ * ∑ j : Fin m,
        (∫⁻ s, InformationTheory.klDiv ((Qstar j).condKernel s) ((Qapprox j).condKernel s)
          ∂(Qstar j).fst).toReal ≤ ((C : ℝ) ^ 2 / 2) * (m : ℝ) ^ (-(2 * (α : ℝ) + 1)) * n ∧
      (m : ℝ)⁻¹ * ∑ j : Fin m,
        (∫⁻ s, InformationTheory.klDiv ((Qstar j).condKernel s) ((Qapprox j).condKernel s)
          ∂(Qstar j).fst).toReal ≤ ((C : ℝ) ^ 2 / 2) * (m : ℝ) ^ (-3 * (α : ℝ)) * n := by
  obtain ⟨ha_meas, ha_nn, hsub⟩ := gaussianLoc_carrier_hyp
  intro block γ Qstar Qapprox hQstar hQapprox
  have hres := avgCondKL_holder_rates ha_meas ha_nn isOpen_univ hsub hα_le hm t block
    (semiparamRegNatParam t h x β) (localConstNatParam t block γ β) zero_le_one
    (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _)
    (fun _ ↦ spefKLParam_le_half_mul_sq ha_meas ha_nn isOpen_univ hsub (subset_univ _)
      fun _ _ ↦ by rw [spefVar_gaussianLoc])
    (holder_natParam_diff_le hh hm hx β) (fun j ↦ by rw [← trueRegJointMeasure_def]; exact hQstar j)
    (fun j ↦ by rw [← localConstJointMeasure_def]; exact hQapprox j)
  dsimp only at hres; simp_rw [← trueRegJointMeasure_def, ← localConstJointMeasure_def] at hres
  rwa [one_mul] at hres

/-- Non-vacuity instantiation of `propReverse_spef` on `gaussianLocCarrier` (`m = 2`, `n = 4`). -/
theorem propReverse_spef_nonvacuity_gaussianLoc :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β ∈ Icc (-1 : ℝ) 1,
      let t : Fin 4 → ℝ := ![0, 1, 0, 1]
      let x : Fin 4 → ℝ := ![0, 1 / 4, 1 / 2, 3 / 4]
      let block := fun i ↦ eqSpacedBlock 2 (by norm_num) (x i)
      let γ : Fin 2 → ℝ := fun j ↦ (j : ℝ) / 2
      let Qstar := fun j : Fin 2 ↦
        blockStatJointLaw (trueRegJointMeasure volume gaussianLocCarrier t x id β) t block j
      let Qapprox := fun j : Fin 2 ↦
        blockStatJointLaw (localConstJointMeasure volume gaussianLocCarrier t block γ β) t block j
      (∀ j, IsProbabilityMeasure (Qstar j)) ∧ (∀ j, IsProbabilityMeasure (Qapprox j)) ∧
      ∀ [∀ j, IsFiniteMeasure (Qstar j)] [∀ j, IsFiniteMeasure (Qapprox j)],
        (2 : ℝ)⁻¹ * ∑ j : Fin 2,
          (∫⁻ s, InformationTheory.klDiv ((Qstar j).condKernel s) ((Qapprox j).condKernel s)
            ∂(Qstar j).fst).toReal ≤ K * (2 : ℝ) ^ (-(2 * (1 : ℝ) + 1)) * (4 : ℕ) ∧
        (2 : ℝ)⁻¹ * ∑ j : Fin 2,
          (∫⁻ s, InformationTheory.klDiv ((Qstar j).condKernel s) ((Qapprox j).condKernel s)
            ∂(Qstar j).fst).toReal ≤ K * (2 : ℝ) ^ (-3 * (1 : ℝ)) * (4 : ℕ) := by
  obtain ⟨ha_meas, ha_nn, hsub⟩ := gaussianLoc_carrier_hyp
  obtain ⟨K, hK_nn, hK⟩ := propReverse_spef ha_meas ha_nn isOpen_univ convex_univ hsub
    (fun u _ v _ ↦ by simp : HolderOnWith 1 1 id (Icc (0 : ℝ) 1))
    ⟨zero_lt_one, le_rfl⟩ isCompact_Icc (ℬ := Icc (-1 : ℝ) 1) (fun _ _ _ _ ↦ ⟨trivial, trivial⟩)
  refine ⟨K, hK_nn, fun β hβ ↦ ?_⟩
  have ht : IsBinaryTreatment (![0, 1, 0, 1] : Fin 4 → ℝ) := by
    rw [isBinaryTreatment_iff]; intro i; fin_cases i <;> simp
  have hx : ∀ i : Fin 4, (![0, 1 / 4, 1 / 2, 3 / 4] : Fin 4 → ℝ) i ∈ Icc (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> norm_num
  have _ (θ : ℝ) : IsProbabilityMeasure (spefMeasure volume gaussianLocCarrier θ) :=
    isProbabilityMeasure_spefMeasure ha_nn (hsub (Set.mem_univ _))
  exact ⟨fun j ↦ trueRegJointMeasure_def _ _ _ _ _ _ ▸
      isProbabilityMeasure_blockStatJointLaw_pi _ _ _ j,
    fun j ↦ localConstJointMeasure_def _ _ _ _ _ _ ▸
      isProbabilityMeasure_blockStatJointLaw_pi _ _ _ j,
    fun {hQstar hQapprox} ↦ @hK 2 4 (by norm_num) _ _ ht hx β hβ hQstar hQapprox⟩

end Papers.arxiv_2603_27718
