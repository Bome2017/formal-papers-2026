module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Fackeldey, Christof Schütte,
   "Closed-Loop Generative Selection: Convergence, Memory, and Noisy Oracles", arXiv:2607.22211,
   https://arxiv.org/abs/2607.22211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.MedianOfMeans
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Probability.Martingale.VonBahrEsseen
import PaperLib.Probability.RandomMatrix.SpectralConcentration
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Concentration.SubgaussianTail
import TauCeti.Probability.Moments.Bernstein
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.SampleMean

/-!
# Noisy-Oracle Replication, Heavy-Tailed Estimators, and Sign Tests

Section 7 (`\label{sec:noisy}`: `\label{sec:ctrl-noise}`) of
`arXiv:2607.22211` (*Closed-Loop Generative Selection*,
`paper-FINAL-for-SubmissionArxiv.tex`).

## Main declarations

- **Sub-Gaussian (`prop:rep`)**: `hoeffdingRadius`, `lcb`, `ucb`,
  `hasSubgaussianMGF_sampleMean_sub`, `measureReal_abs_sampleMean_sub_target_ge_le`,
  `prop_rep_threshold`, `prop_rep_threshold_decision`, `prop_rep_lcb_certify`,
  `prop_rep_ordering`, `prop_rep_ordering_union_and_lcb_ucb`, `prop_rep_lcb_gt_ucb_sound`,
  `exists_counterexample_prop_rep_pair_ordering`.
- **Heavy-tailed (`prop:heavy`)**: `blockSelect`, `truncatedSampleMean`, `prop_heavy_subgaussian`,
  `prop_heavy_finiteVariance_mom`, `prop_heavy_finiteVariance_totalQueries`,
  `prop_heavy_fractionalMoment_mom`, `prop_heavy_fractionalMoment_totalQueries`,
  `prop_heavy_fractionalMoment_bernstein`, `signExceedCount`, `prop_heavy_signTest`.

## Source correspondence & errata

- `\label{prop:rep}` (ll. 2167–2206): $r \ge 2\sigma^2\gamma^{-2}\ln(2/\delta)$ fails for ordering
  (`exists_counterexample_prop_rep_pair_ordering`, error $21700/1048576 > 3/200$); repaired
  bounds are $4\sigma^2\gamma^{-2}\ln(1/\delta)$, $8\sigma^2\gamma^{-2}\ln(4/\delta)$,
  $8\sigma^2\gamma^{-2}\ln(2/\delta)$ (`LCB ≥ T`), and
  $32\sigma^2\gamma^{-2}\ln(2/\delta)$ (`LCB > UCB`).
- `\label{prop:heavy}` (ll. 2337–2410): regimes (a)–(d); ll. 2352, 2380 write $b$ for block count
  (`K` in `medianOfMeans`, `b` = block size).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2607_22211

section PrivateHelpers

private lemma sampleMean_eq_finiteMean {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    sampleMean x = TauCeti.finiteMean ℝ x := by
  rw [sampleMean_apply, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul, div_eq_inv_mul]
private lemma exp_neg_le_half_of_log_le {x δ : ℝ} (hδ : 0 < δ) (hx : Real.log (2 / δ) ≤ x) :
    Real.exp (-x) ≤ δ / 2 := (Real.exp_le_exp.mpr (neg_le_neg hx)).trans_eq
  (by rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ), inv_div])
private lemma exp_neg_div_eight_le_half {K : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hK : 8 * Real.log (2 / δ) ≤ K) : Real.exp (-(K : ℝ) / 8) ≤ δ / 2 :=
  (show -(K : ℝ) / 8 = -((K : ℝ) / 8) by ring) ▸ exp_neg_le_half_of_log_le hδ (by linarith)
private lemma block_sampleMean_indep_and_meas {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {K b : ℕ} {X : Fin K → Fin b → Ω → ℝ}
    (hIndep : iIndepFun (fun p : Fin K × Fin b ↦ X p.1 p.2) P)
    (hMeas : ∀ j i, AEMeasurable (X j i) P) :
    iIndepFun (fun j ω ↦ sampleMean (fun i ↦ X j i ω)) P ∧
      ∀ j, AEMeasurable (fun ω ↦ sampleMean (fun i ↦ X j i ω)) P := by classical
  have hProb := hIndep.isProbabilityMeasure
  let S : Fin K → Finset (Fin K × Fin b) := fun j ↦
    Finset.univ.map ⟨(j, ·), fun _ _ h ↦ congrArg Prod.snd h⟩
  have hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (S j₁) (S j₂) := fun j₁ j₂ hne ↦ by
    dsimp only; rw [Finset.disjoint_left]; intro p hp₁ hp₂
    simp only [S, Finset.mem_map, Finset.mem_univ, true_and] at hp₁ hp₂
    obtain ⟨_, rfl⟩ := hp₁; obtain ⟨_, hi⟩ := hp₂; exact hne (congrArg Prod.fst hi).symm
  let g (j : Fin K) (u : (p : S j) → ℝ) : ℝ := sampleMean fun i : Fin b ↦
    u ⟨(j, i), Finset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hg_meas : ∀ j, Measurable (g j) := fun j ↦ by
    simpa only [g, sampleMean_apply, Fintype.card_fin] using
      (Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_pi_apply
          (⟨(j, i), Finset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩⟩ : S j)).div_const (b : ℝ)
  refine ⟨by simpa [g, Function.comp_def] using
    (hIndep.finsets_comp (fun p ↦ hMeas p.1 p.2) S hdisj).comp g hg_meas, fun j ↦ ?_⟩
  simpa only [sampleMean_apply, Fintype.card_fin] using
    (show AEMeasurable (fun ω ↦ ∑ i : Fin b, X j i ω) P by
      convert Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hMeas j i).div_const (b : ℝ)
private lemma iIndepFun_prod_sumElim {Ω₁ Ω₂ ι₁ ι₂ : Type*}
    {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {f : ι₁ → Ω₁ → ℝ} {g : ι₂ → Ω₂ → ℝ}
    (hf : iIndepFun f P₁) (hg : iIndepFun g P₂) :
    iIndepFun (Sum.elim (fun i (p : Ω₁ × Ω₂) ↦ f i p.1) (fun j (p : Ω₁ × Ω₂) ↦ g j p.2))
      (P₁.prod P₂) := by classical
  have hP₁ := hf.isProbabilityMeasure; have hP₂ := hg.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  let S₁ := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₂ := S.preimage Sum.inr Sum.inr_injective.injOn
  rw [show (⋂ k ∈ S, Sum.elim (fun i (p : Ω₁ × Ω₂) ↦ f i p.1)
      (fun j (p : Ω₁ × Ω₂) ↦ g j p.2) k ⁻¹' sets k) =
      (⋂ i ∈ S₁, f i ⁻¹' sets (Sum.inl i)) ×ˢ (⋂ j ∈ S₂, g j ⁻¹' sets (Sum.inr j)) by
      ext ⟨_, _⟩
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, S₁, S₂, Finset.mem_preimage]
      exact ⟨fun h ↦ ⟨fun i hi ↦ h (Sum.inl i) hi, fun j hj ↦ h (Sum.inr j) hj⟩,
        fun ⟨hA, hB⟩ k hk ↦ match k with | .inl i => hA i hk | .inr j => hB j hk⟩,
    Measure.prod_prod,
    hf.measure_inter_preimage_eq_mul S₁ (fun i hi ↦ hsets _ (Finset.mem_preimage.mp hi)),
    hg.measure_inter_preimage_eq_mul S₂ (fun j hj ↦ hsets _ (Finset.mem_preimage.mp hj)),
    show S = S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S₂.map ⟨Sum.inr, Sum.inr_injective⟩ by
      ext k; cases k <;> simp [S₁, S₂],
    Finset.prod_union (Finset.disjoint_left.2 fun k h₁ h₂ ↦ by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h₁ h₂
      obtain ⟨_, _, rfl⟩ := h₁; obtain ⟨_, _, hj⟩ := h₂; cases hj),
    Finset.prod_map, Finset.prod_map]
  simp only [Function.Embedding.coeFn_mk, Sum.elim_inl, Sum.elim_inr]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_
  · rw [show (fun p : Ω₁ × Ω₂ ↦ f i p.1) ⁻¹' sets (Sum.inl i) = (f i ⁻¹' sets (Sum.inl i)) ×ˢ univ
      by ext ⟨_, _⟩; simp, Measure.prod_prod, measure_univ, mul_one]
  · rw [show (fun p : Ω₁ × Ω₂ ↦ g i p.2) ⁻¹' sets (Sum.inr i) = univ ×ˢ (g i ⁻¹' sets (Sum.inr i))
      by ext ⟨_, _⟩; simp, Measure.prod_prod, measure_univ, one_mul]
private lemma integrable_of_integrable_abs_sub_rpow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} {μ α : ℝ} (hα : 0 < α)
    (hf : AEMeasurable f P) (hint : Integrable (fun ω ↦ |f ω - μ| ^ (1 + α)) P) :
    Integrable f P := by
  have hsub : Integrable (fun ω ↦ f ω - μ) P :=
    ((integrable_const (1 : ℝ)).add hint).mono' (hf.sub_const μ).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        simp only [Real.norm_eq_abs, Pi.add_apply]; by_cases h1 : |f ω - μ| ≤ 1
        · linarith [Real.rpow_nonneg (abs_nonneg (f ω - μ)) (1 + α)]
        · push Not at h1; linarith [(Real.rpow_one _).symm.trans_le
            (Real.rpow_le_rpow_of_exponent_le h1.le (by linarith : (1 : ℝ) ≤ 1 + α))])
  exact (show (fun ω ↦ (f ω - μ) + μ) = f by ext ω; ring) ▸ hsub.add (integrable_const μ)
private lemma integrable_abs_sum_rpow {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Y : ι → Ω → ℝ} {p : ℝ} (hp : 1 ≤ p) (hY_meas : ∀ i, AEMeasurable (Y i) P)
    (hY_int : ∀ i, Integrable (fun ω ↦ |Y i ω| ^ p) P) (t : Finset ι) :
    Integrable (fun ω ↦ |∑ i ∈ t, Y i ω| ^ p) P := by classical
  induction t using Finset.induction with
  | empty => exact (integrable_zero Ω ℝ P).congr (.of_forall fun _ ↦ by
      simp [Real.zero_rpow (by linarith : p ≠ 0)])
  | insert i s his ih =>
    have hs : AEMeasurable (fun ω ↦ ∑ k ∈ insert i s, Y k ω) P := by
      convert Finset.aemeasurable_fun_sum (insert i s) fun k _ ↦ hY_meas k
    refine ((hY_int i).add ih |>.const_mul ((2 : ℝ) ^ p)).mono'
      ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable.comp_aemeasurable
        hs).aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Finset.sum_insert his]
    have hmax : |Y i ω + ∑ k ∈ s, Y k ω| ≤ 2 * max |Y i ω| |∑ k ∈ s, Y k ω| := by
      linarith [abs_add_le (Y i ω) (∑ k ∈ s, Y k ω),
        le_max_left |Y i ω| |∑ k ∈ s, Y k ω|, le_max_right |Y i ω| |∑ k ∈ s, Y k ω|]
    refine (Real.rpow_le_rpow (abs_nonneg _) hmax (by linarith)).trans ?_
    rw [Real.mul_rpow zero_le_two (le_max_of_le_left (abs_nonneg _))]
    simp only [Pi.add_apply]; gcongr; rcases le_total |Y i ω| |∑ k ∈ s, Y k ω| with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg (Y i ω)) p]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg (∑ k ∈ s, Y k ω)) p]
private lemma pair_union_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {A B C : Set Ω} {δ₁ δ₂ : ℝ} (hsub : A ⊆ B ∪ C) (hB : P.real B ≤ δ₁)
    (hC : P.real C ≤ δ₂) : P.real A ≤ δ₁ + δ₂ :=
  (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add hB hC))

end PrivateHelpers

/-! ### Section 7.1: Sub-Gaussian replication (`prop:rep`) -/

section SubGaussianReplication

/-- **Hoeffding confidence radius** $c_r(\delta) = \sigma \sqrt{2 \ln(2/\delta) / r}$. -/
noncomputable def hoeffdingRadius (σ : ℝ) (r : ℕ) (δ : ℝ) : ℝ :=
  σ * Real.sqrt (2 * Real.log (2 / δ) / r)
/-- Unfolding lemma for `hoeffdingRadius`. -/
lemma hoeffdingRadius_def : hoeffdingRadius =
    fun (σ : ℝ) (r : ℕ) (δ : ℝ) ↦ σ * Real.sqrt (2 * Real.log (2 / δ) / r) := rfl
/-- Evaluation formula for `hoeffdingRadius`. -/
lemma hoeffdingRadius_apply (σ : ℝ) (r : ℕ) (δ : ℝ) :
    hoeffdingRadius σ r δ = σ * Real.sqrt (2 * Real.log (2 / δ) / r) := rfl
/-- Nonnegativity of `hoeffdingRadius` when `0 ≤ σ`. -/
lemma hoeffdingRadius_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (r : ℕ) (δ : ℝ) :
    0 ≤ hoeffdingRadius σ r δ := mul_nonneg hσ (Real.sqrt_nonneg _)
/-- Radius monotonicity: `2 * σ ^ 2 / c ^ 2 * Real.log (2 / δ) ≤ r` implies
`hoeffdingRadius σ r δ ≤ c`. -/
lemma hoeffdingRadius_le_of_bound {σ c δ : ℝ} {r : ℕ} (hσ : 0 < σ) (hc : 0 < c) (hr : 1 ≤ r)
    (hr_bound : 2 * σ ^ 2 / c ^ 2 * Real.log (2 / δ) ≤ r) : hoeffdingRadius σ r δ ≤ c := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  rw [hoeffdingRadius_apply, ← Real.sqrt_sq hσ.le,
    ← Real.sqrt_mul (sq_nonneg σ) (2 * Real.log (2 / δ) / (r : ℝ)), Real.sqrt_le_iff]
  refine ⟨hc.le, ?_⟩; rw [mul_div_assoc', div_le_iff₀ hr_pos]
  have hmul := mul_le_mul_of_nonneg_left hr_bound (sq_nonneg c)
  rw [show c ^ 2 * (2 * σ ^ 2 / c ^ 2 * Real.log (2 / δ)) =
    σ ^ 2 * (2 * Real.log (2 / δ)) by field_simp [(sq_pos_of_pos hc).ne']] at hmul; linarith

/-- **Empirical lower confidence bound** $\mathrm{LCB}_r(x) = \widehat{\varphi}_r(x) - c_r(\delta)$.
-/
noncomputable def lcb {r : ℕ} (σ δ : ℝ) (x : Fin r → ℝ) : ℝ :=
  sampleMean x - hoeffdingRadius σ r δ
/-- Unfolding lemma for `lcb`. -/
lemma lcb_def {r : ℕ} (σ δ : ℝ) :
    (lcb σ δ : (Fin r → ℝ) → ℝ) = fun x ↦ sampleMean x - hoeffdingRadius σ r δ := rfl
/-- Evaluation formula for `lcb`. -/
lemma lcb_apply {r : ℕ} (σ δ : ℝ) (x : Fin r → ℝ) :
    lcb σ δ x = sampleMean x - hoeffdingRadius σ r δ := rfl
/-- **Empirical upper confidence bound** $\mathrm{UCB}_r(x) = \widehat{\varphi}_r(x) + c_r(\delta)$.
-/
noncomputable def ucb {r : ℕ} (σ δ : ℝ) (x : Fin r → ℝ) : ℝ :=
  sampleMean x + hoeffdingRadius σ r δ
/-- Unfolding lemma for `ucb`. -/
lemma ucb_def {r : ℕ} (σ δ : ℝ) :
    (ucb σ δ : (Fin r → ℝ) → ℝ) = fun x ↦ sampleMean x + hoeffdingRadius σ r δ := rfl
/-- Evaluation formula for `ucb`. -/
lemma ucb_apply {r : ℕ} (σ δ : ℝ) (x : Fin r → ℝ) :
    ucb σ δ x = sampleMean x + hoeffdingRadius σ r δ := rfl
/-- Confidence interval width `ucb σ δ x - lcb σ δ x = 2 * hoeffdingRadius σ r δ`. -/
@[simp] lemma ucb_sub_lcb {r : ℕ} (σ δ : ℝ) (x : Fin r → ℝ) :
    ucb σ δ x - lcb σ δ x = 2 * hoeffdingRadius σ r δ := by rw [ucb_apply, lcb_apply]; ring
/-- Ordering `lcb σ δ x ≤ ucb σ δ x` when `0 ≤ σ`. -/
lemma lcb_le_ucb {r : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (δ : ℝ) (x : Fin r → ℝ) :
    lcb σ δ x ≤ ucb σ δ x := by rw [lcb_apply, ucb_apply]; linarith [hoeffdingRadius_nonneg hσ r δ]

/-- Sub-Gaussian variance-proxy reduction: `sampleMean (X · ω) - μ` is
`((r : ℝ≥0)⁻¹ * σSq)`-sub-Gaussian. -/
theorem hasSubgaussianMGF_sampleMean_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : ℕ} (hr : 1 ≤ r) {X : Fin r → Ω → ℝ} {μ : ℝ} {σSq : ℝ≥0}
    (hIndep : iIndepFun X P) (hSub : ∀ i, HasSubgaussianMGF (fun ω ↦ X i ω - μ) σSq P) :
    HasSubgaussianMGF (fun ω ↦ sampleMean (fun i ↦ X i ω) - μ) ((r : ℝ≥0)⁻¹ * σSq) P := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  let Z : Fin r → Ω → ℝ := fun i ω ↦ (r : ℝ)⁻¹ * (X i ω - μ)
  let c : ℝ≥0 := ⟨((r : ℝ)⁻¹) ^ 2, sq_nonneg _⟩ * σSq
  rw [← show (∑ _i : Fin r, c) = (r : ℝ≥0)⁻¹ * σSq by
      have hc_val : (c : ℝ) = ((r : ℝ)⁻¹) ^ 2 * (σSq : ℝ) := rfl
      rw [← NNReal.coe_inj, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, NNReal.coe_mul,
        NNReal.coe_natCast, hc_val, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast]
      field_simp [hr_pos.ne'],
    ← show (fun ω ↦ ∑ i : Fin r, Z i ω) = fun ω ↦ sampleMean (fun i ↦ X i ω) - μ by
      ext ω; simp only [Z, sampleMean_apply, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, div_eq_inv_mul]
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul, mul_comm]]
  exact HasSubgaussianMGF.sum_of_iIndepFun (hIndep.comp (fun _ (x : ℝ) ↦ (r : ℝ)⁻¹ * (x - μ))
    fun _ ↦ measurable_const.mul (measurable_id.sub measurable_const))
    fun i _ ↦ (hSub i).const_mul (r : ℝ)⁻¹

/-- Shifted-target two-sided sub-Gaussian concentration for `sampleMean` via
`TauCeti.Probability.measureReal_abs_sub_ge_le_of_hasSubgaussianMGF`. -/
theorem measureReal_abs_sampleMean_sub_target_ge_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : ℕ} (hr : 1 ≤ r) {X : Fin r → Ω → ℝ} {μ T ε σ : ℝ} {σSq : ℝ≥0}
    (hσ : 0 < σ) (hσSq : (σSq : ℝ) = σ ^ 2) (hIndep : iIndepFun X P)
    (hSub : ∀ i, HasSubgaussianMGF (fun ω ↦ X i ω - μ) σSq P) (hμT : |μ - T| ≤ ε / 2) :
    P.real {ω | ε ≤ |sampleMean (fun i ↦ X i ω) - T|} ≤
      2 * Real.exp (-((r : ℝ) * (ε / 2) ^ 2) / (2 * σ ^ 2)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  refine (TauCeti.Probability.measureReal_abs_sub_ge_le_of_hasSubgaussianMGF
    (hasSubgaussianMGF_sampleMean_sub hr hIndep hSub) hμT).trans_eq ?_
  congr 2; rw [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, hσSq]
  field_simp [hr_pos.ne', hσ.ne']

private lemma log_le_of_sampleMean_bound_pos {σ c δ : ℝ} {r : ℕ} (hσ : 0 < σ) (hc : 0 < c)
    (hr_bound : 2 * σ ^ 2 / c ^ 2 * Real.log (2 / δ) ≤ r) :
    Real.log (2 / δ) ≤ (r : ℝ) * c ^ 2 / (2 * σ ^ 2) := by
  rw [le_div_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hr_bound (by positivity : 0 ≤ c ^ 2)
  rw [show c ^ 2 * (2 * σ ^ 2 / c ^ 2 * Real.log (2 / δ)) =
    Real.log (2 / δ) * (2 * σ ^ 2) by field_simp [hc.ne']] at hmul; linarith

private lemma sampleMean_tail_le_half {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : ℕ} (hr : 1 ≤ r) {X : Fin r → Ω → ℝ} {μ σ c δ : ℝ} {σSq : ℝ≥0}
    (hσ : 0 < σ) (hσSq : (σSq : ℝ) = σ ^ 2) (hc : 0 ≤ c) (hδ₀ : 0 < δ)
    (hIndep : iIndepFun X P) (hSub : ∀ i, HasSubgaussianMGF (fun ω ↦ X i ω - μ) σSq P)
    (hlog : Real.log (2 / δ) ≤ (r : ℝ) * c ^ 2 / (2 * σ ^ 2)) :
    P.real {ω | c ≤ sampleMean (fun i ↦ X i ω) - μ} ≤ δ / 2 ∧
    P.real {ω | c ≤ -(sampleMean (fun i ↦ X i ω) - μ)} ≤ δ / 2 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hsubG := hasSubgaussianMGF_sampleMean_sub hr hIndep hSub
  have hexp : Real.exp (-c ^ 2 / (2 * (((r : ℝ≥0)⁻¹ * σSq : ℝ≥0) : ℝ))) ≤ δ / 2 := by
    rw [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, hσSq,
      show -c ^ 2 / (2 * ((r : ℝ)⁻¹ * σ ^ 2)) = -((r : ℝ) * c ^ 2 / (2 * σ ^ 2)) by
        field_simp [hr_pos.ne', hσ.ne']]
    exact exp_neg_le_half_of_log_le hδ₀ hlog
  exact ⟨(hsubG.measure_ge_le hc).trans hexp, (hsubG.neg.measure_ge_le hc).trans hexp⟩

private lemma log_le_hoeffdingRadius_exp {σ δ : ℝ} {r : ℕ} (hr : 1 ≤ r) (hσ : 0 < σ)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    Real.log (2 / δ) ≤ (r : ℝ) * (hoeffdingRadius σ r δ) ^ 2 / (2 * σ ^ 2) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [one_le_div hδ₀]; linarith)
  rw [hoeffdingRadius_apply, mul_pow,
    Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hlog_nn) hr_pos.le),
    show (r : ℝ) * (σ ^ 2 * (2 * Real.log (2 / δ) / (r : ℝ))) / (2 * σ ^ 2) =
      Real.log (2 / δ) by field_simp [hr_pos.ne', hσ.ne']]

/-- **Sub-Gaussian replication (`prop:rep`, two-sided)**: under
`2 * σ ^ 2 / γ ^ 2 * Real.log (2 / δ) ≤ r`, `P.real {ω | γ ≤ |sampleMean (X · ω) - μ|} ≤ δ`. -/
theorem prop_rep_threshold {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : ℕ} (hr : 1 ≤ r) {X : Fin r → Ω → ℝ} {μ σ γ δ : ℝ} {σSq : ℝ≥0}
    (hσ : 0 < σ) (hσSq : (σSq : ℝ) = σ ^ 2) (hγ : 0 < γ) (hδ₀ : 0 < δ)
    (hIndep : iIndepFun X P) (hSub : ∀ i, HasSubgaussianMGF (fun ω ↦ X i ω - μ) σSq P)
    (hr_bound : 2 * σ ^ 2 / γ ^ 2 * Real.log (2 / δ) ≤ r) :
    P.real {ω | γ ≤ |sampleMean (fun i ↦ X i ω) - μ|} ≤ δ := by
  have hProb := hIndep.isProbabilityMeasure; obtain ⟨hpos, hneg⟩ := sampleMean_tail_le_half hr hσ
    hσSq hγ.le hδ₀ hIndep hSub (log_le_of_sampleMean_bound_pos hσ hγ hr_bound)
  exact (pair_union_le (fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢; exact le_abs.mp hω) hpos hneg).trans_eq
    (add_halves δ)

/-- One-sided sub-Gaussian threshold certification (`prop:rep`): `T + γ ≤ μ` gives
`P.real {sampleMean < T} ≤ δ / 2` and `μ ≤ T - γ` gives `P.real {T ≤ sampleMean} ≤ δ / 2`. -/
theorem prop_rep_threshold_decision {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : ℕ} (hr : 1 ≤ r) {X : Fin r → Ω → ℝ} {μ T σ γ δ : ℝ} {σSq : ℝ≥0}
    (hσ : 0 < σ) (hσSq : (σSq : ℝ) = σ ^ 2) (hγ : 0 < γ) (hδ₀ : 0 < δ)
    (hIndep : iIndepFun X P) (hSub : ∀ i, HasSubgaussianMGF (fun ω ↦ X i ω - μ) σSq P)
    (hr_bound : 2 * σ ^ 2 / γ ^ 2 * Real.log (2 / δ) ≤ r) :
    (T + γ ≤ μ → P.real {ω | sampleMean (fun i ↦ X i ω) < T} ≤ δ / 2) ∧
    (μ ≤ T - γ → P.real {ω | T ≤ sampleMean (fun i ↦ X i ω)} ≤ δ / 2) := by
  have hProb := hIndep.isProbabilityMeasure; obtain ⟨hpos, hneg⟩ := sampleMean_tail_le_half hr hσ
    hσSq hγ.le hδ₀ hIndep hSub (log_le_of_sampleMean_bound_pos hσ hγ hr_bound)
  refine ⟨fun hμ ↦ (measureReal_mono fun ω hω ↦ ?_).trans hneg,
    fun hμ ↦ (measureReal_mono fun ω hω ↦ ?_).trans hpos⟩ <;>
    · simp only [Set.mem_ofPred_eq] at hω ⊢; linarith

/-- Soundness (`μ ≤ T`, any `r ≥ 1`) and completeness (`T + γ ≤ μ` and
`8 * σ ^ 2 / γ ^ 2 * Real.log (2 / δ) ≤ r`) of `T ≤ lcb σ δ (X · ω)`. -/
theorem prop_rep_lcb_certify {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : ℕ} (hr : 1 ≤ r) {X : Fin r → Ω → ℝ} {μ T σ γ δ : ℝ} {σSq : ℝ≥0}
    (hσ : 0 < σ) (hσSq : (σSq : ℝ) = σ ^ 2) (hγ : 0 < γ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hIndep : iIndepFun X P) (hSub : ∀ i, HasSubgaussianMGF (fun ω ↦ X i ω - μ) σSq P) :
    (μ ≤ T → P.real {ω | T ≤ lcb σ δ (fun i ↦ X i ω)} ≤ δ / 2) ∧
    (T + γ ≤ μ → 8 * σ ^ 2 / γ ^ 2 * Real.log (2 / δ) ≤ r →
      P.real {ω | lcb σ δ (fun i ↦ X i ω) < T} ≤ δ / 2) := by
  have hProb := hIndep.isProbabilityMeasure
  refine ⟨fun hμ ↦ (measureReal_mono fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, lcb_apply] at hω ⊢; linarith).trans
    (sampleMean_tail_le_half hr hσ hσSq (hoeffdingRadius_nonneg hσ.le r δ) hδ₀ hIndep hSub
      (log_le_hoeffdingRadius_exp hr hσ hδ₀ hδ₁)).1, fun hμ hr_bound ↦ ?_⟩
  have hrad : 2 * σ ^ 2 / (γ / 2) ^ 2 * Real.log (2 / δ) ≤ r := by
    rw [show 2 * σ ^ 2 / (γ / 2) ^ 2 * Real.log (2 / δ) =
      8 * σ ^ 2 / γ ^ 2 * Real.log (2 / δ) by ring]; exact hr_bound
  have hc_le := hoeffdingRadius_le_of_bound hσ (half_pos hγ) hr hrad
  exact (measureReal_mono fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, lcb_apply] at hω ⊢; linarith).trans
    ((prop_rep_threshold_decision (T := T + γ / 2) hr hσ hσSq (half_pos hγ) hδ₀ hIndep hSub
      hrad).1 (by linarith))

/-- **Repaired two-molecule sub-Gaussian ordering (`prop:rep`)**: with `iIndepFun (Sum.elim X Y) P`,
`γ ≤ μ₁ - μ₂`, and `4 * σ ^ 2 / γ ^ 2 * Real.log (1 / δ) ≤ r`,
`P.real {ω | sampleMean (X · ω) ≤ sampleMean (Y · ω)} ≤ δ`. -/
theorem prop_rep_ordering {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : ℕ} (hr : 1 ≤ r) {X Y : Fin r → Ω → ℝ} {μ₁ μ₂ σ γ δ : ℝ} {σSq : ℝ≥0}
    (hσ : 0 < σ) (hσSq : (σSq : ℝ) = σ ^ 2) (hγ : 0 < γ) (hgap : γ ≤ μ₁ - μ₂)
    (hδ₀ : 0 < δ) (hIndep : iIndepFun (Sum.elim X Y) P)
    (hSubX : ∀ i, HasSubgaussianMGF (fun ω ↦ X i ω - μ₁) σSq P)
    (hSubY : ∀ i, HasSubgaussianMGF (fun ω ↦ Y i ω - μ₂) σSq P)
    (hr_bound : 4 * σ ^ 2 / γ ^ 2 * Real.log (1 / δ) ≤ r) :
    P.real {ω | sampleMean (fun i ↦ X i ω) ≤ sampleMean (fun i ↦ Y i ω)} ≤ δ := by
  have hProb := hIndep.isProbabilityMeasure; have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  let Z : Fin r ⊕ Fin r → Ω → ℝ :=
    Sum.elim (fun i ω ↦ (r : ℝ)⁻¹ * (μ₁ - X i ω)) (fun i ω ↦ (r : ℝ)⁻¹ * (Y i ω - μ₂))
  let g := Sum.elim (fun (_ : Fin r) x ↦ (r : ℝ)⁻¹ * (μ₁ - x))
    (fun (_ : Fin r) y ↦ (r : ℝ)⁻¹ * (y - μ₂))
  let c : ℝ≥0 := ⟨((r : ℝ)⁻¹) ^ 2, sq_nonneg _⟩ * σSq
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (c := fun _ ↦ c)
    (s := Finset.univ)
    ((show (fun k ↦ g k ∘ Sum.elim X Y k) = Z by ext k ω; cases k <;> rfl) ▸ hIndep.comp g fun k ↦
      by cases k <;> [exact measurable_const.mul (measurable_const.sub measurable_id);
        exact measurable_const.mul (measurable_id.sub measurable_const)])
    (fun k _ ↦ by cases k with
      | inl i => simpa only [Z, Sum.elim_inl, (show (fun ω ↦ μ₁ - X i ω) = -(fun ω ↦ X i ω - μ₁) by
          ext ω; simp), Pi.neg_apply, neg_sub] using (hSubX i).neg.const_mul (r : ℝ)⁻¹
      | inr i => simpa only [Z, Sum.elim_inr] using (hSubY i).const_mul (r : ℝ)⁻¹) hγ.le
  have hmul := mul_le_mul_of_nonneg_left hr_bound (by positivity : 0 ≤ γ ^ 2)
  rw [show γ ^ 2 * (4 * σ ^ 2 / γ ^ 2 * Real.log (1 / δ)) =
    Real.log (1 / δ) * (4 * σ ^ 2) by field_simp [hγ.ne']] at hmul
  have hlog_le : Real.log (1 / δ) ≤ (r : ℝ) * γ ^ 2 / (4 * σ ^ 2) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  rw [show (2 * ((∑ _k : Fin r ⊕ Fin r, c : ℝ≥0) : ℝ)) = 4 * σ ^ 2 / (r : ℝ) by
      have hc_val : (c : ℝ) = ((r : ℝ)⁻¹) ^ 2 * (σSq : ℝ) := rfl
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul,
        NNReal.coe_mul, NNReal.coe_natCast, hc_val, hσSq, Nat.cast_add]
      field_simp [hr_pos.ne']; ring,
    show -γ ^ 2 / (4 * σ ^ 2 / (r : ℝ)) = -((r : ℝ) * γ ^ 2 / (4 * σ ^ 2)) by
      field_simp [hr_pos.ne', hσ.ne']] at hhoeff
  refine (measureReal_mono fun ω hω ↦ ?_).trans (hhoeff.trans ((Real.exp_le_exp.mpr
    (neg_le_neg hlog_le)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ₀)]; simp)))
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [Fintype.sum_sum_type]; simp only [Z, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    sampleMean_apply, div_eq_inv_mul] at *
  have hmul' : (r : ℝ)⁻¹ * ((r : ℝ) * μ₁ - ∑ i, X i ω) + (r : ℝ)⁻¹ * (∑ i, Y i ω - (r : ℝ) * μ₂) =
      (μ₁ - μ₂) - ((r : ℝ)⁻¹ * ∑ i, X i ω - (r : ℝ)⁻¹ * ∑ i, Y i ω) := by
    field_simp [hr_pos.ne']; ring
  linarith

/-- Union-bound two-molecule ordering (`8 * σ ^ 2 / γ ^ 2 * Real.log (4 / δ) ≤ r`) and
confident separation `ucb σ δ (Y · ω) < lcb σ δ (X · ω)`
(`32 * σ ^ 2 / γ ^ 2 * Real.log (2 / δ) ≤ r`), without cross-molecule independence. -/
theorem prop_rep_ordering_union_and_lcb_ucb
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : ℕ} (hr : 1 ≤ r) {X Y : Fin r → Ω → ℝ} {μ₁ μ₂ σ γ δ : ℝ} {σSq : ℝ≥0}
    (hσ : 0 < σ) (hσSq : (σSq : ℝ) = σ ^ 2) (hγ : 0 < γ) (hgap : γ ≤ μ₁ - μ₂) (hδ₀ : 0 < δ)
    (hIndepX : iIndepFun X P) (hIndepY : iIndepFun Y P)
    (hSubX : ∀ i, HasSubgaussianMGF (fun ω ↦ X i ω - μ₁) σSq P)
    (hSubY : ∀ i, HasSubgaussianMGF (fun ω ↦ Y i ω - μ₂) σSq P) :
    (8 * σ ^ 2 / γ ^ 2 * Real.log (4 / δ) ≤ r →
      P.real {ω | sampleMean (fun i ↦ X i ω) ≤ sampleMean (fun i ↦ Y i ω)} ≤ δ) ∧
    (32 * σ ^ 2 / γ ^ 2 * Real.log (2 / δ) ≤ r →
      P.real {ω | lcb σ δ (fun i ↦ X i ω) ≤ ucb σ δ (fun i ↦ Y i ω)} ≤ δ) := by
  have hProb := hIndepX.isProbabilityMeasure; refine ⟨fun hr_bound ↦ ?_, fun hr_bound ↦ ?_⟩
  · have hrad : 2 * σ ^ 2 / (γ / 2) ^ 2 * Real.log (2 / (δ / 2)) ≤ r := by
      rw [show 2 * σ ^ 2 / (γ / 2) ^ 2 = 8 * σ ^ 2 / γ ^ 2 by ring,
        show (2 : ℝ) / (δ / 2) = 4 / δ by ring]; exact hr_bound
    have hlog := log_le_of_sampleMean_bound_pos hσ (half_pos hγ) hrad
    refine (pair_union_le (fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢; by_contra h; push Not at h; linarith)
      (sampleMean_tail_le_half hr hσ hσSq (half_pos hγ).le (half_pos hδ₀) hIndepX hSubX hlog).2
      (sampleMean_tail_le_half hr hσ hσSq (half_pos hγ).le (half_pos hδ₀) hIndepY hSubY
        hlog).1).trans (by linarith)
  · have hrad : 2 * σ ^ 2 / (γ / 4) ^ 2 * Real.log (2 / δ) ≤ r := by
      rw [show 2 * σ ^ 2 / (γ / 4) ^ 2 * Real.log (2 / δ) =
        32 * σ ^ 2 / γ ^ 2 * Real.log (2 / δ) by ring]; exact hr_bound
    have hc_le := hoeffdingRadius_le_of_bound hσ (by positivity : 0 < γ / 4) hr hrad
    have hlog := log_le_of_sampleMean_bound_pos hσ (by positivity : 0 < γ / 4) hrad
    exact (pair_union_le (fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_union, lcb_apply, ucb_apply] at hω ⊢
        by_contra h; push Not at h; linarith)
      (sampleMean_tail_le_half hr hσ hσSq (by positivity) hδ₀ hIndepX hSubX hlog).2
      (sampleMean_tail_le_half hr hσ hσSq (by positivity) hδ₀ hIndepY hSubY hlog).1).trans_eq
      (add_halves δ)

/-- Soundness of confident comparison `ucb σ δ (Y · ω) < lcb σ δ (X · ω)`: if `μ₁ ≤ μ₂`, then
`P.real {ω | ucb σ δ (Y · ω) < lcb σ δ (X · ω)} ≤ δ`. -/
theorem prop_rep_lcb_gt_ucb_sound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : ℕ} (hr : 1 ≤ r) {X Y : Fin r → Ω → ℝ} {μ₁ μ₂ σ δ : ℝ} {σSq : ℝ≥0}
    (hσ : 0 < σ) (hσSq : (σSq : ℝ) = σ ^ 2) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hμ : μ₁ ≤ μ₂)
    (hIndepX : iIndepFun X P) (hIndepY : iIndepFun Y P)
    (hSubX : ∀ i, HasSubgaussianMGF (fun ω ↦ X i ω - μ₁) σSq P)
    (hSubY : ∀ i, HasSubgaussianMGF (fun ω ↦ Y i ω - μ₂) σSq P) :
    P.real {ω | ucb σ δ (fun i ↦ Y i ω) < lcb σ δ (fun i ↦ X i ω)} ≤ δ := by
  have hProb := hIndepX.isProbabilityMeasure; have hlog := log_le_hoeffdingRadius_exp hr hσ hδ₀ hδ₁
  have hc_nn := hoeffdingRadius_nonneg hσ.le r δ; exact (pair_union_le (fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_union, ucb_apply, lcb_apply] at hω ⊢
      by_contra h; push Not at h; linarith)
    (sampleMean_tail_le_half hr hσ hσSq hc_nn hδ₀ hIndepX hSubX hlog).1
    (sampleMean_tail_le_half hr hσ hσSq hc_nn hδ₀ hIndepY hSubY hlog).2).trans_eq (add_halves δ)

/-! #### Counterexample to the literal `prop:rep` two-molecule ordering claim -/

private noncomputable def fairCoinBool : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
private lemma isProbabilityMeasure_fairCoinBool : IsProbabilityMeasure fairCoinBool where
  measure_univ := by
    simp only [fairCoinBool, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]; exact ENNReal.inv_two_add_inv_two
private lemma card_filter_eq_choose_bool (v : Bool) (k : ℕ) :
    (Finset.univ.filter fun ω : Fin 10 → Bool ↦
      (Finset.univ.filter fun i : Fin 10 ↦ ω i = v).card = k).card = Nat.choose 10 k := by
  rw [Finset.card_bij (fun ω _ ↦ Finset.univ.filter fun i : Fin 10 ↦ ω i = v)
    (fun _ hω ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hω).2⟩)
    (fun ω₁ _ ω₂ _ h ↦ by
      ext i; have hi := congrArg (i ∈ ·) h; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        at hi; cases h₁ : ω₁ i <;> cases h₂ : ω₂ i <;> cases v <;> simp_all)
    (fun s hs ↦ ⟨fun i ↦ if i ∈ s then v else !v, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show (Finset.univ.filter fun i : Fin 10 ↦ (if i ∈ s then v else !v) = v) = s by
        ext i; cases v <;> simp]; exact (Finset.mem_powersetCard.mp hs).2,
      by ext i; cases v <;> simp⟩), Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Counterexample to literal `prop:rep` two-molecule ordering**: on
`(Fin 10 → Bool) × (Fin 10 → Bool)` with uniform coin-flip product measure, `σ = 1`, `γ = 1`,
`δ = 3 / 200`, `r = 10`, all `20` queries are independent `1`-sub-Gaussian with `μ₁ - μ₂ = γ` and
`2 * σ ^ 2 / γ ^ 2 * Real.log (2 / δ) ≤ r`, yet
`P.real {ω | sampleMean (X · ω) ≤ sampleMean (Y · ω)} = 21700 / 1048576 > δ`. -/
theorem exists_counterexample_prop_rep_pair_ordering :
    let fairCoin : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    let P₁ : Measure (Fin 10 → Bool) := Measure.pi fun _ : Fin 10 ↦ fairCoin
    let P : Measure ((Fin 10 → Bool) × (Fin 10 → Bool)) := P₁.prod P₁
    let X : Fin 10 → ((Fin 10 → Bool) × (Fin 10 → Bool)) → ℝ := fun i ω ↦ if ω.1 i then 2 else 0
    let Y : Fin 10 → ((Fin 10 → Bool) × (Fin 10 → Bool)) → ℝ := fun i ω ↦ if ω.2 i then 1 else -1
    let σ : ℝ := 1; let γ : ℝ := 1; let δ : ℝ := 3 / 200; let r : ℕ := 10
    IsProbabilityMeasure P ∧ iIndepFun (Sum.elim X Y) P ∧
      (∀ i, HasSubgaussianMGF (fun ω ↦ X i ω - 1) (1 : ℝ≥0) P) ∧
      (∀ i, HasSubgaussianMGF (fun ω ↦ Y i ω - 0) (1 : ℝ≥0) P) ∧
      (1 : ℝ) - 0 = γ ∧ 0 < δ ∧ δ ≤ 1 ∧ 2 * σ ^ 2 / γ ^ 2 * Real.log (2 / δ) ≤ r ∧
      P.real {ω | sampleMean (fun i ↦ X i ω) ≤ sampleMean (fun i ↦ Y i ω)} = 21700 / 1048576 ∧
      δ < P.real {ω | sampleMean (fun i ↦ X i ω) ≤ sampleMean (fun i ↦ Y i ω)} := by
  let fairCoin : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true +
    (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  let : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoinBool
  let P₁ := Measure.pi fun _ : Fin 10 ↦ fairCoin
  let P := P₁.prod P₁
  let X : Fin 10 → ((Fin 10 → Bool) × (Fin 10 → Bool)) → ℝ := fun i ω ↦ if ω.1 i then 2 else 0
  let Y : Fin 10 → ((Fin 10 → Bool) × (Fin 10 → Bool)) → ℝ := fun i ω ↦ if ω.2 i then 1 else -1
  let f : Fin 10 → (Fin 10 → Bool) → ℝ := fun i ω₁ ↦ if ω₁ i then 2 else 0
  let g : Fin 10 → (Fin 10 → Bool) → ℝ := fun i ω₂ ↦ if ω₂ i then 1 else -1
  have hindep_eval : iIndepFun (fun i (ω₁ : Fin 10 → Bool) ↦ ω₁ i) P₁ :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hindep_XY : iIndepFun (Sum.elim X Y) P := iIndepFun_prod_sumElim
    (hindep_eval.comp (fun _ (b : Bool) ↦ if b then (2 : ℝ) else 0) fun _ ↦ Measurable.of_discrete)
    (hindep_eval.comp (fun _ (b : Bool) ↦ if b then (1 : ℝ) else -1) fun _ ↦ Measurable.of_discrete)
  let rad : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hint_rad : ∀ i : Fin 10, ∫ ω₁ : Fin 10 → Bool, rad (ω₁ i) ∂P₁ = 0 := fun i ↦ by
    rw [← integral_map (measurable_pi_apply i).aemeasurable
        (Measurable.of_discrete : Measurable rad).aestronglyMeasurable,
      (measurePreserving_eval (fun _ : Fin 10 ↦ fairCoin) i).map_eq,
      show fairCoin = (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
        from rfl, integral_add_measure (Integrable.smul_measure Integrable.of_finite (by simp))
        (Integrable.smul_measure Integrable.of_finite (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    norm_num [ENNReal.toReal_inv, smul_eq_mul, rad]
  have hconst1 : ((‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : ℝ≥0) = 1 := Subtype.ext (by norm_num)
  have hSubX : ∀ i, HasSubgaussianMGF (fun ω ↦ X i ω - 1) (1 : ℝ≥0) P := fun i ↦
    hconst1 ▸ hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (a := -1) (b := 1)
      ((Measurable.of_discrete : Measurable (f i)).comp measurable_fst |>.sub_const 1).aemeasurable
      (ae_of_all P fun ω ↦ by cases h1 : ω.1 i <;> [simp [X, h1]; (simp [X, h1]; norm_num)])
      (by rw [integral_fun_fst fun ω₁ ↦ f i ω₁ - 1, show (fun ω₁ : Fin 10 → Bool ↦ f i ω₁ - 1) =
          fun ω₁ ↦ rad (ω₁ i) by
            ext ω₁; cases h1 : ω₁ i <;> [simp [f, rad, h1]; (simp [f, rad, h1]; norm_num)],
        hint_rad i, smul_zero])
  have hSubY : ∀ i, HasSubgaussianMGF (fun ω ↦ Y i ω - 0) (1 : ℝ≥0) P := fun i ↦
    hconst1 ▸ hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (a := -1) (b := 1)
      ((Measurable.of_discrete : Measurable (g i)).comp measurable_snd |>.sub_const 0).aemeasurable
      (ae_of_all P fun ω ↦ by cases h2 : ω.2 i <;> simp [Y, h2])
      (by rw [integral_fun_snd fun ω₂ ↦ g i ω₂ - 0, show (fun ω₂ : Fin 10 → Bool ↦ g i ω₂ - 0) =
          fun ω₂ ↦ rad (ω₂ i) by ext ω₂; simp [g, rad], hint_rad i, smul_zero])
  have hr_bound : 2 * (1 : ℝ) ^ 2 / (1 : ℝ) ^ 2 * Real.log (2 / (3 / 200)) ≤ (10 : ℕ) := by
    have hlog5 := (Real.log_le_iff_le_exp (by norm_num)).mpr (le_trans
      (by norm_num : (2 : ℝ) / (3 / 200) ≤ (2.7 : ℝ) ^ 5) (by
        simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7)
          (lt_trans (by norm_num) Real.exp_one_gt_d9).le 5))
    norm_num at hlog5 ⊢; linarith
  let cB (v : Bool) (ω : Fin 10 → Bool) : ℕ := (Finset.univ.filter fun i : Fin 10 ↦ ω i = v).card
  have hP₁_count : ∀ (v : Bool) (k : ℕ),
      P₁.real {ω₁ | cB v ω₁ = k} = (Nat.choose 10 k : ℝ) / 1024 := fun v k ↦ by
    rw [show {ω₁ : Fin 10 → Bool | cB v ω₁ = k} =
        ↑(Finset.univ.filter fun ω₁ : Fin 10 → Bool ↦ cB v ω₁ = k) by ext ω₁; simp,
      ← sum_measureReal_singleton]
    simp_rw [show ∀ ω₁ : Fin 10 → Bool, P₁.real {ω₁} = 1 / 1024 from fun ω₁ ↦ by
        rw [measureReal_def, show P₁ {ω₁} = ∏ i : Fin 10, fairCoin {ω₁ i} by simp [P₁]]
        simp_rw [show ∀ b : Bool, fairCoin {b} = (2⁻¹ : ℝ≥0∞) from fun b ↦ by
          cases b <;> simp [fairCoin, Measure.dirac_apply'], Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]; norm_num [ENNReal.toReal_pow, ENNReal.toReal_inv],
      Finset.sum_const, nsmul_eq_mul]; rw [card_filter_eq_choose_bool v k]; ring
  have hmeanX : ∀ ω, sampleMean (fun i ↦ X i ω) = (cB true ω.1 : ℝ) / 5 := fun ω ↦ by
    rw [sampleMean_apply, Fintype.card_fin]; simp only [X, Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul]; dsimp only [cB]; ring
  have hmeanY : ∀ ω, sampleMean (fun i ↦ Y i ω) = 1 - (cB false ω.2 : ℝ) / 5 := fun ω ↦ by
    rw [sampleMean_apply, Fintype.card_fin, show ∑ i : Fin 10, Y i ω =
        10 - 2 * (cB false ω.2 : ℝ) by
      simp_rw [show ∀ i : Fin 10, Y i ω = 1 - if ω.2 i = false then (2 : ℝ) else 0 from fun i ↦ by
          cases h2 : ω.2 i <;> [(simp [Y, h2]; norm_num); simp [Y, h2]],
        Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp only [cB]; ring]; ring
  let pairs := (Finset.range 6 ×ˢ Finset.range 6).filter fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ 5
  have hP_exact : P.real {ω | sampleMean (fun i ↦ X i ω) ≤ sampleMean (fun i ↦ Y i ω)} =
      21700 / 1048576 := by
    rw [show {ω | sampleMean (fun i ↦ X i ω) ≤ sampleMean (fun i ↦ Y i ω)} =
        ⋃ p ∈ pairs, ({ω₁ | cB true ω₁ = p.1} ×ˢ {ω₂ | cB false ω₂ = p.2}) by
      ext ⟨ω₁, ω₂⟩; simp only [Set.mem_ofPred_eq, hmeanX, hmeanY, Set.mem_iUnion, Set.mem_prod,
        pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨fun h ↦ ?_, fun ⟨⟨_, _⟩, ⟨_, hab⟩, rfl, rfl⟩ ↦
        by linarith [show (cB true ω₁ : ℝ) + cB false ω₂ ≤ 5 from by exact_mod_cast hab]⟩
      have h5 : cB true ω₁ + cB false ω₂ ≤ 5 :=
        by exact_mod_cast (by linarith : (cB true ω₁ : ℝ) + cB false ω₂ ≤ 5)
      exact ⟨(cB true ω₁, cB false ω₂), ⟨⟨by omega, by omega⟩, h5⟩, rfl, rfl⟩,
      measureReal_biUnion_finset (fun p _ q _ hpq ↦ by
        rw [Function.onFun, Set.disjoint_left]; intro ⟨_, _⟩ hp hq
        simp only [Set.mem_prod, Set.mem_ofPred_eq] at hp hq
        exact hpq (by ext <;> [exact hp.1.symm.trans hq.1; exact hp.2.symm.trans hq.2]))
        fun _ _ ↦ MeasurableSet.of_discrete]
    simp_rw [show ∀ p : ℕ × ℕ, P.real ({ω₁ | cB true ω₁ = p.1} ×ˢ {ω₂ | cB false ω₂ = p.2}) =
        (Nat.choose 10 p.1 * Nat.choose 10 p.2 : ℝ) / 1048576 from fun p ↦ by
      rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def, hP₁_count true p.1, hP₁_count false p.2]; ring, ← Finset.sum_div]
    rw [show (∑ p ∈ pairs, (Nat.choose 10 p.1 * Nat.choose 10 p.2 : ℝ)) = 21700 by
      exact_mod_cast (by decide : (∑ p ∈ pairs, Nat.choose 10 p.1 * Nat.choose 10 p.2) = 21700)]
  refine ⟨inferInstance, hindep_XY, hSubX, hSubY, by norm_num, by norm_num, by norm_num,
    hr_bound, hP_exact, ?_⟩; rw [hP_exact]; norm_num

end SubGaussianReplication

/-! ### Section 7.2: Heavy-tailed noise regimes (`prop:heavy`) -/

section HeavyTailedRegimes

/-- Deterministic block reshaping partitioning the first `K * b` entries of `x : Fin r → ℝ`. -/
def blockSelect {r K b : ℕ} (h : K * b ≤ r) (x : Fin r → ℝ) : Fin K → Fin b → ℝ :=
  fun j i ↦ x ⟨j.1 * b + i.1, by nlinarith [j.2, i.2]⟩
/-- Unfolding lemma for `blockSelect`. -/
lemma blockSelect_def {r K b : ℕ} (h : K * b ≤ r) : (blockSelect h : (Fin r → ℝ) → Fin K → Fin b →
    ℝ) = fun x j i ↦ x ⟨j.1 * b + i.1, by nlinarith [j.2, i.2]⟩ := rfl
/-- Evaluation formula for `blockSelect`. -/
@[simp, grind =] lemma blockSelect_apply {r K b : ℕ} (h : K * b ≤ r) (x : Fin r → ℝ)
    (j : Fin K) (i : Fin b) : blockSelect h x j i = x ⟨j.1 * b + i.1, by nlinarith [j.2, i.2]⟩ :=
  rfl
private lemma blockSelect_idx_injective {r K b : ℕ} (h : K * b ≤ r) :
    Function.Injective fun p : Fin K × Fin b ↦ (⟨p.1.1 * b + p.2.1,
      by nlinarith [p.1.2, p.2.2]⟩ : Fin r) := fun ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq ↦ by
  have hval : j₁.1 * b + i₁.1 = j₂.1 * b + i₂.1 := congrArg Fin.val heq
  have hj : j₁.1 = j₂.1 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;>
      [have := i₁.2; have := i₂.2] <;> nlinarith [Nat.mul_le_mul_right b (by assumption : _)]
  ext <;> [exact hj; nlinarith]

/-- Symmetrically truncated empirical mean at threshold `B`. -/
noncomputable def truncatedSampleMean {r : ℕ} (B : ℝ) (x : Fin r → ℝ) : ℝ :=
  sampleMean (fun i ↦ if |x i| ≤ B then x i else 0)
/-- Unfolding lemma for `truncatedSampleMean`. -/
lemma truncatedSampleMean_def {r : ℕ} (B : ℝ) : (truncatedSampleMean B : (Fin r → ℝ) → ℝ) =
    fun x ↦ sampleMean (fun i ↦ if |x i| ≤ B then x i else 0) := rfl
/-- Evaluation formula for `truncatedSampleMean`. -/
lemma truncatedSampleMean_apply {r : ℕ} (B : ℝ) (x : Fin r → ℝ) :
    truncatedSampleMean B x = sampleMean (fun i ↦ if |x i| ≤ B then x i else 0) := rfl

/-- **Heavy-tailed replication regime (a) (`prop:heavy`)**: sub-Gaussian sample mean via
`prop_rep_threshold`. -/
theorem prop_heavy_subgaussian {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : ℕ} (hr : 1 ≤ r) {X : Fin r → Ω → ℝ} {μ σ γ δ : ℝ} {σSq : ℝ≥0}
    (hσ : 0 < σ) (hσSq : (σSq : ℝ) = σ ^ 2) (hγ : 0 < γ) (hδ₀ : 0 < δ)
    (hIndep : iIndepFun X P) (hSub : ∀ i, HasSubgaussianMGF (fun ω ↦ X i ω - μ) σSq P)
    (hr_bound : 2 * σ ^ 2 / γ ^ 2 * Real.log (2 / δ) ≤ r) :
    P.real {ω | γ ≤ |sampleMean (fun i ↦ X i ω) - μ|} ≤ δ :=
  prop_rep_threshold hr hσ hσSq hγ hδ₀ hIndep hSub hr_bound

/-- **Heavy-tailed replication regime (b) (`prop:heavy`)**: finite variance `Var[X j i; P] ≤ σ ^ 2`
across `K` blocks of size `b`, with `4 * σ ^ 2 / γ ^ 2 ≤ b` and `8 * Real.log (2 / δ) ≤ K`. -/
theorem prop_heavy_finiteVariance_mom {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {K b : ℕ} [NeZero K] [NeZero b] {X : Fin K → Fin b → Ω → ℝ} {μ σ γ δ : ℝ}
    (hγ : 0 < γ) (hδ₀ : 0 < δ) (hIndep : iIndepFun (fun p : Fin K × Fin b ↦ X p.1 p.2) P)
    (hLp : ∀ j i, MemLp (X j i) 2 P) (hMean : ∀ j i, P[X j i] = μ)
    (hVar : ∀ j i, Var[X j i; P] ≤ σ ^ 2) (hb : 4 * σ ^ 2 / γ ^ 2 ≤ b)
    (hK : 8 * Real.log (2 / δ) ≤ K) :
    P.real {ω | γ < |medianOfMeans (fun j i ↦ X j i ω) - μ|} ≤ δ / 2 := by
  have hProb := hIndep.isProbabilityMeasure
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (NeZero.pos b)
  have hMeas : ∀ j i, AEMeasurable (X j i) P :=
    fun j i ↦ (hLp j i).aestronglyMeasurable.aemeasurable
  obtain ⟨hMean_indep, hMean_meas⟩ := block_sampleMean_indep_and_meas hIndep hMeas
  refine (measureReal_lt_abs_medianOfMeans_sub_le (X := fun j ω i ↦ X j i ω)
    hMean_indep hMean_meas (fun j ↦ ?_) le_rfl).trans (exp_neg_div_eight_le_half hδ₀ hK)
  have hmse : ∫ ω, |sampleMean (fun i ↦ X j i ω) - μ| ^ 2 ∂P ≤ σ ^ 2 / (b : ℝ) := by
    simp_rw [sq_abs]
    rw [show ∫ ω, (sampleMean (fun i ↦ X j i ω) - μ) ^ 2 ∂P =
        ((b : ℝ) ^ 2)⁻¹ * ∑ i : Fin b, ∫ ω, (X j i ω - μ) ^ 2 ∂P by
      simpa only [sampleMean_eq_finiteMean, Fintype.card_fin] using
        TauCeti.integral_finiteMean_sub_sq (Z := X j) (c := μ) (hLp j) (hMean j)
          (fun i₁ i₂ hij ↦ hIndep.indepFun (i := (j, i₁)) (j := (j, i₂))
            fun h ↦ hij (congrArg Prod.snd h))]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ ↦ σ ^ 2)
      fun i _ ↦ ?_) (by positivity)).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hb_pos.ne'])
    rw [← hMean j i, ← variance_eq_integral (hMeas j i)]; exact hVar j i
  have hMem : MemLp (fun ω ↦ sampleMean (fun i ↦ X j i ω) - μ) 2 P := by
    rw [show (fun ω ↦ sampleMean (fun i ↦ X j i ω) - μ) =
        fun ω ↦ (∑ i : Fin b, (b : ℝ)⁻¹ * X j i ω) - μ by
        ext ω; simp only [sampleMean_apply, Fintype.card_fin, ← Finset.mul_sum, div_eq_inv_mul]]
    exact (by simpa only [Finset.sum_apply, Pi.smul_apply] using
      memLp_finsetSum (Finset.univ : Finset (Fin b)) fun i _ ↦
        (hLp j i).const_mul (b : ℝ)⁻¹ : MemLp (fun ω ↦ ∑ i : Fin b, (b : ℝ)⁻¹ * X j i ω) 2 P).sub
      (memLp_const μ)
  have hcheb := ENNReal.toReal_le_of_le_ofReal (by positivity)
    (TauCeti.meas_gt_le_div_sq_of_integral_sq_le
      (by simpa only [sq_abs] using hMem.integrable_sq) hmse hγ)
  rw [← measureReal_def] at hcheb; refine hcheb.trans ?_
  rw [div_div, div_le_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hb (sq_nonneg γ)
  rw [show γ ^ 2 * (4 * σ ^ 2 / γ ^ 2) = 4 * σ ^ 2 by
    field_simp [(sq_pos_of_pos hγ).ne']] at hmul; linarith

/-- Total-query corollary of `prop_heavy_finiteVariance_mom` for
`r ≥ ⌈8 * Real.log (2 / δ)⌉ * ⌈4 * σ ^ 2 / γ ^ 2⌉`. -/
theorem prop_heavy_finiteVariance_totalQueries {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : ℕ} {Y : Fin r → Ω → ℝ} {μ σ γ δ : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hIndep : iIndepFun Y P) (hLp : ∀ q, MemLp (Y q) 2 P) (hMean : ∀ q, P[Y q] = μ)
    (hVar : ∀ q, Var[Y q; P] ≤ σ ^ 2)
    (hr : Nat.ceil (8 * Real.log (2 / δ)) * Nat.ceil (4 * σ ^ 2 / γ ^ 2) ≤ r) :
    ∃ (K b : ℕ) (_ : NeZero K) (_ : NeZero b) (hKb : K * b ≤ r),
      K = Nat.ceil (8 * Real.log (2 / δ)) ∧ b = Nat.ceil (4 * σ ^ 2 / γ ^ 2) ∧
      P.real {ω | γ < |medianOfMeans (blockSelect hKb (fun q ↦ Y q ω)) - μ|} ≤ δ / 2 := by
  let K := Nat.ceil (8 * Real.log (2 / δ)); let b := Nat.ceil (4 * σ ^ 2 / γ ^ 2)
  have hK_ne : NeZero K := ⟨(Nat.ceil_pos.mpr (mul_pos (by norm_num)
    (Real.log_pos (by rw [one_lt_div hδ₀]; linarith)))).ne'⟩
  have hb_ne : NeZero b := ⟨(Nat.ceil_pos.mpr (by positivity : 0 < 4 * σ ^ 2 / γ ^ 2)).ne'⟩
  refine ⟨K, b, hK_ne, hb_ne, hr, rfl, rfl, prop_heavy_finiteVariance_mom hγ hδ₀
    (hIndep.precomp (blockSelect_idx_injective hr)) (fun _ _ ↦ hLp _)
    (fun _ _ ↦ hMean _) (fun _ _ ↦ hVar _) (Nat.le_ceil _) (Nat.le_ceil _)⟩

/-- **Heavy-tailed replication regime (c), Median-of-Means (`prop:heavy`)**: for `0 < α < 1`,
centered `(1 + α)`-th moment `≤ ν`, `(8 * ν / γ ^ (1 + α)) ^ (1 / α) ≤ b`, and
`8 * Real.log (2 / δ) ≤ K`. -/
theorem prop_heavy_fractionalMoment_mom {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {K b : ℕ} [NeZero K] [NeZero b] {X : Fin K → Fin b → Ω → ℝ} {μ α ν γ δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ : 0 < γ) (hδ₀ : 0 < δ)
    (hIndep : iIndepFun (fun p : Fin K × Fin b ↦ X p.1 p.2) P)
    (hMeas : ∀ j i, AEMeasurable (X j i) P)
    (hInt : ∀ j i, Integrable (fun ω ↦ |X j i ω - μ| ^ (1 + α)) P)
    (hMean : ∀ j i, P[X j i] = μ) (hMom : ∀ j i, ∫ ω, |X j i ω - μ| ^ (1 + α) ∂P ≤ ν)
    (hb : (8 * ν / γ ^ (1 + α)) ^ (1 / α) ≤ b) (hK : 8 * Real.log (2 / δ) ≤ K) :
    P.real {ω | γ < |medianOfMeans (fun j i ↦ X j i ω) - μ|} ≤ δ / 2 := by
  have hProb := hIndep.isProbabilityMeasure
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (NeZero.pos b)
  have hν : 0 ≤ ν := (integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _).trans (hMom 0 0)
  obtain ⟨hMean_indep, hMean_meas⟩ := block_sampleMean_indep_and_meas hIndep hMeas
  refine (measureReal_lt_abs_medianOfMeans_sub_le (X := fun j ω i ↦ X j i ω)
    hMean_indep hMean_meas (fun j ↦ ?_) le_rfl).trans (exp_neg_div_eight_le_half hδ₀ hK)
  let Y : Fin b → Ω → ℝ := fun i ω ↦ X j i ω - μ
  have hY_meas : ∀ i, AEMeasurable (Y i) P := fun i ↦ (hMeas j i).sub_const μ
  have hvbe := ((hIndep.precomp (fun _ _ h ↦ congrArg Prod.snd h :
    Function.Injective fun i : Fin b ↦ (j, i))).comp (fun _ (x : ℝ) ↦ x - μ)
      fun _ ↦ measurable_id.sub measurable_const).integral_abs_sum_rpow_le (s := Finset.univ)
    (p := 1 + α) (by linarith) (by linarith) (fun i _ ↦ hY_meas i) (fun i _ ↦ hInt j i)
    fun i _ ↦ by
      have hXi := integrable_of_integrable_abs_sub_rpow hα₀ (hMeas j i) (hInt j i)
      simp [integral_sub hXi (integrable_const μ), integral_const, hMean j i]
  have hsum_rpow_le : ∫ ω, |∑ i : Fin b, Y i ω| ^ (1 + α) ∂P ≤ 2 * (b : ℝ) * ν :=
    hvbe.trans ((mul_le_mul ((Real.rpow_le_rpow_of_exponent_le one_le_two
      (by linarith : 2 - (1 + α) ≤ 1)).trans_eq (Real.rpow_one 2))
      ((Finset.sum_le_sum fun i _ ↦ hMom j i).trans_eq (by simp : ∑ _i : Fin b, ν = (b : ℝ) * ν))
      (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _)
      zero_le_two).trans_eq (by ring))
  have hdev_eq : (fun ω ↦ |sampleMean (fun i ↦ X j i ω) - μ| ^ (1 + α)) =
      fun ω ↦ ((b : ℝ) ^ (1 + α))⁻¹ * |∑ i : Fin b, Y i ω| ^ (1 + α) := by
    ext ω; have hdiff : sampleMean (fun i ↦ X j i ω) - μ = (∑ i : Fin b, Y i ω) / (b : ℝ) := by
      simp only [Y, sampleMean_apply, Fintype.card_fin, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]; field_simp [hb_pos.ne']
    rw [hdiff, abs_div, abs_of_pos hb_pos, Real.div_rpow (abs_nonneg _) hb_pos.le, div_eq_inv_mul]
  have hdev_mom : ∫ ω, |sampleMean (fun i ↦ X j i ω) - μ| ^ (1 + α) ∂P ≤ 2 * ν / (b : ℝ) ^ α := by
    rw [hdev_eq, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hsum_rpow_le (by positivity)).trans_eq ?_
    rw [Real.rpow_add hb_pos, Real.rpow_one]
    field_simp [hb_pos.ne', (Real.rpow_pos_of_pos hb_pos α).ne']
  have hγp : 0 < γ ^ (1 + α) := Real.rpow_pos_of_pos hγ _
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun ω ↦ Real.rpow_nonneg (abs_nonneg _) (1 + α))
    (hdev_eq ▸ (integrable_abs_sum_rpow (by linarith : 1 ≤ 1 + α) hY_meas (hInt j)
      Finset.univ).const_mul (((b : ℝ) ^ (1 + α))⁻¹)) (γ ^ (1 + α))
  have hb_alpha : 8 * ν / γ ^ (1 + α) ≤ (b : ℝ) ^ α := by
    have hrp := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hb hα₀.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα₀.ne', Real.rpow_one] at hrp
  have hquarter : (2 * ν / (b : ℝ) ^ α) / γ ^ (1 + α) ≤ 1 / 4 := by
    rw [div_div, div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hb_pos α) hγp)]
    have hmul := mul_le_mul_of_nonneg_right hb_alpha hγp.le
    rw [show 8 * ν / γ ^ (1 + α) * γ ^ (1 + α) = 8 * ν by field_simp [hγp.ne']] at hmul; linarith
  have hsub : {ω | γ < |sampleMean (fun i ↦ X j i ω) - μ|} ⊆
      {ω | γ ^ (1 + α) ≤ |sampleMean (fun i ↦ X j i ω) - μ| ^ (1 + α)} :=
    fun _ hω ↦ Real.rpow_le_rpow hγ.le hω.le (by linarith)
  exact ((measureReal_mono hsub).trans ((le_div_iff₀' hγp).mpr (hmarkov.trans hdev_mom))).trans
    hquarter

/-- Total-query corollary of `prop_heavy_fractionalMoment_mom` for `0 < ν` and
`r ≥ ⌈8 * Real.log (2 / δ)⌉ * ⌈(8 * ν / γ ^ (1 + α)) ^ (1 / α)⌉`. -/
theorem prop_heavy_fractionalMoment_totalQueries {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {r : ℕ} {Y : Fin r → Ω → ℝ} {μ α ν γ δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hν : 0 < ν) (hγ : 0 < γ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hIndep : iIndepFun Y P) (hMeas : ∀ q, AEMeasurable (Y q) P)
    (hInt : ∀ q, Integrable (fun ω ↦ |Y q ω - μ| ^ (1 + α)) P)
    (hMean : ∀ q, P[Y q] = μ) (hMom : ∀ q, ∫ ω, |Y q ω - μ| ^ (1 + α) ∂P ≤ ν)
    (hr : Nat.ceil (8 * Real.log (2 / δ)) *
      Nat.ceil ((8 * ν / γ ^ (1 + α)) ^ (1 / α)) ≤ r) :
    ∃ (K b : ℕ) (_ : NeZero K) (_ : NeZero b) (hKb : K * b ≤ r),
      K = Nat.ceil (8 * Real.log (2 / δ)) ∧ b = Nat.ceil ((8 * ν / γ ^ (1 + α)) ^ (1 / α)) ∧
      P.real {ω | γ < |medianOfMeans (blockSelect hKb (fun q ↦ Y q ω)) - μ|} ≤ δ / 2 := by
  let K := Nat.ceil (8 * Real.log (2 / δ)); let b := Nat.ceil ((8 * ν / γ ^ (1 + α)) ^ (1 / α))
  have hK_ne : NeZero K := ⟨(Nat.ceil_pos.mpr (mul_pos (by norm_num)
    (Real.log_pos (by rw [one_lt_div hδ₀]; linarith)))).ne'⟩
  have hb_ne : NeZero b := ⟨(Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)).ne'⟩
  refine ⟨K, b, hK_ne, hb_ne, hr, rfl, rfl, prop_heavy_fractionalMoment_mom hα₀ hα₁ hγ hδ₀
    (hIndep.precomp (blockSelect_idx_injective hr)) (fun _ _ ↦ hMeas _) (fun _ _ ↦ hInt _)
    (fun _ _ ↦ hMean _) (fun _ _ ↦ hMom _) (Nat.le_ceil _) (Nat.le_ceil _)⟩
private lemma trunc_bias_and_var {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {μ α u B : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hB : 0 < B)
    (hMeas : AEMeasurable X P) (hInt : Integrable (fun ω ↦ |X ω| ^ (1 + α)) P)
    (hMean : P[X] = μ) (hMom : ∫ ω, |X ω| ^ (1 + α) ∂P ≤ u) :
    let T : Ω → ℝ := fun ω ↦ if |X ω| ≤ B then X ω else 0
    AEMeasurable T P ∧ Integrable T P ∧ (∀ ω, |T ω| ≤ B) ∧
      |P[T] - μ| ≤ u / B ^ α ∧ ∫ ω, (T ω - P[T]) ^ 2 ∂P ≤ B ^ (1 - α) * u := by
  let trunc : ℝ → ℝ := fun x ↦ if |x| ≤ B then x else 0
  have htm : Measurable trunc := Measurable.ite
    (measurableSet_le continuous_abs.measurable measurable_const) measurable_id measurable_const
  let T : Ω → ℝ := fun ω ↦ trunc (X ω)
  have hT_meas : AEMeasurable T P := htm.comp_aemeasurable hMeas
  have hT_bd : ∀ ω, |T ω| ≤ B := fun ω ↦ by
    dsimp only [T, trunc]; split_ifs with h <;> [exact h; simp [hB.le]]
  have hT_int : Integrable T P := Integrable.of_bound hT_meas.aestronglyMeasurable B
    (ae_of_all P fun ω ↦ by simpa only [Real.norm_eq_abs] using hT_bd ω)
  have hX_int := integrable_of_integrable_abs_sub_rpow (μ := 0) hα₀ hMeas
    (by simpa only [sub_zero] using hInt)
  refine ⟨hT_meas, hT_int, hT_bd, ?_, ?_⟩
  · rw [← hMean, ← integral_sub hT_int hX_int]
    refine abs_integral_le_integral_abs.trans ((integral_mono (hT_int.sub hX_int).abs
      (hInt.div_const (B ^ α)) fun ω ↦ ?_).trans ?_)
    · dsimp only [Pi.sub_apply, T, trunc]; split_ifs with h
      · simp only [sub_self, abs_zero]; positivity
      · push Not at h; rw [zero_sub, abs_neg, le_div_iff₀ (Real.rpow_pos_of_pos hB α)]
        refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hB.le h.le hα₀.le)
          (abs_nonneg _)).trans_eq ?_
        conv_lhs => lhs; rw [← Real.rpow_one |X ω|]
        rw [← Real.rpow_add (hB.trans h)]
    · rw [integral_div]; exact div_le_div_of_nonneg_right hMom (Real.rpow_nonneg hB.le α)
  · have hT_mem : MemLp T 2 P := MemLp.of_bound hT_meas.aestronglyMeasurable B
      (ae_of_all P fun ω ↦ by simpa only [Real.norm_eq_abs] using hT_bd ω)
    have hle := variance_le_expectation_sq hT_meas.aestronglyMeasurable
    simp only [Pi.pow_apply] at hle
    refine (variance_eq_integral hT_meas).symm.trans_le (hle.trans ((integral_mono
      hT_mem.integrable_sq (hInt.const_mul (B ^ (1 - α))) fun ω ↦ ?_).trans ?_))
    · dsimp only [T, trunc]; split_ifs with h
      · rcases eq_or_lt_of_le (abs_nonneg (X ω)) with hx0 | hx_pos
        · rw [abs_eq_zero.mp hx0.symm]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, abs_zero]; positivity
        · rw [← sq_abs, ← Real.rpow_two |X ω|, show (2 : ℝ) = (1 - α) + (1 + α) by ring,
            Real.rpow_add hx_pos]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) h (by linarith))
            (Real.rpow_nonneg (abs_nonneg _) _)
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
    · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hMom (Real.rpow_nonneg hB.le _)

/-- **Heavy-tailed replication regime (c), truncated mean via Bernstein's inequality**
(`prop:heavy`). -/
theorem prop_heavy_fractionalMoment_bernstein {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : ℕ} (hr : 1 ≤ r) {X : Fin r → Ω → ℝ} {μ α u γ δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hu : 0 < u) (hγ : 0 < γ) (hδ₀ : 0 < δ)
    (hIndep : iIndepFun X P) (hMeas : ∀ i, AEMeasurable (X i) P)
    (hInt : ∀ i, Integrable (fun ω ↦ |X i ω| ^ (1 + α)) P)
    (hMean : ∀ i, P[X i] = μ) (hMom : ∀ i, ∫ ω, |X i ω| ^ (1 + α) ∂P ≤ u)
    (hr_bound : (20 / 3 : ℝ) * (2 * u / γ ^ (1 + α)) ^ (1 / α) * Real.log (2 / δ) ≤ r) :
    let B : ℝ := (2 * u / γ) ^ (1 / α)
    P.real {ω | γ ≤ |truncatedSampleMean B (fun i ↦ X i ω) - μ|} ≤ δ := by
  have hProb := hIndep.isProbabilityMeasure; have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  let B : ℝ := (2 * u / γ) ^ (1 / α)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (by positivity) _
  have hB_alpha : B ^ α = 2 * u / γ := by
    dsimp only [B]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα₀.ne', Real.rpow_one]
  let trunc : ℝ → ℝ := fun x ↦ if |x| ≤ B then x else 0
  have htm : Measurable trunc := Measurable.ite
    (measurableSet_le continuous_abs.measurable measurable_const) measurable_id measurable_const
  let T : Fin r → Ω → ℝ := fun i ω ↦ trunc (X i ω)
  have hdata := fun i ↦ trunc_bias_and_var hα₀ hα₁ hB_pos (hMeas i) (hInt i) (hMean i) (hMom i)
  let Z : Fin r → Ω → ℝ := fun i ω ↦ T i ω - P[T i]
  have hbern := ((show (fun i ↦ (fun x ↦ trunc x - P[T i]) ∘ X i) = Z by rfl) ▸
      hIndep.comp (fun i x ↦ trunc x - P[T i]) fun _ ↦
        htm.sub measurable_const).measureReal_abs_sum_ge_le_of_abs_le
    (s := Finset.univ) (b := 2 * B) (ε := (r : ℝ) * (γ / 2)) (fun i _ ↦ (hdata i).1.sub_const _)
    (fun i _ ↦ by dsimp only [Z, T, trunc]; rw [integral_sub (hdata i).2.1 (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self])
    (fun i _ ↦ ae_of_all P fun ω ↦ by
      have hm_le : |P[T i]| ≤ B := abs_integral_le_integral_abs.trans
        ((integral_mono (hdata i).2.1.abs (integrable_const B) (hdata i).2.2.1).trans_eq (by simp))
      linarith [abs_sub (T i ω) (P[T i]), (hdata i).2.2.1 ω]) (by positivity)
  have hexp_le : Real.log (2 / δ) ≤ ((r : ℝ) * (γ / 2)) ^ 2 /
      (2 * ((∑ i : Fin r, ∫ ω, Z i ω ^ 2 ∂P) + 2 * B * ((r : ℝ) * (γ / 2)) / 3)) := by
    have hdenom : 2 * ((∑ i : Fin r, ∫ ω, Z i ω ^ 2 ∂P) + 2 * B * ((r : ℝ) * (γ / 2)) / 3) ≤
        (5 / 3 : ℝ) * (r : ℝ) * B * γ := by
      have hsum_Z := (Finset.sum_le_sum fun i _ ↦ (hdata i).2.2.2.2).trans_eq
        (by simp : ∑ _i : Fin r, B ^ (1 - α) * u = (r : ℝ) * (B ^ (1 - α) * u))
      have hBu : B ^ (1 - α) * u = B * γ / 2 := by
        rw [show u = B ^ α * γ / 2 by rw [hB_alpha]; field_simp [hγ.ne'],
          show B ^ (1 - α) * (B ^ α * γ / 2) = (B ^ (1 - α) * B ^ α) * γ / 2 by ring,
          ← Real.rpow_add hB_pos, sub_add_cancel, Real.rpow_one]
      linarith [show 2 * ((r : ℝ) * (B ^ (1 - α) * u) + 2 * B * ((r : ℝ) * (γ / 2)) / 3) =
        (5 / 3 : ℝ) * (r : ℝ) * B * γ by rw [hBu]; ring]
    have hmul := mul_le_mul_of_nonneg_left ((show (2 * u / γ ^ (1 + α)) ^ (1 / α) = B / γ by
      rw [show 2 * u / γ ^ (1 + α) = (2 * u / γ) / γ ^ α by
          rw [Real.rpow_add hγ, Real.rpow_one]
          field_simp [hγ.ne', (Real.rpow_pos_of_pos hγ α).ne'],
        Real.div_rpow (by positivity) (Real.rpow_nonneg hγ.le α), ← Real.rpow_mul hγ.le,
        mul_one_div_cancel hα₀.ne', Real.rpow_one]) ▸ hr_bound)
      (by positivity : 0 ≤ (3 / 20 : ℝ) * (γ / B))
    rw [show (3 / 20 : ℝ) * (γ / B) * ((20 / 3 : ℝ) * (B / γ) * Real.log (2 / δ)) =
      Real.log (2 / δ) by field_simp [hB_pos.ne', hγ.ne']] at hmul
    refine (hmul.trans_eq (by
      rw [show ((r : ℝ) * (γ / 2)) ^ 2 / ((5 / 3 : ℝ) * (r : ℝ) * B * γ) =
        (3 / 20 : ℝ) * (r : ℝ) * (γ / B) by field_simp [hr_pos.ne', hB_pos.ne', hγ.ne']; ring]
      ring)).trans (div_le_div_of_nonneg_left (sq_nonneg _) ?_ hdenom)
    have hsum_nn : 0 ≤ ∑ i : Fin r, ∫ ω, Z i ω ^ 2 ∂P :=
      Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _; positivity
  have h2_exp := exp_neg_le_half_of_log_le hδ₀ hexp_le
  rw [show -((r : ℝ) * (γ / 2)) ^ 2 /
      (2 * ((∑ i : Fin r, ∫ ω, Z i ω ^ 2 ∂P) + 2 * B * ((r : ℝ) * (γ / 2)) / 3)) =
      -(((r : ℝ) * (γ / 2)) ^ 2 /
      (2 * ((∑ i : Fin r, ∫ ω, Z i ω ^ 2 ∂P) + 2 * B * ((r : ℝ) * (γ / 2)) / 3))) by ring] at hbern
  refine (measureReal_mono fun ω hω ↦ ?_).trans (hbern.trans (by linarith))
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hmean_eq : truncatedSampleMean B (fun i ↦ X i ω) - μ =
      (∑ i : Fin r, Z i ω) / (r : ℝ) + (∑ i : Fin r, (P[T i] - μ)) / (r : ℝ) := by
    simp only [truncatedSampleMean_apply, sampleMean_apply, Fintype.card_fin, Z, T,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hr_pos.ne']; ring
  have hbias_le : ∀ i, |P[T i] - μ| ≤ γ / 2 := fun i ↦
    (hdata i).2.2.2.1.trans_eq (by rw [hB_alpha]; field_simp [hu.ne', hγ.ne'])
  have hbias_sum : |(∑ i : Fin r, (P[T i] - μ)) / (r : ℝ)| ≤ γ / 2 := by
    rw [abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hbias_le i).trans_eq (by simp [mul_comm]))
  exact (le_div_iff₀' hr_pos).mp (by
    rw [← abs_of_pos hr_pos, ← abs_div]; linarith [abs_add_le
      ((∑ i : Fin r, Z i ω) / (r : ℝ)) ((∑ i : Fin r, (P[T i] - μ)) / (r : ℝ)), hmean_eq ▸ hω])

/-- Exceedance count `# {i : Fin r | T < x i}` for the distribution-free sign test. -/
noncomputable def signExceedCount {r : ℕ} (T : ℝ) (x : Fin r → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin r ↦ T < x i).card
/-- Unfolding lemma for `signExceedCount`. -/
lemma signExceedCount_def {r : ℕ} (T : ℝ) : (signExceedCount T : (Fin r → ℝ) → ℕ) =
    fun x ↦ (Finset.univ.filter fun i : Fin r ↦ T < x i).card := rfl
/-- Evaluation formula for `signExceedCount`. -/
@[simp, grind =] lemma signExceedCount_apply {r : ℕ} (T : ℝ) (x : Fin r → ℝ) :
    signExceedCount T x = (Finset.univ.filter fun i : Fin r ↦ T < x i).card := rfl
/-- Upper bound `signExceedCount T x ≤ r`. -/
lemma signExceedCount_le_card {r : ℕ} (T : ℝ) (x : Fin r → ℝ) : signExceedCount T x ≤ r := by
  rw [signExceedCount_apply]; exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin r)

/-- **Heavy-tailed replication regime (d), distribution-free sign test (`prop:heavy`)**: for
mutually independent symmetric noise `ξ : Fin r → Ω → ℝ` with `1 / 2 < pGamma`,
`∀ i, pGamma ≤ P.real {ω | ξ i ω < γ}`, and `Real.log (2 / δ) / (2 * (pGamma - 1 / 2) ^ 2) ≤ r`,
both `T + γ ≤ μ` and `μ ≤ T - γ` achieve error probability at most `δ / 2`. -/
theorem prop_heavy_signTest {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : ℕ} (hr : 1 ≤ r) {ξ : Fin r → Ω → ℝ} {μ T γ pGamma δ : ℝ}
    (hp : 1 / 2 < pGamma) (hδ₀ : 0 < δ)
    (hIndep : iIndepFun ξ P) (hMeas : ∀ i, AEMeasurable (ξ i) P)
    (hSymm : ∀ i, Measure.map (ξ i) P = Measure.map (-ξ i) P)
    (hpGamma : ∀ i, pGamma ≤ P.real {ω | ξ i ω < γ})
    (hr_bound : Real.log (2 / δ) / (2 * (pGamma - 1 / 2) ^ 2) ≤ r) :
    (T + γ ≤ μ → P.real {ω | (signExceedCount T (fun i ↦ μ + ξ i ω) : ℝ) ≤ (r : ℝ) / 2} ≤
      δ / 2) ∧
    (μ ≤ T - γ → P.real {ω | (r : ℝ) / 2 < (signExceedCount T (fun i ↦ μ + ξ i ω) : ℝ)} ≤
      δ / 2) := by
  have hProb := hIndep.isProbabilityMeasure; have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  let indFun : ℝ → ℝ := fun x ↦ if T < μ + x then 1 else 0
  have hindFun_meas : Measurable indFun := Measurable.ite
    (measurableSet_lt measurable_const (measurable_const.add measurable_id))
    measurable_const measurable_const
  let I : Fin r → Ω → ℝ := fun i ω ↦ indFun (ξ i ω)
  have hI_int : ∀ i, P[I i] = P.real {ω | T < μ + ξ i ω} := fun i ↦ by
    rw [show I i = {ω | T < μ + ξ i ω}.indicator (fun _ ↦ (1 : ℝ)) by
        ext ω; simp only [I, indFun, Set.indicator_apply, Set.mem_ofPred_eq],
      integral_indicator₀ (by simpa only [Set.preimage, Set.mem_Ioi] using
        ((hMeas i).const_add μ).nullMeasurable (measurableSet_Ioi (a := T))),
      setIntegral_const, smul_eq_mul, mul_one]
  let Z : Fin r → Ω → ℝ := fun i ω ↦ I i ω - P[I i]
  have hZ_indep : iIndepFun Z P := by
    change iIndepFun (fun i ↦ (fun x ↦ x - P[I i]) ∘ I i) P
    exact (hIndep.comp (fun _ ↦ indFun) fun _ ↦ hindFun_meas).comp
      (fun i (x : ℝ) ↦ x - P[I i]) fun _ ↦ measurable_id.sub measurable_const
  have hsum_sub := HasSubgaussianMGF.sum_of_iIndepFun hZ_indep
    (c := fun _ ↦ ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0)) (s := Finset.univ) fun i _ ↦
      hasSubgaussianMGF_of_mem_Icc (hindFun_meas.comp_aemeasurable (hMeas i))
        (ae_of_all P fun ω ↦ by dsimp only [I, indFun]; split_ifs <;> norm_num)
  have hproxy : (∑ _i : Fin r, (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) = (r : ℝ) / 4 := by
    simp [nsmul_eq_mul]; ring
  have hsymm_Ioi : ∀ (c : ℝ) (i : Fin r), P.real {ω | c < ξ i ω} = P.real {ω | ξ i ω < -c} :=
    fun c i ↦ by
      have hmp : (Measure.map (ξ i) P).real (Set.Ioi c) =
          (Measure.map (-ξ i) P).real (Set.Ioi c) := by rw [hSymm i]
      rw [measureReal_def, Measure.map_apply_of_aemeasurable (hMeas i) measurableSet_Ioi,
        measureReal_def, Measure.map_apply_of_aemeasurable (hMeas i).neg measurableSet_Ioi,
        show (-ξ i) ⁻¹' Set.Ioi c = {ω | ξ i ω < -c} by
          ext ω; simp only [Set.mem_preimage, Set.mem_Ioi, Pi.neg_apply, Set.mem_ofPred_eq]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩] at hmp; exact hmp
  have hcount : ∀ ω, (signExceedCount T (fun i ↦ μ + ξ i ω) : ℝ) = ∑ i : Fin r, I i ω := fun ω ↦ by
    rw [signExceedCount_apply, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [I, indFun]; split_ifs <;> simp
  have hexp_half : Real.exp (-((r : ℝ) * (pGamma - 1 / 2)) ^ 2 / (2 * ((r : ℝ) / 4))) ≤ δ / 2 := by
    have hp_pos : 0 < 2 * (pGamma - 1 / 2) ^ 2 := by
      have : 0 < pGamma - 1 / 2 := sub_pos.mpr hp; positivity
    have hmul := mul_le_mul_of_nonneg_left hr_bound hp_pos.le
    rw [mul_div_cancel₀ _ hp_pos.ne'] at hmul
    rw [show -((r : ℝ) * (pGamma - 1 / 2)) ^ 2 / (2 * ((r : ℝ) / 4)) =
        -(((r : ℝ) * (pGamma - 1 / 2)) ^ 2 / (2 * ((r : ℝ) / 4))) by ring]
    exact exp_neg_le_half_of_log_le hδ₀ (by
      rw [show ((r : ℝ) * (pGamma - 1 / 2)) ^ 2 / (2 * ((r : ℝ) / 4)) =
        2 * (r : ℝ) * (pGamma - 1 / 2) ^ 2 by field_simp [hr_pos.ne']; ring]; linarith)
  have heps_nn : 0 ≤ (r : ℝ) * (pGamma - 1 / 2) := mul_nonneg hr_pos.le (sub_nonneg.mpr hp.le)
  refine ⟨fun hμ ↦ ?_, fun hμ ↦ ?_⟩
  · have hp_ge : ∀ i : Fin r, pGamma ≤ P[I i] := fun i ↦ by
      rw [hI_int i]; have hsymm' := hsymm_Ioi (-γ) i; rw [neg_neg] at hsymm'
      exact (hpGamma i).trans (hsymm'.symm ▸ measureReal_mono fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢; linarith)
    have htail := hsum_sub.neg.measure_ge_le heps_nn
    simp only [Pi.neg_apply] at htail; rw [NNReal.coe_sum, hproxy] at htail
    refine (measureReal_mono fun ω hω ↦ ?_).trans (htail.trans hexp_half)
    simp only [Set.mem_ofPred_eq, hcount ω] at hω ⊢
    have hsum_ge := (by simp : (r : ℝ) * pGamma = ∑ _i : Fin r, pGamma).trans_le
      (Finset.sum_le_sum fun i _ ↦ hp_ge i)
    simp only [Z, Finset.sum_sub_distrib, neg_sub]; linarith
  · have hp_le : ∀ i : Fin r, P[I i] ≤ 1 - pGamma := fun i ↦ by
      rw [hI_int i]
      have hdisj : Disjoint {ω | ξ i ω < -γ} {ω | -γ < ξ i ω} :=
        Set.disjoint_left.mpr fun ω h1 h2 ↦ by simp only [Set.mem_ofPred_eq] at h1 h2; linarith
      have hnull₂ : NullMeasurableSet {ω | -γ < ξ i ω} P := by
        simpa only [Set.preimage, Set.mem_Ioi] using
          (hMeas i).nullMeasurable (measurableSet_Ioi (a := -γ))
      have hunion_le : P.real {ω | ξ i ω < -γ} + P.real {ω | -γ < ξ i ω} ≤ 1 := by
        rw [← measureReal_union₀ hnull₂ hdisj.aedisjoint]; exact measureReal_le_one
      have hsymm' := hsymm_Ioi (-γ) i; rw [neg_neg] at hsymm'
      have hmono : P.real {ω | T < μ + ξ i ω} ≤ P.real {ω | γ < ξ i ω} :=
        measureReal_mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
      linarith [hpGamma i, hsymm_Ioi γ i]
    have htail := hsum_sub.measure_ge_le heps_nn; rw [NNReal.coe_sum, hproxy] at htail
    refine (measureReal_mono fun ω hω ↦ ?_).trans (htail.trans hexp_half)
    simp only [Set.mem_ofPred_eq, hcount ω] at hω ⊢
    have hsum_le : ∑ i : Fin r, P[I i] ≤ (r : ℝ) - (r : ℝ) * pGamma :=
      (Finset.sum_le_sum fun i _ ↦ hp_le i).trans_eq (by simp)
    simp only [Z, Finset.sum_sub_distrib]
    rw [show (r : ℝ) * (pGamma - 1 / 2) = (r : ℝ) * pGamma - (r : ℝ) / 2 by ring]; linarith
end HeavyTailedRegimes
end Papers.arxiv_2607_22211
