module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu, "Auditing
   Combinatorial Randomness from Finite Transcripts", arXiv:2606.22034 (v1),
   https://arxiv.org/abs/2606.22034v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22034.AuditModel

import Mathlib.Probability.Moments.SubGaussian

/-!
# Structured Witness Audits and Exact Monte Carlo Calibration

This module formalizes Theorem 2 (Structured witness audit), the Section 6 structured-witness
sample-complexity bound, and Lemma 1 (Exact Monte Carlo calibration) from Sections 3 and 6 of
Faruk Alpay and Levent Sarioglu, *"Auditing Combinatorial Randomness from Finite Transcripts"*
(`arXiv:2606.22034v1`), on canonical `PMF` draw laws and `Measure.pi` / `Measure.prod` product
probability measures under standard Lean axioms.

## Main declarations

* `witnessNullMean`, `witnessEmpiricalMean`, `structuredWitnessDiscrepancy`, `witnessGap`,
  `witnessThreshold`, `structuredWitnessAuditorGe`, `structuredWitnessAuditorGt`.
* `transcriptProb_empiricalMean_sub_ge_le`, `transcriptProb_expectation_sub_empiricalMean_ge_le`,
  `transcriptProb_abs_empiricalMean_sub_ge_le` (Hoeffding bounds on `transcriptMeasure P n`).
* `isLevelAuditor_structuredWitnessAuditorGe`, `isLevelAuditor_structuredWitnessAuditorGt`,
  `le_rejectionProb_structuredWitnessAuditorGe_of_le_witnessGap`,
  `le_rejectionProb_structuredWitnessAuditorGt_of_le_witnessGap`, `structured_witness_audit`,
  `structured_witness_sample_complexity`, `exists_structured_witness_audit_witness`.
* `mcTupleMeasure`, `mcPairMeasure`, `exactMonteCarloPValue`, `tupleRankPValue`,
  `exact_monte_carlo_calibration_grid`, `exact_monte_carlo_calibration`,
  `uniformDrawLaw_exact_monte_carlo_calibration` (Lemma 1).

## Source correspondence

* `main.tex` (`arXiv:2606.22034v1`): Section 3, Theorem 2
  (lines 228–255) and Lemma 1 (lines 262–278); Section 6, Conclusion (lines 481–484).
* Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2606_22034

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-! ### 1. Structured witness family, empirical discrepancy, witness gap, and threshold -/

/-- Null expectation $\mu_j = \mathbb{E}_U[f_j(X)]$ of witness $j$ under `uniformDrawLaw`. -/
noncomputable def witnessNullMean {m k L : ℕ} (hkm : k ≤ m)
    (f : Fin L → DrawSpace m k → ℝ) (j : Fin L) : ℝ :=
  ∫ S, f j S ∂(uniformDrawLaw m k hkm).toMeasure

theorem witnessNullMean_def {m k L : ℕ} (hkm : k ≤ m)
    (f : Fin L → DrawSpace m k → ℝ) (j : Fin L) :
    witnessNullMean hkm f j = ∫ S, f j S ∂(uniformDrawLaw m k hkm).toMeasure := by rfl

/-- Empirical mean $\frac{1}{n} \sum_{i=0}^{n-1} g(\omega_i)$ along a transcript $\omega$. -/
noncomputable def witnessEmpiricalMean {m k n : ℕ} (g : DrawSpace m k → ℝ)
    (ω : Transcript m k n) : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i)

theorem witnessEmpiricalMean_def {m k n : ℕ} (g : DrawSpace m k → ℝ) (ω : Transcript m k n) :
    witnessEmpiricalMean g ω = (n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) := by rfl

theorem witnessEmpiricalMean_sub_const {m k n : ℕ} (hn : 0 < n) (g : DrawSpace m k → ℝ)
    (c : ℝ) (ω : Transcript m k n) :
    witnessEmpiricalMean g ω - c = (n : ℝ)⁻¹ * ∑ i : Fin n, (g (ω i) - c) := by
  rw [witnessEmpiricalMean_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]

theorem const_sub_witnessEmpiricalMean {m k n : ℕ} (hn : 0 < n) (g : DrawSpace m k → ℝ)
    (c : ℝ) (ω : Transcript m k n) :
    c - witnessEmpiricalMean g ω = (n : ℝ)⁻¹ * ∑ i : Fin n, (c - g (ω i)) := by
  rw [witnessEmpiricalMean_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Empirical discrepancy $D_{\mathcal{F}}(\omega) = \max_j |\hat{\mu}_j(\omega) - \mu_j|$. -/
noncomputable def structuredWitnessDiscrepancy {m k n L : ℕ} [NeZero L] (hkm : k ≤ m)
    (f : Fin L → DrawSpace m k → ℝ) (ω : Transcript m k n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun j : Fin L ↦ |witnessEmpiricalMean (f j) ω - witnessNullMean hkm f j|)

theorem structuredWitnessDiscrepancy_def {m k n L : ℕ} [NeZero L] (hkm : k ≤ m)
    (f : Fin L → DrawSpace m k → ℝ) (ω : Transcript m k n) :
    structuredWitnessDiscrepancy hkm f ω = Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin L ↦ |witnessEmpiricalMean (f j) ω - witnessNullMean hkm f j|) := by rfl

theorem le_structuredWitnessDiscrepancy {m k n L : ℕ} [NeZero L] (hkm : k ≤ m)
    (f : Fin L → DrawSpace m k → ℝ) (ω : Transcript m k n) (j : Fin L) :
    |witnessEmpiricalMean (f j) ω - witnessNullMean hkm f j| ≤
      structuredWitnessDiscrepancy hkm f ω :=
  Finset.le_sup' (fun j : Fin L ↦ |witnessEmpiricalMean (f j) ω - witnessNullMean hkm f j|)
    (Finset.mem_univ j)

theorem structuredWitnessDiscrepancy_nonneg {m k n L : ℕ} [NeZero L] (hkm : k ≤ m)
    (f : Fin L → DrawSpace m k → ℝ) (ω : Transcript m k n) :
    0 ≤ structuredWitnessDiscrepancy hkm f ω :=
  (abs_nonneg _).trans (le_structuredWitnessDiscrepancy hkm f ω 0)

theorem le_structuredWitnessDiscrepancy_iff {m k n L : ℕ} [NeZero L] (hkm : k ≤ m)
    (f : Fin L → DrawSpace m k → ℝ) (ω : Transcript m k n) (t : ℝ) :
    t ≤ structuredWitnessDiscrepancy hkm f ω ↔
      ∃ j : Fin L, t ≤ |witnessEmpiricalMean (f j) ω - witnessNullMean hkm f j| := by
  refine ⟨fun ht ↦ ?_, fun ⟨j, hj⟩ ↦ hj.trans (le_structuredWitnessDiscrepancy hkm f ω j)⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : Fin L ↦ |witnessEmpiricalMean (f j) ω - witnessNullMean hkm f j|)
  exact ⟨j, hj ▸ ht⟩

/-- Witness gap $\Delta_{\mathcal{F}}(P) = \max_j |\mathbb{E}_P[f_j] - \mu_j|$. -/
noncomputable def witnessGap {m k L : ℕ} [NeZero L] (hkm : k ≤ m)
    (f : Fin L → DrawSpace m k → ℝ) (P : PMF (DrawSpace m k)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun j : Fin L ↦ |(∫ S, f j S ∂P.toMeasure) - witnessNullMean hkm f j|)

theorem witnessGap_def {m k L : ℕ} [NeZero L] (hkm : k ≤ m)
    (f : Fin L → DrawSpace m k → ℝ) (P : PMF (DrawSpace m k)) :
    witnessGap hkm f P = Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin L ↦ |(∫ S, f j S ∂P.toMeasure) - witnessNullMean hkm f j|) := by rfl

theorem le_witnessGap {m k L : ℕ} [NeZero L] (hkm : k ≤ m)
    (f : Fin L → DrawSpace m k → ℝ) (P : PMF (DrawSpace m k)) (j : Fin L) :
    |(∫ S, f j S ∂P.toMeasure) - witnessNullMean hkm f j| ≤ witnessGap hkm f P :=
  Finset.le_sup' (fun j : Fin L ↦ |(∫ S, f j S ∂P.toMeasure) - witnessNullMean hkm f j|)
    (Finset.mem_univ j)

theorem witnessGap_nonneg {m k L : ℕ} [NeZero L] (hkm : k ≤ m)
    (f : Fin L → DrawSpace m k → ℝ) (P : PMF (DrawSpace m k)) : 0 ≤ witnessGap hkm f P :=
  (abs_nonneg _).trans (le_witnessGap hkm f P 0)

@[simp, grind =]
theorem witnessGap_uniform {m k L : ℕ} [NeZero L] (hkm : k ≤ m)
    (f : Fin L → DrawSpace m k → ℝ) : witnessGap hkm f (uniformDrawLaw m k hkm) = 0 := by
  rw [witnessGap_def]; simp [witnessNullMean_def]

theorem exists_eq_witnessGap {m k L : ℕ} [NeZero L] (hkm : k ≤ m)
    (f : Fin L → DrawSpace m k → ℝ) (P : PMF (DrawSpace m k)) :
    ∃ j : Fin L, |(∫ S, f j S ∂P.toMeasure) - witnessNullMean hkm f j| = witnessGap hkm f P := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : Fin L ↦ |(∫ S, f j S ∂P.toMeasure) - witnessNullMean hkm f j|)
  exact ⟨j, hj.symm⟩

/-- Critical threshold $\tau_\alpha(L, n, \alpha) = \sqrt{\log(2L/\alpha) / (2n)}$. -/
noncomputable def witnessThreshold (L n : ℕ) (α : ℝ) : ℝ :=
  Real.sqrt (Real.log (2 * (L : ℝ) / α) / (2 * (n : ℝ)))

theorem witnessThreshold_def (L n : ℕ) (α : ℝ) :
    witnessThreshold L n α = Real.sqrt (Real.log (2 * (L : ℝ) / α) / (2 * (n : ℝ))) := by rfl

theorem witnessThreshold_nonneg (L n : ℕ) (α : ℝ) : 0 ≤ witnessThreshold L n α := Real.sqrt_nonneg _

theorem witnessThreshold_sq {L n : ℕ} {α : ℝ} (hα : 0 < α) (hαL : α ≤ 2 * (L : ℝ)) :
    witnessThreshold L n α ^ 2 = Real.log (2 * (L : ℝ) / α) / (2 * (n : ℝ)) := by
  rw [witnessThreshold_def,
    Real.sq_sqrt (div_nonneg (Real.log_nonneg ((one_le_div hα).mpr hαL)) (by positivity))]

/-- Deterministic structured-witness auditor rejecting when $D_{\mathcal{F}} \ge \tau_\alpha$. -/
noncomputable def structuredWitnessAuditorGe {m k n L : ℕ} [NeZero L] (hkm : k ≤ m)
    (f : Fin L → DrawSpace m k → ℝ) (α : ℝ) : TranscriptAuditor m k n :=
  TranscriptAuditor.ofRejectionSet
    {ω : Transcript m k n | witnessThreshold L n α ≤ structuredWitnessDiscrepancy hkm f ω}

theorem structuredWitnessAuditorGe_def {m k n L : ℕ} [NeZero L] (hkm : k ≤ m)
    (f : Fin L → DrawSpace m k → ℝ) (α : ℝ) :
    structuredWitnessAuditorGe (n := n) hkm f α = TranscriptAuditor.ofRejectionSet
      {ω | witnessThreshold L n α ≤ structuredWitnessDiscrepancy hkm f ω} := by rfl

@[simp, grind =]
theorem rejectionProb_structuredWitnessAuditorGe {m k n L : ℕ} [NeZero L] (hkm : k ≤ m)
    (f : Fin L → DrawSpace m k → ℝ) (α : ℝ) (P : PMF (DrawSpace m k)) :
    rejectionProb (structuredWitnessAuditorGe (n := n) hkm f α) P =
      (transcriptMeasure P n).real
        {ω : Transcript m k n | witnessThreshold L n α ≤ structuredWitnessDiscrepancy hkm f ω} :=
  rejectionProb_ofRejectionSet _ P

/-- Deterministic structured-witness auditor rejecting when $D_{\mathcal{F}} > \tau_\alpha$. -/
noncomputable def structuredWitnessAuditorGt {m k n L : ℕ} [NeZero L] (hkm : k ≤ m)
    (f : Fin L → DrawSpace m k → ℝ) (α : ℝ) : TranscriptAuditor m k n :=
  TranscriptAuditor.ofRejectionSet
    {ω : Transcript m k n | witnessThreshold L n α < structuredWitnessDiscrepancy hkm f ω}

theorem structuredWitnessAuditorGt_def {m k n L : ℕ} [NeZero L] (hkm : k ≤ m)
    (f : Fin L → DrawSpace m k → ℝ) (α : ℝ) :
    structuredWitnessAuditorGt (n := n) hkm f α = TranscriptAuditor.ofRejectionSet
      {ω | witnessThreshold L n α < structuredWitnessDiscrepancy hkm f ω} := by rfl

@[simp, grind =]
theorem rejectionProb_structuredWitnessAuditorGt {m k n L : ℕ} [NeZero L] (hkm : k ≤ m)
    (f : Fin L → DrawSpace m k → ℝ) (α : ℝ) (P : PMF (DrawSpace m k)) :
    rejectionProb (structuredWitnessAuditorGt (n := n) hkm f α) P =
      (transcriptMeasure P n).real
        {ω : Transcript m k n | witnessThreshold L n α < structuredWitnessDiscrepancy hkm f ω} :=
  rejectionProb_ofRejectionSet _ P

/-! ### 2. Hoeffding concentration on `transcriptMeasure P n` -/

private lemma hasSubgaussianMGF_centered_of_mem_Icc {m k : ℕ} (P : PMF (DrawSpace m k))
    {g : DrawSpace m k → ℝ} (hg : ∀ S, g S ∈ Set.Icc (0 : ℝ) 1) :
    HasSubgaussianMGF (fun S ↦ g S - ∫ S', g S' ∂P.toMeasure) (1 / 4 : ℝ≥0) P.toMeasure := by
  have hsub := hasSubgaussianMGF_of_mem_Icc (μ := P.toMeasure) (X := g) (a := (0 : ℝ))
    (b := (1 : ℝ)) Measurable.of_discrete.aemeasurable (Filter.Eventually.of_forall hg)
  rwa [show ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) by ext; push_cast; norm_num] at hsub

private lemma transcriptProb_mean_ge_le_of_hasSubgaussianMGF {m k n : ℕ}
    (P : PMF (DrawSpace m k)) {h : DrawSpace m k → ℝ}
    (hh : HasSubgaussianMGF h (1 / 4 : ℝ≥0) P.toMeasure) (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (transcriptMeasure P n).real {ω : Transcript m k n | t ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, h (ω i)} ≤
      Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [transcriptMeasure_def]
  let μ : Measure (Transcript m k n) := Measure.pi (fun _ : Fin n ↦ P.toMeasure)
  have hset : {ω : Transcript m k n | t ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, h (ω i)} =
      {ω | (n : ℝ) * t ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)), h (ω i)} := by
    ext ω; simp only [Set.mem_ofPred_eq]; rw [← div_eq_inv_mul, le_div_iff₀' hn_pos]
  rw [hset]
  have hindep : iIndepFun (fun (i : Fin n) (ω : Transcript m k n) ↦ h (ω i)) μ :=
    iIndepFun_pi (fun _ ↦ Measurable.of_discrete.aemeasurable)
  have hsubG : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasSubgaussianMGF (fun ω : Transcript m k n ↦ h (ω i)) (1 / 4 : ℝ≥0) μ := fun i _ ↦
    HasSubgaussianMGF.of_map (measurable_pi_apply i).aemeasurable
      (((MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P.toMeasure) i).map_eq).symm ▸ hh)
  refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsubG
    (mul_nonneg (Nat.cast_nonneg n) ht)).trans_eq ?_
  congr 1; simp [nsmul_eq_mul]; field_simp [hn_pos.ne']; ring

/-- One-sided Hoeffding upper tail on `transcriptMeasure P n` for $[0, 1]$-valued observables. -/
theorem transcriptProb_empiricalMean_sub_ge_le {m k n : ℕ} (P : PMF (DrawSpace m k))
    {g : DrawSpace m k → ℝ} (hg : ∀ S, g S ∈ Set.Icc (0 : ℝ) 1) (hn : 0 < n) {t : ℝ}
    (ht : 0 ≤ t) :
    (transcriptMeasure P n).real
        {ω : Transcript m k n | t ≤ witnessEmpiricalMean g ω - ∫ S, g S ∂P.toMeasure} ≤
      Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  simp_rw [witnessEmpiricalMean_sub_const hn g (∫ S, g S ∂P.toMeasure)]
  exact transcriptProb_mean_ge_le_of_hasSubgaussianMGF P
    (hasSubgaussianMGF_centered_of_mem_Icc P hg) hn ht

/-- One-sided Hoeffding lower tail on `transcriptMeasure P n` for $[0, 1]$-valued observables. -/
theorem transcriptProb_expectation_sub_empiricalMean_ge_le {m k n : ℕ} (P : PMF (DrawSpace m k))
    {g : DrawSpace m k → ℝ} (hg : ∀ S, g S ∈ Set.Icc (0 : ℝ) 1) (hn : 0 < n) {t : ℝ}
    (ht : 0 ≤ t) :
    (transcriptMeasure P n).real
        {ω : Transcript m k n | t ≤ (∫ S, g S ∂P.toMeasure) - witnessEmpiricalMean g ω} ≤
      Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  simp_rw [const_sub_witnessEmpiricalMean hn g (∫ S, g S ∂P.toMeasure)]
  have hneg : HasSubgaussianMGF (fun S ↦ (∫ S', g S' ∂P.toMeasure) - g S)
      (1 / 4 : ℝ≥0) P.toMeasure := by
    convert (hasSubgaussianMGF_centered_of_mem_Icc P hg).neg using 1; ext S; simp [Pi.neg_apply]
  exact transcriptProb_mean_ge_le_of_hasSubgaussianMGF P hneg hn ht

/-- Two-sided Hoeffding inequality on `transcriptMeasure P n` for $[0, 1]$-valued observables. -/
theorem transcriptProb_abs_empiricalMean_sub_ge_le {m k n : ℕ} (P : PMF (DrawSpace m k))
    {g : DrawSpace m k → ℝ} (hg : ∀ S, g S ∈ Set.Icc (0 : ℝ) 1) (hn : 0 < n) {t : ℝ}
    (ht : 0 ≤ t) :
    (transcriptMeasure P n).real
        {ω : Transcript m k n | t ≤ |witnessEmpiricalMean g ω - ∫ S, g S ∂P.toMeasure|} ≤
      2 * Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  have hunion : {ω : Transcript m k n | t ≤ |witnessEmpiricalMean g ω - ∫ S, g S ∂P.toMeasure|} ⊆
      {ω : Transcript m k n | t ≤ witnessEmpiricalMean g ω - ∫ S, g S ∂P.toMeasure} ∪
        {ω : Transcript m k n | t ≤ (∫ S, g S ∂P.toMeasure) - witnessEmpiricalMean g ω} :=
    fun _ hω ↦ by simp only [Set.mem_ofPred_eq, le_abs, neg_sub] at hω; exact hω
  refine (measureReal_mono hunion).trans ((measureReal_union_le _ _).trans ?_)
  linarith [transcriptProb_empiricalMean_sub_ge_le P hg hn ht,
    transcriptProb_expectation_sub_empiricalMean_ge_le P hg hn ht]

/-! ### 3. Structured witness audit and sample complexity -/

private lemma mul_exp_neg_two_mul_n_mul_sqrt_log_div_sq {n : ℕ} {c p : ℝ} (hn : 0 < n)
    (hc : 0 < c) (hp : 0 < p) (hpc : p ≤ c) :
    c * Real.exp (-2 * (n : ℝ) * Real.sqrt (Real.log (c / p) / (2 * (n : ℝ))) ^ 2) = p := by
  have hsq : Real.sqrt (Real.log (c / p) / (2 * (n : ℝ))) ^ 2 = Real.log (c / p) / (2 * (n : ℝ)) :=
    Real.sq_sqrt (div_nonneg (Real.log_nonneg ((one_le_div hp).mpr hpc)) (by positivity))
  have hexp :
      -2 * (n : ℝ) * Real.sqrt (Real.log (c / p) / (2 * (n : ℝ))) ^ 2 = -Real.log (c / p) := by
    rw [hsq]; field_simp [Nat.cast_ne_zero.mpr hn.ne']
  rw [hexp, Real.exp_neg, Real.exp_log (div_pos hc hp), inv_div]; field_simp [hc.ne']

/-- Union bound over $L$ witnesses under $U^n$:
$\Pr_{U^n}(D_{\mathcal{F}} \ge t) \le 2 L \exp(-2 n t^2)$. -/
theorem uniformDrawLaw_transcriptProb_structuredWitnessDiscrepancy_ge_le
    {m k n L : ℕ} [NeZero L] (hkm : k ≤ m) {f : Fin L → DrawSpace m k → ℝ}
    (hf : ∀ j S, f j S ∈ Set.Icc (0 : ℝ) 1) (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (transcriptMeasure (uniformDrawLaw m k hkm) n).real
      {ω : Transcript m k n | t ≤ structuredWitnessDiscrepancy hkm f ω} ≤
        2 * (L : ℝ) * Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  have hset : {ω : Transcript m k n | t ≤ structuredWitnessDiscrepancy hkm f ω} =
      ⋃ j : Fin L, {ω | t ≤ |witnessEmpiricalMean (f j) ω - witnessNullMean hkm f j|} := by
    ext ω; simp [le_structuredWitnessDiscrepancy_iff]
  rw [hset]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc ∑ j : Fin L, (transcriptMeasure (uniformDrawLaw m k hkm) n).real
          {ω | t ≤ |witnessEmpiricalMean (f j) ω - witnessNullMean hkm f j|}
      ≤ ∑ _j : Fin L, (2 * Real.exp (-2 * (n : ℝ) * t ^ 2)) :=
        Finset.sum_le_sum fun j _ ↦ by
          simpa [witnessNullMean_def] using
            transcriptProb_abs_empiricalMean_sub_ge_le (uniformDrawLaw m k hkm) (hf j) hn ht
    _ = 2 * (L : ℝ) * Real.exp (-2 * (n : ℝ) * t ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Null tail bound with non-strict threshold:
$\Pr_{U^n}(D_{\mathcal{F}} \ge \tau_\alpha) \le \alpha$. -/
theorem uniformDrawLaw_transcriptProb_witnessThreshold_le_structuredWitnessDiscrepancy_le
    {m k n L : ℕ} [NeZero L] (hkm : k ≤ m) {f : Fin L → DrawSpace m k → ℝ}
    (hf : ∀ j S, f j S ∈ Set.Icc (0 : ℝ) 1) (hn : 0 < n) {α : ℝ}
    (hα : 0 < α) (hαL : α ≤ 2 * (L : ℝ)) :
    (transcriptMeasure (uniformDrawLaw m k hkm) n).real
      {ω : Transcript m k n | witnessThreshold L n α ≤ structuredWitnessDiscrepancy hkm f ω} ≤
        α :=
  (uniformDrawLaw_transcriptProb_structuredWitnessDiscrepancy_ge_le hkm hf hn
    (witnessThreshold_nonneg L n α)).trans_eq (by
    rw [witnessThreshold_def]
    exact mul_exp_neg_two_mul_n_mul_sqrt_log_div_sq hn
      (mul_pos two_pos (Nat.cast_pos.mpr (NeZero.pos L))) hα hαL)

/-- Null tail bound with strict threshold:
$\Pr_{U^n}(D_{\mathcal{F}} > \tau_\alpha) \le \alpha$. -/
theorem uniformDrawLaw_transcriptProb_witnessThreshold_lt_structuredWitnessDiscrepancy_le
    {m k n L : ℕ} [NeZero L] (hkm : k ≤ m) {f : Fin L → DrawSpace m k → ℝ}
    (hf : ∀ j S, f j S ∈ Set.Icc (0 : ℝ) 1) (hn : 0 < n) {α : ℝ}
    (hα : 0 < α) (hαL : α ≤ 2 * (L : ℝ)) :
    (transcriptMeasure (uniformDrawLaw m k hkm) n).real
      {ω : Transcript m k n | witnessThreshold L n α < structuredWitnessDiscrepancy hkm f ω} ≤
        α :=
  (measureReal_mono fun _ hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; exact le_of_lt hω).trans
    (uniformDrawLaw_transcriptProb_witnessThreshold_le_structuredWitnessDiscrepancy_le
      hkm hf hn hα hαL)

/-- Level-$\alpha$ control for `structuredWitnessAuditorGe`. -/
theorem isLevelAuditor_structuredWitnessAuditorGe {m k n L : ℕ} [NeZero L] (hkm : k ≤ m)
    {f : Fin L → DrawSpace m k → ℝ} (hf : ∀ j S, f j S ∈ Set.Icc (0 : ℝ) 1)
    (hn : 0 < n) {α : ℝ} (hα : 0 < α) (hαL : α ≤ 2 * (L : ℝ)) :
    IsLevelAuditor hkm (structuredWitnessAuditorGe (n := n) hkm f α) α := by
  rw [isLevelAuditor_iff, rejectionProb_structuredWitnessAuditorGe]
  exact uniformDrawLaw_transcriptProb_witnessThreshold_le_structuredWitnessDiscrepancy_le
    hkm hf hn hα hαL

/-- Level-$\alpha$ control for `structuredWitnessAuditorGt`. -/
theorem isLevelAuditor_structuredWitnessAuditorGt {m k n L : ℕ} [NeZero L] (hkm : k ≤ m)
    {f : Fin L → DrawSpace m k → ℝ} (hf : ∀ j S, f j S ∈ Set.Icc (0 : ℝ) 1)
    (hn : 0 < n) {α : ℝ} (hα : 0 < α) (hαL : α ≤ 2 * (L : ℝ)) :
    IsLevelAuditor hkm (structuredWitnessAuditorGt (n := n) hkm f α) α := by
  rw [isLevelAuditor_iff, rejectionProb_structuredWitnessAuditorGt]
  exact uniformDrawLaw_transcriptProb_witnessThreshold_lt_structuredWitnessDiscrepancy_le
    hkm hf hn hα hαL

/-- Power bound for `structuredWitnessAuditorGt` under the non-strict gap condition
$\Delta_{\mathcal{F}}(P) \ge \tau_\alpha + \sqrt{\log(2/\beta)/(2n)}$. -/
theorem le_rejectionProb_structuredWitnessAuditorGt_of_le_witnessGap
    {m k n L : ℕ} [NeZero L] (hkm : k ≤ m) {f : Fin L → DrawSpace m k → ℝ}
    (hf : ∀ j S, f j S ∈ Set.Icc (0 : ℝ) 1) (P : PMF (DrawSpace m k)) (hn : 0 < n) (α : ℝ)
    {β : ℝ} (hβ : 0 < β) (hβ2 : β ≤ 2)
    (hgap : witnessThreshold L n α + Real.sqrt (Real.log (2 / β) / (2 * (n : ℝ))) ≤
      witnessGap hkm f P) :
    1 - β ≤ rejectionProb (structuredWitnessAuditorGt (n := n) hkm f α) P := by
  rw [rejectionProb_structuredWitnessAuditorGt]
  obtain ⟨jstar, hjstar⟩ := exists_eq_witnessGap hkm f P
  let r := Real.sqrt (Real.log (2 / β) / (2 * (n : ℝ)))
  let E := {ω : Transcript m k n | witnessThreshold L n α < structuredWitnessDiscrepancy hkm f ω}
  have hcompl :
      Eᶜ ⊆ {ω | r ≤ |witnessEmpiricalMean (f jstar) ω - ∫ S, f jstar S ∂P.toMeasure|} := by
    intro ω hω; simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω ⊢
    have hDj := le_structuredWitnessDiscrepancy hkm f ω jstar
    have htri := abs_sub_le (∫ S, f jstar S ∂P.toMeasure) (witnessEmpiricalMean (f jstar) ω)
      (witnessNullMean hkm f jstar)
    rw [hjstar, abs_sub_comm (∫ S, f jstar S ∂P.toMeasure)] at htri; linarith
  have hprob_compl : (transcriptMeasure P n).real Eᶜ ≤ β :=
    (measureReal_mono hcompl).trans
      ((transcriptProb_abs_empiricalMean_sub_ge_le P (hf jstar) hn (Real.sqrt_nonneg _)).trans_eq
        (mul_exp_neg_two_mul_n_mul_sqrt_log_div_sq hn two_pos hβ hβ2))
  have hsum : (transcriptMeasure P n).real E + (transcriptMeasure P n).real Eᶜ = 1 := by
    rw [measureReal_add_measureReal_compl (DiscreteMeasurableSpace.forall_measurableSet E)]; simp
  linarith

/-- Power bound for `structuredWitnessAuditorGe` under the non-strict gap condition
$\Delta_{\mathcal{F}}(P) \ge \tau_\alpha + \sqrt{\log(2/\beta)/(2n)}$. -/
theorem le_rejectionProb_structuredWitnessAuditorGe_of_le_witnessGap
    {m k n L : ℕ} [NeZero L] (hkm : k ≤ m) {f : Fin L → DrawSpace m k → ℝ}
    (hf : ∀ j S, f j S ∈ Set.Icc (0 : ℝ) 1) (P : PMF (DrawSpace m k)) (hn : 0 < n) (α : ℝ)
    {β : ℝ} (hβ : 0 < β) (hβ2 : β ≤ 2)
    (hgap : witnessThreshold L n α + Real.sqrt (Real.log (2 / β) / (2 * (n : ℝ))) ≤
      witnessGap hkm f P) :
    1 - β ≤ rejectionProb (structuredWitnessAuditorGe (n := n) hkm f α) P := by
  refine (le_rejectionProb_structuredWitnessAuditorGt_of_le_witnessGap
    hkm hf P hn α hβ hβ2 hgap).trans ?_
  rw [rejectionProb_structuredWitnessAuditorGt, rejectionProb_structuredWitnessAuditorGe]
  exact measureReal_mono fun _ hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; exact le_of_lt hω

/-- Structured witness audit theorem: level-$\alpha$ control under $U^n$ and power at least
$1 - \beta$ (and advantage at least $1 - \alpha - \beta$) under $P^n$ whenever
$\Delta_{\mathcal{F}}(P) \ge \tau_\alpha + \sqrt{\log(2/\beta)/(2n)}$, for both
`structuredWitnessAuditorGe` and `structuredWitnessAuditorGt`. -/
theorem structured_witness_audit {m k n L : ℕ} [NeZero L] (hkm : k ≤ m)
    {f : Fin L → DrawSpace m k → ℝ} (hf : ∀ j S, f j S ∈ Set.Icc (0 : ℝ) 1)
    (P : PMF (DrawSpace m k)) (hn : 0 < n) {α β : ℝ}
    (hα : 0 < α) (hαL : α ≤ 2 * (L : ℝ)) (hβ : 0 < β) (hβ2 : β ≤ 2) :
    IsLevelAuditor hkm (structuredWitnessAuditorGe (n := n) hkm f α) α ∧
      IsLevelAuditor hkm (structuredWitnessAuditorGt (n := n) hkm f α) α ∧
      (witnessThreshold L n α + Real.sqrt (Real.log (2 / β) / (2 * (n : ℝ))) ≤
          witnessGap hkm f P →
        1 - β ≤ rejectionProb (structuredWitnessAuditorGe (n := n) hkm f α) P ∧
          1 - α - β ≤ auditAdvantage hkm (structuredWitnessAuditorGe (n := n) hkm f α) P) ∧
      (witnessThreshold L n α + Real.sqrt (Real.log (2 / β) / (2 * (n : ℝ))) ≤
          witnessGap hkm f P →
        1 - β ≤ rejectionProb (structuredWitnessAuditorGt (n := n) hkm f α) P ∧
          1 - α - β ≤ auditAdvantage hkm (structuredWitnessAuditorGt (n := n) hkm f α) P) := by
  have hGe := isLevelAuditor_structuredWitnessAuditorGe hkm hf hn hα hαL
  have hGt := isLevelAuditor_structuredWitnessAuditorGt hkm hf hn hα hαL
  refine ⟨hGe, hGt, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hp := le_rejectionProb_structuredWitnessAuditorGe_of_le_witnessGap hkm hf P hn α hβ hβ2 h
    exact ⟨hp, le_auditAdvantage_of_isLevelAuditor hGe hp⟩
  · have hp := le_rejectionProb_structuredWitnessAuditorGt_of_le_witnessGap hkm hf P hn α hβ hβ2 h
    exact ⟨hp, le_auditAdvantage_of_isLevelAuditor hGt hp⟩

/-- Elementary inequality $\tau_\alpha + \sqrt{\log(2/\beta)/(2n)} \le
\sqrt{(\log(2L/\alpha) + \log(2/\beta))/n}$. -/
theorem witnessThreshold_add_sqrt_le_sqrt_add {L n : ℕ} {α β : ℝ}
    (hα : 0 < α) (hαL : α ≤ 2 * (L : ℝ)) (hβ : 0 < β) (hβ2 : β ≤ 2) :
    witnessThreshold L n α + Real.sqrt (Real.log (2 / β) / (2 * (n : ℝ))) ≤
      Real.sqrt ((Real.log (2 * (L : ℝ) / α) + Real.log (2 / β)) / (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [witnessThreshold_def]
  let a := Real.log (2 * (L : ℝ) / α) / (2 * (n : ℝ))
  let b := Real.log (2 / β) / (2 * (n : ℝ))
  have ha : 0 ≤ a := div_nonneg (Real.log_nonneg ((one_le_div hα).mpr hαL)) (by positivity)
  have hb : 0 ≤ b := div_nonneg (Real.log_nonneg ((one_le_div hβ).mpr hβ2)) (by positivity)
  rw [witnessThreshold_def, ← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  have hident :
      (Real.sqrt a + Real.sqrt b) ^ 2 + (Real.sqrt a - Real.sqrt b) ^ 2 = 2 * (a + b) := by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  have h2 : 2 * (a + b) = (Real.log (2 * (L : ℝ) / α) + Real.log (2 / β)) / (n : ℝ) := by
    dsimp [a, b]; ring
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]

/-- Sample-complexity corollary:
$n \ge (\log(2L/\alpha) + \log(2/\beta)) / \Delta_{\mathcal{F}}(P)^2$
guarantees level $\alpha$ and power at least $1 - \beta$. -/
theorem structured_witness_sample_complexity {m k n L : ℕ} [NeZero L] (hkm : k ≤ m)
    {f : Fin L → DrawSpace m k → ℝ} (hf : ∀ j S, f j S ∈ Set.Icc (0 : ℝ) 1)
    (P : PMF (DrawSpace m k)) (hn : 0 < n) {α β : ℝ}
    (hα : 0 < α) (hαL : α ≤ 2 * (L : ℝ)) (hβ : 0 < β) (hβ2 : β ≤ 2)
    (hΔ : 0 < witnessGap hkm f P)
    (hn_sample : (Real.log (2 * (L : ℝ) / α) + Real.log (2 / β)) / witnessGap hkm f P ^ 2 ≤
      (n : ℝ)) :
    IsLevelAuditor hkm (structuredWitnessAuditorGe (n := n) hkm f α) α ∧
      1 - β ≤ rejectionProb (structuredWitnessAuditorGe (n := n) hkm f α) P := by
  have hgap : witnessThreshold L n α + Real.sqrt (Real.log (2 / β) / (2 * (n : ℝ))) ≤
      witnessGap hkm f P := by
    refine (witnessThreshold_add_sqrt_le_sqrt_add hα hαL hβ hβ2).trans ?_
    rw [← Real.sqrt_sq hΔ.le]
    exact Real.sqrt_le_sqrt ((div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
      ((div_le_iff₀' (sq_pos_of_pos hΔ)).mp hn_sample))
  exact ⟨isLevelAuditor_structuredWitnessAuditorGe hkm hf hn hα hαL,
    le_rejectionProb_structuredWitnessAuditorGe_of_le_witnessGap hkm hf P hn α hβ hβ2 hgap⟩

/-! ### 4. Exact Monte Carlo calibration -/

/-- Joint product probability measure $(P_0^n)^{B+1}$ on $(B + 1)$-tuples of transcripts. -/
noncomputable def mcTupleMeasure {m k : ℕ} (P₀ : PMF (DrawSpace m k)) (n B : ℕ) :
    Measure (Fin (B + 1) → Transcript m k n) :=
  Measure.pi (fun _ : Fin (B + 1) ↦ transcriptMeasure P₀ n)

theorem mcTupleMeasure_def {m k : ℕ} (P₀ : PMF (DrawSpace m k)) (n B : ℕ) :
    mcTupleMeasure P₀ n B = Measure.pi (fun _ : Fin (B + 1) ↦ transcriptMeasure P₀ n) := by rfl

instance instIsProbabilityMeasureMcTupleMeasure {m k : ℕ} (P₀ : PMF (DrawSpace m k)) (n B : ℕ) :
    IsProbabilityMeasure (mcTupleMeasure P₀ n B) := by rw [mcTupleMeasure_def]; infer_instance

/-- Joint product probability measure $P_0^n \otimes (P_0^n)^B$ on observed and replicate pairs. -/
noncomputable def mcPairMeasure {m k : ℕ} (P₀ : PMF (DrawSpace m k)) (n B : ℕ) :
    Measure (Transcript m k n × (Fin B → Transcript m k n)) :=
  (transcriptMeasure P₀ n).prod (Measure.pi (fun _ : Fin B ↦ transcriptMeasure P₀ n))

theorem mcPairMeasure_def {m k : ℕ} (P₀ : PMF (DrawSpace m k)) (n B : ℕ) :
    mcPairMeasure P₀ n B =
      (transcriptMeasure P₀ n).prod (Measure.pi (fun _ : Fin B ↦ transcriptMeasure P₀ n)) := by rfl

instance instIsProbabilityMeasureMcPairMeasure {m k : ℕ} (P₀ : PMF (DrawSpace m k)) (n B : ℕ) :
    IsProbabilityMeasure (mcPairMeasure P₀ n B) := by rw [mcPairMeasure_def]; infer_instance

theorem mcTupleMeasure_real_singleton {m k n B : ℕ} (P₀ : PMF (DrawSpace m k))
    (z : Fin (B + 1) → Transcript m k n) :
    (mcTupleMeasure P₀ n B).real {z} =
      ∏ i : Fin (B + 1), (transcriptMeasure P₀ n).real {z i} := by
  have hsing : ({z} : Set (Fin (B + 1) → Transcript m k n)) =
      Set.univ.pi (fun i : Fin (B + 1) ↦ {z i}) := by ext z'; simp [funext_iff]
  rw [mcTupleMeasure_def, Measure.real, hsing, Measure.pi_pi, ENNReal.toReal_prod]; rfl

@[simp, grind =]
theorem mcPairMeasure_real_singleton {m k n B : ℕ} (P₀ : PMF (DrawSpace m k))
    (p : Transcript m k n × (Fin B → Transcript m k n)) :
    (mcPairMeasure P₀ n B).real {p} = (mcTupleMeasure P₀ n B).real {Fin.cons p.1 p.2} := by
  have hprod : ({p} : Set (Transcript m k n × (Fin B → Transcript m k n))) =
      {p.1} ×ˢ Set.univ.pi (fun b : Fin B ↦ {p.2 b}) := by
    ext ⟨ω, ω₀⟩; simp [funext_iff, Prod.ext_iff]
  rw [mcPairMeasure_def, Measure.real, hprod, Measure.prod_prod, Measure.pi_pi,
    ENNReal.toReal_mul, ENNReal.toReal_prod, mcTupleMeasure_real_singleton, Fin.prod_univ_succ]
  simp [Measure.real]

@[simp, grind =]
theorem mcTupleMeasure_real_singleton_comp_perm {m k n B : ℕ} (P₀ : PMF (DrawSpace m k))
    (z : Fin (B + 1) → Transcript m k n) (σ : Equiv.Perm (Fin (B + 1))) :
    (mcTupleMeasure P₀ n B).real {z ∘ σ} = (mcTupleMeasure P₀ n B).real {z} := by
  simp only [mcTupleMeasure_real_singleton, Function.comp_apply]
  exact Equiv.prod_comp σ (fun i ↦ (transcriptMeasure P₀ n).real {z i})

private lemma measureReal_eq_sum_fintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (E : Set α) :
    μ.real E = (by classical exact ∑ a ∈ Finset.univ.filter (· ∈ E), μ.real {a}) := by
  classical
  have h1 : μ.real E = ∫ a, E.indicator (fun _ ↦ (1 : ℝ)) a ∂μ := by
    rw [integral_indicator (DiscreteMeasurableSpace.forall_measurableSet E), setIntegral_const,
      smul_eq_mul, mul_one]
  rw [h1, integral_fintype Integrable.of_finite, Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ E <;> simp [ha]

theorem mcTupleMeasure_real_eq_sum {m k n B : ℕ} (P₀ : PMF (DrawSpace m k))
    (E : Set (Fin (B + 1) → Transcript m k n)) :
    (mcTupleMeasure P₀ n B).real E =
      (by classical exact ∑ z ∈ Finset.univ.filter (· ∈ E), (mcTupleMeasure P₀ n B).real {z}) :=
  measureReal_eq_sum_fintype _ E

theorem sum_mcTupleMeasure_real_singleton {m k n B : ℕ} (P₀ : PMF (DrawSpace m k)) :
    ∑ z : Fin (B + 1) → Transcript m k n, (mcTupleMeasure P₀ n B).real {z} = 1 := by
  simp

theorem mcPairMeasure_real_eq_sum {m k n B : ℕ} (P₀ : PMF (DrawSpace m k))
    (E : Set (Transcript m k n × (Fin B → Transcript m k n))) :
    (mcPairMeasure P₀ n B).real E =
      (by classical exact
        ∑ p ∈ Finset.univ.filter (· ∈ E), (mcTupleMeasure P₀ n B).real {Fin.cons p.1 p.2}) := by
  classical
  simpa [mcPairMeasure_real_singleton] using measureReal_eq_sum_fintype (mcPairMeasure P₀ n B) E

/-- The $+1$-adjusted exact Monte Carlo rank $p$-value
$\hat{p}(T; \omega_{\mathrm{obs}}, \omega_0) =
\frac{1 + \sum_{b=1}^B \mathbf{1}\{T(\omega_0^{(b)}) \ge T(\omega_{\mathrm{obs}})\}}{B + 1}$. -/
noncomputable def exactMonteCarloPValue {m k n B : ℕ} (T : Transcript m k n → ℝ)
    (ω_obs : Transcript m k n) (ω₀ : Fin B → Transcript m k n) : ℝ := by
  classical exact
    ((1 + (Finset.univ.filter fun b : Fin B ↦ T ω_obs ≤ T (ω₀ b)).card : ℕ) : ℝ) /
      ((B + 1 : ℕ) : ℝ)

theorem exactMonteCarloPValue_def {m k n B : ℕ} (T : Transcript m k n → ℝ)
    (ω_obs : Transcript m k n) (ω₀ : Fin B → Transcript m k n) :
    exactMonteCarloPValue T ω_obs ω₀ = (by classical exact
      ((1 + (Finset.univ.filter fun b : Fin B ↦ T ω_obs ≤ T (ω₀ b)).card : ℕ) : ℝ) /
        ((B + 1 : ℕ) : ℝ)) := by rfl

theorem inv_succ_le_exactMonteCarloPValue {m k n B : ℕ} (T : Transcript m k n → ℝ)
    (ω_obs : Transcript m k n) (ω₀ : Fin B → Transcript m k n) :
    (((B + 1 : ℕ) : ℝ))⁻¹ ≤ exactMonteCarloPValue T ω_obs ω₀ := by
  classical rw [exactMonteCarloPValue_def, ← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right 1 _) (by positivity)

theorem exactMonteCarloPValue_le_one {m k n B : ℕ} (T : Transcript m k n → ℝ)
    (ω_obs : Transcript m k n) (ω₀ : Fin B → Transcript m k n) :
    exactMonteCarloPValue T ω_obs ω₀ ≤ 1 := by
  classical rw [exactMonteCarloPValue_def, div_le_one (by positivity)]
  have hcard : (Finset.univ.filter fun b : Fin B ↦ T ω_obs ≤ T (ω₀ b)).card ≤ B := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin B)) _
  exact_mod_cast (by omega :
    1 + (Finset.univ.filter fun b : Fin B ↦ T ω_obs ≤ T (ω₀ b)).card ≤ B + 1)

theorem exactMonteCarloPValue_mem_Icc {m k n B : ℕ} (T : Transcript m k n → ℝ)
    (ω_obs : Transcript m k n) (ω₀ : Fin B → Transcript m k n) :
    exactMonteCarloPValue T ω_obs ω₀ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(by positivity : (0 : ℝ) ≤ (((B + 1 : ℕ) : ℝ))⁻¹).trans
    (inv_succ_le_exactMonteCarloPValue T ω_obs ω₀), exactMonteCarloPValue_le_one T ω_obs ω₀⟩

/-- Rank $p$-value $\hat{p}_i(T; z) = \frac{\#\{j : T(z_j) \ge T(z_i)\}}{B + 1}$ in a tuple. -/
noncomputable def tupleRankPValue {m k n B : ℕ} (T : Transcript m k n → ℝ)
    (z : Fin (B + 1) → Transcript m k n) (i : Fin (B + 1)) : ℝ := by
  classical exact
    ((Finset.univ.filter fun j : Fin (B + 1) ↦ T (z i) ≤ T (z j)).card : ℝ) / ((B + 1 : ℕ) : ℝ)

theorem tupleRankPValue_def {m k n B : ℕ} (T : Transcript m k n → ℝ)
    (z : Fin (B + 1) → Transcript m k n) (i : Fin (B + 1)) :
    tupleRankPValue T z i = (by classical exact
      ((Finset.univ.filter fun j : Fin (B + 1) ↦ T (z i) ≤ T (z j)).card : ℝ) /
        ((B + 1 : ℕ) : ℝ)) := by rfl

theorem exactMonteCarloPValue_eq_tupleRankPValue_zero {m k n B : ℕ}
    (T : Transcript m k n → ℝ) (ω_obs : Transcript m k n) (ω₀ : Fin B → Transcript m k n) :
    exactMonteCarloPValue T ω_obs ω₀ = tupleRankPValue T (Fin.cons ω_obs ω₀) 0 := by
  classical rw [exactMonteCarloPValue_def, tupleRankPValue_def]; congr 2; symm
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]; simp

theorem tupleRankPValue_comp_perm {m k n B : ℕ} (T : Transcript m k n → ℝ)
    (z : Fin (B + 1) → Transcript m k n) (σ : Equiv.Perm (Fin (B + 1))) (i : Fin (B + 1)) :
    tupleRankPValue T (z ∘ σ) i = tupleRankPValue T z (σ i) := by
  classical rw [tupleRankPValue_def, tupleRankPValue_def]; congr 2
  simp only [Finset.card_filter, Function.comp_apply]
  exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl

theorem tupleRankPValue_comp_swap {m k n B : ℕ} (T : Transcript m k n → ℝ)
    (z : Fin (B + 1) → Transcript m k n) (i : Fin (B + 1)) :
    tupleRankPValue T (z ∘ Equiv.swap 0 i) 0 = tupleRankPValue T z i := by
  rw [tupleRankPValue_comp_perm, Equiv.swap_apply_left]

/-- Deterministic tie-safe rank count bound: at most $\lfloor \alpha(B + 1) \rfloor$ coordinates
satisfy $\hat{p}_i(T; z) \le \alpha$. -/
theorem card_tupleRankPValue_le_natFloor {m k n B : ℕ} (T : Transcript m k n → ℝ)
    (z : Fin (B + 1) → Transcript m k n) {α : ℝ} (hα : 0 ≤ α) :
    (by classical exact
      (Finset.univ.filter fun i : Fin (B + 1) ↦ tupleRankPValue T z i ≤ α).card) ≤
      ⌊α * ((B + 1 : ℕ) : ℝ)⌋₊ := by
  classical
  have hpos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
  let S := Finset.univ.filter fun i : Fin (B + 1) ↦ tupleRankPValue T z i ≤ α
  suffices hreal : (S.card : ℝ) ≤ α * ((B + 1 : ℕ) : ℝ) from Nat.le_floor hreal
  rcases S.eq_empty_or_nonempty with hS | hS
  · simpa [hS] using mul_nonneg hα hpos.le
  · obtain ⟨i₀, hi₀S, hi₀_min⟩ := S.exists_min_image (fun i ↦ T (z i)) hS
    have hsub : S ⊆ Finset.univ.filter fun j : Fin (B + 1) ↦ T (z i₀) ≤ T (z j) := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hi₀_min j hj
    have hi₀_le : tupleRankPValue T z i₀ ≤ α := (Finset.mem_filter.mp hi₀S).2
    rw [tupleRankPValue_def, div_le_iff₀ hpos] at hi₀_le
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hi₀_le

/-- Exact Monte Carlo calibration (discrete grid bound):
$\Pr_{(P_0^n)^{B+1}}(\hat{p}(T; \omega_{\mathrm{obs}}, \omega_0) \le \alpha)
\le \lfloor \alpha (B + 1) \rfloor / (B + 1)$. -/
theorem exact_monte_carlo_calibration_grid {m k n B : ℕ} (P₀ : PMF (DrawSpace m k))
    (T : Transcript m k n → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (mcPairMeasure P₀ n B).real
      {p : Transcript m k n × (Fin B → Transcript m k n) |
        exactMonteCarloPValue T p.1 p.2 ≤ α} ≤
      (⌊α * ((B + 1 : ℕ) : ℝ)⌋₊ : ℝ) / ((B + 1 : ℕ) : ℝ) := by
  classical
  let w : (Fin (B + 1) → Transcript m k n) → ℝ := fun z ↦ (mcTupleMeasure P₀ n B).real {z}
  let e : Transcript m k n × (Fin B → Transcript m k n) ≃ (Fin (B + 1) → Transcript m k n) :=
    ⟨fun p ↦ Fin.cons p.1 p.2, fun z ↦ (z 0, Fin.tail z), fun ⟨_, _⟩ ↦ by simp, Fin.cons_self_tail⟩
  have hpair_eq : (mcPairMeasure P₀ n B).real {p | exactMonteCarloPValue T p.1 p.2 ≤ α} =
      ∑ z, if tupleRankPValue T z 0 ≤ α then w z else 0 := by
    rw [mcPairMeasure_real_eq_sum, Finset.sum_filter]
    exact Fintype.sum_equiv e _ _ fun _ ↦ by
      simp [e, w, exactMonteCarloPValue_eq_tupleRankPValue_zero]
  have hswap_eq : ∀ i : Fin (B + 1), (∑ z, if tupleRankPValue T z 0 ≤ α then w z else 0) =
      ∑ z, if tupleRankPValue T z i ≤ α then w z else 0 := fun i ↦ by
    refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ ↦ Transcript m k n) (Equiv.swap 0 i))
      _ _ fun z ↦ ?_
    change (if tupleRankPValue T z 0 ≤ α then w z else 0) =
      if tupleRankPValue T (z ∘ Equiv.swap 0 i) i ≤ α then w (z ∘ Equiv.swap 0 i) else 0
    rw [tupleRankPValue_comp_perm, Equiv.swap_apply_right]; simp [w]
  rw [hpair_eq, le_div_iff₀ (by positivity)]
  calc (∑ z, if tupleRankPValue T z 0 ≤ α then w z else 0) * ((B + 1 : ℕ) : ℝ)
      = ∑ i : Fin (B + 1), ∑ z, if tupleRankPValue T z i ≤ α then w z else 0 := by
        simp_rw [← hswap_eq]; simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ z, w z * ((Finset.univ.filter fun i ↦ tupleRankPValue T z i ≤ α).card : ℝ) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    _ ≤ ∑ z, w z * (⌊α * ((B + 1 : ℕ) : ℝ)⌋₊ : ℝ) := Finset.sum_le_sum fun z _ ↦
        mul_le_mul_of_nonneg_left (by exact_mod_cast card_tupleRankPValue_le_natFloor T z hα)
          measureReal_nonneg
    _ = (⌊α * ((B + 1 : ℕ) : ℝ)⌋₊ : ℝ) := by rw [← Finset.sum_mul]; simp [w]

/-- Exact Monte Carlo calibration under any i.i.d. null law $P_0^n$:
$\Pr_{(P_0^n)^{B+1}}(\hat{p}(T; \omega_{\mathrm{obs}}, \omega_0) \le \alpha) \le \alpha$. -/
theorem exact_monte_carlo_calibration {m k n B : ℕ} (P₀ : PMF (DrawSpace m k))
    (T : Transcript m k n → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (mcPairMeasure P₀ n B).real {p | exactMonteCarloPValue T p.1 p.2 ≤ α} ≤ α :=
  (exact_monte_carlo_calibration_grid P₀ T hα).trans
    ((div_le_iff₀ (by positivity)).mpr (Nat.floor_le (mul_nonneg hα (by positivity))))

/-- Exact Monte Carlo calibration under the uniform null $H_0 = U^n$ for $\alpha \in [0, 1]$. -/
theorem uniformDrawLaw_exact_monte_carlo_calibration {m k n B : ℕ} (hkm : k ≤ m)
    (T : Transcript m k n → ℝ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (mcPairMeasure (uniformDrawLaw m k hkm) n B).real {p | exactMonteCarloPValue T p.1 p.2 ≤ α} ≤
      α :=
  exact_monte_carlo_calibration (uniformDrawLaw m k hkm) T hα.1

/-! ### 5. Intended-domain non-vacuity witness -/

private lemma integral_incidenceVec_uniformDrawLaw_eq {m k : ℕ} (hkm : k ≤ m) (hm : 0 < m)
    (i₀ : Fin m) :
    ∫ S, incidenceVec S i₀ ∂(uniformDrawLaw m k hkm).toMeasure = (k : ℝ) / (m : ℝ) := by
  have hconst : ∀ i : Fin m, ∫ S, incidenceVec S i ∂(uniformDrawLaw m k hkm).toMeasure =
      ∫ S, incidenceVec S i₀ ∂(uniformDrawLaw m k hkm).toMeasure := fun i ↦ by
    let σ := Equiv.swap i₀ i
    let e : DrawSpace m k ≃ DrawSpace m k :=
      ⟨fun S ↦ ⟨S.1.map σ.toEmbedding, by simp [S.2]⟩,
        fun S ↦ ⟨S.1.map σ.toEmbedding, by simp [S.2]⟩,
        fun _ ↦ by ext; simp [σ], fun _ ↦ by ext; simp [σ]⟩
    rw [integral_pmf_toMeasure, integral_pmf_toMeasure]
    refine (Fintype.sum_equiv e _ _ fun S ↦ ?_).symm
    rw [uniformDrawLaw_apply_toReal, uniformDrawLaw_apply_toReal]; congr 1
    simp [incidenceVec_def, e, σ]
  have hsum :
      ∑ i : Fin m, ∫ S, incidenceVec S i ∂(uniformDrawLaw m k hkm).toMeasure = (k : ℝ) := by
    simp_rw [integral_pmf_toMeasure]; rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_incidenceVec, ← Finset.sum_mul, sum_pmf_toReal, one_mul]
  simp_rw [hconst] at hsum; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  rw [eq_div_iff (Nat.cast_ne_zero.mpr hm.ne'), mul_comm]; exact hsum

/-- Intended-domain non-vacuity witness for `structured_witness_audit` on $\Omega_{50,5}$ at
$\alpha = 1/20$ and $\beta = 1/10$: there exist $L \ge 1$, a $[0, 1]$-valued witness family $f$,
a non-uniform law $P \in \mathrm{PMF}(\Omega_{50,5})$, and $n > 0$ jointly satisfying every
hypothesis of `structured_witness_audit` with positive witness gap and power $\ge 9/10$. -/
theorem exists_structured_witness_audit_witness :
    ∃ (L : ℕ) (_ : NeZero L) (f : Fin L → DrawSpace 50 5 → ℝ)
      (P : PMF (DrawSpace 50 5)) (n : ℕ),
      let hkm : 5 ≤ 50 := by decide
      (∀ j S, f j S ∈ Set.Icc (0 : ℝ) 1) ∧ P ≠ uniformDrawLaw 50 5 hkm ∧ 0 < n ∧
      (1 / 20 : ℝ) ≤ 2 * (L : ℝ) ∧ 0 < witnessGap hkm f P ∧
      witnessThreshold L n (1 / 20) +
        Real.sqrt (Real.log (2 / (1 / 10 : ℝ)) / (2 * (n : ℝ))) ≤ witnessGap hkm f P ∧
      IsLevelAuditor hkm (structuredWitnessAuditorGe (n := n) hkm f (1 / 20)) (1 / 20) ∧
      IsLevelAuditor hkm (structuredWitnessAuditorGt (n := n) hkm f (1 / 20)) (1 / 20) ∧
      1 - (1 / 10 : ℝ) ≤ rejectionProb (structuredWitnessAuditorGe (n := n) hkm f (1 / 20)) P ∧
      1 - (1 / 10 : ℝ) ≤ rejectionProb (structuredWitnessAuditorGt (n := n) hkm f (1 / 20)) P := by
  let hkm : 5 ≤ 50 := by decide
  let S₀ : DrawSpace 50 5 := ⟨{0, 1, 2, 3, 4}, by decide⟩
  let f : Fin 1 → DrawSpace 50 5 → ℝ := fun _ S ↦ incidenceVec S 0
  let P : PMF (DrawSpace 50 5) := PMF.pure S₀
  have hf : ∀ j S, f j S ∈ Set.Icc (0 : ℝ) 1 := fun _ S ↦ incidenceVec_mem_Icc S 0
  have hμ : witnessNullMean hkm f 0 = (1 / 10 : ℝ) := by
    rw [witnessNullMean_def]
    simpa [f] using (integral_incidenceVec_uniformDrawLaw_eq hkm (by decide) 0).trans
      (by norm_num : ((5 : ℕ) : ℝ) / ((50 : ℕ) : ℝ) = 1 / 10)
  have hEP : ∫ S, f 0 S ∂P.toMeasure = 1 := by
    rw [show P.toMeasure = Measure.dirac S₀ from PMF.toMeasure_pure S₀, integral_dirac]
    simp [f, incidenceVec_def, S₀]
  have hgap_eq : witnessGap hkm f P = (9 / 10 : ℝ) := by
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by decide
    rw [witnessGap_def]; simp only [huniv, Finset.sup'_singleton, hEP, hμ]; norm_num
  have hPne : P ≠ uniformDrawLaw 50 5 hkm := fun hEq ↦ by
    have h0 := witnessGap_uniform hkm f; rw [← hEq, hgap_eq] at h0; norm_num at h0
  have hgap_le : witnessThreshold 1 1000 (1 / 20) +
      Real.sqrt (Real.log (2 / (1 / 10 : ℝ)) / (2 * (1000 : ℝ))) ≤ witnessGap hkm f P := by
    refine (witnessThreshold_add_sqrt_le_sqrt_add (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).trans ?_
    rw [hgap_eq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)]
    refine Real.sqrt_le_sqrt ?_
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 * ((1 : ℕ) : ℝ) / (1 / 20))
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / (1 / 10)); linarith
  have haudit := structured_witness_audit (n := 1000) hkm hf P (by decide : 0 < 1000)
    (α := (1 / 20 : ℝ)) (β := (1 / 10 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨1, inferInstance, f, P, 1000, hf, hPne, by decide, by norm_num, by rw [hgap_eq]; norm_num,
    hgap_le, haudit.1, haudit.2.1, (haudit.2.2.1 hgap_le).1, (haudit.2.2.2 hgap_le).1⟩

end Papers.arxiv_2606_22034
