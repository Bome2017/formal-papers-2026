module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbiao Wang, Yuxuan Du, Dacheng Tao,
   "Learnable yet not simulable: a quantum resource theory of learning models",
   arXiv:2608.02325, https://arxiv.org/abs/2608.02325. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.Coin
public import Papers.arxiv_2608_02325.Defs
public import Papers.arxiv_2608_02325.QuantumSampler

import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DSE-Guided Classical Surrogate and Prediction Error Bound (`arXiv:2608.02325`)

This module formalizes Section 2.2 (Eq. (7), `eq:kernel_ML`) and Theorem 2
(`mt:thm:prediction_error_bound`) of `arXiv:2608.02325`, together with the constant-surrogate
remark (L321) and the shared $m$-shot incoherent quantum measurement model reused in Lemma 1.

## Main definitions

* `Papers.arxiv_2608_02325.heavySet`, `heavyModes`: entropy-controlled heavy frequency modes
  $\Lambda_{\mathrm{heavy}}(\eta) = \{\bomega : p(\bomega) \ge 2^{-M/\eta}\}$.
* `Papers.arxiv_2608_02325.modePMF`, `observedModes`: mode distribution $p(\bomega)$ and the
  set $\Lambda_{\mathsf q}$ of distinct observed modes from $m_f$ independent draws.
* `Papers.arxiv_2608_02325.shotBit`, `shotOutcome`, `mShotLabel`, `singleSampleMeasure`,
  `trainingMeasure`: genuine $m$-shot incoherent $\pm 1$ measurement model on
  $\bx^{(i)} \sim [-\pi, \pi]^d$.
* `Papers.arxiv_2608_02325.partialTrigKernel`, `kernelSurrogate`: partial
  trigonometric-monomial kernel $\kappa_{\mathsf q}$ and classical surrogate $h_{\mathsf q}$
  (Eq. (7)).

## Main results

* `heavySet_card_le`, `heavySet_tail_le`: cardinality $|\Lambda_{\mathrm{heavy}}| \le 2^{M/\eta}$
  and tail-weight bound $\le \eta$.
* `mode_coverage_prob_ge`: $m_f \ge 2^{2\nu_f \mathcal{M}_\lambda/\epsilon}
  (\frac{2\nu_f \mathcal{M}_\lambda}{\epsilon}\ln 2 + \ln\frac{2}{\delta})$ draws cover all
  heavy modes with probability $\ge 1 - \delta/2$.
* `expected_risk_kernelSurrogate_le`: exact cancellation of $2^{\|\bomega\|_0}$ giving
  $\mathbb{E}_{\mathcal{T}}[\mathsf{R}(h_{\mathsf q})] \le \mathrm{trunc}(\Lambda_{\mathsf q})
  + d_{\mathsf q} / n$.
* `theorem_prediction_error_bound`: full Theorem 2 (`mt:thm:prediction_error_bound`) combining
  quantum mode sampling, amplitude-amplified runtime, mode coverage, and $n \ge 4 d_{\mathsf q} /
  (\epsilon \delta)$ prediction-error guarantee.
* `trivial_zero_surrogate_risk`: Remark (L321) for $\nu_f \le \epsilon$.
* `witness_theorem_prediction_error_bound`: unconditional non-degenerate joint-hypothesis witness.
-/

public section

namespace Papers.arxiv_2608_02325

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-! ### 1. Heavy-mode truncation from Shannon entropy -/

/-- The heavy-support finset $\{i : w_i / Z \ge 2^{-M / \eta}\}$ for a finite weight vector `w`. -/
noncomputable def heavySet {ι : Type*} [Fintype ι] (w : ι → ℝ) (M η : ℝ) : Finset ι :=
  Finset.univ.filter fun i => (2 : ℝ) ^ (-(M / η)) ≤ w i / ∑ j : ι, w j

/-- Cardinality bound on heavy elements: $|S| \le 2^{M / \eta}$. -/
theorem heavySet_card_le {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hZ : 0 < ∑ j : ι, w j) (M η : ℝ) :
    ((heavySet w M η).card : ℝ) ≤ (2 : ℝ) ^ (M / η) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (M / η) := Real.rpow_pos_of_pos two_pos _
  have hmul_le : ((heavySet w M η).card : ℝ) * (2 : ℝ) ^ (-(M / η)) ≤ 1 := by
    calc
      ((heavySet w M η).card : ℝ) * (2 : ℝ) ^ (-(M / η))
        = ∑ _i ∈ heavySet w M η, (2 : ℝ) ^ (-(M / η)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ heavySet w M η, w i / ∑ j : ι, w j :=
          Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i : ι, w i / ∑ j : ι, w j :=
          Finset.sum_le_univ_sum_of_nonneg fun i => div_nonneg (hw i) hZ.le
      _ = 1 := by rw [← Finset.sum_div, div_self hZ.ne']
  have hmul := mul_le_mul_of_nonneg_right hmul_le h2pos.le
  rw [one_mul, mul_assoc, Real.rpow_neg two_pos.le, inv_mul_cancel₀ h2pos.ne', mul_one] at hmul
  exact hmul

/-- Tail-probability bound outside `heavySet`: $\sum_{i \notin S} p_i \le \eta$ whenever
$S^{(1)}(w) \le M$ (valid for all $M \ge 0$ and $\eta > 0$). -/
theorem heavySet_tail_le {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hZ : 0 < ∑ j : ι, w j) {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η)
    (hH : renyiEntropy 1 w ≤ M) :
    ∑ i ∈ (heavySet w M η)ᶜ, (w i / ∑ j : ι, w j) ≤ η := by
  let Z := ∑ j : ι, w j
  let p : ι → ℝ := fun i => w i / Z
  have hp0 : ∀ i, 0 ≤ p i := fun i => div_nonneg (hw i) hZ.le
  have hp1 : ∀ i, p i ≤ 1 := fun i =>
    (div_le_one hZ).mpr (Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i))
  have hterm_nn : ∀ i, 0 ≤ -(p i * Real.logb 2 (p i)) := fun i =>
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hp0 i)
      (Real.logb_nonpos one_lt_two (hp0 i) (hp1 i)))
  have hH_eq : renyiEntropy 1 w = ∑ i : ι, -(p i * Real.logb 2 (p i)) := by
    rw [renyiEntropy_one_of_sum_pos hZ, ← Finset.sum_neg_distrib]
  rcases eq_or_lt_of_le hM with rfl | hMpos
  · have hsum_le0 : ∑ i : ι, -(p i * Real.logb 2 (p i)) ≤ 0 := by rwa [← hH_eq]
    have hsum_eq0 : ∑ i : ι, -(p i * Real.logb 2 (p i)) = 0 :=
      le_antisymm hsum_le0 (Finset.sum_nonneg fun i _ => hterm_nn i)
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm_nn i).mp hsum_eq0
    have hzero : ∀ i ∈ (heavySet w 0 η)ᶜ, p i = 0 := by
      intro i hi
      have hnot : ¬(1 ≤ p i) := by
        have hmem := Finset.mem_compl.mp hi
        simpa [heavySet, p, Z] using hmem
      have hlt1 : p i < 1 := lt_of_not_ge hnot
      by_contra hne
      have hpos : 0 < p i := lt_of_le_of_ne (hp0 i) (Ne.symm hne)
      have hlog_neg : Real.logb 2 (p i) < 0 := Real.logb_neg one_lt_two hpos hlt1
      have hpos_term : 0 < -(p i * Real.logb 2 (p i)) := by nlinarith
      linarith [hall0 i (Finset.mem_univ i)]
    have hsum_tail : ∑ i ∈ (heavySet w 0 η)ᶜ, p i = 0 := Finset.sum_eq_zero hzero
    linarith [hsum_tail]
  · have hMη_pos : 0 < M / η := div_pos hMpos hη
    have hpt : ∀ i ∈ (heavySet w M η)ᶜ, (M / η) * p i ≤ -(p i * Real.logb 2 (p i)) := by
      intro i hi
      rcases eq_or_lt_of_le (hp0 i) with h0 | hpos
      · rw [← h0]; simp
      · have hlt : p i < (2 : ℝ) ^ (-(M / η)) := by
          have hmem := Finset.mem_compl.mp hi
          exact lt_of_not_ge (by simpa [heavySet, p, Z] using hmem)
        have hlog : Real.logb 2 (p i) ≤ -(M / η) := by
          have h := Real.logb_le_logb_of_le one_lt_two hpos hlt.le
          rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
        nlinarith
    have hbound : (M / η) * ∑ i ∈ (heavySet w M η)ᶜ, p i ≤ M := by
      calc
        (M / η) * ∑ i ∈ (heavySet w M η)ᶜ, p i
          = ∑ i ∈ (heavySet w M η)ᶜ, (M / η) * p i := Finset.mul_sum _ _ _
        _ ≤ ∑ i ∈ (heavySet w M η)ᶜ, -(p i * Real.logb 2 (p i)) := Finset.sum_le_sum hpt
        _ ≤ ∑ i : ι, -(p i * Real.logb 2 (p i)) :=
            Finset.sum_le_univ_sum_of_nonneg hterm_nn
        _ = renyiEntropy 1 w := hH_eq.symm
        _ ≤ M := hH
    have hdiv := (le_div_iff₀' hMη_pos).mpr hbound
    have hrhs : M / (M / η) = η := by field_simp [hMpos.ne', hη.ne']
    rwa [hrhs] at hdiv

/-- Heavy frequency modes $\Lambda_{\mathrm{heavy}}(\eta)$ of a parametrized circuit. -/
noncomputable def heavyModes {N d : ℕ} (U : ParamCircuit N d)
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (M_lam η : ℝ) : Finset (FreqVec d) :=
  heavySet (modeWeight (unifBoxMeasure d) U ρ₀ O) M_lam η

theorem heavyModes_card_le {N d : ℕ} (U : ParamCircuit N d)
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (hν : 0 < secondMoment (targetFn U ρ₀ O)) (M_lam η : ℝ) :
    ((heavyModes U ρ₀ O M_lam η).card : ℝ) ≤ (2 : ℝ) ^ (M_lam / η) := by
  apply heavySet_card_le (modeWeight_nonneg _ _ _ _)
  rwa [sum_modeWeight_unif]

theorem heavyModes_tail_weight_le {N d : ℕ} (U : ParamCircuit N d)
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (hν : 0 < secondMoment (targetFn U ρ₀ O)) {M_lam η : ℝ} (hM : 0 ≤ M_lam) (hη : 0 < η)
    (hDSE : dse 1 (unifBoxMeasure d) U ρ₀ O ≤ M_lam) :
    ∑ ω ∈ (heavyModes U ρ₀ O M_lam η)ᶜ, modeWeight (unifBoxMeasure d) U ρ₀ O ω ≤
      secondMoment (targetFn U ρ₀ O) * η := by
  have hH : renyiEntropy 1 (modeWeight (unifBoxMeasure d) U ρ₀ O) ≤ M_lam := by
    rw [← modeEntropy_eq]
    exact (modeEntropy_le_dse zero_lt_one (unifBoxMeasure d) U ρ₀ O).trans hDSE
  have hZ : 0 < ∑ ω : FreqVec d, modeWeight (unifBoxMeasure d) U ρ₀ O ω := by
    rwa [sum_modeWeight_unif]
  have htail := heavySet_tail_le (modeWeight_nonneg _ _ _ _) hZ hM hη hH
  rw [sum_modeWeight_unif, ← Finset.sum_div, div_le_iff₀ hν, mul_comm] at htail
  exact htail

/-! ### 2. Mode-sampling PMF and mode-coverage guarantee -/

/-- Exact mode-sampling probability mass function $p(\bomega) = \tilde{p}(\bomega) / \nu_f$
on `FreqVec d`. -/
noncomputable def modePMF {N d : ℕ} (U : ParamCircuit N d)
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (hν : 0 < secondMoment (targetFn U ρ₀ O)) : PMF (FreqVec d) :=
  ⟨fun ω => ENNReal.ofReal
      (modeWeight (unifBoxMeasure d) U ρ₀ O ω / secondMoment (targetFn U ρ₀ O)), by
    convert hasSum_fintype _ using 1
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ =>
        div_nonneg (modeWeight_nonneg _ _ _ _ _) hν.le),
      ← Finset.sum_div, sum_modeWeight_unif, div_self hν.ne', ENNReal.ofReal_one]⟩

theorem modePMF_apply_toReal {N d : ℕ} (U : ParamCircuit N d)
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (hν : 0 < secondMoment (targetFn U ρ₀ O)) (ω : FreqVec d) :
    (modePMF U ρ₀ O hν ω).toReal =
      modeWeight (unifBoxMeasure d) U ρ₀ O ω / secondMoment (targetFn U ρ₀ O) := by
  change (ENNReal.ofReal _).toReal = _
  exact ENNReal.toReal_ofReal (div_nonneg (modeWeight_nonneg _ _ _ _ _) hν.le)

theorem modePMF_apply_eq_modeProb {N d : ℕ} (U : ParamCircuit N d)
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (hν : 0 < secondMoment (targetFn U ρ₀ O)) (ω : FreqVec d) :
    (modePMF U ρ₀ O hν ω).toReal = modeProb (unifBoxMeasure d) U ρ₀ O ω := by
  rw [modePMF_apply_toReal, modeProb_eq, sum_modeWeight_unif,
    ite_eq_right_iff.mpr fun h => absurd h hν.not_ge]

/-- Set $\Lambda_{\mathsf q}$ of distinct frequency modes observed across $m_f$ independent draws.
-/
def observedModes {d m_f : ℕ} (draw : Fin m_f → FreqVec d) : Finset (FreqVec d) :=
  Finset.univ.image draw

theorem card_observedModes_le {d m_f : ℕ} (draw : Fin m_f → FreqVec d) :
    (observedModes draw).card ≤ m_f := by
  calc
    (observedModes draw).card ≤ (Finset.univ : Finset (Fin m_f)).card := Finset.card_image_le
    _ = m_f := Finset.card_fin m_f

private theorem iid_miss_single_prob {α : Type*} [Finite α]
    (p : PMF α) (m : ℕ) (a₀ : α) :
    ((Cslib.Probability.PMF.iid p m).toOuterMeasure {draw | ∀ k : Fin m, draw k ≠ a₀}).toReal =
      (1 - (p a₀).toReal) ^ m := by
  have : Fintype α := Fintype.ofFinite α
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  trans ∑ draw : Fin m → α, ∏ k : Fin m, (if draw k ≠ a₀ then (p (draw k)).toReal else 0)
  · refine Finset.sum_congr rfl fun draw _ => ?_
    rw [Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
    split_ifs with hall
    · refine Finset.prod_congr rfl fun k _ => by simp [hall k]
    · have hall' : ¬∀ k : Fin m, draw k ≠ a₀ := hall
      push Not at hall'
      obtain ⟨k, hk⟩ := hall'
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])).symm
  rw [(Fintype.prod_sum (fun (_k : Fin m) (a : α) => if a ≠ a₀ then (p a).toReal else 0)).symm]
  have hsum_ne : ∑ a : α, (if a ≠ a₀ then (p a).toReal else 0) = 1 - (p a₀).toReal := by
    have hall1 : ∑ a : α, (p a).toReal = 1 := by
      have hts := p.tsum_coe
      rw [tsum_fintype] at hts
      have hne : ∀ a ∈ (Finset.univ : Finset α), p a ≠ ⊤ := fun a _ => p.apply_ne_top a
      have h := congrArg ENNReal.toReal hts
      rw [ENNReal.toReal_sum hne, ENNReal.toReal_one] at h
      exact h
    have hsplit : ∑ a : α, (if a ≠ a₀ then (p a).toReal else 0) =
        ∑ a ∈ Finset.univ.erase a₀, (p a).toReal := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext a; simp [and_comm]
    rw [hsplit]
    linarith [Finset.add_sum_erase Finset.univ (fun a => (p a).toReal) (Finset.mem_univ a₀)]
  simp_rw [hsum_ne, Finset.prod_const, Finset.card_fin]

/-- Mode-coverage guarantee (Theorem 2, `mt:thm:prediction_error_bound`):
drawing $m_f \ge 2^{2 \nu_f \mathcal{M}_\lambda / \epsilon}
\left(\frac{2 \nu_f \mathcal{M}_\lambda}{\epsilon}\ln 2 + \ln\frac{2}{\delta}\right)$
independent samples from `modePMF` covers every heavy mode in
$\Lambda_{\mathrm{heavy}}(\epsilon / (2 \nu_f))$ with probability at least $1 - \delta / 2$. -/
theorem mode_coverage_prob_ge {N d : ℕ} (U : ParamCircuit N d)
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    {M_lam ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hν : 0 < secondMoment (targetFn U ρ₀ O))
    (m_f : ℕ)
    (hmf : (2 : ℝ) ^ (2 * secondMoment (targetFn U ρ₀ O) * M_lam / ε) *
        (2 * secondMoment (targetFn U ρ₀ O) * M_lam / ε * Real.log 2 + Real.log (2 / δ)) ≤
        (m_f : ℝ)) :
    let ν := secondMoment (targetFn U ρ₀ O)
    let Λ_heavy := heavyModes U ρ₀ O M_lam (ε / (2 * ν))
    1 - δ / 2 ≤
      ((Cslib.Probability.PMF.iid (modePMF U ρ₀ O hν) m_f).toOuterMeasure
        {draw | Λ_heavy ⊆ observedModes draw}).toReal := by
  intro ν Λ_heavy
  set E : ℝ := 2 * ν * M_lam / ε
  have hE_eq : M_lam / (ε / (2 * ν)) = E := by
    dsimp only [E]; field_simp [hε.ne', hν.ne']
  have h2E_pos : (0 : ℝ) < (2 : ℝ) ^ E := Real.rpow_pos_of_pos two_pos E
  have hcard : (Λ_heavy.card : ℝ) ≤ (2 : ℝ) ^ E := by
    have h := heavyModes_card_le U ρ₀ O hν M_lam (ε / (2 * ν))
    rwa [hE_eq] at h
  let P := Cslib.Probability.PMF.iid (modePMF U ρ₀ O hν) m_f
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl P
    {draw | Λ_heavy ⊆ observedModes draw}
  suffices hfail : (P.toOuterMeasure {draw | Λ_heavy ⊆ observedModes draw}ᶜ).toReal ≤ δ / 2 by
    linarith
  have hunion :
      (P.toOuterMeasure {draw | Λ_heavy ⊆ observedModes draw}ᶜ).toReal ≤
        ∑ ω₀ ∈ Λ_heavy, (P.toOuterMeasure {draw | ∀ k : Fin m_f, draw k ≠ ω₀}).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun draw _ => ?_
    by_cases hsub : Λ_heavy ⊆ observedModes draw
    · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hsub, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hsub, not_false_eq_true, ↓reduceIte]
      rw [Finset.subset_iff] at hsub
      push Not at hsub
      obtain ⟨ω₀, hω₀S, hω₀not⟩ := hsub
      have hall_ne : ∀ k : Fin m_f, draw k ≠ ω₀ := fun k hk =>
        hω₀not (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity) hω₀S)
      split_ifs
      exact le_rfl
  have heach : ∀ ω₀ ∈ Λ_heavy,
      (P.toOuterMeasure {draw | ∀ k : Fin m_f, draw k ≠ ω₀}).toReal ≤
        Real.exp (-((m_f : ℝ) * (2 : ℝ) ^ (-E))) := by
    intro ω₀ hω₀
    rw [iid_miss_single_prob, modePMF_apply_toReal]
    have hp_ge : (2 : ℝ) ^ (-E) ≤ modeWeight (unifBoxMeasure d) U ρ₀ O ω₀ / ν := by
      have hmem := (Finset.mem_filter.mp hω₀).2
      rw [sum_modeWeight_unif, hE_eq] at hmem
      exact hmem
    have hp_le1 : modeWeight (unifBoxMeasure d) U ρ₀ O ω₀ / ν ≤ 1 := by
      rw [div_le_one hν, ← sum_modeWeight_unif]
      exact Finset.single_le_sum (fun ω _ => modeWeight_nonneg _ _ _ _ ω) (Finset.mem_univ ω₀)
    have h1sub_nn : 0 ≤ 1 - modeWeight (unifBoxMeasure d) U ρ₀ O ω₀ / ν := by linarith
    have hstep1 : 1 - modeWeight (unifBoxMeasure d) U ρ₀ O ω₀ / ν ≤
      Real.exp (-((2 : ℝ) ^ (-E))) := by
      have hexp := Real.add_one_le_exp (-((2 : ℝ) ^ (-E)))
      linarith
    calc
      (1 - modeWeight (unifBoxMeasure d) U ρ₀ O ω₀ / ν) ^ m_f
        ≤ (Real.exp (-((2 : ℝ) ^ (-E)))) ^ m_f := pow_le_pow_left₀ h1sub_nn hstep1 m_f
      _ = Real.exp (-((m_f : ℝ) * (2 : ℝ) ^ (-E))) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_bound : (2 : ℝ) ^ E * Real.exp (-((m_f : ℝ) * (2 : ℝ) ^ (-E))) ≤ δ / 2 := by
    have hprod_ge : E * Real.log 2 + Real.log (2 / δ) ≤ (m_f : ℝ) * (2 : ℝ) ^ (-E) := by
      have hmul := mul_le_mul_of_nonneg_right hmf (Real.rpow_pos_of_pos two_pos (-E)).le
      have hcancel : (2 : ℝ) ^ E * (E * Real.log 2 + Real.log (2 / δ)) * (2 : ℝ) ^ (-E) =
          E * Real.log 2 + Real.log (2 / δ) := by
        rw [mul_right_comm, Real.rpow_neg two_pos.le, mul_inv_cancel₀ h2E_pos.ne', one_mul]
      linarith
    have hlog2E : Real.log ((2 : ℝ) ^ E) = E * Real.log 2 := Real.log_rpow two_pos E
    have hneg_le : -((m_f : ℝ) * (2 : ℝ) ^ (-E)) ≤
      -(Real.log ((2 : ℝ) ^ E) + Real.log (2 / δ)) := by
      rw [hlog2E]; linarith
    calc
      (2 : ℝ) ^ E * Real.exp (-((m_f : ℝ) * (2 : ℝ) ^ (-E)))
        ≤ (2 : ℝ) ^ E * Real.exp (-(Real.log ((2 : ℝ) ^ E) + Real.log (2 / δ))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg_le) h2E_pos.le
      _ = (2 : ℝ) ^ E * (Real.exp (-Real.log ((2 : ℝ) ^ E)) * Real.exp (-Real.log (2 / δ))) := by
          rw [neg_add, Real.exp_add]
      _ = (2 : ℝ) ^ E * (((2 : ℝ) ^ E)⁻¹ * (2 / δ)⁻¹) := by
          rw [Real.exp_neg, Real.exp_log h2E_pos, Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ / 2 := by field_simp [h2E_pos.ne', hδ.ne']
  calc
    (P.toOuterMeasure {draw | Λ_heavy ⊆ observedModes draw}ᶜ).toReal
      ≤ ∑ ω₀ ∈ Λ_heavy, (P.toOuterMeasure {draw | ∀ k : Fin m_f, draw k ≠ ω₀}).toReal := hunion
    _ ≤ ∑ _ω₀ ∈ Λ_heavy, Real.exp (-((m_f : ℝ) * (2 : ℝ) ^ (-E))) := Finset.sum_le_sum heach
    _ = (Λ_heavy.card : ℝ) * Real.exp (-((m_f : ℝ) * (2 : ℝ) ^ (-E))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ E * Real.exp (-((m_f : ℝ) * (2 : ℝ) ^ (-E))) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ ≤ δ / 2 := hexp_bound

/-! ### 3. Genuine $m$-shot incoherent measurement model on product probability space -/

/-- Sample space for a single training point $(\bx, \bm u)$: parameter $\bx \in \mathbb{R}^d$ and
$m$ uniform auxiliary variables $\bm u \in [0, 1]^m$ realizing $m$ independent $\pm 1$ shots. -/
abbrev SamplePoint (d m : ℕ) : Type := (Fin d → ℝ) × (Fin m → ℝ)

/-- Product probability measure for $m$ independent $\mathrm{Uniform}[0, 1]$ shot variables. -/
noncomputable def shotNoiseMeasure (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m => TauCeti.Probability.uniformMeasure 0 1

theorem shotNoiseMeasure_eq (m : ℕ) :
    shotNoiseMeasure m = Measure.pi fun _ : Fin m => TauCeti.Probability.uniformMeasure 0 1 := by
  rfl

instance instIsProbabilityMeasureShotNoise (m : ℕ) :
    IsProbabilityMeasure (shotNoiseMeasure m) := by
  unfold shotNoiseMeasure
  infer_instance

/-- Joint probability measure of one training sample $(\bx, \bm u)$ with
$\bx \sim \mathrm{unifBoxMeasure}\, d$ and independent $m$-shot noise. -/
noncomputable def singleSampleMeasure (d m : ℕ) : Measure (SamplePoint d m) :=
  (unifBoxMeasure d).prod (shotNoiseMeasure m)

theorem singleSampleMeasure_eq (d m : ℕ) :
    singleSampleMeasure d m = (unifBoxMeasure d).prod (shotNoiseMeasure m) := by rfl

instance instIsProbabilityMeasureSingleSample (d m : ℕ) :
    IsProbabilityMeasure (singleSampleMeasure d m) := by
  unfold singleSampleMeasure
  infer_instance

/-- Joint probability measure of $n$ i.i.d. training samples $\mathcal{T}$. -/
noncomputable def trainingMeasure (d m n : ℕ) : Measure (Fin n → SamplePoint d m) :=
  Measure.pi fun _ : Fin n => singleSampleMeasure d m

theorem trainingMeasure_eq (d m n : ℕ) :
    trainingMeasure d m n = Measure.pi fun _ : Fin n => singleSampleMeasure d m := by rfl

instance instIsProbabilityMeasureTraining (d m n : ℕ) :
    IsProbabilityMeasure (trainingMeasure d m n) := by
  unfold trainingMeasure
  infer_instance

/-- Single binary measurement outcome (`true` for $+1$, `false` for $-1$) with
$\Pr[\mathrm{true} \mid \bx] = (1 + f(\bx)) / 2$. -/
noncomputable def shotBit {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (u : ℝ) : Bool :=
  decide (u < (1 + f x) / 2)

/-- Single $\pm 1$ measurement outcome realized from a $\mathrm{Uniform}[0, 1]$ draw `u`. -/
noncomputable def shotOutcome {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (u : ℝ) : ℝ :=
  if u < (1 + f x) / 2 then 1 else -1

/-- Empirical label $y = \frac{1}{m} \sum_{t=1}^m b_t \in [-1, 1]$ averaged over $m$ incoherent
measurements on input $\bx$ (Section 2.2, L278). -/
noncomputable def mShotLabel {d m : ℕ} (f : (Fin d → ℝ) → ℝ) (s : SamplePoint d m) : ℝ :=
  (m : ℝ)⁻¹ * ∑ t : Fin m, shotOutcome f s.1 (s.2 t)

theorem abs_shotOutcome_eq_one {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (u : ℝ) :
    |shotOutcome f x u| = 1 := by
  unfold shotOutcome; split_ifs <;> norm_num

theorem abs_mShotLabel_le_one {d m : ℕ} (hm : 0 < m) (f : (Fin d → ℝ) → ℝ) (s : SamplePoint d m) :
    |mShotLabel f s| ≤ 1 := by
  unfold mShotLabel
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
  have hsum : |∑ t : Fin m, shotOutcome f s.1 (s.2 t)| ≤ (m : ℝ) := by
    calc
      |∑ t : Fin m, shotOutcome f s.1 (s.2 t)|
        ≤ ∑ t : Fin m, |shotOutcome f s.1 (s.2 t)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _t : Fin m, (1 : ℝ) := Finset.sum_congr rfl fun t _ => abs_shotOutcome_eq_one _ _ _
      _ = (m : ℝ) := by simp
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  calc
    (m : ℝ)⁻¹ * |∑ t : Fin m, shotOutcome f s.1 (s.2 t)|
      ≤ (m : ℝ)⁻¹ * (m : ℝ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
    _ = 1 := inv_mul_cancel₀ hm_pos.ne'

theorem measurable_shotBit {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) :
    Measurable fun p : (Fin d → ℝ) × ℝ => shotBit f p.1 p.2 := by
  have heq : (fun p : (Fin d → ℝ) × ℝ => shotBit f p.1 p.2) =
      fun p => if p.2 < (1 + f p.1) / 2 then true else false := by
    funext p; unfold shotBit; by_cases h : p.2 < (1 + f p.1) / 2 <;> simp [h]
  rw [heq]
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt measurable_snd
    ((measurable_const.add (hf.comp measurable_fst)).div_const 2)

theorem mShotLabel_eq_bits {d m : ℕ} (f : (Fin d → ℝ) → ℝ) (s : SamplePoint d m) :
    mShotLabel f s =
      (m : ℝ)⁻¹ * ∑ t : Fin m, if shotBit f s.1 (s.2 t) then (1 : ℝ) else -1 := by
  unfold mShotLabel shotOutcome shotBit
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : s.2 t < (1 + f s.1) / 2 <;> simp [h]

theorem measurable_shotOutcome {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) :
    Measurable fun p : (Fin d → ℝ) × ℝ => shotOutcome f p.1 p.2 := by
  unfold shotOutcome
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt measurable_snd
    ((measurable_const.add (hf.comp measurable_fst)).div_const 2)

theorem measurable_mShotLabel {d m : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) :
    Measurable (mShotLabel (m := m) f) := by
  unfold mShotLabel
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun t _ => ?_)
  exact (measurable_shotOutcome hf).comp
    (measurable_fst.prodMk ((measurable_pi_apply t).comp measurable_snd))

/-- Unbiasedness of a single $\pm 1$ measurement: for $|f(\bx)| \le 1$,
$\mathbb{E}_{u \sim [0, 1]}[\mathrm{shotOutcome}(f, \bx, u)] = f(\bx)$. -/
theorem integral_shotOutcome_eq {d : ℕ} {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hfx : |f x| ≤ 1) :
    ∫ u, shotOutcome f x u ∂(TauCeti.Probability.uniformMeasure 0 1) = f x := by
  set p : ℝ := (1 + f x) / 2
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith [(abs_le.mp hfx).1]
  have hp1 : p ≤ 1 := by dsimp only [p]; linarith [(abs_le.mp hfx).2]
  have heq : (fun u : ℝ => shotOutcome f x u) =
      fun u => (Set.Iio p).indicator (fun _ => (2 : ℝ)) u - 1 := by
    funext u
    simp only [shotOutcome, p, Set.indicator, Set.mem_Iio]
    split_ifs <;> norm_num
  rw [heq, integral_sub]
  · rw [integral_indicator measurableSet_Iio, integral_const, smul_eq_mul,
      Measure.real_def, Measure.restrict_apply_univ,
      TauCeti.Probability.uniformMeasure_Iio zero_lt_one hp1]
    simp only [sub_zero, div_one, ENNReal.toReal_ofReal hp0, integral_const, probReal_univ,
      one_smul]
    dsimp only [p]; ring
  · exact (integrable_const (2 : ℝ)).indicator measurableSet_Iio
  · exact integrable_const (1 : ℝ)

/-- Unbiasedness of the $m$-shot empirical label: for $m \ge 1$ and $|f(\bx)| \le 1$,
$\mathbb{E}_{\bm u}[\mathrm{mShotLabel}(f, \bx, \bm u)] = f(\bx)$. -/
theorem integral_mShotLabel_eq {d m : ℕ} (hm : 0 < m) {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hfx : |f x| ≤ 1) :
    ∫ u, mShotLabel f (x, u) ∂(shotNoiseMeasure m) = f x := by
  unfold mShotLabel
  have hmeas_u : Measurable (shotOutcome f x) := by
    unfold shotOutcome
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  rw [integral_const_mul, MeasureTheory.integral_finsetSum]
  · have hcoord : ∀ t : Fin m,
        ∫ u, shotOutcome f x (u t) ∂(shotNoiseMeasure m) = f x := fun t => by
      have hmp : MeasurePreserving (fun u : Fin m → ℝ => u t)
          (shotNoiseMeasure m) (TauCeti.Probability.uniformMeasure 0 1) :=
        measurePreserving_eval (fun _ : Fin m => TauCeti.Probability.uniformMeasure 0 1) t
      have hcomp : ∫ u, shotOutcome f x (u t) ∂(shotNoiseMeasure m) =
          ∫ y, shotOutcome f x y ∂(TauCeti.Probability.uniformMeasure 0 1) := by
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas_u.aestronglyMeasurable]
      rw [hcomp]
      exact integral_shotOutcome_eq hfx
    simp_rw [hcoord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    field_simp [hm_ne]
  · intro t _
    refine Integrable.of_bound (hmeas_u.comp (measurable_pi_apply t)).aestronglyMeasurable 1 ?_
    filter_upwards with u; rw [Real.norm_eq_abs, abs_shotOutcome_eq_one]

/-- Conditional on $\bx$, the $m$ binary measurement outcomes `fun u t => shotBit f x (u t)` have
the exact finite-`PMF` law `Cslib.Probability.PMF.iid (coin ((1 + f x) / 2)) m`. -/
theorem shotNoiseMeasure_shotBit_eq_iid_coin {d m : ℕ} {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hfx : |f x| ≤ 1) (b : Fin m → Bool) :
    let pI : Set.Icc (0 : ℝ) 1 := ⟨(1 + f x) / 2,
      ⟨by linarith [(abs_le.mp hfx).1], by linarith [(abs_le.mp hfx).2]⟩⟩
    shotNoiseMeasure m {u : Fin m → ℝ | (fun t => shotBit f x (u t)) = b} =
      Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin pI) m b := by
  intro pI
  have hset : {u : Fin m → ℝ | (fun t => shotBit f x (u t)) = b} =
      Set.univ.pi (fun t : Fin m =>
        if b t then Set.Iio ((1 + f x) / 2) else Set.Ici ((1 + f x) / 2)) := by
    ext u
    simp only [Set.mem_ofPred_eq, funext_iff, Set.mem_univ_pi, shotBit]
    refine forall_congr' fun t => ?_
    cases hbt : b t
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_lt, Set.mem_Ici]
    · simp only [↓reduceIte, decide_eq_true_eq, Set.mem_Iio]
  rw [hset, shotNoiseMeasure, Measure.pi_pi, Cslib.Probability.PMF.iid_apply]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Cslib.Probability.PMF.coin_apply]
  cases b t
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [TauCeti.Probability.uniformMeasure_Ici zero_lt_one pI.2.1]
    simp [pI]
  · simp only [↓reduceIte]
    rw [TauCeti.Probability.uniformMeasure_Iio zero_lt_one pI.2.2]
    simp [pI]

/-! ### 4. Partial trigonometric-monomial kernel surrogate (Eq. (7)) and risk bound -/

/-- Partial trigonometric-monomial kernel
$\kappa_{\mathsf q}(\bx, \bx') = \sum_{\bomega \in \Lambda_{\mathsf q}}
2^{\|\bomega\|_0} \Phi_{\bomega}(\bx) \Phi_{\bomega}(\bx')$ (Eq. (7), L311). -/
noncomputable def partialTrigKernel {d : ℕ} (Λ : Finset (FreqVec d))
    (x x' : Fin d → ℝ) : ℝ :=
  ∑ ω ∈ Λ, (2 : ℝ) ^ hammingWeight ω * trigBasis ω x * trigBasis ω x'

/-- DSE-guided classical surrogate
$h_{\mathsf q}(\bx) = \frac{1}{n} \sum_{i=1}^n \kappa_{\mathsf q}(\bx, \bx^{(i)}) y^{(i)}$
(Eq. (7), `eq:kernel_ML`). -/
noncomputable def kernelSurrogate {d n : ℕ} (Λ : Finset (FreqVec d))
    (xs : Fin n → Fin d → ℝ) (ys : Fin n → ℝ) (x : Fin d → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, partialTrigKernel Λ x (xs i) * ys i

/-- Empirical Fourier coefficient estimator
$\hat{c}_{\bomega} = \frac{1}{n} \sum_{i=1}^n 2^{\|\bomega\|_0} \Phi_{\bomega}(\bx^{(i)}) y^{(i)}$.
-/
noncomputable def empModeCoeff {d n : ℕ} (xs : Fin n → Fin d → ℝ) (ys : Fin n → ℝ)
    (ω : FreqVec d) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (2 : ℝ) ^ hammingWeight ω * trigBasis ω (xs i) * ys i

theorem kernelSurrogate_eq_sum_empModeCoeff {d n : ℕ} (Λ : Finset (FreqVec d))
    (xs : Fin n → Fin d → ℝ) (ys : Fin n → ℝ) (x : Fin d → ℝ) :
    kernelSurrogate Λ xs ys x = ∑ ω ∈ Λ, empModeCoeff xs ys ω * trigBasis ω x := by
  unfold kernelSurrogate partialTrigKernel empModeCoeff
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Exact bias-variance Parseval decomposition of $\mathsf{R}(h_{\mathsf q})$ for any mode set
$\Lambda_{\mathsf q}$ and training data $(\bx^{(i)}, y^{(i)})$. -/
theorem expectedRisk_kernelSurrogate {N d n : ℕ} (U : ParamCircuit N d)
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (Λ : Finset (FreqVec d))
    (xs : Fin n → Fin d → ℝ) (ys : Fin n → ℝ) :
    expectedRisk (unifBoxMeasure d) (targetFn U ρ₀ O) (kernelSurrogate Λ xs ys) =
      (∑ ω ∈ Λᶜ, modeWeight (unifBoxMeasure d) U ρ₀ O ω) +
      (∑ ω ∈ Λ, (2 : ℝ)⁻¹ ^ hammingWeight ω *
        (empModeCoeff xs ys ω - modeCoeff U ρ₀ O ω) ^ 2) := by
  have hdiff : ∀ x : Fin d → ℝ, kernelSurrogate Λ xs ys x - targetFn U ρ₀ O x =
      ∑ ω : FreqVec d,
        ((if ω ∈ Λ then empModeCoeff xs ys ω else 0) - modeCoeff U ρ₀ O ω) * trigBasis ω x := by
    intro x
    rw [kernelSurrogate_eq_sum_empModeCoeff, targetFn_eq_sum_modeCoeff]
    have h1 : ∑ ω ∈ Λ, empModeCoeff xs ys ω * trigBasis ω x =
        ∑ ω : FreqVec d, (if ω ∈ Λ then empModeCoeff xs ys ω else 0) * trigBasis ω x := by
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun ω => ω ∈ Λ) = Λ := by ext ω; simp
      rw [hfilt]
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => by ring
  rw [expectedRisk_eq]
  simp_rw [hdiff]
  rw [parseval_trigPoly, ← Finset.sum_add_sum_compl Λ, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun ω hω => ?_
    have hnot : ω ∉ Λ := Finset.mem_compl.mp hω
    simp [hnot, modeWeight_unif]
  · refine Finset.sum_congr rfl fun ω hω => ?_
    simp [hω]

/-- Expected risk of the kernel surrogate over $n$ i.i.d. $m$-shot training samples:
$$\mathbb{E}_{\mathcal{T}}[\mathsf{R}(h_{\mathsf q})]
  \le \sum_{\bomega \notin \Lambda_{\mathsf q}} \tilde{p}(\bomega) + \frac{|\Lambda_{\mathsf
  q}|}{n}.$$
The exponential factor $2^{\|\bomega\|_0}$ cancels identically between the kernel and Parseval
weights. -/
theorem expected_risk_kernelSurrogate_le {N d m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (U : ParamCircuit N d) (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (hf_bd : ∀ x : Fin d → ℝ, |targetFn U ρ₀ O x| ≤ 1)
    (Λ : Finset (FreqVec d)) :
    ∫ T, expectedRisk (unifBoxMeasure d) (targetFn U ρ₀ O)
        (kernelSurrogate Λ (fun i => (T i).1) (fun i => mShotLabel (targetFn U ρ₀ O) (T i)))
        ∂(trainingMeasure d m n) ≤
      (∑ ω ∈ Λᶜ, modeWeight (unifBoxMeasure d) U ρ₀ O ω) + (Λ.card : ℝ) / (n : ℝ) := by
  let f := targetFn U ρ₀ O
  have hf_meas : Measurable f := (continuous_targetFn U ρ₀ O).measurable
  let errTerm (ω : FreqVec d) (T : Fin n → SamplePoint d m) : ℝ :=
    (2 : ℝ)⁻¹ ^ hammingWeight ω *
      (empModeCoeff (fun i => (T i).1) (fun i => mShotLabel f (T i)) ω - modeCoeff U ρ₀ O ω) ^ 2
  have hsingle_mean : ∀ ω : FreqVec d,
      ∫ s, ((2 : ℝ) ^ hammingWeight ω * trigBasis ω s.1 * mShotLabel f s -
        modeCoeff U ρ₀ O ω) ∂(singleSampleMeasure d m) = 0 := by
    intro ω
    let g : SamplePoint d m → ℝ := fun s =>
      (2 : ℝ) ^ hammingWeight ω * trigBasis ω s.1 * mShotLabel f s
    have hg_int : Integrable g (singleSampleMeasure d m) := by
      refine Integrable.of_bound ?_ ((2 : ℝ) ^ hammingWeight ω) ?_
      · exact ((measurable_const.mul ((continuous_trigBasis ω).measurable.comp measurable_fst)).mul
          (measurable_mShotLabel hf_meas)).aestronglyMeasurable
      · filter_upwards with s
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
        have h1 : |trigBasis ω s.1| ≤ 1 := abs_trigBasis_le_one ω s.1
        have h2 : |mShotLabel f s| ≤ 1 := abs_mShotLabel_le_one hm f s
        have h12 : |trigBasis ω s.1| * |mShotLabel f s| ≤ 1 := by
          calc
            |trigBasis ω s.1| * |mShotLabel f s| ≤ 1 * 1 :=
              mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hammingWeight ω)]
    rw [integral_sub hg_int (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [singleSampleMeasure, MeasureTheory.integral_prod g hg_int]
    have hinner : ∀ x : Fin d → ℝ,
        ∫ u, g (x, u) ∂(shotNoiseMeasure m) =
          (2 : ℝ) ^ hammingWeight ω * trigBasis ω x * f x := fun x => by
      dsimp only [g]
      rw [integral_const_mul, integral_mShotLabel_eq hm (hf_bd x)]
    simp_rw [hinner]
    have hfx : ∀ x : Fin d → ℝ,
        (2 : ℝ) ^ hammingWeight ω * trigBasis ω x * f x =
          ∑ ω' : FreqVec d, ((2 : ℝ) ^ hammingWeight ω * modeCoeff U ρ₀ O ω') *
            (trigBasis ω x * trigBasis ω' x) := fun x => by
      rw [show f x = ∑ ω' : FreqVec d, modeCoeff U ρ₀ O ω' * trigBasis ω' x from
        targetFn_eq_sum_modeCoeff U ρ₀ O x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω' _ => by ring
    simp_rw [hfx]
    rw [MeasureTheory.integral_finsetSum]
    · simp_rw [integral_const_mul, integral_trigBasis_mul]
      rw [Finset.sum_eq_single ω]
      · simp only [↓reduceIte]
        have h2ne : (2 : ℝ) ^ hammingWeight ω ≠ 0 := by positivity
        rw [inv_pow]
        field_simp [h2ne]; ring
      · intro ω' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ ω) h
    · intro ω' _; exact (integrable_trigBasis_mul ω ω').const_mul _
  have hsingle_sq_le : ∀ ω : FreqVec d,
      ∫ s, ((2 : ℝ) ^ hammingWeight ω * trigBasis ω s.1 * mShotLabel f s -
        modeCoeff U ρ₀ O ω) ^ 2 ∂(singleSampleMeasure d m) ≤ (2 : ℝ) ^ hammingWeight ω := by
    intro ω
    let X : SamplePoint d m → ℝ := fun s =>
      (2 : ℝ) ^ hammingWeight ω * trigBasis ω s.1 * mShotLabel f s
    let c := modeCoeff U ρ₀ O ω
    have hX_bd : ∀ s, |X s| ≤ (2 : ℝ) ^ hammingWeight ω := fun s => by
      dsimp only [X]
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
      have h12 : |trigBasis ω s.1| * |mShotLabel f s| ≤ 1 := by
        calc
          |trigBasis ω s.1| * |mShotLabel f s| ≤ 1 * 1 :=
            mul_le_mul (abs_trigBasis_le_one ω s.1) (abs_mShotLabel_le_one hm f s)
              (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hammingWeight ω)]
    have hX_meas : Measurable X :=
      (measurable_const.mul ((continuous_trigBasis ω).measurable.comp measurable_fst)).mul
        (measurable_mShotLabel hf_meas)
    have hX_int : Integrable X (singleSampleMeasure d m) :=
      Integrable.of_bound hX_meas.aestronglyMeasurable ((2 : ℝ) ^ hammingWeight ω)
        (Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hX_bd s)
    have hX2_int : Integrable (fun s => X s ^ 2) (singleSampleMeasure d m) :=
      Integrable.of_bound (hX_meas.pow_const 2).aestronglyMeasurable
        (((2 : ℝ) ^ hammingWeight ω) ^ 2)
        (Filter.Eventually.of_forall fun s => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h := hX_bd s
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h 2)
    have hmean_X : ∫ s, X s ∂(singleSampleMeasure d m) = c := by
      have h0 := hsingle_mean ω
      rw [integral_sub hX_int (integrable_const c), integral_const, probReal_univ, one_smul] at h0
      linarith
    have hvar : ∫ s, (X s - c) ^ 2 ∂(singleSampleMeasure d m) =
        (∫ s, X s ^ 2 ∂(singleSampleMeasure d m)) - c ^ 2 := by
      have hexp : (fun s => (X s - c) ^ 2) = fun s => (X s ^ 2 - 2 * c * X s) + c ^ 2 := by
        funext s; ring
      have hsub_int : Integrable (fun s => X s ^ 2 - 2 * c * X s) (singleSampleMeasure d m) :=
        hX2_int.sub (hX_int.const_mul (2 * c))
      rw [hexp, integral_add hsub_int (integrable_const _),
        integral_sub hX2_int (hX_int.const_mul (2 * c)), integral_const_mul, hmean_X,
        integral_const, probReal_univ, one_smul]
      ring
    have hEX2_le : ∫ s, X s ^ 2 ∂(singleSampleMeasure d m) ≤ (2 : ℝ) ^ hammingWeight ω := by
      have hpt : ∀ s : SamplePoint d m,
          X s ^ 2 ≤ ((2 : ℝ) ^ hammingWeight ω) ^ 2 * trigBasis ω s.1 ^ 2 := fun s => by
        dsimp only [X]
        have hmsq : mShotLabel f s ^ 2 ≤ 1 := by
          rw [← sq_abs]
          have h := abs_mShotLabel_le_one hm f s
          nlinarith [abs_nonneg (mShotLabel f s)]
        have hfac : X s ^ 2 = ((2 : ℝ) ^ hammingWeight ω) ^ 2 * trigBasis ω s.1 ^ 2 *
            mShotLabel f s ^ 2 := by dsimp only [X]; ring
        rw [hfac]
        exact mul_le_of_le_one_right (by positivity) hmsq
      have hupper_int : Integrable (fun s : SamplePoint d m =>
          ((2 : ℝ) ^ hammingWeight ω) ^ 2 * trigBasis ω s.1 ^ 2) (singleSampleMeasure d m) := by
        refine Integrable.of_bound ?_ (((2 : ℝ) ^ hammingWeight ω) ^ 2) ?_
        · exact ((measurable_const.mul
            (((continuous_trigBasis ω).measurable.comp measurable_fst).pow_const 2))
              : Measurable _).aestronglyMeasurable
        · filter_upwards with s
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hsq : trigBasis ω s.1 ^ 2 ≤ 1 := by
            rw [← sq_abs]
            have h := abs_trigBasis_le_one ω s.1
            nlinarith [abs_nonneg (trigBasis ω s.1)]
          nlinarith [sq_nonneg ((2 : ℝ) ^ hammingWeight ω)]
      calc
        ∫ s, X s ^ 2 ∂(singleSampleMeasure d m)
          ≤ ∫ s, ((2 : ℝ) ^ hammingWeight ω) ^ 2 * trigBasis ω s.1 ^ 2
              ∂(singleSampleMeasure d m) :=
            integral_mono hX2_int hupper_int hpt
        _ = ((2 : ℝ) ^ hammingWeight ω) ^ 2 * ∫ x, trigBasis ω x ^ 2 ∂(unifBoxMeasure d) := by
            rw [singleSampleMeasure, MeasureTheory.integral_prod _ hupper_int]
            simp_rw [integral_const, probReal_univ, one_smul, integral_const_mul]
        _ = (2 : ℝ) ^ hammingWeight ω := by
            rw [integral_trigBasis_sq, inv_pow]
            have h2ne : (2 : ℝ) ^ hammingWeight ω ≠ 0 := by positivity
            field_simp [h2ne]
    rw [hvar]
    linarith [hEX2_le, sq_nonneg c]
  have herr_int : ∀ ω : FreqVec d, Integrable (errTerm ω) (trainingMeasure d m n) := by
    intro ω
    let B : ℝ := (2 : ℝ) ^ hammingWeight ω + |modeCoeff U ρ₀ O ω|
    refine Integrable.of_bound ?_ ((2 : ℝ)⁻¹ ^ hammingWeight ω * B ^ 2) ?_
    · have hemp_meas : Measurable fun T : Fin n → SamplePoint d m =>
          empModeCoeff (fun i => (T i).1) (fun i => mShotLabel f (T i)) ω := by
        unfold empModeCoeff
        refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => ?_)
        exact (measurable_const.mul ((continuous_trigBasis ω).measurable.comp
          (measurable_fst.comp (measurable_pi_apply i)))).mul
          ((measurable_mShotLabel hf_meas).comp (measurable_pi_apply i))
      exact (measurable_const.mul
        ((hemp_meas.sub measurable_const).pow_const 2)).aestronglyMeasurable
    · filter_upwards with T
      dsimp only [errTerm]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hemp_bd : |empModeCoeff (fun i => (T i).1) (fun i => mShotLabel f (T i)) ω| ≤
          (2 : ℝ) ^ hammingWeight ω := by
        unfold empModeCoeff
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
        have hsum : |∑ i : Fin n, (2 : ℝ) ^ hammingWeight ω * trigBasis ω (T i).1 *
            mShotLabel f (T i)| ≤ (n : ℝ) * (2 : ℝ) ^ hammingWeight ω := by
          calc
            |∑ i : Fin n, (2 : ℝ) ^ hammingWeight ω * trigBasis ω (T i).1 * mShotLabel f (T i)|
              ≤ ∑ i : Fin n,
                |(2 : ℝ) ^ hammingWeight ω * trigBasis ω (T i).1 * mShotLabel f (T i)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin n, (2 : ℝ) ^ hammingWeight ω := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
                have h12 : |trigBasis ω (T i).1| * |mShotLabel f (T i)| ≤ 1 := by
                  calc
                    |trigBasis ω (T i).1| * |mShotLabel f (T i)| ≤ 1 * 1 :=
                      mul_le_mul (abs_trigBasis_le_one ω (T i).1)
                        (abs_mShotLabel_le_one hm f (T i)) (abs_nonneg _) zero_le_one
                    _ = 1 := one_mul 1
                nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hammingWeight ω)]
            _ = (n : ℝ) * (2 : ℝ) ^ hammingWeight ω := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        calc
          (n : ℝ)⁻¹ * |∑ i : Fin n, (2 : ℝ) ^ hammingWeight ω * trigBasis ω (T i).1 *
              mShotLabel f (T i)|
            ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (2 : ℝ) ^ hammingWeight ω) :=
              mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
          _ = (2 : ℝ) ^ hammingWeight ω := by field_simp [hn_pos.ne']
      have hdiff_bd : |empModeCoeff (fun i => (T i).1) (fun i => mShotLabel f (T i)) ω -
          modeCoeff U ρ₀ O ω| ≤ B := by
        dsimp only [B]
        calc
          |empModeCoeff (fun i => (T i).1) (fun i => mShotLabel f (T i)) ω -
              modeCoeff U ρ₀ O ω|
            ≤ |empModeCoeff (fun i => (T i).1) (fun i => mShotLabel f (T i)) ω| +
              |modeCoeff U ρ₀ O ω| := abs_sub _ _
          _ ≤ (2 : ℝ) ^ hammingWeight ω + |modeCoeff U ρ₀ O ω| := by linarith
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff_bd 2
  have herr_le : ∀ ω : FreqVec d,
      ∫ T, errTerm ω T ∂(trainingMeasure d m n) ≤ (n : ℝ)⁻¹ := by
    intro ω
    let Z : SamplePoint d m → ℝ := fun s =>
      (2 : ℝ) ^ hammingWeight ω * trigBasis ω s.1 * mShotLabel f s - modeCoeff U ρ₀ O ω
    have hZ_meas : Measurable Z :=
      ((measurable_const.mul ((continuous_trigBasis ω).measurable.comp measurable_fst)).mul
        (measurable_mShotLabel hf_meas)).sub measurable_const
    have hZ_bd : ∀ s, |Z s| ≤ (2 : ℝ) ^ hammingWeight ω + |modeCoeff U ρ₀ O ω| := fun s => by
      dsimp only [Z]
      have h12 : |trigBasis ω s.1| * |mShotLabel f s| ≤ 1 := by
        calc
          |trigBasis ω s.1| * |mShotLabel f s| ≤ 1 * 1 :=
            mul_le_mul (abs_trigBasis_le_one ω s.1) (abs_mShotLabel_le_one hm f s)
              (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hterm : |(2 : ℝ) ^ hammingWeight ω * trigBasis ω s.1 * mShotLabel f s| ≤
          (2 : ℝ) ^ hammingWeight ω := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hammingWeight ω)]
      exact (abs_sub _ _).trans (by linarith)
    let BZ : ℝ := (2 : ℝ) ^ hammingWeight ω + |modeCoeff U ρ₀ O ω|
    have hprod_int : ∀ i j : Fin n,
        Integrable (fun T : Fin n → SamplePoint d m => Z (T i) * Z (T j))
          (trainingMeasure d m n) := fun i j => by
      refine Integrable.of_bound ?_ (BZ * BZ) ?_
      · exact ((hZ_meas.comp (measurable_pi_apply i)).mul
          (hZ_meas.comp (measurable_pi_apply j))).aestronglyMeasurable
      · filter_upwards with T
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hZ_bd (T i)) (hZ_bd (T j)) (abs_nonneg _) (by positivity)
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hexpand : ∀ T : Fin n → SamplePoint d m,
        errTerm ω T = (2 : ℝ)⁻¹ ^ hammingWeight ω * ((n : ℝ)⁻¹ ^ 2) *
          ∑ i : Fin n, ∑ j : Fin n, Z (T i) * Z (T j) := fun T => by
      dsimp only [errTerm]
      have hsub : empModeCoeff (fun i => (T i).1) (fun i => mShotLabel f (T i)) ω -
          modeCoeff U ρ₀ O ω = (n : ℝ)⁻¹ * ∑ i : Fin n, Z (T i) := by
        unfold empModeCoeff
        simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_sub]
        field_simp [hn_ne]
      have hsq : (∑ i : Fin n, Z (T i)) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, Z (T i) * Z (T j) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [hsub, mul_pow, hsq]
      ring
    simp_rw [hexpand]
    rw [integral_const_mul, MeasureTheory.integral_finsetSum]
    · have hpair : ∀ i j : Fin n,
          ∫ T, Z (T i) * Z (T j) ∂(trainingMeasure d m n) =
            if i = j then ∫ s, Z s ^ 2 ∂(singleSampleMeasure d m) else 0 := fun i j => by
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
          have hmp : MeasurePreserving (fun T : Fin n → SamplePoint d m => T i)
              (trainingMeasure d m n) (singleSampleMeasure d m) :=
            measurePreserving_eval (fun _ : Fin n => singleSampleMeasure d m) i
          simp_rw [← sq]
          rw [← hmp.map_eq,
            integral_map hmp.measurable.aemeasurable (hZ_meas.pow_const 2).aestronglyMeasurable]
        · rw [ite_eq_right_iff.mpr fun h => absurd h hij]
          let g : Fin n → SamplePoint d m → ℝ := fun k s =>
            if k = i then Z s else if k = j then Z s else 1
          have hprod_eq : (fun T : Fin n → SamplePoint d m => Z (T i) * Z (T j)) =
              fun T => ∏ k : Fin n, g k (T k) := by
            funext T
            have h1 : ∏ k : Fin n, g k (T k) =
                g i (T i) * ∏ k ∈ Finset.univ.erase i, g k (T k) :=
              (Finset.mul_prod_erase Finset.univ (fun k => g k (T k)) (Finset.mem_univ i)).symm
            rw [h1]
            have hj_mem : j ∈ Finset.univ.erase i :=
              Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
            have h2 : ∏ k ∈ Finset.univ.erase i, g k (T k) =
                g j (T j) * ∏ k ∈ (Finset.univ.erase i).erase j, g k (T k) :=
              (Finset.mul_prod_erase _ (fun k => g k (T k)) hj_mem).symm
            rw [h2]
            have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, g k (T k) = 1 :=
              Finset.prod_eq_one fun k hk => by
                have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
                have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
                simp [g, hki, hkj]
            rw [hrest, mul_one]
            simp [g, Ne.symm hij]
          rw [hprod_eq, trainingMeasure, MeasureTheory.integral_fintype_prod_eq_prod]
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simpa [g] using hsingle_mean ω
      have hsum_ij : ∑ i : Fin n, ∫ T, ∑ j : Fin n, Z (T i) * Z (T j) ∂(trainingMeasure d m n) =
          (n : ℝ) * ∫ s, Z s ^ 2 ∂(singleSampleMeasure d m) := by
        have hstep : ∀ i : Fin n,
            ∫ T, ∑ j : Fin n, Z (T i) * Z (T j) ∂(trainingMeasure d m n) =
              ∫ s, Z s ^ 2 ∂(singleSampleMeasure d m) := fun i => by
          rw [MeasureTheory.integral_finsetSum _ (fun j _ => hprod_int i j)]
          simp_rw [hpair i]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        simp_rw [hstep, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [hsum_ij]
      have hsq_le : ∫ s, Z s ^ 2 ∂(singleSampleMeasure d m) ≤ (2 : ℝ) ^ hammingWeight ω :=
        hsingle_sq_le ω
      calc
        (2 : ℝ)⁻¹ ^ hammingWeight ω * (n : ℝ)⁻¹ ^ 2 *
            ((n : ℝ) * ∫ s, Z s ^ 2 ∂(singleSampleMeasure d m))
          ≤ (2 : ℝ)⁻¹ ^ hammingWeight ω * (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * (2 : ℝ) ^ hammingWeight ω) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg n)) (by positivity)
        _ = (n : ℝ)⁻¹ := by
            have h2ne : (2 : ℝ) ^ hammingWeight ω ≠ 0 := by positivity
            rw [inv_pow]
            field_simp [hn_ne, h2ne]
    · intro i _
      exact MeasureTheory.integrable_finsetSum _ fun j _ => hprod_int i j
  simp_rw [expectedRisk_kernelSurrogate]
  rw [integral_add (integrable_const _)
    (MeasureTheory.integrable_finsetSum _ fun ω _ => herr_int ω),
    integral_const, probReal_univ, one_smul,
    MeasureTheory.integral_finsetSum _ fun ω _ => herr_int ω]
  refine add_le_add le_rfl ?_
  calc
    ∑ ω ∈ Λ, ∫ T, errTerm ω T ∂(trainingMeasure d m n)
      ≤ ∑ _ω ∈ Λ, (n : ℝ)⁻¹ := Finset.sum_le_sum fun ω _ => herr_le ω
    _ = (Λ.card : ℝ) / (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Markov high-probability prediction-error bound for `kernelSurrogate` on any fixed mode set
$\Lambda_{\mathsf q}$ whose truncation error is $\le \epsilon / 2$:
$n \ge 4 |\Lambda_{\mathsf q}| / (\epsilon \delta)$ training samples suffice to ensure
$\mathsf{R}(h_{\mathsf q}) \le \epsilon$ with probability at least $1 - \delta / 2$. -/
theorem kernelSurrogate_risk_prob_ge {N d m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (U : ParamCircuit N d) (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (hf_bd : ∀ x : Fin d → ℝ, |targetFn U ρ₀ O x| ≤ 1)
    (Λ : Finset (FreqVec d)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (htrunc : ∑ ω ∈ Λᶜ, modeWeight (unifBoxMeasure d) U ρ₀ O ω ≤ ε / 2)
    (hn_ge : 4 * (Λ.card : ℝ) / (ε * δ) ≤ (n : ℝ)) :
    1 - δ / 2 ≤
      (trainingMeasure d m n {T |
        expectedRisk (unifBoxMeasure d) (targetFn U ρ₀ O)
          (kernelSurrogate Λ (fun i => (T i).1)
            (fun i => mShotLabel (targetFn U ρ₀ O) (T i))) ≤ ε}).toReal := by
  let f := targetFn U ρ₀ O
  let estErr (T : Fin n → SamplePoint d m) : ℝ :=
    ∑ ω ∈ Λ, (2 : ℝ)⁻¹ ^ hammingWeight ω *
      (empModeCoeff (fun i => (T i).1) (fun i => mShotLabel f (T i)) ω - modeCoeff U ρ₀ O ω) ^ 2
  have hest_nn : ∀ T, 0 ≤ estErr T := fun T =>
    Finset.sum_nonneg fun ω _ => by positivity
  have hf_meas : Measurable f := (continuous_targetFn U ρ₀ O).measurable
  have hest_meas : Measurable estErr := by
    refine Finset.measurable_sum Λ fun ω _ => measurable_const.mul ?_
    have hemp_meas : Measurable fun T : Fin n → SamplePoint d m =>
        empModeCoeff (fun i => (T i).1) (fun i => mShotLabel f (T i)) ω := by
      unfold empModeCoeff
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => ?_)
      exact (measurable_const.mul ((continuous_trigBasis ω).measurable.comp
        (measurable_fst.comp (measurable_pi_apply i)))).mul
        ((measurable_mShotLabel hf_meas).comp (measurable_pi_apply i))
    exact (hemp_meas.sub measurable_const).pow_const 2
  have hmean_est : ∫ T, estErr T ∂(trainingMeasure d m n) ≤ (Λ.card : ℝ) / (n : ℝ) := by
    have hfull := expected_risk_kernelSurrogate_le hm hn U ρ₀ O hf_bd Λ
    simp_rw [expectedRisk_kernelSurrogate] at hfull
    have hest_int : Integrable estErr (trainingMeasure d m n) := by
      refine Integrable.of_bound hest_meas.aestronglyMeasurable
        (∑ ω ∈ Λ, (2 : ℝ)⁻¹ ^ hammingWeight ω *
          ((2 : ℝ) ^ hammingWeight ω + |modeCoeff U ρ₀ O ω|) ^ 2) ?_
      filter_upwards with T
      rw [Real.norm_eq_abs, abs_of_nonneg (hest_nn T)]
      refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hemp_bd : |empModeCoeff (fun i => (T i).1) (fun i => mShotLabel f (T i)) ω| ≤
          (2 : ℝ) ^ hammingWeight ω := by
        unfold empModeCoeff
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
        have hsum : |∑ i : Fin n, (2 : ℝ) ^ hammingWeight ω * trigBasis ω (T i).1 *
            mShotLabel f (T i)| ≤ (n : ℝ) * (2 : ℝ) ^ hammingWeight ω := by
          calc
            |∑ i : Fin n, (2 : ℝ) ^ hammingWeight ω * trigBasis ω (T i).1 * mShotLabel f (T i)|
              ≤ ∑ i : Fin n,
                |(2 : ℝ) ^ hammingWeight ω * trigBasis ω (T i).1 * mShotLabel f (T i)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin n, (2 : ℝ) ^ hammingWeight ω := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
                have h12 : |trigBasis ω (T i).1| * |mShotLabel f (T i)| ≤ 1 := by
                  calc
                    |trigBasis ω (T i).1| * |mShotLabel f (T i)| ≤ 1 * 1 :=
                      mul_le_mul (abs_trigBasis_le_one ω (T i).1)
                        (abs_mShotLabel_le_one hm f (T i)) (abs_nonneg _) zero_le_one
                    _ = 1 := one_mul 1
                nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hammingWeight ω)]
            _ = (n : ℝ) * (2 : ℝ) ^ hammingWeight ω := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        calc
          (n : ℝ)⁻¹ * |∑ i : Fin n, (2 : ℝ) ^ hammingWeight ω * trigBasis ω (T i).1 *
              mShotLabel f (T i)|
            ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (2 : ℝ) ^ hammingWeight ω) :=
              mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
          _ = (2 : ℝ) ^ hammingWeight ω := by field_simp [hn_pos.ne']
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
    rw [integral_add (integrable_const _) hest_int, integral_const, probReal_univ,
      one_smul] at hfull
    linarith
  have hest_int : Integrable estErr (trainingMeasure d m n) := by
    refine Integrable.of_bound hest_meas.aestronglyMeasurable
      (∑ ω ∈ Λ, (2 : ℝ)⁻¹ ^ hammingWeight ω *
        ((2 : ℝ) ^ hammingWeight ω + |modeCoeff U ρ₀ O ω|) ^ 2) ?_
    filter_upwards with T
    rw [Real.norm_eq_abs, abs_of_nonneg (hest_nn T)]
    refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hemp_bd : |empModeCoeff (fun i => (T i).1) (fun i => mShotLabel f (T i)) ω| ≤
        (2 : ℝ) ^ hammingWeight ω := by
      unfold empModeCoeff
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      have hsum : |∑ i : Fin n, (2 : ℝ) ^ hammingWeight ω * trigBasis ω (T i).1 *
          mShotLabel f (T i)| ≤ (n : ℝ) * (2 : ℝ) ^ hammingWeight ω := by
        calc
          |∑ i : Fin n, (2 : ℝ) ^ hammingWeight ω * trigBasis ω (T i).1 * mShotLabel f (T i)|
            ≤ ∑ i : Fin n, |(2 : ℝ) ^ hammingWeight ω * trigBasis ω (T i).1 * mShotLabel f (T i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, (2 : ℝ) ^ hammingWeight ω := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
              have h12 : |trigBasis ω (T i).1| * |mShotLabel f (T i)| ≤ 1 := by
                calc
                  |trigBasis ω (T i).1| * |mShotLabel f (T i)| ≤ 1 * 1 :=
                    mul_le_mul (abs_trigBasis_le_one ω (T i).1)
                      (abs_mShotLabel_le_one hm f (T i)) (abs_nonneg _) zero_le_one
                  _ = 1 := one_mul 1
              nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hammingWeight ω)]
          _ = (n : ℝ) * (2 : ℝ) ^ hammingWeight ω := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      calc
        (n : ℝ)⁻¹ * |∑ i : Fin n, (2 : ℝ) ^ hammingWeight ω * trigBasis ω (T i).1 *
            mShotLabel f (T i)|
          ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (2 : ℝ) ^ hammingWeight ω) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
        _ = (2 : ℝ) ^ hammingWeight ω := by field_simp [hn_pos.ne']
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
  have hmarkov : (ε / 2) * (trainingMeasure d m n {T | ε / 2 ≤ estErr T}).toReal ≤
      ∫ T, estErr T ∂(trainingMeasure d m n) := by
    have h := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hest_nn)
      hest_int (ε / 2)
    simpa [Measure.real_def] using h
  have hbad_le : (trainingMeasure d m n {T | ε / 2 ≤ estErr T}).toReal ≤ δ / 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1 : (ε / 2) * (trainingMeasure d m n {T | ε / 2 ≤ estErr T}).toReal ≤
        (Λ.card : ℝ) / (n : ℝ) := hmarkov.trans hmean_est
    have h2 : (Λ.card : ℝ) / (n : ℝ) ≤ (ε / 2) * (δ / 2) := by
      rw [div_le_iff₀ hn_pos]
      have hmul := mul_le_mul_of_nonneg_left hn_ge (mul_pos hε hδ).le
      have hcancel : ε * δ * (4 * (Λ.card : ℝ) / (ε * δ)) = 4 * (Λ.card : ℝ) := by
        field_simp [hε.ne', hδ.ne']
      linarith
    have h3 : (ε / 2) * (trainingMeasure d m n {T | ε / 2 ≤ estErr T}).toReal ≤
        (ε / 2) * (δ / 2) := h1.trans h2
    exact le_of_mul_le_mul_left h3 (by linarith)
  let goodSet := {T : Fin n → SamplePoint d m | estErr T < ε / 2}
  let targetSet := {T : Fin n → SamplePoint d m |
    expectedRisk (unifBoxMeasure d) f
      (kernelSurrogate Λ (fun i => (T i).1) (fun i => mShotLabel f (T i))) ≤ ε}
  have hsub : goodSet ⊆ targetSet := by
    intro T hT
    change estErr T < ε / 2 at hT
    change expectedRisk (unifBoxMeasure d) f _ ≤ ε
    rw [expectedRisk_kernelSurrogate]
    change (∑ ω ∈ Λᶜ, modeWeight (unifBoxMeasure d) U ρ₀ O ω) + estErr T ≤ ε
    linarith [htrunc, hT]
  have hcompl_eq : goodSetᶜ = {T : Fin n → SamplePoint d m | ε / 2 ≤ estErr T} := by
    ext T; simp [goodSet, not_lt]
  have hgood_meas : MeasurableSet goodSet := measurableSet_lt hest_meas measurable_const
  have hprob_good : (trainingMeasure d m n goodSet).toReal =
      1 - (trainingMeasure d m n {T | ε / 2 ≤ estErr T}).toReal := by
    have h := prob_compl_eq_one_sub (μ := trainingMeasure d m n) hgood_meas
    rw [hcompl_eq] at h
    have hfin1 : trainingMeasure d m n goodSet ≠ ⊤ := measure_ne_top _ _
    have hfin2 : trainingMeasure d m n {T | ε / 2 ≤ estErr T} ≠ ⊤ := measure_ne_top _ _
    have hadd :
        trainingMeasure d m n {T | ε / 2 ≤ estErr T} + trainingMeasure d m n goodSet = 1 := by
      rw [h, tsub_add_cancel_of_le (prob_le_one)]
    have htoReal := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add hfin2 hfin1, ENNReal.toReal_one] at htoReal
    linarith
  have hmono :
      (trainingMeasure d m n goodSet).toReal ≤ (trainingMeasure d m n targetSet).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  linarith

/-! ### 5. Headline Theorem 2 (`mt:thm:prediction_error_bound`), Remark (L321), and Witness -/

/-- **Theorem 2** (`mt:thm:prediction_error_bound`, `main.tex` L314–316, Eq. (7)):
Given a circuit $U \in \mathcal{U}_\lambda$ ($\mathcal{M}^{(1)}[O(\bx; U)] \le
\mathcal{M}_\lambda$),
a $q$-sparse Pauli observable $O = \sum_{l=1}^q a_l P_l$, pure state
$\rho_0 = |\psi_0\rangle\langle\psi_0|$ with $\nu_f = \mathbb{E}[f(\bx)^2] > 0$, and accuracy/
confidence parameters $\epsilon, \delta > 0$:
1. $m_f \ge 2^{2\nu_f \mathcal{M}_\lambda/\epsilon} (\frac{2\nu_f \mathcal{M}_\lambda}{\epsilon}
   \ln 2 + \ln\frac{2}{\delta})$ independent draws from the quantum mode sampler return a mode
   set $\Lambda_{\mathsf q}$ of size $d_{\mathsf q} = |\Lambda_{\mathsf q}| \le m_f$ covering all
   heavy modes with probability $\ge 1 - \delta / 2$.
2. Amplitude amplification prepares each mode draw with success probability $\ge 1/2$, exact
   distribution $p(\bomega)$, and expected total gate cost
   $\le (2 + \pi)(qN + G) m_f \|\bm a\|_1 / \sqrt{\nu_f}$.
3. On the covered event, $n \ge 4 d_{\mathsf q} / (\epsilon \delta)$ i.i.d. $m$-shot training
   samples ensure $\mathsf{R}(h_{\mathsf q}) \le \epsilon$ with probability $\ge 1 - \delta / 2$,
   so the combined two-stage failure probability is at most $\delta$. -/
theorem theorem_prediction_error_bound {N d q m : ℕ} [NeZero q] (hm : 0 < m)
    (U : ParamCircuit N d) (D : PauliDecomposition N q) (hl1 : 0 < D.l1Norm)
    (ψ₀ : (Fin N → Bool) → ℂ) (hψ₀ : ∑ x : Fin N → Bool, ‖ψ₀ x‖ ^ 2 = 1)
    (hf_bd : ∀ x : Fin d → ℝ, |targetFn U (pureDensity ψ₀) D.observable x| ≤ 1)
    {M_lam ε δ : ℝ} (hM : 0 ≤ M_lam) (hε : 0 < ε) (hδ : 0 < δ)
    (hν : 0 < secondMoment (targetFn U (pureDensity ψ₀) D.observable))
    (hν_le : secondMoment (targetFn U (pureDensity ψ₀) D.observable) ≤ D.l1Norm ^ 2)
    (hDSE : U ∈ boundedDSEClass (unifBoxMeasure d) (pureDensity ψ₀) D.observable M_lam)
    (G m_f : ℕ)
    (hmf : (2 : ℝ) ^ (2 * secondMoment (targetFn U (pureDensity ψ₀) D.observable) * M_lam / ε) *
        (2 * secondMoment (targetFn U (pureDensity ψ₀) D.observable) * M_lam / ε * Real.log 2 +
          Real.log (2 / δ)) ≤ (m_f : ℝ)) :
    let ρ₀ := pureDensity ψ₀
    let O := D.observable
    let ν := secondMoment (targetFn U ρ₀ O)
    let Λ_heavy := heavyModes U ρ₀ O M_lam (ε / (2 * ν))
    -- (1) Mode-sampler draw size bound `d_q ≤ m_f` and heavy-mode coverage `≥ 1 - δ / 2`
    (∀ draw : Fin m_f → FreqVec d, (observedModes draw).card ≤ m_f) ∧
    (1 - δ / 2 ≤
      ((Cslib.Probability.PMF.iid (modePMF U ρ₀ O hν) m_f).toOuterMeasure
        {draw | Λ_heavy ⊆ observedModes draw}).toReal) ∧
    -- (2) Quantum mode sampler expected gate cost `≤ (2 + π)(qN + G) m_f ‖a‖₁ / √ν_f`
    (let good : SamplerIdx N d q → Prop := fun s => s.2.1 = 0 ∧ s.2.2 = (fun _ => false)
     let A := modeSamplerUnitary U D hl1 ψ₀ hψ₀
     ∃ r : ℕ,
       let Aamp := ampAmpIterate A samplerZero good ^ r * A
       let pAmp := ∑ s : SamplerIdx N d q,
         if good s then
           ‖(Aamp : Matrix (SamplerIdx N d q) (SamplerIdx N d q) ℂ) s samplerZero‖ ^ 2
         else 0
       (1 / 2 : ℝ) ≤ pAmp ∧
       (∀ ω : FreqVec d,
         ‖(Aamp : Matrix (SamplerIdx N d q) (SamplerIdx N d q) ℂ)
           (embedFreqVec ω, (0 : Fin q), fun _ => false) samplerZero‖ ^ 2 / pAmp =
           modeProb (unifBoxMeasure d) U ρ₀ O ω) ∧
       ((m_f : ℝ) * (1 / pAmp) * ((2 * r + 1 : ℝ) * ((q * N + G : ℕ) : ℝ)) ≤
         (2 + Real.pi) * ((q * N + G : ℕ) : ℝ) * (m_f : ℝ) * D.l1Norm / Real.sqrt ν)) ∧
    -- (3) On heavy-mode coverage, `n ≥ 4 d_q / (ε δ)` gives `R(h_q) ≤ ε` w.p. `≥ 1 - δ / 2`
    (∀ (draw : Fin m_f → FreqVec d), Λ_heavy ⊆ observedModes draw →
      ∀ (n : ℕ), 0 < n →
        4 * ((observedModes draw).card : ℝ) / (ε * δ) ≤ (n : ℝ) →
        1 - δ / 2 ≤
          (trainingMeasure d m n {T |
            expectedRisk (unifBoxMeasure d) (targetFn U ρ₀ O)
              (kernelSurrogate (observedModes draw) (fun i => (T i).1)
                (fun i => mShotLabel (targetFn U ρ₀ O) (T i))) ≤ ε}).toReal) := by
  refine ⟨fun draw => card_observedModes_le draw,
    mode_coverage_prob_ge U (pureDensity ψ₀) D.observable hε hδ hν m_f hmf,
    quantum_mode_sampler_complexity U D hl1 ψ₀ hψ₀ hν hν_le G m_f, ?_⟩
  intro draw hcov n hn hn_ge
  have htrunc : ∑ ω ∈ (observedModes draw)ᶜ,
      modeWeight (unifBoxMeasure d) U (pureDensity ψ₀) D.observable ω ≤ ε / 2 := by
    have hsub : (observedModes draw)ᶜ ⊆
        (heavyModes U (pureDensity ψ₀) D.observable M_lam
          (ε / (2 * secondMoment (targetFn U (pureDensity ψ₀) D.observable))))ᶜ :=
      Finset.compl_subset_compl.mpr hcov
    calc
      ∑ ω ∈ (observedModes draw)ᶜ,
          modeWeight (unifBoxMeasure d) U (pureDensity ψ₀) D.observable ω
        ≤ ∑ ω ∈ (heavyModes U (pureDensity ψ₀) D.observable M_lam
            (ε / (2 * secondMoment (targetFn U (pureDensity ψ₀) D.observable))))ᶜ,
            modeWeight (unifBoxMeasure d) U (pureDensity ψ₀) D.observable ω :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => modeWeight_nonneg _ _ _ _ ω
      _ ≤ secondMoment (targetFn U (pureDensity ψ₀) D.observable) *
            (ε / (2 * secondMoment (targetFn U (pureDensity ψ₀) D.observable))) :=
          heavyModes_tail_weight_le U (pureDensity ψ₀) D.observable hν hM (by positivity)
            (mem_boundedDSEClass.mp hDSE)
      _ = ε / 2 := by
          have hνne : secondMoment (targetFn U (pureDensity ψ₀) D.observable) ≠ 0 := hν.ne'
          field_simp [hνne]
  exact kernelSurrogate_risk_prob_ge hm hn U (pureDensity ψ₀) D.observable hf_bd
    (observedModes draw) hε hδ htrunc hn_ge

/-- Remark (Section 2.2, L321): when $\nu_f \le \epsilon$, the trivial constant zero surrogate
$h \equiv 0$ already achieves $\mathsf{R}(h) = \nu_f \le \epsilon$ with zero quantum queries. -/
theorem trivial_zero_surrogate_risk {d : ℕ} (f : (Fin d → ℝ) → ℝ) {ε : ℝ}
    (hν : secondMoment f ≤ ε) :
    expectedRisk (unifBoxMeasure d) f (fun _ => 0) ≤ ε := by
  have heq : expectedRisk (unifBoxMeasure d) f (fun _ => 0) = secondMoment f := by
    rw [expectedRisk_eq, secondMoment_eq]
    congr 1; funext x; ring
  rw [heq]; exact hν

/-- Unconditional non-degenerate joint-hypothesis witness for `theorem_prediction_error_bound`:
a $1$-qubit, $1$-parameter circuit with $O = Z_0$, $|\psi_0\rangle = |0\rangle$, $\nu_f = 1$,
$\mathcal{M}^{(1)} = 0 \le 1$, $\epsilon = 1/2$, $\delta = 1/2$, $m_f = 64$, $G = 1$, $m = 1$. -/
theorem witness_theorem_prediction_error_bound :
    ∃ (U : ParamCircuit 1 1) (D : PauliDecomposition 1 1)
      (ψ₀ : (Fin 1 → Bool) → ℂ),
      0 < D.l1Norm ∧
      (∑ x : Fin 1 → Bool, ‖ψ₀ x‖ ^ 2 = 1) ∧
      (∀ x : Fin 1 → ℝ, |targetFn U (pureDensity ψ₀) D.observable x| ≤ 1) ∧
      0 < secondMoment (targetFn U (pureDensity ψ₀) D.observable) ∧
      secondMoment (targetFn U (pureDensity ψ₀) D.observable) ≤ D.l1Norm ^ 2 ∧
      U ∈ boundedDSEClass (unifBoxMeasure 1) (pureDensity ψ₀) D.observable (Real.logb 2 3) := by
  let U : ParamCircuit 1 1 := { wires := fun _ => 0, blocks := fun _ => 1 }
  let D : PauliDecomposition 1 1 := { coeffs := fun _ => 1, paulis := fun _ => singleZ 0 }
  have hl1 : 0 < D.l1Norm := by rw [PauliDecomposition.l1Norm_eq]; simp [D]
  let ψ₀ : (Fin 1 → Bool) → ℂ := fun x => if x = fun _ => false then 1 else 0
  have hψ₀ : ∑ x : Fin 1 → Bool, ‖ψ₀ x‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp [ψ₀]
    · intro x _ hx; simp [ψ₀, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hobs : D.observable = pauliStringMatrix 1 (singleZ 0) := by
    rw [PauliDecomposition.observable_eq]; simp [D]
  have hf_eq : ∀ x : Fin 1 → ℝ, targetFn U (pureDensity ψ₀) D.observable x = 1 := by
    intro x
    have heval : (U.eval x : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
        (rzMatrix 1 0 (x 0) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
      simp [U, ParamCircuit.eval_succ, ParamCircuit.eval_zero]
    have hcomm : heisenbergObs U D.observable x = pauliStringMatrix 1 (singleZ 0) := by
      rw [heisenbergObs_eq, heval, hobs, rzMatrix_conj_eq, pauliStringMatrix_mul_self,
        Matrix.one_mul, sub_self, smul_zero, smul_zero, add_zero, sub_self, smul_zero, smul_zero,
        add_zero, ← two_smul ℂ, smul_smul]
      norm_num
    rw [targetFn_eq, hcomm, trace_pureDensity_mul]
    rw [Finset.sum_eq_single (fun _ => false)]
    · rw [Finset.sum_eq_single (fun _ => false)]
      · simp [ψ₀, pauliStringMatrix_apply, singleZ_apply]
      · intro b _ hb; simp [ψ₀, hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => by simp [ψ₀, ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hν_eq : secondMoment (targetFn U (pureDensity ψ₀) D.observable) = 1 := by
    rw [secondMoment_eq]
    simp_rw [hf_eq, one_pow, integral_const, probReal_univ, one_smul]
  refine ⟨U, D, ψ₀, hl1, hψ₀, fun x => by rw [hf_eq]; norm_num, by rw [hν_eq]; norm_num, ?_, ?_⟩
  · rw [hν_eq, PauliDecomposition.l1Norm_eq]; simp [D]
  · rw [mem_boundedDSEClass]
    have h := dse_le_mul_logb_three (N := 1) (d := 1) zero_lt_one (unifBoxMeasure 1) U
      (pureDensity ψ₀) D.observable
    simpa using h

end Papers.arxiv_2608_02325
