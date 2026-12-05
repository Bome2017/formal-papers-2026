module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ammar Mahran, Artavazd Maranjyan, Peter
   Richtárik, "Rescaled Asynchronous SGD: Optimal Distributed Optimization under Data and System
   Heterogeneity", arXiv:2605.13434 (v1), https://arxiv.org/abs/2605.13434. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13434.Stochastic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cycle Bias Bounds and Delay Path Combinatorics (Lemmas 2, 3, 5, and 6)

Pointwise and expected cycle bias bounds (`lemma:bias-i`), delay path telescoping bounds
(`lemma:bias-ii`), combinatorial path inversion, the expected squared stochastic-gradient sum
`Q_M` (`lemma:bias-iv`), and the cumulative cycle bias bound (`lemma:bias-term`) for
Mahran–Maranjyan–Richtárik (`arXiv:2605.13434v1`).

## Main declarations

* `norm_cycleBias_sq_le`, `integral_norm_cycleBias_sq_le`: Lemma 2 (`lemma:bias-i`).
* `lastModelStep`, `delayPathSet`, `delayPathSet_card_le`,
  `norm_cyclicWorkerModel_sub_cycleIterate_sq_le`,
  `integral_norm_cyclicWorkerModel_sub_cycleIterate_sq_le`: Lemma 3 (`lemma:bias-ii`).
* `cycleGradSqSum`, `cycleGradSqSum_le`, `cycleGradSqSum_le_div`: Lemma 5 (`lemma:bias-iv`).
* `sum_integral_norm_cycleBias_sq_le`, `sum_integral_norm_cycleBias_sq_le_div`:
  Lemma 6 (`lemma:bias-term`).

## Source correspondence

Compiled source `arxiv_asgd.tex` (`arXiv:2605.13434v1`):

* `\label{lemma:bias-i}` (L1036–1061): `norm_cycleBias_sq_le`,
  `integral_norm_cycleBias_sq_le`.
* `\label{lemma:bias-ii}` (L1063–1088): `delayPathSet`, `delayPathSet_card_le`,
  `norm_cyclicWorkerModel_sub_cycleIterate_sq_le`,
  `integral_norm_cyclicWorkerModel_sub_cycleIterate_sq_le`.
* `\label{lemma:bias-iv}` (L1119–1176): `cycleGradSqSum`, `cycleGradSqSum_le`,
  `cycleGradSqSum_le_div`.
* `\label{lemma:bias-term}` (L1178–1211): `sum_integral_norm_cycleBias_sq_le`,
  `sum_integral_norm_cycleBias_sq_le_div`.

## Formalization Notes

None in the definitions and statements formalized in this module.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2605_13434

/-! ### Cycle Bias Smoothness Bound (Lemma 2) -/

section Lemma2

variable {n K : ℕ} {Ω E Ξ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Lemma 2 (`lemma:bias-i`, pointwise): under local `L_i`-smoothness (`L_max = max_i L_i`),
`‖b_m‖^2 ≤ A L_max^2 ∑_k ‖y_{k, i_k}^m - x^m‖^2`. -/
theorem norm_cycleBias_sq_le [NeZero n] (hK : 0 < K) (sched : Fin K → Fin n) (γ_w : Fin n → ℝ)
    (F_loc : Fin n → E → ℝ) (L_loc : Fin n → ℝ)
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_loc i) (F_loc i) (gradient (F_loc i)))
    (g_seq : ℕ → E → E) (x₀ : E) (m : ℕ) :
    ‖cycleBias hK sched γ_w F_loc g_seq x₀ m‖ ^ 2 ≤
      sumSqStepsize γ_w sched * maxSmooth L_loc ^ 2 *
        ∑ k : Fin K, ‖cyclicWorkerModel hK sched γ_w g_seq x₀ m k.val (sched k) -
          cycleIterate hK sched γ_w g_seq x₀ m‖ ^ 2 := by
  let v : Fin K → E := fun k ↦
    gradient (F_loc (sched k)) (cyclicWorkerModel hK sched γ_w g_seq x₀ m k.val (sched k)) -
      gradient (F_loc (sched k)) (cycleIterate hK sched γ_w g_seq x₀ m)
  have hnorm : ‖cycleBias hK sched γ_w F_loc g_seq x₀ m‖ ≤
      ∑ k : Fin K, |γ_w (sched k)| * ‖v k‖ := by
    rw [cycleBias_def]
    refine (norm_sum_le Finset.univ _).trans ?_
    exact Finset.sum_le_sum fun k _ ↦ by rw [norm_smul, Real.norm_eq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
    (fun k ↦ |γ_w (sched k)|) (fun k ↦ ‖v k‖)
  have hsq : ‖cycleBias hK sched γ_w F_loc g_seq x₀ m‖ ^ 2 ≤
      sumSqStepsize γ_w sched * ∑ k : Fin K, ‖v k‖ ^ 2 := by
    calc ‖cycleBias hK sched γ_w F_loc g_seq x₀ m‖ ^ 2
        ≤ (∑ k : Fin K, |γ_w (sched k)| * ‖v k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ (∑ k : Fin K, |γ_w (sched k)| ^ 2) * ∑ k : Fin K, ‖v k‖ ^ 2 := hcs
      _ = sumSqStepsize γ_w sched * ∑ k : Fin K, ‖v k‖ ^ 2 := by
          rw [sumSqStepsize_def]
          simp only [sq_abs]
  have hLmax_nn : 0 ≤ maxSmooth L_loc := maxSmooth_nonneg fun i ↦ (hsmooth i).nonneg
  have hv_le : ∑ k : Fin K, ‖v k‖ ^ 2 ≤ maxSmooth L_loc ^ 2 *
      ∑ k : Fin K, ‖cyclicWorkerModel hK sched γ_w g_seq x₀ m k.val (sched k) -
        cycleIterate hK sched γ_w g_seq x₀ m‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hlip : ‖v k‖ ≤ maxSmooth L_loc *
        ‖cyclicWorkerModel hK sched γ_w g_seq x₀ m k.val (sched k) -
          cycleIterate hK sched γ_w g_seq x₀ m‖ :=
      ((hsmooth (sched k)).lipschitz
        (cyclicWorkerModel hK sched γ_w g_seq x₀ m k.val (sched k))
        (cycleIterate hK sched γ_w g_seq x₀ m)).trans
        (mul_le_mul_of_nonneg_right (le_maxSmooth L_loc (sched k)) (norm_nonneg _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hlip 2).trans_eq (by ring)
  have hA_nn : 0 ≤ sumSqStepsize γ_w sched := by
    rw [sumSqStepsize_def]
    exact Finset.sum_nonneg fun k _ ↦ sq_nonneg (γ_w (sched k))
  exact hsq.trans ((mul_le_mul_of_nonneg_left hv_le hA_nn).trans_eq (by ring))

/-- Lemma 2 (`lemma:bias-i`, expectation):
`E[‖b_m‖^2] ≤ A L_max^2 ∑_k E[‖y_{k, i_k}^m - x^m‖^2]`. -/
theorem integral_norm_cycleBias_sq_le [NeZero n] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hK : 0 < K) (sched : Fin K → Fin n) (γ_w : Fin n → ℝ) (F_loc : Fin n → E → ℝ)
    (L_loc : Fin n → ℝ) (g : Fin n → E → Ξ → E) (D : Fin n → Measure Ξ) {σ : ℝ} (x₀ : E)
    (ξ : ℕ → Ω → Ξ) (hξ : ∀ t, Measurable (ξ t)) (hξ_indep : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker hK sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hVar : BoundedGradVariance F_loc g D σ)
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_loc i) (F_loc i) (gradient (F_loc i)))
    (m : ℕ) :
    ∫ ω, ‖cycleBias hK sched γ_w F_loc (stochGradSeq hK sched g ξ ω) x₀ m‖ ^ 2 ∂μ ≤
      sumSqStepsize γ_w sched * maxSmooth L_loc ^ 2 *
        ∑ k : Fin K, ∫ ω, ‖cyclicWorkerModel hK sched γ_w
          (stochGradSeq hK sched g ξ ω) x₀ m k.val (sched k) -
          cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m‖ ^ 2 ∂μ := by
  have hy_L2 : ∀ k : Fin K, MemLp (fun ω ↦ cyclicWorkerModel hK sched γ_w
      (stochGradSeq hK sched g ξ ω) x₀ m k.val (sched k)) 2 μ := fun k ↦ by
    simp_rw [cyclicWorkerModel_eq_asgdWorkerModel hK sched γ_w _ x₀ (Nat.le_of_lt k.isLt)
      (sched k)]
    exact (asgdState_memLp_two_of_hasLipschitzGrad hK sched γ_w F_loc L_loc g D x₀ ξ hξ hξ_indep
      hξ_law hg_meas hVar hsmooth (m * K + k.val)).2 (sched k)
  have hx_L2 : MemLp (fun ω ↦ cycleIterate hK sched γ_w
      (stochGradSeq hK sched g ξ ω) x₀ m) 2 μ := by
    simp_rw [cycleIterate_eq_asgdIterate hK sched γ_w _ x₀ m]
    exact (asgdState_memLp_two_of_hasLipschitzGrad hK sched γ_w F_loc L_loc g D x₀ ξ hξ hξ_indep
      hξ_law hg_meas hVar hsmooth (m * K)).1
  have hb_L2 : MemLp (fun ω ↦ cycleBias hK sched γ_w F_loc
      (stochGradSeq hK sched g ξ ω) x₀ m) 2 μ :=
    cycleBias_memLp_two_of_grad_memLp hK sched γ_w F_loc _ x₀ m
      (fun k ↦ memLp_gradient_of_hasLipschitzGrad_of_memLp_two (hsmooth (sched k)) (hy_L2 k))
      (fun k ↦ memLp_gradient_of_hasLipschitzGrad_of_memLp_two (hsmooth (sched k)) hx_L2)
  have hint_diff : ∀ k : Fin K, Integrable (fun ω ↦
      ‖cyclicWorkerModel hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m k.val (sched k) -
        cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m‖ ^ 2) μ :=
    fun k ↦ ((hy_L2 k).sub hx_L2).integrable_norm_pow (by norm_num)
  have hint_sum : Integrable (fun ω ↦ sumSqStepsize γ_w sched * maxSmooth L_loc ^ 2 *
      ∑ k : Fin K, ‖cyclicWorkerModel hK sched γ_w
        (stochGradSeq hK sched g ξ ω) x₀ m k.val (sched k) -
        cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m‖ ^ 2) μ :=
    (integrable_finsetSum Finset.univ fun k _ ↦ hint_diff k).const_mul _
  have hmono := integral_mono (hb_L2.integrable_norm_pow (by norm_num)) hint_sum fun ω ↦
    norm_cycleBias_sq_le hK sched γ_w F_loc L_loc hsmooth (stochGradSeq hK sched g ξ ω) x₀ m
  refine hmono.trans_eq ?_
  rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hint_diff k]

end Lemma2

/-! ### Delay Path Telescoping Bound (Lemma 3) and Combinatorial Inversion -/

section Lemma3AndInversion

/-- Global step index `t₀ ≤ m * K + k` whose server iterate equals `y_{k, i_k}^m`. -/
def lastModelStep {n K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (m : ℕ) (k : Fin K) : ℕ :=
  let S := (Finset.range (m * K + k.val)).filter fun s ↦ periodicWorker hK sched s = sched k
  if hS : S.Nonempty then S.max' hS + 1 else 0

/-- Defining equation for `lastModelStep`. -/
theorem lastModelStep_def {n K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (m : ℕ) (k : Fin K) :
    lastModelStep hK sched m k =
      let S := (Finset.range (m * K + k.val)).filter fun s ↦ periodicWorker hK sched s = sched k
      if hS : S.Nonempty then S.max' hS + 1 else 0 := by rfl

/-- Delay path index set `ℐ_k^m ⊆ Fin K × ℕ` between `y_{k, i_k}^m` and `x^m`
(`lemma:bias-ii`). -/
def delayPathSet {n K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (m : ℕ) (k : Fin K) :
    Finset (Fin K × ℕ) :=
  let t₀ := lastModelStep hK sched m k
  if 1 ≤ m ∧ t₀ ≤ m * K then
    (Finset.univ.filter fun l : Fin K ↦ t₀ - (m - 1) * K ≤ l.val) ×ˢ {m - 1}
  else
    (Finset.univ.filter fun l : Fin K ↦ l.val < t₀ - m * K) ×ˢ {m}

/-- Defining equation for `delayPathSet`. -/
theorem delayPathSet_def {n K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (m : ℕ) (k : Fin K) :
    delayPathSet hK sched m k =
      let t₀ := lastModelStep hK sched m k
      if 1 ≤ m ∧ t₀ ≤ m * K then
        (Finset.univ.filter fun l : Fin K ↦ t₀ - (m - 1) * K ≤ l.val) ×ˢ {m - 1}
      else
        (Finset.univ.filter fun l : Fin K ↦ l.val < t₀ - m * K) ×ˢ {m} := by rfl

/-- Every delay path contains at most `K` updates (`|ℐ_k^m| ≤ K`). -/
theorem delayPathSet_card_le {n K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (m : ℕ) (k : Fin K) :
    (delayPathSet hK sched m k).card ≤ K := by
  rw [delayPathSet_def]; dsimp only
  split_ifs with h
  · calc ((Finset.univ.filter fun l : Fin K ↦
            lastModelStep hK sched m k - (m - 1) * K ≤ l.val) ×ˢ {m - 1}).card
        = (Finset.univ.filter fun l : Fin K ↦
            lastModelStep hK sched m k - (m - 1) * K ≤ l.val).card * 1 := by
          rw [Finset.card_product, Finset.card_singleton]
      _ ≤ (Finset.univ : Finset (Fin K)).card := by
          rw [mul_one]; exact Finset.card_filter_le _ _
      _ = K := Fintype.card_fin K
  · calc ((Finset.univ.filter fun l : Fin K ↦
            l.val < lastModelStep hK sched m k - m * K) ×ˢ {m}).card
        = (Finset.univ.filter fun l : Fin K ↦
            l.val < lastModelStep hK sched m k - m * K).card * 1 := by
          rw [Finset.card_product, Finset.card_singleton]
      _ ≤ (Finset.univ : Finset (Fin K)).card := by
          rw [mul_one]; exact Finset.card_filter_le _ _
      _ = K := Fintype.card_fin K

private lemma lastModelStep_bounds {n K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (m : ℕ)
    (k : Fin K) :
    lastModelStep hK sched m k ≤ m * K + k.val ∧
      (1 ≤ m → (m - 1) * K + k.val + 1 ≤ lastModelStep hK sched m k) := by
  let S := (Finset.range (m * K + k.val)).filter fun s ↦ periodicWorker hK sched s = sched k
  refine ⟨?_, fun hm ↦ ?_⟩
  · rw [lastModelStep_def]; dsimp only
    split_ifs with hS
    · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S hS)).1
    · exact Nat.zero_le _
  · have hmem : (m - 1) * K + k.val ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by nlinarith [Nat.sub_add_cancel hm]),
        periodicWorker_mul_add hK sched (m - 1) k.isLt⟩
    have hS : S.Nonempty := ⟨_, hmem⟩
    rw [lastModelStep_def]; dsimp only; split_ifs with hS'
    · exact Nat.add_le_add_right (Finset.le_max' S _ hmem) 1
    · exact absurd hS hS'

/-- Every update `(k', m') ∈ ℐ_k^m` belongs to cycle `m' ≤ m` and lies in the window
`m' K + k' < m K + k < m' K + k' + K`. -/
theorem mem_delayPathSet_window {n K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (m : ℕ)
    (k : Fin K) {p : Fin K × ℕ} (hp : p ∈ delayPathSet hK sched m k) :
    p.2 ≤ m ∧ p.2 * K + p.1.val < m * K + k.val ∧ m * K + k.val < p.2 * K + p.1.val + K := by
  obtain ⟨ht₀_hi, ht₀_lo⟩ := lastModelStep_bounds hK sched m k
  rw [delayPathSet_def] at hp; dsimp only at hp
  split_ifs at hp with h
  · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_singleton] at hp
    rcases hp with ⟨⟨_, hle⟩, hp2⟩
    rw [hp2]
    have hlo := ht₀_lo h.1
    have h1 : (m - 1) * K + p.1.val < m * K + k.val := by
      calc (m - 1) * K + p.1.val < (m - 1) * K + K := Nat.add_lt_add_left p.1.isLt _
        _ = m * K := by rw [← Nat.add_one_mul, Nat.sub_add_cancel h.1]
        _ ≤ m * K + k.val := Nat.le_add_right _ _
    have h2 : m * K + k.val < (m - 1) * K + p.1.val + K := by
      have hkm : (m - 1) * K + k.val + 1 ≤ lastModelStep hK sched m k := hlo
      have ht_ge : (m - 1) * K ≤ lastModelStep hK sched m k := by omega
      have hstep : lastModelStep hK sched m k ≤ (m - 1) * K + p.1.val := by omega
      have : m * K = (m - 1) * K + K := by rw [← Nat.add_one_mul, Nat.sub_add_cancel h.1]
      omega
    exact ⟨Nat.sub_le m 1, h1, h2⟩
  · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_singleton] at hp
    rcases hp with ⟨⟨_, hlt⟩, hp2⟩
    rw [hp2]
    have hle : m * K ≤ lastModelStep hK sched m k := by
      by_cases hm : 1 ≤ m
      · have hnot : ¬ (lastModelStep hK sched m k ≤ m * K) := fun hle' ↦ h ⟨hm, hle'⟩
        exact Nat.le_of_lt (Nat.lt_of_not_le hnot)
      · rw [show m = 0 by omega, Nat.zero_mul]; exact Nat.zero_le _
    have h1 : m * K + p.1.val < m * K + k.val := by omega
    have h2 : m * K + k.val < m * K + p.1.val + K := by have := k.isLt; omega
    exact ⟨le_rfl, h1, h2⟩

private lemma workerModel_eq_asgdIterate_lastModelStep {n K : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] (hK : 0 < K) (sched : Fin K → Fin n) (γ_w : Fin n → ℝ) (g_seq : ℕ → E → E)
    (x₀ : E) (m : ℕ) (k : Fin K) :
    cyclicWorkerModel hK sched γ_w g_seq x₀ m k.val (sched k) =
      asgdIterate x₀ (periodicWorker hK sched) (workerStepsize hK sched γ_w) g_seq
        (lastModelStep hK sched m k) := by
  let w := periodicWorker hK sched
  let η := workerStepsize hK sched γ_w
  let t := m * K + k.val
  let S := (Finset.range t).filter fun s ↦ w s = sched k
  rw [cyclicWorkerModel_eq_asgdWorkerModel hK sched γ_w g_seq x₀ (Nat.le_of_lt k.isLt),
    lastModelStep_def]
  change asgdWorkerModel x₀ w η g_seq t (sched k) =
    asgdIterate x₀ w η g_seq (if hS : S.Nonempty then S.max' hS + 1 else 0)
  split_ifs with hS
  · let s := S.max' hS
    have hs_mem := Finset.max'_mem S hS
    have hs_lt : s < t := Finset.mem_range.mp (Finset.mem_filter.mp hs_mem).1
    have hs_w : w s = sched k := (Finset.mem_filter.mp hs_mem).2
    have hno : ∀ u, s < u → u < t → w u ≠ sched k := fun u hu1 hu2 huw ↦ by
      have hum : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu2, huw⟩
      have := Finset.le_max' S u hum; change u ≤ s at this; omega
    have hinv : ∀ j, j ≤ t - (s + 1) →
        asgdWorkerModel x₀ w η g_seq (s + 1 + j) (sched k) =
          asgdIterate x₀ w η g_seq (s + 1) := fun j hj ↦ by
      induction j with
      | zero => rw [Nat.add_zero, ← hs_w, asgdWorkerModel_succ_self]
      | succ j ih =>
        rw [← Nat.add_assoc, asgdWorkerModel_succ_ne _ _ _ _ (s + 1 + j)
          (hno _ (by omega) (by omega)).symm, ih (Nat.le_of_succ_le hj)]
    have hf := hinv (t - (s + 1)) le_rfl
    rwa [Nat.add_sub_of_le (by omega)] at hf
  · have hno : ∀ u, u < t → w u ≠ sched k := fun u hu huw ↦
      hS ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, huw⟩⟩
    have hinv : ∀ j, j ≤ t → asgdWorkerModel x₀ w η g_seq j (sched k) = x₀ := fun j hj ↦ by
      induction j with
      | zero => exact asgdWorkerModel_zero _ _ _ _ _
      | succ j ih =>
        rw [asgdWorkerModel_succ_ne _ _ _ _ j (hno j (by omega)).symm, ih (Nat.le_of_succ_le hj)]
    simpa only [asgdIterate_zero] using hinv t le_rfl

private lemma asgdIterate_sub_eq_sum_Ico {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ : E) (w : ℕ → Fin n) (η : ℕ → ℝ) (g_seq : ℕ → E → E) {a b : ℕ} (hab : a ≤ b) :
    asgdIterate x₀ w η g_seq a - asgdIterate x₀ w η g_seq b =
      ∑ s ∈ Finset.Ico a b,
        η s • g_seq s (asgdWorkerModel x₀ w η g_seq s (w s)) := by
  have hk : ∀ d : ℕ, asgdIterate x₀ w η g_seq a - asgdIterate x₀ w η g_seq (a + d) =
      ∑ s ∈ Finset.Ico a (a + d),
        η s • g_seq s (asgdWorkerModel x₀ w η g_seq s (w s)) := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a d), ← ih,
        asgdIterate_succ]
      abel
  have h := hk (b - a)
  rwa [Nat.add_sub_of_le hab] at h

private lemma sum_delayPathSet_eq_sum_Ico {n K : ℕ} {E : Type*} [AddCommGroup E]
    (hK : 0 < K) (sched : Fin K → Fin n) (m : ℕ) (k : Fin K) (f : ℕ → E) :
    ∑ p ∈ delayPathSet hK sched m k, f (p.2 * K + p.1.val) =
      ∑ s ∈ Finset.Ico (min (lastModelStep hK sched m k) (m * K))
        (max (lastModelStep hK sched m k) (m * K)), f s := by
  obtain ⟨ht₀_hi, ht₀_lo⟩ := lastModelStep_bounds hK sched m k
  rw [delayPathSet_def]; dsimp only
  split_ifs with h
  · have hmin : min (lastModelStep hK sched m k) (m * K) = lastModelStep hK sched m k :=
      min_eq_left h.2
    have hmax : max (lastModelStep hK sched m k) (m * K) = m * K := max_eq_right h.2
    rw [hmin, hmax]
    have hm1K : (m - 1) * K + K = m * K := by rw [← Nat.add_one_mul, Nat.sub_add_cancel h.1]
    have ht_ge : (m - 1) * K ≤ lastModelStep hK sched m k := le_trans (Nat.le_add_right _ _)
      (le_trans (Nat.le_succ _) (ht₀_lo h.1))
    refine Finset.sum_bij (fun (p : Fin K × ℕ) _ ↦ p.2 * K + p.1.val) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro p hp
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_singleton] at hp
      rw [Finset.mem_Ico, hp.2]
      refine ⟨by omega, ?_⟩
      calc (m - 1) * K + p.1.val < (m - 1) * K + K := Nat.add_lt_add_left p.1.isLt _
        _ = m * K := hm1K
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
      rw [hp₁.2, hp₂.2] at heq
      exact Prod.ext (Fin.ext (by omega)) (hp₁.2.trans hp₂.2.symm)
    · intro s hs
      rw [Finset.mem_Ico] at hs
      have hslt : s - (m - 1) * K < K := by omega
      refine ⟨(⟨s - (m - 1) * K, hslt⟩, m - 1), ?_, by dsimp only; omega⟩
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
  · have hle : m * K ≤ lastModelStep hK sched m k := by
      by_cases hm : 1 ≤ m
      · exact Nat.le_of_lt (Nat.lt_of_not_le fun hle' ↦ h ⟨hm, hle'⟩)
      · rw [show m = 0 by omega, Nat.zero_mul]; exact Nat.zero_le _
    rw [min_eq_right hle, max_eq_left hle]
    refine Finset.sum_bij (fun (p : Fin K × ℕ) _ ↦ p.2 * K + p.1.val) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro p hp
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_singleton] at hp
      rw [Finset.mem_Ico, hp.2]; exact ⟨Nat.le_add_right _ _, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
      rw [hp₁.2, hp₂.2] at heq
      exact Prod.ext (Fin.ext (by omega)) (hp₁.2.trans hp₂.2.symm)
    · intro s hs
      rw [Finset.mem_Ico] at hs
      have hslt : s - m * K < K := by omega
      refine ⟨(⟨s - m * K, hslt⟩, m), ?_, by dsimp only; omega⟩
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩

/-- Lemma 3 (`lemma:bias-ii`, pointwise):
`‖y_{k, i_k}^m - x^m‖^2 ≤ K ∑_{(l,c) ∈ ℐ_k^m} γ_{i_l}^2 ‖g_{cK+l}(y_{l,i_l}^c)‖^2`. -/
theorem norm_cyclicWorkerModel_sub_cycleIterate_sq_le {n K : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hK : 0 < K) (sched : Fin K → Fin n)
    (γ_w : Fin n → ℝ) (g_seq : ℕ → E → E) (x₀ : E) (m : ℕ) (k : Fin K) :
    ‖cyclicWorkerModel hK sched γ_w g_seq x₀ m k.val (sched k) -
        cycleIterate hK sched γ_w g_seq x₀ m‖ ^ 2 ≤
      (K : ℝ) * ∑ p ∈ delayPathSet hK sched m k, (γ_w (sched p.1)) ^ 2 *
        ‖g_seq (p.2 * K + p.1.val)
          (cyclicWorkerModel hK sched γ_w g_seq x₀ p.2 p.1.val (sched p.1))‖ ^ 2 := by
  let w := periodicWorker hK sched
  let η := workerStepsize hK sched γ_w
  let f : ℕ → E := fun s ↦ η s • g_seq s (asgdWorkerModel x₀ w η g_seq s (w s))
  have hnorm_eq : ‖cyclicWorkerModel hK sched γ_w g_seq x₀ m k.val (sched k) -
      cycleIterate hK sched γ_w g_seq x₀ m‖ =
      ‖∑ p ∈ delayPathSet hK sched m k, f (p.2 * K + p.1.val)‖ := by
    rw [workerModel_eq_asgdIterate_lastModelStep, cycleIterate_eq_asgdIterate,
      sum_delayPathSet_eq_sum_Ico]
    by_cases hle : lastModelStep hK sched m k ≤ m * K
    · rw [min_eq_left hle, max_eq_right hle, ← asgdIterate_sub_eq_sum_Ico x₀ w η g_seq hle]
    · have hge := Nat.le_of_lt (Nat.lt_of_not_le hle)
      rw [min_eq_right hge, max_eq_left hge, ← asgdIterate_sub_eq_sum_Ico x₀ w η g_seq hge,
        norm_sub_rev]
  have hsq : ‖∑ p ∈ delayPathSet hK sched m k, f (p.2 * K + p.1.val)‖ ^ 2 ≤
      ((delayPathSet hK sched m k).card : ℝ) *
        ∑ p ∈ delayPathSet hK sched m k, ‖f (p.2 * K + p.1.val)‖ ^ 2 := by
    have htri : ‖∑ p ∈ delayPathSet hK sched m k, f (p.2 * K + p.1.val)‖ ≤
        ∑ p ∈ delayPathSet hK sched m k, 1 * ‖f (p.2 * K + p.1.val)‖ := by
      simpa only [one_mul] using
        norm_sum_le (delayPathSet hK sched m k) (fun p ↦ f (p.2 * K + p.1.val))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (delayPathSet hK sched m k)
      (fun _ ↦ (1 : ℝ)) (fun p ↦ ‖f (p.2 * K + p.1.val)‖)
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  have hterm : ∑ p ∈ delayPathSet hK sched m k, ‖f (p.2 * K + p.1.val)‖ ^ 2 =
      ∑ p ∈ delayPathSet hK sched m k, (γ_w (sched p.1)) ^ 2 *
        ‖g_seq (p.2 * K + p.1.val)
          (cyclicWorkerModel hK sched γ_w g_seq x₀ p.2 p.1.val (sched p.1))‖ ^ 2 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [f]
    have hwk : w (p.2 * K + p.1.val) = sched p.1 := periodicWorker_mul_add hK sched p.2 p.1.isLt
    have hy : asgdWorkerModel x₀ w η g_seq (p.2 * K + p.1.val) (w (p.2 * K + p.1.val)) =
        cyclicWorkerModel hK sched γ_w g_seq x₀ p.2 p.1.val (sched p.1) := by
      rw [hwk, cyclicWorkerModel_eq_asgdWorkerModel hK sched γ_w g_seq x₀ (Nat.le_of_lt p.1.isLt)]
    rw [hy, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp [η, workerStepsize_apply]
  rw [hnorm_eq]
  refine hsq.trans ?_
  rw [hterm]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (delayPathSet_card_le hK sched m k))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Lemma 3 (`lemma:bias-ii`, expectation):
`E[‖y_{k, i_k}^m - x^m‖^2] ≤ K ∑_{(l,c) ∈ ℐ_k^m} γ_{i_l}^2 E[‖g_{cK+l}(y_{l,i_l}^c)‖^2]`. -/
theorem integral_norm_cyclicWorkerModel_sub_cycleIterate_sq_le {n K : ℕ} {Ω E Ξ : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [MeasurableSpace Ξ] (hK : 0 < K) (sched : Fin K → Fin n)
    (γ_w : Fin n → ℝ) (F_loc : Fin n → E → ℝ) (g : Fin n → E → Ξ → E) (D : Fin n → Measure Ξ)
    {σ : ℝ} (x₀ : E) (ξ : ℕ → Ω → Ξ) (hξ : ∀ t, Measurable (ξ t)) (hξ_indep : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker hK sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hVar : BoundedGradVariance F_loc g D σ)
    (hlin : ∀ i : Fin n, ∃ C M : ℝ, ∀ x : E, ‖gradient (F_loc i) x‖ ≤ C + M * ‖x‖)
    (m : ℕ) (k : Fin K) :
    ∫ ω, ‖cyclicWorkerModel hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m k.val (sched k) -
        cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m‖ ^ 2 ∂μ ≤
      (K : ℝ) * ∑ p ∈ delayPathSet hK sched m k, (γ_w (sched p.1)) ^ 2 *
        ∫ ω, ‖g (sched p.1)
          (cyclicWorkerModel hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ p.2 p.1.val
            (sched p.1)) (ξ (p.2 * K + p.1.val) ω)‖ ^ 2 ∂μ := by
  have hy_L2 : MemLp (fun ω ↦ cyclicWorkerModel hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m
      k.val (sched k)) 2 μ := by
    simp_rw [cyclicWorkerModel_eq_asgdWorkerModel hK sched γ_w _ x₀ (Nat.le_of_lt k.isLt)]
    exact (asgdState_memLp_two_of_linear_grad_bound hK sched γ_w F_loc g D x₀ ξ hξ hξ_indep hξ_law
      hg_meas hVar hlin (m * K + k.val)).2 (sched k)
  have hx_L2 : MemLp (fun ω ↦ cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m) 2
      μ := by
    simp_rw [cycleIterate_eq_asgdIterate hK sched γ_w _ x₀ m]
    exact (asgdState_memLp_two_of_linear_grad_bound hK sched γ_w F_loc g D x₀ ξ hξ hξ_indep hξ_law
      hg_meas hVar hlin (m * K)).1
  have hg_int : ∀ p : Fin K × ℕ, Integrable (fun ω ↦ (γ_w (sched p.1)) ^ 2 *
      ‖g (sched p.1) (cyclicWorkerModel hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ p.2 p.1.val
        (sched p.1)) (ξ (p.2 * K + p.1.val) ω)‖ ^ 2) μ := fun p ↦ by
    have hp := stochGrad_memLp_two_of_linear_grad_bound hK sched γ_w F_loc g D x₀ ξ hξ hξ_indep
      hξ_law hg_meas hVar hlin (p.2 * K + p.1.val)
    simp_rw [periodicWorker_mul_add hK sched p.2 p.1.isLt,
      ← cyclicWorkerModel_eq_asgdWorkerModel hK sched γ_w _ x₀ (Nat.le_of_lt p.1.isLt)] at hp
    exact (hp.integrable_norm_pow (by norm_num)).const_mul _
  have hint_rhs : Integrable (fun ω ↦ (K : ℝ) * ∑ p ∈ delayPathSet hK sched m k,
      (γ_w (sched p.1)) ^ 2 * ‖g (sched p.1) (cyclicWorkerModel hK sched γ_w
        (stochGradSeq hK sched g ξ ω) x₀ p.2 p.1.val (sched p.1))
        (ξ (p.2 * K + p.1.val) ω)‖ ^ 2) μ :=
    (integrable_finsetSum _ fun p _ ↦ hg_int p).const_mul _
  have hmono := integral_mono ((hy_L2.sub hx_L2).integrable_norm_pow (by norm_num)) hint_rhs
    fun ω ↦ (norm_cyclicWorkerModel_sub_cycleIterate_sq_le hK sched γ_w
      (stochGradSeq hK sched g ξ ω) x₀ m k).trans_eq (by
        congr 1
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [stochGradSeq_apply, periodicWorker_mul_add hK sched p.2 p.1.isLt])
  refine hmono.trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ fun p _ ↦ hg_int p]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [integral_const_mul]

private lemma sum_delayPathSet_inversion {n K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n)
    (M : ℕ) (u : ℕ → Fin K → ℝ) (f : Fin K → ℕ → ℝ)
    (hu : ∀ m k, 0 ≤ u m k) (hf : ∀ k m, 0 ≤ f k m) :
    ∑ m ∈ Finset.range M, ∑ k : Fin K, u m k * ∑ p ∈ delayPathSet hK sched m k, f p.1 p.2 ≤
      ∑ m' ∈ Finset.range M, ∑ k' : Fin K, f k' m' *
        ∑ s ∈ Finset.Ioo (m' * K + k'.val) (m' * K + k'.val + K),
          u (s / K) ⟨s % K, Nat.mod_lt s hK⟩ := by
  let S : Finset (ℕ × Fin K) := Finset.range M ×ˢ Finset.univ
  have hrew : ∑ q ∈ S, ∑ r ∈ S,
        (if (r.2, r.1) ∈ delayPathSet hK sched q.1 q.2 then u q.1 q.2 * f r.2 r.1 else 0) =
      ∑ m ∈ Finset.range M, ∑ k : Fin K,
        u m k * ∑ p ∈ delayPathSet hK sched m k, f p.1 p.2 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun r _ ↦ (r.2, r.1))
      (fun r hr ↦ (Finset.mem_filter.mp hr).2)
      (fun r₁ _ r₂ _ h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
      (fun p hp ↦ ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (lt_of_le_of_lt (mem_delayPathSet_window hK sched m k hp).1
          (Finset.mem_range.mp hm)), Finset.mem_univ _⟩, hp⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [← hrew, Finset.sum_comm, Finset.sum_product]
  refine Finset.sum_le_sum fun m' _ ↦ Finset.sum_le_sum fun k' _ ↦ ?_
  let idx : ℕ × Fin K → ℕ := fun q ↦ q.1 * K + q.2.val
  have hidx_div : ∀ q : ℕ × Fin K, idx q / K = q.1 := fun q ↦ by
    dsimp only [idx]; rw [mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt q.2.isLt, add_zero]
  have hidx_mod : ∀ q : ℕ × Fin K, idx q % K = q.2.val := fun q ↦ by
    dsimp only [idx]; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q.2.isLt]
  have hidx_inj : Set.InjOn idx S := fun q₁ _ q₂ _ heq ↦ by
    have hd := congrArg (· / K) heq
    have hm := congrArg (· % K) heq
    rw [hidx_div q₁, hidx_div q₂] at hd
    rw [hidx_mod q₁, hidx_mod q₂] at hm
    exact Prod.ext hd (Fin.ext hm)
  let T := S.filter (fun q ↦ idx q ∈ Finset.Ioo (idx (m', k')) (idx (m', k') + K))
  calc ∑ q ∈ S, (if (k', m') ∈ delayPathSet hK sched q.1 q.2 then u q.1 q.2 * f k' m' else 0)
      ≤ ∑ q ∈ S, if idx q ∈ Finset.Ioo (idx (m', k')) (idx (m', k') + K)
          then f k' m' * u q.1 q.2 else 0 := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        split_ifs with hp hw
        · rw [mul_comm]
        · exact absurd (Finset.mem_Ioo.mpr (mem_delayPathSet_window hK sched q.1 q.2 hp).2) hw
        · exact mul_nonneg (hf k' m') (hu q.1 q.2)
        · exact le_rfl
    _ = f k' m' * ∑ q ∈ T, u q.1 q.2 := by
        rw [Finset.mul_sum, ← Finset.sum_filter]
    _ ≤ f k' m' * ∑ s ∈ Finset.Ioo (idx (m', k')) (idx (m', k') + K),
          u (s / K) ⟨s % K, Nat.mod_lt s hK⟩ := by
        refine mul_le_mul_of_nonneg_left ?_ (hf k' m')
        have him : ∑ q ∈ T, u q.1 q.2 =
            ∑ s ∈ T.image idx, u (s / K) ⟨s % K, Nat.mod_lt s hK⟩ := by
          refine Finset.sum_bij (fun q _ ↦ idx q)
            (fun q hq ↦ Finset.mem_image_of_mem idx hq)
            (fun q₁ hq₁ q₂ hq₂ heq ↦ hidx_inj (Finset.mem_filter.mp hq₁).1
              (Finset.mem_filter.mp hq₂).1 heq)
            (fun s hs ↦ let ⟨q, hq, hqs⟩ := Finset.mem_image.mp hs; ⟨q, hq, hqs⟩)
            (fun q _ ↦ ?_)
          rw [hidx_div q]
          congr 1
          exact Fin.ext (hidx_mod q).symm
        rw [him]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr fun q hq ↦ (Finset.mem_filter.mp hq).2)
          fun _ _ _ ↦ hu _ _

private lemma sum_Ioo_mod_le_sumSqStepsize {n K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n)
    (γ_w : Fin n → ℝ) (a : ℕ) :
    ∑ s ∈ Finset.Ioo a (a + K), (γ_w (sched ⟨s % K, Nat.mod_lt s hK⟩)) ^ 2 ≤
      sumSqStepsize γ_w sched := by
  rw [sumSqStepsize_def]
  let φ : ℕ → Fin K := fun s ↦ ⟨s % K, Nat.mod_lt s hK⟩
  have hinj : Set.InjOn φ (Finset.Ioo a (a + K)) := fun s₁ hs₁ s₂ hs₂ heq ↦ by
    rw [Finset.coe_Ioo, Set.mem_Ioo] at hs₁ hs₂
    have hm : s₁ % K = s₂ % K := congrArg Fin.val heq
    have hd₁ := Nat.div_add_mod s₁ K; have hd₂ := Nat.div_add_mod s₂ K
    rcases lt_trichotomy s₁ s₂ with h12 | rfl | h21
    · have hlt : s₁ / K < s₂ / K := by nlinarith
      nlinarith
    · rfl
    · have hlt : s₂ / K < s₁ / K := by nlinarith
      nlinarith
  have him : ∑ s ∈ Finset.Ioo a (a + K), (γ_w (sched (φ s))) ^ 2 =
      ∑ l ∈ (Finset.Ioo a (a + K)).image φ, (γ_w (sched l)) ^ 2 :=
    Finset.sum_bij (fun s _ ↦ φ s) (fun _ hs ↦ Finset.mem_image_of_mem φ hs)
      (fun s₁ hs₁ s₂ hs₂ h ↦ hinj hs₁ hs₂ h)
      (fun l hl ↦ let ⟨s, hs, hls⟩ := Finset.mem_image.mp hl; ⟨s, hs, hls⟩) (fun _ _ ↦ rfl)
  rw [him]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

end Lemma3AndInversion

/-! ### Expected Gradient Sum `Q_M` (Lemma 5) and Cumulative Bias Bound (Lemma 6) -/

section CycleGradSqSumDef

variable {n K : ℕ} {Ω E Ξ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Expected cumulative squared stochastic-gradient sum `Q_M = ∑_{m<M} ∑_k γ_{i_k}^2
E[‖g_{mK+k}(y_{k, i_k}^m)‖^2]` (`lemma:bias-iv`). -/
def cycleGradSqSum (hK : 0 < K) (sched : Fin K → Fin n) (γ_w : Fin n → ℝ)
    (g : Fin n → E → Ξ → E) (ξ : ℕ → Ω → Ξ) (x₀ : E) (μ : Measure Ω) (M : ℕ) : ℝ :=
  ∑ m ∈ Finset.range M, ∑ k : Fin K, (γ_w (sched k)) ^ 2 *
    ∫ ω, ‖g (sched k) (cyclicWorkerModel hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m k.val
      (sched k)) (ξ (m * K + k.val) ω)‖ ^ 2 ∂μ

/-- Defining equation for `cycleGradSqSum`. -/
theorem cycleGradSqSum_def (hK : 0 < K) (sched : Fin K → Fin n) (γ_w : Fin n → ℝ)
    (g : Fin n → E → Ξ → E) (ξ : ℕ → Ω → Ξ) (x₀ : E) (μ : Measure Ω) (M : ℕ) :
    cycleGradSqSum hK sched γ_w g ξ x₀ μ M =
      ∑ m ∈ Finset.range M, ∑ k : Fin K, (γ_w (sched k)) ^ 2 *
        ∫ ω, ‖g (sched k) (cyclicWorkerModel hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m k.val
          (sched k)) (ξ (m * K + k.val) ω)‖ ^ 2 ∂μ := by rfl

private lemma cycleGradSqSum_nonneg (hK : 0 < K) (sched : Fin K → Fin n) (γ_w : Fin n → ℝ)
    (g : Fin n → E → Ξ → E) (ξ : ℕ → Ω → Ξ) (x₀ : E) (μ : Measure Ω) (M : ℕ) :
    0 ≤ cycleGradSqSum hK sched γ_w g ξ x₀ μ M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

end CycleGradSqSumDef

section Lemma5AndLemma6

variable {n K : ℕ} {Ω E Ξ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Auxiliary path-sum inequality `∑_{m<M} ∑_k γ_{i_k}^2 E[‖y_{k,i_k}^m - x^m‖^2] ≤ A K Q_M`. -/
theorem sum_stepsize_sq_integral_norm_diff_sq_le [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hK : 0 < K) (sched : Fin K → Fin n) (γ_w : Fin n → ℝ) (F_loc : Fin n → E → ℝ)
    (g : Fin n → E → Ξ → E) (D : Fin n → Measure Ξ) {σ : ℝ} (x₀ : E) (ξ : ℕ → Ω → Ξ)
    (hξ : ∀ t, Measurable (ξ t)) (hξ_indep : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker hK sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hVar : BoundedGradVariance F_loc g D σ)
    (hlin : ∀ i : Fin n, ∃ C M : ℝ, ∀ x : E, ‖gradient (F_loc i) x‖ ≤ C + M * ‖x‖)
    (M : ℕ) :
    ∑ m ∈ Finset.range M, ∑ k : Fin K, (γ_w (sched k)) ^ 2 *
        ∫ ω, ‖cyclicWorkerModel hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m k.val (sched k) -
          cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m‖ ^ 2 ∂μ ≤
      sumSqStepsize γ_w sched * (K : ℝ) * cycleGradSqSum hK sched γ_w g ξ x₀ μ M := by
  let f : Fin K → ℕ → ℝ := fun k m ↦ (γ_w (sched k)) ^ 2 *
    ∫ ω, ‖g (sched k) (cyclicWorkerModel hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m k.val
      (sched k)) (ξ (m * K + k.val) ω)‖ ^ 2 ∂μ
  have h1 : ∑ m ∈ Finset.range M, ∑ k : Fin K, (γ_w (sched k)) ^ 2 *
        ∫ ω, ‖cyclicWorkerModel hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m k.val (sched k) -
          cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m‖ ^ 2 ∂μ ≤
      (K : ℝ) * ∑ m ∈ Finset.range M, ∑ k : Fin K, (γ_w (sched k)) ^ 2 *
        ∑ p ∈ delayPathSet hK sched m k, f p.1 p.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (integral_norm_cyclicWorkerModel_sub_cycleIterate_sq_le hK
        sched γ_w F_loc g D x₀ ξ hξ hξ_indep hξ_law hg_meas hVar hlin m k) (sq_nonneg _)
  have h2 := sum_delayPathSet_inversion hK sched M (fun _ k ↦ (γ_w (sched k)) ^ 2) f
    (fun _ _ ↦ sq_nonneg _)
    (fun _ _ ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
  have h3 : ∑ m' ∈ Finset.range M, ∑ k' : Fin K, f k' m' *
        ∑ s ∈ Finset.Ioo (m' * K + k'.val) (m' * K + k'.val + K),
          (γ_w (sched ⟨s % K, Nat.mod_lt s hK⟩)) ^ 2 ≤
      sumSqStepsize γ_w sched * cycleGradSqSum hK sched γ_w g ξ x₀ μ M := by
    rw [cycleGradSqSum_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun m' _ ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k' _ ↦ ?_
      rw [mul_comm (sumSqStepsize γ_w sched) (f k' m')]
      exact mul_le_mul_of_nonneg_left (sum_Ioo_mod_le_sumSqStepsize hK sched γ_w _)
        (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
  calc ∑ m ∈ Finset.range M, ∑ k : Fin K, (γ_w (sched k)) ^ 2 * _
      ≤ (K : ℝ) * ∑ m ∈ Finset.range M, ∑ k : Fin K, (γ_w (sched k)) ^ 2 *
          ∑ p ∈ delayPathSet hK sched m k, f p.1 p.2 := h1
    _ ≤ (K : ℝ) * (sumSqStepsize γ_w sched * cycleGradSqSum hK sched γ_w g ξ x₀ μ M) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (Nat.cast_nonneg K)
    _ = sumSqStepsize γ_w sched * (K : ℝ) * cycleGradSqSum hK sched γ_w g ξ x₀ μ M := by ring

/-- Auxiliary unweighted path-sum inequality `∑_{m<M} ∑_k E[‖y_{k,i_k}^m - x^m‖^2] ≤ K^2 Q_M`. -/
theorem sum_integral_norm_diff_sq_le [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hK : 0 < K) (sched : Fin K → Fin n) (γ_w : Fin n → ℝ) (F_loc : Fin n → E → ℝ)
    (g : Fin n → E → Ξ → E) (D : Fin n → Measure Ξ) {σ : ℝ} (x₀ : E) (ξ : ℕ → Ω → Ξ)
    (hξ : ∀ t, Measurable (ξ t)) (hξ_indep : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker hK sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hVar : BoundedGradVariance F_loc g D σ)
    (hlin : ∀ i : Fin n, ∃ C M : ℝ, ∀ x : E, ‖gradient (F_loc i) x‖ ≤ C + M * ‖x‖)
    (M : ℕ) :
    ∑ m ∈ Finset.range M, ∑ k : Fin K,
        ∫ ω, ‖cyclicWorkerModel hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m k.val (sched k) -
          cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m‖ ^ 2 ∂μ ≤
      (K : ℝ) ^ 2 * cycleGradSqSum hK sched γ_w g ξ x₀ μ M := by
  let f : Fin K → ℕ → ℝ := fun k m ↦ (γ_w (sched k)) ^ 2 *
    ∫ ω, ‖g (sched k) (cyclicWorkerModel hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m k.val
      (sched k)) (ξ (m * K + k.val) ω)‖ ^ 2 ∂μ
  have h1 : ∑ m ∈ Finset.range M, ∑ k : Fin K,
        ∫ ω, ‖cyclicWorkerModel hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m k.val (sched k) -
          cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m‖ ^ 2 ∂μ ≤
      (K : ℝ) * ∑ m ∈ Finset.range M, ∑ k : Fin K, (1 : ℝ) *
        ∑ p ∈ delayPathSet hK sched m k, f p.1 p.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [one_mul]
      exact integral_norm_cyclicWorkerModel_sub_cycleIterate_sq_le hK sched γ_w F_loc g D x₀ ξ hξ
        hξ_indep hξ_law hg_meas hVar hlin m k
  have h2 := sum_delayPathSet_inversion hK sched M (fun _ _ ↦ (1 : ℝ)) f
    (fun _ _ ↦ zero_le_one)
    (fun _ _ ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
  have h3 : ∑ m' ∈ Finset.range M, ∑ k' : Fin K, f k' m' *
        ∑ _s ∈ Finset.Ioo (m' * K + k'.val) (m' * K + k'.val + K), (1 : ℝ) ≤
      (K : ℝ) * cycleGradSqSum hK sched γ_w g ξ x₀ μ M := by
    rw [cycleGradSqSum_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun m' _ ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k' _ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : ((Finset.Ioo (m' * K + k'.val) (m' * K + k'.val + K)).card : ℝ) ≤ (K : ℝ) :=
        Nat.cast_le.mpr (by rw [Nat.card_Ioo]; omega)
      rw [mul_comm (K : ℝ) (f k' m')]
      exact mul_le_mul_of_nonneg_left hcard
        (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
  calc ∑ m ∈ Finset.range M, ∑ k : Fin K, _
      ≤ (K : ℝ) * ∑ m ∈ Finset.range M, ∑ k : Fin K, (1 : ℝ) *
          ∑ p ∈ delayPathSet hK sched m k, f p.1 p.2 := h1
    _ ≤ (K : ℝ) * ((K : ℝ) * cycleGradSqSum hK sched γ_w g ξ x₀ μ M) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (Nat.cast_nonneg K)
    _ = (K : ℝ) ^ 2 * cycleGradSqSum hK sched γ_w g ξ x₀ μ M := by ring

/-- Lemma 5 (`lemma:bias-iv`): when `0 ≤ γ_w i` and `2 K L ρ γ_max ≤ 1`,
`Q_M ≤ 2 A M (σ^2 + ζ^2) + 4 A ρ^2 ∑_{m<M} E[‖∇F(x^m)‖^2]`. -/
theorem cycleGradSqSum_le [NeZero n] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hK : 0 < K) (sched : Fin K → Fin n) {γ_w : Fin n → ℝ} (hγ_nn : ∀ i, 0 ≤ γ_w i)
    (F_loc : Fin n → E → ℝ) (F : E → ℝ) (g : Fin n → E → Ξ → E) (D : Fin n → Measure Ξ)
    {σ L ζ ρ : ℝ} (x₀ : E) (ξ : ℕ → Ω → Ξ) (hξ : ∀ t, Measurable (ξ t))
    (hξ_indep : iIndepFun ξ μ) (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker hK sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hUnb : UnbiasedStochGrad F_loc g D) (hVar : BoundedGradVariance F_loc g D σ)
    (hF : TauCeti.HasLipschitzGrad L F (gradient F))
    (hHet : BoundedHeterogeneity F_loc F ζ ρ)
    (hγ_max : 2 * (K : ℝ) * L * ρ * maxStepsize γ_w ≤ 1) (M : ℕ) :
    cycleGradSqSum hK sched γ_w g ξ x₀ μ M ≤
      2 * sumSqStepsize γ_w sched * M * (σ ^ 2 + ζ ^ 2) +
        4 * sumSqStepsize γ_w sched * ρ ^ 2 * ∑ m ∈ Finset.range M,
          ∫ ω, ‖gradient F (cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m)‖ ^ 2
            ∂μ := by
  have hHet' := boundedHeterogeneity_iff.mp hHet
  have hlin : ∀ i : Fin n, ∃ C M' : ℝ, ∀ x : E, ‖gradient (F_loc i) x‖ ≤ C + M' * ‖x‖ := fun i ↦
    ⟨ζ + ρ * ‖gradient F 0‖, ρ * L, fun x ↦ by
      have h1 : ‖gradient F x‖ ≤ ‖gradient F 0‖ + L * ‖x‖ := by
        calc ‖gradient F x‖ = ‖(gradient F x - gradient F 0) + gradient F 0‖ := by
              rw [sub_add_cancel]
          _ ≤ L * ‖x‖ + ‖gradient F 0‖ := by
              simpa only [sub_zero] using
                (norm_add_le _ _).trans (add_le_add (hF.lipschitz x 0) le_rfl)
          _ = ‖gradient F 0‖ + L * ‖x‖ := add_comm _ _
      have hnn : 0 ≤ ζ * (ρ * (‖gradient F 0‖ + L * ‖x‖)) := mul_nonneg hHet'.1
        (mul_nonneg hHet'.2.1 (add_nonneg (norm_nonneg _) (mul_nonneg hF.nonneg (norm_nonneg _))))
      have hsq : ‖gradient (F_loc i) x‖ ^ 2 ≤ ((ζ + ρ * ‖gradient F 0‖) + ρ * L * ‖x‖) ^ 2 := by
        have h4 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) h1 2) (sq_nonneg ρ)
        linarith [hHet'.2.2 i x, show ζ ^ 2 + ρ ^ 2 * (‖gradient F 0‖ + L * ‖x‖) ^ 2 +
            2 * (ζ * (ρ * (‖gradient F 0‖ + L * ‖x‖))) =
          ((ζ + ρ * ‖gradient F 0‖) + ρ * L * ‖x‖) ^ 2 by ring]
      exact le_of_pow_le_pow_left₀ (by norm_num) (add_nonneg (add_nonneg hHet'.1
        (mul_nonneg hHet'.2.1 (norm_nonneg _))) (mul_nonneg (mul_nonneg hHet'.2.1 hF.nonneg)
        (norm_nonneg _))) hsq⟩
  have hL4_sum : cycleGradSqSum hK sched γ_w g ξ x₀ μ M ≤
      sumSqStepsize γ_w sched * M * (σ ^ 2 + ζ ^ 2) +
        2 * sumSqStepsize γ_w sched * ρ ^ 2 * ∑ m ∈ Finset.range M,
          ∫ ω, ‖gradient F (cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m)‖ ^ 2 ∂μ +
        2 * L ^ 2 * ρ ^ 2 * ∑ m ∈ Finset.range M, ∑ k : Fin K, (γ_w (sched k)) ^ 2 *
          ∫ ω, ‖cyclicWorkerModel hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m k.val (sched k) -
            cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m‖ ^ 2 ∂μ := by
    have hstep : ∀ m : ℕ, ∑ k : Fin K, (γ_w (sched k)) ^ 2 *
          ∫ ω, ‖g (sched k) (cyclicWorkerModel hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m
            k.val (sched k)) (ξ (m * K + k.val) ω)‖ ^ 2 ∂μ ≤
        sumSqStepsize γ_w sched * (σ ^ 2 + ζ ^ 2) +
          2 * sumSqStepsize γ_w sched * ρ ^ 2 *
            ∫ ω, ‖gradient F
              (cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m)‖ ^ 2 ∂μ +
          2 * L ^ 2 * ρ ^ 2 * ∑ k : Fin K, (γ_w (sched k)) ^ 2 *
            ∫ ω, ‖cyclicWorkerModel hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m k.val
              (sched k) - cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m‖ ^ 2
              ∂μ := fun m ↦ by
      calc ∑ k : Fin K, (γ_w (sched k)) ^ 2 * _
          ≤ ∑ k : Fin K, (γ_w (sched k)) ^ 2 * (σ ^ 2 + ζ ^ 2 +
              2 * ρ ^ 2 * ∫ ω, ‖gradient F (cycleIterate hK sched γ_w
                (stochGradSeq hK sched g ξ ω) x₀ m)‖ ^ 2 ∂μ +
              2 * ρ ^ 2 * L ^ 2 * ∫ ω, ‖cyclicWorkerModel hK sched γ_w
                (stochGradSeq hK sched g ξ ω) x₀ m k.val (sched k) -
                cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m‖ ^ 2 ∂μ) :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
              (integral_norm_stochGrad_sq_le hK sched γ_w F_loc F g D x₀ ξ hξ hξ_indep hξ_law
                hg_meas hUnb hVar hF hHet m k) (sq_nonneg _)
        _ = _ := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
            have hA : ∑ k : Fin K, (γ_w (sched k)) ^ 2 = sumSqStepsize γ_w sched :=
              (sumSqStepsize_def γ_w sched).symm
            have h3 : ∑ k : Fin K, (γ_w (sched k)) ^ 2 *
                  (2 * ρ ^ 2 * L ^ 2 * ∫ ω, ‖cyclicWorkerModel hK sched γ_w
                    (stochGradSeq hK sched g ξ ω) x₀ m k.val (sched k) -
                    cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m‖ ^ 2 ∂μ) =
                2 * L ^ 2 * ρ ^ 2 * ∑ k : Fin K, (γ_w (sched k)) ^ 2 *
                  ∫ ω, ‖cyclicWorkerModel hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m
                    k.val (sched k) -
                    cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m‖ ^ 2 ∂μ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
            rw [hA, h3]
            ring
    calc cycleGradSqSum hK sched γ_w g ξ x₀ μ M
        ≤ ∑ m ∈ Finset.range M, _ := Finset.sum_le_sum fun m _ ↦ hstep m
      _ = _ := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum]
          ring
  have hdiff := sum_stepsize_sq_integral_norm_diff_sq_le hK sched γ_w F_loc g D x₀ ξ hξ hξ_indep
    hξ_law hg_meas hVar hlin M
  have hQ_nn := cycleGradSqSum_nonneg hK sched γ_w g ξ x₀ μ M
  have hA_le := sumSqStepsize_le_mul_maxStepsize_sq hγ_nn sched
  have hr_le : 2 * L ^ 2 * ρ ^ 2 * (sumSqStepsize γ_w sched * (K : ℝ)) ≤ 1 / 2 := by
    have hsq_le : (2 * (K : ℝ) * L * ρ * maxStepsize γ_w) ^ 2 ≤ 1 := by
      have hprod_nn : 0 ≤ 2 * (K : ℝ) * L * ρ * maxStepsize γ_w := by
        have hmax_nn : 0 ≤ maxStepsize γ_w := (hγ_nn 0).trans (le_maxStepsize γ_w 0)
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg K))
          hF.nonneg) hHet'.2.1) hmax_nn
      nlinarith
    calc 2 * L ^ 2 * ρ ^ 2 * (sumSqStepsize γ_w sched * (K : ℝ))
        ≤ 2 * L ^ 2 * ρ ^ 2 * ((K : ℝ) * maxStepsize γ_w ^ 2 * (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA_le (Nat.cast_nonneg K))
            (by positivity)
      _ = (2 * (K : ℝ) * L * ρ * maxStepsize γ_w) ^ 2 / 2 := by ring
      _ ≤ 1 / 2 := by linarith
  have hQ_sub : (1 / 2 : ℝ) * cycleGradSqSum hK sched γ_w g ξ x₀ μ M ≤
      sumSqStepsize γ_w sched * M * (σ ^ 2 + ζ ^ 2) +
        2 * sumSqStepsize γ_w sched * ρ ^ 2 * ∑ m ∈ Finset.range M,
          ∫ ω, ‖gradient F (cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m)‖ ^ 2
            ∂μ := by
    have hL4' := hL4_sum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiff (by positivity)))
    have hrQ := mul_le_mul_of_nonneg_right hr_le hQ_nn
    linarith
  linarith

/-- Division form of Lemma 5 (`lemma:bias-iv`) when `0 < L` and `0 < ρ`. -/
theorem cycleGradSqSum_le_div [NeZero n] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hK : 0 < K) (sched : Fin K → Fin n) {γ_w : Fin n → ℝ} (hγ_nn : ∀ i, 0 ≤ γ_w i)
    (F_loc : Fin n → E → ℝ) (F : E → ℝ) (g : Fin n → E → Ξ → E) (D : Fin n → Measure Ξ)
    {σ L ζ ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (x₀ : E) (ξ : ℕ → Ω → Ξ)
    (hξ : ∀ t, Measurable (ξ t)) (hξ_indep : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker hK sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hUnb : UnbiasedStochGrad F_loc g D) (hVar : BoundedGradVariance F_loc g D σ)
    (hF : TauCeti.HasLipschitzGrad L F (gradient F))
    (hHet : BoundedHeterogeneity F_loc F ζ ρ)
    (hγ_max : maxStepsize γ_w ≤ 1 / (2 * (K : ℝ) * L * ρ)) (M : ℕ) :
    cycleGradSqSum hK sched γ_w g ξ x₀ μ M ≤
      2 * sumSqStepsize γ_w sched * M * (σ ^ 2 + ζ ^ 2) +
        4 * sumSqStepsize γ_w sched * ρ ^ 2 * ∑ m ∈ Finset.range M,
          ∫ ω, ‖gradient F (cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m)‖ ^ 2
            ∂μ := by
  have hpos : 0 < 2 * (K : ℝ) * L * ρ := by positivity
  have hmul : 2 * (K : ℝ) * L * ρ * maxStepsize γ_w ≤ 1 := by
    calc 2 * (K : ℝ) * L * ρ * maxStepsize γ_w
        ≤ 2 * (K : ℝ) * L * ρ * (1 / (2 * (K : ℝ) * L * ρ)) :=
          mul_le_mul_of_nonneg_left hγ_max hpos.le
      _ = 1 := mul_one_div_cancel hpos.ne'
  exact cycleGradSqSum_le hK sched hγ_nn F_loc F g D x₀ ξ hξ hξ_indep hξ_law hg_meas hUnb hVar
    hF hHet hmul M

/-- Lemma 6 (`lemma:bias-term`): cumulative expected squared cycle bias bound when `0 ≤ γ_w i`
and `2 K L ρ γ_max ≤ 1`. -/
theorem sum_integral_norm_cycleBias_sq_le [NeZero n] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hK : 0 < K) (sched : Fin K → Fin n) {γ_w : Fin n → ℝ} (hγ_nn : ∀ i, 0 ≤ γ_w i)
    (F_loc : Fin n → E → ℝ) (L_loc : Fin n → ℝ) (F : E → ℝ) (g : Fin n → E → Ξ → E)
    (D : Fin n → Measure Ξ) {σ L ζ ρ : ℝ} (x₀ : E) (ξ : ℕ → Ω → Ξ)
    (hξ : ∀ t, Measurable (ξ t)) (hξ_indep : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker hK sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hUnb : UnbiasedStochGrad F_loc g D) (hVar : BoundedGradVariance F_loc g D σ)
    (hF : TauCeti.HasLipschitzGrad L F (gradient F))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_loc i) (F_loc i) (gradient (F_loc i)))
    (hHet : BoundedHeterogeneity F_loc F ζ ρ)
    (hγ_max : 2 * (K : ℝ) * L * ρ * maxStepsize γ_w ≤ 1) (M : ℕ) :
    ∑ m ∈ Finset.range M,
        ∫ ω, ‖cycleBias hK sched γ_w F_loc (stochGradSeq hK sched g ξ ω) x₀ m‖ ^ 2 ∂μ ≤
      2 * sumSqStepsize γ_w sched ^ 2 * (K : ℝ) ^ 2 * maxSmooth L_loc ^ 2 * M * (σ ^ 2 + ζ ^ 2) +
        4 * sumSqStepsize γ_w sched ^ 2 * (K : ℝ) ^ 2 * maxSmooth L_loc ^ 2 * ρ ^ 2 *
          ∑ m ∈ Finset.range M,
            ∫ ω, ‖gradient F (cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m)‖ ^ 2
              ∂μ := by
  have hlin : ∀ i : Fin n, ∃ C M' : ℝ, ∀ x : E, ‖gradient (F_loc i) x‖ ≤ C + M' * ‖x‖ := fun i ↦
    ⟨‖gradient (F_loc i) 0‖, L_loc i, fun x ↦ by
      calc ‖gradient (F_loc i) x‖
          = ‖(gradient (F_loc i) x - gradient (F_loc i) 0) + gradient (F_loc i) 0‖ := by
            rw [sub_add_cancel]
        _ ≤ L_loc i * ‖x‖ + ‖gradient (F_loc i) 0‖ := by
            simpa only [sub_zero] using
              (norm_add_le _ _).trans (add_le_add ((hsmooth i).lipschitz x 0) le_rfl)
        _ = ‖gradient (F_loc i) 0‖ + L_loc i * ‖x‖ := add_comm _ _⟩
  have hA_nn : 0 ≤ sumSqStepsize γ_w sched := by
    rw [sumSqStepsize_def]
    exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hL2_sum : ∑ m ∈ Finset.range M,
        ∫ ω, ‖cycleBias hK sched γ_w F_loc (stochGradSeq hK sched g ξ ω) x₀ m‖ ^ 2 ∂μ ≤
      sumSqStepsize γ_w sched * maxSmooth L_loc ^ 2 * ∑ m ∈ Finset.range M, ∑ k : Fin K,
        ∫ ω, ‖cyclicWorkerModel hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m k.val (sched k) -
          cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m‖ ^ 2 ∂μ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ ↦ integral_norm_cycleBias_sq_le hK sched γ_w F_loc L_loc g D
      x₀ ξ hξ hξ_indep hξ_law hg_meas hVar hsmooth m
  have hdiff := sum_integral_norm_diff_sq_le hK sched γ_w F_loc g D x₀ ξ hξ hξ_indep hξ_law
    hg_meas hVar hlin M
  have hQ := cycleGradSqSum_le hK sched hγ_nn F_loc F g D x₀ ξ hξ hξ_indep hξ_law hg_meas hUnb
    hVar hF hHet hγ_max M
  calc ∑ m ∈ Finset.range M, _
      ≤ sumSqStepsize γ_w sched * maxSmooth L_loc ^ 2 *
          ((K : ℝ) ^ 2 * cycleGradSqSum hK sched γ_w g ξ x₀ μ M) :=
        hL2_sum.trans (mul_le_mul_of_nonneg_left hdiff (mul_nonneg hA_nn (sq_nonneg _)))
    _ ≤ sumSqStepsize γ_w sched * maxSmooth L_loc ^ 2 * ((K : ℝ) ^ 2 *
          (2 * sumSqStepsize γ_w sched * M * (σ ^ 2 + ζ ^ 2) +
            4 * sumSqStepsize γ_w sched * ρ ^ 2 * ∑ m ∈ Finset.range M,
              ∫ ω, ‖gradient F (cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m)‖ ^ 2
                ∂μ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ (sq_nonneg _))
          (mul_nonneg hA_nn (sq_nonneg _))
    _ = _ := by ring

/-- Division form of Lemma 6 (`lemma:bias-term`) when `0 < L` and `0 < ρ`. -/
theorem sum_integral_norm_cycleBias_sq_le_div [NeZero n] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hK : 0 < K) (sched : Fin K → Fin n) {γ_w : Fin n → ℝ} (hγ_nn : ∀ i, 0 ≤ γ_w i)
    (F_loc : Fin n → E → ℝ) (L_loc : Fin n → ℝ) (F : E → ℝ) (g : Fin n → E → Ξ → E)
    (D : Fin n → Measure Ξ) {σ L ζ ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (x₀ : E) (ξ : ℕ → Ω → Ξ)
    (hξ : ∀ t, Measurable (ξ t)) (hξ_indep : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker hK sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hUnb : UnbiasedStochGrad F_loc g D) (hVar : BoundedGradVariance F_loc g D σ)
    (hF : TauCeti.HasLipschitzGrad L F (gradient F))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_loc i) (F_loc i) (gradient (F_loc i)))
    (hHet : BoundedHeterogeneity F_loc F ζ ρ)
    (hγ_max : maxStepsize γ_w ≤ 1 / (2 * (K : ℝ) * L * ρ)) (M : ℕ) :
    ∑ m ∈ Finset.range M,
        ∫ ω, ‖cycleBias hK sched γ_w F_loc (stochGradSeq hK sched g ξ ω) x₀ m‖ ^ 2 ∂μ ≤
      2 * sumSqStepsize γ_w sched ^ 2 * (K : ℝ) ^ 2 * maxSmooth L_loc ^ 2 * M * (σ ^ 2 + ζ ^ 2) +
        4 * sumSqStepsize γ_w sched ^ 2 * (K : ℝ) ^ 2 * maxSmooth L_loc ^ 2 * ρ ^ 2 *
          ∑ m ∈ Finset.range M,
            ∫ ω, ‖gradient F (cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m)‖ ^ 2
              ∂μ := by
  have hpos : 0 < 2 * (K : ℝ) * L * ρ := by positivity
  have hmul : 2 * (K : ℝ) * L * ρ * maxStepsize γ_w ≤ 1 := by
    calc 2 * (K : ℝ) * L * ρ * maxStepsize γ_w
        ≤ 2 * (K : ℝ) * L * ρ * (1 / (2 * (K : ℝ) * L * ρ)) :=
          mul_le_mul_of_nonneg_left hγ_max hpos.le
      _ = 1 := mul_one_div_cancel hpos.ne'
  exact sum_integral_norm_cycleBias_sq_le hK sched hγ_nn F_loc L_loc F g D x₀ ξ hξ hξ_indep
    hξ_law hg_meas hUnb hVar hF hsmooth hHet hmul M

end Lemma5AndLemma6

end Papers.arxiv_2605_13434

end
