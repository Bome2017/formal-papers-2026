module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keqin Chen, Jie Bian, Yulian Wu, Vincent Y.
   F. Tan, "Asymptotically Optimal Best Arm Identification with Fixed-Budget under Differential
   Privacy", arXiv:2610.04600 (v1), https://arxiv.org/abs/2610.04600v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04600.ChallengerRegret
public import Papers.arxiv_2610_04600.GoodEvents1To5

import Mathlib.Analysis.PSeries

/-!
# Good Event 6 and Error-Slack Schedules for `AO-Pri-BAI`

This module formalizes, under standard Lean axioms, Good Event 6, its
measurability, the deterministic sample-path inclusion
$E_{1, T}(\delta) \cap E_{2, T} \cap E_{3, T}(\delta) \cap E_{4, T}(\delta) \subseteq
E_{6, T}(\delta)$, and the summable confidence schedule $\delta_T = 1 / T^3$ together with the
deterministic log-density-ratio slack $\varepsilon_{5, T}$ from `arXiv:2610.04600v1`.

## Main declarations

- `Papers.arxiv_2610_04600.thresholdT6`, `Papers.arxiv_2610_04600.meanEstDev`,
  `Papers.arxiv_2610_04600.eps6`, `Papers.arxiv_2610_04600.goodEvent6`,
  `Papers.arxiv_2610_04600.measurable_eps6`, `Papers.arxiv_2610_04600.measurableSet_goodEvent6`:
  burn-in round $T_6(T, \delta)$, running mean deviation $\Delta_t$, error slack
  $\varepsilon_{6, T}(\delta)$, and Good Event 6.
- `Papers.arxiv_2610_04600.subset_goodEvent6`,
  `Papers.arxiv_2610_04600.goodEvent1_inter_goodEvent2_inter_goodEvent3_subset_goodEvent6`:
  deterministic inclusion $E_{1, T} \cap E_{2, T} \cap E_{3, T} \cap E_{4, T} \subseteq E_{6, T}$
  and its specialization under `HasUniqueBestArm θ_star`.
- `Papers.arxiv_2610_04600.deltaSchedule`, `Papers.arxiv_2610_04600.summable_deltaSchedule`,
  `Papers.arxiv_2610_04600.eps5`, `Papers.arxiv_2610_04600.eps5_nonneg`:
  summable confidence schedule $\delta_T = 1 / T^3$ and nonnegativity of $\varepsilon_{5, T}$.

## Source correspondence

From `arXiv:2610.04600v1`:
- `Appendix/good_events_proof.tex` (Appendix I), Lemma I.7 (`\label{lem:GE6}`, lines 1185–1394):
  `thresholdT6`, `meanEstDev`, `eps6`, `goodEvent6`, `measurable_eps6`, `measurableSet_goodEvent6`,
  `subset_goodEvent6`, `goodEvent1_inter_goodEvent2_inter_goodEvent3_subset_goodEvent6`.
- `Appendix/good_events_proof.tex` (Appendix I), Lemma I.8 (`\label{lem:GE6control}`,
  lines 1396–1406) and `Appendix/upper_bound_proof.tex` (Appendix G,
  lines 4–8): `deltaSchedule`, `summable_deltaSchedule`, `eps5`, `eps5_nonneg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04600

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Definitions for Good Event 6 (`thresholdT6`, `meanEstDev`, `eps6`, `goodEvent6`) -/

/-- Combined burn-in round $T_6(T, \delta) = \max\{T_4(T, \delta), T_5(T, \delta)\} + 1$ for
empirical leader identification and interior private-mean containment. -/
noncomputable def thresholdT6 (K : ℕ) [NeZero K] (ε α : ℝ) (θ_star : Fin K → ℝ) (T : ℕ)
    (δ : ℝ) : ℕ :=
  max (thresholdT4 K ε α θ_star T δ) (thresholdT5 K ε α θ_star T δ) + 1

lemma thresholdT6_def (K : ℕ) [NeZero K] (ε α : ℝ) (θ_star : Fin K → ℝ) (T : ℕ) (δ : ℝ) :
    thresholdT6 K ε α θ_star T δ =
      max (thresholdT4 K ε α θ_star T δ) (thresholdT5 K ε α θ_star T δ) + 1 := by rfl

/-- The leader burn-in round $T_4(T, \delta)$ is strictly less than $T_6(T, \delta)$. -/
theorem thresholdT4_lt_thresholdT6 (K : ℕ) [NeZero K] (ε α : ℝ) (θ_star : Fin K → ℝ) (T : ℕ)
    (δ : ℝ) : thresholdT4 K ε α θ_star T δ < thresholdT6 K ε α θ_star T δ := by
  rw [thresholdT6_def]
  exact Nat.lt_succ_of_le (le_max_left _ _)

/-- The margin burn-in round $T_5(T, \delta)$ is strictly less than $T_6(T, \delta)$. -/
theorem thresholdT5_lt_thresholdT6 (K : ℕ) [NeZero K] (ε α : ℝ) (θ_star : Fin K → ℝ) (T : ℕ)
    (δ : ℝ) : thresholdT5 K ε α θ_star T δ < thresholdT6 K ε α θ_star T δ := by
  rw [thresholdT6_def]
  exact Nat.lt_succ_of_le (le_max_right _ _)

/-- The exploration burn-in round $T_3(T, \delta)$ is strictly less than $T_6(T, \delta)$. -/
theorem thresholdT3_lt_thresholdT6 (K : ℕ) [NeZero K] (ε α : ℝ) (θ_star : Fin K → ℝ) (T : ℕ)
    (δ : ℝ) : thresholdT3 K α T δ < thresholdT6 K ε α θ_star T δ :=
  (thresholdT3_le_thresholdT4 K ε α θ_star T δ).trans_lt
    (thresholdT4_lt_thresholdT6 K ε α θ_star T δ)

/-- Positivity bound $1 \le T_6(T, \delta)$. -/
theorem one_le_thresholdT6 (K : ℕ) [NeZero K] (ε α : ℝ) (θ_star : Fin K → ℝ) (T : ℕ) (δ : ℝ) :
    1 ≤ thresholdT6 K ε α θ_star T δ := by
  rw [thresholdT6_def]
  exact Nat.le_add_left 1 _

/-- Maximum arm-mean estimation error $\Delta_t = \max_{a \in [K]} |m_{a, t-1} - \theta^*_a|$
entering round $t$. -/
noncomputable def meanEstDev {K T : ℕ} [NeZero K] (θ_star : Fin K → ℝ) (ω : AoPriRun K T)
    (t : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun a : Fin K ↦ |runPrivMean ω (t - 1) a - θ_star a|

lemma meanEstDev_def {K T : ℕ} [NeZero K] (θ_star : Fin K → ℝ) (ω : AoPriRun K T) (t : ℕ) :
    meanEstDev θ_star ω t =
      Finset.univ.sup' Finset.univ_nonempty
        fun a : Fin K ↦ |runPrivMean ω (t - 1) a - θ_star a| := by rfl

/-- Coordinatewise bound $|m_{a, t-1} - \theta^*_a| \le \Delta_t$ for every arm $a \in [K]$. -/
theorem abs_runPrivMean_sub_le_meanEstDev {K T : ℕ} [NeZero K] (θ_star : Fin K → ℝ)
    (ω : AoPriRun K T) (t : ℕ) (a : Fin K) :
    |runPrivMean ω (t - 1) a - θ_star a| ≤ meanEstDev θ_star ω t := by
  rw [meanEstDev_def]
  exact Finset.le_sup' (fun b : Fin K ↦ |runPrivMean ω (t - 1) b - θ_star b|) (Finset.mem_univ a)

/-- Nonnegativity $0 \le \Delta_t$ of the maximum arm-mean estimation error. -/
theorem meanEstDev_nonneg {K T : ℕ} [NeZero K] (θ_star : Fin K → ℝ) (ω : AoPriRun K T) (t : ℕ) :
    0 ≤ meanEstDev θ_star ω t :=
  (abs_nonneg _).trans (abs_runPrivMean_sub_le_meanEstDev θ_star ω t 0)

private lemma measurable_finset_sup' {E : Type*} {X : Type*} [MeasurableSpace X]
    (s : Finset E) (hs : s.Nonempty) {f : X → E → ℝ} (hf : ∀ e, Measurable fun x ↦ f x e) :
    Measurable fun x ↦ s.sup' hs (f x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp only [Finset.sup'_singleton]; exact hf a
  | cons a t _ hne ih => simp_rw [Finset.sup'_cons hne]; exact (hf a).max ih

/-- Measurability of `meanEstDev θ_star · t` on `AoPriRun K T`. -/
theorem measurable_meanEstDev {K T : ℕ} [NeZero K] (θ_star : Fin K → ℝ) (t : ℕ) :
    Measurable fun ω : AoPriRun K T ↦ meanEstDev θ_star ω t := by
  have heq : (fun ω : AoPriRun K T ↦ meanEstDev θ_star ω t) =
      fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun a : Fin K ↦ |runPrivMean ω (t - 1) a - θ_star a|) :=
    funext fun ω ↦ meanEstDev_def θ_star ω t
  rw [heq]
  exact measurable_finset_sup' Finset.univ Finset.univ_nonempty fun a ↦
    ((measurable_runPrivMean (t - 1) a).sub measurable_const).norm

/-- Trajectory-dependent empirical-allocation optimality slack $\varepsilon_{6, T}(\delta)$
bounding $\tau^*(\theta^*) - G^*(\bar{e}_T)$. -/
noncomputable def eps6 {K T : ℕ} [NeZero K] (ε α : ℝ) (θ_star : Fin K → ℝ) (δ : ℝ)
    (ω : AoPriRun K T) : ℝ :=
  2 * ε * ((thresholdT6 K ε α θ_star T δ - 1 : ℕ) : ℝ) / (T : ℝ) +
    (2 * lipschitzConst θ_star / (T : ℝ)) *
      (∑ t ∈ Finset.Icc (thresholdT6 K ε α θ_star T δ) T, meanEstDev θ_star ω t) +
    maxRegret ε ω + minRegret ε ω +
    (2 * ε / (T : ℝ)) * (∑ t ∈ Finset.Icc 1 T, explorationGamma α t) +
    ε * (K : ℝ) * Real.sqrt (Real.log (2 * (K : ℝ) * (T : ℝ) / δ) / (2 * (T : ℝ)))

lemma eps6_def {K T : ℕ} [NeZero K] (ε α : ℝ) (θ_star : Fin K → ℝ) (δ : ℝ) (ω : AoPriRun K T) :
    eps6 ε α θ_star δ ω =
      2 * ε * ((thresholdT6 K ε α θ_star T δ - 1 : ℕ) : ℝ) / (T : ℝ) +
        (2 * lipschitzConst θ_star / (T : ℝ)) *
          (∑ t ∈ Finset.Icc (thresholdT6 K ε α θ_star T δ) T, meanEstDev θ_star ω t) +
        maxRegret ε ω + minRegret ε ω +
        (2 * ε / (T : ℝ)) * (∑ t ∈ Finset.Icc 1 T, explorationGamma α t) +
        ε * (K : ℝ) *
          Real.sqrt (Real.log (2 * (K : ℝ) * (T : ℝ) / δ) / (2 * (T : ℝ))) := by rfl

/-- Measurability of the error slack `eps6 ε α θ_star δ` on `AoPriRun K T`. -/
theorem measurable_eps6 {K T : ℕ} [NeZero K] (ε α : ℝ) (θ_star : Fin K → ℝ) (δ : ℝ) :
    Measurable (eps6 (K := K) (T := T) ε α θ_star δ) := by
  have heq : eps6 (K := K) (T := T) ε α θ_star δ = fun ω ↦
      2 * ε * ((thresholdT6 K ε α θ_star T δ - 1 : ℕ) : ℝ) / (T : ℝ) +
        (2 * lipschitzConst θ_star / (T : ℝ)) *
          (∑ t ∈ Finset.Icc (thresholdT6 K ε α θ_star T δ) T, meanEstDev θ_star ω t) +
        maxRegret ε ω + minRegret ε ω +
        (2 * ε / (T : ℝ)) * (∑ t ∈ Finset.Icc 1 T, explorationGamma α t) +
        ε * (K : ℝ) * Real.sqrt (Real.log (2 * (K : ℝ) * (T : ℝ) / δ) / (2 * (T : ℝ))) :=
    funext fun ω ↦ eps6_def ε α θ_star δ ω
  rw [heq]
  exact (((((measurable_const.add
    (measurable_const.mul (Finset.measurable_sum _ fun t _ ↦ measurable_meanEstDev θ_star t))).add
    (measurable_maxRegret ε)).add (measurable_minRegret ε)).add measurable_const).add
    measurable_const)

/-- Good event asserting that the empirical allocation optimality gap satisfies
$0 \le \tau^*(\theta^*) - G^*(\bar{e}_T) \le \varepsilon_{6, T}(\delta)$. -/
def goodEvent6 (K : ℕ) [NeZero K] (ε α : ℝ) (θ_star : Fin K → ℝ) (T : ℕ) (δ : ℝ) :
    Set (AoPriRun K T) :=
  {ω | 0 ≤ optExponent ε θ_star - empExponent ε θ_star (runEmpDesign ω) ∧
       optExponent ε θ_star - empExponent ε θ_star (runEmpDesign ω) ≤ eps6 ε α θ_star δ ω}

lemma goodEvent6_def (K : ℕ) [NeZero K] (ε α : ℝ) (θ_star : Fin K → ℝ) (T : ℕ) (δ : ℝ) :
    goodEvent6 K ε α θ_star T δ =
      {ω | 0 ≤ optExponent ε θ_star - empExponent ε θ_star (runEmpDesign ω) ∧
           optExponent ε θ_star - empExponent ε θ_star (runEmpDesign ω) ≤
             eps6 ε α θ_star δ ω} := by rfl

@[simp, grind =]
lemma mem_goodEvent6_iff {K : ℕ} [NeZero K] {ε α : ℝ} {θ_star : Fin K → ℝ} {T : ℕ} {δ : ℝ}
    {ω : AoPriRun K T} :
    ω ∈ goodEvent6 K ε α θ_star T δ ↔
      0 ≤ optExponent ε θ_star - empExponent ε θ_star (runEmpDesign ω) ∧
        optExponent ε θ_star - empExponent ε θ_star (runEmpDesign ω) ≤
          eps6 ε α θ_star δ ω := by rfl

/-- Measurability of `goodEvent6 K ε α θ_star T δ` in `AoPriRun K T`. -/
theorem measurableSet_goodEvent6 (K : ℕ) [NeZero K] (ε α : ℝ) (θ_star : Fin K → ℝ) (T : ℕ)
    (δ : ℝ) : MeasurableSet (goodEvent6 K ε α θ_star T δ) := by
  have hemp_meas : Measurable fun ω : AoPriRun K T ↦
      empExponent ε θ_star (runEmpDesign ω) := by
    have hfac : (fun ω : AoPriRun K T ↦ empExponent ε θ_star (runEmpDesign ω)) =
        fun ω ↦ empExponent ε θ_star (fun a ↦
          ((Finset.univ.filter (fun i : Fin T ↦ i.val < T ∧ runActions ω i = a)).card : ℝ) /
            (T : ℝ)) := by
      funext ω
      exact congrArg (empExponent ε θ_star) (funext fun a ↦ by
        rw [runEmpDesign_def, runPullCount_def])
    rw [hfac]
    exact measurable_from_fintype_addCommMonoid measurable_runActions
      (f := fun _ A ↦ empExponent ε θ_star (fun a ↦
        ((Finset.univ.filter (fun i : Fin T ↦ i.val < T ∧ A i = a)).card : ℝ) / (T : ℝ)))
      fun _ ↦ measurable_const
  have hgap_meas : Measurable fun ω : AoPriRun K T ↦
      optExponent ε θ_star - empExponent ε θ_star (runEmpDesign ω) :=
    measurable_const.sub hemp_meas
  rw [goodEvent6_def]
  exact (measurableSet_le measurable_const hgap_meas).inter
    (measurableSet_le hgap_meas (measurable_eps6 ε α θ_star δ))

/-! ### 2. Deterministic Inclusion into Good Event 6 -/

private lemma sum_fin_succ_eq_sum_Icc (T : ℕ) (f : ℕ → ℝ) :
    (∑ s : Fin T, f (s.val + 1)) = ∑ t ∈ Finset.Icc 1 T, f t :=
  Finset.sum_bij (fun (s : Fin T) _ ↦ s.val + 1)
    (fun s _ ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 s.val, Nat.succ_le_of_lt s.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
    (fun t ht ↦ ⟨⟨t - 1, by have := Finset.mem_Icc.mp ht; omega⟩, Finset.mem_univ _,
      Nat.sub_add_cancel (Finset.mem_Icc.mp ht).1⟩)
    (fun _ _ ↦ rfl)

private lemma sum_fin_eq_sum_range (T : ℕ) (f : ℕ → ℝ) :
    (∑ s : Fin T, f s.val) = ∑ s ∈ Finset.range T, f s :=
  Finset.sum_bij (fun (s : Fin T) _ ↦ s.val)
    (fun s _ ↦ Finset.mem_range.mpr s.isLt)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_Icc_split {M T : ℕ} (hM : 1 ≤ M) (f : ℕ → ℝ) :
    ∑ t ∈ Finset.Icc 1 T, f t =
      (∑ t ∈ (Finset.Icc 1 T).filter (· < M), f t) + ∑ t ∈ Finset.Icc M T, f t := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 T) (· < M) f]
  congr 2
  ext t
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

private lemma card_Icc_filter_lt_le {M T : ℕ} (hM : 1 ≤ M) :
    ((Finset.Icc 1 T).filter (· < M)).card ≤ M - 1 := by
  have hsub : (Finset.Icc 1 T).filter (· < M) ⊆ Finset.Icc 1 (M - 1) := fun t ht ↦ by
    simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢
    omega
  exact (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)

private lemma sum_abs_sub_playedWeight_le {K : ℕ} [NeZero K] (α : ℝ) (t : ℕ) {w : Fin K → ℝ}
    (hw : IsProbDist w) :
    ∑ a : Fin K, |w a - playedWeight α t w a| ≤ 2 * explorationGamma α t := by
  have hγ := explorationGamma_mem_Icc α t
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hterm : ∀ a : Fin K,
      |w a - playedWeight α t w a| ≤ explorationGamma α t * (w a + 1 / (K : ℝ)) := fun a ↦ by
    have hid : w a - playedWeight α t w a = explorationGamma α t * (w a - 1 / (K : ℝ)) := by
      rw [playedWeight_def, div_eq_mul_inv, one_div]; ring
    rw [hid, abs_mul, abs_of_nonneg hγ.1]
    refine mul_le_mul_of_nonneg_left ?_ hγ.1
    exact abs_le.mpr ⟨by linarith [hw.nonneg a, show (0 : ℝ) ≤ 1 / (K : ℝ) by positivity],
      by linarith [hw.nonneg a, show (0 : ℝ) ≤ 1 / (K : ℝ) by positivity]⟩
  calc ∑ a : Fin K, |w a - playedWeight α t w a|
      ≤ ∑ a : Fin K, explorationGamma α t * (w a + 1 / (K : ℝ)) :=
        Finset.sum_le_sum fun a _ ↦ hterm a
    _ = explorationGamma α t * ((∑ a : Fin K, w a) + ∑ _ : Fin K, (1 / (K : ℝ))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = 2 * explorationGamma α t := by
        rw [hw.sum_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one_div_cancel hK0]
        ring

private noncomputable def runAvgPlayedWeight {K T : ℕ} [NeZero K] (ε α : ℝ) (ω : AoPriRun K T)
    (a : Fin K) : ℝ :=
  (1 / (T : ℝ)) * ∑ s : Fin T, runPlayedWeight ε α ω s.val a

private lemma isProbDist_runAvgPlayedWeight {K T : ℕ} [NeZero K] (ε α : ℝ) (ω : AoPriRun K T)
    (hT : 1 ≤ T) :
    IsProbDist (runAvgPlayedWeight ε α ω) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  refine isProbDist_iff.mpr ⟨fun a ↦ mul_nonneg (by positivity)
    (Finset.sum_nonneg fun s _ ↦ (isProbDist_runPlayedWeight ε α ω s.val).nonneg a), ?_⟩
  dsimp only [runAvgPlayedWeight]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [(isProbDist_runPlayedWeight ε α ω _).sum_eq_one]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_div_mul_cancel hT_pos.ne']

private lemma abs_empChallengerExponent_runEmpLeader_sub_le {K T : ℕ} [NeZero K] (hK : 2 ≤ K)
    {ε α : ℝ} (hε : 0 < ε) (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) {θ_star : Fin K → ℝ}
    (hθ : θ_star ∈ paramSpace K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {ω : AoPriRun K T}
    (hω1 : ω ∈ goodEvent1 K ε θ_star T δ) (hω3 : ω ∈ goodEvent3 K ε α T δ)
    (hω4 : ω ∈ goodEvent4 K ε α θ_star T δ) {t : ℕ}
    (ht : t ∈ Finset.Icc (thresholdT6 K ε α θ_star T δ) T) {w : Fin K → ℝ} (hw : IsProbDist w) :
    |empChallengerExponent ε (runEmpLeader ω t) w (runPrivMean ω (t - 1)) -
        empExponent ε θ_star w| ≤
      lipschitzConst θ_star * meanEstDev θ_star ω t := by
  obtain ⟨ht_ge, ht_le⟩ := Finset.mem_Icc.mp ht
  have ht4 : t ∈ Set.Icc (thresholdT4 K ε α θ_star T δ + 1) T :=
    ⟨Nat.succ_le_of_lt ((thresholdT4_lt_thresholdT6 K ε α θ_star T δ).trans_le ht_ge), ht_le⟩
  have hlead : runEmpLeader ω t = bestArm θ_star := mem_goodEvent4_iff.mp hω4 t ht4
  have ht5 : t - 1 ∈ Set.Icc (thresholdT5 K ε α θ_star T δ) T := by
    have := thresholdT5_lt_thresholdT6 K ε α θ_star T δ
    exact ⟨by omega, by omega⟩
  have hm_Icc : ∀ a : Fin K,
      runPrivMean ω (t - 1) a ∈ Set.Icc (3 * marginXi θ_star) (1 - 3 * marginXi θ_star) :=
    runPrivMean_mem_Icc_of_goodEvent1_inter_goodEvent3 hK hε hα hθ hδ0 hδ1 ⟨hω1, hω3⟩ ht5
  rw [hlead]
  refine (abs_empChallengerExponent_bestArm_sub_empExponent_le hK hε.le hθ hw hm_Icc).trans ?_
  calc lipschitzConst θ_star * ∑ a : Fin K, w a * |runPrivMean ω (t - 1) a - θ_star a|
      ≤ lipschitzConst θ_star * ∑ a : Fin K, w a * meanEstDev θ_star ω t :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (abs_runPrivMean_sub_le_meanEstDev θ_star ω t a)
              (hw.nonneg a))
          (lipschitzConst_pos hθ).le
    _ = lipschitzConst θ_star * meanEstDev θ_star ω t := by
        rw [← Finset.sum_mul, hw.sum_eq_one, one_mul]

/-- Deterministic inclusion $E_{1, T}(\delta) \cap E_{2, T} \cap E_{3, T}(\delta) \cap
E_{4, T}(\delta) \subseteq E_{6, T}(\delta)$ for $K \ge 2$, $\varepsilon > 0$,
$\alpha \in (0, 1 / 2)$, $\theta^* \in \Theta$, $T \ge 1$, and $\delta \in (0, 1]$. -/
theorem subset_goodEvent6 {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε α : ℝ} (hε : 0 < ε)
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) {θ_star : Fin K → ℝ} (hθ : θ_star ∈ paramSpace K)
    {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    goodEvent1 K ε θ_star T δ ∩ goodEvent2 K T ∩ goodEvent3 K ε α T δ ∩
        goodEvent4 K ε α θ_star T δ ⊆
      goodEvent6 K ε α θ_star T δ := by
  rintro ω ⟨⟨⟨hω1, hω2⟩, hω3⟩, hω4⟩
  refine mem_goodEvent6_iff.mpr ⟨sub_nonneg.mpr
    (empExponent_le_optExponent hε.le hθ (isProbDist_runEmpDesign ω hT)), ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  set T6 := thresholdT6 K ε α θ_star T δ
  have hT6_pos : 1 ≤ T6 := one_le_thresholdT6 K ε α θ_star T δ
  set S_G : ℝ := sSup ((fun w : Fin K → ℝ ↦
    (1 / (T : ℝ)) * ∑ s : Fin T,
      empChallengerExponent ε (bestArm (runPrivMean ω s.val)) w (runPrivMean ω s.val)) ''
    {w | IsProbDist w})
  have hprob_ne : {w : Fin K → ℝ | IsProbDist w}.Nonempty := ⟨_, isProbDist_ite_eq 0⟩
  have hSG_bdd : BddAbove ((fun w : Fin K → ℝ ↦
      (1 / (T : ℝ)) * ∑ s : Fin T,
        empChallengerExponent ε (bestArm (runPrivMean ω s.val)) w (runPrivMean ω s.val)) ''
      {w | IsProbDist w}) := by
    refine ⟨ε, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    calc (1 / (T : ℝ)) * ∑ s : Fin T,
            empChallengerExponent ε (bestArm (runPrivMean ω s.val)) w (runPrivMean ω s.val)
        ≤ (1 / (T : ℝ)) * ∑ _ : Fin T, ε := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun s _ ↦
              (empChallengerExponent_mem_Icc hK hε.le _ hw (runPrivMean_mem_paramSpace ω s.val)).2)
            (by positivity)
      _ = ε := by simp [hT_pos.ne']
  -- Combined H_{1, T} + H_{2, T}
  have hH12 : optExponent ε θ_star - S_G ≤
      ε * ((T6 - 1 : ℕ) : ℝ) / (T : ℝ) +
        (lipschitzConst θ_star / (T : ℝ)) *
          ∑ t ∈ Finset.Icc T6 T, meanEstDev θ_star ω t := by
    rw [sub_le_iff_le_add', optExponent_eq_sSup_empExponent hε.le hθ]
    refine csSup_le (hprob_ne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hle_SG : (1 / (T : ℝ)) * (∑ s : Fin T,
          empChallengerExponent ε (bestArm (runPrivMean ω s.val)) w (runPrivMean ω s.val)) ≤ S_G :=
      le_csSup hSG_bdd ⟨w, hw, rfl⟩
    have hrew : (∑ s : Fin T,
          empChallengerExponent ε (bestArm (runPrivMean ω s.val)) w (runPrivMean ω s.val)) =
        ∑ t ∈ Finset.Icc 1 T,
          empChallengerExponent ε (runEmpLeader ω t) w (runPrivMean ω (t - 1)) := by
      have h1 := sum_fin_succ_eq_sum_Icc T fun t ↦
        empChallengerExponent ε (runEmpLeader ω t) w (runPrivMean ω (t - 1))
      refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans h1
      rw [runEmpLeader_def, Nat.add_sub_cancel]
    have hconst_sum : empExponent ε θ_star w =
        (1 / (T : ℝ)) * ∑ _ ∈ Finset.Icc 1 T, empExponent ε θ_star w := by
      have hcard : (Finset.Icc 1 T).card = T := by rw [Nat.card_Icc]; omega
      rw [Finset.sum_const, hcard, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hT_pos.ne',
        one_mul]
    have hdiff_w : empExponent ε θ_star w -
        (1 / (T : ℝ)) * (∑ s : Fin T,
          empChallengerExponent ε (bestArm (runPrivMean ω s.val)) w (runPrivMean ω s.val)) ≤
        ε * ((T6 - 1 : ℕ) : ℝ) / (T : ℝ) +
          (lipschitzConst θ_star / (T : ℝ)) *
            ∑ t ∈ Finset.Icc T6 T, meanEstDev θ_star ω t := by
      rw [hrew, hconst_sum, ← mul_sub, ← Finset.sum_sub_distrib, sum_Icc_split hT6_pos]
      have hhead : ∑ t ∈ (Finset.Icc 1 T).filter (· < T6),
            (empExponent ε θ_star w -
              empChallengerExponent ε (runEmpLeader ω t) w (runPrivMean ω (t - 1))) ≤
          ((T6 - 1 : ℕ) : ℝ) * ε := by
        calc ∑ t ∈ (Finset.Icc 1 T).filter (· < T6),
              (empExponent ε θ_star w -
                empChallengerExponent ε (runEmpLeader ω t) w (runPrivMean ω (t - 1)))
            ≤ ∑ _ ∈ (Finset.Icc 1 T).filter (· < T6), ε :=
              Finset.sum_le_sum fun t _ ↦ by
                linarith [empExponent_le_eps hε.le hθ hw,
                  empChallengerExponent_nonneg hε.le (runEmpLeader ω t) hw.nonneg
                    (runPrivMean_mem_paramSpace ω (t - 1))]
          _ = (((Finset.Icc 1 T).filter (· < T6)).card : ℝ) * ε := by simp
          _ ≤ ((T6 - 1 : ℕ) : ℝ) * ε :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_Icc_filter_lt_le hT6_pos)) hε.le
      have htail : ∑ t ∈ Finset.Icc T6 T,
            (empExponent ε θ_star w -
              empChallengerExponent ε (runEmpLeader ω t) w (runPrivMean ω (t - 1))) ≤
          lipschitzConst θ_star * ∑ t ∈ Finset.Icc T6 T, meanEstDev θ_star ω t := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have habs := abs_empChallengerExponent_runEmpLeader_sub_le hK hε hα hθ hδ0 hδ1
          hω1 hω3 hω4 ht hw
        linarith [neg_abs_le
          (empChallengerExponent ε (runEmpLeader ω t) w (runPrivMean ω (t - 1)) -
            empExponent ε θ_star w)]
      calc (1 / (T : ℝ)) *
              ((∑ t ∈ (Finset.Icc 1 T).filter (· < T6),
                  (empExponent ε θ_star w -
                    empChallengerExponent ε (runEmpLeader ω t) w (runPrivMean ω (t - 1)))) +
                ∑ t ∈ Finset.Icc T6 T,
                  (empExponent ε θ_star w -
                    empChallengerExponent ε (runEmpLeader ω t) w (runPrivMean ω (t - 1))))
          ≤ (1 / (T : ℝ)) * (((T6 - 1 : ℕ) : ℝ) * ε +
              lipschitzConst θ_star * ∑ t ∈ Finset.Icc T6 T, meanEstDev θ_star ω t) :=
            mul_le_mul_of_nonneg_left (add_le_add hhead htail) (by positivity)
        _ = ε * ((T6 - 1 : ℕ) : ℝ) / (T : ℝ) +
              (lipschitzConst θ_star / (T : ℝ)) *
                ∑ t ∈ Finset.Icc T6 T, meanEstDev θ_star ω t := by ring
    linarith
  -- H_{3, T}
  have hH3 : S_G - (1 / (T : ℝ)) * (∑ s : Fin T,
        empChallengerExponent ε (bestArm (runPrivMean ω s.val)) (runAdaWeight ε ω s.val)
          (runPrivMean ω s.val)) ≤
      maxRegret ε ω + minRegret ε ω := by
    set S_F : ℝ := sSup ((fun w : Fin K → ℝ ↦
      (1 / (T : ℝ)) * ∑ s : Fin T,
        challengerObj ε w (runPrivMean ω s.val) (runChallenger ω s)) '' {w | IsProbDist w})
    have hSF_bdd : BddAbove ((fun w : Fin K → ℝ ↦
        (1 / (T : ℝ)) * ∑ s : Fin T,
          challengerObj ε w (runPrivMean ω s.val) (runChallenger ω s)) '' {w | IsProbDist w}) := by
      refine ⟨ε, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      calc (1 / (T : ℝ)) * ∑ s : Fin T,
              challengerObj ε w (runPrivMean ω s.val) (runChallenger ω s)
          ≤ (1 / (T : ℝ)) * ∑ _ : Fin T, ε := mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun s _ ↦
                (challengerObj_mem_Icc hε.le hw (runPrivMean_mem_paramSpace ω s.val)
                  (runChallenger_mem_paramSpace_of_goodEvent2 hω2 s)).2)
              (by positivity)
        _ = ε := by simp [hT_pos.ne']
    have hSG_le_SF : S_G ≤ S_F := by
      refine csSup_le (hprob_ne.image _) ?_
      rintro _ ⟨w, hw, rfl⟩
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦
        empChallengerExponent_le_challengerObj hε.le hw.nonneg (runPrivMean_mem_paramSpace ω s.val)
          ((mem_goodEvent2_iff.mp hω2).2.1 s)) (by positivity)).trans
        (le_csSup hSF_bdd ⟨w, hw, rfl⟩)
    rw [maxRegret_def, minRegret_def]
    linarith
  -- H_{4, T}
  have hH4 : (1 / (T : ℝ)) * (∑ s : Fin T,
          empChallengerExponent ε (bestArm (runPrivMean ω s.val)) (runAdaWeight ε ω s.val)
            (runPrivMean ω s.val)) -
        (1 / (T : ℝ)) * (∑ s : Fin T,
          empChallengerExponent ε (bestArm (runPrivMean ω s.val)) (runPlayedWeight ε α ω s.val)
            (runPrivMean ω s.val)) ≤
      (2 * ε / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, explorationGamma α t := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hstep : ∀ s : Fin T,
        empChallengerExponent ε (bestArm (runPrivMean ω s.val)) (runAdaWeight ε ω s.val)
            (runPrivMean ω s.val) -
          empChallengerExponent ε (bestArm (runPrivMean ω s.val)) (runPlayedWeight ε α ω s.val)
            (runPrivMean ω s.val) ≤
          2 * ε * explorationGamma α (s.val + 1) := fun s ↦ by
      have hlip := abs_empChallengerExponent_sub_le hK hε.le (bestArm (runPrivMean ω s.val))
        (isProbDist_runAdaWeight ε ω s.val) (isProbDist_runPlayedWeight ε α ω s.val)
        (runPrivMean_mem_paramSpace ω s.val)
      have hl1 : ∑ a : Fin K, |runAdaWeight ε ω s.val a - runPlayedWeight ε α ω s.val a| ≤
          2 * explorationGamma α (s.val + 1) := by
        simp_rw [runPlayedWeight_def]
        exact sum_abs_sub_playedWeight_le α (s.val + 1) (isProbDist_runAdaWeight ε ω s.val)
      linarith [hlip, le_abs_self (empChallengerExponent ε (bestArm (runPrivMean ω s.val))
          (runAdaWeight ε ω s.val) (runPrivMean ω s.val) -
        empChallengerExponent ε (bestArm (runPrivMean ω s.val)) (runPlayedWeight ε α ω s.val)
          (runPrivMean ω s.val)),
        mul_le_mul_of_nonneg_left hl1 hε.le]
    calc (1 / (T : ℝ)) * ∑ s : Fin T,
            (empChallengerExponent ε (bestArm (runPrivMean ω s.val)) (runAdaWeight ε ω s.val)
                (runPrivMean ω s.val) -
              empChallengerExponent ε (bestArm (runPrivMean ω s.val))
                (runPlayedWeight ε α ω s.val) (runPrivMean ω s.val))
        ≤ (1 / (T : ℝ)) * ∑ s : Fin T, (2 * ε * explorationGamma α (s.val + 1)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hstep s) (by positivity)
      _ = (2 * ε / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, explorationGamma α t := by
          rw [← Finset.mul_sum, sum_fin_succ_eq_sum_Icc]; ring
  -- H_{5, T}
  have hH5 : (1 / (T : ℝ)) * (∑ s : Fin T,
          empChallengerExponent ε (bestArm (runPrivMean ω s.val)) (runPlayedWeight ε α ω s.val)
            (runPrivMean ω s.val)) -
        empExponent ε θ_star (runAvgPlayedWeight ε α ω) ≤
      ε * ((T6 - 1 : ℕ) : ℝ) / (T : ℝ) +
        (lipschitzConst θ_star / (T : ℝ)) *
          ∑ t ∈ Finset.Icc T6 T, meanEstDev θ_star ω t := by
    have hrew : (∑ s : Fin T,
          empChallengerExponent ε (bestArm (runPrivMean ω s.val)) (runPlayedWeight ε α ω s.val)
            (runPrivMean ω s.val)) =
        ∑ t ∈ Finset.Icc 1 T,
          empChallengerExponent ε (runEmpLeader ω t) (runPlayedWeight ε α ω (t - 1))
            (runPrivMean ω (t - 1)) := by
      have h1 := sum_fin_succ_eq_sum_Icc T fun t ↦
        empChallengerExponent ε (runEmpLeader ω t) (runPlayedWeight ε α ω (t - 1))
          (runPrivMean ω (t - 1))
      refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans h1
      rw [runEmpLeader_def, Nat.add_sub_cancel]
    have hhead : ∑ t ∈ (Finset.Icc 1 T).filter (· < T6),
          empChallengerExponent ε (runEmpLeader ω t) (runPlayedWeight ε α ω (t - 1))
            (runPrivMean ω (t - 1)) ≤ ((T6 - 1 : ℕ) : ℝ) * ε := by
      calc ∑ t ∈ (Finset.Icc 1 T).filter (· < T6),
              empChallengerExponent ε (runEmpLeader ω t) (runPlayedWeight ε α ω (t - 1))
                (runPrivMean ω (t - 1))
          ≤ ∑ _ ∈ (Finset.Icc 1 T).filter (· < T6), ε := Finset.sum_le_sum fun t _ ↦
              (empChallengerExponent_mem_Icc hK hε.le _
                (isProbDist_runPlayedWeight ε α ω (t - 1))
                (runPrivMean_mem_paramSpace ω (t - 1))).2
        _ = (((Finset.Icc 1 T).filter (· < T6)).card : ℝ) * ε := by simp
        _ ≤ ((T6 - 1 : ℕ) : ℝ) * ε :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_Icc_filter_lt_le hT6_pos)) hε.le
    have htail : ∑ t ∈ Finset.Icc T6 T,
          empChallengerExponent ε (runEmpLeader ω t) (runPlayedWeight ε α ω (t - 1))
            (runPrivMean ω (t - 1)) ≤
        (∑ s : Fin T, empExponent ε θ_star (runPlayedWeight ε α ω s.val)) +
          lipschitzConst θ_star * ∑ t ∈ Finset.Icc T6 T, meanEstDev θ_star ω t := by
      have hpt : ∑ t ∈ Finset.Icc T6 T,
            empChallengerExponent ε (runEmpLeader ω t) (runPlayedWeight ε α ω (t - 1))
              (runPrivMean ω (t - 1)) ≤
          (∑ t ∈ Finset.Icc T6 T, empExponent ε θ_star (runPlayedWeight ε α ω (t - 1))) +
            lipschitzConst θ_star * ∑ t ∈ Finset.Icc T6 T, meanEstDev θ_star ω t := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have habs := abs_empChallengerExponent_runEmpLeader_sub_le hK hε hα hθ hδ0 hδ1
          hω1 hω3 hω4 ht (isProbDist_runPlayedWeight ε α ω (t - 1))
        linarith [le_abs_self (empChallengerExponent ε (runEmpLeader ω t)
          (runPlayedWeight ε α ω (t - 1)) (runPrivMean ω (t - 1)) -
          empExponent ε θ_star (runPlayedWeight ε α ω (t - 1)))]
      have hsub_Icc : Finset.Icc T6 T ⊆ Finset.Icc 1 T := fun t ht ↦ by
        simp only [Finset.mem_Icc] at ht ⊢; omega
      have hsum_ext :
          ∑ t ∈ Finset.Icc T6 T, empExponent ε θ_star (runPlayedWeight ε α ω (t - 1)) ≤
            ∑ s : Fin T, empExponent ε θ_star (runPlayedWeight ε α ω s.val) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun t _ _ ↦
          empExponent_nonneg hε.le hθ (isProbDist_runPlayedWeight ε α ω (t - 1)).nonneg).trans_eq ?_
        simpa [Nat.add_sub_cancel] using (sum_fin_succ_eq_sum_Icc T fun t ↦
          empExponent ε θ_star (runPlayedWeight ε α ω (t - 1))).symm
      linarith
    have hconc : (1 / (T : ℝ)) *
          (∑ s : Fin T, empExponent ε θ_star (runPlayedWeight ε α ω s.val)) ≤
        empExponent ε θ_star (runAvgPlayedWeight ε α ω) :=
      empExponent_average_ge hε.le hθ (fun s ↦ isProbDist_runPlayedWeight ε α ω s.val)
    rw [hrew, sum_Icc_split hT6_pos]
    have hcomb := mul_le_mul_of_nonneg_left (add_le_add hhead htail)
      (show (0 : ℝ) ≤ 1 / (T : ℝ) by positivity)
    have halg : (1 / (T : ℝ)) * (((T6 - 1 : ℕ) : ℝ) * ε +
        ((∑ s : Fin T, empExponent ε θ_star (runPlayedWeight ε α ω s.val)) +
          lipschitzConst θ_star * ∑ t ∈ Finset.Icc T6 T, meanEstDev θ_star ω t)) =
        (1 / (T : ℝ)) * (∑ s : Fin T, empExponent ε θ_star (runPlayedWeight ε α ω s.val)) +
          (ε * ((T6 - 1 : ℕ) : ℝ) / (T : ℝ) +
            (lipschitzConst θ_star / (T : ℝ)) *
              ∑ t ∈ Finset.Icc T6 T, meanEstDev θ_star ω t) := by ring
    linarith
  -- H_{6, T}
  have hH6 : empExponent ε θ_star (runAvgPlayedWeight ε α ω) -
        empExponent ε θ_star (runEmpDesign ω) ≤
      ε * (K : ℝ) * Real.sqrt (Real.log (2 * (K : ℝ) * (T : ℝ) / δ) / (2 * (T : ℝ))) := by
    have hlip := abs_empExponent_sub_le hε.le hθ
      (isProbDist_runAvgPlayedWeight ε α ω hT).nonneg (isProbDist_runEmpDesign ω hT).nonneg
    have hlog_nn : 0 ≤ Real.log (2 * (K : ℝ) * (T : ℝ) / δ) := by
      have hK' : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hT' : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      exact Real.log_nonneg ((one_le_div hδ0).mpr (by nlinarith))
    have hv_eq : vRadius K T T δ / (T : ℝ) =
        Real.sqrt (Real.log (2 * (K : ℝ) * (T : ℝ) / δ) / (2 * (T : ℝ))) := by
      have hdiv_eq : ((T : ℝ) / 2 * Real.log (2 * (K : ℝ) * (T : ℝ) / δ)) / (T : ℝ) ^ 2 =
          Real.log (2 * (K : ℝ) * (T : ℝ) / δ) / (2 * (T : ℝ)) := by
        field_simp [hT_pos.ne']
      rw [vRadius_def, ← hdiv_eq,
        Real.sqrt_div (mul_nonneg (by positivity) hlog_nn), Real.sqrt_sq hT_pos.le]
    have harm : ∀ a : Fin K,
        |runAvgPlayedWeight ε α ω a - runEmpDesign ω a| ≤
          Real.sqrt (Real.log (2 * (K : ℝ) * (T : ℝ) / δ) / (2 * (T : ℝ))) := fun a ↦ by
      have hid : runAvgPlayedWeight ε α ω a - runEmpDesign ω a =
          -(((runPullCount ω a T : ℝ) - ∑ s ∈ Finset.range T, runPlayedWeight ε α ω s a) /
            (T : ℝ)) := by
        dsimp only [runAvgPlayedWeight]
        rw [runEmpDesign_def, sum_fin_eq_sum_range T (fun m ↦ runPlayedWeight ε α ω m a)]
        ring
      rw [hid, abs_neg, abs_div, abs_of_pos hT_pos, ← hv_eq]
      exact div_le_div_of_nonneg_right (mem_goodEvent3_iff.mp hω3 a T ⟨hT, le_rfl⟩) hT_pos.le
    have hsum_arm : ∑ a : Fin K, |runAvgPlayedWeight ε α ω a - runEmpDesign ω a| ≤
        (K : ℝ) * Real.sqrt (Real.log (2 * (K : ℝ) * (T : ℝ) / δ) / (2 * (T : ℝ))) := by
      calc ∑ a : Fin K, |runAvgPlayedWeight ε α ω a - runEmpDesign ω a|
          ≤ ∑ _ : Fin K,
              Real.sqrt (Real.log (2 * (K : ℝ) * (T : ℝ) / δ) / (2 * (T : ℝ))) :=
            Finset.sum_le_sum fun a _ ↦ harm a
        _ = (K : ℝ) *
              Real.sqrt (Real.log (2 * (K : ℝ) * (T : ℝ) / δ) / (2 * (T : ℝ))) := by simp
    linarith [hlip, le_abs_self (empExponent ε θ_star (runAvgPlayedWeight ε α ω) -
      empExponent ε θ_star (runEmpDesign ω)), mul_le_mul_of_nonneg_left hsum_arm hε.le]
  rw [eps6_def]
  change _ ≤ 2 * ε * ((T6 - 1 : ℕ) : ℝ) / (T : ℝ) +
      (2 * lipschitzConst θ_star / (T : ℝ)) *
        (∑ t ∈ Finset.Icc T6 T, meanEstDev θ_star ω t) +
      maxRegret ε ω + minRegret ε ω +
      (2 * ε / (T : ℝ)) * (∑ t ∈ Finset.Icc 1 T, explorationGamma α t) +
      ε * (K : ℝ) * Real.sqrt (Real.log (2 * (K : ℝ) * (T : ℝ) / δ) / (2 * (T : ℝ)))
  have halg_end : 2 * ε * ((T6 - 1 : ℕ) : ℝ) / (T : ℝ) +
      (2 * lipschitzConst θ_star / (T : ℝ)) *
        (∑ t ∈ Finset.Icc T6 T, meanEstDev θ_star ω t) =
      2 * (ε * ((T6 - 1 : ℕ) : ℝ) / (T : ℝ)) +
        2 * ((lipschitzConst θ_star / (T : ℝ)) *
          ∑ t ∈ Finset.Icc T6 T, meanEstDev θ_star ω t) := by ring
  linarith

/-- Under `HasUniqueBestArm θ_star`, the intersection $E_{1, T}(\delta) \cap E_{2, T} \cap
E_{3, T}(\delta)$ is contained in $E_{6, T}(\delta)$ for $K \ge 2$, $\varepsilon > 0$,
$\alpha \in (0, 1 / 2)$, $\theta^* \in \Theta$, $T \ge 1$, and $\delta \in (0, 1]$. -/
theorem goodEvent1_inter_goodEvent2_inter_goodEvent3_subset_goodEvent6 {K : ℕ} [NeZero K]
    (hK : 2 ≤ K) {ε α : ℝ} (hε : 0 < ε) (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {θ_star : Fin K → ℝ} (hθ : θ_star ∈ paramSpace K) (huniq : HasUniqueBestArm θ_star)
    {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    goodEvent1 K ε θ_star T δ ∩ goodEvent2 K T ∩ goodEvent3 K ε α T δ ⊆
      goodEvent6 K ε α θ_star T δ := by
  rintro ω ⟨⟨hω1, hω2⟩, hω3⟩
  exact subset_goodEvent6 hK hε hα hθ hT hδ0 hδ1
    ⟨⟨⟨hω1, hω2⟩, hω3⟩,
      goodEvent1_inter_goodEvent3_subset_goodEvent4 hK hε hα huniq T hδ0 hδ1 ⟨hω1, hω3⟩⟩

/-! ### 3. Summable Confidence Schedule `deltaSchedule` and Log-Ratio Slack `eps5` -/

/-- Summable confidence schedule $\delta_T = 1 / T^3$ across horizons $T \in \mathbb{N}$. -/
noncomputable def deltaSchedule (T : ℕ) : ℝ := 1 / (T : ℝ) ^ 3

lemma deltaSchedule_def (T : ℕ) : deltaSchedule T = 1 / (T : ℝ) ^ 3 := by rfl

/-- Nonnegativity $0 \le \delta_T$ for all $T \in \mathbb{N}$. -/
theorem deltaSchedule_nonneg (T : ℕ) : 0 ≤ deltaSchedule T := by
  rw [deltaSchedule_def]; positivity

/-- Strict positivity $0 < \delta_T$ for every positive horizon $T \ge 1$. -/
theorem deltaSchedule_pos {T : ℕ} (hT : 1 ≤ T) : 0 < deltaSchedule T := by
  rw [deltaSchedule_def]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  positivity

/-- Upper bound $\delta_T \le 1$ for every positive horizon $T \ge 1$. -/
theorem deltaSchedule_le_one {T : ℕ} (hT : 1 ≤ T) : deltaSchedule T ≤ 1 := by
  rw [deltaSchedule_def]
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  exact div_le_one_of_le₀ (one_le_pow₀ hT1) (by positivity)

/-- Summability $\sum_{T = 0}^\infty \delta_T < \infty$ of the inverse-cube schedule. -/
theorem summable_deltaSchedule : Summable deltaSchedule := by
  have heq : deltaSchedule = fun T : ℕ ↦ 1 / (T : ℝ) ^ 3 := funext deltaSchedule_def
  rw [heq]
  exact Real.summable_one_div_nat_pow.mpr (by norm_num)

/-- Deterministic log-density-ratio slack
$\varepsilon_{5, T} = 2 C_{\theta^*} r_T\bigl(\frac{T^{1 - \alpha} - 1}{2 K (1 - \alpha)},
\delta_T\bigr)$ for the final Gibbs posterior at horizon $T$. -/
noncomputable def eps5 (K : ℕ) [NeZero K] (ε α : ℝ) (θ_star : Fin K → ℝ) (T : ℕ) : ℝ :=
  2 * lipschitzConst θ_star *
    estRadius K ε T (((T : ℝ) ^ (1 - α) - 1) / (2 * (K : ℝ) * (1 - α))) (deltaSchedule T)

lemma eps5_def (K : ℕ) [NeZero K] (ε α : ℝ) (θ_star : Fin K → ℝ) (T : ℕ) :
    eps5 K ε α θ_star T =
      2 * lipschitzConst θ_star *
        estRadius K ε T (((T : ℝ) ^ (1 - α) - 1) / (2 * (K : ℝ) * (1 - α)))
          (deltaSchedule T) := by rfl

/-- Nonnegativity $0 \le \varepsilon_{5, T}$ for $K \ge 2$, $\varepsilon > 0$,
$\alpha \in (0, 1 / 2)$, $\theta^* \in \Theta$, and $T \ge 1$. -/
theorem eps5_nonneg {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε α : ℝ} (hε : 0 < ε)
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) {θ_star : Fin K → ℝ} (hθ : θ_star ∈ paramSpace K)
    {T : ℕ} (hT : 1 ≤ T) :
    0 ≤ eps5 K ε α θ_star T := by
  rw [eps5_def]
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_nn : 0 ≤ ((T : ℝ) ^ (1 - α) - 1) / (2 * (K : ℝ) * (1 - α)) := by
    have h1 : (1 : ℝ) ≤ (T : ℝ) ^ (1 - α) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr hT) h1α.le
    exact div_nonneg (by linarith) (by positivity)
  exact mul_nonneg (mul_nonneg zero_le_two (lipschitzConst_pos hθ).le)
    (estRadius_nonneg hK hε T hx_nn (deltaSchedule_pos hT) (deltaSchedule_le_one hT))

end Papers.arxiv_2610_04600
