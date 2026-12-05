module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poojan Shah, "Noisy k-means++ is Not too
   Noisy", arXiv:2608.02318, https://arxiv.org/abs/2608.02318. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02318.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The $\beta$-Sampling Game (Section 2)

Formalization of Section 2 of Poojan Shah, *"Noisy $k$-means++ is Not too Noisy"*
(`arXiv:2608.02318`).

## Main definitions

- `totalWeight`: total surviving weight $w(S) = \sum_{A \in S} w(A)$.
- `warmupFactor`: product multiplier $G(n) = \prod_{m=1}^{n-1} (1 + (1 - \beta^{-1})/m)$
  from Section 2.2 (`main.tex:340-347`).
- `BetaSamplingGame`: the adversarial $\beta$-sampling game of Definition `def:sampling-game`
  (`main.tex:179-216`).
- `BetaSamplingGame.avgWeight`: average surviving weight
  $\rho_j = w_j(\mathcal{S}_j) / |\mathcal{S}_j|$.

## Main results

- `BetaSamplingGame.setIntegral_step_le`: one-step set-integral inequality for the game's
  conditional transition law.
- `BetaSamplingGame.warmup_supermartingale` and `BetaSamplingGame.warmup_avgWeight_bound`:
  the Section 2.2 supermartingale $(G(|\mathcal{S}_j|) \rho_j)_{j \ge 0}$ and polynomial bound
  (`main.tex:349-403`).
- `BetaSamplingGame.avgWeight_supermartingale_of_beta_eq_one` and
  `BetaSamplingGame.avgWeight_condExp_le_of_beta_eq_one`: Lemma `lem:beta-one`
  (`main.tex:243-248`).
-/

public section

namespace Papers.arxiv_2608_02318

open MeasureTheory Filter
open scoped BigOperators ENNReal

/-- Total weight $w(S) = \sum_{A \in S} w(A)$ of a finite set of elements. -/
noncomputable def totalWeight {α : Type*} (S : Finset α) (w : α → ℝ) : ℝ :=
  ∑ A ∈ S, w A

theorem totalWeight_eq_sum {α : Type*} (S : Finset α) (w : α → ℝ) :
    totalWeight S w = ∑ A ∈ S, w A := by rfl

/-- Product factor $G(n) = \prod_{m=1}^{n-1} (1 + (1 - \beta^{-1})/m)$ from Section 2.2
(`main.tex:340-347`), with $G(0) = G(1) = 1$. -/
noncomputable def warmupFactor (β : ℝ) (n : ℕ) : ℝ :=
  ∏ m ∈ Finset.Ico 1 n, (1 + (1 - β⁻¹) / (m : ℝ))

/-- **Definition 2.1 (`def:sampling-game`, `main.tex:179-216`)**: The $\beta$-sampling game on a
finite ground type `α` with noise parameter $\beta \ge 1$ over a probability space `(Ω, m0, μ)`.
Here `delBit j` denotes $D_{j+1}$, `delProb j` denotes $d_{j+1}$, and `delElem j` denotes the
deleted element $A^*$ when $D_{j+1} = 1$. -/
structure BetaSamplingGame {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    (α : Type*) [Fintype α] [DecidableEq α] (β : ℝ) where
  /-- Noise parameter satisfies $\beta \ge 1$. -/
  hβ : 1 ≤ β
  /-- History filtration $(\mathcal{E}_j)_{j \ge 0}$. -/
  ℰ : Filtration ℕ m0
  /-- Surviving element set $\mathcal{S}_j$ at round $j$. -/
  S : ℕ → Ω → Finset α
  /-- Weight function $w_j : \alpha \to \mathbb{R}_{\ge 0}$ at round $j$. -/
  w : ℕ → Ω → α → ℝ
  /-- Uniform upper bound on surviving weights. -/
  bound : ℝ
  /-- The uniform upper bound is nonnegative. -/
  hbound_nonneg : 0 ≤ bound
  /-- Round-$(j+1)$ Bernoulli deletion outcome $D_{j+1}$. -/
  delBit : ℕ → Ω → Bool
  /-- $\mathcal{E}_j$-measurable deletion probability $d_{j+1} \in [0, 1]$. -/
  delProb : ℕ → Ω → ℝ
  /-- $\mathcal{E}_j$-measurable deletion distribution $\pi_j$ on $\mathcal{S}_j$. -/
  π : ℕ → Ω → α → ℝ
  /-- Element $A^*$ deleted when $D_{j+1} = 1$. -/
  delElem : ℕ → Ω → Option α
  /-- Membership in $\mathcal{S}_j$ is $\mathcal{E}_j$-measurable. -/
  hS_meas : ∀ j A, MeasurableSet[ℰ j] {ω | A ∈ S j ω}
  /-- Weights $w_j(A)$ are $\mathcal{E}_j$-measurable. -/
  hw_meas : ∀ j A, Measurable[ℰ j] (fun ω ↦ w j ω A)
  /-- Weights are nonnegative. -/
  hw_nonneg : ∀ j ω A, 0 ≤ w j ω A
  /-- Surviving weights are uniformly bounded. -/
  hw_le_bound : ∀ j ω A, A ∈ S j ω → w j ω A ≤ bound
  /-- Deletion probability $d_{j+1}$ is $\mathcal{E}_j$-measurable. -/
  hdelProb_meas : ∀ j, Measurable[ℰ j] (delProb j)
  /-- Deletion probability lies in $[0, 1]$. -/
  hdelProb_mem : ∀ j ω, 0 ≤ delProb j ω ∧ delProb j ω ≤ 1
  /-- When $\mathcal{S}_j = \emptyset$ or $w_j(\mathcal{S}_j) = 0$, the game stops
  ($d_{j+1} = 0$). -/
  hdelProb_zero_of_stopped : ∀ j ω,
    (S j ω = ∅ ∨ totalWeight (S j ω) (w j ω) = 0) → delProb j ω = 0
  /-- Sampling probabilities $\pi_j(A)$ are $\mathcal{E}_j$-measurable. -/
  hπ_meas : ∀ j A, Measurable[ℰ j] (fun ω ↦ π j ω A)
  /-- Sampling probabilities are nonnegative. -/
  hπ_nonneg : ∀ j ω A, 0 ≤ π j ω A
  /-- Sampling probabilities vanish outside $\mathcal{S}_j$. -/
  hπ_zero_of_not_mem : ∀ j ω A, A ∉ S j ω → π j ω A = 0
  /-- When active, $\pi_j$ is normalized on $\mathcal{S}_j$. -/
  hπ_sum : ∀ j ω, (S j ω).Nonempty → 0 < totalWeight (S j ω) (w j ω) →
    ∑ A ∈ S j ω, π j ω A = 1
  /-- When active, $\pi_j$ satisfies the $\beta$-noisy proportional bounds. -/
  hπ_bounds : ∀ j ω, (S j ω).Nonempty → 0 < totalWeight (S j ω) (w j ω) →
    ∀ A ∈ S j ω,
      β⁻¹ * (w j ω A / totalWeight (S j ω) (w j ω)) ≤ π j ω A ∧
      π j ω A ≤ β * (w j ω A / totalWeight (S j ω) (w j ω))
  /-- Deletion bit $D_{j+1}$ is $\mathcal{E}_{j+1}$-measurable. -/
  hdelBit_meas : ∀ j, MeasurableSet[ℰ (j + 1)] {ω | delBit j ω = true}
  /-- Deleted element $A^*$ is $\mathcal{E}_{j+1}$-measurable. -/
  hdelElem_meas : ∀ j A, MeasurableSet[ℰ (j + 1)] {ω | delElem j ω = some A}
  /-- Transition when $D_{j+1} = 0$: no element deleted, weights may only decrease. -/
  hstep_no_del : ∀ j ω, delBit j ω = false →
    S (j + 1) ω = S j ω ∧ ∀ A ∈ S j ω, w (j + 1) ω A ≤ w j ω A
  /-- Transition when $D_{j+1} = 1$: one active element $A^*$ is deleted, remaining weights may
  only decrease. -/
  hstep_del : ∀ j ω, delBit j ω = true →
    (S j ω).Nonempty ∧ 0 < totalWeight (S j ω) (w j ω) ∧
    ∃ Astar ∈ S j ω, delElem j ω = some Astar ∧
      S (j + 1) ω = (S j ω).erase Astar ∧
      ∀ A ∈ (S j ω).erase Astar, w (j + 1) ω A ≤ w j ω A
  /-- Conditional probability of $D_{j+1} = 0$ given $\mathcal{E}_j$ is $1 - d_{j+1}$. -/
  hcond_no_del : ∀ j,
    μ[fun ω ↦ if delBit j ω = false then (1 : ℝ) else 0 | ℰ j] =ᵐ[μ]
      fun ω ↦ 1 - delProb j ω
  /-- Conditional probability of $(D_{j+1} = 1, A^* = A)$ given $\mathcal{E}_j$ is
  $d_{j+1} \pi_j(A)$. -/
  hcond_del_elem : ∀ j A,
    μ[fun ω ↦ if delBit j ω = true ∧ delElem j ω = some A then (1 : ℝ) else 0 | ℰ j] =ᵐ[μ]
      fun ω ↦ delProb j ω * π j ω A

/-- Derive `μ[f | m] ≤ᵐ[μ] g` from set-integral inequalities on all `m`-measurable sets. -/
theorem condExp_ae_le_of_forall_setIntegral_le {Ω : Type*} {m m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m0) {f g : Ω → ℝ}
    (hf_int : Integrable f μ) (hg_meas : StronglyMeasurable[m] g) (hg_int : Integrable g μ)
    (hle : ∀ s : Set Ω, MeasurableSet[m] s → ∫ ω in s, f ω ∂μ ≤ ∫ ω in s, g ω ∂μ) :
    μ[f | m] ≤ᵐ[μ] g := by
  suffices h : μ[f | m] ≤ᵐ[μ.trim hm] g from ae_le_of_ae_le_trim h
  suffices hsub : 0 ≤ᵐ[μ.trim hm] g - μ[f | m] by
    filter_upwards [hsub] with ω hω
    rwa [← sub_nonneg]
  refine ae_nonneg_of_forall_setIntegral_nonneg
    ((hg_int.sub integrable_condExp).trim hm (hg_meas.sub stronglyMeasurable_condExp))
    fun s hs _ ↦ ?_
  rw [← setIntegral_trim hm (hg_meas.sub stronglyMeasurable_condExp) hs,
    integral_sub' hg_int.integrableOn integrable_condExp.integrableOn, sub_nonneg,
    setIntegral_condExp hm hf_int hs]
  exact hle s hs

/-- Pull an `m`-measurable bounded factor out of a set integral via conditional expectation. -/
theorem setIntegral_mul_of_condExp_ae_eq {Ω : Type*} {m m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m0) {g h p : Ω → ℝ}
    (hg_meas : Measurable[m] g) (hg_bdd : ∃ C, ∀ ω, |g ω| ≤ C)
    (hh_meas : Measurable h) (hh_bdd : ∃ C, ∀ ω, |h ω| ≤ C)
    (hcond : μ[h | m] =ᵐ[μ] p)
    {E : Set Ω} (hE : MeasurableSet[m] E) :
    ∫ ω in E, h ω * g ω ∂μ = ∫ ω in E, p ω * g ω ∂μ := by
  obtain ⟨Cg, hCg⟩ := hg_bdd
  obtain ⟨Ch, hCh⟩ := hh_bdd
  have hg_sm : StronglyMeasurable[m] g := hg_meas.stronglyMeasurable
  have hg_m0 : Measurable g := hg_meas.mono hm le_rfl
  have hh_int : Integrable h μ :=
    Integrable.of_bound hh_meas.aestronglyMeasurable Ch
      (ae_of_all _ fun ω ↦ by simpa using hCh ω)
  have hgh_int : Integrable (g * h) μ :=
    Integrable.of_bound (hg_m0.mul hh_meas).aestronglyMeasurable (Cg * Ch)
      (ae_of_all _ fun ω ↦ by
        simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hCg ω) (hCh ω) (abs_nonneg _) (le_trans (abs_nonneg _) (hCg ω)))
  have hpull : μ[g * h | m] =ᵐ[μ] g * μ[h | m] :=
    condExp_mul_of_stronglyMeasurable_left hg_sm hgh_int hh_int
  have h1 : ∫ ω in E, h ω * g ω ∂μ = ∫ ω in E, (g * h) ω ∂μ := by
    refine setIntegral_congr_fun (hm _ hE) fun ω _ ↦ ?_
    simp [mul_comm]
  rw [h1, ← setIntegral_condExp hm hgh_int hE]
  refine setIntegral_congr_ae (hm _ hE) ?_
  filter_upwards [hpull, hcond] with ω hω1 hω2 _
  simp only [Pi.mul_apply] at hω1 ⊢
  rw [hω1, hω2, mul_comm]

theorem warmupFactor_zero (β : ℝ) : warmupFactor β 0 = 1 := by
  simp [warmupFactor]

theorem warmupFactor_one (β : ℝ) : warmupFactor β 1 = 1 := by
  simp [warmupFactor]

theorem warmupFactor_succ {β : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    warmupFactor β (n + 1) = warmupFactor β n * (1 + (1 - β⁻¹) / (n : ℝ)) := by
  unfold warmupFactor
  rw [Finset.prod_Ico_succ_top hn]

theorem one_le_warmupFactor {β : ℝ} (hβ : 1 ≤ β) (n : ℕ) :
    1 ≤ warmupFactor β n := by
  induction n with
  | zero => rw [warmupFactor_zero]
  | succ m ih =>
    cases m with
    | zero => rw [warmupFactor_one]
    | succ k =>
      rw [warmupFactor_succ (by omega)]
      have hα : 0 ≤ 1 - β⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hβ)
      have hdiv : 0 ≤ (1 - β⁻¹) / ((k + 1 : ℕ) : ℝ) := div_nonneg hα (Nat.cast_nonneg _)
      nlinarith

theorem warmupFactor_mono {β : ℝ} (hβ : 1 ≤ β) {m n : ℕ} (hmn : m ≤ n) :
    warmupFactor β m ≤ warmupFactor β n := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih =>
    cases k with
    | zero => rw [warmupFactor_one]; exact le_trans ih (by rw [warmupFactor_zero])
    | succ r =>
      rw [warmupFactor_succ (by omega)]
      have hα : 0 ≤ 1 - β⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hβ)
      have hdiv : 0 ≤ (1 - β⁻¹) / ((r + 1 : ℕ) : ℝ) := div_nonneg hα (Nat.cast_nonneg _)
      have h1 := one_le_warmupFactor hβ (r + 1)
      nlinarith

theorem warmupFactor_le_exp_mul_rpow {β : ℝ} (hβ : 1 ≤ β) {n : ℕ} (hn : 1 ≤ n) :
    warmupFactor β n ≤ Real.exp (1 - β⁻¹) * (n : ℝ) ^ (1 - β⁻¹) := by
  have hα : 0 ≤ 1 - β⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hβ)
  have hprod_le : ∀ k : ℕ, 1 ≤ k →
      warmupFactor β k ≤ Real.exp ((1 - β⁻¹) * harmonicNum (k - 1)) := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp [warmupFactor_one, harmonicNum_zero]
      | succ r =>
        rw [warmupFactor_succ (by omega)]
        have hih := ih (by omega)
        simp only [Nat.add_sub_cancel] at hih ⊢
        have hstep : 1 + (1 - β⁻¹) / ((r + 1 : ℕ) : ℝ) ≤
            Real.exp ((1 - β⁻¹) / ((r + 1 : ℕ) : ℝ)) := by
          linarith [Real.add_one_le_exp ((1 - β⁻¹) / ((r + 1 : ℕ) : ℝ))]
        have hnn : 0 ≤ 1 + (1 - β⁻¹) / ((r + 1 : ℕ) : ℝ) := by
          have : 0 ≤ (1 - β⁻¹) / ((r + 1 : ℕ) : ℝ) := div_nonneg hα (Nat.cast_nonneg _)
          linarith
        have hmul := mul_le_mul hih hstep hnn (le_of_lt (Real.exp_pos _))
        rw [← Real.exp_add] at hmul
        have hharm_eq : (1 - β⁻¹) * harmonicNum r + (1 - β⁻¹) / ((r + 1 : ℕ) : ℝ) =
            (1 - β⁻¹) * harmonicNum (r + 1) := by
          rw [harmonicNum_succ]
          ring
        rwa [hharm_eq] at hmul
  have h1 := hprod_le n hn
  have hharm : harmonicNum (n - 1) ≤ Real.log n + 1 := harmonicNum_pred_le_log_add_one hn
  have h2 : Real.exp ((1 - β⁻¹) * harmonicNum (n - 1)) ≤
      Real.exp ((1 - β⁻¹) * (Real.log n + 1)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hharm hα)
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have h3 : Real.exp ((1 - β⁻¹) * (Real.log n + 1)) =
      Real.exp (1 - β⁻¹) * (n : ℝ) ^ (1 - β⁻¹) := by
    rw [mul_add, mul_one, Real.exp_add, mul_comm (Real.exp _), Real.rpow_def_of_pos hnpos,
      mul_comm (Real.log (n : ℝ))]
  linarith

namespace BetaSamplingGame

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {α : Type*} [Fintype α] [DecidableEq α] {β : ℝ}

/-- Average weight $\rho_j = w_j(\mathcal{S}_j) / |\mathcal{S}_j|$
(and `0` if $\mathcal{S}_j = \emptyset$). -/
noncomputable def avgWeight (G : BetaSamplingGame μ α β) (j : ℕ) (ω : Ω) : ℝ :=
  totalWeight (G.S j ω) (G.w j ω) / ((G.S j ω).card : ℝ)

theorem avgWeight_eq (G : BetaSamplingGame μ α β) (j : ℕ) (ω : Ω) :
    G.avgWeight j ω = totalWeight (G.S j ω) (G.w j ω) / ((G.S j ω).card : ℝ) := by rfl

theorem totalWeight_nonneg (G : BetaSamplingGame μ α β) (j : ℕ) (ω : Ω) :
    0 ≤ totalWeight (G.S j ω) (G.w j ω) :=
  Finset.sum_nonneg fun A _ ↦ G.hw_nonneg j ω A

theorem avgWeight_nonneg (G : BetaSamplingGame μ α β) (j : ℕ) (ω : Ω) :
    0 ≤ G.avgWeight j ω :=
  div_nonneg (G.totalWeight_nonneg j ω) (Nat.cast_nonneg _)

theorem avgWeight_le_bound (G : BetaSamplingGame μ α β) (j : ℕ) (ω : Ω) :
    G.avgWeight j ω ≤ G.bound := by
  unfold avgWeight
  by_cases hcard : (G.S j ω).card = 0
  · simp [hcard, G.hbound_nonneg]
  · have hpos : (0 : ℝ) < ((G.S j ω).card : ℝ) := by positivity
    rw [div_le_iff₀ hpos]
    calc
      totalWeight (G.S j ω) (G.w j ω) = ∑ A ∈ G.S j ω, G.w j ω A := rfl
      _ ≤ ∑ _A ∈ G.S j ω, G.bound := Finset.sum_le_sum fun A hA ↦ G.hw_le_bound j ω A hA
      _ = G.bound * ((G.S j ω).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem totalWeight_measurable (G : BetaSamplingGame μ α β) (j : ℕ) :
    Measurable[G.ℰ j] (fun ω ↦ totalWeight (G.S j ω) (G.w j ω)) := by
  have heq : (fun ω ↦ totalWeight (G.S j ω) (G.w j ω)) =
      fun ω ↦ ∑ A : α, Set.indicator {ω' | A ∈ G.S j ω'} (fun ω' ↦ G.w j ω' A) ω := by
    ext ω
    unfold totalWeight
    rw [← Finset.sum_subset (Finset.subset_univ (G.S j ω))]
    · refine Finset.sum_congr rfl fun A hA ↦ ?_
      exact (Set.indicator_of_mem (show ω ∈ {ω' | A ∈ G.S j ω'} from hA)
        (fun ω' ↦ G.w j ω' A)).symm
    · intro A _ hnot
      exact Set.indicator_of_notMem (show ω ∉ {ω' | A ∈ G.S j ω'} from hnot)
        (fun ω' ↦ G.w j ω' A)
  rw [heq]
  exact Finset.measurable_sum _ fun A _ ↦ (G.hw_meas j A).indicator (G.hS_meas j A)

theorem card_measurable (G : BetaSamplingGame μ α β) (j : ℕ) :
    Measurable[G.ℰ j] (fun ω ↦ ((G.S j ω).card : ℝ)) := by
  have heq : (fun ω ↦ ((G.S j ω).card : ℝ)) =
      fun ω ↦ ∑ A : α, Set.indicator {ω' | A ∈ G.S j ω'} (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    have hcard : ((G.S j ω).card : ℝ) = ∑ _A ∈ G.S j ω, (1 : ℝ) := by simp
    rw [hcard, ← Finset.sum_subset (Finset.subset_univ (G.S j ω))]
    · refine Finset.sum_congr rfl fun A hA ↦ ?_
      exact (Set.indicator_of_mem (show ω ∈ {ω' | A ∈ G.S j ω'} from hA)
        (fun _ ↦ (1 : ℝ))).symm
    · intro A _ hnot
      exact Set.indicator_of_notMem (show ω ∉ {ω' | A ∈ G.S j ω'} from hnot)
        (fun _ ↦ (1 : ℝ))
  rw [heq]
  exact Finset.measurable_sum _ fun A _ ↦ measurable_const.indicator (G.hS_meas j A)

theorem avgWeight_measurable (G : BetaSamplingGame μ α β) (j : ℕ) :
    Measurable[G.ℰ j] (G.avgWeight j) :=
  (G.totalWeight_measurable j).div (G.card_measurable j)

theorem avgWeight_integrable [IsFiniteMeasure μ] (G : BetaSamplingGame μ α β) (j : ℕ) :
    Integrable (G.avgWeight j) μ :=
  Integrable.of_bound ((G.avgWeight_measurable j).mono (G.ℰ.le j) le_rfl).aestronglyMeasurable
    G.bound (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (G.avgWeight_nonneg j ω)]
      exact G.avgWeight_le_bound j ω)

theorem delProb_mul_pi_le_one (G : BetaSamplingGame μ α β) (j : ℕ) (ω : Ω) (A : α) :
    G.delProb j ω * G.π j ω A ≤ 1 := by
  by_cases hmem : A ∈ G.S j ω
  · by_cases hpos : 0 < totalWeight (G.S j ω) (G.w j ω)
    · have hπ1 : G.π j ω A ≤ 1 := by
        calc
          G.π j ω A ≤ ∑ B ∈ G.S j ω, G.π j ω B :=
            Finset.single_le_sum (fun B _ ↦ G.hπ_nonneg j ω B) hmem
          _ = 1 := G.hπ_sum j ω ⟨A, hmem⟩ hpos
      have ⟨_, hd1⟩ := G.hdelProb_mem j ω
      calc
        G.delProb j ω * G.π j ω A ≤ 1 * 1 :=
          mul_le_mul hd1 hπ1 (G.hπ_nonneg j ω A) zero_le_one
        _ = 1 := one_mul 1
    · have hzero : totalWeight (G.S j ω) (G.w j ω) = 0 :=
        le_antisymm (not_lt.mp hpos) (G.totalWeight_nonneg j ω)
      rw [G.hdelProb_zero_of_stopped j ω (Or.inr hzero), zero_mul]
      exact zero_le_one
  · rw [G.hπ_zero_of_not_mem j ω A hmem, mul_zero]
    exact zero_le_one

/-- One-step set-integral inequality factoring out the conditional transition law of a
`BetaSamplingGame`. -/
theorem setIntegral_step_le [IsFiniteMeasure μ] (G : BetaSamplingGame μ α β) (j : ℕ)
    {f_next f_keep : Ω → ℝ} {f_del : α → Ω → ℝ}
    (hf_next_int : Integrable f_next μ)
    (hf_keep_meas : Measurable[G.ℰ j] f_keep)
    (hf_keep_bdd : ∃ C, ∀ ω, |f_keep ω| ≤ C)
    (hf_del_meas : ∀ A, Measurable[G.ℰ j] (f_del A))
    (hf_del_bdd : ∀ A, ∃ C, ∀ ω, |f_del A ω| ≤ C)
    (hpt_no_del : ∀ ω, G.delBit j ω = false → f_next ω ≤ f_keep ω)
    (hpt_del : ∀ ω A, G.delBit j ω = true → G.delElem j ω = some A →
      f_next ω ≤ f_del A ω)
    {E : Set Ω} (hE : MeasurableSet[G.ℰ j] E) :
    ∫ ω in E, f_next ω ∂μ ≤
      ∫ ω in E, ((1 - G.delProb j ω) * f_keep ω +
        G.delProb j ω * ∑ A ∈ G.S j ω, G.π j ω A * f_del A ω) ∂μ := by
  classical
  have hE0 : MeasurableSet E := G.ℰ.le j _ hE
  let ind0 : Ω → ℝ := fun ω ↦ if G.delBit j ω = false then 1 else 0
  let indDel : α → Ω → ℝ := fun A ω ↦
    if G.delBit j ω = true ∧ G.delElem j ω = some A then 1 else 0
  have hind0_meas : Measurable ind0 := by
    have hs : MeasurableSet {ω | G.delBit j ω = false} := by
      have heq : {ω | G.delBit j ω = false} = {ω | G.delBit j ω = true}ᶜ := by
        ext ω; cases G.delBit j ω <;> simp
      rw [heq]
      exact (G.ℰ.le (j + 1) _ (G.hdelBit_meas j)).compl
    exact measurable_const.ite hs measurable_const
  have hindDel_meas : ∀ A, Measurable (indDel A) := fun A ↦ by
    have hs : MeasurableSet {ω | G.delBit j ω = true ∧ G.delElem j ω = some A} :=
      (G.ℰ.le (j + 1) _ (G.hdelBit_meas j)).inter (G.ℰ.le (j + 1) _ (G.hdelElem_meas j A))
    exact measurable_const.ite hs measurable_const
  have hind0_bdd : ∃ C, ∀ ω, |ind0 ω| ≤ C :=
    ⟨1, fun ω ↦ by unfold ind0; split_ifs <;> norm_num⟩
  have hindDel_bdd : ∀ A, ∃ C, ∀ ω, |indDel A ω| ≤ C := fun A ↦
    ⟨1, fun ω ↦ by unfold indDel; split_ifs <;> norm_num⟩
  have hpt : ∀ ω, f_next ω ≤ ind0 ω * f_keep ω + ∑ A : α, indDel A ω * f_del A ω := by
    intro ω
    cases hb : G.delBit j ω
    · have hsum0 : ∑ A : α, indDel A ω * f_del A ω = 0 :=
        Finset.sum_eq_zero fun A _ ↦ by simp [indDel, hb]
      simpa [ind0, hb, hsum0] using hpt_no_del ω hb
    · obtain ⟨-, -, Astar, _, hAeq, -, -⟩ := G.hstep_del j ω hb
      have hsum : ∑ A : α, indDel A ω * f_del A ω = f_del Astar ω := by
        rw [Finset.sum_eq_single Astar]
        · simp [indDel, hb, hAeq]
        · intro A _ hne; simp [indDel, hb, hAeq, hne.symm]
        · intro h; exact absurd (Finset.mem_univ Astar) h
      simpa [ind0, hb, hsum] using hpt_del ω Astar hb hAeq
  have hterm0_int : Integrable (fun ω ↦ ind0 ω * f_keep ω) μ := by
    obtain ⟨Ck, hCk⟩ := hf_keep_bdd
    exact Integrable.of_bound
      (hind0_meas.mul (hf_keep_meas.mono (G.ℰ.le j) le_rfl)).aestronglyMeasurable Ck
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |ind0 ω| ≤ 1 := by unfold ind0; split_ifs <;> norm_num
        calc
          |ind0 ω| * |f_keep ω| ≤ 1 * Ck :=
            mul_le_mul h1 (hCk ω) (abs_nonneg _) zero_le_one
          _ = Ck := one_mul Ck)
  have htermDel_int : ∀ A, Integrable (fun ω ↦ indDel A ω * f_del A ω) μ := fun A ↦ by
    obtain ⟨Cd, hCd⟩ := hf_del_bdd A
    exact Integrable.of_bound
      ((hindDel_meas A).mul ((hf_del_meas A).mono (G.ℰ.le j) le_rfl)).aestronglyMeasurable Cd
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |indDel A ω| ≤ 1 := by unfold indDel; split_ifs <;> norm_num
        calc
          |indDel A ω| * |f_del A ω| ≤ 1 * Cd :=
            mul_le_mul h1 (hCd ω) (abs_nonneg _) zero_le_one
          _ = Cd := one_mul Cd)
  have hrhs_int : Integrable (fun ω ↦ ind0 ω * f_keep ω + ∑ A : α, indDel A ω * f_del A ω) μ :=
    hterm0_int.add (MeasureTheory.integrable_finsetSum _ fun A _ ↦ htermDel_int A)
  have hle1 : ∫ ω in E, f_next ω ∂μ ≤
      ∫ ω in E, (ind0 ω * f_keep ω + ∑ A : α, indDel A ω * f_del A ω) ∂μ :=
    setIntegral_mono_on hf_next_int.integrableOn hrhs_int.integrableOn hE0 fun ω _ ↦ hpt ω
  have heq_keep : ∫ ω in E, ind0 ω * f_keep ω ∂μ =
      ∫ ω in E, (1 - G.delProb j ω) * f_keep ω ∂μ :=
    setIntegral_mul_of_condExp_ae_eq (G.ℰ.le j) hf_keep_meas hf_keep_bdd hind0_meas hind0_bdd
      (G.hcond_no_del j) hE
  have heq_del : ∀ A : α, ∫ ω in E, indDel A ω * f_del A ω ∂μ =
      ∫ ω in E, (G.delProb j ω * G.π j ω A) * f_del A ω ∂μ := fun A ↦
    setIntegral_mul_of_condExp_ae_eq (G.ℰ.le j) (hf_del_meas A) (hf_del_bdd A)
      (hindDel_meas A) (hindDel_bdd A) (G.hcond_del_elem j A) hE
  have hkeep_rhs_int : Integrable (fun ω ↦ (1 - G.delProb j ω) * f_keep ω) μ := by
    obtain ⟨Ck, hCk⟩ := hf_keep_bdd
    exact Integrable.of_bound
      (((measurable_const.sub (G.hdelProb_meas j)).mul hf_keep_meas).mono (G.ℰ.le j)
        le_rfl).aestronglyMeasurable Ck
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have ⟨h0, h1⟩ := G.hdelProb_mem j ω
        have habs : |1 - G.delProb j ω| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
        calc
          |1 - G.delProb j ω| * |f_keep ω| ≤ 1 * Ck :=
            mul_le_mul habs (hCk ω) (abs_nonneg _) zero_le_one
          _ = Ck := one_mul Ck)
  have hdel_rhs_int : ∀ A : α, Integrable (fun ω ↦ (G.delProb j ω * G.π j ω A) * f_del A ω) μ := by
    intro A
    obtain ⟨Cd, hCd⟩ := hf_del_bdd A
    exact Integrable.of_bound
      ((((G.hdelProb_meas j).mul (G.hπ_meas j A)).mul (hf_del_meas A)).mono (G.ℰ.le j)
        le_rfl).aestronglyMeasurable Cd
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hnn : 0 ≤ G.delProb j ω * G.π j ω A :=
          mul_nonneg (G.hdelProb_mem j ω).1 (G.hπ_nonneg j ω A)
        have habs : |G.delProb j ω * G.π j ω A| ≤ 1 := by
          rw [abs_of_nonneg hnn]
          exact G.delProb_mul_pi_le_one j ω A
        calc
          |G.delProb j ω * G.π j ω A| * |f_del A ω| ≤ 1 * Cd :=
            mul_le_mul habs (hCd ω) (abs_nonneg _) zero_le_one
          _ = Cd := one_mul Cd)
  have heq_sum : ∫ ω in E, (ind0 ω * f_keep ω + ∑ A : α, indDel A ω * f_del A ω) ∂μ =
      ∫ ω in E, ((1 - G.delProb j ω) * f_keep ω +
        G.delProb j ω * ∑ A ∈ G.S j ω, G.π j ω A * f_del A ω) ∂μ := by
    rw [integral_add hterm0_int.integrableOn
      (MeasureTheory.integrable_finsetSum _ fun A _ ↦ (htermDel_int A).integrableOn),
      MeasureTheory.integral_finsetSum _ fun A _ ↦ (htermDel_int A).integrableOn,
      heq_keep]
    simp_rw [heq_del]
    rw [← MeasureTheory.integral_finsetSum _ fun A _ ↦ (hdel_rhs_int A).integrableOn,
      ← integral_add hkeep_rhs_int.integrableOn
        (MeasureTheory.integrable_finsetSum _ fun A _ ↦ (hdel_rhs_int A).integrableOn)]
    refine setIntegral_congr_fun hE0 fun ω _ ↦ ?_
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (G.S j ω))]
    · refine Finset.sum_congr rfl fun A _ ↦ by ring
    · intro A _ hnot
      rw [G.hπ_zero_of_not_mem j ω A hnot, mul_zero, zero_mul]
  linarith

/-- One-step deterministic average-weight bound after deleting `Astar` from `S` under a
$\beta$-noisy distribution `π` (`main.tex:302-335`). -/
private theorem sum_pi_avgWeight_erase_le (G : BetaSamplingGame μ α β) (j : ℕ) (ω : Ω)
    (hge2 : 2 ≤ (G.S j ω).card) (hpos : 0 < totalWeight (G.S j ω) (G.w j ω)) :
    ∑ A ∈ G.S j ω, G.π j ω A *
      ((totalWeight (G.S j ω) (G.w j ω) - G.w j ω A) / (((G.S j ω).card : ℝ) - 1)) ≤
      (1 + (1 - β⁻¹) / (((G.S j ω).card : ℝ) - 1)) * G.avgWeight j ω := by
  have hne : (G.S j ω).Nonempty := Finset.card_pos.mp (by omega)
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one G.hβ
  have hn_pos : (0 : ℝ) < ((G.S j ω).card : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < ((G.S j ω).card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ ((G.S j ω).card : ℝ) := by exact_mod_cast hge2
    linarith
  have hcs : totalWeight (G.S j ω) (G.w j ω) ^ 2 ≤
      ((G.S j ω).card : ℝ) * ∑ A ∈ G.S j ω, G.w j ω A ^ 2 := by
    simpa [totalWeight] using
      sq_sum_le_card_mul_sum_sq (s := G.S j ω) (f := fun A ↦ G.w j ω A)
  have hexp_w : G.avgWeight j ω / β ≤ ∑ A ∈ G.S j ω, G.π j ω A * G.w j ω A := by
    have h1 : β⁻¹ * ((∑ A ∈ G.S j ω, G.w j ω A ^ 2) / totalWeight (G.S j ω) (G.w j ω)) ≤
        ∑ A ∈ G.S j ω, G.π j ω A * G.w j ω A := by
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_le_sum fun A hA ↦ ?_
      have hlo := (G.hπ_bounds j ω hne hpos A hA).1
      have hmul := mul_le_mul_of_nonneg_right hlo (G.hw_nonneg j ω A)
      calc
        β⁻¹ * (G.w j ω A ^ 2 / totalWeight (G.S j ω) (G.w j ω))
            = β⁻¹ * (G.w j ω A / totalWeight (G.S j ω) (G.w j ω)) * G.w j ω A := by ring
        _ ≤ G.π j ω A * G.w j ω A := hmul
    have h2 : G.avgWeight j ω / β ≤
        β⁻¹ * ((∑ A ∈ G.S j ω, G.w j ω A ^ 2) / totalWeight (G.S j ω) (G.w j ω)) := by
      unfold avgWeight
      have hdiv : totalWeight (G.S j ω) (G.w j ω) ^ 2 / ((G.S j ω).card : ℝ) ≤
          ∑ A ∈ G.S j ω, G.w j ω A ^ 2 :=
        (div_le_iff₀ hn_pos).mpr (by linarith)
      have h3 : totalWeight (G.S j ω) (G.w j ω) / ((G.S j ω).card : ℝ) ≤
          (∑ A ∈ G.S j ω, G.w j ω A ^ 2) / totalWeight (G.S j ω) (G.w j ω) := by
        rw [div_le_div_iff₀ hn_pos hpos]
        linarith
      calc
        totalWeight (G.S j ω) (G.w j ω) / ((G.S j ω).card : ℝ) / β
            = β⁻¹ * (totalWeight (G.S j ω) (G.w j ω) / ((G.S j ω).card : ℝ)) := by ring
        _ ≤ β⁻¹ * ((∑ A ∈ G.S j ω, G.w j ω A ^ 2) / totalWeight (G.S j ω) (G.w j ω)) :=
          mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr (le_of_lt hβpos))
    exact le_trans h2 h1
  have hsum_eq :
      ∑ A ∈ G.S j ω, G.π j ω A *
        ((totalWeight (G.S j ω) (G.w j ω) - G.w j ω A) / (((G.S j ω).card : ℝ) - 1)) =
      (totalWeight (G.S j ω) (G.w j ω) - ∑ A ∈ G.S j ω, G.π j ω A * G.w j ω A) /
        (((G.S j ω).card : ℝ) - 1) := by
    have h1 : ∀ A ∈ G.S j ω,
        G.π j ω A * ((totalWeight (G.S j ω) (G.w j ω) - G.w j ω A) /
          (((G.S j ω).card : ℝ) - 1)) =
        (G.π j ω A * totalWeight (G.S j ω) (G.w j ω) - G.π j ω A * G.w j ω A) /
          (((G.S j ω).card : ℝ) - 1) := fun A _ ↦ by ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul,
      G.hπ_sum j ω hne hpos, one_mul]
  rw [hsum_eq]
  have hW : totalWeight (G.S j ω) (G.w j ω) = ((G.S j ω).card : ℝ) * G.avgWeight j ω := by
    unfold avgWeight
    field_simp [ne_of_gt hn_pos]
  calc
    (totalWeight (G.S j ω) (G.w j ω) - ∑ A ∈ G.S j ω, G.π j ω A * G.w j ω A) /
        (((G.S j ω).card : ℝ) - 1)
        ≤ (totalWeight (G.S j ω) (G.w j ω) - G.avgWeight j ω / β) /
          (((G.S j ω).card : ℝ) - 1) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hn1_pos)
    _ = (1 + (1 - β⁻¹) / (((G.S j ω).card : ℝ) - 1)) * G.avgWeight j ω := by
      rw [hW]
      field_simp [ne_of_gt hn1_pos, ne_of_gt hβpos]
      ring

private theorem card_fn_measurable (G : BetaSamplingGame μ α β) (j : ℕ) (f : ℕ → ℝ) :
    Measurable[G.ℰ j] (fun ω ↦ f (G.S j ω).card) := by
  have heq : (fun ω ↦ f (G.S j ω).card) =
      fun ω ↦ ∑ n ∈ Finset.range (Fintype.card α + 1),
        Set.indicator {ω' | ((G.S j ω').card : ℝ) = (n : ℝ)} (fun _ ↦ f n) ω := by
    ext ω
    have hlt : (G.S j ω).card < Fintype.card α + 1 :=
      Nat.lt_succ_of_le (Finset.card_le_univ _)
    rw [Finset.sum_eq_single (G.S j ω).card]
    · rw [Set.indicator_of_mem rfl]
    · intro n _ hne
      have hnot : ω ∉ {ω' | ((G.S j ω').card : ℝ) = (n : ℝ)} := by
        intro hmem
        exact hne (by exact_mod_cast hmem.symm)
      rw [Set.indicator_of_notMem hnot]
    · intro h; exact absurd (Finset.mem_range.mpr hlt) h
  rw [heq]
  refine Finset.measurable_sum _ fun n _ ↦ measurable_const.indicator ?_
  exact (G.card_measurable j) (measurableSet_singleton (n : ℝ))

/-- **Section 2.2 (`main.tex:349-374`)**: $(G(|\mathcal{S}_j|) \rho_j)_{j \ge 0}$ is a bounded
supermartingale for every $\beta \ge 1$. -/
theorem warmup_supermartingale [IsFiniteMeasure μ] (G : BetaSamplingGame μ α β) :
    IsBoundedSupermartingale (fun j ω ↦ warmupFactor β (G.S j ω).card * G.avgWeight j ω)
      G.ℰ μ := by
  let M : ℝ := warmupFactor β (Fintype.card α) * G.bound
  have hM_nn : 0 ≤ M :=
    mul_nonneg (le_trans zero_le_one (one_le_warmupFactor G.hβ _)) G.hbound_nonneg
  have hmeas : ∀ j, Measurable[G.ℰ j]
      (fun ω ↦ warmupFactor β (G.S j ω).card * G.avgWeight j ω) := fun j ↦
    (G.card_fn_measurable j (warmupFactor β)).mul (G.avgWeight_measurable j)
  have hbdd : ∀ j ω, |warmupFactor β (G.S j ω).card * G.avgWeight j ω| ≤ M := fun j ω ↦ by
    have hnn : 0 ≤ warmupFactor β (G.S j ω).card * G.avgWeight j ω :=
      mul_nonneg (le_trans zero_le_one (one_le_warmupFactor G.hβ _)) (G.avgWeight_nonneg j ω)
    rw [abs_of_nonneg hnn]
    exact mul_le_mul (warmupFactor_mono G.hβ (Finset.card_le_univ _))
      (G.avgWeight_le_bound j ω) (G.avgWeight_nonneg j ω)
      (le_trans zero_le_one (one_le_warmupFactor G.hβ _))
  have hint : ∀ j, Integrable (fun ω ↦ warmupFactor β (G.S j ω).card * G.avgWeight j ω) μ :=
    fun j ↦ Integrable.of_bound ((hmeas j).mono (G.ℰ.le j) le_rfl).aestronglyMeasurable M
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hbdd j ω)
  refine ⟨supermartingale_of_setIntegral_succ_le (fun j ↦ (hmeas j).stronglyMeasurable) hint
    (fun j E hE ↦ ?_), ⟨M, fun j ↦ ae_of_all _ (hbdd j)⟩⟩
  let f_del : α → Ω → ℝ := fun A ω ↦
    if A ∈ G.S j ω ∧ 2 ≤ (G.S j ω).card then
      warmupFactor β ((G.S j ω).card - 1) *
        ((totalWeight (G.S j ω) (G.w j ω) - G.w j ω A) / (((G.S j ω).card : ℝ) - 1))
    else 0
  have hf_del_meas : ∀ A, Measurable[G.ℰ j] (f_del A) := fun A ↦ by
    have hs2 : MeasurableSet[G.ℰ j] {ω | 2 ≤ (G.S j ω).card} := by
      have heq : {ω | 2 ≤ (G.S j ω).card} = {ω | (2 : ℝ) ≤ ((G.S j ω).card : ℝ)} := by
        ext ω; exact_mod_cast Iff.rfl
      rw [heq]
      exact (G.card_measurable j) measurableSet_Ici
    have hs : MeasurableSet[G.ℰ j] {ω | A ∈ G.S j ω ∧ 2 ≤ (G.S j ω).card} :=
      (G.hS_meas j A).inter hs2
    exact ((G.card_fn_measurable j fun n ↦ warmupFactor β (n - 1)).mul
      (((G.totalWeight_measurable j).sub (G.hw_meas j A)).div
        ((G.card_measurable j).sub measurable_const))).ite hs measurable_const
  have hf_del_bdd : ∀ A, ∃ C, ∀ ω, |f_del A ω| ≤ C := fun A ↦ by
    refine ⟨M, fun ω ↦ ?_⟩
    unfold f_del
    split_ifs with hcond
    · obtain ⟨hmem, hge2⟩ := hcond
      have htot_eq : totalWeight (G.S j ω) (G.w j ω) - G.w j ω A =
          totalWeight ((G.S j ω).erase A) (G.w j ω) := by
        unfold totalWeight
        have := Finset.add_sum_erase (G.S j ω) (G.w j ω) hmem
        linarith
      have hcard_er : (((G.S j ω).erase A).card : ℝ) = ((G.S j ω).card : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hmem, Nat.cast_sub (by omega : 1 ≤ (G.S j ω).card),
          Nat.cast_one]
      have havg_le : (totalWeight (G.S j ω) (G.w j ω) - G.w j ω A) /
          (((G.S j ω).card : ℝ) - 1) ≤ G.bound := by
        rw [htot_eq, ← hcard_er]
        have hpos : (0 : ℝ) < (((G.S j ω).erase A).card : ℝ) := by
          rw [hcard_er]
          have h2 : (2 : ℝ) ≤ ((G.S j ω).card : ℝ) := by exact_mod_cast hge2
          linarith
        rw [div_le_iff₀ hpos]
        calc
          totalWeight ((G.S j ω).erase A) (G.w j ω)
              ≤ ∑ _B ∈ (G.S j ω).erase A, G.bound :=
                Finset.sum_le_sum fun B hB ↦ G.hw_le_bound j ω B (Finset.mem_of_mem_erase hB)
          _ = G.bound * (((G.S j ω).erase A).card : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hnn : 0 ≤ (totalWeight (G.S j ω) (G.w j ω) - G.w j ω A) /
          (((G.S j ω).card : ℝ) - 1) := by
        rw [htot_eq, ← hcard_er]
        exact div_nonneg (Finset.sum_nonneg fun B _ ↦ G.hw_nonneg j ω B) (Nat.cast_nonneg _)
      have hGnn : 0 ≤ warmupFactor β ((G.S j ω).card - 1) :=
        le_trans zero_le_one (one_le_warmupFactor G.hβ _)
      rw [abs_of_nonneg (mul_nonneg hGnn hnn)]
      exact mul_le_mul (warmupFactor_mono G.hβ (le_trans (Nat.sub_le _ 1) (Finset.card_le_univ _)))
        havg_le hnn (le_trans zero_le_one (one_le_warmupFactor G.hβ _))
    · simp only [abs_zero]; exact hM_nn
  have hstep := G.setIntegral_step_le j (hint (j + 1)) (hmeas j) ⟨M, hbdd j⟩ hf_del_meas
    hf_del_bdd
    (fun ω hfalse ↦ by
      obtain ⟨hS, hw⟩ := G.hstep_no_del j ω hfalse
      unfold avgWeight
      rw [hS]
      have htot : totalWeight (G.S j ω) (G.w (j + 1) ω) ≤ totalWeight (G.S j ω) (G.w j ω) :=
        Finset.sum_le_sum fun A hA ↦ hw A hA
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right htot (Nat.cast_nonneg _))
        (le_trans zero_le_one (one_le_warmupFactor G.hβ _)))
    (fun ω A htrue hAeq ↦ by
      obtain ⟨-, -, Astar, hAmem, hAstar_eq, hS, hw⟩ := G.hstep_del j ω htrue
      have hEq : A = Astar := Option.some.inj (hAeq.symm.trans hAstar_eq)
      subst hEq
      by_cases hge2 : 2 ≤ (G.S j ω).card
      · simp only [f_del, hAmem, hge2, and_self, ↓reduceIte]
        unfold avgWeight
        rw [hS, Finset.card_erase_of_mem hAmem]
        refine mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one (one_le_warmupFactor G.hβ _))
        rw [Nat.cast_sub (by omega : 1 ≤ (G.S j ω).card), Nat.cast_one]
        have htot : totalWeight ((G.S j ω).erase A) (G.w (j + 1) ω) ≤
            totalWeight (G.S j ω) (G.w j ω) - G.w j ω A := by
          calc
            totalWeight ((G.S j ω).erase A) (G.w (j + 1) ω)
                ≤ totalWeight ((G.S j ω).erase A) (G.w j ω) :=
                  Finset.sum_le_sum fun B hB ↦ hw B hB
            _ = totalWeight (G.S j ω) (G.w j ω) - G.w j ω A := by
                  unfold totalWeight
                  have := Finset.add_sum_erase (G.S j ω) (G.w j ω) hAmem
                  linarith
        exact div_le_div_of_nonneg_right htot (by
          have h2 : (2 : ℝ) ≤ ((G.S j ω).card : ℝ) := by exact_mod_cast hge2
          linarith)
      · have hcard1 : (G.S j ω).card = 1 := by
          have := Finset.card_pos.mpr ⟨A, hAmem⟩; omega
        have her : ((G.S j ω).erase A).card = 0 := by
          rw [Finset.card_erase_of_mem hAmem, hcard1]
        simp only [f_del, hge2, and_false, ↓reduceIte, hS, avgWeight, her, Nat.cast_zero, div_zero,
          mul_zero, le_rfl]) hE
  refine le_trans hstep ?_
  have hrhs_int : Integrable (fun ω ↦ (1 - G.delProb j ω) *
      (warmupFactor β (G.S j ω).card * G.avgWeight j ω) +
      G.delProb j ω * ∑ A ∈ G.S j ω, G.π j ω A * f_del A ω) μ := by
    have h1 : Integrable (fun ω ↦ (1 - G.delProb j ω) *
        (warmupFactor β (G.S j ω).card * G.avgWeight j ω)) μ :=
      Integrable.of_bound
        (((measurable_const.sub (G.hdelProb_meas j)).mul (hmeas j)).mono (G.ℰ.le j)
          le_rfl).aestronglyMeasurable M
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have ⟨h0, h1⟩ := G.hdelProb_mem j ω
          have habs : |1 - G.delProb j ω| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
          calc
            |1 - G.delProb j ω| * |warmupFactor β (G.S j ω).card * G.avgWeight j ω|
                ≤ 1 * M := mul_le_mul habs (hbdd j ω) (abs_nonneg _) zero_le_one
            _ = M := one_mul M)
    have h2 : Integrable (fun ω ↦ G.delProb j ω * ∑ A ∈ G.S j ω, G.π j ω A * f_del A ω) μ := by
      have heq : (fun ω ↦ G.delProb j ω * ∑ A ∈ G.S j ω, G.π j ω A * f_del A ω) =
          fun ω ↦ ∑ A : α, (G.delProb j ω * G.π j ω A) * f_del A ω := by
        ext ω
        rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (G.S j ω))]
        · refine Finset.sum_congr rfl fun A _ ↦ by ring
        · intro A _ hnot; rw [G.hπ_zero_of_not_mem j ω A hnot, mul_zero, zero_mul]
      rw [heq]
      refine MeasureTheory.integrable_finsetSum _ fun A _ ↦ ?_
      obtain ⟨Cd, hCd⟩ := hf_del_bdd A
      exact Integrable.of_bound
        ((((G.hdelProb_meas j).mul (G.hπ_meas j A)).mul (hf_del_meas A)).mono (G.ℰ.le j)
          le_rfl).aestronglyMeasurable Cd
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have hnn := mul_nonneg (G.hdelProb_mem j ω).1 (G.hπ_nonneg j ω A)
          have habs : |G.delProb j ω * G.π j ω A| ≤ 1 := by
            rw [abs_of_nonneg hnn]; exact G.delProb_mul_pi_le_one j ω A
          calc
            |G.delProb j ω * G.π j ω A| * |f_del A ω|
                ≤ 1 * Cd := mul_le_mul habs (hCd ω) (abs_nonneg _) zero_le_one
            _ = Cd := one_mul Cd)
    exact h1.add h2
  refine setIntegral_mono_on hrhs_int.integrableOn (hint j).integrableOn (G.ℰ.le j _ hE)
    fun ω _ ↦ ?_
  have ⟨hd0, _⟩ := G.hdelProb_mem j ω
  by_cases hpos : 0 < totalWeight (G.S j ω) (G.w j ω)
  · by_cases hge2 : 2 ≤ (G.S j ω).card
    · have hsum_le : ∑ A ∈ G.S j ω, G.π j ω A * f_del A ω ≤
          warmupFactor β (G.S j ω).card * G.avgWeight j ω := by
        have hpull : ∑ A ∈ G.S j ω, G.π j ω A * f_del A ω =
            warmupFactor β ((G.S j ω).card - 1) *
              ∑ A ∈ G.S j ω, G.π j ω A *
                ((totalWeight (G.S j ω) (G.w j ω) - G.w j ω A) / (((G.S j ω).card : ℝ) - 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun A hA ↦ ?_
          simp only [f_del, hA, hge2, and_self, ↓reduceIte]
          ring
        rw [hpull]
        have hGnn : 0 ≤ warmupFactor β ((G.S j ω).card - 1) :=
          le_trans zero_le_one (one_le_warmupFactor G.hβ _)
        have h1 := mul_le_mul_of_nonneg_left (G.sum_pi_avgWeight_erase_le j ω hge2 hpos) hGnn
        have hsucc : warmupFactor β (G.S j ω).card =
            warmupFactor β ((G.S j ω).card - 1) *
              (1 + (1 - β⁻¹) / (((G.S j ω).card : ℝ) - 1)) := by
          have hsub1 : (G.S j ω).card - 1 + 1 = (G.S j ω).card := by omega
          have hcast : (((G.S j ω).card - 1 : ℕ) : ℝ) = ((G.S j ω).card : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          conv_lhs => rw [← hsub1]
          rw [warmupFactor_succ (by omega), hcast]
        rw [hsucc]
        linarith
      nlinarith
    · have hsum0 : ∑ A ∈ G.S j ω, G.π j ω A * f_del A ω = 0 :=
        Finset.sum_eq_zero fun A _ ↦ by simp [f_del, hge2]
      rw [hsum0, mul_zero, add_zero]
      have hnn : 0 ≤ warmupFactor β (G.S j ω).card * G.avgWeight j ω :=
        mul_nonneg (le_trans zero_le_one (one_le_warmupFactor G.hβ _)) (G.avgWeight_nonneg j ω)
      nlinarith
  · have hzero : totalWeight (G.S j ω) (G.w j ω) = 0 :=
      le_antisymm (not_lt.mp hpos) (G.totalWeight_nonneg j ω)
    rw [G.hdelProb_zero_of_stopped j ω (Or.inr hzero), sub_zero, one_mul, zero_mul, add_zero]

/-- **Lemma 2.4 (`lem:beta-one`, `main.tex:243-297`)**: In the $\beta$-sampling game with
$\beta = 1$, $(\rho_j)_{j \ge 0}$ is a bounded supermartingale with respect to
$(\mathcal{E}_j)_{j \ge 0}$. -/
theorem avgWeight_supermartingale_of_beta_eq_one [IsFiniteMeasure μ]
    (G : BetaSamplingGame μ α β) (hβ1 : β = 1) :
    IsBoundedSupermartingale G.avgWeight G.ℰ μ := by
  have hG1 : ∀ n, warmupFactor β n = 1 := fun n ↦ by
    unfold warmupFactor
    simp [hβ1]
  have hwarm := G.warmup_supermartingale
  have heq : (fun j ω ↦ warmupFactor β (G.S j ω).card * G.avgWeight j ω) = G.avgWeight := by
    ext j ω
    simp [hG1]
  rwa [heq] at hwarm

/-- **Lemma 2.4 corollary (`lem:beta-one`, `main.tex:244-247`)**: When $\beta = 1$,
$\mathbf{E}[\rho_k \mid \mathcal{E}_s] \le \rho_s$ for every $0 \le s < k$. -/
theorem avgWeight_condExp_le_of_beta_eq_one [IsFiniteMeasure μ]
    (G : BetaSamplingGame μ α β) (hβ1 : β = 1) {s k : ℕ} (hsk : s < k) :
    μ[G.avgWeight k | G.ℰ s] ≤ᵐ[μ] G.avgWeight s :=
  bounded_supermartingale_tower (G.avgWeight_supermartingale_of_beta_eq_one hβ1) hsk

/-- **Section 2.2 warm-up bound (`main.tex:375-403`)**:
$\mathbf{E}[\rho_k \mid \mathcal{E}_s] \le e^{1 - \beta^{-1}} |\mathcal{S}_s|^{1 - \beta^{-1}}
\rho_s$ almost surely for every $0 \le s < k$. -/
theorem warmup_avgWeight_bound [IsFiniteMeasure μ]
    (G : BetaSamplingGame μ α β) {s k : ℕ} (hsk : s < k) :
    μ[G.avgWeight k | G.ℰ s] ≤ᵐ[μ]
      fun ω ↦ Real.exp (1 - β⁻¹) * ((G.S s ω).card : ℝ) ^ (1 - β⁻¹) * G.avgWeight s ω := by
  have hwarm := G.warmup_supermartingale
  have htower := bounded_supermartingale_tower hwarm hsk
  have hmono : μ[G.avgWeight k | G.ℰ s] ≤ᵐ[μ]
      μ[fun ω ↦ warmupFactor β (G.S k ω).card * G.avgWeight k ω | G.ℰ s] :=
    condExp_mono (G.avgWeight_integrable k) (hwarm.supermartingale.integrable k)
      (ae_of_all _ fun ω ↦ by
        have h1 := one_le_warmupFactor G.hβ (G.S k ω).card
        nlinarith [G.avgWeight_nonneg k ω])
  filter_upwards [hmono, htower] with ω hω1 hω2
  refine le_trans (le_trans hω1 hω2) ?_
  by_cases hcard : (G.S s ω).card = 0
  · simp [avgWeight, hcard]
  · exact mul_le_mul_of_nonneg_right
      (warmupFactor_le_exp_mul_rpow G.hβ (Nat.pos_of_ne_zero hcard))
      (G.avgWeight_nonneg s ω)

end BetaSamplingGame

end Papers.arxiv_2608_02318

end
