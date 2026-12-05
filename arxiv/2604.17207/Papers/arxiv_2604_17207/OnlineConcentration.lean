module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enoch Hyunwook Kang, "Demystifying the
   Unreasonable Effectiveness of Greedy Alignment Methods", arXiv:2604.17207,
   https://arxiv.org/abs/2604.17207. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.AzumaHoeffding
public import Papers.arxiv_2604_17207.RegretAndGap

import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Martingale Concentration, Substantial Rounds, and Ionescu–Tulcea RLHF Law (`arXiv:2604.17207`)

This module formalizes the concentration and online-process machinery of Appendix D of
Enoch Hyunwook Kang, *Demystifying the Unreasonable Effectiveness of Greedy Alignment Methods*
(`arXiv:2604.17207`):

* `OnlinePreferenceProcess`: a general filtered online preference-feedback process with regular
  one-step conditional laws supported on `S_{π₀}^K`.
* `bt_tail_support`: Lemma `lem:bt_tail_support` (`main.tex:1524-1625`), uniform deviation tail
  bound via an `ε`-net and the Azuma–Hoeffding inequality.
* `tsum_min_one_exp_le`: shared geometric-tail summation lemma used in both
  `eps_substantial_rounds_from_loss_gap` and `bounded_regret_online_rlhf`.
* `eps_substantial_rounds_from_loss_gap`: Lemma `lem:eps_substantial_rounds_from_loss_gap`
  (`main.tex:1627-1824`), exponential tail bound, Borel–Cantelli a.s. finiteness, and expected
  count bound on `ε₀`-substantial rounds.
* `rlhfStepKernel`, `onlineRLHFMeasure`, `onlineRLHFProcess`: explicit Ionescu–Tulcea
  construction (via `ProbabilityTheory.Kernel.trajMeasure`) of the infinite-horizon greedy
  online RLHF trajectory probability space `P_p` and verification of all process axioms.
-/

public section

namespace Papers.arxiv_2604_17207

open MeasureTheory ProbabilityTheory Finset Set Filter TopologicalSpace
open PaperLib.InformationTheory PaperLib.MeasureTheory PaperLib.Probability
open scoped ENNReal NNReal Topology

section OnlineProcess

variable {X A : Type*} [MeasurableSpace X] [MetricSpace A] [SeparableSpace A]
  [MeasurableSpace A] [BorelSpace A]

/-- A single round observation `(x, a, y)` in `K`-slate preference feedback. -/
abbrev RoundObs (X A : Type*) (K : ℕ) := X × (Fin K → A) × Fin K

/-- A filtered online preference-feedback process with regular one-step conditional laws
supported on `S_{π₀}^K` (`main.tex:269-304, 1521-1535`). Rounds are `0`-indexed (`s = 0` is
the paper's round `1`). -/
structure OnlinePreferenceProcess (π₀ : Kernel X A) (K : ℕ) where
  /-- Underlying sample space. -/
  Ω : Type*
  /-- Measurable space structure on `Ω`. -/
  mΩ : MeasurableSpace Ω
  /-- Probability measure on `Ω`. -/
  P : @Measure Ω mΩ
  /-- `P` is a probability measure. -/
  isProb : @IsProbabilityMeasure Ω mΩ P
  /-- Interaction history filtration `(H_s)_{s ≥ 0}`. -/
  ℱ : Filtration ℕ mΩ
  /-- Context observed at round `s` (paper round `s + 1`). -/
  xs : ℕ → Ω → X
  /-- Slate sampled at round `s`. -/
  as : ℕ → Ω → Fin K → A
  /-- Preferred index observed at round `s`. -/
  ys : ℕ → Ω → Fin K
  /-- Regular conditional distribution of `(xs s, as s, ys s)` given `ℱ s`. -/
  condLaw : ℕ → Ω → Measure (RoundObs X A K)
  /-- Each conditional law is a probability measure. -/
  isProb_condLaw : ∀ s ω, IsProbabilityMeasure (condLaw s ω)
  /-- Round `s` observations are `ℱ (s + 1)`-measurable. -/
  adapted_obs : ∀ s, @Measurable Ω (RoundObs X A K) (ℱ (s + 1)) _
    (fun ω ↦ (xs s ω, as s ω, ys s ω))
  /-- Regular conditional expectation identity for observables bounded on `S_{π₀}^K`. -/
  condExp_eq : ∀ s (f : RoundObs X A K → ℝ), Measurable f →
    (∃ C : ℝ, ∀ z : RoundObs X A K, (∀ k : Fin K, z.2.1 k ∈ supportAt π₀ z.1) → |f z| ≤ C) →
    P[fun ω ↦ f (xs s ω, as s ω, ys s ω) | ℱ s] =ᵐ[P]
      fun ω ↦ ∫ z, f z ∂(condLaw s ω)
  /-- Realized slate coordinates lie in `supp(π₀(· | X_s))` almost surely. -/
  ae_in_support : ∀ s, ∀ᵐ ω ∂P, ∀ k : Fin K, as s ω k ∈ supportAt π₀ (xs s ω)
  /-- Conditional slate coordinates lie in `supp(π₀(· | x))` almost surely. -/
  condLaw_ae_in_support : ∀ s, ∀ᵐ ω ∂P, ∀ᵐ z ∂(condLaw s ω),
    ∀ k : Fin K, z.2.1 k ∈ supportAt π₀ z.1

instance OnlinePreferenceProcess.instMeasurableSpace {π₀ : Kernel X A} {K : ℕ}
    (proc : OnlinePreferenceProcess π₀ K) : MeasurableSpace proc.Ω :=
  proc.mΩ

instance OnlinePreferenceProcess.instIsProbabilityMeasure {π₀ : Kernel X A} {K : ℕ}
    (proc : OnlinePreferenceProcess π₀ K) : IsProbabilityMeasure proc.P :=
  proc.isProb

instance OnlinePreferenceProcess.instIsProbabilityMeasureCondLaw {π₀ : Kernel X A} {K : ℕ}
    (proc : OnlinePreferenceProcess π₀ K) (s : ℕ) (ω : proc.Ω) :
    IsProbabilityMeasure (proc.condLaw s ω) :=
  proc.isProb_condLaw s ω

/-- Regular conditional expected MNL loss at round `s` given `ℱ s`. -/
noncomputable def condMnlLoss {π₀ : Kernel X A} {K : ℕ}
    (proc : OnlinePreferenceProcess π₀ K) (s : ℕ) (R : X × A → ℝ) (ω : proc.Ω) : ℝ :=
  ∫ z, mnlLoss (mnlVec R z.1 z.2.1) z.2.2 ∂(proc.condLaw s ω)

omit [SeparableSpace A] [BorelSpace A] in
theorem condMnlLoss_eq {π₀ : Kernel X A} {K : ℕ}
    (proc : OnlinePreferenceProcess π₀ K) (s : ℕ) (R : X × A → ℝ) (ω : proc.Ω) :
    condMnlLoss proc s R ω = ∫ z, mnlLoss (mnlVec R z.1 z.2.1) z.2.2 ∂(proc.condLaw s ω) := by
  rfl

/-- Empirical MNL risk of `R` over the first `t` rounds of `proc` at sample path `ω`. -/
noncomputable def procEmpiricalRisk {π₀ : Kernel X A} {K : ℕ}
    (proc : OnlinePreferenceProcess π₀ K) (t : ℕ) (R : X × A → ℝ) (ω : proc.Ω) : ℝ :=
  empiricalRisk t (fun s ↦ proc.xs s ω) (fun s ↦ proc.as s ω) (fun s ↦ proc.ys s ω) R

/-- Conditional-mean empirical risk `L_t(R) = (1/t) ∑_{s < t} E[ℓ_s(R) | H_s]`. -/
noncomputable def procCondRisk {π₀ : Kernel X A} {K : ℕ}
    (proc : OnlinePreferenceProcess π₀ K) (t : ℕ) (R : X × A → ℝ) (ω : proc.Ω) : ℝ :=
  (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, condMnlLoss proc s R ω

/-- Uniform deviation `b_t := sup_{R ∈ F} |L̂_t(R) - L_t(R)|` (`main.tex:1533`). -/
noncomputable def uniformDeviation {π₀ : Kernel X A} {K : ℕ}
    (proc : OnlinePreferenceProcess π₀ K) (F : Set (BoundedReward π₀))
    (t : ℕ) (ω : proc.Ω) : ℝ :=
  sSup ((fun R : BoundedReward π₀ ↦
    |procEmpiricalRisk proc t R ω - procCondRisk proc t R ω|) '' F)

end OnlineProcess

section ConcentrationLemmas

variable {X A : Type*} [MeasurableSpace X] [MetricSpace A] [SeparableSpace A]
  [MeasurableSpace A] [BorelSpace A]

private lemma ae_forall_mem_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {t : ℕ} {P : ℕ → Ω → Prop} (h : ∀ s ∈ Finset.range t, ∀ᵐ ω ∂μ, P s ω) :
    ∀ᵐ ω ∂μ, ∀ s ∈ Finset.range t, P s ω := by
  have hall : ∀ᵐ ω ∂μ, ∀ s : {s // s ∈ Finset.range t}, P s.1 ω :=
    ae_all_iff.mpr fun s ↦ h s.1 s.2
  exact hall.mono fun ω hω s hs ↦ hω ⟨s, hs⟩

omit [SeparableSpace A] [BorelSpace A] in
/-- Measurability of the MNL loss `(x, a, y) ↦ ℓ(v_R(x, a), y)` for any `BoundedReward`. -/
private lemma measurable_mnlLoss_obs {K : ℕ} {π₀ : Kernel X A} (R : BoundedReward π₀) :
    Measurable (fun z : RoundObs X A K ↦ mnlLoss (mnlVec R z.1 z.2.1) z.2.2) := by
  have hvec : Measurable (fun z : RoundObs X A K ↦ mnlVec R z.1 z.2.1) :=
    (measurable_mnlVec R).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have heval : Measurable (fun p : (Fin K → ℝ) × Fin K ↦ mnlLoss p.1 p.2) :=
    measurable_from_prod_countable_left fun k ↦ (continuous_mnlLoss k).measurable
  exact heval.comp (hvec.prodMk (measurable_snd.comp measurable_snd))

/-- Shared geometric-tail summation bound used in Lemmas `lem:eps_substantial_rounds_from_loss_gap`
and `thm:np_bounded_regret`: for any `c > 0` and `N : ℕ`,
`∑' t, min 1 (2 N exp(-c (t + 1))) ≤ ⌈c⁻¹ log(2 N)⌉₊ + (exp c - 1)⁻¹`. -/
theorem tsum_min_one_exp_le {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∑' t : ℕ, min (1 : ℝ) (2 * (N : ℝ) * Real.exp (-c * ((t + 1 : ℕ) : ℝ))) ≤
      (⌈c⁻¹ * Real.log (2 * (N : ℝ))⌉₊ : ℝ) + (Real.exp c - 1)⁻¹ := by
  have hterm_nn : ∀ t : ℕ, 0 ≤ min (1 : ℝ) (2 * (N : ℝ) * Real.exp (-c * ((t + 1 : ℕ) : ℝ))) :=
    fun _ ↦ le_min zero_le_one (by positivity)
  have hexp_lt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have hgeom : Summable (fun r : ℕ ↦ (Real.exp (-c)) ^ (r + 1)) := by
    simpa [pow_succ'] using (summable_geometric_of_lt_one (Real.exp_pos _).le hexp_lt).mul_left
      (Real.exp (-c))
  have hgeom_sum : ∑' r : ℕ, (Real.exp (-c)) ^ (r + 1) = (Real.exp c - 1)⁻¹ := by
    have h1 : ∑' r : ℕ, (Real.exp (-c)) ^ (r + 1) =
        Real.exp (-c) * ∑' r : ℕ, (Real.exp (-c)) ^ r := by
      simp_rw [pow_succ']
      exact tsum_mul_left
    rw [h1, tsum_geometric_of_lt_one (Real.exp_pos _).le hexp_lt]
    have hpos : Real.exp c - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hc).ne'
    have hexp_ne : Real.exp c ≠ 0 := (Real.exp_pos c).ne'
    rw [Real.exp_neg]
    field_simp [hexp_ne, hpos]
  by_cases hN : N = 0
  · subst hN
    simp only [Nat.cast_zero, mul_zero, zero_mul, min_eq_right zero_le_one, tsum_zero]
    have hinv : 0 ≤ (Real.exp c - 1)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr (Real.one_le_exp hc.le))
    positivity
  · have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hN)
    let t₀ : ℕ := ⌈c⁻¹ * Real.log (2 * (N : ℝ))⌉₊
    have ht₀_ge : c⁻¹ * Real.log (2 * (N : ℝ)) ≤ (t₀ : ℝ) := Nat.le_ceil _
    have h2N_le : 2 * (N : ℝ) * Real.exp (-c * (t₀ : ℝ)) ≤ 1 := by
      have hlog : Real.log (2 * (N : ℝ)) ≤ c * (t₀ : ℝ) := by
        have := mul_le_mul_of_nonneg_left ht₀_ge hc.le
        rwa [mul_inv_cancel_left₀ hc.ne'] at this
      have h2N_pos : 0 < 2 * (N : ℝ) := by positivity
      calc 2 * (N : ℝ) * Real.exp (-c * (t₀ : ℝ))
          = Real.exp (Real.log (2 * (N : ℝ))) * Real.exp (-c * (t₀ : ℝ)) := by
            rw [Real.exp_log h2N_pos]
        _ = Real.exp (Real.log (2 * (N : ℝ)) - c * (t₀ : ℝ)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
    have htail_le : ∀ r : ℕ,
        min (1 : ℝ) (2 * (N : ℝ) * Real.exp (-c * ((t₀ + r + 1 : ℕ) : ℝ))) ≤
          (Real.exp (-c)) ^ (r + 1) := by
      intro r
      refine (min_le_right _ _).trans ?_
      have hcast : ((t₀ + r + 1 : ℕ) : ℝ) = (t₀ : ℝ) + ((r + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, mul_add, Real.exp_add, ← mul_assoc, ← Real.exp_nat_mul]
      have hmul_eq : -c * ((r + 1 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) * (-c) := by ring
      rw [← hmul_eq]
      calc 2 * (N : ℝ) * Real.exp (-c * (t₀ : ℝ)) * Real.exp (-c * ((r + 1 : ℕ) : ℝ))
          ≤ 1 * Real.exp (-c * ((r + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right h2N_le (Real.exp_pos _).le
        _ = Real.exp (-c * ((r + 1 : ℕ) : ℝ)) := one_mul _
    have hsummable : Summable (fun t : ℕ ↦
        min (1 : ℝ) (2 * (N : ℝ) * Real.exp (-c * ((t + 1 : ℕ) : ℝ)))) := by
      rw [← summable_nat_add_iff t₀]
      refine Summable.of_nonneg_of_le (fun r ↦ hterm_nn _) (fun r ↦ ?_) hgeom
      simpa [add_assoc, add_comm, add_left_comm] using htail_le r
    rw [← hsummable.sum_add_tsum_nat_add t₀]
    have hhead : ∑ t ∈ Finset.range t₀,
        min (1 : ℝ) (2 * (N : ℝ) * Real.exp (-c * ((t + 1 : ℕ) : ℝ))) ≤ (t₀ : ℝ) := by
      calc ∑ t ∈ Finset.range t₀,
              min (1 : ℝ) (2 * (N : ℝ) * Real.exp (-c * ((t + 1 : ℕ) : ℝ)))
          ≤ ∑ _t ∈ Finset.range t₀, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
        _ = (t₀ : ℝ) := by simp
    have htail : ∑' r : ℕ,
        min (1 : ℝ) (2 * (N : ℝ) * Real.exp (-c * ((r + t₀ + 1 : ℕ) : ℝ))) ≤
          (Real.exp c - 1)⁻¹ := by
      rw [← hgeom_sum]
      refine Summable.tsum_le_tsum (fun r ↦ ?_) ((summable_nat_add_iff t₀).mpr hsummable) hgeom
      simpa [add_assoc, add_comm, add_left_comm] using htail_le r
    linarith

omit [SeparableSpace A] [BorelSpace A] in
/-- Lemma `lem:bt_tail_support` (`main.tex:1524-1625`): uniform deviation tail bound via a finite
`ε`-net `C` of `F` in `‖·‖_{∞, supp(π₀)}`. -/
theorem bt_tail_support {K : ℕ} (hK : 2 ≤ K) {π₀ : Kernel X A}
    (proc : OnlinePreferenceProcess π₀ K)
    {F : Set (BoundedReward π₀)} {B : ℝ} (hB : 0 ≤ B)
    (hF_bdd : ∀ R ∈ F, suppNorm R ≤ B)
    {ε : ℝ} (hε : 0 < ε) {C : Set (BoundedReward π₀)} (hC_sub : C ⊆ F) (hC_fin : C.Finite)
    (hC_cov : ∀ R ∈ F, ∃ R' ∈ C, dist R R' ≤ ε)
    {t : ℕ} (ht : 1 ≤ t) {u : ℝ} (hu : 0 < u) :
    proc.P.real {ω | u + 4 * ε ≤ uniformDeviation proc F t ω} ≤
      2 * (hC_fin.toFinset.card : ℝ) *
        Real.exp (-(t : ℝ) * u ^ 2 / (2 * (Real.log K + 2 * B) ^ 2)) := by
  have : NeZero K := ⟨by omega⟩
  let lmax : ℝ := Real.log K + 2 * B
  have hlmax_pos : 0 < lmax := by
    have hlog : 0 < Real.log K :=
      Real.log_pos (by exact_mod_cast (show 1 < K by omega))
    dsimp [lmax]; linarith
  -- Step 1: For each fixed `R' ∈ C`, apply Azuma–Hoeffding to `Z_s(R')`.
  have hsingle : ∀ R' ∈ C,
      proc.P.real {ω | u ≤ |procEmpiricalRisk proc t R' ω - procCondRisk proc t R' ω|} ≤
        2 * Real.exp (-(t : ℝ) * u ^ 2 / (2 * lmax ^ 2)) := by
    intro R' hR'
    have hR'_bdd : suppNorm R' ≤ B := hF_bdd R' (hC_sub hR')
    let loss : ℕ → proc.Ω → ℝ := fun s ω ↦
      mnlLoss (mnlVec R' (proc.xs s ω) (proc.as s ω)) (proc.ys s ω)
    let condE : ℕ → proc.Ω → ℝ := fun s ↦ proc.P[loss s | proc.ℱ s]
    let Z : ℕ → proc.Ω → ℝ := fun s ω ↦ loss s ω - condE s ω
    have hloss_meas (s : ℕ) : StronglyMeasurable[proc.ℱ (s + 1)] (loss s) :=
      ((measurable_mnlLoss_obs R').comp (proc.adapted_obs s)).stronglyMeasurable
    have hloss_bdd (s : ℕ) : ∀ᵐ ω ∂proc.P, 0 ≤ loss s ω ∧ loss s ω ≤ lmax := by
      filter_upwards [proc.ae_in_support s] with ω hω
      refine ⟨mnlLoss_nonneg _ _, mnlLoss_le_of_osc_le (fun j l ↦ ?_) _⟩
      have hj := (abs_apply_le_suppNorm R' (hω j)).trans hR'_bdd
      have hl := (abs_apply_le_suppNorm R' (hω l)).trans hR'_bdd
      simp only [mnlVec_apply]
      linarith [(abs_le.mp hj).2, (abs_le.mp hl).1]
    have hloss_int (s : ℕ) : Integrable (loss s) proc.P := by
      refine Integrable.of_bound
        ((hloss_meas s).mono (proc.ℱ.le (s + 1))).aestronglyMeasurable lmax ?_
      filter_upwards [hloss_bdd s] with ω ⟨h0, hl⟩
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact hl
    have hcond_bdd (s : ℕ) : ∀ᵐ ω ∂proc.P, 0 ≤ condE s ω ∧ condE s ω ≤ lmax := by
      have h0 : (0 : proc.Ω → ℝ) ≤ᵐ[proc.P] condE s := by
        have hzero : (fun _ : proc.Ω ↦ (0 : ℝ)) =ᵐ[proc.P] proc.P[0 | proc.ℱ s] := by
          rw [condExp_zero]; rfl
        exact hzero.trans_le (condExp_mono (integrable_zero _ _ _) (hloss_int s)
          ((hloss_bdd s).mono fun _ h ↦ h.1))
      have h1 : condE s ≤ᵐ[proc.P] fun _ ↦ lmax := by
        have hconst : proc.P[fun _ : proc.Ω ↦ lmax | proc.ℱ s] = fun _ ↦ lmax :=
          condExp_const (proc.ℱ.le s) lmax
        rw [← hconst]
        exact condExp_mono (hloss_int s) (integrable_const lmax)
          ((hloss_bdd s).mono fun _ h ↦ h.2)
      filter_upwards [h0, h1] with ω ha hb
      exact ⟨ha, hb⟩
    have hZ_meas : ∀ s < t, StronglyMeasurable[proc.ℱ (s + 1)] (Z s) := fun s _ ↦
      (hloss_meas s).sub (stronglyMeasurable_condExp.mono (proc.ℱ.mono (Nat.le_succ s)))
    have hZ_cond : ∀ s < t, proc.P[Z s | proc.ℱ s] =ᵐ[proc.P] 0 := by
      intro s _
      have hsub : proc.P[Z s | proc.ℱ s] =ᵐ[proc.P]
          proc.P[loss s | proc.ℱ s] - proc.P[condE s | proc.ℱ s] :=
        condExp_sub (hloss_int s) integrable_condExp (proc.ℱ s)
      have hidem : proc.P[condE s | proc.ℱ s] =ᵐ[proc.P] condE s :=
        condExp_condExp_of_le le_rfl (proc.ℱ.le s)
      filter_upwards [hsub, hidem] with ω hω hi
      simp only [Z, Pi.sub_apply, Pi.zero_apply] at hω ⊢
      rw [hω, hi, sub_self]
    have hZ_bdd : ∀ s < t, ∀ᵐ ω ∂proc.P, |Z s ω| ≤ lmax := by
      intro s _
      filter_upwards [hloss_bdd s, hcond_bdd s] with ω ⟨h1, h2⟩ ⟨h3, h4⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hazuma := measure_abs_avg_ge_le_of_martingale_diff hlmax_pos ht hZ_meas hZ_cond hZ_bdd
      hu.le
    -- Replace `condE s` with `condMnlLoss proc s R'` a.e. for all `s < t`.
    have hcond_eq : ∀ᵐ ω ∂proc.P,
        ∀ s ∈ Finset.range t, condE s ω = condMnlLoss proc s R' ω := by
      refine ae_forall_mem_range fun s _ ↦ ?_
      refine proc.condExp_eq s _ (measurable_mnlLoss_obs R') ⟨lmax, fun z hz ↦ ?_⟩
      have hnn := mnlLoss_nonneg (mnlVec R' z.1 z.2.1) z.2.2
      rw [abs_of_nonneg hnn]
      refine mnlLoss_le_of_osc_le (fun j l ↦ ?_) _
      have hj := (abs_apply_le_suppNorm R' (hz j)).trans hR'_bdd
      have hl := (abs_apply_le_suppNorm R' (hz l)).trans hR'_bdd
      simp only [mnlVec_apply]
      linarith [(abs_le.mp hj).2, (abs_le.mp hl).1]
    have hset_ae : {ω | u ≤ |procEmpiricalRisk proc t R' ω - procCondRisk proc t R' ω|} =ᵐ[proc.P]
        {ω | u ≤ |(t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, Z s ω|} := by
      filter_upwards [hcond_eq] with ω hω
      have havg : procEmpiricalRisk proc t R' ω - procCondRisk proc t R' ω =
          (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, Z s ω := by
        simp only [procEmpiricalRisk, empiricalRisk_eq_avg, procCondRisk, ← mul_sub,
          ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [← hω s hs]
      change (u ≤ |procEmpiricalRisk proc t R' ω - procCondRisk proc t R' ω|) ↔
        (u ≤ |(t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, Z s ω|)
      rw [havg]
    rw [Measure.real, measure_congr hset_ae]
    exact hazuma
  -- Step 2: Union bound over the finite net `C` and `ε`-net approximation.
  have hsupport_all : ∀ᵐ ω ∂proc.P,
      (∀ s ∈ Finset.range t, ∀ k : Fin K, proc.as s ω k ∈ supportAt π₀ (proc.xs s ω)) ∧
      (∀ s ∈ Finset.range t, ∀ᵐ z ∂(proc.condLaw s ω),
        ∀ k : Fin K, z.2.1 k ∈ supportAt π₀ z.1) := by
    have h1 : ∀ᵐ ω ∂proc.P,
        ∀ s ∈ Finset.range t, ∀ k : Fin K, proc.as s ω k ∈ supportAt π₀ (proc.xs s ω) :=
      ae_forall_mem_range fun s _ ↦ proc.ae_in_support s
    have h2 : ∀ᵐ ω ∂proc.P,
        ∀ s ∈ Finset.range t, ∀ᵐ z ∂(proc.condLaw s ω),
          ∀ k : Fin K, z.2.1 k ∈ supportAt π₀ z.1 :=
      ae_forall_mem_range fun s _ ↦ proc.condLaw_ae_in_support s
    exact h1.and h2
  have hsub_event : {ω | u + 4 * ε ≤ uniformDeviation proc F t ω} ⊆
      {ω | ¬((∀ s ∈ Finset.range t, ∀ k : Fin K, proc.as s ω k ∈ supportAt π₀ (proc.xs s ω)) ∧
        (∀ s ∈ Finset.range t, ∀ᵐ z ∂(proc.condLaw s ω),
          ∀ k : Fin K, z.2.1 k ∈ supportAt π₀ z.1))} ∪
      ⋃ R' ∈ hC_fin.toFinset,
        {ω | u ≤ |procEmpiricalRisk proc t R' ω - procCondRisk proc t R' ω|} := by
    intro ω hω
    change u + 4 * ε ≤ uniformDeviation proc F t ω at hω
    by_cases hgood : (∀ s ∈ Finset.range t, ∀ k : Fin K,
        proc.as s ω k ∈ supportAt π₀ (proc.xs s ω)) ∧
        (∀ s ∈ Finset.range t, ∀ᵐ z ∂(proc.condLaw s ω),
          ∀ k : Fin K, z.2.1 k ∈ supportAt π₀ z.1)
    · right
      by_contra hnone
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnone
      have hnet_lt : ∀ R' ∈ C, |procEmpiricalRisk proc t R' ω - procCondRisk proc t R' ω| < u :=
        fun R' hR' ↦ hnone R' (hC_fin.mem_toFinset.mpr hR')
      have hdev_le : uniformDeviation proc F t ω ≤
          (hC_fin.toFinset.sup' (by
            by_contra hempty
            have hC_empty : C = ∅ := by
              ext x; simp [← hC_fin.mem_toFinset, Finset.not_nonempty_iff_eq_empty.mp hempty]
            have hF_empty : F = ∅ := by
              ext R
              simp only [Set.mem_empty_iff_false, iff_false]
              intro hR
              obtain ⟨R', hR', _⟩ := hC_cov R hR
              rw [hC_empty] at hR'; exact hR'
            simp only [uniformDeviation, hF_empty, Set.image_empty, Real.sSup_empty] at hω
            linarith)
            (fun R' ↦ |procEmpiricalRisk proc t R' ω - procCondRisk proc t R' ω|)) + 4 * ε := by
        by_cases hFne : F.Nonempty
        · have hCne : hC_fin.toFinset.Nonempty := by
            obtain ⟨R, hR⟩ := hFne
            obtain ⟨R', hR', _⟩ := hC_cov R hR
            exact ⟨R', hC_fin.mem_toFinset.mpr hR'⟩
          refine csSup_le (hFne.image _) ?_
          rintro _ ⟨R, hR, rfl⟩
          obtain ⟨R', hR', hdist⟩ := hC_cov R hR
          have hemp_diff : |procEmpiricalRisk proc t R ω - procEmpiricalRisk proc t R' ω| ≤
              2 * ε := by
            simp only [procEmpiricalRisk, empiricalRisk_eq_avg, ← mul_sub, ← Finset.sum_sub_distrib]
            have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
            rw [abs_mul, abs_of_pos (inv_pos.mpr htpos)]
            calc (t : ℝ)⁻¹ * |∑ s ∈ Finset.range t,
                    (mnlLoss (mnlVec R (proc.xs s ω) (proc.as s ω)) (proc.ys s ω) -
                     mnlLoss (mnlVec R' (proc.xs s ω) (proc.as s ω)) (proc.ys s ω))|
                ≤ (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t,
                    |mnlLoss (mnlVec R (proc.xs s ω) (proc.as s ω)) (proc.ys s ω) -
                     mnlLoss (mnlVec R' (proc.xs s ω) (proc.as s ω)) (proc.ys s ω)| :=
                  mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                    (inv_nonneg.mpr htpos.le)
              _ ≤ (t : ℝ)⁻¹ * ∑ _s ∈ Finset.range t, (2 * ε) := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs ↦ ?_)
                    (inv_nonneg.mpr htpos.le)
                  refine (abs_mnlLoss_sub_le _ _ _).trans ?_
                  have hvec : ‖mnlVec R (proc.xs s ω) (proc.as s ω) -
                      mnlVec R' (proc.xs s ω) (proc.as s ω)‖ ≤ ε := by
                    rw [pi_norm_le_iff_of_nonneg hε.le]
                    intro k
                    simpa [Real.norm_eq_abs, mnlVec_apply] using
                      (abs_sub_le_dist R R' (hgood.1 s hs k)).trans hdist
                  linarith
              _ = 2 * ε := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [htpos.ne']
          have hcond_diff : |procCondRisk proc t R ω - procCondRisk proc t R' ω| ≤ 2 * ε := by
            simp only [procCondRisk, ← mul_sub, ← Finset.sum_sub_distrib]
            have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
            rw [abs_mul, abs_of_pos (inv_pos.mpr htpos)]
            calc (t : ℝ)⁻¹ * |∑ s ∈ Finset.range t,
                    (condMnlLoss proc s R ω - condMnlLoss proc s R' ω)|
                ≤ (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t,
                    |condMnlLoss proc s R ω - condMnlLoss proc s R' ω| :=
                  mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                    (inv_nonneg.mpr htpos.le)
              _ ≤ (t : ℝ)⁻¹ * ∑ _s ∈ Finset.range t, (2 * ε) := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs ↦ ?_)
                    (inv_nonneg.mpr htpos.le)
                  have hint (S : BoundedReward π₀) (hS : S ∈ F) :
                      Integrable (fun z : RoundObs X A K ↦ mnlLoss (mnlVec S z.1 z.2.1) z.2.2)
                        (proc.condLaw s ω) := by
                    refine Integrable.of_bound
                      (measurable_mnlLoss_obs S).aestronglyMeasurable lmax ?_
                    filter_upwards [hgood.2 s hs] with z hz
                    have hnn := mnlLoss_nonneg (mnlVec S z.1 z.2.1) z.2.2
                    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
                    refine mnlLoss_le_of_osc_le (fun j l ↦ ?_) _
                    have hj := (abs_apply_le_suppNorm S (hz j)).trans (hF_bdd S hS)
                    have hl := (abs_apply_le_suppNorm S (hz l)).trans (hF_bdd S hS)
                    simp only [mnlVec_apply]
                    linarith [(abs_le.mp hj).2, (abs_le.mp hl).1]
                  rw [condMnlLoss, condMnlLoss, ← integral_sub (hint R hR) (hint R' (hC_sub hR'))]
                  calc |∫ z, (mnlLoss (mnlVec R z.1 z.2.1) z.2.2 -
                          mnlLoss (mnlVec R' z.1 z.2.1) z.2.2) ∂(proc.condLaw s ω)|
                      ≤ ∫ z, |mnlLoss (mnlVec R z.1 z.2.1) z.2.2 -
                          mnlLoss (mnlVec R' z.1 z.2.1) z.2.2| ∂(proc.condLaw s ω) :=
                        abs_integral_le_integral_abs
                    _ ≤ ∫ _z, (2 * ε) ∂(proc.condLaw s ω) := by
                        refine integral_mono_ae
                          ((hint R hR).sub (hint R' (hC_sub hR'))).abs (integrable_const _) ?_
                        filter_upwards [hgood.2 s hs] with z hz
                        refine (abs_mnlLoss_sub_le _ _ _).trans ?_
                        have hvec : ‖mnlVec R z.1 z.2.1 - mnlVec R' z.1 z.2.1‖ ≤ ε := by
                          rw [pi_norm_le_iff_of_nonneg hε.le]
                          intro k
                          simpa [Real.norm_eq_abs, mnlVec_apply] using
                            (abs_sub_le_dist R R' (hz k)).trans hdist
                        linarith
                    _ = 2 * ε := by simp [integral_const]
              _ = 2 * ε := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [htpos.ne']
          have htri : |procEmpiricalRisk proc t R ω - procCondRisk proc t R ω| ≤
              |procEmpiricalRisk proc t R' ω - procCondRisk proc t R' ω| + 4 * ε := by
            have hEq : procEmpiricalRisk proc t R ω - procCondRisk proc t R ω =
                (procEmpiricalRisk proc t R ω - procEmpiricalRisk proc t R' ω) +
                (procEmpiricalRisk proc t R' ω - procCondRisk proc t R' ω) -
                (procCondRisk proc t R ω - procCondRisk proc t R' ω) := by ring
            rw [hEq]
            have h1 : |(procEmpiricalRisk proc t R ω - procEmpiricalRisk proc t R' ω) +
                (procEmpiricalRisk proc t R' ω - procCondRisk proc t R' ω) -
                (procCondRisk proc t R ω - procCondRisk proc t R' ω)| ≤
                |procEmpiricalRisk proc t R ω - procEmpiricalRisk proc t R' ω| +
                |procEmpiricalRisk proc t R' ω - procCondRisk proc t R' ω| +
                |procCondRisk proc t R ω - procCondRisk proc t R' ω| :=
              (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
            linarith
          have hle_sup : |procEmpiricalRisk proc t R' ω - procCondRisk proc t R' ω| ≤
              hC_fin.toFinset.sup' hCne
                (fun R'' ↦ |procEmpiricalRisk proc t R'' ω - procCondRisk proc t R'' ω|) :=
            Finset.le_sup'
              (f := fun R'' : BoundedReward π₀ ↦
                |procEmpiricalRisk proc t R'' ω - procCondRisk proc t R'' ω|)
              (hC_fin.mem_toFinset.mpr hR')
          linarith
        · have hF_empty : F = ∅ := Set.not_nonempty_iff_eq_empty.mp hFne
          simp only [uniformDeviation, hF_empty, Set.image_empty, Real.sSup_empty] at hω
          linarith
      have hsup_lt : ∀ (hCne : hC_fin.toFinset.Nonempty),
          hC_fin.toFinset.sup' hCne
            (fun R' ↦ |procEmpiricalRisk proc t R' ω - procCondRisk proc t R' ω|) < u := by
        intro hCne
        rw [Finset.sup'_lt_iff]
        intro R' hR'
        exact hnet_lt R' (hC_fin.mem_toFinset.mp hR')
      by_cases hCne : hC_fin.toFinset.Nonempty
      · linarith [hsup_lt hCne]
      · have hC_empty : C = ∅ := by
          ext x; simp [← hC_fin.mem_toFinset, Finset.not_nonempty_iff_eq_empty.mp hCne]
        have hF_empty : F = ∅ := by
          ext R
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hR
          obtain ⟨R', hR', _⟩ := hC_cov R hR
          rw [hC_empty] at hR'; exact hR'
        simp only [uniformDeviation, hF_empty, Set.image_empty, Real.sSup_empty] at hω
        linarith
    · exact Or.inl hgood
  have hnull : proc.P.real {ω | ¬((∀ s ∈ Finset.range t, ∀ k : Fin K,
      proc.as s ω k ∈ supportAt π₀ (proc.xs s ω)) ∧
      (∀ s ∈ Finset.range t, ∀ᵐ z ∂(proc.condLaw s ω),
        ∀ k : Fin K, z.2.1 k ∈ supportAt π₀ z.1))} = 0 := by
    rw [Measure.real, ae_iff.mp hsupport_all, ENNReal.toReal_zero]
  calc proc.P.real {ω | u + 4 * ε ≤ uniformDeviation proc F t ω}
      ≤ proc.P.real ({ω | ¬((∀ s ∈ Finset.range t, ∀ k : Fin K,
            proc.as s ω k ∈ supportAt π₀ (proc.xs s ω)) ∧
          (∀ s ∈ Finset.range t, ∀ᵐ z ∂(proc.condLaw s ω),
            ∀ k : Fin K, z.2.1 k ∈ supportAt π₀ z.1))} ∪
          ⋃ R' ∈ hC_fin.toFinset,
            {ω | u ≤ |procEmpiricalRisk proc t R' ω - procCondRisk proc t R' ω|}) :=
        measureReal_mono hsub_event
    _ ≤ proc.P.real {ω | ¬((∀ s ∈ Finset.range t, ∀ k : Fin K,
            proc.as s ω k ∈ supportAt π₀ (proc.xs s ω)) ∧
          (∀ s ∈ Finset.range t, ∀ᵐ z ∂(proc.condLaw s ω),
            ∀ k : Fin K, z.2.1 k ∈ supportAt π₀ z.1))} +
        proc.P.real (⋃ R' ∈ hC_fin.toFinset,
          {ω | u ≤ |procEmpiricalRisk proc t R' ω - procCondRisk proc t R' ω|}) :=
        measureReal_union_le _ _
    _ = proc.P.real (⋃ R' ∈ hC_fin.toFinset,
          {ω | u ≤ |procEmpiricalRisk proc t R' ω - procCondRisk proc t R' ω|}) := by
        rw [hnull, zero_add]
    _ ≤ ∑ R' ∈ hC_fin.toFinset,
          proc.P.real {ω | u ≤ |procEmpiricalRisk proc t R' ω - procCondRisk proc t R' ω|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _R' ∈ hC_fin.toFinset, (2 * Real.exp (-(t : ℝ) * u ^ 2 / (2 * lmax ^ 2))) :=
        Finset.sum_le_sum fun R' hR' ↦ hsingle R' (hC_fin.mem_toFinset.mp hR')
    _ = 2 * (hC_fin.toFinset.card : ℝ) *
          Real.exp (-(t : ℝ) * u ^ 2 / (2 * (Real.log K + 2 * B) ^ 2)) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

omit [SeparableSpace A] [BorelSpace A] in
/-- Lemma `lem:eps_substantial_rounds_from_loss_gap` (`main.tex:1627-1824`): ERM control of
`ε₀`-substantial rounds from a uniform conditional loss gap `γ > 0`:
(i) exponential tail bound `P(G⋆(R̂_t) ≥ ε₀) ≤ 2 N_γ exp(-c_γ t)`,
(ii) almost-sure finiteness of `{t | G⋆(R̂_t) ≥ ε₀}`, and
(iii) expected count bound `E[N_{ε₀}(∞)] ≤ 1 + ⌈c_γ⁻¹ log(2 N_γ)⌉₊ + (exp c_γ - 1)⁻¹`. -/
theorem eps_substantial_rounds_from_loss_gap {K : ℕ} (hK : 2 ≤ K) {d₀ : Measure X}
    {π₀ : Kernel X A}
    (proc : OnlinePreferenceProcess π₀ K)
    {sel : (X × A → ℝ) → X → A}
    {F : Set (BoundedReward π₀)} (hF_compact : IsCompact F)
    {B : ℝ} (hB : 0 ≤ B) (hF_bdd : ∀ R ∈ F, suppNorm R ≤ B)
    {Rstar : BoundedReward π₀} (hRstar : Rstar ∈ F)
    (Rhat : ℕ → proc.Ω → BoundedReward π₀)
    (hERM : ∀ t ≥ 1, ∀ ω : proc.Ω,
      IsERMMinimizer F t (fun s ↦ proc.xs s ω) (fun s ↦ proc.as s ω) (fun s ↦ proc.ys s ω)
        (Rhat t ω))
    {ε₀ γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ s : ℕ, ∀ᵐ ω ∂proc.P, ∀ R ∈ F,
      ε₀ ≤ oneStepRegret d₀ sel Rstar R →
        γ ≤ condMnlLoss proc s R ω - condMnlLoss proc s Rstar ω) :
    let lmax : ℝ := Real.log K + 2 * B
    let Nγ : ℕ := (Metric.coveringNumber ⟨γ / 32, by positivity⟩ F).toNat
    let cγ : ℝ := γ ^ 2 / (128 * lmax ^ 2)
    (∀ t ≥ 1, proc.P.real {ω | ε₀ ≤ oneStepRegret d₀ sel Rstar (Rhat t ω)} ≤
      2 * (Nγ : ℝ) * Real.exp (-cγ * (t : ℝ))) ∧
    (∀ᵐ ω ∂proc.P, {t : ℕ | ε₀ ≤ oneStepRegret d₀ sel Rstar (Rhat t ω)}.Finite) ∧
    (∑' t : ℕ, proc.P.real {ω | ε₀ ≤ oneStepRegret d₀ sel Rstar (Rhat t ω)} ≤
      1 + (⌈cγ⁻¹ * Real.log (2 * (Nγ : ℝ))⌉₊ : ℝ) + (Real.exp cγ - 1)⁻¹) := by
  have : NeZero K := ⟨by omega⟩
  intro lmax Nγ cγ
  have hlmax_pos : 0 < lmax := by
    have hlog : 0 < Real.log K := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
    dsimp [lmax]; linarith
  have hcγ_pos : 0 < cγ := by dsimp [cγ]; positivity
  -- Covering number finiteness from compactness.
  let εnn : ℝ≥0 := ⟨γ / 32, by positivity⟩
  have hεnn_ne : εnn ≠ 0 := by
    intro h0
    have hval : (εnn : ℝ) = 0 := congrArg NNReal.toReal h0
    have hdef : (εnn : ℝ) = γ / 32 := rfl
    linarith
  have hcov_ne_top : Metric.coveringNumber εnn F ≠ ⊤ := by
    obtain ⟨C, hC_sub, hC_fin, hC_cov⟩ :=
      Metric.exists_finite_isCover_of_isCompact hεnn_ne hF_compact
    exact ne_top_of_le_ne_top (Set.Finite.encard_lt_top hC_fin).ne
      (hC_cov.coveringNumber_le_encard hC_sub)
  -- Part (i): exponential tail bound for every `t ≥ 1`.
  have hpart1 : ∀ t ≥ 1, proc.P.real {ω | ε₀ ≤ oneStepRegret d₀ sel Rstar (Rhat t ω)} ≤
      2 * (Nγ : ℝ) * Real.exp (-cγ * (t : ℝ)) := by
    intro t ht
    obtain ⟨C, hC_sub, hC_fin, hC_cov, hC_card⟩ :=
      Metric.exists_set_encard_eq_coveringNumber hcov_ne_top
    have hcard_eq : hC_fin.toFinset.card = Nγ := by
      have h1 : (hC_fin.toFinset.card : ℕ∞) = Metric.coveringNumber εnn F := by
        rw [← hC_card, ← Set.encard_coe_eq_coe_finsetCard]
        simp [Set.Finite.coe_toFinset]
      have h2 := congrArg ENat.toNat h1
      simpa [Nγ] using h2
    have hcov_dist : ∀ R ∈ F, ∃ R' ∈ C, dist R R' ≤ γ / 32 := by
      intro R hR
      have hmem := (Metric.isCover_iff_subset_iUnion_closedBall.mp hC_cov) hR
      simp only [Set.mem_iUnion, Metric.mem_closedBall] at hmem
      obtain ⟨R', hR', hdist⟩ := hmem
      exact ⟨R', hR', hdist⟩
    -- All `s < t` satisfy the loss gap and support membership a.e.
    have hgap_all : ∀ᵐ ω ∂proc.P,
        (∀ s ∈ Finset.range t, ∀ R ∈ F,
          ε₀ ≤ oneStepRegret d₀ sel Rstar R →
            γ ≤ condMnlLoss proc s R ω - condMnlLoss proc s Rstar ω) ∧
        (∀ s ∈ Finset.range t, ∀ k : Fin K, proc.as s ω k ∈ supportAt π₀ (proc.xs s ω)) ∧
        (∀ s ∈ Finset.range t, ∀ᵐ z ∂(proc.condLaw s ω),
          ∀ k : Fin K, z.2.1 k ∈ supportAt π₀ z.1) := by
      have h1 : ∀ᵐ ω ∂proc.P, ∀ s ∈ Finset.range t, ∀ R ∈ F,
          ε₀ ≤ oneStepRegret d₀ sel Rstar R →
            γ ≤ condMnlLoss proc s R ω - condMnlLoss proc s Rstar ω :=
        ae_forall_mem_range fun s _ ↦ hgap s
      have h2 : ∀ᵐ ω ∂proc.P, ∀ s ∈ Finset.range t, ∀ k : Fin K,
          proc.as s ω k ∈ supportAt π₀ (proc.xs s ω) :=
        ae_forall_mem_range fun s _ ↦ proc.ae_in_support s
      have h3 : ∀ᵐ ω ∂proc.P, ∀ s ∈ Finset.range t, ∀ᵐ z ∂(proc.condLaw s ω),
          ∀ k : Fin K, z.2.1 k ∈ supportAt π₀ z.1 :=
        ae_forall_mem_range fun s _ ↦ proc.condLaw_ae_in_support s
      exact h1.and (h2.and h3)
    have hsub : {ω | ε₀ ≤ oneStepRegret d₀ sel Rstar (Rhat t ω)} ⊆
        {ω | ¬((∀ s ∈ Finset.range t, ∀ R ∈ F,
          ε₀ ≤ oneStepRegret d₀ sel Rstar R →
            γ ≤ condMnlLoss proc s R ω - condMnlLoss proc s Rstar ω) ∧
          (∀ s ∈ Finset.range t, ∀ k : Fin K, proc.as s ω k ∈ supportAt π₀ (proc.xs s ω)) ∧
          (∀ s ∈ Finset.range t, ∀ᵐ z ∂(proc.condLaw s ω),
            ∀ k : Fin K, z.2.1 k ∈ supportAt π₀ z.1))} ∪
        {ω | γ / 8 + 4 * (γ / 32) ≤ uniformDeviation proc F t ω} := by
      intro ω hω
      by_cases hg : (∀ s ∈ Finset.range t, ∀ R ∈ F,
          ε₀ ≤ oneStepRegret d₀ sel Rstar R →
            γ ≤ condMnlLoss proc s R ω - condMnlLoss proc s Rstar ω) ∧
          (∀ s ∈ Finset.range t, ∀ k : Fin K, proc.as s ω k ∈ supportAt π₀ (proc.xs s ω)) ∧
          (∀ s ∈ Finset.range t, ∀ᵐ z ∂(proc.condLaw s ω),
            ∀ k : Fin K, z.2.1 k ∈ supportAt π₀ z.1)
      · right
        have hERM_t := (isERMMinimizer_iff _ _ _ _ _ _).mp (hERM t ht ω)
        have hgap_avg : γ ≤ procCondRisk proc t (Rhat t ω) ω - procCondRisk proc t Rstar ω := by
          have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
          simp only [procCondRisk, ← mul_sub, ← Finset.sum_sub_distrib]
          calc γ = (t : ℝ)⁻¹ * ∑ _s ∈ Finset.range t, γ := by
                simp [Finset.sum_const, nsmul_eq_mul]; field_simp [htpos.ne']
            _ ≤ (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t,
                  (condMnlLoss proc s (Rhat t ω) ω - condMnlLoss proc s Rstar ω) :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun s hs ↦ hg.1 s hs (Rhat t ω) hERM_t.1 hω)
                  (inv_nonneg.mpr htpos.le)
        -- Uniform bound on `|L̂_t(R) - L_t(R)|` on good paths gives `BddAbove`.
        have hbdd_dev : BddAbove ((fun R : BoundedReward π₀ ↦
            |procEmpiricalRisk proc t R ω - procCondRisk proc t R ω|) '' F) := by
          refine ⟨lmax, ?_⟩
          rintro _ ⟨R, hR, rfl⟩
          have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
          have hloss_bnd (s : ℕ) (hs : s ∈ Finset.range t) :
              0 ≤ mnlLoss (mnlVec R (proc.xs s ω) (proc.as s ω)) (proc.ys s ω) ∧
              mnlLoss (mnlVec R (proc.xs s ω) (proc.as s ω)) (proc.ys s ω) ≤ lmax := by
            refine ⟨mnlLoss_nonneg _ _, mnlLoss_le_of_osc_le (fun j l ↦ ?_) _⟩
            have hj := (abs_apply_le_suppNorm R (hg.2.1 s hs j)).trans (hF_bdd R hR)
            have hl := (abs_apply_le_suppNorm R (hg.2.1 s hs l)).trans (hF_bdd R hR)
            simp only [mnlVec_apply]
            linarith [(abs_le.mp hj).2, (abs_le.mp hl).1]
          have hemp_0 : 0 ≤ procEmpiricalRisk proc t R ω := by
            rw [procEmpiricalRisk, empiricalRisk_eq_avg]
            exact mul_nonneg (inv_nonneg.mpr htpos.le)
              (Finset.sum_nonneg fun s hs ↦ (hloss_bnd s hs).1)
          have hemp_le : procEmpiricalRisk proc t R ω ≤ lmax := by
            rw [procEmpiricalRisk, empiricalRisk_eq_avg]
            calc (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t,
                    mnlLoss (mnlVec R (proc.xs s ω) (proc.as s ω)) (proc.ys s ω)
                ≤ (t : ℝ)⁻¹ * ∑ _s ∈ Finset.range t, lmax :=
                  mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun s hs ↦ (hloss_bnd s hs).2) (inv_nonneg.mpr htpos.le)
              _ = lmax := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [htpos.ne']
          have hcond_bnd (s : ℕ) (hs : s ∈ Finset.range t) :
              0 ≤ condMnlLoss proc s R ω ∧ condMnlLoss proc s R ω ≤ lmax := by
            have hint : Integrable (fun z : RoundObs X A K ↦ mnlLoss (mnlVec R z.1 z.2.1) z.2.2)
                (proc.condLaw s ω) := by
              refine Integrable.of_bound (measurable_mnlLoss_obs R).aestronglyMeasurable lmax ?_
              filter_upwards [hg.2.2 s hs] with z hz
              have hnn := mnlLoss_nonneg (mnlVec R z.1 z.2.1) z.2.2
              rw [Real.norm_eq_abs, abs_of_nonneg hnn]
              refine mnlLoss_le_of_osc_le (fun j l ↦ ?_) _
              have hj := (abs_apply_le_suppNorm R (hz j)).trans (hF_bdd R hR)
              have hl := (abs_apply_le_suppNorm R (hz l)).trans (hF_bdd R hR)
              simp only [mnlVec_apply]
              linarith [(abs_le.mp hj).2, (abs_le.mp hl).1]
            constructor
            · refine integral_nonneg_of_ae ?_
              filter_upwards [hg.2.2 s hs] with z _
              exact mnlLoss_nonneg _ _
            · calc condMnlLoss proc s R ω
                  ≤ ∫ _z, lmax ∂(proc.condLaw s ω) := by
                    refine integral_mono_ae hint (integrable_const lmax) ?_
                    filter_upwards [hg.2.2 s hs] with z hz
                    refine mnlLoss_le_of_osc_le (fun j l ↦ ?_) _
                    have hj := (abs_apply_le_suppNorm R (hz j)).trans (hF_bdd R hR)
                    have hl := (abs_apply_le_suppNorm R (hz l)).trans (hF_bdd R hR)
                    simp only [mnlVec_apply]
                    linarith [(abs_le.mp hj).2, (abs_le.mp hl).1]
                _ = lmax := by simp [integral_const]
          have hcond_0 : 0 ≤ procCondRisk proc t R ω :=
            mul_nonneg (inv_nonneg.mpr htpos.le)
              (Finset.sum_nonneg fun s hs ↦ (hcond_bnd s hs).1)
          have hcond_le : procCondRisk proc t R ω ≤ lmax := by
            calc procCondRisk proc t R ω
                ≤ (t : ℝ)⁻¹ * ∑ _s ∈ Finset.range t, lmax :=
                  mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun s hs ↦ (hcond_bnd s hs).2) (inv_nonneg.mpr htpos.le)
              _ = lmax := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [htpos.ne']
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        -- Pathwise ERM inequality `L_t(R̂_t) - L_t(R⋆) ≤ 2 b_t`.
        have hpath : procCondRisk proc t (Rhat t ω) ω - procCondRisk proc t Rstar ω ≤
            2 * uniformDeviation proc F t ω := by
          have h1 : |procEmpiricalRisk proc t (Rhat t ω) ω - procCondRisk proc t (Rhat t ω) ω| ≤
              uniformDeviation proc F t ω :=
            le_csSup hbdd_dev ⟨Rhat t ω, hERM_t.1, rfl⟩
          have h2 : |procEmpiricalRisk proc t Rstar ω - procCondRisk proc t Rstar ω| ≤
              uniformDeviation proc F t ω :=
            le_csSup hbdd_dev ⟨Rstar, hRstar, rfl⟩
          have h3 : procEmpiricalRisk proc t (Rhat t ω) ω ≤ procEmpiricalRisk proc t Rstar ω :=
            hERM_t.2 Rstar hRstar
          linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
        change γ / 8 + 4 * (γ / 32) ≤ uniformDeviation proc F t ω
        linarith
      · exact Or.inl hg
    have hnull : proc.P.real {ω | ¬((∀ s ∈ Finset.range t, ∀ R ∈ F,
        ε₀ ≤ oneStepRegret d₀ sel Rstar R →
          γ ≤ condMnlLoss proc s R ω - condMnlLoss proc s Rstar ω) ∧
        (∀ s ∈ Finset.range t, ∀ k : Fin K, proc.as s ω k ∈ supportAt π₀ (proc.xs s ω)) ∧
        (∀ s ∈ Finset.range t, ∀ᵐ z ∂(proc.condLaw s ω),
          ∀ k : Fin K, z.2.1 k ∈ supportAt π₀ z.1))} = 0 := by
      rw [Measure.real, ae_iff.mp hgap_all, ENNReal.toReal_zero]
    have htail := bt_tail_support hK proc hB hF_bdd (by positivity : 0 < γ / 32) hC_sub hC_fin
      hcov_dist ht (by positivity : 0 < γ / 8)
    have hexp_eq : -(t : ℝ) * (γ / 8) ^ 2 / (2 * (Real.log K + 2 * B) ^ 2) = -cγ * (t : ℝ) := by
      dsimp only [cγ]
      change -(t : ℝ) * (γ / 8) ^ 2 / (2 * lmax ^ 2) = -(γ ^ 2 / (128 * lmax ^ 2)) * (t : ℝ)
      field_simp [hlmax_pos.ne']
      ring
    rw [hcard_eq, hexp_eq] at htail
    calc proc.P.real {ω | ε₀ ≤ oneStepRegret d₀ sel Rstar (Rhat t ω)}
        ≤ proc.P.real {ω | ¬((∀ s ∈ Finset.range t, ∀ R ∈ F,
            ε₀ ≤ oneStepRegret d₀ sel Rstar R →
              γ ≤ condMnlLoss proc s R ω - condMnlLoss proc s Rstar ω) ∧
            (∀ s ∈ Finset.range t, ∀ k : Fin K, proc.as s ω k ∈ supportAt π₀ (proc.xs s ω)) ∧
            (∀ s ∈ Finset.range t, ∀ᵐ z ∂(proc.condLaw s ω),
              ∀ k : Fin K, z.2.1 k ∈ supportAt π₀ z.1))} +
          proc.P.real {ω | γ / 8 + 4 * (γ / 32) ≤ uniformDeviation proc F t ω} :=
          (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ ≤ 2 * (Nγ : ℝ) * Real.exp (-cγ * (t : ℝ)) := by linarith
  -- Part (ii): Borel–Cantelli.
  have hsum_tail : Summable (fun t : ℕ ↦
      proc.P.real {ω | ε₀ ≤ oneStepRegret d₀ sel Rstar (Rhat t ω)}) := by
    have hle : ∀ t : ℕ, proc.P.real {ω | ε₀ ≤ oneStepRegret d₀ sel Rstar (Rhat (t + 1) ω)} ≤
        2 * (Nγ : ℝ) * Real.exp (-cγ * ((t + 1 : ℕ) : ℝ)) :=
      fun t ↦ hpart1 (t + 1) (Nat.succ_le_succ (Nat.zero_le t))
    rw [← summable_nat_add_iff 1]
    have hexp_lt : Real.exp (-cγ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hcγ_pos)
    have hgeom : Summable (fun t : ℕ ↦ 2 * (Nγ : ℝ) * (Real.exp (-cγ)) ^ (t + 1)) := by
      simp_rw [pow_succ']
      exact ((summable_geometric_of_lt_one (Real.exp_pos _).le hexp_lt).mul_left _).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg) (fun t ↦ ?_) hgeom
    refine (hle t).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 2; ring
  have hpart2 : ∀ᵐ ω ∂proc.P, {t : ℕ | ε₀ ≤ oneStepRegret d₀ sel Rstar (Rhat t ω)}.Finite := by
    refine MeasureTheory.ae_finite_setOfPred_mem
      (s := fun t : ℕ ↦ {ω : proc.Ω | ε₀ ≤ oneStepRegret d₀ sel Rstar (Rhat t ω)}) ?_
    have hne_top : (∑' t : ℕ, ENNReal.ofReal
        (proc.P.real {ω | ε₀ ≤ oneStepRegret d₀ sel Rstar (Rhat t ω)})) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (f := fun t : ℕ ↦ proc.P.real {ω | ε₀ ≤ oneStepRegret d₀ sel Rstar (Rhat t ω)})
        (fun _ ↦ ENNReal.toReal_nonneg) hsum_tail]
      exact ENNReal.ofReal_ne_top
    convert hne_top using 1
    refine tsum_congr fun t ↦ ?_
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  -- Part (iii): expected count bound.
  have hpart3 : ∑' t : ℕ, proc.P.real {ω | ε₀ ≤ oneStepRegret d₀ sel Rstar (Rhat t ω)} ≤
      1 + (⌈cγ⁻¹ * Real.log (2 * (Nγ : ℝ))⌉₊ : ℝ) + (Real.exp cγ - 1)⁻¹ := by
    rw [← hsum_tail.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    have h0 : proc.P.real {ω | ε₀ ≤ oneStepRegret d₀ sel Rstar (Rhat 0 ω)} ≤ 1 :=
      measureReal_le_one
    have htail : ∑' t : ℕ, proc.P.real {ω | ε₀ ≤ oneStepRegret d₀ sel Rstar (Rhat (t + 1) ω)} ≤
        ∑' t : ℕ, min (1 : ℝ) (2 * (Nγ : ℝ) * Real.exp (-cγ * ((t + 1 : ℕ) : ℝ))) := by
      have hsumm_min : Summable (fun t : ℕ ↦
          min (1 : ℝ) (2 * (Nγ : ℝ) * Real.exp (-cγ * ((t + 1 : ℕ) : ℝ)))) := by
        have hexp_lt : Real.exp (-cγ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hcγ_pos)
        have hgeom : Summable (fun t : ℕ ↦ 2 * (Nγ : ℝ) * (Real.exp (-cγ)) ^ (t + 1)) := by
          simp_rw [pow_succ']
          exact ((summable_geometric_of_lt_one (Real.exp_pos _).le hexp_lt).mul_left _).mul_left _
        refine Summable.of_nonneg_of_le (fun _ ↦ le_min zero_le_one (by positivity))
          (fun t ↦ ?_) hgeom
        refine (min_le_right _ _).trans_eq ?_
        rw [← Real.exp_nat_mul]; congr 2; ring
      refine Summable.tsum_le_tsum (fun t ↦ ?_)
        ((summable_nat_add_iff 1).mpr hsum_tail) hsumm_min
      exact le_min measureReal_le_one (hpart1 (t + 1) (Nat.succ_le_succ (Nat.zero_le t)))
    linarith [tsum_min_one_exp_le hcγ_pos Nγ]
  exact ⟨hpart1, hpart2, hpart3⟩

end ConcentrationLemmas

end Papers.arxiv_2604_17207
