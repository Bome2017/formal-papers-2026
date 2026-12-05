module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Han Huang, Argyrios Gerogiannis,
   Subhonmesh Bose, Venugopal V. Veeravalli, "Learning Where to Look: UCB-Driven Controlled
   Sensing for Quickest Change Detection", arXiv:2603.28563 (v1),
   https://arxiv.org/abs/2603.28563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Process.HittingTime
public import Papers.arxiv_2603_28563.BanditRegret
public import Papers.arxiv_2603_28563.LevelCrossing
public import Papers.arxiv_2603_28563.ProblemFormulation
public import Papers.arxiv_2603_28563.SampleSpace
public import Papers.arxiv_2603_28563.UCBPolicy

import PaperLib.Probability.CoveringHittingTimes.MeanHitting
import PaperLib.Statistics.Sequential.Ville
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Density
import TauCeti.Probability.Independence.InfinitePi

/-!
# Per-Action UCB-CuSum Procedure, False-Alarm Martingale, and Change-Point Reduction

Formalizes the Per-Action UCB-CuSum ($\mathrm{PA\text{-}UCB\text{-}CuSum}$) procedure, its
per-action Shiryaev–Roberts sum martingale false-alarm bound, and the post-change restart
reduction (Lemma 3) from Section 3.2 and Appendix B of *Learning Where to Look: UCB-Driven
Controlled Sensing for Quickest Change Detection* (`arXiv:2603.28563v1`).

## Main declarations

* `Papers.arxiv_2603_28563.paCuSumStat`, `Papers.arxiv_2603_28563.paCuSumMaxStat`,
  `Papers.arxiv_2603_28563.paCuSumStoppingTime`, `Papers.arxiv_2603_28563.paUcbCuSumPolicy`:
  per-action CuSum statistics, maximum stopping statistic, alarm stopping time, and periodically
  restarted UCB control policy.
* `Papers.arxiv_2603_28563.armSRStat`, `Papers.arxiv_2603_28563.sumArmSRStat`,
  `Papers.arxiv_2603_28563.martingale_sumArmSRStat_sub_nat`,
  `Papers.arxiv_2603_28563.ofReal_exp_le_mtfa_paCuSumStoppingTime`,
  `Papers.arxiv_2603_28563.ofReal_le_mtfa_paCuSumStoppingTime_log`: per-action Shiryaev–Roberts
  sum martingale and pre-change $\mathrm{MTFA}$ lower bound.
* `Papers.arxiv_2603_28563.paCuSumFrom`, `Papers.arxiv_2603_28563.paCuSumFromStoppingTime`,
  `Papers.arxiv_2603_28563.lemma3_condExp_delay_le`,
  `Papers.arxiv_2603_28563.wadd_paCuSum_le_add_delay_zero`: restarted per-action CuSum statistic
  and reduction of conditional detection delay to the immediate-change expectation.

## Source correspondence

From `arxiv.tex` (`arXiv:2603.28563v1`):

* Section 3.2, Equations `(17)`–`(18)` and Algorithm 2:
  `paCuSumStat`, `paCuSumMaxStat`, `paCuSumStoppingTime`, `paUcbCuSumPolicy`.
* Appendix B, Equations `(27)`–`(30)`: `armSRStat`, `sumArmSRStat`,
  `martingale_sumArmSRStat_sub_nat`, `ofReal_exp_le_mtfa_paCuSumStoppingTime`,
  `ofReal_le_mtfa_paCuSumStoppingTime_log`.
* Appendix B, Equations `(31)`–`(33)`: `paCuSumFrom`,
  `paCuSumFromStoppingTime`, `lemma3_condExp_delay_le`, `wadd_paCuSum_le_add_delay_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2603_28563

private lemma natCast_eq_some : ∀ m : ℕ, (m : WithTop ℕ) = WithTop.some m
  | 0 => rfl
  | m + 1 => by rw [Nat.cast_succ, natCast_eq_some m]; rfl

private lemma ucbTrajectory_congr {K : ℕ} [NeZero K] {Ω₁ Ω₂ : Type*} (v : ℝ) (W : ℕ)
    {R₁ : Fin K → ℕ → Ω₁ → ℝ} {R₂ : Fin K → ℕ → Ω₂ → ℝ} {ω₁ : Ω₁} {ω₂ : Ω₂}
    (hR : ∀ a i, R₁ a i ω₁ = R₂ a i ω₂) (m₀ t : ℕ) :
    ucbTrajectory v W R₁ m₀ t ω₁ = ucbTrajectory v W R₂ m₀ t ω₂ := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rw [ucbTrajectory_def, ucbTrajectory_def]
    congr 1; refine List.map_congr_left fun k _ ↦ ?_; rw [ih k k.2, hR]

/-- Congruence of `restartedUCB` along two reward sequences agreeing on a sample path. -/
theorem restartedUCB_congr {K : ℕ} [NeZero K] {Ω₁ Ω₂ : Type*} (v : ℝ) (W : ℕ)
    {R₁ : Fin K → ℕ → Ω₁ → ℝ} {R₂ : Fin K → ℕ → Ω₂ → ℝ} {ω₁ : Ω₁} {ω₂ : Ω₂}
    (hR : ∀ a i, R₁ a i ω₁ = R₂ a i ω₂) (m : ℕ) :
    restartedUCB v W R₁ m ω₁ = restartedUCB v W R₂ m ω₂ :=
  ucbTrajectory_congr v W hR _ _

private lemma stronglyMeasurable_ite_action {α : Type*} [MeasurableSpace α] {K : ℕ}
    (A : ControlPolicy α K) (n : ℕ) (a : Fin K) {f g : SampleSpace α K → ℝ}
    (hf : StronglyMeasurable[A.filtration (n + 1)] f)
    (hg : StronglyMeasurable[A.filtration (n + 1)] g) :
    StronglyMeasurable[A.filtration (n + 1)]
      (fun ω ↦ if A.action n ω = a then f ω else g ω) := by
  let E : Set (SampleSpace α K) := {ω | A.action n ω = a}
  have hE : MeasurableSet[A.filtration (n + 1)] E :=
    A.filtration.mono (Nat.le_succ n) _
      (A.measurable_action_filtration n (measurableSet_singleton a))
  have heq : (fun ω ↦ if A.action n ω = a then f ω else g ω) =
      fun ω ↦ E.indicator f ω + Eᶜ.indicator g ω := by
    ext ω; by_cases hω : A.action n ω = a <;> simp [E, hω]
  rw [heq]; exact (hf.indicator hE).add (hg.indicator hE.compl)

/-- Strong measurability of a finite sum of `m`-strongly measurable functions on
`SampleSpace α K`. -/
theorem stronglyMeasurable_sum_fin {α ι : Type*} {K : ℕ}
    {m : MeasurableSpace (SampleSpace α K)} (s : Finset ι)
    (f : ι → SampleSpace α K → ℝ) (hf : ∀ a ∈ s, StronglyMeasurable[m] (f a)) :
    StronglyMeasurable[m] (fun ω ↦ ∑ a ∈ s, f a ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using stronglyMeasurable_const
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ b ∈ insert a s, f b ω) = fun ω ↦ f a ω + ∑ b ∈ s, f b ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-! ### Per-Action CuSum Statistic, Stopping Time, and PA-UCB-CuSum Policy -/

section PAUCBCuSumDefs

variable {α : Type*} [MeasurableSpace α] {K : ℕ}

/-- Per-action CuSum statistic $C_{a, n}^A$ for arm `a` at step `n` under control policy `A`. -/
noncomputable def paCuSumStat (M : BanditQCDModel α K) (A : ControlPolicy α K) :
    ℕ → Fin K → SampleSpace α K → ℝ
  | 0, _, _ => 0
  | n + 1, a, ω =>
      if A.action n ω = a then max (paCuSumStat M A n a ω) 0 + M.llr a (ω (n, a))
      else paCuSumStat M A n a ω

/-- Definitional equation for `paCuSumStat`. -/
theorem paCuSumStat_def (M : BanditQCDModel α K) (A : ControlPolicy α K) (n : ℕ) (a : Fin K)
    (ω : SampleSpace α K) :
    paCuSumStat M A n a ω = match n with
      | 0 => 0
      | k + 1 => if A.action k ω = a
                 then max (paCuSumStat M A k a ω) 0 + M.llr a (ω (k, a))
                 else paCuSumStat M A k a ω := by cases n <;> rfl

@[simp] theorem paCuSumStat_zero (M : BanditQCDModel α K) (A : ControlPolicy α K) (a : Fin K)
    (ω : SampleSpace α K) : paCuSumStat M A 0 a ω = 0 := rfl

@[simp]
theorem paCuSumStat_succ (M : BanditQCDModel α K) (A : ControlPolicy α K) (n : ℕ) (a : Fin K)
    (ω : SampleSpace α K) :
    paCuSumStat M A (n + 1) a ω =
      if A.action n ω = a then max (paCuSumStat M A n a ω) 0 + M.llr a (ω (n, a))
      else paCuSumStat M A n a ω := rfl

/-- If arm `a` is never pulled in `[0, n)`, its per-action CuSum statistic remains `0`. -/
theorem paCuSumStat_eq_zero_of_pullCount_eq_zero (M : BanditQCDModel α K) (A : ControlPolicy α K)
    {n : ℕ} {a : Fin K} {ω : SampleSpace α K}
    (hcnt : pullCount (fun i ↦ A.action i ω) 0 n a = 0) : paCuSumStat M A n a ω = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pullCount_succ_of_le _ (Nat.zero_le n)] at hcnt
    rw [paCuSumStat_succ]; split_ifs with ha
    · simp [ha] at hcnt
    · exact ih (by simpa [ha] using hcnt)

/-- Strong measurability of `paCuSumStat M A n a` with respect to `A.filtration n`. -/
theorem stronglyMeasurable_paCuSumStat (M : BanditQCDModel α K) (A : ControlPolicy α K) (n : ℕ)
    (a : Fin K) : StronglyMeasurable[A.filtration n] (paCuSumStat M A n a) := by
  induction n with
  | zero => exact stronglyMeasurable_const
  | succ n ih =>
    have ih' : StronglyMeasurable[A.filtration (n + 1)] (paCuSumStat M A n a) :=
      ih.mono (A.filtration.mono (Nat.le_succ n))
    have hpos : StronglyMeasurable[A.filtration (n + 1)]
        (fun ω ↦ max (paCuSumStat M A n a ω) 0) :=
      @StronglyMeasurable.sup _ _ _ _ (A.filtration (n + 1)) _ _ _ ih' stronglyMeasurable_const
    have hllr : StronglyMeasurable[A.filtration (n + 1)]
        (fun ω : SampleSpace α K ↦ M.llr a (ω (n, A.action n ω))) :=
      ((M.measurable_llr a).comp (A.measurable_obs_action n)).stronglyMeasurable
    have heq : paCuSumStat M A (n + 1) a = fun ω ↦ if A.action n ω = a then
        max (paCuSumStat M A n a ω) 0 + M.llr a (ω (n, A.action n ω))
      else paCuSumStat M A n a ω := by
      ext ω; rw [paCuSumStat_succ]; split_ifs with h <;> simp [h]
    rw [heq]; exact stronglyMeasurable_ite_action A n a (hpos.add hllr) ih'

/-- Maximum per-action CuSum statistic $\max_{a \in [K]} C_{a, n}^A$ at step `n`. -/
noncomputable def paCuSumMaxStat (M : BanditQCDModel α K) [NeZero K] (A : ControlPolicy α K)
    (n : ℕ) (ω : SampleSpace α K) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a ↦ paCuSumStat M A n a ω)

/-- Definitional equation for `paCuSumMaxStat`. -/
theorem paCuSumMaxStat_def (M : BanditQCDModel α K) [NeZero K] (A : ControlPolicy α K)
    (n : ℕ) (ω : SampleSpace α K) :
    paCuSumMaxStat M A n ω =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ paCuSumStat M A n a ω) := rfl

@[simp] theorem paCuSumMaxStat_zero (M : BanditQCDModel α K) [NeZero K] (A : ControlPolicy α K)
    (ω : SampleSpace α K) : paCuSumMaxStat M A 0 ω = 0 := by simp [paCuSumMaxStat]

/-- Strong measurability of `paCuSumMaxStat M A n` with respect to `A.filtration n`. -/
theorem stronglyMeasurable_paCuSumMaxStat (M : BanditQCDModel α K) [NeZero K]
    (A : ControlPolicy α K) (n : ℕ) :
    StronglyMeasurable[A.filtration n] (paCuSumMaxStat M A n) := by
  refine Measurable.stronglyMeasurable (measurable_of_Iic fun c ↦ ?_)
  have heq : paCuSumMaxStat M A n ⁻¹' Set.Iic c =
      ⋂ a : Fin K, {ω : SampleSpace α K | paCuSumStat M A n a ω ≤ c} := by
    ext ω; simp [paCuSumMaxStat, Finset.sup'_le_iff]
  rw [heq]; exact MeasurableSet.iInter fun a ↦
    (stronglyMeasurable_paCuSumStat M A n a).measurable measurableSet_Iic

/-- Strong adaptedness of `paCuSumMaxStat M A` with respect to `A.filtration`. -/
theorem stronglyAdapted_paCuSumMaxStat (M : BanditQCDModel α K) [NeZero K]
    (A : ControlPolicy α K) : StronglyAdapted A.filtration (paCuSumMaxStat M A) :=
  fun n ↦ stronglyMeasurable_paCuSumMaxStat M A n

/-- Per-action CuSum threshold stopping time
$\tilde{T}_b^A = \inf \{n \ge 1 : \max_{a \in [K]} C_{a, n}^A \ge b\}$. -/
noncomputable def paCuSumStoppingTime (M : BanditQCDModel α K) [NeZero K] (A : ControlPolicy α K)
    (b : ℝ) : SampleSpace α K → WithTop ℕ :=
  hittingAfter (paCuSumMaxStat M A) (Set.Ici b) 1

/-- Definitional equation for `paCuSumStoppingTime`. -/
theorem paCuSumStoppingTime_def (M : BanditQCDModel α K) [NeZero K] (A : ControlPolicy α K)
    (b : ℝ) : paCuSumStoppingTime M A b = hittingAfter (paCuSumMaxStat M A) (Set.Ici b) 1 := rfl

/-- `paCuSumStoppingTime M A b` is an `A.filtration`-stopping time. -/
theorem isStoppingTime_paCuSumStoppingTime (M : BanditQCDModel α K) [NeZero K]
    (A : ControlPolicy α K) (b : ℝ) : IsStoppingTime A.filtration (paCuSumStoppingTime M A b) :=
  (stronglyAdapted_paCuSumMaxStat M A).adapted.isStoppingTime_hittingAfter measurableSet_Ici

/-- `paCuSumStoppingTime M A b ω` is always at least `1`. -/
theorem one_le_paCuSumStoppingTime (M : BanditQCDModel α K) [NeZero K] (A : ControlPolicy α K)
    (b : ℝ) (ω : SampleSpace α K) : (1 : WithTop ℕ) ≤ paCuSumStoppingTime M A b ω := by
  change ((1 : ℕ) : WithTop ℕ) ≤ hittingAfter (paCuSumMaxStat M A) (Set.Ici b) 1 ω
  exact le_hittingAfter ω

/-- Characterization of `paCuSumStoppingTime M A b ω ≤ n`. -/
theorem paCuSumStoppingTime_le_iff (M : BanditQCDModel α K) [NeZero K] (A : ControlPolicy α K)
    {b : ℝ} {n : ℕ} {ω : SampleSpace α K} :
    paCuSumStoppingTime M A b ω ≤ (n : WithTop ℕ) ↔
      ∃ k, 1 ≤ k ∧ k ≤ n ∧ b ≤ paCuSumMaxStat M A k ω := by
  rw [paCuSumStoppingTime_def, natCast_eq_some n, hittingAfter_le_iff]
  simp only [mem_Icc, mem_Ici, and_assoc]

private lemma restartedUCB_eq_ucbWindowAction_self [NeZero K] {Ω : Type*} (v : ℝ) (W : ℕ)
    (R : Fin K → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    restartedUCB v W R n ω = ucbWindowAction v W (fun i ↦ restartedUCB v W R i ω)
      (fun i ↦ R (restartedUCB v W R i ω) i ω) ((n / W) * W) (n % W) := by
  let m₀ := (n / W) * W; let t := n % W
  rw [restartedUCB_def, ucbTrajectory_eq_ucbWindowAction, ucbWindowAction_def, ucbWindowAction_def]
  congr 1; simp only [windowHist_def]
  refine List.map_congr_left fun k hk ↦ ?_
  have hkt : k < t := List.mem_range.mp hk
  have hsub : m₀ + k - m₀ = k := Nat.add_sub_cancel_left m₀ k
  have hact : ucbTrajectory v W R m₀ k ω = restartedUCB v W R (m₀ + k) ω := by
    by_cases hW : W = 0
    · subst hW; rw [restartedUCB_def]; dsimp only [m₀]; simp
    · exact (restartedUCB_mul_add v (Nat.pos_of_ne_zero hW) R (n / W)
        (hkt.trans (Nat.mod_lt n (Nat.pos_of_ne_zero hW))) ω).symm
  rw [hsub, hact]

/-- Periodically restarted UCB control policy $A_{\mathrm{UCB}}$ driven by per-arm log-likelihood
ratio rewards. -/
noncomputable def paUcbCuSumPolicy (M : BanditQCDModel α K) [NeZero K] (v : ℝ) (W : ℕ) :
    ControlPolicy α K where
  action := restartedUCB v W (fun a n ω ↦ M.llr a (ω (n, a)))
  adapted n := by
    let R : Fin K → ℕ → SampleSpace α K → ℝ := fun a k ω ↦ M.llr a (ω (k, a))
    let act : ℕ → SampleSpace α K → Fin K := restartedUCB v W R
    let ℱ := obsFiltrationAux act
    induction n using Nat.strongRecOn with
    | ind n ih =>
      change Measurable[ℱ n] (act n)
      have heq : act n = fun ω ↦ ucbWindowAction v W (fun i ↦ act i ω)
          (fun i ↦ R (act i ω) i ω) ((n / W) * W) (n % W) :=
        funext (restartedUCB_eq_ucbWindowAction_self v W R n)
      rw [heq]; refine measurable_ucbWindowAction v W ((n / W) * W) (n % W) fun k hk ↦ ?_
      have hdiv : (n / W) * W + n % W = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n W
      have hlt : (n / W) * W + k < n := by omega
      have hact_k : Measurable[ℱ ((n / W) * W + k)] (act ((n / W) * W + k)) := ih _ hlt
      have hobs_k : Measurable[ℱ ((n / W) * W + k + 1)]
          (fun ω : SampleSpace α K ↦ ω ((n / W) * W + k, act ((n / W) * W + k) ω)) :=
        Measurable.of_comap_le le_sup_right
      have hpair_k : Measurable[ℱ ((n / W) * W + k + 1)]
          (fun ω : SampleSpace α K ↦
            (act ((n / W) * W + k) ω, ω ((n / W) * W + k, act ((n / W) * W + k) ω))) :=
        (hact_k.mono (obsFiltrationAux_mono act (Nat.le_succ _)) le_rfl).prodMk hobs_k
      exact ⟨hact_k.mono (obsFiltrationAux_mono act hlt.le) le_rfl,
        (M.measurable_uncurry_llr.comp hpair_k).mono
          (obsFiltrationAux_mono act (Nat.succ_le_of_lt hlt)) le_rfl⟩

/-- Definitional equation for `paUcbCuSumPolicy`. -/
theorem paUcbCuSumPolicy_def (M : BanditQCDModel α K) [NeZero K] (v : ℝ) (W : ℕ) :
    (paUcbCuSumPolicy M v W).action = restartedUCB v W (fun a n ω ↦ M.llr a (ω (n, a))) := rfl

@[simp] theorem paUcbCuSumPolicy_action (M : BanditQCDModel α K) [NeZero K] (v : ℝ) (W : ℕ) (n : ℕ)
    (ω : SampleSpace α K) :
    (paUcbCuSumPolicy M v W).action n ω =
      restartedUCB v W (fun a k ω' ↦ M.llr a (ω' (k, a))) n ω := rfl

end PAUCBCuSumDefs

/-! ### Per-Action Shiryaev–Roberts Sum Martingale and MTFA Bound -/

section ShiryaevRobertsMTFA

variable {α : Type*} [MeasurableSpace α] {K : ℕ}

/-- Per-action Shiryaev–Roberts statistic $S_{a, n}^A$ for arm `a` at step `n`. -/
noncomputable def armSRStat (M : BanditQCDModel α K) (A : ControlPolicy α K) :
    ℕ → Fin K → SampleSpace α K → ℝ
  | 0, _, _ => 0
  | n + 1, a, ω =>
      if A.action n ω = a then (armSRStat M A n a ω + 1) * Real.exp (M.llr a (ω (n, a)))
      else armSRStat M A n a ω

/-- Definitional equation for `armSRStat`. -/
theorem armSRStat_def (M : BanditQCDModel α K) (A : ControlPolicy α K) (n : ℕ) (a : Fin K)
    (ω : SampleSpace α K) :
    armSRStat M A n a ω = match n with
      | 0 => 0
      | k + 1 => if A.action k ω = a
                 then (armSRStat M A k a ω + 1) * Real.exp (M.llr a (ω (k, a)))
                 else armSRStat M A k a ω := by cases n <;> rfl

@[simp] theorem armSRStat_zero (M : BanditQCDModel α K) (A : ControlPolicy α K) (a : Fin K)
    (ω : SampleSpace α K) : armSRStat M A 0 a ω = 0 := rfl

@[simp] theorem armSRStat_succ (M : BanditQCDModel α K) (A : ControlPolicy α K) (n : ℕ) (a : Fin K)
    (ω : SampleSpace α K) :
    armSRStat M A (n + 1) a ω =
      if A.action n ω = a then (armSRStat M A n a ω + 1) * Real.exp (M.llr a (ω (n, a)))
      else armSRStat M A n a ω := rfl

/-- Nonnegativity of `armSRStat M A n a ω`. -/
theorem armSRStat_nonneg (M : BanditQCDModel α K) (A : ControlPolicy α K) (n : ℕ) (a : Fin K)
    (ω : SampleSpace α K) : 0 ≤ armSRStat M A n a ω := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [armSRStat_succ]; split_ifs
                 · exact mul_nonneg (by linarith) (Real.exp_nonneg _)
                 · exact ih

/-- Strong measurability of `armSRStat M A n a` with respect to `A.filtration n`. -/
theorem stronglyMeasurable_armSRStat (M : BanditQCDModel α K) (A : ControlPolicy α K) (n : ℕ)
    (a : Fin K) : StronglyMeasurable[A.filtration n] (armSRStat M A n a) := by
  induction n with
  | zero => exact stronglyMeasurable_const
  | succ n ih =>
    have ih' : StronglyMeasurable[A.filtration (n + 1)] (armSRStat M A n a) :=
      ih.mono (A.filtration.mono (Nat.le_succ n))
    have hexp : StronglyMeasurable[A.filtration (n + 1)]
        (fun ω : SampleSpace α K ↦ Real.exp (M.llr a (ω (n, A.action n ω)))) :=
      ((M.measurable_llr a).exp.comp (A.measurable_obs_action n)).stronglyMeasurable
    have heq : armSRStat M A (n + 1) a = fun ω ↦ if A.action n ω = a then
        (armSRStat M A n a ω + 1) * Real.exp (M.llr a (ω (n, A.action n ω)))
      else armSRStat M A n a ω := by
      ext ω; rw [armSRStat_succ]; split_ifs with h <;> simp [h]
    rw [heq]
    exact stronglyMeasurable_ite_action A n a ((ih'.add stronglyMeasurable_const).mul hexp) ih'

/-- Exponential comparison $\exp(C_{a, n}^A) \le S_{a, n}^A$ whenever arm `a` has been selected
at least once before step `n`. -/
theorem exp_paCuSumStat_le_armSRStat (M : BanditQCDModel α K) (A : ControlPolicy α K) {n : ℕ}
    {a : Fin K} {ω : SampleSpace α K} (hcnt : 1 ≤ pullCount (fun i ↦ A.action i ω) 0 n a) :
    Real.exp (paCuSumStat M A n a ω) ≤ armSRStat M A n a ω := by
  induction n with
  | zero => rw [pullCount_self] at hcnt; omega
  | succ n ih =>
    rw [pullCount_succ_of_le _ (Nat.zero_le n)] at hcnt
    rw [paCuSumStat_succ, armSRStat_succ]; split_ifs with ha
    · rw [Real.exp_add]; refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      have hsr_nn : 0 ≤ armSRStat M A n a ω := armSRStat_nonneg M A n a ω
      by_cases h0 : pullCount (fun i ↦ A.action i ω) 0 n a = 0
      · rw [paCuSumStat_eq_zero_of_pullCount_eq_zero M A h0]; simp [hsr_nn]
      · have hih := ih (Nat.one_le_iff_ne_zero.mpr h0)
        rcases le_total 0 (paCuSumStat M A n a ω) with hpos | hneg
        · rw [max_eq_left hpos]; linarith
        · rw [max_eq_right hneg, Real.exp_zero]; linarith
    · exact ih (by simpa [ha] using hcnt)

/-- Sum of per-action Shiryaev–Roberts statistics $S_n = \sum_{a \in [K]} S_{a, n}^A$. -/
noncomputable def sumArmSRStat (M : BanditQCDModel α K) (A : ControlPolicy α K) (n : ℕ)
    (ω : SampleSpace α K) : ℝ := ∑ a : Fin K, armSRStat M A n a ω

/-- Definitional equation for `sumArmSRStat`. -/
theorem sumArmSRStat_def (M : BanditQCDModel α K) (A : ControlPolicy α K) (n : ℕ)
    (ω : SampleSpace α K) : sumArmSRStat M A n ω = ∑ a : Fin K, armSRStat M A n a ω := rfl

@[simp] theorem sumArmSRStat_zero (M : BanditQCDModel α K) (A : ControlPolicy α K)
    (ω : SampleSpace α K) : sumArmSRStat M A 0 ω = 0 := by simp [sumArmSRStat]

/-- One-step expansion for `sumArmSRStat`. -/
theorem sumArmSRStat_succ (M : BanditQCDModel α K) (A : ControlPolicy α K) (n : ℕ)
    (ω : SampleSpace α K) :
    sumArmSRStat M A (n + 1) ω = sumArmSRStat M A n ω + ∑ a : Fin K,
      if A.action n ω = a then
        (armSRStat M A n a ω + 1) * Real.exp (M.llr a (ω (n, a))) - armSRStat M A n a ω else 0 := by
  simp only [sumArmSRStat_def, armSRStat_succ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; split_ifs <;> ring

/-- Nonnegativity of `sumArmSRStat M A n ω`. -/
theorem sumArmSRStat_nonneg (M : BanditQCDModel α K) (A : ControlPolicy α K) (n : ℕ)
    (ω : SampleSpace α K) : 0 ≤ sumArmSRStat M A n ω :=
  Finset.sum_nonneg fun a _ ↦ armSRStat_nonneg M A n a ω

/-- Strong measurability of `sumArmSRStat M A n` with respect to `A.filtration n`. -/
theorem stronglyMeasurable_sumArmSRStat (M : BanditQCDModel α K) (A : ControlPolicy α K) (n : ℕ) :
    StronglyMeasurable[A.filtration n] (sumArmSRStat M A n) :=
  stronglyMeasurable_sum_fin Finset.univ (armSRStat M A n) fun a _ ↦
    stronglyMeasurable_armSRStat M A n a

private lemma integrable_exp_llr_coord_preLaw (M : BanditQCDModel α K) (n : ℕ) (a : Fin K) :
    Integrable (fun ω : SampleSpace α K ↦ Real.exp (M.llr a (ω (n, a)))) M.preLaw ∧
      ∫ ω : SampleSpace α K, Real.exp (M.llr a (ω (n, a))) ∂M.preLaw = 1 := by
  have hint_arm : Integrable (fun x : α ↦ Real.exp (M.llr a x)) (M.preMeasure a) := by
    by_contra h; have h0 := integral_undef h
    rw [M.integral_exp_llr_preMeasure a] at h0; exact one_ne_zero h0
  have heval : Measurable (fun ω : SampleSpace α K ↦ ω (n, a)) := measurable_pi_apply (n, a)
  have hcomp : AEStronglyMeasurable (fun x : α ↦ Real.exp (M.llr a x))
      (M.preLaw.map (fun ω ↦ ω (n, a))) := by
    rw [M.preLaw_map_eval n a]; exact (M.measurable_llr a).exp.aestronglyMeasurable
  refine ⟨(integrable_map_measure hcomp heval.aemeasurable).mp (by rwa [M.preLaw_map_eval n a]), ?_⟩
  rw [← integral_map heval.aemeasurable hcomp, M.preLaw_map_eval n a]
  exact M.integral_exp_llr_preMeasure a

private lemma indepFun_filtration_exp_llr_preLaw (M : BanditQCDModel α K) (A : ControlPolicy α K)
    (n : ℕ) (a : Fin K) {f : SampleSpace α K → ℝ}
    (hf : @Measurable (SampleSpace α K) ℝ (A.filtration n) Real.measurableSpace f) :
    IndepFun f (fun ω : SampleSpace α K ↦ Real.exp (M.llr a (ω (n, a)))) M.preLaw := by
  have hind_act : Indep (A.filtration n)
      (MeasurableSpace.comap (fun ω : SampleSpace α K ↦ ω (n, a)) inferInstance) M.preLaw :=
    (indep_of_indep_of_le_right (indep_coord_fullFiltration_preLaw M n a)
      (A.filtration_le_fullFiltration n)).symm
  have hind_coord : IndepFun f (fun ω : SampleSpace α K ↦ ω (n, a)) M.preLaw :=
    indep_of_indep_of_le_left hind_act hf.comap_le
  exact hind_coord.comp measurable_id (M.measurable_llr a).exp

/-- Conditional expectation of an independent coordinate observable `ω ↦ g (ω (n, a))`
given a sub-`$\\sigma$`-algebra `m`. -/
theorem condExp_indep_coord {P : Measure (SampleSpace α K)} [IsProbabilityMeasure P]
    {m : MeasurableSpace (SampleSpace α K)} (hm : m ≤ MeasurableSpace.pi) (n : ℕ) (a : Fin K)
    (hind : Indep (MeasurableSpace.comap (fun ω : SampleSpace α K ↦ ω (n, a)) inferInstance)
      m P) {g : α → ℝ} (hg : Measurable g) :
    P[fun ω : SampleSpace α K ↦ g (ω (n, a)) | m] =ᵐ[P]
      fun _ ↦ ∫ ω : SampleSpace α K, g (ω (n, a)) ∂P := by
  have hm₁ : MeasurableSpace.comap (fun ω : SampleSpace α K ↦ ω (n, a)) inferInstance ≤
      MeasurableSpace.pi := (measurable_pi_apply (n, a)).comap_le
  have hg_sm : StronglyMeasurable[MeasurableSpace.comap
      (fun ω : SampleSpace α K ↦ ω (n, a)) inferInstance] (fun ω ↦ g (ω (n, a))) :=
    hg.stronglyMeasurable.comp_measurable (comap_measurable _)
  exact condExp_indep_eq hm₁ hm hg_sm hind

/-- Pre-change `M.preLaw`-integrability of `armSRStat M A n a` for every step `n` and arm `a`. -/
theorem integrable_armSRStat_preLaw (M : BanditQCDModel α K) (A : ControlPolicy α K) (n : ℕ)
    (a : Fin K) : Integrable (armSRStat M A n a) M.preLaw := by
  induction n with
  | zero => exact integrable_zero _ _ _
  | succ n ih =>
    let E : Set (SampleSpace α K) := {ω | A.action n ω = a}
    have hE_n : MeasurableSet[A.filtration n] E :=
      A.measurable_action_filtration n (measurableSet_singleton a)
    have hE : MeasurableSet E := A.filtration.le n _ hE_n
    let f : SampleSpace α K → ℝ := E.indicator (fun ω ↦ armSRStat M A n a ω + 1)
    let g : SampleSpace α K → ℝ := fun ω ↦ Real.exp (M.llr a (ω (n, a)))
    have hf_meas : Measurable[A.filtration n] f :=
      ((stronglyMeasurable_armSRStat M A n a).measurable.add measurable_const).indicator hE_n
    have hfg_int : Integrable (f * g) M.preLaw :=
      (indepFun_filtration_exp_llr_preLaw M A n a hf_meas).integrable_mul
        ((ih.add (integrable_const 1)).indicator hE) (integrable_exp_llr_coord_preLaw M n a).1
    have heq : armSRStat M A (n + 1) a =
        fun ω ↦ (f * g) ω + Eᶜ.indicator (armSRStat M A n a) ω := by
      ext ω; by_cases hω : A.action n ω = a <;> simp [f, g, E, hω]
    rw [heq]; exact hfg_int.add (ih.indicator hE.compl)

/-- Pre-change `M.preLaw`-integrability of `sumArmSRStat M A n` for every step `n`. -/
theorem integrable_sumArmSRStat_preLaw (M : BanditQCDModel α K) (A : ControlPolicy α K) (n : ℕ) :
    Integrable (sumArmSRStat M A n) M.preLaw :=
  integrable_finsetSum _ fun a _ ↦ integrable_armSRStat_preLaw M A n a

/-- Under `M.preLaw`, `sumArmSRStat M A n - n` is an `A.filtration`-martingale. -/
theorem martingale_sumArmSRStat_sub_nat (M : BanditQCDModel α K) (A : ControlPolicy α K) :
    Martingale (fun n ω ↦ sumArmSRStat M A n ω - (n : ℝ)) A.filtration M.preLaw := by
  have hadp : StronglyAdapted A.filtration (fun n ω ↦ sumArmSRStat M A n ω - (n : ℝ)) :=
    fun n ↦ (stronglyMeasurable_sumArmSRStat M A n).sub stronglyMeasurable_const
  have hint : ∀ n, Integrable (fun ω ↦ sumArmSRStat M A n ω - (n : ℝ)) M.preLaw :=
    fun n ↦ (integrable_sumArmSRStat_preLaw M A n).sub (integrable_const _)
  refine martingale_of_condExp_sub_eq_zero_nat hadp hint fun n ↦ ?_
  let incr : Fin K → SampleSpace α K → ℝ := fun a ω ↦ if A.action n ω = a
    then (armSRStat M A n a ω + 1) * Real.exp (M.llr a (ω (n, a))) - armSRStat M A n a ω
    else 0
  have hincr_props : ∀ a : Fin K, Integrable (incr a) M.preLaw ∧
      M.preLaw[incr a | A.filtration n] =ᵐ[M.preLaw]
        {ω : SampleSpace α K | A.action n ω = a}.indicator (fun _ ↦ (1 : ℝ)) := by
    intro a; let E : Set (SampleSpace α K) := {ω | A.action n ω = a}
    have hE_n : MeasurableSet[A.filtration n] E :=
      A.measurable_action_filtration n (measurableSet_singleton a)
    have hE : MeasurableSet E := A.filtration.le n _ hE_n
    let f : SampleSpace α K → ℝ := E.indicator (fun ω ↦ armSRStat M A n a ω + 1)
    let g : SampleSpace α K → ℝ := fun ω ↦ Real.exp (M.llr a (ω (n, a)))
    let s_ind : SampleSpace α K → ℝ := E.indicator (armSRStat M A n a)
    have hf_sm : StronglyMeasurable[A.filtration n] f :=
      ((stronglyMeasurable_armSRStat M A n a).add stronglyMeasurable_const).indicator hE_n
    have hf_int : Integrable f M.preLaw :=
      ((integrable_armSRStat_preLaw M A n a).add (integrable_const 1)).indicator hE
    have hg_int : Integrable g M.preLaw := (integrable_exp_llr_coord_preLaw M n a).1
    have hfg_int : Integrable (f * g) M.preLaw :=
      (indepFun_filtration_exp_llr_preLaw M A n a hf_sm.measurable).integrable_mul hf_int hg_int
    have hs_sm : StronglyMeasurable[A.filtration n] s_ind :=
      (stronglyMeasurable_armSRStat M A n a).indicator hE_n
    have hs_int : Integrable s_ind M.preLaw := (integrable_armSRStat_preLaw M A n a).indicator hE
    have heq : incr a = f * g - s_ind := by
      ext ω; by_cases hω : A.action n ω = a <;> simp [incr, f, g, s_ind, E, hω]
    refine ⟨heq ▸ hfg_int.sub hs_int, ?_⟩
    have hind_g : Indep (MeasurableSpace.comap (fun ω : SampleSpace α K ↦ ω (n, a)) inferInstance)
        (A.filtration n) M.preLaw :=
      indep_of_indep_of_le_right (indep_coord_fullFiltration_preLaw M n a)
        (A.filtration_le_fullFiltration n)
    have hce_g : M.preLaw[g | A.filtration n] =ᵐ[M.preLaw] fun _ ↦ (1 : ℝ) :=
      (condExp_indep_coord (A.filtration.le n) n a hind_g (M.measurable_llr a).exp).trans
        (by rw [(integrable_exp_llr_coord_preLaw M n a).2])
    have hce_fg : M.preLaw[f * g | A.filtration n] =ᵐ[M.preLaw] f := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hf_sm hfg_int hg_int, hce_g]
        with ω hmul hg1; rw [hmul, Pi.mul_apply, hg1, mul_one]
    have hce_s : M.preLaw[s_ind | A.filtration n] =ᵐ[M.preLaw] s_ind :=
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable (A.filtration.le n) hs_sm hs_int)
    rw [heq]; filter_upwards [condExp_sub hfg_int hs_int (A.filtration n), hce_fg, hce_s]
      with ω hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]; by_cases hω : A.action n ω = a <;> simp [f, s_ind, E, hω]
  have hsub_eq : (fun ω ↦ sumArmSRStat M A (n + 1) ω - ((n + 1 : ℕ) : ℝ)) -
      (fun ω ↦ sumArmSRStat M A n ω - (n : ℝ)) =
      (∑ a ∈ Finset.univ, incr a) - fun _ ↦ (1 : ℝ) := by
    ext ω; simp only [Pi.sub_apply, Finset.sum_apply, sumArmSRStat_succ, incr, Nat.cast_add,
      Nat.cast_one]; ring
  rw [hsub_eq]
  have hsum_int : Integrable (∑ a ∈ Finset.univ, incr a) M.preLaw := by
    have heq : (∑ a ∈ Finset.univ, incr a) = fun ω ↦ ∑ a : Fin K, incr a ω := by
      ext ω; exact Finset.sum_apply ω Finset.univ incr
    rw [heq]; exact integrable_finsetSum Finset.univ fun a _ ↦ (hincr_props a).1
  have hsum_ce := condExp_finsetSum (s := Finset.univ)
    (fun a _ ↦ (hincr_props a).1) (A.filtration n)
  filter_upwards [condExp_sub hsum_int (integrable_const (1 : ℝ)) (A.filtration n), hsum_ce,
    ae_all_iff.mpr fun a ↦ (hincr_props a).2] with ω hsub hsum hce
  rw [hsub, Pi.sub_apply, hsum, Finset.sum_apply, condExp_const (A.filtration.le n)]
  have hpart : (∑ a : Fin K, M.preLaw[incr a | A.filtration n] ω) = 1 := by
    calc (∑ a : Fin K, M.preLaw[incr a | A.filtration n] ω)
        = ∑ a : Fin K,
            ({ω' : SampleSpace α K | A.action n ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω) :=
          Finset.sum_congr rfl fun a _ ↦ hce a
      _ = 1 := by
          rw [Finset.sum_eq_single (A.action n ω)]; · simp
          · intro b _ hba; rw [Set.indicator_of_notMem (by simp [Ne.symm hba])]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  rw [hpart, sub_self, Pi.zero_apply]

private lemma integrable_stopped_sumArmSRStat_min (M : BanditQCDModel α K) [NeZero K]
    (A : ControlPolicy α K) {b : ℝ} (N : ℕ) :
    let τN : SampleSpace α K → WithTop ℕ :=
      fun ω ↦ min (paCuSumStoppingTime M A b ω) (N : WithTop ℕ)
    Integrable (stoppedValue (sumArmSRStat M A) τN) M.preLaw ∧
      ∫ ω, stoppedValue (sumArmSRStat M A) τN ω ∂M.preLaw =
        ∫ ω, ((τN ω).untopA : ℝ) ∂M.preLaw := by
  intro τN
  have hτN : IsStoppingTime A.filtration τN :=
    (isStoppingTime_paCuSumStoppingTime M A b).min_const N
  have hbdd : ∀ ω, τN ω ≤ (N : WithTop ℕ) := fun _ ↦ min_le_right _ _
  have hmart := martingale_sumArmSRStat_sub_nat M A
  have hopt := hmart.expected_stoppedValue_eq_zero hτN hbdd
  simp only [sumArmSRStat_zero, Nat.cast_zero, sub_zero, integral_zero] at hopt
  have hsub_int := hmart.integrable_stoppedValue hτN hbdd
  obtain ⟨hcast_int, _⟩ := hτN.integral_untopA_eq_toReal_lintegral_of_le (P := M.preLaw) hbdd
  have hsr_int : Integrable (stoppedValue (sumArmSRStat M A) τN) M.preLaw := by
    have heq : stoppedValue (sumArmSRStat M A) τN =
        stoppedValue (fun n ω ↦ sumArmSRStat M A n ω - (n : ℝ)) τN +
          fun ω ↦ ((τN ω).untopA : ℝ) := by ext ω; simp [stoppedValue]
    rw [heq]; exact hsub_int.add hcast_int
  have hsplit : stoppedValue (fun n ω ↦ sumArmSRStat M A n ω - (n : ℝ)) τN =
      fun ω ↦ stoppedValue (sumArmSRStat M A) τN ω - ((τN ω).untopA : ℝ) := rfl
  rw [hsplit, integral_sub hsr_int hcast_int] at hopt; exact ⟨hsr_int, sub_eq_zero.mp hopt⟩

/-- Exponential false-alarm bound: for any `b > 0` and any causal policy `A`,
`ENNReal.ofReal (Real.exp b) ≤ M.mtfa (paCuSumStoppingTime M A b)`. -/
theorem ofReal_exp_le_mtfa_paCuSumStoppingTime (M : BanditQCDModel α K) [NeZero K]
    (A : ControlPolicy α K) {b : ℝ} (hb : 0 < b) :
    ENNReal.ofReal (Real.exp b) ≤ M.mtfa (paCuSumStoppingTime M A b) := by
  let τ := paCuSumStoppingTime M A b
  have hτ : IsStoppingTime A.filtration τ := isStoppingTime_paCuSumStoppingTime M A b
  by_cases htop : M.mtfa τ = ⊤
  · change ENNReal.ofReal (Real.exp b) ≤ M.mtfa τ; rw [htop]; exact le_top
  · have hfin : ∀ᵐ ω ∂M.preLaw, τ ω ≠ ⊤ := hτ.ae_ne_top_of_lintegral_toENNReal_ne_top htop
    have hN_le : ∀ N : ℕ, ∫⁻ ω, ENNReal.ofReal (stoppedValue (sumArmSRStat M A)
        (fun ω' ↦ min (τ ω') (N : WithTop ℕ)) ω) ∂M.preLaw ≤ M.mtfa τ := by
      intro N
      let τN : SampleSpace α K → WithTop ℕ :=
        fun ω ↦ min (paCuSumStoppingTime M A b ω) (N : WithTop ℕ)
      change ∫⁻ ω, ENNReal.ofReal (stoppedValue (sumArmSRStat M A) τN ω) ∂M.preLaw ≤ M.mtfa τ
      have hbdd : ∀ ω, τN ω ≤ (N : WithTop ℕ) := fun _ ↦ min_le_right _ _
      obtain ⟨hsr_int, heq_int⟩ := integrable_stopped_sumArmSRStat_min M A (b := b) N
      obtain ⟨hcast_int, _⟩ := ((isStoppingTime_paCuSumStoppingTime M A b).min_const
        N).integral_untopA_eq_toReal_lintegral_of_le (P := M.preLaw) hbdd
      dsimp only [τN] at hsr_int heq_int hcast_int ⊢
      have hsr_nn : 0 ≤ᵐ[M.preLaw] stoppedValue (sumArmSRStat M A) τN :=
        ae_of_all _ fun ω ↦ sumArmSRStat_nonneg M A _ ω
      rw [← ofReal_integral_eq_lintegral_ofReal hsr_int hsr_nn,
        show (∫ ω, stoppedValue (sumArmSRStat M A) τN ω ∂M.preLaw) =
          ∫ ω, ((τN ω).untopA : ℝ) ∂M.preLaw from heq_int]
      calc ENNReal.ofReal (∫ ω, ((min (paCuSumStoppingTime M A b ω) ↑N).untopA : ℝ) ∂M.preLaw)
          = ∫⁻ ω, ENNReal.ofReal ((min (paCuSumStoppingTime M A b ω) ↑N).untopA : ℝ) ∂M.preLaw :=
            ofReal_integral_eq_lintegral_ofReal hcast_int (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
        _ ≤ M.mtfa τ := by
            refine lintegral_mono fun ω ↦ ?_
            have hne : τN ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hbdd ω)
            cases hk : τN ω with
            | top => exact False.elim (hne hk)
            | coe k =>
              have h1 : (k : WithTop ℕ) ≤ τ ω := hk.symm.trans_le (min_le_left _ _)
              have huntop : (min (paCuSumStoppingTime M A b ω) (N : WithTop ℕ)).untopA = k := by
                change (τN ω).untopA = k; rw [hk]; rfl
              rw [huntop, ENNReal.ofReal_natCast, ← ENat.toENNReal_coe k]
              exact ENat.toENNReal_mono h1
    have hae_lim : ∀ᵐ ω ∂M.preLaw, ENNReal.ofReal (Real.exp b) ≤
        Filter.liminf (fun N : ℕ ↦ ENNReal.ofReal (stoppedValue (sumArmSRStat M A)
          (fun ω' ↦ min (τ ω') (N : WithTop ℕ)) ω)) atTop := by
      filter_upwards [hfin] with ω hω
      have htend : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (stoppedValue (sumArmSRStat M A)
          (fun ω' ↦ min (τ ω') (N : WithTop ℕ)) ω))
          atTop (𝓝 (ENNReal.ofReal (stoppedValue (sumArmSRStat M A) τ ω))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp
          (tendsto_stoppedValue_min_atTop_of_ne_top (sumArmSRStat M A) hω)
      rw [htend.liminf_eq]; refine ENNReal.ofReal_le_ofReal ?_
      have hmem : b ≤ paCuSumMaxStat M A (τ ω).untopA ω := hittingAfter_mem_set_of_ne_top hω
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun a ↦ paCuSumStat M A (τ ω).untopA a ω)
      have hb_le : b ≤ paCuSumStat M A (τ ω).untopA a ω := hmem.trans_eq ha
      have hcnt_ne : pullCount (fun i ↦ A.action i ω) 0 (τ ω).untopA a ≠ 0 := by
        intro h0; have heq0 := paCuSumStat_eq_zero_of_pullCount_eq_zero M A h0; linarith
      calc Real.exp b ≤ Real.exp (paCuSumStat M A (τ ω).untopA a ω) := Real.exp_le_exp.mpr hb_le
        _ ≤ armSRStat M A (τ ω).untopA a ω :=
            exp_paCuSumStat_le_armSRStat M A (Nat.one_le_iff_ne_zero.mpr hcnt_ne)
        _ ≤ sumArmSRStat M A (τ ω).untopA ω :=
            Finset.single_le_sum (fun b' _ ↦ armSRStat_nonneg M A _ b' ω) (Finset.mem_univ a)
    calc ENNReal.ofReal (Real.exp b) = ∫⁻ _, ENNReal.ofReal (Real.exp b) ∂M.preLaw := by simp
      _ ≤ ∫⁻ ω, Filter.liminf (fun N : ℕ ↦ ENNReal.ofReal (stoppedValue (sumArmSRStat M A)
            (fun ω' ↦ min (τ ω') (N : WithTop ℕ)) ω)) atTop ∂M.preLaw := lintegral_mono_ae hae_lim
      _ ≤ Filter.liminf (fun N : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (stoppedValue (sumArmSRStat M A)
            (fun ω' ↦ min (τ ω') (N : WithTop ℕ)) ω) ∂M.preLaw) atTop :=
          lintegral_liminf_le' fun N ↦
            (integrable_stopped_sumArmSRStat_min M A (b := b) N).1.aemeasurable.ennreal_ofReal
      _ ≤ Filter.liminf (fun _ : ℕ ↦ M.mtfa τ) atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall hN_le)
      _ = M.mtfa τ := Filter.liminf_const _

/-- False-alarm constraint for threshold `b = log γ`: for every `0 < γ`,
`ENNReal.ofReal γ ≤ M.mtfa (paCuSumStoppingTime M A (Real.log γ))`. -/
theorem ofReal_le_mtfa_paCuSumStoppingTime_log (M : BanditQCDModel α K) [NeZero K]
    (A : ControlPolicy α K) {γ : ℝ} (hγ : 0 < γ) :
    ENNReal.ofReal γ ≤ M.mtfa (paCuSumStoppingTime M A (Real.log γ)) := by
  by_cases hγ1 : 1 < γ
  · simpa [Real.exp_log hγ] using ofReal_exp_le_mtfa_paCuSumStoppingTime M A (Real.log_pos hγ1)
  · push Not at hγ1
    calc ENNReal.ofReal γ ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hγ1
      _ = ∫⁻ _, (1 : ℝ≥0∞) ∂M.preLaw := by simp
      _ ≤ ∫⁻ ω, ENat.toENNReal (paCuSumStoppingTime M A (Real.log γ) ω) ∂M.preLaw := by
          refine lintegral_mono fun ω ↦ ?_
          have h1 : WithTop.some 1 ≤ paCuSumStoppingTime M A (Real.log γ) ω :=
            one_le_paCuSumStoppingTime M A (Real.log γ) ω
          exact (Nat.cast_one (R := ℝ≥0∞)).symm.trans_le (ENat.toENNReal_mono h1)
      _ = M.mtfa (paCuSumStoppingTime M A (Real.log γ)) := rfl

end ShiryaevRobertsMTFA

/-! ### Restarted Per-Action CuSum and Lemma 3 Conditioning Reduction -/

section Lemma3Reduction

variable {α : Type*} [MeasurableSpace α] {K : ℕ}

/-- Restarted per-action CuSum statistic $C_{a, \ell:n}^A$ accumulating log-likelihood ratios from
time-step `ℓ` onward (`0` for `n ≤ ℓ`). -/
noncomputable def paCuSumFrom (M : BanditQCDModel α K) (A : ControlPolicy α K) (ℓ : ℕ) :
    ℕ → Fin K → SampleSpace α K → ℝ
  | 0, _, _ => 0
  | n + 1, a, ω =>
      if n < ℓ then 0
      else if A.action n ω = a then max (paCuSumFrom M A ℓ n a ω) 0 + M.llr a (ω (n, a))
      else paCuSumFrom M A ℓ n a ω

/-- Definitional equation for `paCuSumFrom`. -/
theorem paCuSumFrom_def (M : BanditQCDModel α K) (A : ControlPolicy α K) (ℓ n : ℕ) (a : Fin K)
    (ω : SampleSpace α K) :
    paCuSumFrom M A ℓ n a ω = match n with
      | 0 => 0
      | k + 1 => if k < ℓ then 0
                 else if A.action k ω = a
                      then max (paCuSumFrom M A ℓ k a ω) 0 + M.llr a (ω (k, a))
                      else paCuSumFrom M A ℓ k a ω := by cases n <;> rfl

/-- For `n ≤ ℓ`, `paCuSumFrom M A ℓ n a ω = 0`. -/
theorem paCuSumFrom_of_le (M : BanditQCDModel α K) (A : ControlPolicy α K) {ℓ n : ℕ} (h : n ≤ ℓ)
    (a : Fin K) (ω : SampleSpace α K) : paCuSumFrom M A ℓ n a ω = 0 := by
  cases n with
  | zero => rfl
  | succ k => rw [paCuSumFrom_def]; dsimp only; exact ite_eq_left (Nat.lt_of_succ_le h)

/-- For `ℓ ≤ n`, one-step recursion for `paCuSumFrom`. -/
theorem paCuSumFrom_succ_of_le (M : BanditQCDModel α K) (A : ControlPolicy α K) {ℓ n : ℕ}
    (h : ℓ ≤ n) (a : Fin K) (ω : SampleSpace α K) :
    paCuSumFrom M A ℓ (n + 1) a ω =
      if A.action n ω = a then max (paCuSumFrom M A ℓ n a ω) 0 + M.llr a (ω (n, a))
      else paCuSumFrom M A ℓ n a ω := by
  rw [paCuSumFrom_def]; dsimp only; exact ite_eq_right (not_lt.mpr h)

/-- At `ℓ = 0`, `paCuSumFrom M A 0` coincides with `paCuSumStat M A`. -/
theorem paCuSumFrom_zero_eq (M : BanditQCDModel α K) (A : ControlPolicy α K) (n : ℕ) (a : Fin K)
    (ω : SampleSpace α K) : paCuSumFrom M A 0 n a ω = paCuSumStat M A n a ω := by
  induction n with
  | zero => rfl
  | succ n ih => rw [paCuSumFrom_succ_of_le M A (Nat.zero_le n), paCuSumStat_succ, ih]

/-- Pathwise comparison invariant for `ℓ ≤ n`: either `paCuSumFrom M A ℓ n a ω = 0` or
`paCuSumFrom M A ℓ n a ω ≤ paCuSumStat M A n a ω`. -/
theorem paCuSumFrom_eq_zero_or_le_paCuSumStat (M : BanditQCDModel α K) (A : ControlPolicy α K)
    {ℓ n : ℕ} (h : ℓ ≤ n) (a : Fin K) (ω : SampleSpace α K) :
    paCuSumFrom M A ℓ n a ω = 0 ∨ paCuSumFrom M A ℓ n a ω ≤ paCuSumStat M A n a ω := by
  induction n, h using Nat.le_induction with
  | base => exact Or.inl (paCuSumFrom_of_le M A le_rfl a ω)
  | succ k hk ih =>
    rw [paCuSumFrom_succ_of_le M A hk, paCuSumStat_succ]; split_ifs with ha
    · refine Or.inr ?_
      have hmax : max (paCuSumFrom M A ℓ k a ω) 0 ≤ max (paCuSumStat M A k a ω) 0 := by
        rcases ih with h0 | hle
        · rw [h0, max_self]; exact le_max_right _ _
        · exact max_le_max hle le_rfl
      linarith
    · exact ih

/-- Maximum restarted per-action CuSum statistic starting at `ℓ`. -/
noncomputable def paCuSumFromMaxStat (M : BanditQCDModel α K) [NeZero K] (A : ControlPolicy α K)
    (ℓ n : ℕ) (ω : SampleSpace α K) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a ↦ paCuSumFrom M A ℓ n a ω)

/-- Restarted per-action CuSum stopping time
$\tilde{T}_{b, \ell}^A = \inf \{n \ge \ell + 1 : \max_{a \in [K]} C_{a, \ell:n}^A \ge b\}$. -/
noncomputable def paCuSumFromStoppingTime (M : BanditQCDModel α K) [NeZero K]
    (A : ControlPolicy α K) (ℓ : ℕ) (b : ℝ) : SampleSpace α K → WithTop ℕ :=
  hittingAfter (paCuSumFromMaxStat M A ℓ) (Set.Ici b) (ℓ + 1)

/-- Definitional equation for `paCuSumFromStoppingTime`. -/
theorem paCuSumFromStoppingTime_def (M : BanditQCDModel α K) [NeZero K] (A : ControlPolicy α K)
    (ℓ : ℕ) (b : ℝ) :
    paCuSumFromStoppingTime M A ℓ b =
      hittingAfter (paCuSumFromMaxStat M A ℓ) (Set.Ici b) (ℓ + 1) := rfl

/-- For `b > 0`, `paCuSumStoppingTime M A b ω ≤ paCuSumFromStoppingTime M A ℓ b ω` everywhere. -/
theorem paCuSumStoppingTime_le_paCuSumFromStoppingTime (M : BanditQCDModel α K) [NeZero K]
    (A : ControlPolicy α K) (ℓ : ℕ) {b : ℝ} (hb : 0 < b) (ω : SampleSpace α K) :
    paCuSumStoppingTime M A b ω ≤ paCuSumFromStoppingTime M A ℓ b ω := by
  cases h : paCuSumFromStoppingTime M A ℓ b ω with
  | top => exact le_top
  | coe k =>
    have hne : paCuSumFromStoppingTime M A ℓ b ω ≠ ⊤ := by simp [h]
    have hge_l1 : ((ℓ + 1 : ℕ) : WithTop ℕ) ≤ paCuSumFromStoppingTime M A ℓ b ω := le_hittingAfter ω
    rw [h] at hge_l1; have hge_l1' : ℓ + 1 ≤ k := WithTop.coe_le_coe.mp hge_l1
    have hmem : b ≤ paCuSumFromMaxStat M A ℓ (paCuSumFromStoppingTime M A ℓ b ω).untopA ω :=
      hittingAfter_mem_set_of_ne_top hne
    have huntop : (paCuSumFromStoppingTime M A ℓ b ω).untopA = k := by rw [h]; rfl
    rw [huntop] at hmem
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a ↦ paCuSumFrom M A ℓ k a ω)
    have hb_from : b ≤ paCuSumFrom M A ℓ k a ω := hmem.trans_eq ha
    have hle_stat : paCuSumFrom M A ℓ k a ω ≤ paCuSumStat M A k a ω :=
      (paCuSumFrom_eq_zero_or_le_paCuSumStat M A (by omega) a ω).resolve_left
        (hb.trans_le hb_from).ne'
    exact (paCuSumStoppingTime_le_iff M A).mpr ⟨k, by omega, le_rfl,
      (hb_from.trans hle_stat).trans (Finset.le_sup' (fun a' ↦ paCuSumStat M A k a' ω)
        (Finset.mem_univ a))⟩

private lemma paCuSumFrom_paUcbCuSumPolicy_shift (M : BanditQCDModel α K) [NeZero K] {v : ℝ}
    {W : ℕ} (hW : 1 ≤ W) (q m : ℕ) (a : Fin K) (ω : SampleSpace α K) :
    paCuSumFrom M (paUcbCuSumPolicy M v W) (q * W) (q * W + m) a ω =
      paCuSumStat M (paUcbCuSumPolicy M v W) m a (shiftSample (q * W) ω) := by
  induction m with
  | zero => rw [Nat.add_zero, paCuSumFrom_of_le M _ le_rfl a ω, paCuSumStat_zero]
  | succ m ih =>
    rw [← Nat.add_assoc, paCuSumFrom_succ_of_le M _ (Nat.le_add_right (q * W) m) a ω,
      paCuSumStat_succ, ih]
    have hact : (paUcbCuSumPolicy M v W).action (q * W + m) ω =
        (paUcbCuSumPolicy M v W).action m (shiftSample (q * W) ω) := by
      simp only [paUcbCuSumPolicy_action]
      exact (restartedUCB_shift v (by omega : 0 < W) _ q m ω).trans
        (restartedUCB_congr v W (fun a' i ↦ by simp [shiftSample_apply, Nat.add_comm]) m)
    rw [hact]; rfl

private lemma paCuSumFromStoppingTime_paUcbCuSumPolicy_shift (M : BanditQCDModel α K) [NeZero K]
    {v : ℝ} {W : ℕ} (hW : 1 ≤ W) (q : ℕ) (b : ℝ) (ω : SampleSpace α K) :
    paCuSumFromStoppingTime M (paUcbCuSumPolicy M v W) (q * W) b ω =
      ((q * W : ℕ) : WithTop ℕ) +
        paCuSumStoppingTime M (paUcbCuSumPolicy M v W) b (shiftSample (q * W) ω) := by
  let A := paUcbCuSumPolicy M v W
  let τ₁ := paCuSumFromStoppingTime M A (q * W) b; let τ₂ := paCuSumStoppingTime M A b
  change τ₁ ω = ((q * W : ℕ) : WithTop ℕ) + τ₂ (shiftSample (q * W) ω)
  have hmax : ∀ m : ℕ, paCuSumFromMaxStat M A (q * W) (q * W + m) ω =
      paCuSumMaxStat M A m (shiftSample (q * W) ω) := fun m ↦ by
    simp only [paCuSumFromMaxStat, paCuSumMaxStat]
    congr 1 with a; exact paCuSumFrom_paUcbCuSumPolicy_shift M hW q m a ω
  refine le_antisymm ?_ ?_
  · cases h₂ : τ₂ (shiftSample (q * W) ω) with
    | top => exact le_top
    | coe m =>
      have hne₂ : τ₂ (shiftSample (q * W) ω) ≠ ⊤ := by simp [h₂]
      have hm1 : 1 ≤ m := by
        have h1 : ((1 : ℕ) : WithTop ℕ) ≤ τ₂ (shiftSample (q * W) ω) :=
          one_le_paCuSumStoppingTime M A b (shiftSample (q * W) ω)
        rw [h₂] at h1; exact WithTop.coe_le_coe.mp h1
      have hmem₂ : b ≤ paCuSumMaxStat M A (τ₂ (shiftSample (q * W) ω)).untopA
          (shiftSample (q * W) ω) := hittingAfter_mem_set_of_ne_top hne₂
      have huntop₂ : (τ₂ (shiftSample (q * W) ω)).untopA = m := by rw [h₂]; rfl
      rw [huntop₂, ← hmax m] at hmem₂
      have hle₁ : τ₁ ω ≤ ((q * W + m : ℕ) : WithTop ℕ) := by
        change hittingAfter (paCuSumFromMaxStat M A (q * W)) (Set.Ici b) (q * W + 1) ω ≤ _
        rw [natCast_eq_some (q * W + m), hittingAfter_le_iff]
        exact ⟨q * W + m, ⟨by omega, le_rfl⟩, hmem₂⟩
      simpa [Nat.cast_add] using hle₁
  · cases h₁ : τ₁ ω with
    | top => exact le_top
    | coe k =>
      have hne₁ : τ₁ ω ≠ ⊤ := by simp [h₁]
      have hk_ge : q * W + 1 ≤ k := by
        have h1 : ((q * W + 1 : ℕ) : WithTop ℕ) ≤ τ₁ ω := le_hittingAfter ω
        rw [h₁] at h1; exact WithTop.coe_le_coe.mp h1
      have hmem₁ : b ≤ paCuSumFromMaxStat M A (q * W) (τ₁ ω).untopA ω :=
        hittingAfter_mem_set_of_ne_top hne₁
      have huntop₁ : (τ₁ ω).untopA = k := by rw [h₁]; rfl
      rw [huntop₁] at hmem₁
      have hk_eq : k = q * W + (k - q * W) := (Nat.add_sub_of_le (by omega)).symm
      rw [hk_eq, hmax (k - q * W)] at hmem₁
      have hle₂ : τ₂ (shiftSample (q * W) ω) ≤ ((k - q * W : ℕ) : WithTop ℕ) :=
        (paCuSumStoppingTime_le_iff M A).mpr ⟨k - q * W, by omega, le_rfl, hmem₁⟩
      calc ((q * W : ℕ) : WithTop ℕ) + τ₂ (shiftSample (q * W) ω)
          ≤ ((q * W : ℕ) : WithTop ℕ) + ((k - q * W : ℕ) : WithTop ℕ) := add_le_add_right hle₂ _
        _ = (k : WithTop ℕ) := by rw [← Nat.cast_add, ← hk_eq]

private lemma exists_pos_llr_prob_of_hasSubgaussianLLR [NeZero K] {M : BanditQCDModel α K} {v : ℝ}
    (hsub : HasSubgaussianLLR M v) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ ≤ 1 ∧
      ∀ (ν t : ℕ) (A_set : Finset (Fin K)) (a : Fin K),
        ENNReal.ofReal p₀ ≤ M.postLaw ν A_set {ω | δ ≤ M.llr a (ω (t, a))} := by
  classical
  have hpos_post : ∀ a : Fin K, 0 < M.postMeasure a {x | 0 < M.llr a x} := by
    intro a; by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
    have hae : ∀ᵐ x ∂(M.postMeasure a), M.llr a x ≤ 0 := by rw [ae_iff]; simpa [not_le] using h0
    exact (hsub.klDiv_pos a).not_ge ((M.klDiv_eq_integral_postMeasure a).trans_le
      (integral_nonpos_of_ae hae))
  have hex_n : ∀ a : Fin K, ∃ n : ℕ, 0 < M.postMeasure a {x | 1 / ((n : ℝ) + 1) ≤ M.llr a x} := by
    intro a; let S : ℕ → Set α := fun n ↦ {x | 1 / ((n : ℝ) + 1) ≤ M.llr a x}
    have hmono : Monotone S := fun m n hmn x hx ↦
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 1 : (m : ℝ) + 1 ≤ (n : ℝ) + 1)).trans hx
    have hunion : (⋃ n : ℕ, S n) = {x | 0 < M.llr a x} := by
      ext x; simp only [mem_iUnion, mem_ofPred_eq, S]
      refine ⟨fun ⟨n, hn⟩ ↦ lt_of_lt_of_le (by positivity) hn, fun hx ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx; exact ⟨n, hn.le⟩
    by_contra hall; push Not at hall
    have htend : Tendsto (fun n ↦ M.postMeasure a (S n)) atTop
        (𝓝 (M.postMeasure a {x | 0 < M.llr a x})) := by
      rw [← hunion]; exact tendsto_measure_iUnion_atTop hmono
    rw [show (fun n ↦ M.postMeasure a (S n)) = fun _ ↦ 0 from
      funext fun n ↦ nonpos_iff_eq_zero.mp (hall n)] at htend
    exact (hpos_post a).ne' (tendsto_nhds_unique htend tendsto_const_nhds)
  choose n_post hn_post using hex_n
  let N₀ : ℕ := Finset.univ.sup n_post; let δ : ℝ := 1 / ((N₀ : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  have hsub_meas : ∀ a : Fin K, 0 < (M.postMeasure a {x | δ ≤ M.llr a x}).toReal ∧
      0 < (M.preMeasure a {x | δ ≤ M.llr a x}).toReal := by
    intro a
    have hle_N : (n_post a : ℝ) + 1 ≤ (N₀ : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (Finset.le_sup (f := n_post) (Finset.mem_univ a)) 1
    have h1 : {x | 1 / ((n_post a : ℝ) + 1) ≤ M.llr a x} ⊆ {x | δ ≤ M.llr a x} :=
      fun x hx ↦ (one_div_le_one_div_of_le (by positivity) hle_N).trans hx
    have hpost_pos : 0 < M.postMeasure a {x | δ ≤ M.llr a x} :=
      (hn_post a).trans_le (measure_mono h1)
    have hpre_pos : 0 < M.preMeasure a {x | δ ≤ M.llr a x} := by
      by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
      exact hpost_pos.ne' (M.postMeasure_absolutelyContinuous_preMeasure a h0)
    exact ⟨ENNReal.toReal_pos hpost_pos.ne' (measure_ne_top _ _),
      ENNReal.toReal_pos hpre_pos.ne' (measure_ne_top _ _)⟩
  let p₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun a ↦
    min (M.postMeasure a {x | δ ≤ M.llr a x}).toReal (M.preMeasure a {x | δ ≤ M.llr a x}).toReal
  have hp₀_pos : 0 < p₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun a _ ↦
    lt_min (hsub_meas a).1 (hsub_meas a).2
  have hp₀_le1 : p₀ ≤ 1 := (Finset.inf'_le _ (Finset.mem_univ 0)).trans ((min_le_left _ _).trans
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)))
  refine ⟨δ, hδ_pos, p₀, hp₀_pos, hp₀_le1, fun ν t A_set a ↦ ?_⟩
  have heval : M.postLaw ν A_set {ω | δ ≤ M.llr a (ω (t, a))} =
      (M.postLaw ν A_set).map (fun ω ↦ ω (t, a)) {x | δ ≤ M.llr a x} := by
    rw [Measure.map_apply (measurable_pi_apply (t, a))
      (measurableSet_le measurable_const (M.measurable_llr a))]; rfl
  rw [heval, M.postLaw_map_eval ν A_set t a]
  have hp₀_le_a := Finset.inf'_le (f := fun b : Fin K ↦
    min (M.postMeasure b {x | δ ≤ M.llr b x}).toReal
      (M.preMeasure b {x | δ ≤ M.llr b x}).toReal) (Finset.mem_univ a)
  split_ifs
  · exact (ENNReal.ofReal_le_ofReal (hp₀_le_a.trans (min_le_left _ _))).trans_eq
      (ENNReal.ofReal_toReal (measure_ne_top _ _))
  · exact (ENNReal.ofReal_le_ofReal (hp₀_le_a.trans (min_le_right _ _))).trans_eq
      (ENNReal.ofReal_toReal (measure_ne_top _ _))

private lemma paCuSumStat_ge_mul_of_ge (M : BanditQCDModel α K) (A : ControlPolicy α K) {δ : ℝ}
    (hδ : 0 ≤ δ) {m₀ n : ℕ} (hmn : m₀ ≤ n) (a : Fin K) (ω : SampleSpace α K)
    (hllr : ∀ t ∈ Finset.Ico m₀ n, A.action t ω = a → δ ≤ M.llr a (ω (t, a))) :
    (pullCount (fun i ↦ A.action i ω) m₀ n a = 0 ∧ paCuSumStat M A n a ω = paCuSumStat M A m₀ a ω) ∨
      (1 ≤ pullCount (fun i ↦ A.action i ω) m₀ n a ∧
        (pullCount (fun i ↦ A.action i ω) m₀ n a : ℝ) * δ ≤ paCuSumStat M A n a ω) := by
  induction n, hmn using Nat.le_induction with
  | base => exact Or.inl ⟨pullCount_self _ m₀ a, rfl⟩
  | succ k hk ih =>
    have htk : k ∈ Finset.Ico m₀ (k + 1) := Finset.mem_Ico.mpr ⟨hk, Nat.lt_succ_self k⟩
    rw [pullCount_succ_of_le _ hk, paCuSumStat_succ]
    rcases ih (fun t ht ↦ hllr t (Finset.Ico_subset_Ico_right (Nat.le_succ k) ht)) with
      ⟨hc0, hstat⟩ | ⟨hc1, hstat⟩
    · split_ifs with ha
      · refine Or.inr ⟨by omega, ?_⟩
        have hstep := hllr k htk ha
        simp only [hc0, zero_add, Nat.cast_one, one_mul]
        linarith [le_max_right (paCuSumStat M A k a ω) 0]
      · exact Or.inl ⟨by simpa [ha] using hc0, hstat⟩
    · split_ifs with ha
      · refine Or.inr ⟨by omega, ?_⟩
        have hstep := hllr k htk ha
        have hnn : 0 ≤ (pullCount (fun i ↦ A.action i ω) m₀ k a : ℝ) * δ :=
          mul_nonneg (Nat.cast_nonneg _) hδ
        have hmax := hstat.trans (le_max_left (paCuSumStat M A k a ω) 0)
        push_cast; linarith
      · exact Or.inr ⟨by simpa [ha] using hc1, by simpa [ha] using hstat⟩

/-- Finite `ℝ≥0∞`-expectation of `paCuSumStoppingTime M A b` under `M.postLaw ν A_set` for any
causal control policy `A`, change-point `ν`, affected subset `A_set`, and threshold `b`. -/
theorem lintegral_paCuSumStoppingTime_lt_top (M : BanditQCDModel α K) [NeZero K]
    {v : ℝ} (hsub : HasSubgaussianLLR M v) (A : ControlPolicy α K) (ν : ℕ)
    (A_set : Finset (Fin K)) (b : ℝ) :
    ∫⁻ ω, ENat.toENNReal (paCuSumStoppingTime M A b ω) ∂(M.postLaw ν A_set) < ⊤ := by
  classical
  let P := M.postLaw ν A_set; let τ := paCuSumStoppingTime M A b
  obtain ⟨δ, hδ_pos, p₀, hp₀_pos, hp₀_le1, hp₀_bound⟩ :=
    exists_pos_llr_prob_of_hasSubgaussianLLR hsub
  let M₀ : ℕ := max 1 ⌈b / δ⌉₊; have hM₀_pos : 1 ≤ M₀ := le_max_left 1 _
  have hK_pos : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (NeZero.ne K)
  let L : ℕ := K * (M₀ - 1) + 1; have hL_pos : 1 ≤ L := by omega
  let E : ℕ × Fin K → Set (SampleSpace α K) := fun p ↦ {ω | δ ≤ M.llr p.2 (ω p)}
  have hE_meas : ∀ p : ℕ × Fin K, MeasurableSet (E p) :=
    fun p ↦ measurableSet_le measurable_const ((M.measurable_llr p.2).comp (measurable_pi_apply p))
  let B : ℕ → Set (SampleSpace α K) :=
    fun r ↦ ⋂ p ∈ Finset.Ico (r * L) ((r + 1) * L) ×ˢ (Finset.univ : Finset (Fin K)), E p
  have hB_meas : ∀ r : ℕ, MeasurableSet (B r) := by
    intro r; have heq : (B r)ᶜ =
        ⋃ p ∈ Finset.Ico (r * L) ((r + 1) * L) ×ˢ (Finset.univ : Finset (Fin K)), (E p)ᶜ := by
      simp [B]
    exact MeasurableSet.compl_iff.mp
      (heq ▸ Finset.measurableSet_biUnion _ fun p _ ↦ (hE_meas p).compl)
  let μ_prod : ℕ × Fin K → Measure α :=
    fun p ↦ if ν ≤ p.1 ∧ p.2 ∈ A_set then M.postMeasure p.2 else M.preMeasure p.2
  have hprob_prod : ∀ p : ℕ × Fin K, IsProbabilityMeasure (μ_prod p) :=
    fun p ↦ by dsimp only [μ_prod]; split_ifs <;> infer_instance
  have hind_Z : iIndepFun (fun (p : ℕ × Fin K) (ω : SampleSpace α K) ↦ ω p) P := by
    change iIndepFun _ (M.postLaw ν A_set); rw [M.postLaw_def]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi μ_prod
  let q : ℝ≥0∞ := (ENNReal.ofReal p₀) ^ (L * K)
  have hq_pos : 0 < q := ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hp₀_pos) _
  have hB_prob : ∀ r : ℕ, q ≤ P (B r) := by
    intro r; let S_r := Finset.Ico (r * L) ((r + 1) * L) ×ˢ (Finset.univ : Finset (Fin K))
    have hE_comap : ∀ p ∈ S_r,
        MeasurableSet[MeasurableSpace.comap (fun ω : SampleSpace α K ↦ ω p) inferInstance] (E p) :=
      fun p _ ↦ ⟨{x | δ ≤ M.llr p.2 x},
        measurableSet_le measurable_const (M.measurable_llr p.2), rfl⟩
    rw [hind_Z.meas_biInter hE_comap]
    have hcard : S_r.card = L * K := by
      simp only [S_r, Finset.card_product, Nat.card_Ico, Finset.card_univ, Fintype.card_fin]
      rw [show (r + 1) * L - r * L = L by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]]
    calc q = ∏ _ ∈ S_r, ENNReal.ofReal p₀ := by simp [q, hcard]
      _ ≤ ∏ p ∈ S_r, P (E p) :=
          Finset.prod_le_prod (fun p _ ↦ hp₀_bound ν p.1 A_set p.2)
  have hB_sub : ∀ r : ℕ, B r ⊆ {ω | τ ω ≤ (((r + 1) * L : ℕ) : WithTop ℕ)} := by
    intro r ω hω
    have hex : ∃ a : Fin K, M₀ ≤ pullCount (fun i ↦ A.action i ω) (r * L) ((r + 1) * L) a := by
      by_contra hall; push Not at hall
      have hsum : ∑ a : Fin K, pullCount (fun i ↦ A.action i ω) (r * L) ((r + 1) * L) a ≤
          ∑ _ : Fin K, (M₀ - 1) := Finset.sum_le_sum fun a _ ↦ by have := hall a; omega
      rw [sum_pullCount _ (Nat.mul_le_mul_right L (Nat.le_succ r))] at hsum
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
      have hsub : (r + 1) * L - r * L = L := by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
      have hL_eq : L = K * (M₀ - 1) + 1 := rfl
      rw [hsub, hL_eq] at hsum; linarith
    obtain ⟨a, ha_cnt⟩ := hex
    have hllr_block : ∀ t ∈ Finset.Ico (r * L) ((r + 1) * L),
        A.action t ω = a → δ ≤ M.llr a (ω (t, a)) := fun t ht _ ↦
      Set.mem_iInter.mp (Set.mem_iInter.mp hω (t, a))
        (Finset.mem_product.mpr ⟨ht, Finset.mem_univ a⟩)
    have hstat := paCuSumStat_ge_mul_of_ge M A hδ_pos.le
      (Nat.mul_le_mul_right L (Nat.le_succ r)) a ω hllr_block
    have hstat_ge : (pullCount (fun i ↦ A.action i ω) (r * L) ((r + 1) * L) a : ℝ) * δ ≤
        paCuSumStat M A ((r + 1) * L) a ω := by
      rcases hstat with ⟨hc0, _⟩ | ⟨_, hge⟩
      · have hle : M₀ ≤ 0 := hc0 ▸ ha_cnt; linarith
      · exact hge
    have hb_le : b ≤ paCuSumMaxStat M A ((r + 1) * L) ω := by
      calc b = (b / δ) * δ := (div_mul_cancel₀ b hδ_pos.ne').symm
        _ ≤ (⌈b / δ⌉₊ : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hδ_pos.le
        _ ≤ (M₀ : ℝ) * δ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right 1 _) hδ_pos.le
        _ ≤ (pullCount (fun i ↦ A.action i ω) (r * L) ((r + 1) * L) a : ℝ) * δ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast ha_cnt) hδ_pos.le
        _ ≤ paCuSumStat M A ((r + 1) * L) a ω := hstat_ge
        _ ≤ paCuSumMaxStat M A ((r + 1) * L) ω :=
            Finset.le_sup' (fun a' ↦ paCuSumStat M A ((r + 1) * L) a' ω) (Finset.mem_univ a)
    exact (paCuSumStoppingTime_le_iff M A).mpr
      ⟨(r + 1) * L, Nat.mul_pos (Nat.succ_pos r) hL_pos, le_rfl, hb_le⟩
  have htail_compl : ∀ r : ℕ, P (⋂ s ∈ Finset.range r, (B s)ᶜ) ≤ (1 - q) ^ r := by
    intro r; induction r with
    | zero => simp
    | succ r ih =>
      have hinter : (⋂ s ∈ Finset.range (r + 1), (B s)ᶜ) =
          (⋂ s ∈ Finset.range r, (B s)ᶜ) ∩ (B r)ᶜ := by
        ext ω
        simp only [mem_iInter, Finset.mem_range, Nat.lt_succ_iff, mem_compl_iff, mem_inter_iff]
        exact ⟨fun h ↦ ⟨fun s hs ↦ h s (Nat.le_of_lt hs), h r le_rfl⟩,
          fun ⟨h1, h2⟩ s hs ↦ hs.eq_or_lt.elim (fun heq ↦ heq ▸ h2) (h1 s)⟩
      rw [hinter, pow_succ]
      let Z : ℕ × Fin K → SampleSpace α K → α := fun p ω ↦ ω p
      have hdisj : Disjoint {p : ℕ × Fin K | p.1 < r * L}
          {p : ℕ × Fin K | r * L ≤ p.1 ∧ p.1 < (r + 1) * L} := by
        rw [Set.disjoint_left]; intro p hp1 hp2; simp only [Set.mem_ofPred_eq] at hp1 hp2; omega
      have hind_blocks := TauCeti.Probability.indep_blockSigma_of_disjoint hind_Z
        (fun p ↦ measurable_pi_apply p) hdisj
      have hBr_meas_in : ∀ (s : ℕ) (S : Set (ℕ × Fin K)),
          (∀ p ∈ Finset.Ico (s * L) ((s + 1) * L) ×ˢ (Finset.univ : Finset (Fin K)), p ∈ S) →
          MeasurableSet[TauCeti.Probability.blockSigma Z S] (B s)ᶜ := by
        intro s S hpS
        have heq : (B s)ᶜ = ⋃ p ∈ Finset.Ico (s * L) ((s + 1) * L) ×ˢ
            (Finset.univ : Finset (Fin K)), (E p)ᶜ := by simp [B]
        rw [heq]; refine Finset.measurableSet_biUnion _ fun p hp ↦ MeasurableSet.compl ?_
        exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (hpS p hp)
          (measurableSet_le measurable_const (M.measurable_llr p.2) :
            MeasurableSet {x | δ ≤ M.llr p.2 x})
      have hm1 : MeasurableSet[TauCeti.Probability.blockSigma Z {p : ℕ × Fin K | p.1 < r * L}]
          (⋂ s ∈ Finset.range r, (B s)ᶜ) := by
        have hcomp : MeasurableSet[TauCeti.Probability.blockSigma Z {p : ℕ × Fin K | p.1 < r * L}]
            (⋃ s ∈ Finset.range r, B s) := by
          refine Finset.measurableSet_biUnion (Finset.range r) fun s hs ↦ ?_
          simpa using (hBr_meas_in s {p | p.1 < r * L} fun p hp ↦
            ((Finset.mem_Ico.mp (Finset.mem_product.mp hp).1).2).trans_le
              (Nat.mul_le_mul_right L (Nat.succ_le_of_lt (Finset.mem_range.mp hs)))).compl
        simpa [compl_iUnion] using hcomp.compl
      have hm2 : MeasurableSet[TauCeti.Probability.blockSigma Z
          {p : ℕ × Fin K | r * L ≤ p.1 ∧ p.1 < (r + 1) * L}] (B r)ᶜ :=
        hBr_meas_in r _ fun _ hp ↦ Finset.mem_Ico.mp (Finset.mem_product.mp hp).1
      rw [(hind_blocks.indepSet_of_measurableSet hm1 hm2).measure_inter_eq_mul,
        measure_compl (hB_meas r) (measure_ne_top P _), measure_univ]
      exact mul_le_mul' ih (tsub_le_tsub_left (hB_prob r) 1)
  have htail_gt : ∀ r : ℕ, P {ω | ((r * L : ℕ) : WithTop ℕ) < τ ω} ≤ (1 - q) ^ r := by
    intro r; refine (measure_mono fun ω hω ↦ ?_).trans (htail_compl r)
    rw [Set.mem_ofPred_eq] at hω; simp only [Set.mem_iInter, Set.mem_compl_iff]
    intro s hs hBs
    exact not_lt_of_ge ((hB_sub s hBs).trans (WithTop.coe_le_coe.mpr
      (Nat.mul_le_mul_right L (Nat.succ_le_of_lt (Finset.mem_range.mp hs))))) hω
  have hge_le : ∀ r : ℕ, P {ω | (((r + 1) * L : ℕ) : WithTop ℕ) ≤ τ ω} ≤ (1 - q) ^ r := by
    intro r; refine (measure_mono fun ω hω ↦ ?_).trans (htail_gt r)
    rw [Set.mem_ofPred_eq] at hω ⊢
    have hlt_nat : r * L < (r + 1) * L := by
      have : (r + 1) * L = r * L + L := by rw [Nat.add_mul, one_mul]
      omega
    exact (Nat.cast_lt.mpr hlt_nat).trans_le hω
  have h1q_lt : 1 - q < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hq_pos.ne'
  calc ∫⁻ ω, ENat.toENNReal (τ ω) ∂P
      ≤ (L : ℝ≥0∞) * ∑' r : ℕ, P {ω | ((r * L : ℕ) : WithTop ℕ) ≤ τ ω} :=
        lintegral_toENNReal_le_mul_tsum_measure_ge_mul P
          (isStoppingTime_paCuSumStoppingTime M A b).measurable' (by omega : 0 < L)
    _ = (L : ℝ≥0∞) * (P {ω | ((0 * L : ℕ) : WithTop ℕ) ≤ τ ω} +
          ∑' r : ℕ, P {ω | (((r + 1) * L : ℕ) : WithTop ℕ) ≤ τ ω}) := by
        rw [tsum_eq_zero_add' CompleteLattice.summable]
    _ ≤ (L : ℝ≥0∞) * (1 + ∑' r : ℕ, (1 - q) ^ r) :=
        mul_le_mul_right (add_le_add (by simp) (tsum_le_tsum hge_le)) _
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top L)
        (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, tsum_geometric_lt_top.mpr h1q_lt⟩)

/-- Almost-sure finiteness of `paCuSumStoppingTime M A b` under `M.postLaw ν A_set`. -/
theorem ae_paCuSumStoppingTime_ne_top_postLaw (M : BanditQCDModel α K) [NeZero K]
    {v : ℝ} (hsub : HasSubgaussianLLR M v) (A : ControlPolicy α K) (ν : ℕ)
    (A_set : Finset (Fin K)) (b : ℝ) :
    ∀ᵐ ω ∂(M.postLaw ν A_set), paCuSumStoppingTime M A b ω ≠ ⊤ :=
  (isStoppingTime_paCuSumStoppingTime M A b).ae_ne_top_of_lintegral_toENNReal_ne_top
    (lintegral_paCuSumStoppingTime_lt_top M hsub A ν A_set b).ne

/-- Integrability of `delayRV (paCuSumStoppingTime M A b) ν` under `M.postLaw ν A_set`. -/
theorem integrable_delayRV_paCuSumStoppingTime_postLaw (M : BanditQCDModel α K) [NeZero K]
    {v : ℝ} (hsub : HasSubgaussianLLR M v) (A : ControlPolicy α K) (ν : ℕ)
    (A_set : Finset (Fin K)) (b : ℝ) :
    Integrable (delayRV (paCuSumStoppingTime M A b) ν) (M.postLaw ν A_set) := by
  let τ := paCuSumStoppingTime M A b
  have hm : Measurable (delayRV τ ν) :=
    measurable_delayRV (isStoppingTime_paCuSumStoppingTime M A b).measurable' ν
  refine ⟨hm.stronglyMeasurable.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ (delayRV_nonneg τ ν))).mpr ?_⟩
  have hle : ∀ ω, ENNReal.ofReal (delayRV τ ν ω) ≤ ENat.toENNReal (τ ω) := by
    intro ω; cases h : τ ω with
    | top => exact le_top
    | coe k =>
      rw [delayRV_of_coe ν h, ENNReal.ofReal_natCast]
      calc ((k - ν : ℕ) : ℝ≥0∞) ≤ (k : ℝ≥0∞) := Nat.cast_le.mpr (Nat.sub_le k ν)
        _ = ENat.toENNReal (k : WithTop ℕ) := (ENat.toENNReal_coe k).symm
  exact (lintegral_mono hle).trans_lt (lintegral_paCuSumStoppingTime_lt_top M hsub A ν A_set b)

private lemma integral_shiftSample_postLaw (M : BanditQCDModel α K) (ν ℓ : ℕ) (hνℓ : ν ≤ ℓ)
    (A_set : Finset (Fin K)) {f : SampleSpace α K → ℝ} (hf : Measurable f) :
    ∫ ω, f (shiftSample ℓ ω) ∂(M.postLaw ν A_set) = ∫ ω, f ω ∂(M.postLaw 0 A_set) := by
  have hmap : (M.postLaw ν A_set).map (shiftSample ℓ) = M.postLaw 0 A_set :=
    map_shiftSample_postLaw M hνℓ A_set
  rw [← integral_map (measurable_shiftSample ℓ).aemeasurable (hmap ▸ hf.aestronglyMeasurable),
    hmap]

/-- Conditional expectation invariance under `shiftSample ℓ` for post-change laws when
`ν ≤ ℓ`. -/
theorem condExp_shiftSample_eq (M : BanditQCDModel α K) (ν ℓ : ℕ) (hνℓ : ν ≤ ℓ)
    (A_set : Finset (Fin K)) {f : SampleSpace α K → ℝ} (hf : Measurable f)
    {m₀ : MeasurableSpace (SampleSpace α K)} (hm : m₀ ≤ fullFiltration α K ℓ) :
    (M.postLaw ν A_set)[fun ω ↦ f (shiftSample ℓ ω) | m₀] =ᵐ[M.postLaw ν A_set]
      fun _ ↦ ∫ ω, f ω ∂(M.postLaw 0 A_set) := by
  let P := M.postLaw ν A_set
  have hind : Indep (MeasurableSpace.comap (shiftSample ℓ) MeasurableSpace.pi) m₀ P :=
    indep_of_indep_of_le_right (indep_shiftSample_fullFiltration_postLaw M ν A_set ℓ) hm
  have hf_sm : StronglyMeasurable[MeasurableSpace.comap (shiftSample ℓ) MeasurableSpace.pi]
      (fun ω ↦ f (shiftSample ℓ ω)) :=
    (hf.comp (comap_measurable (shiftSample ℓ))).stronglyMeasurable
  refine (condExp_indep_eq (Measurable.comap_le (measurable_shiftSample ℓ))
    (hm.trans ((fullFiltration α K).le ℓ)) hf_sm hind).trans ?_
  rw [integral_shiftSample_postLaw M ν ℓ hνℓ A_set hf]

/-- **Lemma 3 (`lem:nu_to_one_PA`)**: for `1 ≤ W`, `0 < b`, and any change-point `ν`, the
conditional expected detection delay of `PA-UCB-CuSum` given `A.filtration ν` is almost surely
bounded above by `W + E_{0, A_set}[delayRV T 0]`. -/
theorem lemma3_condExp_delay_le [NeZero K] {M : BanditQCDModel α K} {v : ℝ}
    (hsub : HasSubgaussianLLR M v) {W : ℕ} (hW : 1 ≤ W) {b : ℝ} (hb : 0 < b)
    {A_set : Finset (Fin K)} (_hA : A_set.Nonempty) (ν : ℕ) :
    let A := paUcbCuSumPolicy M v W
    let T := paCuSumStoppingTime M A b
    (M.postLaw ν A_set)[delayRV T ν | A.filtration ν] ≤ᵐ[M.postLaw ν A_set]
      fun _ ↦ (W : ℝ) + ∫ ω, delayRV T 0 ω ∂(M.postLaw 0 A_set) := by
  intro A T
  let P := M.postLaw ν A_set; let q := (ν + W - 1) / W; let ℓ := q * W
  have hνℓ : ν ≤ ℓ := by
    have hdiv := Nat.div_add_mod (ν + W - 1) W
    have hmod := Nat.mod_lt (ν + W - 1) (by omega : 0 < W)
    have hmul : W * ((ν + W - 1) / W) = ℓ := Nat.mul_comm _ _
    omega
  have hℓν_le : ℓ - ν ≤ W := by
    have hle : ℓ ≤ ν + W - 1 := Nat.div_mul_le_self (ν + W - 1) W; omega
  let Z : SampleSpace α K → ℝ := fun ω ↦ delayRV T 0 (shiftSample ℓ ω)
  have hd0_meas : Measurable (delayRV T 0) :=
    measurable_delayRV (isStoppingTime_paCuSumStoppingTime M A b).measurable' 0
  have hd0_int : Integrable (delayRV T 0) (M.postLaw 0 A_set) :=
    integrable_delayRV_paCuSumStoppingTime_postLaw M hsub A 0 A_set b
  have hmap : P.map (shiftSample ℓ) = M.postLaw 0 A_set := map_shiftSample_postLaw M hνℓ A_set
  have hd0_aem : AEStronglyMeasurable (delayRV T 0) (P.map (shiftSample ℓ)) := by
    rw [hmap]; exact hd0_meas.aestronglyMeasurable
  have hZ_int : Integrable Z P :=
    (integrable_map_measure hd0_aem (measurable_shiftSample ℓ).aemeasurable).mp (by rwa [hmap])
  have hae_fin_shift : ∀ᵐ ω ∂P, T (shiftSample ℓ ω) ≠ ⊤ := by
    have hset : MeasurableSet {ω' : SampleSpace α K | T ω' ≠ ⊤} :=
      (isStoppingTime_paCuSumStoppingTime M A b).measurableSet_eq_top.compl
    have h1 : ∀ᵐ ω' ∂(P.map (shiftSample ℓ)), T ω' ≠ ⊤ := by
      rw [hmap]; exact ae_paCuSumStoppingTime_ne_top_postLaw M hsub A 0 A_set b
    exact (ae_map_iff (measurable_shiftSample ℓ).aemeasurable hset).mp h1
  have hpt_ae : delayRV T ν ≤ᵐ[P] fun ω ↦ (W : ℝ) + Z ω := by
    filter_upwards [hae_fin_shift] with ω hω
    let T_ℓ := paCuSumFromStoppingTime M A ℓ b
    have hle1 : T ω ≤ T_ℓ ω := paCuSumStoppingTime_le_paCuSumFromStoppingTime M A ℓ hb ω
    have hshift : T_ℓ ω = (ℓ : WithTop ℕ) + T (shiftSample ℓ ω) :=
      paCuSumFromStoppingTime_paUcbCuSumPolicy_shift M hW q b ω
    cases hm : T (shiftSample ℓ ω) with
    | top => exact False.elim (hω hm)
    | coe m =>
      have hTℓ_coe : T_ℓ ω = ((ℓ + m : ℕ) : WithTop ℕ) := by
        rw [hshift, hm]; exact (Nat.cast_add ℓ m).symm
      have hd_le := delayRV_le_of_le (T := T) (ω := ω) (k := ℓ + m) ν (hle1.trans_eq hTℓ_coe)
      have hdZ : Z ω = (m : ℝ) := delayRV_of_coe 0 hm
      have hsub_eq : ℓ + m - ν = (ℓ - ν) + m := by omega
      rw [hsub_eq, Nat.cast_add] at hd_le
      have hW_cast : ((ℓ - ν : ℕ) : ℝ) ≤ (W : ℝ) := by exact_mod_cast hℓν_le
      linarith
  have hce_Z : P[Z | A.filtration ν] =ᵐ[P] fun _ ↦ ∫ ω, delayRV T 0 ω ∂(M.postLaw 0 A_set) :=
    condExp_shiftSample_eq M ν ℓ hνℓ A_set hd0_meas
      ((A.filtration_le_fullFiltration ν).trans ((fullFiltration α K).mono hνℓ))
  have hd_int : Integrable (delayRV T ν) P :=
    integrable_delayRV_paCuSumStoppingTime_postLaw M hsub A ν A_set b
  have hW_int : Integrable (fun _ : SampleSpace α K ↦ (W : ℝ)) P := integrable_const _
  filter_upwards [condExp_mono hd_int (hW_int.add hZ_int) hpt_ae,
    condExp_add hW_int hZ_int (A.filtration ν), hce_Z] with ω hmono hadd hce
  rw [hadd, Pi.add_apply, condExp_const (A.filtration.le ν), hce] at hmono; exact hmono

/-- Worst-case average detection delay (`WADD`) upper bound in terms of change-point `0`
expected delay: `M.wadd A_set A T ≤ ENNReal.ofReal (W + E_{0, A_set}[delayRV T 0])`. -/
theorem wadd_paCuSum_le_add_delay_zero [NeZero K] {M : BanditQCDModel α K} {v : ℝ}
    (hsub : HasSubgaussianLLR M v) {W : ℕ} (hW : 1 ≤ W) {b : ℝ} (hb : 0 < b)
    {A_set : Finset (Fin K)} (hA : A_set.Nonempty) :
    let A := paUcbCuSumPolicy M v W
    let T := paCuSumStoppingTime M A b
    M.wadd A_set A T ≤
      ENNReal.ofReal ((W : ℝ) + ∫ ω, delayRV T 0 ω ∂(M.postLaw 0 A_set)) := by
  intro A T
  exact M.wadd_le_ofReal_of_condExp_le A_set A T
    (fun ν ↦ ae_paCuSumStoppingTime_ne_top_postLaw M hsub A ν A_set b)
    (fun ν ↦ integrable_delayRV_paCuSumStoppingTime_postLaw M hsub A ν A_set b)
    ((W : ℝ) + ∫ ω, delayRV T 0 ω ∂(M.postLaw 0 A_set))
    (fun ν ↦ lemma3_condExp_delay_le hsub hW hb hA ν)

end Lemma3Reduction

end Papers.arxiv_2603_28563
