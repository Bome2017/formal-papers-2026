module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adway Girish, Andreina Patrizia Motter, and Emre Telatar, "Tail Exponents of Conditional Guesswork
via the Method of Types", arXiv:2608.17949 (v1), https://arxiv.org/abs/2608.17949. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_17949.InformationMeasures
public import Papers.arxiv_2608_17949.CondTiltedCalculus

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Password Guessing Model, Small-Rate Conditional Min-Entropy Limit, and Benchmark

Formalization of Section 4 ("Application to password guessing") of Girish–Motter–Telatar
(`arXiv:2608.17949v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
conditional min-entropy `condMinEntropy2`, small-rate limits ($\lambda \to \infty$ and
$\eta \to 0^+$), the Zipf source and $m$-ary erasure channel `zipfErasureJointPMF`, and the sharp
lockout benchmark ($m = 100$, $s = 4/5$, $\epsilon = 1/2$, $\delta = 10^{-6}$,
$E \in (0.83, 0.84)$, $\lceil \log_2(10^6) / E \rceil = 24$).
-/

public section
noncomputable section

open Filter
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_17949

/-! ### 1. Conditional min-entropy -/

section ConditionalMinEntropy
variable {α β : Type*} [Fintype α] [Nonempty α]

/-- Maximum point probability $\max_{x \in \alpha} P(x)$ of `P : PMF α`. -/
def maxPMFProb (P : PMF α) : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun x : α ↦ (P x).toReal)
/-- Definitional unfolding of `maxPMFProb`. -/
lemma maxPMFProb_def (P : PMF α) :
    maxPMFProb P = Finset.univ.sup' Finset.univ_nonempty (fun x : α ↦ (P x).toReal) := by rfl
/-- Every point mass `(P x).toReal` is bounded above by `maxPMFProb P`. -/
theorem le_maxPMFProb (P : PMF α) (x : α) : (P x).toReal ≤ maxPMFProb P :=
  Finset.le_sup' (fun x : α ↦ (P x).toReal) (Finset.mem_univ x)
/-- Upper-bound characterization of `maxPMFProb P`. -/
@[simp, grind =] theorem maxPMFProb_le_iff {P : PMF α} {c : ℝ} :
    maxPMFProb P ≤ c ↔ ∀ x : α, (P x).toReal ≤ c := by simp [maxPMFProb_def]
/-- There exists an element `x₀ : α` attaining `maxPMFProb P`. -/
theorem exists_eq_maxPMFProb (P : PMF α) : ∃ x₀ : α, (P x₀).toReal = maxPMFProb P :=
  let ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x : α ↦ (P x).toReal)
  ⟨x₀, hx₀.symm⟩
/-- The maximum point probability `maxPMFProb P` is strictly positive. -/
theorem maxPMFProb_pos (P : PMF α) : 0 < maxPMFProb P :=
  let ⟨x₀, hx₀⟩ := P.support_nonempty
  (ENNReal.toReal_pos ((P.mem_support_iff x₀).mp hx₀) (P.apply_ne_top x₀)).trans_le
    (le_maxPMFProb P x₀)
/-- The maximum point probability `maxPMFProb P` is at most $1$. -/
theorem maxPMFProb_le_one (P : PMF α) : maxPMFProb P ≤ 1 :=
  maxPMFProb_le_iff.mpr fun x ↦ (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
    (Finset.mem_univ x)).trans_eq P.sum_toReal_eq_one
/-- If `x₀` dominates `(P x).toReal` for all `x : α`, then `maxPMFProb P = (P x₀).toReal`. -/
theorem maxPMFProb_eq_of_isMax {P : PMF α} {x₀ : α}
    (hx₀ : ∀ x : α, (P x).toReal ≤ (P x₀).toReal) : maxPMFProb P = (P x₀).toReal :=
  le_antisymm (maxPMFProb_le_iff.mpr hx₀) (le_maxPMFProb P x₀)
/-- If `x₀` is a strict maximizer of `P` in `ℝ≥0∞`, then `maxPMFProb P = (P x₀).toReal`. -/
theorem maxPMFProb_eq_of_unique_max {P : PMF α} {x₀ : α}
    (hx₀ : ∀ x : α, x ≠ x₀ → P x < P x₀) : maxPMFProb P = (P x₀).toReal :=
  maxPMFProb_eq_of_isMax fun x ↦ (eq_or_ne x x₀).elim (fun h ↦ h ▸ le_rfl)
    fun h ↦ ENNReal.toReal_mono (P.apply_ne_top x₀) (hx₀ x h).le
/-- The maximum point probability of a Dirac point mass `PMF.pure a` equals $1$. -/
@[simp, grind =] theorem maxPMFProb_pure (a : α) : maxPMFProb (PMF.pure a) = 1 :=
  le_antisymm (maxPMFProb_le_one _)
    (by have h := le_maxPMFProb (PMF.pure a) a; rwa [PMF.pure_apply_self, ENNReal.toReal_one] at h)

variable [Fintype β]

/-- Base-2 conditional min-entropy
$H_\infty(X \mid Y) = -\log_2 (\sum_{y \in \beta} P_Y(y) \max_{x \in \alpha} W(x \mid y))$. -/
def condMinEntropy2 (P_Y : PMF β) (W : β → PMF α) : ℝ :=
  -Real.logb 2 (∑ y : β, (P_Y y).toReal * maxPMFProb (W y))
/-- Definitional unfolding of `condMinEntropy2`. -/
lemma condMinEntropy2_def (P_Y : PMF β) (W : β → PMF α) :
    condMinEntropy2 P_Y W = -Real.logb 2 (∑ y : β, (P_Y y).toReal * maxPMFProb (W y)) := by rfl
/-- The optimal average conditional guessing success probability is strictly positive. -/
theorem sum_mul_maxPMFProb_pos (P_Y : PMF β) (W : β → PMF α) :
    0 < ∑ y : β, (P_Y y).toReal * maxPMFProb (W y) :=
  let ⟨y₀, hy₀⟩ := P_Y.support_nonempty
  (mul_pos (ENNReal.toReal_pos ((P_Y.mem_support_iff y₀).mp hy₀) (P_Y.apply_ne_top y₀))
    (maxPMFProb_pos (W y₀))).trans_le (Finset.single_le_sum (fun y _ ↦
      mul_nonneg ENNReal.toReal_nonneg (maxPMFProb_pos (W y)).le) (Finset.mem_univ y₀))
/-- The optimal average conditional guessing success probability is at most $1$. -/
theorem sum_mul_maxPMFProb_le_one (P_Y : PMF β) (W : β → PMF α) :
    ∑ y : β, (P_Y y).toReal * maxPMFProb (W y) ≤ 1 :=
  (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (maxPMFProb_le_one (W y))
    ENNReal.toReal_nonneg).trans_eq (by simp [P_Y.sum_toReal_eq_one])
/-- Base-2 conditional min-entropy `condMinEntropy2 P_Y W` is nonnegative. -/
theorem condMinEntropy2_nonneg (P_Y : PMF β) (W : β → PMF α) : 0 ≤ condMinEntropy2 P_Y W :=
  neg_nonneg.mpr (Real.logb_nonpos one_lt_two (sum_mul_maxPMFProb_pos P_Y W).le
    (sum_mul_maxPMFProb_le_one P_Y W))

end ConditionalMinEntropy

/-! ### 2. Small-rate asymptotics ($\lambda \to \infty$ and $\eta \to 0^+$) -/

section SmallRateAsymptotics
variable {α β : Type*} [Fintype α] [Nonempty α]

/-- As $\lambda \to \infty$, $(\sum_x P(x)^\lambda)^{1/\lambda} \to \max_x P(x)$. -/
theorem tendsto_tiltPartitionPMF_rpow_inv_atTop (P : PMF α) :
    Tendsto (fun lam : ℝ ↦ (tiltPartitionPMF P lam) ^ (1 / lam))
      atTop (nhds (maxPMFProb P)) := by
  obtain ⟨x₀, hx₀⟩ := exists_eq_maxPMFProb P; have hM := maxPMFProb_pos P
  have hc : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc0 : Tendsto (fun lam : ℝ ↦ (Fintype.card α : ℝ) ^ (1 / lam)) atTop (nhds 1) := by
    have h := (ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl hc.ne') :
      ContinuousAt (fun t : ℝ ↦ (Fintype.card α : ℝ) ^ t) 0).tendsto.comp
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    rwa [Real.rpow_zero] at h
  have hinv : ∀ lam : ℝ, 0 < lam → (maxPMFProb P ^ lam) ^ (1 / lam) = maxPMFProb P :=
    fun lam hlam ↦ by rw [← Real.rpow_mul hM.le, mul_one_div_cancel hlam.ne', Real.rpow_one]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [one_mul] using hc0.mul_const (maxPMFProb P))
    (eventually_gt_atTop (0 : ℝ) |>.mono fun lam hlam ↦ (hinv lam hlam).symm.trans_le
      (Real.rpow_le_rpow (Real.rpow_nonneg hM.le lam) (by
        rw [← hx₀, tiltPartitionPMF_def]
        exact Finset.single_le_sum (fun x _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg lam)
          (Finset.mem_univ x₀)) (one_div_pos.mpr hlam).le))
    (eventually_gt_atTop (0 : ℝ) |>.mono fun lam hlam ↦ by
      have hle : tiltPartitionPMF P lam ≤ (Fintype.card α : ℝ) * maxPMFProb P ^ lam := by
        rw [tiltPartitionPMF_def]
        exact (Finset.sum_le_sum fun x _ ↦
          Real.rpow_le_rpow ENNReal.toReal_nonneg (le_maxPMFProb P x) hlam.le).trans_eq (by simp)
      exact (Real.rpow_le_rpow (tiltPartitionPMF_pos P lam).le hle
        (one_div_pos.mpr hlam).le).trans_eq (by
          rw [Real.mul_rpow hc.le (Real.rpow_nonneg hM.le lam), hinv lam hlam]))

variable [Fintype β]

/-- As $\lambda \to \infty$, $Z_Y(P_Y, W, \lambda) \to \sum_y P_Y(y) \max_x W(x \mid y)$. -/
theorem tendsto_tiltedMarginalPartitionPMF_atTop (P_Y : PMF β) (W : β → PMF α) :
    Tendsto (fun lam : ℝ ↦ tiltedMarginalPartitionPMF P_Y W lam)
      atTop (nhds (∑ y : β, (P_Y y).toReal * maxPMFProb (W y))) := by
  classical
  simp_rw [tiltedMarginalPartitionPMF_def]
  suffices ∀ s : Finset β, Tendsto (fun lam : ℝ ↦ ∑ y ∈ s,
      (P_Y y).toReal * (tiltPartitionPMF (W y) lam) ^ (1 / lam))
      atTop (nhds (∑ y ∈ s, (P_Y y).toReal * maxPMFProb (W y))) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert y s hy ih =>
    simp_rw [Finset.sum_insert hy]
    exact ((tendsto_tiltPartitionPMF_rpow_inv_atTop (W y)).const_mul (P_Y y).toReal).add ih

/-- Small-rate KL limit $D(Q_{Y, \lambda} W^{(\lambda)} \Vert P_Y W) \to H_\infty(X \mid Y)$. -/
theorem tendsto_pmfKLDiv2_jointTiltedPMF_atTop_of_unique_max (P_Y : PMF β) {W : β → PMF α}
    (huniq : ∀ y, ∃ x₀, ∀ x ≠ x₀, W y x < W y x₀) :
    Tendsto (fun lam : ℝ ↦ pmfKLDiv2 (jointTiltedPMF P_Y W lam) (jointOfCondPMF P_Y W))
      atTop (nhds (condMinEntropy2 P_Y W)) := by
  have hcoef : Tendsto (fun lam : ℝ ↦ (1 - lam) / lam) atTop (nhds (-1)) :=
    (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).sub_const (1 : ℝ) :
      Tendsto (fun lam : ℝ ↦ 1 / lam - 1) atTop (nhds (-1))).congr'
      (eventually_gt_atTop (0 : ℝ) |>.mono fun lam hlam ↦ by field_simp [hlam.ne'])
  have hlog : Tendsto (fun lam : ℝ ↦ Real.logb 2 (tiltedMarginalPartitionPMF P_Y W lam))
      atTop (nhds (Real.logb 2 (∑ y : β, (P_Y y).toReal * maxPMFProb (W y)))) :=
    (ContinuousAt.tendsto (ContinuousAt.div_const
      (Real.continuousAt_log (sum_mul_maxPMFProb_pos P_Y W).ne') (Real.log 2))).comp
      (tendsto_tiltedMarginalPartitionPMF_atTop P_Y W)
  have hdiff := (hcoef.mul (tendsto_condEntropy2_jointTiltedPMF_atTop P_Y huniq)).sub hlog
  rw [mul_zero, zero_sub, ← condMinEntropy2_def] at hdiff
  exact hdiff.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun lam hlam ↦
    (pmfKLDiv2_jointTiltedPMF_eq P_Y W hlam.ne').symm)

private lemma condEntropy2_le_maxFiberLogSupportCard [Nonempty β] (P_XY : PMF (α × β)) :
    condEntropy2 P_XY ≤ maxFiberLogSupportCard (condXGivenYPMF P_XY) := by
  rw [condEntropy2_def, maxFiberLogSupportCard_def]
  calc ∑ y : β, ((P_XY.map Prod.snd) y).toReal * pmfEntropy2 (condXGivenYPMF P_XY y) ≤
        ∑ y : β, ((P_XY.map Prod.snd) y).toReal * Finset.univ.sup' Finset.univ_nonempty
          (fun y' : β ↦ Real.logb 2 (pmfSupportCard (condXGivenYPMF P_XY y'))) :=
      Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
        ((pmfEntropy2_le_logb_supportCard _).trans (Finset.le_sup'
          (f := fun y' : β ↦ Real.logb 2 (pmfSupportCard (condXGivenYPMF P_XY y')))
          (Finset.mem_univ y))) ENNReal.toReal_nonneg
    _ = _ := by rw [← Finset.sum_mul, (P_XY.map Prod.snd).sum_toReal_eq_one, one_mul]

/-- Small-rate limit $\lim_{\eta \to 0^+} e_{X \mid Y}^{<}(\eta) = H_\infty(X \mid Y)$. -/
theorem tendsto_condGuessworkExpLt_nhdsWithin_zero [Nonempty β] (P_XY : PMF (α × β))
    (hPY : ∀ y, (P_XY.map Prod.snd) y ≠ 0)
    (huniq : ∀ y, ∃ x₀, ∀ x ≠ x₀, condXGivenYPMF P_XY y x < condXGivenYPMF P_XY y x₀)
    (hpos : 0 < condEntropy2 P_XY) :
    Tendsto (fun eta : ℝ ↦ condGuessworkExpLt P_XY eta) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (condMinEntropy2 (P_XY.map Prod.snd) (condXGivenYPMF P_XY))) := by
  set P_Y := P_XY.map Prod.snd; set W := condXGivenYPMF P_XY
  have hstrict := strictAntiOn_condEntropy2_jointTiltedPMF_of_unique_max hPY huniq
    (hpos.trans_le (condEntropy2_le_maxFiberLogSupportCard P_XY))
  have hlim_lam := tendsto_pmfKLDiv2_jointTiltedPMF_atTop_of_unique_max P_Y huniq
  dsimp only [P_Y, W] at hlim_lam; rw [jointOfCondPMF_snd_condXGivenYPMF] at hlim_lam
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim_lam.eventually (Metric.ball_mem_nhds _ hε))
  let M₀ : ℝ := max M 1; have hM₀ : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine ⟨min (condEntropy2 P_XY) (condEntropy2 (jointTiltedPMF P_Y W M₀)),
    lt_min hpos ((condEntropy2_nonneg _).trans_lt (hstrict hM₀ (Set.mem_Ioi.mpr (by linarith))
      (lt_add_one M₀) : condEntropy2 (jointTiltedPMF P_Y W (M₀ + 1)) <
        condEntropy2 (jointTiltedPMF P_Y W M₀))), fun {eta} heta_mem hdist ↦ ?_⟩
  have heta : 0 < eta := Set.mem_Ioi.mp heta_mem
  have heta_lt : eta < min (condEntropy2 P_XY) (condEntropy2 (jointTiltedPMF P_Y W M₀)) := by
    simpa [Real.dist_eq, abs_of_pos heta] using hdist
  have heta_H := heta_lt.trans_le (min_le_left _ _)
  obtain ⟨lam, ⟨hlam, hlam_eq⟩, _⟩ := existsUnique_pos_condEntropy2_jointTiltedPMF_eq
    hPY huniq heta (heta_H.trans_le (condEntropy2_le_maxFiberLogSupportCard P_XY))
  have hM₀_le : M₀ ≤ lam := by
    by_contra! hlt
    exact not_le_of_gt (heta_lt.trans_le (min_le_right _ _))
      ((hstrict hlam hM₀ hlt).le.trans_eq hlam_eq)
  rw [condGuessworkExpLt_eq P_XY hlam hlam_eq, ite_eq_left_iff.mpr fun h ↦ (h heta_H).elim]
  exact hM lam ((le_max_left M 1).trans hM₀_le)

end SmallRateAsymptotics

/-! ### 3. Zipf source and $m$-ary erasure channel model -/

section ZipfAndErasure

/-- Normalization constant $Z_{\mathrm{Zipf}}(m, s) = \sum_{i = 1}^m i^{-s}$ on `Fin m`. -/
def zipfPartition (m : ℕ) (s : ℝ) : ℝ := ∑ i : Fin m, ((i.1 : ℝ) + 1) ^ (-s)
/-- Definitional unfolding of `zipfPartition`. -/
lemma zipfPartition_def (m : ℕ) (s : ℝ) :
    zipfPartition m s = ∑ i : Fin m, ((i.1 : ℝ) + 1) ^ (-s) := by rfl
private lemma cast_add_one_pos {m : ℕ} (i : Fin m) : 0 < (i.1 : ℝ) + 1 :=
  add_pos_of_nonneg_of_pos (Nat.cast_nonneg i.1) zero_lt_one
/-- For `m ≠ 0`, `zipfPartition m s` is at least $1$. -/
theorem one_le_zipfPartition (m : ℕ) [NeZero m] (s : ℝ) : 1 ≤ zipfPartition m s := by
  rw [zipfPartition_def]
  exact (show (1 : ℝ) = (((0 : Fin m).1 : ℝ) + 1) ^ (-s) by simp).trans_le
    (Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (cast_add_one_pos i).le _)
      (Finset.mem_univ 0))
/-- For `m ≠ 0`, `zipfPartition m s` is strictly positive. -/
theorem zipfPartition_pos (m : ℕ) [NeZero m] (s : ℝ) : 0 < zipfPartition m s :=
  zero_lt_one.trans_le (one_le_zipfPartition m s)
/-- For $m \ge 2$, `zipfPartition m s` is strictly greater than $1$. -/
theorem one_lt_zipfPartition {m : ℕ} (hm : 2 ≤ m) (s : ℝ) : 1 < zipfPartition m s := by
  rw [zipfPartition_def]
  let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩
  have hle := Finset.sum_le_univ_sum_of_nonneg (s := ({i0, i1} : Finset (Fin m)))
    (fun i : Fin m ↦ Real.rpow_nonneg (cast_add_one_pos i).le (-s))
  rw [Finset.sum_pair (Fin.ne_of_val_ne (by norm_num [i0, i1]))] at hle
  have hi0 : ((i0.1 : ℝ) + 1) ^ (-s) = 1 := by simp [i0]
  have hi1 : 0 < ((i1.1 : ℝ) + 1) ^ (-s) := Real.rpow_pos_of_pos (cast_add_one_pos i1) (-s)
  linarith

/-- Zipf PMF $P_X(i) = (i + 1)^{-s} / Z_{\mathrm{Zipf}}(m, s)$ on `Fin m`. -/
def zipfPMF (m : ℕ) [NeZero m] (s : ℝ) : PMF (Fin m) :=
  PMF.ofFintype (fun i : Fin m ↦ ENNReal.ofReal (((i.1 : ℝ) + 1) ^ (-s) / zipfPartition m s))
    (by rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ div_nonneg (Real.rpow_nonneg
        (cast_add_one_pos i).le (-s)) (zipfPartition_pos m s).le, ← Finset.sum_div,
        ← zipfPartition_def, div_self (zipfPartition_pos m s).ne', ENNReal.ofReal_one])
/-- Pointwise evaluation of `zipfPMF m s` at `i : Fin m`. -/
@[simp, grind =] lemma zipfPMF_apply (m : ℕ) [NeZero m] (s : ℝ) (i : Fin m) :
    zipfPMF m s i = ENNReal.ofReal (((i.1 : ℝ) + 1) ^ (-s) / zipfPartition m s) := by rfl
/-- Definitional unfolding of `zipfPMF`. -/
lemma zipfPMF_def (m : ℕ) [NeZero m] (s : ℝ) : ∀ i : Fin m,
    zipfPMF m s i = ENNReal.ofReal (((i.1 : ℝ) + 1) ^ (-s) / zipfPartition m s) := zipfPMF_apply m s
/-- Real-valued pointwise evaluation of `zipfPMF m s` at `i : Fin m`. -/
@[grind =] lemma toReal_zipfPMF_apply (m : ℕ) [NeZero m] (s : ℝ) (i : Fin m) :
    (zipfPMF m s i).toReal = ((i.1 : ℝ) + 1) ^ (-s) / zipfPartition m s :=
  ENNReal.toReal_ofReal
    (div_nonneg (Real.rpow_nonneg (cast_add_one_pos i).le (-s)) (zipfPartition_pos m s).le)
/-- The Zipf distribution `zipfPMF m s` has full support on `Fin m`. -/
theorem zipfPMF_apply_ne_zero (m : ℕ) [NeZero m] (s : ℝ) (i : Fin m) : zipfPMF m s i ≠ 0 := by
  rw [zipfPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact div_pos (Real.rpow_pos_of_pos (cast_add_one_pos i) (-s)) (zipfPartition_pos m s)
/-- For $s > 0$, `0 : Fin m` is the unique strict maximizer of `zipfPMF m s`. -/
theorem zipfPMF_lt_zero_of_ne (m : ℕ) [NeZero m] {s : ℝ} (hs : 0 < s) {i : Fin m}
    (hi : i ≠ 0) : zipfPMF m s i < zipfPMF m s 0 := by
  rw [zipfPMF_apply, zipfPMF_apply]
  refine (ENNReal.ofReal_lt_ofReal_iff (div_pos (by simp) (zipfPartition_pos m s))).mpr
    (div_lt_div_of_pos_right ?_ (zipfPartition_pos m s))
  have hi_pos : (0 : ℝ) < (i.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h))
  simpa using Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (neg_lt_zero.mpr hs)
/-- For $s > 0$, the maximum point mass of `zipfPMF m s` is $1 / Z_{\mathrm{Zipf}}(m, s)$. -/
@[simp, grind =] theorem maxPMFProb_zipfPMF (m : ℕ) [NeZero m] {s : ℝ} (hs : 0 < s) :
    maxPMFProb (zipfPMF m s) = 1 / zipfPartition m s := by
  rw [maxPMFProb_eq_of_unique_max (fun i hi ↦ zipfPMF_lt_zero_of_ne m hs hi), toReal_zipfPMF_apply]
  simp

section ErasureChannel

/-- $m$-ary erasure channel kernel $P_{Y \mid X}(\cdot \mid x)$ on `Option α`. -/
def erasureChannelPMF {α : Type*} (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : α) :
    PMF (Option α) :=
  ⟨fun y ↦ match y with
      | none => ENNReal.ofReal ε
      | some x' => @ite _ (x' = x) (Classical.propDecidable _) (ENNReal.ofReal (1 - ε)) 0,
    CompleteLattice.summable.hasSum_iff.2 <| by
      classical
      rw [tsum_eq_sum (s := ({none, some x} : Finset (Option α))) fun y hy ↦ by
        cases y with
        | none => simp at hy
        | some x' =>
          simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq,
            reduceCtorEq, false_or] at hy
          exact ite_eq_right_iff.mpr fun h ↦ (hy h).elim, Finset.sum_pair (by simp)]
      dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
        ← ENNReal.ofReal_add hε0 (sub_nonneg.mpr hε1), add_sub_cancel, ENNReal.ofReal_one]⟩
/-- Probability of erasure (`none`) under `erasureChannelPMF`. -/
@[simp, grind =] lemma erasureChannelPMF_apply_none {α : Type*} (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (x : α) : erasureChannelPMF ε hε0 hε1 x none = ENNReal.ofReal ε := by rfl
/-- Probability of faithful transmission (`some x` given `x`) under `erasureChannelPMF`. -/
@[simp, grind =] lemma erasureChannelPMF_apply_some_self {α : Type*} (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (x : α) : erasureChannelPMF ε hε0 hε1 x (some x) = ENNReal.ofReal (1 - ε) :=
  (@ite_eq_left_iff _ (x = x) (Classical.propDecidable _) _ _).mpr fun h ↦ (h rfl).elim
/-- Probability of receiving `some x'` with $x' \ne x$ under `erasureChannelPMF` is $0$. -/
@[simp, grind =] lemma erasureChannelPMF_apply_some_ne {α : Type*} (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) {x x' : α} (h : x' ≠ x) :
    erasureChannelPMF ε hε0 hε1 x (some x') = 0 :=
  (@ite_eq_right_iff _ (x' = x) (Classical.propDecidable _) _ _).mpr fun heq ↦ (h heq).elim
/-- Probability of receiving `some x'` given input `x` under `erasureChannelPMF`. -/
lemma erasureChannelPMF_apply_some {α : Type*} [DecidableEq α] (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (x x' : α) : erasureChannelPMF ε hε0 hε1 x (some x') =
      if x' = x then ENNReal.ofReal (1 - ε) else 0 := by by_cases h : x' = x <;> simp [h]

/-- Joint distribution $P_{XY}(x, y) = P_X(x) P_{Y \mid X}(y \mid x)$. -/
def sourceErasureJointPMF {α : Type*} (P_X : PMF α) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    PMF (α × Option α) :=
  ⟨fun z ↦ P_X z.1 * erasureChannelPMF ε hε0 hε1 z.1 z.2,
    CompleteLattice.summable.hasSum_iff.2 <| by
      rw [_root_.tsum_prod']; simp only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]⟩
/-- Pointwise evaluation of `sourceErasureJointPMF P_X ε hε0 hε1`. -/
@[simp, grind =] lemma sourceErasureJointPMF_apply {α : Type*} (P_X : PMF α) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (z : α × Option α) :
    sourceErasureJointPMF P_X ε hε0 hε1 z = P_X z.1 * erasureChannelPMF ε hε0 hε1 z.1 z.2 := by
  rfl
/-- The $Y$-marginal probability of `some x` under `sourceErasureJointPMF`. -/
@[grind =] theorem map_snd_sourceErasureJointPMF_some {α : Type*} (P_X : PMF α) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : α) :
    (sourceErasureJointPMF P_X ε hε0 hε1).map Prod.snd (some x) =
      P_X x * ENNReal.ofReal (1 - ε) := by
  classical
  rw [PMF.map_snd_apply, tsum_eq_single x] <;> simp_all [Ne.symm]
/-- The $Y$-marginal probability of `none` under `sourceErasureJointPMF` equals $\epsilon$. -/
@[grind =] theorem map_snd_sourceErasureJointPMF_none {α : Type*} (P_X : PMF α) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (sourceErasureJointPMF P_X ε hε0 hε1).map Prod.snd none = ENNReal.ofReal ε := by
  rw [PMF.map_snd_apply]; simp_rw [sourceErasureJointPMF_apply, erasureChannelPMF_apply_none,
    ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
/-- Under full source support and $0 < \epsilon < 1$, the $Y$-marginal has full support. -/
theorem map_snd_sourceErasureJointPMF_ne_zero {α : Type*} {P_X : PMF α} (hPX : ∀ x, P_X x ≠ 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (y : Option α) :
    (sourceErasureJointPMF P_X ε hε0.le hε1.le).map Prod.snd y ≠ 0 := by
  cases y with
  | none => rw [map_snd_sourceErasureJointPMF_none, ne_eq, ENNReal.ofReal_eq_zero,
    not_le]; exact hε0
  | some x => rw [map_snd_sourceErasureJointPMF_some]
              exact mul_ne_zero (hPX x) (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith)

section ConditionalPosterior
variable {α : Type*} [Fintype α] [Nonempty α]

/-- Conditioning `sourceErasureJointPMF` on `some x` yields `PMF.pure x`. -/
@[simp, grind =] theorem condXGivenYPMF_sourceErasureJointPMF_some {P_X : PMF α} {x : α}
    (hPXx : P_X x ≠ 0) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    condXGivenYPMF (sourceErasureJointPMF P_X ε hε0 hε1.le) (some x) = PMF.pure x := by
  classical
  have hy_prod : P_X x * ENNReal.ofReal (1 - ε) ≠ 0 :=
    mul_ne_zero hPXx (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith)
  ext x'
  rw [condXGivenYPMF_apply_of_ne_zero (by rwa [map_snd_sourceErasureJointPMF_some]),
    map_snd_sourceErasureJointPMF_some, sourceErasureJointPMF_apply,
    erasureChannelPMF_apply_some, PMF.pure_apply]
  by_cases h : x' = x
  · subst h; simp only [↓reduceIte]
    exact ENNReal.div_self hy_prod (ENNReal.mul_ne_top (P_X.apply_ne_top x') ENNReal.ofReal_ne_top)
  · simp [h, Ne.symm h]
/-- Conditioning `sourceErasureJointPMF` on `none` recovers the source `P_X`. -/
@[simp, grind =] theorem condXGivenYPMF_sourceErasureJointPMF_none (P_X : PMF α) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    condXGivenYPMF (sourceErasureJointPMF P_X ε hε0.le hε1) none = P_X := by
  have hy : (sourceErasureJointPMF P_X ε hε0.le hε1).map Prod.snd none ≠ 0 := by
    rw [map_snd_sourceErasureJointPMF_none, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hε0
  ext x
  rw [condXGivenYPMF_apply_of_ne_zero hy, map_snd_sourceErasureJointPMF_none,
    sourceErasureJointPMF_apply, erasureChannelPMF_apply_none, ENNReal.mul_div_cancel_right
      (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hε0) ENNReal.ofReal_ne_top]
/-- Closed-form conditional min-entropy for a full-support source over an erasure channel. -/
theorem condMinEntropy2_sourceErasureJointPMF {P_X : PMF α} (hPX : ∀ x, P_X x ≠ 0) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    condMinEntropy2 ((sourceErasureJointPMF P_X ε hε0.le hε1.le).map Prod.snd)
        (condXGivenYPMF (sourceErasureJointPMF P_X ε hε0.le hε1.le)) =
      -Real.logb 2 ((1 - ε) + ε * maxPMFProb P_X) := by
  rw [condMinEntropy2_def, Fintype.sum_option, map_snd_sourceErasureJointPMF_none,
    condXGivenYPMF_sourceErasureJointPMF_none P_X hε0 hε1.le, ENNReal.toReal_ofReal hε0.le]
  have hterm : ∀ x : α, ((sourceErasureJointPMF P_X ε hε0.le hε1.le).map Prod.snd (some x)).toReal *
      maxPMFProb (condXGivenYPMF (sourceErasureJointPMF P_X ε hε0.le hε1.le) (some x)) =
        (P_X x).toReal * (1 - ε) := fun x ↦ by
    rw [map_snd_sourceErasureJointPMF_some, condXGivenYPMF_sourceErasureJointPMF_some (hPX x) hε0.le
      hε1, maxPMFProb_pure, mul_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  simp_rw [hterm, ← Finset.sum_mul, P_X.sum_toReal_eq_one, one_mul, add_comm]

end ConditionalPosterior
end ErasureChannel

/-- Joint distribution of an $m$-ary Zipf source passed through an $m$-ary erasure channel. -/
def zipfErasureJointPMF (m : ℕ) [NeZero m] (s ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    PMF (Fin m × Option (Fin m)) := sourceErasureJointPMF (zipfPMF m s) ε hε0 hε1
/-- Definitional unfolding of `zipfErasureJointPMF`. -/
lemma zipfErasureJointPMF_def (m : ℕ) [NeZero m] (s ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    zipfErasureJointPMF m s ε hε0 hε1 = sourceErasureJointPMF (zipfPMF m s) ε hε0 hε1 := by rfl
/-- For $0 < \epsilon < 1$, the $Y$-marginal of `zipfErasureJointPMF` has full support. -/
theorem map_snd_zipfErasureJointPMF_ne_zero (m : ℕ) [NeZero m] (s : ℝ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (y : Option (Fin m)) :
    (zipfErasureJointPMF m s ε hε0.le hε1.le).map Prod.snd y ≠ 0 :=
  map_snd_sourceErasureJointPMF_ne_zero (zipfPMF_apply_ne_zero m s) hε0 hε1 y
/-- Optimal MAP guess `zipfErasureCondMax m y` for the Zipf–erasure channel. -/
def zipfErasureCondMax (m : ℕ) [NeZero m] : Option (Fin m) → Fin m | none => 0 | some x => x
/-- Definitional unfolding of `zipfErasureCondMax` at `none`. -/
@[simp, grind =] lemma zipfErasureCondMax_none (m : ℕ) [NeZero m] :
    zipfErasureCondMax m none = 0 := by rfl
/-- Definitional unfolding of `zipfErasureCondMax` at `some x`. -/
@[simp, grind =] lemma zipfErasureCondMax_some (m : ℕ) [NeZero m] (x : Fin m) :
    zipfErasureCondMax m (some x) = x := by rfl
/-- Unique conditional maximizer of `zipfErasureJointPMF` for $s > 0$ and $0 < \epsilon < 1$. -/
theorem condXGivenYPMF_zipfErasureJointPMF_lt_of_ne (m : ℕ) [NeZero m] {s : ℝ} (hs : 0 < s)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (y : Option (Fin m)) {x : Fin m}
    (hx : x ≠ zipfErasureCondMax m y) :
    condXGivenYPMF (zipfErasureJointPMF m s ε hε0.le hε1.le) y x <
      condXGivenYPMF (zipfErasureJointPMF m s ε hε0.le hε1.le) y (zipfErasureCondMax m y) := by
  rw [zipfErasureJointPMF_def]; cases y with
  | none => rw [zipfErasureCondMax_none] at hx ⊢
            rw [condXGivenYPMF_sourceErasureJointPMF_none (zipfPMF m s) hε0 hε1.le]
            exact zipfPMF_lt_zero_of_ne m hs hx
  | some x₀ => rw [zipfErasureCondMax_some] at hx ⊢
               rw [condXGivenYPMF_sourceErasureJointPMF_some (zipfPMF_apply_ne_zero m s x₀) hε0.le
                 hε1, PMF.pure_apply_of_ne _ _ hx, PMF.pure_apply_self]; exact zero_lt_one
/-- Closed-form conditional min-entropy of the Zipf source over an $m$-ary erasure channel. -/
theorem condMinEntropy2_zipfErasureJointPMF (m : ℕ) [NeZero m] {s : ℝ} (hs : 0 < s) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    condMinEntropy2 ((zipfErasureJointPMF m s ε hε0.le hε1.le).map Prod.snd)
        (condXGivenYPMF (zipfErasureJointPMF m s ε hε0.le hε1.le)) =
      -Real.logb 2 ((1 - ε) + ε / zipfPartition m s) := by
  rw [zipfErasureJointPMF_def, condMinEntropy2_sourceErasureJointPMF (zipfPMF_apply_ne_zero m s) hε0
    hε1, maxPMFProb_zipfPMF m hs, mul_one_div]
/-- Maximum fiber log-support cardinality equals $\log_2 m$ for $m \ge 2$. -/
theorem maxFiberLogSupportCard_zipfErasureJointPMF (m : ℕ) [NeZero m] (hm : 2 ≤ m) (s : ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    maxFiberLogSupportCard (condXGivenYPMF (zipfErasureJointPMF m s ε hε0.le hε1.le)) =
      Real.logb 2 m := by
  rw [maxFiberLogSupportCard_def, zipfErasureJointPMF_def]
  have hnone : Real.logb 2 (pmfSupportCard
      (condXGivenYPMF (sourceErasureJointPMF (zipfPMF m s) ε hε0.le hε1.le) none)) =
      Real.logb 2 m := by
    rw [condXGivenYPMF_sourceErasureJointPMF_none (zipfPMF m s) hε0 hε1.le,
      pmfSupportCard_eq_card (zipfPMF_apply_ne_zero m s), Fintype.card_fin]
  refine le_antisymm (Finset.sup'_le _ _ fun y _ ↦ ?_) (hnone ▸ Finset.le_sup' (f := fun
    y : Option (Fin m) ↦ Real.logb 2 (pmfSupportCard (condXGivenYPMF
      (sourceErasureJointPMF (zipfPMF m s) ε hε0.le hε1.le) y))) (Finset.mem_univ none))
  cases y with
  | none => exact hnone.le
  | some x =>
    rw [condXGivenYPMF_sourceErasureJointPMF_some (zipfPMF_apply_ne_zero m s x) hε0.le hε1]
    have hcard : pmfSupportCard (PMF.pure x) = 1 := by
      classical
      rw [pmfSupportCard_def, show Finset.univ.filter (fun x' : Fin m ↦
        PMF.pure x x' ≠ 0) = {x} from by ext x'; simp [PMF.pure_apply], Finset.card_singleton]
    rw [hcard, Nat.cast_one, Real.logb_one]
    exact Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ m))
/-- Small-rate KL divergence limit ($\lambda \to \infty$) for `zipfErasureJointPMF`. -/
theorem tendsto_pmfKLDiv2_jointTiltedPMF_zipfErasureJointPMF (m : ℕ) [NeZero m] {s : ℝ}
    (hs : 0 < s) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun lam : ℝ ↦ pmfKLDiv2 (jointTiltedPMF ((zipfErasureJointPMF m s ε hε0.le
        hε1.le).map Prod.snd) (condXGivenYPMF (zipfErasureJointPMF m s ε hε0.le hε1.le)) lam)
        (zipfErasureJointPMF m s ε hε0.le hε1.le))
      atTop (nhds (-Real.logb 2 ((1 - ε) + ε / zipfPartition m s))) := by
  have hlim := tendsto_pmfKLDiv2_jointTiltedPMF_atTop_of_unique_max
    ((zipfErasureJointPMF m s ε hε0.le hε1.le).map Prod.snd)
    (fun y ↦ ⟨zipfErasureCondMax m y,
      fun _ hx ↦ condXGivenYPMF_zipfErasureJointPMF_lt_of_ne m hs hε0 hε1 y hx⟩)
  rwa [jointOfCondPMF_snd_condXGivenYPMF, condMinEntropy2_zipfErasureJointPMF m hs hε0 hε1] at hlim
/-- Small-rate limit ($\eta \to 0^+$) of `condGuessworkExpLt` for `zipfErasureJointPMF`. -/
theorem tendsto_condGuessworkExpLt_zipfErasureJointPMF_nhdsWithin_zero (m : ℕ) [NeZero m]
    (hm : 2 ≤ m) {s : ℝ} (hs : 0 < s) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun eta : ℝ ↦ condGuessworkExpLt (zipfErasureJointPMF m s ε hε0.le hε1.le) eta)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Real.logb 2 ((1 - ε) + ε / zipfPartition m s))) := by
  set P := zipfErasureJointPMF m s ε hε0.le hε1.le
  have hcard : 2 ≤ pmfSupportCard (zipfPMF m s) := by
    rwa [pmfSupportCard_eq_card (zipfPMF_apply_ne_zero m s), Fintype.card_fin]
  have hcond_pos : 0 < condEntropy2 P := by
    rw [condEntropy2_def]
    have hnone_pos : 0 < ((P.map Prod.snd) none).toReal * pmfEntropy2 (condXGivenYPMF P none) := by
      rw [show P = sourceErasureJointPMF (zipfPMF m s) ε hε0.le hε1.le from rfl,
        map_snd_sourceErasureJointPMF_none, condXGivenYPMF_sourceErasureJointPMF_none (zipfPMF m s)
          hε0 hε1.le, ENNReal.toReal_ofReal hε0.le]
      exact mul_pos hε0 (pmfEntropy2_pos_and_lt_logb_supportCard_of_unique_max
        (fun _ hi ↦ zipfPMF_lt_zero_of_ne m hs hi) hcard).1
    exact hnone_pos.trans_le (Finset.single_le_sum
      (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (pmfEntropy2_nonneg _)) (Finset.mem_univ none))
  have hlim := tendsto_condGuessworkExpLt_nhdsWithin_zero P
    (map_snd_zipfErasureJointPMF_ne_zero m s hε0 hε1)
    (fun y ↦ ⟨zipfErasureCondMax m y,
      fun _ hx ↦ condXGivenYPMF_zipfErasureJointPMF_lt_of_ne m hs hε0 hε1 y hx⟩) hcond_pos
  rwa [condMinEntropy2_zipfErasureJointPMF m hs hε0 hε1] at hlim

end ZipfAndErasure

/-! ### 4. Password lockout sample-complexity threshold and sharp benchmark -/

section PasswordBenchmark

/-- Strict lockout threshold: $\log_2(1/\delta)/E < n$ implies $2^{-n E} < \delta$. -/
theorem rpow_neg_mul_lt_of_div_lt {δ E n : ℝ} (hδ0 : 0 < δ) (hE : 0 < E)
    (hn : Real.logb 2 (1 / δ) / E < n) : (2 : ℝ) ^ (-n * E) < δ := by
  have hmul := (div_lt_iff₀ hE).mp hn; rw [one_div, Real.logb_inv] at hmul
  exact ((Real.rpow_lt_rpow_left_iff one_lt_two).mpr (by linarith)).trans_eq
    (Real.rpow_logb zero_lt_two one_lt_two.ne' hδ0)
/-- Non-strict lockout threshold: $\log_2(1/\delta)/E \le n$ implies $2^{-n E} \le \delta$. -/
theorem rpow_neg_mul_le_of_div_le {δ E n : ℝ} (hδ0 : 0 < δ) (hE : 0 < E)
    (hn : Real.logb 2 (1 / δ) / E ≤ n) : (2 : ℝ) ^ (-n * E) ≤ δ := by
  have hmul := (div_le_iff₀ hE).mp hn; rw [one_div, Real.logb_inv] at hmul
  exact ((Real.rpow_le_rpow_left_iff one_lt_two).mpr (by linarith)).trans_eq
    (Real.rpow_logb zero_lt_two one_lt_two.ne' hδ0)
/-- Concrete benchmark exponent for $m = 100$, $s = 4/5$, and $\epsilon = 1/2$. -/
def passwordBenchmarkExp : ℝ :=
  -Real.logb 2 ((1 - (1 / 2 : ℝ)) + (1 / 2 : ℝ) / zipfPartition 100 (4 / 5 : ℝ))
/-- Definitional unfolding of `passwordBenchmarkExp`. -/
lemma passwordBenchmarkExp_def : passwordBenchmarkExp =
    -Real.logb 2 ((1 - (1 / 2 : ℝ)) + (1 / 2 : ℝ) / zipfPartition 100 (4 / 5 : ℝ)) := by rfl
/-- `passwordBenchmarkExp` equals the conditional min-entropy of the benchmark model. -/
theorem passwordBenchmarkExp_eq_condMinEntropy2 : passwordBenchmarkExp = condMinEntropy2
    ((zipfErasureJointPMF 100 (4 / 5) (1 / 2) (by norm_num) (by norm_num)).map Prod.snd)
    (condXGivenYPMF (zipfErasureJointPMF 100 (4 / 5) (1 / 2) (by norm_num) (by norm_num))) := by
  rw [passwordBenchmarkExp_def, condMinEntropy2_zipfErasureJointPMF 100
    (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
/-- `passwordBenchmarkExp` is strictly positive. -/
theorem passwordBenchmarkExp_pos : 0 < passwordBenchmarkExp := by
  rw [passwordBenchmarkExp_def, neg_pos]
  have hZ := one_lt_zipfPartition (by norm_num : 2 ≤ 100) (4 / 5 : ℝ)
  have hdiv_lt := div_lt_self (by norm_num : (0 : ℝ) < 1 / 2) hZ
  have hdiv_pos : 0 < (1 / 2 : ℝ) / zipfPartition 100 (4 / 5 : ℝ) :=
    div_pos (by norm_num) (zero_lt_one.trans hZ)
  exact Real.logb_neg one_lt_two (by linarith) (by linarith)
/-- `passwordBenchmarkExp` is strictly less than $1$ bit per symbol. -/
theorem passwordBenchmarkExp_lt_one : passwordBenchmarkExp < 1 := by
  rw [passwordBenchmarkExp_def]
  have hdiv_pos : 0 < (1 / 2 : ℝ) / zipfPartition 100 (4 / 5 : ℝ) :=
    div_pos (by norm_num) (zipfPartition_pos 100 (4 / 5 : ℝ))
  have hlog := Real.strictMonoOn_logb one_lt_two (Set.mem_Ioi.mpr (by norm_num))
    (Set.mem_Ioi.mpr (by linarith)) (show (2 : ℝ)⁻¹ <
      (1 - (1 / 2 : ℝ)) + (1 / 2 : ℝ) / zipfPartition 100 (4 / 5 : ℝ) by linarith)
  rw [Real.logb_inv, Real.logb_self_eq_one one_lt_two] at hlog; linarith

private def invFourFifths (n : ℕ) : ℝ := (n : ℝ) ^ (-(4 / 5 : ℝ))
private def oneFifth (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 5 : ℝ)
private lemma zipfPartition_100_eq_sum :
    zipfPartition 100 (4 / 5 : ℝ) = ∑ k ∈ Finset.range 100, invFourFifths (k + 1) := by
  rw [zipfPartition_def, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(4 / 5 : ℝ))) 100]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [invFourFifths, Nat.cast_add, Nat.cast_one]
private lemma oneFifth_pow_five (n : ℕ) : oneFifth n ^ 5 = (n : ℝ) := by
  rw [oneFifth, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 5 : ℝ)) 5,
    ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
private lemma invFourFifths_eq_pow_four_inv {n : ℕ} (hn : 0 < n) :
    invFourFifths n = ((oneFifth n) ^ 4)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact eq_inv_of_mul_eq_one_right (by
    rw [oneFifth, invFourFifths, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 5 : ℝ)) 4,
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]; norm_num)
private lemma invFourFifths_pow_five {n : ℕ} (hn : 0 < n) :
    invFourFifths n ^ 5 = ((n : ℝ) ^ 4)⁻¹ := by
  rw [invFourFifths_eq_pow_four_inv hn, inv_pow, ← pow_mul, mul_comm 4 5, pow_mul,
    oneFifth_pow_five]
private lemma pow5_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 5 < b ^ 5) : a < b :=
  (pow_lt_pow_iff_left₀ ha hb (by norm_num)).mp h
private lemma sum_range_shift (f : ℕ → ℝ) (a n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), f (j + a) = f a + ∑ j ∈ Finset.range n, f (j + (a + 1)) := by
  rw [Finset.sum_range_succ', add_comm, zero_add]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_assoc, Nat.add_comm 1 a]
private lemma oneFifth_step_bounds {n : ℕ} (hn : 0 < n) :
    invFourFifths (n + 1) < 5 * (oneFifth (n + 1) - oneFifth n) ∧
      5 * (oneFifth (n + 1) - oneFifth n) <
        (1 / 2 : ℝ) * (invFourFifths n + invFourFifths (n + 1)) := by
  let a := oneFifth (n + 1); let b := oneFifth n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hb : 0 < b := Real.rpow_pos_of_pos hn_pos _
  have hab : b < a :=
    Real.rpow_lt_rpow hn_pos.le (by exact_mod_cast Nat.lt_succ_self n) (by norm_num)
  have ha : 0 < a := hb.trans hab
  have hdiff5 : (a - b) * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) = 1 := by
    have ha5 : a ^ 5 = (n : ℝ) + 1 := by
      simpa [Nat.cast_add, Nat.cast_one] using oneFifth_pow_five (n + 1)
    nlinarith [ha5, oneFifth_pow_five n]
  rw [invFourFifths_eq_pow_four_inv hn, invFourFifths_eq_pow_four_inv (Nat.succ_pos n)]
  change (a ^ 4)⁻¹ < 5 * (a - b) ∧ 5 * (a - b) < (1 / 2 : ℝ) * ((b ^ 4)⁻¹ + (a ^ 4)⁻¹)
  refine ⟨?_, ?_⟩
  · have hsum4 : a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 < 5 * a ^ 4 := by
      have h3 : a ^ 3 * b < a ^ 4 := by nlinarith [pow_pos ha 3]
      have h2 : a ^ 2 * b ^ 2 < a ^ 4 := by nlinarith [pow_pos ha 2, sq_nonneg b]
      have h1 : a * b ^ 3 < a ^ 4 := by nlinarith [pow_pos ha 2, sq_nonneg b]
      have h0 : b ^ 4 < a ^ 4 := by nlinarith [sq_nonneg a, sq_nonneg b]
      linarith
    have := mul_lt_mul_of_pos_left hsum4 (sub_pos.mpr hab)
    rw [← one_div, div_lt_iff₀ (pow_pos ha 4)]; linarith [hdiff5]
  · have h1 : 0 < (a ^ 2 - b ^ 2) ^ 2 := sq_pos_of_pos (sub_pos.mpr (by nlinarith))
    have h2 : 0 ≤ a * b * (a - b) ^ 2 := mul_nonneg (mul_pos ha hb).le (sq_nonneg _)
    have hprod : 10 * a ^ 4 * b ^ 4 <
        (a ^ 4 + b ^ 4) * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) := by
      nlinarith [mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hb)]
    have hmul : 10 * (a - b) * a ^ 4 * b ^ 4 < a ^ 4 + b ^ 4 := by
      have h3 := mul_lt_mul_of_pos_left hprod (sub_pos.mpr hab)
      rw [show (a - b) * ((a ^ 4 + b ^ 4) * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 +
        b ^ 4)) = (a ^ 4 + b ^ 4) * ((a - b) * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 +
        b ^ 4)) by ring, hdiff5, mul_one] at h3; linarith
    rw [show (1 / 2 : ℝ) * ((b ^ 4)⁻¹ + (a ^ 4)⁻¹) = (a ^ 4 + b ^ 4) / (2 * a ^ 4 * b ^ 4) by
      field_simp [ha.ne', hb.ne'], lt_div_iff₀ (by positivity)]; linarith

private lemma zipfPartition_100_gt : (8 + 3 / 50 : ℝ) < zipfPartition 100 (4 / 5 : ℝ) := by
  rw [zipfPartition_100_eq_sum]
  have hsum_step : 5 * (oneFifth 100 - oneFifth 1) <
      ∑ j ∈ Finset.range 99, (1 / 2 : ℝ) * (invFourFifths (j + 1) + invFourFifths (j + 2)) := by
    rw [show 5 * (oneFifth 100 - oneFifth 1) =
      ∑ j ∈ Finset.range 99, 5 * (oneFifth (j + 2) - oneFifth (j + 1)) by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun j ↦ oneFifth (j + 1)) 99]]
    exact Finset.sum_lt_sum (fun j _ ↦ (oneFifth_step_bounds (by omega)).2.le)
      ⟨0, Finset.mem_range.mpr (by omega), (oneFifth_step_bounds (by omega)).2⟩
  have hsum_rhs : ∑ j ∈ Finset.range 99, (1 / 2 : ℝ) *
      (invFourFifths (j + 1) + invFourFifths (j + 2)) =
      (∑ k ∈ Finset.range 100, invFourFifths (k + 1)) -
        (1 / 2 : ℝ) * invFourFifths 1 - (1 / 2 : ℝ) * invFourFifths 100 := by
    have hL1 := sum_range_shift invFourFifths 1 98
    have hL2 := Finset.sum_range_succ (fun j ↦ invFourFifths (j + 2)) 98
    have hR := Finset.sum_range_succ (fun k ↦ invFourFifths (k + 1)) 99
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
  have hf1 : invFourFifths 1 = 1 := by simp [invFourFifths]
  have hg1 : oneFifth 1 = 1 := by simp [oneFifth]
  have hf100 : (1 / 40 : ℝ) < invFourFifths 100 := pow5_lt (by norm_num)
    (Real.rpow_nonneg (by norm_num) _) (by rw [invFourFifths_pow_five (by norm_num)]; norm_num)
  have hg100 : (251 / 100 : ℝ) < oneFifth 100 :=
    pow5_lt (by norm_num) (Real.rpow_nonneg (by norm_num) _) (by rw [oneFifth_pow_five]; norm_num)
  linarith

private lemma zipfPartition_100_lt : zipfPartition 100 (4 / 5 : ℝ) < (8 + 9 / 20 : ℝ) := by
  rw [zipfPartition_100_eq_sum]
  have hsum_step :
      ∑ j ∈ Finset.range 97, invFourFifths (j + 4) < 5 * (oneFifth 100 - oneFifth 3) := by
    rw [show 5 * (oneFifth 100 - oneFifth 3) =
      ∑ j ∈ Finset.range 97, 5 * (oneFifth (j + 4) - oneFifth (j + 3)) by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun j ↦ oneFifth (j + 3)) 97]]
    exact Finset.sum_lt_sum (fun j _ ↦ (oneFifth_step_bounds (by omega)).1.le)
      ⟨0, Finset.mem_range.mpr (by omega), (oneFifth_step_bounds (by omega)).1⟩
  have hZ_split : ∑ k ∈ Finset.range 100, invFourFifths (k + 1) = invFourFifths 1 +
      invFourFifths 2 + invFourFifths 3 + ∑ j ∈ Finset.range 97, invFourFifths (j + 4) := by
    rw [sum_range_shift invFourFifths 1 99, sum_range_shift invFourFifths 2 98,
      sum_range_shift invFourFifths 3 97]; ring
  have hf1 : invFourFifths 1 = 1 := by simp [invFourFifths]
  have hf2 : invFourFifths 2 < (29 / 50 : ℝ) := pow5_lt (Real.rpow_nonneg (by norm_num) _)
    (by norm_num) (by rw [invFourFifths_pow_five (by norm_num)]; norm_num)
  have hf3 : invFourFifths 3 < (21 / 50 : ℝ) := pow5_lt (Real.rpow_nonneg (by norm_num) _)
    (by norm_num) (by rw [invFourFifths_pow_five (by norm_num)]; norm_num)
  have hg100 : oneFifth 100 < (63 / 25 : ℝ) :=
    pow5_lt (Real.rpow_nonneg (by norm_num) _) (by norm_num) (by rw [oneFifth_pow_five]; norm_num)
  have hg3 : (31 / 25 : ℝ) < oneFifth 3 :=
    pow5_lt (by norm_num) (Real.rpow_nonneg (by norm_num) _) (by rw [oneFifth_pow_five]; norm_num)
  linarith

private def bProb : ℝ := (1 - (1 / 2 : ℝ)) + (1 / 2 : ℝ) / zipfPartition 100 (4 / 5 : ℝ)
private lemma bProb_pos : 0 < bProb := by
  have hZ := zipfPartition_pos 100 (4 / 5 : ℝ); rw [bProb]; positivity
private lemma bProb_lt_5621 : bProb < (5621 / 10000 : ℝ) := by
  have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) zipfPartition_100_gt
  rw [bProb]; linarith

/-- Sharp lower bound on the Section 4 benchmark exponent: $0.83 < E$. -/
theorem passwordBenchmarkExp_gt : (83 / 100 : ℝ) < passwordBenchmarkExp := by
  have hrpow_gt : (9 / 16 : ℝ) < (2 : ℝ) ^ (-(83 / 100 : ℝ)) :=
    (pow_lt_pow_iff_left₀ (n := 100) (by norm_num) (Real.rpow_nonneg zero_le_two _)
      (by norm_num)).mp (by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(83 / 100 : ℝ))) 100, ← Real.rpow_mul zero_le_two]
      norm_num)
  have hlog := Real.strictMonoOn_logb one_lt_two (Set.mem_Ioi.mpr bProb_pos)
    (Set.mem_Ioi.mpr (Real.rpow_pos_of_pos zero_lt_two _))
    ((bProb_lt_5621.trans (by norm_num)).trans hrpow_gt)
  rw [Real.logb_rpow zero_lt_two one_lt_two.ne', bProb] at hlog
  rw [passwordBenchmarkExp_def]; linarith

/-- Sharp upper bound on the Section 4 benchmark exponent: $E < 0.84$. -/
theorem passwordBenchmarkExp_lt : passwordBenchmarkExp < (84 / 100 : ℝ) := by
  have hdiv_gt := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 1 / 2)
    (zipfPartition_pos 100 (4 / 5 : ℝ)) zipfPartition_100_lt
  have hrpow_lt : (2 : ℝ) ^ (-(84 / 100 : ℝ)) < (19 / 34 : ℝ) :=
    (pow_lt_pow_iff_left₀ (n := 25) (Real.rpow_nonneg zero_le_two _) (by norm_num)
      (by norm_num)).mp (by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(84 / 100 : ℝ))) 25, ← Real.rpow_mul zero_le_two]
      norm_num)
  have hlog := Real.strictMonoOn_logb one_lt_two
    (Set.mem_Ioi.mpr (Real.rpow_pos_of_pos zero_lt_two _)) (Set.mem_Ioi.mpr bProb_pos)
    (hrpow_lt.trans (by rw [bProb]; linarith))
  rw [Real.logb_rpow zero_lt_two one_lt_two.ne', bProb] at hlog
  rw [passwordBenchmarkExp_def]; linarith

/-- Sharp benchmark lockout threshold at $n = 24$: $2^{-24 E} < 10^{-6}$. -/
theorem rpow_neg_mul_24_passwordBenchmarkExp_lt :
    (2 : ℝ) ^ (-(24 : ℝ) * passwordBenchmarkExp) < (10 : ℝ) ^ (-6 : ℝ) := by
  have hrpow_E : (2 : ℝ) ^ (-passwordBenchmarkExp) = bProb := by
    rw [passwordBenchmarkExp_def, neg_neg, bProb]
    exact Real.rpow_logb zero_lt_two one_lt_two.ne' bProb_pos
  rw [show (2 : ℝ) ^ (-(24 : ℝ) * passwordBenchmarkExp) =
      ((2 : ℝ) ^ (-passwordBenchmarkExp)) ^ (24 : ℕ) by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-passwordBenchmarkExp)) 24, ← Real.rpow_mul zero_le_two]
    ring_nf, hrpow_E]
  refine (pow_lt_pow_left₀ bProb_lt_5621 bProb_pos.le (by norm_num)).trans ?_
  rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, lt_inv_comm₀ (by norm_num) (by norm_num)]; norm_num

/-- Exact integer sample-complexity ceiling: $\lceil \log_2 (10^6) / E \rceil = 24$. -/
theorem nat_ceil_passwordBenchmark_eq_24 :
    Nat.ceil (Real.logb 2 ((10 : ℝ) ^ (6 : ℕ)) / passwordBenchmarkExp) = 24 := by
  rw [Nat.ceil_eq_iff (by norm_num : 24 ≠ 0)]
  have hE_pos := passwordBenchmarkExp_pos
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ (6 : ℕ) := by positivity
  have hlower : (23 : ℝ) < Real.logb 2 ((10 : ℝ) ^ (6 : ℕ)) / passwordBenchmarkExp := by
    rw [lt_div_iff₀ hE_pos]
    have hmul : (23 : ℝ) * passwordBenchmarkExp < 483 / 25 := by linarith [passwordBenchmarkExp_lt]
    have h25 : ((2 : ℝ) ^ (483 / 25 : ℝ)) ^ (25 : ℕ) < ((10 : ℝ) ^ (6 : ℕ)) ^ (25 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (483 / 25 : ℝ)) 25, ← Real.rpow_mul zero_le_two,
        show (483 / 25 : ℝ) * (25 : ℕ) = ((483 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc (2 : ℝ) ^ (483 : ℕ) = ((2 : ℝ) ^ (40 : ℕ)) ^ 12 * 8 := by
            rw [show (483 : ℕ) = 40 * 12 + 3 by norm_num, pow_add, pow_mul]; norm_num
        _ < (11 * (10 : ℝ) ^ (11 : ℕ)) ^ 12 * 8 := by gcongr; norm_num
        _ = (11 ^ 12 * 8) * (10 : ℝ) ^ (132 : ℕ) := by ring
        _ < (10 : ℝ) ^ (18 : ℕ) * (10 : ℝ) ^ (132 : ℕ) := by gcongr; norm_num
        _ = ((10 : ℝ) ^ (6 : ℕ)) ^ (25 : ℕ) := by rw [← pow_add, ← pow_mul]
    have hlog := Real.strictMonoOn_logb one_lt_two
      (Set.mem_Ioi.mpr (Real.rpow_pos_of_pos zero_lt_two _)) (Set.mem_Ioi.mpr h10_pos)
      ((pow_lt_pow_iff_left₀ (Real.rpow_nonneg zero_le_two _) h10_pos.le (by norm_num)).mp h25)
    rw [Real.logb_rpow zero_lt_two one_lt_two.ne'] at hlog; exact hmul.trans hlog
  have hupper : Real.logb 2 ((10 : ℝ) ^ (6 : ℕ)) / passwordBenchmarkExp ≤ (24 : ℝ) := by
    rw [div_le_iff₀ hE_pos]
    have hinv : (10 : ℝ) ^ (-6 : ℝ) = ((10 : ℝ) ^ (6 : ℕ))⁻¹ := by
      rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
    have hlog := Real.strictMonoOn_logb one_lt_two
      (Set.mem_Ioi.mpr (Real.rpow_pos_of_pos zero_lt_two _)) (Set.mem_Ioi.mpr (by positivity))
      rpow_neg_mul_24_passwordBenchmarkExp_lt
    rw [Real.logb_rpow zero_lt_two one_lt_two.ne', hinv, Real.logb_inv] at hlog; linarith
  exact ⟨by simpa using hlower, hupper⟩

/-- For $n \ge \lceil \log_2 (10^6) / E \rceil$, we have $2^{-n E} \le 10^{-6}$. -/
theorem rpow_neg_mul_passwordBenchmarkExp_le {n : ℕ}
    (hn : Nat.ceil (Real.logb 2 ((10 : ℝ) ^ (6 : ℕ)) / passwordBenchmarkExp) ≤ n) :
    (2 : ℝ) ^ (-(n : ℝ) * passwordBenchmarkExp) ≤ (10 : ℝ) ^ (-6 : ℝ) := by
  have hδ0 : 0 < (10 : ℝ) ^ (-6 : ℝ) := Real.rpow_pos_of_pos (by norm_num) (-6 : ℝ)
  have hinv : 1 / ((10 : ℝ) ^ (-6 : ℝ)) = (10 : ℝ) ^ (6 : ℕ) := by
    rw [one_div, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10), neg_neg]; norm_cast
  refine rpow_neg_mul_le_of_div_le hδ0 passwordBenchmarkExp_pos ?_
  rw [hinv]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)

end PasswordBenchmark
end Papers.arxiv_2608_17949
end
