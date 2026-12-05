module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "Dirichlet problems and exit distributions for the telegraph process and its planar
   extensions", arXiv:2605.05430, https://arxiv.org/abs/2605.05430. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05430.ExitTimeRenewal
public import TauCeti.Probability.Renewal.Exponential.Basic

import TauCeti.Probability.Renewal.Exponential.Independence

/-!
# One-Dimensional Telegraph Process with Drift and Interval Exit Laws

Canonical construction, abstract characterization, and interval exit-time finiteness and
integrability for the 1D telegraph process (with and without drift) on `[a, b]`.

## Main declarations

* `telegraphVel`, `telegraphRate`, `telegraphInterarrivals`, `telegraphCountOfSeq`,
  `telegraphDirOfSeq`, `telegraphPos`, `telegraphPos_zero`, `telegraphPos_add_const`,
  `telegraphPos_of_lt_head`, `telegraphPos_shift`, `continuous_telegraphPos`,
  `measurable_telegraphPos`.
* `canonicalTelegraphCount`, `canonicalTelegraphDir`, `canonicalTelegraphX`,
  `IsDriftTelegraphProcess`, `IsTelegraphProcess`, `isDriftTelegraphProcess_canonical`,
  `IsTelegraphProcess.hasLaw_count_poissonMeasure`,
  `IsTelegraphProcess.indepFun_count_future_history`,
  `IsDriftTelegraphProcess.map_exitTime_eq_canonical`,
  `IsDriftTelegraphProcess.probReal_exit_upper_eq`,
  `IsDriftTelegraphProcess.integral_exitTime_eq`.
* `canonicalTelegraphExitTime`, `canonicalTelegraphExitPos`, `telegraphExitUpperProb`,
  `telegraphMeanExitTime`, `telegraphExitUpperProbUncond`, `telegraphMeanExitTimeUncond`,
  `equiprobBoolProb`, `uncondTelegraphProb`, `ae_interarrivals_pos_and_tendsto`,
  `exists_uniform_geometric_tail_canonicalTelegraphExitTime`,
  `ae_canonicalTelegraphExitTime_lt_top`,
  `integrable_canonicalTelegraphExitTime_and_uniform_bound`,
  `integrable_canonicalTelegraphExitTime`.

## Source correspondence

Formalizes the stochastic process model, exit-time measurability, and nonexplosion/integrability
foundations in Sections 2–3 of `arXiv:2605.05430`:
* `\label{tau}`, `\label{roccaf}`, `\label{u}`, `\label{u_driftdef}`:
  `canonicalTelegraphExitTime`, `telegraphExitUpperProb`, `telegraphExitUpperProbUncond`.
* `\label{hjdef}`, `\label{hdef}`, `\label{hjdefdrift}`, `\label{hdefdrift}`:
  `telegraphMeanExitTime`, `telegraphMeanExitTimeUncond`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_05430

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Directional Velocities, Rates, and Deterministic Telegraph Path -/

section DeterministicTelegraphPath

private lemma fin2_ofNat_succ (n : ℕ) : Fin.ofNat 2 (n + 1) = Fin.ofNat 2 n + 1 := by
  ext; simp [Fin.val_add]

/-- Velocity of a 1D telegraph process with drift in direction `j : Fin 2` (`0 ↦ c₀`, `1 ↦ -c₁`). -/
def telegraphVel (c₀ c₁ : ℝ) (j : Fin 2) : ℝ := if j = 0 then c₀ else -c₁

theorem telegraphVel_def (c₀ c₁ : ℝ) :
    telegraphVel c₀ c₁ = fun j ↦ if j = 0 then c₀ else -c₁ := rfl

@[simp, grind =] theorem telegraphVel_zero (c₀ c₁ : ℝ) : telegraphVel c₀ c₁ 0 = c₀ := rfl
@[simp, grind =] theorem telegraphVel_one (c₀ c₁ : ℝ) : telegraphVel c₀ c₁ 1 = -c₁ := rfl

private lemma abs_telegraphVel_ge_min {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (j : Fin 2) :
    min c₀ c₁ ≤ |telegraphVel c₀ c₁ j| := by fin_cases j <;> simp [abs_of_pos, hc₀, hc₁]

/-- Switching rate of a 1D telegraph process with drift in direction `j : Fin 2` (`0 ↦ lam₀`,
`1 ↦ lam₁`). -/
def telegraphRate (lam₀ lam₁ : ℝ) (j : Fin 2) : ℝ := if j = 0 then lam₀ else lam₁

theorem telegraphRate_def (lam₀ lam₁ : ℝ) :
    telegraphRate lam₀ lam₁ = fun j ↦ if j = 0 then lam₀ else lam₁ := rfl

@[simp, grind =]
theorem telegraphRate_zero (lam₀ lam₁ : ℝ) : telegraphRate lam₀ lam₁ 0 = lam₀ := rfl
@[simp, grind =]
theorem telegraphRate_one (lam₀ lam₁ : ℝ) : telegraphRate lam₀ lam₁ 1 = lam₁ := rfl
@[simp] theorem telegraphRate_eq_self (lam : ℝ) (j : Fin 2) : telegraphRate lam lam j = lam := by
  fin_cases j <;> simp

/-- Positivity of `telegraphRate` whenever both directional rates are positive. -/
theorem telegraphRate_pos {lam₀ lam₁ : ℝ} (h₀ : 0 < lam₀) (h₁ : 0 < lam₁) (j : Fin 2) :
    0 < telegraphRate lam₀ lam₁ j := by fin_cases j <;> simpa using ‹_›

/-- Alternating exponential interarrival times on `UnitExpSpace` from initial direction `j₀`
and switching rates `lam₀, lam₁`. -/
noncomputable def telegraphInterarrivals (j₀ : Fin 2) (lam₀ lam₁ : ℝ) (ω : UnitExpSpace)
    (n : ℕ) : ℝ≥0 := ω n / Real.toNNReal (telegraphRate lam₀ lam₁ (j₀ + Fin.ofNat 2 n))

theorem telegraphInterarrivals_def (j₀ : Fin 2) (lam₀ lam₁ : ℝ) (ω : UnitExpSpace) :
    telegraphInterarrivals j₀ lam₀ lam₁ ω =
      fun n ↦ ω n / Real.toNNReal (telegraphRate lam₀ lam₁ (j₀ + Fin.ofNat 2 n)) := rfl

@[simp, grind =]
theorem telegraphInterarrivals_apply (j₀ : Fin 2) (lam₀ lam₁ : ℝ) (ω : UnitExpSpace) (n : ℕ) :
    telegraphInterarrivals j₀ lam₀ lam₁ ω n =
      ω n / Real.toNNReal (telegraphRate lam₀ lam₁ (j₀ + Fin.ofNat 2 n)) := rfl

/-- Shifting `ω` advances the initial direction by `1` in `telegraphInterarrivals`. -/
theorem telegraphInterarrivals_seqShift (j₀ : Fin 2) (lam₀ lam₁ : ℝ) (ω : UnitExpSpace) (n : ℕ) :
    telegraphInterarrivals j₀ lam₀ lam₁ ω (n + 1) =
      telegraphInterarrivals (j₀ + 1) lam₀ lam₁ (seqShift ω) n := by
  simp only [telegraphInterarrivals_apply, seqShift_apply, fin2_ofNat_succ]; congr 3; abel

/-- Measurability of the `n`-th interarrival time `telegraphInterarrivals j₀ lam₀ lam₁ · n`. -/
@[fun_prop]
theorem measurable_telegraphInterarrivals (j₀ : Fin 2) (lam₀ lam₁ : ℝ) (n : ℕ) :
    Measurable (fun ω ↦ telegraphInterarrivals j₀ lam₀ lam₁ ω n) :=
  (measurable_pi_apply n).div_const _

/-- Number of switches by time `t` associated with a waiting-time sequence `T : ℕ → ℝ≥0`. -/
noncomputable def telegraphCountOfSeq (T : ℕ → ℝ≥0) (t : ℝ≥0) : ℕ :=
  TauCeti.Probability.renewalCountNat (fun i (_ : Unit) ↦ T i) t ()

theorem telegraphCountOfSeq_def (T : ℕ → ℝ≥0) (t : ℝ≥0) :
    telegraphCountOfSeq T t =
      TauCeti.Probability.renewalCountNat (fun i (_ : Unit) ↦ T i) t () := rfl

@[simp]
theorem telegraphCountOfSeq_seq {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    telegraphCountOfSeq (fun n ↦ T n ω) t = TauCeti.Probability.renewalCountNat T t ω := by
  classical
  simp only [telegraphCountOfSeq_def, TauCeti.Probability.renewalCountNat_def,
    TauCeti.Probability.renewalCount_def, TauCeti.Probability.arrival_def]

/-- Measurability of `T ↦ telegraphCountOfSeq T t` on `ℕ → ℝ≥0`. -/
@[fun_prop]
theorem measurable_telegraphCountOfSeq (t : ℝ≥0) :
    Measurable (fun T : ℕ → ℝ≥0 ↦ telegraphCountOfSeq T t) :=
  (funext fun T ↦ telegraphCountOfSeq_seq (fun i (w : ℕ → ℝ≥0) ↦ w i) t T) ▸
    TauCeti.Probability.measurable_renewalCountNat (fun i ↦ measurable_pi_apply i) t

private lemma arrival_unit_eq_sum (T : ℕ → ℝ≥0) (n : ℕ) :
    TauCeti.Probability.arrival (fun i (_ : Unit) ↦ T i) n () = ∑ i ∈ Finset.range n, T i := by
  rw [TauCeti.Probability.arrival_def]

private lemma tendsto_arrival_unit_iff (T : ℕ → ℝ≥0) :
    Tendsto (fun n ↦ TauCeti.Probability.arrival (fun i (_ : Unit) ↦ T i) n ()) atTop atTop ↔
      Tendsto (fun n ↦ ∑ i ∈ Finset.range n, T i) atTop atTop := by simp_rw [arrival_unit_eq_sum]

private lemma sum_seqShift (T : ℕ → ℝ≥0) (n : ℕ) :
    T 0 + ∑ i ∈ Finset.range n, seqShift T i = ∑ i ∈ Finset.range (n + 1), T i := by
  rw [Finset.sum_range_succ']; simp only [seqShift_apply, add_comm]

private lemma tendsto_sum_seqShift {T : ℕ → ℝ≥0}
    (hT : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, T i) atTop atTop) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range n, seqShift T i) atTop atTop := by
  refine tendsto_atTop.mpr fun b ↦ ?_
  filter_upwards [(tendsto_atTop.1 (hT.comp (tendsto_add_atTop_nat 1))) (T 0 + b)] with n hn
  dsimp only [Function.comp_apply] at hn; rw [← sum_seqShift T n] at hn
  exact le_of_add_le_add_left hn

/-- Before the first jump (`t < T 0`), the switch count is `0`. -/
theorem telegraphCountOfSeq_of_lt_head {T : ℕ → ℝ≥0} {t : ℝ≥0} (ht : t < T 0) :
    telegraphCountOfSeq T t = 0 := by
  by_cases hT : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, T i) atTop atTop
  · exact (TauCeti.Probability.renewalCountNat_eq_iff
      ((tendsto_arrival_unit_iff T).mpr hT)).2 (by simpa [arrival_unit_eq_sum] using ht)
  · exact TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto _
      ((tendsto_arrival_unit_iff T).not.mpr hT) t

/-- For nonexplosive sequences and `T 0 ≤ t`, the switch count satisfies the shift identity. -/
theorem telegraphCountOfSeq_shift {T : ℕ → ℝ≥0} {t : ℝ≥0}
    (hT : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, T i) atTop atTop) (ht : T 0 ≤ t) :
    telegraphCountOfSeq T t = telegraphCountOfSeq (seqShift T) (t - T 0) + 1 := by
  have hTa := (tendsto_arrival_unit_iff T).mpr hT
  have hTs := (tendsto_arrival_unit_iff (seqShift T)).mpr (tendsto_sum_seqShift hT)
  have h0 := (TauCeti.Probability.renewalCountNat_eq_iff hTs (t := t - T 0)).1 rfl
  simp only [arrival_unit_eq_sum] at h0
  rw [telegraphCountOfSeq_def, telegraphCountOfSeq_def]
  refine (TauCeti.Probability.renewalCountNat_eq_iff hTa).2 ⟨?_, ?_⟩
  · rw [arrival_unit_eq_sum, ← sum_seqShift]
    simpa [add_tsub_cancel_of_le ht, add_comm] using add_le_add_left h0.1 (T 0)
  · rw [arrival_unit_eq_sum, ← sum_seqShift]
    simpa [add_tsub_cancel_of_le ht, add_comm] using add_lt_add_left h0.2 (T 0)

/-- Direction of a telegraph path with initial direction `j₀` and waiting times `T` at time `t`. -/
def telegraphDirOfSeq (j₀ : Fin 2) (T : ℕ → ℝ≥0) (t : ℝ≥0) : Fin 2 :=
  j₀ + Fin.ofNat 2 (telegraphCountOfSeq T t)

theorem telegraphDirOfSeq_def (j₀ : Fin 2) (T : ℕ → ℝ≥0) (t : ℝ≥0) :
    telegraphDirOfSeq j₀ T t = j₀ + Fin.ofNat 2 (telegraphCountOfSeq T t) := rfl

@[simp, grind =]
theorem telegraphDirOfSeq_apply (j₀ : Fin 2) (T : ℕ → ℝ≥0) (t : ℝ≥0) :
    telegraphDirOfSeq j₀ T t = j₀ + Fin.ofNat 2 (telegraphCountOfSeq T t) := rfl

/-- Nonexplosive first-jump shift identity for `telegraphDirOfSeq`. -/
theorem telegraphDirOfSeq_shift (j₀ : Fin 2) {T : ℕ → ℝ≥0} {t : ℝ≥0}
    (hT : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, T i) atTop atTop) (ht : T 0 ≤ t) :
    telegraphDirOfSeq j₀ T t = telegraphDirOfSeq (j₀ + 1) (seqShift T) (t - T 0) := by
  simp only [telegraphDirOfSeq_apply, telegraphCountOfSeq_shift hT ht, fin2_ofNat_succ]; abel

/-- Piecewise-linear position at time `t` of a 1D telegraph trajectory starting at `x` with initial
direction `j₀`, directional speeds `c₀, c₁`, and interarrival sequence `T`. -/
noncomputable def telegraphPos (x c₀ c₁ : ℝ) (j₀ : Fin 2) (T : ℕ → ℝ≥0) (t : ℝ≥0) : ℝ :=
  let k := telegraphCountOfSeq T t
  x + (∑ i ∈ Finset.range k, telegraphVel c₀ c₁ (j₀ + Fin.ofNat 2 i) * (T i : ℝ)) +
    telegraphVel c₀ c₁ (j₀ + Fin.ofNat 2 k) * ((t : ℝ) - (∑ i ∈ Finset.range k, T i : ℝ≥0))

theorem telegraphPos_def (x c₀ c₁ : ℝ) (j₀ : Fin 2) (T : ℕ → ℝ≥0) (t : ℝ≥0) :
    telegraphPos x c₀ c₁ j₀ T t =
      let k := telegraphCountOfSeq T t
      x + (∑ i ∈ Finset.range k, telegraphVel c₀ c₁ (j₀ + Fin.ofNat 2 i) * (T i : ℝ)) +
        telegraphVel c₀ c₁ (j₀ + Fin.ofNat 2 k) *
          ((t : ℝ) - (∑ i ∈ Finset.range k, T i : ℝ≥0)) := rfl

private lemma telegraphPos_eq_sum_min {x c₀ c₁ : ℝ} {j₀ : Fin 2} {T : ℕ → ℝ≥0}
    (hT : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, T i) atTop atTop)
    {t : ℝ≥0} {M : ℕ} (htM : t < ∑ i ∈ Finset.range M, T i) :
    telegraphPos x c₀ c₁ j₀ T t =
      x + ∑ i ∈ Finset.range M, telegraphVel c₀ c₁ (j₀ + Fin.ofNat 2 i) *
        ((min t (∑ r ∈ Finset.range (i + 1), T r) - ∑ r ∈ Finset.range i, T r : ℝ≥0) : ℝ) := by
  let S : ℕ → ℝ≥0 := fun n ↦ ∑ r ∈ Finset.range n, T r
  let f : ℕ → ℝ := fun i ↦ telegraphVel c₀ c₁ (j₀ + Fin.ofNat 2 i) *
    ((min t (S (i + 1)) - S i : ℝ≥0) : ℝ)
  set k := telegraphCountOfSeq T t
  have hk_eq : k = TauCeti.Probability.renewalCountNat (fun i (_ : Unit) ↦ T i) t () := rfl
  have hk_bounds : S k ≤ t ∧ t < S (k + 1) := by
    simpa only [arrival_unit_eq_sum] using
      (TauCeti.Probability.renewalCountNat_eq_iff (T := fun i (_ : Unit) ↦ T i)
        ((tendsto_arrival_unit_iff T).mpr hT)).1 hk_eq.symm
  have hkM : k < M := by
    by_contra! hMk
    exact (htM.trans_le ((Finset.sum_le_sum_of_subset
      (Finset.range_mono hMk)).trans hk_bounds.1)).false
  have hleft : ∑ i ∈ Finset.range k, f i =
      ∑ i ∈ Finset.range k, telegraphVel c₀ c₁ (j₀ + Fin.ofNat 2 i) * (T i : ℝ) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi_le : S (i + 1) ≤ t := (Finset.sum_le_sum_of_subset
        (Finset.range_mono (Finset.mem_range.mp hi))).trans hk_bounds.1
      dsimp only [f]; rw [min_eq_right hi_le, show S (i + 1) = S i + T i from
        Finset.sum_range_succ _ i, add_tsub_cancel_left]
  have hmid : f k = telegraphVel c₀ c₁ (j₀ + Fin.ofNat 2 k) * ((t : ℝ) - (S k : ℝ)) := by
    simp only [f, min_eq_left hk_bounds.2.le, NNReal.coe_sub hk_bounds.1]
  have hright : ∑ i ∈ Finset.Ico (k + 1) M, f i = 0 := Finset.sum_eq_zero fun i hi ↦ by
    have hti : t ≤ S i := hk_bounds.2.le.trans
      (Finset.sum_le_sum_of_subset (Finset.range_mono (Finset.mem_Ico.mp hi).1))
    simp only [f, tsub_eq_zero_of_le ((min_le_left t _).trans hti), NNReal.coe_zero, mul_zero]
  rw [telegraphPos_def]; dsimp only
  change x + (∑ i ∈ Finset.range k, telegraphVel c₀ c₁ (j₀ + Fin.ofNat 2 i) * (T i : ℝ)) +
      telegraphVel c₀ c₁ (j₀ + Fin.ofNat 2 k) * ((t : ℝ) - (S k : ℝ)) =
    x + ∑ i ∈ Finset.range M, f i
  rw [← Finset.sum_range_add_sum_Ico f hkM, Finset.sum_range_succ, hleft, hmid, hright,
    add_zero, add_assoc]

/-- Up to and including the first jump (`t ≤ T 0`), `telegraphPos` is linear with velocity
`telegraphVel c₀ c₁ j₀`. -/
theorem telegraphPos_of_le_head {x c₀ c₁ : ℝ} {j₀ : Fin 2} {T : ℕ → ℝ≥0} {t : ℝ≥0}
    (ht : t ≤ T 0) :
    telegraphPos x c₀ c₁ j₀ T t = x + telegraphVel c₀ c₁ j₀ * (t : ℝ) := by
  by_cases hT : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, T i) atTop atTop
  · obtain ⟨M, hM⟩ := (tendsto_atTop.1 hT (t + 1)).exists
    have htM : t < ∑ i ∈ Finset.range M, T i := lt_of_lt_of_le (lt_add_one t) hM
    have hMpos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at htM
    rw [telegraphPos_eq_sum_min hT htM, ← Nat.sub_add_cancel hMpos, Finset.sum_range_succ']
    have htail : ∑ i ∈ Finset.range (M - 1), telegraphVel c₀ c₁ (j₀ + Fin.ofNat 2 (i + 1)) *
        ((min t (∑ r ∈ Finset.range (i + 2), T r) - ∑ r ∈ Finset.range (i + 1), T r : ℝ≥0) : ℝ) =
        0 := Finset.sum_eq_zero fun i _ ↦ by
      have hti := ht.trans (Finset.single_le_sum (fun _ _ ↦ bot_le)
        (Finset.mem_range.mpr (Nat.succ_pos i)))
      simp [tsub_eq_zero_of_le ((min_le_left t _).trans hti)]
    rw [htail, zero_add]; simp [min_eq_left ht]
  · rw [telegraphPos_def]; dsimp only
    have hk : telegraphCountOfSeq T t = 0 :=
      TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto _
        ((tendsto_arrival_unit_iff T).not.mpr hT) t
    simp [hk]

/-- Before the first jump (`t < T 0`), `telegraphPos` moves linearly with `telegraphVel c₀ c₁ j₀`.
-/
theorem telegraphPos_of_lt_head {x c₀ c₁ : ℝ} {j₀ : Fin 2} {T : ℕ → ℝ≥0} {t : ℝ≥0}
    (ht : t < T 0) :
    telegraphPos x c₀ c₁ j₀ T t = x + telegraphVel c₀ c₁ j₀ * (t : ℝ) :=
  telegraphPos_of_le_head ht.le

/-- At time `t = 0`, `telegraphPos` equals `x` for every `T`. -/
@[simp, grind =]
theorem telegraphPos_zero (x c₀ c₁ : ℝ) (j₀ : Fin 2) (T : ℕ → ℝ≥0) :
    telegraphPos x c₀ c₁ j₀ T 0 = x := by
  simpa using telegraphPos_of_le_head (x := x) (c₀ := c₀) (c₁ := c₁) (j₀ := j₀) (bot_le : 0 ≤ T 0)

/-- Spatial translation invariance of `ProbabilityTheory.telegraphPos`. -/
theorem telegraphPos_add_const (x c₀ c₁ : ℝ) (j₀ : Fin 2) (T : ℕ → ℝ≥0) (t : ℝ≥0) :
    telegraphPos x c₀ c₁ j₀ T t = x + telegraphPos 0 c₀ c₁ j₀ T t := by
  simp only [telegraphPos_def, zero_add]; ring

/-- Position at the `m`-th arrival time on a nonexplosive sequence. -/
theorem telegraphPos_arrival {x c₀ c₁ : ℝ} {j₀ : Fin 2} {T : ℕ → ℝ≥0}
    (hT : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, T i) atTop atTop) (m : ℕ) :
    telegraphPos x c₀ c₁ j₀ T (∑ i ∈ Finset.range m, T i) =
      x + ∑ i ∈ Finset.range m, telegraphVel c₀ c₁ (j₀ + Fin.ofNat 2 i) * (T i : ℝ) := by
  let S : ℕ → ℝ≥0 := fun n ↦ ∑ i ∈ Finset.range n, T i
  obtain ⟨M, hM⟩ := (tendsto_atTop.1 hT (S m + 1)).exists
  have hlt : S m < S M := lt_of_lt_of_le (lt_add_one (S m)) hM
  have hmM : m < M := by
    by_contra! hMm; exact hlt.not_ge (Finset.sum_le_sum_of_subset (Finset.range_mono hMm))
  rw [telegraphPos_eq_sum_min hT hlt, ← Finset.sum_range_add_sum_Ico _ hmM.le]
  have h1 : ∑ i ∈ Finset.range m, telegraphVel c₀ c₁ (j₀ + Fin.ofNat 2 i) *
      ((min (S m) (∑ r ∈ Finset.range (i + 1), T r) - ∑ r ∈ Finset.range i, T r : ℝ≥0) : ℝ) =
      ∑ i ∈ Finset.range m, telegraphVel c₀ c₁ (j₀ + Fin.ofNat 2 i) * (T i : ℝ) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [min_eq_right (Finset.sum_le_sum_of_subset (Finset.range_mono (Finset.mem_range.mp hi))),
        Finset.sum_range_succ, add_tsub_cancel_left]
  have h2 : ∑ i ∈ Finset.Ico m M, telegraphVel c₀ c₁ (j₀ + Fin.ofNat 2 i) *
      ((min (S m) (∑ r ∈ Finset.range (i + 1), T r) - ∑ r ∈ Finset.range i, T r : ℝ≥0) : ℝ) =
      0 := Finset.sum_eq_zero fun i hi ↦ by
    have hmi : S m ≤ ∑ r ∈ Finset.range i, T r :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (Finset.mem_Ico.mp hi).1)
    rw [tsub_eq_zero_of_le ((min_le_left _ _).trans hmi), NNReal.coe_zero, mul_zero]
  rw [h1, h2, add_zero]

/-- Nonexplosive first-jump shift identity for `ProbabilityTheory.telegraphPos`. -/
theorem telegraphPos_shift {x c₀ c₁ : ℝ} {j₀ : Fin 2} {T : ℕ → ℝ≥0} {t : ℝ≥0}
    (hT : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, T i) atTop atTop) (ht : T 0 ≤ t) :
    telegraphPos x c₀ c₁ j₀ T t =
      telegraphPos (x + telegraphVel c₀ c₁ j₀ * (T 0 : ℝ)) c₀ c₁ (j₀ + 1) (seqShift T)
        (t - T 0) := by
  obtain ⟨M, hM⟩ := (tendsto_atTop.1 (hT.comp (tendsto_add_atTop_nat 1)) (t + 1)).exists
  have htM : t < ∑ i ∈ Finset.range (M + 1), T i := lt_of_lt_of_le (lt_add_one t) hM
  have htMs : t - T 0 < ∑ i ∈ Finset.range M, seqShift T i :=
    (tsub_lt_iff_left ht).mpr (sum_seqShift T M ▸ htM)
  rw [telegraphPos_eq_sum_min hT htM, telegraphPos_eq_sum_min (tendsto_sum_seqShift hT) htMs,
    Finset.sum_range_succ']
  have hhead : telegraphVel c₀ c₁ (j₀ + Fin.ofNat 2 0) *
      ((min t (∑ r ∈ Finset.range 1, T r) - ∑ r ∈ Finset.range 0, T r : ℝ≥0) : ℝ) =
      telegraphVel c₀ c₁ j₀ * (T 0 : ℝ) := by simp [min_eq_right ht]
  have htail : ∑ i ∈ Finset.range M, telegraphVel c₀ c₁ (j₀ + Fin.ofNat 2 (i + 1)) *
      ((min t (∑ r ∈ Finset.range (i + 2), T r) - ∑ r ∈ Finset.range (i + 1), T r : ℝ≥0) : ℝ) =
      ∑ i ∈ Finset.range M, telegraphVel c₀ c₁ ((j₀ + 1) + Fin.ofNat 2 i) *
        ((min (t - T 0) (∑ r ∈ Finset.range (i + 1), seqShift T r) -
          ∑ r ∈ Finset.range i, seqShift T r : ℝ≥0) : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
    rw [show j₀ + Fin.ofNat 2 (i + 1) = (j₀ + 1) + Fin.ofNat 2 i by
      rw [fin2_ofNat_succ]; abel, show min t (∑ r ∈ Finset.range (i + 2), T r) -
        ∑ r ∈ Finset.range (i + 1), T r = min (t - T 0) (∑ r ∈ Finset.range (i + 1), seqShift T r) -
        ∑ r ∈ Finset.range i, seqShift T r from by
      rw [← sum_seqShift T (i + 1), ← sum_seqShift T i]
      conv_lhs => rw [show t = T 0 + (t - T 0) from (add_tsub_cancel_of_le ht).symm]
      rw [min_add_add_left, add_tsub_add_eq_tsub_left]]
  rw [htail, add_comm (∑ i ∈ Finset.range M, _), hhead, add_assoc]

/-- Every telegraph path is everywhere continuous on `ℝ≥0`. -/
theorem continuous_telegraphPos (x c₀ c₁ : ℝ) (j₀ : Fin 2) (T : ℕ → ℝ≥0) :
    Continuous (telegraphPos x c₀ c₁ j₀ T) := by
  by_cases hT : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, T i) atTop atTop
  · refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
    obtain ⟨M, hM⟩ := (tendsto_atTop.1 hT (t₀ + 1)).exists
    have htM : t₀ < ∑ i ∈ Finset.range M, T i := lt_of_lt_of_le (lt_add_one t₀) hM
    let g : ℝ≥0 → ℝ := fun t ↦ x + ∑ i ∈ Finset.range M,
      telegraphVel c₀ c₁ (j₀ + Fin.ofNat 2 i) *
        ((min t (∑ r ∈ Finset.range (i + 1), T r) - ∑ r ∈ Finset.range i, T r : ℝ≥0) : ℝ)
    refine (by dsimp only [g]; fun_prop : Continuous g).continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds htM] with t ht; exact (telegraphPos_eq_sum_min hT ht).symm
  · have hlin : telegraphPos x c₀ c₁ j₀ T = fun t : ℝ≥0 ↦ x + telegraphVel c₀ c₁ j₀ * (t : ℝ) := by
      ext t; rw [telegraphPos_def]; dsimp only
      have hk : telegraphCountOfSeq T t = 0 :=
        TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto _
          ((tendsto_arrival_unit_iff T).not.mpr hT) t
      simp [hk]
    rw [hlin]; fun_prop

/-- Joint Borel measurability of `(x, T) ↦ telegraphPos x c₀ c₁ j₀ T t`. -/
@[fun_prop]
theorem measurable_telegraphPos (c₀ c₁ : ℝ) (j₀ : Fin 2) (t : ℝ≥0) :
    Measurable (fun p : ℝ × (ℕ → ℝ≥0) ↦ telegraphPos p.1 c₀ c₁ j₀ p.2 t) := by
  let F : (ℕ → ℝ≥0) → ℕ → ℝ := fun T k ↦
    (∑ i ∈ Finset.range k, telegraphVel c₀ c₁ (j₀ + Fin.ofNat 2 i) * (T i : ℝ)) +
      telegraphVel c₀ c₁ (j₀ + Fin.ofNat 2 k) * ((t : ℝ) - (∑ i ∈ Finset.range k, T i : ℝ≥0))
  have hF : Measurable F := measurable_pi_iff.mpr fun k ↦ by dsimp only [F]; fun_prop
  rw [show (fun p : ℝ × (ℕ → ℝ≥0) ↦ telegraphPos p.1 c₀ c₁ j₀ p.2 t) =
      fun p ↦ p.1 + F p.2 (telegraphCountOfSeq p.2 t) by
    ext p; simp [telegraphPos_def, F, add_assoc]]
  exact measurable_fst.add
    ((hF.comp measurable_snd).eval_index ((measurable_telegraphCountOfSeq t).comp measurable_snd))

/-- Joint Borel measurability of `(x, ω) ↦ telegraphPos x c₀ c₁ j₀ (fun n ↦ T n ω) t`. -/
theorem measurable_telegraphPos_seq {Ω : Type*} [MeasurableSpace Ω] {T : ℕ → Ω → ℝ≥0}
    (hT : ∀ n, Measurable (T n)) (c₀ c₁ : ℝ) (j₀ : Fin 2) (t : ℝ≥0) :
    Measurable (fun p : ℝ × Ω ↦ telegraphPos p.1 c₀ c₁ j₀ (fun n ↦ T n p.2) t) :=
  (measurable_telegraphPos c₀ c₁ j₀ t).comp
    (measurable_fst.prodMk (measurable_pi_iff.mpr fun n ↦ (hT n).comp measurable_snd))

end DeterministicTelegraphPath

/-! ### 2. Canonical 1D Telegraph Process and Abstract Process Predicate -/

section CanonicalAndAbstractTelegraph

/-- Canonical switching-count process on `UnitExpSpace`. -/
noncomputable def canonicalTelegraphCount (j₀ : Fin 2) (lam₀ lam₁ : ℝ) (t : ℝ≥0)
    (ω : UnitExpSpace) : ℕ := telegraphCountOfSeq (telegraphInterarrivals j₀ lam₀ lam₁ ω) t

theorem canonicalTelegraphCount_def (j₀ : Fin 2) (lam₀ lam₁ : ℝ) (t : ℝ≥0) :
    canonicalTelegraphCount j₀ lam₀ lam₁ t =
      fun ω ↦ telegraphCountOfSeq (telegraphInterarrivals j₀ lam₀ lam₁ ω) t := rfl

@[simp, grind =]
theorem canonicalTelegraphCount_apply (j₀ : Fin 2) (lam₀ lam₁ : ℝ) (t : ℝ≥0) (ω : UnitExpSpace) :
    canonicalTelegraphCount j₀ lam₀ lam₁ t ω =
      telegraphCountOfSeq (telegraphInterarrivals j₀ lam₀ lam₁ ω) t := rfl

/-- Measurability of `canonicalTelegraphCount j₀ lam₀ lam₁ t`. -/
@[fun_prop]
theorem measurable_canonicalTelegraphCount (j₀ : Fin 2) (lam₀ lam₁ : ℝ) (t : ℝ≥0) :
    Measurable (canonicalTelegraphCount j₀ lam₀ lam₁ t) :=
  (measurable_telegraphCountOfSeq t).comp
    (measurable_pi_iff.mpr fun n ↦ measurable_telegraphInterarrivals j₀ lam₀ lam₁ n)

/-- Canonical direction process on `UnitExpSpace`. -/
noncomputable def canonicalTelegraphDir (j₀ : Fin 2) (lam₀ lam₁ : ℝ) (t : ℝ≥0)
    (ω : UnitExpSpace) : Fin 2 := telegraphDirOfSeq j₀ (telegraphInterarrivals j₀ lam₀ lam₁ ω) t

theorem canonicalTelegraphDir_def (j₀ : Fin 2) (lam₀ lam₁ : ℝ) (t : ℝ≥0) :
    canonicalTelegraphDir j₀ lam₀ lam₁ t =
      fun ω ↦ telegraphDirOfSeq j₀ (telegraphInterarrivals j₀ lam₀ lam₁ ω) t := rfl

@[simp, grind =]
theorem canonicalTelegraphDir_apply (j₀ : Fin 2) (lam₀ lam₁ : ℝ) (t : ℝ≥0) (ω : UnitExpSpace) :
    canonicalTelegraphDir j₀ lam₀ lam₁ t ω =
      telegraphDirOfSeq j₀ (telegraphInterarrivals j₀ lam₀ lam₁ ω) t := rfl

/-- Measurability of `canonicalTelegraphDir j₀ lam₀ lam₁ t`. -/
@[fun_prop]
theorem measurable_canonicalTelegraphDir (j₀ : Fin 2) (lam₀ lam₁ : ℝ) (t : ℝ≥0) :
    Measurable (canonicalTelegraphDir j₀ lam₀ lam₁ t) := by
  simp only [canonicalTelegraphDir_def, telegraphDirOfSeq_def]
  exact measurable_const.add
    ((measurable_from_nat : Measurable (Fin.ofNat 2)).comp
      (measurable_canonicalTelegraphCount j₀ lam₀ lam₁ t))

/-- Canonical 1D telegraph position process on `UnitExpSpace`. -/
noncomputable def canonicalTelegraphX (x : ℝ) (j₀ : Fin 2) (c₀ c₁ lam₀ lam₁ : ℝ) (t : ℝ≥0)
    (ω : UnitExpSpace) : ℝ := telegraphPos x c₀ c₁ j₀ (telegraphInterarrivals j₀ lam₀ lam₁ ω) t

theorem canonicalTelegraphX_def (x : ℝ) (j₀ : Fin 2) (c₀ c₁ lam₀ lam₁ : ℝ) (t : ℝ≥0) :
    canonicalTelegraphX x j₀ c₀ c₁ lam₀ lam₁ t =
      fun ω ↦ telegraphPos x c₀ c₁ j₀ (telegraphInterarrivals j₀ lam₀ lam₁ ω) t := rfl

@[simp, grind =]
theorem canonicalTelegraphX_apply (x : ℝ) (j₀ : Fin 2) (c₀ c₁ lam₀ lam₁ : ℝ) (t : ℝ≥0)
    (ω : UnitExpSpace) :
    canonicalTelegraphX x j₀ c₀ c₁ lam₀ lam₁ t ω =
      telegraphPos x c₀ c₁ j₀ (telegraphInterarrivals j₀ lam₀ lam₁ ω) t := rfl

/-- Sample paths of `canonicalTelegraphX` are everywhere continuous on `ℝ≥0`. -/
theorem continuous_canonicalTelegraphX (x : ℝ) (j₀ : Fin 2) (c₀ c₁ lam₀ lam₁ : ℝ)
    (ω : UnitExpSpace) : Continuous (canonicalTelegraphX x j₀ c₀ c₁ lam₀ lam₁ · ω) :=
  continuous_telegraphPos x c₀ c₁ j₀ (telegraphInterarrivals j₀ lam₀ lam₁ ω)

/-- Joint measurability of `(x, ω) ↦ canonicalTelegraphX x j₀ c₀ c₁ lam₀ lam₁ t ω`. -/
theorem measurable_canonicalTelegraphX_uncurry (j₀ : Fin 2) (c₀ c₁ lam₀ lam₁ : ℝ) (t : ℝ≥0) :
    Measurable (fun p : ℝ × UnitExpSpace ↦ canonicalTelegraphX p.1 j₀ c₀ c₁ lam₀ lam₁ t p.2) :=
  measurable_telegraphPos_seq (fun n ↦ measurable_telegraphInterarrivals j₀ lam₀ lam₁ n) c₀ c₁ j₀ t

/-- Measurability of `canonicalTelegraphX x j₀ c₀ c₁ lam₀ lam₁ t`. -/
@[fun_prop]
theorem measurable_canonicalTelegraphX (x : ℝ) (j₀ : Fin 2) (c₀ c₁ lam₀ lam₁ : ℝ) (t : ℝ≥0) :
    Measurable (canonicalTelegraphX x j₀ c₀ c₁ lam₀ lam₁ t) :=
  (measurable_canonicalTelegraphX_uncurry j₀ c₀ c₁ lam₀ lam₁ t).comp
    (measurable_const.prodMk measurable_id)

/-- Joint measurability in `(t, x, ω)` of `canonicalTelegraphX`. -/
theorem measurable_canonicalTelegraphX_prod (j₀ : Fin 2) (c₀ c₁ lam₀ lam₁ : ℝ) :
    Measurable (fun q : ℝ≥0 × (ℝ × UnitExpSpace) ↦
      canonicalTelegraphX q.2.1 j₀ c₀ c₁ lam₀ lam₁ q.1 q.2.2) :=
  measurable_uncurry_of_continuous_of_measurable
    (u := fun t (p : ℝ × UnitExpSpace) ↦ canonicalTelegraphX p.1 j₀ c₀ c₁ lam₀ lam₁ t p.2)
    (fun p ↦ continuous_canonicalTelegraphX p.1 j₀ c₀ c₁ lam₀ lam₁ p.2)
    (fun t ↦ measurable_canonicalTelegraphX_uncurry j₀ c₀ c₁ lam₀ lam₁ t)

/-- Abstract characterization of a 1D telegraph process with drift `(X, D, N)` starting at `x`
with initial direction `j₀`, speeds `c₀, c₁ > 0`, and switching rates `lam₀, lam₁ > 0`. -/
def IsDriftTelegraphProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (D : ℝ≥0 → Ω → Fin 2) (N : ℝ≥0 → Ω → ℕ)
    (x : ℝ) (j₀ : Fin 2) (c₀ c₁ lam₀ lam₁ : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ 0 < c₀ ∧ 0 < c₁ ∧ 0 < lam₀ ∧ 0 < lam₁ ∧
    ∃ T : ℕ → Ω → ℝ≥0, (∀ n, Measurable (T n)) ∧ iIndepFun T P ∧
      (∀ n, HasLaw (fun ω ↦ (T n ω : ℝ))
        (expMeasure (telegraphRate lam₀ lam₁ (j₀ + Fin.ofNat 2 n))) P) ∧
      (∀ᵐ ω ∂P, ∀ t, X t ω = telegraphPos x c₀ c₁ j₀ (fun n ↦ T n ω) t ∧
        D t ω = telegraphDirOfSeq j₀ (fun n ↦ T n ω) t ∧
        N t ω = telegraphCountOfSeq (fun n ↦ T n ω) t)

theorem isDriftTelegraphProcess_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (D : ℝ≥0 → Ω → Fin 2) (N : ℝ≥0 → Ω → ℕ)
    (x : ℝ) (j₀ : Fin 2) (c₀ c₁ lam₀ lam₁ : ℝ) :
    IsDriftTelegraphProcess P X D N x j₀ c₀ c₁ lam₀ lam₁ ↔
      IsProbabilityMeasure P ∧ 0 < c₀ ∧ 0 < c₁ ∧ 0 < lam₀ ∧ 0 < lam₁ ∧
        ∃ T : ℕ → Ω → ℝ≥0, (∀ n, Measurable (T n)) ∧ iIndepFun T P ∧
          (∀ n, HasLaw (fun ω ↦ (T n ω : ℝ))
            (expMeasure (telegraphRate lam₀ lam₁ (j₀ + Fin.ofNat 2 n))) P) ∧
          (∀ᵐ ω ∂P, ∀ t, X t ω = telegraphPos x c₀ c₁ j₀ (fun n ↦ T n ω) t ∧
            D t ω = telegraphDirOfSeq j₀ (fun n ↦ T n ω) t ∧
            N t ω = telegraphCountOfSeq (fun n ↦ T n ω) t) := Iff.rfl

/-- Symmetric (driftless) 1D telegraph process predicate with speed `c > 0` and rate `lam > 0`. -/
def IsTelegraphProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (D : ℝ≥0 → Ω → Fin 2) (N : ℝ≥0 → Ω → ℕ)
    (x : ℝ) (j₀ : Fin 2) (c lam : ℝ) : Prop :=
  IsDriftTelegraphProcess P X D N x j₀ c c lam lam

theorem isTelegraphProcess_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (D : ℝ≥0 → Ω → Fin 2) (N : ℝ≥0 → Ω → ℕ)
    (x : ℝ) (j₀ : Fin 2) (c lam : ℝ) :
    IsTelegraphProcess P X D N x j₀ c lam ↔
      IsDriftTelegraphProcess P X D N x j₀ c c lam lam := Iff.rfl

@[simp, grind =]
theorem isTelegraphProcess_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (D : ℝ≥0 → Ω → Fin 2) (N : ℝ≥0 → Ω → ℕ)
    (x : ℝ) (j₀ : Fin 2) (c lam : ℝ) :
    IsTelegraphProcess P X D N x j₀ c lam ↔
      IsDriftTelegraphProcess P X D N x j₀ c c lam lam := Iff.rfl

/-- Canonical realization of `IsDriftTelegraphProcess` on `UnitExpSpace` under `unitExpProb`. -/
theorem isDriftTelegraphProcess_canonical (x : ℝ) (j₀ : Fin 2) {c₀ c₁ lam₀ lam₁ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) :
    IsDriftTelegraphProcess unitExpProb
      (canonicalTelegraphX x j₀ c₀ c₁ lam₀ lam₁) (canonicalTelegraphDir j₀ lam₀ lam₁)
      (canonicalTelegraphCount j₀ lam₀ lam₁) x j₀ c₀ c₁ lam₀ lam₁ := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  refine ⟨inferInstance, hc₀, hc₁, hlam₀, hlam₁,
    fun n ω ↦ telegraphInterarrivals j₀ lam₀ lam₁ ω n,
    fun n ↦ measurable_telegraphInterarrivals j₀ lam₀ lam₁ n, ?_, fun n ↦ ?_,
    Eventually.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩⟩
  · have hindep : iIndepFun (fun (n : ℕ) (ω : UnitExpSpace) ↦ ω n) unitExpProb := by
      rw [unitExpProb_def]
      exact iIndepFun_infinitePi (X := fun _ (u : ℝ≥0) ↦ u) fun _ ↦ measurable_id
    exact hindep.comp (fun n u ↦ u / Real.toNNReal (telegraphRate lam₀ lam₁ (j₀ + Fin.ofNat 2 n)))
      (fun _ ↦ measurable_id.div_const _)
  · have hr := telegraphRate_pos hlam₀ hlam₁ (j₀ + Fin.ofNat 2 n)
    have hcoord : HasLaw (fun ω : UnitExpSpace ↦ ω n) (TauCeti.Probability.nnrealExpMeasure 1)
        unitExpProb := by
      rw [unitExpProb_def]
      exact (measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1) n).hasLaw
    exact (show (fun ω : UnitExpSpace ↦ (telegraphInterarrivals j₀ lam₀ lam₁ ω n : ℝ)) =
        (fun u : ℝ≥0 ↦ (u : ℝ) / telegraphRate lam₀ lam₁ (j₀ + Fin.ofNat 2 n)) ∘ fun ω ↦ ω n
      from by ext ω; rw [Function.comp_apply, telegraphInterarrivals_apply, NNReal.coe_div,
        Real.coe_toNNReal _ hr.le]) ▸ (hasLaw_nnrealExp_div hr).comp hcoord

/-- Canonical realization of `IsTelegraphProcess` on `UnitExpSpace` under `unitExpProb`. -/
theorem isTelegraphProcess_canonical (x : ℝ) (j₀ : Fin 2) {c lam : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) :
    IsTelegraphProcess unitExpProb (canonicalTelegraphX x j₀ c c lam lam)
      (canonicalTelegraphDir j₀ lam lam) (canonicalTelegraphCount j₀ lam lam) x j₀ c lam :=
  isDriftTelegraphProcess_canonical x j₀ hc hc hlam hlam

/-- In any driftless `IsTelegraphProcess`, `N t` has law `poissonMeasure (Real.toNNReal lam * t)`.
-/
theorem IsTelegraphProcess.hasLaw_count_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 2} {N : ℝ≥0 → Ω → ℕ}
    {x : ℝ} {j₀ : Fin 2} {c lam : ℝ}
    (h : IsTelegraphProcess P X D N x j₀ c lam) (t : ℝ≥0) :
    HasLaw (N t) (poissonMeasure (Real.toNNReal lam * t)) P := by
  rcases h with ⟨hP, _, _, hlam, _, T, hT, hindep, hlaw, hae⟩
  have hlaw' (n : ℕ) : HasLaw (fun ω ↦ (T n ω : ℝ))
      (expMeasure ((Real.toNNReal lam : ℝ≥0) : ℝ)) P := by
    simpa [telegraphRate_eq_self, Real.coe_toNNReal _ hlam.le] using hlaw n
  refine (TauCeti.Probability.hasLaw_renewalCountNat_poissonMeasure hindep hlaw' t).congr ?_
  filter_upwards [hae] with ω hω; rw [(hω t).2.2, telegraphCountOfSeq_seq]

/-- In any driftless `IsTelegraphProcess`, future count increments are independent of the count
history through time `t`. -/
theorem IsTelegraphProcess.indepFun_count_future_history {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 2} {N : ℝ≥0 → Ω → ℕ}
    {x : ℝ} {j₀ : Fin 2} {c lam : ℝ}
    (h : IsTelegraphProcess P X D N x j₀ c lam) (t : ℝ≥0) :
    IndepFun (fun ω (s : ℝ≥0) ↦ N (t + s) ω - N t ω) (fun ω (s : Iic t) ↦ N s ω) P := by
  rcases h with ⟨hP, _, _, hlam, _, T, hT, hindep, hlaw, hae⟩
  have hlaw' (n : ℕ) : HasLaw (fun ω ↦ (T n ω : ℝ))
      (expMeasure ((Real.toNNReal lam : ℝ≥0) : ℝ)) P := by
    simpa [telegraphRate_eq_self, Real.coe_toNNReal _ hlam.le] using hlaw n
  refine (TauCeti.Probability.indepFun_renewalCountNat_future_history_of_expMeasure
    hT hindep hlaw' t).congr ?_ ?_
  · filter_upwards [hae] with ω hω; funext s
    rw [(hω (t + s)).2.2, (hω t).2.2, telegraphCountOfSeq_seq, telegraphCountOfSeq_seq]
  · filter_upwards [hae] with ω hω; funext s; rw [(hω s).2.2, telegraphCountOfSeq_seq]

private lemma exists_measurePreserving_canonical_of_isDriftTelegraphProcess
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 2} {N : ℝ≥0 → Ω → ℕ}
    {x : ℝ} {j₀ : Fin 2} {c₀ c₁ lam₀ lam₁ : ℝ}
    (h : IsDriftTelegraphProcess P X D N x j₀ c₀ c₁ lam₀ lam₁) :
    ∃ Φ : Ω → UnitExpSpace, MeasurePreserving Φ P unitExpProb ∧
      ∀ᵐ ω ∂P, ∀ t, X t ω = canonicalTelegraphX x j₀ c₀ c₁ lam₀ lam₁ t (Φ ω) := by
  rcases h with ⟨hP, _, _, hlam₀, hlam₁, T, hT, hindep, hlaw, hae⟩
  let Φ : Ω → UnitExpSpace :=
    fun ω n ↦ T n ω * Real.toNNReal (telegraphRate lam₀ lam₁ (j₀ + Fin.ofNat 2 n))
  have hΦ_indep : iIndepFun (fun n ω ↦ Φ ω n) P := hindep.comp
    (fun n u ↦ u * Real.toNNReal (telegraphRate lam₀ lam₁ (j₀ + Fin.ofNat 2 n)))
    (fun _ ↦ measurable_id.mul_const _)
  have hΦ_law (n : ℕ) : HasLaw (fun ω ↦ Φ ω n) (TauCeti.Probability.nnrealExpMeasure 1) P := by
    let r := telegraphRate lam₀ lam₁ (j₀ + Fin.ofNat 2 n)
    have hr := telegraphRate_pos hlam₀ hlam₁ (j₀ + Fin.ofNat 2 n)
    have hreal : HasLaw (fun ω ↦ (Φ ω n : ℝ)) (expMeasure 1) P := by
      rw [show (fun ω ↦ (Φ ω n : ℝ)) = (fun y : ℝ ↦ r * y) ∘ fun ω ↦ (T n ω : ℝ) from by
        ext ω; rw [Function.comp_apply, NNReal.coe_mul, Real.coe_toNNReal _ hr.le, mul_comm]]
      have hl := (hasLaw_map (measurable_const_mul r).aemeasurable).comp (hlaw n)
      rwa [TauCeti.Probability.expMeasure_map_const_mul hr, div_self hr.ne'] at hl
    rw [show (fun ω ↦ Φ ω n) = Real.toNNReal ∘ fun ω ↦ (Φ ω n : ℝ) by ext ω; simp,
      TauCeti.Probability.nnrealExpMeasure_def]
    exact (hasLaw_map measurable_real_toNNReal.aemeasurable).comp hreal
  have hmap : P.map Φ = unitExpProb := by
    rw [hΦ_indep.map_fun_eq_infinitePi_map (fun n ↦ (hT n).mul_const _), unitExpProb_def]
    congr 1; funext n; exact (hΦ_law n).map_eq
  refine ⟨Φ, ⟨measurable_pi_iff.mpr fun n ↦ (hT n).mul_const _, hmap⟩, ?_⟩
  filter_upwards [hae] with ω hω t
  have hseq : telegraphInterarrivals j₀ lam₀ lam₁ (Φ ω) = fun n ↦ T n ω := by
    funext n
    have hr := Real.toNNReal_pos.mpr (telegraphRate_pos hlam₀ hlam₁ (j₀ + Fin.ofNat 2 n))
    simp only [telegraphInterarrivals_apply, Φ, mul_div_cancel_right₀ _ hr.ne']
  rw [canonicalTelegraphX_apply, hseq]; exact (hω t).1

end CanonicalAndAbstractTelegraph

/-! ### 3. Exit Times from `[a, b]`, Tail Bounds, Renewal Equations, and ODEs -/

section TelegraphExitAndRenewal

/-- Canonical first exit time of `canonicalTelegraphX x j₀ c₀ c₁ lam₀ lam₁` from `[a, b]`. -/
noncomputable def canonicalTelegraphExitTime (x : ℝ) (j₀ : Fin 2)
    (c₀ c₁ lam₀ lam₁ a b : ℝ) : UnitExpSpace → WithTop ℝ≥0 :=
  strictFirstExitTime (canonicalTelegraphX x j₀ c₀ c₁ lam₀ lam₁) (Set.Icc a b)

theorem canonicalTelegraphExitTime_def (x : ℝ) (j₀ : Fin 2) (c₀ c₁ lam₀ lam₁ a b : ℝ) :
    canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b =
      strictFirstExitTime (canonicalTelegraphX x j₀ c₀ c₁ lam₀ lam₁) (Set.Icc a b) := rfl

@[simp, grind =]
theorem canonicalTelegraphExitTime_apply (x : ℝ) (j₀ : Fin 2) (c₀ c₁ lam₀ lam₁ a b : ℝ)
    (ω : UnitExpSpace) :
    canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ω =
      strictFirstExitTime (canonicalTelegraphX x j₀ c₀ c₁ lam₀ lam₁) (Set.Icc a b) ω := rfl

/-- Joint Borel measurability of `(x, ω) ↦ canonicalTelegraphExitTime x ... ω`. -/
theorem measurable_canonicalTelegraphExitTime_uncurry (j₀ : Fin 2) (c₀ c₁ lam₀ lam₁ a b : ℝ) :
    Measurable (fun p : ℝ × UnitExpSpace ↦
      canonicalTelegraphExitTime p.1 j₀ c₀ c₁ lam₀ lam₁ a b p.2) :=
  measurable_strictFirstExitTime_uncurry_of_isClosed isClosed_Icc
    (fun x ω ↦ continuous_canonicalTelegraphX x j₀ c₀ c₁ lam₀ lam₁ ω)
    (fun t ↦ measurable_canonicalTelegraphX_uncurry j₀ c₀ c₁ lam₀ lam₁ t)

/-- Measurability of `canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b`. -/
@[fun_prop]
theorem measurable_canonicalTelegraphExitTime (x : ℝ) (j₀ : Fin 2) (c₀ c₁ lam₀ lam₁ a b : ℝ) :
    Measurable (canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b) :=
  (measurable_canonicalTelegraphExitTime_uncurry j₀ c₀ c₁ lam₀ lam₁ a b).comp
    (measurable_const.prodMk measurable_id)

/-- Exit position of `canonicalTelegraphX x j₀ c₀ c₁ lam₀ lam₁` from `[a, b]` at
`canonicalTelegraphExitTime`. -/
noncomputable def canonicalTelegraphExitPos (x : ℝ) (j₀ : Fin 2)
    (c₀ c₁ lam₀ lam₁ a b : ℝ) (ω : UnitExpSpace) : ℝ :=
  canonicalTelegraphX x j₀ c₀ c₁ lam₀ lam₁
    ((canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ω).untopD 0) ω

theorem canonicalTelegraphExitPos_def (x : ℝ) (j₀ : Fin 2)
    (c₀ c₁ lam₀ lam₁ a b : ℝ) (ω : UnitExpSpace) :
    canonicalTelegraphExitPos x j₀ c₀ c₁ lam₀ lam₁ a b ω =
      canonicalTelegraphX x j₀ c₀ c₁ lam₀ lam₁
        ((canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ω).untopD 0) ω := rfl

/-- Joint Borel measurability of `(x, ω) ↦ canonicalTelegraphExitPos x ... ω`. -/
theorem measurable_canonicalTelegraphExitPos_uncurry (j₀ : Fin 2) (c₀ c₁ lam₀ lam₁ a b : ℝ) :
    Measurable (fun p : ℝ × UnitExpSpace ↦
      canonicalTelegraphExitPos p.1 j₀ c₀ c₁ lam₀ lam₁ a b p.2) :=
  (measurable_canonicalTelegraphX_prod j₀ c₀ c₁ lam₀ lam₁).comp
    (((measurable_canonicalTelegraphExitTime_uncurry j₀ c₀ c₁ lam₀ lam₁ a b).untopD 0).prodMk
      measurable_id)

/-- Measurability of `canonicalTelegraphExitPos x j₀ c₀ c₁ lam₀ lam₁ a b`. -/
@[fun_prop]
theorem measurable_canonicalTelegraphExitPos (x : ℝ) (j₀ : Fin 2)
    (c₀ c₁ lam₀ lam₁ a b : ℝ) :
    Measurable (canonicalTelegraphExitPos x j₀ c₀ c₁ lam₀ lam₁ a b) :=
  (measurable_canonicalTelegraphExitPos_uncurry j₀ c₀ c₁ lam₀ lam₁ a b).comp
    (measurable_const.prodMk measurable_id)

/-- Conditional probability that the canonical telegraph process starting at `(x, j₀)` exits
`[a, b]` through `b`. -/
noncomputable def telegraphExitUpperProb (a b c₀ c₁ lam₀ lam₁ : ℝ) (j₀ : Fin 2) (x : ℝ) : ℝ :=
  unitExpProb.real {ω | canonicalTelegraphX x j₀ c₀ c₁ lam₀ lam₁
    ((canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ω).untopD 0) ω = b}

theorem telegraphExitUpperProb_def (a b c₀ c₁ lam₀ lam₁ : ℝ) (j₀ : Fin 2) (x : ℝ) :
    telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ j₀ x =
      unitExpProb.real {ω | canonicalTelegraphX x j₀ c₀ c₁ lam₀ lam₁
        ((canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ω).untopD 0) ω = b} := rfl

/-- Nonnegativity of `telegraphExitUpperProb`. -/
theorem telegraphExitUpperProb_nonneg (a b c₀ c₁ lam₀ lam₁ : ℝ) (j₀ : Fin 2) (x : ℝ) :
    0 ≤ telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ j₀ x := measureReal_nonneg

/-- Upper bound `telegraphExitUpperProb ≤ 1`. -/
theorem telegraphExitUpperProb_le_one (a b c₀ c₁ lam₀ lam₁ : ℝ) (j₀ : Fin 2) (x : ℝ) :
    telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ j₀ x ≤ 1 := measureReal_le_one

/-- Borel measurability of `x ↦ telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ j₀ x`. -/
theorem measurable_telegraphExitUpperProb (a b c₀ c₁ lam₀ lam₁ : ℝ) (j₀ : Fin 2) :
    Measurable (telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ j₀) := by
  let S : Set (ℝ × UnitExpSpace) :=
    {p | canonicalTelegraphExitPos p.1 j₀ c₀ c₁ lam₀ lam₁ a b p.2 = b}
  have hS : MeasurableSet S :=
    (measurable_canonicalTelegraphExitPos_uncurry j₀ c₀ c₁ lam₀ lam₁ a b)
      (measurableSet_singleton b)
  rw [show telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ j₀ =
      fun x ↦ (unitExpProb (Prod.mk x ⁻¹' S)).toReal from by
    ext x; simp [telegraphExitUpperProb_def, measureReal_def, S, canonicalTelegraphExitPos]]
  exact (measurable_measure_prodMk_left hS).ennreal_toReal

/-- Conditional mean first exit time of the canonical telegraph process starting at `(x, j₀)`
from `[a, b]`. -/
noncomputable def telegraphMeanExitTime (a b c₀ c₁ lam₀ lam₁ : ℝ) (j₀ : Fin 2) (x : ℝ) : ℝ :=
  ∫ ω, (((canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ω).untopD 0 : ℝ≥0) : ℝ)
    ∂unitExpProb

theorem telegraphMeanExitTime_def (a b c₀ c₁ lam₀ lam₁ : ℝ) (j₀ : Fin 2) (x : ℝ) :
    telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ j₀ x =
      ∫ ω, (((canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ω).untopD 0 : ℝ≥0) : ℝ)
        ∂unitExpProb := rfl

/-- Nonnegativity of `telegraphMeanExitTime`. -/
theorem telegraphMeanExitTime_nonneg (a b c₀ c₁ lam₀ lam₁ : ℝ) (j₀ : Fin 2) (x : ℝ) :
    0 ≤ telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ j₀ x :=
  integral_nonneg fun _ ↦ NNReal.coe_nonneg _

/-- Borel measurability of `x ↦ telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ j₀ x`. -/
theorem measurable_telegraphMeanExitTime (a b c₀ c₁ lam₀ lam₁ : ℝ) (j₀ : Fin 2) :
    Measurable (telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ j₀) :=
  ((((measurable_canonicalTelegraphExitTime_uncurry j₀ c₀ c₁ lam₀ lam₁ a b).untopD
    0).coe_nnreal_real).stronglyMeasurable.integral_prod_right' (ν := unitExpProb)).measurable

private lemma exitTime_ae_eq_canonical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 2} {N : ℝ≥0 → Ω → ℕ}
    {x : ℝ} {j₀ : Fin 2} {c₀ c₁ lam₀ lam₁ : ℝ}
    (h : IsDriftTelegraphProcess P X D N x j₀ c₀ c₁ lam₀ lam₁) (a b : ℝ) :
    ∃ Φ : Ω → UnitExpSpace, MeasurePreserving Φ P unitExpProb ∧
      (∀ᵐ ω ∂P, ∀ t, X t ω = canonicalTelegraphX x j₀ c₀ c₁ lam₀ lam₁ t (Φ ω)) ∧
      (strictFirstExitTime X (Set.Icc a b) =ᵐ[P]
        canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ∘ Φ) := by
  obtain ⟨Φ, hΦ, hae⟩ := exists_measurePreserving_canonical_of_isDriftTelegraphProcess h
  refine ⟨Φ, hΦ, hae, ?_⟩
  filter_upwards [hae] with ω hω
  simp only [Function.comp_apply, canonicalTelegraphExitTime_apply, strictFirstExitTime_apply]
  congr 1; ext t; simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨r, hr, hrt, hr_not⟩ <;> exact ⟨r, hr, hrt, by simpa [hω r] using hr_not⟩

/-- Law invariance of the interval exit time across all `IsDriftTelegraphProcess` realizations. -/
theorem IsDriftTelegraphProcess.map_exitTime_eq_canonical {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 2} {N : ℝ≥0 → Ω → ℕ}
    {x : ℝ} {j₀ : Fin 2} {c₀ c₁ lam₀ lam₁ : ℝ}
    (h : IsDriftTelegraphProcess P X D N x j₀ c₀ c₁ lam₀ lam₁) (a b : ℝ) :
    P.map (strictFirstExitTime X (Set.Icc a b)) =
      unitExpProb.map (canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b) := by
  obtain ⟨Φ, hΦ, _, hτ⟩ := exitTime_ae_eq_canonical h a b
  have hm := measurable_canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b
  rw [Measure.map_congr hτ, ← Measure.map_map hm hΦ.measurable, hΦ.map_eq]

/-- Invariance of the upper exit probability across all `IsDriftTelegraphProcess` realizations. -/
theorem IsDriftTelegraphProcess.probReal_exit_upper_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 2} {N : ℝ≥0 → Ω → ℕ}
    {x : ℝ} {j₀ : Fin 2} {c₀ c₁ lam₀ lam₁ : ℝ}
    (h : IsDriftTelegraphProcess P X D N x j₀ c₀ c₁ lam₀ lam₁) (a b : ℝ) :
    P.real {ω | X ((strictFirstExitTime X (Set.Icc a b) ω).untopD 0) ω = b} =
      telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ j₀ x := by
  obtain ⟨Φ, hΦ, hae, hτ⟩ := exitTime_ae_eq_canonical h a b
  have hcongr : {ω | X ((strictFirstExitTime X (Set.Icc a b) ω).untopD 0) ω = b} =ᵐ[P]
      Φ ⁻¹' (canonicalTelegraphExitPos x j₀ c₀ c₁ lam₀ lam₁ a b ⁻¹' {b}) := by
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [hae, hτ] with ω hω ht
    simp only [mem_preimage, mem_singleton_iff, canonicalTelegraphExitPos, ht,
      Function.comp_apply, hω _]
  rw [measureReal_congr hcongr, ← map_measureReal_apply hΦ.measurable
      ((measurable_canonicalTelegraphExitPos x j₀ c₀ c₁ lam₀ lam₁ a b) (measurableSet_singleton b)),
    hΦ.map_eq, telegraphExitUpperProb_def]
  rfl

/-- Invariance of the mean exit time across all `IsDriftTelegraphProcess` realizations. -/
theorem IsDriftTelegraphProcess.integral_exitTime_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 2} {N : ℝ≥0 → Ω → ℕ}
    {x : ℝ} {j₀ : Fin 2} {c₀ c₁ lam₀ lam₁ : ℝ}
    (h : IsDriftTelegraphProcess P X D N x j₀ c₀ c₁ lam₀ lam₁) (a b : ℝ) :
    ∫ ω, (((strictFirstExitTime X (Set.Icc a b) ω).untopD 0 : ℝ≥0) : ℝ) ∂P =
      telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ j₀ x := by
  obtain ⟨Φ, hΦ, _, hτ⟩ := exitTime_ae_eq_canonical h a b
  have hcongr :
      (fun ω ↦ (((strictFirstExitTime X (Set.Icc a b) ω).untopD 0 : ℝ≥0) : ℝ)) =ᵐ[P]
      fun ω ↦ (((canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b (Φ ω)).untopD
        0 : ℝ≥0) : ℝ) := by
    filter_upwards [hτ] with ω ht; rw [ht, Function.comp_apply]
  rw [integral_congr_ae hcongr, telegraphMeanExitTime_def, ← hΦ.map_eq,
    integral_map hΦ.measurable.aemeasurable]
  exact (((measurable_canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b).untopD
    0).coe_nnreal_real).aestronglyMeasurable

/-- Unconditional upper-endpoint exit probability with equiprobable initial directions. -/
noncomputable def telegraphExitUpperProbUncond (a b c₀ c₁ lam₀ lam₁ x : ℝ) : ℝ :=
  (telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 0 x +
    telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 1 x) / 2

theorem telegraphExitUpperProbUncond_def (a b c₀ c₁ lam₀ lam₁ x : ℝ) :
    telegraphExitUpperProbUncond a b c₀ c₁ lam₀ lam₁ x =
      (telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 0 x +
        telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 1 x) / 2 := rfl

/-- Unconditional mean exit time with equiprobable initial directions. -/
noncomputable def telegraphMeanExitTimeUncond (a b c₀ c₁ lam₀ lam₁ x : ℝ) : ℝ :=
  (telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 0 x +
    telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 1 x) / 2

theorem telegraphMeanExitTimeUncond_def (a b c₀ c₁ lam₀ lam₁ x : ℝ) :
    telegraphMeanExitTimeUncond a b c₀ c₁ lam₀ lam₁ x =
      (telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 0 x +
        telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 1 x) / 2 := rfl

/-- Equiprobable probability measure on `Bool` (`1/2` on `false`, `1/2` on `true`). -/
noncomputable def equiprobBoolProb : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

theorem equiprobBoolProb_def :
    equiprobBoolProb = (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true) := rfl

/-- `equiprobBoolProb` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureEquiprobBoolProb : IsProbabilityMeasure equiprobBoolProb where
  measure_univ := by
    rw [equiprobBoolProb_def]
    simp only [smul_apply, add_apply, measure_univ, smul_eq_mul, one_add_one_eq_two, one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Equiprobable initial-direction product measure on `Bool × UnitExpSpace`. -/
noncomputable def uncondTelegraphProb : Measure (Bool × UnitExpSpace) :=
  equiprobBoolProb.prod unitExpProb

theorem uncondTelegraphProb_def :
    uncondTelegraphProb = equiprobBoolProb.prod unitExpProb := rfl

/-- `uncondTelegraphProb` is a probability measure on `Bool × UnitExpSpace`. -/
instance instIsProbabilityMeasureUncondTelegraphProb :
    IsProbabilityMeasure uncondTelegraphProb := by rw [uncondTelegraphProb_def]; infer_instance

/-- Canonical unconditional telegraph position process on `Bool × UnitExpSpace`. -/
noncomputable def canonicalUncondTelegraphX (x c₀ c₁ lam₀ lam₁ : ℝ) (t : ℝ≥0)
    (z : Bool × UnitExpSpace) : ℝ :=
  canonicalTelegraphX x (if z.1 then 1 else 0) c₀ c₁ lam₀ lam₁ t z.2

/-- Canonical unconditional telegraph direction process on `Bool × UnitExpSpace`. -/
noncomputable def canonicalUncondTelegraphDir (lam₀ lam₁ : ℝ) (t : ℝ≥0)
    (z : Bool × UnitExpSpace) : Fin 2 :=
  canonicalTelegraphDir (if z.1 then 1 else 0) lam₀ lam₁ t z.2

/-- Canonical unconditional telegraph switch-count process on `Bool × UnitExpSpace`. -/
noncomputable def canonicalUncondTelegraphCount (lam₀ lam₁ : ℝ) (t : ℝ≥0)
    (z : Bool × UnitExpSpace) : ℕ :=
  canonicalTelegraphCount (if z.1 then 1 else 0) lam₀ lam₁ t z.2

/-- Canonical unconditional interval exit time on `Bool × UnitExpSpace`. -/
noncomputable def canonicalUncondTelegraphExitTime (x c₀ c₁ lam₀ lam₁ a b : ℝ) :
    Bool × UnitExpSpace → WithTop ℝ≥0 :=
  strictFirstExitTime (canonicalUncondTelegraphX x c₀ c₁ lam₀ lam₁) (Set.Icc a b)

private lemma measurable_canonicalUncondTelegraphExitTime (x c₀ c₁ lam₀ lam₁ a b : ℝ) :
    Measurable (canonicalUncondTelegraphExitTime x c₀ c₁ lam₀ lam₁ a b) := by
  refine measurable_strictFirstExitTime_of_isClosed isClosed_Icc
    (fun z ↦ continuous_canonicalTelegraphX x (if z.1 then 1 else 0) c₀ c₁ lam₀ lam₁ z.2)
    (fun t ↦ ?_)
  have hite : canonicalUncondTelegraphX x c₀ c₁ lam₀ lam₁ t = fun z ↦
      if z.1 = true then canonicalTelegraphX x 1 c₀ c₁ lam₀ lam₁ t z.2
      else canonicalTelegraphX x 0 c₀ c₁ lam₀ lam₁ t z.2 := by
    ext ⟨b0, ω⟩; cases b0 <;> rfl
  rw [hite]
  exact Measurable.ite (measurable_fst (measurableSet_singleton true))
    ((measurable_canonicalTelegraphX x 1 c₀ c₁ lam₀ lam₁ t).comp measurable_snd)
    ((measurable_canonicalTelegraphX x 0 c₀ c₁ lam₀ lam₁ t).comp measurable_snd)

/-- Under `uncondTelegraphProb`, the probability of exiting `[a, b]` through `b` equals
`telegraphExitUpperProbUncond`. -/
theorem probReal_uncondTelegraph_exit_upper_eq (a b c₀ c₁ lam₀ lam₁ x : ℝ) :
    uncondTelegraphProb.real {z | canonicalUncondTelegraphX x c₀ c₁ lam₀ lam₁
      ((canonicalUncondTelegraphExitTime x c₀ c₁ lam₀ lam₁ a b z).untopD 0) z = b} =
      telegraphExitUpperProbUncond a b c₀ c₁ lam₀ lam₁ x := by
  let S : Set (Bool × UnitExpSpace) := {z | canonicalUncondTelegraphX x c₀ c₁ lam₀ lam₁
    ((canonicalUncondTelegraphExitTime x c₀ c₁ lam₀ lam₁ a b z).untopD 0) z = b}
  have hS : MeasurableSet S := by
    have hev : (fun z : Bool × UnitExpSpace ↦ canonicalUncondTelegraphX x c₀ c₁ lam₀ lam₁
        ((canonicalUncondTelegraphExitTime x c₀ c₁ lam₀ lam₁ a b z).untopD 0) z) =
        fun z ↦ if z.1 = true then canonicalTelegraphExitPos x 1 c₀ c₁ lam₀ lam₁ a b z.2
          else canonicalTelegraphExitPos x 0 c₀ c₁ lam₀ lam₁ a b z.2 := by
      ext ⟨b0, ω⟩; cases b0 <;> simp [canonicalUncondTelegraphExitTime, canonicalUncondTelegraphX,
        canonicalTelegraphExitPos, strictFirstExitTime_apply, canonicalTelegraphExitTime_apply]
    exact (hev ▸ Measurable.ite (measurable_fst (measurableSet_singleton true))
      ((measurable_canonicalTelegraphExitPos x 1 c₀ c₁ lam₀ lam₁ a b).comp measurable_snd)
      ((measurable_canonicalTelegraphExitPos x 0 c₀ c₁ lam₀ lam₁ a b).comp measurable_snd))
      (measurableSet_singleton b)
  rw [measureReal_def, uncondTelegraphProb_def, Measure.prod_apply hS, equiprobBoolProb_def,
    lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  simp only [telegraphExitUpperProbUncond_def, telegraphExitUpperProb_def, measureReal_def,
    canonicalTelegraphExitPos, show Prod.mk false ⁻¹' S =
      {ω | canonicalTelegraphExitPos x 0 c₀ c₁ lam₀ lam₁ a b ω = b} from rfl,
    show Prod.mk true ⁻¹' S =
      {ω | canonicalTelegraphExitPos x 1 c₀ c₁ lam₀ lam₁ a b ω = b} from rfl]
  ring

/-- Under `uncondTelegraphProb`, the expected exit time from `[a, b]` equals
`telegraphMeanExitTimeUncond`. -/
theorem integral_uncondTelegraph_exitTime_eq (a b c₀ c₁ lam₀ lam₁ x : ℝ)
    (hint₀ : Integrable (fun ω ↦
      (((canonicalTelegraphExitTime x 0 c₀ c₁ lam₀ lam₁ a b ω).untopD 0 : ℝ≥0) : ℝ)) unitExpProb)
    (hint₁ : Integrable (fun ω ↦
      (((canonicalTelegraphExitTime x 1 c₀ c₁ lam₀ lam₁ a b ω).untopD 0 : ℝ≥0) : ℝ))
        unitExpProb) :
    ∫ z, (((canonicalUncondTelegraphExitTime x c₀ c₁ lam₀ lam₁ a b z).untopD 0 : ℝ≥0) : ℝ)
      ∂uncondTelegraphProb = telegraphMeanExitTimeUncond a b c₀ c₁ lam₀ lam₁ x := by
  let F : Bool × UnitExpSpace → ℝ := fun z ↦
    (((canonicalUncondTelegraphExitTime x c₀ c₁ lam₀ lam₁ a b z).untopD 0 : ℝ≥0) : ℝ)
  have hF_meas : Measurable F :=
    ((measurable_canonicalUncondTelegraphExitTime x c₀ c₁ lam₀ lam₁ a b).untopD 0).coe_nnreal_real
  have hF_int : Integrable F uncondTelegraphProb := by
    rw [uncondTelegraphProb_def, integrable_prod_iff hF_meas.aestronglyMeasurable]
    exact ⟨Eventually.of_forall fun b ↦ by cases b <;> [exact hint₀; exact hint₁],
      Integrable.of_finite⟩
  rw [uncondTelegraphProb_def, integral_prod F hF_int, equiprobBoolProb_def,
    integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp)), integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul,
    telegraphMeanExitTimeUncond_def, telegraphMeanExitTime_def, F]
  change (1 / 2 : ℝ) * (∫ ω, (((canonicalTelegraphExitTime x 0 c₀ c₁ lam₀ lam₁ a b ω).untopD
      0 : ℝ≥0) : ℝ) ∂unitExpProb +
      ∫ ω, (((canonicalTelegraphExitTime x 1 c₀ c₁ lam₀ lam₁ a b ω).untopD 0 : ℝ≥0) : ℝ)
        ∂unitExpProb) = _
  ring

private lemma map_snd_cond_equiprob {b : Bool} :
    (cond uncondTelegraphProb {z : Bool × UnitExpSpace | z.1 = b}).map Prod.snd = unitExpProb := by
  have hb_meas : MeasurableSet {z : Bool × UnitExpSpace | z.1 = b} :=
    measurable_fst (measurableSet_singleton b)
  have hmeas_b : uncondTelegraphProb {z : Bool × UnitExpSpace | z.1 = b} = 1 / 2 := by
    rw [uncondTelegraphProb_def, show {z : Bool × UnitExpSpace | z.1 = b} = {b} ×ˢ Set.univ by
      ext z; simp, Measure.prod_prod, measure_univ, mul_one, equiprobBoolProb_def]
    cases b <;> simp [Measure.dirac_apply']
  ext s hs
  rw [Measure.map_apply measurable_snd hs, cond_apply hb_meas, hmeas_b,
    show {z : Bool × UnitExpSpace | z.1 = b} ∩ Prod.snd ⁻¹' s = {b} ×ˢ s by ext z; simp,
    uncondTelegraphProb_def, Measure.prod_prod, equiprobBoolProb_def]
  have hdir : ((1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)) {b} = 1 / 2 := by
    cases b <;> simp [Measure.dirac_apply']
  rw [hdir, ENNReal.inv_mul_cancel_left (by simp) (by simp)]

private lemma isDriftTelegraphProcess_cond_bool {b : Bool} {x c₀ c₁ lam₀ lam₁ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) :
    IsDriftTelegraphProcess
      (cond uncondTelegraphProb {z : Bool × UnitExpSpace | z.1 = b})
      (canonicalUncondTelegraphX x c₀ c₁ lam₀ lam₁)
      (canonicalUncondTelegraphDir lam₀ lam₁)
      (canonicalUncondTelegraphCount lam₀ lam₁)
      x (if b then 1 else 0) c₀ c₁ lam₀ lam₁ := by
  let P := cond uncondTelegraphProb {z : Bool × UnitExpSpace | z.1 = b}
  have hb_meas : MeasurableSet {z : Bool × UnitExpSpace | z.1 = b} :=
    measurable_fst (measurableSet_singleton b)
  have hpos_b : uncondTelegraphProb {z : Bool × UnitExpSpace | z.1 = b} ≠ 0 := by
    rw [uncondTelegraphProb_def, show {z : Bool × UnitExpSpace | z.1 = b} = {b} ×ˢ Set.univ by
      ext z; simp, Measure.prod_prod, measure_univ, mul_one, equiprobBoolProb_def]
    cases b <;> simp [Measure.dirac_apply']
  have : IsProbabilityMeasure P := cond_isProbabilityMeasure hpos_b
  rcases isDriftTelegraphProcess_canonical x (if b then 1 else 0) hc₀ hc₁ hlam₀ hlam₁ with
    ⟨_, _, _, _, _, T, hT, hindep, hlaw, hae⟩
  have hmp : MeasurePreserving Prod.snd P unitExpProb := ⟨measurable_snd, map_snd_cond_equiprob⟩
  refine ⟨inferInstance, hc₀, hc₁, hlam₀, hlam₁, fun n z ↦ T n z.2,
    fun n ↦ (hT n).comp measurable_snd, ?_, fun n ↦ (hlaw n).comp hmp.hasLaw, ?_⟩
  · change iIndepFun (fun n ↦ T n ∘ Prod.snd) P
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun n ↦ (hT n).comp measurable_snd),
      show (fun (z : Bool × UnitExpSpace) (n : ℕ) ↦ (T n ∘ Prod.snd) z) =
        (fun ω n ↦ T n ω) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_iff.mpr hT) measurable_snd, hmp.map_eq,
      (iIndepFun_iff_map_fun_eq_infinitePi_map hT).mp hindep]
    congr 1; funext n; simp [← Measure.map_map (hT n) measurable_snd, hmp.map_eq]
  · filter_upwards [ae_cond_mem hb_meas, hmp.quasiMeasurePreserving.ae hae] with z hz hzt t
    have hzb : z.1 = b := hz
    simp only [canonicalUncondTelegraphX, canonicalUncondTelegraphDir,
      canonicalUncondTelegraphCount, hzb]
    exact hzt t

/-- Conditioning the equiprobable model on `z.1 = false` yields `IsDriftTelegraphProcess` with
`j₀ = 0`. -/
theorem isDriftTelegraphProcess_cond_false {x c₀ c₁ lam₀ lam₁ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) :
    IsDriftTelegraphProcess
      (cond uncondTelegraphProb {z : Bool × UnitExpSpace | z.1 = false})
      (canonicalUncondTelegraphX x c₀ c₁ lam₀ lam₁)
      (canonicalUncondTelegraphDir lam₀ lam₁)
      (canonicalUncondTelegraphCount lam₀ lam₁)
      x 0 c₀ c₁ lam₀ lam₁ :=
  isDriftTelegraphProcess_cond_bool hc₀ hc₁ hlam₀ hlam₁

/-- Conditioning the equiprobable model on `z.1 = true` yields `IsDriftTelegraphProcess` with
`j₀ = 1`. -/
theorem isDriftTelegraphProcess_cond_true {x c₀ c₁ lam₀ lam₁ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) :
    IsDriftTelegraphProcess
      (cond uncondTelegraphProb {z : Bool × UnitExpSpace | z.1 = true})
      (canonicalUncondTelegraphX x c₀ c₁ lam₀ lam₁)
      (canonicalUncondTelegraphDir lam₀ lam₁)
      (canonicalUncondTelegraphCount lam₀ lam₁)
      x 1 c₀ c₁ lam₀ lam₁ :=
  isDriftTelegraphProcess_cond_bool hc₀ hc₁ hlam₀ hlam₁

/-- Almost surely under `unitExpProb`, all coordinates and alternating interarrivals are positive
and the arrival times diverge to `∞`. -/
theorem ae_interarrivals_pos_and_tendsto (j₀ : Fin 2) {lam₀ lam₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) :
    ∀ᵐ ω ∂unitExpProb, (∀ n, 0 < ω n) ∧
      (∀ n, 0 < telegraphInterarrivals j₀ lam₀ lam₁ ω n) ∧
      Tendsto (fun m ↦ ∑ i ∈ Finset.range m, telegraphInterarrivals j₀ lam₀ lam₁ ω i)
        atTop atTop := by
  let c : ℕ → ℝ≥0 := fun n ↦ (Real.toNNReal (telegraphRate lam₀ lam₁ (j₀ + Fin.ofNat 2 n)))⁻¹
  let c₀' : ℝ≥0 := (Real.toNNReal (max lam₀ lam₁))⁻¹
  have hc₀' : 0 < c₀' :=
    inv_pos.mpr (Real.toNNReal_pos.mpr (lt_of_lt_of_le hlam₀ (le_max_left _ _)))
  have hc_ge (n : ℕ) : c₀' ≤ c n := by
    refine inv_anti₀ (Real.toNNReal_pos.mpr (telegraphRate_pos hlam₀ hlam₁ _))
      (Real.toNNReal_mono ?_)
    generalize hj : j₀ + Fin.ofNat 2 n = j
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  filter_upwards [ae_forall_pos_and_tendsto_arrival_unitExpProb hc₀' hc_ge] with ω ⟨hpos, htend⟩
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · by_contra! hle
    simpa [le_bot_iff.mp hle] using hpos n
  · simpa [telegraphInterarrivals_apply, c, div_eq_inv_mul] using hpos n
  · simpa only [TauCeti.Probability.arrival_def, c, div_eq_inv_mul,
      telegraphInterarrivals_apply] using htend

private lemma unitExpProb_sum_gt_four_mul_le (n : ℕ) :
    unitExpProb {ω : UnitExpSpace | 4 * (n : ℝ) < ∑ i ∈ Finset.range n, (ω i : ℝ)} ≤
      ENNReal.ofReal ((2 * Real.exp (-2)) ^ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  have hcoord (i : ℕ) : HasLaw (fun ω : UnitExpSpace ↦ ω i)
      (TauCeti.Probability.nnrealExpMeasure 1) unitExpProb := by
    rw [unitExpProb_def]
    exact (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1) i).hasLaw
  have hindep_nat : iIndepFun (fun (i : ℕ) (ω : UnitExpSpace) ↦ ω i) unitExpProb := by
    rw [unitExpProb_def]
    exact iIndepFun_infinitePi (X := fun _ (u : ℝ≥0) ↦ u) fun _ ↦ measurable_id
  let f : ℝ≥0 → ℝ := fun u ↦ Real.exp ((1 / 2 : ℝ) * (u : ℝ))
  have hf_meas : Measurable f := by fun_prop
  have hl_one : HasLaw (fun u : ℝ≥0 ↦ (u : ℝ)) (expMeasure 1)
      (TauCeti.Probability.nnrealExpMeasure 1) := by simpa using hasLaw_nnrealExp_div one_pos
  have hf_int_one : Integrable f (TauCeti.Probability.nnrealExpMeasure 1) := by
    rw [show f = (fun x : ℝ ↦ Real.exp ((1 / 2 : ℝ) * x)) ∘ fun u : ℝ≥0 ↦ (u : ℝ) from rfl,
      ← integrable_map_measure (by fun_prop) hl_one.aemeasurable, hl_one.map_eq]
    exact (TauCeti.Probability.integrable_exp_mul_expMeasure_iff one_pos).mpr (by norm_num)
  have hf_mean : ∫ u, f u ∂TauCeti.Probability.nnrealExpMeasure 1 = 2 := by
    rw [show f = (fun x : ℝ ↦ Real.exp ((1 / 2 : ℝ) * x)) ∘ fun u : ℝ≥0 ↦ (u : ℝ) from rfl,
      hl_one.integral_comp (by fun_prop : Measurable fun x : ℝ ↦
        Real.exp ((1 / 2 : ℝ) * x)).aestronglyMeasurable]
    have hmgf := TauCeti.Probability.mgf_id_expMeasure one_pos (by norm_num : (1 / 2 : ℝ) < 1)
    simp only [mgf, id_eq] at hmgf; linarith
  let proj : UnitExpSpace → Fin n → ℝ≥0 := fun ω i ↦ ω i.1
  let Pprod : (Fin n → ℝ≥0) → ℝ := fun x ↦ ∏ i : Fin n, f (x i)
  have hproj : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hPprod : Measurable Pprod :=
    Finset.measurable_fun_prod _ fun i _ ↦ hf_meas.comp (measurable_pi_apply i)
  have hmap_pi : unitExpProb.map proj =
      Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.nnrealExpMeasure 1) := by
    rw [(hindep_nat.precomp (g := (Fin.val : Fin n → ℕ)) Fin.val_injective).map_fun_eq_pi_map
      (fun i : Fin n ↦ (measurable_pi_apply i.1).aemeasurable)]
    congr 1; funext i; exact (hcoord i.1).map_eq
  have hprod_int : Integrable (fun ω : UnitExpSpace ↦ ∏ i : Fin n, f (ω i.1)) unitExpProb :=
    (integrable_map_measure hPprod.aestronglyMeasurable hproj.aemeasurable).mp
      (hmap_pi ▸ Integrable.fin_nat_prod fun _ ↦ hf_int_one)
  have hprod_eval : ∫ ω : UnitExpSpace, (∏ i : Fin n, f (ω i.1)) ∂unitExpProb = 2 ^ n := by
    rw [show (fun ω ↦ ∏ i : Fin n, f (ω i.1)) = fun ω ↦ Pprod (proj ω) from rfl,
      ← integral_map hproj.aemeasurable hPprod.aestronglyMeasurable, hmap_pi,
      MeasureTheory.integral_fin_nat_prod_eq_prod (μ := fun _ : Fin n ↦
        TauCeti.Probability.nnrealExpMeasure 1) (fun _ ↦ f)]
    simp [hf_mean]
  have hsub : {ω : UnitExpSpace | 4 * (n : ℝ) < ∑ i ∈ Finset.range n, (ω i : ℝ)} ⊆
      {ω : UnitExpSpace | Real.exp (2 * (n : ℝ)) ≤ ∏ i : Fin n, f (ω i.1)} := by
    intro ω hω; simp only [mem_ofPred_eq] at hω ⊢
    have hsum_eq := Fin.sum_univ_eq_sum_range (fun i ↦ (ω i : ℝ)) n
    rw [show ∏ i : Fin n, f (ω i.1) =
        Real.exp ((1 / 2 : ℝ) * ∑ i ∈ Finset.range n, (ω i : ℝ)) by
      simp only [f, ← Real.exp_sum, ← Finset.mul_sum, hsum_eq], Real.exp_le_exp]
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)
    hprod_int (Real.exp (2 * (n : ℝ)))
  have h1 := (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_nonneg _)).trans
    (hmarkov.trans_eq hprod_eval)
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (((le_div_iff₀' (Real.exp_pos _)).mpr h1).trans_eq ?_)
  rw [mul_pow, Real.exp_neg, mul_comm (2 : ℝ) (n : ℝ), Real.exp_nat_mul, div_eq_mul_inv, inv_pow]

/-- Uniform geometric tail bound on `canonicalTelegraphExitTime` over `x ∈ Set.Icc a b` and
`j₀ : Fin 2`. -/
theorem exists_uniform_geometric_tail_canonicalTelegraphExitTime
    {a b c₀ c₁ lam₀ lam₁ : ℝ} (hab : a < b) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) :
    ∃ L₀ > 0, ∃ p₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ (j₀ : Fin 2) (x : ℝ), x ∈ Set.Icc a b →
      ∀ n : ℕ,
        unitExpProb {ω | ((n : ℝ≥0) * Real.toNNReal L₀ : WithTop ℝ≥0) <
          canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ω} ≤
          2 * ENNReal.ofReal ((1 - p₀) ^ n) := by
  let cmin := min c₀ c₁; let lmin := min lam₀ lam₁; let lmax := max lam₀ lam₁
  have hcmin : 0 < cmin := lt_min hc₀ hc₁; have hlmin : 0 < lmin := lt_min hlam₀ hlam₁
  have hlmax : 0 < lmax := lt_of_lt_of_le hlam₀ (le_max_left _ _)
  let L₀ : ℝ := 4 / lmin; have hL₀ : 0 < L₀ := div_pos (by norm_num) hlmin
  let δ : ℝ := (b - a) / cmin; have hδ : 0 < δ := div_pos (sub_pos.mpr hab) hcmin
  let q₁ : ℝ := 2 * Real.exp (-2); have hq₁_pos : 0 < q₁ := by positivity
  have hq₁_lt : q₁ < 1 := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ < Real.exp 1 * Real.exp 1 := mul_lt_mul hexp1 hexp1.le (by norm_num) (Real.exp_pos 1).le
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [show q₁ = 2 / Real.exp 2 by simp [q₁, Real.exp_neg, div_eq_mul_inv]]
    exact (div_lt_one (Real.exp_pos 2)).mpr (by linarith)
  let q₂ : ℝ := 1 - Real.exp (-(lmax * δ))
  have hq₂_nn : 0 ≤ q₂ := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  let q : ℝ := max q₁ q₂
  have hq_lt : q < 1 := max_lt hq₁_lt (sub_lt_self 1 (Real.exp_pos _))
  refine ⟨L₀, hL₀, 1 - q, ⟨sub_pos.mpr hq_lt,
    sub_lt_self 1 (lt_of_lt_of_le hq₁_pos (le_max_left _ _))⟩, fun j₀ x hx n ↦ ?_⟩
  rw [sub_sub_cancel]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · calc unitExpProb _ ≤ 1 := prob_le_one
      _ ≤ 2 * ENNReal.ofReal (q ^ 0) := by simp
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  have hindep_nat : iIndepFun (fun (i : ℕ) (ω : UnitExpSpace) ↦ ω i) unitExpProb := by
    rw [unitExpProb_def]
    exact iIndepFun_infinitePi (X := fun _ (u : ℝ≥0) ↦ u) fun _ ↦ measurable_id
  have hcoord (i : ℕ) : HasLaw (fun ω : UnitExpSpace ↦ ω i)
      (TauCeti.Probability.nnrealExpMeasure 1) unitExpProb := by
    rw [unitExpProb_def]
    exact (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1) i).hasLaw
  let E_sum : Set UnitExpSpace := {ω | 4 * (n : ℝ) < ∑ i ∈ Finset.range n, (ω i : ℝ)}
  let E_pref : Set UnitExpSpace := ⋂ i ∈ Finset.range n, {ω | (ω i : ℝ) ≤ lmax * δ}
  have hsub : {ω | ((n : ℝ≥0) * Real.toNNReal L₀ : WithTop ℝ≥0) <
      canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ω} ∩
      {ω | (∀ i, 0 < ω i) ∧ (∀ i, 0 < telegraphInterarrivals j₀ lam₀ lam₁ ω i) ∧
        Tendsto (fun m ↦ ∑ i ∈ Finset.range m, telegraphInterarrivals j₀ lam₀ lam₁ ω i)
          atTop atTop} ⊆ E_sum ∪ E_pref := by
    intro ω ⟨hτ, _, _, htend⟩
    let T := telegraphInterarrivals j₀ lam₀ lam₁ ω
    by_cases hsum : (n : ℝ≥0) * Real.toNNReal L₀ < ∑ i ∈ Finset.range n, T i
    · left
      have hreal : (n : ℝ) * L₀ < ∑ i ∈ Finset.range n, (T i : ℝ) := by
        simpa [Real.coe_toNNReal _ hL₀.le] using NNReal.coe_lt_coe.mpr hsum
      have hT_le : ∑ i ∈ Finset.range n, (T i : ℝ) ≤
          (∑ i ∈ Finset.range n, (ω i : ℝ)) / lmin := by
        rw [Finset.sum_div]; refine Finset.sum_le_sum fun i _ ↦ ?_
        have hr : lmin ≤ telegraphRate lam₀ lam₁ (j₀ + Fin.ofNat 2 i) := by
          generalize hj : j₀ + Fin.ofNat 2 i = j
          fin_cases j <;> [exact min_le_left _ _; exact min_le_right _ _]
        simp only [T, telegraphInterarrivals_apply, NNReal.coe_div,
          Real.coe_toNNReal _ (telegraphRate_pos hlam₀ hlam₁ _).le]
        exact div_le_div_of_nonneg_left (ω i).2 hlmin hr
      have hmul := mul_lt_mul_of_pos_left (hreal.trans_le hT_le) hlmin
      rwa [mul_div_cancel₀ _ hlmin.ne', show lmin * ((n : ℝ) * L₀) = 4 * (n : ℝ) by
        dsimp only [L₀]; field_simp [hlmin.ne']] at hmul
    · right
      have hSn_lt : ((∑ i ∈ Finset.range n, T i : ℝ≥0) : WithTop ℝ≥0) <
          canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ω :=
        lt_of_le_of_lt (WithTop.coe_le_coe.mpr (not_lt.mp hsum)) hτ
      simp only [E_pref, mem_iInter, mem_ofPred_eq, Finset.mem_range]; intro i hi
      have hX0 : canonicalTelegraphX x j₀ c₀ c₁ lam₀ lam₁ 0 ω ∈ Set.Icc a b := by
        simpa [canonicalTelegraphX_apply, telegraphPos_zero] using hx
      have hXi := mem_of_lt_strictFirstExitTime_of_mem hX0 (lt_of_le_of_lt (WithTop.coe_le_coe.mpr
        (Finset.sum_le_sum_of_subset (Finset.range_mono hi.le))) hSn_lt)
      have hXi1 := mem_of_lt_strictFirstExitTime_of_mem hX0 (lt_of_le_of_lt (WithTop.coe_le_coe.mpr
        (Finset.sum_le_sum_of_subset (Finset.range_mono hi))) hSn_lt)
      have hdiff : canonicalTelegraphX x j₀ c₀ c₁ lam₀ lam₁ (∑ r ∈ Finset.range (i + 1), T r) ω -
          canonicalTelegraphX x j₀ c₀ c₁ lam₀ lam₁ (∑ r ∈ Finset.range i, T r) ω =
          telegraphVel c₀ c₁ (j₀ + Fin.ofNat 2 i) * (T i : ℝ) := by
        rw [canonicalTelegraphX_apply, canonicalTelegraphX_apply,
          telegraphPos_arrival htend (i + 1), telegraphPos_arrival htend i, Finset.sum_range_succ]
        ring
      have habs : |telegraphVel c₀ c₁ (j₀ + Fin.ofNat 2 i)| * (T i : ℝ) ≤ b - a := by
        have hTnn : 0 ≤ (T i : ℝ) := (T i).2
        rw [← abs_of_nonneg hTnn, ← abs_mul, ← hdiff, abs_le]
        constructor <;> linarith [hXi.1, hXi.2, hXi1.1, hXi1.2]
      have hc_Ti : (T i : ℝ) ≤ δ :=
        (le_div_iff₀' hcmin).mpr ((mul_le_mul_of_nonneg_right
          (abs_telegraphVel_ge_min hc₀ hc₁ _) (T i).2).trans habs)
      have hrate_le : telegraphRate lam₀ lam₁ (j₀ + Fin.ofNat 2 i) ≤ lmax := by
        generalize hj : j₀ + Fin.ofNat 2 i = j
        fin_cases j <;> [exact le_max_left _ _; exact le_max_right _ _]
      rw [show (T i : ℝ) = (ω i : ℝ) / telegraphRate lam₀ lam₁ (j₀ + Fin.ofNat 2 i) by
        simp [T, telegraphInterarrivals_apply,
          Real.coe_toNNReal _ (telegraphRate_pos hlam₀ hlam₁ _).le],
        div_le_iff₀ (telegraphRate_pos hlam₀ hlam₁ _)] at hc_Ti
      exact hc_Ti.trans ((mul_le_mul_of_nonneg_left hrate_le hδ.le).trans_eq (mul_comm _ _))
  have hE_sum : unitExpProb E_sum ≤ ENNReal.ofReal (q ^ n) :=
    (unitExpProb_sum_gt_four_mul_le n).trans
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hq₁_pos.le (le_max_left _ _) n))
  have hE_pref : unitExpProb E_pref ≤ ENNReal.ofReal (q ^ n) := by
    have hind := hindep_nat.meas_biInter (S := Finset.range n)
      fun _ _ ↦ ⟨{u : ℝ≥0 | (u : ℝ) ≤ lmax * δ},
        measurableSet_le measurable_coe_nnreal_real measurable_const, rfl⟩
    rw [show E_pref = ⋂ i ∈ Finset.range n, (fun ω : UnitExpSpace ↦ ω i) ⁻¹'
      {u : ℝ≥0 | (u : ℝ) ≤ lmax * δ} from rfl, hind]
    have hterm (i : ℕ) : unitExpProb ((fun ω : UnitExpSpace ↦ ω i) ⁻¹'
        {u : ℝ≥0 | (u : ℝ) ≤ lmax * δ}) = ENNReal.ofReal q₂ := by
      rw [← Measure.map_apply (measurable_pi_apply i)
        (measurableSet_le measurable_coe_nnreal_real measurable_const), (hcoord i).map_eq,
        show {u : ℝ≥0 | (u : ℝ) ≤ lmax * δ} = {u : ℝ≥0 | lmax * δ < (u : ℝ)}ᶜ by ext u; simp,
        measure_compl (measurableSet_lt measurable_const measurable_coe_nnreal_real)
          (measure_ne_top _ _), measure_univ]
      have hgt := probReal_nnrealExp_div_gt one_pos (mul_pos hlmax hδ).le
      simp only [div_one, one_mul] at hgt
      rw [← ofReal_measureReal, hgt, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ (Real.exp_nonneg _)]
    rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_const, Finset.card_range,
      ← ENNReal.ofReal_pow hq₂_nn]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hq₂_nn (le_max_right _ _) n)
  calc unitExpProb {ω | ((n : ℝ≥0) * Real.toNNReal L₀ : WithTop ℝ≥0) <
        canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ω}
      = unitExpProb ({ω | ((n : ℝ≥0) * Real.toNNReal L₀ : WithTop ℝ≥0) <
          canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ω} ∩
          {ω | (∀ i, 0 < ω i) ∧ (∀ i, 0 < telegraphInterarrivals j₀ lam₀ lam₁ ω i) ∧
            Tendsto (fun m ↦ ∑ i ∈ Finset.range m, telegraphInterarrivals j₀ lam₀ lam₁ ω i)
              atTop atTop}) :=
          (measure_inter_conull (ae_iff.mp (ae_interarrivals_pos_and_tendsto j₀ hlam₀ hlam₁))).symm
    _ ≤ unitExpProb E_sum + unitExpProb E_pref := (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (q ^ n) + ENNReal.ofReal (q ^ n) := add_le_add hE_sum hE_pref
    _ = 2 * ENNReal.ofReal (q ^ n) := (two_mul _).symm

/-- Almost sure finiteness of `canonicalTelegraphExitTime` from `[a, b]` for `x ∈ [a, b]`. -/
theorem ae_canonicalTelegraphExitTime_lt_top {a b c₀ c₁ lam₀ lam₁ : ℝ} (hab : a < b)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (j₀ : Fin 2) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∀ᵐ ω ∂unitExpProb, canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ω < ⊤ := by
  obtain ⟨L₀, _, p₀, hp₀, hbound⟩ :=
    exists_uniform_geometric_tail_canonicalTelegraphExitTime hab hc₀ hc₁ hlam₀ hlam₁
  have h0 : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (1 - p₀) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp₀.2.le) (sub_lt_self 1 hp₀.1))
  have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp h0
  simp only [ENNReal.ofReal_zero] at h1
  have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ≥0∞) * ENNReal.ofReal ((1 - p₀) ^ n)) atTop (𝓝 0) :=
    h1.congr fun n ↦ by rw [Function.comp_apply, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat]
  have hzero : unitExpProb {ω | canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ω = ⊤} = 0 :=
    le_bot_iff.mp (ge_of_tendsto htend (Eventually.of_forall fun n ↦
      (measure_mono fun ω hω ↦ by
        rw [mem_ofPred_eq] at hω ⊢; rw [hω]; exact WithTop.coe_lt_top _).trans
        (hbound j₀ x hx n)))
  rw [ae_iff]; simpa only [not_lt_top_iff] using hzero

/-- Integrability of `(canonicalTelegraphExitTime ...).untopD 0` and uniform mean exit time bound
on `[a, b]`. -/
theorem integrable_canonicalTelegraphExitTime_and_uniform_bound
    {a b c₀ c₁ lam₀ lam₁ : ℝ} (hab : a < b) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) :
    ∃ M₀ ≥ 0, ∀ (j₀ : Fin 2) (x : ℝ), x ∈ Set.Icc a b →
      Integrable (fun ω ↦
        (((canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ω).untopD 0 : ℝ≥0) : ℝ))
          unitExpProb ∧
        telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ j₀ x ≤ M₀ := by
  obtain ⟨L₀, hL₀, p₀, hp₀, hbound⟩ :=
    exists_uniform_geometric_tail_canonicalTelegraphExitTime hab hc₀ hc₁ hlam₀ hlam₁
  let M₀ : ℝ := 2 * L₀ / p₀
  have hM₀_nn : 0 ≤ M₀ := div_nonneg (mul_nonneg (by norm_num) hL₀.le) hp₀.1.le
  refine ⟨M₀, hM₀_nn, fun j₀ x hx ↦ ?_⟩
  let f : UnitExpSpace → ℝ := fun ω ↦
    (((canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ω).untopD 0 : ℝ≥0) : ℝ)
  have hf_meas : Measurable f :=
    ((measurable_canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b).untopD 0).coe_nnreal_real
  have hpw (ω : UnitExpSpace) : ENNReal.ofReal (f ω) ≤ ∑' n : ℕ,
      ENNReal.ofReal L₀ * {ω' | (n : ℝ) * L₀ < f ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    by_cases hf0 : f ω = 0
    · simp [hf0]
    · have hf_pos : 0 < f ω := lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hf0)
      let m : ℕ := Nat.ceil (f ω / L₀)
      have hm_pos : 0 < m := Nat.ceil_pos.mpr (div_pos hf_pos hL₀)
      have hge : ∑ n ∈ Finset.range m,
          ENNReal.ofReal L₀ * {ω' | (n : ℝ) * L₀ < f ω'}.indicator (fun _ ↦ 1) ω =
          ∑ _n ∈ Finset.range m, ENNReal.ofReal L₀ := Finset.sum_congr rfl fun n hn ↦ by
        have hn_lt : (n : ℝ) < f ω / L₀ :=
          (by exact_mod_cast Nat.le_pred_of_lt (Finset.mem_range.mp hn) :
            (n : ℝ) ≤ ((m - 1 : ℕ) : ℝ)).trans_lt (by simpa [Nat.cast_sub hm_pos] using
            (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (div_pos hf_pos hL₀).le)))
        simp [Set.indicator_of_mem (show ω ∈ {ω' | (n : ℝ) * L₀ < f ω'} from
          (lt_div_iff₀ hL₀).mp hn_lt)]
      calc ENNReal.ofReal (f ω) ≤ ENNReal.ofReal ((m : ℝ) * L₀) :=
            ENNReal.ofReal_le_ofReal ((div_le_iff₀ hL₀).mp (Nat.le_ceil _))
        _ = ∑ _n ∈ Finset.range m, ENNReal.ofReal L₀ := by
          simp [ENNReal.ofReal_mul (Nat.cast_nonneg m)]
        _ = _ := hge.symm
        _ ≤ _ := sum_le_tsum (Finset.range m)
  have hlin_le : ∫⁻ ω, ENNReal.ofReal (f ω) ∂unitExpProb ≤ ENNReal.ofReal M₀ := by
    have h1 : ∫⁻ ω, ENNReal.ofReal (f ω) ∂unitExpProb ≤ ∑' n : ℕ,
        ENNReal.ofReal L₀ * unitExpProb {ω' | (n : ℝ) * L₀ < f ω'} := by
      refine (lintegral_mono hpw).trans_eq ?_
      rw [lintegral_tsum fun n ↦ (Measurable.const_mul (measurable_const.indicator
        (measurableSet_lt measurable_const hf_meas)) _).aemeasurable]
      refine tsum_congr fun n ↦ ?_
      have hSn : MeasurableSet {ω' | (n : ℝ) * L₀ < f ω'} :=
        measurableSet_lt measurable_const hf_meas
      rw [lintegral_const_mul _ (measurable_const.indicator hSn),
        lintegral_indicator hSn, lintegral_one, Measure.restrict_apply_univ]
    have hsub (n : ℕ) : {ω' | (n : ℝ) * L₀ < f ω'} ⊆
        {ω | ((n : ℝ≥0) * Real.toNNReal L₀ : WithTop ℝ≥0) <
          canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ω} := by
      intro ω hω; simp only [mem_ofPred_eq, f] at hω
      cases hτ : canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ω with
      | top => rw [hτ] at hω; simp only [WithTop.untopD_top, NNReal.coe_zero] at hω
               exact absurd hω (not_lt_of_ge (mul_nonneg (Nat.cast_nonneg n) hL₀.le))
      | coe r =>
        rw [hτ] at hω; simp only [WithTop.untopD_coe] at hω
        rw [mem_ofPred_eq, hτ, ← WithTop.coe_mul, WithTop.coe_lt_coe]
        exact NNReal.coe_lt_coe.mp (show (((n : ℝ≥0) * Real.toNNReal L₀ : ℝ≥0) : ℝ) < r from by
          simpa [NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ hL₀.le] using hω)
    have hterm (n : ℕ) : ENNReal.ofReal L₀ * unitExpProb {ω' | (n : ℝ) * L₀ < f ω'} ≤
        ENNReal.ofReal (2 * L₀) * ENNReal.ofReal ((1 - p₀) ^ n) := by
      refine (mul_le_mul_of_nonneg_left ((measure_mono (hsub n)).trans (hbound j₀ x hx n))
        bot_le).trans_eq ?_
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
    refine (h1.trans (tsum_le_tsum hterm)).trans_eq ?_
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg
      (sub_nonneg.mpr hp₀.2.le) n) (summable_geometric_of_lt_one (sub_nonneg.mpr hp₀.2.le)
        (sub_lt_self 1 hp₀.1)), tsum_geometric_of_lt_one (sub_nonneg.mpr hp₀.2.le)
        (sub_lt_self 1 hp₀.1), sub_sub_cancel, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
  have hint : Integrable f unitExpProb := ⟨hf_meas.aestronglyMeasurable, by
    dsimp only [HasFiniteIntegral]
    rw [show ∫⁻ ω, ‖f ω‖ₑ ∂unitExpProb = ∫⁻ ω, ENNReal.ofReal (f ω) ∂unitExpProb from
      lintegral_congr fun ω ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (NNReal.coe_nonneg _)]]
    exact hlin_le.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  rw [telegraphMeanExitTime_def, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _) hf_meas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hM₀_nn hlin_le

/-- Integrability of `(canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ·).untopD 0`
under `unitExpProb` for `x ∈ [a, b]`. -/
theorem integrable_canonicalTelegraphExitTime {a b c₀ c₁ lam₀ lam₁ : ℝ} (hab : a < b)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (j₀ : Fin 2) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    Integrable (fun ω ↦
      (((canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ω).untopD 0 : ℝ≥0) : ℝ))
        unitExpProb :=
  ((integrable_canonicalTelegraphExitTime_and_uniform_bound hab hc₀ hc₁ hlam₀
    hlam₁).choose_spec.2 j₀ x hx).1

end TelegraphExitAndRenewal

end Papers.arxiv_2605_05430

end
