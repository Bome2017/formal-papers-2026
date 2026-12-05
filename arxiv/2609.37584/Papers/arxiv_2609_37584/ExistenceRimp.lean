module

/- Source paper attribution (adapted work):
   Adapted from: Heiner Olbermann, Hidde Schönberger, "Formation of shear bands through
   discrete localized plastic increments", arXiv:2609.37584v1 (2026-09-29),
   https://arxiv.org/abs/2609.37584v1. Copyright (c) 2026 Heiner Olbermann, Hidde Schönberger,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Papers.arxiv_2609_37584.SettingBasic

import all Papers.arxiv_2609_37584.SettingBasic
import PaperLib.Analysis.EllipticBoundarySystems.KornClampedProof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Discrete `(RIMP)` Solutions, Continuity, Existence, and Uniform Grönwall / `BV` Bounds

Formalization of the discrete restricted incremental minimization problem `\eqref{eq:rimp}`,
strong continuity of `Dcal` and `Jcal`, existence of discrete `(RIMP)` solutions, and Step 1 of
Theorem 2.6 (`\label{thm:existence_rimp}`: Grönwall energy estimate, uniform jump-count bound,
and uniform `BV` total-variation bound) from Section 2 of Heiner Olbermann and Hidde Schönberger,
*Formation of shear bands through discrete localized plastic increments* (`arXiv:2609.37584v1`),
verified under standard Lean axioms. (Step 2 convergence to a constrained energetic solution and
Examples 2.1--2.3 are formalized in `ExistenceRimpConvergence.lean`.)

## Main declarations

* Discrete `(RIMP)` scheme (`\eqref{eq:rimp}`):
  `ElastoPlasticity.rimpGridTime`, `ElastoPlasticity.IsRimpSolution`,
  `ElastoPlasticity.rimpInterpolant`, `ElastoPlasticity.rimpJumpIndices`,
  `ElastoPlasticity.isLeftContPiecewiseConst_rimpInterpolant`,
  `ElastoPlasticity.mem_jumpSet_rimpInterpolant_iff`,
  `ElastoPlasticity.card_jumpFinset_rimpInterpolant`,
  `ElastoPlasticity.eVariationOn_rimpInterpolant_le`.
* Continuity and one-step / discrete existence:
  `ElastoPlasticity.Dcal_lipschitz`, `ElastoPlasticity.continuous_Dcal`,
  `ElastoPlasticity.zeroForceMinimizer_lipschitz`, `ElastoPlasticity.continuous_zeroForceMinimizer`,
  `ElastoPlasticity.continuousOn_reducedMinimizer_uncurry`,
  `ElastoPlasticity.continuousOn_Jcal_uncurry`, `ElastoPlasticity.continuous_Jcal_snd`,
  `ElastoPlasticity.exists_mem_stepMinimizers`, `ElastoPlasticity.exists_isRimpSolution`.
* Step 1 Grönwall energy, jump-count, and `BV` bounds:
  `ElastoPlasticity.gronwallConst`, `ElastoPlasticity.gronwallRate`,
  `ElastoPlasticity.gronwallExponent`, `ElastoPlasticity.ae_abs_energyTimeDeriv_le`,
  `ElastoPlasticity.exp_neg_gronwallExponent_mul_Jcal_antitone`,
  `ElastoPlasticity.rimp_gronwall_bound`, `ElastoPlasticity.rimp_jumpFinset_card_bound`,
  `ElastoPlasticity.rimp_eVariationOn_bound`.

## Source correspondence

Corresponds to `OlbermannSchonberger26.tex` (`arXiv:2609.37584v1`, Section 2):
* `\eqref{eq:rimp}` (lines 545--570): `rimpGridTime`, `IsRimpSolution`, `rimpInterpolant`.
* Theorem 2.6 Step 1 (`\label{thm:existence_rimp}`, lines 767--820): `exists_isRimpSolution`,
  `rimp_gronwall_bound`, `rimp_jumpFinset_card_bound`, `rimp_eVariationOn_bound`.

## Formalization notes

See `SettingBasic.lean` for Erratum 1 (`\label{def:ces}`, `\eqref{eq:EI}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_37584.ElastoPlasticity

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace Interval NNReal

/-! ### 1. Discrete `(RIMP)` Formulation and Left-Continuous Interpolants -/

section RimpDiscrete

/-- Uniform time grid point `t_k^N := k * T / N` for the discrete incremental scheme. -/
def rimpGridTime (T : ℝ) (N k : ℕ) : ℝ :=
  (k : ℝ) * T / (N : ℝ)

/-- Definitional unfolding of `rimpGridTime`. -/
theorem rimpGridTime_def (T : ℝ) (N k : ℕ) :
    rimpGridTime T N k = (k : ℝ) * T / (N : ℝ) := by rfl

/-- Initial grid time `t_0^N = 0`. -/
@[simp]
theorem rimpGridTime_zero (T : ℝ) (N : ℕ) : rimpGridTime T N 0 = 0 := by
  rw [rimpGridTime_def, Nat.cast_zero, zero_mul, zero_div]

/-- Final grid time `t_N^N = T` whenever `1 ≤ N`. -/
theorem rimpGridTime_self (T : ℝ) {N : ℕ} (hN : 1 ≤ N) : rimpGridTime T N N = T := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [rimpGridTime_def, mul_div_cancel_left₀ T hNr]

/-- Monotonicity of `rimpGridTime` in the step index. -/
theorem rimpGridTime_mono {T : ℝ} (hT : 0 ≤ T) (N : ℕ) {i j : ℕ} (hij : i ≤ j) :
    rimpGridTime T N i ≤ rimpGridTime T N j := by
  rw [rimpGridTime_def, rimpGridTime_def]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hT) (Nat.cast_nonneg N)

/-- Strict monotonicity of `rimpGridTime` when `0 < T` and `1 ≤ N`. -/
theorem rimpGridTime_strictMono {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) {i j : ℕ} (hij : i < j) :
    rimpGridTime T N i < rimpGridTime T N j := by
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [rimpGridTime_def, rimpGridTime_def]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hT) hNp

/-- Every grid time `t_k^N` with `k ≤ N` lies in `[0, T]`. -/
theorem rimpGridTime_mem_Icc {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    rimpGridTime T N k ∈ Icc 0 T :=
  ⟨(rimpGridTime_zero T N).symm.trans_le (rimpGridTime_mono hT N (Nat.zero_le k)),
   (rimpGridTime_mono hT N hk).trans_eq (rimpGridTime_self T hN)⟩

/-- Grid spacing `t_{k+1}^N - t_k^N = T / N`. -/
theorem rimpGridTime_succ_sub (T : ℝ) (N k : ℕ) :
    rimpGridTime T N (k + 1) - rimpGridTime T N k = T / (N : ℝ) := by
  rw [rimpGridTime_def, rimpGridTime_def, Nat.cast_add, Nat.cast_one]
  ring

/-- A discrete solution `(p_k)_{k=0}^N` of the restricted incremental minimization problem
starting from `p₀`. -/
def IsRimpSolution {n : ℕ} (S : ElastoPlasticSystem n) (p₀ : PlasticitySpace S.Ω) (N : ℕ)
    (pSeq : Fin (N + 1) → PlasticitySpace S.Ω) : Prop :=
  pSeq 0 = p₀ ∧
    ∀ k : Fin N, pSeq k.succ ∈ stepMinimizers S (rimpGridTime S.T N (k.1 + 1)) (pSeq k.castSucc)

/-- Definitional unfolding of `IsRimpSolution`. -/
theorem isRimpSolution_def {n : ℕ} (S : ElastoPlasticSystem n) (p₀ : PlasticitySpace S.Ω) (N : ℕ)
    (pSeq : Fin (N + 1) → PlasticitySpace S.Ω) :
    IsRimpSolution S p₀ N pSeq =
      (pSeq 0 = p₀ ∧
        ∀ k : Fin N,
          pSeq k.succ ∈ stepMinimizers S (rimpGridTime S.T N (k.1 + 1)) (pSeq k.castSucc)) := by
  rfl

/-- Left-continuous piecewise constant interpolant `p^N : ℝ → E` of a discrete sequence
`pSeq : Fin (N + 1) → E` on `[0, T]`: equals `pSeq 0` for `t ≤ 0`, `pSeq (k + 1)` on
`(k T / N, (k + 1) T / N]`, and `pSeq (Fin.last N)` for `t > T`. -/
def rimpInterpolant {E : Type*} (T : ℝ) (N : ℕ) (pSeq : Fin (N + 1) → E) (t : ℝ) : E :=
  if t ≤ 0 then pSeq 0
  else if T < t then pSeq (Fin.last N)
  else
    let idx := min (Nat.ceil (t * (N : ℝ) / T)) N
    pSeq ⟨idx, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- Indices `k : Fin N` at which the discrete sequence `pSeq` has a nonzero jump. -/
def rimpJumpIndices {E : Type*} {N : ℕ} (pSeq : Fin (N + 1) → E) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun k : Fin N ↦ pSeq k.succ ≠ pSeq k.castSucc)

/-- Membership characterization for `rimpJumpIndices`. -/
@[simp]
theorem mem_rimpJumpIndices_iff {E : Type*} {N : ℕ} (pSeq : Fin (N + 1) → E) (k : Fin N) :
    k ∈ rimpJumpIndices pSeq ↔ pSeq k.succ ≠ pSeq k.castSucc := by
  classical
  simp [rimpJumpIndices]

/-- Initial value `p^N(0) = pSeq 0`. -/
@[simp]
theorem rimpInterpolant_zero {E : Type*} (T : ℝ) (N : ℕ) (pSeq : Fin (N + 1) → E) :
    rimpInterpolant T N pSeq 0 = pSeq 0 := by
  rw [rimpInterpolant, ite_eq_left le_rfl]

/-- On each half-open grid interval `(t_k^N, t_{k+1}^N]`, `rimpInterpolant` takes value
`pSeq k.succ`. -/
theorem rimpInterpolant_Ioc {E : Type*} {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    (pSeq : Fin (N + 1) → E) (k : Fin N) {t : ℝ}
    (ht : t ∈ Ioc (rimpGridTime T N k.1) (rimpGridTime T N (k.1 + 1))) :
    rimpInterpolant T N pSeq t = pSeq k.succ := by
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : 0 < t :=
    (rimpGridTime_mem_Icc hT.le hN k.isLt.le).1.trans_lt ht.1
  have ht_le_T : t ≤ T :=
    ht.2.trans (rimpGridTime_mem_Icc hT.le hN (Nat.succ_le_of_lt k.isLt)).2
  have hceil_gt : k.1 < Nat.ceil (t * (N : ℝ) / T) := by
    refine Nat.lt_ceil.mpr ?_
    rw [lt_div_iff₀ hT]
    have h := ht.1
    rw [rimpGridTime_def, div_lt_iff₀ hNp] at h
    exact h
  have hceil_le : Nat.ceil (t * (N : ℝ) / T) ≤ k.1 + 1 := by
    refine Nat.ceil_le.mpr ?_
    rw [div_le_iff₀ hT]
    have h := ht.2
    rw [rimpGridTime_def, le_div_iff₀ hNp] at h
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hceil_eq : Nat.ceil (t * (N : ℝ) / T) = k.1 + 1 := by omega
  have hmin_eq : min (Nat.ceil (t * (N : ℝ) / T)) N = k.1 + 1 := by
    rw [hceil_eq, Nat.min_eq_left (Nat.succ_le_of_lt k.isLt)]
  rw [rimpInterpolant, ite_eq_right (not_le.mpr ht_pos), ite_eq_right (not_lt.mpr ht_le_T)]
  exact congrArg pSeq (Fin.ext hmin_eq)

/-- At every grid time `t_k^N` (`k : Fin (N + 1)`), `rimpInterpolant` evaluates to `pSeq k`. -/
theorem rimpInterpolant_gridTime {E : Type*} {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    (pSeq : Fin (N + 1) → E) (k : Fin (N + 1)) :
    rimpInterpolant T N pSeq (rimpGridTime T N k.1) = pSeq k := by
  cases k using Fin.cases with
  | zero => rw [Fin.val_zero, rimpGridTime_zero, rimpInterpolant_zero]
  | succ j =>
    have ht : rimpGridTime T N (j.1 + 1) ∈
        Ioc (rimpGridTime T N j.1) (rimpGridTime T N (j.1 + 1)) :=
      ⟨rimpGridTime_strictMono hT hN (Nat.lt_succ_self j.1), le_rfl⟩
    exact rimpInterpolant_Ioc hT hN pSeq j ht

private lemma exists_grid_Ico {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : t ∈ Ico 0 T) :
    ∃ k : Fin N, t ∈ Ico (rimpGridTime T N k.1) (rimpGridTime T N (k.1 + 1)) := by
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_nn : 0 ≤ t * (N : ℝ) / T := div_nonneg (mul_nonneg ht.1 hNp.le) hT.le
  have hx_lt : t * (N : ℝ) / T < (N : ℝ) := by
    rw [div_lt_iff₀ hT]
    have hmul : t * (N : ℝ) < T * (N : ℝ) := mul_lt_mul_of_pos_right ht.2 hNp
    linarith
  have hk_lt : Nat.floor (t * (N : ℝ) / T) < N := (Nat.floor_lt hx_nn).mpr hx_lt
  refine ⟨⟨Nat.floor (t * (N : ℝ) / T), hk_lt⟩, ?_, ?_⟩
  · rw [rimpGridTime_def, div_le_iff₀ hNp]
    exact (le_div_iff₀ hT).mp (Nat.floor_le hx_nn)
  · rw [rimpGridTime_def, lt_div_iff₀ hNp]
    have h1 := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t * (N : ℝ) / T))
    simpa [Nat.cast_add, Nat.cast_one] using h1

private lemma exists_grid_Ioc {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : t ∈ Ioc 0 T) :
    ∃ k : Fin N, t ∈ Ioc (rimpGridTime T N k.1) (rimpGridTime T N (k.1 + 1)) := by
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_pos : 0 < t * (N : ℝ) / T := div_pos (mul_pos ht.1 hNp) hT
  have hx_le : t * (N : ℝ) / T ≤ (N : ℝ) := by
    rw [div_le_iff₀ hT]
    have hmul : t * (N : ℝ) ≤ T * (N : ℝ) := mul_le_mul_of_nonneg_right ht.2 hNp.le
    linarith
  have hc_pos : 1 ≤ Nat.ceil (t * (N : ℝ) / T) := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hx_pos)
  have hc_le : Nat.ceil (t * (N : ℝ) / T) ≤ N := Nat.ceil_le.mpr hx_le
  let kNat := Nat.ceil (t * (N : ℝ) / T) - 1
  have hk_lt : kNat < N := by omega
  have hk_succ : kNat + 1 = Nat.ceil (t * (N : ℝ) / T) := by omega
  refine ⟨⟨kNat, hk_lt⟩, ?_, ?_⟩
  · rw [rimpGridTime_def, div_lt_iff₀ hNp]
    have hlt : (kNat : ℝ) < t * (N : ℝ) / T := Nat.lt_ceil.mp (by omega)
    exact (lt_div_iff₀ hT).mp hlt
  · rw [rimpGridTime_def, le_div_iff₀ hNp, hk_succ]
    exact (div_le_iff₀ hT).mp (Nat.le_ceil _)

/-- Right limit of `rimpInterpolant` on `[t_k^N, t_{k+1}^N)` equals `pSeq k.succ`. -/
theorem rightLimit_rimpInterpolant_of_Ico {E : Type*} [TopologicalSpace E] [T2Space E] [Nonempty E]
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) (pSeq : Fin (N + 1) → E) (k : Fin N) {t : ℝ}
    (ht : t ∈ Ico (rimpGridTime T N k.1) (rimpGridTime T N (k.1 + 1))) :
    rightLimit (rimpInterpolant T N pSeq) t = pSeq k.succ := by
  refine rightLimit_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
  exact (rimpInterpolant_Ioc hT hN pSeq k ⟨ht.1.trans_lt hs.1, hs.2.le⟩).symm

/-- Exact jump-set characterization for `rimpInterpolant`: jumps occur precisely at grid times
`t_k^N` (`k : Fin N`) where `pSeq k.succ ≠ pSeq k.castSucc`. -/
theorem mem_jumpSet_rimpInterpolant_iff {E : Type*} [TopologicalSpace E] [T2Space E] [Nonempty E]
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) (pSeq : Fin (N + 1) → E) (t : ℝ) :
    t ∈ jumpSet T (rimpInterpolant T N pSeq) ↔
      ∃ k : Fin N, t = rimpGridTime T N k.1 ∧ pSeq k.succ ≠ pSeq k.castSucc := by
  rw [mem_jumpSet_iff]
  constructor
  · rintro ⟨ht, hne⟩
    obtain ⟨k, hk⟩ := exists_grid_Ico hT hN ht
    have hrl : rightLimit (rimpInterpolant T N pSeq) t = pSeq k.succ :=
      rightLimit_rimpInterpolant_of_Ico hT hN pSeq k hk
    rcases eq_or_lt_of_le hk.1 with rfl | hlt
    · refine ⟨k, rfl, ?_⟩
      have hgt : rimpInterpolant T N pSeq (rimpGridTime T N k.1) = pSeq k.castSucc :=
        rimpInterpolant_gridTime hT hN pSeq k.castSucc
      rw [hgt, hrl] at hne
      exact hne.symm
    · have heq : rimpInterpolant T N pSeq t = pSeq k.succ :=
        rimpInterpolant_Ioc hT hN pSeq k ⟨hlt, hk.2.le⟩
      exact absurd (heq.trans hrl.symm) hne
  · rintro ⟨k, rfl, hne⟩
    refine ⟨⟨(rimpGridTime_mem_Icc hT.le hN k.isLt.le).1,
      (rimpGridTime_strictMono hT hN k.isLt).trans_eq (rimpGridTime_self T hN)⟩, ?_⟩
    have hgt : rimpInterpolant T N pSeq (rimpGridTime T N k.1) = pSeq k.castSucc :=
      rimpInterpolant_gridTime hT hN pSeq k.castSucc
    rw [hgt, rightLimit_rimpInterpolant_of_Ico hT hN pSeq k
        ⟨le_rfl, rimpGridTime_strictMono hT hN (Nat.lt_succ_self k.1)⟩]
    exact hne.symm

/-- Every `rimpInterpolant` (for `0 < T`, `1 ≤ N`) is left-continuous and piecewise constant with
finitely many jumps. -/
theorem isLeftContPiecewiseConst_rimpInterpolant {E : Type*} [TopologicalSpace E] [T2Space E]
    [Nonempty E] {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) (pSeq : Fin (N + 1) → E) :
    IsLeftContPiecewiseConst T (rimpInterpolant T N pSeq) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, fun a b ha hab hb hdisj t ht ↦ ?_⟩
  · obtain ⟨k, hk⟩ := exists_grid_Ioc hT hN ht
    have hval : rimpInterpolant T N pSeq t = pSeq k.succ := rimpInterpolant_Ioc hT hN pSeq k hk
    rw [ContinuousWithinAt, hval]
    refine tendsto_const_nhds.congr' ?_
    have hmem : Ioc (rimpGridTime T N k.1) t ∈ 𝓝[Icc 0 t] t := by
      refine mem_nhdsWithin.mpr ⟨Ioi (rimpGridTime T N k.1), isOpen_Ioi, hk.1, ?_⟩
      intro s ⟨hs1, hs2⟩
      exact ⟨hs1, hs2.2⟩
    filter_upwards [hmem] with s hs
    exact (rimpInterpolant_Ioc hT hN pSeq k ⟨hs.1, hs.2.trans hk.2⟩).symm
  · obtain ⟨k, hk⟩ := exists_grid_Ico hT hN ht
    refine ⟨pSeq k.succ, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hk.2] with s hs
    exact (rimpInterpolant_Ioc hT hN pSeq k ⟨hk.1.trans_lt hs.1, hs.2.le⟩).symm
  · have hsub : jumpSet T (rimpInterpolant T N pSeq) ⊆
        (fun k : Fin N ↦ rimpGridTime T N k.1) '' Set.univ := by
      intro t ht
      obtain ⟨k, rfl, _⟩ := (mem_jumpSet_rimpInterpolant_iff hT hN pSeq t).mp ht
      exact ⟨k, mem_univ k, rfl⟩
    exact (Set.finite_univ.image _).subset hsub
  · obtain ⟨ka, hka⟩ := exists_grid_Ico hT hN ⟨ha, hab.trans_le hb⟩
    obtain ⟨kt, hkt⟩ := exists_grid_Ioc hT hN ⟨ha.trans_lt ht.1, ht.2.trans hb⟩
    rw [rimpInterpolant_Ioc hT hN pSeq kt hkt, rightLimit_rimpInterpolant_of_Ico hT hN pSeq ka hka]
    have hle : ka.1 ≤ kt.1 := by
      by_contra hgt
      have hlt : kt.1 + 1 ≤ ka.1 := by omega
      have h1 : rimpGridTime T N (kt.1 + 1) ≤ rimpGridTime T N ka.1 := rimpGridTime_mono hT.le N hlt
      linarith [hka.1, hkt.2, ht.1]
    have hstep : ∀ j : ℕ, (hj : j ≤ kt.1) → ka.1 ≤ j →
        pSeq ⟨j + 1, Nat.succ_lt_succ (hj.trans_lt kt.isLt)⟩ = pSeq ka.succ := by
      intro j
      induction j with
      | zero =>
        intro _ hkaj
        have hka0 : ka.1 = 0 := by omega
        exact congrArg pSeq (Fin.ext (by simp [hka0]))
      | succ j ih =>
        intro hj hkaj
        rcases eq_or_lt_of_le hkaj with heq | hlt
        · exact congrArg pSeq (Fin.ext (by simp [heq]))
        · have hjN : j + 1 < N := hj.trans_lt kt.isLt
          let jf : Fin N := ⟨j + 1, hjN⟩
          have hnotJ : rimpGridTime T N jf.1 ∉ jumpSet T (rimpInterpolant T N pSeq) := by
            refine Set.disjoint_left.mp hdisj ⟨?_, ?_⟩
            · exact hka.2.trans_le (rimpGridTime_mono hT.le N (show ka.1 + 1 ≤ jf.1 by
                dsimp only [jf]; omega))
            · exact (rimpGridTime_mono hT.le N
                (show jf.1 ≤ kt.1 by dsimp only [jf]; omega)).trans_lt (hkt.1.trans_le ht.2)
          have hEq : pSeq jf.succ = pSeq jf.castSucc := by
            by_contra hne
            exact hnotJ ((mem_jumpSet_rimpInterpolant_iff hT hN pSeq _).mpr ⟨jf, rfl, hne⟩)
          exact hEq.trans (ih (by omega) (by omega))
    exact hstep kt.1 le_rfl hle

/-- Exact cardinality of `jumpFinset` for `rimpInterpolant`. -/
theorem card_jumpFinset_rimpInterpolant {E : Type*} [TopologicalSpace E] [T2Space E] [Nonempty E]
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) (pSeq : Fin (N + 1) → E) :
    (jumpFinset T (rimpInterpolant T N pSeq)).card = (rimpJumpIndices pSeq).card := by
  classical
  have hfin := (isLeftContPiecewiseConst_rimpInterpolant hT hN pSeq).2.2.1
  have hcoe : (jumpFinset T (rimpInterpolant T N pSeq) : Set ℝ) =
      ((rimpJumpIndices pSeq).image (fun k : Fin N ↦ rimpGridTime T N k.1) : Set ℝ) := by
    rw [coe_jumpFinset_of_finite hfin, Finset.coe_image]
    ext t
    rw [mem_jumpSet_rimpInterpolant_iff hT hN pSeq t]
    simp only [mem_image, Finset.mem_coe, mem_rimpJumpIndices_iff]
    constructor
    · rintro ⟨k, rfl, hne⟩; exact ⟨k, hne, rfl⟩
    · rintro ⟨k, hne, rfl⟩; exact ⟨k, rfl, hne⟩
  have hfeq : jumpFinset T (rimpInterpolant T N pSeq) =
      (rimpJumpIndices pSeq).image (fun k : Fin N ↦ rimpGridTime T N k.1) := Finset.coe_inj.mp hcoe
  rw [hfeq, Finset.card_image_of_injective]
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (rimpGridTime_strictMono hT hN hlt).ne hab
  · exact (rimpGridTime_strictMono hT hN hgt).ne hab.symm

private lemma edist_seq_le_sum_Ico {E : Type*} [PseudoEMetricSpace E] (seq : ℕ → E) :
    ∀ {a b : ℕ}, a ≤ b →
      edist (seq b) (seq a) ≤ ∑ k ∈ Finset.Ico a b, edist (seq (k + 1)) (seq k) := by
  intro a b hab
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := by omega
      rw [Finset.sum_Ico_succ_top hab']
      exact (edist_triangle (seq (b + 1)) (seq b) (seq a)).trans
        (add_le_add_right (ih hab') _ |>.trans (by rw [add_comm]))

private lemma eVariationOn_comp_monotone_nat_le {E : Type*} [PseudoEMetricSpace E]
    (seq : ℕ → E) (idx : ℝ → ℕ) {s : Set ℝ} {M : ℕ}
    (hmono : MonotoneOn idx s) (hle : ∀ t ∈ s, idx t ≤ M) :
    eVariationOn (fun t ↦ seq (idx t)) s ≤ ∑ k ∈ Finset.range M, edist (seq (k + 1)) (seq k) := by
  refine iSup_le fun ⟨m, u, hu, hus⟩ ↦ ?_
  have hstep : ∀ n : ℕ,
      ∑ i ∈ Finset.range n, edist (seq (idx (u (i + 1)))) (seq (idx (u i))) ≤
        ∑ k ∈ Finset.Ico (idx (u 0)) (idx (u n)), edist (seq (k + 1)) (seq k) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h0n : idx (u 0) ≤ idx (u n) := hmono (hus 0) (hus n) (hu (Nat.zero_le n))
      have hns : idx (u n) ≤ idx (u (n + 1)) := hmono (hus n) (hus (n + 1)) (hu (Nat.le_succ n))
      calc _ ≤ (∑ k ∈ Finset.Ico (idx (u 0)) (idx (u n)), edist (seq (k + 1)) (seq k)) +
              ∑ k ∈ Finset.Ico (idx (u n)) (idx (u (n + 1))), edist (seq (k + 1)) (seq k) :=
            add_le_add ih (edist_seq_le_sum_Ico seq hns)
        _ = ∑ k ∈ Finset.Ico (idx (u 0)) (idx (u (n + 1))), edist (seq (k + 1)) (seq k) :=
            Finset.sum_Ico_consecutive _ h0n hns
  refine (hstep m).trans (Finset.sum_le_sum_of_subset ?_)
  intro k hk
  rw [Finset.mem_Ico] at hk
  exact Finset.mem_range.mpr (hk.2.trans_le (hle (u m) (hus m)))

/-- Total variation bound for `rimpInterpolant` on `[0, T]`. -/
theorem eVariationOn_rimpInterpolant_le {E : Type*} [PseudoEMetricSpace E]
    {T : ℝ} (hT : 0 < T) {N : ℕ} (pSeq : Fin (N + 1) → E) :
    eVariationOn (rimpInterpolant T N pSeq) (Icc 0 T) ≤
      ∑ k : Fin N, edist (pSeq k.succ) (pSeq k.castSucc) := by
  let idx : ℝ → ℕ := fun t ↦ if t ≤ 0 then 0 else min (Nat.ceil (t * (N : ℝ) / T)) N
  let seq : ℕ → E :=
    fun k ↦ if hk : k ≤ N then pSeq ⟨k, Nat.lt_succ_of_le hk⟩ else pSeq (Fin.last N)
  have hEq : EqOn (rimpInterpolant T N pSeq) (fun t ↦ seq (idx t)) (Icc 0 T) := by
    intro t ht
    rw [rimpInterpolant]
    by_cases ht0 : t ≤ 0
    · simp only [ht0, ↓reduceIte, idx, seq, Nat.zero_le, ↓reduceDIte]; rfl
    · simp only [ht0, ↓reduceIte, not_lt.mpr ht.2, idx, seq, Nat.min_le_right, ↓reduceDIte]
  have hmono : MonotoneOn idx (Icc 0 T) := by
    intro a ha b hb hab
    dsimp only [idx]
    by_cases ha0 : a ≤ 0
    · simp [ha0]
    · have hb0 : ¬ b ≤ 0 := fun h ↦ ha0 (hab.trans h)
      simp only [ha0, hb0, ↓reduceIte]
      refine min_le_min_right N (Nat.ceil_mono ?_)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg N)) hT.le
  have hle : ∀ t ∈ Icc 0 T, idx t ≤ N := by
    intro t _; dsimp only [idx]; split_ifs
    · exact Nat.zero_le N
    · exact Nat.min_le_right _ _
  rw [eVariationOn.congr hEq]
  refine (eVariationOn_comp_monotone_nat_le seq idx hmono hle).trans_eq ?_
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ edist (seq (k + 1)) (seq k)) N]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [seq]
  rw [dite_eq_left (Nat.succ_le_of_lt k.isLt), dite_eq_left k.isLt.le]
  rfl

end RimpDiscrete

/-! ### 2. Continuity of `Dcal` and `Jcal`, and Existence of `(RIMP)` Solutions -/

section ContinuityAndExistence

private lemma real_inner_sub_eq_of_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b c d e : H)
    (h1 : a - b = c - d) (h2 : ⟪c, e⟫_ℝ = 0) (h3 : ⟪d, e⟫_ℝ = 0) :
    ⟪a, e⟫_ℝ = ⟪b, e⟫_ℝ := by
  have h : ⟪a - b, e⟫_ℝ = 0 := by rw [h1, inner_sub_left, h2, h3, sub_self]
  rw [inner_sub_left] at h
  exact sub_eq_zero.mp h

private lemma integral_norm_lp_le_sqrt_mul_norm {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] (h : Lp E 2 μ) :
    ∫ x, ‖h x‖ ∂μ ≤ √(μ.real Set.univ) * ‖h‖ := by
  by_cases hV : μ.real Set.univ = 0
  · have hμ0 : μ Set.univ = 0 := by
      rwa [measureReal_def, ENNReal.toReal_eq_zero_iff,
        or_iff_left (measure_ne_top μ Set.univ)] at hV
    have hzero : ∫ x, ‖h x‖ ∂μ = 0 := by
      rw [← setIntegral_univ, setIntegral_measure_zero _ hμ0]
    rw [hzero, hV, Real.sqrt_zero, zero_mul]
  · have hVpos : 0 < μ.real Set.univ := lt_of_le_of_ne measureReal_nonneg (Ne.symm hV)
    by_cases hh : h = 0
    · subst hh
      have h0 : ∫ x, ‖(0 : Lp E 2 μ) x‖ ∂μ = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [Lp.coeFn_zero E 2 μ] with x hx
        change ‖((0 : Lp E 2 μ) : α → E) x‖ = 0
        rw [hx, Pi.zero_apply, norm_zero]
      rw [h0, norm_zero, mul_zero]
    · have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
      let t : ℝ := ‖h‖ / √(μ.real Set.univ)
      have ht_pos : 0 < t := div_pos hhpos (Real.sqrt_pos.mpr hVpos)
      have hint1 : Integrable (fun x ↦ 2 * t * ‖h x‖) μ :=
        (((Lp.memLp h).integrable one_le_two).norm).const_mul (2 * t)
      have hint2 : Integrable (fun x ↦ t ^ 2 + ‖h x‖ ^ 2) μ :=
        (integrable_const (t ^ 2)).add (Lp.memLp h).norm.integrable_sq
      have hpt : ∀ x, 2 * t * ‖h x‖ ≤ t ^ 2 + ‖h x‖ ^ 2 := fun x ↦ by
        nlinarith [sq_nonneg (t - ‖h x‖)]
      have hmono := integral_mono hint1 hint2 hpt
      rw [integral_const_mul, integral_add (integrable_const _) (Lp.memLp h).norm.integrable_sq,
        integral_const, smul_eq_mul, Lp.integral_norm_sq_eq_norm_sq h] at hmono
      have htsq : μ.real Set.univ * t ^ 2 = ‖h‖ ^ 2 := by
        dsimp only [t]
        rw [div_pow, Real.sq_sqrt hVpos.le, mul_div_cancel₀ _ hVpos.ne']
      rw [htsq] at hmono
      have hdiv : 2 * t * ∫ x, ‖h x‖ ∂μ ≤ 2 * t * (√(μ.real Set.univ) * ‖h‖) := by
        have hrhs : 2 * t * (√(μ.real Set.univ) * ‖h‖) = 2 * ‖h‖ ^ 2 := by
          dsimp only [t]
          have hsq : √(μ.real Set.univ) ≠ 0 := (Real.sqrt_pos.mpr hVpos).ne'
          field_simp [hsq]
        linarith
      exact le_of_mul_le_mul_left hdiv (by positivity)

/-- Global Lipschitz bound for the dissipation functional `Dcal S`. -/
theorem Dcal_lipschitz {n : ℕ} (S : ElastoPlasticSystem n) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ q₁ q₂ : PlasticitySpace S.Ω, |Dcal S q₁ - Dcal S q₂| ≤ L * ‖q₁ - q₂‖ := by
  let μ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hfin : IsFiniteMeasure μ := S.isFiniteMeasure
  obtain ⟨R, hR, _, hLip⟩ := supportGauge_lipschitz S.K
  refine ⟨R * √(μ.real Set.univ), mul_nonneg hR (Real.sqrt_nonneg _), fun q₁ q₂ ↦ ?_⟩
  rw [Dcal_def, Dcal_def, ← integral_sub (integrable_supportGauge S q₁)
    (integrable_supportGauge S q₂)]
  have h1 : |∫ x, (supportGauge S.K (q₁ x) - supportGauge S.K (q₂ x)) ∂μ| ≤
      ∫ x, |supportGauge S.K (q₁ x) - supportGauge S.K (q₂ x)| ∂μ := by
    simpa [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun x ↦ supportGauge S.K (q₁ x) - supportGauge S.K (q₂ x))
  have h2 : ∫ x, |supportGauge S.K (q₁ x) - supportGauge S.K (q₂ x)| ∂μ ≤
      ∫ x, R * ‖(q₁ - q₂) x‖ ∂μ := by
    refine integral_mono_ae
      ((integrable_supportGauge S q₁).sub (integrable_supportGauge S q₂)).abs
      ((((Lp.memLp (q₁ - q₂)).integrable one_le_two).norm).const_mul R) ?_
    filter_upwards [Lp.coeFn_sub q₁ q₂] with x hx
    rw [hx, Pi.sub_apply]
    exact hLip (q₁ x) (q₂ x)
  rw [integral_const_mul] at h2
  calc |∫ x, (supportGauge S.K (q₁ x) - supportGauge S.K (q₂ x)) ∂μ|
      ≤ R * ∫ x, ‖(q₁ - q₂) x‖ ∂μ := h1.trans h2
    _ ≤ R * (√(μ.real Set.univ) * ‖q₁ - q₂‖) :=
        mul_le_mul_of_nonneg_left (integral_norm_lp_le_sqrt_mul_norm (q₁ - q₂)) hR
    _ = R * √(μ.real Set.univ) * ‖q₁ - q₂‖ := by ring

/-- Strong continuity of `Dcal S` on `PlasticitySpace S.Ω`. -/
theorem continuous_Dcal {n : ℕ} (S : ElastoPlasticSystem n) : Continuous (Dcal S) := by
  obtain ⟨L, hL, hLip⟩ := Dcal_lipschitz S
  rw [Metric.continuous_iff]
  intro q ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun q' hq' ↦ ?_⟩
  rw [Real.dist_eq]; rw [dist_eq_norm] at hq'
  calc |Dcal S q' - Dcal S q| ≤ L * ‖q' - q‖ := hLip q' q
    _ < (L + 1) * (ε / (L + 1)) := by nlinarith [norm_nonneg (q' - q)]
    _ = ε := by field_simp

private lemma lipschitz_of_coercive_korn {c₀ cK M nq nw ns : ℝ}
    (hc₀ : 0 < c₀) (hcK : 0 < cK) (hM : 0 ≤ M) (hnq : 0 ≤ nq) (hns : 0 ≤ ns)
    (h1 : c₀ * ns ^ 2 ≤ M * nq * ns) (h2 : cK * nw ^ 2 ≤ ns ^ 2) :
    nw ≤ (M / (c₀ * √cK)) * nq := by
  have hs : ns ≤ (M / c₀) * nq := by
    by_cases h0 : ns = 0
    · rw [h0]; positivity
    · have hpos : 0 < ns := lt_of_le_of_ne hns (Ne.symm h0)
      have h3 : c₀ * ns ≤ M * nq := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₀, mul_comm]; exact h3
  have hsq : √cK * nw ≤ ns := by
    have h4 : (√cK * nw) ^ 2 ≤ ns ^ 2 := by rw [mul_pow, Real.sq_sqrt hcK.le]; exact h2
    nlinarith [Real.sqrt_nonneg cK]
  have hfin : √cK * nw ≤ (M / c₀) * nq := hsq.trans hs
  have hsq_pos : 0 < √cK := Real.sqrt_pos.mpr hcK
  calc nw = (√cK * nw) / √cK := by field_simp [hsq_pos.ne']
    _ ≤ ((M / c₀) * nq) / √cK := div_le_div_of_nonneg_right hfin hsq_pos.le
    _ = (M / (c₀ * √cK)) * nq := by ring

/-- Global Lipschitz bound for `zeroForceMinimizer S` in `PlasticitySpace S.Ω`. -/
theorem zeroForceMinimizer_lipschitz {n : ℕ} (S : ElastoPlasticSystem n) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ q₁ q₂ : PlasticitySpace S.Ω,
      ‖zeroForceMinimizer S q₁ - zeroForceMinimizer S q₂‖ ≤ L * ‖q₁ - q₂‖ := by
  let μ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  let A := S.C.compLpL μ
  obtain ⟨c₀, hc₀, hC⟩ := S.C.coercive_compLpL μ
  obtain ⟨cK, hcK, hKorn⟩ := TauCeti.PDE.korn_first_clamped_inequality_proof S.hn S.hΩ S.hconn
    S.measurableSet_dirichlet S.dirichlet_subset_frontier S.hΓ_pos
  refine ⟨‖A‖ / (c₀ * √cK), div_nonneg (norm_nonneg A) (mul_nonneg hc₀.le (Real.sqrt_nonneg cK)),
    fun q₁ q₂ ↦ ?_⟩
  let w : TauCeti.PDE.SobolevH1Vec S.Ω := zeroForceMinimizer S q₁ - zeroForceMinimizer S q₂
  have hw_mem : w ∈ TauCeti.PDE.mixedDirichletSubmodule S.hn S.hΩ S.Γ :=
    Submodule.sub_mem _ (zeroForceMinimizer_mem S q₁) (zeroForceMinimizer_mem S q₂)
  have hel1 := zeroForceMinimizer_eulerLagrange S q₁ hw_mem
  have hel2 := zeroForceMinimizer_eulerLagrange S q₂ hw_mem
  have hstrain : symmStrainLp S.Ω w - toSymMatrixLp S.Ω (q₁ - q₂) =
      (symmStrainLp S.Ω (zeroForceMinimizer S q₁) - toSymMatrixLp S.Ω q₁) -
        (symmStrainLp S.Ω (zeroForceMinimizer S q₂) - toSymMatrixLp S.Ω q₂) := by
    rw [symmStrainLp_sub S.Ω, toSymMatrixLp_sub S.Ω]; abel
  have hA_eq : A (symmStrainLp S.Ω w) - A (toSymMatrixLp S.Ω (q₁ - q₂)) =
      A (symmStrainLp S.Ω (zeroForceMinimizer S q₁) - toSymMatrixLp S.Ω q₁) -
        A (symmStrainLp S.Ω (zeroForceMinimizer S q₂) - toSymMatrixLp S.Ω q₂) :=
    (S.C.compLpL_sub μ _ _).symm.trans ((congrArg A hstrain).trans (S.C.compLpL_sub μ _ _))
  have hEq : ⟪A (symmStrainLp S.Ω w), symmStrainLp S.Ω w⟫_ℝ =
      ⟪A (toSymMatrixLp S.Ω (q₁ - q₂)), symmStrainLp S.Ω w⟫_ℝ :=
    real_inner_sub_eq_of_eq_zero _ _ _ _ _ hA_eq hel1 hel2
  have h1 : c₀ * ‖symmStrainLp S.Ω w‖ ^ 2 ≤ ‖A‖ * ‖q₁ - q₂‖ * ‖symmStrainLp S.Ω w‖ :=
    calc c₀ * ‖symmStrainLp S.Ω w‖ ^ 2
        ≤ ⟪A (symmStrainLp S.Ω w), symmStrainLp S.Ω w⟫_ℝ := hC (symmStrainLp S.Ω w)
      _ = ⟪A (toSymMatrixLp S.Ω (q₁ - q₂)), symmStrainLp S.Ω w⟫_ℝ := hEq
      _ ≤ |⟪A (toSymMatrixLp S.Ω (q₁ - q₂)), symmStrainLp S.Ω w⟫_ℝ| := le_abs_self _
      _ ≤ ‖A (toSymMatrixLp S.Ω (q₁ - q₂))‖ * ‖symmStrainLp S.Ω w‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖A‖ * ‖toSymMatrixLp S.Ω (q₁ - q₂)‖) * ‖symmStrainLp S.Ω w‖ :=
          mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)
      _ = ‖A‖ * ‖q₁ - q₂‖ * ‖symmStrainLp S.Ω w‖ :=
          congrArg (fun r ↦ ‖A‖ * r * ‖symmStrainLp S.Ω w‖) (norm_toSymMatrixLp S.Ω (q₁ - q₂))
  have hKorn_w : cK * ‖w‖ ^ 2 ≤ ‖symmStrainLp S.Ω w‖ ^ 2 := by
    have h := hKorn ⟨w, hw_mem⟩
    rwa [← norm_symmStrainLp S.Ω w] at h
  exact lipschitz_of_coercive_korn hc₀ hcK (norm_nonneg A) (norm_nonneg _) (norm_nonneg _)
    h1 hKorn_w

/-- Continuity of `zeroForceMinimizer S` on `PlasticitySpace S.Ω`. -/
theorem continuous_zeroForceMinimizer {n : ℕ} (S : ElastoPlasticSystem n) :
    Continuous (zeroForceMinimizer S) := by
  obtain ⟨L, hL, hLip⟩ := zeroForceMinimizer_lipschitz S
  rw [Metric.continuous_iff]
  intro q ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun q' hq' ↦ ?_⟩
  rw [dist_eq_norm] at hq' ⊢
  calc ‖zeroForceMinimizer S q' - zeroForceMinimizer S q‖ ≤ L * ‖q' - q‖ := hLip q' q
    _ < (L + 1) * (ε / (L + 1)) := by nlinarith [norm_nonneg (q' - q)]
    _ = ε := by field_simp

/-- Joint continuity of `(t, p) ↦ reducedMinimizer S t p` on `[0, S.T] × P`. -/
theorem continuousOn_reducedMinimizer_uncurry {n : ℕ} (S : ElastoPlasticSystem n) :
    ContinuousOn (fun tp : ℝ × PlasticitySpace S.Ω ↦ reducedMinimizer S tp.1 tp.2)
      (Icc 0 S.T ×ˢ Set.univ) := by
  have heq : (fun tp : ℝ × PlasticitySpace S.Ω ↦ reducedMinimizer S tp.1 tp.2) =
      fun tp ↦ reducedMinimizer S tp.1 0 + zeroForceMinimizer S tp.2 :=
    funext fun tp ↦ by simpa only [zero_add] using reducedMinimizer_add S tp.1 0 tp.2
  rw [heq]
  have h1 : ContinuousOn (fun tp : ℝ × PlasticitySpace S.Ω ↦ reducedMinimizer S tp.1 0)
      (Icc 0 S.T ×ˢ Set.univ) :=
    (continuousOn_reducedMinimizer S 0).comp continuous_fst.continuousOn
      (fun tp (htp : tp ∈ Icc 0 S.T ×ˢ Set.univ) ↦ htp.1)
  have h2 : ContinuousOn (fun tp : ℝ × PlasticitySpace S.Ω ↦ zeroForceMinimizer S tp.2)
      (Icc 0 S.T ×ˢ Set.univ) :=
    ((continuous_zeroForceMinimizer S).comp continuous_snd).continuousOn
  exact h1.add h2

/-- Joint continuity of `(t, p) ↦ Jcal S t p` on `[0, S.T] × P`. -/
theorem continuousOn_Jcal_uncurry {n : ℕ} (S : ElastoPlasticSystem n) :
    ContinuousOn (fun tp : ℝ × PlasticitySpace S.Ω ↦ Jcal S tp.1 tp.2)
      (Icc 0 S.T ×ˢ Set.univ) := by
  let μ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hu := continuousOn_reducedMinimizer_uncurry S
  have he : ContinuousOn (fun tp : ℝ × PlasticitySpace S.Ω ↦
      symmStrainLp S.Ω (reducedMinimizer S tp.1 tp.2) - toSymMatrixLp S.Ω tp.2)
      (Icc 0 S.T ×ˢ Set.univ) :=
    ((symmStrainLp S.Ω).continuous.comp_continuousOn hu).sub
      (((toSymMatrixLp S.Ω).continuous.comp continuous_snd).continuousOn)
  have h1 : ContinuousOn (fun tp : ℝ × PlasticitySpace S.Ω ↦ (1 / 2 : ℝ) *
      ⟪S.C.compLpL μ (symmStrainLp S.Ω (reducedMinimizer S tp.1 tp.2) - toSymMatrixLp S.Ω tp.2),
        symmStrainLp S.Ω (reducedMinimizer S tp.1 tp.2) - toSymMatrixLp S.Ω tp.2⟫_ℝ)
      (Icc 0 S.T ×ˢ Set.univ) :=
    continuousOn_const.mul (((S.C.compLpL μ).continuous.comp_continuousOn he).inner he)
  have hf_c : ContinuousOn (fun tp : ℝ × PlasticitySpace S.Ω ↦ S.f tp.1)
      (Icc 0 S.T ×ˢ Set.univ) :=
    (S.hf.continuousOn S.hT.le).comp continuous_fst.continuousOn
      (fun tp (htp : tp ∈ Icc 0 S.T ×ˢ Set.univ) ↦ htp.1)
  have h2 : ContinuousOn (fun tp : ℝ × PlasticitySpace S.Ω ↦
      ⟪S.f tp.1, TauCeti.PDE.sobolevH1VecValueL (reducedMinimizer S tp.1 tp.2)⟫_ℝ)
      (Icc 0 S.T ×ˢ Set.univ) :=
    hf_c.inner (TauCeti.PDE.sobolevH1VecValueL.continuous.comp_continuousOn hu)
  refine (h1.sub h2).congr fun tp _ ↦ ?_
  exact (Jcal_def S tp.1 tp.2).trans (elasticEnergyValue_def S tp.1 _ tp.2)

/-- Strong continuity of `p ↦ Jcal S t p` for any fixed `t : ℝ`. -/
theorem continuous_Jcal_snd {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ) :
    Continuous (fun p : PlasticitySpace S.Ω ↦ Jcal S t p) := by
  let μ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hu : Continuous (fun p : PlasticitySpace S.Ω ↦ reducedMinimizer S t p) := by
    have heq : (fun p ↦ reducedMinimizer S t p) =
        fun p ↦ reducedMinimizer S t 0 + zeroForceMinimizer S p :=
      funext fun p ↦ by simpa only [zero_add] using reducedMinimizer_add S t 0 p
    rw [heq]; exact continuous_const.add (continuous_zeroForceMinimizer S)
  have he : Continuous (fun p ↦
      symmStrainLp S.Ω (reducedMinimizer S t p) - toSymMatrixLp S.Ω p) :=
    ((symmStrainLp S.Ω).continuous.comp hu).sub (toSymMatrixLp S.Ω).continuous
  have h1 : Continuous (fun p ↦ (1 / 2 : ℝ) *
      ⟪S.C.compLpL μ (symmStrainLp S.Ω (reducedMinimizer S t p) - toSymMatrixLp S.Ω p),
        symmStrainLp S.Ω (reducedMinimizer S t p) - toSymMatrixLp S.Ω p⟫_ℝ) :=
    continuous_const.mul (((S.C.compLpL μ).continuous.comp he).inner he)
  have h2 : Continuous (fun p ↦
      ⟪S.f t, TauCeti.PDE.sobolevH1VecValueL (reducedMinimizer S t p)⟫_ℝ) :=
    continuous_const.inner (TauCeti.PDE.sobolevH1VecValueL.continuous.comp hu)
  have hJ : (fun p ↦ Jcal S t p) = fun p ↦ (1 / 2 : ℝ) *
      ⟪S.C.compLpL μ (symmStrainLp S.Ω (reducedMinimizer S t p) - toSymMatrixLp S.Ω p),
        symmStrainLp S.Ω (reducedMinimizer S t p) - toSymMatrixLp S.Ω p⟫_ℝ -
      ⟪S.f t, TauCeti.PDE.sobolevH1VecValueL (reducedMinimizer S t p)⟫_ℝ :=
    funext fun p ↦ (Jcal_def S t p).trans (elasticEnergyValue_def S t _ p)
  rw [hJ]
  exact h1.sub h2

private lemma mem_stepMinimizers_of_forall_admissible {n : ℕ} (S : ElastoPlasticSystem n)
    (t : ℝ) {p p' : PlasticitySpace S.Ω} (hp' : p' - p ∈ S.I)
    (hle : ∀ q ∈ S.I, Jcal S t p' + Dcal S (p' - p) ≤ Jcal S t (p + q) + Dcal S q) :
    p' ∈ stepMinimizers S t p := by
  rw [mem_stepMinimizers_iff]
  intro ptilde
  rw [DcalI_of_mem S hp', ← EReal.coe_add]
  by_cases hmem : ptilde - p ∈ S.I
  · rw [DcalI_of_mem S hmem, ← EReal.coe_add, EReal.coe_le_coe_iff]
    simpa only [add_sub_cancel] using hle (ptilde - p) hmem
  · rw [DcalI_of_not_mem S hmem, EReal.coe_add_top]
    exact le_top

/-- Existence of a one-step minimizer in `stepMinimizers S t p` whenever `S.I` is compact. -/
theorem exists_mem_stepMinimizers {n : ℕ} (S : ElastoPlasticSystem n) (hI : IsCompact S.I)
    (t : ℝ) (p : PlasticitySpace S.Ω) : (stepMinimizers S t p).Nonempty := by
  let f : PlasticitySpace S.Ω → ℝ := fun q ↦ Jcal S t (p + q) + Dcal S q
  have hf : Continuous f :=
    ((continuous_Jcal_snd S t).comp (continuous_const.add continuous_id)).add (continuous_Dcal S)
  obtain ⟨qstar, hqstar, hmin⟩ := hI.exists_isMinOn ⟨0, S.hI_zero⟩ hf.continuousOn
  refine ⟨p + qstar, mem_stepMinimizers_of_forall_admissible S t (by simpa using hqstar) ?_⟩
  intro q hq
  have hle : f qstar ≤ f q := hmin hq
  dsimp only [f] at hle
  simpa only [add_sub_cancel_left] using hle

/-- Existence of solutions to the discrete restricted incremental minimization problem for every
`N` whenever `S.I` is compact. -/
theorem exists_isRimpSolution {n : ℕ} (S : ElastoPlasticSystem n) (hI : IsCompact S.I)
    (p₀ : PlasticitySpace S.Ω) (N : ℕ) :
    ∃ pSeq : Fin (N + 1) → PlasticitySpace S.Ω, IsRimpSolution S p₀ N pSeq := by
  let seq : ℕ → PlasticitySpace S.Ω :=
    Nat.rec p₀ fun k prev ↦
      (exists_mem_stepMinimizers S hI (rimpGridTime S.T N (k + 1)) prev).choose
  refine ⟨fun k ↦ seq k.1, rfl, fun k ↦ ?_⟩
  exact (exists_mem_stepMinimizers S hI (rimpGridTime S.T N (k.1 + 1)) (seq k.1)).choose_spec

end ContinuityAndExistence

/-! ### 3. Step 1: Uniform Grönwall Energy, Jump-Count, and `BV` Bounds -/

section UniformEstimates

/-- Coercivity-based Grönwall constant `C_S ≥ 0` depending only on `S`. -/
def gronwallConst {n : ℕ} (S : ElastoPlasticSystem n) : ℝ :=
  let μ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  let c₀ := (S.C.coercive_compLpL μ).choose
  ‖S.C.compLpL μ‖ * max (2 / c₀) 1

/-- Nonnegative `L¹([0, T])` Grönwall rate `λ(s) := C_S ‖e(g'(s))‖_{L²}`. -/
def gronwallRate {n : ℕ} (S : ElastoPlasticSystem n) (s : ℝ) : ℝ :=
  gronwallConst S * ‖symmStrainLp S.Ω (S.g' s)‖

/-- Cumulative Grönwall exponent `Λ(t) := ∫_0^t λ(s) ds`. -/
def gronwallExponent {n : ℕ} (S : ElastoPlasticSystem n) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, gronwallRate S s

/-- Nonnegativity of `gronwallRate S s`. -/
theorem gronwallRate_nonneg {n : ℕ} (S : ElastoPlasticSystem n) (s : ℝ) :
    0 ≤ gronwallRate S s := by
  have hc : 0 ≤ gronwallConst S :=
    mul_nonneg (norm_nonneg _) (le_trans zero_le_one (le_max_right _ _))
  exact mul_nonneg hc (norm_nonneg _)

/-- Interval integrability of `gronwallRate S` on `[0, S.T]`. -/
theorem intervalIntegrable_gronwallRate {n : ℕ} (S : ElastoPlasticSystem n) :
    IntervalIntegrable (gronwallRate S) volume 0 S.T := by
  have hstrain : IntervalIntegrable (fun s ↦ symmStrainLp S.Ω (S.g' s)) volume 0 S.T :=
    (S.hg.comp_linear (symmStrainLp S.Ω) (symmStrainLp_add S.Ω) (symmStrainLp_smul S.Ω)
      ⟨‖symmStrainLp S.Ω‖, norm_nonneg _, (symmStrainLp S.Ω).le_opNorm⟩).intervalIntegrable_base
  exact hstrain.norm.const_mul (gronwallConst S)

/-- `gronwallExponent S 0 = 0`. -/
@[simp]
theorem gronwallExponent_zero {n : ℕ} (S : ElastoPlasticSystem n) :
    gronwallExponent S 0 = 0 := by
  rw [gronwallExponent, intervalIntegral.integral_same]

/-- Nonnegativity of `gronwallExponent S t` for `t ≥ 0`. -/
theorem gronwallExponent_nonneg {n : ℕ} (S : ElastoPlasticSystem n) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ gronwallExponent S t :=
  intervalIntegral.integral_nonneg ht fun s _ ↦ gronwallRate_nonneg S s

/-- Monotonicity of `gronwallExponent S` on `[0, S.T]`. -/
theorem gronwallExponent_mono {n : ℕ} (S : ElastoPlasticSystem n) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc 0 S.T) (ht₂ : t₂ ∈ Icc 0 S.T) (hle : t₁ ≤ t₂) :
    gronwallExponent S t₁ ≤ gronwallExponent S t₂ := by
  have hi1 : IntervalIntegrable (gronwallRate S) volume 0 t₁ :=
    (intervalIntegrable_gronwallRate S).mono_set
      (by rw [uIcc_of_le S.hT.le]; exact uIcc_subset_Icc ⟨le_rfl, S.hT.le⟩ ht₁)
  have hi2 : IntervalIntegrable (gronwallRate S) volume t₁ t₂ :=
    (intervalIntegrable_gronwallRate S).mono_set
      (by rw [uIcc_of_le S.hT.le]; exact uIcc_subset_Icc ht₁ ht₂)
  rw [gronwallExponent, gronwallExponent,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  exact le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg hle fun s _ ↦ gronwallRate_nonneg S s)

private lemma ae_f'_eq_zero_of_f_eq_zero {n : ℕ} (S : ElastoPlasticSystem n)
    (hf : ∀ t ∈ Icc 0 S.T, S.f t = 0) :
    ∀ᵐ s ∂volume, s ∈ Icc 0 S.T → S.f' s = 0 := by
  have hldt := S.hf.intervalIntegrable_base.ae_hasDerivAt_integral
  have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
  have hT : ∀ᵐ x : ℝ, x ≠ S.T := by simp [ae_iff, measure_singleton]
  filter_upwards [hldt, h0, hT] with x hx hx0 hxT hxmem
  have hx_pos : 0 < x := lt_of_le_of_ne hxmem.1 (Ne.symm hx0)
  have hx_lt : x < S.T := lt_of_le_of_ne hxmem.2 hxT
  have hd1 : HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..y, S.f' s) (S.f' x) x :=
    hx (by rwa [uIcc_of_le S.hT.le]) 0
      (by rw [uIcc_of_le S.hT.le]; exact ⟨le_rfl, S.hT.le⟩)
  have hev : (fun y ↦ ∫ s in (0 : ℝ)..y, S.f' s) =ᶠ[𝓝 x] (fun _ ↦ (0 : VectorL2 S.Ω)) := by
    filter_upwards [Ioo_mem_nhds hx_pos hx_lt] with y hy
    have hfy := S.hf.eq_zero_add_integral (Ioo_subset_Icc_self hy)
    rw [hf y (Ioo_subset_Icc_self hy), hf 0 ⟨le_rfl, S.hT.le⟩, zero_add] at hfy
    exact hfy.symm
  have hd2 : HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..y, S.f' s) 0 x :=
    (hasDerivAt_const x (0 : VectorL2 S.Ω)).congr_of_eventuallyEq hev
  exact hd1.unique hd2

/-- Pointwise a.e. Grönwall derivative estimate `|∂_t Jcal(s, p)| ≤ λ(s) (1 + Jcal(s, p))`
under vanishing body forces. -/
theorem ae_abs_energyTimeDeriv_le {n : ℕ} (S : ElastoPlasticSystem n)
    (hf : ∀ t ∈ Icc 0 S.T, S.f t = 0) (p : PlasticitySpace S.Ω) :
    ∀ᵐ s ∂volume, s ∈ Icc 0 S.T →
      |energyTimeDeriv S s p| ≤ gronwallRate S s * (1 + Jcal S s p) := by
  let μ := volume.restrict (S.Ω : Set (EuclideanSpace ℝ (Fin n)))
  let A := S.C.compLpL μ
  let c₀ := (S.C.coercive_compLpL μ).choose
  have hc₀_pos : 0 < c₀ := (S.C.coercive_compLpL μ).choose_spec.1
  have hcoerc := (S.C.coercive_compLpL μ).choose_spec.2
  filter_upwards [ae_f'_eq_zero_of_f_eq_zero S hf] with s hs_f' hs
  have hf_s : S.f s = 0 := hf s hs
  have hf'_s : S.f' s = 0 := hs_f' hs
  have h1z : ⟪S.f' s, TauCeti.PDE.sobolevH1VecValueL (reducedMinimizer S s p)⟫_ℝ = 0 :=
    (congrArg (fun z ↦ ⟪z, TauCeti.PDE.sobolevH1VecValueL (reducedMinimizer S s p)⟫_ℝ) hf'_s).trans
      (inner_zero_left (𝕜 := ℝ) _)
  have h2z : ⟪S.f s, TauCeti.PDE.sobolevH1VecValueL (S.g' s)⟫_ℝ = 0 :=
    (congrArg (fun z ↦ ⟪z, TauCeti.PDE.sobolevH1VecValueL (S.g' s)⟫_ℝ) hf_s).trans
      (inner_zero_left (𝕜 := ℝ) _)
  have h3z : ⟪S.f s, TauCeti.PDE.sobolevH1VecValueL (reducedMinimizer S s p)⟫_ℝ = 0 :=
    (congrArg (fun z ↦ ⟪z, TauCeti.PDE.sobolevH1VecValueL (reducedMinimizer S s p)⟫_ℝ) hf_s).trans
      (inner_zero_left (𝕜 := ℝ) _)
  have hderiv : energyTimeDeriv S s p = ⟪stress S s p, symmStrainLp S.Ω (S.g' s)⟫_ℝ := by
    rw [energyTimeDeriv_def, h1z, h2z, sub_zero, sub_zero]
  let e := symmStrainLp S.Ω (reducedMinimizer S s p) - toSymMatrixLp S.Ω p
  have hJ : Jcal S s p = (1 / 2 : ℝ) * ⟪A e, e⟫_ℝ := by
    rw [Jcal_def, elasticEnergyValue_def, h3z, sub_zero]
  have hJ_nn : 0 ≤ Jcal S s p := Jcal_nonneg_of_f_eq_zero S hf_s p
  have he_sq : ‖e‖ ^ 2 ≤ (2 / c₀) * Jcal S s p := by
    have hce : c₀ * ‖e‖ ^ 2 ≤ 2 * Jcal S s p := by linarith [hcoerc e, hJ]
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₀_pos, mul_comm]; exact hce
  have he_le : ‖e‖ ≤ max (2 / c₀) 1 * (1 + Jcal S s p) := by
    have h1 : ‖e‖ ≤ ‖e‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖e‖ - 1)]
    have hm1 : 2 / c₀ ≤ max (2 / c₀) 1 := le_max_left _ _
    have hm2 : (1 : ℝ) ≤ max (2 / c₀) 1 := le_max_right _ _
    calc ‖e‖ ≤ ‖e‖ ^ 2 + 1 := h1
      _ ≤ (2 / c₀) * Jcal S s p + 1 := by linarith [he_sq]
      _ ≤ max (2 / c₀) 1 * Jcal S s p + max (2 / c₀) 1 * 1 :=
          add_le_add (mul_le_mul_of_nonneg_right hm1 hJ_nn) (by linarith)
      _ = max (2 / c₀) 1 * (1 + Jcal S s p) := by ring
  have hst_norm : ‖stress S s p‖ ≤ ‖A‖ * ‖e‖ := by
    rw [stress_def]; exact A.le_opNorm e
  rw [hderiv]
  calc |⟪stress S s p, symmStrainLp S.Ω (S.g' s)⟫_ℝ|
      ≤ ‖stress S s p‖ * ‖symmStrainLp S.Ω (S.g' s)‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖A‖ * ‖e‖) * ‖symmStrainLp S.Ω (S.g' s)‖ :=
        mul_le_mul_of_nonneg_right hst_norm (norm_nonneg _)
    _ ≤ (‖A‖ * (max (2 / c₀) 1 * (1 + Jcal S s p))) * ‖symmStrainLp S.Ω (S.g' s)‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left he_le (norm_nonneg A)) (norm_nonneg _)
    _ = gronwallRate S s * (1 + Jcal S s p) :=
        (fun a b c d : ℝ ↦ show a * (b * c) * d = (a * b * d) * c by ring)
          ‖A‖ (max (2 / c₀) 1) (1 + Jcal S s p) ‖symmStrainLp S.Ω (S.g' s)‖

private lemma lipschitzOnWith_exp_neg_Ici :
    LipschitzOnWith 1 (fun x : ℝ ↦ Real.exp (-x)) (Ici 0) := by
  intro x hx y hy
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg]
  wlog hle : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]; exact this hy hx (le_of_not_ge hle)
  rw [Real.dist_eq, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),
    abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have hex : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hex_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hlin : 1 - (y - x) ≤ Real.exp (-(y - x)) := by linarith [Real.add_one_le_exp (-(y - x))]
  have hfac : Real.exp (-x) - Real.exp (-y) = Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  rw [hfac]
  nlinarith

/-- Continuous Grönwall monotonicity: `s ↦ exp(-Λ(s)) (1 + Jcal(s, p))` is antitone on `[0, T]`
for every fixed `p` when `f ≡ 0`. -/
theorem exp_neg_gronwallExponent_mul_Jcal_antitone {n : ℕ} (S : ElastoPlasticSystem n)
    (hf : ∀ t ∈ Icc 0 S.T, S.f t = 0) (p : PlasticitySpace S.Ω)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 S.T) (ht₂ : t₂ ∈ Icc 0 S.T) (hle : t₁ ≤ t₂) :
    Real.exp (-gronwallExponent S t₂) * (1 + Jcal S t₂ p) ≤
      Real.exp (-gronwallExponent S t₁) * (1 + Jcal S t₁ p) := by
  have h0T : (0 : ℝ) ∈ uIcc 0 S.T := by rw [uIcc_of_le S.hT.le]; exact ⟨le_rfl, S.hT.le⟩
  have hΛ_ac : AbsolutelyContinuousOnInterval (gronwallExponent S) 0 S.T :=
    (intervalIntegrable_gronwallRate S).absolutelyContinuousOnInterval_intervalIntegral h0T
  have hw_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (-gronwallExponent S s)) 0 S.T :=
    lipschitzOnWith_exp_neg_Ici.comp_absolutelyContinuousOnInterval
      (fun s hs ↦ by rw [uIcc_of_le S.hT.le] at hs; exact gronwallExponent_nonneg S hs.1) hΛ_ac
  have hJ_int : IntervalIntegrable (fun s ↦ energyTimeDeriv S s p) volume 0 S.T :=
    intervalIntegrable_energyTimeDeriv S p ⟨le_rfl, S.hT.le⟩ ⟨S.hT.le, le_rfl⟩
  have hJ_ac0 : AbsolutelyContinuousOnInterval
      (fun s ↦ (1 + Jcal S 0 p) + ∫ τ in (0 : ℝ)..s, energyTimeDeriv S τ p) 0 S.T :=
    ((LipschitzWith.const (1 + Jcal S 0 p)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hJ_int.absolutelyContinuousOnInterval_intervalIntegral h0T)
  have hh_ac : AbsolutelyContinuousOnInterval (fun s ↦ 1 + Jcal S s p) 0 S.T := by
    refine hJ_ac0.congr fun s hs ↦ ?_
    rw [uIcc_of_le S.hT.le] at hs
    linarith [Jcal_sub_eq_integral S p ⟨le_rfl, S.hT.le⟩ hs]
  let F : ℝ → ℝ := fun s ↦ Real.exp (-gronwallExponent S s) * (1 + Jcal S s p)
  have hF_ac : AbsolutelyContinuousOnInterval F t₁ t₂ :=
    (hw_ac.mul hh_ac).mono (by rw [uIcc_of_le S.hT.le]; exact uIcc_subset_Icc ht₁ ht₂)
  have hftc : ∫ s in t₁..t₂, deriv F s = F t₂ - F t₁ := hF_ac.integral_deriv_eq_sub
  have hae_deriv : ∀ᵐ s ∂volume, s ∈ Ioc t₁ t₂ → deriv F s ≤ 0 := by
    have hldt1 := (intervalIntegrable_gronwallRate S).ae_hasDerivAt_integral
    have hldt2 := hJ_int.ae_hasDerivAt_integral
    have hne1 : ∀ᵐ x : ℝ, x ≠ t₁ := by simp [ae_iff, measure_singleton]
    have hne2 : ∀ᵐ x : ℝ, x ≠ t₂ := by simp [ae_iff, measure_singleton]
    filter_upwards [hldt1, hldt2, ae_abs_energyTimeDeriv_le S hf p, hne1, hne2] with
      s hsΛ hsJ hbd _ hs2 hs_mem
    have hs_Icc : s ∈ Icc 0 S.T := ⟨ht₁.1.trans hs_mem.1.le, hs_mem.2.trans ht₂.2⟩
    have hs_uIcc : s ∈ uIcc 0 S.T := by rwa [uIcc_of_le S.hT.le]
    have hs_Ioo : s ∈ Ioo t₁ t₂ := ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hs2⟩
    have hdΛ : HasDerivAt (gronwallExponent S) (gronwallRate S s) s := hsΛ hs_uIcc 0 h0T
    have hdΛ_neg : HasDerivAt (fun τ ↦ -gronwallExponent S τ) (-(gronwallRate S s)) s := hdΛ.neg
    have hdw : HasDerivAt (fun τ ↦ Real.exp (-gronwallExponent S τ))
        (Real.exp (-gronwallExponent S s) * -(gronwallRate S s)) s := hdΛ_neg.exp
    have hdh0 : HasDerivAt (fun τ ↦ (1 + Jcal S 0 p) + ∫ r in (0 : ℝ)..τ, energyTimeDeriv S r p)
        (energyTimeDeriv S s p) s :=
      (hsJ hs_uIcc 0 h0T).const_add (1 + Jcal S 0 p)
    have hdh : HasDerivAt (fun τ ↦ 1 + Jcal S τ p) (energyTimeDeriv S s p) s := by
      refine hdh0.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs_Ioo.1 hs_Ioo.2] with τ hτ
      have hτ_Icc : τ ∈ Icc 0 S.T := ⟨ht₁.1.trans hτ.1.le, hτ.2.le.trans ht₂.2⟩
      linarith [Jcal_sub_eq_integral S p ⟨le_rfl, S.hT.le⟩ hτ_Icc]
    have hdF : HasDerivAt F
        (Real.exp (-gronwallExponent S s) * -(gronwallRate S s) * (1 + Jcal S s p) +
          Real.exp (-gronwallExponent S s) * energyTimeDeriv S s p) s :=
      hdw.mul hdh
    rw [hdF.deriv]
    have hle_s : energyTimeDeriv S s p ≤ gronwallRate S s * (1 + Jcal S s p) :=
      (le_abs_self _).trans (hbd hs_Icc)
    have hexp_pos : 0 < Real.exp (-gronwallExponent S s) := Real.exp_pos _
    nlinarith
  have hint_nonpos : ∫ s in t₁..t₂, deriv F s ≤ 0 := by
    rw [intervalIntegral.integral_of_le hle]
    exact integral_nonpos_of_ae (ae_restrict_iff' measurableSet_Ioc |>.mpr hae_deriv)
  linarith [hftc, hint_nonpos]

/-- Discrete Grönwall energy estimate:
`1 + Jcal(T, p_N) + ∑_{k=0}^{N-1} Dcal(p_{k+1} - p_k) ≤ (1 + Jcal(0, p₀)) * exp(Λ(T))`. -/
theorem rimp_gronwall_bound {n : ℕ} (S : ElastoPlasticSystem n)
    (hf : ∀ t ∈ Icc 0 S.T, S.f t = 0) {p₀ : PlasticitySpace S.Ω} {N : ℕ} (hN : 1 ≤ N)
    {pSeq : Fin (N + 1) → PlasticitySpace S.Ω} (hrimp : IsRimpSolution S p₀ N pSeq) :
    1 + Jcal S S.T (pSeq (Fin.last N)) +
        ∑ k : Fin N, Dcal S (pSeq k.succ - pSeq k.castSucc) ≤
      (1 + Jcal S 0 p₀) * Real.exp (gronwallExponent S S.T) := by
  let w : ℝ → ℝ := fun t ↦ Real.exp (-gronwallExponent S t)
  have hstep : ∀ m : ℕ, (hm : m ≤ N) →
      w (rimpGridTime S.T N m) *
          (1 + Jcal S (rimpGridTime S.T N m) (pSeq ⟨m, Nat.lt_succ_of_le hm⟩)) +
        w S.T * ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 < m),
          Dcal S (pSeq k.succ - pSeq k.castSucc) ≤ 1 + Jcal S 0 p₀ := by
    intro m
    induction m with
    | zero =>
      intro _
      have hf0 : Finset.univ.filter (fun k : Fin N ↦ k.1 < 0) = ∅ := by ext k; simp
      rw [hf0, Finset.sum_empty, mul_zero, add_zero, rimpGridTime_zero]
      have hw0 : w 0 = 1 := by simp [w]
      have hp0 : pSeq ⟨0, Nat.lt_succ_of_le (Nat.zero_le N)⟩ = p₀ := hrimp.1
      rw [hw0, one_mul, hp0]
    | succ m ih =>
      intro hm
      let mf : Fin N := ⟨m, hm⟩
      have hfilt : Finset.univ.filter (fun k : Fin N ↦ k.1 < m + 1) =
          insert mf (Finset.univ.filter (fun k : Fin N ↦ k.1 < m)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, mf]; omega
      have hnotmem : mf ∉ Finset.univ.filter (fun k : Fin N ↦ k.1 < m) := by simp [mf]
      rw [hfilt, Finset.sum_insert hnotmem, mul_add]
      have htm : rimpGridTime S.T N m ∈ Icc 0 S.T :=
        rimpGridTime_mem_Icc S.hT.le hN (Nat.le_of_succ_le hm)
      have htm1 : rimpGridTime S.T N (m + 1) ∈ Icc 0 S.T :=
        rimpGridTime_mem_Icc S.hT.le hN hm
      have hdrop := (stepMinimizers_energy_drop S (rimpGridTime S.T N (m + 1)) (hrimp.2 mf)).2
      have hgron := exp_neg_gronwallExponent_mul_Jcal_antitone S hf (pSeq mf.castSucc) htm htm1
        (rimpGridTime_mono S.hT.le N (Nat.le_succ m))
      have hw_le : w S.T ≤ w (rimpGridTime S.T N (m + 1)) := by
        dsimp only [w]
        exact Real.exp_le_exp.mpr (neg_le_neg
          (gronwallExponent_mono S htm1 ⟨S.hT.le, le_rfl⟩ htm1.2))
      have hd_nn : 0 ≤ Dcal S (pSeq mf.succ - pSeq mf.castSucc) := Dcal_nonneg S _
      have hw1_pos : 0 < w (rimpGridTime S.T N (m + 1)) := Real.exp_pos _
      have h1 : w (rimpGridTime S.T N (m + 1)) *
            (1 + Jcal S (rimpGridTime S.T N (m + 1)) (pSeq mf.succ)) +
            w S.T * Dcal S (pSeq mf.succ - pSeq mf.castSucc) ≤
          w (rimpGridTime S.T N m) * (1 + Jcal S (rimpGridTime S.T N m) (pSeq mf.castSucc)) := by
        calc _ ≤ w (rimpGridTime S.T N (m + 1)) *
                (1 + Jcal S (rimpGridTime S.T N (m + 1)) (pSeq mf.succ)) +
                w (rimpGridTime S.T N (m + 1)) * Dcal S (pSeq mf.succ - pSeq mf.castSucc) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hw_le hd_nn)
          _ = w (rimpGridTime S.T N (m + 1)) *
                (1 + (Jcal S (rimpGridTime S.T N (m + 1)) (pSeq mf.succ) +
                  Dcal S (pSeq mf.succ - pSeq mf.castSucc))) := by ring
          _ ≤ w (rimpGridTime S.T N (m + 1)) *
                (1 + Jcal S (rimpGridTime S.T N (m + 1)) (pSeq mf.castSucc)) :=
              mul_le_mul_of_nonneg_left (by linarith) hw1_pos.le
          _ ≤ w (rimpGridTime S.T N m) * (1 + Jcal S (rimpGridTime S.T N m) (pSeq mf.castSucc)) :=
              hgron
      have hih := ih (Nat.le_of_succ_le hm)
      have hcast : pSeq ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ = pSeq mf.castSucc := rfl
      have hsucc : pSeq ⟨m + 1, Nat.lt_succ_of_le hm⟩ = pSeq mf.succ := rfl
      rw [hcast] at hih
      rw [hsucc]
      linarith
  have hNstep := hstep N le_rfl
  have hall : Finset.univ.filter (fun k : Fin N ↦ k.1 < N) = Finset.univ := by ext k; simp
  rw [hall, rimpGridTime_self S.T hN] at hNstep
  have hmul := mul_le_mul_of_nonneg_right hNstep (Real.exp_pos (gronwallExponent S S.T)).le
  have hcancel : w S.T * Real.exp (gronwallExponent S S.T) = 1 := by
    dsimp only [w]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hlhs : (w S.T * (1 + Jcal S S.T (pSeq (Fin.last N))) +
      w S.T * ∑ k : Fin N, Dcal S (pSeq k.succ - pSeq k.castSucc)) *
      Real.exp (gronwallExponent S S.T) =
      1 + Jcal S S.T (pSeq (Fin.last N)) +
        ∑ k : Fin N, Dcal S (pSeq k.succ - pSeq k.castSucc) := by
    have hfac : (w S.T * (1 + Jcal S S.T (pSeq (Fin.last N))) +
        w S.T * ∑ k : Fin N, Dcal S (pSeq k.succ - pSeq k.castSucc)) *
        Real.exp (gronwallExponent S S.T) =
        (w S.T * Real.exp (gronwallExponent S S.T)) *
          (1 + Jcal S S.T (pSeq (Fin.last N)) +
            ∑ k : Fin N, Dcal S (pSeq k.succ - pSeq k.castSucc)) := by ring
    rw [hfac, hcancel, one_mul]
  exact hlhs ▸ hmul

/-- Uniform bound on the number of jumps of discrete `(RIMP)` solutions under
`SatisfiesIdiscrete` and vanishing body forces. -/
theorem rimp_jumpFinset_card_bound {n : ℕ} (S : ElastoPlasticSystem n) {γ₀ : ℝ}
    (hγ₀ : HasPositiveMinDissipation S γ₀) (hf : ∀ t ∈ Icc 0 S.T, S.f t = 0)
    (p₀ : PlasticitySpace S.Ω) :
    ∃ M : ℕ, ∀ (N : ℕ), 1 ≤ N → ∀ pSeq : Fin (N + 1) → PlasticitySpace S.Ω,
      IsRimpSolution S p₀ N pSeq →
        (jumpFinset S.T (rimpInterpolant S.T N pSeq)).card ≤ M := by
  rw [hasPositiveMinDissipation_def] at hγ₀
  let K : ℝ := (1 + Jcal S 0 p₀) * Real.exp (gronwallExponent S S.T)
  refine ⟨Nat.floor (K / γ₀), fun N hN pSeq hrimp ↦ ?_⟩
  rw [card_jumpFinset_rimpInterpolant S.hT hN pSeq]
  let J := rimpJumpIndices pSeq
  have hsum_le : (J.card : ℝ) * γ₀ ≤ K := by
    have h1 : (J.card : ℝ) * γ₀ = ∑ _k ∈ J, γ₀ := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ _k ∈ J, γ₀ ≤ ∑ k ∈ J, Dcal S (pSeq k.succ - pSeq k.castSucc) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hne : pSeq k.succ - pSeq k.castSucc ≠ 0 :=
        sub_ne_zero.mpr ((mem_rimpJumpIndices_iff pSeq k).mp hk)
      have hmem : pSeq k.succ - pSeq k.castSucc ∈ S.I :=
        (stepMinimizers_energy_drop S (rimpGridTime S.T N (k.1 + 1)) (hrimp.2 k)).1
      exact hγ₀.2 _ hmem hne
    have h3 : ∑ k ∈ J, Dcal S (pSeq k.succ - pSeq k.castSucc) ≤
        ∑ k : Fin N, Dcal S (pSeq k.succ - pSeq k.castSucc) :=
      Finset.sum_le_univ_sum_of_nonneg fun k ↦ Dcal_nonneg S _
    have hgron := rimp_gronwall_bound S hf hN hrimp
    have hJnn : 0 ≤ Jcal S S.T (pSeq (Fin.last N)) :=
      Jcal_nonneg_of_f_eq_zero S (hf S.T ⟨S.hT.le, le_rfl⟩) _
    linarith [h1, h2, h3, hgron, hJnn]
  exact Nat.le_floor ((le_div_iff₀ hγ₀.1).mpr hsum_le)

/-- Uniform `BV([0, T]; P)` total-variation bound for `(RIMP)` interpolants under
`SatisfiesIdiscrete` and vanishing body forces. -/
theorem rimp_eVariationOn_bound {n : ℕ} (S : ElastoPlasticSystem n) {γ₀ : ℝ}
    (hdisc : SatisfiesIdiscrete S γ₀) (hf : ∀ t ∈ Icc 0 S.T, S.f t = 0)
    (p₀ : PlasticitySpace S.Ω) :
    ∃ C : ℝ≥0, ∀ (N : ℕ), 1 ≤ N → ∀ pSeq : Fin (N + 1) → PlasticitySpace S.Ω,
      IsRimpSolution S p₀ N pSeq →
        eVariationOn (rimpInterpolant S.T N pSeq) (Icc 0 S.T) ≤ C ∧
          BoundedVariationOn (rimpInterpolant S.T N pSeq) (Icc 0 S.T) := by
  rw [satisfiesIdiscrete_def] at hdisc
  obtain ⟨M, hM⟩ := rimp_jumpFinset_card_bound S hdisc.1 hf p₀
  obtain ⟨R₀, hR₀⟩ := hdisc.2.isBounded.subset_closedBall (0 : PlasticitySpace S.Ω)
  let R : ℝ≥0 := ⟨max R₀ 0, le_max_right _ _⟩
  have hbound : ∀ q ∈ S.I, ‖q‖ ≤ (R : ℝ) := fun q hq ↦
    (mem_closedBall_zero_iff.mp (hR₀ hq)).trans (le_max_left R₀ 0)
  refine ⟨(M : ℝ≥0) * R, fun N hN pSeq hrimp ↦ ?_⟩
  have hcard : (rimpJumpIndices pSeq).card ≤ M := by
    rw [← card_jumpFinset_rimpInterpolant S.hT hN pSeq]
    exact hM N hN pSeq hrimp
  have hvar : eVariationOn (rimpInterpolant S.T N pSeq) (Icc 0 S.T) ≤ ((M : ℝ≥0) * R : ℝ≥0∞) := by
    refine (eVariationOn_rimpInterpolant_le S.hT pSeq).trans ?_
    let J := rimpJumpIndices pSeq
    have hsum_eq : ∑ k : Fin N, edist (pSeq k.succ) (pSeq k.castSucc) =
        ∑ k ∈ J, edist (pSeq k.succ) (pSeq k.castSucc) := by
      rw [← Finset.sum_subset (Finset.subset_univ J)]
      intro k _ hk
      have heq : pSeq k.succ = pSeq k.castSucc := by
        by_contra hne; exact hk ((mem_rimpJumpIndices_iff pSeq k).mpr hne)
      rw [heq, edist_dist, dist_self, ENNReal.ofReal_zero]
    rw [hsum_eq]
    have hterm : ∀ k ∈ J, edist (pSeq k.succ) (pSeq k.castSucc) ≤ (R : ℝ≥0∞) := fun k _ ↦ by
      rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hbound _
        (stepMinimizers_energy_drop S (rimpGridTime S.T N (k.1 + 1)) (hrimp.2 k)).1)
    calc ∑ k ∈ J, edist (pSeq k.succ) (pSeq k.castSucc)
        ≤ ∑ _k ∈ J, (R : ℝ≥0∞) := Finset.sum_le_sum hterm
      _ = (J.card : ℝ≥0∞) * (R : ℝ≥0∞) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ≥0∞) * (R : ℝ≥0∞) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) bot_le
      _ = (((M : ℝ≥0) * R : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
  exact ⟨hvar, ne_top_of_le_ne_top ENNReal.coe_ne_top hvar⟩

end UniformEstimates

end Papers.arxiv_2609_37584.ElastoPlasticity
