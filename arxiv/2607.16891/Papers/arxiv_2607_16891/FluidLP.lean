module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Aswin Chandrasekaran,
  "Certified-Gap Dual-Price Policies for Real-Time Truckload Bid Acceptance with
  Relocating, Clock-Constrained Resources",
  arXiv:2607.16891 (v1), https://arxiv.org/abs/2607.16891v1.
Original paper copyright (c) 2026 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2607_16891/README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hourly Fluid Network LP, Subcritical Pinning, and Threshold Separation

This module formalizes Section 5.1 and Appendix A.1 (`\label{sec:fluid}`,
Assumption 1 `\label{ass:regime}`, Lemma 2 `\label{lem:flat}`, Assumption 2 `\label{ass:sep}`)
of Aswin Chandrasekaran, *"Certified-Gap Dual-Price Policies for Real-Time Truckload Bid Acceptance
with Relocating, Clock-Constrained Resources"* (`arXiv:2607.16891v1`).

The hourly fluid LP is aligned **exactly** with the continuous-time integral flow balance
`z_m(t) = z_m^0 + ∑_{δ_l = m} ∫_0^{(t - τ_l)_+} u_l(s) ds - ∑_{o_l = m} ∫_0^t u_l(s) ds`
for piecewise-constant hourly rates `u_l(h)` on `[h, h + 1)`:
`fluidIdleMassCont net u m (t : ℝ) = fluidIdleMass net u m t` at every integer `t ≤ T`, and
`fluidIdleMassCont net u m` is piecewise affine on each hour `[h, h + 1]`, so discrete
subcriticality `∀ k ≤ T, zMin ≤ fluidIdleMass net u m k` is equivalent to continuous-time
subcriticality `∀ t ∈ [0, T], zMin ≤ fluidIdleMassCont net u m t`.

## Main declarations

* `FluidNetworkData`, `IsValidFluidNetwork`, `fluidCumDispatch`, `fluidIdleMassCont`,
  `fluidIdleMass`, `fluidPipelineMass`, `fluidTerminalMass`, `fluidObj`, `IsFluidPrimalFeasible`,
  `FluidDualVars`, `IsFluidDualFeasible`, `fluidDualObj`, `SatisfiesFluidCompSlack`:
  continuous-aligned hourly fluid LP and exact primal-dual decomposition.
* `fluidIdleMassCont_natCast`, `fluidIdleMassCont_ge_of_discrete`: exact agreement between
  continuous-time Eq. (6) and the hourly LP.
* `fluidDualObj_sub_fluidObj_eq`, `fluidObj_le_fluidDualObj`,
  `fluidObj_eq_fluidDualObj_of_compSlack`: exact complementary slackness identity.
* `IsSubcriticalFluid`, `pot_eq_omega_mul_termVal_of_subcritical`,
  `fluidThreshold_eq_pinnedThreshold_of_subcritical`,
  `fluidOptScore_eq_fluidGradientScore_of_subcritical`,
  `pot_eq_of_local_idle_pos`, `exists_binding_capacity_of_naivePenalty_pos`:
  Assumption 1 (A1) and Lemma 2.
* `IsFluidServedCell`, `IsFluidRejectedCell`, `ThresholdSeparation`,
  `subcriticalWitnessNet`: Assumption 2 (A3') and a concrete non-vacuous subcritical network.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_16891

/-! ### Section 5.1: Hourly fluid network LP (aligned with continuous-time Eq. (6)) -/

/-- Hourly fluid network LP data over finite market set `M`, finite lane set `L`, and integer
horizon `T` (hourly cells `(l, h)` for `h : Fin T`). -/
@[ext]
structure FluidNetworkData (M L : Type*) (T : ℕ) where
  /-- Origin market `o_l` of lane `l`. -/
  origin : L → M
  /-- Destination market `δ_l` of lane `l`. -/
  dest : L → M
  /-- Rest-inclusive integer occupation time `τ_l ≥ 1` of lane `l` (in hours). -/
  occTime : L → ℕ
  /-- Hourly arrival rate `Λ_l(h)` on cell `(l, h)`. -/
  arrivalRate : L → Fin T → ℝ
  /-- Mean reward `r̄_l(h)` on cell `(l, h)`. -/
  meanReward : L → Fin T → ℝ
  /-- Initial per-resource idle mass distribution `z_m^0`. -/
  initMass : M → ℝ
  /-- Terminal market value potential `V(m)`. -/
  termVal : M → ℝ
  /-- Terminal fleet potential weight `ω`. -/
  omega : ℝ

section FluidModel

variable {M L : Type*} {T : ℕ}

/-- Validity of `FluidNetworkData`: positive horizon, positive occupation times `τ_l ≥ 1`,
nonnegative arrival rates, and a valid probability distribution of initial idle mass
(`z_m^0 ≥ 0`, `∑_m z_m^0 = 1`). -/
def IsValidFluidNetwork [Fintype M] (net : FluidNetworkData M L T) : Prop :=
  0 < T ∧
    (∀ l : L, 0 < net.occTime l) ∧
    (∀ l : L, ∀ h : Fin T, 0 ≤ net.arrivalRate l h) ∧
    (∀ m : M, 0 ≤ net.initMass m) ∧
    (∑ m : M, net.initMass m) = 1

theorem isValidFluidNetwork_def [Fintype M] (net : FluidNetworkData M L T) :
    IsValidFluidNetwork net ↔
      0 < T ∧
        (∀ l : L, 0 < net.occTime l) ∧
        (∀ l : L, ∀ h : Fin T, 0 ≤ net.arrivalRate l h) ∧
        (∀ m : M, 0 ≤ net.initMass m) ∧
        (∑ m : M, net.initMass m) = 1 := by
  exact Iff.rfl

/-- Continuous-time cumulative fluid dispatch `∫_0^t u_l(s) ds` for a piecewise-constant hourly
dispatch rate `u : L → Fin T → ℝ` on `[h, h + 1)`. -/
def fluidCumDispatch (u : L → Fin T → ℝ) (l : L) (t : ℝ) : ℝ :=
  ∑ h : Fin T, u l h * max 0 (min 1 (t - (h.val : ℝ)))

theorem fluidCumDispatch_def (u : L → Fin T → ℝ) (l : L) (t : ℝ) :
    fluidCumDispatch u l t = ∑ h : Fin T, u l h * max 0 (min 1 (t - (h.val : ℝ))) := by
  exact rfl

/-- Continuous-time cumulative fluid dispatch vanishes at `t ≤ 0`. -/
theorem fluidCumDispatch_of_nonpos (u : L → Fin T → ℝ) (l : L) {t : ℝ} (ht : t ≤ 0) :
    fluidCumDispatch u l t = 0 := by
  rw [fluidCumDispatch_def]
  refine Finset.sum_eq_zero fun h _ ↦ ?_
  have hle : t - (h.val : ℝ) ≤ 0 := by
    have : (0 : ℝ) ≤ (h.val : ℝ) := Nat.cast_nonneg _
    linarith
  have hmin : min 1 (t - (h.val : ℝ)) ≤ 0 := le_trans (min_le_right _ _) hle
  rw [max_eq_left hmin, mul_zero]

/-- At any natural number `n`, `fluidCumDispatch u l n = ∑_{h < n} u l h`. -/
theorem fluidCumDispatch_natCast (u : L → Fin T → ℝ) (l : L) (n : ℕ) :
    fluidCumDispatch u l (n : ℝ) =
      ∑ h : Fin T, if h.val < n then u l h else 0 := by
  rw [fluidCumDispatch_def]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  by_cases hlt : h.val < n
  · have hge : (1 : ℝ) ≤ (n : ℝ) - (h.val : ℝ) := by
      have : h.val + 1 ≤ n := hlt
      have : ((h.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr this
      push_cast at this
      linarith
    simp [hlt, min_eq_left hge]
  · have hle : (n : ℝ) - (h.val : ℝ) ≤ 0 := by
      have : n ≤ h.val := Nat.le_of_not_lt hlt
      have : (n : ℝ) ≤ (h.val : ℝ) := Nat.cast_le.mpr this
      linarith
    have hmin : min 1 ((n : ℝ) - (h.val : ℝ)) ≤ 0 := le_trans (min_le_right _ _) hle
    simp [hlt, max_eq_left hmin]

/-- Continuous-time cumulative dispatch is affine on each hour interval `[k, k + 1]`. -/
theorem fluidCumDispatch_affine_on_hour (u : L → Fin T → ℝ) (l : L) (k : ℕ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    fluidCumDispatch u l ((k : ℝ) + θ) =
      (1 - θ) * fluidCumDispatch u l (k : ℝ) +
        θ * fluidCumDispatch u l ((k + 1 : ℕ) : ℝ) := by
  rw [fluidCumDispatch_def, fluidCumDispatch_natCast, fluidCumDispatch_natCast,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  by_cases hlt : h.val < k
  · have hlt1 : h.val < k + 1 := Nat.lt_succ_of_lt hlt
    have hge : (1 : ℝ) ≤ ((k : ℝ) + θ) - (h.val : ℝ) := by
      have : ((h.val + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hlt
      push_cast at this; linarith
    simp only [hlt, hlt1, ite_true, min_eq_left hge, max_eq_right (show (0 : ℝ) ≤ 1 by norm_num)]
    ring
  · by_cases heq : h.val = k
    · have hlt1 : h.val < k + 1 := by omega
      have hsub : ((k : ℝ) + θ) - (h.val : ℝ) = θ := by rw [heq]; ring
      simp only [hlt, hlt1, ite_false, ite_true, hsub, min_eq_right hθ1, max_eq_right hθ0]
      ring
    · have hgt : k + 1 ≤ h.val := by omega
      have hlt1 : ¬(h.val < k + 1) := by omega
      have hle : ((k : ℝ) + θ) - (h.val : ℝ) ≤ 0 := by
        have : ((k + 1 : ℕ) : ℝ) ≤ (h.val : ℝ) := Nat.cast_le.mpr hgt
        push_cast at this; linarith
      have hmin : min 1 (((k : ℝ) + θ) - (h.val : ℝ)) ≤ 0 := le_trans (min_le_right _ _) hle
      simp only [hlt, hlt1, ite_false, max_eq_left hmin]
      ring

/-- Continuous-time fluid idle mass `z_m(t)` from Eq. (6):
`z_m(t) = z_m^0 + ∑_{δ_l = m} ∫_0^{(t - τ_l)_+} u_l - ∑_{o_l = m} ∫_0^t u_l`. -/
def fluidIdleMassCont [DecidableEq M] [Fintype L] (net : FluidNetworkData M L T)
    (u : L → Fin T → ℝ) (m : M) (t : ℝ) : ℝ :=
  net.initMass m +
    (∑ l : L, if net.dest l = m then fluidCumDispatch u l (max 0 (t - (net.occTime l : ℝ)))
      else 0) -
    ∑ l : L, if net.origin l = m then fluidCumDispatch u l t else 0

theorem fluidIdleMassCont_def [DecidableEq M] [Fintype L] (net : FluidNetworkData M L T)
    (u : L → Fin T → ℝ) (m : M) (t : ℝ) :
    fluidIdleMassCont net u m t =
      net.initMass m +
        (∑ l : L, if net.dest l = m then fluidCumDispatch u l (max 0 (t - (net.occTime l : ℝ)))
          else 0) -
        ∑ l : L, if net.origin l = m then fluidCumDispatch u l t else 0 := by
  exact rfl

/-- Discrete hourly fluid idle mass `z_m(t)` at integer time `t : ℕ`:
initial mass plus completed arrivals (`h + τ_l < t`) minus departures (`h < t`). -/
def fluidIdleMass [DecidableEq M] [Fintype L] (net : FluidNetworkData M L T)
    (u : L → Fin T → ℝ) (m : M) (t : ℕ) : ℝ :=
  net.initMass m +
    (∑ l : L, if net.dest l = m then
      ∑ h : Fin T, if h.val + net.occTime l < t then u l h else 0 else 0) -
    ∑ l : L, if net.origin l = m then
      ∑ h : Fin T, if h.val < t then u l h else 0 else 0

theorem fluidIdleMass_def [DecidableEq M] [Fintype L] (net : FluidNetworkData M L T)
    (u : L → Fin T → ℝ) (m : M) (t : ℕ) :
    fluidIdleMass net u m t =
      net.initMass m +
        (∑ l : L, if net.dest l = m then
          ∑ h : Fin T, if h.val + net.occTime l < t then u l h else 0 else 0) -
        ∑ l : L, if net.origin l = m then
          ∑ h : Fin T, if h.val < t then u l h else 0 else 0 := by
  exact rfl

/-- At `t = 0`, the discrete fluid idle mass equals `z_m^0`. -/
@[simp]
theorem fluidIdleMass_zero [DecidableEq M] [Fintype L] (net : FluidNetworkData M L T)
    (u : L → Fin T → ℝ) (m : M) :
    fluidIdleMass net u m 0 = net.initMass m := by
  simp [fluidIdleMass]

/-- Exact agreement between continuous-time Eq. (6) and the hourly discrete idle mass at every
integer timestamp `t : ℕ`. -/
theorem fluidIdleMassCont_natCast [DecidableEq M] [Fintype L] (net : FluidNetworkData M L T)
    (u : L → Fin T → ℝ) (m : M) (t : ℕ) :
    fluidIdleMassCont net u m (t : ℝ) = fluidIdleMass net u m t := by
  rw [fluidIdleMassCont_def, fluidIdleMass_def]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs
    · by_cases hle : net.occTime l ≤ t
      · have hsub : max (0 : ℝ) ((t : ℝ) - (net.occTime l : ℝ)) =
            ((t - net.occTime l : ℕ) : ℝ) := by
          rw [Nat.cast_sub hle, max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
        rw [hsub, fluidCumDispatch_natCast]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        have hiff : h.val < t - net.occTime l ↔ h.val + net.occTime l < t := by omega
        simp [hiff]
      · have hge : (t : ℝ) - (net.occTime l : ℝ) ≤ 0 := by
          have : t ≤ net.occTime l := Nat.le_of_not_le hle
          linarith [Nat.cast_le (α := ℝ).mpr this]
        rw [max_eq_left hge, fluidCumDispatch_of_nonpos _ _ le_rfl]
        symm
        refine Finset.sum_eq_zero fun h _ ↦ ?_
        have : ¬(h.val + net.occTime l < t) := by omega
        simp [this]
    · rfl
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs
    · exact fluidCumDispatch_natCast u l t
    · rfl

/-- Continuous-time fluid idle mass is affine on every hour interval `[k, k + 1]`. -/
theorem fluidIdleMassCont_affine_on_hour [DecidableEq M] [Fintype L]
    (net : FluidNetworkData M L T) (u : L → Fin T → ℝ)
    (m : M) (k : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    fluidIdleMassCont net u m ((k : ℝ) + θ) =
      (1 - θ) * fluidIdleMass net u m k + θ * fluidIdleMass net u m (k + 1) := by
  rw [← fluidIdleMassCont_natCast, ← fluidIdleMassCont_natCast]
  rw [fluidIdleMassCont_def, fluidIdleMassCont_def, fluidIdleMassCont_def]
  have hin :
      (∑ l : L, if net.dest l = m then
          fluidCumDispatch u l (max 0 (((k : ℝ) + θ) - (net.occTime l : ℝ))) else 0) =
        (1 - θ) * (∑ l : L, if net.dest l = m then
            fluidCumDispatch u l (max 0 ((k : ℝ) - (net.occTime l : ℝ))) else 0) +
          θ * (∑ l : L, if net.dest l = m then
            fluidCumDispatch u l (max 0 (((k + 1 : ℕ) : ℝ) - (net.occTime l : ℝ))) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs
    · by_cases hle : net.occTime l ≤ k
      · have h1 : max (0 : ℝ) ((k : ℝ) - (net.occTime l : ℝ)) =
            ((k - net.occTime l : ℕ) : ℝ) := by
          rw [Nat.cast_sub hle, max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
        have h2 : max (0 : ℝ) (((k + 1 : ℕ) : ℝ) - (net.occTime l : ℝ)) =
            (((k - net.occTime l) + 1 : ℕ) : ℝ) := by
          have hle1 : net.occTime l ≤ k + 1 := Nat.le_succ_of_le hle
          rw [max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr hle1)), ← Nat.cast_sub hle1]
          congr 1
          omega
        have h3 : max (0 : ℝ) (((k : ℝ) + θ) - (net.occTime l : ℝ)) =
            ((k - net.occTime l : ℕ) : ℝ) + θ := by
          rw [Nat.cast_sub hle]
          have hnn : (0 : ℝ) ≤ (k : ℝ) - (net.occTime l : ℝ) :=
            sub_nonneg.mpr (Nat.cast_le.mpr hle)
          rw [max_eq_right (by linarith)]; ring
        rw [h1, h2, h3]
        exact fluidCumDispatch_affine_on_hour u l (k - net.occTime l) hθ0 hθ1
      · have hgt : k + 1 ≤ net.occTime l := by omega
        have h0a : ((k : ℝ) + θ) - (net.occTime l : ℝ) ≤ 0 := by
          have : ((k + 1 : ℕ) : ℝ) ≤ (net.occTime l : ℝ) := Nat.cast_le.mpr hgt
          push_cast at this; linarith
        have h0b : (k : ℝ) - (net.occTime l : ℝ) ≤ 0 := by linarith
        have h0c : ((k + 1 : ℕ) : ℝ) - (net.occTime l : ℝ) ≤ 0 := by
          have : ((k + 1 : ℕ) : ℝ) ≤ (net.occTime l : ℝ) := Nat.cast_le.mpr hgt
          linarith
        rw [max_eq_left h0a, max_eq_left h0b, max_eq_left h0c,
          fluidCumDispatch_of_nonpos _ _ le_rfl]
        ring
    · ring
  have hout :
      (∑ l : L, if net.origin l = m then fluidCumDispatch u l ((k : ℝ) + θ) else 0) =
        (1 - θ) * (∑ l : L, if net.origin l = m then fluidCumDispatch u l (k : ℝ) else 0) +
          θ * (∑ l : L, if net.origin l = m then
            fluidCumDispatch u l ((k + 1 : ℕ) : ℝ) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs
    · exact fluidCumDispatch_affine_on_hour u l k hθ0 hθ1
    · ring
  rw [hin, hout]
  ring

/-- Continuous-time subcriticality `∀ t ∈ [0, T], zMin ≤ fluidIdleMassCont net u m t` follows
directly from the discrete grid inequalities `∀ k ≤ T, zMin ≤ fluidIdleMass net u m k`. -/
theorem fluidIdleMassCont_ge_of_discrete [DecidableEq M] [Fintype L]
    {net : FluidNetworkData M L T} {u : L → Fin T → ℝ}
    {m : M} {zMin : ℝ} (hdisc : ∀ k : ℕ, k ≤ T → zMin ≤ fluidIdleMass net u m k)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ (T : ℝ)) :
    zMin ≤ fluidIdleMassCont net u m t := by
  by_cases hEq : t = (T : ℝ)
  · rw [hEq, fluidIdleMassCont_natCast]
    exact hdisc T le_rfl
  · have hlt : t < (T : ℝ) := lt_of_le_of_ne htT hEq
    set k : ℕ := Nat.floor t
    have hk_le : (k : ℝ) ≤ t := Nat.floor_le ht0
    have hlt_succ : t < ((k + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one t
    have hkT : k < T := by
      by_contra hge
      have : (T : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.le_of_not_lt hge)
      linarith
    set θ : ℝ := t - (k : ℝ)
    have hθ0 : 0 ≤ θ := by linarith
    have hθ1 : θ ≤ 1 := by push_cast at hlt_succ; linarith
    have ht_eq : t = (k : ℝ) + θ := by ring
    rw [ht_eq, fluidIdleMassCont_affine_on_hour net u m k hθ0 hθ1]
    have h1 := hdisc k (Nat.le_of_lt hkT)
    have h2 := hdisc (k + 1) hkT
    nlinarith

/-- One-step hourly flow-balance recursion:
`z_m(h + 1) = z_m(h) + ∑_{δ_l = m, τ_l ≤ h} u_l(h - τ_l) - ∑_{o_l = m} u_l(h)`. -/
theorem fluidIdleMass_succ [DecidableEq M] [Fintype L] (net : FluidNetworkData M L T)
    (u : L → Fin T → ℝ) (m : M) (h : Fin T) :
    fluidIdleMass net u m (h.val + 1) =
      fluidIdleMass net u m h.val +
        (∑ l : L, if net.dest l = m then
          ∑ j : Fin T, if j.val + net.occTime l = h.val then u l j else 0 else 0) -
        ∑ l : L, if net.origin l = m then u l h else 0 := by
  rw [fluidIdleMass_def, fluidIdleMass_def]
  have hin :
      (∑ l : L, if net.dest l = m then
          ∑ j : Fin T, if j.val + net.occTime l < h.val + 1 then u l j else 0 else 0) =
        (∑ l : L, if net.dest l = m then
            ∑ j : Fin T, if j.val + net.occTime l < h.val then u l j else 0 else 0) +
          ∑ l : L, if net.dest l = m then
            ∑ j : Fin T, if j.val + net.occTime l = h.val then u l j else 0 else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hlt : j.val + net.occTime l < h.val
      · have hlt1 : j.val + net.occTime l < h.val + 1 := Nat.lt_succ_of_lt hlt
        have hne : j.val + net.occTime l ≠ h.val := Nat.ne_of_lt hlt
        simp [hlt, hlt1, hne]
      · by_cases heq : j.val + net.occTime l = h.val
        · simp [heq]
        · have hnot1 : ¬(j.val + net.occTime l < h.val + 1) := by omega
          simp [hlt, heq, hnot1]
    · simp
  have hout :
      (∑ l : L, if net.origin l = m then
          ∑ j : Fin T, if j.val < h.val + 1 then u l j else 0 else 0) =
        (∑ l : L, if net.origin l = m then
            ∑ j : Fin T, if j.val < h.val then u l j else 0 else 0) +
          ∑ l : L, if net.origin l = m then u l h else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs
    · have hsplit :
          (∑ j : Fin T, if j.val < h.val + 1 then u l j else 0) =
            (∑ j : Fin T, if j.val < h.val then u l j else 0) +
              ∑ j : Fin T, if j = h then u l j else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hlt : j.val < h.val
        · have hlt1 : j.val < h.val + 1 := Nat.lt_succ_of_lt hlt
          have hne : j ≠ h := fun heq ↦ Nat.ne_of_lt hlt (congrArg Fin.val heq)
          simp [hlt, hlt1, hne]
        · by_cases heq : j = h
          · subst heq; simp
          · have hnot1 : ¬(j.val < h.val + 1) := by
              intro h1
              exact heq (Fin.ext (by omega))
            simp [hlt, heq, hnot1]
      rw [hsplit]
      simp
    · simp
  rw [hin, hout]
  ring

/-- In-transit pipeline mass bound for destination market `m` at the horizon `T`: dispatches
`(l, h)` with `δ_l = m` whose completion time `h + τ_l ≥ T` lands at or after the horizon. -/
def fluidPipelineMass [DecidableEq M] [Fintype L] (net : FluidNetworkData M L T)
    (u : L → Fin T → ℝ) (m : M) : ℝ :=
  ∑ l : L, if net.dest l = m then
    ∑ h : Fin T, if T ≤ h.val + net.occTime l then u l h else 0 else 0

theorem fluidPipelineMass_def [DecidableEq M] [Fintype L] (net : FluidNetworkData M L T)
    (u : L → Fin T → ℝ) (m : M) :
    fluidPipelineMass net u m =
      ∑ l : L, if net.dest l = m then
        ∑ h : Fin T, if T ≤ h.val + net.occTime l then u l h else 0 else 0 := by
  exact rfl

/-- Pipeline-inclusive terminal mass `z̃_m(T) = z_m(T) + pipeline_m(T)` matching Eq. (6). -/
def fluidTerminalMass [DecidableEq M] [Fintype L] (net : FluidNetworkData M L T)
    (u : L → Fin T → ℝ) (m : M) : ℝ :=
  fluidIdleMass net u m T + fluidPipelineMass net u m

theorem fluidTerminalMass_def [DecidableEq M] [Fintype L] (net : FluidNetworkData M L T)
    (u : L → Fin T → ℝ) (m : M) :
    fluidTerminalMass net u m = fluidIdleMass net u m T + fluidPipelineMass net u m := by
  exact rfl

/-- Pipeline-inclusive terminal mass satisfies exact net-flow balance across `[0, T)`:
`z̃_m(T) = z_m^0 + ∑_{δ_l = m, h} u_l(h) - ∑_{o_l = m, h} u_l(h)`. -/
theorem fluidTerminalMass_eq_init_add_netFlow [DecidableEq M] [Fintype L]
    (net : FluidNetworkData M L T) (u : L → Fin T → ℝ) (m : M) :
    fluidTerminalMass net u m =
      net.initMass m +
        (∑ l : L, if net.dest l = m then ∑ h : Fin T, u l h else 0) -
        ∑ l : L, if net.origin l = m then ∑ h : Fin T, u l h else 0 := by
  rw [fluidTerminalMass_def, fluidIdleMass_def, fluidPipelineMass_def]
  have hin :
      (∑ l : L, if net.dest l = m then
          ∑ h : Fin T, if h.val + net.occTime l < T then u l h else 0 else 0) +
        (∑ l : L, if net.dest l = m then
          ∑ h : Fin T, if T ≤ h.val + net.occTime l then u l h else 0 else 0) =
        ∑ l : L, if net.dest l = m then ∑ h : Fin T, u l h else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      by_cases hlt : h.val + net.occTime l < T
      · simp [hlt, Nat.not_le.mpr hlt]
      · simp [hlt, Nat.le_of_not_lt hlt]
    · simp
  have hout :
      (∑ l : L, if net.origin l = m then
          ∑ h : Fin T, if h.val < T then u l h else 0 else 0) =
        ∑ l : L, if net.origin l = m then ∑ h : Fin T, u l h else 0 := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs
    · refine Finset.sum_congr rfl fun h _ ↦ by simp [h.isLt]
    · rfl
  linarith

/-- Total pipeline-inclusive terminal mass across all markets is conserved:
`∑_m z̃_m(T) = ∑_m z_m^0`. -/
theorem sum_fluidTerminalMass [Fintype M] [DecidableEq M] [Fintype L]
    (net : FluidNetworkData M L T) (u : L → Fin T → ℝ) :
    (∑ m : M, fluidTerminalMass net u m) = ∑ m : M, net.initMass m := by
  have hrew :
      (∑ m : M, fluidTerminalMass net u m) =
        (∑ m : M, net.initMass m) +
          (∑ m : M, ∑ l : L, if net.dest l = m then ∑ h : Fin T, u l h else 0) -
          (∑ m : M, ∑ l : L, if net.origin l = m then ∑ h : Fin T, u l h else 0) := by
    simp only [fluidTerminalMass_eq_init_add_netFlow, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  have hdest :
      (∑ m : M, ∑ l : L, if net.dest l = m then ∑ h : Fin T, u l h else 0) =
        ∑ l : L, ∑ h : Fin T, u l h := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ by simp
  have horig :
      (∑ m : M, ∑ l : L, if net.origin l = m then ∑ h : Fin T, u l h else 0) =
        ∑ l : L, ∑ h : Fin T, u l h := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ by simp
  linarith

/-- Hourly fluid LP primal objective:
`∑_{l, h} r̄_l(h) u_l(h) + ω ∑_m V(m) z̃_m(T)`. -/
def fluidObj [Fintype M] [DecidableEq M] [Fintype L] (net : FluidNetworkData M L T)
    (u : L → Fin T → ℝ) : ℝ :=
  (∑ l : L, ∑ h : Fin T, net.meanReward l h * u l h) +
    net.omega * ∑ m : M, net.termVal m * fluidTerminalMass net u m

theorem fluidObj_def [Fintype M] [DecidableEq M] [Fintype L] (net : FluidNetworkData M L T)
    (u : L → Fin T → ℝ) :
    fluidObj net u =
      (∑ l : L, ∑ h : Fin T, net.meanReward l h * u l h) +
        net.omega * ∑ m : M, net.termVal m * fluidTerminalMass net u m := by
  exact rfl

/-- Primal feasibility of hourly dispatch rates `u : L → Fin T → ℝ`:
`0 ≤ u_l(h) ≤ Λ_l(h)` on every cell and nonnegative idle mass `z_m(t) ≥ 0` at every `t ≤ T`. -/
def IsFluidPrimalFeasible [DecidableEq M] [Fintype L] (net : FluidNetworkData M L T)
    (u : L → Fin T → ℝ) : Prop :=
  (∀ l : L, ∀ h : Fin T, 0 ≤ u l h ∧ u l h ≤ net.arrivalRate l h) ∧
    ∀ m : M, ∀ t : ℕ, t ≤ T → 0 ≤ fluidIdleMass net u m t

theorem isFluidPrimalFeasible_def [DecidableEq M] [Fintype L] (net : FluidNetworkData M L T)
    (u : L → Fin T → ℝ) :
    IsFluidPrimalFeasible net u ↔
      (∀ l : L, ∀ h : Fin T, 0 ≤ u l h ∧ u l h ≤ net.arrivalRate l h) ∧
        ∀ m : M, ∀ t : ℕ, t ≤ T → 0 ≤ fluidIdleMass net u m t := by
  exact Iff.rfl

/-- Dual variables `(λ_l(h), w_m(t))` of the hourly fluid LP: arrival-capacity duals
`loadDual : L → Fin T → ℝ` and node potentials `pot : M → ℕ → ℝ` (for `t ≤ T`, extended to
`ω V(m)` for `t > T`). -/
@[ext]
structure FluidDualVars (M L : Type*) (T : ℕ) where
  /-- Arrival-capacity dual price `λ_l(h)` on cell `(l, h)`. -/
  loadDual : L → Fin T → ℝ
  /-- Node potential `w_m(t)` on market `m` at hour `t`. -/
  pot : M → ℕ → ℝ

/-- Extended node potential: `w_m(s)` for `s < T`, and terminal coefficient `ω V(m)` for `s ≥ T`
when landing at or beyond the horizon. -/
def fluidPotExt (net : FluidNetworkData M L T) (d : FluidDualVars M L T) (m : M) (s : ℕ) : ℝ :=
  if s < T then d.pot m s else net.omega * net.termVal m

theorem fluidPotExt_def (net : FluidNetworkData M L T) (d : FluidDualVars M L T) (m : M) (s : ℕ) :
    fluidPotExt net d m s = if s < T then d.pot m s else net.omega * net.termVal m := by
  exact rfl

@[simp]
theorem fluidPotExt_of_lt (net : FluidNetworkData M L T) (d : FluidDualVars M L T) (m : M)
    {s : ℕ} (hs : s < T) :
    fluidPotExt net d m s = d.pot m s := by
  simp [fluidPotExt, hs]

@[simp]
theorem fluidPotExt_of_ge (net : FluidNetworkData M L T) (d : FluidDualVars M L T) (m : M)
    {s : ℕ} (hs : T ≤ s) :
    fluidPotExt net d m s = net.omega * net.termVal m := by
  simp [fluidPotExt, Nat.not_lt.mpr hs]

/-- Dual feasibility of `d = (λ, w)` on the hourly fluid LP:
nonnegativity `λ_l(h) ≥ 0`, dispatch-arc condition (D1)
`w_{o_l}(h) ≥ r̄_l(h) - λ_l(h) + fluidPotExt(δ_l, h + τ_l)`,
waiting-arc monotonicity (D2) `w_m(h) ≥ w_m(h + 1)` for `h < T`,
and terminal boundary `w_m(T) ≥ ω V(m)`. -/
def IsFluidDualFeasible (net : FluidNetworkData M L T) (d : FluidDualVars M L T) : Prop :=
  (∀ l : L, ∀ h : Fin T, 0 ≤ d.loadDual l h) ∧
    (∀ l : L, ∀ h : Fin T,
      net.meanReward l h - d.loadDual l h +
          fluidPotExt net d (net.dest l) (h.val + net.occTime l) ≤
        d.pot (net.origin l) h.val) ∧
    (∀ m : M, ∀ h : Fin T, d.pot m (h.val + 1) ≤ d.pot m h.val) ∧
    (∀ m : M, net.omega * net.termVal m ≤ d.pot m T)

theorem isFluidDualFeasible_def (net : FluidNetworkData M L T) (d : FluidDualVars M L T) :
    IsFluidDualFeasible net d ↔
      (∀ l : L, ∀ h : Fin T, 0 ≤ d.loadDual l h) ∧
        (∀ l : L, ∀ h : Fin T,
          net.meanReward l h - d.loadDual l h +
              fluidPotExt net d (net.dest l) (h.val + net.occTime l) ≤
            d.pot (net.origin l) h.val) ∧
        (∀ m : M, ∀ h : Fin T, d.pot m (h.val + 1) ≤ d.pot m h.val) ∧
        (∀ m : M, net.omega * net.termVal m ≤ d.pot m T) := by
  exact Iff.rfl

/-- Fluid LP dual objective: `∑_m w_m(0) z_m^0 + ∑_{l, h} λ_l(h) Λ_l(h)`. -/
def fluidDualObj [Fintype M] [Fintype L] (net : FluidNetworkData M L T)
    (d : FluidDualVars M L T) : ℝ :=
  (∑ m : M, d.pot m 0 * net.initMass m) +
    ∑ l : L, ∑ h : Fin T, d.loadDual l h * net.arrivalRate l h

theorem fluidDualObj_def [Fintype M] [Fintype L] (net : FluidNetworkData M L T)
    (d : FluidDualVars M L T) :
    fluidDualObj net d =
      (∑ m : M, d.pot m 0 * net.initMass m) +
        ∑ l : L, ∑ h : Fin T, d.loadDual l h * net.arrivalRate l h := by
  exact rfl

/-- Complementary slackness between hourly fluid primal `u` and dual `d`:
(1) arrival capacity slack `λ_l(h) (Λ_l(h) - u_l(h)) = 0`,
(2) dispatch-arc (D1) slack
    `u_l(h) (w_{o_l}(h) - (r̄_l(h) - λ_l(h) + w_{δ_l}^{ext}(h + τ_l))) = 0`,
(3) waiting-arc (D2) slack `z_m(h + 1) (w_m(h) - w_m(h + 1)) = 0`,
(4) terminal slack `z_m(T) (w_m(T) - ω V(m)) = 0`. -/
def SatisfiesFluidCompSlack [DecidableEq M] [Fintype L] (net : FluidNetworkData M L T)
    (u : L → Fin T → ℝ) (d : FluidDualVars M L T) : Prop :=
  (∀ l : L, ∀ h : Fin T, d.loadDual l h * (net.arrivalRate l h - u l h) = 0) ∧
    (∀ l : L, ∀ h : Fin T,
      u l h * (d.pot (net.origin l) h.val -
        (net.meanReward l h - d.loadDual l h +
          fluidPotExt net d (net.dest l) (h.val + net.occTime l))) = 0) ∧
    (∀ m : M, ∀ h : Fin T,
      fluidIdleMass net u m (h.val + 1) * (d.pot m h.val - d.pot m (h.val + 1)) = 0) ∧
    (∀ m : M, fluidIdleMass net u m T * (d.pot m T - net.omega * net.termVal m) = 0)

theorem satisfiesFluidCompSlack_def [DecidableEq M] [Fintype L] (net : FluidNetworkData M L T)
    (u : L → Fin T → ℝ) (d : FluidDualVars M L T) :
    SatisfiesFluidCompSlack net u d ↔
      (∀ l : L, ∀ h : Fin T, d.loadDual l h * (net.arrivalRate l h - u l h) = 0) ∧
        (∀ l : L, ∀ h : Fin T,
          u l h * (d.pot (net.origin l) h.val -
            (net.meanReward l h - d.loadDual l h +
              fluidPotExt net d (net.dest l) (h.val + net.occTime l))) = 0) ∧
        (∀ m : M, ∀ h : Fin T,
          fluidIdleMass net u m (h.val + 1) * (d.pot m h.val - d.pot m (h.val + 1)) = 0) ∧
        (∀ m : M, fluidIdleMass net u m T * (d.pot m T - net.omega * net.termVal m) = 0) := by
  exact Iff.rfl

/-- Discrete summation-by-parts identity for the waiting-arc and terminal potential terms. -/
private lemma sum_waiting_telescoping (z w : ℕ → ℝ) (v : ℝ) (n : ℕ) :
    (∑ h : Fin n, z (h.val + 1) * (w h.val - w (h.val + 1))) + z n * (w n - v) =
      z 0 * w 0 + (∑ h : Fin n, w h.val * (z (h.val + 1) - z h.val)) - z n * v := by
  induction n with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      ring
  | succ k ih =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      linarith

/-- Exact primal-dual slack identity for the continuous-aligned hourly fluid LP. -/
theorem fluidDualObj_sub_fluidObj_eq [Fintype M] [DecidableEq M] [Fintype L]
    (net : FluidNetworkData M L T) (u : L → Fin T → ℝ) (d : FluidDualVars M L T) :
    fluidDualObj net d - fluidObj net u =
      (∑ l : L, ∑ h : Fin T, d.loadDual l h * (net.arrivalRate l h - u l h)) +
      (∑ l : L, ∑ h : Fin T,
        u l h * (d.pot (net.origin l) h.val -
          (net.meanReward l h - d.loadDual l h +
            fluidPotExt net d (net.dest l) (h.val + net.occTime l)))) +
      (∑ m : M, ∑ h : Fin T,
        fluidIdleMass net u m (h.val + 1) * (d.pot m h.val - d.pot m (h.val + 1))) +
      (∑ m : M, fluidIdleMass net u m T * (d.pot m T - net.omega * net.termVal m)) := by
  have hwait :
      (∑ m : M, ∑ h : Fin T,
          fluidIdleMass net u m (h.val + 1) * (d.pot m h.val - d.pot m (h.val + 1))) +
        (∑ m : M, fluidIdleMass net u m T * (d.pot m T - net.omega * net.termVal m)) =
      (∑ m : M, d.pot m 0 * net.initMass m) +
        (∑ m : M, ∑ h : Fin T, d.pot m h.val *
          (fluidIdleMass net u m (h.val + 1) - fluidIdleMass net u m h.val)) -
        net.omega * ∑ m : M, net.termVal m * fluidIdleMass net u m T := by
    rw [← Finset.sum_add_distrib]
    have htele :
        (∑ m : M,
            ((∑ h : Fin T,
                fluidIdleMass net u m (h.val + 1) * (d.pot m h.val - d.pot m (h.val + 1))) +
              fluidIdleMass net u m T * (d.pot m T - net.omega * net.termVal m))) =
          ∑ m : M,
            (fluidIdleMass net u m 0 * d.pot m 0 +
              (∑ h : Fin T, d.pot m h.val *
                (fluidIdleMass net u m (h.val + 1) - fluidIdleMass net u m h.val)) -
              fluidIdleMass net u m T * (net.omega * net.termVal m)) :=
      Finset.sum_congr rfl fun m _ ↦
        sum_waiting_telescoping (fluidIdleMass net u m) (d.pot m) (net.omega * net.termVal m) T
    rw [htele, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    have h1 : (∑ m : M, fluidIdleMass net u m 0 * d.pot m 0) =
        ∑ m : M, d.pot m 0 * net.initMass m :=
      Finset.sum_congr rfl fun m _ ↦ by rw [fluidIdleMass_zero]; ring
    have h2 : (∑ m : M, fluidIdleMass net u m T * (net.omega * net.termVal m)) =
        ∑ m : M, net.omega * (net.termVal m * fluidIdleMass net u m T) :=
      Finset.sum_congr rfl fun m _ ↦ by ring
    rw [h1, h2]
  have hflow_diff :
      (∑ m : M, ∑ h : Fin T, d.pot m h.val *
          (fluidIdleMass net u m (h.val + 1) - fluidIdleMass net u m h.val)) =
        (∑ l : L, ∑ j : Fin T,
          if j.val + net.occTime l < T then
            u l j * d.pot (net.dest l) (j.val + net.occTime l)
          else 0) -
        (∑ l : L, ∑ h : Fin T, u l h * d.pot (net.origin l) h.val) := by
    have hstep :
        (∑ m : M, ∑ h : Fin T, d.pot m h.val *
            (fluidIdleMass net u m (h.val + 1) - fluidIdleMass net u m h.val)) =
          (∑ m : M, ∑ h : Fin T, d.pot m h.val *
            ∑ l : L, if net.dest l = m then
              ∑ j : Fin T, if j.val + net.occTime l = h.val then u l j else 0 else 0) -
          (∑ m : M, ∑ h : Fin T, d.pot m h.val *
            ∑ l : L, if net.origin l = m then u l h else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [fluidIdleMass_succ]
      ring
    have hin :
        (∑ m : M, ∑ h : Fin T, d.pot m h.val *
            ∑ l : L, if net.dest l = m then
              ∑ j : Fin T, if j.val + net.occTime l = h.val then u l j else 0 else 0) =
          ∑ l : L, ∑ j : Fin T,
            if j.val + net.occTime l < T then
              u l j * d.pot (net.dest l) (j.val + net.occTime l)
            else 0 := by
      trans (∑ m : M, ∑ l : L, ∑ h : Fin T,
          if net.dest l = m then
            ∑ j : Fin T, if j.val + net.occTime l = h.val then d.pot m h.val * u l j else 0
          else 0)
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        split_ifs
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
        · ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hcollapse :
            (∑ m : M, ∑ h : Fin T,
                if net.dest l = m then
                  ∑ j : Fin T,
                    if j.val + net.occTime l = h.val then d.pot m h.val * u l j else 0
                else 0) =
              ∑ h : Fin T,
                ∑ j : Fin T,
                  if j.val + net.occTime l = h.val then d.pot (net.dest l) h.val * u l j
                  else 0 := by
          rw [Finset.sum_eq_single (net.dest l)]
          · simp
          · intro m _ hm; exact Finset.sum_eq_zero fun h _ ↦ by simp [Ne.symm hm]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
        rw [hcollapse, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hlt : j.val + net.occTime l < T
        · let h₀ : Fin T := ⟨j.val + net.occTime l, hlt⟩
          simp only [hlt, ite_true]
          rw [Finset.sum_eq_single h₀]
          · simp [h₀, mul_comm]
          · intro h _ hh
            have hne : j.val + net.occTime l ≠ h.val := fun heq ↦
              hh (Fin.ext heq.symm)
            simp [hne]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
        · simp only [hlt, ite_false]
          refine Finset.sum_eq_zero fun h _ ↦ ?_
          have hne : j.val + net.occTime l ≠ h.val := by omega
          simp [hne]
    have hout :
        (∑ m : M, ∑ h : Fin T, d.pot m h.val *
            ∑ l : L, if net.origin l = m then u l h else 0) =
          ∑ l : L, ∑ h : Fin T, u l h * d.pot (net.origin l) h.val := by
      trans (∑ m : M, ∑ l : L, ∑ h : Fin T,
          if net.origin l = m then u l h * d.pot m h.val else 0)
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        split_ifs <;> ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_eq_single (net.origin l)]
        · simp
        · intro m _ hm; exact Finset.sum_eq_zero fun h _ ↦ by simp [Ne.symm hm]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    rw [hstep, hin, hout]
  have hpipe :
      net.omega * (∑ m : M, net.termVal m * fluidPipelineMass net u m) =
        ∑ l : L, ∑ j : Fin T,
          if T ≤ j.val + net.occTime l then
            u l j * (net.omega * net.termVal (net.dest l))
          else 0 := by
    rw [Finset.mul_sum]
    trans (∑ m : M, ∑ l : L,
        if net.dest l = m then
          ∑ j : Fin T, if T ≤ j.val + net.occTime l then
            u l j * (net.omega * net.termVal m) else 0
        else 0)
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [fluidPipelineMass_def, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs
      · rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      · ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_eq_single (net.dest l)]
      · simp
      · intro m _ hm; simp [Ne.symm hm]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hext :
      (∑ l : L, ∑ j : Fin T,
          if j.val + net.occTime l < T then
            u l j * d.pot (net.dest l) (j.val + net.occTime l)
          else 0) +
        (∑ l : L, ∑ j : Fin T,
          if T ≤ j.val + net.occTime l then
            u l j * (net.omega * net.termVal (net.dest l))
          else 0) =
        ∑ l : L, ∑ j : Fin T, u l j * fluidPotExt net d (net.dest l) (j.val + net.occTime l) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fluidPotExt_def]
    by_cases hlt : j.val + net.occTime l < T
    · simp [hlt, Nat.not_le.mpr hlt]
    · simp [hlt, Nat.le_of_not_lt hlt]
  have hdisp :
      (∑ l : L, ∑ h : Fin T, d.loadDual l h * (net.arrivalRate l h - u l h)) +
        (∑ l : L, ∑ h : Fin T,
          u l h * (d.pot (net.origin l) h.val -
            (net.meanReward l h - d.loadDual l h +
              fluidPotExt net d (net.dest l) (h.val + net.occTime l)))) =
        (∑ l : L, ∑ h : Fin T, d.loadDual l h * net.arrivalRate l h) -
          (∑ l : L, ∑ h : Fin T, net.meanReward l h * u l h) +
          (∑ l : L, ∑ h : Fin T, u l h * d.pot (net.origin l) h.val) -
          (∑ l : L, ∑ h : Fin T,
            u l h * fluidPotExt net d (net.dest l) (h.val + net.occTime l)) := by
    rw [← Finset.sum_add_distrib]
    have hcomb :
        (∑ l : L,
            ((∑ h : Fin T, d.loadDual l h * (net.arrivalRate l h - u l h)) +
              (∑ h : Fin T, u l h * (d.pot (net.origin l) h.val -
                (net.meanReward l h - d.loadDual l h +
                  fluidPotExt net d (net.dest l) (h.val + net.occTime l)))))) =
          ∑ l : L,
            ((∑ h : Fin T, d.loadDual l h * net.arrivalRate l h) -
              (∑ h : Fin T, net.meanReward l h * u l h) +
              (∑ h : Fin T, u l h * d.pot (net.origin l) h.val) -
              (∑ h : Fin T,
                u l h * fluidPotExt net d (net.dest l) (h.val + net.occTime l))) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun h _ ↦ by ring
    rw [hcomb, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hterm_split :
      net.omega * ∑ m : M, net.termVal m * fluidTerminalMass net u m =
        net.omega * (∑ m : M, net.termVal m * fluidIdleMass net u m T) +
          net.omega * (∑ m : M, net.termVal m * fluidPipelineMass net u m) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ by rw [fluidTerminalMass_def]; ring
  rw [fluidDualObj_def, fluidObj_def, hterm_split]
  linarith

/-- Weak duality for the hourly fluid LP: every primal-feasible `u` and dual-feasible `d` satisfy
`fluidObj net u ≤ fluidDualObj net d`. -/
theorem fluidObj_le_fluidDualObj [Fintype M] [DecidableEq M] [Fintype L]
    {net : FluidNetworkData M L T} {u : L → Fin T → ℝ}
    {d : FluidDualVars M L T} (hu : IsFluidPrimalFeasible net u)
    (hd : IsFluidDualFeasible net d) :
    fluidObj net u ≤ fluidDualObj net d := by
  have hdiff : 0 ≤ fluidDualObj net d - fluidObj net u := by
    rw [fluidDualObj_sub_fluidObj_eq]
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
    · exact Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun h _ ↦
        mul_nonneg (hd.1 l h) (sub_nonneg.mpr (hu.1 l h).2)
    · exact Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun h _ ↦
        mul_nonneg (hu.1 l h).1 (sub_nonneg.mpr (hd.2.1 l h))
    · exact Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun h _ ↦
        mul_nonneg (hu.2 m (h.val + 1) h.isLt) (sub_nonneg.mpr (hd.2.2.1 m h))
    · exact Finset.sum_nonneg fun m _ ↦
        mul_nonneg (hu.2 m T le_rfl) (sub_nonneg.mpr (hd.2.2.2 m))
  linarith

/-- Complementary slackness characterization of primal-dual optimality for the hourly fluid LP:
for primal-feasible `u` and dual-feasible `d`, `fluidObj net u = fluidDualObj net d` if and only
if `SatisfiesFluidCompSlack net u d`. -/
theorem fluidObj_eq_fluidDualObj_iff_compSlack [Fintype M] [DecidableEq M] [Fintype L]
    {net : FluidNetworkData M L T} {u : L → Fin T → ℝ}
    {d : FluidDualVars M L T} (hu : IsFluidPrimalFeasible net u)
    (hd : IsFluidDualFeasible net d) :
    fluidObj net u = fluidDualObj net d ↔ SatisfiesFluidCompSlack net u d := by
  have h1 : ∀ l : L, ∀ h : Fin T, 0 ≤ d.loadDual l h * (net.arrivalRate l h - u l h) :=
    fun l h ↦ mul_nonneg (hd.1 l h) (sub_nonneg.mpr (hu.1 l h).2)
  have h2 : ∀ l : L, ∀ h : Fin T,
      0 ≤ u l h * (d.pot (net.origin l) h.val -
        (net.meanReward l h - d.loadDual l h +
          fluidPotExt net d (net.dest l) (h.val + net.occTime l))) :=
    fun l h ↦ mul_nonneg (hu.1 l h).1 (sub_nonneg.mpr (hd.2.1 l h))
  have h3 : ∀ m : M, ∀ h : Fin T,
      0 ≤ fluidIdleMass net u m (h.val + 1) * (d.pot m h.val - d.pot m (h.val + 1)) :=
    fun m h ↦ mul_nonneg (hu.2 m (h.val + 1) h.isLt) (sub_nonneg.mpr (hd.2.2.1 m h))
  have h4 : ∀ m : M, 0 ≤ fluidIdleMass net u m T * (d.pot m T - net.omega * net.termVal m) :=
    fun m ↦ mul_nonneg (hu.2 m T le_rfl) (sub_nonneg.mpr (hd.2.2.2 m))
  constructor
  · intro heq
    have hzero : fluidDualObj net d - fluidObj net u = 0 := by linarith
    rw [fluidDualObj_sub_fluidObj_eq] at hzero
    have hs1 : 0 ≤ ∑ l : L, ∑ h : Fin T, d.loadDual l h * (net.arrivalRate l h - u l h) :=
      Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun h _ ↦ h1 l h
    have hs2 : 0 ≤ ∑ l : L, ∑ h : Fin T,
        u l h * (d.pot (net.origin l) h.val -
          (net.meanReward l h - d.loadDual l h +
            fluidPotExt net d (net.dest l) (h.val + net.occTime l))) :=
      Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun h _ ↦ h2 l h
    have hs3 : 0 ≤ ∑ m : M, ∑ h : Fin T,
        fluidIdleMass net u m (h.val + 1) * (d.pot m h.val - d.pot m (h.val + 1)) :=
      Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun h _ ↦ h3 m h
    have hs4 : 0 ≤ ∑ m : M,
        fluidIdleMass net u m T * (d.pot m T - net.omega * net.termVal m) :=
      Finset.sum_nonneg fun m _ ↦ h4 m
    have hz1 : (∑ l : L, ∑ h : Fin T, d.loadDual l h * (net.arrivalRate l h - u l h)) = 0 := by
      linarith
    have hz2 : (∑ l : L, ∑ h : Fin T,
        u l h * (d.pot (net.origin l) h.val -
          (net.meanReward l h - d.loadDual l h +
            fluidPotExt net d (net.dest l) (h.val + net.occTime l)))) = 0 := by
      linarith
    have hz3 : (∑ m : M, ∑ h : Fin T,
        fluidIdleMass net u m (h.val + 1) * (d.pot m h.val - d.pot m (h.val + 1))) = 0 := by
      linarith
    have hz4 : (∑ m : M,
        fluidIdleMass net u m T * (d.pot m T - net.omega * net.termVal m)) = 0 := by
      linarith
    refine ⟨fun l h ↦ ?_, fun l h ↦ ?_, fun m h ↦ ?_, fun m ↦ ?_⟩
    · have hl := (Finset.sum_eq_zero_iff_of_nonneg fun l' _ ↦
        Finset.sum_nonneg fun h' _ ↦ h1 l' h').1 hz1 l (Finset.mem_univ l)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun h' _ ↦ h1 l h').1 hl h (Finset.mem_univ h)
    · have hl := (Finset.sum_eq_zero_iff_of_nonneg fun l' _ ↦
        Finset.sum_nonneg fun h' _ ↦ h2 l' h').1 hz2 l (Finset.mem_univ l)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun h' _ ↦ h2 l h').1 hl h (Finset.mem_univ h)
    · have hm := (Finset.sum_eq_zero_iff_of_nonneg fun m' _ ↦
        Finset.sum_nonneg fun h' _ ↦ h3 m' h').1 hz3 m (Finset.mem_univ m)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun h' _ ↦ h3 m h').1 hm h (Finset.mem_univ h)
    · exact (Finset.sum_eq_zero_iff_of_nonneg fun m' _ ↦ h4 m').1 hz4 m (Finset.mem_univ m)
  · intro hcs
    have hzero : fluidDualObj net d - fluidObj net u = 0 := by
      rw [fluidDualObj_sub_fluidObj_eq]
      rw [Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun h _ ↦ hcs.1 l h,
        Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun h _ ↦ hcs.2.1 l h,
        Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun h _ ↦ hcs.2.2.1 m h,
        Finset.sum_eq_zero fun m _ ↦ hcs.2.2.2 m]
      ring
    linarith

/-- Strong optimality of `(u, d)` from complementary slackness: `u` maximizes `fluidObj` over all
primal-feasible flows and `d` minimizes `fluidDualObj` over all dual-feasible variables. -/
theorem fluidObj_eq_fluidDualObj_of_compSlack [Fintype M] [DecidableEq M] [Fintype L]
    {net : FluidNetworkData M L T} {u : L → Fin T → ℝ}
    {d : FluidDualVars M L T} (hu : IsFluidPrimalFeasible net u)
    (hd : IsFluidDualFeasible net d) (hcs : SatisfiesFluidCompSlack net u d) :
    fluidObj net u = fluidDualObj net d ∧
      (∀ u', IsFluidPrimalFeasible net u' → fluidObj net u' ≤ fluidObj net u) ∧
      (∀ d', IsFluidDualFeasible net d' → fluidDualObj net d ≤ fluidDualObj net d') := by
  have heq := (fluidObj_eq_fluidDualObj_iff_compSlack hu hd).2 hcs
  exact ⟨heq,
    fun _ hu' ↦ heq ▸ fluidObj_le_fluidDualObj hu' hd,
    fun _ hd' ↦ heq ▸ fluidObj_le_fluidDualObj hu hd'⟩

/-! ### Assumption 1 (A1) and Lemma 2: Subcritical pinning -/

/-- Assumption 1 (A1) — Subcriticality: there exists `zMin > 0` such that the fluid primal flow
`u` maintains strictly positive idle mass `z_m(t) ≥ zMin` for all markets `m` and all times
`t ≤ T` (hence for all real `t ∈ [0, T]` by `fluidIdleMassCont_ge_of_discrete`). -/
def IsSubcriticalFluid [DecidableEq M] [Fintype L] (net : FluidNetworkData M L T)
    (u : L → Fin T → ℝ) (zMin : ℝ) : Prop :=
  0 < zMin ∧ ∀ m : M, ∀ t : ℕ, t ≤ T → zMin ≤ fluidIdleMass net u m t

theorem isSubcriticalFluid_def [DecidableEq M] [Fintype L] (net : FluidNetworkData M L T)
    (u : L → Fin T → ℝ) (zMin : ℝ) :
    IsSubcriticalFluid net u zMin ↔
      0 < zMin ∧ ∀ m : M, ∀ t : ℕ, t ≤ T → zMin ≤ fluidIdleMass net u m t := by
  exact Iff.rfl

/-- Fluid acceptance threshold `θ_{l h} = w_{o_l}(h) - w_{δ_l}^{ext}(h + τ_l)` on cell `(l, h)`. -/
def fluidThreshold (net : FluidNetworkData M L T) (d : FluidDualVars M L T)
    (l : L) (h : Fin T) : ℝ :=
  d.pot (net.origin l) h.val - fluidPotExt net d (net.dest l) (h.val + net.occTime l)

theorem fluidThreshold_def (net : FluidNetworkData M L T) (d : FluidDualVars M L T)
    (l : L) (h : Fin T) :
    fluidThreshold net d l h =
      d.pot (net.origin l) h.val - fluidPotExt net d (net.dest l) (h.val + net.occTime l) := by
  exact rfl

/-- Pinned spatial threshold `ω (V(o_l) - V(δ_l))` induced by flat potentials `w_m ≡ ω V(m)`. -/
def pinnedThreshold (net : FluidNetworkData M L T) (l : L) : ℝ :=
  net.omega * (net.termVal (net.origin l) - net.termVal (net.dest l))

theorem pinnedThreshold_def (net : FluidNetworkData M L T) (l : L) :
    pinnedThreshold net l =
      net.omega * (net.termVal (net.origin l) - net.termVal (net.dest l)) := by
  exact rfl

/-- Fluid-optimal acceptance score from (D1):
`r̄_l(h) - λ_l(h) + w_{δ_l}^{ext}(h + τ_l) - w_{o_l}(h)`. -/
def fluidOptScore (net : FluidNetworkData M L T) (d : FluidDualVars M L T)
    (l : L) (h : Fin T) : ℝ :=
  net.meanReward l h - d.loadDual l h +
    fluidPotExt net d (net.dest l) (h.val + net.occTime l) -
    d.pot (net.origin l) h.val

/-- Same-time spatial-gradient score in the fluid LP:
`r̄_l(h) - λ_l(h) + (w_{δ_l}^{ext}(h + τ_l) - w_{o_l}^{ext}(h + τ_l))`. -/
def fluidGradientScore (net : FluidNetworkData M L T) (d : FluidDualVars M L T)
    (l : L) (h : Fin T) : ℝ :=
  net.meanReward l h - d.loadDual l h +
    (fluidPotExt net d (net.dest l) (h.val + net.occTime l) -
      fluidPotExt net d (net.origin l) (h.val + net.occTime l))

/-- Lemma 2(i), Steps 1–2: under subcriticality (A1) and complementary
slackness, (D2) holds with equality everywhere and pins the node potentials globally to
`w_m(t) = ω V(m)` for all `m` and all `t ≤ T`. -/
theorem pot_eq_omega_mul_termVal_of_subcritical [DecidableEq M] [Fintype L]
    {net : FluidNetworkData M L T} {u : L → Fin T → ℝ}
    {d : FluidDualVars M L T} {zMin : ℝ}
    (hsub : IsSubcriticalFluid net u zMin) (hcs : SatisfiesFluidCompSlack net u d)
    (m : M) {t : ℕ} (ht : t ≤ T) :
    d.pot m t = net.omega * net.termVal m := by
  have hT : d.pot m T = net.omega * net.termVal m := by
    have hzT : 0 < fluidIdleMass net u m T := lt_of_lt_of_le hsub.1 (hsub.2 m T le_rfl)
    have hcsT := hcs.2.2.2 m
    rcases mul_eq_zero.mp hcsT with h0 | heq
    · linarith
    · linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht
  induction k generalizing t with
  | zero =>
      have : t = T := by omega
      subst this; exact hT
  | succ k ih =>
      have hlt : t < T := by omega
      have hsucc_le : t + 1 ≤ T := hlt
      have hnext : d.pot m (t + 1) = net.omega * net.termVal m :=
        ih hsucc_le (by omega)
      have hz : 0 < fluidIdleMass net u m (t + 1) :=
        lt_of_lt_of_le hsub.1 (hsub.2 m (t + 1) hsucc_le)
      have hstep := hcs.2.2.1 m ⟨t, hlt⟩
      dsimp only at hstep
      rcases mul_eq_zero.mp hstep with h0 | heq
      · linarith
      · linarith

/-- Under subcriticality (A1) and complementary slackness, the extended potential is identically
`ω V(m)` at all times `s : ℕ`. -/
theorem fluidPotExt_eq_omega_mul_termVal_of_subcritical [DecidableEq M] [Fintype L]
    {net : FluidNetworkData M L T}
    {u : L → Fin T → ℝ} {d : FluidDualVars M L T} {zMin : ℝ}
    (hsub : IsSubcriticalFluid net u zMin) (hcs : SatisfiesFluidCompSlack net u d)
    (m : M) (s : ℕ) :
    fluidPotExt net d m s = net.omega * net.termVal m := by
  rw [fluidPotExt_def]
  split_ifs with hs
  · exact pot_eq_omega_mul_termVal_of_subcritical hsub hcs m (Nat.le_of_lt hs)
  · rfl

/-- Lemma 2(i) threshold identity: under (A1) and complementary slackness, every cell threshold
equals the pinned spatial difference `θ_{l h} = ω (V(o_l) - V(δ_l))`. -/
theorem fluidThreshold_eq_pinnedThreshold_of_subcritical [DecidableEq M] [Fintype L]
    {net : FluidNetworkData M L T}
    {u : L → Fin T → ℝ} {d : FluidDualVars M L T} {zMin : ℝ}
    (hsub : IsSubcriticalFluid net u zMin) (hcs : SatisfiesFluidCompSlack net u d)
    (l : L) (h : Fin T) :
    fluidThreshold net d l h = pinnedThreshold net l := by
  rw [fluidThreshold_def, pinnedThreshold_def,
    pot_eq_omega_mul_termVal_of_subcritical hsub hcs (net.origin l) (Nat.le_of_lt h.isLt),
    fluidPotExt_eq_omega_mul_termVal_of_subcritical hsub hcs (net.dest l)]
  ring

/-- Lemma 2(i), Step 3 (`\label{lem:flat}`, Eq. `\ref{eq:fluidrule}`): under subcriticality (A1)
and complementary slackness, the fluid-optimal acceptance score coincides identically with the
same-time spatial-gradient score. -/
theorem fluidOptScore_eq_fluidGradientScore_of_subcritical [DecidableEq M] [Fintype L]
    {net : FluidNetworkData M L T}
    {u : L → Fin T → ℝ} {d : FluidDualVars M L T} {zMin : ℝ}
    (hsub : IsSubcriticalFluid net u zMin) (hcs : SatisfiesFluidCompSlack net u d)
    (l : L) (h : Fin T) :
    fluidOptScore net d l h = fluidGradientScore net d l h := by
  rw [fluidOptScore, fluidGradientScore,
    pot_eq_omega_mul_termVal_of_subcritical hsub hcs (net.origin l) (Nat.le_of_lt h.isLt),
    fluidPotExt_eq_omega_mul_termVal_of_subcritical hsub hcs (net.origin l)]
  ring

/-- Lemma 2(ii) (local flatness without (A1)): if idle mass `z_m(s + 1)` is strictly positive for
every step `s ∈ [t, t')` (`t ≤ t' ≤ T`), then `w_m(t) = w_m(t')` (so the naive-continuation
penalty `w_m(t) - w_m(t') = 0`). -/
theorem pot_eq_of_local_idle_pos [DecidableEq M] [Fintype L]
    {net : FluidNetworkData M L T} {u : L → Fin T → ℝ}
    {d : FluidDualVars M L T} (hcs : SatisfiesFluidCompSlack net u d) (m : M)
    {t t' : ℕ} (htt' : t ≤ t') (ht'T : t' ≤ T)
    (hpos : ∀ s : ℕ, t ≤ s → s < t' → 0 < fluidIdleMass net u m (s + 1)) :
    d.pot m t = d.pot m t' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le htt'
  clear htt'
  induction k with
  | zero => simp
  | succ k ih =>
      have hlt : t + k < T := by omega
      have h1 : d.pot m t = d.pot m (t + k) :=
        ih (by omega) fun s hs1 hs2 ↦ hpos s hs1 (by omega)
      have hz : 0 < fluidIdleMass net u m (t + k + 1) := hpos (t + k) (by omega) (by omega)
      have hstep := hcs.2.2.1 m ⟨t + k, hlt⟩
      dsimp only at hstep
      rcases mul_eq_zero.mp hstep with h0 | heq
      · linarith
      · rw [← Nat.add_assoc]; linarith

/-- Lemma 2(ii) (binding-capacity correction): for dual-feasible `d` satisfying complementary
slackness, the naive-continuation penalty `w_m(t) - w_m(t')` is nonnegative; whenever it is
strictly positive, capacity strictly binds (`z_m(s + 1) = 0`) at some intermediate step
`s ∈ [t, t')`. -/
theorem exists_binding_capacity_of_naivePenalty_pos [DecidableEq M] [Fintype L]
    {net : FluidNetworkData M L T}
    {u : L → Fin T → ℝ} {d : FluidDualVars M L T}
    (hd : IsFluidDualFeasible net d) (hcs : SatisfiesFluidCompSlack net u d)
    (m : M) {t t' : ℕ} (htt' : t ≤ t') (ht'T : t' ≤ T)
    (hpen : 0 < d.pot m t - d.pot m t') :
    ∃ s : ℕ, t ≤ s ∧ s < t' ∧
      fluidIdleMass net u m (s + 1) = 0 ∧ 0 < d.pot m s - d.pot m (s + 1) := by
  by_contra hno
  push Not at hno
  have hle_eq : ∀ s : ℕ, t ≤ s → s < t' → d.pot m s = d.pot m (s + 1) := by
    intro s hs1 hs2
    have hge : d.pot m (s + 1) ≤ d.pot m s := hd.2.2.1 m ⟨s, by omega⟩
    by_cases hstrict : 0 < d.pot m s - d.pot m (s + 1)
    · have hcs_s := hcs.2.2.1 m ⟨s, by omega⟩
      dsimp only at hcs_s
      have hz0 : fluidIdleMass net u m (s + 1) = 0 := by
        rcases mul_eq_zero.mp hcs_s with h0 | h0
        · exact h0
        · linarith
      exact False.elim (not_lt.mpr (hno s hs1 hs2 hz0) hstrict)
    · linarith
  have heq : d.pot m t = d.pot m t' := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le htt'
    clear htt' hpen hno
    induction k with
    | zero => simp
    | succ k ih =>
        have h1 := ih (by omega) fun s hs1 hs2 ↦ hle_eq s hs1 (by omega)
        have h2 := hle_eq (t + k) (by omega) (by omega)
        rw [← Nat.add_assoc]; linarith
  linarith

/-! ### Assumption 2 (A3'): Threshold separation & served/rejected cells -/

/-- A cell `(l, h)` is fluid-served under primal `u` if its dispatch rate is positive
(`0 < u l h`). -/
def IsFluidServedCell (u : L → Fin T → ℝ) (l : L) (h : Fin T) : Prop :=
  0 < u l h

theorem isFluidServedCell_def (u : L → Fin T → ℝ) (l : L) (h : Fin T) :
    IsFluidServedCell u l h ↔ 0 < u l h := by
  exact Iff.rfl

/-- A cell `(l, h)` is fluid-rejected under primal `u` if its dispatch rate is zero
(`u l h = 0`). -/
def IsFluidRejectedCell (u : L → Fin T → ℝ) (l : L) (h : Fin T) : Prop :=
  u l h = 0

theorem isFluidRejectedCell_def (u : L → Fin T → ℝ) (l : L) (h : Fin T) :
    IsFluidRejectedCell u l h ↔ u l h = 0 := by
  exact Iff.rfl

/-- Assumption 2 (A3') & (A3) nondegeneracy: no cell sits at its threshold.
Every cell is either fluid-served in full (`u_l(h) = Λ_l(h)`) with strictly positive surplus
`r̄_l(h) - θ_{l h} ≥ η`, or fluid-rejected (`u_l(h) = 0`) with strictly negative surplus
`θ_{l h} - r̄_l(h) ≥ η`. -/
def ThresholdSeparation (net : FluidNetworkData M L T) (u : L → Fin T → ℝ)
    (d : FluidDualVars M L T) (eta : ℝ) : Prop :=
  0 < eta ∧
    ∀ l : L, ∀ h : Fin T,
      (u l h = net.arrivalRate l h ∧ eta ≤ net.meanReward l h - fluidThreshold net d l h) ∨
      (u l h = 0 ∧ eta ≤ fluidThreshold net d l h - net.meanReward l h)

theorem thresholdSeparation_def (net : FluidNetworkData M L T) (u : L → Fin T → ℝ)
    (d : FluidDualVars M L T) (eta : ℝ) :
    ThresholdSeparation net u d eta ↔
      0 < eta ∧
        ∀ l : L, ∀ h : Fin T,
          (u l h = net.arrivalRate l h ∧ eta ≤ net.meanReward l h - fluidThreshold net d l h) ∨
          (u l h = 0 ∧ eta ≤ fluidThreshold net d l h - net.meanReward l h) := by
  exact Iff.rfl

/-- Under dual feasibility, complementary slackness, and threshold separation, the fluid load dual
on every served cell (with `Λ_l(h) > 0` or `u_l(h) > 0`) equals `r̄_l(h) - θ_{l h}`, and on every
rejected cell with `Λ_l(h) > 0` equals `0`; in general `λ_l(h) = max 0 (r̄_l(h) - θ_{l h})` whenever
`Λ_l(h) > 0`. -/
theorem loadDual_eq_max_zero_sub_threshold [DecidableEq M] [Fintype L]
    {net : FluidNetworkData M L T} {u : L → Fin T → ℝ}
    {d : FluidDualVars M L T} {eta : ℝ}
    (hd : IsFluidDualFeasible net d) (hcs : SatisfiesFluidCompSlack net u d)
    (hsep : ThresholdSeparation net u d eta) {l : L} {h : Fin T}
    (hpos : 0 < net.arrivalRate l h) :
    d.loadDual l h = max 0 (net.meanReward l h - fluidThreshold net d l h) := by
  have hd1 : net.meanReward l h - fluidThreshold net d l h ≤ d.loadDual l h := by
    rw [fluidThreshold_def]; linarith [hd.2.1 l h]
  rcases hsep.2 l h with ⟨hu_eq, hsurp⟩ | ⟨hu_zero, hneg⟩
  · have hu_pos : 0 < u l h := by rw [hu_eq]; exact hpos
    have hcs_disp := hcs.2.1 l h
    rcases mul_eq_zero.mp hcs_disp with h0 | heq
    · linarith
    · have hlam : d.loadDual l h = net.meanReward l h - fluidThreshold net d l h := by
        rw [fluidThreshold_def]; linarith
      rw [hlam, max_eq_right (by linarith [hsep.1])]
  · have hcs_cap := hcs.1 l h
    rw [hu_zero, sub_zero] at hcs_cap
    rcases mul_eq_zero.mp hcs_cap with h0 | h0
    · rw [h0, max_eq_left (by linarith [hsep.1])]
    · linarith

/-- Soft-margin decision agreement on served cells (Appendix A.1, Eq. (12)): if `r`, `λ̂`, and `g`
are within `δ` of their fluid values `r̄`, `r̄ - θ`, and `-θ`, and `3 δ ≤ ε`, then
`r - λ̂ + g ≥ -ε`. -/
theorem soft_margin_accepts_served_of_err_le {r rbar theta lamHat g delta eps : ℝ}
    (hr : |r - rbar| ≤ delta) (hlam : |lamHat - (rbar - theta)| ≤ delta)
    (hg : |g + theta| ≤ delta) (hmarg : 3 * delta ≤ eps) :
    -eps ≤ r - lamHat + g := by
  rw [abs_le] at hr hlam hg
  linarith

/-- Soft-margin decision agreement on rejected cells (Appendix A.1, Eq. (12)): if `θ - r̄ ≥ η`,
`λ̂ ≥ 0`, `r ≤ r̄ + δ`, `g ≤ -θ + δ`, and `2 δ + ε < η`, then `r - λ̂ + g < -ε`. -/
theorem soft_margin_rejects_rejected_of_err_le {r rbar theta lamHat g delta eps eta : ℝ}
    (hsep : eta ≤ theta - rbar) (hlam : 0 ≤ lamHat)
    (hr : |r - rbar| ≤ delta) (hg : |g + theta| ≤ delta)
    (hmarg : 2 * delta + eps < eta) :
    r - lamHat + g < -eps := by
  rw [abs_le] at hr hg
  linarith

/-! ### Concrete non-vacuous subcritical fluid network witness -/

/-- A concrete 2-market, 2-lane, 2-hour subcritical fluid network satisfying Assumptions 1–2:
- Lane 0 (`0 → 1`, `τ = 1`, `Λ = 1/4`, `r̄ = 5`): fluid-served in both hours (`r̄ - θ = 2 > 0`).
- Lane 1 (`1 → 0`, `τ = 1`, `Λ = 1/4`, `r̄ = -6`): fluid-rejected in both hours (`θ - r̄ = 3 > 0`).
- Initial mass `z^0 = (3/4, 1/4)`, terminal value `V = (4, 1)`, `ω = 1`.
- Optimal fluid value `V_f = 17/4 > 0` (`5 * 1/4 + 5 * 1/4 = 5/2` dispatch reward plus
  `4 * (1/4) + 1 * (3/4) = 7/4` terminal value), with idle mass `z_0(t) ∈ {3/4, 1/2, 1/4}` and
  `z_1(t) ∈ {1/4, 1/2, 3/4}`, all `≥ zMin = 1/4 > 0`. -/
def subcriticalWitnessNet : FluidNetworkData (Fin 2) (Fin 2) 2 where
  origin := fun l ↦ l
  dest := fun l ↦ 1 - l
  occTime := fun _ ↦ 1
  arrivalRate := fun _ _ ↦ 1 / 4
  meanReward := fun l _ ↦ if l = 0 then 5 else -6
  initMass := fun m ↦ if m = 0 then 3 / 4 else 1 / 4
  termVal := fun m ↦ if m = 0 then 4 else 1
  omega := 1

/-- Optimal primal flow for `subcriticalWitnessNet`: serve lane 0 in full, reject lane 1. -/
def subcriticalWitnessPrimal : Fin 2 → Fin 2 → ℝ :=
  fun l _ ↦ if l = 0 then 1 / 4 else 0

/-- Optimal dual solution for `subcriticalWitnessNet`: pinned potentials `w_m ≡ V(m)` and
rents `λ_0 = 2`, `λ_1 = 0`. -/
def subcriticalWitnessDual : FluidDualVars (Fin 2) (Fin 2) 2 where
  loadDual := fun l _ ↦ if l = 0 then 2 else 0
  pot := fun m _ ↦ if m = 0 then 4 else 1

/-- `subcriticalWitnessNet` is a valid fluid network. -/
theorem isValidFluidNetwork_subcriticalWitnessNet :
    IsValidFluidNetwork subcriticalWitnessNet := by
  refine ⟨by norm_num, fun _ ↦ by norm_num [subcriticalWitnessNet],
    fun _ _ ↦ by norm_num [subcriticalWitnessNet], fun m ↦ ?_, ?_⟩
  · fin_cases m <;> norm_num [subcriticalWitnessNet]
  · rw [Fin.sum_univ_two]; norm_num [subcriticalWitnessNet]

/-- Exact idle mass values on `subcriticalWitnessNet` under `subcriticalWitnessPrimal`:
always at least `1 / 4`. -/
theorem subcriticalWitness_idle_ge (m : Fin 2) {t : ℕ} (ht : t ≤ 2) :
    (1 / 4 : ℝ) ≤ fluidIdleMass subcriticalWitnessNet subcriticalWitnessPrimal m t := by
  fin_cases m <;>
    (rcases t with _ | _ | _ | t <;> try omega) <;>
    simp [fluidIdleMass, subcriticalWitnessNet, subcriticalWitnessPrimal, Fin.sum_univ_two] <;>
    norm_num

/-- `subcriticalWitnessPrimal` is primal feasible and subcritical with `zMin = 1 / 4 > 0`. -/
theorem isSubcriticalFluid_subcriticalWitness :
    IsFluidPrimalFeasible subcriticalWitnessNet subcriticalWitnessPrimal ∧
      IsSubcriticalFluid subcriticalWitnessNet subcriticalWitnessPrimal (1 / 4) := by
  refine ⟨⟨fun l h ↦ ?_, fun m t ht ↦ le_trans (by norm_num) (subcriticalWitness_idle_ge m ht)⟩,
    ⟨by norm_num, fun m t ht ↦ subcriticalWitness_idle_ge m ht⟩⟩
  fin_cases l <;> norm_num [subcriticalWitnessNet, subcriticalWitnessPrimal]

/-- `subcriticalWitnessDual` is dual feasible, satisfies complementary slackness with
`subcriticalWitnessPrimal`, satisfies `ThresholdSeparation` with `η = 2`, and attains strictly
positive optimal value `V_f = 17 / 4`. -/
theorem subcriticalWitness_optimal_and_separated :
    IsFluidDualFeasible subcriticalWitnessNet subcriticalWitnessDual ∧
      SatisfiesFluidCompSlack subcriticalWitnessNet subcriticalWitnessPrimal
        subcriticalWitnessDual ∧
      ThresholdSeparation subcriticalWitnessNet subcriticalWitnessPrimal
        subcriticalWitnessDual 2 ∧
      fluidObj subcriticalWitnessNet subcriticalWitnessPrimal = 17 / 4 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨by norm_num, ?_⟩, ?_⟩
  · intro l h; fin_cases l <;> norm_num [subcriticalWitnessDual]
  · intro l h; fin_cases l <;> fin_cases h <;>
      simp [subcriticalWitnessNet, subcriticalWitnessDual, fluidPotExt] <;> norm_num
  · intro m h; fin_cases m <;> norm_num [subcriticalWitnessDual]
  · intro m; fin_cases m <;> norm_num [subcriticalWitnessNet, subcriticalWitnessDual]
  · intro l h; fin_cases l <;>
      norm_num [subcriticalWitnessNet, subcriticalWitnessPrimal, subcriticalWitnessDual]
  · intro l h; fin_cases l <;> fin_cases h <;>
      simp [subcriticalWitnessNet, subcriticalWitnessPrimal, subcriticalWitnessDual,
        fluidPotExt] <;> norm_num
  · intro m h; fin_cases m <;> simp [subcriticalWitnessDual]
  · intro m; fin_cases m <;> simp [subcriticalWitnessNet, subcriticalWitnessDual]
  · intro l h; fin_cases l <;> fin_cases h
    · left; refine ⟨by norm_num [subcriticalWitnessNet, subcriticalWitnessPrimal], ?_⟩
      simp [fluidThreshold, fluidPotExt, subcriticalWitnessNet, subcriticalWitnessDual]; norm_num
    · left; refine ⟨by norm_num [subcriticalWitnessNet, subcriticalWitnessPrimal], ?_⟩
      simp [fluidThreshold, fluidPotExt, subcriticalWitnessNet, subcriticalWitnessDual]; norm_num
    · right; refine ⟨by norm_num [subcriticalWitnessPrimal], ?_⟩
      simp [fluidThreshold, fluidPotExt, subcriticalWitnessNet, subcriticalWitnessDual]; norm_num
    · right; refine ⟨by norm_num [subcriticalWitnessPrimal], ?_⟩
      simp [fluidThreshold, fluidPotExt, subcriticalWitnessNet, subcriticalWitnessDual]; norm_num
  · simp [fluidObj, fluidTerminalMass_eq_init_add_netFlow, subcriticalWitnessNet,
      subcriticalWitnessPrimal, Fin.sum_univ_two]
    norm_num

end FluidModel

end Papers.arxiv_2607_16891

end
