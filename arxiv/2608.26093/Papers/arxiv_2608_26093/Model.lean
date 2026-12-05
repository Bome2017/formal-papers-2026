module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Khan, Akram Bin Sediq, Sara Azadegi
   Naeini, Raviraj S. Adve, "Agentic Autoresearch for Cell-Edge Power Control: Radically
   Redefining the Researcher's Role", arXiv:2608.26093 (v1), https://arxiv.org/abs/2608.26093.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Fintype.OrderStatistic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Cell Downlink SINR Model and Sum-Least-$q$th-Percentile Utility

Formalizes the downlink multi-cell power control model and the Sum-Least-$q$th-Percentile (SLqP)
rate maximization objective from Section II of
Khan, Bin Sediq, Azadegi Naeini, and Adve (`arXiv:2608.26093v1`).

## Main declarations

- `DownlinkNetwork`: multi-cell downlink channel gains `|h_{k,b,b'}|^2`, receiver noise `σ^2 > 0`,
  and peak per-user power budget `P_max > 0` across `B` cells with `K` users each.
- `IsFeasiblePower`, `IsPosPower`, `peakPower`: feasibility (`0 ≤ p_{k,b} ≤ P_max`), strict
  positivity (`0 < p_{k,b}`), and maximum user power `max_{k,b} p_{k,b}`.
- `cellPower`, `interferencePlusNoise`, `sinr`, `userRate`: per-cell total transmit power
  `P_{b'}(p)`, interference-plus-noise power `ℬ_{k,b}(p)`, SINR `γ_{k,b}(p)` (`\eqref{eq:sinr}`),
  and spectral efficiency rate `r_{k,b}(p) = log_2(1 + γ_{k,b}(p))`.
- `percentileCount`, `slqpUtility`: percentile count `K_q = ⌈q KB⌉` and SLqP utility
  `f_{K_q}(x) = ∑_{i=1}^{K_q} x_i^↑` (`\eqref{eq:problem}`), built canonically on
  `Fintype.orderStatistic`.

## Source correspondence

From `workshop_autoresearch.tex`:
- : `cellPower`, `interferencePlusNoise`, `sinr`, `userRate`,
  `interferencePlusNoise_eq_sum_ne`.
- : `percentileCount`, `slqpUtility`, `slqpUtility_one_eq_min`,
  `slqpUtility_mono`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2608_26093

/-! ### Multi-Cell Downlink Interference Network -/

/-- A multi-cell downlink wireless network with `B` mutually interfering cells and `K`
single-antenna users per cell (`K * B` users indexed by `Fin K × Fin B`), channel power gains
`gain k b b' = |h_{k,b,b'}|^2 ≥ 0` with strictly positive direct link gains `|h_{k,b,b}|^2 > 0`,
strictly positive receiver noise power `noise = σ^2 > 0`, and positive peak per-user power budget
`pMax = P_max > 0`. -/
structure DownlinkNetwork (K B : ℕ) where
  /-- Channel power gain `|h_{k,b,b'}|^2` from cell `b'` to user `k` in cell `b`. -/
  gain : Fin K → Fin B → Fin B → ℝ
  /-- Receiver noise power `σ^2`. -/
  noise : ℝ
  /-- Maximum per-user transmit power `P_max`. -/
  pMax : ℝ
  /-- Nonnegativity of all channel power gains. -/
  gain_nonneg : ∀ k b b', 0 ≤ gain k b b'
  /-- Strict positivity of each user's own-cell direct channel power gain `|h_{k,b,b}|^2`. -/
  own_gain_pos : ∀ k b, 0 < gain k b b
  /-- Strict positivity of receiver noise power `σ^2`. -/
  noise_pos : 0 < noise
  /-- Strict positivity of the peak power budget `P_max`. -/
  pMax_pos : 0 < pMax

section NetworkDefs

variable {K B : ℕ} (net : DownlinkNetwork K B)

/-- A power allocation `p : Fin K × Fin B → ℝ` is feasible if every user power lies in
`[0, P_max]`. -/
def IsFeasiblePower (p : Fin K × Fin B → ℝ) : Prop :=
  ∀ u, 0 ≤ p u ∧ p u ≤ net.pMax

/-- Characterization of `IsFeasiblePower`. -/
@[simp]
theorem isFeasiblePower_iff (p : Fin K × Fin B → ℝ) :
    IsFeasiblePower net p ↔ ∀ u, 0 ≤ p u ∧ p u ≤ net.pMax :=
  Iff.rfl

/-- A power allocation `p : Fin K × Fin B → ℝ` is strictly positive if `0 < p u` for every user
`u = (k, b)`. -/
def IsPosPower (p : Fin K × Fin B → ℝ) : Prop :=
  ∀ u, 0 < p u

/-- Characterization of `IsPosPower`. -/
@[simp]
theorem isPosPower_iff (p : Fin K × Fin B → ℝ) :
    IsPosPower p ↔ ∀ u, 0 < p u :=
  Iff.rfl

/-- Strictly positive power allocations are entrywise nonnegative. -/
theorem IsPosPower.nonneg {p : Fin K × Fin B → ℝ} (hp : IsPosPower p) (u : Fin K × Fin B) :
    0 ≤ p u :=
  (hp u).le

/-- The peak user transmit power `max_{k,b} p_{k,b}` of a power allocation `p`. -/
noncomputable def peakPower [NeZero K] [NeZero B] (p : Fin K × Fin B → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty p

/-- Definitional unfolding of `peakPower`. -/
theorem peakPower_def [NeZero K] [NeZero B] (p : Fin K × Fin B → ℝ) :
    peakPower p = Finset.univ.sup' Finset.univ_nonempty p :=
  rfl

/-- Every user's power is bounded above by `peakPower p`. -/
theorem le_peakPower [NeZero K] [NeZero B] (p : Fin K × Fin B → ℝ) (u : Fin K × Fin B) :
    p u ≤ peakPower p :=
  Finset.le_sup' p (Finset.mem_univ u)

/-- `peakPower p ≤ c` if and only if `p u ≤ c` for every user `u`. -/
theorem peakPower_le_iff [NeZero K] [NeZero B] (p : Fin K × Fin B → ℝ) (c : ℝ) :
    peakPower p ≤ c ↔ ∀ u, p u ≤ c := by
  simp [peakPower_def, Finset.sup'_le_iff]

/-- If `p` is strictly positive, then `0 < peakPower p`. -/
theorem peakPower_pos [NeZero K] [NeZero B] {p : Fin K × Fin B → ℝ} (hp : IsPosPower p) :
    0 < peakPower p := by
  obtain ⟨u₀⟩ := (inferInstance : Nonempty (Fin K × Fin B))
  exact lt_of_lt_of_le (hp u₀) (le_peakPower p u₀)

/-- Total power `P_{b'}(p) = ∑_{k=1}^K p_{k,b'}` emitted by cell `b'`. -/
def cellPower (p : Fin K × Fin B → ℝ) (b' : Fin B) : ℝ :=
  ∑ k : Fin K, p (k, b')

/-- Definitional unfolding of `cellPower`. -/
theorem cellPower_def (p : Fin K × Fin B → ℝ) (b' : Fin B) :
    cellPower p b' = ∑ k : Fin K, p (k, b') :=
  rfl

/-- Evaluation of `cellPower`. -/
@[simp]
theorem cellPower_apply (p : Fin K × Fin B → ℝ) (b' : Fin B) :
    cellPower p b' = ∑ k : Fin K, p (k, b') :=
  rfl

/-- Total interference-plus-noise power
`ℬ_{k,b}(p) = ∑_{b'} |h_{k,b,b'}|^2 P_{b'}(p) - p_{k,b} |h_{k,b,b}|^2 + σ^2`
experienced by user `(k, b)` (`\eqref{eq:sinr}`). -/
def interferencePlusNoise (p : Fin K × Fin B → ℝ) (u : Fin K × Fin B) : ℝ :=
  (∑ b' : Fin B, net.gain u.1 u.2 b' * cellPower p b') -
    p u * net.gain u.1 u.2 u.2 + net.noise

/-- Definitional unfolding of `interferencePlusNoise`. -/
theorem interferencePlusNoise_def (p : Fin K × Fin B → ℝ) (u : Fin K × Fin B) :
    interferencePlusNoise net p u =
      (∑ b' : Fin B, net.gain u.1 u.2 b' * cellPower p b') -
        p u * net.gain u.1 u.2 u.2 + net.noise :=
  rfl

/-- Evaluation of `interferencePlusNoise`. -/
@[simp]
theorem interferencePlusNoise_apply (p : Fin K × Fin B → ℝ) (u : Fin K × Fin B) :
    interferencePlusNoise net p u =
      (∑ b' : Fin B, net.gain u.1 u.2 b' * cellPower p b') -
        p u * net.gain u.1 u.2 u.2 + net.noise :=
  rfl

/-- Signal-to-interference-plus-noise ratio (SINR)
`γ_{k,b}(p) = p_{k,b} |h_{k,b,b}|^2 / ℬ_{k,b}(p)` of user `(k, b)` (`\eqref{eq:sinr}`). -/
noncomputable def sinr (p : Fin K × Fin B → ℝ) (u : Fin K × Fin B) : ℝ :=
  (p u * net.gain u.1 u.2 u.2) / interferencePlusNoise net p u

/-- Definitional unfolding of `sinr`. -/
theorem sinr_def (p : Fin K × Fin B → ℝ) (u : Fin K × Fin B) :
    sinr net p u = (p u * net.gain u.1 u.2 u.2) / interferencePlusNoise net p u :=
  rfl

/-- Evaluation of `sinr`. -/
@[simp]
theorem sinr_apply (p : Fin K × Fin B → ℝ) (u : Fin K × Fin B) :
    sinr net p u = (p u * net.gain u.1 u.2 u.2) / interferencePlusNoise net p u :=
  rfl

/-- Achievable downlink rate `r_{k,b}(p) = log_2(1 + γ_{k,b}(p))` of user `(k, b)`. -/
noncomputable def userRate (p : Fin K × Fin B → ℝ) (u : Fin K × Fin B) : ℝ :=
  Real.logb 2 (1 + sinr net p u)

/-- Definitional unfolding of `userRate`. -/
theorem userRate_def (p : Fin K × Fin B → ℝ) (u : Fin K × Fin B) :
    userRate net p u = Real.logb 2 (1 + sinr net p u) :=
  rfl

/-- Evaluation of `userRate`. -/
@[simp]
theorem userRate_apply (p : Fin K × Fin B → ℝ) (u : Fin K × Fin B) :
    userRate net p u = Real.logb 2 (1 + sinr net p u) :=
  rfl

end NetworkDefs

section NetworkProperties

variable {K B : ℕ} (net : DownlinkNetwork K B)

/-- Equivalence between the cell-aggregated formula for `ℬ_{k,b}(p)` and the sum over all
interfering users `(k', b') ≠ (k, b)` plus thermal noise `σ^2`. -/
theorem interferencePlusNoise_eq_sum_ne (p : Fin K × Fin B → ℝ) (u : Fin K × Fin B) :
    interferencePlusNoise net p u =
      (∑ v ∈ Finset.univ.erase u, net.gain u.1 u.2 v.2 * p v) + net.noise := by
  classical
  rcases u with ⟨k, b⟩
  have hprod :
      ∑ b' : Fin B, net.gain k b b' * cellPower p b' =
        ∑ v : Fin K × Fin B, net.gain k b v.2 * p v := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [cellPower_apply, Finset.mul_sum]
  have herase :
      (∑ v ∈ Finset.univ.erase (k, b), net.gain k b v.2 * p v) +
        net.gain k b b * p (k, b) =
        ∑ v : Fin K × Fin B, net.gain k b v.2 * p v :=
    Finset.sum_erase_add Finset.univ (fun v : Fin K × Fin B ↦ net.gain k b v.2 * p v)
      (Finset.mem_univ (k, b))
  rw [interferencePlusNoise_apply, hprod, ← herase]
  ring

/-- For any entrywise nonnegative power allocation, the interference-plus-noise power is bounded
below by the receiver noise `σ^2`. -/
theorem noise_le_interferencePlusNoise {p : Fin K × Fin B → ℝ} (hp : ∀ u, 0 ≤ p u)
    (u : Fin K × Fin B) :
    net.noise ≤ interferencePlusNoise net p u := by
  rw [interferencePlusNoise_eq_sum_ne]
  have hsum : 0 ≤ ∑ v ∈ Finset.univ.erase u, net.gain u.1 u.2 v.2 * p v :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (net.gain_nonneg u.1 u.2 v.2) (hp v)
  linarith

/-- For any entrywise nonnegative power allocation, `interferencePlusNoise net p u > 0`. -/
theorem interferencePlusNoise_pos {p : Fin K × Fin B → ℝ} (hp : ∀ u, 0 ≤ p u)
    (u : Fin K × Fin B) :
    0 < interferencePlusNoise net p u :=
  lt_of_lt_of_le net.noise_pos (noise_le_interferencePlusNoise net hp u)

/-- Interference-plus-noise power is componentwise monotone on the nonnegative orthant. -/
theorem interferencePlusNoise_mono {p₁ p₂ : Fin K × Fin B → ℝ} (hp : p₁ ≤ p₂)
    (u : Fin K × Fin B) :
    interferencePlusNoise net p₁ u ≤ interferencePlusNoise net p₂ u := by
  rw [interferencePlusNoise_eq_sum_ne, interferencePlusNoise_eq_sum_ne]
  have hsum :
      ∑ v ∈ Finset.univ.erase u, net.gain u.1 u.2 v.2 * p₁ v ≤
        ∑ v ∈ Finset.univ.erase u, net.gain u.1 u.2 v.2 * p₂ v :=
    Finset.sum_le_sum fun v _ ↦
      mul_le_mul_of_nonneg_left (hp v) (net.gain_nonneg u.1 u.2 v.2)
  linarith

/-- Every user's SINR is nonnegative for any entrywise nonnegative power allocation. -/
theorem sinr_nonneg {p : Fin K × Fin B → ℝ} (hp : ∀ u, 0 ≤ p u) (u : Fin K × Fin B) :
    0 ≤ sinr net p u := by
  rw [sinr_apply]
  exact div_nonneg (mul_nonneg (hp u) (net.own_gain_pos u.1 u.2).le)
    (interferencePlusNoise_pos net hp u).le

/-- Every user's SINR is strictly positive for any strictly positive power allocation. -/
theorem sinr_pos {p : Fin K × Fin B → ℝ} (hp : IsPosPower p) (u : Fin K × Fin B) :
    0 < sinr net p u := by
  rw [sinr_apply]
  exact div_pos (mul_pos (hp u) (net.own_gain_pos u.1 u.2))
    (interferencePlusNoise_pos net hp.nonneg u)

/-- Every user's achievable rate is nonnegative for any entrywise nonnegative power allocation. -/
theorem userRate_nonneg {p : Fin K × Fin B → ℝ} (hp : ∀ u, 0 ≤ p u) (u : Fin K × Fin B) :
    0 ≤ userRate net p u := by
  rw [userRate_apply]
  exact Real.logb_nonneg one_lt_two (by linarith [sinr_nonneg net hp u])

/-- Every user's achievable rate is strictly positive for any strictly positive power allocation. -/
theorem userRate_pos {p : Fin K × Fin B → ℝ} (hp : IsPosPower p) (u : Fin K × Fin B) :
    0 < userRate net p u := by
  rw [userRate_apply]
  exact Real.logb_pos one_lt_two (by linarith [sinr_pos net hp u])

/-- Achievable rate `log_2(1 + γ)` is order-preserving in SINR `γ` for nonnegative allocations. -/
theorem userRate_le_iff_sinr_le {p₁ p₂ : Fin K × Fin B → ℝ}
    (hp₁ : ∀ u, 0 ≤ p₁ u) (hp₂ : ∀ u, 0 ≤ p₂ u) (u₁ u₂ : Fin K × Fin B) :
    userRate net p₁ u₁ ≤ userRate net p₂ u₂ ↔ sinr net p₁ u₁ ≤ sinr net p₂ u₂ := by
  rw [userRate_apply, userRate_apply]
  have h1 : 0 < 1 + sinr net p₁ u₁ := by linarith [sinr_nonneg net hp₁ u₁]
  have h2 : 0 < 1 + sinr net p₂ u₂ := by linarith [sinr_nonneg net hp₂ u₂]
  rw [Real.logb_le_logb one_lt_two h1 h2]
  exact add_le_add_iff_left 1

end NetworkProperties

/-! ### Order Statistics and Sum-Least-$q$th-Percentile (SLqP) Utility -/

section Slqp

variable {K B : ℕ}

/-- The percentile count `K_q = ⌈q · K B⌉` for a percentile fraction `q ∈ (0, 1]`. -/
noncomputable def percentileCount (K B : ℕ) (q : ℝ) : ℕ :=
  ⌈q * ((K * B : ℕ) : ℝ)⌉₊

/-- Definitional unfolding of `percentileCount`. -/
theorem percentileCount_def (K B : ℕ) (q : ℝ) :
    percentileCount K B q = ⌈q * ((K * B : ℕ) : ℝ)⌉₊ :=
  rfl

/-- For `K > 0`, `B > 0`, and `0 < q ≤ 1`, the percentile count satisfies `1 ≤ K_q ≤ K * B`. -/
theorem one_le_percentileCount_le [NeZero K] [NeZero B] {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    1 ≤ percentileCount K B q ∧ percentileCount K B q ≤ K * B := by
  have hKB_pos : 0 < K * B := Nat.mul_pos (NeZero.pos K) (NeZero.pos B)
  have hKB_real : (0 : ℝ) < ((K * B : ℕ) : ℝ) := Nat.cast_pos.mpr hKB_pos
  have hprod_pos : 0 < q * ((K * B : ℕ) : ℝ) := mul_pos hq0 hKB_real
  have hprod_le : q * ((K * B : ℕ) : ℝ) ≤ ((K * B : ℕ) : ℝ) := by nlinarith
  exact ⟨Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hprod_pos).ne',
    Nat.ceil_le.mpr hprod_le⟩

/-- Helper converting an index `i : Fin (min kq (K * B))` to a valid order-statistic rank in
`Fin (Fintype.card (Fin K × Fin B))`. -/
def slqpRankIndex (kq : ℕ) (i : Fin (min kq (K * B))) :
    Fin (Fintype.card (Fin K × Fin B)) :=
  ⟨i.1, by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact lt_of_lt_of_le i.2 (min_le_right _ _)⟩

/-- The Sum-Least-$q$th-Percentile (SLqP) utility `f_{K_q}(x) = ∑_{i=1}^{K_q} x_i^↑` summing the
`K_q` smallest entries of `x : Fin K × Fin B → ℝ` (`\eqref{eq:problem}`). -/
noncomputable def slqpUtility (kq : ℕ) (x : Fin K × Fin B → ℝ) : ℝ :=
  ∑ i : Fin (min kq (K * B)), Fintype.orderStatistic (slqpRankIndex kq i) x

/-- Definitional unfolding of `slqpUtility` in terms of `Fintype.orderStatistic`. -/
theorem slqpUtility_def (kq : ℕ) (x : Fin K × Fin B → ℝ) :
    slqpUtility kq x =
      ∑ i : Fin (min kq (K * B)), Fintype.orderStatistic (slqpRankIndex kq i) x :=
  rfl

/-- At `K_q = 1`, the SLqP utility reduces to the minimum entry `min_{k,b} x_{k,b}`. -/
theorem slqpUtility_one_eq_min [NeZero K] [NeZero B] (x : Fin K × Fin B → ℝ) :
    slqpUtility 1 x = Finset.univ.inf' Finset.univ_nonempty x := by
  have hKB : 1 ≤ K * B :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne K) (NeZero.ne B))
  have hmin : min 1 (K * B) = 1 := Nat.min_eq_left hKB
  have hsum :
      (∑ i : Fin (min 1 (K * B)), Fintype.orderStatistic (slqpRankIndex 1 i) x) =
        Fintype.orderStatistic 0 x := by
    rw [← Equiv.sum_comp (finCongr hmin).symm, Fin.sum_univ_one]
    congr 1
  rw [slqpUtility_def, hsum]
  exact Fintype.orderStatistic_zero x

/-- SLqP utility is componentwise monotone: if `x ≤ y`, then `f_{K_q}(x) ≤ f_{K_q}(y)`. -/
theorem slqpUtility_mono (kq : ℕ) {x y : Fin K × Fin B → ℝ} (hxy : x ≤ y) :
    slqpUtility kq x ≤ slqpUtility kq y := by
  rw [slqpUtility_def, slqpUtility_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set idx : Fin (Fintype.card (Fin K × Fin B)) := slqpRankIndex kq i
  obtain ⟨u, hu⟩ := Fintype.exists_eq_orderStatistic idx y
  rw [← hu]
  have hcard : (idx : ℕ) + 1 ≤ (Finset.univ.filter fun w ↦ y w ≤ y u).card := by
    rw [hu]
    exact Fintype.card_filter_le_orderStatistic idx y
  have hsub :
      (Finset.univ.filter fun w ↦ y w ≤ y u) ⊆ (Finset.univ.filter fun w ↦ x w ≤ y u) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact le_trans (hxy w) hw
  exact (Fintype.orderStatistic_le_iff idx x (y u)).mpr
    (lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans hcard (Finset.card_le_card hsub)))

end Slqp

end Papers.arxiv_2608_26093
