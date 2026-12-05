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

public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2607_16891.Defs
public import Papers.arxiv_2607_16891.CertifiedGaps
public import Papers.arxiv_2607_16891.FluidLP

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Value-to-Go Consistency, Decision Agreement, and Proportional Initial Placement

This module formalizes Appendix A.3–A.4 (Lemmas 7 and 8) and deterministic proportional initial
fleet placement for Aswin Chandrasekaran, *"Certified-Gap Dual-Price Policies for Real-Time
Truckload Bid Acceptance with Relocating, Clock-Constrained Resources"* (`arXiv:2607.16891v1`),
using standard Lean axioms only.

## Main declarations

* **Appendix A.3, Lemma 7 (`\label{lem:wcons}`, Eq. (14))**: `loadDualRent`, `IsPinnedGridStream`,
  `isPinnedGridStream_of_loadDualRent`, `aggValueToGo_ge_omega_mul_termVal`,
  `aggValueToGo_le_omega_mul_termVal_add`, `abs_aggValueToGo_sub_omega_mul_termVal_le`,
  `abs_spatialGradient_add_pinnedThreshold_le`, `abs_spatialGradient_add_fluidThreshold_le`.
* **Appendix A.4, Lemma 8 (`\label{lem:agree}`, Eqs. (15)–(16))**: `IsGoodTableEvent`,
  `decision_agreement_iff_eq_arrivalRate`, `decision_agreement_iff_isFluidServedCell`.
* **Proportional initial placement**: `initCount`, `proportionalInitMarket`,
  `abs_initCount_sub_mul_initMass_le`, `sum_abs_initCount_sub_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_16891

/-! ### Part 1: Lemma 7 (`\label{lem:wcons}`, Eq. (14)) — `aggValueToGo` Consistency -/

section ValueToGoConsistency

variable {M L : Type*}

/-- Load-level optimal dual rent `λ_i = max 0 (r_i - θ̂)` from Lemma 7, Step 3. -/
def loadDualRent (r thetaHat : ℝ) : ℝ :=
  max 0 (r - thetaHat)

theorem loadDualRent_def (r thetaHat : ℝ) :
    loadDualRent r thetaHat = max 0 (r - thetaHat) := by
  rfl

/-- Subtracting the load-level dual rent truncates `r` at `thetaHat`:
`r - max 0 (r - thetaHat) = min r thetaHat`. -/
theorem sub_loadDualRent_eq_min (r thetaHat : ℝ) :
    r - loadDualRent r thetaHat = min r thetaHat := by
  rw [loadDualRent_def]
  rcases le_total thetaHat r with hle | hle
  · rw [max_eq_right (sub_nonneg.mpr hle), min_eq_right hle]
    ring
  · rw [max_eq_left (sub_nonpos.mpr hle), min_eq_left hle]
    ring

/-- The dual-netted reward `r - max 0 (r - thetaHat)` never exceeds `thetaHat`. -/
theorem sub_loadDualRent_le (r thetaHat : ℝ) :
    r - loadDualRent r thetaHat ≤ thetaHat := by
  rw [sub_loadDualRent_eq_min]
  exact min_le_right r thetaHat

/-- Training-dual surplus bound on a discrete grid load list: every active load `gl ∈ loads`
with `gl.depTime < T` and `0 < gl.travelSteps` satisfies
`gl.netReward ≤ ω (V(o(gl)) - V(δ(gl))) + δ`. -/
def IsPinnedGridStream (T : ℕ) (omega : ℝ) (termVal : M → ℝ) (delta : ℝ)
    (loads : List (GridLoad M)) : Prop :=
  ∀ gl ∈ loads, gl.depTime < T → 0 < gl.travelSteps →
    gl.netReward ≤ omega * (termVal gl.origin - termVal gl.dest) + delta

theorem isPinnedGridStream_def (T : ℕ) (omega : ℝ) (termVal : M → ℝ) (delta : ℝ)
    (loads : List (GridLoad M)) :
    IsPinnedGridStream T omega termVal delta loads ↔
      ∀ gl ∈ loads, gl.depTime < T → 0 < gl.travelSteps →
        gl.netReward ≤ omega * (termVal gl.origin - termVal gl.dest) + delta := by
  exact Iff.rfl

@[simp, grind =]
theorem isPinnedGridStream_iff (T : ℕ) (omega : ℝ) (termVal : M → ℝ) (delta : ℝ)
    (loads : List (GridLoad M)) :
    IsPinnedGridStream T omega termVal delta loads ↔
      ∀ gl ∈ loads, gl.depTime < T → 0 < gl.travelSteps →
        gl.netReward ≤ omega * (termVal gl.origin - termVal gl.dest) + delta := by
  exact Iff.rfl

/-- Lemma 7, Step 3 helper: any grid load list whose dual-netted rewards satisfy
`gl.netReward = r - max 0 (r - thetaHat)` with `|thetaHat - ω (V(o) - V(d))| ≤ δ` automatically
satisfies `IsPinnedGridStream`. -/
theorem isPinnedGridStream_of_loadDualRent (T : ℕ) (omega : ℝ) (termVal : M → ℝ) (delta : ℝ)
    (loads : List (GridLoad M))
    (hloads : ∀ gl ∈ loads, gl.depTime < T → 0 < gl.travelSteps →
      ∃ r thetaHat : ℝ,
        gl.netReward = r - loadDualRent r thetaHat ∧
          |thetaHat - omega * (termVal gl.origin - termVal gl.dest)| ≤ delta) :
    IsPinnedGridStream T omega termVal delta loads := by
  intro gl hgl hdep htt
  rcases hloads gl hgl hdep htt with ⟨r, thetaHat, hnet, hth⟩
  have hle := sub_loadDualRent_le r thetaHat
  have habs := (abs_le.mp hth).2
  linarith

/-- Lemma 7, Step 2 (wait-branch lower bound): `ω V(m) ≤ Ŵ(m, t)` for all `m` and `t`. -/
theorem aggValueToGo_ge_omega_mul_termVal [DecidableEq M] (T : ℕ) (omega : ℝ) (termVal : M → ℝ)
    (loads : List (GridLoad M)) (m : M) (t : ℕ) :
    omega * termVal m ≤ aggValueToGo T omega termVal loads m t := by
  by_cases ht : t ≤ T
  · calc
      omega * termVal m = aggValueToGo T omega termVal loads m T :=
        (aggValueToGo_terminal T omega termVal loads m).symm
      _ ≤ aggValueToGo T omega termVal loads m t :=
        aggValueToGo_antitone_on_grid T omega termVal loads m ht
  · rw [aggValueToGo_of_ge T omega termVal loads m (Nat.le_of_not_le ht)]

private lemma aggValueToGo_le_omega_mul_termVal_add_aux [DecidableEq M]
    (T : ℕ) (omega : ℝ) (termVal : M → ℝ) {delta : ℝ} (hdelta : 0 ≤ delta)
    {loads : List (GridLoad M)} (hpin : IsPinnedGridStream T omega termVal delta loads) :
    ∀ (k : ℕ) (m : M) (t : ℕ), t ≤ T → T - t ≤ k →
      aggValueToGo T omega termVal loads m t ≤ omega * termVal m + ((T - t : ℕ) : ℝ) * delta
  | 0, m, t, ht, hk => by
      have heq : t = T := by omega
      subst heq
      simp
  | k + 1, m, t, ht, hk => by
      by_cases heq : t = T
      · subst heq
        simp
      · have hlt : t < T := lt_of_le_of_ne ht heq
        apply aggValueToGo_le_of_wait_and_dispatch T omega termVal loads m hlt
        · have ih := aggValueToGo_le_omega_mul_termVal_add_aux T omega termVal hdelta hpin k
            m (t + 1) (Nat.succ_le_of_lt hlt) (by omega)
          have hstep : ((T - (t + 1) : ℕ) : ℝ) ≤ ((T - t : ℕ) : ℝ) := by
            exact_mod_cast Nat.sub_le_sub_left (Nat.le_succ t) T
          have hmul : ((T - (t + 1) : ℕ) : ℝ) * delta ≤ ((T - t : ℕ) : ℝ) * delta :=
            mul_le_mul_of_nonneg_right hstep hdelta
          linarith
        · intro gl hgl hdep horig htt
          set s := min T (t + gl.travelSteps)
          have hs_le : s ≤ T := min_le_left T (t + gl.travelSteps)
          have hs_gt : t < s := by
            dsimp [s]
            omega
          have ih := aggValueToGo_le_omega_mul_termVal_add_aux T omega termVal hdelta hpin k
            gl.dest s hs_le (by omega)
          have hgl_pin : gl.netReward ≤ omega * (termVal m - termVal gl.dest) + delta := by
            rw [← horig]
            exact hpin gl hgl (by omega) htt
          have hstep_nat : (T - s) + 1 ≤ T - t := by omega
          have hstep_real : ((T - s : ℕ) : ℝ) + 1 ≤ ((T - t : ℕ) : ℝ) := by
            exact_mod_cast hstep_nat
          have hmul : (((T - s : ℕ) : ℝ) + 1) * delta ≤ ((T - t : ℕ) : ℝ) * delta :=
            mul_le_mul_of_nonneg_right hstep_real hdelta
          linarith

/-- Lemma 7, Steps 1–4 (backward induction upper bound): for `t ≤ T`,
`Ŵ(m, t) ≤ ω V(m) + (T - t) δ`. -/
theorem aggValueToGo_le_omega_mul_termVal_add [DecidableEq M]
    (T : ℕ) (omega : ℝ) (termVal : M → ℝ) {delta : ℝ} (hdelta : 0 ≤ delta)
    {loads : List (GridLoad M)} (hpin : IsPinnedGridStream T omega termVal delta loads)
    (m : M) (t : ℕ) :
    aggValueToGo T omega termVal loads m t ≤ omega * termVal m + ((T - t : ℕ) : ℝ) * delta := by
  by_cases ht : t ≤ T
  · exact aggValueToGo_le_omega_mul_termVal_add_aux T omega termVal hdelta hpin (T - t) m t ht
      le_rfl
  · have hge : T ≤ t := Nat.le_of_not_le ht
    rw [aggValueToGo_of_ge T omega termVal loads m hge, Nat.sub_eq_zero_of_le hge]
    simp

/-- Lemma 7, part 1 (`\label{lem:wcons}`, Eq. (14)): uniform value-to-go consistency
`|Ŵ(m, t) - ω V(m)| ≤ T δ` for all `m` and `t`. -/
theorem abs_aggValueToGo_sub_omega_mul_termVal_le [DecidableEq M]
    (T : ℕ) (omega : ℝ) (termVal : M → ℝ) {delta : ℝ} (hdelta : 0 ≤ delta)
    {loads : List (GridLoad M)} (hpin : IsPinnedGridStream T omega termVal delta loads)
    (m : M) (t : ℕ) :
    |aggValueToGo T omega termVal loads m t - omega * termVal m| ≤ (T : ℝ) * delta := by
  have hlow := aggValueToGo_ge_omega_mul_termVal T omega termVal loads m t
  have hhigh := aggValueToGo_le_omega_mul_termVal_add T omega termVal hdelta hpin m t
  have hsub : ((T - t : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T t
  have hmul : ((T - t : ℕ) : ℝ) * delta ≤ (T : ℝ) * delta :=
    mul_le_mul_of_nonneg_right hsub hdelta
  have hTdelta : 0 ≤ (T : ℝ) * delta := mul_nonneg (Nat.cast_nonneg T) hdelta
  rw [abs_le]
  constructor <;> linarith

/-- Lemma 7, part 2 (`\label{lem:wcons}`, Eq. (14)): same-time spatial-gradient consistency against
the pinned threshold `θ_l = ω (V(o_l) - V(δ_l))`:
`|g(l, h) + pinnedThreshold net l| ≤ 2 T δ`. -/
theorem abs_spatialGradient_add_pinnedThreshold_le [DecidableEq M] {T : ℕ}
    (net : FluidNetworkData M L T) {delta : ℝ} (hdelta : 0 ≤ delta)
    {loads : List (GridLoad M)}
    (hpin : IsPinnedGridStream T net.omega net.termVal delta loads)
    (l : L) (h : Fin T) :
    |spatialGradient (aggValueToGo T net.omega net.termVal loads)
        (net.origin l) (net.dest l) h.val (net.occTime l) + pinnedThreshold net l| ≤
      2 * (T : ℝ) * delta := by
  rw [spatialGradient_def, pinnedThreshold_def]
  have hd := abs_aggValueToGo_sub_omega_mul_termVal_le T net.omega net.termVal hdelta hpin
    (net.dest l) (h.val + net.occTime l)
  have ho := abs_aggValueToGo_sub_omega_mul_termVal_le T net.omega net.termVal hdelta hpin
    (net.origin l) (h.val + net.occTime l)
  rw [abs_le] at hd ho ⊢
  constructor <;> linarith

/-- Lemma 7 combined with Lemma 2: under subcriticality (A1) and complementary slackness, the
spatial gradient of `aggValueToGo` approximates `-fluidThreshold net d l h` within `2 T δ`. -/
theorem abs_spatialGradient_add_fluidThreshold_le [DecidableEq M] [Fintype L] {T : ℕ}
    {net : FluidNetworkData M L T} {u : L → Fin T → ℝ} {d : FluidDualVars M L T} {zMin delta : ℝ}
    (hsub : IsSubcriticalFluid net u zMin) (hcs : SatisfiesFluidCompSlack net u d)
    (hdelta : 0 ≤ delta) {loads : List (GridLoad M)}
    (hpin : IsPinnedGridStream T net.omega net.termVal delta loads)
    (l : L) (h : Fin T) :
    |spatialGradient (aggValueToGo T net.omega net.termVal loads)
        (net.origin l) (net.dest l) h.val (net.occTime l) + fluidThreshold net d l h| ≤
      2 * (T : ℝ) * delta := by
  rw [fluidThreshold_eq_pinnedThreshold_of_subcritical hsub hcs l h]
  exact abs_spatialGradient_add_pinnedThreshold_le net hdelta hpin l h

end ValueToGoConsistency

/-! ### Part 2: Lemma 8 (`\label{lem:agree}`, Eqs. (15)–(16)) — Decision Agreement on `E_2` -/

section DecisionAgreement

variable {M L : Type*} {T : ℕ}

/-- Good frozen-table event `E_2` (Appendix A.4): nonnegative fitted load rents `λ̂ ≥ 0` within
`δ` of the fluid dual rents `λ_l(h)`, and spatial gradients `g(l, h)` within `δ` of
`-θ_{l h}` across every lane-hour cell `(l, h)`. -/
def IsGoodTableEvent (net : FluidNetworkData M L T) (d : FluidDualVars M L T)
    (lamHat : L → Fin T → ℝ) (What : M → ℕ → ℝ) (delta : ℝ) : Prop :=
  (∀ l : L, ∀ h : Fin T, 0 ≤ lamHat l h) ∧
    (∀ l : L, ∀ h : Fin T, |lamHat l h - d.loadDual l h| ≤ delta) ∧
    (∀ l : L, ∀ h : Fin T,
      |spatialGradient What (net.origin l) (net.dest l) h.val (net.occTime l) +
        fluidThreshold net d l h| ≤ delta)

theorem isGoodTableEvent_def (net : FluidNetworkData M L T) (d : FluidDualVars M L T)
    (lamHat : L → Fin T → ℝ) (What : M → ℕ → ℝ) (delta : ℝ) :
    IsGoodTableEvent net d lamHat What delta ↔
      (∀ l : L, ∀ h : Fin T, 0 ≤ lamHat l h) ∧
        (∀ l : L, ∀ h : Fin T, |lamHat l h - d.loadDual l h| ≤ delta) ∧
        (∀ l : L, ∀ h : Fin T,
          |spatialGradient What (net.origin l) (net.dest l) h.val (net.occTime l) +
            fluidThreshold net d l h| ≤ delta) := by
  exact Iff.rfl

@[simp, grind =]
theorem isGoodTableEvent_iff (net : FluidNetworkData M L T) (d : FluidDualVars M L T)
    (lamHat : L → Fin T → ℝ) (What : M → ℕ → ℝ) (delta : ℝ) :
    IsGoodTableEvent net d lamHat What delta ↔
      (∀ l : L, ∀ h : Fin T, 0 ≤ lamHat l h) ∧
        (∀ l : L, ∀ h : Fin T, |lamHat l h - d.loadDual l h| ≤ delta) ∧
        (∀ l : L, ∀ h : Fin T,
          |spatialGradient What (net.origin l) (net.dest l) h.val (net.occTime l) +
            fluidThreshold net d l h| ≤ delta) := by
  exact Iff.rfl

/-- Lemma 8 (`\label{lem:agree}`, Eqs. (15)–(16)): on the good table event `E_2`, under dual
feasibility, complementary slackness, threshold separation `η`, positive cell arrival rate
`Λ_l(h) > 0`, within-cell dispersion `|r - r̄_l(h)| ≤ δ`, and soft margin `3 δ ≤ ε` with
`2 δ + ε < η`, the soft-margin dual-price rule accepts iff the cell is served in full
(`u_l(h) = Λ_l(h)`). -/
theorem decision_agreement_iff_eq_arrivalRate [DecidableEq M] [Fintype L]
    {net : FluidNetworkData M L T} {u : L → Fin T → ℝ} {d : FluidDualVars M L T}
    {lamHat : L → Fin T → ℝ} {What : M → ℕ → ℝ} {eta delta eps r : ℝ}
    (hd : IsFluidDualFeasible net d) (hcs : SatisfiesFluidCompSlack net u d)
    (hsep : ThresholdSeparation net u d eta)
    (hE2 : IsGoodTableEvent net d lamHat What delta)
    {l : L} {h : Fin T} (hpos : 0 < net.arrivalRate l h)
    (hr : |r - net.meanReward l h| ≤ delta)
    (hmarg_low : 3 * delta ≤ eps) (hmarg_high : 2 * delta + eps < eta) :
    acceptWithMargin
        (dualPriceScore r (lamHat l h) What (net.origin l) (net.dest l) h.val (net.occTime l))
        eps ↔
      u l h = net.arrivalRate l h := by
  have hlam_eq := loadDual_eq_max_zero_sub_threshold hd hcs hsep hpos
  have hsep' := (thresholdSeparation_def net u d eta).1 hsep
  rw [acceptWithMargin_iff, dualPriceScore_def]
  rcases hsep'.2 l h with ⟨hu_eq, hsurp⟩ | ⟨hu_zero, hneg⟩
  · have hlam_served : d.loadDual l h = net.meanReward l h - fluidThreshold net d l h := by
      rw [hlam_eq, max_eq_right (by linarith [hsep'.1])]
    have hlam_err : |lamHat l h - (net.meanReward l h - fluidThreshold net d l h)| ≤ delta := by
      rw [← hlam_served]
      exact hE2.2.1 l h
    have hacc : -eps ≤ r - lamHat l h +
        spatialGradient What (net.origin l) (net.dest l) h.val (net.occTime l) :=
      soft_margin_accepts_served_of_err_le hr hlam_err (hE2.2.2 l h) hmarg_low
    exact ⟨fun _ ↦ hu_eq, fun _ ↦ hacc⟩
  · have hrej : r - lamHat l h +
        spatialGradient What (net.origin l) (net.dest l) h.val (net.occTime l) < -eps :=
      soft_margin_rejects_rejected_of_err_le hneg (hE2.1 l h) hr (hE2.2.2 l h) hmarg_high
    have hne : u l h ≠ net.arrivalRate l h := by linarith
    exact ⟨fun hacc ↦ False.elim ((not_le_of_gt hrej) hacc),
      fun heq ↦ False.elim (hne heq)⟩

/-- Lemma 8 (`\label{lem:agree}`, Eqs. (15)–(16)) stated in terms of `IsFluidServedCell u l h`
(`0 < u l h`). -/
theorem decision_agreement_iff_isFluidServedCell [DecidableEq M] [Fintype L]
    {net : FluidNetworkData M L T} {u : L → Fin T → ℝ} {d : FluidDualVars M L T}
    {lamHat : L → Fin T → ℝ} {What : M → ℕ → ℝ} {eta delta eps r : ℝ}
    (hd : IsFluidDualFeasible net d) (hcs : SatisfiesFluidCompSlack net u d)
    (hsep : ThresholdSeparation net u d eta)
    (hE2 : IsGoodTableEvent net d lamHat What delta)
    {l : L} {h : Fin T} (hpos : 0 < net.arrivalRate l h)
    (hr : |r - net.meanReward l h| ≤ delta)
    (hmarg_low : 3 * delta ≤ eps) (hmarg_high : 2 * delta + eps < eta) :
    acceptWithMargin
        (dualPriceScore r (lamHat l h) What (net.origin l) (net.dest l) h.val (net.occTime l))
        eps ↔
      IsFluidServedCell u l h := by
  have hsep' := (thresholdSeparation_def net u d eta).1 hsep
  rw [decision_agreement_iff_eq_arrivalRate hd hcs hsep hE2 hpos hr hmarg_low hmarg_high,
    isFluidServedCell_def]
  rcases hsep'.2 l h with ⟨hu_eq, _⟩ | ⟨hu_zero, _⟩
  · exact ⟨fun _ ↦ by linarith, fun _ ↦ hu_eq⟩
  · exact ⟨fun heq ↦ False.elim (by linarith), fun hgt ↦ False.elim (by linarith)⟩

end DecisionAgreement

/-! ### Part 3: Proportional Initial Placement (`X_m(0) = K z_m^0 + O(1)`) -/

section ProportionalInitPlacement

variable {M : Type*}

/-- Number of trucks initially placed in market `m` under an initial market assignment
`initMarket : Fin K → M`. -/
def initCount [DecidableEq M] {K : ℕ} (initMarket : Fin K → M) (m : M) : ℕ :=
  (Finset.univ.filter fun k : Fin K ↦ initMarket k = m).card

theorem initCount_def [DecidableEq M] {K : ℕ} (initMarket : Fin K → M) (m : M) :
    initCount initMarket m = (Finset.univ.filter fun k : Fin K ↦ initMarket k = m).card := by
  rfl

private def propAlloc [Fintype M] [DecidableEq M] [Nonempty M]
    (initMass : M → ℝ) (K : ℕ) (m : M) : ℕ :=
  Nat.floor ((K : ℝ) * initMass m) +
    if m = Classical.arbitrary M then K - ∑ m' : M, Nat.floor ((K : ℝ) * initMass m') else 0

private lemma sum_floor_mul_initMass_le [Fintype M] {initMass : M → ℝ}
    (hnn : ∀ m, 0 ≤ initMass m) (hsum : ∑ m : M, initMass m = 1) (K : ℕ) :
    (∑ m : M, Nat.floor ((K : ℝ) * initMass m)) ≤ K := by
  have hreal : ((∑ m : M, Nat.floor ((K : ℝ) * initMass m) : ℕ) : ℝ) ≤ (K : ℝ) := by
    rw [Nat.cast_sum]
    calc
      (∑ m : M, (Nat.floor ((K : ℝ) * initMass m) : ℝ)) ≤
          ∑ m : M, (K : ℝ) * initMass m := by
        refine Finset.sum_le_sum fun m _ ↦ Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (hnn m))
      _ = (K : ℝ) * ∑ m : M, initMass m := by rw [← Finset.mul_sum]
      _ = (K : ℝ) := by rw [hsum, mul_one]
  exact_mod_cast hreal

private lemma card_sigma_propAlloc [Fintype M] [DecidableEq M] [Nonempty M]
    {initMass : M → ℝ} (hnn : ∀ m, 0 ≤ initMass m) (hsum : ∑ m : M, initMass m = 1) (K : ℕ) :
    Fintype.card (Σ m : M, Fin (propAlloc initMass K m)) = K := by
  rw [Fintype.card_sigma]
  have hfin :
      (∑ m : M, Fintype.card (Fin (propAlloc initMass K m))) =
        ∑ m : M, propAlloc initMass K m :=
    Finset.sum_congr rfl fun m _ ↦ Fintype.card_fin _
  rw [hfin]
  simp only [propAlloc]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (Classical.arbitrary M)]
  simp only [Finset.mem_univ, ↓reduceIte]
  exact Nat.add_sub_of_le (sum_floor_mul_initMass_le hnn hsum K)

/-- Deterministic proportional initial placement `Fin K → M`: assigns `⌊K z_m^0⌋` trucks to every
market `m` and assigns the remaining `K - ∑_m ⌊K z_m^0⌋ < |M|` rounding trucks to a fixed
designated market. -/
def proportionalInitMarket [Fintype M] [DecidableEq M] [Nonempty M]
    (initMass : M → ℝ) (hnn : ∀ m, 0 ≤ initMass m) (hsum : ∑ m : M, initMass m = 1) (K : ℕ) :
    Fin K → M :=
  fun k ↦ ((Fintype.equivFinOfCardEq (card_sigma_propAlloc hnn hsum K)).symm k).1

private lemma initCount_proportionalInitMarket [Fintype M] [DecidableEq M] [Nonempty M]
    (initMass : M → ℝ) (hnn : ∀ m, 0 ≤ initMass m) (hsum : ∑ m : M, initMass m = 1)
    (K : ℕ) (m : M) :
    initCount (proportionalInitMarket initMass hnn hsum K) m = propAlloc initMass K m := by
  let e := Fintype.equivFinOfCardEq (card_sigma_propAlloc hnn hsum K)
  rw [initCount_def]
  have hbij :
      (Finset.univ.filter fun k : Fin K ↦ (e.symm k).1 = m).card =
        (Finset.univ : Finset (Fin (propAlloc initMass K m))).card := by
    refine Finset.card_bij
      (fun (k : Fin K) (hk : k ∈ Finset.univ.filter fun k : Fin K ↦ (e.symm k).1 = m) ↦
        ((Finset.mem_filter.mp hk).2 ▸ (e.symm k).2 : Fin (propAlloc initMass K m)))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 : (e.symm k₁).1 = m := (Finset.mem_filter.mp hk₁).2
      have h2 : (e.symm k₂).1 = m := (Finset.mem_filter.mp hk₂).2
      have hcast : ∀ {a b : M} (h : a = b) (x : Fin (propAlloc initMass K a)),
          (h ▸ x : Fin (propAlloc initMass K b)) ≍ x := by
        rintro a _ rfl x
        rfl
      have hsig : e.symm k₁ = e.symm k₂ :=
        Sigma.ext (h1.trans h2.symm)
          ((hcast h1 (e.symm k₁).2).symm.trans
            ((heq_of_eq heq).trans (hcast h2 (e.symm k₂).2)))
      exact e.symm.injective hsig
    · intro i _
      refine ⟨e ⟨m, i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e]⟩, ?_⟩
      have hinv : e.symm (e ⟨m, i⟩) = ⟨m, i⟩ := e.symm_apply_apply ⟨m, i⟩
      have hdep : ∀ (p : Σ m' : M, Fin (propAlloc initMass K m')) (hp : p.1 = m),
          p = ⟨m, i⟩ → (hp ▸ p.2 : Fin (propAlloc initMass K m)) = i := by
        rintro ⟨m', i'⟩ hp hpeq
        cases hpeq
        rfl
      exact hdep (e.symm (e ⟨m, i⟩)) (by rw [hinv]) hinv
  have hcard : (Finset.univ : Finset (Fin (propAlloc initMass K m))).card =
      propAlloc initMass K m := by
    simp
  rw [← hcard]
  exact hbij

/-- Rounding bound per market for deterministic proportional initial placement:
`|X_m(0) - K z_m^0| ≤ |M|` for every market `m`. -/
theorem abs_initCount_sub_mul_initMass_le [Fintype M] [DecidableEq M] [Nonempty M]
    (initMass : M → ℝ) (hnn : ∀ m, 0 ≤ initMass m) (hsum : ∑ m : M, initMass m = 1)
    (K : ℕ) (m : M) :
    |(initCount (proportionalInitMarket initMass hnn hsum K) m : ℝ) - (K : ℝ) * initMass m| ≤
      (Fintype.card M : ℝ) := by
  rw [initCount_proportionalInitMarket]
  have hfl_le : ∀ m' : M, (Nat.floor ((K : ℝ) * initMass m') : ℝ) ≤ (K : ℝ) * initMass m' :=
    fun m' ↦ Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (hnn m'))
  have hfl_lt : ∀ m' : M, (K : ℝ) * initMass m' < (Nat.floor ((K : ℝ) * initMass m') : ℝ) + 1 :=
    fun m' ↦ Nat.lt_floor_add_one _
  have hrem_le :
      ((K - ∑ m' : M, Nat.floor ((K : ℝ) * initMass m') : ℕ) : ℝ) ≤ (Fintype.card M : ℝ) := by
    rw [Nat.cast_sub (sum_floor_mul_initMass_le hnn hsum K), Nat.cast_sum]
    have hK_eq : (K : ℝ) = ∑ m' : M, (K : ℝ) * initMass m' := by
      rw [← Finset.mul_sum, hsum, mul_one]
    have hdiff :
        (K : ℝ) - ∑ m' : M, (Nat.floor ((K : ℝ) * initMass m') : ℝ) =
          ∑ m' : M, ((K : ℝ) * initMass m' - (Nat.floor ((K : ℝ) * initMass m') : ℝ)) := by
      rw [Finset.sum_sub_distrib, ← hK_eq]
    rw [hdiff]
    calc
      (∑ m' : M, ((K : ℝ) * initMass m' - (Nat.floor ((K : ℝ) * initMass m') : ℝ))) ≤
          ∑ _m' : M, (1 : ℝ) :=
        Finset.sum_le_sum fun m' _ ↦ by linarith [hfl_lt m']
      _ = (Fintype.card M : ℝ) := by simp
  have hcard_ge : (1 : ℝ) ≤ (Fintype.card M : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := M)
  simp only [propAlloc]
  split_ifs
  · push_cast
    have hrem_nn :
        (0 : ℝ) ≤ ((K - ∑ m' : M, Nat.floor ((K : ℝ) * initMass m') : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith [hfl_le m, hfl_lt m]
  · simp only [add_zero]
    rw [abs_le]
    constructor <;> linarith [hfl_le m, hfl_lt m]

/-- Total `L¹` initial rounding error of deterministic proportional placement:
`∑_m |X_m(0) - K z_m^0| ≤ 2 |M|`. -/
theorem sum_abs_initCount_sub_le [Fintype M] [DecidableEq M] [Nonempty M]
    (initMass : M → ℝ) (hnn : ∀ m, 0 ≤ initMass m) (hsum : ∑ m : M, initMass m = 1) (K : ℕ) :
    (∑ m : M,
        |(initCount (proportionalInitMarket initMass hnn hsum K) m : ℝ) -
          (K : ℝ) * initMass m|) ≤
      2 * (Fintype.card M : ℝ) := by
  have hfl_le : ∀ m' : M, (Nat.floor ((K : ℝ) * initMass m') : ℝ) ≤ (K : ℝ) * initMass m' :=
    fun m' ↦ Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (hnn m'))
  have hfl_lt : ∀ m' : M, (K : ℝ) * initMass m' < (Nat.floor ((K : ℝ) * initMass m') : ℝ) + 1 :=
    fun m' ↦ Nat.lt_floor_add_one _
  let m0 : M := Classical.arbitrary M
  have hpoint :
      ∀ m : M,
        |(initCount (proportionalInitMarket initMass hnn hsum K) m : ℝ) -
            (K : ℝ) * initMass m| ≤
          (1 : ℝ) + if m = m0 then (Fintype.card M : ℝ) else 0 := by
    intro m
    by_cases hm : m = m0
    · subst hm
      have h := abs_initCount_sub_mul_initMass_le initMass hnn hsum K m0
      simp only [ite_true]
      linarith
    · rw [initCount_proportionalInitMarket]
      have hne : m ≠ Classical.arbitrary M := hm
      simp only [propAlloc, hne, ite_false, add_zero, hm]
      rw [abs_le]
      constructor <;> linarith [hfl_le m, hfl_lt m]
  calc
    (∑ m : M,
        |(initCount (proportionalInitMarket initMass hnn hsum K) m : ℝ) -
          (K : ℝ) * initMass m|) ≤
        ∑ m : M, ((1 : ℝ) + if m = m0 then (Fintype.card M : ℝ) else 0) :=
      Finset.sum_le_sum fun m _ ↦ hpoint m
    _ = (Fintype.card M : ℝ) + (Fintype.card M : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ m0]
      simp
    _ = 2 * (Fintype.card M : ℝ) := by ring

end ProportionalInitPlacement

end Papers.arxiv_2607_16891

end
