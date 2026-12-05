module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Coester, Alex Turoczy,
   "Primal-Dual Online Algorithms for the Parking Permit Problem", arXiv:2607.08262,
   https://arxiv.org/abs/2607.08262. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Parking Permit Problem

This module formalizes the mathematical setup of Section 1.3 (Preliminaries) and Section 3.2
(Laminar Parking Permit Problem) of Christian Coester and Alex Turoczy,
*Primal-Dual Online Algorithms for the Parking Permit Problem* (`arXiv:2607.08262`).

## Main definitions

* `PermitSpec`: catalog of `K` permit types with positive integer durations `D_k` and positive
  real costs `C_k`.
* `LaminarPermitSpec`: permit catalog where `D_k ∣ D_{k+1}` for all consecutive permit types.
* `IsIntegralFeasible`, `IsFracFeasible`, `IsDualFeasible`: primal integer (Eq. 1), primal
  fractional (Eq. 2), and dual packing (Eq. 3) feasibility predicates.
* `optInt`, `optFrac`, `optLaminarInt`, `optLaminarFrac`: optimal offline costs.
* `DetOnlineAlg`, `FracOnlineAlg`, `LaminarFracOnlineAlg`, `RandOnlineAlg`: deterministic,
  fractional, laminar fractional, and randomized online algorithm models.
* `IsDetCompetitive`, `IsFracCompetitive`, `IsLaminarFracCompetitive`, `IsRandCompetitive`:
  problem-level competitiveness predicates for a fixed number of permit types `K`.

## Main results

* `weak_duality`, `dualObj_le_optFrac`, `dualObj_le_optInt`: weak LP duality between the
  fractional covering primal (Eq. 2) and dual packing program (Eq. 3).
* `optInt_append_le`, `optLaminarInt_append_le`, `optInt_le_single_permit`: structural upper
  bounds on offline optima used throughout the competitive analyses.
-/

open scoped BigOperators ENNReal

public section

namespace Papers.arxiv_2607_08262

/-! ### Permit catalogs -/

/-- A catalog of `K` parking permit types, each with positive integer duration `D_k` and positive
real cost `C_k`. -/
@[ext]
structure PermitSpec (K : ℕ) where
  /-- Duration `D_k ∈ ℤ_{> 0}` of permit type `k`. -/
  duration : Fin K → ℕ
  /-- Cost `C_k ∈ ℝ_{> 0}` of permit type `k`. -/
  cost : Fin K → ℝ
  /-- Every permit lasts at least one day. -/
  duration_pos : ∀ k, 0 < duration k
  /-- Every permit has strictly positive cost. -/
  cost_pos : ∀ k, 0 < cost k

/-- A laminar permit catalog, where `D_k ∣ D_{k+1}` for every `k + 1 < K`. -/
@[ext]
structure LaminarPermitSpec (K : ℕ) extends PermitSpec K where
  /-- Each permit duration divides the next permit duration. -/
  dvd_succ : ∀ (k : Fin K) (hk : k.val + 1 < K), duration k ∣ duration ⟨k.val + 1, hk⟩

/-- In a laminar permit catalog, `duration k₁ ∣ duration k₂` whenever `k₁ ≤ k₂`. -/
theorem LaminarPermitSpec.duration_dvd_of_le {K : ℕ} (spec : LaminarPermitSpec K)
    {k₁ k₂ : Fin K} (h : k₁.val ≤ k₂.val) : spec.duration k₁ ∣ spec.duration k₂ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  induction d generalizing k₂ with
  | zero =>
    have hk : k₁ = k₂ := Fin.ext (by omega)
    subst hk
    exact dvd_refl _
  | succ d ih =>
    have hk₂ : k₂.val < K := k₂.isLt
    have hlt : k₁.val + d < K := by omega
    have hlt' : k₁.val + d + 1 < K := by omega
    have hprev := ih (k₂ := ⟨k₁.val + d, hlt⟩) (by dsimp only; omega) rfl
    have hstep := spec.dvd_succ ⟨k₁.val + d, hlt⟩ hlt'
    have hEq : (⟨k₁.val + d + 1, hlt'⟩ : Fin K) = k₂ := Fin.ext (by dsimp only; omega)
    rw [hEq] at hstep
    exact dvd_trans hprev hstep

/-! ### Rain indicator and interval coverage -/

/-- Real indicator value of a day's rain status (`1` if rainy, `0` otherwise). -/
def rainVal (b : Bool) : ℝ := if b then 1 else 0

@[simp]
theorem rainVal_true : rainVal true = 1 := by
  unfold rainVal; rfl

@[simp]
theorem rainVal_false : rainVal false = 0 := by
  unfold rainVal; rfl

theorem rainVal_nonneg (b : Bool) : 0 ≤ rainVal b := by
  cases b <;> simp

theorem rainVal_le_one (b : Bool) : rainVal b ≤ 1 := by
  cases b <;> simp

/-- A permit of type `k` purchased on day `s` covers day `t` iff `s ≤ t < s + D_k`. -/
def covers {K : ℕ} (spec : PermitSpec K) (k : Fin K) (s t : ℕ) : Prop :=
  s ≤ t ∧ t < s + spec.duration k

instance instDecidableCovers {K : ℕ} (spec : PermitSpec K) (k : Fin K) (s t : ℕ) :
    Decidable (covers spec k s t) :=
  inferInstanceAs (Decidable (s ≤ t ∧ t < s + spec.duration k))

theorem covers_iff {K : ℕ} (spec : PermitSpec K) (k : Fin K) (s t : ℕ) :
    covers spec k s t ↔ s ≤ t ∧ t < s + spec.duration k :=
  Iff.rfl

theorem covers_self {K : ℕ} (spec : PermitSpec K) (k : Fin K) (t : ℕ) :
    covers spec k t t :=
  ⟨le_rfl, Nat.lt_add_of_pos_right (spec.duration_pos k)⟩

theorem covers_le {K : ℕ} {spec : PermitSpec K} {k : Fin K} {s t : ℕ}
    (h : covers spec k s t) : s ≤ t := h.1

theorem covers_lt {K : ℕ} {spec : PermitSpec K} {k : Fin K} {s t : ℕ}
    (h : covers spec k s t) : t < s + spec.duration k := h.2

/-- Total fractional mass of permits of type `k` covering day `t`. -/
def permitCoverage {K T : ℕ} (spec : PermitSpec K) (x : Fin T → Fin K → ℝ)
    (k : Fin K) (t : Fin T) : ℝ :=
  ∑ s : Fin T, if covers spec k s.val t.val then x s k else 0

theorem permitCoverage_eq {K T : ℕ} (spec : PermitSpec K) (x : Fin T → Fin K → ℝ)
    (k : Fin K) (t : Fin T) :
    permitCoverage spec x k t = ∑ s : Fin T, if covers spec k s.val t.val then x s k else 0 := by
  rfl

/-- Total fractional mass of all permits covering day `t`. -/
def dayCoverage {K T : ℕ} (spec : PermitSpec K) (x : Fin T → Fin K → ℝ) (t : Fin T) : ℝ :=
  ∑ k : Fin K, permitCoverage spec x k t

theorem dayCoverage_eq {K T : ℕ} (spec : PermitSpec K) (x : Fin T → Fin K → ℝ) (t : Fin T) :
    dayCoverage spec x t = ∑ k : Fin K, permitCoverage spec x k t := by
  rfl

/-- Coercion from an integral purchase schedule to a fractional one. -/
def intToReal {K T : ℕ} (x : Fin T → Fin K → ℕ) : Fin T → Fin K → ℝ :=
  fun t k => (x t k : ℝ)

theorem intToReal_apply {K T : ℕ} (x : Fin T → Fin K → ℕ) (t : Fin T) (k : Fin K) :
    intToReal x t k = (x t k : ℝ) := by
  unfold intToReal; rfl

theorem permitCoverage_nonneg {K T : ℕ} (spec : PermitSpec K) {x : Fin T → Fin K → ℝ}
    (hx : ∀ t k, 0 ≤ x t k) (k : Fin K) (t : Fin T) :
    0 ≤ permitCoverage spec x k t := by
  rw [permitCoverage_eq]
  refine Finset.sum_nonneg fun s _ => ?_
  split_ifs
  · exact hx s k
  · exact le_rfl

theorem dayCoverage_nonneg {K T : ℕ} (spec : PermitSpec K) {x : Fin T → Fin K → ℝ}
    (hx : ∀ t k, 0 ≤ x t k) (t : Fin T) :
    0 ≤ dayCoverage spec x t :=
  Finset.sum_nonneg fun k _ => permitCoverage_nonneg spec hx k t

theorem permitCoverage_mono {K T : ℕ} (spec : PermitSpec K) {x y : Fin T → Fin K → ℝ}
    (h : ∀ s k, x s k ≤ y s k) (k : Fin K) (t : Fin T) :
    permitCoverage spec x k t ≤ permitCoverage spec y k t := by
  rw [permitCoverage_eq, permitCoverage_eq]
  refine Finset.sum_le_sum fun s _ => ?_
  split_ifs
  · exact h s k
  · exact le_rfl

theorem dayCoverage_mono {K T : ℕ} (spec : PermitSpec K) {x y : Fin T → Fin K → ℝ}
    (h : ∀ s k, x s k ≤ y s k) (t : Fin T) :
    dayCoverage spec x t ≤ dayCoverage spec y t :=
  Finset.sum_le_sum fun k _ => permitCoverage_mono spec h k t

/-! ### Primal and dual linear programs -/

/-- Objective value `∑_t ∑_k C_k x_{k,t}` of a fractional PPP solution. -/
def fracCost {K T : ℕ} (spec : PermitSpec K) (x : Fin T → Fin K → ℝ) : ℝ :=
  ∑ t : Fin T, ∑ k : Fin K, spec.cost k * x t k

theorem fracCost_eq {K T : ℕ} (spec : PermitSpec K) (x : Fin T → Fin K → ℝ) :
    fracCost spec x = ∑ t : Fin T, ∑ k : Fin K, spec.cost k * x t k := by
  rfl

/-- Objective value `∑_t ∑_k C_k x_{k,t}` of an integral PPP solution. -/
def integralCost {K T : ℕ} (spec : PermitSpec K) (x : Fin T → Fin K → ℕ) : ℝ :=
  fracCost spec (intToReal x)

theorem integralCost_eq {K T : ℕ} (spec : PermitSpec K) (x : Fin T → Fin K → ℕ) :
    integralCost spec x = ∑ t : Fin T, ∑ k : Fin K, spec.cost k * (x t k : ℝ) := by
  rfl

theorem fracCost_nonneg {K T : ℕ} (spec : PermitSpec K) {x : Fin T → Fin K → ℝ}
    (hx : ∀ t k, 0 ≤ x t k) : 0 ≤ fracCost spec x := by
  rw [fracCost_eq]
  exact Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg (le_of_lt (spec.cost_pos k)) (hx t k)

theorem integralCost_nonneg {K T : ℕ} (spec : PermitSpec K) (x : Fin T → Fin K → ℕ) :
    0 ≤ integralCost spec x :=
  fracCost_nonneg spec (fun t k => Nat.cast_nonneg (x t k))

theorem fracCost_le_of_le {K T : ℕ} (spec : PermitSpec K) {x y : Fin T → Fin K → ℝ}
    (h : ∀ t k, x t k ≤ y t k) : fracCost spec x ≤ fracCost spec y := by
  rw [fracCost_eq, fracCost_eq]
  exact Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (h t k) (le_of_lt (spec.cost_pos k))

theorem fracCost_zero {K T : ℕ} (spec : PermitSpec K) :
    fracCost spec (fun (_ : Fin T) (_ : Fin K) => (0 : ℝ)) = 0 := by
  simp [fracCost_eq]

theorem integralCost_zero {K T : ℕ} (spec : PermitSpec K) :
    integralCost spec (fun (_ : Fin T) (_ : Fin K) => (0 : ℕ)) = 0 := by
  simp [integralCost_eq]

/-- Feasibility of a fractional solution to the covering LP (Eq. 2). -/
def IsFracFeasible {K : ℕ} (spec : PermitSpec K) (σ : List Bool)
    (x : Fin σ.length → Fin K → ℝ) : Prop :=
  (∀ t k, 0 ≤ x t k) ∧ (∀ t : Fin σ.length, rainVal σ[t] ≤ dayCoverage spec x t)

theorem isFracFeasible_iff {K : ℕ} (spec : PermitSpec K) (σ : List Bool)
    (x : Fin σ.length → Fin K → ℝ) :
    IsFracFeasible spec σ x ↔
      (∀ t k, 0 ≤ x t k) ∧ (∀ t : Fin σ.length, rainVal σ[t] ≤ dayCoverage spec x t) :=
  Iff.rfl

/-- Feasibility of an integral solution to the PPP integer program (Eq. 1). -/
def IsIntegralFeasible {K : ℕ} (spec : PermitSpec K) (σ : List Bool)
    (x : Fin σ.length → Fin K → ℕ) : Prop :=
  ∀ t : Fin σ.length, σ[t] = true →
    ∃ k : Fin K, ∃ s : Fin σ.length, covers spec k s.val t.val ∧ 0 < x s k

theorem isIntegralFeasible_iff {K : ℕ} (spec : PermitSpec K) (σ : List Bool)
    (x : Fin σ.length → Fin K → ℕ) :
    IsIntegralFeasible spec σ x ↔
      ∀ t : Fin σ.length, σ[t] = true →
        ∃ k : Fin K, ∃ s : Fin σ.length, covers spec k s.val t.val ∧ 0 < x s k :=
  Iff.rfl

/-- Equivalence between combinatorial integral feasibility and LP feasibility of `intToReal x`. -/
theorem isFracFeasible_intToReal_iff {K : ℕ} (spec : PermitSpec K) (σ : List Bool)
    (x : Fin σ.length → Fin K → ℕ) :
    IsFracFeasible spec σ (intToReal x) ↔ IsIntegralFeasible spec σ x := by
  constructor
  · rintro ⟨_, hcov⟩ t ht
    have h1 : (1 : ℝ) ≤ dayCoverage spec (intToReal x) t := by
      simpa [ht] using hcov t
    by_contra hnone
    push Not at hnone
    have hzero : dayCoverage spec (intToReal x) t = 0 := by
      rw [dayCoverage_eq]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [permitCoverage_eq]
      refine Finset.sum_eq_zero fun s _ => ?_
      split_ifs with hcs
      · have hxz : x s k = 0 := Nat.eq_zero_of_le_zero (hnone k s hcs)
        simp [intToReal_apply, hxz]
      · rfl
    linarith
  · intro hint
    refine ⟨fun t k => Nat.cast_nonneg (x t k), fun t => ?_⟩
    cases hσ : σ[t]
    · simp only [rainVal_false]
      exact dayCoverage_nonneg spec (fun s k => Nat.cast_nonneg (x s k)) t
    · simp only [rainVal_true]
      obtain ⟨k₀, s₀, hcs, hpos⟩ := hint t hσ
      have hterm : (1 : ℝ) ≤ if covers spec k₀ s₀.val t.val then intToReal x s₀ k₀ else 0 := by
        simp only [hcs, ↓reduceIte, intToReal_apply]
        exact_mod_cast hpos
      have hle1 : (if covers spec k₀ s₀.val t.val then intToReal x s₀ k₀ else 0) ≤
          permitCoverage spec (intToReal x) k₀ t := by
        rw [permitCoverage_eq]
        refine Finset.single_le_sum
          (f := fun s : Fin σ.length => if covers spec k₀ s.val t.val then intToReal x s k₀ else 0)
          (fun s _ => ?_) (Finset.mem_univ s₀)
        split_ifs
        · rw [intToReal_apply]
          exact Nat.cast_nonneg _
        · exact le_rfl
      have hle2 : permitCoverage spec (intToReal x) k₀ t ≤
          dayCoverage spec (intToReal x) t := by
        rw [dayCoverage_eq]
        exact Finset.single_le_sum
          (fun k _ => permitCoverage_nonneg spec (fun s j => Nat.cast_nonneg (x s j)) k t)
          (Finset.mem_univ k₀)
      linarith

/-- Support restriction for laminar fractional solutions: `x_{k,t} = 0` unless `D_k ∣ t`. -/
def IsLaminarSolution {K T : ℕ} (spec : PermitSpec K) (x : Fin T → Fin K → ℝ) : Prop :=
  ∀ (t : Fin T) (k : Fin K), ¬ (spec.duration k ∣ t.val) → x t k = 0

theorem isLaminarSolution_iff {K T : ℕ} (spec : PermitSpec K) (x : Fin T → Fin K → ℝ) :
    IsLaminarSolution spec x ↔ ∀ (t : Fin T) (k : Fin K), ¬ (spec.duration k ∣ t.val) → x t k = 0 :=
  Iff.rfl

/-- Support restriction for laminar integral solutions: `x_{k,t} = 0` unless `D_k ∣ t`. -/
def IsLaminarIntegralSolution {K T : ℕ} (spec : PermitSpec K) (x : Fin T → Fin K → ℕ) : Prop :=
  ∀ (t : Fin T) (k : Fin K), ¬ (spec.duration k ∣ t.val) → x t k = 0

/-- Feasibility for fractional Laminar PPP. -/
def IsLaminarFracFeasible {K : ℕ} (spec : PermitSpec K) (σ : List Bool)
    (x : Fin σ.length → Fin K → ℝ) : Prop :=
  IsFracFeasible spec σ x ∧ IsLaminarSolution spec x

theorem isLaminarFracFeasible_iff {K : ℕ} (spec : PermitSpec K) (σ : List Bool)
    (x : Fin σ.length → Fin K → ℝ) :
    IsLaminarFracFeasible spec σ x ↔ IsFracFeasible spec σ x ∧ IsLaminarSolution spec x :=
  Iff.rfl

/-- Feasibility for integral Laminar PPP. -/
def IsLaminarIntegralFeasible {K : ℕ} (spec : PermitSpec K) (σ : List Bool)
    (x : Fin σ.length → Fin K → ℕ) : Prop :=
  IsIntegralFeasible spec σ x ∧ IsLaminarIntegralSolution spec x

theorem isLaminarIntegralFeasible_iff {K : ℕ} (spec : PermitSpec K) (σ : List Bool)
    (x : Fin σ.length → Fin K → ℕ) :
    IsLaminarIntegralFeasible spec σ x ↔
      IsIntegralFeasible spec σ x ∧ IsLaminarIntegralSolution spec x :=
  Iff.rfl

theorem isLaminarFracFeasible_intToReal_iff {K : ℕ} (spec : PermitSpec K) (σ : List Bool)
    (x : Fin σ.length → Fin K → ℕ) :
    IsLaminarFracFeasible spec σ (intToReal x) ↔ IsLaminarIntegralFeasible spec σ x := by
  constructor
  · rintro ⟨hf, hlam⟩
    refine ⟨(isFracFeasible_intToReal_iff spec σ x).mp hf, fun t k hnd => ?_⟩
    have h0 := hlam t k hnd
    rw [intToReal_apply] at h0
    exact_mod_cast h0
  · rintro ⟨hf, hlam⟩
    exact ⟨(isFracFeasible_intToReal_iff spec σ x).mpr hf, fun t k hnd => by
      simp [intToReal_apply, hlam t k hnd]⟩

/-- Sum of dual variables `∑_{s ≤ t < s + D_k} y_t` in the window starting at `s` of length
`D_k`. -/
def dualWindowSum {K T : ℕ} (spec : PermitSpec K) (y : Fin T → ℝ) (k : Fin K) (s : Fin T) : ℝ :=
  ∑ t : Fin T, if covers spec k s.val t.val then y t else 0

theorem dualWindowSum_eq {K T : ℕ} (spec : PermitSpec K) (y : Fin T → ℝ) (k : Fin K) (s : Fin T) :
    dualWindowSum spec y k s = ∑ t : Fin T, if covers spec k s.val t.val then y t else 0 := by
  rfl

/-- Dual packing LP feasibility (Eq. 3). -/
def IsDualFeasible {K : ℕ} (spec : PermitSpec K) {T : ℕ} (y : Fin T → ℝ) : Prop :=
  (∀ t, 0 ≤ y t) ∧ (∀ (s : Fin T) (k : Fin K), dualWindowSum spec y k s ≤ spec.cost k)

theorem isDualFeasible_iff {K : ℕ} (spec : PermitSpec K) {T : ℕ} (y : Fin T → ℝ) :
    IsDualFeasible spec y ↔
      (∀ t, 0 ≤ y t) ∧ (∀ (s : Fin T) (k : Fin K), dualWindowSum spec y k s ≤ spec.cost k) :=
  Iff.rfl

/-- Dual packing LP objective `∑_t σ_t y_t` (Eq. 3). -/
def dualObj (σ : List Bool) (y : Fin σ.length → ℝ) : ℝ :=
  ∑ t : Fin σ.length, rainVal σ[t] * y t

theorem dualObj_eq (σ : List Bool) (y : Fin σ.length → ℝ) :
    dualObj σ y = ∑ t : Fin σ.length, rainVal σ[t] * y t := by
  rfl

/-- Weak LP duality between primal fractional PPP (Eq. 2) and its dual (Eq. 3). -/
theorem weak_duality {K : ℕ} (spec : PermitSpec K) (σ : List Bool)
    {x : Fin σ.length → Fin K → ℝ} {y : Fin σ.length → ℝ}
    (hx : IsFracFeasible spec σ x) (hy : IsDualFeasible spec y) :
    dualObj σ y ≤ fracCost spec x := by
  calc
    dualObj σ y
      = ∑ t : Fin σ.length, rainVal σ[t] * y t := rfl
    _ ≤ ∑ t : Fin σ.length, dayCoverage spec x t * y t := by
        refine Finset.sum_le_sum fun t _ => ?_
        exact mul_le_mul_of_nonneg_right (hx.2 t) (hy.1 t)
    _ = ∑ t : Fin σ.length, ∑ k : Fin K, ∑ s : Fin σ.length,
          if covers spec k s.val t.val then x s k * y t else 0 := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [dayCoverage_eq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [permitCoverage_eq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs <;> ring
    _ = ∑ s : Fin σ.length, ∑ k : Fin K, x s k * dualWindowSum spec y k s := by
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext k
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => ?_
        rw [dualWindowSum_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ s : Fin σ.length, ∑ k : Fin K, spec.cost k * x s k := by
        refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun k _ => ?_
        have hle := mul_le_mul_of_nonneg_left (hy.2 s k) (hx.1 s k)
        linarith
    _ = fracCost spec x := rfl

/-! ### Optimal offline costs -/

/-- Optimal offline integral cost `opt_int(σ)` for PPP. -/
noncomputable def optInt {K : ℕ} (spec : PermitSpec K) (σ : List Bool) : ℝ :=
  sInf { c : ℝ | ∃ x : Fin σ.length → Fin K → ℕ,
    IsIntegralFeasible spec σ x ∧ integralCost spec x = c }

/-- Optimal offline fractional cost `opt_frac(σ)` for PPP. -/
noncomputable def optFrac {K : ℕ} (spec : PermitSpec K) (σ : List Bool) : ℝ :=
  sInf { c : ℝ | ∃ x : Fin σ.length → Fin K → ℝ,
    IsFracFeasible spec σ x ∧ fracCost spec x = c }

/-- Optimal offline integral cost for Laminar PPP. -/
noncomputable def optLaminarInt {K : ℕ} (spec : PermitSpec K) (σ : List Bool) : ℝ :=
  sInf { c : ℝ | ∃ x : Fin σ.length → Fin K → ℕ,
    IsLaminarIntegralFeasible spec σ x ∧ integralCost spec x = c }

/-- Optimal offline fractional cost for Laminar PPP. -/
noncomputable def optLaminarFrac {K : ℕ} (spec : PermitSpec K) (σ : List Bool) : ℝ :=
  sInf { c : ℝ | ∃ x : Fin σ.length → Fin K → ℝ,
    IsLaminarFracFeasible spec σ x ∧ fracCost spec x = c }

/-- Every non-empty permit catalog admits a feasible laminar integral solution on any input. -/
theorem exists_laminarIntegralFeasible {K : ℕ} (hK : 0 < K) (spec : PermitSpec K)
    (σ : List Bool) :
    ∃ x : Fin σ.length → Fin K → ℕ, IsLaminarIntegralFeasible spec σ x := by
  let k₀ : Fin K := ⟨0, hK⟩
  refine ⟨fun t k => if k = k₀ ∧ spec.duration k₀ ∣ t.val then 1 else 0, ?_, ?_⟩
  · intro t _
    let d := spec.duration k₀
    have hd : 0 < d := spec.duration_pos k₀
    have hs_le : (t.val / d) * d ≤ t.val := Nat.div_mul_le_self t.val d
    have hs_lt : (t.val / d) * d < σ.length := lt_of_le_of_lt hs_le t.isLt
    refine ⟨k₀, ⟨(t.val / d) * d, hs_lt⟩, ?_, ?_⟩
    · refine ⟨hs_le, ?_⟩
      change t.val < (t.val / d) * d + d
      have hmod : t.val % d < d := Nat.mod_lt t.val hd
      have hdiv : (t.val / d) * d + t.val % d = t.val := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod t.val d
      omega
    · simp [d]
  · intro t k hnd
    dsimp only
    split_ifs with h
    · exact False.elim (hnd (h.1 ▸ h.2))
    · rfl

theorem exists_integralFeasible {K : ℕ} (hK : 0 < K) (spec : PermitSpec K) (σ : List Bool) :
    ∃ x : Fin σ.length → Fin K → ℕ, IsIntegralFeasible spec σ x :=
  let ⟨x, hx, _⟩ := exists_laminarIntegralFeasible hK spec σ
  ⟨x, hx⟩

theorem exists_laminarFracFeasible {K : ℕ} (hK : 0 < K) (spec : PermitSpec K) (σ : List Bool) :
    ∃ x : Fin σ.length → Fin K → ℝ, IsLaminarFracFeasible spec σ x :=
  let ⟨x, hx⟩ := exists_laminarIntegralFeasible hK spec σ
  ⟨intToReal x, (isLaminarFracFeasible_intToReal_iff spec σ x).mpr hx⟩

theorem exists_fracFeasible {K : ℕ} (hK : 0 < K) (spec : PermitSpec K) (σ : List Bool) :
    ∃ x : Fin σ.length → Fin K → ℝ, IsFracFeasible spec σ x :=
  let ⟨x, hx, _⟩ := exists_laminarFracFeasible hK spec σ
  ⟨x, hx⟩

private theorem bddBelow_intCosts {K : ℕ} (spec : PermitSpec K) (σ : List Bool) :
    BddBelow { c : ℝ | ∃ x : Fin σ.length → Fin K → ℕ,
      IsIntegralFeasible spec σ x ∧ integralCost spec x = c } :=
  ⟨0, by rintro c ⟨x, _, rfl⟩; exact integralCost_nonneg spec x⟩

private theorem bddBelow_fracCosts {K : ℕ} (spec : PermitSpec K) (σ : List Bool) :
    BddBelow { c : ℝ | ∃ x : Fin σ.length → Fin K → ℝ,
      IsFracFeasible spec σ x ∧ fracCost spec x = c } :=
  ⟨0, by rintro c ⟨x, hx, rfl⟩; exact fracCost_nonneg spec hx.1⟩

private theorem bddBelow_laminarIntCosts {K : ℕ} (spec : PermitSpec K) (σ : List Bool) :
    BddBelow { c : ℝ | ∃ x : Fin σ.length → Fin K → ℕ,
      IsLaminarIntegralFeasible spec σ x ∧ integralCost spec x = c } :=
  ⟨0, by rintro c ⟨x, _, rfl⟩; exact integralCost_nonneg spec x⟩

private theorem bddBelow_laminarFracCosts {K : ℕ} (spec : PermitSpec K) (σ : List Bool) :
    BddBelow { c : ℝ | ∃ x : Fin σ.length → Fin K → ℝ,
      IsLaminarFracFeasible spec σ x ∧ fracCost spec x = c } :=
  ⟨0, by rintro c ⟨x, hx, rfl⟩; exact fracCost_nonneg spec hx.1.1⟩

theorem optInt_nonneg {K : ℕ} (hK : 0 < K) (spec : PermitSpec K) (σ : List Bool) :
    0 ≤ optInt spec σ := by
  obtain ⟨x, hx⟩ := exists_integralFeasible hK spec σ
  exact le_csInf ⟨integralCost spec x, x, hx, rfl⟩
    (by rintro c ⟨y, _, rfl⟩; exact integralCost_nonneg spec y)

theorem optFrac_nonneg {K : ℕ} (hK : 0 < K) (spec : PermitSpec K) (σ : List Bool) :
    0 ≤ optFrac spec σ := by
  obtain ⟨x, hx⟩ := exists_fracFeasible hK spec σ
  exact le_csInf ⟨fracCost spec x, x, hx, rfl⟩
    (by rintro c ⟨y, hy, rfl⟩; exact fracCost_nonneg spec hy.1)

theorem optLaminarInt_nonneg {K : ℕ} (hK : 0 < K) (spec : PermitSpec K) (σ : List Bool) :
    0 ≤ optLaminarInt spec σ := by
  obtain ⟨x, hx⟩ := exists_laminarIntegralFeasible hK spec σ
  exact le_csInf ⟨integralCost spec x, x, hx, rfl⟩
    (by rintro c ⟨y, _, rfl⟩; exact integralCost_nonneg spec y)

theorem optLaminarFrac_nonneg {K : ℕ} (hK : 0 < K) (spec : PermitSpec K) (σ : List Bool) :
    0 ≤ optLaminarFrac spec σ := by
  obtain ⟨x, hx⟩ := exists_laminarFracFeasible hK spec σ
  exact le_csInf ⟨fracCost spec x, x, hx, rfl⟩
    (by rintro c ⟨y, hy, rfl⟩; exact fracCost_nonneg spec hy.1.1)

theorem optInt_le_of_feasible {K : ℕ} (spec : PermitSpec K) {σ : List Bool}
    {x : Fin σ.length → Fin K → ℕ} (hx : IsIntegralFeasible spec σ x) :
    optInt spec σ ≤ integralCost spec x :=
  csInf_le (bddBelow_intCosts spec σ) ⟨x, hx, rfl⟩

theorem optFrac_le_of_feasible {K : ℕ} (spec : PermitSpec K) {σ : List Bool}
    {x : Fin σ.length → Fin K → ℝ} (hx : IsFracFeasible spec σ x) :
    optFrac spec σ ≤ fracCost spec x :=
  csInf_le (bddBelow_fracCosts spec σ) ⟨x, hx, rfl⟩

theorem optLaminarInt_le_of_feasible {K : ℕ} (spec : PermitSpec K) {σ : List Bool}
    {x : Fin σ.length → Fin K → ℕ} (hx : IsLaminarIntegralFeasible spec σ x) :
    optLaminarInt spec σ ≤ integralCost spec x :=
  csInf_le (bddBelow_laminarIntCosts spec σ) ⟨x, hx, rfl⟩

theorem optLaminarFrac_le_of_feasible {K : ℕ} (spec : PermitSpec K) {σ : List Bool}
    {x : Fin σ.length → Fin K → ℝ} (hx : IsLaminarFracFeasible spec σ x) :
    optLaminarFrac spec σ ≤ fracCost spec x :=
  csInf_le (bddBelow_laminarFracCosts spec σ) ⟨x, hx, rfl⟩

theorem le_optInt_of_forall {K : ℕ} (hK : 0 < K) (spec : PermitSpec K) {σ : List Bool} {b : ℝ}
    (hb : ∀ x, IsIntegralFeasible spec σ x → b ≤ integralCost spec x) :
    b ≤ optInt spec σ := by
  obtain ⟨x, hx⟩ := exists_integralFeasible hK spec σ
  exact le_csInf ⟨integralCost spec x, x, hx, rfl⟩ (by rintro c ⟨y, hy, rfl⟩; exact hb y hy)

theorem le_optFrac_of_forall {K : ℕ} (hK : 0 < K) (spec : PermitSpec K) {σ : List Bool} {b : ℝ}
    (hb : ∀ x, IsFracFeasible spec σ x → b ≤ fracCost spec x) :
    b ≤ optFrac spec σ := by
  obtain ⟨x, hx⟩ := exists_fracFeasible hK spec σ
  exact le_csInf ⟨fracCost spec x, x, hx, rfl⟩ (by rintro c ⟨y, hy, rfl⟩; exact hb y hy)

theorem le_optLaminarInt_of_forall {K : ℕ} (hK : 0 < K) (spec : PermitSpec K) {σ : List Bool}
    {b : ℝ} (hb : ∀ x, IsLaminarIntegralFeasible spec σ x → b ≤ integralCost spec x) :
    b ≤ optLaminarInt spec σ := by
  obtain ⟨x, hx⟩ := exists_laminarIntegralFeasible hK spec σ
  exact le_csInf ⟨integralCost spec x, x, hx, rfl⟩ (by rintro c ⟨y, hy, rfl⟩; exact hb y hy)

theorem le_optLaminarFrac_of_forall {K : ℕ} (hK : 0 < K) (spec : PermitSpec K) {σ : List Bool}
    {b : ℝ} (hb : ∀ x, IsLaminarFracFeasible spec σ x → b ≤ fracCost spec x) :
    b ≤ optLaminarFrac spec σ := by
  obtain ⟨x, hx⟩ := exists_laminarFracFeasible hK spec σ
  exact le_csInf ⟨fracCost spec x, x, hx, rfl⟩ (by rintro c ⟨y, hy, rfl⟩; exact hb y hy)

theorem optFrac_le_optInt {K : ℕ} (hK : 0 < K) (spec : PermitSpec K) (σ : List Bool) :
    optFrac spec σ ≤ optInt spec σ :=
  le_optInt_of_forall hK spec fun x hx =>
    optFrac_le_of_feasible spec ((isFracFeasible_intToReal_iff spec σ x).mpr hx)

theorem optLaminarFrac_le_optLaminarInt {K : ℕ} (hK : 0 < K) (spec : PermitSpec K)
    (σ : List Bool) :
    optLaminarFrac spec σ ≤ optLaminarInt spec σ :=
  le_optLaminarInt_of_forall hK spec fun x hx =>
    optLaminarFrac_le_of_feasible spec ((isLaminarFracFeasible_intToReal_iff spec σ x).mpr hx)

theorem optFrac_le_optLaminarFrac {K : ℕ} (hK : 0 < K) (spec : PermitSpec K) (σ : List Bool) :
    optFrac spec σ ≤ optLaminarFrac spec σ :=
  le_optLaminarFrac_of_forall hK spec fun _ hx => optFrac_le_of_feasible spec hx.1

theorem optInt_le_optLaminarInt {K : ℕ} (hK : 0 < K) (spec : PermitSpec K) (σ : List Bool) :
    optInt spec σ ≤ optLaminarInt spec σ :=
  le_optLaminarInt_of_forall hK spec fun _ hx => optInt_le_of_feasible spec hx.1

theorem dualObj_le_optFrac {K : ℕ} (hK : 0 < K) (spec : PermitSpec K) {σ : List Bool}
    {y : Fin σ.length → ℝ} (hy : IsDualFeasible spec y) :
    dualObj σ y ≤ optFrac spec σ :=
  le_optFrac_of_forall hK spec fun _ hx => weak_duality spec σ hx hy

theorem dualObj_le_optInt {K : ℕ} (hK : 0 < K) (spec : PermitSpec K) {σ : List Bool}
    {y : Fin σ.length → ℝ} (hy : IsDualFeasible spec y) :
    dualObj σ y ≤ optInt spec σ :=
  le_trans (dualObj_le_optFrac hK spec hy) (optFrac_le_optInt hK spec σ)

/-- Buying a single permit of type `k` on day `0` covers any sequence of length `≤ D_k`. -/
theorem optLaminarInt_le_single_permit {K : ℕ} (spec : PermitSpec K) (σ : List Bool)
    (k : Fin K) (hlen : σ.length ≤ spec.duration k) :
    optLaminarInt spec σ ≤ spec.cost k := by
  by_cases h0 : σ.length = 0
  · let x : Fin σ.length → Fin K → ℕ := fun t => Fin.elim0 (h0 ▸ t)
    have hx : IsLaminarIntegralFeasible spec σ x :=
      ⟨fun t => Fin.elim0 (h0 ▸ t), fun t => Fin.elim0 (h0 ▸ t)⟩
    have hcost : integralCost spec x = 0 := by
      rw [integralCost_eq]
      refine Finset.sum_eq_zero fun t _ => Fin.elim0 (h0 ▸ t)
    calc optLaminarInt spec σ ≤ integralCost spec x := optLaminarInt_le_of_feasible spec hx
      _ = 0 := hcost
      _ ≤ spec.cost k := le_of_lt (spec.cost_pos k)
  · have hpos : 0 < σ.length := Nat.pos_of_ne_zero h0
    let x : Fin σ.length → Fin K → ℕ := fun t j => if t.val = 0 ∧ j = k then 1 else 0
    have hx : IsLaminarIntegralFeasible spec σ x := by
      refine ⟨fun t _ => ⟨k, ⟨0, hpos⟩, ⟨Nat.zero_le _, by omega⟩, by simp [x]⟩, ?_⟩
      intro t j hnd
      dsimp only [x]
      split_ifs with h
      · exact False.elim (hnd (h.1 ▸ dvd_zero _))
      · rfl
    have hcost : integralCost spec x = spec.cost k := by
      rw [integralCost_eq]
      rw [Finset.sum_eq_single ⟨0, hpos⟩]
      · rw [Finset.sum_eq_single k]
        · simp [x]
        · intro j _ hjk
          simp [x, hjk]
        · intro hk; exact False.elim (hk (Finset.mem_univ k))
      · intro t _ ht
        refine Finset.sum_eq_zero fun j _ => ?_
        have ht0 : t.val ≠ 0 := fun h => ht (Fin.ext h)
        simp [x, ht0]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    calc optLaminarInt spec σ ≤ integralCost spec x := optLaminarInt_le_of_feasible spec hx
      _ = spec.cost k := hcost

theorem optInt_le_single_permit {K : ℕ} (hK : 0 < K) (spec : PermitSpec K) (σ : List Bool)
    (k : Fin K) (hlen : σ.length ≤ spec.duration k) :
    optInt spec σ ≤ spec.cost k :=
  le_trans (optInt_le_optLaminarInt hK spec σ) (optLaminarInt_le_single_permit spec σ k hlen)

/-- If a sequence has at least one rainy day and `c ≤ C_k` for all `k`, then `c ≤ optFrac`. -/
theorem le_optFrac_of_rainy {K : ℕ} (hK : 0 < K) (spec : PermitSpec K) {σ : List Bool}
    {t₀ : Fin σ.length} (ht₀ : σ[t₀] = true) {c : ℝ} (hc : ∀ k, c ≤ spec.cost k) :
    c ≤ optFrac spec σ := by
  refine le_optFrac_of_forall hK spec fun x hx => ?_
  have hcov : 1 ≤ dayCoverage spec x t₀ := by
    simpa [ht₀] using hx.2 t₀
  have hle : c * dayCoverage spec x t₀ ≤ fracCost spec x := by
    rw [dayCoverage_eq, Finset.mul_sum, fracCost_eq, Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [permitCoverage_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    split_ifs
    · exact mul_le_mul_of_nonneg_right (hc k) (hx.1 s k)
    · rw [mul_zero]
      exact mul_nonneg (le_of_lt (spec.cost_pos k)) (hx.1 s k)
  by_cases hc0 : 0 ≤ c
  · nlinarith
  · exact le_trans (le_of_lt (not_le.mp hc0)) (fracCost_nonneg spec hx.1)

/-- Concatenation of two fractional solutions on `σ₁` and `σ₂`. -/
private def appendSol {K T₁ T₂ : ℕ} (x₁ : Fin T₁ → Fin K → ℝ) (x₂ : Fin T₂ → Fin K → ℝ) :
    Fin (T₁ + T₂) → Fin K → ℝ :=
  fun t k =>
    if h : t.val < T₁ then x₁ ⟨t.val, h⟩ k
    else x₂ ⟨t.val - T₁, by omega⟩ k

private theorem fracCost_appendSol {K T₁ T₂ : ℕ} (spec : PermitSpec K)
    (x₁ : Fin T₁ → Fin K → ℝ) (x₂ : Fin T₂ → Fin K → ℝ) :
    fracCost spec (appendSol x₁ x₂) = fracCost spec x₁ + fracCost spec x₂ := by
  rw [fracCost_eq, fracCost_eq, fracCost_eq, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => ?_
    simp [appendSol, t.isLt]
  · refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => ?_
    have hnot : ¬ (T₁ + t.val < T₁) := by omega
    simp [appendSol, hnot]

/-- Concatenation of two integral solutions on `σ₁` and `σ₂`. -/
private def appendIntSol {K T₁ T₂ : ℕ} (x₁ : Fin T₁ → Fin K → ℕ) (x₂ : Fin T₂ → Fin K → ℕ) :
    Fin (T₁ + T₂) → Fin K → ℕ :=
  fun t k =>
    if h : t.val < T₁ then x₁ ⟨t.val, h⟩ k
    else x₂ ⟨t.val - T₁, by omega⟩ k

private theorem integralCost_appendIntSol {K T₁ T₂ : ℕ} (spec : PermitSpec K)
    (x₁ : Fin T₁ → Fin K → ℕ) (x₂ : Fin T₂ → Fin K → ℕ) :
    integralCost spec (appendIntSol x₁ x₂) = integralCost spec x₁ + integralCost spec x₂ := by
  have h : intToReal (appendIntSol x₁ x₂) = appendSol (intToReal x₁) (intToReal x₂) := by
    funext t k
    unfold intToReal appendIntSol appendSol
    split_ifs <;> rfl
  rw [integralCost, h, fracCost_appendSol]
  rfl

/-- Subadditivity of `optInt` under concatenation of rain sequences. -/
theorem optInt_append_le {K : ℕ} (hK : 0 < K) (spec : PermitSpec K) (σ₁ σ₂ : List Bool) :
    optInt spec (σ₁ ++ σ₂) ≤ optInt spec σ₁ + optInt spec σ₂ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hne₁ : { c : ℝ | ∃ x : Fin σ₁.length → Fin K → ℕ,
      IsIntegralFeasible spec σ₁ x ∧ integralCost spec x = c }.Nonempty := by
    obtain ⟨x, hx⟩ := exists_integralFeasible hK spec σ₁
    exact ⟨integralCost spec x, x, hx, rfl⟩
  have hne₂ : { c : ℝ | ∃ x : Fin σ₂.length → Fin K → ℕ,
      IsIntegralFeasible spec σ₂ x ∧ integralCost spec x = c }.Nonempty := by
    obtain ⟨x, hx⟩ := exists_integralFeasible hK spec σ₂
    exact ⟨integralCost spec x, x, hx, rfl⟩
  obtain ⟨c₁, ⟨x₁, hx₁, rfl⟩, hc₁⟩ := Real.lt_sInf_add_pos hne₁ (half_pos hε)
  obtain ⟨c₂, ⟨x₂, hx₂, rfl⟩, hc₂⟩ := Real.lt_sInf_add_pos hne₂ (half_pos hε)
  let x : Fin (σ₁ ++ σ₂).length → Fin K → ℕ :=
    fun t => appendIntSol x₁ x₂ (t.cast List.length_append)
  have hfeas : IsIntegralFeasible spec (σ₁ ++ σ₂) x := by
    intro t ht
    have htlt : t.val < σ₁.length + σ₂.length := by simpa [List.length_append] using t.isLt
    by_cases hlt : t.val < σ₁.length
    · have ht₁ : σ₁[t.val]'hlt = true := by
        simpa [List.getElem_append_left hlt] using ht
      obtain ⟨k, s, hcov, hpos⟩ := hx₁ ⟨t.val, hlt⟩ ht₁
      refine ⟨k, ⟨s.val, by rw [List.length_append]; omega⟩, hcov, ?_⟩
      simpa [x, appendIntSol, s.isLt] using hpos
    · have hge : σ₁.length ≤ t.val := Nat.le_of_not_lt hlt
      have hlt₂ : t.val - σ₁.length < σ₂.length := by omega
      have ht₂ : σ₂[t.val - σ₁.length]'hlt₂ = true := by
        simpa [List.getElem_append_right hge] using ht
      obtain ⟨k, s, hcov, hpos⟩ := hx₂ ⟨t.val - σ₁.length, hlt₂⟩ ht₂
      refine ⟨k, ⟨σ₁.length + s.val, by rw [List.length_append]; omega⟩, ?_, ?_⟩
      · have h1 : s.val ≤ t.val - σ₁.length := hcov.1
        have h2 : t.val - σ₁.length < s.val + spec.duration k := hcov.2
        exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      · have hnot : ¬ (σ₁.length + s.val < σ₁.length) := by omega
        simpa [x, appendIntSol, hnot] using hpos
  have hcost : integralCost spec x = integralCost spec x₁ + integralCost spec x₂ := by
    have heq : integralCost spec x = integralCost spec (appendIntSol x₁ x₂) := by
      rw [integralCost_eq, integralCost_eq]
      exact Fintype.sum_equiv (finCongr List.length_append) _ _ (fun _ => rfl)
    rw [heq, integralCost_appendIntSol]
  have hle := optInt_le_of_feasible spec hfeas
  rw [hcost] at hle
  change optInt spec σ₁ + ε / 2 > integralCost spec x₁ at hc₁
  change optInt spec σ₂ + ε / 2 > integralCost spec x₂ at hc₂
  linarith

/-- Subadditivity of `optLaminarInt` when `σ₁.length` is a common multiple of all permit
durations. -/
theorem optLaminarInt_append_le {K : ℕ} (hK : 0 < K) (spec : PermitSpec K) (σ₁ σ₂ : List Bool)
    (hdvd : ∀ k : Fin K, spec.duration k ∣ σ₁.length) :
    optLaminarInt spec (σ₁ ++ σ₂) ≤ optLaminarInt spec σ₁ + optLaminarInt spec σ₂ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hne₁ : { c : ℝ | ∃ x : Fin σ₁.length → Fin K → ℕ,
      IsLaminarIntegralFeasible spec σ₁ x ∧ integralCost spec x = c }.Nonempty := by
    obtain ⟨x, hx⟩ := exists_laminarIntegralFeasible hK spec σ₁
    exact ⟨integralCost spec x, x, hx, rfl⟩
  have hne₂ : { c : ℝ | ∃ x : Fin σ₂.length → Fin K → ℕ,
      IsLaminarIntegralFeasible spec σ₂ x ∧ integralCost spec x = c }.Nonempty := by
    obtain ⟨x, hx⟩ := exists_laminarIntegralFeasible hK spec σ₂
    exact ⟨integralCost spec x, x, hx, rfl⟩
  obtain ⟨c₁, ⟨x₁, hx₁, rfl⟩, hc₁⟩ := Real.lt_sInf_add_pos hne₁ (half_pos hε)
  obtain ⟨c₂, ⟨x₂, hx₂, rfl⟩, hc₂⟩ := Real.lt_sInf_add_pos hne₂ (half_pos hε)
  let x : Fin (σ₁ ++ σ₂).length → Fin K → ℕ :=
    fun t => appendIntSol x₁ x₂ (t.cast List.length_append)
  have hfeas : IsLaminarIntegralFeasible spec (σ₁ ++ σ₂) x := by
    refine ⟨?_, ?_⟩
    · intro t ht
      have htlt : t.val < σ₁.length + σ₂.length := by simpa [List.length_append] using t.isLt
      by_cases hlt : t.val < σ₁.length
      · have ht₁ : σ₁[t.val]'hlt = true := by
          simpa [List.getElem_append_left hlt] using ht
        obtain ⟨k, s, hcov, hpos⟩ := hx₁.1 ⟨t.val, hlt⟩ ht₁
        refine ⟨k, ⟨s.val, by rw [List.length_append]; omega⟩, hcov, ?_⟩
        simpa [x, appendIntSol, s.isLt] using hpos
      · have hge : σ₁.length ≤ t.val := Nat.le_of_not_lt hlt
        have hlt₂ : t.val - σ₁.length < σ₂.length := by omega
        have ht₂ : σ₂[t.val - σ₁.length]'hlt₂ = true := by
          simpa [List.getElem_append_right hge] using ht
        obtain ⟨k, s, hcov, hpos⟩ := hx₂.1 ⟨t.val - σ₁.length, hlt₂⟩ ht₂
        refine ⟨k, ⟨σ₁.length + s.val, by rw [List.length_append]; omega⟩, ?_, ?_⟩
        · have h1 : s.val ≤ t.val - σ₁.length := hcov.1
          have h2 : t.val - σ₁.length < s.val + spec.duration k := hcov.2
          exact ⟨by dsimp only; omega, by dsimp only; omega⟩
        · have hnot : ¬ (σ₁.length + s.val < σ₁.length) := by omega
          simpa [x, appendIntSol, hnot] using hpos
    · intro t k hnd
      have htlt : t.val < σ₁.length + σ₂.length := by simpa [List.length_append] using t.isLt
      simp only [x, appendIntSol, Fin.val_cast]
      split_ifs with hlt
      · exact hx₁.2 ⟨t.val, hlt⟩ k hnd
      · have hge : σ₁.length ≤ t.val := Nat.le_of_not_lt hlt
        have hnd₂ : ¬ (spec.duration k ∣ t.val - σ₁.length) := by
          intro hd
          have hadd := dvd_add (hdvd k) hd
          rw [Nat.add_sub_cancel' hge] at hadd
          exact hnd hadd
        exact hx₂.2 ⟨t.val - σ₁.length, by omega⟩ k hnd₂
  have hcost : integralCost spec x = integralCost spec x₁ + integralCost spec x₂ := by
    have heq : integralCost spec x = integralCost spec (appendIntSol x₁ x₂) := by
      rw [integralCost_eq, integralCost_eq]
      exact Fintype.sum_equiv (finCongr List.length_append) _ _ (fun _ => rfl)
    rw [heq, integralCost_appendIntSol]
  have hle := optLaminarInt_le_of_feasible spec hfeas
  rw [hcost] at hle
  change optLaminarInt spec σ₁ + ε / 2 > integralCost spec x₁ at hc₁
  change optLaminarInt spec σ₂ + ε / 2 > integralCost spec x₂ at hc₂
  linarith

/-- Padding a rain sequence on the right with dry days (`false`) does not increase `optInt`. -/
theorem optInt_append_replicate_false_le {K : ℕ} (hK : 0 < K) (spec : PermitSpec K)
    (σ : List Bool) (m : ℕ) :
    optInt spec (σ ++ List.replicate m false) ≤ optInt spec σ := by
  have hdry : optInt spec (List.replicate m false) ≤ 0 := by
    have hx : IsIntegralFeasible spec (List.replicate m false) (fun _ _ => 0) := by
      intro t ht
      simp at ht
    simpa [integralCost_zero] using optInt_le_of_feasible spec hx
  linarith [optInt_append_le hK spec σ (List.replicate m false)]

/-- Padding a rain sequence on the right with dry days does not change `optLaminarInt`. -/
theorem optLaminarInt_append_replicate_false {K : ℕ} (hK : 0 < K) (spec : PermitSpec K)
    (σ : List Bool) (m : ℕ) :
    optLaminarInt spec (σ ++ List.replicate m false) = optLaminarInt spec σ := by
  apply le_antisymm
  · refine le_optLaminarInt_of_forall hK spec fun x hx => ?_
    let x' : Fin (σ ++ List.replicate m false).length → Fin K → ℕ :=
      fun t k => if h : t.val < σ.length then x ⟨t.val, h⟩ k else 0
    have hx' : IsLaminarIntegralFeasible spec (σ ++ List.replicate m false) x' := by
      refine ⟨?_, ?_⟩
      · intro t ht
        have hlt : t.val < σ.length := by
          by_contra hge
          have hge' : σ.length ≤ t.val := Nat.le_of_not_lt hge
          have hfalse : (σ ++ List.replicate m false)[t.val] = false := by
            rw [List.getElem_append_right hge']
            simp
          have ht' : (σ ++ List.replicate m false)[t.val] = true := ht
          rw [hfalse] at ht'
          cases ht'
        have ht₁ : σ[t.val]'hlt = true := by
          simpa [List.getElem_append_left hlt] using ht
        obtain ⟨k, s, hcov, hpos⟩ := hx.1 ⟨t.val, hlt⟩ ht₁
        refine ⟨k, ⟨s.val, by rw [List.length_append]; omega⟩, hcov, ?_⟩
        simpa [x', s.isLt] using hpos
      · intro t k hnd
        dsimp only [x']
        split_ifs with hlt
        · exact hx.2 ⟨t.val, hlt⟩ k hnd
        · rfl
    have hcost : integralCost spec x' = integralCost spec x := by
      rw [integralCost_eq, integralCost_eq]
      have hreidx :
          (∑ t : Fin (σ ++ List.replicate m false).length,
              ∑ k : Fin K, spec.cost k * (x' t k : ℝ)) =
            ∑ t : Fin (σ.length + (List.replicate m false).length),
              ∑ k : Fin K, spec.cost k * (x' (t.cast List.length_append.symm) k : ℝ) :=
        Fintype.sum_equiv (finCongr List.length_append) _ _ (fun t => by simp)
      rw [hreidx, Fin.sum_univ_add]
      have h2 : (∑ t : Fin (List.replicate m false).length,
          ∑ k : Fin K, spec.cost k *
            (x' ((Fin.natAdd σ.length t).cast List.length_append.symm) k : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun k _ => ?_
        have hnot : ¬ (σ.length + t.val < σ.length) := by omega
        simp [x', hnot]
      rw [h2, add_zero]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => ?_
      simp [x', t.isLt]
    calc optLaminarInt spec (σ ++ List.replicate m false)
        ≤ integralCost spec x' := optLaminarInt_le_of_feasible spec hx'
      _ = integralCost spec x := hcost
  · refine le_optLaminarInt_of_forall hK spec fun x hx => ?_
    let x' : Fin σ.length → Fin K → ℕ :=
      fun t k => x ⟨t.val, by rw [List.length_append]; omega⟩ k
    have hx' : IsLaminarIntegralFeasible spec σ x' := by
      refine ⟨?_, ?_⟩
      · intro t ht
        have htlt : t.val < (σ ++ List.replicate m false).length := by
          rw [List.length_append]; omega
        have ht' : (σ ++ List.replicate m false)[t.val]'htlt = true := by
          simpa [List.getElem_append_left t.isLt] using ht
        obtain ⟨k, s, hcov, hpos⟩ := hx.1 ⟨t.val, htlt⟩ ht'
        have hslt : s.val < σ.length := lt_of_le_of_lt hcov.1 t.isLt
        exact ⟨k, ⟨s.val, hslt⟩, hcov, by simpa [x'] using hpos⟩
      · intro t k hnd
        exact hx.2 ⟨t.val, by rw [List.length_append]; omega⟩ k hnd
    have hcost : integralCost spec x' ≤ integralCost spec x := by
      rw [integralCost_eq, integralCost_eq]
      have hreidx :
          (∑ t : Fin (σ ++ List.replicate m false).length,
              ∑ k : Fin K, spec.cost k * (x t k : ℝ)) =
            ∑ t : Fin (σ.length + (List.replicate m false).length),
              ∑ k : Fin K, spec.cost k * (x (t.cast List.length_append.symm) k : ℝ) :=
        Fintype.sum_equiv (finCongr List.length_append) _ _ (fun t => by simp)
      rw [hreidx, Fin.sum_univ_add]
      have hnonneg : 0 ≤ ∑ t : Fin (List.replicate m false).length,
          ∑ k : Fin K, spec.cost k *
            (x ((Fin.natAdd σ.length t).cast List.length_append.symm) k : ℝ) :=
        Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun k _ =>
          mul_nonneg (le_of_lt (spec.cost_pos k)) (Nat.cast_nonneg _)
      have h1 : (∑ t : Fin σ.length, ∑ k : Fin K, spec.cost k * (x' t k : ℝ)) =
          ∑ t : Fin σ.length, ∑ k : Fin K, spec.cost k *
            (x ((Fin.castAdd (List.replicate m false).length t).cast List.length_append.symm) k : ℝ)
          := by
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => rfl
      linarith
    exact le_trans (optLaminarInt_le_of_feasible spec hx') hcost

/-! ### Online algorithm models and competitiveness -/

/-- A deterministic online algorithm for the Parking Permit Problem. On day `t`, it observes the
history `σ.take t` and today's rain status `σ[t]`, and outputs a vector of permit purchases. -/
structure DetOnlineAlg {K : ℕ} (spec : PermitSpec K) where
  /-- Permits purchased on the current day given the past rain sequence and today's rain flag. -/
  stepBuy : List Bool → Bool → Fin K → ℕ
  /-- The resulting integral purchase schedule is feasible on every rain sequence. -/
  feasible : ∀ σ : List Bool,
    IsIntegralFeasible spec σ (fun t => stepBuy (σ.take t.val) σ[t])

/-- Purchase schedule produced by a deterministic online algorithm on rain sequence `σ`. -/
def DetOnlineAlg.run {K : ℕ} {spec : PermitSpec K} (alg : DetOnlineAlg spec) (σ : List Bool) :
    Fin σ.length → Fin K → ℕ :=
  fun t => alg.stepBuy (σ.take t.val) σ[t]

theorem DetOnlineAlg.run_apply {K : ℕ} {spec : PermitSpec K} (alg : DetOnlineAlg spec)
    (σ : List Bool) (t : Fin σ.length) (k : Fin K) :
    alg.run σ t k = alg.stepBuy (σ.take t.val) σ[t] k := by
  rfl

/-- Total cost incurred by a deterministic online algorithm on rain sequence `σ`. -/
def DetOnlineAlg.cost {K : ℕ} {spec : PermitSpec K} (alg : DetOnlineAlg spec) (σ : List Bool) :
    ℝ :=
  integralCost spec (alg.run σ)

theorem DetOnlineAlg.cost_eq {K : ℕ} {spec : PermitSpec K} (alg : DetOnlineAlg spec)
    (σ : List Bool) :
    alg.cost σ = integralCost spec (alg.run σ) := by
  rfl

/-- A deterministic online algorithm is `ρ`-competitive if `alg(σ) ≤ ρ · opt(σ)` for all `σ`. -/
def DetOnlineAlg.IsCompetitive {K : ℕ} {spec : PermitSpec K} (alg : DetOnlineAlg spec) (ρ : ℝ) :
    Prop :=
  ∀ σ : List Bool, alg.cost σ ≤ ρ * optInt spec σ

theorem DetOnlineAlg.isCompetitive_iff {K : ℕ} {spec : PermitSpec K} (alg : DetOnlineAlg spec)
    (ρ : ℝ) :
    alg.IsCompetitive ρ ↔ ∀ σ : List Bool, alg.cost σ ≤ ρ * optInt spec σ :=
  Iff.rfl

/-- A fractional online algorithm for the Parking Permit Problem. Extending the input sequence
never decreases previously allocated fractional purchases. -/
structure FracOnlineAlg {K : ℕ} (spec : PermitSpec K) where
  /-- Fractional solution produced on rain sequence `σ`. -/
  sol : (σ : List Bool) → Fin σ.length → Fin K → ℝ
  /-- Fractional LP feasibility on every input sequence. -/
  feasible : ∀ σ : List Bool, IsFracFeasible spec σ (sol σ)
  /-- Online monotonicity: extending `σ₁` by `σ₂` never decreases earlier purchases. -/
  monotone : ∀ (σ₁ σ₂ : List Bool) (t : Fin σ₁.length) (k : Fin K),
    sol σ₁ t k ≤ sol (σ₁ ++ σ₂) ⟨t.val, by rw [List.length_append]; omega⟩ k

/-- Total fractional cost incurred by a fractional online algorithm on `σ`. -/
def FracOnlineAlg.cost {K : ℕ} {spec : PermitSpec K} (alg : FracOnlineAlg spec) (σ : List Bool) :
    ℝ :=
  fracCost spec (alg.sol σ)

theorem FracOnlineAlg.cost_eq {K : ℕ} {spec : PermitSpec K} (alg : FracOnlineAlg spec)
    (σ : List Bool) :
    alg.cost σ = fracCost spec (alg.sol σ) := by
  rfl

/-- `ρ`-competitiveness of a fractional online algorithm against `opt_frac`. -/
def FracOnlineAlg.IsCompetitive {K : ℕ} {spec : PermitSpec K} (alg : FracOnlineAlg spec)
    (ρ : ℝ) : Prop :=
  ∀ σ : List Bool, alg.cost σ ≤ ρ * optFrac spec σ

theorem FracOnlineAlg.isCompetitive_iff {K : ℕ} {spec : PermitSpec K} (alg : FracOnlineAlg spec)
    (ρ : ℝ) :
    alg.IsCompetitive ρ ↔ ∀ σ : List Bool, alg.cost σ ≤ ρ * optFrac spec σ :=
  Iff.rfl

/-- `ρ`-competitiveness of a fractional online algorithm against `opt_int`. -/
def FracOnlineAlg.IsCompetitiveAgainstInt {K : ℕ} {spec : PermitSpec K}
    (alg : FracOnlineAlg spec) (ρ : ℝ) : Prop :=
  ∀ σ : List Bool, alg.cost σ ≤ ρ * optInt spec σ

theorem FracOnlineAlg.isCompetitiveAgainstInt_iff {K : ℕ} {spec : PermitSpec K}
    (alg : FracOnlineAlg spec) (ρ : ℝ) :
    alg.IsCompetitiveAgainstInt ρ ↔ ∀ σ : List Bool, alg.cost σ ≤ ρ * optInt spec σ :=
  Iff.rfl

theorem FracOnlineAlg.IsCompetitive.againstInt {K : ℕ} (hK : 0 < K) {spec : PermitSpec K}
    {alg : FracOnlineAlg spec} {ρ : ℝ} (hρ : 0 ≤ ρ) (h : alg.IsCompetitive ρ) :
    alg.IsCompetitiveAgainstInt ρ :=
  fun σ => le_trans (h σ) (mul_le_mul_of_nonneg_left (optFrac_le_optInt hK spec σ) hρ)

/-- A fractional online algorithm for the Laminar Parking Permit Problem. -/
structure LaminarFracOnlineAlg {K : ℕ} (spec : LaminarPermitSpec K) extends
    FracOnlineAlg spec.toPermitSpec where
  /-- Only laminar start days (`D_k ∣ t`) may receive nonzero fractional mass. -/
  laminar : ∀ σ : List Bool, IsLaminarSolution spec.toPermitSpec (sol σ)

/-- `ρ`-competitiveness of a laminar fractional online algorithm against `optLaminarFrac`. -/
def LaminarFracOnlineAlg.IsCompetitive {K : ℕ} {spec : LaminarPermitSpec K}
    (alg : LaminarFracOnlineAlg spec) (ρ : ℝ) : Prop :=
  ∀ σ : List Bool, alg.cost σ ≤ ρ * optLaminarFrac spec.toPermitSpec σ

theorem LaminarFracOnlineAlg.isCompetitive_iff {K : ℕ} {spec : LaminarPermitSpec K}
    (alg : LaminarFracOnlineAlg spec) (ρ : ℝ) :
    alg.IsCompetitive ρ ↔ ∀ σ : List Bool, alg.cost σ ≤ ρ * optLaminarFrac spec.toPermitSpec σ :=
  Iff.rfl

/-- `ρ`-competitiveness of a laminar fractional online algorithm against `optLaminarInt`. -/
def LaminarFracOnlineAlg.IsCompetitiveAgainstInt {K : ℕ} {spec : LaminarPermitSpec K}
    (alg : LaminarFracOnlineAlg spec) (ρ : ℝ) : Prop :=
  ∀ σ : List Bool, alg.cost σ ≤ ρ * optLaminarInt spec.toPermitSpec σ

theorem LaminarFracOnlineAlg.isCompetitiveAgainstInt_iff {K : ℕ} {spec : LaminarPermitSpec K}
    (alg : LaminarFracOnlineAlg spec) (ρ : ℝ) :
    alg.IsCompetitiveAgainstInt ρ ↔
      ∀ σ : List Bool, alg.cost σ ≤ ρ * optLaminarInt spec.toPermitSpec σ :=
  Iff.rfl

/-- Prefix restriction map for integral purchase schedules. -/
def restrictSchedule {K : ℕ} (σ₁ σ₂ : List Bool)
    (x : Fin (σ₁ ++ σ₂).length → Fin K → ℕ) : Fin σ₁.length → Fin K → ℕ :=
  fun t => x ⟨t.val, by rw [List.length_append]; omega⟩

theorem restrictSchedule_apply {K : ℕ} (σ₁ σ₂ : List Bool)
    (x : Fin (σ₁ ++ σ₂).length → Fin K → ℕ) (t : Fin σ₁.length) (k : Fin K) :
    restrictSchedule σ₁ σ₂ x t k = x ⟨t.val, by rw [List.length_append]; omega⟩ k := by
  rfl

/-- A randomized online algorithm for the Parking Permit Problem: for each input sequence `σ`,
it outputs a probability distribution (`PMF`) over feasible integral purchase schedules whose
prefix marginals depend only on the prefix of `σ`. -/
structure RandOnlineAlg {K : ℕ} (spec : PermitSpec K) where
  /-- Probability distribution over integral purchase schedules for input `σ`. -/
  dist : (σ : List Bool) → PMF (Fin σ.length → Fin K → ℕ)
  /-- Every schedule in the support is integrally feasible. -/
  feasible : ∀ (σ : List Bool) (x : Fin σ.length → Fin K → ℕ),
    x ∈ (dist σ).support → IsIntegralFeasible spec σ x
  /-- Online causality: marginalizing future days recovers the distribution on the prefix. -/
  online : ∀ (σ₁ σ₂ : List Bool),
    PMF.map (restrictSchedule σ₁ σ₂) (dist (σ₁ ++ σ₂)) = dist σ₁

/-- Expected cost `𝔼[alg(σ)] ∈ ℝ≥0∞` of a randomized online algorithm on `σ`. -/
noncomputable def RandOnlineAlg.expectedCost {K : ℕ} {spec : PermitSpec K}
    (alg : RandOnlineAlg spec) (σ : List Bool) : ℝ≥0∞ :=
  ∑' x, alg.dist σ x * ENNReal.ofReal (integralCost spec x)

theorem RandOnlineAlg.expectedCost_eq {K : ℕ} {spec : PermitSpec K}
    (alg : RandOnlineAlg spec) (σ : List Bool) :
    alg.expectedCost σ = ∑' x, alg.dist σ x * ENNReal.ofReal (integralCost spec x) := by
  rfl

/-- A randomized online algorithm is `ρ`-competitive if `𝔼[alg(σ)] ≤ ρ · opt(σ)` for all `σ`. -/
def RandOnlineAlg.IsCompetitive {K : ℕ} {spec : PermitSpec K} (alg : RandOnlineAlg spec)
    (ρ : ℝ) : Prop :=
  ∀ σ : List Bool, alg.expectedCost σ ≤ ENNReal.ofReal (ρ * optInt spec σ)

theorem RandOnlineAlg.isCompetitive_iff {K : ℕ} {spec : PermitSpec K}
    (alg : RandOnlineAlg spec) (ρ : ℝ) :
    alg.IsCompetitive ρ ↔ ∀ σ : List Bool, alg.expectedCost σ ≤ ENNReal.ofReal (ρ * optInt spec σ)
  := Iff.rfl

/-- Existence of a `ρ`-competitive deterministic online algorithm for all `K`-permit catalogs. -/
def IsDetCompetitive (K : ℕ) (ρ : ℝ) : Prop :=
  ∀ spec : PermitSpec K, ∃ alg : DetOnlineAlg spec, alg.IsCompetitive ρ

theorem isDetCompetitive_iff (K : ℕ) (ρ : ℝ) :
    IsDetCompetitive K ρ ↔ ∀ spec : PermitSpec K, ∃ alg : DetOnlineAlg spec, alg.IsCompetitive ρ
  := Iff.rfl

/-- Existence of a `ρ`-competitive fractional online algorithm for all `K`-permit catalogs. -/
def IsFracCompetitive (K : ℕ) (ρ : ℝ) : Prop :=
  ∀ spec : PermitSpec K, ∃ alg : FracOnlineAlg spec, alg.IsCompetitive ρ

theorem isFracCompetitive_iff (K : ℕ) (ρ : ℝ) :
    IsFracCompetitive K ρ ↔ ∀ spec : PermitSpec K, ∃ alg : FracOnlineAlg spec, alg.IsCompetitive ρ
  := Iff.rfl

/-- Existence of a `ρ`-competitive fractional online algorithm against `opt_int` for all
`K`-permit catalogs. -/
def IsFracCompetitiveAgainstInt (K : ℕ) (ρ : ℝ) : Prop :=
  ∀ spec : PermitSpec K, ∃ alg : FracOnlineAlg spec, alg.IsCompetitiveAgainstInt ρ

theorem isFracCompetitiveAgainstInt_iff (K : ℕ) (ρ : ℝ) :
    IsFracCompetitiveAgainstInt K ρ ↔
      ∀ spec : PermitSpec K, ∃ alg : FracOnlineAlg spec, alg.IsCompetitiveAgainstInt ρ :=
  Iff.rfl

/-- Existence of a `ρ`-competitive laminar fractional online algorithm for all `K`-permit laminar
catalogs. -/
def IsLaminarFracCompetitive (K : ℕ) (ρ : ℝ) : Prop :=
  ∀ spec : LaminarPermitSpec K, ∃ alg : LaminarFracOnlineAlg spec, alg.IsCompetitive ρ

theorem isLaminarFracCompetitive_iff (K : ℕ) (ρ : ℝ) :
    IsLaminarFracCompetitive K ρ ↔
      ∀ spec : LaminarPermitSpec K, ∃ alg : LaminarFracOnlineAlg spec, alg.IsCompetitive ρ :=
  Iff.rfl

/-- Existence of a `ρ`-competitive laminar fractional online algorithm against `optLaminarInt`
for all `K`-permit laminar catalogs. -/
def IsLaminarFracCompetitiveAgainstInt (K : ℕ) (ρ : ℝ) : Prop :=
  ∀ spec : LaminarPermitSpec K, ∃ alg : LaminarFracOnlineAlg spec, alg.IsCompetitiveAgainstInt ρ

theorem isLaminarFracCompetitiveAgainstInt_iff (K : ℕ) (ρ : ℝ) :
    IsLaminarFracCompetitiveAgainstInt K ρ ↔
      ∀ spec : LaminarPermitSpec K, ∃ alg : LaminarFracOnlineAlg spec,
        alg.IsCompetitiveAgainstInt ρ :=
  Iff.rfl

/-- Existence of a `ρ`-competitive randomized online algorithm for all `K`-permit catalogs. -/
def IsRandCompetitive (K : ℕ) (ρ : ℝ) : Prop :=
  ∀ spec : PermitSpec K, ∃ alg : RandOnlineAlg spec, alg.IsCompetitive ρ

theorem isRandCompetitive_iff (K : ℕ) (ρ : ℝ) :
    IsRandCompetitive K ρ ↔ ∀ spec : PermitSpec K, ∃ alg : RandOnlineAlg spec, alg.IsCompetitive ρ
  := Iff.rfl

end Papers.arxiv_2607_08262
