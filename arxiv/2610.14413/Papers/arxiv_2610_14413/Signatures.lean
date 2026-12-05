module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihua Yu, Yanzhi Wang, Tianchi Chen,
   "Coarse-Graining Recursive Expert Computation: Continuation-Relative Interfaces and Failure
   Modes", arXiv:2610.14413, https://arxiv.org/abs/2610.14413. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14413.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Routing Signatures, Occupancy Cocycles, and Phase Decomposition (`arXiv:2610.14413`)

This module formalizes Appendix A.1 (`main.tex:436-500`, `prop:order`) and Appendix A.3.1
(`main.tex:590-607`, `prop:closure`, `eq:phase-decomp`) of Yu, Wang, and Chen,
*Coarse-Graining Recursive Expert Computation: Continuation-Relative Interfaces and Failure Modes*
(`arXiv:2610.14413`), using only standard Lean axioms.

## Main definitions

* `routeList`: discrete route sequence generated along a closed state update and router.
* `contOccupancy`: duration-normalized continuous occupancy $Q^\star_{s,\Delta}$.
* `occupancyStdSimplex`, `contOccupancyStdSimplex`: canonical `Convexity.StdSimplex` realizations
  of discrete and continuous occupancies.
* `condAvgField`: conditional average expert vector field $\bar f_e$.

## Main results

* `discreteTransition_add`, `discreteTransition_autonomous`: two-parameter discrete process law
  and autonomous semigroup specialization (`eq:process-law`).
* `occupancy_mem_stdSimplex`, `occupancy_sum_eq_one_sub_dropped`, `discrete_occupancy_cocycle`,
  `discrete_trajectory_occupancy_cocycle`: simplex membership, sub-probability mass accounting,
  and discrete occupancy cocycle (`eq:occupancy-discrete`, `eq:cocycle`).
* `contOccupancy_mem_stdSimplex`, `contOccupancy_cocycle`: continuous occupancy simplex membership
  and cocycle identity (`eq:occupancy`, `eq:cocycle`).
* `order_erasure_counterexample`: non-commuting affine maps with identical occupancy
  (`prop:order`).
* `OrderedSignature.ofNonemptyList_singleton`, `OrderedSignature.ofNonemptyList_append`,
  `OrderedSignature.compose_assoc`, `OrderedSignature.normTransition_compose`,
  `OrderedSignature.normTransition_ofNonemptyList_append`,
  `orderedSignature_distinguishes_AB_BA`, `orderedSignature_not_injective`: algebraic laws and
  expressivity boundaries of the adjacent-pair signature $S_I^{(1)}$ (`eq:ordered-signature`,
  `eq:ordered-compose`, `eq:transition-cocycle`).
* `closure_omitted_history_lower_bound`, `closure_omitted_history_lower_bound_or`: omitted-history
  deterministic prediction lower bound (`prop:closure`).
* `phase_decomp_integral_ae`, `phase_decomp_integral`, `phase_decomp_ftc`,
  `phase_decomp_nonvacuity`: continuous phase decomposition (`eq:phase-decomp`) and concrete
  non-degenerate witness.
-/

namespace Papers.arxiv_2610_14413

open MeasureTheory

public section

/-! ### Two-parameter discrete process law -/

/-- Two-parameter discrete process law
$\Psi_{j, m_1 + m_2}(z; c) = \Psi_{j + m_1, m_2}(\Psi_{j, m_1}(z; c); c)$
(`main.tex:451-454`, `eq:process-law`). -/
public theorem discreteTransition_add {Z C : Type*} (F : ℕ → Z → C → Z)
    (j m₁ m₂ : ℕ) (z : Z) (c : C) :
    discreteTransition F j (m₁ + m₂) z c =
      discreteTransition F (j + m₁) m₂ (discreteTransition F j m₁ z c) c := by
  induction m₂ with
  | zero => rfl
  | succ m₂ ih =>
    simp only [← Nat.add_assoc, discreteTransition_succ, ih]

/-- Autonomous dynamics reduce the two-parameter discrete transition to a one-parameter
semigroup given by iteration (`main.tex:455`). -/
public theorem discreteTransition_autonomous {Z C : Type*} (G : Z → C → Z)
    (j m : ℕ) (z : Z) (c : C) :
    discreteTransition (fun _ ↦ G) j m z c = (fun w ↦ G w c)^[m] z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [discreteTransition_succ, Function.iterate_succ_apply', ih]

/-! ### Discrete occupancy and sub-probability mass -/

private theorem occupancy_apply {E : ℕ} (ps : List (Fin E → ℝ)) (e : Fin E) :
    occupancy ps e = routeMass ps e / (ps.length : ℝ) := rfl

private theorem routeMass_nonneg {E : ℕ} {ps : List (Fin E → ℝ)}
    (hps : ∀ p ∈ ps, ∀ e : Fin E, 0 ≤ p e) (e : Fin E) :
    0 ≤ routeMass ps e := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [routeMass_cons, Pi.add_apply]
    exact add_nonneg (hps p List.mem_cons_self e)
      (ih fun q hq ↦ hps q (List.mem_cons_of_mem p hq))

private theorem sum_routeMass_add_droppedMass {E : ℕ} (ps : List (Fin E → ℝ)) :
    (∑ e : Fin E, routeMass ps e) + droppedMass ps = (ps.length : ℝ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [routeMass_cons, Pi.add_apply, Finset.sum_add_distrib, droppedMass_cons,
      List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private theorem droppedMass_eq_zero_of_sum_one {E : ℕ} {ps : List (Fin E → ℝ)}
    (hps : ∀ p ∈ ps, ∑ e : Fin E, p e = 1) :
    droppedMass ps = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [droppedMass_cons, hps p List.mem_cons_self, sub_self, zero_add]
    exact ih fun q hq ↦ hps q (List.mem_cons_of_mem p hq)

private noncomputable def probVecToStdSimplex {E : ℕ} (p : Fin E → ℝ)
    (hnonneg : ∀ e : Fin E, 0 ≤ p e) (hsum : ∑ e : Fin E, p e = 1) :
    Convexity.StdSimplex ℝ (Fin E) where
  weights := Finsupp.equivFunOnFinite.symm p
  nonneg := fun e ↦ hnonneg e
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    exact hsum

/-- Step-averaged occupancy of a nonempty list of probability-simplex route vectors lies in
the probability simplex $\Delta_E = \{p \in \mathbb{R}^E : p_e \ge 0,\ \mathbf{1}^\top p = 1\}$
(`main.tex:463`, `eq:occupancy-discrete`). -/
public theorem occupancy_mem_stdSimplex {E : ℕ} {ps : List (Fin E → ℝ)}
    (hne : ps ≠ [])
    (hps : ∀ p ∈ ps, (∀ e : Fin E, 0 ≤ p e) ∧ ∑ e : Fin E, p e = 1) :
    (∀ e : Fin E, 0 ≤ occupancy ps e) ∧ ∑ e : Fin E, occupancy ps e = 1 := by
  refine ⟨fun e ↦ ?_, ?_⟩
  · exact div_nonneg (routeMass_nonneg (fun p hp ↦ (hps p hp).1) e) (Nat.cast_nonneg _)
  · have hlen : (ps.length : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (List.length_pos_iff.mpr hne))
    have hdrop : droppedMass ps = 0 := droppedMass_eq_zero_of_sum_one fun p hp ↦ (hps p hp).2
    have hsum : ∑ e : Fin E, routeMass ps e = (ps.length : ℝ) := by
      have h := sum_routeMass_add_droppedMass ps
      linarith
    simp only [occupancy_apply, ← Finset.sum_div, hsum, div_self hlen]

/-- Canonical `Convexity.StdSimplex ℝ (Fin E)` realization of `occupancy ps` for a nonempty list
of probability-simplex route vectors (`main.tex:463`). -/
public noncomputable def occupancyStdSimplex {E : ℕ} {ps : List (Fin E → ℝ)}
    (hne : ps ≠ [])
    (hps : ∀ p ∈ ps, (∀ e : Fin E, 0 ≤ p e) ∧ ∑ e : Fin E, p e = 1) :
    Convexity.StdSimplex ℝ (Fin E) :=
  let h := occupancy_mem_stdSimplex hne hps
  probVecToStdSimplex (occupancy ps) h.1 h.2

public theorem occupancyStdSimplex_weights {E : ℕ} {ps : List (Fin E → ℝ)}
    (hne : ps ≠ [])
    (hps : ∀ p ∈ ps, (∀ e : Fin E, 0 ≤ p e) ∧ ∑ e : Fin E, p e = 1) (e : Fin E) :
    (occupancyStdSimplex hne hps).weights e = occupancy ps e := by
  rfl

/-- Total mass of step-averaged occupancy equals $1 - D_I / n$ (`main.tex:463`). -/
public theorem occupancy_sum_eq_one_sub_dropped {E : ℕ} {ps : List (Fin E → ℝ)}
    (hne : ps ≠ []) :
    ∑ e : Fin E, occupancy ps e = 1 - droppedMass ps / (ps.length : ℝ) := by
  have hlen : (ps.length : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (List.length_pos_iff.mpr hne))
  have hsum : ∑ e : Fin E, routeMass ps e = (ps.length : ℝ) - droppedMass ps := by
    have h := sum_routeMass_add_droppedMass ps
    linarith
  simp only [occupancy_apply, ← Finset.sum_div, hsum, sub_div, div_self hlen]

/-- Additive cocycle / length-weighted averaging identity for discrete occupancy over
concatenated route lists (`main.tex:468-474`, `eq:cocycle`). -/
public theorem discrete_occupancy_cocycle {E : ℕ} {ps qs : List (Fin E → ℝ)}
    (hps : ps ≠ []) (hqs : qs ≠ []) :
    ((ps.length + qs.length : ℕ) : ℝ) • occupancy (ps ++ qs) =
      (ps.length : ℝ) • occupancy ps + (qs.length : ℝ) • occupancy qs := by
  have hp_pos : 0 < ps.length := List.length_pos_iff.mpr hps
  have hq_pos : 0 < qs.length := List.length_pos_iff.mpr hqs
  have hlen1 : (ps.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have hlen2 : (qs.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hlen12 : ((ps.length + qs.length : ℕ) : ℝ) ≠ 0 := by positivity
  ext e
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, occupancy_apply, List.length_append,
    routeMass_append]
  rw [mul_div_cancel₀ _ hlen12, mul_div_cancel₀ _ hlen1, mul_div_cancel₀ _ hlen2]

/-- Discrete route sequence of length `m` generated along a closed state update `F` and router
`R` starting from step `j` and state `z` (`main.tex:439-441, 468-474`). -/
public def routeList {E : ℕ} {Z C : Type*} (F : ℕ → Z → C → Z)
    (R : ℕ → Z → C → (Fin E → ℝ)) (j m : ℕ) (z : Z) (c : C) : List (Fin E → ℝ) :=
  List.ofFn fun i : Fin m ↦ R (j + i.val) (discreteTransition F j i.val z c) c

@[simp] public theorem routeList_length {E : ℕ} {Z C : Type*} (F : ℕ → Z → C → Z)
    (R : ℕ → Z → C → (Fin E → ℝ)) (j m : ℕ) (z : Z) (c : C) :
    (routeList F R j m z c).length = m := by
  simp [routeList]

/-- Concatenation decomposition of a discrete route trajectory along a closed evolution
(`main.tex:468-474`). -/
public theorem routeList_append {E : ℕ} {Z C : Type*} (F : ℕ → Z → C → Z)
    (R : ℕ → Z → C → (Fin E → ℝ)) (j m₁ m₂ : ℕ) (z : Z) (c : C) :
    routeList F R j (m₁ + m₂) z c =
      routeList F R j m₁ z c ++
        routeList F R (j + m₁) m₂ (discreteTransition F j m₁ z c) c := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [routeList, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
  split_ifs with h
  · rfl
  · have hge : m₁ ≤ i := Nat.le_of_not_lt h
    have heq : m₁ + (i - m₁) = i := Nat.add_sub_cancel' hge
    have hidx : j + m₁ + (i - m₁) = j + i := by omega
    rw [hidx, ← discreteTransition_add, heq]

/-- Discrete trajectory occupancy cocycle identity along a closed state update and router
(`main.tex:468-474`, `eq:cocycle`). -/
public theorem discrete_trajectory_occupancy_cocycle {E : ℕ} {Z C : Type*}
    (F : ℕ → Z → C → Z) (R : ℕ → Z → C → (Fin E → ℝ))
    (j : ℕ) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (z : Z) (c : C) :
    ((m₁ + m₂ : ℕ) : ℝ) • occupancy (routeList F R j (m₁ + m₂) z c) =
      (m₁ : ℝ) • occupancy (routeList F R j m₁ z c) +
        (m₂ : ℝ) • occupancy (routeList F R (j + m₁) m₂ (discreteTransition F j m₁ z c) c) := by
  have hne₁ : routeList F R j m₁ z c ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [routeList_length, List.length_nil] at this
    omega
  have hne₂ : routeList F R (j + m₁) m₂ (discreteTransition F j m₁ z c) c ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [routeList_length, List.length_nil] at this
    omega
  rw [routeList_append]
  simpa only [routeList_length] using discrete_occupancy_cocycle hne₁ hne₂

/-! ### Continuous occupancy and cocycle -/

private theorem intervalIntegrable_finset_sum {ι Y : Type*} [NormedAddCommGroup Y]
    {s : Finset ι} {f : ι → ℝ → Y} {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) μ a b) :
    IntervalIntegrable (fun r ↦ ∑ i ∈ s, f i r) μ a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hsum : (fun r ↦ ∑ j ∈ insert i s, f j r) = fun r ↦ f i r + ∑ j ∈ s, f j r := by
      ext r
      exact Finset.sum_insert hi
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem intervalIntegral_finset_sum {ι Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {s : Finset ι} {f : ι → ℝ → Y} {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) μ a b) :
    ∫ r in a..b, ∑ i ∈ s, f i r ∂μ = ∑ i ∈ s, ∫ r in a..b, f i r ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hsum : (fun r ↦ ∑ j ∈ insert i s, f j r) = fun r ↦ f i r + ∑ j ∈ s, f j r := by
      ext r
      exact Finset.sum_insert hi
    rw [hsum, intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj), Finset.sum_insert hi]

/-- Duration-normalized continuous occupancy
$Q^\star_{s,\Delta} = \frac{1}{\Delta}\int_s^{s+\Delta} \pi(r)\,dr$
(`main.tex:464-467`, `eq:occupancy`). -/
public noncomputable def contOccupancy {E : ℕ} (π : ℝ → Fin E → ℝ) (s Δ : ℝ) : Fin E → ℝ :=
  fun e ↦ Δ⁻¹ * ∫ r in s..(s + Δ), π r e

public theorem contOccupancy_apply {E : ℕ} (π : ℝ → Fin E → ℝ) (s Δ : ℝ) (e : Fin E) :
    contOccupancy π s Δ e = Δ⁻¹ * ∫ r in s..(s + Δ), π r e := by
  rfl

/-- Duration-normalized continuous occupancy of a probability-simplex-valued responsibility path
lies in the probability simplex $\Delta_E$ (`main.tex:464-467`, `eq:occupancy`). -/
public theorem contOccupancy_mem_stdSimplex {E : ℕ} {π : ℝ → Fin E → ℝ} {s Δ : ℝ}
    (hΔ : 0 < Δ)
    (hint : ∀ e : Fin E, IntervalIntegrable (fun r ↦ π r e) volume s (s + Δ))
    (hπ : ∀ r ∈ Set.Icc s (s + Δ), (∀ e : Fin E, 0 ≤ π r e) ∧ ∑ e : Fin E, π r e = 1) :
    (∀ e : Fin E, 0 ≤ contOccupancy π s Δ e) ∧ ∑ e : Fin E, contOccupancy π s Δ e = 1 := by
  have hle : s ≤ s + Δ := by linarith
  refine ⟨fun e ↦ ?_, ?_⟩
  · refine mul_nonneg (inv_nonneg.mpr hΔ.le) ?_
    exact intervalIntegral.integral_nonneg hle fun r hr ↦ (hπ r hr).1 e
  · simp only [contOccupancy_apply, ← Finset.mul_sum]
    rw [← intervalIntegral_finset_sum fun e _ ↦ hint e]
    have hcongr : ∫ r in s..(s + Δ), ∑ e : Fin E, π r e = ∫ _r in s..(s + Δ), (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le hle] at hr
      exact (hπ r hr).2
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one, add_sub_cancel_left]
    exact inv_mul_cancel₀ hΔ.ne'

/-- Canonical `Convexity.StdSimplex ℝ (Fin E)` realization of `contOccupancy π s Δ`
(`main.tex:464-467`). -/
public noncomputable def contOccupancyStdSimplex {E : ℕ} {π : ℝ → Fin E → ℝ} {s Δ : ℝ}
    (hΔ : 0 < Δ)
    (hint : ∀ e : Fin E, IntervalIntegrable (fun r ↦ π r e) volume s (s + Δ))
    (hπ : ∀ r ∈ Set.Icc s (s + Δ), (∀ e : Fin E, 0 ≤ π r e) ∧ ∑ e : Fin E, π r e = 1) :
    Convexity.StdSimplex ℝ (Fin E) :=
  let h := contOccupancy_mem_stdSimplex hΔ hint hπ
  probVecToStdSimplex (contOccupancy π s Δ) h.1 h.2

public theorem contOccupancyStdSimplex_weights {E : ℕ} {π : ℝ → Fin E → ℝ} {s Δ : ℝ}
    (hΔ : 0 < Δ)
    (hint : ∀ e : Fin E, IntervalIntegrable (fun r ↦ π r e) volume s (s + Δ))
    (hπ : ∀ r ∈ Set.Icc s (s + Δ), (∀ e : Fin E, 0 ≤ π r e) ∧ ∑ e : Fin E, π r e = 1)
    (e : Fin E) :
    (contOccupancyStdSimplex hΔ hint hπ).weights e = contOccupancy π s Δ e := by
  rfl

/-- Continuous occupancy cocycle identity along a closed two-parameter evolution
(`main.tex:468-475`, `eq:cocycle`). -/
public theorem contOccupancy_cocycle {E : ℕ} {Z C : Type*}
    (Ψ : ℝ → ℝ → Z → C → Z)
    (hΨ : ∀ s Δ₁ Δ₂ z c, 0 ≤ Δ₁ → 0 ≤ Δ₂ →
      Ψ s (Δ₁ + Δ₂) z c = Ψ (s + Δ₁) Δ₂ (Ψ s Δ₁ z c) c)
    (π : ℝ → Z → C → Fin E → ℝ) (s : ℝ) {Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (z : Z) (c : C)
    (hint₁ : ∀ e : Fin E,
      IntervalIntegrable (fun r ↦ π r (Ψ s (r - s) z c) c e) volume s (s + Δ₁))
    (hint₂ : ∀ e : Fin E,
      IntervalIntegrable (fun r ↦ π r (Ψ s (r - s) z c) c e) volume (s + Δ₁) (s + Δ₁ + Δ₂)) :
    (Δ₁ + Δ₂) • contOccupancy (fun r ↦ π r (Ψ s (r - s) z c) c) s (Δ₁ + Δ₂) =
      Δ₁ • contOccupancy (fun r ↦ π r (Ψ s (r - s) z c) c) s Δ₁ +
        Δ₂ • contOccupancy
          (fun r ↦ π r (Ψ (s + Δ₁) (r - (s + Δ₁)) (Ψ s Δ₁ z c) c) c) (s + Δ₁) Δ₂ := by
  have hΔ₁₂ : Δ₁ + Δ₂ ≠ 0 := by linarith
  ext e
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, contOccupancy_apply]
  rw [mul_inv_cancel_left₀ hΔ₁₂, mul_inv_cancel_left₀ hΔ₁.ne', mul_inv_cancel_left₀ hΔ₂.ne',
    ← add_assoc s Δ₁ Δ₂, ← intervalIntegral.integral_add_adjacent_intervals (hint₁ e) (hint₂ e)]
  congr 1
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [Set.uIcc_of_le (by linarith : s + Δ₁ ≤ s + Δ₁ + Δ₂)] at hr
  have hsub : r - s = Δ₁ + (r - (s + Δ₁)) := by ring
  rw [hsub, hΨ s Δ₁ (r - (s + Δ₁)) z c hΔ₁.le (by linarith [hr.1])]

/-! ### Order erasure counterexample -/

/-- Executing $A(z) = 2z$ and $B(z) = z + 1$ in either order yields the same occupancy
$(1/2, 1/2)$, yet $B(A(z)) \ne A(B(z))$ for every $z \in \mathbb{R}$
(`main.tex:124, 477-478`, `prop:order`). -/
public theorem order_erasure_counterexample :
    occupancy ([Pi.single (0 : Fin 2) (1 : ℝ), Pi.single 1 1]) = (fun _ ↦ (1 / 2 : ℝ)) ∧
    occupancy ([Pi.single (1 : Fin 2) (1 : ℝ), Pi.single 0 1]) = (fun _ ↦ (1 / 2 : ℝ)) ∧
    occupancy ([Pi.single (0 : Fin 2) (1 : ℝ), Pi.single 1 1]) =
      occupancy ([Pi.single (1 : Fin 2) (1 : ℝ), Pi.single 0 1]) ∧
    ∀ z : ℝ, (2 * z) + 1 ≠ 2 * (z + 1) := by
  have h₁ : occupancy ([Pi.single (0 : Fin 2) (1 : ℝ), Pi.single 1 1]) =
      (fun _ ↦ (1 / 2 : ℝ)) := by
    ext e
    fin_cases e <;> simp [occupancy_apply]
  have h₂ : occupancy ([Pi.single (1 : Fin 2) (1 : ℝ), Pi.single 0 1]) =
      (fun _ ↦ (1 / 2 : ℝ)) := by
    ext e
    fin_cases e <;> simp [occupancy_apply]
  refine ⟨h₁, h₂, h₁.trans h₂.symm, fun z hz ↦ by linarith⟩

/-! ### Ordered adjacent-pair signature $S_I^{(1)}$ -/

private theorem outerProd_apply {E : ℕ} (u v : Fin E → ℝ) (i j : Fin E) :
    outerProd u v i j = u i * v j := rfl

private theorem pairMassList_singleton {E : ℕ} (p : Fin E → ℝ) :
    pairMassList [p] = 0 := rfl

private theorem pairMassList_cons_cons {E : ℕ} (p q : Fin E → ℝ) (rest : List (Fin E → ℝ)) :
    pairMassList (p :: q :: rest) = outerProd p q + pairMassList (q :: rest) := rfl

private theorem pairMassList_append {E : ℕ} {ps qs : List (Fin E → ℝ)}
    (hps : ps ≠ []) (hqs : qs ≠ []) :
    pairMassList (ps ++ qs) =
      pairMassList ps + pairMassList qs + outerProd (ps.getLast hps) (qs.head hqs) := by
  induction ps with
  | nil => exact absurd rfl hps
  | cons p rest ih =>
    cases rest with
    | nil =>
      cases qs with
      | nil => exact absurd rfl hqs
      | cons q qrest =>
        simp only [List.cons_append, List.nil_append, pairMassList_cons_cons,
          pairMassList_singleton, List.getLast_singleton, List.head_cons, zero_add, add_comm]
    | cons p' rest' =>
      have hne : p' :: rest' ≠ [] := List.cons_ne_nil p' rest'
      have hlast : (p :: p' :: rest').getLast hps = (p' :: rest').getLast hne :=
        List.getLast_cons hne
      simp only [List.cons_append, pairMassList_cons_cons]
      rw [← List.cons_append, ih hne, hlast]
      abel

private theorem pairMassList_eq_zero_of_length_eq_one {E : ℕ} {ps : List (Fin E → ℝ)}
    (hlen : ps.length = 1) : pairMassList ps = 0 := by
  cases ps with
  | nil => simp at hlen
  | cons p rest =>
    cases rest with
    | nil => rfl
    | cons _ _ => simp at hlen

namespace OrderedSignature

private theorem ofNonemptyList_len {E : ℕ} (ps : List (Fin E → ℝ)) (h : ps ≠ []) :
    (ofNonemptyList ps h).len = ps.length := rfl

private theorem ofNonemptyList_mass {E : ℕ} (ps : List (Fin E → ℝ)) (h : ps ≠ []) :
    (ofNonemptyList ps h).mass = routeMass ps := rfl

private theorem ofNonemptyList_pairMass {E : ℕ} (ps : List (Fin E → ℝ)) (h : ps ≠ []) :
    (ofNonemptyList ps h).pairMass = pairMassList ps := rfl

private theorem ofNonemptyList_first {E : ℕ} (ps : List (Fin E → ℝ)) (h : ps ≠ []) :
    (ofNonemptyList ps h).first = ps.head h := rfl

private theorem ofNonemptyList_last {E : ℕ} (ps : List (Fin E → ℝ)) (h : ps ≠ []) :
    (ofNonemptyList ps h).last = ps.getLast h := rfl

private theorem ofNonemptyList_dropped {E : ℕ} (ps : List (Fin E → ℝ)) (h : ps ≠ []) :
    (ofNonemptyList ps h).dropped = droppedMass ps := rfl

private theorem normTransition_eq {E : ℕ} (s : OrderedSignature E) :
    s.normTransition =
      if 1 < s.len then ((s.len - 1 : ℕ) : ℝ)⁻¹ • s.pairMass else 0 := rfl

/-- The ordered signature of a singleton list has length $1$, zero adjacent-pair mass,
endpoints equal to the sole route vector, and dropped mass $1 - \mathbf{1}^\top p$
(`main.tex:480-488`, `eq:ordered-signature`). -/
public theorem ofNonemptyList_singleton {E : ℕ} (p : Fin E → ℝ) :
    ofNonemptyList [p] (List.cons_ne_nil p []) =
      ⟨1, p, 0, p, p, 1 - ∑ e : Fin E, p e⟩ := by
  refine OrderedSignature.ext ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · simp [ofNonemptyList_mass]
  · exact pairMassList_singleton p
  · rfl
  · rfl
  · simp [ofNonemptyList_dropped]

/-- The normalized transition frequency matrix of a singleton list is zero
(`main.tex:495`). -/
public theorem normTransition_ofNonemptyList_singleton {E : ℕ} (p : Fin E → ℝ) :
    (ofNonemptyList [p] (List.cons_ne_nil p [])).normTransition = 0 := by
  simp [normTransition_eq, ofNonemptyList_len]

private theorem compose_mass_eq {E : ℕ} (s₁ s₂ : OrderedSignature E) :
    (compose s₁ s₂).mass = s₁.mass + s₂.mass := rfl

private theorem compose_first_eq {E : ℕ} (s₁ s₂ : OrderedSignature E) :
    (compose s₁ s₂).first = s₁.first := rfl

private theorem compose_last_eq {E : ℕ} (s₁ s₂ : OrderedSignature E) :
    (compose s₁ s₂).last = s₂.last := rfl

/-- Concatenation law for ordered adjacent-pair signatures of nonempty lists
(`main.tex:489-494`, `eq:ordered-compose`). -/
public theorem ofNonemptyList_append {E : ℕ} {ps qs : List (Fin E → ℝ)}
    (h₁ : ps ≠ []) (h₂ : qs ≠ []) :
    ofNonemptyList (ps ++ qs) (List.append_ne_nil_of_left_ne_nil h₁ qs) =
      compose (ofNonemptyList ps h₁) (ofNonemptyList qs h₂) := by
  refine OrderedSignature.ext ?_ ?_ ?_ ?_ ?_ ?_
  · simp [ofNonemptyList_len]
  · simp [ofNonemptyList_mass, compose_mass_eq, routeMass_append]
  · simp [ofNonemptyList_pairMass, ofNonemptyList_last, ofNonemptyList_first,
      pairMassList_append h₁ h₂]
  · simp [ofNonemptyList_first, compose_first_eq, List.head_append_of_ne_nil h₁]
  · simp [ofNonemptyList_last, compose_last_eq, List.getLast_append_of_ne_nil _ h₂]
  · simp [ofNonemptyList_dropped, droppedMass_append]

/-- Associativity of adjacent-pair signature composition (`main.tex:499`). -/
public theorem compose_assoc {E : ℕ} (s₁ s₂ s₃ : OrderedSignature E) :
    compose (compose s₁ s₂) s₃ = compose s₁ (compose s₂ s₃) := by
  refine OrderedSignature.ext ?_ ?_ ?_ ?_ ?_ ?_
  · simp [Nat.add_assoc]
  · simp [compose_mass_eq, add_assoc]
  · simp only [compose_pairMass, compose_last_eq, compose_first_eq]
    abel
  · rfl
  · rfl
  · simp [add_assoc]

private theorem smul_normTransition_eq_pairMass {E : ℕ} {s : OrderedSignature E}
    (hlen : 1 ≤ s.len) (hp : s.len = 1 → s.pairMass = 0) :
    ((s.len - 1 : ℕ) : ℝ) • s.normTransition = s.pairMass := by
  rw [normTransition_eq]
  split_ifs with hgt
  · have hne : ((s.len - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
  · have heq : s.len = 1 := by omega
    simp [heq, hp heq]

/-- Composition law for normalized transition frequency matrices $C_{IJ}$
(`main.tex:495-498`, `eq:transition-cocycle`). -/
public theorem normTransition_compose {E : ℕ} {s₁ s₂ : OrderedSignature E}
    (h₁ : 1 ≤ s₁.len) (h₂ : 1 ≤ s₂.len)
    (hp₁ : s₁.len = 1 → s₁.pairMass = 0) (hp₂ : s₂.len = 1 → s₂.pairMass = 0) :
    (compose s₁ s₂).normTransition =
      (((s₁.len + s₂.len - 1 : ℕ) : ℝ)⁻¹) •
        (((s₁.len - 1 : ℕ) : ℝ) • s₁.normTransition +
          ((s₂.len - 1 : ℕ) : ℝ) • s₂.normTransition +
          outerProd s₁.last s₂.first) := by
  have hgt : 1 < s₁.len + s₂.len := by omega
  rw [smul_normTransition_eq_pairMass h₁ hp₁, smul_normTransition_eq_pairMass h₂ hp₂]
  simp only [normTransition_eq, compose_len, compose_pairMass, hgt, ↓reduceIte]

/-- Direct corollary of `normTransition_compose` for concatenated nonempty route lists
(`main.tex:495-498`, `eq:transition-cocycle`). -/
public theorem normTransition_ofNonemptyList_append {E : ℕ} {ps qs : List (Fin E → ℝ)}
    (h₁ : ps ≠ []) (h₂ : qs ≠ []) :
    (ofNonemptyList (ps ++ qs) (List.append_ne_nil_of_left_ne_nil h₁ qs)).normTransition =
      (((ps.length + qs.length - 1 : ℕ) : ℝ)⁻¹) •
        (((ps.length - 1 : ℕ) : ℝ) • (ofNonemptyList ps h₁).normTransition +
          ((qs.length - 1 : ℕ) : ℝ) • (ofNonemptyList qs h₂).normTransition +
          outerProd (ps.getLast h₁) (qs.head h₂)) := by
  rw [ofNonemptyList_append h₁ h₂]
  exact normTransition_compose (List.length_pos_iff.mpr h₁) (List.length_pos_iff.mpr h₂)
    pairMassList_eq_zero_of_length_eq_one pairMassList_eq_zero_of_length_eq_one

end OrderedSignature

/-- The ordered adjacent-pair signature $S_I^{(1)}$ distinguishes executing $A$ before $B$ from
executing $B$ before $A$ (`main.tex:499`). -/
public theorem orderedSignature_distinguishes_AB_BA :
    OrderedSignature.ofNonemptyList [Pi.single (0 : Fin 2) (1 : ℝ), Pi.single 1 1]
        (List.cons_ne_nil _ _) ≠
      OrderedSignature.ofNonemptyList [Pi.single (1 : Fin 2) (1 : ℝ), Pi.single 0 1]
        (List.cons_ne_nil _ _) := by
  intro h
  have hfirst := congrArg (fun s ↦ s.first 0) h
  simp [OrderedSignature.ofNonemptyList_first] at hfirst

/-- The ordered adjacent-pair signature $S_I^{(1)}$ is not injective on longer route sequences:
`[e₀, e₁, e₀, e₂, e₀]` and `[e₀, e₂, e₀, e₁, e₀]` are distinct lists with identical signature
(`main.tex:499`). -/
public theorem orderedSignature_not_injective :
    let e₀ : Fin 3 → ℝ := Pi.single 0 1
    let e₁ : Fin 3 → ℝ := Pi.single 1 1
    let e₂ : Fin 3 → ℝ := Pi.single 2 1
    ([e₀, e₁, e₀, e₂, e₀] ≠ [e₀, e₂, e₀, e₁, e₀]) ∧
      OrderedSignature.ofNonemptyList [e₀, e₁, e₀, e₂, e₀] (List.cons_ne_nil _ _) =
        OrderedSignature.ofNonemptyList [e₀, e₂, e₀, e₁, e₀] (List.cons_ne_nil _ _) := by
  intro e₀ e₁ e₂
  refine ⟨?_, ?_⟩
  · intro h
    have h1 : e₁ = e₂ := by
      injection h with _ htail
      injection htail
    have hval := congrFun h1 1
    simp [e₁, e₂] at hval
  · refine OrderedSignature.ext rfl ?_ ?_ rfl rfl ?_
    · ext i
      fin_cases i <;> simp [OrderedSignature.ofNonemptyList_mass, e₀, e₁, e₂]
    · ext i j
      simp only [OrderedSignature.ofNonemptyList_pairMass, pairMassList_cons_cons,
        pairMassList_singleton, Matrix.add_apply, Matrix.zero_apply, outerProd_apply]
      ring
    · simp only [OrderedSignature.ofNonemptyList_dropped, droppedMass_cons, droppedMass_nil]
      ring

/-! ### Omitted-history / closure lower bound -/

/-- Any deterministic predictor $\chi$ depending only on the shared visible input $u$ incurs
error at least $\frac{1}{2}\|y - y'\|$ on at least one of two histories ending at $y$ and $y'$
(`main.tex:590-596`, `prop:closure`). -/
public theorem closure_omitted_history_lower_bound {I Y : Type*} [NormedAddCommGroup Y]
    (χ : I → Y) (u : I) (y y' : Y) :
    (1 / 2 : ℝ) * ‖y - y'‖ ≤ max ‖y - χ u‖ ‖y' - χ u‖ := by
  have htri : ‖y - y'‖ ≤ ‖y - χ u‖ + ‖y' - χ u‖ := by
    calc
      ‖y - y'‖ ≤ ‖y - χ u‖ + ‖χ u - y'‖ := norm_sub_le_norm_sub_add_norm_sub y (χ u) y'
      _ = ‖y - χ u‖ + ‖y' - χ u‖ := by rw [norm_sub_rev (χ u) y']
  have h1 : ‖y - χ u‖ ≤ max ‖y - χ u‖ ‖y' - χ u‖ := le_max_left _ _
  have h2 : ‖y' - χ u‖ ≤ max ‖y - χ u‖ ‖y' - χ u‖ := le_max_right _ _
  linarith

/-- Disjunctive form of `closure_omitted_history_lower_bound`: at least one of the two
histories suffers prediction error at least $\|y - y'\| / 2$
(`main.tex:590-596`, `prop:closure`). -/
public theorem closure_omitted_history_lower_bound_or {I Y : Type*} [NormedAddCommGroup Y]
    (χ : I → Y) (u : I) (y y' : Y) :
    ‖y - y'‖ / 2 ≤ ‖y - χ u‖ ∨ ‖y - y'‖ / 2 ≤ ‖y' - χ u‖ := by
  have h := closure_omitted_history_lower_bound χ u y y'
  rw [one_div, inv_mul_eq_div] at h
  exact le_max_iff.mp h

/-! ### Continuous phase decomposition -/

/-- Conditional average expert vector field
$\bar f_e = (\int_s^{s+\Delta} \pi_e(r)\,dr)^{-1} \int_s^{s+\Delta} \pi_e(r) f_e(r)\,dr$,
set to $0$ when the denominator vanishes (`main.tex:597-606`, `eq:phase-decomp`). -/
public noncomputable def condAvgField {E : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (π : ℝ → Fin E → ℝ) (f : Fin E → ℝ → Y)
    (s Δ : ℝ) (e : Fin E) : Y :=
  if ∫ r in s..(s + Δ), π r e = 0 then 0
  else (∫ r in s..(s + Δ), π r e)⁻¹ • ∫ r in s..(s + Δ), π r e • f e r

public theorem condAvgField_apply {E : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (π : ℝ → Fin E → ℝ) (f : Fin E → ℝ → Y)
    (s Δ : ℝ) (e : Fin E) :
    condAvgField π f s Δ e =
      if ∫ r in s..(s + Δ), π r e = 0 then 0
      else (∫ r in s..(s + Δ), π r e)⁻¹ • ∫ r in s..(s + Δ), π r e • f e r := by
  rfl

private theorem phase_decomp_term_eq {E : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {π : ℝ → Fin E → ℝ} {f : Fin E → ℝ → Y} {s Δ : ℝ}
    (hΔ : 0 < Δ) (e : Fin E)
    (hπ : ∀ᵐ r ∂volume.restrict (Set.Ioc s (s + Δ)), 0 ≤ π r e)
    (hintπ : IntervalIntegrable (fun r ↦ π r e) volume s (s + Δ)) :
    Δ • (contOccupancy π s Δ e • condAvgField π f s Δ e) =
      ∫ r in s..(s + Δ), π r e • f e r := by
  have hle : s ≤ s + Δ := by linarith
  by_cases hzero : ∫ r in s..(s + Δ), π r e = 0
  · simp only [contOccupancy_apply, condAvgField_apply, hzero, mul_zero, smul_zero, ↓reduceIte]
    rw [intervalIntegral.integral_of_le hle] at hzero ⊢
    have hint_ioc : IntegrableOn (fun r ↦ π r e) (Set.Ioc s (s + Δ)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hintπ
    have hae_zero : (fun r ↦ π r e) =ᵐ[volume.restrict (Set.Ioc s (s + Δ))] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hπ hint_ioc).mp hzero
    have hprod_zero :
        (fun r ↦ π r e • f e r) =ᵐ[volume.restrict (Set.Ioc s (s + Δ))] fun _ ↦ (0 : Y) := by
      filter_upwards [hae_zero] with r hr
      simp at hr
      simp [hr]
    rw [integral_congr_ae hprod_zero, integral_zero]
  · simp only [contOccupancy_apply, condAvgField_apply, hzero, ↓reduceIte]
    rw [smul_smul, smul_smul]
    have hcoeff : Δ * (Δ⁻¹ * ∫ r in s..(s + Δ), π r e) * (∫ r in s..(s + Δ), π r e)⁻¹ = 1 := by
      field_simp [hΔ.ne', hzero]
    rw [hcoeff, one_smul]

/-- Continuous phase decomposition under almost-everywhere nonnegativity of routing weights
(`main.tex:597-606`, `eq:phase-decomp`). -/
public theorem phase_decomp_integral_ae {E : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {π : ℝ → Fin E → ℝ} {f : Fin E → ℝ → Y} {z : ℝ → Y} {s Δ : ℝ}
    (hΔ : 0 < Δ)
    (hπ : ∀ e : Fin E, ∀ᵐ r ∂volume.restrict (Set.Ioc s (s + Δ)), 0 ≤ π r e)
    (hintπ : ∀ e : Fin E, IntervalIntegrable (fun r ↦ π r e) volume s (s + Δ))
    (hintf : ∀ e : Fin E, IntervalIntegrable (fun r ↦ π r e • f e r) volume s (s + Δ))
    (hz : z (s + Δ) - z s = ∫ r in s..(s + Δ), ∑ e : Fin E, π r e • f e r) :
    z (s + Δ) - z s = Δ • ∑ e : Fin E, contOccupancy π s Δ e • condAvgField π f s Δ e := by
  rw [hz, intervalIntegral_finset_sum fun e _ ↦ hintf e, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  exact (phase_decomp_term_eq hΔ e (hπ e) (hintπ e)).symm

/-- Continuous phase decomposition for pointwise nonnegative routing weights on $[s, s+\Delta]$
(`main.tex:597-606`, `eq:phase-decomp`). -/
public theorem phase_decomp_integral {E : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {π : ℝ → Fin E → ℝ} {f : Fin E → ℝ → Y} {z : ℝ → Y} {s Δ : ℝ}
    (hΔ : 0 < Δ)
    (hπ : ∀ e : Fin E, ∀ r ∈ Set.Icc s (s + Δ), 0 ≤ π r e)
    (hintπ : ∀ e : Fin E, IntervalIntegrable (fun r ↦ π r e) volume s (s + Δ))
    (hintf : ∀ e : Fin E, IntervalIntegrable (fun r ↦ π r e • f e r) volume s (s + Δ))
    (hz : z (s + Δ) - z s = ∫ r in s..(s + Δ), ∑ e : Fin E, π r e • f e r) :
    z (s + Δ) - z s = Δ • ∑ e : Fin E, contOccupancy π s Δ e • condAvgField π f s Δ e :=
  phase_decomp_integral_ae hΔ
    (fun e ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
      hπ e r (Set.Ioc_subset_Icc_self hr))
    hintπ hintf hz

/-- Continuous phase decomposition derived via the Fundamental Theorem of Calculus from
$\dot z(r) = \sum_e \pi_e(r) f_e(r)$ on $(s, s+\Delta)$ (`main.tex:597-606`, `eq:phase-decomp`). -/
public theorem phase_decomp_ftc {E : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {π : ℝ → Fin E → ℝ} {f : Fin E → ℝ → Y} {z : ℝ → Y}
    {s Δ : ℝ} (hΔ : 0 < Δ)
    (hπ : ∀ e : Fin E, ∀ r ∈ Set.Icc s (s + Δ), 0 ≤ π r e)
    (hintπ : ∀ e : Fin E, IntervalIntegrable (fun r ↦ π r e) volume s (s + Δ))
    (hintf : ∀ e : Fin E, IntervalIntegrable (fun r ↦ π r e • f e r) volume s (s + Δ))
    (hcont : ContinuousOn z (Set.Icc s (s + Δ)))
    (hderiv : ∀ r ∈ Set.Ioo s (s + Δ), HasDerivAt z (∑ e : Fin E, π r e • f e r) r) :
    z (s + Δ) - z s = Δ • ∑ e : Fin E, contOccupancy π s Δ e • condAvgField π f s Δ e := by
  have hint_sum :
      IntervalIntegrable (fun r ↦ ∑ e : Fin E, π r e • f e r) volume s (s + Δ) :=
    intervalIntegrable_finset_sum fun e _ ↦ hintf e
  have hz : z (s + Δ) - z s = ∫ r in s..(s + Δ), ∑ e : Fin E, π r e • f e r :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hcont hderiv hint_sum).symm
  exact phase_decomp_integral hΔ hπ hintπ hintf hz

/-- Non-degenerate concrete witness showing that the hypotheses of `contOccupancy_mem_stdSimplex`
and `phase_decomp_ftc` are jointly satisfiable on a non-constant routing trajectory and
non-constant expert vector fields. -/
public theorem phase_decomp_nonvacuity :
    let π : ℝ → Fin 2 → ℝ := fun r e ↦ if e = 0 then 1 - r else r
    let f : Fin 2 → ℝ → ℝ := fun e r ↦ if e = 0 then 1 else 2 * r
    let z : ℝ → ℝ := fun r ↦ r - r ^ 2 / 2 + 2 * r ^ 3 / 3
    (∀ r ∈ Set.Icc (0 : ℝ) 1, (∀ e : Fin 2, 0 ≤ π r e) ∧ ∑ e : Fin 2, π r e = 1) ∧
      ((∀ e : Fin 2, 0 ≤ contOccupancy π 0 1 e) ∧ ∑ e : Fin 2, contOccupancy π 0 1 e = 1) ∧
      z (0 + 1) - z 0 =
        (1 : ℝ) • ∑ e : Fin 2, contOccupancy π 0 1 e • condAvgField π f 0 1 e := by
  intro π f z
  have hπ_simp : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      (∀ e : Fin 2, 0 ≤ π r e) ∧ ∑ e : Fin 2, π r e = 1 := by
    intro r hr
    refine ⟨fun e ↦ ?_, ?_⟩
    · fin_cases e
      · simp only [π, Fin.zero_eta, ↓reduceIte]
        linarith [hr.2]
      · simp only [π]
        split_ifs with h
        · exact absurd h (by decide)
        · exact hr.1
    · simp only [Fin.sum_univ_two, π, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one]
      ring
  have hintπ : ∀ e : Fin 2, IntervalIntegrable (fun r ↦ π r e) volume 0 (0 + 1) := by
    intro e
    fin_cases e
    · exact (continuous_const.sub continuous_id).intervalIntegrable 0 (0 + 1)
    · exact continuous_id.intervalIntegrable 0 (0 + 1)
  have hintf : ∀ e : Fin 2, IntervalIntegrable (fun r ↦ π r e • f e r) volume 0 (0 + 1) := by
    intro e
    fin_cases e
    · have hcont : Continuous fun r : ℝ ↦ (1 - r) * 1 :=
        (continuous_const.sub continuous_id).mul continuous_const
      simpa [π, f] using hcont.intervalIntegrable 0 (0 + 1)
    · have hcont : Continuous fun r : ℝ ↦ r * (2 * r) :=
        continuous_id.mul (continuous_const.mul continuous_id)
      simpa [π, f] using hcont.intervalIntegrable 0 (0 + 1)
  have hcontz : ContinuousOn z (Set.Icc (0 : ℝ) (0 + 1)) := by
    have hcont : Continuous z := by
      dsimp [z]
      fun_prop
    exact hcont.continuousOn
  have hderivz : ∀ r ∈ Set.Ioo (0 : ℝ) (0 + 1),
      HasDerivAt z (∑ e : Fin 2, π r e • f e r) r := by
    intro r _
    have hd1 : HasDerivAt (fun x : ℝ ↦ x) 1 r := hasDerivAt_id r
    have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) (2 * r ^ (2 - 1) / 2) r :=
      (hasDerivAt_pow 2 r).div_const 2
    have hd3 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 3 / 3) (2 * (3 * r ^ (3 - 1)) / 3) r :=
      ((hasDerivAt_pow 3 r).const_mul 2).div_const 3
    have hd : HasDerivAt z (1 - 2 * r ^ (2 - 1) / 2 + 2 * (3 * r ^ (3 - 1)) / 3) r :=
      (hd1.sub hd2).add hd3
    convert hd using 1
    simp only [Fin.sum_univ_two, π, f, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, smul_eq_mul]
    ring
  refine ⟨hπ_simp, contOccupancy_mem_stdSimplex one_pos hintπ (by simpa using hπ_simp), ?_⟩
  exact phase_decomp_ftc one_pos (fun e r hr ↦ (hπ_simp r (by simpa using hr)).1 e)
    hintπ hintf hcontz hderivz

end

end Papers.arxiv_2610_14413
