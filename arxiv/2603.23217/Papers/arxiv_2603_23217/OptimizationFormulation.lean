module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinran Fang, Wei Feng, Yanmin Wang, Yunfei
   Chen, Baoquan Ren, Ning Ge, Shi Jin, "Joint Task Orchestration and Resource Optimization for
   SC3 Closed Loop in 6G Networks", arXiv:2603.23217 (v1), https://arxiv.org/abs/2603.23217.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.PerspectiveConcave
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2603_23217.ClosedLoopModel

import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint Sensor-Actuator Pairing, Problem Decomposition, and Convexity of (P3)

Formalization of the system-level mixed-integer nonlinear optimization problem `(P1)`, its fixed-
pairing continuous subproblem `(P2)`, the reformulated convex resource allocation problem `(P3)`,
and Theorem 1 (convexity of `(P3)`) from Section III and the Appendix of Fang et al., "Joint Task
Orchestration and Resource Optimization for $\mathbf{SC}^3$ Closed Loop in 6G Networks"
(`arXiv:2603.23217v1`).

## Main declarations

- **Valid sensor-actuator pairing matrices**: `IsValidPairing`, `pairingOfMap`,
  `isValidPairing_pairingOfMap`, `isValidPairing_iff_exists_injective`, `sum_pairingOfMap_mul`,
  `cnerValue_pairingOfMap`, `compCycleTime_pairingOfMap`.
- **Optimization formulations `(P1)`, `(P2)`, and `(P3)`**: `IsP1Feasible`, `IsP2Feasible`,
  `P3Decision`, `p3Objective`, `IsP3Feasible`, `p3FeasibleSet`, `P3IneqIdx`,
  `p3NonlinearProgram`, `isP3Feasible_iff_nonlinearProgram`.
- **Structural reductions and optimality properties**: `isP1Feasible_pairingOfMap_iff`,
  `isP1Feasible_iff_exists_pairing_p2`, `ulRateCap_monotone_power`, `ulRateCap_strictMono_power`,
  `p2_optimal_ulPower`, `p2_optimal_ulPower_eq_of_isOptimal`, `compCycleTime_pairingOfMap_le_iff`,
  `p3_cner_tightness`, `p3_cner_tightness_of_isOptimal`.
- **Convexity of `(P3)` (Theorem 1)**: `lqrCostBound_eq_expRateBarrier`,
  `p3_lqrBound_secondDeriv_eq`, `p3_lqrBound_secondDeriv_pos`, `p3_ratePerspective_hessian_psd`,
  `convex_p3FeasibleSet`, `convex_p3NonlinearProgram_feasibleSet`, `convexOn_p3Objective`,
  `p3FeasibleSet_nonempty_witness`.

## Source correspondence

- Section III-A, `\eqref{16b}`--`\eqref{16o}`: `IsValidPairing`, `pairingOfMap`,
  `isValidPairing_pairingOfMap`, `isValidPairing_iff_exists_injective`, `IsP1Feasible`.
- Section III-B-2, `\eqref{20b}`--`\eqref{20f}`, `\eqref{21}`: `IsP2Feasible`,
  `isP1Feasible_pairingOfMap_iff`, `isP1Feasible_iff_exists_pairing_p2`, `p2_optimal_ulPower`,
  `p2_optimal_ulPower_eq_of_isOptimal`, `compCycleTime_pairingOfMap_le_iff`.
- Section III-B-2, `\eqref{25b}`--`\eqref{25k}`: `P3Decision`, `p3Objective`, `IsP3Feasible`,
  `p3FeasibleSet`, `p3NonlinearProgram`, `p3_cner_tightness`, `p3_cner_tightness_of_isOptimal`.
- Section III-B-2 & Appendix, Theorem 1: `lqrCostBound_eq_expRateBarrier`,
  `p3_lqrBound_secondDeriv_eq`, `p3_lqrBound_secondDeriv_pos`, `p3_ratePerspective_hessian_psd`,
  `convex_p3FeasibleSet`, `convex_p3NonlinearProgram_feasibleSet`, `convexOn_p3Objective`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Real Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2603_23217

/-! ### Valid sensor-actuator pairing matrices -/

section PairingMatrix

/-- Predicate stating that `a : Fin S → Fin K → ℝ` is a valid binary one-to-one sensor-actuator
pairing matrix respecting the effective sensor sets `effSets : Fin K → Finset (Fin S)`:
entries lie in `{0, 1}`, each sensor is assigned to at most one actuator, each actuator is paired
with exactly one sensor, and `a s k = 0` whenever `s ∉ effSets k`. -/
def IsValidPairing {S K : ℕ} (effSets : Fin K → Finset (Fin S)) (a : Fin S → Fin K → ℝ) : Prop :=
  (∀ s k, a s k = 0 ∨ a s k = 1) ∧
    (∀ s, ∑ k : Fin K, a s k ≤ 1) ∧
    (∀ k, ∑ s : Fin S, a s k = 1) ∧
    (∀ s k, s ∉ effSets k → a s k = 0)

/-- Definitional formula for `IsValidPairing`. -/
theorem isValidPairing_def {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    (a : Fin S → Fin K → ℝ) :
    IsValidPairing effSets a =
      ((∀ s k, a s k = 0 ∨ a s k = 1) ∧
        (∀ s, ∑ k : Fin K, a s k ≤ 1) ∧
        (∀ k, ∑ s : Fin S, a s k = 1) ∧
        (∀ s k, s ∉ effSets k → a s k = 0)) := rfl

/-- Characterization of `IsValidPairing`. -/
@[simp, grind =]
lemma isValidPairing_iff {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    (a : Fin S → Fin K → ℝ) :
    IsValidPairing effSets a ↔
      (∀ s k, a s k = 0 ∨ a s k = 1) ∧
        (∀ s, ∑ k : Fin K, a s k ≤ 1) ∧
        (∀ k, ∑ s : Fin S, a s k = 1) ∧
        (∀ s k, s ∉ effSets k → a s k = 0) := Iff.rfl

/-- Indicator pairing matrix induced by an assignment `sel : Fin K → Fin S` sending actuator `k`
to sensor `sel k`. -/
def pairingOfMap {S K : ℕ} (sel : Fin K → Fin S) (s : Fin S) (k : Fin K) : ℝ :=
  if s = sel k then 1 else 0

/-- Definitional formula for `pairingOfMap`. -/
theorem pairingOfMap_def {S K : ℕ} (sel : Fin K → Fin S) :
    pairingOfMap sel = fun s k ↦ if s = sel k then 1 else 0 := rfl

/-- Evaluation of `pairingOfMap`. -/
@[simp, grind =]
lemma pairingOfMap_apply {S K : ℕ} (sel : Fin K → Fin S) (s : Fin S) (k : Fin K) :
    pairingOfMap sel s k = if s = sel k then 1 else 0 := rfl

/-- Any injective sensor assignment `sel : Fin K → Fin S` with `sel k ∈ effSets k` induces a valid
pairing matrix `pairingOfMap sel`. -/
theorem isValidPairing_pairingOfMap {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    {sel : Fin K → Fin S} (hinj : Function.Injective sel) (heff : ∀ k, sel k ∈ effSets k) :
    IsValidPairing effSets (pairingOfMap sel) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s k
    by_cases h : s = sel k <;> simp [pairingOfMap_apply, h]
  · intro s
    by_cases hex : ∃ k₀ : Fin K, sel k₀ = s
    · rcases hex with ⟨k₀, rfl⟩
      have hiff : ∀ k : Fin K, (sel k₀ = sel k) ↔ k = k₀ := fun k ↦
        ⟨fun h ↦ (hinj h).symm, fun h ↦ by rw [h]⟩
      simp [pairingOfMap_apply, hiff]
    · push Not at hex
      simp [pairingOfMap_apply, Ne.symm (hex _)]
  · intro k
    simp [pairingOfMap_apply]
  · intro s k hs
    have hne : s ≠ sel k := fun h ↦ hs (h ▸ heff k)
    simp [pairingOfMap_apply, hne]

/-- Every valid pairing matrix `a` arises from a unique injective map `sel : Fin K → Fin S`
satisfying `∀ k, sel k ∈ effSets k`. -/
theorem isValidPairing_iff_exists_injective {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    (a : Fin S → Fin K → ℝ) :
    IsValidPairing effSets a ↔
      ∃! sel : Fin K → Fin S,
        Function.Injective sel ∧ (∀ k, sel k ∈ effSets k) ∧ a = pairingOfMap sel := by
  constructor
  · intro ha
    rcases ha with ⟨hbin, hrow, hcol, heff⟩
    have ha_nonneg : ∀ s k, 0 ≤ a s k := fun s k ↦ by
      rcases hbin s k with h0 | h1 <;> linarith
    have hex : ∀ k : Fin K, ∃ s : Fin S, a s k = 1 := fun k ↦ by
      have hne : ∑ s : Fin S, a s k ≠ 0 := by rw [hcol k]; exact one_ne_zero
      rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨s, _, hs⟩
      rcases hbin s k with h0 | h1
      · exact absurd h0 hs
      · exact ⟨s, h1⟩
    let sel : Fin K → Fin S := fun k ↦ Classical.choose (hex k)
    have hsel : ∀ k : Fin K, a (sel k) k = 1 := fun k ↦ Classical.choose_spec (hex k)
    have ha_eq : a = pairingOfMap sel := by
      funext s k
      by_cases hs : s = sel k
      · simp [pairingOfMap_apply, hs, hsel k]
      · simp only [pairingOfMap_apply, hs, ↓reduceIte]
        by_contra hne0
        have ha1 : a s k = 1 := (hbin s k).resolve_left hne0
        have hpair_le : a (sel k) k + a s k ≤ ∑ s' : Fin S, a s' k := by
          have hsub : ({sel k, s} : Finset (Fin S)) ⊆ Finset.univ := Finset.subset_univ _
          have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s' _ _ ↦ ha_nonneg s' k)
          rw [Finset.sum_pair (Ne.symm hs)] at hsum
          exact hsum
        linarith [hsel k, hcol k]
    have hinj : Function.Injective sel := by
      intro k₁ k₂ hseq
      by_contra hne
      have hpair_le : a (sel k₁) k₁ + a (sel k₁) k₂ ≤ ∑ k : Fin K, a (sel k₁) k := by
        have hsub : ({k₁, k₂} : Finset (Fin K)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦ ha_nonneg (sel k₁) k)
        rw [Finset.sum_pair hne] at hsum
        exact hsum
      have h1 : a (sel k₁) k₁ = 1 := hsel k₁
      have h2 : a (sel k₁) k₂ = 1 := by rw [hseq]; exact hsel k₂
      linarith [hrow (sel k₁)]
    have hsel_eff : ∀ k : Fin K, sel k ∈ effSets k := fun k ↦ by
      by_contra hnot
      have h0 := heff (sel k) k hnot
      linarith [hsel k]
    refine ⟨sel, ⟨hinj, hsel_eff, ha_eq⟩, ?_⟩
    rintro sel' ⟨_, _, ha_eq'⟩
    funext k
    have h1 : pairingOfMap sel' (sel k) k = 1 := by
      have h := congrFun (congrFun (ha_eq.symm.trans ha_eq') (sel k)) k
      simpa [pairingOfMap_apply] using h.symm
    simp only [pairingOfMap_apply, ite_eq_left_iff, zero_ne_one, imp_false, Decidable.not_not] at h1
    exact h1.symm
  · rintro ⟨sel, ⟨hinj, heff, rfl⟩, _⟩
    exact isValidPairing_pairingOfMap effSets hinj heff

/-- Summing `pairingOfMap sel s k * f s` over all sensors collapses to `f (sel k)`. -/
theorem sum_pairingOfMap_mul {S K : ℕ} (sel : Fin K → Fin S) (f : Fin S → ℝ) (k : Fin K) :
    ∑ s : Fin S, pairingOfMap sel s k * f s = f (sel k) := by
  classical
  simp [pairingOfMap_apply]

/-- Under a deterministic pairing `pairingOfMap sel`, `cnerValue` simplifies to
`min (ρ (sel k) * Du k) (Dd k)`. -/
theorem cnerValue_pairingOfMap {S K : ℕ} (ρ : Fin S → ℝ) (sel : Fin K → Fin S)
    (Du Dd : Fin K → ℝ) (k : Fin K) :
    cnerValue ρ (pairingOfMap sel) Du Dd k = min (ρ (sel k) * Du k) (Dd k) :=
  cnerValue_eq_of_pairing ρ (pairingOfMap sel) Du Dd k (sel k) (fun _ ↦ rfl)

/-- Under a deterministic pairing `pairingOfMap sel`, `compCycleTime` simplifies to
`(γ (sel k) * Du) / f`. -/
theorem compCycleTime_pairingOfMap {S K : ℕ} (γ : Fin S → ℝ) (sel : Fin K → Fin S)
    (Du f : ℝ) (k : Fin K) :
    compCycleTime γ (fun s ↦ pairingOfMap sel s k) Du f = (γ (sel k) * Du) / f := by
  rw [compCycleTime_def, sum_pairingOfMap_mul]

end PairingMatrix

/-! ### Optimization formulations (P1), (P2), and (P3) -/

section ProblemFormulations

/-- Feasibility predicate for the joint sensor-actuator pairing and resource allocation MINLP
problem `(P1)` over `S` sensors and `K` actuators with decision variables
`(a, pU, B, f, pD, Du, Dd, Dsc, l)`. -/
def IsP1Feasible {S K : ℕ} (n : Fin K → ℕ) (nv detM detA trSigmaS : Fin K → ℝ)
    (ρ γ : Fin S → ℝ) (tU tD tC : Fin K → ℝ) (hUSq : Fin S → ℝ) (hDSq : Fin K → ℝ)
    (N0 : ℝ) (pUMax : Fin S → ℝ) (pDMax BMax fMax : ℝ) (effSets : Fin K → Finset (Fin S))
    (a : Fin S → Fin K → ℝ) (pU : Fin S → ℝ) (B f pD Du Dd Dsc l : Fin K → ℝ) : Prop :=
  (∀ k, lqrCostBound (n k) (nv k) (detM k) (detA k) (trSigmaS k) (Dsc k) ≤ l k) ∧
    (∀ k, Real.logb 2 |detA k| < Dsc k) ∧
    (∀ k, Dsc k ≤ cnerValue ρ a Du Dd k) ∧
    (∀ k, Du k ≤ ∑ s : Fin S, a s k * ulRateCap (tU k) (B k) (pU s) (hUSq s) N0) ∧
    (∀ k, Dd k ≤ dlRateCap (tD k) (B k) (pD k) (hDSq k) N0) ∧
    (∀ k, compCycleTime γ (fun s ↦ a s k) (Du k) (f k) ≤ tC k) ∧
    (∀ s, pU s ≤ pUMax s) ∧
    (∑ k : Fin K, pD k ≤ pDMax) ∧
    (∑ k : Fin K, B k ≤ BMax) ∧
    (∑ k : Fin K, f k ≤ fMax) ∧
    (∀ k, 0 ≤ B k) ∧
    (∀ k, 0 ≤ f k) ∧
    (∀ k, 0 ≤ pD k) ∧
    (∀ s, 0 ≤ pU s) ∧
    IsValidPairing effSets a

/-- Definitional formula for `IsP1Feasible`. -/
theorem isP1Feasible_def {S K : ℕ} (n : Fin K → ℕ) (nv detM detA trSigmaS : Fin K → ℝ)
    (ρ γ : Fin S → ℝ) (tU tD tC : Fin K → ℝ) (hUSq : Fin S → ℝ) (hDSq : Fin K → ℝ)
    (N0 : ℝ) (pUMax : Fin S → ℝ) (pDMax BMax fMax : ℝ) (effSets : Fin K → Finset (Fin S))
    (a : Fin S → Fin K → ℝ) (pU : Fin S → ℝ) (B f pD Du Dd Dsc l : Fin K → ℝ) :
    IsP1Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax
        effSets a pU B f pD Du Dd Dsc l =
      ((∀ k, lqrCostBound (n k) (nv k) (detM k) (detA k) (trSigmaS k) (Dsc k) ≤ l k) ∧
        (∀ k, Real.logb 2 |detA k| < Dsc k) ∧
        (∀ k, Dsc k ≤ cnerValue ρ a Du Dd k) ∧
        (∀ k, Du k ≤ ∑ s : Fin S, a s k * ulRateCap (tU k) (B k) (pU s) (hUSq s) N0) ∧
        (∀ k, Dd k ≤ dlRateCap (tD k) (B k) (pD k) (hDSq k) N0) ∧
        (∀ k, compCycleTime γ (fun s ↦ a s k) (Du k) (f k) ≤ tC k) ∧
        (∀ s, pU s ≤ pUMax s) ∧
        (∑ k : Fin K, pD k ≤ pDMax) ∧
        (∑ k : Fin K, B k ≤ BMax) ∧
        (∑ k : Fin K, f k ≤ fMax) ∧
        (∀ k, 0 ≤ B k) ∧
        (∀ k, 0 ≤ f k) ∧
        (∀ k, 0 ≤ pD k) ∧
        (∀ s, 0 ≤ pU s) ∧
        IsValidPairing effSets a) := rfl

/-- Characterization of `IsP1Feasible`. -/
@[simp, grind =]
lemma isP1Feasible_iff {S K : ℕ} (n : Fin K → ℕ) (nv detM detA trSigmaS : Fin K → ℝ)
    (ρ γ : Fin S → ℝ) (tU tD tC : Fin K → ℝ) (hUSq : Fin S → ℝ) (hDSq : Fin K → ℝ)
    (N0 : ℝ) (pUMax : Fin S → ℝ) (pDMax BMax fMax : ℝ) (effSets : Fin K → Finset (Fin S))
    (a : Fin S → Fin K → ℝ) (pU : Fin S → ℝ) (B f pD Du Dd Dsc l : Fin K → ℝ) :
    IsP1Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax
        effSets a pU B f pD Du Dd Dsc l ↔
      (∀ k, lqrCostBound (n k) (nv k) (detM k) (detA k) (trSigmaS k) (Dsc k) ≤ l k) ∧
        (∀ k, Real.logb 2 |detA k| < Dsc k) ∧
        (∀ k, Dsc k ≤ cnerValue ρ a Du Dd k) ∧
        (∀ k, Du k ≤ ∑ s : Fin S, a s k * ulRateCap (tU k) (B k) (pU s) (hUSq s) N0) ∧
        (∀ k, Dd k ≤ dlRateCap (tD k) (B k) (pD k) (hDSq k) N0) ∧
        (∀ k, compCycleTime γ (fun s ↦ a s k) (Du k) (f k) ≤ tC k) ∧
        (∀ s, pU s ≤ pUMax s) ∧
        (∑ k : Fin K, pD k ≤ pDMax) ∧
        (∑ k : Fin K, B k ≤ BMax) ∧
        (∑ k : Fin K, f k ≤ fMax) ∧
        (∀ k, 0 ≤ B k) ∧
        (∀ k, 0 ≤ f k) ∧
        (∀ k, 0 ≤ pD k) ∧
        (∀ s, 0 ≤ pU s) ∧
        IsValidPairing effSets a := Iff.rfl

/-- Feasibility predicate for the fixed-pairing continuous resource allocation problem `(P2)`
given pairing assignment `sel : Fin K → Fin S`. -/
def IsP2Feasible {S K : ℕ} (n : Fin K → ℕ) (nv detM detA trSigmaS : Fin K → ℝ)
    (ρ γ : Fin S → ℝ) (tU tD tC : Fin K → ℝ) (hUSq : Fin S → ℝ) (hDSq : Fin K → ℝ)
    (N0 : ℝ) (pUMax : Fin S → ℝ) (pDMax BMax fMax : ℝ) (sel : Fin K → Fin S)
    (pU : Fin S → ℝ) (B f pD Du Dd Dsc l : Fin K → ℝ) : Prop :=
  (∀ k, lqrCostBound (n k) (nv k) (detM k) (detA k) (trSigmaS k) (Dsc k) ≤ l k) ∧
    (∀ k, Real.logb 2 |detA k| < Dsc k) ∧
    (∀ k, Dsc k ≤ min (ρ (sel k) * Du k) (Dd k)) ∧
    (∀ k, Du k ≤ ulRateCap (tU k) (B k) (pU (sel k)) (hUSq (sel k)) N0) ∧
    (∀ k, Dd k ≤ dlRateCap (tD k) (B k) (pD k) (hDSq k) N0) ∧
    (∀ k, (γ (sel k) * Du k) / f k ≤ tC k) ∧
    (∀ s, pU s ≤ pUMax s) ∧
    (∑ k : Fin K, pD k ≤ pDMax) ∧
    (∑ k : Fin K, B k ≤ BMax) ∧
    (∑ k : Fin K, f k ≤ fMax) ∧
    (∀ k, 0 ≤ B k) ∧
    (∀ k, 0 ≤ f k) ∧
    (∀ k, 0 ≤ pD k) ∧
    (∀ s, 0 ≤ pU s)

/-- Definitional formula for `IsP2Feasible`. -/
theorem isP2Feasible_def {S K : ℕ} (n : Fin K → ℕ) (nv detM detA trSigmaS : Fin K → ℝ)
    (ρ γ : Fin S → ℝ) (tU tD tC : Fin K → ℝ) (hUSq : Fin S → ℝ) (hDSq : Fin K → ℝ)
    (N0 : ℝ) (pUMax : Fin S → ℝ) (pDMax BMax fMax : ℝ) (sel : Fin K → Fin S)
    (pU : Fin S → ℝ) (B f pD Du Dd Dsc l : Fin K → ℝ) :
    IsP2Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax
        sel pU B f pD Du Dd Dsc l =
      ((∀ k, lqrCostBound (n k) (nv k) (detM k) (detA k) (trSigmaS k) (Dsc k) ≤ l k) ∧
        (∀ k, Real.logb 2 |detA k| < Dsc k) ∧
        (∀ k, Dsc k ≤ min (ρ (sel k) * Du k) (Dd k)) ∧
        (∀ k, Du k ≤ ulRateCap (tU k) (B k) (pU (sel k)) (hUSq (sel k)) N0) ∧
        (∀ k, Dd k ≤ dlRateCap (tD k) (B k) (pD k) (hDSq k) N0) ∧
        (∀ k, (γ (sel k) * Du k) / f k ≤ tC k) ∧
        (∀ s, pU s ≤ pUMax s) ∧
        (∑ k : Fin K, pD k ≤ pDMax) ∧
        (∑ k : Fin K, B k ≤ BMax) ∧
        (∑ k : Fin K, f k ≤ fMax) ∧
        (∀ k, 0 ≤ B k) ∧
        (∀ k, 0 ≤ f k) ∧
        (∀ k, 0 ≤ pD k) ∧
        (∀ s, 0 ≤ pU s)) := rfl

/-- Characterization of `IsP2Feasible`. -/
@[simp, grind =]
lemma isP2Feasible_iff {S K : ℕ} (n : Fin K → ℕ) (nv detM detA trSigmaS : Fin K → ℝ)
    (ρ γ : Fin S → ℝ) (tU tD tC : Fin K → ℝ) (hUSq : Fin S → ℝ) (hDSq : Fin K → ℝ)
    (N0 : ℝ) (pUMax : Fin S → ℝ) (pDMax BMax fMax : ℝ) (sel : Fin K → Fin S)
    (pU : Fin S → ℝ) (B f pD Du Dd Dsc l : Fin K → ℝ) :
    IsP2Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax
        sel pU B f pD Du Dd Dsc l ↔
      (∀ k, lqrCostBound (n k) (nv k) (detM k) (detA k) (trSigmaS k) (Dsc k) ≤ l k) ∧
        (∀ k, Real.logb 2 |detA k| < Dsc k) ∧
        (∀ k, Dsc k ≤ min (ρ (sel k) * Du k) (Dd k)) ∧
        (∀ k, Du k ≤ ulRateCap (tU k) (B k) (pU (sel k)) (hUSq (sel k)) N0) ∧
        (∀ k, Dd k ≤ dlRateCap (tD k) (B k) (pD k) (hDSq k) N0) ∧
        (∀ k, (γ (sel k) * Du k) / f k ≤ tC k) ∧
        (∀ s, pU s ≤ pUMax s) ∧
        (∑ k : Fin K, pD k ≤ pDMax) ∧
        (∑ k : Fin K, B k ≤ BMax) ∧
        (∑ k : Fin K, f k ≤ fMax) ∧
        (∀ k, 0 ≤ B k) ∧
        (∀ k, 0 ≤ f k) ∧
        (∀ k, 0 ≤ pD k) ∧
        (∀ s, 0 ≤ pU s) := Iff.rfl

/-- For a fixed injective pairing `sel` within the effective sensor sets `effSets`, `(P1)`
feasibility with `a = pairingOfMap sel` is equivalent to `(P2)` feasibility. -/
theorem isP1Feasible_pairingOfMap_iff {S K : ℕ} (n : Fin K → ℕ) (nv detM detA trSigmaS : Fin K → ℝ)
    (ρ γ : Fin S → ℝ) (tU tD tC : Fin K → ℝ) (hUSq : Fin S → ℝ) (hDSq : Fin K → ℝ)
    (N0 : ℝ) (pUMax : Fin S → ℝ) (pDMax BMax fMax : ℝ) (effSets : Fin K → Finset (Fin S))
    {sel : Fin K → Fin S} (hinj : Function.Injective sel) (heff : ∀ k, sel k ∈ effSets k)
    (pU : Fin S → ℝ) (B f pD Du Dd Dsc l : Fin K → ℝ) :
    IsP1Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax
        effSets (pairingOfMap sel) pU B f pD Du Dd Dsc l ↔
      IsP2Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax
        sel pU B f pD Du Dd Dsc l := by
  simp only [isP1Feasible_iff, isP2Feasible_iff, cnerValue_pairingOfMap, sum_pairingOfMap_mul,
    compCycleTime_pairingOfMap, isValidPairing_pairingOfMap effSets hinj heff, and_true]

/-- Decomposition of `(P1)` feasibility across valid pairings: a tuple is `(P1)`-feasible if and
only if its pairing matrix is induced by an injective assignment `sel` within `effSets` for which
the continuous variables are `(P2)`-feasible. -/
theorem isP1Feasible_iff_exists_pairing_p2 {S K : ℕ} (n : Fin K → ℕ)
    (nv detM detA trSigmaS : Fin K → ℝ) (ρ γ : Fin S → ℝ) (tU tD tC : Fin K → ℝ)
    (hUSq : Fin S → ℝ) (hDSq : Fin K → ℝ) (N0 : ℝ) (pUMax : Fin S → ℝ) (pDMax BMax fMax : ℝ)
    (effSets : Fin K → Finset (Fin S)) (a : Fin S → Fin K → ℝ) (pU : Fin S → ℝ)
    (B f pD Du Dd Dsc l : Fin K → ℝ) :
    IsP1Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax
        effSets a pU B f pD Du Dd Dsc l ↔
      ∃ sel : Fin K → Fin S,
        Function.Injective sel ∧
        (∀ k, sel k ∈ effSets k) ∧
        a = pairingOfMap sel ∧
        IsP2Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax
          sel pU B f pD Du Dd Dsc l := by
  constructor
  · intro hp1
    have hval : IsValidPairing effSets a := hp1.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rcases (isValidPairing_iff_exists_injective effSets a).mp hval with ⟨sel, ⟨hinj, heff, rfl⟩, _⟩
    exact ⟨sel, hinj, heff, rfl,
      (isP1Feasible_pairingOfMap_iff n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax
        pDMax BMax fMax effSets hinj heff pU B f pD Du Dd Dsc l).mp hp1⟩
  · rintro ⟨sel, hinj, heff, rfl, hp2⟩
    exact (isP1Feasible_pairingOfMap_iff n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax
      pDMax BMax fMax effSets hinj heff pU B f pD Du Dd Dsc l).mpr hp2

/-- Monotonicity of `ulRateCap` with respect to transmit power `pU` under nonnegative parameters
and strictly positive noise PSD `N0`. -/
theorem ulRateCap_monotone_power {tU B hGainSq N0 p₁ p₂ : ℝ} (ht : 0 ≤ tU) (hB : 0 ≤ B)
    (hh : 0 ≤ hGainSq) (hN : 0 < N0) (hp₁ : 0 ≤ p₁) (hp : p₁ ≤ p₂) :
    ulRateCap tU B p₁ hGainSq N0 ≤ ulRateCap tU B p₂ hGainSq N0 := by
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · simp
  · rw [ulRateCap_def, ulRateCap_def]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ht hB_pos.le)
    refine Real.logb_le_logb_of_le one_lt_two ?_ ?_
    · linarith [div_nonneg (mul_nonneg hp₁ hh) (mul_pos hN hB_pos).le]
    · gcongr

/-- Strict monotonicity of `ulRateCap` with respect to transmit power `pU` when all channel and
duration parameters are strictly positive. -/
theorem ulRateCap_strictMono_power {tU B hGainSq N0 p₁ p₂ : ℝ} (ht : 0 < tU) (hB : 0 < B)
    (hh : 0 < hGainSq) (hN : 0 < N0) (hp₁ : 0 ≤ p₁) (hp : p₁ < p₂) :
    ulRateCap tU B p₁ hGainSq N0 < ulRateCap tU B p₂ hGainSq N0 := by
  rw [ulRateCap_def, ulRateCap_def]
  refine mul_lt_mul_of_pos_left ?_ (mul_pos ht hB)
  refine Real.logb_lt_logb one_lt_two ?_ ?_
  · linarith [div_nonneg (mul_nonneg hp₁ hh.le) (mul_pos hN hB).le]
  · gcongr

/-- Optimality of maximum uplink transmit power in `(P2)`: replacing `pU` by the selected-sensor
maximum power profile `fun s ↦ if ∃ k, sel k = s then pUMax s else 0` preserves `(P2)` feasibility
with the exact same objective value `∑ k, l k`, and strictly increases the uplink rate bound on
every active loop `k` where `pU (sel k) < pUMax (sel k)`. -/
theorem p2_optimal_ulPower {S K : ℕ} (n : Fin K → ℕ) (nv detM detA trSigmaS : Fin K → ℝ)
    (ρ γ : Fin S → ℝ) (tU tD tC : Fin K → ℝ) (hUSq : Fin S → ℝ) (hDSq : Fin K → ℝ)
    (N0 : ℝ) (pUMax : Fin S → ℝ) (pDMax BMax fMax : ℝ) (sel : Fin K → Fin S)
    (pU : Fin S → ℝ) (B f pD Du Dd Dsc l : Fin K → ℝ)
    (htU : ∀ k, 0 ≤ tU k) (hhU : ∀ k, 0 ≤ hUSq (sel k)) (hN0 : 0 < N0)
    (hp2 : IsP2Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax
      sel pU B f pD Du Dd Dsc l) :
    IsP2Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax
        sel (fun s ↦ if ∃ k, sel k = s then pUMax s else 0) B f pD Du Dd Dsc l ∧
      (∑ k : Fin K, l k = ∑ k : Fin K, l k) ∧
      (∀ k, 0 < tU k → 0 < B k → 0 < hUSq (sel k) → pU (sel k) < pUMax (sel k) →
        ulRateCap (tU k) (B k) (pU (sel k)) (hUSq (sel k)) N0 <
          ulRateCap (tU k) (B k)
            ((fun s ↦ if ∃ k', sel k' = s then pUMax s else 0) (sel k)) (hUSq (sel k)) N0) := by
  classical
  rcases hp2 with ⟨hlqr, hstab, hcner, hDu, hDd, hcomp, hpUmax, hpDmax, hBmax, hfmax,
    hBnn, hfnn, hpDnn, hpUnn⟩
  let pUStar : Fin S → ℝ := fun s ↦ if ∃ k, sel k = s then pUMax s else 0
  have hpUStar_sel : ∀ k : Fin K, pUStar (sel k) = pUMax (sel k) := fun k ↦ by
    simp [pUStar]
  have hpUStar_nonneg : ∀ s : Fin S, 0 ≤ pUStar s := fun s ↦ by
    by_cases hex : ∃ k, sel k = s
    · simp only [pUStar, hex, ↓reduceIte]
      exact le_trans (hpUnn s) (hpUmax s)
    · simp [pUStar, hex]
  have hpUStar_le : ∀ s : Fin S, pUStar s ≤ pUMax s := fun s ↦ by
    by_cases hex : ∃ k, sel k = s
    · simp [pUStar, hex]
    · simp only [pUStar, hex, ↓reduceIte]
      exact le_trans (hpUnn s) (hpUmax s)
  refine ⟨?_, rfl, ?_⟩
  · refine ⟨hlqr, hstab, hcner, ?_, hDd, hcomp, hpUStar_le, hpDmax, hBmax, hfmax,
      hBnn, hfnn, hpDnn, hpUStar_nonneg⟩
    intro k
    change Du k ≤ ulRateCap (tU k) (B k) (pUStar (sel k)) (hUSq (sel k)) N0
    rw [hpUStar_sel k]
    exact le_trans (hDu k) (ulRateCap_monotone_power (htU k) (hBnn k) (hhU k) hN0
      (hpUnn (sel k)) (hpUmax (sel k)))
  · intro k ht hB hh hlt
    change ulRateCap (tU k) (B k) (pU (sel k)) (hUSq (sel k)) N0 <
      ulRateCap (tU k) (B k) (pUStar (sel k)) (hUSq (sel k)) N0
    rw [hpUStar_sel k]
    exact ulRateCap_strictMono_power ht hB hh hN0 (hpUnn (sel k)) hlt

/-- Necessity direction of optimal uplink transmit power in `(P2)`: if `(pU, B, f, pD, Du, Dd,
Dsc, l)` is optimal for `(P2)` among all `(P2)`-feasible profiles, then on every active loop `k`
where uplink rate is tight (`Du k = ulRateCap ...`), downlink and computing latency have strict
slack (`ρ (sel k) * Du k < Dd k`, `γ (sel k) * Du k < tC k * f k`), and `0 < tU k`, `0 < B k`,
`0 < hUSq (sel k)`, `0 < ρ (sel k)`, `0 < f k`, and `0 < nv k * |detM k| ^ (1 / (n k : ℝ))`, the
selected sensor must transmit at full power `pU (sel k) = pUMax (sel k)`. -/
theorem p2_optimal_ulPower_eq_of_isOptimal {S K : ℕ} (n : Fin K → ℕ)
    (nv detM detA trSigmaS : Fin K → ℝ) (ρ γ : Fin S → ℝ) (tU tD tC : Fin K → ℝ)
    (hUSq : Fin S → ℝ) (hDSq : Fin K → ℝ) (N0 : ℝ) (pUMax : Fin S → ℝ) (pDMax BMax fMax : ℝ)
    (sel : Fin K → Fin S) (pU : Fin S → ℝ) (B f pD Du Dd Dsc l : Fin K → ℝ)
    (hn : ∀ k, 0 < n k) (hnv : ∀ k, 0 ≤ nv k) (htU : ∀ k, 0 ≤ tU k)
    (hρ : ∀ k, 0 < ρ (sel k)) (hhU : ∀ k, 0 ≤ hUSq (sel k)) (hN0 : 0 < N0)
    (hp2 : IsP2Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax
      sel pU B f pD Du Dd Dsc l)
    (hopt : ∀ pU' B' f' pD' Du' Dd' Dsc' l',
      IsP2Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax
        sel pU' B' f' pD' Du' Dd' Dsc' l' →
      ∑ k : Fin K, l k ≤ ∑ k : Fin K, l' k)
    (k : Fin K) (htk : 0 < tU k) (hBk : 0 < B k) (hhk : 0 < hUSq (sel k))
    (hpos_k : 0 < nv k * |detM k| ^ (1 / (n k : ℝ)))
    (hslack_dl : ρ (sel k) * ulRateCap (tU k) (B k) (pU (sel k)) (hUSq (sel k)) N0 < Dd k)
    (hslack_comp : γ (sel k) * Du k < tC k * f k)
    (hDu_tight : Du k = ulRateCap (tU k) (B k) (pU (sel k)) (hUSq (sel k)) N0)
    (hf_pos : 0 < f k) :
    pU (sel k) = pUMax (sel k) := by
  classical
  have hp2_copy := hp2
  rcases hp2 with ⟨hlqr, hstab, hcner, hDu, hDd, hcomp, hpUmax, hpDmax, hBmax, hfmax,
    hBnn, hfnn, hpDnn, hpUnn⟩
  refine le_antisymm (hpUmax (sel k)) ?_
  by_contra hlt
  push Not at hlt
  have hrate_lt :
      ulRateCap (tU k) (B k) (pU (sel k)) (hUSq (sel k)) N0 <
        ulRateCap (tU k) (B k) (pUMax (sel k)) (hUSq (sel k)) N0 :=
    ulRateCap_strictMono_power htk hBk hhk hN0 (hpUnn (sel k)) hlt
  let pUStar : Fin S → ℝ := fun s ↦ if ∃ j, sel j = s then pUMax s else 0
  have hpUStar_sel : ∀ j, pUStar (sel j) = pUMax (sel j) := fun j ↦ by simp [pUStar]
  have hrateStar_gt :
      Du k < ulRateCap (tU k) (B k) (pUStar (sel k)) (hUSq (sel k)) N0 := by
    rw [hpUStar_sel k, hDu_tight]; exact hrate_lt
  let eps_rate : ℝ := ulRateCap (tU k) (B k) (pUStar (sel k)) (hUSq (sel k)) N0 - Du k
  have heps_rate_pos : 0 < eps_rate := sub_pos.mpr hrateStar_gt
  let δ : ℝ :=
    if γ (sel k) ≤ 0 then eps_rate
    else min eps_rate ((tC k * f k - γ (sel k) * Du k) / γ (sel k))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hγ
    · exact heps_rate_pos
    · have hγ_pos : 0 < γ (sel k) := lt_of_not_ge hγ
      exact lt_min heps_rate_pos (div_pos (sub_pos.mpr hslack_comp) hγ_pos)
  have hδ_le_rate : δ ≤ eps_rate := by
    dsimp only [δ]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  let Du' : Fin K → ℝ := fun j ↦ if j = k then Du k + δ else Du j
  let Dsc' : Fin K → ℝ := fun j ↦ if j = k then min (ρ (sel k) * (Du k + δ)) (Dd k) else Dsc j
  let l' : Fin K → ℝ := fun j ↦
    if j = k then lqrCostBound (n k) (nv k) (detM k) (detA k) (trSigmaS k) (Dsc' k) else l j
  have hDsc_lt : Dsc k < Dsc' k := by
    have hcner_k : Dsc k ≤ ρ (sel k) * Du k := (hcner k).trans (min_le_left _ _)
    have hcner_dl : Dsc k ≤ Dd k := (hcner k).trans (min_le_right _ _)
    have h1 : Dsc k < ρ (sel k) * (Du k + δ) := by
      have hmul : ρ (sel k) * Du k < ρ (sel k) * (Du k + δ) :=
        mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hδ_pos) (hρ k)
      exact lt_of_le_of_lt hcner_k hmul
    have h2 : Dsc k < Dd k := by
      rw [← hDu_tight] at hslack_dl
      exact lt_of_le_of_lt hcner_k hslack_dl
    simp only [Dsc', ↓reduceIte]
    exact lt_min h1 h2
  have hpUStar_fe :=
    (p2_optimal_ulPower n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax
      fMax sel pU B f pD Du Dd Dsc l htU hhU hN0 hp2_copy).1
  have hp2' :
      IsP2Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax
        sel pUStar B f pD Du' Dd Dsc' l' := by
    rcases hpUStar_fe with ⟨hlqr', hstab', hcner', hDu', hDd', hcomp', hpUmax', hpDmax', hBmax',
      hfmax', hBnn', hfnn', hpDnn', hpUnn'⟩
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, hDd', fun j ↦ ?_, hpUmax',
      hpDmax', hBmax', hfmax', hBnn', hfnn', hpDnn', hpUnn'⟩
    · by_cases hjk : j = k
      · subst hjk
        dsimp only [l', Dsc']
        simp only [↓reduceIte, le_rfl]
      · simp only [l', Dsc', hjk, ↓reduceIte]
        exact hlqr' j
    · by_cases hjk : j = k
      · subst hjk; exact (hstab' j).trans hDsc_lt
      · simp only [Dsc', hjk, ↓reduceIte]
        exact hstab' j
    · by_cases hjk : j = k
      · subst hjk
        dsimp only [Dsc', Du']
        simp only [↓reduceIte, le_rfl]
      · simp only [Dsc', Du', hjk, ↓reduceIte]
        exact hcner' j
    · by_cases hjk : j = k
      · subst hjk
        simp only [Du', ↓reduceIte]
        linarith [hδ_le_rate]
      · simp only [Du', hjk, ↓reduceIte]
        exact hDu' j
    · by_cases hjk : j = k
      · subst hjk
        simp only [Du', ↓reduceIte]
        rw [div_le_iff₀ hf_pos]
        dsimp only [δ]
        split_ifs with hγ
        · have : γ (sel j) * eps_rate ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hγ heps_rate_pos.le
          linarith [hslack_comp]
        · have hγ_pos : 0 < γ (sel j) := lt_of_not_ge hγ
          have hle_div : min eps_rate ((tC j * f j - γ (sel j) * Du j) / γ (sel j)) ≤
              (tC j * f j - γ (sel j) * Du j) / γ (sel j) := min_le_right _ _
          have hmul : γ (sel j) * min eps_rate ((tC j * f j - γ (sel j) * Du j) / γ (sel j)) ≤
              tC j * f j - γ (sel j) * Du j := by
            calc
              γ (sel j) * min eps_rate ((tC j * f j - γ (sel j) * Du j) / γ (sel j))
                  ≤ γ (sel j) * ((tC j * f j - γ (sel j) * Du j) / γ (sel j)) :=
                    mul_le_mul_of_nonneg_left hle_div hγ_pos.le
              _ = tC j * f j - γ (sel j) * Du j := mul_div_cancel₀ _ hγ_pos.ne'
          linarith
      · simp only [Du', hjk, ↓reduceIte]
        exact hcomp' j
  have hsum_lt : ∑ j : Fin K, l' j < ∑ j : Fin K, l j := by
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨k, Finset.mem_univ k, ?_⟩
    · by_cases hjk : j = k
      · subst hjk
        simp only [l', ↓reduceIte]
        have hanti := lqrCostBound_antitoneOn (hn j) (hnv j) (detM j) (detA j) (trSigmaS j)
        exact (hanti (hstab j) ((hstab j).trans hDsc_lt) hDsc_lt.le).trans (hlqr j)
      · simp only [l', hjk, ↓reduceIte, le_rfl]
    · simp only [l', ↓reduceIte]
      have hn₀ : (0 : ℝ) < n k := Nat.cast_pos.mpr (hn k)
      have hc : 0 < (n k : ℝ) * nv k * |detM k| ^ (1 / (n k : ℝ)) := by
        rw [mul_assoc]; exact mul_pos hn₀ hpos_k
      have hα : 0 < 2 / (n k : ℝ) := div_pos two_pos hn₀
      have hstrict := Convex.strictAntiOn_expRateBarrier (trSigmaS k) hc hα (hstab k)
        ((hstab k).trans hDsc_lt) hDsc_lt
      exact lt_of_lt_of_le hstrict (hlqr k)
  have hopt_le := hopt pUStar B f pD Du' Dd Dsc' l' hp2'
  linarith

/-- Equivalence between the fractional computing-latency bound in `(P2)` and its linearized form
in `(P3)` whenever the allocated CPU frequency `f k` is strictly positive. -/
theorem compCycleTime_pairingOfMap_le_iff {S K : ℕ} (γ : Fin S → ℝ) (sel : Fin K → Fin S)
    (Du f tC : Fin K → ℝ) {k : Fin K} (hf : 0 < f k) :
    compCycleTime γ (fun s ↦ pairingOfMap sel s k) (Du k) (f k) ≤ tC k ↔
      γ (sel k) * Du k ≤ tC k * f k := by
  rw [compCycleTime_pairingOfMap, div_le_iff₀ hf]

/-- Decision vector `(B, f, pD, Du, Dd, Dsc, l)` for the convex resource allocation problem `(P3)`
over `K` closed-loop tasks. -/
abbrev P3Decision (K : ℕ) :=
  (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) ×
    (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ)

/-- Sum LQR control-cost objective `∑ k, l_k` of `(P3)`. -/
def p3Objective {K : ℕ} (x : P3Decision K) : ℝ :=
  ∑ k : Fin K, x.2.2.2.2.2.2 k

/-- Definitional formula for `p3Objective`. -/
theorem p3Objective_def {K : ℕ} :
    (p3Objective : P3Decision K → ℝ) = fun x ↦ ∑ k : Fin K, x.2.2.2.2.2.2 k := rfl

/-- Evaluation of `p3Objective`. -/
@[simp, grind =]
lemma p3Objective_apply {K : ℕ} (x : P3Decision K) :
    p3Objective x = ∑ k : Fin K, x.2.2.2.2.2.2 k := rfl

/-- Feasibility predicate for the reformulated resource allocation problem `(P3)` on
`x = (B, f, pD, Du, Dd, Dsc, l) : P3Decision K`. -/
def IsP3Feasible {S K : ℕ} (n : Fin K → ℕ) (nv detM detA trSigmaS : Fin K → ℝ)
    (ρ γ : Fin S → ℝ) (tU tD tC : Fin K → ℝ) (hUSq : Fin S → ℝ) (hDSq : Fin K → ℝ)
    (N0 : ℝ) (pUMax : Fin S → ℝ) (pDMax BMax fMax : ℝ) (sel : Fin K → Fin S)
    (x : P3Decision K) : Prop :=
  (∀ k, lqrCostBound (n k) (nv k) (detM k) (detA k) (trSigmaS k) (x.2.2.2.2.2.1 k) ≤
      x.2.2.2.2.2.2 k) ∧
    (∀ k, Real.logb 2 |detA k| < x.2.2.2.2.2.1 k) ∧
    (∀ k, x.2.2.2.2.2.1 k ≤ min (ρ (sel k) * x.2.2.2.1 k) (x.2.2.2.2.1 k)) ∧
    (∀ k, x.2.2.2.1 k ≤ ulRateCap (tU k) (x.1 k) (pUMax (sel k)) (hUSq (sel k)) N0) ∧
    (∀ k, x.2.2.2.2.1 k ≤ dlRateCap (tD k) (x.1 k) (x.2.2.1 k) (hDSq k) N0) ∧
    (∀ k, γ (sel k) * x.2.2.2.1 k ≤ tC k * x.2.1 k) ∧
    (∑ k : Fin K, x.2.2.1 k ≤ pDMax) ∧
    (∑ k : Fin K, x.1 k ≤ BMax) ∧
    (∑ k : Fin K, x.2.1 k ≤ fMax) ∧
    (∀ k, 0 ≤ x.1 k) ∧
    (∀ k, 0 ≤ x.2.1 k) ∧
    (∀ k, 0 ≤ x.2.2.1 k)

/-- Definitional formula for `IsP3Feasible`. -/
theorem isP3Feasible_def {S K : ℕ} (n : Fin K → ℕ) (nv detM detA trSigmaS : Fin K → ℝ)
    (ρ γ : Fin S → ℝ) (tU tD tC : Fin K → ℝ) (hUSq : Fin S → ℝ) (hDSq : Fin K → ℝ)
    (N0 : ℝ) (pUMax : Fin S → ℝ) (pDMax BMax fMax : ℝ) (sel : Fin K → Fin S)
    (x : P3Decision K) :
    IsP3Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax
        sel x =
      ((∀ k, lqrCostBound (n k) (nv k) (detM k) (detA k) (trSigmaS k) (x.2.2.2.2.2.1 k) ≤
          x.2.2.2.2.2.2 k) ∧
        (∀ k, Real.logb 2 |detA k| < x.2.2.2.2.2.1 k) ∧
        (∀ k, x.2.2.2.2.2.1 k ≤ min (ρ (sel k) * x.2.2.2.1 k) (x.2.2.2.2.1 k)) ∧
        (∀ k, x.2.2.2.1 k ≤ ulRateCap (tU k) (x.1 k) (pUMax (sel k)) (hUSq (sel k)) N0) ∧
        (∀ k, x.2.2.2.2.1 k ≤ dlRateCap (tD k) (x.1 k) (x.2.2.1 k) (hDSq k) N0) ∧
        (∀ k, γ (sel k) * x.2.2.2.1 k ≤ tC k * x.2.1 k) ∧
        (∑ k : Fin K, x.2.2.1 k ≤ pDMax) ∧
        (∑ k : Fin K, x.1 k ≤ BMax) ∧
        (∑ k : Fin K, x.2.1 k ≤ fMax) ∧
        (∀ k, 0 ≤ x.1 k) ∧
        (∀ k, 0 ≤ x.2.1 k) ∧
        (∀ k, 0 ≤ x.2.2.1 k)) := rfl

/-- Characterization of `IsP3Feasible`. -/
@[simp, grind =]
lemma isP3Feasible_iff {S K : ℕ} (n : Fin K → ℕ) (nv detM detA trSigmaS : Fin K → ℝ)
    (ρ γ : Fin S → ℝ) (tU tD tC : Fin K → ℝ) (hUSq : Fin S → ℝ) (hDSq : Fin K → ℝ)
    (N0 : ℝ) (pUMax : Fin S → ℝ) (pDMax BMax fMax : ℝ) (sel : Fin K → Fin S)
    (x : P3Decision K) :
    IsP3Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax
        sel x ↔
      (∀ k, lqrCostBound (n k) (nv k) (detM k) (detA k) (trSigmaS k) (x.2.2.2.2.2.1 k) ≤
          x.2.2.2.2.2.2 k) ∧
        (∀ k, Real.logb 2 |detA k| < x.2.2.2.2.2.1 k) ∧
        (∀ k, x.2.2.2.2.2.1 k ≤ min (ρ (sel k) * x.2.2.2.1 k) (x.2.2.2.2.1 k)) ∧
        (∀ k, x.2.2.2.1 k ≤ ulRateCap (tU k) (x.1 k) (pUMax (sel k)) (hUSq (sel k)) N0) ∧
        (∀ k, x.2.2.2.2.1 k ≤ dlRateCap (tD k) (x.1 k) (x.2.2.1 k) (hDSq k) N0) ∧
        (∀ k, γ (sel k) * x.2.2.2.1 k ≤ tC k * x.2.1 k) ∧
        (∑ k : Fin K, x.2.2.1 k ≤ pDMax) ∧
        (∑ k : Fin K, x.1 k ≤ BMax) ∧
        (∑ k : Fin K, x.2.1 k ≤ fMax) ∧
        (∀ k, 0 ≤ x.1 k) ∧
        (∀ k, 0 ≤ x.2.1 k) ∧
        (∀ k, 0 ≤ x.2.2.1 k) := Iff.rfl

/-- Feasible set of `(P3)` in `P3Decision K`. -/
def p3FeasibleSet {S K : ℕ} (n : Fin K → ℕ) (nv detM detA trSigmaS : Fin K → ℝ)
    (ρ γ : Fin S → ℝ) (tU tD tC : Fin K → ℝ) (hUSq : Fin S → ℝ) (hDSq : Fin K → ℝ)
    (N0 : ℝ) (pUMax : Fin S → ℝ) (pDMax BMax fMax : ℝ) (sel : Fin K → Fin S) :
    Set (P3Decision K) :=
  {x | IsP3Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax sel x}

/-- Definitional formula for `p3FeasibleSet`. -/
theorem p3FeasibleSet_def {S K : ℕ} (n : Fin K → ℕ) (nv detM detA trSigmaS : Fin K → ℝ)
    (ρ γ : Fin S → ℝ) (tU tD tC : Fin K → ℝ) (hUSq : Fin S → ℝ) (hDSq : Fin K → ℝ)
    (N0 : ℝ) (pUMax : Fin S → ℝ) (pDMax BMax fMax : ℝ) (sel : Fin K → Fin S) :
    p3FeasibleSet n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax sel =
      {x | IsP3Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax
        sel x} := rfl

/-- Membership characterization for `p3FeasibleSet`. -/
@[simp, grind =]
lemma mem_p3FeasibleSet_iff {S K : ℕ} (n : Fin K → ℕ) (nv detM detA trSigmaS : Fin K → ℝ)
    (ρ γ : Fin S → ℝ) (tU tD tC : Fin K → ℝ) (hUSq : Fin S → ℝ) (hDSq : Fin K → ℝ)
    (N0 : ℝ) (pUMax : Fin S → ℝ) (pDMax BMax fMax : ℝ) (sel : Fin K → Fin S)
    (x : P3Decision K) :
    x ∈ p3FeasibleSet n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax
        sel ↔
      IsP3Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax
        sel x := Iff.rfl

/-- Index type for the inequality constraints of `(P3)` when viewed as an
`Optimization.NonlinearProgram`. -/
inductive P3IneqIdx (K : ℕ) where
  | lqrBound (k : Fin K)
  | stability (k : Fin K)
  | cnerUl (k : Fin K)
  | cnerDl (k : Fin K)
  | ulRate (k : Fin K)
  | dlRate (k : Fin K)
  | compLatency (k : Fin K)
  | bandwidthNonneg (k : Fin K)
  | freqNonneg (k : Fin K)
  | dlPowerNonneg (k : Fin K)
  | dlPowerBudget
  | bandwidthBudget
  | freqBudget
  deriving DecidableEq

/-- Nonlinear programming representation of `(P3)` instantiating
`Optimization.NonlinearProgram (P3Decision K) Empty (P3IneqIdx K)` with inequality constraints
`0 ≤ ineqCon j x`. -/
noncomputable def p3NonlinearProgram {S K : ℕ} (n : Fin K → ℕ) (nv detM detA trSigmaS : Fin K → ℝ)
    (ρ γ : Fin S → ℝ) (tU tD tC : Fin K → ℝ) (hUSq : Fin S → ℝ) (hDSq : Fin K → ℝ)
    (N0 : ℝ) (pUMax : Fin S → ℝ) (pDMax BMax fMax : ℝ) (sel : Fin K → Fin S) :
    Optimization.NonlinearProgram (P3Decision K) Empty (P3IneqIdx K) where
  obj := p3Objective
  eqCon i := Empty.elim i
  ineqCon
    | .lqrBound k, x =>
        x.2.2.2.2.2.2 k -
          lqrCostBound (n k) (nv k) (detM k) (detA k) (trSigmaS k) (x.2.2.2.2.2.1 k)
    | .stability k, x => x.2.2.2.2.2.1 k - Real.logb 2 |detA k|
    | .cnerUl k, x => ρ (sel k) * x.2.2.2.1 k - x.2.2.2.2.2.1 k
    | .cnerDl k, x => x.2.2.2.2.1 k - x.2.2.2.2.2.1 k
    | .ulRate k, x =>
        ulRateCap (tU k) (x.1 k) (pUMax (sel k)) (hUSq (sel k)) N0 - x.2.2.2.1 k
    | .dlRate k, x =>
        dlRateCap (tD k) (x.1 k) (x.2.2.1 k) (hDSq k) N0 - x.2.2.2.2.1 k
    | .compLatency k, x => tC k * x.2.1 k - γ (sel k) * x.2.2.2.1 k
    | .bandwidthNonneg k, x => x.1 k
    | .freqNonneg k, x => x.2.1 k
    | .dlPowerNonneg k, x => x.2.2.1 k
    | .dlPowerBudget, x => pDMax - ∑ k : Fin K, x.2.2.1 k
    | .bandwidthBudget, x => BMax - ∑ k : Fin K, x.1 k
    | .freqBudget, x => fMax - ∑ k : Fin K, x.2.1 k

/-- Exact correspondence between `IsP3Feasible` and `(p3NonlinearProgram ...).IsFeasible`
intersected with the strict stability domain `∀ k, Real.logb 2 |detA k| < x.2.2.2.2.2.1 k`. -/
theorem isP3Feasible_iff_nonlinearProgram {S K : ℕ} (n : Fin K → ℕ)
    (nv detM detA trSigmaS : Fin K → ℝ) (ρ γ : Fin S → ℝ) (tU tD tC : Fin K → ℝ)
    (hUSq : Fin S → ℝ) (hDSq : Fin K → ℝ) (N0 : ℝ) (pUMax : Fin S → ℝ) (pDMax BMax fMax : ℝ)
    (sel : Fin K → Fin S) (x : P3Decision K) :
    IsP3Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax
        sel x ↔
      (p3NonlinearProgram n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax
          sel).IsFeasible x ∧
        (∀ k, Real.logb 2 |detA k| < x.2.2.2.2.2.1 k) := by
  constructor
  · rintro ⟨hlqr, hstab, hcner, hDu, hDd, hcomp, hpDmax, hBmax, hfmax, hBnn, hfnn, hpDnn⟩
    refine ⟨⟨fun i ↦ Empty.elim i, fun j ↦ ?_⟩, hstab⟩
    cases j with
    | lqrBound k => exact sub_nonneg.mpr (hlqr k)
    | stability k => exact sub_nonneg.mpr (hstab k).le
    | cnerUl k => exact sub_nonneg.mpr ((hcner k).trans (min_le_left _ _))
    | cnerDl k => exact sub_nonneg.mpr ((hcner k).trans (min_le_right _ _))
    | ulRate k => exact sub_nonneg.mpr (hDu k)
    | dlRate k => exact sub_nonneg.mpr (hDd k)
    | compLatency k => exact sub_nonneg.mpr (hcomp k)
    | bandwidthNonneg k => exact hBnn k
    | freqNonneg k => exact hfnn k
    | dlPowerNonneg k => exact hpDnn k
    | dlPowerBudget => exact sub_nonneg.mpr hpDmax
    | bandwidthBudget => exact sub_nonneg.mpr hBmax
    | freqBudget => exact sub_nonneg.mpr hfmax
  · rintro ⟨⟨_, hineq⟩, hstab⟩
    refine ⟨?_, hstab, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k; exact sub_nonneg.mp (hineq (.lqrBound k))
    · intro k
      exact le_min (sub_nonneg.mp (hineq (.cnerUl k))) (sub_nonneg.mp (hineq (.cnerDl k)))
    · intro k; exact sub_nonneg.mp (hineq (.ulRate k))
    · intro k; exact sub_nonneg.mp (hineq (.dlRate k))
    · intro k; exact sub_nonneg.mp (hineq (.compLatency k))
    · exact sub_nonneg.mp (hineq .dlPowerBudget)
    · exact sub_nonneg.mp (hineq .bandwidthBudget)
    · exact sub_nonneg.mp (hineq .freqBudget)
    · intro k; exact hineq (.bandwidthNonneg k)
    · intro k; exact hineq (.freqNonneg k)
    · intro k; exact hineq (.dlPowerNonneg k)

/-- Tightness of the CNER and LQR cost constraints at optimality in `(P3)`: given any feasible
point `(B, f, pD, Du, Dd, Dsc, l)` whose full-power uplink rate satisfies the computing-latency
budget, saturating `Du*`, `Dd*`, `Dsc* = min (ρ (sel k) * Du* k) (Dd* k)`, and
`l* k = lqrCostBound ... (Dsc* k)` preserves `(P3)` feasibility and achieves
`∑ k, l* k ≤ ∑ k, l k`, with strict improvement whenever `Dsc k < Dsc* k` on some loop with
`0 < nv k * |detM k| ^ (1 / (n k : ℝ))`. -/
theorem p3_cner_tightness {S K : ℕ} (n : Fin K → ℕ) (nv detM detA trSigmaS : Fin K → ℝ)
    (ρ γ : Fin S → ℝ) (tU tD tC : Fin K → ℝ) (hUSq : Fin S → ℝ) (hDSq : Fin K → ℝ)
    (N0 : ℝ) (pUMax : Fin S → ℝ) (pDMax BMax fMax : ℝ) (sel : Fin K → Fin S)
    (B f pD Du Dd Dsc l : Fin K → ℝ)
    (hn : ∀ k, 0 < n k) (hnv : ∀ k, 0 ≤ nv k) (hρ : ∀ k, 0 ≤ ρ (sel k))
    (hcomp_ul : ∀ k, γ (sel k) * ulRateCap (tU k) (B k) (pUMax (sel k)) (hUSq (sel k)) N0 ≤
      tC k * f k)
    (hp3 : IsP3Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax
      sel (B, f, pD, Du, Dd, Dsc, l)) :
    let DuStar : Fin K → ℝ := fun k ↦ ulRateCap (tU k) (B k) (pUMax (sel k)) (hUSq (sel k)) N0
    let DdStar : Fin K → ℝ := fun k ↦ dlRateCap (tD k) (B k) (pD k) (hDSq k) N0
    let DscStar : Fin K → ℝ := fun k ↦ min (ρ (sel k) * DuStar k) (DdStar k)
    let lStar : Fin K → ℝ :=
      fun k ↦ lqrCostBound (n k) (nv k) (detM k) (detA k) (trSigmaS k) (DscStar k)
    IsP3Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax
        sel (B, f, pD, DuStar, DdStar, DscStar, lStar) ∧
      (∑ k : Fin K, lStar k ≤ ∑ k : Fin K, l k) ∧
      (∀ k₀, 0 < nv k₀ * |detM k₀| ^ (1 / (n k₀ : ℝ)) → Dsc k₀ < DscStar k₀ →
        ∑ k : Fin K, lStar k < ∑ k : Fin K, l k) := by
  dsimp only
  rcases hp3 with ⟨hlqr, hstab, hcner, hDu, hDd, _, hpDmax, hBmax, hfmax, hBnn, hfnn, hpDnn⟩
  let DuStar : Fin K → ℝ := fun k ↦ ulRateCap (tU k) (B k) (pUMax (sel k)) (hUSq (sel k)) N0
  let DdStar : Fin K → ℝ := fun k ↦ dlRateCap (tD k) (B k) (pD k) (hDSq k) N0
  let DscStar : Fin K → ℝ := fun k ↦ min (ρ (sel k) * DuStar k) (DdStar k)
  let lStar : Fin K → ℝ :=
    fun k ↦ lqrCostBound (n k) (nv k) (detM k) (detA k) (trSigmaS k) (DscStar k)
  have hDsc_le : ∀ k : Fin K, Dsc k ≤ DscStar k := fun k ↦ by
    have h1 : ρ (sel k) * Du k ≤ ρ (sel k) * DuStar k :=
      mul_le_mul_of_nonneg_left (hDu k) (hρ k)
    exact (hcner k).trans (min_le_min h1 (hDd k))
  have hstabStar : ∀ k : Fin K, Real.logb 2 |detA k| < DscStar k := fun k ↦
    lt_of_lt_of_le (hstab k) (hDsc_le k)
  have hl_le : ∀ k : Fin K, lStar k ≤ l k := fun k ↦ by
    have hanti := lqrCostBound_antitoneOn (hn k) (hnv k) (detM k) (detA k) (trSigmaS k)
    exact (hanti (hstab k) (hstabStar k) (hDsc_le k)).trans (hlqr k)
  refine ⟨⟨fun _ ↦ le_rfl, hstabStar, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
    hcomp_ul, hpDmax, hBmax, hfmax, hBnn, hfnn, hpDnn⟩,
    Finset.sum_le_sum fun k _ ↦ hl_le k, ?_⟩
  intro k₀ hpos hlt
  refine Finset.sum_lt_sum (fun k _ ↦ hl_le k) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  have hn₀ : (0 : ℝ) < n k₀ := Nat.cast_pos.mpr (hn k₀)
  have hc : 0 < (n k₀ : ℝ) * nv k₀ * |detM k₀| ^ (1 / (n k₀ : ℝ)) := by
    rw [mul_assoc]
    exact mul_pos hn₀ hpos
  have hα : 0 < 2 / (n k₀ : ℝ) := div_pos two_pos hn₀
  have hstrict := Convex.strictAntiOn_expRateBarrier (trSigmaS k₀) hc hα (hstab k₀)
    (hstabStar k₀) hlt
  exact lt_of_lt_of_le hstrict (hlqr k₀)

/-- Necessity of equality in both the LQR lower-bound constraints and the CNER bottleneck
constraints at any optimal solution `(B, f, pD, Du, Dd, Dsc, l)` of `(P3)`: if every task has
strictly positive coefficient `0 < nv k * |detM k| ^ (1 / (n k : ℝ))`, then at an optimal feasible
point `x`, (1) `l k = lqrCostBound ... (Dsc k)` for all `k`, and (2) `Dsc k = min (ρ (sel k) *
Du k) (Dd k)` for all `k` (and likewise `Dsc k = min (ρ (sel k) * DuStar k) (DdStar k)` whenever
the full uplink rate satisfies the computing-latency budget). -/
theorem p3_cner_tightness_of_isOptimal {S K : ℕ} (n : Fin K → ℕ)
    (nv detM detA trSigmaS : Fin K → ℝ) (ρ γ : Fin S → ℝ) (tU tD tC : Fin K → ℝ)
    (hUSq : Fin S → ℝ) (hDSq : Fin K → ℝ) (N0 : ℝ) (pUMax : Fin S → ℝ) (pDMax BMax fMax : ℝ)
    (sel : Fin K → Fin S) (B f pD Du Dd Dsc l : Fin K → ℝ)
    (hn : ∀ k, 0 < n k) (hnv : ∀ k, 0 ≤ nv k) (hρ : ∀ k, 0 ≤ ρ (sel k))
    (hpos : ∀ k, 0 < nv k * |detM k| ^ (1 / (n k : ℝ)))
    (hp3 : IsP3Feasible n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax
      sel (B, f, pD, Du, Dd, Dsc, l))
    (hopt : ∀ x' ∈ p3FeasibleSet n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax
      BMax fMax sel, p3Objective (B, f, pD, Du, Dd, Dsc, l) ≤ p3Objective x') :
    (∀ k, l k = lqrCostBound (n k) (nv k) (detM k) (detA k) (trSigmaS k) (Dsc k)) ∧
      (∀ k, Dsc k = min (ρ (sel k) * Du k) (Dd k)) ∧
      ((∀ k, γ (sel k) * ulRateCap (tU k) (B k) (pUMax (sel k)) (hUSq (sel k)) N0 ≤ tC k * f k) →
        ∀ k, Dsc k =
          min (ρ (sel k) * ulRateCap (tU k) (B k) (pUMax (sel k)) (hUSq (sel k)) N0)
            (dlRateCap (tD k) (B k) (pD k) (hDSq k) N0)) := by
  have hp3_copy := hp3
  rcases hp3 with ⟨hlqr, hstab, hcner, hDu, hDd, hcomp, hpDmax, hBmax, hfmax, hBnn, hfnn, hpDnn⟩
  let DscEq : Fin K → ℝ := fun k ↦ min (ρ (sel k) * Du k) (Dd k)
  let lEq : Fin K → ℝ :=
    fun k ↦ lqrCostBound (n k) (nv k) (detM k) (detA k) (trSigmaS k) (DscEq k)
  have hstabEq : ∀ k, Real.logb 2 |detA k| < DscEq k := fun k ↦
    lt_of_lt_of_le (hstab k) (hcner k)
  have hp3_eq :
      (B, f, pD, Du, Dd, DscEq, lEq) ∈
        p3FeasibleSet n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax
          sel :=
    ⟨fun _ ↦ le_rfl, hstabEq, fun _ ↦ le_rfl, hDu, hDd, hcomp, hpDmax, hBmax, hfmax,
      hBnn, hfnn, hpDnn⟩
  have hcner_eq : ∀ k, Dsc k = DscEq k := fun k₀ ↦ by
    refine le_antisymm (hcner k₀) ?_
    by_contra hlt
    push Not at hlt
    have hl_le : ∀ k, lEq k ≤ l k := fun k ↦ by
      have hanti := lqrCostBound_antitoneOn (hn k) (hnv k) (detM k) (detA k) (trSigmaS k)
      exact (hanti (hstab k) (hstabEq k) (hcner k)).trans (hlqr k)
    have hsum_lt : ∑ k : Fin K, lEq k < ∑ k : Fin K, l k := by
      refine Finset.sum_lt_sum (fun k _ ↦ hl_le k) ⟨k₀, Finset.mem_univ k₀, ?_⟩
      have hn₀ : (0 : ℝ) < n k₀ := Nat.cast_pos.mpr (hn k₀)
      have hc : 0 < (n k₀ : ℝ) * nv k₀ * |detM k₀| ^ (1 / (n k₀ : ℝ)) := by
        rw [mul_assoc]; exact mul_pos hn₀ (hpos k₀)
      have hα : 0 < 2 / (n k₀ : ℝ) := div_pos two_pos hn₀
      have hstrict := Convex.strictAntiOn_expRateBarrier (trSigmaS k₀) hc hα (hstab k₀)
        (hstabEq k₀) hlt
      exact lt_of_lt_of_le hstrict (hlqr k₀)
    have hopt_le := hopt (B, f, pD, Du, Dd, DscEq, lEq) hp3_eq
    simp only [p3Objective_apply] at hopt_le
    linarith
  have hl_eq : ∀ k, l k = lqrCostBound (n k) (nv k) (detM k) (detA k) (trSigmaS k) (Dsc k) := by
    intro k₀
    refine le_antisymm ?_ (hlqr k₀)
    by_contra hlt
    push Not at hlt
    let lExact : Fin K → ℝ :=
      fun k ↦ lqrCostBound (n k) (nv k) (detM k) (detA k) (trSigmaS k) (Dsc k)
    have hp3_exact :
        (B, f, pD, Du, Dd, Dsc, lExact) ∈
          p3FeasibleSet n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax
            fMax sel :=
      ⟨fun _ ↦ le_rfl, hstab, hcner, hDu, hDd, hcomp, hpDmax, hBmax, hfmax, hBnn, hfnn, hpDnn⟩
    have hsum_lt : ∑ k : Fin K, lExact k < ∑ k : Fin K, l k :=
      Finset.sum_lt_sum (fun k _ ↦ hlqr k) ⟨k₀, Finset.mem_univ k₀, hlt⟩
    have hopt_le := hopt (B, f, pD, Du, Dd, Dsc, lExact) hp3_exact
    simp only [p3Objective_apply] at hopt_le
    linarith
  refine ⟨hl_eq, hcner_eq, fun hcomp_ul k₀ ↦ ?_⟩
  have htight := p3_cner_tightness n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax
    BMax fMax sel B f pD Du Dd Dsc l hn hnv hρ hcomp_ul hp3_copy
  let DuStar : Fin K → ℝ := fun k ↦ ulRateCap (tU k) (B k) (pUMax (sel k)) (hUSq (sel k)) N0
  let DdStar : Fin K → ℝ := fun k ↦ dlRateCap (tD k) (B k) (pD k) (hDSq k) N0
  let DscStar : Fin K → ℝ := fun k ↦ min (ρ (sel k) * DuStar k) (DdStar k)
  let lStar : Fin K → ℝ :=
    fun k ↦ lqrCostBound (n k) (nv k) (detM k) (detA k) (trSigmaS k) (DscStar k)
  have hDsc_le : Dsc k₀ ≤ DscStar k₀ := by
    have h1 : ρ (sel k₀) * Du k₀ ≤ ρ (sel k₀) * DuStar k₀ :=
      mul_le_mul_of_nonneg_left (hDu k₀) (hρ k₀)
    exact (hcner k₀).trans (min_le_min h1 (hDd k₀))
  refine le_antisymm hDsc_le ?_
  by_contra hlt
  push Not at hlt
  have hsum_lt : ∑ k : Fin K, lStar k < ∑ k : Fin K, l k := htight.2.2 k₀ (hpos k₀) hlt
  have hopt_le := hopt (B, f, pD, DuStar, DdStar, DscStar, lStar) htight.1
  simp only [p3Objective_apply] at hopt_le
  linarith

end ProblemFormulations

/-! ### Convexity of (P3) (Theorem 1) -/

section ConvexityOfP3

/-- Identification of `lqrCostBound` with `Convex.expRateBarrier`. -/
theorem lqrCostBound_eq_expRateBarrier (n : ℕ) (Nv detM detA trSigmaS : ℝ) :
    lqrCostBound n Nv detM detA trSigmaS =
      Convex.expRateBarrier ((n : ℝ) * Nv * |detM| ^ (1 / (n : ℝ))) (2 / (n : ℝ))
        (Real.logb 2 |detA|) trSigmaS :=
  rfl

/-- Exact second derivative of `lqrCostBound` in the stability region `Real.logb 2 |detA| < D`
for positive state dimension `0 < n`. -/
theorem p3_lqrBound_secondDeriv_eq {n : ℕ} (hn : 0 < n) (Nv detM detA trSigmaS : ℝ) {D : ℝ}
    (hD : Real.logb 2 |detA| < D) :
    deriv^[2] (lqrCostBound n Nv detM detA trSigmaS) D =
      (4 * Nv * |detM| ^ (1 / (n : ℝ)) / ((n : ℝ) * (Real.logb 2 (Real.exp 1)) ^ 2)) *
        ((2 : ℝ) ^ ((2 / (n : ℝ)) * (D - Real.logb 2 |detA|)) *
          ((2 : ℝ) ^ ((2 / (n : ℝ)) * (D - Real.logb 2 |detA|)) + 1) /
          ((2 : ℝ) ^ ((2 / (n : ℝ)) * (D - Real.logb 2 |detA|)) - 1) ^ 3) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hα : 0 < 2 / (n : ℝ) := div_pos two_pos hn_pos
  rw [lqrCostBound_eq_expRateBarrier]
  change deriv (deriv (Convex.expRateBarrier _ _ _ _)) D = _
  rw [(Convex.hasDerivAt_deriv_expRateBarrier _ _ hα hD).deriv]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlogbe : Real.logb 2 (Real.exp 1) = (Real.log 2)⁻¹ := by
    rw [Real.logb, Real.log_exp, one_div]
  rw [hlogbe]
  field_simp [hn_pos.ne', hlog2]
  ring

/-- Strict positivity of the second derivative of `lqrCostBound` on the stability region
`Real.logb 2 |detA| < D` whenever `0 < n`, `0 < Nv`, and `detM ≠ 0`. -/
theorem p3_lqrBound_secondDeriv_pos {n : ℕ} (hn : 0 < n) {Nv detM : ℝ} (hNv : 0 < Nv)
    (hM : detM ≠ 0) (detA trSigmaS : ℝ) {D : ℝ} (hD : Real.logb 2 |detA| < D) :
    0 < deriv^[2] (lqrCostBound n Nv detM detA trSigmaS) D := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc : 0 < (n : ℝ) * Nv * |detM| ^ (1 / (n : ℝ)) :=
    mul_pos (mul_pos hn_pos hNv) (Real.rpow_pos_of_pos (abs_pos.mpr hM) _)
  have hα : 0 < 2 / (n : ℝ) := div_pos two_pos hn_pos
  rw [lqrCostBound_eq_expRateBarrier]
  exact Convex.deriv2_expRateBarrier_pos trSigmaS hc hα hD

/-- Negative semidefiniteness and vanishing determinant of the `2 × 2` Hessian
`Convex.shannonRateHessian a b x y` for the rate-power perspective `a * x * log_2(1 + b * y / x)`
for `0 ≤ a`, `0 ≤ b`, and `0 < x`, together with strict diagonal negativity when `a, b, x, y > 0`.
-/
theorem p3_ratePerspective_hessian_psd {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 < x)
    (y : ℝ) :
    (-Convex.shannonRateHessian a b x y).PosSemidef ∧
      (Convex.shannonRateHessian a b x y).det = 0 ∧
      (0 < a → 0 < b → 0 < y →
        Convex.shannonRateHessian a b x y 0 0 < 0 ∧
          Convex.shannonRateHessian a b x y 1 1 < 0) :=
  ⟨Convex.posSemidef_neg_shannonRateHessian ha hb hx y,
    Convex.det_shannonRateHessian a b hx.ne' y,
    fun ha' hb' hy' ↦ Convex.shannonRateHessian_diag_neg ha' hb' hx hy'⟩

private def projB {K : ℕ} (k : Fin K) : P3Decision K →ₗ[ℝ] ℝ where
  toFun x := x.1 k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def projF {K : ℕ} (k : Fin K) : P3Decision K →ₗ[ℝ] ℝ where
  toFun x := x.2.1 k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def projPD {K : ℕ} (k : Fin K) : P3Decision K →ₗ[ℝ] ℝ where
  toFun x := x.2.2.1 k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def projDu {K : ℕ} (k : Fin K) : P3Decision K →ₗ[ℝ] ℝ where
  toFun x := x.2.2.2.1 k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def projDd {K : ℕ} (k : Fin K) : P3Decision K →ₗ[ℝ] ℝ where
  toFun x := x.2.2.2.2.1 k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def projDsc {K : ℕ} (k : Fin K) : P3Decision K →ₗ[ℝ] ℝ where
  toFun x := x.2.2.2.2.2.1 k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def projL {K : ℕ} (k : Fin K) : P3Decision K →ₗ[ℝ] ℝ where
  toFun x := x.2.2.2.2.2.2 k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def projBPair {K : ℕ} (k : Fin K) : P3Decision K →ₗ[ℝ] ℝ × ℝ :=
  LinearMap.prod (projB k) (projPD k)

private def sumBLinear {K : ℕ} : P3Decision K →ₗ[ℝ] ℝ :=
  ∑ k : Fin K, projB k

private def sumFLinear {K : ℕ} : P3Decision K →ₗ[ℝ] ℝ :=
  ∑ k : Fin K, projF k

private def sumPDLinear {K : ℕ} : P3Decision K →ₗ[ℝ] ℝ :=
  ∑ k : Fin K, projPD k

private lemma convex_linear_le_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ) (c : ℝ) : Convex ℝ {x : E | L x ≤ c} := by
  simpa [Set.preimage, Set.mem_Iic] using (convex_Iic c).linear_preimage L

private lemma convex_linear_gt_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ) (c : ℝ) : Convex ℝ {x : E | c < L x} := by
  simpa [Set.preimage, Set.mem_Ioi] using (convex_Ioi c).linear_preimage L

/-- **Convexity of the feasible set of `(P3)` (Theorem 1)**: under `0 < n k`, `0 ≤ nv k`,
`0 ≤ tU k`, `0 ≤ tD k`, `0 ≤ hUSq (sel k)`, `0 ≤ hDSq k`, `0 ≤ pUMax (sel k)`, and `0 < N0`,
`p3FeasibleSet` is a convex subset of `P3Decision K`. -/
theorem convex_p3FeasibleSet {S K : ℕ} (n : Fin K → ℕ) (nv detM detA trSigmaS : Fin K → ℝ)
    (ρ γ : Fin S → ℝ) (tU tD tC : Fin K → ℝ) (hUSq : Fin S → ℝ) (hDSq : Fin K → ℝ)
    (N0 : ℝ) (pUMax : Fin S → ℝ) (pDMax BMax fMax : ℝ) (sel : Fin K → Fin S)
    (hn : ∀ k, 0 < n k) (hnv : ∀ k, 0 ≤ nv k) (htU : ∀ k, 0 ≤ tU k) (htD : ∀ k, 0 ≤ tD k)
    (hhU : ∀ k, 0 ≤ hUSq (sel k)) (hhD : ∀ k, 0 ≤ hDSq k) (hpU : ∀ k, 0 ≤ pUMax (sel k))
    (hN0 : 0 < N0) :
    Convex ℝ
      (p3FeasibleSet n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax
        sel) := by
  have hB_nn : Convex ℝ {x : P3Decision K | ∀ k, 0 ≤ x.1 k} := by
    have : {x : P3Decision K | ∀ k, 0 ≤ x.1 k} =
        ⋂ k : Fin K, {x : P3Decision K | (-projB k) x ≤ 0} := by
      ext x; simp [projB]
    rw [this]
    exact convex_iInter fun k ↦ convex_linear_le_const (-projB k) 0
  have hf_nn : Convex ℝ {x : P3Decision K | ∀ k, 0 ≤ x.2.1 k} := by
    have : {x : P3Decision K | ∀ k, 0 ≤ x.2.1 k} =
        ⋂ k : Fin K, {x : P3Decision K | (-projF k) x ≤ 0} := by
      ext x; simp [projF]
    rw [this]
    exact convex_iInter fun k ↦ convex_linear_le_const (-projF k) 0
  have hpD_nn : Convex ℝ {x : P3Decision K | ∀ k, 0 ≤ x.2.2.1 k} := by
    have : {x : P3Decision K | ∀ k, 0 ≤ x.2.2.1 k} =
        ⋂ k : Fin K, {x : P3Decision K | (-projPD k) x ≤ 0} := by
      ext x; simp [projPD]
    rw [this]
    exact convex_iInter fun k ↦ convex_linear_le_const (-projPD k) 0
  have hstab : Convex ℝ {x : P3Decision K | ∀ k, Real.logb 2 |detA k| < x.2.2.2.2.2.1 k} := by
    have : {x : P3Decision K | ∀ k, Real.logb 2 |detA k| < x.2.2.2.2.2.1 k} =
        ⋂ k : Fin K, {x : P3Decision K | Real.logb 2 |detA k| < projDsc k x} := by
      ext x; simp [projDsc]
    rw [this]
    exact convex_iInter fun k ↦ convex_linear_gt_const (projDsc k) (Real.logb 2 |detA k|)
  have hlqr : Convex ℝ
      {x : P3Decision K |
        (∀ k, Real.logb 2 |detA k| < x.2.2.2.2.2.1 k) ∧
        (∀ k, lqrCostBound (n k) (nv k) (detM k) (detA k) (trSigmaS k) (x.2.2.2.2.2.1 k) ≤
          x.2.2.2.2.2.2 k)} := by
    have heq :
        {x : P3Decision K |
          (∀ k, Real.logb 2 |detA k| < x.2.2.2.2.2.1 k) ∧
          (∀ k, lqrCostBound (n k) (nv k) (detM k) (detA k) (trSigmaS k) (x.2.2.2.2.2.1 k) ≤
            x.2.2.2.2.2.2 k)} =
        ⋂ k : Fin K,
          {x : P3Decision K | Real.logb 2 |detA k| < projDsc k x ∧
            lqrCostBound (n k) (nv k) (detM k) (detA k) (trSigmaS k) (projDsc k x) +
              (-projL k) x ≤ 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, projDsc, projL, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.neg_apply, ← sub_eq_add_neg, sub_nonpos]
      exact ⟨fun h k ↦ ⟨h.1 k, h.2 k⟩, fun h ↦ ⟨fun k ↦ (h k).1, fun k ↦ (h k).2⟩⟩
    rw [heq]
    refine convex_iInter fun k ↦ ?_
    have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (hn k)
    have hc : 0 ≤ (n k : ℝ) * nv k * |detM k| ^ (1 / (n k : ℝ)) :=
      mul_nonneg (mul_nonneg hn_pos.le (hnv k)) (Real.rpow_nonneg (abs_nonneg _) _)
    have hα : 0 < 2 / (n k : ℝ) := div_pos two_pos hn_pos
    have hbar : ConvexOn ℝ (Ioi (Real.logb 2 |detA k|))
        (lqrCostBound (n k) (nv k) (detM k) (detA k) (trSigmaS k)) := by
      rw [lqrCostBound_eq_expRateBarrier]
      exact Convex.convexOn_expRateBarrier (trSigmaS k) hc hα
    have hcomp : ConvexOn ℝ {x : P3Decision K | Real.logb 2 |detA k| < projDsc k x}
        (fun x ↦ lqrCostBound (n k) (nv k) (detM k) (detA k) (trSigmaS k) (projDsc k x)) :=
      hbar.comp_linearMap (projDsc k)
    have hlin : ConvexOn ℝ {x : P3Decision K | Real.logb 2 |detA k| < projDsc k x}
        (fun x ↦ (-projL k) x) :=
      (-projL k).convexOn hcomp.1
    have hsum := hcomp.add hlin
    exact hsum.convex_le 0
  have hcner : Convex ℝ
      {x : P3Decision K |
        ∀ k, x.2.2.2.2.2.1 k ≤ min (ρ (sel k) * x.2.2.2.1 k) (x.2.2.2.2.1 k)} := by
    have heq :
        {x : P3Decision K | ∀ k, x.2.2.2.2.2.1 k ≤ min (ρ (sel k) * x.2.2.2.1 k) (x.2.2.2.2.1 k)} =
        ⋂ k : Fin K,
          ({x : P3Decision K | (projDsc k - ρ (sel k) • projDu k) x ≤ 0} ∩
            {x : P3Decision K | (projDsc k - projDd k) x ≤ 0}) := by
      ext x
      simp [projDsc, projDu, projDd, le_min_iff]
    rw [heq]
    exact convex_iInter fun k ↦
      (convex_linear_le_const (projDsc k - ρ (sel k) • projDu k) 0).inter
        (convex_linear_le_const (projDsc k - projDd k) 0)
  have hul : Convex ℝ
      {x : P3Decision K |
        (∀ k, 0 ≤ x.1 k) ∧
        (∀ k, x.2.2.2.1 k ≤ ulRateCap (tU k) (x.1 k) (pUMax (sel k)) (hUSq (sel k)) N0)} := by
    have heq :
        {x : P3Decision K |
          (∀ k, 0 ≤ x.1 k) ∧
          (∀ k, x.2.2.2.1 k ≤ ulRateCap (tU k) (x.1 k) (pUMax (sel k)) (hUSq (sel k)) N0)} =
        ⋂ k : Fin K,
          {x : P3Decision K | 0 ≤ projB k x ∧
            projDu k x +
              (-Convex.shannonRatePerspective (tU k) (pUMax (sel k) * hUSq (sel k) / N0)
                (projB k x, 1)) ≤ 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, projB, projDu, LinearMap.coe_mk, AddHom.coe_mk,
        Convex.shannonRatePerspective_apply, ulRateCap_apply, ← sub_eq_add_neg, sub_nonpos]
      have harg : ∀ k, 1 + (pUMax (sel k) * hUSq (sel k) / N0) * 1 / x.1 k =
          1 + pUMax (sel k) * hUSq (sel k) / (N0 * x.1 k) := fun k ↦ by
        rw [mul_one, div_div, mul_comm N0 (x.1 k)]
      simp only [harg]
      exact ⟨fun h k ↦ ⟨h.1 k, h.2 k⟩, fun h ↦ ⟨fun k ↦ (h k).1, fun k ↦ (h k).2⟩⟩
    rw [heq]
    refine convex_iInter fun k ↦ ?_
    have hb_nn : 0 ≤ pUMax (sel k) * hUSq (sel k) / N0 :=
      div_nonneg (mul_nonneg (hpU k) (hhU k)) hN0.le
    have hconc1 : ConcaveOn ℝ (Ici (0 : ℝ))
        (fun B : ℝ ↦ Convex.shannonRatePerspective (tU k) (pUMax (sel k) * hUSq (sel k) / N0)
          (B, 1)) :=
      Convex.concaveOn_shannonRatePerspective_fst (htU k) hb_nn zero_le_one
    have hcomp : ConcaveOn ℝ {x : P3Decision K | 0 ≤ projB k x}
        (fun x ↦ Convex.shannonRatePerspective (tU k) (pUMax (sel k) * hUSq (sel k) / N0)
          (projB k x, 1)) :=
      hconc1.comp_linearMap (projB k)
    have hlin : ConvexOn ℝ {x : P3Decision K | 0 ≤ projB k x} (fun x ↦ projDu k x) :=
      (projDu k).convexOn hcomp.1
    have hsum := hlin.add hcomp.neg
    exact hsum.convex_le 0
  have hdl : Convex ℝ
      {x : P3Decision K |
        (∀ k, 0 ≤ x.1 k ∧ 0 ≤ x.2.2.1 k) ∧
        (∀ k, x.2.2.2.2.1 k ≤ dlRateCap (tD k) (x.1 k) (x.2.2.1 k) (hDSq k) N0)} := by
    have heq :
        {x : P3Decision K |
          (∀ k, 0 ≤ x.1 k ∧ 0 ≤ x.2.2.1 k) ∧
          (∀ k, x.2.2.2.2.1 k ≤ dlRateCap (tD k) (x.1 k) (x.2.2.1 k) (hDSq k) N0)} =
        ⋂ k : Fin K,
          {x : P3Decision K | projBPair k x ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) ∧
            projDd k x +
              (-Convex.shannonRatePerspective (tD k) (hDSq k / N0) (projBPair k x)) ≤ 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_prod, Set.mem_Ici, projBPair, projB,
        projPD, projDd, LinearMap.prod_apply, Function.prod_apply, LinearMap.coe_mk,
        AddHom.coe_mk, Convex.shannonRatePerspective_apply, dlRateCap_apply, ← sub_eq_add_neg,
        sub_nonpos]
      have harg : ∀ k, 1 + (hDSq k / N0) * x.2.2.1 k / x.1 k =
          1 + x.2.2.1 k * hDSq k / (N0 * x.1 k) := fun k ↦ by
        ring
      simp only [harg]
      exact ⟨fun h k ↦ ⟨h.1 k, h.2 k⟩, fun h ↦ ⟨fun k ↦ (h k).1, fun k ↦ (h k).2⟩⟩
    rw [heq]
    refine convex_iInter fun k ↦ ?_
    have hb_nn : 0 ≤ hDSq k / N0 := div_nonneg (hhD k) hN0.le
    have hconc : ConcaveOn ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))
        (Convex.shannonRatePerspective (tD k) (hDSq k / N0)) :=
      Convex.concaveOn_shannonRatePerspective (htD k) hb_nn
    have hcomp : ConcaveOn ℝ {x : P3Decision K | projBPair k x ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)}
        (fun x ↦ Convex.shannonRatePerspective (tD k) (hDSq k / N0) (projBPair k x)) :=
      hconc.comp_linearMap (projBPair k)
    have hlin : ConvexOn ℝ {x : P3Decision K | projBPair k x ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)}
        (fun x ↦ projDd k x) :=
      (projDd k).convexOn hcomp.1
    have hsum := hlin.add hcomp.neg
    exact hsum.convex_le 0
  have hcomp_lat : Convex ℝ {x : P3Decision K | ∀ k, γ (sel k) * x.2.2.2.1 k ≤ tC k * x.2.1 k} := by
    have : {x : P3Decision K | ∀ k, γ (sel k) * x.2.2.2.1 k ≤ tC k * x.2.1 k} =
        ⋂ k : Fin K, {x : P3Decision K | (γ (sel k) • projDu k - tC k • projF k) x ≤ 0} := by
      ext x
      simp [projDu, projF]
    rw [this]
    exact convex_iInter fun k ↦ convex_linear_le_const (γ (sel k) • projDu k - tC k • projF k) 0
  have hpD_bud : Convex ℝ {x : P3Decision K | ∑ k : Fin K, x.2.2.1 k ≤ pDMax} := by
    simpa [sumPDLinear, projPD] using convex_linear_le_const sumPDLinear pDMax
  have hB_bud : Convex ℝ {x : P3Decision K | ∑ k : Fin K, x.1 k ≤ BMax} := by
    simpa [sumBLinear, projB] using convex_linear_le_const sumBLinear BMax
  have hf_bud : Convex ℝ {x : P3Decision K | ∑ k : Fin K, x.2.1 k ≤ fMax} := by
    simpa [sumFLinear, projF] using convex_linear_le_const sumFLinear fMax
  have hset_eq :
      p3FeasibleSet n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax sel =
        ({x : P3Decision K |
          (∀ k, Real.logb 2 |detA k| < x.2.2.2.2.2.1 k) ∧
          (∀ k, lqrCostBound (n k) (nv k) (detM k) (detA k) (trSigmaS k) (x.2.2.2.2.2.1 k) ≤
            x.2.2.2.2.2.2 k)} ∩
          {x : P3Decision K |
            ∀ k, x.2.2.2.2.2.1 k ≤ min (ρ (sel k) * x.2.2.2.1 k) (x.2.2.2.2.1 k)} ∩
          {x : P3Decision K |
            (∀ k, 0 ≤ x.1 k) ∧
            (∀ k, x.2.2.2.1 k ≤ ulRateCap (tU k) (x.1 k) (pUMax (sel k)) (hUSq (sel k)) N0)} ∩
          {x : P3Decision K |
            (∀ k, 0 ≤ x.1 k ∧ 0 ≤ x.2.2.1 k) ∧
            (∀ k, x.2.2.2.2.1 k ≤ dlRateCap (tD k) (x.1 k) (x.2.2.1 k) (hDSq k) N0)} ∩
          {x : P3Decision K | ∀ k, γ (sel k) * x.2.2.2.1 k ≤ tC k * x.2.1 k} ∩
          {x : P3Decision K | ∑ k : Fin K, x.2.2.1 k ≤ pDMax} ∩
          {x : P3Decision K | ∑ k : Fin K, x.1 k ≤ BMax} ∩
          {x : P3Decision K | ∑ k : Fin K, x.2.1 k ≤ fMax} ∩
          {x : P3Decision K | ∀ k, 0 ≤ x.2.1 k}) := by
    ext x
    simp only [mem_p3FeasibleSet_iff, isP3Feasible_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      forall_and]
    tauto
  rw [hset_eq]
  exact (((((((hlqr.inter hcner).inter hul).inter hdl).inter hcomp_lat).inter hpD_bud).inter
    hB_bud).inter hf_bud).inter hf_nn

/-- Convexity of `(p3NonlinearProgram ...).feasibleSet` intersected with the open stability
domain `∀ k, Real.logb 2 |detA k| < x.2.2.2.2.2.1 k`, directly matching `(P3)` as an
`Optimization.NonlinearProgram`. -/
theorem convex_p3NonlinearProgram_feasibleSet {S K : ℕ} (n : Fin K → ℕ)
    (nv detM detA trSigmaS : Fin K → ℝ) (ρ γ : Fin S → ℝ) (tU tD tC : Fin K → ℝ)
    (hUSq : Fin S → ℝ) (hDSq : Fin K → ℝ) (N0 : ℝ) (pUMax : Fin S → ℝ) (pDMax BMax fMax : ℝ)
    (sel : Fin K → Fin S)
    (hn : ∀ k, 0 < n k) (hnv : ∀ k, 0 ≤ nv k) (htU : ∀ k, 0 ≤ tU k) (htD : ∀ k, 0 ≤ tD k)
    (hhU : ∀ k, 0 ≤ hUSq (sel k)) (hhD : ∀ k, 0 ≤ hDSq k) (hpU : ∀ k, 0 ≤ pUMax (sel k))
    (hN0 : 0 < N0) :
    Convex ℝ
      ((p3NonlinearProgram n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax
        fMax sel).feasibleSet ∩
          {x : P3Decision K | ∀ k, Real.logb 2 |detA k| < x.2.2.2.2.2.1 k}) := by
  have heq :
      (p3NonlinearProgram n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax
          fMax sel).feasibleSet ∩
        {x : P3Decision K | ∀ k, Real.logb 2 |detA k| < x.2.2.2.2.2.1 k} =
      p3FeasibleSet n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax
        sel := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
      Optimization.NonlinearProgram.mem_feasibleSet_iff, mem_p3FeasibleSet_iff]
    exact (isP3Feasible_iff_nonlinearProgram n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0
      pUMax pDMax BMax fMax sel x).symm
  rw [heq]
  exact convex_p3FeasibleSet n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax
    fMax sel hn hnv htU htD hhU hhD hpU hN0

/-- **Convexity of `(P3)` (Theorem 1)**: the sum LQR cost objective `x ↦ ∑ k, x.2.2.2.2.2.2 k`
is convex on the convex feasible set `p3FeasibleSet`. -/
theorem convexOn_p3Objective {S K : ℕ} (n : Fin K → ℕ) (nv detM detA trSigmaS : Fin K → ℝ)
    (ρ γ : Fin S → ℝ) (tU tD tC : Fin K → ℝ) (hUSq : Fin S → ℝ) (hDSq : Fin K → ℝ)
    (N0 : ℝ) (pUMax : Fin S → ℝ) (pDMax BMax fMax : ℝ) (sel : Fin K → Fin S)
    (hn : ∀ k, 0 < n k) (hnv : ∀ k, 0 ≤ nv k) (htU : ∀ k, 0 ≤ tU k) (htD : ∀ k, 0 ≤ tD k)
    (hhU : ∀ k, 0 ≤ hUSq (sel k)) (hhD : ∀ k, 0 ≤ hDSq k) (hpU : ∀ k, 0 ≤ pUMax (sel k))
    (hN0 : 0 < N0) :
    ConvexOn ℝ
      (p3FeasibleSet n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax sel)
      (fun x : P3Decision K ↦ ∑ k : Fin K, x.2.2.2.2.2.2 k) := by
  let objLin : P3Decision K →ₗ[ℝ] ℝ := ∑ k : Fin K, projL k
  have hobj_eq : (fun x : P3Decision K ↦ ∑ k : Fin K, x.2.2.2.2.2.2 k) = objLin := by
    ext x
    simp [objLin, projL]
  rw [hobj_eq]
  exact objLin.convexOn
    (convex_p3FeasibleSet n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax pDMax BMax fMax
      sel hn hnv htU htD hhU hhD hpU hN0)

/-- Multi-loop non-vacuity witness for `(P3)` (`S = 3, K = 2, n = 2`) with distinct state
determinants `detA = ![2, 4]`, distinct computational intensities `γ = ![1, 2, 1]`, and unequal
bandwidth/power allocations, verifying joint feasibility in `p3FeasibleSet` and
`p3NonlinearProgram.IsFeasible` as well as convexity of `p3Objective` on `p3FeasibleSet`. -/
theorem p3FeasibleSet_nonempty_witness :
    let n : Fin 2 → ℕ := fun _ ↦ 2
    let nv : Fin 2 → ℝ := fun _ ↦ 1
    let detM : Fin 2 → ℝ := fun _ ↦ 1
    let detA : Fin 2 → ℝ := ![2, 4]
    let trSigmaS : Fin 2 → ℝ := fun _ ↦ 1
    let ρ : Fin 3 → ℝ := fun _ ↦ 1
    let γ : Fin 3 → ℝ := ![1, 2, 1]
    let tU : Fin 2 → ℝ := fun _ ↦ 1
    let tD : Fin 2 → ℝ := fun _ ↦ 1
    let tC : Fin 2 → ℝ := fun _ ↦ 1
    let hUSq : Fin 3 → ℝ := ![3, 6, 1]
    let hDSq : Fin 2 → ℝ := ![3, 6]
    let N0 : ℝ := 1
    let pUMax : Fin 3 → ℝ := fun _ ↦ 1
    let sel : Fin 2 → Fin 3 := ![0, 1]
    let B : Fin 2 → ℝ := ![1, 2]
    let f : Fin 2 → ℝ := ![2, 6]
    let pD : Fin 2 → ℝ := ![1, 1]
    let Du : Fin 2 → ℝ := ![2, 3]
    let Dd : Fin 2 → ℝ := ![2, 4]
    let Dsc : Fin 2 → ℝ := ![2, 3]
    let l : Fin 2 → ℝ := ![3, 3]
    let x₀ : P3Decision 2 := (B, f, pD, Du, Dd, Dsc, l)
    x₀ ∈ p3FeasibleSet n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax 2 3 8 sel ∧
      (p3NonlinearProgram n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax 2 3 8
        sel).IsFeasible x₀ ∧
      ConvexOn ℝ
        (p3FeasibleSet n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax 2 3 8 sel)
        p3Objective := by
  intro n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax sel B f pD Du Dd Dsc l x₀
  have hlogA0 : Real.logb 2 |detA 0| = 1 := by
    rw [show detA 0 = (2 : ℝ) from rfl, abs_of_pos zero_lt_two, Real.logb_self_eq_one one_lt_two]
  have hlogA1 : Real.logb 2 |detA 1| = 2 := by
    rw [show detA 1 = (4 : ℝ) from rfl, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, Real.logb_rpow zero_lt_two (by norm_num)]
  have hlog4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, Real.logb_rpow zero_lt_two (by norm_num)]
  have hfeas :
      x₀ ∈ p3FeasibleSet n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax 2 3 8 sel := by
    rw [mem_p3FeasibleSet_iff, isP3Feasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k; fin_cases k
      · dsimp only [x₀, n, nv, detM, trSigmaS, Dsc, l]
        rw [lqrCostBound_apply, show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hlogA0]
        norm_num
      · dsimp only [x₀, n, nv, detM, trSigmaS, Dsc, l]
        rw [lqrCostBound_apply, show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hlogA1]
        norm_num
    · intro k; fin_cases k
      · change Real.logb 2 |detA 0| < Dsc 0; rw [hlogA0]; dsimp only [Dsc]; norm_num
      · change Real.logb 2 |detA 1| < Dsc 1; rw [hlogA1]; dsimp only [Dsc]; norm_num
    · intro k; fin_cases k
      · dsimp only [x₀, Dsc, ρ, sel, Du, Dd]; norm_num
      · change (3 : ℝ) ≤ min (1 * 3) 4; norm_num
    · intro k; fin_cases k
      · dsimp only [x₀, Du, tU, B, pUMax, hUSq, N0, sel]
        rw [ulRateCap_apply]; norm_num; rw [hlog4]
      · dsimp only [x₀, Du, tU, B, pUMax, hUSq, N0, sel]
        rw [ulRateCap_apply]; norm_num; rw [hlog4]; norm_num
    · intro k; fin_cases k
      · dsimp only [x₀, Dd, tD, B, pD, hDSq, N0]
        rw [dlRateCap_apply]; norm_num; rw [hlog4]
      · dsimp only [x₀, Dd, tD, B, pD, hDSq, N0]
        rw [dlRateCap_apply]; norm_num; rw [hlog4]; norm_num
    · intro k; fin_cases k <;> dsimp only [x₀, γ, sel, Du, tC, f] <;> norm_num
    · dsimp only [x₀, pD]; norm_num [Fin.sum_univ_two]
    · dsimp only [x₀, B]; norm_num [Fin.sum_univ_two]
    · dsimp only [x₀, f]; norm_num [Fin.sum_univ_two]
    · intro k; fin_cases k <;> dsimp only [x₀, B] <;> norm_num
    · intro k; fin_cases k <;> dsimp only [x₀, f] <;> norm_num
    · intro k; fin_cases k <;> dsimp only [x₀, pD] <;> norm_num
  refine ⟨hfeas, (isP3Feasible_iff_nonlinearProgram n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq
    N0 pUMax 2 3 8 sel x₀).mp hfeas |>.1, ?_⟩
  simpa [p3Objective_def] using
    convexOn_p3Objective n nv detM detA trSigmaS ρ γ tU tD tC hUSq hDSq N0 pUMax 2 3 8 sel
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun k ↦ by fin_cases k <;> dsimp only [hUSq, sel] <;> norm_num)
      (fun k ↦ by fin_cases k <;> dsimp only [hDSq] <;> norm_num)
      (fun _ ↦ by norm_num) zero_lt_one

end ConvexityOfP3

end Papers.arxiv_2603_23217
