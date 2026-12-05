module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaume Llabrés, Maxi San Miguel, Raúl Toral,
   "Partisan voter model on complex networks: Dynamics of local ordering", arXiv:2606.05062
   (v2), https://arxiv.org/abs/2606.05062, DOI: https://doi.org/10.1016/j.chaos.2026.118987.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05062.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Order.Field

/-!
# Partisan Voter Model on Complex Networks: Mean-Field Limit

Formalizes Section 2.1 (`Mean-field limit`) of Jaume Llabrés, Maxi San Miguel, and Raúl Toral,
*Partisan voter model on complex networks: Dynamics of local ordering* (`arXiv:2606.05062v2`).
All results are proved under standard Lean axioms.

## Main declarations

- `mfRhoPlus`, `mfRhoMinus`, `mfRhoSat`, `mfRhoUnsat`, `mfRhoTotal`: thermodynamic-limit active
  link densities on the complete graph as functions of `(Δ, Σ)` (Equations (8a)–(8d), (9)).
- `mfRhoPlus_add_mfRhoMinus_add_mfRhoSat_add_mfRhoUnsat`: exact sum identity
  `ρ^+ + ρ^- + ρ^s + ρ^u = 1 / 2 - 2Δ^2` (Equation (9)).
- `activeDensityPlus_top_eq`, `activeDensityMinus_top_eq`, `activeDensitySat_top_eq`,
  `activeDensityUnsat_top_eq`, `activeDensity_top_eq`: exact finite-`N` active link densities on
  the complete graph `⊤ : SimpleGraph V` carrying the finite-size factor `N / (N - 1)`.
- `tendsto_finiteSizeFactor_mul`: thermodynamic limit `(N / (N - 1)) * x → x` as `N → ∞`.
- `mfDeltaRhs`, `mfSigmaRhs`, `IsMFFixedPoint`: mean-field ODE vector field and stationary-point
  predicate (Equations (10)–(11)).
- `isMFFixedPoint_consensus_plus`, `isMFFixedPoint_consensus_minus`, `isMFFixedPoint_coexistence`,
  `isMFFixedPoint_iff_of_ne_zero`, `isMFFixedPoint_zero_iff`: consensus fixed points
  `(±1/2, 1/2)`, coexistence fixed point `(0, (1 + ε)/2)`, stationary active-link decompositions
  (Equations (12)–(14)), and complete fixed-point classification.
- `hasDerivAt_mfDeltaRhs_delta`, `hasDerivAt_mfDeltaRhs_sigma`, `hasDerivAt_mfSigmaRhs_delta`,
  `hasDerivAt_mfSigmaRhs_sigma`: partial derivatives forming the mean-field Jacobian, showing
  local asymptotic stability of `(0, (1 + ε)/2)` (`diag(-ε^2, -1)`) and saddle instability of
  `(±1/2, 1/2)` (`tr = -1`, `det = -2ε^2 < 0`) for `ε ≠ 0`.

## Source correspondence

- `main_v3_arXiv.tex`, Section 2.1 (`Mean-field limit`), Equations (8a)–(8d), (9)–(14).
-/

public section

namespace Papers.arxiv_2606_05062

open Finset SimpleGraph Filter

section CompleteGraphDensities

/-- Thermodynamic-limit complete-graph density `ρ^+ = (Σ + Δ)(1 - Σ - Δ) / 2` of active links
between agents with preference `p = +1` (`main_v3_arXiv.tex`, Eq. (8a)). -/
@[expose] noncomputable def mfRhoPlus (Δ S : ℝ) : ℝ :=
  (S + Δ) * (1 - S - Δ) / 2

theorem mfRhoPlus_def (Δ S : ℝ) :
    mfRhoPlus Δ S = (S + Δ) * (1 - S - Δ) / 2 := rfl

/-- Thermodynamic-limit complete-graph density `ρ^- = (Σ - Δ)(1 - Σ + Δ) / 2` of active links
between agents with preference `p = -1` (`main_v3_arXiv.tex`, Eq. (8b)). -/
@[expose] noncomputable def mfRhoMinus (Δ S : ℝ) : ℝ :=
  (S - Δ) * (1 - S + Δ) / 2

theorem mfRhoMinus_def (Δ S : ℝ) :
    mfRhoMinus Δ S = (S - Δ) * (1 - S + Δ) / 2 := rfl

/-- Thermodynamic-limit complete-graph density `ρ^s = (Σ + Δ)(Σ - Δ) / 2` of active links
between satisfied agents (`main_v3_arXiv.tex`, Eq. (8c)). -/
@[expose] noncomputable def mfRhoSat (Δ S : ℝ) : ℝ :=
  (S + Δ) * (S - Δ) / 2

theorem mfRhoSat_def (Δ S : ℝ) :
    mfRhoSat Δ S = (S + Δ) * (S - Δ) / 2 := rfl

/-- Thermodynamic-limit complete-graph density `ρ^u = (1 - Σ + Δ)(1 - Σ - Δ) / 2` of active links
between unsatisfied agents (`main_v3_arXiv.tex`, Eq. (8d)). -/
@[expose] noncomputable def mfRhoUnsat (Δ S : ℝ) : ℝ :=
  (1 - S + Δ) * (1 - S - Δ) / 2

theorem mfRhoUnsat_def (Δ S : ℝ) :
    mfRhoUnsat Δ S = (1 - S + Δ) * (1 - S - Δ) / 2 := rfl

/-- Thermodynamic-limit complete-graph total active-link density `ρ = 1/2 - 2Δ^2`
(`main_v3_arXiv.tex`, Eq. (9)). -/
@[expose] noncomputable def mfRhoTotal (Δ : ℝ) : ℝ :=
  1 / 2 - 2 * Δ ^ 2

theorem mfRhoTotal_def (Δ : ℝ) :
    mfRhoTotal Δ = 1 / 2 - 2 * Δ ^ 2 := rfl

/-- Sum of the four mean-field active link densities equals `1 / 2 - 2Δ^2`
(`main_v3_arXiv.tex`, Eq. (9)). -/
theorem mfRhoPlus_add_mfRhoMinus_add_mfRhoSat_add_mfRhoUnsat (Δ S : ℝ) :
    mfRhoPlus Δ S + mfRhoMinus Δ S + mfRhoSat Δ S + mfRhoUnsat Δ S = mfRhoTotal Δ := by
  rw [mfRhoPlus_def, mfRhoMinus_def, mfRhoSat_def, mfRhoUnsat_def, mfRhoTotal_def]
  ring

/-- Total active-link density decomposes into its four mean-field components
(`main_v3_arXiv.tex`, Eq. (9)). -/
theorem mfRhoTotal_eq_sum (Δ S : ℝ) :
    mfRhoTotal Δ = mfRhoPlus Δ S + mfRhoMinus Δ S + mfRhoSat Δ S + mfRhoUnsat Δ S :=
  (mfRhoPlus_add_mfRhoMinus_add_mfRhoSat_add_mfRhoUnsat Δ S).symm

/-- Real indicator of membership in agent class `(σ, π)`. -/
private noncomputable def classInd {V : Type*} (s p : V → Spin) (σ π : Spin) (i : V) : ℝ :=
  if s i = σ ∧ p i = π then 1 else 0

private theorem classInd_mul_self_eq_zero {V : Type*} (s p : V → Spin) {σ₁ π₁ σ₂ π₂ : Spin}
    (hne : (σ₁, π₁) ≠ (σ₂, π₂)) (i : V) :
    classInd s p σ₁ π₁ i * classInd s p σ₂ π₂ i = 0 := by
  simp only [classInd]
  split_ifs with h1 h2
  · exact False.elim (hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)))
  · ring
  · ring
  · ring

private theorem sum_classInd {V : Type*} [Fintype V] (s p : V → Spin) (σ π : Spin) :
    ∑ i : V, classInd s p σ π i = (classCount s p σ π : ℝ) := by
  classical
  simp only [classInd, classCount_def, Finset.sum_boole]

private theorem sum_top_neighbor_mul_eq {V : Type*} [Fintype V] [DecidableEq V] (a b : V → ℝ)
    (hdiag : ∀ i : V, a i * b i = 0) :
    (∑ i : V, ∑ j ∈ (⊤ : SimpleGraph V).neighborFinset i, a i * b j) =
      (∑ i : V, a i) * (∑ j : V, b j) := by
  have hrow : ∀ i : V,
      (∑ j ∈ (⊤ : SimpleGraph V).neighborFinset i, a i * b j) = ∑ j : V, a i * b j := by
    intro i
    have hnb : (⊤ : SimpleGraph V).neighborFinset i = Finset.univ.erase i := by
      ext j
      simp [ne_comm]
    rw [hnb, ← Finset.add_sum_erase Finset.univ (fun j ↦ a i * b j) (Finset.mem_univ i), hdiag i,
      zero_add]
  simp_rw [hrow, ← Finset.mul_sum, ← Finset.sum_mul]

private theorem kernel_plus_eq (si sj pi pj : Spin) :
    (1 - si.toReal * sj.toReal) * (1 + pi.toReal) * (1 + pj.toReal) =
      8 * ((if si = .plus ∧ pi = .plus then (1 : ℝ) else 0) *
            (if sj = .minus ∧ pj = .plus then (1 : ℝ) else 0) +
           (if si = .minus ∧ pi = .plus then (1 : ℝ) else 0) *
            (if sj = .plus ∧ pj = .plus then (1 : ℝ) else 0)) := by
  cases si <;> cases sj <;> cases pi <;> cases pj <;> norm_num

private theorem kernel_minus_eq (si sj pi pj : Spin) :
    (1 - si.toReal * sj.toReal) * (1 - pi.toReal) * (1 - pj.toReal) =
      8 * ((if si = .plus ∧ pi = .minus then (1 : ℝ) else 0) *
            (if sj = .minus ∧ pj = .minus then (1 : ℝ) else 0) +
           (if si = .minus ∧ pi = .minus then (1 : ℝ) else 0) *
            (if sj = .plus ∧ pj = .minus then (1 : ℝ) else 0)) := by
  cases si <;> cases sj <;> cases pi <;> cases pj <;> norm_num

private theorem kernel_sat_eq (si sj pi pj : Spin) :
    (1 - si.toReal * sj.toReal) * (1 + si.toReal * pi.toReal) * (1 + sj.toReal * pj.toReal) =
      8 * ((if si = .plus ∧ pi = .plus then (1 : ℝ) else 0) *
            (if sj = .minus ∧ pj = .minus then (1 : ℝ) else 0) +
           (if si = .minus ∧ pi = .minus then (1 : ℝ) else 0) *
            (if sj = .plus ∧ pj = .plus then (1 : ℝ) else 0)) := by
  cases si <;> cases sj <;> cases pi <;> cases pj <;> norm_num

private theorem kernel_unsat_eq (si sj pi pj : Spin) :
    (1 - si.toReal * sj.toReal) * (1 - si.toReal * pi.toReal) * (1 - sj.toReal * pj.toReal) =
      8 * ((if si = .plus ∧ pi = .minus then (1 : ℝ) else 0) *
            (if sj = .minus ∧ pj = .plus then (1 : ℝ) else 0) +
           (if si = .minus ∧ pi = .plus then (1 : ℝ) else 0) *
            (if sj = .plus ∧ pj = .minus then (1 : ℝ) else 0)) := by
  cases si <;> cases sj <;> cases pi <;> cases pj <;> norm_num

private theorem top_totalLinks_real {V : Type*} [Fintype V] [DecidableEq V]
    (hN : 2 ≤ Fintype.card V) :
    (totalLinks (⊤ : SimpleGraph V) : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 := by
  have hdeg : ∀ i : V, (⊤ : SimpleGraph V).degree i = Fintype.card V - 1 := by
    intro i
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : (⊤ : SimpleGraph V).neighborFinset i = Finset.univ.erase i := by
      ext j
      simp [ne_comm]
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  have htwo : 2 * totalLinks (⊤ : SimpleGraph V) = Fintype.card V * (Fintype.card V - 1) := by
    rw [two_mul_totalLinks_eq_sum_degrees]
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have h1 : 1 ≤ Fintype.card V := by omega
  have hcast :
      2 * (totalLinks (⊤ : SimpleGraph V) : ℝ) =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    have hnat : ((2 * totalLinks (⊤ : SimpleGraph V) : ℕ) : ℝ) =
        ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := congrArg Nat.cast htwo
    push_cast [Nat.cast_sub h1] at hnat
    exact hnat
  linarith

private theorem top_classPair_ratio {V : Type*} [Fintype V] [DecidableEq V]
    (hN : 2 ≤ Fintype.card V) (s p : V → Spin) (σ₁ π₁ σ₂ π₂ : Spin) :
    (16 * ((classCount s p σ₁ π₁ : ℝ) * (classCount s p σ₂ π₂ : ℝ))) /
        (16 * (totalLinks (⊤ : SimpleGraph V) : ℝ)) =
      ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) *
        (2 * classDensity s p σ₁ π₁ * classDensity s p σ₂ π₂) := by
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card V)
  have hNm1pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hN
    linarith
  rw [top_totalLinks_real hN, classDensity_def, classDensity_def]
  field_simp [hNpos.ne', hNm1pos.ne']

/-- Finite-`N` complete-graph formula for `ρ^+` (`main_v3_arXiv.tex`, Eq. (8a)). -/
theorem activeDensityPlus_top_eq {V : Type*} [Fintype V] [DecidableEq V]
    (hN : 2 ≤ Fintype.card V) {p : V → Spin} (hp : EqualPreference p) (s : V → Spin) :
    activeDensityPlus (⊤ : SimpleGraph V) s p =
      ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) *
        mfRhoPlus (imbalance s p) (satisfiedDensity s p) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [activeDensityPlus_def]
  have hnum :
      (∑ i : V, ∑ j ∈ (⊤ : SimpleGraph V).neighborFinset i,
        (1 - (s i).toReal * (s j).toReal) * (1 + (p i).toReal) * (1 + (p j).toReal)) =
      16 * ((classCount s p .plus .plus : ℝ) * (classCount s p .minus .plus : ℝ)) := by
    simp_rw [kernel_plus_eq, ← Finset.mul_sum, Finset.sum_add_distrib]
    change 8 * ((∑ i : V, ∑ j ∈ (⊤ : SimpleGraph V).neighborFinset i,
        classInd s p .plus .plus i * classInd s p .minus .plus j) +
      (∑ i : V, ∑ j ∈ (⊤ : SimpleGraph V).neighborFinset i,
        classInd s p .minus .plus i * classInd s p .plus .plus j)) = _
    rw [sum_top_neighbor_mul_eq _ _ (classInd_mul_self_eq_zero s p (by decide)),
      sum_top_neighbor_mul_eq _ _ (classInd_mul_self_eq_zero s p (by decide)),
      sum_classInd, sum_classInd]
    ring
  rw [hnum, top_classPair_ratio hN, classDensity_plus_plus_eq, classDensity_minus_plus_eq hp,
    mfRhoPlus_def]
  ring

/-- Finite-`N` complete-graph formula for `ρ^-` (`main_v3_arXiv.tex`, Eq. (8b)). -/
theorem activeDensityMinus_top_eq {V : Type*} [Fintype V] [DecidableEq V]
    (hN : 2 ≤ Fintype.card V) {p : V → Spin} (hp : EqualPreference p) (s : V → Spin) :
    activeDensityMinus (⊤ : SimpleGraph V) s p =
      ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) *
        mfRhoMinus (imbalance s p) (satisfiedDensity s p) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [activeDensityMinus_def]
  have hnum :
      (∑ i : V, ∑ j ∈ (⊤ : SimpleGraph V).neighborFinset i,
        (1 - (s i).toReal * (s j).toReal) * (1 - (p i).toReal) * (1 - (p j).toReal)) =
      16 * ((classCount s p .plus .minus : ℝ) * (classCount s p .minus .minus : ℝ)) := by
    simp_rw [kernel_minus_eq, ← Finset.mul_sum, Finset.sum_add_distrib]
    change 8 * ((∑ i : V, ∑ j ∈ (⊤ : SimpleGraph V).neighborFinset i,
        classInd s p .plus .minus i * classInd s p .minus .minus j) +
      (∑ i : V, ∑ j ∈ (⊤ : SimpleGraph V).neighborFinset i,
        classInd s p .minus .minus i * classInd s p .plus .minus j)) = _
    rw [sum_top_neighbor_mul_eq _ _ (classInd_mul_self_eq_zero s p (by decide)),
      sum_top_neighbor_mul_eq _ _ (classInd_mul_self_eq_zero s p (by decide)),
      sum_classInd, sum_classInd]
    ring
  rw [hnum, top_classPair_ratio hN, classDensity_plus_minus_eq hp, classDensity_minus_minus_eq,
    mfRhoMinus_def]
  ring

/-- Finite-`N` complete-graph formula for `ρ^s` (`main_v3_arXiv.tex`, Eq. (8c)). -/
theorem activeDensitySat_top_eq {V : Type*} [Fintype V] [DecidableEq V]
    (hN : 2 ≤ Fintype.card V) (s p : V → Spin) :
    activeDensitySat (⊤ : SimpleGraph V) s p =
      ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) *
        mfRhoSat (imbalance s p) (satisfiedDensity s p) := by
  rw [activeDensitySat_def]
  have hnum :
      (∑ i : V, ∑ j ∈ (⊤ : SimpleGraph V).neighborFinset i,
        (1 - (s i).toReal * (s j).toReal) *
          (1 + (s i).toReal * (p i).toReal) * (1 + (s j).toReal * (p j).toReal)) =
      16 * ((classCount s p .plus .plus : ℝ) * (classCount s p .minus .minus : ℝ)) := by
    simp_rw [kernel_sat_eq, ← Finset.mul_sum, Finset.sum_add_distrib]
    change 8 * ((∑ i : V, ∑ j ∈ (⊤ : SimpleGraph V).neighborFinset i,
        classInd s p .plus .plus i * classInd s p .minus .minus j) +
      (∑ i : V, ∑ j ∈ (⊤ : SimpleGraph V).neighborFinset i,
        classInd s p .minus .minus i * classInd s p .plus .plus j)) = _
    rw [sum_top_neighbor_mul_eq _ _ (classInd_mul_self_eq_zero s p (by decide)),
      sum_top_neighbor_mul_eq _ _ (classInd_mul_self_eq_zero s p (by decide)),
      sum_classInd, sum_classInd]
    ring
  rw [hnum, top_classPair_ratio hN, classDensity_plus_plus_eq, classDensity_minus_minus_eq,
    mfRhoSat_def]
  ring

/-- Finite-`N` complete-graph formula for `ρ^u` (`main_v3_arXiv.tex`, Eq. (8d)). -/
theorem activeDensityUnsat_top_eq {V : Type*} [Fintype V] [DecidableEq V]
    (hN : 2 ≤ Fintype.card V) {p : V → Spin} (hp : EqualPreference p) (s : V → Spin) :
    activeDensityUnsat (⊤ : SimpleGraph V) s p =
      ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) *
        mfRhoUnsat (imbalance s p) (satisfiedDensity s p) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [activeDensityUnsat_def]
  have hnum :
      (∑ i : V, ∑ j ∈ (⊤ : SimpleGraph V).neighborFinset i,
        (1 - (s i).toReal * (s j).toReal) *
          (1 - (s i).toReal * (p i).toReal) * (1 - (s j).toReal * (p j).toReal)) =
      16 * ((classCount s p .plus .minus : ℝ) * (classCount s p .minus .plus : ℝ)) := by
    simp_rw [kernel_unsat_eq, ← Finset.mul_sum, Finset.sum_add_distrib]
    change 8 * ((∑ i : V, ∑ j ∈ (⊤ : SimpleGraph V).neighborFinset i,
        classInd s p .plus .minus i * classInd s p .minus .plus j) +
      (∑ i : V, ∑ j ∈ (⊤ : SimpleGraph V).neighborFinset i,
        classInd s p .minus .plus i * classInd s p .plus .minus j)) = _
    rw [sum_top_neighbor_mul_eq _ _ (classInd_mul_self_eq_zero s p (by decide)),
      sum_top_neighbor_mul_eq _ _ (classInd_mul_self_eq_zero s p (by decide)),
      sum_classInd, sum_classInd]
    ring
  rw [hnum, top_classPair_ratio hN, classDensity_plus_minus_eq hp, classDensity_minus_plus_eq hp,
    mfRhoUnsat_def]
  ring

/-- Finite-`N` complete-graph formula for total active-link density `ρ`
(`main_v3_arXiv.tex`, Eq. (9)). -/
theorem activeDensity_top_eq {V : Type*} [Fintype V] [DecidableEq V]
    (hN : 2 ≤ Fintype.card V) {p : V → Spin} (hp : EqualPreference p) (s : V → Spin) :
    activeDensity (⊤ : SimpleGraph V) s =
      ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) * mfRhoTotal (imbalance s p) := by
  rw [activeDensity_eq_sum (⊤ : SimpleGraph V) s p,
    activeDensityPlus_top_eq hN hp s, activeDensityMinus_top_eq hN hp s,
    activeDensitySat_top_eq hN s p, activeDensityUnsat_top_eq hN hp s,
    ← mul_add, ← mul_add, ← mul_add,
    mfRhoPlus_add_mfRhoMinus_add_mfRhoSat_add_mfRhoUnsat]

/-- Thermodynamic limit `N / (N - 1) → 1` as `N → ∞`. -/
theorem tendsto_finiteSizeFactor :
    Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) - 1)) atTop (nhds 1) := by
  have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1) tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ ↦ 1 + ((N : ℝ) - 1)⁻¹) atTop (nhds (1 + 0)) :=
    (tendsto_inv_atTop_zero.comp h1).const_add 1
  rw [add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hNm1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  field_simp [hNm1]
  ring

/-- Thermodynamic limit `(N / (N - 1)) * x → x` as `N → ∞`, connecting finite-`N` complete-graph
densities to the mean-field expressions (Eqs. (8a)–(8d), (9)). -/
theorem tendsto_finiteSizeFactor_mul (x : ℝ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) - 1) * x) atTop (nhds x) := by
  simpa using tendsto_finiteSizeFactor.mul_const x

end CompleteGraphDensities

section MeanFieldDynamics

/-- Right-hand side `dΔ/dt = ε Δ (1 - 2Σ)` of the mean-field imbalance ODE
(`main_v3_arXiv.tex`, Eq. (10)). -/
@[expose] noncomputable def mfDeltaRhs (ε Δ S : ℝ) : ℝ :=
  ε * Δ * (1 - 2 * S)

theorem mfDeltaRhs_def (ε Δ S : ℝ) :
    mfDeltaRhs ε Δ S = ε * Δ * (1 - 2 * S) := rfl

/-- Right-hand side `dΣ/dt = (1 + ε)/2 - Σ - 2ε Δ^2` of the mean-field satisfied-density ODE
(`main_v3_arXiv.tex`, Eq. (11)). -/
@[expose] noncomputable def mfSigmaRhs (ε Δ S : ℝ) : ℝ :=
  (1 + ε) / 2 - S - 2 * ε * Δ ^ 2

theorem mfSigmaRhs_def (ε Δ S : ℝ) :
    mfSigmaRhs ε Δ S = (1 + ε) / 2 - S - 2 * ε * Δ ^ 2 := rfl

/-- Fixed-point predicate for the mean-field dynamical system (Eqs. (10)–(11)). -/
@[expose] def IsMFFixedPoint (ε Δ S : ℝ) : Prop :=
  mfDeltaRhs ε Δ S = 0 ∧ mfSigmaRhs ε Δ S = 0

@[simp]
theorem isMFFixedPoint_iff (ε Δ S : ℝ) :
    IsMFFixedPoint ε Δ S ↔ mfDeltaRhs ε Δ S = 0 ∧ mfSigmaRhs ε Δ S = 0 := Iff.rfl

/-- Positive consensus `(Δ, Σ) = (1/2, 1/2)` is a mean-field fixed point for every `ε`
(`main_v3_arXiv.tex`, Eq. (12)). -/
theorem isMFFixedPoint_consensus_plus (ε : ℝ) :
    IsMFFixedPoint ε (1 / 2) (1 / 2) := by
  rw [isMFFixedPoint_iff, mfDeltaRhs_def, mfSigmaRhs_def]
  constructor <;> ring

/-- Negative consensus `(Δ, Σ) = (-1/2, 1/2)` is a mean-field fixed point for every `ε`
(`main_v3_arXiv.tex`, Eq. (12)). -/
theorem isMFFixedPoint_consensus_minus (ε : ℝ) :
    IsMFFixedPoint ε (-1 / 2) (1 / 2) := by
  rw [isMFFixedPoint_iff, mfDeltaRhs_def, mfSigmaRhs_def]
  constructor <;> ring

/-- All mean-field active link densities vanish at the positive consensus fixed point `(1/2, 1/2)`
(`main_v3_arXiv.tex`, Section 2.1). -/
theorem mfRho_consensus_plus :
    mfRhoPlus (1 / 2) (1 / 2) = 0 ∧
    mfRhoMinus (1 / 2) (1 / 2) = 0 ∧
    mfRhoSat (1 / 2) (1 / 2) = 0 ∧
    mfRhoUnsat (1 / 2) (1 / 2) = 0 ∧
    mfRhoTotal (1 / 2) = 0 := by
  rw [mfRhoPlus_def, mfRhoMinus_def, mfRhoSat_def, mfRhoUnsat_def, mfRhoTotal_def]
  norm_num

/-- All mean-field active link densities vanish at the negative consensus fixed point `(-1/2, 1/2)`
(`main_v3_arXiv.tex`, Section 2.1). -/
theorem mfRho_consensus_minus :
    mfRhoPlus (-1 / 2) (1 / 2) = 0 ∧
    mfRhoMinus (-1 / 2) (1 / 2) = 0 ∧
    mfRhoSat (-1 / 2) (1 / 2) = 0 ∧
    mfRhoUnsat (-1 / 2) (1 / 2) = 0 ∧
    mfRhoTotal (-1 / 2) = 0 := by
  rw [mfRhoPlus_def, mfRhoMinus_def, mfRhoSat_def, mfRhoUnsat_def, mfRhoTotal_def]
  norm_num

/-- Coexistence state `(Δ, Σ) = (0, (1 + ε)/2)` is a mean-field fixed point for every `ε`
(`main_v3_arXiv.tex`, Eq. (13)). -/
theorem isMFFixedPoint_coexistence (ε : ℝ) :
    IsMFFixedPoint ε 0 ((1 + ε) / 2) := by
  rw [isMFFixedPoint_iff, mfDeltaRhs_def, mfSigmaRhs_def]
  constructor <;> ring

/-- Total active-link density at the coexistence fixed point is `1 / 2`, independent of `ε`
(`main_v3_arXiv.tex`, Section 2.1). -/
theorem mfRhoTotal_coexistence :
    mfRhoTotal 0 = 1 / 2 := by
  rw [mfRhoTotal_def]
  norm_num

/-- Stationary active-link decomposition `(ρ^+, ρ^-, ρ^s, ρ^u)` at the coexistence fixed point
`(0, (1 + ε)/2)` (`main_v3_arXiv.tex`, Eq. (14)). -/
theorem mfRho_coexistence (ε : ℝ) :
    mfRhoPlus 0 ((1 + ε) / 2) = (1 - ε ^ 2) / 8 ∧
    mfRhoMinus 0 ((1 + ε) / 2) = (1 - ε ^ 2) / 8 ∧
    mfRhoSat 0 ((1 + ε) / 2) = (1 + ε) ^ 2 / 8 ∧
    mfRhoUnsat 0 ((1 + ε) / 2) = (1 - ε) ^ 2 / 8 := by
  rw [mfRhoPlus_def, mfRhoMinus_def, mfRhoSat_def, mfRhoUnsat_def]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Complete fixed-point classification for `ε ≠ 0`: the mean-field system has exact fixed points
`(1/2, 1/2)`, `(-1/2, 1/2)`, and `(0, (1 + ε)/2)` (`main_v3_arXiv.tex`, Eqs. (12)–(13)). -/
theorem isMFFixedPoint_iff_of_ne_zero {ε : ℝ} (hε : ε ≠ 0) (Δ S : ℝ) :
    IsMFFixedPoint ε Δ S ↔
      (Δ = 1 / 2 ∧ S = 1 / 2) ∨ (Δ = -1 / 2 ∧ S = 1 / 2) ∨ (Δ = 0 ∧ S = (1 + ε) / 2) := by
  constructor
  · intro hfp
    rw [isMFFixedPoint_iff, mfDeltaRhs_def, mfSigmaRhs_def] at hfp
    rcases hfp with ⟨h1, h2⟩
    have hprod : Δ * (1 - 2 * S) = 0 := by
      have hassoc : ε * (Δ * (1 - 2 * S)) = 0 := by linear_combination h1
      exact (mul_eq_zero.mp hassoc).resolve_left hε
    rcases mul_eq_zero.mp hprod with hΔ | hS
    · right; right
      refine ⟨hΔ, ?_⟩
      rw [hΔ] at h2
      linarith
    · have hSval : S = 1 / 2 := by linarith
      have hΔsq : (Δ - 1 / 2) * (Δ + 1 / 2) = 0 := by
        have hassoc : ε * ((Δ - 1 / 2) * (Δ + 1 / 2)) = 0 := by
          rw [hSval] at h2
          linear_combination -h2 / 2
        exact (mul_eq_zero.mp hassoc).resolve_left hε
      rcases mul_eq_zero.mp hΔsq with hplus | hminus
      · left; exact ⟨by linarith, hSval⟩
      · right; left; exact ⟨by linarith, hSval⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact isMFFixedPoint_consensus_plus ε
    · exact isMFFixedPoint_consensus_minus ε
    · exact isMFFixedPoint_coexistence ε

/-- Fixed-point characterization for `ε = 0` (standard voter model): every state on the line
`Σ = 1 / 2` is stationary (`main_v3_arXiv.tex`, Eqs. (10)–(11)). -/
theorem isMFFixedPoint_zero_iff (Δ S : ℝ) :
    IsMFFixedPoint 0 Δ S ↔ S = 1 / 2 := by
  rw [isMFFixedPoint_iff, mfDeltaRhs_def, mfSigmaRhs_def]
  constructor
  · intro h
    linarith [h.2]
  · intro hS
    subst hS
    constructor <;> ring

/-- Partial derivative `∂(dΔ/dt)/∂Δ = ε(1 - 2Σ)`. -/
theorem hasDerivAt_mfDeltaRhs_delta (ε Δ S : ℝ) :
    HasDerivAt (fun x ↦ mfDeltaRhs ε x S) (ε * (1 - 2 * S)) Δ := by
  have hfun : (fun x ↦ mfDeltaRhs ε x S) = (fun x ↦ (ε * (1 - 2 * S)) * x) :=
    funext fun x ↦ by rw [mfDeltaRhs_def]; ring
  rw [hfun]
  simpa using (hasDerivAt_id Δ).const_mul (ε * (1 - 2 * S))

/-- Partial derivative `∂(dΔ/dt)/∂Σ = -2εΔ`. -/
theorem hasDerivAt_mfDeltaRhs_sigma (ε Δ S : ℝ) :
    HasDerivAt (fun y ↦ mfDeltaRhs ε Δ y) (-2 * ε * Δ) S := by
  have hfun : (fun y ↦ mfDeltaRhs ε Δ y) = (fun y ↦ ε * Δ + (-2 * ε * Δ) * y) :=
    funext fun y ↦ by rw [mfDeltaRhs_def]; ring
  rw [hfun]
  simpa using ((hasDerivAt_id S).const_mul (-2 * ε * Δ)).const_add (ε * Δ)

/-- Partial derivative `∂(dΣ/dt)/∂Δ = -4εΔ`. -/
theorem hasDerivAt_mfSigmaRhs_delta (ε Δ S : ℝ) :
    HasDerivAt (fun x ↦ mfSigmaRhs ε x S) (-4 * ε * Δ) Δ := by
  have hfun : (fun x ↦ mfSigmaRhs ε x S) = (fun x ↦ ((1 + ε) / 2 - S) + (-2 * ε) * x ^ 2) :=
    funext fun x ↦ by rw [mfSigmaRhs_def]; ring
  have hd : HasDerivAt (fun x : ℝ ↦ ((1 + ε) / 2 - S) + (-2 * ε) * x ^ 2)
      ((-2 * ε) * ((2 : ℕ) * Δ ^ 1)) Δ :=
    ((hasDerivAt_pow 2 Δ).const_mul (-2 * ε)).const_add ((1 + ε) / 2 - S)
  have hval : (-2 * ε) * ((2 : ℕ) * Δ ^ 1) = -4 * ε * Δ := by
    push_cast
    ring
  rw [hfun, ← hval]
  exact hd

/-- Partial derivative `∂(dΣ/dt)/∂Σ = -1`. -/
theorem hasDerivAt_mfSigmaRhs_sigma (ε Δ S : ℝ) :
    HasDerivAt (fun y ↦ mfSigmaRhs ε Δ y) (-1) S := by
  have hfun : (fun y ↦ mfSigmaRhs ε Δ y) = (fun y ↦ ((1 + ε) / 2 - 2 * ε * Δ ^ 2) + (-y)) :=
    funext fun y ↦ by rw [mfSigmaRhs_def]; ring
  rw [hfun]
  exact (hasDerivAt_id S).neg.const_add ((1 + ε) / 2 - 2 * ε * Δ ^ 2)

/-- Jacobian at the coexistence fixed point `(0, (1 + ε)/2)` is diagonal `diag(-ε^2, -1)`
(`main_v3_arXiv.tex`, Section 2.1). -/
theorem jacobian_coexistence (ε : ℝ) :
    HasDerivAt (fun x ↦ mfDeltaRhs ε x ((1 + ε) / 2)) (-ε ^ 2) 0 ∧
    HasDerivAt (fun y ↦ mfDeltaRhs ε 0 y) 0 ((1 + ε) / 2) ∧
    HasDerivAt (fun x ↦ mfSigmaRhs ε x ((1 + ε) / 2)) 0 0 ∧
    HasDerivAt (fun y ↦ mfSigmaRhs ε 0 y) (-1) ((1 + ε) / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hasDerivAt_mfDeltaRhs_delta ε 0 ((1 + ε) / 2) using 1
    ring
  · convert hasDerivAt_mfDeltaRhs_sigma ε 0 ((1 + ε) / 2) using 1
    ring
  · convert hasDerivAt_mfSigmaRhs_delta ε 0 ((1 + ε) / 2) using 1
    ring
  · exact hasDerivAt_mfSigmaRhs_sigma ε 0 ((1 + ε) / 2)

/-- For `ε ≠ 0`, both diagonal Jacobian eigenvalues `-ε^2` and `-1` at the coexistence fixed
point `(0, (1 + ε)/2)` are strictly negative (local asymptotic stability). -/
theorem coexistence_eigenvalues_neg {ε : ℝ} (hε : ε ≠ 0) :
    -ε ^ 2 < 0 ∧ (-1 : ℝ) < 0 :=
  ⟨neg_lt_zero.mpr (sq_pos_of_ne_zero hε), by norm_num⟩

/-- Jacobian at the positive consensus fixed point `(1/2, 1/2)` has entries
`((0, -ε), (-2ε, -1))` (`main_v3_arXiv.tex`, Section 2.1). -/
theorem jacobian_consensus_plus (ε : ℝ) :
    HasDerivAt (fun x ↦ mfDeltaRhs ε x (1 / 2)) 0 (1 / 2) ∧
    HasDerivAt (fun y ↦ mfDeltaRhs ε (1 / 2) y) (-ε) (1 / 2) ∧
    HasDerivAt (fun x ↦ mfSigmaRhs ε x (1 / 2)) (-2 * ε) (1 / 2) ∧
    HasDerivAt (fun y ↦ mfSigmaRhs ε (1 / 2) y) (-1) (1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hasDerivAt_mfDeltaRhs_delta ε (1 / 2) (1 / 2) using 1
    ring
  · convert hasDerivAt_mfDeltaRhs_sigma ε (1 / 2) (1 / 2) using 1
    ring
  · convert hasDerivAt_mfSigmaRhs_delta ε (1 / 2) (1 / 2) using 1
    ring
  · exact hasDerivAt_mfSigmaRhs_sigma ε (1 / 2) (1 / 2)

/-- Jacobian at the negative consensus fixed point `(-1/2, 1/2)` has entries
`((0, ε), (2ε, -1))` (`main_v3_arXiv.tex`, Section 2.1). -/
theorem jacobian_consensus_minus (ε : ℝ) :
    HasDerivAt (fun x ↦ mfDeltaRhs ε x (1 / 2)) 0 (-1 / 2) ∧
    HasDerivAt (fun y ↦ mfDeltaRhs ε (-1 / 2) y) ε (1 / 2) ∧
    HasDerivAt (fun x ↦ mfSigmaRhs ε x (1 / 2)) (2 * ε) (-1 / 2) ∧
    HasDerivAt (fun y ↦ mfSigmaRhs ε (-1 / 2) y) (-1) (1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hasDerivAt_mfDeltaRhs_delta ε (-1 / 2) (1 / 2) using 1
    ring
  · convert hasDerivAt_mfDeltaRhs_sigma ε (-1 / 2) (1 / 2) using 1
    ring
  · convert hasDerivAt_mfSigmaRhs_delta ε (-1 / 2) (1 / 2) using 1
    ring
  · exact hasDerivAt_mfSigmaRhs_sigma ε (-1 / 2) (1 / 2)

/-- At both consensus fixed points `(±1/2, 1/2)`, the Jacobian has trace `-1` and determinant
`-2ε^2 < 0` for `ε ≠ 0` (hyperbolic saddle). -/
theorem consensus_jacobian_saddle {ε : ℝ} (hε : ε ≠ 0) :
    (0 + (-1 : ℝ) = -1) ∧
    ((0 : ℝ) * (-1) - (-ε) * (-2 * ε) = -2 * ε ^ 2) ∧
    ((0 : ℝ) * (-1) - ε * (2 * ε) = -2 * ε ^ 2) ∧
    -2 * ε ^ 2 < 0 := by
  refine ⟨by norm_num, by ring, by ring, ?_⟩
  have hsq : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  linarith

end MeanFieldDynamics

end Papers.arxiv_2606_05062
