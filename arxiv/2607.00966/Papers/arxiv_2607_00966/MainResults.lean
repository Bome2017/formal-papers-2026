module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Kraizberg, "Dynamic Averaging on
   Regular Graphs", arXiv:2607.00966, https://arxiv.org/abs/2607.00966. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2607_00966.Model
public import Papers.arxiv_2607_00966.TorusSpectrum

import PaperLib.Combinatorics.ElectricalNetwork.VoltageBounds
import PaperLib.Probability.CoveringHittingTimes.RegularCoverTime
import PaperLib.Probability.GenericChaining.GammaAlpha
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Papers.arxiv_2607_00966.CycleSecondMoment
import Papers.arxiv_2607_00966.TailAndGap
import Papers.arxiv_2607_00966.TailTools
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.Independence.InfinitePi

/-!
# Main Discrepancy Upper and Lower Bounds on Cycles, Tori, and Regular Graphs

Application of the general pairwise concentration and generic-chaining bounds to establish the
sharp discrepancy upper and lower bounds in Dean Kraizberg's *Dynamic Averaging on Regular
Graphs* (`arXiv:2607.00966`, under standard Lean axioms), covering:

1. **Cycle expected gap upper bound** (`cor:cycle-upper`): `E[Gap(t)] ≤ C * √n` on
   `SimpleGraph.cycleGraph n` for all `n ≥ 3`, `0 ≤ w_s ≤ 1`, and `t ≥ 0`.
2. **Two-dimensional discrete torus expected gap upper bound** (`cor:torus`):
   `E[Gap(t)] ≤ C * log(m ^ 2)` on `torusGraph m` for all `m ≥ 1`, `0 ≤ w_s ≤ 1`, and `t ≥ 0`.
3. **Bounded-degree regular graph expected gap upper bound** (`thm:bounded-degree-regular`):
   `E[Gap(t)] ≤ C_d * √|V|` for every finite connected `d`-regular graph, `0 ≤ w_s ≤ 1`, and
   `t ≥ 0`.
4. **Universal logarithmic lower bound and `K_2` counterexample** (`thm:main-lower`):
   `⨆ t, E[Gap(t)] ≥ c_δ * log |V|` for every finite connected `d`-regular graph with
   `Fintype.card V ≠ 2` and arrivals `δ ≤ w_s ≤ 1` (`δ > 0`), together with the exact `K_2`
   (`|V| = 2`, `d = 1`) counterexample where `Gap(t) = 0` identically for all `t`.
5. **Sharp `Ω(√n)` cycle lower bound** (`thm:cycle-lower`): `E[Gap(t)] ≥ c_δ * √n` on
   `SimpleGraph.cycleGraph n` for all `n ≥ 3`, `δ ≤ w_s ≤ 1` (`δ > 0`), and `t ≥ n ^ 3`,
   confirming the conjecture of Alistarh, Nadiradze, and Sabour.

## Main declarations

- `Papers.arxiv_2607_00966.cycle_expected_gap_upper`
- `Papers.arxiv_2607_00966.torus_expected_gap_upper`
- `Papers.arxiv_2607_00966.regular_expected_gap_upper`
- `Papers.arxiv_2607_00966.regular_expected_gap_lower`
- `Papers.arxiv_2607_00966.not_regular_expected_gap_lower_fin_two`
- `Papers.arxiv_2607_00966.cycle_expected_gap_lower`

## Source correspondence

Corresponds to `mainReg.tex`:
- Section 2.
- Section 4.1: upper bounds for the cycle and the 2D torus.
- Section 4.2: `O_d(√n)` upper bound and `Ω_δ(log n)`
  coupon-collector lower bound for regular graphs.
- Section 4.3: Paley--Zygmund combination of second-moment lower
  bounds and fourth-moment tail bounds for the `Ω_δ(√n)` cycle lower bound.

## Formalization Notes

Theorem 2.7 (`\label{thm:main-lower}`, `mainReg.tex:283-291`) states
`sup_{t ≥ 0} E[Gap(t)] ≥ c_δ log n` for every finite connected `d`-regular graph `G = (V, E)`
with `|V| = n` and every `0 < δ ≤ w_t ≤ 1`. When `n = 2` (`G = K_2`, `d = 1`), the graph has a
single edge `{0, 1}`, so every update averages both vertices to the same value, yielding
`Gap(t) = 0` identically for all `t ≥ 0` and `sup_{t ≥ 0} E[Gap(t)] = 0 < c_δ log 2` for every
`c_δ > 0` (`not_regular_expected_gap_lower_fin_two`). Adding `Fintype.card V ≠ 2` (equivalently
`n = 1` or `n ≥ 3`, so `d ≥ 2` whenever `n ≥ 3`) yields the sharp corrected theorem
`regular_expected_gap_lower`.
-/

public section

open MeasureTheory ProbabilityTheory SimpleGraph ElectricalNetwork
open scoped BigOperators Matrix Papers.arxiv_2607_00966

namespace Papers.arxiv_2607_00966

/-! ### 1. Cycle, Torus, and General Regular Graph Upper Bounds -/

section UpperBounds

/-- **Cycle expected gap upper bound** (`cor:cycle-upper`): there exists a universal constant
`C > 0` such that for every `n ≥ 3`, every deterministic arrival sequence `0 ≤ w s ≤ 1`, and
every `t : ℕ`, the dynamic averaging process on `SimpleGraph.cycleGraph n` satisfies
`E[Gap(t)] ≤ C * √n`. -/
theorem cycle_expected_gap_upper :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ} [NeZero n], 3 ≤ n →
        ∀ {w : ℕ → ℝ}, (∀ s, 0 ≤ w s ∧ w s ≤ 1) →
        ∀ t : ℕ,
          ∫ ω, gap (SimpleGraph.cycleGraph n) w t ω ∂processMeasure (SimpleGraph.cycleGraph n) ≤
            C * Real.sqrt (n : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := expected_gap_bound
  refine ⟨C₀ * (18 * Real.sqrt 2), mul_pos hC₀_pos (by positivity), fun {n} _ hn {w} hw t ↦ ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hconn : (SimpleGraph.cycleGraph n).Connected := by
    rw [hk]
    exact SimpleGraph.connected_cycleGraph_add_one
  have hreg : (SimpleGraph.cycleGraph n).IsRegularOfDegree 2 :=
    SimpleGraph.isRegularOfDegree_cycleGraph hn
  have hbase := (hC₀ hconn hreg hw t).1
  rw [Fintype.card_fin] at hbase
  have hγ₂ : ProbabilityTheory.gamma2 Set.univ (resistanceMetric (SimpleGraph.cycleGraph n) 2) ≤
      12 * Real.sqrt 2 * Real.sqrt (n : ℝ) := by
    have hfun : resistanceMetric (SimpleGraph.cycleGraph n) 2 =
        fun u v : Fin n ↦ Real.sqrt (2 * (SimpleGraph.cycleGraph n).effectiveResistance 1 u v) := by
      ext u v
      rw [resistanceMetric_def, Nat.cast_ofNat]
    rw [hfun]
    exact gamma2_sqrt_effectiveResistance_cycleGraph_le hn
  have hre : reParam (SimpleGraph.cycleGraph n) 2 ≤ 2 := by
    simpa using reParam_le_deg hconn hreg
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : Real.log (2 * (n : ℝ)) ≤ 2 * Real.sqrt 2 * Real.sqrt (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc Real.log (2 * (n : ℝ))
        ≤ 2 * Real.sqrt (2 * (n : ℝ)) := log_le_two_mul_sqrt h1
      _ = 2 * Real.sqrt 2 * Real.sqrt (n : ℝ) := by
          rw [Real.sqrt_mul zero_le_two]
          ring
  have hsum_le :
      ProbabilityTheory.gamma2 Set.univ (resistanceMetric (SimpleGraph.cycleGraph n) 2) +
        (reParam (SimpleGraph.cycleGraph n) 2 + 1) * Real.log (2 * (n : ℝ)) ≤
        18 * Real.sqrt 2 * Real.sqrt (n : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ)) :=
      Real.log_nonneg (by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith)
    nlinarith
  calc ∫ ω, gap (SimpleGraph.cycleGraph n) w t ω ∂processMeasure (SimpleGraph.cycleGraph n)
      ≤ C₀ * (ProbabilityTheory.gamma2 Set.univ (resistanceMetric (SimpleGraph.cycleGraph n) 2) +
          (reParam (SimpleGraph.cycleGraph n) 2 + 1) * Real.log (2 * (n : ℝ))) := hbase
    _ ≤ C₀ * (18 * Real.sqrt 2 * Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le hC₀_pos.le
    _ = C₀ * (18 * Real.sqrt 2) * Real.sqrt (n : ℝ) := by ring

/-- **2D discrete torus expected gap upper bound** (`cor:torus`): there exists a universal
constant `C > 0` such that for every `m ≥ 1`, every deterministic arrival sequence `0 ≤ w s ≤ 1`,
and every `t : ℕ`, the dynamic averaging process on `torusGraph m` (`n = m ^ 2` vertices) satisfies
`E[Gap(t)] ≤ C * log(m ^ 2)`. -/
theorem torus_expected_gap_upper :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m : ℕ} [NeZero m], 1 ≤ m →
        ∀ {w : ℕ → ℝ}, (∀ s, 0 ≤ w s ∧ w s ≤ 1) →
        ∀ t : ℕ,
          ∫ ω, gap (torusGraph m) w t ω ∂processMeasure (torusGraph m) ≤
            C * Real.log ((m : ℝ) ^ 2) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := expected_gap_bound
  obtain ⟨C_R, hCR_pos, hCR⟩ := torus_effectiveResistance_le
  refine ⟨C₀ * (Real.sqrt (8 * C_R) + 10), mul_pos hC₀_pos (by positivity),
    fun {m} _ hm {w} hw t ↦ ?_⟩
  rcases eq_or_lt_of_le hm with hm1 | hm2
  · have hsub : Subsingleton (Fin 2 → Fin m) := by
      rw [← hm1]
      infer_instance
    have hgap0 : ∀ ω : ℕ → (torusGraph m).edgeSet, gap (torusGraph m) w t ω = 0 := fun ω ↦ by
      rw [gap_def]
      have hsup : Finset.univ.sup' Finset.univ_nonempty (centeredLoadVec (torusGraph m) w t ω) =
          centeredLoadVec (torusGraph m) w t ω 0 := by
        refine le_antisymm ?_ (Finset.le_sup' _ (Finset.mem_univ 0))
        refine Finset.sup'_le _ _ fun i _ ↦ ?_
        rw [Subsingleton.elim i 0]
      have hinf : Finset.univ.inf' Finset.univ_nonempty (centeredLoadVec (torusGraph m) w t ω) =
          centeredLoadVec (torusGraph m) w t ω 0 := by
        refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0)) ?_
        refine Finset.le_inf' _ _ fun i _ ↦ ?_
        rw [Subsingleton.elim i 0]
      rw [hsup, hinf, sub_self]
    simp only [hgap0, integral_zero]
    rw [← hm1, Nat.cast_one, one_pow, Real.log_one, mul_zero]
  · have hm2' : 2 ≤ m := hm2
    have hconn : (torusGraph m).Connected := connected_torusGraph hm2'
    have hcard : (Fintype.card (Fin 2 → Fin m) : ℝ) = (m : ℝ) ^ 2 := by
      simp [Fintype.card_pi]
    have hlog_sq : Real.log ((m : ℝ) ^ 2) = 2 * Real.log (m : ℝ) := by
      rw [Real.log_pow, Nat.cast_ofNat]
    have hlog2 : Real.log 2 ≤ Real.log (m : ℝ) :=
      Real.log_le_log zero_lt_two (by exact_mod_cast hm2')
    have hlog_pos : 0 < Real.log ((m : ℝ) ^ 2) := by
      rw [hlog_sq]
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    have hlog2n : Real.log (2 * (Fintype.card (Fin 2 → Fin m) : ℝ)) ≤
        2 * Real.log ((m : ℝ) ^ 2) := by
      rw [hcard, Real.log_mul (by norm_num) (by positivity)]
      linarith
    have hrMax : rMax (torusGraph m) ≤ C_R * Real.log ((m : ℝ) ^ 2) := by
      rw [rMax_def]
      refine csSup_le ⟨(torusGraph m).effectiveResistance 1 0 0, 0, 0, rfl⟩ ?_
      rintro r ⟨s, t', rfl⟩
      exact hCR m hm2' s t'
    have hbound_of_reg : ∀ {d : ℕ}, (torusGraph m).IsRegularOfDegree d → (d : ℝ) ≤ 4 →
        ∫ ω, gap (torusGraph m) w t ω ∂processMeasure (torusGraph m) ≤
          C₀ * (Real.sqrt (8 * C_R) + 10) * Real.log ((m : ℝ) ^ 2) := fun {d} hreg hd4 ↦ by
      have hbase := (hC₀ hconn hreg hw t).2
      have hre : reParam (torusGraph m) d ≤ 4 := (reParam_le_deg hconn hreg).trans hd4
      have hlog2n_nn : 0 ≤ Real.log (2 * (Fintype.card (Fin 2 → Fin m) : ℝ)) :=
        Real.log_nonneg (by
          have : (1 : ℝ) ≤ (Fintype.card (Fin 2 → Fin m) : ℝ) := by
            exact_mod_cast Fintype.card_pos
          linarith)
      have hrad : (d : ℝ) * rMax (torusGraph m) *
          Real.log (2 * (Fintype.card (Fin 2 → Fin m) : ℝ)) ≤
          (Real.sqrt (8 * C_R) * Real.log ((m : ℝ) ^ 2)) ^ 2 := by
        calc (d : ℝ) * rMax (torusGraph m) *
              Real.log (2 * (Fintype.card (Fin 2 → Fin m) : ℝ))
            ≤ 4 * (C_R * Real.log ((m : ℝ) ^ 2)) * (2 * Real.log ((m : ℝ) ^ 2)) := by
              have h1 : (d : ℝ) * rMax (torusGraph m) ≤ 4 * (C_R * Real.log ((m : ℝ) ^ 2)) :=
                mul_le_mul hd4 hrMax (rMax_nonneg _) (by norm_num)
              exact mul_le_mul h1 hlog2n hlog2n_nn (by positivity)
          _ = (8 * C_R) * (Real.log ((m : ℝ) ^ 2)) ^ 2 := by ring
          _ = (Real.sqrt (8 * C_R) * Real.log ((m : ℝ) ^ 2)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hsqrt : Real.sqrt ((d : ℝ) * rMax (torusGraph m) *
          Real.log (2 * (Fintype.card (Fin 2 → Fin m) : ℝ))) ≤
          Real.sqrt (8 * C_R) * Real.log ((m : ℝ) ^ 2) :=
        (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (by positivity))
      have hlin : (reParam (torusGraph m) d + 1) *
          Real.log (2 * (Fintype.card (Fin 2 → Fin m) : ℝ)) ≤
          10 * Real.log ((m : ℝ) ^ 2) := by
        calc (reParam (torusGraph m) d + 1) *
              Real.log (2 * (Fintype.card (Fin 2 → Fin m) : ℝ))
            ≤ (4 + 1) * (2 * Real.log ((m : ℝ) ^ 2)) :=
              mul_le_mul (by linarith) hlog2n hlog2n_nn (by norm_num)
          _ = 10 * Real.log ((m : ℝ) ^ 2) := by ring
      calc ∫ ω, gap (torusGraph m) w t ω ∂processMeasure (torusGraph m)
          ≤ C₀ * (Real.sqrt ((d : ℝ) * rMax (torusGraph m) *
              Real.log (2 * (Fintype.card (Fin 2 → Fin m) : ℝ))) +
              (reParam (torusGraph m) d + 1) *
                Real.log (2 * (Fintype.card (Fin 2 → Fin m) : ℝ))) := hbase
        _ ≤ C₀ * (Real.sqrt (8 * C_R) * Real.log ((m : ℝ) ^ 2) +
              10 * Real.log ((m : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add hsqrt hlin) hC₀_pos.le
        _ = C₀ * (Real.sqrt (8 * C_R) + 10) * Real.log ((m : ℝ) ^ 2) := by ring
    rcases eq_or_lt_of_le hm2' with rfl | hm3
    · exact hbound_of_reg isRegularOfDegree_torusGraph_two (by norm_num)
    · exact hbound_of_reg (isRegularOfDegree_torusGraph hm3) (by norm_num)

/-- **Bounded-degree regular graph expected gap upper bound** (`thm:bounded-degree-regular`): for
every `d : ℕ`, there exists a constant `C_d > 0` depending only on `d` such that for every finite
connected `d`-regular graph `G`, every deterministic arrival sequence `0 ≤ w s ≤ 1`, and every
`t : ℕ`, `E[Gap(t)] ≤ C_d * √|V|`. -/
theorem regular_expected_gap_upper (d : ℕ) :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        {G : SimpleGraph V} [DecidableRel G.Adj],
        G.Connected → G.IsRegularOfDegree d →
        ∀ {w : ℕ → ℝ}, (∀ s, 0 ≤ w s ∧ w s ≤ 1) →
        ∀ t : ℕ,
          ∫ ω, gap G w t ω ∂processMeasure G ≤ C_d * Real.sqrt (Fintype.card V : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := expected_gap_bound
  refine ⟨C₀ * (12 * Real.sqrt (d : ℝ) + ((d : ℝ) + 1) * (2 * Real.sqrt 2)),
    mul_pos hC₀_pos (by positivity), fun {V} _ _ _ {G} _ hconn hreg {w} hw t ↦ ?_⟩
  have hbase := (hC₀ hconn hreg hw t).1
  have hγ₂ : ProbabilityTheory.gamma2 Set.univ (resistanceMetric G d) ≤
      12 * Real.sqrt (d : ℝ) * Real.sqrt (Fintype.card V : ℝ) := by
    have hfun : resistanceMetric G d =
        fun u v : V ↦ Real.sqrt (d : ℝ) * Real.sqrt (G.effectiveResistance 1 u v) := by
      ext u v
      rw [resistanceMetric_def, Real.sqrt_mul (Nat.cast_nonneg d)]
    rw [hfun, ProbabilityTheory.gamma2_const_mul _ _ (Real.sqrt_nonneg _)]
    have hcov := SimpleGraph.gamma2_sqrt_effectiveResistance_le hconn
    calc Real.sqrt (d : ℝ) *
          ProbabilityTheory.gamma2 Set.univ (fun u v : V ↦ Real.sqrt (G.effectiveResistance 1 u v))
        ≤ Real.sqrt (d : ℝ) * (12 * Real.sqrt (Fintype.card V : ℝ)) :=
          mul_le_mul_of_nonneg_left hcov (Real.sqrt_nonneg _)
      _ = 12 * Real.sqrt (d : ℝ) * Real.sqrt (Fintype.card V : ℝ) := by ring
  have hre : reParam G d ≤ (d : ℝ) := reParam_le_deg hconn hreg
  have hcard1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hlog : Real.log (2 * (Fintype.card V : ℝ)) ≤
      2 * Real.sqrt 2 * Real.sqrt (Fintype.card V : ℝ) := by
    calc Real.log (2 * (Fintype.card V : ℝ))
        ≤ 2 * Real.sqrt (2 * (Fintype.card V : ℝ)) := log_le_two_mul_sqrt (by linarith)
      _ = 2 * Real.sqrt 2 * Real.sqrt (Fintype.card V : ℝ) := by
          rw [Real.sqrt_mul zero_le_two]
          ring
  have hlog_nn : 0 ≤ Real.log (2 * (Fintype.card V : ℝ)) := Real.log_nonneg (by linarith)
  have hsum_le : ProbabilityTheory.gamma2 Set.univ (resistanceMetric G d) +
      (reParam G d + 1) * Real.log (2 * (Fintype.card V : ℝ)) ≤
      (12 * Real.sqrt (d : ℝ) + ((d : ℝ) + 1) * (2 * Real.sqrt 2)) *
        Real.sqrt (Fintype.card V : ℝ) := by
    nlinarith [Real.sqrt_nonneg (d : ℝ), Real.sqrt_nonneg (Fintype.card V : ℝ)]
  calc ∫ ω, gap G w t ω ∂processMeasure G
      ≤ C₀ * (ProbabilityTheory.gamma2 Set.univ (resistanceMetric G d) +
          (reParam G d + 1) * Real.log (2 * (Fintype.card V : ℝ))) := hbase
    _ ≤ C₀ * ((12 * Real.sqrt (d : ℝ) + ((d : ℝ) + 1) * (2 * Real.sqrt 2)) *
          Real.sqrt (Fintype.card V : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le hC₀_pos.le
    _ = C₀ * (12 * Real.sqrt (d : ℝ) + ((d : ℝ) + 1) * (2 * Real.sqrt 2)) *
          Real.sqrt (Fintype.card V : ℝ) := by ring

end UpperBounds

/-! ### 2. Universal Logarithmic Lower Bound and `K_2` Counterexample -/

section RegularLowerBound

private lemma card_edgeSet_eq_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    2 * Fintype.card G.edgeSet = d * Fintype.card V := by
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 : ∑ v : V, G.degree v = Fintype.card V * d := by simp [hreg.degree_eq]
  have h3 : G.edgeFinset.card = Fintype.card G.edgeSet := by
    rw [SimpleGraph.edgeFinset, Set.toFinset_card]
  linarith [Nat.mul_comm (Fintype.card V) d]

private lemma two_le_deg_of_connected_three_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree d) (hn : 3 ≤ Fintype.card V) : 2 ≤ d := by
  classical
  by_contra hd
  have hd01 : d = 0 ∨ d = 1 := by omega
  rcases hd01 with rfl | rfl
  · have hcard1 : Fintype.card V ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      intro u v
      obtain ⟨p⟩ := hconn.preconnected u v
      cases p with
      | nil => rfl
      | @cons _ z _ hadj _ =>
        have hmem : z ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u z).mpr hadj
        have hpos : 0 < G.degree u := Finset.card_pos.mpr ⟨z, hmem⟩
        have hdeg0 := hreg.degree_eq u
        omega
    omega
  · obtain ⟨v₀⟩ := hconn.nonempty
    have hdeg0 : (G.neighborFinset v₀).card = 1 := hreg.degree_eq v₀
    obtain ⟨v₁, hv₁⟩ := Finset.card_eq_one.mp hdeg0
    have hsub : ∀ u : V, u = v₀ ∨ u = v₁ := fun u ↦ by
      obtain ⟨p⟩ := hconn.preconnected v₀ u
      suffices h : ∀ {a b : V}, G.Walk a b → a = v₀ ∨ a = v₁ → b = v₀ ∨ b = v₁ from
        h p (Or.inl rfl)
      intro a b q ha
      induction q with
      | nil => exact ha
      | @cons x y z hadj _ ih =>
        apply ih
        rcases ha with hx0 | hx1
        · rw [hx0] at hadj
          have hy : y ∈ G.neighborFinset v₀ := (SimpleGraph.mem_neighborFinset G v₀ y).mpr hadj
          rw [hv₁, Finset.mem_singleton] at hy
          exact Or.inr hy
        · rw [hx1] at hadj
          have hv₀v₁ : G.Adj v₀ v₁ := by
            rw [← SimpleGraph.mem_neighborFinset, hv₁]
            exact Finset.mem_singleton_self v₁
          have hdeg1 : (G.neighborFinset v₁).card = 1 := hreg.degree_eq v₁
          have hv₀mem : v₀ ∈ G.neighborFinset v₁ :=
            (SimpleGraph.mem_neighborFinset G v₁ v₀).mpr hv₀v₁.symm
          have hsing1 : G.neighborFinset v₁ = {v₀} :=
            Finset.eq_singleton_iff_unique_mem.mpr ⟨hv₀mem, fun w hw ↦ by
              have hcard := Finset.card_le_one.mp (by omega : (G.neighborFinset v₁).card ≤ 1)
              exact hcard w hw v₀ hv₀mem⟩
          have hy : y ∈ G.neighborFinset v₁ := (SimpleGraph.mem_neighborFinset G v₁ y).mpr hadj
          rw [hsing1, Finset.mem_singleton] at hy
          exact Or.inl hy
    have hcard2 : Fintype.card V ≤ 2 := by
      have hsub_univ : (Finset.univ : Finset V) ⊆ {v₀, v₁} := fun u _ ↦ by
        simp [hsub u]
      calc Fintype.card V = (Finset.univ : Finset V).card := (Finset.card_univ).symm
        _ ≤ ({v₀, v₁} : Finset V).card := Finset.card_le_card hsub_univ
        _ ≤ 2 := Finset.card_insert_le _ _
    omega

private lemma card_edgeSet_filter_mem_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (v : V) :
    (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ e.1).card = d := by
  let f : G.neighborFinset v → {e : G.edgeSet // v ∈ e.1} := fun u ↦
    ⟨⟨s(v, u.1), (SimpleGraph.mem_neighborFinset G v u.1).mp u.2⟩, Sym2.mem_mk_left v u.1⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun u₁ u₂ h ↦ ?_, fun ⟨⟨e, he⟩, hv⟩ ↦ ?_⟩
    · have heq : s(v, u₁.1) = s(v, u₂.1) := congrArg (fun x ↦ x.1.1) h
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Subtype.ext h2
      · exfalso
        have hadj : G.Adj v u₂.1 := (SimpleGraph.mem_neighborFinset G v u₂.1).mp u₂.2
        rw [← h1] at hadj
        exact G.loopless.irrefl v hadj
    · induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · refine ⟨⟨b, (SimpleGraph.mem_neighborFinset G v b).mpr he⟩, ?_⟩
          ext; rfl
        · refine ⟨⟨a, (SimpleGraph.mem_neighborFinset G v a).mpr he.symm⟩, ?_⟩
          exact Subtype.ext (Subtype.ext Sym2.eq_swap)
  have hcard_sub : Fintype.card {e : G.edgeSet // v ∈ e.1} = (G.neighborFinset v).card :=
    (Fintype.card_of_bijective hf_bij).symm.trans (Fintype.card_coe (G.neighborFinset v))
  rw [← Fintype.card_subtype, hcard_sub]
  exact hreg.degree_eq v

private lemma sym2_eq_mk_of_mem_mem {V : Type*} {e : Sym2 V} {u v : V} (huv : u ≠ v)
    (hu : u ∈ e) (hv : v ∈ e) : e = s(u, v) := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with h | h
    · exact absurd h.symm huv
    · subst h; rfl
    · subst h; exact Sym2.eq_swap
    · exact absurd h.symm huv

private lemma uniformEdgeMeasure_real_not_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree d) (hn : 4 ≤ Fintype.card V)
    (Q : G.edgeSet → Prop) [DecidablePred Q] :
    (uniformEdgeMeasure G).real {e : G.edgeSet | ¬ Q e} =
      1 - 2 * ((Finset.univ.filter Q).card : ℝ) / ((d : ℝ) * (Fintype.card V : ℝ)) := by
  classical
  have hd2 : 2 ≤ d := two_le_deg_of_connected_three_le hconn hreg (by omega)
  have hE2 : 2 * Fintype.card G.edgeSet = d * Fintype.card V :=
    card_edgeSet_eq_of_isRegularOfDegree hreg
  have hdV_pos : 0 < d * Fintype.card V := Nat.mul_pos (by omega) (by omega)
  have hE_pos : 0 < Fintype.card G.edgeSet := by omega
  have hProb : IsProbabilityMeasure (uniformEdgeMeasure G) :=
    isProbabilityMeasure_uniformEdgeMeasure hconn (by omega)
  rw [MeasureTheory.measureReal_def, uniformEdgeMeasure_def,
    ProbabilityTheory.uniformOn_univ, Measure.count_apply_finite _ (Set.toFinite _)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  have hcomp : (Set.toFinite {e : G.edgeSet | ¬ Q e}).toFinset =
      Finset.univ.filter (fun e : G.edgeSet ↦ ¬ Q e) := by
    ext e; simp
  rw [hcomp]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G.edgeSet)) Q
  rw [Finset.card_univ] at hpart
  have hfilt : (Finset.univ.filter (fun e : G.edgeSet ↦ ¬ Q e)).card =
      Fintype.card G.edgeSet - (Finset.univ.filter Q).card := by omega
  have hle : (Finset.univ.filter Q).card ≤ Fintype.card G.edgeSet := by omega
  rw [hfilt, Nat.cast_sub hle]
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hE_eq : (Fintype.card G.edgeSet : ℝ) = (d : ℝ) * (Fintype.card V : ℝ) / 2 := by
    have hE2_real : 2 * (Fintype.card G.edgeSet : ℝ) = (d : ℝ) * (Fintype.card V : ℝ) := by
      exact_mod_cast hE2
    linarith
  rw [hE_eq]
  field_simp [hn_ne, hd_ne]

private lemma prob_not_mem_edgeSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree d) (hn : 4 ≤ Fintype.card V) (v : V) :
    (uniformEdgeMeasure G).real {e : G.edgeSet | v ∉ e.1} = 1 - 2 / (Fintype.card V : ℝ) := by
  classical
  have hd2 : 2 ≤ d := two_le_deg_of_connected_three_le hconn hreg (by omega)
  rw [uniformEdgeMeasure_real_not_eq hconn hreg hn (fun e : G.edgeSet ↦ v ∈ e.1),
    card_edgeSet_filter_mem_eq hreg v]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hd_ne, hn_ne]

private lemma prob_not_mem_two_edgeSet_le_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree d) (hn : 4 ≤ Fintype.card V) {u v : V} (huv : u ≠ v) :
    (uniformEdgeMeasure G).real {e : G.edgeSet | u ∉ e.1 ∧ v ∉ e.1} ≤
      1 - 4 / (Fintype.card V : ℝ) + 2 / ((d : ℝ) * (Fintype.card V : ℝ)) := by
  classical
  have hd2 : 2 ≤ d := two_le_deg_of_connected_three_le hconn hreg (by omega)
  have hset : {e : G.edgeSet | u ∉ e.1 ∧ v ∉ e.1} =
      {e : G.edgeSet | ¬ (u ∈ e.1 ∨ v ∈ e.1)} := by
    ext e; simp [not_or]
  rw [hset, uniformEdgeMeasure_real_not_eq hconn hreg hn (fun e : G.edgeSet ↦ u ∈ e.1 ∨ v ∈ e.1)]
  let Su := Finset.univ.filter (fun e : G.edgeSet ↦ u ∈ e.1)
  let Sv := Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ e.1)
  have hunion_eq : Finset.univ.filter (fun e : G.edgeSet ↦ u ∈ e.1 ∨ v ∈ e.1) = Su ∪ Sv := by
    ext e; simp [Su, Sv]
  have hinter_le : (Su ∩ Sv).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    simp only [Su, Sv, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    exact Subtype.ext ((sym2_eq_mk_of_mem_mem huv he₁.1 he₁.2).trans
      (sym2_eq_mk_of_mem_mem huv he₂.1 he₂.2).symm)
  have hunion_ge :
      2 * d - 1 ≤ (Finset.univ.filter (fun e : G.edgeSet ↦ u ∈ e.1 ∨ v ∈ e.1)).card := by
    have hcard := Finset.card_union_add_card_inter Su Sv
    have hSu : Su.card = d := card_edgeSet_filter_mem_eq hreg u
    have hSv : Sv.card = d := card_edgeSet_filter_mem_eq hreg v
    rw [hunion_eq]
    omega
  have hcast : 2 * (d : ℝ) - 1 ≤
      ((Finset.univ.filter (fun e : G.edgeSet ↦ u ∈ e.1 ∨ v ∈ e.1)).card : ℝ) := by
    have h1 := (Nat.cast_le (α := ℝ)).mpr hunion_ge
    rw [Nat.cast_sub (by omega)] at h1
    push_cast at h1
    exact h1
  have hn_pos_real : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  calc 1 - 2 * ((Finset.univ.filter (fun e : G.edgeSet ↦ u ∈ e.1 ∨ v ∈ e.1)).card : ℝ) /
          ((d : ℝ) * (Fintype.card V : ℝ))
      ≤ 1 - 2 * (2 * (d : ℝ) - 1) / ((d : ℝ) * (Fintype.card V : ℝ)) := by
        refine sub_le_sub_left ?_ 1
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = 1 - 4 / (Fintype.card V : ℝ) + 2 / ((d : ℝ) * (Fintype.card V : ℝ)) := by
        field_simp [hn_pos_real.ne', hd_pos_real.ne']
        ring

private lemma prob_not_mem_two_edgeSet_of_not_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree d) (hn : 4 ≤ Fintype.card V) {u v : V} (huv : u ≠ v)
    (hnadj : ¬ G.Adj u v) :
    (uniformEdgeMeasure G).real {e : G.edgeSet | u ∉ e.1 ∧ v ∉ e.1} =
      1 - 4 / (Fintype.card V : ℝ) := by
  classical
  have hd2 : 2 ≤ d := two_le_deg_of_connected_three_le hconn hreg (by omega)
  have hset : {e : G.edgeSet | u ∉ e.1 ∧ v ∉ e.1} =
      {e : G.edgeSet | ¬ (u ∈ e.1 ∨ v ∈ e.1)} := by
    ext e; simp [not_or]
  rw [hset, uniformEdgeMeasure_real_not_eq hconn hreg hn (fun e : G.edgeSet ↦ u ∈ e.1 ∨ v ∈ e.1)]
  let Su := Finset.univ.filter (fun e : G.edgeSet ↦ u ∈ e.1)
  let Sv := Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ e.1)
  have hunion_eq : Finset.univ.filter (fun e : G.edgeSet ↦ u ∈ e.1 ∨ v ∈ e.1) = Su ∪ Sv := by
    ext e; simp [Su, Sv]
  have hinter_disj : Disjoint Su Sv := by
    rw [Finset.disjoint_left]
    intro e heu hev
    simp only [Su, Sv, Finset.mem_filter, Finset.mem_univ, true_and] at heu hev
    have heq := sym2_eq_mk_of_mem_mem huv heu hev
    have hadj : G.Adj u v := by
      have hmem := e.2
      rw [heq] at hmem
      exact G.mem_edgeSet.mp hmem
    exact hnadj hadj
  have hunion_eq_2d : (Finset.univ.filter (fun e : G.edgeSet ↦ u ∈ e.1 ∨ v ∈ e.1)).card =
      2 * d := by
    rw [hunion_eq, Finset.card_union_of_disjoint hinter_disj,
      card_edgeSet_filter_mem_eq hreg u, card_edgeSet_filter_mem_eq hreg v]
    ring
  rw [hunion_eq_2d]
  push_cast
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hd_ne, hn_ne]
  ring

private lemma integral_prod_edge_indicator {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V)
    (P : G.edgeSet → Prop) [DecidablePred P] (t : ℕ) :
    ∫ ω : ℕ → G.edgeSet, (∏ s ∈ Finset.range t, if P (ω s) then (1 : ℝ) else 0)
        ∂processMeasure G =
      ((uniformEdgeMeasure G).real {e : G.edgeSet | P e}) ^ t := by
  have hProbEdge : IsProbabilityMeasure (uniformEdgeMeasure G) :=
    isProbabilityMeasure_uniformEdgeMeasure hconn h2
  have hProbProc : IsProbabilityMeasure (processMeasure G) :=
    isProbabilityMeasure_processMeasure hconn h2
  have hne : Nonempty G.edgeSet := by
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    obtain ⟨w⟩ := hconn.preconnected u v
    cases w with
    | nil => exact absurd rfl huv
    | @cons _ z _ hadj _ => exact ⟨⟨s(u, z), hadj⟩⟩
  let g : G.edgeSet → ℝ := fun e ↦ if P e then 1 else 0
  have hg_int : ∫ e : G.edgeSet, g e ∂uniformEdgeMeasure G =
      (uniformEdgeMeasure G).real {e : G.edgeSet | P e} := by
    have hset : ({e : G.edgeSet | P e} : Set G.edgeSet).indicator (fun _ ↦ (1 : ℝ)) = g := by
      ext e; simp [g, Set.indicator_apply]
    rw [← hset, MeasureTheory.integral_indicator (Set.toFinite {e : G.edgeSet | P e}).measurableSet]
    simp [MeasureTheory.measureReal_def]
  rw [← hg_int]
  induction t with
  | zero =>
    simp
  | succ t ih =>
    let eIdx : Fin t → ℕ := Fin.val
    let gIdx : Unit → ℕ := fun _ ↦ t
    have hgInj : Function.Injective gIdx := fun a b _ ↦ Subsingleton.elim a b
    have hdisj : Disjoint (Set.range eIdx) (Set.range gIdx) := by
      rw [Set.disjoint_left]
      rintro k ⟨s, rfl⟩ ⟨_, h⟩
      exact (Nat.ne_of_lt s.isLt) h.symm
    let Φ : (Fin t → G.edgeSet) × (Unit → G.edgeSet) → ℝ := fun p ↦
      (∏ s : Fin t, g (p.1 s)) * g (p.2 ())
    let π : (ℕ → G.edgeSet) → (Fin t → G.edgeSet) × (Unit → G.edgeSet) :=
      fun ω ↦ (fun s ↦ ω (eIdx s), fun b ↦ ω (gIdx b))
    have hπ_meas : Measurable π :=
      (Measurable.of_eval fun s ↦ measurable_pi_apply _).prodMk
        (Measurable.of_eval fun b ↦ measurable_pi_apply _)
    have hΦ_meas : Measurable Φ := measurable_of_finite Φ
    have hlaw : (processMeasure G).map π =
        ((processMeasure G).map (fun ω s ↦ ω (eIdx s))).prod
          (Measure.infinitePi (fun _ : Unit ↦ uniformEdgeMeasure G)) := by
      simpa only [processMeasure_def, π] using
        TauCeti.Probability.infinitePi_map_pair_comp
          (fun _ : ℕ ↦ uniformEdgeMeasure G) hgInj hdisj
    have hIntProd : Integrable Φ
        (((processMeasure G).map (fun ω s ↦ ω (eIdx s))).prod
          (Measure.infinitePi (fun _ : Unit ↦ uniformEdgeMeasure G))) := by
      rw [← hlaw]
      have hmapProb : IsProbabilityMeasure ((processMeasure G).map π) :=
        ⟨by rw [Measure.map_apply hπ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      let instFinProd : Fintype ((Fin t → G.edgeSet) × (Unit → G.edgeSet)) :=
        Fintype.ofFinite ((Fin t → G.edgeSet) × (Unit → G.edgeSet))
      let C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p ↦ ‖Φ p‖)
      exact Integrable.of_bound hΦ_meas.aestronglyMeasurable C
        (ae_of_all _ fun p ↦ Finset.le_sup' (fun q ↦ ‖Φ q‖) (Finset.mem_univ p))
    have hprod_eq : ∀ ω : ℕ → G.edgeSet,
        (∏ s ∈ Finset.range (t + 1), g (ω s)) = Φ (π ω) := fun ω ↦ by
      rw [Finset.prod_range_succ, ← Fin.prod_univ_eq_prod_range]
    calc ∫ ω, (∏ s ∈ Finset.range (t + 1), g (ω s)) ∂processMeasure G
        = ∫ ω, Φ (π ω) ∂processMeasure G := by simp_rw [hprod_eq]
      _ = ∫ p, Φ p ∂((processMeasure G).map π) :=
          (integral_map hπ_meas.aemeasurable hΦ_meas.aestronglyMeasurable).symm
      _ = ∫ ξ : Unit → G.edgeSet, ∫ η : Fin t → G.edgeSet, Φ (η, ξ)
            ∂((processMeasure G).map (fun ω s ↦ ω (eIdx s)))
            ∂Measure.infinitePi (fun _ : Unit ↦ uniformEdgeMeasure G) := by
          rw [hlaw, integral_prod_symm _ hIntProd]
      _ = ∫ ξ : Unit → G.edgeSet,
            (∫ ω, (∏ s ∈ Finset.range t, g (ω s)) ∂processMeasure G) * g (ξ ())
            ∂Measure.infinitePi (fun _ : Unit ↦ uniformEdgeMeasure G) := by
          refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
          have hmeasη : Measurable (fun η : Fin t → G.edgeSet ↦ Φ (η, ξ)) :=
            measurable_of_finite _
          have hmeas_proj : Measurable (fun ω : ℕ → G.edgeSet ↦ fun s : Fin t ↦ ω (eIdx s)) :=
            Measurable.of_eval fun s ↦ measurable_pi_apply _
          dsimp only
          rw [integral_map hmeas_proj.aemeasurable hmeasη.aestronglyMeasurable]
          simp only [Φ, integral_mul_const, eIdx]
          congr 1
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          exact Fin.prod_univ_eq_prod_range (fun k ↦ g (ω k)) t
      _ = (∫ ω, (∏ s ∈ Finset.range t, g (ω s)) ∂processMeasure G) *
            ∫ ξ : Unit → G.edgeSet, g (ξ ())
              ∂Measure.infinitePi (fun _ : Unit ↦ uniformEdgeMeasure G) :=
          integral_const_mul _ _
      _ = (∫ e, g e ∂uniformEdgeMeasure G) ^ t * ∫ e, g e ∂uniformEdgeMeasure G := by
          rw [ih]
          congr 1
          have hmeasEval : Measurable (fun ξ : Unit → G.edgeSet ↦ ξ ()) := measurable_pi_apply ()
          rw [← integral_map hmeasEval.aemeasurable (measurable_of_finite g).aestronglyMeasurable,
            Measure.infinitePi_map_eval]
      _ = (∫ e, g e ∂uniformEdgeMeasure G) ^ (t + 1) := by ring

private lemma loadVec_eq_zero_of_not_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ) (ω : ℕ → G.edgeSet) (v : V)
    (hv : ∀ s < t, v ∉ (ω s).1) :
    loadVec G w t ω v = 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [loadVec_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hvt : v ∉ (ω t).1 := hv t (Nat.lt_succ_self t)
    have hih : loadVec G w t ω v = 0 := ih fun s hs ↦ hv s (Nat.lt_succ_of_lt hs)
    have havg : (averagingMatrix (ω t).1 *ᵥ loadVec G w t ω) v = 0 := by
      generalize (ω t).1 = e at hvt ⊢
      induction e using Sym2.ind with
      | _ a b =>
        have hva : v ≠ a := fun h ↦ hvt (h ▸ Sym2.mem_mk_left a b)
        have hvb : v ≠ b := fun h ↦ hvt (h ▸ Sym2.mem_mk_right a b)
        rw [averagingMatrix_mulVec_apply_of_ne hva hvb, hih]
    have hmid : edgeMidVec (ω t).1 v = 0 := by
      generalize (ω t).1 = e at hvt ⊢
      induction e using Sym2.ind with
      | _ a b =>
        have hva : v ≠ a := fun h ↦ hvt (h ▸ Sym2.mem_mk_left a b)
        have hvb : v ≠ b := fun h ↦ hvt (h ▸ Sym2.mem_mk_right a b)
        simp [edgeMidVec_mk_apply, hva, hvb]
    rw [havg, hmid, mul_zero, add_zero]

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1x_pos : 0 < 1 - x := by linarith
  have hinv_le : (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
    have h1 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
      rw [inv_le_iff_one_le_mul₀ h1x_pos]
      nlinarith
    exact h1.trans (by linarith [Real.add_one_le_exp (2 * x)])
  have h2 := inv_anti₀ (inv_pos.mpr h1x_pos) hinv_le
  rw [inv_inv, ← Real.exp_neg] at h2
  convert h2 using 2
  ring

/-- **Universal logarithmic lower bound on regular graphs (`|V| ≠ 2`)** (`thm:main-lower`,
sharp repair excluding `K_2`): for every `δ > 0`, there exists `c_δ > 0` such that for every
finite connected `d`-regular graph `G` with `Fintype.card V ≠ 2` and every deterministic arrival
sequence `δ ≤ w s ≤ 1`,
`⨆ t : ℕ, E[Gap(t)] ≥ c_δ * log |V|`. -/
theorem regular_expected_gap_lower {δ : ℝ} (hδ : 0 < δ) :
    ∃ c_δ : ℝ, 0 < c_δ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ},
        G.Connected → G.IsRegularOfDegree d → Fintype.card V ≠ 2 →
        ∀ {w : ℕ → ℝ}, (∀ s, δ ≤ w s ∧ w s ≤ 1) →
        c_δ * Real.log (Fintype.card V : ℝ) ≤
          ⨆ t : ℕ, ∫ ω, gap G w t ω ∂processMeasure G := by
  refine ⟨δ / 128, by positivity, fun {V} _ _ _ {G} _ {d} hconn hreg hn2 {w} hw ↦ ?_⟩
  have hw01 : ∀ s, 0 ≤ w s ∧ w s ≤ 1 := fun s ↦ ⟨by linarith [(hw s).1], (hw s).2⟩
  have hbdd := bddAbove_expected_gap hconn hreg hw01
  have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  rcases eq_or_lt_of_le hn_pos with hn1 | hn_gt1
  · rw [← hn1, Nat.cast_one, Real.log_one, mul_zero]
    have h0 : ∫ ω, gap G w 0 ω ∂processMeasure G = 0 := by simp [gap_zero]
    exact h0.symm.trans_le (le_ciSup hbdd 0)
  · have hn3 : 3 ≤ Fintype.card V := by omega
    have hProb : IsProbabilityMeasure (processMeasure G) :=
      isProbabilityMeasure_processMeasure hconn (by omega)
    rcases le_or_gt (Fintype.card V) 7 with hn_le7 | hn8
    · have hgap1 : ∀ ω : ℕ → G.edgeSet, δ / 2 ≤ gap G w 1 ω := fun ω ↦ by
        have hle_gap_fn : ∀ u v : V, (ω 0).1 = s(u, v) → G.Adj u v → δ / 2 ≤ gap G w 1 ω := by
          intro u v he_eq hadj'
          have huv : u ≠ v := G.ne_of_adj hadj'
          have hfin3 : ((Finset.univ.erase u).erase v).Nonempty := by
            rw [← Finset.card_pos,
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
              Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
            omega
          obtain ⟨z, hz⟩ := hfin3
          have hzv : z ≠ v := (Finset.mem_erase.mp hz).1
          have hzu : z ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
          have hu1 : loadVec G w 1 ω u = w 0 / 2 := by
            rw [loadVec_succ, loadVec_zero, Matrix.mulVec_zero, zero_add, Pi.smul_apply,
              smul_eq_mul, he_eq, edgeMidVec_mk_apply]
            simp [huv]
            ring
          have hz1 : loadVec G w 1 ω z = 0 := by
            rw [loadVec_succ, loadVec_zero, Matrix.mulVec_zero, zero_add, Pi.smul_apply,
              smul_eq_mul, he_eq, edgeMidVec_mk_apply]
            simp [hzu, hzv]
          have hle_gap := abs_sub_le_gap G w 1 ω u z
          have hdiff : centeredLoadVec G w 1 ω u - centeredLoadVec G w 1 ω z =
              loadVec G w 1 ω u - loadVec G w 1 ω z := by
            simp [centeredLoadVec_apply]
          rw [hdiff, hu1, hz1, sub_zero, abs_of_nonneg (by linarith [(hw 0).1])] at hle_gap
          linarith [(hw 0).1]
        have hrec : ∀ e : Sym2 V, (ω 0).1 = e → e ∈ G.edgeSet → δ / 2 ≤ gap G w 1 ω := by
          intro e he0 hadj0
          induction e using Sym2.ind with
          | _ u v => exact hle_gap_fn u v he0 (G.mem_edgeSet.mp hadj0)
        exact hrec (ω 0).1 rfl (ω 0).2
      have hint1 : δ / 2 ≤ ∫ ω, gap G w 1 ω ∂processMeasure G := by
        have hconst : ∫ _ : ℕ → G.edgeSet, (δ / 2 : ℝ) ∂processMeasure G = δ / 2 := by
          simp
        rw [← hconst]
        exact MeasureTheory.integral_mono (integrable_const _)
          (integrable_gap hconn (by omega) w 1) hgap1
      have hlog7 : Real.log (Fintype.card V : ℝ) ≤ 7 := by
        have hcard_le : (Fintype.card V : ℝ) ≤ 7 := by exact_mod_cast hn_le7
        have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn_pos
        linarith [Real.log_le_sub_one_of_pos hcard_pos]
      calc (δ / 128) * Real.log (Fintype.card V : ℝ)
          ≤ (δ / 128) * 7 := mul_le_mul_of_nonneg_left hlog7 (by positivity)
        _ ≤ δ / 2 := by linarith
        _ ≤ ∫ ω, gap G w 1 ω ∂processMeasure G := hint1
        _ ≤ ⨆ t : ℕ, ∫ ω, gap G w t ω ∂processMeasure G := le_ciSup hbdd 1
    · let n : ℕ := Fintype.card V
      have hn8' : 8 ≤ n := hn8
      have hn_real : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8'
      have hd2 : 2 ≤ d := two_le_deg_of_connected_three_le hconn hreg (by omega)
      have hd_le_n : d ≤ n := by
        obtain ⟨v₀⟩ := hconn.nonempty
        calc d = G.degree v₀ := (hreg.degree_eq v₀).symm
          _ = (G.neighborFinset v₀).card := rfl
          _ ≤ Fintype.card V := Finset.card_le_univ _
      have hd_pos_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hlogn_gt2 : 2 < Real.log (n : ℝ) := by
        have hlog8 : Real.log 8 ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by norm_num) hn_real
        have hlog8_eq : Real.log 8 = 3 * Real.log 2 := by
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, Nat.cast_ofNat]
        linarith [Real.log_two_gt_d9]
      let q : ℝ := (1 / 8 : ℝ) * (n : ℝ) * Real.log (n : ℝ)
      have hq_eq : q = (1 / 8 : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) := by ring
      have hmul_ge16 : 16 ≤ (n : ℝ) * Real.log (n : ℝ) := by nlinarith
      have hq_ge2 : 2 ≤ q := by linarith
      let tn : ℕ := Nat.floor q
      have htn_upper : (tn : ℝ) ≤ q := Nat.floor_le (by positivity)
      have htn_lower : q / 2 ≤ (tn : ℝ) := by
        have h1 : q - 1 ≤ (tn : ℝ) := (Nat.sub_one_lt_floor _).le
        linarith
      have htn_pos : 1 ≤ tn := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (tn : ℝ))
      let ind : V → (ℕ → G.edgeSet) → ℝ := fun v ω ↦
        ∏ s ∈ Finset.range tn, if v ∉ (ω s).1 then (1 : ℝ) else 0
      let N : (ℕ → G.edgeSet) → ℝ := fun ω ↦ ∑ v : V, ind v ω
      have hind_eq : ∀ v ω, ind v ω = if ∀ s < tn, v ∉ (ω s).1 then (1 : ℝ) else 0 :=
        fun v ω ↦ by
          dsimp only [ind]
          split_ifs with hall
          · refine Finset.prod_eq_one fun s hs ↦ ?_
            simp [hall s (Finset.mem_range.mp hs)]
          · push Not at hall
            obtain ⟨s, hs, hmem⟩ := hall
            exact Finset.prod_eq_zero (Finset.mem_range.mpr hs) (by simp [hmem])
      have hind_meas : ∀ v, Measurable (ind v) := fun v ↦
        Finset.measurable_prod _ fun s _ ↦
          Measurable.ite
            (by
              change MeasurableSet
                ((fun ω : ℕ → G.edgeSet ↦ ω s) ⁻¹' {e : G.edgeSet | v ∉ e.1})
              exact (measurable_pi_apply s) (Set.toFinite {e : G.edgeSet | v ∉ e.1}).measurableSet)
            measurable_const measurable_const
      have hN_meas : Measurable N := Finset.measurable_sum _ fun v _ ↦ hind_meas v
      have hN_nn : ∀ ω, 0 ≤ N ω := fun ω ↦
        Finset.sum_nonneg fun v _ ↦ Finset.prod_nonneg fun s _ ↦ by split_ifs <;> norm_num
      have hN_le : ∀ ω, N ω ≤ (n : ℝ) := fun ω ↦ by
        calc N ω = ∑ v : V, ind v ω := rfl
          _ ≤ ∑ _v : V, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ by
              rw [hind_eq]; split_ifs <;> norm_num
          _ = (n : ℝ) := by simp [n]
      have hN_int : Integrable N (processMeasure G) :=
        Integrable.of_bound hN_meas.aestronglyMeasurable (n : ℝ)
          (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hN_nn ω)]; exact hN_le ω)
      have hN2_int : Integrable (fun ω ↦ (N ω) ^ 2) (processMeasure G) :=
        Integrable.of_bound (hN_meas.pow_const 2).aestronglyMeasurable ((n : ℝ) ^ 2)
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (hN_nn ω) (hN_le ω) 2)
      have hN_gap : ∀ ω, N ω = 0 ∨ 1 ≤ N ω := fun ω ↦ by
        have hcard_eq :
            N ω = ((Finset.univ.filter (fun v : V ↦ ∀ s < tn, v ∉ (ω s).1)).card : ℝ) := by
          simp [N, hind_eq]
        rw [hcard_eq]
        rcases Nat.eq_zero_or_pos (Finset.univ.filter (fun v : V ↦ ∀ s < tn, v ∉ (ω s).1)).card with
          h0 | hpos
        · exact Or.inl (by simp [h0])
        · exact Or.inr (by exact_mod_cast hpos)
      let p : ℝ := 1 - 2 / (n : ℝ)
      have hp_ge : 3 / 4 ≤ p := by
        dsimp only [p]
        have : 2 / (n : ℝ) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      have hp_nn : 0 ≤ p := by linarith
      have hp2_ge : 1 / 2 ≤ p ^ 2 := by nlinarith
      have hM1 : ∫ ω, N ω ∂processMeasure G = (n : ℝ) * p ^ tn := by
        rw [integral_finsetSum _ fun v _ ↦
          Integrable.of_bound (hind_meas v).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
            rw [hind_eq]; split_ifs <;> simp)]
        have heach : ∀ v : V, ∫ ω, ind v ω ∂processMeasure G = p ^ tn := fun v ↦ by
          dsimp only [ind]
          rw [integral_prod_edge_indicator hconn (by omega) (fun e : G.edgeSet ↦ v ∉ e.1) tn,
            prob_not_mem_edgeSet hconn hreg (by omega)]
        simp_rw [heach, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
      have hM1_ge1 : 1 ≤ (n : ℝ) * p ^ tn := by
        have hp_exp : Real.exp (-4 / (n : ℝ)) ≤ p := by
          have h := exp_neg_two_mul_le_one_sub (x := 2 / (n : ℝ)) (by positivity)
            (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
          convert h using 2
          ring
        have hpow : Real.exp (-4 * (tn : ℝ) / (n : ℝ)) ≤ p ^ tn := by
          calc Real.exp (-4 * (tn : ℝ) / (n : ℝ))
              = (Real.exp (-4 / (n : ℝ))) ^ tn := by
                rw [← Real.exp_nat_mul]
                congr 1; ring
            _ ≤ p ^ tn := pow_le_pow_left₀ (Real.exp_pos _).le hp_exp tn
        have hexp_ge : (n : ℝ)⁻¹ ≤ Real.exp (-4 * (tn : ℝ) / (n : ℝ)) := by
          have hlog_le : -Real.log (n : ℝ) ≤ -4 * (tn : ℝ) / (n : ℝ) := by
            have h4q : 4 * (tn : ℝ) ≤ 4 * q := by linarith
            have h4q_eq : 4 * q = (1 / 2 : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) := by
              rw [hq_eq]; ring
            have hle : 4 * (tn : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by linarith
            rw [le_div_iff₀ (by positivity)]
            linarith
          calc (n : ℝ)⁻¹ = Real.exp (-Real.log (n : ℝ)) := by
                rw [Real.exp_neg, Real.exp_log (by positivity)]
            _ ≤ Real.exp (-4 * (tn : ℝ) / (n : ℝ)) := Real.exp_le_exp.mpr hlog_le
        calc (1 : ℝ) = (n : ℝ) * (n : ℝ)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
          _ ≤ (n : ℝ) * Real.exp (-4 * (tn : ℝ) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (α := ℝ) hexp_ge (Nat.cast_nonneg n)
          _ ≤ (n : ℝ) * p ^ tn := mul_le_mul_of_nonneg_left (α := ℝ) hpow (Nat.cast_nonneg n)
      have hM2 : ∫ ω, (N ω) ^ 2 ∂processMeasure G ≤ 5 * ((n : ℝ) * p ^ tn) ^ 2 := by
        have hsq_expand : ∀ ω, (N ω) ^ 2 =
            N ω + ∑ u : V, ∑ v ∈ Finset.univ.erase u, ind u ω * ind v ω := fun ω ↦ by
          dsimp only [N]
          rw [sq, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          have hdiag : ∀ u : V, ∑ v : V, ind u ω * ind v ω =
              ind u ω + ∑ v ∈ Finset.univ.erase u, ind u ω * ind v ω := fun u ↦ by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
            congr 1
            rw [hind_eq]; split_ifs <;> simp
          simp_rw [hdiag, Finset.sum_add_distrib]
        have hind_prod_int : ∀ u v : V, Integrable (fun ω ↦ ind u ω * ind v ω) (processMeasure G) :=
          fun u v ↦ Integrable.of_bound ((hind_meas u).mul (hind_meas v)).aestronglyMeasurable 1
            (ae_of_all _ fun ω ↦ by
              rw [hind_eq, hind_eq]
              split_ifs <;> simp)
        have hind_pair_eq : ∀ u v : V,
            ∫ ω, ind u ω * ind v ω ∂processMeasure G =
              ((uniformEdgeMeasure G).real {e : G.edgeSet | u ∉ e.1 ∧ v ∉ e.1}) ^ tn :=
          fun u v ↦ by
            have hprod_eq : ∀ ω, ind u ω * ind v ω =
                ∏ s ∈ Finset.range tn,
                  if (u ∉ (ω s).1 ∧ v ∉ (ω s).1) then (1 : ℝ) else 0 := fun ω ↦ by
              dsimp only [ind]
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun s _ ↦ ?_
              by_cases hu : u ∉ (ω s).1 <;> by_cases hv' : v ∉ (ω s).1 <;> simp [hu, hv']
            simp_rw [hprod_eq]
            exact integral_prod_edge_indicator hconn (by omega)
              (fun e : G.edgeSet ↦ u ∉ e.1 ∧ v ∉ e.1) tn
        have hnonadj_bd : ∀ u : V, ∀ v ∈ (Finset.univ.erase u).filter (fun v ↦ ¬ G.Adj u v),
            ∫ ω, ind u ω * ind v ω ∂processMeasure G ≤ (p ^ 2) ^ tn := fun u v hv ↦ by
          have hv' := Finset.mem_filter.mp hv
          have huv : u ≠ v := (Finset.mem_erase.mp hv'.1).1.symm
          have hprob_eq :=
            prob_not_mem_two_edgeSet_of_not_adj hconn hreg (by omega) huv hv'.2
          rw [hind_pair_eq u v, hprob_eq]
          change (1 - 4 / (n : ℝ)) ^ tn ≤ (p ^ 2) ^ tn
          have h4n_le : 4 / (n : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith
          have hp2_ge_nonadj : 1 - 4 / (n : ℝ) ≤ p ^ 2 := by
            dsimp only [p]
            have hdiff : p ^ 2 - (1 - 4 / (n : ℝ)) = 4 / (n : ℝ) ^ 2 := by
              dsimp only [p]; field_simp [show (n : ℝ) ≠ 0 by positivity]; ring
            have hnn : 0 ≤ 4 / (n : ℝ) ^ 2 := by positivity
            linarith
          exact pow_le_pow_left₀ (by linarith) hp2_ge_nonadj tn
        have hadj_single_bd : ∀ u v : V, u ≠ v →
            ∫ ω, ind u ω * ind v ω ∂processMeasure G ≤
              (p ^ 2) ^ tn * Real.exp (4 * (tn : ℝ) / ((d : ℝ) * (n : ℝ))) := fun u v huv ↦ by
          rw [hind_pair_eq u v]
          have hprob_bd := prob_not_mem_two_edgeSet_le_adj hconn hreg (by omega) huv
          have hstep : 1 - 4 / (n : ℝ) + 2 / ((d : ℝ) * (n : ℝ)) ≤
              p ^ 2 * Real.exp (4 / ((d : ℝ) * (n : ℝ))) := by
            have hp2_ge14 : 1 - 4 / (n : ℝ) ≤ p ^ 2 := by
              dsimp only [p]
              have hdiff : p ^ 2 - (1 - 4 / (n : ℝ)) = 4 / (n : ℝ) ^ 2 := by
                dsimp only [p]; field_simp [show (n : ℝ) ≠ 0 by positivity]; ring
              have hnn : 0 ≤ 4 / (n : ℝ) ^ 2 := by positivity
              linarith
            have h1 : 1 - 4 / (n : ℝ) + 2 / ((d : ℝ) * (n : ℝ)) ≤
                p ^ 2 + p ^ 2 * (4 / ((d : ℝ) * (n : ℝ))) := by
              have h2dn : 2 / ((d : ℝ) * (n : ℝ)) ≤ p ^ 2 * (4 / ((d : ℝ) * (n : ℝ))) := by
                have h4nn : 0 ≤ 4 / ((d : ℝ) * (n : ℝ)) := by positivity
                calc 2 / ((d : ℝ) * (n : ℝ))
                    = (1 / 2 : ℝ) * (4 / ((d : ℝ) * (n : ℝ))) := by ring
                  _ ≤ p ^ 2 * (4 / ((d : ℝ) * (n : ℝ))) :=
                      mul_le_mul_of_nonneg_right hp2_ge h4nn
              linarith
            have h2 : p ^ 2 + p ^ 2 * (4 / ((d : ℝ) * (n : ℝ))) =
                p ^ 2 * (1 + 4 / ((d : ℝ) * (n : ℝ))) := by ring
            have h3 : p ^ 2 * (1 + 4 / ((d : ℝ) * (n : ℝ))) ≤
                p ^ 2 * Real.exp (4 / ((d : ℝ) * (n : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (by linarith [Real.add_one_le_exp (4 / ((d : ℝ) * (n : ℝ)))]) (sq_nonneg p)
            exact h1.trans (h2.trans_le h3)
          calc ((uniformEdgeMeasure G).real {e : G.edgeSet | u ∉ e.1 ∧ v ∉ e.1}) ^ tn
              ≤ (p ^ 2 * Real.exp (4 / ((d : ℝ) * (n : ℝ)))) ^ tn :=
                pow_le_pow_left₀ MeasureTheory.measureReal_nonneg (hprob_bd.trans hstep) tn
            _ = (p ^ 2) ^ tn * (Real.exp (4 / ((d : ℝ) * (n : ℝ)))) ^ tn := mul_pow _ _ _
            _ = (p ^ 2) ^ tn * Real.exp (4 * (tn : ℝ) / ((d : ℝ) * (n : ℝ))) := by
                rw [← Real.exp_nat_mul]
                congr 2; ring
        have hexp_d_bd : (d : ℝ) * Real.exp (4 * (tn : ℝ) / ((d : ℝ) * (n : ℝ))) ≤ 3 * (n : ℝ) := by
          have h4tn_le : 4 * (tn : ℝ) ≤ (1 / 2 : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) := by
            have : 4 * q = (1 / 2 : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) := by rw [hq_eq]; ring
            linarith
          have harg_bd : 4 * (tn : ℝ) / ((d : ℝ) * (n : ℝ)) ≤
              Real.log (n : ℝ) / (2 * (d : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc 4 * (tn : ℝ) * (2 * (d : ℝ))
                ≤ ((1 / 2 : ℝ) * ((n : ℝ) * Real.log (n : ℝ))) * (2 * (d : ℝ)) :=
                  mul_le_mul_of_nonneg_right h4tn_le (by positivity)
              _ = Real.log (n : ℝ) * ((d : ℝ) * (n : ℝ)) := by ring
          by_cases hd4n3 : (d : ℝ) ^ 4 ≤ (n : ℝ) ^ 3
          · have h2le_d : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
            have harg_le_quarter : 4 * (tn : ℝ) / ((d : ℝ) * (n : ℝ)) ≤
                (1 / 4 : ℝ) * Real.log (n : ℝ) := by
              refine harg_bd.trans ?_
              rw [div_le_iff₀ (by positivity)]
              nlinarith
            have hexp_le : Real.exp (4 * (tn : ℝ) / ((d : ℝ) * (n : ℝ))) ≤
                Real.exp ((1 / 4 : ℝ) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr harg_le_quarter
            have hpow4 : ((d : ℝ) * Real.exp (4 * (tn : ℝ) / ((d : ℝ) * (n : ℝ)))) ^ 4 ≤
                (n : ℝ) ^ 4 := by
              calc ((d : ℝ) * Real.exp (4 * (tn : ℝ) / ((d : ℝ) * (n : ℝ)))) ^ 4
                  = (d : ℝ) ^ 4 * (Real.exp (4 * (tn : ℝ) / ((d : ℝ) * (n : ℝ)))) ^ 4 :=
                    mul_pow _ _ _
                _ ≤ (d : ℝ) ^ 4 * (Real.exp ((1 / 4 : ℝ) * Real.log (n : ℝ))) ^ 4 :=
                    mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (Real.exp_pos _).le hexp_le 4) (by positivity)
                _ = (d : ℝ) ^ 4 * Real.exp (Real.log (n : ℝ)) := by
                    rw [← Real.exp_nat_mul]
                    congr 2; ring
                _ = (d : ℝ) ^ 4 * (n : ℝ) := by rw [Real.exp_log (by positivity)]
                _ ≤ (n : ℝ) ^ 3 * (n : ℝ) := mul_le_mul_of_nonneg_right hd4n3 (by positivity)
                _ = (n : ℝ) ^ 4 := by ring
            have hdn : (d : ℝ) * Real.exp (4 * (tn : ℝ) / ((d : ℝ) * (n : ℝ))) ≤ (n : ℝ) := by
              by_contra hlt
              push Not at hlt
              have hlt4 : (n : ℝ) ^ 4 <
                  ((d : ℝ) * Real.exp (4 * (tn : ℝ) / ((d : ℝ) * (n : ℝ)))) ^ 4 :=
                pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
              linarith
            linarith
          · push Not at hd4n3
            have hlog_sqrt : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) :=
              log_le_two_mul_sqrt (by linarith)
            have hlog_sq : Real.log (n : ℝ) ^ 2 ≤ 4 * (n : ℝ) := by
              have h1 := pow_le_pow_left₀ (by linarith) hlog_sqrt 2
              rwa [mul_pow, Real.sq_sqrt (by positivity), show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
            have hlog_p4 : Real.log (n : ℝ) ^ 4 ≤ 16 * (n : ℝ) ^ 2 := by
              have h1 := pow_le_pow_left₀ (sq_nonneg _) hlog_sq 2
              calc Real.log (n : ℝ) ^ 4 = (Real.log (n : ℝ) ^ 2) ^ 2 := by ring
                _ ≤ (4 * (n : ℝ)) ^ 2 := h1
                _ = 16 * (n : ℝ) ^ 2 := by ring
            have hn2_le_n3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
            have hlog_le_2d : Real.log (n : ℝ) ≤ 2 * (d : ℝ) := by
              by_contra hlt
              push Not at hlt
              have h1 : (2 * (d : ℝ)) ^ 4 < Real.log (n : ℝ) ^ 4 :=
                pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
              have h2 : (2 * (d : ℝ)) ^ 4 = 16 * (d : ℝ) ^ 4 := by ring
              linarith
            have harg_le1 : 4 * (tn : ℝ) / ((d : ℝ) * (n : ℝ)) ≤ 1 := by
              refine harg_bd.trans ?_
              rw [div_le_one (by positivity)]
              exact hlog_le_2d
            have hexp_le3 : Real.exp (4 * (tn : ℝ) / ((d : ℝ) * (n : ℝ))) ≤ 3 :=
              (Real.exp_le_exp.mpr harg_le1).trans (by linarith [Real.exp_one_lt_d9])
            have hd_real_le_n : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd_le_n
            calc (d : ℝ) * Real.exp (4 * (tn : ℝ) / ((d : ℝ) * (n : ℝ)))
                ≤ (n : ℝ) * 3 := mul_le_mul hd_real_le_n hexp_le3 (Real.exp_pos _).le
                  (by positivity)
              _ = 3 * (n : ℝ) := by ring
        simp_rw [hsq_expand]
        rw [integral_add hN_int (integrable_finsetSum _ fun u _ ↦
          integrable_finsetSum _ fun v _ ↦ hind_prod_int u v), hM1]
        have hsum_pair_le : ∑ u : V, ∫ ω, ∑ v ∈ Finset.univ.erase u, ind u ω * ind v ω
            ∂processMeasure G ≤ 4 * ((n : ℝ) * p ^ tn) ^ 2 := by
          have hsplit_u : ∀ u : V,
              ∫ ω, ∑ v ∈ Finset.univ.erase u, ind u ω * ind v ω ∂processMeasure G ≤
                ((n : ℝ) + (d : ℝ) * Real.exp (4 * (tn : ℝ) / ((d : ℝ) * (n : ℝ)))) *
                  (p ^ 2) ^ tn := fun u ↦ by
            rw [integral_finsetSum _ fun v _ ↦ hind_prod_int u v,
              ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase u) (fun v ↦ G.Adj u v)]
            have hsum_adj : ∑ v ∈ (Finset.univ.erase u).filter (fun v ↦ G.Adj u v),
                  ∫ ω, ind u ω * ind v ω ∂processMeasure G ≤
                (d : ℝ) * ((p ^ 2) ^ tn * Real.exp (4 * (tn : ℝ) / ((d : ℝ) * (n : ℝ)))) := by
              have hcard_adj : ((Finset.univ.erase u).filter (fun v ↦ G.Adj u v)).card ≤ d := by
                have hsub : (Finset.univ.erase u).filter (fun v ↦ G.Adj u v) ⊆ G.neighborFinset u :=
                  fun v hv ↦ (SimpleGraph.mem_neighborFinset G u v).mpr (Finset.mem_filter.mp hv).2
                exact (Finset.card_le_card hsub).trans_eq (hreg.degree_eq u)
              calc ∑ v ∈ (Finset.univ.erase u).filter (fun v ↦ G.Adj u v),
                    ∫ ω, ind u ω * ind v ω ∂processMeasure G
                  ≤ ∑ _v ∈ (Finset.univ.erase u).filter (fun v ↦ G.Adj u v),
                      ((p ^ 2) ^ tn * Real.exp (4 * (tn : ℝ) / ((d : ℝ) * (n : ℝ)))) :=
                    Finset.sum_le_sum fun v hv ↦
                      hadj_single_bd u v (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1.symm
                _ = (((Finset.univ.erase u).filter (fun v ↦ G.Adj u v)).card : ℝ) *
                      ((p ^ 2) ^ tn * Real.exp (4 * (tn : ℝ) / ((d : ℝ) * (n : ℝ)))) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (d : ℝ) * ((p ^ 2) ^ tn * Real.exp (4 * (tn : ℝ) / ((d : ℝ) * (n : ℝ)))) :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_adj) (by positivity)
            have hsum_nonadj : ∑ v ∈ (Finset.univ.erase u).filter (fun v ↦ ¬ G.Adj u v),
                  ∫ ω, ind u ω * ind v ω ∂processMeasure G ≤ (n : ℝ) * (p ^ 2) ^ tn := by
              have hcard_nonadj : ((Finset.univ.erase u).filter (fun v ↦ ¬ G.Adj u v)).card ≤ n :=
                Finset.card_le_univ _
              calc ∑ v ∈ (Finset.univ.erase u).filter (fun v ↦ ¬ G.Adj u v),
                    ∫ ω, ind u ω * ind v ω ∂processMeasure G
                  ≤ ∑ _v ∈ (Finset.univ.erase u).filter (fun v ↦ ¬ G.Adj u v), (p ^ 2) ^ tn :=
                    Finset.sum_le_sum fun v hv ↦ hnonadj_bd u v hv
                _ = (((Finset.univ.erase u).filter (fun v ↦ ¬ G.Adj u v)).card : ℝ) *
                      (p ^ 2) ^ tn := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (n : ℝ) * (p ^ 2) ^ tn :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_nonadj)
                      (pow_nonneg (sq_nonneg p) tn)
            linarith
          calc ∑ u : V, ∫ ω, ∑ v ∈ Finset.univ.erase u, ind u ω * ind v ω ∂processMeasure G
              ≤ ∑ _u : V, (((n : ℝ) +
                  (d : ℝ) * Real.exp (4 * (tn : ℝ) / ((d : ℝ) * (n : ℝ)))) * (p ^ 2) ^ tn) :=
                Finset.sum_le_sum fun u _ ↦ hsplit_u u
            _ ≤ ∑ _u : V, (4 * (n : ℝ) * (p ^ 2) ^ tn) :=
                Finset.sum_le_sum fun _ _ ↦
                  mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (sq_nonneg p) tn)
            _ = 4 * ((n : ℝ) * (n : ℝ) * (p ^ 2) ^ tn) := by
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
                ring
            _ = 4 * ((n : ℝ) * p ^ tn) ^ 2 := by
                rw [← pow_mul, mul_comm 2 tn, pow_mul]
                ring
        rw [integral_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun v _ ↦ hind_prod_int u v]
        have hM1_sq : (n : ℝ) * p ^ tn ≤ ((n : ℝ) * p ^ tn) ^ 2 := by nlinarith
        linarith
      have hpz := prob_ge_one_ge_sq_integral_div_integral_sq hN_meas hN_int hN2_int hN_nn hN_gap
        (by rw [hM1]; linarith)
      rw [hM1] at hpz
      set M₁ : ℝ := (n : ℝ) * p ^ tn
      have hprob_fifth : 1 / 5 ≤ (processMeasure G).real {ω | 1 ≤ N ω} := by
        have hM2_pos : 0 < ∫ ω, (N ω) ^ 2 ∂processMeasure G := by
          have hpt : ∀ ω, 2 * N ω - 1 ≤ (N ω) ^ 2 := fun ω ↦ by nlinarith [sq_nonneg (N ω - 1)]
          have hint : ∫ ω, (2 * N ω - 1) ∂processMeasure G ≤
              ∫ ω, (N ω) ^ 2 ∂processMeasure G :=
            MeasureTheory.integral_mono
              ((hN_int.const_mul 2).sub (integrable_const 1)) hN2_int hpt
          rw [integral_sub (hN_int.const_mul 2) (integrable_const 1),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const, smul_eq_mul,
            MeasureTheory.measureReal_def, measure_univ, ENNReal.toReal_one, one_mul] at hint
          linarith
        have h1 : 1 / 5 ≤ M₁ ^ 2 / (5 * M₁ ^ 2) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith
        have h2 : M₁ ^ 2 / (5 * M₁ ^ 2) ≤ M₁ ^ 2 / ∫ ω, (N ω) ^ 2 ∂processMeasure G :=
          div_le_div_of_nonneg_left (sq_nonneg _) hM2_pos hM2
        exact h1.trans (h2.trans hpz)
      have hgap_on_event : ∀ ω ∈ {ω | 1 ≤ N ω}, (δ / 16) * Real.log (n : ℝ) ≤ gap G w tn ω :=
        fun ω (hω : 1 ≤ N ω) ↦ by
          have hex : ∃ v₀ : V, ∀ s < tn, v₀ ∉ (ω s).1 := by
            by_contra hall
            push Not at hall
            have hN0 : N ω = 0 := Finset.sum_eq_zero fun v _ ↦ by
              rw [hind_eq]
              simp [hall v]
            linarith
          obtain ⟨v₀, hv₀⟩ := hex
          have hv₀_load : loadVec G w tn ω v₀ = 0 := loadVec_eq_zero_of_not_mem G w tn ω v₀ hv₀
          have hsum_load : δ * (tn : ℝ) ≤ ∑ v : V, loadVec G w tn ω v := by
            rw [sum_loadVec_eq]
            calc δ * (tn : ℝ) = ∑ _s ∈ Finset.range tn, δ := by simp [mul_comm]
              _ ≤ ∑ s ∈ Finset.range tn, w s := Finset.sum_le_sum fun s _ ↦ (hw s).1
          have hex_max : ∃ v₁ : V, δ * (tn : ℝ) / (n : ℝ) ≤ loadVec G w tn ω v₁ := by
            by_contra hno
            push Not at hno
            have hlt : ∑ v : V, loadVec G w tn ω v < ∑ _v : V, (δ * (tn : ℝ) / (n : ℝ)) :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ ↦ hno v
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n] at hlt
            rw [mul_div_cancel₀ _ (by positivity)] at hlt
            linarith
          obtain ⟨v₁, hv₁⟩ := hex_max
          have hle_gap := abs_sub_le_gap G w tn ω v₁ v₀
          have hdiff : centeredLoadVec G w tn ω v₁ - centeredLoadVec G w tn ω v₀ =
              loadVec G w tn ω v₁ - loadVec G w tn ω v₀ := by
            simp [centeredLoadVec_apply]
          rw [hdiff, hv₀_load, sub_zero] at hle_gap
          have hlog_bd : (δ / 16) * Real.log (n : ℝ) ≤ δ * (tn : ℝ) / (n : ℝ) := by
            rw [le_div_iff₀ (by positivity)]
            calc (δ / 16) * Real.log (n : ℝ) * (n : ℝ)
                = δ * (q / 2) := by rw [hq_eq]; ring
              _ ≤ δ * (tn : ℝ) := mul_le_mul_of_nonneg_left htn_lower hδ.le
          exact hlog_bd.trans (hv₁.trans ((le_abs_self _).trans hle_gap))
      have hS_meas : MeasurableSet {ω | 1 ≤ N ω} := measurableSet_le measurable_const hN_meas
      have hint_ge := MeasureTheory.setIntegral_le_integral (s := {ω | 1 ≤ N ω})
        (integrable_gap hconn (by omega) w tn)
        (Filter.Eventually.of_forall fun ω ↦ gap_nonneg G w tn ω)
      have hset_ge : ((δ / 16) * Real.log (n : ℝ)) * (processMeasure G).real {ω | 1 ≤ N ω} ≤
          ∫ ω in {ω | 1 ≤ N ω}, gap G w tn ω ∂processMeasure G := by
        have hconst_int : ∫ _ in {ω | 1 ≤ N ω}, ((δ / 16) * Real.log (n : ℝ)) ∂processMeasure G =
            ((δ / 16) * Real.log (n : ℝ)) * (processMeasure G).real {ω | 1 ≤ N ω} := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
        rw [← hconst_int]
        exact MeasureTheory.setIntegral_mono_on (integrable_const _)
          (integrable_gap hconn (by omega) w tn).integrableOn hS_meas hgap_on_event
      have hfinal_tn : (δ / 128) * Real.log (n : ℝ) ≤ ∫ ω, gap G w tn ω ∂processMeasure G := by
        have hcoeff_nn : 0 ≤ (δ / 16) * Real.log (n : ℝ) :=
          mul_nonneg (by positivity) (by linarith)
        have h1 : (δ / 128) * Real.log (n : ℝ) ≤
            ((δ / 16) * Real.log (n : ℝ)) * (processMeasure G).real {ω | 1 ≤ N ω} := by
          calc (δ / 128) * Real.log (n : ℝ)
              ≤ ((δ / 16) * Real.log (n : ℝ)) * (1 / 5 : ℝ) := by
                have : 0 ≤ δ * Real.log (n : ℝ) := mul_nonneg hδ.le (by linarith)
                linarith
            _ ≤ ((δ / 16) * Real.log (n : ℝ)) * (processMeasure G).real {ω | 1 ≤ N ω} :=
                mul_le_mul_of_nonneg_left hprob_fifth hcoeff_nn
        exact h1.trans (hset_ge.trans hint_ge)
      exact hfinal_tn.trans (le_ciSup hbdd tn)

/-- **Counterexample on `K_2` (`|V| = 2`, `d = 1`)**: on `G = ⊤ : SimpleGraph (Fin 2)` with unit
arrivals `w _ = 1`, `gap G w t ω = 0` for every `t : ℕ` and every `ω`, so
`⨆ t : ℕ, E[Gap(t)] = 0 < c * log 2` for every `c > 0`. -/
theorem not_regular_expected_gap_lower_fin_two :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
    (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 ∧
    (⨆ t : ℕ, ∫ ω, gap (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1) t ω
        ∂processMeasure (⊤ : SimpleGraph (Fin 2))) = 0 ∧
    ∀ c : ℝ, 0 < c →
      (⨆ t : ℕ, ∫ ω, gap (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1) t ω
          ∂processMeasure (⊤ : SimpleGraph (Fin 2))) < c * Real.log (Fintype.card (Fin 2) : ℝ) := by
  let K2 : SimpleGraph (Fin 2) := ⊤
  have hconn : K2.Connected := SimpleGraph.connected_top
  have hreg : K2.IsRegularOfDegree 1 := fun x ↦ by fin_cases x <;> decide
  have heq_coords : ∀ (t : ℕ) (ω : ℕ → K2.edgeSet),
      loadVec K2 (fun _ ↦ 1) t ω 0 = loadVec K2 (fun _ ↦ 1) t ω 1 := fun t ω ↦ by
    cases t with
    | zero => simp
    | succ t =>
      have hmem : (ω t).1 ∈ K2.edgeSet := (ω t).2
      have he_eq : (ω t).1 = s(0, 1) := by
        generalize (ω t).1 = e at hmem
        induction e using Sym2.ind with
        | _ a b =>
          have hne : a ≠ b := K2.ne_of_adj hmem
          fin_cases a <;> fin_cases b
          · exact absurd rfl hne
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hne
      rw [loadVec_succ, he_eq, Pi.add_apply, Pi.add_apply,
        averagingMatrix_mulVec_apply_left, averagingMatrix_mulVec_apply_right,
        Pi.smul_apply, Pi.smul_apply, edgeMidVec_mk_apply, edgeMidVec_mk_apply]
      simp [add_comm]
  have hgap0 : ∀ (t : ℕ) (ω : ℕ → K2.edgeSet), gap K2 (fun _ ↦ 1) t ω = 0 := fun t ω ↦ by
    rw [gap_def]
    have hc : centeredLoadVec K2 (fun _ ↦ 1) t ω 0 = centeredLoadVec K2 (fun _ ↦ 1) t ω 1 := by
      simp [centeredLoadVec_apply, heq_coords t ω]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (centeredLoadVec K2 (fun _ ↦ 1) t ω) =
        centeredLoadVec K2 (fun _ ↦ 1) t ω 0 := by
      refine le_antisymm ?_ (Finset.le_sup' _ (Finset.mem_univ 0))
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      fin_cases i
      · exact le_rfl
      · exact hc.ge
    have hinf : Finset.univ.inf' Finset.univ_nonempty (centeredLoadVec K2 (fun _ ↦ 1) t ω) =
        centeredLoadVec K2 (fun _ ↦ 1) t ω 0 := by
      refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0)) ?_
      refine Finset.le_inf' _ _ fun i _ ↦ ?_
      fin_cases i
      · exact le_rfl
      · exact hc.le
    rw [hsup, hinf, sub_self]
  have hsup0 : (⨆ t : ℕ, ∫ ω, gap K2 (fun _ ↦ 1) t ω ∂processMeasure K2) = 0 := by
    simp [hgap0]
  refine ⟨hconn, hreg, hsup0, fun c hc ↦ ?_⟩
  rw [hsup0, Fintype.card_fin, Nat.cast_ofNat]
  exact mul_pos hc (Real.log_pos (by norm_num))

end RegularLowerBound

/-! ### 3. Sharp `Ω(√n)` Lower Bound on the Cycle -/

section CycleLowerBound

/-- **Sharp `Ω(√n)` lower bound on the cycle graph** (`thm:cycle-lower`): for every `δ > 0`,
there exists a constant `c_δ > 0` such that for every `n ≥ 3`, every deterministic arrival
sequence `δ ≤ w s ≤ 1`, and every `t ≥ n ^ 3`, the dynamic averaging process on
`SimpleGraph.cycleGraph n` satisfies
`E[Gap(t)] ≥ c_δ * √n`. -/
theorem cycle_expected_gap_lower {δ : ℝ} (hδ : 0 < δ) :
    ∃ c_δ : ℝ, 0 < c_δ ∧
      ∀ {n : ℕ} [NeZero n], 3 ≤ n →
        ∀ {w : ℕ → ℝ}, (∀ s, δ ≤ w s ∧ w s ≤ 1) →
        ∀ {t : ℕ}, n ^ 3 ≤ t →
          c_δ * Real.sqrt (n : ℝ) ≤
            ∫ ω, gap (SimpleGraph.cycleGraph n) w t ω
              ∂processMeasure (SimpleGraph.cycleGraph n) := by
  refine ⟨(δ / Real.sqrt 80) * (δ ^ 4 / 576000000000), by positivity,
    fun {n} _ hn {w} hw {t} ht ↦ ?_⟩
  let G := SimpleGraph.cycleGraph n
  let μ := processMeasure G
  have h2 : 2 ≤ Fintype.card (Fin n) := by simpa using (by omega : 2 ≤ n)
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hconn : G.Connected := by
    dsimp only [G]
    rw [hk]
    exact SimpleGraph.connected_cycleGraph_add_one
  have hreg : G.IsRegularOfDegree 2 := SimpleGraph.isRegularOfDegree_cycleGraph hn
  have hProb : IsProbabilityMeasure μ := isProbabilityMeasure_processMeasure hconn h2
  have hw01 : ∀ s, 0 ≤ w s ∧ w s ≤ 1 := fun s ↦ ⟨by linarith [(hw s).1], (hw s).2⟩
  obtain ⟨u, v, huv, hm_ge⟩ :=
    exists_pair_cycleGraph_second_moment_ge hn hδ.le (fun s ↦ (hw s).1) ht
  let Z : (ℕ → G.edgeSet) → ℝ := fun ω ↦ centeredLoadVec G w t ω v - centeredLoadVec G w t ω u
  let Y : (ℕ → G.edgeSet) → ℝ := fun ω ↦ (Z ω) ^ 2
  have hZ_meas : Measurable Z :=
    (measurable_centeredLoadVec_apply G w t v).sub (measurable_centeredLoadVec_apply G w t u)
  have hY_meas : Measurable Y := hZ_meas.pow_const 2
  have hY_int : Integrable Y μ :=
    integrable_comp_centeredLoadVec hconn h2 w t (fun x ↦ (x v - x u) ^ 2)
  have hY2_int : Integrable (fun ω ↦ (Y ω) ^ 2) μ :=
    integrable_comp_centeredLoadVec hconn h2 w t (fun x ↦ ((x v - x u) ^ 2) ^ 2)
  have hZ4_int : Integrable (fun ω ↦ (Z ω) ^ 4) μ :=
    integrable_comp_centeredLoadVec hconn h2 w t (fun x ↦ (x v - x u) ^ 4)
  let m : ℝ := ∫ ω, Y ω ∂μ
  have hm_lb : δ ^ 2 * (n : ℝ) / 40 ≤ m := by
    have heq : m = ∫ ω, (centeredLoadVec G w t ω u - centeredLoadVec G w t ω v) ^ 2 ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only [Y, Z]
      ring
    rw [heq]
    exact hm_ge
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm_lb
  let A : ℝ := 2 * G.effectiveResistance 1 u v + reParam G 2 + 2
  let B : ℝ := reParam G 2 + 1
  have hre_nn : 0 ≤ reParam G 2 := reParam_nonneg G 2
  have hre_le2 : reParam G 2 ≤ 2 := by simpa using reParam_le_deg hconn hreg
  have hA_pos : 0 < A := by
    have : 0 ≤ G.effectiveResistance 1 u v := ResistorNetwork.effectiveResistance_nonneg _ u v
    dsimp only [A]; linarith
  have hB_pos : 0 < B := by dsimp only [B]; linarith
  have hdist_lt : G.dist u v < n := by
    obtain ⟨p, hp, hlen⟩ := (hconn.preconnected u v).exists_path_of_dist
    have hcard : p.support.length ≤ Fintype.card (Fin n) := hp.support_nodup.length_le_card
    rw [SimpleGraph.Walk.length_support, hlen, Fintype.card_fin] at hcard
    omega
  have hR_le_n : G.effectiveResistance 1 u v ≤ (n : ℝ) :=
    (SimpleGraph.effectiveResistance_le_dist (hconn.preconnected u v)).trans
      (by exact_mod_cast hdist_lt.le)
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hA_le : A ≤ 4 * (n : ℝ) := by dsimp only [A]; linarith
  have hB_le : B ≤ 3 := by dsimp only [B]; linarith
  have hZ4_le : ∫ ω, (Z ω) ^ 4 ∂μ ≤ 90000000 * (n : ℝ) ^ 2 := by
    have h4 := fourth_moment_le_of_mixed_tail hZ_meas hZ4_int (by norm_num : (0 : ℝ) < 1 / 12)
      hA_pos hB_pos (fun x hx ↦ by
        simpa only [A, B, Nat.cast_ofNat] using
          pairwise_tail_bound_one_twelfth hconn hreg hw01 t u v hx)
    have h1 : A ^ 2 / (1 / 12 : ℝ) ^ 2 ≤ (4 * (n : ℝ)) ^ 2 / (1 / 12 : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hA_pos.le hA_le 2) (by norm_num)
    have h2 : (B / (1 / 12 : ℝ)) ^ 4 ≤ (3 / (1 / 12 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hB_le (by norm_num)) 4
    have hn_sq : 9 ≤ (n : ℝ) ^ 2 := by nlinarith
    ring_nf at h4 h1 h2 ⊢
    linarith
  let U : (ℕ → G.edgeSet) → ℝ := fun ω ↦ if Y ω < m / 2 then 0 else Y ω / (m / 2)
  have hU_meas : Measurable U :=
    Measurable.ite (measurableSet_lt hY_meas measurable_const) measurable_const
      (hY_meas.div_const _)
  have hU_nn : ∀ ω, 0 ≤ U ω := fun ω ↦ by
    dsimp only [U]; split_ifs
    · exact le_rfl
    · exact div_nonneg (sq_nonneg _) (by positivity)
  have hU_le_div : ∀ ω, U ω ≤ Y ω / (m / 2) := fun ω ↦ by
    dsimp only [U]; split_ifs
    · exact div_nonneg (sq_nonneg _) (by positivity)
    · exact le_rfl
  have hU_int : Integrable U μ :=
    (hY_int.div_const (m / 2)).mono' hU_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hU_nn ω)]; exact hU_le_div ω)
  have hU2_int : Integrable (fun ω ↦ (U ω) ^ 2) μ := by
    refine (hY2_int.div_const ((m / 2) ^ 2)).mono' (hU_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← div_pow]
    exact pow_le_pow_left₀ (hU_nn ω) (hU_le_div ω) 2
  have hU_gap : ∀ ω, U ω = 0 ∨ 1 ≤ U ω := fun ω ↦ by
    dsimp only [U]; split_ifs with hlt
    · exact Or.inl rfl
    · push Not at hlt
      exact Or.inr ((one_le_div (by positivity)).mpr hlt)
  have hY_le_U : ∀ ω, Y ω ≤ m / 2 + (m / 2) * U ω := fun ω ↦ by
    dsimp only [U]; split_ifs with hlt
    · linarith
    · rw [mul_div_cancel₀ _ (by positivity)]
      linarith
  have hEU_ge1 : 1 ≤ ∫ ω, U ω ∂μ := by
    have hint_le : ∫ ω, Y ω ∂μ ≤ ∫ ω, (m / 2 + (m / 2) * U ω) ∂μ :=
      MeasureTheory.integral_mono hY_int
        ((integrable_const (m / 2)).add (hU_int.const_mul (m / 2))) hY_le_U
    rw [integral_add (integrable_const (m / 2)) (hU_int.const_mul (m / 2)),
      MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.measureReal_def, measure_univ,
      ENNReal.toReal_one, one_mul, MeasureTheory.integral_const_mul] at hint_le
    change m ≤ m / 2 + (m / 2) * ∫ ω, U ω ∂μ at hint_le
    nlinarith
  have hEU2_le : ∫ ω, (U ω) ^ 2 ∂μ ≤ 360000000 * (n : ℝ) ^ 2 / m ^ 2 := by
    have hpt : ∀ ω, (U ω) ^ 2 ≤ (Y ω) ^ 2 / (m / 2) ^ 2 := fun ω ↦ by
      rw [← div_pow]
      exact pow_le_pow_left₀ (hU_nn ω) (hU_le_div ω) 2
    calc ∫ ω, (U ω) ^ 2 ∂μ
        ≤ ∫ ω, (Y ω) ^ 2 / (m / 2) ^ 2 ∂μ :=
          MeasureTheory.integral_mono hU2_int (hY2_int.div_const _) hpt
      _ = (∫ ω, (Z ω) ^ 4 ∂μ) / (m / 2) ^ 2 := by
          rw [MeasureTheory.integral_div]
          congr 1
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp only [Y]; ring
      _ ≤ (90000000 * (n : ℝ) ^ 2) / (m / 2) ^ 2 :=
          div_le_div_of_nonneg_right hZ4_le (sq_nonneg _)
      _ = 360000000 * (n : ℝ) ^ 2 / m ^ 2 := by field_simp [hm_pos.ne']; ring
  have hpz := prob_ge_one_ge_sq_integral_div_integral_sq hU_meas hU_int hU2_int hU_nn hU_gap
    (by linarith)
  have hset_eq : {ω | 1 ≤ U ω} = {ω | m / 2 ≤ Y ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, U]
    split_ifs with hlt
    · simp [not_le.mpr hlt]
    · push Not at hlt
      simp [hlt, one_le_div (by positivity : 0 < m / 2)]
  rw [hset_eq] at hpz
  have hEU2_pos : 0 < ∫ ω, (U ω) ^ 2 ∂μ := by
    have hpt : ∀ ω, 2 * U ω - 1 ≤ (U ω) ^ 2 := fun ω ↦ by nlinarith [sq_nonneg (U ω - 1)]
    have hint : ∫ ω, (2 * U ω - 1) ∂μ ≤ ∫ ω, (U ω) ^ 2 ∂μ :=
      MeasureTheory.integral_mono
        ((hU_int.const_mul 2).sub (integrable_const 1)) hU2_int hpt
    rw [integral_sub (hU_int.const_mul 2) (integrable_const 1), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.measureReal_def, measure_univ,
      ENNReal.toReal_one, one_mul] at hint
    linarith
  have hprob_lb : δ ^ 4 / 576000000000 ≤ μ.real {ω | m / 2 ≤ Y ω} := by
    have h1 : 1 / (360000000 * (n : ℝ) ^ 2 / m ^ 2) ≤
        (∫ ω, U ω ∂μ) ^ 2 / ∫ ω, (U ω) ^ 2 ∂μ := by
      rw [div_le_div_iff₀ (by positivity) hEU2_pos]
      have hsq1 : (1 : ℝ) ≤ (∫ ω, U ω ∂μ) ^ 2 := by nlinarith
      nlinarith
    have h2 : δ ^ 4 / 576000000000 ≤ m ^ 2 / (360000000 * (n : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hm_sq : (δ ^ 2 * (n : ℝ) / 40) ^ 2 ≤ m ^ 2 :=
        pow_le_pow_left₀ (by positivity) hm_lb 2
      nlinarith
    calc δ ^ 4 / 576000000000
        ≤ m ^ 2 / (360000000 * (n : ℝ) ^ 2) := h2
      _ = 1 / (360000000 * (n : ℝ) ^ 2 / m ^ 2) := by field_simp [hm_pos.ne']
      _ ≤ (∫ ω, U ω ∂μ) ^ 2 / ∫ ω, (U ω) ^ 2 ∂μ := h1
      _ ≤ μ.real {ω | m / 2 ≤ Y ω} := hpz
  have hgap_on_event : ∀ ω ∈ {ω | m / 2 ≤ Y ω},
      (δ / Real.sqrt 80) * Real.sqrt (n : ℝ) ≤ gap G w t ω :=
    fun ω (hω : m / 2 ≤ (Z ω) ^ 2) ↦ by
      have hsq_ge : ((δ / Real.sqrt 80) * Real.sqrt (n : ℝ)) ^ 2 ≤ |Z ω| ^ 2 := by
        rw [sq_abs, mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
        linarith
      have habs_ge : (δ / Real.sqrt 80) * Real.sqrt (n : ℝ) ≤ |Z ω| := by
        nlinarith [abs_nonneg (Z ω), show 0 ≤ (δ / Real.sqrt 80) * Real.sqrt (n : ℝ) by positivity]
      exact habs_ge.trans (abs_sub_le_gap G w t ω v u)
  have hS_meas : MeasurableSet {ω | m / 2 ≤ Y ω} := measurableSet_le measurable_const hY_meas
  have hint_ge := MeasureTheory.setIntegral_le_integral (s := {ω | m / 2 ≤ Y ω})
    (integrable_gap hconn h2 w t) (Filter.Eventually.of_forall fun ω ↦ gap_nonneg G w t ω)
  have hset_ge : ((δ / Real.sqrt 80) * Real.sqrt (n : ℝ)) * μ.real {ω | m / 2 ≤ Y ω} ≤
      ∫ ω in {ω | m / 2 ≤ Y ω}, gap G w t ω ∂μ := by
    have hconst_int : ∫ _ in {ω | m / 2 ≤ Y ω}, ((δ / Real.sqrt 80) * Real.sqrt (n : ℝ)) ∂μ =
        ((δ / Real.sqrt 80) * Real.sqrt (n : ℝ)) * μ.real {ω | m / 2 ≤ Y ω} := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst_int]
    exact MeasureTheory.setIntegral_mono_on (integrable_const _)
      (integrable_gap hconn h2 w t).integrableOn hS_meas hgap_on_event
  have hfinal : (δ / Real.sqrt 80) * Real.sqrt (n : ℝ) * (δ ^ 4 / 576000000000) ≤
      ∫ ω, gap G w t ω ∂μ := by
    have h1 : (δ / Real.sqrt 80) * Real.sqrt (n : ℝ) * (δ ^ 4 / 576000000000) ≤
        ((δ / Real.sqrt 80) * Real.sqrt (n : ℝ)) * μ.real {ω | m / 2 ≤ Y ω} :=
      mul_le_mul_of_nonneg_left hprob_lb (by positivity)
    exact h1.trans (hset_ge.trans hint_ge)
  linarith

end CycleLowerBound

end Papers.arxiv_2607_00966

end
