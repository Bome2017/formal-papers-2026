module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Yuan Shen, "Concurrent Coded
   Signal-Multiplexing Ranging for Half-Duplex Asynchronous Networks", arXiv:2609.33753 (v1),
   https://arxiv.org/abs/2609.33753. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.33753/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2609_33753.Defs
public import Papers.arxiv_2609_33753.ProtocolAndEstimation
public import Papers.arxiv_2609_33753.UnconstrainedRounds
public import Papers.arxiv_2609_33753.ConstrainedRounds
public import Papers.arxiv_2609_33753.ScheduleDesign
public import Papers.arxiv_2609_33753.RedundantScheduleDesign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Computational Complexity, Partial Connectivity, and Schedule Benchmarks

This module formalizes Section V-C (`subsec:complexity`), Section V-D
(`subsec:partial_connectivity`), Table III (`\label{tab:construction_representative}`), and
Figure 2(b) (`\label{fig:protocol_schedule}`) of Zhang and Shen (`arXiv:2609.33753v1`,
`CC_SMNR_v8.tex`) under standard Lean axioms.

## Source correspondence

* `arXiv:2609.33753v1`, `CC_SMNR_v8.tex`, Section V-C (`subsec:complexity`, lines 908--956):
  `\label{eq:exhaustive_complexity}`, `\label{eq:q1_algorithm_complexity}`,
  `\label{eq:qgreater1_algorithm_complexity}`, and the `\mathcal O(M^2 w)` exchange-count bound.
* `arXiv:2609.33753v1`, `CC_SMNR_v8.tex`, Section V-D (`subsec:partial_connectivity`,
  lines 957--968, eq. `(37)`): partial-connectivity feasibility on `SimpleGraph (Fin M)`,
  full-connectivity applicability, and subgraph monotonicity of minimum round counts.
* `arXiv:2609.33753v1`, `CC_SMNR_v8.tex`, Table III (`\label{tab:construction_representative}`,
  lines 973--1014) and Figure 2(b) (`\label{fig:protocol_schedule}`, lines 248--253).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_33753

open Finset

/-! ### Section V-C: Search-Space Cardinalities and Complexity Bounds -/

/-- Number `B = \binom{R}{w}` of length-`R` binary codewords of weight `w`
(`\label{subsec:complexity}`). -/
def constantWeightCodewordCount (R w : ℕ) : ℕ :=
  R.choose w

/-- Number `\binom{B}{M}` of unordered `M`-element families of length-`R` weight-`w` codewords
(`\label{subsec:complexity}`). -/
def constantWeightFamilyCount (R w M : ℕ) : ℕ :=
  (R.choose w).choose M

/-- Exhaustive-search operation count `\binom{B}{M} (M w + R)` for `q = 1`
(`\label{eq:exhaustive_complexity}`). -/
def exhaustiveSearchOpsQ1 (R w M : ℕ) : ℕ :=
  constantWeightFamilyCount R w M * (M * w + R)

/-- Exhaustive-search operation count `\binom{B}{M} M^2 w` for `q > 1`
(`\label{eq:exhaustive_complexity}`). -/
def exhaustiveSearchOpsQ (R w M : ℕ) : ℕ :=
  constantWeightFamilyCount R w M * (M ^ 2 * w)

/-- Algorithm 1 operation bound `(R_{\mathrm{cw}}^\star)^2 + M^2 w (M + R_{\mathrm{cw}}^\star)`
(`\label{eq:q1_algorithm_complexity}`). -/
def algorithm1OpsBound (R_cw w M : ℕ) : ℕ :=
  R_cw ^ 2 + M ^ 2 * w * (M + R_cw)

/-- Algorithm 3 operation bound (`\label{eq:qgreater1_algorithm_complexity}`):
`N_{\mathrm{rst}} M^2 \sum_{\rho=R_{\mathrm{cw,LB}}}^{R_{\mathrm{alg}}}`
`\sum_{w \in \mathcal W_\rho} w \binom{\rho}{w} + M q`. -/
def algorithm3OpsBound (R_lb R_alg M q KMax N_rst : ℕ) : ℕ :=
  N_rst * M ^ 2 *
      (∑ ρ ∈ Icc R_lb R_alg, ∑ w ∈ candidateWeightSet ρ M q KMax, w * ρ.choose w) +
    M * q

/-- The set of length-`R` weight-`w` subsets has exact cardinality
`constantWeightCodewordCount R w`. -/
theorem card_constantWeightCodewords (R w : ℕ) :
    #((univ : Finset (Fin R)).powersetCard w) = constantWeightCodewordCount R w := by
  simp [constantWeightCodewordCount]

/-- The set of `M`-element families of length-`R` weight-`w` subsets has exact cardinality
`constantWeightFamilyCount R w M`. -/
theorem card_constantWeightFamilies (R w M : ℕ) :
    #(((univ : Finset (Fin R)).powersetCard w).powersetCard M) =
      constantWeightFamilyCount R w M := by
  simp [constantWeightFamilyCount]

/-- Comparison between unordered family count `\binom{B}{M}` and ordered tuple count `B^M`:
`B.choose M * M! ≤ B ^ M`. -/
theorem choose_mul_factorial_le_pow (B M : ℕ) :
    B.choose M * M.factorial ≤ B ^ M := by
  calc B.choose M * M.factorial = M.factorial * B.choose M := mul_comm _ _
    _ = B.descFactorial M := (Nat.descFactorial_eq_factorial_mul_choose B M).symm
    _ ≤ B ^ M := Nat.descFactorial_le_pow B M

/-- Exact number of exchange iterations executed by `balanceLoop` (`alg:q1_exchange`). -/
noncomputable def balanceStepCount {R w : ℕ} (hR : 1 ≤ R)
    (𝒢 : Finset (Finset (Fin R))) (h𝒢 : 𝒢 ⊆ univ.powersetCard w) : ℕ :=
  let hne : (univ : Finset (Fin R)).Nonempty := ⟨⟨0, hR⟩, mem_univ _⟩
  if hgap : univ.inf' hne (familyRoundLoad 𝒢) + 2 ≤ univ.sup' hne (familyRoundLoad 𝒢) then
    have hpot : loadPotential (balanceExchangeStep hR 𝒢) < loadPotential 𝒢 := by
      have h2 := (balanceExchangeStep_spec hR h𝒢).2.2 hgap
      omega
    1 + balanceStepCount hR (balanceExchangeStep hR 𝒢) (balanceExchangeStep_spec hR h𝒢).1
  else 0
termination_by loadPotential 𝒢
decreasing_by exact hpot

/-- Each exchange step decreases `loadPotential 𝒢` by at least `2`, so
`2 * balanceStepCount hR 𝒢 h𝒢 ≤ loadPotential 𝒢`. -/
theorem two_mul_balanceStepCount_le_loadPotential {R w : ℕ} (hR : 1 ≤ R)
    (𝒢 : Finset (Finset (Fin R))) (h𝒢 : 𝒢 ⊆ univ.powersetCard w) :
    2 * balanceStepCount hR 𝒢 h𝒢 ≤ loadPotential 𝒢 := by
  induction hn : loadPotential 𝒢 using Nat.strong_induction_on generalizing 𝒢 with
  | ind n ih =>
    rw [balanceStepCount]
    dsimp only
    split_ifs with hgap
    · have hspec := balanceExchangeStep_spec hR h𝒢
      have h2 := hspec.2.2 hgap
      have hpot : loadPotential (balanceExchangeStep hR 𝒢) < n := by omega
      have hrec := ih (loadPotential (balanceExchangeStep hR 𝒢)) hpot
        (balanceExchangeStep hR 𝒢) hspec.1 rfl
      omega
    · exact Nat.zero_le _

/-- Upper bound `loadPotential 𝒢 ≤ M^2 * w` for any `M`-element family of weight-`w` subsets. -/
theorem loadPotential_le_sq_mul {R w M : ℕ}
    {𝒢 : Finset (Finset (Fin R))} (h𝒢 : 𝒢 ⊆ univ.powersetCard w) (hcard : #𝒢 = M) :
    loadPotential 𝒢 ≤ M ^ 2 * w := by
  calc loadPotential 𝒢
      = ∑ r : Fin R, familyRoundLoad 𝒢 r ^ 2 := loadPotential_apply 𝒢
    _ = ∑ r : Fin R, familyRoundLoad 𝒢 r * familyRoundLoad 𝒢 r :=
        sum_congr rfl fun r _ ↦ sq _
    _ ≤ ∑ r : Fin R, M * familyRoundLoad 𝒢 r :=
        sum_le_sum fun r _ ↦ Nat.mul_le_mul_right _
          (hcard ▸ (by rw [familyRoundLoad_apply]; exact card_filter_le _ _))
    _ = M * ∑ r : Fin R, familyRoundLoad 𝒢 r := (mul_sum _ _ _).symm
    _ = M * (M * w) := by rw [sum_familyRoundLoad_eq h𝒢, hcard]
    _ = M ^ 2 * w := by ring

/-- Quadratic exchange bound (`\label{subsec:complexity}`, `\label{eq:q1_algorithm_complexity}`):
`balanceLoop` terminates in at most `M^2 * w / 2` exchanges (`\mathcal O(M^2 w)`). -/
theorem balanceStepCount_le {R w M : ℕ} (hR : 1 ≤ R)
    {𝒢 : Finset (Finset (Fin R))} (h𝒢 : 𝒢 ⊆ univ.powersetCard w) (hcard : #𝒢 = M) :
    balanceStepCount hR 𝒢 h𝒢 ≤ M ^ 2 * w / 2 := by
  have h1 := two_mul_balanceStepCount_le_loadPotential hR 𝒢 h𝒢
  have h2 := loadPotential_le_sq_mul h𝒢 hcard
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by omega)

/-- Parameter search count bound (`\label{subsec:complexity}`,
`\label{eq:q1_algorithm_complexity}`): scanning `w ∈ {1, ..., ⌊ρ/2⌋}` over `ρ ∈ {1, ..., R_cw}`
checks at most `R_cw^2` pairs. -/
theorem sum_half_le_sq (R_cw : ℕ) :
    ∑ ρ ∈ Icc 1 R_cw, (ρ / 2) ≤ R_cw ^ 2 := by
  calc ∑ ρ ∈ Icc 1 R_cw, (ρ / 2)
      ≤ ∑ _ ∈ Icc 1 R_cw, R_cw := sum_le_sum fun ρ hρ ↦ by
        have := (mem_Icc.mp hρ).2
        omega
    _ = #(Icc 1 R_cw) * R_cw := by simp
    _ ≤ R_cw * R_cw := by
        rw [Nat.card_Icc]
        exact Nat.mul_le_mul_right _ (by omega)
    _ = R_cw ^ 2 := (sq R_cw).symm

/-! ### Section V-D: Partially Connected Networks (`\label{subsec:partial_connectivity}`) -/

/-- Schedule feasibility on a partially connected network (`subsec:partial_connectivity`):
given an undirected visibility graph `G : SimpleGraph (Fin M)` among non-reference
nodes (with all `M` nodes bidirectionally visible to reference node `0`), every adjacent pair
`G.Adj j₁ j₂` has at least `q` directional observations, every participating non-reference node
transmits at least once (providing an outgoing observation to reference node `0`), and every round
obeys `roundLoad X r ≤ KMax`. -/
def IsPartiallyConstrainedFeasible {R M : ℕ} (G : SimpleGraph (Fin M))
    (q KMax : ℕ) (X : Matrix (Fin R) (Fin M) (Fin 2)) : Prop :=
  (∀ j₁ j₂ : Fin M, G.Adj j₁ j₂ → q ≤ dirObsCount X j₁ j₂) ∧
    (∀ j : Fin M, 1 ≤ #(codewordSupport (nodeCodeword X j))) ∧
    (∀ r : Fin R, roundLoad X r ≤ KMax)

theorem isPartiallyConstrainedFeasible_def {R M : ℕ} (G : SimpleGraph (Fin M))
    (q KMax : ℕ) (X : Matrix (Fin R) (Fin M) (Fin 2)) :
    IsPartiallyConstrainedFeasible G q KMax X =
      ((∀ j₁ j₂ : Fin M, G.Adj j₁ j₂ → q ≤ dirObsCount X j₁ j₂) ∧
        (∀ j : Fin M, 1 ≤ #(codewordSupport (nodeCodeword X j))) ∧
        (∀ r : Fin R, roundLoad X r ≤ KMax)) := by
  rfl

@[simp]
theorem isPartiallyConstrainedFeasible_iff {R M : ℕ} {G : SimpleGraph (Fin M)}
    {q KMax : ℕ} {X : Matrix (Fin R) (Fin M) (Fin 2)} :
    IsPartiallyConstrainedFeasible G q KMax X ↔
      (∀ j₁ j₂ : Fin M, G.Adj j₁ j₂ → q ≤ dirObsCount X j₁ j₂) ∧
        (∀ j : Fin M, 1 ≤ #(codewordSupport (nodeCodeword X j))) ∧
        (∀ r : Fin R, roundLoad X r ≤ KMax) := by
  rfl

/-- Minimum transmit--listen round count for partial-connectivity graph
`G : SimpleGraph (Fin M)`. -/
noncomputable def partialMinRounds {M : ℕ} (G : SimpleGraph (Fin M)) (q KMax : ℕ) : ℕ :=
  sInf {R : ℕ | 1 ≤ R ∧ ∃ X : Matrix (Fin R) (Fin M) (Fin 2),
    IsPartiallyConstrainedFeasible G q KMax X}

/-- Minimum transmit--listen round count for full connectivity (Problem `(19)`,
`\label{prob:min_round}`). -/
noncomputable def fullMinRounds (M q KMax : ℕ) : ℕ :=
  sInf {R : ℕ | 1 ≤ R ∧ ∃ X : Matrix (Fin R) (Fin M) (Fin 2),
    IsConstrainedFeasible q KMax X}

/-- Full-connectivity schedules remain feasible for every partial-connectivity graph
`G : SimpleGraph (Fin M)` (`\label{subsec:partial_connectivity}`). -/
theorem isPartiallyConstrainedFeasible_of_isConstrainedFeasible {R M q KMax : ℕ}
    (hM : 2 ≤ M) (hq : 1 ≤ q) (G : SimpleGraph (Fin M))
    {X : Matrix (Fin R) (Fin M) (Fin 2)} (hX : IsConstrainedFeasible q KMax X) :
    IsPartiallyConstrainedFeasible G q KMax X := by
  rw [isPartiallyConstrainedFeasible_iff]
  rw [isConstrainedFeasible_iff] at hX
  refine ⟨fun j₁ j₂ hadj ↦ hX.1 j₁ j₂ (G.ne_of_adj hadj), fun j ↦ ?_, hX.2⟩
  have hge := card_codewordSupport_ge_of_isConstrainedFeasible hM
    ((isConstrainedFeasible_iff).2 hX) j
  omega

/-- On the complete graph `⊤ : SimpleGraph (Fin M)` (`2 ≤ M`, `1 ≤ q`), partial-connectivity
feasibility coincides with full-connectivity feasibility `IsConstrainedFeasible q KMax X`. -/
theorem isPartiallyConstrainedFeasible_top_iff {R M q KMax : ℕ}
    (hM : 2 ≤ M) (hq : 1 ≤ q) (X : Matrix (Fin R) (Fin M) (Fin 2)) :
    IsPartiallyConstrainedFeasible (⊤ : SimpleGraph (Fin M)) q KMax X ↔
      IsConstrainedFeasible q KMax X := by
  constructor
  · intro hG
    rw [isPartiallyConstrainedFeasible_iff] at hG
    rw [isConstrainedFeasible_iff]
    exact ⟨fun j₁ j₂ hne ↦ hG.1 j₁ j₂ hne, hG.2.2⟩
  · exact isPartiallyConstrainedFeasible_of_isConstrainedFeasible hM hq ⊤

/-- Monotonicity of partial-connectivity feasibility with respect to subgraph inclusion
`G₁ ≤ G₂`. -/
theorem isPartiallyConstrainedFeasible_mono {R M q KMax : ℕ}
    {G₁ G₂ : SimpleGraph (Fin M)} (hle : G₁ ≤ G₂)
    {X : Matrix (Fin R) (Fin M) (Fin 2)} (hX : IsPartiallyConstrainedFeasible G₂ q KMax X) :
    IsPartiallyConstrainedFeasible G₁ q KMax X := by
  rw [isPartiallyConstrainedFeasible_iff] at hX ⊢
  exact ⟨fun j₁ j₂ hadj ↦ hX.1 j₁ j₂ (hle hadj), hX.2.1, hX.2.2⟩

/-- Full-protocol coverage for partially connected networks: any schedule satisfying
`IsPartiallyConstrainedFeasible G q KMax X` covers every link in `G` in both directions and covers
all links between reference node `0` and every non-reference node `j.succ`. -/
theorem protocolDirObsCount_of_isPartiallyConstrainedFeasible {R M q KMax : ℕ}
    {G : SimpleGraph (Fin M)} {X : Matrix (Fin R) (Fin M) (Fin 2)}
    (hX : IsPartiallyConstrainedFeasible G q KMax X) :
    (∀ j : Fin M, 1 ≤ protocolDirObsCount X 0 j.succ ∧ 1 ≤ protocolDirObsCount X j.succ 0) ∧
      ∀ j₁ j₂ : Fin M, G.Adj j₁ j₂ → q ≤ protocolDirObsCount X j₁.succ j₂.succ := by
  rw [isPartiallyConstrainedFeasible_iff] at hX
  refine ⟨fun j ↦ ⟨?_, ?_⟩, fun j₁ j₂ hadj ↦ ?_⟩
  · rw [protocolDirObsCount_zero_succ]
    decide
  · rw [protocolDirObsCount_succ_zero]
    exact hX.2.1 j
  · rw [protocolDirObsCount_succ_succ]
    exact hX.1 j₁ j₂ hadj

/-- Monotonicity of minimum round counts (`subsec:partial_connectivity`): if `G₁ ≤ G₂` (`2 ≤ M`,
`1 ≤ q`, `1 ≤ KMax`), then `partialMinRounds G₁ q KMax ≤ partialMinRounds G₂ q KMax`. -/
theorem partialMinRounds_mono {M q KMax : ℕ} (hM : 2 ≤ M) (hq : 1 ≤ q) (hK : 1 ≤ KMax)
    {G₁ G₂ : SimpleGraph (Fin M)} (hle : G₁ ≤ G₂) :
    partialMinRounds G₁ q KMax ≤ partialMinRounds G₂ q KMax := by
  rw [partialMinRounds]
  have hne₂ : ({R : ℕ | 1 ≤ R ∧ ∃ X : Matrix (Fin R) (Fin M) (Fin 2),
      IsPartiallyConstrainedFeasible G₂ q KMax X}).Nonempty := by
    obtain ⟨_, _, _, hcon⟩ := disjointBlockSchedule_spec (M := M) hq hK
    exact ⟨M * q, Nat.mul_pos (by omega) (by omega), disjointBlockSchedule M q,
      isPartiallyConstrainedFeasible_of_isConstrainedFeasible hM hq G₂ hcon⟩
  obtain ⟨hR1, X, hX₂⟩ := Nat.sInf_mem hne₂
  exact Nat.sInf_le ⟨hR1, X, isPartiallyConstrainedFeasible_mono hle hX₂⟩

/-- Partial-connectivity round-count reduction (`subsec:partial_connectivity`): under the same
concurrency limit `KMax` and redundancy `q`, the minimum round count for any partial-connectivity
graph `G : SimpleGraph (Fin M)` never exceeds the full-connectivity minimum
`fullMinRounds M q KMax`. -/
theorem partialMinRounds_le_fullMinRounds {M q KMax : ℕ} (hM : 2 ≤ M) (hq : 1 ≤ q) (hK : 1 ≤ KMax)
    (G : SimpleGraph (Fin M)) :
    partialMinRounds G q KMax ≤ fullMinRounds M q KMax := by
  rw [partialMinRounds]
  have hne : ({R : ℕ | 1 ≤ R ∧ ∃ X : Matrix (Fin R) (Fin M) (Fin 2),
      IsConstrainedFeasible q KMax X}).Nonempty := by
    obtain ⟨_, _, _, hcon⟩ := disjointBlockSchedule_spec (M := M) hq hK
    exact ⟨M * q, Nat.mul_pos (by omega) (by omega), disjointBlockSchedule M q, hcon⟩
  obtain ⟨hR1, X, hX⟩ := Nat.sInf_mem hne
  exact Nat.sInf_le ⟨hR1, X, isPartiallyConstrainedFeasible_of_isConstrainedFeasible hM hq G hX⟩

/-! ### Benchmarks: Table III (`tab:construction_representative`) and Figure 2(b) -/

private lemma constantWeightMinRounds_eq_of_bounds {M KMax R w : ℕ}
    (hR1 : 1 ≤ R) (hw : w ∈ Icc 1 R) (hch : M ≤ R.choose w) (hMw : M * w ≤ R * KMax)
    (hlb : ∀ R' ∈ Icc 1 (R - 1), ∀ w' ∈ Icc 1 R', ¬ (M ≤ R'.choose w' ∧ M * w' ≤ R' * KMax)) :
    constantWeightMinRounds M KMax = R := by
  rw [constantWeightMinRounds_def]
  have hmem : R ∈ {R' : ℕ | 1 ≤ R' ∧ ∃ w' ∈ Icc 1 R', M ≤ R'.choose w' ∧ M * w' ≤ R' * KMax} :=
    ⟨hR1, w, hw, hch, hMw⟩
  apply le_antisymm (Nat.sInf_le hmem)
  refine le_csInf ⟨R, hmem⟩ fun R' ⟨hR'1, w', hw', hch', hMw'⟩ ↦ ?_
  by_contra hlt
  exact hlb R' (mem_Icc.mpr ⟨hR'1, by omega⟩) w' hw' ⟨hch', hMw'⟩

/-- Table III (`\label{tab:construction_representative}`) exact `(R_{\mathrm{cw}}^\star, w_R)`
benchmarks for `q = 1`: `(N, KMax) ∈ {(40, 10), (60, 15), (100, 25), (200, 50)}` yield
`(10, 2)`, `(12, 2)`, `(12, 3)`, and `(12, 3)`. -/
theorem tableIII_q1_benchmarks :
    (constantWeightMinRounds 39 10 = 10 ∧ findSmallestWeight 10 39 = some 2) ∧
    (constantWeightMinRounds 59 15 = 12 ∧ findSmallestWeight 12 59 = some 2) ∧
    (constantWeightMinRounds 99 25 = 12 ∧ findSmallestWeight 12 99 = some 3) ∧
    (constantWeightMinRounds 199 50 = 12 ∧ findSmallestWeight 12 199 = some 3) := by
  refine ⟨⟨?_, findSmallestWeight_eq_some_iff.mpr (by decide)⟩,
    ⟨?_, findSmallestWeight_eq_some_iff.mpr (by decide)⟩,
    ⟨?_, findSmallestWeight_eq_some_iff.mpr (by decide)⟩,
    ⟨?_, findSmallestWeight_eq_some_iff.mpr (by decide)⟩⟩
  · exact constantWeightMinRounds_eq_of_bounds (w := 2) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact constantWeightMinRounds_eq_of_bounds (w := 2) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact constantWeightMinRounds_eq_of_bounds (w := 3) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact constantWeightMinRounds_eq_of_bounds (w := 3) (by decide) (by decide) (by decide)
      (by decide) (by decide)

/-- Table III (`\label{tab:construction_representative}`) verification for
`(N, q, KMax) = (4, 3, 2)` (`M = 3`): `R_{\mathrm{cw,LB}} = 6`,
`3 ∈ candidateWeightSet 9 3 3 2`, and `disjointBlockSchedule 3 3` realizes `R = 9`, `w = 3`. -/
theorem tableIII_q3_N4_benchmark :
    redundantRoundLowerBound 3 3 2 = 6 ∧
      3 ∈ candidateWeightSet 9 3 3 2 ∧
      IsConstantWeight 3 (disjointBlockSchedule 3 3) ∧
      IsConstrainedFeasible 3 2 (disjointBlockSchedule 3 3) := by
  have hcw : constantWeightMinRounds 3 2 = 3 :=
    constantWeightMinRounds_eq_of_bounds (w := 1) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  obtain ⟨hconst, _, _, hfeas⟩ :=
    disjointBlockSchedule_spec (M := 3) (q := 3) (KMax := 2) (by decide) (by decide)
  refine ⟨?_, mem_candidateWeightSet.mpr (by decide), hconst, hfeas⟩
  rw [redundantRoundLowerBound_def, hcw]
  decide

/-- Figure 2(b) (`\label{fig:protocol_schedule}`) concrete `4 × 6` schedule for `N = 7` nodes
(`M = 6` non-reference nodes, `R = 4` concurrent rounds, constant weight `w = 2`). -/
def figure2bSchedule : Matrix (Fin 4) (Fin 6) (Fin 2) :=
  Matrix.of fun r j ↦
    let p : Fin 4 × Fin 4 := match j with
      | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3)
      | 3 => (1, 2) | 4 => (1, 3) | 5 => (2, 3)
    if r = p.1 ∨ r = p.2 then 1 else 0

/-- Exact properties of Figure 2(b) (`\label{fig:protocol_schedule}`): bidirectional feasibility,
constant weight `2`, uniform load `K_r = 3` per round, full coverage of all `7` nodes, and `6`
occupied rounds (`R + 2 = 6 < 8 = N + 1`). -/
theorem figure2bSchedule_spec :
    IsBidirectionallyFeasible figure2bSchedule ∧
      IsConstantWeight 2 figure2bSchedule ∧
      (∀ r : Fin 4, roundLoad figure2bSchedule r = 3) ∧
      (∀ n₁ n₂ : Fin 7, n₁ ≠ n₂ → 1 ≤ protocolDirObsCount figure2bSchedule n₁ n₂) ∧
      protocolCycleRounds 4 = 6 ∧
      smnrCycleRounds 6 1 = 8 := by
  have hbi : IsBidirectionallyFeasible figure2bSchedule := by
    rw [isBidirectionallyFeasible_iff]
    simp only [dirObsCount_apply]
    decide
  have hcw : IsConstantWeight 2 figure2bSchedule := by
    rw [isConstantWeight_iff]
    simp only [codewordSupport_def, nodeCodeword_apply]
    decide
  have hload : ∀ r : Fin 4, roundLoad figure2bSchedule r = 3 := by
    intro r
    rw [roundLoad_apply]
    revert r
    decide
  refine ⟨hbi, hcw, hload,
    protocolDirObsCount_pos_of_bidirectionallyFeasible (by decide) hbi,
    by simp [protocolCycleRounds_apply],
    by simp [smnrCycleRounds_apply]⟩

end Papers.arxiv_2609_33753
