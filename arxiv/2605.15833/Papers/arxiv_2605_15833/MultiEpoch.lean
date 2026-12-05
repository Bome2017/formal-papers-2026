module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Lahtin, Viktor Zamaraev, "Exploration
   of $k$-edge-deficient temporal graphs in linear time", arXiv:2605.15833 (v1),
   https://arxiv.org/abs/2605.15833v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2605_15833.Roundabout
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Multi-Epoch Exploration and Exploration Time Bound

This module formalizes multi-epoch parallel roundabout exploration, the common refinement covering
argument, single-agent temporal simulation across epochs, and the headline $k$-edge-deficient
exploration bound under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_15833.roundaboutSteps`, `Papers.arxiv_2605_15833.numEpochs`, and
  `Papers.arxiv_2605_15833.tauBound`: step count $t = \lfloor N / (2k) \rfloor$, epoch count
  $\rho = \lceil 18 k \ln(6k) \rceil$, and threshold
  $\tau(n, k, \Delta) = \lceil 18 k \ln(6k) \rceil (\Delta + n / k)$.
* `Papers.arxiv_2605_15833.six_mul_exp_le_eleven_twelfths_of_ge_numEpochs`: analytical bound
  $6 k r e^{-r / (6k)} \le 11 / 12$ for all $k > 0$ and $r \ge \lceil 18 k \ln(6k) \rceil$.
* `Papers.arxiv_2605_15833.MultiEpochPartition` and
  `Papers.arxiv_2605_15833.exists_multiEpochPartition_of_kDeficientSnapshotCount`: partition of
  a temporal graph timeline into $\rho$ disjoint epochs, each beginning with a $\Delta$-step
  repositioning window followed by $t$ $k$-edge-deficient roundabout snapshots.
* `Papers.arxiv_2605_15833.epochActiveSet`, `Papers.arxiv_2605_15833.refinementSet`,
  `Papers.arxiv_2605_15833.refinementIntervals`, and
  `Papers.arxiv_2605_15833.exists_agent_visiting_interval`: active initial state sets $S^{(j)}$,
  their union $M$, common refinement intervals $\mathcal{I}$, and per-epoch interval coverage.
* `Papers.arxiv_2605_15833.allActiveTuples`, `Papers.arxiv_2605_15833.coveringTuples`,
  `Papers.arxiv_2605_15833.card_coveringTuples_ge_one_twelfth`, and
  `Papers.arxiv_2605_15833.one_twelfth_le_coveringTuples_ratio`: at least $1/12$ of tuples in
  $S^{(1)} \times \dots \times S^{(\rho)}$ cover every refinement interval in $\mathcal{I}$.
* `Papers.arxiv_2605_15833.exists_temporalWalk_of_biUnion_epochVisitedStates_eq_univ` and
  `Papers.arxiv_2605_15833.canExploreFrom_of_isIntervalCoveringTuple`: single-agent temporal walk
  simulation across $\rho$ epochs using $\Delta$-temporal connectivity for repositioning.
* `Papers.arxiv_2605_15833.canExploreFrom_of_isTree_kDeficientSnapshotCount` and
  `Papers.arxiv_2605_15833.canExploreFrom_of_kDeficientSnapshotCount`: exploration of any
  $\Delta$-temporally connected temporal graph containing at least $\tau(n, k, \Delta)$ snapshots
  that are $k$-edge-deficient with respect to a spanning tree.

## Source correspondence

* Ivan Lahtin and Viktor Zamaraev, *"Exploration of $k$-edge-deficient temporal graphs in linear
  time"*, `arXiv:2605.15833v1`:
  - Section 1.1, `\label{th:k-def-exploration}`: `canExploreFrom_of_kDeficientSnapshotCount` (and
    general tree form `canExploreFrom_of_isTree_kDeficientSnapshotCount`).
  - Section 2.2, `\label{lem:visited-interval}`:
    `exists_agent_visiting_interval`.
  - Section 2.2, `\label{lem:I-covering}`:
    `card_coveringTuples_ge_one_twelfth`, `one_twelfth_le_coveringTuples_ratio`, and
    `coveringTuples_nonempty`.
  - Section 2.3, `\label{lem:tuple-to-exploration}`:
    `exists_temporalWalk_of_biUnion_epochVisitedStates_eq_univ` and
    `canExploreFrom_of_isIntervalCoveringTuple`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_15833

open SimpleGraph

variable {V : Type*}

/-! ### Epoch and Threshold Parameters -/

/-- Number of roundabout steps $t = \lfloor N / (2k) \rfloor$ executed within each epoch on a DFS
tour of length $N$. -/
def roundaboutSteps (N k : ℕ) : ℕ :=
  N / (2 * k)

theorem roundaboutSteps_def (N k : ℕ) :
    roundaboutSteps N k = N / (2 * k) := by rfl

/-- On an even tour length $N = 2 m$, `roundaboutSteps (2 * m) k` simplifies to `m / k`. -/
theorem roundaboutSteps_two_mul (m k : ℕ) :
    roundaboutSteps (2 * m) k = m / k :=
  Nat.mul_div_mul_left m k (by omega)

/-- Number of epochs $\rho = \lceil 18 k \ln(6k) \rceil$ used in the multi-epoch exploration
process. -/
noncomputable def numEpochs (k : ℕ) : ℕ :=
  ⌈18 * (k : ℝ) * Real.log (6 * (k : ℝ))⌉₊

theorem numEpochs_def (k : ℕ) :
    numEpochs k = ⌈18 * (k : ℝ) * Real.log (6 * (k : ℝ))⌉₊ := by rfl

/-- For every positive integer $k$, the epoch count $\lceil 18 k \ln(6k) \rceil$ is strictly
positive. -/
theorem numEpochs_pos {k : ℕ} (hk : 0 < k) : 0 < numEpochs k := by
  rw [numEpochs_def, Nat.ceil_pos]
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog_pos : 0 < Real.log (6 * (k : ℝ)) := Real.log_pos (by linarith)
  positivity

/-- Threshold $\tau(n, k, \Delta) = \lceil 18 k \ln(6k) \rceil (\Delta + n / k)$ on the number of
$k$-edge-deficient snapshots sufficient to explore an $n$-vertex $\Delta$-temporally connected
temporal graph. -/
noncomputable def tauBound (n k Δ : ℕ) : ℝ :=
  (numEpochs k : ℝ) * ((Δ : ℝ) + (n : ℝ) / (k : ℝ))

theorem tauBound_def (n k Δ : ℕ) :
    tauBound n k Δ = (numEpochs k : ℝ) * ((Δ : ℝ) + (n : ℝ) / (k : ℝ)) := by rfl

/-! ### Analytical Exponential Estimate -/

private theorem log_six_lt_eleven_sixths : Real.log 6 < 11 / 6 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hsum : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have h4 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
    have heval : (∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 8 / 3 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  have hpow11 : (8 / 3 : ℝ) ^ 11 ≤ (Real.exp 1) ^ 11 := pow_le_pow_left₀ (by norm_num) hsum 11
  have hnum : (6 : ℝ) ^ 6 < (8 / 3 : ℝ) ^ 11 := by norm_num
  have hexp_eq : (Real.exp 1) ^ 11 = (Real.exp (11 / 6)) ^ 6 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    norm_num
  by_contra! hle
  have hpow_ge : (Real.exp (11 / 6)) ^ 6 ≤ (6 : ℝ) ^ 6 :=
    pow_le_pow_left₀ (Real.exp_nonneg _) hle 6
  linarith

private theorem one_lt_log_six : 1 < Real.log 6 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2)]
  have hquarter : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    have hsq := mul_le_mul hhalf hhalf (by norm_num) (Real.exp_nonneg _)
    rw [← Real.exp_add] at hsq
    norm_num at hsq
    exact hsq
  have hprod : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos 1]

private theorem six_mul_exp_le_eleven_twelfths_numEpochs {k : ℕ} (hk : 0 < k) :
    (6 * (k : ℝ) * (numEpochs k : ℝ)) *
      Real.exp (-(numEpochs k : ℝ) / (6 * (k : ℝ))) ≤ 11 / 12 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h6k_pos : (0 : ℝ) < 6 * (k : ℝ) := by positivity
  have hceil : 18 * (k : ℝ) * Real.log (6 * (k : ℝ)) ≤ (numEpochs k : ℝ) := Nat.le_ceil _
  have hdiv : 3 * Real.log (6 * (k : ℝ)) ≤ (numEpochs k : ℝ) / (6 * (k : ℝ)) := by
    rw [le_div_iff₀ h6k_pos]; linarith
  have hexp_le : Real.exp (-(numEpochs k : ℝ) / (6 * (k : ℝ))) ≤ ((6 * (k : ℝ)) ^ 3)⁻¹ := by
    have hneg : -(numEpochs k : ℝ) / (6 * (k : ℝ)) ≤ -((3 : ℕ) * Real.log (6 * (k : ℝ))) := by
      rw [neg_div]; push_cast; linarith
    calc
      Real.exp (-(numEpochs k : ℝ) / (6 * (k : ℝ)))
        ≤ Real.exp (-((3 : ℕ) * Real.log (6 * (k : ℝ)))) := Real.exp_le_exp.mpr hneg
      _ = (Real.exp ((3 : ℕ) * Real.log (6 * (k : ℝ))))⁻¹ := Real.exp_neg _
      _ = ((Real.exp (Real.log (6 * (k : ℝ)))) ^ 3)⁻¹ := by rw [Real.exp_nat_mul]
      _ = ((6 * (k : ℝ)) ^ 3)⁻¹ := by rw [Real.exp_log h6k_pos]
  have hstep1 :
      (6 * (k : ℝ) * (numEpochs k : ℝ)) * Real.exp (-(numEpochs k : ℝ) / (6 * (k : ℝ))) ≤
        (numEpochs k : ℝ) / (36 * (k : ℝ) ^ 2) := by
    calc
      (6 * (k : ℝ) * (numEpochs k : ℝ)) * Real.exp (-(numEpochs k : ℝ) / (6 * (k : ℝ)))
        ≤ (6 * (k : ℝ) * (numEpochs k : ℝ)) * ((6 * (k : ℝ)) ^ 3)⁻¹ := by gcongr
      _ = (numEpochs k : ℝ) / (36 * (k : ℝ) ^ 2) := by field_simp; ring
  have hr₀_bound : (numEpochs k : ℝ) ≤ 33 * (k : ℝ) ^ 2 := by
    by_cases hk1 : k = 1
    · subst hk1
      have h33 : numEpochs 1 ≤ 33 := by
        rw [numEpochs_def, Nat.ceil_le]; push_cast; simp only [mul_one]
        linarith [log_six_lt_eleven_sixths]
      have hcast : (numEpochs 1 : ℝ) ≤ 33 := by exact_mod_cast h33
      push_cast; linarith
    · have hk2 : 2 ≤ k := by omega
      have hlog_mul : Real.log (6 * (k : ℝ)) = Real.log 6 + Real.log (k : ℝ) :=
        Real.log_mul (by norm_num) (by positivity)
      have hlog_le : Real.log (6 * (k : ℝ)) ≤ (k : ℝ) + 1 := by
        linarith [log_six_lt_eleven_sixths, Real.log_le_sub_one_of_pos hk_pos]
      have hprod_le : 18 * (k : ℝ) * Real.log (6 * (k : ℝ)) ≤
          ((18 * k ^ 2 + 18 * k : ℕ) : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 18 * (k : ℝ))
        push_cast; linarith
      have hr₀_nat : numEpochs k ≤ 18 * k ^ 2 + 18 * k := Nat.ceil_le.mpr hprod_le
      have hr₀_quad : 18 * k ^ 2 + 18 * k ≤ 33 * k ^ 2 := by nlinarith
      exact_mod_cast le_trans hr₀_nat hr₀_quad
  have hstep2 : (numEpochs k : ℝ) / (36 * (k : ℝ) ^ 2) ≤ 11 / 12 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  exact le_trans hstep1 hstep2

/-- For every positive integer $k$ and every integer $r \ge \lceil 18 k \ln(6k) \rceil$,
$6 k r e^{-r / (6k)} \le 11 / 12$. -/
theorem six_mul_exp_le_eleven_twelfths_of_ge_numEpochs {k r : ℕ} (hk : 0 < k)
    (hr : numEpochs k ≤ r) :
    (6 * (k : ℝ) * (r : ℝ)) * Real.exp (-(r : ℝ) / (6 * (k : ℝ))) ≤ 11 / 12 := by
  set r₀ := numEpochs k
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h6k_pos : (0 : ℝ) < 6 * (k : ℝ) := by positivity
  let u₀ : ℝ := (r₀ : ℝ) / (6 * (k : ℝ))
  let u : ℝ := (r : ℝ) / (6 * (k : ℝ))
  have hu₀_ge_one : 1 ≤ u₀ := by
    have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog_ge : Real.log 6 ≤ Real.log (6 * (k : ℝ)) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hceil : 18 * (k : ℝ) * Real.log (6 * (k : ℝ)) ≤ (r₀ : ℝ) := Nat.le_ceil _
    have hr₀_ge : 18 * (k : ℝ) ≤ (r₀ : ℝ) := by nlinarith [one_lt_log_six]
    dsimp [u₀]; rw [le_div_iff₀ h6k_pos]; linarith
  have hu₀_pos : 0 < u₀ := lt_of_lt_of_le zero_lt_one hu₀_ge_one
  have hu₀_le_u : u₀ ≤ u := by dsimp [u₀, u]; gcongr
  have hratio : u / u₀ ≤ Real.exp (u - u₀) := by
    have hsplit : u / u₀ = 1 + (u - u₀) / u₀ := by field_simp; ring
    linarith [div_le_self (by linarith : 0 ≤ u - u₀) hu₀_ge_one, Real.add_one_le_exp (u - u₀)]
  have hmono_u : u * Real.exp (-u) ≤ u₀ * Real.exp (-u₀) := by
    have hmul := mul_le_mul_of_nonneg_right hratio
      (by positivity : 0 ≤ u₀ * Real.exp (-u))
    have hlhs : (u / u₀) * (u₀ * Real.exp (-u)) = u * Real.exp (-u) := by field_simp
    have hrhs : Real.exp (u - u₀) * (u₀ * Real.exp (-u)) = u₀ * Real.exp (-u₀) := by
      calc
        Real.exp (u - u₀) * (u₀ * Real.exp (-u))
          = u₀ * (Real.exp (u - u₀) * Real.exp (-u)) := by ring
        _ = u₀ * Real.exp ((u - u₀) + (-u)) := by rw [← Real.exp_add]
        _ = u₀ * Real.exp (-u₀) := by ring_nf
    linarith
  have hrewrite : ∀ x : ℕ,
      (6 * (k : ℝ) * (x : ℝ)) * Real.exp (-(x : ℝ) / (6 * (k : ℝ))) =
        (6 * (k : ℝ)) ^ 2 * (((x : ℝ) / (6 * (k : ℝ))) *
          Real.exp (-((x : ℝ) / (6 * (k : ℝ))))) := by
    intro x
    rw [neg_div (6 * (k : ℝ)) (x : ℝ)]
    field_simp
  calc
    (6 * (k : ℝ) * (r : ℝ)) * Real.exp (-(r : ℝ) / (6 * (k : ℝ)))
      = (6 * (k : ℝ)) ^ 2 * (u * Real.exp (-u)) := hrewrite r
    _ ≤ (6 * (k : ℝ)) ^ 2 * (u₀ * Real.exp (-u₀)) :=
      mul_le_mul_of_nonneg_left hmono_u (by positivity)
    _ = (6 * (k : ℝ) * (r₀ : ℝ)) * Real.exp (-(r₀ : ℝ) / (6 * (k : ℝ))) :=
      (hrewrite r₀).symm
    _ ≤ 11 / 12 := six_mul_exp_le_eleven_twelfths_numEpochs hk

/-! ### Multi-Epoch Timeline Partition -/

/-- A partition of a prefix of the timeline of `G` into `ρ` disjoint consecutive epochs, where
epoch `j` spans `[epochStart j, epochEnd j)`, begins with a repositioning part of length `Δ`, and
contains `t` strictly increasing selected snapshots `roundaboutSnaps j` in its roundabout part
`[epochStart j + Δ, epochEnd j)`. -/
structure MultiEpochPartition (G : TemporalGraph V) (Δ t ρ : ℕ) where
  /-- Inclusive start index of epoch `j`. -/
  epochStart : Fin ρ → ℕ
  /-- Exclusive end index of epoch `j`. -/
  epochEnd : Fin ρ → ℕ
  /-- Each epoch is wide enough to accommodate its `Δ`-step repositioning window. -/
  reposition_le : ∀ j : Fin ρ, epochStart j + Δ ≤ epochEnd j
  /-- Earlier epochs end before or at the start of later epochs. -/
  epochEnd_le_next : ∀ {j₁ j₂ : Fin ρ}, j₁ < j₂ → epochEnd j₁ ≤ epochStart j₂
  /-- Every epoch lies within `[0, G.lifetime)`. -/
  epochEnd_le_lifetime : ∀ j : Fin ρ, epochEnd j ≤ G.lifetime
  /-- The `t` snapshots selected for the roundabout process in epoch `j`. -/
  roundaboutSnaps : Fin ρ → Fin t → Fin G.lifetime
  /-- The `t` roundabout snapshots in epoch `j` occur at strictly increasing timestamps. -/
  roundaboutSnaps_strictMono : ∀ j : Fin ρ, StrictMono (roundaboutSnaps j)
  /-- Every roundabout snapshot in epoch `j` lies at or after `epochStart j + Δ`. -/
  roundaboutSnaps_ge : ∀ (j : Fin ρ) (s : Fin t),
    epochStart j + Δ ≤ (roundaboutSnaps j s).1
  /-- Every roundabout snapshot in epoch `j` lies strictly before `epochEnd j`. -/
  roundaboutSnaps_lt : ∀ (j : Fin ρ) (s : Fin t),
    (roundaboutSnaps j s).1 < epochEnd j

/-- Greedy left-to-right construction of a `MultiEpochPartition`: if `G` contains at least
`ρ * (Δ + t)` snapshots that are $k$-edge-deficient with respect to `T`, then the timeline of `G`
admits `ρ` disjoint epochs whose selected roundabout snapshots are all $k$-edge-deficient with
respect to `T`. -/
theorem exists_multiEpochPartition_of_kDeficientSnapshotCount
    {G : TemporalGraph V} {Δ t ρ k : ℕ} {T : SimpleGraph V}
    (hcount : ρ * (Δ + t) ≤ G.kDeficientSnapshotCount k T) :
    ∃ E : MultiEpochPartition G Δ t ρ,
      ∀ (j : Fin ρ) (s : Fin t),
        IsKEdgeDeficientSnapshot k T (G.snapshot (E.roundaboutSnaps j s)) := by
  classical
  induction ρ generalizing G with
  | zero =>
    exact ⟨⟨Fin.elim0, Fin.elim0, fun j => j.elim0, fun {j₁ _} _ => j₁.elim0,
      fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0⟩, fun j => j.elim0⟩
  | succ ρ ih =>
    have hL : (ρ + 1) * (Δ + t) ≤ G.lifetime :=
      le_trans hcount (G.kDeficientSnapshotCount_le_lifetime k T)
    have hΔ_le : Δ ≤ G.lifetime := by
      have : Δ + t ≤ (ρ + 1) * (Δ + t) := Nat.le_mul_of_pos_left (Δ + t) (by omega)
      omega
    let D := G.kDeficientSnapshotSet k T
    have hD_card : (ρ + 1) * (Δ + t) ≤ D.card := by rwa [← G.kDeficientSnapshotCount_def k T]
    let D_pre := D.filter (fun x : Fin G.lifetime => x.1 < Δ)
    let D_post := D.filter (fun x : Fin G.lifetime => ¬ x.1 < Δ)
    have hD_part : D_pre.card + D_post.card = D.card := Finset.card_filter_add_card_filter_not _
    have hD_pre_le : D_pre.card ≤ Δ := by
      have himg : D_pre.image Fin.val ⊆ Finset.range Δ := fun m hm => by
        rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      rw [← Finset.card_image_of_injective D_pre Fin.val_injective]
      exact le_trans (Finset.card_le_card himg) (by simp)
    have ht_le_post : t + ρ * (Δ + t) ≤ D_post.card := by
      have : (ρ + 1) * (Δ + t) = Δ + t + ρ * (Δ + t) := by ring
      omega
    let iso := D_post.orderIsoOfFin rfl
    let τ₀ : Fin t → Fin G.lifetime := fun s => (iso ⟨s.1, lt_of_lt_of_le s.2 (by omega)⟩).1
    have hτ₀_mono : StrictMono τ₀ := fun s₁ s₂ hs =>
      Subtype.coe_lt_coe.mpr
        (iso.strictMono (show (⟨s₁.1, _⟩ : Fin D_post.card) < ⟨s₂.1, _⟩ from hs))
    have hτ₀_mem : ∀ s : Fin t, τ₀ s ∈ D_post :=
      fun s => (iso ⟨s.1, lt_of_lt_of_le s.2 (by omega)⟩).2
    have hτ₀_ge : ∀ s : Fin t, Δ ≤ (τ₀ s).1 := fun s =>
      not_lt.mp (Finset.mem_filter.mp (hτ₀_mem s)).2
    have hτ₀_def : ∀ s : Fin t, IsKEdgeDeficientSnapshot k T (G.snapshot (τ₀ s)) := fun s =>
      (G.mem_kDeficientSnapshotSet_iff k T (τ₀ s)).mp (Finset.mem_filter.mp (hτ₀_mem s)).1
    have hex_b₀ : ∃ b₀ : ℕ, Δ ≤ b₀ ∧ b₀ ≤ G.lifetime ∧ (∀ s : Fin t, (τ₀ s).1 < b₀) ∧
        (D.filter (fun x : Fin G.lifetime => x.1 < b₀)).card ≤ Δ + t := by
      by_cases ht0 : t = 0
      · exact ⟨Δ, le_refl Δ, hΔ_le, fun s => Fin.elim0 (ht0 ▸ s),
          le_trans hD_pre_le (Nat.le_add_right Δ t)⟩
      · let lastIdx : Fin t := ⟨t - 1, Nat.sub_lt (Nat.pos_of_ne_zero ht0) Nat.one_pos⟩
        let b₀ : ℕ := (τ₀ lastIdx).1 + 1
        have hb₀_gt : ∀ s : Fin t, (τ₀ s).1 < b₀ := fun s => by
          have hle : (τ₀ s).1 ≤ (τ₀ lastIdx).1 := hτ₀_mono.monotone (show s.1 ≤ t - 1 by omega)
          change (τ₀ s).1 < (τ₀ lastIdx).1 + 1; omega
        have hpost_sub : D_post.filter (fun x : Fin G.lifetime => x.1 < b₀) ⊆
            Finset.univ.image τ₀ := fun x hx => by
          rcases Finset.mem_filter.mp hx with ⟨hx_post, hx_lt⟩
          let idx : Fin D_post.card := iso.symm ⟨x, hx_post⟩
          have hidx_eq : (iso idx).1 = x := by simp [idx]
          have hsub_le : iso idx ≤ iso ⟨lastIdx.1, lt_of_lt_of_le lastIdx.2 (by omega)⟩ :=
            Subtype.coe_le_coe.mp (by rw [hidx_eq]; change x.1 ≤ (τ₀ lastIdx).1; omega)
          have hidx_le : idx.1 ≤ t - 1 := iso.le_iff_le.mp hsub_le
          exact Finset.mem_image.mpr ⟨⟨idx.1, by omega⟩, Finset.mem_univ _, hidx_eq⟩
        have hpost_card : (D_post.filter (fun x : Fin G.lifetime => x.1 < b₀)).card ≤ t :=
          le_trans (Finset.card_le_card hpost_sub)
            (le_trans Finset.card_image_le (by simp))
        have hD_sub : D.filter (fun x : Fin G.lifetime => x.1 < b₀) ⊆
            D_pre ∪ D_post.filter (fun x : Fin G.lifetime => x.1 < b₀) := fun x hx => by
          rcases Finset.mem_filter.mp hx with ⟨hxD, hxb₀⟩
          by_cases hxΔ : x.1 < Δ
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxD, hxΔ⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxD, hxΔ⟩, hxb₀⟩)
        exact ⟨b₀, le_trans (hτ₀_ge lastIdx) (Nat.le_succ _), (τ₀ lastIdx).2, hb₀_gt,
          le_trans (Finset.card_le_card hD_sub)
            (le_trans (Finset.card_union_le _ _) (Nat.add_le_add hD_pre_le hpost_card))⟩
    obtain ⟨b₀, hb₀_ge, hb₀_le, hb₀_gt, hD_b₀_le⟩ := hex_b₀
    let G' := G.window b₀ (G.lifetime - b₀) (by omega)
    have hG'_count : ρ * (Δ + t) ≤ G'.kDeficientSnapshotCount k T := by
      let D_rem := D.filter (fun x : Fin G.lifetime => ¬ x.1 < b₀)
      have hpart_b₀ :
          (D.filter (fun x : Fin G.lifetime => x.1 < b₀)).card + D_rem.card = D.card :=
        Finset.card_filter_add_card_filter_not _
      have hD_rem_ge : ρ * (Δ + t) ≤ D_rem.card := by
        have : (ρ + 1) * (Δ + t) = Δ + t + ρ * (Δ + t) := by ring
        omega
      let shift (x : {x // x ∈ D_rem}) : Fin G'.lifetime :=
        ⟨x.1.1 - b₀, by
          rw [TemporalGraph.window_lifetime]
          have := x.1.2; have := not_lt.mp (Finset.mem_filter.mp x.2).2; omega⟩
      have hshift_inj : Function.Injective shift := fun x y hxy => by
        have hx_ge := not_lt.mp (Finset.mem_filter.mp x.2).2
        have hy_ge := not_lt.mp (Finset.mem_filter.mp y.2).2
        have hval : x.1.1 - b₀ = y.1.1 - b₀ := congrArg Fin.val hxy
        exact Subtype.ext (Fin.ext (by omega))
      have hshift_sub : D_rem.attach.image shift ⊆ G'.kDeficientSnapshotSet k T := fun y hy => by
        rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
        rw [G'.mem_kDeficientSnapshotSet_iff]
        have hx_ge := not_lt.mp (Finset.mem_filter.mp x.2).2
        have hx_def := (G.mem_kDeficientSnapshotSet_iff k T x.1).mp (Finset.mem_filter.mp x.2).1
        have hidx : (⟨b₀ + (x.1.1 - b₀), by have := x.1.2; omega⟩ : Fin G.lifetime) = x.1 :=
          Fin.ext (by dsimp; omega)
        change IsKEdgeDeficientSnapshot k T (G.snapshot ⟨b₀ + (x.1.1 - b₀), _⟩)
        rwa [hidx]
      rw [G'.kDeficientSnapshotCount_def]
      calc
        ρ * (Δ + t) ≤ D_rem.card := hD_rem_ge
        _ = (D_rem.attach.image shift).card := by
          rw [Finset.card_image_of_injective _ hshift_inj, Finset.card_attach]
        _ ≤ (G'.kDeficientSnapshotSet k T).card := Finset.card_le_card hshift_sub
    obtain ⟨E', hE'_def⟩ := ih hG'_count
    let liftSnap (j : Fin ρ) (s : Fin t) : Fin G.lifetime :=
      ⟨b₀ + (E'.roundaboutSnaps j s).1, by
        have hs_lt : (E'.roundaboutSnaps j s).1 < G.lifetime - b₀ := by
          simpa [G'] using (E'.roundaboutSnaps j s).2
        omega⟩
    refine ⟨{
      epochStart := Fin.cases 0 (fun j => b₀ + E'.epochStart j)
      epochEnd := Fin.cases b₀ (fun j => b₀ + E'.epochEnd j)
      reposition_le := fun j => by
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · simpa using hb₀_ge
        · simp only [Fin.cases_succ]; have := E'.reposition_le j'; omega
      epochEnd_le_next := fun {j₁ j₂} hj => by
        rcases Fin.eq_zero_or_eq_succ j₁ with rfl | ⟨j₁', rfl⟩
        · rcases Fin.eq_zero_or_eq_succ j₂ with rfl | ⟨j₂', rfl⟩
          · exact (lt_irrefl _ hj).elim
          · simp only [Fin.cases_zero, Fin.cases_succ]; omega
        · rcases Fin.eq_zero_or_eq_succ j₂ with rfl | ⟨j₂', rfl⟩
          · exact (Nat.not_lt_zero _ hj).elim
          · simp only [Fin.cases_succ]
            have := E'.epochEnd_le_next (Fin.succ_lt_succ_iff.mp hj); omega
      epochEnd_le_lifetime := fun j => by
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact hb₀_le
        · simp only [Fin.cases_succ]
          have hle' : E'.epochEnd j' ≤ G.lifetime - b₀ := E'.epochEnd_le_lifetime j'
          omega
      roundaboutSnaps := Fin.cases τ₀ liftSnap
      roundaboutSnaps_strictMono := fun j => by
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · simpa using hτ₀_mono
        · intro s₁ s₂ hs
          simp only [Fin.cases_succ]
          have hlt : (E'.roundaboutSnaps j' s₁).1 < (E'.roundaboutSnaps j' s₂).1 :=
            E'.roundaboutSnaps_strictMono j' hs
          change b₀ + (E'.roundaboutSnaps j' s₁).1 < b₀ + (E'.roundaboutSnaps j' s₂).1
          omega
      roundaboutSnaps_ge := fun j s => by
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · simpa using hτ₀_ge s
        · simp only [Fin.cases_succ, liftSnap]; have := E'.roundaboutSnaps_ge j' s; omega
      roundaboutSnaps_lt := fun j s => by
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · simpa using hb₀_gt s
        · simp only [Fin.cases_succ, liftSnap]; have := E'.roundaboutSnaps_lt j' s; omega
    }, fun j s => ?_⟩
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simpa using hτ₀_def s
    · simp only [Fin.cases_succ]
      exact hE'_def j' s

/-! ### Multi-Epoch Active Agents and Common Refinement Intervals -/

section MultiEpochRefinement

variable {G : TemporalGraph V} {Δ t ρ N : ℕ} {T : SimpleGraph V}

/-- The snapshot sequence fed to the roundabout exploration process during epoch `j`: step `s < t`
uses `G.snapshot (E.roundaboutSnaps j ⟨s, hs⟩)`. -/
def epochSnap (E : MultiEpochPartition G Δ t ρ) (j : Fin ρ) (s : ℕ) : SimpleGraph V :=
  if hs : s < t then G.snapshot (E.roundaboutSnaps j ⟨s, hs⟩) else ⊥

theorem epochSnap_def (E : MultiEpochPartition G Δ t ρ) (j : Fin ρ) (s : ℕ) :
    epochSnap E j s =
      if hs : s < t then G.snapshot (E.roundaboutSnaps j ⟨s, hs⟩) else ⊥ := by rfl

@[simp]
theorem epochSnap_of_lt (E : MultiEpochPartition G Δ t ρ) (j : Fin ρ) {s : ℕ} (hs : s < t) :
    epochSnap E j s = G.snapshot (E.roundaboutSnaps j ⟨s, hs⟩) := by
  simp [epochSnap, hs]

/-- Set $S^{(j)}$ of initial states of virtual agents remaining active after $t$ roundabout steps
in epoch $j$. -/
noncomputable def epochActiveSet (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N)
    (j : Fin ρ) : Finset (Fin N) :=
  activeAgents tour (epochSnap E j) t

theorem epochActiveSet_def (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N) (j : Fin ρ) :
    epochActiveSet E tour j = activeAgents tour (epochSnap E j) t := by rfl

/-- In every epoch `j`, at least one virtual agent remains active at the end of the roundabout
part. -/
theorem epochActiveSet_nonempty (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N)
    (j : Fin ρ) : (epochActiveSet E tour j).Nonempty :=
  activeAgents_nonempty tour (epochSnap E j) t

/-- When $t = \lfloor N / (2k) \rfloor$ and all roundabout snapshots in epoch $j$ are
$k$-edge-deficient with respect to $T$, at most $6k$ agents remain active in $S^{(j)}$. -/
theorem card_epochActiveSet_le_six_mul {k : ℕ} (E : MultiEpochPartition G Δ t ρ)
    (tour : DFSTour T N) {j : Fin ρ} (hk : 0 < k) (ht : t = roundaboutSteps N k)
    (hdef : ∀ s : Fin t, IsKEdgeDeficientSnapshot k T (G.snapshot (E.roundaboutSnaps j s))) :
    (epochActiveSet E tour j).card ≤ 6 * k := by
  let snap := epochSnap E j
  change (activeAgents tour snap t).card ≤ 6 * k
  rw [ht, roundaboutSteps_def]
  apply card_activeAgents_le_six_mul tour snap hk
  intro s hs
  have hs_t : s < t := by rwa [ht, roundaboutSteps_def]
  dsimp [snap]
  rw [epochSnap_of_lt E j hs_t]
  exact hdef ⟨s, hs_t⟩

/-- Set of DFS tour states visited by the virtual agent starting from state `i` during the `t`
roundabout steps of epoch `j`. -/
noncomputable def epochVisitedStates (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N)
    (j : Fin ρ) (i : Fin N) : Finset (Fin N) :=
  visitedStates tour (epochSnap E j) i t

theorem epochVisitedStates_def (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N)
    (j : Fin ρ) (i : Fin N) :
    epochVisitedStates E tour j i = visitedStates tour (epochSnap E j) i t := by rfl

/-- Within each epoch `j`, the visited state sets of active agents in $S^{(j)}$ cover the entire
DFS tour `Fin N`. -/
theorem biUnion_epochVisitedStates (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N)
    (j : Fin ρ) :
    (epochActiveSet E tour j).biUnion (epochVisitedStates E tour j) = Finset.univ :=
  biUnion_visitedStates_activeAgents tour (epochSnap E j) t

/-- Common refinement boundary set $M = \bigcup_{j \in [\rho]} S^{(j)}$ of active initial states
across all $\rho$ epochs. -/
noncomputable def refinementSet (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N) :
    Finset (Fin N) :=
  Finset.univ.biUnion (epochActiveSet E tour)

theorem refinementSet_def (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N) :
    refinementSet E tour = Finset.univ.biUnion (epochActiveSet E tour) := by rfl

@[simp]
theorem mem_refinementSet_iff (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N)
    (x : Fin N) :
    x ∈ refinementSet E tour ↔ ∃ j : Fin ρ, x ∈ epochActiveSet E tour j := by
  simp [refinementSet]

theorem epochActiveSet_subset_refinementSet (E : MultiEpochPartition G Δ t ρ)
    (tour : DFSTour T N) (j : Fin ρ) :
    epochActiveSet E tour j ⊆ refinementSet E tour :=
  Finset.subset_biUnion_of_mem (epochActiveSet E tour) (Finset.mem_univ j)

/-- Family $\mathcal{I} = \{[m_1, m_2)_\circlearrowright, \dots, [m_d, m_1)_\circlearrowright\}$
of right-open circular intervals induced by sorting $M = \bigcup_{j \in [\rho]} S^{(j)}$ in
increasing order. -/
noncomputable def refinementIntervals (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N) :
    Finset (Finset (Fin N)) :=
  let M := refinementSet E tour
  let m := M.orderIsoOfFin rfl
  Finset.univ.image (fun ℓ : Fin M.card => cico (m ℓ).1 (m (nextState ℓ)).1)

theorem refinementIntervals_def (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N) :
    refinementIntervals E tour =
      let M := refinementSet E tour
      let m := M.orderIsoOfFin rfl
      Finset.univ.image (fun ℓ : Fin M.card => cico (m ℓ).1 (m (nextState ℓ)).1) := by rfl

/-- The number of intervals in $\mathcal{I}$ is at most $|M|$. -/
theorem card_refinementIntervals_le (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N) :
    (refinementIntervals E tour).card ≤ (refinementSet E tour).card := by
  rw [refinementIntervals_def]
  exact le_trans Finset.card_image_le (by simp)

private theorem ne_nextState_of_two_le_card {m : ℕ} (hm : 2 ≤ m) (ℓ : Fin m) :
    (ℓ : Fin m) ≠ nextState ℓ := by
  intro heq
  have hval : ℓ.1 = (ℓ.1 + 1) % m := by simpa [nextState_val] using congrArg Fin.val heq
  have hlt : ℓ.1 < m := ℓ.2
  by_cases hlast : ℓ.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hlast] at hval; omega
  · have hsum : ℓ.1 + 1 = m := by omega
    rw [hsum, Nat.mod_self] at hval; omega

private theorem eq_left_of_mem_cico_orderIso {K : Finset (Fin N)}
    (hK : 2 ≤ K.card) (iso : Fin K.card ≃o K) (ℓ : Fin K.card)
    {x : Fin N} (hxK : x ∈ K) (hx_cico : x ∈ cico (iso ℓ).1 (iso (nextState ℓ)).1) :
    x = (iso ℓ).1 := by
  let k : Fin K.card := iso.symm ⟨x, hxK⟩
  have hk_eq : (iso k).1 = x := by simp [k]
  rw [cico_def] at hx_cico
  rcases Finset.mem_sdiff.mp hx_cico with ⟨hx_cicc, hx_ne⟩
  rw [Finset.mem_singleton] at hx_ne
  have hk_ne_next : k ≠ nextState ℓ := fun h => hx_ne (by rw [← hk_eq, h])
  have hℓ_lt : ℓ.1 < K.card := ℓ.2
  have hk_lt : k.1 < K.card := k.2
  rw [cicc_def] at hx_cicc
  by_cases hlast : ℓ.1 + 1 < K.card
  · have hnext_val : (nextState ℓ).1 = ℓ.1 + 1 := by
      rw [nextState_val]; exact Nat.mod_eq_of_lt hlast
    have hℓ_lt_next : ℓ < nextState ℓ := by change ℓ.1 < (nextState ℓ).1; omega
    have hiso_le : (iso ℓ).1.1 ≤ (iso (nextState ℓ)).1.1 :=
      le_of_lt (Subtype.coe_lt_coe.mpr (iso.strictMono hℓ_lt_next))
    split_ifs at hx_cicc
    rw [Finset.mem_filter, ← hk_eq] at hx_cicc
    have hk_ge : ℓ.1 ≤ k.1 := iso.le_iff_le.mp (Subtype.coe_le_coe.mp hx_cicc.2.1)
    have hk_le : k.1 ≤ (nextState ℓ).1 := iso.le_iff_le.mp (Subtype.coe_le_coe.mp hx_cicc.2.2)
    have hk_ne_val : k.1 ≠ (nextState ℓ).1 := fun hv => hk_ne_next (Fin.ext hv)
    have hk_eq_ℓ : k = ℓ := Fin.ext (by omega)
    rw [← hk_eq, hk_eq_ℓ]
  · have hnext0 : nextState ℓ = ⟨0, by omega⟩ := by
      ext; rw [nextState_val]; dsimp
      have hsum : ℓ.1 + 1 = K.card := by omega
      rw [hsum, Nat.mod_self]
    have hnext_lt_ℓ : nextState ℓ < ℓ := by rw [hnext0]; change 0 < ℓ.1; omega
    have hiso_gt : ¬ ((iso ℓ).1.1 ≤ (iso (nextState ℓ)).1.1) :=
      not_le_of_gt (Subtype.coe_lt_coe.mpr (iso.strictMono hnext_lt_ℓ))
    split_ifs at hx_cicc
    rw [Finset.mem_filter, ← hk_eq] at hx_cicc
    rcases hx_cicc.2 with hle₁ | hle₂
    · have hk_ge : ℓ.1 ≤ k.1 := iso.le_iff_le.mp (Subtype.coe_le_coe.mp hle₁)
      have hk_eq_ℓ : k = ℓ := Fin.ext (by omega)
      rw [← hk_eq, hk_eq_ℓ]
    · have hk_le : k ≤ nextState ℓ := iso.le_iff_le.mp (Subtype.coe_le_coe.mp hle₂)
      have hk0 : k = nextState ℓ := by
        ext; rw [hnext0] at hk_le ⊢; change k.1 = 0; change k.1 ≤ 0 at hk_le; omega
      exact (hk_ne_next hk0).elim

/-- For every epoch `j` and every interval $I \in \mathcal{I}$ of the common refinement, there
exists an active agent $s \in S^{(j)}$ whose visited state set in epoch `j` contains all of $I$. -/
theorem exists_agent_visiting_interval (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N)
    (j : Fin ρ) {I : Finset (Fin N)} (hI : I ∈ refinementIntervals E tour) :
    ∃ s ∈ epochActiveSet E tour j, I ⊆ epochVisitedStates E tour j s := by
  let S := epochActiveSet E tour j
  let M := refinementSet E tour
  have hSM : S ⊆ M := epochActiveSet_subset_refinementSet E tour j
  have hS_ne : S.Nonempty := epochActiveSet_nonempty E tour j
  by_cases hS2 : 2 ≤ S.card
  · have hM2 : 2 ≤ M.card := le_trans hS2 (Finset.card_le_card hSM)
    let m := M.orderIsoOfFin rfl
    rcases Finset.mem_image.mp hI with ⟨ℓ, _, rfl⟩
    let a := (m ℓ).1
    let b := (m (nextState ℓ)).1
    let sIso := S.orderIsoOfFin rfl
    obtain ⟨idx, ha_cico⟩ := exists_mem_cico_of_sorted hS2 sIso a
    let p := (sIso idx).1
    let q := (sIso (nextState idx)).1
    have hpS : p ∈ S := (sIso idx).2
    have hqS : q ∈ S := (sIso (nextState idx)).2
    have hpq : p ≠ q := fun hpq_eq =>
      ne_nextState_of_two_le_card hS2 idx (sIso.injective (Subtype.ext hpq_eq))
    have ha_ne_q : a ≠ q := by
      have ha_sdiff := ha_cico
      rw [cico_def] at ha_sdiff
      simpa using (Finset.mem_sdiff.mp ha_sdiff).2
    have hqa : q ∉ cico p a := by
      rw [mem_cico_iff_cdist_lt]
      exact not_lt_of_ge (le_of_lt (mem_cico_iff_cdist_lt.mp ha_cico))
    have hqab : q ∉ cico a b := fun hq_mem =>
      ha_ne_q (eq_left_of_mem_cico_orderIso hM2 m ℓ (hSM hqS) hq_mem).symm
    have hpab : p = a ∨ p ∉ cico a b := by
      by_cases hpa_eq : p = a
      · exact Or.inl hpa_eq
      · exact Or.inr fun hp_mem => hpa_eq (eq_left_of_mem_cico_orderIso hM2 m ℓ (hSM hpS) hp_mem)
    have hsub_cico : cico a b ⊆ cico p q := cico_subset_cico_of_between hpq hqa hqab hpab
    have hgap : ∀ r ∈ S, r ∈ cico p q → r = p :=
      fun r hrS hr_cico => eq_left_of_mem_cico_orderIso hS2 sIso idx hrS hr_cico
    exact ⟨p, hpS, Finset.Subset.trans hsub_cico
      (cico_subset_visitedStates_of_disjoint_activeAgents tour (epochSnap E j) t hpS hgap)⟩
  · have hS1 : S.card = 1 := by have := Finset.card_pos.mpr hS_ne; omega
    rcases Finset.card_eq_one.mp hS1 with ⟨s, hs_eq⟩
    have huniv : epochVisitedStates E tour j s = Finset.univ := by
      have hcov := biUnion_epochVisitedStates E tour j
      change S.biUnion (epochVisitedStates E tour j) = Finset.univ at hcov
      simpa [hs_eq] using hcov
    exact ⟨s, by simp [S, hs_eq], by rw [huniv]; exact Finset.subset_univ _⟩

/-! ### Covering Tuples Across Epochs -/

/-- Cartesian product $S^{(1)} \times \dots \times S^{(\rho)}$ of active initial state sets across
all $\rho$ epochs. -/
noncomputable def allActiveTuples (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N) :
    Finset (Fin ρ → Fin N) :=
  Fintype.piFinset (epochActiveSet E tour)

theorem allActiveTuples_def (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N) :
    allActiveTuples E tour = Fintype.piFinset (epochActiveSet E tour) := by rfl

@[simp]
theorem mem_allActiveTuples_iff (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N)
    (tup : Fin ρ → Fin N) :
    tup ∈ allActiveTuples E tour ↔ ∀ j : Fin ρ, tup j ∈ epochActiveSet E tour j := by
  simp [allActiveTuples]

theorem card_allActiveTuples (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N) :
    (allActiveTuples E tour).card = ∏ j : Fin ρ, (epochActiveSet E tour j).card :=
  Fintype.card_piFinset _

theorem allActiveTuples_nonempty (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N) :
    (allActiveTuples E tour).Nonempty := by
  rw [← Finset.card_pos, card_allActiveTuples]
  exact Finset.prod_pos fun j _ => Finset.card_pos.mpr (epochActiveSet_nonempty E tour j)

/-- A tuple `(s_1, ..., s_ρ)` is $I$-missing if in every epoch `j`, the agent starting at `s_j`
fails to cover all of `I`. -/
def IsIntervalMissingTuple (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N)
    (I : Finset (Fin N)) (tup : Fin ρ → Fin N) : Prop :=
  ∀ j : Fin ρ, ¬ (I ⊆ epochVisitedStates E tour j (tup j))

@[simp]
theorem isIntervalMissingTuple_iff (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N)
    (I : Finset (Fin N)) (tup : Fin ρ → Fin N) :
    IsIntervalMissingTuple E tour I tup ↔
      ∀ j : Fin ρ, ¬ (I ⊆ epochVisitedStates E tour j (tup j)) := by rfl

/-- A tuple `(s_1, ..., s_ρ)` is $I$-covering if it is not $I$-missing, i.e., in at least one
epoch `j` the agent starting at `s_j` visits the entire interval `I`. -/
def IsIntervalCoveringTuple (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N)
    (I : Finset (Fin N)) (tup : Fin ρ → Fin N) : Prop :=
  ¬ IsIntervalMissingTuple E tour I tup

theorem isIntervalCoveringTuple_def (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N)
    (I : Finset (Fin N)) (tup : Fin ρ → Fin N) :
    IsIntervalCoveringTuple E tour I tup = ¬ IsIntervalMissingTuple E tour I tup := by rfl

@[simp]
theorem isIntervalCoveringTuple_iff (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N)
    (I : Finset (Fin N)) (tup : Fin ρ → Fin N) :
    IsIntervalCoveringTuple E tour I tup ↔
      ∃ j : Fin ρ, I ⊆ epochVisitedStates E tour j (tup j) := by
  simp [IsIntervalCoveringTuple, IsIntervalMissingTuple]

/-- Subset of tuples in $S^{(1)} \times \dots \times S^{(\rho)}$ that are $I$-covering for every
interval $I \in \mathcal{I}$. -/
noncomputable def coveringTuples (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N) :
    Finset (Fin ρ → Fin N) := by
  classical
  exact (allActiveTuples E tour).filter fun tup =>
    ∀ I ∈ refinementIntervals E tour, IsIntervalCoveringTuple E tour I tup

@[simp]
theorem mem_coveringTuples_iff (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N)
    (tup : Fin ρ → Fin N) :
    tup ∈ coveringTuples E tour ↔
      tup ∈ allActiveTuples E tour ∧
        ∀ I ∈ refinementIntervals E tour, IsIntervalCoveringTuple E tour I tup := by
  classical
  simp [coveringTuples]

/-- At least $1/12$ of all tuples in $S^{(1)} \times \dots \times S^{(\rho)}$ are $I$-covering for
every $I \in \mathcal{I}$ (natural-number cardinality form:
$|S^{(1)} \times \dots \times S^{(\rho)}| \le 12 \cdot |\mathrm{coveringTuples}|$). -/
theorem card_coveringTuples_ge_one_twelfth {k : ℕ}
    (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N)
    (hk : 0 < k) (ht : t = roundaboutSteps N k) (hρ : numEpochs k ≤ ρ)
    (hdef : ∀ (j : Fin ρ) (s : Fin t),
      IsKEdgeDeficientSnapshot k T (G.snapshot (E.roundaboutSnaps j s))) :
    (allActiveTuples E tour).card ≤ 12 * (coveringTuples E tour).card := by
  classical
  let All := allActiveTuples E tour
  let Cov := coveringTuples E tour
  let Bad := All.filter fun tup =>
    ¬ ∀ I ∈ refinementIntervals E tour, IsIntervalCoveringTuple E tour I tup
  have hpart : Cov.card + Bad.card = All.card :=
    Finset.card_filter_add_card_filter_not _
  let F (I : Finset (Fin N)) := All.filter (IsIntervalMissingTuple E tour I)
  have hBad_sub : Bad ⊆ (refinementIntervals E tour).biUnion F := fun tup htup => by
    rcases Finset.mem_filter.mp htup with ⟨htup_all, hnot_all⟩
    push Not at hnot_all
    rcases hnot_all with ⟨I, hI, hnot_cov⟩
    exact Finset.mem_biUnion.mpr
      ⟨I, hI, Finset.mem_filter.mpr ⟨htup_all, not_not.mp hnot_cov⟩⟩
  have hF_card : ∀ I ∈ refinementIntervals E tour,
      (F I).card ≤ ∏ j : Fin ρ, ((epochActiveSet E tour j).card - 1) := by
    intro I hI
    choose g hg_mem hg_cov using fun j : Fin ρ => exists_agent_visiting_interval E tour j hI
    have hsub : F I ⊆ Fintype.piFinset (fun j => (epochActiveSet E tour j).erase (g j)) :=
      fun tup htup => by
        rcases Finset.mem_filter.mp htup with ⟨htup_all, hmiss⟩
        rw [Fintype.mem_piFinset]
        intro j
        exact Finset.mem_erase.mpr
          ⟨fun heq => hmiss j (heq ▸ hg_cov j), (mem_allActiveTuples_iff E tour tup).mp htup_all j⟩
    calc
      (F I).card
        ≤ (Fintype.piFinset (fun j => (epochActiveSet E tour j).erase (g j))).card :=
          Finset.card_le_card hsub
      _ = ∏ j : Fin ρ, ((epochActiveSet E tour j).card - 1) := by
          rw [Fintype.card_piFinset]
          exact Finset.prod_congr rfl fun j _ => Finset.card_erase_of_mem (hg_mem j)
  have hBad_le :
      Bad.card ≤ (refinementIntervals E tour).card *
        ∏ j : Fin ρ, ((epochActiveSet E tour j).card - 1) := by
    calc
      Bad.card ≤ ((refinementIntervals E tour).biUnion F).card := Finset.card_le_card hBad_sub
      _ ≤ ∑ I ∈ refinementIntervals E tour, (F I).card := Finset.card_biUnion_le
      _ ≤ ∑ _I ∈ refinementIntervals E tour,
            ∏ j : Fin ρ, ((epochActiveSet E tour j).card - 1) := Finset.sum_le_sum hF_card
      _ = (refinementIntervals E tour).card *
            ∏ j : Fin ρ, ((epochActiveSet E tour j).card - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
  by_cases hex1 : ∃ j₀ : Fin ρ, (epochActiveSet E tour j₀).card = 1
  · rcases hex1 with ⟨j₀, hj₀⟩
    have hprod0 : (∏ j : Fin ρ, ((epochActiveSet E tour j).card - 1)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by omega)
    rw [hprod0, mul_zero] at hBad_le
    change All.card ≤ 12 * Cov.card
    omega
  · push Not at hex1
    have hS_ge2 : ∀ j : Fin ρ, 2 ≤ (epochActiveSet E tour j).card := fun j => by
      have := Finset.card_pos.mpr (epochActiveSet_nonempty E tour j)
      have := hex1 j; omega
    have hS_le6k : ∀ j : Fin ρ, (epochActiveSet E tour j).card ≤ 6 * k :=
      fun j => card_epochActiveSet_le_six_mul E tour hk ht (hdef j)
    have hd_le : (refinementIntervals E tour).card ≤ 6 * k * ρ := by
      calc
        (refinementIntervals E tour).card
          ≤ (refinementSet E tour).card := card_refinementIntervals_le E tour
        _ ≤ ∑ j : Fin ρ, (epochActiveSet E tour j).card := by
            rw [refinementSet_def]; exact Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin ρ, (6 * k) := Finset.sum_le_sum (fun j _ => hS_le6k j)
        _ = 6 * k * ρ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    let c (j : Fin ρ) : ℝ := ((epochActiveSet E tour j).card : ℝ)
    have hc_pos : ∀ j : Fin ρ, 0 < c j := fun j => by have := hS_ge2 j; dsimp [c]; positivity
    have hAll_real : (All.card : ℝ) = ∏ j : Fin ρ, c j := by
      dsimp [All, c]
      rw [card_allActiveTuples]
      push_cast
      rfl
    have hprod_real :
        ((∏ j : Fin ρ, ((epochActiveSet E tour j).card - 1) : ℕ) : ℝ) =
          (All.card : ℝ) * ∏ j : Fin ρ, (1 - 1 / c j) := by
      push_cast
      have hterm : ∀ j : Fin ρ,
          (((epochActiveSet E tour j).card - 1 : ℕ) : ℝ) = c j * (1 - 1 / c j) := fun j => by
        have hge1 : 1 ≤ (epochActiveSet E tour j).card := le_trans (by omega) (hS_ge2 j)
        have hne : c j ≠ 0 := ne_of_gt (hc_pos j)
        rw [Nat.cast_sub hge1, Nat.cast_one]
        dsimp [c] at hne ⊢; field_simp
      rw [Finset.prod_congr rfl (fun j _ => hterm j), Finset.prod_mul_distrib, hAll_real]
    have hfactor_le : ∀ j : Fin ρ, 1 - 1 / c j ≤ Real.exp (-(1 / (6 * (k : ℝ)))) := fun j => by
      have hc_le : c j ≤ 6 * (k : ℝ) := by dsimp [c]; exact_mod_cast hS_le6k j
      have hdiv_ge : 1 / (6 * (k : ℝ)) ≤ 1 / c j := one_div_le_one_div_of_le (hc_pos j) hc_le
      linarith [Real.add_one_le_exp (-(1 / (6 * (k : ℝ))))]
    have hfactor_nonneg : ∀ j : Fin ρ, 0 ≤ 1 - 1 / c j := fun j => by
      have hc2 : (2 : ℝ) ≤ c j := by dsimp [c]; exact_mod_cast hS_ge2 j
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hc2]
    have hprod_exp :
        ∏ j : Fin ρ, (1 - 1 / c j) ≤ Real.exp (-(ρ : ℝ) / (6 * (k : ℝ))) := by
      calc
        ∏ j : Fin ρ, (1 - 1 / c j)
          ≤ ∏ _j : Fin ρ, Real.exp (-(1 / (6 * (k : ℝ)))) :=
            Finset.prod_le_prod₀ (fun j _ => hfactor_nonneg j) (fun j _ => hfactor_le j)
        _ = (Real.exp (-(1 / (6 * (k : ℝ))))) ^ ρ := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = Real.exp ((ρ : ℝ) * (-(1 / (6 * (k : ℝ))))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-(ρ : ℝ) / (6 * (k : ℝ))) := by congr 1; ring
    have hBad_real : (Bad.card : ℝ) ≤ (11 / 12) * (All.card : ℝ) := by
      have hBad_cast : (Bad.card : ℝ) ≤
          ((refinementIntervals E tour).card : ℝ) *
            ((All.card : ℝ) * ∏ j : Fin ρ, (1 - 1 / c j)) := by
        have h1 : (Bad.card : ℝ) ≤
            ((refinementIntervals E tour).card : ℝ) *
              ((∏ j : Fin ρ, ((epochActiveSet E tour j).card - 1) : ℕ) : ℝ) := by
          exact_mod_cast hBad_le
        rwa [hprod_real] at h1
      have hd_cast : ((refinementIntervals E tour).card : ℝ) ≤ 6 * (k : ℝ) * (ρ : ℝ) := by
        exact_mod_cast hd_le
      have hprod_nonneg : 0 ≤ ∏ j : Fin ρ, (1 - 1 / c j) :=
        Finset.prod_nonneg (fun j _ => hfactor_nonneg j)
      calc
        (Bad.card : ℝ)
          ≤ ((refinementIntervals E tour).card : ℝ) *
              ((All.card : ℝ) * ∏ j : Fin ρ, (1 - 1 / c j)) := hBad_cast
        _ ≤ (6 * (k : ℝ) * (ρ : ℝ)) *
              ((All.card : ℝ) * Real.exp (-(ρ : ℝ) / (6 * (k : ℝ)))) := by gcongr
        _ = ((6 * (k : ℝ) * (ρ : ℝ)) * Real.exp (-(ρ : ℝ) / (6 * (k : ℝ)))) *
              (All.card : ℝ) := by ring
        _ ≤ (11 / 12) * (All.card : ℝ) :=
            mul_le_mul_of_nonneg_right
              (six_mul_exp_le_eleven_twelfths_of_ge_numEpochs hk hρ) (Nat.cast_nonneg _)
    have hpart_real : (Cov.card : ℝ) + (Bad.card : ℝ) = (All.card : ℝ) := by
      exact_mod_cast hpart
    have h12_real : (All.card : ℝ) ≤ 12 * (Cov.card : ℝ) := by linarith
    change All.card ≤ 12 * Cov.card
    exact_mod_cast h12_real

/-- Ratio formulation of the covering-tuple density bound: at least a $1/12$ fraction of tuples in
$S^{(1)} \times \dots \times S^{(\rho)}$ cover every interval in $\mathcal{I}$. -/
theorem one_twelfth_le_coveringTuples_ratio {k : ℕ}
    (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N)
    (hk : 0 < k) (ht : t = roundaboutSteps N k) (hρ : numEpochs k ≤ ρ)
    (hdef : ∀ (j : Fin ρ) (s : Fin t),
      IsKEdgeDeficientSnapshot k T (G.snapshot (E.roundaboutSnaps j s))) :
    (1 : ℝ) / 12 ≤
      ((coveringTuples E tour).card : ℝ) / ((allActiveTuples E tour).card : ℝ) := by
  have hpos : 0 < ((allActiveTuples E tour).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (allActiveTuples_nonempty E tour)
  have hcard_real : ((allActiveTuples E tour).card : ℝ) ≤
      12 * ((coveringTuples E tour).card : ℝ) := by
    exact_mod_cast card_coveringTuples_ge_one_twelfth E tour hk ht hρ hdef
  rw [div_le_div_iff₀ (by norm_num) hpos]
  linarith

/-- Under the multi-epoch roundabout parameters, there exists at least one tuple in
$S^{(1)} \times \dots \times S^{(\rho)}$ that is $I$-covering for every $I \in \mathcal{I}$. -/
theorem coveringTuples_nonempty {k : ℕ}
    (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N)
    (hk : 0 < k) (ht : t = roundaboutSteps N k) (hρ : numEpochs k ≤ ρ)
    (hdef : ∀ (j : Fin ρ) (s : Fin t),
      IsKEdgeDeficientSnapshot k T (G.snapshot (E.roundaboutSnaps j s))) :
    (coveringTuples E tour).Nonempty := by
  have hcard := card_coveringTuples_ge_one_twelfth E tour hk ht hρ hdef
  have hpos := Finset.card_pos.mpr (allActiveTuples_nonempty E tour)
  exact Finset.card_pos.mp (by omega)

/-! ### Single-Agent Temporal Simulation Across Epochs -/

/-- For any tuple `tup : Fin ρ → Fin N` whose combined visited state sets across the `ρ` epochs
cover all states of `Fin N`, a single explorer in a `Δ`-temporally connected temporal graph `G`
starting at any vertex `v` can reposition during the `Δ`-step window of each epoch and replicate
the roundabout movements of `tup j` to visit every vertex of `V`. -/
theorem exists_temporalWalk_of_biUnion_epochVisitedStates_eq_univ
    (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N)
    (hG : G.IsDeltaTemporallyConnected Δ) {tup : Fin ρ → Fin N}
    (hcov : Finset.univ.biUnion (fun j : Fin ρ => epochVisitedStates E tour j (tup j)) =
      Finset.univ)
    (v : V) :
    ∃ (u : V) (p : G.TemporalWalk v u),
      p.visitedSet = Set.univ ∧
      ∀ (hρ : 0 < ρ) (k : Fin p.length),
        (p.times k).1 < E.epochEnd ⟨ρ - 1, Nat.sub_lt hρ Nat.one_pos⟩ := by
  have hind : ∀ m ≤ ρ,
      ∃ (u : V) (p : G.TemporalWalk v u),
        (∀ k : Fin p.length, ∃ j : Fin ρ, j.1 < m ∧ (p.times k).1 < E.epochEnd j) ∧
        (∀ (j : Fin ρ), j.1 < m →
          ∀ q ∈ epochVisitedStates E tour j (tup j), tour.vertex q ∈ p.visitedSet) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨v, TemporalGraph.TemporalWalk.nil G v, fun k => k.elim0,
        fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ m ih =>
      obtain ⟨u_m, p_m, htimes_m, hvis_m⟩ := ih (le_of_lt hm)
      let jm : Fin ρ := ⟨m, hm⟩
      have hwin_le : E.epochStart jm + Δ ≤ G.lifetime :=
        le_trans (E.reposition_le jm) (E.epochEnd_le_lifetime jm)
      obtain ⟨w_rep⟩ := ((G.window (E.epochStart jm) Δ hwin_le).isTemporallyConnected_iff).mp
        (hG.window (E.epochStart jm) hwin_le) u_m (tour.vertex (tup jm))
      let p_rep := w_rep.liftWindow hwin_le
      have hlt₁ : ∀ (k₁ : Fin p_m.length) (k₂ : Fin p_rep.length),
          p_m.times k₁ < p_rep.times k₂ := fun k₁ k₂ => by
        rcases htimes_m k₁ with ⟨j, hj_lt, hj_time⟩
        have hend_le : E.epochEnd j ≤ E.epochStart jm := E.epochEnd_le_next hj_lt
        have hrep_ge : E.epochStart jm ≤ (p_rep.times k₂).1 :=
          TemporalGraph.TemporalWalk.liftWindow_times_ge hwin_le w_rep k₂
        change (p_m.times k₁).1 < (p_rep.times k₂).1; omega
      let p₁ := p_m.append p_rep hlt₁
      obtain ⟨p_sim, htimes_sim, hvis_sim⟩ :=
        exists_temporalWalk_simulating_agent tour (E.roundaboutSnaps jm)
          (E.roundaboutSnaps_strictMono jm) (epochSnap E jm)
          (fun s => epochSnap_of_lt E jm s.2) (tup jm)
      have hlt₂ : ∀ (k₁ : Fin p₁.length) (k₂ : Fin p_sim.length),
          p₁.times k₁ < p_sim.times k₂ := fun k₁ k₂ => by
        rcases htimes_sim k₂ with ⟨s, hs_eq⟩
        have hsim_ge : E.epochStart jm + Δ ≤ (p_sim.times k₂).1 := by
          rw [hs_eq]; exact E.roundaboutSnaps_ge jm s
        have hp₁_lt : (p₁.times k₁).1 < E.epochStart jm + Δ := by
          rcases TemporalGraph.TemporalWalk.append_times_mem p_m p_rep hlt₁ k₁ with
            ⟨i₁, hi₁⟩ | ⟨j₁, hj₁⟩
          · rcases htimes_m i₁ with ⟨j, hj_lt, hj_time⟩
            have := E.epochEnd_le_next (show j < jm from hj_lt)
            rw [hi₁]; omega
          · rw [hj₁]; exact TemporalGraph.TemporalWalk.liftWindow_times_lt hwin_le w_rep j₁
        change (p₁.times k₁).1 < (p_sim.times k₂).1; omega
      let p_next := p₁.append p_sim hlt₂
      refine ⟨_, p_next, fun k => ?_, fun j hj q hq => ?_⟩
      · rcases TemporalGraph.TemporalWalk.append_times_mem p₁ p_sim hlt₂ k with
          ⟨i₁, hi₁⟩ | ⟨j₁, hj₁⟩
        · rcases TemporalGraph.TemporalWalk.append_times_mem p_m p_rep hlt₁ i₁ with
            ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
          · rcases htimes_m i₀ with ⟨j, hj_lt, hj_time⟩
            refine ⟨j, lt_trans hj_lt (Nat.lt_succ_self m), ?_⟩
            dsimp [p_next]; rw [hi₁, hi₀]; exact hj_time
          · refine ⟨jm, Nat.lt_succ_self m, ?_⟩
            have hrep_lt : (p_rep.times j₀).1 < E.epochStart jm + Δ :=
              TemporalGraph.TemporalWalk.liftWindow_times_lt hwin_le w_rep j₀
            have := E.reposition_le jm
            have := congrArg Fin.val (hi₁.trans hj₀)
            dsimp [p_next]; omega
        · rcases htimes_sim j₁ with ⟨s, hs_eq⟩
          refine ⟨jm, Nat.lt_succ_self m, ?_⟩
          have := E.roundaboutSnaps_lt jm s
          have := congrArg Fin.val (hj₁.trans hs_eq)
          dsimp [p_next]; omega
      · by_cases hjm : j.1 < m
        · exact TemporalGraph.TemporalWalk.visitedSet_subset_append_left p₁ p_sim hlt₂
            (TemporalGraph.TemporalWalk.visitedSet_subset_append_left p_m p_rep hlt₁
              (hvis_m j hjm q hq))
        · have hj_eq : j = jm := Fin.ext (by change j.1 = m; omega)
          subst hj_eq
          exact TemporalGraph.TemporalWalk.visitedSet_subset_append_right p₁ p_sim hlt₂
            (hvis_sim q hq)
  obtain ⟨u, p, htimes, hvis⟩ := hind ρ (le_refl ρ)
  refine ⟨u, p, ?_, fun hρ k => ?_⟩
  · ext x
    simp only [Set.mem_univ, iff_true]
    obtain ⟨q, rfl⟩ := tour.surjective x
    have hq_mem : q ∈ Finset.univ.biUnion
        (fun j : Fin ρ => epochVisitedStates E tour j (tup j)) := by
      rw [hcov]; exact Finset.mem_univ q
    rcases Finset.mem_biUnion.mp hq_mem with ⟨j, _, hqj⟩
    exact hvis j j.2 q hqj
  · rcases htimes k with ⟨j, _, hj_lt⟩
    let lastEpoch : Fin ρ := ⟨ρ - 1, Nat.sub_lt hρ Nat.one_pos⟩
    by_cases hj_last : j = lastEpoch
    · subst hj_last; exact hj_lt
    · have hj_lt_last : j < lastEpoch := by
        change j.1 < ρ - 1
        have : j.1 ≠ ρ - 1 := fun hv => hj_last (Fin.ext hv)
        have := j.2; omega
      have hend_le := E.epochEnd_le_next hj_lt_last
      have hstart_le := E.reposition_le lastEpoch
      dsimp [lastEpoch] at hend_le hstart_le
      omega

/-- Every tuple in $S^{(1)} \times \dots \times S^{(\rho)}$ (`ρ > 0`) that is $I$-covering for
every $I \in \mathcal{I}$ visits all states of the DFS tour across the $\rho$ epochs. -/
theorem biUnion_epochVisitedStates_eq_univ_of_isIntervalCoveringTuple
    (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N)
    (hρ : 0 < ρ) {tup : Fin ρ → Fin N} (htup : tup ∈ allActiveTuples E tour)
    (hcov : ∀ I ∈ refinementIntervals E tour, IsIntervalCoveringTuple E tour I tup) :
    Finset.univ.biUnion (fun j : Fin ρ => epochVisitedStates E tour j (tup j)) =
      Finset.univ := by
  let M := refinementSet E tour
  let j₀ : Fin ρ := ⟨0, hρ⟩
  have hS₀_sub : epochActiveSet E tour j₀ ⊆ M := epochActiveSet_subset_refinementSet E tour j₀
  have hS₀_pos : 0 < (epochActiveSet E tour j₀).card :=
    Finset.card_pos.mpr (epochActiveSet_nonempty E tour j₀)
  have hM_ge_S₀ : (epochActiveSet E tour j₀).card ≤ M.card := Finset.card_le_card hS₀_sub
  by_cases hM2 : 2 ≤ M.card
  · apply Finset.eq_univ_of_forall
    intro x
    let m := M.orderIsoOfFin rfl
    obtain ⟨ℓ, hx_cico⟩ := exists_mem_cico_of_sorted hM2 m x
    let I := cico (m ℓ).1 (m (nextState ℓ)).1
    have hI_mem : I ∈ refinementIntervals E tour := by
      rw [refinementIntervals_def]
      exact Finset.mem_image.mpr ⟨ℓ, Finset.mem_univ ℓ, rfl⟩
    obtain ⟨j, hI_sub⟩ := (isIntervalCoveringTuple_iff E tour I tup).mp (hcov I hI_mem)
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hI_sub hx_cico⟩
  · have hS₀_one : (epochActiveSet E tour j₀).card = 1 := by omega
    have htup_j₀ : tup j₀ ∈ epochActiveSet E tour j₀ :=
      (mem_allActiveTuples_iff E tour tup).mp htup j₀
    have hS₀_eq : epochActiveSet E tour j₀ = {tup j₀} := by
      rcases Finset.card_eq_one.mp hS₀_one with ⟨a, ha⟩
      rw [ha, Finset.mem_singleton] at htup_j₀; subst htup_j₀; exact ha
    have huniv₀ : epochVisitedStates E tour j₀ (tup j₀) = Finset.univ := by
      simpa [hS₀_eq] using biUnion_epochVisitedStates E tour j₀
    exact Finset.eq_univ_of_forall fun x =>
      Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, by rw [huniv₀]; exact Finset.mem_univ x⟩

/-- From any tuple in $S^{(1)} \times \dots \times S^{(\rho)}$ (`ρ > 0`) that is $I$-covering for
every $I \in \mathcal{I}$, a `Δ`-temporally connected temporal graph `G` can be explored from any
starting vertex `v`. -/
theorem canExploreFrom_of_isIntervalCoveringTuple
    (E : MultiEpochPartition G Δ t ρ) (tour : DFSTour T N)
    (hρ : 0 < ρ) (hG : G.IsDeltaTemporallyConnected Δ)
    {tup : Fin ρ → Fin N} (htup : tup ∈ allActiveTuples E tour)
    (hcov : ∀ I ∈ refinementIntervals E tour, IsIntervalCoveringTuple E tour I tup)
    (v : V) : G.CanExploreFrom v := by
  have huniv :=
    biUnion_epochVisitedStates_eq_univ_of_isIntervalCoveringTuple E tour hρ htup hcov
  obtain ⟨u, p, hp_vis, _⟩ :=
    exists_temporalWalk_of_biUnion_epochVisitedStates_eq_univ E tour hG huniv v
  exact (G.canExploreFrom_iff v).mpr ⟨u, p, hp_vis⟩

end MultiEpochRefinement

/-! ### Exploration Time Bound for $k$-Edge-Deficient Temporal Graphs -/

/-- Any `Δ`-temporally connected temporal graph `G` on `n = Fintype.card V` vertices that contains
at least $\tau(n, k, \Delta) = \lceil 18 k \ln(6k) \rceil (\Delta + n / k)$ snapshots
$k$-edge-deficient with respect to a tree `T` on `V` (`k > 0`) can be explored from any vertex
`v`. -/
theorem canExploreFrom_of_isTree_kDeficientSnapshotCount [Fintype V]
    {Δ k : ℕ} (hk : 0 < k) {G : TemporalGraph V} (hG : G.IsDeltaTemporallyConnected Δ)
    {T : SimpleGraph V} (hT : T.IsTree)
    (hcount : tauBound (Fintype.card V) k Δ ≤ (G.kDeficientSnapshotCount k T : ℝ))
    (v : V) : G.CanExploreFrom v := by
  by_cases hn : 2 ≤ Fintype.card V
  · let n := Fintype.card V
    let N := 2 * (n - 1)
    let t := roundaboutSteps N k
    let ρ := numEpochs k
    obtain ⟨tour⟩ := exists_dfsTour T hT hn v
    have hρ_pos : 0 < ρ := numEpochs_pos hk
    have ht_eq : t = (n - 1) / k := roundaboutSteps_two_mul (n - 1) k
    have ht_le_div : (t : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      rw [le_div_iff₀ hk_pos]
      have hmul_nat : t * k ≤ n := by
        rw [ht_eq]
        exact le_trans (Nat.div_mul_le_self (n - 1) k) (Nat.sub_le n 1)
      exact_mod_cast hmul_nat
    have hcount_nat : ρ * (Δ + t) ≤ G.kDeficientSnapshotCount k T := by
      have hle_tau : ((ρ * (Δ + t) : ℕ) : ℝ) ≤ tauBound n k Δ := by
        rw [tauBound_def]; push_cast
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      exact_mod_cast le_trans hle_tau hcount
    obtain ⟨E, hE_def⟩ := exists_multiEpochPartition_of_kDeficientSnapshotCount hcount_nat
    obtain ⟨tup, htup_mem⟩ := coveringTuples_nonempty E tour hk rfl (le_refl ρ) hE_def
    rcases (mem_coveringTuples_iff E tour tup).mp htup_mem with ⟨htup_all, htup_cov⟩
    exact canExploreFrom_of_isIntervalCoveringTuple E tour hρ_pos hG htup_all htup_cov v
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine (G.canExploreFrom_iff v).mpr ⟨v, TemporalGraph.TemporalWalk.nil G v, ?_⟩
    ext x; simp [hsub.elim x v]

/-- Let $\Delta$, $k > 0$, and $n$ be natural numbers, let $\mathcal{G}$ be a $\Delta$-temporally
connected temporal graph on $n$ vertices, and let $T$ be a spanning tree of the underlying graph of
$\mathcal{G}$. If $\mathcal{G}$ contains at least
$\lceil 18 k \ln(6k) \rceil (\Delta + n / k)$ snapshots that are $k$-edge-deficient with respect to
$T$, then $\mathcal{G}$ can be explored from any vertex. -/
theorem canExploreFrom_of_kDeficientSnapshotCount [Fintype V]
    {Δ k : ℕ} (hk : 0 < k) {G : TemporalGraph V} (hG : G.IsDeltaTemporallyConnected Δ)
    (T : G.underlyingGraph.SpanningTree)
    (hcount : tauBound (Fintype.card V) k Δ ≤
      (G.kDeficientSnapshotCount k T.toSimpleGraph : ℝ))
    (v : V) : G.CanExploreFrom v :=
  canExploreFrom_of_isTree_kDeficientSnapshotCount hk hG T.isTree hcount v

end Papers.arxiv_2605_15833
