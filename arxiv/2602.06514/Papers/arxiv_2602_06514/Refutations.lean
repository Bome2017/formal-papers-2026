module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danny Hermelin, Dvir Shabtay, "Fast
   Makespan Minimization via Short ILPs", arXiv:2602.06514, https://arxiv.org/abs/2602.06514.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_06514/README.md.
-/

public import Papers.arxiv_2602_06514.ShortILPs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formal Refutations of Lemmas 1–4 and Irreparability of the Short-ILP Objective

This module formally disproves the four core short-ILP reduction lemmas (and the unnumbered
`ILP_2` equivalence claim) of Danny Hermelin and Dvir Shabtay, *Fast Makespan Minimization via
Short ILPs* (`arXiv:2602.06514`), strictly under standard Lean axioms and retaining every standing
and local hypothesis of the paper:

* `not_lemma_ilp1` (and `exists_ilp1_counterexample`): refutes Lemma 1 (`lem:ILP1`,
  `main.tex:309-312`). The proof in `main.tex:314-322` assumes that performing an SPT exchange
  step preserves `Z(x) ≥ 0`, which fails at `n = 4` (e.g. column sums `(2, 0, 0, 2)` have
  `Z = 180 > 0`, while after one exchange `(2, 0, 1, 1)` drops to `Z = -12 < 0`).
* `no_linear_objective_for_ilp1`: proves that **no** linear objective `∑_j c_j ∑_i x_{i,j} ≥ T`
  can rescue Lemma 1 at `n = 4`, because `(1, 1, 1, 1) = ½ (2, 0, 0, 2) + ½ (0, 2, 2, 0)`.
* `not_ilp2_sound`: refutes the `ILP_2` equivalence claim (`main.tex:336`).
* `not_lemma_ilp3` (and `exists_ilp3_counterexample`): refutes Lemma 2 (`main.tex:348-350`) for
  `ILP_3` (`Qm | rej | C_max`).
* `not_lemma_releaseDates` (and `exists_ilp4_counterexample`): refutes Lemma 3
  (`lem:ReleaseDates`, `main.tex:416-419`) for both the literal (`q_i C - r^{(k)}`) and
  speed-scaled (`q_i (C - r^{(k)})`) formulations of `ILP_4`.
* `not_lemma_eligible` (and `exists_ilp5_counterexample`): refutes Lemma 4 (`lem:Eligable`,
  `main.tex:459-462`) for `ILP_5`.

Each refutation is paired with a standing-hypothesis non-vacuity witness showing that all
standing hypotheses are jointly inhabited on genuinely feasible non-degenerate instances.
-/

public section

namespace Papers.arxiv_2602_06514

open Finset

/-! ## Common Counterexample Data -/

private def ceP4 : Fin 4 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 11
  | ⟨2, _⟩ => 12
  | ⟨3, _⟩ => 13

private def ceQ2 : Fin 2 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 3

private def ceX4 : Fin 2 → Fin 4 → ℕ := fun _ j =>
  if j.val = 0 ∨ j.val = 3 then 1 else 0

private def ceS4 : Fin 2 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 7

private def ceP5 : Fin 5 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 12
  | ⟨3, _⟩ => 13
  | ⟨4, _⟩ => 14

private def ceX5 : Fin 2 → Fin 5 → ℕ := fun i j =>
  if i.val = 0 then
    if j.val = 0 ∨ j.val = 1 ∨ j.val = 4 then 1 else 0
  else
    if j.val = 1 ∨ j.val = 4 then 1 else 0

/-! ## Refutation of Lemma 1 (`lem:ILP1`, `main.tex:309-312`) -/

/-- Standing-hypothesis non-vacuity for Lemma 1 (`main.tex:280,309-312`): there is a concrete
non-degenerate related-machine instance (`m = 2`, `n = 4`, strictly increasing positive `p`,
distinct positive speeds `q`, `n ≤ C ≤ n · p_max`) where both `ILP_0` and `ILP_1` (with `Z = 0`)
are feasible. -/
theorem ilp1_standing_hyps_nonvacuous :
    ∃ (m n : ℕ) (p : Fin n → ℕ) (q : Fin m → ℕ) (C : ℕ),
      2 ≤ m ∧ 0 < n ∧ StrictMono p ∧ (∀ j, 0 < p j) ∧
      (∀ i, 0 < q i) ∧ Function.Injective q ∧ n ≤ C ∧ C ≤ n * pMax p ∧
      (∃ x, ILP0RelatedFeasible p q C x) ∧
      (∃ x s, ILP1Feasible p q C x s ∧ 0 ≤ ilpObjective x) := by
  let C : ℕ := 10
  have hpmax : 13 ≤ pMax ceP4 := le_pMax ceP4 3
  let σ : Fin 4 → Fin 2 := fun j => if j.val = 0 ∨ j.val = 3 then 0 else 1
  have hσ : relatedFeasible ceP4 ceQ2 C σ := by
    rw [relatedFeasible_iff]
    intro i
    rw [relatedLoad_eq]
    fin_cases i <;> decide
  obtain ⟨x, hx0⟩ := (ilp0RelatedFeasible_iff_exists_schedule ceP4 ceQ2 C).2 ⟨σ, hσ⟩
  obtain ⟨s, hx1, hobj⟩ := ilp1_of_ilp0Related hx0
  exact ⟨2, 4, ceP4, ceQ2, C, by omega, by omega, by decide, by decide, by decide, by decide,
    by omega, by omega, ⟨x, hx0⟩, ⟨x, s, hx1, by omega⟩⟩

/-- Explicit counterexample to Lemma 1 (`lem:ILP1`, `main.tex:309-312`): with `m = 2`, `n = 4`,
`p = (1, 11, 12, 13)`, `q = (2, 3)`, and `C = 7`, there exists a binary `ILP_1` solution with
`Z(x) = 180 > 0`, whereas `ILP_0` has no feasible solution (total processing size `37 > 35`). -/
theorem exists_ilp1_counterexample :
    ∃ (m n : ℕ) (p : Fin n → ℕ) (q : Fin m → ℕ) (C : ℕ),
      2 ≤ m ∧ 0 < n ∧ StrictMono p ∧ (∀ j, 0 < p j) ∧
      (∀ i, 0 < q i) ∧ Function.Injective q ∧ n ≤ C ∧ C ≤ n * pMax p ∧
      (∃ x s, (∀ i j, x i j ≤ 1) ∧ ILP1Feasible p q C x s ∧ 0 < ilpObjective x) ∧
      ¬ ∃ x, ILP0RelatedFeasible p q C x := by
  have hpmax : 13 ≤ pMax ceP4 := le_pMax ceP4 3
  refine ⟨2, 4, ceP4, ceQ2, 7, by omega, by omega, by decide, by decide, by decide, by decide,
    by omega, by omega, ?_, ?_⟩
  · refine ⟨ceX4, ceS4, by decide, ⟨by decide, fun i => by fin_cases i <;> decide⟩, ?_⟩
    rw [ilpObjective_eq]
    decide
  · rintro ⟨x, hx⟩
    have htotal : ∑ j : Fin 4, ceP4 j = ∑ i : Fin 2, ∑ j : Fin 4, ceP4 j * x i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, hx.assign j, mul_one]
    have hsum_le : ∑ i : Fin 2, ∑ j : Fin 4, ceP4 j * x i j ≤ ∑ i : Fin 2, ceQ2 i * 7 :=
      Finset.sum_le_sum fun i _ => hx.machineLoad i
    have hL : ∑ j : Fin 4, ceP4 j = 37 := by decide
    have hR : ∑ i : Fin 2, ceQ2 i * 7 = 35 := by decide
    omega

/-- Formal refutation of Lemma 1 (`lem:ILP1`, `main.tex:309-312`) retaining every standing
hypothesis of Section 3 (`2 ≤ m`, `0 < n`, strictly increasing positive `p`, distinct positive
speeds `q`, and `n ≤ C ≤ n · p_max`). -/
theorem not_lemma_ilp1 :
    ¬ (∀ (m n : ℕ) (p : Fin n → ℕ) (q : Fin m → ℕ) (C : ℕ),
        2 ≤ m → 0 < n → StrictMono p → (∀ j, 0 < p j) →
        (∀ i, 0 < q i) → Function.Injective q → n ≤ C → C ≤ n * pMax p →
        (∃ x s, ILP1Feasible p q C x s ∧ 0 ≤ ilpObjective x) →
        ∃ x, ILP0RelatedFeasible p q C x) := by
  intro h
  obtain ⟨m, n, p, q, C, hm, hn, hpM, hpP, hqP, hqI, hClo, hChi, ⟨x, s, _, h1, hobj⟩, hno⟩ :=
    exists_ilp1_counterexample
  exact hno (h m n p q C hm hn hpM hpP hqP hqI hClo hChi ⟨x, s, h1, le_of_lt hobj⟩)

/-- Irreparability of the linear-objective reduction for `ILP_1`: for `n = 4` (even on `m = 2`
identical machines `q = (1, 1)`), there exists **no** linear weight vector `c : Fin 4 → ℝ` and
threshold `T : ℝ` such that (1) every valid `ILP_0` unit-column assignment satisfies
`∑_j c_j ∑_i x_{i,j} ≥ T`, and (2) for every SPT-ordered positive `p : Fin 4 → ℕ` and
`C ∈ [4, 4 · p_max]`, any `ILP_1`-feasible solution with `∑_j c_j ∑_i x_{i,j} ≥ T` certifies
`ILP_0` feasibility.

This holds because `(1, 1, 1, 1) = ½ (2, 0, 0, 2) + ½ (0, 2, 2, 0)`, so any linear inequality
satisfied by `(1, 1, 1, 1)` must also be satisfied by at least one of the two non-dominating
column-sum vectors `(2, 0, 0, 2)` or `(0, 2, 2, 0)`. -/
theorem no_linear_objective_for_ilp1 :
    ¬ ∃ (c : Fin 4 → ℝ) (T : ℝ),
      (∀ (x : Fin 2 → Fin 4 → ℕ),
        (∀ j : Fin 4, ∑ i : Fin 2, x i j = 1) →
        T ≤ ∑ j : Fin 4, c j * ((∑ i : Fin 2, x i j : ℕ) : ℝ)) ∧
      (∀ (p : Fin 4 → ℕ) (C : ℕ),
        Monotone p → (∀ j, 0 < p j) → 4 ≤ C → C ≤ 4 * pMax p →
        ∀ (x : Fin 2 → Fin 4 → ℕ) (s : Fin 2 → ℕ),
          ILP1Feasible p (fun _ => 1) C x s →
          T ≤ ∑ j : Fin 4, c j * ((∑ i : Fin 2, x i j : ℕ) : ℝ) →
          ∃ x' : Fin 2 → Fin 4 → ℕ, ILP0RelatedFeasible p (fun _ => 1) C x') := by
  rintro ⟨c, T, hcomp, hsound⟩
  let xUnit : Fin 2 → Fin 4 → ℕ := fun i _ => if i = 0 then 1 else 0
  have hT_le : T ≤ c 0 + c 1 + c 2 + c 3 := by
    have h := hcomp xUnit (fun j => by fin_cases j <;> decide)
    have hsum : ∑ j : Fin 4, c j * ((∑ i : Fin 2, xUnit i j : ℕ) : ℝ) =
        c 0 + c 1 + c 2 + c 3 := by
      rw [Fin.sum_univ_four]
      have hcol : ∀ j : Fin 4, (∑ i : Fin 2, xUnit i j : ℕ) = 1 :=
        fun j => by fin_cases j <;> decide
      simp only [hcol, Nat.cast_one, mul_one]
    linarith
  let pA : Fin 4 → ℕ
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 10
    | ⟨2, _⟩ => 11
    | ⟨3, _⟩ => 12
  have hpA_max : 12 ≤ pMax pA := le_pMax pA 3
  have hA_infeas : ¬ ∃ x' : Fin 2 → Fin 4 → ℕ, ILP0RelatedFeasible pA (fun _ => 1) 13 x' := by
    rintro ⟨x', hx'⟩
    have htotal : ∑ j : Fin 4, pA j = ∑ i : Fin 2, ∑ j : Fin 4, pA j * x' i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, hx'.assign j, mul_one]
    have hle : ∑ i : Fin 2, ∑ j : Fin 4, pA j * x' i j ≤ ∑ _i : Fin 2, 1 * 13 :=
      Finset.sum_le_sum fun i _ => hx'.machineLoad i
    have hL : ∑ j : Fin 4, pA j = 34 := by decide
    have hR : ∑ _i : Fin 2, 1 * 13 = 26 := by decide
    omega
  have hU_lt : 2 * c 0 + 2 * c 3 < T := by
    by_contra hge
    push Not at hge
    have hfeasA : ILP1Feasible pA (fun _ => 1) 13 ceX4 (fun _ => 0) :=
      ⟨by decide, fun i => by fin_cases i <;> decide⟩
    have hobjU : T ≤ ∑ j : Fin 4, c j * ((∑ i : Fin 2, ceX4 i j : ℕ) : ℝ) := by
      rw [Fin.sum_univ_four]
      have h0 : (∑ i : Fin 2, ceX4 i 0 : ℕ) = 2 := by decide
      have h1 : (∑ i : Fin 2, ceX4 i 1 : ℕ) = 0 := by decide
      have h2 : (∑ i : Fin 2, ceX4 i 2 : ℕ) = 0 := by decide
      have h3 : (∑ i : Fin 2, ceX4 i 3 : ℕ) = 2 := by decide
      simp only [h0, h1, h2, h3, Nat.cast_ofNat, Nat.cast_zero, mul_zero, add_zero]
      linarith
    exact hA_infeas (hsound pA 13 (by decide) (by decide) (by omega) (by omega)
      ceX4 (fun _ => 0) hfeasA hobjU)
  let pB : Fin 4 → ℕ
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 100
  let xV : Fin 2 → Fin 4 → ℕ := fun _ j => if j.val = 1 ∨ j.val = 2 then 1 else 0
  have hpB_max : 100 ≤ pMax pB := le_pMax pB 3
  have hB_infeas : ¬ ∃ x' : Fin 2 → Fin 4 → ℕ, ILP0RelatedFeasible pB (fun _ => 1) 4 x' := by
    rintro ⟨x', hx'⟩
    have htotal : ∑ j : Fin 4, pB j = ∑ i : Fin 2, ∑ j : Fin 4, pB j * x' i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, hx'.assign j, mul_one]
    have hle : ∑ i : Fin 2, ∑ j : Fin 4, pB j * x' i j ≤ ∑ _i : Fin 2, 1 * 4 :=
      Finset.sum_le_sum fun i _ => hx'.machineLoad i
    have hL : ∑ j : Fin 4, pB j = 103 := by decide
    have hR : ∑ _i : Fin 2, 1 * 4 = 8 := by decide
    omega
  have hV_lt : 2 * c 1 + 2 * c 2 < T := by
    by_contra hge
    push Not at hge
    have hfeasB : ILP1Feasible pB (fun _ => 1) 4 xV (fun _ => 2) :=
      ⟨by decide, fun i => by fin_cases i <;> decide⟩
    have hobjV : T ≤ ∑ j : Fin 4, c j * ((∑ i : Fin 2, xV i j : ℕ) : ℝ) := by
      rw [Fin.sum_univ_four]
      have h0 : (∑ i : Fin 2, xV i 0 : ℕ) = 0 := by decide
      have h1 : (∑ i : Fin 2, xV i 1 : ℕ) = 2 := by decide
      have h2 : (∑ i : Fin 2, xV i 2 : ℕ) = 2 := by decide
      have h3 : (∑ i : Fin 2, xV i 3 : ℕ) = 0 := by decide
      simp only [h0, h1, h2, h3, Nat.cast_ofNat, Nat.cast_zero, mul_zero, zero_add, add_zero]
      linarith
    exact hB_infeas (hsound pB 4 (by decide) (by decide) (by omega) (by omega)
      xV (fun _ => 2) hfeasB hobjV)
  linarith

/-! ## Refutation of `ILP_2` Soundness (`main.tex:336`) -/

/-- Standing-hypothesis non-vacuity for `ILP_2` (`Qm | cap | C_max`, `main.tex:332-336`). -/
theorem ilp2_standing_hyps_nonvacuous :
    ∃ (m n : ℕ) (p : Fin n → ℕ) (q b : Fin m → ℕ) (C : ℕ),
      2 ≤ m ∧ 0 < n ∧ StrictMono p ∧ (∀ j, 0 < p j) ∧
      (∀ i, 0 < q i) ∧ Function.Injective q ∧ (∀ i, 0 < b i) ∧
      n ≤ C ∧ C ≤ n * pMax p ∧
      (∃ σ, capFeasible p q b C σ) ∧
      (∃ x s sCap, ILP2Feasible p q b C x s sCap ∧ 0 ≤ ilpObjective x) := by
  let b : Fin 2 → ℕ := fun _ => 2
  let σ : Fin 4 → Fin 2 := fun j => if j.val = 0 ∨ j.val = 3 then 0 else 1
  have hpmax : 13 ≤ pMax ceP4 := le_pMax ceP4 3
  have hcap : capFeasible ceP4 ceQ2 b 10 σ := by
    rw [capFeasible_iff]
    exact ⟨fun i => by rw [relatedLoad_eq]; fin_cases i <;> decide,
      fun i => by fin_cases i <;> decide⟩
  obtain ⟨x, s, sCap, h2, hobj⟩ := ilp2_of_capFeasible hcap
  exact ⟨2, 4, ceP4, ceQ2, b, 10, by omega, by omega, by decide, by decide, by decide, by decide,
    by decide, by omega, by omega, ⟨σ, hcap⟩, ⟨x, s, sCap, h2, by omega⟩⟩

/-- Formal refutation of the `ILP_2` equivalence claim (`main.tex:336`): `ILP_2` admits a binary
feasible solution with `Z(x) = 180 > 0` on `m = 2`, `n = 4`, `p = (1, 11, 12, 13)`, `q = (2, 3)`,
`b = (2, 2)`, `C = 7`, while no schedule of makespan at most `7` exists. -/
theorem not_ilp2_sound :
    ¬ (∀ (m n : ℕ) (p : Fin n → ℕ) (q b : Fin m → ℕ) (C : ℕ),
        2 ≤ m → 0 < n → StrictMono p → (∀ j, 0 < p j) →
        (∀ i, 0 < q i) → Function.Injective q → (∀ i, 0 < b i) →
        n ≤ C → C ≤ n * pMax p →
        (∃ x s sCap, ILP2Feasible p q b C x s sCap ∧ 0 ≤ ilpObjective x) →
        ∃ σ, capFeasible p q b C σ) := by
  intro h
  have hpmax : 13 ≤ pMax ceP4 := le_pMax ceP4 3
  have hfeas2 : ILP2Feasible ceP4 ceQ2 (fun _ => 2) 7 ceX4 ceS4 (fun _ => 0) :=
    ⟨⟨by decide, fun i => by fin_cases i <;> decide⟩, fun i => by fin_cases i <;> decide⟩
  have hobj : 0 ≤ ilpObjective ceX4 := by rw [ilpObjective_eq]; decide
  obtain ⟨σ, hσ⟩ := h 2 4 ceP4 ceQ2 (fun _ => 2) 7 (by omega) (by omega) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by omega) (by omega)
    ⟨ceX4, ceS4, fun _ => 0, hfeas2, hobj⟩
  have hrel : relatedFeasible ceP4 ceQ2 7 σ :=
    (relatedFeasible_iff _ _ _ _).2 ((capFeasible_iff _ _ _ _ _).1 hσ).1
  obtain ⟨x, hx0⟩ := (ilp0RelatedFeasible_iff_exists_schedule ceP4 ceQ2 7).2 ⟨σ, hrel⟩
  have htotal : ∑ j : Fin 4, ceP4 j = ∑ i : Fin 2, ∑ j : Fin 4, ceP4 j * x i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, hx0.assign j, mul_one]
  have hsum_le : ∑ i : Fin 2, ∑ j : Fin 4, ceP4 j * x i j ≤ ∑ i : Fin 2, ceQ2 i * 7 :=
    Finset.sum_le_sum fun i _ => hx0.machineLoad i
  have hL : ∑ j : Fin 4, ceP4 j = 37 := by decide
  have hR : ∑ i : Fin 2, ceQ2 i * 7 = 35 := by decide
  omega

/-! ## Refutation of Lemma 2 (`ILP_3`, `main.tex:348-350`) -/

private def ceW4 : Fin 4 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 10
  | ⟨2, _⟩ => 10
  | ⟨3, _⟩ => 10

private def ceX3 : Fin 3 → Fin 4 → ℕ := fun i j =>
  if i.val = 0 then 0 else if j.val = 0 ∨ j.val = 3 then 1 else 0

private def ceS3 : Fin 3 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 7

/-- Standing-hypothesis non-vacuity for Lemma 2 (`Qm | rej | C_max`, `main.tex:342-350`). -/
theorem ilp3_standing_hyps_nonvacuous :
    ∃ (m n : ℕ) (p w : Fin n → ℕ) (q : Fin m → ℕ) (C W : ℕ),
      2 ≤ m ∧ 0 < n ∧ StrictMono p ∧ (∀ j, 0 < p j) ∧
      (∀ i, 0 < q i) ∧ Function.Injective q ∧ (∀ j, 0 < w j) ∧ 0 < W ∧
      (∃ j, w j ≤ W) ∧ n ≤ C ∧ C ≤ n * pMax p ∧
      (∃ x, ILP0RejFeasible p w q C W x) ∧
      (∃ x s, ILP3Feasible p w q C W x s ∧ 0 ≤ ilpObjective x) := by
  have hpmax : 13 ≤ pMax ceP4 := le_pMax ceP4 3
  let σ : Fin 4 → Fin 3 := fun j =>
    if j.val = 0 then 0 else if j.val = 3 then 1 else 2
  have hrej : rejFeasible ceP4 ceW4 ceQ2 10 1 σ := by
    rw [rejFeasible_iff]
    exact ⟨by decide, fun i => by fin_cases i <;> decide⟩
  obtain ⟨x, hx0⟩ := (ilp0RejFeasible_iff_exists_schedule ceP4 ceW4 ceQ2 10 1).2 ⟨σ, hrej⟩
  obtain ⟨s, hx3, hobj⟩ := ilp3_of_ilp0Rej hx0
  exact ⟨2, 4, ceP4, ceW4, ceQ2, 10, 1, by omega, by omega, by decide, by decide, by decide,
    by decide, by decide, by omega, ⟨0, by decide⟩, by omega, by omega,
    ⟨x, hx0⟩, ⟨x, s, hx3, by omega⟩⟩

/-- Explicit counterexample to Lemma 2 (`main.tex:348-350`): with `m = 2`, `n = 4`,
`p = (1, 11, 12, 13)`, `q = (2, 3)`, `w = (1, 10, 10, 10)`, `W = 1`, `C = 7`, `ILP_3` admits a
binary feasible solution with `Z(x) = 180 > 0`, whereas no feasible schedule with rejected weight
at most `1` achieves makespan at most `7` (jobs 2–4 cannot be rejected and sum to `36 > 35`). -/
theorem exists_ilp3_counterexample :
    ∃ (m n : ℕ) (p w : Fin n → ℕ) (q : Fin m → ℕ) (C W : ℕ),
      2 ≤ m ∧ 0 < n ∧ StrictMono p ∧ (∀ j, 0 < p j) ∧
      (∀ i, 0 < q i) ∧ Function.Injective q ∧ (∀ j, 0 < w j) ∧ 0 < W ∧
      (∃ j, w j ≤ W) ∧ n ≤ C ∧ C ≤ n * pMax p ∧
      (∃ x s, ILP3Feasible p w q C W x s ∧ 0 < ilpObjective x) ∧
      ¬ ∃ x, ILP0RejFeasible p w q C W x := by
  have hpmax : 13 ≤ pMax ceP4 := le_pMax ceP4 3
  refine ⟨2, 4, ceP4, ceW4, ceQ2, 7, 1, by omega, by omega, by decide, by decide, by decide,
    by decide, by decide, by omega, ⟨0, by decide⟩, by omega, by omega, ?_, ?_⟩
  · refine ⟨ceX3, ceS3, ⟨by decide, by decide, by decide, fun i => by fin_cases i <;> decide⟩, ?_⟩
    rw [ilpObjective_eq]
    decide
  · rintro ⟨x, hx⟩
    have hrej_zero : ∀ j : Fin 4, j ≠ 0 → x 0 j = 0 := by
      intro j hj
      have hle : ceW4 j * x 0 j ≤ ∑ k : Fin 4, ceW4 k * x 0 k :=
        Finset.single_le_sum (f := fun k => ceW4 k * x 0 k) (fun _ _ => Nat.zero_le _) (mem_univ j)
      have hw : ceW4 j = 10 := by fin_cases j <;> simp_all [ceW4]
      rw [hw] at hle
      have hW := hx.rejWeight
      omega
    have hsched : ∀ j : Fin 4, j ≠ 0 → ∑ i : Fin 2, x i.succ j = 1 := by
      intro j hj
      have ha := hx.assign j
      rw [Fin.sum_univ_succ, hrej_zero j hj, zero_add] at ha
      exact ha
    have hsum_ge :
        36 ≤ ∑ i : Fin 2, ∑ j : Fin 4, ceP4 j * x i.succ j := by
      rw [Finset.sum_comm]
      have h0 : ∑ j : Fin 4, ∑ i : Fin 2, ceP4 j * x i.succ j =
          ∑ j : Fin 4, ceP4 j * ∑ i : Fin 2, x i.succ j :=
        Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      rw [h0, Fin.sum_univ_four, hsched 1 (by decide), hsched 2 (by decide), hsched 3 (by decide)]
      simp only [mul_one]
      have h1' : ceP4 1 = 11 := rfl
      have h2' : ceP4 2 = 12 := rfl
      have h3' : ceP4 3 = 13 := rfl
      omega
    have hsum_le : ∑ i : Fin 2, ∑ j : Fin 4, ceP4 j * x i.succ j ≤ ∑ i : Fin 2, ceQ2 i * 7 :=
      Finset.sum_le_sum fun i _ => hx.machineLoad i
    have hR : ∑ i : Fin 2, ceQ2 i * 7 = 35 := by decide
    omega

/-- Formal refutation of Lemma 2 (`main.tex:348-350`) for `ILP_3` (`Qm | rej | C_max`). -/
theorem not_lemma_ilp3 :
    ¬ (∀ (m n : ℕ) (p w : Fin n → ℕ) (q : Fin m → ℕ) (C W : ℕ),
        2 ≤ m → 0 < n → StrictMono p → (∀ j, 0 < p j) →
        (∀ i, 0 < q i) → Function.Injective q → (∀ j, 0 < w j) → 0 < W →
        (∃ j, w j ≤ W) → n ≤ C → C ≤ n * pMax p →
        (∃ x s, ILP3Feasible p w q C W x s ∧ 0 ≤ ilpObjective x) →
        ∃ x, ILP0RejFeasible p w q C W x) := by
  intro h
  obtain ⟨m, n, p, w, q, C, W, hm, hn, hpM, hpP, hqP, hqI, hwP, hWP, hrej1, hClo, hChi,
    ⟨x, s, h3, hobj⟩, hno⟩ := exists_ilp3_counterexample
  exact hno (h m n p w q C W hm hn hpM hpP hqP hqI hwP hWP hrej1 hClo hChi
    ⟨x, s, h3, le_of_lt hobj⟩)

/-! ## Refutation of Lemma 3 (`lem:ReleaseDates`, `ILP_4`, `main.tex:416-419`) -/

private def ceR5 : Fin 5 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 0

private def ceRVals2 : Fin 2 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1

private def ceS4Rel : Fin 2 → Fin 2 → ℕ := fun i k =>
  if i.val = 0 then
    if k.val = 0 then 0 else 15
  else
    if k.val = 0 then 1 else 16

/-- Standing-hypothesis non-vacuity for Lemma 3 (`Qm | r_j ≥ 0 | C_max`, `main.tex:386-419`). -/
theorem ilp4_standing_hyps_nonvacuous :
    ∃ (m n rNum : ℕ) (p r : Fin n → ℕ) (rVals : Fin rNum → ℕ) (q : Fin m → ℕ) (C : ℕ),
      2 ≤ m ∧ 0 < n ∧ 2 ≤ rNum ∧ StrictMono p ∧ (∀ j, 0 < p j) ∧
      (∀ i, 0 < q i) ∧ StrictMono rVals ∧ Set.range r = Set.range rVals ∧
      n ≤ C ∧ C ≤ n * pMax p ∧
      Nonempty (ReleaseSchedule p r q C) ∧
      (∃ x s, ILP4LiteralFeasible p r rVals q C x s ∧
        ILP4ScaledFeasible p r rVals q C x s ∧ 0 ≤ ilpObjective x) := by
  have hpmax : 14 ≤ pMax ceP5 := le_pMax ceP5 4
  have hrange : Set.range ceR5 = Set.range ceRVals2 := by
    ext v
    simp only [Set.mem_range]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨0, rfl⟩
    · rintro ⟨k, rfl⟩
      fin_cases k
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
  let σ : Fin 5 → Fin 2 := fun j => if j.val ≤ 2 then 0 else 1
  let qUnit : Fin 2 → ℕ := fun _ => 1
  have hS : Nonempty (ReleaseSchedule ceP5 ceR5 qUnit 30) := by
    rw [releaseSchedule_iff_suffix_bound ceP5 ceR5 ceRVals2 qUnit 30
      (fun _ => Nat.one_pos) (by decide) hrange]
    exact ⟨σ, fun i k => by fin_cases i <;> fin_cases k <;> decide⟩
  obtain ⟨x, s, hsc, hobj⟩ := ilp4Scaled_of_releaseSchedule
    (fun _ => Nat.one_pos) (by decide) hrange hS
  have hlit : ILP4LiteralFeasible ceP5 ceR5 ceRVals2 qUnit 30 x s :=
    ⟨hsc.typeCount, fun i k => by simpa [qUnit] using hsc.releaseLoad i k⟩
  exact ⟨2, 5, 2, ceP5, ceR5, ceRVals2, qUnit, 30, by omega, by omega, by omega,
    by decide, by decide, fun _ => Nat.one_pos, by decide, hrange, by omega,
    by omega, hS, ⟨x, s, hlit, hsc, by omega⟩⟩

/-- Explicit counterexample to Lemma 3 (`lem:ReleaseDates`, `main.tex:416-419`): with `m = 2`,
`n = 5`, `r_# = 2` distinct release dates `rVals = (0, 1)`, `q = (1, 1)`, `p = (1, 2, 12, 13, 14)`,
and `C = 17`, both the literal (`q_i C - r^{(k)}`) and speed-scaled (`q_i (C - r^{(k)})`)
formulations of `ILP_4` coincide and admit a binary feasible solution with `Z(x) = 2400 > 0`,
whereas no feasible solution with `∀ j, ∑_i x_{i,j} = 1` exists (`∑ p_j = 42 > 34 = 2 C`). -/
theorem exists_ilp4_counterexample :
    ∃ (m n rNum : ℕ) (p r : Fin n → ℕ) (rVals : Fin rNum → ℕ) (q : Fin m → ℕ) (C : ℕ),
      2 ≤ m ∧ 0 < n ∧ 2 ≤ rNum ∧ StrictMono p ∧ (∀ j, 0 < p j) ∧
      (∀ i, 0 < q i) ∧ StrictMono rVals ∧ Set.range r = Set.range rVals ∧
      n ≤ C ∧ C ≤ n * pMax p ∧
      (∃ x s, ILP4LiteralFeasible p r rVals q C x s ∧
        ILP4ScaledFeasible p r rVals q C x s ∧ 0 < ilpObjective x) ∧
      (¬ ∃ x s, ILP4LiteralFeasible p r rVals q C x s ∧ ∀ j, ∑ i, x i j = 1) ∧
      (¬ ∃ x s, ILP4ScaledFeasible p r rVals q C x s ∧ ∀ j, ∑ i, x i j = 1) := by
  have hpmax : 14 ≤ pMax ceP5 := le_pMax ceP5 4
  have hrange : Set.range ceR5 = Set.range ceRVals2 := by
    ext v
    simp only [Set.mem_range]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨0, rfl⟩
    · rintro ⟨k, rfl⟩
      fin_cases k
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
  have hno_unit :
      ∀ (x : Fin 2 → Fin 5 → ℕ) (s : Fin 2 → Fin 2 → ℕ),
        (∀ i : Fin 2,
          ((∑ k' : Fin 2 with (0 : Fin 2) ≤ k',
              ∑ j : Fin 5 with ceR5 j = ceRVals2 k', ceP5 j * x i j + s i 0 : ℕ) : ℤ) = 17) →
        (∀ j : Fin 5, ∑ i : Fin 2, x i j = 1) → False := by
    intro x s hload hunit
    have hsplit : ∀ i : Fin 2,
        ∑ k' : Fin 2 with (0 : Fin 2) ≤ k',
            ∑ j : Fin 5 with ceR5 j = ceRVals2 k', ceP5 j * x i j =
          ∑ j : Fin 5, ceP5 j * x i j := by
      intro i
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j
        simp only [mem_biUnion, mem_filter, mem_univ, true_and, iff_true]
        fin_cases j
        · exact ⟨1, Fin.zero_le _, rfl⟩
        · exact ⟨0, Fin.zero_le _, rfl⟩
        · exact ⟨0, Fin.zero_le _, rfl⟩
        · exact ⟨0, Fin.zero_le _, rfl⟩
        · exact ⟨0, Fin.zero_le _, rfl⟩
      · intro k₁ _ k₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro j h₁ h₂
        have hr1 := (mem_filter.mp h₁).2
        have hr2 := (mem_filter.mp h₂).2
        have hinj : Function.Injective ceRVals2 := by decide
        exact hne (hinj (hr1.symm.trans hr2))
    have hle : ∀ i : Fin 2, ∑ j : Fin 5, ceP5 j * x i j ≤ 17 := by
      intro i
      have hi := hload i
      rw [hsplit i] at hi
      omega
    have htotal : ∑ j : Fin 5, ceP5 j = ∑ i : Fin 2, ∑ j : Fin 5, ceP5 j * x i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, hunit j, mul_one]
    have hsum_le : ∑ i : Fin 2, ∑ j : Fin 5, ceP5 j * x i j ≤ ∑ _i : Fin 2, 17 :=
      Finset.sum_le_sum fun i _ => hle i
    have hL : ∑ j : Fin 5, ceP5 j = 42 := by decide
    have hR : ∑ _i : Fin 2, 17 = 34 := by decide
    omega
  refine ⟨2, 5, 2, ceP5, ceR5, ceRVals2, fun _ => 1, 17, by omega, by omega, by omega,
    by decide, by decide, fun _ => Nat.one_pos, by decide, hrange, by omega, by omega, ?_, ?_, ?_⟩
  · refine ⟨ceX5, ceS4Rel,
      ⟨fun k => by fin_cases k <;> decide, fun i k => by fin_cases i <;> fin_cases k <;> decide⟩,
      ⟨fun k => by fin_cases k <;> decide, fun i k => by fin_cases i <;> fin_cases k <;> decide⟩,
      ?_⟩
    rw [ilpObjective_eq]
    decide
  · rintro ⟨x, s, hfeas, hunit⟩
    exact hno_unit x s (fun i => by simpa [ceRVals2] using hfeas.releaseLoad i 0) hunit
  · rintro ⟨x, s, hfeas, hunit⟩
    exact hno_unit x s (fun i => by simpa [ceRVals2] using hfeas.releaseLoad i 0) hunit

/-- Formal refutation of Lemma 3 (`lem:ReleaseDates`, `main.tex:416-419`) for literal `ILP_4`
(and simultaneously for speed-scaled `ILP_4`, see `not_lemma_releaseDates_scaled`). -/
theorem not_lemma_releaseDates :
    ¬ (∀ (m n rNum : ℕ) (p r : Fin n → ℕ) (rVals : Fin rNum → ℕ) (q : Fin m → ℕ) (C : ℕ),
        2 ≤ m → 0 < n → 2 ≤ rNum → StrictMono p → (∀ j, 0 < p j) →
        (∀ i, 0 < q i) → StrictMono rVals → Set.range r = Set.range rVals →
        n ≤ C → C ≤ n * pMax p →
        (∃ x s, ILP4LiteralFeasible p r rVals q C x s ∧ 0 ≤ ilpObjective x) →
        ∃ x s, ILP4LiteralFeasible p r rVals q C x s ∧ ∀ j, ∑ i, x i j = 1) := by
  intro h
  obtain ⟨m, n, rNum, p, r, rVals, q, C, hm, hn, hrn, hpM, hpP, hqP, hrM, hrR, hClo, hChi,
    ⟨x, s, hlit, _, hobj⟩, hnoLit, _⟩ := exists_ilp4_counterexample
  exact hnoLit (h m n rNum p r rVals q C hm hn hrn hpM hpP hqP hrM hrR hClo hChi
    ⟨x, s, hlit, le_of_lt hobj⟩)

/-- Formal refutation of Lemma 3 (`lem:ReleaseDates`, `main.tex:416-419`) even after correcting
the release-date RHS to the speed-scaled bound `q_i (C - r^{(k)})`. -/
theorem not_lemma_releaseDates_scaled :
    ¬ (∀ (m n rNum : ℕ) (p r : Fin n → ℕ) (rVals : Fin rNum → ℕ) (q : Fin m → ℕ) (C : ℕ),
        2 ≤ m → 0 < n → 2 ≤ rNum → StrictMono p → (∀ j, 0 < p j) →
        (∀ i, 0 < q i) → StrictMono rVals → Set.range r = Set.range rVals →
        n ≤ C → C ≤ n * pMax p →
        (∃ x s, ILP4ScaledFeasible p r rVals q C x s ∧ 0 ≤ ilpObjective x) →
        ∃ x s, ILP4ScaledFeasible p r rVals q C x s ∧ ∀ j, ∑ i, x i j = 1) := by
  intro h
  obtain ⟨m, n, rNum, p, r, rVals, q, C, hm, hn, hrn, hpM, hpP, hqP, hrM, hrR, hClo, hChi,
    ⟨x, s, _, hsc, hobj⟩, _, hnoSc⟩ := exists_ilp4_counterexample
  exact hnoSc (h m n rNum p r rVals q C hm hn hrn hpM hpP hqP hrM hrR hClo hChi
    ⟨x, s, hsc, le_of_lt hobj⟩)

/-! ## Refutation of Lemma 4 (`lem:Eligable`, `ILP_5`, `main.tex:459-462`) -/

private def ceElig5 : Fin 5 → Finset (Fin 2) := fun j =>
  if j.val = 0 then {0} else {0, 1}

private def ceTVals2 : Fin 2 → Finset (Fin 2)
  | ⟨0, _⟩ => {0}
  | ⟨1, _⟩ => {0, 1}

private def ceS5 : Fin 2 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1

/-- Standing-hypothesis non-vacuity for Lemma 4 (`Rm | p_{i,j} ∈ {p_j, ∞} | C_max`,
`main.tex:436-462`). -/
theorem ilp5_standing_hyps_nonvacuous :
    ∃ (m n tNum : ℕ) (p : Fin n → ℕ) (elig : Fin n → Finset (Fin m))
      (tVals : Fin tNum → Finset (Fin m)) (C : ℕ),
      2 ≤ m ∧ 0 < n ∧ 2 ≤ tNum ∧ StrictMono p ∧ (∀ j, 0 < p j) ∧
      (∀ j, (elig j).Nonempty) ∧ Function.Injective tVals ∧
      Set.range elig = Set.range tVals ∧ n ≤ C ∧ C ≤ n * pMax p ∧
      (∃ σ, eligibleFeasible p elig C σ) ∧
      (∃ x s, ILP5Feasible p elig tVals C x s ∧ 0 ≤ ilpObjective x) := by
  have hpmax : 14 ≤ pMax ceP5 := le_pMax ceP5 4
  have hrange : Set.range ceElig5 = Set.range ceTVals2 := by
    ext S
    simp only [Set.mem_range]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨k, rfl⟩
      fin_cases k
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  let σ : Fin 5 → Fin 2 := fun j => if j.val ≤ 2 then 0 else 1
  have hfeas : eligibleFeasible ceP5 ceElig5 30 σ := by
    rw [eligibleFeasible_iff]
    exact ⟨fun j => by fin_cases j <;> decide,
      fun i => by rw [relatedLoad_eq]; fin_cases i <;> decide⟩
  obtain ⟨x, s, h5, hobj⟩ := ilp5_of_eligibleFeasible (tVals := ceTVals2) hfeas
  exact ⟨2, 5, 2, ceP5, ceElig5, ceTVals2, 30, by omega, by omega, by omega, by decide, by decide,
    fun j => by fin_cases j <;> decide, by decide, hrange, by omega, by omega,
    ⟨σ, hfeas⟩, ⟨x, s, h5, by omega⟩⟩

/-- Explicit counterexample to Lemma 4 (`lem:Eligable`, `main.tex:459-462`): with `m = 2`, `n = 5`,
`t_# = 2` distinct nonempty eligibility sets (`{0}` and `{0, 1}`), `p = (1, 2, 12, 13, 14)`, and
`C = 17`, `ILP_5` admits a binary feasible solution with `Z(x) = 2400 > 0`, whereas no feasible
solution with `∀ j, ∑_{i ∈ M(j)} x_{i,j} = 1` exists (`∑ p_j = 42 > 34 = 2 C`). -/
theorem exists_ilp5_counterexample :
    ∃ (m n tNum : ℕ) (p : Fin n → ℕ) (elig : Fin n → Finset (Fin m))
      (tVals : Fin tNum → Finset (Fin m)) (C : ℕ),
      2 ≤ m ∧ 0 < n ∧ 2 ≤ tNum ∧ StrictMono p ∧ (∀ j, 0 < p j) ∧
      (∀ j, (elig j).Nonempty) ∧ Function.Injective tVals ∧
      Set.range elig = Set.range tVals ∧ n ≤ C ∧ C ≤ n * pMax p ∧
      (∃ x s, ILP5Feasible p elig tVals C x s ∧ 0 < ilpObjective x) ∧
      ¬ ∃ x s, ILP5Feasible p elig tVals C x s ∧ ∀ j, ∑ i ∈ elig j, x i j = 1 := by
  have hpmax : 14 ≤ pMax ceP5 := le_pMax ceP5 4
  have hrange : Set.range ceElig5 = Set.range ceTVals2 := by
    ext S
    simp only [Set.mem_range]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨k, rfl⟩
      fin_cases k
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  refine ⟨2, 5, 2, ceP5, ceElig5, ceTVals2, 17, by omega, by omega, by omega, by decide, by decide,
    fun j => by fin_cases j <;> decide, by decide, hrange, by omega, by omega, ?_, ?_⟩
  · refine ⟨ceX5, ceS5,
      ⟨fun i j hi => by fin_cases i <;> fin_cases j <;> simp_all [ceElig5, ceX5],
       fun k => by fin_cases k <;> decide,
       fun i => by fin_cases i <;> decide⟩, ?_⟩
    rw [ilpObjective_eq]
    decide
  · rintro ⟨x, s, h5, hunit⟩
    have htotal :
        ∑ j : Fin 5, ceP5 j = ∑ i : Fin 2, ∑ j : Fin 5 with i ∈ ceElig5 j, ceP5 j * x i j := by
      have hcomm :
          ∑ i : Fin 2, ∑ j : Fin 5 with i ∈ ceElig5 j, ceP5 j * x i j =
            ∑ j : Fin 5, ∑ i ∈ ceElig5 j, ceP5 j * x i j := by
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext i
        simp
      rw [hcomm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, hunit j, mul_one]
    have hsum_le :
        ∑ i : Fin 2, ∑ j : Fin 5 with i ∈ ceElig5 j, ceP5 j * x i j ≤ ∑ _i : Fin 2, 17 :=
      Finset.sum_le_sum fun i _ => by have := h5.machineLoad i; omega
    have hL : ∑ j : Fin 5, ceP5 j = 42 := by decide
    have hR : ∑ _i : Fin 2, 17 = 34 := by decide
    omega

/-- Formal refutation of Lemma 4 (`lem:Eligable`, `main.tex:459-462`) for `ILP_5`. -/
theorem not_lemma_eligible :
    ¬ (∀ (m n tNum : ℕ) (p : Fin n → ℕ) (elig : Fin n → Finset (Fin m))
        (tVals : Fin tNum → Finset (Fin m)) (C : ℕ),
        2 ≤ m → 0 < n → 2 ≤ tNum → StrictMono p → (∀ j, 0 < p j) →
        (∀ j, (elig j).Nonempty) → Function.Injective tVals →
        Set.range elig = Set.range tVals → n ≤ C → C ≤ n * pMax p →
        (∃ x s, ILP5Feasible p elig tVals C x s ∧ 0 ≤ ilpObjective x) →
        ∃ x s, ILP5Feasible p elig tVals C x s ∧ ∀ j, ∑ i ∈ elig j, x i j = 1) := by
  intro h
  obtain ⟨m, n, tNum, p, elig, tVals, C, hm, hn, htn, hpM, hpP, helig, htinj, htrange,
    hClo, hChi, ⟨x, s, h5, hobj⟩, hno⟩ := exists_ilp5_counterexample
  exact hno (h m n tNum p elig tVals C hm hn htn hpM hpP helig htinj htrange hClo hChi
    ⟨x, s, h5, le_of_lt hobj⟩)

end Papers.arxiv_2602_06514
