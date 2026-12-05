module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamya Alif, Raian Tasnim Saoda, Sumaiya
   Afrin, Md. Rawha Siddiqi Riad, Md. Tanzeem Rahat, Md Manzurul Hasan, "Competitive Analysis of
   Online Facility Assignment Algorithms on Discrete Grid Graphs: Performance Bounds and
   Remediation Strategies", arXiv:2602.05953, https://arxiv.org/abs/2602.05953. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2602_05953.BMCFThreeFacilityBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Refutation of Lemma `lem:bmcf-lb` (Section 5.7, `main.tex:477-533`)

Building on the universal constant competitive-ratio upper bound `bmcf_threeFacility_upper_bound`
in `BMCFThreeFacilityBound.lean`, this module formally refutes Lemma `lem:bmcf-lb`
(`main.tex:490-508`) of `arXiv:2602.05953` under standard Lean axioms:

1. **Pointwise and exact quantified refutations (`lem_bmcf_lb_refuted`,
   `lem_bmcf_lb_literal_refuted`)**: for every `C ≥ 1`, `Δ ≥ 8`, and any batching parameters
   `(B, τ)` (in particular any `B ≥ C`), no feasible timed request sequence admits an Algorithm-1
   BMCF execution with `C * Δ ≤ exec.totalCost` and `OPT(reqs) ≤ C`.
2. **Asymptotic `Ω(Δ)` refutation (`lem_bmcf_lb_not_omega_delta`)**: no positive constant `κ > 0`
   realizes `κ * Δ * OPT(σ) ≤ BMCF(σ)` for arbitrarily large `Δ` on this 3-facility setup.
3. **Exact diagnosis of the proof's 3-batch sequence (`lem_bmcf_lb_prelude_sequence_opt_eq_bmcf`)**:
   on the proof's prelude + Batch 1 + Batch 2 sequence (`3 * C` total requests), every feasible
   offline assignment also pays at least `C * Δ`, so `OPT(σ) = C * Δ = BMCF(σ)` (ratio `1`).
4. **Unconditional non-vacuity (`lem_bmcf_lb_standing_hypotheses_nonvacuous`)**: concrete
   `3 × 12` collinear grid witness (`C = 2`, `Δ = 10`, `B = 2`, `τ = 2`) with an explicit
   nontrivial Algorithm-1 execution.
-/

public section

namespace Papers.arxiv_2602_05953

/-! ### Prefix Monotonicity of `optCost` and Case-2 Refutations of Lemma `lem:bmcf-lb` -/

private theorem optCost_le_of_prefix {r c k : ℕ} (inst : OFAInstance r c k)
    {n₁ n₂ : ℕ} (h12 : n₁ ≤ n₂) {σ₁ : Fin n₁ → Fin r × Fin c} {σ₂ : Fin n₂ → Fin r × Fin c}
    (hpref : ∀ i : Fin n₁, σ₁ i = σ₂ ⟨i.val, by omega⟩)
    (hfeas : n₂ ≤ ∑ f : Fin k, inst.cap f) :
    inst.optCost σ₁ ≤ inst.optCost σ₂ := by
  obtain ⟨φ₂, hφ₂_opt, hφ₂_cost⟩ := inst.exists_isOfflineOptimal σ₂ hfeas
  have hφ₂_feas := (inst.isOfflineOptimal_iff.mp hφ₂_opt).1
  let φ₁ : Fin n₁ → Fin k := fun i => φ₂ ⟨i.val, by omega⟩
  have hφ₁_feas : inst.IsFeasibleAssignment φ₁ := by
    rw [OFAInstance.isFeasibleAssignment_iff]
    intro f
    have h2 := (OFAInstance.isFeasibleAssignment_iff inst).mp hφ₂_feas f
    refine le_trans ?_ h2
    rw [OFAInstance.assignCount_eq_card_filter, OFAInstance.assignCount_eq_card_filter]
    refine Finset.card_le_card_of_injOn (fun i : Fin n₁ => (⟨i.val, by omega⟩ : Fin n₂)) ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
  have hcost_le : inst.assignmentCost σ₁ φ₁ ≤ inst.assignmentCost σ₂ φ₂ := by
    rw [OFAInstance.assignmentCost_eq_sum, OFAInstance.assignmentCost_eq_sum]
    have hinj : Function.Injective (fun i : Fin n₁ => (⟨i.val, by omega⟩ : Fin n₂)) :=
      fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)
    have hmap := Finset.sum_image (f := fun j : Fin n₂ => manhattanDist (σ₂ j) (inst.loc (φ₂ j)))
      (s := (Finset.univ : Finset (Fin n₁))) (g := fun i : Fin n₁ => (⟨i.val, by omega⟩ : Fin n₂))
      (fun _ _ _ _ h => hinj h)
    have hsub := Finset.sum_le_sum_of_subset
      (f := fun j : Fin n₂ => manhattanDist (σ₂ j) (inst.loc (φ₂ j)))
      (Finset.subset_univ (Finset.univ.image fun i : Fin n₁ => (⟨i.val, by omega⟩ : Fin n₂)))
    rw [hmap] at hsub
    have heq :
        ∑ i : Fin n₁, manhattanDist (σ₁ i) (inst.loc (φ₁ i)) =
          ∑ i : Fin n₁, manhattanDist (σ₂ ⟨i.val, by omega⟩) (inst.loc (φ₂ ⟨i.val, by omega⟩)) :=
      Finset.sum_congr rfl fun i _ => by rw [hpref i]
    rw [heq]
    exact hsub
  calc inst.optCost σ₁ ≤ inst.assignmentCost σ₁ φ₁ := inst.optCost_le_of_feasible σ₁ hφ₁_feas
    _ ≤ inst.assignmentCost σ₂ φ₂ := hcost_le
    _ = inst.optCost σ₂ := hφ₂_cost

/-- **Pointwise Refutation of Lemma `lem:bmcf-lb` (`main.tex:490-508`)**:
Under all standing and local hypotheses of the Section 5.7 3-facility grid-line setup
(`1 ≤ C`, `8 ≤ Δ`, `d(f₀, f₁) = 1`, `d(f₁, f₂) = Δ`, uniform capacity `C`), for **every** pair
of batching parameters `(B, τ)` (in particular any `B ≥ C`) and either end-of-stream flushing
mode `flushEnd`, there is **no** feasible timed request sequence `reqs` and Algorithm-1 BMCF
execution `exec` satisfying both `C * Δ ≤ exec.totalCost` and `OPT(reqs) ≤ C`. -/
theorem lem_bmcf_lb_refuted {r c C Δ : ℕ} (hC : 1 ≤ C) (hΔ : 8 ≤ Δ)
    (f₀ f₁ f₂ : Fin r × Fin c)
    (h01 : manhattanDist f₀ f₁ = 1) (h12 : manhattanDist f₁ f₂ = Δ)
    (B τ : ℕ) (flushEnd : Bool) :
    ¬ ∃ (reqs : List (TimedRequest r c)) (m : ℕ)
        (exec : BMCFExecution (threeFacilityInstance f₀ f₁ f₂ C) m),
      exec.IsAlg1Execution B τ flushEnd reqs ∧
      reqs.length ≤ 3 * C ∧
      C * Δ ≤ exec.totalCost ∧
      (threeFacilityInstance f₀ f₁ f₂ C).optCost
        (fun i : Fin reqs.length => (reqs[i]).loc) ≤ C := by
  rintro ⟨reqs, m, exec, halg, hlen, hbmcf, hopt⟩
  have hpref_list : List.ofFn exec.requestSeq <+: reqs.map TimedRequest.loc := by
    rw [← exec.batchesAsList_flatten_eq, (exec.isAlg1Execution_iff B τ flushEnd reqs).mp halg]
    exact bufferBatches_flatten_prefix B τ flushEnd reqs
  have hlen_le : exec.totalReqs ≤ reqs.length := by
    have h1 := hpref_list.length_le
    simpa [List.length_ofFn, List.length_map] using h1
  have hpref_pt : ∀ i : Fin exec.totalReqs,
      exec.requestSeq i = (reqs[i.val]'(by omega)).loc := by
    intro i
    obtain ⟨tail, htail⟩ := hpref_list
    have hget := congrArg (fun l => l[i.val]?) htail
    rw [List.getElem?_append_left (by simp [i.isLt]), List.getElem?_ofFn,
      List.getElem?_map, List.getElem?_eq_getElem (by omega)] at hget
    simp only [i.isLt, ↓reduceDIte, Option.map_some, Option.some.injEq] at hget
    exact hget
  have hopt_comm : (threeFacilityInstance f₀ f₁ f₂ C).optCost exec.requestSeq ≤ C := by
    have hfeas : reqs.length ≤ ∑ f : Fin 3, (threeFacilityInstance f₀ f₁ f₂ C).cap f := by
      rw [threeFacilityInstance_sum_cap]; exact hlen
    exact le_trans
      (optCost_le_of_prefix (threeFacilityInstance f₀ f₁ f₂ C) hlen_le hpref_pt hfeas) hopt
  have hub := bmcf_threeFacility_upper_bound h01 h12 (by omega) exec
  have h1 : (Δ - 2) * (C * Δ) ≤ (Δ - 2) * exec.totalCost := Nat.mul_le_mul_left (Δ - 2) hbmcf
  have h2 : (5 * Δ + 6) * (threeFacilityInstance f₀ f₁ f₂ C).optCost exec.requestSeq ≤
      (5 * Δ + 6) * C := Nat.mul_le_mul_left (5 * Δ + 6) hopt_comm
  have h3 : (Δ - 2) * (C * Δ) ≤ (5 * Δ + 6) * C := le_trans (le_trans h1 hub) h2
  have h4 : ((Δ - 2) * Δ) * C ≤ (5 * Δ + 6) * C := by
    have heq : (Δ - 2) * (C * Δ) = ((Δ - 2) * Δ) * C := by ring
    omega
  have h5 : (Δ - 2) * Δ ≤ 5 * Δ + 6 := Nat.le_of_mul_le_mul_right h4 (by omega)
  have h6 : 6 * Δ ≤ (Δ - 2) * Δ := Nat.mul_le_mul_right Δ (by omega)
  omega

/-- **Exact Quantified Negation of Lemma `lem:bmcf-lb` (`main.tex:490-493`)**:
Direct logical negation of the lemma's quantified assertion `"for any batch size B ≥ C and
timeout τ, there exists a request sequence with BMCF ≥ C · Δ and OPT ≤ C"`. -/
theorem lem_bmcf_lb_literal_refuted {r c C Δ : ℕ} (hC : 1 ≤ C) (hΔ : 8 ≤ Δ)
    (f₀ f₁ f₂ : Fin r × Fin c)
    (h01 : manhattanDist f₀ f₁ = 1) (h12 : manhattanDist f₁ f₂ = Δ)
    (flushEnd : Bool) :
    ¬ ∀ B τ : ℕ, C ≤ B →
      ∃ (reqs : List (TimedRequest r c)) (m : ℕ)
        (exec : BMCFExecution (threeFacilityInstance f₀ f₁ f₂ C) m),
      exec.IsAlg1Execution B τ flushEnd reqs ∧
      reqs.length ≤ 3 * C ∧
      C * Δ ≤ exec.totalCost ∧
      (threeFacilityInstance f₀ f₁ f₂ C).optCost
        (fun i : Fin reqs.length => (reqs[i]).loc) ≤ C :=
  fun h => lem_bmcf_lb_refuted hC hΔ f₀ f₁ f₂ h01 h12 C 0 flushEnd (h C 0 le_rfl)

/-- **Refutation of the `Ω(Δ)` Competitive-Ratio Consequence (`main.tex:492-493`)**:
No positive constant `κ > 0` exists such that for all sufficiently large `Δ`, some 3-facility
grid instance (`d(f₀, f₁) = 1`, `d(f₁, f₂) = Δ`, uniform capacity `C ≥ 1`) and BMCF execution
achieve `κ * Δ * OPT(σ) ≤ BMCF(σ)` with `OPT(σ) > 0`. -/
theorem lem_bmcf_lb_not_omega_delta :
    ¬ ∃ κ : ℝ, 0 < κ ∧ ∃ Δ₀ : ℕ, ∀ Δ : ℕ, Δ₀ ≤ Δ →
      ∃ (r c C m : ℕ) (f₀ f₁ f₂ : Fin r × Fin c)
        (exec : BMCFExecution (threeFacilityInstance f₀ f₁ f₂ C) m),
        1 ≤ C ∧
        manhattanDist f₀ f₁ = 1 ∧
        manhattanDist f₁ f₂ = Δ ∧
        0 < (threeFacilityInstance f₀ f₁ f₂ C).optCost exec.requestSeq ∧
        κ * (Δ : ℝ) * ((threeFacilityInstance f₀ f₁ f₂ C).optCost exec.requestSeq : ℝ) ≤
          (exec.totalCost : ℝ) := by
  rintro ⟨κ, hκ, Δ₀, hΩ⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (8 / κ)
  let Δ : ℕ := max (max Δ₀ 8) N
  have hΔ₀ : Δ₀ ≤ Δ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hΔ8 : 8 ≤ Δ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hΔN : N ≤ Δ := le_max_right _ _
  obtain ⟨r, c, C, m, f₀, f₁, f₂, exec, _, h01, h12, hopt_pos, hratio⟩ := hΩ Δ hΔ₀
  have hub := bmcf_threeFacility_upper_bound h01 h12 (by omega) exec
  have h8 : exec.totalCost ≤ 8 * (threeFacilityInstance f₀ f₁ f₂ C).optCost exec.requestSeq := by
    have hle1 : 5 * Δ + 6 ≤ (Δ - 2) * 8 := by omega
    have hle2 : (Δ - 2) * exec.totalCost ≤
        (Δ - 2) * (8 * (threeFacilityInstance f₀ f₁ f₂ C).optCost exec.requestSeq) := by
      have heq : (Δ - 2) * (8 * (threeFacilityInstance f₀ f₁ f₂ C).optCost exec.requestSeq) =
          ((Δ - 2) * 8) * (threeFacilityInstance f₀ f₁ f₂ C).optCost exec.requestSeq := by ring
      rw [heq]
      exact le_trans hub (Nat.mul_le_mul_right _ hle1)
    exact Nat.le_of_mul_le_mul_left hle2 (by omega)
  have h8r : (exec.totalCost : ℝ) ≤
      8 * ((threeFacilityInstance f₀ f₁ f₂ C).optCost exec.requestSeq : ℝ) := by
    exact_mod_cast h8
  have hopt_r : (0 : ℝ) < ((threeFacilityInstance f₀ f₁ f₂ C).optCost exec.requestSeq : ℝ) := by
    exact_mod_cast hopt_pos
  have hκΔ : κ * (Δ : ℝ) ≤ 8 := by nlinarith
  have hΔ_gt : 8 / κ < (Δ : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hΔN)
  have hκΔ_gt : 8 < κ * (Δ : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hΔ_gt hκ
    have hsimp : κ * (8 / κ) = 8 := mul_div_cancel₀ 8 (ne_of_gt hκ)
    linarith
  linarith

/-! ### Exact Diagnosis of the Proof's 3-Batch Prelude Sequence (`main.tex:495-508`) -/

/-- Exact 3-batch sequence from the proof of Lemma `lem:bmcf-lb` (`main.tex:498-505`):
Prelude = `C` requests at `f₀`, Batch 1 = `C` requests at `f₁`, Batch 2 = `C` requests at `f₁`. -/
def preludeBatchReq {r c : ℕ} (f₀ f₁ : Fin r × Fin c) (C : ℕ) :
    Fin 3 → Fin C → Fin r × Fin c
  | 0, _ => f₀
  | 1, _ => f₁
  | 2, _ => f₁

/-- **Exact Diagnosis of the Proof Error in Lemma `lem:bmcf-lb` (`main.tex:495-508`)**:
On the exact 3-batch sequence from the paper's proof (`C` prelude requests at `f₀`, followed by
`C` requests at `f₁`, followed by `C` requests at `f₁`) with `d(f₀, f₁) = 1`, `d(f₁, f₂) = Δ`,
and capacities `(C, C, C)`:
1. There is a valid 3-batch BMCF execution `exec` whose batches are
   `[List.replicate C f₀, List.replicate C f₁, List.replicate C f₁]` incurring total cost
   `exec.totalCost = C * Δ` (`0` on the prelude, `0` on Batch 1, `C * Δ` on Batch 2).
2. **However**, EVERY feasible offline assignment on the full `3 * C`-request sequence ALSO incurs
   cost at least `C * Δ`, so `OPT(σ) = C * Δ` (and NOT `≤ C`!). Hence the competitive ratio on the
   proof's sequence is `1`, not `Δ`. -/
theorem lem_bmcf_lb_prelude_sequence_opt_eq_bmcf {r c C Δ : ℕ}
    (f₀ f₁ f₂ : Fin r × Fin c)
    (h01 : manhattanDist f₀ f₁ = 1) (h12 : manhattanDist f₁ f₂ = Δ) :
    ∃ exec : BMCFExecution (threeFacilityInstance f₀ f₁ f₂ C) 3,
      exec.batchesAsList =
        [List.replicate C f₀, List.replicate C f₁, List.replicate C f₁] ∧
      exec.totalCost = C * Δ ∧
      (threeFacilityInstance f₀ f₁ f₂ C).optCost exec.requestSeq = C * Δ := by
  let rem : Fin 4 → Fin 3 → ℕ
    | 0 => ![C, C, C]
    | 1 => ![0, C, C]
    | 2 => ![0, 0, C]
    | 3 => ![0, 0, 0]
  let assign : Fin 3 → Fin C → Fin 3
    | 0, _ => 0
    | 1, _ => 1
    | 2, _ => 2
  have hcnt : ∀ (a b : Fin 3),
      OFAInstance.assignCount (fun _ : Fin C => a) b = if a = b then C else 0 := by
    intro a b
    rw [OFAInstance.assignCount_eq_card_filter]
    by_cases h : a = b
    · subst h; simp
    · simp [h]
  have hopt_batch : ∀ j : Fin 3,
      (threeFacilityInstance f₀ f₁ f₂ C).IsOptimalForCap (rem j.castSucc)
        (preludeBatchReq f₀ f₁ C j) (assign j) := by
    intro j
    rw [OFAInstance.isOptimalForCap_iff]
    match j with
    | 0 =>
      refine ⟨(OFAInstance.isFeasibleForCap_iff).mpr fun f => ?_, fun ψ _ => ?_⟩
      · rw [show assign 0 = fun _ => 0 from rfl, hcnt]
        match f with | 0 => simp [rem] | 1 => simp [rem] | 2 => simp [rem]
      · have h0 : (threeFacilityInstance f₀ f₁ f₂ C).assignmentCost
            (preludeBatchReq f₀ f₁ C 0) (assign 0) = 0 := by
          rw [OFAInstance.assignmentCost_eq_sum]
          exact Finset.sum_eq_zero fun _ _ => by
            simp [preludeBatchReq, assign, threeFacilityInstance_loc]
        rw [h0]
        exact Nat.zero_le _
    | 1 =>
      refine ⟨(OFAInstance.isFeasibleForCap_iff).mpr fun f => ?_, fun ψ _ => ?_⟩
      · rw [show assign 1 = fun _ => 1 from rfl, hcnt]
        match f with | 0 => simp [rem] | 1 => simp [rem] | 2 => simp [rem]
      · have h0 : (threeFacilityInstance f₀ f₁ f₂ C).assignmentCost
            (preludeBatchReq f₀ f₁ C 1) (assign 1) = 0 := by
          rw [OFAInstance.assignmentCost_eq_sum]
          exact Finset.sum_eq_zero fun _ _ => by
            simp [preludeBatchReq, assign, threeFacilityInstance_loc]
        rw [h0]
        exact Nat.zero_le _
    | 2 =>
      refine ⟨(OFAInstance.isFeasibleForCap_iff).mpr fun f => ?_, fun ψ hψ => ?_⟩
      · rw [show assign 2 = fun _ => 2 from rfl, hcnt]
        match f with | 0 => simp [rem] | 1 => simp [rem] | 2 => simp [rem]
      · have hψ_eq : ∀ i : Fin C, ψ i = 2 := by
          intro i
          have h0 : OFAInstance.assignCount ψ 0 ≤ 0 :=
            (OFAInstance.isFeasibleForCap_iff).mp hψ 0
          have h1 : OFAInstance.assignCount ψ 1 ≤ 0 :=
            (OFAInstance.isFeasibleForCap_iff).mp hψ 1
          match hψi : ψ i with
          | 0 =>
            have hpos : 1 ≤ OFAInstance.assignCount ψ 0 := by
              rw [OFAInstance.assignCount_eq_card_filter]
              exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψi⟩⟩
            omega
          | 1 =>
            have hpos : 1 ≤ OFAInstance.assignCount ψ 1 := by
              rw [OFAInstance.assignCount_eq_card_filter]
              exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψi⟩⟩
            omega
          | 2 => rfl
        rw [funext hψ_eq]
  have hrem_succ : ∀ (j : Fin 3) (f : Fin 3),
      rem j.succ f = rem j.castSucc f - OFAInstance.assignCount (assign j) f := by
    intro j f
    match j with
    | 0 =>
      rw [show assign 0 = fun _ => 0 from rfl, hcnt]
      match f with | 0 => simp [rem] | 1 => simp [rem] | 2 => simp [rem]
    | 1 =>
      rw [show assign 1 = fun _ => 1 from rfl, hcnt]
      match f with | 0 => simp [rem] | 1 => simp [rem] | 2 => simp [rem]
    | 2 =>
      rw [show assign 2 = fun _ => 2 from rfl, hcnt]
      match f with | 0 => simp [rem] | 1 => simp [rem] | 2 => simp [rem]
  let exec : BMCFExecution (threeFacilityInstance f₀ f₁ f₂ C) 3 :=
    { batchLen := fun _ => C
      batchReq := preludeBatchReq f₀ f₁ C
      remCap := rem
      remCap_zero := (threeFacilityInstance_cap f₀ f₁ f₂ C).symm
      assign := assign
      assign_optimal := hopt_batch
      remCap_succ := hrem_succ }
  have hbatches : exec.batchesAsList =
      [List.replicate C f₀, List.replicate C f₁, List.replicate C f₁] := by
    rw [exec.batchesAsList_eq]
    change List.ofFn (fun j : Fin 3 => List.ofFn (preludeBatchReq f₀ f₁ C j)) = _
    have hb0 : List.ofFn (preludeBatchReq f₀ f₁ C 0) = List.replicate C f₀ :=
      List.ofFn_const C f₀
    have hb1 : List.ofFn (preludeBatchReq f₀ f₁ C 1) = List.replicate C f₁ :=
      List.ofFn_const C f₁
    have hb2 : List.ofFn (preludeBatchReq f₀ f₁ C 2) = List.replicate C f₁ :=
      List.ofFn_const C f₁
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      hb0, hb1, hb2]
  have hbmcf_cost : exec.totalCost = C * Δ := by
    rw [exec.totalCost_eq_sum, Fin.sum_univ_three]
    have hc0 : (threeFacilityInstance f₀ f₁ f₂ C).assignmentCost
        (preludeBatchReq f₀ f₁ C 0) (assign 0) = 0 := by
      rw [OFAInstance.assignmentCost_eq_sum]
      exact Finset.sum_eq_zero fun _ _ => by
        simp [preludeBatchReq, assign, threeFacilityInstance_loc]
    have hc1 : (threeFacilityInstance f₀ f₁ f₂ C).assignmentCost
        (preludeBatchReq f₀ f₁ C 1) (assign 1) = 0 := by
      rw [OFAInstance.assignmentCost_eq_sum]
      exact Finset.sum_eq_zero fun _ _ => by
        simp [preludeBatchReq, assign, threeFacilityInstance_loc]
    have hc2 : (threeFacilityInstance f₀ f₁ f₂ C).assignmentCost
        (preludeBatchReq f₀ f₁ C 2) (assign 2) = C * Δ := by
      rw [OFAInstance.assignmentCost_eq_sum]
      simp [preludeBatchReq, assign, threeFacilityInstance_loc, h12]
    change (threeFacilityInstance f₀ f₁ f₂ C).assignmentCost
        (preludeBatchReq f₀ f₁ C 0) (assign 0) +
      (threeFacilityInstance f₀ f₁ f₂ C).assignmentCost
        (preludeBatchReq f₀ f₁ C 1) (assign 1) +
      (threeFacilityInstance f₀ f₁ f₂ C).assignmentCost
        (preludeBatchReq f₀ f₁ C 2) (assign 2) = C * Δ
    rw [hc0, hc1, hc2]
    omega
  have hopt_ge : ∀ ψ : Fin exec.totalReqs → Fin 3,
      (threeFacilityInstance f₀ f₁ f₂ C).IsFeasibleAssignment ψ →
        C * Δ ≤ (threeFacilityInstance f₀ f₁ f₂ C).assignmentCost exec.requestSeq ψ := by
    intro ψ hψ
    by_cases hΔ0 : Δ = 0
    · subst hΔ0; simp
    classical
    let ψb : Fin 3 → Fin C → Fin 3 := fun j i => ψ (exec.indexEquiv ⟨j, i⟩)
    let x0 : ℕ := (Finset.univ.filter fun i : Fin C => ψb 0 i = 2).card
    let x1 : ℕ := (Finset.univ.filter fun i : Fin C => ψb 1 i = 2).card +
      (Finset.univ.filter fun i : Fin C => ψb 2 i = 2).card
    let y1 : ℕ := (Finset.univ.filter fun i : Fin C => ψb 1 i = 0).card +
      (Finset.univ.filter fun i : Fin C => ψb 2 i = 0).card
    have htot_reqs : exec.totalReqs = 3 * C := by
      rw [exec.totalReqs_eq_sum, Fin.sum_univ_three]
      change C + C + C = 3 * C
      omega
    have hcnt_split : ∀ g : Fin 3,
        OFAInstance.assignCount ψ g =
          (Finset.univ.filter fun i : Fin C => ψb 0 i = g).card +
          (Finset.univ.filter fun i : Fin C => ψb 1 i = g).card +
          (Finset.univ.filter fun i : Fin C => ψb 2 i = g).card := by
      intro g
      rw [OFAInstance.assignCount_eq_card_filter, Finset.card_filter,
        ← Equiv.sum_comp exec.indexEquiv, Fintype.sum_sigma, Fin.sum_univ_three]
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
    have hcnt_f2 : OFAInstance.assignCount ψ 2 = C := by
      have h0 := (OFAInstance.isFeasibleAssignment_iff _).mp hψ 0
      have h1 := (OFAInstance.isFeasibleAssignment_iff _).mp hψ 1
      have h2 := (OFAInstance.isFeasibleAssignment_iff _).mp hψ 2
      simp only [threeFacilityInstance_cap, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
      have hsum := OFAInstance.sum_assignCount ψ
      rw [Fin.sum_univ_three] at hsum
      omega
    have hsum_f2 : x0 + x1 = C := by
      have hs := hcnt_split 2
      simp only [x0, x1]
      omega
    have hcnt_f1_le : (Finset.univ.filter fun i : Fin C => ψb 1 i = 1).card +
        (Finset.univ.filter fun i : Fin C => ψb 2 i = 1).card ≤ C := by
      have h1 := (OFAInstance.isFeasibleAssignment_iff _).mp hψ 1
      simp only [threeFacilityInstance_cap, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      have hs := hcnt_split 1
      omega
    have hpart12 : ∀ j : Fin 3,
        (Finset.univ.filter fun i : Fin C => ψb j i = 0).card +
        (Finset.univ.filter fun i : Fin C => ψb j i = 1).card +
        (Finset.univ.filter fun i : Fin C => ψb j i = 2).card = C := by
      intro j
      simp only [Finset.card_filter, ← Finset.sum_add_distrib]
      have h1 : ∀ i : Fin C,
          (if ψb j i = 0 then 1 else 0) + (if ψb j i = 1 then 1 else 0) +
            (if ψb j i = 2 then 1 else 0) = 1 := fun i => by
        match ψb j i with
        | 0 => simp
        | 1 => simp
        | 2 => simp
      simp_rw [h1]
      simp
    have hp1 := hpart12 1
    have hp2 := hpart12 2
    have hy1_ge : x0 ≤ y1 := by simp only [x1, y1] at hsum_f2 ⊢; omega
    have hd02 : Δ - 1 ≤ manhattanDist f₀ f₂ := by
      simpa [threeFacilityInstance_loc] using
        threeFacility_near_to_far_ge (C := C) h01 h12 (a := 0) (by decide)
    have hcost_split :
        (threeFacilityInstance f₀ f₁ f₂ C).assignmentCost exec.requestSeq ψ =
          (∑ i : Fin C, manhattanDist f₀ ((threeFacilityInstance f₀ f₁ f₂ C).loc (ψb 0 i))) +
          (∑ i : Fin C, manhattanDist f₁ ((threeFacilityInstance f₀ f₁ f₂ C).loc (ψb 1 i))) +
          (∑ i : Fin C, manhattanDist f₁ ((threeFacilityInstance f₀ f₁ f₂ C).loc (ψb 2 i))) := by
      rw [OFAInstance.assignmentCost_eq_sum, ← Equiv.sum_comp exec.indexEquiv, Fintype.sum_sigma,
        Fin.sum_univ_three]
      simp only [exec.requestSeq_indexEquiv, ψb, exec, preludeBatchReq]
    have h0_ge : x0 * manhattanDist f₀ f₂ ≤
        ∑ i : Fin C, manhattanDist f₀ ((threeFacilityInstance f₀ f₁ f₂ C).loc (ψb 0 i)) := by
      have hle : ∑ i : Fin C, (if ψb 0 i = 2 then manhattanDist f₀ f₂ else 0) ≤
          ∑ i : Fin C, manhattanDist f₀ ((threeFacilityInstance f₀ f₁ f₂ C).loc (ψb 0 i)) :=
        Finset.sum_le_sum fun i _ => by
          split_ifs with h
          · simp [h, threeFacilityInstance_loc]
          · exact Nat.zero_le _
      have heq : ∑ i : Fin C, (if ψb 0 i = 2 then manhattanDist f₀ f₂ else 0) =
          x0 * manhattanDist f₀ f₂ := by
        simp only [x0, Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_zero, add_zero]
      omega
    have h12_ge : ∀ j : Fin 3,
        (Finset.univ.filter fun i : Fin C => ψb j i = 0).card +
          (Finset.univ.filter fun i : Fin C => ψb j i = 2).card * Δ ≤
          ∑ i : Fin C, manhattanDist f₁ ((threeFacilityInstance f₀ f₁ f₂ C).loc (ψb j i)) := by
      intro j
      have hle :
          ∑ i : Fin C, ((if ψb j i = 0 then 1 else 0) + (if ψb j i = 2 then Δ else 0)) ≤
            ∑ i : Fin C, manhattanDist f₁ ((threeFacilityInstance f₀ f₁ f₂ C).loc (ψb j i)) :=
        Finset.sum_le_sum fun i _ => by
          match ψb j i with
          | 0 => simp [threeFacilityInstance_loc, manhattanDist_comm, h01]
          | 1 => simp [threeFacilityInstance_loc]
          | 2 => simp [threeFacilityInstance_loc, h12]
      rw [Finset.sum_add_distrib] at hle
      have heq0 : (∑ i : Fin C, if ψb j i = 0 then 1 else 0) =
          (Finset.univ.filter fun i : Fin C => ψb j i = 0).card :=
        (Finset.card_filter _ _).symm
      have heq2 : (∑ i : Fin C, if ψb j i = 2 then Δ else 0) =
          (Finset.univ.filter fun i : Fin C => ψb j i = 2).card * Δ := by
        simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_zero, add_zero]
      omega
    have hg1 := h12_ge 1
    have hg2 := h12_ge 2
    rw [hcost_split]
    have hmul0 : x0 * (Δ - 1) ≤ x0 * manhattanDist f₀ f₂ := Nat.mul_le_mul_left x0 hd02
    have hmul_sum : x0 * (Δ - 1) + x0 + x1 * Δ = C * Δ := by
      have h1 : x0 * (Δ - 1) + x0 = x0 * Δ := by
        have hΔ1 : (Δ - 1) + 1 = Δ := by omega
        calc x0 * (Δ - 1) + x0 = x0 * ((Δ - 1) + 1) := by ring
          _ = x0 * Δ := by rw [hΔ1]
      rw [h1, ← Nat.add_mul, hsum_f2]
    have hx1_mul :
        (Finset.univ.filter fun i : Fin C => ψb 1 i = 2).card * Δ +
          (Finset.univ.filter fun i : Fin C => ψb 2 i = 2).card * Δ = x1 * Δ := by
      simp only [x1, Nat.add_mul]
    simp only [y1] at hy1_ge
    omega
  have hopt_eq : (threeFacilityInstance f₀ f₁ f₂ C).optCost exec.requestSeq = C * Δ := by
    have his : (threeFacilityInstance f₀ f₁ f₂ C).IsOfflineOptimal exec.requestSeq
        exec.combinedAssign :=
      (OFAInstance.isOfflineOptimal_iff _).mpr ⟨exec.combinedAssign_feasible, fun ψ hψ => by
        rw [← exec.totalCost_eq_assignmentCost, hbmcf_cost]
        exact hopt_ge ψ hψ⟩
    rw [← (threeFacilityInstance f₀ f₁ f₂ C).assignmentCost_eq_optCost_of_isOfflineOptimal his,
      ← exec.totalCost_eq_assignmentCost, hbmcf_cost]
  exact ⟨exec, hbatches, hbmcf_cost, hopt_eq⟩

/-! ### Unconditional Non-Degenerate Standing-Hypothesis Non-Vacuity Witness -/

/-- Facility `f₀ = (1, 0)` on the `3 × 12` grid for the non-vacuity witness. -/
def nonvacThreeFac₀ : Fin 3 × Fin 12 := (1, 0)

/-- Facility `f₁ = (1, 1)` on the `3 × 12` grid for the non-vacuity witness. -/
def nonvacThreeFac₁ : Fin 3 × Fin 12 := (1, 1)

/-- Facility `f₂ = (1, 11)` on the `3 × 12` grid for the non-vacuity witness. -/
def nonvacThreeFac₂ : Fin 3 × Fin 12 := (1, 11)

/-- Concrete `3 × 12` collinear 3-facility instance (`C = 2`, `Δ = 10`) witnessing all standing
hypotheses of Section 5.7 (`main.tex:480-487`). -/
def nonvacThreeFacInstance : OFAInstance 3 12 3 :=
  threeFacilityInstance nonvacThreeFac₀ nonvacThreeFac₁ nonvacThreeFac₂ 2

/-- Concrete `3 × 12` grid-line setup witnessing all standing and local hypotheses of
`lem_bmcf_lb_refuted` and `lem_bmcf_lb_literal_refuted` (`C = 2`, `Δ = 10`, `B = 2 ≥ C`, `τ = 2`,
collinear facilities on row `1`) together with a nontrivial feasible 4-request Algorithm-1
execution where `0 < OPT = BMCF = 2 < 20 = C * Δ`. -/
theorem lem_bmcf_lb_standing_hypotheses_nonvacuous :
    1 ≤ 2 ∧
    8 ≤ 10 ∧
    2 ≤ 2 ∧
    nonvacThreeFac₀.1 = nonvacThreeFac₁.1 ∧
    nonvacThreeFac₁.1 = nonvacThreeFac₂.1 ∧
    manhattanDist nonvacThreeFac₀ nonvacThreeFac₁ = 1 ∧
    manhattanDist nonvacThreeFac₁ nonvacThreeFac₂ = 10 ∧
    ∃ (reqs : List (TimedRequest 3 12)) (m : ℕ) (exec : BMCFExecution nonvacThreeFacInstance m),
      exec.IsAlg1Execution 2 2 true reqs ∧
      reqs.length ≤ 3 * 2 ∧
      0 < nonvacThreeFacInstance.optCost exec.requestSeq ∧
      nonvacThreeFacInstance.optCost exec.requestSeq ≤ 2 ∧
      exec.totalCost = nonvacThreeFacInstance.optCost exec.requestSeq ∧
      exec.totalCost < 2 * 10 := by
  refine ⟨by decide, by decide, by decide, rfl, rfl, by decide, by decide, ?_⟩
  let reqs : List (TimedRequest 3 12) :=
    [⟨nonvacThreeFac₁, 0⟩, ⟨nonvacThreeFac₁, 1⟩, ⟨nonvacThreeFac₁, 2⟩, ⟨nonvacThreeFac₁, 3⟩]
  let rem : Fin 3 → Fin 3 → ℕ
    | 0 => ![2, 2, 2]
    | 1 => ![2, 0, 2]
    | 2 => ![0, 0, 2]
  let assign : Fin 2 → Fin 2 → Fin 3
    | 0, _ => 1
    | 1, _ => 0
  have hopt_b : ∀ j : Fin 2,
      nonvacThreeFacInstance.IsOptimalForCap (rem j.castSucc)
        (fun _ : Fin 2 => nonvacThreeFac₁) (assign j) := by
    intro j
    rw [OFAInstance.isOptimalForCap_iff]
    match j with
    | 0 =>
      refine ⟨(OFAInstance.isFeasibleForCap_iff).mpr fun f => ?_, fun ψ _ => ?_⟩
      · rw [OFAInstance.assignCount_eq_card_filter]
        match f with | 0 => decide | 1 => decide | 2 => decide
      · have h0 : nonvacThreeFacInstance.assignmentCost
            (fun _ : Fin 2 => nonvacThreeFac₁) (assign 0) = 0 := by
          rw [OFAInstance.assignmentCost_eq_sum, Fin.sum_univ_two]
          simp only [nonvacThreeFacInstance, threeFacilityInstance_loc, assign]
          decide
        rw [h0]; exact Nat.zero_le _
    | 1 =>
      refine ⟨(OFAInstance.isFeasibleForCap_iff).mpr fun f => ?_, fun ψ hψ => ?_⟩
      · rw [OFAInstance.assignCount_eq_card_filter]
        match f with | 0 => decide | 1 => decide | 2 => decide
      · have h2 : nonvacThreeFacInstance.assignmentCost
            (fun _ : Fin 2 => nonvacThreeFac₁) (assign 1) = 2 := by
          rw [OFAInstance.assignmentCost_eq_sum, Fin.sum_univ_two]
          simp only [nonvacThreeFacInstance, threeFacilityInstance_loc, assign]
          decide
        rw [h2, OFAInstance.assignmentCost_eq_sum, Fin.sum_univ_two]
        have hno1 : ∀ i : Fin 2, ψ i ≠ 1 := by
          intro i h1
          have hle : OFAInstance.assignCount ψ 1 ≤ 0 :=
            (OFAInstance.isFeasibleForCap_iff).mp hψ 1
          have hpos : 1 ≤ OFAInstance.assignCount ψ 1 := by
            rw [OFAInstance.assignCount_eq_card_filter]
            exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
          omega
        have hge : ∀ i : Fin 2,
            1 ≤ manhattanDist nonvacThreeFac₁ (nonvacThreeFacInstance.loc (ψ i)) := by
          intro i
          simp only [nonvacThreeFacInstance, threeFacilityInstance_loc]
          match h : ψ i with
          | 0 => decide
          | 1 => exact absurd h (hno1 i)
          | 2 => decide
        have := hge 0
        have := hge 1
        omega
  have hrem_s : ∀ (j : Fin 2) (f : Fin 3),
      rem j.succ f = rem j.castSucc f - OFAInstance.assignCount (assign j) f := by
    intro j f
    rw [OFAInstance.assignCount_eq_card_filter]
    match j, f with
    | 0, 0 => decide
    | 0, 1 => decide
    | 0, 2 => decide
    | 1, 0 => decide
    | 1, 1 => decide
    | 1, 2 => decide
  let exec : BMCFExecution nonvacThreeFacInstance 2 :=
    { batchLen := fun _ => 2
      batchReq := fun _ _ => nonvacThreeFac₁
      remCap := rem
      remCap_zero := (threeFacilityInstance_cap _ _ _ _).symm
      assign := assign
      assign_optimal := hopt_b
      remCap_succ := hrem_s }
  have halg : exec.IsAlg1Execution 2 2 true reqs := by
    rw [exec.isAlg1Execution_iff, exec.batchesAsList_eq]
    change List.ofFn (fun _ : Fin 2 => List.ofFn (fun _ : Fin 2 => nonvacThreeFac₁)) =
      bufferBatches 2 2 true reqs
    simp only [reqs, bufferBatches_eq, bufferBatchesAux_cons, bufferBatchesAux_nil,
      oldestTime_cons, oldestTime_nil, List.nil_append, List.cons_append, List.length_cons,
      List.length_nil, List.map_cons, List.map_nil, List.isEmpty_nil, Bool.not_true,
      Bool.and_false, List.ofFn_succ, List.ofFn_zero]
    decide
  have hcost : exec.totalCost = 2 := by
    rw [exec.totalCost_eq_sum, Fin.sum_univ_two]
    change nonvacThreeFacInstance.assignmentCost (fun _ : Fin 2 => nonvacThreeFac₁) (assign 0) +
      nonvacThreeFacInstance.assignmentCost (fun _ : Fin 2 => nonvacThreeFac₁) (assign 1) = 2
    rw [OFAInstance.assignmentCost_eq_sum, OFAInstance.assignmentCost_eq_sum,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [nonvacThreeFacInstance, threeFacilityInstance_loc, assign]
    decide
  have hopt_le : nonvacThreeFacInstance.optCost exec.requestSeq ≤ 2 := by
    calc nonvacThreeFacInstance.optCost exec.requestSeq
        ≤ nonvacThreeFacInstance.assignmentCost exec.requestSeq exec.combinedAssign :=
          nonvacThreeFacInstance.optCost_le_of_feasible exec.requestSeq exec.combinedAssign_feasible
      _ = exec.totalCost := exec.totalCost_eq_assignmentCost.symm
      _ = 2 := hcost
  have hopt_ge : 2 ≤ nonvacThreeFacInstance.optCost exec.requestSeq := by
    obtain ⟨φs, hφs_opt, hφs_cost⟩ :=
      nonvacThreeFacInstance.exists_isOfflineOptimal exec.requestSeq exec.totalReqs_le_sum_cap
    have hφs_feas := (nonvacThreeFacInstance.isOfflineOptimal_iff.mp hφs_opt).1
    rw [← hφs_cost, OFAInstance.assignmentCost_eq_sum]
    have hcard1 : OFAInstance.assignCount φs 1 ≤ 2 := by
      have h1 := (OFAInstance.isFeasibleAssignment_iff nonvacThreeFacInstance).mp hφs_feas 1
      simpa [nonvacThreeFacInstance, threeFacilityInstance_cap] using h1
    have htot : exec.totalReqs = 4 := by
      rw [exec.totalReqs_eq_sum, Fin.sum_univ_two]
      rfl
    have hsum :
        ∑ t : Fin exec.totalReqs, (if φs t = 1 then 0 else 1) ≤
          ∑ t : Fin exec.totalReqs,
            manhattanDist (exec.requestSeq t) (nonvacThreeFacInstance.loc (φs t)) :=
      Finset.sum_le_sum fun t _ => by
        rw [exec.requestSeq_eq_const (fun _ _ => rfl) t]
        simp only [nonvacThreeFacInstance, threeFacilityInstance_loc]
        match φs t with
        | 0 => decide
        | 1 => simp
        | 2 => decide
    have hcnt_not1 :
        ∑ t : Fin exec.totalReqs, (if φs t = 1 then 0 else 1) =
          exec.totalReqs - OFAInstance.assignCount φs 1 := by
      rw [OFAInstance.assignCount_eq_card_filter, Finset.card_filter]
      have hadd :
          (∑ t : Fin exec.totalReqs, if φs t = 1 then 0 else 1) +
            (∑ t : Fin exec.totalReqs, if φs t = 1 then 1 else 0) = exec.totalReqs := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ t : Fin exec.totalReqs,
            (if φs t = 1 then 0 else 1) + (if φs t = 1 then 1 else 0) = 1 :=
          fun t => by split_ifs <;> rfl
        simp_rw [h1]
        simp
      omega
    omega
  exact ⟨reqs, 2, exec, halg, by decide, by omega, hopt_le, by omega, by omega⟩

end Papers.arxiv_2602_05953
