module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vo Phi Son, Van-Dinh Nguyen, Ngoc Hung
   Nguyen, Trinh Van Chien, Symeon Chatzinotas, "Multi-Timescale Latent-Action DRL for Joint
   Optimization in Edge-Cloud Networks", arXiv:2607.18288, https://arxiv.org/abs/2607.18288.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18288.SystemModel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Structural Lemmas, Binary Reformulation (Proposition 1), and Two-Timescale Decomposition

Formalization of Sections III.B and III.C (`main.tex:520–658`) of *Multi-Timescale Latent-Action
DRL for Joint Optimization in Edge-Cloud Networks* (`arXiv:2607.18288`).

## Main results

- `binary_le_iff_zero_imp`, `truth_table_valid_rows`, `binary_mul_three_eq_first_iff`,
  `binary_mul_eq_left_iff`: binary implication and truth-table identities from the proofs
  (`main.tex:547, 572–609`, Table II `tab:true_table`).
- `lemma1_service_deployment_availability`: Lemma 1 (`LM_lemma1`, `main.tex:523–528`).
- `lemma2_association_constrained_delegation`, `lemma2_of_combined`,
  `lemma2_implies_setb_cd`: Lemma 2 (`LM_lemma2`, `main.tex:531–539`).
- `lemma3_service_constrained_assistant_es`: Lemma 3 (`LM_lemma3`, `main.tex:540–544`).
- `fronthaul_binary_sum_eq`, `backhaul_binary_sum_eq`, `proof_23a_missing_sum_counterexample`:
  intermediate proof reductions (`proof_23a`–`proof_23b`, `main.tex:614–633`), including a
  compiling counterexample for the omitted outer `∑_{m ∈ M}` on the RHS of `proof_23a`
  (`main.tex:619`).
- `proposition1_fronthaul_reform`, `proposition1_backhaul_reform`,
  `proposition1_total_proc_reform`, `proposition1_latency_reformulation`: Proposition 1
  (`pro1`, `eq_pro1`, `main.tex:558–568`) and its e2e latency / JSCP objective corollaries.
- `inFeasibleB_of_BPrime_and_lemma2`, `inFeasibleBPrime_and_lemma2_iff`,
  `lemma2_strictly_tighter_than_setb_cd`, `jscp_feasible_and_lemmas_iff_lsp_ssp`:
  feasible-region tightening and two-timescale decomposition equivalence (`main.tex:638–658`).
-/

public section

namespace Papers.arxiv_2607_18288

/-! ### Binary Control Logic and Truth-Table Identities (`main.tex:547, 571–609`) -/

/-- Binary implication characterization (`main.tex:547`): for `x, y ∈ {0, 1}`,
`x ≤ y` holds if and only if `y = 0 → x = 0`. -/
theorem binary_le_iff_zero_imp {x y : ℝ} (hx : IsBinary x) (hy : IsBinary y) :
    x ≤ y ↔ (y = 0 → x = 0) := by
  rcases hx.eq_zero_or_one with rfl | rfl <;> rcases hy.eq_zero_or_one with rfl | rfl <;>
    norm_num

/-- Equivalent binary implication characterization: for `x, y ∈ {0, 1}`,
`x ≤ y` holds if and only if `x = 1 → y = 1`. -/
theorem binary_le_iff_one_imp {x y : ℝ} (hx : IsBinary x) (hy : IsBinary y) :
    x ≤ y ↔ (x = 1 → y = 1) := by
  rcases hx.eq_zero_or_one with rfl | rfl <;> rcases hy.eq_zero_or_one with rfl | rfl <;>
    norm_num

/-- Two-variable binary product simplification (`proof_logic_simplify_2`, `main.tex:601–609`):
for `x1, x2 ∈ {0, 1}` with `x1 ≤ x2`, `x1 * x2 = x1`. -/
theorem binary_mul_eq_left_of_le {x1 x2 : ℝ} (hx1 : IsBinary x1) (hx2 : IsBinary x2)
    (hle : x1 ≤ x2) : x1 * x2 = x1 := by
  rcases hx1.eq_zero_or_one with rfl | rfl <;> rcases hx2.eq_zero_or_one with rfl | rfl <;>
    linarith

/-- Equivalence form of Eq. (`proof_logic_simplify_2`, `main.tex:601–609`). -/
theorem binary_mul_eq_left_iff {x1 x2 y : ℝ} (hx1 : IsBinary x1) (hx2 : IsBinary x2) :
    (y = x1 * x2 ∧ x1 ≤ x2) ↔ (y = x1 ∧ x1 ≤ x2) := by
  constructor
  · rintro ⟨hy, hle⟩
    exact ⟨by rw [hy, binary_mul_eq_left_of_le hx1 hx2 hle], hle⟩
  · rintro ⟨hy, hle⟩
    exact ⟨by rw [hy, binary_mul_eq_left_of_le hx1 hx2 hle], hle⟩

/-- Exhaustive enumeration of the 5 feasible rows of Table II (`tab:true_table`,
`main.tex:583–598`) for binary `(x1, x2, x3) ∈ {0, 1}³` satisfying `x1 ≤ x2` and
`x1 * x2 ≤ x3`. -/
theorem truth_table_valid_rows {x1 x2 x3 : ℝ}
    (hx1 : IsBinary x1) (hx2 : IsBinary x2) (hx3 : IsBinary x3) :
    (x1 ≤ x2 ∧ x1 * x2 ≤ x3) ↔
      (x1 = 0 ∧ x2 = 0 ∧ x3 = 0) ∨
      (x1 = 0 ∧ x2 = 1 ∧ x3 = 0) ∨
      (x1 = 0 ∧ x2 = 0 ∧ x3 = 1) ∨
      (x1 = 0 ∧ x2 = 1 ∧ x3 = 1) ∨
      (x1 = 1 ∧ x2 = 1 ∧ x3 = 1) := by
  rcases hx1.eq_zero_or_one with rfl | rfl <;>
    rcases hx2.eq_zero_or_one with rfl | rfl <;>
    rcases hx3.eq_zero_or_one with rfl | rfl <;>
    norm_num

/-- Three-variable binary product simplification (`proof_logic_simplify`, `main.tex:572–582`):
for `x1, x2, x3 ∈ {0, 1}` with `x1 ≤ x2` and `x1 * x2 ≤ x3`, `x1 * x2 * x3 = x1`. -/
theorem binary_mul_three_eq_first {x1 x2 x3 : ℝ}
    (hx1 : IsBinary x1) (hx2 : IsBinary x2) (hx3 : IsBinary x3)
    (h12 : x1 ≤ x2) (h123 : x1 * x2 ≤ x3) : x1 * x2 * x3 = x1 := by
  rcases (truth_table_valid_rows hx1 hx2 hx3).mp ⟨h12, h123⟩ with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    norm_num

/-- Equivalence form of Eq. (`proof_logic_simplify`, `main.tex:572–582`). -/
theorem binary_mul_three_eq_first_iff {x1 x2 x3 y : ℝ}
    (hx1 : IsBinary x1) (hx2 : IsBinary x2) (hx3 : IsBinary x3) :
    (y = x1 * x2 * x3 ∧ x1 ≤ x2 ∧ x1 * x2 ≤ x3) ↔
    (y = x1 ∧ x1 ≤ x2 ∧ x1 * x2 ≤ x3) := by
  constructor
  · rintro ⟨hy, h12, h123⟩
    exact ⟨by rw [hy, binary_mul_three_eq_first hx1 hx2 hx3 h12 h123], h12, h123⟩
  · rintro ⟨hy, h12, h123⟩
    exact ⟨by rw [hy, binary_mul_three_eq_first hx1 hx2 hx3 h12 h123], h12, h123⟩

/-! ### Lemmas 1, 2, and 3 (`main.tex:523–555`) -/

/-- **Lemma 1 (Service Deployment Availability)** (`LM_lemma1`, `lemma1`, `main.tex:523–528`,
proof at `main.tex:547–553`): under binary variables and the single-forwarding constraint
`∑_{k' ≠ k} b_m^{k,k'}[t] + b_m^{k,cs}[t] ≤ 1` (`setb_c`), if service `n` is not deployed at
ES `k` (`b_n^k[t] = 0`), then any task admitted by ES `k` (`b_m^k[t] = 1`) must be forwarded to
another ES `k'` or to the cloud (`∑_{k' ≠ k} b_m^{k,k'}[t] + b_m^{k,cs}[t] = 1`), if and only if
`b_m^k[t] - (∑_{k' ≠ k} b_m^{k,k'}[t] + b_m^{k,cs}[t]) ≤ b_n^k[t]`. -/
theorem lemma1_service_deployment_availability {UE ES Svc : Type*} [Fintype ES] [DecidableEq ES]
    (b : LongTermDecision UE ES Svc) (hb : b.IsBinary) (m : UE) (k : ES) (n : Svc)
    (hfwd : (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k') + b.cloudForward m k ≤ 1) :
    (b.svcDeploy k n = 0 → b.userAssoc m k = 1 →
      (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k') + b.cloudForward m k = 1) ↔
    b.userAssoc m k -
      ((∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k') + b.cloudForward m k) ≤
    b.svcDeploy k n := by
  have hsum_le : ∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k' ≤ 1 := by
    linarith [(hb.cloudForward_bin m k).nonneg]
  have hsum_bin : IsBinary (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k') :=
    IsBinary.of_finset_sum_le_one (fun k' _ ↦ hb.taskDelegate_bin m k k') hsum_le
  have htot_bin :
      IsBinary ((∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k') + b.cloudForward m k) := by
    rcases hsum_bin.eq_zero_or_one with hs0 | hs1 <;>
      rcases (hb.cloudForward_bin m k).eq_zero_or_one with hc0 | hc1
    · rw [hs0, hc0]; simpa using IsBinary.zero
    · rw [hs0, hc1]; simpa using IsBinary.one
    · rw [hs1, hc0]; simpa using IsBinary.one
    · linarith
  rcases (hb.svcDeploy_bin k n).eq_zero_or_one with hdep | hdep <;>
    rcases (hb.userAssoc_bin m k).eq_zero_or_one with hassoc | hassoc <;>
    rcases htot_bin.eq_zero_or_one with htot | htot <;>
    rw [hdep, hassoc, htot] <;>
    norm_num

/-- **Lemma 2 (Association-Constrained Task Delegation, combined form)** (`LM_lemma2`,
`lemma2.1`, `main.tex:531–538`): under binary variables and (`setb_c`), ES `k` can delegate UE
`m`'s task to another ES `k' ≠ k` or forward it to the cloud only if UE `m` is associated with
ES `k`, if and only if
`∑_{k' ≠ k} b_m^{k,k'}[t] + b_m^{k,cs}[t] ≤ b_m^k[t]`. -/
theorem lemma2_association_constrained_delegation {UE ES Svc : Type*} [Fintype ES]
    [DecidableEq ES] (b : LongTermDecision UE ES Svc) (hb : b.IsBinary) (m : UE) (k : ES)
    (hfwd : (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k') + b.cloudForward m k ≤ 1) :
    ((∀ k' ∈ Finset.univ.erase k, b.taskDelegate m k k' = 1 → b.userAssoc m k = 1) ∧
      (b.cloudForward m k = 1 → b.userAssoc m k = 1)) ↔
    (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k') + b.cloudForward m k ≤
    b.userAssoc m k := by
  constructor
  · rintro ⟨hdel, hcs⟩
    rcases (hb.userAssoc_bin m k).eq_zero_or_one with ha0 | ha1
    · have hdel0 : ∀ k' ∈ Finset.univ.erase k, b.taskDelegate m k k' = 0 := by
        intro k' hk'
        rcases (hb.taskDelegate_bin m k k').eq_zero_or_one with h0 | h1
        · exact h0
        · have := hdel k' hk' h1; linarith
      have hcs0 : b.cloudForward m k = 0 := by
        rcases (hb.cloudForward_bin m k).eq_zero_or_one with h0 | h1
        · exact h0
        · have := hcs h1; linarith
      rw [Finset.sum_eq_zero hdel0, hcs0, ha0, add_zero]
    · rw [ha1]; exact hfwd
  · intro hle
    have hdel_nonneg : ∀ k' ∈ Finset.univ.erase k, 0 ≤ b.taskDelegate m k k' :=
      fun k' _ ↦ (hb.taskDelegate_bin m k k').nonneg
    have hsum_nonneg : 0 ≤ ∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k' :=
      Finset.sum_nonneg hdel_nonneg
    have hcs_nonneg : 0 ≤ b.cloudForward m k := (hb.cloudForward_bin m k).nonneg
    refine ⟨fun k' hk' h1 ↦ ?_, fun h1 ↦ ?_⟩
    · have hsingle : b.taskDelegate m k k' ≤ ∑ j ∈ Finset.univ.erase k, b.taskDelegate m k j :=
        Finset.single_le_sum hdel_nonneg hk'
      rcases (hb.userAssoc_bin m k).eq_zero_or_one with ha0 | ha1
      · linarith
      · exact ha1
    · rcases (hb.userAssoc_bin m k).eq_zero_or_one with ha0 | ha1
      · linarith
      · exact ha1

/-- The combined inequality (`lemma2.1`, `main.tex:534`) together with binary integrality
implies both individual inequalities (`lemma2.2`, `main.tex:535`) and (`lemma2.3`,
`main.tex:536`), yielding the full `SatisfiesLemma2` bundle. -/
theorem lemma2_of_combined {UE ES Svc : Type*} [Fintype ES] [DecidableEq ES]
    (b : LongTermDecision UE ES Svc) (hb : b.IsBinary)
    (hcomb : ∀ (m : UE) (k : ES),
      (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k') + b.cloudForward m k ≤
      b.userAssoc m k) :
    SatisfiesLemma2 b where
  combined_le_assoc := hcomb
  delegate_le_assoc m k := by
    have hcs : 0 ≤ b.cloudForward m k := (hb.cloudForward_bin m k).nonneg
    linarith [hcomb m k]
  cloud_le_assoc m k := by
    have hsum : 0 ≤ ∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k' :=
      Finset.sum_nonneg fun k' _ ↦ (hb.taskDelegate_bin m k k').nonneg
    linarith [hcomb m k]

/-- Under binary integrality and Lemma 2 (`lemma2.2`), each individual off-diagonal delegation
indicator is bounded above by the association indicator: `b_m^{k,k'}[t] ≤ b_m^k[t]`. -/
theorem lemma2_single_delegate_le_assoc {UE ES Svc : Type*} [Fintype ES] [DecidableEq ES]
    (b : LongTermDecision UE ES Svc) (hb : b.IsBinary) (hL2 : SatisfiesLemma2 b)
    (m : UE) (k : ES) {k' : ES} (hk' : k' ∈ Finset.univ.erase k) :
    b.taskDelegate m k k' ≤ b.userAssoc m k := by
  have hsingle :
      b.taskDelegate m k k' ≤ ∑ j ∈ Finset.univ.erase k, b.taskDelegate m k j :=
    Finset.single_le_sum (fun j _ ↦ (hb.taskDelegate_bin m k j).nonneg) hk'
  exact le_trans hsingle (hL2.delegate_le_assoc m k)

/-- **Lemma 3 (Service-Constrained Assistant ES Condition)** (`LM_lemma3`, `lemma3`,
`main.tex:540–544`): under binary variables, forwarding an admitted task of service `n` from
ES `k` to ES `k'` is feasible only if service `n` is deployed at ES `k'`, if and only if
`b_m^k[t] b_m^{k,k'}[t] ≤ b_n^{k'}[t]`. -/
theorem lemma3_service_constrained_assistant_es {UE ES Svc : Type*}
    (b : LongTermDecision UE ES Svc) (hb : b.IsBinary) (m : UE) (k k' : ES) (n : Svc) :
    (b.userAssoc m k = 1 → b.taskDelegate m k k' = 1 → b.svcDeploy k' n = 1) ↔
    b.userAssoc m k * b.taskDelegate m k k' ≤ b.svcDeploy k' n := by
  rcases (hb.userAssoc_bin m k).eq_zero_or_one with ha | ha <;>
    rcases (hb.taskDelegate_bin m k k').eq_zero_or_one with hd | hd <;>
    rcases (hb.svcDeploy_bin k' n).eq_zero_or_one with hs | hs <;>
    rw [ha, hd, hs] <;>
    norm_num

/-! ### Proof Identities (`proof_23a`–`proof_23b`) and Proposition 1 (`pro1`) -/

/-- Termwise three-way binary product reduction used in Proposition 1: under Lemmas 2 and 3,
`b_m^k[t] * (b_m^{k,k'}[t] * b_{n(m)}^{k'}[t]) = b_m^{k,k'}[t]` for every `k' ≠ k`. -/
theorem fronthaul_binary_term_eq {UE ES Svc : Type*} [Fintype ES] [DecidableEq ES]
    (b : LongTermDecision UE ES Svc) (reqSvc : UE → Svc)
    (hb : b.IsBinary) (hL2 : SatisfiesLemma2 b) (hL3 : SatisfiesLemma3 reqSvc b)
    (m : UE) (k : ES) {k' : ES} (hk' : k' ∈ Finset.univ.erase k) :
    b.userAssoc m k * (b.taskDelegate m k k' * b.svcDeploy k' (reqSvc m)) =
    b.taskDelegate m k k' := by
  have h12 : b.taskDelegate m k k' ≤ b.userAssoc m k :=
    lemma2_single_delegate_le_assoc b hb hL2 m k hk'
  have h123 : b.taskDelegate m k k' * b.userAssoc m k ≤ b.svcDeploy k' (reqSvc m) := by
    rw [mul_comm]
    exact hL3 m k k'
  have htri :
      b.taskDelegate m k k' * b.userAssoc m k * b.svcDeploy k' (reqSvc m) =
      b.taskDelegate m k k' :=
    binary_mul_three_eq_first (hb.taskDelegate_bin m k k') (hb.userAssoc_bin m k)
      (hb.svcDeploy_bin k' (reqSvc m)) h12 h123
  calc
    b.userAssoc m k * (b.taskDelegate m k k' * b.svcDeploy k' (reqSvc m))
      = b.taskDelegate m k k' * b.userAssoc m k * b.svcDeploy k' (reqSvc m) := by ring
    _ = b.taskDelegate m k k' := htri

/-- Per-user binary sum reduction corresponding to `proof_23a` (`main.tex:614–622`). -/
theorem fronthaul_binary_sum_user_eq {UE ES Svc : Type*} [Fintype ES] [DecidableEq ES]
    (b : LongTermDecision UE ES Svc) (reqSvc : UE → Svc)
    (hb : b.IsBinary) (hL2 : SatisfiesLemma2 b) (hL3 : SatisfiesLemma3 reqSvc b)
    (m : UE) (k : ES) :
    b.userAssoc m k *
      (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k' * b.svcDeploy k' (reqSvc m)) =
    ∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k' := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k' hk' ↦ fronthaul_binary_term_eq b reqSvc hb hL2 hL3 m k hk'

/-- Repaired summed form of `proof_23a` (`main.tex:614–622`) with `∑_{m ∈ M}` on both sides,
matching Eq. (`eq:T_kk_ts_reform`, `main.tex:562`). -/
theorem fronthaul_binary_sum_eq {UE ES Svc : Type*} [Fintype UE] [Fintype ES] [DecidableEq ES]
    (b : LongTermDecision UE ES Svc) (reqSvc : UE → Svc)
    (hb : b.IsBinary) (hL2 : SatisfiesLemma2 b) (hL3 : SatisfiesLemma3 reqSvc b) (k : ES) :
    (∑ m : UE, b.userAssoc m k *
      ∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k' * b.svcDeploy k' (reqSvc m)) =
    ∑ m : UE, ∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k' := by
  exact Finset.sum_congr rfl fun m _ ↦ fronthaul_binary_sum_user_eq b reqSvc hb hL2 hL3 m k

/-- Counterexample showing that the literal RHS of display `proof_23a` (`main.tex:619`), which
typographically omits the outer `∑_{m ∈ M}`, disagrees with the LHS (`main.tex:616`) on a
feasible instance (`M = 2, K = 2, N = 1`) satisfying `InFeasibleB` and Lemmas 1–3.
Restoring `∑_{m ∈ M}` (as in `fronthaul_binary_sum_eq` and `eq:T_kk_ts_reform`) repairs the
display identically. -/
theorem proof_23a_missing_sum_counterexample :
    ∃ (b : LongTermDecision (Fin 2) (Fin 2) (Fin 1)) (reqSvc : Fin 2 → Fin 1)
      (nMax : Fin 2 → ℝ) (k : Fin 2) (m0 : Fin 2),
      InFeasibleB nMax b ∧
      SatisfiesLemma1 reqSvc b ∧
      SatisfiesLemma2 b ∧
      SatisfiesLemma3 reqSvc b ∧
      (∑ m : Fin 2, b.userAssoc m k *
        ∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k' * b.svcDeploy k' (reqSvc m)) ≠
      ∑ k' ∈ Finset.univ.erase k, b.taskDelegate m0 k k' := by
  let b : LongTermDecision (Fin 2) (Fin 2) (Fin 1) :=
    { svcDeploy := fun _ _ ↦ 1
      userAssoc := fun m k ↦ if (m = 0 ∧ k = 1) ∨ (m = 1 ∧ k = 0) then 1 else 0
      taskDelegate := fun m k k' ↦ if m = 1 ∧ k = 0 ∧ k' = 1 then 1 else 0
      cloudForward := fun _ _ ↦ 0 }
  refine ⟨b, fun _ ↦ 0, fun _ ↦ 1, 0, 0, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _; exact IsBinary.one
    · intro m k; fin_cases m <;> fin_cases k <;> simp [b, IsBinary.zero, IsBinary.one]
    · intro m k k'
      fin_cases m <;> fin_cases k <;> fin_cases k' <;> simp [b, IsBinary.zero, IsBinary.one]
    · intro _ _; exact IsBinary.zero
    · intro m; fin_cases m <;> simp [b]
    · intro k m; fin_cases k <;> fin_cases m <;> simp [b]
    · intro m k; fin_cases m <;> fin_cases k <;> simp [b]
    · intro k; simp [b]
    · intro k; simp [b]
  · intro m k
    fin_cases m <;> fin_cases k <;> simp [b]
  · refine ⟨?_, ?_, ?_⟩
    · intro m k; fin_cases m <;> fin_cases k <;> simp [b]
    · intro m k; fin_cases m <;> fin_cases k <;> simp [b]
    · intro m k; fin_cases m <;> fin_cases k <;> simp [b]
  · intro m k k'
    fin_cases m <;> fin_cases k <;> fin_cases k' <;> simp [b]
  · simp [b]

/-- Backhaul binary product reduction (`proof_23b`, `main.tex:625–633`): under binary
integrality and Lemma 2 (`lemma2.3`), `b_m^{k,cs}[t] * b_m^k[t] = b_m^{k,cs}[t]`. -/
theorem backhaul_binary_term_eq {UE ES Svc : Type*} [Fintype ES] [DecidableEq ES]
    (b : LongTermDecision UE ES Svc) (hb : b.IsBinary) (hL2 : SatisfiesLemma2 b)
    (m : UE) (k : ES) :
    b.cloudForward m k * b.userAssoc m k = b.cloudForward m k :=
  binary_mul_eq_left_of_le (hb.cloudForward_bin m k) (hb.userAssoc_bin m k)
    (hL2.cloud_le_assoc m k)

/-- Summed backhaul binary reduction (`proof_23b`, `main.tex:625–633`). -/
theorem backhaul_binary_sum_eq {UE ES Svc : Type*} [Fintype UE] [Fintype ES] [DecidableEq ES]
    (b : LongTermDecision UE ES Svc) (hb : b.IsBinary) (hL2 : SatisfiesLemma2 b) (k : ES) :
    (∑ m : UE, b.cloudForward m k * b.userAssoc m k) = ∑ m : UE, b.cloudForward m k :=
  Finset.sum_congr rfl fun m _ ↦ backhaul_binary_term_eq b hb hL2 m k

/-- Local-execution coefficient reduction used in Proposition 1 (`T_tot_cp_reform`,
`main.tex:564, 635`): under binary integrality and Lemmas 1 and 2,
`b_m^k[t] * b_{n(m)}^k[t] * (1 - ∑_{k' ≠ k} b_m^{k,k'}[t] - b_m^{k,cs}[t]) =
b_m^k[t] - ∑_{k' ≠ k} b_m^{k,k'}[t] - b_m^{k,cs}[t]`. -/
theorem local_exec_coeff_eq {UE ES Svc : Type*} [Fintype ES] [DecidableEq ES]
    (b : LongTermDecision UE ES Svc) (reqSvc : UE → Svc)
    (hb : b.IsBinary) (hL1 : SatisfiesLemma1 reqSvc b) (hL2 : SatisfiesLemma2 b)
    (m : UE) (k : ES) :
    b.userAssoc m k * b.svcDeploy k (reqSvc m) *
        (1 - (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k') - b.cloudForward m k) =
      b.userAssoc m k -
        (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k') - b.cloudForward m k := by
  set S : ℝ := (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k') + b.cloudForward m k
  have hS_le_a : S ≤ b.userAssoc m k := hL2.combined_le_assoc m k
  have hS_le_one : S ≤ 1 := le_trans hS_le_a (hb.userAssoc_bin m k).le_one
  have hdel_le : ∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k' ≤ 1 := by
    have hcs := (hb.cloudForward_bin m k).nonneg
    dsimp only [S] at hS_le_one
    linarith
  have hdel_bin : IsBinary (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k') :=
    IsBinary.of_finset_sum_le_one (fun k' _ ↦ hb.taskDelegate_bin m k k') hdel_le
  have hS_bin : IsBinary S := by
    dsimp only [S] at hS_le_one ⊢
    rcases hdel_bin.eq_zero_or_one with hd0 | hd1 <;>
      rcases (hb.cloudForward_bin m k).eq_zero_or_one with hc0 | hc1
    · rw [hd0, hc0]; simpa using IsBinary.zero
    · rw [hd0, hc1]; simpa using IsBinary.one
    · rw [hd1, hc0]; simpa using IsBinary.one
    · linarith
  have ha_sub_S_bin : IsBinary (b.userAssoc m k - S) :=
    IsBinary.sub_of_le (hb.userAssoc_bin m k) hS_bin hS_le_a
  have hL1_mk : b.userAssoc m k - S ≤ b.svcDeploy k (reqSvc m) := hL1 m k
  have h1 : b.userAssoc m k * (1 - S) = b.userAssoc m k - S := by
    have hmul : S * b.userAssoc m k = S :=
      binary_mul_eq_left_of_le hS_bin (hb.userAssoc_bin m k) hS_le_a
    linarith
  have h2 : (b.userAssoc m k - S) * b.svcDeploy k (reqSvc m) = b.userAssoc m k - S :=
    binary_mul_eq_left_of_le ha_sub_S_bin (hb.svcDeploy_bin k (reqSvc m)) hL1_mk
  have hsub :
      1 - (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k') - b.cloudForward m k = 1 - S := by
    dsimp only [S]; ring
  have hsub2 :
      b.userAssoc m k - (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k') -
        b.cloudForward m k = b.userAssoc m k - S := by
    dsimp only [S]; ring
  rw [hsub, hsub2]
  calc
    b.userAssoc m k * b.svcDeploy k (reqSvc m) * (1 - S)
      = (b.userAssoc m k * (1 - S)) * b.svcDeploy k (reqSvc m) := by ring
    _ = (b.userAssoc m k - S) * b.svcDeploy k (reqSvc m) := by rw [h1]
    _ = b.userAssoc m k - S := h2

/-- **Proposition 1, Eq. (`eq:T_kk_ts_reform`)** (`pro1`, `main.tex:562`): under binary
integrality and Lemmas 2 and 3, the coupled fronthaul latency (`eq:T_kk_ts`) equals its
decoupled reformulation (`eq:T_kk_ts_reform`). -/
theorem proposition1_fronthaul_reform {UE ES Svc : Type*} [Fintype UE] [Fintype ES]
    [DecidableEq ES] (b : LongTermDecision UE ES Svc) (reqSvc : UE → Svc)
    (hb : b.IsBinary) (hL2 : SatisfiesLemma2 b) (hL3 : SatisfiesLemma3 reqSvc b)
    (β D : UE → ℝ) (Rfh : ℝ) (k : ES) :
    fronthaulLatency b reqSvc β D Rfh k = fronthaulLatencyReform b β D Rfh k :=
  fronthaulLatency_eq_reform_of_mul_eq b reqSvc β D Rfh k fun m _ hk' ↦
    fronthaul_binary_term_eq b reqSvc hb hL2 hL3 m k hk'

/-- **Proposition 1, Eq. (`eq:T_kc_ts_bottleneck_reform`)** (`pro1`, `main.tex:563`): under
binary integrality and Lemma 2, the coupled backhaul latency (`eq:T_kc_ts_bottleneck`) equals
its decoupled reformulation (`eq:T_kc_ts_bottleneck_reform`). -/
theorem proposition1_backhaul_reform {UE ES Svc : Type*} [Fintype UE] [Fintype ES]
    [DecidableEq ES] (b : LongTermDecision UE ES Svc)
    (hb : b.IsBinary) (hL2 : SatisfiesLemma2 b)
    (β D : UE → ℝ) (Rbh : ℝ) (k : ES) :
    backhaulLatency b β D Rbh k = backhaulLatencyReform b β D Rbh k :=
  backhaulLatency_eq_reform_of_mul_eq b β D Rbh k fun m ↦ backhaul_binary_term_eq b hb hL2 m k

/-- **Proposition 1, Eq. (`T_tot_cp_reform`)** (`pro1`, `main.tex:564–565`): under binary
integrality and Lemmas 1–3, the coupled total processing latency (`T_tot_cp`) equals its
decoupled reformulation (`T_tot_cp_reform`). -/
theorem proposition1_total_proc_reform {UE ES Svc : Type*} [Fintype ES] [DecidableEq ES]
    [Nonempty ES] (b : LongTermDecision UE ES Svc) (reqSvc : UE → Svc)
    (hb : b.IsBinary) (hL1 : SatisfiesLemma1 reqSvc b)
    (hL2 : SatisfiesLemma2 b) (hL3 : SatisfiesLemma3 reqSvc b)
    (tauUE : ℝ) (tauES : ES → ℝ) (tauCS : ℝ) (m : UE) :
    totalProcLatency b (reqSvc m) tauUE tauES tauCS m =
    totalProcLatencyReform b tauUE tauES tauCS m :=
  totalProcLatency_eq_reform_of_eq b (reqSvc m) tauUE tauES tauCS m fun k ↦
    edgeProcTerm_eq_reform_of_coeff_eq b (reqSvc m) tauES tauCS m k
      (local_exec_coeff_eq b reqSvc hb hL1 hL2 m k)
      (fun _ hk' ↦ fronthaul_binary_term_eq b reqSvc hb hL2 hL3 m k hk')
      (by rw [mul_comm]; exact backhaul_binary_term_eq b hb hL2 m k)

/-- **Proposition 1 (Combined Binary-Product Reformulation)** (`pro1`, `eq_pro1`,
`main.tex:558–568`): applying Lemmas 1–3 simultaneously decouples the fronthaul latency
(`eq:T_kk_ts_reform`), backhaul latency (`eq:T_kc_ts_bottleneck_reform`), and total processing
latency (`T_tot_cp_reform`). -/
theorem proposition1_latency_reformulation {UE ES Svc : Type*} [Fintype UE] [Fintype ES]
    [DecidableEq ES] [Nonempty ES] (b : LongTermDecision UE ES Svc) (reqSvc : UE → Svc)
    (hb : b.IsBinary) (hL1 : SatisfiesLemma1 reqSvc b)
    (hL2 : SatisfiesLemma2 b) (hL3 : SatisfiesLemma3 reqSvc b)
    (β D : UE → ℝ) (Rfh Rbh : ES → ℝ)
    (tauUE : UE → ℝ) (tauES : UE → ES → ℝ) (tauCS : UE → ℝ) :
    (∀ k : ES, fronthaulLatency b reqSvc β D (Rfh k) k =
      fronthaulLatencyReform b β D (Rfh k) k) ∧
    (∀ k : ES, backhaulLatency b β D (Rbh k) k =
      backhaulLatencyReform b β D (Rbh k) k) ∧
    (∀ m : UE, totalProcLatency b (reqSvc m) (tauUE m) (tauES m) (tauCS m) m =
      totalProcLatencyReform b (tauUE m) (tauES m) (tauCS m) m) :=
  ⟨fun k ↦ proposition1_fronthaul_reform b reqSvc hb hL2 hL3 β D (Rfh k) k,
   fun k ↦ proposition1_backhaul_reform b hb hL2 β D (Rbh k) k,
   fun m ↦ proposition1_total_proc_reform b reqSvc hb hL1 hL2 hL3 (tauUE m) (tauES m) (tauCS m) m⟩

/-- Corollary of Proposition 1: total transmission latency (`T_tot_ts`) is preserved identically
by the decoupled reformulation. -/
theorem totalTransLatency_eq_reform {UE ES Svc : Type*} [Fintype UE] [Fintype ES]
    [DecidableEq ES] [Nonempty ES] (b : LongTermDecision UE ES Svc) (reqSvc : UE → Svc)
    (hb : b.IsBinary) (hL2 : SatisfiesLemma2 b) (hL3 : SatisfiesLemma3 reqSvc b)
    (β D : UE → ℝ) (Rradio : ℝ) (Rfh Rbh : ES → ℝ) (m : UE) :
    totalTransLatency b reqSvc β D Rradio Rfh Rbh m =
    totalTransLatencyReform b β D Rradio Rfh Rbh m :=
  totalTransLatency_eq_reform_of_eq b reqSvc β D Rradio Rfh Rbh m
    (fun k ↦ proposition1_fronthaul_reform b reqSvc hb hL2 hL3 β D (Rfh k) k)
    (fun k ↦ proposition1_backhaul_reform b hb hL2 β D (Rbh k) k)

/-- Corollary of Proposition 1: end-to-end latency `τ_m^{e2e}[t_s]` (`main.tex:475`) and the
average e2e latency JSCP objective `ξ` (`main.tex:480`) are preserved identically by the
decoupled reformulation across all short-term slots. -/
theorem avgE2ELatency_eq_reform {UE ES Svc Slot : Type*} [Fintype UE] [Fintype ES]
    [Fintype Slot] [DecidableEq ES] [Nonempty ES]
    (b : LongTermDecision UE ES Svc) (reqSvc : UE → Svc)
    (hb : b.IsBinary) (hL1 : SatisfiesLemma1 reqSvc b)
    (hL2 : SatisfiesLemma2 b) (hL3 : SatisfiesLemma3 reqSvc b)
    (β D Rradio tauUE tauCS : Slot → UE → ℝ)
    (Rfh Rbh : Slot → ES → ℝ) (tauES : Slot → UE → ES → ℝ) :
    avgE2ELatency (fun (m : UE) (s : Slot) ↦
      e2eLatency
        (totalTransLatency b reqSvc (β s) (D s) (Rradio s m) (Rfh s) (Rbh s) m)
        (totalProcLatency b (reqSvc m) (tauUE s m) (tauES s m) (tauCS s m) m)) =
    avgE2ELatency (fun (m : UE) (s : Slot) ↦
      e2eLatency
        (totalTransLatencyReform b (β s) (D s) (Rradio s m) (Rfh s) (Rbh s) m)
        (totalProcLatencyReform b (tauUE s m) (tauES s m) (tauCS s m) m)) := by
  have heq :
      (fun (m : UE) (s : Slot) ↦
        e2eLatency
          (totalTransLatency b reqSvc (β s) (D s) (Rradio s m) (Rfh s) (Rbh s) m)
          (totalProcLatency b (reqSvc m) (tauUE s m) (tauES s m) (tauCS s m) m)) =
      (fun (m : UE) (s : Slot) ↦
        e2eLatency
          (totalTransLatencyReform b (β s) (D s) (Rradio s m) (Rfh s) (Rbh s) m)
          (totalProcLatencyReform b (tauUE s m) (tauES s m) (tauCS s m) m)) := by
    funext m s
    rw [totalTransLatency_eq_reform b reqSvc hb hL2 hL3 (β s) (D s) (Rradio s m) (Rfh s) (Rbh s) m,
      proposition1_total_proc_reform b reqSvc hb hL1 hL2 hL3 (tauUE s m) (tauES s m) (tauCS s m) m]
  rw [heq]

/-! ### Semantic Single-Node Execution Selection Under Lemmas 1–3 -/

/-- If UE `m` is not associated with ES `k` (`b_m^k[t] = 0`) and Lemma 2 holds, then the
reformulated processing term at ES `k` vanishes identically. -/
theorem edgeProcTermReform_eq_zero_of_unassoc {UE ES Svc : Type*} [Fintype ES] [DecidableEq ES]
    (b : LongTermDecision UE ES Svc) (hb : b.IsBinary) (hL2 : SatisfiesLemma2 b)
    (tauES : ES → ℝ) (tauCS : ℝ) (m : UE) (k : ES) (hu : b.userAssoc m k = 0) :
    edgeProcTermReform b tauES tauCS m k = 0 := by
  have hdel0 : ∀ k' ∈ Finset.univ.erase k, b.taskDelegate m k k' = 0 := by
    intro k' hk'
    have hle : b.taskDelegate m k k' ≤ 0 := by
      have := lemma2_single_delegate_le_assoc b hb hL2 m k hk'
      linarith
    linarith [(hb.taskDelegate_bin m k k').nonneg]
  have hcs0 : b.cloudForward m k = 0 := by
    have hle := hL2.cloud_le_assoc m k
    have hnn := (hb.cloudForward_bin m k).nonneg
    linarith
  have hsum1 : ∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k' = 0 :=
    Finset.sum_eq_zero hdel0
  have hsum2 : ∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k' * tauES k' = 0 :=
    Finset.sum_eq_zero fun k' hk' ↦ by rw [hdel0 k' hk', zero_mul]
  change (b.userAssoc m k -
      (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k') - b.cloudForward m k) * tauES k +
    (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k' * tauES k') +
    b.cloudForward m k * tauCS = 0
  rw [hu, hsum1, hsum2, hcs0]
  ring

/-- Shared helper for single-node execution selection: when UE `m` associates with ES `k0`
(`b_m^{k0} = 1`, `∑_k b_m^k ≤ 1`) and `edgeProcTermReform` evaluates to `v ≥ 0` at `k0`, the
reformulated total processing latency equals `tauUE + v`. -/
private lemma totalProcLatencyReform_eq_of_unique_assoc {UE ES Svc : Type*}
    [Fintype ES] [DecidableEq ES] [Nonempty ES]
    (b : LongTermDecision UE ES Svc) (hb : b.IsBinary) (m : UE)
    (hassoc_le : ∑ k : ES, b.userAssoc m k ≤ 1) (hL2 : SatisfiesLemma2 b)
    (tauUE : ℝ) (tauES : ES → ℝ) (tauCS : ℝ) (k0 : ES) (v : ℝ)
    (hk0 : b.userAssoc m k0 = 1)
    (hval0 : edgeProcTermReform b tauES tauCS m k0 = v) (hv : 0 ≤ v) :
    totalProcLatencyReform b tauUE tauES tauCS m = tauUE + v := by
  have hother : ∀ k : ES, k ≠ k0 → b.userAssoc m k = 0 := by
    intro k hk
    have hpair : b.userAssoc m k + b.userAssoc m k0 ≤ ∑ j : ES, b.userAssoc m j := by
      have hsub : ({k, k0} : Finset ES) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _ ↦ (hb.userAssoc_bin m j).nonneg)
      rw [Finset.sum_pair hk] at hle
      exact hle
    linarith [(hb.userAssoc_bin m k).nonneg]
  change tauUE + Finset.univ.sup' Finset.univ_nonempty (edgeProcTermReform b tauES tauCS m) =
    tauUE + v
  congr 1
  apply le_antisymm
  · apply Finset.sup'_le
    intro k _
    by_cases hk : k = k0
    · rw [hk, hval0]
    · rw [edgeProcTermReform_eq_zero_of_unassoc b hb hL2 tauES tauCS m k (hother k hk)]
      exact hv
  · exact le_trans (le_of_eq hval0.symm)
      (Finset.le_sup' (edgeProcTermReform b tauES tauCS m) (Finset.mem_univ k0))

/-- When UE `m` associates with a unique ES `k0` and executes locally at `k0` (no delegation or
cloud forwarding), `totalProcLatencyReform` equals `tauUE + tauES k0` whenever `tauES k0 ≥ 0`. -/
theorem totalProcLatencyReform_eq_local_es {UE ES Svc : Type*} [Fintype ES] [DecidableEq ES]
    [Nonempty ES] (b : LongTermDecision UE ES Svc) (hb : b.IsBinary) (m : UE)
    (hassoc_le : ∑ k : ES, b.userAssoc m k ≤ 1) (hL2 : SatisfiesLemma2 b)
    (tauUE : ℝ) (tauES : ES → ℝ) (tauCS : ℝ) (k0 : ES)
    (hk0 : b.userAssoc m k0 = 1)
    (hnoDel : ∀ k' ∈ Finset.univ.erase k0, b.taskDelegate m k0 k' = 0)
    (hnoCS : b.cloudForward m k0 = 0) (htau : 0 ≤ tauES k0) :
    totalProcLatencyReform b tauUE tauES tauCS m = tauUE + tauES k0 := by
  apply totalProcLatencyReform_eq_of_unique_assoc b hb m hassoc_le hL2 tauUE tauES tauCS k0
    (tauES k0) hk0 _ htau
  have hsum1 : ∑ k' ∈ Finset.univ.erase k0, b.taskDelegate m k0 k' = 0 :=
    Finset.sum_eq_zero hnoDel
  have hsum2 : ∑ k' ∈ Finset.univ.erase k0, b.taskDelegate m k0 k' * tauES k' = 0 :=
    Finset.sum_eq_zero fun k' hk' ↦ by rw [hnoDel k' hk', zero_mul]
  change (b.userAssoc m k0 -
      (∑ k' ∈ Finset.univ.erase k0, b.taskDelegate m k0 k') - b.cloudForward m k0) * tauES k0 +
    (∑ k' ∈ Finset.univ.erase k0, b.taskDelegate m k0 k' * tauES k') +
    b.cloudForward m k0 * tauCS = tauES k0
  rw [hk0, hsum1, hsum2, hnoCS]
  ring

/-- When UE `m` associates uniquely with ES `k0` and delegates exclusively to assistant ES
`k1 ≠ k0` (`b_m^{k0,k1} = 1`, `b_m^{k0,cs} = 0`), `totalProcLatencyReform` equals
`tauUE + tauES k1` whenever `0 ≤ tauES k1`. -/
theorem totalProcLatencyReform_eq_assistant_es {UE ES Svc : Type*} [Fintype ES] [DecidableEq ES]
    [Nonempty ES] (b : LongTermDecision UE ES Svc) (hb : b.IsBinary) (m : UE)
    (hassoc_le : ∑ k : ES, b.userAssoc m k ≤ 1) (hL2 : SatisfiesLemma2 b)
    (tauUE : ℝ) (tauES : ES → ℝ) (tauCS : ℝ) (k0 k1 : ES)
    (hk1 : k1 ∈ Finset.univ.erase k0) (hk0 : b.userAssoc m k0 = 1)
    (hdel1 : b.taskDelegate m k0 k1 = 1)
    (hdelOther : ∀ k' ∈ Finset.univ.erase k0, k' ≠ k1 → b.taskDelegate m k0 k' = 0)
    (hnoCS : b.cloudForward m k0 = 0) (htau : 0 ≤ tauES k1) :
    totalProcLatencyReform b tauUE tauES tauCS m = tauUE + tauES k1 := by
  apply totalProcLatencyReform_eq_of_unique_assoc b hb m hassoc_le hL2 tauUE tauES tauCS k0
    (tauES k1) hk0 _ htau
  have hsum1 : ∑ k' ∈ Finset.univ.erase k0, b.taskDelegate m k0 k' = 1 := by
    rw [Finset.sum_eq_single k1]
    · exact hdel1
    · intro k' hk' hne; exact hdelOther k' hk' hne
    · intro hmem; exact (hmem hk1).elim
  have hsum2 : ∑ k' ∈ Finset.univ.erase k0, b.taskDelegate m k0 k' * tauES k' = tauES k1 := by
    rw [Finset.sum_eq_single k1]
    · rw [hdel1, one_mul]
    · intro k' hk' hne; rw [hdelOther k' hk' hne, zero_mul]
    · intro hmem; exact (hmem hk1).elim
  change (b.userAssoc m k0 -
      (∑ k' ∈ Finset.univ.erase k0, b.taskDelegate m k0 k') - b.cloudForward m k0) * tauES k0 +
    (∑ k' ∈ Finset.univ.erase k0, b.taskDelegate m k0 k' * tauES k') +
    b.cloudForward m k0 * tauCS = tauES k1
  rw [hk0, hsum1, hsum2, hnoCS]
  ring

/-- When UE `m` associates uniquely with ES `k0` and forwards exclusively to the cloud
(`b_m^{k0,cs} = 1`, no ES–ES delegation), `totalProcLatencyReform` equals `tauUE + tauCS`
whenever `0 ≤ tauCS`. -/
theorem totalProcLatencyReform_eq_cloud {UE ES Svc : Type*} [Fintype ES] [DecidableEq ES]
    [Nonempty ES] (b : LongTermDecision UE ES Svc) (hb : b.IsBinary) (m : UE)
    (hassoc_le : ∑ k : ES, b.userAssoc m k ≤ 1) (hL2 : SatisfiesLemma2 b)
    (tauUE : ℝ) (tauES : ES → ℝ) (tauCS : ℝ) (k0 : ES)
    (hk0 : b.userAssoc m k0 = 1)
    (hnoDel : ∀ k' ∈ Finset.univ.erase k0, b.taskDelegate m k0 k' = 0)
    (hCS : b.cloudForward m k0 = 1) (htau : 0 ≤ tauCS) :
    totalProcLatencyReform b tauUE tauES tauCS m = tauUE + tauCS := by
  apply totalProcLatencyReform_eq_of_unique_assoc b hb m hassoc_le hL2 tauUE tauES tauCS k0
    tauCS hk0 _ htau
  have hsum1 : ∑ k' ∈ Finset.univ.erase k0, b.taskDelegate m k0 k' = 0 :=
    Finset.sum_eq_zero hnoDel
  have hsum2 : ∑ k' ∈ Finset.univ.erase k0, b.taskDelegate m k0 k' * tauES k' = 0 :=
    Finset.sum_eq_zero fun k' hk' ↦ by rw [hnoDel k' hk', zero_mul]
  change (b.userAssoc m k0 -
      (∑ k' ∈ Finset.univ.erase k0, b.taskDelegate m k0 k') - b.cloudForward m k0) * tauES k0 +
    (∑ k' ∈ Finset.univ.erase k0, b.taskDelegate m k0 k' * tauES k') +
    b.cloudForward m k0 * tauCS = tauCS
  rw [hk0, hsum1, hsum2, hCS]
  ring

/-! ### Section III.C: Feasible-Region Tightening and Two-Timescale Decomposition -/

/-- Structural tightening (`main.tex:649`): replacing (`setb_c`) and (`setb_d`) by Lemma 2
(`lemma2`) inside `ℬ'[t]` always yields a point in the original long-term feasible set `ℬ[t]`. -/
theorem inFeasibleB_of_BPrime_and_lemma2 {UE ES Svc : Type*} [Fintype ES] [Fintype Svc]
    [DecidableEq ES] {nMax : ES → ℝ} {b : LongTermDecision UE ES Svc}
    (hbp : InFeasibleBPrime nMax b) (hL2 : SatisfiesLemma2 b) :
    InFeasibleB nMax b where
  is_binary := hbp.is_binary
  assoc_le_one := hbp.assoc_le_one
  delegate_cloud_le_one k m :=
    le_trans (hL2.combined_le_assoc m k) (hbp.is_binary.userAssoc_bin m k).le_one
  delegate_le_one m k :=
    le_trans (hL2.delegate_le_assoc m k) (hbp.is_binary.userAssoc_bin m k).le_one
  one_le_deploy := hbp.one_le_deploy
  deploy_le_max := hbp.deploy_le_max

/-- Exact equivalence of the L-SP feasible region (`main.tex:649`): under Lemma 2, belonging to
the reduced set `ℬ'[t]` is equivalent to belonging to the original set `ℬ[t]`. -/
theorem inFeasibleBPrime_and_lemma2_iff {UE ES Svc : Type*} [Fintype ES] [Fintype Svc]
    [DecidableEq ES] {nMax : ES → ℝ} {b : LongTermDecision UE ES Svc} :
    (InFeasibleBPrime nMax b ∧ SatisfiesLemma2 b) ↔
    (InFeasibleB nMax b ∧ SatisfiesLemma2 b) := by
  constructor
  · rintro ⟨hbp, hL2⟩
    exact ⟨inFeasibleB_of_BPrime_and_lemma2 hbp hL2, hL2⟩
  · rintro ⟨hb, hL2⟩
    exact ⟨⟨hb.is_binary, hb.assoc_le_one, hb.one_le_deploy, hb.deploy_le_max⟩, hL2⟩

/-- Strictness witness (`main.tex:649`): Lemma 2 is strictly tighter than constraints (`setb_c`)
and (`setb_d`) inside `ℬ[t]`. -/
theorem lemma2_strictly_tighter_than_setb_cd :
    ∃ (b : LongTermDecision (Fin 2) (Fin 2) (Fin 2)) (nMax : Fin 2 → ℝ),
      InFeasibleB nMax b ∧ ¬ SatisfiesLemma2 b := by
  let b : LongTermDecision (Fin 2) (Fin 2) (Fin 2) :=
    { svcDeploy := fun _ _ ↦ 1
      userAssoc := fun _ _ ↦ 0
      taskDelegate := fun _ _ _ ↦ 0
      cloudForward := fun m k ↦ if m = 0 ∧ k = 0 then 1 else 0 }
  refine ⟨b, fun _ ↦ 2, ?_, ?_⟩
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _; exact IsBinary.one
    · intro _ _; exact IsBinary.zero
    · intro _ _ _; exact IsBinary.zero
    · intro m k; fin_cases m <;> fin_cases k <;> simp [b, IsBinary.zero, IsBinary.one]
    · intro m; simp [b]
    · intro k m; fin_cases k <;> fin_cases m <;> simp [b]
    · intro m k; simp [b]
    · intro k; simp [b]
    · intro k; simp [b]
  · intro hL2
    have h00 := hL2.cloud_le_assoc 0 0
    simp [b] at h00
    linarith

/-- Exact feasibility equivalence between the JSCP problem (`eq:Main`, augmented by structural
Lemmas 1–3) and the pair of Long-Term (`eq:long-term`) and Short-Term (`eq:short-term`)
subproblems (`main.tex:641–657`). -/
theorem jscp_feasible_and_lemmas_iff_lsp_ssp {UE ES Svc Slot : Type*}
    [Fintype UE] [Fintype ES] [Fintype Svc] [DecidableEq ES]
    (reqSvc : UE → Svc) (nMax : ES → ℝ) (pMax : UE → ℝ) (cMax : ℝ)
    (eMax : UE → ℝ) (rMin : ℝ) (tasks : UE → Slot → TaskSpec)
    (bPrev : LongTermDecision UE ES Svc) (cost : CostParams)
    (tauE2E energy rate : UE → Slot → ℝ)
    (b : LongTermDecision UE ES Svc) (st : Slot → ShortTermDecision UE) :
    (JSCPFeasible nMax pMax cMax eMax rMin tasks bPrev cost tauE2E energy rate b st ∧
      SatisfiesLemma1 reqSvc b ∧ SatisfiesLemma2 b ∧ SatisfiesLemma3 reqSvc b) ↔
    (LSPFeasible reqSvc nMax cMax rMin tasks bPrev cost tauE2E rate b ∧
      SSPFeasible pMax eMax rMin tasks tauE2E energy rate st) := by
  constructor
  · rintro ⟨hj, hL1, hL2, hL3⟩
    refine ⟨?_, ?_⟩
    · exact
        { deadline_le := hj.deadline_le
          rate_ge := hj.rate_ge
          cost_le := hj.cost_le
          lemma1 := hL1
          lemma2 := hL2
          lemma3 := hL3
          mem_BPrime :=
            ⟨hj.mem_B.is_binary, hj.mem_B.assoc_le_one,
              hj.mem_B.one_le_deploy, hj.mem_B.deploy_le_max⟩ }
    · exact
        { deadline_le := hj.deadline_le
          energy_le := hj.energy_le
          rate_ge := hj.rate_ge
          mem_psi := hj.mem_psi
          mem_P := hj.mem_P }
  · rintro ⟨hl, hs⟩
    refine ⟨?_, hl.lemma1, hl.lemma2, hl.lemma3⟩
    exact
      { deadline_le := hl.deadline_le
        energy_le := hs.energy_le
        rate_ge := hl.rate_ge
        cost_le := hl.cost_le
        mem_B := inFeasibleB_of_BPrime_and_lemma2 hl.mem_BPrime hl.lemma2
        mem_psi := hs.mem_psi
        mem_P := hs.mem_P }

end Papers.arxiv_2607_18288
