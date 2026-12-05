module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Md. Mahfujur Rahman, Alistair Barros, Raja Jurdak, Darshika Koggalahewa, "EVTradeMatch: A
Mobility-Aware Multi-Objective Matching Framework for EV--EV Energy Trading", arXiv:2609.10551v1,
https://arxiv.org/abs/2609.10551v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_10551.MobilityAndSuitability
public import TauCeti.Combinatorics.Graph.Matching.Capacitated

/-!
# Multi-Objective MILP Formulation and Bipartite Matching Bridge for EVTradeMatch

Formalization of the EV--EV trading MILP, feasible universe `Ω`, objective bounds, slot-wise
coverage identities, and capacitated bipartite matching equivalence in
Rahman--Barros--Jurdak--Koggalahewa (*EVTradeMatch: A Mobility-Aware Multi-Objective Matching
Framework for EV--EV Energy Trading*, arXiv:2609.10551).

## Main declarations

- `Papers.arxiv_2609_10551.Session`, `Papers.arxiv_2609_10551.TradingInstance`,
  `Papers.arxiv_2609_10551.feasibleUniverse`,
  `Papers.arxiv_2609_10551.mem_feasibleUniverse_iff`,
  `Papers.arxiv_2609_10551.eq_slot_of_mem_feasibleUniverse`.
- `Papers.arxiv_2609_10551.IsMilpFeasible`, `Papers.arxiv_2609_10551.IsSessionSetFeasible`,
  `Papers.arxiv_2609_10551.IsSessionSetFeasible.mono`,
  `Papers.arxiv_2609_10551.IsSessionSetFeasible.empty`,
  `Papers.arxiv_2609_10551.sessionIndicator`, `Papers.arxiv_2609_10551.activeSessions`,
  `Papers.arxiv_2609_10551.milpEquivSessionSet`.
- `Papers.arxiv_2609_10551.evTradingGraph`, `Papers.arxiv_2609_10551.evTradingGraph_loopless`,
  `Papers.arxiv_2609_10551.evTradingGraph_isBipartition`,
  `Papers.arxiv_2609_10551.isSessionSetFeasible_iff_isCapacitatedMatching`.
- `Papers.arxiv_2609_10551.matchCountObj`, `Papers.arxiv_2609_10551.transferredEnergyObj`,
  `Papers.arxiv_2609_10551.mobilityCostObj`, `Papers.arxiv_2609_10551.suitabilityObj`,
  `Papers.arxiv_2609_10551.matchingCoverage`, `Papers.arxiv_2609_10551.card_le_card_consumer`,
  `Papers.arxiv_2609_10551.card_le_card_provider`, `Papers.arxiv_2609_10551.card_le_sum_cap`,
  `Papers.arxiv_2609_10551.matchingCoverage_le_one`,
  `Papers.arxiv_2609_10551.suitabilityObj_lt_matchCountObj`,
  `Papers.arxiv_2609_10551.sum_slotMatchedConsumers_eq_card`,
  `Papers.arxiv_2609_10551.card_slotMatchedConsumers_eq_slotMatchedProviders`,
  `Papers.arxiv_2609_10551.card_slotMatchedConsumers_le_feasible`.
- `Papers.arxiv_2609_10551.exampleTradingInstance`, `Papers.arxiv_2609_10551.exampleMatching`,
  `Papers.arxiv_2609_10551.exampleMatching_witness`.

## Source correspondence

* Section 4.2–4.6 (Research Methodology): Notation (Sec. 4.2), Decision Variable
  (`X_{ijk}^t`, Sec. 4.3), Constraints C1–C6 (Sec. 4.4), Model Assumptions (Sec. 4.5), and
  MILP Objectives `f₁`–`f₄` (Sec. 4.6).
* Section 5.7: slot-wise feasible and matched event identities.
-/

@[expose] public section

open scoped Graph

namespace Papers.arxiv_2609_10551

/-! ### 1. Sessions, trading instance, and feasible opportunity universe -/

section InstanceAndUniverse

/-- Candidate EV--EV trading session `(i, j, k, t)` at WCP `k` during slot `t`. -/
@[ext] structure Session (C S K : Type*) (T : ℕ) where
  /-- Consumer EV decision event index `i ∈ C`. -/
  consumer : C
  /-- Provider EV decision event index `j ∈ S`. -/
  provider : S
  /-- Candidate wireless charging pad `k ∈ K`. -/
  wcp : K
  /-- Discrete time slot `t ∈ Fin T`. -/
  slot : Fin T
  deriving DecidableEq

/-- Equivalence between `Session C S K T` and `C × S × K × Fin T`. -/
def sessionEquivProd (C S K : Type*) (T : ℕ) : Session C S K T ≃ C × S × K × Fin T where
  toFun s := (s.consumer, s.provider, s.wcp, s.slot)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma sessionEquivProd_apply {C S K : Type*} {T : ℕ} (s : Session C S K T) :
    sessionEquivProd C S K T s = (s.consumer, s.provider, s.wcp, s.slot) := rfl
@[simp, grind =] lemma sessionEquivProd_symm_apply {C S K : Type*} {T : ℕ}
    (x : C × S × K × Fin T) :
    (sessionEquivProd C S K T).symm x = ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩ := rfl
/-- Finite enumeration of candidate sessions from finite consumer, provider, and WCP types. -/
instance instFintypeSession {C S K : Type*} {T : ℕ} [Fintype C] [Fintype S] [Fintype K] :
    Fintype (Session C S K T) := Fintype.ofEquiv (C × S × K × Fin T) (sessionEquivProd C S K T).symm

/-- Data bundle specifying an EVTradeMatch optimization instance. -/
structure TradingInstance (C S K : Type*) (T : ℕ) where
  /-- Travel distance `d_{ik}` from consumer `i` to WCP `k`. -/
  distC : C → K → ℝ
  /-- Travel distance `d_{jk}` from provider `j` to WCP `k`. -/
  distS : S → K → ℝ
  /-- Arrival time `a_{ik}` of consumer `i` at WCP `k`. -/
  arrC : C → K → ℝ
  /-- Arrival time `a_{jk}` of provider `j` at WCP `k`. -/
  arrS : S → K → ℝ
  /-- Waiting tolerance `W_i` of consumer `i`. -/
  waitC : C → ℝ
  /-- Waiting tolerance `W_j` of provider `j`. -/
  waitS : S → ℝ
  /-- Energy demand `E_i` of consumer `i`. -/
  demandC : C → ℝ
  /-- Energy supply `E_j` of provider `j`. -/
  supplyS : S → ℝ
  /-- Charging rate `p_k` of WCP `k`. -/
  chargeSpeed : K → ℝ
  /-- Simultaneous-session capacity `Cap_k^t` of WCP `k` during slot `t`. -/
  cap : K → Fin T → ℕ
  /-- Duration `Δ` of each discrete time slot. -/
  slotDur : ℝ
  /-- Maximum allowable detour distance `Dist^c_max` for consumers. -/
  distMaxC : ℝ
  /-- Maximum allowable detour distance `Dist^s_max` for providers. -/
  distMaxS : ℝ
  /-- Raw suitability score `s^c_{ik}` for consumer `i` at WCP `k`. -/
  rawScoreC : C → K → ℝ
  /-- Raw suitability score `s^p_{jk}` for provider `j` at WCP `k`. -/
  rawScoreS : S → K → ℝ
  /-- Distance normalization denominator `D_max`. -/
  distNorm : ℝ
  /-- Waiting-time normalization denominator `W_max`. -/
  waitNorm : ℝ
  /-- Weight `α` on normalized total travel distance. -/
  weightDist : ℝ
  /-- Weight `β` on normalized arrival-time mismatch. -/
  weightWait : ℝ

namespace TradingInstance
variable {C S K : Type*} {T : ℕ} (inst : TradingInstance C S K T)

/-- Consumer spatial feasibility indicator `A^c_{ik}`. -/
noncomputable def spatialIndC (i : C) (k : K) : ℝ := spatialIndicator (inst.distC i k) inst.distMaxC
/-- Provider spatial feasibility indicator `A^s_{jk}`. -/
noncomputable def spatialIndS (j : S) (k : K) : ℝ := spatialIndicator (inst.distS j k) inst.distMaxS
/-- Consumer slot-membership indicator `B^c_{ik,t}`. -/
noncomputable def slotIndC (i : C) (k : K) (t : Fin T) : ℝ :=
  slotMembership inst.slotDur T t (inst.arrC i k)
/-- Provider slot-membership indicator `B^s_{jk,t}`. -/
noncomputable def slotIndS (j : S) (k : K) (t : Fin T) : ℝ :=
  slotMembership inst.slotDur T t (inst.arrS j k)
/-- Slot-indexed temporal feasibility indicator `A_{ijk,t}`. -/
noncomputable def temporalInd (i : C) (j : S) (k : K) (t : Fin T) : ℝ :=
  temporalIndicator inst.slotDur T (inst.arrC i k) (inst.arrS j k) (inst.waitC i) (inst.waitS j) t
/-- Maximum transferable energy `\bar{E}_{ijk}` within one slot. -/
noncomputable def maxTransfer (i : C) (j : S) (k : K) : ℝ :=
  transferCap (inst.demandC i) (inst.supplyS j) (inst.chargeSpeed k) inst.slotDur
/-- Pairwise suitability score `q_{ijk}`. -/
noncomputable def pairSuit (i : C) (j : S) (k : K) : ℝ :=
  pairSuitability (inst.rawScoreC i k) (inst.rawScoreS j k)
/-- Per-session normalized mobility cost. -/
noncomputable def sessionMobilityCost (i : C) (j : S) (k : K) : ℝ :=
  inst.weightDist * ((inst.distC i k + inst.distS j k) / inst.distNorm) +
    inst.weightWait * (|inst.arrC i k - inst.arrS j k| / inst.waitNorm)

lemma spatialIndC_def (i : C) (k : K) :
    inst.spatialIndC i k = spatialIndicator (inst.distC i k) inst.distMaxC := rfl
lemma spatialIndS_def (j : S) (k : K) :
    inst.spatialIndS j k = spatialIndicator (inst.distS j k) inst.distMaxS := rfl
lemma slotIndC_def (i : C) (k : K) (t : Fin T) :
    inst.slotIndC i k t = slotMembership inst.slotDur T t (inst.arrC i k) := rfl
lemma slotIndS_def (j : S) (k : K) (t : Fin T) :
    inst.slotIndS j k t = slotMembership inst.slotDur T t (inst.arrS j k) := rfl
lemma temporalInd_def (i : C) (j : S) (k : K) (t : Fin T) :
    inst.temporalInd i j k t = temporalIndicator inst.slotDur T (inst.arrC i k) (inst.arrS j k)
      (inst.waitC i) (inst.waitS j) t := rfl
lemma maxTransfer_def (i : C) (j : S) (k : K) : inst.maxTransfer i j k =
    transferCap (inst.demandC i) (inst.supplyS j) (inst.chargeSpeed k) inst.slotDur := rfl
lemma pairSuit_def (i : C) (j : S) (k : K) :
    inst.pairSuit i j k = pairSuitability (inst.rawScoreC i k) (inst.rawScoreS j k) := rfl
lemma sessionMobilityCost_def (i : C) (j : S) (k : K) : inst.sessionMobilityCost i j k =
    inst.weightDist * ((inst.distC i k + inst.distS j k) / inst.distNorm) +
      inst.weightWait * (|inst.arrC i k - inst.arrS j k| / inst.waitNorm) := rfl
@[simp, grind =] lemma spatialIndC_eq_one_iff (i : C) (k : K) :
    inst.spatialIndC i k = 1 ↔ inst.distC i k ≤ inst.distMaxC := by
  rw [spatialIndC_def, spatialIndicator_eq_one_iff]
@[simp, grind =] lemma spatialIndC_eq_zero_iff (i : C) (k : K) :
    inst.spatialIndC i k = 0 ↔ inst.distMaxC < inst.distC i k := by
  rw [spatialIndC_def, spatialIndicator_eq_zero_iff]
@[simp, grind =] lemma spatialIndS_eq_one_iff (j : S) (k : K) :
    inst.spatialIndS j k = 1 ↔ inst.distS j k ≤ inst.distMaxS := by
  rw [spatialIndS_def, spatialIndicator_eq_one_iff]
@[simp, grind =] lemma spatialIndS_eq_zero_iff (j : S) (k : K) :
    inst.spatialIndS j k = 0 ↔ inst.distMaxS < inst.distS j k := by
  rw [spatialIndS_def, spatialIndicator_eq_zero_iff]
@[simp, grind =] lemma slotIndC_eq_one_iff (i : C) (k : K) (t : Fin T) :
    inst.slotIndC i k t = 1 ↔ (t.1 : ℝ) * inst.slotDur ≤ inst.arrC i k ∧
      inst.arrC i k < ((t.1 : ℝ) + 1) * inst.slotDur := by
  rw [slotIndC_def, slotMembership_eq_one_iff]
@[simp, grind =] lemma slotIndS_eq_one_iff (j : S) (k : K) (t : Fin T) :
    inst.slotIndS j k t = 1 ↔ (t.1 : ℝ) * inst.slotDur ≤ inst.arrS j k ∧
      inst.arrS j k < ((t.1 : ℝ) + 1) * inst.slotDur := by
  rw [slotIndS_def, slotMembership_eq_one_iff]
@[simp, grind =] lemma temporalInd_eq_one_iff (i : C) (j : S) (k : K) (t : Fin T) :
    inst.temporalInd i j k t = 1 ↔ |inst.arrC i k - inst.arrS j k| ≤
      min (inst.waitC i) (inst.waitS j) ∧ inst.slotIndC i k t = 1 ∧ inst.slotIndS j k t = 1 := by
  rw [temporalInd_def, temporalIndicator_eq_one_iff, slotIndC_def, slotIndS_def]
lemma spatialIndC_isBinary (i : C) (k : K) : Optimization.IsBinary (inst.spatialIndC i k) :=
  spatialIndicator_isBinary _ _
lemma spatialIndS_isBinary (j : S) (k : K) : Optimization.IsBinary (inst.spatialIndS j k) :=
  spatialIndicator_isBinary _ _
lemma temporalInd_isBinary (i : C) (j : S) (k : K) (t : Fin T) :
    Optimization.IsBinary (inst.temporalInd i j k t) := temporalIndicator_isBinary _ _ _ _ _ _ _
lemma maxTransfer_nonneg {i : C} {j : S} {k : K} (hc : 0 ≤ inst.demandC i)
    (hs : 0 ≤ inst.supplyS j) (hp : 0 ≤ inst.chargeSpeed k) (hΔ : 0 ≤ inst.slotDur) :
    0 ≤ inst.maxTransfer i j k := transferCap_nonneg hc hs hp hΔ
lemma pairSuit_pos (i : C) (j : S) (k : K) : 0 < inst.pairSuit i j k := pairSuitability_pos _ _
lemma pairSuit_lt_one (i : C) (j : S) (k : K) : inst.pairSuit i j k < 1 :=
  pairSuitability_lt_one _ _
lemma sessionMobilityCost_nonneg {i : C} {j : S} {k : K} (hc : 0 ≤ inst.distC i k)
    (hs : 0 ≤ inst.distS j k) (hDN : 0 < inst.distNorm) (hWN : 0 < inst.waitNorm)
    (hWD : 0 ≤ inst.weightDist) (hWW : 0 ≤ inst.weightWait) :
    0 ≤ inst.sessionMobilityCost i j k := by
  rw [sessionMobilityCost_def]
  exact add_nonneg (mul_nonneg hWD (div_nonneg (add_nonneg hc hs) hDN.le))
    (mul_nonneg hWW (div_nonneg (abs_nonneg _) hWN.le))
lemma sessionMobilityCost_le {i : C} {j : S} {k : K} (hDN : 0 < inst.distNorm)
    (hWN : 0 < inst.waitNorm) (hWD : 0 ≤ inst.weightDist) (hWW : 0 ≤ inst.weightWait)
    (hdc : inst.distC i k ≤ inst.distMaxC) (hds : inst.distS j k ≤ inst.distMaxS)
    (hw : |inst.arrC i k - inst.arrS j k| ≤ min (inst.waitC i) (inst.waitS j)) :
    inst.sessionMobilityCost i j k ≤
      inst.weightDist * ((inst.distMaxC + inst.distMaxS) / inst.distNorm) +
        inst.weightWait * (min (inst.waitC i) (inst.waitS j) / inst.waitNorm) := by
  rw [sessionMobilityCost_def]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add hdc hds) hDN.le) hWD)
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw hWN.le) hWW)
end TradingInstance

section FeasibleUniverse
variable {C S K : Type*} {T : ℕ} [Fintype C] [Fintype S] [Fintype K]
  (inst : TradingInstance C S K T)

/-- Feasible trading opportunity universe `Ω`: sessions with `spatialIndC = 1`, `spatialIndS = 1`,
and `temporalInd = 1`. -/
noncomputable def feasibleUniverse : Finset (Session C S K T) := by
  classical
  exact Finset.univ.filter fun s ↦ inst.spatialIndC s.consumer s.wcp = 1 ∧
    inst.spatialIndS s.provider s.wcp = 1 ∧ inst.temporalInd s.consumer s.provider s.wcp s.slot = 1

lemma feasibleUniverse_def : feasibleUniverse inst = by
    classical
    exact Finset.univ.filter fun s ↦ inst.spatialIndC s.consumer s.wcp = 1 ∧
      inst.spatialIndS s.provider s.wcp = 1 ∧
      inst.temporalInd s.consumer s.provider s.wcp s.slot = 1 := rfl
@[simp, grind =] theorem mem_feasibleUniverse_iff (s : Session C S K T) :
    s ∈ feasibleUniverse inst ↔ inst.spatialIndC s.consumer s.wcp = 1 ∧
      inst.spatialIndS s.provider s.wcp = 1 ∧
      inst.temporalInd s.consumer s.provider s.wcp s.slot = 1 := by
  classical simp [feasibleUniverse_def]
/-- Unfolded spatiotemporal characterization of membership in `feasibleUniverse`. -/
theorem mem_feasibleUniverse_iff_bounds (s : Session C S K T) :
    s ∈ feasibleUniverse inst ↔ inst.distC s.consumer s.wcp ≤ inst.distMaxC ∧
      inst.distS s.provider s.wcp ≤ inst.distMaxS ∧ |inst.arrC s.consumer s.wcp -
        inst.arrS s.provider s.wcp| ≤ min (inst.waitC s.consumer) (inst.waitS s.provider) ∧
      inst.slotIndC s.consumer s.wcp s.slot = 1 ∧
      inst.slotIndS s.provider s.wcp s.slot = 1 := by
  simp only [mem_feasibleUniverse_iff, TradingInstance.spatialIndC_eq_one_iff,
    TradingInstance.spatialIndS_eq_one_iff, TradingInstance.temporalInd_eq_one_iff]
/-- Every session in `feasibleUniverse` uses a WCP in `feasibleWCPs` for both participants. -/
theorem mem_feasibleWCPs_of_mem_feasibleUniverse [DecidableEq K] {s : Session C S K T}
    (hs : s ∈ feasibleUniverse inst) : s.wcp ∈ feasibleWCPs inst.distC inst.distMaxC s.consumer ∩
      feasibleWCPs inst.distS inst.distMaxS s.provider := by
  rw [mem_feasibleUniverse_iff] at hs; rw [mem_feasibleWCPs_inter_iff]; exact ⟨hs.1, hs.2.1⟩
/-- Slot uniqueness in `feasibleUniverse`: for `0 < inst.slotDur`, a triple `(i, j, k)` appears
in at most one time slot inside `feasibleUniverse`. -/
theorem eq_slot_of_mem_feasibleUniverse {inst : TradingInstance C S K T} (hΔ : 0 < inst.slotDur)
    {s₁ s₂ : Session C S K T} (h₁ : s₁ ∈ feasibleUniverse inst)
    (h₂ : s₂ ∈ feasibleUniverse inst) (hc : s₁.consumer = s₂.consumer)
    (hp : s₁.provider = s₂.provider) (hk : s₁.wcp = s₂.wcp) : s₁.slot = s₂.slot := by
  rw [mem_feasibleUniverse_iff] at h₁ h₂
  have ht₁ := h₁.2.2; rw [hc, hp, hk] at ht₁; rw [TradingInstance.temporalInd_def] at ht₁
  exact eq_of_temporalIndicator_eq_one hΔ ht₁ h₂.2.2
end FeasibleUniverse
end InstanceAndUniverse

/-! ### 2. MILP feasibility, session-set feasibility, and exact equivalence -/

section FeasibilityAndEquivalence

private lemma sum_session_eq_nested_aux {C S K M : Type*} {T : ℕ}
    [Fintype C] [Fintype S] [Fintype K] [AddCommMonoid M] (f : Session C S K T → M) :
    ∑ s : Session C S K T, f s = ∑ t : Fin T, ∑ k : K, ∑ i : C, ∑ j : S, f ⟨i, j, k, t⟩ := by
  let e : Session C S K T ≃ Fin T × K × C × S :=
    { toFun s := (s.slot, s.wcp, s.consumer, s.provider)
      invFun p := ⟨p.2.2.1, p.2.2.2, p.2.1, p.1⟩
      left_inv _ := rfl, right_inv _ := rfl }
  rw [Fintype.sum_equiv e f (fun p ↦ f ⟨p.2.2.1, p.2.2.2, p.2.1, p.1⟩) fun _ ↦ rfl]
  simp only [Fintype.sum_prod_type]

private lemma sum_consumer_eq_sum_filter {C S K M : Type*} {T : ℕ}
    [Fintype C] [Fintype S] [Fintype K] [DecidableEq C] [AddCommMonoid M]
    (f : Session C S K T → M) (i : C) : ∑ s ∈ Finset.univ.filter (·.consumer = i), f s =
      ∑ t : Fin T, ∑ k : K, ∑ j : S, f ⟨i, j, k, t⟩ := by
  rw [Finset.sum_filter, sum_session_eq_nested_aux]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by simp [Finset.sum_ite_eq']

private lemma sum_provider_eq_sum_filter {C S K M : Type*} {T : ℕ}
    [Fintype C] [Fintype S] [Fintype K] [DecidableEq S] [AddCommMonoid M]
    (f : Session C S K T → M) (j : S) : ∑ s ∈ Finset.univ.filter (·.provider = j), f s =
      ∑ t : Fin T, ∑ k : K, ∑ i : C, f ⟨i, j, k, t⟩ := by
  rw [Finset.sum_filter, sum_session_eq_nested_aux]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_ite_eq']

private lemma sum_wcp_slot_eq_sum_filter {C S K M : Type*} {T : ℕ}
    [Fintype C] [Fintype S] [Fintype K] [DecidableEq K] [AddCommMonoid M]
    (f : Session C S K T → M) (k : K) (t : Fin T) :
    ∑ s ∈ Finset.univ.filter (fun s ↦ s.wcp = k ∧ s.slot = t), f s =
      ∑ i : C, ∑ j : S, f ⟨i, j, k, t⟩ := by
  rw [Finset.sum_filter, sum_session_eq_nested_aux]
  have hinner (t' : Fin T) :
      ∑ k' : K, ∑ i : C, ∑ j : S, (if k' = k ∧ t' = t then f ⟨i, j, k', t'⟩ else 0) =
        if t' = t then ∑ i : C, ∑ j : S, f ⟨i, j, k, t'⟩ else 0 := by
    by_cases ht : t' = t <;> simp [ht, Finset.sum_ite_eq']
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

variable {C S K : Type*} {T : ℕ}

/-- Real-valued binary indicator equal to `1` if `s ∈ M` and `0` otherwise. -/
noncomputable def sessionIndicator (M : Finset (Session C S K T)) (s : Session C S K T) : ℝ := by
  classical exact if s ∈ M then 1 else 0

lemma sessionIndicator_def (M : Finset (Session C S K T)) (s : Session C S K T) :
    sessionIndicator M s = by classical exact if s ∈ M then 1 else 0 := rfl
lemma sessionIndicator_of_mem {M : Finset (Session C S K T)} {s : Session C S K T} (hs : s ∈ M) :
    sessionIndicator M s = 1 := by classical simp [sessionIndicator_def, hs]
lemma sessionIndicator_of_notMem {M : Finset (Session C S K T)} {s : Session C S K T}
    (hs : s ∉ M) : sessionIndicator M s = 0 := by classical simp [sessionIndicator_def, hs]
@[simp, grind =] lemma sessionIndicator_eq_one_iff (M : Finset (Session C S K T))
    (s : Session C S K T) : sessionIndicator M s = 1 ↔ s ∈ M := by
  by_cases hs : s ∈ M <;> simp [sessionIndicator_of_mem, sessionIndicator_of_notMem, hs]
@[simp, grind =] lemma sessionIndicator_eq_zero_iff (M : Finset (Session C S K T))
    (s : Session C S K T) : sessionIndicator M s = 0 ↔ s ∉ M := by
  by_cases hs : s ∈ M <;> simp [sessionIndicator_of_mem, sessionIndicator_of_notMem, hs]
/-- `sessionIndicator M s` is always binary (`0` or `1`). -/
theorem sessionIndicator_isBinary (M : Finset (Session C S K T)) (s : Session C S K T) :
    Optimization.IsBinary (sessionIndicator M s) := by
  classical simpa [sessionIndicator_def] using Optimization.isBinary_ite (s ∈ M)

private lemma sum_filter_sessionIndicator [Fintype C] [Fintype S] [Fintype K]
    (M : Finset (Session C S K T)) (P : Session C S K T → Prop) [DecidablePred P] :
    ∑ s ∈ Finset.univ.filter P, sessionIndicator M s = ((M.filter P).card : ℝ) := by
  classical
  have h1 : ∑ s ∈ Finset.univ.filter P, sessionIndicator M s =
      ∑ s ∈ Finset.univ.filter P, if s ∈ M then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun s _ ↦ by
      by_cases hs : s ∈ M <;> simp [sessionIndicator_of_mem, sessionIndicator_of_notMem, hs]
  rw [h1, Finset.sum_boole]; congr 2; ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm

section MILPAndSetDefs
variable [Fintype C] [Fintype S] [Fintype K]

/-- Selected session set `activeSessions X = {s | X s = 1}` induced by `X`. -/
noncomputable def activeSessions (X : Session C S K T → ℝ) : Finset (Session C S K T) := by
  classical exact Finset.univ.filter fun s ↦ X s = 1

lemma activeSessions_def (X : Session C S K T → ℝ) :
    activeSessions X = by classical exact Finset.univ.filter fun s ↦ X s = 1 := rfl
@[simp, grind =] lemma mem_activeSessions_iff (X : Session C S K T → ℝ) (s : Session C S K T) :
    s ∈ activeSessions X ↔ X s = 1 := by classical simp [activeSessions_def]
@[simp, grind =] lemma activeSessions_sessionIndicator (M : Finset (Session C S K T)) :
    activeSessions (sessionIndicator M) = M := by ext s; simp
lemma sessionIndicator_activeSessions {X : Session C S K T → ℝ}
    (hbin : ∀ s, Optimization.IsBinary (X s)) : sessionIndicator (activeSessions X) = X := by
  funext s; rcases hbin s with h0 | h1
  · rw [sessionIndicator_of_notMem (by simp [h0]), h0]
  · rw [sessionIndicator_of_mem (by simp [h1]), h1]

/-- Exact MILP feasibility predicate encoding consumer/provider uniqueness, WCP-slot capacity,
spatial reachability, temporal alignment, and binary domain constraints. -/
structure IsMilpFeasible (inst : TradingInstance C S K T) (X : Session C S K T → ℝ) : Prop where
  /-- C1: each consumer EV decision event participates in at most one session. -/
  consumer_unique : ∀ i : C, ∑ t : Fin T, ∑ k : K, ∑ j : S, X ⟨i, j, k, t⟩ ≤ 1
  /-- C2: each provider EV decision event participates in at most one session. -/
  provider_unique : ∀ j : S, ∑ t : Fin T, ∑ k : K, ∑ i : C, X ⟨i, j, k, t⟩ ≤ 1
  /-- C3: simultaneous sessions at WCP `k` in slot `t` do not exceed `inst.cap k t`. -/
  capacity : ∀ k : K, ∀ t : Fin T, ∑ i : C, ∑ j : S, X ⟨i, j, k, t⟩ ≤ (inst.cap k t : ℝ)
  /-- C4 (consumer): `X s ≤ inst.spatialIndC s.consumer s.wcp`. -/
  spatial_consumer : ∀ s : Session C S K T, X s ≤ inst.spatialIndC s.consumer s.wcp
  /-- C4 (provider): `X s ≤ inst.spatialIndS s.provider s.wcp`. -/
  spatial_provider : ∀ s : Session C S K T, X s ≤ inst.spatialIndS s.provider s.wcp
  /-- C5: `X s ≤ inst.temporalInd s.consumer s.provider s.wcp s.slot`. -/
  temporal : ∀ s : Session C S K T, X s ≤ inst.temporalInd s.consumer s.provider s.wcp s.slot
  /-- C6: `X s ∈ {0, 1}` for every candidate session `s`. -/
  binary : ∀ s : Session C S K T, Optimization.IsBinary (X s)

@[simp, grind =] lemma isMilpFeasible_iff (inst : TradingInstance C S K T)
    (X : Session C S K T → ℝ) : IsMilpFeasible inst X ↔
      (∀ i : C, ∑ t : Fin T, ∑ k : K, ∑ j : S, X ⟨i, j, k, t⟩ ≤ 1) ∧
      (∀ j : S, ∑ t : Fin T, ∑ k : K, ∑ i : C, X ⟨i, j, k, t⟩ ≤ 1) ∧
      (∀ k : K, ∀ t : Fin T, ∑ i : C, ∑ j : S, X ⟨i, j, k, t⟩ ≤ (inst.cap k t : ℝ)) ∧
      (∀ s : Session C S K T, X s ≤ inst.spatialIndC s.consumer s.wcp) ∧
      (∀ s : Session C S K T, X s ≤ inst.spatialIndS s.provider s.wcp) ∧
      (∀ s : Session C S K T, X s ≤ inst.temporalInd s.consumer s.provider s.wcp s.slot) ∧
      (∀ s : Session C S K T, Optimization.IsBinary (X s)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩
lemma isMilpFeasible_def (inst : TradingInstance C S K T) (X : Session C S K T → ℝ) :
    IsMilpFeasible inst X = ((∀ i : C, ∑ t : Fin T, ∑ k : K, ∑ j : S, X ⟨i, j, k, t⟩ ≤ 1) ∧
      (∀ j : S, ∑ t : Fin T, ∑ k : K, ∑ i : C, X ⟨i, j, k, t⟩ ≤ 1) ∧
      (∀ k : K, ∀ t : Fin T, ∑ i : C, ∑ j : S, X ⟨i, j, k, t⟩ ≤ (inst.cap k t : ℝ)) ∧
      (∀ s : Session C S K T, X s ≤ inst.spatialIndC s.consumer s.wcp) ∧
      (∀ s : Session C S K T, X s ≤ inst.spatialIndS s.provider s.wcp) ∧
      (∀ s : Session C S K T, X s ≤ inst.temporalInd s.consumer s.provider s.wcp s.slot) ∧
      (∀ s : Session C S K T, Optimization.IsBinary (X s))) := propext (isMilpFeasible_iff inst X)

/-- Combinatorial feasibility predicate for a finite set of selected sessions `M`. -/
structure IsSessionSetFeasible [DecidableEq C] [DecidableEq S] [DecidableEq K]
    (inst : TradingInstance C S K T) (M : Finset (Session C S K T)) : Prop where
  /-- Every selected session belongs to `feasibleUniverse inst`. -/
  subset_feasibleUniverse : M ⊆ feasibleUniverse inst
  /-- Each consumer decision event `i` appears in at most one selected session. -/
  consumer_card_le_one : ∀ i : C, (M.filter (·.consumer = i)).card ≤ 1
  /-- Each provider decision event `j` appears in at most one selected session. -/
  provider_card_le_one : ∀ j : S, (M.filter (·.provider = j)).card ≤ 1
  /-- At most `inst.cap k t` selected sessions occur at WCP `k` in slot `t`. -/
  wcp_slot_card_le_cap :
    ∀ k : K, ∀ t : Fin T, (M.filter fun s ↦ s.wcp = k ∧ s.slot = t).card ≤ inst.cap k t

@[simp, grind =] lemma isSessionSetFeasible_iff [DecidableEq C] [DecidableEq S] [DecidableEq K]
    (inst : TradingInstance C S K T) (M : Finset (Session C S K T)) :
    IsSessionSetFeasible inst M ↔ M ⊆ feasibleUniverse inst ∧
      (∀ i : C, (M.filter (·.consumer = i)).card ≤ 1) ∧
      (∀ j : S, (M.filter (·.provider = j)).card ≤ 1) ∧
      (∀ k : K, ∀ t : Fin T, (M.filter fun s ↦ s.wcp = k ∧ s.slot = t).card ≤ inst.cap k t) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
lemma isSessionSetFeasible_def [DecidableEq C] [DecidableEq S] [DecidableEq K]
    (inst : TradingInstance C S K T) (M : Finset (Session C S K T)) :
    IsSessionSetFeasible inst M = (M ⊆ feasibleUniverse inst ∧
      (∀ i : C, (M.filter (·.consumer = i)).card ≤ 1) ∧
      (∀ j : S, (M.filter (·.provider = j)).card ≤ 1) ∧
      (∀ k : K, ∀ t : Fin T, (M.filter fun s ↦ s.wcp = k ∧ s.slot = t).card ≤ inst.cap k t)) :=
  propext (isSessionSetFeasible_iff inst M)

section SetFeasProps
variable [DecidableEq C] [DecidableEq S] [DecidableEq K]

/-- Hereditary property: every subset of a feasible session set is feasible. -/
theorem IsSessionSetFeasible.mono {inst : TradingInstance C S K T}
    {M N : Finset (Session C S K T)} (hM : IsSessionSetFeasible inst M) (hNM : N ⊆ M) :
    IsSessionSetFeasible inst N :=
  ⟨hNM.trans hM.subset_feasibleUniverse,
    fun i ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hNM)).trans
      (hM.consumer_card_le_one i),
    fun j ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hNM)).trans
      (hM.provider_card_le_one j),
    fun k t ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hNM)).trans
      (hM.wcp_slot_card_le_cap k t)⟩
/-- The empty session set is always feasible. -/
theorem IsSessionSetFeasible.empty (inst : TradingInstance C S K T) : IsSessionSetFeasible inst ∅ :=
  ⟨Finset.empty_subset _, fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp⟩
lemma IsSessionSetFeasible.eq_of_consumer_eq {inst : TradingInstance C S K T}
    {M : Finset (Session C S K T)} (hM : IsSessionSetFeasible inst M)
    {s₁ s₂ : Session C S K T} (hs₁ : s₁ ∈ M) (hs₂ : s₂ ∈ M)
    (heq : s₁.consumer = s₂.consumer) : s₁ = s₂ :=
  Finset.card_le_one.mp (hM.consumer_card_le_one s₂.consumer) s₁
    (Finset.mem_filter.mpr ⟨hs₁, heq⟩) s₂ (Finset.mem_filter.mpr ⟨hs₂, rfl⟩)
lemma IsSessionSetFeasible.eq_of_provider_eq {inst : TradingInstance C S K T}
    {M : Finset (Session C S K T)} (hM : IsSessionSetFeasible inst M)
    {s₁ s₂ : Session C S K T} (hs₁ : s₁ ∈ M) (hs₂ : s₂ ∈ M)
    (heq : s₁.provider = s₂.provider) : s₁ = s₂ :=
  Finset.card_le_one.mp (hM.provider_card_le_one s₂.provider) s₁
    (Finset.mem_filter.mpr ⟨hs₁, heq⟩) s₂ (Finset.mem_filter.mpr ⟨hs₂, rfl⟩)

/-- Exact equivalence between MILP feasibility of `sessionIndicator M` and session-set
feasibility of `M`. -/
theorem isMilpFeasible_sessionIndicator_iff (inst : TradingInstance C S K T)
    (M : Finset (Session C S K T)) :
    IsMilpFeasible inst (sessionIndicator M) ↔ IsSessionSetFeasible inst M := by
  constructor
  · intro h; refine ⟨fun s hs ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun k t ↦ ?_⟩
    · rw [mem_feasibleUniverse_iff]; have hx := sessionIndicator_of_mem hs
      refine ⟨le_antisymm (inst.spatialIndC_isBinary _ _).le_one (hx ▸ h.spatial_consumer s),
        le_antisymm (inst.spatialIndS_isBinary _ _).le_one (hx ▸ h.spatial_provider s),
        le_antisymm (inst.temporalInd_isBinary _ _ _ _).le_one (hx ▸ h.temporal s)⟩
    · have hle := h.consumer_unique i
      rw [← sum_consumer_eq_sum_filter, sum_filter_sessionIndicator] at hle; exact_mod_cast hle
    · have hle := h.provider_unique j
      rw [← sum_provider_eq_sum_filter, sum_filter_sessionIndicator] at hle; exact_mod_cast hle
    · have hle := h.capacity k t
      rw [← sum_wcp_slot_eq_sum_filter, sum_filter_sessionIndicator] at hle; exact_mod_cast hle
  · intro h
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun k t ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_,
      fun s ↦ sessionIndicator_isBinary M s⟩
    · rw [← sum_consumer_eq_sum_filter, sum_filter_sessionIndicator]
      exact_mod_cast h.consumer_card_le_one i
    · rw [← sum_provider_eq_sum_filter, sum_filter_sessionIndicator]
      exact_mod_cast h.provider_card_le_one j
    · rw [← sum_wcp_slot_eq_sum_filter, sum_filter_sessionIndicator]
      exact_mod_cast h.wcp_slot_card_le_cap k t
    · by_cases hs : s ∈ M
      · rw [sessionIndicator_of_mem hs,
          ((mem_feasibleUniverse_iff inst s).mp (h.subset_feasibleUniverse hs)).1]
      · rw [sessionIndicator_of_notMem hs]; exact (inst.spatialIndC_isBinary _ _).nonneg
    · by_cases hs : s ∈ M
      · rw [sessionIndicator_of_mem hs,
          ((mem_feasibleUniverse_iff inst s).mp (h.subset_feasibleUniverse hs)).2.1]
      · rw [sessionIndicator_of_notMem hs]; exact (inst.spatialIndS_isBinary _ _).nonneg
    · by_cases hs : s ∈ M
      · rw [sessionIndicator_of_mem hs,
          ((mem_feasibleUniverse_iff inst s).mp (h.subset_feasibleUniverse hs)).2.2]
      · rw [sessionIndicator_of_notMem hs]; exact (inst.temporalInd_isBinary _ _ _ _).nonneg

/-- Every MILP-feasible assignment `X` induces a feasible session set `activeSessions X`. -/
theorem isSessionSetFeasible_activeSessions {inst : TradingInstance C S K T}
    {X : Session C S K T → ℝ} (hX : IsMilpFeasible inst X) :
    IsSessionSetFeasible inst (activeSessions X) := by
  rw [← isMilpFeasible_sessionIndicator_iff, sessionIndicator_activeSessions hX.binary]; exact hX

/-- Exact equivalence between MILP-feasible real decision assignments and feasible session sets. -/
noncomputable def milpEquivSessionSet (inst : TradingInstance C S K T) :
    {X // IsMilpFeasible inst X} ≃ {M // IsSessionSetFeasible inst M} where
  toFun X := ⟨activeSessions X.1, isSessionSetFeasible_activeSessions X.2⟩
  invFun M := ⟨sessionIndicator M.1, (isMilpFeasible_sessionIndicator_iff inst M.1).mpr M.2⟩
  left_inv X := Subtype.ext (sessionIndicator_activeSessions X.2.binary)
  right_inv M := Subtype.ext (activeSessions_sessionIndicator M.1)

@[simp, grind =] lemma milpEquivSessionSet_apply (inst : TradingInstance C S K T)
    (X : {X // IsMilpFeasible inst X}) :
    (milpEquivSessionSet inst X : Finset (Session C S K T)) = activeSessions X.1 := rfl
@[simp, grind =] lemma milpEquivSessionSet_symm_apply (inst : TradingInstance C S K T)
    (M : {M // IsSessionSetFeasible inst M}) :
    ((milpEquivSessionSet inst).symm M : Session C S K T → ℝ) = sessionIndicator M.1 := rfl
end SetFeasProps
end MILPAndSetDefs
end FeasibilityAndEquivalence

/-! ### 3. Capacitated bipartite multigraph bridge -/

section GraphBridge
variable {C S K : Type*} {T : ℕ} [Fintype C] [Fintype S] [Fintype K]

/-- Candidate EV--EV trading bipartite multigraph on `C ⊕ S` whose actual edges are
`feasibleUniverse inst`, linking `Sum.inl e.consumer` to `Sum.inr e.provider`. -/
noncomputable def evTradingGraph (inst : TradingInstance C S K T) :
    Graph (C ⊕ S) (Session C S K T) where
  vertexSet := Set.univ
  edgeSet := (feasibleUniverse inst : Set (Session C S K T))
  IsLink e u v := e ∈ feasibleUniverse inst ∧ s(u, v) = s(Sum.inl e.consumer, Sum.inr e.provider)
  isLink_symm _ _ := ⟨fun _ _ ⟨he, h⟩ ↦ ⟨he, by rwa [Sym2.eq_swap]⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    have h := h₁.2.trans h₂.2.symm; rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun he ↦ ⟨Sum.inl e.consumer, Sum.inr e.provider, he, rfl⟩, fun ⟨_, _, he, _⟩ ↦ he⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp, grind =] lemma evTradingGraph_vertexSet (inst : TradingInstance C S K T) :
    V(evTradingGraph inst) = Set.univ := rfl
@[simp, grind =] lemma evTradingGraph_edgeSet (inst : TradingInstance C S K T) :
    E(evTradingGraph inst) = (feasibleUniverse inst : Set (Session C S K T)) := rfl
@[simp, grind =] lemma evTradingGraph_isLink (inst : TradingInstance C S K T)
    (e : Session C S K T) (u v : C ⊕ S) : (evTradingGraph inst).IsLink e u v ↔
      e ∈ feasibleUniverse inst ∧ s(u, v) = s(Sum.inl e.consumer, Sum.inr e.provider) := Iff.rfl
@[simp, grind =] lemma evTradingGraph_inc (inst : TradingInstance C S K T)
    (e : Session C S K T) (u : C ⊕ S) : (evTradingGraph inst).Inc e u ↔
      e ∈ feasibleUniverse inst ∧ (u = Sum.inl e.consumer ∨ u = Sum.inr e.provider) := by
  constructor
  · rintro ⟨v, he, huv⟩
    have hmem : u ∈ s(Sum.inl e.consumer, Sum.inr e.provider) := huv ▸ Sym2.mem_mk_left u v
    exact ⟨he, by simpa [Sym2.mem_iff] using hmem⟩
  · rintro ⟨he, rfl | rfl⟩
    exacts [⟨Sum.inr e.provider, he, rfl⟩, ⟨Sum.inl e.consumer, he, Sym2.eq_swap⟩]

/-- Finite edge-set instance for `evTradingGraph inst`. -/
noncomputable instance instFintypeEdgeSetEvTradingGraph (inst : TradingInstance C S K T) :
    Fintype E(evTradingGraph inst) := by
  classical exact Subtype.fintype (· ∈ (feasibleUniverse inst : Set (Session C S K T)))
/-- Left bipartition side of `evTradingGraph inst` (consumer vertices `Sum.inl '' Set.univ`). -/
noncomputable def evTradingGraphLeft (inst : TradingInstance C S K T) :
    Finset V(evTradingGraph inst) := (Finset.univ : Finset C).map
  ⟨fun i ↦ ⟨Sum.inl i, Set.mem_univ _⟩, fun _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h)⟩
/-- Right bipartition side of `evTradingGraph inst` (provider vertices `Sum.inr '' Set.univ`). -/
noncomputable def evTradingGraphRight (inst : TradingInstance C S K T) :
    Finset V(evTradingGraph inst) := (Finset.univ : Finset S).map
  ⟨fun j ↦ ⟨Sum.inr j, Set.mem_univ _⟩, fun _ _ h ↦ Sum.inr.inj (congrArg Subtype.val h)⟩

@[simp, grind =] lemma mem_evTradingGraphLeft_iff (inst : TradingInstance C S K T)
    (v : V(evTradingGraph inst)) : v ∈ evTradingGraphLeft inst ↔ ∃ i : C, v.1 = Sum.inl i := by
  simp only [evTradingGraphLeft, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, congrArg Subtype.val hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, Subtype.ext hi.symm⟩⟩
@[simp, grind =] lemma mem_evTradingGraphRight_iff (inst : TradingInstance C S K T)
    (v : V(evTradingGraph inst)) : v ∈ evTradingGraphRight inst ↔ ∃ j : S, v.1 = Sum.inr j := by
  simp only [evTradingGraphRight, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, congrArg Subtype.val hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨j, Subtype.ext hj.symm⟩⟩
/-- Image of `evTradingGraphLeft inst` in `C ⊕ S` equals `Sum.inl '' Set.univ`. -/
theorem coe_evTradingGraphLeft (inst : TradingInstance C S K T) :
    Subtype.val '' (evTradingGraphLeft inst : Set V(evTradingGraph inst)) =
      Sum.inl '' Set.univ := by
  ext x; simp only [Set.mem_image, Finset.mem_coe, mem_evTradingGraphLeft_iff, Set.mem_univ,
    true_and]
  exact ⟨fun ⟨_, ⟨i, hi⟩, hv⟩ ↦ ⟨i, hv ▸ hi.symm⟩,
    fun ⟨i, hi⟩ ↦ ⟨⟨Sum.inl i, Set.mem_univ _⟩, ⟨i, rfl⟩, hi⟩⟩
/-- Image of `evTradingGraphRight inst` in `C ⊕ S` equals `Sum.inr '' Set.univ`. -/
theorem coe_evTradingGraphRight (inst : TradingInstance C S K T) :
    Subtype.val '' (evTradingGraphRight inst : Set V(evTradingGraph inst)) =
      Sum.inr '' Set.univ := by
  ext x; simp only [Set.mem_image, Finset.mem_coe, mem_evTradingGraphRight_iff, Set.mem_univ,
    true_and]
  exact ⟨fun ⟨_, ⟨j, hj⟩, hv⟩ ↦ ⟨j, hv ▸ hj.symm⟩,
    fun ⟨j, hj⟩ ↦ ⟨⟨Sum.inr j, Set.mem_univ _⟩, ⟨j, rfl⟩, hj⟩⟩

/-- `(evTradingGraphLeft inst, evTradingGraphRight inst)` forms a covering bipartition of
`evTradingGraph inst`. -/
theorem evTradingGraph_isBipartition (inst : TradingInstance C S K T) :
    (evTradingGraph inst).IsBipartition (evTradingGraphLeft inst) (evTradingGraphRight inst) where
  disjoint := Finset.disjoint_left.mpr fun v hL hR ↦ by
    obtain ⟨i, hi⟩ := (mem_evTradingGraphLeft_iff inst v).mp hL
    obtain ⟨j, hj⟩ := (mem_evTradingGraphRight_iff inst v).mp hR
    exact Sum.inl_ne_inr (hi.symm.trans hj)
  mem_or_mem v := by
    rcases hv : v.1 with i | j
    · exact Or.inl ((mem_evTradingGraphLeft_iff inst v).mpr ⟨i, hv⟩)
    · exact Or.inr ((mem_evTradingGraphRight_iff inst v).mpr ⟨j, hv⟩)
  isLink {e u v} he := by
    rw [evTradingGraph_isLink] at he; have hs := he.2; rw [Sym2.eq_iff] at hs
    rcases hs with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨(mem_evTradingGraphLeft_iff inst u).mpr ⟨e.consumer, hu⟩,
        (mem_evTradingGraphRight_iff inst v).mpr ⟨e.provider, hv⟩⟩
    · exact Or.inr ⟨(mem_evTradingGraphRight_iff inst u).mpr ⟨e.provider, hu⟩,
        (mem_evTradingGraphLeft_iff inst v).mpr ⟨e.consumer, hv⟩⟩
/-- `evTradingGraph inst` is loopless because every edge joins `Sum.inl` to `Sum.inr`. -/
theorem evTradingGraph_loopless (inst : TradingInstance C S K T) :
    (evTradingGraph inst).Loopless := (evTradingGraph_isBipartition inst).loopless
/-- Loopless typeclass instance for `evTradingGraph inst`. -/
instance instLooplessEvTradingGraph (inst : TradingInstance C S K T) :
    (evTradingGraph inst).Loopless := evTradingGraph_loopless inst

private lemma sum_incidentEdges_indicator_bij (inst : TradingInstance C S K T)
    (M T' : Finset (Session C S K T)) (v : V(evTradingGraph inst))
    (hmap : ∀ e ∈ (evTradingGraph inst).incidentEdges {v}, e.1 ∈ M → e.1 ∈ T')
    (hsurj : ∀ s ∈ T', ∃ e ∈ (evTradingGraph inst).incidentEdges {v}, e.1 ∈ M ∧ e.1 = s) :
    ∑ e ∈ (evTradingGraph inst).incidentEdges {v},
        (({e : E(evTradingGraph inst) | e.1 ∈ M}).indicator (1 : E(evTradingGraph inst) → ℕ) e) =
      T'.card := by
  classical
  have h1 : ∑ e ∈ (evTradingGraph inst).incidentEdges {v},
        (({e : E(evTradingGraph inst) | e.1 ∈ M}).indicator (1 : E(evTradingGraph inst) → ℕ) e) =
      ∑ e ∈ (evTradingGraph inst).incidentEdges {v}, if e.1 ∈ M then (1 : ℕ) else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ Set.indicator_apply _ _ _
  rw [h1, Finset.sum_boole, Nat.cast_id]
  refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun s hs ↦ ?_)
  · exact hmap e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
  · obtain ⟨e, he, heM, rfl⟩ := hsurj s hs; exact ⟨e, Finset.mem_filter.mpr ⟨he, heM⟩, rfl⟩

/-- Exact characterization of `IsSessionSetFeasible` via `TauCeti`'s `Graph.IsCapacitatedMatching`:
for `M ⊆ feasibleUniverse inst`, `M` is feasible iff its edge indicator on `evTradingGraph inst`
is an `IsCapacitatedMatching 1` and satisfies the per-`(k, t)` capacity bounds. -/
theorem isSessionSetFeasible_iff_isCapacitatedMatching
    [DecidableEq C] [DecidableEq S] [DecidableEq K]
    (inst : TradingInstance C S K T) {M : Finset (Session C S K T)}
    (hsub : M ⊆ feasibleUniverse inst) : IsSessionSetFeasible inst M ↔
      (evTradingGraph inst).IsCapacitatedMatching 1
          (({e : E(evTradingGraph inst) | e.1 ∈ M}).indicator 1) ∧
        ∀ k : K, ∀ t : Fin T, (M.filter fun s ↦ s.wcp = k ∧ s.slot = t).card ≤ inst.cap k t := by
  have hL (v : V(evTradingGraph inst)) {i : C} (hv : v.1 = Sum.inl i) :
      ∑ e ∈ (evTradingGraph inst).incidentEdges {v}, (({e : E(evTradingGraph inst) |
        e.1 ∈ M}).indicator (1 : E(evTradingGraph inst) → ℕ) e) =
        (M.filter (·.consumer = i)).card := by
    refine sum_incidentEdges_indicator_bij inst M (M.filter (·.consumer = i)) v
      (fun e he heM ↦ ?_) (fun s hs ↦ ?_)
    · simp only [Graph.mem_incidentEdges, Finset.mem_singleton, exists_eq_left, evTradingGraph_inc,
        hv, Sum.inl.injEq, Sum.inl_ne_inr, or_false] at he
      exact Finset.mem_filter.mpr ⟨heM, he.2.symm⟩
    · obtain ⟨hsM, hsi⟩ := Finset.mem_filter.mp hs; refine ⟨⟨s, hsub hsM⟩, ?_, hsM, rfl⟩
      simp only [Graph.mem_incidentEdges, Finset.mem_singleton, exists_eq_left, evTradingGraph_inc,
        hv, Sum.inl.injEq, Sum.inl_ne_inr, or_false]; exact ⟨hsub hsM, hsi.symm⟩
  have hR (v : V(evTradingGraph inst)) {j : S} (hv : v.1 = Sum.inr j) :
      ∑ e ∈ (evTradingGraph inst).incidentEdges {v}, (({e : E(evTradingGraph inst) |
        e.1 ∈ M}).indicator (1 : E(evTradingGraph inst) → ℕ) e) =
        (M.filter (·.provider = j)).card := by
    refine sum_incidentEdges_indicator_bij inst M (M.filter (·.provider = j)) v
      (fun e he heM ↦ ?_) (fun s hs ↦ ?_)
    · simp only [Graph.mem_incidentEdges, Finset.mem_singleton, exists_eq_left, evTradingGraph_inc,
        hv, Sum.inr_ne_inl, Sum.inr.injEq, false_or] at he
      exact Finset.mem_filter.mpr ⟨heM, he.2.symm⟩
    · obtain ⟨hsM, hsj⟩ := Finset.mem_filter.mp hs; refine ⟨⟨s, hsub hsM⟩, ?_, hsM, rfl⟩
      simp only [Graph.mem_incidentEdges, Finset.mem_singleton, exists_eq_left, evTradingGraph_inc,
        hv, Sum.inr_ne_inl, Sum.inr.injEq, false_or]; exact ⟨hsub hsM, hsj.symm⟩
  rw [Graph.isCapacitatedMatching_def]
  constructor
  · intro h; refine ⟨fun v ↦ ?_, h.wcp_slot_card_le_cap⟩
    rcases hv : v.1 with i | j
    · rw [hL v hv]; exact h.consumer_card_le_one i
    · rw [hR v hv]; exact h.provider_card_le_one j
  · rintro ⟨hcap, hwcp⟩; refine ⟨hsub, fun i ↦ ?_, fun j ↦ ?_, hwcp⟩
    · have hv := hcap ⟨Sum.inl i, Set.mem_univ _⟩; rwa [hL _ rfl] at hv
    · have hv := hcap ⟨Sum.inr j, Set.mem_univ _⟩; rwa [hR _ rfl] at hv

/-- Equivalent characterization in terms of ordinary multigraph matchings (`Graph.IsMatching`). -/
theorem isSessionSetFeasible_iff_isMatching [DecidableEq C] [DecidableEq S] [DecidableEq K]
    (inst : TradingInstance C S K T) {M : Finset (Session C S K T)}
    (hsub : M ⊆ feasibleUniverse inst) : IsSessionSetFeasible inst M ↔
      (evTradingGraph inst).IsMatching {e : E(evTradingGraph inst) | e.1 ∈ M} ∧
        ∀ k : K, ∀ t : Fin T, (M.filter fun s ↦ s.wcp = k ∧ s.slot = t).card ≤ inst.cap k t := by
  rw [isSessionSetFeasible_iff_isCapacitatedMatching inst hsub,
    Graph.isMatching_iff_isCapacitatedMatching_indicator]
end GraphBridge

/-! ### 4. Multi-objective functions, structural bounds, and Section 5.7 identities -/

section ObjectivesAndBounds
variable {C S K : Type*} {T : ℕ}

section ObjectiveDefs
variable [Fintype C] [Fintype S] [Fintype K]

/-- Matching coverage objective `f₁`: total number of selected trading sessions. -/
def matchCountObj (X : Session C S K T → ℝ) : ℝ :=
  ∑ t : Fin T, ∑ k : K, ∑ i : C, ∑ j : S, X ⟨i, j, k, t⟩
/-- Transferred energy objective `f₂`: total transferable energy across selected sessions. -/
noncomputable def transferredEnergyObj (inst : TradingInstance C S K T)
    (X : Session C S K T → ℝ) : ℝ :=
  ∑ t : Fin T, ∑ k : K, ∑ i : C, ∑ j : S, inst.maxTransfer i j k * X ⟨i, j, k, t⟩
/-- Mobility cost objective `f₃`: total weighted normalized mobility cost. -/
noncomputable def mobilityCostObj (inst : TradingInstance C S K T)
    (X : Session C S K T → ℝ) : ℝ :=
  ∑ t : Fin T, ∑ k : K, ∑ i : C, ∑ j : S, inst.sessionMobilityCost i j k * X ⟨i, j, k, t⟩
/-- Charging-node suitability objective `f₄`: total prediction-derived suitability score. -/
noncomputable def suitabilityObj (inst : TradingInstance C S K T)
    (X : Session C S K T → ℝ) : ℝ :=
  ∑ t : Fin T, ∑ k : K, ∑ i : C, ∑ j : S, inst.pairSuit i j k * X ⟨i, j, k, t⟩
/-- Aggregate matching coverage: `matchCountObj X / Fintype.card C`. -/
noncomputable def matchingCoverage (X : Session C S K T → ℝ) : ℝ :=
  matchCountObj X / (Fintype.card C : ℝ)

lemma matchCountObj_def (X : Session C S K T → ℝ) :
    matchCountObj X = ∑ t : Fin T, ∑ k : K, ∑ i : C, ∑ j : S, X ⟨i, j, k, t⟩ := rfl
lemma transferredEnergyObj_def (inst : TradingInstance C S K T) (X : Session C S K T → ℝ) :
    transferredEnergyObj inst X =
      ∑ t : Fin T, ∑ k : K, ∑ i : C, ∑ j : S, inst.maxTransfer i j k * X ⟨i, j, k, t⟩ := rfl
lemma mobilityCostObj_def (inst : TradingInstance C S K T) (X : Session C S K T → ℝ) :
    mobilityCostObj inst X = ∑ t : Fin T, ∑ k : K, ∑ i : C, ∑ j : S,
      inst.sessionMobilityCost i j k * X ⟨i, j, k, t⟩ := rfl
lemma suitabilityObj_def (inst : TradingInstance C S K T) (X : Session C S K T → ℝ) :
    suitabilityObj inst X =
      ∑ t : Fin T, ∑ k : K, ∑ i : C, ∑ j : S, inst.pairSuit i j k * X ⟨i, j, k, t⟩ := rfl
lemma matchingCoverage_def (X : Session C S K T → ℝ) :
    matchingCoverage X = matchCountObj X / (Fintype.card C : ℝ) := rfl
end ObjectiveDefs

/-- Set-level match count counterpart `∑ s ∈ M, 1 = (M.card : ℝ)`. -/
def sessionSetMatchCount (M : Finset (Session C S K T)) : ℝ := ∑ _s ∈ M, (1 : ℝ)
/-- Set-level transferred energy `∑ s ∈ M, inst.maxTransfer s.consumer s.provider s.wcp`. -/
noncomputable def sessionSetTransferredEnergy (inst : TradingInstance C S K T)
    (M : Finset (Session C S K T)) : ℝ := ∑ s ∈ M, inst.maxTransfer s.consumer s.provider s.wcp
/-- Set-level mobility cost `∑ s ∈ M, inst.sessionMobilityCost s.consumer s.provider s.wcp`. -/
noncomputable def sessionSetMobilityCost (inst : TradingInstance C S K T)
    (M : Finset (Session C S K T)) : ℝ :=
  ∑ s ∈ M, inst.sessionMobilityCost s.consumer s.provider s.wcp
/-- Set-level suitability `∑ s ∈ M, inst.pairSuit s.consumer s.provider s.wcp`. -/
noncomputable def sessionSetSuitability (inst : TradingInstance C S K T)
    (M : Finset (Session C S K T)) : ℝ := ∑ s ∈ M, inst.pairSuit s.consumer s.provider s.wcp
/-- Set-level aggregate matching coverage `sessionSetMatchCount M / Fintype.card C`. -/
noncomputable def sessionSetMatchingCoverage [Fintype C] (M : Finset (Session C S K T)) : ℝ :=
  sessionSetMatchCount M / (Fintype.card C : ℝ)

lemma sessionSetMatchCount_def (M : Finset (Session C S K T)) :
    sessionSetMatchCount M = ∑ _s ∈ M, (1 : ℝ) := rfl
@[simp, grind =] lemma sessionSetMatchCount_eq_card (M : Finset (Session C S K T)) :
    sessionSetMatchCount M = (M.card : ℝ) := by
  rw [sessionSetMatchCount_def, Finset.sum_const, nsmul_eq_mul, mul_one]
lemma sessionSetTransferredEnergy_def (inst : TradingInstance C S K T)
    (M : Finset (Session C S K T)) : sessionSetTransferredEnergy inst M =
      ∑ s ∈ M, inst.maxTransfer s.consumer s.provider s.wcp := rfl
lemma sessionSetMobilityCost_def (inst : TradingInstance C S K T)
    (M : Finset (Session C S K T)) : sessionSetMobilityCost inst M =
      ∑ s ∈ M, inst.sessionMobilityCost s.consumer s.provider s.wcp := rfl
lemma sessionSetSuitability_def (inst : TradingInstance C S K T) (M : Finset (Session C S K T)) :
    sessionSetSuitability inst M = ∑ s ∈ M, inst.pairSuit s.consumer s.provider s.wcp := rfl
lemma sessionSetMatchingCoverage_def [Fintype C] (M : Finset (Session C S K T)) :
    sessionSetMatchingCoverage M = sessionSetMatchCount M / (Fintype.card C : ℝ) := rfl

section ObjectiveBridges
variable [Fintype C] [Fintype S] [Fintype K]

private lemma sum_nested_mul_sessionIndicator (w : Session C S K T → ℝ)
    (M : Finset (Session C S K T)) : ∑ t : Fin T, ∑ k : K, ∑ i : C, ∑ j : S,
      w ⟨i, j, k, t⟩ * sessionIndicator M ⟨i, j, k, t⟩ = ∑ s ∈ M, w s := by
  rw [← sum_session_eq_nested_aux (fun s ↦ w s * sessionIndicator M s),
    ← Finset.sum_subset (Finset.subset_univ M) fun s _ hs ↦ by
      rw [sessionIndicator_of_notMem hs, mul_zero]]
  exact Finset.sum_congr rfl fun s hs ↦ by rw [sessionIndicator_of_mem hs, mul_one]

private lemma sum_nested_mul_of_isBinary (w : Session C S K T → ℝ) {X : Session C S K T → ℝ}
    (hbin : ∀ s, Optimization.IsBinary (X s)) : ∑ t : Fin T, ∑ k : K, ∑ i : C, ∑ j : S,
      w ⟨i, j, k, t⟩ * X ⟨i, j, k, t⟩ = ∑ s ∈ activeSessions X, w s := by
  have h := sum_nested_mul_sessionIndicator w (activeSessions X)
  rwa [sessionIndicator_activeSessions hbin] at h

@[simp, grind =] theorem matchCountObj_sessionIndicator (M : Finset (Session C S K T)) :
    matchCountObj (sessionIndicator M) = sessionSetMatchCount M := by
  rw [matchCountObj_def, sessionSetMatchCount_def]
  simpa only [one_mul] using sum_nested_mul_sessionIndicator (fun _ ↦ 1) M
@[simp, grind =] theorem transferredEnergyObj_sessionIndicator (inst : TradingInstance C S K T)
    (M : Finset (Session C S K T)) :
    transferredEnergyObj inst (sessionIndicator M) = sessionSetTransferredEnergy inst M := by
  rw [transferredEnergyObj_def, sessionSetTransferredEnergy_def]
  exact sum_nested_mul_sessionIndicator (fun s ↦ inst.maxTransfer s.consumer s.provider s.wcp) M
@[simp, grind =] theorem mobilityCostObj_sessionIndicator (inst : TradingInstance C S K T)
    (M : Finset (Session C S K T)) :
    mobilityCostObj inst (sessionIndicator M) = sessionSetMobilityCost inst M := by
  rw [mobilityCostObj_def, sessionSetMobilityCost_def]
  exact sum_nested_mul_sessionIndicator
    (fun s ↦ inst.sessionMobilityCost s.consumer s.provider s.wcp) M
@[simp, grind =] theorem suitabilityObj_sessionIndicator (inst : TradingInstance C S K T)
    (M : Finset (Session C S K T)) :
    suitabilityObj inst (sessionIndicator M) = sessionSetSuitability inst M := by
  rw [suitabilityObj_def, sessionSetSuitability_def]
  exact sum_nested_mul_sessionIndicator (fun s ↦ inst.pairSuit s.consumer s.provider s.wcp) M
@[simp, grind =] theorem matchingCoverage_sessionIndicator (M : Finset (Session C S K T)) :
    matchingCoverage (sessionIndicator M) = sessionSetMatchingCoverage M := by
  rw [matchingCoverage_def, sessionSetMatchingCoverage_def, matchCountObj_sessionIndicator]
end ObjectiveBridges

section Bounds
/-- If every selected session's energy cap is at most `B`, transferred energy is `≤ B * M.card`. -/
theorem sessionSetTransferredEnergy_le_mul_card {inst : TradingInstance C S K T}
    {M : Finset (Session C S K T)} {B : ℝ}
    (hB : ∀ s ∈ M, inst.maxTransfer s.consumer s.provider s.wcp ≤ B) :
    sessionSetTransferredEnergy inst M ≤ B * (M.card : ℝ) := by
  rw [sessionSetTransferredEnergy_def]
  exact (Finset.sum_le_sum hB).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
/-- For every nonempty session set `M`, `sessionSetSuitability inst M < M.card`. -/
theorem sessionSetSuitability_lt_card (inst : TradingInstance C S K T)
    {M : Finset (Session C S K T)} (hM : M.Nonempty) :
    sessionSetSuitability inst M < (M.card : ℝ) := by
  rw [sessionSetSuitability_def]
  simpa using Finset.sum_lt_sum_of_nonempty hM fun s _ ↦
    inst.pairSuit_lt_one s.consumer s.provider s.wcp

section SetFintype
variable [Fintype C] [Fintype S] [Fintype K] [DecidableEq C] [DecidableEq S] [DecidableEq K]

/-- Every feasible session set matches at most `Fintype.card C` sessions. -/
theorem card_le_card_consumer {inst : TradingInstance C S K T} {M : Finset (Session C S K T)}
    (hM : IsSessionSetFeasible inst M) : M.card ≤ Fintype.card C := by
  rw [← Finset.card_univ (α := C)]
  exact Finset.card_le_card_of_injOn Session.consumer (fun _ _ ↦ Finset.mem_univ _)
    (fun _ hs₁ _ hs₂ heq ↦ hM.eq_of_consumer_eq hs₁ hs₂ heq)
/-- Every feasible session set matches at most `Fintype.card S` sessions. -/
theorem card_le_card_provider {inst : TradingInstance C S K T} {M : Finset (Session C S K T)}
    (hM : IsSessionSetFeasible inst M) : M.card ≤ Fintype.card S := by
  rw [← Finset.card_univ (α := S)]
  exact Finset.card_le_card_of_injOn Session.provider (fun _ _ ↦ Finset.mem_univ _)
    (fun _ hs₁ _ hs₂ heq ↦ hM.eq_of_provider_eq hs₁ hs₂ heq)
/-- Every feasible session set has cardinality at most the total WCP-slot capacity. -/
theorem card_le_sum_cap {inst : TradingInstance C S K T} {M : Finset (Session C S K T)}
    (hM : IsSessionSetFeasible inst M) : M.card ≤ ∑ k : K, ∑ t : Fin T, inst.cap k t := by
  classical
  have hpart : M.card = ∑ p : K × Fin T, (M.filter fun s ↦ (s.wcp, s.slot) = p).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun s : Session C S K T ↦ (s.wcp, s.slot))
      (t := (Finset.univ : Finset (K × Fin T))) fun _ _ ↦ Finset.mem_univ _
  rw [hpart, Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun t _ ↦ by
    simpa only [Prod.mk.injEq] using hM.wcp_slot_card_le_cap k t
/-- Set-level mobility cost upper bound induced by C4 (`distC ≤ distMaxC`, `distS ≤ distMaxS`)
and C5 (`|arrC - arrS| ≤ min waitC waitS`). -/
theorem sessionSetMobilityCost_le {inst : TradingInstance C S K T}
    {M : Finset (Session C S K T)} (hM : IsSessionSetFeasible inst M) (hDN : 0 < inst.distNorm)
    (hWN : 0 < inst.waitNorm) (hWD : 0 ≤ inst.weightDist) (hWW : 0 ≤ inst.weightWait) :
    sessionSetMobilityCost inst M ≤
      ∑ s ∈ M, (inst.weightDist * ((inst.distMaxC + inst.distMaxS) / inst.distNorm) +
        inst.weightWait *
          (min (inst.waitC s.consumer) (inst.waitS s.provider) / inst.waitNorm)) := by
  rw [sessionSetMobilityCost_def]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  obtain ⟨hdc, hds, hw, -, -⟩ :=
    (mem_feasibleUniverse_iff_bounds inst s).mp (hM.subset_feasibleUniverse hs)
  exact inst.sessionMobilityCost_le hDN hWN hWD hWW hdc hds hw
end SetFintype

section MilpBounds
variable [Fintype C] [Fintype S] [Fintype K]

private lemma matchCountObj_eq_card_of_isBinary {X : Session C S K T → ℝ}
    (hbin : ∀ s, Optimization.IsBinary (X s)) :
    matchCountObj X = ((activeSessions X).card : ℝ) := by
  rw [matchCountObj_def]
  have h := sum_nested_mul_of_isBinary (fun _ : Session C S K T ↦ (1 : ℝ)) hbin
  simpa only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] using h

/-- MILP match-count upper bound by number of consumers. -/
theorem matchCountObj_le_card_consumer {inst : TradingInstance C S K T}
    {X : Session C S K T → ℝ} (hX : IsMilpFeasible inst X) :
    matchCountObj X ≤ (Fintype.card C : ℝ) := by
  classical
  rw [matchCountObj_eq_card_of_isBinary hX.binary]
  exact_mod_cast card_le_card_consumer (isSessionSetFeasible_activeSessions hX)
/-- MILP match-count upper bound by number of providers. -/
theorem matchCountObj_le_card_provider {inst : TradingInstance C S K T}
    {X : Session C S K T → ℝ} (hX : IsMilpFeasible inst X) :
    matchCountObj X ≤ (Fintype.card S : ℝ) := by
  classical
  rw [matchCountObj_eq_card_of_isBinary hX.binary]
  exact_mod_cast card_le_card_provider (isSessionSetFeasible_activeSessions hX)
/-- MILP match-count upper bound by total WCP-slot capacity. -/
theorem matchCountObj_le_sum_cap {inst : TradingInstance C S K T}
    {X : Session C S K T → ℝ} (hX : IsMilpFeasible inst X) :
    matchCountObj X ≤ ∑ k : K, ∑ t : Fin T, (inst.cap k t : ℝ) := by
  classical
  rw [matchCountObj_eq_card_of_isBinary hX.binary]
  exact_mod_cast card_le_sum_cap (isSessionSetFeasible_activeSessions hX)
/-- MILP matching coverage is nonnegative when `X` is MILP-feasible. -/
theorem matchingCoverage_nonneg {inst : TradingInstance C S K T}
    {X : Session C S K T → ℝ} (hX : IsMilpFeasible inst X) : 0 ≤ matchingCoverage X := by
  rw [matchingCoverage_def, matchCountObj_eq_card_of_isBinary hX.binary]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
/-- Under `Nonempty C`, MILP matching coverage is at most `1`. -/
theorem matchingCoverage_le_one [Nonempty C] {inst : TradingInstance C S K T}
    {X : Session C S K T → ℝ} (hX : IsMilpFeasible inst X) : matchingCoverage X ≤ 1 := by
  rw [matchingCoverage_def]
  exact (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr (matchCountObj_le_card_consumer hX)
/-- MILP transferred energy is nonnegative under nonnegative inputs. -/
theorem transferredEnergyObj_nonneg {inst : TradingInstance C S K T}
    {X : Session C S K T → ℝ} (hX : IsMilpFeasible inst X)
    (hc : ∀ i, 0 ≤ inst.demandC i) (hs : ∀ j, 0 ≤ inst.supplyS j)
    (hp : ∀ k, 0 ≤ inst.chargeSpeed k) (hΔ : 0 ≤ inst.slotDur) :
    0 ≤ transferredEnergyObj inst X := by
  rw [transferredEnergyObj_def,
    sum_nested_mul_of_isBinary (fun s ↦ inst.maxTransfer s.consumer s.provider s.wcp) hX.binary]
  exact Finset.sum_nonneg fun _ _ ↦ inst.maxTransfer_nonneg (hc _) (hs _) (hp _) hΔ
/-- If every pair's transferable energy cap is at most `B`, then `f₂ ≤ B * f₁`. -/
theorem transferredEnergyObj_le_mul_matchCountObj {inst : TradingInstance C S K T}
    {X : Session C S K T → ℝ} (hX : IsMilpFeasible inst X) {B : ℝ}
    (hB : ∀ i j k, inst.maxTransfer i j k ≤ B) :
    transferredEnergyObj inst X ≤ B * matchCountObj X := by
  rw [transferredEnergyObj_def,
    sum_nested_mul_of_isBinary (fun s ↦ inst.maxTransfer s.consumer s.provider s.wcp) hX.binary,
    matchCountObj_eq_card_of_isBinary hX.binary, ← sessionSetTransferredEnergy_def]
  exact sessionSetTransferredEnergy_le_mul_card fun _ _ ↦ hB _ _ _
/-- MILP mobility cost `f₃` is nonnegative under nonnegative distances, positive normalizers, and
nonnegative weights. -/
theorem mobilityCostObj_nonneg {inst : TradingInstance C S K T}
    {X : Session C S K T → ℝ} (hX : IsMilpFeasible inst X)
    (hc : ∀ i k, 0 ≤ inst.distC i k) (hs : ∀ j k, 0 ≤ inst.distS j k)
    (hDN : 0 < inst.distNorm) (hWN : 0 < inst.waitNorm)
    (hWD : 0 ≤ inst.weightDist) (hWW : 0 ≤ inst.weightWait) : 0 ≤ mobilityCostObj inst X := by
  rw [mobilityCostObj_def, sum_nested_mul_of_isBinary
    (fun s ↦ inst.sessionMobilityCost s.consumer s.provider s.wcp) hX.binary]
  exact Finset.sum_nonneg fun _ _ ↦
    inst.sessionMobilityCost_nonneg (hc _ _) (hs _ _) hDN hWN hWD hWW
/-- Uniform C4+C5 upper bound on `mobilityCostObj` when waiting tolerances are bounded by
`Wmax`. -/
theorem mobilityCostObj_le_mul_matchCountObj {inst : TradingInstance C S K T}
    {X : Session C S K T → ℝ} (hX : IsMilpFeasible inst X)
    (hDN : 0 < inst.distNorm) (hWN : 0 < inst.waitNorm)
    (hWD : 0 ≤ inst.weightDist) (hWW : 0 ≤ inst.weightWait) {Wmax : ℝ}
    (hW : ∀ i j, min (inst.waitC i) (inst.waitS j) ≤ Wmax) :
    mobilityCostObj inst X ≤
      (inst.weightDist * ((inst.distMaxC + inst.distMaxS) / inst.distNorm) +
        inst.weightWait * (Wmax / inst.waitNorm)) * matchCountObj X := by
  classical
  rw [mobilityCostObj_def, sum_nested_mul_of_isBinary
    (fun s ↦ inst.sessionMobilityCost s.consumer s.provider s.wcp) hX.binary,
    matchCountObj_eq_card_of_isBinary hX.binary, ← sessionSetMobilityCost_def]
  refine (sessionSetMobilityCost_le (isSessionSetFeasible_activeSessions hX)
    hDN hWN hWD hWW).trans ?_
  calc ∑ s ∈ activeSessions X,
        (inst.weightDist * ((inst.distMaxC + inst.distMaxS) / inst.distNorm) +
          inst.weightWait * (min (inst.waitC s.consumer) (inst.waitS s.provider) / inst.waitNorm))
      ≤ ∑ _s ∈ activeSessions X, (inst.weightDist * ((inst.distMaxC + inst.distMaxS) /
          inst.distNorm) + inst.weightWait * (Wmax / inst.waitNorm)) :=
        Finset.sum_le_sum fun _ _ ↦ add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hW _ _) hWN.le) hWW)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
/-- MILP suitability objective `f₄` is nonnegative for any MILP-feasible `X`. -/
theorem suitabilityObj_nonneg {inst : TradingInstance C S K T}
    {X : Session C S K T → ℝ} (hX : IsMilpFeasible inst X) : 0 ≤ suitabilityObj inst X := by
  rw [suitabilityObj_def,
    sum_nested_mul_of_isBinary (fun s ↦ inst.pairSuit s.consumer s.provider s.wcp) hX.binary]
  exact Finset.sum_nonneg fun _ _ ↦ (inst.pairSuit_pos _ _ _).le
/-- Whenever `0 < matchCountObj X` on an MILP-feasible `X`, `suitabilityObj inst X < f₁`. -/
theorem suitabilityObj_lt_matchCountObj {inst : TradingInstance C S K T}
    {X : Session C S K T → ℝ} (hX : IsMilpFeasible inst X) (hpos : 0 < matchCountObj X) :
    suitabilityObj inst X < matchCountObj X := by
  rw [suitabilityObj_def,
    sum_nested_mul_of_isBinary (fun s ↦ inst.pairSuit s.consumer s.provider s.wcp) hX.binary,
    matchCountObj_eq_card_of_isBinary hX.binary, ← sessionSetSuitability_def]
  have hne : (activeSessions X).Nonempty := by
    rw [matchCountObj_eq_card_of_isBinary hX.binary] at hpos
    exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  exact sessionSetSuitability_lt_card inst hne
end MilpBounds
end Bounds

section SlotWiseSection57

/-- Slot-feasible consumer EV decision events in slot `t`. -/
noncomputable def slotFeasibleConsumers [Fintype C] [Fintype S] [Fintype K] [DecidableEq C]
    (inst : TradingInstance C S K T) (t : Fin T) : Finset C :=
  ((feasibleUniverse inst).filter (·.slot = t)).image Session.consumer
/-- Slot-matched consumer EV decision events in slot `t` for a selected session set `M`. -/
def slotMatchedConsumers [DecidableEq C] (M : Finset (Session C S K T)) (t : Fin T) : Finset C :=
  (M.filter (·.slot = t)).image Session.consumer
/-- Slot-feasible provider EV decision events in slot `t`. -/
noncomputable def slotFeasibleProviders [Fintype C] [Fintype S] [Fintype K] [DecidableEq S]
    (inst : TradingInstance C S K T) (t : Fin T) : Finset S :=
  ((feasibleUniverse inst).filter (·.slot = t)).image Session.provider
/-- Slot-matched provider EV decision events in slot `t` for a selected session set `M`. -/
def slotMatchedProviders [DecidableEq S] (M : Finset (Session C S K T)) (t : Fin T) : Finset S :=
  (M.filter (·.slot = t)).image Session.provider

@[simp, grind =] lemma mem_slotFeasibleConsumers_iff [Fintype C] [Fintype S] [Fintype K]
    [DecidableEq C] (inst : TradingInstance C S K T) (t : Fin T) (i : C) :
    i ∈ slotFeasibleConsumers inst t ↔ ∃ s ∈ feasibleUniverse inst, s.slot = t ∧ s.consumer = i :=
  by simp only [slotFeasibleConsumers, Finset.mem_image, Finset.mem_filter]
     exact ⟨fun ⟨s, ⟨hs, ht⟩, hc⟩ ↦ ⟨s, hs, ht, hc⟩, fun ⟨s, hs, ht, hc⟩ ↦ ⟨s, ⟨hs, ht⟩, hc⟩⟩
@[simp, grind =] lemma mem_slotMatchedConsumers_iff [DecidableEq C]
    (M : Finset (Session C S K T)) (t : Fin T) (i : C) :
    i ∈ slotMatchedConsumers M t ↔ ∃ s ∈ M, s.slot = t ∧ s.consumer = i := by
  simp only [slotMatchedConsumers, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨s, ⟨hs, ht⟩, hc⟩ ↦ ⟨s, hs, ht, hc⟩, fun ⟨s, hs, ht, hc⟩ ↦ ⟨s, ⟨hs, ht⟩, hc⟩⟩
@[simp, grind =] lemma mem_slotFeasibleProviders_iff [Fintype C] [Fintype S] [Fintype K]
    [DecidableEq S] (inst : TradingInstance C S K T) (t : Fin T) (j : S) :
    j ∈ slotFeasibleProviders inst t ↔ ∃ s ∈ feasibleUniverse inst, s.slot = t ∧ s.provider = j :=
  by simp only [slotFeasibleProviders, Finset.mem_image, Finset.mem_filter]
     exact ⟨fun ⟨s, ⟨hs, ht⟩, hp⟩ ↦ ⟨s, hs, ht, hp⟩, fun ⟨s, hs, ht, hp⟩ ↦ ⟨s, ⟨hs, ht⟩, hp⟩⟩
@[simp, grind =] lemma mem_slotMatchedProviders_iff [DecidableEq S]
    (M : Finset (Session C S K T)) (t : Fin T) (j : S) :
    j ∈ slotMatchedProviders M t ↔ ∃ s ∈ M, s.slot = t ∧ s.provider = j := by
  simp only [slotMatchedProviders, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨s, ⟨hs, ht⟩, hp⟩ ↦ ⟨s, hs, ht, hp⟩, fun ⟨s, hs, ht, hp⟩ ↦ ⟨s, ⟨hs, ht⟩, hp⟩⟩

section SlotWiseIdentities
variable [Fintype C] [Fintype S] [Fintype K] [DecidableEq C] [DecidableEq S] [DecidableEq K]

private lemma card_slotMatchedConsumers_eq_card_filter {inst : TradingInstance C S K T}
    {M : Finset (Session C S K T)} (hM : IsSessionSetFeasible inst M) (t : Fin T) :
    (slotMatchedConsumers M t).card = (M.filter (·.slot = t)).card :=
  Finset.card_image_of_injOn fun _ hs₁ _ hs₂ heq ↦
    hM.eq_of_consumer_eq (Finset.mem_filter.mp hs₁).1 (Finset.mem_filter.mp hs₂).1 heq
private lemma card_slotMatchedProviders_eq_card_filter {inst : TradingInstance C S K T}
    {M : Finset (Session C S K T)} (hM : IsSessionSetFeasible inst M) (t : Fin T) :
    (slotMatchedProviders M t).card = (M.filter (·.slot = t)).card :=
  Finset.card_image_of_injOn fun _ hs₁ _ hs₂ heq ↦
    hM.eq_of_provider_eq (Finset.mem_filter.mp hs₁).1 (Finset.mem_filter.mp hs₂).1 heq

/-- In every slot `t`, the number of matched consumers equals the number of matched providers. -/
theorem card_slotMatchedConsumers_eq_slotMatchedProviders {inst : TradingInstance C S K T}
    {M : Finset (Session C S K T)} (hM : IsSessionSetFeasible inst M) (t : Fin T) :
    (slotMatchedConsumers M t).card = (slotMatchedProviders M t).card := by
  rw [card_slotMatchedConsumers_eq_card_filter hM t, card_slotMatchedProviders_eq_card_filter hM t]
/-- Summing slot-wise matched consumer counts across all slots recovers `M.card`. -/
theorem sum_slotMatchedConsumers_eq_card {inst : TradingInstance C S K T}
    {M : Finset (Session C S K T)} (hM : IsSessionSetFeasible inst M) :
    ∑ t : Fin T, (slotMatchedConsumers M t).card = M.card := by
  simp_rw [card_slotMatchedConsumers_eq_card_filter hM]
  exact (Finset.card_eq_sum_card_fiberwise (f := Session.slot)
    (t := (Finset.univ : Finset (Fin T))) fun _ _ ↦ Finset.mem_univ _).symm
/-- Matched consumers in slot `t` are bounded above by slot-feasible consumers in slot `t`. -/
theorem card_slotMatchedConsumers_le_feasible {inst : TradingInstance C S K T}
    {M : Finset (Session C S K T)} (hM : IsSessionSetFeasible inst M) (t : Fin T) :
    (slotMatchedConsumers M t).card ≤ (slotFeasibleConsumers inst t).card :=
  Finset.card_le_card (Finset.image_subset_image
    (Finset.filter_subset_filter _ hM.subset_feasibleUniverse))
/-- Matched providers in slot `t` are bounded above by slot-feasible providers. -/
theorem card_slotMatchedProviders_le_feasible {inst : TradingInstance C S K T}
    {M : Finset (Session C S K T)} (hM : IsSessionSetFeasible inst M) (t : Fin T) :
    (slotMatchedProviders M t).card ≤ (slotFeasibleProviders inst t).card :=
  Finset.card_le_card (Finset.image_subset_image
    (Finset.filter_subset_filter _ hM.subset_feasibleUniverse))
/-- Matched consumer sets across distinct slots are pairwise disjoint. -/
theorem disjoint_slotMatchedConsumers {inst : TradingInstance C S K T}
    {M : Finset (Session C S K T)} (hM : IsSessionSetFeasible inst M)
    {t₁ t₂ : Fin T} (hne : t₁ ≠ t₂) :
    Disjoint (slotMatchedConsumers M t₁) (slotMatchedConsumers M t₂) := by
  refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
  obtain ⟨s₁, hs₁, ht₁, hci₁⟩ := (mem_slotMatchedConsumers_iff M t₁ i).mp hi₁
  obtain ⟨s₂, hs₂, ht₂, hci₂⟩ := (mem_slotMatchedConsumers_iff M t₂ i).mp hi₂
  exact hne (ht₁.symm.trans (hM.eq_of_consumer_eq hs₁ hs₂ (hci₁.trans hci₂.symm) ▸ ht₂))
end SlotWiseIdentities
end SlotWiseSection57
end ObjectivesAndBounds

/-! ### 5. Non-vacuity concrete instance -/

section Witness

/-- Concrete `Fin 2 × Fin 2 × Fin 2` two-slot EVTradeMatch instance with nontrivial detour radii,
asynchronous arrivals in slots `0` and `1`, capacity `1`, and sigmoid score `Real.log 3`. -/
noncomputable def exampleTradingInstance : TradingInstance (Fin 2) (Fin 2) (Fin 2) 2 where
  distC i k := if i = k then 4 else 12
  distS j k := if j = k then 5 else 12
  arrC _ k := if k = 0 then 1 / 4 else 5 / 4
  arrS _ k := if k = 0 then 1 / 2 else 3 / 2
  waitC _ := 1 / 2
  waitS _ := 1 / 2
  demandC _ := 30
  supplyS _ := 40
  chargeSpeed k := if k = 0 then 20 else 25
  cap _ _ := 1
  slotDur := 1
  distMaxC := 10
  distMaxS := 10
  rawScoreC i k := if i = 0 ∧ k = 0 then Real.log 3 else 0
  rawScoreS _ _ := 0
  distNorm := 20
  waitNorm := 1
  weightDist := 1 / 2
  weightWait := 1 / 2

/-- Concrete nonempty feasible matching `{⟨0, 0, 0, 0⟩, ⟨1, 1, 1, 1⟩}` on
`exampleTradingInstance`. -/
def exampleMatching : Finset (Session (Fin 2) (Fin 2) (Fin 2) 2) := {⟨0, 0, 0, 0⟩, ⟨1, 1, 1, 1⟩}

private lemma exampleMatching_subset_feasibleUniverse :
    exampleMatching ⊆ feasibleUniverse exampleTradingInstance := by
  intro s hs; simp only [exampleMatching, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl <;>
  · rw [mem_feasibleUniverse_iff_bounds]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [exampleTradingInstance, TradingInstance.slotIndC_eq_one_iff,
        TradingInstance.slotIndS_eq_one_iff] <;> norm_num

/-- Non-vacuity witness jointly verifying `IsSessionSetFeasible`, `IsMilpFeasible`,
`Graph.IsCapacitatedMatching`, exact objective evaluations, and strict
`0 < suitabilityObj < matchCountObj`. -/
theorem exampleMatching_witness :
    IsSessionSetFeasible exampleTradingInstance exampleMatching ∧
      IsMilpFeasible exampleTradingInstance (sessionIndicator exampleMatching) ∧
      (evTradingGraph exampleTradingInstance).IsCapacitatedMatching 1
          (({e : E(evTradingGraph exampleTradingInstance) | e.1 ∈ exampleMatching}).indicator 1) ∧
      matchCountObj (sessionIndicator exampleMatching) = 2 ∧
      matchingCoverage (sessionIndicator exampleMatching) = 1 ∧
      transferredEnergyObj exampleTradingInstance (sessionIndicator exampleMatching) = 45 ∧
      mobilityCostObj exampleTradingInstance (sessionIndicator exampleMatching) = 7 / 10 ∧
      suitabilityObj exampleTradingInstance (sessionIndicator exampleMatching) = 9 / 8 ∧
      (0 < suitabilityObj exampleTradingInstance (sessionIndicator exampleMatching) ∧
        suitabilityObj exampleTradingInstance (sessionIndicator exampleMatching) <
          matchCountObj (sessionIndicator exampleMatching)) := by
  have hsub := exampleMatching_subset_feasibleUniverse
  have hfeas : IsSessionSetFeasible exampleTradingInstance exampleMatching := by
    refine ⟨hsub, fun i ↦ ?_, fun j ↦ ?_, fun k t ↦ ?_⟩
    · fin_cases i <;> decide
    · fin_cases j <;> decide
    · fin_cases k <;> fin_cases t <;> exact show (_ ≤ 1) by decide
  have hmilp : IsMilpFeasible exampleTradingInstance (sessionIndicator exampleMatching) :=
    (isMilpFeasible_sessionIndicator_iff exampleTradingInstance exampleMatching).mpr hfeas
  have hcap : (evTradingGraph exampleTradingInstance).IsCapacitatedMatching 1
      (({e : E(evTradingGraph exampleTradingInstance) | e.1 ∈ exampleMatching}).indicator 1) :=
    ((isSessionSetFeasible_iff_isCapacitatedMatching exampleTradingInstance hsub).mp hfeas).1
  have hne : (⟨0, 0, 0, 0⟩ : Session (Fin 2) (Fin 2) (Fin 2) 2) ≠ ⟨1, 1, 1, 1⟩ := by decide
  have hm1 : matchCountObj (sessionIndicator exampleMatching) = 2 := by
    rw [matchCountObj_sessionIndicator, sessionSetMatchCount_eq_card, exampleMatching,
      Finset.card_pair hne]; norm_num
  have hcov : matchingCoverage (sessionIndicator exampleMatching) = 1 := by
    rw [matchingCoverage_def, hm1]; norm_num
  have hm2 :
      transferredEnergyObj exampleTradingInstance (sessionIndicator exampleMatching) = 45 := by
    rw [transferredEnergyObj_sessionIndicator, sessionSetTransferredEnergy_def, exampleMatching,
      Finset.sum_pair hne]
    simp only [TradingInstance.maxTransfer_def, transferCap_def, exampleTradingInstance]; norm_num
  have hm3 :
      mobilityCostObj exampleTradingInstance (sessionIndicator exampleMatching) = 7 / 10 := by
    rw [mobilityCostObj_sessionIndicator, sessionSetMobilityCost_def, exampleMatching,
      Finset.sum_pair hne]
    simp only [TradingInstance.sessionMobilityCost_def, exampleTradingInstance]; norm_num
  have hlog3 : suitabilityProb (Real.log 3) = 3 / 4 := by
    have harg : Real.log (3 : ℝ) = Real.log ((3 / 4 : ℝ) / (1 - 3 / 4)) := by norm_num
    rw [harg]; exact suitabilityProb_logit (q := 3 / 4) (by norm_num) (by norm_num)
  have hm4 : suitabilityObj exampleTradingInstance (sessionIndicator exampleMatching) = 9 / 8 := by
    rw [suitabilityObj_sessionIndicator, sessionSetSuitability_def, exampleMatching,
      Finset.sum_pair hne]
    simp only [TradingInstance.pairSuit_def, pairSuitability_eq_mean, exampleTradingInstance]
    norm_num [hlog3, suitabilityProb_zero]
  refine ⟨hfeas, hmilp, hcap, hm1, hcov, hm2, hm3, hm4, by linarith, by linarith⟩

end Witness

end Papers.arxiv_2609_10551
