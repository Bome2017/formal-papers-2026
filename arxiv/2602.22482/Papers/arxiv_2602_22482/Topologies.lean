module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufeng Zhou, Hua Sun, "On the Computation
   Rate of All-Reduce", arXiv:2602.22482 (v1), https://arxiv.org/abs/2602.22482. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22482.Model
public import Papers.arxiv_2602_22482.TreesAndLP
public import Papers.arxiv_2602_22482.CutSetBound
public import Papers.arxiv_2602_22482.PipelinedAchievability
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Rate Bounds for Complete, Cyclic, Ring, and 3-Cycle Networks

Explicit cut-set upper bounds $\overline{R}$ and Reduce-and-Broadcast linear programming lower
bounds $\underline{R}$ for uniform complete networks, uniform directed cycles, undirected rings,
and 3-node non-uniform cyclic networks.

## Main declarations

- `Papers.arxiv_2602_22482.uniformCompleteNetwork`,
  `Papers.arxiv_2602_22482.totalBw_uniformCompleteNetwork`,
  `Papers.arxiv_2602_22482.cutSetBound_uniformCompleteNetwork`,
  `Papers.arxiv_2602_22482.completeStarMACBC`,
  `Papers.arxiv_2602_22482.lpLowerBound_uniformCompleteNetwork`,
  `Papers.arxiv_2602_22482.uniformCompleteNetwork_rate_bounds`: Theorem 4 (`K / 2 ≤ R^* ≤ K - 1`)
  for uniform complete networks on `K ≥ 2` nodes via `K` star MAC-BC trees.
- `Papers.arxiv_2602_22482.uniformCycleNetwork`, `Papers.arxiv_2602_22482.summedRingNetwork`,
  `Papers.arxiv_2602_22482.uniformRingNetwork`, `Papers.arxiv_2602_22482.cyclePathMACBC`,
  `Papers.arxiv_2602_22482.revCyclePathMACBC`,
  `Papers.arxiv_2602_22482.cutSetBound_uniformCycleNetwork`,
  `Papers.arxiv_2602_22482.lpLowerBound_uniformCycleNetwork`,
  `Papers.arxiv_2602_22482.uniformCycleNetwork_rate_bounds`,
  `Papers.arxiv_2602_22482.summedRingNetwork_rate_bounds`,
  `Papers.arxiv_2602_22482.uniformRingNetwork_rate_bounds`: Theorem 5 for uniform directed
  cycles (`K / (2(K - 1)) ≤ R^* ≤ 1`) and undirected rings (`K / (K - 1) ≤ R^* ≤ 2`).
- `Papers.arxiv_2602_22482.uniformRingNetwork_two_rate_eq_one`,
  `Papers.arxiv_2602_22482.uniformRingNetwork_two_counterexample`: counterexample at `K = 2`
  showing the entrywise `{0, 1}` uniform ring has `R^* = 1 < 2 / (2 - 1)`, whereas the
  superposition of the two opposing 2-cycles (`summedRingNetwork 2`, with link bandwidth `2`)
  satisfies Theorem 5.
- `Papers.arxiv_2602_22482.threeCycleNetwork`,
  `Papers.arxiv_2602_22482.cutSetBound_threeCycleNetwork`,
  `Papers.arxiv_2602_22482.lpLowerBound_threeCycleNetwork_of_gt`,
  `Papers.arxiv_2602_22482.threeCycleNetwork_rate_eq_of_le`,
  `Papers.arxiv_2602_22482.threeCycleNetwork_rate_bounds_of_gt`: Theorem 6 for 3-node
  non-uniform cyclic networks.

## Source correspondence

Corresponds to Section 3.4 (`Specific Topologies with Explicit \underline{R}, \overline{R}`),
Subsections 3.4.1 (`Uniform Complete Networks`, Theorem 4, `main.tex:635`) and 3.4.2 (`Cycles and
Rings`, Theorem 5, `main.tex:700`, and 3-node non-uniform cyclic network, Theorem 6, `main.tex:740`)
of `arXiv:2602.22482v1`.

## Formalization Notes

In `arXiv:2602.22482v1`, Section 3.4.2, Theorem 5 states $\frac{K}{K - 1} \le R^* \le 2$ for the
entrywise `{0, 1}` uniform ring network (`uniformRingNetwork`) by decomposing it into one
clockwise and one counter-clockwise uniform cycle. For $K \ge 3$, the two opposing cycles are
edge-disjoint so their sum equals `uniformRingNetwork K`. For $K = 2$, however, the two opposing
cycles share both directed edges `(0, 1)` and `(1, 0)`, so their sum (`summedRingNetwork 2`) has
link bandwidth `2`, whereas the entrywise `{0, 1}` uniform ring `uniformRingNetwork 2` has link
bandwidth `1` and cut-set capacity `1`, giving `R^* = 1 < 2 = 2 / (2 - 1)`
(`uniformRingNetwork_two_counterexample`).
-/

public section

open Finset BigOperators

namespace Papers.arxiv_2602_22482

/-! ### 1. Uniform Complete Networks (Section 3.4.1, Theorem 4) -/

/-- Uniform complete network on node set `V`, with unit bandwidth `bw i j = 1` on every ordered
pair `i ≠ j` of distinct nodes. -/
@[expose] def uniformCompleteNetwork (V : Type*) [DecidableEq V] : Network V where
  bw i j := if i ≠ j then 1 else 0
  loopless i := by simp

/-- Link bandwidth of `uniformCompleteNetwork V`. -/
@[simp, grind =]
lemma uniformCompleteNetwork_bw (V : Type*) [DecidableEq V] (i j : V) :
    (uniformCompleteNetwork V).bw i j = if i ≠ j then 1 else 0 := rfl

/-- Total bandwidth of `uniformCompleteNetwork V` is `K * (K - 1)`. -/
theorem totalBw_uniformCompleteNetwork (V : Type*) [Fintype V] [DecidableEq V] :
    (uniformCompleteNetwork V).totalBw = Fintype.card V * (Fintype.card V - 1) := by
  rw [Network.totalBw_def]
  have hrow : ∀ i : V, (∑ j : V, (uniformCompleteNetwork V).bw i j) = Fintype.card V - 1 := by
    intro i
    have hfilt : (Finset.univ.filter fun j : V ↦ i ≠ j) = Finset.univ.erase i := by
      ext j
      simp [Finset.mem_erase, ne_comm]
    rw [Finset.sum_congr rfl (fun j _ ↦ uniformCompleteNetwork_bw V i j),
      Finset.sum_boole, hfilt, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    simp
  rw [Finset.sum_congr rfl (fun i _ ↦ hrow i), Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma cutCapacity_uniformCompleteNetwork {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) :
    cutCapacity (uniformCompleteNetwork V) S = S.card * (Fintype.card V - S.card) := by
  rw [cutCapacity_def]
  have hrow : ∀ i ∈ S,
      (∑ j ∈ Finset.univ \ S, (uniformCompleteNetwork V).bw i j) =
      Fintype.card V - S.card := by
    intro i hi
    have hcongr :
        (∑ j ∈ Finset.univ \ S, (uniformCompleteNetwork V).bw i j) =
        ∑ _j ∈ Finset.univ \ S, (1 : ℕ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := fun h ↦ (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
      simp [hij]
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]

/-- Cut-set upper bound for `uniformCompleteNetwork V` on `K ≥ 2` nodes is `K - 1`. -/
theorem cutSetBound_uniformCompleteNetwork (V : Type*) [Fintype V] [DecidableEq V]
    (hK : 2 ≤ Fintype.card V) :
    cutSetBound (uniformCompleteNetwork V) hK = (Fintype.card V : ℝ) - 1 := by
  have hle : cutSetBound (uniformCompleteNetwork V) hK ≤ (Fintype.card V : ℝ) - 1 := by
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have hnu : ({v} : Finset V) ≠ Finset.univ := by
      intro h
      have hc := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_univ] at hc
      omega
    have hbound := cutSetBound_le_cutCapacity (uniformCompleteNetwork V) hK
      (Finset.singleton_nonempty v) hnu
    rw [cutCapacity_uniformCompleteNetwork, Finset.card_singleton, one_mul,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one] at hbound
    exact hbound
  have hge : (Fintype.card V : ℝ) - 1 ≤ cutSetBound (uniformCompleteNetwork V) hK := by
    rw [le_cutSetBound_iff]
    intro S hne hnu
    rw [cutCapacity_uniformCompleteNetwork]
    have hcard_pos : 1 ≤ S.card := Finset.Nonempty.card_pos hne
    have hcard_lt : S.card < Fintype.card V := by
      by_contra hnot
      have hge_card : (Finset.univ : Finset V).card ≤ S.card := by
        rw [Finset.card_univ]
        omega
      exact hnu (Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) hge_card))
    have hsub : 1 ≤ Fintype.card V - S.card := by omega
    have hnat : Fintype.card V - 1 ≤ S.card * (Fintype.card V - S.card) := by
      zify [hcard_pos, (by omega : 1 ≤ Fintype.card V), (by omega : S.card ≤ Fintype.card V)]
      nlinarith
    have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) ≤
        ((S.card * (Fintype.card V - S.card) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    rwa [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one] at hcast
  exact le_antisymm hle hge

/-- Star-shaped rooted MAC-BC network rooted at `r`: all nodes `i ≠ r` send directly to `r` in
the MAC phase and receive directly from `r` in the BC phase. -/
@[expose] def completeStarMACBC {V : Type*} (r : V) : RootedMACBC V where
  macTree :=
    { root := r
      parent := fun _ ↦ r
      parent_root := rfl
      reaches_root := fun _ ↦ ⟨1, rfl⟩ }
  bcTree :=
    { root := r
      parent := fun _ ↦ r
      parent_root := rfl
      reaches_root := fun _ ↦ ⟨1, rfl⟩ }
  same_root := rfl

@[simp]
private lemma completeStarMACBC_bw {V : Type*} [DecidableEq V] (r i j : V) :
    (completeStarMACBC r).toNetwork.bw i j =
      (if i ≠ r ∧ j = r then 1 else 0) + (if j ≠ r ∧ i = r then 1 else 0) :=
  rfl

/-- Linear programming lower bound for `uniformCompleteNetwork V` on `K ≥ 2` nodes is `K / 2`. -/
theorem lpLowerBound_uniformCompleteNetwork (V : Type*) [Fintype V] [DecidableEq V]
    (hK : 2 ≤ Fintype.card V) :
    lpLowerBound (uniformCompleteNetwork V) = (Fintype.card V : ℝ) / 2 := by
  have hK_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr hK
    linarith
  have hbw : ∀ i j : V,
      (∑ r : V, (1 / 2 : ℝ) * ((completeStarMACBC r).toNetwork.bw i j : ℝ)) ≤
      ((uniformCompleteNetwork V).bw i j : ℝ) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hzero : ∀ r : V, (completeStarMACBC r).toNetwork.bw i i = 0 :=
        fun r ↦ (completeStarMACBC r).toNetwork.loopless i
      simp_rw [hzero]
      simp
    · have hterm : ∀ r : V,
          ((completeStarMACBC r).toNetwork.bw i j : ℝ) =
          (if r = j then 1 else 0) + (if r = i then 1 else 0) := by
        intro r
        rw [completeStarMACBC_bw]
        push_cast
        have h1 : (if i ≠ r ∧ j = r then (1 : ℝ) else 0) = if r = j then 1 else 0 := by
          by_cases hrj : r = j
          · subst hrj
            simp [hij]
          · simp [hrj, Ne.symm hrj]
        have h2 : (if j ≠ r ∧ i = r then (1 : ℝ) else 0) = if r = i then 1 else 0 := by
          by_cases hri : r = i
          · subst hri
            simp [Ne.symm hij]
          · simp [hri, Ne.symm hri]
        rw [h1, h2]
      rw [← Finset.mul_sum, Finset.sum_congr rfl (fun r _ ↦ hterm r), Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, uniformCompleteNetwork_bw]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h), Nat.cast_one]
      norm_num
  have htight :
      (∑ _r : V, (1 / 2 : ℝ)) =
      ((uniformCompleteNetwork V).totalBw : ℝ) / (2 * ((Fintype.card V : ℝ) - 1)) := by
    rw [totalBw_uniformCompleteNetwork, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
    field_simp [hK_pos.ne']
  have hgoal := lpLowerBound_eq_of_family_tight hK (completeStarMACBC (V := V))
    (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num) hbw htight
  rw [← htight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hgoal
  linarith

/-- **Theorem 4**: For a uniform complete network on `K ≥ 2` nodes, the maximum All-Reduce
computation rate satisfies `K / 2 ≤ R^* ≤ K - 1`. -/
theorem uniformCompleteNetwork_rate_bounds (V : Type*) [Fintype V] [DecidableEq V]
    (hK : 2 ≤ Fintype.card V) (F : Type*) [Field F] [Finite F] :
    (Fintype.card V : ℝ) / 2 ≤ maxComputationRate (uniformCompleteNetwork V) F ∧
      maxComputationRate (uniformCompleteNetwork V) F ≤ (Fintype.card V : ℝ) - 1 := by
  refine ⟨?_, ?_⟩
  · rw [← lpLowerBound_uniformCompleteNetwork V hK]
    exact lpLowerBound_le_maxComputationRate (uniformCompleteNetwork V) hK F
  · rw [← cutSetBound_uniformCompleteNetwork V hK]
    exact maxComputationRate_le_cutSetBound (uniformCompleteNetwork V) hK F

/-! ### 2. Cycles and Rings (Section 3.4.2, Theorem 5 and `K = 2` Counterexample) -/

private lemma val_ne_add_one_mod {K : ℕ} (hK : 2 ≤ K) (i : Fin K) :
    i.val ≠ (i.val + 1) % K := by
  rcases Nat.lt_or_eq_of_le (by omega : i.val + 1 ≤ K) with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt]
    omega
  · rw [heq, Nat.mod_self]
    omega

private lemma add_one_mod_eq_iff {K : ℕ} (hK : 2 ≤ K) (i j : Fin K) :
    j.val = (i.val + 1) % K ↔ i.val = (j.val + K - 1) % K := by
  rcases Nat.lt_or_eq_of_le (by omega : i.val + 1 ≤ K) with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt]
    constructor
    · intro hj
      have hsum : j.val + K - 1 = i.val + K := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · intro hi
      rcases Nat.eq_or_lt_of_le (Nat.zero_le j.val) with hj0 | hjpos
      · rw [← hj0, zero_add, Nat.mod_eq_of_lt (by omega : K - 1 < K)] at hi
        omega
      · have hsum : j.val + K - 1 = (j.val - 1) + K := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 1 < K)] at hi
        omega
  · have hi_val : i.val = K - 1 := by omega
    rw [heq, Nat.mod_self]
    constructor
    · intro hj
      rw [hj, zero_add, Nat.mod_eq_of_lt (by omega : K - 1 < K), hi_val]
    · intro hi
      rcases Nat.eq_or_lt_of_le (Nat.zero_le j.val) with hj0 | hjpos
      · exact hj0.symm
      · have hsum : j.val + K - 1 = (j.val - 1) + K := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 1 < K)] at hi
        omega

/-- Uniform directed cycle network on `K ≥ 2` nodes, with unit bandwidth `i → (i + 1) mod K`. -/
@[expose] def uniformCycleNetwork (K : ℕ) (hK : 2 ≤ K) : Network (Fin K) where
  bw i j := if j.val = (i.val + 1) % K then 1 else 0
  loopless i := by simp [val_ne_add_one_mod hK i]

/-- Link bandwidth of `uniformCycleNetwork K hK`. -/
@[simp, grind =]
lemma uniformCycleNetwork_bw (K : ℕ) (hK : 2 ≤ K) (i j : Fin K) :
    (uniformCycleNetwork K hK).bw i j = if j.val = (i.val + 1) % K then 1 else 0 := rfl

/-- Superposition of the clockwise and counter-clockwise uniform cycles on `K ≥ 2` nodes. For
`K ≥ 3`, this coincides with `uniformRingNetwork K hK`; for `K = 2`, every link has bandwidth
`2`. -/
@[expose] def summedRingNetwork (K : ℕ) (hK : 2 ≤ K) : Network (Fin K) where
  bw i j :=
    (if j.val = (i.val + 1) % K then 1 else 0) +
      (if i.val = (j.val + 1) % K then 1 else 0)
  loopless i := by simp [val_ne_add_one_mod hK i]

/-- Link bandwidth of `summedRingNetwork K hK`. -/
@[simp, grind =]
lemma summedRingNetwork_bw (K : ℕ) (hK : 2 ≤ K) (i j : Fin K) :
    (summedRingNetwork K hK).bw i j =
      (if j.val = (i.val + 1) % K then 1 else 0) +
        (if i.val = (j.val + 1) % K then 1 else 0) := rfl

/-- Entrywise `{0, 1}` uniform undirected ring network on `K ≥ 2` nodes, with unit bandwidth on
both `i → (i + 1) mod K` and `(i + 1) mod K → i`. -/
@[expose] def uniformRingNetwork (K : ℕ) (hK : 2 ≤ K) : Network (Fin K) where
  bw i j :=
    if j.val = (i.val + 1) % K ∨ i.val = (j.val + 1) % K then 1 else 0
  loopless i := by simp [val_ne_add_one_mod hK i]

/-- Link bandwidth of `uniformRingNetwork K hK`. -/
@[simp, grind =]
lemma uniformRingNetwork_bw (K : ℕ) (hK : 2 ≤ K) (i j : Fin K) :
    (uniformRingNetwork K hK).bw i j =
      if j.val = (i.val + 1) % K ∨ i.val = (j.val + 1) % K then 1 else 0 := rfl

private lemma cycle_step_fwd_reaches {K : ℕ} (hK : 2 ≤ K) (r v : Fin K) :
    let step : Fin K → Fin K := fun i ↦ ⟨(i.val + 1) % K, Nat.mod_lt _ (by omega)⟩
    let p : Fin K → Fin K := fun i ↦ if i = r then r else step i
    ∃ k : ℕ, p^[k] v = r := by
  intro step p
  have hstep : ∀ t : ℕ, (step^[t] v).val = (v.val + t) % K := by
    intro t
    induction t with
    | zero => simp [Nat.mod_eq_of_lt v.isLt]
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [step]
      rw [ih, Nat.mod_add_mod, Nat.add_assoc]
  have hp : ∀ t : ℕ, (∃ s ≤ t, p^[s] v = r) ∨ p^[t] v = step^[t] v := by
    intro t
    induction t with
    | zero => exact Or.inr rfl
    | succ t ih =>
      rcases ih with ⟨s, hst, hs⟩ | heq
      · exact Or.inl ⟨s, by omega, hs⟩
      · by_cases hr : step^[t] v = r
        · exact Or.inl ⟨t, by omega, heq.trans hr⟩
        · rw [Function.iterate_succ_apply', heq, Function.iterate_succ_apply']
          dsimp only [p]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
          exact Or.inr rfl
  let m : ℕ := (r.val + K - v.val) % K
  have hm_val : step^[m] v = r := by
    apply Fin.ext
    rw [hstep m]
    dsimp only [m]
    rw [Nat.add_mod_mod]
    have hsum : v.val + (r.val + K - v.val) = r.val + K := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
  rcases hp m with ⟨s, _, hs⟩ | heq
  · exact ⟨s, hs⟩
  · exact ⟨m, heq.trans hm_val⟩

private lemma cycle_step_bwd_reaches {K : ℕ} (hK : 2 ≤ K) (r v : Fin K) :
    let step : Fin K → Fin K := fun i ↦ ⟨(i.val + K - 1) % K, Nat.mod_lt _ (by omega)⟩
    let p : Fin K → Fin K := fun i ↦ if i = r then r else step i
    ∃ k : ℕ, p^[k] v = r := by
  intro step p
  have hstep : ∀ t : ℕ, (step^[t] v).val = (v.val + t * (K - 1)) % K := by
    intro t
    induction t with
    | zero => simp [Nat.mod_eq_of_lt v.isLt]
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [step]
      have hsub : (step^[t] v).val + K - 1 = (step^[t] v).val + (K - 1) := by omega
      rw [hsub, ih, Nat.mod_add_mod, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  have hp : ∀ t : ℕ, (∃ s ≤ t, p^[s] v = r) ∨ p^[t] v = step^[t] v := by
    intro t
    induction t with
    | zero => exact Or.inr rfl
    | succ t ih =>
      rcases ih with ⟨s, hst, hs⟩ | heq
      · exact Or.inl ⟨s, by omega, hs⟩
      · by_cases hr : step^[t] v = r
        · exact Or.inl ⟨t, by omega, heq.trans hr⟩
        · rw [Function.iterate_succ_apply', heq, Function.iterate_succ_apply']
          dsimp only [p]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
          exact Or.inr rfl
  let m : ℕ := (v.val + K - r.val) % K
  have hm_val : step^[m] v = r := by
    apply Fin.ext
    rw [hstep m]
    have hmK : m * K = m * (K - 1) + m :=
      (congrArg (m * ·) (Nat.succ_pred_eq_of_pos (by omega : 0 < K)).symm).trans
        (Nat.mul_succ m (K - 1))
    rcases le_total r.val v.val with hrv | hvr
    · have hm_eq : m = v.val - r.val := by
        dsimp only [m]
        have h1 : v.val + K - r.val = (v.val - r.val) + K := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : v.val - r.val < K)]
      have hid : r.val + m * K = v.val + m * (K - 1) := by omega
      rw [← hid, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    · rcases eq_or_lt_of_le hvr with heq_rv | hlt_vr
      · have hm_eq : m = 0 := by
          dsimp only [m]
          have h1 : v.val + K - r.val = K := by omega
          rw [h1, Nat.mod_self]
        rw [hm_eq, zero_mul, add_zero, Nat.mod_eq_of_lt v.isLt, heq_rv]
      · have hm_eq : m = v.val + K - r.val := by
          dsimp only [m]
          exact Nat.mod_eq_of_lt (by omega : v.val + K - r.val < K)
        have hid : r.val + m * K = (v.val + m * (K - 1)) + K := by omega
        have hmod1 : (r.val + m * K) % K = r.val := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
        have hmod2 : ((v.val + m * (K - 1)) + K) % K = (v.val + m * (K - 1)) % K :=
          Nat.add_mod_right _ K
        rw [← hmod2, ← hid, hmod1]
  rcases hp m with ⟨s, _, hs⟩ | heq
  · exact ⟨s, hs⟩
  · exact ⟨m, heq.trans hm_val⟩

/-- Clockwise Hamiltonian-path rooted MAC-BC network on `Fin K` rooted at `r`, using only
forward cycle links `i → (i + 1) mod K`. -/
def cyclePathMACBC (K : ℕ) (hK : 2 ≤ K) (r : Fin K) : RootedMACBC (Fin K) where
  macTree :=
    { root := r
      parent := fun i ↦ if i = r then r else ⟨(i.val + 1) % K, Nat.mod_lt _ (by omega)⟩
      parent_root := by simp
      reaches_root := cycle_step_fwd_reaches hK r }
  bcTree :=
    { root := r
      parent := fun j ↦ if j = r then r else ⟨(j.val + K - 1) % K, Nat.mod_lt _ (by omega)⟩
      parent_root := by simp
      reaches_root := cycle_step_bwd_reaches hK r }
  same_root := rfl

/-- Counter-clockwise Hamiltonian-path rooted MAC-BC network on `Fin K` rooted at `r`, using only
reverse cycle links `(i + 1) mod K → i`. -/
def revCyclePathMACBC (K : ℕ) (hK : 2 ≤ K) (r : Fin K) : RootedMACBC (Fin K) where
  macTree :=
    { root := r
      parent := fun i ↦ if i = r then r else ⟨(i.val + K - 1) % K, Nat.mod_lt _ (by omega)⟩
      parent_root := by simp
      reaches_root := cycle_step_bwd_reaches hK r }
  bcTree :=
    { root := r
      parent := fun j ↦ if j = r then r else ⟨(j.val + 1) % K, Nat.mod_lt _ (by omega)⟩
      parent_root := by simp
      reaches_root := cycle_step_fwd_reaches hK r }
  same_root := rfl

private lemma cyclePathMACBC_bw (K : ℕ) (hK : 2 ≤ K) (r i j : Fin K) :
    (cyclePathMACBC K hK r).toNetwork.bw i j =
      if j.val = (i.val + 1) % K then
        (if i ≠ r then 1 else 0) + (if j ≠ r then 1 else 0)
      else 0 := by
  rw [RootedMACBC.toNetwork_bw, RootedMACTree.toNetwork_bw, RootedBCTree.toNetwork_bw]
  by_cases hij : j.val = (i.val + 1) % K
  · have hj : j = ⟨(i.val + 1) % K, Nat.mod_lt _ (by omega)⟩ := Fin.ext hij
    have hi : i = ⟨(j.val + K - 1) % K, Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext ((add_one_mod_eq_iff hK i j).mp hij)
    simp only [hij, ↓reduceIte]
    congr 1
    · by_cases hir : i = r <;> simp [cyclePathMACBC, hir, hj]
    · by_cases hjr : j = r <;> simp [cyclePathMACBC, hjr, hi]
  · have hj : j ≠ ⟨(i.val + 1) % K, Nat.mod_lt _ (by omega)⟩ := fun h ↦ hij (congrArg Fin.val h)
    have hi : i ≠ ⟨(j.val + K - 1) % K, Nat.mod_lt _ (by omega)⟩ := fun h ↦
      hij ((add_one_mod_eq_iff hK i j).mpr (congrArg Fin.val h))
    simp only [hij, ↓reduceIte]
    have hmac : (if i ≠ (cyclePathMACBC K hK r).macTree.root ∧
        j = (cyclePathMACBC K hK r).macTree.parent i then 1 else 0) = 0 := by
      by_cases hir : i = r <;> simp [cyclePathMACBC, hir, hj]
    have hbc : (if j ≠ (cyclePathMACBC K hK r).bcTree.root ∧
        i = (cyclePathMACBC K hK r).bcTree.parent j then 1 else 0) = 0 := by
      by_cases hjr : j = r <;> simp [cyclePathMACBC, hjr, hi]
    rw [hmac, hbc]

private lemma revCyclePathMACBC_bw (K : ℕ) (hK : 2 ≤ K) (r i j : Fin K) :
    (revCyclePathMACBC K hK r).toNetwork.bw i j =
      if i.val = (j.val + 1) % K then
        (if i ≠ r then 1 else 0) + (if j ≠ r then 1 else 0)
      else 0 := by
  rw [RootedMACBC.toNetwork_bw, RootedMACTree.toNetwork_bw, RootedBCTree.toNetwork_bw]
  by_cases hij : i.val = (j.val + 1) % K
  · have hj : j = ⟨(i.val + K - 1) % K, Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext ((add_one_mod_eq_iff hK j i).mp hij)
    have hi : i = ⟨(j.val + 1) % K, Nat.mod_lt _ (by omega)⟩ := Fin.ext hij
    simp only [hij, ↓reduceIte]
    congr 1
    · by_cases hir : i = r <;> simp [revCyclePathMACBC, hir, hj]
    · by_cases hjr : j = r <;> simp [revCyclePathMACBC, hjr, hi]
  · have hj : j ≠ ⟨(i.val + K - 1) % K, Nat.mod_lt _ (by omega)⟩ := fun h ↦
      hij ((add_one_mod_eq_iff hK j i).mpr (congrArg Fin.val h))
    have hi : i ≠ ⟨(j.val + 1) % K, Nat.mod_lt _ (by omega)⟩ := fun h ↦ hij (congrArg Fin.val h)
    simp only [hij, ↓reduceIte]
    have hmac : (if i ≠ (revCyclePathMACBC K hK r).macTree.root ∧
        j = (revCyclePathMACBC K hK r).macTree.parent i then 1 else 0) = 0 := by
      by_cases hir : i = r <;> simp [revCyclePathMACBC, hir, hj]
    have hbc : (if j ≠ (revCyclePathMACBC K hK r).bcTree.root ∧
        i = (revCyclePathMACBC K hK r).bcTree.parent j then 1 else 0) = 0 := by
      by_cases hjr : j = r <;> simp [revCyclePathMACBC, hjr, hi]
    rw [hmac, hbc]

/-- Total bandwidth of `uniformCycleNetwork K hK` is `K`. -/
theorem totalBw_uniformCycleNetwork (K : ℕ) (hK : 2 ≤ K) :
    (uniformCycleNetwork K hK).totalBw = K := by
  rw [Network.totalBw_def]
  have hrow : ∀ i : Fin K, (∑ j : Fin K, (uniformCycleNetwork K hK).bw i j) = 1 := by
    intro i
    let nxt : Fin K := ⟨(i.val + 1) % K, Nat.mod_lt _ (by omega)⟩
    have hcongr : (∑ j : Fin K, (uniformCycleNetwork K hK).bw i j) =
        ∑ j : Fin K, if j = nxt then 1 else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [uniformCycleNetwork_bw]
      by_cases hj : j = nxt
      · subst hj
        simp [nxt]
      · have hjv : j.val ≠ (i.val + 1) % K := fun h ↦ hj (Fin.ext h)
        simp [hj, hjv]
    rw [hcongr]
    simp
  rw [Finset.sum_congr rfl (fun i _ ↦ hrow i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]

/-- Cut-set upper bound for `uniformCycleNetwork K hK` is `1`. -/
theorem cutSetBound_uniformCycleNetwork (K : ℕ) (hK : 2 ≤ K) :
    cutSetBound (uniformCycleNetwork K hK) (by simpa using hK) = 1 := by
  have hle : cutSetBound (uniformCycleNetwork K hK) (by simpa using hK) ≤ 1 := by
    let v₀ : Fin K := ⟨0, by omega⟩
    have hnu : ({v₀} : Finset (Fin K)) ≠ Finset.univ := by
      intro h
      have hc := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc
      omega
    have hbound := cutSetBound_le_cutCapacity (uniformCycleNetwork K hK) (by simpa using hK)
      (Finset.singleton_nonempty v₀) hnu
    have hcap : cutCapacity (uniformCycleNetwork K hK) {v₀} ≤ 1 := by
      rw [cutCapacity_def, Finset.sum_singleton]
      have hle_univ :
          (∑ j ∈ Finset.univ \ ({v₀} : Finset (Fin K)), (uniformCycleNetwork K hK).bw v₀ j) ≤
          ∑ j : Fin K, (uniformCycleNetwork K hK).bw v₀ j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) fun _ _ _ ↦ Nat.zero_le _
      have hrow : (∑ j : Fin K, (uniformCycleNetwork K hK).bw v₀ j) = 1 := by
        let nxt : Fin K := ⟨(v₀.val + 1) % K, Nat.mod_lt _ (by omega)⟩
        have hcongr : (∑ j : Fin K, (uniformCycleNetwork K hK).bw v₀ j) =
            ∑ j : Fin K, if j = nxt then 1 else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [uniformCycleNetwork_bw]
          by_cases hj : j = nxt
          · subst hj; simp [nxt]
          · have hjv : j.val ≠ (v₀.val + 1) % K := fun h ↦ hj (Fin.ext h)
            simp [hj, hjv]
        rw [hcongr]
        simp
      exact hle_univ.trans_eq hrow
    exact hbound.trans (by exact_mod_cast hcap)
  have hge : 1 ≤ cutSetBound (uniformCycleNetwork K hK) (by simpa using hK) := by
    rw [le_cutSetBound_iff]
    intro S hne hnu
    let succ : Fin K → Fin K := fun i ↦ ⟨(i.val + 1) % K, Nat.mod_lt _ (by omega)⟩
    have hex : ∃ i ∈ S, succ i ∉ S := by
      by_contra hnot
      push Not at hnot
      obtain ⟨i₀, hi₀⟩ := hne
      have hclosed : ∀ m : ℕ, succ^[m] i₀ ∈ S := by
        intro m
        induction m with
        | zero => exact hi₀
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          exact hnot (succ^[m] i₀) ih
      have huniv : S = Finset.univ := by
        ext x
        refine ⟨fun _ ↦ Finset.mem_univ x, fun _ ↦ ?_⟩
        obtain ⟨m, hm⟩ := cycle_step_fwd_reaches hK x i₀
        have hiter : ∀ t : ℕ, (∀ s < t, succ^[s] i₀ ≠ x) →
            (fun i ↦ if i = x then x else succ i)^[t] i₀ = succ^[t] i₀ := by
          intro t
          induction t with
          | zero =>
            intro _
            rfl
          | succ t ih =>
            intro hs
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
              ih (fun s hst ↦ hs s (Nat.lt_succ_of_lt hst))]
            exact ite_eq_right_iff.mpr fun h ↦ absurd h (hs t (Nat.lt_succ_self t))
        by_cases hex_le : ∃ s < m, succ^[s] i₀ = x
        · obtain ⟨s, _, hs⟩ := hex_le
          exact hs ▸ hclosed s
        · push Not at hex_le
          exact ((hiter m hex_le).symm.trans hm) ▸ hclosed m
      exact hnu huniv
    obtain ⟨i, hi, hsucc⟩ := hex
    have hcap : 1 ≤ cutCapacity (uniformCycleNetwork K hK) S := by
      rw [cutCapacity_def]
      have h1 : (uniformCycleNetwork K hK).bw i (succ i) = 1 := by
        simp [succ]
      have h2 : (uniformCycleNetwork K hK).bw i (succ i) ≤
          ∑ j ∈ Finset.univ \ S, (uniformCycleNetwork K hK).bw i j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hsucc⟩)
      have h3 : (∑ j ∈ Finset.univ \ S, (uniformCycleNetwork K hK).bw i j) ≤
          ∑ i' ∈ S, ∑ j ∈ Finset.univ \ S, (uniformCycleNetwork K hK).bw i' j :=
        Finset.single_le_sum (f := fun i' ↦ ∑ j ∈ Finset.univ \ S,
          (uniformCycleNetwork K hK).bw i' j) (fun _ _ ↦ Nat.zero_le _) hi
      omega
    exact_mod_cast hcap
  exact le_antisymm hle hge

private lemma sum_cyclePathMACBC_bw (K : ℕ) (hK : 2 ≤ K) (i j : Fin K) :
    (∑ r : Fin K, ((cyclePathMACBC K hK r).toNetwork.bw i j : ℝ)) =
      if j.val = (i.val + 1) % K then 2 * ((K : ℝ) - 1) else 0 := by
  have hcongr : (∑ r : Fin K, ((cyclePathMACBC K hK r).toNetwork.bw i j : ℝ)) =
      ∑ r : Fin K, if j.val = (i.val + 1) % K then
        ((if i ≠ r then (1 : ℝ) else 0) + (if j ≠ r then 1 else 0)) else 0 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [cyclePathMACBC_bw]
    split_ifs <;> simp; norm_num
  rw [hcongr]
  by_cases hij : j.val = (i.val + 1) % K
  · simp only [hij, ↓reduceIte, Finset.sum_add_distrib]
    have hcard_ne : ∀ x : Fin K, (∑ r : Fin K, if x ≠ r then (1 : ℝ) else 0) = (K : ℝ) - 1 := by
      intro x
      have hfilt : (Finset.univ.filter fun r : Fin K ↦ x ≠ r) = Finset.univ.erase x := by
        ext r
        simp [Finset.mem_erase, ne_comm]
      rw [Finset.sum_boole, hfilt, Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    rw [hcard_ne i, hcard_ne j]
    ring
  · simp [hij]

private lemma sum_revCyclePathMACBC_bw (K : ℕ) (hK : 2 ≤ K) (i j : Fin K) :
    (∑ r : Fin K, ((revCyclePathMACBC K hK r).toNetwork.bw i j : ℝ)) =
      if i.val = (j.val + 1) % K then 2 * ((K : ℝ) - 1) else 0 := by
  have hcongr : (∑ r : Fin K, ((revCyclePathMACBC K hK r).toNetwork.bw i j : ℝ)) =
      ∑ r : Fin K, if i.val = (j.val + 1) % K then
        ((if i ≠ r then (1 : ℝ) else 0) + (if j ≠ r then 1 else 0)) else 0 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [revCyclePathMACBC_bw]
    split_ifs <;> simp; norm_num
  rw [hcongr]
  by_cases hij : i.val = (j.val + 1) % K
  · simp only [hij, ↓reduceIte, Finset.sum_add_distrib]
    have hcard_ne : ∀ x : Fin K, (∑ r : Fin K, if x ≠ r then (1 : ℝ) else 0) = (K : ℝ) - 1 := by
      intro x
      have hfilt : (Finset.univ.filter fun r : Fin K ↦ x ≠ r) = Finset.univ.erase x := by
        ext r
        simp [Finset.mem_erase, ne_comm]
      rw [Finset.sum_boole, hfilt, Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    rw [hcard_ne i, hcard_ne j]
    ring
  · simp [hij]

/-- Linear programming lower bound for `uniformCycleNetwork K hK` is `K / (2 * (K - 1))`. -/
theorem lpLowerBound_uniformCycleNetwork (K : ℕ) (hK : 2 ≤ K) :
    lpLowerBound (uniformCycleNetwork K hK) = (K : ℝ) / (2 * ((K : ℝ) - 1)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := Nat.cast_le.mpr hK
    linarith
  have hdenom_pos : (0 : ℝ) < 2 * ((K : ℝ) - 1) := by linarith
  let w : Fin K → ℝ := fun _ ↦ 1 / (2 * ((K : ℝ) - 1))
  have hbw : ∀ i j : Fin K,
      (∑ r : Fin K, w r * ((cyclePathMACBC K hK r).toNetwork.bw i j : ℝ)) ≤
      ((uniformCycleNetwork K hK).bw i j : ℝ) := by
    intro i j
    dsimp only [w]
    rw [← Finset.mul_sum, sum_cyclePathMACBC_bw K hK i j, uniformCycleNetwork_bw]
    by_cases hij : j.val = (i.val + 1) % K
    · simp only [hij, ↓reduceIte, Nat.cast_one]
      rw [one_div_mul_cancel hdenom_pos.ne']
    · simp [hij]
  have htight :
      (∑ r : Fin K, w r) =
      ((uniformCycleNetwork K hK).totalBw : ℝ) /
        (2 * ((Fintype.card (Fin K) : ℝ) - 1)) := by
    dsimp only [w]
    rw [totalBw_uniformCycleNetwork, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one_div]
  have hgoal := lpLowerBound_eq_of_family_tight (by simpa using hK) (cyclePathMACBC K hK) w
    (fun _ ↦ div_nonneg zero_le_one hdenom_pos.le) hbw htight
  rw [hgoal, totalBw_uniformCycleNetwork, Fintype.card_fin]

/-- **Theorem 5a**: For a uniform directed cycle network on `K ≥ 2` nodes, the maximum All-Reduce
computation rate satisfies `K / (2 * (K - 1)) ≤ R^* ≤ 1`. -/
theorem uniformCycleNetwork_rate_bounds (K : ℕ) (hK : 2 ≤ K)
    (F : Type*) [Field F] [Finite F] :
    (K : ℝ) / (2 * ((K : ℝ) - 1)) ≤ maxComputationRate (uniformCycleNetwork K hK) F ∧
      maxComputationRate (uniformCycleNetwork K hK) F ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [← lpLowerBound_uniformCycleNetwork K hK]
    exact lpLowerBound_le_maxComputationRate (uniformCycleNetwork K hK) (by simpa using hK) F
  · rw [← cutSetBound_uniformCycleNetwork K hK]
    exact maxComputationRate_le_cutSetBound (uniformCycleNetwork K hK) (by simpa using hK) F

/-- **Theorem 5b**: For the superposition of clockwise and counter-clockwise uniform cycles on
`K ≥ 2` nodes (`summedRingNetwork K hK`), `K / (K - 1) ≤ R^* ≤ 2`. -/
theorem summedRingNetwork_rate_bounds (K : ℕ) (hK : 2 ≤ K)
    (F : Type*) [Field F] [Finite F] :
    (K : ℝ) / ((K : ℝ) - 1) ≤ maxComputationRate (summedRingNetwork K hK) F ∧
      maxComputationRate (summedRingNetwork K hK) F ≤ 2 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := Nat.cast_le.mpr hK
    linarith
  have hdenom_pos : (0 : ℝ) < 2 * ((K : ℝ) - 1) := by linarith
  have hmul : (1 / (2 * ((K : ℝ) - 1))) * (2 * ((K : ℝ) - 1)) = 1 :=
    one_div_mul_cancel hdenom_pos.ne'
  refine ⟨?_, ?_⟩
  · let f : Fin K ⊕ Fin K → RootedMACBC (Fin K) :=
      Sum.elim (cyclePathMACBC K hK) (revCyclePathMACBC K hK)
    let w : Fin K ⊕ Fin K → ℝ := fun _ ↦ 1 / (2 * ((K : ℝ) - 1))
    have hbw : ∀ i j : Fin K,
        (∑ u : Fin K ⊕ Fin K, w u * ((f u).toNetwork.bw i j : ℝ)) ≤
        ((summedRingNetwork K hK).bw i j : ℝ) := by
      intro i j
      rw [Fintype.sum_sum_type]
      dsimp only [f, w, Sum.elim_inl, Sum.elim_inr]
      rw [← Finset.mul_sum, ← Finset.mul_sum,
        sum_cyclePathMACBC_bw K hK i j, sum_revCyclePathMACBC_bw K hK i j,
        summedRingNetwork_bw, Nat.cast_add]
      have h1 :
          (1 / (2 * ((K : ℝ) - 1))) *
            (if j.val = (i.val + 1) % K then 2 * ((K : ℝ) - 1) else 0) =
          ((if j.val = (i.val + 1) % K then 1 else 0 : ℕ) : ℝ) := by
        by_cases h : j.val = (i.val + 1) % K
        · simp only [h, ↓reduceIte, Nat.cast_one]
          exact hmul
        · simp [h]
      have h2 :
          (1 / (2 * ((K : ℝ) - 1))) *
            (if i.val = (j.val + 1) % K then 2 * ((K : ℝ) - 1) else 0) =
          ((if i.val = (j.val + 1) % K then 1 else 0 : ℕ) : ℝ) := by
        by_cases h : i.val = (j.val + 1) % K
        · simp only [h, ↓reduceIte, Nat.cast_one]
          exact hmul
        · simp [h]
      rw [h1, h2]
    have hlp := le_lpLowerBound_of_family (N := summedRingNetwork K hK) (by simpa using hK) f w
      (fun _ ↦ div_nonneg zero_le_one hdenom_pos.le) hbw
    have hsum_w : (∑ u : Fin K ⊕ Fin K, w u) = (K : ℝ) / ((K : ℝ) - 1) := by
      dsimp only [w]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp [hK_pos.ne']
      ring
    rw [hsum_w] at hlp
    exact hlp.trans (lpLowerBound_le_maxComputationRate (summedRingNetwork K hK)
      (by simpa using hK) F)
  · have hcut : cutSetBound (summedRingNetwork K hK) (by simpa using hK) ≤ 2 := by
      let v₀ : Fin K := ⟨0, by omega⟩
      have hnu : ({v₀} : Finset (Fin K)) ≠ Finset.univ := by
        intro h
        have hc := congrArg Finset.card h
        rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc
        omega
      have hbound := cutSetBound_le_cutCapacity (summedRingNetwork K hK) (by simpa using hK)
        (Finset.singleton_nonempty v₀) hnu
      have hcap : cutCapacity (summedRingNetwork K hK) {v₀} ≤ 2 := by
        rw [cutCapacity_def, Finset.sum_singleton]
        have hle_univ :
            (∑ j ∈ Finset.univ \ ({v₀} : Finset (Fin K)), (summedRingNetwork K hK).bw v₀ j) ≤
            ∑ j : Fin K, (summedRingNetwork K hK).bw v₀ j :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ Nat.zero_le _
        have hsum_eq :
            (∑ j : Fin K, (summedRingNetwork K hK).bw v₀ j) =
            (∑ j : Fin K, if j.val = (v₀.val + 1) % K then 1 else 0) +
              (∑ j : Fin K, if v₀.val = (j.val + 1) % K then 1 else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ summedRingNetwork_bw K hK v₀ j
        have h1 : (∑ j : Fin K, if j.val = (v₀.val + 1) % K then 1 else 0) = 1 := by
          let nxt : Fin K := ⟨(v₀.val + 1) % K, Nat.mod_lt _ (by omega)⟩
          have hcongr : (∑ j : Fin K, if j.val = (v₀.val + 1) % K then 1 else 0) =
              ∑ j : Fin K, if j = nxt then 1 else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj : j = nxt
            · subst hj; simp [nxt]
            · have hjv : j.val ≠ (v₀.val + 1) % K := fun h ↦ hj (Fin.ext h)
              simp [hj, hjv]
          rw [hcongr]
          simp
        have h2 : (∑ j : Fin K, if v₀.val = (j.val + 1) % K then 1 else 0) = 1 := by
          let prv : Fin K := ⟨K - 1, by omega⟩
          have hcongr : (∑ j : Fin K, if v₀.val = (j.val + 1) % K then 1 else 0) =
              ∑ j : Fin K, if j = prv then 1 else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj : j = prv
            · subst hj
              have hsum : K - 1 + 1 = K := by omega
              simp [v₀, prv, hsum]
            · have hj_ne : j.val ≠ K - 1 := fun h ↦ hj (Fin.ext h)
              have hj_lt : j.val + 1 < K := by omega
              have hjv : v₀.val ≠ (j.val + 1) % K := by
                rw [Nat.mod_eq_of_lt hj_lt]
                dsimp only [v₀]
                omega
              simp [hj, hjv]
          rw [hcongr]
          simp
        omega
      exact hbound.trans (by exact_mod_cast hcap)
    exact (maxComputationRate_le_cutSetBound (summedRingNetwork K hK)
      (by simpa using hK) F).trans hcut

private lemma summedRingNetwork_eq_uniformRingNetwork {K : ℕ} (hK : 3 ≤ K) :
    summedRingNetwork K (by omega) = uniformRingNetwork K (by omega) := by
  ext i j
  rw [summedRingNetwork_bw, uniformRingNetwork_bw]
  have hdisj : ¬ (j.val = (i.val + 1) % K ∧ i.val = (j.val + 1) % K) := by
    rintro ⟨h1, h2⟩
    rcases Nat.lt_or_eq_of_le (by omega : i.val + 1 ≤ K) with hi1 | hi1
    · rw [Nat.mod_eq_of_lt hi1] at h1
      rcases Nat.lt_or_eq_of_le (by omega : j.val + 1 ≤ K) with hj1 | hj1
      · rw [Nat.mod_eq_of_lt hj1] at h2
        omega
      · rw [hj1, Nat.mod_self] at h2
        omega
    · rw [hi1, Nat.mod_self] at h1
      rw [h1, zero_add, Nat.mod_eq_of_lt (by omega : 1 < K)] at h2
      omega
  by_cases h1 : j.val = (i.val + 1) % K
  · have h2 : ¬ (i.val = (j.val + 1) % K) := fun h2 ↦ hdisj ⟨h1, h2⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl h1) h)]
  · by_cases h2 : i.val = (j.val + 1) % K
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr h2) h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (h.elim h1 h2))]

/-- **Theorem 5c**: For an entrywise `{0, 1}` uniform undirected ring network on `K ≥ 3` nodes,
the maximum All-Reduce computation rate satisfies `K / (K - 1) ≤ R^* ≤ 2`. -/
theorem uniformRingNetwork_rate_bounds (K : ℕ) (hK : 3 ≤ K)
    (F : Type*) [Field F] [Finite F] :
    (K : ℝ) / ((K : ℝ) - 1) ≤ maxComputationRate (uniformRingNetwork K (by omega)) F ∧
      maxComputationRate (uniformRingNetwork K (by omega)) F ≤ 2 := by
  rw [← summedRingNetwork_eq_uniformRingNetwork hK]
  exact summedRingNetwork_rate_bounds K (by omega) F

/-- At `K = 2`, the entrywise `{0, 1}` uniform ring network `uniformRingNetwork 2` has maximum
computation rate `1`. -/
theorem uniformRingNetwork_two_rate_eq_one (F : Type*) [Field F] [Finite F] :
    maxComputationRate (uniformRingNetwork 2 (by omega)) F = 1 := by
  have hstar : (completeStarMACBC (0 : Fin 2)).toNetwork = uniformRingNetwork 2 (by omega) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hle : maxComputationRate (uniformRingNetwork 2 (by omega)) F ≤ 1 := by
    have hnu : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
    have hcut : cutSetBound (uniformRingNetwork 2 (by omega)) (by decide) ≤ 1 := by
      have hbound := cutSetBound_le_cutCapacity (uniformRingNetwork 2 (by omega)) (by decide)
        (Finset.singleton_nonempty (0 : Fin 2)) hnu
      have hcap : cutCapacity (uniformRingNetwork 2 (by omega)) {0} = 1 := by decide
      rwa [hcap, Nat.cast_one] at hbound
    exact (maxComputationRate_le_cutSetBound (uniformRingNetwork 2 (by omega))
      (by decide) F).trans hcut
  have hge : 1 ≤ maxComputationRate (uniformRingNetwork 2 (by omega)) F := by
    rw [← hstar]
    exact one_le_maxComputationRate_rootedMACBC (completeStarMACBC (0 : Fin 2)) (by decide) F
  exact le_antisymm hle hge

/-- **Theorem 5 Counterexample (`K = 2`)**: for `K = 2`, the entrywise `{0, 1}` uniform ring
network has `maxComputationRate (uniformRingNetwork 2 _) F = 1 < 2 = 2 / (2 - 1)`, refuting the
unrestricted `K ≥ 2` claim for entrywise `{0, 1}` uniform rings. -/
theorem uniformRingNetwork_two_counterexample (F : Type*) [Field F] [Finite F] :
    maxComputationRate (uniformRingNetwork 2 (by omega)) F < (2 : ℝ) / ((2 : ℝ) - 1) := by
  rw [uniformRingNetwork_two_rate_eq_one]
  norm_num

/-! ### 3. 3-Node Non-Uniform Cyclic Networks (Section 3.4.2, Theorem 6) -/

/-- Three-node non-uniform directed cyclic network on `Fin 3` with link bandwidths
`bw 0 1 = a`, `bw 1 2 = b`, `bw 2 0 = c`, and `0` on all other pairs. -/
@[expose] def threeCycleNetwork (a b c : ℕ) : Network (Fin 3) where
  bw i j :=
    if i = 0 ∧ j = 1 then a
    else if i = 1 ∧ j = 2 then b
    else if i = 2 ∧ j = 0 then c
    else 0
  loopless i := by fin_cases i <;> rfl

/-- Link bandwidth of `threeCycleNetwork a b c`. -/
@[simp, grind =]
lemma threeCycleNetwork_bw (a b c : ℕ) (i j : Fin 3) :
    (threeCycleNetwork a b c).bw i j =
      if i = 0 ∧ j = 1 then a
      else if i = 1 ∧ j = 2 then b
      else if i = 2 ∧ j = 0 then c
      else 0 := rfl

/-- Cut-set upper bound for `threeCycleNetwork a b c` is `min a (min b c)`. -/
theorem cutSetBound_threeCycleNetwork (a b c : ℕ) :
    cutSetBound (threeCycleNetwork a b c) (by decide) = (min a (min b c) : ℝ) := by
  have hs0 : (Finset.univ \ ({0} : Finset (Fin 3))) = {1, 2} := by decide
  have hs1 : (Finset.univ \ ({1} : Finset (Fin 3))) = {0, 2} := by decide
  have hs2 : (Finset.univ \ ({2} : Finset (Fin 3))) = {0, 1} := by decide
  have hcap0 : cutCapacity (threeCycleNetwork a b c) {0} = a := by
    rw [cutCapacity_def, Finset.sum_singleton, hs0, Finset.sum_pair (by decide)]
    simp
  have hcap1 : cutCapacity (threeCycleNetwork a b c) {1} = b := by
    rw [cutCapacity_def, Finset.sum_singleton, hs1, Finset.sum_pair (by decide)]
    simp
  have hcap2 : cutCapacity (threeCycleNetwork a b c) {2} = c := by
    rw [cutCapacity_def, Finset.sum_singleton, hs2, Finset.sum_pair (by decide)]
    simp
  have hle : cutSetBound (threeCycleNetwork a b c) (by decide) ≤ (min a (min b c) : ℝ) := by
    have ha : cutSetBound (threeCycleNetwork a b c) (by decide) ≤ (a : ℝ) := by
      have hb := cutSetBound_le_cutCapacity (threeCycleNetwork a b c) (by decide)
        (Finset.singleton_nonempty (0 : Fin 3)) (by decide)
      rwa [hcap0] at hb
    have hb : cutSetBound (threeCycleNetwork a b c) (by decide) ≤ (b : ℝ) := by
      have hbd := cutSetBound_le_cutCapacity (threeCycleNetwork a b c) (by decide)
        (Finset.singleton_nonempty (1 : Fin 3)) (by decide)
      rwa [hcap1] at hbd
    have hc : cutSetBound (threeCycleNetwork a b c) (by decide) ≤ (c : ℝ) := by
      have hbd := cutSetBound_le_cutCapacity (threeCycleNetwork a b c) (by decide)
        (Finset.singleton_nonempty (2 : Fin 3)) (by decide)
      rwa [hcap2] at hbd
    exact le_min ha (le_min hb hc)
  have hge : (min a (min b c) : ℝ) ≤ cutSetBound (threeCycleNetwork a b c) (by decide) := by
    rw [le_cutSetBound_iff]
    intro S hne hnu
    have hnat : min a (min b c) ≤ cutCapacity (threeCycleNetwork a b c) S := by
      have hsingle : ∀ u v : Fin 3, u ∈ S → v ∉ S →
          (threeCycleNetwork a b c).bw u v ≤ cutCapacity (threeCycleNetwork a b c) S := by
        intro u v hu hv
        rw [cutCapacity_def]
        have h1 : (threeCycleNetwork a b c).bw u v ≤
            ∑ j ∈ Finset.univ \ S, (threeCycleNetwork a b c).bw u j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
        have h2 : (∑ j ∈ Finset.univ \ S, (threeCycleNetwork a b c).bw u j) ≤
            ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, (threeCycleNetwork a b c).bw i j :=
          Finset.single_le_sum (f := fun i ↦ ∑ j ∈ Finset.univ \ S,
            (threeCycleNetwork a b c).bw i j) (fun _ _ ↦ Nat.zero_le _) hu
        exact h1.trans h2
      by_cases h01 : (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∉ S
      · have hle_cap := hsingle 0 1 h01.1 h01.2
        have hbw01 : (threeCycleNetwork a b c).bw 0 1 = a := by simp
        rw [hbw01] at hle_cap
        exact (min_le_left a (min b c)).trans hle_cap
      · by_cases h12 : (1 : Fin 3) ∈ S ∧ (2 : Fin 3) ∉ S
        · have hle_cap := hsingle 1 2 h12.1 h12.2
          have hbw12 : (threeCycleNetwork a b c).bw 1 2 = b := by simp
          rw [hbw12] at hle_cap
          exact ((min_le_right a (min b c)).trans (min_le_left b c)).trans hle_cap
        · by_cases h20 : (2 : Fin 3) ∈ S ∧ (0 : Fin 3) ∉ S
          · have hle_cap := hsingle 2 0 h20.1 h20.2
            have hbw20 : (threeCycleNetwork a b c).bw 2 0 = c := by simp
            rw [hbw20] at hle_cap
            exact ((min_le_right a (min b c)).trans (min_le_right b c)).trans hle_cap
          · exfalso
            obtain ⟨x, hx⟩ := hne
            have h0 : (0 : Fin 3) ∈ S := by
              fin_cases x
              · exact hx
              · by_contra h0
                exact h20 ⟨by tauto, h0⟩
              · by_contra h0
                exact h20 ⟨hx, h0⟩
            have h1 : (1 : Fin 3) ∈ S := by
              by_contra h1
              exact h01 ⟨h0, h1⟩
            have h2 : (2 : Fin 3) ∈ S := by
              by_contra h2
              exact h12 ⟨h1, h2⟩
            apply hnu
            ext y
            fin_cases y <;> simp [h0, h1, h2]
    exact_mod_cast hnat
  exact le_antisymm hle hge

private lemma threeCycleNetwork_le_lpLowerBound_of_weights (a b c : ℕ)
    (w0 w1 w2 : ℝ) (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (ha : w0 + w1 + 2 * w2 ≤ a) (hb : 2 * w0 + w1 + w2 ≤ b)
    (hc : w0 + 2 * w1 + w2 ≤ c) :
    w0 + w1 + w2 ≤ lpLowerBound (threeCycleNetwork a b c) := by
  let w : Fin 3 → ℝ := ![w0, w1, w2]
  have hw_nonneg : ∀ r : Fin 3, 0 ≤ w r := fun r ↦ by fin_cases r <;> assumption
  have hbw : ∀ i j : Fin 3,
      (∑ r : Fin 3, w r * ((cyclePathMACBC 3 (by omega) r).toNetwork.bw i j : ℝ)) ≤
      ((threeCycleNetwork a b c).bw i j : ℝ) := by
    intro i j
    rw [Fin.sum_univ_three]
    simp_rw [cyclePathMACBC_bw]
    fin_cases i <;> fin_cases j <;> simp [w] <;> linarith
  have hlp := le_lpLowerBound_of_family (N := threeCycleNetwork a b c) (by decide)
    (cyclePathMACBC 3 (by omega)) w hw_nonneg hbw
  rwa [Fin.sum_univ_three] at hlp

private lemma totalBw_threeCycleNetwork (a b c : ℕ) :
    (threeCycleNetwork a b c).totalBw = a + b + c := by
  rw [Network.totalBw_def, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp [threeCycleNetwork_bw, add_assoc]

/-- When `((a + b + c) / 4) < min a (min b c)` on `threeCycleNetwork a b c`, the LP lower bound
equals `(a + b + c) / 4`. -/
theorem lpLowerBound_threeCycleNetwork_of_gt (a b c : ℕ)
    (h : ((a : ℝ) + b + c) / 4 < (min a (min b c) : ℝ)) :
    lpLowerBound (threeCycleNetwork a b c) = ((a : ℝ) + b + c) / 4 := by
  have hmin_a : (min (a : ℝ) (min (b : ℝ) (c : ℝ))) ≤ a := min_le_left _ _
  have hmin_b : (min (a : ℝ) (min (b : ℝ) (c : ℝ))) ≤ b :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hmin_c : (min (a : ℝ) (min (b : ℝ) (c : ℝ))) ≤ c :=
    (min_le_right _ _).trans (min_le_right _ _)
  set w0 : ℝ := (3 * (b : ℝ) - a - c) / 4
  set w1 : ℝ := (3 * (c : ℝ) - a - b) / 4
  set w2 : ℝ := (3 * (a : ℝ) - b - c) / 4
  have hge := threeCycleNetwork_le_lpLowerBound_of_weights a b c w0 w1 w2
    (by dsimp only [w0]; linarith) (by dsimp only [w1]; linarith) (by dsimp only [w2]; linarith)
    (by dsimp only [w0, w1, w2]; linarith) (by dsimp only [w0, w1, w2]; linarith)
    (by dsimp only [w0, w1, w2]; linarith)
  have hsum : w0 + w1 + w2 = ((a : ℝ) + b + c) / 4 := by
    dsimp only [w0, w1, w2]
    ring
  rw [hsum] at hge
  have hle := lpLowerBound_le_totalBw_div (threeCycleNetwork a b c) (by decide)
  rw [totalBw_threeCycleNetwork, Fintype.card_fin] at hle
  push_cast at hle
  have hle' : lpLowerBound (threeCycleNetwork a b c) ≤ ((a : ℝ) + b + c) / 4 := by
    linarith
  exact le_antisymm hle' hge

/-- **Theorem 6 (Part 1)**: When `min a (min b c) ≤ (a + b + c) / 4`, the maximum All-Reduce
computation rate of `threeCycleNetwork a b c` equals `min a (min b c)`. -/
theorem threeCycleNetwork_rate_eq_of_le (a b c : ℕ)
    (h : (min a (min b c) : ℝ) ≤ ((a : ℝ) + b + c) / 4)
    (F : Type*) [Field F] [Finite F] :
    maxComputationRate (threeCycleNetwork a b c) F = (min a (min b c) : ℝ) := by
  have hupper : maxComputationRate (threeCycleNetwork a b c) F ≤ (min a (min b c) : ℝ) := by
    rw [← cutSetBound_threeCycleNetwork a b c]
    exact maxComputationRate_le_cutSetBound (threeCycleNetwork a b c) (by decide) F
  have hlp : (min a (min b c) : ℝ) ≤ lpLowerBound (threeCycleNetwork a b c) := by
    rcases le_total a b with hab | hba
    · rcases le_total a c with hac | hca
      · have hmin : (min a (min b c) : ℝ) = (a : ℝ) := by
          exact_mod_cast (by omega : min a (min b c) = a)
        rw [hmin] at h ⊢
        let w0 : ℝ := min (a : ℝ) ((b : ℝ) - a)
        let w1 : ℝ := (a : ℝ) - w0
        have hw0_nonneg : 0 ≤ w0 := le_min (Nat.cast_nonneg a)
          (sub_nonneg.mpr (Nat.cast_le.mpr hab))
        have hw1_nonneg : 0 ≤ w1 := sub_nonneg.mpr (min_le_left _ _)
        have hsum : w0 + w1 + 0 = (a : ℝ) := by
          dsimp only [w1]
          ring
        have hb_le : 2 * w0 + w1 + 0 ≤ (b : ℝ) := by
          have hw0_r : w0 ≤ (b : ℝ) - a := min_le_right _ _
          dsimp only [w1]
          linarith
        have hc_le : w0 + 2 * w1 + 0 ≤ (c : ℝ) := by
          rcases le_total (a : ℝ) ((b : ℝ) - a) with hcmp | hcmp
          · have hw0_eq : w0 = (a : ℝ) := min_eq_left hcmp
            have hac' : (a : ℝ) ≤ c := Nat.cast_le.mpr hac
            dsimp only [w1]
            rw [hw0_eq]
            linarith
          · have hw0_eq : w0 = (b : ℝ) - a := min_eq_right hcmp
            dsimp only [w1]
            rw [hw0_eq]
            linarith
        rw [← hsum]
        exact threeCycleNetwork_le_lpLowerBound_of_weights a b c w0 w1 0
          hw0_nonneg hw1_nonneg le_rfl (by linarith) hb_le hc_le
      · have hmin : (min a (min b c) : ℝ) = (c : ℝ) := by
          exact_mod_cast (by omega : min a (min b c) = c)
        rw [hmin] at h ⊢
        let w0 : ℝ := min (c : ℝ) ((a : ℝ) - c)
        let w1 : ℝ := (c : ℝ) - w0
        have hw0_nonneg : 0 ≤ w0 := le_min (Nat.cast_nonneg c)
          (sub_nonneg.mpr (Nat.cast_le.mpr hca))
        have hw1_nonneg : 0 ≤ w1 := sub_nonneg.mpr (min_le_left _ _)
        have hsum : w1 + 0 + w0 = (c : ℝ) := by
          dsimp only [w1]
          ring
        have ha_le : w1 + 0 + 2 * w0 ≤ (a : ℝ) := by
          have hw0_r : w0 ≤ (a : ℝ) - c := min_le_right _ _
          dsimp only [w1]
          linarith
        have hb_le : 2 * w1 + 0 + w0 ≤ (b : ℝ) := by
          rcases le_total (c : ℝ) ((a : ℝ) - c) with hcmp | hcmp
          · have hw0_eq : w0 = (c : ℝ) := min_eq_left hcmp
            have hcb' : (c : ℝ) ≤ b := Nat.cast_le.mpr (hca.trans hab)
            dsimp only [w1]
            rw [hw0_eq]
            linarith
          · have hw0_eq : w0 = (a : ℝ) - c := min_eq_right hcmp
            dsimp only [w1]
            rw [hw0_eq]
            linarith
        rw [← hsum]
        exact threeCycleNetwork_le_lpLowerBound_of_weights a b c w1 0 w0
          hw1_nonneg le_rfl hw0_nonneg ha_le hb_le (by linarith)
    · rcases le_total b c with hbc | hcb
      · have hmin : (min a (min b c) : ℝ) = (b : ℝ) := by
          exact_mod_cast (by omega : min a (min b c) = b)
        rw [hmin] at h ⊢
        let w0 : ℝ := min (b : ℝ) ((c : ℝ) - b)
        let w1 : ℝ := (b : ℝ) - w0
        have hw0_nonneg : 0 ≤ w0 := le_min (Nat.cast_nonneg b)
          (sub_nonneg.mpr (Nat.cast_le.mpr hbc))
        have hw1_nonneg : 0 ≤ w1 := sub_nonneg.mpr (min_le_left _ _)
        have hsum : 0 + w0 + w1 = (b : ℝ) := by
          dsimp only [w1]
          ring
        have hc_le : 0 + 2 * w0 + w1 ≤ (c : ℝ) := by
          have hw0_r : w0 ≤ (c : ℝ) - b := min_le_right _ _
          dsimp only [w1]
          linarith
        have ha_le : 0 + w0 + 2 * w1 ≤ (a : ℝ) := by
          rcases le_total (b : ℝ) ((c : ℝ) - b) with hcmp | hcmp
          · have hw0_eq : w0 = (b : ℝ) := min_eq_left hcmp
            have hba' : (b : ℝ) ≤ a := Nat.cast_le.mpr hba
            dsimp only [w1]
            rw [hw0_eq]
            linarith
          · have hw0_eq : w0 = (c : ℝ) - b := min_eq_right hcmp
            dsimp only [w1]
            rw [hw0_eq]
            linarith
        rw [← hsum]
        exact threeCycleNetwork_le_lpLowerBound_of_weights a b c 0 w0 w1
          le_rfl hw0_nonneg hw1_nonneg ha_le (by linarith) hc_le
      · have hmin : (min a (min b c) : ℝ) = (c : ℝ) := by
          exact_mod_cast (by omega : min a (min b c) = c)
        rw [hmin] at h ⊢
        let w0 : ℝ := min (c : ℝ) ((a : ℝ) - c)
        let w1 : ℝ := (c : ℝ) - w0
        have hw0_nonneg : 0 ≤ w0 := le_min (Nat.cast_nonneg c)
          (sub_nonneg.mpr (Nat.cast_le.mpr (hcb.trans hba)))
        have hw1_nonneg : 0 ≤ w1 := sub_nonneg.mpr (min_le_left _ _)
        have hsum : w1 + 0 + w0 = (c : ℝ) := by
          dsimp only [w1]
          ring
        have ha_le : w1 + 0 + 2 * w0 ≤ (a : ℝ) := by
          have hw0_r : w0 ≤ (a : ℝ) - c := min_le_right _ _
          dsimp only [w1]
          linarith
        have hb_le : 2 * w1 + 0 + w0 ≤ (b : ℝ) := by
          rcases le_total (c : ℝ) ((a : ℝ) - c) with hcmp | hcmp
          · have hw0_eq : w0 = (c : ℝ) := min_eq_left hcmp
            have hcb' : (c : ℝ) ≤ b := Nat.cast_le.mpr hcb
            dsimp only [w1]
            rw [hw0_eq]
            linarith
          · have hw0_eq : w0 = (a : ℝ) - c := min_eq_right hcmp
            dsimp only [w1]
            rw [hw0_eq]
            linarith
        rw [← hsum]
        exact threeCycleNetwork_le_lpLowerBound_of_weights a b c w1 0 w0
          hw1_nonneg le_rfl hw0_nonneg ha_le hb_le (by linarith)
  have hlower : (min a (min b c) : ℝ) ≤ maxComputationRate (threeCycleNetwork a b c) F :=
    hlp.trans (lpLowerBound_le_maxComputationRate (threeCycleNetwork a b c) (by decide) F)
  exact le_antisymm hupper hlower

/-- **Theorem 6 (Part 2)**: When `(a + b + c) / 4 < min a (min b c)`, the maximum All-Reduce
computation rate of `threeCycleNetwork a b c` satisfies
`(a + b + c) / 4 ≤ R^* ≤ min a (min b c)`. -/
theorem threeCycleNetwork_rate_bounds_of_gt (a b c : ℕ)
    (h : ((a : ℝ) + b + c) / 4 < (min a (min b c) : ℝ))
    (F : Type*) [Field F] [Finite F] :
    ((a : ℝ) + b + c) / 4 ≤ maxComputationRate (threeCycleNetwork a b c) F ∧
      maxComputationRate (threeCycleNetwork a b c) F ≤ (min a (min b c) : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [← lpLowerBound_threeCycleNetwork_of_gt a b c h]
    exact lpLowerBound_le_maxComputationRate (threeCycleNetwork a b c) (by decide) F
  · rw [← cutSetBound_threeCycleNetwork a b c]
    exact maxComputationRate_le_cutSetBound (threeCycleNetwork a b c) (by decide) F

end Papers.arxiv_2602_22482
