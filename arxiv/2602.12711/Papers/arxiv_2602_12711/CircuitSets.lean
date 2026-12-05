module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitatsu Tomita, Tomohiro I, "Another Way to
   Lower the Bound for Distinct Squares", arXiv:2602.12711, https://arxiv.org/abs/2602.12711.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Lex
public import Papers.arxiv_2602_12711.Rauzy
public import Papers.arxiv_2602_12711.Words

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Rotate
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Lyndon Circuit Sets `CS_w(z)` and Quantitative Bounds for `arXiv:2602.12711`

This module formalizes the core structural lemmas from Section 3 of Eitatsu Tomita and Tomohiro I,
*"Another Way to Lower the Bound for Distinct Squares"* (`arXiv:2602.12711`):

- **Lemma `lemma:conjm_reduce`** (`conjPowers_pred_subset_factors`, `main.tex:281-288`):
  `[z]_m ⊆ Fac_w` implies `[z]_{m-1} ⊆ Fac_w` for `m > 0`.
- **Lemma `lemma:conjm_circuit`** (`exists_circuit_conjPowers`, `main.tex:289-299`):
  `[z]_m ⊆ Fac_w` (`m > 0`) produces a directed circuit in `Γ_w(m - 1)` with arc set `[z]_m`,
  which is an elementary directed cycle whenever `m ≥ |z|` and ensures
  `1 ≤ (rauzyGraph w (m - 1)).cyclomaticNumber` for every `m > 0`.
- **Definition `def:cs`** (`circuitSet`, `main.tex:307-311`): `CS_w(z)` as the finite set of
  elementary directed circuits in `Γ_w` with arc set `[z]_m` for some `m ≥ |z|`.
- **Lemma `lemma:independent_cycle_set`** (`circuitSet_pairwiseDisjoint`,
  `card_unionCircuitSet_eq_sum`, `linearIndependent_unionCircuitSet`, `main.tex:318-343`)
  and **Lemma `lemma:size_union_cs`** (`card_unionCircuitSet_le`, `main.tex:346-348`), plus
  the per-order upper bound `card_unionCircuitSetAtOrder_le`.
- **Lemma `lemma:sqs_cs`** (`card_squaresWithRoot_eq`, `card_circuitSet_ge`, `main.tex:352-390`):
  exact cardinality `|SQ_w(z)| = |z|(r - 1) + s` and lower bound
  `|CS_w(z)| ≥ 2|z|(r - 1) + s + 1`.
-/

public section

open Set Graph

namespace Papers.arxiv_2602_12711

section ConjPowersCircuits

variable {α : Type*} [LinearOrder α]

/-- **Lemma `lemma:conjm_reduce` (`main.tex:281-288`)**: if `[z]_m ⊆ Fac_w` for `z ∈ Lyn_w`,
then `[z]_{m-1} ⊆ Fac_w` (stated for all `m : ℕ`, generalizing `m > 0`). -/
theorem conjPowers_pred_subset_factors {w z : List α} (hz : z ∈ lyndonFactors w) (m : ℕ)
    (hsub : conjPowers z m ⊆ factors w) :
    conjPowers z (m - 1) ⊆ factors w := by
  intro u hu
  obtain ⟨x, hx, rfl⟩ := mem_conjPowers_iff.mp hu
  have hz_lyn : IsLyndon z := (mem_lyndonFactors_iff.mp hz).2
  have hx_ne : x ≠ [] := List.ne_nil_of_length_pos
    (by rw [length_eq_of_mem_conjClass hx]; exact hz_lyn.length_pos)
  have hpref : fracPow x (m - 1) <+: fracPow x m := fracPow_isPrefix_of_le hx_ne (Nat.sub_le m 1)
  have hmem : fracPow x m ∈ factors w := hsub (mem_conjPowers_iff.mpr ⟨x, hx, rfl⟩)
  exact isInfix_trans_mem_factors hpref.isInfix hmem

/-- Iterated form of `lemma:conjm_reduce`: `[z]_m ⊆ Fac_w` implies `[z]_k ⊆ Fac_w` for all
`k ≤ m`. -/
theorem conjPowers_subset_factors_of_le {w z : List α} (hz : z ∈ lyndonFactors w) {k m : ℕ}
    (hkm : k ≤ m) (hsub : conjPowers z m ⊆ factors w) :
    conjPowers z k ⊆ factors w := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; exact hsub
  | succ m ih =>
    by_cases hle : k ≤ m
    · exact ih hle (conjPowers_pred_subset_factors hz (m + 1) hsub)
    · have hkm_eq : k = m + 1 := by omega
      subst hkm_eq; exact hsub

omit [LinearOrder α] in
private theorem rotate_ne_nil {z : List α} (hz : z ≠ []) (i : ℕ) : z.rotate i ≠ [] := by
  intro h0
  exact hz (List.length_eq_zero_iff.mp (by simpa using congrArg List.length h0))

private theorem walk_followsOrientation_copy {V E : Type*} {G : Graph V E} {o : G.Orientation}
    {x y x' y' : V} (p : G.Walk x y) (hx : x = x') (hy : y = y') :
    (p.copy hx hy).FollowsOrientation o ↔ p.FollowsOrientation o := by
  subst hx hy; simp

private theorem conjLink {w z : List α} (hz : IsLyndon z) {m : ℕ} (hm : 0 < m)
    (hsub : conjPowers z m ⊆ factors w) (i : ℕ) :
    (rauzyGraph w (m - 1)).IsLink
      (fracPow (z.rotate i) m)
      (fracPow (z.rotate i) (m - 1))
      (fracPow (z.rotate (i + 1)) (m - 1)) := by
  rw [rauzyGraph_isLink_iff]
  have hne : z.rotate i ≠ [] := rotate_ne_nil hz.ne_nil i
  have ha_mem : fracPow (z.rotate i) m ∈ conjPowers z m :=
    mem_conjPowers_iff.mpr ⟨z.rotate i, rotate_mem_conjClass hz.ne_nil i, rfl⟩
  have ha_len : (fracPow (z.rotate i) m).length = (m - 1) + 1 := by
    rw [length_fracPow hne]; omega
  refine ⟨mem_factorsLen_iff.mpr ⟨hsub ha_mem, ha_len⟩, Or.inl ⟨?_, ?_⟩⟩
  · exact (fracPow_dropLast hne m).symm
  · rw [fracPow_tail hne hm, List.rotate_rotate]

/-- Recursive walk of `k` directed steps along the conjugates of `z` in `Γ_w(m - 1)`. -/
private def conjWalkAux {w z : List α} (hz : IsLyndon z) {m : ℕ} (hm : 0 < m)
    (hsub : conjPowers z m ⊆ factors w) :
    ∀ (k i : ℕ),
      (rauzyGraph w (m - 1)).Walk
        (fracPow (z.rotate i) (m - 1))
        (fracPow (z.rotate (i + k)) (m - 1))
  | 0, i => .nil
  | k + 1, i =>
    .cons (fracPow (z.rotate i) m) (conjLink hz hm hsub i)
      ((conjWalkAux hz hm hsub k (i + 1)).copy rfl (by ring_nf))

private theorem conjWalkAux_follows {w z : List α} (hz : IsLyndon z) {m : ℕ} (hm : 0 < m)
    (hsub : conjPowers z m ⊆ factors w) (k i : ℕ) :
    (conjWalkAux hz hm hsub k i).FollowsOrientation (rauzyOrientation w (m - 1)) := by
  induction k generalizing i with
  | zero => exact Graph.Walk.followsOrientation_nil _
  | succ k ih =>
    rw [conjWalkAux, Graph.Walk.followsOrientation_cons]
    have hne : z.rotate i ≠ [] := rotate_ne_nil hz.ne_nil i
    refine ⟨?_, ?_, ?_⟩
    · simp only [rauzyOrientation_tail]
      exact fracPow_dropLast hne m
    · simp only [rauzyOrientation_head]
      rw [fracPow_tail hne hm, List.rotate_rotate]
    · exact (walk_followsOrientation_copy _ _ _).mpr (ih (i + 1))

private theorem conjWalkAux_edges {w z : List α} (hz : IsLyndon z) {m : ℕ} (hm : 0 < m)
    (hsub : conjPowers z m ⊆ factors w) (k i : ℕ) :
    (conjWalkAux hz hm hsub k i).edges =
      (List.range k).map fun j ↦ fracPow (z.rotate (i + j)) m := by
  induction k generalizing i with
  | zero => simp [conjWalkAux]
  | succ k ih =>
    rw [conjWalkAux, Graph.Walk.edges_cons, Graph.Walk.edges_copy, ih (i + 1),
      List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    congr 1
    refine List.map_congr_left fun j _ ↦ ?_
    simp only [Function.comp_apply]
    congr 2
    omega

private theorem conjWalkAux_support {w z : List α} (hz : IsLyndon z) {m : ℕ} (hm : 0 < m)
    (hsub : conjPowers z m ⊆ factors w) (k i : ℕ) :
    (conjWalkAux hz hm hsub k i).support =
      (List.range (k + 1)).map fun j ↦ fracPow (z.rotate (i + j)) (m - 1) := by
  induction k generalizing i with
  | zero => simp [conjWalkAux]
  | succ k ih =>
    rw [conjWalkAux, Graph.Walk.support_cons, Graph.Walk.support_copy, ih (i + 1)]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    rw [Nat.add_zero]
    congr 1
    refine List.map_congr_left fun j _ ↦ ?_
    simp only [Function.comp_apply]
    congr 2
    omega

/-- The canonical closed directed walk `(x_1^{m/|z|}, ..., x_{|z|}^{m/|z|})` in `Γ_w(m - 1)`
constructed in `lemma:conjm_circuit` (`main.tex:293-298`). -/
def conjCircuitWalk {w z : List α} (hz : IsLyndon z) {m : ℕ} (hm : 0 < m)
    (hsub : conjPowers z m ⊆ factors w) :
    (rauzyGraph w (m - 1)).Walk (fracPow z (m - 1)) (fracPow z (m - 1)) :=
  (conjWalkAux hz hm hsub z.length 0).copy
    (by rw [List.rotate_zero])
    (by rw [Nat.zero_add, List.rotate_length])

theorem conjCircuitWalk_follows {w z : List α} (hz : IsLyndon z) {m : ℕ} (hm : 0 < m)
    (hsub : conjPowers z m ⊆ factors w) :
    (conjCircuitWalk hz hm hsub).FollowsOrientation (rauzyOrientation w (m - 1)) := by
  rw [conjCircuitWalk]
  exact (walk_followsOrientation_copy _ _ _).mpr (conjWalkAux_follows hz hm hsub z.length 0)

theorem conjCircuitWalk_edges {w z : List α} (hz : IsLyndon z) {m : ℕ} (hm : 0 < m)
    (hsub : conjPowers z m ⊆ factors w) :
    (conjCircuitWalk hz hm hsub).edges =
      (List.range z.length).map fun j ↦ fracPow (z.rotate j) m := by
  rw [conjCircuitWalk, Graph.Walk.edges_copy, conjWalkAux_edges]
  simp only [Nat.zero_add]

theorem conjCircuitWalk_arcSet {w z : List α} (hz : IsLyndon z) {m : ℕ} (hm : 0 < m)
    (hsub : conjPowers z m ⊆ factors w) :
    {e | e ∈ (conjCircuitWalk hz hm hsub).edges} = (conjPowers z m : Set (List α)) := by
  ext e
  simp only [Set.mem_ofPred_eq, conjCircuitWalk_edges, List.mem_map, List.mem_range,
    Finset.mem_coe, mem_conjPowers_iff, mem_conjClass_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨z.rotate j, ⟨j, hj, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j, hj, rfl⟩

/-- **Lemma `lemma:conjm_circuit` (`main.tex:289-299`)**: for any word `w`, `z ∈ Lyn_w`, and
`m > 0` with `[z]_m ⊆ Fac_w`, the Rauzy graph `Γ_w(m - 1)` contains a directed circuit whose arc
set is `[z]_m`. -/
theorem exists_circuit_conjPowers {w z : List α} (hz : z ∈ lyndonFactors w) {m : ℕ} (hm : 0 < m)
    (hsub : conjPowers z m ⊆ factors w) :
    ∃ (v : List α) (p : (rauzyGraph w (m - 1)).Walk v v),
      p ≠ .nil ∧ p.FollowsOrientation (rauzyOrientation w (m - 1)) ∧
        {e | e ∈ p.edges} = (conjPowers z m : Set (List α)) := by
  have hz_lyn : IsLyndon z := (mem_lyndonFactors_iff.mp hz).2
  refine ⟨fracPow z (m - 1), conjCircuitWalk hz_lyn hm hsub, ?_,
    conjCircuitWalk_follows hz_lyn hm hsub, conjCircuitWalk_arcSet hz_lyn hm hsub⟩
  intro hnil
  have hlen := congrArg Graph.Walk.length hnil
  have hedges := congrArg List.length (conjCircuitWalk_edges hz_lyn hm hsub)
  rw [Graph.Walk.length_edges, List.length_map, List.length_range] at hedges
  rw [Graph.Walk.length_nil] at hlen
  have := hz_lyn.length_pos
  omega

/-- Whenever `[z]_m ⊆ Fac_w` for `z ∈ Lyn_w` and `m > 0`, the Rauzy graph `Γ_w(m - 1)` has
cyclomatic number at least `1`. -/
theorem one_le_cyclomaticNumber_rauzyGraph_of_conjPowers {w z : List α} (hz : z ∈ lyndonFactors w)
    {m : ℕ} (hm : 0 < m) (hsub : conjPowers z m ⊆ factors w) :
    1 ≤ (rauzyGraph w (m - 1)).cyclomaticNumber := by
  have hz_lyn : IsLyndon z := (mem_lyndonFactors_iff.mp hz).2
  let c : ClosedWalk (rauzyGraph w (m - 1)) := ⟨fracPow z (m - 1), conjCircuitWalk hz_lyn hm hsub⟩
  have hne : cycleVector (rauzyOrientation w (m - 1)) ℚ c ≠ 0 := by
    intro h0
    have ha_mem : fracPow z m ∈ (conjCircuitWalk hz_lyn hm hsub).edges := by
      rw [conjCircuitWalk_edges, List.mem_map]
      exact ⟨0, List.mem_range.mpr hz_lyn.length_pos, by rw [List.rotate_zero]⟩
    have ha_edge : fracPow z m ∈ E(rauzyGraph w (m - 1)) :=
      (conjCircuitWalk hz_lyn hm hsub).edges_subset_edgeSet ha_mem
    have hval := congrArg (fun f : E(rauzyGraph w (m - 1)) →₀ ℚ ↦ f ⟨fracPow z m, ha_edge⟩) h0
    rw [cycleVector_eq_walkChain,
      (rauzyOrientation w (m - 1)).walkChain_apply_of_followsOrientation ℚ
      (conjCircuitWalk_follows hz_lyn hm hsub), Finsupp.zero_apply,
      Nat.cast_eq_zero, @List.count_eq_zero _ instBEqOfDecidableEq _] at hval
    exact hval ha_mem
  have hli : IsIndependentCycleSet (rauzyOrientation w (m - 1)) ℚ (fun _ : Fin 1 ↦ c) := by
    rw [isIndependentCycleSet_iff, Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_one] at hg
    rw [Fin.eq_zero i]
    exact (smul_eq_zero.mp hg).resolve_right hne
  simpa [Fintype.card_fin] using
    card_le_cyclomaticNumber_of_isIndependentCycleSet (rauzyOrientation w (m - 1)) ℚ hli

/-- When `m ≥ |z|`, the circuit `conjCircuitWalk` is an elementary cycle (`Walk.IsCycle`)
(cf. Remark at `main.tex:303-305`). -/
theorem conjCircuitWalk_isCycle {w z : List α} (hz : IsLyndon z) {m : ℕ} (hm : z.length ≤ m)
    (hsub : conjPowers z m ⊆ factors w) :
    (conjCircuitWalk hz (lt_of_lt_of_le hz.length_pos hm) hsub).IsCycle := by
  have hm0 : 0 < m := lt_of_lt_of_le hz.length_pos hm
  rw [Graph.Walk.isCycle_def]
  refine ⟨?_, ?_, ?_⟩
  · intro hnil
    have hlen := congrArg Graph.Walk.length hnil
    have hedges := congrArg List.length (conjCircuitWalk_edges hz hm0 hsub)
    rw [Graph.Walk.length_edges, List.length_map, List.length_range] at hedges
    rw [Graph.Walk.length_nil] at hlen
    have := hz.length_pos
    omega
  · rw [conjCircuitWalk_edges, List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj hij
    rw [List.mem_range] at hi hj
    have htake := congrArg (List.take z.length) hij
    have hni : z.rotate i ≠ [] := rotate_ne_nil hz.ne_nil i
    have hnj : z.rotate j ≠ [] := rotate_ne_nil hz.ne_nil j
    rw [fracPow_take hni hm, fracPow_take hnj hm] at htake
    have hli : (z.rotate i).length = z.length := List.length_rotate z i
    have hlj : (z.rotate j).length = z.length := List.length_rotate z j
    rw [← hli, fracPow_length, hli, ← hlj, fracPow_length] at htake
    exact rotate_inj_of_isPrimitive hz.isPrimitive hi hj htake
  · have hsupp : (conjCircuitWalk hz hm0 hsub).support =
        (List.range (z.length + 1)).map fun j ↦ fracPow (z.rotate j) (m - 1) := by
      rw [conjCircuitWalk, Graph.Walk.support_copy, conjWalkAux_support]
      simp only [Nat.zero_add]
    rw [hsupp, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map,
      List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj hij
    rw [List.mem_range] at hi hj
    simp only [Function.comp_apply] at hij
    have hrot_eq : z.rotate (i + 1) = z.rotate (j + 1) := by
      by_cases hgt : z.length < m
      · have hle : z.length ≤ m - 1 := by omega
        have htake := congrArg (List.take z.length) hij
        have hni : z.rotate (i + 1) ≠ [] := rotate_ne_nil hz.ne_nil (i + 1)
        have hnj : z.rotate (j + 1) ≠ [] := rotate_ne_nil hz.ne_nil (j + 1)
        rw [fracPow_take hni hle, fracPow_take hnj hle] at htake
        have hli : (z.rotate (i + 1)).length = z.length := List.length_rotate z (i + 1)
        have hlj : (z.rotate (j + 1)).length = z.length := List.length_rotate z (j + 1)
        rw [← hli, fracPow_length, hli, ← hlj, fracPow_length] at htake
        exact htake
      · have hmeq : m = z.length := by omega
        set x₁ := z.rotate (i + 1)
        set x₂ := z.rotate (j + 1)
        have hx₁_ne : x₁ ≠ [] := rotate_ne_nil hz.ne_nil (i + 1)
        have hx₂_ne : x₂ ≠ [] := rotate_ne_nil hz.ne_nil (j + 1)
        have hd₁ : fracPow x₁ (m - 1) = x₁.dropLast := by
          rw [← fracPow_dropLast hx₁_ne m, hmeq, ← List.length_rotate z (i + 1), fracPow_length]
        have hd₂ : fracPow x₂ (m - 1) = x₂.dropLast := by
          rw [← fracPow_dropLast hx₂_ne m, hmeq, ← List.length_rotate z (j + 1), fracPow_length]
        rw [hd₁, hd₂] at hij
        have hperm : x₁.Perm x₂ :=
          (List.rotate_perm z (i + 1)).trans (List.rotate_perm z (j + 1)).symm
        have hs₁ : x₁.dropLast ++ [x₁.getLast hx₁_ne] = x₁ := List.dropLast_append_getLast hx₁_ne
        have hs₂ : x₂.dropLast ++ [x₂.getLast hx₂_ne] = x₂ := List.dropLast_append_getLast hx₂_ne
        rw [← hs₁, ← hs₂, hij] at hperm
        have hlast_perm : [x₁.getLast hx₁_ne].Perm [x₂.getLast hx₂_ne] :=
          (List.perm_append_left_iff _).mp hperm
        have hlast_eq : x₁.getLast hx₁_ne = x₂.getLast hx₂_ne := by
          simpa using hlast_perm
        rw [← hs₁, ← hs₂, hij, hlast_eq]
    have hmod_eq : (i + 1) % z.length = (j + 1) % z.length := by
      rw [← List.rotate_mod z (i + 1), ← List.rotate_mod z (j + 1)] at hrot_eq
      exact rotate_inj_of_isPrimitive hz.isPrimitive
        (Nat.mod_lt _ hz.length_pos) (Nat.mod_lt _ hz.length_pos) hrot_eq
    have hi_le : i + 1 ≤ z.length := by omega
    have hj_le : j + 1 ≤ z.length := by omega
    rcases lt_or_eq_of_le hi_le with hi_lt | hi_eq <;>
      rcases lt_or_eq_of_le hj_le with hj_lt | hj_eq
    · rw [Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hmod_eq; omega
    · rw [Nat.mod_eq_of_lt hi_lt, hj_eq, Nat.mod_self] at hmod_eq; omega
    · rw [hi_eq, Nat.mod_self, Nat.mod_eq_of_lt hj_lt] at hmod_eq; omega
    · omega

/-- The elementary directed circuit in `Γ_w(m - 1)` with arc set `[z]_m` (`m ≥ |z|`). -/
def conjOrderCircuit {w z : List α} (hz : IsLyndon z) {m : ℕ} (hm : z.length ≤ m)
    (hsub : conjPowers z m ⊆ factors w) :
    DirectedCycle (rauzyGraph w (m - 1)) (rauzyOrientation w (m - 1)) where
  start := fracPow z (m - 1)
  walk := conjCircuitWalk hz (lt_of_lt_of_le hz.length_pos hm) hsub
  isCycle := conjCircuitWalk_isCycle hz hm hsub
  follows := conjCircuitWalk_follows hz (lt_of_lt_of_le hz.length_pos hm) hsub

/-- Lifting a `DirectedCycle` from `Γ_w(ℓ)` to `Γ_w`. -/
def liftOrderDirectedCycle {w : List α} {ℓ : ℕ}
    (c : DirectedCycle (rauzyGraph w ℓ) (rauzyOrientation w ℓ)) :
    DirectedCycle (fullRauzyGraph w) (fullRauzyOrientation w) where
  start := c.start
  walk := c.walk.mapLe (rauzyGraph_le_fullRauzyGraph w ℓ)
  isCycle := by
    rw [Graph.Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · intro hnil
      have hlen := congrArg Graph.Walk.length hnil
      rw [Graph.Walk.length_mapLe, Graph.Walk.length_nil] at hlen
      have := c.isCycle.length_pos
      omega
    · rw [Graph.Walk.edges_mapLe_eq_edges]
      exact (Graph.Walk.isTrail_def _).mp c.isCycle.isTrail
    · rw [Graph.Walk.support_mapLe_eq_support]
      exact c.isCycle.support_tail_nodup
  follows := by
    have hgen : ∀ {x y : List α} (p : (rauzyGraph w ℓ).Walk x y),
        p.FollowsOrientation (rauzyOrientation w ℓ) →
        (p.mapLe (rauzyGraph_le_fullRauzyGraph w ℓ)).FollowsOrientation
          (fullRauzyOrientation w) := by
      intro x y p hp
      induction p with
      | nil => rw [Graph.Walk.mapLe_nil]; exact Graph.Walk.followsOrientation_nil _
      | cons e h q ih =>
        obtain ⟨ht, hh, hq⟩ := (Graph.Walk.followsOrientation_cons h q).mp hp
        rw [Graph.Walk.mapLe_cons, Graph.Walk.followsOrientation_cons]
        exact ⟨by simpa using ht, by simpa using hh, ih hq⟩
    exact hgen c.walk c.follows

/-- The canonical elementary directed circuit in `Γ_w` with arc set `[z]_m` (`m ≥ |z|`). -/
def conjElementaryCircuit {w z : List α} (hz : IsLyndon z) {m : ℕ} (hm : z.length ≤ m)
    (hsub : conjPowers z m ⊆ factors w) :
    ElementaryCircuit (fullRauzyGraph w) (fullRauzyOrientation w) :=
  ElementaryCircuit.mk (liftOrderDirectedCycle (conjOrderCircuit hz hm hsub))

theorem conjElementaryCircuit_arcSet {w z : List α} (hz : IsLyndon z) {m : ℕ} (hm : z.length ≤ m)
    (hsub : conjPowers z m ⊆ factors w) :
    (conjElementaryCircuit hz hm hsub).arcSet = (conjPowers z m : Set (List α)) := by
  rw [conjElementaryCircuit, ElementaryCircuit.arcSet_mk, DirectedCycle.arcSet_eq]
  change {e | e ∈ ((conjOrderCircuit hz hm hsub).walk.mapLe _).edges} = _
  rw [Graph.Walk.edges_mapLe_eq_edges]
  exact conjCircuitWalk_arcSet hz (lt_of_lt_of_le hz.length_pos hm) hsub

end ConjPowersCircuits

section CircuitSetDefsAndIndependence

variable {α : Type*} [LinearOrder α]

/-- Predicate for `def:cs` (`main.tex:307-311`): an elementary directed circuit `C` in `Γ_w`
belongs to `CS_w(z)` iff its arc set is `[z]_m` for some `m ≥ |z|`. -/
def IsInCircuitSet (w z : List α)
    (C : ElementaryCircuit (fullRauzyGraph w) (fullRauzyOrientation w)) : Prop :=
  ∃ m : ℕ, z.length ≤ m ∧ C.arcSet = (conjPowers z m : Set (List α))

theorem isInCircuitSet_iff {w z : List α}
    {C : ElementaryCircuit (fullRauzyGraph w) (fullRauzyOrientation w)} :
    IsInCircuitSet w z C ↔ ∃ m : ℕ, z.length ≤ m ∧ C.arcSet = (conjPowers z m : Set (List α)) :=
  Iff.rfl

private theorem conjPowers_subset_factors_of_arcSet {w z : List α} {m : ℕ}
    {C : ElementaryCircuit (fullRauzyGraph w) (fullRauzyOrientation w)}
    (harc : C.arcSet = (conjPowers z m : Set (List α))) :
    conjPowers z m ⊆ factors w := by
  intro u hu
  have hu_edge : u ∈ E(fullRauzyGraph w) :=
    C.arcSet_subset_edgeSet (by rw [harc]; exact Finset.mem_coe.mpr hu)
  rw [fullRauzyGraph_edgeSet] at hu_edge
  exact Finset.mem_of_mem_erase hu_edge

private theorem le_length_of_conjPowers_subset_factors {w z : List α} (hz : z ≠ []) {m : ℕ}
    (hsub : conjPowers z m ⊆ factors w) : m ≤ w.length := by
  have hmem : fracPow z m ∈ factors w :=
    hsub (mem_conjPowers_iff.mpr ⟨z, self_mem_conjClass hz, rfl⟩)
  have hlen := length_le_of_mem_factors hmem
  rwa [length_fracPow hz] at hlen

/-- **Definition `def:cs` (`main.tex:307-311`)**: `CS_w(z)` as a finite set of elementary directed
circuits in `Γ_w` (for `z ∈ Lyn_w`, matching `IsInCircuitSet w z` exactly). -/
noncomputable def circuitSet (w z : List α) :
    Finset (ElementaryCircuit (fullRauzyGraph w) (fullRauzyOrientation w)) := by
  classical
  exact if hz : IsLyndon z then
    ((Finset.Icc z.length w.length).filter
      (fun m ↦ conjPowers z m ⊆ factors w)).attach.image fun m ↦
      have hm := Finset.mem_filter.mp m.2
      conjElementaryCircuit hz (Finset.mem_Icc.mp hm.1).1 hm.2
  else ∅

theorem mem_circuitSet_iff {w z : List α} (hz : IsLyndon z)
    {C : ElementaryCircuit (fullRauzyGraph w) (fullRauzyOrientation w)} :
    C ∈ circuitSet w z ↔ IsInCircuitSet w z C := by
  classical
  simp only [circuitSet, dite_eq_left hz, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨m, ⟨⟨hm1, _⟩, hsub⟩, rfl⟩
    exact ⟨m, hm1, conjElementaryCircuit_arcSet hz hm1 hsub⟩
  · rintro ⟨m, hm1, harc⟩
    have hsub : conjPowers z m ⊆ factors w := conjPowers_subset_factors_of_arcSet harc
    have hm2 : m ≤ w.length := le_length_of_conjPowers_subset_factors hz.ne_nil hsub
    refine ⟨m, ⟨⟨hm1, hm2⟩, hsub⟩, ?_⟩
    exact ElementaryCircuit.ext_arcSet ((conjElementaryCircuit_arcSet hz hm1 hsub).trans harc.symm)

theorem card_circuitSet_eq {w z : List α} (hz : IsLyndon z) :
    (circuitSet w z).card =
      ((Finset.Icc z.length w.length).filter (fun m ↦ conjPowers z m ⊆ factors w)).card := by
  classical
  simp only [circuitSet, dite_eq_left hz]
  rw [Finset.card_image_of_injective, Finset.card_attach]
  intro m₁ m₂ heq
  have harc := congrArg ElementaryCircuit.arcSet heq
  rw [conjElementaryCircuit_arcSet, conjElementaryCircuit_arcSet] at harc
  have hm1 : fracPow z m₁.1 ∈ (conjPowers z m₂.1 : Set (List α)) := by
    rw [← harc]
    exact Finset.mem_coe.mpr (mem_conjPowers_iff.mpr ⟨z, self_mem_conjClass hz.ne_nil, rfl⟩)
  have hlen := length_eq_of_mem_conjPowers hz.ne_nil (Finset.mem_coe.mp hm1)
  rw [length_fracPow hz.ne_nil] at hlen
  exact Subtype.ext hlen

/-- The union `⋃_{z ∈ Lyn_w} CS_w(z)` of all Lyndon circuit sets in `Γ_w`. -/
noncomputable def unionCircuitSet (w : List α) :
    Finset (ElementaryCircuit (fullRauzyGraph w) (fullRauzyOrientation w)) := by
  classical
  exact (lyndonFactors w).biUnion (circuitSet w)

theorem mem_unionCircuitSet_iff {w : List α}
    {C : ElementaryCircuit (fullRauzyGraph w) (fullRauzyOrientation w)} :
    C ∈ unionCircuitSet w ↔ ∃ z ∈ lyndonFactors w, C ∈ circuitSet w z := by
  classical
  simp [unionCircuitSet]

/-- Unique assignment of `(z, m)` and the lexicographically smallest arc `z^{m/|z|}`
(`main.tex:322-327`). -/
theorem circuitSet_arcSet_unique {z₁ z₂ : List α} (hz₁ : IsLyndon z₁) (hz₂ : IsLyndon z₂)
    {m₁ m₂ : ℕ} (hm₁ : z₁.length ≤ m₁) (hm₂ : z₂.length ≤ m₂)
    (heq : fracPow z₁ m₁ = fracPow z₂ m₂) : z₁ = z₂ ∧ m₁ = m₂ := by
  have hmlen : m₁ = m₂ := by
    have h := congrArg List.length heq
    rwa [length_fracPow hz₁.ne_nil, length_fracPow hz₂.ne_nil] at h
  subst hmlen
  refine ⟨?_, rfl⟩
  by_contra hne
  exact fracPow_lyndon_ne_of_ne hz₁ hz₂ hm₁ hm₂ hne heq

/-- **Disjointness part of Lemma `lemma:independent_cycle_set` (`main.tex:328`)**:
`CS_w(z₁)` and `CS_w(z₂)` are disjoint for distinct `z₁, z₂ ∈ Lyn_w`. -/
theorem circuitSet_pairwiseDisjoint (w : List α) :
    Set.PairwiseDisjoint (lyndonFactors w : Set (List α)) (circuitSet w) := by
  intro z₁ hz₁ z₂ hz₂ hne
  change Disjoint (circuitSet w z₁) (circuitSet w z₂)
  rw [Finset.disjoint_left]
  intro C hC₁ hC₂
  have hl₁ : IsLyndon z₁ := (mem_lyndonFactors_iff.mp (Finset.mem_coe.mp hz₁)).2
  have hl₂ : IsLyndon z₂ := (mem_lyndonFactors_iff.mp (Finset.mem_coe.mp hz₂)).2
  obtain ⟨m₁, hm₁, harc₁⟩ := (mem_circuitSet_iff hl₁).mp hC₁
  obtain ⟨m₂, hm₂, harc₂⟩ := (mem_circuitSet_iff hl₂).mp hC₂
  have hset : conjPowers z₁ m₁ = conjPowers z₂ m₂ :=
    Finset.coe_injective (harc₁.symm.trans harc₂)
  have hf1_in : fracPow z₁ m₁ ∈ conjPowers z₂ m₂ := by
    rw [← hset]; exact mem_conjPowers_iff.mpr ⟨z₁, self_mem_conjClass hl₁.ne_nil, rfl⟩
  have hf2_in : fracPow z₂ m₂ ∈ conjPowers z₁ m₁ := by
    rw [hset]; exact mem_conjPowers_iff.mpr ⟨z₂, self_mem_conjClass hl₂.ne_nil, rfl⟩
  have hle1 : fracPow z₁ m₁ ≤ fracPow z₂ m₂ := fracPow_le_of_mem_conjPowers hl₁ hm₁ hf2_in
  have hle2 : fracPow z₂ m₂ ≤ fracPow z₁ m₁ := fracPow_le_of_mem_conjPowers hl₂ hm₂ hf1_in
  exact hne (circuitSet_arcSet_unique hl₁ hl₂ hm₁ hm₂ (le_antisymm hle1 hle2)).1

/-- **Counting part of Lemma `lemma:independent_cycle_set` (`main.tex:319`)**:
`|⋃_{z ∈ Lyn_w} CS_w(z)| = ∑_{z ∈ Lyn_w} |CS_w(z)|`. -/
theorem card_unionCircuitSet_eq_sum (w : List α) :
    (unionCircuitSet w).card = ∑ z ∈ lyndonFactors w, (circuitSet w z).card := by
  classical
  simpa [unionCircuitSet] using Finset.card_biUnion (circuitSet_pairwiseDisjoint w)

/-- Every circuit `C ∈ unionCircuitSet w` has a unique lexicographically smallest arc
`minArc`, with `minArc` injective on `unionCircuitSet w`. -/
private theorem exists_minArc_of_mem_unionCircuitSet {w : List α}
    {C : ElementaryCircuit (fullRauzyGraph w) (fullRauzyOrientation w)}
    (hC : C ∈ unionCircuitSet w) :
    ∃ (z : List α) (m : ℕ), z ∈ lyndonFactors w ∧ z.length ≤ m ∧
      C.arcSet = (conjPowers z m : Set (List α)) ∧
      fracPow z m ∈ C.arcSet ∧
      ∀ u ∈ C.arcSet, fracPow z m ≤ u := by
  obtain ⟨z, hz, hCz⟩ := mem_unionCircuitSet_iff.mp hC
  have hl : IsLyndon z := (mem_lyndonFactors_iff.mp hz).2
  obtain ⟨m, hm, harc⟩ := (mem_circuitSet_iff hl).mp hCz
  refine ⟨z, m, hz, hm, harc, ?_, ?_⟩
  · rw [harc]
    exact Finset.mem_coe.mpr (mem_conjPowers_iff.mpr ⟨z, self_mem_conjClass hl.ne_nil, rfl⟩)
  · intro u hu
    rw [harc] at hu
    exact fracPow_le_of_mem_conjPowers hl hm (Finset.mem_coe.mp hu)

/-- **Linear-independence part of Lemma `lemma:independent_cycle_set` (`main.tex:319-343`)**:
the cycle-vectors of all circuits in `⋃_{z ∈ Lyn_w} CS_w(z)` are linearly independent over any
ring `R`. -/
theorem linearIndependent_unionCircuitSet (w : List α) (R : Type*) [Ring R] :
    LinearIndependent R fun C : unionCircuitSet w ↦ C.1.cycleVector R := by
  classical
  choose zof mof hzof hmof harcof hmin_mem hmin_le using
    fun C : unionCircuitSet w ↦ exists_minArc_of_mem_unionCircuitSet C.2
  let minArc : unionCircuitSet w → List α := fun C ↦ fracPow (zof C) (mof C)
  have hmin_inj : Function.Injective minArc := by
    intro C₁ C₂ heq
    have hl₁ : IsLyndon (zof C₁) := (mem_lyndonFactors_iff.mp (hzof C₁)).2
    have hl₂ : IsLyndon (zof C₂) := (mem_lyndonFactors_iff.mp (hzof C₂)).2
    obtain ⟨hz_eq, hm_eq⟩ := circuitSet_arcSet_unique hl₁ hl₂ (hmof C₁) (hmof C₂) heq
    apply Subtype.ext
    apply ElementaryCircuit.ext_arcSet
    rw [harcof C₁, harcof C₂, hz_eq, hm_eq]
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  by_contra hnot
  push Not at hnot
  let t : Finset (unionCircuitSet w) := Finset.univ.filter fun C ↦ c C ≠ 0
  have ht : t.Nonempty := by
    obtain ⟨C, hC⟩ := hnot
    exact ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC⟩⟩
  obtain ⟨C₀, hC₀_mem, hC₀_min⟩ := Finset.exists_min_image t minArc ht
  have he₀_edge : minArc C₀ ∈ E(fullRauzyGraph w) := by
    have hsub : conjPowers (zof C₀) (mof C₀) ⊆ factors w :=
      conjPowers_subset_factors_of_arcSet (harcof C₀)
    have hl₀ : IsLyndon (zof C₀) := (mem_lyndonFactors_iff.mp (hzof C₀)).2
    have hfac : minArc C₀ ∈ factors w :=
      hsub (mem_conjPowers_iff.mpr ⟨zof C₀, self_mem_conjClass hl₀.ne_nil, rfl⟩)
    have hne : minArc C₀ ≠ [] := List.ne_nil_of_length_pos (by
      rw [length_fracPow hl₀.ne_nil]; exact lt_of_lt_of_le hl₀.length_pos (hmof C₀))
    rw [fullRauzyGraph_edgeSet]
    exact Finset.mem_erase.mpr ⟨hne, hfac⟩
  let e₀ : E(fullRauzyGraph w) := ⟨minArc C₀, he₀_edge⟩
  have heval := congrArg (fun f : E(fullRauzyGraph w) →₀ R ↦ f e₀) hsum
  rw [Finsupp.zero_apply, Finset.sum_apply'] at heval
  have hsingle : (∑ C : unionCircuitSet w, (c C • C.1.cycleVector R) e₀) = c C₀ := by
    rw [Finset.sum_eq_single C₀]
    · rw [Finsupp.smul_apply, smul_eq_mul,
        C₀.1.cycleVector_apply_of_mem R (hmin_mem C₀), mul_one]
    · intro C _ hne
      by_cases hCt : C ∈ t
      · have hlt : minArc C₀ < minArc C :=
          lt_of_le_of_ne (hC₀_min C hCt) (fun h ↦ hne (hmin_inj h).symm)
        have hnot_in : e₀.1 ∉ C.1.arcSet := fun hin ↦
          not_lt_of_ge (hmin_le C _ hin) hlt
        rw [Finsupp.smul_apply, smul_eq_mul,
          C.1.cycleVector_apply_of_notMem R hnot_in, mul_zero]
      · have hc0 : c C = 0 := by
          simpa [t] using hCt
        simp [hc0]
    · intro hnot_u; exact absurd (Finset.mem_univ C₀) hnot_u
  rw [hsingle] at heval
  exact (Finset.mem_filter.mp hC₀_mem).2 heval

/-- **Lemma `lemma:independent_cycle_set` (walk-family form)**: choosing a cycle representative for
each circuit in `⋃_{z ∈ Lyn_w} CS_w(z)` gives an `IsIndependentCycleSet` of `Γ_w`. -/
theorem exists_independentCycleSet_unionCircuitSet (w : List α) (R : Type*) [Ring R] :
    ∃ rep : unionCircuitSet w → ClosedWalk (fullRauzyGraph w),
      (∀ C, (rep C).2.IsCycle ∧ (rep C).2.FollowsOrientation (fullRauzyOrientation w) ∧
        {e | e ∈ (rep C).2.edges} = C.1.arcSet) ∧
      IsIndependentCycleSet (fullRauzyOrientation w) R rep := by
  have hex : ∀ C : unionCircuitSet w,
      ∃ c : DirectedCycle (fullRauzyGraph w) (fullRauzyOrientation w),
        ElementaryCircuit.mk c = C.1 := fun C ↦ C.1.exists_rep
  choose d hd using hex
  refine ⟨fun C ↦ ⟨(d C).start, (d C).walk⟩, fun C ↦ ⟨(d C).isCycle, (d C).follows, ?_⟩, ?_⟩
  · rw [← hd C, ElementaryCircuit.arcSet_mk, DirectedCycle.arcSet_eq]
  · have hvec : (fun C : unionCircuitSet w ↦
        cycleVector (fullRauzyOrientation w) R ⟨(d C).start, (d C).walk⟩) =
        (fun C : unionCircuitSet w ↦ C.1.cycleVector R) := by
      ext C e : 2
      rw [← hd C, ElementaryCircuit.cycleVector_mk, cycleVector_eq_walkChain]
    rw [isIndependentCycleSet_iff, hvec]
    exact linearIndependent_unionCircuitSet w R

/-- **Lemma `lemma:size_union_cs` (`main.tex:346-348`)**:
`|⋃_{z ∈ Lyn_w} CS_w(z)| ≤ |w|`. -/
theorem card_unionCircuitSet_le (w : List α) : (unionCircuitSet w).card ≤ w.length := by
  obtain ⟨rep, _, hli⟩ := exists_independentCycleSet_unionCircuitSet w ℚ
  have hle := card_le_cyclomaticNumber_of_isIndependentCycleSet (fullRauzyOrientation w) ℚ hli
  rwa [Fintype.card_coe, fullRauzyGraph_cyclomaticNumber] at hle

/-- The order `ℓ` of the Rauzy graph `Γ_w(ℓ)` containing a circuit `C ∈ unionCircuitSet w`
(i.e. `m - 1`, where all arcs of `C` have length `m`). -/
noncomputable def circuitOrder (w : List α)
    (C : ElementaryCircuit (fullRauzyGraph w) (fullRauzyOrientation w)) : ℕ := by
  classical
  exact if hC : C ∈ unionCircuitSet w then
    (exists_minArc_of_mem_unionCircuitSet hC).choose_spec.choose - 1
  else 0

theorem circuitOrder_eq_of_arcSet {w z : List α} (hz : z ∈ lyndonFactors w) {m : ℕ}
    (hm : z.length ≤ m) {C : ElementaryCircuit (fullRauzyGraph w) (fullRauzyOrientation w)}
    (harc : C.arcSet = (conjPowers z m : Set (List α))) :
    circuitOrder w C = m - 1 := by
  classical
  have hl : IsLyndon z := (mem_lyndonFactors_iff.mp hz).2
  have hC : C ∈ unionCircuitSet w :=
    mem_unionCircuitSet_iff.mpr ⟨z, hz, (mem_circuitSet_iff hl).mpr ⟨m, hm, harc⟩⟩
  simp only [circuitOrder, dite_eq_left hC]
  set z' := (exists_minArc_of_mem_unionCircuitSet hC).choose
  set m' := (exists_minArc_of_mem_unionCircuitSet hC).choose_spec.choose
  have hspec := (exists_minArc_of_mem_unionCircuitSet hC).choose_spec.choose_spec
  have hl' : IsLyndon z' := (mem_lyndonFactors_iff.mp hspec.1).2
  have hset : conjPowers z' m' = conjPowers z m :=
    Finset.coe_injective (hspec.2.2.1.symm.trans harc)
  have hmem : fracPow z' m' ∈ conjPowers z m := by
    rw [← hset]; exact mem_conjPowers_iff.mpr ⟨z', self_mem_conjClass hl'.ne_nil, rfl⟩
  have hlen := length_eq_of_mem_conjPowers hl.ne_nil hmem
  rw [length_fracPow hl'.ne_nil] at hlen
  rw [hlen]

theorem circuitOrder_lt_length {w : List α}
    {C : ElementaryCircuit (fullRauzyGraph w) (fullRauzyOrientation w)}
    (hC : C ∈ unionCircuitSet w) : circuitOrder w C < w.length := by
  obtain ⟨z, m, hz, hm, harc, _, _⟩ := exists_minArc_of_mem_unionCircuitSet hC
  have hl : IsLyndon z := (mem_lyndonFactors_iff.mp hz).2
  have hsub : conjPowers z m ⊆ factors w := conjPowers_subset_factors_of_arcSet harc
  have hm_le : m ≤ w.length := le_length_of_conjPowers_subset_factors hl.ne_nil hsub
  have hm_pos : 0 < m := lt_of_lt_of_le hl.length_pos hm
  rw [circuitOrder_eq_of_arcSet hz hm harc]
  omega

/-- The circuits in `⋃_{z ∈ Lyn_w} CS_w(z)` lying in `Γ_w(ℓ)`. -/
noncomputable def unionCircuitSetAtOrder (w : List α) (ℓ : ℕ) :
    Finset (ElementaryCircuit (fullRauzyGraph w) (fullRauzyOrientation w)) := by
  classical
  exact (unionCircuitSet w).filter fun C ↦ circuitOrder w C = ℓ

theorem mem_unionCircuitSetAtOrder_iff {w : List α} {ℓ : ℕ}
    {C : ElementaryCircuit (fullRauzyGraph w) (fullRauzyOrientation w)} :
    C ∈ unionCircuitSetAtOrder w ℓ ↔ C ∈ unionCircuitSet w ∧ circuitOrder w C = ℓ := by
  classical
  simp [unionCircuitSetAtOrder]

/-- Every order-`ℓ` slice of `⋃_{z ∈ Lyn_w} CS_w(z)` has cardinality at most the cyclomatic
number of `Γ_w(ℓ)`. -/
theorem card_unionCircuitSetAtOrder_le (w : List α) (ℓ : ℕ) :
    (unionCircuitSetAtOrder w ℓ).card ≤ (rauzyGraph w ℓ).cyclomaticNumber := by
  classical
  have hrep : ∀ C : unionCircuitSetAtOrder w ℓ,
      ∃ (z : List α) (hz : IsLyndon z) (hm : z.length ≤ ℓ + 1)
        (hsub : conjPowers z (ℓ + 1) ⊆ factors w),
        C.1 = conjElementaryCircuit hz hm hsub := by
    intro C
    have hC_mem : C.1 ∈ unionCircuitSet w := (Finset.mem_filter.mp C.2).1
    have hC_ord : circuitOrder w C.1 = ℓ := (Finset.mem_filter.mp C.2).2
    obtain ⟨z, m, hz, hm, harc, _, _⟩ := exists_minArc_of_mem_unionCircuitSet hC_mem
    have hl : IsLyndon z := (mem_lyndonFactors_iff.mp hz).2
    have hm_pos : 0 < m := lt_of_lt_of_le hl.length_pos hm
    have hm_eq : m = ℓ + 1 := by
      have h1 := circuitOrder_eq_of_arcSet hz hm harc
      omega
    subst hm_eq
    have hsub : conjPowers z (ℓ + 1) ⊆ factors w := conjPowers_subset_factors_of_arcSet harc
    exact ⟨z, hl, hm, hsub, ElementaryCircuit.ext_arcSet
      (harc.trans (conjElementaryCircuit_arcSet hl hm hsub).symm)⟩
  choose zof hlof hmof hsubof heqof using hrep
  let rep : unionCircuitSetAtOrder w ℓ → ClosedWalk (rauzyGraph w ℓ) := fun C ↦
    let d := conjOrderCircuit (hlof C) (hmof C) (hsubof C)
    ⟨d.start, d.walk⟩
  have hli_full : LinearIndependent ℚ fun C : unionCircuitSetAtOrder w ℓ ↦ C.1.cycleVector ℚ := by
    let emb : unionCircuitSetAtOrder w ℓ → unionCircuitSet w :=
      fun C ↦ ⟨C.1, (Finset.mem_filter.mp C.2).1⟩
    have hemb : Function.Injective emb := fun _ _ h ↦
      Subtype.ext (congrArg (Subtype.val : unionCircuitSet w → _) h)
    exact (linearIndependent_unionCircuitSet w ℚ).comp emb hemb
  have hli_ord : IsIndependentCycleSet (rauzyOrientation w ℓ) ℚ rep := by
    rw [isIndependentCycleSet_iff, Fintype.linearIndependent_iff]
    intro c hsum
    have hsum_full : (∑ C : unionCircuitSetAtOrder w ℓ, c C • C.1.cycleVector ℚ) = 0 := by
      ext e
      rw [Finsupp.zero_apply, Finset.sum_apply']
      by_cases he : e.1 ∈ E(rauzyGraph w ℓ)
      · have heval := congrArg (fun f : E(rauzyGraph w ℓ) →₀ ℚ ↦ f ⟨e.1, he⟩) hsum
        rw [Finsupp.zero_apply, Finset.sum_apply'] at heval
        rw [← heval]
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
        congr 1
        have h1 : C.1.cycleVector ℚ e =
            if e.1 ∈ (conjPowers (zof C) (ℓ + 1) : Set (List α)) then 1 else 0 := by
          by_cases hin : e.1 ∈ C.1.arcSet
          · rw [C.1.cycleVector_apply_of_mem ℚ hin]
            have hin' : e.1 ∈ (conjPowers (zof C) (ℓ + 1) : Set (List α)) := by
              rwa [heqof C, conjElementaryCircuit_arcSet] at hin
            simp [hin']
          · rw [C.1.cycleVector_apply_of_notMem ℚ hin]
            have hin' : e.1 ∉ (conjPowers (zof C) (ℓ + 1) : Set (List α)) := by
              rwa [heqof C, conjElementaryCircuit_arcSet] at hin
            simp [hin']
        have h2 : cycleVector (rauzyOrientation w ℓ) ℚ (rep C) ⟨e.1, he⟩ =
            if e.1 ∈ (conjPowers (zof C) (ℓ + 1) : Set (List α)) then 1 else 0 := by
          rw [cycleVector_eq_walkChain]
          change (rauzyOrientation w ℓ).walkChain ℚ
            (conjOrderCircuit (hlof C) (hmof C) (hsubof C)).walk ⟨e.1, he⟩ = _
          rw [(rauzyOrientation w ℓ).walkChain_apply_of_followsOrientation_of_isTrail ℚ
            (conjOrderCircuit (hlof C) (hmof C) (hsubof C)).follows
            (conjOrderCircuit (hlof C) (hmof C) (hsubof C)).isCycle.isTrail]
          have harc_eq :
              {u | u ∈ (conjOrderCircuit (hlof C) (hmof C) (hsubof C)).walk.edges} =
                (conjPowers (zof C) (ℓ + 1) : Set (List α)) :=
            conjCircuitWalk_arcSet (hlof C) (Nat.succ_pos ℓ) (hsubof C)
          have hiff : e.1 ∈ (conjOrderCircuit (hlof C) (hmof C) (hsubof C)).walk.edges ↔
              e.1 ∈ (conjPowers (zof C) (ℓ + 1) : Set (List α)) :=
            Set.ext_iff.mp harc_eq e.1
          simp only [hiff]
        rw [h1, h2]
      · refine Finset.sum_eq_zero fun C _ ↦ ?_
        have hnot : e.1 ∉ C.1.arcSet := fun hin ↦ by
          rw [heqof C, conjElementaryCircuit_arcSet] at hin
          have hmem_cp : e.1 ∈ conjPowers (zof C) (ℓ + 1) := Finset.mem_coe.mp hin
          have hfac : e.1 ∈ factors w := hsubof C hmem_cp
          have hlen : e.1.length = ℓ + 1 := length_eq_of_mem_conjPowers (hlof C).ne_nil hmem_cp
          exact he (by rw [rauzyGraph_edgeSet]; exact mem_factorsLen_iff.mpr ⟨hfac, hlen⟩)
        rw [Finsupp.smul_apply, smul_eq_mul, C.1.cycleVector_apply_of_notMem ℚ hnot, mul_zero]
    exact Fintype.linearIndependent_iff.mp hli_full c hsum_full
  have hcard := card_le_cyclomaticNumber_of_isIndependentCycleSet (rauzyOrientation w ℓ) ℚ hli_ord
  simpa [Fintype.card_coe] using hcard

end CircuitSetDefsAndIndependence

section LemmaSqsCs

variable {α : Type*} [LinearOrder α]

/-- The maximum half-exponent `r = max { i ≥ 1 | ∃ x ∈ [z], x^{2i} ∈ SQ_w(z) }`
(`main.tex:360`). -/
noncomputable def maxSquareHalfMult (w z : List α) : ℕ := by
  classical
  exact if h : (squaresWithRoot w z).Nonempty then
    ((squaresWithRoot w z).image fun s ↦ s.length / (2 * z.length)).max' (h.image _)
  else 0

/-- The count `s = |{ x ∈ [z] | x^{2r} ∈ SQ_w(z) }|` (`main.tex:361`). -/
noncomputable def maxMultRootCount (w z : List α) : ℕ := by
  classical
  exact ((conjClass z).filter fun x ↦
    wordPow x (2 * maxSquareHalfMult w z) ∈ squaresWithRoot w z).card

/-- For any Lyndon word `z`, the count `s = maxMultRootCount w z` is at most `|z|`. -/
theorem maxMultRootCount_le_length {w z : List α} (hz : IsLyndon z) :
    maxMultRootCount w z ≤ z.length := by
  classical
  calc maxMultRootCount w z
      ≤ (conjClass z).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = z.length := card_conjClass_of_isPrimitive hz.isPrimitive

private theorem maxSquareHalfMult_spec {w z : List α} (hz : z ∈ lyndonFactors w)
    (hne : (squaresWithRoot w z).Nonempty) :
    1 ≤ maxSquareHalfMult w z ∧
    (∃ x ∈ conjClass z, wordPow x (2 * maxSquareHalfMult w z) ∈ squaresWithRoot w z) ∧
    (∀ x ∈ conjClass z, ∀ i : ℕ, 1 ≤ i → wordPow x (2 * i) ∈ squaresWithRoot w z →
      i ≤ maxSquareHalfMult w z) := by
  classical
  have hl : IsLyndon z := (mem_lyndonFactors_iff.mp hz).2
  have hzpos : 0 < z.length := hl.length_pos
  have hdef : maxSquareHalfMult w z =
      ((squaresWithRoot w z).image fun s ↦ s.length / (2 * z.length)).max' (hne.image _) := by
    simp [maxSquareHalfMult, dite_eq_left hne]
  have hmem_max : maxSquareHalfMult w z ∈
      (squaresWithRoot w z).image (fun s ↦ s.length / (2 * z.length)) := by
    rw [hdef]; exact Finset.max'_mem _ _
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := Finset.mem_image.mp hmem_max
  obtain ⟨_, x₀, hx₀, r₀, hr₀, hs₀_pow⟩ := mem_squaresWithRoot_iff.mp hs₀_mem
  have hx₀_len : x₀.length = z.length := length_eq_of_mem_conjClass hx₀
  have hs₀_len : s₀.length = 2 * r₀ * z.length := by
    rw [hs₀_pow, length_wordPow, hx₀_len]
  have hr₀_eq : s₀.length / (2 * z.length) = r₀ := by
    rw [hs₀_len, show 2 * r₀ * z.length = r₀ * (2 * z.length) by ring,
      Nat.mul_div_cancel _ (by omega)]
  have hrmax : maxSquareHalfMult w z = r₀ := hs₀_eq.symm.trans hr₀_eq
  refine ⟨hrmax ▸ hr₀, ⟨x₀, hx₀, by rw [hrmax, ← hs₀_pow]; exact hs₀_mem⟩, ?_⟩
  intro x hx i hi hmem
  have hx_len : x.length = z.length := length_eq_of_mem_conjClass hx
  have hdiv : (wordPow x (2 * i)).length / (2 * z.length) = i := by
    rw [length_wordPow, hx_len, show 2 * i * z.length = i * (2 * z.length) by ring,
      Nat.mul_div_cancel _ (by omega)]
  rw [← hdiv, hdef]
  exact Finset.le_max' ((squaresWithRoot w z).image fun s ↦ s.length / (2 * z.length))
    ((wordPow x (2 * i)).length / (2 * z.length))
    (Finset.mem_image.mpr ⟨wordPow x (2 * i), hmem, rfl⟩)

/-- **First part of Lemma `lemma:sqs_cs` (`main.tex:355`)**:
`|SQ_w(z)| = |z| * (r - 1) + s`. -/
theorem card_squaresWithRoot_eq {w z : List α} (hz : z ∈ lyndonFactors w)
    (hpos : 1 ≤ (squaresWithRoot w z).card) :
    (squaresWithRoot w z).card =
      z.length * (maxSquareHalfMult w z - 1) + maxMultRootCount w z := by
  classical
  have hl : IsLyndon z := (mem_lyndonFactors_iff.mp hz).2
  have hne : (squaresWithRoot w z).Nonempty := Finset.card_pos.mp hpos
  obtain ⟨hr1, ⟨x₀, hx₀, hx₀_mem⟩, hrmax⟩ := maxSquareHalfMult_spec hz hne
  set r := maxSquareHalfMult w z
  let topSet : Finset (List α) :=
    ((conjClass z).filter fun x ↦ wordPow x (2 * r) ∈ squaresWithRoot w z).image
      fun x ↦ wordPow x (2 * r)
  let lowerSet : Finset (List α) :=
    ((conjClass z) ×ˢ (Finset.Ico 1 r)).image fun p ↦ wordPow p.1 (2 * p.2)
  have hdisj : Disjoint lowerSet topSet := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    obtain ⟨⟨x₁, d⟩, hxd, rfl⟩ := Finset.mem_image.mp hs1
    obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_image.mp hs2
    have hlen := congrArg List.length heq
    rw [length_wordPow, length_wordPow,
      length_eq_of_mem_conjClass (Finset.mem_product.mp hxd).1,
      length_eq_of_mem_conjClass (Finset.mem_filter.mp hx₂).1] at hlen
    have hd_lt : d < r := (Finset.mem_Ico.mp (Finset.mem_product.mp hxd).2).2
    have := hl.length_pos
    nlinarith
  have hunion : squaresWithRoot w z = lowerSet ∪ topSet := by
    ext s
    rw [Finset.mem_union]
    constructor
    · intro hs
      obtain ⟨_, x, hx, d, hd1, rfl⟩ := mem_squaresWithRoot_iff.mp hs
      have hd_le : d ≤ r := hrmax x hx d hd1 hs
      rcases lt_or_eq_of_le hd_le with hd_lt | rfl
      · exact Or.inl (Finset.mem_image.mpr
          ⟨(x, d), Finset.mem_product.mpr ⟨hx, Finset.mem_Ico.mpr ⟨hd1, hd_lt⟩⟩, rfl⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hs⟩, rfl⟩)
    · rintro (hs | hs)
      · obtain ⟨⟨x, d⟩, hxd, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨hx, hd⟩ := Finset.mem_product.mp hxd
        obtain ⟨hd1, hd_lt⟩ := Finset.mem_Ico.mp hd
        have hx_in_x0 : x ∈ conjClass x₀ := by rwa [conjClass_eq_of_mem hx₀]
        obtain ⟨δ, hδ, hrot⟩ := mem_conjClass_iff.mp hx_in_x0
        have hx₀_prim : IsPrimitive x₀ := isPrimitive_of_mem_conjClass hl.isPrimitive hx₀
        have hx₀_len : x₀.length = z.length := length_eq_of_mem_conjClass hx₀
        have hmod : δ % x₀.length + (2 * d) * x₀.length ≤ (2 * r) * x₀.length := by
          rw [Nat.mod_eq_of_lt hδ]
          have : 2 * d + 1 ≤ 2 * r := by omega
          nlinarith [hx₀_prim.length_pos]
        have hinf : wordPow x (2 * d) <:+: wordPow x₀ (2 * r) := by
          have hfp := fracPow_rotate_isInfix_wordPow hx₀_prim.ne_nil hmod
          rw [hrot] at hfp
          have hlen_x : x.length = x₀.length := by rw [← hrot, List.length_rotate]
          rwa [← hlen_x, fracPow_mul] at hfp
        have hfac : wordPow x (2 * d) ∈ factors w :=
          isInfix_trans_mem_factors hinf
            (mem_squares_iff.mp (squaresWithRoot_subset_squares w z hx₀_mem)).1
        have hsq : IsSquare (wordPow x (2 * d)) :=
          (isSquare_iff_exists_primitive _).mpr
            ⟨x, d, isPrimitive_of_mem_conjClass hl.isPrimitive hx, hd1, rfl⟩
        exact mem_squaresWithRoot_iff.mpr ⟨mem_squares_iff.mpr ⟨hfac, hsq⟩, x, hx, d, hd1, rfl⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
        exact (Finset.mem_filter.mp hx).2
  have hcard_lower : lowerSet.card = z.length * (r - 1) := by
    rw [Finset.card_image_of_injOn, Finset.card_product,
      card_conjClass_of_isPrimitive hl.isPrimitive, Nat.card_Ico]
    rintro ⟨x₁, d₁⟩ h₁ ⟨x₂, d₂⟩ h₂ heq
    rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    have hp₁ := isPrimitive_of_mem_conjClass hl.isPrimitive h₁.1
    have hp₂ := isPrimitive_of_mem_conjClass hl.isPrimitive h₂.1
    have hd₁ := (Finset.mem_Ico.mp h₁.2).1
    have hd₂ := (Finset.mem_Ico.mp h₂.2).1
    obtain ⟨hx_eq, h2_eq⟩ := primitive_root_unique hp₁ hp₂ (by omega) (by omega) heq
    exact Prod.ext hx_eq (by omega)
  have hcard_top : topSet.card = maxMultRootCount w z := by
    rw [maxMultRootCount, Finset.card_image_of_injOn]
    intro x₁ h₁ x₂ h₂ heq
    have hp₁ := isPrimitive_of_mem_conjClass hl.isPrimitive (Finset.mem_filter.mp h₁).1
    have hp₂ := isPrimitive_of_mem_conjClass hl.isPrimitive (Finset.mem_filter.mp h₂).1
    exact (primitive_root_unique hp₁ hp₂ (by omega) (by omega) heq).1
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_lower, hcard_top]

/-- Telescoping sum of differences of a strictly increasing list. -/
private theorem sum_diff_strictly_increasing (L : List ℕ) (hL : L.Pairwise (· < ·))
    (hne : L ≠ []) :
    ∑ j : Fin (L.length - 1), (L[j.1 + 1]'(by omega) - L[j.1]'(by omega)) =
    L[L.length - 1]'(by have := List.length_pos_iff.mpr hne; omega) -
      L[0]'(List.length_pos_iff.mpr hne) := by
  suffices ∀ (n : ℕ) (hn : n < L.length),
      ∑ j : Fin n, (L[j.1 + 1]'(by omega) - L[j.1]'(by omega)) =
        L[n]'hn - L[0]'(by omega) by
    exact this (L.length - 1) (by have := List.length_pos_iff.mpr hne; omega)
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega)]
    have h0n : L[0]'(by omega) ≤ L[n]'(by omega) := by
      by_cases hn0 : n = 0
      · subst hn0; exact le_rfl
      · exact le_of_lt (List.pairwise_iff_getElem.mp hL 0 n (by omega) (by omega) (by omega))
    have hns : L[n]'(by omega) ≤ L[n + 1]'hn :=
      le_of_lt (List.pairwise_iff_getElem.mp hL n (n + 1) (by omega) hn (by omega))
    omega

/-- **Second part of Lemma `lemma:sqs_cs` (`main.tex:356`)**:
`|CS_w(z)| ≥ 2 * |z| * (r - 1) + s + 1`. -/
theorem card_circuitSet_ge {w z : List α} (hz : z ∈ lyndonFactors w)
    (hpos : 1 ≤ (squaresWithRoot w z).card) :
    2 * z.length * (maxSquareHalfMult w z - 1) + maxMultRootCount w z + 1 ≤
      (circuitSet w z).card := by
  classical
  have hl : IsLyndon z := (mem_lyndonFactors_iff.mp hz).2
  have hzpos : 0 < z.length := hl.length_pos
  have hne : (squaresWithRoot w z).Nonempty := Finset.card_pos.mp hpos
  obtain ⟨hr1, ⟨x₀, hx₀, hx₀_mem⟩, _⟩ := maxSquareHalfMult_spec hz hne
  set r := maxSquareHalfMult w z
  set s := maxMultRootCount w z
  let K : Finset ℕ := (Finset.range z.length).filter fun k ↦
    wordPow (z.rotate k) (2 * r) ∈ squaresWithRoot w z
  have hK_card : K.card = s := by
    have himg : K.image (z.rotate ·) =
        (conjClass z).filter (fun x ↦ wordPow x (2 * r) ∈ squaresWithRoot w z) := by
      ext x
      simp only [Finset.mem_image, K, Finset.mem_filter, Finset.mem_range, mem_conjClass_iff]
      constructor
      · rintro ⟨k, ⟨hk, hmem⟩, rfl⟩
        exact ⟨⟨k, hk, rfl⟩, hmem⟩
      · rintro ⟨⟨k, hk, rfl⟩, hmem⟩
        exact ⟨k, ⟨hk, hmem⟩, rfl⟩
    rw [show s = ((conjClass z).filter fun x ↦
        wordPow x (2 * r) ∈ squaresWithRoot w z).card from rfl, ← himg,
      Finset.card_image_of_injOn]
    intro i hi j hj hij
    rw [Finset.mem_coe] at hi hj
    exact rotate_inj_of_isPrimitive hl.isPrimitive
      (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hij
  have hs_pos : 1 ≤ s := by
    rw [← hK_card, Finset.one_le_card]
    obtain ⟨k₀, hk₀, hrot⟩ := mem_conjClass_iff.mp hx₀
    exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk₀, by rwa [hrot]⟩⟩
  have hs_le : s ≤ z.length := by
    rw [← hK_card]
    calc K.card ≤ (Finset.range z.length).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = z.length := Finset.card_range z.length
  set L : List ℕ := K.sort (· ≤ ·)
  have hL_len : L.length = s := by rw [Finset.length_sort, hK_card]
  have hL_ne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hL_lt : L.Pairwise (· < ·) :=
    ((K.pairwise_sort (· ≤ ·)).and (K.sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2
  have hL_mem : ∀ j : Fin s, L[j.1]'(by omega) ∈ K := fun j ↦ by
    have hjL : j.1 < L.length := by omega
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (l := L) hjL)
  have hL_lt_len : ∀ j : Fin s, L[j.1]'(by omega) < z.length := fun j ↦
    Finset.mem_range.mp (Finset.mem_filter.mp (hL_mem j)).1
  let gap : Fin s → ℕ := fun j ↦
    if h : j.1 + 1 < s then
      L[j.1 + 1]'(by omega) - L[j.1]'(by omega)
    else
      L[0]'(by omega) + z.length - L[j.1]'(by omega)
  have hgap_pos : ∀ j : Fin s, 1 ≤ gap j := by
    intro j
    dsimp only [gap]
    split_ifs with h
    · have hlt := List.pairwise_iff_getElem.mp hL_lt j.1 (j.1 + 1) (by omega) (by omega) (by omega)
      omega
    · have hlt := hL_lt_len j
      omega
  have hgap_sum : ∑ j : Fin s, gap j = z.length := by
    have hs_split : (s - 1) + 1 = s := by omega
    let e : Fin ((s - 1) + 1) ≃ Fin s := finCongr hs_split
    rw [← Equiv.sum_comp e gap, Fin.sum_univ_castSucc]
    have hinit : ∑ j : Fin (s - 1), gap (e j.castSucc) =
        ∑ j : Fin (L.length - 1), (L[j.1 + 1]'(by omega) - L[j.1]'(by omega)) := by
      let e' : Fin (s - 1) ≃ Fin (L.length - 1) := finCongr (by omega)
      rw [← Equiv.sum_comp e'.symm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hval : (e (e'.symm j).castSucc).1 = j.1 := by
        simp [e, e', Fin.val_castSucc]
      dsimp only [gap]
      split_ifs with h
      · simp only [hval]
      · omega
    have hlast : gap (e (Fin.last (s - 1))) = L[0]'(by omega) + z.length - L[s - 1]'(by omega) := by
      have hnot : ¬ (s - 1) + 1 < s := by omega
      simp only [e, finCongr_apply, Fin.val_cast, Fin.val_last, gap, dite_eq_right hnot]
    rw [hinit, sum_diff_strictly_increasing L hL_lt hL_ne, hlast]
    have h0_le : L[0]'(by omega) ≤ L[L.length - 1]'(by omega) := by
      by_cases h1 : L.length - 1 = 0
      · simp [h1]
      · exact le_of_lt (List.pairwise_iff_getElem.mp hL_lt 0 (L.length - 1)
          (by omega) (by omega) (by omega))
    have hlast_lt : L[L.length - 1]'(by omega) < z.length := by
      simpa [hL_len] using hL_lt_len ⟨s - 1, by omega⟩
    have heq_idx : L[L.length - 1]'(by omega) = L[s - 1]'(by omega) := by
      congr 1; omega
    omega
  have huniv_ne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let g : ℕ := (Finset.univ.image gap).max' (huniv_ne.image _)
  have hg_mem : g ∈ Finset.univ.image gap := Finset.max'_mem _ _
  obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp hg_mem
  have hg_pos : 1 ≤ g := hj₀ ▸ hgap_pos j₀
  have hg_le_all : ∀ j : Fin s, gap j ≤ g := fun j ↦
    Finset.le_max' _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have hg_bound : g ≤ z.length - s + 1 := by
    have hsum_ge : g + (s - 1) ≤ ∑ j : Fin s, gap j := by
      have h1 : ∑ _ ∈ Finset.univ.erase j₀, (1 : ℕ) ≤
          ∑ j ∈ Finset.univ.erase j₀, gap j :=
        Finset.sum_le_sum fun j _ ↦ hgap_pos j
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin,
        smul_eq_mul, mul_one] at h1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj₀]
      omega
    omega
  set M := 2 * z.length * r - g + 1
  have hg_le_z : g ≤ z.length := by omega
  have hM_ge_z : z.length ≤ M := by
    have : 2 * z.length ≤ 2 * z.length * r := by nlinarith
    omega
  have hM_sub : conjPowers z M ⊆ factors w := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := mem_conjPowers_iff.mp hu
    obtain ⟨i, hi, rfl⟩ := mem_conjClass_iff.mp hx
    have hex_pred : ∃ k ∈ K, ∃ δ < g, (k + δ) % z.length = i := by
      by_cases hi0 : i < L[0]'(by omega)
      · refine ⟨L[s - 1]'(by omega), hL_mem ⟨s - 1, by omega⟩,
          i + z.length - L[s - 1]'(by omega), ?_, ?_⟩
        · have hgap_last : gap ⟨s - 1, by omega⟩ =
              L[0]'(by omega) + z.length - L[s - 1]'(by omega) := by
            have hnot : ¬ (s - 1) + 1 < s := by omega
            simp [gap, hnot]
          have hle_g := hg_le_all ⟨s - 1, by omega⟩
          have hlt_z : L[s - 1]'(by omega) < z.length := hL_lt_len ⟨s - 1, by omega⟩
          omega
        · have hlt_z : L[s - 1]'(by omega) < z.length := hL_lt_len ⟨s - 1, by omega⟩
          have hsum_eq : L[s - 1]'(by omega) + (i + z.length - L[s - 1]'(by omega)) =
              z.length + i := by omega
          rw [hsum_eq, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
      · push Not at hi0
        let J : Finset (Fin s) := Finset.univ.filter fun j ↦ L[j.1]'(by omega) ≤ i
        have hJ_ne : J.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩
        let jmax : Fin s := J.max' hJ_ne
        have hjmax_mem : jmax ∈ J := Finset.max'_mem J hJ_ne
        have hjmax_le : L[jmax.1]'(by omega) ≤ i := (Finset.mem_filter.mp hjmax_mem).2
        refine ⟨L[jmax.1]'(by omega), hL_mem jmax, i - L[jmax.1]'(by omega), ?_, ?_⟩
        · have hle_g := hg_le_all jmax
          by_cases hj : jmax.1 + 1 < s
          · have hgt : i < L[jmax.1 + 1]'(by omega) := by
              by_contra hle
              push Not at hle
              have hmem_succ : (⟨jmax.1 + 1, hj⟩ : Fin s) ∈ J :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
              have hle_max := Finset.le_max' J ⟨jmax.1 + 1, hj⟩ hmem_succ
              have : jmax.1 + 1 ≤ jmax.1 := hle_max
              omega
            have hgap_j : gap jmax = L[jmax.1 + 1]'(by omega) - L[jmax.1]'(by omega) := by
              simp [gap, hj]
            omega
          · have hgap_j : gap jmax = L[0]'(by omega) + z.length - L[jmax.1]'(by omega) := by
              simp [gap, hj]
            omega
        · rw [Nat.add_sub_of_le hjmax_le, Nat.mod_eq_of_lt hi]
    obtain ⟨k, hkK, δ, hδ, hmod⟩ := hex_pred
    have hrot_eq : (z.rotate k).rotate δ = z.rotate i := by
      rw [List.rotate_rotate, ← List.rotate_mod, hmod]
    have hxk_ne : z.rotate k ≠ [] := rotate_ne_nil hl.ne_nil k
    have hxk_len : (z.rotate k).length = z.length := List.length_rotate z k
    have hbound : δ % (z.rotate k).length + M ≤ (2 * r) * (z.rotate k).length := by
      have h1 : δ % (z.rotate k).length ≤ δ := Nat.mod_le δ _
      have h2 : 2 * z.length * r = 2 * r * z.length := by ring
      have h3 : g ≤ 2 * z.length * r := by nlinarith
      rw [hxk_len] at h1 ⊢
      omega
    have hinf : fracPow (z.rotate i) M <:+: wordPow (z.rotate k) (2 * r) := by
      rw [← hrot_eq]
      exact fracPow_rotate_isInfix_wordPow hxk_ne hbound
    have hpow_fac : wordPow (z.rotate k) (2 * r) ∈ factors w :=
      (mem_squares_iff.mp (squaresWithRoot_subset_squares w z (Finset.mem_filter.mp hkK).2)).1
    exact isInfix_trans_mem_factors hinf hpow_fac
  have hM_le_w : M ≤ w.length := le_length_of_conjPowers_subset_factors hl.ne_nil hM_sub
  have hicc_sub : Finset.Icc z.length M ⊆
      (Finset.Icc z.length w.length).filter (fun m ↦ conjPowers z m ⊆ factors w) := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, le_trans hm2 hM_le_w⟩,
      conjPowers_subset_factors_of_le hz hm2 hM_sub⟩
  have hcard_ge : (Finset.Icc z.length M).card ≤ (circuitSet w z).card := by
    rw [card_circuitSet_eq hl]
    exact Finset.card_le_card hicc_sub
  rw [Nat.card_Icc] at hcard_ge
  have hr_expand : 2 * z.length * (r - 1) + 2 * z.length = 2 * z.length * r := by
    have : (r - 1) + 1 = r := by omega
    nlinarith
  have hg_le_2zr : g ≤ 2 * z.length * r := by nlinarith
  omega

end LemmaSqsCs

end Papers.arxiv_2602_12711
