module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Grammar-Constrained (CFL) Reachability: Subcubic Preprocessing, Indexing Trade-offs, and
   Structured Decoding Semantics", arXiv:2602.23401, https://arxiv.org/abs/2602.23401. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23401.DynamicDyckBlockTree
public import Papers.arxiv_2602_23401.DynamicDyckDart
public import Papers.arxiv_2602_23401.DynamicDyckTreeCluster

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Regime 1 Short-Horizon Cluster Forest (`ClusterForest N`)

Implements the Regime 1 dynamic connectivity structure on `Fin N` for sparse initial graphs
`E₀.length < N * B * (5 * α(6 * N) + 6)` (`B = numBlocks N`) over horizon `≤ 4 * B + 2` updates:

- **`ClusterForest.init` & `ClusterForest.init_spec`**: degree-`≤ 3` dart expansion on
  `Fin (N + 2 * m₀)` + two-pass linear-time greedy clustering with threshold `z = M / B + 1`
  (`< 2 * B` initial active clusters of size `≤ 3 * z`, isolated dormant components `< z`,
  oriented inter-cluster edge count `pairCount`), running in strictly `O(N + m₀)` steps.
- **`ClusterForest.update` & `ClusterForest.update_spec`**: supports arbitrary single-edge
  insertions and deletions (`ConnOp N`) for `stepCount < 4 * B + 2` via dormant promotion,
  local-BFS cluster splitting (without requiring acyclicity), incremental `pairCount` updates,
  and `UnionFind` supergraph contraction on `≤ 20 * B` active clusters, in worst-case
  `O(N · α(6 * N))` steps per update with exact `O(1)` connectivity queries.
-/

namespace Papers.arxiv_2602_23401

public section

/-! ### Helper lemmas: one-edge deletion and count-symmetric double sums -/

/-- Deleting one undirected edge `{d₁, d₂}` from any connected graph leaves every vertex connected
to either `d₁` or `d₂` (no acyclicity required). -/
theorem eqvGen_delete_one_edge {α : Type*} {R R' : α → α → Prop} {d₁ d₂ : α}
    (hsub : ∀ a b, R a b → R' a b ∨ (a = d₁ ∧ b = d₂) ∨ (a = d₂ ∧ b = d₁)) :
    ∀ x y, Relation.EqvGen R x y →
      Relation.EqvGen R' x y ∨
        ((Relation.EqvGen R' x d₁ ∨ Relation.EqvGen R' x d₂) ∧
         (Relation.EqvGen R' y d₁ ∨ Relation.EqvGen R' y d₂)) := by
  intro x y h
  induction h with
  | rel a b hab =>
    rcases hsub a b hab with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (.rel a b h')
    · exact Or.inr ⟨Or.inl (.refl _), Or.inr (.refl _)⟩
    · exact Or.inr ⟨Or.inr (.refl _), Or.inl (.refl _)⟩
  | refl a => exact Or.inl (.refl a)
  | symm a b _ ih =>
    rcases ih with h' | ⟨ha, hb⟩
    · exact Or.inl (.symm _ _ h')
    · exact Or.inr ⟨hb, ha⟩
  | trans a b c _ _ ih1 ih2 =>
    rcases ih1 with h1 | ⟨ha, _⟩ <;> rcases ih2 with h2 | ⟨hb, hc⟩
    · exact Or.inl (.trans _ _ _ h1 h2)
    · refine Or.inr ⟨?_, hc⟩
      rcases hb with hb1 | hb2
      · exact Or.inl (.trans _ _ _ h1 hb1)
      · exact Or.inr (.trans _ _ _ h1 hb2)
    · refine Or.inr ⟨ha, ?_⟩
      rcases ‹Relation.EqvGen R' b d₁ ∨ Relation.EqvGen R' b d₂› with hb1 | hb2
      · exact Or.inl (.trans _ _ _ (.symm _ _ h2) hb1)
      · exact Or.inr (.trans _ _ _ (.symm _ _ h2) hb2)
    · exact Or.inr ⟨ha, hc⟩

private theorem list_countP_eq_sum_count {M : ℕ} (Q : Fin M → Bool) :
    ∀ (l : List (Fin M)),
      l.countP Q = Finset.univ.sum fun b : Fin M ↦ if Q b = true then l.count b else 0
  | [] => by simp
  | x :: xs => by
    rw [List.countP_cons, list_countP_eq_sum_count Q xs]
    have hpt : ∀ b : Fin M,
        (if Q b = true then (x :: xs).count b else 0) =
        (if Q b = true then xs.count b else 0) +
          (if b = x then (if Q x = true then 1 else 0) else 0) := by
      intro b
      by_cases hbx : b = x
      · subst hbx; cases hq : Q b <;> simp
      · have hne : x ≠ b := Ne.symm hbx
        cases hq : Q b <;> simp [hne, hbx]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Symmetry of the oriented neighbor-count double sum for any count-symmetric adjacency list. -/
theorem countP_sum_symm {M : ℕ} {adj : Fin M → List (Fin M)}
    (hsym : ∀ a b, (adj a).count b = (adj b).count a) (P Q : Fin M → Bool) :
    (Finset.univ.sum fun a : Fin M ↦ if P a = true then (adj a).countP Q else 0) =
    (Finset.univ.sum fun b : Fin M ↦ if Q b = true then (adj b).countP P else 0) := by
  have h1 : ∀ a : Fin M,
      (if P a = true then (adj a).countP Q else 0) =
      Finset.univ.sum fun b : Fin M ↦ if P a = true ∧ Q b = true then (adj a).count b else 0 := by
    intro a
    by_cases hp : P a = true
    · simp only [hp, true_and, ↓reduceIte]; exact list_countP_eq_sum_count Q (adj a)
    · simp [hp]
  have h2 : ∀ b : Fin M,
      (if Q b = true then (adj b).countP P else 0) =
      Finset.univ.sum fun a : Fin M ↦ if P a = true ∧ Q b = true then (adj b).count a else 0 := by
    intro b
    by_cases hq : Q b = true
    · simp only [hq, and_true, ↓reduceIte]; exact list_countP_eq_sum_count P (adj b)
    · simp [hq]
  simp_rw [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hsym a b]

/-- Sum of `f` over a `Nodup` list equals the filtered `Finset.univ` sum. -/
theorem sum_nodup_eq_filter_sum {M : ℕ} (f : Fin M → ℕ) (P : Fin M → Prop)
    [DecidablePred P] (l : List (Fin M)) (hnd : l.Nodup) (hmem : ∀ x, x ∈ l ↔ P x) :
    (l.map f).sum = Finset.univ.sum fun x : Fin M ↦ if P x then f x else 0 := by
  have h1 : (l.map f).sum = l.toFinset.sum f := by
    clear hmem
    induction l with
    | nil => simp
    | cons a as ih =>
      rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
      rw [List.map_cons, List.sum_cons, List.toFinset_cons,
        Finset.sum_insert (by simpa using ha), ih has]
  rw [h1, ← Finset.sum_filter]
  congr 1
  ext x
  simp [hmem x]

/-- Reference oriented live inter-cluster edge count between `c₁` and `c₂`. -/
@[expose] def refPairCount {N m₀ : ℕ}
    (chainNbrs : Fin (N + 2 * m₀) → List (Fin (N + 2 * m₀)))
    (origAlive : Fin m₀ → Bool) (clusterOf : Fin (N + 2 * m₀) → Option ℕ) (c₁ c₂ : ℕ) : ℕ :=
  Finset.univ.sum fun a : Fin (N + 2 * m₀) ↦
    if clusterOf a = some c₁ then
      (dartLiveAdj chainNbrs origAlive a).countP fun b ↦ decide (clusterOf b = some c₂)
    else 0

/-- Sum characterization of `refPairCount`. -/
theorem refPairCount_eq_sum {N m₀ : ℕ}
    (chainNbrs : Fin (N + 2 * m₀) → List (Fin (N + 2 * m₀)))
    (origAlive : Fin m₀ → Bool) (clusterOf : Fin (N + 2 * m₀) → Option ℕ) (c₁ c₂ : ℕ) :
    refPairCount chainNbrs origAlive clusterOf c₁ c₂ =
      Finset.univ.sum fun a : Fin (N + 2 * m₀) ↦
        if clusterOf a = some c₁ then
          (dartLiveAdj chainNbrs origAlive a).countP fun b ↦ decide (clusterOf b = some c₂)
        else 0 :=
  rfl

/-- Symmetry of `refPairCount` under count-symmetric `dartLiveAdj`. -/
theorem refPairCount_symm {N m₀ : ℕ} {edgeAt : Fin m₀ → Fin N × Fin N}
    (origAlive : Fin m₀ → Bool) (clusterOf : Fin (N + 2 * m₀) → Option ℕ) (c₁ c₂ : ℕ) :
    refPairCount (buildChainNbrs edgeAt).1 origAlive clusterOf c₁ c₂ =
    refPairCount (buildChainNbrs edgeAt).1 origAlive clusterOf c₂ c₁ := by
  unfold refPairCount
  have h := countP_sum_symm (dartLiveAdj_count_symm (edgeAt := edgeAt) origAlive)
    (fun a ↦ decide (clusterOf a = some c₁)) (fun b ↦ decide (clusterOf b = some c₂))
  simpa only [decide_eq_true_eq] using h

/-- Positivity characterization of `refPairCount`. -/
theorem refPairCount_pos_iff {N m₀ : ℕ}
    (chainNbrs : Fin (N + 2 * m₀) → List (Fin (N + 2 * m₀)))
    (origAlive : Fin m₀ → Bool) (clusterOf : Fin (N + 2 * m₀) → Option ℕ) (c₁ c₂ : ℕ) :
    0 < refPairCount chainNbrs origAlive clusterOf c₁ c₂ ↔
      ∃ a b : Fin (N + 2 * m₀),
        clusterOf a = some c₁ ∧ clusterOf b = some c₂ ∧
        b ∈ dartLiveAdj chainNbrs origAlive a := by
  unfold refPairCount
  rw [Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  constructor
  · rintro ⟨a, _, ha⟩
    split_ifs at ha with hca
    · obtain ⟨b, hb, hcb⟩ := List.countP_pos_iff.mp ha
      exact ⟨a, b, hca, decide_eq_true_eq.mp hcb, hb⟩
    · omega
  · rintro ⟨a, b, hca, hcb, hab⟩
    refine ⟨a, Finset.mem_univ a, ?_⟩
    simp only [hca, ↓reduceIte]
    exact List.countP_pos_iff.mpr ⟨b, hab, decide_eq_true_eq.mpr hcb⟩

/-! ### `ClusterForest N` state, invariant, and builder -/

/-- Maximum active cluster capacity `C_max = 20 * numBlocks N` over the `4 * B + 2` horizon. -/
@[expose] def clusterCap (N : ℕ) : ℕ := 20 * numBlocks N

/-- Exact value of `clusterCap N` in terms of `numBlocks N`. -/
theorem clusterCap_eq_mul (N : ℕ) : clusterCap N = 20 * numBlocks N :=
  rfl

/-- Horizon length `4 * numBlocks N + 2` of Regime 1 (`2 * B + 1` build + `2 * B + 1` replay). -/
@[expose] def clusterHorizon (N : ℕ) : ℕ := 4 * numBlocks N + 2

/-- Exact value of `clusterHorizon N` in terms of `numBlocks N`. -/
theorem clusterHorizon_eq_mul_add (N : ℕ) : clusterHorizon N = 4 * numBlocks N + 2 :=
  rfl

/-- Regime 1 dynamic connectivity structure on `Fin N` for sparse graphs over `≤ 4 * B + 2`
updates. -/
structure ClusterForest (N : ℕ) where
  /-- Number of initial edges `m₀ = E₀.length`. -/
  m₀ : ℕ
  /-- Original canonical edges indexed by `Fin m₀`. -/
  edgeAt : Fin m₀ → Fin N × Fin N
  /-- Lookup from canonical `(u, v)` to its index in `E₀`. -/
  origIdx : Fin N → Fin N → Option (Fin m₀)
  /-- Permanent degree-`≤ 2` chain adjacency on `Fin (N + 2 * m₀)`. -/
  chainNbrs : Fin (N + 2 * m₀) → List (Fin (N + 2 * m₀))
  /-- Initial BFS component ID on `Fin (N + 2 * m₀)` (used for dormant components). -/
  baseComp : Fin (N + 2 * m₀) → Fin (N + 2 * m₀)
  /-- Cluster size threshold `z = (N + 2 * m₀) / B + 1`. -/
  z : ℕ
  /-- Current canonical upper-triangular adjacency table on `Fin N`. -/
  adj : Fin N → Fin N → Bool
  /-- Surviving original edges (`true → false` monotone). -/
  origAlive : Fin m₀ → Bool
  /-- Extra canonical edges currently present beyond surviving original edges. -/
  deltaEdges : List (Fin N × Fin N)
  /-- Number of active clusters allocated so far (`< 20 * B`). -/
  numClusters : ℕ
  /-- Active cluster assignment (`none` iff vertex is in a dormant component). -/
  clusterOf : Fin (N + 2 * m₀) → Option ℕ
  /-- Vertex list of each active cluster `c < numClusters` (size `≤ 3 * z`). -/
  clusterVerts : ℕ → List (Fin (N + 2 * m₀))
  /-- Live spanning-subgraph edge list of each active cluster (size `≤ 3 * z`). -/
  clusterEdges : ℕ → List (Fin (N + 2 * m₀) × Fin (N + 2 * m₀))
  /-- Vertex list of each remaining dormant component indexed by its `baseComp` root. -/
  dormantVerts : Fin (N + 2 * m₀) → List (Fin (N + 2 * m₀))
  /-- Live spanning-subgraph edges of each remaining dormant component. -/
  dormantEdges : Fin (N + 2 * m₀) → List (Fin (N + 2 * m₀) × Fin (N + 2 * m₀))
  /-- Oriented live inter-cluster edge multiplicity `pairCount c₁ c₂` for `c₁ ≠ c₂`. -/
  pairCount : ℕ → ℕ → ℕ
  /-- Exact connectivity component table on `Fin N`. -/
  comp : Fin N → Fin N
  /-- Number of dynamic updates processed so far. -/
  stepCount : ℕ

/-- Core structural invariant of `ClusterForest N` preserved across `init` and all `update`s
while `stepCount ≤ clusterHorizon N`. -/
structure ClusterForest.Valid {N : ℕ} (cf : ClusterForest N) : Prop where
  z_pos : 1 ≤ cf.z
  z_le : cf.z ≤ 3 * N * (5 * Nat.inverseAckermann (6 * N) + 6)
  chain_eq : cf.chainNbrs = (buildChainNbrs cf.edgeAt).1
  edgeAt_can : ∀ i : Fin cf.m₀, (cf.edgeAt i).1.1 ≤ (cf.edgeAt i).2.1
  edgeAt_inj : Function.Injective cf.edgeAt
  origIdx_spec : ∀ x y i, cf.origIdx x y = some i ↔ cf.edgeAt i = (x, y)
  adj_iff : ∀ x y : Fin N, cf.adj x y = true ↔
    (∃ i : Fin cf.m₀, cf.origAlive i = true ∧ cf.edgeAt i = (x, y)) ∨ (x, y) ∈ cf.deltaEdges
  delta_disj : ∀ i : Fin cf.m₀, cf.origAlive i = true → cf.edgeAt i ∉ cf.deltaEdges
  delta_can : ∀ e ∈ cf.deltaEdges, e.1.1 ≤ e.2.1
  delta_len : cf.deltaEdges.length ≤ cf.stepCount
  delta_active : ∀ e ∈ cf.deltaEdges,
    cf.clusterOf (origVert e.1) ≠ none ∧ cf.clusterOf (origVert e.2) ≠ none
  numClusters_bound : cf.numClusters < 2 * numBlocks N + 3 * cf.stepCount
  clusterOf_lt : ∀ v c, cf.clusterOf v = some c → c < cf.numClusters
  cv_iff : ∀ c v, v ∈ cf.clusterVerts c ↔ cf.clusterOf v = some c
  cv_nd : ∀ c, (cf.clusterVerts c).Nodup
  cv_len : ∀ c, (cf.clusterVerts c).length ≤ 3 * cf.z
  ce_valid : ∀ c e, e ∈ cf.clusterEdges c →
    e.2 ∈ dartLiveAdj cf.chainNbrs cf.origAlive e.1 ∧
    cf.clusterOf e.1 = some c ∧ cf.clusterOf e.2 = some c
  ce_len : ∀ c, (cf.clusterEdges c).length ≤ 3 * cf.z
  ce_conn : ∀ c u v, u ∈ cf.clusterVerts c → v ∈ cf.clusterVerts c →
    Relation.EqvGen (fun a b ↦ (a, b) ∈ cf.clusterEdges c) u v
  dv_iff : ∀ r v, v ∈ cf.dormantVerts r ↔ cf.clusterOf v = none ∧ cf.baseComp v = r
  dv_nd : ∀ r, (cf.dormantVerts r).Nodup
  dv_len : ∀ r, (cf.dormantVerts r).length < cf.z
  de_valid : ∀ r e, e ∈ cf.dormantEdges r →
    e.2 ∈ dartLiveAdj cf.chainNbrs cf.origAlive e.1 ∧
    cf.clusterOf e.1 = none ∧ cf.baseComp e.1 = r ∧
    cf.clusterOf e.2 = none ∧ cf.baseComp e.2 = r
  de_len : ∀ r, (cf.dormantEdges r).length < cf.z
  de_conn : ∀ r u v, u ∈ cf.dormantVerts r → v ∈ cf.dormantVerts r →
    Relation.EqvGen (fun a b ↦ (a, b) ∈ cf.dormantEdges r) u v
  dormant_iso : ∀ a b, b ∈ dartLiveAdj cf.chainNbrs cf.origAlive a →
    (cf.clusterOf a = none ↔ cf.clusterOf b = none) ∧
    (cf.clusterOf a = none → cf.baseComp a = cf.baseComp b)
  pairCount_eq : ∀ c₁ c₂, c₁ ≠ c₂ →
    cf.pairCount c₁ c₂ = refPairCount cf.chainNbrs cf.origAlive cf.clusterOf c₁ c₂
  comp_ok : ∀ x y : Fin N, cf.comp x = cf.comp y ↔ AdjConn cf.adj x y

private def buildOrigIdx {N m₀ : ℕ} (edgeAt : Fin m₀ → Fin N × Fin N) :
    Fin N → Fin N → Option (Fin m₀) :=
  (List.finRange m₀).foldl
    (fun acc i ↦ let e := edgeAt i; fun x y ↦ if x = e.1 ∧ y = e.2 then some i else acc x y)
    (fun _ _ ↦ none)

private theorem buildOrigIdx_spec {N m₀ : ℕ} {edgeAt : Fin m₀ → Fin N × Fin N}
    (hinj : Function.Injective edgeAt) (x y : Fin N) (i : Fin m₀) :
    buildOrigIdx edgeAt x y = some i ↔ edgeAt i = (x, y) := by
  suffices h : ∀ (l : List (Fin m₀)) (acc : Fin N → Fin N → Option (Fin m₀)),
      (∀ j, acc x y = some j → edgeAt j = (x, y)) →
      (∀ j, j ∉ l → edgeAt j = (x, y) → acc x y = some j) →
      ((l.foldl (fun a k ↦ let e := edgeAt k
        fun p q ↦ if p = e.1 ∧ q = e.2 then some k else a p q) acc) x y = some i ↔
        edgeAt i = (x, y)) by
    exact h (List.finRange m₀) (fun _ _ ↦ none) (fun _ h0 ↦ by cases h0)
      (fun j hj ↦ absurd (List.mem_finRange j) hj)
  intro l
  induction l with
  | nil =>
    intro acc h1 h2
    exact ⟨h1 i, h2 i List.not_mem_nil⟩
  | cons k ks ih =>
    intro acc h1 h2
    rw [List.foldl_cons]
    let acc1 : Fin N → Fin N → Option (Fin m₀) :=
      fun p q ↦ if p = (edgeAt k).1 ∧ q = (edgeAt k).2 then some k else acc p q
    refine ih acc1 (fun j hj ↦ ?_) (fun j hjn hej ↦ ?_)
    · dsimp only [acc1] at hj
      split_ifs at hj with heq
      · obtain rfl := Option.some.inj hj
        exact Prod.ext heq.1.symm heq.2.symm
      · exact h1 j hj
    · dsimp only [acc1]
      by_cases heq : x = (edgeAt k).1 ∧ y = (edgeAt k).2
      · simp only [heq, and_self, ↓reduceIte]
        exact congrArg some (hinj ((Prod.ext heq.1.symm heq.2.symm).trans hej.symm))
      · simp only [heq, ↓reduceIte]
        have hjk : j ≠ k := fun h ↦ heq (h ▸ by rw [hej]; exact ⟨rfl, rfl⟩)
        exact h2 j (by simp [hjk, hjn]) hej

private def initPairCount {M : ℕ} (adj : Fin M → List (Fin M)) (clusterOf : Fin M → Option ℕ) :
    (ℕ → ℕ → ℕ) × ℕ :=
  let pc := (List.finRange M).foldl (fun acc u ↦
    match clusterOf u with
    | none => acc
    | some c₁ =>
      (adj u).foldl (fun pc' v ↦
        match clusterOf v with
        | some c₂ =>
          if c₁ ≠ c₂ then fun a b ↦ if a = c₁ ∧ b = c₂ then pc' a b + 1 else pc' a b
          else pc'
        | none => pc') acc) (fun _ _ ↦ 0)
  (pc, 4 * M)

private theorem initPairCount_spec {M : ℕ} (adj : Fin M → List (Fin M))
    (clusterOf : Fin M → Option ℕ) (c₁ c₂ : ℕ) (hne : c₁ ≠ c₂) :
    (initPairCount adj clusterOf).1 c₁ c₂ =
      Finset.univ.sum fun a : Fin M ↦
        if clusterOf a = some c₁ then
          (adj a).countP fun b ↦ decide (clusterOf b = some c₂)
        else 0 := by
  have hinner : ∀ (vs : List (Fin M)) (c : ℕ) (pc : ℕ → ℕ → ℕ),
      (vs.foldl (fun pc' v ↦
        match clusterOf v with
        | some d => if c ≠ d then fun a b ↦ if a = c ∧ b = d then pc' a b + 1 else pc' a b else pc'
        | none => pc') pc) c₁ c₂ =
        pc c₁ c₂ + (if c = c₁ then vs.countP fun b ↦ decide (clusterOf b = some c₂) else 0) := by
    intro vs
    induction vs with
    | nil => intro c pc; simp
    | cons v vs ih =>
      intro c pc
      rw [List.foldl_cons, ih]
      cases hcv : clusterOf v with
      | none =>
        dsimp only
        by_cases hc : c = c₁
        · subst hc; simp [hcv]
        · simp [hc]
      | some d =>
        dsimp only
        by_cases hcd : c = d
        · subst hcd
          simp only [ne_eq, not_true_eq_false, ↓reduceIte]
          by_cases hc : c = c₁
          · subst hc; simp [hcv, hne]
          · simp [hc]
        · simp only [ne_eq, hcd, not_false_eq_true, ↓reduceIte]
          by_cases hc : c = c₁
          · subst hc
            by_cases hd : d = c₂
            · subst hd; simp [hcv]; omega
            · simp [hcv, hd, Ne.symm hd]
          · simp [hc, Ne.symm hc]
  suffices houter : ∀ (us : List (Fin M)) (pc : ℕ → ℕ → ℕ),
      (us.foldl (fun acc u ↦
        match clusterOf u with
        | none => acc
        | some c => (adj u).foldl (fun pc' v ↦
            match clusterOf v with
            | some d =>
              if c ≠ d then fun a b ↦ if a = c ∧ b = d then pc' a b + 1 else pc' a b else pc'
            | none => pc') acc) pc) c₁ c₂ =
        pc c₁ c₂ + (us.map fun a ↦
          if clusterOf a = some c₁ then
            (adj a).countP fun b ↦ decide (clusterOf b = some c₂)
          else 0).sum by
    unfold initPairCount
    dsimp only
    rw [houter (List.finRange M) (fun _ _ ↦ 0), Nat.zero_add]
    exact sum_nodup_eq_filter_sum
      (fun a ↦ if clusterOf a = some c₁ then
        (adj a).countP fun b ↦ decide (clusterOf b = some c₂) else 0)
      (fun _ ↦ True) (List.finRange M) (List.nodup_finRange M) (fun x ↦ by simp)
      |>.trans (by simp)
  intro us
  induction us with
  | nil => intro pc; simp
  | cons u us ih =>
    intro pc
    rw [List.foldl_cons, ih]
    cases hcu : clusterOf u with
    | none => simp [hcu]
    | some c =>
      dsimp only
      rw [hinner (adj u) c pc]
      by_cases hc : c = c₁
      · subst hc; simp [hcu]; omega
      · simp [hcu, hc]

private def compFromBfs {N m₀ : ℕ} (bfsComp : Fin (N + 2 * m₀) → Fin (N + 2 * m₀)) :
    (Fin N → Fin N) × ℕ :=
  let rep := (List.finRange N).foldl
    (fun acc x ↦ let r := bfsComp (origVert x); fun w ↦ if w = r then some x else acc w)
    (fun _ ↦ none)
  (fun x ↦ (rep (bfsComp (origVert x))).getD x, 2 * N)

private theorem compFromBfs_spec {N m₀ : ℕ} (bfsComp : Fin (N + 2 * m₀) → Fin (N + 2 * m₀))
    (x y : Fin N) :
    (compFromBfs bfsComp).1 x = (compFromBfs bfsComp).1 y ↔
      bfsComp (origVert x) = bfsComp (origVert y) := by
  suffices hrep : ∀ (xs : List (Fin N)) (acc : Fin (N + 2 * m₀) → Option (Fin N)),
      (∀ w z, acc w = some z → bfsComp (origVert z) = w) →
      let res := xs.foldl
        (fun a z ↦ let r := bfsComp (origVert z); fun w ↦ if w = r then some z else a w) acc
      (∀ w z, res w = some z → bfsComp (origVert z) = w) ∧
      (∀ z ∈ xs, ∃ z', res (bfsComp (origVert z)) = some z') by
    obtain ⟨h1, h2⟩ := hrep (List.finRange N) (fun _ ↦ none) (fun _ _ h ↦ by cases h)
    unfold compFromBfs
    dsimp only
    constructor
    · intro hxy
      obtain ⟨zx, hzx⟩ := h2 x (List.mem_finRange x)
      obtain ⟨zy, hzy⟩ := h2 y (List.mem_finRange y)
      rw [hzx, hzy] at hxy
      dsimp only [Option.getD] at hxy
      have hbx := h1 _ _ hzx
      have hby := h1 _ _ hzy
      rw [hxy] at hbx
      exact hbx.symm.trans hby
    · intro hxy
      obtain ⟨z', hz'⟩ := h2 y (List.mem_finRange y)
      rw [hxy, hz']; rfl
  intro xs
  induction xs with
  | nil => intro acc h; exact ⟨h, fun _ hm ↦ by cases hm⟩
  | cons z zs ih =>
    intro acc h
    rw [List.foldl_cons]
    let acc1 : Fin (N + 2 * m₀) → Option (Fin N) :=
      fun w ↦ if w = bfsComp (origVert z) then some z else acc w
    have h1 : ∀ w u, acc1 w = some u → bfsComp (origVert u) = w := by
      intro w u hu; dsimp only [acc1] at hu
      split_ifs at hu with hw
      · obtain rfl := Option.some.inj hu; exact hw.symm
      · exact h w u hu
    obtain ⟨hr1, hr2⟩ := ih acc1 h1
    refine ⟨hr1, fun u hu ↦ ?_⟩
    rcases List.mem_cons.mp hu with rfl | htl
    · -- Either `zs` overwrites `bfsComp (origVert u)` with `some z'` or it keeps `some u`!
      have hkeep : ∀ (l : List (Fin N)) (a : Fin (N + 2 * m₀) → Option (Fin N))
          (w : Fin (N + 2 * m₀)), (∃ v, a w = some v) →
          ∃ v, (l.foldl (fun f t ↦ fun q ↦ if q = bfsComp (origVert t) then some t else f q) a) w =
            some v := by
        intro l
        induction l with
        | nil => intro _ _ h0; exact h0
        | cons t ts iht =>
          intro a w ⟨v, hv⟩
          rw [List.foldl_cons]
          refine iht _ w ?_
          by_cases hw : w = bfsComp (origVert t)
          · exact ⟨t, by simp [hw]⟩
          · exact ⟨v, by simp [hw, hv]⟩
      exact hkeep zs acc1 (bfsComp (origVert u)) ⟨u, by simp [acc1]⟩
    · exact hr2 u htl

/-- Initialize `ClusterForest N` from a canonical `Nodup` sparse edge list `E₀` in `O(N + m₀)`
steps. -/
def ClusterForest.init {N : ℕ} (E₀ : List (Fin N × Fin N)) : ClusterForest N × ℕ :=
  let m₀ := E₀.length
  let edgeAt : Fin m₀ → Fin N × Fin N := fun i ↦ E₀[i]
  let origIdx := buildOrigIdx edgeAt
  let (chainNbrs, chSteps) := buildChainNbrs edgeAt
  let M := N + 2 * m₀
  let B := numBlocks N
  let z := M / B + 1
  let adj0 := adjOfEdgeList E₀
  let liveAdj0 := dartLiveAdj chainNbrs (fun _ ↦ true)
  let decomp := clusterForestInit liveAdj0 z
  let (pc0, pcSteps) := initPairCount liveAdj0 decomp.clusterOf
  let (comp0, compSteps) := compFromBfs decomp.bfs.comp
  let cf : ClusterForest N :=
    { m₀ := m₀
      edgeAt := edgeAt
      origIdx := origIdx
      chainNbrs := chainNbrs
      baseComp := decomp.bfs.comp
      z := z
      adj := adj0
      origAlive := fun _ ↦ true
      deltaEdges := []
      numClusters := decomp.numClusters
      clusterOf := decomp.clusterOf
      clusterVerts := decomp.clusterVerts
      clusterEdges := decomp.clusterEdges
      dormantVerts := decomp.dormantVerts
      dormantEdges := decomp.dormantEdges
      pairCount := pc0
      comp := comp0
      stepCount := 0 }
  (cf, m₀ + chSteps + decomp.steps + pcSteps + compSteps + m₀)

/-- **`ClusterForest.init` specification**: on any `N` and canonical `Nodup` sparse edge list
`E₀` (`E₀.length < N * numBlocks N * (5 * α(6 * N) + 6)`), produces a valid `ClusterForest N`
with `adj = adjOfEdgeList E₀`, `stepCount = 0`, in strictly `≤ 19 * N + 36 * E₀.length` steps. -/
theorem ClusterForest.init_spec {N : ℕ} {E₀ : List (Fin N × Fin N)}
    (hnd : E₀.Nodup) (hcan : ∀ e ∈ E₀, e.1.1 ≤ e.2.1)
    (hsparse : E₀.length < N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 6)) :
    let res := ClusterForest.init E₀
    res.1.adj = adjOfEdgeList E₀ ∧
    res.1.stepCount = 0 ∧
    res.1.Valid ∧
    res.2 ≤ 19 * N + 36 * E₀.length := by
  unfold ClusterForest.init
  dsimp only
  set m₀ := E₀.length
  set edgeAt : Fin m₀ → Fin N × Fin N := fun i ↦ E₀[i]
  set B := numBlocks N
  set M := N + 2 * m₀
  set z := M / B + 1
  have hB_pos : 0 < B := numBlocks_pos N
  have hz_pos : 1 ≤ z := Nat.succ_le_succ (Nat.zero_le _)
  have hMB : M < B * z := by
    have := Nat.lt_mul_div_succ M hB_pos
    simpa [z, Nat.mul_comm] using this
  have hz_le : z ≤ 3 * N * (5 * Nat.inverseAckermann (6 * N) + 6) := by
    set A := 5 * Nat.inverseAckermann (6 * N) + 6
    have hA1 : 1 ≤ A := by omega
    have hNB : N ≤ N * B * A := by
      calc N = N * 1 * 1 := by ring
        _ ≤ N * B * A := Nat.mul_le_mul (Nat.mul_le_mul_left N hB_pos) hA1
    have hM_lt : M < B * (3 * N * A) := by
      have : B * (3 * N * A) = 3 * (N * B * A) := by ring
      omega
    have hdiv : M / B < 3 * N * A :=
      (Nat.div_lt_iff_lt_mul hB_pos).mpr (by rw [Nat.mul_comm]; exact hM_lt)
    omega
  have hinj : Function.Injective edgeAt := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  have hch_spec := buildChainNbrs_spec edgeAt
  have hsym := fun a b h ↦ dartLiveAdj_symm (edgeAt := edgeAt) (fun _ ↦ true) (u := a) (v := b) h
  have hdeg := dartLiveAdj_len_le (edgeAt := edgeAt) (fun _ ↦ true)
  obtain ⟨hnum, hco_lt, hcv, hcv_nd, hcv_len, hce, hce_len, hce_conn, hdv, hdv_nd, hdv_len,
    hde, hde_len, hde_conn, hiso, hdec_steps⟩ := clusterForestInit_spec hsym hdeg hz_pos hMB
  have hbfs_comp := (bfsSpanningForestAdj_spec hsym).2.2.2.1
  have hadj_iff : ∀ x y : Fin N, adjOfEdgeList E₀ x y = true ↔
      (∃ i : Fin m₀, (fun _ : Fin m₀ ↦ true) i = true ∧ edgeAt i = (x, y)) ∨ (x, y) ∈ [] := by
    intro x y
    rw [adjOfEdgeList_eq_true_iff]
    simp only [List.not_mem_nil, or_false, true_and]
    constructor
    · rintro ⟨e, he, hce⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      have hcanon : canonEdge E₀[i].1 E₀[i].2 = E₀[i] :=
        canonEdge_of_le (hcan _ (List.getElem_mem hi))
      rw [hcanon] at hce
      exact ⟨⟨i, hi⟩, hce⟩
    · rintro ⟨i, hi⟩
      refine ⟨edgeAt i, List.getElem_mem i.2, ?_⟩
      rw [canonEdge_of_le (show (edgeAt i).1.1 ≤ (edgeAt i).2.1 from
        hcan _ (List.getElem_mem i.2)), hi]
  set dec := clusterForestInit (dartLiveAdj (buildChainNbrs edgeAt).1 (fun _ ↦ true)) z
  have hcomp_ok : ∀ x y : Fin N,
      (compFromBfs dec.bfs.comp).1 x = (compFromBfs dec.bfs.comp).1 y ↔
      AdjConn (adjOfEdgeList E₀) x y := by
    intro x y
    rw [compFromBfs_spec, clusterForestInit_bfs, hbfs_comp, adjConn_iff]
    have hconn := dartLiveAdj_conn_iff edgeAt (fun _ ↦ true) [] x y
    simp only [List.not_mem_nil, false_and, exists_false, or_false, true_and] at hconn
    rw [hconn]
    have hrel : ∀ p q : Fin N,
        (∃ i : Fin m₀, edgeAt i = (p, q)) ↔
        (p.1 ≤ q.1 ∧ adjOfEdgeList E₀ p q = true) := by
      intro p q
      rw [hadj_iff]
      simp only [List.not_mem_nil, or_false, true_and]
      constructor
      · rintro ⟨i, hi⟩
        have hle : (edgeAt i).1.1 ≤ (edgeAt i).2.1 := hcan _ (List.getElem_mem i.2)
        rw [hi] at hle
        exact ⟨hle, ⟨i, hi⟩⟩
      · exact fun h ↦ h.2
    simp_rw [hrel]
  refine ⟨rfl, rfl, ⟨hz_pos, hz_le, rfl, (fun i ↦ hcan _ (List.getElem_mem i.2)), hinj,
    buildOrigIdx_spec hinj, hadj_iff, (fun _ _ h ↦ by cases h), (fun _ h ↦ by cases h),
    Nat.le_refl 0, (fun _ h ↦ by cases h), by omega, hco_lt, hcv, hcv_nd, hcv_len, hce, hce_len,
    hce_conn, hdv, hdv_nd, hdv_len, hde, hde_len, hde_conn, hiso,
    (fun c₁ c₂ hne ↦ initPairCount_spec _ _ c₁ c₂ hne), hcomp_ok⟩, ?_⟩
  have hch_st : (buildChainNbrs edgeAt).2 = 2 * N + 4 * m₀ := hch_spec.2.2.2.2.2
  have hpc_st : (initPairCount (dartLiveAdj (buildChainNbrs edgeAt).1 (fun _ ↦ true))
      dec.clusterOf).2 = 4 * M := rfl
  have hcp_st : (compFromBfs dec.bfs.comp).2 = 2 * N := rfl
  have hdec_st : dec.steps ≤ 11 * M := hdec_steps
  change m₀ + (buildChainNbrs edgeAt).2 + dec.steps +
      (initPairCount (dartLiveAdj (buildChainNbrs edgeAt).1 (fun _ ↦ true)) dec.clusterOf).2 +
      (compFromBfs dec.bfs.comp).2 + m₀ ≤ 19 * N + 36 * m₀
  rw [hch_st, hpc_st, hcp_st]
  have hM : M = N + 2 * m₀ := rfl
  omega

end

end Papers.arxiv_2602_23401
