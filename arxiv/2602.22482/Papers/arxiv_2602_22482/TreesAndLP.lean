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
public import PaperLib.Combinatorics.LabeledTree.Cayley
public import PaperLib.Combinatorics.LabeledTree.RootedForest
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rooted MAC/BC Tree Topologies and Linear Programming Lower Bound

Formalization of rooted Multiple-Access-Channel (MAC) trees, rooted Broadcast (BC) trees,
combined rooted MAC-BC networks, Cayley enumeration formulas ($K^{K-1}$ and $Z = K^{2K-3}$), the
time-sharing linear programming lower bound $\underline{R}$, the total-bandwidth upper bound on
$\underline{R}$, and the 3-node counterexample to Footnote 2's literal out-degree sufficiency
claim.

## Main declarations

- `Papers.arxiv_2602_22482.RootedMACTree`, `Papers.arxiv_2602_22482.RootedMACTree.toNetwork`,
  `Papers.arxiv_2602_22482.RootedMACTree.depth`,
  `Papers.arxiv_2602_22482.RootedMACTree.depth_root`,
  `Papers.arxiv_2602_22482.RootedMACTree.depth_parent_add_one`,
  `Papers.arxiv_2602_22482.RootedMACTree.depth_lt_card`,
  `Papers.arxiv_2602_22482.RootedMACTree.toNetwork_injective`,
  `Papers.arxiv_2602_22482.card_rootedMACTree`: rooted MAC tree networks, parent-hop depth,
  injectivity of the network realization, and Cayley enumeration $K^{K-1}$.
- `Papers.arxiv_2602_22482.RootedBCTree`, `Papers.arxiv_2602_22482.RootedBCTree.toNetwork`,
  `Papers.arxiv_2602_22482.RootedBCTree.depth`,
  `Papers.arxiv_2602_22482.RootedBCTree.depth_root`,
  `Papers.arxiv_2602_22482.RootedBCTree.depth_parent_add_one`,
  `Papers.arxiv_2602_22482.RootedBCTree.depth_lt_card`,
  `Papers.arxiv_2602_22482.RootedBCTree.toNetwork_injective`,
  `Papers.arxiv_2602_22482.card_rootedBCTree`: dual rooted BC tree networks, depth API,
  injectivity, and Cayley enumeration $K^{K-1}$.
- `Papers.arxiv_2602_22482.RootedMACBC`, `Papers.arxiv_2602_22482.RootedMACBC.macTree`,
  `Papers.arxiv_2602_22482.RootedMACBC.bcTree`,
  `Papers.arxiv_2602_22482.RootedMACBC.toNetwork`,
  `Papers.arxiv_2602_22482.card_rootedMACBC`,
  `Papers.arxiv_2602_22482.totalBw_rootedMACBC`: combined rooted MAC-BC networks, exact count
  $Z = K^{2K-3}$, and constant total bandwidth $2(K-1)$.
- `Papers.arxiv_2602_22482.IsLPFeasible`, `Papers.arxiv_2602_22482.lpObjective`,
  `Papers.arxiv_2602_22482.lpLowerBound`, `Papers.arxiv_2602_22482.zero_isLPFeasible`,
  `Papers.arxiv_2602_22482.bddAbove_lpObjective`,
  `Papers.arxiv_2602_22482.le_lpLowerBound_of_isLPFeasible`,
  `Papers.arxiv_2602_22482.le_lpLowerBound_of_family`,
  `Papers.arxiv_2602_22482.lpLowerBound_le_totalBw_div`,
  `Papers.arxiv_2602_22482.lpLowerBound_eq_of_tight`: linear program $\underline{R}$ and its
  total-bandwidth upper bound $\underline{R} \le \frac{\sum_{i,j} \beta_{ij}}{2(K-1)}$.
- `Papers.arxiv_2602_22482.HasOutDegOneExceptRoot`,
  `Papers.arxiv_2602_22482.cyclicOutDegCounterexample`,
  `Papers.arxiv_2602_22482.cyclicOutDegCounterexample_hasOutDegOneExceptRoot`,
  `Papers.arxiv_2602_22482.cyclicOutDegCounterexample_not_rootedMACTree`,
  `Papers.arxiv_2602_22482.maxComputationRate_cyclicOutDegCounterexample`: 3-node counterexample
  showing the literal out-degree condition without root reachability admits disconnected cycles
  with zero All-Reduce capacity.

## Source correspondence

Corresponds to Section 3.2 (`Linear Programming Lower Bound`: Definitions 1–3,
`main.tex:223–316`; Cayley counts $K^{K-1}$ and $Z = K^{2K-3}$; linear program Eq. (16) defining
$\underline{R}$, `main.tex:357`; and Corollary 2.1, Eq. (17), `main.tex:433–439`) and Footnote 2
(`main.tex:232`) of `arXiv:2602.22482v1`.

## Formalization Notes

In `arXiv:2602.22482v1`, Section 3.2, Definition 1 (`Rooted MAC Tree Network`), Footnote 2 states
that the $K-1$ edges $i \to i^*$ (one outgoing unit-bandwidth edge per node $i \neq r$, and none
from $r$) automatically form a spanning tree because following $i \to i^*$ recursively yields a
directed path from every $i \neq r$ to $r$. For $K \ge 3$, the literal out-degree condition
`HasOutDegOneExceptRoot` also admits graphs with a directed cycle among non-root nodes and an
isolated root (such as `1 → 2`, `2 → 1` on `Fin 3` with root `0`, formalized as
`cyclicOutDegCounterexample`), which is neither a spanning tree nor capable of positive
All-Reduce rate (`maxComputationRate cyclicOutDegCounterexample F = 0`). The intended spanning-tree
definition requires root reachability (`RootedMACTree.reaches_root`), under which all enumeration
and LP results hold verbatim.
-/

public section

open Finset BigOperators

namespace Papers.arxiv_2602_22482

/-! ### 1. Rooted MAC Tree Networks -/

/-- A rooted MAC tree on node set `V`, specified by a root `root : V` and a parent map
`parent : V → V` that fixes `root` and sends every node to `root` in finitely many steps. -/
@[ext]
structure RootedMACTree (V : Type*) where
  /-- Root node $r \in V$ at which all inputs are aggregated. -/
  root : V
  /-- Parent map sending each non-root node $i \neq r$ to its unique out-neighbor $i^*$, and
  fixing `root`. -/
  parent : V → V
  /-- The root has no outgoing edges (`parent root = root`). -/
  parent_root : parent root = root
  /-- Every node reaches `root` under repeated application of `parent`. -/
  reaches_root : ∀ v : V, ∃ k : ℕ, parent^[k] v = root

namespace RootedMACTree

section Basic

variable {V : Type*}

/-- Every non-root node `v ≠ T.root` is distinct from its parent `T.parent v`. -/
theorem parent_ne_self (T : RootedMACTree V) {v : V} (hv : v ≠ T.root) : T.parent v ≠ v := by
  intro hfix
  obtain ⟨k, hk⟩ := T.reaches_root v
  have hiter : ∀ m : ℕ, T.parent^[m] v = v := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply, hfix, ih]
  exact hv ((hiter k).symm.trans hk)

/-- A node is fixed by `T.parent` if and only if it equals `T.root`. -/
@[simp]
theorem parent_eq_self_iff (T : RootedMACTree V) (v : V) : T.parent v = v ↔ v = T.root :=
  ⟨fun h ↦ Classical.byContradiction fun hv ↦ T.parent_ne_self hv h, fun h ↦ h ▸ T.parent_root⟩

/-- Directed network $\mathcal{N}_{T_M}(\vec{\beta}_{T_M}, r)$ associated with `T`: each
non-root node `i` has a unit-bandwidth link to `T.parent i`, and `T.root` has no outgoing
links. -/
@[expose] def toNetwork [DecidableEq V] (T : RootedMACTree V) : Network V where
  bw i j := if i ≠ T.root ∧ j = T.parent i then 1 else 0
  loopless i := by
    split_ifs with h
    · exact absurd h.2.symm (T.parent_ne_self h.1)
    · rfl

/-- Definitional unfolding of `(T.toNetwork).bw`. -/
@[grind =]
lemma toNetwork_bw [DecidableEq V] (T : RootedMACTree V) (i j : V) :
    T.toNetwork.bw i j = if i ≠ T.root ∧ j = T.parent i then 1 else 0 := rfl

/-- The root node has zero outgoing bandwidth in `T.toNetwork`. -/
@[simp]
lemma toNetwork_bw_root [DecidableEq V] (T : RootedMACTree V) (j : V) :
    T.toNetwork.bw T.root j = 0 := by
  simp [T.toNetwork_bw]

/-- Each non-root node `i` has unit bandwidth to `T.parent i`. -/
lemma toNetwork_bw_parent [DecidableEq V] (T : RootedMACTree V) {i : V} (hi : i ≠ T.root) :
    T.toNetwork.bw i (T.parent i) = 1 := by
  simp [T.toNetwork_bw, hi]

/-- Each node `i` has zero bandwidth to any node `j ≠ T.parent i`. -/
lemma toNetwork_bw_ne_parent [DecidableEq V] (T : RootedMACTree V) (i : V) {j : V}
    (hj : j ≠ T.parent i) : T.toNetwork.bw i j = 0 := by
  simp [T.toNetwork_bw, hj]

/-- Characterization of unit-bandwidth links in `T.toNetwork`. -/
@[simp]
lemma toNetwork_bw_eq_one_iff [DecidableEq V] (T : RootedMACTree V) (i j : V) :
    T.toNetwork.bw i j = 1 ↔ i ≠ T.root ∧ j = T.parent i := by
  rw [T.toNetwork_bw]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- Characterization of zero-bandwidth links in `T.toNetwork`. -/
@[simp]
lemma toNetwork_bw_eq_zero_iff [DecidableEq V] (T : RootedMACTree V) (i j : V) :
    T.toNetwork.bw i j = 0 ↔ i = T.root ∨ j ≠ T.parent i := by
  rw [T.toNetwork_bw]
  split_ifs with h
  · exact iff_of_false (by decide) (fun hor ↦ hor.elim h.1 (fun hj ↦ hj h.2))
  · exact iff_of_true rfl (Classical.or_iff_not_imp_left.mpr fun hi hj ↦ h ⟨hi, hj⟩)

/-- The network realization `RootedMACTree.toNetwork` is injective on `RootedMACTree V`. -/
theorem toNetwork_injective (V : Type*) [DecidableEq V] :
    Function.Injective (RootedMACTree.toNetwork (V := V)) := by
  intro T₁ T₂ h
  have hroot : T₁.root = T₂.root := by
    by_contra hne
    have hbw : T₂.toNetwork.bw T₁.root (T₂.parent T₁.root) = 1 := T₂.toNetwork_bw_parent hne
    rw [← h, T₁.toNetwork_bw_root] at hbw
    exact Nat.zero_ne_one hbw
  refine RootedMACTree.ext hroot (funext fun v ↦ ?_)
  by_cases hv : v = T₁.root
  · rw [hv, T₁.parent_root, hroot, T₂.parent_root]
  · have hbw : T₁.toNetwork.bw v (T₁.parent v) = 1 := T₁.toNetwork_bw_parent hv
    rw [h, T₂.toNetwork_bw_eq_one_iff] at hbw
    exact hbw.2

/-- Hop distance from vertex `v` to `T.root` along `T.parent`. -/
@[expose] noncomputable def depth (T : RootedMACTree V) (v : V) : ℕ := by
  classical exact Nat.find (T.reaches_root v)

/-- The root node has depth `0`. -/
@[simp, grind =]
theorem depth_root (T : RootedMACTree V) : T.depth T.root = 0 := by
  classical
  dsimp only [RootedMACTree.depth]
  exact (Nat.find_eq_zero (T.reaches_root T.root)).mpr rfl

/-- Moving one step from a non-root node `v ≠ T.root` to `T.parent v` decreases depth by `1`. -/
theorem depth_parent_add_one (T : RootedMACTree V) {v : V} (hv : v ≠ T.root) :
    T.depth (T.parent v) + 1 = T.depth v := by
  classical
  dsimp only [depth]
  have hpos : 0 < Nat.find (T.reaches_root v) :=
    Nat.pos_iff_ne_zero.mpr fun h0 ↦ hv ((Nat.find_eq_zero (T.reaches_root v)).mp h0)
  have hle : Nat.find (T.reaches_root (T.parent v)) ≤ Nat.find (T.reaches_root v) - 1 :=
    Nat.find_le <| by
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
      exact Nat.find_spec (T.reaches_root v)
  have hge : Nat.find (T.reaches_root v) ≤ Nat.find (T.reaches_root (T.parent v)) + 1 :=
    Nat.find_le <| by
      rw [Function.iterate_succ_apply]
      exact Nat.find_spec (T.reaches_root (T.parent v))
  omega

private lemma depth_iterate_add (T : RootedMACTree V) (v : V) :
    ∀ m : ℕ, m ≤ T.depth v → T.depth (T.parent^[m] v) + m = T.depth v := by
  classical
  intro m
  induction m with
  | zero =>
    intro _
    simp
  | succ m ih =>
    intro hm
    have hm_lt : m < T.depth v := by omega
    have hne : T.parent^[m] v ≠ T.root := fun hroot ↦ by
      have hle : T.depth v ≤ m := Nat.find_le hroot
      omega
    have hstep := T.depth_parent_add_one hne
    have hprev := ih (by omega)
    rw [Function.iterate_succ_apply']
    omega

/-- On a finite vertex type `V`, every vertex has depth strictly less than `Fintype.card V`. -/
theorem depth_lt_card [Fintype V] (T : RootedMACTree V) (v : V) :
    T.depth v < Fintype.card V := by
  have hinj : Function.Injective (fun i : Fin (T.depth v + 1) ↦ T.parent^[i.val] v) := by
    intro i j hij
    dsimp only at hij
    have hi := T.depth_iterate_add v i.val (by omega)
    have hj := T.depth_iterate_add v j.val (by omega)
    rw [hij] at hi
    ext
    omega
  have hle := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin] at hle
  omega

/-- Every rooted MAC tree network on a finite vertex type `V` has total bandwidth
`Fintype.card V - 1`. -/
@[simp]
theorem totalBw_toNetwork [Fintype V] [DecidableEq V] (T : RootedMACTree V) :
    T.toNetwork.totalBw = Fintype.card V - 1 := by
  rw [Network.totalBw_def]
  have hrow : ∀ i : V, (∑ j : V, T.toNetwork.bw i j) = if i = T.root then 0 else 1 := by
    intro i
    by_cases hi : i = T.root
    · subst hi
      simp
    · have hcongr : (∑ j : V, T.toNetwork.bw i j) =
          ∑ j : V, if j = T.parent i then 1 else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by simp [toNetwork_bw, hi]
      rw [hcongr]
      simp [hi]
  simp_rw [hrow]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
  have hfilter : (Finset.univ.filter fun x : V ↦ ¬ x = T.root) = Finset.univ.erase T.root := by
    ext x
    simp [Finset.mem_erase, and_comm]
  rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ T.root), Finset.card_univ]

end Basic

end RootedMACTree

/-- Finite type instance for rooted MAC trees on a finite vertex type `V`. -/
noncomputable instance instFintypeRootedMACTree (V : Type*) [Fintype V] :
    Fintype (RootedMACTree V) := by
  classical
  have _ : Finite (RootedMACTree V) :=
    Finite.of_injective (fun T : RootedMACTree V ↦ (T.root, T.parent)) fun T₁ T₂ h ↦ by
      obtain ⟨hr, hp⟩ := Prod.ext_iff.mp h
      exact RootedMACTree.ext hr hp
  exact Fintype.ofFinite _

/-- Explicit bijection between rooted MAC trees on `V` and pairs `(r, T)` of a root `r : V` and
an undirected labeled tree `T` on `V`. -/
@[expose] noncomputable def rootedMACTreeEquivSigmaTree (V : Type*) :
    RootedMACTree V ≃ V × {T : SimpleGraph V // T.IsTree} where
  toFun T := (T.root, (SimpleGraph.rootedTreeEquivParentMap T.root).symm
    ⟨T.parent, T.parent_root, T.reaches_root⟩)
  invFun p :=
    let q := SimpleGraph.rootedTreeEquivParentMap p.1 p.2
    ⟨p.1, q.1, q.2.1, q.2.2⟩
  left_inv T := by
    rcases T with ⟨r, p, hp, hr⟩
    exact RootedMACTree.ext rfl
      (congrArg Subtype.val ((SimpleGraph.rootedTreeEquivParentMap r).apply_symm_apply ⟨p, hp, hr⟩))
  right_inv p := by
    rcases p with ⟨r, T⟩
    exact Prod.ext rfl ((SimpleGraph.rootedTreeEquivParentMap r).symm_apply_apply T)

/-- Cayley count of rooted MAC tree networks: on a nonempty finite vertex set of size `K`, there
are `K ^ (K - 1)` distinct rooted MAC trees. -/
theorem card_rootedMACTree (V : Type*) [Fintype V] [Nonempty V] :
    Fintype.card (RootedMACTree V) = Fintype.card V ^ (Fintype.card V - 1) := by
  classical
  rw [Fintype.card_congr (rootedMACTreeEquivSigmaTree V), Fintype.card_prod,
    SimpleGraph.fintypeCard_isTree V]
  set K := Fintype.card V
  have hK : 0 < K := Fintype.card_pos
  rcases Nat.eq_or_lt_of_le hK with h1 | h2
  · rw [← h1]
    norm_num
  · calc
      K * K ^ (K - 2) = K ^ 1 * K ^ (K - 2) := by ring
      _ = K ^ (1 + (K - 2)) := (pow_add K 1 (K - 2)).symm
      _ = K ^ (K - 1) := congrArg (K ^ ·) (by omega)

/-! ### 2. Rooted BC Tree Networks -/

/-- A rooted BC tree on node set `V`, dual to `RootedMACTree`: every non-root node `j ≠ root`
receives unit bandwidth from a unique parent `parent j`, and `parent` reaches `root` in finitely
many steps. -/
@[ext]
structure RootedBCTree (V : Type*) where
  /-- Root node $r \in V$ from which the sum is broadcast. -/
  root : V
  /-- Parent map sending each non-root node $j \neq r$ to its unique in-neighbor $j^*$, and
  fixing `root`. -/
  parent : V → V
  /-- The root has no incoming edges (`parent root = root`). -/
  parent_root : parent root = root
  /-- Every node reaches `root` under repeated application of `parent`. -/
  reaches_root : ∀ v : V, ∃ k : ℕ, parent^[k] v = root

namespace RootedBCTree

section Basic

variable {V : Type*}

/-- Dual rooted MAC tree obtained by reversing all directed edges of `T`. -/
@[expose] def toMACTree (T : RootedBCTree V) : RootedMACTree V where
  root := T.root
  parent := T.parent
  parent_root := T.parent_root
  reaches_root := T.reaches_root

/-- Directed network $\mathcal{N}_{T_B}(\vec{\beta}_{T_B}, r)$ associated with `T`: each
non-root node `j` has a unit-bandwidth incoming link from `T.parent j`, and `T.root` has no
incoming links. -/
@[expose] def toNetwork [DecidableEq V] (T : RootedBCTree V) : Network V where
  bw i j := if j ≠ T.root ∧ i = T.parent j then 1 else 0
  loopless i := by
    split_ifs with h
    · exact absurd h.2.symm (T.toMACTree.parent_ne_self h.1)
    · rfl

/-- Definitional unfolding of `(T.toNetwork).bw`. -/
@[grind =]
lemma toNetwork_bw [DecidableEq V] (T : RootedBCTree V) (i j : V) :
    T.toNetwork.bw i j = if j ≠ T.root ∧ i = T.parent j then 1 else 0 := rfl

/-- Edge-reversal duality between `RootedBCTree.toNetwork` and `RootedMACTree.toNetwork`. -/
lemma toNetwork_bw_eq_toMACTree [DecidableEq V] (T : RootedBCTree V) (i j : V) :
    T.toNetwork.bw i j = T.toMACTree.toNetwork.bw j i := rfl

/-- The root node has zero incoming bandwidth in `T.toNetwork`. -/
@[simp]
lemma toNetwork_bw_root [DecidableEq V] (T : RootedBCTree V) (i : V) :
    T.toNetwork.bw i T.root = 0 := by
  simp [T.toNetwork_bw]

/-- Each non-root node `j` receives unit bandwidth from `T.parent j`. -/
lemma toNetwork_bw_parent [DecidableEq V] (T : RootedBCTree V) {j : V} (hj : j ≠ T.root) :
    T.toNetwork.bw (T.parent j) j = 1 := by
  simp [T.toNetwork_bw, hj]

/-- Each node `j` receives zero bandwidth from any node `i ≠ T.parent j`. -/
lemma toNetwork_bw_ne_parent [DecidableEq V] (T : RootedBCTree V) {i : V} (j : V)
    (hi : i ≠ T.parent j) : T.toNetwork.bw i j = 0 := by
  simp [T.toNetwork_bw, hi]

/-- Characterization of unit-bandwidth links in `T.toNetwork`. -/
@[simp]
lemma toNetwork_bw_eq_one_iff [DecidableEq V] (T : RootedBCTree V) (i j : V) :
    T.toNetwork.bw i j = 1 ↔ j ≠ T.root ∧ i = T.parent j :=
  T.toMACTree.toNetwork_bw_eq_one_iff j i

/-- Characterization of zero-bandwidth links in `T.toNetwork`. -/
@[simp]
lemma toNetwork_bw_eq_zero_iff [DecidableEq V] (T : RootedBCTree V) (i j : V) :
    T.toNetwork.bw i j = 0 ↔ j = T.root ∨ i ≠ T.parent j :=
  T.toMACTree.toNetwork_bw_eq_zero_iff j i

/-- The network realization `RootedBCTree.toNetwork` is injective on `RootedBCTree V`. -/
theorem toNetwork_injective (V : Type*) [DecidableEq V] :
    Function.Injective (RootedBCTree.toNetwork (V := V)) := by
  intro T₁ T₂ h
  have hmac : T₁.toMACTree.toNetwork = T₂.toMACTree.toNetwork := by
    ext i j
    exact congrFun (congrFun (congrArg Network.bw h) j) i
  have heq := RootedMACTree.toNetwork_injective V hmac
  rcases T₁ with ⟨r₁, p₁, hp₁, hr₁⟩
  rcases T₂ with ⟨r₂, p₂, hp₂, hr₂⟩
  cases heq
  rfl

/-- Hop distance from vertex `v` to `T.root` along `T.parent`. -/
@[expose] noncomputable def depth (T : RootedBCTree V) (v : V) : ℕ :=
  T.toMACTree.depth v

/-- The root node has depth `0`. -/
@[simp, grind =]
theorem depth_root (T : RootedBCTree V) : T.depth T.root = 0 :=
  T.toMACTree.depth_root

/-- Moving one step from a non-root node `v ≠ T.root` to `T.parent v` decreases depth by `1`. -/
theorem depth_parent_add_one (T : RootedBCTree V) {v : V} (hv : v ≠ T.root) :
    T.depth (T.parent v) + 1 = T.depth v :=
  T.toMACTree.depth_parent_add_one hv

/-- On a finite vertex type `V`, every vertex has depth strictly less than `Fintype.card V`. -/
theorem depth_lt_card [Fintype V] (T : RootedBCTree V) (v : V) :
    T.depth v < Fintype.card V :=
  T.toMACTree.depth_lt_card v

/-- Every rooted BC tree network on a finite vertex type `V` has total bandwidth
`Fintype.card V - 1`. -/
@[simp]
theorem totalBw_toNetwork [Fintype V] [DecidableEq V] (T : RootedBCTree V) :
    T.toNetwork.totalBw = Fintype.card V - 1 := by
  have hcomm : T.toNetwork.totalBw = T.toMACTree.toNetwork.totalBw := by
    rw [Network.totalBw_def, Network.totalBw_def, Finset.sum_comm]
    rfl
  rw [hcomm, T.toMACTree.totalBw_toNetwork]

end Basic

end RootedBCTree

/-- Finite type instance for rooted BC trees on a finite vertex type `V`. -/
noncomputable instance instFintypeRootedBCTree (V : Type*) [Fintype V] :
    Fintype (RootedBCTree V) := by
  classical
  have _ : Finite (RootedBCTree V) :=
    Finite.of_injective (fun T : RootedBCTree V ↦ (T.root, T.parent)) fun T₁ T₂ h ↦ by
      obtain ⟨hr, hp⟩ := Prod.ext_iff.mp h
      exact RootedBCTree.ext hr hp
  exact Fintype.ofFinite _

/-- Duality equivalence between rooted BC trees and rooted MAC trees on `V`. -/
@[expose] def rootedBCTreeEquivRootedMACTree (V : Type*) :
    RootedBCTree V ≃ RootedMACTree V where
  toFun := RootedBCTree.toMACTree
  invFun T := ⟨T.root, T.parent, T.parent_root, T.reaches_root⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Cayley count of rooted BC tree networks: on a nonempty finite vertex set of size `K`, there
are `K ^ (K - 1)` distinct rooted BC trees. -/
theorem card_rootedBCTree (V : Type*) [Fintype V] [Nonempty V] :
    Fintype.card (RootedBCTree V) = Fintype.card V ^ (Fintype.card V - 1) := by
  rw [Fintype.card_congr (rootedBCTreeEquivRootedMACTree V), card_rootedMACTree]

/-! ### 3. Rooted MAC-BC Networks -/

/-- A rooted MAC-BC network on node set `V`, formed by pairing a rooted MAC tree `macTree` and a
rooted BC tree `bcTree` sharing the same root node. -/
@[ext]
structure RootedMACBC (V : Type*) where
  /-- Rooted MAC tree component $T_M$. -/
  macTree : RootedMACTree V
  /-- Rooted BC tree component $T_B$. -/
  bcTree : RootedBCTree V
  /-- Common root condition `macTree.root = bcTree.root`. -/
  same_root : macTree.root = bcTree.root

namespace RootedMACBC

/-- Common root node of a rooted MAC-BC network. -/
@[expose] def root {V : Type*} (T : RootedMACBC V) : V := T.macTree.root

/-- Combined network $\mathcal{N}_{T_{MB}} = \mathcal{N}_{T_M} + \mathcal{N}_{T_B}$ of a rooted
MAC-BC pair. -/
@[expose] def toNetwork {V : Type*} [DecidableEq V] (T : RootedMACBC V) : Network V :=
  T.macTree.toNetwork + T.bcTree.toNetwork

/-- Definitional unfolding of `(T.toNetwork).bw`. -/
@[grind =]
lemma toNetwork_bw {V : Type*} [DecidableEq V] (T : RootedMACBC V) (i j : V) :
    T.toNetwork.bw i j = T.macTree.toNetwork.bw i j + T.bcTree.toNetwork.bw i j := rfl

end RootedMACBC

/-- Additivity of `Network.totalBw` under network addition. -/
@[simp, grind =]
lemma Network.totalBw_add {V : Type*} [Fintype V] (N₁ N₂ : Network V) :
    (N₁ + N₂).totalBw = N₁.totalBw + N₂.totalBw := by
  simp only [Network.totalBw_def, Network.add_bw, Finset.sum_add_distrib]

/-- Every rooted MAC-BC network on a finite vertex set of size `K` has total link bandwidth
`2 * (K - 1)`. -/
@[simp]
theorem totalBw_rootedMACBC {V : Type*} [Fintype V] [DecidableEq V] (T : RootedMACBC V) :
    T.toNetwork.totalBw = 2 * (Fintype.card V - 1) := by
  rw [RootedMACBC.toNetwork, Network.totalBw_add, T.macTree.totalBw_toNetwork,
    T.bcTree.totalBw_toNetwork, two_mul]

/-- Finite type instance for rooted MAC-BC trees on a finite vertex type `V`. -/
noncomputable instance instFintypeRootedMACBC (V : Type*) [Fintype V] :
    Fintype (RootedMACBC V) := by
  classical
  have _ : Finite (RootedMACBC V) :=
    Finite.of_injective (fun T : RootedMACBC V ↦ (T.macTree, T.bcTree)) fun T₁ T₂ h ↦ by
      obtain ⟨hm, hb⟩ := Prod.ext_iff.mp h
      exact RootedMACBC.ext hm hb
  exact Fintype.ofFinite _

/-- Explicit bijection between rooted MAC-BC trees on `V` and triples `(r, T_M, T_B)` of a
shared root `r : V` and two labeled trees on `V`. -/
@[expose] noncomputable def rootedMACBCEquivSigmaTrees (V : Type*) :
    RootedMACBC V ≃
      V × {T : SimpleGraph V // T.IsTree} × {T : SimpleGraph V // T.IsTree} where
  toFun T :=
    (T.macTree.root,
      (SimpleGraph.rootedTreeEquivParentMap T.macTree.root).symm
        ⟨T.macTree.parent, T.macTree.parent_root, T.macTree.reaches_root⟩,
      (SimpleGraph.rootedTreeEquivParentMap T.macTree.root).symm
        ⟨T.bcTree.parent, T.same_root ▸ T.bcTree.parent_root,
          fun v ↦ T.same_root ▸ T.bcTree.reaches_root v⟩)
  invFun p :=
    let qM := SimpleGraph.rootedTreeEquivParentMap p.1 p.2.1
    let qB := SimpleGraph.rootedTreeEquivParentMap p.1 p.2.2
    ⟨⟨p.1, qM.1, qM.2.1, qM.2.2⟩, ⟨p.1, qB.1, qB.2.1, qB.2.2⟩, rfl⟩
  left_inv T := by
    rcases T with ⟨⟨r₁, pM, hpM, hrM⟩, ⟨r₂, pB, hpB, hrB⟩, h⟩
    dsimp only at h
    subst h
    have h1 := congrArg Subtype.val
      ((SimpleGraph.rootedTreeEquivParentMap r₁).apply_symm_apply ⟨pM, hpM, hrM⟩)
    have h2 := congrArg Subtype.val
      ((SimpleGraph.rootedTreeEquivParentMap r₁).apply_symm_apply ⟨pB, hpB, hrB⟩)
    exact RootedMACBC.ext (RootedMACTree.ext rfl h1) (RootedBCTree.ext rfl h2)
  right_inv p := by
    rcases p with ⟨r, T₁, T₂⟩
    exact Prod.ext rfl <| Prod.ext
      ((SimpleGraph.rootedTreeEquivParentMap r).symm_apply_apply T₁)
      ((SimpleGraph.rootedTreeEquivParentMap r).symm_apply_apply T₂)

/-- Enumeration of rooted MAC-BC networks: on a nonempty finite vertex set of size `K`, there
are $Z = K^{2K-3}$ distinct rooted MAC-BC networks. -/
theorem card_rootedMACBC (V : Type*) [Fintype V] [Nonempty V] :
    Fintype.card (RootedMACBC V) = Fintype.card V ^ (2 * Fintype.card V - 3) := by
  classical
  rw [Fintype.card_congr (rootedMACBCEquivSigmaTrees V), Fintype.card_prod, Fintype.card_prod,
    SimpleGraph.fintypeCard_isTree V]
  set K := Fintype.card V
  have hK : 0 < K := Fintype.card_pos
  rcases Nat.eq_or_lt_of_le hK with h1 | h2
  · rw [← h1]
    norm_num
  · calc
      K * (K ^ (K - 2) * K ^ (K - 2))
        = K ^ 1 * K ^ (K - 2) * K ^ (K - 2) := by ring
      _ = K ^ (1 + (K - 2) + (K - 2)) := by simp only [← pow_add]
      _ = K ^ (2 * K - 3) := congrArg (K ^ ·) (by omega)

/-! ### 4. Time-Sharing Linear Program and Total-Bandwidth Bound -/

section LinearProgram

/-- Feasibility of a weight assignment `lam : RootedMACBC V → ℝ` for the Reduce-and-Broadcast
linear program on network `N`: nonnegative weights satisfying the linkwise bandwidth constraint
$\sum_z \lambda_z \vec{\beta}_{T_{MB}}^z \le \vec{\beta}$. -/
@[expose] def IsLPFeasible {V : Type*} [Fintype V] [DecidableEq V]
    (N : Network V) (lam : RootedMACBC V → ℝ) : Prop :=
  (∀ T : RootedMACBC V, 0 ≤ lam T) ∧
    ∀ i j : V, (∑ T : RootedMACBC V, lam T * (T.toNetwork.bw i j : ℝ)) ≤ (N.bw i j : ℝ)

/-- Definitional unfolding of `IsLPFeasible`. -/
lemma isLPFeasible_def {V : Type*} [Fintype V] [DecidableEq V]
    (N : Network V) (lam : RootedMACBC V → ℝ) :
    IsLPFeasible N lam ↔
      (∀ T : RootedMACBC V, 0 ≤ lam T) ∧
        ∀ i j : V,
          (∑ T : RootedMACBC V, lam T * (T.toNetwork.bw i j : ℝ)) ≤ (N.bw i j : ℝ) := by rfl

/-- Objective value $\sum_z \lambda_z$ of a rooted MAC-BC weight assignment `lam`. -/
@[expose] noncomputable def lpObjective {V : Type*} [Fintype V] (lam : RootedMACBC V → ℝ) : ℝ :=
  ∑ T : RootedMACBC V, lam T

/-- Definitional unfolding of `lpObjective`. -/
lemma lpObjective_def {V : Type*} [Fintype V] (lam : RootedMACBC V → ℝ) :
    lpObjective lam = ∑ T : RootedMACBC V, lam T := rfl

/-- Linear programming lower bound $\underline{R}$ on the All-Reduce computation rate of `N`. -/
@[expose] noncomputable def lpLowerBound {V : Type*} [Fintype V] [DecidableEq V]
    (N : Network V) : ℝ :=
  sSup {r : ℝ | ∃ lam : RootedMACBC V → ℝ, IsLPFeasible N lam ∧ r = lpObjective lam}

/-- Definitional unfolding of `lpLowerBound`. -/
lemma lpLowerBound_def {V : Type*} [Fintype V] [DecidableEq V] (N : Network V) :
    lpLowerBound N =
      sSup {r : ℝ | ∃ lam : RootedMACBC V → ℝ, IsLPFeasible N lam ∧ r = lpObjective lam} :=
  rfl

/-- The zero weight assignment is always LP-feasible. -/
theorem zero_isLPFeasible {V : Type*} [Fintype V] [DecidableEq V] (N : Network V) :
    IsLPFeasible N 0 := by
  refine ⟨fun _ ↦ le_rfl, fun i j ↦ ?_⟩
  simp [Nat.cast_nonneg]

private lemma sum_lp_bw {V : Type*} [Fintype V] [DecidableEq V] (lam : RootedMACBC V → ℝ) :
    (∑ i : V, ∑ j : V, ∑ T : RootedMACBC V, lam T * (T.toNetwork.bw i j : ℝ)) =
      lpObjective lam * (2 * ((Fintype.card V : ℝ) - 1)) := by
  have hterm : ∀ T : RootedMACBC V,
      (∑ i : V, ∑ j : V, (T.toNetwork.bw i j : ℝ)) = 2 * ((Fintype.card V : ℝ) - 1) := by
    intro T
    have hne : Nonempty V := ⟨T.macTree.root⟩
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    have hnat : (∑ i : V, ∑ j : V, T.toNetwork.bw i j) = 2 * (Fintype.card V - 1) := by
      rw [← Network.totalBw_def, totalBw_rootedMACBC]
    have hcast : ((∑ i : V, ∑ j : V, T.toNetwork.bw i j : ℕ) : ℝ) =
        ((2 * (Fintype.card V - 1) : ℕ) : ℝ) := congrArg Nat.cast hnat
    push_cast [Nat.cast_sub hpos] at hcast
    exact hcast
  calc
    (∑ i : V, ∑ j : V, ∑ T : RootedMACBC V, lam T * (T.toNetwork.bw i j : ℝ))
      = ∑ i : V, ∑ T : RootedMACBC V, ∑ j : V, lam T * (T.toNetwork.bw i j : ℝ) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ T : RootedMACBC V, ∑ i : V, ∑ j : V, lam T * (T.toNetwork.bw i j : ℝ) :=
          Finset.sum_comm
    _ = ∑ T : RootedMACBC V, lam T * (∑ i : V, ∑ j : V, (T.toNetwork.bw i j : ℝ)) := by
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          simp_rw [← Finset.mul_sum]
    _ = ∑ T : RootedMACBC V, lam T * (2 * ((Fintype.card V : ℝ) - 1)) :=
          Finset.sum_congr rfl fun T _ ↦ congrArg (lam T * ·) (hterm T)
    _ = (∑ T : RootedMACBC V, lam T) * (2 * ((Fintype.card V : ℝ) - 1)) :=
          (Finset.sum_mul _ _ _).symm
    _ = lpObjective lam * (2 * ((Fintype.card V : ℝ) - 1)) := rfl

private lemma lpObjective_le_totalBw_div {V : Type*} [Fintype V] [DecidableEq V]
    {N : Network V} (hK : 2 ≤ Fintype.card V) {lam : RootedMACBC V → ℝ}
    (hlam : IsLPFeasible N lam) :
    lpObjective lam ≤ (N.totalBw : ℝ) / (2 * ((Fintype.card V : ℝ) - 1)) := by
  have hsum_le : lpObjective lam * (2 * ((Fintype.card V : ℝ) - 1)) ≤ (N.totalBw : ℝ) := by
    rw [← sum_lp_bw lam]
    have h1 : (∑ i : V, ∑ j : V, ∑ T : RootedMACBC V, lam T * (T.toNetwork.bw i j : ℝ)) ≤
        ∑ i : V, ∑ j : V, (N.bw i j : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hlam.2 i j
    have h2 : (∑ i : V, ∑ j : V, (N.bw i j : ℝ)) = (N.totalBw : ℝ) := by
      rw [Network.totalBw_def]
      push_cast
      rfl
    exact h1.trans_eq h2
  have hpos : (0 : ℝ) < 2 * ((Fintype.card V : ℝ) - 1) := by
    have hK' : (2 : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr hK
    linarith
  exact (le_div_iff₀ hpos).mpr hsum_le

/-- On any network with `K ≥ 2` nodes, the set of LP-feasible objective values is bounded
above. -/
theorem bddAbove_lpObjective {V : Type*} [Fintype V] [DecidableEq V]
    (N : Network V) (hK : 2 ≤ Fintype.card V) :
    BddAbove {r : ℝ | ∃ lam : RootedMACBC V → ℝ, IsLPFeasible N lam ∧ r = lpObjective lam} := by
  refine ⟨(N.totalBw : ℝ) / (2 * ((Fintype.card V : ℝ) - 1)), ?_⟩
  rintro r ⟨lam, hlam, rfl⟩
  exact lpObjective_le_totalBw_div hK hlam

/-- Every LP-feasible weight assignment achieves an objective value at most `lpLowerBound N`. -/
theorem le_lpLowerBound_of_isLPFeasible {V : Type*} [Fintype V] [DecidableEq V]
    {N : Network V} (hK : 2 ≤ Fintype.card V) {lam : RootedMACBC V → ℝ}
    (hlam : IsLPFeasible N lam) :
    lpObjective lam ≤ lpLowerBound N :=
  le_csSup (bddAbove_lpObjective N hK) ⟨lam, hlam, rfl⟩

/-- Any finite family `f : ι → RootedMACBC V` with nonnegative weights `w : ι → ℝ` satisfying the
linkwise bandwidth constraint yields `∑ u, w u ≤ lpLowerBound N`. -/
theorem le_lpLowerBound_of_family {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {N : Network V} (hK : 2 ≤ Fintype.card V)
    (f : ι → RootedMACBC V) (w : ι → ℝ)
    (hw_nonneg : ∀ u : ι, 0 ≤ w u)
    (hbw : ∀ i j : V, (∑ u : ι, w u * ((f u).toNetwork.bw i j : ℝ)) ≤ (N.bw i j : ℝ)) :
    (∑ u : ι, w u) ≤ lpLowerBound N := by
  classical
  let lam : RootedMACBC V → ℝ := fun T ↦ ∑ u : ι, if f u = T then w u else 0
  have hfeas : IsLPFeasible N lam := by
    refine ⟨fun T ↦ Finset.sum_nonneg fun u _ ↦ ?_, fun i j ↦ ?_⟩
    · split_ifs
      · exact hw_nonneg u
      · exact le_rfl
    · calc
        (∑ T : RootedMACBC V, lam T * (T.toNetwork.bw i j : ℝ))
          = ∑ T : RootedMACBC V, ∑ u : ι,
              (if f u = T then w u * ((f u).toNetwork.bw i j : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            split_ifs with hu
            · rw [hu]
            · rw [zero_mul]
        _ = ∑ u : ι, ∑ T : RootedMACBC V,
              (if f u = T then w u * ((f u).toNetwork.bw i j : ℝ) else 0) :=
            Finset.sum_comm
        _ = ∑ u : ι, w u * ((f u).toNetwork.bw i j : ℝ) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            simp
        _ ≤ (N.bw i j : ℝ) := hbw i j
  have hobj : lpObjective lam = ∑ u : ι, w u := by
    calc
      lpObjective lam = ∑ T : RootedMACBC V, ∑ u : ι, if f u = T then w u else 0 := rfl
      _ = ∑ u : ι, ∑ T : RootedMACBC V, if f u = T then w u else 0 := Finset.sum_comm
      _ = ∑ u : ι, w u := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp
  exact hobj ▸ le_lpLowerBound_of_isLPFeasible hK hfeas

/-- Total-bandwidth upper bound on the linear programming lower bound:
$\underline{R} \le \frac{\sum_{i, j} \beta_{ij}}{2(K - 1)}$ for any network with $K \ge 2$. -/
theorem lpLowerBound_le_totalBw_div {V : Type*} [Fintype V] [DecidableEq V]
    (N : Network V) (hK : 2 ≤ Fintype.card V) :
    lpLowerBound N ≤ (N.totalBw : ℝ) / (2 * ((Fintype.card V : ℝ) - 1)) := by
  refine csSup_le ⟨0, 0, zero_isLPFeasible N, by simp [lpObjective]⟩ ?_
  rintro r ⟨lam, hlam, rfl⟩
  exact lpObjective_le_totalBw_div hK hlam

/-- Tightness criterion for `lpLowerBound`: any LP-feasible weight assignment achieving
$\frac{\sum_{i, j} \beta_{ij}}{2(K - 1)}$ certifies equality
$\underline{R} = \frac{\sum_{i, j} \beta_{ij}}{2(K - 1)}$. -/
theorem lpLowerBound_eq_of_tight {V : Type*} [Fintype V] [DecidableEq V]
    {N : Network V} (hK : 2 ≤ Fintype.card V) {lam : RootedMACBC V → ℝ}
    (hlam : IsLPFeasible N lam)
    (htight : lpObjective lam = (N.totalBw : ℝ) / (2 * ((Fintype.card V : ℝ) - 1))) :
    lpLowerBound N = (N.totalBw : ℝ) / (2 * ((Fintype.card V : ℝ) - 1)) :=
  le_antisymm (lpLowerBound_le_totalBw_div N hK) (htight ▸ le_lpLowerBound_of_isLPFeasible hK hlam)

/-- Family tightness criterion for `lpLowerBound`: any feasible finite family achieving
$\frac{\sum_{i, j} \beta_{ij}}{2(K - 1)}$ certifies equality
$\underline{R} = \frac{\sum_{i, j} \beta_{ij}}{2(K - 1)}$. -/
theorem lpLowerBound_eq_of_family_tight {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {N : Network V} (hK : 2 ≤ Fintype.card V)
    (f : ι → RootedMACBC V) (w : ι → ℝ)
    (hw_nonneg : ∀ u : ι, 0 ≤ w u)
    (hbw : ∀ i j : V, (∑ u : ι, w u * ((f u).toNetwork.bw i j : ℝ)) ≤ (N.bw i j : ℝ))
    (htight : (∑ u : ι, w u) = (N.totalBw : ℝ) / (2 * ((Fintype.card V : ℝ) - 1))) :
    lpLowerBound N = (N.totalBw : ℝ) / (2 * ((Fintype.card V : ℝ) - 1)) :=
  le_antisymm (lpLowerBound_le_totalBw_div N hK)
    (htight ▸ le_lpLowerBound_of_family hK f w hw_nonneg hbw)

/-- The linear programming lower bound `lpLowerBound N` is always nonnegative. -/
theorem lpLowerBound_nonneg {V : Type*} [Fintype V] [DecidableEq V] (N : Network V) :
    0 ≤ lpLowerBound N := by
  rw [lpLowerBound_def]
  by_cases hbdd :
      BddAbove {r : ℝ | ∃ lam : RootedMACBC V → ℝ, IsLPFeasible N lam ∧ r = lpObjective lam}
  · exact le_csSup hbdd ⟨0, zero_isLPFeasible N, by simp [lpObjective]⟩
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Increasing link capacities cannot decrease `lpLowerBound`. -/
theorem lpLowerBound_mono {V : Type*} [Fintype V] [DecidableEq V] {N₁ N₂ : Network V}
    (hle : N₁ ≤ N₂) (hK : 2 ≤ Fintype.card V) :
    lpLowerBound N₁ ≤ lpLowerBound N₂ := by
  refine csSup_le ⟨0, 0, zero_isLPFeasible N₁, by simp [lpObjective]⟩ ?_
  rintro r ⟨lam, hlam, rfl⟩
  exact le_lpLowerBound_of_isLPFeasible hK
    ⟨hlam.1, fun i j ↦ (hlam.2 i j).trans (Nat.cast_le.mpr (hle i j))⟩

end LinearProgram

/-! ### 5. Out-Degree Counterexample on `Fin 3` -/

section Counterexample

/-- Literal out-degree condition with respect to a designated root `r`: `r` has zero outgoing
bandwidth, and every node `i ≠ r` has a unique outgoing unit-bandwidth link `i → iStar` with zero
bandwidth on all other outgoing links. -/
@[expose] def HasOutDegOneExceptRoot {V : Type*} (N : Network V) (r : V) : Prop :=
  (∀ j : V, N.bw r j = 0) ∧
    ∀ i : V, i ≠ r → ∃ iStar : V, N.bw i iStar = 1 ∧ ∀ j : V, j ≠ iStar → N.bw i j = 0

/-- Every rooted MAC tree network satisfies `HasOutDegOneExceptRoot T.toNetwork T.root`. -/
theorem RootedMACTree.hasOutDegOneExceptRoot {V : Type*} [DecidableEq V] (T : RootedMACTree V) :
    HasOutDegOneExceptRoot T.toNetwork T.root :=
  ⟨T.toNetwork_bw_root, fun i hi ↦
    ⟨T.parent i, T.toNetwork_bw_parent hi, fun _ hj ↦ T.toNetwork_bw_ne_parent i hj⟩⟩

/-- Three-node network on `Fin 3` with unit-bandwidth links `1 → 2` and `2 → 1` and zero
bandwidth on all other links (in particular, node `0` is completely isolated). -/
@[expose] def cyclicOutDegCounterexample : Network (Fin 3) where
  bw i j := if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
  loopless i := by fin_cases i <;> rfl

/-- `cyclicOutDegCounterexample` satisfies `HasOutDegOneExceptRoot` with root `0`. -/
theorem cyclicOutDegCounterexample_hasOutDegOneExceptRoot :
    HasOutDegOneExceptRoot cyclicOutDegCounterexample 0 := by
  refine ⟨fun j ↦ by fin_cases j <;> rfl, fun i hi ↦ ?_⟩
  fin_cases i
  · exact absurd rfl hi
  · refine ⟨2, rfl, fun j hj ↦ ?_⟩
    fin_cases j <;> first | exact absurd rfl hj | rfl
  · refine ⟨1, rfl, fun j hj ↦ ?_⟩
    fin_cases j <;> first | exact absurd rfl hj | rfl

/-- `cyclicOutDegCounterexample` is not the network of any `RootedMACTree (Fin 3)`. -/
theorem cyclicOutDegCounterexample_not_rootedMACTree :
    ¬ ∃ T : RootedMACTree (Fin 3), T.toNetwork = cyclicOutDegCounterexample := by
  rintro ⟨T, hT⟩
  by_cases hroot : T.root = 0
  · have hp1 : T.parent 1 = 2 := by
      have hbw : T.toNetwork.bw 1 (T.parent 1) = 1 :=
        T.toNetwork_bw_parent (by rw [hroot]; decide)
      rw [hT] at hbw
      generalize T.parent 1 = p at hbw
      fin_cases p <;> simp_all [cyclicOutDegCounterexample]
    have hp2 : T.parent 2 = 1 := by
      have hbw : T.toNetwork.bw 2 (T.parent 2) = 1 :=
        T.toNetwork_bw_parent (by rw [hroot]; decide)
      rw [hT] at hbw
      generalize T.parent 2 = p at hbw
      fin_cases p <;> simp_all [cyclicOutDegCounterexample]
    have hcycle : ∀ k : ℕ, T.parent^[k] 1 = 1 ∨ T.parent^[k] 1 = 2 := by
      intro k
      induction k with
      | zero => exact Or.inl rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with hk | hk
        · rw [hk, hp1]
          exact Or.inr rfl
        · rw [hk, hp2]
          exact Or.inl rfl
    obtain ⟨k, hk⟩ := T.reaches_root 1
    rw [hroot] at hk
    rcases hcycle k with h1 | h2
    · exact absurd (hk.symm.trans h1) (by decide)
    · exact absurd (hk.symm.trans h2) (by decide)
  · have hbw : T.toNetwork.bw 0 (T.parent 0) = 1 := T.toNetwork_bw_parent (Ne.symm hroot)
    rw [hT] at hbw
    generalize T.parent 0 = p at hbw
    fin_cases p <;> simp_all [cyclicOutDegCounterexample]

/-- Because node `0` receives zero symbols in `cyclicOutDegCounterexample`, the maximum All-Reduce
computation rate over any finite field `F` is `0`. -/
theorem maxComputationRate_cyclicOutDegCounterexample (F : Type*) [Field F] :
    maxComputationRate cyclicOutDegCounterexample F = 0 := by
  refine le_antisymm ?_ (maxComputationRate_nonneg cyclicOutDegCounterexample F)
  rw [maxComputationRate_def]
  refine csSup_le (achievableRates_nonempty cyclicOutDegCounterexample F) ?_
  rintro r ⟨L, n, _, ⟨P⟩, rfl⟩
  have hL : L = 0 := by
    by_contra hne
    have hpos : 0 < L := Nat.pos_of_ne_zero hne
    let W₁ : Fin 3 → Fin L → F := fun _ _ ↦ 0
    let W₂ : Fin 3 → Fin L → F := fun k _ ↦ if k = 1 then 1 else 0
    have hbw0 : ∀ k : Fin 3, cyclicOutDegCounterexample.bw k 0 = 0 :=
      fun k ↦ by fin_cases k <;> rfl
    have hhist :
        (fun (t : Fin n) (k : Fin 3) ↦
          tx cyclicOutDegCounterexample P.encode W₁ t.val t.isLt k 0) =
        (fun (t : Fin n) (k : Fin 3) ↦
          tx cyclicOutDegCounterexample P.encode W₂ t.val t.isLt k 0) := by
      funext t k x
      exact Fin.elim0 ((hbw0 k) ▸ x)
    have hW0 : W₁ 0 = W₂ 0 := by
      ext ℓ
      simp [W₁, W₂]
    have hc1 := congrFun (P.correct W₁ 0) ⟨0, hpos⟩
    have hc2 := congrFun (P.correct W₂ 0) ⟨0, hpos⟩
    rw [hW0, hhist] at hc1
    have hsum : (∑ k : Fin 3, W₁ k ⟨0, hpos⟩) = ∑ k : Fin 3, W₂ k ⟨0, hpos⟩ :=
      hc1.symm.trans hc2
    simp [W₁, W₂] at hsum
  simp [hL]

end Counterexample

end Papers.arxiv_2602_22482
