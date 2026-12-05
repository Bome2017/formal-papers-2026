module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "Negative
   Avoiding Sequences", arXiv:2603.25286, https://arxiv.org/abs/2603.25286. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25286.PseudoWeight

/-!
# Half-Pseudoweight Subgraph and Cyclic Shift Circuits

This module formalizes the half-pseudoweight subgraph $H_k(n - 1)$, cyclic shift circuits, and
the non-self-negative circuit pairing $\mathcal{C}^*_k(n - 1)$ from Mitchell and Wild,
*Negative Avoiding Sequences* (`arXiv:2603.25286`, end of Section 5.1 and Section 5.2):

1. **Half-pseudoweight subgraph $H_k(n - 1)$**:
   `halfPseudoWeightSet` and `halfPseudoWeightSubgraph` for $n$-tuples of pseudoweight equal to
   $kn / 2$, together with negation closure, inclusion of self-negative tuples, and disjointness
   from $E_k(n)$.
2. **Cyclic shift circuits (`cycShift`, `circuitEdges`, `circuitPeriod`, `circuitSubgraph`,
   `halfPseudoWeightCircuitSet`)**:
   elementary cyclic shift calculus, pseudoweight invariance, period divisibility
   `circuitPeriod ∣ n`, circuit cardinality, balance and Eulerianness of `circuitSubgraph`, and
   edge-disjoint partitioning $\mathcal{C}_k(n - 1)$ of $H_k(n - 1)$.
3. **Non-self-negative circuits $\mathcal{C}^*_k(n - 1)$ and pairing**:
   `nonSelfNegCircuitSet` and `negCircuit`, proving that for odd $n \ge 3$ every circuit in
   $\mathcal{C}^*_k(n - 1)$ is disjoint from its negative (`disjoint_negCircuit_of_odd`,
   `ne_negCircuit_of_odd`).

## Main declarations

- `Papers.«arxiv-2603.25286».halfPseudoWeightSet`,
  `Papers.«arxiv-2603.25286».halfPseudoWeightSubgraph`
- `Papers.«arxiv-2603.25286».cycShift`, `Papers.«arxiv-2603.25286».circuitEdges`,
  `Papers.«arxiv-2603.25286».circuitPeriod`, `Papers.«arxiv-2603.25286».circuitSubgraph`,
  `Papers.«arxiv-2603.25286».halfPseudoWeightCircuitSet`
- `Papers.«arxiv-2603.25286».circuitPeriod_pos`, `Papers.«arxiv-2603.25286».circuitPeriod_dvd`,
  `Papers.«arxiv-2603.25286».ncard_circuitEdges_eq_circuitPeriod`,
  `Papers.«arxiv-2603.25286».isBalanced_circuitSubgraph`,
  `Papers.«arxiv-2603.25286».isEulerianSubgraph_circuitSubgraph`,
  `Papers.«arxiv-2603.25286».circuitEdges_eq_or_disjoint`,
  `Papers.«arxiv-2603.25286».pairwiseDisjoint_halfPseudoWeightCircuitSet`,
  `Papers.«arxiv-2603.25286».sUnion_halfPseudoWeightCircuitSet`
- `Papers.«arxiv-2603.25286».nonSelfNegCircuitSet`,
  `Papers.«arxiv-2603.25286».nonSelfNegCircuitSet_eq_sep`, `Papers.«arxiv-2603.25286».negCircuit`,
  `Papers.«arxiv-2603.25286».disjoint_negCircuit_of_odd`,
  `Papers.«arxiv-2603.25286».ne_negCircuit_of_odd`

## Source correspondence

- `NAS_combined_260423_w_bbl.tex`:
  - End of Section 5.1, Definition 5.3: `halfPseudoWeightSet`, `halfPseudoWeightSubgraph`
    ($H_k(n - 1)$).
  - Section 5.2, Lemma 5.3 (`\label{lemma:k_odd_partitioning edges}`,
    `\label{lemma:defining_circuits}`): `cycShift`, `circuitEdges`, `circuitPeriod`,
    `circuitSubgraph`, `circuitPeriod_dvd`, `isBalanced_circuitSubgraph`,
    `isEulerianSubgraph_circuitSubgraph`, `circuitEdges_eq_or_disjoint`,
    `halfPseudoWeightCircuitSet` ($\mathcal{C}_k(n - 1)$),
    `pairwiseDisjoint_halfPseudoWeightCircuitSet`, `sUnion_halfPseudoWeightCircuitSet`.
  - Definition 5.4, Lemma 5.4, and Lemma 5.5 (`\label{lemma:C*_pairs}`): `nonSelfNegCircuitSet`
    ($\mathcal{C}^*_k(n - 1)$), `nonSelfNegCircuitSet_eq_sep`, `negCircuit`,
    `disjoint_negCircuit_of_odd`, `negCircuit_involutive`,
    `negCircuit_mem_nonSelfNegCircuitSet_iff`, `ne_negCircuit_of_odd`.
-/

public section

open Finset Function

namespace Papers.arxiv_2603_25286

section HalfPseudoWeight

/-- The set of `k`-ary `n`-tuples with pseudoweight equal to `n * k / 2`. -/
def halfPseudoWeightSet (k n : ℕ) : Set (Fin n → ZMod k) :=
  { u | pseudoWeight u = (n * k : ℚ) / 2 }

/-- Definitional unfolding of `halfPseudoWeightSet`. -/
lemma halfPseudoWeightSet_def (k n : ℕ) :
    halfPseudoWeightSet k n = { u | pseudoWeight u = (n * k : ℚ) / 2 } := by rfl

/-- Membership characterization for `halfPseudoWeightSet`. -/
@[simp, grind =]
theorem mem_halfPseudoWeightSet_iff {k n : ℕ} {u : Fin n → ZMod k} :
    u ∈ halfPseudoWeightSet k n ↔ pseudoWeight u = (n * k : ℚ) / 2 := by rfl

/-- The subgraph `H_k(m)` of `B_k(m)` restricted to edges of pseudoweight `(m + 1) * k / 2`. -/
def halfPseudoWeightSubgraph (k m : ℕ) : (deBruijnDigraphZMod k m).Subgraph :=
  subgraphOfEdges k m (halfPseudoWeightSet k (m + 1))

/-- Definitional unfolding of `halfPseudoWeightSubgraph`. -/
lemma halfPseudoWeightSubgraph_def (k m : ℕ) :
    halfPseudoWeightSubgraph k m = subgraphOfEdges k m (halfPseudoWeightSet k (m + 1)) := by rfl

/-- For `1 ≤ m`, the edge label set of `halfPseudoWeightSubgraph k m` is
`halfPseudoWeightSet k (m + 1)`. -/
@[simp]
theorem edgeSetOf_halfPseudoWeightSubgraph {k m : ℕ} (hm : 1 ≤ m) :
    edgeSetOf (halfPseudoWeightSubgraph k m) = halfPseudoWeightSet k (m + 1) :=
  edgeSetOf_subgraphOfEdges hm _

/-- For `3 ≤ k`, `halfPseudoWeightSet k n` is closed under negation. -/
theorem neg_mem_halfPseudoWeightSet_iff {k n : ℕ} (hk : 3 ≤ k) {u : Fin n → ZMod k} :
    -u ∈ halfPseudoWeightSet k n ↔ u ∈ halfPseudoWeightSet k n := by
  rw [mem_halfPseudoWeightSet_iff, mem_halfPseudoWeightSet_iff, pseudoWeight_neg_eq hk u]
  constructor <;> intro h <;> linarith

/-- For `3 ≤ k`, every self-negative `n`-tuple has pseudoweight `n * k / 2`. -/
theorem selfNegativeSet_subset_halfPseudoWeightSet {k n : ℕ} (hk : 3 ≤ k) :
    selfNegativeSet k n ⊆ halfPseudoWeightSet k n := by
  intro a ha
  rw [mem_selfNegativeSet_iff] at ha
  rw [mem_halfPseudoWeightSet_iff]
  have hsum := pseudoWeight_neg_add hk a
  rw [← ha] at hsum
  linarith

/-- The edge sets `belowHalfPseudoWeightSet k n` and `halfPseudoWeightSet k n` are disjoint. -/
theorem disjoint_belowHalf_halfPseudoWeightSet (k n : ℕ) :
    Disjoint (belowHalfPseudoWeightSet k n) (halfPseudoWeightSet k n) := by
  rw [Set.disjoint_left]
  intro u h1 h2
  rw [mem_belowHalfPseudoWeightSet_iff] at h1
  rw [mem_halfPseudoWeightSet_iff] at h2
  linarith

end HalfPseudoWeight

section CyclicShiftCircuits

/-- Cyclic shift of `a : Fin n → ZMod k` by `c` positions: `(cycShift a c) i = a ((i + c) % n)`.
Defaults to `a` when `n = 0`. -/
def cycShift {k n : ℕ} (a : Fin n → ZMod k) (c : ℕ) : Fin n → ZMod k :=
  fun i ↦ if hn : 0 < n then a ⟨(i.1 + c) % n, Nat.mod_lt _ hn⟩ else a i

/-- Definitional unfolding of `cycShift`. -/
lemma cycShift_def {k n : ℕ} (a : Fin n → ZMod k) (c : ℕ) :
    cycShift a c =
      fun i ↦ if hn : 0 < n then a ⟨(i.1 + c) % n, Nat.mod_lt _ hn⟩ else a i := by rfl

/-- Coordinate evaluation of `cycShift`. -/
@[simp, grind =]
theorem cycShift_apply {k n : ℕ} (a : Fin n → ZMod k) (c : ℕ) (i : Fin n) :
    cycShift a c i =
      if hn : 0 < n then a ⟨(i.1 + c) % n, Nat.mod_lt _ hn⟩ else a i := by rfl

/-- Coordinate evaluation of `cycShift` when `0 < n`. -/
theorem cycShift_apply_of_pos {k n : ℕ} (hn : 0 < n) (a : Fin n → ZMod k) (c : ℕ) (i : Fin n) :
    cycShift a c i = a ⟨(i.1 + c) % n, Nat.mod_lt _ hn⟩ := by
  simp [hn]

/-- Shifting by `0` leaves any tuple unchanged. -/
@[simp]
theorem cycShift_zero {k n : ℕ} (a : Fin n → ZMod k) : cycShift a 0 = a := by
  ext i
  by_cases hn : 0 < n
  · simp [hn, Nat.mod_eq_of_lt i.2]
  · simp [hn]

/-- Composition law `cycShift (cycShift a c₁) c₂ = cycShift a (c₁ + c₂)`. -/
theorem cycShift_add {k n : ℕ} (a : Fin n → ZMod k) (c₁ c₂ : ℕ) :
    cycShift (cycShift a c₁) c₂ = cycShift a (c₁ + c₂) := by
  ext i
  by_cases hn : 0 < n
  · simp only [cycShift_apply, hn, ↓reduceDIte]
    congr 1
    ext
    simp only [Nat.mod_add_mod]
    ring_nf
  · simp [hn]

/-- Shifting an `n`-tuple by `n` leaves it unchanged. -/
@[simp]
theorem cycShift_n {k n : ℕ} (a : Fin n → ZMod k) : cycShift a n = a := by
  ext i
  by_cases hn : 0 < n
  · simp [hn, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  · simp [hn]

/-- Shifting an `n`-tuple by a multiple of `n` leaves it unchanged. -/
theorem cycShift_mul_n {k n : ℕ} (a : Fin n → ZMod k) (q : ℕ) : cycShift a (q * n) = a := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul, ← cycShift_add, ih, cycShift_n]

/-- Shifting by `c % n` agrees with shifting by `c`. -/
theorem cycShift_mod {k n : ℕ} (a : Fin n → ZMod k) (c : ℕ) :
    cycShift a (c % n) = cycShift a c := by
  by_cases hn : 0 < n
  · conv_rhs => rw [← Nat.mod_add_div c n, Nat.mul_comm]
    rw [← cycShift_add, cycShift_mul_n]
  · have hn0 : n = 0 := by omega
    subst hn0
    simp

/-- Cyclic shifting commutes with tuple negation. -/
@[simp]
theorem cycShift_neg {k n : ℕ} (a : Fin n → ZMod k) (c : ℕ) :
    cycShift (-a) c = -cycShift a c := by
  ext i
  by_cases hn : 0 < n <;> simp [hn]

/-- Cyclic shifting is injective for every shift amount `c`. -/
theorem cycShift_injective {k n : ℕ} (c : ℕ) :
    Function.Injective (fun a : Fin n → ZMod k ↦ cycShift a c) := by
  intro a b hab
  by_cases hn : 0 < n
  · have hstep := congrArg (fun x ↦ cycShift x (n - c % n)) hab
    rw [cycShift_add, cycShift_add] at hstep
    have hmul : c + (n - c % n) = (c / n + 1) * n := by
      have hdiv := Nat.div_add_mod c n
      rw [Nat.mul_comm] at hdiv
      have hlt : c % n < n := Nat.mod_lt c hn
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rwa [hmul, cycShift_mul_n, cycShift_mul_n] at hstep
  · have hn0 : n = 0 := by omega
    subst hn0
    exact Subsingleton.elim a b

private def cycShiftPerm {n : ℕ} (hn : 0 < n) (c : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.1 + c) % n, Nat.mod_lt _ hn⟩
  invFun i := ⟨(i.1 + (n - c % n)) % n, Nat.mod_lt _ hn⟩
  left_inv i := by
    ext
    simp only [Nat.mod_add_mod]
    have hdiv := Nat.div_add_mod c n
    rw [Nat.mul_comm] at hdiv
    have hlt : c % n < n := Nat.mod_lt c hn
    have hmul : i.1 + c + (n - c % n) = i.1 + (c / n + 1) * n := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
  right_inv i := by
    ext
    simp only [Nat.mod_add_mod]
    have hdiv := Nat.div_add_mod c n
    rw [Nat.mul_comm] at hdiv
    have hlt : c % n < n := Nat.mod_lt c hn
    have hmul : i.1 + (n - c % n) + c = i.1 + (c / n + 1) * n := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]

/-- Cyclic shifting preserves pseudoweight. -/
theorem pseudoWeight_cycShift {k n : ℕ} (a : Fin n → ZMod k) (c : ℕ) :
    pseudoWeight (cycShift a c) = pseudoWeight a := by
  by_cases hn : 0 < n
  · rw [pseudoWeight_def, pseudoWeight_def]
    have heq : (fun i : Fin n ↦ symbolPseudoWeight (cycShift a c i)) =
        (fun i : Fin n ↦ symbolPseudoWeight (a (cycShiftPerm hn c i))) := by
      ext i
      simp [cycShiftPerm, hn]
    rw [heq]
    exact Equiv.sum_comp (cycShiftPerm hn c) (fun i ↦ symbolPseudoWeight (a i))
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [Subsingleton.elim (cycShift a c) a]

/-- A cyclic shift `cycShift a c` is self-negative if and only if `a` is self-negative. -/
theorem isSelfNegative_cycShift_iff {k n : ℕ} (a : Fin n → ZMod k) (c : ℕ) :
    IsSelfNegative (cycShift a c) ↔ IsSelfNegative a := by
  rw [isSelfNegative_iff, isSelfNegative_iff, ← cycShift_neg]
  exact (cycShift_injective c).eq_iff

/-- Shifting an `(m + 1)`-tuple by `1` turns `edgeTgt` into `edgeSrc`. -/
@[simp]
theorem edgeSrc_cycShift_one {k m : ℕ} (e : Fin (m + 1) → ZMod k) :
    edgeSrc (cycShift e 1) = edgeTgt e := by
  ext ⟨i, hi⟩
  rw [edgeSrc_apply, cycShift_apply_of_pos (Nat.succ_pos m), edgeTgt_apply]
  congr 1
  ext
  simp [Nat.mod_eq_of_lt (show i + 1 < m + 1 by omega)]

/-- The target vertex of `cycShift a c` equals the source vertex of `cycShift a (c + 1)`. -/
theorem edgeTgt_cycShift_eq_edgeSrc_cycShift_succ {k m : ℕ} (a : Fin (m + 1) → ZMod k) (c : ℕ) :
    edgeTgt (cycShift a c) = edgeSrc (cycShift a (c + 1)) := by
  rw [← cycShift_add, edgeSrc_cycShift_one]

/-- The set of `n`-tuples occurring in the cyclic shift circuit `[a_0, ..., a_{n-1}]`. -/
def circuitEdges {k n : ℕ} (a : Fin n → ZMod k) : Set (Fin n → ZMod k) :=
  Set.range (cycShift a)

/-- Definitional unfolding of `circuitEdges`. -/
lemma circuitEdges_def {k n : ℕ} (a : Fin n → ZMod k) :
    circuitEdges a = Set.range (cycShift a) := by rfl

/-- Membership characterization for `circuitEdges`. -/
@[simp, grind =]
theorem mem_circuitEdges_iff {k n : ℕ} {a b : Fin n → ZMod k} :
    b ∈ circuitEdges a ↔ ∃ c : ℕ, cycShift a c = b := by rfl

/-- Every tuple lies in its own cyclic shift circuit. -/
theorem self_mem_circuitEdges {k n : ℕ} (a : Fin n → ZMod k) : a ∈ circuitEdges a :=
  ⟨0, cycShift_zero a⟩

/-- Bounded membership characterization for `circuitEdges` when `0 < n`. -/
theorem mem_circuitEdges_iff_fin {k n : ℕ} (hn : 0 < n) {a b : Fin n → ZMod k} :
    b ∈ circuitEdges a ↔ ∃ c : Fin n, cycShift a c.1 = b := by
  refine ⟨?_, fun ⟨c, hc⟩ ↦ ⟨c.1, hc⟩⟩
  rintro ⟨c, rfl⟩
  exact ⟨⟨c % n, Nat.mod_lt c hn⟩, cycShift_mod a c⟩

/-- Every circuit `circuitEdges a` is finite. -/
theorem finite_circuitEdges {k n : ℕ} (a : Fin n → ZMod k) : (circuitEdges a).Finite := by
  by_cases hn : 0 < n
  · have hsub : circuitEdges a = Set.image (cycShift a) (Finset.range n) := by
      ext b
      rw [mem_circuitEdges_iff_fin hn, Set.mem_image]
      exact ⟨fun ⟨c, hc⟩ ↦ ⟨c.1, Finset.mem_coe.mpr (Finset.mem_range.mpr c.2), hc⟩,
        fun ⟨c, hc, hcb⟩ ↦ ⟨⟨c, Finset.mem_range.mp (Finset.mem_coe.mp hc)⟩, hcb⟩⟩
    rw [hsub]
    exact (Finset.finite_toSet _).image _
  · have hn0 : n = 0 := by omega
    subst hn0
    exact Set.toFinite _

/-- Shifting the basepoint leaves the circuit unchanged. -/
@[simp]
theorem circuitEdges_cycShift {k n : ℕ} (a : Fin n → ZMod k) (c : ℕ) :
    circuitEdges (cycShift a c) = circuitEdges a := by
  ext b
  simp only [mem_circuitEdges_iff, cycShift_add]
  refine ⟨fun ⟨d, hd⟩ ↦ ⟨c + d, hd⟩, fun ⟨d, hd⟩ ↦ ?_⟩
  by_cases hn : 0 < n
  · refine ⟨d + (n - c % n), ?_⟩
    have hdiv := Nat.div_add_mod c n
    rw [Nat.mul_comm] at hdiv
    have hlt : c % n < n := Nat.mod_lt c hn
    have heq : c + (d + (n - c % n)) = d + (c / n + 1) * n := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [heq, ← cycShift_add, cycShift_mul_n, hd]
  · have hn0 : n = 0 := by omega
    subst hn0
    exact ⟨0, Subsingleton.elim _ _⟩

/-- If `b ∈ circuitEdges a`, then `circuitEdges b = circuitEdges a`. -/
theorem circuitEdges_eq_of_mem {k n : ℕ} {a b : Fin n → ZMod k} (hb : b ∈ circuitEdges a) :
    circuitEdges b = circuitEdges a := by
  obtain ⟨c, rfl⟩ := hb
  exact circuitEdges_cycShift a c

/-- Any two cyclic shift circuits are either equal or edge-disjoint. -/
theorem circuitEdges_eq_or_disjoint {k n : ℕ} (a b : Fin n → ZMod k) :
    circuitEdges a = circuitEdges b ∨ Disjoint (circuitEdges a) (circuitEdges b) := by
  by_cases hdisj : Disjoint (circuitEdges a) (circuitEdges b)
  · exact .inr hdisj
  · rw [Set.not_disjoint_iff] at hdisj
    obtain ⟨x, hxa, hxb⟩ := hdisj
    exact .inl ((circuitEdges_eq_of_mem hxa).symm.trans (circuitEdges_eq_of_mem hxb))

/-- Every edge in the circuit of a tuple in `H_k(n - 1)` lies in `halfPseudoWeightSet k n`. -/
theorem circuitEdges_subset_halfPseudoWeightSet {k n : ℕ} {a : Fin n → ZMod k}
    (ha : a ∈ halfPseudoWeightSet k n) :
    circuitEdges a ⊆ halfPseudoWeightSet k n := by
  rintro b ⟨c, rfl⟩
  rw [mem_halfPseudoWeightSet_iff, pseudoWeight_cycShift]
  exact (mem_halfPseudoWeightSet_iff).mp ha

/-- The period of the circuit `[a_0, ..., a_{n-1}]` (`1 ≤ n`): the least positive `c` such that
`cycShift a c = a`. -/
noncomputable def circuitPeriod {k n : ℕ} (hn : 1 ≤ n) (a : Fin n → ZMod k) : ℕ :=
  @Nat.find (fun c ↦ 0 < c ∧ cycShift a c = a) (Classical.decPred _) ⟨n, hn, cycShift_n a⟩

/-- Definitional unfolding of `circuitPeriod`. -/
lemma circuitPeriod_def {k n : ℕ} (hn : 1 ≤ n) (a : Fin n → ZMod k) :
    circuitPeriod hn a =
      @Nat.find (fun c ↦ 0 < c ∧ cycShift a c = a) (Classical.decPred _) ⟨n, hn, cycShift_n a⟩ :=
  by rfl

/-- The period of any circuit is positive. -/
theorem circuitPeriod_pos {k n : ℕ} (hn : 1 ≤ n) (a : Fin n → ZMod k) :
    0 < circuitPeriod hn a :=
  (@Nat.find_spec (fun c ↦ 0 < c ∧ cycShift a c = a) (Classical.decPred _)
    ⟨n, hn, cycShift_n a⟩).1

/-- Shifting `a` by `circuitPeriod hn a` returns `a`. -/
@[simp]
theorem cycShift_circuitPeriod {k n : ℕ} (hn : 1 ≤ n) (a : Fin n → ZMod k) :
    cycShift a (circuitPeriod hn a) = a :=
  (@Nat.find_spec (fun c ↦ 0 < c ∧ cycShift a c = a) (Classical.decPred _)
    ⟨n, hn, cycShift_n a⟩).2

/-- Minimality of `circuitPeriod hn a`. -/
theorem circuitPeriod_le {k n c : ℕ} (hn : 1 ≤ n) {a : Fin n → ZMod k} (hc : 0 < c)
    (h : cycShift a c = a) :
    circuitPeriod hn a ≤ c :=
  @Nat.find_min' (fun c ↦ 0 < c ∧ cycShift a c = a) (Classical.decPred _)
    ⟨n, hn, cycShift_n a⟩ c ⟨hc, h⟩

/-- Characterization of equality `circuitPeriod hn a = m`. -/
theorem circuitPeriod_eq_iff {k n m : ℕ} (hn : 1 ≤ n) (a : Fin n → ZMod k) :
    circuitPeriod hn a = m ↔
      0 < m ∧ cycShift a m = a ∧ ∀ c : ℕ, 0 < c → c < m → cycShift a c ≠ a := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    refine ⟨circuitPeriod_pos hn a, cycShift_circuitPeriod hn a, fun c hc0 hcm hca ↦ ?_⟩
    exact absurd (circuitPeriod_le hn hc0 hca) (not_le_of_gt hcm)
  · rintro ⟨hm0, hma, hmin⟩
    refine le_antisymm (circuitPeriod_le hn hm0 hma) ?_
    by_contra hlt
    exact hmin (circuitPeriod hn a) (circuitPeriod_pos hn a) (not_le.mp hlt)
      (cycShift_circuitPeriod hn a)

/-- `cycShift a c = a` if and only if `circuitPeriod hn a ∣ c`. -/
theorem cycShift_eq_self_iff_dvd {k n c : ℕ} (hn : 1 ≤ n) (a : Fin n → ZMod k) :
    cycShift a c = a ↔ circuitPeriod hn a ∣ c := by
  let p := circuitPeriod hn a
  have hp_pos : 0 < p := circuitPeriod_pos hn a
  have hp_fix : cycShift a p = a := cycShift_circuitPeriod hn a
  have hmul : ∀ q : ℕ, cycShift a (q * p) = a := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← cycShift_add, ih, hp_fix]
  refine ⟨fun hca ↦ ?_, fun ⟨q, hq⟩ ↦ hq ▸ Nat.mul_comm p q ▸ hmul q⟩
  have hrem : cycShift a (c % p) = a := by
    have hdiv := Nat.div_add_mod c p
    have heq : c = c / p * p + c % p := by rw [Nat.mul_comm]; exact hdiv.symm
    rwa [heq, ← cycShift_add, hmul (c / p)] at hca
  by_contra hdvd
  have hrem_pos : 0 < c % p := Nat.pos_of_ne_zero (fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0))
  exact absurd (circuitPeriod_le hn hrem_pos hrem) (not_le_of_gt (Nat.mod_lt c hp_pos))

/-- The period of `[a_0, ..., a_{n-1}]` divides `n`. -/
theorem circuitPeriod_dvd {k n : ℕ} (hn : 1 ≤ n) (a : Fin n → ZMod k) :
    circuitPeriod hn a ∣ n :=
  (cycShift_eq_self_iff_dvd hn a).mp (cycShift_n a)

private theorem cycShift_eq_cycShift_iff_modEq {k n : ℕ} (hn : 1 ≤ n) (a : Fin n → ZMod k)
    (c₁ c₂ : ℕ) :
    cycShift a c₁ = cycShift a c₂ ↔ c₁ ≡ c₂ [MOD circuitPeriod hn a] := by
  have hshift : ∀ x d : ℕ, cycShift a x = cycShift a (x + d) ↔ circuitPeriod hn a ∣ d := by
    intro x d
    rw [← cycShift_add (a := a) x d, eq_comm, cycShift_eq_self_iff_dvd hn (cycShift a x)]
    have hper_eq : circuitPeriod hn (cycShift a x) = circuitPeriod hn a := by
      rw [circuitPeriod_eq_iff]
      refine ⟨circuitPeriod_pos hn a, ?_, fun c hc0 hclt hcx ↦ ?_⟩
      · rw [cycShift_add, Nat.add_comm, ← cycShift_add, cycShift_circuitPeriod]
      · have hcx' : cycShift (cycShift a c) x = cycShift a x := by
          rw [cycShift_add, Nat.add_comm, ← cycShift_add]; exact hcx
        exact absurd (circuitPeriod_le hn hc0 (cycShift_injective x hcx')) (not_le_of_gt hclt)
    rw [hper_eq]
  rcases le_total c₁ c₂ with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [hshift c₁ d, Nat.modEq_iff_dvd' (Nat.le_add_right c₁ d), Nat.add_sub_cancel_left]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [eq_comm, hshift c₂ d, Nat.ModEq.comm, Nat.modEq_iff_dvd' (Nat.le_add_right c₂ d),
      Nat.add_sub_cancel_left]

/-- The number of edges in `circuitEdges a` equals `circuitPeriod hn a`. -/
theorem ncard_circuitEdges_eq_circuitPeriod {k n : ℕ} (hn : 1 ≤ n) (a : Fin n → ZMod k) :
    (circuitEdges a).ncard = circuitPeriod hn a := by
  classical
  have hp_pos : 0 < circuitPeriod hn a := circuitPeriod_pos hn a
  have himg : circuitEdges a = Set.image (cycShift a) (Finset.range (circuitPeriod hn a)) := by
    ext b
    rw [mem_circuitEdges_iff, Set.mem_image]
    refine ⟨?_, fun ⟨c, _, hc⟩ ↦ ⟨c, hc⟩⟩
    rintro ⟨c, rfl⟩
    refine ⟨c % circuitPeriod hn a, Finset.mem_coe.mpr (Finset.mem_range.mpr
      (Nat.mod_lt c hp_pos)), ?_⟩
    exact (cycShift_eq_cycShift_iff_modEq hn a _ _).mpr (Nat.mod_modEq c _)
  have hinj : Set.InjOn (cycShift a) ↑(Finset.range (circuitPeriod hn a)) := by
    intro c₁ hc₁ c₂ hc₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hc₁ hc₂
    exact Nat.ModEq.eq_of_lt_of_lt ((cycShift_eq_cycShift_iff_modEq hn a c₁ c₂).mp heq) hc₁ hc₂
  rw [himg, hinj.ncard_image, Set.ncard_coe_finset, Finset.card_range]

/-- The subdigraph `[a_0, ..., a_{m}]` of `B_k(m)` with edge set `circuitEdges a`. -/
def circuitSubgraph (k m : ℕ) (a : Fin (m + 1) → ZMod k) :
    (deBruijnDigraphZMod k m).Subgraph :=
  subgraphOfEdges k m (circuitEdges a)

/-- Definitional unfolding of `circuitSubgraph`. -/
lemma circuitSubgraph_def (k m : ℕ) (a : Fin (m + 1) → ZMod k) :
    circuitSubgraph k m a = subgraphOfEdges k m (circuitEdges a) := by rfl

/-- For `1 ≤ m`, the edge label set of `circuitSubgraph k m a` is `circuitEdges a`. -/
@[simp]
theorem edgeSetOf_circuitSubgraph {k m : ℕ} (hm : 1 ≤ m) (a : Fin (m + 1) → ZMod k) :
    edgeSetOf (circuitSubgraph k m a) = circuitEdges a :=
  edgeSetOf_subgraphOfEdges hm _

private theorem outDegree_subgraphOfEdges {k m : ℕ} [Fintype (ZMod k)] (hm : 1 ≤ m)
    (E : Set (Fin (m + 1) → ZMod k)) (v : Fin m → ZMod k) :
    (subgraphOfEdges k m E).spanningCoe.outDegree v =
      (E ∩ { e | edgeSrc e = v }).ncard := by
  rw [Digraph.outDegree_eq_ncard]
  have himg : (subgraphOfEdges k m E).spanningCoe.outNeighborSet v =
      edgeTgt '' (E ∩ { e | edgeSrc e = v }) := by
    ext w
    simp only [Digraph.mem_outNeighborSet_iff, Digraph.Subgraph.spanningCoe_adj,
      subgraphOfEdges_adj_iff hm, Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨e, he, hs, ht⟩ ↦ ⟨e, ⟨he, hs⟩, ht⟩, fun ⟨e, ⟨he, hs⟩, ht⟩ ↦ ⟨e, he, hs, ht⟩⟩
  have hinj : Set.InjOn edgeTgt (E ∩ { e | edgeSrc e = v }) := by
    rintro e₁ ⟨_, h1⟩ e₂ ⟨_, h2⟩ htgt
    rw [← edgeLabel_edgeSrc_edgeTgt hm e₁, h1, htgt, ← h2, edgeLabel_edgeSrc_edgeTgt hm e₂]
  rw [himg, hinj.ncard_image]

private theorem inDegree_subgraphOfEdges {k m : ℕ} [Fintype (ZMod k)] (hm : 1 ≤ m)
    (E : Set (Fin (m + 1) → ZMod k)) (v : Fin m → ZMod k) :
    (subgraphOfEdges k m E).spanningCoe.inDegree v =
      (E ∩ { e | edgeTgt e = v }).ncard := by
  rw [Digraph.inDegree_eq_ncard]
  have himg : (subgraphOfEdges k m E).spanningCoe.inNeighborSet v =
      edgeSrc '' (E ∩ { e | edgeTgt e = v }) := by
    ext u
    simp only [Digraph.mem_inNeighborSet_iff, Digraph.Subgraph.spanningCoe_adj,
      subgraphOfEdges_adj_iff hm, Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨e, he, hs, ht⟩ ↦ ⟨e, ⟨he, ht⟩, hs⟩, fun ⟨e, ⟨he, ht⟩, hs⟩ ↦ ⟨e, he, hs, ht⟩⟩
  have hinj : Set.InjOn edgeSrc (E ∩ { e | edgeTgt e = v }) := by
    rintro e₁ ⟨_, h1⟩ e₂ ⟨_, h2⟩ hsrc
    rw [← edgeLabel_edgeSrc_edgeTgt hm e₁, h1, hsrc, ← h2, edgeLabel_edgeSrc_edgeTgt hm e₂]
  rw [himg, hinj.ncard_image]

/-- Every cyclic shift circuit subgraph `circuitSubgraph k m a` is balanced (`1 ≤ m`). -/
theorem isBalanced_circuitSubgraph {k m : ℕ} [Fintype (ZMod k)] (hm : 1 ≤ m)
    (a : Fin (m + 1) → ZMod k) :
    (circuitSubgraph k m a).spanningCoe.IsBalanced := by
  intro v
  rw [circuitSubgraph_def, inDegree_subgraphOfEdges hm, outDegree_subgraphOfEdges hm]
  have himg : circuitEdges a ∩ { e | edgeSrc e = v } =
      (fun e ↦ cycShift e 1) '' (circuitEdges a ∩ { e | edgeTgt e = v }) := by
    ext e'
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨c, rfl⟩, hsrc⟩
      refine ⟨cycShift a (c + m), ⟨⟨c + m, rfl⟩, ?_⟩, ?_⟩
      · rw [edgeTgt_cycShift_eq_edgeSrc_cycShift_succ, show c + m + 1 = c + (m + 1) by omega,
          ← cycShift_add, cycShift_n, hsrc]
      · rw [cycShift_add, show c + m + 1 = c + (m + 1) by omega, ← cycShift_add, cycShift_n]
    · rintro ⟨e, ⟨⟨c, rfl⟩, htgt⟩, rfl⟩
      exact ⟨⟨c + 1, (cycShift_add a c 1).symm⟩, by rwa [edgeSrc_cycShift_one]⟩
  rw [himg, Set.ncard_image_of_injective _ (cycShift_injective 1)]

/-- Directed walk along a cyclic shift circuit between any two shift positions (`1 ≤ m`). -/
theorem reflTransGen_circuitSubgraph_shift {k m : ℕ} (hm : 1 ≤ m)
    (a : Fin (m + 1) → ZMod k) (c₁ c₂ : ℕ) :
    Relation.ReflTransGen (circuitSubgraph k m a).Adj
      (edgeSrc (cycShift a c₁)) (edgeSrc (cycShift a c₂)) := by
  have hstep : ∀ c t : ℕ, Relation.ReflTransGen (circuitSubgraph k m a).Adj
      (edgeSrc (cycShift a c)) (edgeSrc (cycShift a (c + t))) := by
    intro c t
    induction t with
    | zero => exact .refl
    | succ t ih =>
      refine ih.tail ?_
      rw [circuitSubgraph_def, subgraphOfEdges_adj_iff hm]
      exact ⟨cycShift a (c + t), ⟨c + t, rfl⟩, rfl,
        edgeTgt_cycShift_eq_edgeSrc_cycShift_succ a (c + t)⟩
  have hc₁ : c₁ % (m + 1) ≤ m + 1 := Nat.le_of_lt (Nat.mod_lt c₁ (Nat.succ_pos m))
  have hwalk := hstep (c₁ % (m + 1)) (m + 1 - c₁ % (m + 1) + c₂)
  rw [cycShift_mod] at hwalk
  have hsum : c₁ % (m + 1) + (m + 1 - c₁ % (m + 1) + c₂) = 1 * (m + 1) + c₂ := by omega
  rwa [hsum, ← cycShift_add, cycShift_mul_n] at hwalk

/-- Every cyclic shift circuit subgraph `circuitSubgraph k m a` is Eulerian (`1 ≤ m`). -/
theorem isEulerianSubgraph_circuitSubgraph {k m : ℕ} [Fintype (ZMod k)] (hm : 1 ≤ m)
    (a : Fin (m + 1) → ZMod k) :
    IsEulerianSubgraph (circuitSubgraph k m a) := by
  refine ⟨isBalanced_circuitSubgraph hm a, ?_⟩
  have hroot : edgeSrc a ∈ (circuitSubgraph k m a).verts :=
    ⟨a, self_mem_circuitEdges a, .inl rfl⟩
  refine connected_coe_of_forall_reflTransGen (circuitSubgraph k m a) ⟨_, hroot⟩ (edgeSrc a) ?_
  intro v hv
  obtain ⟨_, ⟨c, rfl⟩, rfl | rfl⟩ := hv
  · simpa only [cycShift_zero] using reflTransGen_circuitSubgraph_shift hm a c 0
  · rw [edgeTgt_cycShift_eq_edgeSrc_cycShift_succ]
    simpa only [cycShift_zero] using reflTransGen_circuitSubgraph_shift hm a (c + 1) 0

/-- The family `C_k(n - 1)` of all cyclic shift circuits `[a_0, ..., a_{n-1}]` generated by
edges `a` of `H_k(n - 1)` (`halfPseudoWeightSet k n`). -/
def halfPseudoWeightCircuitSet (k n : ℕ) : Set (Set (Fin n → ZMod k)) :=
  { C | ∃ a ∈ halfPseudoWeightSet k n, C = circuitEdges a }

/-- Definitional unfolding of `halfPseudoWeightCircuitSet`. -/
lemma halfPseudoWeightCircuitSet_def (k n : ℕ) :
    halfPseudoWeightCircuitSet k n = { C | ∃ a ∈ halfPseudoWeightSet k n, C = circuitEdges a } :=
  by rfl

/-- Membership characterization for `halfPseudoWeightCircuitSet`. -/
@[simp, grind =]
theorem mem_halfPseudoWeightCircuitSet_iff {k n : ℕ} {C : Set (Fin n → ZMod k)} :
    C ∈ halfPseudoWeightCircuitSet k n ↔ ∃ a ∈ halfPseudoWeightSet k n, C = circuitEdges a :=
  by rfl

/-- Every circuit in `halfPseudoWeightCircuitSet k n` is nonempty. -/
theorem nonempty_of_mem_halfPseudoWeightCircuitSet {k n : ℕ} {C : Set (Fin n → ZMod k)}
    (hC : C ∈ halfPseudoWeightCircuitSet k n) : C.Nonempty := by
  obtain ⟨a, _, rfl⟩ := hC
  exact ⟨a, self_mem_circuitEdges a⟩

/-- Distinct circuits in `halfPseudoWeightCircuitSet k n` (`C_k(n - 1)`) are edge-disjoint. -/
theorem pairwiseDisjoint_halfPseudoWeightCircuitSet (k n : ℕ) :
    (halfPseudoWeightCircuitSet k n).PairwiseDisjoint id := by
  rintro C₁ ⟨a, _, rfl⟩ C₂ ⟨b, _, rfl⟩ hne
  exact (circuitEdges_eq_or_disjoint a b).resolve_left hne

/-- The circuits in `halfPseudoWeightCircuitSet k n` (`C_k(n - 1)`) union to
`halfPseudoWeightSet k n`. -/
theorem sUnion_halfPseudoWeightCircuitSet (k n : ℕ) :
    ⋃₀ halfPseudoWeightCircuitSet k n = halfPseudoWeightSet k n := by
  ext x
  simp only [Set.mem_sUnion, mem_halfPseudoWeightCircuitSet_iff]
  refine ⟨?_, fun hx ↦ ⟨circuitEdges x, ⟨x, hx, rfl⟩, self_mem_circuitEdges x⟩⟩
  rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩
  exact circuitEdges_subset_halfPseudoWeightSet ha hx

/-- For `1 ≤ m`, `halfPseudoWeightCircuitSet k (m + 1)` partitions the edge set of
`halfPseudoWeightSubgraph k m` (`H_k(m)`). -/
theorem sUnion_halfPseudoWeightCircuitSet_eq_edgeSetOf {k m : ℕ} (hm : 1 ≤ m) :
    ⋃₀ halfPseudoWeightCircuitSet k (m + 1) = edgeSetOf (halfPseudoWeightSubgraph k m) := by
  rw [sUnion_halfPseudoWeightCircuitSet, edgeSetOf_halfPseudoWeightSubgraph hm]

end CyclicShiftCircuits

section NonSelfNegativeCircuits

/-- The set `C*_k(n - 1)` of non-self-negative circuits in `H_k(n - 1)`. -/
def nonSelfNegCircuitSet (k n : ℕ) : Set (Set (Fin n → ZMod k)) :=
  { C | ∃ a ∈ halfPseudoWeightSet k n, ¬ IsSelfNegative a ∧ C = circuitEdges a }

/-- Definitional unfolding of `nonSelfNegCircuitSet`. -/
lemma nonSelfNegCircuitSet_def (k n : ℕ) :
    nonSelfNegCircuitSet k n =
      { C | ∃ a ∈ halfPseudoWeightSet k n, ¬ IsSelfNegative a ∧ C = circuitEdges a } := by rfl

/-- Membership characterization for `nonSelfNegCircuitSet`. -/
@[simp, grind =]
theorem mem_nonSelfNegCircuitSet_iff {k n : ℕ} {C : Set (Fin n → ZMod k)} :
    C ∈ nonSelfNegCircuitSet k n ↔
      ∃ a ∈ halfPseudoWeightSet k n, ¬ IsSelfNegative a ∧ C = circuitEdges a := by rfl

/-- Every tuple belonging to a circuit in `nonSelfNegCircuitSet k n` lies in
`halfPseudoWeightSet k n`, is not self-negative, and generates that circuit. -/
theorem mem_nonSelfNegCircuitSet_of_mem {k n : ℕ} {C : Set (Fin n → ZMod k)}
    (hC : C ∈ nonSelfNegCircuitSet k n) {b : Fin n → ZMod k} (hb : b ∈ C) :
    b ∈ halfPseudoWeightSet k n ∧ ¬ IsSelfNegative b ∧ C = circuitEdges b := by
  obtain ⟨a, ha, hns, rfl⟩ := hC
  obtain ⟨c, rfl⟩ := hb
  refine ⟨circuitEdges_subset_halfPseudoWeightSet ha ⟨c, rfl⟩, ?_, ?_⟩
  · rwa [isSelfNegative_cycShift_iff]
  · exact (circuitEdges_cycShift a c).symm

/-- `nonSelfNegCircuitSet k n` (`C*_k(n - 1)`) is the subset of circuits in
`halfPseudoWeightCircuitSet k n` (`C_k(n - 1)`) containing no self-negative tuples. -/
theorem nonSelfNegCircuitSet_eq_sep (k n : ℕ) :
    nonSelfNegCircuitSet k n =
      { C ∈ halfPseudoWeightCircuitSet k n | ∀ b ∈ C, ¬ IsSelfNegative b } := by
  ext C
  simp only [mem_nonSelfNegCircuitSet_iff, mem_halfPseudoWeightCircuitSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, hns, rfl⟩
    exact ⟨⟨a, ha, rfl⟩,
      fun b hb ↦ (mem_nonSelfNegCircuitSet_of_mem ⟨a, ha, hns, rfl⟩ hb).2.1⟩
  · rintro ⟨⟨a, ha, rfl⟩, hball⟩
    exact ⟨a, ha, hball a (self_mem_circuitEdges a), rfl⟩

/-- `nonSelfNegCircuitSet k n` is a subset of `halfPseudoWeightCircuitSet k n`. -/
theorem nonSelfNegCircuitSet_subset_halfPseudoWeightCircuitSet (k n : ℕ) :
    nonSelfNegCircuitSet k n ⊆ halfPseudoWeightCircuitSet k n := by
  rw [nonSelfNegCircuitSet_eq_sep]
  exact Set.sep_subset _ _

/-- The pointwise negative circuit `-C` of a circuit `C`. -/
def negCircuit {k n : ℕ} (C : Set (Fin n → ZMod k)) : Set (Fin n → ZMod k) :=
  Neg.neg '' C

/-- Definitional unfolding of `negCircuit`. -/
lemma negCircuit_def {k n : ℕ} (C : Set (Fin n → ZMod k)) :
    negCircuit C = Neg.neg '' C := by rfl

/-- Membership characterization for `negCircuit`. -/
@[simp, grind =]
theorem mem_negCircuit_iff {k n : ℕ} {C : Set (Fin n → ZMod k)} {x : Fin n → ZMod k} :
    x ∈ negCircuit C ↔ -x ∈ C := by
  refine ⟨?_, fun hx ↦ ⟨-x, hx, neg_neg x⟩⟩
  rintro ⟨y, hy, rfl⟩
  simpa using hy

/-- Pointwise negation of circuits is an involution. -/
@[simp]
theorem negCircuit_negCircuit {k n : ℕ} (C : Set (Fin n → ZMod k)) :
    negCircuit (negCircuit C) = C := by
  ext x
  simp

/-- `negCircuit` is involutive as a function. -/
theorem negCircuit_involutive (k n : ℕ) : Function.Involutive (@negCircuit k n) :=
  negCircuit_negCircuit

/-- Negating a cyclic shift circuit negates its basepoint. -/
@[simp]
theorem negCircuit_circuitEdges {k n : ℕ} (a : Fin n → ZMod k) :
    negCircuit (circuitEdges a) = circuitEdges (-a) := by
  ext x
  rw [mem_negCircuit_iff, mem_circuitEdges_iff, mem_circuitEdges_iff]
  simp only [cycShift_neg]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, neg_eq_iff_eq_neg.mpr hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, neg_eq_iff_eq_neg.mp hc⟩⟩

/-- For `3 ≤ k`, `negCircuit` preserves membership in `nonSelfNegCircuitSet k n`. -/
theorem negCircuit_mem_nonSelfNegCircuitSet_iff {k n : ℕ} (hk : 3 ≤ k)
    {C : Set (Fin n → ZMod k)} :
    negCircuit C ∈ nonSelfNegCircuitSet k n ↔ C ∈ nonSelfNegCircuitSet k n := by
  have himp : ∀ D : Set (Fin n → ZMod k),
      D ∈ nonSelfNegCircuitSet k n → negCircuit D ∈ nonSelfNegCircuitSet k n := by
    rintro D ⟨a, ha, hns, rfl⟩
    refine ⟨-a, (neg_mem_halfPseudoWeightSet_iff hk).mpr ha, ?_, negCircuit_circuitEdges a⟩
    simpa [isSelfNegative_iff, eq_comm] using hns
  refine ⟨fun h ↦ ?_, himp C⟩
  rw [← negCircuit_negCircuit C]
  exact himp (negCircuit C) h

/-- For odd `n`, no circuit in `nonSelfNegCircuitSet k n` contains both a tuple and its negative;
equivalently, `C` and `negCircuit C` are disjoint. -/
theorem disjoint_negCircuit_of_odd {k n : ℕ} (hodd : Odd n)
    {C : Set (Fin n → ZMod k)} (hC : C ∈ nonSelfNegCircuitSet k n) :
    Disjoint C (negCircuit C) := by
  rw [Set.disjoint_left]
  intro a ha hna
  obtain ⟨_, hns, heq⟩ := mem_nonSelfNegCircuitSet_of_mem hC ha
  rw [mem_negCircuit_iff, heq, mem_circuitEdges_iff] at hna
  obtain ⟨j, hj⟩ := hna
  have hpow : ∀ s : ℕ, cycShift a (s * j) = if Even s then a else -a := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Nat.succ_mul, ← cycShift_add, ih]
      by_cases hs : Even s
      · have hs1 : ¬ Even (s + 1) := by simpa [Nat.even_add_one] using hs
        simp [hs, hs1, hj]
      · have hs1 : Even (s + 1) := Nat.even_add_one.mpr hs
        simp [hs, hs1, hj]
  have hn_even : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
  have hsn := hpow n
  simp only [hn_even, ↓reduceIte] at hsn
  have hmul : cycShift a (n * j) = a := by
    rw [Nat.mul_comm]
    exact cycShift_mul_n a j
  rw [hmul] at hsn
  exact hns ((isSelfNegative_iff).mpr hsn)

/-- For odd `n`, every circuit `C ∈ nonSelfNegCircuitSet k n` is distinct from `negCircuit C`. -/
theorem ne_negCircuit_of_odd {k n : ℕ} (hodd : Odd n)
    {C : Set (Fin n → ZMod k)} (hC : C ∈ nonSelfNegCircuitSet k n) :
    C ≠ negCircuit C := by
  intro h
  obtain ⟨a, ha, hns, rfl⟩ := hC
  have hdisj := disjoint_negCircuit_of_odd hodd ⟨a, ha, hns, rfl⟩
  rw [← h] at hdisj
  exact Set.disjoint_left.mp hdisj (self_mem_circuitEdges a) (self_mem_circuitEdges a)

end NonSelfNegativeCircuits

end Papers.arxiv_2603_25286
