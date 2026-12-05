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

public import Papers.arxiv_2603_25286.OddOrderCircuits
import Mathlib.Order.PiLex

/-!
# Maximal Negative Avoiding Sequences for Odd Order

Formalization of Construction 5.1, Lemma 5.6, Theorem 5.7, and Examples 5.2–5.3 from Mitchell
and Wild, *Negative Avoiding Sequences* (`arXiv:2603.25286`, Sections 5.2–5.3):

- **Odd-order construction**: `IsCircuitPairSelection`, lexicographic selector
  `canonicalCircuitSelection`, `oddOrderEdgesOf`, `oddOrderSubgraphOf`, `oddOrderEdges`
  ($F_k(n)$), and `oddOrderSubgraph` ($W_k(n - 1)$).
- **Odd-order Eulerian theorem (`exists_maximal_NAS_of_odd`)**: antinegativity, edge count
  `= nasBound k n`, balance, directed reachability to `(1, ..., 1)`, and Eulerianness of
  $W_k(n - 1)$ for $k \ge 3$ and odd $n \ge 3$.
- **Examples ($k = 3, n = 3$ and $k = 3, n = 4$)**: partition of $H_3(2)$, maximal
  $\mathcal{NAS}_3(3)$ `[1110012010112]`, and non-existence of a maximal $\mathcal{NAS}_3(4)$
  using only $4$-tuples of pseudoweight at most $6$.

## Main declarations

- `IsCircuitPairSelection`, `canonicalCircuitSelection`, `isCircuitPairSelection_canonical`
- `oddOrderEdgesOf`, `oddOrderSubgraphOf`, `oddOrderEdges`, `oddOrderSubgraph`,
  `belowHalfSubgraph_le_oddOrderSubgraph`
- `isAntinegative_oddOrderSubgraph`, `isBalanced_oddOrderSubgraph`,
  `reflTransGen_oddOrderSubgraph_allOnes`, `isEulerianSubgraph_oddOrderSubgraph`,
  `edgeCount_oddOrderSubgraph`, `exists_maximal_NAS_of_odd`
- `halfPseudoWeightSet_three_three_partition`, `isMaximalNAS_example_n3k3`,
  `not_exists_maximal_NAS_three_four_pseudoWeight_le_six` (all in `Papers.«arxiv-2603.25286»`)

## Source correspondence (`NAS_combined_260423_w_bbl.tex`)

- Construction 5.1 (`\label{the construction:n_odd}`), Lemma 5.6 (`\label{construction:n_odd}`),
  Theorem 5.7 (`\label{theorem:maximal_NAS_n_odd}`): odd-order construction and existence.
- Example 5.2 (`\label{example:n3k3}`): `halfPseudoWeightSet_three_three_partition`,
  `oddOrderEdges_three_three_eq`, `isMaximalNAS_example_n3k3`, `edgeSetOf_example_n3k3`.
- Section 5.3, Example 5.3: `ncard_belowHalfPseudoWeightSet_three_four`,
  `ncard_halfPseudoWeightSet_three_four`,
  `ncard_halfPseudoWeightSet_sdiff_selfNegative_three_four`,
  `not_exists_maximal_NAS_three_four_pseudoWeight_le_six`.
-/

public section

open Finset Function

namespace Papers.arxiv_2603_25286

section OddOrderConstruction

/-- A selection of one circuit from each `{C, negCircuit C}` pair in
`nonSelfNegCircuitSet k n`. -/
def IsCircuitPairSelection (k n : ℕ) (S : Set (Set (Fin n → ZMod k))) : Prop :=
  S ⊆ nonSelfNegCircuitSet k n ∧ ∀ C ∈ nonSelfNegCircuitSet k n, (C ∈ S ↔ negCircuit C ∉ S)

/-- Definitional unfolding of `IsCircuitPairSelection`. -/
lemma isCircuitPairSelection_def (k n : ℕ) (S : Set (Set (Fin n → ZMod k))) :
    IsCircuitPairSelection k n S =
      (S ⊆ nonSelfNegCircuitSet k n ∧
        ∀ C ∈ nonSelfNegCircuitSet k n, (C ∈ S ↔ negCircuit C ∉ S)) := by rfl

/-- Characterization of `IsCircuitPairSelection`. -/
@[grind =]
theorem isCircuitPairSelection_iff {k n : ℕ} {S : Set (Set (Fin n → ZMod k))} :
    IsCircuitPairSelection k n S ↔
      S ⊆ nonSelfNegCircuitSet k n ∧
        ∀ C ∈ nonSelfNegCircuitSet k n, (C ∈ S ↔ negCircuit C ∉ S) := by rfl

/-- Canonical integer representative of `x : ZMod k` (`x` for `k = 0`, `(x.val : ℤ)` for
`k > 0`). -/
def zmodIntRep {k : ℕ} (x : ZMod k) : ℤ :=
  match k with | 0 => x | _ + 1 => (x.val : ℤ)

/-- Definitional unfolding of `zmodIntRep`. -/
lemma zmodIntRep_def {k : ℕ} (x : ZMod k) :
    zmodIntRep x = match k with | 0 => x | _ + 1 => (x.val : ℤ) := by rfl

private theorem zmodIntRep_injective {k : ℕ} : Function.Injective (@zmodIntRep k) := by
  cases k with
  | zero => exact fun _ _ h ↦ h
  | succ k => exact fun _ _ h ↦ ZMod.val_injective (k + 1) (Int.ofNat.inj h)

/-- Strict lexicographic order on `Fin n → ZMod k` via `zmodIntRep`. -/
def tupleLexLt {k n : ℕ} (a b : Fin n → ZMod k) : Prop :=
  ∃ i : Fin n, (∀ j : Fin n, j < i → a j = b j) ∧ zmodIntRep (a i) < zmodIntRep (b i)

/-- Definitional unfolding of `tupleLexLt`. -/
lemma tupleLexLt_def {k n : ℕ} (a b : Fin n → ZMod k) :
    tupleLexLt a b = (∃ i : Fin n, (∀ j : Fin n, j < i → a j = b j) ∧
      zmodIntRep (a i) < zmodIntRep (b i)) := by rfl

/-- Characterization of `tupleLexLt`. -/
@[grind =]
theorem tupleLexLt_iff {k n : ℕ} {a b : Fin n → ZMod k} :
    tupleLexLt a b ↔ ∃ i : Fin n, (∀ j : Fin n, j < i → a j = b j) ∧
      zmodIntRep (a i) < zmodIntRep (b i) := by rfl

private def tupleLexKey {k n : ℕ} (a : Fin n → ZMod k) : Lex (Fin n → ℤ) :=
  toLex (fun i ↦ zmodIntRep (a i))

private theorem tupleLexKey_injective {k n : ℕ} : Function.Injective (@tupleLexKey k n) :=
  fun _ _ h ↦ funext fun i ↦ zmodIntRep_injective (congrFun (toLex.injective h) i)

private theorem tupleLexLt_iff_key {k n : ℕ} {a b : Fin n → ZMod k} :
    tupleLexLt a b ↔ tupleLexKey a < tupleLexKey b := by
  change (∃ i : Fin n, (∀ j : Fin n, j < i → a j = b j) ∧
    zmodIntRep (a i) < zmodIntRep (b i)) ↔
    Pi.Lex (· < ·) (· < ·) (fun i ↦ zmodIntRep (a i)) (fun i ↦ zmodIntRep (b i))
  simp only [Pi.Lex, zmodIntRep_injective.eq_iff]

private theorem tupleLexLt_asymm {k n : ℕ} {a b : Fin n → ZMod k}
    (h₁ : tupleLexLt a b) (h₂ : tupleLexLt b a) : False :=
  lt_asymm (tupleLexLt_iff_key.mp h₁) (tupleLexLt_iff_key.mp h₂)

private theorem tupleLexLt_trans {k n : ℕ} {a b c : Fin n → ZMod k}
    (h₁ : tupleLexLt a b) (h₂ : tupleLexLt b c) : tupleLexLt a c :=
  tupleLexLt_iff_key.mpr ((tupleLexLt_iff_key.mp h₁).trans (tupleLexLt_iff_key.mp h₂))

private theorem tupleLexLt_trichotomy {k n : ℕ} {a b : Fin n → ZMod k} (hne : a ≠ b) :
    tupleLexLt a b ∨ tupleLexLt b a := by
  rw [tupleLexLt_iff_key, tupleLexLt_iff_key]
  exact lt_or_gt_of_ne (fun h ↦ hne (tupleLexKey_injective h))

private theorem exists_min_tupleLexLt {k n : ℕ} {C : Set (Fin n → ZMod k)}
    (hfin : C.Finite) (hne : C.Nonempty) : ∃ a ∈ C, ∀ x ∈ C, a = x ∨ tupleLexLt a x := by
  classical
  let S := hfin.toFinset.image tupleLexKey
  have hS : S.Nonempty :=
    let ⟨x, hx⟩ := hne; ⟨_, Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hx)⟩
  obtain ⟨a, ha, hmin⟩ := Finset.mem_image.mp (S.min'_mem hS)
  refine ⟨a, hfin.mem_toFinset.mp ha, fun x hx ↦ ?_⟩
  rcases lt_or_eq_of_le (hmin ▸ S.min'_le (tupleLexKey x)
      (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hx))) with hlt | heq
  exacts [.inr (tupleLexLt_iff_key.mpr hlt), .inl (tupleLexKey_injective heq)]

/-- Canonical lexicographic pair selection on `nonSelfNegCircuitSet k n`: selects a circuit `C`
when its lexicographically smallest tuple is strictly smaller than every tuple of `negCircuit C`.
For `k = n = 3`, this selects `[0, 1, 2]` over `[0, 2, 1]`. -/
def canonicalCircuitSelection (k n : ℕ) : Set (Set (Fin n → ZMod k)) :=
  { C | C ∈ nonSelfNegCircuitSet k n ∧
    ∃ a ∈ C, (∀ x ∈ C, a = x ∨ tupleLexLt a x) ∧ ∀ y ∈ negCircuit C, tupleLexLt a y }

/-- Definitional unfolding of `canonicalCircuitSelection`. -/
lemma canonicalCircuitSelection_def (k n : ℕ) :
    canonicalCircuitSelection k n = { C | C ∈ nonSelfNegCircuitSet k n ∧
      ∃ a ∈ C, (∀ x ∈ C, a = x ∨ tupleLexLt a x) ∧ ∀ y ∈ negCircuit C, tupleLexLt a y } := by rfl

/-- Membership characterization for `canonicalCircuitSelection`. -/
@[simp, grind =]
theorem mem_canonicalCircuitSelection_iff {k n : ℕ} {C : Set (Fin n → ZMod k)} :
    C ∈ canonicalCircuitSelection k n ↔ C ∈ nonSelfNegCircuitSet k n ∧
      ∃ a ∈ C, (∀ x ∈ C, a = x ∨ tupleLexLt a x) ∧ ∀ y ∈ negCircuit C, tupleLexLt a y := by rfl

/-- For `3 ≤ k` and odd `n`, `canonicalCircuitSelection k n` selects exactly one circuit from each
`{C, negCircuit C}` pair in `nonSelfNegCircuitSet k n`. -/
theorem isCircuitPairSelection_canonical {k n : ℕ} (hk : 3 ≤ k) (hodd : Odd n) :
    IsCircuitPairSelection k n (canonicalCircuitSelection k n) := by
  refine ⟨fun _ h ↦ h.1, fun C hC ↦ ⟨fun hS hnegS ↦ ?_, fun hnot ↦ ?_⟩⟩
  · obtain ⟨_, a, ha, _, hlt_a⟩ := hS; obtain ⟨_, b, hb, _, hlt_b⟩ := hnegS
    rw [negCircuit_negCircuit] at hlt_b; exact tupleLexLt_asymm (hlt_a b hb) (hlt_b a ha)
  · obtain ⟨c, _, _, rfl⟩ := mem_nonSelfNegCircuitSet_iff.mp hC
    obtain ⟨a, ha, hmin_a⟩ :=
      exists_min_tupleLexLt (finite_circuitEdges c) ⟨c, self_mem_circuitEdges c⟩
    obtain ⟨b, hb, hmin_b⟩ := exists_min_tupleLexLt
      (negCircuit_circuitEdges c ▸ finite_circuitEdges (-c))
      ⟨-c, mem_negCircuit_iff.mpr (by rw [neg_neg]; exact self_mem_circuitEdges c)⟩
    have hne : a ≠ b := fun h ↦
      Set.disjoint_left.mp (disjoint_negCircuit_of_odd hodd hC) ha (h ▸ hb)
    rcases tupleLexLt_trichotomy hne with hab | hba
    · refine ⟨hC, a, ha, hmin_a, fun y hy ↦ ?_⟩
      rcases hmin_b y hy with rfl | hby; exacts [hab, tupleLexLt_trans hab hby]
    · refine False.elim (hnot ⟨(negCircuit_mem_nonSelfNegCircuitSet_iff hk).mpr hC,
        b, hb, hmin_b, fun y hy ↦ ?_⟩)
      rw [negCircuit_negCircuit] at hy
      rcases hmin_a y hy with rfl | hay; exacts [hba, tupleLexLt_trans hba hay]

/-- The edge set `F_k(n)` associated to a circuit pair selection `S`. -/
def oddOrderEdgesOf (k n : ℕ) (S : Set (Set (Fin n → ZMod k))) : Set (Fin n → ZMod k) :=
  belowHalfPseudoWeightSet k n ∪ ⋃₀ S

/-- Definitional unfolding of `oddOrderEdgesOf`. -/
lemma oddOrderEdgesOf_def (k n : ℕ) (S : Set (Set (Fin n → ZMod k))) :
    oddOrderEdgesOf k n S = belowHalfPseudoWeightSet k n ∪ ⋃₀ S := by rfl

/-- Membership characterization for `oddOrderEdgesOf`. -/
@[simp, grind =]
theorem mem_oddOrderEdgesOf_iff {k n : ℕ} {S : Set (Set (Fin n → ZMod k))}
    {u : Fin n → ZMod k} :
    u ∈ oddOrderEdgesOf k n S ↔ u ∈ belowHalfPseudoWeightSet k n ∨ ∃ C ∈ S, u ∈ C := by rfl

/-- The subgraph `W_k(m)` of `B_k(m)` associated to a circuit pair selection `S`. -/
def oddOrderSubgraphOf (k m : ℕ) (S : Set (Set (Fin (m + 1) → ZMod k))) :
    (deBruijnDigraphZMod k m).Subgraph :=
  subgraphOfEdges k m (oddOrderEdgesOf k (m + 1) S)

/-- Definitional unfolding of `oddOrderSubgraphOf`. -/
lemma oddOrderSubgraphOf_def (k m : ℕ) (S : Set (Set (Fin (m + 1) → ZMod k))) :
    oddOrderSubgraphOf k m S = subgraphOfEdges k m (oddOrderEdgesOf k (m + 1) S) := by rfl

/-- Edge label set of `oddOrderSubgraphOf k m S` for `1 ≤ m`. -/
@[simp]
theorem edgeSetOf_oddOrderSubgraphOf {k m : ℕ} (hm : 1 ≤ m)
    (S : Set (Set (Fin (m + 1) → ZMod k))) :
    edgeSetOf (oddOrderSubgraphOf k m S) = oddOrderEdgesOf k (m + 1) S := by
  rw [oddOrderSubgraphOf_def, edgeSetOf_subgraphOfEdges hm]

/-- `U_k(m)` is a subdigraph of `oddOrderSubgraphOf k m S`. -/
theorem belowHalfSubgraph_le_oddOrderSubgraphOf (k m : ℕ)
    (S : Set (Set (Fin (m + 1) → ZMod k))) :
    belowHalfSubgraph k m ≤ oddOrderSubgraphOf k m S := by
  rw [belowHalfSubgraph_def, oddOrderSubgraphOf_def, oddOrderEdgesOf_def]
  exact ⟨fun _ ⟨e, he, h⟩ ↦ ⟨e, .inl he, h⟩,
    fun _ _ ⟨hadj, e, he, hx, hy⟩ ↦ ⟨hadj, e, .inl he, hx, hy⟩⟩

/-- Canonical odd-order edge set `F_k(n)` using `canonicalCircuitSelection k n`. -/
def oddOrderEdges (k n : ℕ) : Set (Fin n → ZMod k) :=
  oddOrderEdgesOf k n (canonicalCircuitSelection k n)

/-- Definitional unfolding of `oddOrderEdges`. -/
lemma oddOrderEdges_def (k n : ℕ) :
    oddOrderEdges k n = oddOrderEdgesOf k n (canonicalCircuitSelection k n) := by rfl

/-- Membership characterization for `oddOrderEdges`. -/
@[simp, grind =]
theorem mem_oddOrderEdges_iff {k n : ℕ} {u : Fin n → ZMod k} :
    u ∈ oddOrderEdges k n ↔ u ∈ oddOrderEdgesOf k n (canonicalCircuitSelection k n) := by rfl

/-- Canonical odd-order subgraph `W_k(m)` of `B_k(m)`. -/
def oddOrderSubgraph (k m : ℕ) : (deBruijnDigraphZMod k m).Subgraph :=
  oddOrderSubgraphOf k m (canonicalCircuitSelection k (m + 1))

/-- Definitional unfolding of `oddOrderSubgraph`. -/
lemma oddOrderSubgraph_def (k m : ℕ) :
    oddOrderSubgraph k m = oddOrderSubgraphOf k m (canonicalCircuitSelection k (m + 1)) := by rfl

/-- For `1 ≤ m`, the edge label set of `oddOrderSubgraph k m` is `oddOrderEdges k (m + 1)`. -/
@[simp]
theorem edgeSetOf_oddOrderSubgraph {k m : ℕ} (hm : 1 ≤ m) :
    edgeSetOf (oddOrderSubgraph k m) = oddOrderEdges k (m + 1) := by
  rw [oddOrderSubgraph_def, edgeSetOf_oddOrderSubgraphOf hm, oddOrderEdges_def]

/-- `U_k(m)` is a subdigraph of `W_k(m)`. -/
theorem belowHalfSubgraph_le_oddOrderSubgraph (k m : ℕ) :
    belowHalfSubgraph k m ≤ oddOrderSubgraph k m := by
  rw [oddOrderSubgraph_def]; exact belowHalfSubgraph_le_oddOrderSubgraphOf k m _

/-- For any circuit pair selection `S` (`3 ≤ k`, `1 ≤ m`), `oddOrderSubgraphOf k m S` is
antinegative. -/
theorem isAntinegative_oddOrderSubgraphOf {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m)
    {S : Set (Set (Fin (m + 1) → ZMod k))}
    (hS : IsCircuitPairSelection k (m + 1) S) : IsAntinegative (oddOrderSubgraphOf k m S) := by
  rw [isAntinegative_iff_edgeSetOf hm, edgeSetOf_oddOrderSubgraphOf hm]
  intro e he hne; rw [mem_oddOrderEdgesOf_iff] at he hne
  rcases he with he_below | ⟨C, hCS, heC⟩
  · rcases hne with hne_below | ⟨C', hC'S, hneC'⟩
    · exact neg_not_mem_belowHalfPseudoWeightSet hk he_below hne_below
    · exact Set.disjoint_left.mp (disjoint_belowHalf_halfPseudoWeightSet k (m + 1)) he_below
        ((neg_mem_halfPseudoWeightSet_iff hk).mp
          (mem_nonSelfNegCircuitSet_of_mem (hS.1 hC'S) hneC').1)
  · obtain ⟨he_half, _, hCeq⟩ := mem_nonSelfNegCircuitSet_of_mem (hS.1 hCS) heC
    rcases hne with hne_below | ⟨C', hC'S, hneC'⟩
    · exact Set.disjoint_left.mp (disjoint_belowHalf_halfPseudoWeightSet k (m + 1))
        hne_below ((neg_mem_halfPseudoWeightSet_iff hk).mpr he_half)
    · obtain ⟨_, _, hC'eq⟩ := mem_nonSelfNegCircuitSet_of_mem (hS.1 hC'S) hneC'
      exact (hS.2 C (hS.1 hCS)).mp hCS
        ((show C' = negCircuit C by rw [hC'eq, hCeq, negCircuit_circuitEdges]) ▸ hC'S)

/-- For any circuit pair selection `S` (`3 ≤ k`), `oddOrderEdgesOf k n S` has cardinality
`(k ^ n - (if Odd k then 1 else 2 ^ n)) / 2 = nasBound k n`. -/
theorem ncard_oddOrderEdgesOf {k n : ℕ} (hk : 3 ≤ k)
    {S : Set (Set (Fin n → ZMod k))} (hS : IsCircuitPairSelection k n S) :
    (oddOrderEdgesOf k n S).ncard = nasBound k n := by
  have : NeZero k := ⟨by omega⟩
  let E := belowHalfPseudoWeightSet k n; let H := halfPseudoWeightSet k n
  let U := ⋃₀ S; let SN := selfNegativeSet k n
  have hU_sub : U ⊆ H \ SN := fun _ ⟨_, hCS, huC⟩ ↦
    let ⟨huH, hns, _⟩ := mem_nonSelfNegCircuitSet_of_mem (hS.1 hCS) huC; ⟨huH, hns⟩
  have hdisj_U : Disjoint U (Neg.neg '' U) := by
    rw [Set.disjoint_left]; rintro u ⟨C₁, hC₁S, hu₁⟩ ⟨v, ⟨C₂, hC₂S, hv₂⟩, hvu⟩
    have hu₂ : -u ∈ C₂ := (show -u = v by rw [← hvu, neg_neg]) ▸ hv₂
    obtain ⟨_, _, hC₁eq⟩ := mem_nonSelfNegCircuitSet_of_mem (hS.1 hC₁S) hu₁
    obtain ⟨_, _, hC₂eq⟩ := mem_nonSelfNegCircuitSet_of_mem (hS.1 hC₂S) hu₂
    have hneg : C₁ = negCircuit C₂ := by rw [hC₂eq, hC₁eq, negCircuit_circuitEdges, neg_neg]
    exact (hS.2 C₂ (hS.1 hC₂S)).mp hC₂S (hneg ▸ hC₁S)
  have hU_union : U ∪ Neg.neg '' U = H \ SN := by
    refine Set.Subset.antisymm (Set.union_subset hU_sub ?_) fun u ⟨huH, huSN⟩ ↦ ?_
    · rintro _ ⟨u, hu, rfl⟩; have hu' := hU_sub hu
      refine ⟨(neg_mem_halfPseudoWeightSet_iff hk).mpr hu'.1, fun hsn ↦ hu'.2 ?_⟩
      rw [mem_selfNegativeSet_iff, neg_neg] at hsn; exact hsn.symm
    · let C := circuitEdges u
      have hC : C ∈ nonSelfNegCircuitSet k n :=
        mem_nonSelfNegCircuitSet_iff.mpr ⟨u, huH, huSN, rfl⟩
      by_cases hCS : C ∈ S
      · exact .inl ⟨C, hCS, self_mem_circuitEdges u⟩
      · refine .inr ⟨-u, ⟨negCircuit C, by_contra fun hn ↦ hCS ((hS.2 C hC).mpr hn), ?_⟩,
          neg_neg u⟩
        rw [mem_negCircuit_iff, neg_neg]; exact self_mem_circuitEdges u
  have hncU : ∀ {A B : Set (Fin n → ZMod k)}, Disjoint A B → (A ∪ B).ncard = A.ncard + B.ncard :=
    fun h ↦ Set.ncard_union_eq h (Set.toFinite _) (Set.toFinite _)
  have hneg_c : ∀ A : Set (Fin n → ZMod k), (Neg.neg '' A).ncard = A.ncard :=
    fun A ↦ Set.ncard_image_of_injective A neg_injective
  have hcard_H : H.ncard = 2 * U.ncard + SN.ncard := by
    have h1 := hncU (disjoint_sdiff_self_left : Disjoint (H \ SN) SN)
    have hH : (H \ SN) ∪ SN = H :=
      Set.sdiff_union_of_subset (selfNegativeSet_subset_halfPseudoWeightSet hk)
    rw [hH] at h1; have h2 := hncU hdisj_U; rw [hU_union, hneg_c] at h2; omega
  have hdisj_EH : Disjoint E H := disjoint_belowHalf_halfPseudoWeightSet k n
  have hdisj_EN : Disjoint E (Neg.neg '' E) := Set.disjoint_left.mpr fun _ hu ⟨_, hv, h⟩ ↦
    neg_not_mem_belowHalfPseudoWeightSet hk hv (h ▸ hu)
  have hdisj_ENH : Disjoint (E ∪ Neg.neg '' E) H := Set.disjoint_union_left.mpr
    ⟨hdisj_EH, Set.disjoint_left.mpr fun _ ⟨_, hu, h⟩ hxH ↦
      Set.disjoint_left.mp hdisj_EH hu ((neg_mem_halfPseudoWeightSet_iff hk).mp (h ▸ hxH))⟩
  have huniv : (E ∪ Neg.neg '' E) ∪ H = Set.univ := by
    ext u; simp only [Set.mem_union, Set.mem_univ, iff_true]
    rcases lt_trichotomy (pseudoWeight u) ((n * k : ℚ) / 2) with hlt | heq | hgt
    · exact .inl (.inl (mem_belowHalfPseudoWeightSet_iff.mpr hlt))
    · exact .inr (mem_halfPseudoWeightSet_iff.mpr heq)
    · refine .inl (.inr ⟨-u, ?_, neg_neg u⟩)
      rw [mem_belowHalfPseudoWeightSet_iff, pseudoWeight_neg_eq hk u]; linarith
  have hcard_all : 2 * E.ncard + H.ncard = k ^ n := by
    have h1 := hncU hdisj_ENH; have h2 := hncU hdisj_EN; rw [hneg_c] at h2
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_fin, ZMod.card] at h1; omega
  have hcard_EU : (oddOrderEdgesOf k n S).ncard = E.ncard + U.ncard := oddOrderEdgesOf_def k n S ▸
    hncU (Set.disjoint_of_subset_right (hU_sub.trans Set.sdiff_subset) hdisj_EH)
  have hSN_card : SN.ncard = if Odd k then 1 else 2 ^ n := ncard_selfNegativeSet hk n
  rw [nasBound_def]; omega

/-- Edge count of `oddOrderSubgraphOf k m S` equals `nasBound k (m + 1)` (`3 ≤ k`, `1 ≤ m`). -/
theorem edgeCount_oddOrderSubgraphOf {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m)
    {S : Set (Set (Fin (m + 1) → ZMod k))}
    (hS : IsCircuitPairSelection k (m + 1) S) :
    edgeCount (oddOrderSubgraphOf k m S) = nasBound k (m + 1) := by
  rw [edgeCount_def, edgeSetOf_oddOrderSubgraphOf hm]
  exact ncard_oddOrderEdgesOf hk hS

/-- For any circuit pair selection `S` (`1 ≤ m`), `oddOrderSubgraphOf k m S` is balanced. -/
theorem isBalanced_oddOrderSubgraphOf {k m : ℕ} [Fintype (ZMod k)] (hm : 1 ≤ m)
    {S : Set (Set (Fin (m + 1) → ZMod k))}
    (hS : IsCircuitPairSelection k (m + 1) S) :
    (oddOrderSubgraphOf k m S).spanningCoe.IsBalanced := by
  classical
  let T : Finset (Set (Fin (m + 1) → ZMod k)) := S.toFinset
  have hT_bal : ∀ T' : Finset (Set (Fin (m + 1) → ZMod k)),
      (∀ C ∈ T', C ∈ nonSelfNegCircuitSet k (m + 1)) →
      (T' : Set (Set (Fin (m + 1) → ZMod k))).PairwiseDisjoint id →
      (subgraphOfEdges k m (⋃₀ (T' : Set _))).spanningCoe.IsBalanced := fun T' ↦ by
    induction T' using Finset.induction with
    | empty =>
      intro _ _
      simp [show (subgraphOfEdges k m ∅).spanningCoe = ⊥ by
        ext x y; simp [subgraphOfEdges_adj_iff hm], Digraph.isBalanced_bot]
    | @insert C T' hCT ih =>
      intro hmem hdisj
      rw [Finset.coe_insert, Set.sUnion_insert, spanningCoe_subgraphOfEdges_union]
      have hC_bal : (subgraphOfEdges k m C).spanningCoe.IsBalanced := by
        obtain ⟨a, _, _, rfl⟩ :=
          mem_nonSelfNegCircuitSet_iff.mp (hmem C (Finset.mem_insert_self C T'))
        rw [← circuitSubgraph_def]; exact isBalanced_circuitSubgraph hm a
      refine hC_bal.sup_of_disjoint (disjoint_spanningCoe_subgraphOfEdges hm ?_)
        (ih (fun D hD ↦ hmem D (Finset.mem_insert_of_mem hD))
          (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert C T'))))
      rw [Set.disjoint_sUnion_right]
      exact fun D hD ↦ hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self C T'))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hD)) (fun heq ↦ hCT (heq ▸ hD))
  have hT_disj : (T : Set (Set (Fin (m + 1) → ZMod k))).PairwiseDisjoint id := by
    intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨a₁, _, _, rfl⟩ := mem_nonSelfNegCircuitSet_iff.mp (hS.1 (Set.mem_toFinset.mp hC₁))
    obtain ⟨a₂, _, _, rfl⟩ := mem_nonSelfNegCircuitSet_iff.mp (hS.1 (Set.mem_toFinset.mp hC₂))
    exact (circuitEdges_eq_or_disjoint a₁ a₂).resolve_left hne
  have hU_bal := hT_bal T (fun C hC ↦ hS.1 (Set.mem_toFinset.mp hC)) hT_disj
  rw [Set.coe_toFinset S] at hU_bal
  have hdisj_EU : Disjoint (belowHalfPseudoWeightSet k (m + 1)) (⋃₀ S) :=
    Set.disjoint_sUnion_right.mpr fun _ hC ↦ by
      obtain ⟨a, ha, _, rfl⟩ := mem_nonSelfNegCircuitSet_iff.mp (hS.1 hC)
      exact Set.disjoint_of_subset_right (circuitEdges_subset_halfPseudoWeightSet ha)
        (disjoint_belowHalf_halfPseudoWeightSet k (m + 1))
  rw [oddOrderSubgraphOf_def, oddOrderEdgesOf_def, spanningCoe_subgraphOfEdges_union]
  exact (isBalanced_belowHalfSubgraph hm).sup_of_disjoint
    (disjoint_spanningCoe_subgraphOfEdges hm hdisj_EU) hU_bal

private lemma reflTransGen_mono_subgraph {k m : ℕ}
    {H₁ H₂ : (deBruijnDigraphZMod k m).Subgraph} (hle : H₁ ≤ H₂) {u v : Fin m → ZMod k}
    (h : Relation.ReflTransGen H₁.Adj u v) : Relation.ReflTransGen H₂.Adj u v := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact ih.tail (hle.2 he)

/-- Every vertex in `oddOrderSubgraphOf k m S` (`3 ≤ k`, `1 ≤ m`) has a directed walk in
`oddOrderSubgraphOf k m S` to the all-ones vertex `(1, ..., 1)`. -/
theorem reflTransGen_oddOrderSubgraphOf_allOnes {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m)
    {S : Set (Set (Fin (m + 1) → ZMod k))}
    (hS : IsCircuitPairSelection k (m + 1) S) {v : Fin m → ZMod k}
    (hv : v ∈ (oddOrderSubgraphOf k m S).verts) :
    Relation.ReflTransGen (oddOrderSubgraphOf k m S).Adj v (fun _ : Fin m ↦ (1 : ZMod k)) := by
  have hm1 : 1 ≤ m := hm
  have hle_below := belowHalfSubgraph_le_oddOrderSubgraphOf k m S
  rw [oddOrderSubgraphOf_def, oddOrderEdgesOf_def] at hv
  obtain ⟨e, he, hve⟩ := hv
  rcases he with he_below | ⟨C, hCS, heC⟩
  · exact reflTransGen_mono_subgraph hle_below
      (reflTransGen_belowHalfSubgraph_allOnes hk hm1 ⟨e, he_below, hve⟩)
  · obtain ⟨he_half, _, hCeq⟩ := mem_nonSelfNegCircuitSet_of_mem (hS.1 hCS) heC
    have hex_ge : ∃ j : Fin (m + 1), (k : ℚ) / 2 ≤ symbolPseudoWeight (e j) := by
      by_contra hlt; push Not at hlt
      have hsum_lt : pseudoWeight e < ((m + 1) * k : ℚ) / 2 := calc
        pseudoWeight e = ∑ j : Fin (m + 1), symbolPseudoWeight (e j) := rfl
        _ < ∑ _j : Fin (m + 1), (k : ℚ) / 2 :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ ↦ hlt j)
        _ = ((m + 1) * k : ℚ) / 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      rw [mem_halfPseudoWeightSet_iff] at he_half; push_cast at he_half; linarith
    obtain ⟨j, _⟩ := hex_ge
    let e' : Fin (m + 1) → ZMod k := cycShift e (j.1 + 1)
    have he'_last : e' (Fin.last m) = e j := by
      dsimp only [e']; rw [cycShift_apply_of_pos (Nat.succ_pos m)]
      congr 1; ext; simp only [Fin.val_last]
      rw [show m + (j.1 + 1) = j.1 + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    have hpw_e' : pseudoWeight e' = ((m + 1 : ℕ) * k : ℚ) / 2 := by
      dsimp only [e']; rw [pseudoWeight_cycShift]; exact mem_halfPseudoWeightSet_iff.mp he_half
    have hpw_src : pseudoWeight (edgeSrc e') ≤ (m * k : ℚ) / 2 := by
      have hpw : pseudoWeight (Fin.snoc (edgeSrc e') (e' (Fin.last m))) = pseudoWeight e' :=
        congrArg pseudoWeight (Fin.snoc_init_self e')
      rw [pseudoWeight_snoc, he'_last, hpw_e'] at hpw; push_cast at hpw ⊢; linarith
    have hle_circ : circuitSubgraph k m e ≤ oddOrderSubgraphOf k m S := by
      have hsub : circuitEdges e ⊆ oddOrderEdgesOf k (m + 1) S :=
        fun _ hx ↦ .inr ⟨C, hCS, hCeq ▸ hx⟩
      rw [circuitSubgraph_def, oddOrderSubgraphOf_def]
      exact ⟨fun _ ⟨d, hd, hu⟩ ↦ ⟨d, hsub hd, hu⟩,
        fun _ _ ⟨hadj, d, hd, hx, hy⟩ ↦ ⟨hadj, d, hsub hd, hx, hy⟩⟩
    have hwalk_circ : Relation.ReflTransGen (circuitSubgraph k m e).Adj v (edgeSrc e') := by
      rcases hve with rfl | rfl
      · simpa only [cycShift_zero] using reflTransGen_circuitSubgraph_shift hm1 e 0 (j.1 + 1)
      · rw [← edgeSrc_cycShift_one]; exact reflTransGen_circuitSubgraph_shift hm1 e 1 (j.1 + 1)
    exact (reflTransGen_mono_subgraph hle_circ hwalk_circ).trans
      (reflTransGen_mono_subgraph hle_below
        (reflTransGen_belowHalfSubgraph_allOnes_of_le hk hm1 hpw_src).2)

/-- For any circuit pair selection `S` (`3 ≤ k`, `1 ≤ m`), `oddOrderSubgraphOf k m S` is an
Eulerian subgraph of `B_k(m)`. -/
theorem isEulerianSubgraph_oddOrderSubgraphOf {k m : ℕ} [Fintype (ZMod k)] (hk : 3 ≤ k)
    (hm : 1 ≤ m) {S : Set (Set (Fin (m + 1) → ZMod k))}
    (hS : IsCircuitPairSelection k (m + 1) S) :
    IsEulerianSubgraph (oddOrderSubgraphOf k m S) := by
  refine ⟨isBalanced_oddOrderSubgraphOf hm hS, ?_⟩
  have h1_mem : (fun _ : Fin m ↦ (1 : ZMod k)) ∈ (oddOrderSubgraphOf k m S).verts :=
    (belowHalfSubgraph_le_oddOrderSubgraphOf k m S).1
      ⟨fun _ : Fin (m + 1) ↦ (1 : ZMod k), allOnes_mem_belowHalfPseudoWeightSet hk (by omega),
        .inl (by ext i; rfl)⟩
  exact connected_coe_of_forall_reflTransGen (oddOrderSubgraphOf k m S) ⟨_, h1_mem⟩ _
    (fun _ hv ↦ reflTransGen_oddOrderSubgraphOf_allOnes hk hm hS hv)

/-- For `3 ≤ k` and odd `n ≥ 3`, `W_k(n - 1)` is antinegative. -/
theorem isAntinegative_oddOrderSubgraph {k n : ℕ} (hk : 3 ≤ k) (hn3 : 3 ≤ n) (hodd : Odd n) :
    IsAntinegative (oddOrderSubgraph k (n - 1)) := by
  have hn : n - 1 + 1 = n := by omega
  exact oddOrderSubgraph_def k (n - 1) ▸ isAntinegative_oddOrderSubgraphOf hk (by omega)
    (isCircuitPairSelection_canonical hk (hn ▸ hodd))

/-- For `3 ≤ k` and odd `n`, `F_k(n)` has cardinality `nasBound k n`. -/
theorem ncard_oddOrderEdges {k n : ℕ} (hk : 3 ≤ k) (hodd : Odd n) :
    (oddOrderEdges k n).ncard = nasBound k n :=
  oddOrderEdges_def k n ▸ ncard_oddOrderEdgesOf hk
    (isCircuitPairSelection_canonical hk hodd)

/-- For `3 ≤ k` and odd `n ≥ 3`, `W_k(n - 1)` has `nasBound k n` edges. -/
theorem edgeCount_oddOrderSubgraph {k n : ℕ} (hk : 3 ≤ k) (hn3 : 3 ≤ n) (hodd : Odd n) :
    edgeCount (oddOrderSubgraph k (n - 1)) = nasBound k n := by
  have hn : n - 1 + 1 = n := by omega
  rw [oddOrderSubgraph_def]
  exact (edgeCount_oddOrderSubgraphOf hk (by omega : 1 ≤ n - 1)
    (isCircuitPairSelection_canonical hk (hn ▸ hodd))).trans (congrArg _ hn)

/-- For `3 ≤ k` and odd `n ≥ 3`, `W_k(n - 1)` is balanced. -/
theorem isBalanced_oddOrderSubgraph {k n : ℕ} [Fintype (ZMod k)] (hk : 3 ≤ k) (hn3 : 3 ≤ n)
    (hodd : Odd n) : (oddOrderSubgraph k (n - 1)).spanningCoe.IsBalanced := by
  have hn : n - 1 + 1 = n := by omega
  exact oddOrderSubgraph_def k (n - 1) ▸ isBalanced_oddOrderSubgraphOf (by omega)
    (isCircuitPairSelection_canonical hk (hn ▸ hodd))

/-- Every vertex in `W_k(n - 1).verts` (`3 ≤ k`, odd `n ≥ 3`) has a directed walk in `W_k(n - 1)`
to `(1, ..., 1)`. -/
theorem reflTransGen_oddOrderSubgraph_allOnes {k n : ℕ} (hk : 3 ≤ k) (hn3 : 3 ≤ n)
    (hodd : Odd n) {v : Fin (n - 1) → ZMod k} (hv : v ∈ (oddOrderSubgraph k (n - 1)).verts) :
    Relation.ReflTransGen (oddOrderSubgraph k (n - 1)).Adj v
      (fun _ : Fin (n - 1) ↦ (1 : ZMod k)) := by
  have hn : n - 1 + 1 = n := by omega
  rw [oddOrderSubgraph_def] at hv ⊢
  exact reflTransGen_oddOrderSubgraphOf_allOnes hk (by omega)
    (isCircuitPairSelection_canonical hk (hn ▸ hodd)) hv

/-- For `3 ≤ k` and odd `n ≥ 3`, `W_k(n - 1)` is an Eulerian subgraph of `B_k(n - 1)`. -/
theorem isEulerianSubgraph_oddOrderSubgraph {k n : ℕ} [Fintype (ZMod k)] (hk : 3 ≤ k)
    (hn3 : 3 ≤ n) (hodd : Odd n) : IsEulerianSubgraph (oddOrderSubgraph k (n - 1)) := by
  have hn : n - 1 + 1 = n := by omega
  exact oddOrderSubgraph_def k (n - 1) ▸ isEulerianSubgraph_oddOrderSubgraphOf hk (by omega)
    (isCircuitPairSelection_canonical hk (hn ▸ hodd))

/-- Existence of a maximal `k`-ary Negative Avoiding Sequence of span `n` whenever `3 ≤ k` and
`n ≥ 3` is odd. -/
theorem exists_maximal_NAS_of_odd {k n : ℕ} (hk : 3 ≤ k) (hn3 : 3 ≤ n) (hodd : Odd n) :
    ExistsMaximalNAS k n := by
  have : NeZero k := ⟨by omega⟩
  have hm_pos : 1 ≤ nasBound k n := by
    rw [← edgeCount_oddOrderSubgraph hk hn3 hodd, edgeCount_def]
    refine (Set.ncard_pos (Set.toFinite _)).mpr ⟨fun _ ↦ 1, ?_⟩
    rw [edgeSetOf_oddOrderSubgraph (by omega), oddOrderEdges_def, mem_oddOrderEdgesOf_iff]
    exact .inl (allOnes_mem_belowHalfPseudoWeightSet hk (by omega))
  obtain ⟨S, hnas, _⟩ := exists_isNAS_of_eulerianSubgraph (by omega : 2 ≤ n) hm_pos
    (isAntinegative_oddOrderSubgraph hk hn3 hodd)
    (isEulerianSubgraph_oddOrderSubgraph hk hn3 hodd)
    (edgeCount_oddOrderSubgraph hk hn3 hodd)
  exact ⟨nasBound k n, S, hnas, rfl⟩

end OddOrderConstruction

section Examples

/-- Partition of `H_3(2)` into `[0, 0, 0]`, `[0, 1, 2]`, and `[0, 2, 1]` of periods `1`, `3`, and
`3`, together with the exact descriptions of `nonSelfNegCircuitSet 3 3` and
`canonicalCircuitSelection 3 3`. -/
theorem halfPseudoWeightSet_three_three_partition :
    (halfPseudoWeightSet 3 3).ncard = 7 ∧
      halfPseudoWeightSet 3 3 = circuitEdges (![0, 0, 0] : Fin 3 → ZMod 3) ∪
        circuitEdges (![0, 1, 2] : Fin 3 → ZMod 3) ∪
        circuitEdges (![0, 2, 1] : Fin 3 → ZMod 3) ∧
      Disjoint (circuitEdges (![0, 0, 0] : Fin 3 → ZMod 3))
        (circuitEdges (![0, 1, 2] : Fin 3 → ZMod 3)) ∧
      Disjoint (circuitEdges (![0, 0, 0] : Fin 3 → ZMod 3))
        (circuitEdges (![0, 2, 1] : Fin 3 → ZMod 3)) ∧
      Disjoint (circuitEdges (![0, 1, 2] : Fin 3 → ZMod 3))
        (circuitEdges (![0, 2, 1] : Fin 3 → ZMod 3)) ∧
      circuitPeriod (by omega : 1 ≤ 3) (![0, 0, 0] : Fin 3 → ZMod 3) = 1 ∧
      circuitPeriod (by omega : 1 ≤ 3) (![0, 1, 2] : Fin 3 → ZMod 3) = 3 ∧
      circuitPeriod (by omega : 1 ≤ 3) (![0, 2, 1] : Fin 3 → ZMod 3) = 3 ∧
      nonSelfNegCircuitSet 3 3 = {circuitEdges (![0, 1, 2] : Fin 3 → ZMod 3),
        circuitEdges (![0, 2, 1] : Fin 3 → ZMod 3)} ∧
      canonicalCircuitSelection 3 3 = {circuitEdges (![0, 1, 2] : Fin 3 → ZMod 3)} := by
  let a₀ : Fin 3 → ZMod 3 := ![0, 0, 0]
  let a₁ : Fin 3 → ZMod 3 := ![0, 1, 2]; let a₂ : Fin 3 → ZMod 3 := ![0, 2, 1]
  have hcard : (halfPseudoWeightSet 3 3).ncard = 7 := by
    rw [show halfPseudoWeightSet 3 3 = ↑(Finset.univ.filter
        fun u : Fin 3 → ZMod 3 ↦ twoTimesPseudoWeight u = 3 * 3) by
      ext u; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_halfPseudoWeightSet_iff, pseudoWeight_eq_half_iff], Set.ncard_coe_finset]; decide
  have hpart : halfPseudoWeightSet 3 3 = circuitEdges a₀ ∪ circuitEdges a₁ ∪ circuitEdges a₂ := by
    ext u; simp only [Set.mem_union, mem_halfPseudoWeightSet_iff, pseudoWeight_eq_half_iff,
      mem_circuitEdges_iff_fin (by omega : 0 < 3), funext_iff,
      cycShift_apply_of_pos (by omega : 0 < 3)]; revert u; decide
  have hdisj : Disjoint (circuitEdges a₀) (circuitEdges a₁) ∧
      Disjoint (circuitEdges a₀) (circuitEdges a₂) ∧
      Disjoint (circuitEdges a₁) (circuitEdges a₂) := by
    simp only [Set.disjoint_left, mem_circuitEdges_iff_fin (by omega : 0 < 3), funext_iff,
      cycShift_apply_of_pos (by omega : 0 < 3)]; decide
  have hper : circuitPeriod (by omega : 1 ≤ 3) a₀ = 1 ∧
      circuitPeriod (by omega : 1 ≤ 3) a₁ = 3 ∧
      circuitPeriod (by omega : 1 ≤ 3) a₂ = 3 := by
    have h3 : ∀ a : Fin 3 → ZMod 3, cycShift a 1 ≠ a → cycShift a 2 ≠ a →
        circuitPeriod (by omega : 1 ≤ 3) a = 3 := fun a h1 h2 ↦
      (circuitPeriod_eq_iff _ _).mpr ⟨by omega, cycShift_n a, fun c _ _ _ ↦ by
        rcases (show c = 1 ∨ c = 2 by omega) with rfl | rfl <;> contradiction⟩
    refine ⟨(circuitPeriod_eq_iff _ _).mpr ⟨by omega, ?_, fun _ _ _ ↦ by omega⟩,
      h3 a₁ ?_ ?_, h3 a₂ ?_ ?_⟩
    · ext i; rw [cycShift_apply_of_pos (by omega : 0 < 3)]; fin_cases i <;> decide
    all_goals simp only [ne_eq, funext_iff, cycShift_apply_of_pos (by omega : 0 < 3)]; decide
  have hcstar : nonSelfNegCircuitSet 3 3 = {circuitEdges a₁, circuitEdges a₂} := by
    ext C; simp only [mem_nonSelfNegCircuitSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, hns, rfl⟩; rw [hpart] at ha
      rcases ha with (ha₀ | ha₁) | ha₂
      · exfalso; obtain ⟨c, rfl⟩ := (mem_circuitEdges_iff_fin (by omega : 0 < 3)).mp ha₀
        apply hns; rw [isSelfNegative_iff]
        simp only [funext_iff, Pi.neg_apply, cycShift_apply_of_pos (by omega : 0 < 3)]
        fin_cases c <;> decide
      exacts [.inl (circuitEdges_eq_of_mem ha₁), .inr (circuitEdges_eq_of_mem ha₂)]
    · rintro (rfl | rfl)
      exacts [⟨a₁, (by rw [mem_halfPseudoWeightSet_iff, pseudoWeight_eq_half_iff]; decide),
          (by rw [isSelfNegative_iff]; decide), rfl⟩,
        ⟨a₂, (by rw [mem_halfPseudoWeightSet_iff, pseudoWeight_eq_half_iff]; decide),
          (by rw [isSelfNegative_iff]; decide), rfl⟩]
  have hneg12 : negCircuit (circuitEdges a₁) = circuitEdges a₂ := by
    rw [negCircuit_circuitEdges]; congr 1; decide
  have ha₁_sel : circuitEdges a₁ ∈ canonicalCircuitSelection 3 3 := by
    have hlt0 : ∀ y : Fin 3 → ZMod 3, zmodIntRep (a₁ 0) < zmodIntRep (y 0) →
        tupleLexLt a₁ y := fun y hy ↦ ⟨0, fun _ hj ↦ absurd hj (Fin.not_lt_zero _), hy⟩
    refine ⟨by rw [hcstar]; exact .inl rfl, a₁, self_mem_circuitEdges a₁, ?_, ?_⟩
    · intro x hx; obtain ⟨c, rfl⟩ := (mem_circuitEdges_iff_fin (by omega : 0 < 3)).mp hx
      fin_cases c
      · exact .inl (cycShift_zero a₁).symm
      all_goals exact .inr (hlt0 _ (by rw [cycShift_apply_of_pos (by omega : 0 < 3)]; decide))
    · intro y hy
      obtain ⟨c, rfl⟩ := (mem_circuitEdges_iff_fin (by omega : 0 < 3)).mp (hneg12 ▸ hy)
      fin_cases c
      · refine ⟨1, fun j hj ↦ ?_, by rw [cycShift_apply_of_pos (by omega : 0 < 3)]; decide⟩
        obtain rfl : j = 0 := Fin.ext (by omega)
        rw [cycShift_apply_of_pos (by omega : 0 < 3)]; decide
      all_goals exact hlt0 _ (by rw [cycShift_apply_of_pos (by omega : 0 < 3)]; decide)
  have hcan : canonicalCircuitSelection 3 3 = {circuitEdges a₁} := by
    ext C; refine ⟨fun hC ↦ ?_, fun hC ↦ by rw [Set.mem_singleton_iff.mp hC]; exact ha₁_sel⟩
    have hCm := hC.1; rw [hcstar] at hCm
    rcases hCm with rfl | rfl
    · exact rfl
    · exact absurd (hneg12 ▸ hC) (((isCircuitPairSelection_canonical (by omega : 3 ≤ 3)
        (by decide : Odd 3)).2 _ (hcstar ▸ .inl rfl)).mp ha₁_sel)
  exact ⟨hcard, hpart, hdisj.1, hdisj.2.1, hdisj.2.2, hper.1, hper.2.1, hper.2.2, hcstar, hcan⟩

/-- The explicit edge set `oddOrderEdges 3 3` equals `belowHalfPseudoWeightSet 3 3` together with
the circuit `[0, 1, 2]`. -/
theorem oddOrderEdges_three_three_eq : oddOrderEdges 3 3 =
    belowHalfPseudoWeightSet 3 3 ∪ circuitEdges (![0, 1, 2] : Fin 3 → ZMod 3) := by
  rw [oddOrderEdges_def, oddOrderEdgesOf_def,
    halfPseudoWeightSet_three_three_partition.2.2.2.2.2.2.2.2.2, Set.sUnion_singleton]

/-- `[1, 1, 1, 0, 0, 1, 2, 0, 1, 0, 1, 1, 2]` is a maximal `3`-ary Negative Avoiding Sequence of
span `3` and period `13`. -/
theorem isMaximalNAS_example_n3k3 :
    IsMaximalNAS 3 3 13 (listCycleSeq [1, 1, 1, 0, 0, 1, 2, 0, 1, 0, 1, 1, 2]) := by
  refine ⟨(isNAS_listCycleSeq_iff [1, 1, 1, 0, 0, 1, 2, 0, 1, 0, 1, 1, 2]
    (by decide)).mpr ⟨by decide, by decide⟩, ?_⟩
  rw [nasBound_of_odd (by decide)]; decide

/-- The edge set of `[1, 1, 1, 0, 0, 1, 2, 0, 1, 0, 1, 1, 2]` equals `oddOrderEdges 3 3`. -/
theorem edgeSetOf_example_n3k3 :
    edgeSetOf (edgeGraph 3 3 13 (listCycleSeq [1, 1, 1, 0, 0, 1, 2, 0, 1, 0, 1, 1, 2])) =
      oddOrderEdges 3 3 := by
  rw [oddOrderEdges_three_three_eq]; ext e
  simp only [edgeSetOf_edgeGraph (by decide : 2 ≤ 3), Set.mem_union,
    mem_belowHalfPseudoWeightSet_iff, pseudoWeight_lt_half_iff,
    mem_circuitEdges_iff_fin (by omega : 0 < 3), funext_iff,
    cycShift_apply_of_pos (by omega : 0 < 3)]
  revert e; decide

/-- There are `31` ternary `4`-tuples of pseudoweight strictly less than `6`. -/
theorem ncard_belowHalfPseudoWeightSet_three_four :
    (belowHalfPseudoWeightSet 3 4).ncard = 31 := by
  rw [show belowHalfPseudoWeightSet 3 4 = ↑(Finset.univ.filter
      fun u : Fin 4 → ZMod 3 ↦ twoTimesPseudoWeight u < 4 * 3) by
    ext u; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_belowHalfPseudoWeightSet_iff, pseudoWeight_lt_half_iff], Set.ncard_coe_finset]; decide

/-- There are `19` ternary `4`-tuples of pseudoweight equal to `6` (namely `(0, 0, 0, 0)` and
`18` non-self-negative tuples). -/
theorem ncard_halfPseudoWeightSet_three_four :
    (halfPseudoWeightSet 3 4).ncard = 19 := by
  rw [show halfPseudoWeightSet 3 4 = ↑(Finset.univ.filter
      fun u : Fin 4 → ZMod 3 ↦ twoTimesPseudoWeight u = 4 * 3) by
    ext u; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_halfPseudoWeightSet_iff, pseudoWeight_eq_half_iff], Set.ncard_coe_finset]; decide

/-- There are `18` non-self-negative ternary `4`-tuples of pseudoweight equal to `6`. -/
theorem ncard_halfPseudoWeightSet_sdiff_selfNegative_three_four :
    (halfPseudoWeightSet 3 4 \ selfNegativeSet 3 4).ncard = 18 := by
  rw [show halfPseudoWeightSet 3 4 \ selfNegativeSet 3 4 = ↑(Finset.univ.filter
      fun u : Fin 4 → ZMod 3 ↦ twoTimesPseudoWeight u = 4 * 3 ∧ u ≠ -u) by
    ext u; simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_halfPseudoWeightSet_iff, pseudoWeight_eq_half_iff, mem_selfNegativeSet_iff],
    Set.ncard_coe_finset]; decide

/-- No maximal `3`-ary Negative Avoiding Sequence of span `4` contains only `4`-tuples of
pseudoweight at most `6`. -/
theorem not_exists_maximal_NAS_three_four_pseudoWeight_le_six :
    ¬ ∃ m S, IsMaximalNAS 3 4 m S ∧ ∀ i, pseudoWeight (window S 4 i) ≤ 6 := by
  rintro ⟨m, S, ⟨hnas, hm_eq⟩, hle⟩
  have hm40 : m = 40 := by rw [hm_eq, nasBound_of_odd (by decide)]; decide
  subst hm40
  have hinj : Set.InjOn (window S 4) (Finset.range 40) := fun i hi j hj hij ↦
    Nat.ModEq.eq_of_lt_of_lt (hnas.1.2.2 i j hij)
      (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  let E : Finset (Fin 4 → ZMod 3) := (Finset.range 40).image (window S 4)
  let negE := E.image Neg.neg
  have hdisj : Disjoint E negE := Finset.disjoint_left.mpr fun _ hxE hxn ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxE
    obtain ⟨y, hyE, hyx⟩ := Finset.mem_image.mp hxn
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyE; exact hnas.2 i j hyx.symm
  have hsub : E ∪ negE ⊆ Finset.univ.erase (0 : Fin 4 → ZMod 3) := fun x hx ↦ by
    refine Finset.mem_erase.mpr ⟨fun hx0 ↦ ?_, Finset.mem_univ x⟩; subst hx0
    rcases Finset.mem_union.mp hx with hxE | hxn
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hxE; exact hnas.2 i i (by simp [hi])
    · obtain ⟨y, hyE, hy0⟩ := Finset.mem_image.mp hxn
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hyE
      exact hnas.2 j j (by simp [neg_eq_zero.mp (hj.symm ▸ hy0)])
  have heq_univ : E ∪ negE = Finset.univ.erase (0 : Fin 4 → ZMod 3) := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective E neg_injective,
      Finset.card_image_of_injOn hinj, Finset.card_range,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]; decide
  have hno212 : ∀ j : ℕ, window S 3 j ≠ ![2, 1, 2] := fun j hj ↦ by
    have h0 : S j = 2 := by simpa [window_apply] using congrFun hj 0
    have h1 : S (j + 1) = 1 := by simpa [window_apply] using congrFun hj 1
    have h2 : S (j + 2) = 2 := by simpa [window_apply] using congrFun hj 2
    have h4_eq : window S 4 j = Fin.snoc (![2, 1, 2] : Fin 3 → ZMod 3) (S (j + 3)) := by
      ext r; fin_cases r <;> simp [window_apply, h0, h1, h2]
    have hprev_eq : window S 4 (j + 39) =
        Fin.cons (S (j + 39)) (![2, 1, 2] : Fin 3 → ZMod 3) := by
      ext r; fin_cases r <;> simp [window_apply]
      · simpa [show j + 39 + 1 = j + 40 by omega, hnas.1.2.1 j] using h0
      · simpa [show j + 39 + 2 = j + 1 + 40 by omega, hnas.1.2.1 (j + 1)] using h1
      · simpa [show j + 39 + 3 = j + 2 + 40 by omega, hnas.1.2.1 (j + 2)] using h2
    have hpw212 : pseudoWeight (![2, 1, 2] : Fin 3 → ZMod 3) = 5 := by
      have h := twoTimesPseudoWeight_cast (![2, 1, 2] : Fin 3 → ZMod 3)
      rw [show twoTimesPseudoWeight _ = 10 by decide] at h; norm_num at h; linarith
    have hsym1 : ∀ x : ZMod 3, symbolPseudoWeight x ≤ 1 → x = 1 := fun x hx ↦
      (by decide : ∀ y : ZMod 3, twoTimesSymbolPseudoWeight y ≤ 2 → y = 1) x
        (Nat.cast_le (α := ℚ).mp <| by rw [twoTimesSymbolPseudoWeight_cast]; push_cast; linarith)
    have hle_next : symbolPseudoWeight (S (j + 3)) ≤ 1 := by
      have h4 := hle j; rw [h4_eq, pseudoWeight_snoc, hpw212] at h4; linarith
    have hle_prev : symbolPseudoWeight (S (j + 39)) ≤ 1 := by
      have hp := hle (j + 39); rw [hprev_eq, pseudoWeight_cons, hpw212] at hp; linarith
    exact hnas.2 (j + 39) j (by
      rw [show window S 4 (j + 39) = ![1, 2, 1, 2] by rw [hprev_eq, hsym1 _ hle_prev]; decide,
        show window S 4 j = ![2, 1, 2, 1] by rw [h4_eq, hsym1 _ hle_next]; decide]; decide)
  rcases Finset.mem_union.mp (heq_univ ▸ Finset.mem_erase.mpr
      ⟨by decide, Finset.mem_univ _⟩ : (![1, 2, 1, 2] : Fin 4 → ZMod 3) ∈ E ∪ negE) with
      h1212 | h2121
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1212
    refine hno212 (i + 1) (funext fun r ↦ ?_)
    have h := congrFun hi ⟨r.1 + 1, by omega⟩
    fin_cases r <;> simpa [window_apply, add_assoc] using h
  · obtain ⟨y, hyE, hy⟩ := Finset.mem_image.mp h2121
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hyE
    have hq : window S 4 i = ![2, 1, 2, 1] := by rw [hi, neg_eq_iff_eq_neg.mp hy]; decide
    refine hno212 i (funext fun r ↦ ?_)
    have h := congrFun hq ⟨r.1, by omega⟩
    fin_cases r <;> simpa [window_apply] using h

end Examples

end Papers.arxiv_2603_25286
