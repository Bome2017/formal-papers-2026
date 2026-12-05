module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Carr, "Endpoint Sufficiency
   Behavioral Quotients", arXiv:2608.06386, https://arxiv.org/abs/2608.06386. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_06386/README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Setoid.Partition
public import Papers.arxiv_2608_06386.MaximalBisimulation

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Finite Partition Refinement

Formalization of Section 8 of *When Is Forgetting Provenance Lawful? Endpoint Sufficiency and
Behavioral Quotients of Generative Systems* (`arXiv:2608.06386`).

## Main definitions

- `partitionEquiv`, `partitionBlock`: the equivalence relation and block `[s]_P` of a partition
  `P : Setoid.Partitions State`.
- `LawfulGenerativeSystem.postBlocks`: successor blocks `Post_{P,a}(s)` of `s` under label `a`.
- `LawfulGenerativeSystem.partitionSignature`: signature `sig_P(s) = ([s]_P, (Post_{P,a}(s))_a)`.
- `LawfulGenerativeSystem.refineStep`: one partition-refinement step `F(P)`.
- `LawfulGenerativeSystem.endpointPartition`, `LawfulGenerativeSystem.refineIter`: endpoint-class
  initial partition `P_0` and iterative sequence `P_{n+1} = F(P_n)`.

## Main results

- `LawfulGenerativeSystem.refineStep_le`: `F(P)` only splits blocks (`F(P) ≤ P`).
- `LawfulGenerativeSystem.le_partitionEquiv_refineIter_of_isEndpointRespectingBisimulation`: every
  endpoint-respecting strong bisimulation is preserved at every refinement round `P_n`.
- `LawfulGenerativeSystem.isEndpointRespectingBisimulation_of_refineStep_eq`: any stable partition
  refining `P_0` induces an endpoint-respecting strong bisimulation.
- `LawfulGenerativeSystem.endpoint_partition_refinement_terminates_and_correct`: Termination and
  correctness of endpoint-initialized refinement (Theorem 8.1), including the explicit bound of at
  most `|S| - |P_0|` strict refinement rounds (requiring only `[Finite State]`).
-/

public section

namespace Papers.arxiv_2608_06386

universe u v w

/-- The equivalence relation induced by a partition `P : Setoid.Partitions State`. -/
def partitionEquiv {State : Type u} (P : Setoid.Partitions State) : Setoid State :=
  (Setoid.Partition.orderIso State).symm P

/-- Passing from a `Setoid` to `Setoid.Partitions` and back recovers the `Setoid`. -/
@[simp]
theorem partitionEquiv_orderIso {State : Type u} (E : Setoid State) :
    partitionEquiv (Setoid.Partition.orderIso State E) = E :=
  (Setoid.Partition.orderIso State).symm_apply_apply E

/-- Passing from `Setoid.Partitions` to `Setoid` and back recovers the partition. -/
@[simp]
theorem orderIso_partitionEquiv {State : Type u} (P : Setoid.Partitions State) :
    Setoid.Partition.orderIso State (partitionEquiv P) = P :=
  (Setoid.Partition.orderIso State).apply_symm_apply P

/-- Order on partitions matches order on their induced equivalence relations. -/
theorem partitionEquiv_le_iff {State : Type u} {P Q : Setoid.Partitions State} :
    partitionEquiv P ≤ partitionEquiv Q ↔ P ≤ Q :=
  (Setoid.Partition.orderIso State).symm.le_iff_le

/-- The unique block `[s]_P` of partition `P` containing `s`. -/
def partitionBlock {State : Type u} (P : Setoid.Partitions State) (s : State) : Set State :=
  {t : State | partitionEquiv P t s}

/-- Membership characterization for `partitionBlock P s`. -/
theorem mem_partitionBlock_iff {State : Type u} {P : Setoid.Partitions State} {s t : State} :
    t ∈ partitionBlock P s ↔ partitionEquiv P t s :=
  Iff.rfl

/-- Every state belongs to its own block `[s]_P`. -/
theorem mem_partitionBlock_self {State : Type u} (P : Setoid.Partitions State) (s : State) :
    s ∈ partitionBlock P s :=
  (partitionEquiv P).refl' s

/-- The block `[s]_P` is a member of the partition `P`. -/
theorem partitionBlock_mem {State : Type u} (P : Setoid.Partitions State) (s : State) :
    partitionBlock P s ∈ P.toSet := by
  have hmem : {t : State | partitionEquiv P t s} ∈ (partitionEquiv P).classes :=
    Setoid.mem_classes (partitionEquiv P) s
  have heq : (Setoid.Partition.orderIso State (partitionEquiv P)).toSet = P.toSet :=
    congrArg Setoid.Partitions.toSet (orderIso_partitionEquiv P)
  exact heq ▸ hmem

/-- Two states have the same `P`-block iff they are related by `partitionEquiv P`. -/
theorem partitionBlock_eq_iff {State : Type u} {P : Setoid.Partitions State} {s t : State} :
    partitionBlock P s = partitionBlock P t ↔ partitionEquiv P s t := by
  constructor
  · intro h
    have hs : s ∈ partitionBlock P t := h ▸ mem_partitionBlock_self P s
    exact hs
  · intro hst
    ext x
    exact ⟨fun hxs ↦ (partitionEquiv P).trans' hxs hst,
      fun hxt ↦ (partitionEquiv P).trans' hxt ((partitionEquiv P).symm' hst)⟩

/-- Any block `B ∈ P` containing `s` equals `[s]_P`. -/
theorem eq_partitionBlock_of_mem {State : Type u} {P : Setoid.Partitions State}
    {B : Set State} {s : State} (hB : B ∈ P.toSet) (hs : s ∈ B) :
    B = partitionBlock P s :=
  Setoid.eq_of_mem_eqv_class P.isPartition.2 hB hs (partitionBlock_mem P s)
    (mem_partitionBlock_self P s)

/-- States lying in a common block of `P` are related by `partitionEquiv P`. -/
theorem partitionEquiv_of_mem_block {State : Type u} {P : Setoid.Partitions State}
    {B : Set State} {s t : State} (hB : B ∈ P.toSet) (hs : s ∈ B) (ht : t ∈ B) :
    partitionEquiv P s t := by
  have hBs : B = partitionBlock P s := eq_partitionBlock_of_mem hB hs
  have hBt : B = partitionBlock P t := eq_partitionBlock_of_mem hB ht
  exact partitionBlock_eq_iff.mp (hBs.symm.trans hBt)

namespace LawfulGenerativeSystem

variable {State : Type u} {Label : Type v} {Endpoint : Type w}
variable (T : LawfulGenerativeSystem State Label Endpoint)

/-- The set `Post_{P,a}(s) = {B ∈ P | ∃ t ∈ B, s ⟶[a] t}` of successor `P`-blocks under label `a`
(Section 8 of `arXiv:2608.06386`). -/
def postBlocks (P : Setoid.Partitions State) (a : Label) (s : State) : Set (Set State) :=
  {B : Set State | B ∈ P.toSet ∧ ∃ t ∈ B, T.lts.Tr s a t}

/-- Membership characterization for `Post_{P,a}(s)`. -/
theorem mem_postBlocks_iff {P : Setoid.Partitions State} {a : Label} {s : State} {B : Set State} :
    B ∈ T.postBlocks P a s ↔ B ∈ P.toSet ∧ ∃ t ∈ B, T.lts.Tr s a t :=
  Iff.rfl

/-- The partition signature `sig_P(s) = ([s]_P, (Post_{P,a}(s))_{a ∈ Σ})`
(Section 8 of `arXiv:2608.06386`). -/
def partitionSignature (P : Setoid.Partitions State) (s : State) :
    Set State × (Label → Set (Set State)) :=
  (partitionBlock P s, fun a ↦ T.postBlocks P a s)

/-- Two states have equal `P`-signatures iff they lie in the same `P`-block and share the same
successor-block sets under every label. -/
theorem partitionSignature_eq_iff {P : Setoid.Partitions State} {s t : State} :
    T.partitionSignature P s = T.partitionSignature P t ↔
      partitionEquiv P s t ∧ ∀ a : Label, T.postBlocks P a s = T.postBlocks P a t := by
  constructor
  · intro h
    have h1 : partitionBlock P s = partitionBlock P t := congrArg Prod.fst h
    have h2 : (fun a ↦ T.postBlocks P a s) = (fun a ↦ T.postBlocks P a t) := congrArg Prod.snd h
    exact ⟨partitionBlock_eq_iff.mp h1, fun a ↦ congrFun h2 a⟩
  · rintro ⟨hst, hpost⟩
    exact Prod.ext (partitionBlock_eq_iff.mpr hst) (funext hpost)

/-- One partition-refinement step `F(P)`: the partition whose blocks consist of states with equal
`P`-signatures (Section 8 of `arXiv:2608.06386`). -/
def refineStep (P : Setoid.Partitions State) : Setoid.Partitions State :=
  Setoid.Partition.orderIso State (Setoid.ker (T.partitionSignature P))

/-- Equivalence-relation characterization of `F(P)`. -/
theorem partitionEquiv_refineStep_iff {P : Setoid.Partitions State} {s t : State} :
    partitionEquiv (T.refineStep P) s t ↔
      partitionEquiv P s t ∧ ∀ a : Label, T.postBlocks P a s = T.postBlocks P a t := by
  change (partitionEquiv (Setoid.Partition.orderIso State (Setoid.ker (T.partitionSignature P))))
    s t ↔ _
  rw [partitionEquiv_orderIso, Setoid.ker_def, T.partitionSignature_eq_iff]

/-- Including `[s]_P` in `sig_P(s)` guarantees that `F(P)` refines `P` (`F(P) ≤ P`). -/
theorem refineStep_le (P : Setoid.Partitions State) : T.refineStep P ≤ P := by
  rw [← partitionEquiv_le_iff]
  intro s t hst
  exact (T.partitionEquiv_refineStep_iff.mp hst).1

/-- The initial partition `P_0` of `State` into visible endpoint-equivalence classes
(Section 8 of `arXiv:2608.06386`). -/
def endpointPartition : Setoid.Partitions State :=
  Setoid.Partition.orderIso State T.endpointEquiv

/-- The equivalence relation induced by `P_0` is endpoint equivalence `≡_U`. -/
@[simp]
theorem partitionEquiv_endpointPartition :
    partitionEquiv T.endpointPartition = T.endpointEquiv :=
  partitionEquiv_orderIso T.endpointEquiv

/-- Iterative endpoint-initialized partition refinement sequence `P_0`, `P_{n+1} = F(P_n)`
(Section 8 of `arXiv:2608.06386`). -/
def refineIter : ℕ → Setoid.Partitions State
  | 0 => T.endpointPartition
  | n + 1 => T.refineStep (refineIter n)

/-- Base case `P_0` of `refineIter`. -/
@[simp]
theorem refineIter_zero : T.refineIter 0 = T.endpointPartition := by
  rfl

/-- Step equation `P_{n+1} = F(P_n)` of `refineIter`. -/
@[simp]
theorem refineIter_succ (n : ℕ) : T.refineIter (n + 1) = T.refineStep (T.refineIter n) := by
  rfl

/-- The refinement sequence `(P_n)` is antitone (`m ≤ n → P_n ≤ P_m`). -/
theorem refineIter_antitone : Antitone T.refineIter :=
  antitone_nat_of_succ_le fun n ↦ T.refineStep_le (T.refineIter n)

/-- Every iterate `P_n` refines the initial endpoint partition `P_0`. -/
theorem refineIter_le_endpointPartition (n : ℕ) : T.refineIter n ≤ T.endpointPartition :=
  T.refineIter_antitone (Nat.zero_le n)

/-- Once `P_{k+1} = P_k`, the sequence `(P_n)` remains constant for all `m ≥ k`. -/
theorem refineIter_eq_of_step_eq {k : ℕ} (hk : T.refineIter (k + 1) = T.refineIter k) :
    ∀ {m : ℕ}, k ≤ m → T.refineIter m = T.refineIter k := by
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simp only [Nat.add_zero]
  | succ d ih =>
    rw [← Nat.add_assoc, T.refineIter_succ, ih (Nat.le_add_right k d), ← T.refineIter_succ, hk]

/-- Any stable partition `P ≤ P_0` with `F(P) = P` induces an endpoint-respecting strong
bisimulation. -/
theorem isEndpointRespectingBisimulation_of_refineStep_eq {P : Setoid.Partitions State}
    (hP_le : P ≤ T.endpointPartition) (hP_fix : T.refineStep P = P) :
    T.IsEndpointRespectingBisimulation (partitionEquiv P) := by
  refine T.isEndpointRespectingBisimulation_iff.mpr ⟨?_, ?_⟩
  · intro s t hst a
    have hst' : partitionEquiv (T.refineStep P) s t := by
      rw [hP_fix]
      exact hst
    have hpost : T.postBlocks P a s = T.postBlocks P a t :=
      (T.partitionEquiv_refineStep_iff.mp hst').2 a
    constructor
    · intro s' hs'
      have hmem : partitionBlock P s' ∈ T.postBlocks P a t := by
        rw [← hpost]
        exact T.mem_postBlocks_iff.mpr
          ⟨partitionBlock_mem P s', s', mem_partitionBlock_self P s', hs'⟩
      obtain ⟨_, t', ht'B, ht'⟩ := T.mem_postBlocks_iff.mp hmem
      exact ⟨t', ht', (partitionEquiv P).symm' ht'B⟩
    · intro t' ht'
      have hmem : partitionBlock P t' ∈ T.postBlocks P a s := by
        rw [hpost]
        exact T.mem_postBlocks_iff.mpr
          ⟨partitionBlock_mem P t', t', mem_partitionBlock_self P t', ht'⟩
      obtain ⟨_, s', hs'B, hs'⟩ := T.mem_postBlocks_iff.mp hmem
      exact ⟨s', hs', hs'B⟩
  · intro s t hst
    have hle : partitionEquiv P ≤ T.endpointEquiv := by
      rw [← T.partitionEquiv_endpointPartition, partitionEquiv_le_iff]
      exact hP_le
    exact hle hst

/-- Every endpoint-respecting strong bisimulation is contained in the equivalence relation of
every refinement iterate `P_n`. -/
theorem le_partitionEquiv_refineIter_of_isEndpointRespectingBisimulation
    {R : State → State → Prop} (hR : T.IsEndpointRespectingBisimulation R) :
    ∀ n : ℕ, R ≤ ⇑(partitionEquiv (T.refineIter n)) := by
  obtain ⟨hRb, hRep⟩ := T.isEndpointRespectingBisimulation_iff.mp hR
  intro n
  induction n with
  | zero =>
    intro s t hst
    rw [T.refineIter_zero, T.partitionEquiv_endpointPartition]
    exact hRep hst
  | succ n ih =>
    intro s t hst
    rw [T.refineIter_succ, T.partitionEquiv_refineStep_iff]
    refine ⟨ih s t hst, fun a ↦ ?_⟩
    ext B
    rw [T.mem_postBlocks_iff, T.mem_postBlocks_iff]
    constructor
    · rintro ⟨hB, s', hs'B, hs'⟩
      obtain ⟨t', ht', hs't'⟩ := (hRb hst a).1 s' hs'
      have hBt' : t' ∈ B := by
        have hEq := eq_partitionBlock_of_mem hB hs'B
        rw [hEq]
        exact (partitionEquiv (T.refineIter n)).symm' (ih s' t' hs't')
      exact ⟨hB, t', hBt', ht'⟩
    · rintro ⟨hB, t', ht'B, ht'⟩
      obtain ⟨s', hs', hs't'⟩ := (hRb hst a).2 t' ht'
      have hBs' : s' ∈ B := by
        have hEq := eq_partitionBlock_of_mem hB ht'B
        rw [hEq]
        exact ih s' t' hs't'
      exact ⟨hB, s', hBs', hs'⟩

/-- If the refinement sequence stabilizes at round `k` (`P_{k+1} = P_k`), then `P_k` is exactly
the partition into `≈_U`-classes. -/
theorem refineIter_eq_greatestEndpointBisim_of_stable {k : ℕ}
    (hk : T.refineIter (k + 1) = T.refineIter k) :
    T.refineIter k = Setoid.Partition.orderIso State T.greatestEndpointBisim := by
  have hbisim : T.IsEndpointRespectingBisimulation (partitionEquiv (T.refineIter k)) :=
    T.isEndpointRespectingBisimulation_of_refineStep_eq (T.refineIter_le_endpointPartition k)
      (by rwa [← T.refineIter_succ])
  have hle : partitionEquiv (T.refineIter k) ≤ T.greatestEndpointBisim :=
    fun s t hst ↦ T.greatestEndpointBisim_iff.mpr (T.le_greatestEndpointBisimRel hbisim s t hst)
  have hge : T.greatestEndpointBisim ≤ partitionEquiv (T.refineIter k) :=
    fun s t hst ↦ T.le_partitionEquiv_refineIter_of_isEndpointRespectingBisimulation
      T.greatestEndpointBisimRel_isEndpointRespectingBisimulation k s t
      (T.greatestEndpointBisim_iff.mp hst)
  have heq : partitionEquiv (T.refineIter k) = T.greatestEndpointBisim := le_antisymm hle hge
  rw [← orderIso_partitionEquiv (T.refineIter k), heq]

/-- Helper: the number of blocks of a partition equals the cardinality of its quotient. -/
private theorem ncard_toSet_eq_natCard_quotient (P : Setoid.Partitions State) :
    P.toSet.ncard = Nat.card (Quotient (partitionEquiv P)) := by
  have hset : P.toSet = (partitionEquiv P).classes := by
    have h := congrArg Setoid.Partitions.toSet (orderIso_partitionEquiv P)
    exact h.symm
  rw [hset, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Setoid.quotientEquivClasses (partitionEquiv P)).symm

/-- Helper: on a finite state space, every partition has at most `|State|` blocks. -/
private theorem ncard_toSet_le_natCard [Finite State] (P : Setoid.Partitions State) :
    P.toSet.ncard ≤ Nat.card State := by
  rw [ncard_toSet_eq_natCard_quotient]
  exact Nat.card_le_card_of_surjective (Quotient.mk (partitionEquiv P)) Quotient.mk_surjective

/-- Helper: on a finite state space, a strict refinement strictly increases the number of blocks.
-/
private theorem ncard_toSet_lt_of_lt [Finite State] {P Q : Setoid.Partitions State} (hPQ : P < Q) :
    Q.toSet.ncard < P.toSet.ncard := by
  classical
  have := Fintype.ofFinite State
  have hle : partitionEquiv P ≤ partitionEquiv Q := partitionEquiv_le_iff.mpr hPQ.le
  have hne : partitionEquiv P ≠ partitionEquiv Q := by
    intro heq
    have hEqP : P = Q := by
      rw [← orderIso_partitionEquiv P, ← orderIso_partitionEquiv Q, heq]
    exact hPQ.ne hEqP
  let f : Quotient (partitionEquiv P) → Quotient (partitionEquiv Q) := Setoid.map_of_le hle
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨s, rfl⟩ := Quotient.exists_rep q
    exact ⟨Quotient.mk (partitionEquiv P) s, rfl⟩
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    apply hne
    apply le_antisymm hle
    intro x y hxy
    have hfxy : f (Quotient.mk (partitionEquiv P) x) = f (Quotient.mk (partitionEquiv P) y) :=
      Quotient.sound hxy
    exact Quotient.exact (hinj hfxy)
  have hcard_le :
      Fintype.card (Quotient (partitionEquiv Q)) ≤ Fintype.card (Quotient (partitionEquiv P)) :=
    Fintype.card_le_of_surjective f hsurj
  have hcard_ne :
      Fintype.card (Quotient (partitionEquiv Q)) ≠ Fintype.card (Quotient (partitionEquiv P)) := by
    intro hcard_eq
    exact hnotinj ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard_eq.symm⟩).1
  rw [ncard_toSet_eq_natCard_quotient, ncard_toSet_eq_natCard_quotient,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact lt_of_le_of_ne hcard_le hcard_ne

/-- Theorem 8.1 (Termination and correctness of endpoint-initialized refinement) of
`arXiv:2608.06386`: for finite `State`, the sequence `(P_n)` stabilizes after at most
`|State| - |P_0|` strict refinements, and its stable partition `P_∞` is exactly the partition
into `≈_U`-classes. -/
theorem endpoint_partition_refinement_terminates_and_correct [Finite State] :
    ∃ k : ℕ,
      k ≤ Nat.card State - T.endpointPartition.toSet.ncard ∧
      (∀ i < k, T.refineIter (i + 1) < T.refineIter i) ∧
      (∀ m ≥ k, T.refineIter m = T.refineIter k) ∧
      T.refineIter k = Setoid.Partition.orderIso State T.greatestEndpointBisim := by
  classical
  have hbound : ∀ m : ℕ, (∀ i < m, T.refineIter (i + 1) ≠ T.refineIter i) →
      T.endpointPartition.toSet.ncard + m ≤ (T.refineIter m).toSet.ncard := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.add_zero, T.refineIter_zero, le_rfl]
    | succ m ih =>
      intro hstrict
      have ihm := ih fun i hi ↦ hstrict i (Nat.lt_succ_of_lt hi)
      have hlt : T.refineIter (m + 1) < T.refineIter m :=
        lt_of_le_of_ne (T.refineStep_le (T.refineIter m)) (hstrict m (Nat.lt_succ_self m))
      have hcard_lt : (T.refineIter m).toSet.ncard < (T.refineIter (m + 1)).toSet.ncard :=
        ncard_toSet_lt_of_lt hlt
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ihm hcard_lt)
  have hex : ∃ n : ℕ, T.refineIter (n + 1) = T.refineIter n := by
    by_contra hno
    push Not at hno
    let N := Nat.card State - T.endpointPartition.toSet.ncard + 1
    have h1 := hbound N fun i _ ↦ hno i
    have h2 := ncard_toSet_le_natCard (T.refineIter N)
    have hle0 := ncard_toSet_le_natCard T.endpointPartition
    have h3 : Nat.card State + 1 ≤ Nat.card State := by
      have hN : T.endpointPartition.toSet.ncard + N = Nat.card State + 1 := by
        dsimp only [N]
        omega
      rw [← hN]
      exact h1.trans h2
    omega
  let k := Nat.find hex
  have hk_spec : T.refineIter (k + 1) = T.refineIter k := Nat.find_spec hex
  have hk_strict : ∀ i < k, T.refineIter (i + 1) ≠ T.refineIter i :=
    fun i hi ↦ Nat.find_min hex hi
  have hk_card : T.endpointPartition.toSet.ncard + k ≤ Nat.card State :=
    (hbound k hk_strict).trans (ncard_toSet_le_natCard (T.refineIter k))
  refine ⟨k, ?_, ?_, ?_, ?_⟩
  · omega
  · intro i hi
    exact lt_of_le_of_ne (T.refineStep_le (T.refineIter i)) (hk_strict i hi)
  · intro m hm
    exact T.refineIter_eq_of_step_eq hk_spec hm
  · exact T.refineIter_eq_greatestEndpointBisim_of_stable hk_spec

end LawfulGenerativeSystem

end Papers.arxiv_2608_06386
