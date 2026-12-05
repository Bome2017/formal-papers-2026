module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad NaseriTehrani, MohammadJavad
   Salehi, Antti Tölli, "Asymmetric Stream Allocation and Linear Decodability in MIMO Coded
   Caching", arXiv:2603.06534 (v3), https://arxiv.org/abs/2603.06534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Multiset.Count
public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import Papers.arxiv_2603_06534.DecodabilityModel
public import Papers.arxiv_2603_06534.SystemModel

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Asymmetric Multicast MIMO-CC Scheduling and Regular Assignment

This module formalizes the asymmetric multicast MIMO coded-caching scheduling framework
(Section IV and Subsection IV-A): table replication and decomposition (Eq. (7)),
asymmetric DoF decomposition (Eq. (8)), the necessary `C₂` floor bound
`m ≤ ⌊(G - β) * Ω / (t + 1)⌋`, cyclic donor bijections, regular codeword scheduling via
`MultiHypergraph` duality (`σ B = d m`, `δ = d + σ`), minimal `g_m = gcd(B, m)` solution and
common-integer-multiple scaling, exact codeword conservation across all `S̃ = d S` retained columns,
and Example 2 base/regularity/`C₁`–`C₂` (`L = 11, G = 6`) verification.

## Main declarations

- `Papers.«arxiv-2603.06534».colReplicationRel`, `colReplicationRel_eq_mul`,
  `colReplicationRel_rat`: replication-decomposition identity `S̃ ≤ δ * S` and
  `m * S̃ = B * (δ * S - S̃)`.
- `Papers.«arxiv-2603.06534».asymDoF`, `asymDoF_eq_card_mul`, `asymDoF_add_eq`: asymmetric DoF
  sum and decomposition `DoF_sch = DoF_ref + m * (t + 1)`.
- `Papers.«arxiv-2603.06534».cyclicDonorMap`, `cyclicDonorMap_bijective`, `cyclicDonorMap_ne`:
  cyclic donor column bijection `ψ` without fixed points for `2 ≤ S`.
- `Papers.«arxiv-2603.06534».IsRegularDonorCollection`, `CollectionEdgeIdx`,
  `card_collectionEdgeIdx_eq`, `regularCollectionHypergraph`,
  `regularCollectionHypergraph_isUniform`, `regularCollectionHypergraph_degree`,
  `regularCollectionHypergraph_isRegular`, `regularCollection_card_mul`,
  `regularSchedule_relations`, `reassignedScheduleCol`, `reassignedScheduleCol_props`,
  `reassignedSchedule_multiset_conservation`, `regularSchedule_relations_of_pos`:
  multiset-generalized `(B, m, σ)`-regular codeword scheduling modeled via `MultiHypergraph`,
  handshaking `d * m = B * σ` (`δ = d + σ`), column-wise DoF properties, and exact multiset
  codeword conservation across all `S̃ = d * S` retained columns.
- `Papers.«arxiv-2603.06534».minRegularD`, `minRegularSigma`, `minRegularDelta`,
  `minRegular_eq`, `regular_solution_multiple_of_minimal`, `minRegular_le_of_eq`: minimal
  positive parameters `d = B / g_m`, `σ = m / g_m`, `δ = (B + m) / g_m` for `g_m = gcd(B, m)`,
  and positive-integer-multiple characterization of all positive solutions.
- `Papers.«arxiv-2603.06534».condC2_necessary_add_mul`, `condC2_necessary_add_mul_sub`,
  `condC2_necessary_le_div`: necessary bounds for condition `C₂`, including
  `m * (t + 1) ≤ Ω * (G - β)` and `m ≤ ⌊(G - β) * Ω / (t + 1)⌋`.
- `Papers.«arxiv-2603.06534».exmp2BaseCol`, `exmp2Cand`, `exmp2RetainedCol`,
  `exmp2_base_regular_and_conds`: Example 2 baseline columns, `(5, 3, 3)`-regular candidate
  collections (`σ = 3`), and `C₁`/`C₂` (`L = 11, G = 6`, `DoF_sch = 24`) verification.

## Source correspondence

Corresponds to
`Revised_and_Submit_1/Asymmetric_full_multicast_scheduling.tex`
(Section IV, Subsection IV-A, Eqs. (7)–(8), lines 22–36, 108–113, 147–175, and Example 2 at
lines 232–250; `arXiv:2603.06534v3`).

## Formalization notes

None in this section.
-/

public section

namespace Papers.arxiv_2603_06534

/-! ### Table replication and DoF decomposition -/

/-- Column replication-decomposition relation `S' ≤ δ' * S ∧ m * S' = B * (δ' * S - S')`
(Eq. (7) in `Revised_and_Submit_1/Asymmetric_full_multicast_scheduling.tex`, with `δ = δ'` and
`S̃ = S'` in `arXiv:2603.06534v3` Section IV) between the number of reassigned codewords `m`,
replication factor `δ'`, retained columns `S'`, base column size `B`, and base column count `S`. -/
def colReplicationRel (m δ' S' B S : ℕ) : Prop :=
  S' ≤ δ' * S ∧ m * S' = B * (δ' * S - S')

lemma colReplicationRel_iff (m δ' S' B S : ℕ) :
    colReplicationRel m δ' S' B S ↔ S' ≤ δ' * S ∧ m * S' = B * (δ' * S - S') := by
  rw [colReplicationRel]

/-- Multiplicative form `(B + m) * S' = B * S * δ'` of `colReplicationRel`. -/
theorem colReplicationRel_eq_mul {m δ' S' B S : ℕ}
    (hrel : colReplicationRel m δ' S' B S) :
    (B + m) * S' = B * S * δ' := by
  rcases (colReplicationRel_iff m δ' S' B S).mp hrel with ⟨hle, heq⟩
  rw [Nat.mul_sub_left_distrib] at heq
  have hle' : B * S' ≤ B * (δ' * S) := Nat.mul_le_mul_left B hle
  have hmul : (B + m) * S' = B * S' + m * S' := by ring
  have hsum : (B + m) * S' = B * (δ' * S) := by omega
  calc
    (B + m) * S' = B * (δ' * S) := hsum
    _ = B * S * δ' := by ring

/-- Rational formula `S' = B * S * δ' / (B + m)` for the retained column count under
`0 < B + m`. -/
theorem colReplicationRel_rat {m δ' S' B S : ℕ} (hpos : 0 < B + m)
    (hrel : colReplicationRel m δ' S' B S) :
    (S' : ℚ) = ((B : ℚ) * (S : ℚ) * (δ' : ℚ)) / ((B : ℚ) + (m : ℚ)) := by
  have hmul : ((B + m : ℕ) : ℚ) * (S' : ℚ) = ((B * S * δ' : ℕ) : ℚ) := by
    exact_mod_cast colReplicationRel_eq_mul hrel
  have hBm : (B : ℚ) + (m : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  push_cast at hmul
  field_simp
  linarith

/-- Total degrees of freedom `∑ k ∈ 𝒦, β_k` delivered by an asymmetric schedule `𝒮` over target
user set `𝒦`. -/
def asymDoF {K : ℕ} (𝒦 : Finset (Fin K)) (𝒮 : Multiset (Finset (Fin K))) : ℕ :=
  ∑ k ∈ 𝒦, userStreamCount 𝒮 k

lemma asymDoF_def {K : ℕ} (𝒦 : Finset (Fin K)) (𝒮 : Multiset (Finset (Fin K))) :
    asymDoF 𝒦 𝒮 = ∑ k ∈ 𝒦, userStreamCount 𝒮 k := by
  rw [asymDoF]

@[simp]
lemma asymDoF_zero {K : ℕ} (𝒦 : Finset (Fin K)) :
    asymDoF 𝒦 (0 : Multiset (Finset (Fin K))) = 0 := by
  simp [asymDoF_def]

@[simp]
lemma asymDoF_add {K : ℕ} (𝒦 : Finset (Fin K)) (𝒮₁ 𝒮₂ : Multiset (Finset (Fin K))) :
    asymDoF 𝒦 (𝒮₁ + 𝒮₂) = asymDoF 𝒦 𝒮₁ + asymDoF 𝒦 𝒮₂ := by
  simp [asymDoF_def, Finset.sum_add_distrib]

/-- For any schedule `𝒮` of `(t + 1)`-subsets of `𝒦`, `asymDoF 𝒦 𝒮 = 𝒮.card * (t + 1)`. -/
theorem asymDoF_eq_card_mul {K t : ℕ} (𝒦 : Finset (Fin K)) {𝒮 : Multiset (Finset (Fin K))}
    (hvalid : ValidGroupSet t 𝒦 𝒮) :
    asymDoF 𝒦 𝒮 = 𝒮.card * (t + 1) := by
  rw [asymDoF_def, sum_userStreamCount_eq 𝒦 hvalid]

/-- Asymmetric DoF decomposition `DoF_sch = DoF_ref + m * (t + 1)` when `m` additional
`(t + 1)`-subsets are appended to a `β`-regular base column of `B` codewords. -/
theorem asymDoF_add_eq {K t B m β : ℕ} (𝒦 : Finset (Fin K))
    {base add : Multiset (Finset (Fin K))} (hbase : ValidGroupSet t 𝒦 base)
    (hadd : ValidGroupSet t 𝒦 add) (hbase_card : base.card = B) (hadd_card : add.card = m)
    (hβ : ∀ k ∈ 𝒦, userStreamCount base k = β) :
    asymDoF 𝒦 (base + add) = B * (t + 1) + m * (t + 1) ∧
      asymDoF 𝒦 (base + add) = 𝒦.card * β + m * (t + 1) := by
  have h1 : asymDoF 𝒦 (base + add) = B * (t + 1) + m * (t + 1) := by
    rw [asymDoF_add, asymDoF_eq_card_mul 𝒦 hbase, asymDoF_eq_card_mul 𝒦 hadd, hbase_card,
      hadd_card]
  have hbase_sum : asymDoF 𝒦 base = 𝒦.card * β := by
    rw [asymDoF_def, Finset.sum_congr rfl fun k hk ↦ hβ k hk, Finset.sum_const, smul_eq_mul]
  have h2 : asymDoF 𝒦 (base + add) = 𝒦.card * β + m * (t + 1) := by
    rw [asymDoF_add, hbase_sum, asymDoF_eq_card_mul 𝒦 hadd, hadd_card]
  exact ⟨h1, h2⟩

/-! ### Cyclic donor bijection and regular codeword scheduling -/

/-- Cyclic donor column bijection `i ↦ (i + 1) mod S` on `Fin S`. -/
def cyclicDonorMap (S : ℕ) [NeZero S] (i : Fin S) : Fin S :=
  ⟨(i.1 + 1) % S, Nat.mod_lt _ (NeZero.pos S)⟩

@[simp]
lemma cyclicDonorMap_val (S : ℕ) [NeZero S] (i : Fin S) :
    (cyclicDonorMap S i).1 = (i.1 + 1) % S := by
  rw [cyclicDonorMap]

/-- The cyclic donor map on `Fin S` is a bijection. -/
theorem cyclicDonorMap_bijective (S : ℕ) [NeZero S] :
    Function.Bijective (cyclicDonorMap S) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun j ↦
    ⟨(j.1 + (S - 1)) % S, Nat.mod_lt _ (NeZero.pos S)⟩, ?_, ?_⟩
  · intro i
    apply Fin.ext
    dsimp only
    have hS : 1 ≤ S := NeZero.pos S
    rw [cyclicDonorMap_val, Nat.mod_add_mod]
    have hadd : i.1 + 1 + (S - 1) = i.1 + S := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  · intro j
    apply Fin.ext
    dsimp only
    have hS : 1 ≤ S := NeZero.pos S
    rw [cyclicDonorMap_val, Nat.mod_add_mod]
    have hadd : j.1 + (S - 1) + 1 = j.1 + S := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

/-- Whenever `2 ≤ S`, the cyclic donor map has no fixed points (`ψ i ≠ i`). -/
theorem cyclicDonorMap_ne {S : ℕ} [NeZero S] (hS : 2 ≤ S) (i : Fin S) :
    cyclicDonorMap S i ≠ i := by
  intro heq
  have hval := congrArg Fin.val heq
  rw [cyclicDonorMap_val] at hval
  by_cases hlt : i.1 + 1 < S
  · rw [Nat.mod_eq_of_lt hlt] at hval
    omega
  · have heqS : i.1 + 1 = S := by omega
    rw [heqS, Nat.mod_self] at hval
    omega

/-- A multiset collection `𝒞` of `m`-subsets of a `B`-element donor column multiset `donor` is
`(B, m, σ)`-regular (Subsection IV-A of
`Revised_and_Submit_1/Asymmetric_full_multicast_scheduling.tex`, `arXiv:2603.06534v3`) if every
element `T ∈ donor` lies in `σ * donor.count T` sets of `𝒞` (counted with multiplicity). -/
def IsRegularDonorCollection {K : ℕ} (B m σ : ℕ) (donor : Multiset (Finset (Fin K)))
    (𝒞 : Multiset (Finset (Finset (Fin K)))) : Prop :=
  donor.card = B ∧
    (∀ A ∈ 𝒞, (∀ T ∈ A, T ∈ donor) ∧ A.card = m) ∧
    (∀ T ∈ donor, (𝒞.filter fun A ↦ T ∈ A).card = σ * donor.count T)

lemma isRegularDonorCollection_iff {K : ℕ} (B m σ : ℕ) (donor : Multiset (Finset (Fin K)))
    (𝒞 : Multiset (Finset (Finset (Fin K)))) :
    IsRegularDonorCollection B m σ donor 𝒞 ↔
      donor.card = B ∧
        (∀ A ∈ 𝒞, (∀ T ∈ A, T ∈ donor) ∧ A.card = m) ∧
        (∀ T ∈ donor, (𝒞.filter fun A ↦ T ∈ A).card = σ * donor.count T) := by
  rw [IsRegularDonorCollection]

/-- Finite edge-index type `(A, q)` tracking each hyperedge `A ∈ 𝒞` with its multiplicity. -/
abbrev CollectionEdgeIdx {K : ℕ} (𝒞 : Multiset (Finset (Finset (Fin K)))) : Type :=
  Σ A : ↥𝒞.toFinset, Fin (𝒞.count A.1)

/-- The cardinality of `CollectionEdgeIdx 𝒞` equals `𝒞.card`. -/
theorem card_collectionEdgeIdx_eq {K : ℕ} (𝒞 : Multiset (Finset (Finset (Fin K)))) :
    Fintype.card (CollectionEdgeIdx 𝒞) = 𝒞.card := by
  simp only [CollectionEdgeIdx, Fintype.card_sigma, Fintype.card_fin]
  rw [Finset.univ_eq_attach, Finset.sum_attach (s := 𝒞.toFinset) (f := fun A ↦ 𝒞.count A)]
  exact Multiset.toFinset_sum_count_eq 𝒞

/-- `MultiHypergraph` whose vertices are distinct codewords in `donor.toFinset` and whose
hyperedges are indexed by `CollectionEdgeIdx 𝒞` (tracking repeated subsets in `𝒞`). -/
def regularCollectionHypergraph {K : ℕ} (donor : Multiset (Finset (Fin K)))
    (𝒞 : Multiset (Finset (Finset (Fin K)))) (hsub : ∀ A ∈ 𝒞, ∀ T ∈ A, T ∈ donor) :
    MultiHypergraph (Finset (Fin K)) (CollectionEdgeIdx 𝒞) where
  verts := donor.toFinset
  edges := Finset.univ
  inc e := e.1.1
  inc_subset_verts e _ T hT :=
    Multiset.mem_toFinset.mpr (hsub e.1.1 (Multiset.mem_toFinset.mp e.1.2) T hT)
  inc_eq_empty_of_notMem _ he := False.elim (he (Finset.mem_univ _))

@[simp]
lemma regularCollectionHypergraph_verts {K : ℕ} (donor : Multiset (Finset (Fin K)))
    (𝒞 : Multiset (Finset (Finset (Fin K)))) (hsub : ∀ A ∈ 𝒞, ∀ T ∈ A, T ∈ donor) :
    (regularCollectionHypergraph donor 𝒞 hsub).verts = donor.toFinset := by
  rw [regularCollectionHypergraph]

@[simp]
lemma regularCollectionHypergraph_edges {K : ℕ} (donor : Multiset (Finset (Fin K)))
    (𝒞 : Multiset (Finset (Finset (Fin K)))) (hsub : ∀ A ∈ 𝒞, ∀ T ∈ A, T ∈ donor) :
    (regularCollectionHypergraph donor 𝒞 hsub).edges = Finset.univ := by
  rw [regularCollectionHypergraph]

@[simp]
lemma regularCollectionHypergraph_inc {K : ℕ} (donor : Multiset (Finset (Fin K)))
    (𝒞 : Multiset (Finset (Finset (Fin K)))) (hsub : ∀ A ∈ 𝒞, ∀ T ∈ A, T ∈ donor)
    (e : CollectionEdgeIdx 𝒞) :
    (regularCollectionHypergraph donor 𝒞 hsub).inc e = e.1.1 := by
  rw [regularCollectionHypergraph]

private lemma multiset_card_filter_eq_sum {α : Type*} [DecidableEq α] (s : Multiset α)
    (P : α → Prop) [DecidablePred P] :
    (s.filter P).card = ∑ a ∈ s.toFinset, if P a then s.count a else 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a₀ s ih =>
      by_cases hp : P a₀
      · rw [Multiset.filter_cons_of_pos s hp, Multiset.card_cons, ih]
        by_cases hmem : a₀ ∈ s
        · have hto : (a₀ ::ₘ s).toFinset = s.toFinset := by
            ext a
            simp [Multiset.mem_toFinset, hmem]
          have ha₀ : a₀ ∈ s.toFinset := Multiset.mem_toFinset.mpr hmem
          rw [hto, ← Finset.add_sum_erase _ _ ha₀, ← Finset.add_sum_erase _ _ ha₀]
          have hrest :
              ∑ a ∈ s.toFinset.erase a₀, (if P a then (a₀ ::ₘ s).count a else 0) =
                ∑ a ∈ s.toFinset.erase a₀, (if P a then s.count a else 0) := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase ha)]
          simp only [hrest, Multiset.count_cons_self, hp, ↓reduceIte]
          ring
        · have hnt : a₀ ∉ s.toFinset := by simpa [Multiset.mem_toFinset] using hmem
          rw [Multiset.toFinset_cons, Finset.sum_insert hnt]
          have hrest :
              ∑ a ∈ s.toFinset, (if P a then (a₀ ::ₘ s).count a else 0) =
                ∑ a ∈ s.toFinset, (if P a then s.count a else 0) := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            rw [Multiset.count_cons_of_ne (fun h ↦ hnt (by subst h; exact ha))]
          simp only [hrest, Multiset.count_cons_self, Multiset.count_eq_zero.mpr hmem, hp,
            ↓reduceIte]
          ring
      · rw [Multiset.filter_cons_of_neg s hp, ih]
        by_cases hmem : a₀ ∈ s
        · have hto : (a₀ ::ₘ s).toFinset = s.toFinset := by
            ext a
            simp [Multiset.mem_toFinset, hmem]
          have ha₀ : a₀ ∈ s.toFinset := Multiset.mem_toFinset.mpr hmem
          rw [hto, ← Finset.add_sum_erase _ _ ha₀, ← Finset.add_sum_erase _ _ ha₀]
          have hrest :
              ∑ a ∈ s.toFinset.erase a₀, (if P a then (a₀ ::ₘ s).count a else 0) =
                ∑ a ∈ s.toFinset.erase a₀, (if P a then s.count a else 0) := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase ha)]
          simp only [hrest, hp, ↓reduceIte]
        · have hnt : a₀ ∉ s.toFinset := by simpa [Multiset.mem_toFinset] using hmem
          rw [Multiset.toFinset_cons, Finset.sum_insert hnt]
          have hrest :
              ∑ a ∈ s.toFinset, (if P a then (a₀ ::ₘ s).count a else 0) =
                ∑ a ∈ s.toFinset, (if P a then s.count a else 0) := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            rw [Multiset.count_cons_of_ne (fun h ↦ hnt (by subst h; exact ha))]
          simp only [hrest, hp, ↓reduceIte]
          ring

private lemma card_filter_collectionEdgeIdx {K : ℕ}
    (𝒞 : Multiset (Finset (Finset (Fin K)))) (P : Finset (Finset (Fin K)) → Prop)
    [DecidablePred P]
    [dQ : DecidablePred fun e : CollectionEdgeIdx 𝒞 ↦ P e.1.1] :
    (@Finset.filter (CollectionEdgeIdx 𝒞) (fun e ↦ P e.1.1) dQ Finset.univ).card =
      (𝒞.filter P).card := by
  classical
  have hfilt :
      @Finset.filter (CollectionEdgeIdx 𝒞) (fun e ↦ P e.1.1) dQ Finset.univ =
        (𝒞.toFinset.attach.filter fun A ↦ P A.1).sigma fun _ ↦ Finset.univ := by
    ext ⟨A, q⟩
    simp
  rw [hfilt, Finset.card_sigma]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_filter,
    Finset.sum_attach (s := 𝒞.toFinset) (f := fun A ↦ if P A then 𝒞.count A else 0),
    ← multiset_card_filter_eq_sum]

/-- The hypergraph induced by a `(B, m, σ)`-regular donor collection is `m`-uniform. -/
theorem regularCollectionHypergraph_isUniform {K B m σ : ℕ}
    {donor : Multiset (Finset (Fin K))} {𝒞 : Multiset (Finset (Finset (Fin K)))}
    (hreg : IsRegularDonorCollection B m σ donor 𝒞) :
    (regularCollectionHypergraph donor 𝒞
      fun A hA T hT ↦
        ((isRegularDonorCollection_iff B m σ donor 𝒞).mp hreg).2.1 A hA |>.1 T hT).IsUniform
      m := by
  rw [isRegularDonorCollection_iff] at hreg
  rw [MultiHypergraph.isUniform_iff]
  intro e _
  rw [regularCollectionHypergraph_inc]
  exact (hreg.2.1 e.1.1 (Multiset.mem_toFinset.mp e.1.2)).2

/-- In the hypergraph induced by a `(B, m, σ)`-regular donor collection, every distinct vertex
`T ∈ donor.toFinset` has degree `σ * donor.count T`. -/
theorem regularCollectionHypergraph_degree {K B m σ : ℕ}
    {donor : Multiset (Finset (Fin K))} {𝒞 : Multiset (Finset (Finset (Fin K)))}
    (hreg : IsRegularDonorCollection B m σ donor 𝒞) :
    ∀ T ∈ donor.toFinset,
      (regularCollectionHypergraph donor 𝒞
        fun A hA T hT ↦
          ((isRegularDonorCollection_iff B m σ donor 𝒞).mp hreg).2.1 A hA |>.1 T hT).degree T =
        σ * donor.count T := by
  rw [isRegularDonorCollection_iff] at hreg
  let hsub : ∀ A ∈ 𝒞, ∀ T ∈ A, T ∈ donor := fun A hA T hT ↦ (hreg.2.1 A hA).1 T hT
  let H := regularCollectionHypergraph donor 𝒞 hsub
  intro T hT
  rw [MultiHypergraph.degree_def]
  have hinc : H.incEdges T = Finset.univ.filter fun e : CollectionEdgeIdx 𝒞 ↦ T ∈ e.1.1 := by
    ext e
    rw [MultiHypergraph.mem_incEdges_iff, Finset.mem_filter, regularCollectionHypergraph_edges,
      regularCollectionHypergraph_inc]
  rw [hinc, card_filter_collectionEdgeIdx 𝒞 (fun A ↦ T ∈ A)]
  exact hreg.2.2 T (Multiset.mem_toFinset.mp hT)

/-- When `donor` has no duplicate codewords (`donor.Nodup`), the hypergraph induced by a
`(B, m, σ)`-regular donor collection is `σ`-regular. -/
theorem regularCollectionHypergraph_isRegular {K B m σ : ℕ}
    {donor : Multiset (Finset (Fin K))} {𝒞 : Multiset (Finset (Finset (Fin K)))}
    (hnodup : donor.Nodup) (hreg : IsRegularDonorCollection B m σ donor 𝒞) :
    (regularCollectionHypergraph donor 𝒞
      fun A hA T hT ↦
        ((isRegularDonorCollection_iff B m σ donor 𝒞).mp hreg).2.1 A hA |>.1 T hT).IsRegular
      σ := by
  rw [MultiHypergraph.isRegular_iff]
  intro T hT
  simp only [regularCollectionHypergraph_verts] at hT
  rw [regularCollectionHypergraph_degree hreg T hT,
    Multiset.count_eq_one_of_mem hnodup (Multiset.mem_toFinset.mp hT), mul_one]

/-- Handshaking identity `𝒞.card * m = B * σ` for any `(B, m, σ)`-regular donor collection,
proved via `MultiHypergraph.sum_degree_eq_sum_card_inc`. -/
theorem regularCollection_card_mul {K B m σ : ℕ} {donor : Multiset (Finset (Fin K))}
    {𝒞 : Multiset (Finset (Finset (Fin K)))}
    (hreg : IsRegularDonorCollection B m σ donor 𝒞) :
    𝒞.card * m = B * σ := by
  have hunif := regularCollectionHypergraph_isUniform hreg
  have hdeg := regularCollectionHypergraph_degree hreg
  rw [isRegularDonorCollection_iff] at hreg
  let hsub : ∀ A ∈ 𝒞, ∀ T ∈ A, T ∈ donor := fun A hA T hT ↦ (hreg.2.1 A hA).1 T hT
  let H := regularCollectionHypergraph donor 𝒞 hsub
  have hhand := MultiHypergraph.sum_degree_eq_sum_card_inc H
  have hdeg_sum : ∑ T ∈ H.verts, H.degree T = B * σ := by
    rw [regularCollectionHypergraph_verts, Finset.sum_congr rfl fun T hT ↦ hdeg T hT,
      ← Finset.mul_sum, Multiset.toFinset_sum_count_eq, hreg.1, mul_comm]
  have hinc_sum : ∑ e ∈ H.edges, (H.inc e).card = 𝒞.card * m := by
    rw [Finset.sum_congr rfl fun e he ↦ hunif e he, Finset.sum_const, smul_eq_mul,
      regularCollectionHypergraph_edges, Finset.card_univ, card_collectionEdgeIdx_eq]
  rw [hdeg_sum, hinc_sum] at hhand
  exact hhand.symm

/-- **Regular codeword scheduling relations (Subsection IV-A of
`Revised_and_Submit_1/Asymmetric_full_multicast_scheduling.tex`, `arXiv:2603.06534v3`)**:
For any `0 < S`, bijection `ψ : Fin S → Fin S`, and `(B, m, σ)`-regular donor collections `𝒞 i`
of common cardinality `d` over `baseCol (ψ i)` (where `δ = d + σ` and `S̃ = d * S`), the
scheduling parameters satisfy `d * m = B * σ`, `B * δ = (B + m) * d`,
`colReplicationRel m (d + σ) (d * S) B S`, and exact codeword conservation across the `d * S`
retained columns indexed by `Σ i : Fin S, CollectionEdgeIdx (𝒞 i)`. -/
theorem regularSchedule_relations {K S B m d σ : ℕ} (hS : 0 < S)
    {ψ : Fin S → Fin S} (hψ : Function.Bijective ψ)
    {baseCol : Fin S → Multiset (Finset (Fin K))}
    {𝒞 : Fin S → Multiset (Finset (Finset (Fin K)))}
    (hreg : ∀ i, IsRegularDonorCollection B m σ (baseCol (ψ i)) (𝒞 i))
    (hcard : ∀ i, (𝒞 i).card = d) :
    d * m = B * σ ∧
      (0 < m → (d : ℚ) = (B : ℚ) / (m : ℚ) * (σ : ℚ)) ∧
      B * (d + σ) = (B + m) * d ∧
      (0 < B → ((d + σ : ℕ) : ℚ) = ((B : ℚ) + (m : ℚ)) / (B : ℚ) * (d : ℚ)) ∧
      (d + σ) * S - d * S = σ * S ∧
      colReplicationRel m (d + σ) (d * S) B S ∧
      Fintype.card (Σ i : Fin S, CollectionEdgeIdx (𝒞 i)) = d * S ∧
      (∀ j : Fin S, ∀ T ∈ baseCol j,
        (∑ p ∈ Finset.univ.filter
            (fun p : Σ i : Fin S, CollectionEdgeIdx (𝒞 i) ↦ p.1 = j),
          (baseCol p.1).count T) +
        (Finset.univ.filter fun p : Σ i : Fin S, CollectionEdgeIdx (𝒞 i) ↦
          ψ p.1 = j ∧ T ∈ p.2.1.1).card = (d + σ) * (baseCol j).count T) := by
  let i₀ : Fin S := ⟨0, hS⟩
  have hdm : d * m = B * σ := by
    rw [← hcard i₀]
    exact regularCollection_card_mul (hreg i₀)
  have hdm_rat : 0 < m → (d : ℚ) = (B : ℚ) / (m : ℚ) * (σ : ℚ) := by
    intro hm
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    have hq : (d : ℚ) * (m : ℚ) = (B : ℚ) * (σ : ℚ) := by exact_mod_cast hdm
    field_simp
    linarith
  have hBdelta : B * (d + σ) = (B + m) * d := by
    calc
      B * (d + σ) = B * d + B * σ := by ring
      _ = B * d + d * m := by rw [hdm]
      _ = (B + m) * d := by ring
  have hdelta_rat : 0 < B → ((d + σ : ℕ) : ℚ) = ((B : ℚ) + (m : ℚ)) / (B : ℚ) * (d : ℚ) := by
    intro hB
    have hB0 : (B : ℚ) ≠ 0 := by exact_mod_cast hB.ne'
    have hq : (B : ℚ) * ((d : ℚ) + (σ : ℚ)) = ((B : ℚ) + (m : ℚ)) * (d : ℚ) := by
      exact_mod_cast hBdelta
    push_cast
    field_simp
    linarith
  have hdiff : (d + σ) * S - d * S = σ * S := by
    have hmul : (d + σ) * S = d * S + σ * S := by ring
    omega
  have hrel : colReplicationRel m (d + σ) (d * S) B S := by
    rw [colReplicationRel_iff]
    refine ⟨Nat.mul_le_mul_right S (Nat.le_add_right d σ), ?_⟩
    rw [hdiff]
    calc
      m * (d * S) = (d * m) * S := by ring
      _ = (B * σ) * S := by rw [hdm]
      _ = B * (σ * S) := by ring
  have hret : Fintype.card (Σ i : Fin S, CollectionEdgeIdx (𝒞 i)) = d * S := by
    rw [Fintype.card_sigma]
    simp_rw [card_collectionEdgeIdx_eq, hcard]
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]
    ring
  have hcons : ∀ j : Fin S, ∀ T ∈ baseCol j,
      (∑ p ∈ Finset.univ.filter
          (fun p : Σ i : Fin S, CollectionEdgeIdx (𝒞 i) ↦ p.1 = j),
        (baseCol p.1).count T) +
      (Finset.univ.filter fun p : Σ i : Fin S, CollectionEdgeIdx (𝒞 i) ↦
        ψ p.1 = j ∧ T ∈ p.2.1.1).card = (d + σ) * (baseCol j).count T := by
    intro j T hTj
    have hleft :
        (∑ p ∈ Finset.univ.filter
            (fun p : Σ i : Fin S, CollectionEdgeIdx (𝒞 i) ↦ p.1 = j),
          (baseCol p.1).count T) = d * (baseCol j).count T := by
      have hcongr :
          (∑ p ∈ Finset.univ.filter
              (fun p : Σ i : Fin S, CollectionEdgeIdx (𝒞 i) ↦ p.1 = j),
            (baseCol p.1).count T) =
            ∑ _p ∈ Finset.univ.filter
              (fun p : Σ i : Fin S, CollectionEdgeIdx (𝒞 i) ↦ p.1 = j),
              (baseCol j).count T := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [(Finset.mem_filter.mp hp).2]
      rw [hcongr, Finset.sum_const, smul_eq_mul]
      congr 1
      rw [← Fintype.card_subtype]
      let e : CollectionEdgeIdx (𝒞 j) ≃
          {p : Σ i : Fin S, CollectionEdgeIdx (𝒞 i) // p.1 = j} :=
        { toFun := fun x ↦ ⟨⟨j, x⟩, rfl⟩
          invFun := fun p ↦ by
            rcases p with ⟨⟨i, x⟩, hi⟩
            dsimp only at hi
            subst hi
            exact x
          left_inv := fun _ ↦ rfl
          right_inv := fun p ↦ by
            rcases p with ⟨⟨i, x⟩, hi⟩
            dsimp only at hi
            subst hi
            rfl }
      rw [← Fintype.card_congr e, card_collectionEdgeIdx_eq, hcard j]
    have hright :
        (Finset.univ.filter fun p : Σ i : Fin S, CollectionEdgeIdx (𝒞 i) ↦
          ψ p.1 = j ∧ T ∈ p.2.1.1).card = σ * (baseCol j).count T := by
      rw [← Fintype.card_subtype]
      obtain ⟨i₁, hi₁⟩ := hψ.2 j
      let e : {x : CollectionEdgeIdx (𝒞 i₁) // T ∈ x.1.1} ≃
          {p : Σ i : Fin S, CollectionEdgeIdx (𝒞 i) // ψ p.1 = j ∧ T ∈ p.2.1.1} :=
        { toFun := fun x ↦ ⟨⟨i₁, x.1⟩, ⟨hi₁, x.2⟩⟩
          invFun := fun p ↦ by
            rcases p with ⟨⟨i, x⟩, ⟨hψi, hTA⟩⟩
            have hi : i = i₁ := hψ.1 (hψi.trans hi₁.symm)
            subst hi
            exact ⟨x, hTA⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun p ↦ by
            rcases p with ⟨⟨i, x⟩, ⟨hψi, hTA⟩⟩
            have hi : i = i₁ := hψ.1 (hψi.trans hi₁.symm)
            subst hi
            rfl }
      rw [← Fintype.card_congr e, Fintype.card_subtype,
        card_filter_collectionEdgeIdx (𝒞 i₁) (fun A ↦ T ∈ A)]
      have hreg_i₁ := ((isRegularDonorCollection_iff B m σ (baseCol (ψ i₁)) (𝒞 i₁)).mp
        (hreg i₁)).2.2 T (hi₁ ▸ hTj)
      rw [hi₁] at hreg_i₁
      exact hreg_i₁
    rw [hleft, hright]
    ring
  exact ⟨hdm, hdm_rat, hBdelta, hdelta_rat, hdiff, hrel, hret, hcons⟩

/-- Retained scheduling column indexed by `p = ⟨i, e⟩` formed by appending the reassigned
codeword subset `e.1.1` (from `𝒞 i`) to baseline column `baseCol i`. -/
def reassignedScheduleCol {K S : ℕ}
    (baseCol : Fin S → Multiset (Finset (Fin K)))
    (𝒞 : Fin S → Multiset (Finset (Finset (Fin K))))
    (p : Σ i : Fin S, CollectionEdgeIdx (𝒞 i)) :
    Multiset (Finset (Fin K)) :=
  baseCol p.1 + p.2.1.1.val

lemma reassignedScheduleCol_def {K S : ℕ}
    (baseCol : Fin S → Multiset (Finset (Fin K)))
    (𝒞 : Fin S → Multiset (Finset (Finset (Fin K))))
    (p : Σ i : Fin S, CollectionEdgeIdx (𝒞 i)) :
    reassignedScheduleCol baseCol 𝒞 p = baseCol p.1 + p.2.1.1.val := by
  rw [reassignedScheduleCol]

/-- Column-wise validity, codeword count `B + m`, and asymmetric DoF formulas for each retained
column `reassignedScheduleCol baseCol 𝒞 p`. -/
theorem reassignedScheduleCol_props {K S t B m σ β : ℕ} {𝒦 : Finset (Fin K)}
    {ψ : Fin S → Fin S} {baseCol : Fin S → Multiset (Finset (Fin K))}
    {𝒞 : Fin S → Multiset (Finset (Finset (Fin K)))}
    (p : Σ i : Fin S, CollectionEdgeIdx (𝒞 i))
    (hbase : ∀ j, ValidGroupSet t 𝒦 (baseCol j))
    (hbase_card : (baseCol p.1).card = B)
    (hβ : ∀ k ∈ 𝒦, userStreamCount (baseCol p.1) k = β)
    (hreg : IsRegularDonorCollection B m σ (baseCol (ψ p.1)) (𝒞 p.1)) :
    ValidGroupSet t 𝒦 (reassignedScheduleCol baseCol 𝒞 p) ∧
      (reassignedScheduleCol baseCol 𝒞 p).card = B + m ∧
      asymDoF 𝒦 (reassignedScheduleCol baseCol 𝒞 p) = B * (t + 1) + m * (t + 1) ∧
      asymDoF 𝒦 (reassignedScheduleCol baseCol 𝒞 p) = 𝒦.card * β + m * (t + 1) := by
  have hp_mem : p.2.1.1 ∈ 𝒞 p.1 := Multiset.mem_toFinset.mp p.2.1.2
  have hreg' := (isRegularDonorCollection_iff B m σ (baseCol (ψ p.1)) (𝒞 p.1)).mp hreg
  have hp_sub : ∀ T ∈ p.2.1.1, T ∈ baseCol (ψ p.1) := (hreg'.2.1 p.2.1.1 hp_mem).1
  have hp_card : p.2.1.1.val.card = m := by
    rw [Finset.card_val]
    exact (hreg'.2.1 p.2.1.1 hp_mem).2
  have hp_valid : ValidGroupSet t 𝒦 p.2.1.1.val := by
    rw [validGroupSet_iff]
    intro T hT
    exact (validGroupSet_iff t 𝒦 (baseCol (ψ p.1))).mp (hbase (ψ p.1)) T
      (hp_sub T (Finset.mem_val.mp hT))
  have hdof := asymDoF_add_eq 𝒦 (hbase p.1) hp_valid hbase_card hp_card hβ
  rw [reassignedScheduleCol_def]
  refine ⟨(validGroupSet_add t 𝒦 (baseCol p.1) p.2.1.1.val).mpr ⟨hbase p.1, hp_valid⟩, ?_,
    hdof.1, hdof.2⟩
  rw [Multiset.card_add, hbase_card, hp_card]

private lemma count_finset_sum {α ι : Type*} [DecidableEq α] (s : Finset ι)
    (f : ι → Multiset α) (a : α) :
    (∑ i ∈ s, f i).count a = ∑ i ∈ s, (f i).count a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp [Finset.sum_insert hx, ih]

private lemma sum_regularDonorCollection_val {K B m σ : ℕ}
    {donor : Multiset (Finset (Fin K))} {𝒞₀ : Multiset (Finset (Finset (Fin K)))}
    (hreg : IsRegularDonorCollection B m σ donor 𝒞₀) :
    ∑ e : CollectionEdgeIdx 𝒞₀, e.1.1.val = σ • donor := by
  rw [isRegularDonorCollection_iff] at hreg
  ext T
  rw [count_finset_sum, Multiset.count_nsmul]
  have hcount : ∀ e : CollectionEdgeIdx 𝒞₀, e.1.1.val.count T = if T ∈ e.1.1 then 1 else 0 :=
    fun e ↦ by
      by_cases hT : T ∈ e.1.1
      · simp [hT, Multiset.count_eq_one_of_mem e.1.1.nodup hT]
      · simp [hT]
  simp_rw [hcount]
  rw [← Finset.card_filter, card_filter_collectionEdgeIdx 𝒞₀ (fun A ↦ T ∈ A)]
  by_cases hT : T ∈ donor
  · exact hreg.2.2 T hT
  · have hemp : (𝒞₀.filter fun A ↦ T ∈ A) = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro A hA
      rw [Multiset.mem_filter] at hA
      exact hT ((hreg.2.1 A hA.1).1 T hA.2)
    rw [hemp, Multiset.card_zero, Multiset.count_eq_zero.mpr hT, mul_zero]

/-- Exact multiset conservation across all `S̃ = d * S` retained columns: summing
`reassignedScheduleCol baseCol 𝒞 p` over `p : Σ i : Fin S, CollectionEdgeIdx (𝒞 i)` equals
`δ = d + σ` copies of the baseline schedule multiset `∑ j : Fin S, baseCol j`. -/
theorem reassignedSchedule_multiset_conservation {K S B m d σ : ℕ}
    {ψ : Fin S → Fin S} (hψ : Function.Bijective ψ)
    {baseCol : Fin S → Multiset (Finset (Fin K))}
    {𝒞 : Fin S → Multiset (Finset (Finset (Fin K)))}
    (hreg : ∀ i, IsRegularDonorCollection B m σ (baseCol (ψ i)) (𝒞 i))
    (hcard : ∀ i, (𝒞 i).card = d) :
    ∑ p : Σ i : Fin S, CollectionEdgeIdx (𝒞 i), reassignedScheduleCol baseCol 𝒞 p =
      (d + σ) • ∑ j : Fin S, baseCol j := by
  simp_rw [reassignedScheduleCol_def]
  rw [Fintype.sum_sigma]
  have hinner : ∀ i : Fin S,
      (∑ e : CollectionEdgeIdx (𝒞 i), (baseCol i + e.1.1.val)) =
        d • baseCol i + σ • baseCol (ψ i) := fun i ↦ by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_collectionEdgeIdx_eq,
      hcard i, sum_regularDonorCollection_val (hreg i)]
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.smul_sum]
  have hbij : ∑ i : Fin S, baseCol (ψ i) = ∑ j : Fin S, baseCol j :=
    Fintype.sum_bijective ψ hψ (fun i ↦ baseCol (ψ i)) (fun j ↦ baseCol j) (fun _ ↦ rfl)
  rw [hbij, ← add_smul]

/-- Derived-`d` form of regular schedule relations (Subsection IV-A of
`Revised_and_Submit_1/Asymmetric_full_multicast_scheduling.tex`, `arXiv:2603.06534v3`) for
`0 < S` and `0 < m`: deduces `m ∣ B * σ`, common collection size `(𝒞 i).card = (B * σ) / m`,
exact multiset conservation across all `S̃ = d * S` retained columns, and all conclusions of
`regularSchedule_relations`. -/
theorem regularSchedule_relations_of_pos {K S B m σ : ℕ} (hS : 0 < S) (hm : 0 < m)
    {ψ : Fin S → Fin S} (hψ : Function.Bijective ψ)
    {baseCol : Fin S → Multiset (Finset (Fin K))}
    {𝒞 : Fin S → Multiset (Finset (Finset (Fin K)))}
    (hreg : ∀ i, IsRegularDonorCollection B m σ (baseCol (ψ i)) (𝒞 i)) :
    let d := (B * σ) / m
    m ∣ B * σ ∧
      (∀ i, (𝒞 i).card = d) ∧
      (∑ p : Σ i : Fin S, CollectionEdgeIdx (𝒞 i), reassignedScheduleCol baseCol 𝒞 p =
        (d + σ) • ∑ j : Fin S, baseCol j) ∧
      d * m = B * σ ∧
      (0 < m → (d : ℚ) = (B : ℚ) / (m : ℚ) * (σ : ℚ)) ∧
      B * (d + σ) = (B + m) * d ∧
      (0 < B → ((d + σ : ℕ) : ℚ) = ((B : ℚ) + (m : ℚ)) / (B : ℚ) * (d : ℚ)) ∧
      (d + σ) * S - d * S = σ * S ∧
      colReplicationRel m (d + σ) (d * S) B S ∧
      Fintype.card (Σ i : Fin S, CollectionEdgeIdx (𝒞 i)) = d * S ∧
      (∀ j : Fin S, ∀ T ∈ baseCol j,
        (∑ p ∈ Finset.univ.filter
            (fun p : Σ i : Fin S, CollectionEdgeIdx (𝒞 i) ↦ p.1 = j),
          (baseCol p.1).count T) +
        (Finset.univ.filter fun p : Σ i : Fin S, CollectionEdgeIdx (𝒞 i) ↦
          ψ p.1 = j ∧ T ∈ p.2.1.1).card = (d + σ) * (baseCol j).count T) := by
  let d := (B * σ) / m
  have hdvd : m ∣ B * σ :=
    ⟨(𝒞 ⟨0, hS⟩).card, (regularCollection_card_mul (hreg ⟨0, hS⟩)).symm.trans (mul_comm _ _)⟩
  have hcard : ∀ i, (𝒞 i).card = d := fun i ↦ by
    have hi : (𝒞 i).card * m = B * σ := regularCollection_card_mul (hreg i)
    have hd : d * m = B * σ := Nat.div_mul_cancel hdvd
    exact Nat.eq_of_mul_eq_mul_right hm (hi.trans hd.symm)
  exact ⟨hdvd, hcard, reassignedSchedule_multiset_conservation hψ hreg hcard,
    regularSchedule_relations hS hψ hreg hcard⟩

/-! ### Minimal regularity parameters `g_m = gcd(B, m)` and repetition scaling -/

/-- Minimal positive column count `d = B / g_m` solving `d * m = B * σ` for `g_m = gcd(B, m)`
(Subsection IV-A of `Revised_and_Submit_1/Asymmetric_full_multicast_scheduling.tex`,
`arXiv:2603.06534v3`). -/
def minRegularD (B m : ℕ) : ℕ :=
  B / Nat.gcd B m

lemma minRegularD_def (B m : ℕ) : minRegularD B m = B / Nat.gcd B m := by
  rw [minRegularD]

/-- Minimal positive regularity multiplicity `σ = m / g_m` solving `d * m = B * σ` for
`g_m = gcd(B, m)` (Subsection IV-A of
`Revised_and_Submit_1/Asymmetric_full_multicast_scheduling.tex`, `arXiv:2603.06534v3`). -/
def minRegularSigma (B m : ℕ) : ℕ :=
  m / Nat.gcd B m

lemma minRegularSigma_def (B m : ℕ) : minRegularSigma B m = m / Nat.gcd B m := by
  rw [minRegularSigma]

/-- Minimal table repetition factor `δ = (B + m) / g_m` for `g_m = gcd(B, m)` (Subsection IV-A
of `Revised_and_Submit_1/Asymmetric_full_multicast_scheduling.tex`, `arXiv:2603.06534v3`). -/
def minRegularDelta (B m : ℕ) : ℕ :=
  (B + m) / Nat.gcd B m

lemma minRegularDelta_def (B m : ℕ) : minRegularDelta B m = (B + m) / Nat.gcd B m := by
  rw [minRegularDelta]

/-- For positive `B` and `m`, the `g_m = gcd(B, m)` quotients `(minRegularD B m, minRegularSigma
B m, minRegularDelta B m)` give a positive solution to `d * m = B * σ` and `d + σ = δ`. -/
theorem minRegular_eq {B m : ℕ} (hB : 0 < B) (hm : 0 < m) :
    0 < minRegularD B m ∧ 0 < minRegularSigma B m ∧
      minRegularD B m * m = B * minRegularSigma B m ∧
      minRegularD B m + minRegularSigma B m = minRegularDelta B m := by
  have hg : 0 < Nat.gcd B m := Nat.gcd_pos_of_pos_left m hB
  have hBd : minRegularD B m * Nat.gcd B m = B := by
    rw [minRegularD_def]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left B m)
  have hmd : minRegularSigma B m * Nat.gcd B m = m := by
    rw [minRegularSigma_def]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_right B m)
  have hd_pos : 0 < minRegularD B m := by
    rw [minRegularD_def]
    exact Nat.div_pos (Nat.le_of_dvd hB (Nat.gcd_dvd_left B m)) hg
  have hs_pos : 0 < minRegularSigma B m := by
    rw [minRegularSigma_def]
    exact Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right B m)) hg
  have hmul : minRegularD B m * m = B * minRegularSigma B m := by
    calc
      minRegularD B m * m
          = minRegularD B m * (minRegularSigma B m * Nat.gcd B m) := by rw [hmd]
      _ = (minRegularD B m * Nat.gcd B m) * minRegularSigma B m := by ring
      _ = B * minRegularSigma B m := by rw [hBd]
  have hsum : minRegularD B m + minRegularSigma B m = minRegularDelta B m := by
    have hadd : B + m = (minRegularD B m + minRegularSigma B m) * Nat.gcd B m := by
      calc
        B + m = minRegularD B m * Nat.gcd B m + minRegularSigma B m * Nat.gcd B m := by
          rw [hBd, hmd]
        _ = (minRegularD B m + minRegularSigma B m) * Nat.gcd B m := by ring
    rw [minRegularDelta_def, hadd, Nat.mul_div_cancel _ hg]
  exact ⟨hd_pos, hs_pos, hmul, hsum⟩

/-- Every positive integer solution `(d, σ)` of `d * m = B * σ` (with `0 < B, m`) is a common
positive integer multiple `k` of `(minRegularD B m, minRegularSigma B m)` and scales the table
repetition factor `δ = d + σ = k * minRegularDelta B m`. -/
theorem regular_solution_multiple_of_minimal {B m d σ : ℕ} (hB : 0 < B) (hm : 0 < m)
    (hd : 0 < d) (hdm : d * m = B * σ) :
    ∃ k : ℕ, 0 < k ∧ d = k * minRegularD B m ∧ σ = k * minRegularSigma B m ∧
      d + σ = k * minRegularDelta B m := by
  have hg : 0 < Nat.gcd B m := Nat.gcd_pos_of_pos_left m hB
  have hmin := minRegular_eq hB hm
  have hBd : minRegularD B m * Nat.gcd B m = B := by
    rw [minRegularD_def]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left B m)
  have hmd : minRegularSigma B m * Nat.gcd B m = m := by
    rw [minRegularSigma_def]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_right B m)
  have hcop : Nat.Coprime (minRegularD B m) (minRegularSigma B m) := by
    rw [minRegularD_def, minRegularSigma_def]
    exact Nat.coprime_div_gcd_div_gcd hg
  have hred_mul : (d * minRegularSigma B m) * Nat.gcd B m =
      (minRegularD B m * σ) * Nat.gcd B m := by
    calc
      (d * minRegularSigma B m) * Nat.gcd B m
          = d * (minRegularSigma B m * Nat.gcd B m) := by ring
      _ = d * m := by rw [hmd]
      _ = B * σ := hdm
      _ = (minRegularD B m * Nat.gcd B m) * σ := by rw [hBd]
      _ = (minRegularD B m * σ) * Nat.gcd B m := by ring
  have hred : d * minRegularSigma B m = minRegularD B m * σ :=
    Nat.eq_of_mul_eq_mul_right hg hred_mul
  have hdvd : minRegularD B m ∣ d := by
    have h1 : minRegularD B m ∣ d * minRegularSigma B m := ⟨σ, hred⟩
    exact hcop.dvd_of_dvd_mul_right h1
  obtain ⟨k, hk_eq⟩ := hdvd
  have hd_eq : d = k * minRegularD B m := hk_eq.trans (Nat.mul_comm _ _)
  have hk_pos : 0 < k := by
    by_contra hk0
    have hkzero : k = 0 := by omega
    rw [hkzero, Nat.zero_mul] at hd_eq
    omega
  have hσ_mul : minRegularD B m * (k * minRegularSigma B m) = minRegularD B m * σ := by
    calc
      minRegularD B m * (k * minRegularSigma B m)
          = (k * minRegularD B m) * minRegularSigma B m := by ring
      _ = d * minRegularSigma B m := by rw [← hd_eq]
      _ = minRegularD B m * σ := hred
  have hσ_eq : σ = k * minRegularSigma B m :=
    (Nat.eq_of_mul_eq_mul_left hmin.1 hσ_mul).symm
  have hδ_eq : d + σ = k * minRegularDelta B m := by
    calc
      d + σ = k * minRegularD B m + k * minRegularSigma B m := by rw [hd_eq, hσ_eq]
      _ = k * (minRegularD B m + minRegularSigma B m) := by ring
      _ = k * minRegularDelta B m := by rw [hmin.2.2.2]
  exact ⟨k, hk_pos, hd_eq, hσ_eq, hδ_eq⟩

/-- Minimality of `(minRegularD B m, minRegularSigma B m, minRegularDelta B m)` among all positive
integer solutions `(d, σ)` of `d * m = B * σ`. -/
theorem minRegular_le_of_eq {B m d σ : ℕ} (hB : 0 < B) (hm : 0 < m) (hd : 0 < d)
    (hdm : d * m = B * σ) :
    minRegularD B m ≤ d ∧ minRegularSigma B m ≤ σ ∧ minRegularDelta B m ≤ d + σ := by
  obtain ⟨k, hk, hd_eq, hσ_eq, hδ_eq⟩ :=
    regular_solution_multiple_of_minimal hB hm hd hdm
  refine ⟨?_, ?_, ?_⟩
  · rw [hd_eq]
    exact Nat.le_mul_of_pos_left _ hk
  · rw [hσ_eq]
    exact Nat.le_mul_of_pos_left _ hk
  · rw [hδ_eq]
    exact Nat.le_mul_of_pos_left _ hk

/-! ### Necessary condition for `C₂` -/

/-- Necessary condition for linear decodability constraint `C₂`: adding `m` groups of size
`t + 1` to a `β`-regular base schedule over `𝒦` requires `|𝒦| * β + m * (t + 1) ≤ |𝒦| * G`. -/
theorem condC2_necessary_add_mul {K t G m β : ℕ} {𝒦 : Finset (Fin K)}
    {base add : Multiset (Finset (Fin K))} (hadd : ValidGroupSet t 𝒦 add)
    (hcard : add.card = m) (hβ : ∀ k ∈ 𝒦, userStreamCount base k = β)
    (hC2 : CondC2 G 𝒦 (base + add)) :
    𝒦.card * β + m * (t + 1) ≤ 𝒦.card * G := by
  have hsum : ∑ k ∈ 𝒦, userStreamCount (base + add) k = 𝒦.card * β + m * (t + 1) := by
    simp_rw [userStreamCount_add, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun k hk ↦ hβ k hk, Finset.sum_const, smul_eq_mul,
      sum_userStreamCount_eq 𝒦 hadd, hcard]
  have hle : ∑ k ∈ 𝒦, userStreamCount (base + add) k ≤ ∑ _k ∈ 𝒦, G :=
    Finset.sum_le_sum fun k hk ↦ (condC2_iff G 𝒦 (base + add)).mp hC2 k hk
  rw [hsum, Finset.sum_const, smul_eq_mul] at hle
  exact hle

/-- Rearranged form `m * (t + 1) ≤ |𝒦| * (G - β)` of the necessary condition for `C₂` whenever
`β ≤ G`. -/
theorem condC2_necessary_add_mul_sub {K t G m β : ℕ} {𝒦 : Finset (Fin K)}
    {base add : Multiset (Finset (Fin K))} (hadd : ValidGroupSet t 𝒦 add)
    (hcard : add.card = m) (hβ : ∀ k ∈ 𝒦, userStreamCount base k = β)
    (hC2 : CondC2 G 𝒦 (base + add)) (hβG : β ≤ G) :
    m * (t + 1) ≤ 𝒦.card * (G - β) := by
  have hmain := condC2_necessary_add_mul hadd hcard hβ hC2
  rw [Nat.mul_sub_left_distrib]
  have hle : 𝒦.card * β ≤ 𝒦.card * G := Nat.mul_le_mul_left _ hβG
  omega

/-- Floor necessary bound `m ≤ ⌊(G - β) * |𝒦| / (t + 1)⌋` for linear decodability condition
`C₂` (`Revised_and_Submit_1/Asymmetric_full_multicast_scheduling.tex:108–113`,
`arXiv:2603.06534v3`). -/
theorem condC2_necessary_le_div {K t G m β : ℕ} {𝒦 : Finset (Fin K)}
    {base add : Multiset (Finset (Fin K))} (hadd : ValidGroupSet t 𝒦 add)
    (hcard : add.card = m) (hβ : ∀ k ∈ 𝒦, userStreamCount base k = β)
    (hC2 : CondC2 G 𝒦 (base + add)) (hβG : β ≤ G) :
    m ≤ (G - β) * 𝒦.card / (t + 1) := by
  have hmul := condC2_necessary_add_mul_sub hadd hcard hβ hC2 hβG
  rw [Nat.mul_comm 𝒦.card (G - β)] at hmul
  exact (Nat.le_div_iff_mul_le (Nat.succ_pos t)).mpr hmul

/-! ### Example 2 base columns, candidate collections, and feasibility helper -/

/-- The two baseline columns `𝒮(1), 𝒮(2)` from `exmp2` over `Fin 5` (0-indexed). -/
def exmp2BaseCol (i : Fin 2) : Finset (Finset (Fin 5)) :=
  if i = 0 then
    {{0, 1, 2}, {0, 1, 3}, {2, 3, 4}, {1, 2, 4}, {0, 3, 4}}
  else
    {{0, 1, 4}, {0, 2, 3}, {1, 2, 3}, {1, 3, 4}, {0, 2, 4}}

lemma exmp2BaseCol_def (i : Fin 2) :
    exmp2BaseCol i = if i = 0 then
      {{0, 1, 2}, {0, 1, 3}, {2, 3, 4}, {1, 2, 4}, {0, 3, 4}}
    else
      {{0, 1, 4}, {0, 2, 3}, {1, 2, 3}, {1, 3, 4}, {0, 2, 4}} := by
  rw [exmp2BaseCol]

@[simp]
lemma exmp2BaseCol_zero :
    exmp2BaseCol 0 = {{0, 1, 2}, {0, 1, 3}, {2, 3, 4}, {1, 2, 4}, {0, 3, 4}} := by
  rw [exmp2BaseCol]
  decide

@[simp]
lemma exmp2BaseCol_one :
    exmp2BaseCol 1 = {{0, 1, 4}, {0, 2, 3}, {1, 2, 3}, {1, 3, 4}, {0, 2, 4}} := by
  rw [exmp2BaseCol]
  decide

/-- The two `(5, 3, 3)`-regular reassigned candidate collections `𝒞₁, 𝒞₂` (`σ = 3`) from
Example 2. -/
def exmp2Cand (i : Fin 2) : Finset (Finset (Finset (Fin 5))) :=
  if i = 0 then
    { {{0, 1, 4}, {0, 2, 3}, {1, 2, 3}},
      {{0, 1, 4}, {1, 2, 3}, {0, 2, 4}},
      {{0, 2, 3}, {1, 3, 4}, {0, 1, 4}},
      {{0, 2, 3}, {1, 3, 4}, {0, 2, 4}},
      {{1, 2, 3}, {0, 2, 4}, {1, 3, 4}} }
  else
    { {{0, 1, 2}, {2, 3, 4}, {0, 1, 3}},
      {{0, 1, 2}, {0, 3, 4}, {1, 2, 4}},
      {{0, 1, 3}, {2, 3, 4}, {1, 2, 4}},
      {{0, 1, 3}, {1, 2, 4}, {0, 3, 4}},
      {{2, 3, 4}, {0, 1, 2}, {0, 3, 4}} }

lemma exmp2Cand_def (i : Fin 2) :
    exmp2Cand i = if i = 0 then
      { {{0, 1, 4}, {0, 2, 3}, {1, 2, 3}},
        {{0, 1, 4}, {1, 2, 3}, {0, 2, 4}},
        {{0, 2, 3}, {1, 3, 4}, {0, 1, 4}},
        {{0, 2, 3}, {1, 3, 4}, {0, 2, 4}},
        {{1, 2, 3}, {0, 2, 4}, {1, 3, 4}} }
    else
      { {{0, 1, 2}, {2, 3, 4}, {0, 1, 3}},
        {{0, 1, 2}, {0, 3, 4}, {1, 2, 4}},
        {{0, 1, 3}, {2, 3, 4}, {1, 2, 4}},
        {{0, 1, 3}, {1, 2, 4}, {0, 3, 4}},
        {{2, 3, 4}, {0, 1, 2}, {0, 3, 4}} } := by
  rw [exmp2Cand]

@[simp]
lemma exmp2Cand_zero :
    exmp2Cand 0 =
      { {{0, 1, 4}, {0, 2, 3}, {1, 2, 3}},
        {{0, 1, 4}, {1, 2, 3}, {0, 2, 4}},
        {{0, 2, 3}, {1, 3, 4}, {0, 1, 4}},
        {{0, 2, 3}, {1, 3, 4}, {0, 2, 4}},
        {{1, 2, 3}, {0, 2, 4}, {1, 3, 4}} } := by
  rw [exmp2Cand]
  decide

@[simp]
lemma exmp2Cand_one :
    exmp2Cand 1 =
      { {{0, 1, 2}, {2, 3, 4}, {0, 1, 3}},
        {{0, 1, 2}, {0, 3, 4}, {1, 2, 4}},
        {{0, 1, 3}, {2, 3, 4}, {1, 2, 4}},
        {{0, 1, 3}, {1, 2, 4}, {0, 3, 4}},
        {{2, 3, 4}, {0, 1, 2}, {0, 3, 4}} } := by
  rw [exmp2Cand]
  decide

/-- Retained scheduling column formed by appending candidate subset `A` to baseline column `i`. -/
def exmp2RetainedCol (i : Fin 2) (A : Finset (Finset (Fin 5))) : Multiset (Finset (Fin 5)) :=
  (exmp2BaseCol i).val + A.val

lemma exmp2RetainedCol_def (i : Fin 2) (A : Finset (Finset (Fin 5))) :
    exmp2RetainedCol i A = (exmp2BaseCol i).val + A.val := by
  rw [exmp2RetainedCol]

private lemma userStreamCount_finset_val {K : ℕ} (s : Finset (Finset (Fin K))) (k : Fin K) :
    userStreamCount s.val k = (s.filter fun T ↦ k ∈ T).card := by
  rw [userStreamCount_def, ← Finset.filter_val]
  rfl

private lemma groupMultiplicity_finset_val {K : ℕ} (s : Finset (Finset (Fin K)))
    (T : Finset (Fin K)) :
    groupMultiplicity s.val T = if T ∈ s then 1 else 0 := by
  rw [groupMultiplicity_def]
  by_cases hT : T ∈ s
  · simp [hT, Multiset.count_eq_one_of_mem s.nodup hT]
  · simp [hT]

private lemma exmp2RetainedCol_valid (i : Fin 2) {A : Finset (Finset (Fin 5))}
    (hA : A ∈ exmp2Cand i) :
    ValidGroupSet 2 Finset.univ (exmp2RetainedCol i A) := by
  rw [validGroupSet_iff]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
  rcases hi with rfl | rfl
  · simp only [exmp2Cand_zero, Finset.mem_insert, Finset.mem_singleton] at hA
    intro T hT
    rcases hA with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [exmp2RetainedCol_def, exmp2BaseCol_zero, Multiset.mem_add, Finset.mem_val,
        Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> decide
  · simp only [exmp2Cand_one, Finset.mem_insert, Finset.mem_singleton] at hA
    intro T hT
    rcases hA with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [exmp2RetainedCol_def, exmp2BaseCol_one, Multiset.mem_add, Finset.mem_val,
        Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> decide

/-- **Example 2 base, regularity, and linear-decodability helper
(`Revised_and_Submit_1/Asymmetric_full_multicast_scheduling.tex:232–250`, `arXiv:2603.06534v3`)**:
For `(L, G, t, Ω) = (11, 6, 2, 5)`, both baseline columns `exmp2BaseCol i` are valid `3`-regular
schedules of size `B = 5`, both candidate collections `exmp2Cand i` are `(5, 3, 3)`-regular
(`d = 5, σ = 3`) over the cyclic donor column, and all `10` retained columns
`exmp2RetainedCol i A` satisfy `ValidGroupSet 2`, `CondC1 11`, `CondC2 6`, and `asymDoF = 24`. -/
theorem exmp2_base_regular_and_conds :
    let 𝒦 : Finset (Fin 5) := Finset.univ
    (∀ i : Fin 2,
      ValidGroupSet 2 𝒦 (exmp2BaseCol i).val ∧ (exmp2BaseCol i).card = 5 ∧
        ∀ k ∈ 𝒦, userStreamCount (exmp2BaseCol i).val k = 3) ∧
      (∀ i : Fin 2,
        IsRegularDonorCollection 5 3 3 (exmp2BaseCol (cyclicDonorMap 2 i)).val
            (exmp2Cand i).val ∧
          (exmp2Cand i).card = 5) ∧
      (∀ i : Fin 2, ∀ A ∈ exmp2Cand i,
        ValidGroupSet 2 𝒦 (exmp2RetainedCol i A) ∧
          CondC1 11 𝒦 (exmp2RetainedCol i A) ∧
          CondC2 6 𝒦 (exmp2RetainedCol i A) ∧
          asymDoF 𝒦 (exmp2RetainedCol i A) = 24) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
    rcases hi with rfl | rfl
    · refine ⟨?_, by decide, ?_⟩
      · rw [validGroupSet_iff]
        intro T hT
        simp only [exmp2BaseCol_zero, Finset.mem_val, Finset.mem_insert,
          Finset.mem_singleton] at hT
        rcases hT with rfl | rfl | rfl | rfl | rfl <;> decide
      · intro k _
        rw [userStreamCount_finset_val, exmp2BaseCol_zero]
        fin_cases k <;> decide
    · refine ⟨?_, by decide, ?_⟩
      · rw [validGroupSet_iff]
        intro T hT
        simp only [exmp2BaseCol_one, Finset.mem_val, Finset.mem_insert,
          Finset.mem_singleton] at hT
        rcases hT with rfl | rfl | rfl | rfl | rfl <;> decide
      · intro k _
        rw [userStreamCount_finset_val, exmp2BaseCol_one]
        fin_cases k <;> decide
  · intro i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
    rcases hi with rfl | rfl
    · refine ⟨?_, by decide⟩
      rw [isRegularDonorCollection_iff]
      have hcy : cyclicDonorMap 2 0 = 1 := by decide
      rw [hcy]
      refine ⟨by decide, ?_, ?_⟩
      · intro A hA
        simp only [Finset.mem_val, exmp2Cand_zero, Finset.mem_insert,
          Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        · rw [exmp2BaseCol_one]
          decide
      · intro T hT
        simp only [Finset.mem_val, exmp2BaseCol_one, Finset.mem_insert,
          Finset.mem_singleton] at hT
        rcases hT with rfl | rfl | rfl | rfl | rfl <;>
        · rw [exmp2Cand_zero, exmp2BaseCol_one]
          decide
    · refine ⟨?_, by decide⟩
      rw [isRegularDonorCollection_iff]
      have hcy : cyclicDonorMap 2 1 = 0 := by decide
      rw [hcy]
      refine ⟨by decide, ?_, ?_⟩
      · intro A hA
        simp only [Finset.mem_val, exmp2Cand_one, Finset.mem_insert,
          Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        · rw [exmp2BaseCol_zero]
          decide
      · intro T hT
        simp only [Finset.mem_val, exmp2BaseCol_zero, Finset.mem_insert,
          Finset.mem_singleton] at hT
        rcases hT with rfl | rfl | rfl | rfl | rfl <;>
        · rw [exmp2Cand_one, exmp2BaseCol_zero]
          decide
  · intro i A hA
    have hval := exmp2RetainedCol_valid i hA
    refine ⟨hval, ?_, ?_, ?_⟩
    · rw [condC1_iff]
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
      rcases hi with rfl | rfl
      · simp only [exmp2Cand_zero, Finset.mem_insert, Finset.mem_singleton] at hA
        intro T hT
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        · simp only [exmp2RetainedCol_def, userStreamCount_add, userStreamCount_finset_val,
            groupMultiplicity_add, groupMultiplicity_finset_val, exmp2BaseCol_zero] at hT ⊢
          simp only [Multiset.mem_add, Finset.mem_val, Finset.mem_insert,
            Finset.mem_singleton] at hT
          rcases hT with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> decide
      · simp only [exmp2Cand_one, Finset.mem_insert, Finset.mem_singleton] at hA
        intro T hT
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        · simp only [exmp2RetainedCol_def, userStreamCount_add, userStreamCount_finset_val,
            groupMultiplicity_add, groupMultiplicity_finset_val, exmp2BaseCol_one] at hT ⊢
          simp only [Multiset.mem_add, Finset.mem_val, Finset.mem_insert,
            Finset.mem_singleton] at hT
          rcases hT with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> decide
    · rw [condC2_iff]
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
      rcases hi with rfl | rfl
      · simp only [exmp2Cand_zero, Finset.mem_insert, Finset.mem_singleton] at hA
        intro k _
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        · rw [exmp2RetainedCol_def, userStreamCount_add, userStreamCount_finset_val,
            userStreamCount_finset_val, exmp2BaseCol_zero]
          fin_cases k <;> decide
      · simp only [exmp2Cand_one, Finset.mem_insert, Finset.mem_singleton] at hA
        intro k _
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        · rw [exmp2RetainedCol_def, userStreamCount_add, userStreamCount_finset_val,
            userStreamCount_finset_val, exmp2BaseCol_one]
          fin_cases k <;> decide
    · rw [asymDoF_eq_card_mul Finset.univ hval, exmp2RetainedCol_def, Multiset.card_add]
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
      rcases hi with rfl | rfl
      · simp only [exmp2Cand_zero, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl <;> decide
      · simp only [exmp2Cand_one, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl <;> decide

end Papers.arxiv_2603_06534
