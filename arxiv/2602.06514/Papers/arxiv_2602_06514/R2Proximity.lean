module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danny Hermelin, Dvir Shabtay, "Fast
   Makespan Minimization via Short ILPs", arXiv:2602.06514, https://arxiv.org/abs/2602.06514.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_06514/README.md.
-/

public import Papers.arxiv_2602_06514.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded-Knapsack Equivalence and 1D Steinitz Proximity for `R2 || C_max`

This module establishes the first half of our unconditional algorithm for `R2 || C_max`
(Corollary 1, `main.tex:510-512`):

* Exact reduction (`r2_exists_schedule_iff_knapsack`) of `R2 || C_max` makespan feasibility to
  bounded 0-1 knapsack on a ratio-sorted list of positive-weight job types
  `(a, b, c) ∈ {1, …, P} × {0, …, P} × ℕ` plus zero-weight jobs.
* Structural specification of the greedy fractional-prefix pass (`greedyVec_spec`).
* **1D Steinitz / Zero-Sum-Free Sublist Lemma (`exists_equal_sum_sublists`)**: any two lists of
  weights in `[1, P]` with `|ps.sum - ns.sum| ≤ P - 1` and total length at least `2 P` contain
  nonempty equal-sum sublists.
* **Exact Bounded-Knapsack Proximity Theorem (`knapsack_proximity`)**: there exists an optimal
  bounded-knapsack count vector `x*` at `ℓ₁` distance at most `2 P - 1` from the greedy prefix
  `g = greedyVec ts C`.
-/

public section

namespace Papers.arxiv_2602_06514

open Finset

/-! ## Type Grouping and Bounded Knapsack Equivalence for `R2 || C_max` -/

/-- A positive-weight job type `(a, b, c)` representing `c` jobs with `(p₁, p₂) = (a, b)`. -/
structure JobType where
  /-- Processing time on machine 1 (`1 ≤ a ≤ P`). -/
  a : ℕ
  /-- Processing time on machine 2 (`b ≤ P`). -/
  b : ℕ
  /-- Multiplicity of this job type. -/
  c : ℕ
  deriving DecidableEq

/-- A list `ts` of job types faithfully represents the positive-weight jobs of `(p₁, p₂)` with
entries bounded by `P` and sorted in non-increasing ratio order `b / a`. -/
structure ValidTypeList {n : ℕ} (p₁ p₂ : Fin n → ℕ) (P : ℕ) (ts : List JobType) : Prop where
  /-- Every job has processing times bounded by `P`. -/
  bound_p₁ : ∀ j : Fin n, p₁ j ≤ P
  bound_p₂ : ∀ j : Fin n, p₂ j ≤ P
  /-- Every type in `ts` has `1 ≤ a ≤ P` and `b ≤ P`. -/
  type_bounds : ∀ t ∈ ts, 1 ≤ t.a ∧ t.a ≤ P ∧ t.b ≤ P
  /-- Distinct types have distinct `(a, b)` pairs. -/
  nodup_ab : (ts.map fun t => (t.a, t.b)).Nodup
  /-- Every `(a, b) ∈ {1..P} × {0..P}` appears in `ts`. -/
  complete_ab : ∀ a b, 1 ≤ a → a ≤ P → b ≤ P → ∃ t ∈ ts, t.a = a ∧ t.b = b
  /-- Each type's count `t.c` equals the number of jobs with `(p₁ j, p₂ j) = (t.a, t.b)`. -/
  count_eq : ∀ t ∈ ts, t.c = (univ.filter fun j : Fin n => p₁ j = t.a ∧ p₂ j = t.b).card
  /-- Types are sorted in non-increasing ratio order `b_u / a_u ≥ b_v / a_v`. -/
  ratio_sorted : ts.Pairwise fun u v => v.b * u.a ≤ u.b * v.a

/-- Total `p₂` value of jobs with `p₁ j = 0` (always profitably placed on machine 1). -/
def zeroWeightVal {n : ℕ} (p₁ p₂ : Fin n → ℕ) : ℕ :=
  ∑ j : Fin n with p₁ j = 0, p₂ j

/-- Total weight `∑ a_i x_i` of a type-count selection vector `x`. -/
def typeWeight (ts : List JobType) (x : Fin ts.length → ℕ) : ℕ :=
  ∑ i : Fin ts.length, ts[i].a * x i

/-- Total value `∑ b_i x_i` of a type-count selection vector `x`. -/
def typeValue (ts : List JobType) (x : Fin ts.length → ℕ) : ℕ :=
  ∑ i : Fin ts.length, ts[i].b * x i

/-- Feasibility of a bounded type-count selection vector `x ≤ c`. -/
def BoundedCount (ts : List JobType) (x : Fin ts.length → ℕ) : Prop :=
  ∀ i : Fin ts.length, x i ≤ ts[i].c

theorem typeWeight_eq (ts : List JobType) (x : Fin ts.length → ℕ) :
    typeWeight ts x = ∑ i : Fin ts.length, ts[i].a * x i := by rfl

theorem typeValue_eq (ts : List JobType) (x : Fin ts.length → ℕ) :
    typeValue ts x = ∑ i : Fin ts.length, ts[i].b * x i := by rfl

theorem zeroWeightVal_eq {n : ℕ} (p₁ p₂ : Fin n → ℕ) :
    zeroWeightVal p₁ p₂ = ∑ j : Fin n with p₁ j = 0, p₂ j := by rfl

theorem boundedCount_iff (ts : List JobType) (x : Fin ts.length → ℕ) :
    BoundedCount ts x ↔ ∀ i : Fin ts.length, x i ≤ ts[i].c := by rfl

/-- Exact equivalence between `R2 || C_max` makespan feasibility and bounded knapsack on a valid
type list `ts`. -/
theorem r2_exists_schedule_iff_knapsack {n P C : ℕ} {p₁ p₂ : Fin n → ℕ} {ts : List JobType}
    (hts : ValidTypeList p₁ p₂ P ts) :
    (∃ σ : Fin n → Fin 2, makespanR2 p₁ p₂ σ ≤ C) ↔
      ∃ x : Fin ts.length → ℕ, BoundedCount ts x ∧ typeWeight ts x ≤ C ∧
        (∑ j : Fin n, p₂ j) ≤ C + zeroWeightVal p₁ p₂ + typeValue ts x := by
  have hpart_jobs : ∀ S : Finset (Fin n),
      (S.filter fun j => p₁ j ≠ 0) =
        (univ : Finset (Fin ts.length)).biUnion
          (fun i => S.filter fun j => p₁ j = ts[i].a ∧ p₂ j = ts[i].b) := by
    intro S
    ext j
    simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨hjS, hne⟩
      have ha1 : 1 ≤ p₁ j := Nat.pos_of_ne_zero hne
      obtain ⟨t, htmem, hta, htb⟩ := hts.complete_ab (p₁ j) (p₂ j) ha1
        (hts.bound_p₁ j) (hts.bound_p₂ j)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem htmem
      exact ⟨⟨i, hi⟩, hjS, hta.symm, htb.symm⟩
    · rintro ⟨i, hjS, hta, _⟩
      have hpos := (hts.type_bounds ts[i] (List.getElem_mem i.isLt)).1
      exact ⟨hjS, by omega⟩
  have hdisj : ∀ S : Finset (Fin n),
      Set.PairwiseDisjoint (↑(univ : Finset (Fin ts.length)) : Set (Fin ts.length))
        (fun i : Fin ts.length => S.filter fun j => p₁ j = ts[i].a ∧ p₂ j = ts[i].b) := by
    intro S i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro j h₁ h₂
    have ha : ts[i₁].a = ts[i₂].a := (mem_filter.mp h₁).2.1.symm.trans (mem_filter.mp h₂).2.1
    have hb : ts[i₁].b = ts[i₂].b := (mem_filter.mp h₁).2.2.symm.trans (mem_filter.mp h₂).2.2
    have hpair := List.pairwise_iff_getElem.mp hts.nodup_ab
    have hi₁ : i₁.val < (ts.map fun t => (t.a, t.b)).length := by
      rw [List.length_map]; exact i₁.isLt
    have hi₂ : i₂.val < (ts.map fun t => (t.a, t.b)).length := by
      rw [List.length_map]; exact i₂.isLt
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hpair i₁.val i₂.val hi₁ hi₂ hlt
        (by simp only [List.getElem_map, Prod.mk.injEq]; exact ⟨ha, hb⟩)
    · exact hpair i₂.val i₁.val hi₂ hi₁ hlt
        (by simp only [List.getElem_map, Prod.mk.injEq]; exact ⟨ha.symm, hb.symm⟩)
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨h1, h2⟩ := (makespanR2_le_iff p₁ p₂ σ).1 hσ
    let x : Fin ts.length → ℕ := fun i =>
      (univ.filter fun j : Fin n => σ j = 0 ∧ p₁ j = ts[i].a ∧ p₂ j = ts[i].b).card
    refine ⟨x, ?_, ?_, ?_⟩
    · intro i
      rw [hts.count_eq ts[i] (List.getElem_mem i.isLt)]
      exact Finset.card_le_card fun j hj =>
        mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hj).2.2⟩
    · have hw : typeWeight ts x = ∑ j : Fin n with σ j = 0, p₁ j := by
        let S0 := univ.filter fun j : Fin n => σ j = 0
        have hzero : ∑ j ∈ S0 with p₁ j = 0, p₁ j = 0 :=
          Finset.sum_eq_zero fun j hj => (mem_filter.mp hj).2
        have hsplit := (Finset.sum_filter_add_sum_filter_not S0 (fun j => p₁ j = 0) p₁).symm
        rw [hzero, zero_add, hpart_jobs S0, Finset.sum_biUnion (hdisj S0)] at hsplit
        rw [hsplit]
        unfold typeWeight
        refine Finset.sum_congr rfl fun i _ => ?_
        have hfilt : (S0.filter fun j => p₁ j = ts[i].a ∧ p₂ j = ts[i].b) =
            (univ.filter fun j => σ j = 0 ∧ p₁ j = ts[i].a ∧ p₂ j = ts[i].b) := by
          ext j; simp [S0]
        rw [hfilt]
        have hconst : ∑ j ∈ univ.filter (fun j => σ j = 0 ∧ p₁ j = ts[i].a ∧ p₂ j = ts[i].b),
            p₁ j = ∑ _j ∈ univ.filter (fun j => σ j = 0 ∧ p₁ j = ts[i].a ∧ p₂ j = ts[i].b),
            ts[i].a := Finset.sum_congr rfl fun j hj => (mem_filter.mp hj).2.2.1
        rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    · have hv : ∑ j : Fin n with σ j = 0, p₂ j ≤ zeroWeightVal p₁ p₂ + typeValue ts x := by
        let S0 := univ.filter fun j : Fin n => σ j = 0
        have hsplit := (Finset.sum_filter_add_sum_filter_not S0 (fun j => p₁ j = 0) p₂).symm
        have h0_le : ∑ j ∈ S0 with p₁ j = 0, p₂ j ≤ zeroWeightVal p₁ p₂ := by
          unfold zeroWeightVal
          exact Finset.sum_le_sum_of_subset fun j hj =>
            mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hj).2⟩
        have hpos_eq : ∑ j ∈ S0 with p₁ j ≠ 0, p₂ j = typeValue ts x := by
          rw [hpart_jobs S0, Finset.sum_biUnion (hdisj S0)]
          unfold typeValue
          refine Finset.sum_congr rfl fun i _ => ?_
          have hfilt : (S0.filter fun j => p₁ j = ts[i].a ∧ p₂ j = ts[i].b) =
              (univ.filter fun j => σ j = 0 ∧ p₁ j = ts[i].a ∧ p₂ j = ts[i].b) := by
            ext j; simp [S0]
          rw [hfilt]
          have hconst : ∑ j ∈ univ.filter (fun j => σ j = 0 ∧ p₁ j = ts[i].a ∧ p₂ j = ts[i].b),
              p₂ j = ∑ _j ∈ univ.filter (fun j => σ j = 0 ∧ p₁ j = ts[i].a ∧ p₂ j = ts[i].b),
              ts[i].b := Finset.sum_congr rfl fun j hj => (mem_filter.mp hj).2.2.2
          rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
        change ∑ j ∈ S0, p₂ j ≤ _
        rw [hsplit]
        exact Nat.add_le_add h0_le (le_of_eq hpos_eq)
      have htot : ∑ j : Fin n, p₂ j =
          (∑ j : Fin n with σ j = 0, p₂ j) + (∑ j : Fin n with σ j = 1, p₂ j) := by
        rw [← Finset.sum_filter_add_sum_filter_not univ (fun j => σ j = 0) p₂]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j
        simp only [mem_filter, mem_univ, true_and]
        omega
      omega
  · rintro ⟨x, hxB, hxW, hxV⟩
    have hsub_ex : ∀ i : Fin ts.length,
        ∃ T : Finset (Fin n),
          T ⊆ (univ.filter fun j => p₁ j = ts[i].a ∧ p₂ j = ts[i].b) ∧ T.card = x i := by
      intro i
      have hle : x i ≤ (univ.filter fun j => p₁ j = ts[i].a ∧ p₂ j = ts[i].b).card := by
        rw [← hts.count_eq ts[i] (List.getElem_mem i.isLt)]
        exact hxB i
      exact Finset.exists_subset_card_eq hle
    choose T hTsub hTcard using hsub_ex
    let M0 : Finset (Fin n) :=
      (univ.filter fun j => p₁ j = 0) ∪ (univ : Finset (Fin ts.length)).biUnion T
    let σ : Fin n → Fin 2 := fun j => if j ∈ M0 then 0 else 1
    have hTdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin ts.length)) : Set (Fin ts.length)) T :=
      fun i₁ h₁ i₂ h₂ hne => (hdisj univ h₁ h₂ hne).mono (hTsub i₁) (hTsub i₂)
    have h0disj : Disjoint (univ.filter fun j => p₁ j = 0)
        ((univ : Finset (Fin ts.length)).biUnion T) := by
      rw [Finset.disjoint_left]
      intro j hj0 hjU
      obtain ⟨i, _, hjT⟩ := mem_biUnion.mp hjU
      have hpa := (mem_filter.mp (hTsub i hjT)).2.1
      have hpos := (hts.type_bounds ts[i] (List.getElem_mem i.isLt)).1
      have h0 := (mem_filter.mp hj0).2
      omega
    have hfilt0 : (univ.filter fun j : Fin n => σ j = 0) = M0 := by ext j; simp [σ]
    have hfilt1 : (univ.filter fun j : Fin n => σ j = 1) = univ \ M0 := by ext j; simp [σ]
    refine ⟨σ, (makespanR2_le_iff p₁ p₂ σ).2 ⟨?_, ?_⟩⟩
    · rw [hfilt0, Finset.sum_union h0disj]
      have hz : ∑ j : Fin n with p₁ j = 0, p₁ j = 0 :=
        Finset.sum_eq_zero fun j hj => (mem_filter.mp hj).2
      rw [hz, zero_add, Finset.sum_biUnion hTdisj]
      have heq : ∑ i : Fin ts.length, ∑ j ∈ T i, p₁ j = typeWeight ts x := by
        unfold typeWeight
        refine Finset.sum_congr rfl fun i _ => ?_
        have hconst : ∑ j ∈ T i, p₁ j = ∑ _j ∈ T i, ts[i].a :=
          Finset.sum_congr rfl fun j hj => (mem_filter.mp (hTsub i hj)).2.1
        rw [hconst, Finset.sum_const, hTcard i, smul_eq_mul, mul_comm]
      omega
    · rw [hfilt1]
      have hM0_val : ∑ j ∈ M0, p₂ j = zeroWeightVal p₁ p₂ + typeValue ts x := by
        rw [Finset.sum_union h0disj, Finset.sum_biUnion hTdisj]
        unfold zeroWeightVal typeValue
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hconst : ∑ j ∈ T i, p₂ j = ∑ _j ∈ T i, ts[i].b :=
          Finset.sum_congr rfl fun j hj => (mem_filter.mp (hTsub i hj)).2.2
        rw [hconst, Finset.sum_const, hTcard i, smul_eq_mul, mul_comm]
      have htot := Finset.sum_sdiff (subset_univ M0) (f := p₂)
      omega

/-! ## Greedy Fractional-Prefix Solution -/

/-- Auxiliary greedy pass over `ts` maintaining remaining capacity `rem` and a stop flag. -/
def greedyAux : List JobType → ℕ → Bool → List ℕ
  | [], _, _ => []
  | _ :: rest, rem, true => 0 :: greedyAux rest rem true
  | t :: rest, rem, false =>
    if t.a * t.c ≤ rem then
      t.c :: greedyAux rest (rem - t.a * t.c) false
    else
      (rem / t.a) :: greedyAux rest (rem - t.a * (rem / t.a)) true

theorem greedyAux_nil (rem : ℕ) (stopped : Bool) : greedyAux [] rem stopped = [] := by rfl

theorem greedyAux_cons_true (t : JobType) (rest : List JobType) (rem : ℕ) :
    greedyAux (t :: rest) rem true = 0 :: greedyAux rest rem true := by rfl

theorem greedyAux_cons_false (t : JobType) (rest : List JobType) (rem : ℕ) :
    greedyAux (t :: rest) rem false =
      if t.a * t.c ≤ rem then t.c :: greedyAux rest (rem - t.a * t.c) false
      else (rem / t.a) :: greedyAux rest (rem - t.a * (rem / t.a)) true := by rfl

@[simp]
theorem length_greedyAux (ts : List JobType) (rem : ℕ) (stopped : Bool) :
    (greedyAux ts rem stopped).length = ts.length := by
  induction ts generalizing rem stopped with
  | nil => simp [greedyAux]
  | cons t rest ih =>
    cases stopped <;> simp only [greedyAux]
    · split_ifs <;> simp [ih]
    · simp [ih]

/-- Greedy count vector `g : Fin ts.length → ℕ` for capacity `C`. -/
def greedyVec (ts : List JobType) (C : ℕ) : Fin ts.length → ℕ :=
  fun i => (greedyAux ts C false)[i.val]'(by rw [length_greedyAux]; exact i.isLt)

theorem greedyVec_apply (ts : List JobType) (C : ℕ) (i : Fin ts.length) :
    greedyVec ts C i = (greedyAux ts C false)[i.val]'(by rw [length_greedyAux]; exact i.isLt) := by
  rfl

private lemma greedyAux_stopped_zero (ts : List JobType) (rem : ℕ) (i : Fin ts.length) :
    (greedyAux ts rem true)[i.val]'(by rw [length_greedyAux]; exact i.isLt) = 0 := by
  induction ts generalizing rem with
  | nil => exact Fin.elim0 i
  | cons t rest ih =>
    cases i using Fin.cases with
    | zero => simp [greedyAux]
    | succ i' => simpa [greedyAux] using ih rem i'

/-- Structural specification of `greedyAux`: bounded by `c`, weight `≤ rem`, and either all items
are taken or there is a unique break index `k*` with leftover capacity `< ts[k*].a`. -/
private lemma greedyAux_spec (ts : List JobType) (rem : ℕ) (hpos : ∀ t ∈ ts, 1 ≤ t.a) :
    let g : Fin ts.length → ℕ := fun i =>
      (greedyAux ts rem false)[i.val]'(by rw [length_greedyAux]; exact i.isLt)
    BoundedCount ts g ∧ typeWeight ts g ≤ rem ∧
      ((∀ i, g i = ts[i].c) ∨
        ∃ k : Fin ts.length,
          (∀ i : Fin ts.length, i < k → g i = ts[i].c) ∧
          g k < ts[k].c ∧
          (∀ i : Fin ts.length, k < i → g i = 0) ∧
          rem < typeWeight ts g + ts[k].a) := by
  induction ts generalizing rem with
  | nil =>
    refine ⟨fun i => Fin.elim0 i, by simp [typeWeight], Or.inl fun i => Fin.elim0 i⟩
  | cons t rest ih =>
    have htpos : 1 ≤ t.a := hpos t List.mem_cons_self
    have hrpos : ∀ u ∈ rest, 1 ≤ u.a := fun u hu => hpos u (List.mem_cons_of_mem _ hu)
    by_cases hfit : t.a * t.c ≤ rem
    · obtain ⟨hB, hW, hcase⟩ := ih (rem - t.a * t.c) hrpos
      have hg0 : (greedyAux (t :: rest) rem false)[0]'(by simp) = t.c := by
        simp [greedyAux, hfit]
      have hgs : ∀ i : Fin rest.length,
          (greedyAux (t :: rest) rem false)[i.val + 1]'(by simp) =
            (greedyAux rest (rem - t.a * t.c) false)[i.val]'(by
              rw [length_greedyAux]; exact i.isLt) := by
        intro i; simp [greedyAux, hfit]
      have hW_eq : typeWeight (t :: rest) (fun i =>
            (greedyAux (t :: rest) rem false)[i.val]'(by rw [length_greedyAux]; exact i.isLt)) =
          t.a * t.c + typeWeight rest (fun i =>
            (greedyAux rest (rem - t.a * t.c) false)[i.val]'(by
              rw [length_greedyAux]; exact i.isLt)) := by
        unfold typeWeight
        simp only [List.length_cons]
        rw [Fin.sum_univ_succ]
        congr 1
        · simp [hg0]
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp [hgs i]
      refine ⟨?_, by omega, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simp [hg0]
        | succ i' => simpa [hgs i'] using hB i'
      · rcases hcase with hall | ⟨k, hlt, hgk, hgt, hrem⟩
        · refine Or.inl fun i => ?_
          cases i using Fin.cases with
          | zero => simp [hg0]
          | succ i' => simpa [hgs i'] using hall i'
        · refine Or.inr ⟨k.succ, ?_, ?_, ?_, ?_⟩
          · intro i hi
            cases i using Fin.cases with
            | zero => simp [hg0]
            | succ i' =>
              have hi' : i' < k := Fin.succ_lt_succ_iff.mp hi
              simpa [hgs i'] using hlt i' hi'
          · simpa [hgs k] using hgk
          · intro i hi
            cases i using Fin.cases with
            | zero => exact absurd hi (Fin.not_lt_zero _)
            | succ i' =>
              have hi' : k < i' := Fin.succ_lt_succ_iff.mp hi
              simpa [hgs i'] using hgt i' hi'
          · have ha_eq : (t :: rest)[k.succ].a = rest[k].a := rfl
            rw [ha_eq, hW_eq]
            omega
    · let q := rem / t.a
      have hq_lt : q < t.c := by
        by_contra hge
        push Not at hge
        have h1 : t.a * t.c ≤ t.a * q := Nat.mul_le_mul_left t.a hge
        have h2 : t.a * q ≤ rem := Nat.mul_div_le rem t.a
        omega
      have hq_le : t.a * q ≤ rem := Nat.mul_div_le rem t.a
      have hq_rem : rem < t.a * q + t.a := by
        have h : t.a * q + rem % t.a = rem := Nat.div_add_mod rem t.a
        have hm := Nat.mod_lt rem (by omega : 0 < t.a)
        omega
      have hg0 : (greedyAux (t :: rest) rem false)[0]'(by simp) = q := by
        simp [greedyAux, hfit, q]
      have hgs : ∀ i : Fin rest.length,
          (greedyAux (t :: rest) rem false)[i.val + 1]'(by simp) = 0 := by
        intro i
        simp only [greedyAux, hfit, ↓reduceIte, List.getElem_cons_succ]
        exact greedyAux_stopped_zero rest (rem - t.a * (rem / t.a)) i
      have hW_eq : typeWeight (t :: rest) (fun i =>
            (greedyAux (t :: rest) rem false)[i.val]'(by rw [length_greedyAux]; exact i.isLt)) =
          t.a * q := by
        unfold typeWeight
        simp only [List.length_cons]
        rw [Fin.sum_univ_succ]
        simp [hg0, hgs]
      refine ⟨?_, by omega, Or.inr ⟨0, ?_, ?_, ?_, ?_⟩⟩
      · intro i
        cases i using Fin.cases with
        | zero => simp [hg0]; omega
        | succ i' => simp [hgs i']
      · intro i hi; exact absurd hi (Fin.not_lt_zero _)
      · simpa [hg0] using hq_lt
      · intro i hi
        cases i using Fin.cases with
        | zero => exact absurd hi (lt_irrefl _)
        | succ i' => simpa using hgs i'
      · have ha0 : (t :: rest)[(0 : Fin (t :: rest).length)].a = t.a := rfl
        rw [ha0, hW_eq]
        exact hq_rem

/-- Summary specification of `greedyVec ts C`. -/
theorem greedyVec_spec (ts : List JobType) (C : ℕ) (hpos : ∀ t ∈ ts, 1 ≤ t.a) :
    BoundedCount ts (greedyVec ts C) ∧ typeWeight ts (greedyVec ts C) ≤ C ∧
      ((∀ i, greedyVec ts C i = ts[i].c) ∨
        ∃ k : Fin ts.length,
          (∀ i : Fin ts.length, i < k → greedyVec ts C i = ts[i].c) ∧
          greedyVec ts C k < ts[k].c ∧
          (∀ i : Fin ts.length, k < i → greedyVec ts C i = 0) ∧
          C < typeWeight ts (greedyVec ts C) + ts[k].a) :=
  greedyAux_spec ts C hpos

/-! ## 1D Steinitz / Zero-Sum-Free Proximity Bound -/

/-- Auxiliary balanced walk keeping all partial sums in `[-(P - 1), P]`.
Returns a list of `(sum, prefix_len_pos, prefix_len_neg)` states of length
`ps.length + ns.length + 1`. -/
private def balancedWalk (s : ℤ) : List ℕ → List ℕ → List (ℤ × ℕ × ℕ)
  | [], [] => [(s, 0, 0)]
  | p :: ps, [] =>
    (s, 0, 0) :: (balancedWalk (s + p) ps []).map fun st => (st.1, st.2.1 + 1, st.2.2)
  | [], q :: ns =>
    (s, 0, 0) :: (balancedWalk (s - q) [] ns).map fun st => (st.1, st.2.1, st.2.2 + 1)
  | p :: ps, q :: ns =>
    if s ≤ 0 then
      (s, 0, 0) :: (balancedWalk (s + p) ps (q :: ns)).map fun st => (st.1, st.2.1 + 1, st.2.2)
    else
      (s, 0, 0) :: (balancedWalk (s - q) (p :: ps) ns).map fun st => (st.1, st.2.1, st.2.2 + 1)
termination_by ps ns => ps.length + ns.length

private lemma length_balancedWalk (s : ℤ) (ps ns : List ℕ) :
    (balancedWalk s ps ns).length = ps.length + ns.length + 1 := by
  fun_induction balancedWalk s ps ns <;> simp_all <;> omega

private lemma balancedWalk_step_pos (P : ℕ) (s : ℤ) (p : ℕ) (ps ns : List ℕ)
    (hs_lo : -(P - 1 : ℤ) ≤ s) (hs_hi : s ≤ P)
    (xs : List (ℤ × ℕ × ℕ))
    (ih : ∀ idx : Fin xs.length,
      let st := xs[idx]
      st.2.1 + st.2.2 = idx.val ∧ st.2.1 ≤ ps.length ∧ st.2.2 ≤ ns.length ∧
        st.1 = (s + p) + ((ps.take st.2.1).sum : ℤ) - ((ns.take st.2.2).sum : ℤ) ∧
        -(P - 1 : ℤ) ≤ st.1 ∧ st.1 ≤ (P : ℤ) ∧
        (∀ idx' : Fin xs.length, idx ≤ idx' →
          st.2.1 ≤ xs[idx'].2.1 ∧ st.2.2 ≤ xs[idx'].2.2)) :
    ∀ (L : List (ℤ × ℕ × ℕ)),
      L = (s, 0, 0) :: xs.map (fun st => (st.1, st.2.1 + 1, st.2.2)) →
      ∀ idx : Fin L.length,
        let st := L[idx]
        st.2.1 + st.2.2 = idx.val ∧ st.2.1 ≤ (p :: ps).length ∧ st.2.2 ≤ ns.length ∧
          st.1 = s + (((p :: ps).take st.2.1).sum : ℤ) - ((ns.take st.2.2).sum : ℤ) ∧
          -(P - 1 : ℤ) ≤ st.1 ∧ st.1 ≤ (P : ℤ) ∧
          (∀ idx' : Fin L.length, idx ≤ idx' →
            st.2.1 ≤ L[idx'].2.1 ∧ st.2.2 ≤ L[idx'].2.2) := by
  rintro _ rfl idx
  cases idx using Fin.cases with
  | zero =>
    have hget : ((s, 0, 0) :: xs.map fun st => (st.1, st.2.1 + 1, st.2.2))[(0 : Fin _)] =
        (s, 0, 0) := by simp
    dsimp only
    rw [hget]
    exact ⟨rfl, by simp, by simp, by simp, hs_lo, hs_hi,
      fun _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
  | succ j =>
    have hj : j.val < xs.length := by simpa using j.isLt
    let j0 : Fin xs.length := ⟨j.val, hj⟩
    obtain ⟨hsum, hle1, hle2, hval, hlo, hhi, hmono⟩ := ih j0
    have hget : ((s, 0, 0) :: xs.map fun st => (st.1, st.2.1 + 1, st.2.2))[j.succ] =
        (xs[j0].1, xs[j0].2.1 + 1, xs[j0].2.2) := by simp [j0]
    dsimp only
    rw [hget]
    refine ⟨by simp [j0] at hsum ⊢; omega, by simp; omega, hle2, ?_, hlo, hhi, fun idx' hle => ?_⟩
    · simp only [List.take_succ_cons, List.sum_cons, Nat.cast_add]
      linarith
    · cases idx' using Fin.cases with
      | zero => exact absurd hle (not_le_of_gt (Fin.succ_pos j))
      | succ j' =>
        have hj' : j'.val < xs.length := by simpa using j'.isLt
        let j0' : Fin xs.length := ⟨j'.val, hj'⟩
        have hle' : j0 ≤ j0' := Fin.succ_le_succ_iff.mp hle
        obtain ⟨m1, m2⟩ := hmono j0' hle'
        have hget' : ((s, 0, 0) :: xs.map fun st => (st.1, st.2.1 + 1, st.2.2))[j'.succ] =
            (xs[j0'].1, xs[j0'].2.1 + 1, xs[j0'].2.2) := by simp [j0']
        rw [hget']
        exact ⟨Nat.add_le_add_right m1 1, m2⟩

private lemma balancedWalk_step_neg (P : ℕ) (s : ℤ) (ps : List ℕ) (q : ℕ) (ns : List ℕ)
    (hs_lo : -(P - 1 : ℤ) ≤ s) (hs_hi : s ≤ P)
    (xs : List (ℤ × ℕ × ℕ))
    (ih : ∀ idx : Fin xs.length,
      let st := xs[idx]
      st.2.1 + st.2.2 = idx.val ∧ st.2.1 ≤ ps.length ∧ st.2.2 ≤ ns.length ∧
        st.1 = (s - q) + ((ps.take st.2.1).sum : ℤ) - ((ns.take st.2.2).sum : ℤ) ∧
        -(P - 1 : ℤ) ≤ st.1 ∧ st.1 ≤ (P : ℤ) ∧
        (∀ idx' : Fin xs.length, idx ≤ idx' →
          st.2.1 ≤ xs[idx'].2.1 ∧ st.2.2 ≤ xs[idx'].2.2)) :
    ∀ (L : List (ℤ × ℕ × ℕ)),
      L = (s, 0, 0) :: xs.map (fun st => (st.1, st.2.1, st.2.2 + 1)) →
      ∀ idx : Fin L.length,
        let st := L[idx]
        st.2.1 + st.2.2 = idx.val ∧ st.2.1 ≤ ps.length ∧ st.2.2 ≤ (q :: ns).length ∧
          st.1 = s + ((ps.take st.2.1).sum : ℤ) - (((q :: ns).take st.2.2).sum : ℤ) ∧
          -(P - 1 : ℤ) ≤ st.1 ∧ st.1 ≤ (P : ℤ) ∧
          (∀ idx' : Fin L.length, idx ≤ idx' →
            st.2.1 ≤ L[idx'].2.1 ∧ st.2.2 ≤ L[idx'].2.2) := by
  rintro _ rfl idx
  cases idx using Fin.cases with
  | zero =>
    have hget : ((s, 0, 0) :: xs.map fun st => (st.1, st.2.1, st.2.2 + 1))[(0 : Fin _)] =
        (s, 0, 0) := by simp
    dsimp only
    rw [hget]
    exact ⟨rfl, by simp, by simp, by simp, hs_lo, hs_hi,
      fun _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
  | succ j =>
    have hj : j.val < xs.length := by simpa using j.isLt
    let j0 : Fin xs.length := ⟨j.val, hj⟩
    obtain ⟨hsum, hle1, hle2, hval, hlo, hhi, hmono⟩ := ih j0
    have hget : ((s, 0, 0) :: xs.map fun st => (st.1, st.2.1, st.2.2 + 1))[j.succ] =
        (xs[j0].1, xs[j0].2.1, xs[j0].2.2 + 1) := by simp [j0]
    dsimp only
    rw [hget]
    refine ⟨by simp [j0] at hsum ⊢; omega, hle1, by simp; omega, ?_, hlo, hhi, fun idx' hle => ?_⟩
    · simp only [List.take_succ_cons, List.sum_cons, Nat.cast_add]
      linarith
    · cases idx' using Fin.cases with
      | zero => exact absurd hle (not_le_of_gt (Fin.succ_pos j))
      | succ j' =>
        have hj' : j'.val < xs.length := by simpa using j'.isLt
        let j0' : Fin xs.length := ⟨j'.val, hj'⟩
        have hle' : j0 ≤ j0' := Fin.succ_le_succ_iff.mp hle
        obtain ⟨m1, m2⟩ := hmono j0' hle'
        have hget' : ((s, 0, 0) :: xs.map fun st => (st.1, st.2.1, st.2.2 + 1))[j'.succ] =
            (xs[j0'].1, xs[j0'].2.1, xs[j0'].2.2 + 1) := by simp [j0']
        rw [hget']
        exact ⟨m1, Nat.add_le_add_right m2 1⟩

private lemma balancedWalk_props (P : ℕ) (_hP : 1 ≤ P) (s : ℤ) (ps ns : List ℕ)
    (hps : ∀ x ∈ ps, 1 ≤ x ∧ x ≤ P) (hns : ∀ x ∈ ns, 1 ≤ x ∧ x ≤ P)
    (hs_lo : -(P - 1 : ℤ) ≤ s) (hs_hi : s ≤ P)
    (hend_lo : -(P - 1 : ℤ) ≤ s + (ps.sum : ℤ) - (ns.sum : ℤ))
    (hend_hi : s + (ps.sum : ℤ) - (ns.sum : ℤ) ≤ (P - 1 : ℤ)) :
    ∀ idx : Fin (balancedWalk s ps ns).length,
      let st := (balancedWalk s ps ns)[idx]
      st.2.1 + st.2.2 = idx.val ∧ st.2.1 ≤ ps.length ∧ st.2.2 ≤ ns.length ∧
        st.1 = s + ((ps.take st.2.1).sum : ℤ) - ((ns.take st.2.2).sum : ℤ) ∧
        -(P - 1 : ℤ) ≤ st.1 ∧ st.1 ≤ (P : ℤ) ∧
        (∀ idx' : Fin (balancedWalk s ps ns).length, idx ≤ idx' →
          st.2.1 ≤ (balancedWalk s ps ns)[idx'].2.1 ∧
          st.2.2 ≤ (balancedWalk s ps ns)[idx'].2.2) := by
  fun_induction balancedWalk s ps ns with
  | case1 s =>
    intro idx
    have hlen : (balancedWalk s [] []).length = 1 := by simp [balancedWalk]
    have hidx : idx.val = 0 := by have := idx.isLt; omega
    have hget : (balancedWalk s [] [])[idx] = (s, 0, 0) := by
      simp [balancedWalk, hidx]
    rw [hget]
    refine ⟨by simp [hidx], by simp, by simp, by simp, hs_lo, hs_hi, fun idx' _ => ?_⟩
    have hidx' : idx'.val = 0 := by have := idx'.isLt; omega
    have hget' : (balancedWalk s [] [])[idx'] = (s, 0, 0) := by simp [balancedWalk, hidx']
    rw [hget']
    exact ⟨le_rfl, le_rfl⟩
  | case2 s p ps ih =>
    have hp := hps p List.mem_cons_self
    have hps' : ∀ x ∈ ps, 1 ≤ x ∧ x ≤ P := fun x hx => hps x (List.mem_cons_of_mem _ hx)
    have hsum_cons : ((p :: ps).sum : ℤ) = (p : ℤ) + (ps.sum : ℤ) := by simp
    have hns0 : (([].sum : ℕ) : ℤ) = 0 := by simp
    have hps_nonneg : (0 : ℤ) ≤ (ps.sum : ℤ) := Nat.cast_nonneg _
    have hs'_lo : -(P - 1 : ℤ) ≤ s + (p : ℤ) := by omega
    have hs'_hi : s + (p : ℤ) ≤ (P : ℤ) := by omega
    exact balancedWalk_step_pos P s p ps [] hs_lo hs_hi _
      (ih hps' (fun _ h => absurd h (List.not_mem_nil)) hs'_lo hs'_hi (by linarith) (by linarith))
      _ (by simp [balancedWalk])
  | case3 s q ns ih =>
    have hq := hns q List.mem_cons_self
    have hns' : ∀ x ∈ ns, 1 ≤ x ∧ x ≤ P := fun x hx => hns x (List.mem_cons_of_mem _ hx)
    have hsum_cons : ((q :: ns).sum : ℤ) = (q : ℤ) + (ns.sum : ℤ) := by simp
    have hps0 : (([].sum : ℕ) : ℤ) = 0 := by simp
    have hns_nonneg : (0 : ℤ) ≤ (ns.sum : ℤ) := Nat.cast_nonneg _
    have hs'_lo : -(P - 1 : ℤ) ≤ s - (q : ℤ) := by omega
    have hs'_hi : s - (q : ℤ) ≤ (P : ℤ) := by omega
    exact balancedWalk_step_neg P s [] q ns hs_lo hs_hi _
      (ih (fun _ h => absurd h (List.not_mem_nil)) hns' hs'_lo hs'_hi (by linarith) (by linarith))
      _ (by simp [balancedWalk])
  | case4 s p ps q ns hsle ih =>
    have hp := hps p List.mem_cons_self
    have hps' : ∀ x ∈ ps, 1 ≤ x ∧ x ≤ P := fun x hx => hps x (List.mem_cons_of_mem _ hx)
    have hsum_cons : ((p :: ps).sum : ℤ) = (p : ℤ) + (ps.sum : ℤ) := by simp
    have hs'_lo : -(P - 1 : ℤ) ≤ s + (p : ℤ) := by omega
    have hs'_hi : s + (p : ℤ) ≤ (P : ℤ) := by omega
    exact balancedWalk_step_pos P s p ps (q :: ns) hs_lo hs_hi _
      (ih hps' hns hs'_lo hs'_hi (by linarith) (by linarith))
      _ (by simp [balancedWalk, hsle])
  | case5 s p ps q ns hsgt ih =>
    have hq := hns q List.mem_cons_self
    have hns' : ∀ x ∈ ns, 1 ≤ x ∧ x ≤ P := fun x hx => hns x (List.mem_cons_of_mem _ hx)
    have hsum_cons : ((q :: ns).sum : ℤ) = (q : ℤ) + (ns.sum : ℤ) := by simp
    have hs'_lo : -(P - 1 : ℤ) ≤ s - (q : ℤ) := by omega
    have hs'_hi : s - (q : ℤ) ≤ (P : ℤ) := by omega
    exact balancedWalk_step_neg P s (p :: ps) q ns hs_lo hs_hi _
      (ih hps hns' hs'_lo hs'_hi (by linarith) (by linarith))
      _ (by simp [balancedWalk, hsgt])

/-- **1D Steinitz / Zero-Sum-Free Sublist Lemma**: if `ps` and `ns` are lists of integers in
`[1, P]` with `|ps.sum - ns.sum| ≤ P - 1` and `2 P ≤ ps.length + ns.length`, then there exist
nonempty sublists `ps'` of `ps` and `ns'` of `ns` with `ps'.sum = ns'.sum`. -/
theorem exists_equal_sum_sublists {P : ℕ} (hP : 1 ≤ P) (ps ns : List ℕ)
    (hps : ∀ x ∈ ps, 1 ≤ x ∧ x ≤ P) (hns : ∀ x ∈ ns, 1 ≤ x ∧ x ≤ P)
    (hlo : -(P - 1 : ℤ) ≤ (ps.sum : ℤ) - (ns.sum : ℤ))
    (hhi : (ps.sum : ℤ) - (ns.sum : ℤ) ≤ (P - 1 : ℤ))
    (hlen : 2 * P ≤ ps.length + ns.length) :
    ∃ (ps' ns' : List ℕ), List.Sublist ps' ps ∧ List.Sublist ns' ns ∧
      ps' ≠ [] ∧ ns' ≠ [] ∧ ps'.sum = ns'.sum := by
  let w := balancedWalk 0 ps ns
  have hwlen : w.length = ps.length + ns.length + 1 := length_balancedWalk 0 ps ns
  have hprops := balancedWalk_props P hP 0 ps ns hps hns (by omega) (by omega)
    (by simpa using hlo) (by simpa using hhi)
  let I : Finset ℤ := Finset.Icc (-(P - 1 : ℤ)) (P : ℤ)
  have hIcard : Fintype.card I = 2 * P := by
    rw [Fintype.card_coe, Int.card_Icc]
    omega
  let f : Fin w.length → I := fun idx =>
    ⟨w[idx].1, Finset.mem_Icc.mpr ⟨(hprops idx).2.2.2.2.1, (hprops idx).2.2.2.2.2.1⟩⟩
  have hcard_lt : Fintype.card I < Fintype.card (Fin w.length) := by
    rw [hIcard, Fintype.card_fin, hwlen]
    omega
  obtain ⟨i₁, i₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
  have hlt_or : i₁ < i₂ ∨ i₂ < i₁ := lt_or_gt_of_ne hne
  suffices h : ∀ a b : Fin w.length, a < b → w[a].1 = w[b].1 →
      ∃ (ps' ns' : List ℕ), List.Sublist ps' ps ∧ List.Sublist ns' ns ∧
        ps' ≠ [] ∧ ns' ≠ [] ∧ ps'.sum = ns'.sum by
    rcases hlt_or with hlt | hgt
    · exact h i₁ i₂ hlt (congrArg Subtype.val hfeq)
    · exact h i₂ i₁ hgt (congrArg Subtype.val hfeq).symm
  intro a b hab heq
  obtain ⟨hsa, hla1, hla2, hvala, _, _, hmonoa⟩ := hprops a
  obtain ⟨hsb, hlb1, hlb2, hvalb, _, _, _⟩ := hprops b
  obtain ⟨hm1, hm2⟩ := hmonoa b (le_of_lt hab)
  let ps' := (ps.take w[b].2.1).drop w[a].2.1
  let ns' := (ns.take w[b].2.2).drop w[a].2.2
  have hps'_sub : List.Sublist ps' ps := (List.drop_sublist _ _).trans (List.take_sublist _ _)
  have hns'_sub : List.Sublist ns' ns := (List.drop_sublist _ _).trans (List.take_sublist _ _)
  have htake_p : ps.take w[b].2.1 = ps.take w[a].2.1 ++ ps' := by
    have h := (List.take_append_drop w[a].2.1 (ps.take w[b].2.1)).symm
    rw [List.take_take, Nat.min_eq_left hm1] at h
    exact h
  have htake_n : ns.take w[b].2.2 = ns.take w[a].2.2 ++ ns' := by
    have h := (List.take_append_drop w[a].2.2 (ns.take w[b].2.2)).symm
    rw [List.take_take, Nat.min_eq_left hm2] at h
    exact h
  have hsum_p : (ps.take w[b].2.1).sum = (ps.take w[a].2.1).sum + ps'.sum := by
    rw [htake_p, List.sum_append]
  have hsum_n : (ns.take w[b].2.2).sum = (ns.take w[a].2.2).sum + ns'.sum := by
    rw [htake_n, List.sum_append]
  have hsum_eq : ps'.sum = ns'.sum := by
    have h1 : (ps'.sum : ℤ) = (ns'.sum : ℤ) := by
      have hp_cast : ((ps.take w[b].2.1).sum : ℤ) =
          ((ps.take w[a].2.1).sum : ℤ) + (ps'.sum : ℤ) := by exact_mod_cast hsum_p
      have hn_cast : ((ns.take w[b].2.2).sum : ℤ) =
          ((ns.take w[a].2.2).sum : ℤ) + (ns'.sum : ℤ) := by exact_mod_cast hsum_n
      linarith
    exact Nat.cast_injective h1
  have hlen_p : ps'.length = w[b].2.1 - w[a].2.1 := by
    simp only [ps', List.length_drop, List.length_take]
    have hlb1' : w[b].2.1 ≤ ps.length := hlb1
    omega
  have hlen_n : ns'.length = w[b].2.2 - w[a].2.2 := by
    simp only [ns', List.length_drop, List.length_take]
    have hlb2' : w[b].2.2 ≤ ns.length := hlb2
    omega
  have htot_pos : 0 < ps'.length + ns'.length := by
    have : a.val < b.val := hab
    have hsa' : w[a].2.1 + w[a].2.2 = a.val := hsa
    have hsb' : w[b].2.1 + w[b].2.2 = b.val := hsb
    have hm1' : w[a].2.1 ≤ w[b].2.1 := hm1
    have hm2' : w[a].2.2 ≤ w[b].2.2 := hm2
    omega
  have hps'_pos : ∀ x ∈ ps', 1 ≤ x := fun x hx => (hps x (hps'_sub.subset hx)).1
  have hns'_pos : ∀ x ∈ ns', 1 ≤ x := fun x hx => (hns x (hns'_sub.subset hx)).1
  have hne_p : ps' ≠ [] := by
    intro hp0
    have h0 : ps'.sum = 0 := by simp [hp0]
    have hn0 : ns'.sum = 0 := by omega
    have hlen0 : ps'.length = 0 := by simp [hp0]
    have hne_n : ns' ≠ [] := fun h => by simp [h] at htot_pos; omega
    obtain ⟨y, ys, hns_eq⟩ := List.exists_cons_of_ne_nil hne_n
    have hy := hns'_pos y (hns_eq ▸ List.mem_cons_self)
    rw [hns_eq] at hn0
    simp at hn0
    omega
  have hne_n : ns' ≠ [] := by
    intro hn0
    have h0 : ns'.sum = 0 := by simp [hn0]
    have hp0 : ps'.sum = 0 := by omega
    obtain ⟨y, ys, hps_eq⟩ := List.exists_cons_of_ne_nil hne_p
    have hy := hps'_pos y (hps_eq ▸ List.mem_cons_self)
    rw [hps_eq] at hp0
    simp at hp0
    omega
  exact ⟨ps', ns', hps'_sub, hns'_sub, hne_p, hne_n, hsum_eq⟩

private lemma sublist_replicate_to_vec {m : ℕ} (a u : Fin m → ℕ)
    {L : List ℕ}
    (hsub : List.Sublist L ((List.finRange m).flatMap fun i => List.replicate (u i) (a i))) :
    ∃ u' : Fin m → ℕ, (∀ i, u' i ≤ u i) ∧
      (∑ i : Fin m, u' i) = L.length ∧ (∑ i : Fin m, a i * u' i) = L.sum := by
  suffices ∀ (is : List (Fin m)), is.Nodup →
      ∀ (L : List ℕ), List.Sublist L (is.flatMap fun i => List.replicate (u i) (a i)) →
        ∃ u' : Fin m → ℕ, (∀ i, u' i ≤ u i) ∧ (∀ i, i ∉ is → u' i = 0) ∧
          (∑ i ∈ is.toFinset, u' i) = L.length ∧
          (∑ i ∈ is.toFinset, a i * u' i) = L.sum by
    obtain ⟨u', hle, _, hlen, hsum⟩ :=
      this (List.finRange m) (List.nodup_finRange m) L hsub
    have hto : (List.finRange m).toFinset = univ := by ext i; simp
    rw [hto] at hlen hsum
    exact ⟨u', hle, hlen, hsum⟩
  intro is hnd
  induction is with
  | nil =>
    intro L hsub
    simp only [List.flatMap_nil, List.sublist_nil] at hsub
    subst hsub
    exact ⟨fun _ => 0, fun _ => Nat.zero_le _, fun _ _ => rfl, by simp, by simp⟩
  | cons i₀ rest ih =>
    rw [List.nodup_cons] at hnd
    intro L hsub
    rw [List.flatMap_cons] at hsub
    obtain ⟨L₁, L₂, rfl, h1, h2⟩ := List.sublist_append_iff.mp hsub
    obtain ⟨u', hle, hzero, hlen, hsum⟩ := ih hnd.2 L₂ h2
    have h1_len : L₁.length ≤ u i₀ := by simpa using h1.length_le
    have h1_eq : L₁ = List.replicate L₁.length (a i₀) :=
      List.eq_replicate_iff.mpr ⟨rfl, fun x hx => List.eq_of_mem_replicate (h1.subset hx)⟩
    have h1_sum : L₁.sum = a i₀ * L₁.length := by
      conv_lhs => rw [h1_eq]
      rw [List.sum_replicate, smul_eq_mul, mul_comm]
    let v : Fin m → ℕ := fun i => if i = i₀ then L₁.length else u' i
    have hnotmem : i₀ ∉ rest.toFinset := by simpa using hnd.1
    refine ⟨v, fun i => ?_, fun i hi => ?_, ?_, ?_⟩
    · dsimp only [v]; split_ifs with h
      · subst h; exact h1_len
      · exact hle i
    · dsimp only [v]
      have hne : i ≠ i₀ := fun h => hi (h ▸ List.mem_cons_self)
      simp only [hne, ↓reduceIte]
      exact hzero i fun h => hi (List.mem_cons_of_mem _ h)
    · rw [List.toFinset_cons, Finset.sum_insert hnotmem]
      have hrest : ∑ i ∈ rest.toFinset, v i = ∑ i ∈ rest.toFinset, u' i :=
        Finset.sum_congr rfl fun i hi => by
          have hne : i ≠ i₀ := fun h => hnotmem (h ▸ hi)
          simp [v, hne]
      rw [hrest, hlen]
      simp [v, List.length_append]
    · rw [List.toFinset_cons, Finset.sum_insert hnotmem]
      have hrest : ∑ i ∈ rest.toFinset, a i * v i = ∑ i ∈ rest.toFinset, a i * u' i :=
        Finset.sum_congr rfl fun i hi => by
          have hne : i ≠ i₀ := fun h => hnotmem (h ▸ hi)
          simp [v, hne]
      rw [hrest, hsum, List.sum_append, h1_sum]
      simp [v]

private lemma flatMap_replicate_props {m : ℕ} (a u : Fin m → ℕ) :
    let L := (List.finRange m).flatMap fun i => List.replicate (u i) (a i)
    L.length = ∑ i : Fin m, u i ∧ L.sum = ∑ i : Fin m, a i * u i ∧
      ∀ x ∈ L, ∃ i : Fin m, x = a i := by
  have haux : ∀ is : List (Fin m),
      (is.flatMap fun i => List.replicate (u i) (a i)).length = (is.map u).sum ∧
      (is.flatMap fun i => List.replicate (u i) (a i)).sum = (is.map fun i => a i * u i).sum ∧
      ∀ x ∈ (is.flatMap fun i => List.replicate (u i) (a i)), ∃ i ∈ is, x = a i := by
    intro is
    induction is with
    | nil => simp
    | cons i₀ rest ih =>
      refine ⟨?_, ?_, ?_⟩
      · simp [List.flatMap_cons, ih.1]
      · simp [List.flatMap_cons, ih.2.1, mul_comm]
      · intro x hx
        rw [List.flatMap_cons, List.mem_append] at hx
        rcases hx with h1 | h2
        · exact ⟨i₀, List.mem_cons_self, List.eq_of_mem_replicate h1⟩
        · obtain ⟨i, hi, rfl⟩ := ih.2.2 x h2
          exact ⟨i, List.mem_cons_of_mem _ hi, rfl⟩
  obtain ⟨hl, hs, hm⟩ := haux (List.finRange m)
  have hsum_fin : ∀ f : Fin m → ℕ, ((List.finRange m).map f).sum = ∑ i : Fin m, f i := fun f => by
    rw [Fin.sum_univ_def]
  refine ⟨hl.trans (hsum_fin u), hs.trans (hsum_fin fun i => a i * u i), fun x hx => ?_⟩
  obtain ⟨i, _, rfl⟩ := hm x hx
  exact ⟨i, rfl⟩

/-- `ℓ₁` distance between two count vectors `x` and `g`. -/
def l1Dist {K : ℕ} (x g : Fin K → ℕ) : ℕ :=
  ∑ i : Fin K, ((x i - g i) + (g i - x i))

theorem l1Dist_eq {K : ℕ} (x g : Fin K → ℕ) :
    l1Dist x g = ∑ i : Fin K, ((x i - g i) + (g i - x i)) := by rfl

private lemma knapsack_proximity_weight_diff_lo {P C : ℕ} (hP : 1 ≤ P) (ts : List JobType)
    (hbounds : ∀ t ∈ ts, 1 ≤ t.a ∧ t.a ≤ P)
    (g x : Fin ts.length → ℕ)
    (hgB : BoundedCount ts g) (hgW : typeWeight ts g ≤ C)
    (hxB : BoundedCount ts x)
    (hxMin : ∀ y : Fin ts.length → ℕ, BoundedCount ts y → typeWeight ts y ≤ C →
      typeValue ts x ≤ typeValue ts y → l1Dist x g ≤ l1Dist y g) :
    -(P - 1 : ℤ) ≤ (typeWeight ts x : ℤ) - (typeWeight ts g : ℤ) := by
  by_cases hrem_ex : ∃ i : Fin ts.length, x i < g i
  · obtain ⟨i₀, hi₀⟩ := hrem_ex
    by_contra hlt
    push Not at hlt
    have hw_le : typeWeight ts x + P ≤ C := by omega
    let y : Fin ts.length → ℕ := fun i => if i = i₀ then x i + 1 else x i
    have hyB : BoundedCount ts y := fun i => by
      dsimp only [y]; split_ifs with h
      · subst h; have := hgB i; omega
      · exact hxB i
    have hyW : typeWeight ts y ≤ C := by
      have ha_le : ts[i₀].a ≤ P := (hbounds ts[i₀] (List.getElem_mem i₀.isLt)).2
      have hyeq : typeWeight ts y = typeWeight ts x + ts[i₀].a := by
        unfold typeWeight
        rw [← Finset.add_sum_erase _ _ (mem_univ i₀),
          ← Finset.add_sum_erase _ (fun i => ts[i].a * x i) (mem_univ i₀)]
        have her : ∑ i ∈ univ.erase i₀, ts[i].a * y i =
            ∑ i ∈ univ.erase i₀, ts[i].a * x i :=
          Finset.sum_congr rfl fun i hi => by simp [y, (mem_erase.mp hi).1]
        rw [her]
        simp only [y, ↓reduceIte]
        ring
      omega
    have hyV : typeValue ts x ≤ typeValue ts y := by
      unfold typeValue
      refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
      dsimp only [y]; split_ifs <;> omega
    have hdist_lt : l1Dist y g < l1Dist x g := by
      unfold l1Dist
      rw [← Finset.add_sum_erase _ _ (mem_univ i₀),
        ← Finset.add_sum_erase _ (fun i => (x i - g i) + (g i - x i)) (mem_univ i₀)]
      have her : ∑ i ∈ univ.erase i₀, ((y i - g i) + (g i - y i)) =
          ∑ i ∈ univ.erase i₀, ((x i - g i) + (g i - x i)) :=
        Finset.sum_congr rfl fun i hi => by simp [y, (mem_erase.mp hi).1]
      rw [her]
      simp only [y, ↓reduceIte]
      omega
    have hmin := hxMin y hyB hyW hyV
    omega
  · push Not at hrem_ex
    have hwx_ge : typeWeight ts g ≤ typeWeight ts x :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hrem_ex i)
    omega

private lemma knapsack_proximity_val_le {P : ℕ} (ts : List JobType)
    (hbounds : ∀ t ∈ ts, 1 ≤ t.a ∧ t.a ≤ P)
    (hsorted : ts.Pairwise fun u v => v.b * u.a ≤ u.b * v.a)
    (g x u' v' : Fin ts.length → ℕ) (kstar : Fin ts.length)
    (hlt_k : ∀ i : Fin ts.length, i < kstar → g i = ts[i].c)
    (hgt_k : ∀ i : Fin ts.length, kstar < i → g i = 0)
    (hxB : BoundedCount ts x)
    (hu'_le : ∀ i : Fin ts.length, u' i ≤ x i - g i)
    (hv'_le : ∀ i : Fin ts.length, v' i ≤ g i - x i)
    (hwt_eq : typeWeight ts u' = typeWeight ts v') :
    typeValue ts u' ≤ typeValue ts v' := by
  have hpair := List.pairwise_iff_getElem.mp hsorted
  have hu'_ratio : ts[kstar].a * typeValue ts u' ≤ ts[kstar].b * typeWeight ts u' := by
    unfold typeValue typeWeight
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hu0 : u' i = 0
    · simp [hu0]
    · have hge_k : kstar ≤ i := by
        by_contra hlt
        have hlt' : i < kstar := lt_of_not_ge hlt
        have hgi : g i = ts[i].c := hlt_k i hlt'
        have hxi : x i ≤ ts[i].c := hxB i
        have hui : u' i ≤ x i - g i := hu'_le i
        omega
      have hrat : ts[i].b * ts[kstar].a ≤ ts[kstar].b * ts[i].a := by
        rcases eq_or_lt_of_le hge_k with rfl | hlt'
        · exact le_rfl
        · exact hpair kstar.val i.val kstar.isLt i.isLt hlt'
      have h1 : ts[kstar].a * (ts[i].b * u' i) = (ts[i].b * ts[kstar].a) * u' i := by ring
      have h2 : (ts[kstar].b * ts[i].a) * u' i = ts[kstar].b * (ts[i].a * u' i) := by ring
      rw [h1, ← h2]
      exact Nat.mul_le_mul_right _ hrat
  have hv'_ratio : ts[kstar].b * typeWeight ts v' ≤ ts[kstar].a * typeValue ts v' := by
    unfold typeValue typeWeight
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hv0 : v' i = 0
    · simp [hv0]
    · have hle_k : i ≤ kstar := by
        by_contra hgt
        have hgt' : kstar < i := lt_of_not_ge hgt
        have hgi : g i = 0 := hgt_k i hgt'
        have hvi : v' i ≤ g i - x i := hv'_le i
        omega
      have hrat : ts[kstar].b * ts[i].a ≤ ts[i].b * ts[kstar].a := by
        rcases eq_or_lt_of_le hle_k with rfl | hlt'
        · exact le_rfl
        · exact hpair i.val kstar.val i.isLt kstar.isLt hlt'
      have h1 : ts[kstar].b * (ts[i].a * v' i) = (ts[kstar].b * ts[i].a) * v' i := by ring
      have h2 : (ts[i].b * ts[kstar].a) * v' i = ts[kstar].a * (ts[i].b * v' i) := by ring
      rw [h1, ← h2]
      exact Nat.mul_le_mul_right _ hrat
  have ha_pos : 0 < ts[kstar].a := (hbounds ts[kstar] (List.getElem_mem kstar.isLt)).1
  have hmul : ts[kstar].a * typeValue ts u' ≤ ts[kstar].a * typeValue ts v' := by
    rw [hwt_eq] at hu'_ratio
    exact hu'_ratio.trans hv'_ratio
  exact Nat.le_of_mul_le_mul_left hmul ha_pos

private lemma knapsack_proximity_dist_le {P C : ℕ} (hP : 1 ≤ P) (ts : List JobType)
    (hbounds : ∀ t ∈ ts, 1 ≤ t.a ∧ t.a ≤ P)
    (hsorted : ts.Pairwise fun u v => v.b * u.a ≤ u.b * v.a)
    (g x : Fin ts.length → ℕ) (kstar : Fin ts.length)
    (hgB : BoundedCount ts g) (hgW : typeWeight ts g ≤ C)
    (hlt_k : ∀ i : Fin ts.length, i < kstar → g i = ts[i].c)
    (hgt_k : ∀ i : Fin ts.length, kstar < i → g i = 0)
    (hC_slack : C < typeWeight ts g + ts[kstar].a)
    (hxB : BoundedCount ts x) (hxW : typeWeight ts x ≤ C)
    (hxMin : ∀ y : Fin ts.length → ℕ, BoundedCount ts y → typeWeight ts y ≤ C →
      typeValue ts x ≤ typeValue ts y → l1Dist x g ≤ l1Dist y g) :
    l1Dist x g ≤ 2 * P - 1 := by
  have ha_kstar : ts[kstar].a ≤ P := (hbounds ts[kstar] (List.getElem_mem kstar.isLt)).2
  have hdiff_hi : (typeWeight ts x : ℤ) - (typeWeight ts g : ℤ) ≤ (P - 1 : ℤ) := by omega
  have hdiff_lo : -(P - 1 : ℤ) ≤ (typeWeight ts x : ℤ) - (typeWeight ts g : ℤ) :=
    knapsack_proximity_weight_diff_lo hP ts hbounds g x hgB hgW hxB hxMin
  let u : Fin ts.length → ℕ := fun i => x i - g i
  let v : Fin ts.length → ℕ := fun i => g i - x i
  have hdist_eq : l1Dist x g = (∑ i, u i) + (∑ i, v i) := Finset.sum_add_distrib
  have hwg_diff : (typeWeight ts u : ℤ) - (typeWeight ts v : ℤ) =
      (typeWeight ts x : ℤ) - (typeWeight ts g : ℤ) := by
    unfold typeWeight
    have hterm : ∀ i : Fin ts.length,
        ((ts[i].a * u i : ℕ) : ℤ) - ((ts[i].a * v i : ℕ) : ℤ) =
          ((ts[i].a * x i : ℕ) : ℤ) - ((ts[i].a * g i : ℕ) : ℤ) := fun i => by
      dsimp only [u, v]
      push_cast
      by_cases h : x i ≤ g i
      · have h1 : x i - g i = 0 := Nat.sub_eq_zero_of_le h
        rw [h1, Nat.cast_zero, Nat.cast_sub h]
        ring
      · have h' : g i ≤ x i := le_of_not_ge h
        have h2 : g i - x i = 0 := Nat.sub_eq_zero_of_le h'
        rw [h2, Nat.cast_zero, Nat.cast_sub h']
        ring
    have hsub1 : ((∑ i : Fin ts.length, ts[i].a * u i : ℕ) : ℤ) -
        ((∑ i : Fin ts.length, ts[i].a * v i : ℕ) : ℤ) =
        ∑ i : Fin ts.length, (((ts[i].a * u i : ℕ) : ℤ) - ((ts[i].a * v i : ℕ) : ℤ)) := by
      simp [Finset.sum_sub_distrib]
    have hsub2 : ((∑ i : Fin ts.length, ts[i].a * x i : ℕ) : ℤ) -
        ((∑ i : Fin ts.length, ts[i].a * g i : ℕ) : ℤ) =
        ∑ i : Fin ts.length, (((ts[i].a * x i : ℕ) : ℤ) - ((ts[i].a * g i : ℕ) : ℤ)) := by
      simp [Finset.sum_sub_distrib]
    rw [hsub1, hsub2]
    exact Finset.sum_congr rfl fun i _ => hterm i
  by_contra hbig
  push Not at hbig
  have h2P_le : 2 * P ≤ (∑ i, u i) + (∑ i, v i) := by omega
  let aFun : Fin ts.length → ℕ := fun i => ts[i].a
  set ps := (List.finRange ts.length).flatMap fun i => List.replicate (u i) (aFun i)
  set ns := (List.finRange ts.length).flatMap fun i => List.replicate (v i) (aFun i)
  obtain ⟨hps_len, hps_sum, hps_mem⟩ := flatMap_replicate_props aFun u
  obtain ⟨hns_len, hns_sum, hns_mem⟩ := flatMap_replicate_props aFun v
  change ps.length = ∑ i, u i at hps_len
  change ps.sum = ∑ i, aFun i * u i at hps_sum
  change ns.length = ∑ i, v i at hns_len
  change ns.sum = ∑ i, aFun i * v i at hns_sum
  obtain ⟨ps', ns', hps'_sub, hns'_sub, hps'_ne, hns'_ne, hsum_eq⟩ :=
    exists_equal_sum_sublists hP ps ns
      (fun w hw => by
        obtain ⟨i, rfl⟩ := hps_mem w hw
        exact hbounds ts[i] (List.getElem_mem i.isLt))
      (fun w hw => by
        obtain ⟨i, rfl⟩ := hns_mem w hw
        exact hbounds ts[i] (List.getElem_mem i.isLt))
      (by
        rw [hps_sum, hns_sum]
        change -(P - 1 : ℤ) ≤ (typeWeight ts u : ℤ) - (typeWeight ts v : ℤ)
        linarith)
      (by
        rw [hps_sum, hns_sum]
        change (typeWeight ts u : ℤ) - (typeWeight ts v : ℤ) ≤ (P - 1 : ℤ)
        linarith)
      (by omega)
  obtain ⟨u', hu'_le, hu'_len, hu'_sum⟩ := sublist_replicate_to_vec aFun u hps'_sub
  obtain ⟨v', hv'_le, hv'_len, hv'_sum⟩ := sublist_replicate_to_vec aFun v hns'_sub
  have hu'_pos : 0 < ∑ i, u' i := by
    rw [hu'_len]; exact List.length_pos_iff_ne_nil.mpr hps'_ne
  have hv'_pos : 0 < ∑ i, v' i := by
    rw [hv'_len]; exact List.length_pos_iff_ne_nil.mpr hns'_ne
  have hwt_eq : typeWeight ts u' = typeWeight ts v' := by
    unfold typeWeight; dsimp only [aFun] at hu'_sum hv'_sum; omega
  let x' : Fin ts.length → ℕ := fun i => x i - u' i + v' i
  have hx'_B : BoundedCount ts x' := by
    intro i
    have hu1 := hu'_le i
    have hv1 := hv'_le i
    have hxb := hxB i
    have hgb := hgB i
    dsimp only [x', u, v] at *
    omega
  have hx'_W : typeWeight ts x' = typeWeight ts x := by
    unfold typeWeight
    have hcast :
        ((∑ i : Fin ts.length, ts[i].a * x' i : ℕ) : ℤ) =
          ((∑ i : Fin ts.length, ts[i].a * x i : ℕ) : ℤ) -
          ((∑ i : Fin ts.length, ts[i].a * u' i : ℕ) : ℤ) +
          ((∑ i : Fin ts.length, ts[i].a * v' i : ℕ) : ℤ) := by
      simp only [Nat.cast_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hu1 : u' i ≤ x i := (hu'_le i).trans (Nat.sub_le _ _)
      dsimp only [x']
      push_cast [Nat.cast_sub hu1]
      ring
    have hw_cast : ((∑ i : Fin ts.length, ts[i].a * u' i : ℕ) : ℤ) =
        ((∑ i : Fin ts.length, ts[i].a * v' i : ℕ) : ℤ) := by exact_mod_cast hwt_eq
    have hEqZ : ((∑ i : Fin ts.length, ts[i].a * x' i : ℕ) : ℤ) =
        ((∑ i : Fin ts.length, ts[i].a * x i : ℕ) : ℤ) := by linarith
    exact_mod_cast hEqZ
  have hval_le : typeValue ts u' ≤ typeValue ts v' :=
    knapsack_proximity_val_le ts hbounds hsorted g x u' v' kstar hlt_k hgt_k hxB
      hu'_le hv'_le hwt_eq
  have hx'_V : typeValue ts x ≤ typeValue ts x' := by
    unfold typeValue
    have hcast :
        ((∑ i : Fin ts.length, ts[i].b * x' i : ℕ) : ℤ) =
          ((∑ i : Fin ts.length, ts[i].b * x i : ℕ) : ℤ) -
          ((∑ i : Fin ts.length, ts[i].b * u' i : ℕ) : ℤ) +
          ((∑ i : Fin ts.length, ts[i].b * v' i : ℕ) : ℤ) := by
      simp only [Nat.cast_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hu1 : u' i ≤ x i := (hu'_le i).trans (Nat.sub_le _ _)
      dsimp only [x']
      push_cast [Nat.cast_sub hu1]
      ring
    have hval_cast : ((∑ i : Fin ts.length, ts[i].b * u' i : ℕ) : ℤ) ≤
        ((∑ i : Fin ts.length, ts[i].b * v' i : ℕ) : ℤ) := by exact_mod_cast hval_le
    have hLeZ : ((∑ i : Fin ts.length, ts[i].b * x i : ℕ) : ℤ) ≤
        ((∑ i : Fin ts.length, ts[i].b * x' i : ℕ) : ℤ) := by linarith
    exact_mod_cast hLeZ
  have hdist_lt : l1Dist x' g < l1Dist x g := by
    have hsum_eq' : l1Dist x' g + (∑ i, u' i) + (∑ i, v' i) = l1Dist x g := by
      unfold l1Dist
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hu1 := hu'_le i
      have hv1 := hv'_le i
      dsimp only [x', u, v] at *
      omega
    omega
  have hmin := hxMin x' hx'_B (hx'_W ▸ hxW) hx'_V
  omega

/-- **Exact Bounded-Knapsack Proximity Theorem**: given a ratio-sorted list `ts` of job types
with weights in `[1, P]` (`1 ≤ P`) and capacity `C`, there exists an optimal feasible count
vector `x*` (`BoundedCount ts x*`, `typeWeight ts x* ≤ C`, maximizing `typeValue ts`) whose `ℓ₁`
distance to the greedy solution `g = greedyVec ts C` satisfies `l1Dist x* g ≤ 2 * P - 1`. -/
theorem knapsack_proximity {P C : ℕ} (hP : 1 ≤ P) (ts : List JobType)
    (hbounds : ∀ t ∈ ts, 1 ≤ t.a ∧ t.a ≤ P)
    (hsorted : ts.Pairwise fun u v => v.b * u.a ≤ u.b * v.a) :
    let g := greedyVec ts C
    ∃ x : Fin ts.length → ℕ, BoundedCount ts x ∧ typeWeight ts x ≤ C ∧
      (∀ y : Fin ts.length → ℕ, BoundedCount ts y → typeWeight ts y ≤ C →
        typeValue ts y ≤ typeValue ts x) ∧
      l1Dist x g ≤ 2 * P - 1 := by
  dsimp only
  set g := greedyVec ts C
  obtain ⟨hgB, hgW, hgCase⟩ := greedyVec_spec ts C (fun t ht => (hbounds t ht).1)
  change BoundedCount ts g at hgB
  change typeWeight ts g ≤ C at hgW
  rcases hgCase with hall | ⟨kstar, hlt_k, _, hgt_k, hC_slack⟩
  · refine ⟨g, hgB, hgW, fun y hyB _ => ?_, ?_⟩
    · unfold typeValue
      refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
      have hi : g i = ts[i].c := hall i
      rw [hi]
      exact hyB i
    · have : l1Dist g g = 0 := by simp [l1Dist]
      omega
  · change ∀ i : Fin ts.length, i < kstar → g i = ts[i].c at hlt_k
    change ∀ i : Fin ts.length, kstar < i → g i = 0 at hgt_k
    change C < typeWeight ts g + ts[kstar].a at hC_slack
    let Box := ∀ i : Fin ts.length, Fin (ts[i].c + 1)
    let toVec (z : Box) : Fin ts.length → ℕ := fun i => (z i).val
    let feas : Finset Box := univ.filter fun z => typeWeight ts (toVec z) ≤ C
    let gBox : Box := fun i => ⟨g i, Nat.lt_succ_of_le (hgB i)⟩
    have hgBox_mem : gBox ∈ feas := mem_filter.mpr ⟨mem_univ gBox, hgW⟩
    have hfeas_ne : feas.Nonempty := ⟨gBox, hgBox_mem⟩
    let maxVal : ℕ := feas.sup' hfeas_ne fun z => typeValue ts (toVec z)
    let optSet : Finset Box := feas.filter fun z => typeValue ts (toVec z) = maxVal
    have hopt_ne : optSet.Nonempty := by
      obtain ⟨z₀, hz₀, hval⟩ := exists_mem_eq_sup' hfeas_ne (fun z => typeValue ts (toVec z))
      exact ⟨z₀, mem_filter.mpr ⟨hz₀, hval.symm⟩⟩
    obtain ⟨zStar, hzStar_mem, hzStar_min⟩ :=
      Finset.exists_min_image optSet (fun z => l1Dist (toVec z) g) hopt_ne
    let x := toVec zStar
    have hxB : BoundedCount ts x := fun i => Nat.le_of_lt_succ (zStar i).isLt
    have hxW : typeWeight ts x ≤ C := (mem_filter.mp (mem_filter.mp hzStar_mem).1).2
    have hxV_eq : typeValue ts x = maxVal := (mem_filter.mp hzStar_mem).2
    have hxOpt : ∀ y : Fin ts.length → ℕ, BoundedCount ts y → typeWeight ts y ≤ C →
        typeValue ts y ≤ typeValue ts x := by
      intro y hyB hyW
      let yBox : Box := fun i => ⟨y i, Nat.lt_succ_of_le (hyB i)⟩
      have hyMem : yBox ∈ feas := mem_filter.mpr ⟨mem_univ yBox, hyW⟩
      rw [hxV_eq]
      exact le_sup' (fun z => typeValue ts (toVec z)) hyMem
    have hxMin : ∀ y : Fin ts.length → ℕ, BoundedCount ts y → typeWeight ts y ≤ C →
        typeValue ts x ≤ typeValue ts y → l1Dist x g ≤ l1Dist y g := by
      intro y hyB hyW hyV
      let yBox : Box := fun i => ⟨y i, Nat.lt_succ_of_le (hyB i)⟩
      have hyFeas : yBox ∈ feas := mem_filter.mpr ⟨mem_univ yBox, hyW⟩
      have hyEq : typeValue ts y = maxVal :=
        le_antisymm (hxV_eq ▸ hxOpt y hyB hyW) (hxV_eq ▸ hyV)
      have hyOptMem : yBox ∈ optSet := mem_filter.mpr ⟨hyFeas, hyEq⟩
      exact hzStar_min yBox hyOptMem
    exact ⟨x, hxB, hxW, hxOpt,
      knapsack_proximity_dist_le hP ts hbounds hsorted g x kstar hgB hgW hlt_k hgt_k hC_slack
        hxB hxW hxMin⟩

end Papers.arxiv_2602_06514
