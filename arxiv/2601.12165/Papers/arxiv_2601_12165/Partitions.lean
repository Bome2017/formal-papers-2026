module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Schraven, Simone Warzel,
   "Fractional Quantum Hall States: Infinite Matrix Product Representation and its
   Implications", arXiv:2601.12165 (v3), https://arxiv.org/abs/2601.12165. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Partition.LogAsymptotic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Logic.Relation
public import TauCeti.Algebra.Order.BigOperators.Dominance
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn

/-!
# Ordered Integer Partitions, Dominance Order, and Squeezing

Formalization of Section 1.3 and Section 3.1 partition theory from Severin Schraven and Simone
Warzel, *Fractional Quantum Hall States: Infinite Matrix Product Representation and its
Implications* (`arXiv:2601.12165v3`). Main declarations: `OrdPartition`, `OrdPartition.occ`,
`OrdPartition.occFact`, `OrdPartition.permAddSort`, `ordPartitionEquivNatPartition`,
`card_ordPartition_weight_le_exp`, `DomLE`, `domLE_iff_tauCetiDominates`,
`domLE_iff_natPartition_dominates`, `squeezeAt`, `IsAdmissibleSqueeze`,
`domLE_iff_unitSqueezeChain`, `domLE_iff_squeezeChain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_12165

open Finset

/-! ### Ordered Partitions, Occupation Numbers, and Addition -/

/-- A nondecreasing `k`-tuple of nonnegative integers `0 ≤ λ₀ ≤ ⋯ ≤ λ_{k-1}`. -/
@[ext] structure OrdPartition (k : ℕ) where
  /-- Underlying `k`-tuple of orbital indices. -/
  toFun : Fin k → ℕ
  /-- Monotonicity `λ₀ ≤ ⋯ ≤ λ_{k-1}`. -/
  monotone' : Monotone toFun
deriving DecidableEq

/-- Function coercion from `OrdPartition k` to `Fin k → ℕ`. -/
instance instCoeFunOrdPartition {k : ℕ} :
    CoeFun (OrdPartition k) (fun _ ↦ Fin k → ℕ) :=
  ⟨OrdPartition.toFun⟩
/-- Evaluation of `OrdPartition.mk` on an index. -/
@[simp] theorem OrdPartition.coe_mk {k : ℕ} (f : Fin k → ℕ) (hf : Monotone f) (i : Fin k) :
    (OrdPartition.mk f hf) i = f i := rfl
/-- Monotonicity of an ordered partition's parts. -/
theorem OrdPartition.monotone {k : ℕ} (lam : OrdPartition k) : Monotone lam := lam.monotone'

/-- Total weight `|λ| = ∑ j, λ_j` of an ordered partition. -/
@[expose] def OrdPartition.weight {k : ℕ} (lam : OrdPartition k) : ℕ := ∑ j : Fin k, lam j
/-- Unfolding lemma for the weight of an ordered partition. -/
theorem OrdPartition.weight_def {k : ℕ} (lam : OrdPartition k) :
    lam.weight = ∑ j : Fin k, lam j := rfl

/-- First entry `λ₀` (`0` when `k = 0`). -/
@[expose] def OrdPartition.headVal {k : ℕ} (lam : OrdPartition k) : ℕ :=
  if h : 0 < k then lam ⟨0, h⟩ else 0
/-- Last entry `λ_{k-1}` (`0` when `k = 0`). -/
@[expose] def OrdPartition.lastVal {k : ℕ} (lam : OrdPartition k) : ℕ :=
  if h : 0 < k then lam ⟨k - 1, Nat.sub_lt h zero_lt_one⟩ else 0
/-- First entry of a length-`0` ordered partition is `0`. -/
@[simp] theorem OrdPartition.headVal_zero (lam : OrdPartition 0) : lam.headVal = 0 := rfl
/-- Last entry of a length-`0` ordered partition is `0`. -/
@[simp] theorem OrdPartition.lastVal_zero (lam : OrdPartition 0) : lam.lastVal = 0 := rfl
/-- First entry of a nonempty ordered partition. -/
@[simp] theorem OrdPartition.headVal_of_pos {k : ℕ} (lam : OrdPartition k) (hk : 0 < k) :
    lam.headVal = lam ⟨0, hk⟩ := by simp [OrdPartition.headVal, hk]
/-- Last entry of a nonempty ordered partition. -/
@[simp] theorem OrdPartition.lastVal_of_pos {k : ℕ} (lam : OrdPartition k) (hk : 0 < k) :
    lam.lastVal = lam ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := by simp [OrdPartition.lastVal, hk]
/-- Every entry of an ordered partition is at least its first entry. -/
theorem OrdPartition.headVal_le {k : ℕ} (lam : OrdPartition k) (i : Fin k) :
    lam.headVal ≤ lam i :=
  (lam.headVal_of_pos (Nat.zero_lt_of_lt i.isLt)).symm ▸
    lam.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
/-- Every entry of an ordered partition is at most its last entry. -/
theorem OrdPartition.le_lastVal {k : ℕ} (lam : OrdPartition k) (i : Fin k) :
    lam i ≤ lam.lastVal :=
  (lam.lastVal_of_pos (Nat.zero_lt_of_lt i.isLt)).symm ▸
    lam.monotone (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.isLt))
/-- The first entry of an ordered partition is at most its last entry. -/
theorem OrdPartition.headVal_le_lastVal {k : ℕ} (lam : OrdPartition k) :
    lam.headVal ≤ lam.lastVal := by
  rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
  exact (lam.headVal_le ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩).trans (lam.lastVal_of_pos hk).ge

/-- Transport an ordered partition along a length equality `m = n`. -/
@[expose] def OrdPartition.cast {m n : ℕ} (h : m = n) (lam : OrdPartition m) : OrdPartition n where
  toFun i := lam (Fin.cast h.symm i)
  monotone' _ _ hij := lam.monotone (Fin.mk_le_mk.mpr hij)
/-- Evaluation of a cast ordered partition. -/
@[simp] theorem OrdPartition.cast_apply {m n : ℕ} (h : m = n) (lam : OrdPartition m)
    (i : Fin n) : (lam.cast h) i = lam (Fin.cast h.symm i) := rfl

/-- Multiset of parts of an ordered partition (including any zero entries). -/
@[expose] def OrdPartition.occMultiset {k : ℕ} (lam : OrdPartition k) : Multiset ℕ :=
  (Finset.univ : Finset (Fin k)).val.map lam.toFun
/-- Cardinality of the multiset of parts equals the length `k`. -/
@[simp] theorem OrdPartition.card_occMultiset {k : ℕ} (lam : OrdPartition k) :
    lam.occMultiset.card = k := by simp [OrdPartition.occMultiset]
/-- Sum of the multiset of parts equals the weight. -/
@[simp] theorem OrdPartition.sum_occMultiset {k : ℕ} (lam : OrdPartition k) :
    lam.occMultiset.sum = lam.weight := rfl

/-- Occupation number `m(λ, j) = |{i : Fin k | λ_i = j}|`. -/
@[expose] def OrdPartition.occ {k : ℕ} (lam : OrdPartition k) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin k ↦ lam i = j).card

/-- Definitional unfolding of `OrdPartition.occ`. -/
theorem OrdPartition.occ_def {k : ℕ} (lam : OrdPartition k) (j : ℕ) :
    lam.occ j = (Finset.univ.filter fun i : Fin k ↦ lam i = j).card := rfl

/-- Occupation number equals multiplicity in `occMultiset`. -/
theorem OrdPartition.occ_eq_count_occMultiset {k : ℕ} (lam : OrdPartition k) (j : ℕ) :
    lam.occ j = lam.occMultiset.count j := by
  have hcnt (m : Multiset (Fin k)) :
      (m.map lam.toFun).count j = (m.filter fun a ↦ lam.toFun a = j).card := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.count_cons, Multiset.filter_cons]
      by_cases h : lam a = j <;> simp [h, Ne.symm, ih]
  exact (hcnt Finset.univ.val).symm

private lemma ofFn_eq_occMultiset {k : ℕ} (f : Fin k → ℕ) :
    (List.ofFn f : Multiset ℕ) = (Finset.univ : Finset (Fin k)).val.map f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, ← Multiset.cons_coe, ih]
    have hu : (Finset.univ : Finset (Fin (k + 1))) =
        insert 0 (Finset.univ.map (Fin.succEmb k)) :=
      Finset.ext (Fin.cases (by simp) (fun _ ↦ by simp))
    rw [hu, Finset.insert_val_of_notMem (by simp), Multiset.map_cons, Finset.map_val,
      Multiset.map_map]; rfl

/-- Occupation factorial `M(λ)! = ∏_{j=0}^{max λ} m(λ, j)!`. -/
@[expose] def OrdPartition.occFact {k : ℕ} (lam : OrdPartition k) : ℕ :=
  ∏ j ∈ Finset.range (Finset.univ.sup lam.toFun + 1), Nat.factorial (lam.occ j)
/-- The occupation factorial is strictly positive. -/
theorem OrdPartition.occFact_pos {k : ℕ} (lam : OrdPartition k) : 0 < lam.occFact :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
/-- Occupation factorial expressed over any range `[0, M]` bounding all parts. -/
theorem OrdPartition.occFact_eq_prod_of_le {k M : ℕ} (lam : OrdPartition k)
    (hM : ∀ i, lam i ≤ M) :
    lam.occFact = ∏ j ∈ Finset.range (M + 1), Nat.factorial (lam.occ j) := by
  refine Finset.prod_subset (Finset.range_mono (Nat.add_le_add_right
    (Finset.sup_le fun i _ ↦ hM i) 1)) fun j _ hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  have h0 : lam.occ j = 0 := Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr
    fun i _ hi ↦ by have := Finset.le_sup (f := lam.toFun) (Finset.mem_univ i); omega
  rw [h0, Nat.factorial_zero]
/-- Strictly increasing ordered partitions have unit occupation factorial. -/
theorem OrdPartition.occFact_eq_one_of_strictMono {k : ℕ} (lam : OrdPartition k)
    (hmono : StrictMono lam) : lam.occFact = 1 := Finset.prod_eq_one fun j _ ↦ by
  have hle : lam.occ j ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hmono.injective (ha.trans hb.symm)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h <;> simp [h]

/-- Zero ordered partition (all entries equal to `0`). -/
instance instZeroOrdPartition {k : ℕ} : Zero (OrdPartition k) := ⟨⟨fun _ ↦ 0, monotone_const⟩⟩
/-- Pointwise addition of ordered partitions. -/
instance instAddOrdPartition {k : ℕ} : Add (OrdPartition k) :=
  ⟨fun lam alpha ↦ ⟨fun i ↦ lam i + alpha i, lam.monotone.add alpha.monotone⟩⟩
/-- Entries of the zero ordered partition vanish. -/
@[simp] theorem OrdPartition.zero_apply {k : ℕ} (i : Fin k) : (0 : OrdPartition k) i = 0 := rfl
/-- Entries of a sum of ordered partitions add pointwise. -/
@[simp] theorem OrdPartition.add_apply {k : ℕ} (lam alpha : OrdPartition k) (i : Fin k) :
    (lam + alpha) i = lam i + alpha i := rfl
/-- Weight is additive under pointwise addition of ordered partitions. -/
@[simp] theorem OrdPartition.weight_add {k : ℕ} (lam alpha : OrdPartition k) :
    (lam + alpha).weight = lam.weight + alpha.weight := by
  simp [OrdPartition.weight, Finset.sum_add_distrib]

/-- Permuted sorted sum `(λ + α)_σ` obtained by reordering `i ↦ λ_i + α_{σ(i)}` increasingly. -/
def OrdPartition.permAddSort {k : ℕ} (lam alpha : OrdPartition k)
    (σ : Equiv.Perm (Fin k)) : OrdPartition k where
  toFun := (fun i ↦ lam i + alpha (σ i)) ∘ Tuple.sort (fun i ↦ lam i + alpha (σ i))
  monotone' := Tuple.monotone_sort _
/-- Permuted sorted addition preserves total weight. -/
@[simp] theorem OrdPartition.weight_permAddSort {k : ℕ} (lam alpha : OrdPartition k)
    (σ : Equiv.Perm (Fin k)) : (lam.permAddSort alpha σ).weight = (lam + alpha).weight := by
  have h1 : ∑ j : Fin k, (lam.permAddSort alpha σ) j = ∑ j : Fin k, (lam j + alpha (σ j)) :=
    Equiv.sum_comp (Tuple.sort _) (fun j ↦ lam j + alpha (σ j))
  rw [OrdPartition.weight_def, h1, Finset.sum_add_distrib, Equiv.sum_comp σ,
    ← Finset.sum_add_distrib]; rfl

/-! ### Equivalence with `Nat.Partition` and Hardy–Ramanujan Bound -/

/-- Drop zero parts of `λ` to form a `Nat.Partition` of `n = |λ|`. -/
@[expose] def OrdPartition.toNatPartition {k n : ℕ} (lam : OrdPartition k) (hw : lam.weight = n) :
    Nat.Partition n := Nat.Partition.ofSums n lam.occMultiset hw

/-- Injectivity of `toNatPartition` on length-`k` ordered partitions of fixed weight `n`. -/
theorem toNatPartition_injective (k n : ℕ) :
    Function.Injective (fun x : { lam : OrdPartition k // lam.weight = n } ↦
      x.1.toNatPartition x.2) := by
  rintro ⟨lam₁, h₁⟩ ⟨lam₂, h₂⟩ heq
  have hparts : lam₁.occMultiset.filter (· ≠ 0) = lam₂.occMultiset.filter (· ≠ 0) :=
    congrArg Nat.Partition.parts heq
  have hzero (lam : OrdPartition k) : lam.occMultiset.filter (· = 0) =
      Multiset.replicate (k - (lam.occMultiset.filter (· ≠ 0)).card) 0 := by
    have ht := congrArg Multiset.card (Multiset.filter_add_not (· = 0) lam.occMultiset)
    rw [Multiset.card_add, lam.card_occMultiset] at ht
    have hc : (lam.occMultiset.filter (· = 0)).card =
        k - (lam.occMultiset.filter (· ≠ 0)).card := by
      change _ + (lam.occMultiset.filter (· ≠ 0)).card = k at ht; omega
    rw [← hc]; exact Multiset.eq_replicate_card.mpr fun _ hx ↦ (Multiset.mem_filter.mp hx).2
  have hm : lam₁.occMultiset = lam₂.occMultiset := by
    rw [← Multiset.filter_add_not (· = 0) lam₁.occMultiset,
      ← Multiset.filter_add_not (· = 0) lam₂.occMultiset]
    change lam₁.occMultiset.filter (· = 0) + lam₁.occMultiset.filter (· ≠ 0) =
      lam₂.occMultiset.filter (· = 0) + lam₂.occMultiset.filter (· ≠ 0)
    rw [hzero lam₁, hzero lam₂, hparts]
  have hperm : (List.ofFn lam₁.toFun).Perm (List.ofFn lam₂.toFun) := Multiset.coe_eq_coe.mp (by
    rw [ofFn_eq_occMultiset, ofFn_eq_occMultiset]; exact hm)
  exact Subtype.ext <| OrdPartition.ext <| List.ofFn_injective <| hperm.eq_of_pairwise'
    (List.pairwise_ofFn.mpr fun _ _ h ↦ lam₁.monotone h.le)
    (List.pairwise_ofFn.mpr fun _ _ h ↦ lam₂.monotone h.le)

/-- Pad a `Nat.Partition n` with leading zeros to form an `OrdPartition n` of weight `n`. -/
def OrdPartition.ofNatPartition (n : ℕ) (p : Nat.Partition n) :
    { lam : OrdPartition n // lam.weight = n } :=
  let l : List ℕ := List.replicate (n - p.parts.card) 0 ++ p.parts.sort (· ≤ ·)
  have hlen : l.length = n := by have := p.card_parts_le; simp [l]; omega
  have hpair : l.Pairwise (· ≤ ·) := List.pairwise_append.mpr
    ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), Multiset.pairwise_sort _ _, fun _ ha b _ ↦
      (List.mem_replicate.mp ha).2 ▸ Nat.zero_le b⟩
  let lam : OrdPartition n :=
    ⟨fun i ↦ l[i.1]'(hlen.symm ▸ i.isLt), fun _ _ h ↦ hpair.rel_get_of_le (Fin.mk_le_mk.mpr h)⟩
  ⟨lam, by
    have hl : List.ofFn lam.toFun = l :=
      List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp [lam]
    have hms : (l : Multiset ℕ) = Multiset.replicate (n - p.parts.card) 0 + p.parts := by
      dsimp [l]; rw [← Multiset.coe_add, Multiset.coe_replicate, Multiset.sort_eq]
    rw [← lam.sum_occMultiset, OrdPartition.occMultiset, ← ofFn_eq_occMultiset, hl, hms]
    simp [p.parts_sum]⟩
/-- `ofNatPartition` is a right inverse to `toNatPartition`. -/
theorem OrdPartition.toNatPartition_ofNatPartition (n : ℕ) (p : Nat.Partition n) :
    (OrdPartition.ofNatPartition n p).1.toNatPartition
      (OrdPartition.ofNatPartition n p).2 = p := by
  refine Nat.Partition.ext ?_
  change (OrdPartition.ofNatPartition n p).1.occMultiset.filter (· ≠ 0) = p.parts
  have hl : List.ofFn (OrdPartition.ofNatPartition n p).1.toFun =
      List.replicate (n - p.parts.card) 0 ++ p.parts.sort (· ≤ ·) :=
    List.ext_getElem (by have := p.card_parts_le; simp; omega)
      fun _ _ _ ↦ by simp [OrdPartition.ofNatPartition]
  have hms : (OrdPartition.ofNatPartition n p).1.occMultiset =
      Multiset.replicate (n - p.parts.card) 0 + p.parts := by
    rw [OrdPartition.occMultiset, ← ofFn_eq_occMultiset, hl, ← Multiset.coe_add,
      Multiset.coe_replicate, Multiset.sort_eq]
  rw [hms, Multiset.filter_add, Multiset.filter_eq_nil.mpr (fun a ha ↦ by
      simp [(Multiset.mem_replicate.mp ha).2]), zero_add,
    Multiset.filter_eq_self.mpr fun a ha ↦ (p.parts_pos ha).ne']

/-- Explicit equivalence `{ λ : OrdPartition n // λ.weight = n } ≃ Nat.Partition n`. -/
def ordPartitionEquivNatPartition (n : ℕ) :
    { lam : OrdPartition n // lam.weight = n } ≃ Nat.Partition n where
  toFun x := x.1.toNatPartition x.2
  invFun := OrdPartition.ofNatPartition n
  left_inv _ := toNatPartition_injective n n (OrdPartition.toNatPartition_ofNatPartition n _)
  right_inv := OrdPartition.toNatPartition_ofNatPartition n

/-- Finite instance for fixed-length ordered partitions of weight `n`. -/
instance instFintypeOrdPartitionWeight (k n : ℕ) :
    Fintype { lam : OrdPartition k // lam.weight = n } :=
  Fintype.ofEquiv { f : Fin k → Fin (n + 1) // Monotone f ∧ ∑ j : Fin k, (f j : ℕ) = n }
    { toFun := fun f ↦ ⟨⟨fun j ↦ (f.1 j).1, fun _ _ h ↦ f.2.1 h⟩, f.2.2⟩
      invFun := fun x ↦ ⟨fun j ↦ ⟨x.1 j, Nat.lt_succ_of_le <|
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans_eq x.2⟩,
        ⟨fun _ _ h ↦ x.1.monotone h, x.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ Fin.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (OrdPartition.ext (funext fun _ ↦ rfl)) }
/-- Number of length-`k` ordered partitions of weight `n` is at most `p(n)`. -/
theorem card_ordPartition_weight_le_partition (k n : ℕ) :
    Fintype.card { lam : OrdPartition k // lam.weight = n } ≤ Fintype.card (Nat.Partition n) :=
  Fintype.card_le_of_injective _ (toNatPartition_injective k n)
/-- Number of length-`n` ordered partitions of weight `n` equals `p(n)`. -/
theorem card_ordPartition_weight_eq_card_partition (n : ℕ) :
    Fintype.card { lam : OrdPartition n // lam.weight = n } = Fintype.card (Nat.Partition n) :=
  Fintype.card_congr (ordPartitionEquivNatPartition n)
/-- Hardy–Ramanujan upper bound `p(n) ≤ exp(π √(2n / 3))` on fixed-length partitions. -/
theorem card_ordPartition_weight_le_exp (n : ℕ) :
    (Fintype.card { lam : OrdPartition n // lam.weight = n } : ℝ) ≤
      Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) := by
  rw [card_ordPartition_weight_eq_card_partition n]; exact Nat.Partition.card_partition_le_exp n

/-! ### Dominance Order -/

/-- Dominance order `μ ⪯ λ`: equal weights and suffix sums `∑_{j ≥ i} μ_j ≤ ∑_{j ≥ i} λ_j`. -/
@[expose] def DomLE {k : ℕ} (mu lam : OrdPartition k) : Prop :=
  mu.weight = lam.weight ∧ ∀ i : Fin k, ∑ j ∈ Finset.Ici i, mu j ≤ ∑ j ∈ Finset.Ici i, lam j
/-- Dominance order notation `μ ⪯ λ`. -/
scoped infixl:50 " ⪯ " => DomLE
/-- Unfolding lemma for dominance order `μ ⪯ λ`. -/
theorem domLE_def {k : ℕ} (mu lam : OrdPartition k) :
    (mu ⪯ lam) = (mu.weight = lam.weight ∧
      ∀ i : Fin k, ∑ j ∈ Finset.Ici i, mu j ≤ ∑ j ∈ Finset.Ici i, lam j) := rfl
/-- Reflexivity of dominance order. -/
@[refl] theorem domLE_refl {k : ℕ} (lam : OrdPartition k) : lam ⪯ lam := ⟨rfl, fun _ ↦ le_rfl⟩
/-- Transitivity of dominance order. -/
theorem domLE_trans {k : ℕ} {nu mu lam : OrdPartition k} (h1 : nu ⪯ mu) (h2 : mu ⪯ lam) :
    nu ⪯ lam := ⟨h1.1.trans h2.1, fun i ↦ (h1.2 i).trans (h2.2 i)⟩

/-- Dominance is equivalent to the reversed prefix inequality
`∑_{j ≤ i} λ_j ≤ ∑_{j ≤ i} μ_j`. -/
theorem domLE_iff_prefix {k : ℕ} {mu lam : OrdPartition k} :
    mu ⪯ lam ↔ mu.weight = lam.weight ∧
      ∀ i : Fin k, ∑ j ∈ Finset.Iic i, lam j ≤ ∑ j ∈ Finset.Iic i, mu j := by
  have hsp (P : Fin k → Prop) [DecidablePred P] (f : Fin k → ℕ) :
      ∑ j ∈ Finset.univ.filter P, f j + ∑ j ∈ Finset.univ.filter (fun j ↦ ¬P j), f j =
        ∑ j : Fin k, f j := Finset.sum_filter_add_sum_filter_not Finset.univ P f
  refine ⟨fun ⟨hw, hsuf⟩ ↦ ⟨hw, fun i ↦ ?_⟩, fun ⟨hw, hpre⟩ ↦ ⟨hw, fun i ↦ ?_⟩⟩
  · by_cases hi : i.1 + 1 < k
    · have hm1 := hsp (· ≤ i) mu.toFun; have hl1 := hsp (· ≤ i) lam.toFun
      have hI : Finset.univ.filter (fun j : Fin k ↦ ¬j ≤ i) =
          Finset.Ici (⟨i.1 + 1, hi⟩ : Fin k) := by
        ext j; simp; simp only [Fin.le_def]; omega
      have hle := hsuf ⟨i.1 + 1, hi⟩; rw [← hI] at hle
      have hIic : Finset.Iic i = Finset.univ.filter (· ≤ i) := by ext; simp
      have hw' : ∑ j : Fin k, mu.toFun j = ∑ j : Fin k, lam.toFun j := hw; rw [hIic]; omega
    · rw [show Finset.Iic i = Finset.univ by ext j; simp; simp only [Fin.le_def]; omega]
      exact hw.ge
  · by_cases hi : 0 < i.1
    · have hm2 := hsp (· < i) mu.toFun; have hl2 := hsp (· < i) lam.toFun
      have hI : Finset.univ.filter (· < i) = Finset.Iic (⟨i.1 - 1, by omega⟩ : Fin k) := by
        ext j; simp; simp only [Fin.lt_def, Fin.le_def]; omega
      have hle := hpre ⟨i.1 - 1, by omega⟩; rw [← hI] at hle
      have hIci : Finset.Ici i = Finset.univ.filter (fun j ↦ ¬j < i) := by ext; simp
      have hw' : ∑ j : Fin k, mu.toFun j = ∑ j : Fin k, lam.toFun j := hw; rw [hIci]; omega
    · rw [show Finset.Ici i = Finset.univ by ext j; simp; simp only [Fin.le_def]; omega]
      exact hw.le

/-- Sum over `Fin m` embedded via `Fin.castLE` equals the sum over indices `< m`. -/
theorem sum_castLE_eq_filter {k m : ℕ} (hm : m ≤ k) (f : Fin k → ℕ) :
    ∑ j : Fin m, f (Fin.castLE hm j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m), f j := by
  rw [← Finset.sum_coe_sort (Finset.univ.filter fun j : Fin k ↦ j.1 < m)]
  exact Fintype.sum_equiv
    ⟨fun j ↦ ⟨Fin.castLE hm j, by simp⟩, fun j ↦ ⟨j.1.1, (Finset.mem_filter.mp j.2).2⟩,
     fun _ ↦ Fin.ext rfl, fun _ ↦ Subtype.ext (Fin.ext rfl)⟩ _ _ fun _ ↦ rfl

/-- Equivalence between `μ ⪯ λ` and `TauCeti.Dominates λ.toFun μ.toFun`. -/
theorem domLE_iff_tauCetiDominates {k : ℕ} {mu lam : OrdPartition k} :
    mu ⪯ lam ↔ TauCeti.Dominates lam.toFun mu.toFun := by
  rw [domLE_iff_prefix, TauCeti.dominates_def]
  refine ⟨fun ⟨hw, hpre⟩ ↦ ⟨hw, fun m hm ↦ ?_⟩, fun ⟨hw, hpre⟩ ↦ ⟨hw, fun i ↦ ?_⟩⟩
  · rw [sum_castLE_eq_filter hm, sum_castLE_eq_filter hm]
    rcases Nat.eq_zero_or_pos m with rfl | _; · simp
    have hf : (Finset.univ.filter fun j : Fin k ↦ j.1 < m) =
        Finset.Iic (⟨m - 1, by omega⟩ : Fin k) := by
      ext j; simp; simp only [Fin.le_def]; omega
    rw [hf]; exact hpre ⟨m - 1, by omega⟩
  · have hf : Finset.Iic i = Finset.univ.filter (fun j : Fin k ↦ j.1 < i.1 + 1) := by
      ext j; simp
    rw [hf, ← sum_castLE_eq_filter i.isLt, ← sum_castLE_eq_filter i.isLt]
    exact hpre (i.1 + 1) i.isLt
/-- Antisymmetry of dominance order. -/
theorem domLE_antisymm {k : ℕ} {mu lam : OrdPartition k} (h1 : mu ⪯ lam) (h2 : lam ⪯ mu) :
    mu = lam := OrdPartition.ext <|
  (domLE_iff_tauCetiDominates.mp h2).antisymm (domLE_iff_tauCetiDominates.mp h1)

/-- On fixed-length partitions of `n`, `μ ⪯ λ` agrees with `Nat.Partition.Dominates`. -/
theorem domLE_iff_natPartition_dominates {k n : ℕ} {mu lam : OrdPartition k}
    (hmu : mu.weight = n) (hlam : lam.weight = n) :
    mu ⪯ lam ↔ (lam.toNatPartition hlam).Dominates (mu.toNatPartition hmu) := by
  have hrev (x : OrdPartition k) : (List.ofFn (x ∘ Fin.rev) : Multiset ℕ) = x.occMultiset := by
    rw [ofFn_eq_occMultiset, OrdPartition.occMultiset, ← Multiset.map_map]
    exact congrArg (Multiset.map x.toFun) <| congrArg Finset.val
      (Finset.map_univ_equiv ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩)
  have htake (x : OrdPartition k) (hx : x.weight = n) (m : ℕ) :
      (((x.toNatPartition hx).parts.sort (· ≥ ·)).take m).sum =
        ∑ j : Fin (min m k), x (Fin.rev (Fin.castLE (min_le_right m k) j)) := by
    let l := List.ofFn (x ∘ Fin.rev)
    have hpair : l.Pairwise (· ≥ ·) :=
      List.pairwise_ofFn.mpr fun _ _ h ↦ x.monotone (Fin.rev_le_rev.mpr h.le)
    have hsort : (x.toNatPartition hx).parts.sort (· ≥ ·) = l.filter (· ≠ 0) :=
      (Multiset.coe_eq_coe.mp (by
        change ((x.toNatPartition hx).parts.sort (· ≥ ·) : Multiset ℕ) = _
        rw [Multiset.sort_eq]; change x.occMultiset.filter (· ≠ 0) = _
        rw [← hrev, Multiset.filter_coe])).eq_of_pairwise' (Multiset.pairwise_sort _ _)
        (hpair.filter _)
    have hsplit :
        l = l.filter (fun a ↦ decide (a ≠ 0)) ++ l.filter (fun a ↦ decide (¬a ≠ 0)) :=
      (Multiset.coe_eq_coe.mp (by
        rw [← Multiset.coe_add, ← Multiset.filter_coe, ← Multiset.filter_coe]
        exact (Multiset.filter_add_not (· ≠ 0) (l : Multiset ℕ)).symm)).eq_of_pairwise' hpair
        (List.pairwise_append.mpr ⟨hpair.filter _, hpair.filter _, fun a ha b hb ↦ by
          simp only [List.mem_filter, decide_eq_true_eq] at ha hb; omega⟩)
    have hz : ((l.filter (fun a ↦ decide (¬a ≠ 0))).take
        (m - (l.filter (fun a ↦ decide (a ≠ 0))).length)).sum = 0 :=
      List.sum_eq_zero fun _ hx' ↦ by
        simpa using (List.mem_filter.mp (List.mem_of_mem_take hx')).2
    have htk : (l.take m).sum = ((l.filter (· ≠ 0)).take m).sum := by
      conv_lhs => rw [hsplit, List.take_append, List.sum_append, hz, add_zero]
    rw [hsort, ← htk, show l.take m = List.ofFn (fun j : Fin (min m k) ↦
        x (Fin.rev (Fin.castLE (min_le_right m k) j))) from
      List.ext_getElem (by simp [l]) fun _ _ _ ↦ by simp [l], List.sum_ofFn]
  have hsuf_eq (x : OrdPartition k) (m : ℕ) (hm : 0 < m) (hmk : m ≤ k) :
      ∑ j : Fin m, x (Fin.rev (Fin.castLE hmk j)) =
        ∑ j ∈ Finset.Ici (⟨k - m, by omega⟩ : Fin k), x j :=
    Finset.sum_nbij' (fun j ↦ Fin.rev (Fin.castLE hmk j))
      (fun r ↦ ⟨min (k - 1 - r.1) (m - 1), by omega⟩)
      (fun j _ ↦ Finset.mem_Ici.mpr (Fin.le_def.mpr (by
        dsimp only; simp only [Fin.val_rev, Fin.val_castLE]; have := j.isLt; omega)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j _ ↦ Fin.ext (by simp only [Fin.val_rev, Fin.val_castLE]; have := j.isLt; omega))
      (fun r hr ↦ Fin.ext (by
        have hr' := Finset.mem_Ici.mp hr; rw [Fin.le_def] at hr'; dsimp only at hr'
        simp only [Fin.val_rev, Fin.val_castLE]; have := r.isLt; omega)) (fun _ _ ↦ rfl)
  have hcast_sum (x : OrdPartition k) {a b : ℕ} (hab : a = b) (hb : b ≤ k) :
      ∑ j : Fin a, x (Fin.rev (Fin.castLE (hab ▸ hb) j)) =
        ∑ j : Fin b, x (Fin.rev (Fin.castLE hb j)) := by subst hab; rfl
  rw [Nat.Partition.dominates_iff]
  refine ⟨fun ⟨_, hsuf⟩ m ↦ ?_, fun hm ↦ ⟨hmu.trans hlam.symm, fun i ↦ ?_⟩⟩
  · rw [htake mu hmu m, htake lam hlam m]
    rcases Nat.eq_zero_or_pos m with rfl | hmpos; · simp
    rcases le_or_gt k m with hkm | hkm
    · rw [hcast_sum mu (min_eq_right hkm) le_rfl, hcast_sum lam (min_eq_right hkm) le_rfl]
      have htot (x : OrdPartition k) :
          ∑ j : Fin k, x (Fin.rev (Fin.castLE le_rfl j)) = x.weight :=
        Equiv.sum_comp Fin.revPerm x.toFun
      rw [htot mu, htot lam, hmu, hlam]
    · rw [hcast_sum mu (min_eq_left hkm.le) hkm.le, hcast_sum lam (min_eq_left hkm.le) hkm.le,
        hsuf_eq mu m hmpos hkm.le, hsuf_eq lam m hmpos hkm.le]; exact hsuf ⟨k - m, by omega⟩
  · have hpos : 0 < k - i.1 := Nat.sub_pos_of_lt i.isLt
    have hle : k - i.1 ≤ k := Nat.sub_le k i.1
    have hi_eq : (⟨k - (k - i.1), by omega⟩ : Fin k) = i := Fin.ext (Nat.sub_sub_self i.isLt.le)
    have hm' := hm (k - i.1)
    rw [htake mu hmu (k - i.1), htake lam hlam (k - i.1), hcast_sum mu (min_eq_left hle) hle,
      hcast_sum lam (min_eq_left hle) hle, hsuf_eq mu _ hpos hle, hsuf_eq lam _ hpos hle,
      hi_eq] at hm'; exact hm'

/-- Dominance reverses the inequality on first entries. -/
theorem domLE_headVal_le {k : ℕ} {mu lam : OrdPartition k} (h : mu ⪯ lam) :
    lam.headVal ≤ mu.headVal := by
  rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
  rw [lam.headVal_of_pos hk, mu.headVal_of_pos hk]
  have hf : Finset.Iic (⟨0, hk⟩ : Fin k) = {⟨0, hk⟩} := by
    ext j; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_def]; omega
  simpa [hf] using (domLE_iff_prefix.mp h).2 ⟨0, hk⟩
/-- Dominance preserves the inequality on last entries. -/
theorem domLE_lastVal_le {k : ℕ} {mu lam : OrdPartition k} (h : mu ⪯ lam) :
    mu.lastVal ≤ lam.lastVal := by
  rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
  rw [lam.lastVal_of_pos hk, mu.lastVal_of_pos hk]
  have hf : Finset.Ici (⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ : Fin k) =
      {⟨k - 1, Nat.sub_lt hk zero_lt_one⟩} := by
    ext j; simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.ext_iff, Fin.le_def]; omega
  simpa [hf] using h.2 ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩

/-- Dominance is preserved under adding a fixed partition on the right. -/
theorem domLE_add_right {k : ℕ} {mu lam : OrdPartition k} (h : mu ⪯ lam)
    (alpha : OrdPartition k) : mu + alpha ⪯ lam + alpha :=
  ⟨by simp [h.1], fun i ↦ by
    simp only [OrdPartition.add_apply, Finset.sum_add_distrib]
    exact Nat.add_le_add_right (h.2 i) _⟩

/-- Any subset sum of a monotone tuple with cardinality matching `Finset.Ici m` is bounded
above by the suffix sum over `Finset.Ici m`. -/
theorem sum_subset_le_suffix_of_monotone {k : ℕ} (f : Fin k → ℕ) (hf : Monotone f)
    (m : Fin k) (T : Finset (Fin k)) (hcard : T.card = (Finset.Ici m).card) :
    ∑ r ∈ T, f r ≤ ∑ r ∈ Finset.Ici m, f r := by
  rw [← Finset.sdiff_union_inter T (Finset.Ici m),
    Finset.sum_union (Finset.disjoint_sdiff_inter T (Finset.Ici m))]
  conv_rhs => rw [← Finset.sdiff_union_inter (Finset.Ici m) T,
    Finset.sum_union (Finset.disjoint_sdiff_inter (Finset.Ici m) T), Finset.inter_comm _ T]
  refine Nat.add_le_add_right ?_ _
  have hcards : (T \ Finset.Ici m).card = (Finset.Ici m \ T).card := by
    have hT := Finset.card_sdiff_add_card_inter T (Finset.Ici m)
    have hI := Finset.card_sdiff_add_card_inter (Finset.Ici m) T
    rw [Finset.inter_comm] at hI; omega
  have h1 : ∑ r ∈ T \ Finset.Ici m, f r ≤ (T \ Finset.Ici m).card * f m :=
    (Finset.sum_le_sum fun r hr ↦ hf (not_le.mp (Finset.mem_Ici.not.mp
      (Finset.mem_sdiff.mp hr).2)).le).trans_eq (by simp)
  have h2 : (Finset.Ici m \ T).card * f m ≤ ∑ r ∈ Finset.Ici m \ T, f r :=
    (by simp : (Finset.Ici m \ T).card * f m = ∑ _r ∈ Finset.Ici m \ T, f m).trans_le
      (Finset.sum_le_sum fun r hr ↦ hf (Finset.mem_Ici.mp (Finset.mem_sdiff.mp hr).1))
  rw [hcards] at h1; exact h1.trans h2

/-- Sorted permuted sum `(λ + α)_σ` is dominated by `λ + α`. -/
theorem permAddSort_domLE_add {k : ℕ} (lam alpha : OrdPartition k)
    (σ : Equiv.Perm (Fin k)) : lam.permAddSort alpha σ ⪯ lam + alpha := by
  refine ⟨lam.weight_permAddSort alpha σ, fun i ↦ ?_⟩
  let τ : Equiv.Perm (Fin k) := Tuple.sort fun r ↦ lam r + alpha (σ r)
  let S := Finset.Ici i
  have h1 : ∑ j ∈ S, (lam.permAddSort alpha σ) j =
      ∑ r ∈ S.image τ, lam r + ∑ r ∈ S.image (σ * τ), alpha r := by
    have heq : ∑ j ∈ S, (lam.permAddSort alpha σ) j = ∑ r ∈ S.image τ, (lam r + alpha (σ r)) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ τ.injective h)]; rfl
    rw [heq, Finset.sum_add_distrib]; congr 1
    rw [Finset.sum_image (fun _ _ _ _ h ↦ τ.injective h),
      Finset.sum_image (fun _ _ _ _ h ↦ (σ * τ).injective h)]; rfl
  rw [h1]; simp only [OrdPartition.add_apply, Finset.sum_add_distrib]
  exact Nat.add_le_add
    (sum_subset_le_suffix_of_monotone lam.toFun lam.monotone i _
      (Finset.card_image_of_injective S τ.injective))
    (sum_subset_le_suffix_of_monotone alpha.toFun alpha.monotone i _
      (Finset.card_image_of_injective S (σ * τ).injective))

/-- Finiteness of the set of ordered partitions dominated by `λ`. -/
noncomputable instance instFintypeDomLE {k : ℕ} (lam : OrdPartition k) :
    Fintype { mu : OrdPartition k // mu ⪯ lam } :=
  Fintype.ofInjective (fun x : { mu : OrdPartition k // mu ⪯ lam } ↦
      (⟨x.1, x.2.1⟩ : { mu : OrdPartition k // mu.weight = lam.weight }))
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))

/-! ### Squeezing Operators and Dominance Characterization -/

/-- Unsorted tuple obtained by transferring `s` units from index `j` to index `i`. -/
@[expose] def squeezeRaw {k : ℕ} (lam : OrdPartition k) (i j : Fin k) (s : ℕ) : Fin k → ℕ :=
  fun r ↦ if r = i then lam i + s else if r = j then lam j - s else lam r
/-- Squeezing operator `R_{ij}^s λ`, shifting `s` from `j` to `i` and sorting increasingly. -/
@[expose] def squeezeAt {k : ℕ} (lam : OrdPartition k) (i j : Fin k) (s : ℕ) : OrdPartition k where
  toFun := squeezeRaw lam i j s ∘ Tuple.sort (squeezeRaw lam i j s)
  monotone' := Tuple.monotone_sort _
/-- Admissibility of `R_{ij}^s`: `i < j`, `2s ≤ λ_j - λ_i`, `λ_i < λ_{i+1}`,
and `λ_{j-1} < λ_j`. -/
def IsAdmissibleSqueeze {k : ℕ} (lam : OrdPartition k) (i j : Fin k) (s : ℕ) : Prop :=
  i < j ∧ 2 * s ≤ lam j - lam i ∧
    (∀ i' : Fin k, i'.1 = i.1 + 1 → lam i < lam i') ∧
    (∀ j' : Fin k, j'.1 + 1 = j.1 → lam j' < lam j)
/-- Reflexive-transitive closure of admissible squeezing moves `R_{ij}^s`. -/
def SqueezeChain {k : ℕ} (lam mu : OrdPartition k) : Prop := Relation.ReflTransGen
  (fun a b : OrdPartition k ↦ ∃ i j s, IsAdmissibleSqueeze a i j s ∧ b = squeezeAt a i j s)
  lam mu
/-- Reflexive-transitive closure of unit (`s = 1`) admissible squeezing moves. -/
def UnitSqueezeChain {k : ℕ} (lam mu : OrdPartition k) : Prop := Relation.ReflTransGen
  (fun a b : OrdPartition k ↦ ∃ i j, IsAdmissibleSqueeze a i j 1 ∧ b = squeezeAt a i j 1)
  lam mu

/-- Sum of `g` applied to `squeezeRaw` expressed via `g ∘ λ` and endpoint shifts. -/
theorem sum_squeezeRaw_ite {k : ℕ} (lam : OrdPartition k) {i j : Fin k} (hne : i ≠ j)
    (s : ℕ) (g : ℕ → ℤ) (A : Finset (Fin k)) :
    ∑ r ∈ A, g (squeezeRaw lam i j s r) = ∑ r ∈ A, g (lam r) +
      (if i ∈ A then g (lam i + s) - g (lam i) else 0) +
      (if j ∈ A then g (lam j - s) - g (lam j) else 0) := by
  have hpt (r : Fin k) : g (squeezeRaw lam i j s r) - g (lam r) =
      (if r = i then g (lam i + s) - g (lam i) else 0) +
      (if r = j then g (lam j - s) - g (lam j) else 0) := by
    by_cases h1 : r = i <;> by_cases h2 : r = j <;> simp [squeezeRaw, h1, h2, hne, hne.symm]
  have hs := Finset.sum_congr (s₁ := A) rfl fun r _ ↦ hpt r
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq'] at hs; linarith

/-- Every squeezing `R_{ij}^s λ` with `i < j` and `2s ≤ λ_j - λ_i` is dominated by `λ`. -/
theorem squeezeAt_domLE {k : ℕ} (lam : OrdPartition k) {i j : Fin k} (hij : i < j)
    {s : ℕ} (hs : 2 * s ≤ lam j - lam i) : squeezeAt lam i j s ⪯ lam := by
  let ν := squeezeRaw lam i j s; let τ := Tuple.sort ν
  have hslam : s ≤ lam j := by have := lam.monotone hij.le; omega
  refine ⟨?_, fun m ↦ ?_⟩
  · dsimp only [OrdPartition.weight, squeezeAt, OrdPartition.coe_mk]
    change ∑ r : Fin k, ν (τ r) = lam.weight; rw [Equiv.sum_comp τ]
    have hz := sum_squeezeRaw_ite lam hij.ne s Int.ofNat Finset.univ
    simp only [Finset.mem_univ, ↓reduceIte, Int.ofNat_eq_natCast, Nat.cast_add,
      Nat.cast_sub hslam] at hz
    exact_mod_cast (by linarith : (∑ r : Fin k, (ν r : ℤ)) = ∑ r : Fin k, (lam r : ℤ))
  · let S := Finset.Ici m; let T := S.image τ
    have hTcard : T.card = S.card := Finset.card_image_of_injective S τ.injective
    have hsumT : ∑ r ∈ S, (squeezeAt lam i j s) r = ∑ r ∈ T, ν r := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ τ.injective h)]; rfl
    rw [hsumT]
    have hsum_le (A : Finset (Fin k)) (hA : A.card = S.card) (hiA : i ∉ A) :
        ∑ r ∈ A, ν r ≤ ∑ r ∈ S, lam r :=
      (Finset.sum_le_sum fun r hr ↦ by
        dsimp only [ν, squeezeRaw]; split_ifs with h1 h2
        · exact absurd h1 (fun h ↦ hiA (h ▸ hr))
        · subst h2; omega
        · exact le_rfl).trans (sum_subset_le_suffix_of_monotone lam.toFun lam.monotone m A hA)
    by_cases hiT : i ∈ T
    · by_cases hjT : j ∈ T
      · have hz := sum_squeezeRaw_ite lam hij.ne s Int.ofNat T
        simp only [hiT, hjT, ↓reduceIte, Int.ofNat_eq_natCast, Nat.cast_add,
          Nat.cast_sub hslam] at hz
        have heq : ∑ r ∈ T, ν r = ∑ r ∈ T, lam r := by exact_mod_cast (by linarith)
        rw [heq]; exact sum_subset_le_suffix_of_monotone lam.toFun lam.monotone m T hTcard
      · have hνij : ν j = ν i := by
          have h1 : ν i ≤ ν j := by
            simp [ν, squeezeRaw, hij.ne']; have := lam.monotone hij.le; omega
          have h2 : ν j ≤ ν i := by
            obtain ⟨a, ha, ha_eq⟩ := Finset.mem_image.mp hiT
            have him : m ≤ τ.symm i := ha_eq ▸ (by simpa using Finset.mem_Ici.mp ha)
            have hjm : τ.symm j < m := by by_contra! hle; exact hjT (Finset.mem_image.mpr
              ⟨τ.symm j, Finset.mem_Ici.mpr hle, by simp⟩)
            simpa [squeezeAt, ν, τ] using (squeezeAt lam i j s).monotone (hjm.le.trans him)
          omega
        let T' := insert j (T.erase i)
        have hj_not : j ∉ T.erase i := fun h ↦ hjT (Finset.mem_erase.mp h).2
        have hT'card : T'.card = S.card := by
          rw [Finset.card_insert_of_notMem hj_not, Finset.card_erase_of_mem hiT, hTcard]
          have : 0 < T.card := Finset.card_pos.mpr ⟨i, hiT⟩; omega
        rw [← Finset.add_sum_erase T ν hiT, ← hνij, ← Finset.sum_insert hj_not]
        exact hsum_le T' hT'card (by simp [T', hij.ne])
    · exact hsum_le T hTcard hiT

/-- A nontrivial squeezing strictly changes the ordered partition. -/
theorem squeezeAt_ne_of_pos {k : ℕ} (lam : OrdPartition k) {i j : Fin k} (hij : i < j)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : 2 * s ≤ lam j - lam i) : squeezeAt lam i j s ≠ lam := by
  intro heq
  have hslam : s ≤ lam j := by have := lam.monotone hij.le; omega
  have hsq : ∑ r : Fin k, (squeezeRaw lam i j s r : ℤ) ^ 2 = ∑ r : Fin k, (lam r : ℤ) ^ 2 := by
    have heq' : ∑ r : Fin k, (squeezeAt lam i j s r : ℤ) ^ 2 = ∑ r : Fin k, (lam r : ℤ) ^ 2 := by
      simp [heq]
    simpa [squeezeAt] using (Equiv.sum_comp (Tuple.sort (squeezeRaw lam i j s))
      (fun r ↦ (squeezeRaw lam i j s r : ℤ) ^ 2)).symm.trans heq'
  have hz := sum_squeezeRaw_ite lam hij.ne s (fun x : ℕ ↦ (x : ℤ) ^ 2) Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte, Nat.cast_add, Nat.cast_sub hslam] at hz
  have hpos : (0 : ℤ) < 2 * (s : ℤ) * ((lam j : ℤ) - lam i - s) := by
    nlinarith [show (s : ℤ) ≤ (lam j : ℤ) - lam i - s by omega]
  linarith

/-- An admissible unit squeezing is already monotone before sorting. -/
theorem squeezeAt_apply_of_isAdmissible_one {k : ℕ} (lam : OrdPartition k) {i j : Fin k}
    (hadm : IsAdmissibleSqueeze lam i j 1) (r : Fin k) :
    squeezeAt lam i j 1 r = squeezeRaw lam i j 1 r := by
  obtain ⟨hij, hs, hi', hj'⟩ := hadm
  have hmono : Monotone (squeezeRaw lam i j 1) := fun a b hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt; · exact le_rfl
    have ha_le : squeezeRaw lam i j 1 a ≤ if a = i then lam i + 1 else lam a := by
      dsimp only [squeezeRaw]; by_cases h1 : a = i
      · subst h1; simp
      · by_cases h2 : a = j <;> simp [h1, h2, hij.ne']
    have hb_ge : (if b = j then lam j - 1 else lam b) ≤ squeezeRaw lam i j 1 b := by
      dsimp only [squeezeRaw]; by_cases h1 : b = i
      · subst h1; simp [hij.ne]
      · by_cases h2 : b = j <;> simp [h1, h2, hij.ne']
    have hlt_i (x : Fin k) (hx : i < x) : lam i + 1 ≤ lam x :=
      Nat.succ_le_of_lt ((hi' ⟨i.1 + 1, Nat.lt_of_le_of_lt hx x.isLt⟩ rfl).trans_le
        (lam.monotone (Fin.mk_le_mk.mpr hx)))
    have hlt_j (x : Fin k) (hx : x < j) : lam x ≤ lam j - 1 := by
      have hj1 : 0 < j.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hx
      have hjp := hj' ⟨j.1 - 1, by omega⟩ (by simp; omega)
      have hxj := lam.monotone (show x ≤ ⟨j.1 - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
      omega
    have hmid : (if a = i then lam i + 1 else lam a) ≤ if b = j then lam j - 1 else lam b := by
      by_cases hai : a = i <;> by_cases hbj : b = j <;> simp only [hai, hbj, ↓reduceIte]
      · have := lam.monotone hij.le; omega
      · exact hlt_i b (hai ▸ hlt)
      · exact hlt_j a (hbj ▸ hlt)
      · exact lam.monotone hab
    exact ha_le.trans (hmid.trans hb_ge)
  dsimp [squeezeAt]; rw [Tuple.sort_eq_refl_iff_monotone.mpr hmono]; rfl

private lemma exists_unit_squeeze_step {k : ℕ} {mu lam : OrdPartition k} (hdom : mu ⪯ lam)
    (hne : mu ≠ lam) :
    ∃ i j, IsAdmissibleSqueeze lam i j 1 ∧
      mu ⪯ squeezeAt lam i j 1 ∧ squeezeAt lam i j 1 ≠ lam := by
  let gtSet := Finset.univ.filter fun r : Fin k ↦ mu r < lam r
  have hgt : gtSet.Nonempty := by
    by_contra! hempty; have hle := Finset.filter_eq_empty_iff.mp hempty
    exact hne (OrdPartition.ext (funext fun r ↦ ((Finset.sum_eq_sum_iff_of_le
      fun x hx ↦ not_lt.mp (hle hx)).mp hdom.1.symm r (Finset.mem_univ r)).symm))
  let r₀ := gtSet.max' hgt
  have hr₀_lt : mu r₀ < lam r₀ := (Finset.mem_filter.mp (gtSet.max'_mem hgt)).2
  have htail : ∀ r : Fin k, r₀ < r → mu r = lam r := fun r hr ↦ by
    let t : Fin k := ⟨r₀.1 + 1, Nat.lt_of_le_of_lt hr r.isLt⟩
    have hge : ∀ x ∈ Finset.Ici t, lam x ≤ mu x := fun x hx ↦ not_lt.mp fun hlt ↦
      absurd (gtSet.le_max' x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)) (not_le_of_gt <|
        Fin.lt_def.mpr (by have htx := Finset.mem_Ici.mp hx; change t.1 ≤ x.1 at htx
                           dsimp [t] at htx; omega))
    exact ((Finset.sum_eq_sum_iff_of_le hge).mp (le_antisymm (Finset.sum_le_sum hge) (hdom.2 t))
      r (Finset.mem_Ici.mpr (Fin.mk_le_mk.mpr hr))).symm
  let ltSet := Finset.univ.filter fun r : Fin k ↦ lam r < mu r
  have hlt : ltSet.Nonempty := by
    by_contra! hempty; have hle := Finset.filter_eq_empty_iff.mp hempty
    exact (Finset.sum_lt_sum (fun x hx ↦ not_lt.mp (hle hx))
      ⟨r₀, Finset.mem_univ _, hr₀_lt⟩).ne hdom.1
  let s₀ := ltSet.max' hlt
  have hs₀_lt : lam s₀ < mu s₀ := (Finset.mem_filter.mp (ltSet.max'_mem hlt)).2
  have hs₀_le_r₀ : s₀ ≤ r₀ := by by_contra! h; have := htail s₀ h; omega
  let eqSet := Finset.univ.filter fun r : Fin k ↦ lam r = lam r₀
  have hr₀_eq : r₀ ∈ eqSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  let j₀ := eqSet.min' ⟨r₀, hr₀_eq⟩
  have hj₀_eq : lam j₀ = lam r₀ := (Finset.mem_filter.mp (eqSet.min'_mem ⟨r₀, hr₀_eq⟩)).2
  have hj₀_le : j₀ ≤ r₀ := eqSet.min'_le r₀ hr₀_eq
  have hs₀_lt_j₀ : s₀ < j₀ := by
    by_contra! hle; have := lam.monotone hle; have := mu.monotone hs₀_le_r₀; omega
  have hadm : IsAdmissibleSqueeze lam s₀ j₀ 1 :=
    ⟨hs₀_lt_j₀, by have := mu.monotone hs₀_le_r₀; omega,
      fun i' hi' ↦ by
        have hlt' : s₀ < i' := Fin.lt_def.mpr (by omega)
        have hle : mu i' ≤ lam i' := not_lt.mp fun h ↦ absurd
          (ltSet.le_max' i' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (not_le_of_gt hlt')
        exact hs₀_lt.trans_le ((mu.monotone hlt'.le).trans hle),
      fun j' hj' ↦ by
        have hj'_lt : j' < j₀ := Fin.lt_def.mpr (by omega)
        have hne' : lam j' ≠ lam r₀ := fun h ↦ absurd
          (eqSet.min'_le j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (not_le_of_gt hj'_lt)
        exact lt_of_le_of_ne (lam.monotone hj'_lt.le) (hj₀_eq ▸ hne')⟩
  refine ⟨s₀, j₀, hadm,
    ⟨hdom.1.trans (squeezeAt_domLE lam hs₀_lt_j₀ hadm.2.1).1.symm, fun t ↦ ?_⟩,
    squeezeAt_ne_of_pos lam hs₀_lt_j₀ le_rfl hadm.2.1⟩
  have hsq : ∑ r ∈ Finset.Ici t, squeezeAt lam s₀ j₀ 1 r =
      ∑ r ∈ Finset.Ici t, squeezeRaw lam s₀ j₀ 1 r :=
    Finset.sum_congr rfl fun r _ ↦ squeezeAt_apply_of_isAdmissible_one lam hadm r
  rw [hsq]
  have hz := sum_squeezeRaw_ite lam hs₀_lt_j₀.ne 1 Int.ofNat (Finset.Ici t)
  have h1j : 1 ≤ lam j₀ := by omega
  simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_sub h1j, Nat.cast_one] at hz
  by_cases hmid : s₀ < t ∧ t ≤ j₀
  · have hs_not : s₀ ∉ Finset.Ici t := fun h ↦ not_le_of_gt hmid.1 (Finset.mem_Ici.mp h)
    have hjS : j₀ ∈ Finset.Ici t := Finset.mem_Ici.mpr hmid.2
    have hrS : r₀ ∈ Finset.Ici t := Finset.mem_Ici.mpr (hmid.2.trans hj₀_le)
    simp only [hs_not, hjS, ↓reduceIte] at hz
    have hlam_eq : ∑ r ∈ Finset.Ici t, squeezeRaw lam s₀ j₀ 1 r + 1 =
        ∑ r ∈ Finset.Ici t, lam r := by exact_mod_cast (by linarith)
    have hrest :
        ∑ r ∈ (Finset.Ici t).erase r₀, mu r ≤ ∑ r ∈ (Finset.Ici t).erase r₀, lam r :=
      Finset.sum_le_sum fun r hr ↦ by
        have htr : t ≤ r := Finset.mem_Ici.mp (Finset.mem_erase.mp hr).2
        by_cases hrr₀ : r ≤ r₀
        · exact not_lt.mp fun hlt' ↦ absurd (ltSet.le_max' r
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩))
            (not_le_of_gt (hmid.1.trans_le htr))
        · exact (htail r (not_le.mp hrr₀)).le
    have hmu_sp := Finset.add_sum_erase (Finset.Ici t) mu.toFun hrS
    have hlam_sp := Finset.add_sum_erase (Finset.Ici t) lam.toFun hrS; linarith
  · have hiff : s₀ ∈ Finset.Ici t ↔ j₀ ∈ Finset.Ici t := by
      simp only [Finset.mem_Ici]
      exact ⟨fun h ↦ h.trans hs₀_lt_j₀.le, fun h ↦ not_lt.mp fun hlt' ↦ hmid ⟨hlt', h⟩⟩
    have heq : ∑ r ∈ Finset.Ici t, squeezeRaw lam s₀ j₀ 1 r = ∑ r ∈ Finset.Ici t, lam r := by
      by_cases hsS : s₀ ∈ Finset.Ici t
      · simp only [hsS, hiff.mp hsS, ↓reduceIte] at hz; exact_mod_cast (by linarith)
      · simp only [hsS, mt hiff.mpr hsS, ↓reduceIte] at hz; exact_mod_cast (by linarith)
    rw [heq]; exact hdom.2 t

/-- `μ ⪯ λ` iff `μ` is obtained from `λ` by finitely many admissible unit squeezings. -/
theorem domLE_iff_unitSqueezeChain {k : ℕ} {mu lam : OrdPartition k} :
    mu ⪯ lam ↔ UnitSqueezeChain lam mu := by
  refine ⟨fun hdom ↦ ?_, fun hchain ↦ ?_⟩
  · suffices ∀ d : ℕ, ∀ lam' : OrdPartition k, TauCeti.dominanceDefect lam'.toFun = d →
        mu ⪯ lam' → UnitSqueezeChain lam' mu from this _ lam rfl hdom
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro lam' hd hdom'
      by_cases hme : mu = lam'
      · subst hme; exact Relation.ReflTransGen.refl
      · obtain ⟨i, j, hadm, hmu', hne'⟩ := exists_unit_squeeze_step hdom' hme
        have hdef := TauCeti.Dominates.dominanceDefect_lt
          (domLE_iff_tauCetiDominates.mp (squeezeAt_domLE lam' hadm.1 hadm.2.1))
          (fun h ↦ hne' (OrdPartition.ext h.symm))
        rw [hd] at hdef
        exact Relation.ReflTransGen.head ⟨i, j, hadm, rfl⟩
          (ih _ hdef (squeezeAt lam' i j 1) rfl hmu')
  · induction hchain with
    | refl => exact domLE_refl _
    | tail _ hstep ih =>
      obtain ⟨i, j, hadm, rfl⟩ := hstep
      exact domLE_trans (squeezeAt_domLE _ hadm.1 hadm.2.1) ih
/-- `μ ⪯ λ` iff `μ` is obtained from `λ` by finitely many general admissible squeezings. -/
theorem domLE_iff_squeezeChain {k : ℕ} {mu lam : OrdPartition k} :
    mu ⪯ lam ↔ SqueezeChain lam mu := by
  refine ⟨fun hdom ↦ ?_, fun hchain ↦ ?_⟩
  · have hu := domLE_iff_unitSqueezeChain.mp hdom; clear hdom
    induction hu with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      obtain ⟨i, j, hadm, rfl⟩ := hstep; exact Relation.ReflTransGen.tail ih ⟨i, j, 1, hadm, rfl⟩
  · induction hchain with
    | refl => exact domLE_refl _
    | tail _ hstep ih =>
      obtain ⟨i, j, s, hadm, rfl⟩ := hstep
      exact domLE_trans (squeezeAt_domLE _ hadm.1 hadm.2.1) ih

end Papers.arxiv_2601_12165
